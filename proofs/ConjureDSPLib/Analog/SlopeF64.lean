module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Analog.Slope
public import ConjureDSPLib.Analog.BridgeF64
public import ConjureDSPLib.Complex.BridgeF64
public import ConjureDSPLib.Gain.SpecF64
public import ConjureDSPLib.Noise.Basic
public import ConjureDSPLib.Special.Basic
public import ConjureDSPLib.Delay.InterpInputF64

/-!
# Constant-slope filters in f64: what the translated Rust does

About `fractional_slope_f64` and `fractional_slope_slope_f64` from `src/analog/slope.rs`, as Aeneas
translated them, each operation in Lean's `Float` (IEEE binary64), with libm's `pow` the unknown
function `libm.powModel_f64`. With `t = pow(r, -alpha)` (`slopeT_f64`),
`P_k = w_first * pow(r, k as f64)` (`poleAt_f64`) and `Z_k = P_k * t` (`zeroAt_f64`), this file
proves:

1. `fractional_slope_f64_spec`: `fractional_slope_f64` never fails, for any arguments; it returns
   `n_pairs / 2 + n_pairs % 2`; when `out` is shorter than that, `out` is unchanged; otherwise the
   first sections of `out` become `slopeSections_f64` (pair sections `pairSection_f64` for pairs
   `2i` and `2i + 1`, then `singleSection_f64` for pair `n_pairs - 1` when `n_pairs` is odd) and
   the rest are unchanged.
2. `fractional_slope_slope_f64_eq`: `fractional_slope_slope_f64` never fails and returns exactly
   `slopeSum_f64`: from `0.0`, for `k = 0 .. n_pairs-1` in order,
   `s + (w2 / (w2 + Z_k * Z_k) - w2 / (w2 + P_k * P_k))` with `w2 = w * w`.
3. `mul_one_f64`, `one_mul_f64`: `x * 1.0 = x` and `1.0 * x = x` for every `x`, NaN, infinities
   and signed zeros included.
4. `fractional_slope_f64_flat`: when `pow(r, -alpha)` returns exactly `1.0`, every section's
   numerator coefficients equal its denominator coefficients, as Lean floats.
5. `poleAt_f64_pos`, `zeroAt_f64_pos`: with `w_first`, `pow(r, k as f64)` and `t` finite and
   positive and `P_k`, `Z_k` finite, each is positive unless the exact product is below `2η`, the
   smallest subnormal number `2^-1074`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex conjure_dsp_lib.gain

namespace conjure_dsp_lib.analog

/-- `t = pow(r, -alpha)` in binary64, with libm's `pow` the unknown `libm.powModel_f64`. -/
def slopeT_f64 (alpha r : Float) : Float := libm.powModel_f64 r (-alpha)

/-- `P_k = w_first * pow(r, k as f64)` in binary64. -/
def poleAt_f64 (w_first r : Float) (k : ℕ) : Float := w_first * libm.powModel_f64 r (castNat_f64 k)

/-- `Z_k = P_k * t` in binary64. -/
def zeroAt_f64 (alpha w_first r : Float) (k : ℕ) : Float :=
  poleAt_f64 w_first r k * slopeT_f64 alpha r

/-- The section of pairs `k` and `k + 1` in binary64, with `c = 1.0 / (t * t)`:
`n2 = c`, `n1 = c * (Z_k + Z_(k+1))`, `n0 = c * (Z_k * Z_(k+1))`, `d2 = 1.0`,
`d1 = P_k + P_(k+1)`, `d0 = P_k * P_(k+1)`. -/
def pairSection_f64 (alpha w_first r : Float) (k : ℕ) : SectionF64 where
  n2 := one_f64 / (slopeT_f64 alpha r * slopeT_f64 alpha r)
  n1 := one_f64 / (slopeT_f64 alpha r * slopeT_f64 alpha r) *
    (zeroAt_f64 alpha w_first r k + zeroAt_f64 alpha w_first r (k + 1))
  n0 := one_f64 / (slopeT_f64 alpha r * slopeT_f64 alpha r) *
    (zeroAt_f64 alpha w_first r k * zeroAt_f64 alpha w_first r (k + 1))
  d2 := one_f64
  d1 := poleAt_f64 w_first r k + poleAt_f64 w_first r (k + 1)
  d0 := poleAt_f64 w_first r k * poleAt_f64 w_first r (k + 1)

/-- The section of pair `k` alone in binary64, with `g = 1.0 / t`: `n2 = 0.0`, `n1 = g`,
`n0 = g * Z_k`, `d2 = 0.0`, `d1 = 1.0`, `d0 = P_k`. -/
def singleSection_f64 (alpha w_first r : Float) (k : ℕ) : SectionF64 where
  n2 := zero_f64
  n1 := one_f64 / slopeT_f64 alpha r
  n0 := one_f64 / slopeT_f64 alpha r * zeroAt_f64 alpha w_first r k
  d2 := zero_f64
  d1 := one_f64
  d0 := poleAt_f64 w_first r k

/-- The sections for `n` pairs in binary64: `pairSection_f64` of pairs `2i` and `2i + 1` for
`i < n / 2`, then `singleSection_f64` of pair `n - 1` when `n` is odd. -/
def slopeSections_f64 (alpha w_first r : Float) (n : ℕ) : List SectionF64 :=
  (List.range (n / 2)).map (fun i => pairSection_f64 alpha w_first r (2 * i)) ++
    (if n % 2 = 1 then [singleSection_f64 alpha w_first r (n - 1)] else [])

/-- `slopeSections_f64` has `n / 2 + n % 2` sections. -/
theorem length_slopeSections_f64 (alpha w_first r : Float) (n : ℕ) :
    (slopeSections_f64 alpha w_first r n).length = n / 2 + n % 2 := by
  unfold slopeSections_f64
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- The pair loop, from `0`: never fails; with `2 * half` at most `usize::MAX` and `half` at most
the slice's length, the first `half` sections become the pair sections and the rest are
unchanged. -/
theorem fractional_slope_f64_loop_spec (alpha w_first r : Float) (out : Slice SectionF64)
    (half : Std.Usize) (hhalf : 2 * half.val ≤ Std.Usize.max) (hlen : half.val ≤ out.length) :
    slope.fractional_slope_f64_loop w_first r out half (slopeT_f64 alpha r)
      (one_f64 / (slopeT_f64 alpha r * slopeT_f64 alpha r)) 0#usize ⦃ fun o =>
      o.val = (List.range half.val).map (fun i => pairSection_f64 alpha w_first r (2 * i)) ++
        out.val.drop half.val ⦄ := by
  unfold slope.fractional_slope_f64_loop
  apply loop.spec_decr_nat (fun x => half.val - x.2.val)
    (fun x => x.1.length = out.length ∧ x.2.val ≤ half.val ∧
      x.1.val = (List.range x.2.val).map (fun i => pairSection_f64 alpha w_first r (2 * i)) ++
        out.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [slope.fractional_slope_f64_loop.body]
    split
    · rename_i hlt
      simp only [libm.math.pow.pow, lift, bind_ok]
      step*
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [s_post, Slice.set_length]; exact hl
      · scalar_tac
      · have hjl : j.val < out.val.length := by scalar_tac
        rw [s_post, Slice.set_val_eq, ho, i2_post,
          noise.set_append_drop _ _ _ (by simp) hjl, List.range_succ, List.map_append,
          List.append_assoc]
        simp only [List.map_cons, List.map_nil, List.singleton_append]
        congr 2
        rw [usize_toFloat_eq_castNat_f64, usize_toFloat_eq_castNat_f64, i1_post, k_post]
        rfl
      · scalar_tac
    · rename_i hge
      simp only [WP.spec_ok]
      have hjn : j.val = half.val := by scalar_tac
      rw [ho, hjn]
  · exact ⟨rfl, by simp, by simp⟩

/-- **`fractional_slope_f64` never fails**, for any arguments: it returns
`n_pairs / 2 + n_pairs % 2`; when `out` is shorter than that, `out` comes back unchanged;
otherwise the first sections of `out` become `slopeSections_f64 alpha w_first r n_pairs` and the
rest are unchanged. -/
theorem fractional_slope_f64_spec (alpha w_first r : Float) (n_pairs : Std.Usize)
    (out : Slice SectionF64) :
    slope.fractional_slope_f64 alpha w_first r n_pairs out ⦃ fun res =>
      res.1.val = n_pairs.val / 2 + n_pairs.val % 2 ∧
      (out.length < res.1.val → res.2 = out) ∧
      (res.1.val ≤ out.length →
        res.2.val = slopeSections_f64 alpha w_first r n_pairs.val ++ out.val.drop res.1.val) ⦄ := by
  unfold slope.fractional_slope_f64
  simp only [libm.math.pow.pow, lift, bind_ok]
  step*
  have hhalf : 2 * half.val ≤ Std.Usize.max := by scalar_tac
  have hlen : half.val ≤ out.length := by scalar_tac
  have hh : half.val = n_pairs.val / 2 := by scalar_tac
  obtain ⟨out1, hl1, hv1⟩ := delay.exists_ok_of_spec
    (fractional_slope_f64_loop_spec alpha w_first r out half hhalf hlen)
  have hl1' : slope.fractional_slope_f64_loop w_first r out half (libm.powModel_f64 r alpha.neg)
      ((Float.ofBits 4607182418800017408).div
        ((libm.powModel_f64 r alpha.neg).mul (libm.powModel_f64 r alpha.neg))) 0#usize = ok out1 :=
    hl1
  rw [hl1', bind_ok]
  split
  · rename_i hlt
    have hodd : n_pairs.val % 2 = 1 := by scalar_tac
    have hj : half.val < out.val.length := by scalar_tac
    have hl1len : half.val < out1.length := by
      have := congrArg List.length hv1
      simp only [List.length_append, List.length_map, List.length_range, List.length_drop] at this
      simp only [Slice.length]
      omega
    step*
    refine ⟨by scalar_tac, fun h => by scalar_tac, fun h => ?_⟩
    have hc : count.val = half.val + 1 := by scalar_tac
    rw [out2_post, Slice.set_val_eq, hv1, noise.set_append_drop _ _ _ (by simp) hj]
    unfold slopeSections_f64
    simp only [hodd, ↓reduceIte, List.append_assoc, List.singleton_append, hc, hh]
    rw [usize_toFloat_eq_castNat_f64, i2_post]
    rfl
  · rename_i hge
    simp only [WP.spec_ok]
    refine ⟨by scalar_tac, fun h => by scalar_tac, fun h => ?_⟩
    have heven : n_pairs.val % 2 = 0 := by scalar_tac
    have hc : count.val = half.val := by scalar_tac
    rw [hv1]
    unfold slopeSections_f64
    simp only [heven, Nat.zero_ne_one, ↓reduceIte, List.append_nil, hc, hh]

/-! ## The slope from eq. 7 -/

/-- Term `k` of the slope sum in binary64, with `w2 = w * w`:
`w2 / (w2 + Z_k * Z_k) - w2 / (w2 + P_k * P_k)`. -/
def slopeTerm_f64 (alpha w_first r w : Float) (k : ℕ) : Float :=
  w * w / (w * w + zeroAt_f64 alpha w_first r k * zeroAt_f64 alpha w_first r k) -
    w * w / (w * w + poleAt_f64 w_first r k * poleAt_f64 w_first r k)

/-- The slope sum in binary64: from `0.0` (`zero_f64`), `s + slopeTerm_f64 … k` for
`k = 0 .. n-1` in order. -/
def slopeSum_f64 (alpha w_first r : Float) (n : ℕ) (w : Float) : Float :=
  (List.range n).foldl (fun s k => s + slopeTerm_f64 alpha w_first r w k) zero_f64

/-- The slope loop, from `0` and `0.0`, never fails and returns `slopeSum_f64`. -/
theorem fractional_slope_slope_f64_loop_spec (alpha w_first r w : Float) (n : Std.Usize) :
    slope.fractional_slope_slope_f64_loop w_first r n (slopeT_f64 alpha r) (w * w) zero_f64
      0#usize ⦃ fun s => s = slopeSum_f64 alpha w_first r n.val w ⦄ := by
  unfold slope.fractional_slope_slope_f64_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧
      x.1 = (List.range x.2.val).foldl (fun s k => s + slopeTerm_f64 alpha w_first r w k) zero_f64)
  · rintro ⟨s, k⟩ ⟨hk, hs⟩
    simp only at hk hs
    simp only [slope.fractional_slope_slope_f64_loop.body]
    split
    · simp only [libm.math.pow.pow, lift, bind_ok]
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [k1_post, List.range_succ, List.foldl_append, ← hs]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [usize_toFloat_eq_castNat_f64]
      rfl
    · simp only [WP.spec_ok]
      have hkn : k.val = n.val := by scalar_tac
      rw [hs, hkn]
      rfl
  · exact ⟨by simp, rfl⟩

/-- **`fractional_slope_slope_f64` never fails** and returns exactly `slopeSum_f64`: from `0.0`,
for `k = 0 .. n_pairs-1` in order, `s + (w2 / (w2 + Z_k * Z_k) - w2 / (w2 + P_k * P_k))` with
`w2 = w * w`, `P_k` and `Z_k` as in `fractional_slope_f64`. -/
theorem fractional_slope_slope_f64_eq (alpha w_first r : Float) (n_pairs : Std.Usize) (w : Float) :
    slope.fractional_slope_slope_f64 alpha w_first r n_pairs w =
      ok (slopeSum_f64 alpha w_first r n_pairs.val w) := by
  unfold slope.fractional_slope_slope_f64
  simp only [libm.math.pow.pow, bind_ok]
  exact special.eq_ok_of_spec (fractional_slope_slope_f64_loop_spec alpha w_first r w n_pairs)

/-! ## Exact facts in binary64 -/

/-- `1.0` unpacks to the finite positive value `2^52 · 2^-52`. -/
theorem unpack_one_f64 :
    one_f64.toModel.unpack = .finite .positive (2 ^ 52) (-52) (by decide) := by
  rfl

/-- `1.0 / 1.0 = 1.0` in binary64. -/
theorem one_div_one_f64 : one_f64 / one_f64 = one_f64 := by
  decide

/-- **Multiplying by one changes nothing**, in binary64: `x * 1.0 = x` as Lean floats, for every
`x`, NaN, infinities and both zeros included. -/
theorem mul_one_f64 (x : Float) : x * one_f64 = x := by
  by_cases hf : x.isFinite = true
  · by_cases h0 : real_f64 x = 0
    · obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f64 x hf h0
      change Float.ofModel (Float.Model.pack (Float.Model.UnpackedFloat.mul _ x.toModel.unpack
        one_f64.toModel.unpack)) = x
      apply ofModel_pack_eq_of_unpack_f64
      rw [hs, unpack_one_f64]
      cases s <;> rfl
    · obtain ⟨-, hr⟩ := mul_one_exact_f64 x hf
      exact mid_side.eq_of_real_f64_eq _ _ hr (by rw [hr]; exact h0)
  · have hu : x.toModel.unpack.isFinite = false := by
      simpa [Float.isFinite, Float.Model.isFinite] using hf
    change Float.ofModel (Float.Model.pack (Float.Model.UnpackedFloat.mul _ x.toModel.unpack
      one_f64.toModel.unpack)) = x
    apply ofModel_pack_eq_of_unpack_f64
    rw [unpack_one_f64]
    cases hx : x.toModel.unpack with
    | infinity s => cases s <;> rfl
    | notANumber => rfl
    | zero s => rw [hx] at hu; simp [Float.Model.UnpackedFloat.isFinite] at hu
    | finite s m e hm => rw [hx] at hu; simp [Float.Model.UnpackedFloat.isFinite] at hu

/-- `1.0 * x = x` in binary64, for every `x`. -/
theorem one_mul_f64 (x : Float) : one_f64 * x = x := by
  rw [mul_comm_f64]; exact mul_one_f64 x

/-- **Flat when `pow(r, -alpha)` returns `1.0`** (as libm's `pow` does for `alpha = ±0`): every
section's numerator coefficients equal its denominator coefficients, as Lean floats:
`n2 = d2`, `n1 = d1` and `n0 = d0`, for every `w_first`, `r` and `n`. -/
theorem fractional_slope_f64_flat (alpha w_first r : Float) (n : ℕ)
    (ht : libm.powModel_f64 r (-alpha) = one_f64) :
    ∀ s ∈ slopeSections_f64 alpha w_first r n, s.n2 = s.d2 ∧ s.n1 = s.d1 ∧ s.n0 = s.d0 := by
  have ht' : slopeT_f64 alpha r = one_f64 := ht
  intro s hs
  unfold slopeSections_f64 at hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    simp only [pairSection_f64, zeroAt_f64, ht', mul_one_f64, one_div_one_f64, one_mul_f64]
    exact ⟨trivial, trivial, trivial⟩
  · split_ifs at h
    · rw [List.mem_singleton.mp h]
      simp only [singleSection_f64, zeroAt_f64, ht', one_div_one_f64, mul_one_f64, one_mul_f64]
      exact ⟨trivial, trivial, trivial⟩
    · simp at h

/-- A finite product whose exact value is at least `2η` (the smallest subnormal number,
`2^-1074`) is positive, in binary64. -/
theorem real_mul_pos_f64 (x y : Float) (h : (x * y).isFinite = true)
    (hs : 2 * underflowErr_f64 ≤ real_f64 x * real_f64 y) : 0 < real_f64 (x * y) := by
  obtain ⟨hx, hy⟩ := isFinite_of_mul_f64 x y h
  exact pos_of_rounded _ _ _ _ unitRoundoff_f64_le (by rw [underflowErr_f64_eq]; positivity) hs
    (abs_real_mul_sub_le_f64 x y hx hy h)

/-- **Pole sizes are positive**, binary64: when `P_k` is finite and the exact product of the
values of `w_first` and `pow(r, k as f64)` is at least `2η = 2^-1074`, the value of `P_k` is
positive. -/
theorem poleAt_f64_pos (w_first r : Float) (k : ℕ) (h : (poleAt_f64 w_first r k).isFinite = true)
    (hs : 2 * underflowErr_f64 ≤
      real_f64 w_first * real_f64 (libm.powModel_f64 r (castNat_f64 k))) :
    0 < real_f64 (poleAt_f64 w_first r k) :=
  real_mul_pos_f64 _ _ h hs

/-- **Zero sizes are positive**, binary64: when `Z_k` is finite and the exact product of the
values of `P_k` and `t` is at least `2η = 2^-1074`, the value of `Z_k` is positive. -/
theorem zeroAt_f64_pos (alpha w_first r : Float) (k : ℕ)
    (h : (zeroAt_f64 alpha w_first r k).isFinite = true)
    (hs : 2 * underflowErr_f64 ≤ real_f64 (poleAt_f64 w_first r k) * real_f64 (slopeT_f64 alpha r)) :
    0 < real_f64 (zeroAt_f64 alpha w_first r k) :=
  real_mul_pos_f64 _ _ h hs

end conjure_dsp_lib.analog

end
