module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Analog.Slope
public import ConjureDSPLib.Analog.BridgeF32
public import ConjureDSPLib.Complex.BridgeF32
public import ConjureDSPLib.Gain.SpecF32
public import ConjureDSPLib.Noise.Basic
public import ConjureDSPLib.Special.Basic
public import ConjureDSPLib.Delay.InterpInputF32

/-!
# Constant-slope filters in f32: what the translated Rust does

About `fractional_slope_f32` and `fractional_slope_slope_f32` from `src/analog/slope.rs`, as Aeneas
translated them, each operation in Lean's `Float32` (IEEE binary32), with libm's `powf` the unknown
function `libm.powModel_f32`. With `t = powf(r, -alpha)` (`slopeT_f32`),
`P_k = w_first * powf(r, k as f32)` (`poleAt_f32`) and `Z_k = P_k * t` (`zeroAt_f32`), this file
proves:

1. `fractional_slope_f32_spec`: `fractional_slope_f32` never fails, for any arguments; it returns
   `n_pairs / 2 + n_pairs % 2`; when `out` is shorter than that, `out` is unchanged; otherwise the
   first sections of `out` become `slopeSections_f32` (pair sections `pairSection_f32` for pairs
   `2i` and `2i + 1`, then `singleSection_f32` for pair `n_pairs - 1` when `n_pairs` is odd) and
   the rest are unchanged.
2. `fractional_slope_slope_f32_eq`: `fractional_slope_slope_f32` never fails and returns exactly
   `slopeSum_f32`: from `0.0`, for `k = 0 .. n_pairs-1` in order,
   `s + (w2 / (w2 + Z_k * Z_k) - w2 / (w2 + P_k * P_k))` with `w2 = w * w`.
3. `mul_one_f32`, `one_mul_f32`: `x * 1.0 = x` and `1.0 * x = x` for every `x`, NaN, infinities
   and signed zeros included.
4. `fractional_slope_f32_flat`: when `powf(r, -alpha)` returns exactly `1.0`, every section's
   numerator coefficients equal its denominator coefficients, as Lean floats.
5. `poleAt_f32_pos`, `zeroAt_f32_pos`: with `w_first`, `powf(r, k as f32)` and `t` finite and
   positive and `P_k`, `Z_k` finite, each is positive unless the exact product is below `2η`, the
   smallest subnormal number `2^-149`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex conjure_dsp_lib.gain

namespace conjure_dsp_lib.analog

/-- `t = powf(r, -alpha)` in binary32, with libm's `powf` the unknown `libm.powModel_f32`. -/
def slopeT_f32 (alpha r : Float32) : Float32 := libm.powModel_f32 r (-alpha)

/-- `P_k = w_first * powf(r, k as f32)` in binary32. -/
def poleAt_f32 (w_first r : Float32) (k : ℕ) : Float32 := w_first * libm.powModel_f32 r (castNat_f32 k)

/-- `Z_k = P_k * t` in binary32. -/
def zeroAt_f32 (alpha w_first r : Float32) (k : ℕ) : Float32 :=
  poleAt_f32 w_first r k * slopeT_f32 alpha r

/-- The section of pairs `k` and `k + 1` in binary32, with `c = 1.0 / (t * t)`:
`n2 = c`, `n1 = c * (Z_k + Z_(k+1))`, `n0 = c * (Z_k * Z_(k+1))`, `d2 = 1.0`,
`d1 = P_k + P_(k+1)`, `d0 = P_k * P_(k+1)`. -/
def pairSection_f32 (alpha w_first r : Float32) (k : ℕ) : SectionF32 where
  n2 := one_f32 / (slopeT_f32 alpha r * slopeT_f32 alpha r)
  n1 := one_f32 / (slopeT_f32 alpha r * slopeT_f32 alpha r) *
    (zeroAt_f32 alpha w_first r k + zeroAt_f32 alpha w_first r (k + 1))
  n0 := one_f32 / (slopeT_f32 alpha r * slopeT_f32 alpha r) *
    (zeroAt_f32 alpha w_first r k * zeroAt_f32 alpha w_first r (k + 1))
  d2 := one_f32
  d1 := poleAt_f32 w_first r k + poleAt_f32 w_first r (k + 1)
  d0 := poleAt_f32 w_first r k * poleAt_f32 w_first r (k + 1)

/-- The section of pair `k` alone in binary32, with `g = 1.0 / t`: `n2 = 0.0`, `n1 = g`,
`n0 = g * Z_k`, `d2 = 0.0`, `d1 = 1.0`, `d0 = P_k`. -/
def singleSection_f32 (alpha w_first r : Float32) (k : ℕ) : SectionF32 where
  n2 := zero_f32
  n1 := one_f32 / slopeT_f32 alpha r
  n0 := one_f32 / slopeT_f32 alpha r * zeroAt_f32 alpha w_first r k
  d2 := zero_f32
  d1 := one_f32
  d0 := poleAt_f32 w_first r k

/-- The sections for `n` pairs in binary32: `pairSection_f32` of pairs `2i` and `2i + 1` for
`i < n / 2`, then `singleSection_f32` of pair `n - 1` when `n` is odd. -/
def slopeSections_f32 (alpha w_first r : Float32) (n : ℕ) : List SectionF32 :=
  (List.range (n / 2)).map (fun i => pairSection_f32 alpha w_first r (2 * i)) ++
    (if n % 2 = 1 then [singleSection_f32 alpha w_first r (n - 1)] else [])

/-- `slopeSections_f32` has `n / 2 + n % 2` sections. -/
theorem length_slopeSections_f32 (alpha w_first r : Float32) (n : ℕ) :
    (slopeSections_f32 alpha w_first r n).length = n / 2 + n % 2 := by
  unfold slopeSections_f32
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- The pair loop, from `0`: never fails; with `2 * half` at most `usize::MAX` and `half` at most
the slice's length, the first `half` sections become the pair sections and the rest are
unchanged. -/
theorem fractional_slope_f32_loop_spec (alpha w_first r : Float32) (out : Slice SectionF32)
    (half : Std.Usize) (hhalf : 2 * half.val ≤ Std.Usize.max) (hlen : half.val ≤ out.length) :
    slope.fractional_slope_f32_loop w_first r out half (slopeT_f32 alpha r)
      (one_f32 / (slopeT_f32 alpha r * slopeT_f32 alpha r)) 0#usize ⦃ fun o =>
      o.val = (List.range half.val).map (fun i => pairSection_f32 alpha w_first r (2 * i)) ++
        out.val.drop half.val ⦄ := by
  unfold slope.fractional_slope_f32_loop
  apply loop.spec_decr_nat (fun x => half.val - x.2.val)
    (fun x => x.1.length = out.length ∧ x.2.val ≤ half.val ∧
      x.1.val = (List.range x.2.val).map (fun i => pairSection_f32 alpha w_first r (2 * i)) ++
        out.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [slope.fractional_slope_f32_loop.body]
    split
    · rename_i hlt
      simp only [libm.math.powf.powf, lift, bind_ok]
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
        rw [usize_toFloat32_eq_castNat_f32, usize_toFloat32_eq_castNat_f32, i1_post, k_post]
        rfl
      · scalar_tac
    · rename_i hge
      simp only [WP.spec_ok]
      have hjn : j.val = half.val := by scalar_tac
      rw [ho, hjn]
  · exact ⟨rfl, by simp, by simp⟩

/-- **`fractional_slope_f32` never fails**, for any arguments: it returns
`n_pairs / 2 + n_pairs % 2`; when `out` is shorter than that, `out` comes back unchanged;
otherwise the first sections of `out` become `slopeSections_f32 alpha w_first r n_pairs` and the
rest are unchanged. -/
theorem fractional_slope_f32_spec (alpha w_first r : Float32) (n_pairs : Std.Usize)
    (out : Slice SectionF32) :
    slope.fractional_slope_f32 alpha w_first r n_pairs out ⦃ fun res =>
      res.1.val = n_pairs.val / 2 + n_pairs.val % 2 ∧
      (out.length < res.1.val → res.2 = out) ∧
      (res.1.val ≤ out.length →
        res.2.val = slopeSections_f32 alpha w_first r n_pairs.val ++ out.val.drop res.1.val) ⦄ := by
  unfold slope.fractional_slope_f32
  simp only [libm.math.powf.powf, lift, bind_ok]
  step*
  have hhalf : 2 * half.val ≤ Std.Usize.max := by scalar_tac
  have hlen : half.val ≤ out.length := by scalar_tac
  have hh : half.val = n_pairs.val / 2 := by scalar_tac
  obtain ⟨out1, hl1, hv1⟩ := delay.exists_ok_of_spec
    (fractional_slope_f32_loop_spec alpha w_first r out half hhalf hlen)
  have hl1' : slope.fractional_slope_f32_loop w_first r out half (libm.powModel_f32 r alpha.neg)
      ((Float32.ofBits 1065353216).div
        ((libm.powModel_f32 r alpha.neg).mul (libm.powModel_f32 r alpha.neg))) 0#usize = ok out1 :=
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
    unfold slopeSections_f32
    simp only [hodd, ↓reduceIte, List.append_assoc, List.singleton_append, hc, hh]
    rw [usize_toFloat32_eq_castNat_f32, i2_post]
    rfl
  · rename_i hge
    simp only [WP.spec_ok]
    refine ⟨by scalar_tac, fun h => by scalar_tac, fun h => ?_⟩
    have heven : n_pairs.val % 2 = 0 := by scalar_tac
    have hc : count.val = half.val := by scalar_tac
    rw [hv1]
    unfold slopeSections_f32
    simp only [heven, Nat.zero_ne_one, ↓reduceIte, List.append_nil, hc, hh]

/-! ## The slope from eq. 7 -/

/-- Term `k` of the slope sum in binary32, with `w2 = w * w`:
`w2 / (w2 + Z_k * Z_k) - w2 / (w2 + P_k * P_k)`. -/
def slopeTerm_f32 (alpha w_first r w : Float32) (k : ℕ) : Float32 :=
  w * w / (w * w + zeroAt_f32 alpha w_first r k * zeroAt_f32 alpha w_first r k) -
    w * w / (w * w + poleAt_f32 w_first r k * poleAt_f32 w_first r k)

/-- The slope sum in binary32: from `0.0` (`zero_f32`), `s + slopeTerm_f32 … k` for
`k = 0 .. n-1` in order. -/
def slopeSum_f32 (alpha w_first r : Float32) (n : ℕ) (w : Float32) : Float32 :=
  (List.range n).foldl (fun s k => s + slopeTerm_f32 alpha w_first r w k) zero_f32

/-- The slope loop, from `0` and `0.0`, never fails and returns `slopeSum_f32`. -/
theorem fractional_slope_slope_f32_loop_spec (alpha w_first r w : Float32) (n : Std.Usize) :
    slope.fractional_slope_slope_f32_loop w_first r n (slopeT_f32 alpha r) (w * w) zero_f32
      0#usize ⦃ fun s => s = slopeSum_f32 alpha w_first r n.val w ⦄ := by
  unfold slope.fractional_slope_slope_f32_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧
      x.1 = (List.range x.2.val).foldl (fun s k => s + slopeTerm_f32 alpha w_first r w k) zero_f32)
  · rintro ⟨s, k⟩ ⟨hk, hs⟩
    simp only at hk hs
    simp only [slope.fractional_slope_slope_f32_loop.body]
    split
    · simp only [libm.math.powf.powf, lift, bind_ok]
      step*
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [k1_post, List.range_succ, List.foldl_append, ← hs]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [usize_toFloat32_eq_castNat_f32]
      rfl
    · simp only [WP.spec_ok]
      have hkn : k.val = n.val := by scalar_tac
      rw [hs, hkn]
      rfl
  · exact ⟨by simp, rfl⟩

/-- **`fractional_slope_slope_f32` never fails** and returns exactly `slopeSum_f32`: from `0.0`,
for `k = 0 .. n_pairs-1` in order, `s + (w2 / (w2 + Z_k * Z_k) - w2 / (w2 + P_k * P_k))` with
`w2 = w * w`, `P_k` and `Z_k` as in `fractional_slope_f32`. -/
theorem fractional_slope_slope_f32_eq (alpha w_first r : Float32) (n_pairs : Std.Usize) (w : Float32) :
    slope.fractional_slope_slope_f32 alpha w_first r n_pairs w =
      ok (slopeSum_f32 alpha w_first r n_pairs.val w) := by
  unfold slope.fractional_slope_slope_f32
  simp only [libm.math.powf.powf, bind_ok]
  exact special.eq_ok_of_spec (fractional_slope_slope_f32_loop_spec alpha w_first r w n_pairs)

/-! ## Exact facts in binary32 -/

/-- `1.0` unpacks to the finite positive value `2^23 · 2^-23`. -/
theorem unpack_one_f32 :
    one_f32.toModel.unpack = .finite .positive (2 ^ 23) (-23) (by decide) := by
  rfl

/-- `1.0 / 1.0 = 1.0` in binary32. -/
theorem one_div_one_f32 : one_f32 / one_f32 = one_f32 := by
  decide

/-- **Multiplying by one changes nothing**, in binary32: `x * 1.0 = x` as Lean floats, for every
`x`, NaN, infinities and both zeros included. -/
theorem mul_one_f32 (x : Float32) : x * one_f32 = x := by
  by_cases hf : x.isFinite = true
  · by_cases h0 : real_f32 x = 0
    · obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f32 x hf h0
      change Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.mul _ x.toModel.unpack
        one_f32.toModel.unpack)) = x
      apply ofModel_pack_eq_of_unpack_f32
      rw [hs, unpack_one_f32]
      cases s <;> rfl
    · obtain ⟨-, hr⟩ := mul_one_exact_f32 x hf
      exact mid_side.eq_of_real_f32_eq _ _ hr (by rw [hr]; exact h0)
  · have hu : x.toModel.unpack.isFinite = false := by
      simpa [Float32.isFinite, Float32.Model.isFinite] using hf
    change Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.mul _ x.toModel.unpack
      one_f32.toModel.unpack)) = x
    apply ofModel_pack_eq_of_unpack_f32
    rw [unpack_one_f32]
    cases hx : x.toModel.unpack with
    | infinity s => cases s <;> rfl
    | notANumber => rfl
    | zero s => rw [hx] at hu; simp [Float.Model.UnpackedFloat.isFinite] at hu
    | finite s m e hm => rw [hx] at hu; simp [Float.Model.UnpackedFloat.isFinite] at hu

/-- `1.0 * x = x` in binary32, for every `x`. -/
theorem one_mul_f32 (x : Float32) : one_f32 * x = x := by
  rw [mul_comm_f32]; exact mul_one_f32 x

/-- **Flat when `powf(r, -alpha)` returns `1.0`** (as libm's `powf` does for `alpha = ±0`): every
section's numerator coefficients equal its denominator coefficients, as Lean floats:
`n2 = d2`, `n1 = d1` and `n0 = d0`, for every `w_first`, `r` and `n`. -/
theorem fractional_slope_f32_flat (alpha w_first r : Float32) (n : ℕ)
    (ht : libm.powModel_f32 r (-alpha) = one_f32) :
    ∀ s ∈ slopeSections_f32 alpha w_first r n, s.n2 = s.d2 ∧ s.n1 = s.d1 ∧ s.n0 = s.d0 := by
  have ht' : slopeT_f32 alpha r = one_f32 := ht
  intro s hs
  unfold slopeSections_f32 at hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
    simp only [pairSection_f32, zeroAt_f32, ht', mul_one_f32, one_div_one_f32, one_mul_f32]
    exact ⟨trivial, trivial, trivial⟩
  · split_ifs at h
    · rw [List.mem_singleton.mp h]
      simp only [singleSection_f32, zeroAt_f32, ht', one_div_one_f32, mul_one_f32, one_mul_f32]
      exact ⟨trivial, trivial, trivial⟩
    · simp at h

/-- A finite product whose exact value is at least `2η` (the smallest subnormal number,
`2^-149`) is positive, in binary32. -/
theorem real_mul_pos_f32 (x y : Float32) (h : (x * y).isFinite = true)
    (hs : 2 * underflowErr_f32 ≤ real_f32 x * real_f32 y) : 0 < real_f32 (x * y) := by
  obtain ⟨hx, hy⟩ := isFinite_of_mul_f32 x y h
  exact pos_of_rounded _ _ _ _ unitRoundoff_f32_le (by rw [underflowErr_f32_eq]; positivity) hs
    (abs_real_mul_sub_le_f32 x y hx hy h)

/-- **Pole sizes are positive**, binary32: when `P_k` is finite and the exact product of the
values of `w_first` and `powf(r, k as f32)` is at least `2η = 2^-149`, the value of `P_k` is
positive. -/
theorem poleAt_f32_pos (w_first r : Float32) (k : ℕ) (h : (poleAt_f32 w_first r k).isFinite = true)
    (hs : 2 * underflowErr_f32 ≤
      real_f32 w_first * real_f32 (libm.powModel_f32 r (castNat_f32 k))) :
    0 < real_f32 (poleAt_f32 w_first r k) :=
  real_mul_pos_f32 _ _ h hs

/-- **Zero sizes are positive**, binary32: when `Z_k` is finite and the exact product of the
values of `P_k` and `t` is at least `2η = 2^-149`, the value of `Z_k` is positive. -/
theorem zeroAt_f32_pos (alpha w_first r : Float32) (k : ℕ)
    (h : (zeroAt_f32 alpha w_first r k).isFinite = true)
    (hs : 2 * underflowErr_f32 ≤ real_f32 (poleAt_f32 w_first r k) * real_f32 (slopeT_f32 alpha r)) :
    0 < real_f32 (zeroAt_f32 alpha w_first r k) :=
  real_mul_pos_f32 _ _ h hs

end conjure_dsp_lib.analog

end
