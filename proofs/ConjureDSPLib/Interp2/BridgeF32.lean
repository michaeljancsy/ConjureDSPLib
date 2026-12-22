module

public import ConjureDSPLib.Interp2.SpecF32
public import ConjureDSPLib.FloatFacts
public import ConjureDSPLib.Cast

/-!
# Polyphase 2x interpolation in f32: zero-stuffing and rounding errors

With `L`, `S` and `n` as in `SpecF32.lean`:

1. `process_f32_eq_zero_stuffed`: for finite taps and a long enough history, every output sample is
   the one that the whole filter gives on the zero-stuffed signal, computed term by term in binary32
   (`direct_f32`), or both are zeros.
2. `process_f32_error`: a finite output sample of `K` terms is within
   `γ·Σ |h[2n + p] · x[m - n]| + 2·K·(1 + γ)·η` of the exact sum, `γ = K·u/(1 - K·u)`.
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange

namespace conjure_dsp_lib.interp2

/-! ## Zeros of either sign -/

/-- `x` is a zero, `+0` or `-0`. -/
def IsZero_f32 (x : Float32) : Prop := ∃ s, x.toModel.unpack = .zero s

/-- `x` and `y` are the same float, or both are zeros, whose signs may differ. -/
def EqOrZeros_f32 (x y : Float32) : Prop := x = y ∨ (IsZero_f32 x ∧ IsZero_f32 y)

/-- The constant `0` is a zero. -/
theorem isZero_zero_f32 : IsZero_f32 0 := ⟨.positive, rfl⟩

/-- A float packed from a zero is a zero. -/
theorem isZero_pack_f32 (s : Float.Model.UnpackedFloat.Sign) :
    IsZero_f32 (Float32.ofModel (Float32.Model.pack (.zero s))) := by
  cases s <;> exact ⟨_, rfl⟩

/-- A finite tap times a zero is a zero. -/
theorem isZero_mul_f32 (t z : Float32) (ht : t.isFinite = true) (hz : IsZero_f32 z) :
    IsZero_f32 (t * z) := by
  obtain ⟨s, hs⟩ := hz
  have ht : t.toModel.unpack.isFinite = true := ht
  change IsZero_f32 (Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.mul _
    t.toModel.unpack z.toModel.unpack)))
  rw [hs]
  cases hu : t.toModel.unpack with
  | zero s' => exact isZero_pack_f32 _
  | finite s' m e hm => exact isZero_pack_f32 _
  | _ => simp [hu, Float.Model.UnpackedFloat.isFinite] at ht

/-- Adding a zero gives the same float, or both are zeros. -/
theorem add_zero_f32 (s z : Float32) (hz : IsZero_f32 z) : EqOrZeros_f32 s (s + z) := by
  obtain ⟨σ, hσ⟩ := hz
  change EqOrZeros_f32 s (Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.add _
    s.toModel.unpack z.toModel.unpack)))
  rw [hσ]
  cases hu : s.toModel.unpack with
  | zero τ =>
    refine Or.inr ⟨⟨τ, hu⟩, ?_⟩
    cases τ <;> cases σ <;> exact isZero_pack_f32 _
  | _ => exact Or.inl (ofModel_pack_eq_of_unpack_f32 s _ hu.symm).symm

/-- Adding to a zero gives the same float, or both are zeros. -/
theorem zero_add_f32 (z s : Float32) (hz : IsZero_f32 z) : EqOrZeros_f32 s (z + s) := by
  obtain ⟨σ, hσ⟩ := hz
  change EqOrZeros_f32 s (Float32.ofModel (Float32.Model.pack (Float.Model.UnpackedFloat.add _
    z.toModel.unpack s.toModel.unpack)))
  rw [hσ]
  cases hu : s.toModel.unpack with
  | zero τ =>
    refine Or.inr ⟨⟨τ, hu⟩, ?_⟩
    cases σ <;> cases τ <;> exact isZero_pack_f32 _
  | _ => exact Or.inl (ofModel_pack_eq_of_unpack_f32 s _ hu.symm).symm

/-- `EqOrZeros_f32` is symmetric. -/
theorem EqOrZeros_f32.symm {x y : Float32} (h : EqOrZeros_f32 x y) : EqOrZeros_f32 y x :=
  h.elim (fun e => Or.inl e.symm) fun ⟨a, b⟩ => Or.inr ⟨b, a⟩

/-- `EqOrZeros_f32` is transitive. -/
theorem EqOrZeros_f32.trans {x y z : Float32} (h : EqOrZeros_f32 x y) (h' : EqOrZeros_f32 y z) :
    EqOrZeros_f32 x z := by
  rcases h with rfl | ⟨a, b⟩
  · exact h'
  · rcases h' with rfl | ⟨-, c⟩
    · exact Or.inr ⟨a, b⟩
    · exact Or.inr ⟨a, c⟩

/-- A zero is related only to zeros. -/
theorem EqOrZeros_f32.isZero {x y : Float32} (h : EqOrZeros_f32 x y) (hx : IsZero_f32 x) :
    IsZero_f32 y := by
  rcases h with rfl | ⟨-, b⟩
  · exact hx
  · exact b

/-! ## The filter at the doubled rate -/

/-- The plain FIR filter `h` at the doubled rate, at output sample `k`, in binary32: with `u` the
signal `S` with a zero after every sample, of which the first `2·L` are the history,
`s = h[0] * u[2L + k]`, then `s = s + h[j] * u[2L + k - j]` for `j = 1, 2, …` below `h.length`. -/
def direct_f32 (h S : List Float32) (L k : ℕ) : Float32 :=
  dot 0 (· * ·) (fun t x s => s + t * x) (fun j => h.getD j 0)
    (fun j => zeroStuffed 0 (fun i => S.getD i 0) (2 * L + k - j)) h.length

/-- An output sample is the plain filter's on the zero-stuffed signal, or both are zeros, for finite
taps and at least `⌈h.length / 2⌉` samples of history. -/
theorem outSample_f32_eq_direct (h S : List Float32) (L k : ℕ)
    (hh : ∀ t ∈ h, t.isFinite = true) (hL : h.length ≤ 2 * L) :
    EqOrZeros_f32 (outSample_f32 h S L k) (direct_f32 h S L k) := by
  have key := dot_zeroStuffed (0 : Float32) (· * ·) (fun t x s => s + t * x) EqOrZeros_f32
    (fun t => t.isFinite = true) (fun _ => Or.inl rfl)
    (fun a ha => Or.inr ⟨isZero_zero_f32, isZero_mul_f32 a 0 ha isZero_zero_f32⟩)
    (fun a s s' ha hs => hs.trans (add_zero_f32 s' _ (isZero_mul_f32 a 0 ha isZero_zero_f32)))
    (fun a b s s' hs => by
      rcases hs with rfl | ⟨h1, h2⟩
      · exact Or.inl rfl
      · exact (zero_add_f32 s _ h1).symm.trans (zero_add_f32 s' _ h2))
    (fun a b s' hs => zero_add_f32 s' _ (hs.isZero isZero_zero_f32))
    (fun j => h.getD j 0) (fun i => S.getD i 0) (L + k / 2) (k % 2) h.length
    (Nat.mod_lt _ (by omega)) (by omega) (fun j hj => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      exact hh _ (List.getElem_mem hj))
  unfold outSample_f32 direct_f32 outSample tapCount
  rw [Nat.min_eq_left (by omega)]
  rwa [show 2 * (L + k / 2) + k % 2 = 2 * L + k by omega] at key

/-- **The same as zero-stuffing and filtering at the doubled rate.** Let `L = history.length`,
`S = history.rotate position ++ input`, every tap of `h` finite and `h.length ≤ 2·L` (a history of
at least `⌈h.length / 2⌉` samples). Then `process_f32` never fails, and each output sample `k`
below `2·min input.length (output.length / 2)` is the float `direct_f32 h S L k`, the plain filter
on the zero-stuffed signal with every operation in binary32, or both are zeros (of either sign).
The samples may be anything, infinities and NaN included. -/
theorem process_f32_eq_zero_stuffed (h history : Slice Float32) (position : Std.Usize)
    (input output : Slice Float32) (hh : ∀ t ∈ h.val, t.isFinite = true)
    (hL : h.length ≤ 2 * history.length) :
    process_f32 h history position input output ⦃ _ _ output' =>
      ∀ k < 2 * min input.length (output.length / 2), ∃ y, output'.val[k]? = some y ∧
        EqOrZeros_f32 y (direct_f32 h.val (history.val.rotate position.val ++ input.val)
          history.length k) ⦄ := by
  apply WP.spec_mono (process_f32_eq h history position input output)
  rintro ⟨history', position', output'⟩ ⟨-, hk, -⟩ k hkn
  exact ⟨_, hk k hkn, outSample_f32_eq_direct _ _ _ _ hh hL⟩

/-! ## The rounding error -/

/-- The value of the constant `0` is 0. -/
theorem real_zero_f32 : real_f32 (0 : Float32) = 0 := by
  rw [real_f32_eq_unpack, show (0 : Float32).toModel.unpack = .zero .positive from rfl,
    Model.unpackedToReal_zero]

/-- A finite binary32 product has finite factors, and is within `u·|a·b| + η` of the exact one. -/
theorem mul_error_f32 (a b : Float32) (h : (a * b).isFinite = true) :
    |real_f32 (a * b) - real_f32 a * real_f32 b| ≤
      unitRoundoff_f32 * |real_f32 a * real_f32 b| + underflowErr_f32 := by
  refine abs_real_mul_sub_le_f32 a b ?_ ?_ h <;>
  · by_contra hc
    have := isFinite_mul_eq_false_f32 a b (by simp_all)
    simp_all

/-- One step `s + a * b` in binary32, when its result is finite: `s` is finite, and the step is
within `u·|s + a·b| + (u + u²)·|a·b| + (2 + u)·η` of the exact one. -/
theorem step_error_f32 (a b s : Float32) (h : (s + a * b).isFinite = true) :
    s.isFinite = true ∧
    |real_f32 (s + a * b) - (real_f32 s + real_f32 a * real_f32 b)| ≤
      unitRoundoff_f32 * |real_f32 s + real_f32 a * real_f32 b| +
        (unitRoundoff_f32 + unitRoundoff_f32 ^ 2) * |real_f32 a * real_f32 b| +
        (2 + unitRoundoff_f32) * underflowErr_f32 := by
  have hs : s.isFinite = true := by
    by_contra hc
    have := isFinite_add_eq_false_f32 s (a * b) (by simp_all)
    simp_all
  have hp : (a * b).isFinite = true := by
    by_contra hc
    have := isFinite_add_eq_false_f32 s (a * b) (by simp_all)
    simp_all
  refine ⟨hs, two_roundings _ _ _ _ _ _ ?_ (mul_error_f32 a b hp)
    (abs_real_add_sub_le_f32 s (a * b) hs hp h)⟩
  rw [unitRoundoff_f32_eq]
  positivity

/-- The error of one output sample (`process_f32_error`). -/
theorem outSample_f32_error (h S : List Float32) (L k : ℕ)
    (hK : (tapCount h.length L (k % 2) : ℝ) * unitRoundoff_f32 < 1)
    (hf : (outSample_f32 h S L k).isFinite = true) :
    |real_f32 (outSample_f32 h S L k) - ∑ n ∈ Finset.range (tapCount h.length L (k % 2)),
        real_f32 (h.getD (2 * n + k % 2) 0) * real_f32 (S.getD (L + k / 2 - n) 0)| ≤
      gamma_real unitRoundoff_f32 (tapCount h.length L (k % 2)) *
        ∑ n ∈ Finset.range (tapCount h.length L (k % 2)),
          |real_f32 (h.getD (2 * n + k % 2) 0) * real_f32 (S.getD (L + k / 2 - n) 0)| +
      2 * tapCount h.length L (k % 2) *
        (1 + gamma_real unitRoundoff_f32 (tapCount h.length L (k % 2))) * underflowErr_f32 := by
  have hu : 0 ≤ unitRoundoff_f32 := by rw [unitRoundoff_f32_eq]; positivity
  unfold outSample_f32 outSample at hf ⊢
  exact dot_error_gamma 0 (· * ·) (fun t x s => s + t * x) real_f32 (fun x => x.isFinite = true)
    unitRoundoff_f32 underflowErr_f32 hu underflowErr_f32_nonneg real_zero_f32
    (fun a b h => mul_error_f32 a b h) (fun a b s h => step_error_f32 a b s h)
    (fun n => h.getD (2 * n + k % 2) 0)
    (fun n => S.getD (L + k / 2 - n) 0) (tapCount h.length L (k % 2)) hK hf

/-- **The rounding error of each output.** Let `L = history.length`,
`S = history.rotate position ++ input`, and for output sample `k` below
`2·min input.length (output.length / 2)` let `p = k mod 2`, `m = ⌊k/2⌋` and
`K = min ⌈(h.length - p)/2⌉ L` (`tapCount`), the number of taps used. `process_f32` never fails, and
when the output sample `y` is finite and `K·u < 1`,
`|y - Σ h[2n + p]·S[L + m - n]| ≤ γ·Σ |h[2n + p]·S[L + m - n]| + 2·K·(1 + γ)·η`, both sums exact and
over `n < K`, with `γ = K·u/(1 - K·u)` (`gamma_real`), `u = 2^-24` and `η = 2^-150`. -/
theorem process_f32_error (h history : Slice Float32) (position : Std.Usize)
    (input output : Slice Float32) :
    process_f32 h history position input output ⦃ _ _ output' =>
      ∀ k < 2 * min input.length (output.length / 2), ∃ y, output'.val[k]? = some y ∧
        (y.isFinite = true →
          (tapCount h.length history.length (k % 2) : ℝ) * unitRoundoff_f32 < 1 →
          |real_f32 y - ∑ n ∈ Finset.range (tapCount h.length history.length (k % 2)),
              real_f32 (h.val.getD (2 * n + k % 2) 0) *
                real_f32 ((history.val.rotate position.val ++ input.val).getD
                  (history.length + k / 2 - n) 0)| ≤
            gamma_real unitRoundoff_f32 (tapCount h.length history.length (k % 2)) *
              ∑ n ∈ Finset.range (tapCount h.length history.length (k % 2)),
                |real_f32 (h.val.getD (2 * n + k % 2) 0) *
                  real_f32 ((history.val.rotate position.val ++ input.val).getD
                    (history.length + k / 2 - n) 0)| +
            2 * tapCount h.length history.length (k % 2) *
              (1 + gamma_real unitRoundoff_f32 (tapCount h.length history.length (k % 2))) *
              underflowErr_f32) ⦄ := by
  apply WP.spec_mono (process_f32_eq h history position input output)
  rintro ⟨history', position', output'⟩ ⟨-, hk, -⟩ k hkn
  exact ⟨_, hk k hkn, fun hf hK => outSample_f32_error _ _ _ _ hK hf⟩

end conjure_dsp_lib.interp2

end
