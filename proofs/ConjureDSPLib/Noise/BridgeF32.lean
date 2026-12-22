module

public import ConjureDSPLib.Noise.SpecF32
public import ConjureDSPLib.Gain.BridgeF32
public import ConjureDSPLib.MidSide.BridgeF32
public import ConjureDSPLib.Cast

/-!
# Noise in f32: exact values

The real values of `next_f32`'s results (`noise_f32`, `SpecF32.lean`), and `add_f32` with a zero
level. This file proves:

1. `real_noise_f32`: for an output `r < 2^15`, `noise_f32 r` is finite and its value is exactly
   `noise_real r = (r - 16384)/16384`: each of the three operations is exact.
   `noise_f32_range`: so `-1 ≤ noise < 1`, and it is a whole multiple of `1/16384`.
2. `next_f32_exact`: the value `next_f32` returns is exactly `noise_real` of the new state's
   output, for any state.
3. `add_f32_zero_level`: with a finite `level` of value 0 (`+0` or `-0`), `add_f32` leaves every
   sample that is not `-0` exactly as it was (as a Lean `Float32`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open FloatLib FloatLib.Floats FloatLib.Floats.ExecFloat.Binary
open FloatLib.Floats.Formats FloatLib.Floats.Formats.BinaryInterchange
open conjure_dsp_lib.gain conjure_dsp_lib.mid_side

namespace conjure_dsp_lib.noise

/-- The constant 16384 is finite. -/
theorem c16384_isFinite_f32 : c16384_f32.isFinite = true := by decide

/-- The constant 16384 has the value 16384. -/
theorem real_c16384_f32 : real_f32 c16384_f32 = 16384 := by
  have h : Model.toDyadic? (toModel (ofFloat32 c16384_f32 : Binary32)) =
      some ⟨false, 2 ^ 23, -9⟩ := by decide
  unfold real_f32 toReal
  rw [Model.toReal_eq, h]
  simp [Numerics.Dyadic.toReal, Numerics.Dyadic.signedSignificand]
  norm_num

/-- **Exact noise values, f32.** For an output `r < 2^15`, `noise_f32 r` is finite and its value
is exactly `(r - 16384)/16384`. -/
theorem real_noise_f32 (r : ℕ) (hr : r < 2 ^ 15) :
    (noise_f32 r).isFinite = true ∧ real_f32 (noise_f32 r) = noise_real r := by
  have hc1 : (castNat_f32 r).isFinite = true := isFinite_castNat_f32 r (by omega)
  have hc2 : real_f32 (castNat_f32 r) = r := real_castNat_f32 r (by omega)
  have hrr : (r : ℝ) < 32768 := by exact_mod_cast (show r < 32768 by simpa using hr)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hmax : (32768 : ℝ) ≤ maxFinite_f32 := by
    have h1 : (2 : ℝ) ^ 15 ≤ 2 ^ 124 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h2 := maxFinite_f32_ge
    have h3 : (0 : ℝ) ≤ 2 ^ 124 := by positivity
    have h4 : (2 : ℝ) ^ 15 = 32768 := by norm_num
    generalize (2 : ℝ) ^ 1020 = B at h1 h2 h3
    linarith
  -- The difference `r - 16384` is a small whole number, so it is computed exactly.
  have hsub := sub_exact_f32 (castNat_f32 r) c16384_f32 hc1 c16384_isFinite_f32 (by
      rw [hc2, real_c16384_f32]
      have := genericFormat_int_mul_zpow FloatFormat.binary32 ((r : ℤ) - 16384) 0 (by
        rw [fracWidth_f32]
        rw [abs_le]; constructor <;> push_cast <;> omega) (by rw [minSubnormalExponent_f32]; omega)
      simpa using this) (by
      rw [hc2, real_c16384_f32, abs_le]
      constructor <;> nlinarith)
  obtain ⟨hsf, hsv⟩ := hsub
  rw [hc2, real_c16384_f32] at hsv
  -- Dividing by 16384 = 2^14 is exact.
  have hq : |real_f32 (castNat_f32 r - c16384_f32) / real_f32 c16384_f32| ≤ maxFinite_f32 := by
    rw [hsv, real_c16384_f32, abs_le]
    constructor
    · rw [le_div_iff₀ (by norm_num)]; nlinarith
    · rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hdf := isFinite_div_f32 _ _ hsf c16384_isFinite_f32 (by rw [real_c16384_f32]; norm_num) hq
  refine ⟨hdf, ?_⟩
  unfold noise_f32
  rw [real_div_f32 _ _ hsf c16384_isFinite_f32 hdf, hsv, real_c16384_f32]
  have hg : Flocq.genericFormat Numerics.binaryRadix (Model.fexpOf FloatFormat.binary32)
      (((r : ℝ) - 16384) / 16384) := by
    have := genericFormat_int_mul_zpow FloatFormat.binary32 ((r : ℤ) - 16384) (-14) (by
        rw [fracWidth_f32]
        rw [abs_le]; constructor <;> push_cast <;> omega) (by rw [minSubnormalExponent_f32]; omega)
    have e : (((r : ℤ) - 16384 : ℤ) : ℝ) * 2 ^ (-14 : ℤ) = ((r : ℝ) - 16384) / 16384 := by
      push_cast
      rw [zpow_neg, zpow_ofNat]
      norm_num
      ring
    rwa [e] at this
  rw [Model.roundAt_of_genericFormat _ hg]
  rfl

/-- The noise value of an output `r < 2^15`, in binary32, is in `[-1, 1)` and is a whole
multiple of `1/16384`. -/
theorem noise_f32_range (r : ℕ) (hr : r < 2 ^ 15) :
    -1 ≤ real_f32 (noise_f32 r) ∧ real_f32 (noise_f32 r) < 1 ∧
      16384 * real_f32 (noise_f32 r) = ((r : ℤ) - 16384 : ℤ) := by
  rw [(real_noise_f32 r hr).2]
  exact ⟨(noise_real_range r hr).1, (noise_real_range r hr).2, noise_real_mul r⟩

/-- **`next_f32` returns the exact noise value**, for any state `st`: a finite value of exactly
`(r - 16384)/16384`, with `r` the output of the new state. -/
theorem next_f32_exact (st : LcgState) :
    ∃ v st', next_f32 st = ok (v, st') ∧ st'.s.val = lcgStep st.s.val ∧ v.isFinite = true ∧
      real_f32 v = noise_real (out (lcgStep st.s.val)) := by
  obtain ⟨st', h, hs⟩ := next_f32_eq st
  have hr := out_lt _ (lcgStep_lt st.s.val)
  exact ⟨_, st', h, hs, (real_noise_f32 _ hr).1, (real_noise_f32 _ hr).2⟩

/-- A finite binary32 number of value 0 is a zero (`+0` or `-0`). -/
theorem unpack_eq_zero_of_real_f32 (x : Float32) (hx : x.isFinite = true) (h : real_f32 x = 0) :
    ∃ σ, x.toModel.unpack = .zero σ := by
  rw [real_f32_eq_unpack] at h
  simp only [Float32.isFinite, Float32.Model.isFinite] at hx
  cases hu : x.toModel.unpack with
  | zero σ => exact ⟨σ, rfl⟩
  | finite s m e hm =>
    rw [hu, Model.unpackedToReal_finite] at h
    exfalso
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm
    have hp : (0 : ℝ) < Formats.Flocq.bpow Numerics.binaryRadix e := by
      rw [Formats.Flocq.bpow_binaryRadix]; exact zpow_pos (by norm_num) e
    split_ifs at h <;> nlinarith
  | infinity s => simp [hu, Float.Model.UnpackedFloat.isFinite] at hx
  | notANumber => simp [hu, Float.Model.UnpackedFloat.isFinite] at hx

/-- A zero times a finite number is a zero. -/
theorem unpack_mul_zero_f32 (z v : Float32) (σ : Float.Model.UnpackedFloat.Sign)
    (hz : z.toModel.unpack = .zero σ) (hv : v.isFinite = true) :
    ∃ τ, (z * v).toModel.unpack = .zero τ := by
  show ∃ τ, (Float32.Model.pack (Float.Model.UnpackedFloat.mul Float.Model.Format.binary32
    z.toModel.unpack v.toModel.unpack)).unpack = _
  rw [unpack_pack_f32, hz]
  simp only [Float32.isFinite, Float32.Model.isFinite] at hv
  cases h : v.toModel.unpack <;>
    simp_all [Float.Model.UnpackedFloat.mul, Float.Model.UnpackedFloat.isFinite]

/-- **A zero level adds nothing, f32.** With `level` finite and of value 0 (`+0` or `-0`),
`add_f32` never fails and leaves every sample `x` that is not `-0` (bits `0x80000000`)
exactly as it was. -/
theorem add_f32_zero_level (level : Float32) (st : LcgState) (buf : Slice Float32)
    (hl : level.isFinite = true) (h0 : real_f32 level = 0) :
    add_f32 level st buf ⦃ fun r => ∀ (i : ℕ) (x : Float32), buf.val[i]? = some x →
      x.toBits ≠ 0x80000000 → r.2.val[i]? = some x ⦄ := by
  apply WP.spec_mono (add_f32_spec level st buf)
  rintro ⟨st', b'⟩ ⟨-, hb⟩ i x hx hneg
  obtain ⟨σ, hσ⟩ := unpack_eq_zero_of_real_f32 level hl h0
  have hi : i < buf.val.length := by
    rcases Nat.lt_or_ge i buf.val.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hx; cases hx
  have hix : buf.val[i] = x := by
    rw [List.getElem?_eq_getElem hi] at hx; exact Option.some.inj hx
  have hn : i < (noiseList_f32 st.s.val buf.length).length := by
    rw [length_noiseList_f32]; exact hi
  simp only at hb
  rw [hb, List.getElem?_zipWith, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hn]
  simp only [Option.some.injEq, hix]
  have hv : (noiseList_f32 st.s.val buf.length)[i].isFinite = true := by
    simp only [noiseList_f32, List.getElem_map, List.getElem_range]
    exact (real_noise_f32 _ (out_lt _ (lcgStep_iterate_succ_lt _ _))).1
  obtain ⟨τ, hτ⟩ := unpack_mul_zero_f32 level _ σ hσ hv
  exact add_zero_of_ne_negZero_f32 _ _ τ hτ hneg

end conjure_dsp_lib.noise

end
