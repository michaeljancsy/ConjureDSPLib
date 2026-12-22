module

public import ConjureDSPLib.Limiter.OpsF32

/-!
# The limiter in f32: how far rounding can take an output above the threshold

About the functions of `ModelF32.lean`, which `SpecF32.lean` proves are what the Rust computes.
Write `T`, `a`, `aᵣ` and `β` for the values of the settings, `L ≥ 1` for the number of buffer
elements in use, `u = 2^-24` and `η = 2^-150`. `SettingsF32` lists the conditions: `T` finite and
at least 0, `0 < a ≤ 1`, `0 ≤ aᵣ ≤ a`, `0 ≤ β < 1`, `β = 0` if `a = 1`, all finite, and
`(1 - a)^L - β ≤ ρ·(1 - β)` for some `0 ≤ ρ ≤ 1`, which says how far `β` may be below its exact
value. This file proves:

1. For one sample: `clipControl_f32_ge` (the clipping control gives at least the size of the sample,
   and at least what the look-ahead needs, less rounding errors), `levelStep_f32_ge` (the same for
   an update of the level), `levelStep_f32_inf` (a level that has overflowed to `+∞` stays there),
   `gainFor_f32_range` (the gain is between 0 and 1, and 0 for a level of `+∞`),
   `windowMax_f32_spec` (the max filter returns one of its values, and none is above it).
2. `InvF32`, what holds between samples: element `(p + i) mod L` of the buffers has `i` more
   updates to go, and by then the level will have reached its size, up to rounding.
   `InvF32.start`, `InvF32.step`: it holds at the start and is kept by every finite sample.
3. `InvF32.out`, `runMem_f32_bound`: every output `y` is finite with
   `(1 - ((4L + 7)·u + ρ))·|y| ≤ T + (3L + 4 + 2M)·η` for inputs at most `M` in size.
4. `runMem_f32_zero`: with no storage (`L = 0`) the outputs are those for `L = 1`.

Overflow is allowed for: a detector input or a level too large for binary32 is `+∞`, never NaN,
and from then on the gain is 0.
-/

@[expose] public section

namespace conjure_dsp_lib.limiter

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open complex (one_f32 zero_f32 one_isFinite_f32 zero_isFinite_f32 real_f32_one real_f32_zero)

/-- The settings the bound holds for: `T` finite and at least 0, `0 < a ≤ 1`, `0 ≤ ar ≤ a`,
`0 ≤ β < 1`, `β = 0` if `a = 1`, all of them finite, and `(1 - a)^L - β ≤ ρ·(1 - β)` with
`0 ≤ ρ ≤ 1`. -/
structure SettingsF32 (T a ar β : Float32) (L : ℕ) (ρ : ℝ) : Prop where
  threshold_finite : T.isFinite = true
  threshold_nonneg : 0 ≤ real_f32 T
  a_finite : a.isFinite = true
  a_pos : 0 < real_f32 a
  a_le_one : real_f32 a ≤ 1
  ar_finite : ar.isFinite = true
  ar_nonneg : 0 ≤ real_f32 ar
  ar_le : real_f32 ar ≤ real_f32 a
  beta_finite : β.isFinite = true
  beta_nonneg : 0 ≤ real_f32 β
  beta_lt_one : real_f32 β < 1
  /-- With `a = 1` the detector forgets its past, and `β` must be 0. -/
  beta_of_one : real_f32 a = 1 → real_f32 β = 0
  rho_nonneg : 0 ≤ ρ
  rho_le_one : ρ ≤ 1
  rho : (1 - real_f32 a) ^ L - real_f32 β ≤ ρ * (1 - real_f32 β)

variable {T a ar β : Float32} {L : ℕ} {ρ : ℝ}

/-! ## One operation of the limiter at a time -/

/-- Binary32's largest finite value is at least 1. -/
theorem one_le_maxFinite_f32 : 1 ≤ maxFinite_f32 :=
  one_le_two.trans mid_side.two_le_maxFinite_f32

/-- The size of a finite sample is finite, with the absolute value of the sample. -/
theorem size_f32_real {x : Float32} (hx : x.isFinite = true) :
    (size_f32 x).isFinite = true ∧ real_f32 (size_f32 x) = |real_f32 x| := by
  unfold size_f32
  have h := special.lt_iff_real_f32 _ _ hx zero_isFinite_f32
  rw [real_f32_zero] at h
  split_ifs with h1
  · exact ⟨isFinite_neg_f32 x hx, by rw [real_neg_f32 x hx, abs_of_neg (h.mp h1)]⟩
  · exact ⟨hx, by rw [abs_of_nonneg (not_lt.mp (fun h2 => h1 (h.mpr h2)))]⟩

/-- **The clipping control.** For a finite size `ax ≥ 0` and a finite level `e ≥ 0`, the detector
input `C` is `+∞` or finite, at least `ax`, and with
`(1 - β)·C + β·e ≥ (1 - 4u)·ax - 3η`. With `β = 0` it is finite. -/
theorem clipControl_f32_ge {ax e : Float32} (hs : SettingsF32 T a ar β L ρ)
    (hax : ax.isFinite = true) (hax0 : 0 ≤ real_f32 ax) (he : e.isFinite = true)
    (he0 : 0 ≤ real_f32 e) :
    AtLeast_f32 (real_f32 ax) (clipControl_f32 ax e β) ∧
      ((clipControl_f32 ax e β).isFinite = true →
        (1 - 4 * unitRoundoff_f32) * real_f32 ax - 3 * underflowErr_f32 ≤
          (1 - real_f32 β) * real_f32 (clipControl_f32 ax e β) + real_f32 β * real_f32 e) ∧
      (real_f32 β = 0 → (clipControl_f32 ax e β).isFinite = true) := by
  have hu0 := unitRoundoff_f32_nonneg
  have hu1 := unitRoundoff_f32_le
  have hη := underflowErr_f32_nonneg
  have hβ1 := hs.beta_lt_one
  have hβ0 := hs.beta_nonneg
  obtain ⟨hPf, hP0, hPe⟩ := mul_le_f32 hs.beta_finite hβ0 hβ1.le he he0
  have hP := (mul_ge_f32 hs.beta_finite he hβ0 he0 hPf).2
  obtain ⟨hDf, -, hD1, -, hD, hDpos⟩ := one_sub_f32 hs.beta_finite hβ0 hβ1.le
  have hD0 := hDpos hβ1
  -- The result is at least `ax` in every case.
  have hge : AtLeast_f32 (real_f32 ax) (clipControl_f32 ax e β) := by
    unfold clipControl_f32
    split_ifs with h
    · rcases of_lt_f32 hax h with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2.le⟩
    · exact Or.inr ⟨hax, le_rfl⟩
  refine ⟨hge, ?_, ?_⟩
  · intro hf
    have hC : real_f32 ax ≤ real_f32 (clipControl_f32 ax e β) := by
      rcases hge with h | ⟨-, h⟩
      · rw [h.not_finite] at hf; cases hf
      · exact h
    rcases le_or_gt (real_f32 ax) (real_f32 e) with hle | hlt
    · -- The level is already at least the size of the sample.
      nlinarith [mul_le_mul_of_nonneg_left hC (by linarith : 0 ≤ 1 - real_f32 β),
        mul_le_mul_of_nonneg_left hle hβ0, mul_nonneg hu0 hax0]
    · obtain ⟨hRf, hR0, hR⟩ := sub_ge_f32 hax hPf hP0 (hPe.trans hlt.le)
      have hQ' := div_nonNeg_f32 hRf hR0 hDf hD0
      -- The quotient is finite here, and at most the result.
      have hQ : ((ax - β * e) / (one_f32 - β)).isFinite = true ∧
          real_f32 ((ax - β * e) / (one_f32 - β)) ≤ real_f32 (clipControl_f32 ax e β) := by
        unfold clipControl_f32 at hf ⊢
        split_ifs at hf ⊢ with h
        · exact ⟨hf, le_rfl⟩
        · rcases hQ' with h1 | ⟨h1, -⟩
          · exact absurd (lt_inf_f32 hax h1) h
          · exact ⟨h1, not_lt.mp fun h2 => h ((special.lt_iff_real_f32 _ _ hax h1).mpr h2)⟩
      exact clip_control_rounded_ge hβ0 hβ1 he0 hax0 hu0 hu1 hη hP hR0 hR hD0 hD
        (div_ge_f32 hRf hDf hR0 hD0 hQ.1).1 hQ.2
  · intro h0
    -- With `β = 0` the quotient is `ax / 1`, whose value is that of `ax`.
    have hP00 : real_f32 (β * e) = 0 := by
      rw [real_mul_f32 _ _ hs.beta_finite he hPf, h0, zero_mul, Model.roundAt_zero]
    obtain ⟨hRf, hR0, -⟩ := sub_ge_f32 hax hPf hP0 (by rw [hP00]; exact hax0)
    have hR : real_f32 (ax - β * e) = real_f32 ax := by
      rw [real_sub_f32 _ _ hax hPf hRf, hP00, sub_zero, complex.roundAt_real_f32 ax hax]
    have hD' : real_f32 (one_f32 - β) = 1 := by
      rw [real_sub_f32 _ _ one_isFinite_f32 hs.beta_finite hDf, h0, real_f32_one, sub_zero,
        Model.roundAt_one]
    have hQf : ((ax - β * e) / (one_f32 - β)).isFinite = true := by
      apply isFinite_div_f32 _ _ hRf hDf hD0.ne'
      rw [hD', div_one]
      exact abs_real_le_maxFinite_f32 _ hRf
    unfold clipControl_f32
    split_ifs
    · exact hQf
    · exact hax

/-- The coefficient in use: finite, between 0 and `a`. -/
theorem coeff_range_f32 (hs : SettingsF32 T a ar β L ρ) (xm e : Float32) :
    (if xm < e then ar else a).isFinite = true ∧ 0 ≤ real_f32 (if xm < e then ar else a) ∧
      real_f32 (if xm < e then ar else a) ≤ real_f32 a := by
  split_ifs
  · exact ⟨hs.ar_finite, hs.ar_nonneg, hs.ar_le⟩
  · exact ⟨hs.a_finite, hs.a_pos.le, le_rfl⟩

/-- **The detector, for finite inputs**: the new level is `+∞` or finite, not negative, and at
least `(1 - 4u)·(a·C + (1 - a)·e) - 3η` for every `C ≤ xm`. With both coefficients 1 it is
finite. -/
theorem levelStep_f32_ge {xm e : Float32} (hs : SettingsF32 T a ar β L ρ)
    (hxm : xm.isFinite = true) (hxm0 : 0 ≤ real_f32 xm) (he : e.isFinite = true)
    (he0 : 0 ≤ real_f32 e) :
    NonNeg_f32 (levelStep_f32 a ar xm e) ∧
      ((levelStep_f32 a ar xm e).isFinite = true → ∀ C ≤ real_f32 xm,
        (1 - 4 * unitRoundoff_f32) * (real_f32 a * C + (1 - real_f32 a) * real_f32 e) -
          3 * underflowErr_f32 ≤ real_f32 (levelStep_f32 a ar xm e)) ∧
      (real_f32 ar = 1 → (levelStep_f32 a ar xm e).isFinite = true) := by
  have hu0 := unitRoundoff_f32_nonneg
  have hu1 := unitRoundoff_f32_le
  obtain ⟨hkf, hk0, hka⟩ := coeff_range_f32 hs xm e
  have hk1 := hka.trans hs.a_le_one
  -- The exact update with the coefficient in use is at least the one with `a`.
  have hrel : ∀ C ≤ real_f32 xm, real_f32 a * C + (1 - real_f32 a) * real_f32 e ≤
      real_f32 (if xm < e then ar else a) * real_f32 xm +
        (1 - real_f32 (if xm < e then ar else a)) * real_f32 e := by
    intro C hC
    have h1 := mul_le_mul_of_nonneg_left hC hs.a_pos.le
    split_ifs with h
    · have := level_ge hs.ar_le ((special.lt_iff_real_f32 _ _ hxm he).mp h).le
      linarith
    · linarith
  have hone : real_f32 ar = 1 → real_f32 (if xm < e then ar else a) = 1 := by
    intro h
    split_ifs
    · exact h
    · exact le_antisymm hs.a_le_one (h ▸ hs.ar_le)
  unfold levelStep_f32
  generalize (if xm < e then ar else a) = k at hkf hk0 hka hk1 hrel hone ⊢
  obtain ⟨hKf, hK0, hKx⟩ := mul_le_f32 hkf hk0 hk1 hxm hxm0
  obtain ⟨hJf, hJ0, hJ1, hJ, -, -⟩ := one_sub_f32 hkf hk0 hk1
  obtain ⟨hGf, hG0, -⟩ := mul_le_f32 hJf hJ0 hJ1 he he0
  refine ⟨add_nonNeg_f32 (Or.inr ⟨hKf, hK0⟩) (Or.inr ⟨hGf, hG0⟩), ?_, ?_⟩
  · intro hSf C hC
    have h := level_rounded_ge hk0 hk1 hxm0 he0 hu0 hu1 underflowErr_f32_nonneg
      (mul_ge_f32 hkf hxm hk0 hxm0 hKf).1 hJ (mul_ge_f32 hJf he hJ0 he0 hGf).1
      (add_ge_f32 hKf hGf hK0 hG0 hSf)
    have h2 := mul_le_mul_of_nonneg_left (hrel C hC)
      (by linarith : 0 ≤ 1 - 4 * unitRoundoff_f32)
    linarith
  · intro h
    have hJ00 : real_f32 (one_f32 - k) = 0 := by
      rw [real_sub_f32 _ _ one_isFinite_f32 hkf hJf, hone h, real_f32_one, sub_self,
        Model.roundAt_zero]
    have hG00 : real_f32 ((one_f32 - k) * e) = 0 := by
      rw [real_mul_f32 _ _ hJf he hGf, hJ00, zero_mul, Model.roundAt_zero]
    apply isFinite_add_f32 _ _ hKf hGf
    rw [hG00, add_zero]
    exact abs_real_le_maxFinite_f32 _ hKf

/-- **An overflowing level stays `+∞`**, and a maximum of `+∞` makes it `+∞`. -/
theorem levelStep_f32_inf {xm e : Float32} (hs : SettingsF32 T a ar β L ρ) (hxm : NonNeg_f32 xm)
    (he : NonNeg_f32 e) (h : IsInf_f32 xm ∨ IsInf_f32 e)
    (hxma : IsInf_f32 xm → real_f32 a < 1) (hear : IsInf_f32 e → real_f32 ar < 1) :
    IsInf_f32 (levelStep_f32 a ar xm e) := by
  unfold levelStep_f32
  by_cases hx : IsInf_f32 xm
  · -- The maximum is `+∞`: the coefficient is `a`, between 0 and 1.
    rw [ite_eq_right (not_inf_lt_f32 hx)]
    have ha1 := hxma hx
    obtain ⟨hJf, -, -, -, -, hJ⟩ := one_sub_f32 hs.a_finite hs.a_pos.le ha1.le
    exact add_inf_f32 (mul_nonNeg_f32 hs.a_finite hs.a_pos hxm) (mul_nonNeg_f32 hJf (hJ ha1) he)
      (Or.inl (mul_inf_f32 hs.a_finite hs.a_pos hx))
  · -- The level is `+∞` and the maximum finite: the coefficient is `ar`, below 1.
    have he' : IsInf_f32 e := h.resolve_left hx
    obtain ⟨hxf, hx0⟩ := hxm.resolve_left hx
    rw [ite_eq_left (lt_inf_f32 hxf he')]
    have har := hear he'
    obtain ⟨hJf, -, -, -, -, hJ⟩ := one_sub_f32 hs.ar_finite hs.ar_nonneg har.le
    obtain ⟨hKf, hK0, -⟩ := mul_le_f32 hs.ar_finite hs.ar_nonneg har.le hxf hx0
    exact add_inf_f32 (Or.inr ⟨hKf, hK0⟩) (mul_nonNeg_f32 hJf (hJ har) he)
      (Or.inr (mul_inf_f32 hJf (hJ har) he'))

/-- **The gain** for a finite threshold `T ≥ 0` and a level that is `+∞` or at least 0: finite,
between 0 and 1; 0 for a level of `+∞`; and for a finite level `e > T`, at most
`(T/e)·(1 + u) + η`. -/
theorem gainFor_f32_range {e : Float32} (hT : T.isFinite = true) (hT0 : 0 ≤ real_f32 T)
    (he : NonNeg_f32 e) :
    (gainFor_f32 T e).isFinite = true ∧ 0 ≤ real_f32 (gainFor_f32 T e) ∧
      real_f32 (gainFor_f32 T e) ≤ 1 ∧ (IsInf_f32 e → real_f32 (gainFor_f32 T e) = 0) ∧
      (e.isFinite = true → real_f32 T < real_f32 e → real_f32 (gainFor_f32 T e) ≤
        real_f32 T / real_f32 e * (1 + unitRoundoff_f32) + underflowErr_f32) := by
  rcases he with he | ⟨hef, he0⟩
  · obtain ⟨h1, h2⟩ := real_div_inf_f32 hT he
    unfold gainFor_f32
    rw [ite_eq_left (lt_inf_f32 hT he), h2]
    refine ⟨h1, le_rfl, zero_le_one, fun _ => rfl, fun h => ?_⟩
    rw [he.not_finite] at h; cases h
  · have hlt := special.lt_iff_real_f32 _ _ hT hef
    unfold gainFor_f32
    split_ifs with h
    · have h1 := hlt.mp h
      have he1 : 0 < real_f32 e := hT0.trans_lt h1
      have h0 : 0 ≤ real_f32 T / real_f32 e := div_nonneg hT0 he1.le
      have h2 : real_f32 T / real_f32 e ≤ 1 := (div_le_one he1).mpr h1.le
      have hf : (T / e).isFinite = true := by
        apply isFinite_div_f32 T e hT hef he1.ne'
        rw [abs_of_nonneg h0]
        exact h2.trans one_le_maxFinite_f32
      refine ⟨hf, ?_, ?_, fun h3 => ?_, fun _ _ => (div_ge_f32 hT hef hT0 he1 hf).2⟩
      · rw [real_div_f32 T e hT hef hf]; exact special.roundAt_nonneg_f32 h0
      · have := Model.roundAt_mono FloatFormat.binary32 h2
        rwa [Model.roundAt_one, ← real_div_f32 T e hT hef hf] at this
      · rw [h3.not_finite] at hef; cases hef
    · refine ⟨one_isFinite_f32, by rw [real_f32_one]; exact zero_le_one, real_f32_one.le,
        fun h3 => ?_, fun _ h3 => absurd (hlt.mpr h3) h⟩
      rw [h3.not_finite] at hef; cases hef

/-! ## The max filter -/

/-- `v` is at most `m`: `m` is `+∞`, or both are finite and their values are in order. -/
def Below_f32 (v m : Float32) : Prop :=
  IsInf_f32 m ∨ (v.isFinite = true ∧ m.isFinite = true ∧ real_f32 v ≤ real_f32 m)

/-- The running maximum of values that are `+∞` or at least 0: one of them, and none is above
it. -/
theorem foldl_max_f32 (l : List Float32) (v : Float32) (hv : NonNeg_f32 v)
    (hl : ∀ w ∈ l, NonNeg_f32 w) :
    l.foldl (fun m w => if w > m then w else m) v ∈ v :: l ∧
      ∀ w ∈ v :: l, Below_f32 w (l.foldl (fun m w => if w > m then w else m) v) := by
  induction l generalizing v with
  | nil =>
    refine ⟨by simp, fun w hw => ?_⟩
    rw [List.mem_singleton.mp hw]
    rcases hv with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h1, le_rfl⟩
  | cons z l ih =>
    have hz := hl z (by simp)
    have hl' : ∀ w ∈ l, NonNeg_f32 w := fun w hw => hl w (by simp [hw])
    simp only [List.foldl_cons]
    -- One comparison keeps the larger of the two.
    have key : NonNeg_f32 (if z > v then z else v) ∧ Below_f32 z (if z > v then z else v) ∧
        Below_f32 v (if z > v then z else v) := by
      split_ifs with h
      · refine ⟨hz, ?_, ?_⟩
        · rcases hz with h1 | ⟨h1, -⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h1, h1, le_rfl⟩
        · rcases hv with h1 | ⟨h1, -⟩
          · exact absurd h (not_inf_lt_f32 h1)
          · rcases of_lt_f32 h1 h with h2 | ⟨h2, h3⟩
            · exact Or.inl h2
            · exact Or.inr ⟨h1, h2, h3.le⟩
      · refine ⟨hv, ?_, ?_⟩
        · rcases hv with h1 | ⟨h1, -⟩
          · exact Or.inl h1
          · rcases hz with h2 | ⟨h2, -⟩
            · exact absurd (lt_inf_f32 h1 h2) h
            · exact Or.inr ⟨h2, h1, not_lt.mp fun h3 =>
                h ((special.lt_iff_real_f32 _ _ h1 h2).mpr h3)⟩
        · rcases hv with h1 | ⟨h1, -⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h1, h1, le_rfl⟩
    obtain ⟨h0, h1, h2⟩ := key
    obtain ⟨hmem, hle⟩ := ih _ h0 hl'
    have htop := hle (if z > v then z else v) List.mem_cons_self
    have trans : ∀ {w m : Float32}, Below_f32 w m →
        Below_f32 m (l.foldl (fun m w => if w > m then w else m) (if z > v then z else v)) →
        Below_f32 w (l.foldl (fun m w => if w > m then w else m) (if z > v then z else v)) := by
      intro w m hw hm
      rcases hm with hm | ⟨hm1, hm2, hm3⟩
      · exact Or.inl hm
      · rcases hw with hw | ⟨hw1, -, hw3⟩
        · rw [hw.not_finite] at hm1; cases hm1
        · exact Or.inr ⟨hw1, hm2, hw3.trans hm3⟩
    constructor
    · rcases List.mem_cons.mp hmem with h | h
      · rw [h]; split_ifs <;> simp
      · simp [h]
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · exact trans h2 htop
      · exact trans h1 htop
      · exact hle w (by simp [hw])

/-- **The max filter**, for values that are `+∞` or at least 0: the result is one of them, and none
is above it. -/
theorem windowMax_f32_spec (l : List Float32) (hne : l ≠ []) (hl : ∀ w ∈ l, NonNeg_f32 w) :
    windowMax_f32 l ∈ l ∧ ∀ w ∈ l, Below_f32 w (windowMax_f32 l) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons v l => exact foldl_max_f32 l v (hl v (by simp)) fun w hw => hl w (by simp [hw])

/-! ## An overflowed level -/

/-- With `β` a zero and a level of `+∞`, the clipping control returns the size of the sample. -/
theorem clipControl_f32_zero_inf {ax e : Float32} (hβf : β.isFinite = true) (hβ : real_f32 β = 0)
    (he : IsInf_f32 e) : clipControl_f32 ax e β = ax := by
  obtain ⟨s, hs⟩ := delay.unpack_zero_of_real_eq_zero_f32 β hβf hβ
  have nan : ∀ u, u = .notANumber → (Float32.Model.pack u).unpack = .notANumber := by
    rintro u rfl; rfl
  have h1 : (β * e).toModel.unpack = .notANumber := by
    change (Float32.Model.pack (Float.Model.UnpackedFloat.mul _ β.toModel.unpack
      e.toModel.unpack)).unpack = _
    rw [hs, show e.toModel.unpack = _ from he]
    exact nan _ rfl
  have h2 : (ax - β * e).toModel.unpack = .notANumber := by
    change (Float32.Model.pack (Float.Model.UnpackedFloat.sub _ ax.toModel.unpack
      (β * e).toModel.unpack)).unpack = _
    rw [h1]
    exact nan _ (by cases ax.toModel.unpack <;> rfl)
  have h3 : ((ax - β * e) / (one_f32 - β)).toModel.unpack = .notANumber := by
    change (Float32.Model.pack (Float.Model.UnpackedFloat.div _ (ax - β * e).toModel.unpack
      (one_f32 - β).toModel.unpack)).unpack = _
    rw [h2]
    exact nan _ rfl
  unfold clipControl_f32
  apply ite_eq_right
  change ¬ decide (ax.toModel.unpack.lt _ = true) = true
  rw [decide_eq_true_iff, h3]
  cases ax.toModel.unpack <;> simp [Float.Model.UnpackedFloat.lt, Float.Model.UnpackedFloat.compare]

/-! ## The invariant -/

/-- The factor the bound allows for: `(4L + 4)·u + ρ`. -/
noncomputable def loss_f32 (L : ℕ) (ρ : ℝ) : ℝ := (4 * L + 4) * unitRoundoff_f32 + ρ

/-- **What holds between samples**, with the first `L` elements of the buffers in use and
`p` the position. Element `(p + i) mod L` stays in the max filter for `i` more updates. The audio is
finite and at most `M` in size, the detector inputs are `+∞` or at least 0, and either the level has
overflowed to `+∞`, or it is finite and will have reached every sample, up to rounding, when that
sample leaves the buffer. -/
structure InvF32 (a ar : Float32) (L : ℕ) (ρ M : ℝ) (m : MemoryF32) : Prop where
  audio_length : L ≤ m.audio.length
  c_length : L ≤ m.c.length
  e_nonneg : NonNeg_f32 m.e
  audio_finite : ∀ i < L, (m.audio.getD ((m.position + i) % L) zero_f32).isFinite = true ∧
    |real_f32 (m.audio.getD ((m.position + i) % L) zero_f32)| ≤ M
  c_nonneg : ∀ i < L, NonNeg_f32 (m.c.getD ((m.position + i) % L) zero_f32)
  c_finite : real_f32 a = 1 → ∀ i < L,
    (m.c.getD ((m.position + i) % L) zero_f32).isFinite = true
  level : (IsInf_f32 m.e ∧ real_f32 ar < 1) ∨
    (m.e.isFinite = true ∧ ∀ i < L, (m.c.getD ((m.position + i) % L) zero_f32).isFinite = true ∧
      (1 - loss_f32 L ρ) * |real_f32 (m.audio.getD ((m.position + i) % L) zero_f32)| -
          (3 * L + 3) * underflowErr_f32 ≤
        guard (real_f32 a) (1 - 4 * unitRoundoff_f32) (3 * underflowErr_f32)
          (real_f32 (m.c.getD ((m.position + i) % L) zero_f32)) (real_f32 m.e) i)

/-- **The invariant is kept by a sample**, for a finite input of size at most `M`. -/
theorem InvF32.step (hs : SettingsF32 T a ar β L ρ) (hL : 0 < L) {M : ℝ} {m : MemoryF32}
    (hm : InvF32 a ar L ρ M m) {x : Float32} (hx : x.isFinite = true) (hxM : |real_f32 x| ≤ M) :
    InvF32 a ar L ρ M (stepMem_f32 T a ar β L m x).2 := by
  have hu0 := unitRoundoff_f32_nonneg
  have hu1 := unitRoundoff_f32_le
  have hη := underflowErr_f32_nonneg
  obtain ⟨hAl, hCl, he, hA, hC, hCf, hlev⟩ := hm
  obtain ⟨haxf, hax⟩ := size_f32_real hx
  have hax0 : 0 ≤ real_f32 (size_f32 x) := by rw [hax]; exact abs_nonneg _
  have hw : m.position % L < L := Nat.mod_lt _ hL
  simp only [stepMem_f32, hL.ne', ↓reduceIte]
  -- The new detector input.
  have hcge : AtLeast_f32 (real_f32 (size_f32 x)) (clipControl_f32 (size_f32 x) m.e β) := by
    unfold clipControl_f32
    split_ifs with h
    · rcases of_lt_f32 haxf h with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2.le⟩
    · exact Or.inr ⟨haxf, le_rfl⟩
  have hc0 : NonNeg_f32 (clipControl_f32 (size_f32 x) m.e β) :=
    hcge.imp id fun h => ⟨h.1, hax0.trans h.2⟩
  have hc1 : real_f32 a = 1 → (clipControl_f32 (size_f32 x) m.e β).isFinite = true := by
    intro h
    have hβ := hs.beta_of_one h
    rcases he with he | ⟨he1, he2⟩
    · rw [clipControl_f32_zero_inf hs.beta_finite hβ he]; exact haxf
    · exact (clipControl_f32_ge hs haxf hax0 he1 he2).2.2 hβ
  have hcfin := fun h1 h2 => (clipControl_f32_ge hs haxf hax0 (e := m.e) h1 h2).2.1
  generalize hcdef : clipControl_f32 (size_f32 x) m.e β = c at hcge hc0 hc1 hcfin ⊢
  set A' := m.audio.set (m.position % L) x with hA'
  set C' := m.c.set (m.position % L) c with hC'
  have rA : ∀ i < L, A'.getD (((m.position + 1) % L + i) % L) zero_f32 =
      if i + 1 = L then x else m.audio.getD ((m.position + (i + 1)) % L) zero_f32 :=
    fun i hi => getD_next _ _ _ _ _ _ hAl hi
  have rC : ∀ i < L, C'.getD (((m.position + 1) % L + i) % L) zero_f32 =
      if i + 1 = L then c else m.c.getD ((m.position + (i + 1)) % L) zero_f32 :=
    fun i hi => getD_next _ _ _ _ _ _ hCl hi
  have hC'l : L ≤ C'.length := by rw [hC', List.length_set]; exact hCl
  have nC : ∀ i < L, NonNeg_f32 (C'.getD (((m.position + 1) % L + i) % L) zero_f32) := by
    intro i hi
    rw [rC i hi]
    split_ifs with h
    · exact hc0
    · exact hC _ (by omega)
  have fC : real_f32 a = 1 → ∀ i < L,
      (C'.getD (((m.position + 1) % L + i) % L) zero_f32).isFinite = true := by
    intro h1 i hi
    rw [rC i hi]
    split_ifs with h
    · exact hc1 h1
    · exact hCf h1 _ (by omega)
  -- The elements of the window are those of the ring.
  have hmem : ∀ i < L, C'.getD (((m.position + 1) % L + i) % L) zero_f32 ∈ C'.take L := by
    intro i hi
    have h1 : ((m.position + 1) % L + i) % L < L := Nat.mod_lt _ hL
    rw [List.getD_eq_getElem _ _ (by omega), List.mem_take_iff_getElem]
    exact ⟨_, by omega, rfl⟩
  have hring : ∀ w ∈ C'.take L, ∃ i < L,
      w = C'.getD (((m.position + 1) % L + i) % L) zero_f32 := by
    intro w hwm
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hwm
    have hjL : j < L := by omega
    refine ⟨(j + L - (m.position + 1) % L) % L, Nat.mod_lt _ hL, ?_⟩
    have h1 : (m.position + 1) % L < L := Nat.mod_lt _ hL
    rw [Nat.add_mod_mod, show (m.position + 1) % L + (j + L - (m.position + 1) % L) = j + L by
      omega, Nat.add_mod_right, Nat.mod_eq_of_lt hjL, List.getD_eq_getElem]
  obtain ⟨hxmem, hxle⟩ := windowMax_f32_spec (C'.take L)
    (by
      intro h
      have := congrArg List.length h
      rw [List.length_take, List.length_nil] at this
      omega)
    (by intro w hwm; obtain ⟨i, hi, rfl⟩ := hring w hwm; exact nC i hi)
  generalize windowMax_f32 (C'.take L) = xm at hxmem hxle ⊢
  have hxm0 : NonNeg_f32 xm := by obtain ⟨i, hi, rfl⟩ := hring xm hxmem; exact nC i hi
  have hxm1 : real_f32 a = 1 → xm.isFinite = true := by
    intro h; obtain ⟨i, hi, rfl⟩ := hring xm hxmem; exact fC h i hi
  have hxma : IsInf_f32 xm → real_f32 a < 1 := by
    intro h
    refine lt_of_le_of_ne hs.a_le_one fun h1 => ?_
    have := hxm1 h1
    rw [h.not_finite] at this; cases this
  -- The parts of the invariant that do not depend on the case.
  have mk : ∀ e', NonNeg_f32 e' → ((IsInf_f32 e' ∧ real_f32 ar < 1) ∨
      (e'.isFinite = true ∧ ∀ i < L,
        (C'.getD (((m.position + 1) % L + i) % L) zero_f32).isFinite = true ∧
        (1 - loss_f32 L ρ) *
            |real_f32 (A'.getD (((m.position + 1) % L + i) % L) zero_f32)| -
            (3 * L + 3) * underflowErr_f32 ≤
          guard (real_f32 a) (1 - 4 * unitRoundoff_f32) (3 * underflowErr_f32)
            (real_f32 (C'.getD (((m.position + 1) % L + i) % L) zero_f32)) (real_f32 e') i)) →
      InvF32 a ar L ρ M { e := e', position := (m.position + 1) % L, audio := A', c := C' } := by
    intro e' h1 h2
    refine ⟨by simpa [hA'] using hAl, hC'l, h1, ?_, nC, fC, h2⟩
    intro i hi
    simp only [rA i hi]
    split_ifs with h
    · exact ⟨hx, hxM⟩
    · exact hA _ (by omega)
  rcases hlev with ⟨he1, har⟩ | ⟨hef, hold⟩
  · -- The level has overflowed already.
    have h := levelStep_f32_inf hs hxm0 he (Or.inr he1) hxma fun _ => har
    exact mk _ (Or.inl h) (Or.inl ⟨h, har⟩)
  · have he0 : 0 ≤ real_f32 m.e := by
      rcases he with h | h
      · rw [h.not_finite] at hef; cases hef
      · exact h.2
    rcases hxm0 with hxi | ⟨hxf, hx0⟩
    · -- The maximum is `+∞`: the level overflows now.
      have h := levelStep_f32_inf hs (Or.inl hxi) he (Or.inl hxi) hxma fun h => by
        rw [h.not_finite] at hef; cases hef
      exact mk _ (Or.inl h) (Or.inl ⟨h, hs.ar_le.trans_lt (hxma hxi)⟩)
    · -- The maximum and the old level are finite.
      obtain ⟨hn, hge, hone⟩ := levelStep_f32_ge hs hxf hx0 hef he0
      refine mk _ hn ?_
      rcases hn with hi | ⟨hf, -⟩
      · refine Or.inl ⟨hi, lt_of_le_of_ne (hs.ar_le.trans hs.a_le_one) fun h => ?_⟩
        have := hone h
        rw [hi.not_finite] at this; cases this
      · refine Or.inr ⟨hf, fun i hi => ?_⟩
        have hb := hxle _ (hmem i hi)
        rcases hb with hb | ⟨hcf, -, hcle⟩
        · rw [hb.not_finite] at hxf; cases hxf
        refine ⟨hcf, ?_⟩
        have hcn : 0 ≤ real_f32 (C'.getD (((m.position + 1) % L + i) % L) zero_f32) := by
          rcases nC i hi with h | h
          · rw [h.not_finite] at hcf; cases hcf
          · exact h.2
        have hst := guard_step i hs.a_pos.le hs.a_le_one
          (by linarith : 0 ≤ 1 - 4 * unitRoundoff_f32) (by linarith)
          (by linarith : 0 ≤ 3 * underflowErr_f32) hcn (hge hf _ hcle)
        refine le_trans ?_ hst
        rw [rA i hi, rC i hi]
        rw [rC i hi] at hcf hcn
        split_ifs at hcf hcn ⊢ with h
        · -- The new sample.
          rw [h]
          have hcX : real_f32 (size_f32 x) ≤ real_f32 c := by
            rcases hcge with h1 | h1
            · rw [h1.not_finite] at hcf; cases hcf
            · exact h1.2
          have hq0 : 0 ≤ 1 - real_f32 a := by linarith [hs.a_le_one]
          have hB0 : 0 ≤ (1 - real_f32 a) ^ L := pow_nonneg hq0 L
          have hB1 : (1 - real_f32 a) ^ L ≤ 1 := pow_le_one₀ hq0 (by linarith [hs.a_pos])
          have hZ : (1 - ρ) * ((1 - 4 * unitRoundoff_f32) * real_f32 (size_f32 x) -
              3 * underflowErr_f32) ≤
              (1 - (1 - real_f32 a) ^ L) * real_f32 c + (1 - real_f32 a) ^ L * real_f32 m.e := by
            rcases le_total (real_f32 m.e) (real_f32 c) with hec | hec
            · exact mix_ge hs.beta_nonneg hB0 hB1 he0 hec hs.rho_nonneg hs.rho_le_one hs.rho
                (hcfin hef he0 hcf)
            · have h1 : real_f32 (size_f32 x) ≤
                  (1 - (1 - real_f32 a) ^ L) * real_f32 c +
                    (1 - real_f32 a) ^ L * real_f32 m.e := by
                nlinarith [mul_le_mul_of_nonneg_left hec hB0]
              have h2 : (1 - 4 * unitRoundoff_f32) * real_f32 (size_f32 x) ≤
                  real_f32 (size_f32 x) := mul_le_of_le_one_left hax0 (by linarith)
              have h3 : (1 - ρ) * ((1 - 4 * unitRoundoff_f32) * real_f32 (size_f32 x)) ≤
                  (1 - 4 * unitRoundoff_f32) * real_f32 (size_f32 x) :=
                mul_le_of_le_one_left (mul_nonneg (by linarith) hax0)
                  (by linarith [hs.rho_nonneg])
              nlinarith [mul_nonneg (sub_nonneg.mpr hs.rho_le_one) hη]
          have hp := guard_push (v := 4 * unitRoundoff_f32) (h := 3 * underflowErr_f32) L
            (by linarith) (by linarith) hcn he0 hs.a_pos.le hs.a_le_one hax0 hs.rho_nonneg
            hs.rho_le_one (by linarith) (by linarith) (by linarith) hZ
          refine le_trans (le_of_eq ?_) hp
          rw [hax, loss_f32]
          ring
        · -- An older sample.
          exact (hold (i + 1) (by omega)).2

/-- **The invariant holds at the start**: finite `e ≥ 0`, and the first `L` elements of each
buffer 0. -/
theorem InvF32.start (hs : SettingsF32 T a ar β L ρ) (hL : 0 < L) {M : ℝ} (hM : 0 ≤ M)
    {m : MemoryF32} (hef : m.e.isFinite = true) (he0 : 0 ≤ real_f32 m.e)
    (hAl : L ≤ m.audio.length) (hCl : L ≤ m.c.length)
    (hA : ∀ v ∈ m.audio.take L, v.isFinite = true ∧ real_f32 v = 0)
    (hC : ∀ v ∈ m.c.take L, v.isFinite = true ∧ real_f32 v = 0) : InvF32 a ar L ρ M m := by
  have hη := underflowErr_f32_nonneg
  have get : ∀ (l : List Float32), L ≤ l.length →
      (∀ v ∈ l.take L, v.isFinite = true ∧ real_f32 v = 0) → ∀ i < L,
      (l.getD ((m.position + i) % L) zero_f32).isFinite = true ∧
        real_f32 (l.getD ((m.position + i) % L) zero_f32) = 0 := by
    intro l hl h i _
    have h1 : (m.position + i) % L < L := Nat.mod_lt _ hL
    apply h
    rw [List.getD_eq_getElem _ _ (by omega), List.mem_take_iff_getElem]
    exact ⟨_, by omega, rfl⟩
  have gA := get _ hAl hA
  have gC := get _ hCl hC
  refine ⟨hAl, hCl, Or.inr ⟨hef, he0⟩, fun i hi => ⟨(gA i hi).1, ?_⟩,
    fun i hi => Or.inr ⟨(gC i hi).1, (gC i hi).2.ge⟩, fun _ i hi => (gC i hi).1,
    Or.inr ⟨hef, fun i hi => ⟨(gC i hi).1, ?_⟩⟩⟩
  · rw [(gA i hi).2, abs_zero]; exact hM
  · rw [(gA i hi).2, (gC i hi).2, abs_zero, mul_zero, guard, mul_zero, zero_add]
    have h1 : 0 ≤ (1 - 4 * unitRoundoff_f32) ^ i *
        ((1 - real_f32 a) ^ i * real_f32 m.e) :=
      mul_nonneg (pow_nonneg (by linarith [unitRoundoff_f32_le]) i)
        (mul_nonneg (pow_nonneg (by linarith [hs.a_le_one]) i) he0)
    have h2 : (i : ℝ) ≤ L := by exact_mod_cast hi.le
    nlinarith [mul_le_mul_of_nonneg_right h2 hη]

/-- **What the invariant says about an output**: the oldest sample times the gain is finite and,
with `κ = (4L + 7)·u + ρ`, `(1 - κ)·|y| ≤ T + (3L + 4 + 2M)·η`. -/
theorem InvF32.out (hs : SettingsF32 T a ar β L ρ) (hL : 0 < L) {M : ℝ} {m : MemoryF32}
    (hm : InvF32 a ar L ρ M m) :
    (m.audio.getD (m.position % L) zero_f32 * gainFor_f32 T m.e).isFinite = true ∧
      (1 - ((4 * L + 7) * unitRoundoff_f32 + ρ)) *
          |real_f32 (m.audio.getD (m.position % L) zero_f32 * gainFor_f32 T m.e)| ≤
        real_f32 T + (3 * L + 4 + 2 * M) * underflowErr_f32 := by
  have hu0 := unitRoundoff_f32_nonneg
  have hu1 := unitRoundoff_f32_le
  have hη := underflowErr_f32_nonneg
  obtain ⟨hxf, hxM⟩ := hm.audio_finite 0 hL
  rw [Nat.add_zero] at hxf hxM
  have hM : 0 ≤ M := (abs_nonneg _).trans hxM
  obtain ⟨hgf, hg0, hg1, hginf, hgle⟩ :=
    gainFor_f32_range hs.threshold_finite hs.threshold_nonneg hm.e_nonneg
  obtain ⟨hyf, hy⟩ := abs_mul_le_f32 hxf hgf hg0 hg1
  refine ⟨hyf, ?_⟩
  have hR : 0 ≤ real_f32 T + (3 * L + 4 + 2 * M) * underflowErr_f32 :=
    add_nonneg hs.threshold_nonneg (mul_nonneg (by positivity) hη)
  rcases hm.level with ⟨hi, -⟩ | ⟨hef, hlev⟩
  · -- An infinite level gives the gain 0.
    rw [real_mul_f32 _ _ hxf hgf hyf, hginf hi, mul_zero, Model.roundAt_zero, abs_zero, mul_zero]
    exact hR
  · have h0 := (hlev 0 hL).2
    rw [Nat.add_zero, guard_zero] at h0
    have hκ0 : 0 ≤ loss_f32 L ρ :=
      add_nonneg (mul_nonneg (by positivity) hu0) hs.rho_nonneg
    rcases le_or_gt (loss_f32 L ρ) 1 with hκ1 | hκ1
    · have hmul := abs_real_mul_sub_le_f32 _ _ hxf hgf hyf
      have hyle : |real_f32 (m.audio.getD (m.position % L) zero_f32 * gainFor_f32 T m.e)| ≤
          |real_f32 (m.audio.getD (m.position % L) zero_f32)| * real_f32 (gainFor_f32 T m.e) *
            (1 + unitRoundoff_f32) + underflowErr_f32 := by
        have h1 := abs_sub_abs_le_abs_sub
          (real_f32 (m.audio.getD (m.position % L) zero_f32 * gainFor_f32 T m.e))
          (real_f32 (m.audio.getD (m.position % L) zero_f32) * real_f32 (gainFor_f32 T m.e))
        rw [abs_mul _ (real_f32 (gainFor_f32 T m.e)), abs_of_nonneg hg0] at h1 hmul
        linarith
      have h := out_bound hs.threshold_nonneg (abs_nonneg _) hκ0 hκ1
        (by positivity : 0 ≤ (3 * (L : ℝ) + 3) * underflowErr_f32) hu0 (by linarith) hη
        (abs_nonneg _) h0 hy hyle (hgle hef)
      have h2 : (2 * |real_f32 (m.audio.getD (m.position % L) zero_f32)| + 1) *
          underflowErr_f32 ≤ (2 * M + 1) * underflowErr_f32 :=
        mul_le_mul_of_nonneg_right (by linarith) hη
      calc _ = (1 - (loss_f32 L ρ + 3 * unitRoundoff_f32)) *
            |real_f32 (m.audio.getD (m.position % L) zero_f32 * gainFor_f32 T m.e)| := by
            rw [loss_f32]; ring
        _ ≤ _ := h.trans (by linarith)
    · refine le_trans (mul_nonpos_of_nonpos_of_nonneg ?_ (abs_nonneg _)) hR
      rw [loss_f32] at hκ1
      linarith

/-- The output of a sample is the oldest stored sample after it, times the gain. -/
theorem stepMem_f32_fst (T a ar β : Float32) (hL : 0 < L) (m : MemoryF32) (x : Float32) :
    (stepMem_f32 T a ar β L m x).1 =
      (stepMem_f32 T a ar β L m x).2.audio.getD ((stepMem_f32 T a ar β L m x).2.position % L)
        zero_f32 * gainFor_f32 T (stepMem_f32 T a ar β L m x).2.e := by
  simp only [stepMem_f32, hL.ne', ↓reduceIte, Nat.mod_mod]

/-- The bound for every output of a list of samples, from any memory with the invariant. -/
theorem runMem_f32_bound (hs : SettingsF32 T a ar β L ρ) (hL : 0 < L) {M : ℝ} (xs : List Float32)
    (hx : ∀ x ∈ xs, x.isFinite = true ∧ |real_f32 x| ≤ M) {m : MemoryF32}
    (hm : InvF32 a ar L ρ M m) :
    ∀ y ∈ (runMem_f32 T a ar β L m xs).1, y.isFinite = true ∧
      (1 - ((4 * L + 7) * unitRoundoff_f32 + ρ)) * |real_f32 y| ≤
        real_f32 T + (3 * L + 4 + 2 * M) * underflowErr_f32 := by
  induction xs generalizing m with
  | nil => intro y hy; simp [runMem_f32] at hy
  | cons x xs ih =>
    obtain ⟨hx1, hx2⟩ := hx x (by simp)
    have hm' := hm.step hs hL hx1 hx2
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [stepMem_f32_fst T a ar β hL]; exact hm'.out hs hL
    · exact ih (fun z hz => hx z (by simp [hz])) hm' y hy

/-- With no storage, the limiter does what it does with buffers of one element. -/
theorem runMem_f32_zero (T a ar β : Float32) (xs : List Float32) (m m' : MemoryF32)
    (hee : m.e = m'.e) (hA : m'.audio.length = 1) (hC : m'.c.length = 1) :
    (runMem_f32 T a ar β 0 m xs).1 = (runMem_f32 T a ar β 1 m' xs).1 := by
  induction xs generalizing m m' with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨v, hv⟩ := List.length_eq_one_iff.mp hA
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hC
    simp only [runMem_f32]
    congr 1
    · simp [stepMem_f32, hee, hv, hw, Nat.mod_one, windowMax_f32]
    · apply ih
      · simp [stepMem_f32, hee, hw, Nat.mod_one, windowMax_f32]
      · simp [stepMem_f32, hA]
      · simp [stepMem_f32, hC]

end conjure_dsp_lib.limiter

end
