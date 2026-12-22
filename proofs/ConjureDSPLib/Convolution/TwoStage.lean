module

public import ConjureDSPLib.Convolution.Spec

/-!
# Two-stage partitioned convolution: sizes and scheduling

About `src/convolution/two_stage.rs`, for any kind of number and shared by both precisions. The
short blocks have `B` samples and the long ones `L = R·B`.

1. `ValidTwoStage`, `two_stage_ratio_spec`: the sizes `process_two_stage_*` accepts;
   `two_stage_sizes_eq`, `two_stage_sizes_invalid`: what `two_stage_sizes` returns.
2. `headPart`, `tailPart`: the filter's first `L` samples, and the rest.
3. `delayed`, `collectAt`: the second stage's input, and the collection buffer before each call;
   `collectAt_step` is how one call moves it on, `collectAt_zero` that a call with `call mod R = 0`
   finds the last `R` calls' inputs in it, and `tailRuns_succ` that the second stage runs only then.
4. `stateAfter_replicate`: buffers of zeros are the state before the first call.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.convolution

open conjure_dsp_lib.fft_real (vals trigLen trig_len_eq)

section

variable {α : Type}

/-- Buffers of zeros are the state before the first call, for any `slot`. -/
theorem stateAfter_replicate [Inhabited α] (fwd : (ℕ → α) → ℕ → α) (z : α) (B : ℕ) {P : ℕ}
    (hP : 0 < P) (x : ℕ → α) (slot : ℕ) :
    StateAfter fwd z B P x 0 (vals (List.replicate (2 * B) z))
      (vals (List.replicate (P * (2 * B)) z)) slot := by
  refine ⟨fun k hk => ?_, fun p _ k hk => ?_⟩
  · rw [fft_real.vals_eq _ _ (by simpa using hk)]
    simp
  · have := Nat.mul_le_mul_right (2 * B) (Nat.succ_le_of_lt (Nat.mod_lt (slot + p) hP))
    rw [Nat.succ_mul] at this
    rw [slotSpectrum, fft_real.vals_eq _ _ (by simp; omega)]
    simp

end

namespace two_stage

/-! ## Sizes -/

/-- The sizes `process_two_stage_*` accept, for blocks of `B` samples: those of `process_*` for `R`
partitions of `B` samples, `R ≥ 2`, and for the tail in blocks of `collect = R·B`. -/
def ValidTwoStage (B spectra spectraTail input fdl collect inputTail fdlTail acc time accTail
    timeTail scratch trig : ℕ) : Prop :=
  ValidStream B spectra input fdl acc time scratch trig ∧
    (∃ R, 2 ≤ R ∧ fdl = R * (2 * B) ∧ collect = R * B) ∧
    ValidStream collect spectraTail inputTail fdlTail accTail timeTail scratch trig

/-- The sizes `set_filter_two_stage_*` accept, for a filter of `h` samples and blocks of `B`. -/
def ValidTwoStageFilter (h B spectra spectraTail time timeTail scratch trig : ℕ) : Prop :=
  ∃ R Q, 2 ≤ R ∧ 0 < Q ∧ ValidBlock B ∧ ValidBlock (R * B) ∧ spectra = R * (2 * B) ∧
    spectraTail = Q * (2 * (R * B)) ∧ h ≤ R * B + Q * (R * B) ∧ time = 2 * B ∧
    timeTail = 2 * (R * B) ∧ 2 * (R * B) ≤ scratch ∧ trigLen (2 * (R * B)) ≤ trig

/-- If `R·2^b` is a power of two `2^c` with `R ≥ 2`, then `R = 2^r` with `r ≥ 1` and `c = b + r`. -/
theorem ratio_pow {R b c : ℕ} (hR : 2 ≤ R) (h : R * 2 ^ b = 2 ^ c) :
    ∃ r, 1 ≤ r ∧ R = 2 ^ r ∧ c = b + r := by
  obtain ⟨r, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨2 ^ b, h.symm⟩
  rw [← pow_add] at h
  have := Nat.pow_right_injective le_rfl h
  refine ⟨r, ?_, rfl, by omega⟩
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · rw [h0] at hR; norm_num at hR
  · exact h0

/-- Valid sizes in powers of two. -/
theorem ValidTwoStageFilter.exists_pow {h B spectra spectraTail time timeTail scratch trig : ℕ}
    (hv : ValidTwoStageFilter h B spectra spectraTail time timeTail scratch trig) :
    ∃ b r Q, 1 ≤ r ∧ b + r ≤ 29 ∧ 0 < Q ∧ B = 2 ^ b ∧ spectra = 2 ^ r * (2 * 2 ^ b) ∧
      spectraTail = Q * (2 * 2 ^ (b + r)) ∧ h ≤ 2 ^ (b + r) + Q * 2 ^ (b + r) ∧
      time = 2 * 2 ^ b ∧ timeTail = 2 * 2 ^ (b + r) ∧ 2 * 2 ^ (b + r) ≤ scratch ∧
      trigLen (2 * 2 ^ (b + r)) ≤ trig := by
  obtain ⟨R, Q, hR, hQ, ⟨b, hb, rfl⟩, ⟨c, hc, h1⟩, h2, h3, h4, h5, h6, h7, h8⟩ := hv
  obtain ⟨r, hr, rfl, rfl⟩ := ratio_pow hR h1
  rw [h1] at h3 h4 h6 h7 h8
  exact ⟨b, r, Q, hr, hc, hQ, rfl, h2, h3, h4, h5, h6, h7, h8⟩

/-- A longer transform needs a table at least as long. -/
theorem trigLen_mono {m n : ℕ} (h : m ≤ n) : trigLen m ≤ trigLen n := by
  unfold trigLen; split_ifs <;> omega

/-- Valid sizes in powers of two: `B = 2^b`, `R = 2^r` with `r ≥ 1` and `b + r ≤ 29`, and `Q ≥ 1`
long partitions. -/
theorem ValidTwoStage.exists_pow {B spectra spectraTail input fdl collect inputTail fdlTail acc
    time accTail timeTail scratch trig : ℕ} (h : ValidTwoStage B spectra spectraTail input fdl
      collect inputTail fdlTail acc time accTail timeTail scratch trig) :
    ∃ b r Q, 1 ≤ r ∧ b + r ≤ 29 ∧ 0 < Q ∧ B = 2 ^ b ∧ fdl = 2 ^ r * (2 * 2 ^ b) ∧
      collect = 2 ^ (b + r) ∧ fdlTail = Q * (2 * 2 ^ (b + r)) := by
  obtain ⟨⟨⟨b, hb, rfl⟩, -⟩, ⟨R, hR, hf, hc⟩, ⟨⟨c, hc29, hc'⟩, ⟨Q, hQ, hfT⟩, -⟩⟩ := h
  obtain ⟨r, hr, rfl, rfl⟩ := ratio_pow hR (hc.symm.trans hc')
  exact ⟨b, r, Q, hr, hc29, hQ, rfl, hf, hc', by rw [hfT, hc']⟩

/-- `two_stage_ratio` never fails; it returns `R ≥ 2` for valid sizes, and `0` for others. -/
theorem two_stage_ratio_spec (block spectra spectraTail input fdl collect inputTail fdlTail acc
    time accTail timeTail scratch trig : Std.Usize) :
    two_stage_ratio block spectra spectraTail input fdl collect inputTail fdlTail acc time accTail
      timeTail scratch trig ⦃ R =>
      (2 ≤ R.val ∧ fdl.val = R.val * (2 * block.val) ∧ collect.val = R.val * block.val ∧
        ValidTwoStage block.val spectra.val spectraTail.val input.val fdl.val collect.val
          inputTail.val fdlTail.val acc.val time.val accTail.val timeTail.val scratch.val
          trig.val) ∨
      (R.val = 0 ∧ ¬ ValidTwoStage block.val spectra.val spectraTail.val input.val fdl.val
        collect.val inputTail.val fdlTail.val acc.val time.val accTail.val timeTail.val scratch.val
        trig.val) ⦄ := by
  have bad : (¬ ValidTwoStage block.val spectra.val spectraTail.val input.val fdl.val collect.val
      inputTail.val fdlTail.val acc.val time.val accTail.val timeTail.val scratch.val trig.val) →
      (ok 0#usize : Result Std.Usize) ⦃ R =>
      (2 ≤ R.val ∧ fdl.val = R.val * (2 * block.val) ∧ collect.val = R.val * block.val ∧
        ValidTwoStage block.val spectra.val spectraTail.val input.val fdl.val collect.val
          inputTail.val fdlTail.val acc.val time.val accTail.val timeTail.val scratch.val
          trig.val) ∨
      (R.val = 0 ∧ ¬ ValidTwoStage block.val spectra.val spectraTail.val input.val fdl.val
        collect.val inputTail.val fdlTail.val acc.val time.val accTail.val timeTail.val scratch.val
        trig.val) ⦄ := fun h => by
    rw [WP.spec_ok]; exact Or.inr ⟨rfl, h⟩
  unfold two_stage_ratio
  step with stream_partitions_spec as ⟨R, hR⟩
  split
  · rename_i h2
    refine bad ?_
    rintro ⟨h1, ⟨R', hR', hf, -⟩, -⟩
    rcases hR with ⟨h0, hf', hv⟩ | ⟨-, hv⟩
    · have hB := hv.1.pos
      rw [hf'] at hf
      have := Nat.eq_of_mul_eq_mul_right (by omega) hf
      scalar_tac
    · exact hv h1
  rename_i h2
  have hR2 : 2 ≤ R.val := by scalar_tac
  obtain ⟨-, hf, hv⟩ := hR.resolve_right fun h => by omega
  have hB := hv.1.pos
  have hmul : R.val * (2 * block.val) = 2 * (R.val * block.val) := by ring
  step as ⟨L, hL⟩
  split
  · rename_i h3
    refine bad ?_
    rintro ⟨-, ⟨R', -, hf', hc⟩, -⟩
    rw [hf] at hf'
    have := Nat.eq_of_mul_eq_mul_right (by omega) hf'
    rw [← this, ← hL] at hc
    simp at h3
    scalar_tac
  rename_i h3
  have hc : collect.val = R.val * block.val := by rw [← hL]; simp at h3; scalar_tac
  step with stream_partitions_spec as ⟨Q, hQ⟩
  split
  · rename_i h4
    refine bad ?_
    rintro ⟨-, -, h5⟩
    rcases hQ with ⟨h0, -⟩ | ⟨-, hv'⟩
    · rw [h4] at h0; exact absurd h0 (by simp)
    · exact hv' h5
  rename_i h4
  rw [WP.spec_ok]
  have hv' := (hQ.resolve_right fun h => h4 (by scalar_tac)).2.2
  exact Or.inl ⟨hR2, hf, hc, hv, ⟨_, hR2, hf, hc⟩, hv'⟩

/-- `two_stage_sizes` never fails; for `B = 2^b`, `R = 2^r` with `r ≥ 1` and `b + r ≤ 29`, and a
filter of `len` samples, at most half the largest `usize`, it gives the lengths for
`L = 2^(b + r) = R·B` and `Q` long partitions, `Q` the smallest number, at least 1, with
`len ≤ L + Q·L`. -/
theorem two_stage_sizes_eq (block ratio len : Std.Usize) (b r : ℕ) (hr : 1 ≤ r) (hbr : b + r ≤ 29)
    (hB : block.val = 2 ^ b) (hR : ratio.val = 2 ^ r) (hl : len.val ≤ Usize.max / 2) :
    two_stage_sizes block ratio len ⦃ s => ∃ Q, 0 < Q ∧ len.val ≤ 2 ^ (b + r) + Q * 2 ^ (b + r) ∧
      (Q = 1 ∨ 2 ^ (b + r) + (Q - 1) * 2 ^ (b + r) < len.val) ∧
      s.spectra.val = 2 * 2 ^ (b + r) ∧ s.buffer.val = 2 * 2 ^ b ∧
      s.spectra_tail.val = Q * (2 * 2 ^ (b + r)) ∧ s.buffer_tail.val = 2 * 2 ^ (b + r) ∧
      s.collect.val = 2 ^ (b + r) ∧ s.trig.val = trigLen (2 * 2 ^ (b + r)) ⦄ := by
  have hb0 : 0 < 2 ^ b := by positivity
  have hL : 2 ^ (b + r) = 2 ^ b * 2 ^ r := pow_add _ _ _
  have hL29 : 2 ^ (b + r) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by norm_num) hbr
  have hL0 : 0 < 2 ^ (b + r) := by positivity
  have hBL : 2 ^ b ≤ 2 ^ (b + r) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hr2 : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  unfold two_stage_sizes
  rw [ite_eq_right (by intro h; rw [h] at hB; simp at hB), ite_eq_right (by scalar_tac)]
  step with MAX_BLOCK_eq as ⟨m, hm⟩
  step as ⟨i1, hi1⟩
  have h1 : 2 ^ r ≤ i1.val := by
    rw [hi1, hm, hB, Nat.le_div_iff_mul_le hb0, Nat.mul_comm, ← hL]; exact hL29
  rw [ite_eq_right (by scalar_tac)]
  step as ⟨i2, hi2⟩
  rw [ite_eq_right (by scalar_tac)]
  have m1 : block.val * ratio.val ≤ Usize.max := by rw [hB, hR, ← hL]; scalar_tac
  step as ⟨long, hlong⟩
  rw [hB, hR, ← hL] at hlong
  step as ⟨i3, hi3⟩
  step with partitions_spec as ⟨i4, hi4⟩
  have h4 : 0 < i4.val := by
    rcases hi4 with h | ⟨-, h⟩
    · exact h.1
    · exact absurd ⟨⟨b + r, hbr, hlong⟩, 1, one_pos, by omega⟩ h
  rw [ite_eq_right (by scalar_tac)]
  have htail : (if len > long then do
      let i5 ← len - long
      let i6 ← i5 - 1#usize
      let i7 ← i6 / long
      i7 + 1#usize
      else ok 1#usize) ⦃ q => 0 < q.val ∧ len.val ≤ 2 ^ (b + r) + q.val * 2 ^ (b + r) ∧
        (q.val = 1 ∨ 2 ^ (b + r) + (q.val - 1) * 2 ^ (b + r) < len.val) ⦄ := by
    split
    · step as ⟨i5, hi5⟩
      step as ⟨i6, hi6⟩
      step as ⟨i7, hi7⟩
      have hle : i7.val ≤ i6.val := by rw [hi7]; exact Nat.div_le_self _ _
      step as ⟨q, hq⟩
      rw [hlong] at hi7
      have d1 := Nat.div_add_mod i6.val (2 ^ (b + r))
      have d2 := Nat.mod_lt i6.val hL0
      rw [← hi7, Nat.mul_comm] at d1
      rw [hq, Nat.succ_mul, Nat.add_sub_cancel]
      refine ⟨by omega, by omega, Or.inr (by omega)⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, by simp; scalar_tac, Or.inl rfl⟩
  step with htail as ⟨Q, hQ0, hQ1, hQ2⟩
  have hQL : Q.val * 2 ^ (b + r) ≤ Usize.max / 2 := by
    rcases hQ2 with h | h
    · rw [h]; scalar_tac
    · obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero hQ0.ne'
      rw [hq] at h ⊢
      simp only [Nat.succ_sub_one] at h
      rw [Nat.succ_mul]
      omega
  have e1 : Q.val * i3.val = 2 * (Q.val * 2 ^ (b + r)) := by rw [hi3, hlong]; ring
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step with trig_len_eq as ⟨i7, hi7⟩
  exact ⟨Q.val, hQ0, hQ1, hQ2, by omega, by omega, by rw [hi6, e1]; ring, by omega, hlong,
    by rw [hi7, hi3, hlong]⟩

/-- `two_stage_sizes` returns zeros for other arguments. -/
theorem two_stage_sizes_invalid (block ratio len : Std.Usize)
    (h : ¬ ∃ b r, 1 ≤ r ∧ b + r ≤ 29 ∧ block.val = 2 ^ b ∧ ratio.val = 2 ^ r ∧
      len.val ≤ Usize.max / 2) :
    two_stage_sizes block ratio len =
      ok ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩ := by
  suffices key : two_stage_sizes block ratio len ⦃ s =>
      s = ⟨0#usize, 0#usize, 0#usize, 0#usize, 0#usize, 0#usize⟩ ⦄ by
    obtain ⟨s, hs, rfl⟩ := delay.exists_ok_of_spec key
    exact hs
  unfold two_stage_sizes
  split
  · rw [WP.spec_ok]
  rename_i h0
  have hb0 : 0 < block.val := by scalar_tac
  split
  · rw [WP.spec_ok]
  rename_i h1
  step with MAX_BLOCK_eq as ⟨m, hm⟩
  step as ⟨i1, hi1⟩
  split
  · rw [WP.spec_ok]
  rename_i h2
  have hBR : ratio.val * block.val ≤ 2 ^ 29 := by
    have : ratio.val ≤ i1.val := by scalar_tac
    rwa [hi1, hm, Nat.le_div_iff_mul_le hb0] at this
  step as ⟨i2, hi2⟩
  split
  · rw [WP.spec_ok]
  rename_i h3
  have m1 : block.val * ratio.val ≤ Usize.max := by rw [Nat.mul_comm]; scalar_tac
  step as ⟨long, hlong⟩
  rw [Nat.mul_comm] at hlong
  step as ⟨i3, hi3⟩
  step with partitions_spec as ⟨i4, hi4⟩
  split
  · rw [WP.spec_ok]
  rename_i h4
  obtain ⟨-, ⟨c, hc, hlc⟩, -⟩ := hi4.resolve_right fun h => h4 (by scalar_tac)
  rw [hlong] at hlc
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨ratio.val, by rw [← hlc, Nat.mul_comm]⟩
  rw [hb] at hlc
  obtain ⟨r, hr, hR, rfl⟩ := ratio_pow (by scalar_tac) hlc
  exact absurd ⟨b, r, hr, hc, hb, hR, by scalar_tac⟩ h

section

variable {α : Type}

/-! ## The filter's two parts -/

/-- The filter's first `L` samples, then zeros. -/
def headPart (z : α) (L : ℕ) (h : ℕ → α) (m : ℕ) : α := if m < L then h m else z

/-- The filter from sample `L` on. -/
def tailPart (L : ℕ) (h : ℕ → α) (m : ℕ) : α := h (L + m)

/-! ## Scheduling -/

/-- The input delayed by `L` samples. -/
def delayed (z : α) (L : ℕ) (x : ℕ → α) (n : ℕ) : α := if n < L then z else x (n - L)

/-- The number of calls before call `j` (from 0) that ran the second stage: `⌈j/R⌉`. -/
def tailRuns (R j : ℕ) : ℕ := (j + R - 1) / R

theorem tailRuns_zero {R : ℕ} (hR : 0 < R) : tailRuns R 0 = 0 :=
  Nat.div_eq_of_lt (by omega)

/-- **The second stage runs exactly at the calls with `j mod R = 0`**, where it is run `j / R`. -/
theorem tailRuns_succ {R : ℕ} (hR : 0 < R) (j : ℕ) :
    (j % R = 0 → tailRuns R j = j / R ∧ tailRuns R (j + 1) = j / R + 1) ∧
      (j % R ≠ 0 → tailRuns R j = j / R + 1 ∧ tailRuns R (j + 1) = j / R + 1) := by
  have hr := Nat.mod_lt j hR
  have e : j = R * (j / R) + j % R := (Nat.div_add_mod j R).symm
  have key : ∀ a < R, (R * (j / R) + R + a) / R = j / R + 1 := fun a ha => by
    rw [Nat.add_assoc, Nat.mul_add_div hR, Nat.add_div_left _ hR, Nat.div_eq_of_lt ha]
  unfold tailRuns
  constructor
  · intro h
    constructor
    · rw [show j + R - 1 = R * (j / R) + (R - 1) by omega, Nat.mul_add_div hR,
        Nat.div_eq_of_lt (show R - 1 < R by omega), Nat.add_zero]
    · rw [show j + 1 + R - 1 = R * (j / R) + R + 0 by omega, key 0 hR]
  · intro h
    constructor
    · rw [show j + R - 1 = R * (j / R) + R + (j % R - 1) by omega, key _ (by omega)]
    · rw [show j + 1 + R - 1 = R * (j / R) + R + j % R by omega, key _ hr]

/-- The collection buffer before call `j`, with blocks of `B` samples, `x` the whole input and
`Y q` the outputs of the second stage's run `q`. With `r = j mod R` and `q = j / R`: the first
`r·B` samples are the inputs of the calls `q·R, …, j - 1`; the others are the outputs of run `q`
not used yet, or, when `r = 0`, the inputs of the `R` calls before (zeros before the first). -/
def collectAt (z : α) (B R : ℕ) (x : ℕ → α) (Y : ℕ → ℕ → α) (j k : ℕ) : α :=
  if k < j % R * B then x (j / R * (R * B) + k)
  else if j % R = 0 then delayed z (R * B) x (j / R * (R * B) + k)
  else Y (j / R) k

/-- **Before a call with `j mod R = 0`** the buffer holds block `j / R` of the delayed input. -/
theorem collectAt_zero (z : α) (B : ℕ) {R : ℕ} (x : ℕ → α) (Y : ℕ → ℕ → α) {j : ℕ}
    (hj : j % R = 0) (k : ℕ) :
    collectAt z B R x Y j k = delayed z (R * B) x (j / R * (R * B) + k) := by
  rw [collectAt, hj, Nat.zero_mul, ite_eq_right (Nat.not_lt_zero _), ite_eq_left rfl]

/-- **One call moves the collection buffer on.** `c` is the buffer after the second stage's run, if
there is one: then samples `r·B, …, r·B + B - 1` of it are that run's outputs at this call's times,
and with this call's input in their place it is the buffer before call `j + 1`. -/
theorem collectAt_step (z : α) {B R : ℕ} (hR : 0 < R) (x : ℕ → α) (Y : ℕ → ℕ → α) (j : ℕ)
    (c a : ℕ → α)
    (hc : ∀ k < R * B, c k = if j % R = 0 then Y (j / R) k else collectAt z B R x Y j k)
    (ha : ∀ i < B, a i = x (j * B + i)) :
    (∀ i < B, c (j % R * B + i) = Y (j / R) (j % R * B + i)) ∧
      ∀ k < R * B, (if j % R * B ≤ k ∧ k < j % R * B + B then a (k - j % R * B) else c k) =
        collectAt z B R x Y (j + 1) k := by
  have hr := Nat.mod_lt j hR
  have hrB : j % R * B + B ≤ R * B := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  have ej : j * B = j / R * (R * B) + j % R * B := by
    conv_lhs => rw [← Nat.div_add_mod j R]
    ring
  -- What `c` holds before and after this call's block.
  have lo : ∀ k < j % R * B, c k = x (j / R * (R * B) + k) := fun k hk => by
    have h0 : j % R ≠ 0 := by rintro h; rw [h, Nat.zero_mul] at hk; omega
    rw [hc k (by omega), ite_eq_right h0, collectAt, ite_eq_left hk]
  have hi : ∀ k, j % R * B ≤ k → k < R * B → c k = Y (j / R) k := fun k h1 h2 => by
    rw [hc k h2]
    split_ifs with h0
    · rfl
    · rw [collectAt, ite_eq_right (by omega), ite_eq_right h0]
  refine ⟨fun i hi' => hi _ (by omega) (by omega), fun k hk => ?_⟩
  have new : ∀ k, k < j % R * B + B →
      (if j % R * B ≤ k ∧ k < j % R * B + B then a (k - j % R * B) else c k) =
        x (j / R * (R * B) + k) := fun k hk => by
    split_ifs with h
    · rw [ha _ (by omega), ej]
      congr 1
      omega
    · exact lo k (by omega)
  rcases Nat.lt_or_ge (j % R + 1) R with h | h
  · have e1 : (j + 1) % R = j % R + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < R by omega), Nat.mod_eq_of_lt h]
    have e2 : (j + 1) / R = j / R := by
      conv_lhs => rw [← Nat.div_add_mod j R, Nat.add_assoc]
      rw [Nat.mul_add_div hR, Nat.div_eq_of_lt h, Nat.add_zero]
    rw [collectAt, e1, e2, Nat.succ_mul]
    rcases Nat.lt_or_ge k (j % R * B + B) with h1 | h1
    · rw [new k h1, ite_eq_left h1]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (Nat.succ_ne_zero _)]
      exact hi k (by omega) hk
  · have hR1 : j + 1 = R * (j / R + 1) := by
      have := Nat.div_add_mod j R
      rw [Nat.mul_add]
      omega
    have e1 : (j + 1) % R = 0 := by rw [hR1]; exact Nat.mul_mod_right _ _
    have e2 : (j + 1) / R = j / R + 1 := by rw [hR1]; exact Nat.mul_div_cancel_left _ hR
    have e3 : R * B = j % R * B + B := by
      rw [← Nat.succ_mul]; congr 1; omega
    rw [collectAt_zero _ _ _ _ e1, e2, new k (by omega), delayed, Nat.succ_mul,
      ite_eq_right (by omega)]
    congr 1
    omega

end

end two_stage

end conjure_dsp_lib.convolution

end
