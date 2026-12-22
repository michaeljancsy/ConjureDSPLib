module

public import ConjureDSPLib.FftReal.Basic

/-!
# Partitioned convolution: the steps, for any kind of number

The definitions here are the algorithm of `src/convolution.rs`, written from its doc comments for
any type `α` with `+`, `-` and `*`, in the code's order and grouping. `SpecF64.lean`,
`SpecF32.lean`, `FmaF64.lean` and `FmaF32.lean` prove that the translated code computes them with
`α` Lean's `Float` and `Float32`; `Exact.lean` proves that with `α` the real numbers the output is
the convolution. A buffer is a function `ℕ → α` here, of which the first values matter: `K = 2·B`
for blocks of `B` samples.

1. `ValidBlock`, `ValidStream`, `ValidFilter`: the sizes the functions accept.
2. `partitionTime`, `filterSpectra`: the filter's preparation.
3. `pushBlock`, `prevSlot`, `storeSlot`, `spectrumSum`, `filterOut`: the steps of one block.
4. `frame`, `pastSpectrum`, `StateAfter`: the input buffer and the delay line as functions of the
   whole input; `StateAfter.step` is how one block moves them on; `stateAfter_replicate`: buffers of
   zeros are the state before the first call.
5. `index_range_spec`, `index_mut_range_spec`: ranges of a slice, in terms of `vals`.
-/

@[expose] public section

namespace conjure_dsp_lib.convolution

open conjure_dsp_lib.fft_real (vals trigLen)

/-! ## Sizes -/

/-- `B` is a block length the functions accept: `2^b` with `b ≤ 29`. -/
def ValidBlock (B : ℕ) : Prop := ∃ b ≤ 29, B = 2 ^ b

/-- The sizes `process_*` accept, for blocks of `B` samples: a delay line of `P·2B` values with
`P ≥ 1`, as many filter spectra, and work buffers and a table for transforms of size `2B`. -/
def ValidStream (B spectra input fdl acc time scratch trig : ℕ) : Prop :=
  ValidBlock B ∧ (∃ P, 0 < P ∧ fdl = P * (2 * B)) ∧ spectra = fdl ∧ input = 2 * B ∧
    acc = 2 * B ∧ time = 2 * B ∧ 2 * B ≤ scratch ∧ trigLen (2 * B) ≤ trig

/-- The sizes `set_filter_*` accept, for a filter of `h` samples and blocks of `B`. -/
def ValidFilter (h B spectra time scratch trig : ℕ) : Prop :=
  ValidBlock B ∧ (∃ P, 0 < P ∧ spectra = P * (2 * B) ∧ h ≤ P * B) ∧ time = 2 * B ∧
    2 * B ≤ scratch ∧ trigLen (2 * B) ≤ trig

theorem ValidBlock.pos {B : ℕ} (h : ValidBlock B) : 0 < B := by
  obtain ⟨b, _, rfl⟩ := h; positivity

/-- The slot before `slot mod P`, going round. -/
def prevSlot (slot P : ℕ) : ℕ := if slot % P = 0 then P - 1 else slot % P - 1

theorem prevSlot_lt (slot : ℕ) {P : ℕ} (hP : 0 < P) : prevSlot slot P < P := by
  have := Nat.mod_lt slot hP
  unfold prevSlot; split_ifs <;> omega

/-- Partition `p + 1` counted from the new slot is partition `p` counted from the old one. -/
theorem prevSlot_add_succ (slot p : ℕ) {P : ℕ} (hP : 0 < P) :
    (prevSlot slot P + (p + 1)) % P = (slot + p) % P := by
  have h := Nat.mod_lt slot hP
  rw [← Nat.mod_add_mod slot P p]
  unfold prevSlot
  split_ifs with h0
  · rw [h0, show P - 1 + (p + 1) = 0 + p + P by omega, Nat.add_mod_right]
  · rw [show slot % P - 1 + (p + 1) = slot % P + p by omega]

section Steps

variable {α : Type}

/-! ## The filter's preparation -/

/-- A list as an infinite sequence, `z` past its end. -/
def padded [Inhabited α] (z : α) (l : List α) (n : ℕ) : α := if n < l.length then vals l n else z

/-- The time buffer of partition `p` of the filter `h`: `B` samples from `p·B` on, then zeros. -/
def partitionTime (z : α) (B : ℕ) (h : ℕ → α) (p i : ℕ) : α := if i < B then h (p * B + i) else z

/-- The spectrum of partition `p` of the filter: the forward transform `fwd` of its time buffer,
each value multiplied by `m`, which is `1/K`. -/
def filterSpectra [Mul α] (fwd : (ℕ → α) → ℕ → α) (m z : α) (B : ℕ) (h : ℕ → α) (p k : ℕ) : α :=
  fwd (partitionTime z B h p) k * m

/-! ## The steps of one block -/

/-- Step 1: the second half of the input buffer moves to the first, and the block follows it. -/
def pushBlock (B : ℕ) (input audio : ℕ → α) (k : ℕ) : α :=
  if k < B then input (B + k) else audio (k - B)

/-- Step 2: the delay line with the `K` values from `s·K` on replaced by `X`. -/
def storeSlot (K s : ℕ) (X fdl : ℕ → α) (k : ℕ) : α :=
  if s * K ≤ k ∧ k < (s + 1) * K then X (k - s * K) else fdl k

/-- Partition `p` of the filter's spectra, stored one after the other. -/
def partitionSpectrum (K : ℕ) (spectra : ℕ → α) (p k : ℕ) : α := spectra (p * K + k)

/-- The spectrum in slot `(s + p) mod P` of the delay line. -/
def slotSpectrum (K P s : ℕ) (fdl : ℕ → α) (p k : ℕ) : α := fdl ((s + p) % P * K + k)

variable [Add α] [Mul α]

/-- The product of two spectra in FFTReal's layout. `re` and `im` compute the two stored values of
the bins `0 < k < B` from `xr`, `xs`, `hr`, `hs`, the stored values of the factors. -/
def binProduct (re im : α → α → α → α → α) (B : ℕ) (X H : ℕ → α) (k : ℕ) : α :=
  if k = 0 ∨ k = B then X k * H k
  else if k < B then re (X k) (X (B + k)) (H k) (H (B + k))
  else im (X (k - B)) (X k) (H (k - B)) (H k)

/-- Step 3: the products of partitions `0, …, p`, added in that order. -/
def spectrumSum (re im : α → α → α → α → α) (B : ℕ) (X H : ℕ → ℕ → α) : ℕ → ℕ → α
  | 0 => binProduct re im B (X 0) (H 0)
  | p + 1 => fun k => spectrumSum re im B X H p k + binProduct re im B (X (p + 1)) (H (p + 1)) k

/-- Steps 3 and 4: sample `i` of the output block, for `P` partitions, with `inv` the inverse
transform. -/
def filterOut (inv : (ℕ → α) → ℕ → α) (re im : α → α → α → α → α) (B P : ℕ) (X H : ℕ → ℕ → α)
    (i : ℕ) : α :=
  inv (spectrumSum re im B X H (P - 1)) (B + i)

end Steps

/-- The stored values of a bin's product without fused multiply-adds: `xr*hr - xs*hs`. -/
def mulRe {α : Type} [Sub α] [Mul α] (xr xs hr hs : α) : α := xr * hr - xs * hs

/-- The stored values of a bin's product without fused multiply-adds: `xr*hs + xs*hr`. -/
def mulIm {α : Type} [Add α] [Mul α] (xr xs hr hs : α) : α := xr * hs + xs * hr

/-- A product depends only on the first `K = 2·B` values of its factors. -/
theorem binProduct_congr {α : Type} [Add α] [Mul α] (re im : α → α → α → α → α) {B : ℕ}
    {X X' H H' : ℕ → α} (hX : ∀ k < 2 * B, X k = X' k)
    (hH : ∀ k < 2 * B, H k = H' k) :
    ∀ k < 2 * B, binProduct re im B X H k = binProduct re im B X' H' k := by
  intro k hk
  unfold binProduct
  split_ifs with h1 h2
  · rw [hX k hk, hH k hk]
  · rw [hX k hk, hH k hk, hX (B + k) (by omega), hH (B + k) (by omega)]
  · rw [hX k hk, hH k hk, hX (k - B) (by omega), hH (k - B) (by omega)]

/-- The sum of the products depends only on the first `K = 2·B` values of each spectrum of the
partitions it takes. -/
theorem spectrumSum_congr {α : Type} [Add α] [Mul α] (re im : α → α → α → α → α) {B : ℕ}
    {X X' H H' : ℕ → ℕ → α} (p : ℕ)
    (hX : ∀ r ≤ p, ∀ k < 2 * B, X r k = X' r k) (hH : ∀ r ≤ p, ∀ k < 2 * B, H r k = H' r k) :
    ∀ k < 2 * B, spectrumSum re im B X H p k = spectrumSum re im B X' H' p k := by
  have bin : ∀ r ≤ p, ∀ k < 2 * B,
      binProduct re im B (X r) (H r) k = binProduct re im B (X' r) (H' r) k :=
    fun r hr => binProduct_congr re im (hX r hr) (hH r hr)
  induction p with
  | zero => exact bin 0 le_rfl
  | succ p ih =>
    intro k hk
    simp only [spectrumSum]
    rw [bin (p + 1) le_rfl k hk, ih (fun r hr => hX r (by omega)) (fun r hr => hH r (by omega))
      (fun r hr => bin r (by omega)) k hk]

/-! ## The state as a function of the whole input -/

section Stream

variable {α : Type}

/-- The input buffer of call `j` (from 0) when the calls so far had the samples
`x 0, x 1, …`, after silence: `K = 2·B` samples, the last `B` of them block `j`. -/
def frame (z : α) (B : ℕ) (x : ℕ → α) (j k : ℕ) : α :=
  if j * B + k < B then z else x (j * B + k - B)

/-- The spectrum `X_p` of call `j`: the forward transform `fwd` of the input buffer of call
`j - p`, and zeros before the first call. -/
def pastSpectrum (fwd : (ℕ → α) → ℕ → α) (z : α) (B : ℕ) (x : ℕ → α) (j p k : ℕ) : α :=
  if p ≤ j then fwd (frame z B x (j - p)) k else z

/-- The state after `j` calls, whose blocks of `B` samples were `x 0, x 1, …`, from silence: the
input buffer is that of the last call, and slot `(slot + p) mod P` of the delay line holds the
spectrum of the input buffer of the call `p` before the last one, or zeros when there was none. -/
def StateAfter (fwd : (ℕ → α) → ℕ → α) (z : α) (B P : ℕ) (x : ℕ → α) (j : ℕ)
    (input fdl : ℕ → α) (slot : ℕ) : Prop :=
  (∀ k < 2 * B, input k = if j = 0 then z else frame z B x (j - 1) k) ∧
    ∀ p < P, ∀ k < 2 * B, slotSpectrum (2 * B) P slot fdl p k =
      if p < j then pastSpectrum fwd z B x (j - 1) p k else z

/-- Step 1 turns the input buffer after `j` calls into that of call `j`. After no calls it holds
silence. -/
theorem pushBlock_frame (z : α) {B : ℕ} (x : ℕ → α) (j : ℕ) (input audio : ℕ → α)
    (hi : ∀ k < 2 * B, input k = if j = 0 then z else frame z B x (j - 1) k)
    (ha : ∀ i < B, audio i = x (j * B + i)) :
    ∀ k < 2 * B, pushBlock B input audio k = frame z B x j k := by
  intro k hk
  unfold pushBlock frame
  split_ifs with h1 h2 h3
  · rw [hi _ (by omega)]
    split_ifs with hj
    · rfl
    · exfalso
      have : 1 * B ≤ j * B := Nat.mul_le_mul_right _ (by omega)
      omega
  · have hj : j ≠ 0 := by rintro rfl; omega
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hi _ (by omega), ite_eq_right hj, frame, Nat.add_sub_cancel, ite_eq_right (by omega)]
    congr 1
    rw [Nat.succ_mul]
    omega
  · omega
  · rw [ha _ (by omega)]
    congr 1
    omega

/-- Step 2 moves the delay line on by one call. `hF`: after `j` calls, slot `(slot + p) mod P`
holds the spectrum of the input buffer of call `j - 1 - p`, and zeros for `p ≥ j`. Then the new
line, with `X` the spectrum of the input buffer of call `j`, is the same for `j + 1` calls. -/
theorem delayLine_step (fwd : (ℕ → α) → ℕ → α) (z : α) {B K P : ℕ} (hP : 0 < P) (x : ℕ → α)
    (j slot : ℕ) (fdl X : ℕ → α)
    (hF : ∀ p < P, ∀ k < K, slotSpectrum K P slot fdl p k =
      if p < j then pastSpectrum fwd z B x (j - 1) p k else z)
    (hX : ∀ k < K, X k = fwd (frame z B x j) k) :
    ∀ p < P, ∀ k < K, slotSpectrum K P (prevSlot slot P)
      (storeSlot K (prevSlot slot P) X fdl) p k = pastSpectrum fwd z B x j p k := by
  intro p hp k hk
  have hs := prevSlot_lt slot hP
  have e1 : (prevSlot slot P + 1) * K = prevSlot slot P * K + K := Nat.succ_mul _ _
  cases p with
  | zero =>
    rw [slotSpectrum, Nat.add_zero, Nat.mod_eq_of_lt hs, storeSlot, ite_eq_left (by omega),
      Nat.add_sub_cancel_left, hX k hk, pastSpectrum, ite_eq_left (by omega), Nat.sub_zero]
  | succ p =>
    have hne : (slot + p) % P ≠ prevSlot slot P := by
      rw [← prevSlot_add_succ slot p hP]
      intro h
      have h2 : (prevSlot slot P + (p + 1)) % P = prevSlot slot P % P := by
        rw [h, Nat.mod_eq_of_lt hs]
      have h3 : (p + 1) % P = 0 % P := Nat.ModEq.add_left_cancel' (prevSlot slot P) h2
      rw [Nat.mod_eq_of_lt hp, Nat.zero_mod] at h3
      omega
    have hst : ¬ (prevSlot slot P * K ≤ (slot + p) % P * K + k ∧
        (slot + p) % P * K + k < (prevSlot slot P + 1) * K) := by
      rintro ⟨h1, h2⟩
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this
        omega
      · have := Nat.mul_le_mul_right K (Nat.succ_le_of_lt h)
        rw [Nat.succ_mul] at this
        omega
    rw [slotSpectrum, prevSlot_add_succ _ _ hP, storeSlot, ite_eq_right hst]
    have := hF p (by omega) k hk
    rw [slotSpectrum] at this
    rw [this, pastSpectrum, pastSpectrum]
    rcases Nat.lt_or_ge p j with h | h
    · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left (by omega),
        show j - 1 - p = j - (p + 1) by omega]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Steps 1 and 2 move the state on by one call**, whose block is block `j` of `x`; and the new
delay line's partition `p` holds the spectrum of the input buffer of call `j - p`, or zeros. -/
theorem StateAfter.step {fwd : (ℕ → α) → ℕ → α} {z : α} {B P : ℕ} (hP : 0 < P) {x : ℕ → α} {j : ℕ}
    {input fdl audio X : ℕ → α} {slot : ℕ} (h : StateAfter fwd z B P x j input fdl slot)
    (ha : ∀ i < B, audio i = x (j * B + i))
    (hfwd : ∀ s s' : ℕ → α, (∀ k < 2 * B, s k = s' k) → ∀ k < 2 * B, fwd s k = fwd s' k)
    (hX : ∀ k < 2 * B, X k = fwd (pushBlock B input audio) k) :
    StateAfter fwd z B P x (j + 1) (pushBlock B input audio)
        (storeSlot (2 * B) (prevSlot slot P) X fdl) (prevSlot slot P) ∧
      ∀ p < P, ∀ k < 2 * B, slotSpectrum (2 * B) P (prevSlot slot P)
        (storeSlot (2 * B) (prevSlot slot P) X fdl) p k = pastSpectrum fwd z B x j p k := by
  have hf := pushBlock_frame z x j input audio h.1 ha
  have hd := delayLine_step fwd z hP x j slot fdl X h.2
    fun k hk => (hX k hk).trans (hfwd _ _ hf k hk)
  refine ⟨⟨fun k hk => by simpa using hf k hk, fun p hp k hk => ?_⟩, hd⟩
  rw [hd p hp k hk, Nat.add_sub_cancel]
  split_ifs with hpj
  · rfl
  · rw [pastSpectrum, ite_eq_right (by omega)]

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

end Stream

/-! ## Slices -/

open Aeneas Aeneas.Std Result

/-- Taking a range of a slice, in terms of `vals`. -/
theorem index_range_spec {α : Type} [Inhabited α] (s : Slice α) (a b : Std.Usize)
    (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index { start := a, «end» := b } s
      ⦃ r => r.length = b.val - a.val ∧
        ∀ k < b.val - a.val, vals r.val k = vals s.val (a.val + k) ⦄ := by
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [ite_eq_left ⟨by scalar_tac, h2⟩, WP.spec_ok]
  have h2' : b.val ≤ s.val.length := h2
  refine ⟨by simp [List.slice]; omega, fun k hk => ?_⟩
  have := List.getElem!_slice a.val b.val k s.val (by omega)
  simpa [vals] using this

/-- Borrowing a range of a slice to write to it, in terms of `vals`: giving back a slice `t` of the
same length replaces the range by `t`. -/
theorem index_mut_range_spec {α : Type} [Inhabited α] (s : Slice α) (a b : Std.Usize)
    (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.length) :
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut { start := a, «end» := b } s
      ⦃ r back => r.length = b.val - a.val ∧
        ∀ t : Slice α, t.length = b.val - a.val → (back t).length = s.length ∧
          vals (back t).val = fun k => if a.val ≤ k ∧ k < b.val then vals t.val (k - a.val)
            else vals s.val k ⦄ := by
  simp only [core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
  rw [ite_eq_left ⟨by scalar_tac, h2⟩, WP.spec_ok]
  have h2' : b.val ≤ s.val.length := h2
  refine ⟨by simp [List.slice]; omega, fun t ht => ⟨by simp, ?_⟩⟩
  have ht' : t.val.length = b.val - a.val := ht
  funext k
  simp only [vals, Slice.from_val]
  split_ifs with h
  · exact List.getElem!_setSlice!_middle _ _ _ _ (by omega)
  · rcases Nat.lt_or_ge k a.val with hk | hk
    · exact List.getElem!_setSlice!_prefix _ _ _ _ hk
    · exact List.getElem!_setSlice!_suffix _ _ _ _ (by omega)

end conjure_dsp_lib.convolution

end
