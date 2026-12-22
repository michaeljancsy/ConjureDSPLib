module

public import ConjureDSPLib.FftReal.Neg

/-!
# The steps of the two designs, for any kind of number

`linearPhase` is what `src/fir_design.rs` computes from a target magnitude and a window, and
`fromResponse` what it computes from a complex target and a window, written once for any type with
`+`, `-`, `*` and negation: `SpecF64.lean`, `ResponseF64.lean` and their `F32` versions use them for
floats, `Exact.lean` and `ResponseExact.lean` for real numbers. `kernelOf` is the part they share,
which starts from a spectrum in the FFT's layout. `Valid` and `ValidResponse` are the sizes the
designs accept.
-/

@[expose] public section

namespace conjure_dsp_lib.fir_design

/-- The sizes `linear_phase_*` accepts, for a kernel of `n` taps: `n = 2^bits` with
`1 ≤ bits ≤ 30`, and the lengths of `amplitude`, `window`, `spectrum`, `scratch` and `trig`. -/
def Valid (n amplitude window spectrum scratch trig : ℕ) : Prop :=
  2 ≤ n ∧ fft_real.ValidSize n ∧ amplitude = n / 2 + 1 ∧ window = n ∧ spectrum = n ∧
    n ≤ scratch ∧ fft_real.trigLen n ≤ trig

/-- The sizes `from_response_*` accepts: those of `Valid`, with `re` in place of `amplitude`, and an
`im` as long as `re`. -/
def ValidResponse (n re im window spectrum scratch trig : ℕ) : Prop :=
  Valid n re window spectrum scratch trig ∧ im = n / 2 + 1

/-- The sizes `ValidResponse` accepts, with `n = 2^bits` and `bits ≥ 1`. -/
theorem ValidResponse.exists_bits {n re im window spectrum scratch trig : ℕ}
    (h : ValidResponse n re im window spectrum scratch trig) :
    ∃ bits, 1 ≤ bits ∧ bits ≤ 30 ∧ n = 2 ^ bits := by
  obtain ⟨⟨h2, ⟨bits, hb, hn⟩, -⟩, -⟩ := h
  refine ⟨bits, ?_, hb, hn⟩
  rcases Nat.eq_zero_or_pos bits with rfl | h0
  · rw [hn] at h2; norm_num at h2
  · exact h0

/-- Step 1: the target `a 0, …, a (n/2)` with zero phase, in the FFT's layout. -/
def zeroPhase {α : Type} (zero : α) (n : ℕ) (a : ℕ → α) (k : ℕ) : α :=
  if k ≤ n / 2 then a k else zero

/-- Step 1 for a complex target `re k + j·im k`, `k ≤ n/2`, in the FFT's layout: `re k` at
`k ≤ n/2`, and `-im k` at `n/2 + k`. `im 0` and `im (n/2)` are not used for `k < n`. -/
def responseLayout {α : Type} [Neg α] (n : ℕ) (re im : ℕ → α) (k : ℕ) : α :=
  if k ≤ n / 2 then re k else -im (k - n / 2)

/-- Step 3: `t` shifted by `n/2`, wrapping around at `n`. -/
def centered {α : Type} (n : ℕ) (t : ℕ → α) (i : ℕ) : α := t ((i + n / 2) % n)

section Design
variable {α : Type} [Add α] [Sub α] [Mul α]

/-- Steps 2 to 4 for `n = 2^bits`: the inverse FFT of `spectrum`, centered, times `invN`, times the
window. `q`, `two` and `trig` are the inverse FFT's `√2/2`, `2` and cosine table. -/
def kernelOf (q two invN : α) (trig : ℕ → α) (bits : ℕ) (spectrum window : ℕ → α) (i : ℕ) : α :=
  centered (2 ^ bits) (fft_real.inverse q two trig bits spectrum) i * invN * window i

/-- **The linear-phase design** for `n = 2^bits`: steps 1 to 4. -/
def linearPhase (q two zero invN : α) (trig : ℕ → α) (bits : ℕ) (a window : ℕ → α) : ℕ → α :=
  kernelOf q two invN trig bits (zeroPhase zero (2 ^ bits) a) window

/-- **The design from a complex response** for `n = 2^bits`: steps 1 to 4. -/
def fromResponse [Neg α] (q two invN : α) (trig : ℕ → α) (bits : ℕ) (re im window : ℕ → α) :
    ℕ → α :=
  kernelOf q two invN trig bits (responseLayout (2 ^ bits) re im) window

end Design

/-- When a relation of the form "`y` is `-x`, or `Z` holds for both" is preserved by `+`, `-` and
multiplication by the same number, so is "`y` is `x`, or `Z` holds for both". (`Z` is "is a zero" in
the use of this for floats.) -/
theorem preserved_same_of_neg {α : Type} [Add α] [Sub α] [Mul α] [Neg α] {Z : α → Prop}
    (hn : ∀ x : α, - -x = x) (hZ : ∀ x, Z x → Z (-x))
    (h : fft_real.Preserved fun x y : α => y = -x ∨ Z x ∧ Z y) :
    fft_real.Preserved fun x y : α => y = x ∨ Z x ∧ Z y := by
  have to_neg : ∀ {a a' : α}, a' = a ∨ Z a ∧ Z a' → -a' = -a ∨ Z a ∧ Z (-a') := by
    rintro a a' (rfl | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨h1, hZ _ h2⟩
  -- Two numbers that `y` is the negation of, up to `Z`, are the same up to `Z`.
  have join : ∀ {x x' y : α}, y = -x ∨ Z x ∧ Z y → y = -x' ∨ Z x' ∧ Z y → x' = x ∨ Z x ∧ Z x' := by
    rintro x x' y (h1 | ⟨h1, h1'⟩) (h2 | ⟨h2, h2'⟩)
    · exact Or.inl (by rw [← hn x', ← h2, h1, hn])
    · refine Or.inr ⟨?_, h2⟩
      have := hZ _ h2'
      rwa [h1, hn] at this
    · refine Or.inr ⟨h1, ?_⟩
      have := hZ _ h1'
      rwa [h2, hn] at this
    · exact Or.inr ⟨h1, h2⟩
  exact
    { add := fun ha hb => join (h.add (to_neg ha) (to_neg hb)) (h.add (Or.inl rfl) (Or.inl rfl))
      sub := fun ha hb => join (h.sub (to_neg ha) (to_neg hb)) (h.sub (Or.inl rfl) (Or.inl rfl))
      mul := fun c ha => join (h.mul c (to_neg ha)) (h.mul c (Or.inl rfl)) }

/-- A relation that `+`, `-` and multiplying by the same number preserve passes from the spectrum to
the kernel. -/
theorem kernelOf_rel {α : Type} [Add α] [Sub α] [Mul α] {R : α → α → Prop}
    (hR : fft_real.Preserved R) (q two invN : α) (trig : ℕ → α) (bits : ℕ) {f f' : ℕ → α}
    (window : ℕ → α) (h : ∀ k < 2 ^ bits, R (f k) (f' k)) (i : ℕ) :
    R (kernelOf q two invN trig bits f window i) (kernelOf q two invN trig bits f' window i) :=
  hR.mul _ (hR.mul _ (fft_real.inverse_rel hR q two trig bits h _ (Nat.mod_lt _ (by positivity))))

/-- Swapping halves one index at a time: the first `i` swaps of `t ↦ centered n t`, for
`n = 2 * h`, and one more. -/
theorem swap_step {α : Type} {h i : ℕ} (hi : i < h) (t : ℕ → α) (k : ℕ) :
    (if k = i + h then t i else if k = i then t (i + h) else
      if k < i ∨ h ≤ k ∧ k < h + i then centered (2 * h) t k else t k) =
    if k < i + 1 ∨ h ≤ k ∧ k < h + (i + 1) then centered (2 * h) t k else t k := by
  have hh : 2 * h / 2 = h := by omega
  unfold centered
  rw [hh]
  by_cases h1 : k = i + h
  · subst h1
    rw [ite_eq_left rfl, ite_eq_left (by omega), show i + h + h = i + 2 * h by ring,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_right h1]
  by_cases h2 : k = i
  · subst h2
    rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [ite_eq_right h2]
  exact if_congr (by omega) rfl rfl

end conjure_dsp_lib.fir_design

end
