module

public import ConjureDSPLib.FftReal.Basic

/-!
# The steps of the window method, for any kind of number

`linearPhase` is what `src/fir_design.rs` computes from a target magnitude and a window, written
once for any type with `+`, `-` and `*`: `SpecF64.lean` and `SpecF32.lean` use it for floats,
`Exact.lean` for real numbers. `kernelOf` is the part that starts from a spectrum in the FFT's
layout. `Valid` is the sizes the design accepts.
-/

@[expose] public section

namespace conjure_dsp_lib.fir_design

/-- The sizes `linear_phase_*` accepts, for a kernel of `n` taps: `n = 2^bits` with
`1 ≤ bits ≤ 30`, and the lengths of `amplitude`, `window`, `spectrum`, `scratch` and `trig`. -/
def Valid (n amplitude window spectrum scratch trig : ℕ) : Prop :=
  2 ≤ n ∧ fft_real.ValidSize n ∧ amplitude = n / 2 + 1 ∧ window = n ∧ spectrum = n ∧
    n ≤ scratch ∧ fft_real.trigLen n ≤ trig

/-- Step 1: the target `a 0, …, a (n/2)` with zero phase, in the FFT's layout. -/
def zeroPhase {α : Type} (zero : α) (n : ℕ) (a : ℕ → α) (k : ℕ) : α :=
  if k ≤ n / 2 then a k else zero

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

end Design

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
