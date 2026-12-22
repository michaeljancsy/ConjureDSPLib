module

public import ConjureDSPLib.Biquad.Block

/-!
# The direct form I biquad over a whole block: the real-number argument

Direct form I stores the previous two inputs and outputs `(x1, x2, y1, y2)`. The stored inputs are
exact, so the computed history differs from the exact one only in the outputs. If `e[n]` is the
output error (computed minus exact) and `δ[n]` the rounding of step `n`,

`e[n] = -a1·e[n-1] - a2·e[n-2] + δ[n]`.

The pair `(-a1·e[n-1] - a2·e[n-2], -a2·e[n-1])` (`stateOfHistory` of the errors) then moves by the
transposed form's state-update map `(v₁, v₂) ↦ (-a1·v₁ + v₂, -a2·v₁)` plus `(-a1·δ[n], -a2·δ[n])`.
So every `Contraction` of the transposed form (`Block.lean`, `Contraction.lean`) serves direct
form I too.

- `df1_step_localErr`: one step's nine roundings move its output by at most `α + β·Yb`, when the
  inputs are at most `M` and the previous outputs at most `Yb`; `df1_step_values_le` bounds the
  exact value of each of its operations, to rule out overflow.
- `df1_block_step`, `df1_block_constants`, `df1_block_error_real`: with `g = df1ErrGain c C` and
  `g·β < 1`, over a block of any length every computed output is within `df1ErrBound` of the exact
  recurrence `df1_real`.

This file uses real numbers only; the floating-point and Rust layers are in `Df1BlockF64.lean`,
`Df1BlockF32.lean`, `Df1FmaF64.lean` and `Df1FmaF32.lean`.
-/

@[expose] public section

namespace conjure_dsp_lib.biquad

/-- One step of the textbook recurrence, from the history `(x[n-1], x[n-2], y[n-1], y[n-2])`. -/
def df1Out_real (c : CoeffsReal) (h : ℝ × ℝ × ℝ × ℝ) (x : ℝ) : ℝ :=
  c.b0 * x + c.b1 * h.1 + c.b2 * h.2.1 - c.a1 * h.2.2.1 - c.a2 * h.2.2.2

/-- The history `(x[n-1], x[n-2], y[n-1], y[n-2])` after running the textbook recurrence
`df1_real` over a list of inputs. -/
def df1State_real (c : CoeffsReal) : ℝ × ℝ × ℝ × ℝ → List ℝ → ℝ × ℝ × ℝ × ℝ
  | h, [] => h
  | h, x :: xs => df1State_real c (x, h.1, df1Out_real c h x, h.2.2.1) xs

/-- `Df1WithinLocalErr c Yb M L h xs f ys`: `ys` has one entry per input, `f` is the history
`(x[n-1], x[n-2], y[n-1], y[n-2])` they leave from `h`, and at every step where the input and the
two previous inputs are at most `M` and the two previous outputs at most `Yb`, the output differs
by at most `L` from the exact step from that history. -/
def Df1WithinLocalErr (c : CoeffsReal) (Yb M L : ℝ) :
    ℝ × ℝ × ℝ × ℝ → List ℝ → ℝ × ℝ × ℝ × ℝ → List ℝ → Prop
  | h, [], f, [] => f = h
  | h, x :: xs, f, y :: ys =>
    (|x| ≤ M → |h.1| ≤ M → |h.2.1| ≤ M → |h.2.2.1| ≤ Yb → |h.2.2.2| ≤ Yb →
      |y - df1Out_real c h x| ≤ L) ∧
      Df1WithinLocalErr c Yb M L (x, h.1, y, h.2.2.1) xs f ys
  | _, _, _, _ => False

/-- `g = 1 + cInf·K·(|a1| + |a2|)/(1 − ρ)`: if every step's rounding is at most `L`, every
output's error is at most `g·L`. -/
noncomputable def df1ErrGain (c : CoeffsReal) (C : Contraction c) : ℝ :=
  1 + C.cInf * C.K * (|c.a1| + |c.a2|) / (1 - C.ρ)

/-- `Y = max(|y1|, |y2|) + |b0|·M + cInf·R`, with `R = exactStateBound` at the transposed-form state
matching the history `h = (x1, x2, y1, y2)`: a bound on the outputs in `h` and on every exact
output from there, for inputs at most `M`. -/
noncomputable def df1OutBound (c : CoeffsReal) (C : Contraction c) (M : ℝ) (h : ℝ × ℝ × ℝ × ℝ) :
    ℝ :=
  max |h.2.2.1| |h.2.2.2| + |c.b0| * M + C.cInf * exactStateBound c C M (stateOfHistory c h)

/-- `E = g·(α + β·Y)/(1 − g·β)`, with `g = df1ErrGain` and `Y = df1OutBound`: the bound on every
output's error when one step's rounding is at most `α + β·Yb` for previous outputs at most `Yb`. -/
noncomputable def df1ErrBound (c : CoeffsReal) (C : Contraction c) (M α β : ℝ)
    (h : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  df1ErrGain c C * (α + β * df1OutBound c C M h) / (1 - df1ErrGain c C * β)

/-- `Yb = Y + E`, with `Y = df1OutBound` and `E = df1ErrBound`: a bound on every computed
output. -/
noncomputable def df1ComputedBound (c : CoeffsReal) (C : Contraction c) (M α β : ℝ)
    (h : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  df1OutBound c C M h + df1ErrBound c C M α β h

/-- What the induction carries from step to step. `h` is the computed history, `z₁`, `z₂` the exact
previous outputs: the stored inputs are at most `M`, the exact outputs at most `Y`, their matching
transposed-form state measures at most `R`, the output errors are at most `E`, and the pair
`stateOfHistory` makes from the errors measures at most `Ê`. -/
structure Df1Invariant (c : CoeffsReal) (C : Contraction c) (M Y R E Ê : ℝ)
    (h : ℝ × ℝ × ℝ × ℝ) (z₁ z₂ : ℝ) : Prop where
  x1_le : |h.1| ≤ M
  x2_le : |h.2.1| ≤ M
  z1_le : |z₁| ≤ Y
  z2_le : |z₂| ≤ Y
  exact_le : C.N (c.b1 * h.1 + c.b2 * h.2.1 - c.a1 * z₁ - c.a2 * z₂) (c.b2 * h.1 - c.a2 * z₁) ≤ R
  e1_le : |h.2.2.1 - z₁| ≤ E
  e2_le : |h.2.2.2 - z₂| ≤ E
  err_le : C.N (-c.a1 * (h.2.2.1 - z₁) - c.a2 * (h.2.2.2 - z₂)) (-c.a2 * (h.2.2.1 - z₁)) ≤ Ê

/-- The computed previous outputs are at most `Y + E`. -/
theorem Df1Invariant.y_le {c : CoeffsReal} {C : Contraction c} {M Y R E Ê z₁ z₂ : ℝ}
    {h : ℝ × ℝ × ℝ × ℝ} (I : Df1Invariant c C M Y R E Ê h z₁ z₂) :
    |h.2.2.1| ≤ Y + E ∧ |h.2.2.2| ≤ Y + E := by
  have k₁ := abs_add_le z₁ (h.2.2.1 - z₁)
  have k₂ := abs_add_le z₂ (h.2.2.2 - z₂)
  rw [add_sub_cancel] at k₁ k₂
  exact ⟨by linarith [I.z1_le, I.e1_le], by linarith [I.z2_le, I.e2_le]⟩

/-- One step of the induction behind `df1_block_error_real`. Let the invariant hold, let the input
`x` be at most `M`, and let the computed output `y` be within `L` of the exact step from the
computed history. If `ρ·R + K·inputGain·M ≤ R`, `ρ·Ê + K·((|a1| + |a2|)·L) ≤ Ê`,
`|b0|·M + cInf·R ≤ Y` and `cInf·Ê + L ≤ E`, then the invariant holds for the next histories. -/
theorem df1_block_step (c : CoeffsReal) (C : Contraction c) {M Y R E Ê L x y z₁ z₂ : ℝ}
    {h : ℝ × ℝ × ℝ × ℝ}
    (hR : C.ρ * R + C.K * inputGain c * M ≤ R)
    (hE : C.ρ * Ê + C.K * ((|c.a1| + |c.a2|) * L) ≤ Ê)
    (hY : |c.b0| * M + C.cInf * R ≤ Y) (hEL : C.cInf * Ê + L ≤ E)
    (I : Df1Invariant c C M Y R E Ê h z₁ z₂) (hx : |x| ≤ M) (hy : |y - df1Out_real c h x| ≤ L) :
    Df1Invariant c C M Y R E Ê (x, h.1, y, h.2.2.1)
      (df1Out_real c (h.1, h.2.1, z₁, z₂) x) z₁ := by
  obtain ⟨x1, x2, y1, y2⟩ := h
  obtain ⟨hx1, hx2, hz1, hz2, hr, he1, he2, he⟩ := I
  simp only [df1Out_real] at *
  set r₁ := c.b1 * x1 + c.b2 * x2 - c.a1 * z₁ - c.a2 * z₂ with hr₁
  set r₂ := c.b2 * x1 - c.a2 * z₁ with hr₂
  set v₁ := -c.a1 * (y1 - z₁) - c.a2 * (y2 - z₂) with hv₁
  set v₂ := -c.a2 * (y1 - z₁) with hv₂
  set z := c.b0 * x + c.b1 * x1 + c.b2 * x2 - c.a1 * z₁ - c.a2 * z₂ with hz
  set δ := y - (c.b0 * x + c.b1 * x1 + c.b2 * x2 - c.a1 * y1 - c.a2 * y2) with hδ
  have ez : z = c.b0 * x + r₁ := by rw [hz, hr₁]; ring
  have ee : y - z = v₁ + δ := by rw [hz, hv₁, hδ]; ring
  have hz_le : |z| ≤ Y := by
    rw [ez]
    refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ (C.fst_le hr)) hY)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have he_le : |y - z| ≤ E := by
    rw [ee]
    exact (abs_add_le _ _).trans ((add_le_add (C.fst_le he) hy).trans hEL)
  refine ⟨hx, hx1, hz_le, hz1, ?_, he_le, he1, ?_⟩
  · have e1 : c.b1 * x + c.b2 * x1 - c.a1 * z - c.a2 * z₁ =
        -c.a1 * r₁ + 1 * r₂ + (c.b1 - c.a1 * c.b0) * x := by rw [ez, hr₂]; ring
    have e2 : c.b2 * x - c.a2 * z = -c.a2 * r₁ + 0 * r₂ + (c.b2 - c.a2 * c.b0) * x := by
      rw [ez]; ring
    simp only
    rw [e1, e2]
    exact C.map_add_le hr (two_state.abs_mul_add_abs_mul_le hx) (by rw [← mul_assoc]; exact hR)
  · have e1 : -c.a1 * (y - z) - c.a2 * (y1 - z₁) = -c.a1 * v₁ + 1 * v₂ + -c.a1 * δ := by
      rw [ee, hv₂]; ring
    have e2 : -c.a2 * (y - z) = -c.a2 * v₁ + 0 * v₂ + -c.a2 * δ := by rw [ee]; ring
    simp only
    rw [e1, e2]
    refine C.map_add_le he ?_ hE
    simpa only [abs_neg] using two_state.abs_mul_add_abs_mul_le (b₁ := -c.a1) (b₂ := -c.a2) hy

/-- The constants of `df1_block_error_real` satisfy what `df1_block_step` needs, when `0 ≤ M`,
`0 ≤ α`, `0 ≤ β`, `g·β < 1` (`g = df1ErrGain c C`) and the stored inputs of the starting history
`h` are at most `M`: with `Y = df1OutBound`, `R = exactStateBound`, `E = df1ErrBound`,
`L = α + β·(Y + E)` and `Ê = K·((|a1| + |a2|)·L)/(1 − ρ)`, its four inequalities hold, and so does
the invariant for `h` against its own outputs. -/
theorem df1_block_constants (c : CoeffsReal) (C : Contraction c) (M α β : ℝ)
    (h : ℝ × ℝ × ℝ × ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hx1 : |h.1| ≤ M) (hx2 : |h.2.1| ≤ M)
    (hsmall : df1ErrGain c C * β < 1) :
    let Y := df1OutBound c C M h
    let R := exactStateBound c C M (stateOfHistory c h)
    let E := df1ErrBound c C M α β h
    let L := α + β * df1ComputedBound c C M α β h
    let Ê := C.K * ((|c.a1| + |c.a2|) * L) / (1 - C.ρ)
    C.ρ * R + C.K * inputGain c * M ≤ R ∧ C.ρ * Ê + C.K * ((|c.a1| + |c.a2|) * L) ≤ Ê ∧
      |c.b0| * M + C.cInf * R ≤ Y ∧ C.cInf * Ê + L ≤ E ∧ 0 ≤ E ∧
      Df1Invariant c C M Y R E Ê h h.2.2.1 h.2.2.2 := by
  intro Y R E L Ê
  have h1ρ : 0 < 1 - C.ρ := by linarith [C.ρ_lt_one]
  have hK := C.K_nonneg
  have hci := C.cInf_nonneg
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hx1
  have hG : 0 ≤ inputGain c := by unfold inputGain; positivity
  have hr : C.N (stateOfHistory c h).1 (stateOfHistory c h).2 ≤ R := C.le_exactBound _ _ hG hM0
  have hR0 : 0 ≤ R := (C.nonneg _ _).trans hr
  have hYdef : Y = max |h.2.2.1| |h.2.2.2| + |c.b0| * M + C.cInf * R := rfl
  have hmax : 0 ≤ max |h.2.2.1| |h.2.2.2| := (abs_nonneg _).trans (le_max_left _ _)
  have hbM : 0 ≤ |c.b0| * M := by positivity
  have hcR : 0 ≤ C.cInf * R := by positivity
  have hY0 : 0 ≤ Y := by linarith
  have hg : 1 ≤ df1ErrGain c C := by
    have : 0 ≤ C.cInf * C.K * (|c.a1| + |c.a2|) / (1 - C.ρ) := by positivity
    unfold df1ErrGain; linarith
  have hD : 0 < 1 - df1ErrGain c C * β := by linarith
  have hE0 : 0 ≤ E := by
    have : 0 ≤ df1ErrGain c C := by linarith
    exact div_nonneg (by positivity) hD.le
  have hEeq : E * (1 - df1ErrGain c C * β) = df1ErrGain c C * (α + β * Y) :=
    div_mul_cancel₀ _ hD.ne'
  have hLdef : L = α + β * (Y + E) := rfl
  have hL0 : 0 ≤ L := by rw [hLdef]; positivity
  have hgL : df1ErrGain c C * L = E := by rw [hLdef]; linear_combination -hEeq
  have hEL : C.cInf * Ê + L = E := by
    rw [← hgL]; simp only [Ê, df1ErrGain]; ring
  have hÊ0 : 0 ≤ Ê := div_nonneg (by positivity) h1ρ.le
  have hz : C.N (-c.a1 * (h.2.2.1 - h.2.2.1) - c.a2 * (h.2.2.2 - h.2.2.2))
      (-c.a2 * (h.2.2.1 - h.2.2.1)) ≤ Ê := by
    have := C.sub_self_le (s₁ := 0) (s₂ := 0) hÊ0
    simpa using this
  refine ⟨C.exactBound_invariant _ _ _ M, C.errBound_invariant _, by linarith, hEL.le, hE0,
    hx1, hx2, ?_, ?_, hr, by simpa using hE0, by simpa using hE0, hz⟩
  · linarith [le_max_left |h.2.2.1| |h.2.2.2|]
  · linarith [le_max_right |h.2.2.1| |h.2.2.2|]

/-- **Whole-block error of direct form I, on real numbers.** Let `C` be a `Contraction`, `0 ≤ α`,
`0 ≤ β`, `g·β < 1` with `g = df1ErrGain c C`, every input in `xs` and both stored inputs of the
starting history `h` at most `M`, and let `Df1WithinLocalErr c Yb M L h xs f ys` hold with
`Yb = df1ComputedBound c C M α β h` and `L = α + β·Yb`. Then, for a list `xs` of any length, `ys`
and the outputs of `df1_real c h xs` have the same length, each `y` in `ys` is within
`E = df1ErrBound c C M α β h` of the corresponding exact output, `f`'s two inputs equal those of the
exact final history, and its two outputs are within `E` of them. -/
theorem df1_block_error_real (c : CoeffsReal) (C : Contraction c) (M α β : ℝ) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hsmall : df1ErrGain c C * β < 1) (xs : List ℝ) (h f : ℝ × ℝ × ℝ × ℝ)
    (ys : List ℝ) (hx1 : |h.1| ≤ M) (hx2 : |h.2.1| ≤ M) (hM : ∀ x ∈ xs, |x| ≤ M)
    (hw : Df1WithinLocalErr c (df1ComputedBound c C M α β h) M
      (α + β * df1ComputedBound c C M α β h) h xs f ys) :
    let E := df1ErrBound c C M α β h
    let F := df1State_real c h xs
    List.Forall₂ (fun y e => |y - e| ≤ E) ys (df1_real c h xs) ∧
      f.1 = F.1 ∧ f.2.1 = F.2.1 ∧ |f.2.2.1 - F.2.2.1| ≤ E ∧ |f.2.2.2 - F.2.2.2| ≤ E := by
  obtain ⟨hR, hE, hY, hEL, -, hI⟩ := df1_block_constants c C M α β h hα hβ hx1 hx2 hsmall
  -- The induction, with the constants fixed and the two histories sharing their inputs.
  have main : ∀ (xs : List ℝ) (g f : ℝ × ℝ × ℝ × ℝ) (z₁ z₂ : ℝ) (ys : List ℝ),
      (∀ x ∈ xs, |x| ≤ M) →
      Df1Invariant c C M (df1OutBound c C M h) (exactStateBound c C M (stateOfHistory c h))
        (df1ErrBound c C M α β h)
        (C.K * ((|c.a1| + |c.a2|) * (α + β * df1ComputedBound c C M α β h)) / (1 - C.ρ))
        g z₁ z₂ →
      Df1WithinLocalErr c (df1ComputedBound c C M α β h) M
        (α + β * df1ComputedBound c C M α β h) g xs f ys →
      let F := df1State_real c (g.1, g.2.1, z₁, z₂) xs
      List.Forall₂ (fun y e => |y - e| ≤ df1ErrBound c C M α β h) ys
          (df1_real c (g.1, g.2.1, z₁, z₂) xs) ∧
        f.1 = F.1 ∧ f.2.1 = F.2.1 ∧ |f.2.2.1 - F.2.2.1| ≤ df1ErrBound c C M α β h ∧
        |f.2.2.2 - F.2.2.2| ≤ df1ErrBound c C M α β h := by
    intro xs
    induction xs with
    | nil =>
      intro g f z₁ z₂ ys _ I hw
      cases ys with
      | nil =>
        simp only [Df1WithinLocalErr] at hw
        subst hw
        exact ⟨List.Forall₂.nil, rfl, rfl, I.e1_le, I.e2_le⟩
      | cons => simp [Df1WithinLocalErr] at hw
    | cons x xs ih =>
      intro g f z₁ z₂ ys hM I hw
      cases ys with
      | nil => simp [Df1WithinLocalErr] at hw
      | cons y ys =>
        obtain ⟨hloc, hrest⟩ := hw
        have hx := hM x (by simp)
        have hy := hloc hx I.x1_le I.x2_le I.y_le.1 I.y_le.2
        have I' := df1_block_step c C hR hE hY hEL I hx hy
        obtain ⟨h1, h2⟩ := ih _ f _ _ ys (fun w hw => hM w (List.mem_cons_of_mem _ hw)) I' hrest
        exact ⟨List.Forall₂.cons I'.e1_le h1, h2⟩
  exact main xs h f _ _ ys hM hI hw

/-! ## One step's roundings -/

/-- `α`: the part of the bound on one direct form I step's roundings that does not grow with the
outputs, for unit roundoff `u`, underflow error `η` and inputs at most `M`:
`6·u·(|b0| + |b1| + |b2|)·M + 10·η`. -/
noncomputable def df1LocalErrBase (c : CoeffsReal) (u η M : ℝ) : ℝ :=
  6 * u * ((|c.b0| + |c.b1| + |c.b2|) * M) + 10 * η

/-- `β`: how fast the bound on one direct form I step's roundings grows with the bound on the two
previous outputs, for unit roundoff `u`: `6·u·(|a1| + |a2|)`. -/
noncomputable def df1LocalErrSlope (c : CoeffsReal) (u : ℝ) : ℝ := 6 * u * (|c.a1| + |c.a2|)

/-- `df1LocalErrBase` is nonnegative. -/
theorem df1LocalErrBase_nonneg (c : CoeffsReal) {u η M : ℝ} (hu : 0 ≤ u) (hη : 0 ≤ η)
    (hM : 0 ≤ M) : 0 ≤ df1LocalErrBase c u η M := by
  unfold df1LocalErrBase; positivity

/-- `df1LocalErrSlope` is nonnegative. -/
theorem df1LocalErrSlope_nonneg (c : CoeffsReal) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ df1LocalErrSlope c u := by
  unfold df1LocalErrSlope; positivity

/-- `V`: a bound on the exact value of each of the nine operations of one direct form I step (by
`df1_step_values_le`), for underflow error `η`, inputs at most `M` and previous outputs at most
`Yb`: `2·((|b0| + |b1| + |b2|)·M + (|a1| + |a2|)·Yb) + 10·η`. -/
noncomputable def df1StepValueBound (c : CoeffsReal) (η M Yb : ℝ) : ℝ :=
  2 * ((|c.b0| + |c.b1| + |c.b2|) * M + (|c.a1| + |c.a2|) * Yb) + 10 * η

/-- One rounding `r` of an exact value `e` with `|e| ≤ E`, within `u·|e| + η` of `e`, is within
`u·E + η` of `e` and at most `(65/64)·E + η` in size (when `0 ≤ u ≤ 1/64`). -/
theorem round_bounds_small {r e E u η : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 64)
    (h : |r - e| ≤ u * |e| + η) (hE : |e| ≤ E) :
    |r - e| ≤ u * E + η ∧ |r| ≤ 65 / 64 * E + η := by
  have h1 := mul_le_mul_of_nonneg_left hE hu0
  have h2 : u * E ≤ 1 / 64 * E := mul_le_mul_of_nonneg_right hu1 ((abs_nonneg _).trans hE)
  have h3 := abs_add_le (r - e) e
  rw [sub_add_cancel] at h3
  constructor <;> linarith

/-- **One direct form I step's roundings, on real numbers.** The step computed with nine
roundings, each within `u·|e| + η` of the exact operation `e` on the computed operands:
`P0 ≈ b0·X`, `P1 ≈ b1·X1`, `S1 ≈ P0 + P1`, `P2 ≈ b2·X2`, `S2 ≈ S1 + P2`, `Q1 ≈ a1·Y1`,
`S3 ≈ S2 - Q1`, `Q2 ≈ a2·Y2`, output `Y ≈ S3 - Q2`. If `0 ≤ u ≤ 1/64`, `0 ≤ η`,
`|X|, |X1|, |X2| ≤ M` and `|Y1|, |Y2| ≤ Yb`, then `Y` is within
`df1LocalErrBase c u η M + df1LocalErrSlope c u · Yb` of the exact step. -/
theorem df1_step_localErr (c : CoeffsReal)
    {u η M Yb X X1 X2 Y1 Y2 P0 P1 S1 P2 S2 Q1 S3 Q2 Y : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 64) (hη : 0 ≤ η)
    (hX : |X| ≤ M) (hX1 : |X1| ≤ M) (hX2 : |X2| ≤ M) (hY1 : |Y1| ≤ Yb) (hY2 : |Y2| ≤ Yb)
    (hP0 : |P0 - c.b0 * X| ≤ u * |c.b0 * X| + η)
    (hP1 : |P1 - c.b1 * X1| ≤ u * |c.b1 * X1| + η)
    (hS1 : |S1 - (P0 + P1)| ≤ u * |P0 + P1| + η)
    (hP2 : |P2 - c.b2 * X2| ≤ u * |c.b2 * X2| + η)
    (hS2 : |S2 - (S1 + P2)| ≤ u * |S1 + P2| + η)
    (hQ1 : |Q1 - c.a1 * Y1| ≤ u * |c.a1 * Y1| + η)
    (hS3 : |S3 - (S2 - Q1)| ≤ u * |S2 - Q1| + η)
    (hQ2 : |Q2 - c.a2 * Y2| ≤ u * |c.a2 * Y2| + η)
    (hY : |Y - (S3 - Q2)| ≤ u * |S3 - Q2| + η) :
    |Y - df1Out_real c (X1, X2, Y1, Y2) X| ≤
      df1LocalErrBase c u η M + df1LocalErrSlope c u * Yb := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hX
  have hYb : 0 ≤ Yb := (abs_nonneg _).trans hY1
  have hm : ∀ {a v B : ℝ}, |v| ≤ B → |a * v| ≤ |a| * B := fun h => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  obtain ⟨e0, p0⟩ := round_bounds_small hu0 hu1 hP0 (hm hX)
  obtain ⟨e1, p1⟩ := round_bounds_small hu0 hu1 hP1 (hm hX1)
  obtain ⟨e2, p2⟩ := round_bounds_small hu0 hu1 hP2 (hm hX2)
  obtain ⟨f1, q1⟩ := round_bounds_small hu0 hu1 hQ1 (hm hY1)
  obtain ⟨f2, q2⟩ := round_bounds_small hu0 hu1 hQ2 (hm hY2)
  obtain ⟨g1, s1⟩ := round_bounds_small hu0 hu1 hS1 ((abs_add_le _ _).trans (add_le_add p0 p1))
  obtain ⟨g2, s2⟩ := round_bounds_small hu0 hu1 hS2 ((abs_add_le _ _).trans (add_le_add s1 p2))
  obtain ⟨g3, s3⟩ := round_bounds_small hu0 hu1 hS3 ((abs_sub _ _).trans (add_le_add s2 q1))
  obtain ⟨g4, -⟩ := round_bounds_small hu0 hu1 hY ((abs_sub _ _).trans (add_le_add s3 q2))
  -- The error is the sum of the nine roundings.
  have key : |Y - df1Out_real c (X1, X2, Y1, Y2) X| ≤
      |Y - (S3 - Q2)| + |S3 - (S2 - Q1)| + |S2 - (S1 + P2)| + |S1 - (P0 + P1)| +
        |P0 - c.b0 * X| + |P1 - c.b1 * X1| + |P2 - c.b2 * X2| + |Q1 - c.a1 * Y1| +
        |Q2 - c.a2 * Y2| := by
    have e : Y - df1Out_real c (X1, X2, Y1, Y2) X =
        (Y - (S3 - Q2)) + (S3 - (S2 - Q1)) + (S2 - (S1 + P2)) + (S1 - (P0 + P1)) +
          (P0 - c.b0 * X) + (P1 - c.b1 * X1) + (P2 - c.b2 * X2) - (Q1 - c.a1 * Y1) -
          (Q2 - c.a2 * Y2) := by simp only [df1Out_real]; ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ le_rfl)) le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have m0 : 0 ≤ u * (|c.b0| * M) := by positivity
  have m1 : 0 ≤ u * (|c.b1| * M) := by positivity
  have m2 : 0 ≤ u * (|c.b2| * M) := by positivity
  have m3 : 0 ≤ u * (|c.a1| * Yb) := by positivity
  have m4 : 0 ≤ u * (|c.a2| * Yb) := by positivity
  have m5 : u * η ≤ 1 / 64 * η := mul_le_mul_of_nonneg_right hu1 hη
  simp only [df1LocalErrBase, df1LocalErrSlope]
  linarith

/-- **One direct form I step's exact operation values, on real numbers.** With the names of
`df1_step_localErr`: if `0 ≤ u ≤ 1/64`, `0 ≤ η`, `|X|, |X1|, |X2| ≤ M` and `|Y1|, |Y2| ≤ Yb`, then
the exact value of each of the nine operations, computed from the earlier rounded results, is at
most `V = df1StepValueBound c η M Yb` in size. Each bound assumes only the roundings that come
before that operation. -/
theorem df1_step_values_le (c : CoeffsReal) {u η M Yb X X1 X2 Y1 Y2 P0 P1 S1 P2 S2 Q1 S3 Q2 : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 64) (hη : 0 ≤ η)
    (hX : |X| ≤ M) (hX1 : |X1| ≤ M) (hX2 : |X2| ≤ M) (hY1 : |Y1| ≤ Yb) (hY2 : |Y2| ≤ Yb) :
    let V := df1StepValueBound c η M Yb
    (|c.b0 * X| ≤ V ∧ |c.b1 * X1| ≤ V ∧ |c.b2 * X2| ≤ V ∧ |c.a1 * Y1| ≤ V ∧ |c.a2 * Y2| ≤ V) ∧
      (|P0 - c.b0 * X| ≤ u * |c.b0 * X| + η → |P1 - c.b1 * X1| ≤ u * |c.b1 * X1| + η →
        |P0 + P1| ≤ V ∧
        (|S1 - (P0 + P1)| ≤ u * |P0 + P1| + η → |P2 - c.b2 * X2| ≤ u * |c.b2 * X2| + η →
          |S1 + P2| ≤ V ∧
          (|S2 - (S1 + P2)| ≤ u * |S1 + P2| + η → |Q1 - c.a1 * Y1| ≤ u * |c.a1 * Y1| + η →
            |S2 - Q1| ≤ V ∧
            (|S3 - (S2 - Q1)| ≤ u * |S2 - Q1| + η → |Q2 - c.a2 * Y2| ≤ u * |c.a2 * Y2| + η →
              |S3 - Q2| ≤ V)))) := by
  intro V
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hX
  have hYb : 0 ≤ Yb := (abs_nonneg _).trans hY1
  have hm : ∀ {a v B : ℝ}, |v| ≤ B → |a * v| ≤ |a| * B := fun h => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have m0 : 0 ≤ |c.b0| * M := by positivity
  have m1 : 0 ≤ |c.b1| * M := by positivity
  have m2 : 0 ≤ |c.b2| * M := by positivity
  have m3 : 0 ≤ |c.a1| * Yb := by positivity
  have m4 : 0 ≤ |c.a2| * Yb := by positivity
  have hV : V = 2 * (|c.b0| * M) + 2 * (|c.b1| * M) + 2 * (|c.b2| * M) + 2 * (|c.a1| * Yb) +
      2 * (|c.a2| * Yb) + 10 * η := by simp only [V, df1StepValueBound]; ring
  have v0 := hm (a := c.b0) hX
  have v1 := hm (a := c.b1) hX1
  have v2 := hm (a := c.b2) hX2
  have v3 := hm (a := c.a1) hY1
  have v4 := hm (a := c.a2) hY2
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩, fun hP0 hP1 => ?_⟩
  have p0 := (round_bounds_small hu0 hu1 hP0 v0).2
  have p1 := (round_bounds_small hu0 hu1 hP1 v1).2
  have w1 := (abs_add_le P0 P1).trans (add_le_add p0 p1)
  refine ⟨by linarith, fun hS1 hP2 => ?_⟩
  have p2 := (round_bounds_small hu0 hu1 hP2 v2).2
  have w2 := (abs_add_le S1 P2).trans (add_le_add (round_bounds_small hu0 hu1 hS1 w1).2 p2)
  refine ⟨by linarith, fun hS2 hQ1 => ?_⟩
  have q1 := (round_bounds_small hu0 hu1 hQ1 v3).2
  have w3 := (abs_sub S2 Q1).trans (add_le_add (round_bounds_small hu0 hu1 hS2 w2).2 q1)
  refine ⟨by linarith, fun hS3 hQ2 => ?_⟩
  have q2 := (round_bounds_small hu0 hu1 hQ2 v4).2
  have w4 := (abs_sub S3 Q2).trans (add_le_add (round_bounds_small hu0 hu1 hS3 w3).2 q2)
  linarith

end conjure_dsp_lib.biquad

end
