module

public import ConjureDSPLib.FftReal.Basic
public import ConjureDSPLib.Complex.Basic

/-!
# The real FFT of a negated input

What the two precisions' proofs that negating the input negates the output share:

1. `forward_rel`, `inverse_rel`: a relation between numbers that `+`, `-` and multiplying by the
   same number preserve passes from the inputs of the transforms to their outputs.
2. `NegUpToZero x y`, for Lean's unpacked floats: `y` is `-x`, or both are zeros (of any signs).
   Addition, subtraction and multiplication by the same number preserve it (`negUpToZero_add`,
   `negUpToZero_sub`, `negUpToZero_mul`), and so does packing and unpacking (`unpack_pack_neg`).
-/

@[expose] public section

namespace conjure_dsp_lib.fft_real

/-! ## Relations that the passes preserve -/

/-- `R` passes through `+`, `-` and multiplication by the same number on the right. -/
structure Preserved {α : Type} [Add α] [Sub α] [Mul α] (R : α → α → Prop) : Prop where
  add : ∀ {a a' b b'}, R a a' → R b b' → R (a + b) (a' + b')
  sub : ∀ {a a' b b'}, R a a' → R b b' → R (a - b) (a' - b')
  mul : ∀ {a a'} (c), R a a' → R (a * c) (a' * c)

variable {α : Type} [Add α] [Sub α] [Mul α] {R : α → α → Prop}

omit [Add α] [Sub α] [Mul α] in
theorem blocks_rel {m n : ℕ} (hn : m ∣ n) (hm : 0 < m) {B : (ℕ → α) → ℕ → α}
    (hB : ∀ s s' : ℕ → α, (∀ r < m, R (s r) (s' r)) → ∀ r < m, R (B s r) (B s' r))
    {s s' : ℕ → α} (h : ∀ k < n, R (s k) (s' k)) :
    ∀ k < n, R (blocks m B s k) (blocks m B s' k) := by
  intro k hk
  refine hB _ _ (fun r hr => h _ ?_) _ (Nat.mod_lt _ hm)
  exact block_lt hn hk hr

theorem direct4_rel (hR : Preserved R) {a b c d a' b' c' d' : α} (ha : R a a') (hb : R b b')
    (hc : R c c') (hd : R d d') (r : ℕ) : R (direct4 a b c d r) (direct4 a' b' c' d' r) := by
  unfold direct4
  split
  · exact hR.add (hR.add ha hb) (hR.add hc hd)
  · exact hR.sub ha hb
  · exact hR.sub (hR.add ha hb) (hR.add hc hd)
  · exact hR.sub hc hd

theorem direct8_rel (hR : Preserved R) (q : α) (s s' : ℕ → α) (h : ∀ r < 8, R (s r) (s' r)) :
    ∀ r < 8, R (direct8 q s r) (direct8 q s' r) := by
  intro r _
  unfold direct8
  split <;> repeat' first
    | exact h _ (by norm_num) | apply hR.add | apply hR.sub | apply hR.mul

theorem inverse8_rel (hR : Preserved R) (q two : α) (s s' : ℕ → α)
    (h : ∀ r < 8, R (s r) (s' r)) : ∀ r < 8, R (inverse8 q two s r) (inverse8 q two s' r) := by
  intro r _
  unfold inverse8
  split <;> repeat' first
    | exact h _ (by norm_num) | apply hR.add | apply hR.sub | apply hR.mul

theorem inverse4_rel (hR : Preserved R) (two : α) (s s' : ℕ → α)
    (h : ∀ r < 4, R (s r) (s' r)) : ∀ r < 4, R (inverse4 two s r) (inverse4 two s' r) := by
  intro r _
  unfold inverse4
  split <;> repeat' first
    | exact h _ (by norm_num) | apply hR.add | apply hR.sub | apply hR.mul

theorem directBlock_rel (hR : Preserved R) (t : ℕ → α) (h : ℕ) (s s' : ℕ → α)
    (hs : ∀ r < 4 * h, R (s r) (s' r)) :
    ∀ r < 4 * h, R (directBlock t h s r) (directBlock t h s' r) := by
  intro r hr
  unfold directBlock
  split_ifs <;> repeat' first
    | exact hs _ (by omega) | apply hR.add | apply hR.sub | apply hR.mul

theorem inverseBlock_rel (hR : Preserved R) (two : α) (t : ℕ → α) (h : ℕ) (s s' : ℕ → α)
    (hs : ∀ r < 4 * h, R (s r) (s' r)) :
    ∀ r < 4 * h, R (inverseBlock two t h s r) (inverseBlock two t h s' r) := by
  intro r hr
  unfold inverseBlock
  split_ifs <;> repeat' first
    | exact hs _ (by omega) | apply hR.add | apply hR.sub | apply hR.mul

/-- A relation that `+`, `-` and multiplying by the same number preserve passes through the
forward transform. -/
theorem forward_rel (hR : Preserved R) (q : α) (trig : ℕ → α) (bits : ℕ) {x x' : ℕ → α}
    (h : ∀ k < 2 ^ bits, R (x k) (x' k)) :
    ∀ k < 2 ^ bits, R (forward q trig bits x k) (forward q trig bits x' k) := by
  intro k hk
  match bits with
  | 0 => exact h k hk
  | 1 =>
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    simp only [forward]
    split_ifs
    exacts [hR.add h0 h1, hR.sub h0 h1]
  | 2 =>
    exact direct4_rel hR (h 0 (by norm_num)) (h 2 (by norm_num)) (h 1 (by norm_num))
      (h 3 (by norm_num)) k
  | b + 3 =>
    have key : ∀ j ≤ b, ∀ k < 2 ^ (b + 3), R (directPasses q trig (b + 3) x j k)
        (directPasses q trig (b + 3) x' j k) := by
      intro j hj
      induction j with
      | zero =>
        refine blocks_rel ⟨2 ^ b, by ring⟩ (by norm_num) (direct8_rel hR q) ?_
        refine blocks_rel ⟨2 ^ (b + 1), by ring⟩ (by norm_num) (fun s s' hs r _ =>
          direct4_rel hR (hs 0 (by norm_num)) (hs 1 (by norm_num)) (hs 2 (by norm_num))
            (hs 3 (by norm_num)) r) fun k _ => h _ (rev_lt _ _)
      | succ j ih =>
        refine blocks_rel ?_ (by positivity) (directBlock_rel hR _ _) (ih (by omega))
        rw [show 4 * 2 ^ (j + 2) = 2 ^ (j + 4) by ring]
        exact pow_dvd_pow 2 (by omega)
    exact key b le_rfl k hk

/-- The same for the inverse transform. -/
theorem inverse_rel (hR : Preserved R) (q two : α) (trig : ℕ → α) (bits : ℕ) {f f' : ℕ → α}
    (h : ∀ k < 2 ^ bits, R (f k) (f' k)) :
    ∀ k < 2 ^ bits, R (inverse q two trig bits f k) (inverse q two trig bits f' k) := by
  intro k hk
  match bits with
  | 0 => exact h k hk
  | 1 =>
    have h0 := h 0 (by norm_num)
    have h1 := h 1 (by norm_num)
    simp only [inverse]
    split_ifs
    exacts [hR.add h0 h1, hR.sub h0 h1]
  | 2 => exact inverse4_rel hR two f f' h _ (rev_lt 2 k)
  | b + 3 =>
    have key : ∀ j ≤ b, ∀ k < 2 ^ (b + 3), R (inversePasses two trig b f j k)
        (inversePasses two trig b f' j k) := by
      intro j hj
      induction j with
      | zero => exact h
      | succ j ih =>
        refine blocks_rel ?_ (by positivity) (inverseBlock_rel hR two _ _) (ih (by omega))
        rw [show 4 = 2 ^ 2 by norm_num, ← pow_add]
        exact pow_dvd_pow 2 (by omega)
    refine blocks_rel ⟨2 ^ (b + 1), by ring⟩ (by norm_num) (inverse4_rel hR two) ?_ _ (rev_lt _ _)
    exact blocks_rel ⟨2 ^ b, by ring⟩ (by norm_num) (inverse8_rel hR q two) (key b le_rfl)

/-! ## Negation in Lean's float model -/

open Float.Model (UnpackedFloat Format)
open Float.Model.UnpackedFloat

/-- `y` is `-x`, or `x` and `y` are both zeros, of any signs. -/
def NegUpToZero (x y : UnpackedFloat) : Prop := y = x.neg ∨ ∃ s t, x = .zero s ∧ y = .zero t

theorem round_neg (spec : Format) (s : Sign) (m : ℕ) (e : ℤ) :
    UnpackedFloat.round spec (-s) m e = (UnpackedFloat.round spec s m e).neg := by
  unfold UnpackedFloat.round roundWithAccuracy
  dsimp only
  split_ifs <;> rfl

theorem roundWithAccuracy_neg (spec : Format) (s : Sign) (m : ℕ) (e : ℤ) (a : Accuracy) :
    roundWithAccuracy spec (-s) m e a = (roundWithAccuracy spec s m e a).neg := by
  unfold roundWithAccuracy
  dsimp only
  split_ifs <;> rfl

theorem normalize_neg (spec : Format) (m e : ℤ) :
    NegUpToZero (UnpackedFloat.normalize spec m e .positive)
      (UnpackedFloat.normalize spec (-m) e .positive) := by
  unfold UnpackedFloat.normalize
  rcases lt_trichotomy m 0 with h | rfl | h
  · rw [Int.compare_eq_lt.mpr h, Int.compare_eq_gt.mpr (by omega : 0 < -m)]
    exact Or.inl (round_neg spec .negative _ e)
  · exact Or.inr ⟨_, _, rfl, rfl⟩
  · rw [Int.compare_eq_gt.mpr h, Int.compare_eq_lt.mpr (by omega : -m < 0)]
    refine Or.inl ?_
    dsimp only
    rw [neg_neg]
    exact round_neg spec .positive _ e

theorem apply_neg (s : Sign) (n : ℤ) : (-s).apply n = -(s.apply n) := by
  cases s
  · exact (neg_neg n).symm
  · rfl

theorem negUpToZero_add (spec : Format) {x x' y y' : UnpackedFloat} (hx : NegUpToZero x x')
    (hy : NegUpToZero y y') : NegUpToZero (add spec x y) (add spec x' y') := by
  rcases hx with rfl | ⟨s, s', rfl, rfl⟩ <;> rcases hy with rfl | ⟨t, t', rfl, rfl⟩
  · cases x <;> cases y <;> simp only [add, UnpackedFloat.neg]
    case finite.finite =>
      rw [apply_neg, apply_neg, ← neg_add]
      exact normalize_neg _ _ _
    case zero.zero s t =>
      right; split_ifs <;> exact ⟨_, _, rfl, rfl⟩
    case infinity.infinity s t => cases s <;> cases t <;> exact Or.inl rfl
    all_goals exact Or.inl rfl
  · cases x <;> simp only [add, UnpackedFloat.neg]
    case zero => right; split_ifs <;> exact ⟨_, _, rfl, rfl⟩
    all_goals exact Or.inl rfl
  · cases y <;> simp only [add, UnpackedFloat.neg]
    case zero => right; split_ifs <;> exact ⟨_, _, rfl, rfl⟩
    all_goals exact Or.inl rfl
  · simp only [add]
    right; split_ifs <;> exact ⟨_, _, rfl, rfl⟩

theorem negUpToZero_sub (spec : Format) {x x' y y' : UnpackedFloat} (hx : NegUpToZero x x')
    (hy : NegUpToZero y y') : NegUpToZero (sub spec x y) (sub spec x' y') := by
  rcases hx with rfl | ⟨s, s', rfl, rfl⟩ <;> rcases hy with rfl | ⟨t, t', rfl, rfl⟩
  · cases x <;> cases y <;> simp only [sub, UnpackedFloat.neg]
    case finite.finite =>
      rw [apply_neg, apply_neg, ← neg_sub']
      exact normalize_neg _ _ _
    case zero.zero s t =>
      right; split_ifs <;> exact ⟨_, _, rfl, rfl⟩
    case infinity.infinity s t => cases s <;> cases t <;> exact Or.inl rfl
    all_goals exact Or.inl rfl
  · cases x <;> simp only [sub, UnpackedFloat.neg]
    case zero => right; split_ifs <;> exact ⟨_, _, rfl, rfl⟩
    all_goals exact Or.inl rfl
  · cases y <;> simp only [sub, UnpackedFloat.neg]
    case zero => right; split_ifs <;> exact ⟨_, _, rfl, rfl⟩
    all_goals exact Or.inl rfl
  · simp only [sub]
    right; split_ifs <;> exact ⟨_, _, rfl, rfl⟩

theorem sign_neg_mul (s t : Sign) : -s * t = -(s * t) := by cases s <;> cases t <;> rfl

theorem negUpToZero_mul (spec : Format) {x x' : UnpackedFloat} (y : UnpackedFloat)
    (hx : NegUpToZero x x') : NegUpToZero (mul spec x y) (mul spec x' y) := by
  rcases hx with rfl | ⟨s, s', rfl, rfl⟩
  · left
    cases x <;> cases y <;> simp only [mul, UnpackedFloat.neg, sign_neg_mul]
    exact roundWithAccuracy_neg _ _ _ _ _
  · cases y <;> simp only [mul]
    case infinity => exact Or.inl rfl
    case notANumber => exact Or.inl rfl
    all_goals exact Or.inr ⟨_, _, rfl, rfl⟩

theorem unpack_packComponents_neg (spec : Format) (s : Sign) (e : BitVec spec.exponentBits)
    (m : BitVec spec.mantissaBitsWithoutImplicit) :
    unpack spec (packComponents spec (-s) e m) = (unpack spec (packComponents spec s e m)).neg := by
  have hsign : ∀ s : Sign, Sign.ofBitVec (unpackSign (packComponents spec s e m)) = s := by
    intro s
    have : unpackSign (packComponents spec s e m) = s.toBitVec := by
      unfold unpackSign packComponents
      ext i hi
      obtain rfl : i = 0 := by omega
      simp [BitVec.getElem_append, BitVec.getLsbD_append]
    rw [this]; cases s <;> rfl
  unfold unpack
  simp only [hsign, unpackMantissa_packComponents, unpackExponent_packComponents]
  split_ifs <;> rfl

/-- Packing and unpacking `-u` gives the negation of what packing and unpacking `u` gives. -/
theorem unpack_pack_neg (spec : Format) (u : UnpackedFloat) :
    unpack spec (pack spec u.neg) = (unpack spec (pack spec u)).neg := by
  cases u with
  | notANumber => simp [UnpackedFloat.neg]
  | infinity s => exact unpack_packComponents_neg _ _ _ _
  | zero s => exact unpack_packComponents_neg _ _ _ _
  | finite s m e hm =>
    simp only [UnpackedFloat.neg, pack]
    split_ifs <;> exact unpack_packComponents_neg _ _ _ _

theorem negUpToZero_pack (spec : Format) {u v : UnpackedFloat} (h : NegUpToZero u v) :
    NegUpToZero (unpack spec (pack spec u)) (unpack spec (pack spec v)) := by
  rcases h with rfl | ⟨s, t, rfl, rfl⟩
  · exact Or.inl (unpack_pack_neg _ _)
  · exact Or.inr ⟨s, t, by simp, by simp⟩

end conjure_dsp_lib.fft_real

end
