module

public import ConjureDSPLib.FftReal.Neg
public import ConjureDSPLib.FftReal.SpecF64

/-!
# Negating the input of the real FFT negates its output, in f64

`forward_f64_neg`, `inverse_f64_neg`: for valid sizes, when every element of the input is negated,
every element of the output is, as Lean floats, except that a zero may have either sign. This holds
for any table and for infinite and NaN inputs too (the model has a single NaN).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open Float.Model (UnpackedFloat)

namespace conjure_dsp_lib.fft_real

/-- `x` is `+0` or `-0`. -/
def IsZero_f64 (x : Float) : Prop := ∃ s, x.toModel.unpack = .zero s

/-- `y` is `-x`, or `x` and `y` are both zeros, of any signs. -/
def IsNeg_f64 (x y : Float) : Prop := y = -x ∨ (IsZero_f64 x ∧ IsZero_f64 y)

theorem isNeg_f64_iff (x y : Float) :
    IsNeg_f64 x y ↔ NegUpToZero x.toModel.unpack y.toModel.unpack := by
  unfold IsNeg_f64 NegUpToZero IsZero_f64
  refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨?_, ?_⟩
  · rw [h, complex.unpack_neg_f64]
  · exact complex.eq_of_unpack_eq_f64 _ _ (by rw [h, complex.unpack_neg_f64])
  · rintro ⟨⟨s, hs⟩, t, ht⟩; exact ⟨s, t, hs, ht⟩
  · rintro ⟨s, t, hs, ht⟩; exact ⟨⟨s, hs⟩, t, ht⟩

/-- Binary64 addition, subtraction and multiplication by the same number preserve `IsNeg_f64`. -/
theorem preserved_isNeg_f64 : Preserved IsNeg_f64 where
  add {a a' b b'} ha hb := by
    rw [isNeg_f64_iff] at ha hb ⊢
    change NegUpToZero (Float.Model.pack (UnpackedFloat.add _ _ _)).unpack
      (Float.Model.pack (UnpackedFloat.add _ _ _)).unpack
    rw [unpack_pack_f64, unpack_pack_f64]
    exact negUpToZero_pack _ (negUpToZero_add _ ha hb)
  sub {a a' b b'} ha hb := by
    rw [isNeg_f64_iff] at ha hb ⊢
    change NegUpToZero (Float.Model.pack (UnpackedFloat.sub _ _ _)).unpack
      (Float.Model.pack (UnpackedFloat.sub _ _ _)).unpack
    rw [unpack_pack_f64, unpack_pack_f64]
    exact negUpToZero_pack _ (negUpToZero_sub _ ha hb)
  mul {a a'} c ha := by
    rw [isNeg_f64_iff] at ha ⊢
    change NegUpToZero (Float.Model.pack (UnpackedFloat.mul _ _ _)).unpack
      (Float.Model.pack (UnpackedFloat.mul _ _ _)).unpack
    rw [unpack_pack_f64, unpack_pack_f64]
    exact negUpToZero_pack _ (negUpToZero_mul _ _ ha)

theorem isNeg_vals_f64 {l l' : List Float} (h : l' = l.map (-·)) :
    ∀ k < l.length, IsNeg_f64 (vals l k) (vals l' k) := by
  intro k hk
  subst h
  rw [vals_eq _ _ hk, vals_eq _ _ (by simpa using hk), List.getElem_map]
  exact Or.inl rfl

/-- **Negating the input negates the output**, up to the signs of zeros: for sizes `forward_f64`
accepts and `x'` the negation of `x`, `forward_f64` succeeds on both with the same table, and
output `k` for `x'` is the negation of output `k` for `x`, or both are zeros. -/
theorem forward_f64_neg (x x' f f' scratch scratch' trig : Slice Float)
    (hx : x'.val = x.val.map (-·))
    (h : Valid x.length f.length scratch.length trig.length)
    (h' : Valid x.length f'.length scratch'.length trig.length) :
    ∃ y s y' s', forward_f64 x f scratch trig = ok (true, y, s) ∧
      forward_f64 x' f' scratch' trig = ok (true, y', s') ∧
      ∀ k < x.length, IsNeg_f64 (vals y.val k) (vals y'.val k) := by
  have hl : x'.length = x.length := by simpa using congrArg List.length hx
  obtain ⟨⟨bits, hb, hn⟩, hf, hs, ht⟩ := h
  obtain ⟨-, hf', hs', -⟩ := h'
  obtain ⟨⟨r, y, s⟩, e, rfl, hy, -⟩ := delay.exists_ok_of_spec
    (forward_f64_eq x f scratch trig bits hb hn hf hs ht)
  obtain ⟨⟨r', y', s'⟩, e', rfl, hy', -⟩ := delay.exists_ok_of_spec
    (forward_f64_eq x' f' scratch' trig bits hb (hl.trans hn) (hf'.trans hl.symm) (hl ▸ hs')
      (hl ▸ ht))
  refine ⟨y, s, y', s', e, e', fun k hk => ?_⟩
  simp only at hy hy'
  rw [hy, hy', hl, vals_eq _ _ (by simpa using hk), vals_eq _ _ (by simpa using hk),
    List.getElem_map, List.getElem_map, List.getElem_range]
  exact forward_rel preserved_isNeg_f64 _ _ bits
    (fun k hk => isNeg_vals_f64 hx k (show k < x.length from hn ▸ hk)) k (hn ▸ hk)

/-- The same for the inverse transform. -/
theorem inverse_f64_neg (f f' x x' scratch scratch' trig : Slice Float)
    (hf : f'.val = f.val.map (-·))
    (h : Valid f.length x.length scratch.length trig.length)
    (h' : Valid f.length x'.length scratch'.length trig.length) :
    ∃ y s y' s', inverse_f64 f x scratch trig = ok (true, y, s) ∧
      inverse_f64 f' x' scratch' trig = ok (true, y', s') ∧
      ∀ k < f.length, IsNeg_f64 (vals y.val k) (vals y'.val k) := by
  have hl : f'.length = f.length := by simpa using congrArg List.length hf
  obtain ⟨⟨bits, hb, hn⟩, hx, hs, ht⟩ := h
  obtain ⟨-, hx', hs', -⟩ := h'
  obtain ⟨⟨r, y, s⟩, e, rfl, hy, -⟩ := delay.exists_ok_of_spec
    (inverse_f64_eq f x scratch trig bits hb hn hx hs ht)
  obtain ⟨⟨r', y', s'⟩, e', rfl, hy', -⟩ := delay.exists_ok_of_spec
    (inverse_f64_eq f' x' scratch' trig bits hb (hl.trans hn) (hx'.trans hl.symm) (hl ▸ hs')
      (hl ▸ ht))
  refine ⟨y, s, y', s', e, e', fun k hk => ?_⟩
  simp only at hy hy'
  rw [hy, hy', hl, vals_eq _ _ (by simpa using hk), vals_eq _ _ (by simpa using hk),
    List.getElem_map, List.getElem_map, List.getElem_range]
  exact inverse_rel preserved_isNeg_f64 _ _ _ bits
    (fun k hk => isNeg_vals_f64 hf k (show k < f.length from hn ▸ hk)) k (hn ▸ hk)

end conjure_dsp_lib.fft_real

end
