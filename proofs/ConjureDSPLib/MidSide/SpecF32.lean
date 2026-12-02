module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.MidSide.Basic

/-!
# Mid/side in f32: what the translated Rust does

About `encode_f32`, `decode_f32`, `encode_block_f32` and `decode_block_f32` from
`src/mid_side.rs`, as Aeneas translated them. This file proves:

1. `encode_f32_eq`: encoding is exactly `enc_f32`, `mid = (left + right) * 0.5` and
   `side = (left - right) * 0.5` in Lean's `Float32` (IEEE binary32), and never fails.
2. `decode_f32_eq`: decoding is exactly `dec_f32`, `left = mid + side` and `right = mid - side`,
   and never fails.
3. `encode_block_f32_spec`, `decode_block_f32_spec`: the block functions never fail, for any two
   slices, and replace the first `min(a.length, b.length)` sample pairs by `enc_f32` (or
   `dec_f32`) of them, leaving the rest of the longer slice unchanged.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.mid_side

/-- The binary32 number 0.5 (bits `0x3F000000`), the constant the translated code
multiplies by. -/
def half_f32 : Float32 := Float32.ofBits 0x3F000000

/-- Encoding in binary32: `mid = (left + right) * 0.5`, `side = (left - right) * 0.5`. -/
def enc_f32 (left right : Float32) : Float32 × Float32 :=
  ((left + right) * half_f32, (left - right) * half_f32)

/-- Decoding in binary32: `left = mid + side`, `right = mid - side`. -/
def dec_f32 (mid side : Float32) : Float32 × Float32 :=
  (mid + side, mid - side)

/-- The Rust encoding is exactly `enc_f32`, and cannot fail. -/
theorem encode_f32_eq (left right : Float32) :
    encode_f32 left right = ok (enc_f32 left right) := rfl

/-- The Rust decoding is exactly `dec_f32`, and cannot fail. -/
theorem decode_f32_eq (mid side : Float32) :
    decode_f32 mid side = ok (dec_f32 mid side) := rfl

/-- The encoding loop, started at 0 with `n = min(a.length, b.length)`, never fails and replaces
the first `n` sample pairs by their encoding.
`f ⦃ P ⦄` is Aeneas's notation for "running `f` never fails, and its result satisfies `P`". -/
theorem encode_block_f32_loop_spec (a b : Slice Float32) (n : Std.Usize)
    (hn : n.val = min a.length b.length) :
    encode_block_f32_loop a b n 0#usize ⦃ fun r =>
      r.1.val = List.zipWith (fun x y => (enc_f32 x y).1) a.val b.val ++ a.val.drop b.length ∧
      r.2.val = List.zipWith (fun x y => (enc_f32 x y).2) a.val b.val ++
        b.val.drop a.length ⦄ := by
  unfold encode_block_f32_loop
  -- Invariant on the loop state `(a', b', j)`: both slices keep their lengths, and the first `j`
  -- sample pairs are encoded, the rest untouched.
  apply loop.spec_decr_nat (fun x => n.val - x.2.2.val)
    (fun x => x.1.length = a.length ∧ x.2.1.length = b.length ∧ x.2.2.val ≤ n.val ∧
      x.1.val = List.zipWith (fun x y => (enc_f32 x y).1) (a.val.take x.2.2.val)
        (b.val.take x.2.2.val) ++ a.val.drop x.2.2.val ∧
      x.2.1.val = List.zipWith (fun x y => (enc_f32 x y).2) (a.val.take x.2.2.val)
        (b.val.take x.2.2.val) ++ b.val.drop x.2.2.val)
  · rintro ⟨a', b', j⟩ ⟨hla, hlb, hj, ha', hb'⟩
    simp only at hla hlb hj ha' hb'
    simp only [encode_block_f32_loop.body, encode_f32_eq]
    step*
    · -- Still looping: the reads see the original samples; encode them and move on.
      have hja : j.val < a.length := by
        have := min_le_left a.length b.length; scalar_tac
      have hjb : j.val < b.length := by
        have := min_le_right a.length b.length; scalar_tac
      have hla' : (a'.val).length = a.length := hla
      have hlb' : (b'.val).length = b.length := hlb
      have hra : (a'.val)[j.val]'(by omega) = a.val[j.val] :=
        (List.getElem_of_eq ha' _).trans (getElem_zipWith_take_append _ _ _ _ _ hja hjb _)
      have hrb : (b'.val)[j.val]'(by omega) = b.val[j.val] :=
        (List.getElem_of_eq hb' _).trans (getElem_zipWith_take_append _ _ _ _ _ hja hjb _)
      subst fl_post fl1_post
      rw [hra, hrb]
      generalize hT : enc_f32 a.val[j.val] b.val[j.val] = T
      obtain ⟨m, sd⟩ := T
      step*
      subst s_post s1_post
      refine ⟨by simp [hla], by simp [hlb], by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [Slice.set_val_eq, ha', i1_post]
        have h := zipWith_set_step (fun x y => (enc_f32 x y).1) a.val b.val a.val j.val hja hjb hja
        simp only [hT] at h
        exact h
      · rw [Slice.set_val_eq, hb', i1_post]
        have h := zipWith_set_step (fun x y => (enc_f32 x y).2) a.val b.val b.val j.val hja hjb hjb
        simp only [hT] at h
        exact h
    · -- Finished: `j = n = min(a.length, b.length)`.
      have hjn : j.val = min a.length b.length := by scalar_tac
      rw [hjn, zipWith_take_min, drop_min_left] at ha'
      rw [hjn, zipWith_take_min, drop_min_right] at hb'
      exact ⟨ha', hb'⟩
  · simp

/-- The Rust block encoding never fails, for any two slices, and replaces the first
`min(a.length, b.length)` sample pairs `(a[i], b[i])` by `enc_f32 a[i] b[i]`, leaving the rest of
the longer slice unchanged. -/
theorem encode_block_f32_spec (a b : Slice Float32) :
    encode_block_f32 a b ⦃ fun r =>
      r.1.val = List.zipWith (fun x y => (enc_f32 x y).1) a.val b.val ++ a.val.drop b.length ∧
      r.2.val = List.zipWith (fun x y => (enc_f32 x y).2) a.val b.val ++
        b.val.drop a.length ⦄ := by
  unfold encode_block_f32
  simp only []
  split <;> simp only [bind_ok] <;> apply encode_block_f32_loop_spec <;> scalar_tac

/-- The decoding loop, started at 0 with `n = min(a.length, b.length)`, never fails and replaces
the first `n` sample pairs by their decoding.
`f ⦃ P ⦄` is Aeneas's notation for "running `f` never fails, and its result satisfies `P`". -/
theorem decode_block_f32_loop_spec (a b : Slice Float32) (n : Std.Usize)
    (hn : n.val = min a.length b.length) :
    decode_block_f32_loop a b n 0#usize ⦃ fun r =>
      r.1.val = List.zipWith (fun x y => (dec_f32 x y).1) a.val b.val ++ a.val.drop b.length ∧
      r.2.val = List.zipWith (fun x y => (dec_f32 x y).2) a.val b.val ++
        b.val.drop a.length ⦄ := by
  unfold decode_block_f32_loop
  -- Invariant on the loop state `(a', b', j)`: both slices keep their lengths, and the first `j`
  -- sample pairs are decoded, the rest untouched.
  apply loop.spec_decr_nat (fun x => n.val - x.2.2.val)
    (fun x => x.1.length = a.length ∧ x.2.1.length = b.length ∧ x.2.2.val ≤ n.val ∧
      x.1.val = List.zipWith (fun x y => (dec_f32 x y).1) (a.val.take x.2.2.val)
        (b.val.take x.2.2.val) ++ a.val.drop x.2.2.val ∧
      x.2.1.val = List.zipWith (fun x y => (dec_f32 x y).2) (a.val.take x.2.2.val)
        (b.val.take x.2.2.val) ++ b.val.drop x.2.2.val)
  · rintro ⟨a', b', j⟩ ⟨hla, hlb, hj, ha', hb'⟩
    simp only at hla hlb hj ha' hb'
    simp only [decode_block_f32_loop.body, decode_f32_eq]
    step*
    · -- Still looping: the reads see the original samples; decode them and move on.
      have hja : j.val < a.length := by
        have := min_le_left a.length b.length; scalar_tac
      have hjb : j.val < b.length := by
        have := min_le_right a.length b.length; scalar_tac
      have hla' : (a'.val).length = a.length := hla
      have hlb' : (b'.val).length = b.length := hlb
      have hra : (a'.val)[j.val]'(by omega) = a.val[j.val] :=
        (List.getElem_of_eq ha' _).trans (getElem_zipWith_take_append _ _ _ _ _ hja hjb _)
      have hrb : (b'.val)[j.val]'(by omega) = b.val[j.val] :=
        (List.getElem_of_eq hb' _).trans (getElem_zipWith_take_append _ _ _ _ _ hja hjb _)
      subst fl_post fl1_post
      rw [hra, hrb]
      generalize hT : dec_f32 a.val[j.val] b.val[j.val] = T
      obtain ⟨m, sd⟩ := T
      step*
      subst s_post s1_post
      refine ⟨by simp [hla], by simp [hlb], by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [Slice.set_val_eq, ha', i1_post]
        have h := zipWith_set_step (fun x y => (dec_f32 x y).1) a.val b.val a.val j.val hja hjb hja
        simp only [hT] at h
        exact h
      · rw [Slice.set_val_eq, hb', i1_post]
        have h := zipWith_set_step (fun x y => (dec_f32 x y).2) a.val b.val b.val j.val hja hjb hjb
        simp only [hT] at h
        exact h
    · -- Finished: `j = n = min(a.length, b.length)`.
      have hjn : j.val = min a.length b.length := by scalar_tac
      rw [hjn, zipWith_take_min, drop_min_left] at ha'
      rw [hjn, zipWith_take_min, drop_min_right] at hb'
      exact ⟨ha', hb'⟩
  · simp

/-- The Rust block decoding never fails, for any two slices, and replaces the first
`min(a.length, b.length)` sample pairs `(a[i], b[i])` by `dec_f32 a[i] b[i]`, leaving the rest of
the longer slice unchanged. -/
theorem decode_block_f32_spec (a b : Slice Float32) :
    decode_block_f32 a b ⦃ fun r =>
      r.1.val = List.zipWith (fun x y => (dec_f32 x y).1) a.val b.val ++ a.val.drop b.length ∧
      r.2.val = List.zipWith (fun x y => (dec_f32 x y).2) a.val b.val ++
        b.val.drop a.length ⦄ := by
  unfold decode_block_f32
  simp only []
  split <;> simp only [bind_ok] <;> apply decode_block_f32_loop_spec <;> scalar_tac

end conjure_dsp_lib.mid_side

end
