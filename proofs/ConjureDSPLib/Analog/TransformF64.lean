module

public import ConjureDSPLib.Code.Funs
public import ConjureDSPLib.Complex.RootsF64
public import ConjureDSPLib.Noise.Basic
public import ConjureDSPLib.Delay.Basic

/-!
# Frequency transformations in f64: what the translated Rust does

About `lp_to_lp_f64`, `lp_to_hp_f64`, `bp_sections_needed_f64`, `lp_to_bp_f64` and
`sections_from_poles_f64` from `src/analog/transform.rs`, as Aeneas translated them, each operation
in Lean's `Float` (IEEE binary64). A section is first-order when `n2 == 0` and `d2 == 0` (IEEE
comparisons; `isFirst_f64`). This file proves:

1. `lp_to_lp_f64_spec`, `lp_to_hp_f64_spec`: never fail, for any arguments; return
   `proto.len()`; when `out` is shorter, `out` is unchanged; otherwise the first sections of `out`
   become `lpSection_f64` (or `hpSection_f64`) of each prototype section, in order, and the rest
   are unchanged.
2. `bp_sections_needed_f64_spec`: never fails and returns `bpNeeded_f64`: `usize::MAX` when
   `proto.len() > usize::MAX / 2`, else `bpCount_f64`, 1 per first-order section and 2 per other.
3. `lp_to_bp_f64_spec`: never fails, for any arguments (libm's `sqrt`, `hypot`, `ilogb` and
   `scalbn` modelled as unknown functions, through `complex.quad_roots_f64_eq`); returns
   `bpNeeded_f64`; when `out` is shorter or `proto.len() > usize::MAX / 2`, `out` is unchanged;
   otherwise the first sections of `out` become `lpToBp_f64`, `bpFirst_f64` of a first-order
   section and the two sections `bpSecond_f64` of any other, in order, and the rest are unchanged.
4. `sections_from_poles_f64_spec`: never fails; returns `poles.len()`; when `out` is shorter, `out`
   is unchanged; otherwise the first sections of `out` become `polesSections_f64` and the rest are
   unchanged.
5. On the way: `lp_section_f64_eq`, `hp_section_f64_eq`, `bp_first_f64_eq`, `bp_factors_f64_eq`,
   `bp_second_f64_eq`, `pole_section_f64_eq` (each helper computes exactly its formula and cannot
   fail), the loop specs `lp_to_lp_f64_loop_spec`, `lp_to_hp_f64_loop_spec`,
   `bp_sections_needed_f64_loop_spec`, `lp_to_bp_f64_loop_spec`,
   `sections_from_poles_f64_loop_spec`,
   and the counting facts `length_bpSection_f64`, `bpLen_f64_le`, `bpCount_f64_le`,
   `bpCount_f64_take_succ`, `bpCount_f64_take_le`, `length_flatMap_bpSection_f64`, and
   `set2_append_drop` (writing two values after a list of length `j`).
-/

@[expose] public section

open Aeneas Aeneas.Std Result
open conjure_dsp_lib.complex

namespace conjure_dsp_lib.analog

/-- The binary64 number `-2` (bits `0xC000000000000000`). -/
def negTwo_f64 : Float := Float.ofBits 0xC000000000000000

/-- A section is first-order when `n2 == 0` and `d2 == 0` (IEEE comparisons, so `-0` counts). -/
def isFirst_f64 (s : SectionF64) : Bool := s.n2 == zero_f64 && s.d2 == zero_f64

/-! ## One section -/

/-- The low-pass section at `w0` in binary64:
`(n2, n1 * w0, n0 * w0 * w0) / (d2, d1 * w0, d0 * w0 * w0)`. -/
def lpSection_f64 (s : SectionF64) (w0 : Float) : SectionF64 :=
  { n2 := s.n2, n1 := s.n1 * w0, n0 := s.n0 * w0 * w0,
    d2 := s.d2, d1 := s.d1 * w0, d0 := s.d0 * w0 * w0 }

/-- The high-pass section at `w0` in binary64: `(0, n0, n1 * w0) / (0, d0, d1 * w0)` for a
first-order section, else `(n0, n1 * w0, n2 * w0 * w0) / (d0, d1 * w0, d2 * w0 * w0)`. -/
def hpSection_f64 (s : SectionF64) (w0 : Float) : SectionF64 :=
  if s.n2 == zero_f64 then
    if s.d2 == zero_f64 then
      { n2 := zero_f64, n1 := s.n0, n0 := s.n1 * w0, d2 := zero_f64, d1 := s.d0, d0 := s.d1 * w0 }
    else
      { n2 := s.n0, n1 := s.n1 * w0, n0 := s.n2 * w0 * w0,
        d2 := s.d0, d1 := s.d1 * w0, d0 := s.d2 * w0 * w0 }
  else
    { n2 := s.n0, n1 := s.n1 * w0, n0 := s.n2 * w0 * w0,
      d2 := s.d0, d1 := s.d1 * w0, d0 := s.d2 * w0 * w0 }

/-- The band-pass section of a first-order section in binary64:
`(n1, n0 * b, n1 * w0 * w0) / (d1, d0 * b, d1 * w0 * w0)`. -/
def bpFirst_f64 (s : SectionF64) (w0 b : Float) : SectionF64 :=
  { n2 := s.n1, n1 := s.n0 * b, n0 := s.n1 * w0 * w0,
    d2 := s.d1, d1 := s.d0 * b, d0 := s.d1 * w0 * w0 }

/-- The split of `c2·x² + c1·x + c0` in binary64: with `r = cquadRoots_f64 (c2, 0) (c1, 0) (c0, 0)`,
when `r.x1.im == 0`, `e1 = -(r.x1.re * b)`, `e0 = w2`, `f1 = -(r.x2.re * b)`, `f0 = w2`; otherwise,
with `ρ = cquadRoots_f64 (1, 0) (cneg_f64 (cscale_f64 r.x1 b)) (w2, 0)`,
`e1 = -2 * ρ.x1.re`, `e0 = cnormSqr_f64 ρ.x1`, `f1 = -2 * ρ.x2.re`, `f0 = cnormSqr_f64 ρ.x2`. -/
def bpFactors_f64 (c2 c1 c0 b w2 : Float) : transform.FactorsF64 :=
  let r := cquadRoots_f64 { re := c2, im := zero_f64 } { re := c1, im := zero_f64 }
    { re := c0, im := zero_f64 }
  if r.x1.im == zero_f64 then
    { e1 := -(r.x1.re * b), e0 := w2, f1 := -(r.x2.re * b), f0 := w2 }
  else
    let ρ := cquadRoots_f64 { re := one_f64, im := zero_f64 } (cneg_f64 (cscale_f64 r.x1 b))
      { re := w2, im := zero_f64 }
    { e1 := negTwo_f64 * ρ.x1.re, e0 := cnormSqr_f64 ρ.x1,
      f1 := negTwo_f64 * ρ.x2.re, f0 := cnormSqr_f64 ρ.x2 }

/-- The two band-pass sections of a second-order section in binary64, with
`F = bpFactors_f64 d2 d1 d0 b w2`: the first has the denominator `(d2, d2 * F.e1, d2 * F.e0)` and
the second `(1, F.f1, F.f0)`; the numerators are, when `n2 != 0`, with
`G = bpFactors_f64 n2 n1 n0 b w2`, `(n2, n2 * G.e1, n2 * G.e0)` and `(1, G.f1, G.f0)`; when
`n2 == 0` and `n1 != 0`, `(n1, n0 * b, n1 * w2)` and `(0, b, 0)`; otherwise `(0, n0 * b, 0)` and
`(0, b, 0)`. -/
def bpSecond_f64 (s : SectionF64) (b w2 : Float) : SectionF64 × SectionF64 :=
  let F := bpFactors_f64 s.d2 s.d1 s.d0 b w2
  if s.n2 != zero_f64 then
    let G := bpFactors_f64 s.n2 s.n1 s.n0 b w2
    ({ n2 := s.n2, n1 := s.n2 * G.e1, n0 := s.n2 * G.e0,
       d2 := s.d2, d1 := s.d2 * F.e1, d0 := s.d2 * F.e0 },
     { n2 := one_f64, n1 := G.f1, n0 := G.f0, d2 := one_f64, d1 := F.f1, d0 := F.f0 })
  else if s.n1 != zero_f64 then
    ({ n2 := s.n1, n1 := s.n0 * b, n0 := s.n1 * w2,
       d2 := s.d2, d1 := s.d2 * F.e1, d0 := s.d2 * F.e0 },
     { n2 := zero_f64, n1 := b, n0 := zero_f64, d2 := one_f64, d1 := F.f1, d0 := F.f0 })
  else
    ({ n2 := zero_f64, n1 := s.n0 * b, n0 := zero_f64,
       d2 := s.d2, d1 := s.d2 * F.e1, d0 := s.d2 * F.e0 },
     { n2 := zero_f64, n1 := b, n0 := zero_f64, d2 := one_f64, d1 := F.f1, d0 := F.f0 })

theorem lp_section_f64_eq (s : SectionF64) (w0 : Float) :
    transform.lp_section_f64 s w0 = ok (lpSection_f64 s w0) := rfl

theorem hp_section_f64_eq (s : SectionF64) (w0 : Float) :
    transform.hp_section_f64 s w0 = ok (hpSection_f64 s w0) := by
  unfold transform.hp_section_f64 hpSection_f64
  simp only [zero_f64]
  split_ifs <;> simp only [*, ↓reduceIte, Bool.false_eq_true] <;> rfl

theorem bp_first_f64_eq (s : SectionF64) (w0 b : Float) :
    transform.bp_first_f64 s w0 b = ok (bpFirst_f64 s w0 b) := rfl

theorem bp_factors_f64_eq (c2 c1 c0 b w2 : Float) :
    transform.bp_factors_f64 c2 c1 c0 b w2 = ok (bpFactors_f64 c2 c1 c0 b w2) := by
  unfold transform.bp_factors_f64 bpFactors_f64
  simp only [quad_roots_f64_eq, scale_f64_eq, neg_f64_eq, norm_sqr_f64_eq, bind_ok, zero_f64]
  split_ifs <;> simp only [*, ↓reduceIte, Bool.false_eq_true] <;> rfl

theorem bp_second_f64_eq (s : SectionF64) (b w2 : Float) :
    transform.bp_second_f64 s b w2 = ok (bpSecond_f64 s b w2) := by
  unfold transform.bp_second_f64 bpSecond_f64
  simp only [bp_factors_f64_eq, bind_ok, zero_f64]
  split_ifs <;> simp only [*, ↓reduceIte, Bool.false_eq_true] <;> rfl

/-! ## Counting band-pass sections -/

/-- The band-pass sections of one prototype section, with `b = w0 / q` and `w2 = w0 * w0` in the
code: `[bpFirst_f64 s w0 b]` for a first-order section, else the two of `bpSecond_f64 s b w2`. -/
def bpSection_f64 (w0 b w2 : Float) (s : SectionF64) : List SectionF64 :=
  if isFirst_f64 s then [bpFirst_f64 s w0 b] else [(bpSecond_f64 s b w2).1, (bpSecond_f64 s b w2).2]

/-- The band-pass sections of a prototype in binary64: `bpSection_f64` of each section, in order,
with `b = w0 / q` and `w2 = w0 * w0`. -/
def lpToBp_f64 (l : List SectionF64) (w0 q : Float) : List SectionF64 :=
  l.flatMap (bpSection_f64 w0 (w0 / q) (w0 * w0))

/-- The number of band-pass sections of one prototype section: 1 or 2. -/
def bpLen_f64 (s : SectionF64) : ℕ := if isFirst_f64 s then 1 else 2

/-- The number of band-pass sections of a prototype. -/
def bpCount_f64 (l : List SectionF64) : ℕ := (l.map bpLen_f64).sum

/-- What `bp_sections_needed_f64` returns: `usize::MAX` when the prototype has more than
`usize::MAX / 2` sections, else `bpCount_f64`. -/
def bpNeeded_f64 (l : List SectionF64) : ℕ :=
  if Usize.max / 2 < l.length then Usize.max else bpCount_f64 l

theorem length_bpSection_f64 (w0 b w2 : Float) (s : SectionF64) :
    (bpSection_f64 w0 b w2 s).length = bpLen_f64 s := by
  unfold bpSection_f64 bpLen_f64
  split <;> rfl

theorem bpLen_f64_le (s : SectionF64) : bpLen_f64 s ≤ 2 := by
  unfold bpLen_f64
  split <;> omega

theorem bpCount_f64_le (l : List SectionF64) : bpCount_f64 l ≤ 2 * l.length := by
  induction l with
  | nil => simp [bpCount_f64]
  | cons s l ih =>
    simp only [bpCount_f64, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have := bpLen_f64_le s
    omega

theorem bpCount_f64_take_succ (l : List SectionF64) (i : ℕ) (h : i < l.length) :
    bpCount_f64 (l.take (i + 1)) = bpCount_f64 (l.take i) + bpLen_f64 l[i] := by
  unfold bpCount_f64
  rw [← List.take_concat_get h, List.concat_eq_append, List.map_append, List.sum_append]
  simp

theorem bpCount_f64_take_le (l : List SectionF64) (i : ℕ) :
    bpCount_f64 (l.take i) ≤ bpCount_f64 l := by
  unfold bpCount_f64
  conv_rhs => rw [← List.take_append_drop i l]
  rw [List.map_append, List.sum_append]
  omega

theorem length_flatMap_bpSection_f64 (w0 b w2 : Float) (l : List SectionF64) :
    (l.flatMap (bpSection_f64 w0 b w2)).length = bpCount_f64 l := by
  induction l with
  | nil => simp [bpCount_f64]
  | cons s l ih =>
    simp only [List.flatMap_cons, List.length_append, ih, length_bpSection_f64, bpCount_f64,
      List.map_cons, List.sum_cons]

theorem set2_append_drop {α : Type} (A b : List α) (j : ℕ) (hA : A.length = j)
    (hj : j + 1 < b.length) (x y : α) :
    ((A ++ b.drop j).set j x).set (j + 1) y = A ++ x :: y :: b.drop (j + 2) := by
  rw [noise.set_append_drop A b j hA (by omega)]
  rw [show A ++ x :: b.drop (j + 1) = (A ++ [x]) ++ b.drop (j + 1) by simp]
  rw [noise.set_append_drop (A ++ [x]) b (j + 1) (by simp [hA]) hj]
  simp

/-! ## Low-pass and high-pass -/

/-- The low-pass loop, from `0`: never fails; the first `proto.len()` sections become the
low-pass sections and the rest are unchanged. -/
theorem lp_to_lp_f64_loop_spec (proto out : Slice SectionF64) (w0 : Float) (n : Std.Usize)
    (hn : n.val = proto.length) (hlen : proto.length ≤ out.length) :
    transform.lp_to_lp_f64_loop proto w0 out n 0#usize ⦃ fun o =>
      o.val = proto.val.map (fun s => lpSection_f64 s w0) ++ out.val.drop proto.length ⦄ := by
  unfold transform.lp_to_lp_f64_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.1.length = out.length ∧ x.2.val ≤ n.val ∧
      x.1.val = (proto.val.take x.2.val).map (fun s => lpSection_f64 s w0) ++
        out.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [transform.lp_to_lp_f64_loop.body, lp_section_f64_eq]
    step*
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [s_post, Slice.set_length]; exact hl
      · scalar_tac
      · have hjl : j.val < out.val.length := by scalar_tac
        have hjp : j.val < proto.val.length := by scalar_tac
        rw [s_post, Slice.set_val_eq, ho, i1_post,
          noise.set_append_drop _ _ _ (by simp; omega) hjl, ← List.take_concat_get hjp,
          List.concat_eq_append, List.map_append, List.append_assoc]
        simp only [List.map_cons, List.map_nil, List.singleton_append]
        subst sf_post
        rfl
      · scalar_tac
    · have hjn : j.val = proto.length := by scalar_tac
      rw [ho, hjn]
      simp
  · exact ⟨rfl, by simp, by simp⟩

/-- **`lp_to_lp_f64` never fails**, for any arguments: it returns `proto.len()`; when `out` is
shorter than that, `out` comes back unchanged; otherwise the first sections of `out` become
`lpSection_f64` of each prototype section, in order, and the rest are unchanged. -/
theorem lp_to_lp_f64_spec (proto : Slice SectionF64) (w0 : Float) (out : Slice SectionF64) :
    transform.lp_to_lp_f64 proto w0 out ⦃ fun res =>
      res.1.val = proto.length ∧ (out.length < proto.length → res.2 = out) ∧
      (proto.length ≤ out.length →
        res.2.val = proto.val.map (fun s => lpSection_f64 s w0) ++
          out.val.drop proto.length) ⦄ := by
  unfold transform.lp_to_lp_f64
  dsimp only
  split
  · simp only [WP.spec_ok]
    refine ⟨by simp, fun _ => by simp, fun h => by scalar_tac⟩
  · rename_i hge
    have h := lp_to_lp_f64_loop_spec proto out w0 (Slice.len proto) (by simp) (by scalar_tac)
    obtain ⟨o, ho, hv⟩ := delay.exists_ok_of_spec h
    rw [ho, bind_ok, WP.spec_ok]
    exact ⟨by simp, fun h => by scalar_tac, fun _ => hv⟩

/-- The high-pass loop, from `0`: never fails; the first `proto.len()` sections become the
high-pass sections and the rest are unchanged. -/
theorem lp_to_hp_f64_loop_spec (proto out : Slice SectionF64) (w0 : Float) (n : Std.Usize)
    (hn : n.val = proto.length) (hlen : proto.length ≤ out.length) :
    transform.lp_to_hp_f64_loop proto w0 out n 0#usize ⦃ fun o =>
      o.val = proto.val.map (fun s => hpSection_f64 s w0) ++ out.val.drop proto.length ⦄ := by
  unfold transform.lp_to_hp_f64_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.1.length = out.length ∧ x.2.val ≤ n.val ∧
      x.1.val = (proto.val.take x.2.val).map (fun s => hpSection_f64 s w0) ++
        out.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [transform.lp_to_hp_f64_loop.body, hp_section_f64_eq]
    step*
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [s_post, Slice.set_length]; exact hl
      · scalar_tac
      · have hjl : j.val < out.val.length := by scalar_tac
        have hjp : j.val < proto.val.length := by scalar_tac
        rw [s_post, Slice.set_val_eq, ho, i1_post,
          noise.set_append_drop _ _ _ (by simp; omega) hjl, ← List.take_concat_get hjp,
          List.concat_eq_append, List.map_append, List.append_assoc]
        simp only [List.map_cons, List.map_nil, List.singleton_append]
        subst sf_post
        rfl
      · scalar_tac
    · have hjn : j.val = proto.length := by scalar_tac
      rw [ho, hjn]
      simp
  · exact ⟨rfl, by simp, by simp⟩

/-- **`lp_to_hp_f64` never fails**, for any arguments: it returns `proto.len()`; when `out` is
shorter than that, `out` comes back unchanged; otherwise the first sections of `out` become
`hpSection_f64` of each prototype section, in order, and the rest are unchanged. -/
theorem lp_to_hp_f64_spec (proto : Slice SectionF64) (w0 : Float) (out : Slice SectionF64) :
    transform.lp_to_hp_f64 proto w0 out ⦃ fun res =>
      res.1.val = proto.length ∧ (out.length < proto.length → res.2 = out) ∧
      (proto.length ≤ out.length →
        res.2.val = proto.val.map (fun s => hpSection_f64 s w0) ++
          out.val.drop proto.length) ⦄ := by
  unfold transform.lp_to_hp_f64
  dsimp only
  split
  · simp only [WP.spec_ok]
    refine ⟨by simp, fun _ => by simp, fun h => by scalar_tac⟩
  · rename_i hge
    have h := lp_to_hp_f64_loop_spec proto out w0 (Slice.len proto) (by simp) (by scalar_tac)
    obtain ⟨o, ho, hv⟩ := delay.exists_ok_of_spec h
    rw [ho, bind_ok, WP.spec_ok]
    exact ⟨by simp, fun h => by scalar_tac, fun _ => hv⟩

/-! ## Band-pass -/

/-- The counting loop, from `0` and `0`: never fails and returns `bpCount_f64` of the prototype,
when it has at most `usize::MAX / 2` sections. -/
theorem bp_sections_needed_f64_loop_spec (proto : Slice SectionF64) (n : Std.Usize)
    (hn : n.val = proto.length) (hmax : proto.length ≤ Usize.max / 2) :
    transform.bp_sections_needed_f64_loop proto n 0#usize 0#usize ⦃ fun c =>
      c.val = bpCount_f64 proto.val ⦄ := by
  unfold transform.bp_sections_needed_f64_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.2.val ≤ n.val ∧ x.1.val = bpCount_f64 (proto.val.take x.2.val))
  · rintro ⟨c, j⟩ ⟨hj, hc⟩
    simp only at hj hc
    simp only [transform.bp_sections_needed_f64_loop.body]
    split
    · rename_i hlt
      have hjp : j.val < proto.val.length := by scalar_tac
      have hle := bpCount_f64_le (proto.val.take j.val)
      have hcs := bpCount_f64_take_succ proto.val j.val hjp
      simp only [List.length_take] at hle
      step
      have hsf : sf = proto.val[j.val] := by simp_all
      cases h1 : (sf.n2 == Float.ofBits 0) <;> cases h2 : (sf.d2 == Float.ofBits 0) <;>
        (try simp only [↓reduceIte, Bool.false_eq_true]) <;>
        have hl : bpLen_f64 proto.val[j.val] = (if (sf.n2 == Float.ofBits 0) = true ∧
          (sf.d2 == Float.ofBits 0) = true then 1 else 2) := by
            simp [bpLen_f64, isFirst_f64, zero_f64, hsf]
      all_goals
        simp only [h1, h2, and_self, and_true, and_false, ↓reduceIte, Bool.false_eq_true] at hl
        step*
    · simp only [WP.spec_ok]
      have hjn : j.val = proto.length := by scalar_tac
      rw [hc, hjn]
      simp
  · exact ⟨by simp, by simp [bpCount_f64]⟩

/-- **`bp_sections_needed_f64` never fails** and returns `bpNeeded_f64`: `usize::MAX` when the
prototype has more than `usize::MAX / 2` sections, else 1 per first-order section and 2 per
other section. -/
theorem bp_sections_needed_f64_spec (proto : Slice SectionF64) :
    transform.bp_sections_needed_f64 proto ⦃ fun c => c.val = bpNeeded_f64 proto.val ⦄ := by
  unfold transform.bp_sections_needed_f64 bpNeeded_f64
  step*
  split
  · exfalso
    scalar_tac
  · exact bp_sections_needed_f64_loop_spec proto _ (by simp) (by scalar_tac)

/-- The band-pass loop, from `0` and `0`: never fails; with `bpCount_f64` of the prototype at most
the length of `out`, the first sections of `out` become the band-pass sections and the rest are
unchanged. -/
theorem lp_to_bp_f64_loop_spec (proto out : Slice SectionF64) (w0 b w2 : Float) (n : Std.Usize)
    (hn : n.val = proto.length) (hlen : bpCount_f64 proto.val ≤ out.length) :
    transform.lp_to_bp_f64_loop proto w0 out n b w2 0#usize 0#usize ⦃ fun o =>
      o.val = proto.val.flatMap (bpSection_f64 w0 b w2) ++
        out.val.drop (bpCount_f64 proto.val) ⦄ := by
  unfold transform.lp_to_bp_f64_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.1.val)
    (fun x => x.1.length = out.length ∧ x.2.1.val ≤ n.val ∧
      x.2.2.val = bpCount_f64 (proto.val.take x.2.1.val) ∧
      x.1.val = (proto.val.take x.2.1.val).flatMap (bpSection_f64 w0 b w2) ++
        out.val.drop x.2.2.val)
  · rintro ⟨o, i, j⟩ ⟨hl, hi, hj, ho⟩
    simp only at hl hi hj ho
    simp only [transform.lp_to_bp_f64_loop.body, bp_first_f64_eq, bp_second_f64_eq]
    split
    · rename_i hlt
      have hip : i.val < proto.val.length := by scalar_tac
      have hcs := bpCount_f64_take_succ proto.val i.val hip
      have hcle := bpCount_f64_take_le proto.val (i.val + 1)
      have hA : ((proto.val.take i.val).flatMap (bpSection_f64 w0 b w2)).length = j.val := by
        rw [length_flatMap_bpSection_f64, hj]
      have htake : proto.val.take (i.val + 1) = proto.val.take i.val ++ [proto.val[i.val]] := by
        rw [← List.take_concat_get hip, List.concat_eq_append]
      have hjo : j.val ≤ out.val.length := by
        have := bpCount_f64_take_le proto.val i.val; simp only [Slice.length] at hlen; omega
      step
      have hfl : (proto.val.take (i.val + 1)).flatMap (bpSection_f64 w0 b w2) =
          (proto.val.take i.val).flatMap (bpSection_f64 w0 b w2) ++ bpSection_f64 w0 b w2 s := by
        rw [htake, List.flatMap_append, s_post]; simp
      by_cases hf : isFirst_f64 s = true
      · have h1 : (s.n2 == Float.ofBits 0) = true := by
          simp only [isFirst_f64, zero_f64, Bool.and_eq_true] at hf; exact hf.1
        have h2 : (s.d2 == Float.ofBits 0) = true := by
          simp only [isFirst_f64, zero_f64, Bool.and_eq_true] at hf; exact hf.2
        have hb1 : bpLen_f64 proto.val[i.val] = 1 := by
          rw [← s_post]; simp [bpLen_f64, hf]
        have hjl : j.val < out.val.length := by
          simp only [Slice.length] at hcle hlen; omega
        simp only [h1, h2, ↓reduceIte]
        step as ⟨o1, ho1⟩
        step as ⟨j1, hj1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by simp [ho1, hl], by scalar_tac, by rw [hj1, hi1, hcs, hb1, hj], ?_,
          by scalar_tac⟩
        rw [ho1, Slice.set_val_eq, ho, hi1, hj1, hfl, noise.set_append_drop _ _ _ hA hjl]
        simp [bpSection_f64, hf]
      · have hb2 : bpLen_f64 proto.val[i.val] = 2 := by
          rw [← s_post]; simp [bpLen_f64, hf]
        have hjl : j.val + 1 < out.val.length := by
          simp only [Slice.length] at hcle hlen; omega
        have hif : ∀ {α : Type} (X Y : α), (if (s.n2 == Float.ofBits 0) = true then
            (if (s.d2 == Float.ofBits 0) = true then X else Y) else Y) = Y := by
          intro α X Y
          split_ifs with h1 h2
          · exact absurd (by simp [isFirst_f64, zero_f64, h1, h2]) hf
          · rfl
          · rfl
        rw [hif]
        rcases hxy : bpSecond_f64 s b w2 with ⟨x, y⟩
        step as ⟨o1, ho1⟩
        step as ⟨k, hk⟩
        step as ⟨o2, ho2⟩
        step as ⟨j1, hj1⟩
        step as ⟨i1, hi1⟩
        refine ⟨by simp [ho2, ho1, hl], by scalar_tac, by rw [hj1, hi1, hcs, hb2, hj], ?_,
          by scalar_tac⟩
        rw [ho2, Slice.set_val_eq, ho1, Slice.set_val_eq, ho, hi1, hj1, hk, hfl,
          set2_append_drop _ _ _ hA hjl]
        simp [bpSection_f64, hf, hxy]
    · simp only [WP.spec_ok]
      have hin : i.val = proto.length := by scalar_tac
      rw [ho, hj, hin]
      simp
  · exact ⟨rfl, by simp, by simp [bpCount_f64], by simp⟩

/-- **`lp_to_bp_f64` never fails**, for any arguments: it returns `bpNeeded_f64`; when `out` is
shorter than that, or the prototype has more than `usize::MAX / 2` sections, `out` comes back
unchanged; otherwise the first sections of `out` become `lpToBp_f64` of the prototype and the
rest are unchanged. -/
theorem lp_to_bp_f64_spec (proto : Slice SectionF64) (w0 q : Float) (out : Slice SectionF64) :
    transform.lp_to_bp_f64 proto w0 q out ⦃ fun res =>
      res.1.val = bpNeeded_f64 proto.val ∧
      ((out.length < res.1.val ∨ Usize.max / 2 < proto.length) → res.2 = out) ∧
      (res.1.val ≤ out.length → proto.length ≤ Usize.max / 2 →
        res.2.val = lpToBp_f64 proto.val w0 q ++ out.val.drop res.1.val) ⦄ := by
  unfold transform.lp_to_bp_f64
  obtain ⟨c, hc, hcv⟩ := delay.exists_ok_of_spec (bp_sections_needed_f64_spec proto)
  rw [hc, bind_ok]
  dsimp only
  split
  · simp only [WP.spec_ok]
    refine ⟨hcv, fun _ => by simp, fun h _ => by scalar_tac⟩
  · rename_i hge
    step
    split
    · simp only [WP.spec_ok]
      refine ⟨hcv, fun _ => by simp, fun _ h => by scalar_tac⟩
    · rename_i hle
      have hcount : c.val = bpCount_f64 proto.val := by
        rw [hcv, bpNeeded_f64]
        split_ifs
        · exfalso; scalar_tac
        · rfl
      obtain ⟨o, ho, hv⟩ := delay.exists_ok_of_spec (lp_to_bp_f64_loop_spec proto out w0 (w0 / q)
        (w0 * w0) (Slice.len proto) (by simp) (by scalar_tac))
      have ho' : transform.lp_to_bp_f64_loop proto w0 out proto.len (w0.div q) (w0.mul w0)
          0#usize 0#usize = ok o := ho
      rw [ho', bind_ok, WP.spec_ok]
      refine ⟨hcv, fun h => by rcases h with h | h <;> scalar_tac, fun _ _ => ?_⟩
      rw [hv, hcount]
      rfl

/-! ## From poles to sections -/

/-- The section of one pole in binary64, before the gain: for a pair (`isPair`), the numerator
`(1, 0, z * z)` with a zero (`hasZero`) or `(0, 0, 1)` without, over
`(1, -2 * p.re, p.re * p.re + p.im * p.im)`; for the real pole, `(0, 0, 1) / (0, 1, -p.re)`. -/
def poleSection_f64 (p : ComplexF64) (isPair hasZero : Bool) (z : Float) : SectionF64 :=
  if isPair then
    if hasZero then
      { n2 := one_f64, n1 := zero_f64, n0 := z * z,
        d2 := one_f64, d1 := negTwo_f64 * p.re, d0 := p.re * p.re + p.im * p.im }
    else
      { n2 := zero_f64, n1 := zero_f64, n0 := one_f64,
        d2 := one_f64, d1 := negTwo_f64 * p.re, d0 := p.re * p.re + p.im * p.im }
  else
    { n2 := zero_f64, n1 := zero_f64, n0 := one_f64, d2 := zero_f64, d1 := one_f64, d0 := -p.re }

theorem pole_section_f64_eq (p : ComplexF64) (isPair hasZero : Bool) (z : Float) :
    transform.pole_section_f64 p isPair hasZero z = ok (poleSection_f64 p isPair hasZero z) := by
  unfold transform.pole_section_f64 poleSection_f64
  split_ifs <;> rfl

/-- The section with its numerator multiplied by `g` in binary64: `(n2 * g, n1 * g, n0 * g)`. -/
def gainNum_f64 (s : SectionF64) (g : Float) : SectionF64 :=
  { s with n2 := s.n2 * g, n1 := s.n1 * g, n0 := s.n0 * g }

/-- The number of pairs among `n` poles: `n - 1` when `real_pole_last` and `n > 0`, else `n`. -/
def polePairs (realPoleLast : Bool) (n : ℕ) : ℕ :=
  if realPoleLast = true ∧ 0 < n then n - 1 else n

/-- Section `i`, of pole `p`, in binary64: `poleSection_f64` with `isPair = (i < pairs)`,
`hasZero = (i < zeros.len())` and `z = zeros[i]` (`0` when there is none), its numerator then
multiplied by `gain` when `i = 0`. -/
def poleOut_f64 (zeros : List Float) (gain : Float) (pairs i : ℕ) (p : ComplexF64) :
    SectionF64 :=
  let s := poleSection_f64 p (decide (i < pairs)) (decide (i < zeros.length))
    (zeros.getD i zero_f64)
  if i = 0 then gainNum_f64 s gain else s

/-- The sections from poles in binary64: `poleOut_f64` of each pole, with its index. -/
def polesSections_f64 (poles : List ComplexF64) (zeros : List Float) (gain : Float)
    (realPoleLast : Bool) : List SectionF64 :=
  poles.mapIdx (poleOut_f64 zeros gain (polePairs realPoleLast poles.length))

/-- The poles loop, from `0`: never fails; the first `poles.len()` sections become
`poleOut_f64` of each pole and the rest are unchanged. -/
theorem sections_from_poles_f64_loop_spec (poles : Slice ComplexF64) (zeros : Slice Float)
    (gain : Float) (out : Slice SectionF64) (n pairs : Std.Usize) (hn : n.val = poles.length)
    (hlen : poles.length ≤ out.length) :
    transform.sections_from_poles_f64_loop poles zeros gain out n pairs 0#usize ⦃ fun o =>
      o.val = poles.val.mapIdx (poleOut_f64 zeros.val gain pairs.val) ++
        out.val.drop poles.length ⦄ := by
  unfold transform.sections_from_poles_f64_loop
  apply loop.spec_decr_nat (fun x => n.val - x.2.val)
    (fun x => x.1.length = out.length ∧ x.2.val ≤ n.val ∧
      x.1.val = (poles.val.take x.2.val).mapIdx (poleOut_f64 zeros.val gain pairs.val) ++
        out.val.drop x.2.val)
  · rintro ⟨o, j⟩ ⟨hl, hj, ho⟩
    simp only at hl hj ho
    simp only [transform.sections_from_poles_f64_loop.body]
    split
    · rename_i hlt
      have hjl : j.val < out.val.length := by scalar_tac
      have hjp : j.val < poles.val.length := by scalar_tac
      have htake : poles.val.take (j.val + 1) = poles.val.take j.val ++ [poles.val[j.val]] := by
        rw [← List.take_concat_get hjp, List.concat_eq_append]
      obtain ⟨z, hzr, hzv⟩ : ∃ z, (if j < zeros.len then zeros.index_usize j
          else ok (Float.ofBits 0)) = ok z ∧ z = zeros.val.getD j.val zero_f64 := by
        split
        · rename_i h
          obtain ⟨z, hz1, hz2⟩ :=
            delay.exists_ok_of_spec (Slice.index_usize_spec zeros j (by scalar_tac))
          refine ⟨z, hz1, ?_⟩
          rw [hz2, List.getD_eq_getElem _ _ (by scalar_tac)]
        · rename_i h
          refine ⟨_, rfl, ?_⟩
          rw [List.getD_eq_default _ _ (by scalar_tac)]
          rfl
      rw [hzr, bind_ok]
      step as ⟨p, hp⟩
      rw [pole_section_f64_eq, bind_ok]
      have hpair : decide (j < pairs) = decide (j.val < pairs.val) := by
        simp only [decide_eq_decide]; exact Iff.rfl
      have hzl : decide (j < zeros.len) = decide (j.val < zeros.val.length) := by
        simp only [decide_eq_decide]; exact Iff.rfl
      split
      all_goals
        rename_i hj0
        step as ⟨o1, ho1⟩
        step as ⟨k, hk⟩
        refine ⟨by simp [ho1, hl], by scalar_tac, ?_, by scalar_tac⟩
        rw [ho1, Slice.set_val_eq, ho, hk, noise.set_append_drop _ _ _ (by simp; omega) hjl, htake,
          List.mapIdx_append]
        have hmin : min j.val poles.val.length = j.val := by omega
        simp only [List.mapIdx_cons, List.mapIdx_nil, List.length_take, hmin, zero_add,
          List.append_assoc, List.singleton_append, List.append_cancel_left_eq, List.cons.injEq,
          and_true]
        simp only [poleOut_f64, ← hp, ← hzv, ← hpair, ← hzl]
        by_cases hv : j.val = 0
        · first | (exfalso; scalar_tac) | (simp only [hv, ↓reduceIte, gainNum_f64]; rfl)
        · first | (exfalso; scalar_tac) | simp only [hv, ↓reduceIte]
    · simp only [WP.spec_ok]
      have hjn : j.val = poles.length := by scalar_tac
      rw [ho, hjn]
      simp
  · exact ⟨rfl, by simp, by simp⟩

/-- **`sections_from_poles_f64` never fails**, for any arguments: it returns `poles.len()`; when
`out` is shorter than that, `out` comes back unchanged; otherwise the first sections of `out`
become `polesSections_f64` and the rest are unchanged. -/
theorem sections_from_poles_f64_spec (poles : Slice ComplexF64) (zeros : Slice Float)
    (gain : Float) (realPoleLast : Bool) (out : Slice SectionF64) :
    transform.sections_from_poles_f64 poles zeros gain realPoleLast out ⦃ fun res =>
      res.1.val = poles.length ∧ (out.length < poles.length → res.2 = out) ∧
      (poles.length ≤ out.length →
        res.2.val = polesSections_f64 poles.val zeros.val gain realPoleLast ++
          out.val.drop poles.length) ⦄ := by
  unfold transform.sections_from_poles_f64
  dsimp only
  split
  · simp only [WP.spec_ok]
    refine ⟨by simp, fun _ => by simp, fun h => by scalar_tac⟩
  · rename_i hge
    have hpairs : (if realPoleLast = true then
        (if poles.len > 0#usize then poles.len - 1#usize else ok poles.len) else ok poles.len) ⦃
          pr => pr.val = polePairs realPoleLast poles.length ⦄ := by
      unfold polePairs
      split_ifs <;> step*
    obtain ⟨pr, hpr, hprv⟩ := delay.exists_ok_of_spec hpairs
    rw [hpr, bind_ok]
    obtain ⟨o, ho, hv⟩ := delay.exists_ok_of_spec (sections_from_poles_f64_loop_spec poles zeros
      gain out poles.len pr (by simp) (by scalar_tac))
    rw [ho, bind_ok, WP.spec_ok]
    refine ⟨by simp, fun h => by scalar_tac, fun _ => ?_⟩
    rw [hv, polesSections_f64, ← hprv]

end conjure_dsp_lib.analog

end
