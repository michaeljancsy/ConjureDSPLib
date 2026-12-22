module

public import ConjureDSPLib.Delay.SpecF32
public import ConjureDSPLib.Interp2.Spec

/-!
# Polyphase 2x interpolation in f32: what the translated Rust does

About `process_f32` from `src/interp2.rs`, as Aeneas translated it. Write `L` for the length of
`history`, `S = history.rotate position ++ input` for the history read oldest first, then the input,
and `n = min input.length (output.length / 2)` for the number of input samples used.

1. `process_f32_eq`: `process_f32` never fails; output sample `k < 2·n` is exactly
   `outSample_f32 h S L k`, the documented sum in the documented order; the rest of `output` is
   unchanged; and the new history read oldest first is the last `L` of the first `L + n` samples of
   `S`.
2. `process_f32_ok`: `process_f32` never fails, for any arguments.
3. `process_f32_append`: one call on each of two blocks gives the outputs, history and position of
   one call on the two joined.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

namespace conjure_dsp_lib.interp2

/-- Output sample `k` of `process_f32`, for the filter `h` and the signal `S`, `L` samples of
history and then the input: `outSample` with binary32's `*` and `+`. With `p = k mod 2` and
`m = ⌊k/2⌋`: `s = h[p] * S[L + m]`, then `s = s + h[2n + p] * S[L + m - n]` for `n = 1, 2, …` below
`min ⌈(h.length - p)/2⌉ L`; and `0` when that is 0. -/
def outSample_f32 (h S : List Float32) (L k : ℕ) : Float32 :=
  outSample 0 (· * ·) (fun t x s => s + t * x) h S L k

/-- One branch: with `position` less than the length `L` of `history`, `count ≤ L` and taps enough,
`branch_f32` never fails and returns the sum of `h[2n + parity]` times the sample `n` before the
newest, for `n < count`, in the order of `dot`. -/
theorem branch_f32_spec (h history : Slice Float32) (position parity count : Std.Usize)
    (hp : 0 < count.val → position.val < history.length) (hc : count.val ≤ history.length)
    (hh : ∀ n < count.val, 2 * n + parity.val < h.length) :
    branch_f32 h history position parity count ⦃ y =>
      y = dot (0 : Float32) (· * ·) (fun t x s => s + t * x)
        (fun n => h.val.getD (2 * n + parity.val) 0)
        (fun n => (history.val.rotate position.val).getD (history.length - 1 - n) 0)
        count.val ⦄ := by
  have hlv : history.len.val = history.length := Slice.len_val history
  have hhl : h.val.length = h.length := rfl
  have hHl : history.val.length = history.length := rfl
  unfold branch_f32
  split
  · rename_i h0
    subst h0
    simp only [WP.spec_ok]
    rfl
  rename_i h0
  have hc0 : 0 < count.val := by
    rcases Nat.eq_zero_or_pos count.val with e | e
    · exact absurd (UScalar.eq_of_val_eq (by simpa using e)) h0
    · exact e
  have hp := hp hc0
  have hL : 0 < history.length := by omega
  have hread : ∀ (n : ℕ) (r : Std.Usize), n < count.val →
      r.val = (position.val + history.len.val - (n + 1)) % history.len.val → 
      ∃ hr : r.val < history.val.length, history.val[r.val]'hr =
        (history.val.rotate position.val).getD (history.length - 1 - n) 0 := by
    intro n r hn hr
    have hrL : r.val < history.val.length := by rw [hr, hlv]; exact Nat.mod_lt _ hL
    refine ⟨hrL, ?_⟩
    rw [← hHl, getD_rotate _ _ _ _ (by omega), hHl, ← hlv, ← hr]
    simp [List.getD_eq_getElem?_getD, hrL]
  have htap : ∀ (n : ℕ) (hn : n < count.val), h.val[2 * n + parity.val]'(by
      have := hh n hn; omega) = h.val.getD (2 * n + parity.val) 0 := by
    intro n hn
    have := hh n hn
    simp [List.getD_eq_getElem?_getD, show 2 * n + parity.val < h.val.length by omega]
  simp only []
  apply WP.spec_bind (previous_spec position history.len position.val 0 (by omega) (by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]))
  intro r hr
  obtain ⟨hrL, hrv⟩ := hread 0 r hc0 hr
  have hp0 := hh 0 hc0
  apply WP.spec_bind (Slice.index_usize_spec h parity (by omega))
  intro a ha
  apply WP.spec_bind (Slice.index_usize_spec history r hrL)
  intro b hb
  unfold branch_f32_loop
  apply loop.spec_decr_nat (fun s => count.val - s.2.2.val)
    (fun s => 0 < s.2.2.val ∧ s.2.2.val ≤ count.val ∧
      s.1.val = (position.val + history.len.val - s.2.2.val) % history.len.val ∧
      s.2.1 = dot (0 : Float32) (· * ·) (fun t x s => s + t * x)
        (fun n => h.val.getD (2 * n + parity.val) 0)
        (fun n => (history.val.rotate position.val).getD (history.length - 1 - n) 0) s.2.2.val)
  · rintro ⟨r, acc, n⟩ ⟨hn0, hnc, hr, hacc⟩
    simp only at hn0 hnc hr hacc
    simp only [branch_f32_loop.body]
    split
    · rename_i hlt
      have hlt : n.val < count.val := by scalar_tac
      have hhn := hh n.val hlt
      apply WP.spec_bind (previous_spec r history.len position.val n.val (by omega) hr)
      intro r1 hr1
      obtain ⟨hrL, hrv⟩ := hread n.val r1 hlt hr1
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hi1' : i1.val = 2 * n.val + parity.val := by omega
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨n1, hn1⟩
      refine ⟨by omega, by omega, by rw [hr1, hn1], ?_, by omega⟩
      rw [hn1, dot_succ _ _ _ _ _ _ hn0, ← hacc, ← htap n.val hlt, ← hrv, ha, hb]
      simp only [hi1']
      rfl
    · rename_i hge
      have : n.val = count.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [hacc, this]
  · have h1 : (1#usize : Std.Usize).val = 1 := by simp
    rw [h1]
    refine ⟨by omega, by omega, hr, ?_⟩
    have ht0 : h.val.getD parity.val 0 = a := by
      simp [List.getD_eq_getElem?_getD, show parity.val < h.val.length by omega, ha]
    simp only [dot, ← hrv, ← hb, Nat.mul_zero, Nat.zero_add]
    rw [ht0]
    rfl

/-- `delay::write_f32` for a history of any length, empty or not: the length does not change, the
history read oldest first gains `x` and loses its first sample, and the position moves on by one mod
the length (or not at all when the history is empty). -/
theorem write_f32_any (history : Slice Float32) (position : Std.Usize) (x : Float32) :
    delay.write_f32 history position x ⦃ history' position' =>
      history'.length = history.length ∧
      history'.val.rotate position'.val = (history.val.rotate position.val ++ [x]).drop 1 ∧
      position'.val = if history.length = 0 then position.val
        else (position.val + 1) % history.length ⦄ := by
  rcases Nat.eq_zero_or_pos history.length with hL | hL
  · have h0 : history.val = [] := List.length_eq_zero_iff.mp hL
    simp [delay.write_f32_empty_buffer _ _ _ hL, h0]
  · obtain ⟨⟨b, p⟩, e, h1, h2⟩ :=
      delay.exists_ok_of_spec (delay.write_f32_rotate history position x hL)
    obtain ⟨⟨b', p'⟩, e', -, h3⟩ :=
      delay.exists_ok_of_spec (delay.write_f32_spec history position x hL)
    rw [e] at e'
    obtain ⟨rfl, rfl⟩ : b = b' ∧ p = p' := by simpa using e'
    simp only [e, WP.spec_ok, WP.uncurry'_pair]
    exact ⟨h1, h2, by rw [h3, ite_eq_right (by omega)]⟩

/-- The loop of `process_f32`, from sample `m` on, for the signal `S`: the `L` samples of history
before the block, oldest first, then the input. -/
theorem process_f32_loop_spec (h input : Slice Float32) (even_count odd_count samples : Std.Usize)
    (S : List Float32) (L p₀ : ℕ) (output₀ : List Float32)
    (hSlen : S.length = L + input.length) (hS : ∀ i, S[L + i]? = input.val[i]?)
    (he : even_count.val = tapCount h.length L 0) (ho : odd_count.val = tapCount h.length L 1)
    (hs : samples.val ≤ input.length) (hs2 : 2 * samples.val ≤ output₀.length)
    (history : Slice Float32) (position : Std.Usize) (output : Slice Float32) (m : Std.Usize)
    (hm : m.val ≤ samples.val) (hl : history.length = L)
    (hp : position.val = if L = 0 then p₀ else (p₀ + m.val) % L)
    (hrot : history.val.rotate position.val = (S.take (L + m.val)).drop m.val)
    (hol : output.length = output₀.length)
    (hout : ∀ k < output₀.length, output.val[k]? =
      if k < 2 * m.val then some (outSample_f32 h.val S L k) else output₀[k]?) :
    process_f32_loop h history position input output even_count odd_count samples m
      ⦃ history' position' output' =>
        history'.length = L ∧
        position'.val = (if L = 0 then p₀ else (p₀ + samples.val) % L) ∧
        history'.val.rotate position'.val = (S.take (L + samples.val)).drop samples.val ∧
        output'.length = output₀.length ∧
        ∀ k < output₀.length, output'.val[k]? =
          if k < 2 * samples.val then some (outSample_f32 h.val S L k) else output₀[k]? ⦄ := by
  unfold process_f32_loop
  apply loop.spec_decr_nat (fun s => samples.val - s.2.2.2.val)
    (fun s => s.2.2.2.val ≤ samples.val ∧ s.1.length = L ∧
      s.2.1.val = (if L = 0 then p₀ else (p₀ + s.2.2.2.val) % L) ∧
      s.1.val.rotate s.2.1.val = (S.take (L + s.2.2.2.val)).drop s.2.2.2.val ∧
      s.2.2.1.length = output₀.length ∧
      ∀ k < output₀.length, s.2.2.1.val[k]? =
        if k < 2 * s.2.2.2.val then some (outSample_f32 h.val S L k) else output₀[k]?)
  · rintro ⟨history, position, output, m⟩ ⟨hm, hl, hp, hrot, hol, hout⟩
    simp only at hm hl hp hrot hol hout
    simp only [process_f32_loop.body]
    split
    · rename_i hlt
      have hlt : m.val < samples.val := by scalar_tac
      apply WP.spec_bind (Slice.index_usize_spec input m (by omega))
      intro x hx
      have hxS : S[L + m.val]'(by omega) = x := by
        have : S[L + m.val]? = some x := by
          rw [hS, hx]
          exact List.getElem?_eq_getElem _
        rw [List.getElem?_eq_getElem (by omega)] at this
        exact Option.some_inj.mp this
      apply WP.spec_bind (write_f32_any history position x)
      rintro ⟨history1, position1⟩ ⟨hl1, hrot1, hp1⟩
      rw [hrot, ← hxS, history_step S L m.val (by omega)] at hrot1
      rw [hl] at hl1 hp1
      have hp1' : position1.val = if L = 0 then p₀ else (p₀ + (m.val + 1)) % L := by
        rw [hp1, hp]
        split_ifs with h0
        · rfl
        · rw [Nat.mod_add_mod, Nat.add_assoc]
      have hpos : 0 < L → position1.val < history1.length := by
        intro h0
        rw [hp1', ite_eq_right (by omega), hl1]
        exact Nat.mod_lt _ h0
      -- One branch gives output sample `2 * m + q`.
      have hbr : ∀ (q count : Std.Usize), q.val < 2 → count.val = tapCount h.length L q.val →
          branch_f32 h history1 position1 q count ⦃ y =>
            y = outSample_f32 h.val S L (2 * m.val + q.val) ⦄ := by
        intro q count hq hc
        have hcL : count.val ≤ L := by rw [hc]; exact Nat.min_le_right _ _
        have hcN : count.val ≤ (h.length + 1 - q.val) / 2 := by rw [hc]; exact Nat.min_le_left _ _
        refine WP.spec_mono (branch_f32_spec h history1 position1 q count
          (fun h0 => hpos (by omega)) (by omega) (fun n hn => by omega)) ?_
        rintro y rfl
        unfold outSample_f32 outSample
        rw [show (2 * m.val + q.val) % 2 = q.val by omega,
          show (2 * m.val + q.val) / 2 = m.val by omega, hc]
        refine dot_congr _ _ _ _ _ _ _ _ (fun _ _ => rfl) fun n hn => ?_
        rw [← hc] at hn
        simp only [List.getD_eq_getElem?_getD]
        rw [hrot1, hl1, List.getElem?_drop, List.getElem?_take_of_lt (by omega)]
        congr 2
        omega
      apply WP.spec_bind (hbr 0#usize even_count (by simp) (by simpa using he))
      rintro y0 hy0
      step as ⟨i, hi⟩
      step as ⟨output1, ho1⟩
      apply WP.spec_bind (hbr 1#usize odd_count (by simp) (by simpa using ho))
      rintro y1 hy1
      step as ⟨i1, hi1⟩
      step as ⟨output2, ho2⟩
      step as ⟨m1, hm1⟩
      refine ⟨by omega, hl1, by rw [hp1', hm1], by rw [hrot1, hm1], ?_, ?_, by omega⟩
      · simp [ho2, ho1, hol]
      · intro k hk
        have hol' : output.val.length = output₀.length := hol
        rw [ho2, ho1]
        simp only [Slice.set_val_eq, hi1, hi, hm1]
        have e0 : (0#usize : Std.Usize).val = 0 := by simp
        have e1 : (1#usize : Std.Usize).val = 1 := by simp
        rw [e0, Nat.add_zero] at hy0
        rw [e1] at hy1
        rcases (by omega : k < 2 * m.val ∨ k = 2 * m.val ∨ k = 2 * m.val + 1 ∨
          2 * m.val + 1 < k) with h | h | h | h
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hout k hk,
            ite_eq_left h, ite_eq_left (by omega)]
        · subst h
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega),
            ite_eq_left (by omega), hy0]
        · subst h
          rw [List.getElem?_set_self (by rw [List.length_set]; omega), ite_eq_left (by omega), hy1]
        · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), hout k hk,
            ite_eq_right (by omega), ite_eq_right (by omega)]
    · rename_i hge
      have : m.val = samples.val := by scalar_tac
      rw [this] at hp hrot hout
      simp only [WP.spec_ok, WP.uncurry'_pair]
      exact ⟨hl, hp, hrot, hol, hout⟩
  · exact ⟨hm, hl, hp, hrot, hol, hout⟩

/-- **What `process_f32` computes.** Let `L = history.length`,
`S = history.rotate position ++ input` (the history read in time order from `position`, taken mod
`L`, then the input) and `n = min input.length (output.length / 2)`. For any arguments,
`process_f32` never fails, and its result `(history', position', output')` satisfies:
- `output'` has the length of `output`; for `k < 2·n`, `output'[k]` is `outSample_f32 h S L k`; the
  other elements are those of `output`;
- `history'` has length `L`, and read in time order from `position'` it is
  `(S.take (L + n)).drop n`, the last `L` of the first `L + n` samples of `S`;
- `position' = (position + n) mod L`, or `position` when `L = 0`. -/
theorem process_f32_eq (h history : Slice Float32) (position : Std.Usize)
    (input output : Slice Float32) :
    process_f32 h history position input output ⦃ history' position' output' =>
      output'.length = output.length ∧
      (∀ k < 2 * min input.length (output.length / 2), output'.val[k]? =
        some (outSample_f32 h.val (history.val.rotate position.val ++ input.val)
          history.length k)) ∧
      (∀ k, 2 * min input.length (output.length / 2) ≤ k → output'.val[k]? = output.val[k]?) ∧
      history'.length = history.length ∧
      history'.val.rotate position'.val =
        ((history.val.rotate position.val ++ input.val).take
          (history.length + min input.length (output.length / 2))).drop
            (min input.length (output.length / 2)) ∧
      position'.val = if history.length = 0 then position.val
        else (position.val + min input.length (output.length / 2)) % history.length ⦄ := by
  have hlv : history.len.val = history.length := Slice.len_val history
  have hRl : (history.val.rotate position.val).length = history.length := by
    simp [List.length_rotate]
  unfold process_f32
  simp only []
  apply WP.spec_bind (Pₘ := fun p : Std.Usize => p.val = if history.length = 0 then position.val
    else position.val % history.length)
  · split
    · rename_i hne
      have hL : history.length ≠ 0 := by
        intro e
        have : history.len = 0#usize := UScalar.eq_of_val_eq (by simp [e])
        simp [this] at hne
      apply WP.spec_mono (Usize.rem_spec position (y := history.len) (by omega))
      intro p hp
      rw [ite_eq_right hL, hp, hlv]
    · rename_i hne
      have hL : history.length = 0 := by
        have : history.len = 0#usize := by simpa only [bne_iff_ne, ne_eq, not_not] using hne
        rw [← hlv, this]
        simp
      simp only [WP.spec_ok]
      rw [ite_eq_left hL]
  intro p hp
  step as ⟨odd, hodd⟩
  step as ⟨i2, hi2⟩
  step as ⟨even, heven⟩
  apply WP.spec_bind (min_usize_spec even history.len)
  intro ec hec
  apply WP.spec_bind (min_usize_spec odd history.len)
  intro oc hoc
  step as ⟨i5, hi5⟩
  apply WP.spec_bind (min_usize_spec input.len i5)
  intro samples hsam
  have hil : input.len.val = input.length := Slice.len_val input
  have hol : output.len.val = output.length := Slice.len_val output
  have hhl : h.len.val = h.length := Slice.len_val h
  have hn : samples.val = min input.length (output.length / 2) := by
    rw [hsam, hil, hi5, hol]
  have hrotp : history.val.rotate p.val = history.val.rotate position.val := by
    rw [hp]
    split_ifs with h0
    · rfl
    · exact List.rotate_mod _ _
  have htake : (history.val.rotate position.val ++ input.val).take history.length =
      history.val.rotate position.val := List.take_left' hRl
  refine WP.spec_mono (process_f32_loop_spec h input ec oc samples
    (history.val.rotate position.val ++ input.val) history.length position.val output.val
    (by rw [List.length_append, hRl]) (fun i => by
      rw [List.getElem?_append_right (by omega), hRl, Nat.add_sub_cancel_left]) ?_ ?_ (by omega) (by
      have : output.val.length = output.length := rfl
      omega) history p output 0#usize (by simp) rfl (by simpa using hp) ?_ rfl ?_) ?_
  · rw [hec, tapCount, hlv]; congr 1; omega
  · rw [hoc, tapCount, hlv, hodd, hhl, Nat.add_sub_cancel]
  · simp [hrotp, htake]
  · simp
  · rintro ⟨history', position', output'⟩ ⟨h1, h2, h3, h4, h5⟩
    rw [hn] at h2 h3 h5
    have hol0 : output.val.length = output.length := rfl
    simp only [WP.uncurry'_pair]
    refine ⟨h4, fun k hk => ?_, fun k hk => ?_, h1, h3, h2⟩
    · rw [h5 k (by omega), ite_eq_left hk]
    · rcases Nat.lt_or_ge k output.val.length with hk' | hk'
      · rw [h5 k hk', ite_eq_right (by omega)]
      · rw [List.getElem?_eq_none hk', List.getElem?_eq_none]
        have : output'.val.length = output.val.length := h4
        omega

/-- `process_f32` never fails, for any filter, history, position, input and output: it returns a
result, with no panic, out-of-bounds index or index overflow, and it terminates. -/
theorem process_f32_ok (h history : Slice Float32) (position : Std.Usize)
    (input output : Slice Float32) :
    ∃ r, process_f32 h history position input output = ok r := by
  obtain ⟨r, hr, -⟩ := delay.exists_ok_of_spec (process_f32_eq h history position input output)
  exact ⟨r, hr⟩

/-- **Two blocks compose.** Let `input` be `input₁` followed by `input₂` and `output` be `output₁`
followed by `output₂`, with `output₁` exactly twice as long as `input₁`. Running `process_f32` on
the first block, then on the second with the history and position the first call returned, never
fails; neither does one call on `input` and `output` from the starting history and position; and the
two calls end with the same history and position as the one call, and their outputs, joined, are its
output. For any history, empty or too short included. -/
theorem process_f32_append (h history : Slice Float32) (position : Std.Usize)
    (input₁ input₂ input output₁ output₂ output : Slice Float32)
    (hin : input.val = input₁.val ++ input₂.val) (hout : output.val = output₁.val ++ output₂.val)
    (hlen : output₁.length = 2 * input₁.length) :
    process_f32 h history position input₁ output₁ ⦃ history₁ position₁ out₁ =>
      process_f32 h history₁ position₁ input₂ output₂ ⦃ history₂ position₂ out₂ =>
        process_f32 h history position input output ⦃ history' position' out =>
          history₂ = history' ∧ position₂ = position' ∧ out₁.val ++ out₂.val = out.val ⦄ ⦄ ⦄ := by
  obtain ⟨⟨b₁, p₁, o₁⟩, e₁, hl₁, hk₁, -, hb₁, hr₁, hp₁⟩ :=
    delay.exists_ok_of_spec (process_f32_eq h history position input₁ output₁)
  obtain ⟨⟨b₂, p₂, o₂⟩, e₂, hl₂, hk₂, hu₂, hb₂, hr₂, hp₂⟩ :=
    delay.exists_ok_of_spec (process_f32_eq h b₁ p₁ input₂ output₂)
  obtain ⟨⟨b, p, o⟩, e, hl, hk, hu, hb, hr, hp⟩ :=
    delay.exists_ok_of_spec (process_f32_eq h history position input output)
  have hil : input.length = input₁.length + input₂.length := by
    simp only [Slice.length, hin, List.length_append]
  have hol : output.length = output₁.length + output₂.length := by
    simp only [Slice.length, hout, List.length_append]
  have hn₁ : min input₁.length (output₁.length / 2) = input₁.length := by omega
  have hn : min input.length (output.length / 2) =
      input₁.length + min input₂.length (output₂.length / 2) := by omega
  have hRl : (history.val.rotate position.val).length = history.length := by
    simp [List.length_rotate]
  have hSl : (history.val.rotate position.val ++ input₁.val).length =
      history.length + input₁.length := by rw [List.length_append, hRl]
  rw [hn₁] at hk₁ hr₁ hp₁
  rw [List.take_of_length_le (by omega)] at hr₁
  rw [hb₁] at hk₂ hr₂ hp₂ hb₂
  rw [hr₁] at hk₂ hr₂
  rw [hn] at hk hu hr hp
  rw [hin, ← List.append_assoc] at hk hr
  generalize min input₂.length (output₂.length / 2) = n₂ at *
  have hpos : p₂ = p := UScalar.eq_of_val_eq (by
    rw [hp₂, hp, hp₁]
    split_ifs
    · rfl
    · rw [Nat.mod_add_mod, Nat.add_assoc])
  simp only [e₁, e₂, e, WP.spec_ok, WP.uncurry'_pair]
  refine ⟨(Slice.eq_iff _ _).mpr ?_, hpos, ?_⟩
  · rw [← List.rotate_eq_rotate (n := p₂.val), hr₂, hpos, hr,
      ← List.drop_append_of_le_length (by omega), List.take_drop, List.drop_drop]
    congr 2
    omega
  · have ho₁ : o₁.val.length = 2 * input₁.length := by rw [← hlen, ← hl₁]
    apply List.ext_getElem?
    intro k
    rcases Nat.lt_or_ge k (2 * input₁.length) with h1 | h1
    · rw [List.getElem?_append_left (by omega), hk₁ k h1, hk k (by omega)]
      congr 1
      exact (outSample_append_left _ _ _ _ _ _ _ _ (by omega)).symm
    · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * input₁.length + j := ⟨k - 2 * input₁.length, by omega⟩
      rw [List.getElem?_append_right (by omega), ho₁, Nat.add_sub_cancel_left]
      rcases Nat.lt_or_ge j (2 * n₂) with h2 | h2
      · rw [hk₂ j h2, hk _ (by omega)]
        congr 1
        exact outSample_append_right _ _ _ _ _ _ _ _ _ hSl
      · rw [hu₂ j h2, hu _ (by omega), hout, List.getElem?_append_right (by
          have : output₁.val.length = output₁.length := rfl
          omega)]
        congr 1
        have : output₁.val.length = output₁.length := rfl
        omega

end conjure_dsp_lib.interp2

end
