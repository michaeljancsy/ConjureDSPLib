# What is proved

Lean proofs about the Rust code in `src/`, checked by `scripts/prove.sh`. Every theorem below
depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`; none uses
`sorry`. Every module is also replayed through Lean's kernel with `leanchecker`. Lean names are in
the namespace `conjure_dsp_lib`.

"Never fails" means the translated function always returns normally: no panic, no out-of-bounds
index, no arithmetic overflow on indices, and it terminates.

| Rust function | Theorem | File | Says |
|---|---|---|---|
| `gain::apply_f64`, `apply_f32` | `gain.apply_f64_eq`, `gain.apply_f32_eq` | `Gain/SpecF64.lean`, `Gain/SpecF32.lean` | Exactly `gain * x` (Lean's `Float.mul` / `Float32.mul`); never fails. |
| `gain::ramp_f64` | `gain.ramp_f64_spec` | `Gain/SpecF64.lean` | Never fails, and the output samples are exactly `rampList_f64 start end` of the input samples: with `n` the block's length, sample `i` (`x`) becomes `x * (start + ((end - start) / castNat_f64 n) * castNat_f64 i)` (`rampGain_f64`), each operation in binary64 (Lean's `Float`) in that order. For an empty block, `rampList_f64` is the empty list. |
| (`i as f64` for a `usize` `i`) | `gain.usize_toFloat_eq_castNat_f64` (`Gain/SpecF64.lean`), `gain.real_castNat_f64_eq_roundAt`, `gain.real_castNat_f64`, `gain.isFinite_castNat_f64` | `Gain/BridgeF64.lean` | Aeneas's translation of the cast, `UScalar.toFloat i`, equals `castNat_f64` of the value of `i`: Lean's own conversion of that natural number to binary64 (`Float.Model.ofNat`). For every `k ≤ 2^64` (every `usize`), `castNat_f64 k` is finite and its real value is `k` rounded to the nearest binary64 number, ties to even (FloatLib's `roundAt`); for `k ≤ 2^53` that is exactly `k`. |
| `gain::ramp_f64` | `gain.rampGain_f64_not_finite` | `Gain/BridgeF64.lean` | If `start` or `end` is not finite, or `end - start` is not finite (it overflowed), `rampGain_f64 start end n i` is infinite or NaN, for every `n` and every `i`, `i = 0` included. |
| `gain::ramp_f64` | `gain.rampGain_f64_zero`, `gain.rampGain_f64_zero_negZero` | `Gain/BridgeF64.lean` | When `end - start` is finite (so `start` and `end` are finite and the difference did not overflow) and `1 ≤ n < 2^64`: the first gain `rampGain_f64 start end n 0` equals `start` as a Lean `Float` (bit for bit), unless `start` is `-0` (bits `0x8000000000000000`); then the first gain is `+0` or `-0`. |
| `gain::ramp_f64` | `gain.rampGain_f64_error`; `gain.ramp_line_zero`, `gain.ramp_line_last`, `gain.ramp_line_end` (`Gain/Line.lean`) | `Gain/BridgeF64.lean` | **Accuracy.** When `start` and `end` are finite and at most `2^1020` in size, `1 ≤ n ≤ 2^53` and `i < n`: the gain of sample `i` is finite, and its real value is within `u·\|S\| + 5u·\|E - S\| + (2n + 4)·η` of the straight line `S + (E - S)·i/n`, where `S`, `E` are the real values of `start`, `end`, `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵`. That line is `S` at `i = 0`, and for `n ≥ 1` it is `E - (E - S)/n` at `i = n - 1` and `E` at `i = n`. |
| `gain::ramp_f64` | `gain.rampStep_f64_error`, `gain.rampGain_f64_last_error`, `gain.rampGain_f64_succ_sub`, `gain.rampGain_f64_next_block`, `gain.rampGain_f64_zero` | `Gain/BridgeF64.lean` | **Steps.** Under the same conditions: the step `rampStep_f64 start end n` (`(end - start) / castNat_f64 n`) has a real value `s` within `3u·\|E - S\| + 3η` of `(E - S)/n`; the last gain (`i = n - 1`) is within `u·\|S\| + 8u·\|E - S\| + (2n + 7)·η` of `E - s`; and for `i + 1 < n`, gain `i + 1` minus gain `i` is within `2u·\|S\| + 13u·\|E - S\| + (4n + 11)·η` of `s`. A following block from `end` to any `end₂`, of any length `1 ≤ m < 2^64`, starts at exactly `end` when `end₂ - end` is finite and `end` is not `-0` (`rampGain_f64_zero` applied to that block, with no condition on this block); with this block under the accuracy conditions as well, `end` minus this block's last gain is within `u·\|S\| + 8u·\|E - S\| + (2n + 7)·η` of `s` (`rampGain_f64_next_block`). |
| `gain::ramp_f64` | `gain.rampGain_f64_mono` | `Gain/BridgeF64.lean` | **Direction.** For `n ≤ 2^64`, `i ≤ j ≤ 2^64`, and gains `i` and `j` both finite: if `S ≤ E`, the real value of gain `i` is at most that of gain `j`; if `E ≤ S`, the real value of gain `j` is at most that of gain `i`. |
| `gain::ramp_f32` | `gain.ramp_f32_spec`, `gain.usize_toFloat32_eq_castNat_f32` | `Gain/SpecF32.lean` | The same two facts in binary32 (`rampList_f32`, `rampGain_f32`, `castNat_f32`, Lean's `Float32`). |
| `gain::ramp_f32` | the `_f32` versions of the gain theorems above (`gain.real_castNat_f32_eq_roundAt`, `gain.real_castNat_f32`, `gain.isFinite_castNat_f32`, `gain.rampGain_f32_not_finite`, `gain.rampGain_f32_zero`, `gain.rampGain_f32_zero_negZero`, `gain.rampGain_f32_error`, `gain.rampStep_f32_error`, `gain.rampGain_f32_last_error`, `gain.rampGain_f32_succ_sub`, `gain.rampGain_f32_next_block`, `gain.rampGain_f32_mono`) | `Gain/BridgeF32.lean` | The same facts in binary32, with `2^24` in place of `2^53` (exact conversion, and the largest `n` of the accuracy bounds), `2^124` in place of `2^1020`, `u = 2⁻²⁴`, `η = 2⁻¹⁵⁰`, and `-0` having bits `0x80000000`. |
| `one_pole::step_f64` | `one_pole.step_f64_eq` | `OnePole/SpecF64.lean` | Exactly `x + a * state` in binary64; never fails. |
| `one_pole::process_f64` | `one_pole.process_f64_spec` | `OnePole/SpecF64.lean` | Never fails, and its outputs and final state are exactly those of applying `x + a * state` in binary64 to each sample in turn (Lean's `filt_f64`). |
| `one_pole::step_f64` | `one_pole.step_f64_toReal` | `OnePole/BridgeF64.lean` | When `a`, `state`, `x`, the rounded product `a·state` and the result are all finite (no overflow): the result's real value is `x + a·state` with the product rounded to nearest, then the sum rounded to nearest. |
| `one_pole::step_f64` | `one_pole.step_f64_error` | `OnePole/BridgeF64.lean` | Under the same no-overflow conditions: one step is within `u·\|x + a·y\| + (1 + u)(u·\|a·y\| + η) + η` of exact real arithmetic (`y` = `state`, `u = 2⁻⁵³`, `η` = half the smallest subnormal gap). |
| `one_pole::step_f32`, `process_f32` | `one_pole.step_f32_eq`, `one_pole.process_f32_spec` | `OnePole/SpecF32.lean` | The same two facts in binary32 (Lean's `filt_f32`). |
| `one_pole::step_f32` | `one_pole.step_f32_toReal`, `one_pole.step_f32_error` | `OnePole/BridgeF32.lean` | The same real-number link and error bound in binary32 (`u = 2⁻²⁴`), under the same no-overflow conditions. |
| `one_pole::process_f64` | `one_pole.process_f64_block_error` (and `filt_f64_block_error`, the same about `filt_f64`) | `OnePole/BlockF64.lean` | **Whole-block error.** Under the conditions below: never fails, and every output sample and the final state are within `E` of the exact real-number filter `filt_real`, for a block of any length. |
| `one_pole::process_f32` | `one_pole.process_f32_block_error` (and `filt_f32_block_error`) | `OnePole/BlockF32.lean` | The same in binary32. |
| `one_pole::process_f64` | `one_pole.process_f64_block_error_of_inputs` (and `noOverflow_f64_of_inputs`) | `OnePole/BlockF64.lean` | **The same, with conditions on the inputs only:** no step overflows, proved from the inputs rather than assumed, when `M + (1 + u)·(B + E) + η` is at most the largest finite binary64 value (about 1.8 × 10³⁰⁸). |
| `one_pole::process_f32` | `one_pole.process_f32_block_error_of_inputs` (and `noOverflow_f32_of_inputs`) | `OnePole/BlockF32.lean` | The same in binary32 (largest finite value about 3.4 × 10³⁸). |
| (the one-pole, exact arithmetic) | `one_pole.filt_real_abs_le_outBound` | `OnePole/Exact.lean` | **Stability.** In exact arithmetic, when `\|A\| < 1`: from state `S`, with every input at most `M ≥ 0` in size, every output of `one_pole.filt_real` and its final state are at most `one_pole.outBound A M S = \|S\| + M/(1 - \|A\|)` in size, for a block of any length. |
| (the one-pole, exact arithmetic) | `one_pole.filt_real_replicate` | `OnePole/Exact.lean` | In exact arithmetic, when `A ≠ 1`, for any starting state `r`, input `X` and number of samples `n`: the input `X` held for `n` samples gives the outputs `X/(1 - A) + A^(k+1)·(r - X/(1 - A))` for `k = 0, …, n - 1` and the final state `X/(1 - A) + A^n·(r - X/(1 - A))`. |
| (the one-pole, exact arithmetic) | `one_pole.tendsto_filt_real_replicate` | `OnePole/Exact.lean` | In exact arithmetic, when `\|A\| < 1`: for any starting state `r` and input `X`, the final state after `X` is held for `n` samples tends to `X/(1 - A)` as `n` grows. |
| `smoother::step_f64` | `smoother.step_f64_eq` | `Smoother/SpecF64.lean` | Exactly `state + (1 - a) * (target - state)` in binary64, in that order (`1` is the binary64 number 1); never fails. |
| `smoother::process_f64` | `smoother.process_f64_spec` | `Smoother/SpecF64.lean` | Never fails, and its outputs and final state are exactly those of applying `state + c * (x - state)` in binary64 to each sample in turn, with `c = 1 - a` computed once in binary64 before the first sample (Lean's `smoother.filt_f64 (1 - a)`). |
| `smoother::step_f32`, `process_f32` | `smoother.step_f32_eq`, `smoother.process_f32_spec` | `Smoother/SpecF32.lean` | The same two facts in binary32 (Lean's `smoother.filt_f32`). |
| (the smoother, exact arithmetic) | `smoother.filt_real_eq_one_pole_filt_real` | `Smoother/Exact.lean` | In exact arithmetic, for any `A`, starting state `r` and list of inputs: the smoother `y = y_prev + (1 - A)·(x - y_prev)` (`smoother.filt_real`) gives exactly the same outputs and final state as the one-pole `y = x' + A·y_prev` (`one_pole.filt_real`) run from the same state on the inputs `x' = (1 - A)·x`. |
| (the smoother, exact arithmetic) | `smoother.filt_real_replicate` | `Smoother/Exact.lean` | In exact arithmetic, for any `A`, starting state `r`, input `X` and number of samples `n`: the input `X` held for `n` samples gives the outputs `X + A^(k+1)·(r - X)` for `k = 0, …, n - 1` and the final state `X + A^n·(r - X)`. |
| (the smoother, exact arithmetic) | `smoother.tendsto_filt_real_replicate` | `Smoother/Exact.lean` | In exact arithmetic, when `\|A\| < 1`: for any starting state `r` and input `X`, the final state after `X` is held for `n` samples tends to `X` as `n` grows. |
| (the smoother, exact arithmetic) | `smoother.replicate_output_between`, `smoother.replicate_output_closer`, `smoother.replicate_output_alternates` | `Smoother/Exact.lean` | In exact arithmetic, for the outputs `X + A^(k+1)·(r - X)` of a steady input `X` from state `r` (`smoother.filt_real_replicate`): when `0 ≤ A ≤ 1`, each output lies between `X` and `r`, and output `k + 1` is no farther from `X` than output `k`; when `A < 0` and `r ≠ X`, outputs `k` and `k + 1` are on opposite sides of `X` (the product of their differences from `X` is negative). |
| (the smoother, exact arithmetic) | `smoother.filt_real_abs_le` (and `smoother.filt_real_abs_le_outBound` in `Smoother/Block.lean`, the same stated with `smoother.outBound`) | `Smoother/Exact.lean` | **Stability.** In exact arithmetic, when `\|A\| < 1`: from state `S`, with every input at most `M ≥ 0` in size, every output of `smoother.filt_real` and its final state are at most `\|S\| + \|1 - A\|·M/(1 - \|A\|)` in size (`smoother.outBound A M S`), for a block of any length. |
| `smoother::process_f64` | `smoother.coeff_f64_error`, `smoother.coeff_f64_exact` | `Smoother/BridgeF64.lean` | The coefficient `c = 1 - a`, computed once per block in binary64: when `a` and `1 - a` are finite, the value of `c` is within `u·\|1 - a\| + η` of `1 - a` (here `a` stands for its value); when the value of `a` is between 1/2 and 2, `c` is exactly `1 - a` (Sterbenz's lemma). |
| `smoother::step_f64` | `smoother.step_f64_error` | `Smoother/BridgeF64.lean` | When `c`, `state`, `x`, the rounded difference `x - state`, the rounded product `c * (x - state)` and the result are all finite (no overflow): one step `state + c * (x - state)`, with its three roundings (the difference, the product and the sum), is within `stepErr (1 - C) u η S X` of the exact step `S + C·(X - S)`, where `C`, `S`, `X` are the values of `c`, `state`, `x`. Written out, with `d = u·\|X - S\| + η` (the difference's error) and `p = u·\|C\|·(\|X - S\| + d) + η + \|C\|·d` (the product's), the bound is `u·(\|S + C·(X - S)\| + p) + η + p`. |
| `smoother::process_f32` | `smoother.coeff_f32_error`, `smoother.coeff_f32_exact` | `Smoother/BridgeF32.lean` | The same as the `process_f64` coefficient row, in binary32 (`u = 2⁻²⁴`). |
| `smoother::step_f32` | `smoother.step_f32_error` | `Smoother/BridgeF32.lean` | The same in binary32. |
| `smoother::process_f64` | `smoother.process_f64_block_error` (and `filt_f64_block_error`, the same about `filt_f64`) | `Smoother/BlockF64.lean` | **Whole-block error.** Under the conditions below: never fails, and every output sample and the final state are within `E` of the exact smoother `smoother.filt_real A` with the stored coefficient (`A = 1 - C`, `C` the value of the stored `c = 1 - a`), run on the same stored inputs from the same stored start, for a block of any length. |
| `smoother::process_f32` | `smoother.process_f32_block_error` (and `filt_f32_block_error`) | `Smoother/BlockF32.lean` | The same in binary32. |
| `smoother::process_f64` | `smoother.process_f64_block_error_of_inputs` (and `noOverflow_f64_of_inputs`) | `Smoother/BlockF64.lean` | **The same, with conditions on the inputs only:** no step overflows, proved from the inputs rather than assumed, when the value of `a` is at most 1 in size and `G + W + (1 + u)·\|C\|·G + η` (below) is at most the largest finite binary64 value (about 1.8 × 10³⁰⁸). |
| `smoother::process_f32` | `smoother.process_f32_block_error_of_inputs` (and `noOverflow_f32_of_inputs`) | `Smoother/BlockF32.lean` | The same in binary32 (largest finite value about 3.4 × 10³⁸). |
| `smoother::process_f64` | `smoother.process_f64_settle_of_inputs` | `Smoother/BlockF64.lean` | **Settling on a steady input.** When every sample is `x` (value `X`, with `\|X\| ≤ M`), under the conditions of `process_f64_block_error_of_inputs`: never fails, and after a block of `n` samples the state is within `\|A\|^n·\|S - X\| + E` of `X`, where `S` is the value of the starting state. |
| `smoother::process_f32` | `smoother.process_f32_settle_of_inputs` | `Smoother/BlockF32.lean` | The same in binary32. |
| `smoother::step_coeff_f64` | `smoother.step_coeff_f64_eq` | `Smoother/SpecF64.lean` | Exactly `state + c * (target - state)` in binary64, in that order, with `c` as given; never fails. |
| `smoother::process_coeff_f64` | `smoother.process_coeff_f64_spec` | `Smoother/SpecF64.lean` | Never fails, and its outputs and final state are exactly those of applying `state + c * (x - state)` in binary64 to each sample in turn, with `c` as given (Lean's `smoother.filt_f64 c`). |
| `smoother::step_f64`, `process_f64` | `smoother.step_f64_eq_step_coeff`, `smoother.process_f64_eq_process_coeff` | `Smoother/SpecF64.lean` | For every `a`, state, target and block: `step_f64 a` returns the same float as `step_coeff_f64` with `c = 1 - a` computed in binary64, and `process_f64 a` returns the same outputs and final state as `process_coeff_f64` with that `c`. |
| `smoother::step_coeff_f32`, `process_coeff_f32` | `smoother.step_coeff_f32_eq`, `smoother.process_coeff_f32_spec`, `smoother.step_f32_eq_step_coeff`, `smoother.process_f32_eq_process_coeff` | `Smoother/SpecF32.lean` | The same four facts in binary32. |
| `smoother::process_coeff_f64` | `smoother.process_coeff_f64_block_error`, `smoother.process_coeff_f64_block_error_of_inputs`, `smoother.process_coeff_f64_settle_of_inputs` | `Smoother/BlockF64.lean` | The whole-block error, the same with conditions on the inputs only, and settling on a steady input, as the three `process_f64` theorems above, with `C` the value of the given `c` and `A = 1 - C`. The conditions are the same, written with `c` for `1 - a`, except that the `_of_inputs` and settling theorems assume `c` finite in place of `a` finite with value at most 1 in size. |
| `smoother::process_coeff_f32` | `smoother.process_coeff_f32_block_error`, `smoother.process_coeff_f32_block_error_of_inputs`, `smoother.process_coeff_f32_settle_of_inputs` | `Smoother/BlockF32.lean` | The same in binary32. |
| `linear_smoother::set_target_f64` | `linear_smoother.set_target_f64_spec` | `LinearSmoother/SpecF64.lean` | Never fails. It sets the target; with `steps = 0` it also sets the value to the target, the step to `0` and `remaining` to 0, and otherwise it sets the step to `(target - value) / castNat_f64 steps` in binary64 (`gain.rampStep_f64 value target steps`) and `remaining` to `steps`, keeping the value. |
| `linear_smoother::step_f64` | `linear_smoother.step_f64_spec` | `LinearSmoother/SpecF64.lean` | Never fails. It returns `nextValue_f64 s`: the value itself when `remaining = 0`, the target when `remaining = 1`, and `target - step * castNat_f64 (remaining - 1)` otherwise, in binary64 in that order; it stores that as the value, takes one off `remaining` (leaving 0 at 0) and keeps the step and the target. |
| `linear_smoother::process_f64` | `linear_smoother.process_f64_spec`, `linear_smoother.process_f64_ok` | `LinearSmoother/SpecF64.lean` | Never fails, for every state and block. Output sample `j` is `valueAfter_f64 s (j + 1)`: the value itself when `remaining = 0`, the target once `remaining ≤ j + 1`, and `target - step * castNat_f64 (remaining - (j + 1))` before that. The state left has the same step and target, `remaining` reduced by the block's length (not below 0), and the last output as its value (the value unchanged for an empty block). |
| `linear_smoother::set_target_f64`, `process_f64` | `linear_smoother.set_target_process_f64_lands`, `linear_smoother.process_f64_lands`, `linear_smoother.process_f64_at_rest` | `LinearSmoother/SpecF64.lean` | **Landing.** After `set_target_f64 s target steps`, a block of any length never fails, and every output sample `j` with `steps ≤ j + 1` (step number `steps` and every later one) is `target` as a Lean `Float` (bit for bit); when the block has at least `steps` samples, the state left holds `target` as its value, with `remaining = 0`. With `remaining = 0`, a block leaves the value, step, target and `remaining` as they were, and every output sample is the value. |
| `linear_smoother::set_target_f64` | `linear_smoother.set_target_f64_headingTo`, `linear_smoother.HeadingTo_f64.valueAfter` | `LinearSmoother/SpecF64.lean` | Call a state heading for `t` (`linear_smoother.HeadingTo_f64`) when its target is `t` and, if its `remaining` is 0, its value is `t`. `set_target_f64 s t steps` never fails and leaves a state heading for `t`, with `remaining = steps`. The value of a state heading for `t` after `k` steps is `t` whenever `remaining ≤ k`. |
| `linear_smoother::set_target_f64`, `process_f64` | `linear_smoother.valueAfter_set_target_f64` | `LinearSmoother/SpecF64.lean` | After `set_target_f64 s target steps`, for `1 ≤ k < steps`, the value after `k` steps is `rampValue_f64 value target steps k`, which is `target - gain.rampStep_f64 value target steps * castNat_f64 (steps - k)` in binary64, in that order. |
| `linear_smoother::step_f64` | `linear_smoother.rampValue_f64_error` (and `gain.ramp_error_real`, `Gain/Line.lean`) | `LinearSmoother/BridgeF64.lean` | **Accuracy.** When `start` and `target` are finite and at most `2^1020` in size, `1 ≤ n ≤ 2^53` and `k < n`: `rampValue_f64 start target n k` is finite, and its real value is within `u·\|T\| + 5u·\|T - S\| + (2n + 4)·η` of the straight line `S + (T - S)·k/n`, where `S`, `T` are the values of `start`, `target`, `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵`. |
| `linear_smoother::step_f64` | `linear_smoother.rampValue_f64_unit`, `linear_smoother.unitFade_f64_of_rest` (and `linear_smoother.ramp_unit_real`, `linear_smoother.ramp_abs_mul_le_one`, real numbers, in `LinearSmoother/Basic.lean`) | `LinearSmoother/BridgeF64.lean` | **A ramp to 0 or 1 stays between 0 and 1.** From a finite `start` of value from 0 to 1 to a finite `target` of value exactly 0 or 1, with `n ≤ 2^53` and `1 ≤ k < n`, `rampValue_f64 start target n k` is finite and from 0 to 1. Call a state a `UnitFade_f64` when its value, now and after any number of steps, is finite and from 0 to 1; a state at rest (`remaining = 0`) at a finite value from 0 to 1 is one. |
| `linear_smoother::set_target_f32`, `step_f32`, `process_f32` | the `_f32` versions of the theorems above (`linear_smoother.set_target_f32_spec`, `step_f32_spec`, `process_f32_spec`, `process_f32_ok`, `set_target_process_f32_lands`, `process_f32_lands`, `process_f32_at_rest`, `valueAfter_set_target_f32`, `rampValue_f32_error`, `rampValue_f32_unit`, `unitFade_f32_of_rest`) | `LinearSmoother/SpecF32.lean`, `LinearSmoother/BridgeF32.lean` | The same in binary32, with `2^124` in place of `2^1020`, `2^24` in place of `2^53`, `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. |
| `crossfade::linear_step_f64`, `equal_power_step_f64` | `crossfade.linear_step_f64_eq`, `crossfade.equal_power_step_f64_eq` | `Crossfade/SpecF64.lean` | Exactly `linMix_f64 f from to` and `eqpMix_f64 f from to`; never fail. Both return `from` when `f == 0` and `to` when `f == 1` (IEEE comparisons, so `-0` counts as 0; `selectEnds_f64`). Otherwise `linMix_f64` is `(1 - f) * from + f * to`, and `eqpMix_f64` is `eqpFrom_f64 f * from + eqpTo_f64 f * to` with `eqpFrom_f64 f = libm.cosModel_f64 (f * FRAC_PI_2)` and `eqpTo_f64 f = libm.sinModel_f64 (f * FRAC_PI_2)` (`FRAC_PI_2` is `core.f64.consts.FRAC_PI_2`), each operation in binary64 in that order. |
| `crossfade::linear_step_f64`, `equal_power_step_f64` | `crossfade.linMix_f64_zero`, `crossfade.linMix_f64_negZero`, `crossfade.linMix_f64_one`, `crossfade.eqpMix_f64_zero`, `crossfade.eqpMix_f64_negZero`, `crossfade.eqpMix_f64_one` | `Crossfade/SpecF64.lean` | **Exact ends.** At `f = 0` and at `f = -0` the mix is `from`, and at `f = 1` it is `to`, as Lean `Float`s (bit for bit, except that all NaNs count as equal), for every value of the other input, infinity and NaN included. |
| `crossfade::linear_f64`, `equal_power_f64` | `crossfade.linear_f64_spec`, `crossfade.equal_power_f64_spec` | `Crossfade/SpecF64.lean` | Never fail, for every state and any two slices, empty or of different lengths, and give `MixedBlock_f64 linMix_f64` and `MixedBlock_f64 eqpMix_f64`. With `n = min(from.length, to.length)`: output sample `j < n` is the mix of `from[j]` and `to[j]` at the position `linear_smoother.valueAfter_f64 fade (j + 1)`, the value of the smoother's step number `j + 1`; samples of `to` from `n` on are unchanged; and the state left is the smoother's after `n` steps (the same step and target, `remaining` reduced by `n`, not below 0, and the last position as its value, or the value unchanged when `n = 0`). |
| `crossfade::linear_f64`, `equal_power_f64` | `crossfade.linear_f64_lands`, `crossfade.equal_power_f64_lands`, `crossfade.set_target_linear_f64_lands`, `crossfade.set_target_equal_power_f64_lands` | `Crossfade/SpecF64.lean` | **A fade completes.** Call a state heading for `t` (`linear_smoother.HeadingTo_f64`) when its target is `t` and, if its `remaining` is 0, its value is `t`. From a state heading for 1, every output sample `j` with `remaining ≤ j + 1` is `to[j]`; from one heading for 0, every such sample below `n` (as above) is `from[j]`; either way the state left is heading for the same value, with `remaining` reduced by `n`, so the same holds for the next block. `linear_smoother::set_target_f64(fade, 1.0, steps)` leaves a state heading for 1 with `remaining = steps`, so a block run on it gives `to[j]` for every `j` with `steps ≤ j + 1`; with 0.0, `from[j]` for every such `j < n`. Equality is of Lean `Float`s, for any values in the other signal. |
| `crossfade::linear_f64`, `equal_power_f64` | `crossfade.linear_f64_append`, `crossfade.equal_power_f64_append` | `Crossfade/SpecF64.lean` | **Blocks join.** When the first block's two slices have the same length: a block, then a second from the state the first left, give the same outputs, joined, and the same final state as one call on the two blocks joined. |
| `crossfade::linear_step_f64` | `crossfade.linFrom_f64_exact`, `crossfade.linWeights_f64_sum` | `Crossfade/BridgeF64.lean` | **The linear weights.** For a finite `f` of value `F` with `1/2 ≤ F ≤ 1`, the computed `1 - f` has the value `1 - F`, so it and `F` add to exactly 1. For `0 ≤ F ≤ 1`, they add to 1 within `u/2`, `u = 2⁻⁵³`. |
| `crossfade::linear_step_f64` | `crossfade.linMix_f64_error` (and `crossfade.linMix_error_real`, real numbers, in `Crossfade/Basic.lean`) | `Crossfade/BridgeF64.lean` | **Error.** When `f`, `from` and `to` are finite, with values `F`, `A`, `B`, `0 ≤ F ≤ 1` and `\|A\|`, `\|B\|` at most `2^1020`: `linMix_f64 f from to` is finite and within `4u·((1 - F)·\|A\| + F·\|B\|) + 4η` of `(1 - F)·A + F·B` (`u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`). |
| `crossfade::linear_step_f32` … `equal_power_f32` | the `_f32` versions of the theorems above | `Crossfade/SpecF32.lean`, `Crossfade/BridgeF32.lean` | The same in binary32, with `libm.cosModel_f32`, `libm.sinModel_f32` and `core.f32.consts.FRAC_PI_2`, `2^124` in place of `2^1020`, `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. |
| (crossfade curves, exact arithmetic) | `crossfade.linear_real_mixPower`, `crossfade.equalPower_real_mixPower`, `crossfade.linear_real_mixPower_mid`, `crossfade.equalPower_real_mixPower_mid` | `Crossfade/Exact.lean` | On real numbers, with `mixPower_real w v r = w² + 2·w·v·r + v²`: for every `f` it is 1 for the weights `1 - f`, `f` with `r = 1`, and for `cos(f·π/2)`, `sin(f·π/2)` with `r = 0`; at `f = 1/2` it is 1/2 for the linear weights with `r = 0`, and 2 for the equal-power weights with `r = 1`. |
| `bypass::set_bypassed_f64` | `bypass.set_bypassed_f64_spec`, `bypass.set_bypassed_f64_headingTo` | `Bypass/SpecF64.lean` | Never fails: it is `linear_smoother::set_target_f64` on the fade with `fade_samples` steps and the target `fadeTarget_f64 bypassed` (1 when `bypassed` is true, 0 when it is false), and keeps the curve and the dry position. It leaves the fade heading for that target (`linear_smoother.HeadingTo_f64`) with `remaining = fade_samples`. |
| `bypass::process_f64` | `bypass.process_f64_spec`, `bypass.process_f64_ok` | `Bypass/SpecF64.lean` | Never fails, for every state, buffer, latency and two slices, empty or of different lengths, and gives `ProcessedBlock_f64`. With `n = min(dry.length, wet.length)`: `delay.process_f64`, run on the first `n` samples of `dry` with the state's `dry_position` and `latency`, gives the new buffer, the new position and the first `n` samples of the new `dry`; then output sample `j < n` is `curveMix_f64 curve f wet[j] dry[j]` (`dry` the delayed one), which is `crossfade.linMix_f64` or `crossfade.eqpMix_f64`, at the position `f = linear_smoother.valueAfter_f64 fade (j + 1)`, and the fade left is the smoother's after `n` steps (`crossfade.MixedBlock_f64`). Samples from `n` on are unchanged in both slices, and so is the curve. |
| `bypass::process_f64` | `bypass.process_f64_delay` (and `delay.delayed_nil`, `delay.delayed_of_le`, `delay.delayed_of_lt`, `delay.delayed_take`, in `Delay/Basic.lean`) | `Bypass/SpecF64.lean` | **The dry signal is delayed**, whatever the fade. With `L` the buffer's length and `d = min latency (L - 1)`: for `j < n`, the new `dry[j]` is `delay.delayed`, element `L + j - d` of the buffer read oldest first from `dry_position` followed by the input. That is `dry[j - d]` for `j ≥ d`, a sample from the buffer for `j < d`, and `dry[j]` itself for an empty buffer. The new buffer, read oldest first, is the last `L` samples of the old one followed by the first `n` input samples, and the position moves on by `n` modulo `L` (not at all when `L = 0`). |
| `bypass::process_f64` | `bypass.process_f64_ends`, `bypass.process_f64_at_rest` | `Bypass/SpecF64.lean` | **The ends are exact.** For `j < n`, where the position is 1 output sample `j` is `delay.delayed`, whatever `wet` holds, and where it is 0 or `-0` it is `wet[j]`, whatever `dry` and the buffer hold, as Lean `Float`s (bit for bit, except that all NaNs count as equal), infinity and NaN included. With no fade in progress (`remaining = 0`) the fade is left as it was, so a position of 1 gives the delayed input for every `j < n`, and one of 0 or `-0` leaves `wet` as it was. |
| `bypass::set_bypassed_f64`, `process_f64` | `bypass.process_f64_lands`, `bypass.set_bypassed_process_f64_lands` | `Bypass/SpecF64.lean` | **A toggle completes.** After `set_bypassed_f64(state, bypassed, fade_samples)`, every output sample `j < n` of a block with `fade_samples ≤ j + 1` is `delay.delayed` when `bypassed` is true, and `wet[j]` when it is false. From any state whose fade is heading for 1 (or 0), the same holds for every `j < n` with `remaining ≤ j + 1`; either way the fade left is heading for the same value, with `remaining` reduced by `n`, so the same holds for the next block. |
| `bypass::process_f64` | `bypass.process_f64_append` | `Bypass/SpecF64.lean` | **Blocks join.** When the first block's two slices have the same length: a block, then a second with the state and buffer the first left and the same `latency`, give the same `dry` and `wet` samples, joined, and the same final state and buffer as one call on the two blocks joined. |
| `bypass::set_bypassed_f64`, `process_f64` | `bypass.set_bypassed_f64_unitFade`, `bypass.process_f64_unitFade` (and `bypass.fadeTarget_f64_unit`) | `Bypass/BridgeF64.lean` | **The position stays between 0 and 1.** From a finite position from 0 to 1, `set_bypassed_f64` with `fade_samples ≤ 2^53` leaves the fade a `linear_smoother.UnitFade_f64` (its position, now and after any number of steps, is finite and from 0 to 1); and from such a fade, `process_f64` leaves one. A resting fade at a finite position from 0 to 1 is one (`linear_smoother.unitFade_f64_of_rest`). |
| `bypass::process_f64` | `bypass.process_f64_no_shift` | `Bypass/BridgeF64.lean` | **No time shift.** Suppose `latency < L`, the curve is linear, the fade is a `linear_smoother.UnitFade_f64`, and for every `j < n`, `wet[j]` is element `L + j - latency` of the buffer read oldest first followed by the input (the processing is a pure delay of `latency` samples). Then the new `dry[j]` is `wet[j]`, and where that sample is finite, of value `A` with `\|A\| ≤ 2^1020`, output sample `j` is finite and within `4u·\|A\| + 4η` of `A` (`u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`). |
| `bypass::set_bypassed_f32`, `process_f32` | the `_f32` versions of the theorems above | `Bypass/SpecF32.lean`, `Bypass/BridgeF32.lean` | The same in binary32, with `2^124` in place of `2^1020`, `2^24` in place of `2^53`, `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. |
| `allpass1::coeff_f64` | `allpass1.coeff_f64_eq` | `Allpass1/SpecF64.lean` | Never fails, and returns exactly `(t - 1) / (t + 1)` with `t = libm.tanModel_f64 (PI * corner_hz / sample_rate_hz)` (`PI` is `core.f64.consts.PI`; multiplication first), each operation in binary64 in that order (`1` is the binary64 number 1). That this gives a 90° phase shift at `corner_hz` is not proved. |
| `allpass1::step_f64` | `allpass1.step_f64_eq` | `Allpass1/SpecF64.lean` | Exactly `apStep_f64`: the output `y = c * (x - y1) + x1` in binary64, in that order, and the new state `(x1, y1) = (x, y)`; never fails. |
| `allpass1::process_f64` | `allpass1.process_f64_spec` | `Allpass1/SpecF64.lean` | Never fails, and its outputs and final state are exactly those of applying `apStep_f64` to each sample in turn (Lean's `allpass1.filt_f64`). |
| `allpass1::coeff_f32`, `step_f32`, `process_f32` | `allpass1.coeff_f32_eq`, `allpass1.step_f32_eq`, `allpass1.process_f32_spec` | `Allpass1/SpecF32.lean` | The same three facts in binary32, with `core.f32.consts.PI` and `libm.tanModel_f32`. |
| (the all-pass, exact arithmetic) | `allpass1.filt_real_abs_le_outBound` | `Allpass1/Block.lean` | **Stability.** In exact arithmetic, when `\|C\| < 1`: from the state `(x1, S)`, with `x1` and every input at most `M ≥ 0` in size, every output of `allpass1.filt_real` and its final previous output are at most `allpass1.outBound C M S = \|S\| + (1 + \|C\|)·M/(1 - \|C\|)` in size, for a block of any length. |
| `allpass1::step_f64` | `allpass1.apStep_f64_error` (and `allpass1.stepErr_of_roundings`, real numbers, in `Allpass1/Block.lean`) | `Allpass1/BlockF64.lean` | When `c`, the state, `x` and the step's three rounded results (`x - y1`, `c * (x - y1)` and the output) are finite: the output is within `stepErr C u η X1 Y1 X` of the exact step `C·(X - Y1) + X1`, where `C`, `X1`, `Y1`, `X` are the values of `c`, `x1`, `y1`, `x`. Written out, with `D = X - Y1`, `d = u·\|D\| + η` and `p = u·\|C\|·(\|D\| + d) + η + \|C\|·d`, the bound is `u·(\|C·D + X1\| + p) + η + p`. |
| `allpass1::process_f64` | `allpass1.process_f64_block_error` (and `filt_f64_block_error`, the same about `filt_f64`) | `Allpass1/BlockF64.lean` | **Whole-block error.** Under the conditions below: never fails; every output sample and the final `y1` are within `E` of the exact filter `allpass1.filt_real C (X1, S)`, run on the values of the stored inputs from the values of the stored state, and the final `x1` has exactly the exact filter's final previous input as its value; for a block of any length. |
| `allpass1::process_f64` | `allpass1.process_f64_block_error_of_inputs` (and `noOverflow_f64_of_inputs`) | `Allpass1/BlockF64.lean` | **The same, with conditions on the inputs only:** no step overflows, proved from the inputs rather than assumed, when `M + (1 + u)·((1 + u)·(M + B + E) + η) + η` is at most the largest finite binary64 value (about 1.8 × 10³⁰⁸). |
| `allpass1::step_f32`, `process_f32` | `allpass1.apStep_f32_error`, `allpass1.process_f32_block_error` (and `filt_f32_block_error`), `allpass1.process_f32_block_error_of_inputs` (and `noOverflow_f32_of_inputs`) | `Allpass1/BlockF32.lean` | The same in binary32 (largest finite value about 3.4 × 10³⁸). |
| `mid_side::encode_f64`, `decode_f64` | `mid_side.encode_f64_eq`, `mid_side.decode_f64_eq` | `MidSide/SpecF64.lean` | Exactly `enc_f64`: `mid = (left + right) * 0.5` and `side = (left - right) * 0.5` in binary64 (`0.5` is `half_f64`, the binary64 number with bits `0x3FE0000000000000`), and exactly `dec_f64`: `left = mid + side` and `right = mid - side`; never fail. |
| `mid_side::encode_block_f64`, `decode_block_f64` | `mid_side.encode_block_f64_spec`, `mid_side.decode_block_f64_spec` | `MidSide/SpecF64.lean` | Never fail, for any two slices `a` and `b`, empty or of different lengths. The new `a` is `List.zipWith (fun x y => (enc_f64 x y).1) a b` followed by `a` without its first `b.length` samples, and the new `b` is `List.zipWith (fun x y => (enc_f64 x y).2) a b` followed by `b` without its first `a.length` samples: the first `min(a.length, b.length)` sample pairs are replaced by their encoding, and the rest of the longer slice is unchanged. The same for decoding, with `dec_f64`. |
| `mid_side::encode_f32` … `decode_block_f32` | `mid_side.encode_f32_eq`, `mid_side.decode_f32_eq`, `mid_side.encode_block_f32_spec`, `mid_side.decode_block_f32_spec` | `MidSide/SpecF32.lean` | The same four facts in binary32 (`half_f32` has bits `0x3F000000`). |
| (mid/side, exact arithmetic) | `mid_side.decode_encode_real`, `mid_side.encode_decode_real` | `MidSide/Exact.lean` | On real numbers, with `enc_real L R = ((L + R)/2, (L - R)/2)` and `dec_real M S = (M + S, M - S)`: decoding an encoded pair gives it back, and encoding a decoded pair gives it back (the two matrices are inverse to each other). |
| `mid_side::encode_f64`, `decode_f64` | `mid_side.decode_encode_f64_exact` | `MidSide/BridgeF64.lean` | **Exact round trip.** When `left` and `right` are finite, `left + right` and `left - right` are finite with values exactly `L + R` and `L - R` (no rounding), and each of `L + R` and `L - R` is `0` or at least `2^-1021` in size (so halving it does not underflow): both channels of `dec_f64` after `enc_f64` are finite with values exactly `L` and `R`, and each is the input itself, as a Lean `Float` (bit for bit), when the input's value is not 0. (When it is 0, the channel has the value 0: `+0` or `-0`.) `L`, `R` are the values of `left`, `right`. |
| `mid_side::encode_f64`, `decode_f64` | `mid_side.encode_decode_f64_exact` | `MidSide/BridgeF64.lean` | **Exact round trip, the other way.** When `mid` and `side` are finite, `mid + side` and `mid - side` are finite with values exactly `M + S` and `M - S`, and `2·\|M\|` and `2·\|S\|` are at most the largest finite binary64 value: both channels of `enc_f64` after `dec_f64` are finite with values exactly `M` and `S`, and each is the input itself (bit for bit) when the input's value is not 0. |
| `mid_side::encode_f64`, `decode_f64` | `mid_side.decode_encode_f64_fixed`, `mid_side.encode_decode_f64_fixed` (and `mid_side.genericFormat_int_mul_zpow`, `MidSide/Basic.lean`) | `MidSide/BridgeF64.lean` | **Fixed-point audio.** For finite inputs whose values are whole multiples of `2^-52` and at most 1 in size, the conditions above hold, so both round trips give the inputs back as above. |
| `mid_side::encode_f64`, `decode_f64` | `mid_side.decode_encode_f64_not_exact`, `mid_side.encode_decode_f64_not_exact` | `MidSide/BridgeF64.lean` | **Not exact in general.** With `twoPowNeg60_f64` the binary64 number of value `2^-60` (bits `0x3C30000000000000`): `enc_f64 1 twoPowNeg60_f64 = (half_f64, half_f64)` and decoding that gives `(1, 0)`; `dec_f64 1 twoPowNeg60_f64 = (1, 1)` and encoding that gives `(1, 0)`. |
| `mid_side::encode_f64`, `decode_f64` | `mid_side.decode_encode_f64_error`, `mid_side.encode_decode_f64_error` (and `mid_side.roundTrip_error`, `mid_side.encodeDecode_error`, real numbers, in `MidSide/Basic.lean`) | `MidSide/BridgeF64.lean` | **Error of a round trip.** When `x` and `y` (`left` and `right`, or `mid` and `side`) are finite with `\|X\| + \|Y\| ≤ 2^1020`: each channel of the round trip is finite and within `4u·(\|X\| + \|Y\|) + 5η` of the input (`X`, `Y` the values of `x`, `y`, `u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`). |
| `mid_side::encode_f32`, `decode_f32` | the `_f32` versions of the five rows above (`mid_side.decode_encode_f32_exact`, `encode_decode_f32_exact`, `decode_encode_f32_fixed`, `encode_decode_f32_fixed`, `decode_encode_f32_not_exact`, `encode_decode_f32_not_exact`, `decode_encode_f32_error`, `encode_decode_f32_error`) | `MidSide/BridgeF32.lean` | The same in binary32, with `2^-125` in place of `2^-1021`, whole multiples of `2^-23` in place of `2^-52` (the values of 24-bit audio read as `sample / 2^23`, worked out outside Lean, not proved), `twoPowNeg60_f32` (bits `0x21800000`), `2^124` in place of `2^1020`, `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. |
| `output_stage::pan_gains_f64` | `output_stage.pan_gains_f64_eq` | `OutputStage/SpecF64.lean` | Never fails, for any law and position `p`, and returns exactly `panGains_f64 law p`. With `c` the clamped position (`clampPan_f64 p`: `1` if `1 < p`, `-1` if `p < -1`, else `p`), `Balance` gives `(1 - c if 0 < c else 1, 1 + c if c < 0 else 1)`, and `ConstantPower` gives `(1, 0)` if `c ≤ -1`, `(0, 1)` if `1 ≤ c`, and otherwise `(libm.sinModel_f64 ((1 - c) * FRAC_PI_4), libm.sinModel_f64 ((1 + c) * FRAC_PI_4))`, each operation in binary64 in that order. |
| `output_stage::process_f64` | `output_stage.process_f64_spec`, `output_stage.process_f64_ok` (and `output_stage.step_f64_after`; `linear_smoother.valueAfter_f64_add`, `LinearSmoother/SpecF64.lean`) | `OutputStage/SpecF64.lean` | Never fails, for any state and any two slices, empty or of different lengths. With `n` the shorter length, sample `j < n` of each channel is multiplied (factor on the left) by `((gain * g) * sign)` in binary64, with `gain`, the position and `sign` the smoothers' values after `j + 1` steps (`linear_smoother.valueAfter_f64`) and `g` the channel's gain from `panGains_f64`; the other samples are unchanged. The state left has the same law and each smoother `n` steps on. |
| `output_stage::pan_gains_f64` | `output_stage.balance_f64_center`, `output_stage.balance_f64_right`, `output_stage.balance_f64_left`, `output_stage.balance_f64_nan` | `OutputStage/BridgeF64.lean` | **Balance values.** The gains are exactly `(1, 1)` at `p = +0`, at `p = -0` and at a NaN, `(0, 1)` for `p ≥ 1` and `(1, 0)` for `p ≤ -1`, infinities included. |
| `output_stage::pan_gains_f64` | `output_stage.balance_f64_range`, `output_stage.balance_f64_mono` | `OutputStage/BridgeF64.lean` | **Balance range and direction.** For every `p` that is not NaN, infinities included, both balance gains are finite with values in `[0, 1]`. For `p ≤ q` (as floats, so neither is NaN), the left gain at `q` is at most the one at `p`, and the right gain at `p` at most the one at `q`. |
| `output_stage::pan_gains_f64` | `output_stage.balance_f64_exact_right`, `output_stage.balance_f64_exact_left` | `OutputStage/BridgeF64.lean` | **No rounding in the outer halves.** For a finite `p` of value `P`: when `1/2 ≤ P ≤ 1`, the left balance gain has the value exactly `1 - P` and the right one is `1`; when `-1 ≤ P ≤ -1/2`, the right one has the value exactly `1 + P` and the left one is `1`. |
| `output_stage::pan_gains_f64` | `output_stage.constantPower_f64_left`, `output_stage.constantPower_f64_right` | `OutputStage/BridgeF64.lean` | **Constant-power ends.** The gains are exactly `(1, 0)` for `p ≤ -1` and `(0, 1)` for `p ≥ 1`, infinities included. |
| `output_stage::pan_gains_f64` | `output_stage.constantPower_f64_range` (and `output_stage.panAngles_f64_mem`) | `OutputStage/BridgeF64.lean` | **Constant-power range.** For every `p` that is not NaN, infinities included, both gains are finite with values in `[0, 1]`, if `libm.sinModel_f64 x` is finite with a value in `[0, 1]` for every finite `x` of value from 0 to 2. |
| `output_stage::pan_gains_f64` | `output_stage.constantPower_f64_neg` (and `output_stage.sub_neg_f64`, `output_stage.add_neg_f64`) | `OutputStage/BridgeF64.lean` | **Constant-power symmetry.** For every `p` that is not NaN, the gains at `-p` are those at `p` exchanged, as Lean floats. |
| `output_stage::process_f64` | `output_stage.process_f64_transparent`, `output_stage.process_f64_polarity` (and `output_stage.neg_one_mul_f64`) | `OutputStage/BridgeF64.lean` | **At rest.** With `remaining = 0` in all four smoothers, the balance law, the gain at `1` and the position at `+0` or `-0`: the state is returned as it was; a channel of polarity `1` comes out unchanged, and in one of polarity `-1` each of the first `min(left.length, right.length)` samples becomes exactly its negation (as Lean `Float`s, so all NaNs count as equal). |
| `output_stage::process_f64` | `output_stage.process_f64_lands`, `output_stage.set_target_f64_landedValue` (and `output_stage.weightsAt_f64_lands`) | `OutputStage/SpecF64.lean` | **Landing.** Every sample pair `j` with `remaining ≤ j + 1` in all four smoothers is multiplied by exactly the factors of the values they end on: a ramp's target, or the value itself where there is no ramp. After `linear_smoother::set_target_f64`, with any number of steps, that is the target given. |
| `output_stage::process_f64` | `output_stage.process_f64_append` | `OutputStage/SpecF64.lean` | **Blocks join.** When the first call's two slices have the same length, one call followed by another from the state it left gives the same final state and, joined, the same samples as one call on the joined slices. |
| `output_stage::pan_gains_f32`, `process_f32` | the `_f32` versions of the rows above (`output_stage.pan_gains_f32_eq`, `output_stage.process_f32_spec`, `output_stage.process_f32_ok`, `output_stage.balance_f32_center`, `output_stage.balance_f32_right`, `output_stage.balance_f32_left`, `output_stage.balance_f32_nan`, `output_stage.balance_f32_range`, `output_stage.balance_f32_mono`, `output_stage.balance_f32_exact_right`, `output_stage.balance_f32_exact_left`, `output_stage.constantPower_f32_left`, `output_stage.constantPower_f32_right`, `output_stage.constantPower_f32_range`, `output_stage.constantPower_f32_neg`, `output_stage.process_f32_transparent`, `output_stage.process_f32_polarity`, `output_stage.process_f32_lands`, `output_stage.set_target_f32_landedValue`, `output_stage.process_f32_append`) | `OutputStage/SpecF32.lean`, `OutputStage/BridgeF32.lean` | The same in binary32, with `libm.sinModel_f32` (libm's `sinf`) and `core.f32.consts.FRAC_PI_4`. |
| (constant-power gains, exact arithmetic) | `output_stage.constantPower_real_sq_add_sq`, `output_stage.constantPower_real_fst`, `output_stage.constantPower_real_left`, `output_stage.constantPower_real_right` | `OutputStage/Exact.lean` | On real numbers, with `c` the position `p` clamped to `[-1, 1]` and the gains `(sin((1 - c)·π/4), sin((1 + c)·π/4))`: their squares add to 1 for every position, the first is `cos((1 + c)·π/4)`, and they are `(1, 0)` for `p ≤ -1` and `(0, 1)` for `p ≥ 1`. |
| `clip::cubic_f64`, `tanh_f64`, `algebraic_f64`, `arctan_f64` | `clip.cubic_f64_eq`, `clip.tanh_f64_eq`, `clip.algebraic_f64_eq`, `clip.arctan_f64_eq` | `Clip/SpecF64.lean` | Never fail, and return exactly, each operation in binary64: `cubicOut_f64 v`: `-(2.0 / 3.0)` if `v <= -1`, `2.0 / 3.0` if `v >= 1`, and otherwise `y = v - ((v * v) * v) / 3` limited by comparisons (`cubicLimit_f64 y`: `2.0 / 3.0` if `y > 2.0 / 3.0`, `-(2.0 / 3.0)` if `y < -(2.0 / 3.0)`, else `y`); `tanhOut_f64 v = libm.tanhModel_f64 v`; `algebraicOut_f64 v`: with `s = 1 + v * v`, `v / libm.sqrtModel_f64 s`, except that when `s == +∞` it is 1 if `v > 0` and -1 if not; `arctanOut_f64 v = (2 / PI) * libm.atanModel_f64 ((PI / 2) * v)`. The `libm.…Model_f64` are unknown functions standing for libm's (see "What is assumed, not proved"). |
| `clip::process_cubic_f64`, `process_tanh_f64`, `process_algebraic_f64`, `process_arctan_f64` | `clip.process_cubic_f64_spec`, `clip.process_tanh_f64_spec`, `clip.process_algebraic_f64_spec`, `clip.process_arctan_f64_spec` (and `clip.mapLoop_spec`, `Clip/Basic.lean`) | `Clip/SpecF64.lean` | Never fail, for any gains and any slice, empty included. The new `buf` is `buf` with every sample `x` replaced by `post * f (pre * x)`, `f` the function of the row above. |
| `clip::cubic_f64` | `clip.cubic_f64_of_one_le`, `clip.cubic_f64_of_le_neg_one` | `Clip/BridgeF64.lean` | **The limit.** Exactly the float `2.0 / 3.0` for every `v >= 1`, `+∞` included, and exactly `-(2.0 / 3.0)` for every `v <= -1`, `-∞` included. |
| `clip::cubic_f64` | `clip.abs_cubic_f64_le` | `Clip/BridgeF64.lean` | For every `v` that is not NaN, the result is finite and its size is at most the value of the float `2.0 / 3.0`. |
| `clip::cubic_f64` | `clip.cubic_f64_error` (and `clip.cubicRound_error`, real numbers, in `Clip/Basic.lean`) | `Clip/BridgeF64.lean` | **Accuracy.** For every finite `v` of value `V`, the result is finite and within `(13/12)·2^-53` of `cubic_real V`. |
| `clip::cubic_f64` | `clip.cubic_f64_neg`, `clip.cubic_f64_zero`, `clip.cubic_f64_negZero` | `Clip/BridgeF64.lean` | **Odd.** `cubicOut_f64 (-v) = -cubicOut_f64 v` as Lean floats (bit for bit, except that the model has a single NaN) for every `v` except the two zeros, infinities and NaN included. `+0` and `-0` both give `+0`. |
| `clip::algebraic_f64` | `clip.algebraic_f64_neg` | `Clip/BridgeF64.lean` | **Odd.** `algebraicOut_f64 (-v) = -algebraicOut_f64 v` as Lean floats (in the same sense) for every `v`, whatever libm's `sqrt` returns. |
| `clip::cubic_f32` … `process_arctan_f32` | the `_f32` versions of the rows above | `Clip/SpecF32.lean`, `Clip/BridgeF32.lean` | The same in binary32, with `libm.tanhModel_f32`, `libm.sqrtModel_f32` and `libm.atanModel_f32`; the accuracy bound is `(13/12)·2^-24`, and the cubic between `-1` and `1` is `v - ((v * v) * v) / 3` with no comparisons (`clip.abs_cubic_f32_le` holds without them). |
| (the cubic on real numbers) | `clip.cubic_real_neg`, `clip.cubic_real_monotone`, `clip.continuous_cubic_real`, `clip.abs_cubic_real_le`, `clip.hasDerivAt_cubic_real`, `clip.hasDerivAt_cubic_real_zero`, `clip.continuous_deriv_cubic_real` | `Clip/Exact.lean` | With `cubic_real v` equal to `-2/3` for `v ≤ -1`, `2/3` for `v ≥ 1` and `v - v³/3` between: it is odd, never decreases, is continuous and at most `2/3` in size; its derivative at every `v`, `±1` included, is `max 0 (1 - v²)` (so 1 at 0), and that derivative is continuous. |
| (the cubic's harmonics) | `clip.cubic_real_sin` | `Clip/Exact.lean` | For `\|A\| ≤ 1` and every `θ`: `cubic_real (A·sin θ) = (A - A³/4)·sin θ + (A³/12)·sin 3θ`. |
| (the other curves on real numbers) | `clip.tanh_real_neg`, `clip.tanh_real_strictMono`, `clip.continuous_tanh_real`, `clip.abs_tanh_real_lt_one`, `clip.hasDerivAt_tanh_real_zero`, and the same five for `algebraic_real` and `arctan_real` | `Clip/Exact.lean` | With `tanh_real v = tanh v`, `algebraic_real v = v/√(1 + v²)` and `arctan_real v = (2/π)·arctan((π/2)·v)`: each is odd, always increases, is continuous, is below 1 in size, and has derivative 1 at 0. |
| `biquad::step_f64` | `biquad.step_f64_eq` | `Biquad/SpecF64.lean` | Exactly the transposed-direct-form-II step `tdf2_f64` (output `b0·x + s1`, new state `b1·x - a1·y + s2` and `b2·x - a2·y`) in binary64, in the Rust code's order; never fails. |
| `biquad::process_f64` | `biquad.process_f64_spec` | `Biquad/SpecF64.lean` | Never fails, and its outputs and final state are exactly those of applying `tdf2_f64` to each sample in turn (Lean's `filt_f64`). |
| `biquad::step_f32`, `process_f32` | `biquad.step_f32_eq`, `biquad.process_f32_spec` | `Biquad/SpecF32.lean` | The same two facts in binary32. |
| (the biquad's form) | `biquad.filt_real_eq_df1_real_zero`, `biquad.filt_real_eq_df1_real` | `Biquad/Textbook.lean` | In exact arithmetic, the transposed form from a zero state gives exactly the textbook recurrence `y[n] = b0·x[n] + b1·x[n-1] + b2·x[n-2] - a1·y[n-1] - a2·y[n-2]` with zero history (and, in general, from the state that matches a given history). |
| `biquad::step_f64` | `biquad.tdf2_f64_localErr` | `Biquad/BlockF64.lean` | When the coefficients, state and input are finite and no intermediate result overflows (`StepFinite_f64`), with both state values at most `Sb` and the input at most `M` in size: the output `y` is within `α + β·Sb` of `b0·x + s1`, and each new state value within `α + β·Sb` of the exact step from the same state and the computed output `y` (`b1·x - a1·y + s2`, `b2·x - a2·y`), where `α = 7u((\|b0\| + \|b1\| + \|b2\|)M + 4(\|a1\| + \|a2\|)\|b0\|M + (3(\|a1\| + \|a2\|) + 1)η) + 4η` and `β = 7u(2(\|a1\| + \|a2\|) + 1)` (`localErrBase_f64`, `localErrSlope_f64`), all on the exact values of the stored floats. |
| `biquad::process_f64` | `biquad.process_f64_block_error` (and `filt_f64_block_error`, the same about `filt_f64`) | `Biquad/BlockF64.lean` | **Whole-block error.** Given a `Contraction` for the real values of the stored coefficients (`realCoeffs_f64`), finite coefficients and starting state, no overflow (`NoOverflow_f64`), every input at most `M` in size with `M ≥ 0`, and `cInf·K·κ·β < 1 - ρ` with `κ = 2 + \|a1\| + \|a2\|`: never fails; each output sample is within `cInf·Ê + L` of the corresponding output of `filt_real` run on the real values of the stored inputs from the real value of the stored starting state (`realState_f64`); each final state value is within `cInf·Ê` of the exact one; for a block of any length. `β`, `L` and `Ê` are listed below the table. |
| `biquad::step_f32`, `process_f32` | `biquad.tdf2_f32_localErr`, `biquad.process_f32_block_error` (and `filt_f32_block_error`) | `Biquad/BlockF32.lean` | The same in binary32. |
| `biquad::step_f64` | `biquad.stepFinite_f64` | `Biquad/BlockF64.lean` | When the coefficients, both state values and the input are finite, both state values are at most `Sb` and the input at most `M` in size, and `V` (listed below the table, at that `Sb`) is at most the largest finite binary64 value: none of the step's nine operations overflows (`StepFinite_f64`). |
| `biquad::process_f64` | `biquad.noOverflow_f64_of_inputs` | `Biquad/BlockF64.lean` | Given a `Contraction` for the real values of the stored coefficients, finite coefficients, any numbers `Sb`, `M`, `R`, `Ê` (not necessarily those listed below the table) with `ρ·R + K·G·M ≤ R`, `ρ·Ê + K·κ·(α + β·Sb) ≤ Ê`, `cInf·(R + Ê) ≤ Sb` and `V` (at that `Sb`) at most the largest finite binary64 value, a starting state with both values finite, a real pair `r` with `N(r) ≤ R` and `N(S − r) ≤ Ê` where `S` is the starting state's real value, and every input finite and at most `M` in size: no step overflows (`NoOverflow_f64`). |
| `biquad::process_f64` | `biquad.process_f64_block_error_of_inputs` (and `filt_f64_block_error_of_inputs`, the same about `filt_f64`) | `Biquad/BlockF64.lean` | **Whole-block error, with conditions on the inputs only.** Given a `Contraction` for the real values of the stored coefficients, finite coefficients and starting state, every input finite and at most `M` in size with `M ≥ 0`, `cInf·K·κ·β < 1 - ρ`, and `V` with `Sb` as below (`stepValueBound_f64`) at most the largest finite binary64 value (about 1.8 × 10³⁰⁸): no step overflows (`NoOverflow_f64`), and the conclusion of `process_f64_block_error` holds: never fails; each output sample is within `cInf·Ê + L` of the corresponding output of `filt_real` run on the real values of the stored inputs from the real value of the stored starting state; each final state value is within `cInf·Ê` of the exact one; for a block of any length. |
| `biquad::step_f32`, `process_f32` | `biquad.stepFinite_f32`, `biquad.noOverflow_f32_of_inputs`, `biquad.process_f32_block_error_of_inputs` (and `filt_f32_block_error_of_inputs`) | `Biquad/BlockF32.lean` | The same three in binary32 (largest finite value about 3.4 × 10³⁸). |
| `biquad::step_df1_f64` | `biquad.step_df1_f64_eq`, `biquad.step_df1_f64_state` | `Biquad/Df1SpecF64.lean` | **Direct form I.** Exactly the step `df1_f64` in binary64, in the Rust code's order: output `y = (((b0·x + b1·x1) + b2·x2) - a1·y1) - a2·y2` (`df1Out_f64`); never fails. Whatever the coefficients, the new state is `x1 = x`, `x2 =` the old `x1`, `y1 = y`, `y2 =` the old `y1`. |
| `biquad::process_df1_f64`, `process_df1_varying_f64`, `process_df1_cascade_f64` | `biquad.process_df1_f64_spec`, `biquad.process_df1_varying_f64_spec`, `biquad.process_df1_cascade_f64_spec` | `Biquad/Df1SpecF64.lean` (the lists in `Biquad/Df1.lean`) | Never fail. `process_df1_f64`: exactly `df1_f64` applied to each sample in turn (`df1Run`). `process_df1_varying_f64`: the same with `c[i]` for sample `i`, for `i < min(c.len(), buf.len())` (`df1RunVarying`); later samples are unchanged and do not enter the state. `process_df1_cascade_f64`: each section, with its own coefficients and state, runs over the whole output of the one before, for `min(c.len(), states.len())` sections (`df1RunCascade`); extra states are unchanged. |
| `biquad::process_df1_varying_f64`, `process_df1_f64` | `biquad.process_df1_varying_f64_signal`, `biquad.process_df1_f64_signal` | `Biquad/Df1SpecF64.lean` | **The state is the signal.** Let `X` be the inputs and `Y` the outputs, each with the starting state's two past samples in front, and `n = min(c.len(), buf.len())` (for `process_df1_f64`, `buf.len()`). For every `i < n`, `Y[i+2]` is exactly `df1Out_f64`, with the coefficients `c[i]` (for `process_df1_f64`, `c`), of `X[i+2]`, `X[i+1]`, `X[i]`, `Y[i+1]`, `Y[i]`; and the final state is `X[n+1]`, `X[n]`, `Y[n+1]`, `Y[n]`. |
| the same three | `biquad.process_df1_f64_append`, `biquad.process_df1_varying_f64_append`, `biquad.process_df1_cascade_f64_append`, `biquad.process_df1_cascade_f64_append_sections` | `Biquad/Df1SpecF64.lean` | **Blocks join.** Running a block `buf₁`, then `buf₂` from the state (or states) left, gives the outputs and final state of one call on `buf₁` followed by `buf₂`; with one set of coefficients per sample, when the first call has as many as `buf₁` has samples. **Sections join.** Running the first sections of a cascade, then the rest over their output, gives the outputs and final states of the whole cascade, when the first call has as many states as coefficients. |
| `biquad::step_df1_f64` | `biquad.df1_f64_localErr`, `biquad.df1StepFinite_f64`; `biquad.df1_step_localErr`, `biquad.df1_step_values_le` (`Biquad/Df1Block.lean`, real numbers) | `Biquad/Df1BlockF64.lean` | With finite coefficients and state, the input and both stored inputs at most `M` in size and both stored outputs at most `Yb`: when no intermediate result overflows (`Df1StepFinite_f64`), the output is within `α + β·Yb` of the exact step from the same state; and when the input is finite and `2·((\|b0\| + \|b1\| + \|b2\|)·M + (\|a1\| + \|a2\|)·Yb) + 10·η` is at most the largest finite binary64 value, none of the step's nine operations overflows. `α` and `β` are listed below the table. |
| `biquad::process_df1_f64` | `biquad.process_df1_f64_block_error`; `biquad.df1_block_error_real` (`Biquad/Df1Block.lean`, real numbers) | `Biquad/Df1BlockF64.lean` | **Whole-block error, direct form I.** Given a `Contraction` for the real values of the stored coefficients (the transposed form's), finite coefficients and starting state, no overflow (`Df1NoOverflow_f64`), every input and both stored inputs at most `M` in size, and `g·β < 1`: never fails; each output is within `E` of the corresponding output of the textbook recurrence `df1_real` run on the real values of the inputs from the real values of the starting state; the two inputs in the final state are exact and the two outputs in it are within `E` of the exact ones; for a block of any length. `g`, `β` and `E` are listed below the table. |
| `biquad::process_df1_f64` | `biquad.process_df1_f64_block_error_of_inputs`, `biquad.df1NoOverflow_f64_of_inputs` | `Biquad/Df1BlockF64.lean` | **The same, with conditions on the inputs only.** Every input finite and `V` (listed below the table) at most the largest finite binary64 value, in place of `Df1NoOverflow_f64`, which is then proved. |
| `biquad::step_df1_f32`, `process_df1_f32`, `process_df1_varying_f32`, `process_df1_cascade_f32` | the `_f32` versions of the direct form I theorems above | `Biquad/Df1SpecF32.lean`, `Biquad/Df1BlockF32.lean` | The same in binary32. |
| (biquads with complex poles) | `biquad.complexPolesContraction`, `biquad.complexPoleNorm_update` | `Biquad/Contraction.lean` | A `Contraction` for any biquad with complex poles inside the unit circle (`a1² < 4·a2`, `a2 < 1`): for example RBJ low-pass, high-pass, band-pass, notch and all-pass filters with `Q > 1/2` (worked out outside Lean, not proved), provided `a1² < 4·a2` still holds after the coefficients are rounded (it fails for the binary32 coefficients `lowPass1Hz_f32`, those of a 1 Hz Butterworth low-pass at 48 kHz, worked out outside Lean, not proved: `lowPass1Hz_real_poles_f32`). Measured by `complexPoleNorm`, the state-update map multiplies every pair's measure by exactly `√a2`, the pole radius (`ρ = √a2`). `cInf = (1 + \|a1\|/2)/ω + 1` and `K = ω + \|a1\|/2 + 1` with `ω = √(a2 - a1²/4)`; `cInf` grows like `1/ω` as the poles approach the real axis. |
| (biquads with distinct real poles) | `biquad.realPolesContraction`, `biquad.realPoleNorm_update`, `biquad.realPoles_lt_one_iff` | `Biquad/Contraction.lean` | A `Contraction` for any biquad with distinct real poles inside the unit circle (`a1² > 4·a2`, `a2 < 1`, `\|a1\| < 1 + a2`; given the first, the other two say both poles are less than 1 in size, `realPoles_lt_one_iff`): for example an RBJ low-pass with `Q < 1/2` (worked out outside Lean, not proved), provided `a1² > 4·a2`, `a2 < 1` and `\|a1\| < 1 + a2` still hold after the coefficients are rounded (the last fails for the binary32 coefficients `lowPass1Hz_f32`, those of a 1 Hz Butterworth low-pass at 48 kHz, worked out outside Lean, not proved: `lowPass1Hz_pole_one_f32`). Measured by `realPoleNorm`, `ρ = (\|a1\| + d)/2`, the larger pole size (`max_abs_realPoles`), `cInf = 1/d` and `K = 2`, where `d = √(a1² − 4·a2)` is the distance between the poles; `cInf = 1/d` grows without bound as `d → 0`. The state-update map multiplies `p·v₁ + v₂` by `p` and `q·v₁ + v₂` by `q` (`realPoleCoord_update`). |
| (biquads with a repeated real pole) | `biquad.repeatedPoleContraction` | `Biquad/Contraction.lean` | A `Contraction` for any biquad with a repeated real pole `p = -a1/2` (`a1² = 4·a2`), for any chosen `ε > 0` with `\|p\| + ε < 1`: measured by `repeatedPoleNorm`, `ε·\|v₁\| + \|p·v₁ + v₂\|`, with `ρ = \|p\| + ε`, `cInf = 1 + 1/ε` and `K = 1`. |
| (biquads with poles close together) | `biquad.closePolesContraction`, `biquad.closePoleCoord_update` | `Biquad/Contraction.lean` | A `Contraction` for any biquad, with real or complex poles, for any chosen `ε > 0` with `ρ = \|a1\|/2 + max(ε, \|a1²/4 − a2\|/ε) < 1`: measured by `repeatedPoleNorm`, `ε·\|v₁\| + \|p·v₁ + v₂\|` with `p = −a1/2`, with this `ρ`, `cInf = 1/ε` and `K = 1`. With `w = p·v₁ + v₂` and `δ = a1²/4 − a2`, the state-update map takes `v₁` to `p·v₁ + w` and `w` to `p·w + δ·v₁` (`closePoleCoord_update`). `cInf = 1/ε` does not depend on the distance between the poles, so, unlike `realPolesContraction`'s `1/d`, it does not grow as they merge. Worked out outside Lean, not proved: `ρ < 1` needs `\|p\| + √\|δ\| < 1`, which for complex poles is stricter than both poles being inside the unit circle, and `cInf = 1/ε` is always above `1/(1 − \|p\|)`. |
| (biquads with a pole at 1) | `biquad.isEmpty_contraction_of_pole_one` | `Biquad/Contraction.lean` | When 1 is a pole (`1 + a1 + a2 = 0`), no `Contraction` exists: the state-update map leaves the pair `(1, -a2)` unchanged (`update_one_neg_a2_of_pole_one`). |
| `biquad::CoeffsF64::bilinear`, `bilinear1` | `biquad.CoeffsF64.bilinear_eq`, `biquad.CoeffsF64.bilinear1_eq` | `Biquad/SpecF64.lean` | Never fail, and return exactly, with `n2` … `d0` the fields of the section, `k = libm.tanModel_f64 (core.f64.consts.PI * freq_hz / sample_rate_hz)` and `k2 = k * k`: for `bilinear`, when `n2 == 0 && d2 == 0` (IEEE comparisons), the result of `bilinear1`, and otherwise, with `a0 = (d2 + d1 * k) + d0 * k2`, `b0 = ((n2 + n1 * k) + n0 * k2) / a0`, `b1 = (2 * (n0 * k2 - n2)) / a0`, `b2 = ((n2 - n1 * k) + n0 * k2) / a0`, `a1 = (2 * (d0 * k2 - d2)) / a0`, `a2 = ((d2 - d1 * k) + d0 * k2) / a0`; for `bilinear1`, with `a0 = d1 + d0 * k`, `b0 = (n1 + n0 * k) / a0`, `b1 = (n0 * k - n1) / a0`, `a1 = (d0 * k - d1) / a0` and `b2 = a2 = 0`, but when `n1 == 0 && d1 == 0`, `b0 = n0 / d0` and `b1 = b2 = a1 = a2 = 0`; each operation in binary64, in that order and grouping. `libm.tanModel_f64` is an unknown function standing for libm's `tan`. |
| `biquad::CoeffsF32::bilinear`, `bilinear1` | `biquad.CoeffsF32.bilinear_eq`, `biquad.CoeffsF32.bilinear1_eq` | `Biquad/SpecF32.lean` | The same in binary32, with `libm.tanModel_f32` (libm's `tanf`) and `core.f32.consts.PI`. |
| `biquad::CoeffsF64::bilinear`, `bilinear1`, first-order sections | `biquad.bilinear_first_order_f64`, `biquad.bilinear1_stable_f64` (and `biquad.abs_quotient_le`) | `Biquad/FirstOrder.lean` | When `n2` and `d2` are finite of value 0, `bilinear` is `bilinear1` on the same arguments, and it returns `b2 = a2 = +0`. For `d1`, `d0` and `k = libm.tanModel_f64 (PI * freq_hz / sample_rate_hz)` finite of positive value and finite computed `d0 * k` and `d1 + d0 * k`, `bilinear1` returns a finite `a1` with `\|a1\| ≤ 1`; and `\|a1\| < 1` if also `4u·D ≤ P` and `4u·P ≤ D`, `D` the value of `d1`, `P` that of the computed `d0 * k` and `u = 2⁻⁵³`. |
| `biquad::CoeffsF32::bilinear`, `bilinear1`, first-order sections | `biquad.bilinear_first_order_f32`, `biquad.bilinear1_stable_f32` | `Biquad/FirstOrder.lean` | The same in binary32, with `u = 2⁻²⁴`. |
| `biquad::CoeffsF64::bilinear`, `bilinear1`, `CoeffsF32::bilinear`, `bilinear1`, constant sections | `biquad.bilinear_constant_f64`, `biquad.bilinear_constant_f32` | `Biquad/FirstOrder.lean` | When `n1` and `d1` are finite of value 0, `bilinear1` returns `b0 = n0 / d0` (one rounded division) and `b1 = b2 = a1 = a2 = +0`; and so does `bilinear` when `n2` and `d2` are too. |
| (first-order and constant sections, exact arithmetic) | `biquad.bilinear_real_first_order`, `biquad.bilinear_real_constant` | `Biquad/FirstOrder.lean` | For `n2 = d2 = 0`, `K ≠ 0`, `d1 + d0·K ≠ 0` and `z ≠ -1`, `bilinear_real s K` and `bilinear1_real s K` have the same transfer function at `z`. For `n2 = d2 = n1 = d1 = 0` the section's transfer function is `n0/d0` at every `s`. |
| (the bilinear transform, exact arithmetic) | `biquad.bilinear_real_transfer`, `biquad.bilinear_real_num_eq`, `biquad.bilinear_real_den_eq`, `biquad.bilinear1_real_transfer`, `biquad.bilinear1_real_num_eq`, `biquad.bilinear1_real_den_eq` (and the helper `biquad.one_add_inv_ne_zero`) | `Biquad/Exact.lean` | The formulas on real numbers, `bilinear_real s K` and `bilinear1_real s K` for an `analog.SectionReal` `s` with transfer function `H` (`analog.transfer_real`) and a real `K`, with `a0 = d2 + d1·K + d0·K²` (`d1 + d0·K` for the first-order formula); `zTransfer_real c z = (b0 + b1·z⁻¹ + b2·z⁻²)/(1 + a1·z⁻¹ + a2·z⁻²)` on Mathlib's complex numbers. For `K ≠ 0`, `a0 ≠ 0` and every complex `z ≠ -1`: `zTransfer_real (bilinear_real s K) z = H(x)` with `x = (1/K)·(1 - z⁻¹)/(1 + z⁻¹)`; for `1 + w ≠ 0`, the digital numerator and denominator at `w = z⁻¹` are `K²·(1 + w)²/a0` times `H`'s numerator and denominator at `x`. For the first-order formula, the same with `(n1·x + n0)/(d1·x + d0)` and the factor `K·(1 + w)/a0`. |
| (the bilinear transform, exact arithmetic) | `biquad.bilinear_real_sums`, `biquad.bilinear_real_dc`, `biquad.bilinear_real_nyquist`, `biquad.bilinear1_real_dc`, `biquad.bilinear1_real_nyquist` | `Biquad/Exact.lean` | For `a0 ≠ 0`: `b0 + b1 + b2 = 4·n0·K²/a0`, `1 + a1 + a2 = 4·d0·K²/a0`, `b0 - b1 + b2 = 4·n2/a0`, `1 - a1 + a2 = 4·d2/a0`; so `(b0 + b1 + b2)/(1 + a1 + a2) = n0/d0` (when also `K ≠ 0`) and `(b0 - b1 + b2)/(1 - a1 + a2) = n2/d2`. For the first-order formula, `(b0 + b1)/(1 + a1) = n0/d0` (for `K ≠ 0`, `a0 ≠ 0`) and `(b0 - b1)/(1 - a1) = n1/d1` (for `a0 ≠ 0`). Lean's division by zero gives zero, so these say nothing useful when `d0`, `d2` or `d1` is zero. |
| (the bilinear transform, exact arithmetic) | `biquad.bilinearS_match`, `biquad.bilinear_real_match`, `biquad.bilinear1_real_match` | `Biquad/Exact.lean` | For `0 < ω0 < π`, `K = tan(ω0/2)` (`Real.tan`) and `z = e^{jω0}` (`j` is `Complex.I`): `z ≠ -1` and `(1/K)·(1 - z⁻¹)/(1 + z⁻¹) = j`; so, when `a0 ≠ 0`, `zTransfer_real (bilinear_real s K) z = H(j)`, and `zTransfer_real (bilinear1_real s K) z = (n1·j + n0)/(d1·j + d0)`. |
| (the bilinear transform, exact arithmetic) | `biquad.bilinear_real_stable`, `biquad.bilinear1_real_stable` | `Biquad/Exact.lean` | For `K > 0` and `d2, d1, d0 > 0`: `\|a2\| < 1` and `\|a1\| < 1 + a2` for `bilinear_real s K`. For `K > 0` and `d1, d0 > 0`: `\|a1\| < 1` for `bilinear1_real s K` (its one pole, `-a1`, is inside the unit circle). For distinct real poles the first two inequalities put both poles inside the unit circle (`biquad.realPoles_lt_one_iff`); for complex poles that is a standard result, not proved in Lean. |
| `biquad::CoeffsF64::band_pass` | `biquad.CoeffsF64.band_pass_eq`, `biquad.CoeffsF64.band_pass_num` | `Biquad/CookbookF64.lean` | Never fails, and returns exactly, with `w0 = 2 * core.f64.consts.PI * center_hz / sample_rate_hz` (left to right), `alpha = libm.sinModel_f64 w0 / (2 * q)` and `a0 = 1 + alpha`: `b0 = alpha / a0`, `b1 = 0`, `b2 = -b0`, `a1 = (-2 * libm.cosModel_f64 w0) / a0`, `a2 = (1 - alpha) / a0`; each operation in binary64, in that order and grouping. So `b1 = 0` (`+0`) and `b2 = -b0` as Lean floats, for all arguments. `libm.sinModel_f64` and `libm.cosModel_f64` are unknown functions standing for libm's `sin` and `cos`. |
| `biquad::CoeffsF32::band_pass` | `biquad.CoeffsF32.band_pass_eq`, `biquad.CoeffsF32.band_pass_num` | `Biquad/CookbookF32.lean` | The same in binary32, with `libm.sinModel_f32` and `libm.cosModel_f32` (libm's `sinf` and `cosf`) and `core.f32.consts.PI`. |
| (the band-pass, exact arithmetic) | `biquad.bandPass_real_eq_bilinear`, `biquad.bandPass_real_center`, `biquad.bandPass_real_axis`, `biquad.bandPass_real_norm_le_one`, `biquad.bandPass_real_dc`, `biquad.bandPass_real_nyquist`, `biquad.bandPass_real_stable` (and the helper `biquad.cookbookAlpha_real_pos`: `α > 0`) | `Biquad/CookbookExact.lean` | The formula on real numbers, `bandPass_real ω0 q`, with `α = sin(ω0)/(2q)` (`cookbookAlpha_real`), for `0 < ω0 < π` and `q > 0`; `G(z)` is its `zTransfer_real`. The coefficients equal those of `bilinear_real` of `(s/q)/(s² + s/q + 1)` (`analog.cookbook.bandPassPeak_real q`) with `K = tan(ω0/2)`. `G(e^{jω0}) = 1`. For every real `ω`, `G(e^{jω}) = j·α·sin ω/((cos ω - cos ω0) + j·α·sin ω)` and `\|G(e^{jω})\| ≤ 1`. `G(1) = 0` and `G(-1) = 0`, with nonzero denominators there. `\|a2\| < 1` and `\|a1\| < 1 + a2`. |
| `biquad::CoeffsF64::matched_low_pass`, `matched_high_pass`, `matched_band_pass`, `matched_peak` | `biquad.CoeffsF64.matched_low_pass_eq`, `matched_high_pass_eq`, `matched_band_pass_eq`, `matched_peak_eq` (and, for the private helpers, `biquad.matched.keep_stable_eq`, `poles_eq`, `phis_eq`, `excess_eq`, `one_minus_e_squared_eq`, `real_part_eq`, `band_squares_eq`, `low_pass_square_eq`) | `Biquad/MatchedF64.lean` | Never fail, and return exactly `matchedLowPass_f64`, `matchedHighPass_f64`, `matchedBandPass_f64` and `matchedPeak_f64`, each operation in binary64 in the Rust code's order. With `w0 = 2 * core.f64.consts.PI * freq_hz / sample_rate_hz` (`matchedW0_f64`), `zeta = 1 / (2 * q)`, `e = exp(-zeta * w0)`, `p = exp(-2 * zeta * w0)`, `d = -expm1(-2 * zeta * w0)`, `s0 = n * n + 4 * e * (u * u)` for `n = expm1(-zeta * w0)` and `u = sin(0.5 * (sqrt(1 - zeta * zeta) * w0))` if `zeta ≤ 1` and `s0 = expm1(-w0 / rho) * expm1(-rho * w0)` for `rho = zeta + sqrt(zeta * zeta - 1)` if not (`matchedS0_f64`), `a2` is `1 - 0.5 * EPSILON` if `p ≥ 1`, `0` if `p < 0`, and `p` if not (`matchedA2_f64`), `a1` is `s0 - (1 + p)` replaced by `-l` if below `-l` and by `l` if above `l`, for `l = 1 + a2 - EPSILON` (`matchedA1_f64`; `EPSILON = 2⁻⁵²`), `s = sin(0.5 * w0)`, `phi1 = s * s`, `c = cos(0.5 * w0)`, `phi0 = c * c`, `m = n * n`, `D = m - 4 * e * (sin(0.5 * (k * w0)) * sin(0.5 * (zeta * zeta / k * w0)))` for `k = 1 + sqrt(1 - zeta * zeta)` if `zeta ≤ 1` and `D = s0 - 4 * e * phi1` if not (`matchedExcess_f64`), and `r = D - 2 * m * phi1`: the low-pass has `t = 2 * q * d * s`, `B1 = (phi0 * ((t - s0) * (t + s0)) + q * r * (q * r)) / phi1`, replaced by `0` if below 0, `b0 = 0.5 * ((1 + a1 + a2) + sqrt(B1))`, `b1 = (1 + a1 + a2) - b0`, `b2 = 0`; the high-pass `P = r * r + 4 * (d * d) * (phi0 * phi1)`, `b0 = q * sqrt(P) / (4 * phi1)`, `b1 = -2 * b0`, `b2 = b0`; the band-pass, with `delta = D / (2 * phi1)`, replaced by `0` if below 0 and by `m` if above `m`, and `g = m - delta`, `B1 = 4 * g * (phi0 * (m + delta + 4 * e) + phi1 * g)`, `B2 = delta * (delta + 4 * e)`, `b1 = -0.5 * sqrt(B1)`, `b0 = 0.5 * (sqrt(B2 + b1 * b1) - b1)`, `b2 = -b0 - b1`; the peaking EQ, with `G = pow(10, gain_db / 20)`, `zeta = 1 / (2 * sqrt(G) * q)`, `h = s0 / (2 * phi1)`, `k = 2 * phi0 * h`, and `C1 = G * G * B1` and `C2 = G * G * B2` for the band-pass's `B1` and `B2` at that `zeta`, has `r1 = sqrt(C1 + k * k)`, `W = 0.5 * (s0 + r1)`, `V = 0.5 * (C1 / (r1 + k))`, `b0 = 0.5 * (W + sqrt(V * (W + h) + C2))`, `b1 = 0.5 * (s0 - r1)`, `b2 = -(C2 - h * h) / (4 * b0)`. `exp`, `expm1`, `sin`, `cos`, `sqrt` and `pow` stand for the unknown functions `libm.expModel_f64` and so on. |
| `biquad::CoeffsF64::matched_low_pass_simple`, `matched_high_pass_simple`, `matched_band_pass_simple` | `biquad.CoeffsF64.matched_low_pass_simple_eq`, `matched_high_pass_simple_eq`, `matched_band_pass_simple_eq` (and `biquad.matched.nyquist_root_eq`) | `Biquad/MatchedF64.lean` | Never fail, and return exactly `matchedLowPassSimple_f64`, `matchedHighPassSimple_f64` and `matchedBandPassSimple_f64`: with `w0`, `a1` and `a2` as in the row above, `f0 = w0 / PI` and `D = sqrt((1 - f0 * f0) * (1 - f0 * f0) + f0 * f0 / (q * q))`, the low-pass has `r0 = 1 + a1 + a2`, `r1 = (1 - a1 + a2) * (f0 * f0) / D`, `b0 = 0.5 * (r0 + r1)`, `b1 = r0 - b0`, `b2 = 0`; the high-pass `b0 = 0.25 * ((1 - a1 + a2) / D)`, `b1 = -2 * b0`, `b2 = b0`; the band-pass `r0 = (1 + a1 + a2) / (PI * f0 * q)`, `r1 = (1 - a1 + a2) * (f0 / q) / D`, `b1 = -0.5 * r1`, `b0 = 0.5 * (r0 - b1)`, `b2 = -b0 - b1`; each operation in binary64, in that order and grouping. |
| `biquad::CoeffsF32::matched_low_pass` … `matched_band_pass_simple` | `biquad.CoeffsF32.matched_low_pass_eq` … `biquad.CoeffsF32.matched_band_pass_simple_eq` (and `biquad.matched.keep_stable_f32_eq`, `biquad.matched.round_f32_eq`) | `Biquad/MatchedF32.lean` | The same seven facts: never fail, and return exactly the binary64 formula of the two rows above at the arguments converted to binary64, with each of the five coefficients then converted to binary32, and then `a1` and `a2` limited as in the row for `matched_low_pass`, in binary32 with binary32's `EPSILON = 2⁻²³` (`matchedRound_f32`). The conversions are Aeneas's `Float32.castToFloat` and `Float.castToFloat32`, its models of Rust's `as f64` and `as f32`. |
| `biquad::CoeffsF64::matched_low_pass` … `matched_band_pass_simple` and the `f32` ones | `biquad.CoeffsF64.matched_low_pass_stable` … `biquad.CoeffsF64.matched_band_pass_simple_stable` and the `CoeffsF32` ones (and `biquad.matched.keep_stable_stable`, `biquad.matched.keep_stable_f32_stable`, `biquad.matched_limit_real`, `biquad.matchedPoles_f64_stable`, `biquad.matchedRound_f32_stable`; the `_f64` and `_f32` versions of `biquad.matched_top_f64`, `biquad.matchedKeepA2_f64_mem`, `biquad.matched_clamp_f64_mem`, `biquad.matchedKeep_f64_mem`) | `Biquad/MatchedStableF64.lean`, `Biquad/MatchedStableF32.lean`, `Biquad/MatchedStable.lean` | **The stored coefficients are stable.** For all arguments, if neither the returned `a1` nor the returned `a2` is NaN, both are finite and, as real numbers, `\|a2\| < 1` and `\|a1\| < 1 + a2`. Nothing is assumed about libm's functions beyond the models above. |
| (the matched designs as computed, exact arithmetic) | `biquad.matchedLowPassCode_real_eq`, `biquad.matchedHighPassCode_real_eq`, `biquad.matchedBandPassCode_real_eq`, `biquad.matchedPeakCode_real_eq`, `biquad.matchedS0_real_eq`, `biquad.matchedA1Code_real_eq`, `biquad.matchedA1Code_real_close` (and the helpers `biquad.matchedD_real_eq`, `biquad.matchedA2Code_real_eq`, `biquad.phi0_real_eq_code`, `biquad.matchedExcessCode_real_eq`, `biquad.matchedM_real_eq_code`, `biquad.matchedRCode_real_eq`, `biquad.matchedP_real_eq`, `biquad.matchedDeltaCode_real_eq`, `biquad.matchedLowPassB1Code_real_eq`) | `Biquad/MatchedExact.lean` | The code's expressions of the first row on matched designs above, on real numbers (`expm1(x)` as `e^x - 1`), limits included, are Vicanek's formulas, which the other exact rows are about. `s0 = 1 + a1 + a2` with the `a1` and `a2` of eq. (12), for every real `ω0` and `ζ`. For `ω0 > 0` and `ζ > 0`, the code's `a2` is that `a2`, and its `a1` is within `2⁻⁵²` of that `a1`, and equal to it when `1 + a1 + a2 ≥ 2⁻⁵²` and `1 - a1 + a2 ≥ 2⁻⁵²` (`matchedMargin_real`); so the simpler fits have the same poles too. With that margin, the high-pass has the same five coefficients for `ω0 > 0` and `q > 0`, the low-pass and the band-pass for `0 < ω0 < π` and `q > 0`, and the peaking EQ for `0 < ω0 < π`, `q > 0` and `G > 0`. For `0 < ω0 < π` and `ζ > 0` the limits on `delta`, and for `q > 0` the one on the low-pass's `B1`, change nothing. |
| (the matched designs' square roots, exact arithmetic) | `biquad.matchedLowPassB1_real_nonneg`, `biquad.matchedBandPass_real_nonneg`, `biquad.matchedPeak_real_nonneg` (and the helpers in `Biquad/MatchedRoots.lean`: `biquad.matched_nonneg_of_ode`, `biquad.matchedC_real_ode`, `biquad.matched_kernel`, `biquad.matchedGap_real_nonneg`, `biquad.matched_cosh_mul_cos_le`, `biquad.matched_factor_le`, `biquad.matched_sin_mul_le`, `biquad.matched_lowPass_real_le`; in `MatchedExact.lean`: `biquad.matched_real_poles_scaled`, `biquad.cos_eq_phi1_real`, `biquad.matchedExcess_real_eq`, `biquad.matchedDelta_real_mem`, `biquad.matchedBeta_real_eq`, `biquad.matchedBeta_real_eq_poles`, `biquad.matchedBeta_real_nonneg`, `biquad.matchedPeakZeta_real_pos`, `biquad.matchedPeakB_real_eq`) | `Biquad/MatchedExact.lean` | For `0 < ω0 < π`, `q > 0` and `G > 0`: `B1 ≥ 0` for the low-pass; `B1 ≥ 0` and `B2 ≥ 0` for the band-pass; `B1 ≥ 0` and `W² + B2 ≥ 0` for the peaking EQ. The low-pass's follows from Euler's product for the sine, factor by factor, and the others from `cosh(ζω0) - 1 + cos ω0 - c ≥ 0` and `c ≥ cosh(ζω0)·cos ω0` (`c = cos(√(1 - ζ²)·ω0)` if `ζ ≤ 1` and `cosh(√(ζ² - 1)·ω0)` if not). |
| (biquad magnitude, exact arithmetic) | `biquad.norm_zTransfer_real_sq`, `biquad.phiForm_real_den_pos` (and the helpers `biquad.normSq_poly_eq_phiForm`, `biquad.phi1_real_pos`, `biquad.norm_zTransfer_real_sq_of`, `biquad.hasDerivAt_phi1_real`, `biquad.hasDerivAt_phiForm_real`, `biquad.hasDerivAt_norm_zTransfer_real_sq`, `biquad.zTransfer_real_one`, `biquad.zTransfer_real_neg_one`) | `Biquad/MatchedExact.lean` | For any real coefficients and every real `ω`, with `φ1 = sin²(ω/2)`, `φ0 = 1 - φ1` and `φ2 = 4·φ0·φ1`: `\|H(e^{jω})\|² = ((b0 + b1 + b2)²·φ0 + (b0 - b1 + b2)²·φ1 - 4·b0·b2·φ2)/((1 + a1 + a2)²·φ0 + (1 - a1 + a2)²·φ1 - 4·a2·φ2)`, with `H` the `zTransfer_real` (where the denominator is 0, Lean's division makes both sides 0). For `\|a2\| < 1` and `\|a1\| < 1 + a2` that denominator is positive. |
| (the matched designs' poles, exact arithmetic) | `biquad.matched_real_stable`, `biquad.matched_real_poles_complex`, `biquad.matched_real_poles_real` (and `biquad.matched_real_stable_q`, the first with `ζ = 1/(2q)`) | `Biquad/MatchedExact.lean` | For the exact `a1` and `a2` (`matchedA1_real ω0 ζ`, `matchedA2_real ω0 ζ`): `\|a2\| < 1` and `\|a1\| < 1 + a2` for `ω0 > 0` and `ζ > 0`. For `ζ ≤ 1`, `1 + a1·v + a2·v² = (1 - p·v)(1 - p'·v)` for every complex `v`, with `p, p' = e^{(-ζ ± j√(1 - ζ²))·ω0}`; for `ζ > 1`, `a1 = -(p + p')` and `a2 = p·p'` with `p, p' = e^{(-ζ ± √(ζ² - 1))·ω0}`, both positive, and below 1 when `ω0 > 0`. |
| (the numerator of eq. (29), exact arithmetic) | `biquad.matchedNum_real_inverts`, `biquad.matchedNum_real_minPhase_iff` (and `biquad.matchedB2_real_eq`) | `Biquad/MatchedExact.lean` | With `W = (√B0 + √B1)/2`, `b0 = (W + √(W² + B2))/2`, `b1 = (√B0 - √B1)/2` and `b2 = -B2/(4·b0)`: for `B0, B1 ≥ 0` and `W² + B2 ≥ 0`, `b0 + b1 + b2 = √B0`, `(b0 + b1 + b2)² = B0`, `(b0 - b1 + b2)² = B1` and `-4·b0·b2 = B2` (when `b0 = 0`, with Lean's `0/0 = 0`). For `W² + B2 ≥ 0`: `b0 > \|b2\|` and `b0 + b2 > \|b1\|` hold exactly when `B0`, `B1` and `W² + B2` are positive. |
| (the matched designs, exact arithmetic) | `biquad.matchedLowPass_real_dc`, `biquad.matchedLowPass_real_cutoff`, `biquad.matchedHighPass_real_dc`, `biquad.matchedHighPass_real_cutoff`, `biquad.matchedBandPass_real_dc`, `biquad.matchedBandPass_real_center`, `biquad.matchedPeak_real_match`, `biquad.matchedPeak_real_flat` | `Biquad/MatchedExact.lean` | The formulas on real numbers (`matchedLowPass_real ω0 q` and so on), for `ω0 > 0` and `q > 0`. Low-pass: `H(1) = 1`; `\|H(e^{jω0})\| = q` when also `ω0 < π`. High-pass: the numerator is `b0·(1 - z⁻¹)²` and the denominator at `z = 1` is not 0; for `ω0 < π`, `P > 0` and `\|H(e^{jω0})\| = q`. Band-pass: `H(1) = 0`, with a nonzero denominator; for `ω0 < π`, `\|H(e^{jω0})\| = 1` and `\|H(e^{jω})\|²` has derivative 0 at `ω0`. Peaking EQ, for `ω0 < π` and `G > 0`: `H(1) = 1`, `\|H(e^{jω0})\| = G`, and `\|H(e^{jω})\|²` has derivative 0 at `ω0`; for `G = 1` and `ω0 < π`, with no further condition, `b0 = 1`, `b1 = a1` and `b2 = a2`. The analog prototypes have these magnitudes at `s = j` (`analog.cookbook.lowPass_real_norm_at_j` and the ones beside it). |
| (the simpler fits, exact arithmetic) | `biquad.matchedLowPassSimple_real_match`, `biquad.matchedHighPassSimple_real_match`, `biquad.matchedBandPassSimple_real_match` (and `biquad.matchedNyquistRoot_real_pos`: `D > 0`) | `Biquad/MatchedExact.lean` | For `ω0 > 0` and `q > 0`. Low-pass: `H(1) = 1`. High-pass: the numerator is `b0·(1 - z⁻¹)²` and the denominator at `z = 1` is not 0. Band-pass: `H(1) = 0`, with a nonzero denominator, and `H(e^{jω})` and the analog prototype at `s = jω/ω0` both have derivative `j/(ω0·q)` in `ω` at 0. Each: `\|H(-1)\|` is the magnitude at `s = jπ/ω0` (Nyquist) of its prototype, `1/(s² + s/q + 1)`, `s²/(s² + s/q + 1)` or `(s/q)/(s² + s/q + 1)` (`analog.cookbook.lowPass_real`, `highPass_real`, `bandPassPeak_real`). |
| `svf::CoeffsF64::new` | `svf.CoeffsF64.new_eq` | `Svf/SpecF64.lean` | Never fails; keeps `g`, `k`, `m_hp`, `m_bp` and `m_lp`, and computes `d` as exactly `1 / (1 + g * (g + k))` in binary64, in that order (`1` is the binary64 number 1). |
| `svf::step_f64` | `svf.step_f64_eq` | `Svf/SpecF64.lean` | Exactly the step `svfStep_f64` in binary64, in the Rust code's order; never fails. With `hp = ((x - (k + g) * s1) - s2) * d`, `bp = g * hp + s1` and `lp = g * bp + s2`, the output is `(m_hp * hp + m_bp * bp) + m_lp * lp` and the new state is `s1 = g * hp + bp`, `s2 = g * bp + lp`. |
| `svf::process_f64` | `svf.process_f64_spec` | `Svf/SpecF64.lean` | Never fails, and its outputs and final state are exactly those of applying `svfStep_f64` to each sample in turn (Lean's `filt_f64`). |
| `svf::CoeffsF32::new`, `step_f32`, `process_f32` | `svf.CoeffsF32.new_eq`, `svf.step_f32_eq`, `svf.process_f32_spec` | `Svf/SpecF32.lean` | The same three facts in binary32 (`svfStep_f32`, `filt_f32`). |
| `svf::CoeffsF64::low_pass`, `high_pass`, `band_pass`, `notch`, `all_pass` | `svf.CoeffsF64.low_pass_eq`, `high_pass_eq`, `band_pass_eq`, `notch_eq`, `all_pass_eq` | `Svf/SpecF64.lean` | Never fails, and returns exactly the coefficients with `g = libm.tanModel_f64 (PI * cutoff_hz / sample_rate_hz)` (`PI` is `core.f64.consts.PI`, Rust's binary64 constant for π, bits `0x400921FB54442D18`; multiplication first), `k = 1 / q`, `d = 1 / (1 + g * (g + k))` and the mix `(m_hp, m_bp, m_lp)` `(0, 0, 1)`, `(1, 0, 0)`, `(0, k, 0)`, `(1, 0, 1)` and `(1, -k, 1)` respectively, each operation in binary64 in that order. `libm.tanModel_f64` is an unknown function standing for libm's `tan` (see below). That these are low-pass, high-pass, band-pass, notch and all-pass responses is not proved. |
| `svf::CoeffsF64::bell` | `svf.CoeffsF64.bell_eq` | `Svf/SpecF64.lean` | Never fails, and returns exactly the coefficients with `A = libm.powModel_f64 10 (gain_db / 40)`, `g` as above, `k = 1 / (q * A)`, `d = 1 / (1 + g * (g + k))` and the mix `(1, k * A * A, 1)`, each operation in binary64 in that order. That this is a bell (peak) response is not proved. |
| `svf::CoeffsF64::low_shelf`, `high_shelf` | `svf.CoeffsF64.low_shelf_eq`, `high_shelf_eq` | `Svf/SpecF64.lean` | Never fails, and returns exactly the coefficients with `A = libm.powModel_f64 10 (gain_db / 40)`, `g = libm.tanModel_f64 (PI * cutoff_hz / sample_rate_hz) / libm.sqrtModel_f64 A` (low shelf) or `… * libm.sqrtModel_f64 A` (high shelf), `k = 1 / q`, `d = 1 / (1 + g * (g + k))` and the mix `(1, k * A, A * A)` (low shelf) or `(A * A, k * A, 1)` (high shelf), each operation in binary64 in that order. That these are shelving responses is not proved. |
| `svf::CoeffsF32::low_pass` … `high_shelf` | `svf.CoeffsF32.low_pass_eq` … `high_shelf_eq` | `Svf/SpecF32.lean` | The same eight facts in binary32, with `core.f32.consts.PI` and the unknown functions `libm.tanModel_f32`, `libm.powModel_f32` and `libm.sqrtModel_f32` standing for libm's `tanf`, `powf` and `sqrtf`. |
| `svf::CoeffsF64::design`, `CoeffsF32::design` | `svf.CoeffsF64.design_eq`, `svf.CoeffsF32.design_eq` | `Svf/SpecF64.lean`, `Svf/SpecF32.lean` | Exactly the design function the `Shape` names, with the same arguments, `gain_db` ignored for the five shapes whose design function does not take it. |
| (the SVF, exact arithmetic) | `svf.svfStep_real_linear` | `Svf/Block.lean` | For any real `g`, `k`, `d` and mix, one step of `svf.svfStep_real` (the Rust step's operations, in the same order, in exact arithmetic) is linear: the new state is `A·s + b·x` and the output `cOut·s + dx·x`, with `A`, `b`, `cOut` and `dx` listed below the table. It does not use `d = 1/(1 + g·(g + k))`. |
| `svf::step_f64` | `svf.svfStep_f64_localErr` | `Svf/BlockF64.lean` | When the coefficients, state and input are finite and none of the step's sixteen intermediate results overflows (`StepFinite_f64`), with both state values at most `Sb` and the input at most `M` in size: the output is within `Ly` of the exact step's from the same state (`svf.svfStep_real`), and the distances of the two new state values from the exact step's add up to at most `Ls` (`Ly`, `Ls` listed below the table), all on the exact values of the stored floats. |
| `svf::process_f64` | `svf.process_f64_block_error` (and `filt_f64_block_error`, the same about `filt_f64`) | `Svf/BlockF64.lean` | **Whole-block error.** Given an `svf.Contraction` for the real values of the stored coefficients (`svf.realCoeffs_f64`), finite coefficients and starting state, no overflow (`NoOverflow_f64`), every input at most `M` in size with `M ≥ 0`, and a number `Sb ≥ 0` with `cInf·(R + Ê) ≤ Sb`: never fails; each output sample is within `outGain·cInf·Ê + Ly` of the corresponding output of `svf.filt_real` run on the real values of the stored inputs from the real value of the stored starting state (`svf.realState_f64`); each final state value is within `cInf·Ê` of the exact one; for a block of any length. `outGain`, `R`, `Ê` and `Ly` are listed below the table. |
| `svf::step_f64` | `svf.stepFinite_f64` | `Svf/BlockF64.lean` | When the coefficients, both state values and the input are finite, both state values are at most `Sb` and the input at most `M` in size, and `V` (listed below the table) is at most the largest finite binary64 value: none of the step's sixteen operations overflows (`StepFinite_f64`). |
| `svf::process_f64` | `svf.noOverflow_f64_of_inputs` | `Svf/BlockF64.lean` | Given an `svf.Contraction` for the real values of the stored coefficients, finite coefficients, any numbers `Sb`, `M`, `R`, `Ê` with `ρ·R + K·G·M ≤ R`, `ρ·Ê + K·Ls ≤ Ê`, `cInf·(R + Ê) ≤ Sb` and `V` at most the largest finite binary64 value, a starting state with both values finite, a real pair `r` with `N(r) ≤ R` and `N(S − r) ≤ Ê` where `S` is the starting state's real value, and every input finite and at most `M` in size: no step overflows (`NoOverflow_f64`). |
| `svf::process_f64` | `svf.process_f64_block_error_of_inputs` (and `filt_f64_block_error_of_inputs`) | `Svf/BlockF64.lean` | **Whole-block error, with conditions on the inputs only.** As `svf.process_f64_block_error`, but with every input finite and `V` at most the largest finite binary64 value (about 1.8 × 10³⁰⁸) in place of the no-overflow condition: no step overflows (`NoOverflow_f64`), and the conclusion of `svf.process_f64_block_error` holds. |
| `svf::step_f32`, `process_f32` | `svf.svfStep_f32_localErr`, `svf.process_f32_block_error` (and `filt_f32_block_error`), `svf.stepFinite_f32`, `svf.noOverflow_f32_of_inputs`, `svf.process_f32_block_error_of_inputs` (and `filt_f32_block_error_of_inputs`) | `Svf/BlockF32.lean` | The same five in binary32 (largest finite value about 3.4 × 10³⁸). |
| (the SVF and the biquad, exact arithmetic) | `svf.toBiquadCoords_update`, `svf.poleBiquad_a1`, `svf.poleBiquad_a2` | `Svf/Contraction.lean` | Let `a1 = −(A₁₁ + A₂₂)` and `a2 = A₁₁·A₂₂ − A₁₂·A₂₁` (`svf.poleBiquad`): `a1 = 4g²d + 2gdk − 2` and `a2 = 1 − 2gdk`. The change of coordinates `P(v₁, v₂) = (v₁, −A₂₂·v₁ + A₁₂·v₂)` takes the SVF's state-update map to the biquad's with these `a1`, `a2`: `P(A·v) = T(P·v)` for every pair `v`, with `T(w₁, w₂) = (−a1·w₁ + w₂, −a2·w₁)`. That the SVF has the transfer function of any biquad is not proved. |
| (SVF `Contraction`s from biquad ones) | `svf.ofBiquad` | `Svf/Contraction.lean` | When `A₁₂ = −2gd ≠ 0`: any biquad `Contraction` for `svf.poleBiquad` (for example `biquad.complexPolesContraction`, `realPolesContraction` or `repeatedPoleContraction`, under their conditions on `a1`, `a2`) gives an `svf.Contraction` with the measure `N(P·v)`, the same `ρ`, `cInf' = cInf·(1 + (1 + \|A₂₂\|)/\|A₁₂\|)` and `K' = K·(1 + \|A₂₂\| + \|A₁₂\|)`. The factor `1 + (1 + \|A₂₂\|)/\|A₁₂\|` grows like `1/(g·d)` as `g` shrinks, and the biquad's `cInf` grows too; with `biquad.complexPolesContraction`, `cInf'` grows like about `1/g²` (worked out outside Lean, not proved). |
| (the SVF with complex poles) | `svf.complexPolesContraction`, `svf.complexPoleNorm_update`, `svf.complexPolesContraction_bounds`, `svf.normCoeffs_a2_of_d` | `Svf/Contraction.lean` | An `svf.Contraction` when `d > 0`, `g·k > 0` and `k² < 4·(1/d − g·(g + k))`: it measures `(v₁, v₂)` by the length of `(p·v₁, v₂ + (k/2)·v₁)` with `p = √(1/d − g·(g + k) − k²/4)` (the biquad's `complexPoleNorm` for `a1 = −k`, `a2 = 1/d − g·(g + k)`); the state-update map multiplies every pair's measure by exactly `√(1 − 2gdk)`, and `ρ = √(1 − 2gdk)`, `cInf = (1 + \|k\|/2)/p + 1`, `K = p + \|k\|/2 + 1`. When `d·(1 + g·(g + k)) = 1`, `1/d − g·(g + k) = 1`, so `p² = 1 − k²/4`, whatever `g`. |
| (the SVF with changing coefficients, exact arithmetic) | `svf.svfStep_real_sumSq`, `svf.df1RunVarying_svfStep_real_sumSq_le` | `Svf/Varying.lean` | When `d·(1 + g·(g + k)) = 1`, one step of `svf.svfStep_real` on input 0 changes `s1² + s2²` by exactly `−4·g·k·bp²`, with `bp` the step's band-pass value. So on inputs that are all 0, with one set of coefficients per sample, each satisfying that and `g ≥ 0` and `k ≥ 0`, the final state's `s1² + s2²` is at most the starting state's, however the coefficients change. |
| `svf_smoothed::step_f64`, `process_f64` | `svf_smoothed.step_f64_eq`, `svf_smoothed.process_f64_spec` (and `control_f64_eq`, `design_eq_designOf_f64`) | `SvfSmoothed/SpecF64.lean` | Never fail. One sample is exactly `smoothedStep_f64`: each of the three smoothers takes a step (`linear_smoother.nextValue_f64`); if the countdown is 0, the coefficients become `designOf_f64`, what `svf::CoeffsF64::design` returns for the shape, the three new values and the sample rate, and the countdown becomes `period P`, the control period `P` with 0 read as 1; one is taken off the countdown; and `svf.svfStep_f64` filters the sample. A block gives the final state and outputs of applying it to each sample in turn (`biquad.df1Run`). |
| `svf_smoothed::process_f64` | `svf_smoothed.process_f64_append` | `SvfSmoothed/SpecF64.lean` | **Blocks join.** Two blocks one after the other, the second from the state the first left, give the final state and the outputs (joined) of one call on their concatenation, with the same sample rate and control period. |
| `svf_smoothed::process_f64` | `svf_smoothed.process_f64_varying` (and `df1Run_smoothedStep_f64`) | `SvfSmoothed/SpecF64.lean` | The outputs, and the filter state left, are those of `svf.svfStep_f64` with the coefficients `coeffsAt_f64 fs P f n` at sample `n` (counted from 0) of a run from state `f` at sample rate `fs`; the rest of the state left is that of `controlAt_f64`. Neither depends on the input. |
| `svf_smoothed::process_f64` | `svf_smoothed.redesignsAt_f64_iff`, `svf_smoothed.coeffsAt_f64_of_redesign`, `svf_smoothed.coeffsAt_f64_eq_of_not_redesign` | `SvfSmoothed/SpecF64.lean` | **Redesign schedule.** Sample `n` is a redesign (it finds the countdown at 0) exactly when `n ≥ c` and `n - c` is a multiple of `max P 1`, with `c` the starting countdown. At a redesign the coefficients are `designOf_f64` at the smoothers' values after `n + 1` steps (`linear_smoother.valueAfter_f64`); at any other sample they are those of the sample before, or at sample 0 the starting ones. |
| `svf_smoothed::process_f64` | `svf_smoothed.coeffsAt_f64_landed` | `SvfSmoothed/SpecF64.lean` | **Landing.** Let sample `n₀` be a redesign, each smoother's starting `remaining` at most `n₀ + 1`, and each smoother heading for a target (`linear_smoother.HeadingTo_f64`, above, which `linear_smoother::set_target_f64` ensures). From sample `n₀` on, the coefficients are what `svf::CoeffsF64::design` returns for the shape, the sample rate and the three targets, as Lean `Float`s. |
| `svf_smoothed::process_f64` | `svf_smoothed.process_f64_eq_svf`, `svf_smoothed.process_f64_eq_svf_of_redesign` | `SvfSmoothed/SpecF64.lean` | **The plain filter between redesigns.** On a block no longer than the countdown, the outputs and the filter state left are those of `svf::process_f64` with the stored coefficients, which stay, and the countdown goes down by the block's length. When the countdown is 0, on a block of 1 to `max P 1` samples, they are those of `svf::process_f64` with the coefficients designed at the smoothers' values after one step; these coefficients are left, and the countdown `max P 1` less the block's length. So `svf.process_f64_block_error`, under its conditions, applies to each run by itself. |
| `svf_smoothed::ramp_steps_f64` | `svf_smoothed.ramp_steps_f64_eq`, `svf_smoothed.ramp_steps_f64_le`, `svf_smoothed.ramp_steps_f64_nan` | `SvfSmoothed/SpecF64.lean` | Never fails, and returns exactly `max_steps` if `\|to - from\| * samples_per_unit` in binary64 is NaN, and otherwise the smaller of `max_steps` and `libm.ceilModel_f64` of it (an unknown function standing for libm's `ceil`) converted to `usize`. The result is at most `max_steps` for every argument. |
| `svf_smoothed::step_f32`, `process_f32`, `ramp_steps_f32` | the `_f32` versions of the theorems above | `SvfSmoothed/SpecF32.lean` | The same in binary32, with `libm.ceilModel_f32` standing for libm's `ceilf`. |
| `halfband::upsample_step_f64`, `downsample_step_f64`, `downsample_split_step_f64` | `halfband.upsample_step_f64_spec`, `halfband.downsample_step_f64_spec`, `halfband.downsample_split_step_f64_spec` (and `halfband.cell_count_eq` in `Halfband/Spec.lean`, `halfband.step_cell_f64_spec`, `halfband.run_cells_f64_spec`) | `Halfband/SpecF64.lean` | Never fail, for any slices, and are exactly one pass `halfband.runCells` over the cells, each `t = (s - y1) * a + x1` in binary64 (`cellOut_f64`) with new state `(s, t)`: the first cell on the first path, the second on the second, and so on in turn; the number of cells is the shortest length of `coeffs`, `x1` and `y1`, and the state past it is unchanged. Up: both paths start from `u`, and the outputs are the paths' results `(p0, p1)`. Down: the first path starts from `u1`, the second from `u0`, and the output is `0.5 * (p0 + p1)` (`mix_f64`); the split gives `low = (p0 + p1) * 0.5` and `high = p0 - low` (`mixSplit_f64`). |
| `halfband::upsample_f64`, `downsample_f64`, `downsample_split_f64` | `halfband.upsample_f64_spec`, `halfband.downsample_f64_spec`, `halfband.downsample_split_f64_spec` | `Halfband/SpecF64.lean` | Never fail, for any slices, and are exactly those steps on each sample (or pair of samples) in turn, with the state carried over (`halfband.runBlock`), for the first `min(input.len(), output.len() / 2)` samples up, `min(input.len() / 2, output.len())` pairs down, and `min(input.len() / 2, low.len(), high.len())` pairs in the split; the rest of each output is unchanged. |
| `halfband::downsample_split_step_f64`, `downsample_step_f64` | `halfband.half_mul_comm_f64`, `halfband.mixSplit_f64_fst` | `Halfband/SpecF64.lean` | `0.5 * x = x * 0.5`, bit for bit (a NaN is only known to stay NaN), so the split's low band is the downsampler's output. |
| `halfband::upsample_step_f64`, `downsample_step_f64` | `halfband.upsample_step_f64_const`, `halfband.downsample_step_f64_const` (and `halfband.cellOut_f64_const`, `halfband.mix_f64_const`) | `Halfband/BridgeF64.lean` | **A constant input is kept exactly.** When every entry of `x1` and `y1` equals the same finite `v`, other than `-0.0`, and every coefficient is finite: upsampling `v` gives `(v, v)` and leaves the state unchanged; downsampling the pair `v`, `v` gives `v` and leaves the state unchanged, when `v + v` is finite. |
| `halfband::upsample_f64` | `halfband.upsample_f64_block_error` (and `halfband.cellSeq_f64_error`, `halfband.runBlock_f64_close`; on real numbers, `halfband.cellSeq_real_lipschitz`, `halfband.chain_close` in `Halfband/Block.lean`) | `Halfband/BlockF64.lean` | **Whole-block error.** Under the conditions listed below the table: never fails, and for `n = min(input.len(), output.len() / 2)` and `k < 2·n`, output sample `k` is finite and within `ε₀` (even `k`) or `ε₁` (odd `k`) of sample `k` of the exact upsampler `halfband.upsample_real`. |
| `halfband::downsample_f64` | `halfband.downsample_f64_block_error` (and `halfband.mix_f64_error`) | `Halfband/BlockF64.lean` | **Whole-block error.** Under the conditions listed below the table, and when `M₀ + M₁` is at most the largest finite value: never fails, and for `k < min(input.len() / 2, output.len())`, output sample `k` is finite and within `(ε₀ + ε₁)/2 + u·(1 + u/2)·(M₀ + M₁) + (3/2 + u/2)·η` (`halfband.mixBound`) of sample `k` of the exact downsampler `halfband.downsample_real`. |
| `halfband::upsample_f32` … `downsample_split_f32` | the `_f32` versions of the rows above | `Halfband/SpecF32.lean`, `Halfband/BridgeF32.lean`, `Halfband/BlockF32.lean` | The same in binary32. |
| `halfband::coeff_count_f64`, `attenuation_f64`, `cell_group_delay_f64` | `halfband.coeff_count_f64_eq`, `halfband.attenuation_f64_eq`, `halfband.cell_group_delay_f64_eq` (and `halfband.log_nome_f64_eq`, `halfband.modulus_f64_eq`, `halfband.one_le_countOf_f64`) | `Halfband/DesignF64.lean` | Never fail, and return exactly the operations written in the functions' documentation, each in binary64 (`countOf_f64`, `attenuationOf_f64`, `groupDelayOf_f64`, from the logarithm of the nome `logNome_f64` and the modulus `modulusOf_f64`), with the arithmetic-geometric mean `special.agmVal_f64`, the unknown functions `libm.sinModel_f64`, `powModel_f64`, `sqrtModel_f64`, `ceilModel_f64`, `expModel_f64`, `log10Model_f64` and `cosModel_f64`, and `Float.toUScalar .Usize` for Rust's `as usize`. The count is at least 1. |
| `halfband::design_f64`, `design_for_count_f64` | `halfband.design_f64_spec`, `halfband.design_for_count_f64_spec` (and `halfband.coeff_f64_eq`, `halfband.agm_table_f64_spec`, `halfband.tableSteps_f64_le`, `halfband.descend_f64_eq`) | `Halfband/DesignF64.lean` | Never fail, for any arguments (in particular every array index is in bounds). `design_f64` returns the count of `coeff_count_f64` and writes coefficient `i`, `coeffOut_f64 tb n i` with `n = 2 * count + 1` (as computed in binary64), for each `i < min(count, coeffs.len())`; the rest of `coeffs` is unchanged. `design_for_count_f64` does the same with `count = coeffs.len()`. The arithmetic-geometric mean stops after `N = tableSteps_f64` steps, the first `n` with `n ≥ 16` or `aₙ - bₙ ≤ EPSILON * aₙ` (so `N ≤ 16`). |
| (the half-band filters, exact arithmetic) | `halfband.cell_real_transfer`, `halfband.mk_cellSeq_real`, `halfband.norm_allpass_real`, `halfband.pole_real_norm_lt_one` | `Halfband/Exact.lean` | For a real coefficient `a`: a cell with input `s·v⁻ⁿ` at every past time `n` has output `s·v⁻ⁿ` times `(a + v)/(1 + a·v)`, for complex `v` with `1 + a·v ≠ 0`; from a zero state it multiplies its input, as a formal power series in `X`, by `(a + X)/(1 + a·X)`; `\|(a + v)/(1 + a·v)\| = 1` when `\|v\| = 1` and `1 + a·v ≠ 0`; when `\|a\| < 1`, every `z` with `1 + a·z⁻² = 0` has `\|z\| < 1`. |
| (the same) | `halfband.upsample_real_polyphase`, `halfband.downsample_real_polyphase`, `halfband.downsample_split_real_polyphase`, `halfband.round_trip_real` (and `halfband.runBlock_getElem?` in `Halfband/Basic.lean`, `halfband.mk_chainSeq_real`) | `Halfband/Exact.lean` | **Polyphase identities**, for any real coefficients, from a zero state, with signals as formal power series in `X` (for `z⁻¹`), `A0(X) = P0(X²)` and `A1(X) = X·P1(X²)`, `P0` and `P1` the products of `(a + X)/(1 + a·X)` over the coefficients of even and of odd index: the upsampler's output is `(A0 + A1)` times the input with a zero put after each sample; output `m` of the downsampler is coefficient `2·m + 1` of `½·(A0 + A1)` times the input, and of the high band of `½·(A0 - A1)` times the input; downsampling with the split what the upsampler gives, with the same coefficients, is the input times the product of `(a + X)/(1 + a·X)` over every coefficient, with a high band of zeros. |
| (the same) | `halfband.power_complementary_real`, `halfband.transfer_real_dc`, `halfband.transfer_real_nyquist`, `halfband.normSq_transfer_real_quarter` (and `halfband.norm_pathTransfer_real`) | `Halfband/Exact.lean` | With `A0(z) = Π (a_k + z⁻²)/(1 + a_k·z⁻²)` over even `k`, `A1(z)` the same over odd `k` times `z⁻¹`, and `H = ½·(A0 + A1)`: `\|H(z)\|² + \|½·(A0(z) - A1(z))\|² = 1` when `\|z\| = 1` and no `1 + a_k·z⁻²` is 0; `H(1) = 1` and `H(-1) = 0` when no `a_k` is `-1`; `\|H(j)\|² = ½` when no `a_k` is `1`. |
| (the half-band designer, exact arithmetic) | `halfband.coeff_real_mem_Ioo`, `halfband.coeff_real_strictMonoOn`, `halfband.design_real_pole_norm_lt_one` (and `halfband.cot_real_eq_inv_tan`, `halfband.cot_real_eq_tan`) | `Halfband/DesignExact.lean` | For `0 < tb < 1/2`, any number `N` of steps of the arithmetic-geometric mean and any order `n`: the designer's formula on real numbers, `coeff_real tb N n c`, lies in `(0, 1)` for `1 ≤ c < n/2` and increases with `c`; so for every count, each `z` with `1 + a·z⁻² = 0` for a coefficient `a` has `\|z\| < 1`. The code's two forms of the cotangent are equal. |
| (the same) | `halfband.logNome_real_eq_hiir`, `halfband.logNome_real_neg`, `halfband.modulusLogNome_real_landen` (and `halfband.hiirModulus_real_eq`, `halfband.hiirModulus_real_mem_Ioo`, `halfband.sqrt_one_sub_hiirModulus_real_sq`) | `Halfband/DesignExact.lean` | With `M` the arithmetic-geometric mean `special.agm_real` and `ℓ(k) = -π·M(1, √(1 − k²))/M(1, k)`: for `0 < tb < 1/2`, `-2π·M(1, sin(π·tb))/M(1, sin(π·(1/2 − tb)))` is `ℓ(k)` for HIIR's modulus `k = tan²((1 − 2·tb)·π/4)`, and is negative; that `k` is `(1 − s)/(1 + s)` with `s = sin(π·tb)`, lies in `(0, 1)`, and has `√(1 − k²) = 2·√s/(1 + s)`. For `0 < k < 1`, `ℓ(2·√k/(1 + k)) = ℓ(k)/2`, the step that `attenuation_f64` uses. |
| (the same) | `halfband.descend_real_landen`, `halfband.coeffOf_real_eq` | `Halfband/DesignExact.lean` | For `a, b, s > 0`, real `c` and `d ≥ 0`, with `k₁ = (a − b)/(a + b)`, `s² + c² = 1` and `k₁²·s² + d² = 1`: the step `t·√((t² + b'²)/(t² + a'²))`, with `a' = (a + b)/2` and `b' = √(a·b)`, takes `a'·c/s` to `a·C/S`, where `S = (1 + k₁)·s/(1 + k₁·s²)` and `C = c·d/(1 + k₁·s²)` (the descending Landen transformation, DLMF eqs. 22.7.2 and 22.7.3). For `s > 0`, `c ≥ 0` and `s² + c² = 1`, `1/(t + √(1 + t²))²` at `t = c/s` is `(1 − c)/(1 + c)`. |
| `delay::process_f64` | `delay.process_f64_ok` | `Delay/SpecF64.lean` | Never fails, for every buffer, position, delay and audio. |
| `delay::process_f64` | `delay.process_f64_empty_buffer` | `Delay/SpecF64.lean` | With an empty buffer: never fails, and returns the buffer, position and audio unchanged. |
| `delay::process_f64` | `delay.process_f64_length` | `Delay/SpecF64.lean` | For any buffer (empty or not), position and delay, the output has as many samples as the input. |
| `delay::process_f64` | `delay.process_f64_spec` | `Delay/SpecF64.lean` | For a buffer of length `L > 0`, any position `p`, any delay `delay_samples` and `n` input samples, with `d = min(delay_samples, L - 1)` and the history `H = buffer.rotate p ++ audio` (Mathlib's `List.rotate`: the buffer read oldest first from index `p mod L`, then the input): never fails; the output has `n` samples, and for each `j < n` output sample `j` is element `L + j - d` of `H`; the new buffer has length `L`; the new position is `(p + n) mod L`; and the new buffer read oldest first from the new position (`buffer'.rotate p'`) is `H` without its first `n` elements, that is, its last `L` elements. |
| `delay::process_f64` | `delay.process_f64_spec_of_lt` | `Delay/SpecF64.lean` | The same, when `delay_samples < L`, with `d = delay_samples`. |
| `delay::process_f64` | `delay.process_f64_getElem` | `Delay/SpecF64.lean` | For a buffer of length `L > 0`, with `p`, `n`, `d` and `H` as in `process_f64_spec`: never fails; the output has `n` samples, and for each `j < n` output sample `j` equals `H[L + j - d]` (Lean's `getElem`, with both indices proved in range in the statement). |
| `delay::process_f64` | `delay.process_f64_zero_prefix` | `Delay/SpecF64.lean` | For a buffer of length `L > 0` whose elements are all the float `0`, any position, any `delay_samples` and `n` input samples, with `d = min(delay_samples, L - 1)`: never fails, and output sample `j` is `0` for every `j < min(d, n)`. |
| `delay::process_f64` | `delay.process_f64_append` | `Delay/SpecF64.lean` | For any buffer (empty or not), position and `delay_samples` (the same in every call), and input `audio` equal to `audio₁` followed by `audio₂`: a call on `audio₁`, a call on `audio₂` with the buffer and position the first call returned, and one call on `audio` from the starting buffer and position all never fail; the two calls end with the same buffer and position as the one call, and their output samples, joined, are its output samples. |
| `delay::process_f64` | `delay.process_f64_state_indep` | `Delay/SpecF64.lean` | For any buffer (empty or not), position and audio, and any two delays `d₁` and `d₂`: a call with `d₁` and a call with `d₂`, from the same buffer, position and audio, both never fail and return the same new buffer and the same new position; only their output samples may differ. |
| `delay::process_f32` | `delay.process_f32_ok`, `delay.process_f32_empty_buffer`, `delay.process_f32_length`, `delay.process_f32_spec`, `delay.process_f32_spec_of_lt`, `delay.process_f32_getElem`, `delay.process_f32_zero_prefix`, `delay.process_f32_append`, `delay.process_f32_state_indep` | `Delay/SpecF32.lean` | The same nine facts for `f32` samples. |
| `delay::read_f64` | `delay.read_f64_ok`, `delay.read_f64_empty_buffer` | `Delay/SpecF64.lean` | Never fails, for every buffer, position and delay; with an empty buffer it returns `0`. |
| `delay::read_f64` | `delay.read_f64_spec` | `Delay/SpecF64.lean` | For a buffer of length `L > 0`, any position `p` and any `delay_samples`, with `d = min(delay_samples, L - 1)`: never fails, and returns element `(p + L - d) mod L` of the buffer (`buffer[(p + L - d) mod L]? = some y`). It returns only the sample: the buffer and position are not changed. |
| `delay::read_f64` | `delay.read_f64_rotate` | `Delay/SpecF64.lean` | The same, when `d ≥ 1`: the result is element `L - d` of `buffer.rotate p`, the buffer read oldest first from index `p mod L`. When `p` is where the next write goes, that is the sample written `d` writes ago (worked out outside Lean, not proved: it also needs `write_f64_rotate` and at least `d` earlier writes). |
| `delay::write_f64` | `delay.write_f64_ok`, `delay.write_f64_empty_buffer` | `Delay/SpecF64.lean` | Never fails, for every buffer, position and sample; with an empty buffer it returns the buffer and position unchanged. |
| `delay::write_f64` | `delay.write_f64_spec`, `delay.write_f64_rotate` | `Delay/SpecF64.lean` | For a buffer of length `L > 0`, any position `p` and sample `x`: never fails; the new buffer is the old one with element `p mod L` replaced by `x` (`List.set`), and the new position is `(p + 1) mod L`; the new buffer has length `L`, and read oldest first from the new position it is `buffer.rotate p ++ [x]` without its first element. |
| `delay::read_f64`, `write_f64` | `delay.write_f64_eq_process_state`, `delay.read_write_f64_eq_process` | `Delay/SpecF64.lean` | With `audio` the one-sample block `[x]`: for any buffer (empty or not), position and delay, `write_f64` of `x` and `process_f64` on `audio` both never fail and return the same buffer and the same position. When `d = min(delay_samples, L - 1) ≥ 1`, also `read_f64` at the same position, before the write, never fails, and the output of `process_f64` is `[y]`, `y` being the sample `read_f64` returned. (With `d = 0` they differ: `process_f64` returns `x` itself and `read_f64` the sample that `x` overwrites; worked out outside Lean from `process_f64_spec`, `read_f64_spec` and `write_f64_spec`, not proved as a theorem.) |
| `delay::read_f32`, `write_f32` | `delay.read_f32_ok`, `delay.read_f32_empty_buffer`, `delay.read_f32_spec`, `delay.read_f32_rotate`, `delay.write_f32_ok`, `delay.write_f32_empty_buffer`, `delay.write_f32_spec`, `delay.write_f32_rotate`, `delay.write_f32_eq_process_state`, `delay.read_write_f32_eq_process` | `Delay/SpecF32.lean` | The same ten facts for `f32` samples. |
| `delay::read_interp_f64` | `delay.read_interp_f64_short_buffer`, `delay.read_interp_f64_ok` | `Delay/InterpF64.lean` | Never fails, for every buffer, position and delay; with a buffer of fewer than 5 samples it returns `0`. |
| `delay::read_interp_f64` | `delay.read_interp_f64_spec`, `delay.interpPoint_f64_fst_le` | `Delay/InterpF64.lean` | For a buffer of length `L ≥ 5`, with `(n, t) = interpPoint_f64 L delay` (with `whole` the translated `delay as usize`: `(2, 0)` if `whole < 2`, `(L - 3, 1)` if `whole > L - 3`, and `(whole, delay - castNat_f64 whole)` otherwise; `2 ≤ n ≤ L - 3`): never fails, and returns exactly `lagrange4_f64 t xm1 x0 x1 x2`, where `xm1`, `x0`, `x1` and `x2` are the buffer's elements at `(position + L - k) mod L` for `k = n - 1`, `n`, `n + 1` and `n + 2` (the elements `read_f64` returns at those delays, `read_f64_spec`), and `lagrange4_f64` is `((wm1·xm1 + w0·x0) + w1·x1) + w2·x2` with `wm1 = -(t·(t - 1)·(t - 2))/6`, `w0 = (t + 1)·(t - 1)·(t - 2)·0.5`, `w1 = -((t + 1)·t·(t - 2))·0.5` and `w2 = (t + 1)·t·(t - 1)/6`, each operation in binary64 in that order, products left to right. |
| (`d as usize` for a float `d`) | `toUScalar_usize_val_f64`, `toUScalar_usize_val_f32`, `toUScalar_usize_val_inf_f64`, `toUScalar_usize_val_inf_f32`, `toUSize_toNat_eq` | `Cast.lean` | For every finite `d` of value `D`, the translated cast is `min(⌊D⌋₊, USize.size - 1)`: the integer part of `D` (0 when `D < 1`, negative `D` included), capped at the largest `usize`. For `d = +∞` it is `USize.size - 1`, the largest `usize`. `toUSize_toNat_eq` states Lean's conversion of an unpacked float (of either precision). |
| `delay::read_interp_f64` | `delay.read_interp_f64_frac` | `Delay/InterpF64.lean` | For a finite `delay` of value `D` and `5 ≤ L ≤ 2^53`: `t` is finite, with value between 0 and 1; when `D < 2`, `n = 2` and `t` has value 0; when `2 ≤ D < L - 2`, `n = ⌊D⌋₊` and `t` has value exactly `D - n` (the subtraction is exact, by Sterbenz's lemma); when `D ≥ L - 2`, `n = L - 3` and `t` has value 1. |
| `delay::read_interp_f64`, `read_f64` | `delay.read_interp_f64_whole`, `delay.read_interp_f64_whole_eq_read` | `Delay/InterpF64.lean` | **At a whole-number delay.** For `5 ≤ L ≤ 2^53`, a finite `delay` whose value is a whole number `D` with `2 ≤ D ≤ L - 2`, and every sample in the buffer finite: `read_interp_f64` never fails and returns a finite value equal, as a real number, to the buffer's element at `(position + L - D) mod L`; for any `usize` `d` of value `D`, `read_f64` at `d` never fails and returns that element. So the two results have the same value; as floats they can differ only in the sign of a zero (worked out outside Lean, not proved). |
| (the interpolation, exact arithmetic) | `delay.lagrange4_real_abs_le` | `Delay/Interp.lean` | In exact arithmetic, for `0 ≤ t ≤ 1` and four samples at most `M` in size, the formula of `lagrange4_f64` (`delay.lagrange4_real`) is at most `(1 + t - t²)·M ≤ (5/4)·M` in size. A bound on the rounded result is not proved. |
| `delay::read_interp_f32` | `delay.read_interp_f32_short_buffer`, `delay.read_interp_f32_ok`, `delay.read_interp_f32_spec`, `delay.interpPoint_f32_fst_le`, `delay.read_interp_f32_frac`, `delay.read_interp_f32_whole`, `delay.read_interp_f32_whole_eq_read`, `delay.unpack_zero_of_real_eq_zero_f32` | `Delay/InterpF32.lean` | The same facts for `f32` samples, with `delay` still a binary64 number and `lagrange4_f32` in binary32. `interpPoint_f32` is `interpPoint_f64` with `t` converted to binary32 (`delay.castToFloat32_unit`), so for `2 ≤ D < L - 2` the value of `t` is `D - n` rounded once, to binary32. |
| `delay::read_interp_with_input_f64` | `delay.zero_lt_f64_iff`, `delay.zero_lt_f64_iff_real` | `Delay/InterpInputF64.lean` | The code's test `delay > 0.0` (IEEE comparison; `0 < delay` in Lean) holds exactly when `delay` is a positive finite number or `+∞` (its unpacked form is `finite .positive` or `infinity .positive`): it is false for a NaN, for both zeros, for negative numbers and for `-∞`. For a finite `delay`, it holds exactly when the value of `delay` is above 0. |
| `delay::read_interp_with_input_f64` | `delay.read_interp_with_input_f64_short_buffer`, `delay.read_interp_with_input_f64_nonpos`, `delay.read_interp_with_input_f64_zero`, `delay.read_interp_with_input_f64_ok` | `Delay/InterpInputF64.lean` | Never fails, for every buffer, position, delay and input `x`; with a buffer of fewer than 5 samples it returns `0`; with `L ≥ 5`, whenever `0 < delay` is false it returns `x` (equal as Lean floats), whatever `x` and the buffer hold; in particular for a finite `delay` of value at most 0. |
| `delay::read_interp_with_input_f64` | `delay.read_interp_with_input_f64_spec`, `delay.interpPointIn_f64_fst_mem` (with `delay.tapIn_zero`, `delay.tapIn_of_ne_zero` from `Delay/Interp.lean`) | `Delay/InterpInputF64.lean` | For a buffer of length `L ≥ 5` and `0 < delay`, with `(n, t) = interpPointIn_f64 L delay` (with `whole` the translated `delay as usize`: `(L - 3, 1)` if `whole > L - 3`, and otherwise `(n, delay - castNat_f64 n)` with `n` the larger of `whole` and 1; `1 ≤ n ≤ L - 3`): never fails, and returns exactly `lagrange4_f64 t xm1 x0 x1 x2`, the formula of `read_interp_f64`, where `xm1`, `x0`, `x1` and `x2` are `tapIn` at delays `n - 1`, `n`, `n + 1` and `n + 2`: `x` at delay 0, and at a delay `k ≠ 0` the buffer's element at `(position + L - k) mod L` (the element `read_f64` returns at delay `k`, `read_f64_spec`). |
| `delay::read_interp_with_input_f64` | `delay.read_interp_with_input_f64_frac`, `delay.interpPointIn_f64_inf` | `Delay/InterpInputF64.lean` | For a finite `delay` of value `D ≥ 0` and `5 ≤ L ≤ 2^53`: `t` is finite, with value between -1 and 1; when `D < 1`, `n = 1` and `t` has the value of `D - 1` rounded, at most 0; when `1 ≤ D < L - 2`, `n = ⌊D⌋₊` and `t` has value exactly `D - n` (by Sterbenz's lemma the subtraction is exact); when `D ≥ L - 2`, `n = L - 3` and `t` has value 1. For `delay = +∞` and `L ≥ 5`, `n = L - 3` and `t = 1`. |
| `delay::read_interp_with_input_f64`, `read_interp_f64` | `delay.read_interp_with_input_f64_eq_read_interp`, `delay.read_interp_with_input_f64_eq_read_interp_of`, `delay.zero_lt_of_toUScalar_f64` (with `toUScalar_usize_val_inf_f64` from `Cast.lean`) | `Delay/InterpInputF64.lean` | **From delay 2 up, the same as `read_interp_f64`.** For every buffer, position and `x`, when the translated `delay as usize` is at least 2 (as it is for a finite `delay` of value at least 2, and for `+∞`): both never fail and return the same result, equal as Lean floats. |
| `delay::read_interp_with_input_f64`, `read_f64` | `delay.read_interp_with_input_f64_whole`, `delay.read_interp_with_input_f64_whole_eq_read`, `delay.unpack_zero_of_real_eq_zero_f64` | `Delay/InterpInputF64.lean` | **At a whole-number delay.** For `5 ≤ L ≤ 2^53`, a finite `delay` whose value is a whole number `D` with `1 ≤ D ≤ L - 2`, every sample in the buffer finite, and `x` finite when `D = 1`: `read_interp_with_input_f64` never fails and returns a finite value equal, as a real number, to the buffer's element at `(position + L - D) mod L`; for any `usize` `d` of value `D`, `read_f64` at `d` never fails and returns that element. So the two results have the same value; as floats they can differ only in the sign of a zero (worked out outside Lean, not proved). At `D = 0` it returns `x` (`read_interp_with_input_f64_zero`). |
| (the read from delay 0, exact arithmetic) | `delay.interpIn_real_natCast`, `delay.interpIn_real_cubic`, `delay.interpIn_real_continuous`, `delay.interpIn_real_of_le_two`, `delay.lagrange4_real_abs_le_of_nonpos` (and `delay.lagrange4_real_neg_one`, `delay.lagrange4_real_zero`, `delay.lagrange4_real_one`) | `Delay/Interp.lean` | In exact arithmetic, for any real samples `s k` (`s 0` the input) and a real delay `D`, `interpIn_real s D` is `lagrange4_real t (s (n - 1)) (s n) (s (n + 1)) (s (n + 2))` with `n` the larger of `⌊D⌋₊` and 1 and `t = D - n`, without the clamp at `L - 2`. At a whole-number delay `k` its value is `s k`; if `s k = c0 + c1·k + c2·k² + c3·k³` for every `k`, its value at every `D` is that polynomial at `D`; it is continuous in `D`; and for every `D ≤ 2` it is one cubic, with `n = 1`. For `-1 ≤ t ≤ 0` and four samples at most `M` in size, `lagrange4_real` is at most `1.64·M` in size. That this is the code's choice of `n`, `t` and samples, in exact arithmetic, for `0 ≤ D < L - 2`, follows for `0 < D` from `read_interp_with_input_f64_spec` and `_frac`, and at `D = 0` from `read_interp_with_input_f64_zero` and `interpIn_real_natCast` (worked out outside Lean, not proved). |
| `delay::read_interp_with_input_f32` | `delay.zero_lt_f32_iff`, `delay.zero_lt_f32_iff_real`, `delay.read_interp_with_input_f32_short_buffer`, `delay.read_interp_with_input_f32_nonpos`, `delay.read_interp_with_input_f32_zero`, `delay.read_interp_with_input_f32_ok`, `delay.read_interp_with_input_f32_spec`, `delay.interpPointIn_f32_fst_mem`, `delay.read_interp_with_input_f32_frac`, `delay.interpPointIn_f32_inf`, `delay.read_interp_with_input_f32_eq_read_interp`, `delay.read_interp_with_input_f32_eq_read_interp_of`, `delay.zero_lt_of_toUScalar_f32`, `delay.read_interp_with_input_f32_whole`, `delay.read_interp_with_input_f32_whole_eq_read` | `Delay/InterpInputF32.lean` | The same facts for `f32` samples (`lagrange4_f32`, `read_interp_f32`), with `delay` still a binary64 number. `interpPointIn_f32` is `interpPointIn_f64` with `t` converted to binary32: for `D < 1`, `t` has the value of `D - 1` rounded to binary64 and then to binary32, and for `1 ≤ D < L - 2` that of `D - n` rounded once, to binary32. The first two theorems and `delay.zero_lt_of_toUScalar_f32` are about a binary32 number; the code's test is on a binary64 one (`delay.zero_lt_f64_iff`). |
| `compressor::coeff_f64`, `level_db_f64`, `gain_computer_f64`, `gain_reduction_f64` | `compressor.coeff_f64_eq`, `compressor.level_db_f64_eq`, `compressor.gain_computer_f64_eq`, `compressor.gain_reduction_f64_eq` | `Compressor/SpecF64.lean` | Never fail, for any arguments, and return exactly: `coeffOut_f64`, `exp (-1 / n)` with `n = time_s * sample_rate_hz` if `0 < n`, and `0` otherwise; `levelDb_f64`, `20 * log10 a` with `a = -x` if `x < 0` and `x` otherwise; `gainComputer_f64 T R W x_g`, with `d = x_g - T`: `x_g` if `2 * d < -W`, else `T + d / R` if `2 * d > W`, else `x_g + ((1 / R - 1) * (s * s)) / (2 * W)` with `s = d + W / 2` if `W > 0`, else `x_g`; and `gainReduction_f64 T R W x_g`: `0` if `2 * d < -W`, else `(1 - 1 / R) * d` if `2 * d > W`, else `((1 - 1 / R) * (s * s)) / (2 * W)` if `W > 0`, else `0`. Each operation is in binary64, in that order, and each comparison is IEEE's; `exp` and `log10` are `libm.expModel_f64` and `libm.log10Model_f64`. |
| `compressor::detector_step_f64`, `detector_branching_step_f64` | `compressor.detector_step_f64_eq`, `compressor.detector_branching_step_f64_eq` (and `compressor.finite_or_f64_eq`, `compressor.one_pole_f64_eq`) | `Compressor/SpecF64.lean` | Never fail, and return the new `y_l` and the state `detectorStep_f64`, or `branchingStep_f64`. With `finiteOr_f64 v w = v` if `-max ≤ v ≤ max` (`max` the largest finite value) and `w` otherwise, `onePole_f64 α y x = finiteOr_f64 (α * y + (1 - α) * x) x` and `x' = finiteOr_f64 x 0`: the first has `t = onePole_f64 αR y1 x'`, `y1' = x'` if `t < x'` and `t` otherwise, and `y_l' = onePole_f64 αA y_l y1'`; the second `y_l' = onePole_f64 αA y_l x'` if `y_l < x'`, and `onePole_f64 αR y_l x'` otherwise, with `y1` unchanged. |
| `compressor::ParamsF64::new`, `step_f64` | `compressor.ParamsF64.new_eq`, `compressor.step_f64_eq` | `Compressor/SpecF64.lean` | Never fail. `new` returns its first four arguments and `coeffOut_f64` of the attack and of the release time. `step_f64` returns `gainStep_f64`: the state is `detectorStep_f64` with the input `reduction_f64 p side = gainReduction_f64 T R W (levelDb_f64 side)`, and the gain `gain_f64 M y_l' = exp10 ((-y_l' + M) / 20)`, with `exp10` the unknown function `libm.exp10Model_f64`. |
| `compressor::process_f64`, `process_sidechain_f64` | `compressor.process_f64_spec`, `compressor.process_sidechain_f64_spec` | `Compressor/SpecF64.lean` | Never fail, for any settings, state and slices, empty included, and give the state and samples of `filt_f64 p s side audio`: for each `i` below both lengths, sample `i` of `audio` times the gain that `gainStep_f64` gives for sample `i` of `side`, the state carried on; the rest of `audio` is unchanged. For `process_f64`, `side` is `audio` as it was before the call. |
| (the detector within the compressor) | `compressor.filt_f64_eq_detectorRun` | `Compressor/SpecF64.lean` | With `n` the shorter of the two lengths: `filt_f64` leaves the state that the detector run `detectorRun_f64` leaves after `reduction_f64` of the first `n` side-chain samples, and output `i < n` is `audio[i] * gain_f64 M y_i`, with `y_i` the run's output `i`. |
| `compressor::gain_computer_f64`, `gain_reduction_f64` | `compressor.gainComputer_f64_below`, `compressor.gainReduction_f64_below`, `compressor.below_of_negInf_f64`, `compressor.gainReduction_f64_silence` (and `compressor.negInf_sub_f64`, `compressor.pos_mul_negInf_f64`) | `Compressor/BridgeF64.lean` | **Below the knee.** Whenever `2 * (x_g - T) < -W` as computed, for any `x_g`, `T`, `R`, `W`: the curve returns `x_g` and the gain reduction is `0`. The condition holds for `x_g = -∞` and finite `T` and `W`. So for finite `T` and `W`, the gain reduction of a sample `x` is `0` when `libm.log10Model_f64` returns `-∞` for the size of `x` (that libm's `log10` does so for 0 is a property of the code, not proved; checked by the tests). |
| `compressor::gain_computer_f64` | `compressor.gainComputer_f64_limiter` (and `compressor.div_inf_f64`) | `Compressor/BridgeF64.lean` | **Infinite ratio.** For `R = +∞`, `x_g - T` finite as computed, `T` not `-0` (bits `0x8000000000000000`), and above the knee as computed (`2 * (x_g - T) < -W` false, `2 * (x_g - T) > W` true): the curve returns exactly `T`. |
| `compressor::coeff_f64` | `compressor.coeffOut_f64_zero`, `compressor.coeffOut_f64_of_not_pos` | `Compressor/BridgeF64.lean` | **A time of 0 is instant.** For a finite time of value 0, `-0` included, and a finite sample rate, the coefficient is `+0`; so it is whenever `0 < time_s * sample_rate_hz` fails. |
| `compressor::gain_reduction_f64` | `compressor.gainReduction_f64_nonneg`, `compressor.gainReduction_f64_ratio_one` (and `compressor.slope_range_f64`, `compressor.slope_f64_one`) | `Compressor/ReductionF64.lean` | **Never below 0.** For finite `T`, `W ≥ 0` and `x_g`, each at most `2^40` in size, and `R = +∞` or finite and at least 1: the gain reduction is `+∞`, or finite and at least 0. For `R = 1` it is finite with the value 0. |
| `compressor::detector_step_f64`, `detector_branching_step_f64` | `compressor.detectorStep_f64_finite`, `compressor.branchingStep_f64_finite`, `compressor.detectorStep_f64_not_finite`, `compressor.branchingStep_f64_not_finite` (and `compressor.finiteOr_f64_of_finite`, `compressor.finiteOr_f64_of_not_finite`) | `Compressor/BridgeF64.lean` | **The state stays finite.** For any coefficients, state and input, infinite ones and NaN included: after one step of `detectorStep_f64`, `y1` and `y_l` are finite; after one of `branchingStep_f64`, `y_l` is. An input that is not finite gives the state that the input 0 gives. |
| `compressor::process_f64`, `process_sidechain_f64` | `compressor.process_f64_state_finite`, `compressor.process_sidechain_f64_state_finite` (and `compressor.filt_f64_finite`) | `Compressor/BridgeF64.lean` | For any settings and samples: never fail, and leave a finite `y1` and `y_l`, if both were finite before or no slice is empty. |
| `compressor::detector_step_f64`, `detector_branching_step_f64` | `compressor.detectorStep_f64_nonneg`, `compressor.branchingStep_f64_nonneg`, `compressor.le_peak_f64` (and `special.lt_iff_real_f64` in `Special/Basic.lean`, `compressor.one_sub_mem_f64`, `compressor.onePole_f64_nonneg`, `compressor.real_peak_f64`) | `Compressor/BridgeF64.lean` | **Signs.** For finite coefficients with values in `[0, 1]` (for `detectorStep_f64`, only the attack's), a finite `y_l` with a value at least 0, any `y1`, and an input that is at least 0 or not finite: after one step of `detectorStep_f64`, `y1` and `y_l` are finite and at least 0, and `y1` is at least the input if that is finite. For `branchingStep_f64`: the new `y_l` is finite and at least 0. `le_peak_f64`: `y1` is at least the input, of any sign, for a finite input. |
| `compressor::detector_step_f64` | `compressor.detectorRun_f64_error`, `compressor.detectorRun_f64_error_example` (and `compressor.onePole_f64_error`, `compressor.detectorRun_f64_error_aux`; `compressor.poleErr_of_roundings`, `compressor.peakErr_step`, `compressor.detectorErr_step`, `compressor.detectorErr_le`, real numbers, in `Compressor/Basic.lean`) | `Compressor/BridgeF64.lean` | **Whole-run error bound.** Let `αA`, `αR` be the values of the stored coefficients, finite and in `[0, 1)`; let the starting state and every input be finite, with values at most `X` in size; and let `X + E ≤ B` for some `0 ≤ B ≤ 2^1020`, with `E = 4·(u·B + η)·(1/(1 - αA) + 1/(1 - αR))` (`detectorErr`). Then, for a run of any length, every output `y_l` of `detectorRun_f64` is finite and within `E` of the output of `detectorRun_real`, the same detector in exact arithmetic from the same stored coefficients, state and inputs; so is the final `y_l`; and the final `y1` is finite and within `4·(u·B + η)/(1 - αR)`. Example: for `αA, αR ≤ 0.9999`, `X = 100` and `B = 101` meet the conditions on `B`, and `E ≤ 1e-9`. |
| `compressor`, `f32` functions | the `_f32` versions of the rows above (`compressor.coeff_f32_eq`, `compressor.level_db_f32_eq`, `compressor.gain_computer_f32_eq`, `compressor.gain_reduction_f32_eq`, `compressor.detector_step_f32_eq`, `compressor.detector_branching_step_f32_eq`, `compressor.ParamsF32.new_eq`, `compressor.step_f32_eq`, `compressor.process_f32_spec`, `compressor.process_sidechain_f32_spec`, `compressor.filt_f32_eq_detectorRun`, `compressor.gainComputer_f32_below`, `compressor.gainReduction_f32_below`, `compressor.below_of_negInf_f32`, `compressor.gainReduction_f32_silence`, `compressor.gainComputer_f32_limiter`, `compressor.coeffOut_f32_zero`, `compressor.gainReduction_f32_nonneg`, `compressor.gainReduction_f32_ratio_one`, `compressor.detectorStep_f32_finite`, `compressor.branchingStep_f32_finite`, `compressor.detectorStep_f32_not_finite`, `compressor.branchingStep_f32_not_finite`, `compressor.process_f32_state_finite`, `compressor.process_sidechain_f32_state_finite`, `compressor.detectorStep_f32_nonneg`, `compressor.branchingStep_f32_nonneg`, `compressor.le_peak_f32`, `compressor.detectorRun_f32_error`, `compressor.detectorRun_f32_error_example`) | `Compressor/SpecF32.lean`, `Compressor/BridgeF32.lean`, `Compressor/ReductionF32.lean` | The same in binary32, with `libm.expModel_f32`, `libm.log10Model_f32` and `libm.exp10Model_f32` (libm's `expf`, `log10f` and `exp10f`), `2^124` in place of `2^1020`, `-0` with bits `0x80000000`, and `E ≤ 0.5` in the example. |
| (the static curve, exact arithmetic) | `compressor.gainComputer_real_one_div`, `compressor.sub_gainComputer_real_one_div`, `compressor.sub_gainComputer_real`, `compressor.gainComputer_real_hard`, `compressor.gainComputer_real_mono`, `compressor.gainComputer_real_le`, `compressor.gainComputer_real_hasDerivAt`, `compressor.gainComputer_real_continuous`, `compressor.curveSlope_real_continuous`, `compressor.curveSlope_real_below`, `compressor.curveSlope_real_above`, `compressor.curveSlope_real_mem` (and `compressor.gainComputer_real_eq_max`, `compressor.curveSlope_real_eq_max`, `compressor.hasDerivAt_max_zero_sq`) | `Compressor/Exact.lean` | `gainComputer_real T r W x` is the curve with slope `r` above the knee: `r = 1/R` gives the formula of `gain_computer_*`, and `r = 0` stands for `R = +∞`. For all real `T`, `R`, `W` and `x`, `x - gainComputer_real T (1/R) W x` is the formula of `gain_reduction_*`: `0` if `2·(x - T) < -W`, else `(1 - 1/R)·(x - T)` if `2·(x - T) > W`, else `(1 - 1/R)·(x - T + W/2)²/(2W)` if `W > 0`, else `0` (`sub_gainComputer_real` is the same with any slope `r`). With `W = 0` it is `x` for `x ≤ T` and `T + (x - T)·r` above (eq. 3). For `W ≥ 0` and `0 ≤ r ≤ 1` it never decreases; for `r ≤ 1` it is at most `x`. For `W > 0` it is continuous and differentiable at every `x`, with derivative `curveSlope_real`, which is continuous, `1` for `x ≤ T - W/2`, `r` for `x ≥ T + W/2`, and between `r` and `1` when `r ≤ 1`. |
| (the smoother and the time constant, exact arithmetic) | `compressor.onePole_real_eq_smoother`, `compressor.onePole_real_iterate`, `compressor.stepResponse_real`, `compressor.stepResponse_real_time_constant`, `compressor.riseTime_real` | `Compressor/Exact.lean` | One step of eq. (5), `α·y + (1 - α)·x`, is one step of `smoother.filt_real`; `n` steps with a constant input `x` give `x + α^n·(y - x)`, so from 0 with input 1, `1 - α^n` (eq. 6), which is `1 - 1/e` for `α = e^(-1/(τ·fs))` and `τ·fs = n ≥ 1` a whole number (eq. 7). For `τ ≠ 0`, the curve `1 - e^(-t/τ)` goes from 0.1 to 0.9 in the time `τ·ln 9` (eq. 8). |
| (the detectors, exact arithmetic) | `compressor.detectorStep_real_mem`, `compressor.branchingStep_real_mem`, `compressor.detectorStep_real_tendsto`, `compressor.branchingStep_real_tendsto` (and `compressor.onePole_real_mem`, `compressor.detectorStep_real_iterate_bound`) | `Compressor/Exact.lean` | For `0 ≤ αA, αR ≤ 1`, one step of either detector keeps its state in any interval `[a, b]` that holds the state and the input. For `0 ≤ αA, αR < 1` and a constant input `x`, from any state, the state tends to `x` (both parts of it for the decoupled detector). |
| `limiter::process_f64` | `limiter.process_f64_no_clipping`, `limiter.process_f64_no_clipping_each` (and `limiter.limitOut_f64_abs_le_of_not_nan`, `limiter.limitOut_f64_abs_le`, `limiter.limitOut_f64_inf_sample`, `limiter.limitOut_f64_nan` in `Limiter/BoundF64.lean`) | `Limiter/NoClipF64.lean` | **No clipping, computed outputs.** For a finite `T ≥ 0`, an audio buffer and input without NaN (infinite samples allowed), and any other settings, level, position, `c_buf` and buffer lengths, infinite values and NaN included: `process_f64` never fails, and every output `y` is finite with `\|y\| ≤ T`. `process_f64_no_clipping_each`: for any audio buffer and input, and buffers that are not empty, output sample `j` is finite and at most `T` in size whenever `H[j + 1]` (below) is not NaN, and at most `\|H[j + 1]\|` in size when that is finite. `limitOut_f64_abs_le`: for a finite sample, the output is also never of the other sign. `limitOut_f64_inf_sample`: `+∞` comes out as `T` and `-∞` as `-T`. `limitOut_f64_nan`: a NaN stays NaN. |
| `limiter::step_f64`, `process_f64` | `limiter.process_f64_state_finite`, `limiter.stepMem_f64_finite`, `limiter.stepMem_f64_not_finite` | `Limiter/NoClipF64.lean`, `Limiter/BoundF64.lean` | **The state stays finite.** From a finite level and a `c_buf` of finite values, any samples and any settings, infinite ones and NaN included, leave a finite level and a `c_buf` of finite values. A sample that is not finite leaves the level, position and `c_buf` that a sample of 0 leaves. |
| `limiter::process_f64` | `limiter.process_f64_level_ge` (and `limiter.settings_f64_of_beta`, `limiter.InvF64.level_ge`) | `Limiter/NoClipF64.lean` | **The level is there in time.** Let `min audio_buf.length c_buf.length = N + 1 ≤ 2^16`; `a` and `aᵣ` (`a_release`) finite, `0 < a ≤ 1` and `0 ≤ aᵣ ≤ a`; `β` what `beta_f64 a N` returns, of value at most 1/2; the starting level finite and at least 0, any position, and every buffer element a zero of either sign; every input finite and at most a quarter of the largest finite value in size; and more than `N` inputs. Then the level `e` after the block is finite, and `\|x\| ≤ (e + 6·(N + 1)·η)·(1 + 20·(N + 1)·u)` for the input `x` that is `N` before the last one, the one the last output comes from. |
| `limiter::coeff_f64`, `beta_f64` | `limiter.coeff_f64_eq`, `limiter.beta_f64_eq` | `Limiter/SpecF64.lean` | Never fail, and return exactly `1 - libm.powModel_f64 ((α - 1) / α) (1 / (N + 1))` (`α` the overshoot, `N` converted to binary64), and `1 - a` multiplied by `1 - a` another `N` times, from left to right (`betaPow_f64 a N`), each operation in binary64. |
| `limiter::beta_f64` | `limiter.betaPow_f64_ge`, `limiter.beta_f64_one`, `limiter.clipControl_f64_zero` | `Limiter/NoClipF64.lean` | For a finite `a` with `0 ≤ a ≤ 1`, the computed `β` is finite, between 0 and 1, and at least `(1 - a)^(N+1) - ((3N + 2)·u + N·η)`. For `a = 1` it is `+0`; and with `β = +0`, a finite size `X ≥ 0` and a finite level at least 0, the clipping control returns `X` itself. |
| `limiter::step_f64`, `process_f64` | `limiter.step_f64_spec`, `limiter.process_f64_spec`, `limiter.step_f64_ok`, `limiter.process_f64_ok` | `Limiter/SpecF64.lean` | Never fail, for every setting, state, buffers and input. With `L = min audio_buf.length c_buf.length`, `step_f64` returns exactly the output, state and buffers of `stepMem_f64` (`Limiter/ModelF64.lean`): with `X = \|x\|` (0 if that is not finite), `t = (X - β * e) / (1 - β)` (`X` if that is not finite) and `c = if t > X then t else X`, it writes `x` and `c` at index `w = position mod L` of their buffers, moves the position to `(w + 1) mod L`, takes `m`, the largest of the first `L` elements of `c_buf` (compared in order with `>`), sets `k = if m < e then aᵣ else a` and `e' = k * m + (1 - k) * e` (the larger of `m` and `e` if that is not finite), and returns `limitOut_f64 T e' v` for `v = audio_buf[(w + 1) mod L]`: with `l` the larger of `e'` and `\|v\|`, `v * (T / l)` (`v` if that is not finite) limited to `-T … T` if `l > T`, and `v` otherwise, each operation in binary64. With `L = 0` it takes `m = c` and `v = x`, and changes only the level. `process_f64` does this for each sample in order (`runMem_f64`), and the lengths of the buffers do not change. |
| `limiter::process_f64` | `limiter.process_f64_history`, `limiter.process_f64_empty_buffer` | `Limiter/SpecF64.lean` | **Latency.** For `L ≥ 1`, `n` input samples and `H = (audio_buf.take L).rotate position ++ audio` (the audio buffer oldest first, then the input): output sample `j` is `limitOut_f64` of the level after `j + 1` samples and `H[j + 1]`, the sample that entered `N = L - 1` samples before input sample `j`; the new position is `(position + n) mod L` (unchanged for an empty block); and the first `L` elements of the new audio buffer, oldest first, are the last `L` elements of `H`. With `L = 0`, output sample `j` is `limitOut_f64` of the level and input sample `j`, and the buffers and position do not change. |
| `limiter::process_f64` | `limiter.process_f64_inf_threshold` | `Limiter/SpecF64.lean` | With `T = +∞` and `L ≥ 1`, output sample `j` is `H[j + 1]` exactly (equal as Lean floats; a NaN is only known to stay NaN), for every input and every other setting. |
| `limiter::process_f64` | `limiter.process_f64_append` | `Limiter/SpecF64.lean` | Two calls on the parts of a block, the second from the state and buffers the first returned, end with the same state and buffers as one call on the whole block, and their outputs, joined, are its outputs. |
| (the level) | `limiter.levelStep_f64_nonneg` | `Limiter/BoundF64.lean` | For finite `a` and `aᵣ` between 0 and 1, a finite maximum at least 0 and a finite level at least 0, the new level is finite and at least 0. |
| `limiter::coeff_f32`, `beta_f32`, `step_f32`, `process_f32` | the `_f32` versions of the rows above (`limiter.process_f32_no_clipping` … `limiter.levelStep_f32_nonneg`) | `Limiter/SpecF32.lean`, `Limiter/BoundF32.lean`, `Limiter/NoClipF32.lean` | The same in binary32, with the same ranges, `u = 2^-24` and `η = 2^-150`, and `libm.powModel_f32` (libm's `powf`). |
| (the limiter, exact arithmetic) | `limiter.out_real_abs_le`, `limiter.out_real_eq_paper` (with `limiter.abs_le_level_real`) | `Limiter/Exact.lean` | **No clipping.** For every input `x`, every `N`, `a`, `aᵣ` and `β` and every `T ≥ 0`, starting from the level 0 and silence: every output is at most `T` in size. For `0 < a ≤ 1`, `0 ≤ aᵣ ≤ a` and `β = (1 - a)^(N+1)`, the level after sample `n + N` is at least `\|x(n)\|`, so taking the larger of the two changes nothing: the outputs are those of the paper's equations. |
| (the limiter, exact arithmetic) | `limiter.clip_real_le`, `limiter.clip_real_first`, `limiter.level_real_le` | `Limiter/Exact.lean` | For `0 ≤ β < 1` (and, except for `clip_real_first`, `0 ≤ aᵣ ≤ a ≤ 1`), with `c(n)` the detector input of sample `n` (`clip_real`): `c(n) ≤ \|x(n)\|/(1 - β)`; at the first sample the two are equal; and for inputs at most `M` in size, the level is at most `M/(1 - β)`. |
| (the limiter, exact arithmetic) | `limiter.coeff_real_overshoot` | `Limiter/Exact.lean` | For `α > 1` and `a = 1 - ((α - 1)/α)^(1/(N+1))`: `0 < a < 1`, and `1/(1 - (1 - a)^(N+1)) = α`. |
| `interp2::process_f64` | `interp2.process_f64_ok` | `Interp2/SpecF64.lean` | Never fails, for every filter, history, position, input and output. |
| `interp2::process_f64` | `interp2.process_f64_eq` | `Interp2/SpecF64.lean` | For any filter `h` of `N` taps, history of length `L`, position `p₀`, input and output, with `S = history.rotate p₀ ++ input` (the history read oldest first from index `p₀ mod L`, then the input) and `n = min(input length, ⌊output length / 2⌋)`: never fails; the output keeps its length; for `k < 2n`, with `p = k mod 2` and `m = ⌊k/2⌋`, output sample `k` is exactly `outSample_f64 h S L k`: `s = h[p] * S[L + m]`, then `s = s + h[2i + p] * S[L + m - i]` for `i = 1, 2, …` below `K = min(⌈(N - p)/2⌉, L)` (`interp2.tapCount`), each operation in binary64 in that order, and `0` when `K = 0`; every later output sample is unchanged; the new history has length `L`, and read oldest first from the new position it is the last `L` of the first `L + n` samples of `S`; the new position is `(p₀ + n) mod L`, or `p₀` when `L = 0`. |
| `interp2::process_f64` | `interp2.process_f64_append` | `Interp2/SpecF64.lean` | For any filter, history (empty or too short included) and position, an input equal to `input₁` followed by `input₂` and an output equal to `output₁` followed by `output₂`, where `output₁` has exactly twice as many samples as `input₁`: a call on the first pair, a call on the second with the history and position the first returned, and one call on the whole all never fail; the two calls end with the same history and position as the one call, and their outputs, joined, are its output. |
| `interp2::process_f64` | `interp2.process_f64_eq_zero_stuffed` (from `interp2.dot_zeroStuffed` in `Interp2/Basic.lean`) | `Interp2/BridgeF64.lean` | **The same as zero-stuffing and filtering at the doubled rate.** When every tap is finite and `N ≤ 2L`: never fails, and for `k < 2n`, with `v` the signal `S` with a `0` after every sample, output sample `k` is the float `direct_f64 h S L k`, or both are zeros, of either sign (`interp2.EqOrZeros_f64`). `direct_f64` is the whole filter: `s = h[0] * v[2L + k]`, then `s = s + h[j] * v[2L + k - j]` for `j = 1, 2, …, N - 1`, each operation in binary64 in that order (`0` when `N = 0`). The samples may be anything, infinities and NaN included. |
| `interp2::process_f64` | `interp2.process_f64_error` (from `interp2.dot_error_gamma` in `Interp2/Basic.lean`) | `Interp2/BridgeF64.lean` | **Error of each output.** For `k < 2n`, with `p`, `m`, `K` and `S` as in `process_f64_eq`: when output sample `k` is finite and `K·u < 1`, it is within `γ·Σ \|h[2i + p]·S[L + m - i]\| + 2·K·(1 + γ)·η` of `Σ h[2i + p]·S[L + m - i]`, both sums exact and over `i < K`, with `γ = K·u/(1 - K·u)` (`interp2.gamma_real`), `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵`. |
| `interp2::process_f32` | `interp2.process_f32_ok`, `interp2.process_f32_eq`, `interp2.process_f32_append` (`Interp2/SpecF32.lean`), `interp2.process_f32_eq_zero_stuffed`, `interp2.process_f32_error` | `Interp2/BridgeF32.lean` | The same in binary32, with `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. |
| `complex::ComplexF64::new`, `add_f64`, `sub_f64`, `neg_f64`, `conj_f64`, `scale_f64`, `norm_sqr_f64`, `mul_f64` | `complex.ComplexF64.new_eq`, `complex.add_f64_eq`, `complex.sub_f64_eq`, `complex.neg_f64_eq`, `complex.conj_f64_eq`, `complex.scale_f64_eq`, `complex.norm_sqr_f64_eq`, `complex.mul_f64_eq` | `Complex/SpecF64.lean` | Never fail, and return exactly, with `z = a + ib` and `w = c + id`: the number `re + i·im`; `cadd_f64`, `(a + c, b + d)`; `csub_f64`, `(a - c, b - d)`; `cneg_f64`, `(-a, -b)`; `cconj_f64`, `(a, -b)`; `cscale_f64`, `(a * r, b * r)`; `cnormSqr_f64`, `a * a + b * b`; and `cmul_f64`, `(a * c - b * d, a * d + b * c)`, each operation in binary64, in that order and grouping. |
| `complex::div_f64` | `complex.div_f64_eq` | `Complex/SpecF64.lean` | Never fails, and returns exactly `cdiv_f64 z w`: when `c` and `d` are finite and `c != +0 \|\| d != +0` (IEEE comparison, so `-0` equals `+0`), `cdivScaled_f64 n z w` with `n = divShift_f64 w`, `0.wrapping_sub(ilogb(max(\|c\|, \|d\|)))` (Rust's `abs` and `max`); that is `cdivUnscaled_f64 a b c' d'` with `c' = scalbn(c, n)`, `d' = scalbn(d, n)`, then each part scaled by `scalbn(·, n)`. Otherwise `cdivUnscaled_f64 a b c d`, which is `((a * c + b * d) / (c * c + d * d), (b * c - a * d) / (c * c + d * d))`, each operation in binary64. libm's `ilogb` and `scalbn` are the unknown functions `libm.ilogbModel_f64` and `libm.scalbnModel_f64` (see "What is assumed, not proved"). |
| `complex::conj_f64`, `add_f64`, `mul_f64` | `complex.cconj_cconj_f64`, `complex.cadd_comm_f64`, `complex.cmul_comm_f64` (from `complex.neg_neg_f64`, `complex.add_comm_f64`, `complex.mul_comm_f64` for single floats, and `complex.unpacked_neg_neg`, `complex.unpacked_add_comm`, `complex.unpacked_mul_comm` in `Complex/Basic.lean`) | `Complex/SpecF64.lean` | **Exact identities**, for every argument, infinities, NaN and signed zeros included: `cconj_f64 (cconj_f64 z) = z`, `cadd_f64 z w = cadd_f64 w z` and `cmul_f64 z w = cmul_f64 w z`, as Lean floats (bit for bit, except that the model has a single NaN). |
| `complex::mul_f64` | `complex.cmul_one_f64` | `Complex/BridgeF64.lean` | **Multiplying by one.** For finite `a` and `b`, both parts of `cmul_f64 z (1 + 0i)` (`one_f64`, bits `0x3FF0000000000000`, and `zero_f64`, bits `0`) are finite with values exactly `A` and `B`, the values of `a` and `b`; each is the part itself, bit for bit, when its value is not 0. |
| `complex::norm_sqr_f64` | `complex.cnormSqr_f64_nonneg` | `Complex/BridgeF64.lean` | For finite `a` and `b`, when `a * a + b * b` is finite its value is at least 0. |
| `complex::mul_f64` | `complex.cmul_f64_re_error`, `complex.cmul_f64_im_error` (and `complex.sumOfProducts_error`, real numbers, in `Complex/Basic.lean`; `complex.twoU_add_sq_le_gamma2_f64`) | `Complex/BridgeF64.lean` | **Error of a product.** For finite `a`, `b`, `c`, `d` and a finite real part, the real part's value is within `(2u + u²)·(\|A·C\| + \|B·D\|) + 4η` of `A·C - B·D`; for a finite imaginary part, within `(2u + u²)·(\|A·D\| + \|B·C\|) + 4η` of `A·D + B·C` (`u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`, `A` … `D` the values of `a` … `d`). `2u + u² ≤ 2u/(1 - 2u)`. |
| (the division without scaling) | `complex.cdivUnscaled_f64_re_error`, `complex.cdivUnscaled_f64_im_error` (and `complex.quotient_error`, real numbers, in `Complex/Basic.lean`) | `Complex/BridgeF64.lean` | **Error of a quotient, unscaled.** For finite `a`, `b`, `c`, `d`, a finite computed `c * c + d * d`, a finite part, and `4η ≤ u²·Q` with `Q = C² + D²`: the real part of `cdivUnscaled_f64 a b c d` is within `6u·(\|A·C\| + \|B·D\|)/Q + 5η/Q + η` of `(A·C + B·D)/Q`, and the imaginary part within `6u·(\|B·C\| + \|A·D\|)/Q + 5η/Q + η` of `(B·C - A·D)/Q`. |
| `complex::div_f64` | `complex.cdiv_f64_eq_scaled`, `complex.cdivScaled_f64_re_error`, `complex.cdivScaled_f64_im_error`, `complex.cdiv_f64_re_error`, `complex.cdiv_f64_im_error` (and `complex.scaled_error`, real numbers, in `Complex/Basic.lean`) | `Complex/BridgeF64.lean` | **Error of a quotient.** For finite `c` and `d` not both of value 0, `cdiv_f64 z w = cdivScaled_f64 (divShift_f64 w) z w`. For any `n` and `s = 2^n`: with `a` and `b` finite, `ScalesExactly_f64 x n` (libm's `scalbn(x, n)`, an unknown function, gives a finite result whose value is exactly `x`'s times `2^n`; a hypothesis, not an axiom) for `c`, `d` and the part of the unscaled quotient of `a + ib` by `c' + id'` (`c' = scalbn(c, n)`, `d' = scalbn(d, n)`), a finite computed `c' * c' + d' * d'` and part, and `4η ≤ u²·Q'` with `Q' = (C·s)² + (D·s)²`: the part of `cdivScaled_f64 n z w` is finite and within `6u·P/(C² + D²) + s·(5η/Q' + η)` of the exact part, with `P` and the exact parts as in the row above. `cdiv_f64_re_error` and `cdiv_f64_im_error` state this for `div_f64`'s own `n = divShift_f64 w`, given `c` and `d` finite and not both 0. |
| `complex::ComplexF32::new` … `div_f32` | the `_f32` versions of the rows above (`complex.ComplexF32.new_eq`, `complex.add_f32_eq` … `complex.div_f32_eq`, `complex.cconj_cconj_f32`, `complex.cadd_comm_f32`, `complex.cmul_comm_f32`, `complex.cmul_one_f32`, `complex.cnormSqr_f32_nonneg`, `complex.cmul_f32_re_error`, `complex.cmul_f32_im_error`, `complex.cdivUnscaled_f32_re_error`, `complex.cdivUnscaled_f32_im_error`, `complex.cdiv_f32_eq_scaled`, `complex.cdivScaled_f32_re_error`, `complex.cdivScaled_f32_im_error`, `complex.cdiv_f32_re_error`, `complex.cdiv_f32_im_error`) | `Complex/SpecF32.lean`, `Complex/BridgeF32.lean` | The same in binary32, with libm's `ilogbf` and `scalbnf` (`libm.ilogbModel_f32`, `libm.scalbnModel_f32`), `one_f32` (bits `0x3F800000`), `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. |
| (complex numbers, exact arithmetic) | `complex.mul_real_eq`, `complex.div_real_eq`, `complex.div_real_scaled` | `Complex/Exact.lean` | On real numbers, `mul_real a b c d = (a·c - b·d, a·d + b·c)` is Mathlib's product `(a + ib)·(c + id)`; `div_real a b c d = ((a·c + b·d)/(c·c + d·d), (b·c - a·d)/(c·c + d·d))` is Mathlib's quotient `(a + ib)/(c + id)` when `c + id ≠ 0`; and for any `s ≠ 0`, scaling `c` and `d` by `s` and both parts of the quotient by `s` gives `div_real a b c d`. |
| `complex::sqrt_f64`, `quad_roots_f64` | `complex.sqrt_f64_eq`, `complex.quad_roots_f64_eq` (with `complex.exponent_f64_eq`, `complex.scale_exponent_f64_eq`, `complex.isNaN_false_of_beq_zero_f64`, `complex.shift_one_eq`, `delay.ite_ok`, `complex.quadRoots_ite`) | `Complex/RootsF64.lean` | Never fail, and return exactly, with `w = x + iy`, each operation in binary64 and each comparison IEEE (`-0` equals `+0`, NaN equals nothing): `csqrt_f64 w`, which is `(+0, y)` when `x == +0 && y == +0`, else `csqrtMain_f64 x y`: with `t = libm.sqrtModel_f64 ((\|x\| + libm.hypotModel_f64 x y) / 2)` (Rust's `abs`), `(t, y / (2 * t))` when `x >= +0`, else `(\|y\| / (2 * t), s)`, with `s = -t` when `y < +0`, or when `y == +0` and the sign bit of `y` is set (`core.f64.signBit`; Rust's `is_sign_negative` is called only there, where `y` is not a NaN, `complex.isNaN_false_of_beq_zero_f64`), and `s = t` otherwise, so `+t` for a NaN `y`; and `cquadRoots_f64 a b c`. With `e(z) = expo_f64 z` (libm's `ilogb` of the larger of `\|z.re\|` and `\|z.im\|`; `-100000` when both parts are zeros, `0` when one is not finite) and `z·2^n` for `cscalbn_f64 z n` (libm's `scalbn` of both parts), it has, when `a.re == +0 && a.im == +0`: when also `b.re == +0 && b.im == +0`, `count` 0 and both roots `czero_f64`, `(+0, +0)`; otherwise `count` 1, `x1 = cdiv_f64 (cneg_f64 (c·2^-e(c))) (b·2^-e(b))·2^(e(c) - e(b))` and `x2 = (+0, +0)`. When `a` is not zero it has `count` 2, with `t` the larger of `e(b)` and half of `e(a) + e(c)` rounded down (`quadShift_f64`; wrapping `i32` arithmetic), `α = a·2^-e(a)`, `γ = c·2^-e(c)` (`cunit_f64`), `β = b·2^-t` (`quadB_f64`), `δ = a·2^(e(c)-2t)` (`quadA_f64`), `d = discr_f64 δ β γ` (`quadDisc_f64`), `r = csqrt_f64 d`, `v = quadT_f64 a b c`, `cadd_f64 β r` when `β.re * r.re + β.im * r.im >= +0` and `csub_f64 β r` otherwise, `q = quadQ_f64 a b c`, `cscale_f64 v (-0.5)`: `x1 = cdiv_f64 q α·2^(t - e(a))`, and `x2 = (+0, +0)` when `q.re == +0 && q.im == +0`, `cdiv_f64 γ q·2^(e(c) - t)` otherwise. libm's `sqrt` and `hypot` are the unknown functions `libm.sqrtModel_f64` and `libm.hypotModel_f64` (see "What is assumed, not proved"). |
| the discriminant `disc_f64` of `complex::quad_roots_f64` | `complex.disc_f64_eq` (and `complex.split_f64_eq`, `complex.two_prod_f64_eq`, `complex.two_sum_f64_eq`, `complex.add_product_f64_eq`) | `Complex/DiscF64.lean` | Never fails, and returns exactly `discr_f64 a b c`. With `splitPair_f64 x = (h, x - h)`, `h = g - (g - x)`, `g = 134217729 * x`; `twoProd_f64 x y = (p, xl * yl - (((p - xh * yh) - xl * yh) - xh * yl))`, `p = x * y` and the halves those of `x` and `y`; `twoSum_f64 x y = (s, y - (s - x))` when `\|x\| ≥ \|y\|` and `(s, x - (s - y))` otherwise, `s = x + y`; and `addProduct_f64 t x y = (s, t.2 + (e + f))`, `(p, e) = twoProd_f64 x y`, `(s, f) = twoSum_f64 t.1 p`: the real part is the sum of the two parts of `twoProd_f64 b.re b.re` after `addProduct_f64` of `(-b.im, b.im)`, `(-4 * a.re, c.re)` and `(4 * a.im, c.im)`, and the imaginary part the same from `twoProd_f64 (2 * b.re) b.im` and `(-4 * a.re, c.im)`, `(-(4 * a.im), c.re)`, but when that sum and `2 * b.re * b.im - (a.re * c.im + a.im * c.re)` both compare equal to 0, the latter, which gives a zero its sign; each operation in binary64. |
| the same | `complex.split_f64_exact`, `complex.two_prod_f64_exact`, `complex.two_sum_f64_exact` (with the real-number arguments `complex.split_real`, `complex.twoProd_real`, `complex.fastTwoSum_real` and the rounding facts of `Complex/ErrorFree.lean`) | `Complex/DiscF64.lean`, `Complex/ErrorFree.lean` | **Exact steps.** For finite normal `x` of size at most `2^990`, both halves of `splitPair_f64 x` are finite, of at most 26 significant bits, and add up to `x` exactly. For finite `x`, `y` of size at most `2^990`, one of value 0 or both normal with `2^-968 ≤ \|x·y\| ≤ 2^1020`, both parts of `twoProd_f64 x y` are finite, the first is `x·y` rounded, and they add up to `x·y` exactly. For finite `x`, `y` of size at most `2^1020`, the same of `twoSum_f64 x y` and `x + y`. |
| the same | `complex.discr_f64_re_error`, `complex.discr_f64_im_error` (with `complex.sumOf_twoProd_f64`, `complex.sumOf_addProduct_f64`, `complex.sumOf_total_f64`) | `Complex/DiscF64.lean` | **The discriminant is accurate however much cancels.** When every part of `a = a₁ + i·a₂`, `b = b₁ + i·b₂` and `c = c₁ + i·c₂` is finite, and 0 or of size from `2^-480` to `2^480` (`MidSize_f64`), both parts of `discr_f64 a b c` are finite; the real part is within `u·\|D\| + 58·u²·M` of `D = b₁² - b₂² - 4a₁c₁ + 4a₂c₂`, `M = b₁² + b₂² + 4\|a₁c₁\| + 4\|a₂c₂\|`, and the imaginary part within `u·\|D\| + 34·u²·M` of `D = 2b₁b₂ - 4a₁c₂ - 4a₂c₁`, `M = 2\|b₁b₂\| + 4\|a₁c₂\| + 4\|a₂c₁\|`, with `u = 2⁻⁵³`: `D` is the real, then the imaginary, part of `b² - 4ac`. |
| `complex::quad_roots_f64` | `complex.cquadRoots_f64_real_im_zero` (with `complex.csqrt_f64_im_zero`, `complex.cdiv_f64_im_zero`, `complex.discr_f64_im_zero`, and `complex.beq_zero_f64`, `mul_zero_f64`, `zero_mul_f64`, `add_zero_zero_f64`, `sub_zero_zero_f64`, `zero_div_f64`, `two_eta_le_abs_f64`, `abs_eq_self_f64`, `two_isFinite_f64`, `four_isFinite_f64`, `negHalf_isFinite_f64`, `real_two_f64`, `maxFinite_f64_pos`) | `Complex/RootsF64.lean` | **Real coefficients give roots with imaginary part `±0`.** Call a float a zero when it is finite with value 0 (`+0` or `-0`). For `a`, `b`, `c` with zeros as imaginary parts, `a.re` finite of nonzero value, with `α`, `β`, `γ`, `δ`, `d` and `q` as in the row above: the real parts of `β`, `γ` and `δ` finite and at most `2^980` in size, that of `α` finite of nonzero value, that of `d` finite of value `D` with `0 ≤ 2·D ≤ maxFinite`, and that of `q` finite: `cquadRoots_f64 a b c` has `count` 2, and the imaginary parts of `x1` and `x2` are zeros. Hypotheses about libm (unknown functions; hypotheses, not axioms): `SqrtRounded_f64` (for every finite `x` of value `X ≥ 0`, `libm.sqrtModel_f64 x` is finite with value `√X` rounded to nearest), `HypotOfZero_f64` (for finite `x` and a zero `y`, `libm.hypotModel_f64 x y` is finite with value `\|X\|`), `ScalbnKeepsZero_f64` (`libm.scalbnModel_f64` of a zero is a zero, for every shift), and `DividesExactly_f64 w` for `w = α`, and for `w = q` when the value of `q.re` is not 0: with `n = divShift_f64 w`, `c' = scalbn(w.re, n)`, `d' = scalbn(w.im, n)`, `ScalesExactly_f64 w.re n`, a finite computed `c' * c' + d' * d'`, and `4η ≤ u²·(C'² + D'²)` (`C'`, `D'` the values of `c'`, `d'`). On the way: the imaginary part of `discr_f64 a b c` is a zero when those of `a`, `b` and `c` are and their real parts are finite and at most `2^980` in size (`discr_f64_im_zero`, with `twoProd_f64_zero`, `addProduct_f64_zero`); the imaginary part of `csqrt_f64 w` is a zero for finite `x` of value `X` with `0 ≤ 2·X ≤ maxFinite` and a zero `y`, given `SqrtRounded_f64` and `HypotOfZero_f64` (`csqrt_f64_im_zero`); and that of `cdiv_f64 z w` for finite `z.re` and `w.re`, `w.re` of nonzero value, zeros `z.im` and `w.im`, `DividesExactly_f64 w` and `ScalbnKeepsZero_f64` (`cdiv_f64_im_zero`). |
| `complex::sqrt_f32` | the `_f32` versions of the rows above for the square root (`complex.sqrt_f32_eq`, `complex.csqrt_f32_im_zero`, `complex.cdiv_f32_im_zero`, `complex.isNaN_false_of_beq_zero_f32`, `complex.beq_zero_f32` … `complex.abs_eq_self_f32`, `complex.two_isFinite_f32` … `complex.maxFinite_f32_pos`) | `Complex/RootsF32.lean` | The same in binary32, with libm's `sqrtf`, `hypotf` and `scalbnf` (`libm.sqrtModel_f32`, `libm.hypotModel_f32`, `libm.scalbnModel_f32`), `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. |
| `complex::quad_roots_f32` | `complex.quad_roots_f32_eq`, `complex.cquadRoots_f32_im_zero` (and `complex.widen_eq`, `complex.narrow_eq`, `complex.cwiden_real`, `complex.cnarrow_real`) | `Complex/RootsF32.lean` | Never fails, and returns exactly `cquadRoots_f64` of the coefficients converted to binary64 (`cwiden`, exact), each part of the roots converted to binary32 (`cnarrow`, rounding to nearest when the value is at most the largest finite binary32 number). When both binary64 roots have zeros as imaginary parts, so have these. |
| (Rust's `as f32` and `as f64`) | `castToFloat_real`, `castToFloat32_real`, `castToFloat32_zero` (with `ofModel_roundToFormat`, `ofModel_roundToFormat_real`, `toModel_castToFloat`, `toModel_castToFloat32`) | `CastFloat.lean`, `CastToF32.lean` | For finite `x`: `x as f64` is finite and has the value of `x`; when `\|x\|` is at most the largest finite binary32 number, `x as f32` is finite, of value `x` rounded to nearest in binary32; and `as f32` of a zero is a zero. |
| (square root and quadratic, exact arithmetic) | `complex.csqrt_real_sq`, `complex.csqrt_real_re_nonneg`, `complex.csqrt_real_im_pos`, `complex.csqrt_real_im_neg`, `complex.normSq_add_sub_normSq_sub`, `complex.normSq_le_quadT_real`, `complex.norm_le_quadT_real`, `complex.quadX1_real_root`, `complex.quadX2_real_root`, `complex.quadRoots_real_sum`, `complex.quadRoots_real_prod`, `complex.quadQ_real_eq_zero`, `complex.quadRoots_scaled` (with `complex.sqrtT_real_facts`, `complex.re_conj_mul`, `complex.quadT_real_eq`, `complex.quadQ_real_eq`) | `Complex/RootsExact.lean` | On real numbers, with `Real.sqrt` and `hypot(x, y) = √(x² + y²)`: the square root formula `csqrt_real x y` (`0` when `x = y = 0`; else with `t = √((\|x\| + √(x² + y²))/2)`, `t + i·y/(2t)` when `x ≥ 0` and `\|y\|/(2t) ± i·t`, the sign of `y` and `+` for `y = 0`, when `x < 0`) squares to `x + iy`, has real part at least 0, and imaginary part positive when `y > 0` and negative when `y < 0`. On Mathlib's complex numbers, with `t = quadT_real b r` (`b + r` when `b.re·r.re + b.im·r.im ≥ 0`, else `b - r`): `\|b + r\|² - \|b - r\|² = 4·Re(conj(b)·r)` (`Complex.normSq`), `\|t\|² ≥ \|b\|² + \|r\|²` and `‖t‖ ≥ ‖b‖`. For `a ≠ 0` and any `r` with `r² = b² - 4ac`, with `q = -t/2`, `x1 = q/a` and `x2 = c/q` (`0` when `q = 0`): `a·x1² + b·x1 + c = 0`, `a·x2² + b·x2 + c = 0`, `x1 + x2 = -b/a`, `x1·x2 = c/a`, and `q = 0` only when `b = r = c = 0`. **The scaling leaves the roots alone**: for whole `ea`, `ec` and `t`, `α = a·2^-ea`, `β = b·2^-t`, `γ = c·2^-ec`, `δ = a·2^(ec-2t)` and `ρ = r·2^-t`: `ρ² = β² - 4·δ·γ`, and the `x1` of `α`, `β`, `ρ` times `2^(t-ea)` and the `x2` of `β`, `γ`, `ρ` times `2^(ec-t)` are the `x1` and `x2` of `a`, `b`, `c`, `r`. |
| `analog::response_f64`, `power_f64` | `analog.response_f64_eq`, `analog.power_f64_eq` | `Analog/SpecF64.lean` | Never fail, and return exactly, with `w2 = w * w`, `nr = n0 - n2 * w2`, `ni = n1 * w`, `dr = d0 - d2 * w2` and `di = d1 * w`: `sectionResponse_f64`, `cdiv_f64 (nr, ni) (dr, di)` (the complex division above, which calls libm's `ilogb` and `scalbn`); and `sectionPower_f64`, `(nr * nr + ni * ni) / (dr * dr + di * di)` (numerator and denominator `magSq_f64`); each operation in binary64, in that order and grouping. |
| `analog::cascade_response_f64`, `cascade_power_f64` | `analog.cascade_response_f64_spec`, `analog.cascade_power_f64_spec` | `Analog/SpecF64.lean` | Never fail, for any slice, an empty one included, and return exactly the left-to-right products over the slice: `cascadeResponse_f64`, `cmul_f64` from `(1, 0)` (`complex.one_f64`, `complex.zero_f64`) by each section's `sectionResponse_f64`; and `cascadePower_f64`, products from `1` by each section's `sectionPower_f64`. |
| (one computed part of `analog::response_f64` and `power_f64`) | `analog.magPart_f64_error` (and `analog.part_error`, real numbers, in `Analog/Basic.lean`) | `Analog/BridgeF64.lean` | When the computed `x0 - x2 * (w * w)` is finite, its value is within `4u·(\|X0\| + \|X2\|·W²) + (2\|X2\| + 3)·η` of `X0 - X2·W²` (`X0`, `X2`, `W` the values of `x0`, `x2`, `w`; `u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`). |
| `analog::power_f64` | `analog.magSq_f64_error`, `analog.magSqSize_real_eq_of_no_cancel` (and `analog.sq_error`, `analog.sumSq_error`, `analog.magSq_error`, real numbers, in `Analog/Basic.lean`) | `Analog/BridgeF64.lean`, `Analog/Basic.lean` | **Error of the numerator and denominator.** With `X2`, `X1`, `X0`, `W` the values of `x2`, `x1`, `x0`, `w`: when the computed `magSq_f64 x2 x1 x0 w` is finite, its value is within `magSqErr`, `12u·S + 4β·(\|X0\| + \|X2\|·W² + \|X1·W\|) + 5β² + 4η`, of `magSq_real`, `(X0 - X2·W²)² + (X1·W)²`, with `S = magSqSize_real`, `(\|X0\| + \|X2\|·W²)² + (X1·W)²`, and `β = (2\|X2\| + 3)·η`. When `X0·X2 ≤ 0`, `S` equals `magSq_real`, so the bound is relative apart from the underflow terms. |
| `analog::power_f64` | `analog.power_f64_error` (and `analog.power_quotient_error`, real numbers, in `Analog/Basic.lean`) | `Analog/BridgeF64.lean` | **Error of `power`.** With `NUM` and `DEN` the `magSq_real` of the numerator's and the denominator's coefficients' values, `E_N` and `E_D` their `magSqErr`, and `P = NUM/DEN`: when the computed denominator and `sectionPower_f64 s w` are finite and `E_D < DEN`, the value of `sectionPower_f64 s w` is within `u·P + (1 + u)·(E_N + P·E_D)/(DEN - E_D) + η` of `P`. No error bound is proved for `response_f64` or the cascades. |
| `analog::response_f32` … `cascade_power_f32` | the `_f32` versions of the rows above (`analog.response_f32_eq`, `analog.power_f32_eq`, `analog.cascade_response_f32_spec`, `analog.cascade_power_f32_spec`, `analog.magPart_f32_error`, `analog.magSq_f32_error`, `analog.power_f32_error`) | `Analog/SpecF32.lean`, `Analog/BridgeF32.lean` | The same in binary32, with `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. |
| (analog sections, exact arithmetic) | `analog.response_real_eq`, `analog.power_real_eq`, `analog.cascadeResponse_real_eq`, `analog.cascadePower_real_eq`, `analog.cascadePower_real_eq_normSq` | `Analog/Exact.lean` | For a section with real coefficients (`SectionReal`) and a real `ω`, with `nr = n0 - n2·ω²`, `ni = n1·ω`, `dr = d0 - d2·ω²`, `di = d1·ω` and `j` the imaginary unit: `response_real` (`div_real nr ni dr di`) is `H(s) = (n2·s² + n1·s + n0)/(d2·s² + d1·s + d0)` (`transfer_real`, on Mathlib's complex numbers) at `s = jω`, and `power_real` (`(nr·nr + ni·ni)/(dr·dr + di·di)`) is `Complex.normSq` of `response_real`, when `dr + j·di ≠ 0` (`denAt`). For any list of sections, the cascade's power formula (`cascadePower_real`, products from 1, left to right) is the product of their `power_real`; when no section's `dr + j·di` is zero, the cascade's response formula (`cascadeResponse_real`, `mul_real` from `(1, 0)`, left to right) is the product of their `H(jω)`, and the power formula is `Complex.normSq` of the response formula. |
| `analog::extrema_f64` | `analog.extrema_f64_spec` (and `analog.normalize_f64_eq`, `analog.stationary_f64_eq`, `analog.roots_f64_eq`, `analog.keep_f64_eq`, `analog.extremum_f64_eq`, `analog.is_finite3_eq`, `analog.exponent_eq`, `analog.larger_eq`, `analog.balance_eq`) | `Analog/ExtremaF64.lean` | Never fails, for any section, and returns exactly `extremaOf_f64`: no extremum when a coefficient is not finite, and otherwise, from the scaled section `z = normal_f64 s`: with `e` the exponent of a coefficient (libm's `ilogb`; `-100000` for a zero), `k = freqExp_f64 s` is `(e(d0) - e(d2))/2` rounded down when neither is a zero, else `e(d1) - e(d2)` when neither is, else `e(d0) - e(d1)` when neither is, else the same of the numerator, else 0; `m = numExp_f64 s` and `n = denExp_f64 s` are the largest of `e(n2) + 2k`, `e(n1) + k`, `e(n0)` and of `e(d2) + 2k`, `e(d1) + k`, `e(d0)`; `scaledSection_f64 s` has `n2` scaled by `2^(2k-m)`, `n1` by `2^(k-m)`, `n0` by `2^-m`, and `d2`, `d1`, `d0` the same with `n` for `m`, through libm's `scalbn` (wrapping `i32` arithmetic). On its coefficients, with `c = n0 * d2 - n2 * d0`: `p2 = (n2 * d1 - n1 * d2) * (n2 * d1 + n1 * d2) + 2.0 * ((n2 * d2) * c)`, `p1 = -2.0 * (c * (n2 * d0 + n0 * d2))` and `p0 = (n1 * d0 - n0 * d1) * (n1 * d0 + n0 * d1) + 2.0 * ((n0 * d0) * c)` (`statCoefs_f64`); the candidate roots `statRoots_f64`: when `p2 == 0` and `p1 != 0`, `ua = -p0 / p1`, a peak when `p1 < 0`; when `p2 != 0` and `disc = p1 * p1 - 4.0 * (p2 * p0) > 0`, with `r = sqrt(disc)` and `q = -0.5 * (p1 + r)` if `p1 ≥ 0`, `-0.5 * (p1 - r)` if not, `ua = q / p2`, a peak when `p1 ≥ 0`, and `ub = p0 / q`, a peak when not; a missing root is 0; a root is kept when `u > 0` and `u` is finite (`keepRoot_f64`); the kept roots, `ub` first only when both are kept and `ub < ua`, each with `v = sqrt(u)`, `w = scalbn(v, k)` and `power = scalbn(sectionPower_f64 z.s v, 2(m - n))` (`extremumAt_f64`), and unused entries `w = 0`, `power = 0`, `is_peak = false`; each operation in binary64, `sqrt`, `ilogb` and `scalbn` unknown functions. |
| `analog::extrema_f64`, `extrema_f32` | `analog.extrema_f64_of_not_finite`, `analog.extrema_f32_of_not_finite` | `Analog/ExtremaF64.lean`, `Analog/ExtremaF32.lean` | With a NaN or infinite coefficient, `count = 0`. |
| `analog::extrema_f64` | `analog.scaledSection_f64_small`, `analog.statCoefs_f64_finite`, `analog.extrema_f64_disc_finite` (with `analog.Within_f64.mul`, `.add`, `.sub`, `analog.scaledQuad_small`, `analog.scalbn_within`, `analog.coefExp_f64_range`, `analog.balance_i32_range`, `analog.sizeExp_f64_range`, `analog.wrap_small`) | `Analog/ExtremaRangeF64.lean` | **Nothing overflows on the way to the roots.** For a section of finite coefficients, the six scaled coefficients are finite and at most 2 in size, the computed `p2`, `p1` and `p0` are finite and at most `2^7`, and `p1 * p1 - 4.0 * (p2 * p0)` is finite. Hypotheses about libm (unknown functions; hypotheses, not axioms): `IlogbBounds_f64` (`ilogb` of a finite `x` of nonzero value is an `e` from `-1074` to `1023` with `\|x\| < 2^(e+1)`) and `ScalbnRounds_f64` (`scalbn(x, n)` for finite `x` with `\|x·2^n\| ≤ 2^1023` is finite, of value `x·2^n` rounded to nearest). |
| `analog::extrema_f32` | `analog.extrema_f32_spec` | `Analog/ExtremaF32.lean` | Never fails, for any section, and returns exactly `extremaOf_f64` of the section with its coefficients converted to binary64, each `w` and `power` converted to binary32 (`castToFloat_real`, `castToFloat32_real`). |
| (peaks and dips, exact arithmetic) | `analog.normSq_transfer_real_eq_poly`, `analog.power_real_eq_poly`, `analog.deriv_num_eq_statPoly`, `analog.hasDerivAt_powerPoly`, `analog.sign_deriv_powerPoly`, `analog.statPoly_root_strictLocalMax`, `analog.statPoly_root_strictLocalMin`, `analog.allPass_statPoly_eq_zero` (and the helpers `analog.hasDerivAt_quad`, `analog.strictLocalMax_of_deriv`, `analog.statPoly_near_root`, `analog.powerPoly_near_root`, `analog.normSq_transfer_real_sqrt`) | `Analog/ExtremaExact.lean` | For a section with real coefficients and `u = ω²`: for every real `ω`, `\|H(jω)\|²` (`Complex.normSq` of `transfer_real` at `s = jω`) and `power_real` are both `N(ω·ω)/D(ω·ω)`, with `N(u) = N2·u² + N1·u + N0` (`polyN`; `N2 = n2·n2`, `N1 = n1·n1 - 2·(n2·n0)`, `N0 = n0·n0`) and `D(u)` the same from `d2`, `d1`, `d0` (`polyD`). For every `u`, `N'(u)·D(u) - N(u)·D'(u) = P(u) = p2·u² + p1·u + p0` (`statPoly`), with `p2 = N2·D1 - N1·D2`, `p1 = 2·(N2·D0 - N0·D2)` and `p0 = N1·D0 - N0·D1` (`statP2_real`, `statP1_real`, `statP0_real`). Where `D(u) ≠ 0`, `N/D` has derivative `P(u)/D(u)²` at `u`, whose sign (`SignType.sign`) is that of `P(u)`. When `D(v) > 0` for every `v > 0`, a root `u > 0` of `P` with `2·p2·u + p1 < 0` is a strict local maximum of `v ↦ \|H(j√v)\|²` (every `v ≠ u` close enough to `u` gives a smaller value: `Filter.Eventually` on `𝓝[≠] u`), and one with `2·p2·u + p1 > 0` a strict local minimum. For the all-pass `(1, -1/q, 1)/(1, 1/q, 1)` (`cookbook.allPass_real q`), `P(u) = 0` for every `u` and `q`. |
| (the code's roots, exact arithmetic) | `analog.extremaQ_real_ne_zero`, `analog.quadRoot1_real_isRoot`, `analog.quadRoot2_real_isRoot`, `analog.statDeriv_quadRoot1_neg_iff`, `analog.statDeriv_quadRoot2_eq_neg`, `analog.linRoot_real_isRoot` (and `analog.extremaQ_real_ofReal`, `analog.discSqrt_sq`, `analog.extremaQ_real_sq`) | `Analog/ExtremaExact.lean` | With `disc = p1·p1 - 4·(p2·p0)`, `r = √disc` and `q = -(1/2)·(p1 + r)` if `p1 ≥ 0`, `-(1/2)·(p1 - r)` if not (`extremaQ_real`), `q` is `complex.quadQ_real` for `b = p1` and this `r`, so these follow from the general quadratic's theorems in `Complex/RootsExact.lean`: for `p2 ≠ 0` and `disc > 0`, `q ≠ 0`; for `p2 ≠ 0` and `disc ≥ 0`, `q/p2` (`quadRoot1_real`) is a root of `p2·u² + p1·u + p0`, and for `p2 ≠ 0` and `disc > 0` so is `p0/q` (`quadRoot2_real`); for `p2 ≠ 0` and `disc > 0`, `2·p2·(q/p2) + p1 < 0` exactly when `p1 ≥ 0`, and `2·p2·(p0/q) + p1 = -(2·p2·(q/p2) + p1)`; for `p1 ≠ 0`, `p1·(-p0/p1) + p0 = 0`. |
| (the code's formulas and scaling, exact arithmetic) | `analog.statCoefs_real_eq`, `analog.statPoly_scaled`, `analog.power_real_scaled` | `Analog/ExtremaExact.lean` | On real numbers, the code's formulas for `p2`, `p1` and `p0` are `statP2_real`, `statP1_real` and `statP0_real`, for every section. For the section `(a·r²·n2, a·r·n1, a·n0)/(b·r²·d2, b·r·d1, b·d0)` (`scaleSection_real r a b s`): its `P(u)` is `(a·b·r)²` times that of `s` at `r²·u`, and, for `b ≠ 0`, its `power_real` at `w` is `(a/b)²` times that of `s` at `r·w`. |
| (low-pass peak, exact arithmetic) | `analog.lowPass_statPoly_eq`, `analog.lowPass_root_pos_iff`, `analog.lowPass_peak_power`, `analog.lowPass_peak_strictLocalMax` (and the helper `analog.lowPass_q_facts`) | `Analog/ExtremaExact.lean` | For the low-pass `(0, 0, 1)/(1, 1/q, 1)` (`cookbook.lowPass_real q`): `P(u) = -2·(u - (1 - 1/(2q²)))` for every `u` and `q`; for `q > 0`, `u₀ = 1 - 1/(2q²)` is positive exactly when `q > 1/√2`; for `q > 1/√2`, `\|H(j√u₀)\|² = q²/(1 - 1/(4q²))` and `u₀` is a strict local maximum of `v ↦ \|H(j√v)\|²`. |
| `analog::fractional_slope_f64` | `analog.fractional_slope_f64_spec` (and `analog.length_slopeSections_f64`) | `Analog/SlopeF64.lean` | Never fails, for any arguments, and returns `n_pairs / 2 + n_pairs % 2`. When `out` is shorter than that, `out` is unchanged; otherwise its first sections become `slopeSections_f64` and the rest are unchanged. With `t = pow(r, -alpha)` (`slopeT_f64`), `P_k = w_first * pow(r, castNat_f64 k)` (`poleAt_f64`), `Z_k = P_k * t` (`zeroAt_f64`) and `c = 1.0 / (t * t)`, section `i < n_pairs / 2` is `pairSection_f64` of `k = 2i`: `(c, c * (Z_k + Z_(k+1)), c * (Z_k * Z_(k+1)))` over `(1.0, P_k + P_(k+1), P_k * P_(k+1))`; when `n_pairs` is odd, the last is `singleSection_f64` of `k = n_pairs - 1`: `(0.0, 1.0 / t, (1.0 / t) * Z_k)` over `(0.0, 1.0, P_k)`; each operation in binary64, libm's `pow` the unknown function `libm.powModel_f64`. |
| `analog::fractional_slope_slope_f64` | `analog.fractional_slope_slope_f64_eq` | `Analog/SlopeF64.lean` | Never fails, and returns exactly `slopeSum_f64`: from `0.0`, for `k = 0 .. n_pairs-1` in order, `s + (w2 / (w2 + Z_k * Z_k) - w2 / (w2 + P_k * P_k))` with `w2 = w * w` and `P_k`, `Z_k` as in the row above. |
| `analog::fractional_slope_f64` | `analog.fractional_slope_f64_flat` (and `complex.mul_one_f64`, `complex.one_mul_f64`, `complex.unpack_one_f64`, `complex.one_div_one_f64` in `Complex/BridgeF64.lean`) | `Analog/SlopeF64.lean` | **Flat.** `x * 1.0 = x` and `1.0 * x = x` as Lean floats for every `x` (bit for bit, except that the model has a single NaN). So when `pow(r, -alpha)` returns exactly `1.0` (libm's `pow(x, ±0)` returns 1: a property of the code, not proved; checked by the tests), every section of `slopeSections_f64` has `n2 = d2`, `n1 = d1` and `n0 = d0` as Lean floats, for every `w_first`, `r` and `n_pairs`. |
| `analog::fractional_slope_f64` | `analog.poleAt_f64_pos`, `analog.zeroAt_f64_pos` (and `analog.real_mul_pos_f64` in `Analog/BridgeF64.lean`; `analog.pos_of_rounded`, real numbers, in `Analog/Basic.lean`) | `Analog/SlopeF64.lean` | **Positive.** When `P_k` is finite and the exact product of the values of `w_first` and `pow(r, castNat_f64 k)` is at least `2η = 2⁻¹⁰⁷⁴` (the smallest subnormal number), the value of `P_k` is positive; the same for `Z_k` from the values of `P_k` and `t`. |
| `analog::fractional_slope_f32`, `fractional_slope_slope_f32` | the `_f32` versions of the four rows above (`analog.fractional_slope_f32_spec`, `analog.length_slopeSections_f32`, `analog.fractional_slope_slope_f32_eq`, `analog.fractional_slope_f32_flat`, `complex.mul_one_f32`, `complex.one_mul_f32`, `complex.unpack_one_f32`, `complex.one_div_one_f32`, `analog.poleAt_f32_pos`, `analog.zeroAt_f32_pos`, `analog.real_mul_pos_f32`) | `Analog/SlopeF32.lean`, `Analog/BridgeF32.lean`, `Complex/BridgeF32.lean` | The same in binary32, with libm's `powf` (`libm.powModel_f32`), `castNat_f32`, and `2η = 2⁻¹⁴⁹`. |
| (constant-slope sections, exact arithmetic) | `analog.slopeSections_real_dc`, `analog.pairSection_real_factor`, `analog.singleSection_real_factor`, `analog.slopeSection_real_stable`, `analog.poleAt_real_pos`, `analog.zeroAt_real_pos`, `analog.inv_slopeT_sq_real`, `analog.inv_slopeT_real`, `analog.slope_real_interleave_falling`, `analog.slope_real_interleave_rising` (and `analog.power_real_zero_of_eq`, `analog.re_neg_of_add_eq_zero` in `Analog/Exact.lean`) | `Analog/SlopeExact.lean` | The sections on real numbers (`slopeSections_real`, the formulas of the code with every operation exact and `pow(r, x) = r^x`): `t = r^(-α)`, `P_k = W·r^k`, `Z_k = P_k·t`. For `W > 0` and `r > 0`: every `P_k` and `Z_k` is positive; every section's `H(0)` is 1, so the product of the sections' `H(0)` and the cascade's power formula at `ω = 0` are 1; a pair section's denominator is `(s + P_k)(s + P_(k+1))` and its numerator `c·(s + Z_k)(s + Z_(k+1))`, the first-order one's `s + P_k` and `g·(s + Z_k)`, for every complex `s` (with `c = 1/(t·t) = r^(2α)` and `g = 1/t = r^α`); every complex root of every section's denominator has a negative real part. For `W > 0` and `r > 1`: `P_k < Z_k < P_(k+1)` when `-1 < α < 0`, and `P_k < Z_(k+1) < P_(k+1)` when `0 < α < 1`. |
| `analog::shelf_sections_needed` | `analog.shelf_sections_needed_spec` | `Analog/ShelfF64.lean` | Never fails, and returns `order / 2 + order % 2`. |
| `analog::butterworth_low_shelf_f64` | `analog.butterworth_low_shelf_f64_spec` (and `analog.length_shelfSections_f64`, the loop spec `analog.butterworth_low_shelf_f64_loop_spec`) | `Analog/ShelfF64.lean` | Never fails, for any arguments, and returns `order / 2 + order % 2`. When `out` is shorter than that, `out` is unchanged; otherwise its first sections become `shelfSections_f64` and the rest are unchanged. With `n = castNat_f64 order`, `v = pow(10, gain_db / (20 * n))` (`shelfV_f64`) and `d1_i = 2 * sin(castNat_f64 (2i + 1) * PI / (2 * n))` (`shelfD1_f64`), section `i < order / 2` is `shelfPair_f64`: `(1.0, d1_i * v, v * v)` over `(1.0, d1_i, 1.0)`; when `order` is odd, the last is `shelfSingle_f64`: `(0.0, 1.0, v)` over `(0.0, 1.0, 1.0)`; each operation in binary64, libm's `pow` and `sin` the unknown functions `libm.powModel_f64` and `libm.sinModel_f64`. |
| `analog::butterworth_low_shelf_f64` | `analog.butterworth_low_shelf_f64_flat` | `Analog/ShelfF64.lean` | **Flat.** When `pow(10, gain_db / (20 * n))` returns exactly `1.0` (libm's `pow(10, ±0)` returns 1: a property of the code, not proved; checked by the tests), every section of `shelfSections_f64` has `n2 = d2`, `n1 = d1` and `n0 = d0` as Lean floats (bit for bit, except that the model has a single NaN), for every `order`. |
| `analog::butterworth_low_shelf_f32` | the `_f32` versions of the two rows above (`analog.butterworth_low_shelf_f32_spec`, `analog.length_shelfSections_f32`, `analog.butterworth_low_shelf_f32_loop_spec`, `analog.butterworth_low_shelf_f32_flat`) | `Analog/ShelfF32.lean` | The same in binary32, with `libm.powModel_f32` and `libm.sinModel_f32` standing for libm's `powf` and `sinf`. |
| (Butterworth shelf, exact arithmetic) | `analog.shelfV_real_eq`, `analog.shelfV_real_pow`, `analog.shelfSection_real_dc`, `analog.shelfSections_real_dc`, `analog.shelfSections_real_tendsto`, `analog.shelfSin_real_pos`, `analog.shelfSection_real_stable` (and the helpers `analog.mem_shelfSections_real`, `analog.prod_shelfSections_real`, `analog.re_neg_of_quadratic_eq_zero`) | `Analog/ShelfExact.lean` | The sections on real numbers for a gain `g` and an order `M` (`shelfSections_real`): with `v = g^(1/M)` (the real power) and `c_i = sin((2i + 1)π/(2M))`, `(s² + 2·c_i·v·s + v²)/(s² + 2·c_i·s + 1)` for `i < M/2`, then `(s + v)/(s + 1)` when `M` is odd. `10^(G/(20·M))` is `v` for `g = 10^(G/20)`. `H(0)` is `v²` for a second-order section and `v` for the first-order one; for `g ≥ 0` and `M ≠ 0`, `v^M = g` and the product of the sections' `H(0)` is `g`. For every `g` and `M`: the product of the sections' `H(s)` tends to 1 as `\|s\| → ∞`; `c_i > 0` for `i < M/2`; every complex root of every section's denominator has a negative real part. |
| (Butterworth shelf magnitude, exact arithmetic) | `analog.shelfSections_real_power`, `analog.shelfSections_real_power_corner`, `analog.butterworth_prod` (and the helpers `analog.pow_add_pow_eq_prod_exp`, `analog.prod_range_pairs`, `analog.shelfSection_real_denAt_ne`) | `Analog/ShelfExact.lean` | For `g ≥ 0`, `M ≠ 0` and every real `ω`: the squared magnitude of the product of the sections' `H(jω)`, and the cascade's power formula, are both `(ω^(2M) + g²)/(ω^(2M) + 1)`, so `(g² + 1)/2` at `ω = 1`. It rests on the Butterworth identity, for real `V` and `ω`: `Π_{i < M/2} ((V² - ω²)² + (2·c_i·V·ω)²)`, times `V² + ω²` when `M` is odd, is `ω^(2M) + V^(2M)`. |
| `analog::lp_to_lp_f64`, `lp_to_hp_f64` | `analog.lp_to_lp_f64_spec`, `analog.lp_to_hp_f64_spec` (and `analog.lp_section_f64_eq`, `analog.hp_section_f64_eq`, the loop specs `analog.lp_to_lp_f64_loop_spec`, `analog.lp_to_hp_f64_loop_spec`) | `Analog/TransformF64.lean` | Never fail, for any arguments, and return `proto.len()`. When `out` is shorter than that, `out` is unchanged; otherwise its first sections become `lpSection_f64 s w0` (or `hpSection_f64 s w0`) of each prototype section `s`, in order, and the rest are unchanged: `(n2, n1 * w0, n0 * w0 * w0) / (d2, d1 * w0, d0 * w0 * w0)`; for the high-pass, `(0, n0, n1 * w0) / (0, d0, d1 * w0)` when `n2 == 0` and `d2 == 0`, else `(n0, n1 * w0, n2 * w0 * w0) / (d0, d1 * w0, d2 * w0 * w0)`. |
| `analog::bp_sections_needed_f64`, `lp_to_bp_f64` | `analog.bp_sections_needed_f64_spec`, `analog.lp_to_bp_f64_spec` (and `analog.bp_first_f64_eq`, `analog.bp_factors_f64_eq`, `analog.bp_second_f64_eq`, the loop specs `analog.bp_sections_needed_f64_loop_spec`, `analog.lp_to_bp_f64_loop_spec`, the counting facts `analog.length_bpSection_f64`, `analog.bpLen_f64_le`, `analog.bpCount_f64_le`, `analog.bpCount_f64_take_succ`, `analog.bpCount_f64_take_le`, `analog.length_flatMap_bpSection_f64`, and `analog.set2_append_drop`) | `Analog/TransformF64.lean` | Never fail, for any arguments (libm modeled, through `complex.quad_roots_f64_eq`). Both return `bpNeeded_f64`: `usize::MAX` when `proto.len() > usize::MAX / 2`, else 1 per first-order section (`n2 == 0` and `d2 == 0`) and 2 per other. When `out` is shorter than that, or `proto.len() > usize::MAX / 2`, `out` is unchanged; otherwise its first sections become `lpToBp_f64 proto w0 q`, with `b = w0 / q` and `w2 = w0 * w0`: `bpFirst_f64` of a first-order section and the two sections `bpSecond_f64` of any other (the formulas in the module documentation of `src/analog.rs`), in order, and the rest are unchanged. |
| `analog::sections_from_poles_f64` | `analog.sections_from_poles_f64_spec` (and `analog.pole_section_f64_eq`, the loop spec `analog.sections_from_poles_f64_loop_spec`) | `Analog/TransformF64.lean` | Never fails, for any arguments, and returns `poles.len()`. When `out` is shorter than that, `out` is unchanged; otherwise its first sections become `polesSections_f64`: section `i` is `poleSection_f64` of `poles[i]`, a pair when `i < pairs` (`pairs = poles.len() - 1` when `real_pole_last` and `poles.len() > 0`, else `poles.len()`), with a zero `zeros[i]` when `i < zeros.len()`, its numerator times `gain` when `i = 0`; the rest are unchanged. |
| `analog::lp_to_lp_f32` … `sections_from_poles_f32` | the `_f32` versions of the three rows above (`analog.lp_to_lp_f32_spec`, `analog.lp_to_hp_f32_spec`, `analog.bp_sections_needed_f32_spec`, `analog.lp_to_bp_f32_spec`, `analog.sections_from_poles_f32_spec`, and their helpers) | `Analog/TransformF32.lean` | The same in binary32. |
| (frequency transforms, exact arithmetic) | `analog.lpSection_real_transfer`, `analog.hpSection_real_transfer`, `analog.bpFirst_real_transfer`, `analog.bpFactors_real_prod`, `analog.bpSecond_real_transfer`, `analog.bpRoots_isExact_of_quad`, `analog.bpFirst_real_axis`, `analog.bpSecond_real_axis`, `analog.poleSection_real_pair_den`, `analog.poleSection_real_zero_num`, `analog.poleSection_real_real_den`, `analog.gainNum_real_transfer` (and the helpers `analog.transfer_real_eq_of_mul`, `analog.transfer_real_mul_eq_of_mul`, `analog.mul_conj_sub`, `analog.root_sum_of_factor`, `analog.bpSubst_axis`) | `Analog/TransformExact.lean` | On real numbers, with `H_in` the prototype section's `transfer_real` and `H_out` the output's, for every complex `s`: the low-pass section has `H_out(s) = H_in(s/w0)` for `w0 ≠ 0`, where the prototype's denominator at `s/w0` is nonzero; the high-pass `H_out(s) = H_in(w0/s)` for `w0 ≠ 0` and `s ≠ 0`, first- and second-order, where it is nonzero at `w0/s`; for `b ≠ 0` and `s ≠ 0`, with `S = (s² + w2)/(b·s)`, where it is nonzero at `S`, a first-order section's band-pass section has `H_out(s) = H_in(S)` (`w2 = w0·w0`), and a second-order section with `d2 ≠ 0` gives two sections with `H_X(s)·H_Y(s) = H_in(S)` when `r1`, `r2` are exact roots of the denominator's quadratic and, when `r1` is not real, `ρ1`, `ρ2` exact roots of `x² - r1·b·x + w2` (`BpRoots.IsExact`; the same for the numerator when `n2 ≠ 0`); for `c2 ≠ 0`, the exact quadratic formula's roots, with `t`, `τ` square roots of the two discriminants, are such roots. At `s = jω`, with `b = w0/q` and `w2 = w0·w0`, for `ω`, `w0`, `q` nonzero, they equal `H_in(j·q·(ω/w0 - w0/ω))` where the prototype's denominator there is nonzero. From poles: a pair's denominator is `(s - p)(s - conj p)`, a pair's numerator with a zero `z` is `(s - j·z)(s + j·z)`, the real pole's denominator is `s - Re p`, and, where `H` is defined, multiplying the numerator by `g` multiplies `H` by `g`. Lean's division by zero gives zero, so the theorems also hold, trivially, where a denominator is zero. |
| `analog::band_edges_f64`, `q_from_edges_f64`, `octaves_from_q_f64`, `q_from_octaves_f64` | `analog.band_edges_f64_eq`, `analog.q_from_edges_f64_eq`, `analog.octaves_from_q_f64_eq`, `analog.q_from_octaves_f64_eq` | `Analog/BandF64.lean` | Never fail, for any arguments, and return exactly, each operation in binary64: `(w0 / k, w0 * k)` with `k = sqrt(1 + h * h) + h` (`bandRatio_f64 q`) and `h = 1 / (2 * q)` (`bandH_f64 q`); `(w0, w0 / (w2 - w1))` with `w0 = sqrt(w1) * sqrt(w2)`; `(2 / LN_2) * asinh(1 / (2 * q))`; and `1 / (2 * sinh((LN_2 / 2) * bw))`, with `LN_2` the constant `core.f64.consts.LN_2` and libm's `sqrt`, `asinh` and `sinh` the unknown functions `libm.sqrtModel_f64`, `libm.asinhModel_f64` and `libm.sinhModel_f64`. |
| `analog::band_edges_f64` | `analog.band_edges_f64_order` (and `analog.bandRatio_f64_facts`, `analog.isFinite_div_of_one_le_f64`, `analog.one_le_roundAt_f64`, `analog.real_two_mul_f64`) | `Analog/BandF64.lean` | **Order.** For finite `w0` and `q` of positive value, when `2 * q`, `1 + h * h` and `w0 * k` are finite, and if `sqrt` returns a finite number of value at least 1 for every finite argument of value at least 1 (`SqrtGeOne_f64`; a hypothesis, not an axiom): `k ≥ 1`, `w0 / k` is finite, and `0 ≤ w0 / k ≤ w0 ≤ w0 * k`, in value. |
| `analog::band_edges_f64` | `analog.band_edges_f64_error` (and `analog.sqrtGeOne_of_rounded_f64`; on real numbers, `analog.bandRatio_error`, `analog.edge_low_error`, `analog.edge_high_error`, `analog.round_step`, `analog.sqrt_error` in `Analog/BandExact.lean`) | `Analog/BandF64.lean` | **Error.** Under the same conditions on `w0` and `q`, of values `W` and `Q`, and if `sqrt` is correctly rounded (`complex.SqrtRounded_f64`; a hypothesis, not an axiom): with `K = √(1 + H²) + H`, `H = 1/(2Q)`, `k` is within `5u·K` of `K`, `w0 / k` within `7u·(W/K) + η` of `W/K`, and `w0 * k` within `7u·(W·K) + η` of `W·K` (`u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`). |
| `analog::band_edges_f32` … `q_from_octaves_f32` | the `_f32` versions of the three rows above (`analog.band_edges_f32_eq`, `analog.q_from_edges_f32_eq`, `analog.octaves_from_q_f32_eq`, `analog.q_from_octaves_f32_eq`, `analog.band_edges_f32_order`, `analog.band_edges_f32_error`, and their helpers) | `Analog/BandF32.lean` | The same in binary32, with libm's `sqrtf`, `asinhf` and `sinhf` (`libm.sqrtModel_f32`, `libm.asinhModel_f32`, `libm.sinhModel_f32`), `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. |
| (band edges, exact arithmetic) | `analog.bandRatio_real_eq_exp`, `analog.bandEdges_real_lt`, `analog.bandEdges_real_mul`, `analog.bandEdges_real_sub`, `analog.bandEdges_real_octaves`, `analog.octavesFromQ_real_cookbook`, `analog.qFromOctaves_octavesFromQ_real`, `analog.octavesFromQ_qFromOctaves_real`, `analog.qFromEdges_bandEdges_real`, `analog.bandEdges_qFromEdges_real` (and the helpers `analog.bandRatio_real_pos`, `analog.one_lt_bandRatio_real`, `analog.bandRatio_real_sub_inv`, `analog.half_log_two_mul_octaves`, `analog.sqrt_mul_sqrt_of_mul_eq_sq`) | `Analog/BandExact.lean` | The four formulas on real numbers (`bandEdges_real`, `qFromEdges_real`, `octavesFromQ_real`, `qFromOctaves_real`), with `k = bandRatio_real q` and the edges `w1 = w0/k`, `w2 = w0·k`. For every `q`, `k = e^(arsinh(1/(2q)))`. For `w0 > 0` and `q > 0`, `0 < w1 < w0 < w2`. For every `w0` and `q`, `w1·w2 = w0²` and `w2 - w1 = w0/q`; for `w0 ≠ 0`, `log2(w2/w1) = (2/ln 2)·arsinh(1/(2q))`, the bandwidth `BW` in octaves; and `1/q = 2·sinh((ln 2/2)·BW)`. The conversions undo each other: `q` to octaves and back, and octaves to `q` and back, for every real number; `(w0, q)` to edges and back, for `w0 > 0` and `q > 0`; edges to `(w0, q)` and back, for `0 < w1 < w2`. (Lean's division by zero gives zero, so at `q = 0` or `BW = 0` these say nothing useful.) |
| (sections at the band edges, exact arithmetic) | `analog.bandEdges_real_proto`, `analog.bpFirst_real_at_edges`, `analog.bpSecond_real_at_edges`, `analog.cookbook.bandPassPeak_real_at_edges`, `analog.cookbook.bandPassSkirt_real_at_edges`, `analog.cookbook.notch_real_at_edges`, `analog.cookbook.peaking_real_at_edges`, `analog.cookbook.peaking_real_db_at_edges` (and the helper `analog.cookbook.bandEdges_one_sq`) | `Analog/BandExact.lean` | For `w0 > 0` and `q > 0`, `q·(ω/w0 - w0/ω)` is `-1` at `ω = w1` and `1` at `ω = w2`. So the band-pass section of a first-order section (`n2 = d2 = 0`), and the product of the two of a second-order section (`d2 ≠ 0` and exact roots, as for `bpSecond_real_axis`), with center `w0` and quality factor `q`, equal `H_in(-j)` at `s = j·w1` and `H_in(j)` at `s = j·w2`, where the prototype's denominator there is nonzero. For the Cookbook's sections, at either edge `ω` of `w0 = 1`, for `q > 0`: each band-pass has `\|H(jω)\|² = \|H(j)\|²/2`, the notch `\|H(jω)\|² = 1/2`, and the peaking EQ, for `a > 0`, `\|H(jω)\|² = a²`, with `10·log10(\|H(jω)\|²)` half of `10·log10(\|H(j)\|²)`. |
| `analog::cookbook::low_pass_f64` … `high_shelf_f64`, `q_from_shelf_slope_f64` | `analog.cookbook.low_pass_f64_eq`, `high_pass_f64_eq`, `band_pass_skirt_f64_eq`, `band_pass_peak_f64_eq`, `notch_f64_eq`, `all_pass_f64_eq`, `peaking_f64_eq`, `low_shelf_f64_eq`, `high_shelf_f64_eq`, `q_from_shelf_slope_f64_eq` | `Analog/CookbookF64.lean` | Never fail, and return exactly, with `k = 1 / q`, `a = libm.powModel_f64 10 (gain_db / 40)` and `ks = libm.sqrtModel_f64 a / q`, the sections `(n2, n1, n0) / (d2, d1, d0)`: low-pass `(0, 0, 1) / (1, k, 1)`, high-pass `(1, 0, 0) / (1, k, 1)`, band-passes `(0, 1, 0) / (1, k, 1)` (constant skirt gain) and `(0, k, 0) / (1, k, 1)` (constant 0 dB peak gain), notch `(1, 0, 1) / (1, k, 1)`, all-pass `(1, -k, 1) / (1, k, 1)`, peaking EQ `(1, a / q, 1) / (1, 1 / (a * q), 1)`, low shelf `(a, a * ks, a * a) / (a, ks, 1)` and high shelf `(a * a, a * ks, a) / (1, ks, a)`; and `1 / libm.sqrtModel_f64 ((a + 1 / a) * (1 / slope - 1) + 2)` for `q_from_shelf_slope_f64`; each operation in binary64, in that order and grouping. `libm.powModel_f64` and `libm.sqrtModel_f64` are unknown functions standing for libm's `pow` and `sqrt`. |
| `analog::cookbook::all_pass_f64`, `notch_f64`, `peaking_f64` | `analog.cookbook.all_pass_f64_num_eq_den`, `analog.cookbook.notch_f64_num`, `analog.cookbook.peaking_f64_num_eq_den` (and `complex.one_mul_f64` in `Complex/BridgeF64.lean`) | `Analog/CookbookF64.lean` | **Exact facts.** For every `q`, the all-pass section has `n1 = -d1`, `n2 = d2` and `n0 = d0`, and the notch's numerator is `(1, 0, 1)` (`0` is `+0`), as Lean floats. When `libm.powModel_f64 10 (gain_db / 40) = 1` (as an exact `pow` gives for `gain_db = 0`), for every `q`, the peaking EQ's `n2`, `n1`, `n0` equal its `d2`, `d1`, `d0` as Lean floats (`1.0 * x` is `x` for every `x`). |
| `analog::cookbook::low_pass_f32` … `q_from_shelf_slope_f32` | the `_f32` versions of the two rows above (`analog.cookbook.low_pass_f32_eq` … `analog.cookbook.q_from_shelf_slope_f32_eq`, `analog.cookbook.all_pass_f32_num_eq_den`, `analog.cookbook.notch_f32_num`, `analog.cookbook.peaking_f32_num_eq_den`) | `Analog/CookbookF32.lean` | The same in binary32, with `libm.powModel_f32` and `libm.sqrtModel_f32` standing for libm's `powf` and `sqrtf`. |
| (Cookbook sections, exact arithmetic) | `analog.cookbook.normSq_transfer_real_axis`, `analog.cookbook.normSq_transfer_real_at_j`, `analog.transfer_real_zero` (in `Analog/Exact.lean`), `analog.cookbook.tendsto_transfer_real_atTop` | `Analog/CookbookExact.lean` | For any section with real coefficients and real `ω`: `\|H(jω)\|²` (`Complex.normSq`) is `((n0 - n2·ω²)² + (n1·ω)²)/((d0 - d2·ω²)² + (d1·ω)²)`, and `\|H(j)\|²` is `((n0 - n2)² + n1²)/((d0 - d2)² + d1²)`; `H(0) = n0/d0`; when `d2 ≠ 0`, `H(jω) → n2/d2` as `ω → ∞` (`Filter.atTop`). |
| (Cookbook sections, exact arithmetic) | `analog.cookbook.peaking_real_normSq_at_j`, `peaking_real_at_zero`, `tendsto_peaking_real_atTop`, `lowShelf_real_at_zero`, `tendsto_lowShelf_real_atTop`, `lowShelf_real_normSq_at_j`, `highShelf_real_at_zero`, `tendsto_highShelf_real_atTop`, `highShelf_real_normSq_at_j`, `notch_real_at_j`, `allPass_real_norm`, `bandPassPeak_real_norm_at_j`, `bandPassSkirt_real_norm_at_j`, `lowPass_real_norm_at_j`, `highPass_real_norm_at_j` (and the helpers `analog.cookbook.norm_eq_of_normSq_eq`, `analog.cookbook.exists_sq_of_pos`) | `Analog/CookbookExact.lean` | The sections above with real coefficients, exact `a` (the Cookbook's `A`) and `√a` (`Real.sqrt`): `lowPass_real q` … `highShelf_real q a`. The peaking EQ has `\|H(j)\|² = a⁴` (for `a ≠ 0`, `q ≠ 0`), `H(0) = 1` and `H(jω) → 1`. The low shelf has `H(0) = a²`, `H(jω) → 1` (for `a ≠ 0`) and `\|H(j)\|² = a²` (for `a > 0`, `q ≠ 0`); the high shelf `H(0) = 1` (for `a ≠ 0`), `H(jω) → a²` and `\|H(j)\|² = a²` (for `a > 0`, `q ≠ 0`). The notch has `H(j) = 0`, for every `q`. For `q ≠ 0`, the all-pass has `\|H(jω)\| = 1` for every real `ω`, and the 0 dB band-pass `\|H(j)\| = 1`; for `q > 0`, the other band-pass, the low-pass and the high-pass have `\|H(j)\| = q`. |
| `prototype::butterworth_f64` | `prototype.butterworth_f64_spec` (and `prototype.pole_count_eq`, `prototype.pair_angle_f64_eq`, `prototype.real_f64_negOne`, `Prototype/SpecF64.lean`; `prototype.length_butterworthPoles_f64`, the loop spec `prototype.butterworth_f64_loop_spec`) | `Prototype/ButterworthF64.lean` | Never fails, for any arguments. When `n = 0` or `poles` has fewer than `n / 2 + n % 2` entries, `poles` is unchanged and the result is `0`. Otherwise the result is `1` and the first `n / 2 + n % 2` entries become `butterworthPoles_f64 n`: for `i < n / 2`, `(-(libm.sinModel_f64 θ), libm.cosModel_f64 θ)` with `θ = PI * castNat_f64 (2 * i + 1) / (2 * castNat_f64 n)` (`pairAngle_f64`; `PI` is `core.f64.consts.PI`, multiplication first), each operation in binary64, then, for odd `n`, exactly `(-1, 0)`; the rest are unchanged. |
| `prototype::butterworth_f32` | `prototype.butterworth_f32_spec` (and `prototype.length_butterworthPoles_f32`, the loop spec `prototype.butterworth_f32_loop_spec`; `prototype.real_f32_negOne`, `Prototype/SpecF32.lean`) | `Prototype/ButterworthF32.lean` | Never fails, for any arguments. For `n ≥ 1` and `poles` long enough, it returns `1` and writes `butterworthPoles_f64 n`, each converted to binary32 (`complex.cnarrow`, `complex.cnarrow_real`), the rest unchanged; otherwise it returns `0` and `poles` is unchanged. |
| (Butterworth poles, exact arithmetic) | `prototype.norm_butterworthPole_real`, `prototype.butterworthPole_real_re_neg`, `prototype.butterworthPole_real_im_pos`, `prototype.butterworthPole_real_re_lt`, `prototype.butterworthPole_real_eq_exp`, `prototype.butterworthPole_real_reflect`, `prototype.butterworthPole_real_middle` (and `prototype.butterworthPole_real_eq_I_mul_exp`; `prototype.pairAngle_real_pos`, `prototype.pairAngle_real_lt_half_pi`, `prototype.pairAngle_real_lt`, `prototype.pairAngle_real_reflect`, `prototype.pairAngle_real_middle`, `prototype.cos_pairAngle_real_pos`, `prototype.sin_pairAngle_real_lt`, `Prototype/Basic.lean`) | `Prototype/ButterworthExact.lean` | The formula with real `sin` and `cos`, `p_i = -sin θ_i + j·cos θ_i` with `θ_i = π·(2i + 1)/(2n)` (`butterworthPole_real`): `\|p_i\| = 1`; for `i < n / 2`, `Re p_i < 0` and `Im p_i > 0`, and `Re p_k < Re p_i` for `i < k < n / 2`; for `n ≥ 1`, `p_i = e^(j·(2k + n - 1)·π/(2n))` with `k = i + 1`; for `i < n`, `p_(n-1-i)` is the conjugate of `p_i`; and for odd `n`, `p_(n/2) = -1`. |
| (Butterworth response, exact arithmetic) | `prototype.butterworth_real_prod`, `prototype.butterworth_real_transfer_mul_neg`, `prototype.butterworth_real_power` (and `prototype.poleProd_real_eq_prod`, `prototype.poleProd_real_axis_normSq`, `Prototype/Basic.lean`) | `Prototype/ButterworthExact.lean` | For `n ≥ 1` and every complex `s`, the product of `(s - p_i)·(-s - p_i)` over all `n` poles is `1 + (-s²)^n`. With `H(s)` one over the product of `(s - p_i)·(s - conj p_i)` for `i < n / 2`, times `s - p_(n/2)` for odd `n` (`butterworthTransfer_real`, the layout the code writes), `H(s)·H(-s) = 1/(1 + (-s²)^n)`, and `\|H(jω)\|² = 1/(1 + ω^(2n))` for every real `ω`. Lean's division by zero gives zero, so the first also holds, trivially, where a denominator is zero. For any poles with `p_(n-1-i)` the conjugate of `p_i`, the product in that layout is the product of `s - p_i` over all `n` poles, and at `s = jω` its squared magnitude is the product of `(s - p_i)·(-s - p_i)`. |
| `prototype::chebyshev1_f64` | `prototype.chebyshev1_f64_spec` (and `prototype.ripple_factor_f64_eq`, `Prototype/SpecF64.lean`; `prototype.length_chebyshev1Poles_f64`, the loop spec `prototype.chebyshev1_f64_loop_spec`) | `Prototype/ChebyshevF64.lean` | Never fails, for any arguments. When `n = 0` or `poles` has fewer than `n / 2 + n % 2` entries, `poles` is unchanged and the result is `0`. Otherwise, each operation in binary64, with `eps = libm.sqrtModel_f64 (libm.expm1Model_f64 (ripple_db * LN_10 / 10))` (`rippleFactor_f64`; `LN_10` is `core.f64.consts.LN_10`), `a = libm.asinhModel_f64 (1 / eps) / castNat_f64 n` (`chebyshev1A_f64`), `sh = libm.sinhModel_f64 a`, `ch = libm.coshModel_f64 a` and `θ = pairAngle_f64 n i`: the first `n / 2 + n % 2` entries become `chebyshev1Poles_f64 n ripple_db`, `(-(sh * libm.sinModel_f64 θ), ch * libm.cosModel_f64 θ)` for `i < n / 2` (`chebyshevPole_f64`), then, for odd `n`, `(-sh, 0)`; the rest are unchanged; and the result is `chebyshev1Gain_f64 n ripple_db`: `1` for odd `n` or `1 / libm.sqrtModel_f64 (1 + eps * eps)` for even `n`, times `re * re + im * im` of each pair's pole, in index order, then, for odd `n`, times `-(-sh)`. |
| `prototype::chebyshev2_f64` | `prototype.chebyshev2_f64_spec` (and `prototype.length_chebyshev2Poles_f64`, `prototype.length_chebyshev2Zeros_f64`, the loop spec `prototype.chebyshev2_f64_loop_spec`) | `Prototype/ChebyshevF64.lean` | Never fails, for any arguments. When `n = 0`, `poles` has fewer than `n / 2 + n % 2` entries or `zeros` fewer than `n / 2`, both are unchanged and the result is `0`. Otherwise, with `a = libm.asinhModel_f64 (rippleFactor_f64 stop_db) / castNat_f64 n` (`chebyshev2A_f64`), `sh`, `ch` and `θ` as above, `(pr, pi) = (-(sh * libm.sinModel_f64 θ), ch * libm.cosModel_f64 θ)` and `m = pr * pr + pi * pi`: the first entries of `poles` become `chebyshev2Poles_f64 n stop_db`, `(pr / m, pi / m)` for `i < n / 2`, then, for odd `n`, `(-(1 / sh), 0)`; the first `n / 2` of `zeros` become `chebyshev2Zeros_f64 n`, `1 / libm.cosModel_f64 θ`; the rest are unchanged; and the result is `chebyshev2Gain_f64 n stop_db`: `1`, times `(re * re + im * im) / (w * w)` of each pair's pole and zero `w`, in index order, then, for odd `n`, times `-(-(1 / sh))`. |
| `prototype::chebyshev1_f32`, `chebyshev2_f32` | `prototype.chebyshev1_f32_spec`, `prototype.chebyshev2_f32_spec` (and `prototype.length_chebyshev1Poles_f32`, `prototype.length_chebyshev2Poles_f32`, `prototype.length_chebyshev2Zeros_f32`, the loop specs `prototype.chebyshev1_f32_loop_spec`, `prototype.chebyshev2_f32_loop_spec`) | `Prototype/ChebyshevF32.lean` | As the two rows above, with the level converted to binary64 (`castToFloat_real`), and each pole, each zero and the gain of the binary64 design converted to binary32 (`castToFloat32_real`). |
| (Chebyshev poles, exact arithmetic) | `prototype.chebyshevPole_real_re_neg`, `prototype.chebyshevPole_real_im_pos`, `prototype.chebyshevPole_real_re_lt`, `prototype.chebyshevPole_real_ellipse`, `prototype.chebyshevPole_real_reflect`, `prototype.chebyshevPole_real_middle`, `prototype.chebyshevPole_real_T_sq`, `prototype.chebyshevPole_real_prod`, `prototype.chebyshevPole_real_normSq` (and `prototype.chebyshevPole_real_eq_cos`, `prototype.chebyshevPole_real_add`, `prototype.chebyshevPole_real_injOn`, `prototype.cos_nat_mul_pairAngle_real`; `prototype.pairAngle_real_lt_pi`, `prototype.cos_pairAngle_real_pos`, `prototype.sin_pairAngle_real_lt`, `Prototype/Basic.lean`) | `Prototype/ChebyshevExact.lean` | For the poles both types are built from, `p'_i = -sinh a·sin θ_i + j·cosh a·cos θ_i` (`chebyshevPole_real`), with `θ_i = π·(2i + 1)/(2n)` and `T_n` the Chebyshev polynomial of the first kind (Mathlib's): for `a > 0`, `Re p'_i < 0` for `i < n`, and `Re p'_k < Re p'_i` for `i < k < n / 2`; `Im p'_i > 0` for `i < n / 2`; for `a ≠ 0`, `(Re p'_i/sinh a)² + (Im p'_i/cosh a)² = 1`; for `i < n`, `p'_(n-1-i)` is the conjugate of `p'_i`; for odd `n`, `p'_(n/2) = -sinh a`; for `n ≥ 1`, `T_n(-j·p'_i)² = -sinh(n·a)²`; and for `n ≥ 1` and `a ≠ 0`, `4^(n-1)` times the product of `(s - p'_i)·(-s - p'_i)` over all `n` poles is `T_n(-j·s)² + sinh(n·a)²` for every complex `s`. |
| (Chebyshev type I, exact arithmetic) | `prototype.chebyshev1Pole_real_root`, `prototype.chebyshev1Pole_real_re_neg`, `prototype.chebyshev1Gain_real_eq`, `prototype.chebyshev1_real_power`, `prototype.chebyshev1_real_pass_band`, `prototype.chebyshev1_real_edge` (and `prototype.chebyshevT_real_zero_sq`, `prototype.poleGain_real_chebyshev_sq`, `prototype.arsinh_div_pos`, `prototype.sinh_nat_mul_arsinh_div`; `prototype.rippleFactor_real_pos`, `prototype.rippleFactor_real_power`, `prototype.poleGain_real_eq`, `prototype.poleGain_real_pos`, `Prototype/Basic.lean`) | `Prototype/ChebyshevExact.lean` | For `n ≥ 1` and `ε > 0`, with the poles `p_i = p'_i` for `a = arsinh(1/ε)/n` (`chebyshev1Pole_real`): each is a root of `1 + ε²·T_n(-j·s)²`, with `Re p_i < 0` for `i < n`; the gain by the code's formula (`chebyshev1Gain_real`) is `1/(2^(n-1)·ε)`; and with `H` the gain over the denominator from the poles in the layout the code writes (`chebyshev1Transfer_real`), `\|H(jω)\|² = 1/(1 + ε²·T_n(ω)²)` for every real `ω`, which is between `1/(1 + ε²)` and 1 for `\|ω\| ≤ 1` and `1/(1 + ε²)` at `ω = 1`. The ripple factor `ε = sqrt(e^(db·ln 10/10) - 1)` (`rippleFactor_real`) is positive for `db > 0`, and `1/(1 + ε²) = 10^(-db/10)` for `db ≥ 0`. `T_n(0)²` is 0 for odd `n` and 1 for even `n`. |
| (Chebyshev type II, exact arithmetic) | `prototype.chebyshev2Pole_real_eq`, `prototype.chebyshev2Pole_real_eq_inv`, `prototype.chebyshev2Pole_real_reflect`, `prototype.chebyshev2Pole_real_middle`, `prototype.chebyshev2Pole_real_re_neg`, `prototype.chebyshev2Pole_real_im_pos`, `prototype.chebyshev2Pole_real_re_lt`, `prototype.chebyshev2Pole_real_root`, `prototype.chebyshev2Zero_real_root`, `prototype.one_lt_chebyshev2Zero_real`, `prototype.chebyshev2_real_zero`, `prototype.chebyshev2_real_at_zero`, `prototype.chebyshev2_real_power`, `prototype.chebyshev2_real_stop_band`, `prototype.chebyshev2_real_edge` (and `prototype.chebyshev2Pole_real_middle_im`, `prototype.chebyshev2Gain_real_eq`, `prototype.chebyshevT_real_sq_eq_prod`; `prototype.zeroProd_real_zero`, `Prototype/Basic.lean`) | `Prototype/ChebyshevExact.lean` | For `e > 0`, with `p'_i` for `a = arsinh(e)/n`: the pole `p_i = p'_i/\|p'_i\|²` (`chebyshev2Pole_real`) is one over the conjugate of `p'_i`, so `p_i = 1/p'_(n-1-i)` for `i < n`, and `p_(n-1-i)` is the conjugate of `p_i`; for odd `n`, `p_(n/2) = -1/sinh a`; `Im p_i > 0` for `i < n / 2`; `Re p_i < 0` for `i < n`, `Re p_k < Re p_i` for `i < k < n / 2`, and each `p_i`, `i < n`, is a root of `1 + (1/e)²·T_n(-1/(j·s))²`. The zeros `±j·w_i`, `w_i = 1/cos θ_i` (`chebyshev2Zero_real`), have `T_n(1/w_i) = 0` for `n ≥ 1` and `w_i > 1` for `i < n / 2`. With `H` from the gain by the code's formula, these zeros and these poles in the layout the code writes (`chebyshev2Transfer_real`): `H(±j·w_i) = 0` for `i < n / 2`; `H(0) = 1`; and for `n ≥ 1`, `\|H(jω)\|² = T_n(1/ω)²/(T_n(1/ω)² + e²)` for every real `ω ≠ 0`, which is at most `1/(1 + e²)` for `\|ω\| ≥ 1` and equal to it at `ω = 1`. |
| `prototype::elliptic_f64` | `prototype.elliptic_f64_spec` (and `prototype.degree_f64_eq`, `prototype.theta_sums_f64_eq`, `prototype.landen_f64_eq`, `prototype.elliptic_pair_f64_eq`, `prototype.length_ellipticPoles_f64`, `prototype.length_ellipticZeros_f64`, the loop specs `prototype.theta_sums_f64_loop_spec`, `prototype.landen_f64_loop_spec`, `prototype.elliptic_f64_loop_spec`) | `Prototype/EllipticF64.lean` | Never fails, for any arguments. When `n = 0`, `poles` has fewer than `n / 2 + n % 2` entries or `zeros` fewer than `n / 2`, both are unchanged and the result is `0`. Otherwise, each operation in binary64: with `t = ellipticDegree_f64 n ripple_db stop_db` (the ripple factor `ep`, the moduli `k1`, `k1p`, `k`, `kp` and the quarter periods `kk1`, `kk`, from the nome `ellipticNome_f64` and the sums `theta_f64` of the theta series), `o = ellipticOffset_f64 n t` (`special.jacobiVal_f64` at `landenVal_f64 ep k1 k1p * (kk / (n * kk1))`, modulus `kp`, complementary modulus `k`) and `v = ellipticPoint_f64 n t i` (at `kk * (n - (2 * i + 1)) / n`, modulus `k`, complementary modulus `kp`), the first entries of `poles` become `ellipticPoles_f64 n ripple_db stop_db`, `(-(v.cn * v.dn * (o.sn * o.cn) / den), v.sn * o.dn / den)` with `den = o.cn * o.cn + (k * v.sn * o.sn) * (k * v.sn * o.sn)` for `i < n / 2`, then, for odd `n`, `(-(o.sn / o.cn), 0)`, the `0` exact; the first `n / 2` of `zeros` become `ellipticZeros_f64 n ripple_db stop_db`, `1 / (k * v.sn)`; the rest are unchanged; and the result is `ellipticGain_f64 n ripple_db stop_db`: `1` for odd `n` or `1 / libm.sqrtModel_f64 (1 + ep * ep)` for even `n`, times `(re * re + im * im) / (w * w)` of each pair's pole and zero `w`, in index order, then, for odd `n`, times `-(-(o.sn / o.cn))`. |
| `prototype::elliptic_selectivity_f64` | `prototype.elliptic_selectivity_f64_spec` | `Prototype/EllipticF64.lean` | Never fails, for any arguments, and returns `0` for `n = 0` and otherwise the `k` of `ellipticDegree_f64 n ripple_db stop_db`, from which `elliptic_f64` computes the poles and zeros. |
| (loops of the elliptic prototype) | `prototype.thetaSteps_f64_le`, `prototype.landenSteps_f64_le` | `Prototype/EllipticF64.lean` | The loop over the theta series takes `thetaSteps_f64 q ≤ 32` steps, the first number of steps at which `q^(m²)` as computed is a zero, or 32; the Landen loop takes `landenSteps_f64 ≤ 16`, the first at which `(mp * t) * (mp * t) <= 0.5 * EPSILON`, or 16. |
| `prototype::elliptic_f32`, `elliptic_selectivity_f32` | `prototype.elliptic_f32_spec`, `prototype.elliptic_selectivity_f32_spec` (and `prototype.length_ellipticPoles_f32`, `prototype.length_ellipticZeros_f32`, the loop spec `prototype.elliptic_f32_loop_spec`) | `Prototype/EllipticF32.lean` | As the rows above for `elliptic_f64` and `elliptic_selectivity_f64`, with the two levels converted to binary64 (`castToFloat_real`), and each pole, each zero, the gain and `k` of the binary64 design converted to binary32 (`castToFloat32_real`). |
| (one Landen step, exact arithmetic) | `prototype.landenTan_real_eq` | `Prototype/EllipticExact.lean` | For `-π/2 < φ < π/2`, `0 ≤ m ≤ 1` and `m² + m'² = 1`, with `t = tan φ`: `tan((φ + arcsin(m·sin φ))/2) = (1 + m)·t/(1 + √(1 + (m'·t)²))`, the formula the loop uses for the tangent of the angle after an ascending Landen step. |
| (elliptic pole, exact arithmetic) | `prototype.ellipticPole_real_eq_sn`, `prototype.ellipticPole_real_middle`, `prototype.ellipticPole_real_re_neg`, `prototype.ellipticPole_real_im_pos` (and `prototype.ellipticPole_real_den_pos`) | `Prototype/EllipticExact.lean` | For arbitrary real `k`, `s`, `c`, `d`, `s₁`, `c₁`, `d₁`, with the formula `(-c·d·s₁·c₁ + j·s·d₁)/(c₁² + (k·s·s₁)²)` (`ellipticPole_real`): for `c₁ ≠ 0` the denominator is positive and the formula is `j·(s·C·D + S·c·d)/(1 - k²·s²·S²)` with `S = j·s₁/c₁`, `C = 1/c₁`, `D = d₁/c₁`, the addition theorem for `sn` after Jacobi's imaginary transformation (DLMF 22.8.1 and Table 22.6.1); with `s = 0`, `c = d = 1` it is `-s₁/c₁`; its real part is negative when `c`, `d`, `s₁` and `c₁` are above 0, and its imaginary part is positive when `s`, `c₁` and `d₁` are. |
| `fft_real::trig_len`, `init_trig_f64` | `fft_real.trig_len_eq`, `fft_real.init_trig_f64_ok`, `fft_real.init_trig_f64_eq`, `fft_real.init_trig_f64_invalid`, `fft_real.trigEntry_f64_level` (and `fft_real.init_level_f64_spec`) | `FftReal/Spec.lean`, `FftReal/SpecF64.lean` | Never fail, for any arguments. `trig_len n` is `trigLen n`: `n/2 - 4` for `n ≥ 16`, else 0. When `n = 2^bits` with `bits ≤ 30` (`ValidSize`) and `trig` has at least `trigLen n` entries, `init_trig_f64` returns `true`, entry `k < trigLen n` becomes `trigEntry_f64 k`, and the others are unchanged. With `len` the largest power of two at most `k + 4`, `trigEntry_f64 k` is `libm.cosModel_f64 (castNat_f64 (k + 4 - len) * (PI / castNat_f64 (len * 2)))` (`PI` is `core.f64.consts.PI`), in binary64, in that order; it does not depend on `n`. So entry `2^(l-1) - 4 + i`, for `l ≥ 3` and `i < 2^(l-1)`, is the `cos` of `i * (PI / (2^(l-1) * 2))`. For any other sizes it returns `false` and `trig` is unchanged. |
| `fft_real::forward_f64`, `inverse_f64` | `fft_real.forward_f64_ok`, `fft_real.forward_f64_eq`, `fft_real.forward_f64_invalid`, `fft_real.inverse_f64_ok`, `fft_real.inverse_f64_eq`, `fft_real.inverse_f64_invalid` (and `fft_real.size_bits_spec`, `fft_real.next_reversed_spec`, `fft_real.SQRT2_2_F64_eq`, the pass specs `fft_real.direct_pass_1_2_f64_spec`, `direct_pass_3_f64_spec`, `direct_pass_n_f64_spec`, `direct_block_f64_spec`, `direct_block_f64_loop_spec`, `forward_f64_loop_spec`, and the `inverse` ones) | `FftReal/SpecF64.lean`, `FftReal/Spec.lean` | Never fail, for any arguments. Sizes are valid (`Valid`) when the input has `n = 2^bits` elements with `bits ≤ 30`, the output exactly `n`, `scratch` at least `n` and `trig` at least `trigLen n`. Then they return `true`, and the output is `fft_real.forward` or `fft_real.inverse` (`FftReal/Basic.lean`) of the input and the table: the passes written out in the documentation of `src/fft_real.rs`, each operation in binary64 in that grouping, with `√2/2` the binary64 number of bits `0x3FE6A09E667F3BCD` and `2` the binary64 number 2. `scratch` is unchanged when `n < 8`, and its elements from `n` on always are. When the sizes are not valid they return `false`, and the output and `scratch` are unchanged. |
| `fft_real::rescale_f64` | `fft_real.rescale_f64_ok`, `fft_real.rescale_f64_eq`, `fft_real.rescale_f64_exact` (and `fft_real.rescaleFactor_two_pow_f64`, `mid_side.genericFormat_div_two_pow` in `MidSide/Basic.lean`) | `FftReal/SpecF64.lean`, `FftReal/BridgeF64.lean` | Never fails, for any slice, and multiplies every element by `rescaleFactor_f64 n = 1.0 / castNat_f64 n` (`n` the slice's length), in binary64. When `n = 2^bits` with `bits ≤ 30`: a finite element of value `X` becomes a finite one of value exactly `X / n`, provided `X / n` is 0 or at least `2⁻¹⁰²²` in size (the smallest normal number). |
| `fft_real::forward_f64`, `inverse_f64` | `fft_real.forward_f64_neg`, `fft_real.inverse_f64_neg` (and `fft_real.preserved_isNeg_f64`, `fft_real.isNeg_f64_iff`; for any kind of number, `fft_real.forward_rel`, `fft_real.inverse_rel`; for Lean's float model, `fft_real.negUpToZero_add`, `negUpToZero_sub`, `negUpToZero_mul`, `negUpToZero_pack`) | `FftReal/NegF64.lean`, `FftReal/Neg.lean` | **Negation.** For valid sizes and one table, whatever its values: when the second input is the first with every element negated, both calls return `true`, and each output of the second is the negation of the same output of the first as Lean floats (bit for bit, except that the model has a single NaN), or both are zeros, of any signs (`IsNeg_f64`). |
| `fft_real::init_trig_f32`, `forward_f32`, `inverse_f32`, `rescale_f32` | the `_f32` versions of the four rows above (`fft_real.init_trig_f32_eq` … `fft_real.inverse_f32_neg`; there is no `trigEntry_f32_level`) | `FftReal/SpecF32.lean`, `FftReal/BridgeF32.lean`, `FftReal/NegF32.lean` | The same in binary32. The table's entry `k` is `trigEntry_f64 k` rounded to binary32 (`Float.castToFloat32`), and the factor of `rescale_f32` is `rescaleFactor_f64 n` rounded to binary32; `√2/2` is the binary32 number of bits `0x3F3504F3`. `rescale_f32_exact` has `2⁻¹²⁶` for `2⁻¹⁰²²`. |
| (the FFT in exact arithmetic) | `fft_real.forward_real_eq_dft`, `fft_real.inverse_real_forward`, `fft_real.inverse_real_dft`, `fft_real.forward_real_inverse` | `FftReal/Exact.lean` | **The passes are the DFT.** `fft_real.forward` and `fft_real.inverse` on real numbers, with `√2/2` and `2` exact and a table of exact cosines (`ExactTable trig bits`: entry `2^(l-1) - 4 + i` is `cos(i·π/2^l)` for `3 ≤ l < bits` and `i < 2^(l-1)`), for every `n = 2^bits`, any `bits`. With `X[k] = Σ_{p<n} x[p]·e^(-j2πkp/n)` (`dft_real`), output `k` of the forward transform is `Re X[k]` for `k ≤ n/2` and `-Im X[k - n/2]` for `n/2 < k < n` (`dftLayout_real`). The inverse of the forward transform of `x`, and so the inverse of `dftLayout_real` of `x`, is `n·x`; the forward transform of the inverse of any `f` is `n·f`. |
| `convolution::set_filter_f64` | `convolution.set_filter_f64_ok`, `convolution.set_filter_f64_eq`, `convolution.set_filter_f64_invalid` (and `convolution.partitions_spec`, `convolution.load_partition_f64_spec`) | `Convolution/SpecF64.lean`, `Convolution/Spec.lean` | Never fails, for any arguments. Sizes are valid (`ValidFilter`) when `block` is `B = 2^b` with `b ≤ 29`, `spectra` has `P·K` elements with `P ≥ 1` and `K = 2·B`, `h` at most `P·B`, `time` exactly `K`, `scratch` at least `K` and `trig` at least `trigLen K`. Then it returns `true`, and value `k < K` of partition `p < P` of `spectra` becomes `filterSpectra`: value `k` of `fft_real.forward` of `h[p·B], …, h[p·B + B - 1]` (`0.0` past the end of `h`) followed by `B` zeros, times `rescaleFactor_f64 K = 1.0 / K`, in binary64. When the sizes are not valid it returns `false`, and `spectra`, `time` and `scratch` are unchanged. |
| `convolution::set_filter_f64` | `convolution.set_filter_f64_exact` | `Convolution/BridgeF64.lean` | **Dividing by `K` is exact.** For valid sizes, when a value of a partition's transform is finite with real value `v`, and `v / K` is 0 or at least `2⁻¹⁰²²` in size (the smallest normal number), the stored value is finite and exactly `v / K`. |
| `convolution::reset_f64` | `convolution.reset_f64_ok`, `convolution.reset_f64_eq` (and `convolution.clear_f64_spec`) | `Convolution/SpecF64.lean` | Never fails, for any arguments. Every element of `input` and `fdl` becomes `0.0`, and `slot` becomes 0. |
| `convolution::process_f64` | `convolution.process_f64_ok`, `convolution.process_f64_eq`, `convolution.process_f64_invalid` (and `convolution.stream_partitions_spec`, `convolution.previous_slot_spec`, and the specs of the steps, `convolution.push_block_f64_spec` to `convolution.copy_output_f64_spec`) | `Convolution/SpecF64.lean`, `Convolution/Spec.lean` | Never fails, for any arguments. Sizes are valid (`ValidStream`) when `audio` has `B = 2^b` elements with `b ≤ 29`, `fdl` and `spectra` `P·K` each with `P ≥ 1`, `input`, `acc` and `time` `K` each, `scratch` at least `K` and `trig` at least `trigLen K`. Then it returns `true`; `input` becomes its old second half followed by `audio` (`pushBlock`); `slot` becomes `s = prevSlot slot P`, the slot before `slot mod P`, going round; the `K` values of `fdl` from `s·K` on become `fft_real.forward` of the new `input` (`storeSlot`), the others are unchanged; and `audio[i]` becomes `filterOut`: value `B + i` of `fft_real.inverse` of the products of partitions `0, …, P - 1`, added in that order (`spectrumSum`). Partition `p`'s product is `binProduct` of slot `(s + p) mod P` of the new `fdl` and partition `p` of `spectra`, with `mulRe = xr * hr - xs * hs` and `mulIm = xr * hs + xs * hr`: the steps written out in the documentation of `src/convolution.rs`, each operation in binary64 in that grouping. When the sizes are not valid it returns `false` and changes nothing. |
| `convolution::reset_f64`, then `process_f64` for each block | `convolution.process_f64_calls` (and `convolution.process_f64_step`; and, for any kind of number, `convolution.StateAfter.step`, `convolution.pushBlock_frame`, `convolution.delayLine_step`) | `Convolution/SpecF64.lean`, `Convolution/Basic.lean` | **The delay line.** Let `input` and `fdl` have valid lengths for `B = 2^b` and `P ≥ 1`, and make `n` calls with blocks of `B` samples and one `trig`, each on the state the call before left, the first on that of `reset_f64`. If every call returns `true`, then after `j ≤ n` calls slot `(slot + p) mod P` of `fdl` holds exactly the forward transform of the input buffer of the call `p` before the last, and zeros for `p ≥ j` (`StateAfter`, `pastSpectrum`); that buffer is the call's block after the block before it, zeros before the first (`frame`). The output of each call is `filterOut` of those spectra. The filter's spectra may differ from call to call. |
| `convolution::process_crossfade_f64` | `convolution.process_crossfade_f64_ok`, `convolution.process_crossfade_f64_eq`, `convolution.process_crossfade_f64_invalid`, `convolution.process_crossfade_f64_eq_process` (and `convolution.crossfade_output_f64_spec`) | `Convolution/SpecF64.lean` | Never fails, for any arguments. Sizes are valid when they are for `process_f64` with either filter and its work buffers. Then it returns `true`, `input`, `fdl` and `slot` change as in `process_f64`, and `audio[i]` becomes `crossfade.linMix_f64 g` of the two filters' `filterOut`, with `g = castNat_f64 (i + 1) / castNat_f64 B` (`fadeGain_f64`): `y_new` when `g = 1`, otherwise `(1 - g) * y_old + g * y_new`, in binary64. When both calls of `process_f64` on the same state and block return `true`, `y_old` and `y_new` are their outputs, and the state left is the one either call leaves (`_eq_process`). When the sizes are not valid it returns `false` and changes nothing. |
| (the crossfade's weights) | `convolution.fadeGain_f64_exact`, `convolution.fadeGain_f64_last` | `Convolution/BridgeF64.lean` | For `B = 2^b` with `b ≤ 29` and `i < B`: `g` and `1 - g` are finite, with values exactly `(i + 1)/B` and `1 - (i + 1)/B`. At `i = B - 1`, `g` is the float `1`, so by `crossfade.linMix_f64_one` the output is `y_new`, whatever `y_old` is. |
| `convolution::*_f32` | the `_f32` versions of the rows above | `Convolution/SpecF32.lean`, `Convolution/BridgeF32.lean` | The same in binary32, with `2⁻¹²⁶` for `2⁻¹⁰²²` in `set_filter_f32_exact`, and `b ≤ 24` in `fadeGain_f32_exact`. |
| (convolution in exact arithmetic) | `convolution.filterOut_real_eq_convolution` (and `convolution.dft_circular`, `convolution.binProduct_real_dft`, `convolution.circular_real_partition`) | `Convolution/Exact.lean` | **The output is the convolution.** The steps on real numbers, with `√2/2` and `2` exact, a table of exact cosines (`ExactTable`) and the factor `1/K` exact, for every `B = 2^b`, any `b`, every `P ≥ 1` and every filter `h` that is 0 from `P·B` on: from silence, sample `i < B` of the output of call `j` (counting from 0) is `Σ_{m≤n} h[m]·x[n-m]` with `n = j·B + i` (`convolution_real`), `x` the whole input. On the way: the DFT of a circular convolution is the product of the DFTs, and `binProduct` is that product in the layout of `fft_real`. |
| `convolution::two_stage_sizes` | `convolution.two_stage.two_stage_sizes_eq`, `convolution.two_stage.two_stage_sizes_invalid` | `Convolution/TwoStage.lean` | When `block = 2^b` and `ratio = 2^r` with `r ≥ 1` and `b + r ≤ 29`, and `len` is at most half the largest `usize`: with `L = 2^(b+r)`, the lengths are `2·L` (`spectra`), `2·2^b` (`buffer`), `Q·2L` (`spectra_tail`), `2·L` (`buffer_tail`), `L` (`collect`) and `trigLen (2·L)` (`trig`), for a `Q ≥ 1` with `len ≤ L + Q·L`, and `Q` is 1 or `L + (Q - 1)·L < len`. Otherwise every length is 0. It never fails. |
| `convolution::set_filter_two_stage_f64` | `convolution.two_stage.set_filter_two_stage_f64_ok`, `convolution.two_stage.set_filter_two_stage_f64_eq`, `convolution.two_stage.set_filter_two_stage_f64_invalid` | `Convolution/TwoStageF64.lean` | Never fails, for any arguments. Sizes are valid (`ValidTwoStageFilter`) when, for some `R ≥ 2` and `Q ≥ 1`, `block` is `B` and `L = R·B`, both powers of two up to `2^29`, `spectra` has `R·2B` elements, `spectra_tail` `Q·2L`, `h` at most `L + Q·L`, `time` exactly `2B`, `time_tail` exactly `2L`, `scratch` at least `2L` and `trig` at least `trigLen (2L)`. Then it returns `true`, `spectra` becomes `filterSpectra` of `h[0], …, h[L-1]` in partitions of `B` (`headPart`), and `spectra_tail` that of `h[L], h[L+1], …` in partitions of `L` (`tailPart`), as for `set_filter_f64`. When the sizes are not valid it returns `false`, and the buffers are unchanged. |
| `convolution::reset_two_stage_f64` | `convolution.two_stage.reset_two_stage_f64_ok`, `convolution.two_stage.reset_two_stage_f64_eq` | `Convolution/TwoStageF64.lean` | Never fails, for any arguments. Every element of the buffers becomes `0.0`, and `slot`, `slot_tail` and `call` become 0. |
| `convolution::process_two_stage_f64` | `convolution.two_stage.process_two_stage_f64_ok`, `convolution.two_stage.process_two_stage_f64_eq`, `convolution.two_stage.process_two_stage_f64_invalid` (and `convolution.two_stage.two_stage_ratio_spec`, `convolution.two_stage.swap_block_f64_spec`, `convolution.two_stage.add_output_f64_spec`) | `Convolution/TwoStageF64.lean`, `Convolution/TwoStage.lean` | Never fails, for any arguments. Sizes are valid (`ValidTwoStage`) when they are for `process_f64` with `B` samples and `R ≥ 2` partitions, `collect` has `L = R·B` elements, and they are for `process_f64` with `collect` as the block and the buffers named `_tail`. Then it returns `true`. With `r = call mod R`: when `r = 0`, `y_tail` and the new second-stage state are what `process_f64` makes of `collect`; otherwise `y_tail` is `collect` and that state is unchanged. The first stage's state changes as in `process_f64` on `audio`, whose output there is `y`; `audio[i]` becomes `y[i] + y_tail[r·B + i]`; `collect` becomes `y_tail` with the block in place of samples `r·B, …, r·B + B - 1`; and `call` becomes `(r + 1) mod R`. When the sizes are not valid it returns `false` and changes nothing. |
| `convolution::reset_two_stage_f64`, then `process_two_stage_f64` for each block | `convolution.two_stage.process_two_stage_f64_calls` (and, for any kind of number, `convolution.two_stage.collectAt_step`, `convolution.two_stage.collectAt_zero`, `convolution.two_stage.tailRuns_succ`) | `Convolution/TwoStageF64.lean`, `Convolution/TwoStage.lean` | **The second stage is on time.** Let the state's buffers have valid lengths for `B = 2^b`, `R` a power of two and `Q ≥ 1`, and make `n` calls with blocks of `B` samples, one filter and one `trig`, each on the state the call before left, the first on that of `reset_two_stage_f64`. If every call returns `true`, then before call `j` (from 0), and after the last, `call = j mod R`; the first stage's state is `StateAfter` for `j` blocks of the input, and the second's for `⌈j/R⌉` blocks of `L` samples of the input delayed by `L` samples (`tailRuns`, `delayed`); and `collect` is `collectAt`: with `r = j mod R`, its first `r·B` samples are the last `r` blocks, and the rest are outputs of the second stage not used yet, or, when `r = 0`, the whole is the last `R` blocks (zeros before the first). Output sample `i` of call `j` is `filterOut` of the first stage's spectra plus sample `(j mod R)·B + i` of the second stage's run `j / R` (`tailOut_f64`). |
| `convolution::*_two_stage_f32` | the `_f32` versions of the rows above | `Convolution/TwoStageF32.lean` | The same in binary32. |
| (two stages in exact arithmetic) | `convolution.two_stage.output_real_eq_convolution` (and `convolution.two_stage.convolution_real_split`) | `Convolution/TwoStageExact.lean` | **The sum of the stages is the convolution.** In the setting of the row on convolution in exact arithmetic, with one table of exact cosines for the size `2L`, for every `B = 2^b`, `R = 2^r`, `Q ≥ 1` and every filter `h` that is 0 from `L + Q·L` on (`L = R·B`): the first stage's output for `h[0], …, h[L-1]`, plus the second stage's for the rest on the input delayed by `L` samples, at the places `process_two_stage_f64_calls` states, is `Σ_{m≤n} h[m]·x[n-m]` with `n = j·B + i`. |
| `fir_design::hann_periodic_f64` | `fir_design.hann_periodic_f64_ok`, `fir_design.hann_periodic_f64_eq` | `FirDesign/SpecF64.lean` | Never fails, for any slice. With `n` its length, entry `i` becomes `hann_f64 n i = 0.5 - 0.5 * libm.cosModel_f64 ((TAU * castNat_f64 i) / castNat_f64 n)` (`TAU` is `core.f64.consts.TAU`), in binary64, in that order. |
| `fir_design::linear_phase_f64` | `fir_design.linear_phase_f64_ok`, `fir_design.linear_phase_f64_eq`, `fir_design.linear_phase_f64_invalid` (and `fir_design.linear_phase_f64_loop_spec`, `fir_design.kernel_from_spectrum_f64_eq`, `fir_design.kernel_from_spectrum_f64_loop_spec`, `fir_design.kernel_from_spectrum_f64_invalid`, `fir_design.swap_halves_f64_spec`, `fir_design.swap_step`) | `FirDesign/SpecF64.lean`, `FirDesign/Basic.lean` | Never fails, for any arguments. Sizes are valid (`fir_design.Valid`) when the kernel has `n = 2^bits` taps with `1 ≤ bits ≤ 30`, `amplitude` has `n/2 + 1` elements, `window` and `spectrum` `n`, `scratch` at least `n` and `trig` at least `trigLen n`. Then it returns `true`, and tap `i` is `(t ((i + n/2) mod n) * m) * window[i]`, where `t` is `fft_real.inverse` of the target in the FFT's layout (`amplitude[k]` for `k ≤ n/2`, `+0` for `n/2 < k < n`) and the table, and `m = rescaleFactor_f64 n = 1.0 / castNat_f64 n` (`fir_design.linearPhase`), each operation in binary64 in that grouping. When the sizes are not valid it returns `false`, and the kernel and `scratch` are unchanged (`spectrum` keeps only its length). |
| `fir_design::from_response_f64` | `fir_design.from_response_f64_ok`, `fir_design.from_response_f64_eq`, `fir_design.from_response_f64_invalid` (and `fir_design.from_response_f64_loop_spec`) | `FirDesign/ResponseF64.lean` | Never fails, for any arguments. Sizes are valid (`fir_design.ValidResponse`) when those of `linear_phase_f64` are, with `re` in place of `amplitude`, and `im` has `n/2 + 1` elements. Then it returns `true`, and the kernel is computed as by `linear_phase_f64`, with this spectrum in the FFT's layout: `re[k]` for `k ≤ n/2` and `-im[k - n/2]` for `n/2 < k < n` (`fir_design.fromResponse`), each operation in binary64 in that grouping; `im[0]` and `im[n/2]` are not used. When the sizes are not valid it returns `false`, and the kernel and `scratch` are unchanged (`spectrum` keeps only its length). |
| `fir_design::from_response_f64`, `linear_phase_f64` | `fir_design.linear_phase_f64_eq_from_response` (and `fir_design.preserved_isSame_f64`, `fir_design.preserved_same_of_neg`, `fir_design.kernelOf_rel`) | `FirDesign/ResponseF64.lean`, `FirDesign/Basic.lean` | **A zero imaginary part.** For valid sizes, when `im[k]` is `+0` or `-0` for `1 ≤ k < n/2`, both functions return `true`, and each tap of `from_response_f64` is that of `linear_phase_f64` with `amplitude = re` and the same window, as a Lean float, or both are zeros (`fir_design.IsSame_f64`). |
| `fir_design::linear_phase_f64`, `from_response_f64` | `fir_design.mul_inv_n_f64_exact` | `FirDesign/BridgeF64.lean` | **Dividing by `n` is exact.** For `n = 2^bits` with `bits ≤ 30`, a finite `t` of value `X` times `rescaleFactor_f64 n` is finite with value exactly `X / n`, provided `X / n` is 0 or at least `2⁻¹⁰²²` in size (the smallest normal number). |
| `fir_design::hann_periodic_f32`, `linear_phase_f32`, `from_response_f32` | the `_f32` versions of the five rows above (`fir_design.hann_periodic_f32_ok` … `fir_design.mul_inv_n_f32_exact`) | `FirDesign/SpecF32.lean`, `FirDesign/ResponseF32.lean`, `FirDesign/BridgeF32.lean` | The same in binary32. Entry `i` of the window is `hann_f64 n i` rounded to binary32 (`Float.castToFloat32`), and the factor is `rescaleFactor_f64 n` rounded to binary32. `mul_inv_n_f32_exact` has `2⁻¹²⁶` for `2⁻¹⁰²²`. |
| (the linear-phase design in exact arithmetic) | `fir_design.linearPhase_real_dft`, `fir_design.linearPhase_real_dft_all`, `fir_design.linearPhase_real_dft_hann`, `fir_design.linearPhase_real_symm`, `fir_design.linearPhase_real_response` (and `fir_design.kernelOf_real_dft`, `fir_design.dft_real_hann`, `fir_design.centered_sums`, `fir_design.reversed_sums`, `fir_design.inverse_sums`, `fir_design.inverse_zeroPhase_sums`, `fir_design.inverse_zeroPhase_even`) | `FirDesign/Exact.lean` | `fir_design.linearPhase` on real numbers (`linearPhase_real`), with `√2/2`, `2` and `1/n` exact and a table of exact cosines (`ExactTable trig bits`), for every `n = 2^bits` with `bits ≥ 1`, target `a` and window `w`. **Without a window** (`w = 1`), the DFT (`dft_real`) of the kernel at bin `k ≤ n/2` is `(-1)^k·a[k]`, and at any `k` it is `(-1)^k` times the target extended evenly with period `n` (`evenAt_real`). **With the Hann window** (`hann_real n`), at `k ≤ n/2` it is `(-1)^k·(a[k]/2 + a[k-1]/4 + a[k+1]/4)`, with `a[1]` for `a[-1]` and `a[n/2-1]` for `a[n/2+1]`. **Symmetry:** when `w[n-i] = w[i]` for `0 < i < n`, tap `n - i` equals tap `i` for `0 < i < n`. **Delay:** when also `w[0] = 0`, for every real `ω`, `Σ_{i<n} kernel[i]·e^(-jωi)` is `e^(-jωn/2)` times the real number `Σ_{i<n} kernel[i]·cos(ω(i - n/2))`. |
| (the design from a complex response in exact arithmetic) | `fir_design.fromResponse_real_dft`, `fir_design.fromResponse_real_dft_all`, `fir_design.fromResponse_real_dft_hann`, `fir_design.responseAt_real_add`, `fir_design.responseAt_real_reflect` | `FirDesign/ResponseExact.lean` | `fir_design.fromResponse` on real numbers (`fromResponse_real`), with the same constants and table, for every `n = 2^bits` with `bits ≥ 1`. `H` (`responseAt_real`) is the target at any bin: `H[k] = re[k] + j·im[k]` for `1 ≤ k < n/2`, `H[0] = re[0]`, `H[n/2] = re[n/2]`, `H[n-k]` is the complex conjugate of `H[k]`, and `H` has period `n`. **Without a window**, the DFT of the kernel at any bin `k` is `(-1)^k·H[k]`. **With the Hann window**, it is `(-1)^k·(H[k]/2 + H[k-1]/4 + H[k+1]/4)`. |
| (the Hann window in exact arithmetic) | `fir_design.hann_real_zero`, `fir_design.hann_real_half`, `fir_design.hann_real_symm` | `FirDesign/Exact.lean` | `hann_real n i = 1/2 - 1/2·cos(2πi/n)` is 0 at `i = 0`, 1 at `i = n/2` for even `n > 0`, and has `hann_real n (n - i) = hann_real n i` for `i ≤ n`, `n > 0`. |
| `kaiser::beta_f64`, `order_f64` | `kaiser.beta_f64_eq`, `kaiser.order_f64_eq` (and `kaiser.usize_max_eq`, `kaiser.usize_max_lt`, `Kaiser/Basic.lean`) | `Kaiser/SpecF64.lean` | Never fail, for any arguments. `beta_f64 A` returns exactly `shape_f64 A`: `0.1102 * (A - 8.7)` if `A > 50.0`, else `0.5842 * libm.powModel_f64 d 0.4 + 0.07886 * d` with `d = A - 21.0` if `A ≥ 21.0`, else `0.0`. `order_f64 A dw` returns exactly `roundUp_f64 q` with `q = orderArg_f64 A dw = (A - 8.0) / (2.285 * dw)`: with `m` the translated `q as usize`, `m + 1` if `m` is below the largest `usize` and `castNat_f64 m < q`, else `m`. Each operation in binary64, in that order. |
| `kaiser::order_f64` | `kaiser.order_f64_ceil`, `kaiser.order_f64_zero`, `kaiser.order_f64_inf` (and `kaiser.roundUp_f64_eq`, `kaiser.roundUp_f64_zero`, `kaiser.castNat_floor_lt_iff_f64`, `kaiser.exists_nat_of_large_f64`; `kaiser.ceil_of_floor`, `kaiser.exists_nat_of_large`, `Kaiser/Basic.lean`; `special.lt_iff_real_f64`) | `Kaiser/BridgeF64.lean` | **The rounding up is exact.** With `q` as computed above: when `q` is finite, of value `Q`, the order is `⌈Q⌉₊` (`Q` rounded up to a whole number; 0 for a negative `Q`), or the largest `usize` if that is smaller; when the comparison `0 < q` is false (a NaN, `-∞`, a zero or a negative number) it is 0; when `q` is `+∞` it is the largest `usize`. |
| `kaiser::window_f64`, `low_pass_f64` | `kaiser.window_f64_eq`, `kaiser.low_pass_f64_eq` (and `kaiser.window_at_f64_eq`, `kaiser.ideal_at_f64_eq`, `kaiser.center_f64_beq_zero`, the loop specs `kaiser.window_f64_loop_spec`, `kaiser.low_pass_f64_loop_spec`) | `Kaiser/SpecF64.lean` | Never fail, for any arguments, and keep the slice's length `L`. With `m = L - 1`, `α = castNat_f64 m * 0.5` and `x = castNat_f64 i - α`: entry `i` of the window becomes exactly `windowEntry_f64 m β i`, which is `1.0` for `m = 0` and otherwise `i0_f64 (β * libm.sqrtModel_f64 t) / i0_f64 β` with `r = x / α` and `t = 1.0 - r * r` (`sqrtArg_f64 m i`); tap `i` of the filter becomes exactly `tap_f64 m wc β i = s * windowEntry_f64 m β i`, where, with `d = \|x\|`, `s` is `wc / PI` if `d == 0.0`, else `libm.sinModel_f64 (wc * d) / (PI * d)`. Each operation in binary64, in that order. |
| `kaiser::window_f64`, `low_pass_f64` | `kaiser.window_f64_symm`, `kaiser.low_pass_f64_symm` (and `kaiser.windowEntry_f64_reflect`, `kaiser.tap_f64_reflect`, `kaiser.sqrtArg_f64_reflect`, `kaiser.offset_f64_reflect`, `kaiser.real_center_f64`, `kaiser.real_offset_f64`, `kaiser.real_ratio_f64`, `kaiser.real_ratio_f64_ne_zero`, `kaiser.abs_neg_f64`, `kaiser.genericFormat_half_int_f64`; `kaiser.genericFormat_half_int`, `kaiser.reverse_map_range`, `Kaiser/Basic.lean`) | `Kaiser/BridgeF64.lean` | **Exact symmetry.** For a slice of length `L ≤ 2^53`, any `wc` and any `β`, the result is its own reverse: entries `i` and `L - 1 - i` are the same Lean float. |
| `kaiser::window_f64`, `low_pass_f64` | `kaiser.sqrtArg_f64_mem`, `kaiser.sqrtArg_f64_first`, `kaiser.sqrtArg_f64_last`, `kaiser.sqrtArg_f64_center`, `kaiser.low_pass_f64_center`, `kaiser.windowEntry_f64_center`, `kaiser.windowEntry_f64_first` (and `kaiser.real_ratio_sq_f64`, `kaiser.idealEntry_f64_center`, `kaiser.one_le_maxFinite_f64`) | `Kaiser/BridgeF64.lean` | **The argument of `sqrt`**, `t = sqrtArg_f64 m i` for `1 ≤ m ≤ 2^53` and `i ≤ m`, is finite with a value between 0 and 1, exactly `+0` for `i = 0` and `i = m`, and exactly 1 for `m = 2i`. **The center tap** of a slice of odd length `2c + 1 ≤ 2^53` is exactly `(wc / PI) * windowEntry_f64 (2c) β c`. That window entry is exactly 1 if `libm.sqrtModel_f64` gives 1 for 1 and `i0_f64 β` is finite; the window's entry 0, for `1 ≤ m ≤ 2^53`, is `1 / i0_f64 β` (one division) if `libm.sqrtModel_f64` gives `+0` for `+0` and `β` is finite. |
| `kaiser::beta_f32`, `order_f32` | the `_f32` versions of the first two rows above (`kaiser.beta_f32_eq`, `kaiser.order_f32_eq`, `kaiser.order_f32_ceil`, `kaiser.order_f32_zero`, `kaiser.order_f32_inf` and their helpers) | `Kaiser/SpecF32.lean`, `Kaiser/BridgeF32.lean` | The same in binary32, with `libm.powModel_f32` (libm's `powf`). |
| `kaiser::window_f32`, `low_pass_f32` | `kaiser.window_f32_eq`, `kaiser.low_pass_f32_eq` (and the loop specs `kaiser.window_f32_loop_spec`, `kaiser.low_pass_f32_loop_spec`) | `Kaiser/SpecF32.lean` | Never fail, for any arguments, and keep the slice's length `L`. With `m = L - 1`: entry `i` of the window becomes exactly `windowEntry_f32 m β i`, which is `windowEntry_f64 m β i` (above, in binary64) with `β` converted to binary64, rounded once to binary32; tap `i` of the filter becomes exactly `tap_f32 m wc β i`, which is `tap_f64 m wc β i` with `wc` and `β` converted, rounded once. |
| `kaiser::window_f32`, `low_pass_f32` | `kaiser.window_f32_symm`, `kaiser.low_pass_f32_symm`, `kaiser.low_pass_f32_center`, `kaiser.windowEntry_f32_center`, `kaiser.windowEntry_f32_first` | `Kaiser/BridgeF32.lean` | For a slice of length `L ≤ 2^53`, any `wc` and any `β`, the result is its own reverse. The center tap of a slice of odd length `2c + 1 ≤ 2^53` is `(wc / PI) * windowEntry_f64 (2c) β c`, computed in binary64 and rounded once to binary32. The window's center and first entries are those of the `f64` rows above, rounded once: exactly 1, and `1 / i0_f64 β` rounded, under the same hypotheses. |
| (Kaiser's `β`, exact arithmetic) | `kaiser.shape_real_nonneg`, `kaiser.shape_real_continuousAt_21`, `kaiser.shape_real_step_50`, `kaiser.shape_real_not_continuousAt_50` (and `kaiser.shapeMid_real_21`, `kaiser.continuous_shapeMid_real`, `kaiser.rpow_29_bounds`) | `Kaiser/Exact.lean` | With `β(A)` (`shape_real`) `0.1102·(A - 8.7)` for `A > 50`, `0.5842·(A - 21)^0.4 + 0.07886·(A - 21)` for `21 ≤ A ≤ 50` and 0 for `A < 21`: `β(A) ≥ 0` for every real `A`; `β` is continuous at 21, where both formulas give 0; at 50 the first formula is above the second by more than 0.017 and less than 0.019, so `β` is not continuous there. |
| (symmetric taps, exact arithmetic) | `kaiser.symm_response_real` | `Kaiser/Exact.lean` | For every `M`, real taps `h` with `h (M - i) = h i` for `i ≤ M`, and real `ω`: the response `Σ_{i=0}^{M} h i·e^(-jωi)` is `e^(-jωM/2)` times the real number `Σ_{i=0}^{M} h i·cos(ω·(i - M/2))`, a delay of `M/2` samples. |
| `stft::reset_f64`, `push_f64` | `stft.reset_f64_ok`, `stft.reset_f64_eq`, `stft.push_f64_ok`, `stft.push_f64_eq` (and `stft.push_f64_spec`, `stft.push_f64_loop_spec`, `stft.eq_take_append_drop`) | `Stft/SpecF64.lean`, `Stft/Basic.lean` | Never fail, for any arguments. `reset_f64` sets every element of the buffer to `+0` and `fill` to 0. For a buffer of `n` samples, with `s = min(fill, n)`, `push_f64` returns `t = min(n - s, input.length)`; the buffer becomes its first `s` elements, then the first `t` of the input, then its own elements from `s + t` on; and `fill` becomes `s + t`. |
| `stft::analyze_f64` | `stft.analyze_f64_ok`, `stft.analyze_f64_eq`, `stft.analyze_f64_invalid` (and `stft.valid_sizes_spec`, `stft.and_pred_eq_zero_iff`, `stft.apply_window_f64_spec`, `stft.abs_f64_eq`, `stft.magnitudes_f64_spec`, `stft.keep_newer_half_f64_spec`) | `Stft/SpecF64.lean`, `Stft/Spec.lean`, `Stft/Basic.lean` | Never fails, for any arguments. Sizes are valid (`stft.Valid`) when the buffer has `n = 2^bits` samples with `2 ≤ bits ≤ 30`, `window`, `frame` and `spectrum` `n`, `mag` `n/2 + 1`, `scratch` at least `n` and `trig` at least `trigLen n`. Then, if `fill ≥ n`, it returns `true`; `frame[i]` becomes `buffer[i] * window[i]`; `spectrum` becomes `f`, `fft_real.forward` of `frame` and the table; `mag[k]` becomes `absVal_f64 f[k] * edge` for `k = 0` and `k = n/2`, and `libm.sqrtModel_f64 (f[k] * f[k] + f[n/2 + k] * f[n/2 + k]) * inner` for `0 < k < n/2` (`stft.frameMag_f64`), each operation in binary64 in that grouping, where `absVal_f64 v` is `-v` if `v < 0` and else `v`, `edge = edge_f64 n = 2.0 / castNat_f64 n` and `inner = inner_f64 n = 4.0 / castNat_f64 n`; both halves of the buffer become its newer half; and `fill` becomes `n/2`. When `fill < n` or the sizes are not valid it returns `false`, and nothing changes. |
| `stft::reset_f64`, `push_f64`, `analyze_f64` (any calls) | `stft.run_f64_frames` (and `stft.call_f64_inv`, `stft.frameMag_congr`, `stft.magnitudes_congr`, `stft.Holds.push`, `stft.Holds.next`, `stft.Framed.push`, `stft.Framed.next`, `stft.frames_length`) | `Stft/SpecF64.lean`, `Stft/Basic.lean` | **Framing.** For valid sizes, any contents of the buffers and any `fill`: after `reset_f64`, any list of calls of `push_f64`, each with any input, and `analyze_f64` (`stft.run_f64`) never fails. With `taken` the samples that `push_f64` took, in order, the magnitudes of the `analyze_f64` call that returned `true` with `m` such calls before it are `frameMag_f64` of `taken[m·n/2], …, taken[m·n/2 + n - 1]`, all of which had been taken. If `fill < n` at the end, there were `⌊taken.length / (n/2)⌋ - 1` such calls (0 when that is negative). |
| `stft::analyze_f64` | `stft.edge_f64_exact`, `stft.inner_f64_exact`, `stft.mul_edge_f64_exact`, `stft.mul_inner_f64_exact`, `stft.abs_f64_exact` (and `stft.edge_f64_eq_rescaleFactor`, `stft.inner_f64_eq_rescaleFactor`, `stft.lt_zero_f64_iff_real`) | `Stft/BridgeF64.lean` | **Scaling is exact.** For `n = 2^bits` with `2 ≤ bits ≤ 30`, `edge_f64 n` and `inner_f64 n` are finite with values exactly `2/n` and `4/n`, and a finite `t` of value `X` times either is finite with value exactly `X·(2/n)` or `X·(4/n)`, provided that is 0 or at least `2⁻¹⁰²²` in size (the smallest normal number). For a finite `v` of value `V`, `absVal_f64 v` is finite with value exactly `\|V\|`. |
| `stft::reset_f32`, `push_f32`, `analyze_f32` | the `_f32` versions of the four rows above (`stft.reset_f32_ok` … `stft.abs_f32_exact`) | `Stft/SpecF32.lean`, `Stft/BridgeF32.lean` | The same in binary32, with `libm.sqrtModel_f32`, and with `edge_f64 n` and `inner_f64 n` rounded to binary32 (`Float.castToFloat32`) as the scales. The products are exact when 0 or at least `2⁻¹²⁶` in size. |
| (the magnitudes in exact arithmetic) | `stft.frameMag_real_eq`, `stft.frameMag_real_sine`, `stft.frameMag_real_const`, `stft.frameMag_real_alternating` (and `stft.dft_real_hann_cos`, `stft.hannComb_real`, `stft.comb_real_eq_zero`, `stft.sums_cos`, `stft.sum_cos_period`) | `Stft/Exact.lean` | `stft.frameMag` on real numbers (`frameMag_real`), with `√2/2`, the square roots, `2/n` and `4/n` exact and a table of exact cosines (`ExactTable trig bits`), for `n = 2^bits` with `bits ≥ 2` and `k ≤ n/2`. **Any window** `w`: `mag[k]` is `\|X[k]\|·2/n` for `k = 0` and `k = n/2`, else `\|X[k]\|·4/n`, with `X` the DFT (`dft_real`) of `x[i]·w[i]`. **With the Hann window** (`hann_real n`), for every real `A` and `φ`: for `x[i] = A·cos(2πci/n + φ)` with a whole `c`, `2 ≤ c ≤ n/2 - 2`, `mag[k]` is `\|A\|` at `k = c`, `\|A\|/2` at `k = c ± 1` and 0 at the others; for `x[i] = A` it is `\|A\|` at bins 0 and 1 and 0 at the others; for `x[i] = A·(-1)^i` it is `\|A\|` at bins `n/2 - 1` and `n/2` and 0 at the others. |
| `noise::LcgState::new`, `next_u15` | `noise.LcgState.new_eq`, `noise.next_u15_eq`, `noise.next_u15_lt` (and `noise.lcgStep_lt`, `noise.lcgStep_iterate_lt`, `noise.lcgStep_mod`, `Noise/Basic.lean`) | `Noise/Spec.lean` | Never fail. `new(seed)` stores a state of value `seed mod 2^31`. For any state `s`, `next_u15` sets the state to `lcgStep s = (1103515245·s + 12345) mod 2^31` (as natural numbers) and returns `out s' = ⌊s'/2^16⌋` of the new state `s'`, which is below `2^15`. The state after a step is below `2^31` (`lcgStep_lt`), and from a state below `2^31` it stays below (`lcgStep_iterate_lt`). Only `s mod 2^31` affects the step: `lcgStep (s mod 2^31) = lcgStep s` (`lcgStep_mod`). |
| `noise::next_f64` | `noise.next_f64_eq`, `noise.next_f64_exact` (and `noise.u32_toFloat_eq_castNat_f64`) | `Noise/SpecF64.lean`, `Noise/BridgeF64.lean` | Never fails; advances the state as `next_u15` does and returns `noise_f64 r = (castNat_f64 r - 16384) / 16384` in binary64 (`16384` is `c16384_f64`, bits `0x40D0000000000000`; `castNat_f64` is Rust's `r as f64`), with `r` the new state's output. That value is finite and exactly `noise_real r = (r - 16384)/16384`. |
| (noise values) | `noise.real_noise_f64`, `noise.noise_f64_range` (and `noise.noise_real_range`, `noise.noise_real_mul`, `Noise/Basic.lean`) | `Noise/BridgeF64.lean` | For every `r < 2^15`, `noise_f64 r` is finite with value exactly `(r - 16384)/16384` (the conversion, the subtraction and the division are each exact), so `-1 ≤ value < 1` and `16384·value` is the whole number `r - 16384`. |
| `noise::fill_f64`, `add_f64` | `noise.fill_f64_spec`, `noise.add_f64_spec` | `Noise/SpecF64.lean` | Never fail, for any state and buffer, empty included. After a buffer of `n` samples the state is `lcgStep` applied `n` times to the old one. Sample `i` becomes `level * v_i` (`fill`) or `x + level * v_i` (`add`, with `x` the old sample), in binary64, where `v_i` is `noise_f64` of the output after `i + 1` steps (`noiseList_f64`). |
| `noise::add_f64` | `noise.add_f64_zero_level` | `Noise/BridgeF64.lean` | When `level` is finite with value 0 (`+0` or `-0`), every sample that is not `-0` (bits `0x8000000000000000`) comes back unchanged, as a Lean `Float` (bit for bit, except that the model has a single NaN). |
| `noise::next_f32`, `fill_f32`, `add_f32` | the `_f32` versions of the four rows above (`noise.next_f32_eq`, `noise.next_f32_exact`, `noise.real_noise_f32`, `noise.noise_f32_range`, `noise.fill_f32_spec`, `noise.add_f32_spec`, `noise.add_f32_zero_level`) | `Noise/SpecF32.lean`, `Noise/BridgeF32.lean` | The same in binary32, with the same exact noise values (`c16384_f32` has bits `0x46800000`, and `-0` bits `0x80000000`). |
| (the C standard's example) | `noise.cRand_eq_lcg`, `noise.cRand_eq_lcg_32`, `noise.cRand_eq_lcg_64` (and `noise.cNext_iterate_mod`) | `Noise/Basic.lean` | With `cNext m n = (1103515245·n + 12345) mod m` and `cRand n = (n / 65536) mod 32768`, the example's update and result with its `next` kept modulo `m`: for every seed `k`, number of steps `n`, and `m` that `2^31` divides, `cRand` of the state after `n` steps of `cNext m` from `k` is `out` of the state after `n` steps of `lcgStep` from `k mod 2^31`. Stated for `m = 2^32` and `m = 2^64`. |
| (period) | `noise.lcgStep_period`, `noise.lcgStep_minimalPeriod` | `Noise/Basic.lean` | **Full period.** From any state `x < 2^31`, applying `lcgStep` `2^31` times gives `x`, and applying it `n` times, `0 < n < 2^31`, does not: the minimal period is `2^31`. |
| (low bits) | `noise.lcgStep_mod_pow`, `noise.lcgStep_iterate_add_mod`, `noise.bit_flip`, `noise.bit_period`, `noise.bit_minimalPeriod` | `Noise/Basic.lean` | From any state: for `j ≤ 31`, `lcgStep s mod 2^j` depends only on `s mod 2^j`, and the state modulo `2^j` after `n + 2^j` steps is the same as after `n` steps. For `j < 31`, bit `j` of the state (`⌊s/2^j⌋ mod 2`, bit 0 the lowest) after `n + 2^j` steps differs from that after `n` steps and is the same after `n + 2^(j+1)` steps, and the sequence of bit `j` has minimal period `2^(j+1)` (as a periodic point of `shift`). |
| (mean and mean square) | `noise.noise_mean`, `noise.noise_meanSquare` (and `noise.sum_orbit`, `noise.sum_outputs`) | `Noise/Basic.lean` | From any state, over the `2^31` exact noise values `noise_real` of the outputs after 1 to `2^31` steps, the mean is exactly `-1/32768` and the mean square exactly `178956971/536870912`. Over a period each state below `2^31` occurs once (`sum_orbit`), so each output `r < 2^15` occurs `2^16` times (`sum_outputs`). |
| `special::bessel_i0_f64` | `special.bessel_i0_f64_eq`, `special.i0_f64_eq_sum` | `Special/BesselF64.lean` | Never fails, and returns exactly `i0_f64 x`: `q = 0.25 * (x * x)`, `t = s = 1.0`, then, for `k = 1, 2, …` while `k ≤ 500` and not `t <= (0.5 * EPSILON) * s`, `t = t * (q / (kf * kf))` with `kf = castNat_f64 k` and `s = s + t`, each operation in binary64, in that order; so at most 500 terms after the first. That is `i0Sum_f64 q m`, the sum up to term `m = i0Last_f64 x`, the first index at which the loop stops (`m ≤ 500`). |
| `special::bessel_i0_f64` | `special.bessel_i0_f64_zero`, `special.bessel_i0_f64_negZero`, `special.bessel_i0_f64_neg`, `special.one_le_real_i0_f64` (and `special.unpacked_mul_neg_neg` in `Special/Basic.lean`) | `Special/BesselF64.lean` | **Exact facts.** `bessel_i0_f64` returns exactly `1.0` for `0.0` and for `-0.0`; `bessel_i0_f64 (-x) = bessel_i0_f64 x` as Lean floats for every `x` (bit for bit, except that the model has a single NaN); for every `x`, a finite result has value at least 1. |
| `special::bessel_i0_f64` | `special.i0_f64_error`, `special.i0_f64_error_le` (and `special.abs_sub_besselI0_le`, `special.lt_sq_of_stop`, real numbers, in `Special/Basic.lean`) | `Special/BesselF64.lean` | **Accuracy.** For a finite `x` of value `X` with `\|X\| ≤ 713`: the result is finite, `m ≤ 499`, and its value is within `i0Bound u 2⁻⁵³ m · I₀(X)` of `I₀(X)`, where `I₀(X)` is `special.besselI0_real X`, the sum `Σ_{k≥0} (X²/4)^k/(k!)²` (Mathlib's `tsum`; summable, `special.summable_besselI0_real`), `u = 2⁻⁵³ + 2⁻⁷⁵` (`special.i0U_f64`) and `i0Bound u tol m = ((1 + u)^(5m) − 1) + (m/2)·tol·(1 + u)^(5m+1)/(1 − u)^(4m)`. `i0Bound u 2⁻⁵³ m ≤ 3.1·10⁻¹³` for every `m ≤ 499`. |
| `special::bessel_i0_f32` | the `_f32` versions of the rows above (`special.bessel_i0_f32_eq`, `special.i0_f32_eq_sum`, `special.bessel_i0_f32_zero`, `special.bessel_i0_f32_negZero`, `special.bessel_i0_f32_neg`, `special.one_le_real_i0_f32`, `special.i0_f32_error`, `special.i0_f32_error_le`) | `Special/BesselF32.lean` | The same in binary32, with `0.5 * f32::EPSILON = 2⁻²⁴`, for `\|X\| ≤ 91`: `m ≤ 79`, `u = 2⁻²⁴ + 2⁻⁴⁰` (`special.i0U_f32`), the bound `i0Bound u 2⁻²⁴ m`, and `i0Bound u 2⁻²⁴ m ≤ 2.7·10⁻⁵` for every `m ≤ 79`. |
| (`I₀` on real numbers) | `special.one_le_besselI0_real`, `special.besselI0_real_le_exp`, `special.sum_le_besselI0_real`, `special.besselI0_real_sub_sum_le` | `Special/Basic.lean` | `1 ≤ I₀(x) ≤ e^\|x\|`; every partial sum of the series is at most `I₀(x)`; when `x²/4 < m²`, the terms after term `m` add up to at most `m/2` times term `m`. |
| `special::agm_f64` | `special.agm_f64_eq`, `special.agmVal_f64_eq_seq` | `Special/AgmF64.lean` | Never fails, and returns exactly `agmVal_f64 a b`: `+0` if `a == 0` or `b == 0`; otherwise, with `a` and `b` swapped if `a < b`, the loop `agmLoop_f64`: for `i = 0, 1, …`, while `i < 32` and not `a - b ≤ EPSILON * a`, `(a, b) ← (0.5 * a + 0.5 * b, geometricMean_f64 a b)`, each operation in binary64, returning `a`. When neither argument is a zero, that is the first number of the pair after `agmSteps_f64 a b` steps, the first index at which the loop stops (at most 32, `special.agmSteps_f64_le`). |
| `geometric_mean_f64` (private, called by `special::agm_f64`) | `special.geometric_mean_f64_eq`, `special.geometricMean_f64_comm`, `special.geometricMean_f64_approx` | `Special/AgmF64.lean` | Never fails, and returns exactly `geometricMean_f64 a b`: with `p = a * b`, `libm.sqrtModel_f64 ((a * 2^-600) * (b * 2^-600)) * 2^600` if `p > 2^1000`, `libm.sqrtModel_f64 ((a * 2^600) * (b * 2^600)) * 2^-600` if `p < 2^-1000`, else `libm.sqrtModel_f64 p`, each operation in binary64. `geometricMean_f64 a b = geometricMean_f64 b a` for every `a`, `b`. If libm's `sqrt` is correctly rounded, for finite `a`, `b` of values `A`, `B` with `0 < A, B ≤ (17/16)·2^1023` and `A·B ≥ 2⁻²⁰⁴²`, the result is finite and within `(1 ± u)²` of `√(A·B)`, `u = 2⁻⁵³`. |
| `special::ellipk_kp_f64`, `ellipk_f64` | `special.ellipk_kp_f64_eq`, `special.ellipk_f64_eq` | `Special/AgmF64.lean` | Never fail, and return exactly `FRAC_PI_2 / agmVal_f64 1 kp`, and the same for `kp = libm.sqrtModel_f64 ((1 - k) * (1 + k))`, each operation in binary64. |
| `special::agm_f64` | `special.agm_f64_comm`, `special.agm_f64_self` (and `special.unpacked_eq_of_not_lt` in `Special/Basic.lean`) | `Special/AgmF64.lean` | **Exact facts.** `agm_f64 a b = agm_f64 b a` as Lean floats for every `a`, `b` (bit for bit, except that the model has a single NaN); `agm_f64 a a` returns `a` for a finite `a` of positive value. |
| `special::ellipk_kp_f64`, `ellipk_f64` | `special.ellipk_kp_f64_one`, `special.ellipk_kp_f64_zero`, `special.ellipk_kp_f64_negZero`, `special.ellipk_f64_zero`, `special.ellipk_f64_one`, `special.ellipk_f64_neg_one` | `Special/AgmF64.lean` | **Exact facts.** `ellipk_kp_f64` returns exactly `FRAC_PI_2` for `1.0`, and `+∞` for `0.0` and `-0.0`. If `libm.sqrtModel_f64 1 = 1`, `ellipk_f64 0.0` is exactly `FRAC_PI_2`; if `libm.sqrtModel_f64 0 = 0`, `ellipk_f64` returns `+∞` for `1.0` and `-1.0`. |
| `special::agm_f64` | `special.agm_f64_error`, `special.agm_f64_error_le` (and `special.near_thirty_two`, `special.approx_agm_real`, real numbers, in `Special/Agm.lean`) | `Special/AgmF64.lean` | **Accuracy.** If libm's `sqrt` is correctly rounded (`complex.SqrtRounded_f64`), for finite `a`, `b` of values `A`, `B` with `0 < A, B ≤ 2^1023` and `A·B ≥ 2⁻²⁰⁴¹`: the result is finite and within `((1 + u)^(2n+6) − 1)·M(A, B)` of `M(A, B)`, where `u = 2⁻⁵³`, `n = agmSteps_f64 a b ≤ 32` and `M` is `special.agm_real` (Mathlib's `NNReal.agm`). That factor is at most `7.8·10⁻¹⁵` for every `n ≤ 32`. |
| `special::ellipk_kp_f64` | `special.ellipk_kp_f64_error`, `special.ellipk_kp_f64_error_le` | `Special/AgmF64.lean` | **Accuracy.** If libm's `sqrt` is correctly rounded, for a finite `kp` of value `k'` with `0 < k' ≤ 2^1023`: the result is finite and within `((1 + u)²/(1 − u)^(2n+6) − 1)·E` of `E = π/(2·M(1, k'))`, `n = agmSteps_f64 1 kp ≤ 32`; that factor is at most `8.0·10⁻¹⁵` for every `n ≤ 32`. |
| `special::ellipk_f64` | `special.ellipk_f64_error`, `special.ellipk_f64_error_le` (and `special.compModulus_f64_approx`) | `Special/AgmF64.lean` | **Accuracy.** If libm's `sqrt` is correctly rounded, for a finite `k` of value `K` with `\|K\| < 1`: the result is finite and within `((1 + u)²/(1 − u)^(2n+9) − 1)·E` of `E = π/(2·M(1, √(1 − K²)))`, `n ≤ 32` the number of steps; that factor is at most `8.4·10⁻¹⁵` for every `n ≤ 32`. |
| `special::agm_f32`, `ellipk_kp_f32`, `ellipk_f32` | the `_f32` versions of the rows above (`special.geometric_mean_f32_eq`, `special.geometricMean_f32_comm`, `special.geometricMean_f32_approx`, `special.agm_f32_eq`, `special.agmVal_f32_eq_seq`, `special.ellipk_kp_f32_eq`, `special.ellipk_f32_eq`, `special.agm_f32_comm`, `special.agm_f32_self`, `special.ellipk_kp_f32_one`, `special.ellipk_kp_f32_zero`, `special.ellipk_kp_f32_negZero`, `special.ellipk_f32_zero`, `special.ellipk_f32_one`, `special.ellipk_f32_neg_one`, `special.agm_f32_error`, `special.agm_f32_error_le`, `special.ellipk_kp_f32_error`, `special.ellipk_kp_f32_error_le`, `special.ellipk_f32_error`, `special.ellipk_f32_error_le`) | `Special/AgmF32.lean` | The same in binary32, with `u = 2⁻²⁴`, `complex.SqrtRounded_f32`, `2^127` in place of `2^1023`, `2⁻²⁴⁹` and `2⁻²⁵⁰` in place of `2⁻²⁰⁴¹` and `2⁻²⁰⁴²`, and `2^(±120)` and `2^(±90)` in place of `2^(±1000)` and `2^(±600)`; the three factors are at most `4.2·10⁻⁶`, `4.3·10⁻⁶` and `4.5·10⁻⁶`. |
| (`M` on real numbers) | `special.agmSeq_real_bounds`, `special.agmSeq_real_sub_le`, `special.tendsto_agmSeq_real` (and `special.agm_real_comm`, `special.agm_real_mul`, `special.agm_real_mono`, `special.agm_real_step`) | `Special/Agm.lean` | With `a₀ = a`, `g₀ = b`, `aₙ₊₁ = (aₙ + gₙ)/2`, `gₙ₊₁ = √(aₙ·gₙ)`, for `0 < b ≤ a`: `b ≤ gₙ ≤ gₙ₊₁ ≤ aₙ₊₁ ≤ aₙ ≤ a` and `aₙ₊₁ − gₙ₊₁ ≤ (aₙ − gₙ)²/(8b)`; for `a, b ≥ 0`, both sequences converge to `M(a, b)`. `M` is symmetric, `M(ka, kb) = k·M(a, b)` for `k ≥ 0`, and it never decreases when an argument grows. |
| `special::jacobi_f64` | `special.jacobi_f64_eq`, `special.jacobiSteps_f64_le` (and `special.scale_f64_loop_spec`, `special.landen_f64_eq`, `special.descend_f64_eq`) | `Special/JacobiF64.lean` | Never fails (in particular every array index is in bounds), and returns exactly `jacobiVal_f64 u k kp`. If `kp` compares equal to 0: `sn = libm.tanhModel_f64 u` and `cn = dn = 1.0 / libm.coshModel_f64 u`. Otherwise, with `a₀ = 1`, `b₀ = kp`, `aₙ₊₁ = 0.5 * (aₙ + bₙ)`, `bₙ₊₁ = libm.sqrtModel_f64 (aₙ * bₙ)`, `c₀ = k` and `cₙ₊₁ = 0.5 * (aₙ - bₙ)` (`jacobiA_f64`, `jacobiB_f64`, `jacobiC_f64`), and `N = jacobiSteps_f64 k kp` the first `n` with `n ≥ 16` or `cₙ ≤ 0.5 * EPSILON * aₙ` (so `N ≤ 16`): start from `(s, c, d) = (libm.sinModel_f64 φ, libm.cosModel_f64 φ, 1)` with `φ = a_N * u`; for `n = N - 1, …, 0`, with `A = aₙ₊₁` and `D = A + 0.5 * (aₙ - bₙ) * (s * s)`, replace `(s, c, d)` by `(aₙ * s / D, A * (c * d) / D, (A * (c * c) + bₙ * (s * s)) / (A * (c * c) + aₙ * (s * s)))` (`jacobiLanden_f64`); return the last `(s, c, d)` as `(sn, cn, dn)`. Each operation in binary64. `N`, `aₙ` and `bₙ` are functions of `k` and `kp`, not of `u`. |
| `special::jacobi_f64` | `special.jacobi_f64_of_le`, `special.jacobi_f64_zero` | `Special/JacobiF64.lean` | **No step.** For `k ≤ 0.5 * EPSILON = 2⁻⁵³` (a negative `k` included), any `u` and any `kp` that does not compare equal to 0: `N = 0`, `sn = libm.sinModel_f64 u`, `cn = libm.cosModel_f64 u` and `dn = 1.0`, exactly; in particular for `k = 0` (and such a `kp`). |
| `special::jacobi_f64` | `special.jacobi_f64_neg` (and `special.jacobiLanden_f64_neg`, `special.jacobiDescend_f64_neg`, `special.jacobiVal_f64_neg`, `special.mul_neg_f64`; `special.unpacked_mul_neg` in `Special/Jacobi.lean`) | `Special/JacobiF64.lean` | **Negating `u`.** If libm's `sin` and `tanh` are odd and its `cos` and `cosh` are even (`special.LibmParity_f64`), then for every `u`, `k`, `kp`, `jacobi_f64 (-u) k kp` has the same `cn` and `dn` as `jacobi_f64 u k kp`, and `sn` negated, as Lean floats (bit for bit, except that the model has a single NaN). |
| `special::jacobi_f32` | the `_f32` versions of the rows above (`special.jacobi_f32_eq`, `special.jacobiSteps_f32_le`, `special.jacobi_f32_of_le`, `special.jacobi_f32_zero`, `special.jacobi_f32_neg`) | `Special/JacobiF32.lean` | The same in binary32, with `0.5 * EPSILON = 2⁻²⁴`. |
| (one step of the second loop on real numbers) | `special.landen_real_sq`, `special.landen_real_hasDerivAt` (and `special.landen_real_den`, `special.landen_real_den_pos`) | `Special/Jacobi.lean` | With `landen_real a b A` the step above in exact arithmetic, for `0 < b ≤ a` and `A = (a + b)/2`. If `s² + c² = 1` and `(A·d)² = a·b·s² + A²·c²` before the step, then after it `s² + c² = 1` and `(a·d)² = b²·s² + a²·c²`. If before it, as functions of `u` with `s² + c² = 1` everywhere and the second relation at `u`, `s' = A·c·d`, `c' = −A·s·d` and `d' = −(((a − b)/2)²/A)·s·c` at `u`, then after it `s' = a·c·d`, `c' = −a·s·d` and `d' = −((a² − b²)/a)·s·c` at `u`. For the last step, `a = 1` and `b = k'`, these are `dn² = 1 − k²·sn²` and the differential equations `sn' = cn·dn`, `cn' = −sn·dn`, `dn' = −k²·sn·cn` when `k² + k'² = 1`. |

For the SVF design functions (`low_pass` to `high_shelf`, and `design`), `svf_smoothed::*`,
`biquad::CoeffsF64::band_pass`, `biquad::CoeffsF64::matched_*` and the `f32` ones, the design
functions of `halfband`, `crossfade::equal_power_*`, `compressor::coeff_*`, `level_db_*`, `step_*`,
`process_*`, `process_sidechain_*` and its `Params*::new`, `bypass::process_*`, `output_stage::*`,
the `tanh`, algebraic and `arctan` functions of `clip`, `limiter::coeff_*`, `complex::sqrt_*`,
`complex::quad_roots_*`, `analog::extrema_*`, `analog::fractional_slope_*`,
`analog::butterworth_low_shelf_*`, `analog::lp_to_bp_*`, `analog::band_edges_*`,
`analog::q_from_edges_*`, `analog::octaves_from_q_*`, `analog::q_from_octaves_*`, the functions of
`analog::cookbook`, `prototype` and `kaiser`, `fft_real::init_trig_*`,
`fir_design::hann_periodic_*`, `stft::analyze_*`, `special::agm_*`, `ellipk_kp_*`, `ellipk_*` and
`jacobi_*`, "never fails" holds given the libm model in `Code/FunsExternal.lean`, which assumes that
libm's functions never panic (see "What is assumed, not proved").

For the biquad whole-block theorems (`Biquad/Block.lean`, `Biquad/BlockF64.lean`), every
quantity below is computed from the real values of the stored coefficients, with `u` and `η` of
the precision, `N`, `ρ`, `cInf` and `K` from the given `Contraction`, and `S` the real value of
the stored starting state:

- `G = |b1 - a1·b0| + |b2 - a2·b0|` (`inputGain`) and `κ = 2 + |a1| + |a2|` (`roundGain`);
- `α = localErrBase_f64` / `localErrBase_f32` and `β = localErrSlope_f64` / `localErrSlope_f32`
  (formulas in the `tdf2_f64_localErr` row);
- `R = N(S) + K·G·M/(1 - ρ)` (`exactStateBound`);
- `Sb = cInf·(R·(1 - ρ) + K·κ·α)/(1 - ρ - cInf·K·κ·β)` (`computedStateBound`);
- `L = α + β·Sb` (`localErrBound`, `localErrBound_f64` / `localErrBound_f32`);
- `Ê = K·κ·L/(1 - ρ)` (`stateErrBound`, `stateErrBound_f64` / `stateErrBound_f32`);
- `V = 4·(|b0| + |b1| + |b2|)·M + 4·(|a1| + |a2|)·(4·|b0|·M + 2·Sb + 3·η) + Sb + 5·η`
  (`stepValueBound`; `stepValueBound_f64` / `stepValueBound_f32` take `Sb` from
  `computedStateBound_f64` / `computedStateBound_f32`, the `Sb` above). `step_values_le` shows
  that, when `0 ≤ u ≤ 1`, `0 ≤ η`, both state values are at most `Sb` and the input at most `M`
  in size, and each earlier rounding of the step is within `u·|e| + η` of its exact operation `e`,
  the exact value of each of the step's nine operations is at most `V` in size.

For the direct form I whole-block theorems (`Biquad/Df1Block.lean`, `Biquad/Df1BlockF64.lean`,
`Biquad/Df1BlockF32.lean`), with the same `u`, `η`, `N`, `ρ`, `cInf`, `K` and `G`, and
`(x1, x2, y1, y2)` the real values of the stored starting state:

- `g = 1 + cInf·K·(|a1| + |a2|)/(1 - ρ)` (`df1ErrGain`);
- `α = 6·u·(|b0| + |b1| + |b2|)·M + 10·η` and `β = 6·u·(|a1| + |a2|)`
  (`df1LocalErrBase_f64` / `_f32`, `df1LocalErrSlope_f64` / `_f32`);
- `R = N(S) + K·G·M/(1 - ρ)`, with `S = (b1·x1 + b2·x2 - a1·y1 - a2·y2, b2·x1 - a2·y1)`
  the transposed form's state that matches the starting history (`stateOfHistory`);
- `Y = max(|y1|, |y2|) + |b0|·M + cInf·R` (`df1OutBound`), a bound on the exact outputs;
- `E = g·(α + β·Y)/(1 - g·β)` (`df1ErrBound_f64` / `_f32`);
- `Yb = Y + E` (`df1ComputedBound_f64` / `_f32`), a bound on the computed outputs;
- `V = 2·((|b0| + |b1| + |b2|)·M + (|a1| + |a2|)·Yb) + 10·η` (`df1StepValueBound_f64` / `_f32`).

For the SVF whole-block theorems (`Svf/Block.lean`, `Svf/BlockF64.lean`, `Svf/BlockF32.lean`),
every quantity below is computed from the real values of the stored `g`, `k`, `d` and mix
`(m_hp, m_bp, m_lp)` (`svf.realCoeffs_f64` / `_f32`), with `u` and `η` of the precision, `N`,
`ρ`, `cInf` and `K` from the given `svf.Contraction`, `S` the real value of the stored starting
state, and `Sb ≥ 0` a number chosen by whoever uses the theorem:

- `A = [[1 − 2gd(k + g), −2gd], [2g(1 − gd(k + g)), 1 − 2g²d]]` (`svf.a11` … `svf.a22`),
  `b = (2gd, 2g²d)` (`svf.bx1`, `svf.bx2`),
  `cOut = (−m_hp·d·(k + g) + (m_bp + m_lp·g)·(1 − gd(k + g)), −(m_hp + m_bp·g)·d + m_lp·(1 − g²d))`
  (`svf.cs1`, `svf.cs2`) and `dx = (m_hp + m_bp·g + m_lp·g²)·d` (`svf.dx`);
- `G = |2gd| + |2g²d|` (`svf.inputGain`) and `outGain = |cOut₁| + |cOut₂|` (`svf.outGain`);
- `Ly` and `Ls` (`stepErrOut_f64` / `_f32`, `stepErrState_f64` / `_f32`): bounds on one step's
  rounding error in the output, and in the new state (both values' errors added), when both state
  values are at most `Sb` and the input at most `M` (`svf.step_chain`). They are built in
  `Svf/Block.lean` from sixteen per-operation terms, one per rounding (`svf.opK1` … `svf.opT2` bound
  the operations' exact values, `svf.errK1` … `svf.errT2` the errors carried forward); `Ly = errY`
  and `Ls = errT1 + errT2`;
- `R = N(S) + K·G·M/(1 − ρ)` (`svf.exactStateBound`) and `Ê = K·Ls/(1 − ρ)`
  (`svf.stateErrBound`, `stateErrBound_f64` / `_f32`);
- the condition on `Sb`: `cInf·(R + Ê) ≤ Sb`. The biquad's `Sb` is a closed form; here any `Sb`
  with this property will do, and the worked examples below give one;
- `V = stepValueBound_f64` / `_f32`: the sum of the sixteen `opX`.

The `toReal` and error theorems are stated about the expression `x + a * y`; the `step_*_eq`
theorems are what tie that expression to the Rust functions. The whole-block theorems are stated
about `process_f64` / `process_f32` directly. Their real-number argument is in `OnePole/Block.lean`
(`block_error_real`), shared by both precisions; the smoother's in `Smoother/Block.lean`
(`smoother.block_error_real`); the biquad's is in `Biquad/Block.lean` and the SVF's in
`Svf/Block.lean`, both using the facts about a `Contraction` in `TwoState.lean`.

For the one-pole, the whole-block theorems compare the Rust outputs with the exact filter run on
the exact real values of the stored floats: `A` is the value of `a`, `S` of the starting `state`,
and the inputs are the values of the stored samples. (So turning a decimal coefficient into a float
is not covered: 0.99 is stored in f32 as 0.9900000095, worked out outside Lean, not proved.) The
biquad theorems likewise use the real values of the stored coefficients (`realCoeffs_f64`),
starting state (`realState_f64`) and inputs. The one-pole's conditions:

- `a`, the starting state and every input are finite, and no step overflows (`NoOverflow_f64` /
  `NoOverflow_f32`: every rounded product `a * state` and every output is finite). The
  `_of_inputs` theorems need no no-overflow condition: they prove it, given the other conditions
  here and that `M + (1 + u)·(B + E) + η` (with `B` and `E` below) is at most the largest finite
  value;
- every input is at most `M` in size;
- `|A| + |A|·u·(2 + u) < 1`, which is `|A|·(1 + u)² < 1`: stable, with a little room for
  rounding. Every real `A` with `|A| ≤ 1 - 2⁻⁵¹` satisfies it in f64
  (`stability_of_abs_le_f64`), and every real `A` with `|A| ≤ 1 - 2⁻²²` satisfies it in f32
  (`stability_of_abs_le_f32`), where `u` is `2⁻⁵³` in f64 and `2⁻²⁴` in f32
  (`unitRoundoff_f64_eq`, `unitRoundoff_f32_eq`).

Then, with `B = |S| + M / (1 - |A|)` (a bound on the exact filter's outputs):

`E = (u·M + η·(2 + u) + |A|·u·(2 + u)·B) / (1 - |A| - |A|·u·(2 + u))`

For the first-order all-pass, the whole-block theorems likewise compare the Rust outputs with
the exact filter run on the exact values of the stored floats: `C` is the value of `c`, `X1` and
`S` those of the starting state's `x1` and `y1`, and the inputs are the values of the stored
samples. (So the rounding of a decimal coefficient to a float, or inside `coeff_*`, is not
covered.) The previous input `x1` is a stored input, never rounded, so only the previous output
carries an error from step to step, multiplied by `C` each step. The conditions:

- `c` and the starting state are finite, and no step overflows (`allpass1.NoOverflow_f64` /
  `NoOverflow_f32`: every input, every difference `x - y1`, every product `c * (x - y1)` and every
  output is finite). The `_of_inputs` theorems need no no-overflow condition: they prove it,
  given the other conditions here, every input finite, and the size condition in the table;
- `X1` and every input are at most `M` in size, with `M ≥ 0`;
- `|C| + κ < 1`, where `κ = errGrowth C u = |C|·u·(1 + (1 + u)·(2 + u))`
  (`allpass1.errGrowth`): stable, with a little room for rounding.

Then, with `B = |S| + (1 + |C|)·M / (1 - |C|)` (`allpass1.outBound`, a bound on the exact
filter's outputs):

`E = (κ·(M + B) + u·M + ((1 + u)·(1 + |C|·(1 + u)) + 1)·η) / (1 - |C| - κ)`
(`allpass1.errBound`, with `allpass1.errBase` the part `u·M + ((1 + u)·(1 + |C|·(1 + u)) + 1)·η`).

For the half-band filters, the whole-block theorems compare the outputs with the same filter in
exact arithmetic, on the values of the stored coefficients and inputs, from a state of zeros. `u`
and `η` are the precision's, and `E(a, M)` and `B(a, M)` are the all-pass's `allpass1.errBound a u η
M 0` and `allpass1.outBound a M 0`, the `E` and `B` above with `C = a` and `S = 0`. Along each path,
a bound `M` on the size of the signal and one, `ε`, on its error grow from cell to cell
(`halfband.cellBound`): a cell of coefficient `a` takes `(M, ε)` to
`((1 + 2·|a|)·M + E(a, M), (1 + 2·|a|)·ε + E(a, M))`. `(M₀, ε₀)` is what `(M, 0)` becomes after the
coefficients of even index in turn, and `(M₁, ε₁)` after those of odd index (`halfband.pathBound`).
The conditions:

- every coefficient is finite; `x1` and `y1` are at least as long as `coeffs`, and every entry is
  `+0.0`;
- the inputs are finite and at most `M ≥ 0` in size (all of them for the downsampler, those that are
  read for the upsampler);
- at each cell, with `(M, ε)` the bounds before it (`halfband.PathOk`): `|a| + κ < 1`, with
  `κ = allpass1.errGrowth a u`, and `M + (1 + u)·((1 + u)·(M + B(a, M) + E(a, M)) + η) + η` is at
  most the largest finite value.

The factor `1 + 2·|a|` is the most a cell can amplify an error in its input that is at most `ε` at
every sample, by `halfband.cellSeq_real_lipschitz`. The bounds multiply up along a path, so they are
loose for many coefficients.

For the smoother, `process_f64` / `process_f32` compute the coefficient `c = 1 - a` once per
block, rounded, so every step uses the same stored `c`. The whole-block theorems compare the Rust
outputs with the exact smoother `smoother.filt_real A` with that stored coefficient: `A = 1 - C`,
where `C` is the value of `c`, run on the values of the stored samples from the value `S` of the
stored starting state. The coefficient's own rounding is therefore not in `E`. It is bounded
separately: `A` is within `u·|1 - a| + η` of the value of `a` (`coeff_f64_error`,
`coeff_f32_error`), and when the value of `a` is between 1/2 and 2, as for a slow smoother, `c` is
exact and `A` is the value of `a` (`coeff_f64_exact`, `coeff_f32_exact`). The conditions:

- `1 - a`, the starting state and every input are finite, and no step overflows
  (`smoother.NoOverflow_f64` / `NoOverflow_f32`: every difference `x - state`, every product
  `c * (x - state)` and every output is finite). The `_of_inputs` theorems need no no-overflow
  condition: they prove it, given the other conditions here, that `a` is finite with value at
  most 1 in size, and that `G + W + (1 + u)·|C|·G + η` is at most the largest finite value, where
  `W = B + E` and `G = (1 + u)·(M + W) + η`, with `B` and `E` below;
- every input is at most `M` in size, with `M ≥ 0`;
- `|A| + errGrowth A u < 1`, where `errGrowth A u = u·|A| + (1 + u)·|1 - A|·u·(2 + u)`
  (`smoother.errGrowth`): stable, with a little room for rounding.

Then, with `B = |S| + |1 - A|·M / (1 - |A|)` (`smoother.outBound`, a bound on the exact smoother's
outputs; it is `|S| + M` when `0 ≤ A < 1`, `smoother.outBound_eq_of_nonneg`):

`E = stepBound A u η M B / (1 - |A| - errGrowth A u)` (`smoother.errBound`)

where `stepBound A u η M W = u·(|A|·W + |1 - A|·M) + (1 + u)·(|1 - A|·u·(2 + u)·(M + W) +
|1 - A|·(1 + u)·η + η) + η` bounds one step's rounding error when the input is at most `M` and
the state at most `W` in size (`smoother.stepErr_le`).

For a steady input `x` of value `X` (every sample equal to `x`) and any `M ≥ |X|`,
`process_f64_settle_of_inputs` / `process_f32_settle_of_inputs` prove that after a block of `n`
samples the state is within `|A|^n·|S - X| + E` of `X`. The first term is how far the exact
smoother still is from `X` (`filt_real_replicate`), and shrinks to 0 as `n` grows when `|A| < 1`;
the rounding term `E` does not.

### What the whole-block bound means in practice

For inputs at most `M = 1` in size and a starting state of value `S = 0`, the theorems below
prove, for every real `A` whose size is at most the bound in the third column: the stability
condition holds, and `B`, `E`, `E / B` and `20·log₁₀(E / B)` (`E` relative to `B`, in decibels)
are at most the values shown. Here `B` and `E` are `outBound A 1 0` and `errBound A u η 1 0`,
with `u` and `η` the precision's rounding constants. The values shown were chosen a little above
the values of the formulas at that bound (worked out outside Lean, not proved), so each proved
bound can be slightly weaker than the formula's value.

| Precision | `a` | Size of `A` at most | `B` | `E` | `E / B` | `E` relative to `B` | Theorem |
|---|---|---|---|---|---|---|---|
| f32 | 0.5 | 0.5 | ≤ 2 | ≤ 3.6 × 10⁻⁷ | ≤ 1.79 × 10⁻⁷ | ≤ −134.9 dB | `table_row_le_of_abs_le_05_f32` |
| f32 | 0.99 | 0.990001 | ≤ 100.02 | ≤ 1.19 × 10⁻³ | ≤ 1.187 × 10⁻⁵ | ≤ −98.5 dB | `table_row_le_of_abs_le_099_f32` |
| f32 | 0.999 | 0.999001 | ≤ 1001.01 | ≤ 0.12 | ≤ 1.193 × 10⁻⁴ | ≤ −78.4 dB | `table_row_le_of_abs_le_0999_f32` |
| f64 | 0.99 | 0.99 | ≤ 100 | ≤ 2.21 × 10⁻¹² | ≤ 2.21 × 10⁻¹⁴ | ≤ −273.1 dB | `table_row_le_of_abs_le_099_f64` |
| f64 | 0.999 | 0.999 | ≤ 1000 | ≤ 2.22 × 10⁻¹⁰ | ≤ 2.22 × 10⁻¹³ | ≤ −253.0 dB | `table_row_le_of_abs_le_0999_f64` |

Each bound in the third column covers the value the precision stores for `a`: f32 stores 0.5
exactly, 0.99 as 0.9900000095 and 0.999 as 0.9990000129, and f64 stores 0.99 as
0.98999999999999999112 and 0.999 as 0.99899999999999999911, just below the decimal values. These
stored values are worked out outside Lean, not proved. The theorems are about every real `A` within
the bound, so they hold whatever value is stored, as long as it is within the bound. The table
rests on `table_row_le_of_abs_le` in `OnePole/Block.lean`, which uses
`outBound_errBound_le_of_abs_le`: when `0 ≤ u`, `0 ≤ η`, `|A| ≤ a` and `a + a·u·(2 + u) < 1`, each
of `B`, `E` and `E / B` (with `M = 1`, `S = 0`) is at most its value at `|A| = a`.

How `E` grows as the size of `A` approaches 1: for inputs at most 1 and a start from 0, if
`1/2 ≤ |A| ≤ 1 - 2⁻²⁰` in f32 (`errBound_between_of_abs_le_f32`) or `1/2 ≤ |A| ≤ 1 - 2⁻⁴⁹` in f64
(`errBound_between_of_abs_le_f64`), then `u / (1 - |A|)² ≤ E ≤ 3·u / (1 - |A|)²`, where `u` is
`2⁻²⁴` in f32 and `2⁻⁵³` in f64 (`unitRoundoff_f32_eq`, `unitRoundoff_f64_eq`). So, within a factor
of 3, `E` grows like `1 / (1 - |A|)²`. Both rest on `errBound_between_of_abs_le` in
`OnePole/Block.lean`.

The size limit of the one-pole `process_f32_block_error_of_inputs` is proved to hold for slow
smoothers in f32 (the third row of the table above): for every
real `A` with `|A| ≤ 0.999001`, inputs at most `M = 1` in size and a starting state of value
`S = 0`, the stability condition holds, `B ≤ 1001.01`, `E ≤ 0.12`, and `M + (1 + u)·(B + E) + η`
is at most the largest finite binary32 value (`block_constants_le_of_abs_le_f32`). That value is
exactly `(2²⁴ - 1)·2¹⁰⁴` (`maxFinite_f32_eq`), and in f32 `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`
(`unitRoundoff_f32_eq`, `underflowErr_f32_eq`).

For the smoother, with inputs at most `M = 1` in size and a starting state of value `S = 0`, the
theorems below prove, for every real `A` with `0 ≤ A` and `A` at most the bound in the third
column: the stability condition holds, `B = 1` exactly, and `E` and `20·log₁₀ E` (`E` relative to
the input bound 1, in decibels) are at most the values shown. Here `A = 1 - C`, with `C` the value
of the stored coefficient, and `E` is `smoother.errBound A u η 1 0`, with `u` and `η` the
precision's rounding constants. The values shown were chosen a little above the values of the
formula at that bound (worked out outside Lean, not proved), so each proved bound can be slightly
weaker than the formula's value.

| Precision | `a` | `A` at most | `E` | `E` relative to 1 | Theorem |
|---|---|---|---|---|---|
| f32 | 0.99 | 0.990001 | ≤ 6.2 × 10⁻⁶ | ≤ −104.1 dB | `smoother.table_row_le_of_le_099_f32` |
| f32 | 0.999 | 0.999001 | ≤ 6 × 10⁻⁵ | ≤ −84.4 dB | `smoother.table_row_le_of_le_0999_f32` |
| f64 | 0.99 | 0.99 | ≤ 1.16 × 10⁻¹⁴ | ≤ −278.7 dB | `smoother.table_row_le_of_le_099_f64` |
| f64 | 0.999 | 0.999 | ≤ 1.12 × 10⁻¹³ | ≤ −259.0 dB | `smoother.table_row_le_of_le_0999_f64` |

Each bound in the third column covers the `A` the smoother uses for that `a`. The precision stores
`a` as for the one-pole (f32: 0.99 as 0.9900000095 and 0.999 as 0.9990000129; f64: 0.99 as
0.98999999999999999112 and 0.999 as 0.99899999999999999911; these stored values are worked out
outside Lean, not proved). Each stored value is between 1/2 and 2, so `c = 1 - a` is computed
exactly (`coeff_f64_exact`, `coeff_f32_exact`) and `A` is the stored value of `a`. The rows rest on
`smoother.table_row_le_of_le` in `Smoother/Block.lean`, which uses `smoother.errBound_le_of_le`:
when `0 ≤ u ≤ 1/4`, `0 ≤ η`, `0 ≤ A ≤ a` and `a + errGrowth a u < 1`, the stability condition
holds at `A`, `B = 1` and `E` is at most its value at `A = a`. At these bounds the smoother's `E`
is close to `u / (1 - a)` (worked out outside Lean, not proved).

For each row, the size condition of the smoother's `_of_inputs` and settling theorems is also
proved, with `M = 1`, `S = 0` and every real `A` with `0 ≤ A` at most the row's bound: with
`W = B + E` and `G = (1 + u)·(1 + W) + η`, `G + W + (1 + u)·|1 - A|·G + η` is at most the largest
finite value of the precision (`smoother.sizeCondition_of_le_099_f32`, `_0999_f32`, `_099_f64`,
`_0999_f64`; in those theorems `|1 - A|` is `|C|`). They rest on `smoother.sizeCondition_le_24`
in `Smoother/Block.lean`: the left-hand side, with `B = 1`, is at most 24 when `0 ≤ u ≤ 1`,
`0 ≤ η ≤ 1`, `0 ≤ A ≤ 1` and `0 ≤ E ≤ 1`.

For the biquad, the theorems below take an RBJ-cookbook Butterworth low-pass (`Q = 0.7071`) at
48 kHz, with `M = 1` (inputs at most 1 in size) and a start from zero, for stored coefficients
whose real values are exact numbers given in `Biquad/BlockF64.lean` and `Biquad/BlockF32.lean`
(`lowPass100Hz_f64`, `lowPass100Hz_f32` and so on, each with its bits). That these are the
cookbook formulas' coefficients (computed in binary64 and, for f32, each rounded to binary32) is
worked out outside Lean, not proved: the formulas use `cos` and `sin`, which are outside the
model.

For each row the theorem proves:

- the coefficients have complex poles inside the unit circle;
- with `complexPolesContraction`, the condition `cInf·K·κ·β < 1 − ρ` of the whole-block theorems
  holds;
- `cInf·Ê + L` (the bound on each output's error) and its value in decibels relative to 1.0 (only
  where it is below 1.0), `Sb = computedStateBound_f32` / `_f64` and
  `V = stepValueBound_f32` / `_f64` (the cap of the whole-block `_of_inputs` theorems) are at most
  the values shown;
- `V·10³⁵ ≤` the largest finite value, which is exactly `(2²⁴ − 1)·2¹⁰⁴` in f32 and
  `(2⁵³ − 1)·2⁹⁷¹` in f64 (`maxFinite_f32_eq`, `maxFinite_f64_eq`);
- for f32 at 100 Hz, also `cInf·Ê + L ≥ 17`, so above 1.0 (no dB value is shown).

| Precision | Cutoff | `cInf·Ê + L` | In dB | `Sb` | `V` | Theorem |
|---|---|---|---|---|---|---|
| f32 | 100 Hz | ≤ 17.1 (and ≥ 17) | (above 1.0) | ≤ 25.1 | ≤ 619 | `lowPass100Hz_bounds_f32` |
| f32 | 1 kHz | ≤ 0.0542 | ≤ −25.3 dB | ≤ 8.35 | ≤ 186 | `lowPass1kHz_bounds_f32` |
| f32 | 10 kHz | ≤ 1.81 × 10⁻⁴ | ≤ −74.8 dB | ≤ 7.28 | ≤ 41.4 | `lowPass10kHz_bounds_f32` |
| f64 | 100 Hz | ≤ 1.02 × 10⁻⁸ | ≤ −159.8 dB | ≤ 8.04 | ≤ 199 | `lowPass100Hz_bounds_f64` |
| f64 | 1 kHz | ≤ 1.01 × 10⁻¹⁰ | ≤ −199.9 dB | ≤ 8.29 | ≤ 185 | `lowPass1kHz_bounds_f64` |
| f64 | 10 kHz | ≤ 3.37 × 10⁻¹³ | ≤ −249.4 dB | ≤ 7.28 | ≤ 41.4 | `lowPass10kHz_bounds_f64` |

The values shown were chosen a little above the values of the formulas (a little below, for the
lower bounds; worked out outside Lean, not proved), so each proved bound can be slightly weaker
than the formula's value. `ω` and `ρ = √a2` are not rational: each theorem bounds them by
rational numbers whose squares are on either side of `a2 − a1²/4` and `a2`
(`complexPolesContraction_bounds`). `block_bounds_le` and
`block_bounds_ge` in `Biquad/Block.lean` turn bounds on `cInf`, `K` and `ρ` into bounds on `Sb`
and `cInf·Ê + L` (`stateBoundAt`, `outErrBoundAt`); `block_bounds_of_rat_f64` / `_f32` apply them
to the whole-block constants, and what is left is arithmetic on rational numbers, which `norm_num`
checks.

For the same filter, `M = 1` and start, the theorems below state facts at single cutoffs; the
last two items (four theorems) are about RBJ low-pass filters with `Q = 0.4` and `Q = 0.5` at
1 kHz instead, whose poles are real. Each one that bounds `cInf·Ê + L` also proves that the
condition `cInf·K·κ·β < 1 − ρ` holds for the `Contraction` it uses, and that the coefficients meet
that `Contraction`'s conditions: poles inside the unit circle (complex, or real where that is
said), or, for `closePolesContraction`, `ρ < 1`.

- In f32 at 82 Hz the condition `cInf·K·κ·β < 1 − ρ` is false for `complexPolesContraction`
  (`lowPass82Hz_smallness_fails_f32`), so the whole-block theorems used with it prove nothing
  there; at 83 Hz it holds and `cInf·Ê + L ≤ 606` (`lowPass83Hz_bound_f32`).
- In f32 the bound `cInf·Ê + L` is at least 1.07 at 240 Hz (`lowPass240Hz_bound_f32`), at most
  0.979 at 250 Hz (`lowPass250Hz_bound_f32`), and at least 1.13 at 23 kHz
  (`lowPass23kHz_bound_f32`).
- In f32 the bound is at most 0.0346 and at most −29.2 dB at 21 kHz (`lowPass21kHz_bound_f32`),
  and at least 0.0127, at most 0.0128 and at most −37.8 dB at 20 kHz (`lowPass20kHz_bound_f32`).
  So it is not monotonic in the cutoff: at least 17 at 100 Hz, at most 1.81 × 10⁻⁴ at 10 kHz, at
  least 0.0127 at 20 kHz.
- In f64 the bound is at most 1.02 × 10⁻⁴ and at most −79.8 dB at 1 Hz
  (`lowPass1Hz_bound_f64`), at most 1.02 × 10⁻⁶ and at most −119.8 dB at 10 Hz
  (`lowPass10Hz_bound_f64`), and at most 2.73 × 10⁻⁷ and at most −131.2 dB at 23.8 kHz
  (`lowPass23800Hz_bound_f64`).
- In f32 at 1 Hz the stored coefficients have real poles (`a1² < 4·a2` fails,
  `lowPass1Hz_real_poles_f32`), and one of them is exactly 1 (`1 + a1 + a2 = 0`), so no
  `Contraction` exists for them and the whole-block theorems prove nothing there
  (`lowPass1Hz_pole_one_f32`).
- For an RBJ low-pass with `Q = 0.4` at 1 kHz (coefficients `lowPass1kHzQ04_f32` and
  `lowPass1kHzQ04_f64`; that they are the cookbook formulas' coefficients with `Q = 0.4` is worked
  out outside Lean, not proved), the stored poles are real, distinct and inside the unit circle,
  and with `realPolesContraction`: in f32 `cInf·Ê + L` is at most 0.00559 and at most −45 dB,
  `Sb ≤ 2.75` and `V ≤ 56.3` (`lowPass1kHzQ04_bounds_f32`); in f64 it is at most 1.04 × 10⁻¹¹
  and at most −219.6 dB, `Sb ≤ 2.75` and `V ≤ 56.2` (`lowPass1kHzQ04_bounds_f64`).
- For an RBJ low-pass with `Q = 0.5` at 1 kHz in f32 (coefficients `lowPass1kHzQ05_f32`, worked
  out outside Lean in the same way; in exact arithmetic this filter's two poles are equal, also
  worked out outside Lean, not proved), the stored poles are real and distinct but close:
  `a1² − 4·a2` is below 1.3 × 10⁻⁷, so `cInf = 1/d` is above 2700. With `realPolesContraction`
  the condition holds, but `cInf·Ê + L` is only shown to be at most 734
  (`lowPass1kHzQ05_bound_f32`). With `closePolesContraction` and `ε = 0.06` instead, `ρ < 1`,
  `cInf = 1/ε` is below 17, the condition holds, and `cInf·Ê + L` is at most 0.0122 and at most
  −38 dB, `Sb ≤ 4.01` and `V ≤ 85` (`lowPass1kHzQ05_bounds_f32`). `ε = 0.06` is close to the `ε`
  that makes this bound smallest (worked out outside Lean, not proved).

Nothing is proved for a whole range of cutoffs, which would need `cos` and `sin`. Worked out
outside Lean, not proved: in f32 the condition fails at every cutoff below about 82.4 Hz where the
stored poles are complex (below about 3 Hz they are real at some cutoffs, as at 1 Hz), the bound
is above 1.0 below about 247.6 Hz and above about 22.96 kHz, and below −25 dB only from
about 982 Hz to about 21.4 kHz; in f64 the bound is below −120 dB from about 10.08 Hz to about
23.87 kHz.

These bounds are much larger than the one-pole's. Part of that is real: at low cutoffs the poles
sit near the real axis, and the filter's own worst-case error gain is large (about 1.3 × 10⁴ at
100 Hz). Part is slack in the proof: the state bound `Sb` used for the per-step rounding is about
7–23× the true largest state (at 100 Hz, 1 kHz and 10 kHz), the per-step bound is crude, and the
contraction step adds a factor of about 4. The figures in this paragraph are worked out outside
Lean, not proved: the true worst-case error gain and the true largest state are sums over the
filter's whole impulse response, which no theorem here bounds.

Where the condition `cInf·K·κ·β < 1 − ρ` fails, as in f32 at 82 Hz, the biquad whole-block
`_of_inputs` theorems (`filt_*_block_error_of_inputs`, `process_*_block_error_of_inputs`) prove
nothing, as for the other whole-block theorems. The hypotheses of `noOverflow_f32_of_inputs`
cannot all hold there either: its `ρ·Ê + K·κ·(α + β·Sb) ≤ Ê`, `cInf·(R + Ê) ≤ Sb`, `N(r) ≤ R` and
`N(S − r) ≤ Ê` together imply that condition when `α > 0` and `cInf·K·κ > 0`
(`biquad.smallness_of_invariant`). Both of these always hold here: `α = localErrBase_f32` is
positive (for `M ≥ 0`) because `η > 0` (`localErrBase_pos`), and `cInf·K·κ > 0` for every
`complexPolesContraction` (`complexPolesContraction_cInf_K_roundGain_pos`).

For the SVF, the theorems below take `CoeffsF64::low_pass` and `CoeffsF32::low_pass` with
`Q = 0.7071` at 48 kHz (so `k` is `1/0.7071` rounded to the precision, and the mix is `(0, 0, 1)`),
with `M = 1` (inputs at most 1 in size) and a start from zero, for stored coefficients whose real
values are exact numbers given in `Svf/BlockF64.lean` and `Svf/BlockF32.lean`
(`svf.lowPass20Hz_f64`, `svf.lowPass20Hz_f32` and so on, each with its bits). That these are the
values the Rust design functions store is worked out outside Lean, not proved: they come from
running them, and `g` comes from libm's `tan` (`tanf` in f32), which is outside the model.

For each row the theorem proves, with `svf.complexPolesContraction` and the `Sb` shown:

- the stored coefficients meet its conditions (`d > 0`, `g·k > 0`, `k² < 4·(1/d − g·(g + k))`);
- the condition `cInf·(R + Ê) ≤ Sb` of the whole-block theorems holds;
- `outGain·cInf·Ê + Ly` (the bound on each output's error), its value in decibels relative to
  1.0, and `V = stepValueBound_f32` / `_f64` (the cap of the whole-block `_of_inputs` theorems)
  are at most the values shown;
- `V·10³⁵ ≤` the largest finite value.

| Precision | Cutoff | `outGain·cInf·Ê + Ly` | In dB | `Sb` (chosen) | `V` | Theorem |
|---|---|---|---|---|---|---|
| f32 | 20 Hz | ≤ 0.0126 | ≤ −37.9 dB | 11.68 | ≤ 165 | `svf.lowPass20Hz_bounds_f32` |
| f32 | 100 Hz | ≤ 0.00267 | ≤ −51.4 dB | 11.69 | ≤ 166 | `svf.lowPass100Hz_bounds_f32` |
| f32 | 1 kHz | ≤ 0.000459 | ≤ −66.7 dB | 11.88 | ≤ 180 | `svf.lowPass1kHz_bounds_f32` |
| f32 | 10 kHz | ≤ 0.000475 | ≤ −66.4 dB | 14.78 | ≤ 409 | `svf.lowPass10kHz_bounds_f32` |
| f64 | 20 Hz | ≤ 2.35 × 10⁻¹¹ | ≤ −212.5 dB | 11.67 | ≤ 165 | `svf.lowPass20Hz_bounds_f64` |
| f64 | 100 Hz | ≤ 4.98 × 10⁻¹² | ≤ −226.0 dB | 11.69 | ≤ 166 | `svf.lowPass100Hz_bounds_f64` |
| f64 | 1 kHz | ≤ 8.55 × 10⁻¹³ | ≤ −241.3 dB | 11.88 | ≤ 180 | `svf.lowPass1kHz_bounds_f64` |
| f64 | 10 kHz | ≤ 8.84 × 10⁻¹³ | ≤ −241.0 dB | 14.78 | ≤ 409 | `svf.lowPass10kHz_bounds_f64` |

The values shown were chosen a little above the values of the formulas (worked out outside Lean,
not proved), so each proved bound can be slightly weaker than the formula's value. `p` and
`ρ = √(1 − 2gdk)` are not rational: each theorem bounds them by rational numbers whose squares
are on either side of `p²` and `1 − 2gdk` (`svf.complexPolesContraction_bounds`), and
`svf.block_bounds_le` and `svf.block_bounds_of_rat_f64` / `_f32` leave arithmetic on rational
numbers, which `norm_num` checks.

The biquad table above has rows at 100 Hz, 1 kHz and 10 kHz for an RBJ-cookbook low-pass with the
same `Q` and sample rate. The SVF's numbers are smaller at 100 Hz and 1 kHz and larger at 10 kHz, in
both precisions (in f32 at 1 kHz, at most 0.000459 against at most 0.0542). These are upper bounds
on each proof's bound, so only in f32 at 100 Hz, where the biquad's bound is also proved to be at
least 17, is the SVF's bound itself proved smaller. Nothing here compares the filters' actual
errors, or proves that they have the same frequency response. One reason for the difference: with
`svf.complexPolesContraction`, `cInf` and `K` are about 3.41 and 2.41 at every cutoff (worked out
outside Lean, not proved), while the biquad's `cInf` grows like `1/ω` as the cutoff falls (worked
out outside Lean, not proved). There is no biquad row at 20 Hz (see "Observations").

## Fused multiply-add functions (the `std` feature)

With the cargo feature `std`, the crate also has `one_pole::step_fma_f64` / `process_fma_f64`,
`smoother::step_fma_f64` / `process_fma_f64` and `step_coeff_fma_f64` / `process_coeff_fma_f64`,
`allpass1::step_fma_f64` / `process_fma_f64`,
`biquad::step_fma_f64` / `process_fma_f64`, `biquad::step_df1_fma_f64` / `process_df1_fma_f64` /
`process_df1_cascade_fma_f64` / `process_df1_varying_fma_f64`,
`svf::step_fma_f64` / `process_fma_f64`, `svf_smoothed::step_fma_f64` / `process_fma_f64`,
`halfband::upsample_step_fma_f64`, `downsample_step_fma_f64`, `downsample_split_step_fma_f64`,
`upsample_fma_f64`, `downsample_fma_f64` and `downsample_split_fma_f64`,
`crossfade::linear_step_fma_f64` / `linear_fma_f64` and `equal_power_step_fma_f64` /
`equal_power_fma_f64`, `interp2::process_fma_f64`, `complex::mul_fma_f64`,
`convolution::process_fma_f64`, `process_crossfade_fma_f64` and `process_two_stage_fma_f64`, and
their `_f32` versions. They call Rust's `mul_add`, which Aeneas translates to Lean's `Float.fma` /
`Float32.fma`: `x·y + z` computed exactly and rounded once (Lean core's model
`Float.Model.UnpackedFloat.fma`). Which products are fused is fixed by the code, on every
processor:

| Rust function | Computes (each `fma(a, b, z)` is `a·b + z` rounded once; every other operation rounded on its own) |
|---|---|
| `one_pole::step_fma_*` | `y = fma(a, state, x)` |
| `smoother::step_coeff_fma_*`, `step_fma_*` | `y = fma(c, x - state, state)`, with `c` as given, or `c = 1 - a` (computed once per block by `process_fma_*`) |
| `allpass1::step_fma_*` | `y = fma(c, x - y1, x1)`, with the new state `(x1, y1) = (x, y)` |
| `biquad::step_fma_*` | `y = fma(b0, x, s1)`, `s1' = fma(b1, x, -(a1·y)) + s2`, `s2' = fma(b2, x, -(a2·y))` |
| `biquad::step_df1_fma_*` | `y = fma(-a2, y2, fma(-a1, y1, fma(b2, x2, fma(b1, x1, b0·x))))`, with the new state `(x1, x2, y1, y2) = (x, x1, y, y1)` |
| `svf::step_fma_*` | `hp = (fma(-(k + g), s1, x) - s2)·d`, `bp = fma(g, hp, s1)`, `lp = fma(g, bp, s2)`, `s1' = fma(g, hp, bp)`, `s2' = fma(g, bp, lp)`, `y = fma(m_lp, lp, fma(m_hp, hp, m_bp·bp))` |
| `svf_smoothed::step_fma_*` | the filtering is `svf::step_fma_*`; the glides and the coefficients are those of the unfused functions |
| `halfband::*_fma_*` | each cell `t = fma(a, s - y1, x1)`, with the new state `(x1, y1) = (s, t)` |
| `crossfade::linear_step_fma_*` | `from` at `f = 0`, `to` at `f = 1`, otherwise `y = fma(f, to, (1 - f)·from)` |
| `crossfade::equal_power_step_fma_*` | the same ends, otherwise `y = fma(w_to, to, w_from·from)`, with `w_from = cos(f·FRAC_PI_2)` and `w_to = sin(f·FRAC_PI_2)` |
| `interp2::process_fma_*` | for each output `s = h[p]·x[m]`, then `s = fma(h[2i + p], x[m - i], s)` for `i = 1, 2, …`, with `p` 0 for the even outputs and 1 for the odd ones |
| `complex::mul_fma_*` | `re = fma(a, c, -(b·d))`, `im = fma(a, d, b·c)`, for `(a + ib)·(c + id)` |
| `convolution::process_fma_*`, `process_crossfade_fma_*`, `process_two_stage_fma_*` | in the product of two spectra, for `0 < k < B`, `fma(xr, hr, -(xs·hs))` at `k` and `fma(xr, hs, xs·hr)` at `B + k`, with `xr`, `hr` the factors' values at `k` and `xs`, `hs` those at `B + k` |

For `one_pole`, `smoother`, `allpass1`, `biquad::step_fma_*` and `svf`, this is the grouping clang
gives the unfused expressions under its default `-ffp-contract=on`, which fuses a product into the
addition or subtraction that uses it, within one expression, trying the left operand first; on Apple
silicon each `fma` is then one instruction (worked out outside Lean, not proved). So each of those
fused filter steps computes the same as the same step written that way in C or C++ and compiled by
clang there (worked out outside Lean, not proved: checked against Apple clang 17, arm64, -O2). For
the SVF this is the step only. Its coefficients, `d` included, come from `CoeffsF64::new` and the
design functions, which do not fuse, while clang also fuses `1 + g·(g + k)` in
`d = 1/(1 + g·(g + k))`; so a C or C++ SVF built that way can get a different `d`, and the whole
filter matches only if `d` is computed unfused there too (worked out outside Lean, not proved).

| Rust function | Theorem | File | Says |
|---|---|---|---|
| (Lean's `Float.fma`, `Float32.fma`) | `real_fma_f64`, `real_fma_f32` | `FmaFacts.lean` | **One rounding.** When `x`, `y`, `z` and `x.fma y z` are finite: the real value of `x.fma y z` is `x·y + z` rounded to nearest, ties to even (FloatLib's `roundAt`). |
| (the same) | `abs_real_fma_sub_le_f64`, `abs_real_fma_sub_le_f32` | `FmaFacts.lean` | Under the same conditions, `x.fma y z` is within `u·\|x·y + z\| + η` of `x·y + z`: the bound of one `+`, `-`, `*` or `/` (`abs_real_add_sub_le_f64` and the others). |
| (the same) | `isFinite_fma_f64`, `isFinite_fma_f32` | `FmaFacts.lean` | When `x`, `y` and `z` are finite and `\|x·y + z\|` is at most the largest finite value, `x.fma y z` is finite. |
| (the same) | `real_fma_eq_floatLib_fma_f64`, `real_fma_eq_floatLib_fma_f32` | `FmaFacts.lean` | When `x`, `y`, `z`, `x.fma y z` and FloatLib's own `Model.fma` of the three are finite, the two have the same real value. |
| (Lean's negation) | `real_neg_f64`, `real_neg_f32`, `isFinite_neg_f64`, `isFinite_neg_f32` | `FmaFacts.lean` | Negating a finite float is exact: the result is finite, with the negated real value. |
| `one_pole::step_fma_f64`, `process_fma_f64` | `one_pole.step_fma_f64_eq`, `one_pole.process_fma_f64_spec` | `OnePole/FmaF64.lean` | Exactly `a.fma state x` in binary64; never fails; the block's outputs and final state are those of applying it to each sample in turn (`filt_fma_f64`). |
| `one_pole::step_fma_f64` | `one_pole.step_fma_f64_error` | `OnePole/FmaF64.lean` | When `a`, `state`, `x` and the result are finite, one fused step is within `u·\|x + a·state\| + η` (`abs_real_fma_sub_le_f64`), and so within the unfused step's bound `stepErr` (`one_pole.step_fma_f64_error`), of exact real arithmetic. |
| `one_pole::process_fma_f64` | `one_pole.process_fma_f64_block_error`, `one_pole.process_fma_f64_block_error_of_inputs` | `OnePole/FmaF64.lean` | **Whole-block error.** The conditions and the bound `E` of `process_f64_block_error` and `process_f64_block_error_of_inputs`, with no fused step overflowing (`NoOverflowFma_f64`: every input and output finite) in place of `NoOverflow_f64`, or proved from the inputs under the same cap. The one-pole table rows above are about `E` and `B` alone, so they hold for the fused filter too. |
| `one_pole::*_fma_f32` | the `_f32` versions of the four theorems above | `OnePole/FmaF32.lean` | The same in binary32. |
| `smoother::step_fma_f64`, `process_fma_f64`, `step_coeff_fma_f64`, `process_coeff_fma_f64` | `smoother.step_fma_f64_eq`, `smoother.step_coeff_fma_f64_eq`, `smoother.process_fma_f64_spec`, `smoother.process_coeff_fma_f64_spec` | `Smoother/FmaF64.lean` | Exactly `(1 - a).fma (target - state) state` and `c.fma (target - state) state` in binary64; never fail; the blocks give exactly `filt_fma_f64 (1 - a)` (with `1 - a` computed once) and `filt_fma_f64 c`. |
| `smoother::step_fma_f64` | `smoother.step_fma_f64_error` | `Smoother/FmaF64.lean` | When `c`, `state`, `x`, the rounded difference `x - state` and the result are finite, one fused step is within the unfused step's bound `stepErr (1 - C) u η S X` of the exact step `S + C·(X - S)`. |
| `smoother::process_fma_f64`, `process_coeff_fma_f64` | `smoother.process_fma_f64_block_error`, `process_fma_f64_block_error_of_inputs`, `process_fma_f64_settle_of_inputs`, and the `process_coeff_fma_f64` versions | `Smoother/FmaF64.lean` | **Whole-block error and settling.** The statements of the unfused `process_f64` and `process_coeff_f64` theorems, with the same `E` and conditions (`NoOverflowFma_f64`: every input, difference and output finite, in place of `NoOverflow_f64` where no-overflow is assumed; the `_of_inputs` and `_settle_` forms have exactly the unfused conditions). The smoother table rows above are about `E`, `outBound` and the stability condition alone, so they hold for the fused functions too. |
| `smoother::*_fma_f32` | the `_f32` versions of the theorems above | `Smoother/FmaF32.lean` | The same in binary32. |
| `allpass1::step_fma_f64`, `process_fma_f64` | `allpass1.step_fma_f64_eq`, `allpass1.process_fma_f64_spec` | `Allpass1/SpecF64.lean` | Exactly `c.fma (x - y1) x1` in binary64, with the new state `(x, y)` (`apStep_fma_f64`); never fails; the block gives exactly `filt_fma_f64`. |
| `allpass1::step_fma_f64` | `allpass1.apStep_fma_f64_error`; `allpass1.stepErr_of_roundings_fma` (`Allpass1/Block.lean`, real numbers) | `Allpass1/BlockF64.lean` | When `c`, the state, `x`, the rounded difference `x - y1` and the result are finite, one fused step is within the unfused step's bound `stepErr C u η X1 Y1 X` of the exact step. |
| `allpass1::process_fma_f64` | `allpass1.process_fma_f64_block_error`, `allpass1.process_fma_f64_block_error_of_inputs` (and `noOverflowFma_f64_of_inputs`) | `Allpass1/BlockF64.lean` | **Whole-block error.** The statements of `process_f64_block_error` and `process_f64_block_error_of_inputs`, with the same `E` and conditions (`NoOverflowFma_f64`: every input, difference and output finite, in place of `NoOverflow_f64` where no-overflow is assumed; the `_of_inputs` form has exactly the unfused conditions). |
| `allpass1::*_fma_f32` | the `_f32` versions of the theorems above | `Allpass1/SpecF32.lean`, `Allpass1/BlockF32.lean` | The same in binary32. |
| `biquad::step_fma_f64`, `process_fma_f64` | `biquad.step_fma_f64_eq`, `biquad.process_fma_f64_spec` | `Biquad/FmaF64.lean` | Exactly `tdf2_fma_f64` (the grouping above) in binary64; never fails; the block gives exactly `filt_fma_f64`. |
| `biquad::step_fma_f64` | `biquad.tdf2_fma_f64_localErr`; `biquad.step_localErr_fma` (`Biquad/Fma.lean`, real numbers) | `Biquad/FmaF64.lean` | Under the conditions of `tdf2_f64_localErr`, with `StepFiniteFma_f64` (the six rounded results finite) in place of `StepFinite_f64`: the output and both new state values are within the same `α + β·Sb`. |
| `biquad::process_fma_f64` | `biquad.process_fma_f64_block_error`, `biquad.process_fma_f64_block_error_of_inputs` | `Biquad/FmaF64.lean` | **Whole-block error.** The statements of `process_f64_block_error` and `process_f64_block_error_of_inputs`, with the same constants and conditions (`NoOverflowFma_f64` in place of `NoOverflow_f64`), for the fused function. Every bound on those constants proved for particular coefficients (the biquad table above) therefore holds for the fused filter too. |
| `biquad::*_fma_f32` | the `_f32` versions of the theorems above | `Biquad/FmaF32.lean` | The same in binary32. |
| `biquad::step_df1_fma_f64`, `process_df1_fma_f64`, `process_df1_varying_fma_f64`, `process_df1_cascade_fma_f64` | the direct form I theorems of `Biquad/Df1SpecF64.lean` with `_fma_f64` in place of `_f64` (`biquad.step_df1_fma_f64_eq`, `biquad.process_df1_fma_f64_spec`, `biquad.process_df1_varying_fma_f64_signal`, `biquad.process_df1_fma_f64_append` and the others) | `Biquad/Df1FmaF64.lean` | The same statements, with `df1_fma_f64` (the grouping above) in place of `df1_f64`. |
| `biquad::process_df1_fma_f64` | `biquad.process_df1_fma_f64_block_error`, `biquad.process_df1_fma_f64_block_error_of_inputs` (and `df1_fma_f64_localErr`, `df1StepFiniteFma_f64`, `df1NoOverflowFma_f64_of_inputs`) | `Biquad/Df1FmaF64.lean` | **Whole-block error.** The statements of `process_df1_f64_block_error` and `process_df1_f64_block_error_of_inputs`, with the same constants and conditions (`Df1NoOverflowFma_f64`, about the fused step's five rounded results, in place of `Df1NoOverflow_f64`). |
| `biquad::*_df1_*fma_f32` | the `_f32` versions of the two rows above | `Biquad/Df1FmaF32.lean` | The same in binary32. |
| `svf::step_fma_f64`, `process_fma_f64` | `svf.step_fma_f64_eq`, `svf.process_fma_f64_spec` | `Svf/FmaF64.lean` | Exactly `svfStep_fma_f64` (the grouping above) in binary64; never fails; the block gives exactly `filt_fma_f64`. |
| `svf::step_fma_f64` | `svf.svfStep_fma_f64_localErr`; `svf.step_localErr_fma` (`Svf/Fma.lean`, real numbers) | `Svf/FmaF64.lean` | Under the conditions of `svfStep_f64_localErr`, with `StepFiniteFma_f64` (the eleven rounded results finite) in place of `StepFinite_f64`: the output is within the same `Ly` and the new state within the same `Ls`. |
| `svf::process_fma_f64` | `svf.process_fma_f64_block_error`, `svf.process_fma_f64_block_error_of_inputs` | `Svf/FmaF64.lean` | **Whole-block error.** The statements of `process_f64_block_error` and `process_f64_block_error_of_inputs`, with the same constants and conditions (`NoOverflowFma_f64` in place of `NoOverflow_f64`), for the fused function; so the SVF table's bounds hold for it too. |
| `svf::*_fma_f32` | the `_f32` versions of the theorems above | `Svf/FmaF32.lean` | The same in binary32. |
| `svf_smoothed::step_fma_f64`, `process_fma_f64` | `svf_smoothed.step_fma_f64_eq`, `svf_smoothed.process_fma_f64_spec`, `svf_smoothed.process_fma_f64_append`, `svf_smoothed.process_fma_f64_varying`, `svf_smoothed.process_fma_f64_eq_svf`, `svf_smoothed.process_fma_f64_eq_svf_of_redesign` | `SvfSmoothed/SpecF64.lean` | The statements of the unfused theorems, with `svf.svfStep_fma_f64` in place of `svf.svfStep_f64` and `svf::process_fma_f64` in place of `svf::process_f64`, and the same coefficients (`coeffsAt_f64`). |
| `svf_smoothed::*_fma_f32` | the `_f32` versions of the theorems above | `SvfSmoothed/SpecF32.lean` | The same in binary32. |
| `halfband::*_fma_f64` | `halfband.upsample_step_fma_f64_spec`, `halfband.downsample_step_fma_f64_spec`, `halfband.downsample_split_step_fma_f64_spec`, `halfband.upsample_fma_f64_spec`, `halfband.downsample_fma_f64_spec`, `halfband.downsample_split_fma_f64_spec` | `Halfband/SpecF64.lean` | The statements of the unfused functions' theorems, with the cell `a.fma (s - y1) x1` in binary64 (`cellOut_fma_f64`) in place of `cellOut_f64`. No error bound is proved for them. |
| `halfband::*_fma_f32` | the `_f32` versions of the theorems above | `Halfband/SpecF32.lean` | The same in binary32. |
| `crossfade::linear_step_fma_f64`, `equal_power_step_fma_f64` | `crossfade.linear_step_fma_f64_eq`, `crossfade.equal_power_step_fma_f64_eq`, and `crossfade.linMixFma_f64_zero`, `_negZero`, `_one` and the `eqpMixFma_f64` ones | `Crossfade/SpecF64.lean` | Exactly `linMixFma_f64 f from to` and `eqpMixFma_f64 f from to`; never fail. The ends are those of the unfused functions; otherwise `f.fma to ((1 - f) * from)` and `(eqpTo_f64 f).fma to (eqpFrom_f64 f * from)` in binary64. |
| `crossfade::linear_fma_f64`, `equal_power_fma_f64` | `crossfade.linear_fma_f64_spec`, `crossfade.equal_power_fma_f64_spec`, and the `_lands`, `set_target_…_lands` and `_append` theorems with `linear_fma_f64` and `equal_power_fma_f64` in the name | `Crossfade/SpecF64.lean` | The statements of the unfused blocks' theorems, with `linMixFma_f64` and `eqpMixFma_f64`. |
| `crossfade::linear_step_fma_f64` | `crossfade.linMixFma_f64_error` | `Crossfade/BridgeF64.lean` | The statement of `linMix_f64_error`, with the same conditions and bound, for `linMixFma_f64`. No error bound is proved for the equal-power curve. |
| `crossfade::*_fma_f32` | the `_f32` versions of the theorems above | `Crossfade/SpecF32.lean`, `Crossfade/BridgeF32.lean` | The same in binary32. |
| `interp2::process_fma_f64` | `interp2.process_fma_f64_ok`, `interp2.process_fma_f64_eq`, `interp2.process_fma_f64_append` | `Interp2/FmaF64.lean` | The statements of `process_f64_ok`, `process_f64_eq` and `process_f64_append`, with each step `s = h[2i + p].fma S[L + m - i] s` (`outSampleFma_f64`); the first product is a plain one. |
| `interp2::process_fma_f64` | `interp2.process_fma_f64_eq_zero_stuffed`, `interp2.process_fma_f64_error` | `Interp2/FmaF64.lean` | The statements of `process_f64_eq_zero_stuffed`, against the whole filter with the same fused steps (`directFma_f64`), and of `process_f64_error`, with the same bound and conditions, for the fused function. |
| `interp2::process_fma_f32` | the `_f32` versions of the five theorems above | `Interp2/FmaF32.lean` | The same in binary32. |
| `complex::mul_fma_f64` | `complex.mul_fma_f64_eq` | `Complex/SpecF64.lean` | Exactly `cmulFma_f64`, `(fma(a, c, -(b * d)), fma(a, d, b * c))`, in binary64; never fails. No error bound is proved for it. |
| `complex::mul_fma_f32` | `complex.mul_fma_f32_eq` | `Complex/SpecF32.lean` | The same in binary32. |
| `convolution::process_fma_f64`, `process_crossfade_fma_f64` | `convolution.process_fma_f64_ok`, `convolution.process_fma_f64_eq`, `convolution.process_fma_f64_invalid`, `convolution.process_fma_f64_calls` (and `convolution.process_fma_f64_step`), `convolution.process_crossfade_fma_f64_ok`, `convolution.process_crossfade_fma_f64_eq`, `convolution.process_crossfade_fma_f64_invalid`, `convolution.process_crossfade_fma_f64_eq_process` | `Convolution/FmaF64.lean` | The statements of the unfused `process_f64` and `process_crossfade_f64` theorems, with `mulReFma_f64 = fma(xr, hr, -(xs * hs))` and `mulImFma_f64 = fma(xr, hs, xs * hr)` for `mulRe` and `mulIm`. No error bound is proved for them. |
| `convolution::process_two_stage_fma_f64` | `convolution.two_stage.process_two_stage_fma_f64_ok`, `convolution.two_stage.process_two_stage_fma_f64_eq`, `convolution.two_stage.process_two_stage_fma_f64_invalid`, `convolution.two_stage.process_two_stage_fma_f64_calls` | `Convolution/TwoStageF64.lean` | The statements of the unfused `process_two_stage_f64` theorems, with `process_fma_f64` for both stages. No error bound is proved for it. |
| `convolution::*_fma_f32` | the `_f32` versions of the theorems above | `Convolution/FmaF32.lean`, `Convolution/TwoStageF32.lean` | The same in binary32. |

The fused functions round less often (one, two, two, six and eleven distinct rounded results per
step for the one-pole, the smoother, the first-order all-pass, the biquad and the SVF, against
two, three, three, nine and sixteen; a property of the code, not proved), but the bounds proved
for them are the unfused ones: correct, and no tighter. Tighter bounds for the fused functions
are not proved.

For `complex::mul_fma_*` and the fused functions of `convolution` only the computed operations are
proved: no error bound is proved for them, and whether a C compiler contracts the textbook product
the same way is not checked. The grouping of `crossfade::*_fma_*` is not checked against a C
compiler either.

## Observations (not proofs)

What is listed here is observed or expected behavior, not proved.

- The whole-block bounds are worst cases, and the errors seen in the measurements below are
  smaller: by a factor of about 2 to 4 for the one-pole and the smoother, about 200 to 1,100 for
  the SVF, and about 1,000 to 100,000 for the biquad, more with `realPolesContraction` for poles
  close together. The gain ramp's largest errors are 3.2 (f32) and 5.5 (f64) times below their
  bounds, and no gain came closer than 1.7 times (measured, not proved).
- At low cutoffs in f32 the SVF's whole-block theorem gives a bound where the biquad's, used with
  `biquad.complexPolesContraction`, gives none. At 20 Hz the SVF's bound is at most 0.0126
  (`svf.lowPass20Hz_bounds_f32`, proved), while for the RBJ-cookbook biquad the condition
  `cInf·K·κ·β < 1 − ρ` fails at every cutoff below about 82.4 Hz where the stored poles are complex
  (worked out outside Lean, not proved; it is proved to fail at 82 Hz,
  `biquad.lowPass82Hz_smallness_fails_f32`). That the SVF's actual errors are smaller than the
  biquad's at low cutoffs is expected, not proved.
- For RBJ-cookbook low-pass and high-pass biquads (which have the same poles), binary32 coefficients
  can put a pole on or outside the unit circle at very low cutoffs (worked out outside Lean, in
  Python, not proved; `Q` = 0.5, 0.7071, 2 and 10, cutoffs in 0.01 Hz steps up to 200 Hz and 1 Hz
  steps up to half the sample rate, testing `a2 < 1` and `|a1| < 1 + a2`). With the coefficients
  computed in binary64 and then rounded to binary32, this happens at some cutoffs below about 2.1 Hz
  at 44.1 kHz, 2.2 Hz at 48 kHz and 4.4 Hz at 96 kHz. With them computed in binary32 throughout, it
  happens at some cutoffs up to about 2.8 Hz at 44.1 kHz, 3 Hz at 48 kHz and 6 Hz at 96 kHz, the
  worst case being `Q = 0.5`. It also happens at some cutoffs within 6 Hz of half the sample rate.
  One case is proved for specific stored values: the binary32 coefficients in `lowPass1Hz_f32`,
  which are those of a 1 Hz Butterworth low-pass at 48 kHz (worked out outside Lean, not proved),
  have a pole at exactly 1 (`biquad.lowPass1Hz_pole_one_f32`).

### How close the bounds are to the errors seen (measured, not proved)

The tables compare each proved bound in the worked examples above, and the gain ramp's bound,
with the largest error seen when running the Rust code. Every "observed" figure and every ratio
is measured, not proved, and says nothing about inputs that were not tried: the largest error
over all inputs can be larger than the one observed, so each ratio may overstate how loose the
bound is.

How it was measured:

- The ignored test `tests/looseness.rs`, run with
  `cargo test --release --features std --test looseness -- --ignored --nocapture`
  (Rust 1.93.1, Apple silicon).
- Each filter starts from zero and filters blocks of 2²⁰ (1,048,576) samples, one call to
  `process_f32` / `process_f64` per block, with the stored coefficients of the theorems (for the
  SVF, the run checks that the design functions store them).
- Inputs, each at most 1 in size (so `M = 1`, as in the examples): uniform random in [−1, 1) and
  random ±1, 8 seeds each; alternating ±1; a constant 1 (a step); a sine and a square wave at the
  cutoff (for the one-pole and the smoother, at `(1 − |a|)/2π` cycles per sample); and ±1 with the
  signs of the filter's impulse response read backwards, repeated. That last input makes the
  exact output nearly as large as any input at most 1 in size can, once per period (worked out
  outside Lean, not proved).
- Every output is compared with the same filter run on the same stored coefficients, starting
  state and inputs in double-double arithmetic (about 106 bits), standing in for the exact
  arithmetic the theorems compare against. That reference's own error is estimated to be below
  about 10⁻²⁰ (worked out outside Lean, not proved): each double-double operation is within a few
  units of 2⁻¹⁰⁴ (about 10⁻³¹) of its exact result, relative to its size; there are at most 16
  operations per sample; the values are at most about 10³ in size; and the largest error gain of
  these filters, from an error in the state to the output, is below about 10⁶ (about 6.4 × 10⁵
  for the f64 biquad at 10 Hz, the largest here).
- The gain ramp's gains are read by ramping a block of ones and compared with the exact line
  `S + (E - S)·i/n`, for 14 pairs of `start` and `end` (6 chosen, 8 random in [−2, 2)) and
  block lengths 3, 64, 1,000, 4,096, 48,000 and 2²⁰.

For the filters, the proved bound is the value shown in the tables above (each theorem proves
the bound is at most that value), and the ratio is that bound divided by the largest observed
error. The last column names the input that gave the largest error.

| Filter | Case | Proved bound | Largest observed error | Ratio | Input |
|---|---|---|---|---|---|
| one-pole | f32, `a` = 0.5 | 3.6 × 10⁻⁷ | 1.2 × 10⁻⁷ | 3.1 | uniform random |
| one-pole | f32, `a` = −0.5 (same theorem) | 3.6 × 10⁻⁷ | 1.2 × 10⁻⁷ | 3.1 | uniform random |
| one-pole | f32, `a` = 0.99 | 1.19 × 10⁻³ | 3.8 × 10⁻⁴ | 3.1 | step |
| one-pole | f32, `a` = −0.99 (same theorem) | 1.19 × 10⁻³ | 3.8 × 10⁻⁴ | 3.1 | alternating ±1 |
| one-pole | f32, `a` = 0.999 | 0.12 | 0.031 | 3.9 | step |
| one-pole | f64, `a` = 0.99 | 2.21 × 10⁻¹² | 7.1 × 10⁻¹³ | 3.1 | step |
| one-pole | f64, `a` = −0.99 (same theorem) | 2.21 × 10⁻¹² | 7.1 × 10⁻¹³ | 3.1 | alternating ±1 |
| one-pole | f64, `a` = 0.999 | 2.22 × 10⁻¹⁰ | 5.7 × 10⁻¹¹ | 3.9 | step |
| smoother | f32, `a` = 0.99 | 6.2 × 10⁻⁶ | 3.0 × 10⁻⁶ | 2.1 | step |
| smoother | f32, `a` = 0.999 | 6 × 10⁻⁵ | 3.0 × 10⁻⁵ | 2.0 | step |
| smoother | f64, `a` = 0.99 | 1.16 × 10⁻¹⁴ | 5.4 × 10⁻¹⁵ | 2.1 | step |
| smoother | f64, `a` = 0.999 | 1.12 × 10⁻¹³ | 5.5 × 10⁻¹⁴ | 2.0 | step |
| biquad | f32, 100 Hz | 17.1 | 1.8 × 10⁻⁴ | 97,000 | impulse-response signs |
| biquad | f32, 250 Hz | 0.979 | 6.1 × 10⁻⁵ | 16,000 | impulse-response signs |
| biquad | f32, 1 kHz | 0.0542 | 7.1 × 10⁻⁶ | 7,600 | step |
| biquad | f32, 10 kHz | 1.81 × 10⁻⁴ | 1.5 × 10⁻⁷ | 1,200 | uniform random |
| biquad | f32, 20 kHz | 0.0128 | 5.1 × 10⁻⁷ | 25,000 | random ±1 |
| biquad | f32, 1 kHz, `Q` = 0.4 | 0.00559 | 1.6 × 10⁻⁶ | 3,600 | step |
| biquad | f32, 1 kHz, `Q` = 0.5, `closePolesContraction` | 0.0122 | 2.1 × 10⁻⁶ | 5,900 | random ±1 |
| biquad | f32, 1 kHz, `Q` = 0.5, `realPolesContraction` | 734 | 2.1 × 10⁻⁶ | 3.5 × 10⁸ | random ±1 |
| biquad | f64, 10 Hz | 1.02 × 10⁻⁶ | 1.9 × 10⁻¹⁰ | 5,200 | step |
| biquad | f64, 100 Hz | 1.02 × 10⁻⁸ | 1.3 × 10⁻¹² | 7,600 | step |
| biquad | f64, 1 kHz | 1.01 × 10⁻¹⁰ | 7.4 × 10⁻¹⁵ | 14,000 | step |
| biquad | f64, 10 kHz | 3.37 × 10⁻¹³ | 3.1 × 10⁻¹⁶ | 1,100 | random ±1 |
| biquad | f64, 1 kHz, `Q` = 0.4 | 1.04 × 10⁻¹¹ | 3.0 × 10⁻¹⁵ | 3,500 | step |
| SVF | f32, 20 Hz | 0.0126 | 5.6 × 10⁻⁵ | 220 | step |
| SVF | f32, 100 Hz | 0.00267 | 4.2 × 10⁻⁶ | 640 | step |
| SVF | f32, 1 kHz | 0.000459 | 5.7 × 10⁻⁷ | 800 | impulse-response signs |
| SVF | f32, 10 kHz | 0.000475 | 4.9 × 10⁻⁷ | 980 | random ±1 |
| SVF | f64, 20 Hz | 2.35 × 10⁻¹¹ | 7.0 × 10⁻¹⁴ | 340 | step |
| SVF | f64, 100 Hz | 4.98 × 10⁻¹² | 6.3 × 10⁻¹⁵ | 790 | step |
| SVF | f64, 1 kHz | 8.55 × 10⁻¹³ | 1.0 × 10⁻¹⁵ | 840 | impulse-response signs |
| SVF | f64, 10 kHz | 8.84 × 10⁻¹³ | 7.9 × 10⁻¹⁶ | 1,100 | uniform random |

For the gain ramp the bound `u·\|S\| + 5u·\|E - S\| + (2n + 4)·η` depends on `start`, `end`
and the block length, so the table gives the largest error seen over all cases, the bound for
the case where it was seen, and their ratio; and, separately, the smallest ratio of bound to
error over every gain of every case.

| Precision | Largest observed error | Bound there | Ratio there | Smallest ratio over all gains |
|---|---|---|---|---|
| f32 | 2.8 × 10⁻⁷ | 8.9 × 10⁻⁷ | 3.2 | 1.7 |
| f64 | 3.0 × 10⁻¹⁶ | 1.7 × 10⁻¹⁵ | 5.5 | 1.7 |

Also measured, not proved:

- The fused functions (`process_fma_*`), which have the same proved bounds, gave the same or
  smaller largest errors in every row, each below its bound. With inputs of ±1 the fused and
  unfused biquads give the same outputs, since every product with the input is then exact
  (worked out outside Lean, not proved).
- The biquad bounds are the loosest, as the paragraph after the biquad examples above expects.

## What is assumed, not proved

- Charon and Aeneas translate the Rust code into Lean faithfully.
- Aeneas's float model (from the pinned `conjure` commit) has a single NaN, like Lean's own float
  model. Reading a NaN's sign or bits (`to_bits`, `is_sign_negative`, `is_sign_positive`, and
  `copysign` with a NaN sign) fails in the model (as a panic would), so a proof that code returns
  a value also proves that it never reads a NaN's sign or bits. Theorems here still compare
  floats with Lean's `=`, which counts all NaNs as equal; no theorem here states anything about
  NaN bit patterns or NaN signs, and the axiom check rejects any public theorem statement that
  names a NaN constant or one of the model's NaN-bits helpers (it sees only names written in the
  statement).
  `min`/`max` of +0 and −0 may return either; Rust leaves this open too, and the model does not
  let a proof depend on which. No proof here relies on which zero `min`/`max` returns.
- Not modeled: `sin`, `exp` and other transcendental functions from Rust's standard library,
  and the `NAN` constant. This crate uses none of them.
- The crate's one dependency, `libm` 0.2.16 (a pure-Rust port of the musl and FreeBSD math
  libraries, pinned exactly, default features off), is not translated. Its `tan`, `pow`, `sqrt`,
  `hypot`, `ilogb`, `scalbn`, `cos`, `sin`, `ceil`, `expm1`, `asinh`, `sinh`, `cosh`, `tanh`,
  `atan`, `exp`, `log10` and `exp10` (and the binary32 `tanf`, `powf`, `sqrtf`,
  `hypotf`, `ilogbf`, `scalbnf`, `cosf`, `sinf`, `ceilf`, `asinhf`, `sinhf`, `coshf`, `tanhf`,
  `atanf`, `expf`, `log10f` and `exp10f`) are modeled in the hand-written
  `Code/FunsExternal.lean` as unknown functions that always return a float and return the same float
  for the same arguments: `libm.tanModel_f64` and the others are Lean `opaque` constants, which no
  proof can look inside (they are not axioms). So the proofs assume that these functions never
  panic, always return, and return the same float for the same arguments. The proofs hold whatever
  float they return, so they don't depend on their accuracy, which is not proved here either. The
  complex division's error bounds instead take as a hypothesis, about each call they rely on, that
  `scalbn` scales exactly (`complex.ScalesExactly_f64`); in them `ilogb` is used only through the
  shift it gives, about which nothing is assumed. That nothing overflows in `analog::extrema_*`
  (`analog.extrema_f64_disc_finite`) takes as hypotheses the exponent `ilogb` gives and that
  `scalbn` rounds to nearest (`analog.IlogbBounds_f64`, `analog.ScalbnRounds_f64`). The theorem that
  real coefficients give quadratic roots with imaginary part `±0`
  (`complex.cquadRoots_f64_real_im_zero`) takes as hypotheses that `sqrt` is correctly rounded on
  finite arguments of at least 0, that `hypot(x, ±0)` is `|x|`, that `scalbn` keeps zeros, and the
  division's scaling (`complex.SqrtRounded_f64`, `complex.HypotOfZero_f64`,
  `complex.ScalbnKeepsZero_f64`, `complex.DividesExactly_f64`); the error bounds of
  `special::agm_*`, `ellipk_kp_*` and `ellipk_*` take that `sqrt` is correctly rounded
  (`complex.SqrtRounded_f64`); the theorems about `special::jacobi_*` at `-u` take that `sin` and
  `tanh` are odd and that `cos` and `cosh` are even (`special.LibmParity_f64`); that the
  constant-power gains are in `[0, 1]` (`output_stage.constantPower_f64_range`) takes that `sin` is
  finite and in `[0, 1]` for every finite number from 0 to 2; the Kaiser window's values at its
  center and ends (`kaiser.windowEntry_f64_center`, `kaiser.windowEntry_f64_first`) take that `sqrt`
  gives 1 for 1 and `+0` for `+0`; the theorems on the order and the error of the computed band
  edges (`analog.band_edges_f64_order`, `analog.band_edges_f64_error`) take, for the order, that
  `sqrt` returns a finite value of at least 1 for finite arguments of at least 1
  (`analog.SqrtGeOne_f64`), and for the error, that it is correctly rounded
  (`complex.SqrtRounded_f64`); and `compressor.gainReduction_f64_silence` takes that `log10` returns
  `-∞` for the size of the sample. That libm meets them is not proved. Nothing about the frequency
  responses of the coefficients the SVF design functions compute is proved.
- The processor does `f32`/`f64` arithmetic in its default mode: round to nearest, with subnormal
  results kept (no flush-to-zero) and subnormal inputs read as they are (no denormals-are-zero),
  and in IEEE single and double precision (not x87 extended precision, as 32-bit x86 without SSE2
  can). Hosts and plug-ins often turn on flush-to-zero; with it on, results near zero can differ
  from the model by more than `η`, and the error bounds are not proved for that mode. Which
  theorems would still describe the processor in that mode, and what proving bounds for it would
  take, is in the design note [`notes/flush-to-zero.md`](notes/flush-to-zero.md) (worked out
  outside Lean, not proved).
- Rust's `f32`/`f64` operations and Lean's `Float32`/`Float` operations are the same IEEE 754
  round-to-nearest operations. FloatLib relates Lean's floats to real numbers; nothing here
  verifies machine instructions or compiler optimizations. In particular, the proofs assume a
  separate multiply and add: Rust does not fuse `x + a * y` (or the smoother's
  `state + c * (x - state)`, or the biquad's `b0 * x + s1` and `b1 * x - a1 * y + s2`, or the
  SVF's `x - (k + g) * s1`, `1 + g * (g + k)`, `g * hp + s1`, `g * bp + s2`, `g * hp + bp`,
  `g * bp + lp` and its output mix, or the first-order all-pass's `c * (x - y1) + x1`, or the
  half-band cells' `(s - y1) * a + x1`, or the
  linear smoother's `target - step * (remaining as f64)`, or the crossfade's
  `(1 - f) * from + f * to` and `w_from * from + w_to * to`, or the algebraic soft clipper's
  `1.0 + v * v`, or the interpolated delay reads'
  weighted sum `((wm1 * xm1 + w0 * x0) + w1 * x1) + w2 * x2`) into one multiply-add instruction
  unless the code asks for `mul_add`, and the unfused functions do not.
- Aeneas translates Rust's `as usize` on a float to `Float.toUScalar .Usize` /
  `Float32.toUScalar .Usize`, Lean's conversion with Rust's rules: round toward zero, NaN to 0,
  and saturate at the largest `usize`. This is trusted, as the rest of the translation is
  (`delay::read_interp_*`, `svf_smoothed::ramp_steps_*` and `halfband::coeff_count_f64` use it).
  `toUScalar_usize_val_f64` / `_f32` prove what Lean's conversion gives for finite floats.
- Aeneas translates the float comparison `delay > 0.0` in `delay::read_interp_with_input_*` (an
  `f64` in both versions) to Lean's `Float` comparison `0 < delay`; this is trusted, like the rest
  of the translation. `delay.zero_lt_f64_iff` proves which floats pass Lean's comparison.
  The comparisons of the position in `output_stage::pan_gains_*` are translated and trusted the
  same way; `special.lt_iff_real_f64`, `output_stage.le_iff_real_f64` and the `_f32` ones
  prove that for finite floats Lean's comparisons are those of their values.
- The fused functions (`*_fma_*`, the `std` feature) do ask for it. For them the proofs assume
  that Rust's `f64::mul_add` / `f32::mul_add` computes IEEE 754's fused multiply-add, `a·b + c`
  rounded once to nearest, the operation of Lean's `Float.fma` / `Float32.fma` that Aeneas
  translates it to; done by the processor's instruction, or by the platform's software `fma`
  routine where there is none. That this grouping is the one clang chooses for
  `one_pole`, `smoother`, `allpass1`, `biquad::step_fma_*` and `svf` is worked out outside Lean, not
  proved.
- For the smoother (`smoother::*`), the floating-point error bound is proved, under the
  conditions above, against the exact smoother with the stored coefficient `c = 1 - a`
  (`process_f64_block_error`, `process_f32_block_error` and their `_of_inputs` forms). In
  floating point the smoother need not land exactly on a steady input `X`; what is proved is how
  far off it can be: after `n` samples, within `|A|^n·|S - X| + E` of `X`
  (`process_f64_settle_of_inputs`, `process_f32_settle_of_inputs`), with `E` at most the bounds
  shown for the values of `a` in the smoother table above, inputs at most 1 and a start from 0.
  The theorems in `Smoother/Exact.lean` are in exact arithmetic only.
- Not proved for the smoother: how much the exact smoother's outputs change when its coefficient
  is the rounded `c` rather than `1 - a` (this matters only when the value of `a` is outside 1/2
  to 2, where `c` can be rounded; `coeff_f64_error` / `coeff_f32_error` bound only the
  coefficient itself), how close to `X` the state actually comes to rest (only the upper bound
  is proved), and how `E` grows as `A` approaches 1.
- For the first-order all-pass (`allpass1::*`), the floating-point error bound is proved, under the
  conditions above, against the exact filter with the stored coefficient. In exact arithmetic its
  transfer function has magnitude 1 on the unit circle, where `1 + c·z⁻¹ ≠ 0`
  (`halfband.norm_allpass_real`). Not proved: that `coeff_*` gives a phase shift of 90° at the
  corner frequency, and that it gives `|c| < 1` for corner frequencies between 0 and half the sample
  rate (standard results, not proved in Lean; `coeff_*` depends on libm's `tan`, outside the model).
- For the crossfade (`crossfade::*`), not proved: an error bound for the equal-power curve, and that
  its computed weights' squares add to 1 (both depend on the accuracy of libm's `cos` and `sin`);
  that `mixPower_real` is the power of a mix of two zero-mean signals of the same power and
  correlation `r` (a standard result, not proved in Lean: M. Fink, M. Holters and U. Zölzer,
  DAFx-16, 2016, eqs. (2)–(11)); that a fade makes no audible click; and that a NaN position gives
  NaN (for the linear curve this follows from IEEE 754 rounding, not proved; for the equal-power
  curve, where libm's `cos` and `sin` of NaN are NaN, it is a property of the code, not proved).
- For interpolation to twice the rate (`interp2::*`), nothing is proved about the frequency
  response of the filter it is given: that it suppresses the images above the original band is a
  property of the caller's filter. The equality with the zero-stuffed signal says only that both are
  zeros where the output is zero, not that their signs agree.
- For the bypass (`bypass::*`), not proved: that a toggle makes no audible click (the crate's tests
  check one example's largest sample-to-sample change, with and without a fade; measured, not
  proved); and anything about a `latency` that is not the processor's.
- For mid/side (`mid_side::*`), not proved: that multiplying by `0.5` gives the same float as
  dividing by 2 (worked out outside Lean, not proved: both round `x/2`); which zero a round trip
  returns for a zero input: it can have the other sign (for example `left = -0.0`,
  `right = +0.0` comes back as `(+0.0, +0.0)`; follows from IEEE 754 rounding, not proved); and
  anything about NaN or infinite inputs.
- For the output stage (`output_stage::*`), not proved: how close the squares of the computed
  constant-power gains come to adding to 1, which depends on libm's `sin` (at the
  20,001 positions `k/10000` with `|k| ≤ 10000`, within `4e-16` in binary64 and `3e-7` in
  binary32; measured, not proved); that a NaN position gives NaN constant-power gains,
  because libm's `sin` of NaN is NaN (a property of the code, not proved); that a NaN
  gain or polarity gives NaN output, and that a glide of the position to an infinite target over
  several steps makes it NaN until it lands (each follows from IEEE 754 rounding, not proved); and
  anything about perceived position or loudness, or clicks (the tests measure the largest change
  between neighboring output samples with and without a glide).
- For the soft clippers (`clip::*`), not proved: anything about the values of `tanh_*` and
  `arctan_*`, and any bound or accuracy of `algebraic_*` (they depend on the values of libm's
  `tanh`, `atan` and `sqrt`, outside the model); and the harmonics M. Vicanek, "Waveshaper
  Harmonics", 2021, eqs. (9), (21) and (32), gives for the other three curves (a standard result,
  not proved in Lean; the tests compare them with the harmonics measured); and that the computed
  cubic never decreases. From one number to the next larger one, rounding can make the computed
  `tanh` and algebraic curves decrease, and in `f32` the `arctan` curve too: the tests list
  examples. None of the four does on a grid of spacing 1/4096 from -4 to 4, nor the cubic between
  neighbors, over every `f32` from 1/4 to 1 and 200,000 pseudo-random `f64` between 0 and 1
  (measured, not proved).
- For complex numbers (`complex::*`), not proved: the normwise bound of R. P. Brent, C. Percival and
  P. Zimmermann (Mathematics of Computation 76(259), 2007), that the product is within `√5·u·|z·w|`
  of the exact product without underflow or overflow, and the `2u·|z·w|` bound of C.-P. Jeannerod,
  P. Kornerup, N. Louvet and J.-M. Muller (Mathematics of Computation 86(304), 2017) for the fused
  product (each a standard result, not proved in Lean); any error bound for `mul_fma_*`; that libm's
  `ilogb` and `scalbn` behave as C specifies (exponent of `max(|c|, |d|)`; exact scaling by `2^n`
  unless the result overflows or falls below the normal range), so that `ScalesExactly` holds for
  `c` and `d` whenever `scalbn(d, n)` (and likewise `c`) stays in the normal range, and the scaled
  denominator is between 1 and 8 (worked out outside Lean, not proved); and what the code returns
  for infinite or NaN parts or a zero divisor: NaN (follows from IEEE 754 rounding, not proved;
  checked by the tests) where Annex G's recovery blocks, left out here, give an infinity or a zero
  (worked out outside Lean, not proved). A zero part of `z` multiplied by `1 + 0i` can come back
  with the other sign (follows from IEEE 754 rounding, not proved). For `sqrt_*` and `quad_roots_*`,
  not proved: any error bound for the computed root or roots; that for real `b` and `r` the sign
  rule picks the sign of `b` (worked out outside Lean, not proved); and what they return for
  infinite or NaN parts (a property of the code, not proved; the square root's cases are checked by
  the tests).
- For analog sections (`analog::*`), not proved: an error bound for `response_*` and the cascade
  functions against exact arithmetic on the coefficients (`response_*` is `complex::div_*` of
  the computed parts, so the division's error bounds apply to it against exact division of those
  parts, which `analog.magPart_f64_error` bounds); and what they return at a pole on the axis:
  NaN in both parts for `response_*` when `dr` and `di` are both zero, and `+∞` or NaN for
  `power_*` when the computed denominator is zero (follows from IEEE 754 rounding, not proved;
  checked by the tests).
- For peaks and dips (`analog::extrema_*`), not proved: an error bound for the computed `w` and
  `power` (their accuracy in the tests is measured, not proved); that a double root of `P` is not an
  extremum, and that rounding can still give a computed `disc` above zero there, reporting two
  nearly equal `w`, one peak and one dip (worked out outside Lean, not proved); and that the sorted
  order of `u` is also that of `w`, which needs libm's `sqrt` to be monotonic (a property of the
  code, not proved).
- For constant-slope filters (`analog::fractional_slope_*`), not proved: how close the slope is
  to `alpha` (the values in the doc comment of `fractional_slope_f64` are measured, not
  proved); that `fractional_slope_slope_*` is the derivative of `ln|H(jω)|` with respect to
  `ln ω` (§V eq. (7) of J. O. Smith, H. F. Smith, "Closed Form Fractional Integration and
  Differentiation via Real Exponentially Spaced Pole-Zero Pairs", arXiv:1606.06154 [cs.CE],
  7 June 2016; a standard result, not proved in Lean); any error bound of the computed sections
  against the exact ones; the high-frequency gain `r^(alpha·n_pairs)` (worked out outside Lean,
  not proved; checked by the tests); and that with `|alpha| > 1` each zero passes the
  neighboring pole (at `|alpha| = 1` it lands on it), so the poles and zeros no longer
  interleave (worked out outside Lean, not proved).
- For the Butterworth shelves (`analog::butterworth_low_shelf_*`), not proved: any error bound of
  the computed sections against the exact ones (it needs error bounds for libm's `pow` and `sin`,
  unknown functions here); the tests find their magnitude within their tolerances at the
  frequencies tested (measured, not proved). Worked out outside Lean, not proved, each checked by
  the tests: the steepest slope, `20·log10(2)·M·|g - 1|/(g + 1)` dB per octave in size; that
  `1/H_g(s) = H_(1/g)(s/v)`, with `H_g` the shelf of gain `g`; and the magnitudes of the low, high
  and band shelves made with `lp_to_lp_*`, `lp_to_hp_*` and `lp_to_bp_*` (the band shelf's checked
  at its center, at its edges and far away). Also worked out outside Lean, not proved: that every
  coefficient is finite in the intended range.
- For the frequency transforms (`analog::lp_to_lp_*`, `lp_to_hp_*`, `lp_to_bp_*`,
  `sections_from_poles_*`), not proved: any error bound of the computed sections against the
  exact ones (the band-pass sections depend on the computed roots of `complex::quad_roots_*`,
  for which none is proved; their accuracy in the tests is measured, not proved); that the
  computed roots are exact roots, which `bpSecond_real_transfer` takes as a hypothesis; and where
  each prototype pole goes under the band-pass substitution (worked out outside Lean, not
  proved).
- For the band edges (`analog::band_edges_*`, `q_from_edges_*`, `octaves_from_q_*`,
  `q_from_octaves_*`), not proved: any error bound for the last three (for the two octave functions
  it needs one for libm's `asinh` and `sinh`; the accuracy of all three in the tests is measured,
  not proved); the results outside the intended ranges that the doc comment of `band_edges_f64`
  lists (follows from IEEE 754 rounding, not proved; checked by the tests); and that a bilinear
  transform moves the edges (a standard result, not proved in Lean).
- For the Cookbook sections (`analog::cookbook::*`), not proved: that the stored coefficients'
  responses are within a bound of the exact formulas' values above (it needs error bounds for libm's
  `pow` and `sqrt`, unknown functions here); the tests find them within their tolerances at the
  frequencies tested (measured, not proved). Also not proved: that a shelf slope `S = 1` is the
  steepest whose level stays monotonic (the Cookbook's statement; a standard result, not proved in
  Lean). Worked out outside Lean, not proved: that in exact arithmetic `S = 1` gives `Q = 1/√2` for
  every gain; that `|H(j)|² = A⁴` is a level of `gain_db` decibels (and `A²` half of it); that
  replacing `s` by `s/ω₀` moves a section to `ω₀`; that `a * a` overflows to `+∞` above about 6165
  dB (770 dB in `f32`) and is subnormal below about -6153 dB (-759 dB in `f32`); that `pow` and
  `1 / a` overflow beyond about ±12330 dB (±1541 dB in `f32`), where `q_from_shelf_slope_*` returns
  NaN even for `slope = 1`; and that a `q` at or below `2^-1024` (`2^-128` in `f32`) makes `1 / q`
  infinite. Outside the intended range (`q > 0` and finite, `gain_db` finite, `0 < slope <= 1`):
  `q = 0` makes every coefficient that divides by `q` infinite, a NaN argument makes those computed
  from it NaN, `slope = +0.0` gives `0.0` and `-0.0` gives NaN, and for `slope > 1` the result is
  NaN when `(a + 1/a)·(1 - 1/slope) > 2` (follows from IEEE 754 rounding, not proved; checked by the
  tests).
- For the prototypes (`prototype::butterworth_*`), not proved: how close the stored poles are to the
  exact ones, or that they are in the left half-plane, which rest on libm's `sin` and `cos`
  (unknown functions here). For orders 1 to 64, each stored pole's magnitude is within `4e-16` of
  1 in `f64` and within `2e-7` in `f32`, and the poles of the pairs have a negative real part and a
  positive imaginary part (measured, not proved).
- For the Chebyshev prototypes (`prototype::chebyshev1_*`, `chebyshev2_*`), not proved: how close
  the stored poles, zeros and gain are to the exact ones, or that the stored poles are in the left
  half-plane, which rest on libm's functions. For orders 1 to 64, with ripples of 0.01, 0.5 and
  3 dB and attenuations of 20, 60 and 120 dB, in both precisions, the real parts are negative, the
  imaginary parts of the pairs positive, and the gain positive (measured, not proved). For
  orders 1 to 12 and the same levels, `|H(j)|²` evaluated in `f64` from the stored `f64` values is
  within a relative `1e-12` of `1/(1 + ε²)` for type I and `1e-10` of `1/(1 + e²)` for type II
  (measured, not proved).
- For the elliptic prototype (`prototype::elliptic_*`), not proved: the degree equation, its
  solution by the nome and the theta series, that a Landen step keeps the integral's value up to
  its factor, and that the poles, zeros and gain give the elliptic response (standard results, not
  proved in Lean; Mathlib has no Jacobi elliptic functions); any error bound; and that the
  complementary moduli it passes to `jacobi_*` are above 0. For orders 1 to 32, ripples of 0.001,
  0.01, 0.1, 0.5, 1 and 3 dB and attenuations of 20, 40, 60, 80, 100, 120, 150 and 200 dB, with a
  nome of at most 0.5 (0.2 in `f32`), the real parts are negative, the imaginary parts of the pairs
  positive, and pair 0 is nearest the axis (measured, not proved). The errors at the band edges and
  the range of the moduli in the module's documentation are measured, not proved.
- For the FFT (`fft_real::*`), not proved: any bound on the rounding error of `forward_*` and
  `inverse_*`. That the error of a radix-2 FFT, relative to the output in root mean square, is at
  most about `log2(n)` times a small multiple of the unit roundoff and the table's error is a
  standard result, not proved in Lean (N. J. Higham, *Accuracy and Stability of Numerical
  Algorithms*, 2nd ed., SIAM, 2002, ch. 24). On pseudo-random blocks of every size up to `2^20`, the
  root-mean-square error of a forward transform, inverse and rescaling was below `1e-15` of the
  block's root mean square in `f64` and `3e-7` in `f32` (measured, not proved). Also not proved:
  that scaling the input by a power of two scales every output by it exactly when no input is
  subnormal and no operation overflows or underflows, before or after (follows from IEEE 754
  rounding, not proved; checked by the tests).
- For convolution (`convolution::*`), not proved: any bound on the rounding error of the output.
  Against direct convolution, with pseudo-random filters of `N ≤ 64·B` samples and input, both in
  `[-1, 1)`, and `B ≤ 256`, the largest difference was below `2e-14·√N` in `f64` and `5e-7·√N` in
  `f32`; in two stages, for `N` one of `L + 1`, `3·L` and `20·L + 7` (`L = R·B`) and `(B, R)` one of
  `(1, 2)`, `(8, 8)`, `(64, 8)` and `(128, 4)`, it was below `2e-14·√N` in `f64` and `1e-6·√N` in
  `f32` (measured, not proved). Also not proved: that a host whose blocks do not have `B` samples
  adds up to `B` samples of latency by collecting them (worked out outside Lean, not proved).
- For FIR design (`fir_design::*`), not proved: any bound on the rounding error of `linear_phase_*`
  or `from_response_*`, or that the computed Hann window and the kernel of `linear_phase_*` are
  symmetric about `n/2`. For every power of two `n` from 2 to `2^20`, the window's entries `i` and
  `n - i` were equal in `f32` and within `2·f64::EPSILON` in `f64`; for a pseudo-random smooth
  target between 0 and 1 of each size, without a window and with the Hann window, the kernel's were
  within half the type's `EPSILON` (measured, not proved). Worked out outside Lean, not proved: that
  sampling the target at `n` points makes the impulse response wrap around (time aliasing), less so
  for a smooth target or a larger `n`, whatever the window; that a target with a phase must also
  have a delay of its own well inside `±n/2` samples to keep this small; that between the
  frequencies `2πk/n` the response without a window need not follow the target; and that a kernel
  whose tap 0 is not 0 need not have a delay of `n/2` samples between the frequencies `2πk/n`.
- For the Kaiser window design (`kaiser::*`), not proved: that the filter reaches the attenuation
  `A` (Kaiser's formulas for `β` and the order are empirical estimates; a standard result, not
  proved in Lean, and only approximate), and any bound on the rounding error of the window or the
  taps, which depend on libm's `pow`, `sqrt` and `sin` (unknown functions here). For `A` = 40, 60,
  80 and 100 dB and cutoffs of 0.5, 1, `π/2`, 2 and 2.6, in `f64` and `f32`, the ripple in the pass
  and stop bands was at worst 1.1 dB above `10^(-A/20)` for transition widths of 0.1 and 0.2, and
  5.5 dB for 0.8 (measured, not proved). For `A` = 130 and 160 dB, a transition width of 0.1 and a
  cutoff of 1, it was 2.6 and 4.0 dB above with the `f64` taps, and 2.8 and 13.4 dB with the `f32`
  taps (measured, not proved).
- For short-time analysis (`stft::*`), not proved: any bound on the rounding error of the
  magnitudes. For every power of two `n` from 8 to `2^14`, with the computed Hann window and table,
  and sines at the center of four pseudo-random bins from 2 to `n/2 - 2` for each of the amplitudes
  `A` = 0.001, 0.25, 1 and 100, every `mag[k]` was within `4·EPSILON·A` of the exact reading above,
  `EPSILON` being the type's (measured, not proved). Worked out outside Lean, not proved: that
  measuring time from the start of the stream instead of the frame multiplies bin `k` of frame `m`
  by `e^(-jπkm)`, which leaves the magnitude unchanged.
- For noise (`noise::*`), not proved: any statistical property of the output beyond the exact
  facts in the table above, such as the independence of successive values or a flat spectrum
  (none is measured here either); that `2^31` samples at 48 kHz last about 12.4 hours (worked
  out outside Lean, not proved); and which zero `add_*` returns for a `-0` sample with a level of
  value 0 (follows from IEEE 754 rounding, not proved).
- For the Bessel function (`special::bessel_i0_*`), not proved: that `special.besselI0_real`,
  the power series, is the modified Bessel function of the other definitions in the NIST Digital
  Library of Mathematical Functions (the solution of Bessel's modified differential equation, or
  the integral of eq. 10.32.1, <https://dlmf.nist.gov/10.32>; a standard result, not proved in
  Lean); that the result never
  decreases as `|x|` grows; and, outside the ranges of `i0_f64_error` and `i0_f32_error`, that
  the result is finite or not NaN (an infinite `x` or an overflow gives `+∞`, and a NaN `x` gives
  NaN: follows from IEEE 754 rounding, not proved; checked by the tests).
- For the half-band filters (`halfband::*`), not proved: that the designer's formulas give the
  elliptic half-band filter with the transition width asked for and the attenuation of
  `attenuation_f64` (a standard result, not proved in Lean; Mathlib has no Jacobi elliptic
  functions); any error bound for the stored coefficients, which depend on libm, outside the model:
  that they lie in `(0, 1)`, and that the filter reaches that attenuation up to the rounding given
  in the module's documentation (measured, not proved, for 1 to 64 coefficients at 24 transitions
  from `1e-9` to 0.4999); that the formula of `cell_group_delay_f64` is the group delay (a
  standard result, not proved in Lean); any error bound for the high band, for the fused functions,
  or from a state other than `+0.0`; and anything about a constant input of `-0.0`, which is not
  kept: from a state of `-0.0`, a cell whose coefficient is positive or `+0.0` turns it into `+0.0`
  (follows from IEEE 754 rounding, not proved).
- For the arithmetic-geometric mean and the elliptic integral (`special::agm_*`, `ellipk_kp_*`,
  `ellipk_*`), not proved: that `K(k) = ∫₀^{π/2} dθ/√(1 − k²·sin²θ)` is `π/(2·M(1, √(1 − k²)))`
  (DLMF eq. 19.8.5, <https://dlmf.nist.gov/19.8>; a standard result, not proved in Lean; Mathlib has
  no complete elliptic integral), so the error bounds are stated against `π/(2·M)`; that libm's
  `sqrt` is correctly rounded, or that `sqrt(1) = 1` and `sqrt(0) = 0`, where a theorem takes it as
  a hypothesis (a property of libm's code, not proved); that the loop stops by its tolerance before
  the cap of 32 steps, which the error bounds do not need (at most 14 steps in the tests; measured,
  not proved); and what the functions return outside the ranges of the error bounds: a negative
  `kp`, `|k| > 1` and, unless the other argument of `agm_*` is a zero, a NaN give NaN (a property of
  the code, not proved; checked by the tests).
- For the Jacobi elliptic functions (`special::jacobi_*`), not proved: that the values tend to `sn`,
  `cn` and `dn` as the number of steps grows, or that the closed form for `kp = 0` gives them (a
  standard result, not proved in Lean; Mathlib has no Jacobi elliptic functions); any error bound
  (the accuracy in the documentation of `jacobi_f64` is measured, not proved); that for `0 < kp ≤ 1`
  the loop stops by its tolerance before the cap of 16 steps (at most 14 steps, and 10 in `f32`, in
  the tests; measured, not proved); and that libm's functions have the parity that a theorem takes
  as a hypothesis (a property of libm's code, not proved; checked by the tests on the results).
- For the interpolated delay reads (`delay::read_interp_*` and `delay::read_interp_with_input_*`),
  what the code computes is proved exactly, and the size of the exact formula
  (`delay.lagrange4_real_abs_le`, `delay.lagrange4_real_abs_le_of_nonpos`). Not proved: a bound on
  the rounded result's size or on its distance from the exact formula. For
  `read_interp_with_input_*`, continuity is proved only in exact arithmetic
  (`delay.interpIn_real_continuous`); no bound on the rounded result's jump is proved.
- For the compressor, not proved: anything that depends on the accuracy of libm's `exp`, `log10` and
  `exp10` (that `coeff_*` is close to `e^(-1/(τ·fs))`, the decibel conversions, the gain); an error
  bound for the static curve or for the branching detector, in floating point; and what the attack
  and release times mean for the whole compressor (the time constant's theorems are about one
  smoother). That a threshold of `-0` with an infinite ratio gives `+0` above the knee follows from
  IEEE 754 rounding, not proved; checked by the tests. The error bound's condition
  `X + E ≤ B` fails in binary32 for every `B` once `1/(1 - αA) + 1/(1 - αR)` reaches `2^22` (worked
  out outside Lean, not proved; checked by the tests).
- For the limiter (`limiter::*`), not proved: how close `limiter::coeff_*` comes to the exact
  coefficient, or that the `β` made from it is at most 1/2 (both depend on libm's `pow`, an unknown
  function here); and that the level is there in time when `β` is below `(1 - a)^(N+1)` by more than
  `SettingsF64` allows, or `aᵣ > a`, or the settings change during the run.
- For the state-variable filter (`svf::*`), the floating-point error bound is proved, under the
  conditions in the table above, for any stored coefficients for which an `svf.Contraction` of the
  state-update map is given (`svf.process_f64_block_error`, `svf.process_f32_block_error` and their
  `_of_inputs` forms), provided a number `Sb` with `cInf·(R + Ê) ≤ Sb` exists. One is supplied for
  complex poles (`svf.complexPolesContraction`: `d > 0`, `g·k > 0` and `k² < 4·(1/d − g·(g + k))`),
  and any biquad `Contraction` of `svf.poleBiquad` gives one (`svf.ofBiquad`, when `g·d ≠ 0`), whose
  `cInf` is the biquad's `cInf` times `1 + (1 + |A₂₂|)/|A₁₂|`, a factor that grows like `1/(g·d)`
  as `g` shrinks (the growth worked out outside Lean, not proved). Worked examples are proved only
  for the low-pass values in the SVF table above, whose stored coefficients are worked out outside
  Lean, not proved.
- Not proved for the state-variable filter: its frequency response, or that it equals any biquad's;
  stability for all coefficients, including that the coefficients the design functions compute meet
  the conditions above at every cutoff (they depend on libm's `tan`, outside the model); and that
  the code matches Zavalishin's filter. Nor, for the design functions (`low_pass` to `high_shelf`),
  whose names and formulas follow A. Simper (Cytomic), that the coefficients give the named
  responses.
- Not proved for the smoothed state-variable filter (`svf_smoothed::*`): an error bound across runs
  with different coefficients (the bound above applies, under its conditions, to each run by
  itself); that the filter's state dies away once the input stops while its coefficients change,
  which holds in exact arithmetic when `g` and `k` each stay between two fixed positive bounds (a
  standard result, not proved in Lean: A. Wishnick, "Time-Varying Filters for Musical Applications",
  DAFx-14, 2014, section 5); anything about `svf.df1RunVarying_svfStep_real_sumSq_le` for the
  rounded code; that a glide avoids clicks and zipper noise; and that `ramp_steps_*` rounds up,
  gives 0 for a negative product and `max_steps` for an infinite one, which depends on libm's `ceil`
  (worked out outside Lean, not proved; checked by the tests). For one sine (252 Hz, at 48 kHz)
  through a low-pass with `Q` 0.75 whose cutoff goes from 200 Hz to 4 kHz, the largest step between
  output samples is smaller with a glide of 4096 samples than with a jump, and the energy from 3 to
  12 kHz during that glide is smaller when redesigning every 32 samples than every 512 (measured,
  not proved).
- The biquad's whole-block error bound is proved for any given `Contraction` of its state-update
  map. One is supplied for complex poles inside the unit circle (`complexPolesContraction`), for
  distinct real poles inside it (`realPolesContraction`, for example an RBJ low-pass with
  `Q < 1/2`, worked out outside Lean, not proved), for a repeated real pole inside it
  (`repeatedPoleContraction`), and for poles close together, real or complex, when
  `|a1|/2 + max(ε, |a1²/4 − a2|/ε) < 1` for a chosen `ε > 0` (`closePolesContraction`). None is
  supplied when a pole is on or outside the unit circle, and when 1 is a pole none exists
  (`isEmpty_contraction_of_pole_one`; one case is proved for specific stored values: the binary32
  coefficients in `lowPass1Hz_f32`, which are those of a 1 Hz Butterworth low-pass at 48 kHz
  (worked out outside Lean, not proved), have a pole at exactly 1, `lowPass1Hz_pole_one_f32`).
- Real poles that are distinct but close together have a large `cInf = 1/(p − q)` in
  `realPolesContraction` (above 2700 for an RBJ low-pass with `Q = 1/2` in f32 at 1 kHz,
  `lowPass1kHzQ05_bound_f32`), and `repeatedPoleContraction` needs exactly equal poles.
  `closePolesContraction` has `cInf = 1/ε` for the chosen `ε`, whatever the distance between the
  poles (worked out outside Lean, not proved: its condition `ρ < 1` needs `|p| + √|δ| < 1`, with
  `p = −a1/2` and `δ = a1²/4 − a2`, which for complex poles is stricter than both poles being
  inside the unit circle, and `cInf = 1/ε` is always above `1/(1 − |p|)`); for that filter,
  with `ε = 0.06`, `M = 1` (inputs at most 1 in size) and a start from zero, it gives a bound on
  each output's error of at most 0.0122, against at most 734 (`lowPass1kHzQ05_bounds_f32`,
  `lowPass1kHzQ05_bound_f32`). Not proved: which `ε` gives the
  smallest bound, or how close the bound is to the filter's actual largest error.
- For the bilinear transform (`biquad::CoeffsF64::bilinear*` and the `f32` ones), not proved: the
  frequency response of the stored coefficients, that rounding keeps the poles of a second-order
  section inside the unit circle, and anything that depends on libm's `tan`'s accuracy; the
  real-number properties are proved of the exact formulas with an exact `K = tan(ω0/2)`. That
  rounding can break the stability conditions in `f32` at very low frequencies is measured, not
  proved (the tests in `src/biquad.rs`).
- For the band-pass (`biquad::CoeffsF64::band_pass` and the `f32` one), not proved: the frequency
  response of the stored coefficients, that rounding keeps the poles inside the unit circle, and
  anything that depends on the accuracy of libm's `sin` and `cos`; the real-number properties are
  proved of the exact formula. That rounding can break the stability conditions in `f32` at very
  low frequencies is measured, not proved (the tests in `src/biquad/cookbook.rs`). Where the gain
  is `1/√2` (the module documentation of `src/biquad.rs`) is worked out outside Lean, not proved.
- For the magnitude-matched designs (`biquad::CoeffsF64::matched_*` and the `f32` ones), not proved:
  how close the response is to the analog prototype's away from the matching frequencies; the
  frequency response of the stored coefficients; that they are finite (`a1` and `a2` are, unless
  they are NaN); and anything that depends on libm's accuracy. The other real-number properties are
  proved of the exact formulas. The tests in `src/biquad/matched.rs` check the closeness at some
  settings, and that on a grid of arguments the coefficients are finite (measured, not proved).
- The biquad's whole-block bound also assumes `cInf·K·κ·β < 1 - ρ` (false in f32 for a 48 kHz
  Butterworth low-pass at 82 Hz, `lowPass82Hz_smallness_fails_f32`).
  `process_f64_block_error` / `process_f32_block_error` also assume that no step overflows
  (`NoOverflow_f64` / `NoOverflow_f32`), a condition on the computed values; the whole-block
  `_of_inputs` theorems instead assume that every input is finite and that `V` is at most the
  largest finite value, and prove that no step overflows (through `noOverflow_f64_of_inputs` /
  `_f32`, which assumes the proof's invariant bounds instead). The textbook equivalence is in
  exact arithmetic: in floating point the transposed form and the textbook form can round
  differently (worked out outside Lean, not proved).
- For the direct form I biquad, not proved: any error bound for a cascade or for one set of
  coefficients per sample, that the filter is stable while its coefficients change (a direct form
  can be unstable then, even if every set of coefficients is stable: a standard result, not proved
  in Lean), and anything about clicks when they change. The whole-block bound needs a
  `Contraction`, as for the transposed form, and `g·β < 1`.

## Layout

- `Code/` is generated by Aeneas from the whole crate (`Types.lean`, `Funs.lean`). Never edit
  those by hand. The exception is `Code/FunsExternal.lean`, written by hand: the models of the
  external `libm` functions the crate calls, which `Funs.lean` imports. Aeneas writes a template
  for it declaring those functions as axioms; `scripts/prove.sh` moves the template to
  `target/FunsExternal_Template.lean`, outside the Lean library.
- One file per Rust module while it has one proof file; a folder once it has more (`OnePole/`,
  `Gain/`). A submodule's proofs go in its parent module's folder, in files named after it
  (`src/analog/cookbook.rs`: `Analog/CookbookF64.lean`/`CookbookF32.lean` for what the translated
  code computes, `Analog/CookbookExact.lean` for exact arithmetic; `src/analog/slope.rs`:
  `Analog/SlopeF64.lean`/`SlopeF32.lean` and `Analog/SlopeExact.lean`; `src/analog/shelf.rs`:
  `Analog/ShelfF64.lean`/`ShelfF32.lean` and `Analog/ShelfExact.lean`; `src/analog/transform.rs`:
  `Analog/TransformF64.lean`/`TransformF32.lean` and `Analog/TransformExact.lean`;
  `src/analog/band.rs`: `Analog/BandF64.lean`/`BandF32.lean` and `Analog/BandExact.lean`;
  `src/prototype/butterworth.rs`: `Prototype/ButterworthF64.lean`/`ButterworthF32.lean` and
  `Prototype/ButterworthExact.lean`; `src/prototype/chebyshev.rs`:
  `Prototype/ChebyshevF64.lean`/`ChebyshevF32.lean` and `Prototype/ChebyshevExact.lean`;
  `src/prototype/elliptic.rs`: `Prototype/EllipticF64.lean`/`EllipticF32.lean` and
  `Prototype/EllipticExact.lean`; `src/biquad/cookbook.rs`:
  `Biquad/CookbookF64.lean`/`CookbookF32.lean` and `Biquad/CookbookExact.lean`;
  `src/biquad/matched.rs`: `Biquad/MatchedF64.lean`/`MatchedF32.lean`,
  `Biquad/MatchedStableF64.lean`/`MatchedStableF32.lean`, `Biquad/MatchedStable.lean`,
  `Biquad/MatchedExact.lean` and `Biquad/MatchedRoots.lean`; `src/special/jacobi.rs`:
  `Special/JacobiF64.lean`/`JacobiF32.lean` and `Special/Jacobi.lean`;
  `src/convolution/two_stage.rs`: `Convolution/TwoStage.lean`,
  `Convolution/TwoStageF64.lean`/`TwoStageF32.lean` and `Convolution/TwoStageExact.lean`). A
  submodule whose names are unique in its parent is private and re-exported by the parent (`slope`,
  used as `analog::fractional_slope_f64`); otherwise it is public (`analog::cookbook`). A submodule
  that only adds methods to its parent's types is private, with nothing to re-export (`biquad`'s
  `cookbook` and `matched`). Inside a folder: `SpecF64.lean`/`SpecF32.lean` say what the translated
  code computes; `BridgeF64.lean`/`BridgeF32.lean` relate one step to real numbers; `Block.lean`
  holds the whole-block argument on real numbers only, shared by both precisions, and
  `BlockF64.lean`/`BlockF32.lean` apply it to the Rust functions; `Exact.lean` (real numbers only,
  `OnePole/`, `Smoother/`, `Crossfade/`, `MidSide/`, `OutputStage/`, `Clip/`, `Compressor/`,
  `Limiter/`, `Complex/`, `Analog/`, `Biquad/`, `FftReal/`, `Convolution/`, `FirDesign/`, `Kaiser/`,
  `Stft/`) proves what the filter (or the matrix, the panning, the FFT, the FIR design, the
  short-time analysis, the compressor's curve and detectors, the limiter, or the complex,
  analog-section, bilinear-transform or Kaiser formulas) does in exact arithmetic; `Textbook.lean`
  (real numbers only) shows the code's form of a filter equals the textbook formula;
  `Contraction.lean` (real numbers only) builds a `Contraction` for biquads with complex poles,
  distinct real poles or a repeated real pole inside the unit circle, or with poles close together
  when its `ρ < 1` (`Biquad/`), or for the SVF with complex poles or from a biquad one (`Svf/`);
  `Basic.lean` holds facts that both precisions' files use: in `Delay/`, about lists, natural
  numbers and Aeneas's `Result`, and `delay.delayed`, the delayed signal as a function of the buffer
  and the input, which `Bypass/` also uses; in `MidSide/`, about lists, values on a format's grid
  and the real-number rounding-error argument; in `OutputStage/`, about lists; in `Clip/`, about
  Aeneas's loops, Lean's float model (dividing, packing and comparing negated values), values on a
  format's grid and the cubic with each operation rounded, on real numbers; in `Complex/`, about
  Lean's float model (commuting, negating twice) and the real-number rounding-error arguments; in
  `Analog/`, the real-number rounding-error arguments of one part, of the squared magnitude and of
  its quotient; in `Prototype/`, the angles, the layout of the poles and zeros and the ripple factor
  in exact arithmetic; in `FftReal/`, the passes for any kind of number, bit reversal, and the list
  and index facts of the loops; in `Convolution/`, the steps for any kind of number, how a block
  moves the delay line on, and ranges of slices; in `FirDesign/`, the steps of the two designs for
  any kind of number; in `Kaiser/`, about Lean's float model (large values are whole), rounding up
  and lists; in `Stft/`, the magnitudes for any kind of number, and which samples the buffer holds;
  in `Noise/`, the generator on natural and real numbers (its period, low bits, sums over a period,
  and the C example) and the list facts of the block loops; in `Compressor/`, the detector's
  rounding-error argument; in `Limiter/`, the argument for no clipping with room for rounding
  errors, on real numbers; in `Special/`, about Aeneas's `Result`, Lean's float model (multiplying
  two negated values, canonical unpacked values and their order, and IEEE `<`, on canonical values
  the order of their real values), the series `I₀` on real numbers, the arithmetic-geometric mean on
  real numbers and the rounding-error arguments of both; `Spec.lean` (`FftReal/`, `Convolution/`,
  `Stft/`, `Noise/`) says what translated code with no floats computes, shared by both precisions;
  `BesselF64.lean`/`BesselF32.lean` (`Special/`) each hold, for one function, what the translated
  code computes, the exact facts and the error bound, and so do `AgmF64.lean`/`AgmF32.lean` for the
  arithmetic-geometric mean and the elliptic integral, and, without an error bound,
  `JacobiF64.lean`/`JacobiF32.lean` for the Jacobi elliptic functions; `Line.lean` (real numbers
  only, `Gain/`) holds the gain ramp's straight line and the error of one ramp gain and of the step,
  shared by both precisions' `Bridge` files.
- Names: Lean names about one precision end in `_f64` or `_f32`, like the Rust names
  (`filt_f64`, `real_f32`, `NoOverflow_f64`), and the filter functions keep the `filt_` prefix
  (`filt_real`). Otherwise Lean names follow Mathlib: definitions that are statements start with
  a capital (`WithinStepErr`), other definitions are lowerCamelCase (`stepErr`), and theorems are
  snake case, keeping the casing of any definition they mention, except that a capitalized one
  starts lowercase (`filt_f64_withinStepErr`, `noOverflow_f64_of_inputs`).
- `CastToF32.lean` relates Rust's `as f32` from `f64`, and `CastFloat.lean` its `as f64` from `f32`,
  to real numbers, through FloatLib's conversion between formats.
- `FmaFacts.lean` relates Lean's `Float.fma` / `Float32.fma` to FloatLib's rounding (one
  rounding of `x·y + z`), with its error bound and finiteness, and holds the facts about exact
  negation the fused filters use. `OnePole/FmaF64.lean`, `Smoother/FmaF64.lean`,
  `Biquad/FmaF64.lean`, `Svf/FmaF64.lean` and their `F32` versions prove the fused functions'
  spec, whole-block bounds and the smoother's settling bounds; `Biquad/Fma.lean` and
  `Svf/Fma.lean` (real numbers only) give a fused step the unfused step's bounds.
- `Allpass1/` (the first-order all-pass) has `SpecF64.lean`/`SpecF32.lean`, `Block.lean` (real
  numbers only) and `BlockF64.lean`/`BlockF32.lean`. Unlike the other filters, it has no
  separate `Fma` files: the fused functions' spec theorems are in the `Spec` files, the real-number
  fact that a fused step meets the unfused step's bound (`stepErr_of_roundings_fma`) is in
  `Block.lean`, and their per-step and whole-block bounds are in the `Block` files.
- `Halfband/` has `Basic.lean` (lists only: the pass over the cells and over a block for any kind of
  number, pairs of samples, and that running every cell on each sample in turn is running each cell
  on the whole signal in turn), `Spec.lean` (the number of cells, shared by both precisions),
  `SpecF64.lean`/`SpecF32.lean` (what the translated processing functions compute, the fused ones
  included), `DesignF64.lean` (what the design functions compute), `DesignExact.lean` (real numbers
  only: their formulas), `BridgeF64.lean`/`BridgeF32.lean` (a constant input), `Exact.lean` (real
  numbers only: the all-pass cells, the polyphase identities and the response), `Block.lean` (real
  numbers only: how sizes and errors grow along a path) and `BlockF64.lean`/`BlockF32.lean` (the
  error bounds). It reuses the all-pass's step and whole-block theorems from `Allpass1/`,
  `mid_side.half_f64` and its facts, `mid_side.genericFormat_two_mul` and
  `mid_side.eq_of_real_f64_eq` from `MidSide/`, `complex.mul_comm_f64`, `complex.add_comm_f64` and
  the facts about zeros from `Complex/`, `noise.set_append_drop` from `Noise/Basic.lean`,
  `delay.exists_ok_of_spec` and `delay.unpack_zero_of_real_eq_zero_f64` from `Delay/`,
  `gain.castNat_f64` from `Gain/SpecF64.lean` (and their `f32` versions), and, for the design
  functions, `special.agm_f64_eq`, `special.jacobiA_f64`, `special.jacobiB_f64` and
  `special.agm_real` with its properties from `Special/`.
- `LinearSmoother/` has `Basic.lean` (why a rounded ramp from between 0 and 1 to 0 or 1 stays
  there, on real numbers, shared by both precisions), `SpecF64.lean`/`SpecF32.lean` (what the
  translated code computes, landing included) and `BridgeF64.lean`/`BridgeF32.lean` (the distance of
  each value from the straight line, reusing `gain.ramp_error_real` from `Gain/Line.lean`, and
  ramps that stay between 0 and 1). It also reuses `gain.rampStep_f64_facts`,
  `gain.isFinite_castNat_f64` and `gain.real_castNat_f64` from `Gain/BridgeF64.lean` (and their
  `f32` versions) and `delay.exists_ok_of_spec` from `Delay/Basic.lean`.
- `Crossfade/` has `Exact.lean` (real numbers only: the power factor of the two curves),
  `Basic.lean` (comparing equal to a positive finite value in Lean's float model, rounding `1 - F`,
  and the linear curve's rounding-error argument on real numbers, shared by both precisions),
  `SpecF64.lean`/`SpecF32.lean` (what the translated code computes, the exact ends, landing and
  joining blocks; the fused functions included, as in `Allpass1/`) and
  `BridgeF64.lean`/`BridgeF32.lean` (the linear weights and the linear curve's error, fused
  included). It reuses `linear_smoother.valueAfter_f64`, `linear_smoother.HeadingTo_f64` and their
  facts from `LinearSmoother/`, `smoother.coeff_f64_exact` and `smoother.isFinite_one_sub_f64` from
  `Smoother/BridgeF64.lean`, `complex.bne_zero_f64`, `complex.one_f64` and `complex.unpack_one_f64`
  from `Complex/BridgeF64.lean`, `mid_side.genericFormat_int_mul_zpow` from `MidSide/Basic.lean`,
  and `mid_side.abs_le_of_round_f64` from `MidSide/BridgeF64.lean` (and their `f32` versions).
- `Bypass/` has `SpecF64.lean`/`SpecF32.lean` (what the translated code computes, the delay, the
  exact ends, landing and joining blocks) and `BridgeF64.lean`/`BridgeF32.lean` (the fade position
  stays between 0 and 1, and the error for a pure delay). It reuses the theorems of `Delay/`,
  `LinearSmoother/` and `Crossfade/`: `crossfade.block_f64_spec` gives the mix of a block, with its
  two samples in the other order, because `bypass::process_f64` writes into the first signal of the
  crossfade. It also reuses `smoother.one_isFinite_f64` and `smoother.real_f64_one` from
  `Smoother/BridgeF64.lean` (and their `f32` versions).
- `MidSide/` has `SpecF64.lean`/`SpecF32.lean` (what the translated code computes),
  `Exact.lean` (real numbers only: the two matrices are inverse to each other), `Basic.lean`
  (the list facts of the block loops, when a real number lies on a format's grid, and the
  rounding-error argument of both round trips on real numbers, shared by both precisions) and
  `BridgeF64.lean`/`BridgeF32.lean` (exact round trips, the fixed-point case, the counterexamples
  and the error bounds).
- `OutputStage/` has `SpecF64.lean`/`SpecF32.lean` (what the translated code computes, landing and
  joined blocks included), `Exact.lean` (real numbers only: the constant-power law), `Basic.lean`
  (the list facts of the block loop, shared by both precisions) and
  `BridgeF64.lean`/`BridgeF32.lean` (the IEEE comparison `≤` of finite values of any sign, the exact
  values, range and direction of the gains, and the stage at rest). It reuses the theorems of
  `LinearSmoother/SpecF64.lean`, `complex.one_f64`, `complex.one_mul_f64` and
  `complex.roundAt_real_f64` from `Complex/BridgeF64.lean`, `prototype.negOne_f64` and
  `prototype.real_f64_negOne` from `Prototype/SpecF64.lean`, `smoother.coeff_f64_exact` from
  `Smoother/BridgeF64.lean`, `mid_side.eq_of_real_f64_eq` and `mid_side.genericFormat_real_f64` from
  `MidSide/BridgeF64.lean`, `delay.unpack_zero_of_real_eq_zero_f64` from `Delay/InterpInputF64.lean`
  (and their `f32` versions, the last from `Delay/InterpF32.lean`),
  `clip.le_iff_unpack_f64` from `Clip/BridgeF64.lean`,
  `compressor.lt_iff_unpack_f64` and `compressor.isFinite_unpack_f64` from
  `Compressor/BridgeF64.lean` (and their `f32` versions), `special.lt_iff_real_f64`,
  `special.lt_iff_real_f32` and `special.unpacked_lt_eq_not_le` from `Special/Basic.lean` and
  `delay.exists_ok_of_spec` from `Delay/Basic.lean`.
- `Clip/` has `SpecF64.lean`/`SpecF32.lean` (what the translated code computes), `Exact.lean` (real
  numbers only: the four curves), `Basic.lean` (shared by both precisions: a loop that replaces
  every sample, Lean's float model on negated values, and the rounding-error argument of the
  cubic) and `BridgeF64.lean`/`BridgeF32.lean` (the computed cubic's limit, accuracy and symmetry,
  and the algebraic curve's symmetry). It reuses `complex.one_f64`, `complex.zero_f64` and
  `complex.unpack_neg_f64` from `Complex/`, `mid_side.genericFormat_int_mul_zpow`,
  `mid_side.genericFormat_real_f64`, `mid_side.eq_of_real_f64_eq` and
  `mid_side.two_le_maxFinite_f64` from `MidSide/`,
  `delay.zero_lt_f64_iff` from `Delay/InterpInputF64.lean`, and `special.le_iff_real_f64` and
  `special.neg_mul_neg_f64` from `Special/` (and their `f32` versions).
- `Complex/` has `SpecF64.lean`/`SpecF32.lean` (what the translated code computes, and the exact
  identities: conjugate twice, commuting sums and products), `Exact.lean` (real numbers only: the
  formulas are Mathlib's complex product and quotient), `RootsExact.lean` (real numbers only: the
  square root and quadratic formulas, the sign rule and the scaling), `ErrorFree.lean` (real numbers
  only: rounding to the binary64 grid, and the exact splitting, product and sum), `DiscF64.lean`
  (the quadratic's discriminant: what it computes, its exact steps and its error bound),
  `RootsF64.lean`/`RootsF32.lean` (what the translated square root and quadratic compute, and real
  coefficients giving roots with imaginary part `±0`; they reuse `special.le_iff_real_f64`,
  `special.real_f64_of_unpack` and `special.unpackedToReal_finite_neg` from `Special/Basic.lean`),
  `Basic.lean` (Lean's float model: addition and multiplication commute and negation undoes itself,
  shared by both precisions; and the real-number rounding-error arguments of a sum of two products
  and of the quotient, and the scaling of the quotient) and `BridgeF64.lean`/`BridgeF32.lean`
  (multiplying by one, of a float and of a complex number, the squared magnitude's sign, and the
  error bounds of the product and the quotient). As in `Allpass1/`, there are no separate `Fma`
  files: the fused product's spec theorem (`complex.mul_fma_f64_eq`) is in the `Spec` files. It
  reuses `mid_side.genericFormat_real_f64` and `mid_side.eq_of_real_f64_eq` from
  `MidSide/BridgeF64.lean`, `delay.unpack_zero_of_real_eq_zero_f64` from
  `Delay/InterpInputF64.lean` (the `f32` one from `Delay/InterpF32.lean`), and `delay.ite_ok` from
  `Delay/Basic.lean`.
- `Analog/` has `SpecF64.lean`/`SpecF32.lean` (what the translated code computes), `Exact.lean`
  (real numbers only: the formulas are `H(jω)`, its squared magnitude, and the cascade's products;
  `H(0)`, the power at `ω = 0`, and the root of `z + P`), `Basic.lean` (the real-number
  rounding-error arguments of one part, of the squared magnitude and of its quotient, and the
  positivity of a rounding, shared by both precisions) and `BridgeF64.lean`/`BridgeF32.lean` (the
  error bounds of a part, of `power`'s numerator and denominator, and of `power`, and the positivity
  of a product). It reuses `complex.zero_f64` from `Complex/SpecF64.lean`, `complex.one_f64`,
  `complex.unitRoundoff_f64_le_32` and the finiteness facts `complex.isFinite_of_add_f64`,
  `isFinite_of_sub_f64`, `isFinite_of_div_f64` from `Complex/BridgeF64.lean`, and
  `complex.div_real`, `complex.mul_real` and their theorems from `Complex/Exact.lean`. The
  constant-slope filters have `SlopeExact.lean` (real numbers only: the exact sections, their gain
  at DC, poles, zeros, stability and interleaving) and `SlopeF64.lean`/`SlopeF32.lean` (what the
  translated code computes, the flat case and positive pole and zero sizes); they reuse
  `noise.set_append_drop` from `Noise/Basic.lean`, `special.eq_ok_of_spec` from
  `Special/Basic.lean`, `delay.exists_ok_of_spec` from `Delay/Basic.lean`, `complex.one_f64`,
  `complex.mul_one_f64`, `complex.one_mul_f64` and `complex.one_div_one_f64` from
  `Complex/BridgeF64.lean`, `complex.zero_f64` from `Complex/SpecF64.lean`, and `gain.castNat_f64`
  and `gain.usize_toFloat_eq_castNat_f64` from `Gain/SpecF64.lean` (and their `f32` versions). The
  Butterworth shelves have `ShelfExact.lean` (real numbers only: the exact sections, their gains,
  stability and magnitude) and `ShelfF64.lean`/`ShelfF32.lean` (what the translated code computes
  and the flat case; the section count, shared by both precisions, is in `ShelfF64.lean`); they
  reuse the same helpers as the constant-slope filters, except `special.eq_ok_of_spec`,
  `complex.one_mul_f64` and `complex.one_div_one_f64`. `CookbookF64.lean`/`CookbookF32.lean` say
  what the Cookbook design functions compute, with their exact facts, and `CookbookExact.lean` (real
  numbers only) the Cookbook sections' values at chosen frequencies; they reuse `complex.one_f64`
  and `complex.one_mul_f64` from `Complex/BridgeF64.lean`, and `analog.transfer_real_axis` and
  `analog.transfer_real_zero` from `Exact.lean`. `ExtremaF64.lean`/`ExtremaF32.lean` say what
  `extrema_*` computes, `ExtremaRangeF64.lean` that nothing overflows on the way to its roots, and
  `ExtremaExact.lean` (real numbers only) the squared magnitude as a ratio of quadratics in `ω²`,
  the stationary polynomial `P`, the strict local extrema, the roots of the code's formulas, the
  all-pass and the low-pass peak; they reuse `analog.negTwo_f64` from `TransformF64.lean`,
  `complex.zero_f64` from `Complex/SpecF64.lean`, `complex.quadQ_real`, `complex.quadQ_real_eq`,
  `complex.quadQ_real_eq_zero`, `complex.quadX1_real_root` and `complex.quadX2_real_root` from
  `Complex/RootsExact.lean`, `analog.sectionPower_f64` and `analog.power_f64_eq` from
  `SpecF64.lean`, and `analog.cookbook.normSq_transfer_real_axis`, `analog.cookbook.lowPass_real`
  and `analog.cookbook.allPass_real` from `CookbookExact.lean` (and their `f32` versions).
  `TransformF64.lean`/`TransformF32.lean` say what the frequency transforms compute, and
  `TransformExact.lean` (real numbers only) the transfer functions of the exact sections; they reuse
  `noise.set_append_drop` from `Noise/Basic.lean`, `delay.exists_ok_of_spec` from
  `Delay/Basic.lean`, `complex.zero_f64`, `complex.quad_roots_f64_eq`, `complex.scale_f64_eq`,
  `complex.neg_f64_eq` and `complex.norm_sqr_f64_eq` from `Complex/SpecF64.lean`, `complex.one_f64`
  from `Complex/BridgeF64.lean`, `complex.quadX1_real`, `complex.quadX2_real`,
  `complex.quadRoots_real_sum` and `complex.quadRoots_real_prod` from `Complex/RootsExact.lean`, and
  `analog.transfer_real` from `Exact.lean` (and their `f32` versions). `BandF64.lean`/`BandF32.lean`
  say what the band-edge and bandwidth functions compute, with the order and the error of the
  computed edges, and `BandExact.lean` (real numbers only) the exact relations between center, `Q`,
  edges and octaves, the band-pass and Cookbook sections at the edges, and the rounding-error
  argument shared by both precisions; they reuse `complex.SqrtRounded_f64`, `complex.real_two_f64`
  and `complex.two_isFinite_f64` from `Complex/RootsF64.lean`, `complex.real_f64_one`,
  `complex.one_isFinite_f64` and `complex.roundAt_real_f64` from `Complex/BridgeF64.lean`,
  `mid_side.genericFormat_two_mul` from `MidSide/Basic.lean`, `mid_side.genericFormat_real_f64` from
  `MidSide/BridgeF64.lean`, `analog.isFinite_of_mul_f64` from `BridgeF64.lean`,
  `analog.bpFirst_real_axis` and `analog.bpSecond_real_axis` from `TransformExact.lean`, and the
  Cookbook sections, `analog.cookbook.normSq_transfer_real_axis`,
  `analog.cookbook.normSq_transfer_real_at_j` and `analog.cookbook.peaking_real_normSq_at_j` from
  `CookbookExact.lean` (and their `f32` versions).
- `Svf/Varying.lean` (real numbers only) is about the SVF step with changing coefficients. It reuses
  `biquad.df1RunVarying` from `Biquad/Df1.lean`, as `Svf/SpecF64.lean` and `Svf/FmaF64.lean` do
  `biquad.df1Run` (and their `F32` versions).
- `SvfSmoothed/` has `SpecF64.lean`/`SpecF32.lean` (what the translated code computes, for the
  unfused and the fused functions, with the redesign schedule, landing and the runs between
  redesigns) and `Basic.lean` (natural numbers, lists and Aeneas's loops only, shared by both
  precisions: the countdown and the block loop of any per-sample function). It reuses
  `biquad.df1Run`, `biquad.df1RunVarying` and their theorems from `Biquad/Df1.lean`,
  `linear_smoother.valueAfter_f64`, `linear_smoother.HeadingTo_f64` and their theorems from
  `LinearSmoother/SpecF64.lean`, the `svf` theorems of `Svf/SpecF64.lean` and `Svf/FmaF64.lean`, and
  `delay.exists_ok_of_spec` from `Delay/Basic.lean`.
- `Biquad/Df1*.lean` are about direct form I: `Df1.lean` (lists only: running any step over a
  block, with one set of coefficients per sample or through a cascade, shared by both precisions
  and by the fused functions), `Df1Block.lean` (real numbers only: the whole-block argument),
  `Df1SpecF64.lean` (what the translated code computes), `Df1BlockF64.lean` (the bounds of the
  unfused functions), `Df1FmaF64.lean` (both for the fused functions) and their `F32` versions.
- `Biquad/FirstOrder.lean` holds what `bilinear` and `bilinear1` do with first-order sections, in
  both precisions.
- `Biquad/Exact.lean` reuses `biquad.CoeffsReal` from `Textbook.lean` and `analog.SectionReal` and
  `analog.transfer_real` from `Analog/Exact.lean`. `Biquad/CookbookF64.lean`/`CookbookF32.lean` say
  what the Cookbook design function computes, and `CookbookExact.lean` (real numbers only) the exact
  formula's properties; it reuses `Biquad/Exact.lean` and `analog.cookbook.bandPassPeak_real` from
  `Analog/CookbookExact.lean`. `Biquad/MatchedF64.lean`/`MatchedF32.lean` say what the
  magnitude-matched design functions compute (`MatchedF32.lean` through the formulas of
  `MatchedF64.lean`, which reuses `delay.ite_ok` from `Delay/Basic.lean`), and `MatchedExact.lean`
  (real numbers only) the exact formulas' properties; it reuses `Biquad/Exact.lean`, and
  `analog.cookbook.normSq_transfer_real_axis` and the sections `lowPass_real`, `highPass_real` and
  `bandPassPeak_real` from `Analog/CookbookExact.lean`. `MatchedRoots.lean` (real and complex
  numbers only) has the inequalities behind the square roots' arguments.
  `MatchedStableF64.lean`/`MatchedStableF32.lean` prove that the stored `a1` and `a2` are stable,
  from the real-number argument of `MatchedStable.lean`; they reuse comparisons from
  `OutputStage/BridgeF64.lean`/`BridgeF32.lean`, `Limiter/OpsF64.lean`/`OpsF32.lean` and
  `Special/AgmF64.lean`/`AgmF32.lean`.
- `Prototype/` has `Basic.lean` (real and complex numbers only: the pairs' angles, the denominator,
  numerator and gain factor from the poles and zeros in the stored layout, and the ripple factor),
  `SpecF64.lean` (the number of stored poles, and the angles and the ripple factor as computed),
  `SpecF32.lean` (the constant `-1`); for the Butterworth filter,
  `ButterworthF64.lean`/`ButterworthF32.lean` (what the translated code computes) and
  `ButterworthExact.lean` (the exact poles and the response); for the Chebyshev filters
  `ChebyshevF64.lean`/`ChebyshevF32.lean` and `ChebyshevExact.lean`, likewise; and for the elliptic
  filter `EllipticF64.lean`/`EllipticF32.lean` and `EllipticExact.lean` (one Landen step
  and the algebra of one pole).
  It reuses `complex.zero_f64` and `complex.cnormSqr_f64` from `Complex/SpecF64.lean`,
  `complex.one_f64` from `Complex/BridgeF64.lean`, `complex.two_f64` and `complex.four_f64` from
  `Complex/RootsF64.lean`, `gain.castNat_f64` and `gain.usize_toFloat_eq_castNat_f64` from
  `Gain/SpecF64.lean` (and their `f32` versions), `noise.set_append_drop` from `Noise/Basic.lean`,
  `delay.exists_ok_of_spec` from `Delay/Basic.lean`, and, for the elliptic filter,
  `special.jacobi_f64_eq` and `special.ellipk_kp_f64_eq` from `Special/`, `special.eq_ok_of_spec`
  from `Special/Basic.lean` and `mid_side.half_f64` from `MidSide/SpecF64.lean`.
- `FftReal/` has `Basic.lean` (the passes, for any kind of number, and the facts the loops need),
  `Spec.lean` (the size check, the table's length and the bit-reversed indices),
  `SpecF64.lean`/`SpecF32.lean` (what the translated code computes), `Exact.lean` (real numbers
  only: the passes are the DFT and its inverse), `BridgeF64.lean`/`BridgeF32.lean` (rescaling by a
  power of two is exact), and `Neg.lean`, `NegF64.lean`/`NegF32.lean` (negating the input). It
  reuses `gain.castNat_f64` and `gain.usize_toFloat_eq_castNat_f64` from `Gain/SpecF64.lean`,
  `delay.exists_ok_of_spec` from `Delay/Basic.lean`, `complex.one_f64` from
  `Complex/BridgeF64.lean`, and `mid_side.genericFormat_div_two_pow` and
  `mid_side.genericFormat_real_f64` from `MidSide/`.
- `Convolution/` has `Basic.lean` (the sizes and the steps, for any kind of number, and how a block
  moves the delay line on), `Exact.lean` (real numbers only: the output is the convolution),
  `Spec.lean` (the size checks and the slot), `SpecF64.lean`/`SpecF32.lean` and
  `FmaF64.lean`/`FmaF32.lean` (what the translated code computes, without and with fused
  multiply-adds), `BridgeF64.lean`/`BridgeF32.lean` (dividing by `K` and the crossfade's weights are
  exact), `TwoStage.lean` (the two stages' sizes and scheduling),
  `TwoStageF64.lean`/`TwoStageF32.lean` (what their translated code computes, without and with fused
  multiply-adds) and `TwoStageExact.lean` (real numbers only: the sum of the two stages is the
  convolution). It reuses the transforms and their theorems from `FftReal/`, `gain.castNat_f64` and
  its facts from `Gain/`, `crossfade.linMix_f64` and its facts from `Crossfade/`,
  `delay.exists_ok_of_spec` and `delay.succ_mod_eq` from `Delay/Basic.lean`, `complex.one_f64` and
  `complex.zero_f64` from `Complex/BridgeF64.lean`, and the facts about values on the grid from
  `MidSide/`.
- `FirDesign/` has `Basic.lean` (the steps of the two designs, for any kind of number, the sizes
  they accept, and that a relation which the operations preserve passes from the spectrum to the
  kernel: `preserved_same_of_neg`, `kernelOf_rel`), `SpecF64.lean`/`SpecF32.lean` (what the
  translated code computes for the Hann window, the linear-phase design and the steps the designs
  share), `ResponseF64.lean`/`ResponseF32.lean` (the same for the design from a complex response,
  and its equality with the linear-phase design), `BridgeF64.lean`/`BridgeF32.lean` (the division by
  `n` is exact), `Exact.lean` (real numbers only: the linear-phase kernel's DFT, symmetry and delay,
  and the Hann window) and `ResponseExact.lean` (real numbers only: the DFT of the kernel from a
  complex response). It reuses the FFT's `fft_real.inverse_f64_eq`, `fft_real.rescaleFactor_f64`,
  `fft_real.rescale_f64_exact`, `fft_real.inverse_congr`, `fft_real.inverse_rel`,
  `fft_real.preserved_isNeg_f64` and exact-arithmetic theorems from `FftReal/`,
  `gain.usize_toFloat_eq_castNat_f64` from `Gain/SpecF64.lean`, `delay.exists_ok_of_spec` from
  `Delay/Basic.lean`, `complex.zero_f64`, `complex.neg_neg_f64` and `complex.unpack_neg_f64` from
  `Complex/SpecF64.lean` and `mid_side.half_f64` from `MidSide/SpecF64.lean`.
- `Kaiser/` has `SpecF64.lean`/`SpecF32.lean` (what the translated code computes),
  `BridgeF64.lean`/`BridgeF32.lean` (the exact rounding up, the symmetry, the center and the ends,
  and in `BridgeF64.lean` the argument of `sqrt`; the `f32` window and filter reuse the `f64`
  theorems), `Exact.lean` (real numbers only: `β`, and the response of symmetric taps) and
  `Basic.lean` (large values are whole, halves of whole numbers on the grid, rounding up on real
  numbers, the largest `usize`, and a list equal to its reverse, shared by both precisions). It
  reuses `special.i0_f64` and its facts, `special.unpack_canonical` and `special.lt_iff_real_f64`
  from `Special/`, `gain.castNat_f64` and its facts from `Gain/`, `mid_side.half_f64`,
  `mid_side.sub_exact_f64`, `mid_side.mul_half_exact_f64` and `mid_side.eq_of_real_f64_eq` from
  `MidSide/`, `complex.zero_f64`, `complex.one_f64`, `complex.bne_zero_f64` and
  `complex.mul_one_f64` from `Complex/`, `delay.zero_lt_f64_iff_real`,
  `delay.zero_lt_of_toUScalar_f64` and `delay.unpack_zero_of_real_eq_zero_f64` from
  `Delay/InterpInputF64.lean` (the `f32` one of the last from `Delay/InterpF32.lean`),
  `toUScalar_usize_val_f64` from `Cast.lean`, `real_neg_f64` from `FmaFacts.lean` (and their
  `f32` versions) and `noise.set_append_drop` from `Noise/Basic.lean`.
- `Stft/` has `Basic.lean` (the magnitudes, for any kind of number, the sizes it accepts, and which
  samples the buffer holds between calls), `Spec.lean` (the size check), `SpecF64.lean`/
  `SpecF32.lean` (what the translated code computes, and the framing), `BridgeF64.lean`/
  `BridgeF32.lean` (the scales and the absolute value are exact) and `Exact.lean` (real numbers
  only: the magnitudes from the DFT, and what a sine, a constant and the highest frequency read). It
  reuses `fft_real.forward_f64_eq`, `fft_real.rescaleFactor_f64`,
  `fft_real.rescaleFactor_two_pow_f64` and `fft_real.forward_real_eq_dft` from `FftReal/`,
  `fir_design.dft_real_hann` and `fir_design.mul_inv_n_f64_exact` from `FirDesign/`,
  `gain.usize_toFloat_eq_castNat_f64` from `Gain/SpecF64.lean`, `delay.exists_ok_of_spec` from
  `Delay/Basic.lean`, and `complex.zero_f64`, `complex.two_f64` and `complex.four_f64` from
  `Complex/`.
- `Noise/` has `Basic.lean` (natural and real numbers only, shared by both precisions: the
  generator's step and output, the C example, the low bits, the full period, the mean and mean
  square over a period, and the list facts of the block loops), `Spec.lean` (what the translated
  integer code computes: `LcgState::new` and `next_u15`), `SpecF64.lean`/`SpecF32.lean` (what
  `next_*`, `fill_*` and `add_*` compute) and `BridgeF64.lean`/`BridgeF32.lean` (the exact noise
  values, and a level of value 0). It reuses `gain.castNat_f64` and its facts from `Gain/`,
  `mid_side.sub_exact_f64` and `mid_side.genericFormat_int_mul_zpow` from `MidSide/`, and
  `delay.exists_ok_of_spec` from `Delay/Basic.lean`.
- `Special/` has `BesselF64.lean`/`BesselF32.lean` (what the translated code computes, the exact
  facts and the error bound of `bessel_i0_f64`/`_f32`), `AgmF64.lean`/`AgmF32.lean` (the same for
  `agm_*`, `ellipk_kp_*` and `ellipk_*`), `Agm.lean` (real numbers only: the arithmetic-geometric
  mean, from Mathlib's `NNReal.agm`, and its rounding-error argument, shared by both precisions; it
  reuses `special.Approx` and its lemmas from `Basic.lean`) and `Basic.lean`, shared by both:
  Aeneas's `Result` (`special.eq_ok_of_spec`), Lean's float model (multiplying two negated values,
  canonical unpacked values and the order `≤` on them, the value of a positive finite number from
  its unpacked form, and the IEEE comparisons `≤` and `<`), the series `I₀` on real numbers, and the
  real-number rounding-error argument. It reuses `gain.castNat_f64` and its facts from `Gain/`,
  `complex.unpack_neg_f64` from `Complex/SpecF64.lean`, `complex.isFinite_of_add_f64` and
  `complex.isFinite_of_div_f64` from `Complex/BridgeF64.lean`, `analog.isFinite_of_mul_f64` from
  `Analog/BridgeF64.lean`, `maxFinite_f64_ge` from `FloatFacts.lean` and
  `mid_side.genericFormat_real_f64` from `MidSide/BridgeF64.lean`. The `Agm` files also reuse
  `complex.add_comm_f64`, `complex.mul_comm_f64` and `complex.eq_of_unpack_eq_f64` from
  `Complex/SpecF64.lean`, `complex.one_f64` and its value from `Complex/BridgeF64.lean`,
  `complex.SqrtRounded_f64` from `Complex/RootsF64.lean`, `mid_side.half_f64` and its value from
  `MidSide/`, `real_neg_f64` from `FmaFacts.lean`, and the overflow and comparison facts in
  `Limiter/OpsF64.lean`. `JacobiF64.lean`/`JacobiF32.lean` hold what the translated `jacobi_*`
  computes and its exact facts, and `Jacobi.lean`, shared by both, Lean's float model (negating a
  factor) and one step of the descending Landen transformation on real numbers. They reuse
  `clip.roundWithAccuracy_neg` and `clip.unpack_pack_neg` from `Clip/Basic.lean`,
  `clip.neg_div_f64` from `Clip/BridgeF64.lean`,
  `complex.unpack_neg_f64`, `complex.neg_neg_f64` and `complex.mul_comm_f64` from
  `Complex/SpecF64.lean`, `complex.one_mul_f64` and `complex.mul_one_f64` from
  `Complex/BridgeF64.lean` and `delay.exists_ok_of_spec` from `Delay/Basic.lean`.
- `Compressor/` has `SpecF64.lean`/`SpecF32.lean` (what the translated code computes), `Exact.lean`
  (real numbers only: the static curve, the time constant and the detectors), `Basic.lean` (the
  real-number rounding-error argument of the decoupled detector, shared by both precisions) and
  `BridgeF64.lean`/`BridgeF32.lean` (the exact facts, the finite state, the signs and the error
  bound of the detector) and `ReductionF64.lean`/`ReductionF32.lean` (the sign of the gain
  reduction, with `Limiter/OpsF64.lean`). It reuses `clip.le_iff_unpack_f64` from
  `Clip/BridgeF64.lean`, `smoother.filt_real` from `Smoother/Exact.lean`,
  `smoother.isFinite_one_sub_f64_of_abs_le_one`, `smoother.coeff_f64_error` and
  `smoother.real_f64_one` from `Smoother/BridgeF64.lean`, `special.lt_iff_real_f64` from
  `Special/Basic.lean`, `special.roundAt_nonneg_f64` from `Special/BesselF64.lean`,
  `mid_side.abs_le_of_round_f64` from `MidSide/BridgeF64.lean` and `complex.unitRoundoff_f64_le_32`
  from `Complex/BridgeF64.lean` (and their `f32` versions).
- `Delay/Interp.lean` holds the index facts of the interpolated reads shared by both precisions, the
  exact-arithmetic size of the formula (`delay.lagrange4_real_abs_le`), the samples of the read from
  delay 0 (`delay.tapIn`), and that in exact arithmetic it reproduces cubics and is continuous
  (`delay.interpIn_real_cubic`, `delay.interpIn_real_continuous`);
  `Delay/InterpF64.lean`/`InterpF32.lean` prove what `read_interp_f64`/`_f32` compute and
  `Delay/InterpInputF64.lean`/`InterpInputF32.lean` what `read_interp_with_input_f64`/`_f32`
  compute. The `f32` files take their facts about the delay from the `f64` ones, and use
  `CastToF32.lean`.
- `Limiter/` has `Exact.lean` (real numbers only: the limiter in exact arithmetic, no clipping, the
  overshoot and eq. 16), `Basic.lean` (real numbers only: the argument for no clipping with room for
  rounding errors, shared by `Exact.lean` and both precisions), `Buffer.lean` (lists only: a write
  into a buffer used as a ring), `Unpacked.lean` (Lean's float model: overflow to `+∞`, and
  comparisons with `+∞`), and for each precision `ModelF64.lean` (the limiter as functions of
  lists of floats, with its latency), `SpecF64.lean` (the translated code computes them),
  `OpsF64.lean` (one operation at a time, for values that are `+∞` or at least 0), `BoundF64.lean`
  (the output, what stays finite, and what holds between samples) and `NoClipF64.lean` (the computed
  `β`, and the theorems for `process_f64`), and their `F32` versions. It reuses
  `delay.exists_ok_of_spec`, `delay.ite_ok`, `delay.succ_mod_eq` and the list facts
  `delay.rotate_set_eq_drop` and `delay.drop_append_drop` from `Delay/Basic.lean`,
  `special.eq_ok_of_spec` and `special.lt_iff_real_f64` from `Special/Basic.lean`,
  `compressor.div_inf_f64` from `Compressor/BridgeF64.lean`, `special.roundAt_nonneg_f64` from
  `Special/BesselF64.lean`, `complex.neg_neg_f64`, `complex.isFinite_of_add_f64` and
  `complex.roundAt_real_f64` from `Complex/`, `smoother.coeff_f64_exact` from
  `Smoother/BridgeF64.lean`, and `finiteOr_f64` and its theorems from `Compressor/`.
- `Interp2/` has `Basic.lean` (for any number type: the sum of products in the code's order
  (`interp2.dot`), one branch against the whole filter on the zero-stuffed signal, splitting a
  block, and the rounding-error argument of a sum of products; and the circular buffer's indices),
  `Spec.lean` (the two integer helpers), `SpecF64.lean`/`SpecF32.lean` (what the translated code
  computes), `BridgeF64.lean`/`BridgeF32.lean` (the zero-stuffed signal, zeros of either sign, and
  the error bounds) and `FmaF64.lean`/`FmaF32.lean` (all of it for the fused functions). It reuses
  `delay.write_f64_spec`, `delay.write_f64_rotate`, `delay.exists_ok_of_spec` and
  `delay.real_f64_zero` from `Delay/`, `special.one_add_pow_le` from `Special/Basic.lean` and
  `fft_real.IsZero_f64` from `FftReal/NegF64.lean`.
- `Cast.lean` relates Lean's conversion of a float to `usize` (Rust's `as usize`) to the float's
  real value (`toUScalar_usize_val_f64` / `_f32`), gives it for every unpacked float
  (`toUSize_toNat_eq`), and for `+∞` (`toUScalar_usize_val_inf_f64` / `_f32`).
- `FloatFacts.lean` holds facts about floats shared by every module's proofs, including
  `real_f64` / `real_f32` (the exact real value of a float), the size of one rounding, and how
  infinity, NaN and signed zeros pass through one operation.
- `TwoState.lean` (real numbers only) holds what the biquad's and the SVF's whole-block arguments
  share: `two_state.Contraction`, the `Contraction` structure for a filter with two state values
  and any 2 × 2 state-update matrix (`biquad.Contraction` is it at the companion matrix
  `(−a1, 1; −a2, 0)`, `svf.Contraction` at the SVF's `A`), and the facts about it that both
  use.
- `notes/` (in `proofs/`, outside the Lean library) holds design notes, which prove nothing:
  `notes/flush-to-zero.md`, on the flush-to-zero and denormals-are-zero modes.
