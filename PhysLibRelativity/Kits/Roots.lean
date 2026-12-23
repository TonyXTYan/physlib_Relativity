/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Root finding, clipping, and `3m`

SRKit `srkit-core/roots.rs`, `srkit-edu/geometry.rs`, `srkit-log/exact.rs`; GRKit `grkit-num`, `grkit-metric/circular.rs`,
`grkit-render/kerr/{roots,cx}.rs`, and `three_m` on the branch `claude/arrival-3m-enclosure-2026-12-23`.
-/

namespace PhysLibRelativity.Kits.Roots

open Real

/-! ### Bisection -/

/-- One step of `bisect`: keep the half whose ends the test tells apart -/
noncomputable def half (p : ℝ → Prop) [DecidablePred p] (I : ℝ × ℝ) : ℝ × ℝ :=
  if p ((I.1 + I.2) / 2) then ((I.1 + I.2) / 2, I.2) else (I.1, (I.1 + I.2) / 2)

/-- `bisect`: the test holds at the lower end and fails at the upper one after any number of steps, the bracket only
shrinks, and its width halves each time. -/
theorem bisect_bracket (p : ℝ → Prop) [DecidablePred p] {lo hi : ℝ} (h : lo ≤ hi) (h1 : p lo) (h2 : ¬ p hi) (n : ℕ) :
    let I := (half p)^[n] (lo, hi)
    p I.1 ∧ ¬ p I.2 ∧ lo ≤ I.1 ∧ I.2 ≤ hi ∧ I.2 - I.1 = (hi - lo) / 2 ^ n := by
  induction n with
  | zero => simp [h1, h2]
  | succ n ih =>
    simp only [Function.iterate_succ_apply'] at ih ⊢
    obtain ⟨a, b, c, d, e⟩ := ih
    have hw : 0 ≤ (hi - lo) / 2 ^ n := by have : 0 ≤ hi - lo := by linarith
                                          positivity
    generalize (half p)^[n] (lo, hi) = I at *
    rw [half]
    split_ifs with hp
    · exact ⟨hp, b, by dsimp only; linarith, d, by dsimp only; rw [pow_succ, ← div_div, ← e]; ring⟩
    · exact ⟨a, hp, c, by dsimp only; linarith, by dsimp only; rw [pow_succ, ← div_div, ← e]; ring⟩

/-- With a continuous function whose sign the test reads, a root is in the bracket, so the midpoint is within half
its width of one. -/
theorem bisect_root {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b)) (ha : f a ≤ 0)
    (hb : 0 ≤ f b) : ∃ r ∈ Set.Icc a b, f r = 0 ∧ |(a + b) / 2 - r| ≤ (b - a) / 2 := by
  obtain ⟨r, hr, h0⟩ := intermediate_value_Icc hab hf ⟨ha, hb⟩
  exact ⟨r, hr, h0, by rw [abs_le]; constructor <;> linarith [hr.1, hr.2]⟩

/-! ### The Kerr quartic -/

/-- `quad`: with `t = −p/2 ∓ √(p²/4 − q)`, the roots of `x² + px + q` are `t` and `q/t`. -/
theorem quad {p q S t : ℝ} (hS : S ^ 2 = 0.25 * p * p - q) (ht : t = -0.5 * p - S) (h0 : t ≠ 0) (x : ℝ) :
    x ^ 2 + p * x + q = (x - t) * (x - q / t) := by
  have h : t ^ 2 + p * t + q = 0 := by rw [ht]; norm_num at hS ⊢; linear_combination hS
  field_simp; linear_combination x * h

/-- `quad`, the complex pair -/
theorem quad_complex {p q S : ℝ} (hS : S ^ 2 = -(0.25 * p * p - q)) :
    ((-0.5 * p : ℝ) + S * Complex.I) ^ 2 + p * ((-0.5 * p : ℝ) + S * Complex.I) + q = (0 : ℂ) := by
  have h : (S : ℂ) ^ 2 = -(0.25 * p * p - q) := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hS
    push_cast at this; norm_num at this ⊢; linear_combination this
  push_cast; norm_num at h ⊢
  linear_combination (S : ℂ) ^ 2 * Complex.I_sq - h

/-- `roots`: Ferrari's factors. `y` solves the resolvent cubic and `s² = y − A`. -/
theorem ferrari {A B C y s : ℝ} (hs : s ^ 2 = y - A) (h0 : s ≠ 0)
    (hy : y ^ 3 - A * y ^ 2 - 4 * C * y + (4 * A * C - B ^ 2) = 0) (r : ℝ) :
    r ^ 4 + A * r ^ 2 + B * r + C =
      (r ^ 2 - s * r + (0.5 * y + B / (2 * s))) * (r ^ 2 + s * r + (0.5 * y - B / (2 * s))) := by
  have hC : (0.5 * y) ^ 2 - (B / (2 * s)) ^ 2 = C := by
    have : (y ^ 2 - 4 * C) * s ^ 2 = B ^ 2 := by rw [hs]; linear_combination hy
    norm_num; field_simp; linear_combination this
  have hB : s * (B / (2 * s)) = B / 2 := by field_simp
  norm_num at hC ⊢
  linear_combination -hC + r ^ 2 * hs - 2 * r * hB

/-- `resolvent`: the cubic is `−B²` at `y = A`, so it has a root at or above `A`. -/
theorem resolvent_root (A B C : ℝ) : ∃ y, A ≤ y ∧ y ^ 3 - A * y ^ 2 - 4 * C * y + (4 * A * C - B ^ 2) = 0 := by
  set f : ℝ → ℝ := fun y => y ^ 3 - A * y ^ 2 - 4 * C * y + (4 * A * C - B ^ 2) with hf
  set Y := |A| + 4 * |C| + B ^ 2 + 1 with hY
  have hA := abs_nonneg A
  have hC := abs_nonneg C
  have hAY : A ≤ Y := by have := le_abs_self A; have := sq_nonneg B; linarith
  have h1 : f A ≤ 0 := by simp only [hf]; nlinarith [sq_nonneg B]
  have h2 : 0 ≤ f Y := by
    have e : f Y = (Y - A) * (Y ^ 2 - 4 * C) - B ^ 2 := by simp only [hf]; ring
    have h3 : 1 ≤ Y := by have := sq_nonneg B; linarith
    have h4 : 1 + B ^ 2 ≤ Y - A := by have := le_abs_self A; linarith
    have h5 : 1 ≤ Y ^ 2 - 4 * C := by
      have := le_abs_self C
      have := sq_nonneg B
      nlinarith
    rw [e]; nlinarith [sq_nonneg B]
  obtain ⟨y, hy, h⟩ := intermediate_value_Icc hAY (by fun_prop : Continuous f).continuousOn ⟨h1, h2⟩
  exact ⟨y, hy.1, h⟩

/-- `cx::sqrt`: with `r = |z|`, both branches give a square root with real part not negative. -/
theorem csqrt {x y r : ℝ} (hr : r ^ 2 = x ^ 2 + y ^ 2) (hr0 : 0 ≤ r) (hz : x ≠ 0 ∨ y ≠ 0) :
    (0 ≤ x → let t := √(0.5 * (r + x)); t ^ 2 - (y / (2 * t)) ^ 2 = x ∧ 2 * t * (y / (2 * t)) = y) ∧
      (x < 0 → ∀ σ : ℝ, σ ^ 2 = 1 → σ * |y| = y →
        let t := √(0.5 * (r - x)); (|y| / (2 * t)) ^ 2 - (σ * t) ^ 2 = x ∧ 2 * (|y| / (2 * t)) * (σ * t) = y) := by
  constructor
  · intro hx t
    have hp : 0 < r + x := by
      rcases hx.lt_or_eq with h | h
      · linarith
      · have hy : y ≠ 0 := by rcases hz with h' | h'
                              · exact absurd h.symm h'
                              · exact h'
        have : 0 < r ^ 2 := by rw [hr]; positivity
        have : 0 < r := by by_contra hc; have : r = 0 := le_antisymm (not_lt.mp hc) hr0; simp [this] at *
        linarith
    have ht : 0 < t := sqrt_pos.mpr (by norm_num; linarith)
    have ht2 : t ^ 2 = (r + x) / 2 := by simp only [t]; rw [sq_sqrt (by norm_num; linarith)]; norm_num; ring
    refine ⟨?_, by field_simp⟩
    rw [div_pow, mul_pow, ht2]
    have : r + x ≠ 0 := hp.ne'
    field_simp; linear_combination hr
  · intro hx σ hσ hy t
    have hp : 0 < r - x := by linarith
    have ht : 0 < t := sqrt_pos.mpr (by norm_num; linarith)
    have ht2 : t ^ 2 = (r - x) / 2 := by simp only [t]; rw [sq_sqrt (by norm_num; linarith)]; norm_num; ring
    constructor
    · rw [div_pow, mul_pow, mul_pow, hσ, ht2, sq_abs]
      have : r - x ≠ 0 := hp.ne'
      field_simp; linear_combination -hr
    · field_simp; linear_combination hy

/-! ### Clipping (`srkit-edu/geometry.rs`) -/

/-- `clip`, one axis: `p + u d` is within `[lo, hi]` exactly between the two crossings; the axes' ranges intersect. -/
theorem clip_axis {p d lo hi u : ℝ} (hd : d ≠ 0) (h : lo ≤ hi) :
    (lo ≤ p + u * d ∧ p + u * d ≤ hi) ↔
      min ((lo - p) / d) ((hi - p) / d) ≤ u ∧ u ≤ max ((lo - p) / d) ((hi - p) / d) := by
  rcases hd.lt_or_gt with h0 | h0
  · have hle : (hi - p) / d ≤ (lo - p) / d := by rw [div_le_div_right_of_neg h0]; linarith
    rw [min_eq_right hle, max_eq_left hle, div_le_iff_of_neg h0, le_div_iff_of_neg h0]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  · have hle : (lo - p) / d ≤ (hi - p) / d := by rw [div_le_div_iff_of_pos_right h0]; linarith
    rw [min_eq_left hle, max_eq_right hle, div_le_iff₀ h0, le_div_iff₀ h0]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

/-! ### Ticks (`srkit-log/exact.rs`) -/

/-- `tick_at`: the first tick at or after `t`, ticks being `δ` apart. -/
theorem tick_at {δ : ℝ} (hδ : 0 < δ) (t₀ t : ℝ) (n : ℤ) : ⌈(t - t₀) / δ⌉ ≤ n ↔ t ≤ t₀ + n * δ := by
  rw [Int.ceil_le, div_le_iff₀ hδ]; constructor <;> intro h <;> linarith

/-! ### `3m`, enclosed (GRKit) -/

/-- **`three_m` encloses `3m`.** Write `m = M 2^e` with `M < 2^53`, and count in units of `2^e`. The floats near `3M`
are the multiples of `k = 1`, `2` or `4`, by size, and `s` is a nearest one. Then `s − 2m` and `m − (s − 2m)` are whole
numbers of units that fit in 53 bits, so the code's two subtractions are exact; their sign says on which side of `s`
the true `3m` lies, and the next float on that side is beyond it. -/
theorem three_m {M s k : ℤ} (hM : 0 ≤ M) (hM2 : M < 2 ^ 53)
    (hk : (3 * M < 2 ^ 53 ∧ k = 1) ∨ (2 ^ 53 ≤ 3 * M ∧ 3 * M < 2 ^ 54 ∧ k = 2) ∨ (2 ^ 54 ≤ 3 * M ∧ k = 4))
    (hs : k ∣ s) (hn : 2 * |s - 3 * M| ≤ k) :
    |s - 2 * M| ≤ 2 ^ 53 ∧ |M - (s - 2 * M)| ≤ 2 ∧ M - (s - 2 * M) = 3 * M - s ∧
      (0 < M - (s - 2 * M) → s ≤ 3 * M ∧ 3 * M ≤ s + k) ∧ (M - (s - 2 * M) < 0 → s - k ≤ 3 * M ∧ 3 * M ≤ s) ∧
      (M - (s - 2 * M) = 0 → s = 3 * M) := by
  obtain ⟨h1, h2⟩ := abs_le.mp (le_refl |s - 3 * M|)
  generalize |s - 3 * M| = z at *
  norm_num at *
  obtain ⟨q, rfl⟩ := hs
  rcases hk with ⟨h, rfl⟩ | ⟨h, h', rfl⟩ | ⟨h, rfl⟩ <;> simp only [abs_le] <;> omega

end PhysLibRelativity.Kits.Roots
