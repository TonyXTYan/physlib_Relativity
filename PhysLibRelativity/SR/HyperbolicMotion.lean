/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hyperbolic motion and the Rindler horizon

Units with `c = 1`, one space dimension. An observer with constant proper acceleration `a > 0`
follows the worldline `t(τ) = sinh(aτ)/a`, `x(τ) = cosh(aτ)/a`, parametrised by proper time `τ`.

## Results

* `hypX_sq_sub_hypT_sq` : the worldline is the hyperbola `x² − t² = 1/a²`.
* `fourVelocity_norm` : `(dt/dτ)² − (dx/dτ)² = 1`, so `τ` is proper time.
* `fourAcceleration_norm`, `fourVelocity_orthogonal_fourAcceleration` : the four-acceleration is
  orthogonal to the four-velocity and has Minkowski norm `a² ` (proper acceleration `a`).
* `abs_coordVelocity_lt_one` : the coordinate speed `tanh(aτ)` stays below `c`.
* `hypX_sub_hypT` : the null coordinate `x − t = e^{−aτ}/a` along the worldline.
* `receivesRightRay_iff` : a right-moving light ray from `(t₀, x₀)` reaches the observer iff
  `x₀ − t₀ > 0`, at the unique proper time `τ = −log(a (x₀ − t₀))/a` (if that point is not
  earlier than the emission).
* `causalPast_iff` (**Rindler horizon**) : an event `(t₀, x₀)` lies in the causal past of some
  point of the worldline iff `t₀ < x₀`. Events with `t₀ ≥ x₀` can never send the observer any
  signal at or below light speed.

The model is the exact flat-spacetime one; no constant-velocity or small-acceleration assumption
is used. Signals are "causal" in the sense `|Δx| ≤ Δt`.
-/

namespace PhysLibRelativity.SR

open Real

/-- Coordinate time along the hyperbolic worldline, as a function of proper time. -/
noncomputable def hypT (a τ : ℝ) : ℝ := sinh (a * τ) / a

/-- Coordinate position along the hyperbolic worldline, as a function of proper time. -/
noncomputable def hypX (a τ : ℝ) : ℝ := cosh (a * τ) / a

variable {a : ℝ}

lemma hypX_sq_sub_hypT_sq (ha : a ≠ 0) (τ : ℝ) :
    hypX a τ ^ 2 - hypT a τ ^ 2 = 1 / a ^ 2 := by
  have h := cosh_sq_sub_sinh_sq (a * τ)
  simp only [hypX, hypT, div_pow]
  field_simp
  linear_combination h

lemma hasDerivAt_hypT (ha : a ≠ 0) (τ : ℝ) : HasDerivAt (hypT a) (cosh (a * τ)) τ := by
  show HasDerivAt (fun s => sinh (a * s) / a) _ τ
  exact (((hasDerivAt_id' τ).const_mul a).sinh.div_const a).congr_deriv (by field_simp)

lemma hasDerivAt_hypX (ha : a ≠ 0) (τ : ℝ) : HasDerivAt (hypX a) (sinh (a * τ)) τ := by
  show HasDerivAt (fun s => cosh (a * s) / a) _ τ
  exact (((hasDerivAt_id' τ).const_mul a).cosh.div_const a).congr_deriv (by field_simp)

/-- The four-velocity `(cosh aτ, sinh aτ)` is a unit timelike vector: `τ` is proper time. -/
lemma fourVelocity_norm (τ : ℝ) : cosh (a * τ) ^ 2 - sinh (a * τ) ^ 2 = 1 :=
  cosh_sq_sub_sinh_sq _

lemma hasDerivAt_fourVelocity_t (τ : ℝ) :
    HasDerivAt (fun s => cosh (a * s)) (a * sinh (a * τ)) τ := by
  exact ((hasDerivAt_id' τ).const_mul a).cosh.congr_deriv (by ring)

lemma hasDerivAt_fourVelocity_x (τ : ℝ) :
    HasDerivAt (fun s => sinh (a * s)) (a * cosh (a * τ)) τ := by
  exact ((hasDerivAt_id' τ).const_mul a).sinh.congr_deriv (by ring)

/-- The four-acceleration `(a sinh aτ, a cosh aτ)` has Minkowski norm `-a²` in signature
`(+,-)`, i.e. the proper acceleration is `|a|`. -/
lemma fourAcceleration_norm (τ : ℝ) :
    (a * sinh (a * τ)) ^ 2 - (a * cosh (a * τ)) ^ 2 = -a ^ 2 := by
  linear_combination (-a ^ 2) * cosh_sq_sub_sinh_sq (a * τ)

lemma fourVelocity_orthogonal_fourAcceleration (τ : ℝ) :
    cosh (a * τ) * (a * sinh (a * τ)) - sinh (a * τ) * (a * cosh (a * τ)) = 0 := by
  ring

/-- The coordinate velocity `dx/dt = tanh(aτ)` is below the speed of light. -/
lemma abs_coordVelocity_lt_one (τ : ℝ) : |sinh (a * τ) / cosh (a * τ)| < 1 := by
  rw [← tanh_eq_sinh_div_cosh, abs_lt]
  exact ⟨neg_one_lt_tanh _, tanh_lt_one _⟩

/-- The null coordinate `x − t` along the worldline. -/
lemma hypX_sub_hypT (τ : ℝ) : hypX a τ - hypT a τ = exp (-(a * τ)) / a := by
  rw [hypX, hypT, ← sub_div, cosh_sub_sinh]

lemma hypX_add_hypT (τ : ℝ) : hypX a τ + hypT a τ = exp (a * τ) / a := by
  rw [hypX, hypT, ← add_div, cosh_add_sinh]

lemma hypX_sub_hypT_pos (ha : 0 < a) (τ : ℝ) : 0 < hypX a τ - hypT a τ := by
  rw [hypX_sub_hypT]; positivity

/-- A right-moving light ray from the event `(t₀, x₀)` reaches the observer at proper time `τ`:
the worldline point is `(t₀ + s, x₀ + s)` for some `s ≥ 0`. -/
def ReceivesRightRay (a t₀ x₀ τ : ℝ) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ hypT a τ = t₀ + s ∧ hypX a τ = x₀ + s

/-- Exact reception time of a right-moving light ray by the uniformly accelerated observer. -/
theorem receivesRightRay_iff (ha : 0 < a) (t₀ x₀ τ : ℝ) :
    ReceivesRightRay a t₀ x₀ τ ↔
      0 < x₀ - t₀ ∧ τ = -log (a * (x₀ - t₀)) / a ∧ t₀ ≤ hypT a τ := by
  constructor
  · rintro ⟨s, hs, ht, hx⟩
    have hu : hypX a τ - hypT a τ = x₀ - t₀ := by rw [ht, hx]; ring
    have hpos : 0 < x₀ - t₀ := hu ▸ hypX_sub_hypT_pos ha τ
    refine ⟨hpos, ?_, by linarith⟩
    rw [hypX_sub_hypT] at hu
    have he : exp (-(a * τ)) = a * (x₀ - t₀) := by
      field_simp at hu; linarith
    have hl : -(a * τ) = log (a * (x₀ - t₀)) := by rw [← he, log_exp]
    field_simp
    linarith
  · rintro ⟨hpos, hτ, hle⟩
    refine ⟨hypT a τ - t₀, by linarith, by ring, ?_⟩
    have hu : hypX a τ - hypT a τ = x₀ - t₀ := by
      rw [hypX_sub_hypT, hτ]
      have : -(a * (-log (a * (x₀ - t₀)) / a)) = log (a * (x₀ - t₀)) := by
        field_simp
      rw [this, exp_log (by positivity)]
      field_simp
    linarith

/-- The event `(t₀, x₀)` is in the causal past of the worldline point at proper time `τ`. -/
def InCausalPast (a t₀ x₀ τ : ℝ) : Prop := |hypX a τ - x₀| ≤ hypT a τ - t₀

/-- **Rindler horizon.** An event can influence the uniformly accelerated observer (lies in the
causal past of some point of the worldline) iff `t₀ < x₀`. The null line `x = t` is a horizon:
events on or beyond it never reach the observer, even though the observer moves slower than
light at every instant. -/
theorem causalPast_iff (ha : 0 < a) (t₀ x₀ : ℝ) :
    (∃ τ, InCausalPast a t₀ x₀ τ) ↔ t₀ < x₀ := by
  constructor
  · rintro ⟨τ, h⟩
    have h1 := (abs_le.mp h).2
    have h2 := hypX_sub_hypT_pos ha τ
    linarith
  · intro h
    -- Choose `τ` large enough that `e^{-aτ} ≤ a (x₀ - t₀)` and `e^{aτ} ≥ a (x₀ + t₀)`.
    have hu : 0 < a * (x₀ - t₀) := mul_pos ha (by linarith)
    set τ₁ := -log (a * (x₀ - t₀)) / a
    set τ₂ := log (max 1 (a * (x₀ + t₀))) / a
    refine ⟨max τ₁ τ₂, ?_⟩
    set τ := max τ₁ τ₂
    have hτ₁ : τ₁ ≤ τ := le_max_left _ _
    have hτ₂ : τ₂ ≤ τ := le_max_right _ _
    -- `x − t ≤ x₀ − t₀`
    have hm : exp (-(a * τ)) ≤ a * (x₀ - t₀) := by
      have : -(a * τ) ≤ log (a * (x₀ - t₀)) := by
        have : a * τ₁ = -log (a * (x₀ - t₀)) := by
          simp only [τ₁]; field_simp
        nlinarith
      calc exp (-(a * τ)) ≤ exp (log (a * (x₀ - t₀))) := exp_le_exp.mpr this
        _ = a * (x₀ - t₀) := exp_log hu
    -- `x + t ≥ x₀ + t₀`
    have hp : a * (x₀ + t₀) ≤ exp (a * τ) := by
      have h1 : log (max 1 (a * (x₀ + t₀))) ≤ a * τ := by
        have : a * τ₂ = log (max 1 (a * (x₀ + t₀))) := by
          simp only [τ₂]; field_simp
        nlinarith
      calc a * (x₀ + t₀) ≤ max 1 (a * (x₀ + t₀)) := le_max_right _ _
        _ = exp (log (max 1 (a * (x₀ + t₀)))) :=
            (exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
        _ ≤ exp (a * τ) := exp_le_exp.mpr h1
    have hxm := hypX_sub_hypT (a := a) τ
    have hxp := hypX_add_hypT (a := a) τ
    have hm' : hypX a τ - hypT a τ ≤ x₀ - t₀ := by
      rw [hxm, div_le_iff₀ ha]; linarith
    have hp' : x₀ + t₀ ≤ hypX a τ + hypT a τ := by
      rw [hxp, le_div_iff₀ ha]; linarith
    unfold InCausalPast
    rw [abs_le]
    constructor <;> linarith

end PhysLibRelativity.SR
