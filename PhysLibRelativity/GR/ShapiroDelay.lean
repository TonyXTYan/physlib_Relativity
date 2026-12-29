/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-order Shapiro delay for moving endpoints

Take the weak-field one-way excess time 2M log((S + L)/(S − L)) as input, with
G = c = 1. Here S is the sum of the two distances to a point mass M and L is
the distance between the endpoints. Differentiate with respect to a common
parameter. This does not derive the delay from the field equations or extend
the approximation to rays through the mass.
-/

@[expose] public section

namespace PhysLibRelativity.GR

open scoped InnerProductSpace

/-- First-order one-way excess travel time. The physical domain is 0 ≤ L < S. -/
noncomputable def shapiroDelay (M S L : ℝ) : ℝ :=
  2 * M * Real.log ((S + L) / (S - L))

/-- The rate of change of the excess time for differentiable distances.
The parameter can move either or both endpoints. -/
theorem hasDerivAt_shapiroDelay (M : ℝ) {S L : ℝ → ℝ} {s l t : ℝ}
    (hS : HasDerivAt S s t) (hL : HasDerivAt L l t) (h : 0 ≤ L t) (hlt : L t < S t) :
    HasDerivAt (fun u => shapiroDelay M (S u) (L u))
      (4 * M * (S t * l - L t * s) / (S t ^ 2 - L t ^ 2)) t := by
  have hp : 0 < S t + L t := by linarith
  have hm : 0 < S t - L t := sub_pos.mpr hlt
  have hq := (hS.add hL).fun_div (hS.sub hL) hm.ne'
  refine ((hq.log (div_pos hp hm).ne').const_mul (2 * M)).congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, sq_sub_sq]
  field_simp
  ring

/-- The denominator S² − L² expressed using the Gram determinant of the
two position vectors. Near opposition, evaluating the Gram determinant
by subtraction can still lose precision. In three dimensions the squared
area can instead be evaluated as ‖x × y‖². The nonzero divisor excludes
parallel vectors pointing the same way and endpoints at the origin.
At exact opposition this identity still holds, but the logarithm is singular. -/
theorem shapiro_denominator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (h : ‖x‖ * ‖y‖ - ⟪x, y⟫_ℝ ≠ 0) :
    (‖x‖ + ‖y‖)^2 - ‖x - y‖^2 =
      2 * (‖x‖^2 * ‖y‖^2 - ⟪x, y⟫_ℝ^2) / (‖x‖ * ‖y‖ - ⟪x, y⟫_ℝ) := by
  rw [norm_sub_sq_real, eq_div_iff h]
  ring

end PhysLibRelativity.GR
