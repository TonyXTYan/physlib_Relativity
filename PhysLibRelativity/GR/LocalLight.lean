/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local light cones and coordinate observers

At a single event use an orthonormal frame with signature (−,+,…,+) and future unit
time axis n. A future null tangent of unit energy relative to n has components (1,d)
with ‖d‖ = 1. Write (v,p) for the components of the covector dr, so that v = dr(n)
and its spatial part acts by the Euclidean inner product. The metric and frame are
inputs. The results describe local directions, without following geodesics.

G = c = 1. Use the inverse metric for the squared norm of a covector.
-/

@[expose] public section

namespace PhysLibRelativity.GR.LocalLight

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Values of dr on the unit-energy future light cone. -/
def rates (v : ℝ) (p : E) : Set ℝ :=
  {q | ∃ d : E, ‖d‖ = 1 ∧ q = v + ⟪p, d⟫_ℝ}

/-- The two extreme rates are attained in opposite directions. If the spatial
gradient vanishes, every direction gives the same rate. -/
theorem extrema [Nontrivial E] (v : ℝ) (p : E) :
    IsLeast (rates v p) (v - ‖p‖) ∧ IsGreatest (rates v p) (v + ‖p‖) := by
  obtain ⟨d, hd, hp⟩ : ∃ d : E, ‖d‖ = 1 ∧ ⟪p, d⟫_ℝ = ‖p‖ := by
    by_cases h : p = 0
    · obtain ⟨e, he⟩ := exists_ne (0 : E)
      exact ⟨NormedSpace.normalize e, NormedSpace.norm_normalize he, by simp [h]⟩
    · refine ⟨NormedSpace.normalize p, NormedSpace.norm_normalize h, ?_⟩
      rw [NormedSpace.normalize, real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr h)]
  refine ⟨⟨⟨-d, by rw [norm_neg, hd], by rw [inner_neg_right, hp, sub_eq_add_neg]⟩, ?_⟩,
    ⟨⟨d, hd, by rw [hp]⟩, ?_⟩⟩
  · rintro _ ⟨w, hw, rfl⟩
    have h := abs_real_inner_le_norm p w
    rw [hw, mul_one, abs_le] at h
    linarith [h.1]
  · rintro _ ⟨w, hw, rfl⟩
    have h := real_inner_le_norm p w
    rw [hw, mul_one] at h
    linarith

/-- For a covector with inverse-metric norm squared G, the product of the two
extrema is −G. The rates use the same unit-energy normalisation in each frame. -/
theorem extrema_product [Nontrivial E] {v G lo hi : ℝ} {p : E}
    (hG : -v^2 + ‖p‖^2 = G) (hl : IsLeast (rates v p) lo)
    (hh : IsGreatest (rates v p) hi) : lo * hi = -G := by
  rw [hl.unique (extrema v p).1, hh.unique (extrema v p).2, ← hG]
  ring

/-- In Kerr, assume the inverse radial component Δ/Σ, with S = Σ = r² + a² cos²θ positive.
In an inward-oriented frame (v < 0), every future light direction decreases
r exactly when Δ < 0. At Δ = 0 the greatest rate is zero. This is a local
statement and does not imply that any particular ray reaches infinity. -/
theorem kerr_inward [Nontrivial E] {M a r S v : ℝ} {p : E}
    (hS : 0 < S) (hv : v < 0)
    (hrr : -v^2 + ‖p‖^2 = (r^2 - 2*M*r + a^2) / S) :
    ((∀ q ∈ rates v p, q < 0) ↔ r^2 - 2*M*r + a^2 < 0) ∧
    (IsGreatest (rates v p) 0 ↔ r^2 - 2*M*r + a^2 = 0) := by
  obtain ⟨hl, hh⟩ := extrema v p
  have hprod := extrema_product hrr hl hh
  have key : r^2 - 2*M*r + a^2 = S * (‖p‖ - v) * (v + ‖p‖) := by
    have h : (r^2 - 2*M*r + a^2) / S = (‖p‖ - v) * (v + ‖p‖) := by
      rw [← neg_neg ((r^2 - 2*M*r + a^2) / S), ← hprod]
      ring
    rw [(div_eq_iff hS.ne').mp h]
    ring
  have hpos : 0 < S * (‖p‖ - v) := mul_pos hS (sub_pos.mpr (hv.trans_le (norm_nonneg p)))
  rw [key]
  constructor
  · refine ⟨fun h => mul_neg_of_pos_of_neg hpos (h _ hh.1), ?_⟩
    intro h q hq
    have hhneg : v + ‖p‖ < 0 := by
      exact lt_of_not_ge fun hnonneg => h.not_ge (mul_nonneg hpos.le hnonneg)
    exact lt_of_le_of_lt (hh.2 hq) hhneg
  · rw [mul_eq_zero, or_iff_right hpos.ne']
    exact ⟨fun h => hh.unique h, fun h => h ▸ hh⟩

/-- In a spacelike slicing write ∂ₜ = α n + s with lapse α > 0 and spatial
shift s. A fixed-coordinate observer exists when ∂ₜ is timelike. Its speed
relative to n has square 1 − gₜₜ gᵗᵗ and is strictly subluminal. -/
theorem coordinate_speed {α gtt invtt : ℝ} (s : E) (hα : 0 < α)
    (hg : gtt = -α^2 + ‖s‖^2) (hi : invtt = -1 / α^2) (ht : gtt < 0) :
    ‖α⁻¹ • s‖^2 = 1 - gtt * invtt ∧ ‖α⁻¹ • s‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα)]
  constructor
  · rw [hg, hi]
    field_simp
    ring
  · rw [inv_mul_lt_iff₀ hα, mul_one]
    nlinarith [norm_nonneg s]

-- Schwarzschild horizon with M = 1 and r = 2. The inward frame has
-- dr(n) = −1 and the increasing radial direction has rate zero.
example : IsGreatest (rates (-1) (1 : ℝ)) 0 := by
  exact (kerr_inward (M := 1) (r := 2) (a := 0) (S := 4) (v := -1) (p := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)).2.mpr (by norm_num)

end PhysLibRelativity.GR.LocalLight
