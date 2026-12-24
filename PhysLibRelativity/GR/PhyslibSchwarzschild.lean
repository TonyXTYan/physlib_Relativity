/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysLibRelativity.GR.SchwarzschildOrbits
import PhyslibAlpha.Relativity.General.Metrics.Spherical.Schwarzschild

/-!
# Link to Physlib's Schwarzschild metric

Physlib (`PhyslibAlpha.Relativity.General.Metrics.Spherical.Schwarzschild`) defines the
Schwarzschild metric `schwarzschild M` in the static spherical chart, with components `gComp`,
and proves it Ricci-flat. This file shows that the lapse function used in
`PhysLibRelativity.GR` is that metric's, and derives the radial equations used for light travel
times and orbits from Physlib's metric components.

## Results

* `schwarzschild_metricFn_eq_lapse`, `gComp_tt_eq`, `gComp_rr_eq`, `gComp_phiphi_equator` : the
  components `g_tt = −f`, `g_rr = 1/f`, `g_φφ = r²` (at `θ = π/2`) with `f = lapse M r`.
* `radialNull_iff_gComp` : the radial null condition of `SchwarzschildRadialNull` is
  `g(v, v) = 0` for Physlib's metric and a radial tangent `v = (ṫ, ṙ, 0, 0)`.
* `radial_equation_massive` : for an equatorial tangent `u = (E/f, ṙ, 0, L/r²)`,
  `g(u, u) = −1` iff `ṙ² = E² − Veff`.
* `radial_equation_null` : for `k = (E/f, ṙ, 0, L/r²)`, `g(k, k) = 0` iff `ṙ² = E² − VeffNull`.

## What remains a hypothesis

That `E = f ṫ` and `L = r² φ̇` are constants of geodesic motion (from the Killing vectors `∂_t`,
`∂_φ`) and that equatorial motion stays equatorial. The geodesic equation itself is not used.
-/

namespace PhysLibRelativity.GR

open GeneralRelativity Metrics.Spherical SpaceTime

variable {M : ℝ}

lemma schwarzschild_metricFn_eq_lapse (M r : ℝ) : (schwarzschild M).metricFn r = lapse M r := rfl

lemma gComp_tt_eq (x : SpaceTime 3) :
    gComp (schwarzschild M) x (Sum.inl 0) (Sum.inl 0) = -lapse M (radius x) := by
  rw [gComp_tt]; rfl

lemma gComp_rr_eq (x : SpaceTime 3) :
    gComp (schwarzschild M) x (Sum.inr 0) (Sum.inr 0) = (lapse M (radius x))⁻¹ := by
  rw [gComp_rr]; rfl

lemma gComp_phiphi_equator (x : SpaceTime 3) (hθ : polar x = Real.pi / 2) :
    gComp (schwarzschild M) x (Sum.inr 2) (Sum.inr 2) = radius x ^ 2 := by
  rw [gComp_phiphi, hθ, Real.sin_pi_div_two]; ring

/-- The radial null condition, stated with Physlib's metric components. -/
theorem radialNull_iff_gComp (hM : 0 ≤ M) (x : SpaceTime 3) (hr : 2 * M < radius x)
    (tdot rdot : ℝ) :
    gComp (schwarzschild M) x (Sum.inl 0) (Sum.inl 0) * tdot ^ 2 +
        gComp (schwarzschild M) x (Sum.inr 0) (Sum.inr 0) * rdot ^ 2 = 0 ↔
      tdot * lapse M (radius x) = rdot ∨ tdot * lapse M (radius x) = -rdot := by
  rw [gComp_tt_eq, gComp_rr_eq, ← radialNull_iff hM hr]
  constructor <;> intro h <;> linarith [show (lapse M (radius x))⁻¹ * rdot ^ 2
    = rdot ^ 2 / lapse M (radius x) by rw [div_eq_inv_mul]]

/-- **Radial equation for massive particles from Physlib's metric.** On the equator, with
`ṫ = E/f` and `φ̇ = L/r²`, the normalisation `g(u, u) = −1` is equivalent to
`ṙ² = E² − Veff M L r`. -/
theorem radial_equation_massive (hM : 0 ≤ M) (x : SpaceTime 3) (hr : 2 * M < radius x)
    (hθ : polar x = Real.pi / 2) (E L rdot : ℝ) :
    gComp (schwarzschild M) x (Sum.inl 0) (Sum.inl 0) * (E / lapse M (radius x)) ^ 2 +
        gComp (schwarzschild M) x (Sum.inr 0) (Sum.inr 0) * rdot ^ 2 +
        gComp (schwarzschild M) x (Sum.inr 2) (Sum.inr 2) * (L / radius x ^ 2) ^ 2 = -1 ↔
      rdot ^ 2 = E ^ 2 - Veff M L (radius x) := by
  have hf := (lapse_pos hM hr).ne'
  have hr0 : radius x ≠ 0 := by linarith
  rw [gComp_tt_eq, gComp_rr_eq, gComp_phiphi_equator x hθ]
  have key : -lapse M (radius x) * (E / lapse M (radius x)) ^ 2 +
      (lapse M (radius x))⁻¹ * rdot ^ 2 + radius x ^ 2 * (L / radius x ^ 2) ^ 2 =
      (rdot ^ 2 - (E ^ 2 - Veff M L (radius x))) / lapse M (radius x) - 1 := by
    rw [Veff]; field_simp; ring
  rw [key, sub_eq_neg_self, div_eq_zero_iff, or_iff_left hf, sub_eq_zero]

/-- **Radial equation for light from Physlib's metric.** On the equator, with `ṫ = E/f` and
`φ̇ = L/r²`, the null condition `g(k, k) = 0` is equivalent to `ṙ² = E² − VeffNull M L r`. -/
theorem radial_equation_null (hM : 0 ≤ M) (x : SpaceTime 3) (hr : 2 * M < radius x)
    (hθ : polar x = Real.pi / 2) (E L rdot : ℝ) :
    gComp (schwarzschild M) x (Sum.inl 0) (Sum.inl 0) * (E / lapse M (radius x)) ^ 2 +
        gComp (schwarzschild M) x (Sum.inr 0) (Sum.inr 0) * rdot ^ 2 +
        gComp (schwarzschild M) x (Sum.inr 2) (Sum.inr 2) * (L / radius x ^ 2) ^ 2 = 0 ↔
      rdot ^ 2 = E ^ 2 - VeffNull M L (radius x) := by
  have hf := (lapse_pos hM hr).ne'
  have hr0 : radius x ≠ 0 := by linarith
  rw [gComp_tt_eq, gComp_rr_eq, gComp_phiphi_equator x hθ]
  have key : -lapse M (radius x) * (E / lapse M (radius x)) ^ 2 +
      (lapse M (radius x))⁻¹ * rdot ^ 2 + radius x ^ 2 * (L / radius x ^ 2) ^ 2 =
      (rdot ^ 2 - (E ^ 2 - VeffNull M L (radius x))) / lapse M (radius x) := by
    rw [VeffNull]; field_simp; ring
  rw [key, div_eq_zero_iff, or_iff_left hf, sub_eq_zero]

end PhysLibRelativity.GR
