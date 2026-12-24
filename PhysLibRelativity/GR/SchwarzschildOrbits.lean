/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysLibRelativity.GR.SchwarzschildRadialNull

/-!
# Orbits in the Schwarzschild exterior: photon sphere and ISCO

Equatorial geodesics (`θ = π/2`), `G = c = 1`, mass `M > 0`, with conserved energy `E` and
angular momentum `L` (per unit mass for massive particles). The radial motion obeys
`ṙ² = E² − V(r)` with

* massive: `V(r) = (1 − 2M/r)(1 + L²/r²)` (`Veff`),
* light:   `V(r) = (1 − 2M/r) L²/r²` (`VeffNull`).

`PhysLibRelativity.GR.PhyslibSchwarzschild` derives this radial equation from Physlib's
Schwarzschild metric components and the normalisation of the four-velocity. That `E` and `L` are
conserved along geodesics (the two Killing vectors) is a hypothesis: no geodesic equation is
solved here.

## Results

* `hasDerivAt_Veff`, `hasDerivAt_dVeff`, `hasDerivAt_VeffNull` : first and second derivatives.
* Light: `dVeffNull_eq_zero_iff` — the only circular photon orbit is the **photon sphere**
  `r = 3M`; `VeffNull_le` — it is the global maximum of the potential (unstable), with value
  `L²/(27M²)`; `no_turning_point_of_lt` and `photonSphere_forbidden_of_gt` — the critical
  impact parameter `b = L/E = 3√3 M` separates capture from scattering.
* Massive: `dVeff_eq_zero_iff` — circular orbits need `L²(r − 3M) = Mr²`;
  `exists_circular_iff` — they exist exactly for `r > 3M`; `Veff_circular` — their energy
  `E² = (r − 2M)²/(r(r − 3M))`; `kepler` — `Ω² = (dφ/dt)² = M/r³` exactly;
  `d2Veff_circular`, `stable_iff` — `V'' = 2M(r − 6M)/(r³(r − 3M))`, so circular orbits are
  stable iff `r > 6M` (**ISCO at `6M`**); `isco_L2`, `isco_E2` — at the ISCO `L² = 12M²`,
  `E² = 8/9`; `marginally_bound` — at `r = 4M`, `E² = 1`.
-/

namespace PhysLibRelativity.GR

open Real

/-- Effective radial potential for massive particles. -/
noncomputable def Veff (M L r : ℝ) : ℝ := lapse M r * (1 + L ^ 2 / r ^ 2)

/-- Its radial derivative. -/
noncomputable def dVeff (M L r : ℝ) : ℝ := 2 * (M * r ^ 2 - L ^ 2 * r + 3 * M * L ^ 2) / r ^ 4

/-- Its second radial derivative. -/
noncomputable def d2Veff (M L r : ℝ) : ℝ := -4 * M / r ^ 3 + 6 * L ^ 2 / r ^ 4 - 24 * M * L ^ 2 / r ^ 5

/-- Effective radial potential for light. -/
noncomputable def VeffNull (M L r : ℝ) : ℝ := lapse M r * (L ^ 2 / r ^ 2)

/-- Its radial derivative. -/
noncomputable def dVeffNull (M L r : ℝ) : ℝ := 2 * L ^ 2 * (3 * M - r) / r ^ 4

variable {M L r : ℝ}

lemma Veff_eq (hr : r ≠ 0) : Veff M L r = 1 - 2 * M / r + L ^ 2 / r ^ 2 - 2 * M * L ^ 2 / r ^ 3 := by
  rw [Veff, lapse]; field_simp; ring

lemma hasDerivAt_Veff (hr : r ≠ 0) : HasDerivAt (Veff M L) (dVeff M L r) r := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * M / x) ((0 * r - 2 * M * 1) / r ^ 2) r :=
    (hasDerivAt_const r (2 * M)).div (hasDerivAt_id' r) hr
  have h2 : HasDerivAt (fun x : ℝ => L ^ 2 / x ^ 2) ((0 * r ^ 2 - L ^ 2 * (2 * r ^ 1 * 1)) / (r ^ 2) ^ 2) r :=
    (hasDerivAt_const r (L ^ 2)).div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 hr)
  have h := ((hasDerivAt_const r 1).sub h1).mul ((hasDerivAt_const r 1).add h2)
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [dVeff]
  field_simp
  ring

lemma hasDerivAt_dVeff (hr : r ≠ 0) : HasDerivAt (dVeff M L) (d2Veff M L r) r := by
  have hnum : HasDerivAt (fun x : ℝ => 2 * (M * x ^ 2 - L ^ 2 * x + 3 * M * L ^ 2))
      (2 * (M * (2 * r) - L ^ 2)) r := by
    have := (((hasDerivAt_id' r).pow 2).const_mul M).sub ((hasDerivAt_id' r).const_mul (L ^ 2))
      |>.add_const (3 * M * L ^ 2) |>.const_mul 2
    refine this.congr_deriv ?_
    simp
  have h := hnum.div ((hasDerivAt_id' r).pow 4) (pow_ne_zero 4 hr)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  rw [d2Veff]
  field_simp
  ring

lemma hasDerivAt_VeffNull (hr : r ≠ 0) : HasDerivAt (VeffNull M L) (dVeffNull M L r) r := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * M / x) ((0 * r - 2 * M * 1) / r ^ 2) r :=
    (hasDerivAt_const r (2 * M)).div (hasDerivAt_id' r) hr
  have h2 : HasDerivAt (fun x : ℝ => L ^ 2 / x ^ 2) ((0 * r ^ 2 - L ^ 2 * (2 * r ^ 1 * 1)) / (r ^ 2) ^ 2) r :=
    (hasDerivAt_const r (L ^ 2)).div ((hasDerivAt_id' r).pow 2) (pow_ne_zero 2 hr)
  have h := ((hasDerivAt_const r 1).sub h1).mul h2
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [dVeffNull]
  field_simp
  ring

/-! ## Light: the photon sphere -/

/-- The only circular photon orbit is at `r = 3M`. -/
theorem dVeffNull_eq_zero_iff (hL : L ≠ 0) (hr : 0 < r) : dVeffNull M L r = 0 ↔ r = 3 * M := by
  rw [dVeffNull, div_eq_zero_iff, or_iff_left (pow_ne_zero 4 hr.ne'), mul_eq_zero,
    or_iff_right (mul_ne_zero two_ne_zero (pow_ne_zero 2 hL)), sub_eq_zero, eq_comm]

/-- The photon sphere is the global maximum of the light potential on `r > 0`: circular photon
orbits there are unstable. -/
theorem VeffNull_le (hM : 0 < M) (hr : 0 < r) : VeffNull M L r ≤ L ^ 2 / (27 * M ^ 2) := by
  rw [VeffNull, lapse]
  have key : (1 - 2 * M / r) * (L ^ 2 / r ^ 2) = L ^ 2 * (r - 2 * M) / r ^ 3 := by
    field_simp
  rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly : 0 ≤ (r - 3 * M) ^ 2 * (r + 6 * M) := by positivity
  have : 27 * M ^ 2 * (r - 2 * M) ≤ r ^ 3 := by nlinarith [hpoly]
  have hL2 := sq_nonneg L
  nlinarith [mul_le_mul_of_nonneg_left this hL2]

lemma VeffNull_photonSphere (hM : 0 < M) : VeffNull M L (3 * M) = L ^ 2 / (27 * M ^ 2) := by
  rw [VeffNull, lapse]
  field_simp
  ring

/-- **Capture.** If `L² < 27M²E²` (impact parameter `b = L/E < 3√3 M`), then `E² > V` at every
radius: an ingoing photon meets no turning point. -/
theorem no_turning_point_of_lt (hM : 0 < M) {E : ℝ} (h : L ^ 2 < 27 * M ^ 2 * E ^ 2) (hr : 0 < r) :
    VeffNull M L r < E ^ 2 := by
  have h1 := VeffNull_le (L := L) hM hr
  have h2 : L ^ 2 / (27 * M ^ 2) < E ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

/-- **Scattering.** If `L² > 27M²E²` (`b > 3√3 M`), the photon sphere is a forbidden radius
(`ṙ² = E² − V < 0` there), so a photon coming in from large `r` turns around outside `3M`. -/
theorem photonSphere_forbidden_of_gt (hM : 0 < M) {E : ℝ} (h : 27 * M ^ 2 * E ^ 2 < L ^ 2) :
    E ^ 2 < VeffNull M L (3 * M) := by
  rw [VeffNull_photonSphere hM, lt_div_iff₀ (by positivity)]
  linarith

/-! ## Massive particles: circular orbits and the ISCO -/

/-- Circular orbits (`V' = 0`) satisfy `L²(r − 3M) = Mr²`. -/
theorem dVeff_eq_zero_iff (hr : 0 < r) : dVeff M L r = 0 ↔ L ^ 2 * (r - 3 * M) = M * r ^ 2 := by
  rw [dVeff, div_eq_zero_iff, or_iff_left (pow_ne_zero 4 hr.ne'), mul_eq_zero,
    or_iff_right two_ne_zero]
  constructor <;> intro h <;> linarith

/-- Circular orbits exist exactly for `r > 3M`. -/
theorem exists_circular_iff (hM : 0 < M) (hr : 0 < r) :
    (∃ L, dVeff M L r = 0) ↔ 3 * M < r := by
  constructor
  · rintro ⟨L, hL⟩
    rw [dVeff_eq_zero_iff hr] at hL
    by_contra hle
    push Not at hle
    have : L ^ 2 * (r - 3 * M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg L) (by linarith)
    nlinarith [mul_pos hM (pow_pos hr 2)]
  · intro h
    have hd : 0 < r - 3 * M := by linarith
    refine ⟨√(M * r ^ 2 / (r - 3 * M)), ?_⟩
    rw [dVeff_eq_zero_iff hr, sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hd.ne'

/-- Energy of a circular orbit: `E² = V = (r − 2M)²/(r(r − 3M))`. -/
theorem Veff_circular (hM : 0 < M) (h : 3 * M < r) (hL : L ^ 2 = M * r ^ 2 / (r - 3 * M)) :
    Veff M L r = (r - 2 * M) ^ 2 / (r * (r - 3 * M)) := by
  have hr : r ≠ 0 := by linarith
  have hd : r - 3 * M ≠ 0 := by linarith
  have hd' : r - M * 3 ≠ 0 := by linarith
  rw [Veff, lapse, hL]
  field_simp
  ring

/-- **Kepler's third law, exactly.** With `dφ/dτ = L/r²` and `dt/dτ = E/f(r)` on a circular orbit,
`Ω = dφ/dt = L f/(E r²)` satisfies `Ω² = M/r³`. -/
theorem kepler (hM : 0 < M) (h : 3 * M < r) {E : ℝ} (hL : L ^ 2 = M * r ^ 2 / (r - 3 * M))
    (hE : E ^ 2 = (r - 2 * M) ^ 2 / (r * (r - 3 * M))) :
    (L * lapse M r / (E * r ^ 2)) ^ 2 = M / r ^ 3 := by
  have hr : 0 < r := by linarith
  have hd : 0 < r - 3 * M := by linarith
  have hd' : r - M * 3 ≠ 0 := by linarith
  have h2 : r - 2 * M ≠ 0 := by linarith
  have h2' : r - M * 2 ≠ 0 := by linarith
  have hE0 : E ≠ 0 := by
    intro h0; rw [h0] at hE
    have : 0 < (r - 2 * M) ^ 2 / (r * (r - 3 * M)) := by positivity
    simp at hE; linarith
  rw [div_pow, mul_pow, mul_pow, hL, hE, lapse]
  field_simp

/-- Second derivative of the potential on a circular orbit: `V'' = 2M(r − 6M)/(r³(r − 3M))`. -/
theorem d2Veff_circular (h : 3 * M < r) (hM : 0 < M) (hL : L ^ 2 = M * r ^ 2 / (r - 3 * M)) :
    d2Veff M L r = 2 * M * (r - 6 * M) / (r ^ 3 * (r - 3 * M)) := by
  have hr : r ≠ 0 := by linarith
  have hd : r - 3 * M ≠ 0 := by linarith
  have hd' : r - M * 3 ≠ 0 := by linarith
  rw [d2Veff, hL]
  field_simp
  ring

/-- **ISCO.** A circular orbit is stable (`V'' > 0`) iff `r > 6M`. -/
theorem stable_iff (h : 3 * M < r) (hM : 0 < M) (hL : L ^ 2 = M * r ^ 2 / (r - 3 * M)) :
    0 < d2Veff M L r ↔ 6 * M < r := by
  have hr : 0 < r := by linarith
  have hd : 0 < r - 3 * M := by linarith
  rw [d2Veff_circular h hM hL, div_pos_iff_of_pos_right (by positivity)]
  constructor
  · intro hp; nlinarith
  · intro h6; nlinarith

/-- At the ISCO, `L² = 12M²`. -/
lemma isco_L2 (hM : 0 < M) : M * (6 * M) ^ 2 / (6 * M - 3 * M) = 12 * M ^ 2 := by
  have : M ≠ 0 := hM.ne'
  field_simp
  ring

/-- At the ISCO, `E² = 8/9`: a particle radiating down to the ISCO has released `1 − √(8/9)`
(about 5.7%) of its rest energy. -/
lemma isco_E2 (hM : 0 < M) : (6 * M - 2 * M) ^ 2 / (6 * M * (6 * M - 3 * M)) = 8 / 9 := by
  have : M ≠ 0 := hM.ne'
  field_simp
  ring

/-- **The marginally bound orbit**: at `r = 4M` the circular orbit's energy is its rest energy. -/
theorem marginally_bound {M : ℝ} (hM : 0 < M) {L : ℝ} (hL : L ^ 2 = M * (4 * M) ^ 2 / (4 * M - 3 * M)) :
    Veff M L (4 * M) = 1 := by
  rw [Veff_circular hM (by linarith) hL]; field_simp; ring

end PhysLibRelativity.GR
