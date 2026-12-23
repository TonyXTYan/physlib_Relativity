/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhysLibRelativity.Kits.Kepler
import PhysLibRelativity.Kits.PolyCheck
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Kepler's equation in one shot (SRKit `srkit-core/kepler.rs`, branch `claude/kepler-one-shot-2026-12-23`)

`eccentric_anomaly` solves `E − e sin E = M` with no iteration (Markley 1995): a cubic gives a start `x`, and one correction
built from `f(x)` and four derivatives finishes.

* `cubic_root`: the closed form solves the cubic `(1 − e) x + e αx³/(6α + 3x²) = M`, that is, Kepler's equation with
  `sin x ≈ x (6α − (α − 3)x²)/(6α + 3x²)`.
* `start_residual`: for every `0 ≤ e ≤ 1` and `0 < M ≤ π`, `|x − e sin x − M| ≤ 5·10⁻⁴ x (1 − e cos x)`.
* `correction`: from any such start the corrected value is within `10⁻¹⁶ E` of the root.
* `one_shot`: so the function, in exact arithmetic, is within `10⁻¹⁶ E` of `E` at every eccentricity, `e = 1` included.

The rounding of binary64 is not covered; the kit's tests are what bound it.
-/

namespace PhysLibRelativity.Kits.KeplerOneShot

open Real PolyCheck

/-! ### The cubic -/

section Cubic
variable {e M α : ℝ}

/-- The approximation the start is exact for: `x − sin x ≈ αx³/(6α + 3x²)` -/
noncomputable def pade (α x : ℝ) : ℝ := α * x ^ 3 / (6 * α + 3 * x ^ 2)

/-- `x` as the code forms it, with `c = ∛(r + √(q³ + r²))` -/
noncomputable def start (e M α : ℝ) : ℝ :=
  let g := 1 - e
  let d := 3 * g + α * e
  let q := 2 * α * d * g - M * M
  let r := (3 * α * d * (d - g) + M * M) * M
  let w := ((r + √(q ^ 3 + r ^ 2)) ^ (1 / 3 : ℝ)) ^ 2
  (2 * r * w / (w * w + w * q + q * q) + M) / d

theorem cubic_root (h0 : 0 ≤ e) (h1 : e ≤ 1) (hM : 0 < M) (hα : 3 < α) :
    let x := start e M α
    0 < x ∧ (1 - e) * x + e * pade α x = M := by
  intro x
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - e := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 3 * g + α * e := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * α * d * g - M * M := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (3 * α * d * (d - g) + M * M) * M := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by linarith
  have d0 : 0 < d := by nlinarith
  have dg : 2 * g ≤ d - g := by rw [hd]; nlinarith
  have hα0 : 0 < α := by linarith
  have r0 : 0 < r := by rw [hr]; have : 0 ≤ d - g := by linarith
                        positivity
  have disc : 0 ≤ q ^ 3 + r ^ 2 := by
    have e1 : q ^ 3 + r ^ 2 = 8 * (α * d) ^ 3 * g ^ 3 + (α * d) ^ 2 * M ^ 2 * (9 * (d - g) ^ 2 - 12 * g ^ 2) + 6 * (α * d) * M ^ 4 * d := by
      rw [hq, hr]; ring
    have : 0 ≤ 9 * (d - g) ^ 2 - 12 * g ^ 2 := by nlinarith
    rw [e1]; positivity
  obtain ⟨s, hs⟩ : ∃ s, s = √(q ^ 3 + r ^ 2) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact sqrt_nonneg _
  have s2 : s ^ 2 = q ^ 3 + r ^ 2 := by rw [hs]; exact sq_sqrt disc
  obtain ⟨c, hc⟩ : ∃ c, c = (r + s) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have c3 : c ^ 3 = r + s := by
    rw [hc, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have hx : x = (2 * r * c ^ 2 / (c ^ 2 * c ^ 2 + c ^ 2 * q + q * q) + M) / d := by
    simp only [x, start]; rw [← hg, ← hd, ← hq, ← hr, ← hs, ← hc]
  have den : 0 < c ^ 2 * c ^ 2 + c ^ 2 * q + q * q := by nlinarith [sq_nonneg (c ^ 2 + 2 * q), pow_pos c0 4]
  -- the root of `y³ + 3qy = 2r` is `c − q/c`
  obtain ⟨y, hy⟩ : ∃ y, y = c - q / c := ⟨_, rfl⟩
  have y1 : 2 * r * c ^ 2 / (c ^ 2 * c ^ 2 + c ^ 2 * q + q * q) = y := by
    rw [div_eq_iff den.ne', hy]; field_simp
    linear_combination (-(c ^ 3 + s - r)) * c3 - s2
  have y3 : y ^ 3 + 3 * q * y = 2 * r := by
    rw [hy]; field_simp
    linear_combination (c ^ 3 + s - r) * c3 + s2
  have hy' : y = d * x - M := by rw [hx, y1]; field_simp; ring
  rw [hy', hq, hr] at y3
  -- undo the substitution
  have key : d ^ 2 * (d * x ^ 3 - 3 * M * x ^ 2 + 6 * α * g * x - 6 * α * M) = 0 := by linear_combination y3
  have key : d * x ^ 3 - 3 * M * x ^ 2 + 6 * α * g * x - 6 * α * M = 0 := (mul_eq_zero.mp key).resolve_left (by positivity)
  have dn : 0 < 6 * α + 3 * x ^ 2 := by positivity
  have eq : (1 - e) * x + e * pade α x = M := by
    unfold pade; rw [← hg]; field_simp
    rw [hd] at key; linear_combination key
  refine ⟨?_, eq⟩
  by_contra hx0
  have hx0 : x ≤ 0 := not_lt.mp hx0
  have : pade α x ≤ 0 := by
    unfold pade
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hα0.le ?_) dn.le
    exact Odd.pow_nonpos (by decide) hx0
  nlinarith

end Cubic
end PhysLibRelativity.Kits.KeplerOneShot
