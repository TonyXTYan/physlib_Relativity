/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.LinearCombination

/-!
# Kerr and Kerr–Newman closed forms

GRKit `grkit-metric/kerr_newman.rs`, `kerr_schild.rs`, `grkit-render/shift.rs`; SRKit `srkit-gr/kerr.rs`.

Geometric units, signature `(−,+,+,+)`, mass `M`, spin `a`, charge `Q`, `s = sin θ`, `c = cos θ`,

    Σ = r² + a² c²,   Δ = r² − 2Mr + a² + Q²,   w = 2Mr − Q².

The metric itself is the starting point; that it solves Einstein's equations is not proved here.
-/

namespace PhysLibRelativity.Kits.Kerr

open Real

/-! ### The metric and its inverse -/

section Metric
variable {M a Q r s c E L p_r p_θ μ2 : ℝ}

/-- `delta` -/
def Del (M a Q r : ℝ) : ℝ := r * r - 2 * M * r + (a * a + Q * Q)
def Sig (a r c : ℝ) : ℝ := r * r + a * a * c * c
def wf (M Q r : ℝ) : ℝ := 2 * M * r - Q * Q

noncomputable def gtt (M a Q r c : ℝ) : ℝ := -(1 - wf M Q r / Sig a r c)
noncomputable def gtp (M a Q r s c : ℝ) : ℝ := -(a * wf M Q r * (s * s) / Sig a r c)
noncomputable def gpp (M a Q r s c : ℝ) : ℝ :=
  (r * r + a * a + a * a * wf M Q r * (s * s) / Sig a r c) * (s * s)

/-- `horizons`: `r₊ = M + √(M² − a² − Q²)` and `r₋ = (a² + Q²)/r₊` are the two roots of `Δ`. -/
theorem horizons {R : ℝ} (hR : R ^ 2 = M * M - a * a - Q * Q) (hp : M + R ≠ 0) (r : ℝ) :
    Del M a Q r = (r - (M + R)) * (r - (a * a + Q * Q) / (M + R)) := by
  have h : (a * a + Q * Q) / (M + R) = M - R := by rw [div_eq_iff hp]; linear_combination hR
  rw [h, Del]; linear_combination hR

/-- `ergosurface`: `g_tt = 0` at `r = M + √(M² − Q² − a² cos² θ)`. -/
theorem ergosurface {R : ℝ} (hR : R ^ 2 = M * M - Q * Q - a * a * c * c) (hS : Sig a (M + R) c ≠ 0) :
    gtt M a Q (M + R) c = 0 := by
  rw [gtt, neg_eq_zero, sub_eq_zero, eq_comm, div_eq_one_iff_eq hS, wf, Sig]; linear_combination -hR

/-- `inverse_components`: the closed form is the inverse of the `(t, φ)` block. (The other two entries are
reciprocals.) -/
theorem inverse (hs : s ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) (hS : Sig a r c ≠ 0) (hD : Del M a Q r ≠ 0) :
    let ra := r * r + a * a
    let sd := Sig a r c * Del M a Q r
    let tt := -(ra * ra - a * a * Del M a Q r * (s * s)) / sd
    let tp := -(a * wf M Q r) / sd
    let pp := (Del M a Q r - a * a * (s * s)) / (sd * (s * s))
    gtt M a Q r c * tt + gtp M a Q r s c * tp = 1 ∧ gtt M a Q r c * tp + gtp M a Q r s c * pp = 0 ∧
      gtp M a Q r s c * tt + gpp M a Q r s c * tp = 0 ∧ gtp M a Q r s c * tp + gpp M a Q r s c * pp = 1 := by
  have hc : c * c = 1 - s * s := by linear_combination hsc
  simp only [gtt, gtp, gpp]
  have e1 : Sig a r c = r * r + a * a * (1 - s * s) := by rw [Sig, mul_assoc, hc]
  have e2 : wf M Q r = r * r + a * a - Del M a Q r := by rw [wf, Del]; ring
  rw [e2]
  generalize Del M a Q r = D at *
  generalize hSg : Sig a r c = S at *
  have e3 : S = r * r + a * a - a * a * (s * s) := by rw [e1]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> rw [e3] <;> ring

/-- **The Hamiltonian separates**: `Σ g^{μν} p_μ p_ν` is a function of `(r, p_r)` plus one of `(θ, p_θ)`. -/
theorem separation (hs : s ≠ 0) (_hsc : s ^ 2 + c ^ 2 = 1) (hS : Sig a r c ≠ 0) (hD : Del M a Q r ≠ 0) :
    let ra := r * r + a * a
    let sd := Sig a r c * Del M a Q r
    let tt := -(ra * ra - a * a * Del M a Q r * (s * s)) / sd
    let tp := -(a * wf M Q r) / sd
    let pp := (Del M a Q r - a * a * (s * s)) / (sd * (s * s))
    let P := E * (r * r + a * a) - a * L
    Sig a r c * (tt * E ^ 2 + 2 * tp * (-E * L) + pp * L ^ 2 + Del M a Q r / Sig a r c * p_r ^ 2 +
        1 / Sig a r c * p_θ ^ 2) =
      (Del M a Q r * p_r ^ 2 - P ^ 2 / Del M a Q r) + (p_θ ^ 2 + (a * E * s - L / s) ^ 2) := by
  have e2 : wf M Q r = r * r + a * a - Del M a Q r := by rw [wf, Del]; ring
  simp only [e2]
  generalize Del M a Q r = D at *
  generalize Sig a r c = S at *
  field_simp; ring

/-- `carter`, `radial_potential`, `polar_potential`: with `𝒬 = p_θ² + c² (a² (μ² − E²) + L²/s²)`, a body of
mass² `μ²` has `(Δ p_r)² = R(r)` and `p_θ² = Θ(θ)`. (`Δ p_r = dr/dλ` and `p_θ = dθ/dλ` in Mino time.) -/
theorem potentials (hs : s ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) (hD : Del M a Q r ≠ 0)
    (hH : (Del M a Q r * p_r ^ 2 - (E * (r * r + a * a) - a * L) ^ 2 / Del M a Q r) +
      (p_θ ^ 2 + (a * E * s - L / s) ^ 2) = -μ2 * Sig a r c) :
    let C := p_θ ^ 2 + c * c * (a * a * (μ2 - E * E) + L * L / (s * s))
    let P := E * (r * r + a * a) - a * L
    (Del M a Q r * p_r) ^ 2 = P * P - Del M a Q r * (μ2 * r * r + ((L - a * E) * (L - a * E) + C)) ∧
      p_θ ^ 2 = C - c * c * (a * a * (μ2 - E * E) + L * L / (s * s)) := by
  intro C P
  refine ⟨?_, by simp only [C]; ring⟩
  have hc : c * c = 1 - s * s := by linear_combination hsc
  rw [Sig, show a * a * c * c = a * a * (c * c) by ring, hc] at hH
  simp only [C, P, hc]
  generalize Del M a Q r = D at *
  field_simp at hH ⊢
  linear_combination hH

/-- `mino_rhs`: `Σ ṫ` and `Σ φ̇` in the code's form. -/
theorem mino_t_phi (hs : s ≠ 0) (_hsc : s ^ 2 + c ^ 2 = 1) (hS : Sig a r c ≠ 0) (hD : Del M a Q r ≠ 0) :
    let ra := r * r + a * a
    let sd := Sig a r c * Del M a Q r
    let tt := -(ra * ra - a * a * Del M a Q r * (s * s)) / sd
    let tp := -(a * wf M Q r) / sd
    let pp := (Del M a Q r - a * a * (s * s)) / (sd * (s * s))
    let P := E * (r * r + a * a) - a * L
    Sig a r c * (tt * -E + tp * L) = ra * P / Del M a Q r - a * (a * E * (s * s) - L) ∧
      Sig a r c * (tp * -E + pp * L) = a * P / Del M a Q r - (a * E - L / (s * s)) := by
  have e2 : wf M Q r = r * r + a * a - Del M a Q r := by rw [wf, Del]; ring
  simp only [e2]
  generalize Del M a Q r = D at *
  generalize Sig a r c = S at *
  constructor <;> field_simp <;> ring

end Metric

/-! ### Carter's constant is conserved -/

/-- Twice the Hamiltonian at fixed `r, p_r`: `H = (N_r + p_θ² + (aE sin θ − L/sin θ)²)/Σ`. -/
noncomputable def ham2 (Nr a r E L θ p : ℝ) : ℝ :=
  (Nr + (p ^ 2 + (a * E * sin θ - L / sin θ) ^ 2)) / Sig a r (cos θ)

/-- What Hamilton's equation for `p_θ` needs: `∂(2H)/∂θ` where `2H = −μ²`. -/
theorem ham2_deriv_theta {Nr a r E L θ p μ2 : ℝ} (hs : sin θ ≠ 0) (hS : Sig a r (cos θ) ≠ 0)
    (hH : ham2 Nr a r E L θ p = -μ2) :
    HasDerivAt (fun θ => ham2 Nr a r E L θ p)
      ((2 * (a * E * sin θ - L / sin θ) * (a * E * cos θ + L * cos θ / sin θ ^ 2) +
        μ2 * -(2 * a * a * cos θ * sin θ)) / Sig a r (cos θ)) θ := by
  have h1 : HasDerivAt (fun θ => a * E * sin θ - L / sin θ) (a * E * cos θ + L * cos θ / sin θ ^ 2) θ :=
    (((hasDerivAt_sin θ).const_mul (a * E)).sub ((hasDerivAt_const θ L).div (hasDerivAt_sin θ) hs)).congr_deriv
      (by field_simp; ring)
  have h2 : HasDerivAt (fun θ => Sig a r (cos θ)) (-(2 * a * a * cos θ * sin θ)) θ := by
    have := (((hasDerivAt_cos θ).const_mul (a * a)).mul (hasDerivAt_cos θ)).const_add (r * r)
    exact this.congr_deriv (by ring)
  refine ((((h1.fun_pow 2).const_add (p ^ 2)).const_add Nr).div h2 hS).congr_deriv ?_
  rw [ham2, div_eq_iff hS] at hH
  rw [hH]; push_cast; field_simp; ring

/-- **Carter's constant is conserved**: along Hamilton's equations `Σ θ̇ = p_θ`, `ṗ_θ = −½ ∂(2H)/∂θ`, with `E`, `L`
and `μ²` fixed. `r` may move in any way that keeps `2H = −μ²`. -/
theorem carter_conserved {a E L μ2 S : ℝ} {θ p : ℝ → ℝ} {l : ℝ} (hs : sin (θ l) ≠ 0) (hS : S ≠ 0)
    (hθ : HasDerivAt θ (p l / S) l)
    (hp : HasDerivAt p (-(1 / 2) * ((2 * (a * E * sin (θ l) - L / sin (θ l)) *
      (a * E * cos (θ l) + L * cos (θ l) / sin (θ l) ^ 2) +
        μ2 * -(2 * a * a * cos (θ l) * sin (θ l))) / S)) l) :
    HasDerivAt (fun l => p l ^ 2 + cos (θ l) * cos (θ l) *
      (a * a * (μ2 - E * E) + L * L / (sin (θ l) * sin (θ l)))) 0 l := by
  have hss := hθ.sin.mul hθ.sin
  refine ((hp.fun_pow 2).add ((hθ.cos.mul hθ.cos).mul
    (((hasDerivAt_const l (L * L)).div hss (mul_ne_zero hs hs)).const_add (a * a * (μ2 - E * E))))).congr_deriv ?_
  have h := sin_sq_add_cos_sq (θ l)
  simp only [Pi.mul_apply, Pi.div_apply]
  push_cast
  field_simp
  generalize sin (θ l) = s at *
  generalize cos (θ l) = c at *
  linear_combination (-2 * c * p l * L ^ 2) * h

/-! ### Equatorial circular orbits, `M = 1`

Written with `x = √r`, as in Bardeen, Press & Teukolsky (1972). `a > 0` is prograde, `a < 0` retrograde. -/

section Circular
variable {a x : ℝ}

/-- `D = x³ − 3x + 2a`, zero on the photon orbit. -/
def bpt (a x : ℝ) : ℝ := x ^ 3 - 3 * x + 2 * a

/-- `omega`, `keplerian`, `circular_orbit_angular_velocity`: `Ω = 1/(r^{3/2} + a)` solves the radial geodesic
equation `g'_tt + 2Ω g'_tφ + Ω² g'_φφ = 0` on the equator, and is the prograde root of it. -/
theorem kepler_omega (hx : x ≠ 0) (h : x ^ 3 + a ≠ 0) :
    let r := x ^ 2
    let W := 1 / (x ^ 3 + a);
    -(2 / r ^ 2) + 2 * W * (2 * a / r ^ 2) + W ^ 2 * (2 * r - 2 * a ^ 2 / r ^ 2) = 0 := by
  intro r W; simp only [r, W]; field_simp; ring

/-- The derivatives used there are those of the equatorial metric. -/
theorem equator_deriv {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => -(1 - 2 / r)) (-(2 / r ^ 2)) r ∧
      HasDerivAt (fun r => -(2 * a / r)) (2 * a / r ^ 2) r ∧
      HasDerivAt (fun r => r ^ 2 + a ^ 2 + 2 * a ^ 2 / r) (2 * r - 2 * a ^ 2 / r ^ 2) r := by
  refine ⟨?_, ?_, ?_⟩
  · exact (((hasDerivAt_const r (2 : ℝ)).div (hasDerivAt_id' r) hr).const_sub 1).neg.congr_deriv
      (by field_simp; ring)
  · exact ((hasDerivAt_const r (2 * a)).div (hasDerivAt_id' r) hr).neg.congr_deriv (by field_simp; ring)
  · exact (((hasDerivAt_pow 2 r).add_const (a ^ 2)).add
      ((hasDerivAt_const r (2 * a ^ 2)).div (hasDerivAt_id' r) hr)).congr_deriv (by push_cast; field_simp; ring)

/-- **`circular_orbit_dt_dtau`, `keplerian`, `norm_n`**: `u^t = (x³ + a)/(x^{3/2} √D)` makes the orbit's
four-velocity a unit vector. `(u^t)²` is written out; it exists only for `D > 0`, outside the photon orbit. -/
theorem kepler_norm (hx : x ≠ 0) (h : x ^ 3 + a ≠ 0) (hD : bpt a x ≠ 0) :
    let r := x ^ 2
    let W := 1 / (x ^ 3 + a)
    (x ^ 3 + a) ^ 2 / (x ^ 3 * bpt a x) *
      (-(1 - 2 / r) + 2 * W * -(2 * a / r) + W ^ 2 * (r ^ 2 + a ^ 2 + 2 * a ^ 2 / r)) = -1 := by
  intro r W; simp only [r, W]
  have : bpt a x = x ^ 3 - 3 * x + 2 * a := rfl
  field_simp; rw [this]; ring

/-- `energy_momentum`, `circular_energy_kerr`, `circular_orbit_specific_energy`, `…_angular_momentum`: `E = −u_t` and
`L = u_φ` are Bardeen, Press & Teukolsky's `(x³ − 2x + a)/(x^{3/2} √D)` and `(x⁴ − 2ax + a²)/(x^{3/2} √D)`.
`N` stands for the common `1/(x^{3/2} √D)`. -/
theorem kepler_E_L (hx : x ≠ 0) (h : x ^ 3 + a ≠ 0) (N : ℝ) :
    let r := x ^ 2
    let W := 1 / (x ^ 3 + a)
    let ut := (x ^ 3 + a) * N;
    -(-(1 - 2 / r) + -(2 * a / r) * W) * ut = (x ^ 3 - 2 * x + a) * N ∧
      (-(2 * a / r) + (r ^ 2 + a ^ 2 + 2 * a ^ 2 / r) * W) * ut = (x ^ 4 - 2 * a * x + a ^ 2) * N := by
  intro r W ut; simp only [r, W, ut]; constructor <;> field_simp <;> ring

/-- The SRKit forms in `w = 1/x` are the same functions. -/
theorem srkit_forms (hx : x ≠ 0) :
    let w := 1 / x
    1 + a * w ^ 3 = (x ^ 3 + a) / x ^ 3 ∧ 1 - 3 * w ^ 2 + 2 * a * w ^ 3 = bpt a x / x ^ 3 ∧
      1 - 2 * w ^ 2 + a * w ^ 3 = (x ^ 3 - 2 * x + a) / x ^ 3 ∧
      1 - 2 * a * w ^ 3 + a * a * w ^ 2 * w ^ 2 = (x ^ 4 - 2 * a * x + a ^ 2) / x ^ 4 := by
  intro w; simp only [w, bpt]; refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- **`photon_orbit_kerr`, `photon_orbit_radius`**: `r = 2(1 + cos(⅔ arccos(−a)))` is a zero of `D`, that is of
`r² − 3r ± 2a√r`. -/
theorem photon_orbit (h1 : -1 ≤ a) (h2 : a ≤ 1) :
    let x := 2 * cos (1 / 3 * arccos (-a))
    2 * (1 + cos (2 / 3 * arccos (-a))) = x ^ 2 ∧ bpt a x = 0 ∧ 0 < x := by
  intro x
  set y := 1 / 3 * arccos (-a) with hy
  have h3 : cos (3 * y) = -a := by
    rw [show 3 * y = arccos (-a) by simp only [hy]; ring, cos_arccos (by linarith) (by linarith)]
  have hrange : arccos (-a) ≤ π := arccos_le_pi _
  have h0 := arccos_nonneg (-a)
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2 / 3 * arccos (-a) = 2 * y by simp only [hy]; ring, cos_two_mul]; simp only [x]; ring
  · rw [cos_three_mul] at h3; simp only [bpt, x]; linear_combination 2 * h3
  · have := pi_pos
    exact mul_pos two_pos (cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- `photon_orbit_residual` for a charged hole: `r² − 3Mr + 2Q² ± 2a√(Mr − Q²) = 0` is where a circular orbit has
zero norm. `y = √(Mr − Q²)`, and `Ω = y/(r² + a y)` is its angular velocity. -/
theorem photon_residual {M Q r y : ℝ} (hr : r ≠ 0) (hy : y ^ 2 = M * r - Q ^ 2) (h : r ^ 2 + a * y ≠ 0) :
    let w := 2 * M * r - Q ^ 2
    let W := y / (r ^ 2 + a * y)
    (-(1 - w / r ^ 2) + 2 * W * -(a * w / r ^ 2) + W ^ 2 * (r ^ 2 + a ^ 2 + a ^ 2 * w / r ^ 2)) *
        (r ^ 2 + a * y) ^ 2 = -(r ^ 2 * (r ^ 2 - 3 * M * r + 2 * Q ^ 2 + 2 * a * y)) := by
  intro w W
  have e : ∀ A B C : ℝ, (A + 2 * W * B + W ^ 2 * C) * (r ^ 2 + a * y) ^ 2 =
      A * (r ^ 2 + a * y) ^ 2 + 2 * y * B * (r ^ 2 + a * y) + y ^ 2 * C := by
    intro A B C; simp only [W]; generalize r ^ 2 + a * y = k at *; field_simp
  rw [e]; simp only [w]
  have hM : M * r = y ^ 2 + Q ^ 2 := by linarith
  rw [show 2 * M * r - Q ^ 2 = 2 * y ^ 2 + Q ^ 2 by linarith, show 3 * M * r = 3 * y ^ 2 + 3 * Q ^ 2 by linarith]
  field_simp; ring

/-- `marginally_bound_radius`: at `r = 2 − a + 2√(1 − a)` the energy is the rest energy, `E² = 1`. -/
theorem marginally_bound {b : ℝ} (ha : a = 1 - b ^ 2) :
    2 - a + 2 * b = (1 + b) ^ 2 ∧
      ((1 + b) ^ 3 - 2 * (1 + b) + a) ^ 2 = (1 + b) ^ 3 * bpt a (1 + b) := by
  subst ha; simp only [bpt]; constructor <;> ring

/-! ### The innermost stable circular orbit -/

/-- The energy falls and then rises with radius, and its rate vanishes where `x⁴ − 6x² + 8ax − 3a² = 0`:
the ISCO condition, from `E² = (x³ − 2x + a)²/(x³ D)`. -/
theorem isco_condition (hx : x ≠ 0) (hD : bpt a x ≠ 0) :
    HasDerivAt (fun x => (x ^ 3 - 2 * x + a) ^ 2 / (x ^ 3 * bpt a x))
      (2 * (x ^ 3 - 2 * x + a) * (x ^ 4 - 6 * x ^ 2 + 8 * a * x - 3 * a ^ 2) / (x ^ 4 * bpt a x ^ 2)) x := by
  have h1 : HasDerivAt (fun x => x ^ 3 - 2 * x + a) (3 * x ^ 2 - 2) x := by
    have := ((hasDerivAt_pow 3 x).sub ((hasDerivAt_id' x).const_mul 2)).add_const a
    exact this.congr_deriv (by push_cast; ring)
  have h2 : HasDerivAt (bpt a) (3 * x ^ 2 - 3) x := by
    have := ((hasDerivAt_pow 3 x).sub ((hasDerivAt_id' x).const_mul 3)).add_const (2 * a)
    exact this.congr_deriv (by push_cast; ring)
  have h3 := (h1.fun_pow 2).div ((hasDerivAt_pow 3 x).mul h2) (mul_ne_zero (pow_ne_zero 3 hx) hD)
  refine h3.congr_deriv ?_
  simp only [Pi.mul_apply]
  have hb : bpt a x = x ^ 3 - 3 * x + 2 * a := rfl
  push_cast
  field_simp
  rw [hb]; ring

/-- `isco_kerr`, `isco`, `isco_radius`, first step: `Z₁ = 1 + p q (p + q)` with `p³ = 1 + a`, `q³ = 1 − a` solves
`(Z₁ − 1)³ = (1 − a²)(3Z₁ − 1)`, and lies in `[1, 3]`. -/
theorem isco_Z1 {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hp : p ^ 3 = 1 + a) (hq : q ^ 3 = 1 - a) :
    let Z := 1 + p * q * (p + q)
    (Z - 1) ^ 3 = (1 - a ^ 2) * (3 * Z - 1) ∧ 1 ≤ Z ∧ Z ≤ 3 := by
  intro Z
  have h1 : (Z - 1) ^ 3 = (1 - a ^ 2) * (3 * Z - 1) := by
    simp only [Z]
    have e : 1 - a ^ 2 = p ^ 3 * q ^ 3 := by rw [hp, hq]; ring
    rw [e]; linear_combination (p ^ 3 * q ^ 3) * hp + (p ^ 3 * q ^ 3) * hq
  have h2 : 1 ≤ Z := by simp only [Z]; have : 0 ≤ p * q * (p + q) := by positivity
                        linarith
  refine ⟨h1, h2, ?_⟩
  by_contra hc
  push Not at hc
  -- Z²(Z − 3) = −a² (3Z − 1)
  have h3 : Z ^ 2 * (Z - 3) = -(a ^ 2 * (3 * Z - 1)) := by linear_combination h1
  have h4 : 0 < Z ^ 2 * (Z - 3) := mul_pos (by positivity) (by linarith)
  have h5 : 0 ≤ a ^ 2 * (3 * Z - 1) := mul_nonneg (sq_nonneg a) (by linarith)
  linarith

/-- **The ISCO closed form**, `r = 3 + Z₂ ∓ √((3 − Z₁)(3 + Z₁ + 2Z₂))`, `Z₂ = √(3a² + Z₁²)`, solves the ISCO
condition squared, for both signs of the root `W`. -/
theorem isco_sq {Z Y W : ℝ} (hZ : (Z - 1) ^ 3 = (1 - a ^ 2) * (3 * Z - 1)) (hY : Y ^ 2 = 3 * a ^ 2 + Z ^ 2)
    (hW : W ^ 2 = (3 - Z) * (3 + Z + 2 * Y)) :
    let r := 3 + Y - W
    (r ^ 2 - 6 * r - 3 * a ^ 2) ^ 2 = 64 * a ^ 2 * r := by
  intro r; simp only [r]
  linear_combination (W ^ 2 - 4 * W * Y + 6 * Y ^ 2 - 2 * Y * Z + 6 * Y - Z ^ 2 - 6 * a ^ 2 - 9) * hW +
    (-4 * W * Y + 8 * W * Z - 24 * W + Y ^ 2 - 12 * Y * Z + 36 * Y - Z ^ 2 - 24 * Z - 3 * a ^ 2 + 72) * hY +
    (8 * W - 8 * Y - 24) * hZ

/-- The inner root is at most 6 and the outer at least 6. -/
theorem isco_side {Z Y W : ℝ} (hZ : (Z - 1) ^ 3 = (1 - a ^ 2) * (3 * Z - 1)) (h1 : 1 ≤ Z)
    (hY : Y ^ 2 = 3 * a ^ 2 + Z ^ 2) (hY0 : 0 ≤ Y)
    (hW : W ^ 2 = (3 - Z) * (3 + Z + 2 * Y)) (hW0 : 0 ≤ W) : 3 + Y - W ≤ 6 ∧ 6 ≤ 3 + Y + W := by
  -- Y² (3Z − 1) = 8 Z²; with t = Y/Z the claim (Y + Z)² ≤ 12 Y is (t − 1)(8 + 24t + 33t² − t³) ≥ 0
  have e1 : Y ^ 2 * (3 * Z - 1) = 8 * Z ^ 2 := by linear_combination (3 * Z - 1) * hY + 3 * hZ
  have hZ0 : 0 < Z := by linarith
  have hYZ : Z ≤ Y := by nlinarith [sq_nonneg a]
  have hY2 : Y ≤ 2 * Z := by nlinarith
  have key : (Y + Z) ^ 2 ≤ 12 * Y := by
    set t := Y / Z with ht
    have hYt : Y = t * Z := by simp only [ht]; field_simp
    have t1 : 1 ≤ t := by rw [ht, le_div_iff₀ hZ0]; linarith
    have t2 : t ≤ 2 := by rw [ht, div_le_iff₀ hZ0]; linarith
    have e2 : t ^ 2 * (3 * Z - 1) = 8 := by
      have : Z ^ 2 * (t ^ 2 * (3 * Z - 1)) = Z ^ 2 * 8 := by rw [hYt] at e1; linear_combination e1
      exact mul_left_cancel₀ (by positivity) this
    have e3 : Z * (1 + t) ^ 2 ≤ 12 * t := by
      have : t ^ 2 * (Z * (1 + t) ^ 2) ≤ t ^ 2 * (12 * t) := by
        have h5 : t ^ 2 * Z = (8 + t ^ 2) / 3 := by linarith
        have h6 : 0 ≤ (t - 1) * (8 + 24 * t + 33 * t ^ 2 - t ^ 3) :=
          mul_nonneg (by linarith) (by nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 2 - t)])
        calc _ = (8 + t ^ 2) / 3 * (1 + t) ^ 2 := by rw [← h5]; ring
          _ ≤ _ := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    have : (Y + Z) ^ 2 = Z * (Z * (1 + t) ^ 2) := by rw [hYt]; ring
    rw [this, hYt]
    have := mul_le_mul_of_nonneg_left e3 hZ0.le
    linarith
  have h5 : (Y - 3) ^ 2 ≤ W ^ 2 := by rw [hW]; nlinarith
  have := abs_le.mp (abs_le_of_sq_le_sq h5 hW0)
  constructor <;> linarith [this.1, this.2]

/-- **So the kit's radii are the ISCOs**, sign and all: with `x = √r`, `x⁴ − 6x² + 8ax − 3a² = 0` for the inner root
at `a ≥ 0` and the same with `−a` for the outer. -/
theorem isco_eq {Z Y W : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hZ : (Z - 1) ^ 3 = (1 - a ^ 2) * (3 * Z - 1))
    (h1 : 1 ≤ Z) (_h3 : Z ≤ 3) (hY : Y ^ 2 = 3 * a ^ 2 + Z ^ 2) (hY0 : 0 ≤ Y)
    (hW : W ^ 2 = (3 - Z) * (3 + Z + 2 * Y)) (hW0 : 0 ≤ W) :
    (∀ x, 0 ≤ x → x ^ 2 = 3 + Y - W → x ^ 4 - 6 * x ^ 2 + 8 * a * x - 3 * a ^ 2 = 0) ∧
      ∀ x, 0 ≤ x → x ^ 2 = 3 + Y + W → x ^ 4 - 6 * x ^ 2 - 8 * a * x - 3 * a ^ 2 = 0 := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  obtain ⟨s1, s2⟩ := isco_side hZ h1 hY hY0 hW hW0
  constructor
  · intro x hx hr
    have h := isco_sq hZ hY hW
    simp only at h
    rw [← hr] at h s1
    have hf : (x ^ 4 - 6 * x ^ 2 - 3 * a ^ 2 + 8 * a * x) * (x ^ 4 - 6 * x ^ 2 - 3 * a ^ 2 - 8 * a * x) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hf with h' | h'
    · linarith
    · -- both sides vanish: x² (x² − 6) = 3a² + 8ax with x² ≤ 6
      have h4 : x ^ 2 * (x ^ 2 - 6) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by linarith)
      have h5 : 0 ≤ a * x := mul_nonneg ha0 hx
      nlinarith [sq_nonneg a]
  · intro x hx hr
    have h := isco_sq (W := -W) hZ hY (by rw [neg_sq]; exact hW)
    simp only [sub_neg_eq_add] at h
    rw [← hr] at h s2
    have hf : (x ^ 4 - 6 * x ^ 2 - 3 * a ^ 2 + 8 * a * x) * (x ^ 4 - 6 * x ^ 2 - 3 * a ^ 2 - 8 * a * x) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hf with h' | h'
    · have h4 : 0 ≤ x ^ 2 * (x ^ 2 - 6) := mul_nonneg (sq_nonneg x) (by linarith)
      have h6 : 1 ≤ x := by nlinarith
      have h7 : a * a ≤ a * x := mul_le_mul_of_nonneg_left (by linarith) ha0
      nlinarith
    · linarith

/-- `isco_specific_energy`, `accretion_efficiency`, `isco_specific_angular_momentum`, `isco_dt_dtau`: with
`t = √(3r − 2)`, on the ISCO `a = x (4 − t)/3`, and there `E² = 1 − 2/(3r)`,
`L = (2/3√3)(1 + 2t)` and `u^t = E (t² − t + 6)/(t (t − 1))`. The last two are stated through
`L² D x³` and `u^t/E`. -/
theorem isco_values {t : ℝ} (ht : t ^ 2 = 3 * x ^ 2 - 2) (ha : a = x * (4 - t) / 3) (_hx : 0 < x) (_ht1 : 1 < t) :
    x ^ 4 - 6 * x ^ 2 + 8 * a * x - 3 * a ^ 2 = 0 ∧
      (x ^ 3 - 2 * x + a) ^ 2 * (3 * x ^ 2) = (3 * x ^ 2 - 2) * (x ^ 3 * bpt a x) ∧
      27 * (x ^ 4 - 2 * a * x + a ^ 2) ^ 2 = 4 * (1 + 2 * t) ^ 2 * (x ^ 3 * bpt a x) ∧
      (x ^ 3 + a) * (t * (t - 1)) = (x ^ 3 - 2 * x + a) * (t ^ 2 - t + 6) := by
  have hx2 : x ^ 2 = (t ^ 2 + 2) / 3 := by linarith
  have e3 : x ^ 3 = x * ((t ^ 2 + 2) / 3) := by rw [← hx2]; ring
  have e4 : x ^ 4 = ((t ^ 2 + 2) / 3) ^ 2 := by rw [← hx2]; ring
  subst ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (x ^ 2 + (t ^ 2 + 2) / 3 - 6 + 8 * (4 - t) / 3 - (4 - t) ^ 2 / 3) * hx2
  · have n1 : x ^ 3 - 2 * x + x * (4 - t) / 3 = x * ((t ^ 2 - t) / 3) := by rw [e3]; ring
    have n2 : bpt (x * (4 - t) / 3) x = x * ((t ^ 2 - 2 * t + 1) / 3) := by rw [bpt, e3]; ring
    rw [n1, n2, ← ht]; ring
  · simp only [bpt]
    have : x ^ 4 - 2 * (x * (4 - t) / 3) * x + (x * (4 - t) / 3) ^ 2 =
        x ^ 2 * (x ^ 2 - 2 * (4 - t) / 3 + (4 - t) ^ 2 / 9) := by ring
    rw [this, e3, show x * ((t ^ 2 + 2) / 3) * (x * ((t ^ 2 + 2) / 3) - 3 * x + 2 * (x * (4 - t) / 3)) =
      x ^ 2 * ((t ^ 2 + 2) / 3 * ((t ^ 2 + 2) / 3 - 3 + 2 * (4 - t) / 3)) by ring, hx2]
    ring
  · rw [e3]; ring

end Circular

/-! ### Spherical photon orbits and the shadow -/

/-- `spherical_photon_constants`: `ξ = (r² + a² − 4rΔ/Δ')/a` and `K = η + (ξ − a)² = 16r²Δ/Δ'²` make `R` and `R'`
vanish together, for any charge. -/
theorem spherical_photon {M Q a r : ℝ} (ha : a ≠ 0) (hd : 2 * r - 2 * M ≠ 0) :
    let D := Del M a Q r
    let D' := 2 * r - 2 * M
    let ξ := (r * r + a * a - 4 * r * D / D') / a
    let K := 16 * r * r * D / (D' * D')
    let P := r * r + a * a - a * ξ
    P * P - D * K = 0 ∧ 2 * P * (2 * r) - D' * K = 0 := by
  intro D D' ξ K P
  have hP : P = 4 * r * D / D' := by simp only [P, ξ]; field_simp; ring
  rw [hP]; simp only [K]
  have : D' ≠ 0 := hd
  constructor <;> field_simp <;> ring

/-- For Kerr these are Bardeen's formulas. -/
theorem bardeen_xi_eta {M a r : ℝ} (ha : a ≠ 0) (hd : r - M ≠ 0) :
    let D := Del M a 0 r
    let D' := 2 * r - 2 * M
    let ξ := (r * r + a * a - 4 * r * D / D') / a
    let K := 16 * r * r * D / (D' * D')
    ξ = (r ^ 2 * (3 * M - r) - a ^ 2 * (r + M)) / (a * (r - M)) ∧
      K - (ξ - a) * (ξ - a) = r ^ 3 * (4 * a ^ 2 * M - r * (r - 3 * M) ^ 2) / (a ^ 2 * (r - M) ^ 2) := by
  intro D D' ξ K
  have hd' : D' = 2 * (r - M) := by simp only [D']; ring
  simp only [ξ, K, D, Del, hd']
  constructor <;> field_simp <;> ring

/-- `shadow_point`: `β² = p_θ²` at the observer, `Θ(θ_o)/E²` for light. -/
theorem shadow_beta {a ξ η s c : ℝ} (hs : s ≠ 0) :
    η + a * a * c * c - ξ * ξ * c * c / (s * s) = η - c * c * (a * a * (0 - 1) + ξ * ξ / (s * s)) := by
  field_simp; ring

/-! ### Observers around the hole (`shift.rs`) -/

section Observers
variable {M a Q r s c : ℝ}

/-- `A = (r² + a²)² − a² Δ s²` -/
def bigA (M a Q r s : ℝ) : ℝ := (r * r + a * a) * (r * r + a * a) - a * a * Del M a Q r * s * s

/-- **`KerrPoint::new`, `Stationary::at`**: for an observer turning at `Ω`, `u·u/(u^t)²` is `−(α² − ϖ²(Ω − ω)²)` with
the lapse `α² = ΣΔ/A`, the dragging `ω = a w/A` and `ϖ² = A s²/Σ`. -/
theorem stationary_norm (hsc : s ^ 2 + c ^ 2 = 1) (hS : Sig a r c ≠ 0) (hA : bigA M a Q r s ≠ 0) (W : ℝ) :
    gtt M a Q r c + 2 * W * gtp M a Q r s c + W ^ 2 * gpp M a Q r s c =
      -(Sig a r c * Del M a Q r / bigA M a Q r s -
        bigA M a Q r s * s ^ 2 / Sig a r c * (W - a * wf M Q r / bigA M a Q r s) ^ 2) := by
  have hc : c * c = 1 - s * s := by linear_combination hsc
  have e1 : Sig a r c = r * r + a * a - a * a * (s * s) := by rw [Sig, mul_assoc, hc]; ring
  have e2 : wf M Q r = r * r + a * a - Del M a Q r := by rw [wf, Del]; ring
  simp only [gtt, gtp, gpp]
  have eA : bigA M a Q r s = (r * r + a * a) * (r * r + a * a) - a * a * Del M a Q r * s * s := rfl
  rw [e2]
  generalize Del M a Q r = D at *
  generalize bigA M a Q r s = A at *
  generalize Sig a r c = S at *
  field_simp
  rw [eA, e1]; ring

/-- `zamo`: at `Ω = ω` the norm is `−α²`, for any `r` outside the horizon, the ergosphere included, and the
angular momentum `g_tφ + Ω g_φφ` is zero. -/
theorem zamo_L (hsc : s ^ 2 + c ^ 2 = 1) (hS : Sig a r c ≠ 0) (hA : bigA M a Q r s ≠ 0) :
    gtp M a Q r s c + a * wf M Q r / bigA M a Q r s * gpp M a Q r s c = 0 := by
  have hc : c * c = 1 - s * s := by linear_combination hsc
  have e1 : Sig a r c = r * r + a * a - a * a * (s * s) := by rw [Sig, mul_assoc, hc]; ring
  have e2 : wf M Q r = r * r + a * a - Del M a Q r := by rw [wf, Del]; ring
  simp only [gtp, gpp]
  have eA : bigA M a Q r s = (r * r + a * a) * (r * r + a * a) - a * a * Del M a Q r * s * s := rfl
  rw [e2]
  generalize Del M a Q r = D at *
  generalize bigA M a Q r s = A at *
  generalize Sig a r c = S at *
  field_simp
  rw [eA, e1]; ring

/-- `energy_per_e`, `g_stationary`: the frequency an observer `u = u^t (1, 0, 0, Ω)` measures. -/
theorem frequency (ut W E L : ℝ) (hE : E ≠ 0) :
    -(ut * -E + ut * W * L) = E * (ut * (1 - W * (L / E))) := by field_simp; ring

/-- `v_zamo`: the observer's norm is `−α²(1 − v²)`, `v = ϖ(Ω − ω)/α`. -/
theorem v_zamo {α ϖ ω W : ℝ} (hα : α ≠ 0) :
    α ^ 2 - ϖ ^ 2 * (W - ω) ^ 2 = α ^ 2 * (1 - (ϖ * (W - ω) / α) ^ 2) := by field_simp

/-- `horizon_angular_velocity`, `irreducible_mass`: on the horizon `Δ = 0` the dragging is `a/(r₊² + a²)`, and for
Kerr `r₊² + a² = 2M r₊ = 4 M_irr²`. -/
theorem horizon_values {R : ℝ} (hR : R ^ 2 = M * M - a * a) (h : (M + R) * (M + R) + a * a ≠ 0) :
    a * wf M 0 (M + R) / bigA M a 0 (M + R) s = a / ((M + R) * (M + R) + a * a) ∧
      (M + R) * (M + R) + a * a = 2 * M * (M + R) := by
  have hD : Del M a 0 (M + R) = 0 := by rw [Del]; linear_combination hR
  have hw : wf M 0 (M + R) = (M + R) * (M + R) + a * a := by rw [wf]; linear_combination -hR
  refine ⟨?_, by linear_combination hR⟩
  rw [bigA, hD, hw]; generalize (M + R) * (M + R) + a * a = K at *; field_simp; ring

/-- `extractable_energy_fraction`: the form without cancellation. -/
theorem extractable {R h : ℝ} (hR : R ^ 2 = 1 - a * a) (hR0 : 0 ≤ R) (hh : h ^ 2 = 1 / 2 * (1 + R)) (hh0 : 0 ≤ h) :
    1 / 2 * (a * a / (1 + R)) / (1 + h) = 1 - h := by
  have h1 : 1 + R ≠ 0 := by positivity
  have h2 : 1 + h ≠ 0 := by positivity
  field_simp
  linear_combination hR + 2 * (1 + R) * hh

end Observers

/-! ### Kerr–Schild radius -/

/-- `KerrSchild::radius`: `r² = ½(k + √(k² + 4a²z²))`, `k = x² + y² + z² − a²`, puts the point on the ellipsoid
`(x² + y²)/(r² + a²) + z²/r² = 1`. -/
theorem kerrSchild_radius {x y z a k T r2 : ℝ} (hk : k = x ^ 2 + y ^ 2 + z ^ 2 - a ^ 2)
    (hT : T ^ 2 = k ^ 2 + 4 * a ^ 2 * z ^ 2) (hr : r2 = 1 / 2 * (k + T)) (h0 : 0 < r2) :
    (x ^ 2 + y ^ 2) / (r2 + a ^ 2) + z ^ 2 / r2 = 1 := by
  have h1 : r2 + a ^ 2 ≠ 0 := by positivity
  have h2 : r2 ^ 2 - k * r2 - a ^ 2 * z ^ 2 = 0 := by rw [hr]; linear_combination (1 / 4) * hT
  field_simp
  rw [hk] at h2
  linear_combination -h2

end PhysLibRelativity.Kits.Kerr
