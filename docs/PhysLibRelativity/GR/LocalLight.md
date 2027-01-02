# Local light cones and coordinate observers

Module `PhysLibRelativity.GR.LocalLight`, source [`PhysLibRelativity/GR/LocalLight.lean`](../../../PhysLibRelativity/GR/LocalLight.lean).

At a single event use an orthonormal frame with signature (−,+,…,+) and future unit
time axis n. A future null tangent of unit energy relative to n has components (1,d)
with ‖d‖ = 1. Write (v,p) for the components of the covector dr, so that v = dr(n)
and its spatial part acts by the Euclidean inner product. The metric and frame are
inputs. The results describe local directions, without following geodesics.

G = c = 1. Use the inverse metric for the squared norm of a covector.

### `PhysLibRelativity.GR.LocalLight.rates`

Values of dr on the unit-energy future light cone.

```lean
def PhysLibRelativity.GR.LocalLight.rates.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (v : ℝ) (p : E) : Set ℝ
```

Definition:

```lean
def rates (v : ℝ) (p : E) : Set ℝ :=
  {q | ∃ d : E, ‖d‖ = 1 ∧ q = v + ⟪p, d⟫_ℝ}
```

### `PhysLibRelativity.GR.LocalLight.extrema`

The two extreme rates are attained in opposite directions. If the spatial
gradient vanishes, every direction gives the same rate.

```lean
theorem PhysLibRelativity.GR.LocalLight.extrema.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Nontrivial E] (v : ℝ) (p : E) :
  IsLeast (PhysLibRelativity.GR.LocalLight.rates v p) (v - ‖p‖) ∧
    IsGreatest (PhysLibRelativity.GR.LocalLight.rates v p) (v + ‖p‖)
```

Hypotheses:

- `[Nontrivial E]`

### `PhysLibRelativity.GR.LocalLight.extrema_product`

For a covector with inverse-metric norm squared G, the product of the two
extrema is −G. The rates use the same unit-energy normalisation in each frame.

```lean
theorem PhysLibRelativity.GR.LocalLight.extrema_product.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Nontrivial E] {v G lo hi : ℝ} {p : E} (hG : -v ^ 2 + ‖p‖ ^ 2 = G)
  (hl : IsLeast (PhysLibRelativity.GR.LocalLight.rates v p) lo)
  (hh : IsGreatest (PhysLibRelativity.GR.LocalLight.rates v p) hi) : lo * hi = -G
```

Hypotheses:

- `[Nontrivial E]`
- `hG : -v ^ 2 + ‖p‖ ^ 2 = G`
- `hl : IsLeast (PhysLibRelativity.GR.LocalLight.rates v p) lo`
- `hh : IsGreatest (PhysLibRelativity.GR.LocalLight.rates v p) hi`

### `PhysLibRelativity.GR.LocalLight.kerr_inward`

In Kerr, assume the inverse radial component Δ/Σ, with S = Σ = r² + a² cos²θ positive.
In an inward-oriented frame (v < 0), every future light direction decreases
r exactly when Δ < 0. At Δ = 0 the greatest rate is zero. This is a local
statement and does not imply that any particular ray reaches infinity.

```lean
theorem PhysLibRelativity.GR.LocalLight.kerr_inward.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [Nontrivial E] {M a r S v : ℝ} {p : E} (hS : 0 < S) (hv : v < 0)
  (hrr : -v ^ 2 + ‖p‖ ^ 2 = (r ^ 2 - 2 * M * r + a ^ 2) / S) :
  ((∀ q ∈ PhysLibRelativity.GR.LocalLight.rates v p, q < 0) ↔ r ^ 2 - 2 * M * r + a ^ 2 < 0) ∧
    (IsGreatest (PhysLibRelativity.GR.LocalLight.rates v p) 0 ↔ r ^ 2 - 2 * M * r + a ^ 2 = 0)
```

Hypotheses:

- `[Nontrivial E]`
- `hS : 0 < S`
- `hv : v < 0`
- `hrr : -v ^ 2 + ‖p‖ ^ 2 = (r ^ 2 - 2 * M * r + a ^ 2) / S`

### `PhysLibRelativity.GR.LocalLight.coordinate_speed`

In a spacelike slicing write ∂ₜ = α n + s with lapse α > 0 and spatial
shift s. A fixed-coordinate observer exists when ∂ₜ is timelike. Its speed
relative to n has square 1 − gₜₜ gᵗᵗ and is strictly subluminal.

```lean
theorem PhysLibRelativity.GR.LocalLight.coordinate_speed.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {α gtt invtt : ℝ} (s : E) (hα : 0 < α) (hg : gtt = -α ^ 2 + ‖s‖ ^ 2)
  (hi : invtt = -1 / α ^ 2) (ht : gtt < 0) : ‖α⁻¹ • s‖ ^ 2 = 1 - gtt * invtt ∧ ‖α⁻¹ • s‖ < 1
```

Hypotheses:

- `hα : 0 < α`
- `hg : gtt = -α ^ 2 + ‖s‖ ^ 2`
- `hi : invtt = -1 / α ^ 2`
- `ht : gtt < 0`
