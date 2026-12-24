# Link to Physlib's Schwarzschild metric

Module `PhysLibRelativity.GR.PhyslibSchwarzschild`, source [`PhysLibRelativity/GR/PhyslibSchwarzschild.lean`](../../../PhysLibRelativity/GR/PhyslibSchwarzschild.lean).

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

### `PhysLibRelativity.GR.schwarzschild_metricFn_eq_lapse`

```lean
theorem PhysLibRelativity.GR.schwarzschild_metricFn_eq_lapse (M r : ℝ) :
  (GeneralRelativity.Metrics.Spherical.schwarzschild M).metricFn r = PhysLibRelativity.GR.lapse M r
```

### `PhysLibRelativity.GR.gComp_tt_eq`

```lean
theorem PhysLibRelativity.GR.gComp_tt_eq {M : ℝ} (x : SpaceTime) :
  GeneralRelativity.Metrics.Spherical.gComp (GeneralRelativity.Metrics.Spherical.schwarzschild M) x
      (Sum.inl 0) (Sum.inl 0) =
    -PhysLibRelativity.GR.lapse M (GeneralRelativity.Metrics.Spherical.radius x)
```

### `PhysLibRelativity.GR.gComp_rr_eq`

```lean
theorem PhysLibRelativity.GR.gComp_rr_eq {M : ℝ} (x : SpaceTime) :
  GeneralRelativity.Metrics.Spherical.gComp (GeneralRelativity.Metrics.Spherical.schwarzschild M) x
      (Sum.inr 0) (Sum.inr 0) =
    (PhysLibRelativity.GR.lapse M (GeneralRelativity.Metrics.Spherical.radius x))⁻¹
```

### `PhysLibRelativity.GR.gComp_phiphi_equator`

```lean
theorem PhysLibRelativity.GR.gComp_phiphi_equator {M : ℝ} (x : SpaceTime)
  (hθ : GeneralRelativity.Metrics.Spherical.polar x = Real.pi / 2) :
  GeneralRelativity.Metrics.Spherical.gComp (GeneralRelativity.Metrics.Spherical.schwarzschild M) x
      (Sum.inr 2) (Sum.inr 2) =
    GeneralRelativity.Metrics.Spherical.radius x ^ 2
```

Hypotheses:

- `hθ : GeneralRelativity.Metrics.Spherical.polar x = Real.pi / 2`

### `PhysLibRelativity.GR.radialNull_iff_gComp`

The radial null condition, stated with Physlib's metric components.

```lean
theorem PhysLibRelativity.GR.radialNull_iff_gComp {M : ℝ} (hM : 0 ≤ M) (x : SpaceTime)
  (hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x) (tdot rdot : ℝ) :
  GeneralRelativity.Metrics.Spherical.gComp (GeneralRelativity.Metrics.Spherical.schwarzschild M) x
            (Sum.inl 0) (Sum.inl 0) *
          tdot ^ 2 +
        GeneralRelativity.Metrics.Spherical.gComp
            (GeneralRelativity.Metrics.Spherical.schwarzschild M) x (Sum.inr 0) (Sum.inr 0) *
          rdot ^ 2 =
      0 ↔
    tdot * PhysLibRelativity.GR.lapse M (GeneralRelativity.Metrics.Spherical.radius x) = rdot ∨
      tdot * PhysLibRelativity.GR.lapse M (GeneralRelativity.Metrics.Spherical.radius x) = -rdot
```

Hypotheses:

- `hM : 0 ≤ M`
- `hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x`

### `PhysLibRelativity.GR.radial_equation_massive`

**Radial equation for massive particles from Physlib's metric.** On the equator, with
`ṫ = E/f` and `φ̇ = L/r²`, the normalisation `g(u, u) = −1` is equivalent to
`ṙ² = E² − Veff M L r`.

```lean
theorem PhysLibRelativity.GR.radial_equation_massive {M : ℝ} (hM : 0 ≤ M) (x : SpaceTime)
  (hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x)
  (hθ : GeneralRelativity.Metrics.Spherical.polar x = Real.pi / 2) (E L rdot : ℝ) :
  GeneralRelativity.Metrics.Spherical.gComp (GeneralRelativity.Metrics.Spherical.schwarzschild M) x
              (Sum.inl 0) (Sum.inl 0) *
            (E / PhysLibRelativity.GR.lapse M (GeneralRelativity.Metrics.Spherical.radius x)) ^ 2 +
          GeneralRelativity.Metrics.Spherical.gComp
              (GeneralRelativity.Metrics.Spherical.schwarzschild M) x (Sum.inr 0) (Sum.inr 0) *
            rdot ^ 2 +
        GeneralRelativity.Metrics.Spherical.gComp
            (GeneralRelativity.Metrics.Spherical.schwarzschild M) x (Sum.inr 2) (Sum.inr 2) *
          (L / GeneralRelativity.Metrics.Spherical.radius x ^ 2) ^ 2 =
      -1 ↔
    rdot ^ 2 = E ^ 2 - PhysLibRelativity.GR.Veff M L (GeneralRelativity.Metrics.Spherical.radius x)
```

Hypotheses:

- `hM : 0 ≤ M`
- `hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x`
- `hθ : GeneralRelativity.Metrics.Spherical.polar x = Real.pi / 2`

### `PhysLibRelativity.GR.radial_equation_null`

**Radial equation for light from Physlib's metric.** On the equator, with `ṫ = E/f` and
`φ̇ = L/r²`, the null condition `g(k, k) = 0` is equivalent to `ṙ² = E² − VeffNull M L r`.

```lean
theorem PhysLibRelativity.GR.radial_equation_null {M : ℝ} (hM : 0 ≤ M) (x : SpaceTime)
  (hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x)
  (hθ : GeneralRelativity.Metrics.Spherical.polar x = Real.pi / 2) (E L rdot : ℝ) :
  GeneralRelativity.Metrics.Spherical.gComp (GeneralRelativity.Metrics.Spherical.schwarzschild M) x
              (Sum.inl 0) (Sum.inl 0) *
            (E / PhysLibRelativity.GR.lapse M (GeneralRelativity.Metrics.Spherical.radius x)) ^ 2 +
          GeneralRelativity.Metrics.Spherical.gComp
              (GeneralRelativity.Metrics.Spherical.schwarzschild M) x (Sum.inr 0) (Sum.inr 0) *
            rdot ^ 2 +
        GeneralRelativity.Metrics.Spherical.gComp
            (GeneralRelativity.Metrics.Spherical.schwarzschild M) x (Sum.inr 2) (Sum.inr 2) *
          (L / GeneralRelativity.Metrics.Spherical.radius x ^ 2) ^ 2 =
      0 ↔
    rdot ^ 2 =
      E ^ 2 - PhysLibRelativity.GR.VeffNull M L (GeneralRelativity.Metrics.Spherical.radius x)
```

Hypotheses:

- `hM : 0 ≤ M`
- `hr : 2 * M < GeneralRelativity.Metrics.Spherical.radius x`
- `hθ : GeneralRelativity.Metrics.Spherical.polar x = Real.pi / 2`
