# Radial light rays in the Schwarzschild exterior

Module `PhysLibRelativity.GR.SchwarzschildRadialNull`, source [`PhysLibRelativity/GR/SchwarzschildRadialNull.lean`](../../../PhysLibRelativity/GR/SchwarzschildRadialNull.lean).

Schwarzschild coordinates `(t, r, θ, φ)`, `G = c = 1`, mass `M ≥ 0`, exterior region `r > 2M`:
`ds² = −f(r) dt² + f(r)⁻¹ dr² + r² dΩ²` with `f(r) = 1 − 2M/r`.

## Results

* `radialNull_iff` : a radial tangent `(ṫ, ṙ)` is null iff `ṫ = ṙ/f` (outgoing branch when
  `ṙ > 0`) or `ṫ = −ṙ/f` (ingoing).
* `hasDerivAt_tortoise` : the tortoise coordinate `r* = r + 2M log(r − 2M)` has `dr*/dr = 1/f`.
* `outgoing_coordTime` : along any outgoing radial null curve in the exterior, parametrised by
  any parameter `λ` (no affine parametrisation needed), the elapsed coordinate time is
  `Δt = Δr* = (r₂ − r₁) + 2M log((r₂ − 2M)/(r₁ − 2M))`.
* `travelTime_flat` : for `M = 0` this is `r₂ − r₁` (flat space).
* `tendsto_travelTime_horizon` : for `M > 0` the coordinate travel time to a fixed `r₂` diverges
  as the emission radius tends to the horizon `2M` from outside.
* `arrival_sub_arrival` : two outgoing rays from `r₁` to `r₂` emitted `Δ` apart in coordinate time
  arrive `Δ` apart (the travel time depends only on the radii). This is the coordinate-time input
  to the static-observer gravitational redshift.

## Assumptions and scope

Only the radial part of the metric enters (`dθ = dφ = 0`). The curve's coordinate functions
are differentiable on the parameter interval and stay in `r > 2M`; the outgoing condition is
stated as `ṫ · f(r) = ṙ`, which `radialNull_iff` shows is the null condition's `+` branch.
Nothing here is about a numerical ray tracer.

### `PhysLibRelativity.GR.lapse`

The Schwarzschild lapse function `f(r) = 1 − 2M/r`.

```lean
def PhysLibRelativity.GR.lapse (M r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def lapse (M r : ℝ) : ℝ := 1 - 2 * M / r
```

### `PhysLibRelativity.GR.tortoise`

The tortoise coordinate `r* = r + 2M log(r − 2M)` (exterior).

```lean
def PhysLibRelativity.GR.tortoise (M r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def tortoise (M r : ℝ) : ℝ := r + 2 * M * log (r - 2 * M)
```

### `PhysLibRelativity.GR.travelTime`

Coordinate time for an outgoing radial light ray from `r₁` to `r₂` in the exterior.

```lean
def PhysLibRelativity.GR.travelTime (M r₁ r₂ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def travelTime (M r₁ r₂ : ℝ) : ℝ :=
  (r₂ - r₁) + 2 * M * log ((r₂ - 2 * M) / (r₁ - 2 * M))
```

### `PhysLibRelativity.GR.lapse_pos`

```lean
theorem PhysLibRelativity.GR.lapse_pos {M : ℝ} (hM : 0 ≤ M) {r : ℝ} (hr : 2 * M < r) :
  0 < PhysLibRelativity.GR.lapse M r
```

Hypotheses:

- `hM : 0 ≤ M`
- `hr : 2 * M < r`

### `PhysLibRelativity.GR.lapse_eq`

```lean
theorem PhysLibRelativity.GR.lapse_eq {M : ℝ} (hM : 0 ≤ M) {r : ℝ} (hr : 2 * M < r) :
  PhysLibRelativity.GR.lapse M r = (r - 2 * M) / r
```

Hypotheses:

- `hM : 0 ≤ M`
- `hr : 2 * M < r`

### `PhysLibRelativity.GR.radialNull_iff`

Radial null condition `−f ṫ² + ṙ²/f = 0` in the exterior.

```lean
theorem PhysLibRelativity.GR.radialNull_iff {M : ℝ} (hM : 0 ≤ M) {r : ℝ} (hr : 2 * M < r) (tdot rdot : ℝ) :
  -PhysLibRelativity.GR.lapse M r * tdot ^ 2 + rdot ^ 2 / PhysLibRelativity.GR.lapse M r = 0 ↔
    tdot * PhysLibRelativity.GR.lapse M r = rdot ∨ tdot * PhysLibRelativity.GR.lapse M r = -rdot
```

Hypotheses:

- `hM : 0 ≤ M`
- `hr : 2 * M < r`

### `PhysLibRelativity.GR.hasDerivAt_tortoise`

```lean
theorem PhysLibRelativity.GR.hasDerivAt_tortoise {M : ℝ} (hM : 0 ≤ M) {r : ℝ} (hr : 2 * M < r) :
  HasDerivAt (PhysLibRelativity.GR.tortoise M) (1 / PhysLibRelativity.GR.lapse M r) r
```

Hypotheses:

- `hM : 0 ≤ M`
- `hr : 2 * M < r`

### `PhysLibRelativity.GR.outgoing_coordTime`

**Coordinate time along an outgoing radial null curve.** Let `λ ↦ (t(λ), r(λ))` be a
curve on `[λ₁, λ₂]` that stays in the exterior `r > 2M` and satisfies the outgoing radial null
condition `ṫ f(r) = ṙ`. Then `t(λ₂) − t(λ₁) = r*(r(λ₂)) − r*(r(λ₁))`.

```lean
theorem PhysLibRelativity.GR.outgoing_coordTime {M : ℝ} (hM : 0 ≤ M) {t r t' r' : ℝ → ℝ} {l₁ l₂ : ℝ}
  (hl : l₁ ≤ l₂) (ht : ∀ l ∈ Set.Icc l₁ l₂, HasDerivAt t (t' l) l)
  (hr : ∀ l ∈ Set.Icc l₁ l₂, HasDerivAt r (r' l) l) (hext : ∀ l ∈ Set.Icc l₁ l₂, 2 * M < r l)
  (hnull : ∀ l ∈ Set.Icc l₁ l₂, t' l * PhysLibRelativity.GR.lapse M (r l) = r' l) :
  t l₂ - t l₁ = PhysLibRelativity.GR.tortoise M (r l₂) - PhysLibRelativity.GR.tortoise M (r l₁)
```

Hypotheses:

- `hM : 0 ≤ M`
- `hl : l₁ ≤ l₂`
- `ht : ∀ l ∈ Set.Icc l₁ l₂, HasDerivAt t (t' l) l`
- `hr : ∀ l ∈ Set.Icc l₁ l₂, HasDerivAt r (r' l) l`
- `hext : ∀ l ∈ Set.Icc l₁ l₂, 2 * M < r l`
- `hnull : ∀ l ∈ Set.Icc l₁ l₂, t' l * PhysLibRelativity.GR.lapse M (r l) = r' l`

### `PhysLibRelativity.GR.tortoise_sub`

```lean
theorem PhysLibRelativity.GR.tortoise_sub {M r₁ r₂ : ℝ} (h₁ : 2 * M < r₁) (h₂ : 2 * M < r₂) :
  PhysLibRelativity.GR.tortoise M r₂ - PhysLibRelativity.GR.tortoise M r₁ =
    PhysLibRelativity.GR.travelTime M r₁ r₂
```

Hypotheses:

- `h₁ : 2 * M < r₁`
- `h₂ : 2 * M < r₂`

### `PhysLibRelativity.GR.outgoing_coordTime_eq`

Closed form of the coordinate travel time along an outgoing radial null curve.

```lean
theorem PhysLibRelativity.GR.outgoing_coordTime_eq {M : ℝ} (hM : 0 ≤ M) {t r t' r' : ℝ → ℝ} {l₁ l₂ : ℝ}
  (hl : l₁ ≤ l₂) (ht : ∀ l ∈ Set.Icc l₁ l₂, HasDerivAt t (t' l) l)
  (hr : ∀ l ∈ Set.Icc l₁ l₂, HasDerivAt r (r' l) l) (hext : ∀ l ∈ Set.Icc l₁ l₂, 2 * M < r l)
  (hnull : ∀ l ∈ Set.Icc l₁ l₂, t' l * PhysLibRelativity.GR.lapse M (r l) = r' l) :
  t l₂ - t l₁ = PhysLibRelativity.GR.travelTime M (r l₁) (r l₂)
```

Hypotheses:

- `hM : 0 ≤ M`
- `hl : l₁ ≤ l₂`
- `ht : ∀ l ∈ Set.Icc l₁ l₂, HasDerivAt t (t' l) l`
- `hr : ∀ l ∈ Set.Icc l₁ l₂, HasDerivAt r (r' l) l`
- `hext : ∀ l ∈ Set.Icc l₁ l₂, 2 * M < r l`
- `hnull : ∀ l ∈ Set.Icc l₁ l₂, t' l * PhysLibRelativity.GR.lapse M (r l) = r' l`

### `PhysLibRelativity.GR.travelTime_flat`

Flat-space check: with `M = 0` the travel time is `r₂ − r₁`.

```lean
theorem PhysLibRelativity.GR.travelTime_flat (r₁ r₂ : ℝ) : PhysLibRelativity.GR.travelTime 0 r₁ r₂ = r₂ - r₁
```

### `PhysLibRelativity.GR.tendsto_travelTime_horizon`

For `M > 0` the coordinate travel time out to a fixed radius `r₂ > 2M` diverges as the
emission radius approaches the horizon from outside.

```lean
theorem PhysLibRelativity.GR.tendsto_travelTime_horizon {M : ℝ} (hM : 0 < M) {r₂ : ℝ} (h₂ : 2 * M < r₂) :
  Filter.Tendsto (fun r₁ => PhysLibRelativity.GR.travelTime M r₁ r₂)
    (nhdsWithin (2 * M) (Set.Ioi (2 * M))) Filter.atTop
```

Hypotheses:

- `hM : 0 < M`
- `h₂ : 2 * M < r₂`

### `PhysLibRelativity.GR.arrival_sub_arrival`

Two outgoing rays from `r₁` to `r₂`, emitted `Δ` apart in coordinate time, arrive `Δ` apart:
the coordinate travel time depends only on the radii (the metric is static).

```lean
theorem PhysLibRelativity.GR.arrival_sub_arrival {M r₁ r₂ te ta te' ta' : ℝ}
  (hray : ta - te = PhysLibRelativity.GR.travelTime M r₁ r₂)
  (hray' : ta' - te' = PhysLibRelativity.GR.travelTime M r₁ r₂) : ta' - ta = te' - te
```

Hypotheses:

- `hray : ta - te = PhysLibRelativity.GR.travelTime M r₁ r₂`
- `hray' : ta' - te' = PhysLibRelativity.GR.travelTime M r₁ r₂`

### `PhysLibRelativity.GR.redshift_ratio`

Gravitational redshift between static observers. A static observer at radius `r` has proper
time `dτ = √f(r) dt`. With equal coordinate intervals `Δ` at emitter `r₁` and receiver `r₂`
(`arrival_sub_arrival`), the received-to-emitted frequency ratio is `√(f(r₁)/f(r₂))`.

```lean
theorem PhysLibRelativity.GR.redshift_ratio {M : ℝ} (hM : 0 ≤ M) {r₁ r₂ Δ : ℝ} (h₂ : 2 * M < r₂)
  (hΔ : 0 < Δ) :
  √(PhysLibRelativity.GR.lapse M r₁) * Δ / (√(PhysLibRelativity.GR.lapse M r₂) * Δ) =
    √(PhysLibRelativity.GR.lapse M r₁ / PhysLibRelativity.GR.lapse M r₂)
```

Hypotheses:

- `hM : 0 ≤ M`
- `h₂ : 2 * M < r₂`
- `hΔ : 0 < Δ`
