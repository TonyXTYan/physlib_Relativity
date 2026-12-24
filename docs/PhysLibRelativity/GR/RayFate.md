# Where a light ray in the Schwarzschild exterior ends up

Module `PhysLibRelativity.GR.RayFate`, source [`PhysLibRelativity/GR/RayFate.lean`](../../../PhysLibRelativity/GR/RayFate.lean).

A ray of energy `E` and angular momentum `L` obeys `r̈ = −V'(r)/2`, `V = (1 − 2m/r) L²/r²`, and `ṙ² = E² − V`.
The barrier `V` peaks at `r = 3m` with height `L²/27m²`, so everything turns on whether `b² = L²/E²` is below or
above `27 m²`, and on which side of the peak the ray starts. The theorems follow the ray in time; they do not
only look at the potential. GRKit's `Schwarzschild::launch` decides by the same cases.

**Rays that fall in are not covered yet.** `Ray` asks for `r > 0` at every affine parameter `l ≥ 0`, and a ray
that falls in reaches `r = 0` at a finite one. So no ray satisfies the hypotheses of `Ray.absorbed_of_sub`,
`Ray.absorbed_of_super` and `Ray.stays_inside`, and these three say nothing about light.

### `PhysLibRelativity.GR.RayFate.Ray`

A ray for affine parameter `l ≥ 0`: the second-order equation, and the energy at the start. It has
`r > 0` for all `l ≥ 0`, which leaves out every ray that falls in.

```lean
structure PhysLibRelativity.GR.RayFate.Ray (M L E : ℝ) (r v : ℝ → ℝ) : Prop
```

Definition:

```lean
structure Ray (M L E : ℝ) (r v : ℝ → ℝ) : Prop where
  pos : ∀ l, 0 ≤ l → 0 < r l
  dr : ∀ l, 0 ≤ l → HasDerivAt r (v l) l
  dv : ∀ l, 0 ≤ l → HasDerivAt v (-(dVeffNull M L (r l) / 2)) l
  start : v 0 ^ 2 = E ^ 2 - VeffNull M L (r 0)
```

### `PhysLibRelativity.GR.RayFate.Ray.contR`

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.contR {M L E : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.Ray M L E r v) : ContinuousOn r (Set.Ici 0)
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.Ray M L E r v`

### `PhysLibRelativity.GR.RayFate.Ray.contV`

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.contV {M L E : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.Ray M L E r v) : ContinuousOn v (Set.Ici 0)
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.Ray M L E r v`

### `PhysLibRelativity.GR.RayFate.Ray.energy`

`ṙ² + V` is conserved.

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.energy {M L E : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.Ray M L E r v) {l : ℝ} (hl : 0 ≤ l) :
  v l ^ 2 = E ^ 2 - PhysLibRelativity.GR.VeffNull M L (r l)
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.Ray M L E r v`
- `hl : 0 ≤ l`

### `PhysLibRelativity.GR.RayFate.Ray.sign_kept`

A velocity that cannot vanish keeps its sign.

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.sign_kept {M L E : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.Ray M L E r v) (hne : ∀ (l : ℝ), 0 ≤ l → v l ≠ 0) (h0 : 0 < v 0)
  {l : ℝ} (hl : 0 ≤ l) : 0 < v l
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.Ray M L E r v`
- `hne : ∀ (l : ℝ), 0 ≤ l → v l ≠ 0`
- `h0 : 0 < v 0`
- `hl : 0 ≤ l`

### `PhysLibRelativity.GR.RayFate.Ray.linear_growth`

Growth at least `c` per unit parameter.

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.linear_growth {f f' : ℝ → ℝ} {a c : ℝ}
  (hd : ∀ (l : ℝ), a ≤ l → HasDerivAt f (f' l) l) (hc : ∀ (l : ℝ), a ≤ l → c ≤ f' l) {l : ℝ}
  (hl : a ≤ l) : f a + c * (l - a) ≤ f l
```

Hypotheses:

- `hd : ∀ (l : ℝ), a ≤ l → HasDerivAt f (f' l) l`
- `hc : ∀ (l : ℝ), a ≤ l → c ≤ f' l`
- `hl : a ≤ l`

### `PhysLibRelativity.GR.RayFate.Ray.dV_eq`

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.dV_eq {M L : ℝ} {r : ℝ → ℝ} (l : ℝ) :
  -(PhysLibRelativity.GR.dVeffNull M L (r l) / 2) = L ^ 2 * (r l - 3 * M) / r l ^ 4
```

### `PhysLibRelativity.GR.RayFate.Ray.escapes_of_sub`

**Below the critical impact parameter an outgoing ray escapes, from anywhere**, inside the photon sphere
too: `r` grows at least linearly.

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.escapes_of_sub {M L E : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.Ray M L E r v) (hM : 0 < M) (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2)
  (h0 : 0 < v 0) : ∃ c, 0 < c ∧ ∀ (l : ℝ), 0 ≤ l → r 0 + c * l ≤ r l
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.Ray M L E r v`
- `hM : 0 < M`
- `hb : L ^ 2 < 27 * M ^ 2 * E ^ 2`
- `h0 : 0 < v 0`

### `PhysLibRelativity.GR.RayFate.Ray.absorbed_of_sub`

**Applies to no ray, so this is not a result about absorption**: an ingoing ray below the critical impact
parameter would reach `r = 0` at a finite `l`, and `Ray` asks for `r > 0` at every `l ≥ 0`.

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.absorbed_of_sub {M L E : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.Ray M L E r v) (hM : 0 < M) (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2)
  (h0 : v 0 < 0) : ∃ l, 0 ≤ l ∧ r l ≤ 2 * M
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.Ray M L E r v`
- `hM : 0 < M`
- `hb : L ^ 2 < 27 * M ^ 2 * E ^ 2`
- `h0 : v 0 < 0`

### `PhysLibRelativity.GR.RayFate.Ray.stays_inside`

**Applies to no ray** (see `absorbed_of_super`, which has the same hypotheses). It says that above the
critical impact parameter a ray that starts inside the photon sphere stays below `3m`.

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.stays_inside {M L E : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.Ray M L E r v) (hM : 0 < M) (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2)
  (hr : r 0 < 3 * M) {l : ℝ} (hl : 0 ≤ l) : r l < 3 * M
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.Ray M L E r v`
- `hM : 0 < M`
- `hb : 27 * M ^ 2 * E ^ 2 < L ^ 2`
- `hr : r 0 < 3 * M`
- `hl : 0 ≤ l`

### `PhysLibRelativity.GR.RayFate.Ray.stays_outside`

Above the critical impact parameter a ray that starts outside the photon sphere never reaches `3m`.

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.stays_outside {M L E : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.Ray M L E r v) (hM : 0 < M) (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2)
  (hr : 3 * M < r 0) {l : ℝ} (hl : 0 ≤ l) : 3 * M < r l
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.Ray M L E r v`
- `hM : 0 < M`
- `hb : 27 * M ^ 2 * E ^ 2 < L ^ 2`
- `hr : 3 * M < r 0`
- `hl : 0 ≤ l`

### `PhysLibRelativity.GR.RayFate.Ray.absorbed_of_super`

**Applies to no ray, so this is not a result about absorption**: above the critical impact parameter a ray
that starts inside the photon sphere would reach `r = 0` at a finite `l`, and `Ray` asks for `r > 0` at every
`l ≥ 0`.

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.absorbed_of_super {M L E : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.Ray M L E r v) (hM : 0 < M) (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2)
  (hr : r 0 < 3 * M) : ∃ l, 0 ≤ l ∧ r l ≤ 2 * M
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.Ray M L E r v`
- `hM : 0 < M`
- `hb : 27 * M ^ 2 * E ^ 2 < L ^ 2`
- `hr : r 0 < 3 * M`

### `PhysLibRelativity.GR.RayFate.Ray.escapes_of_super`

**Above it every ray that starts outside the photon sphere escapes**, the ingoing ones after turning at
their periapsis.

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.escapes_of_super {M L E : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.Ray M L E r v) (hM : 0 < M) (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2)
  (hr : 3 * M < r 0) : ∃ a c, 0 ≤ a ∧ 0 < c ∧ ∀ (l : ℝ), a ≤ l → r a + c * (l - a) ≤ r l
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.Ray M L E r v`
- `hM : 0 < M`
- `hb : 27 * M ^ 2 * E ^ 2 < L ^ 2`
- `hr : 3 * M < r 0`

### `PhysLibRelativity.GR.RayFate.escape_cone`

The code's test in the local angle: `b = r sin ψ/√(1 − 2m/r)`, so `b < b_c` is
`sin ψ < b_c √(1 − 2m/r)/r`, the escape cone of a start inside the photon sphere.

```lean
theorem PhysLibRelativity.GR.RayFate.escape_cone {M r s : ℝ} (hM : 0 < M) (hr : 2 * M < r) (hs : 0 ≤ s) :
  (r * s / √(1 - 2 * M / r)) ^ 2 < 27 * M ^ 2 ↔ s < √27 * M * √(1 - 2 * M / r) / r
```

Hypotheses:

- `hM : 0 < M`
- `hr : 2 * M < r`
- `hs : 0 ≤ s`
