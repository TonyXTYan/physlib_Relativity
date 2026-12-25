# Where a light ray in the Schwarzschild exterior ends up

Module `PhysLibRelativity.GR.RayFate`, source [`PhysLibRelativity/GR/RayFate.lean`](../../../PhysLibRelativity/GR/RayFate.lean).

A ray of energy `E` and angular momentum `L` obeys `r̈ = −V'(r)/2`, `V = (1 − 2m/r) L²/r²`, and `ṙ² = E² − V`.
The barrier `V` peaks at `r = 3m` with height `L²/27m²`, so everything turns on whether `b² = L²/E²` is below or
above `27 m²`, and on which side of the peak the ray starts. The theorems follow the ray in time; they do not
only look at the potential. GRKit's `Schwarzschild::launch` decides by the same cases.

**Rays that escape** last for every affine parameter `l ≥ 0`: `Ray`, `Ray.escapes_of_sub`,
`Ray.escapes_of_super`, `Ray.stays_outside`.

**Rays that fall in** reach `r = 0` at a finite affine parameter, so they are rays on `[0, T)` (`RayTo`).
`RayTo.absorbed_of_sub` and `RayTo.absorbed_of_super` take any such piece of a ray, however short, follow it as
far as it goes, and prove that it passes every radius below its start, the horizon included, and ends at
`r = 0`. `RayTo.stays_inside` holds along any piece. `absorbed_sub` and `absorbed_super` say the same from the
start data alone, so the hypotheses are met by a ray from every such start; `example_sub` and `example_super`
are two starts in numbers.

### `PhysLibRelativity.GR.RayFate.Ray`

A ray that lasts for every affine parameter `l ≥ 0`: the second-order equation, and the energy at the start.
Rays that escape are of this kind. Rays that fall in are not (`Ray.false_of_sub`, `Ray.false_of_super`): they
reach `r = 0` at a finite `l`, and are covered by `RayTo`.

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

### `PhysLibRelativity.GR.RayFate.Ray.rayTo`

Any stretch of a ray that lasts for ever is a ray on that stretch.

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.rayTo {M L E T : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.Ray M L E r v) (hT : 0 < T) :
  PhysLibRelativity.GR.RayFate.RayTo M L E r v T
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.Ray M L E r v`
- `hT : 0 < T`

### Rays that fall in

### `PhysLibRelativity.GR.RayFate.RayTo.stays_inside`

**Above the critical impact parameter a ray that starts inside the photon sphere stays inside**, for as long
as it lasts.

```lean
theorem PhysLibRelativity.GR.RayFate.RayTo.stays_inside {M L E T : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T) (hM : 0 < M)
  (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2) (hr : r 0 < 3 * M) {l : ℝ} (hl : 0 ≤ l) (hT : l < T) :
  r l < 3 * M
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T`
- `hM : 0 < M`
- `hb : 27 * M ^ 2 * E ^ 2 < L ^ 2`
- `hr : r 0 < 3 * M`
- `hl : 0 ≤ l`
- `hT : l < T`

### `PhysLibRelativity.GR.RayFate.RayTo.rate_of_sub`

Below the critical impact parameter an ingoing ray stays ingoing, at a rate of at least
`√(E² − L²/27M²)`.

```lean
theorem PhysLibRelativity.GR.RayFate.RayTo.rate_of_sub {M L E T : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T) (hM : 0 < M)
  (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2) (h0 : v 0 < 0) {l : ℝ} (hl : 0 ≤ l) (hT : l < T) :
  √(E ^ 2 - L ^ 2 / (27 * M ^ 2)) ≤ -v l
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T`
- `hM : 0 < M`
- `hb : L ^ 2 < 27 * M ^ 2 * E ^ 2`
- `h0 : v 0 < 0`
- `hl : 0 ≤ l`
- `hT : l < T`

### `PhysLibRelativity.GR.RayFate.RayTo.life_le_of_sub`

Below the critical impact parameter an ingoing ray lasts at most `r(0)/√(E² − L²/27M²)`.

```lean
theorem PhysLibRelativity.GR.RayFate.RayTo.life_le_of_sub {M L E T : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T) (hM : 0 < M)
  (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2) (h0 : v 0 < 0) : T ≤ r 0 / √(E ^ 2 - L ^ 2 / (27 * M ^ 2))
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T`
- `hM : 0 < M`
- `hb : L ^ 2 < 27 * M ^ 2 * E ^ 2`
- `h0 : v 0 < 0`

### `PhysLibRelativity.GR.RayFate.RayTo.exists_life_le_of_super`

Above the critical impact parameter the rays from a start inside the photon sphere last at most a time that
depends only on `M`, `L`, `E` and the first velocity.

```lean
theorem PhysLibRelativity.GR.RayFate.RayTo.exists_life_le_of_super {M L E : ℝ} (hM : 0 < M)
  (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2) (v₀ : ℝ) :
  ∃ B,
    ∀ (T : ℝ) (r v : ℝ → ℝ),
      PhysLibRelativity.GR.RayFate.RayTo M L E r v T → r 0 < 3 * M → v 0 = v₀ → T ≤ B
```

Hypotheses:

- `hM : 0 < M`
- `hb : 27 * M ^ 2 * E ^ 2 < L ^ 2`

### `PhysLibRelativity.GR.RayFate.RayTo.absorbed_of_sub`

**Below the critical impact parameter an ingoing ray falls in.** Any piece of such a ray, on `[0, T)`,
continues to a maximal one, on `[0, T')`. That one passes every radius between its start and `r = 0`, the horizon
`r = 2M` included, and tends to `r = 0`. It lasts at most `r(0)/√(E² − L²/27M²)`.

```lean
theorem PhysLibRelativity.GR.RayFate.RayTo.absorbed_of_sub {M L E T : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T) (hM : 0 < M)
  (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2) (h0 : v 0 < 0) :
  ∃ r' v' T',
    PhysLibRelativity.GR.RayFate.MaximalRay M L E r' v' T' ∧
      T ≤ T' ∧
        (∀ l < T, r' l = r l ∧ v' l = v l) ∧
          (∃ l, 0 ≤ l ∧ l < T' ∧ r' l ≤ 2 * M) ∧
            (∀ (ρ : ℝ), 0 < ρ → ρ ≤ r 0 → ∃ l, 0 ≤ l ∧ l < T' ∧ r' l = ρ) ∧
              Filter.Tendsto r' (nhdsWithin T' (Set.Iio T')) (nhds 0) ∧
                T' ≤ r 0 / √(E ^ 2 - L ^ 2 / (27 * M ^ 2))
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T`
- `hM : 0 < M`
- `hb : L ^ 2 < 27 * M ^ 2 * E ^ 2`
- `h0 : v 0 < 0`

### `PhysLibRelativity.GR.RayFate.RayTo.absorbed_of_super`

**Above the critical impact parameter every ray that starts inside the photon sphere falls in**, the outgoing
ones after turning back below `3M`. Any piece of such a ray, on `[0, T)`, continues to a maximal one, on
`[0, T')`. That one stays inside `3M`, passes every radius between its start and `r = 0`, the horizon `r = 2M`
included, and tends to `r = 0`.

```lean
theorem PhysLibRelativity.GR.RayFate.RayTo.absorbed_of_super {M L E T : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T) (hM : 0 < M)
  (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2) (hr : r 0 < 3 * M) :
  ∃ r' v' T',
    PhysLibRelativity.GR.RayFate.MaximalRay M L E r' v' T' ∧
      T ≤ T' ∧
        (∀ l < T, r' l = r l ∧ v' l = v l) ∧
          (∃ l, 0 ≤ l ∧ l < T' ∧ r' l ≤ 2 * M) ∧
            (∀ (ρ : ℝ), 0 < ρ → ρ ≤ r 0 → ∃ l, 0 ≤ l ∧ l < T' ∧ r' l = ρ) ∧
              Filter.Tendsto r' (nhdsWithin T' (Set.Iio T')) (nhds 0) ∧
                ∀ (l : ℝ), 0 ≤ l → l < T' → r' l < 3 * M
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T`
- `hM : 0 < M`
- `hb : 27 * M ^ 2 * E ^ 2 < L ^ 2`
- `hr : r 0 < 3 * M`

### `PhysLibRelativity.GR.RayFate.absorbed_sub`

**From the start data alone, below the critical impact parameter**: every start with `r₀ > 0`, `v₀ < 0` and
`v₀² = E² − V(r₀)` has a ray, and that ray passes the horizon and ends at `r = 0`.

```lean
theorem PhysLibRelativity.GR.RayFate.absorbed_sub {M L E r₀ v₀ : ℝ} (hM : 0 < M)
  (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2) (hr : 0 < r₀) (hv : v₀ < 0)
  (hE : v₀ ^ 2 = E ^ 2 - PhysLibRelativity.GR.VeffNull M L r₀) :
  ∃ r v T,
    PhysLibRelativity.GR.RayFate.MaximalRay M L E r v T ∧
      r 0 = r₀ ∧
        v 0 = v₀ ∧
          (∃ l, 0 ≤ l ∧ l < T ∧ r l ≤ 2 * M) ∧ Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds 0)
```

Hypotheses:

- `hM : 0 < M`
- `hb : L ^ 2 < 27 * M ^ 2 * E ^ 2`
- `hr : 0 < r₀`
- `hv : v₀ < 0`
- `hE : v₀ ^ 2 = E ^ 2 - PhysLibRelativity.GR.VeffNull M L r₀`

### `PhysLibRelativity.GR.RayFate.absorbed_super`

**From the start data alone, above the critical impact parameter**: every start with `0 < r₀ < 3M` and
`v₀² = E² − V(r₀)`, ingoing or outgoing, has a ray, and that ray passes the horizon and ends at `r = 0`.

```lean
theorem PhysLibRelativity.GR.RayFate.absorbed_super {M L E r₀ v₀ : ℝ} (hM : 0 < M)
  (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2) (hr : 0 < r₀) (hr3 : r₀ < 3 * M)
  (hE : v₀ ^ 2 = E ^ 2 - PhysLibRelativity.GR.VeffNull M L r₀) :
  ∃ r v T,
    PhysLibRelativity.GR.RayFate.MaximalRay M L E r v T ∧
      r 0 = r₀ ∧
        v 0 = v₀ ∧
          (∃ l, 0 ≤ l ∧ l < T ∧ r l ≤ 2 * M) ∧ Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds 0)
```

Hypotheses:

- `hM : 0 < M`
- `hb : 27 * M ^ 2 * E ^ 2 < L ^ 2`
- `hr : 0 < r₀`
- `hr3 : r₀ < 3 * M`
- `hE : v₀ ^ 2 = E ^ 2 - PhysLibRelativity.GR.VeffNull M L r₀`

### `PhysLibRelativity.GR.RayFate.example_sub`

A start in numbers for `absorbed_sub`: `M = 1`, `L = 9`, `E = 7/4`, so `b = 36/7 ≈ 5.14`, just below
`3√3 ≈ 5.20`. From `r = 6`, outside the photon sphere, the ray moves in at `ṙ = −5/4` and falls in.

```lean
theorem PhysLibRelativity.GR.RayFate.example_sub :
  ∃ r v T,
    PhysLibRelativity.GR.RayFate.MaximalRay 1 9 (7 / 4) r v T ∧
      r 0 = 6 ∧
        v 0 = -(5 / 4) ∧
          (∃ l, 0 ≤ l ∧ l < T ∧ r l ≤ 2 * 1) ∧ Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds 0)
```

### `PhysLibRelativity.GR.RayFate.example_super`

A start in numbers for `absorbed_super`: `M = 1`, `L = 25`, `E = 9/2`, so `b = 50/9 ≈ 5.56`, above
`3√3 ≈ 5.20`. From `r = 5/2`, between the horizon and the photon sphere, the ray first moves out at `ṙ = 1/2`,
turns back below `r = 3` and falls in.

```lean
theorem PhysLibRelativity.GR.RayFate.example_super :
  ∃ r v T,
    PhysLibRelativity.GR.RayFate.MaximalRay 1 25 (9 / 2) r v T ∧
      r 0 = 5 / 2 ∧
        v 0 = 1 / 2 ∧
          (∃ l, 0 ≤ l ∧ l < T ∧ r l ≤ 2 * 1) ∧ Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds 0)
```

### Rays that last for ever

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

### `PhysLibRelativity.GR.RayFate.Ray.false_of_sub`

**No ingoing ray below the critical impact parameter lasts for ever**: it reaches `r = 0` first.

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.false_of_sub {M L E : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.Ray M L E r v) (hM : 0 < M) (hb : L ^ 2 < 27 * M ^ 2 * E ^ 2)
  (h0 : v 0 < 0) : False
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.Ray M L E r v`
- `hM : 0 < M`
- `hb : L ^ 2 < 27 * M ^ 2 * E ^ 2`
- `h0 : v 0 < 0`

### `PhysLibRelativity.GR.RayFate.Ray.false_of_super`

**No ray above the critical impact parameter that starts inside the photon sphere lasts for ever**: it
reaches `r = 0` first.

```lean
theorem PhysLibRelativity.GR.RayFate.Ray.false_of_super {M L E : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.Ray M L E r v) (hM : 0 < M) (hb : 27 * M ^ 2 * E ^ 2 < L ^ 2)
  (hr : r 0 < 3 * M) : False
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.Ray M L E r v`
- `hM : 0 < M`
- `hb : 27 * M ^ 2 * E ^ 2 < L ^ 2`
- `hr : r 0 < 3 * M`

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
