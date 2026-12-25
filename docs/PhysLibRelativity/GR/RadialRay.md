# Light rays on a finite stretch of affine parameter

Module `PhysLibRelativity.GR.RadialRay`, source [`PhysLibRelativity/GR/RadialRay.lean`](../../../PhysLibRelativity/GR/RadialRay.lean).

The radial motion of a light ray of energy `E` and angular momentum `L` obeys `r̈ = −V'(r)/2` and
`ṙ² = E² − V(r)`, with `V = (1 − 2M/r) L²/r²`. The equation is regular at every `r > 0`, the horizon `r = 2M`
included, and singular only at `r = 0`. A ray that falls in gets there at a finite affine parameter, so it
lives on a finite stretch `[0, T)`.

The radial equation is a hypothesis here. `PhysLibRelativity.GR.PhyslibSchwarzschild` ties `ṙ² = E² − V` to
Physlib's Schwarzschild metric for `r > 2M`; that it holds unchanged at and inside the horizon is assumed.

* `RayTo` : a ray on `0 ≤ l < T`.
* `MaximalRay` : a ray on `[0, T)` such that no ray with the same start lasts longer.
* `exists_rayTo` : every start with `r > 0` and `ṙ² = E² − V` has a ray.
* `RayTo.unique` : two rays with the same start agree as long as both last.
* `RayTo.exists_maximal` : if the rays from a start last at most `B`, each of them continues to a maximal one.
* `MaximalRay.reaches` : a maximal ray that lasts a finite time passes every radius between its start and
  `r = 0`. It cannot stop anywhere else.

The solutions come from Picard–Lindelöf, applied to the equation with `r` replaced by `max r ε` in the force.
That force is bounded and Lipschitz, and a solution is a ray for as long as `r > ε`.

### `PhysLibRelativity.GR.RayFate.RayTo`

A ray for affine parameter `0 ≤ l < T`: `r > 0`, the second-order equation, and the energy at the start.
Nothing is asked at or after `T`, so rays that fall in are covered.

```lean
structure PhysLibRelativity.GR.RayFate.RayTo (M L E : ℝ) (r v : ℝ → ℝ) (T : ℝ) : Prop
```

Definition:

```lean
structure RayTo (M L E : ℝ) (r v : ℝ → ℝ) (T : ℝ) : Prop where
  life : 0 < T
  pos : ∀ l, 0 ≤ l → l < T → 0 < r l
  dr : ∀ l, 0 ≤ l → l < T → HasDerivAt r (v l) l
  dv : ∀ l, 0 ≤ l → l < T → HasDerivAt v (-(dVeffNull M L (r l) / 2)) l
  start : v 0 ^ 2 = E ^ 2 - VeffNull M L (r 0)
```

### `PhysLibRelativity.GR.RayFate.MaximalRay`

A ray followed as far as it goes: no ray with the same start lasts longer than `T`.

```lean
structure PhysLibRelativity.GR.RayFate.MaximalRay (M L E : ℝ) (r v : ℝ → ℝ) (T : ℝ) : Prop
```

Definition:

```lean
structure MaximalRay (M L E : ℝ) (r v : ℝ → ℝ) (T : ℝ) : Prop extends RayTo M L E r v T where
  longest : ∀ T' r' v', RayTo M L E r' v' T' → r' 0 = r 0 → v' 0 = v 0 → T' ≤ T
```

### `PhysLibRelativity.GR.RayFate.growth_on`

Growth at least `c` per unit parameter on `[a, b]`.

```lean
theorem PhysLibRelativity.GR.RayFate.growth_on {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
  (hd : ∀ l ∈ Set.Icc a b, HasDerivAt f (f' l) l) (hc : ∀ l ∈ Set.Icc a b, c ≤ f' l) :
  f a + c * (b - a) ≤ f b
```

Hypotheses:

- `hab : a ≤ b`
- `hd : ∀ l ∈ Set.Icc a b, HasDerivAt f (f' l) l`
- `hc : ∀ l ∈ Set.Icc a b, c ≤ f' l`

### `PhysLibRelativity.GR.RayFate.dVeffNull_eq`

```lean
theorem PhysLibRelativity.GR.RayFate.dVeffNull_eq (M L x : ℝ) :
  -(PhysLibRelativity.GR.dVeffNull M L x / 2) = L ^ 2 * (x - 3 * M) / x ^ 4
```

### The force with `r` replaced by `max r ε`

### `PhysLibRelativity.GR.RayFate.cutForce`

The radial force `−V'(r)/2`, frozen below `r = ε`.

```lean
def PhysLibRelativity.GR.RayFate.cutForce (M L ε x : ℝ) : ℝ
```

Definition:

```lean
noncomputable def cutForce (M L ε x : ℝ) : ℝ := -(dVeffNull M L (max x ε) / 2)
```

### `PhysLibRelativity.GR.RayFate.cutForce_eq`

```lean
theorem PhysLibRelativity.GR.RayFate.cutForce_eq {M L ε x : ℝ} (hx : ε ≤ x) :
  PhysLibRelativity.GR.RayFate.cutForce M L ε x = -(PhysLibRelativity.GR.dVeffNull M L x / 2)
```

Hypotheses:

- `hx : ε ≤ x`

### `PhysLibRelativity.GR.RayFate.hasDerivAt_force`

```lean
theorem PhysLibRelativity.GR.RayFate.hasDerivAt_force (M L : ℝ) {x : ℝ} (hx : 0 < x) :
  HasDerivAt (fun x => -(PhysLibRelativity.GR.dVeffNull M L x / 2))
    (L ^ 2 * (12 * M - 3 * x) / x ^ 5) x
```

Hypotheses:

- `hx : 0 < x`

### `PhysLibRelativity.GR.RayFate.cutForce_bound`

```lean
theorem PhysLibRelativity.GR.RayFate.cutForce_bound (M L : ℝ) {ε : ℝ} (hε : 0 < ε) :
  ∃ C, 0 ≤ C ∧ ∀ (x : ℝ), |PhysLibRelativity.GR.RayFate.cutForce M L ε x| ≤ C
```

Hypotheses:

- `hε : 0 < ε`

### `PhysLibRelativity.GR.RayFate.cutForce_lipschitz`

```lean
theorem PhysLibRelativity.GR.RayFate.cutForce_lipschitz (M L : ℝ) {ε : ℝ} (hε : 0 < ε) :
  ∃ K, LipschitzWith K (PhysLibRelativity.GR.RayFate.cutForce M L ε)
```

Hypotheses:

- `hε : 0 < ε`

### `PhysLibRelativity.GR.RayFate.exists_second_order`

`r̈ = g(r)` with `g` bounded and Lipschitz has a solution on any interval, from any start.

```lean
theorem PhysLibRelativity.GR.RayFate.exists_second_order {g : ℝ → ℝ} {K : NNReal} {C : ℝ}
  (hg : LipschitzWith K g) (hC0 : 0 ≤ C) (hC : ∀ (x : ℝ), |g x| ≤ C) {S : ℝ} (hS : 0 < S)
  (r₀ v₀ : ℝ) :
  ∃ r v,
    r 0 = r₀ ∧
      v 0 = v₀ ∧ ∀ (l : ℝ), -S < l → l < S → HasDerivAt r (v l) l ∧ HasDerivAt v (g (r l)) l
```

Hypotheses:

- `hg : LipschitzWith K g`
- `hC0 : 0 ≤ C`
- `hC : ∀ (x : ℝ), |g x| ≤ C`
- `hS : 0 < S`

### `PhysLibRelativity.GR.RayFate.rayTo_of_cut`

The solution of the cut equation is a ray for as long as `r > ε`.

```lean
theorem PhysLibRelativity.GR.RayFate.rayTo_of_cut {M L E ε T : ℝ} {r v : ℝ → ℝ} (hε : 0 < ε) (hT : 0 < T)
  (hgt : ∀ (l : ℝ), 0 ≤ l → l < T → ε < r l)
  (hd :
    ∀ (l : ℝ),
      0 ≤ l →
        l < T →
          HasDerivAt r (v l) l ∧ HasDerivAt v (PhysLibRelativity.GR.RayFate.cutForce M L ε (r l)) l)
  (hE : v 0 ^ 2 = E ^ 2 - PhysLibRelativity.GR.VeffNull M L (r 0)) :
  PhysLibRelativity.GR.RayFate.RayTo M L E r v T
```

Hypotheses:

- `hε : 0 < ε`
- `hT : 0 < T`
- `hgt : ∀ (l : ℝ), 0 ≤ l → l < T → ε < r l`
- `hd : ∀ (l : ℝ), 0 ≤ l → l < T → HasDerivAt r (v l) l ∧ HasDerivAt v (PhysLibRelativity.GR.RayFate.cutForce M L ε (r l)) l`
- `hE : v 0 ^ 2 = E ^ 2 - PhysLibRelativity.GR.VeffNull M L (r 0)`

### `PhysLibRelativity.GR.RayFate.exists_rayTo`

**Every start has a ray**: `r > 0` and `ṙ² = E² − V(r)` at the start are enough.

```lean
theorem PhysLibRelativity.GR.RayFate.exists_rayTo {M L E r₀ v₀ : ℝ} (hr : 0 < r₀)
  (hE : v₀ ^ 2 = E ^ 2 - PhysLibRelativity.GR.VeffNull M L r₀) :
  ∃ r v T, PhysLibRelativity.GR.RayFate.RayTo M L E r v T ∧ r 0 = r₀ ∧ v 0 = v₀
```

Hypotheses:

- `hr : 0 < r₀`
- `hE : v₀ ^ 2 = E ^ 2 - PhysLibRelativity.GR.VeffNull M L r₀`

### `PhysLibRelativity.GR.RayFate.RayTo.contR`

```lean
theorem PhysLibRelativity.GR.RayFate.RayTo.contR {M L E T : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T) {b : ℝ} (hb : b < T) :
  ContinuousOn r (Set.Icc 0 b)
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T`
- `hb : b < T`

### `PhysLibRelativity.GR.RayFate.RayTo.contV`

```lean
theorem PhysLibRelativity.GR.RayFate.RayTo.contV {M L E T : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T) {b : ℝ} (hb : b < T) :
  ContinuousOn v (Set.Icc 0 b)
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T`
- `hb : b < T`

### `PhysLibRelativity.GR.RayFate.RayTo.energy`

`ṙ² + V` is conserved.

```lean
theorem PhysLibRelativity.GR.RayFate.RayTo.energy {M L E T : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T) {l : ℝ} (hl : 0 ≤ l) (hT : l < T) :
  v l ^ 2 = E ^ 2 - PhysLibRelativity.GR.VeffNull M L (r l)
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T`
- `hl : 0 ≤ l`
- `hT : l < T`

### `PhysLibRelativity.GR.RayFate.RayTo.unique`

**Two rays with the same start agree** as long as both last.

```lean
theorem PhysLibRelativity.GR.RayFate.RayTo.unique {M L E T : ℝ} {r v : ℝ → ℝ} {T' : ℝ} {r' v' : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T)
  (h' : PhysLibRelativity.GR.RayFate.RayTo M L E r' v' T') (hr : r' 0 = r 0) (hv : v' 0 = v 0)
  {l : ℝ} (hl : 0 ≤ l) (hT : l < T) (hT' : l < T') : r' l = r l ∧ v' l = v l
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T`
- `h' : PhysLibRelativity.GR.RayFate.RayTo M L E r' v' T'`
- `hr : r' 0 = r 0`
- `hv : v' 0 = v 0`
- `hl : 0 ≤ l`
- `hT : l < T`
- `hT' : l < T'`

### `PhysLibRelativity.GR.RayFate.RayTo.exists_maximal`

**A ray whose life is bounded continues to a maximal one**: glue all the rays with its start.

```lean
theorem PhysLibRelativity.GR.RayFate.RayTo.exists_maximal {M L E T : ℝ} {r v : ℝ → ℝ} {B : ℝ}
  (h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T)
  (hB :
    ∀ (T' : ℝ) (r' v' : ℝ → ℝ),
      PhysLibRelativity.GR.RayFate.RayTo M L E r' v' T' → r' 0 = r 0 → v' 0 = v 0 → T' ≤ B) :
  ∃ r' v' T',
    PhysLibRelativity.GR.RayFate.MaximalRay M L E r' v' T' ∧
      T ≤ T' ∧ ∀ l < T, r' l = r l ∧ v' l = v l
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.RayTo M L E r v T`
- `hB : ∀ (T' : ℝ) (r' v' : ℝ → ℝ), PhysLibRelativity.GR.RayFate.RayTo M L E r' v' T' → r' 0 = r 0 → v' 0 = v 0 → T' ≤ B`

### `PhysLibRelativity.GR.RayFate.exists_ray_through`

If the rays from a start last at most `B`, one of them passes any given radius below the start: a solution
of the cut equation that stayed above `ε` would be a ray that lasts too long.

```lean
theorem PhysLibRelativity.GR.RayFate.exists_ray_through {M L E r₀ v₀ B ρ : ℝ}
  (hE : v₀ ^ 2 = E ^ 2 - PhysLibRelativity.GR.VeffNull M L r₀)
  (hB :
    ∀ (T : ℝ) (r v : ℝ → ℝ),
      PhysLibRelativity.GR.RayFate.RayTo M L E r v T → r 0 = r₀ → v 0 = v₀ → T ≤ B)
  (hρ : 0 < ρ) (hρr : ρ < r₀) :
  ∃ r v T,
    PhysLibRelativity.GR.RayFate.RayTo M L E r v T ∧
      r 0 = r₀ ∧ v 0 = v₀ ∧ ∃ l, 0 ≤ l ∧ l < T ∧ r l = ρ
```

Hypotheses:

- `hE : v₀ ^ 2 = E ^ 2 - PhysLibRelativity.GR.VeffNull M L r₀`
- `hB : ∀ (T : ℝ) (r v : ℝ → ℝ), PhysLibRelativity.GR.RayFate.RayTo M L E r v T → r 0 = r₀ → v 0 = v₀ → T ≤ B`
- `hρ : 0 < ρ`
- `hρr : ρ < r₀`

### `PhysLibRelativity.GR.RayFate.MaximalRay.reaches`

**A maximal ray that lasts a finite time passes every radius between its start and `r = 0`.**

```lean
theorem PhysLibRelativity.GR.RayFate.MaximalRay.reaches {M L E T : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.MaximalRay M L E r v T) {ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r 0) :
  ∃ l, 0 ≤ l ∧ l < T ∧ r l = ρ
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.MaximalRay M L E r v T`
- `hρ : 0 < ρ`
- `hρr : ρ ≤ r 0`

### `PhysLibRelativity.GR.RayFate.MaximalRay.crosses`

A maximal ray that lasts a finite time gets to the horizon `r = 2M`, or starts inside it.

```lean
theorem PhysLibRelativity.GR.RayFate.MaximalRay.crosses {M L E T : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.MaximalRay M L E r v T) (hM : 0 < M) :
  ∃ l, 0 ≤ l ∧ l < T ∧ r l ≤ 2 * M
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.MaximalRay M L E r v T`
- `hM : 0 < M`

### `PhysLibRelativity.GR.RayFate.MaximalRay.tendsto_zero`

A maximal ray that has stopped rising tends to `r = 0` at the end of its life.

```lean
theorem PhysLibRelativity.GR.RayFate.MaximalRay.tendsto_zero {M L E T : ℝ} {r v : ℝ → ℝ}
  (h : PhysLibRelativity.GR.RayFate.MaximalRay M L E r v T) {x : ℝ} (hx : 0 ≤ x) (hxT : x < T)
  (hv : ∀ (l : ℝ), x ≤ l → l < T → v l ≤ 0) : Filter.Tendsto r (nhdsWithin T (Set.Iio T)) (nhds 0)
```

Hypotheses:

- `h : PhysLibRelativity.GR.RayFate.MaximalRay M L E r v T`
- `hx : 0 ≤ x`
- `hxT : x < T`
- `hv : ∀ (l : ℝ), x ≤ l → l < T → v l ≤ 0`
