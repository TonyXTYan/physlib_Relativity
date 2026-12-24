# Hyperbolic motion and the Rindler horizon

Module `PhysLibRelativity.SR.HyperbolicMotion`, source [`PhysLibRelativity/SR/HyperbolicMotion.lean`](../../../PhysLibRelativity/SR/HyperbolicMotion.lean).

Units with `c = 1`, one space dimension. An observer with constant proper acceleration `a > 0`
follows the worldline `t(τ) = sinh(aτ)/a`, `x(τ) = cosh(aτ)/a`, parametrised by proper time `τ`.

## Results

* `hypX_sq_sub_hypT_sq` : the worldline is the hyperbola `x² − t² = 1/a²`.
* `fourVelocity_norm` : `(dt/dτ)² − (dx/dτ)² = 1`, so `τ` is proper time.
* `fourAcceleration_norm`, `fourVelocity_orthogonal_fourAcceleration` : the four-acceleration is
  orthogonal to the four-velocity and has Minkowski norm `a² ` (proper acceleration `a`).
* `abs_coordVelocity_lt_one` : the coordinate speed `tanh(aτ)` stays below `c`.
* `hypX_sub_hypT` : the null coordinate `x − t = e^{−aτ}/a` along the worldline.
* `receivesRightRay_iff` : a right-moving light ray from `(t₀, x₀)` reaches the observer iff
  `x₀ − t₀ > 0`, at the unique proper time `τ = −log(a (x₀ − t₀))/a` (if that point is not
  earlier than the emission).
* `causalPast_iff` (**Rindler horizon**) : an event `(t₀, x₀)` lies in the causal past of some
  point of the worldline iff `t₀ < x₀`. Events with `t₀ ≥ x₀` can never send the observer any
  signal at or below light speed.

The model is the exact flat-spacetime one; no constant-velocity or small-acceleration assumption
is used. Signals are "causal" in the sense `|Δx| ≤ Δt`.

### `PhysLibRelativity.SR.hypT`

Coordinate time along the hyperbolic worldline, as a function of proper time.

```lean
def PhysLibRelativity.SR.hypT (a τ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def hypT (a τ : ℝ) : ℝ := sinh (a * τ) / a
```

### `PhysLibRelativity.SR.hypX`

Coordinate position along the hyperbolic worldline, as a function of proper time.

```lean
def PhysLibRelativity.SR.hypX (a τ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def hypX (a τ : ℝ) : ℝ := cosh (a * τ) / a
```

### `PhysLibRelativity.SR.hypX_sq_sub_hypT_sq`

```lean
theorem PhysLibRelativity.SR.hypX_sq_sub_hypT_sq {a : ℝ} (ha : a ≠ 0) (τ : ℝ) :
  PhysLibRelativity.SR.hypX a τ ^ 2 - PhysLibRelativity.SR.hypT a τ ^ 2 = 1 / a ^ 2
```

Hypotheses:

- `ha : a ≠ 0`

### `PhysLibRelativity.SR.hasDerivAt_hypT`

```lean
theorem PhysLibRelativity.SR.hasDerivAt_hypT {a : ℝ} (ha : a ≠ 0) (τ : ℝ) :
  HasDerivAt (PhysLibRelativity.SR.hypT a) (Real.cosh (a * τ)) τ
```

Hypotheses:

- `ha : a ≠ 0`

### `PhysLibRelativity.SR.hasDerivAt_hypX`

```lean
theorem PhysLibRelativity.SR.hasDerivAt_hypX {a : ℝ} (ha : a ≠ 0) (τ : ℝ) :
  HasDerivAt (PhysLibRelativity.SR.hypX a) (Real.sinh (a * τ)) τ
```

Hypotheses:

- `ha : a ≠ 0`

### `PhysLibRelativity.SR.fourVelocity_norm`

The four-velocity `(cosh aτ, sinh aτ)` is a unit timelike vector: `τ` is proper time.

```lean
theorem PhysLibRelativity.SR.fourVelocity_norm {a : ℝ} (τ : ℝ) :
  Real.cosh (a * τ) ^ 2 - Real.sinh (a * τ) ^ 2 = 1
```

### `PhysLibRelativity.SR.hasDerivAt_fourVelocity_t`

```lean
theorem PhysLibRelativity.SR.hasDerivAt_fourVelocity_t {a : ℝ} (τ : ℝ) :
  HasDerivAt (fun s => Real.cosh (a * s)) (a * Real.sinh (a * τ)) τ
```

### `PhysLibRelativity.SR.hasDerivAt_fourVelocity_x`

```lean
theorem PhysLibRelativity.SR.hasDerivAt_fourVelocity_x {a : ℝ} (τ : ℝ) :
  HasDerivAt (fun s => Real.sinh (a * s)) (a * Real.cosh (a * τ)) τ
```

### `PhysLibRelativity.SR.fourAcceleration_norm`

The four-acceleration `(a sinh aτ, a cosh aτ)` has Minkowski norm `-a²` in signature
`(+,-)`, i.e. the proper acceleration is `|a|`.

```lean
theorem PhysLibRelativity.SR.fourAcceleration_norm {a : ℝ} (τ : ℝ) :
  (a * Real.sinh (a * τ)) ^ 2 - (a * Real.cosh (a * τ)) ^ 2 = -a ^ 2
```

### `PhysLibRelativity.SR.fourVelocity_orthogonal_fourAcceleration`

```lean
theorem PhysLibRelativity.SR.fourVelocity_orthogonal_fourAcceleration {a : ℝ} (τ : ℝ) :
  Real.cosh (a * τ) * (a * Real.sinh (a * τ)) - Real.sinh (a * τ) * (a * Real.cosh (a * τ)) = 0
```

### `PhysLibRelativity.SR.abs_coordVelocity_lt_one`

The coordinate velocity `dx/dt = tanh(aτ)` is below the speed of light.

```lean
theorem PhysLibRelativity.SR.abs_coordVelocity_lt_one {a : ℝ} (τ : ℝ) :
  |Real.sinh (a * τ) / Real.cosh (a * τ)| < 1
```

### `PhysLibRelativity.SR.hypX_sub_hypT`

The null coordinate `x − t` along the worldline.

```lean
theorem PhysLibRelativity.SR.hypX_sub_hypT {a : ℝ} (τ : ℝ) :
  PhysLibRelativity.SR.hypX a τ - PhysLibRelativity.SR.hypT a τ = Real.exp (-(a * τ)) / a
```

### `PhysLibRelativity.SR.hypX_add_hypT`

```lean
theorem PhysLibRelativity.SR.hypX_add_hypT {a : ℝ} (τ : ℝ) :
  PhysLibRelativity.SR.hypX a τ + PhysLibRelativity.SR.hypT a τ = Real.exp (a * τ) / a
```

### `PhysLibRelativity.SR.hypX_sub_hypT_pos`

```lean
theorem PhysLibRelativity.SR.hypX_sub_hypT_pos {a : ℝ} (ha : 0 < a) (τ : ℝ) :
  0 < PhysLibRelativity.SR.hypX a τ - PhysLibRelativity.SR.hypT a τ
```

Hypotheses:

- `ha : 0 < a`

### `PhysLibRelativity.SR.ReceivesRightRay`

A right-moving light ray from the event `(t₀, x₀)` reaches the observer at proper time `τ`:
the worldline point is `(t₀ + s, x₀ + s)` for some `s ≥ 0`.

```lean
def PhysLibRelativity.SR.ReceivesRightRay (a t₀ x₀ τ : ℝ) : Prop
```

Definition:

```lean
def ReceivesRightRay (a t₀ x₀ τ : ℝ) : Prop :=
  ∃ s : ℝ, 0 ≤ s ∧ hypT a τ = t₀ + s ∧ hypX a τ = x₀ + s
```

### `PhysLibRelativity.SR.receivesRightRay_iff`

Exact reception time of a right-moving light ray by the uniformly accelerated observer.

```lean
theorem PhysLibRelativity.SR.receivesRightRay_iff {a : ℝ} (ha : 0 < a) (t₀ x₀ τ : ℝ) :
  PhysLibRelativity.SR.ReceivesRightRay a t₀ x₀ τ ↔
    0 < x₀ - t₀ ∧ τ = -Real.log (a * (x₀ - t₀)) / a ∧ t₀ ≤ PhysLibRelativity.SR.hypT a τ
```

Hypotheses:

- `ha : 0 < a`

### `PhysLibRelativity.SR.InCausalPast`

The event `(t₀, x₀)` is in the causal past of the worldline point at proper time `τ`.

```lean
def PhysLibRelativity.SR.InCausalPast (a t₀ x₀ τ : ℝ) : Prop
```

Definition:

```lean
def InCausalPast (a t₀ x₀ τ : ℝ) : Prop := |hypX a τ - x₀| ≤ hypT a τ - t₀
```

### `PhysLibRelativity.SR.causalPast_iff`

**Rindler horizon.** An event can influence the uniformly accelerated observer (lies in the
causal past of some point of the worldline) iff `t₀ < x₀`. The null line `x = t` is a horizon:
events on or beyond it never reach the observer, even though the observer moves slower than
light at every instant.

```lean
theorem PhysLibRelativity.SR.causalPast_iff {a : ℝ} (ha : 0 < a) (t₀ x₀ : ℝ) :
  (∃ τ, PhysLibRelativity.SR.InCausalPast a t₀ x₀ τ) ↔ t₀ < x₀
```

Hypotheses:

- `ha : 0 < a`
