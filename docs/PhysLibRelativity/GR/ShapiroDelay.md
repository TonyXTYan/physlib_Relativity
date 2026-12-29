# First-order Shapiro delay for moving endpoints

Module `PhysLibRelativity.GR.ShapiroDelay`, source [`PhysLibRelativity/GR/ShapiroDelay.lean`](../../../PhysLibRelativity/GR/ShapiroDelay.lean).

Take the weak-field one-way excess time 2M log((S + L)/(S − L)) as input, with
G = c = 1. Here S is the sum of the two distances to a point mass M and L is
the distance between the endpoints. Differentiate with respect to a common
parameter. This does not derive the delay from the field equations or extend
the approximation to rays through the mass.

### `PhysLibRelativity.GR.shapiroDelay`

First-order one-way excess travel time. The physical domain is 0 ≤ L < S.

```lean
def PhysLibRelativity.GR.shapiroDelay (M S L : ℝ) : ℝ
```

Definition:

```lean
noncomputable def shapiroDelay (M S L : ℝ) : ℝ :=
  2 * M * Real.log ((S + L) / (S - L))
```

### `PhysLibRelativity.GR.hasDerivAt_shapiroDelay`

The rate of change of the excess time for differentiable distances.
The parameter can move either or both endpoints.

```lean
theorem PhysLibRelativity.GR.hasDerivAt_shapiroDelay (M : ℝ) {S L : ℝ → ℝ} {s l t : ℝ}
  (hS : HasDerivAt S s t) (hL : HasDerivAt L l t) (h : 0 ≤ L t) (hlt : L t < S t) :
  HasDerivAt (fun u => PhysLibRelativity.GR.shapiroDelay M (S u) (L u))
    (4 * M * (S t * l - L t * s) / (S t ^ 2 - L t ^ 2)) t
```

Hypotheses:

- `hS : HasDerivAt S s t`
- `hL : HasDerivAt L l t`
- `h : 0 ≤ L t`
- `hlt : L t < S t`

### `PhysLibRelativity.GR.shapiro_denominator`

The denominator S² − L² expressed using the Gram determinant of the
two position vectors. Near opposition, evaluating the Gram determinant
by subtraction can still lose precision. In three dimensions the squared
area can instead be evaluated as ‖x × y‖². The nonzero divisor excludes
parallel vectors pointing the same way and endpoints at the origin.
At exact opposition this identity still holds, but the logarithm is singular.

```lean
theorem PhysLibRelativity.GR.shapiro_denominator.{u_1} {E : Type u_1} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] (x y : E) (h : ‖x‖ * ‖y‖ - inner ℝ x y ≠ 0) :
  (‖x‖ + ‖y‖) ^ 2 - ‖x - y‖ ^ 2 =
    2 * (‖x‖ ^ 2 * ‖y‖ ^ 2 - inner ℝ x y ^ 2) / (‖x‖ * ‖y‖ - inner ℝ x y)
```

Hypotheses:

- `h : ‖x‖ * ‖y‖ - inner ℝ x y ≠ 0`
