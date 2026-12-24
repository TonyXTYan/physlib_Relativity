# Orbits in the Schwarzschild exterior: photon sphere and ISCO

Module `PhysLibRelativity.GR.SchwarzschildOrbits`, source [`PhysLibRelativity/GR/SchwarzschildOrbits.lean`](../../../PhysLibRelativity/GR/SchwarzschildOrbits.lean).

Equatorial geodesics (`θ = π/2`), `G = c = 1`, mass `M > 0`, with conserved energy `E` and
angular momentum `L` (per unit mass for massive particles). The radial motion obeys
`ṙ² = E² − V(r)` with

* massive: `V(r) = (1 − 2M/r)(1 + L²/r²)` (`Veff`),
* light:   `V(r) = (1 − 2M/r) L²/r²` (`VeffNull`).

`PhysLibRelativity.GR.PhyslibSchwarzschild` derives this radial equation from Physlib's
Schwarzschild metric components and the normalisation of the four-velocity. That `E` and `L` are
conserved along geodesics (the two Killing vectors) is a hypothesis: no geodesic equation is
solved here.

## Results

* `hasDerivAt_Veff`, `hasDerivAt_dVeff`, `hasDerivAt_VeffNull` : first and second derivatives.
* Light: `dVeffNull_eq_zero_iff` — the only circular photon orbit is the **photon sphere**
  `r = 3M`; `VeffNull_le` — it is the global maximum of the potential (unstable), with value
  `L²/(27M²)`; `no_turning_point_of_lt` and `photonSphere_forbidden_of_gt` — the critical
  impact parameter `b = L/E = 3√3 M` separates capture from scattering.
* Massive: `dVeff_eq_zero_iff` — circular orbits need `L²(r − 3M) = Mr²`;
  `exists_circular_iff` — they exist exactly for `r > 3M`; `Veff_circular` — their energy
  `E² = (r − 2M)²/(r(r − 3M))`; `kepler` — `Ω² = (dφ/dt)² = M/r³` exactly;
  `d2Veff_circular`, `stable_iff` — `V'' = 2M(r − 6M)/(r³(r − 3M))`, so circular orbits are
  stable iff `r > 6M` (**ISCO at `6M`**); `isco_L2`, `isco_E2` — at the ISCO `L² = 12M²`,
  `E² = 8/9`; `marginally_bound` — at `r = 4M`, `E² = 1`.

### `PhysLibRelativity.GR.Veff`

Effective radial potential for massive particles.

```lean
def PhysLibRelativity.GR.Veff (M L r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def Veff (M L r : ℝ) : ℝ := lapse M r * (1 + L ^ 2 / r ^ 2)
```

### `PhysLibRelativity.GR.dVeff`

Its radial derivative.

```lean
def PhysLibRelativity.GR.dVeff (M L r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def dVeff (M L r : ℝ) : ℝ := 2 * (M * r ^ 2 - L ^ 2 * r + 3 * M * L ^ 2) / r ^ 4
```

### `PhysLibRelativity.GR.d2Veff`

Its second radial derivative.

```lean
def PhysLibRelativity.GR.d2Veff (M L r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def d2Veff (M L r : ℝ) : ℝ := -4 * M / r ^ 3 + 6 * L ^ 2 / r ^ 4 - 24 * M * L ^ 2 / r ^ 5
```

### `PhysLibRelativity.GR.VeffNull`

Effective radial potential for light.

```lean
def PhysLibRelativity.GR.VeffNull (M L r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def VeffNull (M L r : ℝ) : ℝ := lapse M r * (L ^ 2 / r ^ 2)
```

### `PhysLibRelativity.GR.dVeffNull`

Its radial derivative.

```lean
def PhysLibRelativity.GR.dVeffNull (M L r : ℝ) : ℝ
```

Definition:

```lean
noncomputable def dVeffNull (M L r : ℝ) : ℝ := 2 * L ^ 2 * (3 * M - r) / r ^ 4
```

### `PhysLibRelativity.GR.Veff_eq`

```lean
theorem PhysLibRelativity.GR.Veff_eq {M L r : ℝ} (hr : r ≠ 0) :
  PhysLibRelativity.GR.Veff M L r = 1 - 2 * M / r + L ^ 2 / r ^ 2 - 2 * M * L ^ 2 / r ^ 3
```

Hypotheses:

- `hr : r ≠ 0`

### `PhysLibRelativity.GR.hasDerivAt_Veff`

```lean
theorem PhysLibRelativity.GR.hasDerivAt_Veff {M L r : ℝ} (hr : r ≠ 0) :
  HasDerivAt (PhysLibRelativity.GR.Veff M L) (PhysLibRelativity.GR.dVeff M L r) r
```

Hypotheses:

- `hr : r ≠ 0`

### `PhysLibRelativity.GR.hasDerivAt_dVeff`

```lean
theorem PhysLibRelativity.GR.hasDerivAt_dVeff {M L r : ℝ} (hr : r ≠ 0) :
  HasDerivAt (PhysLibRelativity.GR.dVeff M L) (PhysLibRelativity.GR.d2Veff M L r) r
```

Hypotheses:

- `hr : r ≠ 0`

### `PhysLibRelativity.GR.hasDerivAt_VeffNull`

```lean
theorem PhysLibRelativity.GR.hasDerivAt_VeffNull {M L r : ℝ} (hr : r ≠ 0) :
  HasDerivAt (PhysLibRelativity.GR.VeffNull M L) (PhysLibRelativity.GR.dVeffNull M L r) r
```

Hypotheses:

- `hr : r ≠ 0`

## Light: the photon sphere

### `PhysLibRelativity.GR.dVeffNull_eq_zero_iff`

The only circular photon orbit is at `r = 3M`.

```lean
theorem PhysLibRelativity.GR.dVeffNull_eq_zero_iff {M L r : ℝ} (hL : L ≠ 0) (hr : 0 < r) :
  PhysLibRelativity.GR.dVeffNull M L r = 0 ↔ r = 3 * M
```

Hypotheses:

- `hL : L ≠ 0`
- `hr : 0 < r`

### `PhysLibRelativity.GR.VeffNull_le`

The photon sphere is the global maximum of the light potential on `r > 0`: circular photon
orbits there are unstable.

```lean
theorem PhysLibRelativity.GR.VeffNull_le {M L r : ℝ} (hM : 0 < M) (hr : 0 < r) :
  PhysLibRelativity.GR.VeffNull M L r ≤ L ^ 2 / (27 * M ^ 2)
```

Hypotheses:

- `hM : 0 < M`
- `hr : 0 < r`

### `PhysLibRelativity.GR.VeffNull_photonSphere`

```lean
theorem PhysLibRelativity.GR.VeffNull_photonSphere {M L : ℝ} (hM : 0 < M) :
  PhysLibRelativity.GR.VeffNull M L (3 * M) = L ^ 2 / (27 * M ^ 2)
```

Hypotheses:

- `hM : 0 < M`

### `PhysLibRelativity.GR.no_turning_point_of_lt`

**Capture.** If `L² < 27M²E²` (impact parameter `b = L/E < 3√3 M`), then `E² > V` at every
radius: an ingoing photon meets no turning point.

```lean
theorem PhysLibRelativity.GR.no_turning_point_of_lt {M L r : ℝ} (hM : 0 < M) {E : ℝ}
  (h : L ^ 2 < 27 * M ^ 2 * E ^ 2) (hr : 0 < r) : PhysLibRelativity.GR.VeffNull M L r < E ^ 2
```

Hypotheses:

- `hM : 0 < M`
- `h : L ^ 2 < 27 * M ^ 2 * E ^ 2`
- `hr : 0 < r`

### `PhysLibRelativity.GR.photonSphere_forbidden_of_gt`

**Scattering.** If `L² > 27M²E²` (`b > 3√3 M`), the photon sphere is a forbidden radius
(`ṙ² = E² − V < 0` there), so a photon coming in from large `r` turns around outside `3M`.

```lean
theorem PhysLibRelativity.GR.photonSphere_forbidden_of_gt {M L : ℝ} (hM : 0 < M) {E : ℝ}
  (h : 27 * M ^ 2 * E ^ 2 < L ^ 2) : E ^ 2 < PhysLibRelativity.GR.VeffNull M L (3 * M)
```

Hypotheses:

- `hM : 0 < M`
- `h : 27 * M ^ 2 * E ^ 2 < L ^ 2`

## Massive particles: circular orbits and the ISCO

### `PhysLibRelativity.GR.dVeff_eq_zero_iff`

Circular orbits (`V' = 0`) satisfy `L²(r − 3M) = Mr²`.

```lean
theorem PhysLibRelativity.GR.dVeff_eq_zero_iff {M L r : ℝ} (hr : 0 < r) :
  PhysLibRelativity.GR.dVeff M L r = 0 ↔ L ^ 2 * (r - 3 * M) = M * r ^ 2
```

Hypotheses:

- `hr : 0 < r`

### `PhysLibRelativity.GR.exists_circular_iff`

Circular orbits exist exactly for `r > 3M`.

```lean
theorem PhysLibRelativity.GR.exists_circular_iff {M r : ℝ} (hM : 0 < M) (hr : 0 < r) :
  (∃ L, PhysLibRelativity.GR.dVeff M L r = 0) ↔ 3 * M < r
```

Hypotheses:

- `hM : 0 < M`
- `hr : 0 < r`

### `PhysLibRelativity.GR.Veff_circular`

Energy of a circular orbit: `E² = V = (r − 2M)²/(r(r − 3M))`.

```lean
theorem PhysLibRelativity.GR.Veff_circular {M L r : ℝ} (hM : 0 < M) (h : 3 * M < r)
  (hL : L ^ 2 = M * r ^ 2 / (r - 3 * M)) :
  PhysLibRelativity.GR.Veff M L r = (r - 2 * M) ^ 2 / (r * (r - 3 * M))
```

Hypotheses:

- `hM : 0 < M`
- `h : 3 * M < r`
- `hL : L ^ 2 = M * r ^ 2 / (r - 3 * M)`

### `PhysLibRelativity.GR.kepler`

**Kepler's third law, exactly.** With `dφ/dτ = L/r²` and `dt/dτ = E/f(r)` on a circular orbit,
`Ω = dφ/dt = L f/(E r²)` satisfies `Ω² = M/r³`.

```lean
theorem PhysLibRelativity.GR.kepler {M L r : ℝ} (hM : 0 < M) (h : 3 * M < r) {E : ℝ}
  (hL : L ^ 2 = M * r ^ 2 / (r - 3 * M)) (hE : E ^ 2 = (r - 2 * M) ^ 2 / (r * (r - 3 * M))) :
  (L * PhysLibRelativity.GR.lapse M r / (E * r ^ 2)) ^ 2 = M / r ^ 3
```

Hypotheses:

- `hM : 0 < M`
- `h : 3 * M < r`
- `hL : L ^ 2 = M * r ^ 2 / (r - 3 * M)`
- `hE : E ^ 2 = (r - 2 * M) ^ 2 / (r * (r - 3 * M))`

### `PhysLibRelativity.GR.d2Veff_circular`

Second derivative of the potential on a circular orbit: `V'' = 2M(r − 6M)/(r³(r − 3M))`.

```lean
theorem PhysLibRelativity.GR.d2Veff_circular {M L r : ℝ} (h : 3 * M < r) (hM : 0 < M)
  (hL : L ^ 2 = M * r ^ 2 / (r - 3 * M)) :
  PhysLibRelativity.GR.d2Veff M L r = 2 * M * (r - 6 * M) / (r ^ 3 * (r - 3 * M))
```

Hypotheses:

- `h : 3 * M < r`
- `hM : 0 < M`
- `hL : L ^ 2 = M * r ^ 2 / (r - 3 * M)`

### `PhysLibRelativity.GR.stable_iff`

**ISCO.** A circular orbit is stable (`V'' > 0`) iff `r > 6M`.

```lean
theorem PhysLibRelativity.GR.stable_iff {M L r : ℝ} (h : 3 * M < r) (hM : 0 < M)
  (hL : L ^ 2 = M * r ^ 2 / (r - 3 * M)) : 0 < PhysLibRelativity.GR.d2Veff M L r ↔ 6 * M < r
```

Hypotheses:

- `h : 3 * M < r`
- `hM : 0 < M`
- `hL : L ^ 2 = M * r ^ 2 / (r - 3 * M)`

### `PhysLibRelativity.GR.isco_L2`

At the ISCO, `L² = 12M²`.

```lean
theorem PhysLibRelativity.GR.isco_L2 {M : ℝ} (hM : 0 < M) : M * (6 * M) ^ 2 / (6 * M - 3 * M) = 12 * M ^ 2
```

Hypotheses:

- `hM : 0 < M`

### `PhysLibRelativity.GR.isco_E2`

At the ISCO, `E² = 8/9`: a particle radiating down to the ISCO has released `1 − √(8/9)`
(about 5.7%) of its rest energy.

```lean
theorem PhysLibRelativity.GR.isco_E2 {M : ℝ} (hM : 0 < M) :
  (6 * M - 2 * M) ^ 2 / (6 * M * (6 * M - 3 * M)) = 8 / 9
```

Hypotheses:

- `hM : 0 < M`

### `PhysLibRelativity.GR.marginally_bound`

**The marginally bound orbit**: at `r = 4M` the circular orbit's energy is its rest energy.

```lean
theorem PhysLibRelativity.GR.marginally_bound {M : ℝ} (hM : 0 < M) {L : ℝ}
  (hL : L ^ 2 = M * (4 * M) ^ 2 / (4 * M - 3 * M)) : PhysLibRelativity.GR.Veff M L (4 * M) = 1
```

Hypotheses:

- `hM : 0 < M`
- `hL : L ^ 2 = M * (4 * M) ^ 2 / (4 * M - 3 * M)`
