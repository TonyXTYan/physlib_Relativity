# Aberration of light and the Doppler shift in any direction

Module `PhysLibRelativity.SR.Aberration`, source [`PhysLibRelativity/SR/Aberration.lean`](../../../PhysLibRelativity/SR/Aberration.lean).

Conventions as in `PhysLibRelativity.SR.Kinematics` (Physlib's `boost i β`, `c = 1`). A light ray
(null wave vector `k`) travels at angle `θ` to the boost axis `i` when `kⁱ = cos θ · k⁰`; the
other spatial components carry `sin θ`. The hypotheses below use only the component `kⁱ`, so they
need neither the null condition nor a choice of transverse direction.

## Results

* `doppler_general` : `ω' = γ(1 − β cos θ) ω`, the Doppler shift in any direction
  (`doppler_forward`/`doppler_backward` are `cos θ = ±1`; `cos θ = 0` gives the transverse shift
  `ω' = γ ω`).
* `aberration` : `cos θ' = (cos θ − β)/(1 − β cos θ)`, as `k'ⁱ = cos θ' · k'⁰`.
* `transverse_unchanged` : components perpendicular to the boost axis are unchanged, so
  `sin θ' = sin θ / (γ(1 − β cos θ))` (`sin_aberration`).
* `abs_aberration_le` : the new direction cosine lies in `[−1, 1]`.
* `aberration_halfAngle` : `tan²(θ'/2) = ((1 + β)/(1 − β)) tan²(θ/2)`, written with
  `tan²(θ/2) = (1 − cos θ)/(1 + cos θ)`.
* `headlight` : light emitted at right angles in the source frame (`cos θ = 0`) arrives at
  `cos θ' = −β`, i.e. is swept towards the direction of the source's motion `−i` in the
  boosted frame.

### `PhysLibRelativity.SR.one_sub_mul_pos`

```lean
theorem PhysLibRelativity.SR.one_sub_mul_pos {β c : ℝ} (hβ : |β| < 1) (hc : |c| ≤ 1) : 0 < 1 - β * c
```

Hypotheses:

- `hβ : |β| < 1`
- `hc : |c| ≤ 1`

### `PhysLibRelativity.SR.doppler_general`

**Doppler shift in any direction.**

```lean
theorem PhysLibRelativity.SR.doppler_general {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1)
  (k : Lorentz.Vector d) (c : ℝ) (hk : k.val (Sum.inr i) = c * k.val (Sum.inl 0)) :
  (LorentzGroup.boost i β hβ • k).val (Sum.inl 0) =
    LorentzGroup.γ β * (1 - β * c) * k.val (Sum.inl 0)
```

Hypotheses:

- `hβ : |β| < 1`
- `hk : k.val (Sum.inr i) = c * k.val (Sum.inl 0)`

### `PhysLibRelativity.SR.aberration`

**Aberration of light.** If the ray makes direction cosine `c = cos θ` with the boost axis,
then in the boosted frame its direction cosine is `(c − β)/(1 − βc)`.

```lean
theorem PhysLibRelativity.SR.aberration {d : ℕ} (i : Fin d) {β c : ℝ} (hβ : |β| < 1) (hc : |c| ≤ 1)
  (k : Lorentz.Vector d) (hk : k.val (Sum.inr i) = c * k.val (Sum.inl 0)) :
  (LorentzGroup.boost i β hβ • k).val (Sum.inr i) =
    (c - β) / (1 - β * c) * (LorentzGroup.boost i β hβ • k).val (Sum.inl 0)
```

Hypotheses:

- `hβ : |β| < 1`
- `hc : |c| ≤ 1`
- `hk : k.val (Sum.inr i) = c * k.val (Sum.inl 0)`

### `PhysLibRelativity.SR.transverse_unchanged`

Spatial components perpendicular to the boost axis are unchanged.

```lean
theorem PhysLibRelativity.SR.transverse_unchanged {d : ℕ} (i j : Fin d) (hji : j ≠ i) {β : ℝ} (hβ : |β| < 1)
  (k : Lorentz.Vector d) : (LorentzGroup.boost i β hβ • k).val (Sum.inr j) = k.val (Sum.inr j)
```

Hypotheses:

- `hji : j ≠ i`
- `hβ : |β| < 1`

### `PhysLibRelativity.SR.sin_aberration`

The transverse direction component (`sin θ` times the transverse unit direction) scales
by `1/(γ(1 − β cos θ))`, the reciprocal of the Doppler factor.

```lean
theorem PhysLibRelativity.SR.sin_aberration {d : ℕ} (i j : Fin d) (hji : j ≠ i) {β c s : ℝ} (hβ : |β| < 1)
  (hc : |c| ≤ 1) (k : Lorentz.Vector d) (hk : k.val (Sum.inr i) = c * k.val (Sum.inl 0))
  (hs : k.val (Sum.inr j) = s * k.val (Sum.inl 0)) :
  (LorentzGroup.boost i β hβ • k).val (Sum.inr j) =
    s / (LorentzGroup.γ β * (1 - β * c)) * (LorentzGroup.boost i β hβ • k).val (Sum.inl 0)
```

Hypotheses:

- `hji : j ≠ i`
- `hβ : |β| < 1`
- `hc : |c| ≤ 1`
- `hk : k.val (Sum.inr i) = c * k.val (Sum.inl 0)`
- `hs : k.val (Sum.inr j) = s * k.val (Sum.inl 0)`

### `PhysLibRelativity.SR.abs_aberration_le`

The aberrated direction cosine is a cosine.

```lean
theorem PhysLibRelativity.SR.abs_aberration_le {β c : ℝ} (hβ : |β| < 1) (hc : |c| ≤ 1) :
  |(c - β) / (1 - β * c)| ≤ 1
```

Hypotheses:

- `hβ : |β| < 1`
- `hc : |c| ≤ 1`

### `PhysLibRelativity.SR.aberration_halfAngle`

**Half-angle form of aberration:** `tan²(θ'/2) = ((1 + β)/(1 − β)) tan²(θ/2)`, with
`tan²(θ/2) = (1 − cos θ)/(1 + cos θ)`.

```lean
theorem PhysLibRelativity.SR.aberration_halfAngle {β c : ℝ} (hβ : |β| < 1) (hc : |c| < 1) :
  (1 - (c - β) / (1 - β * c)) / (1 + (c - β) / (1 - β * c)) =
    (1 + β) / (1 - β) * ((1 - c) / (1 + c))
```

Hypotheses:

- `hβ : |β| < 1`
- `hc : |c| < 1`

### `PhysLibRelativity.SR.headlight`

**Headlight effect.** A ray at right angles to the boost axis in the original frame
(`kⁱ = 0`) has direction cosine `−β` in the boosted frame: it is tilted towards `−i`, the
direction in which the original frame moves as seen from the boosted one.

```lean
theorem PhysLibRelativity.SR.headlight {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) (k : Lorentz.Vector d)
  (hk : k.val (Sum.inr i) = 0) :
  (LorentzGroup.boost i β hβ • k).val (Sum.inr i) =
    -β * (LorentzGroup.boost i β hβ • k).val (Sum.inl 0)
```

Hypotheses:

- `hβ : |β| < 1`
- `hk : k.val (Sum.inr i) = 0`
