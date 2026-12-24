# Special-relativistic kinematics from Physlib's axis boosts

Module `PhysLibRelativity.SR.Kinematics`, source [`PhysLibRelativity/SR/Kinematics.lean`](../../../PhysLibRelativity/SR/Kinematics.lean).

Builds on `LorentzGroup.boost i β hβ` from Physlib (units `c = 1`, signature `(+,−,…,−)`,
`(boost i β • p)⁰ = γ(p⁰ − β pⁱ)`, `(boost i β • p)ⁱ = γ(pⁱ − β p⁰)`).

## Results

* `addVel`, `abs_addVel_lt_one`, `γ_addVel` : relativistic velocity addition
  `β₁ ⊕ β₂ = (β₁ + β₂)/(1 + β₁β₂)` stays below `c`, and `γ(β₁ ⊕ β₂) = γ₁γ₂(1 + β₁β₂)`.
* `boost_smul_boost_smul`, `boost_mul_boost` : two collinear boosts compose to one boost with the
  added velocity (as an action on Lorentz vectors and as an identity in the Lorentz group).
* `tanh_add'`, `boost_tanh_mul_boost_tanh` : rapidities add.
* `time_dilation` : an event on the worldline `x = βt` of a clock moving at `β` has rest-frame
  time `t/γ` and rest-frame position `0`.
* `length_contraction` : for events simultaneous in the lab frame, the rest-frame separation is
  `γ` times the lab separation (a rod of rest length `L` measures `L/γ`).
* `relativity_of_simultaneity` : lab-simultaneous events have rest-frame time difference
  `−γβΔx`.
* `doppler_forward`, `doppler_backward`, `γ_mul_one_sub` : the frequency of light along `+i`
  (resp. `−i`) changes by `√((1 − β)/(1 + β))` (resp. `√((1 + β)/(1 − β))`).

### `PhysLibRelativity.SR.addVel`

Relativistic (collinear) velocity addition, `c = 1`.

```lean
def PhysLibRelativity.SR.addVel (β₁ β₂ : ℝ) : ℝ
```

Definition:

```lean
noncomputable def addVel (β₁ β₂ : ℝ) : ℝ := (β₁ + β₂) / (1 + β₁ * β₂)
```

### `PhysLibRelativity.SR.one_add_mul_pos`

```lean
theorem PhysLibRelativity.SR.one_add_mul_pos {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) : 0 < 1 + β₁ * β₂
```

Hypotheses:

- `h₁ : |β₁| < 1`
- `h₂ : |β₂| < 1`

### `PhysLibRelativity.SR.one_sub_addVel_sq`

```lean
theorem PhysLibRelativity.SR.one_sub_addVel_sq {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
  1 - PhysLibRelativity.SR.addVel β₁ β₂ ^ 2 = (1 - β₁ ^ 2) * (1 - β₂ ^ 2) / (1 + β₁ * β₂) ^ 2
```

Hypotheses:

- `h₁ : |β₁| < 1`
- `h₂ : |β₂| < 1`

### `PhysLibRelativity.SR.one_sub_sq_pos`

```lean
theorem PhysLibRelativity.SR.one_sub_sq_pos {β : ℝ} (h : |β| < 1) : 0 < 1 - β ^ 2
```

Hypotheses:

- `h : |β| < 1`

### `PhysLibRelativity.SR.abs_addVel_lt_one`

Adding two sub-light speeds gives a sub-light speed.

```lean
theorem PhysLibRelativity.SR.abs_addVel_lt_one {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
  |PhysLibRelativity.SR.addVel β₁ β₂| < 1
```

Hypotheses:

- `h₁ : |β₁| < 1`
- `h₂ : |β₂| < 1`

### `PhysLibRelativity.SR.γ_addVel`

```lean
theorem PhysLibRelativity.SR.γ_addVel {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
  LorentzGroup.γ (PhysLibRelativity.SR.addVel β₁ β₂) =
    LorentzGroup.γ β₁ * LorentzGroup.γ β₂ * (1 + β₁ * β₂)
```

Hypotheses:

- `h₁ : |β₁| < 1`
- `h₂ : |β₂| < 1`

### `PhysLibRelativity.SR.boost_smul_boost_smul`

**Velocity addition.** Two collinear boosts act on a Lorentz vector as one boost with the
relativistically added velocity.

```lean
theorem PhysLibRelativity.SR.boost_smul_boost_smul {d : ℕ} (i : Fin d) {β₁ β₂ : ℝ} (h₁ : |β₁| < 1)
  (h₂ : |β₂| < 1) (p : Lorentz.Vector d) :
  LorentzGroup.boost i β₁ h₁ • LorentzGroup.boost i β₂ h₂ • p =
    LorentzGroup.boost i (PhysLibRelativity.SR.addVel β₁ β₂) ⋯ • p
```

Hypotheses:

- `h₁ : |β₁| < 1`
- `h₂ : |β₂| < 1`

### `PhysLibRelativity.SR.eq_of_smul_eq`

Lorentz-group elements are determined by their action on Lorentz vectors.

```lean
theorem PhysLibRelativity.SR.eq_of_smul_eq {d : ℕ} {Λ Λ' : ↑(LorentzGroup d)}
  (h : ∀ (p : Lorentz.Vector d), Λ • p = Λ' • p) : Λ = Λ'
```

Hypotheses:

- `h : ∀ (p : Lorentz.Vector d), Λ • p = Λ' • p`

### `PhysLibRelativity.SR.boost_mul_boost`

**Velocity addition** as an identity in the Lorentz group.

```lean
theorem PhysLibRelativity.SR.boost_mul_boost {d : ℕ} (i : Fin d) {β₁ β₂ : ℝ} (h₁ : |β₁| < 1)
  (h₂ : |β₂| < 1) :
  LorentzGroup.boost i β₁ h₁ * LorentzGroup.boost i β₂ h₂ =
    LorentzGroup.boost i (PhysLibRelativity.SR.addVel β₁ β₂) ⋯
```

Hypotheses:

- `h₁ : |β₁| < 1`
- `h₂ : |β₂| < 1`

### `PhysLibRelativity.SR.abs_tanh_lt_one`

```lean
theorem PhysLibRelativity.SR.abs_tanh_lt_one (r : ℝ) : |Real.tanh r| < 1
```

### `PhysLibRelativity.SR.tanh_add'`

The hyperbolic tangent addition formula.

```lean
theorem PhysLibRelativity.SR.tanh_add' (r s : ℝ) :
  Real.tanh (r + s) = PhysLibRelativity.SR.addVel (Real.tanh r) (Real.tanh s)
```

### `PhysLibRelativity.SR.boost_tanh_mul_boost_tanh`

**Rapidities add** under composition of collinear boosts.

```lean
theorem PhysLibRelativity.SR.boost_tanh_mul_boost_tanh {d : ℕ} (i : Fin d) (r s : ℝ) :
  LorentzGroup.boost i (Real.tanh r) ⋯ * LorentzGroup.boost i (Real.tanh s) ⋯ =
    LorentzGroup.boost i (Real.tanh (r + s)) ⋯
```

### `PhysLibRelativity.SR.γ_mul_one_sub_sq`

```lean
theorem PhysLibRelativity.SR.γ_mul_one_sub_sq {β : ℝ} (h : |β| < 1) :
  LorentzGroup.γ β * (1 - β ^ 2) = 1 / LorentzGroup.γ β
```

Hypotheses:

- `h : |β| < 1`

### `PhysLibRelativity.SR.time_dilation`

**Time dilation.** An event on the worldline `xⁱ = β t` (other coordinates arbitrary) of a
clock moving at speed `β` along axis `i` has rest-frame time `t/γ` and rest-frame position `0`
along `i`.

```lean
theorem PhysLibRelativity.SR.time_dilation {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1) (p : Lorentz.Vector d)
  (hp : p.val (Sum.inr i) = β * p.val (Sum.inl 0)) :
  (LorentzGroup.boost i β hβ • p).val (Sum.inl 0) = p.val (Sum.inl 0) / LorentzGroup.γ β ∧
    (LorentzGroup.boost i β hβ • p).val (Sum.inr i) = 0
```

Hypotheses:

- `hβ : |β| < 1`
- `hp : p.val (Sum.inr i) = β * p.val (Sum.inl 0)`

### `PhysLibRelativity.SR.γ_pos`

```lean
theorem PhysLibRelativity.SR.γ_pos {β : ℝ} (h : |β| < 1) : 0 < LorentzGroup.γ β
```

Hypotheses:

- `h : |β| < 1`

### `PhysLibRelativity.SR.length_contraction`

**Length contraction.** For two events simultaneous in the lab frame, the separation along
the boost axis in the moving (rest) frame is `γ` times the lab separation. A rod at rest in the
moving frame with length `L` therefore measures `L/γ` in the lab.

```lean
theorem PhysLibRelativity.SR.length_contraction {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1)
  (p q : Lorentz.Vector d) (hsim : p.val (Sum.inl 0) = q.val (Sum.inl 0)) :
  (LorentzGroup.boost i β hβ • p).val (Sum.inr i) -
      (LorentzGroup.boost i β hβ • q).val (Sum.inr i) =
    LorentzGroup.γ β * (p.val (Sum.inr i) - q.val (Sum.inr i))
```

Hypotheses:

- `hβ : |β| < 1`
- `hsim : p.val (Sum.inl 0) = q.val (Sum.inl 0)`

### `PhysLibRelativity.SR.length_contraction_lab`

```lean
theorem PhysLibRelativity.SR.length_contraction_lab {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1)
  (p q : Lorentz.Vector d) (hsim : p.val (Sum.inl 0) = q.val (Sum.inl 0)) :
  p.val (Sum.inr i) - q.val (Sum.inr i) =
    ((LorentzGroup.boost i β hβ • p).val (Sum.inr i) -
        (LorentzGroup.boost i β hβ • q).val (Sum.inr i)) /
      LorentzGroup.γ β
```

Hypotheses:

- `hβ : |β| < 1`
- `hsim : p.val (Sum.inl 0) = q.val (Sum.inl 0)`

### `PhysLibRelativity.SR.relativity_of_simultaneity`

**Relativity of simultaneity.** Lab-simultaneous events separated by `Δx` along the boost
axis have rest-frame time difference `−γβΔx`, nonzero whenever `β ≠ 0` and `Δx ≠ 0`.

```lean
theorem PhysLibRelativity.SR.relativity_of_simultaneity {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1)
  (p q : Lorentz.Vector d) (hsim : p.val (Sum.inl 0) = q.val (Sum.inl 0)) :
  (LorentzGroup.boost i β hβ • p).val (Sum.inl 0) -
      (LorentzGroup.boost i β hβ • q).val (Sum.inl 0) =
    -(LorentzGroup.γ β * β) * (p.val (Sum.inr i) - q.val (Sum.inr i))
```

Hypotheses:

- `hβ : |β| < 1`
- `hsim : p.val (Sum.inl 0) = q.val (Sum.inl 0)`

### `PhysLibRelativity.SR.relativity_of_simultaneity_ne`

```lean
theorem PhysLibRelativity.SR.relativity_of_simultaneity_ne {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1)
  (hβ0 : β ≠ 0) (p q : Lorentz.Vector d) (hsim : p.val (Sum.inl 0) = q.val (Sum.inl 0))
  (hx : p.val (Sum.inr i) ≠ q.val (Sum.inr i)) :
  (LorentzGroup.boost i β hβ • p).val (Sum.inl 0) ≠ (LorentzGroup.boost i β hβ • q).val (Sum.inl 0)
```

Hypotheses:

- `hβ : |β| < 1`
- `hβ0 : β ≠ 0`
- `hsim : p.val (Sum.inl 0) = q.val (Sum.inl 0)`
- `hx : p.val (Sum.inr i) ≠ q.val (Sum.inr i)`

### `PhysLibRelativity.SR.γ_mul_one_sub`

The Doppler factor: `γ(1 − β) = √((1 − β)/(1 + β))`.

```lean
theorem PhysLibRelativity.SR.γ_mul_one_sub {β : ℝ} (h : |β| < 1) :
  LorentzGroup.γ β * (1 - β) = √((1 - β) / (1 + β))
```

Hypotheses:

- `h : |β| < 1`

### `PhysLibRelativity.SR.γ_mul_one_add`

```lean
theorem PhysLibRelativity.SR.γ_mul_one_add {β : ℝ} (h : |β| < 1) :
  LorentzGroup.γ β * (1 + β) = √((1 + β) / (1 - β))
```

Hypotheses:

- `h : |β| < 1`

### `PhysLibRelativity.SR.doppler_forward`

**Relativistic Doppler shift (forward).** A null wave vector along `+i`
(`kⁱ = k⁰ = ω`) has frequency `√((1 − β)/(1 + β)) ω` in a frame moving at `β` along `+i`
(redshift for a receding observer).

```lean
theorem PhysLibRelativity.SR.doppler_forward {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1)
  (k : Lorentz.Vector d) (hk : k.val (Sum.inr i) = k.val (Sum.inl 0)) :
  (LorentzGroup.boost i β hβ • k).val (Sum.inl 0) = √((1 - β) / (1 + β)) * k.val (Sum.inl 0)
```

Hypotheses:

- `hβ : |β| < 1`
- `hk : k.val (Sum.inr i) = k.val (Sum.inl 0)`

### `PhysLibRelativity.SR.doppler_backward`

**Relativistic Doppler shift (backward).** A null wave vector along `−i`
(`kⁱ = −k⁰`) has frequency `√((1 + β)/(1 − β)) ω` in a frame moving at `β` along `+i`
(blueshift for an approaching observer).

```lean
theorem PhysLibRelativity.SR.doppler_backward {d : ℕ} (i : Fin d) {β : ℝ} (hβ : |β| < 1)
  (k : Lorentz.Vector d) (hk : k.val (Sum.inr i) = -k.val (Sum.inl 0)) :
  (LorentzGroup.boost i β hβ • k).val (Sum.inl 0) = √((1 + β) / (1 - β)) * k.val (Sum.inl 0)
```

Hypotheses:

- `hβ : |β| < 1`
- `hk : k.val (Sum.inr i) = -k.val (Sum.inl 0)`
