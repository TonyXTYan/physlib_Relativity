# Non-collinear boosts: the Thomas–Wigner effect

Module `PhysLibRelativity.SR.ThomasWigner`, source [`PhysLibRelativity/SR/ThomasWigner.lean`](../../../PhysLibRelativity/SR/ThomasWigner.lean).

Two boosts along different axes `i ≠ j` (Physlib's `boost`, `c = 1`), with nonzero speeds.

## Results

* `boost_mul_boost_apply_ij`, `boost_mul_boost_apply_ji` : the two off-diagonal spatial
  entries of `B_i(β₁) B_j(β₂)` are `γ₁γ₂β₁β₂` and `0`.
* `boost_mul_boost_not_symm` : the product is not a symmetric matrix. Physlib's
  `boost_transpose_matrix_eq_self` says every axis boost is symmetric, so
  `boost_mul_boost_ne_boost` : the product is not a boost along any axis.
* `boost_mul_boost_ne_comm` : non-collinear boosts do not commute.
* `inv_boost_mul_boost_smul_time` : the frame reached by `B_i(β₁) B_j(β₂)` moves, relative to
  the original frame, with four-velocity `γ₁γ₂ (1, β₁/γ₂ eᵢ + β₂ eⱼ)`.
* `composite_velocity_speed_eq`, `composite_velocity_ne` : the two orders give the same speed
  but different directions (`(β₁/γ₂, β₂)` versus `(β₁, β₂/γ₁)`). The angle between them is the
  Wigner rotation; its explicit value and the decomposition of the product into a boost times a
  rotation are not proved here.

### `PhysLibRelativity.SR.entry_eq_smul_basis`

Matrix entries of a Lorentz transformation as components of its action on basis vectors.

```lean
theorem PhysLibRelativity.SR.entry_eq_smul_basis {d : ℕ} (Λ : ↑(LorentzGroup d)) (μ ν : Fin 1 ⊕ Fin d) :
  ↑Λ μ ν = (Λ • Lorentz.Vector.basis ν).val μ
```

### `PhysLibRelativity.SR.boost_mul_boost_apply_ij`

```lean
theorem PhysLibRelativity.SR.boost_mul_boost_apply_ij {d : ℕ} {i j : Fin d} {β₁ β₂ : ℝ} (hij : i ≠ j)
  (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
  ↑(LorentzGroup.boost i β₁ h₁ * LorentzGroup.boost j β₂ h₂) (Sum.inr i) (Sum.inr j) =
    LorentzGroup.γ β₁ * LorentzGroup.γ β₂ * β₁ * β₂
```

Hypotheses:

- `hij : i ≠ j`
- `h₁ : |β₁| < 1`
- `h₂ : |β₂| < 1`

### `PhysLibRelativity.SR.boost_mul_boost_apply_ji`

```lean
theorem PhysLibRelativity.SR.boost_mul_boost_apply_ji {d : ℕ} {i j : Fin d} {β₁ β₂ : ℝ} (hij : i ≠ j)
  (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
  ↑(LorentzGroup.boost i β₁ h₁ * LorentzGroup.boost j β₂ h₂) (Sum.inr j) (Sum.inr i) = 0
```

Hypotheses:

- `hij : i ≠ j`
- `h₁ : |β₁| < 1`
- `h₂ : |β₂| < 1`

### `PhysLibRelativity.SR.γ_ne_zero`

```lean
theorem PhysLibRelativity.SR.γ_ne_zero {β₁ : ℝ} (h : |β₁| < 1) : LorentzGroup.γ β₁ ≠ 0
```

Hypotheses:

- `h : |β₁| < 1`

### `PhysLibRelativity.SR.boost_mul_boost_not_symm`

The product of two non-collinear boosts is not symmetric.

```lean
theorem PhysLibRelativity.SR.boost_mul_boost_not_symm {d : ℕ} {i j : Fin d} {β₁ β₂ : ℝ} (hij : i ≠ j)
  (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
  (↑(LorentzGroup.boost i β₁ h₁ * LorentzGroup.boost j β₂ h₂)).transpose ≠
    ↑(LorentzGroup.boost i β₁ h₁ * LorentzGroup.boost j β₂ h₂)
```

Hypotheses:

- `hij : i ≠ j`
- `h₁ : |β₁| < 1`
- `h₂ : |β₂| < 1`
- `hβ₁ : β₁ ≠ 0`
- `hβ₂ : β₂ ≠ 0`

### `PhysLibRelativity.SR.boost_mul_boost_ne_boost`

The product of two non-collinear boosts is not a boost along any axis.

```lean
theorem PhysLibRelativity.SR.boost_mul_boost_ne_boost {d : ℕ} {i j : Fin d} {β₁ β₂ : ℝ} (hij : i ≠ j)
  (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) (k : Fin d) (β : ℝ) (hβ : |β| < 1) :
  LorentzGroup.boost i β₁ h₁ * LorentzGroup.boost j β₂ h₂ ≠ LorentzGroup.boost k β hβ
```

Hypotheses:

- `hij : i ≠ j`
- `h₁ : |β₁| < 1`
- `h₂ : |β₂| < 1`
- `hβ₁ : β₁ ≠ 0`
- `hβ₂ : β₂ ≠ 0`
- `hβ : |β| < 1`

### `PhysLibRelativity.SR.boost_mul_boost_ne_comm`

Non-collinear boosts do not commute.

```lean
theorem PhysLibRelativity.SR.boost_mul_boost_ne_comm {d : ℕ} {i j : Fin d} {β₁ β₂ : ℝ} (hij : i ≠ j)
  (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0) :
  LorentzGroup.boost i β₁ h₁ * LorentzGroup.boost j β₂ h₂ ≠
    LorentzGroup.boost j β₂ h₂ * LorentzGroup.boost i β₁ h₁
```

Hypotheses:

- `hij : i ≠ j`
- `h₁ : |β₁| < 1`
- `h₂ : |β₂| < 1`
- `hβ₁ : β₁ ≠ 0`
- `hβ₂ : β₂ ≠ 0`

### `PhysLibRelativity.SR.inv_boost_mul_boost_smul_time`

The four-velocity of the doubly boosted frame relative to the original frame, from
`(B_i(β₁) B_j(β₂))⁻¹ e₀ = B_j(−β₂) B_i(−β₁) e₀`.

```lean
theorem PhysLibRelativity.SR.inv_boost_mul_boost_smul_time {d : ℕ} {i j : Fin d} {β₁ β₂ : ℝ} (hij : i ≠ j)
  (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
  have u :=
    (LorentzGroup.boost i β₁ h₁ * LorentzGroup.boost j β₂ h₂)⁻¹ • Lorentz.Vector.basis (Sum.inl 0);
  u.val (Sum.inl 0) = LorentzGroup.γ β₁ * LorentzGroup.γ β₂ ∧
    u.val (Sum.inr i) = LorentzGroup.γ β₁ * β₁ ∧
      u.val (Sum.inr j) = LorentzGroup.γ β₁ * LorentzGroup.γ β₂ * β₂
```

Hypotheses:

- `hij : i ≠ j`
- `h₁ : |β₁| < 1`
- `h₂ : |β₂| < 1`

### `PhysLibRelativity.SR.inv_γ_sq`

```lean
theorem PhysLibRelativity.SR.inv_γ_sq {β₁ : ℝ} (h : |β₁| < 1) : 1 / LorentzGroup.γ β₁ ^ 2 = 1 - β₁ ^ 2
```

Hypotheses:

- `h : |β₁| < 1`

### `PhysLibRelativity.SR.composite_velocity_speed_eq`

Both orders of composition give the same speed: `(β₁/γ₂)² + β₂² = β₁² + (β₂/γ₁)²`.

```lean
theorem PhysLibRelativity.SR.composite_velocity_speed_eq {β₁ β₂ : ℝ} (h₁ : |β₁| < 1) (h₂ : |β₂| < 1) :
  (β₁ / LorentzGroup.γ β₂) ^ 2 + β₂ ^ 2 = β₁ ^ 2 + (β₂ / LorentzGroup.γ β₁) ^ 2
```

Hypotheses:

- `h₁ : |β₁| < 1`
- `h₂ : |β₂| < 1`

### `PhysLibRelativity.SR.composite_velocity_ne`

… but different directions: the component along `i` is `β₁/γ₂` in one order and `β₁` in the
other, and these differ whenever both speeds are nonzero.

```lean
theorem PhysLibRelativity.SR.composite_velocity_ne {β₁ β₂ : ℝ} (h₂ : |β₂| < 1) (hβ₁ : β₁ ≠ 0)
  (hβ₂ : β₂ ≠ 0) : β₁ / LorentzGroup.γ β₂ ≠ β₁
```

Hypotheses:

- `h₂ : |β₂| < 1`
- `hβ₁ : β₁ ≠ 0`
- `hβ₂ : β₂ ≠ 0`
