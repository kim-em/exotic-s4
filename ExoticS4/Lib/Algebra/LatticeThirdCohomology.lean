/-
Vanishing of the third group cohomology `H³(ℤ², A) = 0` and `H³(Λ, kˣ) = 0` for the
radial grading lattice `Λ = {(d, n) ∈ ℤ² : d ≡ n (mod 2)}`.
-/
module

public import ExoticS4.Lib.Algebra.RadialLambda
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Vanishing of `H³(ℤ², A)` and `H³(Λ, kˣ)`

Paper X, §7.3 (l.4566, l.5161–5174; see `ExoticS4/Lib/Algebra/RadialLambda.lean` and
`blueprint/notes-B-sec6-7.md` §D.3): the scalar associator of the monoidal category of
radial-fiber lines indexed by the winding lattice `Λ = {(d, n) ∈ ℤ² : d ≡ n (mod 2)}`
is a multiplicative 3-cocycle on `Λ` valued in `kˣ`, which is trivialized because
`Λ ≅ ℤ²` and `H³(ℤ², kˣ) = 0`.

This module gives a self-contained, elementary proof of `H³(ℤ², A) = 0` for every
abelian group `A` (with trivial action) directly on inhomogeneous bar cochains, together
with its multiplicative wrapper for `CommGroup M` (in particular `kˣ`) and transport
across the explicit isomorphism `radialLatticeEquiv : Λ ≃+ ℤ × ℤ`.

## Main definitions and results

* `coboundary₁`, `IsTwoCocycle`, `coboundary₂`, `IsThreeCocycle`: inhomogeneous group
  cochains, coboundaries, and cocycle conditions in degrees 2 and 3 (trivial action).
* `multCoboundary₂`, `IsMultThreeCocycle`: multiplicative 3-cocycles (pentagon /
  associator cocycles) and 2-coboundaries valued in any `CommGroup M`.
* `AddEquiv.pullbackThreeCocycle`, `AddEquiv.exists_coboundary₂_of_equiv`: transport of
  3-cocycles and coboundaries along additive equivalences.
* `exists_coboundary_int_two`, `exists_coboundary_int_three`: explicit stepping
  primitives proving `H²(ℤ, A) = 0` and `H³(ℤ, A) = 0`.
* `exists_coboundary_prod_int_three`, `exists_coboundary_intProd_three`: explicit
  reduction proving `H³(H × ℤ, A) = 0` whenever `H²(H, A) = 0` and `H³(H, A) = 0`, and
  hence `H³(ℤ × ℤ, A) = 0`.
* `radialLatticeEquiv`: explicit `AddEquiv` from
  `ExoticS4.RadialLambda.radialLatticeAddSubgroup` to `ℤ × ℤ`.
* `radialLattice_h3_trivial`, `radialLattice_mult_h3_trivial`,
  `radialLattice_units_h3_trivial`: vanishing of additive and multiplicative 3-cocycles
  on `Λ` (including `kˣ`-valued associators for any commutative ring `k`).
-/

@[expose] public section

namespace ExoticS4.LatticeThirdCohomology

/-! ### Inhomogeneous group cochains and cocycles -/

section AdditiveCohomology

variable {G G₁ G₂ A : Type*} [AddGroup G] [AddGroup G₁] [AddGroup G₂] [AddCommGroup A]

/-- The inhomogeneous 1-coboundary of a 1-cochain `f : G → A` (trivial `G`-action):
`(d¹ f)(x, y) = f(y) - f(x + y) + f(x)`. -/
def coboundary₁ (f : G → A) (x y : G) : A :=
  f y - f (x + y) + f x

/-- Inhomogeneous 2-cocycle condition for `α : G → G → A` (trivial `G`-action):
`α(y, z) - α(x + y, z) + α(x, y + z) - α(x, y) = 0`. -/
def IsTwoCocycle (α : G → G → A) : Prop :=
  ∀ x y z : G, α y z - α (x + y) z + α x (y + z) - α x y = 0

/-- The inhomogeneous 2-coboundary of a 2-cochain `β : G → G → A` (trivial `G`-action):
`(d² β)(x, y, z) = β(y, z) - β(x + y, z) + β(x, y + z) - β(x, y)`. -/
def coboundary₂ (β : G → G → A) (x y z : G) : A :=
  β y z - β (x + y) z + β x (y + z) - β x y

/-- Inhomogeneous 3-cocycle condition for `ω : G → G → G → A` (trivial `G`-action):
`ω(x, y, z) - ω(w + x, y, z) + ω(w, x + y, z) - ω(w, x, y + z) + ω(w, x, y) = 0`. -/
def IsThreeCocycle (ω : G → G → G → A) : Prop :=
  ∀ w x y z : G,
    ω x y z - ω (w + x) y z + ω w (x + y) z - ω w x (y + z) + ω w x y = 0

/-- Every 1-coboundary is a 2-cocycle. -/
theorem isTwoCocycle_coboundary₁ (f : G → A) : IsTwoCocycle (coboundary₁ f) := by
  intro x y z
  simp only [coboundary₁, add_assoc]
  abel

/-- Every 2-coboundary is a 3-cocycle. -/
theorem isThreeCocycle_coboundary₂ (β : G → G → A) : IsThreeCocycle (coboundary₂ β) := by
  intro w x y z
  simp only [coboundary₂, add_assoc]
  abel

/-- `coboundary₂` is additive in the 2-cochain. -/
theorem coboundary₂_add (β₁ β₂ : G → G → A) :
    coboundary₂ (β₁ + β₂) = coboundary₂ β₁ + coboundary₂ β₂ := by
  funext x y z
  simp only [coboundary₂, Pi.add_apply]
  abel

/-- `coboundary₂` respects subtraction of 2-cochains. -/
theorem coboundary₂_sub (β₁ β₂ : G → G → A) :
    coboundary₂ (β₁ - β₂) = coboundary₂ β₁ - coboundary₂ β₂ := by
  funext x y z
  simp only [coboundary₂, Pi.sub_apply]
  abel

/-- The difference of two 3-cocycles is a 3-cocycle. -/
theorem IsThreeCocycle.sub {ω₁ ω₂ : G → G → G → A}
    (h₁ : IsThreeCocycle ω₁) (h₂ : IsThreeCocycle ω₂) :
    IsThreeCocycle (ω₁ - ω₂) := by
  intro w x y z
  have e₁ := h₁ w x y z
  have e₂ := h₂ w x y z
  simp only [Pi.sub_apply]
  have h :
      (ω₁ x y z - ω₂ x y z) - (ω₁ (w + x) y z - ω₂ (w + x) y z) +
        (ω₁ w (x + y) z - ω₂ w (x + y) z) - (ω₁ w x (y + z) - ω₂ w x (y + z)) +
        (ω₁ w x y - ω₂ w x y) =
      (ω₁ x y z - ω₁ (w + x) y z + ω₁ w (x + y) z - ω₁ w x (y + z) + ω₁ w x y) -
        (ω₂ x y z - ω₂ (w + x) y z + ω₂ w (x + y) z - ω₂ w x (y + z) + ω₂ w x y) := by
    abel
  rw [h, e₁, e₂, sub_self]

/-- Pullback of a 2-cochain along an `AddEquiv`. -/
def AddEquiv.pullbackTwoCochain (e : G₁ ≃+ G₂) (β : G₂ → G₂ → A) : G₁ → G₁ → A :=
  fun x y => β (e x) (e y)

/-- Pullback of a 3-cochain along an `AddEquiv`. -/
def AddEquiv.pullbackThreeCocycle (e : G₁ ≃+ G₂) (ω : G₂ → G₂ → G₂ → A) : G₁ → G₁ → G₁ → A :=
  fun x y z => ω (e x) (e y) (e z)

/-- Pulling back a 3-cocycle along an `AddEquiv` yields a 3-cocycle. -/
theorem AddEquiv.pullbackThreeCocycle_isThreeCocycle (e : G₁ ≃+ G₂)
    {ω : G₂ → G₂ → G₂ → A} (hω : IsThreeCocycle ω) :
    IsThreeCocycle (AddEquiv.pullbackThreeCocycle e ω) := by
  intro w x y z
  simp only [AddEquiv.pullbackThreeCocycle, map_add]
  exact hω (e w) (e x) (e y) (e z)

/-- Pullback along an `AddEquiv` commutes with `coboundary₂`. -/
theorem AddEquiv.pullback_coboundary₂ (e : G₁ ≃+ G₂) (β : G₂ → G₂ → A) :
    AddEquiv.pullbackThreeCocycle e (coboundary₂ β) =
      coboundary₂ (AddEquiv.pullbackTwoCochain e β) := by
  funext x y z
  simp only [AddEquiv.pullbackThreeCocycle, AddEquiv.pullbackTwoCochain, coboundary₂, map_add]

/-- Vanishing of `H³` transfers along an `AddEquiv`. -/
theorem AddEquiv.exists_coboundary₂_of_equiv (e : G₁ ≃+ G₂)
    (hG₂ : ∀ ω : G₂ → G₂ → G₂ → A, IsThreeCocycle ω → ∃ β, coboundary₂ β = ω)
    (ω : G₁ → G₁ → G₁ → A) (hω : IsThreeCocycle ω) :
    ∃ β : G₁ → G₁ → A, coboundary₂ β = ω := by
  have hω' : IsThreeCocycle (AddEquiv.pullbackThreeCocycle e.symm ω) :=
    AddEquiv.pullbackThreeCocycle_isThreeCocycle e.symm hω
  obtain ⟨β', hβ'⟩ := hG₂ _ hω'
  refine ⟨AddEquiv.pullbackTwoCochain e β', ?_⟩
  rw [← AddEquiv.pullback_coboundary₂, hβ']
  funext x y z
  simp [AddEquiv.pullbackThreeCocycle]

end AdditiveCohomology

/-! ### Multiplicative 3-cocycles (associators) -/

section MultiplicativeCohomology

variable {G M : Type*} [AddGroup G] [CommGroup M]

/-- Multiplicative inhomogeneous 2-coboundary valued in a commutative group `M`:
`(d² β)(x, y, z) = β(y, z) * β(x + y, z)⁻¹ * β(x, y + z) * β(x, y)⁻¹`. -/
def multCoboundary₂ (β : G → G → M) (x y z : G) : M :=
  β y z * (β (x + y) z)⁻¹ * β x (y + z) * (β x y)⁻¹

/-- Multiplicative 3-cocycle (pentagon / associator cocycle) equation valued in `M`:
`ω(y, z, w) * ω(x, y + z, w) * ω(x, y, z) = ω(x + y, z, w) * ω(x, y, z + w)`. -/
def IsMultThreeCocycle (ω : G → G → G → M) : Prop :=
  ∀ x y z w : G, ω y z w * ω x (y + z) w * ω x y z = ω (x + y) z w * ω x y (z + w)

/-- Equivalence between a multiplicative 3-cocycle valued in `M` and an additive 3-cocycle
valued in `Additive M`. -/
theorem isMultThreeCocycle_iff_additive (ω : G → G → G → M) :
    IsMultThreeCocycle ω ↔ IsThreeCocycle (fun x y z => Additive.ofMul (ω x y z)) := by
  constructor
  · intro h w x y z
    have hw := h w x y z
    change Additive.ofMul (ω x y z) - Additive.ofMul (ω (w + x) y z) +
        Additive.ofMul (ω w (x + y) z) - Additive.ofMul (ω w x (y + z)) +
        Additive.ofMul (ω w x y) = 0
    apply Additive.toMul.injective
    simp only [toMul_add, toMul_sub, toMul_zero, toMul_ofMul, div_eq_mul_inv]
    calc
      ω x y z * (ω (w + x) y z)⁻¹ * ω w (x + y) z * (ω w x (y + z))⁻¹ * ω w x y
        = (ω x y z * ω w (x + y) z * ω w x y) * ((ω (w + x) y z)⁻¹ * (ω w x (y + z))⁻¹) := by
          ac_rfl
      _ = (ω (w + x) y z * ω w x (y + z)) * ((ω (w + x) y z)⁻¹ * (ω w x (y + z))⁻¹) := by
          rw [hw]
      _ = 1 := by rw [mul_mul_mul_comm, mul_inv_cancel, mul_inv_cancel, mul_one]
  · intro h w x y z
    have hw := congrArg Additive.toMul (h w x y z)
    simp only [toMul_add, toMul_sub, toMul_zero, toMul_ofMul] at hw
    have hmul :
        (ω x y z * ω w (x + y) z * ω w x y) *
          ((ω (w + x) y z)⁻¹ * (ω w x (y + z))⁻¹) = 1 := by
      calc
        (ω x y z * ω w (x + y) z * ω w x y) * ((ω (w + x) y z)⁻¹ * (ω w x (y + z))⁻¹)
          = ω x y z / ω (w + x) y z * ω w (x + y) z / ω w x (y + z) * ω w x y := by
            simp only [div_eq_mul_inv]; ac_rfl
        _ = 1 := hw
    calc
      ω x y z * ω w (x + y) z * ω w x y
        = ((ω x y z * ω w (x + y) z * ω w x y) *
            ((ω (w + x) y z)⁻¹ * (ω w x (y + z))⁻¹)) *
            (ω (w + x) y z * ω w x (y + z)) := by
          simp [mul_assoc, mul_left_comm, mul_comm]
      _ = ω (w + x) y z * ω w x (y + z) := by rw [hmul, one_mul]

/-- Equivalence between multiplicative and additive 2-coboundaries via `Additive.ofMul`. -/
theorem multCoboundary₂_eq_iff_additive (β : G → G → M) (ω : G → G → G → M) :
    multCoboundary₂ β = ω ↔
      coboundary₂ (fun x y => Additive.ofMul (β x y)) =
        (fun x y z => Additive.ofMul (ω x y z)) := by
  constructor
  · intro h
    funext x y z
    have hxyz := congrFun (congrFun (congrFun h x) y) z
    apply Additive.toMul.injective
    simp only [coboundary₂, toMul_add, toMul_sub, toMul_ofMul, div_eq_mul_inv]
    exact hxyz
  · intro h
    funext x y z
    have hxyz := congrArg Additive.toMul (congrFun (congrFun (congrFun h x) y) z)
    simp only [coboundary₂, toMul_add, toMul_sub, toMul_ofMul, div_eq_mul_inv] at hxyz
    exact hxyz

/-- Every multiplicative 2-coboundary satisfies the multiplicative 3-cocycle equation. -/
theorem isMultThreeCocycle_multCoboundary₂ (β : G → G → M) :
    IsMultThreeCocycle (multCoboundary₂ β) := by
  rw [isMultThreeCocycle_iff_additive]
  have h := (multCoboundary₂_eq_iff_additive β (multCoboundary₂ β)).mp rfl
  rw [← h]
  exact isThreeCocycle_coboundary₂ _

/-- Triviality of additive `H³(G, Additive M)` implies triviality of multiplicative
`H³(G, M)`. -/
theorem exists_multCoboundary₂_of_additive
    (hadd : ∀ ω : G → G → G → Additive M, IsThreeCocycle ω → ∃ β, coboundary₂ β = ω)
    (ω : G → G → G → M) (hω : IsMultThreeCocycle ω) :
    ∃ β : G → G → M, multCoboundary₂ β = ω := by
  obtain ⟨βa, hβa⟩ := hadd _ ((isMultThreeCocycle_iff_additive ω).mp hω)
  refine ⟨fun x y => Additive.toMul (βa x y), ?_⟩
  rw [multCoboundary₂_eq_iff_additive]
  exact hβa

end MultiplicativeCohomology

/-! ### Integer stepping primitive and `H²(ℤ, A) = 0`, `H³(ℤ, A) = 0` -/

section IntCohomology

variable {A : Type*} [AddCommGroup A]

/-- Nonnegative-part accumulation of a step function `ℤ → A`. -/
private def intStepNat (step : ℤ → A) : ℕ → A
  | 0 => 0
  | k + 1 => intStepNat step k + step (k : ℤ)

/-- Negative-part accumulation of a step function `ℤ → A`. -/
private def intStepNeg (step : ℤ → A) : ℕ → A
  | 0 => -step (-1)
  | k + 1 => intStepNeg step k - step (Int.negSucc (k + 1))

/-- Discrete antiderivative of `step : ℤ → A` normalized by `intStep step 0 = 0` and
`intStep step (n + 1) = intStep step n + step n` for all `n : ℤ`. -/
private def intStep (step : ℤ → A) : ℤ → A
  | Int.ofNat k => intStepNat step k
  | Int.negSucc k => intStepNeg step k

private theorem intStep_zero (step : ℤ → A) : intStep step 0 = 0 := rfl

private theorem intStep_add_one (step : ℤ → A) (n : ℤ) :
    intStep step (n + 1) = intStep step n + step n := by
  cases n with
  | ofNat k => rfl
  | negSucc k =>
    cases k with
    | zero =>
      change intStep step 0 = -step (-1) + step (-1)
      simp [intStep_zero]
    | succ k =>
      change intStepNeg step k =
        (intStepNeg step k - step (Int.negSucc (k + 1))) + step (Int.negSucc (k + 1))
      abel

private theorem intStep_sub_one (step : ℤ → A) (n : ℤ) :
    intStep step (n - 1) = intStep step n - step (n - 1) := by
  have h := intStep_add_one step (n - 1)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem intStep_one (step : ℤ → A) : intStep step 1 = step 0 := by
  have h := intStep_add_one step 0
  simpa [intStep_zero] using h

private theorem intStep_congr {step₁ step₂ : ℤ → A} (h : ∀ k, step₁ k = step₂ k) (n : ℤ) :
    intStep step₁ n = intStep step₂ n := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [intStep_add_one, intStep_add_one, ih, h]
  | pred k ih => rw [intStep_sub_one, intStep_sub_one, ih, h]

private theorem intStep_zero_fun (n : ℤ) : intStep (fun _ : ℤ => (0 : A)) n = 0 := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [intStep_add_one, ih, add_zero]
  | pred k ih => rw [intStep_sub_one, ih, sub_zero]

/-- Bidirectional integer induction anchored at `1`. -/
private theorem int_induction_from_one {P : ℤ → Prop} (h1 : P 1)
    (hsucc : ∀ k : ℤ, P k → P (k + 1)) (hpred : ∀ k : ℤ, P k → P (k - 1)) (n : ℤ) : P n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = 1 + m := ⟨n - 1, by omega⟩
  induction m using Int.induction_on with
  | zero => simpa using h1
  | succ k ih => simpa only [add_assoc] using hsucc (1 + k) ih
  | pred k ih => simpa only [add_sub_assoc] using hpred (1 + -(k : ℤ)) ih

/-- Vanishing of `H²(ℤ, A)`: every inhomogeneous 2-cocycle on `ℤ` valued in an abelian
group `A` is a 1-coboundary. -/
theorem exists_coboundary_int_two (α : ℤ → ℤ → A) (hα : IsTwoCocycle α) :
    ∃ f : ℤ → A, coboundary₁ f = α := by
  let f : ℤ → A := fun y => -intStep (fun k => α k 1) y + α 0 1
  have hf1 : f 1 = 0 := by simp [f, intStep_one]
  have hf_succ : ∀ y : ℤ, f (y + 1) = f y - α y 1 := by
    intro y
    simp only [f, intStep_add_one]
    abel
  have hf_pred : ∀ y : ℤ, f (y - 1) = f y + α (y - 1) 1 := by
    intro y
    have h := hf_succ (y - 1)
    rw [sub_add_cancel] at h
    rw [h]
    abel
  refine ⟨f, ?_⟩
  funext x y
  refine int_induction_from_one (P := fun y => coboundary₁ f x y = α x y) ?_ ?_ ?_ y
  · simp only [coboundary₁, hf1, hf_succ]
    abel
  · intro k ih
    have hc := hα x k 1
    have hstep : coboundary₁ f x (k + 1) - coboundary₁ f x k = α x (k + 1) - α x k := by
      simp only [coboundary₁, ← add_assoc, hf_succ]
      have h1 : α x (k + 1) - α x k = -α k 1 + α (x + k) 1 := by
        calc
          α x (k + 1) - α x k
            = (α k 1 - α (x + k) 1 + α x (k + 1) - α x k) - α k 1 + α (x + k) 1 := by abel
          _ = -α k 1 + α (x + k) 1 := by rw [hc]; abel
      rw [h1]
      abel
    calc
      coboundary₁ f x (k + 1)
        = (coboundary₁ f x (k + 1) - coboundary₁ f x k) + coboundary₁ f x k := by abel
      _ = (α x (k + 1) - α x k) + α x k := by rw [hstep, ih]
      _ = α x (k + 1) := by abel
  · intro k ih
    have hc := hα x (k - 1) 1
    rw [sub_add_cancel] at hc
    have hstep : coboundary₁ f x (k - 1) - coboundary₁ f x k = α x (k - 1) - α x k := by
      simp only [coboundary₁, ← add_sub_assoc, hf_pred]
      have h1 : α x (k - 1) - α x k = α (k - 1) 1 - α (x + k - 1) 1 := by
        have hc' : α (k - 1) 1 - α (x + k - 1) 1 + α x k - α x (k - 1) = 0 := by
          simpa [add_sub_assoc] using hc
        calc
          α x (k - 1) - α x k
            = -(α (k - 1) 1 - α (x + k - 1) 1 + α x k - α x (k - 1)) +
                α (k - 1) 1 - α (x + k - 1) 1 := by abel
          _ = α (k - 1) 1 - α (x + k - 1) 1 := by rw [hc']; abel
      rw [h1]
      abel
    calc
      coboundary₁ f x (k - 1)
        = (coboundary₁ f x (k - 1) - coboundary₁ f x k) + coboundary₁ f x k := by abel
      _ = (α x (k - 1) - α x k) + α x k := by rw [hstep, ih]
      _ = α x (k - 1) := by abel

/-- Vanishing of `H³(ℤ, A)`: every inhomogeneous 3-cocycle on `ℤ` valued in an abelian
group `A` is a 2-coboundary. -/
theorem exists_coboundary_int_three (ω : ℤ → ℤ → ℤ → A) (hω : IsThreeCocycle ω) :
    ∃ β : ℤ → ℤ → A, coboundary₂ β = ω := by
  let β : ℤ → ℤ → A := fun x y => intStep (fun k => ω x k 1) y - ω x 0 1
  have hβ1 : ∀ x : ℤ, β x 1 = 0 := by
    intro x
    simp [β, intStep_one]
  have hβ_succ : ∀ x y : ℤ, β x (y + 1) = β x y + ω x y 1 := by
    intro x y
    simp only [β, intStep_add_one]
    abel
  have hβ_pred : ∀ x y : ℤ, β x (y - 1) = β x y - ω x (y - 1) 1 := by
    intro x y
    have h := hβ_succ x (y - 1)
    rw [sub_add_cancel] at h
    rw [h]
    abel
  refine ⟨β, ?_⟩
  funext x y z
  refine int_induction_from_one (P := fun z => coboundary₂ β x y z = ω x y z) ?_ ?_ ?_ z
  · simp only [coboundary₂, hβ1, hβ_succ]
    abel
  · intro k ih
    have hc := hω x y k 1
    have hstep : coboundary₂ β x y (k + 1) - coboundary₂ β x y k = ω x y (k + 1) - ω x y k := by
      simp only [coboundary₂, ← add_assoc, hβ_succ]
      have h1 :
          ω x y (k + 1) - ω x y k = ω y k 1 - ω (x + y) k 1 + ω x (y + k) 1 := by
        calc
          ω x y (k + 1) - ω x y k
            = -(ω y k 1 - ω (x + y) k 1 + ω x (y + k) 1 - ω x y (k + 1) + ω x y k) +
                ω y k 1 - ω (x + y) k 1 + ω x (y + k) 1 := by abel
          _ = ω y k 1 - ω (x + y) k 1 + ω x (y + k) 1 := by rw [hc]; abel
      rw [h1]
      abel
    calc
      coboundary₂ β x y (k + 1)
        = (coboundary₂ β x y (k + 1) - coboundary₂ β x y k) + coboundary₂ β x y k := by abel
      _ = (ω x y (k + 1) - ω x y k) + ω x y k := by rw [hstep, ih]
      _ = ω x y (k + 1) := by abel
  · intro k ih
    have hc := hω x y (k - 1) 1
    rw [sub_add_cancel] at hc
    have hstep : coboundary₂ β x y (k - 1) - coboundary₂ β x y k = ω x y (k - 1) - ω x y k := by
      simp only [coboundary₂, ← add_sub_assoc, hβ_pred]
      have h1 :
          ω x y (k - 1) - ω x y k =
            -ω y (k - 1) 1 + ω (x + y) (k - 1) 1 - ω x (y + k - 1) 1 := by
        have hc' :
            ω y (k - 1) 1 - ω (x + y) (k - 1) 1 + ω x (y + k - 1) 1 -
              ω x y k + ω x y (k - 1) = 0 := by
          simpa [add_sub_assoc] using hc
        calc
          ω x y (k - 1) - ω x y k
            = (ω y (k - 1) 1 - ω (x + y) (k - 1) 1 + ω x (y + k - 1) 1 -
                ω x y k + ω x y (k - 1)) -
                ω y (k - 1) 1 + ω (x + y) (k - 1) 1 - ω x (y + k - 1) 1 := by abel
          _ = -ω y (k - 1) 1 + ω (x + y) (k - 1) 1 - ω x (y + k - 1) 1 := by rw [hc']; abel
      rw [h1]
      abel
    calc
      coboundary₂ β x y (k - 1)
        = (coboundary₂ β x y (k - 1) - coboundary₂ β x y k) + coboundary₂ β x y k := by abel
      _ = (ω x y (k - 1) - ω x y k) + ω x y k := by rw [hstep, ih]
      _ = ω x y (k - 1) := by abel

end IntCohomology

/-! ### Normalization of 3-cocycles and `H³(H × ℤ, A) = 0` -/

section ProductReduction

variable {G H A : Type*} [AddGroup G] [AddGroup H] [AddCommGroup A]

/-- A 3-cochain is normalized if it vanishes whenever any of its three arguments is `0`. -/
def IsNormalizedThreeCocycle (ω : G → G → G → A) : Prop :=
  (∀ y z, ω 0 y z = 0) ∧ (∀ x z, ω x 0 z = 0) ∧ (∀ x y, ω x y 0 = 0)

/-- If a 2-cochain vanishes whenever either argument is `0`, its 2-coboundary is normalized. -/
private theorem isNormalized_coboundary₂ {β : G → G → A}
    (h0l : ∀ y, β 0 y = 0) (h0r : ∀ x, β x 0 = 0) :
    IsNormalizedThreeCocycle (coboundary₂ β) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y z; simp [coboundary₂, h0l]
  · intro x z; simp [coboundary₂, h0l, h0r]
  · intro x y; simp [coboundary₂, h0r]

/-- The difference of two normalized 3-cochains is normalized. -/
private theorem IsNormalizedThreeCocycle.sub {ω₁ ω₂ : G → G → G → A}
    (h₁ : IsNormalizedThreeCocycle ω₁) (h₂ : IsNormalizedThreeCocycle ω₂) :
    IsNormalizedThreeCocycle (ω₁ - ω₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y z; simp [h₁.1, h₂.1]
  · intro x z; simp [h₁.2.1, h₂.2.1]
  · intro x y; simp [h₁.2.2, h₂.2.2]

/-- Every 3-cocycle is cohomologous to a normalized 3-cocycle. -/
theorem exists_normalized_threeCocycle (ω : G → G → G → A) (hω : IsThreeCocycle ω) :
    ∃ β : G → G → A, IsNormalizedThreeCocycle (ω - coboundary₂ β) := by
  let β : G → G → A := fun x y => ω 0 0 y - ω x 0 0
  have h1 : ∀ y z : G, ω 0 y z = ω 0 0 (y + z) - ω 0 0 y := by
    intro y z
    have hc := hω 0 0 y z
    simp only [zero_add] at hc
    calc
      ω 0 y z = (ω 0 y z - ω 0 y z + ω 0 y z - ω 0 0 (y + z) + ω 0 0 y) +
          ω 0 0 (y + z) - ω 0 0 y := by abel
      _ = ω 0 0 (y + z) - ω 0 0 y := by rw [hc]; abel
  have h0y0 : ∀ y : G, ω 0 y 0 = 0 := by
    intro y
    have := h1 y 0
    simp only [add_zero, sub_self] at this
    exact this
  have h2 : ∀ x y : G, ω x y 0 = ω (x + y) 0 0 - ω y 0 0 := by
    intro x y
    have hc := hω x y 0 0
    simp only [add_zero] at hc
    calc
      ω x y 0 = (ω y 0 0 - ω (x + y) 0 0 + ω x y 0 - ω x y 0 + ω x y 0) +
          ω (x + y) 0 0 - ω y 0 0 := by abel
      _ = ω (x + y) 0 0 - ω y 0 0 := by rw [hc]; abel
  have h3 : ∀ x z : G, ω x 0 z = ω 0 0 z + ω x 0 0 := by
    intro x z
    have hc := hω x 0 0 z
    simp only [add_zero, zero_add] at hc
    calc
      ω x 0 z = -(ω 0 0 z - ω x 0 z + ω x 0 z - ω x 0 z + ω x 0 0) +
          ω 0 0 z + ω x 0 0 := by abel
      _ = ω 0 0 z + ω x 0 0 := by rw [hc]; abel
  have hcb : ∀ x y z : G, coboundary₂ β x y z = ω 0 y z + ω x y 0 := by
    intro x y z
    simp only [coboundary₂, β]
    rw [h1 y z, h2 x y]
    abel
  refine ⟨β, ?_, ?_, ?_⟩
  · intro y z
    simp only [Pi.sub_apply, hcb, h0y0]
    abel
  · intro x z
    simp only [Pi.sub_apply, hcb]
    rw [h3 x z]
    abel
  · intro x y
    simp only [Pi.sub_apply, hcb, h0y0]
    abel

/-- Step 1 of the product reduction: kill dependence on the `ℤ`-coordinate of the 3rd argument. -/
private theorem prod_int_kill_third
    {ω₀ : (H × ℤ) → (H × ℤ) → (H × ℤ) → A}
    (hω₀ : IsThreeCocycle ω₀) (hnorm₀ : IsNormalizedThreeCocycle ω₀) :
    ∃ β₁ : (H × ℤ) → (H × ℤ) → A,
      IsThreeCocycle (ω₀ - coboundary₂ β₁) ∧
      IsNormalizedThreeCocycle (ω₀ - coboundary₂ β₁) ∧
      (∀ u v w : H × ℤ, (ω₀ - coboundary₂ β₁) u v (w + (0, 1)) = (ω₀ - coboundary₂ β₁) u v w) := by
  let e₂ : H × ℤ := (0, 1)
  let β₁ : (H × ℤ) → (H × ℤ) → A := fun u v => intStep (fun k => ω₀ u (v.1, k) e₂) v.2
  have hβ₁_step : ∀ u v : H × ℤ, β₁ u (v + e₂) = β₁ u v + ω₀ u v e₂ := by
    intro u v
    have h1 : (v + e₂).1 = v.1 := by simp [e₂]
    have h2 : (v + e₂).2 = v.2 + 1 := by simp [e₂]
    change intStep (fun k => ω₀ u ((v + e₂).1, k) e₂) (v + e₂).2 =
      intStep (fun k => ω₀ u (v.1, k) e₂) v.2 + ω₀ u v e₂
    rw [h1, h2, intStep_add_one]
  have hβ₁_e₂ : ∀ u : H × ℤ, β₁ u e₂ = 0 := by
    intro u
    change intStep (fun k => ω₀ u (0, k) e₂) 1 = 0
    rw [intStep_one]
    exact hnorm₀.2.1 u e₂
  have hβ₁_0l : ∀ v : H × ℤ, β₁ 0 v = 0 := by
    intro v
    change intStep (fun k => ω₀ 0 (v.1, k) e₂) v.2 = 0
    rw [intStep_congr (fun k => hnorm₀.1 (v.1, k) e₂), intStep_zero_fun]
  have hβ₁_0r : ∀ u : H × ℤ, β₁ u 0 = 0 := fun _ => intStep_zero _
  let ω₁ := ω₀ - coboundary₂ β₁
  have hω₁ : IsThreeCocycle ω₁ := hω₀.sub (isThreeCocycle_coboundary₂ β₁)
  have hnorm₁ : IsNormalizedThreeCocycle ω₁ :=
    hnorm₀.sub (isNormalized_coboundary₂ hβ₁_0l hβ₁_0r)
  have hω₁_e₂ : ∀ u v : H × ℤ, ω₁ u v e₂ = 0 := by
    intro u v
    simp only [ω₁, Pi.sub_apply, coboundary₂, hβ₁_e₂, hβ₁_step]
    abel
  refine ⟨β₁, hω₁, hnorm₁, ?_⟩
  intro u v w
  have hc := hω₁ u v w e₂
  rw [hω₁_e₂ v w, hω₁_e₂ (u + v) w, hω₁_e₂ u (v + w)] at hc
  calc
    ω₁ u v (w + e₂)
      = -(0 - 0 + 0 - ω₁ u v (w + e₂) + ω₁ u v w) + ω₁ u v w := by abel
    _ = ω₁ u v w := by rw [hc]; abel

/-- Step 2 of the product reduction: kill dependence on the `ℤ`-coordinate of the 2nd argument
while preserving invariance in the 3rd argument. -/
private theorem prod_int_kill_second
    {ω₁ : (H × ℤ) → (H × ℤ) → (H × ℤ) → A}
    (hω₁ : IsThreeCocycle ω₁) (hnorm₁ : IsNormalizedThreeCocycle ω₁)
    (hω₁_inv3 : ∀ u v w : H × ℤ, ω₁ u v (w + (0, 1)) = ω₁ u v w) :
    ∃ β₂ : (H × ℤ) → (H × ℤ) → A,
      IsThreeCocycle (ω₁ - coboundary₂ β₂) ∧
      (∀ u w : H × ℤ, (ω₁ - coboundary₂ β₂) u (0, 1) w = 0) ∧
      (∀ u v w : H × ℤ, (ω₁ - coboundary₂ β₂) u (v + (0, 1)) w = (ω₁ - coboundary₂ β₂) u v w) ∧
      (∀ u v w : H × ℤ, (ω₁ - coboundary₂ β₂) u v (w + (0, 1)) = (ω₁ - coboundary₂ β₂) u v w) := by
  let e₂ : H × ℤ := (0, 1)
  have he₂_comm : ∀ u : H × ℤ, e₂ + u = u + e₂ := by
    intro u; ext <;> simp [e₂, add_comm]
  let β₂ : (H × ℤ) → (H × ℤ) → A := fun u w => -intStep (fun k => ω₁ (u.1, k) e₂ w) u.2
  have hβ₂_step : ∀ u w : H × ℤ, β₂ (u + e₂) w = β₂ u w - ω₁ u e₂ w := by
    intro u w
    have h1 : (u + e₂).1 = u.1 := by simp [e₂]
    have h2 : (u + e₂).2 = u.2 + 1 := by simp [e₂]
    change -intStep (fun k => ω₁ ((u + e₂).1, k) e₂ w) (u + e₂).2 =
      -intStep (fun k => ω₁ (u.1, k) e₂ w) u.2 - ω₁ u e₂ w
    rw [h1, h2, intStep_add_one]
    abel
  have hβ₂_inv2 : ∀ u w : H × ℤ, β₂ u (w + e₂) = β₂ u w := by
    intro u w
    simp only [β₂]
    congr 1
    exact intStep_congr (fun k => hω₁_inv3 (u.1, k) e₂ w) u.2
  have hβ₂_0l : ∀ w : H × ℤ, β₂ 0 w = 0 := by
    intro w
    change -intStep (fun k => ω₁ (0, k) e₂ w) 0 = 0
    simp [intStep_zero]
  have hβ₂_0r : ∀ u : H × ℤ, β₂ u 0 = 0 := by
    intro u
    change -intStep (fun k => ω₁ (u.1, k) e₂ 0) u.2 = 0
    rw [intStep_congr (fun k => hnorm₁.2.2 (u.1, k) e₂), intStep_zero_fun, neg_zero]
  have hβ₂_e₂l : ∀ w : H × ℤ, β₂ e₂ w = 0 := by
    intro w
    change -intStep (fun k => ω₁ (0, k) e₂ w) 1 = 0
    rw [intStep_one]
    change -ω₁ 0 e₂ w = 0
    rw [hnorm₁.1 e₂ w, neg_zero]
  have hβ₂_e₂r : ∀ u : H × ℤ, β₂ u e₂ = 0 := by
    intro u
    simpa [hβ₂_0r] using hβ₂_inv2 u 0
  let ω₂ := ω₁ - coboundary₂ β₂
  have hω₂ : IsThreeCocycle ω₂ := hω₁.sub (isThreeCocycle_coboundary₂ β₂)
  have hnorm₂ : IsNormalizedThreeCocycle ω₂ :=
    hnorm₁.sub (isNormalized_coboundary₂ hβ₂_0l hβ₂_0r)
  have hω₂_inv3 : ∀ u v w : H × ℤ, ω₂ u v (w + e₂) = ω₂ u v w := by
    intro u v w
    simp only [ω₂, Pi.sub_apply, coboundary₂, hβ₂_inv2, ← add_assoc]
    rw [hω₁_inv3 u v w]
  have hω₂_e₂_mid : ∀ u w : H × ℤ, ω₂ u e₂ w = 0 := by
    intro u w
    have hcb : coboundary₂ β₂ u e₂ w = ω₁ u e₂ w := by
      simp only [coboundary₂, hβ₂_e₂l, hβ₂_step, he₂_comm w, hβ₂_inv2, hβ₂_e₂r]
      abel
    simp [ω₂, hcb]
  refine ⟨β₂, hω₂, hω₂_e₂_mid, ?_, hω₂_inv3⟩
  intro u v w
  have hc := hω₂ u v e₂ w
  have h3 : ω₂ u v (e₂ + w) = ω₂ u v w := by rw [he₂_comm, hω₂_inv3]
  have h4 : ω₂ u v e₂ = 0 := by simpa [hnorm₂.2.2] using hω₂_inv3 u v 0
  rw [hω₂_e₂_mid v w, hω₂_e₂_mid (u + v) w, h3, h4] at hc
  calc
    ω₂ u (v + e₂) w = (0 - 0 + ω₂ u (v + e₂) w - ω₂ u v w + 0) + ω₂ u v w := by abel
    _ = ω₂ u v w := by rw [hc]; abel

/-- Step 3 of the product reduction: eliminate the linear dependence on the `ℤ`-coordinate of
the 1st argument using `H²(H, A) = 0`. -/
private theorem prod_int_kill_first
    (hH₂ : ∀ α : H → H → A, IsTwoCocycle α → ∃ f, coboundary₁ f = α)
    {ω₂ : (H × ℤ) → (H × ℤ) → (H × ℤ) → A}
    (hω₂ : IsThreeCocycle ω₂)
    (hω₂_e₂_mid : ∀ u w : H × ℤ, ω₂ u (0, 1) w = 0)
    (hω₂_inv2 : ∀ u v w : H × ℤ, ω₂ u (v + (0, 1)) w = ω₂ u v w)
    (hω₂_inv3 : ∀ u v w : H × ℤ, ω₂ u v (w + (0, 1)) = ω₂ u v w) :
    ∃ β₃ : (H × ℤ) → (H × ℤ) → A,
      ∀ u v w : H × ℤ, (ω₂ - coboundary₂ β₃) u v w = ω₂ (u.1, 0) (v.1, 0) (w.1, 0) := by
  let e₂ : H × ℤ := (0, 1)
  have he₂_comm : ∀ u : H × ℤ, e₂ + u = u + e₂ := by
    intro u; ext <;> simp [e₂, add_comm]
  have hω₂_proj3 : ∀ u v w : H × ℤ, ω₂ u v w = ω₂ u v (w.1, 0) := by
    intro u v ⟨h, n⟩
    dsimp only
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      have hstep : (h, (k : ℤ) + 1) = (h, (k : ℤ)) + e₂ := by ext <;> simp [e₂]
      rw [hstep, hω₂_inv3, ih]
    | pred k ih =>
      have hstep : (h, -(k : ℤ)) = (h, -(k : ℤ) - 1) + e₂ := by ext <;> simp [e₂]
      have hprev := hω₂_inv3 u v (h, -(k : ℤ) - 1)
      rw [← hstep] at hprev
      rw [← hprev, ih]
  have hω₂_proj2 : ∀ u v w : H × ℤ, ω₂ u v w = ω₂ u (v.1, 0) w := by
    intro u ⟨h, n⟩ w
    dsimp only
    induction n using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      have hstep : (h, (k : ℤ) + 1) = (h, (k : ℤ)) + e₂ := by ext <;> simp [e₂]
      rw [hstep, hω₂_inv2, ih]
    | pred k ih =>
      have hstep : (h, -(k : ℤ)) = (h, -(k : ℤ) - 1) + e₂ := by ext <;> simp [e₂]
      have hprev := hω₂_inv2 u (h, -(k : ℤ) - 1) w
      rw [← hstep] at hprev
      rw [← hprev, ih]
  have hω₂_step1 : ∀ u v w : H × ℤ, ω₂ (u + e₂) v w = ω₂ u v w + ω₂ e₂ v w := by
    intro u v w
    have hc := hω₂ u e₂ v w
    have h2 : ω₂ u (e₂ + v) w = ω₂ u v w := by rw [he₂_comm, hω₂_inv2]
    rw [h2, hω₂_e₂_mid u (v + w), hω₂_e₂_mid u v] at hc
    calc
      ω₂ (u + e₂) v w
        = -(ω₂ e₂ v w - ω₂ (u + e₂) v w + ω₂ u v w - 0 + 0) + ω₂ u v w + ω₂ e₂ v w := by abel
      _ = ω₂ u v w + ω₂ e₂ v w := by rw [hc]; abel
  let α : H → H → A := fun h₁ h₂ => ω₂ e₂ (h₁, 0) (h₂, 0)
  have hα : IsTwoCocycle α := by
    intro h₁ h₂ h₃
    have hc := hω₂ e₂ (h₁, 0) (h₂, 0) (h₃, 0)
    have hcomm : e₂ + (h₁, 0) = (h₁, 0) + e₂ := he₂_comm _
    rw [hcomm, hω₂_step1] at hc
    have hsum1 : ((h₁, 0) : H × ℤ) + (h₂, 0) = (h₁ + h₂, 0) := by ext <;> simp
    have hsum2 : ((h₂, 0) : H × ℤ) + (h₃, 0) = (h₂ + h₃, 0) := by ext <;> simp
    rw [hsum1, hsum2] at hc
    calc
      α h₂ h₃ - α (h₁ + h₂) h₃ + α h₁ (h₂ + h₃) - α h₁ h₂
        = -(ω₂ (h₁, 0) (h₂, 0) (h₃, 0) -
            (ω₂ (h₁, 0) (h₂, 0) (h₃, 0) + ω₂ e₂ (h₂, 0) (h₃, 0)) +
            ω₂ e₂ (h₁ + h₂, 0) (h₃, 0) - ω₂ e₂ (h₁, 0) (h₂ + h₃, 0) +
            ω₂ e₂ (h₁, 0) (h₂, 0)) := by simp only [α]; abel
      _ = 0 := by rw [hc, neg_zero]
  obtain ⟨f, hf⟩ := hH₂ α hα
  let β₃ : (H × ℤ) → (H × ℤ) → A := fun u v => -(u.2 • f v.1)
  have hβ₃_cb : ∀ u v w : H × ℤ, coboundary₂ β₃ u v w = u.2 • α v.1 w.1 := by
    intro u v w
    have hαvw : f w.1 - f (v.1 + w.1) + f v.1 = α v.1 w.1 :=
      congrFun (congrFun hf v.1) w.1
    simp only [coboundary₂, β₃, Prod.fst_add, Prod.snd_add, add_zsmul]
    rw [← hαvw, smul_add, smul_sub]
    abel
  have hω₂_lin : ∀ u v w : H × ℤ,
      ω₂ u v w = ω₂ (u.1, 0) (v.1, 0) (w.1, 0) + u.2 • α v.1 w.1 := by
    intro ⟨h, n⟩ v w
    dsimp only
    have hαvw : ω₂ e₂ v w = α v.1 w.1 := by
      rw [hω₂_proj2 e₂ v w, hω₂_proj3 e₂ (v.1, 0) w]
    induction n using Int.induction_on with
    | zero =>
      simp only [zero_zsmul, add_zero]
      rw [hω₂_proj2 (h, 0) v w, hω₂_proj3 (h, 0) (v.1, 0) w]
    | succ k ih =>
      have hstep : (h, (k : ℤ) + 1) = (h, (k : ℤ)) + e₂ := by ext <;> simp [e₂]
      rw [hstep, hω₂_step1, ih, hαvw, add_zsmul, one_zsmul]
      abel
    | pred k ih =>
      have hstep : (h, -(k : ℤ)) = (h, -(k : ℤ) - 1) + e₂ := by ext <;> simp [e₂]
      have hprev := hω₂_step1 (h, -(k : ℤ) - 1) v w
      rw [← hstep, ih, hαvw] at hprev
      have heq :
          ω₂ (h, -(k : ℤ) - 1) v w =
            ω₂ (h, 0) (v.1, 0) (w.1, 0) + (-(k : ℤ)) • α v.1 w.1 - α v.1 w.1 := by
        calc
          ω₂ (h, -(k : ℤ) - 1) v w
            = (ω₂ (h, -(k : ℤ) - 1) v w + α v.1 w.1) - α v.1 w.1 := by abel
          _ = ω₂ (h, 0) (v.1, 0) (w.1, 0) + (-(k : ℤ)) • α v.1 w.1 - α v.1 w.1 := by
              rw [← hprev]
      rw [heq, sub_zsmul, one_zsmul]
      abel
  refine ⟨β₃, ?_⟩
  intro u v w
  change ω₂ u v w - coboundary₂ β₃ u v w = ω₂ (u.1, 0) (v.1, 0) (w.1, 0)
  rw [hω₂_lin u v w, hβ₃_cb u v w]
  abel

/-- Explicit reduction of `H³(H × ℤ, A)`: if `H²(H, A) = 0` and `H³(H, A) = 0`, then
every inhomogeneous 3-cocycle on `H × ℤ` valued in `A` is a 2-coboundary. -/
theorem exists_coboundary_prod_int_three
    (hH₂ : ∀ α : H → H → A, IsTwoCocycle α → ∃ f, coboundary₁ f = α)
    (hH₃ : ∀ ω : H → H → H → A, IsThreeCocycle ω → ∃ β, coboundary₂ β = ω)
    (ω : (H × ℤ) → (H × ℤ) → (H × ℤ) → A) (hω : IsThreeCocycle ω) :
    ∃ β : (H × ℤ) → (H × ℤ) → A, coboundary₂ β = ω := by
  obtain ⟨β₀, hnorm₀⟩ := exists_normalized_threeCocycle ω hω
  set ω₀ := ω - coboundary₂ β₀
  have hω₀ : IsThreeCocycle ω₀ := hω.sub (isThreeCocycle_coboundary₂ β₀)
  obtain ⟨β₁, hω₁, hnorm₁, hω₁_inv3⟩ := prod_int_kill_third hω₀ hnorm₀
  set ω₁ := ω₀ - coboundary₂ β₁
  obtain ⟨β₂, hω₂, hω₂_e₂_mid, hω₂_inv2, hω₂_inv3⟩ := prod_int_kill_second hω₁ hnorm₁ hω₁_inv3
  set ω₂ := ω₁ - coboundary₂ β₂
  obtain ⟨β₃, hω₃_eq⟩ := prod_int_kill_first hH₂ hω₂ hω₂_e₂_mid hω₂_inv2 hω₂_inv3
  set ω₃ := ω₂ - coboundary₂ β₃
  have hω₃ : IsThreeCocycle ω₃ := hω₂.sub (isThreeCocycle_coboundary₂ β₃)
  let ωH : H → H → H → A := fun h₁ h₂ h₃ => ω₂ (h₁, 0) (h₂, 0) (h₃, 0)
  have hωH : IsThreeCocycle ωH := by
    intro h₀ h₁ h₂ h₃
    have hc := hω₃ (h₀, 0) (h₁, 0) (h₂, 0) (h₃, 0)
    rw [hω₃_eq, hω₃_eq, hω₃_eq, hω₃_eq, hω₃_eq] at hc
    exact hc
  obtain ⟨βH, hβH⟩ := hH₃ ωH hωH
  let β₄ : (H × ℤ) → (H × ℤ) → A := fun u v => βH u.1 v.1
  have hβ₄_cb : coboundary₂ β₄ = ω₃ := by
    funext u v w
    rw [hω₃_eq]
    exact congrFun (congrFun (congrFun hβH u.1) v.1) w.1
  refine ⟨β₀ + β₁ + β₂ + β₃ + β₄, ?_⟩
  simp only [coboundary₂_add, hβ₄_cb]
  funext u v w
  simp only [ω₃, ω₂, ω₁, ω₀, Pi.add_apply, Pi.sub_apply]
  abel

/-- Vanishing of `H³(ℤ × ℤ, A)`: every inhomogeneous 3-cocycle on `ℤ × ℤ` valued in an
abelian group `A` is a 2-coboundary. -/
theorem exists_coboundary_intProd_three (ω : (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → A)
    (hω : IsThreeCocycle ω) :
    ∃ β : (ℤ × ℤ) → (ℤ × ℤ) → A, coboundary₂ β = ω :=
  exists_coboundary_prod_int_three exists_coboundary_int_two exists_coboundary_int_three ω hω

/-- Multiplicative vanishing of `H³(ℤ × ℤ, M)` for any commutative group `M`. -/
theorem exists_multCoboundary_intProd_three {M : Type*} [CommGroup M]
    (ω : (ℤ × ℤ) → (ℤ × ℤ) → (ℤ × ℤ) → M) (hω : IsMultThreeCocycle ω) :
    ∃ β : (ℤ × ℤ) → (ℤ × ℤ) → M, multCoboundary₂ β = ω :=
  exists_multCoboundary₂_of_additive exists_coboundary_intProd_three ω hω

end ProductReduction

/-! ### Explicit isomorphism `Λ ≃+ ℤ × ℤ` and vanishing of `H³(Λ, kˣ)` -/

section RadialLattice

open ExoticS4.RadialLambda

/-- Explicit additive isomorphism between the radial grading lattice
`Λ = {(d, n) ∈ ℤ² : d ≡ n (mod 2)}` and `ℤ × ℤ`, sending
`(d, n) ↦ ((d + n) / 2, (d - n) / 2)` with inverse `(u, v) ↦ (u + v, u - v)`. -/
def radialLatticeEquiv : radialLatticeAddSubgroup ≃+ ℤ × ℤ where
  toFun p := ((p.val.1 + p.val.2) / 2, (p.val.1 - p.val.2) / 2)
  invFun q :=
    ⟨(q.1 + q.2, q.1 - q.2), by
      change (q.1 + q.2) % 2 = (q.1 - q.2) % 2
      omega⟩
  left_inv := by
    rintro ⟨⟨d, n⟩, h⟩
    have hm : d % 2 = n % 2 := h
    ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨u, v⟩
    ext <;> dsimp <;> omega
  map_add' := by
    rintro ⟨⟨d₁, n₁⟩, h₁⟩ ⟨⟨d₂, n₂⟩, h₂⟩
    have hm₁ : d₁ % 2 = n₁ % 2 := h₁
    have hm₂ : d₂ % 2 = n₂ % 2 := h₂
    ext <;> dsimp <;> omega

/-- Vanishing of `H³(Λ, A)` for the radial grading lattice `Λ` and any abelian group `A`. -/
theorem radialLattice_h3_trivial {A : Type*} [AddCommGroup A]
    (ω : radialLatticeAddSubgroup → radialLatticeAddSubgroup → radialLatticeAddSubgroup → A)
    (hω : IsThreeCocycle ω) :
    ∃ β : radialLatticeAddSubgroup → radialLatticeAddSubgroup → A, coboundary₂ β = ω :=
  AddEquiv.exists_coboundary₂_of_equiv radialLatticeEquiv exists_coboundary_intProd_three ω hω

/-- Multiplicative vanishing of `H³(Λ, M)` for any commutative group `M`: every
associator 3-cocycle on the radial grading lattice `Λ` is a 2-coboundary. -/
theorem radialLattice_mult_h3_trivial {M : Type*} [CommGroup M]
    (ω : radialLatticeAddSubgroup → radialLatticeAddSubgroup → radialLatticeAddSubgroup → M)
    (hω : IsMultThreeCocycle ω) :
    ∃ β : radialLatticeAddSubgroup → radialLatticeAddSubgroup → M, multCoboundary₂ β = ω :=
  exists_multCoboundary₂_of_additive radialLattice_h3_trivial ω hω

/-- Specialization of `radialLattice_mult_h3_trivial` to units `kˣ` of any commutative
ring `k`, giving the `H³(Λ, kˣ) = 0` trivialization of the radial associator
(Paper X, §7.3, l.4566, l.5161–5174). -/
theorem radialLattice_units_h3_trivial {k : Type*} [CommRing k]
    (ω : radialLatticeAddSubgroup → radialLatticeAddSubgroup → radialLatticeAddSubgroup → kˣ)
    (hω : IsMultThreeCocycle ω) :
    ∃ β : radialLatticeAddSubgroup → radialLatticeAddSubgroup → kˣ, multCoboundary₂ β = ω :=
  radialLattice_mult_h3_trivial ω hω

end RadialLattice

end ExoticS4.LatticeThirdCohomology
