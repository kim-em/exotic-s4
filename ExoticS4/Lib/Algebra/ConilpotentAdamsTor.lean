/-
Laurent-Tor determinant formula `|det A|` and product stability on `L_r ⊗[k] H` with invertible
Adams operations `Ψ_d` (Paper F Theorem 6.1, l.3571, l.4009–4057; Lemma 6.5, l.3895, l.3981–4008).
-/
module

public import ExoticS4.Lib.Algebra.ConilpotentAdams

/-!
# Laurent-Tor Determinant Formula `|det A|` and Product Stability

Continuing `ExoticS4.Lib.Algebra.ConilpotentAdams` (and publicly re-exporting the Adams-operation
library): proves `card_quotient_lattice_eq_natAbs_det`, `laurentPullback_free`,
`laurentTor_eq_zero_of_pos`, `laurentTor_zero_finrank_eq_natAbs_det`, and
`conilpotentLaurent_adams_theorem` (Paper F Theorem 6.1, l.3571, l.4009–4057).
-/

@[expose] public noncomputable section

namespace ExoticS4.ConilpotentAdamsTor

open TensorProduct Coalgebra Bialgebra WithConv
open ExoticS4.ConilpotentCoalgebra
open scoped Polynomial PowerSeries

/-! ### Section 5: Laurent algebra pullback, lattice index `|det A|`, and freeness -/

section LaurentPullback

/-- The Laurent polynomial algebra `L_r = k[t_1^{±1}, ..., t_r^{±1}]` realized as the additive
monoid algebra `AddMonoidAlgebra k (Fin r → ℤ)`. -/
abbrev LaurentAlgebra (k : Type*) (r : ℕ) [CommRing k] : Type _ :=
  AddMonoidAlgebra k (Fin r → ℤ)

/-- The `k`-algebra pullback endomorphism `[A]^* : L_r →ₐ[k] L_r` induced by an integer matrix
`A : Matrix (Fin r) (Fin r) ℤ`, sending `single v 1 ↦ single (A.mulVec v) 1`. -/
def laurentPullback (k : Type*) [CommRing k] {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    LaurentAlgebra k r →ₐ[k] LaurentAlgebra k r :=
  AddMonoidAlgebra.mapDomainAlgHom k k A.mulVecLin.toAddMonoidHom

@[simp]
theorem laurentPullback_single (k : Type*) [CommRing k] {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (v : Fin r → ℤ) (c : k) :
    laurentPullback k A (AddMonoidAlgebra.single v c) =
      AddMonoidAlgebra.single (A.mulVec v) c := by
  simp [laurentPullback]

/-- If `A : Matrix (Fin r) (Fin r) ℤ` has `A.det ≠ 0`, then `A.mulVecLin` is injective. -/
theorem mulVecLin_injective_of_det_ne_zero {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) : Function.Injective A.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hmul : A.det • v = 0 := by
    calc
      A.det • v = (A.adjugate * A).mulVec v := by
        rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = A.adjugate.mulVec (A.mulVec v) := by
        rw [Matrix.mulVec_mulVec]
      _ = 0 := by
        have hv' : A.mulVec v = 0 := hv
        rw [hv', Matrix.mulVec_zero]
  ext i
  have hi : A.det * v i = 0 := congr_fun hmul i
  exact (mul_eq_zero.mp hi).resolve_left hA

/-- **Lattice index formula**: for any integer matrix `A : Matrix (Fin r) (Fin r) ℤ` with
`A.det ≠ 0`, the quotient `(Fin r → ℤ) ⧸ range A.mulVecLin` has cardinality `A.det.natAbs`. -/
theorem card_quotient_lattice_eq_natAbs_det {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) :
    Nat.card ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) = A.det.natAbs := by
  let e : (Fin r → ℤ) ≃ₗ[ℤ] LinearMap.range A.mulVecLin :=
    LinearEquiv.ofInjective A.mulVecLin (mulVecLin_injective_of_det_ne_zero hA)
  have hcard := Submodule.natAbs_det_equiv (LinearMap.range A.mulVecLin) e
  have hcomp :
      (LinearMap.range A.mulVecLin).subtype ∘ₗ AddMonoidHom.toIntLinearMap (e : _ →+ _) =
        A.mulVecLin := by
    ext v i
    rfl
  rw [hcomp, Matrix.det_mulVecLin] at hcard
  exact hcard.symm

/-- For any integer matrix `A : Matrix (Fin r) (Fin r) ℤ` with `A.det ≠ 0`, the quotient
`(Fin r → ℤ) ⧸ range A.mulVecLin` is finite. -/
theorem finite_quotient_lattice_of_det_ne_zero {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}
    (hA : A.det ≠ 0) :
    Finite ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := by
  apply Nat.finite_of_card_ne_zero
  rw [card_quotient_lattice_eq_natAbs_det hA]
  exact Int.natAbs_ne_zero.mpr hA

/-- Canonical coset-decomposition equivalence
`(Fin r → ℤ) ≃ ((Fin r → ℤ) ⧸ range A.mulVecLin) × (Fin r → ℤ)` induced by `Quotient.out`
when `A.det ≠ 0`. -/
def latticeCosetEquiv {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    (Fin r → ℤ) ≃ ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) × (Fin r → ℤ) :=
  let Q := (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin
  let mk : (Fin r → ℤ) →+ Q := (LinearMap.range A.mulVecLin).mkQ.toAddMonoidHom
  let hdiff : ∀ v : Fin r → ℤ, v - Quotient.out (mk v) ∈ LinearMap.range A.mulVecLin := by
    intro v
    rw [← Submodule.Quotient.mk_eq_zero]
    change mk (v - Quotient.out (mk v)) = 0
    rw [map_sub]
    have hout : mk (Quotient.out (mk v)) = mk v := Quotient.out_eq (mk v)
    rw [hout, sub_self]
  let coeff : (Fin r → ℤ) → (Fin r → ℤ) := fun v => (hdiff v).choose
  have hcoeff : ∀ v, A.mulVec (coeff v) = v - Quotient.out (mk v) :=
    fun v => (hdiff v).choose_spec
  { toFun := fun v => (mk v, coeff v)
    invFun := fun qu => Quotient.out qu.1 + A.mulVec qu.2
    left_inv := fun v => by
      dsimp
      rw [hcoeff v, add_sub_cancel]
    right_inv := fun ⟨q, u⟩ => by
      dsimp
      have hmk : mk (Quotient.out q + A.mulVec u) = q := by
        rw [map_add]
        have hu : mk (A.mulVec u) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩
        rw [hu, add_zero]
        exact Quotient.out_eq q
      ext1
      · exact hmk
      · apply mulVecLin_injective_of_det_ne_zero hA
        change A.mulVec (coeff (Quotient.out q + A.mulVec u)) = A.mulVec u
        rw [hcoeff, hmk, add_sub_cancel_left] }

/-- `LaurentAlgebra k r` viewed as a `LaurentAlgebra k r`-algebra via `laurentPullback k A`.
Using a distinct type avoids any instance diamond with `Algebra.id (LaurentAlgebra k r)`. -/
def LaurentPullbackAlgebra (k : Type*) [CommRing k] {r : ℕ}
    (_A : Matrix (Fin r) (Fin r) ℤ) : Type _ :=
  LaurentAlgebra k r

namespace LaurentPullbackAlgebra

variable {k : Type*} [CommRing k] {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ}

instance instCommRing : CommRing (LaurentPullbackAlgebra k A) :=
  inferInstanceAs (CommRing (LaurentAlgebra k r))

/-- Ring equivalence between `LaurentPullbackAlgebra k A` and `LaurentAlgebra k r`. -/
def toLaurent : LaurentPullbackAlgebra k A ≃+* LaurentAlgebra k r :=
  RingEquiv.refl _

instance instAlgebraBase : Algebra k (LaurentPullbackAlgebra k A) :=
  inferInstanceAs (Algebra k (LaurentAlgebra k r))

/-- `k`-linear equivalence between `LaurentPullbackAlgebra k A` and `LaurentAlgebra k r`. -/
def toLaurentLinear : LaurentPullbackAlgebra k A ≃ₗ[k] LaurentAlgebra k r :=
  LinearEquiv.refl k _

instance instAlgebraPullback : Algebra (LaurentAlgebra k r) (LaurentPullbackAlgebra k A) :=
  (laurentPullback k A).toRingHom.toAlgebra

instance instIsScalarTower :
    IsScalarTower k (LaurentAlgebra k r) (LaurentPullbackAlgebra k A) :=
  IsScalarTower.of_algebraMap_eq' (laurentPullback k A).comp_algebraMap.symm

theorem smul_def (p : LaurentAlgebra k r) (x : LaurentPullbackAlgebra k A) :
    p • x = toLaurent.symm (laurentPullback k A p * toLaurent x) :=
  rfl

end LaurentPullbackAlgebra

/-- Explicit linear equivalence
`LaurentPullbackAlgebra k A ≃ₗ[L_r] (((Fin r → ℤ) ⧸ range A.mulVecLin) →₀ L_r)`
exhibiting `L_r` as a free `L_r`-module via `laurentPullback k A`. -/
def laurentPullbackLinearEquiv (k : Type*) [CommRing k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    LaurentPullbackAlgebra k A ≃ₗ[LaurentAlgebra k r]
      (((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) →₀ LaurentAlgebra k r) := by
  let Q := (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin
  let L := LaurentAlgebra k r
  let rep : Q → (Fin r → ℤ) := Quotient.out
  let invLin : (Q →₀ L) →ₗ[L] LaurentPullbackAlgebra k A :=
    Finsupp.linearCombination L fun q : Q =>
      LaurentPullbackAlgebra.toLaurent.symm (AddMonoidAlgebra.single (rep q) (1 : k))
  -- Construct the set-theoretic inverse `toFun` on `k`-basis `single v c` via `latticeCosetEquiv`.
  let e := latticeCosetEquiv hA
  let toFunBase : L →ₗ[k] (Q →₀ L) :=
    (Finsupp.lsum k fun v : Fin r → ℤ =>
      (Finsupp.lsingle (e v).1).comp (AddMonoidAlgebra.lsingle (e v).2)).comp
        (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  let toFunLin : LaurentPullbackAlgebra k A →ₗ[k] (Q →₀ L) :=
    toFunBase.comp LaurentPullbackAlgebra.toLaurentLinear.toLinearMap
  have htoFunBase_single : ∀ (v : Fin r → ℤ) (c : k),
      toFunBase (AddMonoidAlgebra.single v c) =
        Finsupp.single (e v).1 (AddMonoidAlgebra.single (e v).2 c) := by
    intro v c
    have hc : AddMonoidAlgebra.coeffLinearEquiv k (AddMonoidAlgebra.single v c) =
        Finsupp.single v c := by
      ext w
      change (AddMonoidAlgebra.single v c).coeff w = Finsupp.single v c w
      simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    change (Finsupp.lsum k fun v : Fin r → ℤ =>
        (Finsupp.lsingle (e v).1).comp (AddMonoidAlgebra.lsingle (e v).2))
      (AddMonoidAlgebra.coeffLinearEquiv k (AddMonoidAlgebra.single v c)) = _
    rw [hc, Finsupp.lsum_single]
    rfl
  have hright : Function.RightInverse toFunLin invLin := by
    intro x
    let y : L := LaurentPullbackAlgebra.toLaurentLinear x
    have hx : x = LaurentPullbackAlgebra.toLaurentLinear.symm y := rfl
    rw [hx]
    change invLin (toFunBase y) = LaurentPullbackAlgebra.toLaurentLinear.symm y
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | single v c =>
      rw [htoFunBase_single]
      dsimp [invLin]
      rw [Finsupp.linearCombination_single, LaurentPullbackAlgebra.smul_def,
        laurentPullback_single]
      apply LaurentPullbackAlgebra.toLaurent.injective
      change AddMonoidAlgebra.single (A.mulVec (e v).2) c *
          AddMonoidAlgebra.single (rep (e v).1) (1 : k) = AddMonoidAlgebra.single v c
      rw [AddMonoidAlgebra.single_mul_single, mul_one, add_comm]
      have hback : rep (e v).1 + A.mulVec (e v).2 = v := e.left_inv v
      rw [hback]
  have hleft : Function.LeftInverse toFunLin invLin := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single q p =>
      induction p using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p₁ p₂ h₁ h₂ =>
        rw [Finsupp.single_add, map_add, map_add, h₁, h₂]
      | single u c =>
        have hinv : invLin (Finsupp.single q (AddMonoidAlgebra.single u c)) =
            LaurentPullbackAlgebra.toLaurentLinear.symm
              (AddMonoidAlgebra.single (rep q + A.mulVec u) c) := by
          dsimp [invLin]
          rw [Finsupp.linearCombination_single, LaurentPullbackAlgebra.smul_def,
            laurentPullback_single]
          apply LaurentPullbackAlgebra.toLaurent.injective
          change AddMonoidAlgebra.single (A.mulVec u) c *
              AddMonoidAlgebra.single (rep q) (1 : k) =
            AddMonoidAlgebra.single (rep q + A.mulVec u) c
          rw [AddMonoidAlgebra.single_mul_single, mul_one, add_comm]
        rw [hinv]
        change toFunBase (AddMonoidAlgebra.single (rep q + A.mulVec u) c) = _
        rw [htoFunBase_single]
        have hequ : e (rep q + A.mulVec u) = (q, u) := e.right_inv (q, u)
        rw [hequ]
  exact (LinearEquiv.ofBijective invLin ⟨hleft.injective, hright.surjective⟩).symm

/-- Explicit `LaurentAlgebra k r`-basis `{single (Quotient.out q) 1}` of
`LaurentPullbackAlgebra k A` indexed by `(Fin r → ℤ) ⧸ range A.mulVecLin`. -/
def laurentPullbackBasis (k : Type*) [CommRing k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.Basis ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) (LaurentAlgebra k r)
      (LaurentPullbackAlgebra k A) :=
  Module.Basis.ofRepr (laurentPullbackLinearEquiv k hA)

theorem laurentPullbackBasis_apply (k : Type*) [CommRing k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0)
    (q : (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) :
    laurentPullbackBasis k hA q =
      LaurentPullbackAlgebra.toLaurent.symm (AddMonoidAlgebra.single (Quotient.out q) (1 : k)) := by
  change (Finsupp.linearCombination (LaurentAlgebra k r) fun q' =>
      LaurentPullbackAlgebra.toLaurent.symm (AddMonoidAlgebra.single (Quotient.out q') (1 : k)))
    (Finsupp.single q 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- `L_r` is a free `L_r`-module via `laurentPullback k A` whenever `A.det ≠ 0`. -/
theorem laurentPullback_free (k : Type*) [CommRing k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.Free (LaurentAlgebra k r) (LaurentPullbackAlgebra k A) :=
  Module.Free.of_basis (laurentPullbackBasis k hA)

/-- `L_r` is a flat `L_r`-module via `laurentPullback k A` whenever `A.det ≠ 0`. -/
theorem laurentPullback_flat (k : Type*) [CommRing k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.Flat (LaurentAlgebra k r) (LaurentPullbackAlgebra k A) := by
  have := laurentPullback_free k hA
  infer_instance

/-- Rank of `L_r` as a free `L_r`-module via `laurentPullback k A` equals `A.det.natAbs`. -/
theorem laurentPullback_finrank (k : Type*) [CommRing k] [Nontrivial k] {r : ℕ}
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.finrank (LaurentAlgebra k r) (LaurentPullbackAlgebra k A) = A.det.natAbs := by
  have : Finite ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
    finite_quotient_lattice_of_det_ne_zero hA
  let : Fintype ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := Fintype.ofFinite _
  rw [Module.finrank_eq_card_basis (laurentPullbackBasis k hA), ← Nat.card_eq_fintype_card,
    card_quotient_lattice_eq_natAbs_det hA]

end LaurentPullback

/-! ### Section 6: Tor vanishing and zero-th Tor `|det A|` (Paper F Theorem 6.1) -/

section LaurentTor

variable (k : Type*) [CommRing k] {r : ℕ}

/-- Flatness exactness: tensoring any exact sequence of `L_r`-modules with
`LaurentPullbackAlgebra k A` preserves exactness. -/
theorem laurentTor_exact {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module (LaurentAlgebra k r) M₁]
    [AddCommGroup M₂] [Module (LaurentAlgebra k r) M₂]
    [AddCommGroup M₃] [Module (LaurentAlgebra k r) M₃]
    {f : M₁ →ₗ[LaurentAlgebra k r] M₂} {g : M₂ →ₗ[LaurentAlgebra k r] M₃}
    (hex : Function.Exact f g) :
    Function.Exact
      (f.lTensor (LaurentPullbackAlgebra k A))
      (g.lTensor (LaurentPullbackAlgebra k A)) := by
  have := laurentPullback_flat k hA
  exact Module.Flat.lTensor_exact (LaurentPullbackAlgebra k A) hex

/-- **Higher Tor vanishing (`Tor_p(L_r, M) = 0` for `p > 0`)**: for any exact sequence
`P_{p+1} →[d_{p+1}] P_p →[d_p] P_{p-1}` in a projective/free resolution of any `L_r`-module,
the `p`-th homology after tensoring with `LaurentPullbackAlgebra k A` is trivial
(`Subsingleton`). -/
theorem laurentTor_eq_zero_of_pos {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0)
    {P₁ P₂ P₃ : Type*} [AddCommGroup P₁] [Module (LaurentAlgebra k r) P₁]
    [AddCommGroup P₂] [Module (LaurentAlgebra k r) P₂]
    [AddCommGroup P₃] [Module (LaurentAlgebra k r) P₃]
    {d₂ : P₁ →ₗ[LaurentAlgebra k r] P₂} {d₁ : P₂ →ₗ[LaurentAlgebra k r] P₃}
    (hex : Function.Exact d₂ d₁) :
    LinearMap.range (d₂.lTensor (LaurentPullbackAlgebra k A)) =
      LinearMap.ker (d₁.lTensor (LaurentPullbackAlgebra k A)) ∧
    Subsingleton
      (LinearMap.ker (d₁.lTensor (LaurentPullbackAlgebra k A)) ⧸
        (LinearMap.range (d₂.lTensor (LaurentPullbackAlgebra k A))).comap
          (LinearMap.ker (d₁.lTensor (LaurentPullbackAlgebra k A))).subtype) := by
  have hEq :
      LinearMap.range (d₂.lTensor (LaurentPullbackAlgebra k A)) =
        LinearMap.ker (d₁.lTensor (LaurentPullbackAlgebra k A)) :=
    (LinearMap.exact_iff.mp (laurentTor_exact k hA hex)).symm
  refine ⟨hEq, ?_⟩
  rw [hEq, Submodule.comap_subtype_self]
  infer_instance

/-- The augmentation homomorphism `laurentAugment : L_r →ₐ[k] k`, evaluating all `t_i = 1`
(sending `single v c ↦ c`). -/
def laurentAugment (r : ℕ) : LaurentAlgebra k r →ₐ[k] k :=
  AddMonoidAlgebra.lift k k (Fin r → ℤ) 1

@[simp]
theorem laurentAugment_single (v : Fin r → ℤ) (c : k) :
    laurentAugment k r (AddMonoidAlgebra.single v c) = c := by
  simp [laurentAugment]

/-- The augmentation ideal `I_aug = ⟨t_1 - 1, ..., t_r - 1⟩` of `L_r`. -/
def laurentAugIdeal (r : ℕ) : Ideal (LaurentAlgebra k r) :=
  Ideal.span (Set.range fun i : Fin r => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k) - 1)

/-- The augmentation ideal `⟨t_1 - 1, ..., t_r - 1⟩` coincides with `ker(laurentAugment)`. -/
theorem laurentAugIdeal_eq_ker_laurentAugment (r : ℕ) :
    laurentAugIdeal k r = RingHom.ker (laurentAugment k r).toRingHom := by
  apply le_antisymm
  · rw [laurentAugIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]
  · intro f hf
    have hmon : ∀ v : Fin r → ℤ,
        AddMonoidAlgebra.single v (1 : k) - 1 ∈ laurentAugIdeal k r := by
      have hgen : ∀ i : Fin r,
          AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k) - 1 ∈ laurentAugIdeal k r :=
        fun i => Ideal.subset_span ⟨i, rfl⟩
      have hneg : ∀ u : Fin r → ℤ,
          AddMonoidAlgebra.single u (1 : k) - 1 ∈ laurentAugIdeal k r →
          AddMonoidAlgebra.single (-u) (1 : k) - 1 ∈ laurentAugIdeal k r := by
        intro u hu
        have hmul :
            AddMonoidAlgebra.single (-u) (1 : k) - 1 =
              -(AddMonoidAlgebra.single (-u) (1 : k)) *
                (AddMonoidAlgebra.single u (1 : k) - 1) := by
          rw [mul_sub, neg_mul, neg_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel,
            mul_one, mul_one, ← AddMonoidAlgebra.one_def]
          abel
        rw [hmul]
        exact Ideal.mul_mem_left _ _ hu
      have hadd : ∀ u w : Fin r → ℤ,
          AddMonoidAlgebra.single u (1 : k) - 1 ∈ laurentAugIdeal k r →
          AddMonoidAlgebra.single w (1 : k) - 1 ∈ laurentAugIdeal k r →
          AddMonoidAlgebra.single (u + w) (1 : k) - 1 ∈ laurentAugIdeal k r := by
        intro u w hu hw
        have hdecomp :
            AddMonoidAlgebra.single (u + w) (1 : k) - 1 =
              (AddMonoidAlgebra.single u (1 : k) - 1) * AddMonoidAlgebra.single w (1 : k) +
                (AddMonoidAlgebra.single w (1 : k) - 1) := by
          rw [sub_mul, AddMonoidAlgebra.single_mul_single, mul_one, one_mul]
          abel
        rw [hdecomp]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hu) hw
      have hzsmul : ∀ (n : ℤ) (i : Fin r),
          AddMonoidAlgebra.single (n • Pi.single i (1 : ℤ)) (1 : k) - 1 ∈ laurentAugIdeal k r := by
        intro n i
        induction n using Int.induction_on with
        | zero =>
          simp [AddMonoidAlgebra.one_def]
        | succ m ih =>
          rw [add_zsmul, one_zsmul]
          exact hadd _ _ ih (hgen i)
        | pred m ih =>
          have hsub :
              (-(m : ℤ) - 1) • (Pi.single i (1 : ℤ) : Fin r → ℤ) =
                (-(m : ℤ) • (Pi.single i (1 : ℤ) : Fin r → ℤ)) +
                  -(Pi.single i (1 : ℤ) : Fin r → ℤ) := by
            rw [sub_zsmul, one_zsmul]
          rw [hsub]
          exact hadd _ _ ih (hneg _ (hgen i))
      intro v
      have hv : v = ∑ i : Fin r, (v i) • Pi.single i (1 : ℤ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv]
      have hsum : ∀ s : Finset (Fin r),
          AddMonoidAlgebra.single (∑ i ∈ s, (v i) • Pi.single i (1 : ℤ)) (1 : k) - 1 ∈
            laurentAugIdeal k r := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [AddMonoidAlgebra.one_def]
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha]
          exact hadd _ _ (hzsmul (v a) a) ih
      exact hsum Finset.univ
    -- Write `f = f - algebraMap k L_r (laurentAugment f)` and expand in `single v c`.
    have hf0 : laurentAugment k r f = 0 := hf
    have hdiff : ∀ x : LaurentAlgebra k r,
        x - algebraMap k (LaurentAlgebra k r) (laurentAugment k r x) ∈ laurentAugIdeal k r := by
      intro x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        have h : x + y - algebraMap k (LaurentAlgebra k r) (laurentAugment k r (x + y)) =
            (x - algebraMap k (LaurentAlgebra k r) (laurentAugment k r x)) +
              (y - algebraMap k (LaurentAlgebra k r) (laurentAugment k r y)) := by
          rw [map_add, map_add]
          abel
        rw [h]
        exact Ideal.add_mem _ hx hy
      | single v c =>
        rw [laurentAugment_single]
        have h : AddMonoidAlgebra.single v c - algebraMap k (LaurentAlgebra k r) c =
            algebraMap k (LaurentAlgebra k r) c * (AddMonoidAlgebra.single v (1 : k) - 1) := by
          rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub,
            AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [h]
        exact Ideal.mul_mem_left _ _ (hmon v)
    simpa [hf0] using hdiff f

/-- The base ring `k` viewed as an `L_r`-algebra via `laurentAugment k r` (evaluating `t_i = 1`). -/
def LaurentAugmentBase (k : Type*) (_r : ℕ) : Type _ :=
  k

namespace LaurentAugmentBase

variable {k : Type*} [CommRing k] {r : ℕ}

instance instCommRing : CommRing (LaurentAugmentBase k r) :=
  inferInstanceAs (CommRing k)

instance instAlgebraBase : Algebra k (LaurentAugmentBase k r) :=
  Algebra.id k

instance instAlgebraLaurent : Algebra (LaurentAlgebra k r) (LaurentAugmentBase k r) :=
  (laurentAugment k r).toRingHom.toAlgebra

instance instIsScalarTower : IsScalarTower k (LaurentAlgebra k r) (LaurentAugmentBase k r) :=
  IsScalarTower.of_algebraMap_eq' (laurentAugment k r).comp_algebraMap.symm

/-- Linear equivalence between `LaurentAugmentBase k r` and `k`. -/
def toBase : LaurentAugmentBase k r ≃ₗ[k] k :=
  LinearEquiv.refl k k

end LaurentAugmentBase

/-- **Zero-th Tor equivalence**:
`L_r ⊗_{[A]^*} k ≃ₗ[k] (((Fin r → ℤ) ⧸ range A.mulVecLin) →₀ k)`. -/
def laurentTorZeroEquiv {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    (LaurentPullbackAlgebra k A ⊗[LaurentAlgebra k r] LaurentAugmentBase k r) ≃ₗ[k]
      (((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) →₀ k) := by
  classical
  let Q := (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin
  let L := LaurentAlgebra k r
  let e1 : (LaurentPullbackAlgebra k A ⊗[L] LaurentAugmentBase k r) ≃ₗ[k]
      ((Q →₀ L) ⊗[L] LaurentAugmentBase k r) :=
    (LinearEquiv.rTensor (LaurentAugmentBase k r)
      (laurentPullbackLinearEquiv k hA)).restrictScalars k
  let e2 : ((Q →₀ L) ⊗[L] LaurentAugmentBase k r) ≃ₗ[k]
      (Q →₀ (L ⊗[L] LaurentAugmentBase k r)) :=
    (TensorProduct.finsuppLeft L L L (LaurentAugmentBase k r) Q).restrictScalars k
  let e3 : (Q →₀ (L ⊗[L] LaurentAugmentBase k r)) ≃ₗ[k] (Q →₀ k) :=
    Finsupp.mapRange.linearEquiv
      (((TensorProduct.lid L (LaurentAugmentBase k r)).restrictScalars k).trans
        LaurentAugmentBase.toBase)
  exact e1.trans (e2.trans e3)

/-- **Paper F Theorem 6.1 (Laurent Tor_0 rank formula)**: for any `[CommRing k]` with
`[StrongRankCondition k]` (in particular any field `k`) and `A : Matrix (Fin r) (Fin r) ℤ` with
`A.det ≠ 0`, `Module.finrank k (L_r ⊗_{[A]^*} k) = A.det.natAbs`. -/
theorem laurentTor_zero_finrank_eq_natAbs_det [StrongRankCondition k]
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.finrank k (LaurentPullbackAlgebra k A ⊗[LaurentAlgebra k r] LaurentAugmentBase k r) =
      A.det.natAbs := by
  have : Finite ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
    finite_quotient_lattice_of_det_ne_zero hA
  let : Fintype ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := Fintype.ofFinite _
  rw [(laurentTorZeroEquiv k hA).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, card_quotient_lattice_eq_natAbs_det hA]

/-- Explicit quotient-ring presentation of `Tor_0`:
`L_r ⧸ Ideal.map (laurentPullback k A) (laurentAugIdeal k r) ≃ₐ[k] AddMonoidAlgebra k Q`
where `Q = (Fin r → ℤ) ⧸ range A.mulVecLin`. -/
def laurentPullbackQuotientEquiv {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    (LaurentAlgebra k r ⧸
        Ideal.map (laurentPullback k A).toRingHom (laurentAugIdeal k r)) ≃ₐ[k]
      AddMonoidAlgebra k ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := by
  let Q := (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin
  let mk : (Fin r → ℤ) →+ Q := (LinearMap.range A.mulVecLin).mkQ.toAddMonoidHom
  let π : LaurentAlgebra k r →ₐ[k] AddMonoidAlgebra k Q :=
    AddMonoidAlgebra.mapDomainAlgHom k k mk
  have hout : ∀ q : Q, mk (Quotient.out q) = q := Quotient.out_eq
  have hsurj : Function.Surjective π := by
    intro y
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, map_zero π⟩
    | add y₁ y₂ h₁ h₂ =>
      rcases h₁ with ⟨x₁, rfl⟩
      rcases h₂ with ⟨x₂, rfl⟩
      exact ⟨x₁ + x₂, map_add π x₁ x₂⟩
    | single q c =>
      refine ⟨AddMonoidAlgebra.single (Quotient.out q) c, ?_⟩
      simp [π, hout]
  have hker : RingHom.ker (π : LaurentAlgebra k r →+* AddMonoidAlgebra k Q) =
      Ideal.map (laurentPullback k A).toRingHom (laurentAugIdeal k r) := by
    apply le_antisymm
    · intro x hx
      let g : Q →₀ LaurentAlgebra k r :=
        laurentPullbackLinearEquiv k hA (LaurentPullbackAlgebra.toLaurent.symm x)
      have hx_eq : x = g.sum fun q p =>
          laurentPullback k A p * AddMonoidAlgebra.single (Quotient.out q) (1 : k) := by
        have hback := congr_arg LaurentPullbackAlgebra.toLaurent
          ((laurentPullbackLinearEquiv k hA).symm_apply_apply
            (LaurentPullbackAlgebra.toLaurent.symm x))
        change LaurentPullbackAlgebra.toLaurent
            ((Finsupp.linearCombination (LaurentAlgebra k r) fun q' : Q =>
                LaurentPullbackAlgebra.toLaurent.symm
                  (AddMonoidAlgebra.single (Quotient.out q') (1 : k))) g) = x at hback
        rw [← hback, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [LaurentPullbackAlgebra.smul_def]
        rfl
      have hπx : π x = g.sum fun q p =>
          AddMonoidAlgebra.single q (laurentAugment k r p) := by
        rw [hx_eq, Finsupp.sum, map_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [map_mul]
        have h1 : π (laurentPullback k A (g q)) =
            algebraMap k (AddMonoidAlgebra k Q) (laurentAugment k r (g q)) := by
          induction g q using AddMonoidAlgebra.induction_linear with
          | zero => simp
          | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
          | single u c =>
            have h0 : mk (A.mulVec u) = 0 :=
              (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩
            simp [π, h0, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
              AddMonoidAlgebra.smul_single]
        have h2 : π (AddMonoidAlgebra.single (Quotient.out q) (1 : k)) =
            AddMonoidAlgebra.single q (1 : k) := by
          simp [π, hout]
        rw [h1, h2, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have hπ0 : π x = 0 := hx
      rw [hπ0] at hπx
      have hcoeff : ∀ q : Q, laurentAugment k r (g q) = 0 := by
        intro q
        classical
        let ev : AddMonoidAlgebra k Q →ₗ[k] k :=
          (Finsupp.lapply q).comp (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
        have hq := congr_arg ev hπx.symm
        rw [Finsupp.sum, map_sum, map_zero] at hq
        rw [Finset.sum_eq_single q] at hq
        · simpa [ev, AddMonoidAlgebra.coeff_single, Finsupp.lapply_apply] using hq
        · intro q' _ hne
          change (AddMonoidAlgebra.single q' (laurentAugment k r (g q'))).coeff q = 0
          simp [AddMonoidAlgebra.coeff_single, hne]
        · intro hnot
          have hgq : g q = 0 := Finsupp.notMem_support_iff.mp hnot
          simp [hgq]
      rw [hx_eq, Finsupp.sum]
      refine Submodule.sum_mem _ fun q _ => Ideal.mul_mem_right _ _ ?_
      apply Ideal.mem_map_of_mem
      rw [laurentAugIdeal_eq_ker_laurentAugment]
      exact hcoeff q
    · rw [Ideal.map_le_iff_le_comap, laurentAugIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_sub, map_one, laurentPullback_single]
      have h0 : mk (A.col i) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨Pi.single i 1, Matrix.mulVec_single_one A i⟩
      simp [π, h0, AddMonoidAlgebra.one_def]
  exact (Ideal.quotientEquivAlgOfEq k hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

/-- Dimension of the explicit quotient `L_r ⧸ Ideal.span {laurentPullback A (t_i - 1) | i}`
equals `A.det.natAbs`. -/
theorem laurentPullback_quotient_finrank_eq_natAbs_det [StrongRankCondition k]
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) :
    Module.finrank k
      (LaurentAlgebra k r ⧸
        Ideal.span (Set.range fun i : Fin r =>
          laurentPullback k A (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k) - 1))) =
      A.det.natAbs := by
  have hI :
      Ideal.span (Set.range fun i : Fin r =>
          laurentPullback k A (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : k) - 1)) =
        Ideal.map (laurentPullback k A).toRingHom (laurentAugIdeal k r) := by
    rw [laurentAugIdeal, Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hI]
  have : Finite ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
    finite_quotient_lattice_of_det_ne_zero hA
  let : Fintype ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := Fintype.ofFinite _
  rw [(laurentPullbackQuotientEquiv k hA).toLinearEquiv.finrank_eq,
    (AddMonoidAlgebra.coeffLinearEquiv k).finrank_eq,
    Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card,
    card_quotient_lattice_eq_natAbs_det hA]

end LaurentTor

/-! ### Section 7: Combined Paper F Theorem 6.1 — Product stability with invertible Adams maps -/

section ProductStability

variable (k : Type*) [CommRing k] {r : ℕ} {H : Type*} [CommRing H] [Algebra k H]

/-- The product endomorphism `laurentPullback k A ⊗ Φ` on `L_r ⊗[k] H`. -/
def productEndo (A : Matrix (Fin r) (Fin r) ℤ) (Φ : H →ₐ[k] H) :
    (LaurentAlgebra k r ⊗[k] H) →ₐ[k] (LaurentAlgebra k r ⊗[k] H) :=
  Algebra.TensorProduct.map (laurentPullback k A) Φ

/-- `L_r ⊗[k] H` viewed as an algebra over itself via `productEndo k A Φ`. -/
def ProductPullbackAlgebra (k : Type*) [CommRing k] {r : ℕ} {H : Type*} [CommRing H] [Algebra k H]
    (_A : Matrix (Fin r) (Fin r) ℤ) (_Φ : H →ₐ[k] H) : Type _ :=
  LaurentAlgebra k r ⊗[k] H

namespace ProductPullbackAlgebra

variable {k : Type*} [CommRing k] {r : ℕ} {H : Type*} [CommRing H] [Algebra k H]
  {A : Matrix (Fin r) (Fin r) ℤ} {Φ : H →ₐ[k] H}

instance instCommRing : CommRing (ProductPullbackAlgebra k A Φ) :=
  inferInstanceAs (CommRing (LaurentAlgebra k r ⊗[k] H))

/-- Ring equivalence between `ProductPullbackAlgebra k A Φ` and `L_r ⊗[k] H`. -/
def toTensor : ProductPullbackAlgebra k A Φ ≃+* (LaurentAlgebra k r ⊗[k] H) :=
  RingEquiv.refl _

instance instAlgebraBase : Algebra k (ProductPullbackAlgebra k A Φ) :=
  inferInstanceAs (Algebra k (LaurentAlgebra k r ⊗[k] H))

/-- `k`-linear equivalence between `ProductPullbackAlgebra k A Φ` and `L_r ⊗[k] H`. -/
def toTensorLinear : ProductPullbackAlgebra k A Φ ≃ₗ[k] (LaurentAlgebra k r ⊗[k] H) :=
  LinearEquiv.refl k _

instance instAlgebraProduct :
    Algebra (LaurentAlgebra k r ⊗[k] H) (ProductPullbackAlgebra k A Φ) :=
  (productEndo k A Φ).toRingHom.toAlgebra

instance instIsScalarTower :
    IsScalarTower k (LaurentAlgebra k r ⊗[k] H) (ProductPullbackAlgebra k A Φ) :=
  IsScalarTower.of_algebraMap_eq' (productEndo k A Φ).comp_algebraMap.symm

theorem smul_def (e : LaurentAlgebra k r ⊗[k] H) (x : ProductPullbackAlgebra k A Φ) :
    e • x = toTensor.symm (productEndo k A Φ e * toTensor x) :=
  rfl

end ProductPullbackAlgebra

/-- Explicit `(L_r ⊗[k] H)`-linear equivalence showing `ProductPullbackAlgebra k A Φ.toAlgHom` is
free of rank `|det A|` whenever `A.det ≠ 0` and `Φ : H ≃ₐ[k] H` is bijective. -/
def productPullbackLinearEquiv {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H) :
    ProductPullbackAlgebra k A Φ.toAlgHom ≃ₗ[LaurentAlgebra k r ⊗[k] H]
      (((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) →₀ (LaurentAlgebra k r ⊗[k] H)) := by
  classical
  let Q := (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin
  let L := LaurentAlgebra k r
  let E := L ⊗[k] H
  let invLin : (Q →₀ E) →ₗ[E] ProductPullbackAlgebra k A Φ.toAlgHom :=
    Finsupp.linearCombination E fun q : Q =>
      ProductPullbackAlgebra.toTensor.symm
        (AddMonoidAlgebra.single (Quotient.out q) (1 : k) ⊗ₜ[k] (1 : H))
  let eFinsupp : (Q →₀ E) ≃ₗ[k] ((Q →₀ L) ⊗[k] H) :=
    (TensorProduct.finsuppLeft k k L H Q).symm
  let eL : (Q →₀ L) ≃ₗ[k] L :=
    ((laurentPullbackLinearEquiv k hA).symm.restrictScalars k).trans
      LaurentPullbackAlgebra.toLaurentLinear
  let eProd : (Q →₀ E) ≃ₗ[k] ProductPullbackAlgebra k A Φ.toAlgHom :=
    (eFinsupp.trans (TensorProduct.congr eL Φ.toLinearEquiv)).trans
      ProductPullbackAlgebra.toTensorLinear.symm
  have hagree : ∀ g : Q →₀ E, invLin g = eProd g := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single q e =>
      induction e using TensorProduct.inductionOn with
      | tmul p h =>
        apply ProductPullbackAlgebra.toTensor.injective
        have hlhs : ProductPullbackAlgebra.toTensor (invLin (Finsupp.single q (p ⊗ₜ[k] h))) =
            (laurentPullback k A p * AddMonoidAlgebra.single (Quotient.out q) (1 : k)) ⊗ₜ[k]
              Φ h := by
          dsimp [invLin]
          rw [Finsupp.linearCombination_single, ProductPullbackAlgebra.smul_def]
          change (laurentPullback k A p ⊗ₜ[k] Φ h) *
              (AddMonoidAlgebra.single (Quotient.out q) (1 : k) ⊗ₜ[k] (1 : H)) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        have hrhs : ProductPullbackAlgebra.toTensor (eProd (Finsupp.single q (p ⊗ₜ[k] h))) =
            (laurentPullback k A p * AddMonoidAlgebra.single (Quotient.out q) (1 : k)) ⊗ₜ[k]
              Φ h := by
          change (TensorProduct.congr eL Φ.toLinearEquiv)
            ((TensorProduct.finsuppLeft k k L H Q).symm (Finsupp.single q (p ⊗ₜ[k] h))) = _
          rw [TensorProduct.finsuppLeft_symm_apply_single, TensorProduct.congr_tmul]
          congr 1
          change LaurentPullbackAlgebra.toLaurent
            ((Finsupp.linearCombination L fun q' : Q =>
                LaurentPullbackAlgebra.toLaurent.symm
                  (AddMonoidAlgebra.single (Quotient.out q') (1 : k)))
              (Finsupp.single q p)) = _
          rw [Finsupp.linearCombination_single, LaurentPullbackAlgebra.smul_def]
          rfl
        exact hlhs.trans hrhs.symm
      | add e₁ e₂ h₁ h₂ =>
        rw [Finsupp.single_add, map_add, map_add, h₁, h₂]
  have hbij : Function.Bijective invLin := by
    have hfun : (invLin : (Q →₀ E) → ProductPullbackAlgebra k A Φ.toAlgHom) = eProd :=
      funext hagree
    rw [hfun]
    exact eProd.bijective
  exact (LinearEquiv.ofBijective invLin hbij).symm

/-- Explicit basis `{single (Quotient.out q) 1 ⊗ 1}` of `L_r ⊗[k] H` over itself via
`laurentPullback k A ⊗ Φ`. -/
def productPullbackBasis {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H) :
    Module.Basis ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) (LaurentAlgebra k r ⊗[k] H)
      (ProductPullbackAlgebra k A Φ.toAlgHom) :=
  Module.Basis.ofRepr (productPullbackLinearEquiv k hA Φ)

theorem productPullback_free {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H) :
    Module.Free (LaurentAlgebra k r ⊗[k] H) (ProductPullbackAlgebra k A Φ.toAlgHom) :=
  Module.Free.of_basis (productPullbackBasis k hA Φ)

theorem productPullback_flat {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H) :
    Module.Flat (LaurentAlgebra k r ⊗[k] H) (ProductPullbackAlgebra k A Φ.toAlgHom) := by
  have := productPullback_free k hA Φ
  infer_instance

theorem productPullback_finrank [Nontrivial (LaurentAlgebra k r ⊗[k] H)]
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H) :
    Module.finrank (LaurentAlgebra k r ⊗[k] H) (ProductPullbackAlgebra k A Φ.toAlgHom) =
      A.det.natAbs := by
  have : Finite ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
    finite_quotient_lattice_of_det_ne_zero hA
  let : Fintype ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := Fintype.ofFinite _
  rw [Module.finrank_eq_card_basis (productPullbackBasis k hA Φ), ← Nat.card_eq_fintype_card,
    card_quotient_lattice_eq_natAbs_det hA]

/-- Higher Tor vanishing for the product pullback `laurentPullback k A ⊗ Φ`: exactness is
preserved by tensoring with `ProductPullbackAlgebra k A Φ.toAlgHom`. -/
theorem productPullback_tor_exact {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module (LaurentAlgebra k r ⊗[k] H) M₁]
    [AddCommGroup M₂] [Module (LaurentAlgebra k r ⊗[k] H) M₂]
    [AddCommGroup M₃] [Module (LaurentAlgebra k r ⊗[k] H) M₃]
    {f : M₁ →ₗ[LaurentAlgebra k r ⊗[k] H] M₂} {g : M₂ →ₗ[LaurentAlgebra k r ⊗[k] H] M₃}
    (hex : Function.Exact f g) :
    Function.Exact
      (f.lTensor (ProductPullbackAlgebra k A Φ.toAlgHom))
      (g.lTensor (ProductPullbackAlgebra k A Φ.toAlgHom)) := by
  have := productPullback_flat k hA Φ
  exact Module.Flat.lTensor_exact (ProductPullbackAlgebra k A Φ.toAlgHom) hex

/-- The base ring `k` viewed as an `(L_r ⊗[k] H)`-algebra via `laurentAugment k r ⊗ ε_H`. -/
def ProductAugmentBase (k : Type*) [CommRing k] (_r : ℕ) {H : Type*} [CommRing H] [Algebra k H]
    (_εH : H →ₐ[k] k) : Type _ :=
  k

namespace ProductAugmentBase

variable {k : Type*} [CommRing k] {r : ℕ} {H : Type*} [CommRing H] [Algebra k H]
  {εH : H →ₐ[k] k}

instance instCommRing : CommRing (ProductAugmentBase k r εH) :=
  inferInstanceAs (CommRing k)

instance instAlgebraBase : Algebra k (ProductAugmentBase k r εH) :=
  Algebra.id k

/-- Product augmentation `L_r ⊗[k] H →ₐ[k] k` given by `laurentAugment k r ⊗ εH`. -/
def augHom (k : Type*) [CommRing k] (r : ℕ) {H : Type*} [CommRing H] [Algebra k H]
    (εH : H →ₐ[k] k) : (LaurentAlgebra k r ⊗[k] H) →ₐ[k] k :=
  Algebra.TensorProduct.lift (laurentAugment k r) εH (fun _ _ => Commute.all _ _)

instance instAlgebraProduct : Algebra (LaurentAlgebra k r ⊗[k] H) (ProductAugmentBase k r εH) :=
  (augHom k r εH).toRingHom.toAlgebra

instance instIsScalarTower :
    IsScalarTower k (LaurentAlgebra k r ⊗[k] H) (ProductAugmentBase k r εH) :=
  IsScalarTower.of_algebraMap_eq' (augHom k r εH).comp_algebraMap.symm

/-- Linear equivalence between `ProductAugmentBase k r εH` and `k`. -/
def toBase : ProductAugmentBase k r εH ≃ₗ[k] k :=
  LinearEquiv.refl k k

end ProductAugmentBase

/-- Fiber equivalence `(L_r ⊗[k] H) ⊗_{laurentPullback A ⊗ Φ} k ≃ₗ[k] (Q →₀ k)`. -/
def productPullbackFiberEquiv {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H)
    (εH : H →ₐ[k] k) :
    (ProductPullbackAlgebra k A Φ.toAlgHom ⊗[LaurentAlgebra k r ⊗[k] H]
        ProductAugmentBase k r εH) ≃ₗ[k]
      (((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) →₀ k) := by
  classical
  let E := LaurentAlgebra k r ⊗[k] H
  let Q := (Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin
  let e1 : (ProductPullbackAlgebra k A Φ.toAlgHom ⊗[E] ProductAugmentBase k r εH) ≃ₗ[k]
      ((Q →₀ E) ⊗[E] ProductAugmentBase k r εH) :=
    (LinearEquiv.rTensor (ProductAugmentBase k r εH)
      (productPullbackLinearEquiv k hA Φ)).restrictScalars k
  let e2 : ((Q →₀ E) ⊗[E] ProductAugmentBase k r εH) ≃ₗ[k]
      (Q →₀ (E ⊗[E] ProductAugmentBase k r εH)) :=
    (TensorProduct.finsuppLeft E E E (ProductAugmentBase k r εH) Q).restrictScalars k
  let e3 : (Q →₀ (E ⊗[E] ProductAugmentBase k r εH)) ≃ₗ[k] (Q →₀ k) :=
    Finsupp.mapRange.linearEquiv
      (((TensorProduct.lid E (ProductAugmentBase k r εH)).restrictScalars k).trans
        ProductAugmentBase.toBase)
  exact e1.trans (e2.trans e3)

/-- **Combined Paper F Theorem 6.1 fiber rank**: for any `A` with `A.det ≠ 0` and any algebra
automorphism `Φ : H ≃ₐ[k] H`, the augmented fiber
`(L_r ⊗[k] H) ⊗_{laurentPullback A ⊗ Φ} k` has `k`-rank `A.det.natAbs`. -/
theorem productPullback_fiber_finrank_eq_natAbs_det [StrongRankCondition k]
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) (Φ : H ≃ₐ[k] H) (εH : H →ₐ[k] k) :
    Module.finrank k
      (ProductPullbackAlgebra k A Φ.toAlgHom ⊗[LaurentAlgebra k r ⊗[k] H]
        ProductAugmentBase k r εH) = A.det.natAbs := by
  have : Finite ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
    finite_quotient_lattice_of_det_ne_zero hA
  let : Fintype ((Fin r → ℤ) ⧸ LinearMap.range A.mulVecLin) := Fintype.ofFinite _
  rw [(productPullbackFiberEquiv k hA Φ εH).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_eq_fintype_card, card_quotient_lattice_eq_natAbs_det hA]

end ProductStability

section CombinedPaperF

/-- **Paper F Theorem 6.1 + Lemma 6.5 Combined Theorem**: for a commutative conilpotent
`k`-bialgebra `H` over a `ℚ`-algebra `k`, an integer matrix `A` with `A.det ≠ 0`, and any nonzero
rational `d : ℚ`, the product endomorphism `laurentPullback k A ⊗ Ψ_d` on `L_r ⊗[k] H` makes
`L_r ⊗[k] H` a free, flat module over itself of rank `A.det.natAbs` (with vanishing higher Tor),
and its augmented fiber over `k` has rank `A.det.natAbs`. -/
theorem conilpotentLaurent_adams_theorem (k : Type*) [CommRing k] [Algebra ℚ k]
    [StrongRankCondition k] {r : ℕ} {H : Type*} [CommRing H] [Bialgebra k H]
    (F : ConnectedFiltration k H)
    {A : Matrix (Fin r) (Fin r) ℤ} (hA : A.det ≠ 0) {d : ℚ} (hd : d ≠ 0) :
    Module.Free (LaurentAlgebra k r ⊗[k] H)
      (ProductPullbackAlgebra k A (adamsAlgHom F d)) ∧
    Module.Flat (LaurentAlgebra k r ⊗[k] H)
      (ProductPullbackAlgebra k A (adamsAlgHom F d)) ∧
    Module.finrank k
      (ProductPullbackAlgebra k A (adamsAlgHom F d) ⊗[LaurentAlgebra k r ⊗[k] H]
        ProductAugmentBase k r (Bialgebra.counitAlgHom k H)) = A.det.natAbs :=
  ⟨productPullback_free k hA (adamsAlgEquiv F d hd),
   productPullback_flat k hA (adamsAlgEquiv F d hd),
   productPullback_fiber_finrank_eq_natAbs_det k hA (adamsAlgEquiv F d hd)
     (Bialgebra.counitAlgHom k H)⟩

end CombinedPaperF

end ExoticS4.ConilpotentAdamsTor
