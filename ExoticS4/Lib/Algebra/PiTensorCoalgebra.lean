/-
Finite tensor products of commutative bialgebras and Hopf algebras.
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Convolution
public import Mathlib.RingTheory.PiTensorProduct

/-!
# Finite tensor products of commutative bialgebras and Hopf algebras (F l.≈4055)

In the proof of Theorem F:6.1 the Tor page of the gluing of the meridian caps is computed over
the tensor power `E^{⊗r}` of the meridian sphere algebra `E`, a commutative cocommutative Hopf
algebra, and the paper states: "Unimodular row and column changes act by Hopf automorphisms
preserving the counits" (F l.≈4055). This file constructs the Hopf algebra structure on finite
tensor products that this sentence refers to.

For a commutative semiring `R` and a finite family `(Aᵢ)` of commutative `R`-bialgebras, the
tensor product `⨂ᵢ Aᵢ` (Mathlib's `PiTensorProduct`) is an `R`-bialgebra
(`PiTensorCoalgebra.instBialgebra`):

* the comultiplication is the tensor product of the comultiplications `Δ : Aᵢ → Aᵢ ⊗ Aᵢ`
  followed by the regrouping `⨂ᵢ (Aᵢ ⊗ Aᵢ) ≅ (⨂ᵢ Aᵢ) ⊗ (⨂ᵢ Aᵢ)`; on the slot inclusions
  `ιᵢ : Aᵢ → ⨂ᵢ Aᵢ` it is `Δ ∘ ιᵢ = (ιᵢ ⊗ ιᵢ) ∘ Δ` (`comul_singleAlgHom`), so
  `Δ(⊗ᵢ aᵢ) = ∏ᵢ (ιᵢ ⊗ ιᵢ)(Δ aᵢ)` (`comul_tprod`);
* the counit is the tensor product of the counits followed by `⨂ᵢ R ≅ R`,
  `ε(⊗ᵢ aᵢ) = ∏ᵢ ε(aᵢ)` (`counit_tprod`).

If every `Aᵢ` is a commutative Hopf algebra, `⨂ᵢ Aᵢ` is a Hopf algebra
(`PiTensorCoalgebra.instHopfAlgebra`) with antipode `⊗ᵢ aᵢ ↦ ⊗ᵢ S(aᵢ)`
(`antipode_singleAlgHom`).

Since the factors are commutative, all structure maps are algebra maps out of `⨂ᵢ Aᵢ`, built
with `tensorLift` from their restrictions to the slots; the coassociativity, counit and antipode
axioms are checked on each slot, where they are the axioms of `Aᵢ`.

**Scope.** The factors are commutative, as is the meridian sphere algebra with the Koszul signs
of its bigrading dropped (see `ChargeSplitting.lean`). The bialgebra structure on a tensor
product of noncommutative bialgebras is not constructed here.
-/

@[expose] public section

namespace ExoticS4

open PiTensorProduct

open scoped TensorProduct

/-! ### Algebra maps out of finite tensor products into commutative algebras -/

section Lift

variable {R ι S : Type*} {A : ι → Type*} [CommSemiring R] [Fintype ι]
  [∀ i, CommSemiring (A i)] [∀ i, Algebra R (A i)] [CommSemiring S] [Algebra R S]

/-- The algebra map `⨂ᵢ Aᵢ → S`, `⊗ᵢ aᵢ ↦ ∏ᵢ fᵢ(aᵢ)`, induced by a family of algebra maps
`fᵢ : Aᵢ → S` into a commutative algebra. -/
noncomputable def tensorLift (f : ∀ i, A i →ₐ[R] S) : (⨂[R] i, A i) →ₐ[R] S :=
  liftAlgHom ((MultilinearMap.mkPiAlgebra R ι S).compLinearMap fun i => (f i).toLinearMap)
    (by simp) (fun x y => by simp [Finset.prod_mul_distrib])

@[simp]
lemma tensorLift_tprod (f : ∀ i, A i →ₐ[R] S) (x : ∀ i, A i) :
    tensorLift f (tprod R x) = ∏ i, f i (x i) := by
  simp [tensorLift]

@[simp]
lemma tensorLift_comp_singleAlgHom [DecidableEq ι] (f : ∀ i, A i →ₐ[R] S) (i : ι) :
    (tensorLift f).comp (singleAlgHom i) = f i := by
  ext a
  rw [AlgHom.comp_apply, singleAlgHom_apply, tensorLift_tprod]
  refine (Finset.prod_eq_single i (fun j _ hj => ?_) (by simp)).trans ?_
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]
  · rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]

/-- An algebra map out of `⨂ᵢ Aᵢ` into a commutative algebra is the lift of its restrictions to
the slots. -/
lemma eq_tensorLift_iff [DecidableEq ι] (f : ∀ i, A i →ₐ[R] S) (g : (⨂[R] i, A i) →ₐ[R] S) :
    g = tensorLift f ↔ ∀ i, g.comp (singleAlgHom i) = f i :=
  ⟨fun h i => h ▸ tensorLift_comp_singleAlgHom f i,
    fun h => algHom_ext fun i => by rw [h, tensorLift_comp_singleAlgHom]⟩

/-- A pure tensor is the product of its slots: `⊗ᵢ xᵢ = ∏ᵢ ιᵢ(xᵢ)`. -/
lemma tprod_eq_prod_singleAlgHom [DecidableEq ι] (x : ∀ i, A i) :
    tprod R x = ∏ i, singleAlgHom (R := R) (A := A) i (x i) := by
  have h : tensorLift (fun i => singleAlgHom (R := R) (A := A) i) = AlgHom.id R _ :=
    ((eq_tensorLift_iff _ _).2 fun i => AlgHom.id_comp _).symm
  rw [← tensorLift_tprod, h, AlgHom.id_apply]

end Lift

namespace PiTensorCoalgebra

/-! ### The bialgebra structure -/

section Bialgebra

variable (R : Type*) {ι : Type*} (A : ι → Type*) [CommSemiring R] [Fintype ι]
  [∀ i, CommSemiring (A i)] [∀ i, Bialgebra R (A i)]

/-- The comultiplication of `⨂ᵢ Aᵢ` as an algebra map: the tensor product of the
comultiplications `Δ : Aᵢ → Aᵢ ⊗ Aᵢ` followed by the regrouping
`⨂ᵢ (Aᵢ ⊗ Aᵢ) ≅ (⨂ᵢ Aᵢ) ⊗ (⨂ᵢ Aᵢ)`, i.e. the algebra map with `Δ ∘ ιᵢ = (ιᵢ ⊗ ιᵢ) ∘ Δ` for
the slot inclusions `ιᵢ`. -/
noncomputable def comulAlgHom : (⨂[R] i, A i) →ₐ[R] (⨂[R] i, A i) ⊗[R] (⨂[R] i, A i) :=
  letI := Classical.decEq ι
  tensorLift fun i => (Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
    (singleAlgHom (R := R) (A := A) i)).comp (Bialgebra.comulAlgHom R (A i))

/-- The counit of `⨂ᵢ Aᵢ` as an algebra map, `⊗ᵢ aᵢ ↦ ∏ᵢ ε(aᵢ)`: the tensor product of the
counits followed by `⨂ᵢ R ≅ R`. -/
noncomputable def counitAlgHom : (⨂[R] i, A i) →ₐ[R] R :=
  tensorLift fun i => Bialgebra.counitAlgHom R (A i)

variable {R A}

/-- On the `i`th slot the comultiplication is `Δ ∘ ιᵢ = (ιᵢ ⊗ ιᵢ) ∘ Δ`. -/
theorem comulAlgHom_comp_singleAlgHom [DecidableEq ι] (i : ι) :
    (comulAlgHom R A).comp (singleAlgHom (R := R) (A := A) i) =
      (Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
        (singleAlgHom (R := R) (A := A) i)).comp (Bialgebra.comulAlgHom R (A i)) := by
  obtain rfl : ‹DecidableEq ι› = Classical.decEq ι := Subsingleton.elim _ _
  let _ : DecidableEq ι := Classical.decEq ι
  exact tensorLift_comp_singleAlgHom _ i

theorem comulAlgHom_singleAlgHom [DecidableEq ι] (i : ι) (a : A i) :
    comulAlgHom R A (singleAlgHom (R := R) (A := A) i a) =
      Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
        (singleAlgHom (R := R) (A := A) i) (Coalgebra.comul (R := R) a) :=
  DFunLike.congr_fun (comulAlgHom_comp_singleAlgHom i) a

/-- On the `i`th slot the counit is the counit of `Aᵢ`: `ε ∘ ιᵢ = ε`. -/
theorem counitAlgHom_comp_singleAlgHom [DecidableEq ι] (i : ι) :
    (counitAlgHom R A).comp (singleAlgHom (R := R) (A := A) i) =
      Bialgebra.counitAlgHom R (A i) :=
  tensorLift_comp_singleAlgHom _ i

theorem counitAlgHom_singleAlgHom [DecidableEq ι] (i : ι) (a : A i) :
    counitAlgHom R A (singleAlgHom (R := R) (A := A) i a) = Coalgebra.counit (R := R) a :=
  DFunLike.congr_fun (counitAlgHom_comp_singleAlgHom i) a

private theorem assoc_map_comulAlgHom_map [DecidableEq ι] (i : ι) (x : A i ⊗[R] A i) :
    Algebra.TensorProduct.assoc R R R (⨂[R] i, A i) (⨂[R] i, A i) (⨂[R] i, A i)
        (Algebra.TensorProduct.map (comulAlgHom R A) (AlgHom.id R (⨂[R] i, A i))
          (Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
            (singleAlgHom (R := R) (A := A) i) x)) =
      Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
        (Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
          (singleAlgHom (R := R) (A := A) i))
        (TensorProduct.assoc R (A i) (A i) (A i)
          ((Coalgebra.comul (R := R) (A := A i)).rTensor (A i) x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul b c =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, comulAlgHom_singleAlgHom,
      LinearMap.rTensor_tmul]
    generalize Coalgebra.comul (R := R) b = y
    induction y using TensorProduct.inductionOn with
    | tmul p q =>
      simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.assoc_tmul,
        TensorProduct.assoc_tmul]
    | add y z hy hz => simp only [map_add, TensorProduct.add_tmul, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem map_id_comulAlgHom_map [DecidableEq ι] (i : ι) (x : A i ⊗[R] A i) :
    Algebra.TensorProduct.map (AlgHom.id R (⨂[R] i, A i)) (comulAlgHom R A)
        (Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
          (singleAlgHom (R := R) (A := A) i) x) =
      Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
        (Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
          (singleAlgHom (R := R) (A := A) i))
        ((Coalgebra.comul (R := R) (A := A i)).lTensor (A i) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b c =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, comulAlgHom_singleAlgHom,
      LinearMap.lTensor_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem map_counitAlgHom_id_map [DecidableEq ι] (i : ι) (x : A i ⊗[R] A i) :
    Algebra.TensorProduct.map (counitAlgHom R A) (AlgHom.id R (⨂[R] i, A i))
        (Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
          (singleAlgHom (R := R) (A := A) i) x) =
      Algebra.TensorProduct.map (AlgHom.id R R) (singleAlgHom (R := R) (A := A) i)
        ((Coalgebra.counit (R := R) (A := A i)).rTensor (A i) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b c =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, counitAlgHom_singleAlgHom,
      LinearMap.rTensor_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem map_id_counitAlgHom_map [DecidableEq ι] (i : ι) (x : A i ⊗[R] A i) :
    Algebra.TensorProduct.map (AlgHom.id R (⨂[R] i, A i)) (counitAlgHom R A)
        (Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
          (singleAlgHom (R := R) (A := A) i) x) =
      Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i) (AlgHom.id R R)
        ((Coalgebra.counit (R := R) (A := A i)).lTensor (A i) x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b c =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, counitAlgHom_singleAlgHom,
      LinearMap.lTensor_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The bialgebra structure on a finite tensor product `⨂ᵢ Aᵢ` of commutative bialgebras, with
comultiplication `comulAlgHom` and counit `counitAlgHom`. -/
noncomputable instance instBialgebra : Bialgebra R (⨂[R] i, A i) :=
  Bialgebra.ofAlgHom (comulAlgHom R A) (counitAlgHom R A)
    (by
      classical
      refine algHom_ext fun i => AlgHom.ext fun a => ?_
      change Algebra.TensorProduct.assoc R R R (⨂[R] i, A i) (⨂[R] i, A i) (⨂[R] i, A i)
          (Algebra.TensorProduct.map (comulAlgHom R A) (AlgHom.id R (⨂[R] i, A i))
            (comulAlgHom R A (singleAlgHom (R := R) (A := A) i a))) =
        Algebra.TensorProduct.map (AlgHom.id R (⨂[R] i, A i)) (comulAlgHom R A)
          (comulAlgHom R A (singleAlgHom (R := R) (A := A) i a))
      rw [comulAlgHom_singleAlgHom, assoc_map_comulAlgHom_map, map_id_comulAlgHom_map,
        Coalgebra.coassoc_apply])
    (by
      classical
      refine algHom_ext fun i => AlgHom.ext fun a => ?_
      change Algebra.TensorProduct.map (counitAlgHom R A) (AlgHom.id R (⨂[R] i, A i))
          (comulAlgHom R A (singleAlgHom (R := R) (A := A) i a)) =
        (1 : R) ⊗ₜ[R] singleAlgHom (R := R) (A := A) i a
      rw [comulAlgHom_singleAlgHom, map_counitAlgHom_id_map, Coalgebra.rTensor_counit_comul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply])
    (by
      classical
      refine algHom_ext fun i => AlgHom.ext fun a => ?_
      change Algebra.TensorProduct.map (AlgHom.id R (⨂[R] i, A i)) (counitAlgHom R A)
          (comulAlgHom R A (singleAlgHom (R := R) (A := A) i a)) =
        singleAlgHom (R := R) (A := A) i a ⊗ₜ[R] (1 : R)
      rw [comulAlgHom_singleAlgHom, map_id_counitAlgHom_map, Coalgebra.lTensor_counit_comul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply])

theorem comulAlgHom_eq : Bialgebra.comulAlgHom R (⨂[R] i, A i) = comulAlgHom R A :=
  AlgHom.ext fun _ => rfl

theorem counitAlgHom_eq : Bialgebra.counitAlgHom R (⨂[R] i, A i) = counitAlgHom R A :=
  AlgHom.ext fun _ => rfl

/-- The comultiplication on the `i`th slot: `Δ(ιᵢ a) = (ιᵢ ⊗ ιᵢ)(Δ a)`. -/
theorem comul_singleAlgHom [DecidableEq ι] (i : ι) (a : A i) :
    Coalgebra.comul (R := R) (singleAlgHom (R := R) (A := A) i a) =
      Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
        (singleAlgHom (R := R) (A := A) i) (Coalgebra.comul (R := R) a) :=
  comulAlgHom_singleAlgHom i a

/-- The counit on the `i`th slot: `ε(ιᵢ a) = ε(a)`. -/
theorem counit_singleAlgHom [DecidableEq ι] (i : ι) (a : A i) :
    Coalgebra.counit (R := R) (singleAlgHom (R := R) (A := A) i a) =
      Coalgebra.counit (R := R) a :=
  counitAlgHom_singleAlgHom i a

/-- The comultiplication of a pure tensor: `Δ(⊗ᵢ aᵢ) = ∏ᵢ (ιᵢ ⊗ ιᵢ)(Δ aᵢ)`. -/
theorem comul_tprod [DecidableEq ι] (x : ∀ i, A i) :
    Coalgebra.comul (R := R) (tprod R x) =
      ∏ i, Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
        (singleAlgHom (R := R) (A := A) i) (Coalgebra.comul (R := R) (x i)) := by
  change comulAlgHom R A (tprod R x) = _
  rw [tprod_eq_prod_singleAlgHom, map_prod]
  exact Finset.prod_congr rfl fun i _ => comulAlgHom_singleAlgHom i (x i)

/-- The counit of a pure tensor: `ε(⊗ᵢ aᵢ) = ∏ᵢ ε(aᵢ)`. -/
theorem counit_tprod (x : ∀ i, A i) :
    Coalgebra.counit (R := R) (tprod R x) = ∏ i, Coalgebra.counit (R := R) (x i) := by
  change counitAlgHom R A (tprod R x) = _
  rw [counitAlgHom, tensorLift_tprod]
  rfl

end Bialgebra

/-! ### The Hopf algebra structure -/

section HopfAlgebra

variable (R : Type*) {ι : Type*} (A : ι → Type*) [CommSemiring R] [Fintype ι]
  [∀ i, CommSemiring (A i)] [∀ i, HopfAlgebra R (A i)]

/-- The antipode of `⨂ᵢ Aᵢ` as an algebra map, `⊗ᵢ aᵢ ↦ ⊗ᵢ S(aᵢ)`: the algebra map with
`S ∘ ιᵢ = ιᵢ ∘ S` for the slot inclusions `ιᵢ`. -/
noncomputable def antipodeAlgHom : (⨂[R] i, A i) →ₐ[R] ⨂[R] i, A i :=
  letI := Classical.decEq ι
  tensorLift fun i =>
    (singleAlgHom (R := R) (A := A) i).comp (HopfAlgebra.antipodeAlgHom R (A i))

variable {R A}

/-- On the `i`th slot the antipode is `S ∘ ιᵢ = ιᵢ ∘ S`. -/
theorem antipodeAlgHom_comp_singleAlgHom [DecidableEq ι] (i : ι) :
    (antipodeAlgHom R A).comp (singleAlgHom (R := R) (A := A) i) =
      (singleAlgHom (R := R) (A := A) i).comp (HopfAlgebra.antipodeAlgHom R (A i)) := by
  obtain rfl : ‹DecidableEq ι› = Classical.decEq ι := Subsingleton.elim _ _
  let _ : DecidableEq ι := Classical.decEq ι
  exact tensorLift_comp_singleAlgHom _ i

theorem antipodeAlgHom_singleAlgHom [DecidableEq ι] (i : ι) (a : A i) :
    antipodeAlgHom R A (singleAlgHom (R := R) (A := A) i a) =
      singleAlgHom (R := R) (A := A) i (HopfAlgebra.antipode R a) :=
  DFunLike.congr_fun (antipodeAlgHom_comp_singleAlgHom i) a

private theorem lift_antipodeAlgHom_id_map [DecidableEq ι] (i : ι) (x : A i ⊗[R] A i) :
    Algebra.TensorProduct.lift (antipodeAlgHom R A) (AlgHom.id R (⨂[R] i, A i))
        (fun _ _ => Commute.all _ _)
        (Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
          (singleAlgHom (R := R) (A := A) i) x) =
      singleAlgHom (R := R) (A := A) i
        (LinearMap.mul' R (A i) ((HopfAlgebra.antipode R (A := A i)).rTensor (A i) x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul b c =>
    simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
      antipodeAlgHom_singleAlgHom, LinearMap.rTensor_tmul, LinearMap.mul'_apply, map_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem lift_id_antipodeAlgHom_map [DecidableEq ι] (i : ι) (x : A i ⊗[R] A i) :
    Algebra.TensorProduct.lift (AlgHom.id R (⨂[R] i, A i)) (antipodeAlgHom R A)
        (fun _ _ => Commute.all _ _)
        (Algebra.TensorProduct.map (singleAlgHom (R := R) (A := A) i)
          (singleAlgHom (R := R) (A := A) i) x) =
      singleAlgHom (R := R) (A := A) i
        (LinearMap.mul' R (A i) ((HopfAlgebra.antipode R (A := A i)).lTensor (A i) x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul b c =>
    simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.id_apply,
      antipodeAlgHom_singleAlgHom, LinearMap.lTensor_tmul, LinearMap.mul'_apply, map_mul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The Hopf algebra structure on a finite tensor product `⨂ᵢ Aᵢ` of commutative Hopf algebras,
with antipode `antipodeAlgHom`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (⨂[R] i, A i) :=
  HopfAlgebra.ofAlgHom (antipodeAlgHom R A)
    (by
      classical
      refine algHom_ext fun i => AlgHom.ext fun a => ?_
      change Algebra.TensorProduct.lift (antipodeAlgHom R A) (AlgHom.id R (⨂[R] i, A i))
          (fun _ _ => Commute.all _ _) (comulAlgHom R A (singleAlgHom (R := R) (A := A) i a)) =
        algebraMap R (⨂[R] i, A i) (counitAlgHom R A (singleAlgHom (R := R) (A := A) i a))
      rw [comulAlgHom_singleAlgHom, lift_antipodeAlgHom_id_map,
        HopfAlgebra.mul_antipode_rTensor_comul_apply, AlgHom.commutes, counitAlgHom_singleAlgHom])
    (by
      classical
      refine algHom_ext fun i => AlgHom.ext fun a => ?_
      change Algebra.TensorProduct.lift (AlgHom.id R (⨂[R] i, A i)) (antipodeAlgHom R A)
          (fun _ _ => Commute.all _ _) (comulAlgHom R A (singleAlgHom (R := R) (A := A) i a)) =
        algebraMap R (⨂[R] i, A i) (counitAlgHom R A (singleAlgHom (R := R) (A := A) i a))
      rw [comulAlgHom_singleAlgHom, lift_id_antipodeAlgHom_map,
        HopfAlgebra.mul_antipode_lTensor_comul_apply, AlgHom.commutes, counitAlgHom_singleAlgHom])

theorem antipodeAlgHom_eq : HopfAlgebra.antipodeAlgHom R (⨂[R] i, A i) = antipodeAlgHom R A :=
  AlgHom.ext fun _ => rfl

/-- The antipode on the `i`th slot: `S(ιᵢ a) = ιᵢ(S a)`. -/
theorem antipode_singleAlgHom [DecidableEq ι] (i : ι) (a : A i) :
    HopfAlgebra.antipode R (singleAlgHom (R := R) (A := A) i a) =
      singleAlgHom (R := R) (A := A) i (HopfAlgebra.antipode R a) :=
  antipodeAlgHom_singleAlgHom i a

end HopfAlgebra

end PiTensorCoalgebra

end ExoticS4
