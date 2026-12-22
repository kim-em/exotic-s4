/-
The colored idempotent decomposition of a tensor power of the Lee fiber `k[X]/(X² − 1)`.

Paper F, Lemma 2.2 (F l.1229-1232), computes the Hom module between matching generators with
`c(a,b)` closed circles in the closure as `(A[X]/(X² − T))^{⊗ c(a,b)}`. At the Lee
specialization `T = 1`, after forgetting the quantum grading, F l.1263-1270 says: "split each arc
by the idempotents `(1 ± X)/2`. A matching summand fixes its endpoint colors. Closing two
summands gives zero if their colors disagree and a line otherwise."

This file treats the algebraic part of that statement. For a commutative ring `k` with
`Invertible (2 : k)` and a finite set `ι` of closure circles, the `ι`-fold tensor power
`⨂[k] i : ι, KhFrob k 1` is a commutative `k`-algebra. For each coloring
`color : ι → Bool` there is a complete orthogonal idempotent

  `colorIdem color = ⨂ₜ[k] i, (if color i then e₊ else e₋)`.

These idempotents are the `color`-indexed members of a `k`-basis `colorBasis`, they sum to one,
they are orthogonal, and they give a `k`-algebra isomorphism

  `leeTensorEquivPi : (⨂[k] i : ι, KhFrob k 1) ≃ₐ[k] ((ι → Bool) → k)`

onto the product of one copy of `k` for each coloring, sending `colorIdem color` to the
standard basis vector `Pi.single color 1`. The coordinate projection is the tensor product
of the two Lee evaluations `evPlus` and `evMinus`, which sends `colorIdem color` to `1` at
that color and `0` elsewhere. In particular the tensor power is semisimple when `k` is
semisimple.

The identification of these color idempotents with colored matching summands and the
module-level Hom-space statement remain in the arc algebra model; this file supplies the
algebra of the tensor power that they use.

This is item 5 of `blueprint/notes-F-companion.md` (§F), the tensor-power part.
-/
module

public import ExoticS4.Lib.Algebra.FrobeniusKhovanovAlgebra
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Idempotents

/-!
# Colored idempotents of a tensor power of the Lee fiber

For `k` with `2` invertible and `ι` finite, the `ι`-fold tensor power of
`KhFrob k 1 ≅ k[X]/(X² − 1)` decomposes along the `2^|ι|` color idempotents
`⨂ₜ i, e_{color i}`, giving a `k`-algebra isomorphism with `(ι → Bool) → k`
(F l.1263-1270).

## Main declarations

* `leeTensorPower`: the tensor power `⨂[k] i : ι, KhFrob k 1`.
* `evPlus`, `evMinus`: the two Lee evaluations `KhFrob k 1 →ₐ[k] k`.
* `colorBasis`: the basis of color idempotents.
* `colorIdem`: the complete orthogonal idempotents indexed by `ι → Bool`.
* `leeTensorEquivPi`: the algebra isomorphism with the product of coordinate lines.
* `isSemisimpleRing_leeTensorPower`: semisimplicity over a semisimple `k`.
-/

@[expose] public noncomputable section

namespace ExoticS4.LeeTensorPower

open TensorProduct
open scoped TensorProduct

open ExoticS4.FrobeniusKhovanovAlgebra
open ExoticS4.FrobeniusKhovanovAlgebra.KhFrobEq
open Module

variable {k : Type*} [CommRing k] [Invertible (2 : k)]

/-- The `ι`-fold tensor power of the Lee fiber `KhFrob k 1` (F l.1229-1232, 1263-1270). -/
abbrev leeTensorPower (k : Type*) [CommRing k] (ι : Type*) : Type _ :=
  ⨂[k] _ : ι, KhFrob k 1

/-- Evaluation at the `+1` Lee root, `k[X]/(X²−1) → k` (F l.1263-1270). -/
def evPlus : KhFrob k 1 →ₐ[k] k :=
  (AlgHom.fst k k k).comp (khFrobLeeEquivProd k).toAlgHom

/-- Evaluation at the `-1` Lee root, `k[X]/(X²−1) → k` (F l.1263-1270). -/
def evMinus : KhFrob k 1 →ₐ[k] k :=
  (AlgHom.snd k k k).comp (khFrobLeeEquivProd k).toAlgHom

/-- The two Lee evaluations together are the Lee splitting `KhFrob k 1 ≃ₐ[k] k × k`
(F l.1263-1270). -/
theorem lee_splitting (x : KhFrob k 1) :
    khFrobLeeEquivProd k x = (evPlus x, evMinus x) := by
  rfl

/-- The inverse Lee splitting sends `(1,0)` to the positive idempotent (F l.1263-1264). -/
theorem leeEquivProd_symm_one_zero : (khFrobLeeEquivProd k).symm (1, 0) = leeIdemPos k := by
  rw [show khFrobLeeEquivProd k = rootEquivProd (h := (0 : k)) (t := 1)
    (unitOfInvertible (2 : k)) (by norm_num) (by norm_num) (by norm_num) from rfl]
  rw [rootEquivProd_symm_apply]
  simp [leeIdemPos_eq_karoubiIdem₁]

/-- The inverse Lee splitting sends `(0,1)` to the negative idempotent (F l.1263-1264). -/
theorem leeEquivProd_symm_zero_one : (khFrobLeeEquivProd k).symm (0, 1) = leeIdemNeg k := by
  rw [show khFrobLeeEquivProd k = rootEquivProd (h := (0 : k)) (t := 1)
    (unitOfInvertible (2 : k)) (by norm_num) (by norm_num) (by norm_num) from rfl]
  rw [rootEquivProd_symm_apply]
  simp [leeIdemNeg_eq_karoubiIdem₂]

/-- The positive Lee idempotent evaluates to `1` at `+1` and to `0` at `-1` (F l.1263-1264). -/
@[simp] theorem evPlus_leeIdemPos : evPlus (k := k) (leeIdemPos k) = 1 := by
  have h := rootEquivProd_apply (h := (0 : k)) (t := 1) (α := (1 : k)) (β := -1)
    (unitOfInvertible (2 : k)) (by norm_num) (by norm_num) (by norm_num) (leeIdemPos k)
  change (rootEquivProd (unitOfInvertible (2 : k)) (by norm_num) (by norm_num) (by norm_num)
    (leeIdemPos k)).1 = 1
  rw [h]
  simp [leeIdemPos]

/-- The negative Lee idempotent evaluates to `0` at `+1` and to `1` at `-1` (F l.1263-1264). -/
@[simp] theorem evPlus_leeIdemNeg : evPlus (k := k) (leeIdemNeg k) = 0 := by
  have h := rootEquivProd_apply (h := (0 : k)) (t := 1) (α := (1 : k)) (β := -1)
    (unitOfInvertible (2 : k)) (by norm_num) (by norm_num) (by norm_num) (leeIdemNeg k)
  change (rootEquivProd (unitOfInvertible (2 : k)) (by norm_num) (by norm_num) (by norm_num)
    (leeIdemNeg k)).1 = 0
  rw [h]
  simp [leeIdemNeg]

/-- The positive Lee idempotent evaluates to `0` at `-1` (F l.1263-1264). -/
@[simp] theorem evMinus_leeIdemPos : evMinus (k := k) (leeIdemPos k) = 0 := by
  have h := rootEquivProd_apply (h := (0 : k)) (t := 1) (α := (1 : k)) (β := -1)
    (unitOfInvertible (2 : k)) (by norm_num) (by norm_num) (by norm_num) (leeIdemPos k)
  change (rootEquivProd (unitOfInvertible (2 : k)) (by norm_num) (by norm_num) (by norm_num)
    (leeIdemPos k)).2 = 0
  rw [h]
  simp [leeIdemPos]

/-- The negative Lee idempotent evaluates to `1` at `-1` (F l.1263-1264). -/
@[simp] theorem evMinus_leeIdemNeg : evMinus (k := k) (leeIdemNeg k) = 1 := by
  have h := rootEquivProd_apply (h := (0 : k)) (t := 1) (α := (1 : k)) (β := -1)
    (unitOfInvertible (2 : k)) (by norm_num) (by norm_num) (by norm_num) (leeIdemNeg k)
  change (rootEquivProd (unitOfInvertible (2 : k)) (by norm_num) (by norm_num) (by norm_num)
    (leeIdemNeg k)).2 = 1
  rw [h]
  simp [leeIdemNeg]

/-- The two-element index of the Lee splitting, with `0` the positive line and `1` the
negative line (F l.1263-1264). -/
def boolFin : Bool ≃ Fin 2 where
  toFun b := bif b then 0 else 1
  invFun i := decide (i = 0)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The `k`-basis of the Lee fiber given by its two idempotents (F l.1263-1270). -/
def leeBasis : Basis Bool k (KhFrob k 1) :=
  (Basis.finTwoProd k).map (khFrobLeeEquivProd k).symm.toLinearEquiv |>.reindex boolFin.symm

/-- The Lee basis takes value `leeIdemPos` at `true` (F l.1263-1270). -/
@[simp] theorem leeBasis_true : leeBasis (k := k) true = leeIdemPos k := by
  rw [leeBasis, Basis.reindex_apply, Basis.map_apply]
  change (khFrobLeeEquivProd k).symm ((Basis.finTwoProd k) (boolFin true)) = _
  rw [show boolFin true = 0 from rfl, Basis.finTwoProd_zero, leeEquivProd_symm_one_zero]

/-- The Lee basis takes value `leeIdemNeg` at `false` (F l.1263-1270). -/
@[simp] theorem leeBasis_false : leeBasis (k := k) false = leeIdemNeg k := by
  rw [leeBasis, Basis.reindex_apply, Basis.map_apply]
  change (khFrobLeeEquivProd k).symm ((Basis.finTwoProd k) (boolFin false)) = _
  rw [show boolFin false = 1 from rfl, Basis.finTwoProd_one, leeEquivProd_symm_zero_one]

/-- The basis of the tensor power indexed by colorings (F l.1263-1270). -/
def colorBasis {ι : Type*} [Fintype ι] : Basis (ι → Bool) k (leeTensorPower k ι) :=
  Basis.piTensorProduct (fun _ : ι => leeBasis (k := k))

/-- The color idempotent `⨂ₜ i, e_{color i}` is the `color` basis vector
(F l.1263-1270). -/
def colorIdem {ι : Type*} (color : ι → Bool) : leeTensorPower k ι :=
  ⨂ₜ[k] i, if color i then leeIdemPos k else leeIdemNeg k

/-- The multilinear map that evaluates each tensor factor at the root selected by `color`
(F l.1263-1270). -/
def colorMultilinear {ι : Type*} [Fintype ι] (color : ι → Bool) :
    (ι → KhFrob k 1) →ₘₗ[k] k :=
  (MultilinearMap.mkPiAlgebra k ι k).compLinearMap
    (fun i => if color i then evPlus.toLinearMap else evMinus.toLinearMap)

@[simp] theorem colorMultilinear_apply {ι : Type*} [Fintype ι] (color : ι → Bool)
    (x : ι → KhFrob k 1) :
    colorMultilinear color x = ∏ i, (if color i then evPlus (x i) else evMinus (x i)) := by
  classical
  rw [colorMultilinear, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : color i <;> simp [h]

/-- The coordinate algebra map `⨂ᵢ KhFrob k 1 →ₐ[k] k` selecting the `color` root in every
factor (F l.1263-1270). -/
def colorEval {ι : Type*} [Fintype ι] (color : ι → Bool) : leeTensorPower k ι →ₐ[k] k :=
  PiTensorProduct.liftAlgHom (colorMultilinear color) (by
    classical
    rw [colorMultilinear_apply]
    simp) (by
    classical
    intro x y
    simp only [colorMultilinear_apply, Pi.mul_apply, map_mul]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : color i <;> simp [h])

@[simp] theorem colorEval_tprod {ι : Type*} [Fintype ι] (color : ι → Bool)
    (x : ι → KhFrob k 1) :
    colorEval color (⨂ₜ[k] i, x i) =
      ∏ i, (if color i then evPlus (x i) else evMinus (x i)) := by
  classical
  rw [colorEval, PiTensorProduct.liftAlgHom, AlgHom.ofLinearMap_apply,
    PiTensorProduct.lift.tprod, colorMultilinear_apply]

/-- The coordinate map sends the matching color idempotent to `1` and all other color
idempotents to `0` (F l.1263-1270). -/
@[simp] theorem colorEval_colorIdem {ι : Type*} [Fintype ι] (color color' : ι → Bool) :
    colorEval color (colorIdem (k := k) color') = if color = color' then 1 else 0 := by
  classical
  rw [colorIdem, colorEval_tprod]
  by_cases h : color = color'
  · subst h
    rw [ite_eq_left rfl, Finset.prod_eq_one]
    intro i _
    by_cases hi : color i <;> simp [hi]
  · rw [ite_eq_right h]
    have hex : ∃ i, color i ≠ color' i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    obtain ⟨i, hi⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    cases hci : color i <;> cases hci' : color' i <;>
      simp_all

/-- The color idempotents are the color basis (F l.1263-1270). -/
theorem colorBasis_colorIdem {ι : Type*} [Fintype ι] (color : ι → Bool) :
    colorBasis (k := k) color = colorIdem (k := k) color := by
  classical
  rw [colorBasis, Basis.piTensorProduct_apply]
  congr 1
  funext i
  cases hci : color i <;> simp [leeBasis_false, leeBasis_true]

/-- The color idempotents are complete: they sum to the identity of the tensor power
(F l.1263-1270). -/
theorem sum_colorIdem {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∑ color : ι → Bool, colorIdem (k := k) color = 1 := by
  classical
  have h : ∀ color : ι → Bool, colorIdem (k := k) color =
      ∏ i, (PiTensorProduct.singleAlgHom (A := fun _ : ι => KhFrob k 1) i
        (if color i then leeIdemPos k else leeIdemNeg k) : leeTensorPower k ι) := by
    intro color
    rw [colorIdem, ← Finset.univ_prod_mulSingle (fun i =>
      if color i then leeIdemPos k else leeIdemNeg k), PiTensorProduct.tprod_prod]
    apply Finset.prod_congr rfl
    intro i _
    rw [PiTensorProduct.singleAlgHom_apply]
    rfl
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (i : ι) (b : Bool) =>
    (PiTensorProduct.singleAlgHom i (if b then leeIdemPos k else leeIdemNeg k) :
      leeTensorPower k ι))]
  have h3 : ∀ i : ι, (∑ b : Bool, (PiTensorProduct.singleAlgHom
      (A := fun _ : ι => KhFrob k 1) i
      (if b then leeIdemPos k else leeIdemNeg k) : leeTensorPower k ι)) = 1 := by
    intro i
    rw [Fintype.sum_bool]
    change PiTensorProduct.singleAlgHom (A := fun _ : ι => KhFrob k 1) i (leeIdemPos k) +
      PiTensorProduct.singleAlgHom (A := fun _ : ι => KhFrob k 1) i (leeIdemNeg k) = 1
    rw [← map_add, leeIdemPos_add_neg, map_one]
  simp_rw [h3]
  exact Finset.prod_const_one

/-- The color idempotents are orthogonal for distinct colors (F l.1263-1270). -/
theorem colorIdem_mul_colorIdem {ι : Type*} [Fintype ι] (color color' : ι → Bool) :
    colorIdem (k := k) color * colorIdem (k := k) color' =
      if color = color' then colorIdem (k := k) color else 0 := by
  classical
  by_cases h : color = color'
  · cases h
    rw [ite_eq_left rfl]
    change (⨂ₜ[k] i, (if color i then leeIdemPos k else leeIdemNeg k)) *
      (⨂ₜ[k] i, (if color i then leeIdemPos k else leeIdemNeg k)) = _
    rw [PiTensorProduct.tprod_mul_tprod]
    congr 1
    funext i
    cases hci : color i <;> simp [hci, leeIdemNeg_mul_self, leeIdemPos_mul_self]
  · rw [ite_eq_right h]
    change (⨂ₜ[k] i, (if color i then leeIdemPos k else leeIdemNeg k)) *
      (⨂ₜ[k] i, (if color' i then leeIdemPos k else leeIdemNeg k)) = 0
    rw [PiTensorProduct.tprod_mul_tprod]
    change (⨂ₜ[k] i, (if color i then leeIdemPos k else leeIdemNeg k) *
      (if color' i then leeIdemPos k else leeIdemNeg k)) = 0
    obtain ⟨i, hi⟩ : ∃ i, color i ≠ color' i := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    apply (PiTensorProduct.tprod k).map_coord_zero i
    cases hci : color i <;> cases hci' : color' i <;>
      simp_all [leeIdemPos_mul_neg, leeIdemNeg_mul_pos]

/-- The complete orthogonal family of color idempotents (F l.1263-1270). -/
theorem completeOrthogonalIdempotents_colorIdem {ι : Type*} [Fintype ι] [DecidableEq ι] :
    CompleteOrthogonalIdempotents (colorIdem (k := k) (ι := ι)) := by
  classical
  refine ⟨⟨?_, ?_⟩, sum_colorIdem⟩
  · intro color
    have h := colorIdem_mul_colorIdem (k := k) color color
    rwa [ite_eq_left rfl] at h
  · intro color color' h
    have h' := colorIdem_mul_colorIdem (k := k) color color'
    rwa [ite_eq_right h] at h'

/-- The coordinate algebra map on the tensor power (F l.1263-1270). -/
def colorEvalPi {ι : Type*} [Fintype ι] : leeTensorPower k ι →ₐ[k] ((ι → Bool) → k) :=
  AlgHom.pi (fun color => colorEval color)

/-- The coordinate map sends the color basis vector to the corresponding standard basis
vector of the product (F l.1263-1270). -/
@[simp] theorem colorEvalPi_colorBasis {ι : Type*} [Fintype ι] (color : ι → Bool) :
    colorEvalPi (k := k) (colorBasis (k := k) color) = Pi.single color 1 := by
  classical
  rw [colorBasis_colorIdem]
  funext color'
  change colorEval color' (colorIdem (k := k) color) =
    (Pi.single color (1 : k) : (ι → Bool) → k) color'
  rw [colorEval_colorIdem]
  by_cases h : color' = color
  · subst h
    simp
  · rw [ite_eq_right h, Pi.single_apply, ite_eq_right h]

/-- The coordinate map is a linear equivalence: on the color basis it is the standard basis
of the product (F l.1263-1270). -/
theorem colorEvalPi_toLinearMap {ι : Type*} [Fintype ι] :
    (colorEvalPi (k := k) (ι := ι)).toLinearMap =
      (colorBasis (k := k)).equiv (Pi.basisFun k (ι → Bool)) (Equiv.refl _) := by
  classical
  apply Module.Basis.ext (colorBasis (k := k))
  intro color
  change colorEvalPi (k := k) (colorBasis (k := k) color) =
    (colorBasis (k := k)).equiv (Pi.basisFun k (ι → Bool)) (Equiv.refl _)
      (colorBasis (k := k) color)
  rw [colorEvalPi_colorBasis, Module.Basis.equiv_apply]
  exact (Pi.basisFun_apply k (ι → Bool) color).symm

/-- The coordinate map is bijective (F l.1263-1270). -/
theorem colorEvalPi_bijective {ι : Type*} [Fintype ι] :
    Function.Bijective (colorEvalPi (k := k) (ι := ι)) := by
  classical
  let e : leeTensorPower k ι ≃ₗ[k] ((ι → Bool) → k) :=
    (colorBasis (k := k)).equiv (Pi.basisFun k (ι → Bool)) (Equiv.refl _)
  have he : (colorEvalPi (k := k) (ι := ι) : leeTensorPower k ι → ((ι → Bool) → k)) = e := by
    exact congrArg (fun f : leeTensorPower k ι →ₗ[k] ((ι → Bool) → k) => (f : _ → _))
      (colorEvalPi_toLinearMap (k := k) (ι := ι))
  rw [he]
  exact e.bijective

/-- The `k`-algebra isomorphism from the tensor power of the Lee fiber to the product of the
coordinate lines indexed by colorings (F l.1263-1270). -/
def leeTensorEquivPi {ι : Type*} [Fintype ι] :
    leeTensorPower k ι ≃ₐ[k] ((ι → Bool) → k) :=
  AlgEquiv.ofBijective (colorEvalPi (k := k)) colorEvalPi_bijective

/-- `Finite`-index form of `leeTensorEquivPi` (F l.1263-1270). -/
def leeTensorEquivPiFinite {ι : Type*} [Finite ι] :
    leeTensorPower k ι ≃ₐ[k] ((ι → Bool) → k) :=
  letI : Fintype ι := Fintype.ofFinite ι
  leeTensorEquivPi (k := k)

@[simp] theorem leeTensorEquivPi_apply {ι : Type*} [Fintype ι]
    (x : leeTensorPower k ι) (color : ι → Bool) :
    leeTensorEquivPi (k := k) x color = colorEval color x := by
  rfl

@[simp] theorem leeTensorEquivPi_colorIdem {ι : Type*} [Fintype ι]
    (color : ι → Bool) :
    leeTensorEquivPi (k := k) (colorIdem (k := k) color) = Pi.single color 1 := by
  classical
  change colorEvalPi (k := k) (colorIdem (k := k) color) = _
  rw [← colorBasis_colorIdem, colorEvalPi_colorBasis]

/-- The Lee tensor power is semisimple when `k` is semisimple (F l.1263-1270). -/
instance isSemisimpleRing_leeTensorPower {ι : Type*} [Finite ι]
    [IsSemisimpleRing k] : IsSemisimpleRing (leeTensorPower k ι) := by
  have key : IsSemisimpleRing ((ι → Bool) → k) := inferInstance
  exact (RingEquiv.isSemisimpleRing_iff
    (leeTensorEquivPiFinite (k := k) (ι := ι)).toRingEquiv).mpr key

end ExoticS4.LeeTensorPower
