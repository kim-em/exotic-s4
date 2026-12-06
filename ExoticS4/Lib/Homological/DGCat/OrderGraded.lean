module

public import ExoticS4.Lib.Homological.RelativeBound

/-!
# Order-graded algebras as bigraded dg categories

For the scalar rings of the arc calculation, order `n` gives bidegree `(-2n, 2n)`
(X l.3876–3882, 6042–6052, 6066–6074). The same convention covers negative orders after
homogeneous localization. The homological degree is even on every nonzero piece.
-/

@[expose] public noncomputable section

namespace ExoticS4

open TensorProduct

variable {k A : Type} [CommRing k] [Ring A] [Algebra k A]

namespace GComplex

/-- The order submodule in bidegree `(h,q)`, zero off the even diagonal. -/
def orderDeg (grade : ℤ → Submodule k A) (h q : ℤ) : Submodule k A :=
  if h = -2 * (q / 2) ∧ q = 2 * (q / 2) then grade (q / 2) else ⊥

private theorem orderDeg_order (grade : ℤ → Submodule k A) (n : ℤ) :
    orderDeg grade (-2 * n) (2 * n) = grade n := by
  simp [orderDeg, show (2 * n) / 2 = n by omega]

/-- The embedding of orders into bidegrees preserves the internal direct sum. -/
theorem orderDeg_isInternal (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) :
    DirectSum.IsInternal (fun p : ℤ × ℤ => orderDeg grade p.1 p.2) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [← iSupIndep_ne_bot]
    let pieces := {p : ℤ × ℤ // orderDeg grade p.1 p.2 ≠ ⊥}
    have supported (p : pieces) : p.val.1 = -2 * (p.val.2 / 2) ∧
        p.val.2 = 2 * (p.val.2 / 2) := by
      by_contra hp
      exact p.property (ite_eq_right hp)
    change iSupIndep (fun p : pieces => orderDeg grade p.val.1 p.val.2)
    simp only [orderDeg, ite_eq_left (supported _)]
    apply internal.submodule_iSupIndep.comp (f := fun (p : pieces) => p.val.2 / 2)
    intro p r eq
    have hp := supported p
    have hr := supported r
    change p.val.2 / 2 = r.val.2 / 2 at eq
    exact Subtype.ext (Prod.ext (by omega) (by omega))
  · apply top_unique
    rw [← internal.submodule_iSup_eq_top]
    refine iSup_le fun n => ?_
    rw [← orderDeg_order grade n]
    exact le_iSup (fun p : ℤ × ℤ => orderDeg grade p.1 p.2) (-2 * n, 2 * n)

/-- A zero-differential complex with the order grading placed in `(-2n, 2n)`
(X l.3876–3882, 6042–6052, 6066–6074). -/
@[reducible] def ofOrderGrading (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) : GComplex k where
  V := A
  deg := orderDeg grade
  d := 0
  sgn := LinearMap.id
  isInternal := orderDeg_isInternal grade internal
  d_sq := by simp
  d_deg := fun _ _ _ _ => zero_mem _
  sgn_deg := by
    intro h q x hx
    change x = (Int.negOnePow h : ℤ) • x
    by_cases hp : h = -2 * (q / 2) ∧ q = 2 * (q / 2)
    · rw [show h = 2 * (-(q / 2)) by omega, Int.negOnePow_two_mul, Units.val_one, one_zsmul]
    · have hz : x = 0 := by
        change x ∈ orderDeg grade h q at hx
        rwa [orderDeg, ite_eq_right hp, Submodule.mem_bot] at hx
      simp [hz]

theorem ofOrderGrading_deg (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) (n : ℤ) :
    (ofOrderGrading grade internal).deg (-2 * n) (2 * n) = grade n :=
  orderDeg_order grade n

/-- Every nonzero bidegree in the coefficient complex has diagonal degree
zero (X l.6072–6074). -/
theorem ofOrderGrading_deg_eq_bot (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) {h q : ℤ} (hne : h + q ≠ 0) :
    (ofOrderGrading grade internal).deg h q = ⊥ := by
  exact ite_eq_right (fun hq => hne (by omega))

/-- Cohomology of an order-graded scalar ring has diagonal lower bound zero
(X l.6090–6093). -/
theorem ofOrderGrading_cohGE (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) : (ofOrderGrading grade internal).CohGE 0 := by
  let C := ofOrderGrading grade internal
  intro m hm
  apply bot_unique
  refine iSup_le fun h => ?_
  intro ξ hξ
  obtain ⟨x, hx, hdeg, rfl⟩ := exists_cls_of_mem_Hdeg C hξ
  rw [ofOrderGrading_deg_eq_bot grade internal (by omega), Submodule.mem_bot] at hdeg
  exact (Submodule.mem_bot k).mpr ((C.cls_eq_zero_iff_exists x hx).2 ⟨0, hdeg.symm⟩)

/-- The map taking a coefficient in a zero-differential order-graded complex
to its cohomology class (X l.6426–6432, 6447–6451). -/
def ofOrderGrading_class (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) : A →ₗ[k] (ofOrderGrading grade internal).H :=
  (Submodule.mkQ _).comp ((LinearMap.id : A →ₗ[k] A).codRestrict _ (fun _ => rfl))

theorem ofOrderGrading_class_injective (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) :
    Function.Injective (ofOrderGrading_class grade internal) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨y, hy⟩ := ((ofOrderGrading grade internal).cls_eq_zero_iff_exists x rfl).1 hx
  exact hy.symm

theorem ofOrderGrading_class_mem (grade : ℤ → Submodule k A)
    (internal : DirectSum.IsInternal grade) (x : A) :
    ofOrderGrading_class grade internal x ∈ (ofOrderGrading grade internal).Hδ 0 := by
  let C := ofOrderGrading grade internal
  apply C.mem_of_deg_le ((C.Hδ 0).comap (ofOrderGrading_class grade internal)) _ x
  intro h q y hy
  by_cases hq : h + q = 0
  · exact Hdeg_le_Hδ C hq (cls_mem_Hdeg C rfl hy)
  · rw [ofOrderGrading_deg_eq_bot grade internal hq, Submodule.mem_bot] at hy
    rw [hy]
    exact zero_mem _

end GComplex

namespace DGCat

variable (grade : ℤ → Submodule k A) [GradedAlgebra grade]

/-- The complex underlying the dg algebra of an order-graded algebra. -/
abbrev orderComplex : GComplex k :=
  GComplex.ofOrderGrading grade (DirectSum.Decomposition.isInternal grade)

/-- Multiplication of the order-graded algebra as a bigraded chain map. -/
def orderComp : GComplex.Hom
    ((orderComplex grade).tensor (orderComplex grade)) (orderComplex grade) where
  f := LinearMap.mul' k A
  comm := by
    refine TensorProduct.ext' fun (x y : A) => ?_
    change LinearMap.mul' k A ((0 : A →ₗ[k] A) x ⊗ₜ[k] y +
        (LinearMap.id : A →ₗ[k] A) x ⊗ₜ[k] (0 : A →ₗ[k] A) y) =
      (0 : A →ₗ[k] A) (LinearMap.mul' k A (x ⊗ₜ[k] y))
    simp
  deg_le := fun h q _ hz => by
    refine GComplex.tensorDeg_le (orderComplex grade) (orderComplex grade)
      (S := ((orderComplex grade).deg h q).comap (LinearMap.mul' k A))
      (fun a b (x y : A) hx hy => ?_) hz
    change LinearMap.mul' k A (x ⊗ₜ[k] y) ∈ GComplex.orderDeg grade h q
    rw [LinearMap.mul'_apply]
    change x ∈ GComplex.orderDeg grade a b at hx
    change y ∈ GComplex.orderDeg grade (h - a) (q - b) at hy
    unfold GComplex.orderDeg at hx hy
    split at hx
    · rename_i hp
      split at hy
      · rename_i hr
        let n := b / 2 + (q - b) / 2
        rw [show h = -2 * n by dsimp [n]; omega, show q = 2 * n by dsimp [n]; omega,
          GComplex.orderDeg_order]
        exact SetLike.mul_mem_graded hx hy
      · rw [(Submodule.mem_bot k).mp hy, mul_zero]
        exact zero_mem _
    · rw [(Submodule.mem_bot k).mp hx, zero_mul]
      exact zero_mem _

/-- The one-object dg category of an order-graded algebra with multiplication as
composition and the unit in `(0,0)` (X l.5850–5855, 6066–6081, 6424–6428). -/
@[reducible] def ofOrderGradedAlgebra : DGCat k where
  Obj := Unit
  Hom _ _ := orderComplex grade
  comp _ _ _ := orderComp grade
  id _ := (1 : A)
  id_deg := fun _ => by
    change (1 : A) ∈ GComplex.orderDeg grade (-2 * 0) (2 * 0)
    rw [GComplex.orderDeg_order]
    exact SetLike.one_mem_graded grade
  id_closed _ := rfl
  id_comp _ _ (x : A) := by
    change LinearMap.mul' k A ((1 : A) ⊗ₜ[k] x) = x
    simp
  comp_id _ _ (x : A) := by
    change LinearMap.mul' k A (x ⊗ₜ[k] (1 : A)) = x
    simp
  assoc _ _ _ _ (x y z : A) := by
    change LinearMap.mul' k A (LinearMap.mul' k A (z ⊗ₜ[k] y) ⊗ₜ[k] x) =
      LinearMap.mul' k A (z ⊗ₜ[k] LinearMap.mul' k A (y ⊗ₜ[k] x))
    simp [mul_assoc]

theorem ofOrderGradedAlgebra_deg (n : ℤ) :
    ((ofOrderGradedAlgebra grade).Hom () ()).deg (-2 * n) (2 * n) = grade n :=
  GComplex.ofOrderGrading_deg grade (DirectSum.Decomposition.isInternal grade) n

variable {B : Type} [Ring B] [Algebra k B]
  (gradeB : ℤ → Submodule k B) [GradedAlgebra gradeB]

/-- A graded algebra map induces a dg functor for the same order convention. -/
def ofOrderGradedAlgHom (f : A →ₐ[k] B)
    (hf : ∀ n, grade n ≤ (gradeB n).comap f.toLinearMap) :
    DGFunctor (ofOrderGradedAlgebra grade) (ofOrderGradedAlgebra gradeB) where
  obj _ := ()
  map _ _ :=
    { f := f.toLinearMap
      comm := by simp [orderComplex, GComplex.ofOrderGrading]
      deg_le h q := by
        change GComplex.orderDeg grade h q ≤ (GComplex.orderDeg gradeB h q).comap f.toLinearMap
        unfold GComplex.orderDeg
        split
        · exact hf _
        · exact bot_le }
  map_id _ := map_one f
  map_comp _ _ _ x y := map_mul f y x

end DGCat

end ExoticS4
