module

public import ExoticS4.Lib.Gl2.Tangle.MatchingLee
public import ExoticS4.Lib.Gl2.Tangle.MatchingSplit
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Generated closed-web states at the Lee parameter

For the unfiltered evaluation of F l.1294–1303 the labels are generated over
the coefficient ring of the theory. The ring containing the pigments can be
a proper extension. A colour matrix acts on labels by row multiplication.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Pigments

open Equiv

variable {R k E : Type} [CommRing R] [CommRing k] [Algebra k R]
  [Invertible (2 : R)] [Fintype E] (P : Pigments R)

/-- At the Lee parameter the generated state module of a closed resolution
is the span over the ground ring of its squarefree dotted cups (F l.1217–1232, 1303). -/
theorem homSub_eq_leeSpan (h : P.teeVal = 1) (π : Perm E) :
    P.homSub k π = Submodule.span k (Set.range (P.dotted π)) := by
  have ht : (P.tee : ColFun E R) = 1 := funext fun _ => h
  exact le_antisymm (by
    rw [P.homSub_eq_span, dottedSpan, Submodule.span_le]
    rintro _ ⟨⟨j, S⟩, rfl⟩
    simpa only [ht, one_pow, one_mul] using
      (Submodule.subset_span (R := k) (Set.mem_range_self S) :
        P.dotted π S ∈ Submodule.span k (Set.range (P.dotted π)))) (Submodule.span_le.mpr
      (Set.range_subset_iff.mpr (P.dotted_mem k π)))

/-- Forget the quantum degree of a generated state while keeping its coefficients
over the ground ring (F l.1302–1303). -/
theorem closedDegree_le_homSub (π : Perm E) (q : ℤ) :
    P.closedDegree (k := k) π q ≤ P.homSub k π := by
  unfold closedDegree
  exact iSup_le fun n => by
    split
    · exact (P.gradedHom_le_dottedSpanDeg π n).trans (P.dottedSpanDeg_le_homSub π n)
    · exact bot_le

variable (h : P.teeVal = 1) (inj : Function.Injective (algebraMap k R))

include inj in
open Classical in
/-- The dotted cups are independent over the ground ring inside the pigment
extension. This includes Lee specializations where the parameter is algebraic. -/
theorem linearIndependent_dotted (π : Perm E) : LinearIndependent k (P.dotted π) :=
  Fintype.linearIndependent_iff.mpr fun c hc i => inj <|
    (congrFun (P.dotted_injective π (fun S => algebraMap k R (c S))
      (by simpa only [IsScalarTower.algebraMap_smul R] using hc)) i).trans (map_zero _).symm

/-- One Lee basis vector per subset of the closed circles (F l.1206–1232, 1303). -/
def leeBasis (π : Perm E) :
    Module.Basis (Finset (Quotient (Perm.SameCycle.setoid π))) k (P.homSub k π) :=
  (Module.Basis.span (P.linearIndependent_dotted inj π)).map
    (LinearEquiv.ofEq _ _ (P.homSub_eq_leeSpan h π).symm)

@[simp] theorem leeBasis_apply (π : Perm E) (S : Finset (Quotient (Perm.SameCycle.setoid π))) :
    (P.leeBasis h inj π S : ColFun E R) = P.dotted π S := by
  simp [leeBasis, Module.Basis.span_apply]

/-- The generated empty state space is the ground line, including for a proper
pigment extension (Ren–Willis Proposition 2.8(1), HTML l.406–410). -/
def leeVacuumLine : P.homSub k (1 : Perm Empty) ≃ₗ[k] k :=
  (P.leeBasis h inj _).repr.trans (Finsupp.uniqueLinearEquiv k k ∅)

/-- The undotted vacuum represents one in the nullary split (F l.1294–1303). -/
@[simp] theorem leeVacuumLine_empty :
    P.leeVacuumLine h inj (P.leeBasis h inj (1 : Perm Empty) ∅) = 1 := by
  simp [leeVacuumLine, Finsupp.uniqueLinearEquiv]

open scoped TensorProduct

/-- The Lee split on two closed resolutions is the tensor product over the
ground ring. Each summand records its own set of dotted circles (F l.1348–1352). -/
def leeSplit {F : Type} [Fintype F] (π : Perm E) (ρ : Perm F) :
    (P.homSub k π ⊗[k] P.homSub k ρ) ≃ₗ[k] P.homSub k (Perm.sumCongr π ρ) :=
  ((P.leeBasis h inj π).tensorProduct (P.leeBasis h inj ρ)).equiv
    (P.leeBasis h inj _) (splitDotSets π ρ).symm

/-- On the actual normalized cup states, this tensor comparison multiplies
the two coefficients at the restricted colourings (F l.1217–1232, 1348–1352). -/
theorem leeSplit_basis_apply {F : Type} [Fintype F] (π : Perm E) (ρ : Perm F)
    (U : Finset (Quotient (Perm.SameCycle.setoid π)))
    (V : Finset (Quotient (Perm.SameCycle.setoid ρ))) (σ : E ⊕ F → Bool) :
    (P.leeSplit h inj π ρ (P.leeBasis h inj π U ⊗ₜ[k] P.leeBasis h inj ρ V)).val σ =
      P.dotted π U (σ ∘ Sum.inl) * P.dotted ρ V (σ ∘ Sum.inr) := by
  have hs : (splitDotSets π ρ).symm (U, V) =
      (Perm.sameCycleQuotientSumCongrEquiv π ρ).symm.finsetCongr (U.disjSum V) := rfl
  simpa only [leeSplit, ← Module.Basis.tensorProduct_apply, Module.Basis.equiv_apply, hs,
    leeBasis_apply] using P.dotted_sumCongr π ρ U V σ

/-- The split map multiplies state functions on every pair of input labels,
including sums of dotted states (F l.1294–1303, 1348–1352). -/
theorem leeSplit_tmul {F : Type} [Fintype F] (π : Perm E) (ρ : Perm F)
    (x : P.homSub k π) (y : P.homSub k ρ) (σ : E ⊕ F → Bool) :
    (P.leeSplit h inj π ρ (x ⊗ₜ[k] y)).val σ = x.val (σ ∘ Sum.inl) * y.val (σ ∘ Sum.inr) := by
  let coord {I : Type} [Fintype I] (a : Perm I) (s : I → Bool) :
      P.homSub k a →ₗ[k] R := (LinearMap.proj s).comp (P.homSub k a).subtype
  let pair := (LinearMap.mul k R).compl₁₂ (coord π (σ ∘ Sum.inl)) (coord ρ (σ ∘ Sum.inr))
  have he : (coord _ σ).comp (P.leeSplit h inj π ρ).toLinearMap = TensorProduct.lift pair :=
    ((P.leeBasis h inj π).tensorProduct (P.leeBasis h inj ρ)).ext fun ⟨U, V⟩ => by
      simpa only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply,
        TensorProduct.lift.tmul, coord, pair, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
        LinearMap.proj_apply, Submodule.subtype_apply, leeBasis_apply,
        LinearEquiv.coe_toLinearMap] using
          P.leeSplit_basis_apply h inj π ρ U V σ
  exact (LinearMap.congr_fun he (x ⊗ₜ[k] y)).trans (TensorProduct.lift.tmul _ _)

end ExoticS4.Gl2.Pigments

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} (h : P.teeVal = 1)

include h in
/-- Any generated closed foam acts on the Lee labels over the ground ring,
even when its matrix coefficients require a pigment extension (F l.1272–1276, 1303). -/
theorem IsFoam.leeStates {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {W : Web Empty E} {V : Web Empty F} {d : ℤ} {M : Matrix (E → Bool) (F → Bool) R}
    (foam : IsFoam P k W V d M) :
    (P.homSub k W.next).map (stateAction (k := k) M) ≤ P.homSub k V.next := by
  rw [Submodule.map_le_iff_le_comap, P.homSub_eq_leeSpan h, Submodule.span_le]
  exact Set.range_subset_iff.mpr fun S => P.closedDegree_le_homSub V.next _
    (foam.closedStates _ ⟨_, P.gradedHom_le_closedDegree W.next _
      (P.dotted_mem_gradedHom W.next S), rfl⟩)

omit [Invertible (2 : R)] in
/-- A disjoint pair of closed matrices acts independently on the factors of
the split state. This is the naturality square on each pair of resolutions
before inserting the complex signs (F l.1272–1283, 1348–1352). -/
theorem stateAction_tmul {E F U V : Type} [Fintype E] [DecidableEq E] [Fintype F]
    [DecidableEq F] (f : Matrix (E → Bool) (U → Bool) R) (g : Matrix (F → Bool) (V → Bool) R)
    (x : ColFun E R) (y : ColFun F R) (σ : U ⊕ V → Bool) :
    stateAction (k := k) (Web.tmul f g) (fun s => x (s ∘ Sum.inl) * y (s ∘ Sum.inr)) σ =
      stateAction (k := k) f x (σ ∘ Sum.inl) * stateAction (k := k) g y (σ ∘ Sum.inr) := by
  change (∑ s : E ⊕ F → Bool, _ * Web.tmul f g s σ) = (∑ a, _ * _) * (∑ b, _ * _)
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← (Equiv.sumArrowEquivProdArrow E F Bool).sum_comp]
  exact Finset.sum_congr rfl fun s _ => mul_mul_mul_comm (x (s ∘ Sum.inl)) (y (s ∘ Sum.inr))
    (f (s ∘ Sum.inl) (σ ∘ Sum.inl)) (g (s ∘ Sum.inr) (σ ∘ Sum.inr))

namespace FoamCat

/-- Read each closed foam by its signed action on generated Lee states.
The quantum shift disappears from the object (F l.1196–1200, 1272–1283). -/
def leeStates : FoamCat P k Empty ⥤ ModuleCat k where
  obj X := ModuleCat.of k (P.homSub k X.web.next)
  map f := ModuleCat.ofHom ((stateAction (k := k) f.val).restrict
    (Submodule.map_le_iff_le_comap.mp (f.property.leeStates h)))
  map_id X := by
    ext x σ
    obtain ⟨g, _, hg⟩ := P.mem_homSub.mp x.property
    change Matrix.vecMul x.val X.web.proj σ = x.val σ
    rw [← hg, Web.proj, Matrix.vecMul_diagonal]
    simp only [Pi.mul_apply]
    linear_combination g σ * chi_mul_lam_closed P X.web σ
  map_comp f g := by
    ext x σ
    exact congrFun (Matrix.vecMul_vecMul x.val f.val g.val).symm σ

instance : (leeStates (k := k) h).Additive where
  map_add := fun {_ _} f g => ModuleCat.hom_ext <| LinearMap.ext fun x =>
    Subtype.ext (Matrix.vecMul_add f.val g.val x.val)

end FoamCat

end ExoticS4.Gl2.Tangle
