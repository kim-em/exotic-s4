import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.Modules.CoherentHartogs.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Restriction
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# The domain of a rational map at a valuation stalk

The local valuative extension is used before extending a differential form across higher
codimension in X 1258–1262.
-/

open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

namespace ExoticS4.Characters

universe u

/-- A rational map to a proper target is defined at a point whose source stalk is a valuation
ring (X 1258–1262). In particular, this handles codimension-one points of a smooth model. -/
theorem mem_domain_of_valuation_stalk {X Y S : Scheme.{u}}
    [X.Over S] [Y.Over S] [IsIntegral X] [IsProper (Y ↘ S)]
    (f : X ⤏ Y) [f.IsOver (X ↘ S) (Y ↘ S)] (x : X)
    (hx : ValuationRing (X.presheaf.stalk x)) : x ∈ f.domain := by
  obtain ⟨g, hg, rfl⟩ := f.exists_partialMap_over (X ↘ S) (Y ↘ S)
  have hφ : g.fromFunctionField ≫ Y ↘ S = X.fromSpecStalk _ ≫ X ↘ S := by
    rw [Scheme.PartialMap.fromFunctionField, Scheme.PartialMap.fromSpecStalkOfMem,
      Category.assoc, g.over (X ↘ S) (Y ↘ S), Scheme.Opens.fromSpecStalkOfMem_ι_assoc]
  let sq : ValuativeCommSq (Y ↘ S) :=
    { R := X.presheaf.stalk x
      K := X.functionField
      valuationRing := hx
      i₁ := g.fromFunctionField
      i₂ := X.fromSpecStalk x ≫ X ↘ S
      commSq := ⟨by
        rw [hφ, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc
          ((genericPoint_spec X).specializes (Set.mem_univ x))]
        rfl⟩ }
  obtain ⟨lift⟩ :=
    ((UniversallyClosed.eq_valuativeCriterion.le _ _ (Y ↘ S) inferInstance).1 sq).exists_lift
  let g' := Scheme.PartialMap.ofFromSpecStalk (X ↘ S) (Y ↘ S) lift.l lift.fac_right
  have hg' : x ∈ g'.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
  refine Scheme.RationalMap.mem_domain.mpr ⟨g', hg', ?_⟩
  apply Scheme.RationalMap.eq_of_fromFunctionField_eq
  rw [Scheme.RationalMap.fromFunctionField_toRationalMap,
    Scheme.RationalMap.fromFunctionField_toRationalMap]
  have hleft : Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      lift.l = g.fromFunctionField := lift.fac_left
  rw [← hleft, ← Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk
    (X ↘ S) (Y ↘ S) _ lift.fac_right]
  exact (g'.SpecMap_stalkSpecializes_fromSpecStalkOfMem hg').symm

/-- Regular top forms on the domain of a rational map into a proper target extend uniquely
across its indeterminacy locus on a smooth integral source (X 1258–1262). -/
theorem topForms_restrict_domain_bijective {k : Type u} [Field k]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsIntegral X] [IsLocallyNoetherian X] [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] (f : X ⤏ Y)
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))] :
    Function.Bijective ((differentialForms k (X ↘ Spec (.of k)) n).presheaf.map
      f.domain.leTop.op) := by
  let : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth n _
  let M := FiniteLocallyFreeSheaf.differentialForms k X n
  rw [← FiniteLocallyFreeSheaf.differentialForms_obj]
  change Function.Bijective (M.obj.presheaf.map f.domain.leTop.op)
  apply M.obj.presheaf_map_leTop_bijective_of_two_le_depth
  intro x hx
  have hfree := M.free_stalk x
  have hfinite := M.finite_stalk x
  have hnontrivial : Nontrivial (M.obj.presheaf.stalk x) :=
    Module.nontrivial_of_finrank_pos (R := X.presheaf.stalk x) (by
      rw [M.finrank_stalk, FiniteLocallyFreeSheaf.rank_differentialForms_apply k n n x,
        Nat.choose_self]
      decide)
  rw [Scheme.Modules.stalkDepth_def, IsLocalRing.depth_eq_depth_self_of_free]
  by_contra! h
  have hd : ringKrullDim (X.presheaf.stalk x) < 2 := by
    rw [← TauCeti.IsRegularLocalRing.depth_eq_ringKrullDim]
    exact WithBot.coe_lt_coe.mpr h
  exact hx (mem_domain_of_valuation_stalk (S := Spec (.of k)) f x
    (TauCeti.IsRegularLocalRing.valuationRing_of_ringKrullDim_le_one
      (Order.le_of_lt_succ hd)))

open Scheme.Modules

private noncomputable def formsOnOpenIso {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] (U : X.Opens) (n : ℕ) :
    (differentialForms k (X ↘ Spec (.of k)) n).restrict U.ι ≅
      differentialForms k (U.ι ≫ X ↘ Spec (.of k)) n := by
  let : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ X ↘ Spec (.of k)⟩
  let : U.ι.IsOver (Spec (.of k)) := ⟨rfl⟩
  exact ((restrictExteriorPowerIso U.ι n).symm.app (X.relativeDifferentials k)) ≪≫
    (SheafOfModules.exteriorPower U.toScheme.sheaf n).mapIso
      (relativeDifferentialsRestrictIso k U.ι)

/-- Pullback along the representative of a rational map on its domain gives a section that
extends uniquely as a regular top form on the source (X 1258–1262). -/
theorem existsUnique_regular_topForm_pullback {k : Type u} [Field k]
    {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [Y.IsSeparated]
    [IsIntegral X] [IsLocallyNoetherian X] [∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)]
    {n : ℕ} [SmoothOfRelativeDimension n (X ↘ Spec (.of k))]
    [IsProper (Y ↘ Spec (.of k))] (f : X ⤏ Y)
    [f.IsOver (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))]
    (ω : Γ(differentialForms k (Y ↘ Spec (.of k)) n, ⊤)) :
    let U := f.domain
    let M := differentialForms k (X ↘ Spec (.of k)) n
    letI : U.toScheme.Over (Spec (.of k)) := ⟨U.ι ≫ X ↘ Spec (.of k)⟩
    letI : f.toPartialMap.hom.IsOver (Spec (.of k)) :=
      ⟨f.toPartialMap.over (X ↘ Spec (.of k)) (Y ↘ Spec (.of k))⟩
    ∃! η : Γ(M, ⊤), M.presheaf.map U.leTop.op η =
      (M.restrictAppTopIso U).hom ((formsOnOpenIso U n).inv.app ⊤
        (differentialFormsPullback k f.toPartialMap.hom n ω)) := by
  exact (topForms_restrict_domain_bijective f).existsUnique _

end ExoticS4.Characters
