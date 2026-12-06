/-
Injectivity of the length-zero relative edge (X l.8148–8153).
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarChainSection
public import ExoticS4.Lib.Homological.DGCat.StrictRelativeBound

/-!
# The relative bar edge

Change of rings has a graded section obtained by inserting the target
identity in the representable coefficient. Its defect vanishes on empty
words. Correction in the acyclic kernel therefore gives a chain section
with the specified empty-word formula. The augmentation is injective in
the lowest degree by the bound on its cofiber.
-/

@[expose] public section

namespace ExoticS4.DGCat

open TensorProduct Strict GComplex

set_option maxSynthPendingDepth 16

variable {k : Type} [Field k] {C D : DGCat k}

private noncomputable def edgeAssocInv (F : DGFunctor C D) (M : D.RightModule) (X : C.LeftModule) :
    GComplex.Hom (barTensor ((Bimodule.ofFunctor F).tensorRight M) X)
      (barTensor M (F.induceLeft X)) :=
  Bimodule.barAssocInv X.asBimodule (Bimodule.ofFunctor F) M.asBimodule () ()

private noncomputable def edgeLinearSection (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) : (barTensor (F.restrictRight M) X).V →ₗ[k]
      (barTensor M (F.induceLeft X)).V :=
  (edgeAssocInv F M X).f ∘ₗ
    barMapFirst (M := F.restrictRight M) (M' := (Bimodule.ofFunctor F).tensorRight M)
      (fun c => (yonedaUnit M (F.obj c)).f) X

private theorem edgeLinearSection_section (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (x : (barTensor (F.restrictRight M) X).V) :
    (F.derivedChangeOfRings M X).f (edgeLinearSection F M X x) = x := by
  let P := Bimodule.ofFunctor F
  let y := barMapFirst (M := F.restrictRight M) (M' := P.tensorRight M)
    (fun c => (yonedaUnit M (F.obj c)).f) X x
  have ha := Bimodule.barAssoc_inv_apply X.asBimodule P M.asBimodule () () y
  change (barMapRight (F.tensorRightAug M) X).f
    ((Bimodule.barAssoc X.asBimodule P M.asBimodule () ()).f
      ((Bimodule.barAssocInv X.asBimodule P M.asBimodule () ()).f y)) = x
  rw [ha, Bimodule.barMapRight_first]
  change (barMapFirst (fun c => ((F.tensorRightAug M).app c).f) X ∘ₗ
    barMapFirst (fun c => (yonedaUnit M (F.obj c)).f) X) x = x
  erw [barMapFirst_comp (M := F.restrictRight M) (M' := P.tensorRight M)
    (M'' := F.restrictRight M) (fun c => ((F.tensorRightAug M).app c).f)
    (fun c => (yonedaUnit M (F.obj c)).f) X]
  exact (LinearMap.congr_fun (barMapFirst_congr (L := X)
    (g' := fun c => LinearMap.id) (fun c m => yonedaAug_unit M (F.obj c) m)) x).trans
      (LinearMap.congr_fun (barMapFirst_id (F.restrictRight M) X) x)

private theorem edgeLinearSection_deg (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (h q : ℤ) (x : (barTensor (F.restrictRight M) X).V)
    (hx : x ∈ (barTensor (F.restrictRight M) X).deg h q) :
    edgeLinearSection F M X x ∈ (barTensor M (F.induceLeft X)).deg h q := by
  apply (edgeAssocInv F M X).map_mem_deg
  simpa only [zero_add] using barMapFirst_bideg 0 0
    (M := F.restrictRight M) (M' := (Bimodule.ofFunctor F).tensorRight M)
    (fun c => (yonedaUnit M (F.obj c)).f)
    (fun c a b z hz => by
      change (yonedaUnit M (F.obj c)).f z ∈ (barTensor M (D.yoneda (F.obj c))).deg (0 + a) (0 + b)
      rw [zero_add, zero_add]
      exact (yonedaUnit M (F.obj c)).map_mem_deg hz)
    X h q x hx

private noncomputable def edgePairLift (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (c : C.Obj) :
    GComplex.Hom ((M.obj (F.obj c)).tensor (X.obj c)) (barTensor M (F.induceLeft X)) :=
  (edgeAssocInv F M X).comp
    ((barPair ((Bimodule.ofFunctor F).tensorRight M) X c).comp
      ((yonedaUnit M (F.obj c)).tensorMap (GComplex.Hom.id (X.obj c))))

private theorem edgeLinearSection_pair (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (c : C.Obj) (z : (M.obj (F.obj c)).V ⊗[k] (X.obj c).V) :
    edgeLinearSection F M X ((barPair (F.restrictRight M) X c).f z) =
      (edgePairLift F M X c).f z := by
  suffices h : edgeLinearSection F M X ∘ₗ (barPair (F.restrictRight M) X c).f =
      (edgePairLift F M X c).f from LinearMap.congr_fun h z
  refine TensorProduct.ext' fun m x => ?_
  change (edgeAssocInv F M X).f
    (barMapFirst (fun a => (yonedaUnit M (F.obj a)).f) X
      (barLayerIncl (F.restrictRight M) X 0 (layerGen (F.restrictRight M) X.obj c m x))) =
    (edgeAssocInv F M X).f
      ((barPair ((Bimodule.ofFunctor F).tensorRight M) X c).f
        (((yonedaUnit M (F.obj c)).tensorMap (GComplex.Hom.id (X.obj c))).f (m ⊗ₜ[k] x)))
  erw [barMapFirst_incl, mapFirstLayerW_gen, GComplex.Hom.tensorMap_tmul]
  rfl

private theorem edgePairLift_pair (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (c : C.Obj) (m : (M.obj (F.obj c)).V) (x : (X.obj c).V) :
    (edgePairLift F M X c).f (m ⊗ₜ[k] x) =
      (barPair M (F.induceLeft X) (F.obj c)).f
        (m ⊗ₜ[k] (barPair ((Bimodule.ofFunctor F).right (F.obj c)) X c).f
          (D.id (F.obj c) ⊗ₜ[k] x)) := by
  change (edgeAssocInv F M X).f
      ((barPair ((Bimodule.ofFunctor F).tensorRight M) X c).f
        (((yonedaUnit M (F.obj c)).tensorMap (GComplex.Hom.id (X.obj c))).f (m ⊗ₜ[k] x))) = _
  erw [GComplex.Hom.tensorMap_tmul, yonedaUnit_f]
  exact Bimodule.BarReassociate.assocV_gen X.asBimodule (Bimodule.ofFunctor F)
    M.asBimodule () () 0 c 0 (F.obj c) m (D.id (F.obj c)) x

/-- A strict change of rings gives an injective relative edge on diagonal
degree zero with the specified length-zero pairing (X l.8148–8153). -/
theorem barTensor_restrict_injective_of_strict (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (M : D.RightModule) (hM : M.CohGE 0) (L : D.LeftModule)
    (hL : (F.restrictLeft L).HasRelativeBound 0) :
    ∃ Φ : GComplex.Hom (barTensor (F.restrictRight M) (F.restrictLeft L)) (barTensor M L),
      (∀ (c : C.Obj) (m : (M.obj (F.obj c)).V) (x : (L.obj (F.obj c)).V),
        Φ.f ((barPair (F.restrictRight M) (F.restrictLeft L) c).f (m ⊗ₜ[k] x)) =
          (barPair M L (F.obj c)).f (m ⊗ₜ[k] x)) ∧
      ∀ η ∈ (barTensor (F.restrictRight M) (F.restrictLeft L)).Hδ 0, Φ.mapH η = 0 → η = 0 := by
  let X := F.restrictLeft L
  let ε := F.relativeAug L
  let f := F.derivedChangeOfRings M X
  obtain ⟨s, hs, hp⟩ := f.exists_chain_section_preserving (F.derivedChangeOfRings_quasiIso M X)
    (edgeLinearSection F M X) (edgeLinearSection_section F M X) (edgeLinearSection_deg F M X)
  have hcone : (barTensor M (LeftModule.cone ε)).CohGE 0 :=
    LeftModule.hasRelativeBound_of_strict F hsurj hF _ 0
      (F.relativeRemainder_hasRelativeBound hF L hL) M hM
  have hε : (GComplex.cone (barMap M ε)).CohGE 0 :=
    GComplex.CohGE.of_injective _ (leftBarCone_quasiIso M ε).1 hcone
  refine ⟨(barMap M ε).comp s, ?_, ?_⟩
  · intro c m x
    let p := barPair (F.restrictRight M) X c
    let z := m ⊗ₜ[k] x
    let q := edgePairLift F M X c
    have hpz := edgeLinearSection_pair F M X c z
    have hpd := edgeLinearSection_pair F M X c
      (((M.obj (F.obj c)).tensor (X.obj c)).d z)
    have hdef : (barTensor M (F.induceLeft X)).d (edgeLinearSection F M X (p.f z)) =
        edgeLinearSection F M X ((barTensor (F.restrictRight M) X).d (p.f z)) :=
      (congrArg (barTensor M (F.induceLeft X)).d hpz).trans ((q.comm_apply z).symm.trans
        (hpd.symm.trans (congrArg (edgeLinearSection F M X) (p.comm_apply z))))
    change (barMap M ε).f (s.f (p.f z)) = _
    refine (congrArg (barMap M ε).f
      ((hp _ hdef).trans (hpz.trans (edgePairLift_pair F M X c m x)))).trans ?_
    let v : ((F.induceLeft X).obj (F.obj c)).V :=
      (barPair ((Bimodule.ofFunctor F).right (F.obj c)) X c).f (D.id (F.obj c) ⊗ₜ[k] x)
    have hv : (ε.app (F.obj c)).f v = x :=
      (F.relativeAugApp_pair L (F.obj c) c (D.id (F.obj c)) x).trans (L.id_actL (F.obj c) x)
    have hpair := barMapV_pair false M (L := F.induceLeft X) (L' := L)
      (fun d => (ε.app d).f) (F.obj c) m v
    simp only [par_false] at hpair
    exact hpair.trans
      (congrArg (fun y => (barPair M L (F.obj c)).f (m ⊗ₜ[k] y)) hv)
  · intro η hη hz
    rw [GComplex.Hom.mapH_comp] at hz
    have hs0 := GComplex.injective_of_cone_cohGE (barMap M ε) hε _
      (s.mapH_mem_Hδ hη) hz
    have hf : (f.comp s).mapH η = η :=
      (GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _) hs η).trans (GComplex.Hom.mapH_id _ η)
    rw [GComplex.Hom.mapH_comp, hs0, map_zero] at hf
    exact hf.symm

end ExoticS4.DGCat
