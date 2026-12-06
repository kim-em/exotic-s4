/-
Change of rings with the length-zero pairings in the sector bars (X l.8153–8155).
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarChainSection
public import ExoticS4.Lib.Homological.DGCat.RelativeBarCounit
public import ExoticS4.Lib.Homological.DGCat.InducedCone
public import ExoticS4.Lib.Homological.DGCat.BarProduct

/-!
# Induction and the empty-word pairing

A section of change of rings records the empty-word pairing. Evaluation of
the induced augmentation recovers the original module projection.
-/

@[expose] public section

namespace ExoticS4.DGCat

open TensorProduct Strict GComplex

set_option maxSynthPendingDepth 16

variable {k : Type} [Field k] {C D : DGCat k}

private noncomputable def sectionAssocInv (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) :
    GComplex.Hom (barTensor ((Bimodule.ofFunctor F).tensorRight M) X)
      (barTensor M (F.induceLeft X)) :=
  Bimodule.barAssocInv X.asBimodule (Bimodule.ofFunctor F) M.asBimodule () ()

private noncomputable def sectionLinear (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) : (barTensor (F.restrictRight M) X).V →ₗ[k]
      (barTensor M (F.induceLeft X)).V :=
  (sectionAssocInv F M X).f ∘ₗ
    barMapFirst (M := F.restrictRight M) (M' := (Bimodule.ofFunctor F).tensorRight M)
      (fun c => (yonedaUnit M (F.obj c)).f) X

private theorem sectionLinear_section (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (x : (barTensor (F.restrictRight M) X).V) :
    (F.derivedChangeOfRings M X).f (sectionLinear F M X x) = x := by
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

private theorem sectionLinear_deg (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (h q : ℤ) (x : (barTensor (F.restrictRight M) X).V)
    (hx : x ∈ (barTensor (F.restrictRight M) X).deg h q) :
    sectionLinear F M X x ∈ (barTensor M (F.induceLeft X)).deg h q := by
  apply (sectionAssocInv F M X).map_mem_deg
  simpa only [zero_add] using barMapFirst_bideg 0 0
    (M := F.restrictRight M) (M' := (Bimodule.ofFunctor F).tensorRight M)
    (fun c => (yonedaUnit M (F.obj c)).f)
    (fun c a b z hz => by
      change (yonedaUnit M (F.obj c)).f z ∈ (barTensor M (D.yoneda (F.obj c))).deg (0 + a) (0 + b)
      rw [zero_add, zero_add]
      exact (yonedaUnit M (F.obj c)).map_mem_deg hz)
    X h q x hx

private noncomputable def sectionPairLift (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (c : C.Obj) :
    GComplex.Hom ((M.obj (F.obj c)).tensor (X.obj c)) (barTensor M (F.induceLeft X)) :=
  (sectionAssocInv F M X).comp
    ((barPair ((Bimodule.ofFunctor F).tensorRight M) X c).comp
      ((yonedaUnit M (F.obj c)).tensorMap (GComplex.Hom.id (X.obj c))))

private theorem sectionLinear_pair (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (c : C.Obj) (z : (M.obj (F.obj c)).V ⊗[k] (X.obj c).V) :
    sectionLinear F M X ((barPair (F.restrictRight M) X c).f z) =
      (sectionPairLift F M X c).f z := by
  suffices h : sectionLinear F M X ∘ₗ (barPair (F.restrictRight M) X c).f =
      (sectionPairLift F M X c).f from LinearMap.congr_fun h z
  refine TensorProduct.ext' fun m x => ?_
  change (sectionAssocInv F M X).f
    (barMapFirst (fun a => (yonedaUnit M (F.obj a)).f) X
      (barLayerIncl (F.restrictRight M) X 0 (layerGen (F.restrictRight M) X.obj c m x))) =
    (sectionAssocInv F M X).f
      ((barPair ((Bimodule.ofFunctor F).tensorRight M) X c).f
        (((yonedaUnit M (F.obj c)).tensorMap (GComplex.Hom.id (X.obj c))).f (m ⊗ₜ[k] x)))
  erw [barMapFirst_incl, mapFirstLayerW_gen, GComplex.Hom.tensorMap_tmul]
  rfl

private theorem sectionPairLift_pair (F : DGFunctor C D) (M : D.RightModule)
    (X : C.LeftModule) (c : C.Obj) (m : (M.obj (F.obj c)).V) (x : (X.obj c).V) :
    (sectionPairLift F M X c).f (m ⊗ₜ[k] x) =
      (barPair M (F.induceLeft X) (F.obj c)).f
        (m ⊗ₜ[k] (barPair ((Bimodule.ofFunctor F).right (F.obj c)) X c).f
          (D.id (F.obj c) ⊗ₜ[k] x)) := by
  change (sectionAssocInv F M X).f
      ((barPair ((Bimodule.ofFunctor F).tensorRight M) X c).f
        (((yonedaUnit M (F.obj c)).tensorMap (GComplex.Hom.id (X.obj c))).f (m ⊗ₜ[k] x))) = _
  erw [GComplex.Hom.tensorMap_tmul, yonedaUnit_f]
  exact Bimodule.BarReassociate.assocV_gen X.asBimodule (Bimodule.ofFunctor F)
    M.asBimodule () () 0 c 0 (F.obj c) m (D.id (F.obj c)) x

/-- A section of the change-of-rings quasi-isomorphism whose length-zero
formula inserts the target identity. The section is corrected away from
the protected empty words as in the relative edge construction
(X l.8148–8155). -/
theorem DGFunctor.exists_changeOfRings_section (F : DGFunctor C D)
    (M : D.RightModule) (X : C.LeftModule) :
    ∃ s : GComplex.Hom (barTensor (F.restrictRight M) X) (barTensor M (F.induceLeft X)),
      s.QuasiIso ∧
        ∀ c (m : (M.obj (F.obj c)).V) (x : (X.obj c).V),
          s.f ((barPair (F.restrictRight M) X c).f (m ⊗ₜ[k] x)) =
            (barPair M (F.induceLeft X) (F.obj c)).f
              (m ⊗ₜ[k] (barPair ((Bimodule.ofFunctor F).right (F.obj c)) X c).f
                (D.id (F.obj c) ⊗ₜ[k] x)) := by
  let f := F.derivedChangeOfRings M X
  obtain ⟨s, hs, hp⟩ := f.exists_chain_section_preserving (F.derivedChangeOfRings_quasiIso M X)
    (sectionLinear F M X) (sectionLinear_section F M X) (sectionLinear_deg F M X)
  have hinv (ξ : (barTensor (F.restrictRight M) X).H) : f.mapH (s.mapH ξ) = ξ :=
    (GComplex.Hom.mapH_comp f s ξ).symm.trans
      ((GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id _) hs ξ).trans (GComplex.Hom.mapH_id _ ξ))
  refine ⟨s, ⟨Function.LeftInverse.injective hinv, fun ξ => ?_⟩, ?_⟩
  · exact ⟨f.mapH ξ, (F.derivedChangeOfRings_quasiIso M X).1 (hinv (f.mapH ξ))⟩
  · intro c m x
    let p := barPair (F.restrictRight M) X c
    let z := m ⊗ₜ[k] x
    let q := sectionPairLift F M X c
    have hpz := sectionLinear_pair F M X c z
    have hpd := sectionLinear_pair F M X c (((M.obj (F.obj c)).tensor (X.obj c)).d z)
    have hdef : (barTensor M (F.induceLeft X)).d (sectionLinear F M X (p.f z)) =
        sectionLinear F M X ((barTensor (F.restrictRight M) X).d (p.f z)) :=
      (congrArg (barTensor M (F.induceLeft X)).d hpz).trans ((q.comm_apply z).symm.trans
        (hpd.symm.trans (congrArg (sectionLinear F M X) (p.comm_apply z))))
    exact (hp _ hdef).trans (hpz.trans (sectionPairLift_pair F M X c m x))

/-- The induced augmentation associated to a map into a restricted module. -/
noncomputable def DGFunctor.inducedAug (F : DGFunctor C D) (X : C.LeftModule)
    (L : D.LeftModule) (v : X.Hom (F.restrictLeft L)) : (F.induceLeft X).Hom L where
  app d := ((F.relativeAug L).app d).comp
    (((Bimodule.ofFunctor F).mapTensorLeft v).app d)
  natural d e g z :=
    (congrArg ((F.relativeAug L).app e).f
      (((Bimodule.ofFunctor F).mapTensorLeft v).natural d e g z)).trans
      ((F.relativeAug L).natural d e g _)

/-- On an empty word the augmentation applies the projected endpoint and the
remaining arrow (X l.8153–8155). -/
theorem DGFunctor.inducedAug_pair (F : DGFunctor C D) (X : C.LeftModule)
    (L : D.LeftModule) (v : X.Hom (F.restrictLeft L)) (d : D.Obj)
    (c : C.Obj) (f : (D.Hom (F.obj c) d).V) (x : (X.obj c).V) :
    ((F.inducedAug X L v).app d).f
      ((barPair ((Bimodule.ofFunctor F).right d) X c).f (f ⊗ₜ[k] x)) =
      L.actL (F.obj c) d f ((v.app c).f x) := by
  change (F.relativeAugApp L d).f
    ((barMap ((Bimodule.ofFunctor F).right d) v).f
      ((barPair ((Bimodule.ofFunctor F).right d) X c).f (f ⊗ₜ[k] x))) = _
  exact (congrArg (F.relativeAugApp L d).f
    (barMap_pair ((Bimodule.ofFunctor F).right d) v c f x)).trans
    (F.relativeAugApp_pair L d c f ((v.app c).f x))

/-- Testing the representable comparison before the induced augmentation
gives the original module projection on cohomology. -/
theorem DGFunctor.inducedAug_coyoneda (F : DGFunctor C D) (X : C.LeftModule)
    (L : D.LeftModule) (v : X.Hom (F.restrictLeft L)) (c : C.Obj)
    (ξ : (barTensor (C.coyoneda c) X).H) :
    ((F.inducedAug X L v).app (F.obj c)).mapH ((barMapRight (F.coyonedaMap c) X).mapH ξ) =
      (v.app c).mapH ((coyonedaAug X c).mapH ξ) := by
  rw [← coyonedaUnit_mapH_aug X c ξ, coyonedaAug_mapH_unit]
  obtain ⟨x, hx, hclass⟩ := GComplex.exists_cls ((coyonedaAug X c).mapH ξ)
  rw [← hclass]
  simp only [GComplex.Hom.mapH_cls]
  apply GComplex.cls_congr
  change ((F.inducedAug X L v).app (F.obj c)).f
    ((barMapRight (F.coyonedaMap c) X).f
      ((barPair (C.coyoneda c) X c).f (C.id c ⊗ₜ[k] x))) = _
  erw [barMapRight_pair]
  change ((F.inducedAug X L v).app (F.obj c)).f
    ((barPair ((Bimodule.ofFunctor F).right (F.obj c)) X c).f
      ((F.map c c).f (C.id c) ⊗ₜ[k] x)) = (v.app c).f x
  rw [F.map_id]
  exact (F.inducedAug_pair X L v (F.obj c) c (D.id (F.obj c)) x).trans
    (L.id_actL (F.obj c) ((v.app c).f x))

end ExoticS4.DGCat
