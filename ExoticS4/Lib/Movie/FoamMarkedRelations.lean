module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSphereRelations
public import ExoticS4.Lib.Gl2.Blanchet.MarkedNonseparatingNeck
public import ExoticS4.Lib.Gl2.Blanchet.MarkedRedSeparatingNeck
public import ExoticS4.Lib.Gl2.Blanchet.MarkedComplementaryCircleClosure
public import ExoticS4.Lib.Movie.FoamThetaBindingJoin
public import ExoticS4.Lib.Movie.FoamTubeCircleJoin

/-!
# Surface relations at the theta and red-tube joins

Apply sphere removal and nonseparating neck cutting at the proper theta join and at the
whole-circle red-tube join. Use the universal state spaces on their
actual sewn boundaries (BHPW (2.6), l.489–494, l.504–513, l.616–627).
-/

public noncomputable section

namespace ExoticS4.Movie

open ExoticS4.Gl2.Blanchet

variable (R : Type*) [CommRing R]

namespace ThetaBindingJoin

/-- The sphere relation is zero in both universal spaces of the sewn
theta filling with its three proper regular ports
(BHPW l.489–494, l.616–627, l.1555–1563). -/
theorem sphereRelation_classes_eq_zero (color : Bool) (d : Fin 2) :
    (sewn.forget.webRadical R).mkQ
        (sewing.contextualSphereRelation compatible R color d) = 0 ∧
      (sewn.forget.webClosingRadical R).mkQ
        (sewing.contextualSphereRelation compatible R color d) = 0 :=
  let hs := sewing.contextualSphereRelation_mem_radicals compatible R color d
  ⟨(Submodule.Quotient.mk_eq_zero _).mpr hs.1, (Submodule.Quotient.mk_eq_zero _).mpr hs.2⟩

/-- The original red cut boundary is finite (BHPW l.478–487). -/
local instance thetaRedBoundaryFintype :
    Fintype ((ThetaPrefoam.foam.corners true).Boundary ThetaPrefoam.foam.BindingCircle) :=
  (ThetaPrefoam.foam.corners true).instFintypeBoundaryOfFinite _

/-- A red nonseparating neck relation at the proper theta join is zero
in both universal state spaces (BHPW (2.7), l.496–498, l.616–627). -/
theorem redHandleRelation_classes_eq_zero
    (a : (ThetaPrefoam.foam.surface true).Component) :
    (sewn.forget.webRadical R).mkQ
        (sewing.contextualRedHandleRelation compatible R a) = 0 ∧
      (sewn.forget.webClosingRadical R).mkQ
        (sewing.contextualRedHandleRelation compatible R a) = 0 :=
  let hs := sewing.contextualRedHandleRelation_mem_radicals compatible R a
  ⟨(Submodule.Quotient.mk_eq_zero _).mpr hs.1, (Submodule.Quotient.mk_eq_zero _).mpr hs.2⟩

/-- The red separating neck relation vanishes in both universal state
spaces of the proper theta join (BHPW (2.7), l.496–498, l.616–627). -/
theorem redSeparatingRelation_classes_eq_zero {C : Type} [Fintype C]
    (v : C) (g : Option C → ℕ)
    (b : (ThetaPrefoam.foam.corners true).Boundary ThetaPrefoam.foam.BindingCircle → Option C) :
    (sewn.forget.webRadical R).mkQ
        (sewing.contextualRedSeparatingRelation compatible R v g b) = 0 ∧
      (sewn.forget.webClosingRadical R).mkQ
        (sewing.contextualRedSeparatingRelation compatible R v g b) = 0 :=
  let hs := sewing.contextualRedSeparatingRelation_mem_radicals compatible R v g b
  ⟨(Submodule.Quotient.mk_eq_zero _).mpr hs.1, (Submodule.Quotient.mk_eq_zero _).mpr hs.2⟩

/-- Closing the proper theta join retains the ordered facet attachments
of every binding after moving the exterior to the test
(BHPW Figure 1, l.478–487, l.616–627, l.728–740). -/
theorem closedOrderedAttachments (H : WebPrefoam sewing.outputWeb)
    (hH : sewn.forget.BlueCornersCompatible H) (red : Bool) (s : FacetSide red)
    (b : (sewn.forget.closedWebComposite H hH).Binding) :
    sewing.complementaryClosedFacetEquiv compatible H red hH
      (((sewing.webPrefoam compatible).closedCutSurface H hH red).boundary (.inl (b, s))) =
      (ThetaPrefoam.foam.closedCutSurface (sewing.complementaryPrefoam compatible H hH)
        (sewing.complementaryPrefoam_blueCornersCompatible compatible H hH) red).boundary
          (.inl (sewing.complementaryClosedBindingEquiv compatible H hH b, s)) :=
  sewing.complementaryClosedFacet_attachment compatible H red hH s b

/-- The universal pairing on the first marked red piece is computed by
testing the original theta filling against the complementary prefoam
(BHPW l.616–627, l.728–747, l.960–977). -/
theorem webStatePairing_complementary (H : sewn.forget.CompatiblePrefoam) :
    sewn.forget.webStatePairing R
      (sewn.forget.webState R ⟨sewn.forget, fun _ _ => rfl⟩)
      (sewn.forget.webClosingState R H) =
      (ThetaPrefoam.foam.closedWebComposite
        (sewing.complementaryPrefoam compatible H.val H.property)
        (sewing.complementaryPrefoam_blueCornersCompatible
          compatible H.val H.property)).eval R := by
  simpa only [WebPrefoam.webState, WebPrefoam.webClosingState, Submodule.mkQ_apply,
    WebPrefoam.webStatePairing_mk, WebPrefoam.webClosurePairing_single, mul_one, one_mul] using
    closedEval R H.val H.property

end ThetaBindingJoin

namespace TubeCircleJoin

/-- The sphere relation is zero in both universal spaces of the
whole-blue-circle join, in either order of the blue sides
(BHPW l.489–494, l.504–513, l.616–627). -/
theorem sphereRelation_classes_eq_zero (positive color : Bool) (d : Fin 2) :
    (((sewing positive).webPrefoam (compatible positive)).webRadical R).mkQ
        ((sewing positive).contextualSphereRelation (compatible positive) R color d) = 0 ∧
      (((sewing positive).webPrefoam (compatible positive)).webClosingRadical R).mkQ
        ((sewing positive).contextualSphereRelation (compatible positive) R color d) = 0 :=
  let hs := (sewing positive).contextualSphereRelation_mem_radicals
    (compatible positive) R color d
  ⟨(Submodule.Quotient.mk_eq_zero _).mpr hs.1, (Submodule.Quotient.mk_eq_zero _).mpr hs.2⟩

/-- A blue nonseparating neck relation at the whole-circle join is zero
in both universal state spaces (BHPW (2.7), l.496–498, l.616–627). -/
theorem blueHandleRelation_classes_eq_zero (positive : Bool)
    (a : ((TubeDetachment.attached positive).surface false).Component) :
    (((sewing positive).webPrefoam (compatible positive)).webRadical R).mkQ
        ((sewing positive).contextualBlueHandleRelation (compatible positive) R a) = 0 ∧
      (((sewing positive).webPrefoam (compatible positive)).webClosingRadical R).mkQ
        ((sewing positive).contextualBlueHandleRelation (compatible positive) R a) = 0 :=
  let hs := (sewing positive).contextualBlueHandleRelation_mem_radicals (compatible positive) R a
  ⟨(Submodule.Quotient.mk_eq_zero _).mpr hs.1, (Submodule.Quotient.mk_eq_zero _).mpr hs.2⟩

/-- The circular join and the complementary test give equal evaluation
with either cyclic order of the tube and any compatible closing test
(BHPW l.478–487, l.504–513, l.616–627, l.728–747). -/
theorem closedEval_eq (positive : Bool) (H : WebPrefoam (sewing positive).outputWeb)
    (hH : ((sewing positive).webPrefoam (compatible positive)).BlueCornersCompatible H) :
    (((sewing positive).webPrefoam (compatible positive)).closedWebComposite H hH).eval R =
      ((TubeDetachment.attached positive).closedWebComposite
        ((sewing positive).complementaryPrefoam (compatible positive) H hH)
        ((sewing positive).complementaryPrefoam_blueCornersCompatible
          (compatible positive) H hH)).eval R :=
  @MarkedWebSewing.complementaryCircleClosed_eval _ _ _ _ (sewing positive)
    (compatible positive) H hH R _ ⟨fun v => v.elim⟩ ⟨fun v => v.elim⟩
    (sewingInterval_isEmpty positive)

/-- In the whole-circle marked tube context, detach the (2.9) red tube
with its sign after transferring the exterior to the fixed test
(BHPW l.504–513, l.616–627, l.728–747). -/
theorem closedEval_detach (positive : Bool) (H : WebPrefoam (sewing positive).outputWeb)
    (hH : ((sewing positive).webPrefoam (compatible positive)).BlueCornersCompatible H) :
    (((sewing positive).webPrefoam (compatible positive)).closedWebComposite H hH).eval R =
      (if positive then 1 else -1 : Coeff R) * (TubeDetachment.detached.closedWebComposite
        ((sewing positive).complementaryPrefoam (compatible positive) H hH)
        (fun v _ => v.elim)).eval R :=
  (closedEval_eq R positive H hH).trans
    (TubeDetachment.attached_eval R positive
      ((sewing positive).complementaryPrefoam (compatible positive) H hH) (fun v _ => v.elim))

/-- The same detachment comparison holds when the marked tube context
supplies the closing argument (BHPW l.504–513, l.621–627, l.728–747). -/
theorem closedEval_detach_right (positive : Bool) (H : WebPrefoam (sewing positive).outputWeb)
    (hH : ((sewing positive).webPrefoam (compatible positive)).BlueCornersCompatible H) :
    (H.closedWebComposite ((sewing positive).webPrefoam (compatible positive))
      (fun v s => (hH v s).symm)).eval R =
      (if positive then 1 else -1 : Coeff R) *
        (((sewing positive).complementaryPrefoam (compatible positive) H hH).closedWebComposite
          TubeDetachment.detached (fun v _ => v.elim)).eval R := by
  let T := (sewing positive).webPrefoam (compatible positive)
  let C := (sewing positive).complementaryPrefoam (compatible positive) H hH
  exact ((T.closedWebComposite_eval_swap H hH R).symm.trans
    (closedEval_detach R positive H hH)).trans (congrArg (_ * ·)
      (TubeDetachment.detached.closedWebComposite_eval_swap C (fun v _ => v.elim) R))

end TubeCircleJoin

end ExoticS4.Movie
