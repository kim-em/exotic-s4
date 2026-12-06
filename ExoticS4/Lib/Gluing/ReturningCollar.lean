module

public import ExoticS4.Lib.Annular.DerivedYoneda
public import ExoticS4.Lib.Gluing.OmittedDiskSigns
public import ExoticS4.Lib.Homological.Filtration
public import ExoticS4.Lib.Strict.BarShuffleCore
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Placing the path of a returning collar

F l.263–266, 574–581 and X l.5844–5849. The parameter category retains the
chosen paths. A joint dg placement with the cut category puts the same
cylinder beside both ends of every arrow. The comparison to independently
defined glued Homs may be composed with this placement.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.DGCat.ReturningCollar

open CategoryTheory TensorProduct

variable {k : Type} [Field k] {P C D : DGCat k}

/-- Fix the parameter of a jointly placed collar (X l.5845–5849). -/
@[expose] def atMark (J : DGFunctor (P.tensor C) D) (p : P.Obj) : DGFunctor C D :=
  (inlFunctor P C p).comp J

private def atObject (J : DGFunctor (P.tensor C) D) (a : C.Obj) : DGFunctor P D :=
  (inrFunctor P C a).comp J

private theorem place_natural (J : DGFunctor (P.tensor C) D) {p q : P.Obj}
    {u : (P.Hom p q).V} (hu : u ∈ (P.Hom p q).deg 0 0) (a b : C.Obj) (f : (C.Hom a b).V) :
    D.compL _ _ _ (((atObject J b).map p q).f u) (((atMark J p).map a b).f f) =
      D.compL _ _ _ (((atMark J q).map a b).f f) (((atObject J a).map p q).f u) :=
  let lhs := (D.compL _ _ _ (((atObject J b).map p q).f u)).comp ((atMark J p).map a b).f
  let rhs := ((D.compL _ _ _).flip (((atObject J a).map p q).f u)).comp ((atMark J q).map a b).f
  LinearMap.congr_fun (show lhs = rhs from (C.Hom a b).hom_ext fun _ _ v hv => by
    change D.compL _ _ _ ((J.map (p,b) (q,b)).f (u ⊗ₜ[k] C.id b))
        ((J.map (p,a) (p,b)).f (P.id p ⊗ₜ[k] v)) =
      D.compL _ _ _ ((J.map (q,a) (q,b)).f (P.id q ⊗ₜ[k] v))
        ((J.map (p,a) (q,a)).f (u ⊗ₜ[k] C.id a))
    simpa only [D.compL_apply, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      using (fill_orders_agree J hu hv).symm) f

private theorem inverse_boundary {p q : DegreeZero P}
    (u : ModuleCycle (P.coyoneda q) p) (v : ModuleCycle (P.coyoneda p) q)
    (h : P.cohomologyCategory.compL p q p (cycleClass v) (cycleClass u) =
      P.cohomologyCategory.id p) :
    ∃ z, P.compL p q p v.val u.val = P.id p + (P.Hom p p).d z :=
  have hc := ((P.comp p q p).cohomologyTensor_cls v.property.1 u.property.1).symm.trans h
  have hb : ∃ z, (P.Hom p p).d z = P.compL p q p v.val u.val - P.id p :=
    (Submodule.Quotient.eq _).1 hc
  hb.elim fun z hz => ⟨z, (eq_add_of_sub_eq' hz.symm)⟩

private theorem map_boundary (K : DGFunctor P D) {p q : P.Obj}
    (u : (P.Hom p q).V) (v : (P.Hom q p).V)
    (h : ∃ z, P.compL p q p v u = P.id p + (P.Hom p p).d z) :
    ∃ z, D.compL _ _ _ ((K.map q p).f v) ((K.map p q).f u) =
      D.id (K.obj p) + (D.Hom (K.obj p) (K.obj p)).d z :=
  h.elim fun z hz => ⟨(K.map p p).f z,
    (K.map_comp p q p u v).symm.trans ((congrArg (K.map p p).f hz).trans
      ((map_add _ _ _).trans (congrArg₂ _ (K.map_id p) ((K.map p p).comm_apply z))))⟩

/-- A marked forward cylinder representing an invertible parameter class
gives the rotation of the two endpoint dg functors (X l.5845–5849).
Only the inverse representative is chosen. Strict naturality follows from
the joint placement even on inhomogeneous and nonclosed Hom elements. -/
def ofMarkedIso (J : DGFunctor (P.tensor C) D) {p q : DegreeZero P} (e : p ≅ q)
    (u : ModuleCycle (P.coyoneda q) p) (hu : cycleClass u = e.hom.val) :
    (atMark J p).NatQuasiIso (atMark J q) :=
  let v := readCycle (M := P.coyoneda p) e.inv
  have hv := readCycle_spec (M := P.coyoneda p) e.inv
  { η := fun a => ((atObject J a).map p q).f u.val
    η_closed := fun a => ((atObject J a).map p q).map_closed u.property.1
    η_deg := fun a => ((atObject J a).map p q).deg_le _ _ u.property.2
    natural := place_natural J u.property.2
    θ := fun a => ((atObject J a).map q p).f v.val
    θ_closed := fun a => ((atObject J a).map q p).map_closed v.property.1
    θ_deg := fun a => ((atObject J a).map q p).deg_le _ _ v.property.2
    θ_η := fun a => map_boundary (atObject J a) u.val v.val (inverse_boundary u v
      ((congrArg₂ (P.cohomologyCategory.compL p q p · ·) hv hu).trans
        (congrArg Subtype.val e.hom_inv_id)))
    η_θ := fun a => map_boundary (atObject J a) v.val u.val (inverse_boundary v u
      ((congrArg₂ (P.cohomologyCategory.compL q p q · ·) hu hv).trans
        (congrArg Subtype.val e.inv_hom_id))) }

/-- The marked component is exactly the given cylinder next to the identity
of the cut object (F l.578–581, X l.5847–5849). -/
theorem ofMarkedIso_component (J : DGFunctor (P.tensor C) D) {p q : DegreeZero P} (e : p ≅ q)
    (u : ModuleCycle (P.coyoneda q) p) (hu : cycleClass u = e.hom.val) (a : C.Obj) :
    (ofMarkedIso J e u hu).η a = (J.map (p,a) (q,a)).f (u.val ⊗ₜ[k] C.id a) := by
  unfold ofMarkedIso
  rfl

variable {X : Type} [TopologicalSpace X] {x y : X}

/-- The chosen collar path gives an isomorphism in the parameter homotopy
category, including when it is a loop (X l.5847–5849). -/
@[expose] def pathIso (paths : FundamentalGroupoid X ⥤ DegreeZero P) (γ : Path x y) :
    paths.obj ⟨x⟩ ≅ paths.obj ⟨y⟩ :=
  paths.mapIso (asIso (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ)))

/-- Apply the signed cut comparison to the jointly placed rotation and
the Hom in the other slot (F l.263–266, 574–581; X l.5844–5849).
The forward chain is the supplied marked representative. -/
def comparePath {B : DGCat k} (compare : DGFunctor B D) (J : DGFunctor (P.tensor C) B)
    (paths : FundamentalGroupoid X ⥤ DegreeZero P) (γ : Path x y)
    (u : ModuleCycle (P.coyoneda (paths.obj ⟨y⟩)) (paths.obj ⟨x⟩))
    (hu : cycleClass u = (pathIso paths γ).hom.val) :
    (atMark (J.comp compare) (paths.obj ⟨x⟩)).NatQuasiIso
      (atMark (J.comp compare) (paths.obj ⟨y⟩)) :=
  ofMarkedIso (J.comp compare) (pathIso paths γ) u hu


/-- At each disk object the forward path component places the chosen
cylinder beside the identity before comparing the banks (F 574–581). -/
theorem comparePath_component {B : DGCat k} (compare : DGFunctor B D) (J : DGFunctor (P.tensor C) B)
    (paths : FundamentalGroupoid X ⥤ DegreeZero P) (γ : Path x y)
    (u : ModuleCycle (P.coyoneda (paths.obj ⟨y⟩)) (paths.obj ⟨x⟩))
    (hu : cycleClass u = (pathIso paths γ).hom.val) (a : C.Obj) :
    (comparePath compare J paths γ u hu).η a =
      ((J.comp compare).map (paths.obj ⟨x⟩, a) (paths.obj ⟨y⟩, a)).f (u.val ⊗ₜ[k] C.id a) :=
  ofMarkedIso_component _ _ _ _ _

/-- Two successive collar passages use their ordered stack as the marked
forward chain. The inverse identities come from the composite path class
(X l.5848–5849, 5867–5871). -/
def twoPassages {B : DGCat k} (compare : DGFunctor B D) (J : DGFunctor (P.tensor C) B)
    {p q r : DegreeZero P} (e : p ≅ q) (e' : q ≅ r)
    (u : ModuleCycle (P.coyoneda q) p) (v : ModuleCycle (P.coyoneda r) q)
    (hu : cycleClass u = e.hom.val) (hv : cycleClass v = e'.hom.val) :
    (atMark (J.comp compare) p).NatQuasiIso (atMark (J.comp compare) r) :=
  let vu : ModuleCycle (P.coyoneda r) p :=
    ⟨P.compL p q r v.val u.val,
      (P.comp p q r).map_closed (GComplex.tensor_closed v.property.1 u.property.1),
      P.compL_mem _ _ _ v.property.2 u.property.2 rfl rfl⟩
  ofMarkedIso (J.comp compare) (e ≪≫ e') vu
    (((P.comp p q r).cohomologyTensor_cls v.property.1 u.property.1).symm.trans
      (congrArg₂ (P.cohomologyCategory.compL p q r · ·) hv hu))

/-- The component is the composition of the two separately placed marked
cylinders at the same cut object (X l.5848–5849, 5867–5869). -/
theorem twoPassages_component {B : DGCat k} (compare : DGFunctor B D) (J : DGFunctor (P.tensor C) B)
    {p q r : DegreeZero P} (e : p ≅ q) (e' : q ≅ r)
    (u : ModuleCycle (P.coyoneda q) p) (v : ModuleCycle (P.coyoneda r) q)
    (hu : cycleClass u = e.hom.val) (hv : cycleClass v = e'.hom.val) (a : C.Obj) :
    (twoPassages compare J e e' u v hu hv).η a =
      D.compL _ _ _ ((ofMarkedIso (J.comp compare) e' v hv).η a)
        ((ofMarkedIso (J.comp compare) e u hu).η a) :=
  (atObject (J.comp compare) a).map_comp p q r u.val v.val

end ExoticS4.DGCat.ReturningCollar
