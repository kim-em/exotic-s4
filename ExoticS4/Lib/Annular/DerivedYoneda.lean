module

public import ExoticS4.Lib.Annular.RepresentedCone
public import ExoticS4.Lib.Homological.DGCat.BarProduct
public import ExoticS4.Lib.Homological.DGCat.CohomologyBar

/-!
# Derived Yoneda on the annular module localization

A degree-preserving arrow from a represented object is a bidegree-zero
cohomology class at that object. This also applies when the target is a
module cone on a positive-length annular chain (X 3982–3996, 4214–4222).
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat

open CategoryTheory

variable {k : Type} [Field k] {C : DGCat k} {a : C.Obj}

/-- Closed degree-preserving elements at a test object. -/
abbrev ModuleCycle (M : C.RightModule) (a : C.Obj) :=
  { x : (M.obj a).V // (M.obj a).d x = 0 ∧ x ∈ (M.obj a).deg 0 0 }

/-- The strict map out of a representable determined by a degree-zero cycle. -/
def RightModule.fromCycle (M : C.RightModule) (a : C.Obj) (x : ModuleCycle M a) :
    C.coyoneda a ⟶ M where
  app b :=
    { f := M.actR b a x.val
      comm := LinearMap.ext fun f => by
        simpa [x.property.1, (M.obj a).sgn_deg 0 0 _ x.property.2] using
          (M.d_actR b a x.val f).symm
      deg_le _ _ _ hf := M.actR_mem b a x.property.2 hf (zero_add _) (zero_add _) }
  natural b c f g := (M.actR_actR b c a f g x.val).symm

/-- Image of a pointed homogeneous cycle under a right-module map. -/
def imageCycle {M N : C.RightModule} (f : M ⟶ N) (x : ModuleCycle M a) : ModuleCycle N a :=
  ⟨(f.app a).f x.val, ((f.app a).comm_apply _).symm.trans (by rw [x.property.1, map_zero]),
    (f.app a).deg_le _ _ x.property.2⟩

theorem fromCycle_natural {M N : C.RightModule} (f : M ⟶ N) (x : ModuleCycle M a) :
    M.fromCycle a x ≫ f = N.fromCycle a (imageCycle f x) :=
  rightModuleHom_ext fun b y => f.app_actR b a y x.val

private def pathModule (M : C.RightModule) := M.prod (RightModule.cone (𝟙 M)).desuspend

private def pathStart (M : C.RightModule) : pathModule M ⟶ M := M.prodFst _

private def pathEnd (M : C.RightModule) : pathModule M ⟶ M where
  app b :=
    { f := LinearMap.fst k _ _ + LinearMap.fst k _ _ ∘ₗ LinearMap.snd k _ _
      comm := LinearMap.ext fun x => by
        change (M.obj b).d x.1 + -(-((M.obj b).d x.2.1) + 0) = (M.obj b).d (x.1 + x.2.1)
        simp
      deg_le h q x hx := add_mem hx.1 (sub_add_cancel h 1 ▸
        (show x.2.1 ∈ (M.obj b).deg (h - 1 + 1) q from hx.2.1)) }
  natural b c f x := ((M.actR b c).map_add₂ _ _ _).symm

private def constantPath (M : C.RightModule) : M ⟶ pathModule M := M.prodInl _

private theorem constantPath_quasiIso (M : C.RightModule) :
    C.rightModuleQuasiIso (constantPath M) :=
  fun b => by
    let A := M.obj b
    have left (x : A.H) : ((pathStart M).app b).mapH (((constantPath M).app b).mapH x) = x :=
      ((GComplex.Hom.mapH_comp _ _ x).symm.trans (GComplex.Hom.mapH_id A x))
    refine ⟨Function.LeftInverse.injective left, fun y => ?_⟩
    obtain ⟨⟨x, u, v⟩, h, rfl⟩ := GComplex.exists_cls y
    have dx : A.d x = 0 := congrArg Prod.fst h
    have huv : -(u + A.d v) = 0 := congrArg (fun z => z.2.2) h
    refine ⟨A.cls x dx, ?_⟩
    change ((pathModule M).obj b).cls (x, 0, 0) _ = _
    simp only [GComplex.cls, Submodule.Quotient.eq]
    change ∃ z, ((pathModule M).obj b).d z = (x, 0, 0) - (x, u, v)
    refine ⟨(0, v, 0), ?_⟩
    change (A.d 0, -(-A.d v + 0), -(v + A.d 0)) = (x - x, 0 - u, 0 - v)
    simp [eq_neg_of_add_eq_zero_left (neg_eq_zero.mp huv)]

private theorem pathEndpoints_eq (M : C.RightModule) :
    C.rightModuleQuasiIso.Q.map (pathStart M) = C.rightModuleQuasiIso.Q.map (pathEnd M) :=
  let s := constantPath M
  have := C.rightModuleQuasiIso.Q_inverts s (constantPath_quasiIso M)
  (cancel_epi (C.rightModuleQuasiIso.Q.map s)).1 (by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (rightModuleHom_ext fun b x => (add_zero x).symm))

/-- The objectwise cohomology class of a pointed cycle. -/
abbrev cycleClass {M : C.RightModule} (x : ModuleCycle M a) :=
  (M.obj a).cls x.val x.property.1

/-- Cohomologous degree-zero cycles induce equal arrows in the localization.
The path object retains the odd primitive as its third coordinate. -/
theorem fromCycle_eq_of_class {M : C.RightModule} (x y : ModuleCycle M a)
    (h : cycleClass x = cycleClass y) :
    C.rightModuleQuasiIso.Q.map (M.fromCycle a x) =
      C.rightModuleQuasiIso.Q.map (M.fromCycle a y) := by
  have hb : ∃ v, (M.obj a).d v = x.val - y.val := (Submodule.Quotient.eq _).1 h
  obtain ⟨v, hv⟩ := hb
  obtain ⟨v, hdeg, hv⟩ := (M.obj a).exists_primitive_of_mem_deg
    (sub_mem x.property.2 y.property.2) v hv
  let t : ModuleCycle (pathModule M) a := ⟨(x.val, y.val - x.val, v), by
    change ((M.obj a).d x.val, -(-(M.obj a).d (y.val - x.val) + 0),
      -(y.val - x.val + (M.obj a).d v)) = (0, 0, 0)
    simp [hv, x.property.1, y.property.1], x.property.2, sub_mem y.property.2 x.property.2, hdeg⟩
  have hy : imageCycle (pathEnd M) t = y := Subtype.ext (add_sub_cancel _ _)
  calc
    _ = C.rightModuleQuasiIso.Q.map ((pathModule M).fromCycle a t ≫ pathStart M) :=
      congrArg _ (fromCycle_natural (pathStart M) t).symm
    _ = C.rightModuleQuasiIso.Q.map ((pathModule M).fromCycle a t ≫ pathEnd M) := by
      simp only [Functor.map_comp, pathEndpoints_eq]
    _ = _ := congrArg _ ((fromCycle_natural (pathEnd M) t).trans (congrArg _ hy))

private theorem liftCycle {M N : C.RightModule} (w : M ⟶ N) (hw : C.rightModuleQuasiIso w)
    (y : ModuleCycle N a) : ∃ x : ModuleCycle M a, cycleClass (imageCycle w x) = cycleClass y := by
  obtain ⟨u, hu⟩ := (hw a).2 (cycleClass y)
  let p : ℤ × ℤ := (0, 0)
  obtain ⟨x, dx, hx, he⟩ := (M.obj a).exists_cls_of_mem_Hdeg ((M.obj a).HProj_mem p u)
  refine ⟨⟨x, dx, hx⟩, ?_⟩
  change (w.app a).mapH ((M.obj a).cls x dx) = _
  rw [he, GComplex.Hom.mapH_HProj, hu, GComplex.HProj_cls]
  exact (N.obj a).cls_congr _ _ ((N.obj a).proj_of_mem p y.property.2)

/-- Every zigzag out of a representable is the image of a strict Yoneda map.
Backward quasi-isomorphisms only require lifting one homogeneous class. -/
theorem exists_fromCycle {M : C.RightModule}
    (f : C.derivedRepresentable a ⟶ C.rightModuleQuasiIso.Q.obj M) :
    ∃ x : ModuleCycle M a, C.rightModuleQuasiIso.Q.map (M.fromCycle a x) = f := by
  let W := C.rightModuleQuasiIso
  change W.Q.obj (C.coyoneda a) ⟶ W.Q.obj M at f
  induction f using Localization.Construction.hom_induction_fixed_source with
  | id =>
    refine ⟨⟨C.id a, C.id_closed a, C.id_deg a⟩, ?_⟩
    exact (congrArg W.Q.map (rightModuleHom_ext fun b y => C.id_compL b a y)).trans (W.Q.map_id _)
  | comp_map g _ h =>
    obtain ⟨x, rfl⟩ := h
    exact ⟨imageCycle g x, (congrArg W.Q.map (fromCycle_natural g x).symm).trans (W.Q.map_comp ..)⟩
  | comp_wInv w hw _ h =>
    obtain ⟨y, rfl⟩ := h
    obtain ⟨x, hx⟩ := liftCycle w hw y
    refine ⟨x, (Iso.eq_comp_inv (Localization.Construction.wIso w hw)).2 ?_⟩
    rw [Localization.Construction.wIso_hom]
    exact (W.Q.map_comp _ _).symm.trans
      ((congrArg W.Q.map (fromCycle_natural w x)).trans (fromCycle_eq_of_class _ _ hx))

private def evaluationH (a : C.Obj) : C.RightModule ⥤ ModuleCat k where
  obj M := ModuleCat.of k (M.obj a).H
  map f := ModuleCat.ofHom (f.app a).mapH
  map_id _ := ModuleCat.hom_ext (LinearMap.ext (GComplex.Hom.mapH_id _))
  map_comp _ _ := ModuleCat.hom_ext (LinearMap.ext (GComplex.Hom.mapH_comp _ _))

private theorem evaluationH_inverts (a : C.Obj) :
    C.rightModuleQuasiIso.IsInvertedBy (evaluationH a) :=
  fun _ _ w hw => (LinearEquiv.ofBijective (w.app a).mapH (hw a)).toModuleIso.isIso_hom

/-- The localization at objectwise quasi-isomorphisms reflects that very
property on strict maps. This tests all internal degrees. -/
theorem isIso_localized_iff {M N : C.RightModule} (f : M ⟶ N) :
    IsIso (C.rightModuleQuasiIso.Q.map f) ↔ C.rightModuleQuasiIso f := by
  refine ⟨fun h a => ?_, C.rightModuleQuasiIso.Q_inverts f⟩
  let W := C.rightModuleQuasiIso
  let D := Localization.lift (evaluationH a) (evaluationH_inverts a) W.Q
  let e := Localization.fac (evaluationH a) (evaluationH_inverts a) W.Q
  exact (ConcreteCategory.isIso_iff_bijective ((evaluationH a).map f)).1
    ((NatIso.isIso_map_iff e f).1 (D.map_isIso (W.Q.map f)))

/-- Equality in derived modules detects the cohomology class, by evaluating
at the geometric identity before localization. -/
theorem fromCycle_eq_iff {M : C.RightModule} (x y : ModuleCycle M a) :
    C.rightModuleQuasiIso.Q.map (M.fromCycle a x) = C.rightModuleQuasiIso.Q.map (M.fromCycle a y) ↔
      cycleClass x = cycleClass y := by
  refine ⟨fun h => ?_, fromCycle_eq_of_class x y⟩
  let F := evaluationH a
  let W := C.rightModuleQuasiIso
  let D := Localization.lift F (evaluationH_inverts a) W.Q
  let e := Localization.fac F (evaluationH_inverts a) W.Q
  have he : F.map (M.fromCycle a x) = F.map (M.fromCycle a y) := (cancel_epi (e.hom.app _)).1 (by
    rw [← e.hom.naturality, ← e.hom.naturality]
    exact congrArg (fun u => D.map u ≫ _) h)
  have hv := congrArg (fun g : F.obj (C.coyoneda a) ⟶ F.obj M =>
    g ((C.Hom a a).cls (C.id a) (C.id_closed a))) he
  exact ((M.obj a).cls_congr _ _ (M.actR_id a x.val)).symm.trans
    (hv.trans ((M.obj a).cls_congr _ _ (M.actR_id a y.val)))

/-- A homogeneous representative of a degree-zero cohomology class. -/
def readCycle {M : C.RightModule} (u : (M.obj a).Hdeg 0 0) : ModuleCycle M a :=
  let h := (M.obj a).exists_cls_of_mem_Hdeg u.property
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1⟩

theorem readCycle_spec {M : C.RightModule} (u : (M.obj a).Hdeg 0 0) :
    cycleClass (readCycle u) = u.val :=
  ((M.obj a).exists_cls_of_mem_Hdeg u.property).choose_spec.choose_spec.2

/-- Derived Yoneda for the localization in C9, on its degree-preserving Homs
(X 3945–3952, 4214–4216). -/
def derivedYonedaEquiv (a : C.Obj) (M : C.RightModule) :
    ↥((M.obj a).Hdeg 0 0) ≃ (C.derivedRepresentable a ⟶ C.rightModuleQuasiIso.Q.obj M) :=
  Equiv.ofBijective (fun u => C.rightModuleQuasiIso.Q.map (M.fromCycle a (readCycle u)))
    ⟨fun u v h => Subtype.ext ((readCycle_spec u).symm.trans
        (((fromCycle_eq_iff _ _).1 h).trans (readCycle_spec v))),
      fun f =>
        let ⟨x, hx⟩ := exists_fromCycle f
        let u : (M.obj a).Hdeg 0 0 :=
          ⟨cycleClass x, (M.obj a).cls_mem_Hdeg x.property.1 x.property.2⟩
        ⟨u, (fromCycle_eq_of_class _ _ (readCycle_spec u)).trans hx⟩⟩

theorem derivedYonedaEquiv_cycle {M : C.RightModule} (x : ModuleCycle M a) :
    derivedYonedaEquiv a M ⟨cycleClass x, (M.obj a).cls_mem_Hdeg x.property.1 x.property.2⟩ =
      C.rightModuleQuasiIso.Q.map (M.fromCycle a x) :=
  fromCycle_eq_of_class _ _ (readCycle_spec _)

/-- The geometric homotopy category with degree-preserving morphisms
(X 3867–3871, 4214–4216). Composition uses the dg stacking product. -/
def DegreeZero (C : DGCat k) := C.Obj

instance (C : DGCat k) : Category (DegreeZero C) where
  Hom a b := ↥((C.Hom a b).Hdeg 0 0)
  id a := ⟨C.cohomologyCategory.id a, C.cohomologyCategory.id_deg a⟩
  comp {a b c} f g := ⟨C.cohomologyCategory.compL a b c g.val f.val,
    C.cohomologyCategory.compL_mem _ _ _ g.property f.property rfl rfl⟩
  id_comp f := Subtype.ext (C.cohomologyCategory.compL_id _ _ f.val)
  comp_id f := Subtype.ext (C.cohomologyCategory.id_compL _ _ f.val)
  assoc f g h := Subtype.ext (C.cohomologyCategory.compL_assoc _ _ _ _ f.val g.val h.val).symm

set_option backward.isDefEq.respectTransparency false in
/-- Yoneda realizes the actual degree-zero geometric category inside derived
modules. No formality or vanishing of the positive bar lengths is required. -/
def degreeZeroYoneda (C : DGCat k) : DegreeZero C ⥤ C.DerivedRightModules where
  obj a := C.derivedRepresentable a
  map {a b} := derivedYonedaEquiv a (C.coyoneda b)
  map_id a :=
    let x : ModuleCycle (C.coyoneda a) a := ⟨C.id a, C.id_closed a, C.id_deg a⟩
    (derivedYonedaEquiv_cycle x).trans ((congrArg C.rightModuleQuasiIso.Q.map
      (rightModuleHom_ext fun b y => C.id_compL b a y)).trans (C.rightModuleQuasiIso.Q.map_id _))
  map_comp {a b c} f g := by
    let x := readCycle (M := C.coyoneda b) f
    let y := readCycle (M := C.coyoneda c) g
    let t := imageCycle ((C.coyoneda c).fromCycle b y) x
    have ht : cycleClass t = (f ≫ g).val :=
      ((C.comp a b c).cohomologyTensor_cls y.property.1 x.property.1).symm.trans
        (congrArg₂ (fun v u => C.cohomologyCategory.compL a b c v u)
          (readCycle_spec (M := C.coyoneda c) g)
          (readCycle_spec (M := C.coyoneda b) f))
    exact (fromCycle_eq_of_class _ t ((readCycle_spec (f ≫ g)).trans ht.symm)).trans
      ((congrArg C.rightModuleQuasiIso.Q.map (fromCycle_natural _ x).symm).trans
        (C.rightModuleQuasiIso.Q.map_comp ..))

/-- The full-faithfulness field for the geometric realization, before
restriction to a perverse heart (X 4214–4220). -/
def degreeZeroYonedaFullyFaithful (C : DGCat k) : (degreeZeroYoneda C).FullyFaithful where
  preimage {a b} f := (derivedYonedaEquiv a (C.coyoneda b)).symm f
  map_preimage := (derivedYonedaEquiv _ _).apply_symm_apply
  preimage_map {a b} f := (derivedYonedaEquiv a (C.coyoneda b)).symm_apply_apply f

end ExoticS4.DGCat
