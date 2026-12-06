module

public import ExoticS4.Lib.Annular.DerivedYoneda
public import ExoticS4.Lib.Interfaces.Gl2Disk

/-!
# Zero and extension cones on the actual meridional tests

For a derived arrow from a represented object, choose a strict cycle and
take its module cone. A candidate geometric representative is equivalent to
one universal cycle tested on the core powers (X 3931–3933, 4214–4222).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular

open CategoryTheory CategoryTheory.Limits DGCat TensorProduct

variable {k : Type} [Field k] {C : DGCat k}

set_option backward.isDefEq.respectTransparency false

private def zeroMap (M N : C.RightModule) : M ⟶ N where
  app _ := ⟨0, by simp, fun _ _ _ _ => zero_mem _⟩
  natural a b f _ := by
    change 0 = (N.act a b).f ((0 : (N.obj b).V) ⊗ₜ[k] f)
    rw [TensorProduct.zero_tmul, map_zero]

/-- The strict zero right module. -/
def zeroModule (C : DGCat k) : C.RightModule where
  obj _ := GComplex.ofModule (k := k) PUnit
  act _ _ := ⟨0, by simp, fun _ _ _ _ => zero_mem _⟩
  act_id _ _ := @Subsingleton.elim PUnit _ _ _
  act_act _ _ _ _ _ _ := rfl

private theorem compZero {L M : C.RightModule} (f : L ⟶ M) (N : C.RightModule) :
    f ≫ zeroMap M N = zeroMap L N := rightModuleHom_ext fun _ _ => rfl

private theorem zeroComp (L : C.RightModule) {M N : C.RightModule} (f : M ⟶ N) :
    zeroMap L M ≫ f = zeroMap L N := rightModuleHom_ext fun a _ => (f.app a).f.map_zero

private theorem compLocalizedZero {L M : C.RightModule}
    (f : C.rightModuleQuasiIso.Q.obj L ⟶ C.rightModuleQuasiIso.Q.obj M) (N : C.RightModule) :
    f ≫ C.rightModuleQuasiIso.Q.map (zeroMap M N) = C.rightModuleQuasiIso.Q.map (zeroMap L N) := by
  induction f using Localization.Construction.hom_induction_fixed_source with
  | id => exact Category.id_comp _
  | comp_map g _ ih => rw [Category.assoc, ← C.rightModuleQuasiIso.Q.map_comp, compZero, ih]
  | comp_wInv w hw _ ih =>
    have h := congrArg C.rightModuleQuasiIso.Q.map (compZero w N)
    rw [C.rightModuleQuasiIso.Q.map_comp] at h
    rw [Category.assoc, ← h, ← Localization.Construction.wIso_hom w hw, Iso.inv_hom_id_assoc, ih]

private theorem localizedZeroComp (L : C.RightModule) {M N : C.RightModule}
    (f : C.rightModuleQuasiIso.Q.obj M ⟶ C.rightModuleQuasiIso.Q.obj N) :
    C.rightModuleQuasiIso.Q.map (zeroMap L M) ≫ f = C.rightModuleQuasiIso.Q.map (zeroMap L N) := by
  induction f using Localization.Construction.hom_induction_fixed_source with
  | id => exact Category.comp_id _
  | comp_map g _ ih => rw [← Category.assoc, ih, ← C.rightModuleQuasiIso.Q.map_comp, zeroComp]
  | comp_wInv w hw _ ih =>
    rw [← Category.assoc, ih, Iso.comp_inv_eq, Localization.Construction.wIso_hom,
      ← C.rightModuleQuasiIso.Q.map_comp, zeroComp]

/-- The zero right module is zero even after adjoining the inverses in the
actual C9 localization (X 4216–4220). -/
def derivedZero (C : DGCat k) := C.rightModuleQuasiIso.Q.obj (zeroModule C)

theorem isZero_derivedZero (C : DGCat k) : IsZero (derivedZero C) := by
  let W := C.rightModuleQuasiIso
  let Z := zeroModule C
  have z : W.Q.map (zeroMap Z Z) = 𝟙 _ :=
    (congrArg W.Q.map (rightModuleHom_ext fun _ _ => @Subsingleton.elim PUnit _ _ _)).trans
      (W.Q.map_id _)
  constructor <;> intro Y <;> obtain ⟨M, rfl⟩ := (Localization.Construction.objEquiv W).surjective Y
    <;> rw [Localization.Construction.objEquiv_apply]
  · exact ⟨⟨⟨W.Q.map (zeroMap Z M)⟩, fun f => by
      exact (Category.id_comp f).symm.trans ((z =≫ f).symm.trans (localizedZeroComp Z f))⟩⟩
  · exact ⟨⟨⟨W.Q.map (zeroMap M Z)⟩, fun f => by
      exact (Category.comp_id f).symm.trans ((f ≫= z).symm.trans (compLocalizedZero f Z))⟩⟩

/-- Universal-element test for geometric representability. A single cycle
has to induce quasi-isomorphisms at every generating power, in all degrees. -/
theorem represents_iff_on_generators {S : Set C.Obj} (gen : C.Generates S)
    (M : C.RightModule) (a : C.Obj) :
    Nonempty (C.derivedRepresentable a ≅ C.rightModuleQuasiIso.Q.obj M) ↔
      ∃ x : ModuleCycle M a, ∀ s ∈ S, ((M.fromCycle a x).app s).QuasiIso := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨x, hx⟩ := exists_fromCycle e.hom
    exact ⟨x, fun s _ => (isIso_localized_iff _).1 (hx ▸ e.isIso_hom) s⟩
  · rintro ⟨x, hx⟩
    exact ⟨Localization.isoOfHom _ C.rightModuleQuasiIso (M.fromCycle a x) (gen _ _ _ hx)⟩

/-- A candidate represents zero exactly when the generating powers see
acyclic Hom into it (X 3931–3933, 4219). -/
theorem represents_zero_iff {S : Set C.Obj} (gen : C.Generates S) (a : C.Obj) :
    IsZero (C.derivedRepresentable a) ↔ ∀ s ∈ S, (C.Hom s a).Acyclic := by
  have hz (b : C.Obj) : Subsingleton ((zeroModule C).obj b).H := by
    let : Subsingleton ((zeroModule C).obj b).V := (inferInstance : Subsingleton PUnit)
    unfold GComplex.H
    infer_instance
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (represents_iff_on_generators gen (zeroModule C) a).1
      ⟨h.iso (isZero_derivedZero C)⟩
    exact fun s hs u => (hx s hs).1 (Subsingleton.elim _ _)
  · intro h
    let x : ModuleCycle (zeroModule C) a := ⟨0, map_zero _, zero_mem _⟩
    have eqv := (represents_iff_on_generators gen (zeroModule C) a).2
      ⟨x, fun s hs => ⟨fun u v _ => (h s hs u).trans (h s hs v).symm,
        fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩
    exact (isZero_derivedZero C).of_iso eqv.some

variable {a : C.Obj} {M : C.RightModule}
  (e : C.derivedRepresentable a ⟶ C.rightModuleQuasiIso.Q.obj M)

/-- A strict chain map for an arbitrary annular derived arrow out of a
representable, including those of positive bar length (X 3982–3996). -/
def extensionMap : C.coyoneda a ⟶ M := M.fromCycle a (exists_fromCycle e).choose

theorem extensionMap_localizes : C.rightModuleQuasiIso.Q.map (extensionMap e) = e :=
  (exists_fromCycle e).choose_spec

/-- The candidate object for the cone of the specified extension class is
tested on the actual power Homs with the differential twisted by that class. -/
theorem represents_extension_iff {S : Set C.Obj} (gen : C.Generates S) (b : C.Obj) :
    Nonempty (C.derivedRepresentable b ≅
      C.rightModuleQuasiIso.Q.obj (RightModule.cone (extensionMap e))) ↔
      ∃ x : ModuleCycle (RightModule.cone (extensionMap e)) b, ∀ s ∈ S,
        (((RightModule.cone (extensionMap e)).fromCycle b x).app s).QuasiIso :=
  represents_iff_on_generators gen _ b

/-- A homogeneous primitive gives the change of coordinates between the
two twisted differentials, fixing the included module pointwise. -/
private def coneShear (x y : ModuleCycle M a) (v : (M.obj a).V)
    (hd : (M.obj a).d v = x.val - y.val) (hv : v ∈ (M.obj a).deg (-1) 0) :
    RightModule.cone (M.fromCycle a x) ⟶ RightModule.cone (M.fromCycle a y) where
  app b :=
    { f := (LinearMap.fst k _ _).prod
        (LinearMap.snd k _ _ + (M.actR b a v).comp (LinearMap.fst k _ _))
      comm := LinearMap.ext fun ⟨u, m⟩ => by
        let p := (GComplex.cone ((M.fromCycle a x).app b)).d (u, m)
        change (p.1, p.2 + M.actR b a v p.1) =
          (GComplex.cone ((M.fromCycle a y).app b)).d (u, m + M.actR b a v u)
        dsimp only [p]
        rw [GComplex.cone_d_apply, GComplex.cone_d_apply]
        refine Prod.ext rfl ?_
        change M.actR b a x.val u + (M.obj b).d m + M.actR b a v (-((C.Hom b a).d u)) =
          M.actR b a y.val u + (M.obj b).d (m + M.actR b a v u)
        rw [map_add, M.d_actR, hd, (M.obj a).sgn_deg (-1) 0 v hv]
        simp [map_sub, map_neg]
        abel
      deg_le h q _ hu := ⟨hu.1, add_mem hu.2
        (M.actR_mem b a hv (h₂ := h + 1) hu.1 (by omega) (by omega))⟩ }
  natural b c f := fun ⟨u, m⟩ => by
    refine Prod.ext ?_ ?_
    · rfl
    change M.actR b c m f + M.actR b a v (C.compL b c a u f) = M.actR b c (m + M.actR c a v u) f
    rw [map_add, LinearMap.add_apply, M.actR_actR]

/-- A different cycle lifting the same derived arrow gives the same cone
up to an isomorphism preserving its specified second map (X 4214–4222). -/
theorem coneIso_of_equal_arrows (x y : ModuleCycle M a)
    (h : C.rightModuleQuasiIso.Q.map (M.fromCycle a x) =
      C.rightModuleQuasiIso.Q.map (M.fromCycle a y)) :
    ∃ i : C.rightModuleQuasiIso.Q.obj (RightModule.cone (M.fromCycle a x)) ≅
        C.rightModuleQuasiIso.Q.obj (RightModule.cone (M.fromCycle a y)),
      C.rightModuleQuasiIso.Q.map (moduleConeInclusion (M.fromCycle a x)) ≫ i.hom =
        C.rightModuleQuasiIso.Q.map (moduleConeInclusion (M.fromCycle a y)) := by
  obtain ⟨w, hw⟩ : ∃ w, (M.obj a).d w = x.val - y.val :=
    (Submodule.Quotient.eq _).1 ((fromCycle_eq_iff x y).1 h)
  obtain ⟨v, hv, hd⟩ := (M.obj a).exists_primitive_of_mem_deg
    (sub_mem x.property.2 y.property.2) w hw
  let s := coneShear x y v hd hv
  have hs : C.rightModuleQuasiIso s := fun b => (s.app b).quasiIso_of_bijective (by
    constructor
    · rintro ⟨u, m⟩ ⟨u', m'⟩ h
      obtain rfl : u = u' := congrArg Prod.fst h
      exact Prod.ext rfl (add_right_cancel (congrArg Prod.snd h))
    · rintro ⟨u, m⟩
      exact ⟨(u, m - M.actR b a v u), Prod.ext rfl (sub_add_cancel _ _)⟩)
  refine ⟨Localization.isoOfHom _ _ s hs, ?_⟩
  change _ ≫ C.rightModuleQuasiIso.Q.map s = _
  rw [← Functor.map_comp]
  exact congrArg _ (rightModuleHom_ext fun b m => Prod.ext rfl
    (show m + M.actR b a v 0 = m by rw [map_zero, add_zero]))

end ExoticS4.Annular
