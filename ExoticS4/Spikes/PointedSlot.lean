module

public import ExoticS4.Lib.Homological.DGCat.BarCone

/-!
# The negative component of the pointed sewing bar

In X 8116–8127, 8139–8145 the negative projection of the empty filling vanishes in
cohomology. A primitive of this projection gives a homotopy before and after testing
the map from the representable. Use the same sign on the shifted free generator of its cone.
-/

@[expose] public section

namespace ExoticS4.Spikes.PointedSlot

open DGCat

variable {k : Type} [CommRing k] {C : DGCat k} (L : C.LeftModule) (a : C.Obj)

/-- The homotopy on the representable takes a homogeneous arrow to its signed action on
the primitive of the negative vacuum component (X 8143–8145). -/
def primitiveAction (y : (L.obj a).V) (b : C.Obj) : (C.Hom a b).V →ₗ[k] (L.obj b).V :=
  (LinearMap.flip (L.actL a b) y).comp (C.Hom a b).sgn

/-- The sign makes the homotopy compatible with the last bar face (X 7997–8000, 8144). -/
theorem primitiveAction_natural (y : (L.obj a).V) (b c : C.Obj)
    (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    primitiveAction L a y c (C.compL a b c g f) =
      L.actL b c ((C.Hom b c).sgn g) (primitiveAction L a y b f) := by
  simp only [primitiveAction, LinearMap.comp_apply, LinearMap.flip_apply, C.sgn_compL, L.actL_actL]

/-- Differential of the correction on the shifted free summand of the unit cone
(X 8139–8145). -/
theorem primitiveAction_d (y : (L.obj a).V) (b : C.Obj) (f : (C.Hom a b).V) :
    (L.obj b).d (primitiveAction L a y b f) + primitiveAction L a y b ((C.Hom a b).d f) =
      L.actL a b f ((L.obj a).d y) := by
  simp [primitiveAction, L.d_actL, GComplex.d_sgn, GComplex.sgn_sgn]

/-- Apply the odd primitive action at the coefficient of a tested bar (X 8144–8145). -/
noncomputable def barPrimitive (y : (L.obj a).V) (T : C.RightModule) :
    (barTensor T (C.yoneda a)).V →ₗ[k] (barTensor T L).V :=
  barMapV true T (L := C.yoneda a) (L' := L) (primitiveAction L a y)

/-- On a length-one word ending in the free generator, the shifted bar letter contributes
the extra minus sign (X 252–256, 8144–8145). -/
theorem barPrimitive_one (y : (L.obj a).V) (T : C.RightModule) (b : C.Obj)
    (m : (T.obj b).V) (g : (C.Hom a b).V) :
    barPrimitive L a y T (barLayerIncl T (C.yoneda a) 1
      (layerGen T (barStep C (C.yoneda a).obj) b m
        (barGen C (C.yoneda a).obj b a g (C.id a)))) =
      barLayerIncl T L 1 (layerGen T (barStep C L.obj) b ((T.obj b).sgn m)
        (barGen C L.obj b a (-(C.Hom a b).sgn g) y)) := by
  refine (barMapV_incl true T (L := C.yoneda a) (L' := L) (primitiveAction L a y) 1 _).trans ?_
  refine congrArg (barLayerIncl T L 1) ((mapLayerW_gen true T
    (mapStep true (W := (C.yoneda a).obj) (W' := L.obj) (primitiveAction L a y)) b m _).trans ?_)
  simp only [mapStep_gen, par_true, spar_true, primitiveAction, LinearMap.comp_apply,
    LinearMap.flip_apply, C.sgn_id, L.id_actL]

/-- The bar homotopy lowers homological degree by one and preserves quantum degree
(X 8139–8145). -/
theorem barPrimitive_mem (y : (L.obj a).V) (hy : y ∈ (L.obj a).deg (-1) 0)
    (T : C.RightModule) {h q : ℤ} {z : (barTensor T (C.yoneda a)).V}
    (hz : z ∈ (barTensor T (C.yoneda a)).deg h q) :
    barPrimitive L a y T z ∈ (barTensor T L).deg (h + -1) q :=
  barMapV_deg true (-1) T (L := C.yoneda a) (L' := L) (primitiveAction L a y)
    (fun b _ q _ hf ↦ L.actL_mem a b ((C.Hom a b).sgn_mem hf) hy rfl (add_zero q))
    h q z hz

/-- A zero vacuum class in a sector gives one homogeneous primitive working for *every*
right test and bar length, including the attaching faces (X 8126, 8139–8145). -/
theorem exists_barPrimitive (x : (L.obj a).V) (hx : (L.obj a).d x = 0)
    (hdeg : x ∈ (L.obj a).deg 0 0) (hclass : (L.obj a).cls x hx = 0) :
    ∃ y ∈ (L.obj a).deg (-1) 0, (L.obj a).d y = x ∧
      ∀ (T : C.RightModule) (z : (barTensor T (C.yoneda a)).V),
        (barTensor T L).d (barPrimitive L a y T z) +
            barPrimitive L a y T ((barTensor T (C.yoneda a)).d z) =
          (barMap T (L.ofElement a x hx hdeg)).f z := by
  obtain ⟨v, hv⟩ := (GComplex.cls_eq_zero_iff_exists _ _ _).mp hclass
  obtain ⟨y, hydeg, hy⟩ := (L.obj a).exists_primitive_of_mem_deg hdeg v hv
  refine ⟨y, hydeg, hy, fun T z ↦ ?_⟩
  simpa only [barPrimitive, sg_true, neg_smul, one_smul, sub_neg_eq_add, Bool.not_true,
    barMap_f] using barMapV_d true T (L := C.yoneda a) (L' := L) (primitiveAction L a y)
      (fun b ↦ ((L.ofElement a x hx hdeg).app b).f) (primitiveAction_natural L a y)
      (fun b f ↦ by
        simpa only [sg_true, neg_smul, one_smul, sub_neg_eq_add] using
          (primitiveAction_d L a y b f).trans
            ((congrArg (L.actL a b f) hy).trans (L.ofElement_app a x hx hdeg b f).symm)) z

end ExoticS4.Spikes.PointedSlot
