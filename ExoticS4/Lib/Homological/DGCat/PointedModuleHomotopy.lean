/-
The primitive of the negative component of the page unit (X l.8143–8145).
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarAcyclic

/-!
# Homotopy of a pointed unit

The signed action of a primitive gives the module homotopy at the unit and
its extension to every bar length.
-/

@[expose] public section

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [CommRing k] {C : DGCat k}

/-- A coboundary at the pointing object gives a null-homotopy of its tested
unit in every bar length. On representable arrows the odd homotopy is
`f ↦ (sgn f) • y`, with `d y = x` (X l.8143–8145). -/
theorem LeftModule.barMap_ofElement_mapH_eq_zero (L : C.LeftModule) (a : C.Obj)
    (x : (L.obj a).V) (hx : (L.obj a).d x = 0) (hdeg : x ∈ (L.obj a).deg 0 0)
    (hclass : (L.obj a).cls x hx = 0) (T : C.RightModule)
    (ξ : (barTensor T (C.yoneda a)).H) : (barMap T (L.ofElement a x hx hdeg)).mapH ξ = 0 := by
  obtain ⟨z, hz⟩ := (cls_eq_zero_iff_exists _ _ _).mp hclass
  obtain ⟨y, _, hy⟩ := (L.obj a).exists_primitive_of_mem_deg hdeg z hz
  let s (b : C.Obj) : (C.Hom a b).V →ₗ[k] (L.obj b).V :=
    (LinearMap.flip (L.actL a b) y).comp (C.Hom a b).sgn
  have hact (b c : C.Obj) (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
      s c (C.compL a b c g f) = L.actL b c (par true _ g) (s b f) := by
    simp only [s, LinearMap.comp_apply, LinearMap.flip_apply, C.sgn_compL,
      L.actL_actL, par_true]
  have hdiff (b : C.Obj) (f : (C.Hom a b).V) :
      (L.obj b).d (s b f) - sg true • s b ((C.Hom a b).d f) =
        ((L.ofElement a x hx hdeg).app b).f f := by
    simp [s, L.d_actL, GComplex.d_sgn, GComplex.sgn_sgn, hy, L.ofElement_app]
  obtain ⟨t, ht, rfl⟩ := exists_cls ξ
  rw [Hom.mapH_cls, cls_eq_zero_iff_exists]
  refine ⟨barMapV true T (L := C.yoneda a) (L' := L) s t, ?_⟩
  simpa only [ht, map_zero, smul_zero, sub_zero, Bool.not_true, barMap_f] using
    barMapV_d true T (L := C.yoneda a) (L' := L) s
      (fun b => ((L.ofElement a x hx hdeg).app b).f) hact hdiff t

end ExoticS4.DGCat
