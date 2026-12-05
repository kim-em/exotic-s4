/-
The bar construction against a representable module: the augmentation and its section.
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarMap

/-!
# `M ⊗^L_C Hom(a, -)` and `M a`

For a right module `M` and an object `a` there are chain maps

* `yonedaUnit M a : M a → M ⊗^L_C Hom(a, -)`, `m ↦ m ⊗ id_a` in bar length zero;
* `yonedaAug M a : M ⊗^L_C Hom(a, -) → M a`, `m ⊗ f ↦ m • f` in bar length zero and zero in
  positive length,

with `yonedaAug ∘ yonedaUnit = 1` (`yonedaAug_unit`).
-/

@[expose] public section

namespace ExoticS4

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

namespace DGCat

variable {C : DGCat k}

theorem yoneda_actL (C : DGCat k) (a b c : C.Obj) (f : (C.Hom b c).V) (g : (C.Hom a b).V) :
    (C.yoneda a).actL b c f g = C.compL a b c f g := rfl

/-- The unit `M a → M ⊗^L_C Hom(a, -)`, `m ↦ m ⊗ id_a`. -/
noncomputable def yonedaUnit (M : C.RightModule) (a : C.Obj) :
    GComplex.Hom (M.obj a) (barTensor M (C.yoneda a)) :=
  barPairWith M (C.yoneda a) a (C.id a) (C.id_closed a) (C.id_deg a)

theorem yonedaUnit_f (M : C.RightModule) (a : C.Obj) (m : (M.obj a).V) :
    (yonedaUnit M a).f m = (barPair M (C.yoneda a) a).f (m ⊗ₜ[k] C.id a) := rfl

open Classical in
/-- The augmentation in bar length zero: `m ⊗ f ↦ m • f`. -/
noncomputable def yonedaAug0 (M : C.RightModule) (a : C.Obj) :
    (layerW M (C.yoneda a).obj).V →ₗ[k] (M.obj a).V :=
  show BarLayerV M (C.yoneda a).obj →ₗ[k] (M.obj a).V from
    DirectSum.toModule k C.Obj (M.obj a).V (fun c => TensorProduct.lift (M.actR a c))

theorem yonedaAug0_gen (M : C.RightModule) (a c : C.Obj) (m : (M.obj c).V)
    (f : (C.Hom a c).V) :
    yonedaAug0 M a (layerGen M (C.yoneda a).obj c m f) = M.actR a c m f := by
  classical
  change DirectSum.toModule k C.Obj (M.obj a).V (fun c => TensorProduct.lift (M.actR a c))
    (DirectSum.lof k C.Obj (fun c => (M.obj c).V ⊗[k] (C.Hom a c).V) c (m ⊗ₜ[k] f)) = _
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]

theorem yonedaAug0_d (M : C.RightModule) (a : C.Obj) (x : (layerW M (C.yoneda a).obj).V) :
    yonedaAug0 M a ((layerW M (C.yoneda a).obj).d x) = (M.obj a).d (yonedaAug0 M a x) := by
  suffices h : yonedaAug0 M a ∘ₗ (layerW M (C.yoneda a).obj).d =
      (M.obj a).d ∘ₗ yonedaAug0 M a from LinearMap.congr_fun h x
  refine layerW_ext fun c m f => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, layerW_d_gen, map_add,
    yonedaAug0_gen, yonedaAug0_gen, yonedaAug0_gen, M.d_actR]

theorem yonedaAug0_outer (M : C.RightModule) (a : C.Obj)
    (x : (layerW M (barStep C (C.yoneda a).obj)).V) :
    yonedaAug0 M a (barOuterW M (C.yoneda a).obj (barFaceZero (C.yoneda a)) x) = 0 := by
  suffices h : yonedaAug0 M a ∘ₗ
      barOuterW M (C.yoneda a).obj (barFaceZero (C.yoneda a)) = 0 from LinearMap.congr_fun h x
  refine layerW_ext₂ fun c c' m f g => ?_
  rw [LinearMap.comp_apply, barOuterW_gen, barFaceZero_gen, barActRightL_gen, map_sub,
    yonedaAug0_gen, yonedaAug0_gen, yoneda_actL, M.actR_actR, sub_self,
    LinearMap.zero_apply]

theorem yonedaAug0_mem (M : C.RightModule) (a : C.Obj) {h q : ℤ}
    {x : (layerW M (C.yoneda a).obj).V} (hx : x ∈ (layerW M (C.yoneda a).obj).deg h q) :
    yonedaAug0 M a x ∈ (M.obj a).deg h q := by
  refine layerW_deg_le (M := M) (W := (C.yoneda a).obj)
    (S := ((M.obj a).deg h q).comap (yonedaAug0 M a)) (fun c h₁ q₁ m f hm hf => ?_) hx
  rw [Submodule.mem_comap, yonedaAug0_gen]
  exact M.actR_mem a c hm hf (by omega) (by omega)

/-- The augmentation on the layer of length `s`. -/
noncomputable def yonedaAugLayer (M : C.RightModule) (a : C.Obj) :
    ∀ s : ℕ, (barLayer M (C.yoneda a) s).V →ₗ[k] (M.obj a).V
  | 0 => yonedaAug0 M a
  | _ + 1 => 0

/-- The augmentation `M ⊗^L_C Hom(a, -) → M a` as a linear map. -/
noncomputable def yonedaAugV (M : C.RightModule) (a : C.Obj) :
    (barTensor M (C.yoneda a)).V →ₗ[k] (M.obj a).V :=
  show (⨁ s : ℕ, (barLayer M (C.yoneda a) s).V) →ₗ[k] (M.obj a).V from
    DirectSum.toModule k ℕ (M.obj a).V (yonedaAugLayer M a)

theorem yonedaAugV_incl (M : C.RightModule) (a : C.Obj) (s : ℕ)
    (x : (barLayer M (C.yoneda a) s).V) :
    yonedaAugV M a (barLayerIncl M (C.yoneda a) s x) = yonedaAugLayer M a s x := by
  change DirectSum.toModule k ℕ (M.obj a).V (yonedaAugLayer M a)
    (DirectSum.lof k ℕ (fun s => (barLayer M (C.yoneda a) s).V) s x) = _
  rw [DirectSum.toModule_lof]

/-- The augmentation `M ⊗^L_C Hom(a, -) → M a`: `m ⊗ f ↦ m • f` in bar length zero, zero in
positive length. -/
noncomputable def yonedaAug (M : C.RightModule) (a : C.Obj) :
    GComplex.Hom (barTensor M (C.yoneda a)) (M.obj a) where
  f := yonedaAugV M a
  comm := by
    refine barTensor_ext fun s x => ?_
    rcases s with _ | _ | s
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, barTensor_d_layerIncl_zero,
        yonedaAugV_incl, yonedaAugV_incl]
      exact yonedaAug0_d M a x
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, barTensor_d_layerIncl_succ, map_add,
        yonedaAugV_incl, yonedaAugV_incl, yonedaAugV_incl]
      exact (congrArg₂ (· + ·) (rfl : yonedaAugLayer M a 1 _ = 0) (yonedaAug0_outer M a x)).trans
        ((add_zero _).trans (map_zero _).symm)
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, barTensor_d_layerIncl_succ, map_add,
        yonedaAugV_incl, yonedaAugV_incl, yonedaAugV_incl]
      exact (add_zero _).trans (map_zero _).symm
  deg_le := fun h q x hx => by
    refine barTensor_deg_le (S := ((M.obj a).deg h q).comap (yonedaAugV M a))
      (fun s y hy => ?_) hx
    rw [Submodule.mem_comap, yonedaAugV_incl]
    rcases s with _ | s
    · exact yonedaAug0_mem M a hy
    · exact zero_mem _

/-- The augmentation is a retraction of the unit. -/
theorem yonedaAug_unit (M : C.RightModule) (a : C.Obj) (m : (M.obj a).V) :
    (yonedaAug M a).f ((yonedaUnit M a).f m) = m := by
  rw [yonedaUnit_f, barPair_tmul]
  exact (yonedaAugV_incl M a 0 _).trans
    ((yonedaAug0_gen M a a m (C.id a)).trans (M.actR_id a m))

end DGCat

end ExoticS4
