/-
The bar construction against a representable module: the augmentation and its section.
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarMap
public import ExoticS4.Lib.Homological.Cohomology

/-!
# `M ⊗^L_C Hom(a, -)` and `M a`

For a right module `M` and an object `a` there are chain maps

* `yonedaUnit M a : M a → M ⊗^L_C Hom(a, -)`, `m ↦ m ⊗ id_a` in bar length zero;
* `yonedaAug M a : M ⊗^L_C Hom(a, -) → M a`, `m ⊗ f ↦ m • f` in bar length zero and zero in
  positive length,

with `yonedaAug ∘ yonedaUnit = 1` (`yonedaAug_unit`), and a contracting homotopy `yonedaK` with
`D K + K D = 1 - yonedaUnit ∘ yonedaAug` (`yonedaK_spec`). Hence both maps are
quasi-isomorphisms (`yonedaUnit_quasiIso`, `yonedaAug_quasiIso`), over any commutative ring.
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

/-! ### The contracting homotopy

`K (m ⊗ sa₁ ⊗ ⋯ ⊗ sa_s ⊗ f) = ± m ⊗ sa₁ ⊗ ⋯ ⊗ sa_s ⊗ sf ⊗ id_a` satisfies
`D K + K D = 1 - yonedaUnit ∘ yonedaAug` (`yonedaK_spec`): the extra degeneracy of the bar
construction. -/

/-- One step of contraction: if `step b ∘ G + g ∘ b = 1` on `Φ W`, with `G = mapStep true g`,
then the same holds one level up. -/
theorem contract_step (W : C.Obj → GComplex k) (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V)
    (g : ∀ c, (W c).V →ₗ[k] (barStep C W c).V)
    (h : ∀ c t, barFaceStep C W b c (mapStep true g c t) + g c (b c t) = t) (c : C.Obj)
    (t : (barStep C (barStep C W) c).V) :
    barFaceStep C (barStep C W) (barFaceStep C W b) c (mapStep true (mapStep true g) c t) +
      mapStep true g c (barFaceStep C W b c t) = t := by
  suffices h' : barFaceStep C (barStep C W) (barFaceStep C W b) c ∘ₗ
      mapStep true (mapStep true g) c + mapStep true g c ∘ₗ barFaceStep C W b c = LinearMap.id
    from LinearMap.congr_fun h' t
  refine barStep_ext fun c' a t => ?_
  have h1 := h c' t
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
    mapStep_gen, barFaceStep_gen, barFaceStep_gen, map_sub, mapStep_mul, mapStep_gen]
  simp only [spar_true, par_true, map_neg, LinearMap.neg_apply, GComplex.sgn_sgn, neg_neg,
    sub_neg_eq_add]
  rw [← eq_sub_iff_add_eq] at h1
  rw [h1, map_sub]
  abel

/-- The contraction for the outer faces, in positive bar length. -/
theorem contract_outer (M : C.RightModule) (W : C.Obj → GComplex k)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V) (g : ∀ c, (W c).V →ₗ[k] (barStep C W c).V)
    (h : ∀ c t, barFaceStep C W b c (mapStep true g c t) + g c (b c t) = t)
    (x : (layerW M (barStep C W)).V) :
    barOuterW M (barStep C W) (barFaceStep C W b) (mapLayerW true M (mapStep true g) x) +
      mapLayerW true M g (barOuterW M W b x) = x := by
  suffices h' : barOuterW M (barStep C W) (barFaceStep C W b) ∘ₗ
      mapLayerW true M (mapStep true g) + mapLayerW true M g ∘ₗ barOuterW M W b = LinearMap.id
    from LinearMap.congr_fun h' x
  refine layerW_ext₂ fun c c' m a t => ?_
  have h1 := h c (barGen C W c c' a t)
  rw [← eq_sub_iff_add_eq] at h1
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
    mapLayerW_gen, barOuterW_gen, barOuterW_gen, map_sub, mapLayerW_gen, h1, mapStep_gen,
    barActRightL_gen, barActRightL_gen, mapLayerW_gen]
  simp only [spar_true, par_true, map_neg, LinearMap.neg_apply, GComplex.sgn_sgn, map_sub,
    M.sgn_actR]
  abel

variable (C) in
/-- `η f = sf ⊗ id_a`. -/
noncomputable def yonedaEta (a c : C.Obj) :
    (C.Hom a c).V →ₗ[k] (barStep C (C.yoneda a).obj c).V :=
  (barGen C (C.yoneda a).obj c a).flip (C.id a)

theorem yonedaEta_apply (a c : C.Obj) (f : (C.Hom a c).V) :
    yonedaEta C a c f = barGen C (C.yoneda a).obj c a f (C.id a) := rfl

theorem yonedaEta_d (a c : C.Obj) (f : (C.Hom a c).V) :
    (barStep C (C.yoneda a).obj c).d (yonedaEta C a c f) -
      sg true • yonedaEta C a c ((C.Hom a c).d f) = 0 := by
  rw [yonedaEta_apply, yonedaEta_apply, barStep_d_gen, C.id_closed, map_zero, sub_zero,
    sg_true, neg_smul, one_smul, sub_neg_eq_add, neg_add_cancel]

/-- The contraction on `barT`. -/
noncomputable def yonedaH (C : DGCat k) (a : C.Obj) :
    ∀ (s : ℕ) (c : C.Obj), (barT (C.yoneda a) s c).V →ₗ[k] (barT (C.yoneda a) (s + 1) c).V
  | 0 => yonedaEta C a
  | s + 1 => mapStep true (yonedaH C a s)

theorem yonedaH_d (a : C.Obj) : ∀ (s : ℕ) (c : C.Obj) (t : (barT (C.yoneda a) s c).V),
    (barT (C.yoneda a) (s + 1) c).d (yonedaH C a s c t) -
      sg true • yonedaH C a s c ((barT (C.yoneda a) s c).d t) =
        (0 : (barT (C.yoneda a) s c).V →ₗ[k] (barT (C.yoneda a) (s + 1) c).V) t
  | 0 => fun c f => yonedaEta_d a c f
  | s + 1 => fun c t =>
    (mapStep_d true (yonedaH C a s) (fun _ => 0) (yonedaH_d a s) c t).trans
      (mapStep_zero _ c t)

theorem yonedaH_face_zero (a c : C.Obj) (f : (C.Hom a c).V) :
    barFaceZero (C.yoneda a) c (yonedaEta C a c f) = f := by
  rw [yonedaEta_apply, barFaceZero_gen, yoneda_actL, C.compL_id]

theorem yonedaH_face : ∀ (s : ℕ) (a c : C.Obj) (t : (barT (C.yoneda a) (s + 1) c).V),
    barFace (C.yoneda a) (s + 1) c (yonedaH C a (s + 1) c t) +
      yonedaH C a s c (barFace (C.yoneda a) s c t) = t
  | 0 => fun a c t => by
    suffices h' : barFaceStep C (C.yoneda a).obj (barFaceZero (C.yoneda a)) c ∘ₗ
        mapStep true (yonedaEta C a) c + yonedaEta C a c ∘ₗ barFaceZero (C.yoneda a) c =
          LinearMap.id from LinearMap.congr_fun h' t
    refine barStep_ext fun c' b f => ?_
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
      mapStep_gen, barFaceStep_gen, yonedaH_face_zero, barFaceZero_gen, yonedaEta_apply,
      yonedaEta_apply, barMulL_gen, yoneda_actL]
    simp only [spar_true, map_neg, LinearMap.neg_apply, GComplex.sgn_sgn, neg_neg]
    abel
  | s + 1 => fun a c t =>
    contract_step (barT (C.yoneda a) s) (barFace (C.yoneda a) s) (yonedaH C a s)
      (yonedaH_face s a) c t

/-- The contraction on the layer of length `s`. -/
noncomputable def yonedaKLayer (M : C.RightModule) (a : C.Obj) (s : ℕ) :
    (barLayer M (C.yoneda a) s).V →ₗ[k] (barLayer M (C.yoneda a) (s + 1)).V :=
  mapLayerW true M (yonedaH C a s)

theorem yonedaKLayer_d (M : C.RightModule) (a : C.Obj) (s : ℕ)
    (y : (barLayer M (C.yoneda a) s).V) :
    (barLayer M (C.yoneda a) (s + 1)).d (yonedaKLayer M a s y) +
      yonedaKLayer M a s ((barLayer M (C.yoneda a) s).d y) = 0 := by
  have h := mapLayerW_d true M (yonedaH C a s) (fun _ => 0) (yonedaH_d a s) y
  rw [sg_true, neg_smul, one_smul, sub_neg_eq_add] at h
  exact h.trans (mapLayerW_zero _ M y)

theorem yonedaKLayer_outer_succ (M : C.RightModule) (a : C.Obj) (s : ℕ)
    (y : (barLayer M (C.yoneda a) (s + 1)).V) :
    barOuter M (C.yoneda a) (s + 1) (yonedaKLayer M a (s + 1) y) +
      yonedaKLayer M a s (barOuter M (C.yoneda a) s y) = y :=
  contract_outer M (barT (C.yoneda a) s) (barFace (C.yoneda a) s) (yonedaH C a s)
    (yonedaH_face s a) y

/-- The unit in bar length zero: `m ↦ m ⊗ id_a`. -/
noncomputable def yonedaUnit0 (M : C.RightModule) (a : C.Obj) :
    (M.obj a).V →ₗ[k] (layerW M (C.yoneda a).obj).V :=
  (layerGen M (C.yoneda a).obj a).flip (C.id a)

theorem yonedaKLayer_outer_zero (M : C.RightModule) (a : C.Obj)
    (y : (layerW M (C.yoneda a).obj).V) :
    barOuterW M (C.yoneda a).obj (barFaceZero (C.yoneda a))
        (mapLayerW true M (yonedaEta C a) y) =
      y - yonedaUnit0 M a (yonedaAug0 M a y) := by
  suffices h' : barOuterW M (C.yoneda a).obj (barFaceZero (C.yoneda a)) ∘ₗ
      mapLayerW true M (yonedaEta C a) = LinearMap.id - yonedaUnit0 M a ∘ₗ yonedaAug0 M a
    from LinearMap.congr_fun h' y
  refine layerW_ext fun c m f => ?_
  rw [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
    mapLayerW_gen, barOuterW_gen, yonedaH_face_zero, yonedaEta_apply, barActRightL_gen,
    yonedaAug0_gen, par_true, GComplex.sgn_sgn]
  rfl

/-- The contracting homotopy of `M ⊗^L_C Hom(a, -)`. -/
noncomputable def yonedaK (M : C.RightModule) (a : C.Obj) :
    (barTensor M (C.yoneda a)).V →ₗ[k] (barTensor M (C.yoneda a)).V :=
  show (⨁ s : ℕ, (barLayer M (C.yoneda a) s).V) →ₗ[k] (barTensor M (C.yoneda a)).V from
    DirectSum.toModule k ℕ _
      (fun s => barLayerIncl M (C.yoneda a) (s + 1) ∘ₗ yonedaKLayer M a s)

theorem yonedaK_incl (M : C.RightModule) (a : C.Obj) (s : ℕ)
    (y : (barLayer M (C.yoneda a) s).V) :
    yonedaK M a (barLayerIncl M (C.yoneda a) s y) =
      barLayerIncl M (C.yoneda a) (s + 1) (yonedaKLayer M a s y) := by
  change DirectSum.toModule k ℕ _
      (fun s => barLayerIncl M (C.yoneda a) (s + 1) ∘ₗ yonedaKLayer M a s)
    (DirectSum.lof k ℕ (fun s => (barLayer M (C.yoneda a) s).V) s y) = _
  rw [DirectSum.toModule_lof, LinearMap.comp_apply]

theorem yonedaUnit_aug_incl_zero (M : C.RightModule) (a : C.Obj)
    (y : (barLayer M (C.yoneda a) 0).V) :
    (yonedaUnit M a).f ((yonedaAug M a).f (barLayerIncl M (C.yoneda a) 0 y)) =
      barLayerIncl M (C.yoneda a) 0 (yonedaUnit0 M a (yonedaAug0 M a y)) := by
  change (yonedaUnit M a).f (yonedaAugV M a (barLayerIncl M (C.yoneda a) 0 y)) = _
  rw [yonedaAugV_incl, yonedaUnit_f, barPair_tmul]
  rfl

theorem yonedaAug_incl_succ (M : C.RightModule) (a : C.Obj) (s : ℕ)
    (y : (barLayer M (C.yoneda a) (s + 1)).V) :
    (yonedaAug M a).f (barLayerIncl M (C.yoneda a) (s + 1) y) = 0 :=
  yonedaAugV_incl M a (s + 1) y

/-- **Extra degeneracy.** `D K + K D = 1 - yonedaUnit ∘ yonedaAug`. -/
theorem yonedaK_spec (M : C.RightModule) (a : C.Obj) (x : (barTensor M (C.yoneda a)).V) :
    (barTensor M (C.yoneda a)).d (yonedaK M a x) +
      yonedaK M a ((barTensor M (C.yoneda a)).d x) =
        x - (yonedaUnit M a).f ((yonedaAug M a).f x) := by
  suffices h : (barTensor M (C.yoneda a)).d ∘ₗ yonedaK M a +
      yonedaK M a ∘ₗ (barTensor M (C.yoneda a)).d =
        LinearMap.id - (yonedaUnit M a).f ∘ₗ (yonedaAug M a).f from LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  rcases s with _ | s
  · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, yonedaK_incl, barTensor_d_layerIncl_succ,
      barTensor_d_layerIncl_zero, yonedaK_incl, yonedaUnit_aug_incl_zero, add_right_comm,
      ← map_add, yonedaKLayer_d, map_zero, zero_add]
    exact (congrArg (barLayerIncl M (C.yoneda a) 0) (yonedaKLayer_outer_zero M a y)).trans
      (map_sub _ _ _)
  · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, yonedaK_incl, barTensor_d_layerIncl_succ,
      barTensor_d_layerIncl_succ, map_add, yonedaK_incl, yonedaK_incl, yonedaAug_incl_succ,
      map_zero, sub_zero, add_add_add_comm, ← map_add, ← map_add, yonedaKLayer_d, map_zero,
      zero_add, yonedaKLayer_outer_succ]

/-! ### Consequences on cohomology -/

theorem yonedaAug_mapH_unit (M : C.RightModule) (a : C.Obj) (ξ : (M.obj a).H) :
    (yonedaAug M a).mapH ((yonedaUnit M a).mapH ξ) = ξ := by
  rw [← GComplex.Hom.mapH_comp,
    GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id (M.obj a)) (yonedaAug_unit M a),
    GComplex.Hom.mapH_id]

theorem yonedaUnit_mapH_aug (M : C.RightModule) (a : C.Obj)
    (ξ : (barTensor M (C.yoneda a)).H) :
    (yonedaUnit M a).mapH ((yonedaAug M a).mapH ξ) = ξ := by
  obtain ⟨z, hz, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  refine (GComplex.cls_eq_of_sub_eq_d _ hz _ (yonedaK M a z) ?_).symm
  have h := yonedaK_spec M a z
  rw [hz, map_zero, add_zero] at h
  exact h

/-- `M a → M ⊗^L_C Hom(a, -)`, `m ↦ m ⊗ id_a`, is a quasi-isomorphism. -/
theorem yonedaUnit_quasiIso (M : C.RightModule) (a : C.Obj) : (yonedaUnit M a).QuasiIso :=
  ⟨Function.LeftInverse.injective (yonedaAug_mapH_unit M a),
    Function.RightInverse.surjective (yonedaUnit_mapH_aug M a)⟩

/-- The augmentation `M ⊗^L_C Hom(a, -) → M a` is a quasi-isomorphism. -/
theorem yonedaAug_quasiIso (M : C.RightModule) (a : C.Obj) : (yonedaAug M a).QuasiIso :=
  ⟨Function.LeftInverse.injective (yonedaUnit_mapH_aug M a),
    Function.RightInverse.surjective (yonedaAug_mapH_unit M a)⟩

end DGCat

end ExoticS4
