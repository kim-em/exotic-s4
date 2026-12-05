/-
The right co-Yoneda unit of bar composition, Route S K.0.
Paper F l.214-216, 606-662; X l.253-258.
-/
module

public import ExoticS4.Lib.Strict.BarUnit

/-!
# The right unit

Evaluation `Hom(-,a) ⊗ᶫ L → L(a)` is zero in positive bar length.
Inserting the identity at the first endpoint gives its contracting homotopy.
All constructions use the existing direct-sum bar and allow arbitrary arrow
degrees over any commutative coefficient ring.
-/

@[expose] public section
namespace ExoticS4.DGCat
open TensorProduct DirectSum
variable {k : Type} [CommRing k] {C : DGCat k}

/-- The right representable action is composition. -/
theorem coyoneda_actR (C : DGCat k) (a b c : C.Obj)
    (f : (C.Hom c a).V) (g : (C.Hom b c).V) :
    (C.coyoneda a).actR b c f g = C.compL b c a f g := rfl

open Classical in
/-- Evaluation on length zero, `f ⊗ x ↦ f • x`. -/
noncomputable def coyonedaAug0 (L : C.LeftModule) (a : C.Obj) :
    (layerW (C.coyoneda a) L.obj).V →ₗ[k] (L.obj a).V :=
  DirectSum.toModule k C.Obj (L.obj a).V (fun c => TensorProduct.lift (L.actL c a))

open Classical in
/-- Evaluation on a pure length-zero input. -/
theorem coyonedaAug0_gen (L : C.LeftModule) (a c : C.Obj)
    (f : ((C.coyoneda a).obj c).V) (x : (L.obj c).V) :
    coyonedaAug0 L a (layerGen (C.coyoneda a) L.obj c f x) = L.actL c a f x := by
  change DirectSum.toModule k C.Obj (L.obj a).V (fun c => TensorProduct.lift (L.actL c a))
    (DirectSum.lof k C.Obj (fun c => (C.Hom c a).V ⊗[k] (L.obj c).V) c (f ⊗ₜ x)) = _
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]

/-- Insert an identity before the first (now suspended) arrow, with a minus sign. -/
noncomputable def coyonedaExtra (a : C.Obj) (W : C.Obj → GComplex k) :
    (layerW (C.coyoneda a) W).V →ₗ[k]
      (layerW (C.coyoneda a) (barStep C W)).V :=
  show BarLayerV (C.coyoneda a) W →ₗ[k] BarLayerV (C.coyoneda a) (barStep C W) from
    -layerGen (C.coyoneda a) (barStep C W) a (C.id a)

/-- Formula for the extra degeneracy. -/
theorem coyonedaExtra_gen (a c : C.Obj) (W : C.Obj → GComplex k)
    (f : ((C.coyoneda a).obj c).V) (x : (W c).V) :
    coyonedaExtra a W (layerGen (C.coyoneda a) W c f x) =
      -layerGen (C.coyoneda a) (barStep C W) a (C.id a) (barGen C W a c f x) := rfl

/-- Evaluation commutes with the internal differential. -/
theorem coyonedaAug0_d (L : C.LeftModule) (a : C.Obj) :
    coyonedaAug0 L a ∘ₗ (layerW (C.coyoneda a) L.obj).d =
      (L.obj a).d ∘ₗ coyonedaAug0 L a :=
  layerW_ext fun c f x => by
    simp only [LinearMap.comp_apply, layerW_d_gen (C.coyoneda a), map_add, coyonedaAug0_gen L a,
      LeftModule.d_actL]

/-- Evaluation kills the boundary of length one. -/
theorem coyonedaAug0_outer (L : C.LeftModule) (a : C.Obj) :
    coyonedaAug0 L a ∘ₗ barOuterW (C.coyoneda a) L.obj (barFaceZero L) = 0 :=
  layerW_ext₂ fun c c' f g x => by
    simp only [LinearMap.comp_apply, barOuterW_gen (C.coyoneda a), barFaceZero_gen,
      barActRightL_gen (C.coyoneda a), map_sub, coyonedaAug0_gen L a,
      coyoneda_actR C a, LeftModule.actL_actL, sub_self, LinearMap.zero_apply]

/-- The extra degeneracy anticommutes with the internal differential. -/
theorem coyonedaExtra_d (a : C.Obj) (W : C.Obj → GComplex k) :
    (layerW (C.coyoneda a) (barStep C W)).d ∘ₗ coyonedaExtra a W +
      coyonedaExtra a W ∘ₗ (layerW (C.coyoneda a) W).d = 0 :=
  layerW_ext fun c f x => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, coyonedaExtra_gen a,
      map_neg, layerW_d_gen (C.coyoneda a), barStep_d_gen, map_add, C.id_closed, C.sgn_id,
      map_zero, zero_add, map_sub, LinearMap.zero_apply]
    abel

/-- The identity insertion at length zero. -/
noncomputable def coyonedaUnit0 (L : C.LeftModule) (a : C.Obj) :
    (L.obj a).V →ₗ[k] (layerW (C.coyoneda a) L.obj).V :=
  layerGen (C.coyoneda a) L.obj a (C.id a)

/-- Evaluation followed by identity insertion is the missing face at length zero. -/
theorem coyonedaExtra_outer_zero (L : C.LeftModule) (a : C.Obj) :
    barOuterW (C.coyoneda a) L.obj (barFaceZero L) ∘ₗ coyonedaExtra a L.obj =
      LinearMap.id - coyonedaUnit0 L a ∘ₗ coyonedaAug0 L a :=
  layerW_ext fun c f x => by
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      coyonedaExtra_gen a, map_neg, barOuterW_gen (C.coyoneda a),
      barFaceZero_gen, barActRightL_gen (C.coyoneda a), C.sgn_id,
      coyoneda_actR C a, C.id_compL, coyonedaAug0_gen L a, coyonedaUnit0, neg_sub]

/-- The adjacent extra degeneracies cancel all interior faces. -/
theorem coyonedaExtra_outer_succ (a : C.Obj) (W : C.Obj → GComplex k)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V) :
    barOuterW (C.coyoneda a) (barStep C W) (barFaceStep C W b) ∘ₗ
        coyonedaExtra a (barStep C W) +
      coyonedaExtra a W ∘ₗ barOuterW (C.coyoneda a) W b = LinearMap.id :=
  layerW_ext₂ fun c c' f g x => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      coyonedaExtra_gen a, map_neg, barOuterW_gen (C.coyoneda a),
      barFaceStep_gen, barActRightL_gen (C.coyoneda a), C.sgn_id,
      coyoneda_actR C a, C.id_compL, barMulL_gen, map_sub]
    abel

/-- Evaluation on a layer, zero in positive length. -/
noncomputable def coyonedaAugLayer (L : C.LeftModule) (a : C.Obj) :
    ∀ s : ℕ, (barLayer (C.coyoneda a) L s).V →ₗ[k] (L.obj a).V
  | 0 => coyonedaAug0 L a
  | _ + 1 => 0

/-- Evaluation on the direct sum of bar lengths. -/
noncomputable def coyonedaAugV (L : C.LeftModule) (a : C.Obj) :
    (barTensor (C.coyoneda a) L).V →ₗ[k] (L.obj a).V :=
  show (⨁ s : ℕ, (barLayer (C.coyoneda a) L s).V) →ₗ[k] (L.obj a).V from
    DirectSum.toModule k ℕ _ (coyonedaAugLayer L a)

/-- Evaluation restricts to the specified layer. -/
theorem coyonedaAugV_incl (L : C.LeftModule) (a : C.Obj) (s : ℕ)
    (x : (barLayer (C.coyoneda a) L s).V) :
    coyonedaAugV L a (barLayerIncl (C.coyoneda a) L s x) = coyonedaAugLayer L a s x :=
  DirectSum.toModule_lof _ _ _

/-- Evaluation preserves both gradings on length zero. -/
theorem coyonedaAug0_mem (L : C.LeftModule) (a : C.Obj) {h q : ℤ}
    {x : (layerW (C.coyoneda a) L.obj).V}
    (hx : x ∈ (layerW (C.coyoneda a) L.obj).deg h q) :
    coyonedaAug0 L a x ∈ (L.obj a).deg h q :=
  layerW_deg_le (S := ((L.obj a).deg h q).comap (coyonedaAug0 L a))
    (fun c h₁ q₁ f y hf hy =>
      show coyonedaAug0 L a (layerGen (C.coyoneda a) L.obj c f y) ∈ (L.obj a).deg h q from
        (coyonedaAug0_gen L a c f y).symm ▸ L.actL_mem c a hf hy (by omega) (by omega)) hx

/-- The right co-Yoneda augmentation as a chain map (F l.214-216, 662). -/
noncomputable def coyonedaAug (L : C.LeftModule) (a : C.Obj) :
    GComplex.Hom (barTensor (C.coyoneda a) L) (L.obj a) where
  f := coyonedaAugV L a
  comm := by
    refine barTensor_ext fun s x => ?_
    rcases s with _ | _ | s
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, barTensor_d_layerIncl_zero (C.coyoneda a),
        coyonedaAugV_incl, coyonedaAugV_incl]
      exact LinearMap.congr_fun (coyonedaAug0_d L a) x
    · simp only [LinearMap.comp_apply, barTensor_d_layerIncl_succ (C.coyoneda a),
        map_add, coyonedaAugV_incl, coyonedaAugLayer, LinearMap.zero_apply, zero_add,
        map_zero]
      exact LinearMap.congr_fun (coyonedaAug0_outer L a) x
    · simp only [LinearMap.comp_apply, barTensor_d_layerIncl_succ (C.coyoneda a),
        map_add, coyonedaAugV_incl, coyonedaAugLayer, LinearMap.zero_apply, add_zero, map_zero]
  deg_le := fun h q x hx => by
    refine barTensor_deg_le (S := ((L.obj a).deg h q).comap (coyonedaAugV L a))
      (fun s y hy => ?_) hx
    rw [Submodule.mem_comap, coyonedaAugV_incl]
    cases s with
    | zero => exact coyonedaAug0_mem L a hy
    | succ s => exact zero_mem _

/-- The section commutes with internal differentials. -/
theorem coyonedaUnit0_d (L : C.LeftModule) (a : C.Obj) :
    coyonedaUnit0 L a ∘ₗ (L.obj a).d =
      (layerW (C.coyoneda a) L.obj).d ∘ₗ coyonedaUnit0 L a :=
  LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, coyonedaUnit0, layerW_d_gen (C.coyoneda a),
      C.id_closed, C.sgn_id, map_zero, LinearMap.zero_apply, zero_add]

/-- The co-Yoneda section at length zero, `x ↦ id ⊗ x`. -/
noncomputable def coyonedaUnit (L : C.LeftModule) (a : C.Obj) :
    GComplex.Hom (L.obj a) (barTensor (C.coyoneda a) L) where
  f := barLayerIncl (C.coyoneda a) L 0 ∘ₗ coyonedaUnit0 L a
  comm := LinearMap.ext fun x =>
    (congrArg (barLayerIncl (C.coyoneda a) L 0)
      (LinearMap.congr_fun (coyonedaUnit0_d L a) x)).trans
        (barTensor_d_layerIncl_zero (C.coyoneda a) L _).symm
  deg_le := fun h q x hx => barLayerIncl_mem (C.coyoneda a) L 0
    (layerGen_mem (C.coyoneda a) L.obj a (C.id_deg a) hx (by omega) (by omega))

/-- Evaluation is a retraction of the section. -/
theorem coyonedaAug_unit (L : C.LeftModule) (a : C.Obj) (x : (L.obj a).V) :
    (coyonedaAug L a).f ((coyonedaUnit L a).f x) = x :=
  (coyonedaAugV_incl L a 0 _).trans
    ((coyonedaAug0_gen L a a (C.id a) x).trans (L.id_actL a x))

/-- Extra degeneracy with the layer types made explicit. -/
noncomputable def coyonedaKLayer (L : C.LeftModule) (a : C.Obj) (s : ℕ) :
    (barLayer (C.coyoneda a) L s).V →ₗ[k] (barLayer (C.coyoneda a) L (s + 1)).V :=
  coyonedaExtra a (barT L s)

/-- The contracting homotopy on the entire direct-sum bar. -/
noncomputable def coyonedaK (L : C.LeftModule) (a : C.Obj) :
    (barTensor (C.coyoneda a) L).V →ₗ[k] (barTensor (C.coyoneda a) L).V :=
  show (⨁ s : ℕ, (barLayer (C.coyoneda a) L s).V) →ₗ[k] _ from
    DirectSum.toModule k ℕ _
      (fun s => barLayerIncl (C.coyoneda a) L (s + 1) ∘ₗ coyonedaKLayer L a s)

/-- The homotopy raises bar length by one. -/
theorem coyonedaK_incl (L : C.LeftModule) (a : C.Obj) (s : ℕ)
    (x : (barLayer (C.coyoneda a) L s).V) :
    coyonedaK L a (barLayerIncl (C.coyoneda a) L s x) =
      barLayerIncl (C.coyoneda a) L (s + 1) (coyonedaKLayer L a s x) :=
  DirectSum.toModule_lof _ _ _

/-- Anticommutation on elements. -/
theorem coyonedaExtra_d_apply (a : C.Obj) (W : C.Obj → GComplex k)
    (x : (layerW (C.coyoneda a) W).V) :
    (layerW (C.coyoneda a) (barStep C W)).d (coyonedaExtra a W x) +
      coyonedaExtra a W ((layerW (C.coyoneda a) W).d x) = 0 :=
  LinearMap.congr_fun (coyonedaExtra_d a W) x

/-- The first outer-face identity on elements. -/
theorem coyonedaExtra_outer_zero_apply (L : C.LeftModule) (a : C.Obj)
    (x : (barLayer (C.coyoneda a) L 0).V) :
    barOuter (C.coyoneda a) L 0 (coyonedaKLayer L a 0 x) =
      x - (show (barLayer (C.coyoneda a) L 0).V from
        coyonedaUnit0 L a (coyonedaAug0 L a x)) :=
  LinearMap.congr_fun (coyonedaExtra_outer_zero L a) x

/-- The positive outer-face identity on elements. -/
theorem coyonedaExtra_outer_succ_apply (L : C.LeftModule) (a : C.Obj) (s : ℕ)
    (x : (barLayer (C.coyoneda a) L (s + 1)).V) :
    barOuter (C.coyoneda a) L (s + 1) (coyonedaKLayer L a (s + 1) x) +
      coyonedaKLayer L a s (barOuter (C.coyoneda a) L s x) = x :=
  LinearMap.congr_fun (coyonedaExtra_outer_succ a (barT L s) (barFace L s)) x

/-- The section followed by evaluation on length zero. -/
theorem coyonedaUnit_aug_incl_zero (L : C.LeftModule) (a : C.Obj)
    (x : (barLayer (C.coyoneda a) L 0).V) :
    (coyonedaUnit L a).f ((coyonedaAug L a).f (barLayerIncl (C.coyoneda a) L 0 x)) =
      barLayerIncl (C.coyoneda a) L 0 (coyonedaUnit0 L a (coyonedaAug0 L a x)) :=
  congrArg ((coyonedaUnit L a).f) (coyonedaAugV_incl L a 0 x)

/-- Evaluation vanishes in positive length. -/
theorem coyonedaAug_incl_succ (L : C.LeftModule) (a : C.Obj) (s : ℕ)
    (x : (barLayer (C.coyoneda a) L (s + 1)).V) :
    (coyonedaAug L a).f (barLayerIncl (C.coyoneda a) L (s + 1) x) = 0 :=
  coyonedaAugV_incl L a (s + 1) x

/-- Anticommutation with the layer types made explicit. -/
theorem coyonedaKLayer_d (L : C.LeftModule) (a : C.Obj) (s : ℕ)
    (x : (barLayer (C.coyoneda a) L s).V) :
    (barLayer (C.coyoneda a) L (s + 1)).d (coyonedaKLayer L a s x) +
      coyonedaKLayer L a s ((barLayer (C.coyoneda a) L s).d x) = 0 :=
  coyonedaExtra_d_apply a (barT L s) x

/-- Identity insertion contracts evaluation: `D K + K D = 1 - unit ∘ aug`. -/
theorem coyonedaK_spec (L : C.LeftModule) (a : C.Obj)
    (x : (barTensor (C.coyoneda a) L).V) :
    (barTensor (C.coyoneda a) L).d (coyonedaK L a x) +
      coyonedaK L a ((barTensor (C.coyoneda a) L).d x) =
        x - (coyonedaUnit L a).f ((coyonedaAug L a).f x) := by
  suffices h : (barTensor (C.coyoneda a) L).d ∘ₗ coyonedaK L a +
      coyonedaK L a ∘ₗ (barTensor (C.coyoneda a) L).d =
        LinearMap.id - (coyonedaUnit L a).f ∘ₗ (coyonedaAug L a).f from
    LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  rcases s with _ | s
  · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, coyonedaK_incl,
      barTensor_d_layerIncl_succ, barTensor_d_layerIncl_zero, coyonedaK_incl,
      coyonedaUnit_aug_incl_zero, add_right_comm, ← map_add, coyonedaKLayer_d,
      map_zero, zero_add]
    exact (congrArg (barLayerIncl (C.coyoneda a) L 0)
      (coyonedaExtra_outer_zero_apply L a y)).trans (map_sub _ _ _)
  · rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, coyonedaK_incl,
      barTensor_d_layerIncl_succ, barTensor_d_layerIncl_succ, map_add,
      coyonedaK_incl, coyonedaK_incl, coyonedaAug_incl_succ, map_zero, sub_zero,
      add_add_add_comm, ← map_add, ← map_add, coyonedaKLayer_d, map_zero,
      zero_add, coyonedaExtra_outer_succ_apply]

/-- Evaluation and the section are inverse on cohomology. -/
theorem coyonedaAug_mapH_unit (L : C.LeftModule) (a : C.Obj) (ξ : (L.obj a).H) :
    (coyonedaAug L a).mapH ((coyonedaUnit L a).mapH ξ) = ξ := by
  rw [← GComplex.Hom.mapH_comp,
    GComplex.Hom.mapH_congr (ψ := GComplex.Hom.id (L.obj a)) (coyonedaAug_unit L a),
    GComplex.Hom.mapH_id]

/-- The other cohomological inverse follows from the explicit contraction. -/
theorem coyonedaUnit_mapH_aug (L : C.LeftModule) (a : C.Obj)
    (ξ : (barTensor (C.coyoneda a) L).H) :
    (coyonedaUnit L a).mapH ((coyonedaAug L a).mapH ξ) = ξ := by
  obtain ⟨z, hz, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  refine (GComplex.cls_eq_of_sub_eq_d _ hz _ (coyonedaK L a z) ?_).symm
  simpa only [hz, map_zero, add_zero] using coyonedaK_spec L a z

/-- Right co-Yoneda evaluation is a quasi-isomorphism over any commutative ring. -/
theorem coyonedaAug_quasiIso (L : C.LeftModule) (a : C.Obj) :
    (coyonedaAug L a).QuasiIso :=
  ⟨Function.LeftInverse.injective (coyonedaUnit_mapH_aug L a),
    Function.RightInverse.surjective (coyonedaAug_mapH_unit L a)⟩

/-- Evaluation is natural in any final-factor family commuting with the left action. -/
theorem coyonedaAug0_map {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (hg : ∀ a b f x, g b (L.actL a b f x) = L'.actL a b f (g a x)) (a : C.Obj) :
    coyonedaAug0 L' a ∘ₗ mapLayerW false (C.coyoneda a) g =
      g a ∘ₗ coyonedaAug0 L a :=
  layerW_ext fun c f x => by
    simp only [LinearMap.comp_apply, mapLayerW_gen false (C.coyoneda a) (W := L.obj) (W' := L'.obj),
      par_false,
      coyonedaAug0_gen L a, coyonedaAug0_gen L' a, hg]

/-- The same naturality law on each bar layer. -/
theorem coyonedaAugLayer_map {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (hg : ∀ a b f x, g b (L.actL a b f x) = L'.actL a b f (g a x)) (a : C.Obj) :
    ∀ s (x : (barLayer (C.coyoneda a) L s).V),
      coyonedaAugLayer L' a s (mapLayer false (C.coyoneda a) g s x) =
        g a (coyonedaAugLayer L a s x)
  | 0, x => LinearMap.congr_fun (coyonedaAug0_map g hg a) x
  | _ + 1, _ => (map_zero (g a)).symm

/-- Evaluation commutes with final-factor maps on the full bar, in every degree. -/
theorem coyonedaAug_map {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (hg : ∀ a b f x, g b (L.actL a b f x) = L'.actL a b f (g a x)) (a : C.Obj) :
    (coyonedaAug L' a).f ∘ₗ barMapV false (C.coyoneda a) g =
      g a ∘ₗ (coyonedaAug L a).f :=
  barTensor_ext fun s x =>
    (congrArg (coyonedaAug L' a).f (barMapV_incl false (C.coyoneda a) g s x)).trans
      ((coyonedaAugV_incl L' a s _).trans
        ((coyonedaAugLayer_map g hg a s x).trans
          (congrArg (g a) (coyonedaAugV_incl L a s x).symm)))

/-- Evaluation is covariant in the represented object. -/
theorem coyonedaAug0_post (L : C.LeftModule) (a b : C.Obj) (g : (C.Hom a b).V) :
    coyonedaAug0 L b ∘ₗ mapFirstLayerW
        (M := C.coyoneda a) (M' := C.coyoneda b) (fun c => C.compL c a b g) L.obj =
      L.actL a b g ∘ₗ coyonedaAug0 L a :=
  layerW_ext fun c f x => by
    simp only [LinearMap.comp_apply, mapFirstLayerW_gen (M := C.coyoneda a),
      coyonedaAug0_gen L a, coyonedaAug0_gen L b, LeftModule.actL_actL]

/-- Covariance on each layer. -/
theorem coyonedaAugLayer_post (L : C.LeftModule) (a b : C.Obj) (g : (C.Hom a b).V) :
    ∀ s (x : (barLayer (C.coyoneda a) L s).V),
      coyonedaAugLayer L b s
        (mapFirstLayerW (M := C.coyoneda a) (M' := C.coyoneda b)
          (fun c => C.compL c a b g) (barT L s) x) =
        L.actL a b g (coyonedaAugLayer L a s x)
  | 0, x => LinearMap.congr_fun (coyonedaAug0_post L a b g) x
  | _ + 1, _ => (map_zero (L.actL a b g)).symm

/-- Covariance on the full direct-sum bar. -/
theorem coyonedaAug_post (L : C.LeftModule) (a b : C.Obj) (g : (C.Hom a b).V) :
    (coyonedaAug L b).f ∘ₗ barMapFirst
        (M := C.coyoneda a) (M' := C.coyoneda b) (fun c => C.compL c a b g) L =
      L.actL a b g ∘ₗ (coyonedaAug L a).f :=
  barTensor_ext fun s x =>
    (congrArg (coyonedaAug L b).f (barMapFirst_incl
      (M := C.coyoneda a) (M' := C.coyoneda b) (fun c => C.compL c a b g) L s x)).trans
      ((coyonedaAugV_incl L b s _).trans
        ((coyonedaAugLayer_post L a b g s x).trans
          (congrArg (L.actL a b g) (coyonedaAugV_incl L a s x).symm)))

end ExoticS4.DGCat

namespace ExoticS4.Strict.Bimodule
open TensorProduct DGCat
variable {k : Type} [CommRing k] {C D : DGCat k}

/-- The objectwise right-unit comparison is co-Yoneda evaluation. -/
noncomputable def rightUnit (P : Bimodule C D) (c : C.Obj) (d : D.Obj) :
    GComplex.Hom (tensorObj P (diagonal D) c d) (P.obj c d) :=
  coyonedaAug (P.left c) d

/-- The right unit respects every exterior source arrow, in every bidegree. -/
theorem rightUnit_natural_right (P : Bimodule C D) (a b : C.Obj) (d : D.Obj)
    (x : (tensorObj P (diagonal D) b d).V) (f : (C.Hom a b).V) :
    (rightUnit P a d).f (P.barActR ((diagonal D).right d) a b x f) =
      (P.right d).actR a b ((rightUnit P b d).f x) f :=
  LinearMap.congr_fun (coyonedaAug_map (L := P.left b) (L' := P.left a)
    (fun e => ((P.right e).actR a b).flip f)
    (fun e e' g y => (P.commute a b e e' g y f).symm) d) x

/-- The right unit respects every exterior target arrow, in every bidegree. -/
theorem rightUnit_natural_left (P : Bimodule C D) (c : C.Obj) (d e : D.Obj)
    (g : (D.Hom d e).V) (x : (tensorObj P (diagonal D) c d).V) :
    (rightUnit P c e).f (P.barActL (diagonal D) c d e g x) =
      (P.left c).actL d e g ((rightUnit P c d).f x) :=
  LinearMap.congr_fun (coyonedaAug_post (P.left c) d e g) x

/-- The natural right unit as a strict bimodule map (F l.214-216, 662). -/
noncomputable def rightUnitHom (P : Bimodule C D) : Hom (P.tensor (diagonal D)) P where
  app := rightUnit P
  natural_right a b d x f := by
    change (rightUnit P a d).f (TensorProduct.lift
      (P.barActR ((diagonal D).right d) a b) (x ⊗ₜ f)) = _
    erw [TensorProduct.lift.tmul]
    exact rightUnit_natural_right P a b d x f
  natural_left c d e g x := by
    change (rightUnit P c e).f (TensorProduct.lift
      (P.barActL (diagonal D) c d e) (g ⊗ₜ x)) = _
    erw [TensorProduct.lift.tmul]
    exact rightUnit_natural_left P c d e g x

/-- Both units are objectwise quasi-isomorphisms, with no flatness hypothesis. -/
theorem rightUnitHom_quasiIso (P : Bimodule C D) (c : C.Obj) (d : D.Obj) :
    ((rightUnitHom P).app c d).QuasiIso := coyonedaAug_quasiIso (P.left c) d

/-- The right unit is natural in strict bimodule maps. -/
theorem rightUnitHom_natural {P P' : Bimodule C D} (φ : Hom P P') :
    (rightUnitHom P').comp (φ.tensor (Hom.id (diagonal D))) = φ.comp (rightUnitHom P) :=
  Hom.ext fun c d x =>
    (congrArg (coyonedaAug (P'.left c) d).f
      (LinearMap.congr_fun (barMapFirst_id (D.coyoneda d) (P'.left c))
        ((barMap (D.coyoneda d) (φ.left c)).f x))).trans
      (LinearMap.congr_fun (coyonedaAug_map (L := P.left c) (L' := P'.left c)
        (fun e => (φ.app c e).f) (fun e e' g y => φ.natural_left c e e' g y) d) x)

/-- On a transverse cut input the right unit is the given left action. -/
theorem rightUnitHom_pair (P : Bimodule C D) (c : C.Obj) (d e : D.Obj)
    (g : (D.Hom e d).V) (x : (P.obj c e).V) :
    ((rightUnitHom P).app c d).f
        ((barPair (D.coyoneda d) (P.left c) e).f (g ⊗ₜ x)) =
      (P.left c).actL e d g x :=
  (coyonedaAugV_incl (P.left c) d 0 _).trans (coyonedaAug0_gen (P.left c) d e g x)

end ExoticS4.Strict.Bimodule
