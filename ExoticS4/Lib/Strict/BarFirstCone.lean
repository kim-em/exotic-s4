/-
Right-variable cone comparison for the two-sided bar, Route S K.0.
Paper X lines 253–258; F lines 214–216.
-/
module

public import ExoticS4.Lib.Strict.BarFirst
public import ExoticS4.Lib.Homological.DGCat.BarAcyclic
public import ExoticS4.Lib.Homological.DGCat.BarMapRight

/-!
# Cones in the first factor of the bar

The two projections of the objectwise right-module cone identify its bar
with the ordinary cone of the first-factor bar map. The shifted component
sits at the first factor, so its inclusion uses no further Koszul sign.
-/

@[expose] public section

namespace ExoticS4.DGCat

set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [CommRing k] {C : DGCat k}
variable {M N : C.RightModule}

set_option allowUnsafeReducibility true in
attribute [local reducible] RightModule.cone

private theorem barMapFirst_zero (L : C.LeftModule) :
    barMapFirst (M := M) (M' := N) (fun _ => 0) L = 0 :=
  (barMapFirstLinear M N L).map_zero

/-- The first-factor lift computes the bar map induced by a right-module map. -/
theorem barMapRight_f_eq_barMapFirst (φ : M.Hom N) (L : C.LeftModule) :
    (barMapRight φ L).f = barMapFirst (fun c => (φ.app c).f) L := by
  refine barTensor_ext fun s x => ?_
  change barMapRV φ L (barLayerIncl M L s x) =
    barMapFirst (fun c => (φ.app c).f) L (barLayerIncl M L s x)
  rw [barMapRV_incl, barMapFirst_incl]
  refine congrArg (barLayerIncl N L s) (LinearMap.congr_fun (layerW_ext fun c m t => ?_) x)
  exact (mapRLayerW_gen φ (barT L s) c m t).trans
    (mapFirstLayerW_gen (fun d => (φ.app d).f) (barT L s) c m t).symm

variable (φ : M.Hom N) (L : C.LeftModule)

private noncomputable def firstProj :
    (barTensor (RightModule.cone φ) L).V →ₗ[k] (barTensor M L).V :=
  barMapFirst (fun c => LinearMap.fst k (M.obj c).V (N.obj c).V) L

private noncomputable def secondProj :
    (barTensor (RightModule.cone φ) L).V →ₗ[k] (barTensor N L).V :=
  barMapFirst (fun c => LinearMap.snd k (M.obj c).V (N.obj c).V) L

private noncomputable def firstIncl :
    (barTensor M L).V →ₗ[k] (barTensor (RightModule.cone φ) L).V :=
  barMapFirst (fun c => LinearMap.inl k (M.obj c).V (N.obj c).V) L

private noncomputable def secondIncl :
    (barTensor N L).V →ₗ[k] (barTensor (RightModule.cone φ) L).V :=
  barMapFirst (fun c => LinearMap.inr k (M.obj c).V (N.obj c).V) L

private theorem firstProj_d (x : (barTensor (RightModule.cone φ) L).V) :
    firstProj φ L ((barTensor (RightModule.cone φ) L).d x) =
      -(barTensor M L).d (firstProj φ L x) := by
  have h := barMapFirst_d (M := RightModule.cone φ) (M' := M)
    (fun c => LinearMap.fst k (M.obj c).V (N.obj c).V) (fun _ => 0)
    (-(fun c => LinearMap.fst k (M.obj c).V (N.obj c).V))
    (fun c p => by
      change (M.obj c).d p.1 = 0 + -((GComplex.cone (φ.app c)).d p).1
      rw [GComplex.cone_d_apply (φ.app c) p.1 p.2, zero_add, neg_neg])
    (fun c p => by
      change (M.obj c).sgn p.1 = -((GComplex.cone (φ.app c)).sgn p).1
      rw [GComplex.cone_sgn_apply (φ.app c) p.1 p.2, neg_neg])
    (fun a b p f => by
      change - (M.actR a b p.1 f) = M.actR a b (-p.1) f
      rw [map_neg, LinearMap.neg_apply]) L
  have hx := LinearMap.congr_fun h x
  rw [show barMapFirst (-(fun c => LinearMap.fst k (M.obj c).V (N.obj c).V)) L =
      -firstProj φ L by
    simpa only [firstProj, neg_one_smul] using
      barMapFirst_smul (M := RightModule.cone φ) (M' := M) (-1 : k)
        (fun c => LinearMap.fst k (M.obj c).V (N.obj c).V) L] at hx
  simp only [barMapFirst_zero, zero_add, LinearMap.comp_apply, LinearMap.neg_apply] at hx
  change (barTensor M L).d (firstProj φ L x) =
    -firstProj φ L ((barTensor (RightModule.cone φ) L).d x) at hx
  rw [hx, neg_neg]

private theorem secondProj_d (x : (barTensor (RightModule.cone φ) L).V) :
    secondProj φ L ((barTensor (RightModule.cone φ) L).d x) =
      (barMapRight φ L).f (firstProj φ L x) + (barTensor N L).d (secondProj φ L x) := by
  let g : (c : C.Obj) → ((RightModule.cone φ).obj c).V →ₗ[k] (N.obj c).V :=
    fun c => LinearMap.snd k (M.obj c).V (N.obj c).V
  let e : (c : C.Obj) → ((RightModule.cone φ).obj c).V →ₗ[k] (N.obj c).V :=
    fun c => (φ.app c).f ∘ₗ LinearMap.fst k (M.obj c).V (N.obj c).V
  have h := barMapFirst_d (M := RightModule.cone φ) (M' := N) g (-e) g
    (fun c p => by
      change (N.obj c).d p.2 = -(φ.app c).f p.1 + ((GComplex.cone (φ.app c)).d p).2
      rw [GComplex.cone_d_apply (φ.app c) p.1 p.2, ← add_assoc, neg_add_cancel, zero_add])
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) L
  have hx := LinearMap.congr_fun h x
  rw [barMapRight_f_eq_barMapFirst]
  have he : barMapFirst e L =
      barMapFirst (fun c => (φ.app c).f) L ∘ₗ firstProj φ L :=
    (barMapFirst_comp _ _ L).symm
  rw [show barMapFirst (-e) L = -barMapFirst e L by
    simpa only [neg_one_smul] using barMapFirst_smul (-1 : k) e L, he] at hx
  change (barTensor N L).d (secondProj φ L x) =
    -barMapFirst (fun c => (φ.app c).f) L (firstProj φ L x) +
      secondProj φ L ((barTensor (RightModule.cone φ) L).d x) at hx
  rw [hx, add_neg_cancel_left]

private theorem proj_incl (x : (barTensor M L).V) (y : (barTensor N L).V) :
    (firstProj φ L (firstIncl φ L x + secondIncl φ L y),
      secondProj φ L (firstIncl φ L x + secondIncl φ L y)) = (x, y) := by
  simp only [firstProj, secondProj, firstIncl, secondIncl, map_add]
  simp only [← LinearMap.comp_apply, barMapFirst_comp]
  simp only [LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
    LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, barMapFirst_id, barMapFirst_zero,
    LinearMap.id_apply, LinearMap.zero_apply, add_zero, zero_add]

private theorem incl_proj (x : (barTensor (RightModule.cone φ) L).V) :
    firstIncl φ L (firstProj φ L x) + secondIncl φ L (secondProj φ L x) = x := by
  change (firstIncl φ L ∘ₗ firstProj φ L + secondIncl φ L ∘ₗ secondProj φ L) x = x
  rw [firstIncl, secondIncl, firstProj, secondProj, barMapFirst_comp, barMapFirst_comp,
    ← barMapFirst_add]
  have h : (fun c => LinearMap.inl k (M.obj c).V (N.obj c).V ∘ₗ
        LinearMap.fst k (M.obj c).V (N.obj c).V) +
      (fun c => LinearMap.inr k (M.obj c).V (N.obj c).V ∘ₗ
        LinearMap.snd k (M.obj c).V (N.obj c).V) =
      (fun c => LinearMap.id (R := k) (M := ((RightModule.cone φ).obj c).V)) := by
    funext c
    apply LinearMap.ext
    intro p
    simp [RightModule.cone]
  rw [h, barMapFirst_id, LinearMap.id_apply]

private theorem cone_barMapRight_acyclic
    (hc : (barTensor (RightModule.cone φ) L).Acyclic) :
    (GComplex.cone (barMapRight φ L)).Acyclic := by
  apply GComplex.acyclic_of_cycles_bound
  rintro ⟨x, y⟩ hxy
  let z := firstIncl φ L x + secondIncl φ L y
  have hz : (firstProj φ L z, secondProj φ L z) = (x, y) := proj_incl φ L x y
  have hd (w : (barTensor (RightModule.cone φ) L).V) :
      (firstProj φ L ((barTensor (RightModule.cone φ) L).d w),
        secondProj φ L ((barTensor (RightModule.cone φ) L).d w)) =
        (GComplex.cone (barMapRight φ L)).d (firstProj φ L w, secondProj φ L w) := by
    rw [GComplex.cone_d_apply]
    exact Prod.ext (firstProj_d φ L w) (secondProj_d φ L w)
  have hdz : (barTensor (RightModule.cone φ) L).d z = 0 := by
    have hp := (hd z).trans (congrArg (GComplex.cone (barMapRight φ L)).d hz |>.trans hxy)
    rw [← incl_proj φ L ((barTensor (RightModule.cone φ) L).d z),
      show firstProj φ L ((barTensor (RightModule.cone φ) L).d z) = 0 from
        congrArg Prod.fst hp,
      show secondProj φ L ((barTensor (RightModule.cone φ) L).d z) = 0 from
        congrArg Prod.snd hp, map_zero, map_zero, add_zero]
  obtain ⟨w, hw⟩ := hc.cycle_bounds z hdz
  refine ⟨(firstProj φ L w, secondProj φ L w), (hd w).symm.trans ?_⟩
  rw [hw, hz]

private theorem quasiIso_of_acyclic_cone {A B : GComplex k} (f : GComplex.Hom A B)
    (hf : (GComplex.cone f).Acyclic) : f.QuasiIso := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro ξ hξ
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
    rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at hξ
    obtain ⟨y, hy⟩ := hξ
    obtain ⟨u, hu⟩ := hf.cycle_bounds (x, -y) (by
      change (GComplex.cone f).d (x, -y) = (0, 0)
      rw [GComplex.cone_d_apply, hx, map_neg, hy, add_neg_cancel, neg_zero])
    rw [GComplex.cone_d_apply f u.1 u.2] at hu
    apply (GComplex.cls_eq_zero_iff_exists A x hx).mpr
    exact ⟨-u.1, (map_neg _ _).trans (congrArg Prod.fst hu)⟩
  · intro η
    obtain ⟨y, hy, rfl⟩ := GComplex.exists_cls η
    obtain ⟨u, hu⟩ := hf.cycle_bounds (0, y) (by
      change (GComplex.cone f).d (0, y) = (0, 0)
      rw [GComplex.cone_d_apply, map_zero, map_zero, hy, add_zero, neg_zero])
    rw [GComplex.cone_d_apply f u.1 u.2] at hu
    have h₁ : A.d u.1 = 0 := neg_eq_zero.mp (congrArg Prod.fst hu)
    have h₂ : f.f u.1 + B.d u.2 = y := congrArg Prod.snd hu
    exact ⟨A.cls u.1 h₁, (f.mapH_cls u.1 h₁).trans
      (B.cls_eq_of_sub_eq_d (f.map_closed h₁) hy (-u.2)
        (by rw [map_neg, ← h₂]; abel))⟩

/-- An acyclic right-module cone remains acyclic after testing by a left module,
and gives a quasi-isomorphism on the two-sided bars (X l.253–258). -/
theorem barMapRight_quasiIso_of_cone (hc : (barTensor (RightModule.cone φ) L).Acyclic) :
    (barMapRight φ L).QuasiIso :=
  quasiIso_of_acyclic_cone _ (cone_barMapRight_acyclic φ L hc)

end ExoticS4.DGCat
