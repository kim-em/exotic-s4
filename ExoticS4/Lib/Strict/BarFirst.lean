/-
Maps on the first factor of a two-sided bar construction, including maps with varying degree.
Route S K.0; F l.214-216, X l.253-256.
-/
module

public import ExoticS4.Lib.Strict.BarEndpoint

/-!
# The first-factor lift and an exterior dg action

`barMapFirst` lifts any family of linear maps on the first factor of a bar
construction. It is linear, preserves identities and composition, and adds
both bidegrees. It commutes with an untwisted map of the final factor.

`barMapFirst_d` is the Leibniz formula with an exterior parameter: if the
endpoint maps `g`, `e`, `gs` obey `d g = e + gs d` and `σ g = gs σ`, and `gs`
commutes with the right action, then `D G = E + Gs D` on the whole bar.
No chain-map condition or degree-zero restriction on `g` is assumed.
-/

@[expose] public section
namespace ExoticS4.DGCat
open TensorProduct DirectSum
variable {k : Type} [CommRing k] {C : DGCat k}

noncomputable def mapFirstLayerW {M M' : C.RightModule}
    (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V) (W : C.Obj → GComplex k) :
    (layerW M W).V →ₗ[k] (layerW M' W).V :=
  show BarLayerV M W →ₗ[k] BarLayerV M' W from
    DirectSum.lmap (fun c => TensorProduct.map (g c) (LinearMap.id : (W c).V →ₗ[k] (W c).V))

open Classical in
theorem mapFirstLayerW_gen {M M' : C.RightModule}
    (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V) (W : C.Obj → GComplex k)
    (c : C.Obj) (m : (M.obj c).V) (t : (W c).V) :
    mapFirstLayerW g W (layerGen M W c m t) = layerGen M' W c (g c m) t :=
  DirectSum.lmap_lof
    (fun c => TensorProduct.map (g c) (LinearMap.id : (W c).V →ₗ[k] (W c).V)) c (m ⊗ₜ t)

noncomputable def barMapFirst {M M' : C.RightModule}
    (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V) (L : C.LeftModule) :
    (barTensor M L).V →ₗ[k] (barTensor M' L).V :=
  show (⨁ s : ℕ, (barLayer M L s).V) →ₗ[k] (⨁ s : ℕ, (barLayer M' L s).V) from
    DirectSum.lmap (fun s => mapFirstLayerW g (barT L s))

theorem barMapFirst_incl {M M' : C.RightModule}
    (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V) (L : C.LeftModule) (s : ℕ)
    (x : (barLayer M L s).V) :
    barMapFirst g L (barLayerIncl M L s x) =
      barLayerIncl M' L s (mapFirstLayerW g (barT L s) x) :=
  DirectSum.lmap_lof (fun s => mapFirstLayerW g (barT L s)) s x

theorem mapFirstLayerW_d {M M' : C.RightModule}
    (g e gs : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hd : ∀ c x, (M'.obj c).d (g c x) = e c x + gs c ((M.obj c).d x))
    (hs : ∀ c x, (M'.obj c).sgn (g c x) = gs c ((M.obj c).sgn x))
    (W : C.Obj → GComplex k) :
    (layerW M' W).d ∘ₗ mapFirstLayerW g W =
      mapFirstLayerW e W + mapFirstLayerW gs W ∘ₗ (layerW M W).d := by
  refine layerW_ext fun c m t => ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, mapFirstLayerW_gen,
    layerW_d_gen, hd, hs, map_add, add_assoc]

theorem mapFirstLayerW_outer {M M' : C.RightModule}
    (g gs : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hs : ∀ c x, (M'.obj c).sgn (g c x) = gs c ((M.obj c).sgn x))
    (hn : ∀ a b (x : (M.obj b).V) (f : (C.Hom a b).V),
      gs a (M.actR a b x f) = M'.actR a b (gs b x) f)
    (W : C.Obj → GComplex k) (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V) :
    barOuterW M' W b ∘ₗ mapFirstLayerW g (barStep C W) =
      mapFirstLayerW gs W ∘ₗ barOuterW M W b := by
  refine layerW_ext₂ fun c c' m a t => ?_
  simp only [LinearMap.comp_apply, mapFirstLayerW_gen, barOuterW_gen, barActRightL_gen,
    map_sub, hs, hn]

theorem mapFirstLayerW_d_apply {M M' : C.RightModule}
    (g e gs : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hd : ∀ c x, (M'.obj c).d (g c x) = e c x + gs c ((M.obj c).d x))
    (hs : ∀ c x, (M'.obj c).sgn (g c x) = gs c ((M.obj c).sgn x))
    (W : C.Obj → GComplex k) (x : (layerW M W).V) :
    (layerW M' W).d (mapFirstLayerW g W x) =
      mapFirstLayerW e W x + mapFirstLayerW gs W ((layerW M W).d x) :=
  LinearMap.congr_fun (mapFirstLayerW_d g e gs hd hs W) x

theorem mapFirstLayerW_outer_apply {M M' : C.RightModule}
    (g gs : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hs : ∀ c x, (M'.obj c).sgn (g c x) = gs c ((M.obj c).sgn x))
    (hn : ∀ a b (x : (M.obj b).V) (f : (C.Hom a b).V),
      gs a (M.actR a b x f) = M'.actR a b (gs b x) f)
    (W : C.Obj → GComplex k) (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V)
    (x : (layerW M (barStep C W)).V) :
    barOuterW M' W b (mapFirstLayerW g (barStep C W) x) =
      mapFirstLayerW gs W (barOuterW M W b x) :=
  LinearMap.congr_fun (mapFirstLayerW_outer g gs hs hn W b) x

theorem barMapFirst_d {M M' : C.RightModule}
    (g e gs : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hd : ∀ c x, (M'.obj c).d (g c x) = e c x + gs c ((M.obj c).d x))
    (hs : ∀ c x, (M'.obj c).sgn (g c x) = gs c ((M.obj c).sgn x))
    (hn : ∀ a b (x : (M.obj b).V) (f : (C.Hom a b).V),
      gs a (M.actR a b x f) = M'.actR a b (gs b x) f)
    (L : C.LeftModule) :
    (barTensor M' L).d ∘ₗ barMapFirst g L =
      barMapFirst e L + barMapFirst gs L ∘ₗ (barTensor M L).d := by
  refine barTensor_ext fun s y => ?_
  rcases s with _ | s
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, barMapFirst_incl,
      barTensor_d_layerIncl_zero]
    exact (barTensor_d_layerIncl_zero M' L _).trans
      ((congrArg (barLayerIncl M' L 0) (mapFirstLayerW_d_apply g e gs hd hs (barT L 0) y)).trans
        (map_add (barLayerIncl M' L 0) _ _))
  · simp only [LinearMap.comp_apply, LinearMap.add_apply, barMapFirst_incl,
      barTensor_d_layerIncl_succ, map_add]
    exact (barTensor_d_layerIncl_succ M' L s _).trans
      ((congrArg₂ (· + ·)
        (congrArg (barLayerIncl M' L (s + 1))
          (mapFirstLayerW_d_apply g e gs hd hs (barT L (s + 1)) y))
        (congrArg (barLayerIncl M' L s)
          (mapFirstLayerW_outer_apply g gs hs hn (barT L s) (barFace L s) y))).trans
        ((congrArg (fun z => z + barLayerIncl M' L s
          (mapFirstLayerW gs (barT L s) (barOuter M L s y)))
            (map_add (barLayerIncl M' L (s + 1)) _ _)).trans (add_assoc _ _ _)))

theorem mapFirstLayerW_add {M M' : C.RightModule}
    (g g' : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V) (W : C.Obj → GComplex k) :
    mapFirstLayerW (g + g') W = mapFirstLayerW g W + mapFirstLayerW g' W :=
  layerW_ext fun c m t => by
    simp only [mapFirstLayerW_gen, Pi.add_apply, LinearMap.add_apply, map_add]

theorem mapFirstLayerW_smul {M M' : C.RightModule}
    (r : k) (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V) (W : C.Obj → GComplex k) :
    mapFirstLayerW (r • g) W = r • mapFirstLayerW g W :=
  layerW_ext fun c m t => by
    simp only [mapFirstLayerW_gen, Pi.smul_apply, LinearMap.smul_apply, map_smul]

theorem barMapFirst_add {M M' : C.RightModule}
    (g g' : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V) (L : C.LeftModule) :
    barMapFirst (g + g') L = barMapFirst g L + barMapFirst g' L :=
  barTensor_ext fun s y =>
    (barMapFirst_incl (g + g') L s y).trans
      ((congrArg (barLayerIncl M' L s)
        (LinearMap.congr_fun (mapFirstLayerW_add g g' (barT L s)) y)).trans
        ((map_add (barLayerIncl M' L s) _ _).trans
          (congrArg₂ (· + ·) (barMapFirst_incl g L s y).symm
            (barMapFirst_incl g' L s y).symm)))

theorem barMapFirst_smul {M M' : C.RightModule}
    (r : k) (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V) (L : C.LeftModule) :
    barMapFirst (r • g) L = r • barMapFirst g L :=
  barTensor_ext fun s y =>
    (barMapFirst_incl (r • g) L s y).trans
      ((congrArg (barLayerIncl M' L s)
        (LinearMap.congr_fun (mapFirstLayerW_smul r g (barT L s)) y)).trans
        ((map_smul (barLayerIncl M' L s) r _).trans
          (congrArg (fun z => r • z) (barMapFirst_incl g L s y).symm)))

noncomputable def barMapFirstLinear (M M' : C.RightModule) (L : C.LeftModule) :
    (∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V) →ₗ[k]
      ((barTensor M L).V →ₗ[k] (barTensor M' L).V) where
  toFun g := barMapFirst g L
  map_add' g g' := barMapFirst_add g g' L
  map_smul' r g := barMapFirst_smul r g L

theorem mapFirstLayerW_id (M : C.RightModule) (W : C.Obj → GComplex k) :
    mapFirstLayerW (fun c => (LinearMap.id : (M.obj c).V →ₗ[k] (M.obj c).V)) W = LinearMap.id :=
  layerW_ext fun c m t => by simp only [mapFirstLayerW_gen, LinearMap.id_apply]

theorem barMapFirst_id (M : C.RightModule) (L : C.LeftModule) :
    barMapFirst (fun c => (LinearMap.id : (M.obj c).V →ₗ[k] (M.obj c).V)) L = LinearMap.id :=
  barTensor_ext fun s y =>
    (barMapFirst_incl (fun _ => LinearMap.id) L s y).trans
      (congrArg (barLayerIncl M L s) (LinearMap.congr_fun (mapFirstLayerW_id M (barT L s)) y))

theorem mapFirstLayerW_comp {M M' M'' : C.RightModule}
    (g : ∀ c, (M'.obj c).V →ₗ[k] (M''.obj c).V)
    (f : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V) (W : C.Obj → GComplex k) :
    mapFirstLayerW g W ∘ₗ mapFirstLayerW f W = mapFirstLayerW (fun c => g c ∘ₗ f c) W :=
  layerW_ext fun c m t => by simp only [LinearMap.comp_apply, mapFirstLayerW_gen]

theorem barMapFirst_comp {M M' M'' : C.RightModule}
    (g : ∀ c, (M'.obj c).V →ₗ[k] (M''.obj c).V)
    (f : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V) (L : C.LeftModule) :
    barMapFirst g L ∘ₗ barMapFirst f L = barMapFirst (fun c => g c ∘ₗ f c) L :=
  barTensor_ext fun s y =>
    (congrArg (barMapFirst g L) (barMapFirst_incl f L s y)).trans
      ((barMapFirst_incl g L s _).trans
        ((congrArg (barLayerIncl M'' L s)
          (LinearMap.congr_fun (mapFirstLayerW_comp g f (barT L s)) y)).trans
          (barMapFirst_incl (fun c => g c ∘ₗ f c) L s y).symm))

theorem barMapFirst_congr {M M' : C.RightModule}
    {g g' : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V}
    (h : ∀ c x, g c x = g' c x) (L : C.LeftModule) : barMapFirst g L = barMapFirst g' L :=
  congrArg (fun gs => barMapFirst gs L) (funext fun c => LinearMap.ext (h c))

theorem mapFirstLayerW_bideg {M M' : C.RightModule} (n r : ℤ)
    (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hg : ∀ c h q x, x ∈ (M.obj c).deg h q → g c x ∈ (M'.obj c).deg (n + h) (r + q))
    (W : C.Obj → GComplex k) (h q : ℤ) (x : (layerW M W).V)
    (hx : x ∈ (layerW M W).deg h q) :
    mapFirstLayerW g W x ∈ (layerW M' W).deg (n + h) (r + q) :=
  layerW_deg_le (S := ((layerW M' W).deg (n + h) (r + q)).comap (mapFirstLayerW g W))
    (fun c h₁ q₁ m t hm ht =>
      show mapFirstLayerW g W (layerGen M W c m t) ∈ (layerW M' W).deg (n + h) (r + q) from
      (mapFirstLayerW_gen g W c m t).symm ▸
        layerGen_mem M' W c (hg c _ _ m hm) ht (by omega) (by omega)) hx

theorem barMapFirst_bideg {M M' : C.RightModule} (n r : ℤ)
    (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V)
    (hg : ∀ c h q x, x ∈ (M.obj c).deg h q → g c x ∈ (M'.obj c).deg (n + h) (r + q))
    (L : C.LeftModule) (h q : ℤ) (x : (barTensor M L).V)
    (hx : x ∈ (barTensor M L).deg h q) :
    barMapFirst g L x ∈ (barTensor M' L).deg (n + h) (r + q) :=
  barTensor_deg_le (S := ((barTensor M' L).deg (n + h) (r + q)).comap (barMapFirst g L))
    (fun s y hy =>
      show barMapFirst g L (barLayerIncl M L s y) ∈ (barTensor M' L).deg (n + h) (r + q) from
      (barMapFirst_incl g L s y).symm ▸ barLayerIncl_mem M' L s
        (mapFirstLayerW_bideg n r g hg (barT L s) h q y hy)) hx

theorem mapFirstLayerW_mapLayerW {M M' : C.RightModule}
    (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V) {W W' : C.Obj → GComplex k}
    (f : ∀ c, (W c).V →ₗ[k] (W' c).V) :
    mapFirstLayerW g W' ∘ₗ mapLayerW false M f =
      mapLayerW false M' f ∘ₗ mapFirstLayerW g W :=
  layerW_ext fun c m t => by
    simp only [LinearMap.comp_apply, mapFirstLayerW_gen, mapLayerW_gen, par_false]

theorem barMapFirst_barMapV {M M' : C.RightModule}
    (g : ∀ c, (M.obj c).V →ₗ[k] (M'.obj c).V) {L L' : C.LeftModule}
    (f : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) :
    barMapFirst g L' ∘ₗ barMapV false M f = barMapV false M' f ∘ₗ barMapFirst g L :=
  barTensor_ext fun s y =>
    (congrArg (barMapFirst g L') (barMapV_incl false M f s y)).trans
      ((barMapFirst_incl g L' s _).trans
        ((congrArg (barLayerIncl M' L' s)
          (LinearMap.congr_fun (mapFirstLayerW_mapLayerW g (mapT false f s)) y)).trans
          ((barMapV_incl false M' f s _).symm.trans
            (congrArg (barMapV false M' f) (barMapFirst_incl g L s y).symm))))

end ExoticS4.DGCat
