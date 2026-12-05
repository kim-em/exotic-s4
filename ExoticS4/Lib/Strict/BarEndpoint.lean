/-
Linearity, parity and bidegrees of endpoint maps on the bar construction.
Route S K.0; F l.214-216, X l.253-256.
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarMap

/-!
# Endpoint maps on a bar construction

The bar lift is linear in a family of maps on its final factor. Its parity
twist is the parity of the whole bar, including each shifted arrow. These
facts allow an exterior dg action to pass through the bar construction.
`barMapV_bideg` allows a shift in both homological and quantum degree;
`barMapV_deg` in the original functoriality file retained quantum degree.
-/

@[expose] public section

namespace ExoticS4.DGCat.BarEndpoint
open TensorProduct DirectSum
variable {k : Type} [CommRing k] {C : DGCat k}

theorem mapStep_add_endpoint (o : Bool) {W W' : C.Obj → GComplex k}
    (g g' : ∀ c, (W c).V →ₗ[k] (W' c).V) (c : C.Obj) :
    mapStep o (g + g') c = mapStep o g c + mapStep o g' c :=
  barStep_ext fun c' a t => by
    simp only [mapStep_gen, Pi.add_apply, LinearMap.add_apply, map_add]

theorem mapStep_smul (o : Bool) {W W' : C.Obj → GComplex k}
    (r : k) (g : ∀ c, (W c).V →ₗ[k] (W' c).V) (c : C.Obj) :
    mapStep o (r • g) c = r • mapStep o g c :=
  barStep_ext fun c' a t => by
    simp only [mapStep_gen, Pi.smul_apply, LinearMap.smul_apply, map_smul]

theorem mapT_add_endpoint (o : Bool) {L L' : C.LeftModule}
    (g g' : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) : ∀ s c,
    mapT o (g + g') s c = mapT o g s c + mapT o g' s c
  | 0, _ => rfl
  | s + 1, c =>
    (congrArg (fun gs => mapStep o gs c) (funext (mapT_add_endpoint o g g' s))).trans
      (mapStep_add_endpoint o (mapT o g s) (mapT o g' s) c)

theorem mapT_smul (o : Bool) {L L' : C.LeftModule}
    (r : k) (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) : ∀ s c,
    mapT o (r • g) s c = r • mapT o g s c
  | 0, _ => rfl
  | s + 1, c =>
    (congrArg (fun gs => mapStep o gs c) (funext (mapT_smul o r g s))).trans
      (mapStep_smul o r (mapT o g s) c)

theorem mapLayerW_add_endpoint (o : Bool) (M : C.RightModule) {W W' : C.Obj → GComplex k}
    (g g' : ∀ c, (W c).V →ₗ[k] (W' c).V) :
    mapLayerW o M (g + g') = mapLayerW o M g + mapLayerW o M g' :=
  layerW_ext fun c m t => by
    simp only [mapLayerW_gen, Pi.add_apply, LinearMap.add_apply, map_add]

theorem mapLayerW_smul (o : Bool) (M : C.RightModule) {W W' : C.Obj → GComplex k}
    (r : k) (g : ∀ c, (W c).V →ₗ[k] (W' c).V) :
    mapLayerW o M (r • g) = r • mapLayerW o M g :=
  layerW_ext fun c m t => by
    simp only [mapLayerW_gen, Pi.smul_apply, LinearMap.smul_apply, map_smul]

theorem mapLayer_add_endpoint (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (g g' : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) (s : ℕ) :
    mapLayer o M (g + g') s = mapLayer o M g s + mapLayer o M g' s :=
  (congrArg (fun gs => mapLayerW o M gs) (funext (mapT_add_endpoint o g g' s))).trans
    (mapLayerW_add_endpoint o M (mapT o g s) (mapT o g' s))

theorem mapLayer_smul (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (r : k) (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) (s : ℕ) :
    mapLayer o M (r • g) s = r • mapLayer o M g s :=
  (congrArg (fun gs => mapLayerW o M gs) (funext (mapT_smul o r g s))).trans
    (mapLayerW_smul o M r (mapT o g s))

theorem barMapV_add_endpoint (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (g g' : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) :
    barMapV o M (g + g') = barMapV o M g + barMapV o M g' :=
  barTensor_ext fun s y => by
    simp only [barMapV_incl, LinearMap.add_apply, mapLayer_add_endpoint, map_add]

theorem barMapV_smul (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (r : k) (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) :
    barMapV o M (r • g) = r • barMapV o M g :=
  barTensor_ext fun s y => by
    simp only [barMapV_incl, LinearMap.smul_apply, mapLayer_smul, map_smul]

noncomputable def barMapLinear (o : Bool) (M : C.RightModule) (L L' : C.LeftModule) :
    (∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) →ₗ[k]
      ((barTensor M L).V →ₗ[k] (barTensor M L').V) where
  toFun := barMapV o M
  map_add' := barMapV_add_endpoint o M
  map_smul' := barMapV_smul o M

theorem barStep_sgn_gen (W : C.Obj → GComplex k) (c c' : C.Obj)
    (a : (C.Hom c' c).V) (t : (W c').V) :
    (barStep C W c).sgn (barGen C W c c' a t) =
      barGen C W c c' (-(C.Hom c' c).sgn a) ((W c').sgn t) :=
  GComplex.sum_sgn_incl (fun c' => ((C.Hom c' c).shift).tensor (W c')) c' (a ⊗ₜ t)

theorem layerW_sgn_gen (M : C.RightModule) (W : C.Obj → GComplex k) (c : C.Obj)
    (m : (M.obj c).V) (t : (W c).V) :
    (layerW M W).sgn (layerGen M W c m t) =
      layerGen M W c ((M.obj c).sgn m) ((W c).sgn t) :=
  GComplex.sum_sgn_incl (fun c => (M.obj c).tensor (W c)) c (m ⊗ₜ t)

theorem barTensor_sgn_layerIncl (M : C.RightModule) (L : C.LeftModule) (s : ℕ)
    (x : (barLayer M L s).V) :
    (barTensor M L).sgn (barLayerIncl M L s x) =
      barLayerIncl M L s ((barLayer M L s).sgn x) :=
  (congrArg (barSum M L).sgn (barLayerIncl_eq M L s x)).trans
    ((GComplex.sum_sgn_incl (barLayer M L) s x).trans
      (barLayerIncl_eq M L s ((barLayer M L s).sgn x)).symm)

theorem mapT_parity {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) : ∀ s c,
    mapT true (fun c => g c ∘ₗ (L.obj c).sgn) s c =
      mapT false g s c ∘ₗ (barT L s c).sgn
  | 0, _ => rfl
  | s + 1, c => barStep_ext
      (f := mapT true (fun c => g c ∘ₗ (L.obj c).sgn) (s + 1) c)
      (g := mapT false g (s + 1) c ∘ₗ (barT L (s + 1) c).sgn) fun c' a t =>
    (mapStep_gen true (mapT true (fun c => g c ∘ₗ (L.obj c).sgn) s) c c' a t).trans
      ((congrArg (barGen C (barT L' s) c c' (-(C.Hom c' c).sgn a))
        (LinearMap.congr_fun (mapT_parity g s c') t)).trans
        ((congrArg (mapT false g (s + 1) c)
          (barStep_sgn_gen (barT L s) c c' a t)).trans
            (mapStep_gen false (mapT false g s) c c' (-(C.Hom c' c).sgn a)
              ((barT L s c').sgn t))).symm)

theorem mapLayerW_parity (M : C.RightModule) {W W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c).V) :
    mapLayerW true M (fun c => g c ∘ₗ (W c).sgn) =
      mapLayerW false M g ∘ₗ (layerW M W).sgn :=
  layerW_ext fun c m t => by
    simp only [LinearMap.comp_apply, mapLayerW_gen, par_true, par_false, layerW_sgn_gen]

theorem mapLayer_parity (M : C.RightModule) {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) (s : ℕ) :
    mapLayer true M (fun c => g c ∘ₗ (L.obj c).sgn) s =
      mapLayer false M g s ∘ₗ (barLayer M L s).sgn :=
  (congrArg (fun gs => mapLayerW true M gs) (funext (mapT_parity g s))).trans
    (mapLayerW_parity M (mapT false g s))

theorem barMapV_parity (M : C.RightModule) {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) :
    barMapV true M (fun c => g c ∘ₗ (L.obj c).sgn) =
      barMapV false M g ∘ₗ (barTensor M L).sgn :=
  barTensor_ext fun s y => by
    simp only [LinearMap.comp_apply, barMapV_incl, barTensor_sgn_layerIncl,
      mapLayer_parity]

theorem mapStep_bideg (o : Bool) (n r : ℤ) {W W' : C.Obj → GComplex k}
    (g : ∀ c, (W c).V →ₗ[k] (W' c).V)
    (hg : ∀ c h q t, t ∈ (W c).deg h q → g c t ∈ (W' c).deg (h + n) (q + r))
    (c : C.Obj) (h q : ℤ) (t : (barStep C W c).V)
    (ht : t ∈ (barStep C W c).deg h q) :
    mapStep o g c t ∈ (barStep C W' c).deg (h + n) (q + r) :=
  barStep_deg_le (S := ((barStep C W' c).deg (h + n) (q + r)).comap (mapStep o g c))
    (fun c' h₁ q₁ a t ha ht =>
      show mapStep o g c (barGen C W c c' a t) ∈
          (barStep C W' c).deg (h + n) (q + r) from
      (mapStep_gen o g c c' a t).symm ▸
        barGen_mem W' c c' (spar_mem o _ ha) (hg c' _ _ t ht) (by omega) (by omega)) ht

theorem mapT_bideg (o : Bool) (n r : ℤ) {L L' : C.LeftModule}
    (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (hg : ∀ c h q x, x ∈ (L.obj c).deg h q → g c x ∈ (L'.obj c).deg (h + n) (q + r)) :
    ∀ s c h q (t : (barT L s c).V), t ∈ (barT L s c).deg h q →
      mapT o g s c t ∈ (barT L' s c).deg (h + n) (q + r)
  | 0 => hg
  | s + 1 => mapStep_bideg o n r (mapT o g s) (mapT_bideg o n r g hg s)

theorem mapLayerW_bideg (o : Bool) (n r : ℤ) (M : C.RightModule)
    {W W' : C.Obj → GComplex k} (g : ∀ c, (W c).V →ₗ[k] (W' c).V)
    (hg : ∀ c h q t, t ∈ (W c).deg h q → g c t ∈ (W' c).deg (h + n) (q + r))
    (h q : ℤ) (x : (layerW M W).V) (hx : x ∈ (layerW M W).deg h q) :
    mapLayerW o M g x ∈ (layerW M W').deg (h + n) (q + r) :=
  layerW_deg_le (S := ((layerW M W').deg (h + n) (q + r)).comap (mapLayerW o M g))
    (fun c h₁ q₁ m t hm ht =>
      show mapLayerW o M g (layerGen M W c m t) ∈ (layerW M W').deg (h + n) (q + r) from
      (mapLayerW_gen o M g c m t).symm ▸
        layerGen_mem M W' c (par_mem o _ hm) (hg c _ _ t ht) (by omega) (by omega)) hx

theorem barMapV_bideg (o : Bool) (n r : ℤ) (M : C.RightModule)
    {L L' : C.LeftModule} (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V)
    (hg : ∀ c h q x, x ∈ (L.obj c).deg h q → g c x ∈ (L'.obj c).deg (h + n) (q + r))
    (h q : ℤ) (x : (barTensor M L).V) (hx : x ∈ (barTensor M L).deg h q) :
    barMapV o M g x ∈ (barTensor M L').deg (h + n) (q + r) :=
  barTensor_deg_le (S := ((barTensor M L').deg (h + n) (q + r)).comap (barMapV o M g))
    (fun s y hy =>
      show barMapV o M g (barLayerIncl M L s y) ∈ (barTensor M L').deg (h + n) (q + r) from
      (barMapV_incl o M g s y).symm ▸ barLayerIncl_mem M L' s
        (mapLayerW_bideg o n r M (mapT o g s) (mapT_bideg o n r g hg s)
          h q y hy)) hx

end ExoticS4.DGCat.BarEndpoint
