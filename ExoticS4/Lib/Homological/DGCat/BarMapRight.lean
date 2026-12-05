/-
Functoriality of the two-sided bar construction in the right module.
-/
module

public import ExoticS4.Lib.Homological.DGCat.BarMap

/-!
# Maps of bar constructions induced by maps of right modules

A map of right modules `φ : M → M'` induces a chain map
`barMapRight φ L : M ⊗^L_C L → M' ⊗^L_C L`,
`m ⊗ sa₁ ⊗ ⋯ ⊗ sa_s ⊗ x ↦ φ m ⊗ sa₁ ⊗ ⋯ ⊗ sa_s ⊗ x`. This proves
`barTensor_mapRight_exists` (node H.3). The construction is functorial (`barMapRight_comp`,
`barMapRight_id`) and commutes with the maps induced in the left variable
(`barMapRight_barMapV`).
-/

@[expose] public section

namespace ExoticS4

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

namespace DGCat

variable {C : DGCat k}

/-! ### One layer -/

/-- The map `⨁_c M c ⊗ W c → ⨁_c M' c ⊗ W c` induced by `φ : M → M'`. -/
noncomputable def mapRLayerW {M M' : C.RightModule} (φ : M.Hom M') (W : C.Obj → GComplex k) :
    (layerW M W).V →ₗ[k] (layerW M' W).V :=
  show BarLayerV M W →ₗ[k] BarLayerV M' W from
    DirectSum.lmap (fun c => TensorProduct.map (φ.app c).f (LinearMap.id : (W c).V →ₗ[k] (W c).V))

theorem mapRLayerW_gen {M M' : C.RightModule} (φ : M.Hom M') (W : C.Obj → GComplex k)
    (c : C.Obj) (m : (M.obj c).V) (t : (W c).V) :
    mapRLayerW φ W (layerGen M W c m t) = layerGen M' W c ((φ.app c).f m) t := by
  classical
  exact DirectSum.lmap_lof
    (fun c => TensorProduct.map (φ.app c).f (LinearMap.id : (W c).V →ₗ[k] (W c).V)) c (m ⊗ₜ[k] t)

theorem mapRLayerW_d {M M' : C.RightModule} (φ : M.Hom M') (W : C.Obj → GComplex k)
    (x : (layerW M W).V) :
    (layerW M' W).d (mapRLayerW φ W x) = mapRLayerW φ W ((layerW M W).d x) := by
  suffices h : (layerW M' W).d ∘ₗ mapRLayerW φ W = mapRLayerW φ W ∘ₗ (layerW M W).d from
    LinearMap.congr_fun h x
  refine layerW_ext fun c m t => ?_
  simp only [LinearMap.comp_apply, mapRLayerW_gen, layerW_d_gen, map_add,
    (φ.app c).comm_apply, (φ.app c).sgn_apply]

theorem mapRLayerW_outer {M M' : C.RightModule} (φ : M.Hom M') (W : C.Obj → GComplex k)
    (b : ∀ c, (barStep C W c).V →ₗ[k] (W c).V) (x : (layerW M (barStep C W)).V) :
    mapRLayerW φ W (barOuterW M W b x) = barOuterW M' W b (mapRLayerW φ (barStep C W) x) := by
  suffices h : mapRLayerW φ W ∘ₗ barOuterW M W b =
      barOuterW M' W b ∘ₗ mapRLayerW φ (barStep C W) from LinearMap.congr_fun h x
  refine layerW_ext₂ fun c c' m a t => ?_
  simp only [LinearMap.comp_apply, mapRLayerW_gen, barOuterW_gen, map_sub, barActRightL_gen,
    φ.app_actR, (φ.app c).sgn_apply]

theorem mapRLayerW_deg {M M' : C.RightModule} (φ : M.Hom M') (W : C.Obj → GComplex k)
    (h q : ℤ) (x : (layerW M W).V) (hx : x ∈ (layerW M W).deg h q) :
    mapRLayerW φ W x ∈ (layerW M' W).deg h q := by
  refine layerW_deg_le (S := ((layerW M' W).deg h q).comap (mapRLayerW φ W))
    (fun c h₁ q₁ m t hm ht => ?_) hx
  rw [Submodule.mem_comap, mapRLayerW_gen]
  exact layerGen_mem M' W c ((φ.app c).deg_le _ _ hm) ht (by omega) (by omega)

theorem mapRLayerW_comp {M M' M'' : C.RightModule} (φ : M'.Hom M'') (ψ : M.Hom M')
    (χ : M.Hom M'') (hχ : ∀ c m, (χ.app c).f m = (φ.app c).f ((ψ.app c).f m))
    (W : C.Obj → GComplex k) (x : (layerW M W).V) :
    mapRLayerW φ W (mapRLayerW ψ W x) = mapRLayerW χ W x := by
  suffices h : mapRLayerW φ W ∘ₗ mapRLayerW ψ W = mapRLayerW χ W from LinearMap.congr_fun h x
  refine layerW_ext fun c m t => ?_
  simp only [LinearMap.comp_apply, mapRLayerW_gen, hχ]

theorem mapRLayerW_id {M : C.RightModule} (φ : M.Hom M) (hφ : ∀ c m, (φ.app c).f m = m)
    (W : C.Obj → GComplex k) (x : (layerW M W).V) : mapRLayerW φ W x = x := by
  suffices h : mapRLayerW φ W = LinearMap.id from LinearMap.congr_fun h x
  refine layerW_ext fun c m t => ?_
  simp only [mapRLayerW_gen, hφ, LinearMap.id_apply]

/-- The maps in the two variables commute on a layer. -/
theorem mapRLayerW_mapLayerW {M M' : C.RightModule} (φ : M.Hom M') (o : Bool)
    {W W' : C.Obj → GComplex k} (g : ∀ c, (W c).V →ₗ[k] (W' c).V) (x : (layerW M W).V) :
    mapRLayerW φ W' (mapLayerW o M g x) = mapLayerW o M' g (mapRLayerW φ W x) := by
  suffices h : mapRLayerW φ W' ∘ₗ mapLayerW o M g = mapLayerW o M' g ∘ₗ mapRLayerW φ W from
    LinearMap.congr_fun h x
  refine layerW_ext fun c m t => ?_
  cases o <;>
    simp only [LinearMap.comp_apply, mapRLayerW_gen, mapLayerW_gen, par_false, par_true,
      (φ.app c).sgn_apply]

/-! ### The total map -/

/-- The map on the layer of length `s` induced by `φ : M → M'`. -/
noncomputable def mapRLayer {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule) (s : ℕ) :
    (barLayer M L s).V →ₗ[k] (barLayer M' L s).V :=
  mapRLayerW φ (barT L s)

/-- The linear map `M ⊗^L_C L → M' ⊗^L_C L` induced by `φ : M → M'`. -/
noncomputable def barMapRV {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule) :
    (barTensor M L).V →ₗ[k] (barTensor M' L).V :=
  show (⨁ s : ℕ, (barLayer M L s).V) →ₗ[k] (⨁ s : ℕ, (barLayer M' L s).V) from
    DirectSum.lmap (fun s => mapRLayer φ L s)

theorem barMapRV_incl {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule) (s : ℕ)
    (x : (barLayer M L s).V) :
    barMapRV φ L (barLayerIncl M L s x) = barLayerIncl M' L s (mapRLayer φ L s x) :=
  DirectSum.lmap_lof (fun s => mapRLayer φ L s) s x

/-- The chain map `M ⊗^L_C L → M' ⊗^L_C L` induced by a map of right modules. -/
noncomputable def barMapRight {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule) :
    GComplex.Hom (barTensor M L) (barTensor M' L) where
  f := barMapRV φ L
  comm := by
    refine barTensor_ext fun s y => ?_
    rcases s with _ | s
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, barTensor_d_layerIncl_zero, barMapRV_incl,
        barMapRV_incl, barTensor_d_layerIncl_zero]
      exact congrArg _ (mapRLayerW_d φ (barT L 0) y).symm
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, barTensor_d_layerIncl_succ, map_add,
        barMapRV_incl, barMapRV_incl, barMapRV_incl, barTensor_d_layerIncl_succ]
      congr 1
      · exact congrArg _ (mapRLayerW_d φ (barT L (s + 1)) y).symm
      · exact congrArg _ (mapRLayerW_outer φ (barT L s) (barFace L s) y)
  deg_le := fun h q x hx => by
    refine barTensor_deg_le (S := ((barTensor M' L).deg h q).comap (barMapRV φ L))
      (fun s y hy => ?_) hx
    rw [Submodule.mem_comap, barMapRV_incl]
    exact barLayerIncl_mem M' L s (mapRLayerW_deg φ (barT L s) h q y hy)

theorem barMapRight_f {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule)
    (x : (barTensor M L).V) : (barMapRight φ L).f x = barMapRV φ L x := rfl

theorem barMapRight_pair {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule) (c : C.Obj)
    (m : (M.obj c).V) (x : (L.obj c).V) :
    (barMapRight φ L).f ((barPair M L c).f (m ⊗ₜ[k] x)) =
      (barPair M' L c).f ((φ.app c).f m ⊗ₜ[k] x) := by
  rw [barPair_tmul, barPair_tmul]
  exact (barMapRV_incl φ L 0 _).trans
    (congrArg (barLayerIncl M' L 0) (mapRLayerW_gen φ (barT L 0) c m x))

theorem barMapRight_comp {M M' M'' : C.RightModule} (φ : M'.Hom M'') (ψ : M.Hom M')
    (χ : M.Hom M'') (hχ : ∀ c m, (χ.app c).f m = (φ.app c).f ((ψ.app c).f m))
    (L : C.LeftModule) (x : (barTensor M L).V) :
    (barMapRight φ L).f ((barMapRight ψ L).f x) = (barMapRight χ L).f x := by
  suffices h : barMapRV φ L ∘ₗ barMapRV ψ L = barMapRV χ L from LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  rw [LinearMap.comp_apply, barMapRV_incl, barMapRV_incl, barMapRV_incl]
  exact congrArg _ (mapRLayerW_comp φ ψ χ hχ (barT L s) y)

theorem barMapRight_id {M : C.RightModule} (φ : M.Hom M) (hφ : ∀ c m, (φ.app c).f m = m)
    (L : C.LeftModule) (x : (barTensor M L).V) : (barMapRight φ L).f x = x := by
  suffices h : barMapRV φ L = LinearMap.id from LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  rw [barMapRV_incl, LinearMap.id_apply]
  exact congrArg _ (mapRLayerW_id φ hφ (barT L s) y)

/-- The maps induced in the two variables commute. -/
theorem barMapRight_barMapV {M M' : C.RightModule} (φ : M.Hom M') (o : Bool)
    {L L' : C.LeftModule} (g : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) (x : (barTensor M L).V) :
    (barMapRight φ L').f (barMapV o M g x) = barMapV o M' g ((barMapRight φ L).f x) := by
  suffices h : barMapRV φ L' ∘ₗ barMapV o M g = barMapV o M' g ∘ₗ barMapRV φ L from
    LinearMap.congr_fun h x
  refine barTensor_ext fun s y => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, barMapV_incl, barMapRV_incl, barMapRV_incl,
    barMapV_incl]
  exact congrArg _ (mapRLayerW_mapLayerW φ o (mapT o g s) y)

/-- Functoriality of the bar construction in the right variable. -/
theorem barTensor_mapRight_exists {M M' : C.RightModule} (φ : M.Hom M') (L : C.LeftModule) :
    ∃ Φ : GComplex.Hom (barTensor M L) (barTensor M' L),
      ∀ (c : C.Obj) (m : (M.obj c).V) (x : (L.obj c).V),
        Φ.f ((barPair M L c).f (m ⊗ₜ x)) = (barPair M' L c).f ((φ.app c).f m ⊗ₜ x) :=
  ⟨barMapRight φ L, barMapRight_pair φ L⟩

end DGCat

end ExoticS4
