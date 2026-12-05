/-
Acyclicity and quasi-isomorphism invariance of the direct-sum bar (X l.253-258).
-/
module

public import ExoticS4.Lib.Homological.Acyclic
public import ExoticS4.Lib.Homological.DGCat.BarCone

/-!
# Acyclic bar constructions

For the direct-sum totalization prescribed in X l.253-258 and F l.214-216, a cycle has
finite bar support. A linear contraction of the internal differential in each layer has an
error with respect to the full differential that lowers bar length, so induction removes it
(`barTensor_acyclic_of_layer_contractions`). Such contractions come from either side: from a
contraction on each object of the left module, or from one on each object of the right module
that anticommutes with the parity operator. No boundedness of the internal complexes and
no module-linearity of the chosen contractions are required.
-/

@[expose] public section

namespace ExoticS4.DGCat

variable {k : Type} [CommRing k] {C : DGCat k}

/-- The submodule spanned by bar lengths strictly smaller than `n` (X l.253-258). -/
noncomputable def barStageV (M : C.RightModule) (L : C.LeftModule) (n : ℕ) :
    Submodule k (barTensor M L).V :=
  ⨆ (s : ℕ) (_ : s < n), LinearMap.range (barLayerIncl M L s)

theorem barStageV_mono (M : C.RightModule) (L : C.LeftModule) {n m : ℕ} (hnm : n ≤ m) :
    barStageV M L n ≤ barStageV M L m :=
  iSup_le fun s => iSup_le fun hs => le_iSup_of_le s
    (le_iSup (fun _ : s < m => LinearMap.range (barLayerIncl M L s))
      (lt_of_lt_of_le hs hnm))

theorem barLayerIncl_mem_stage (M : C.RightModule) (L : C.LeftModule) {s n : ℕ}
    (hs : s < n) (x : (barLayer M L s).V) : barLayerIncl M L s x ∈ barStageV M L n :=
  Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ⟨x, rfl⟩)

theorem barStageV_le (M : C.RightModule) (L : C.LeftModule) (n : ℕ)
    {S : Submodule k (barTensor M L).V}
    (hS : ∀ s, s < n → ∀ x, barLayerIncl M L s x ∈ S) : barStageV M L n ≤ S :=
  iSup_le fun s => iSup_le fun hs => fun _ ⟨y, hy⟩ => hy ▸ hS s hs y

@[simp] theorem barStageV_zero (M : C.RightModule) (L : C.LeftModule) :
    barStageV M L 0 = ⊥ := by simp [barStageV]

/-- Every bar element has finite length support, since the realization uses sums
(F l.214-216). This is exhaustivity on chains, with no homological boundedness assumption. -/
theorem barStageV_exhaustive (M : C.RightModule) (L : C.LeftModule)
    (x : (barTensor M L).V) : ∃ n, x ∈ barStageV M L n := by
  classical
  exact DirectSum.induction_on x ⟨0, zero_mem _⟩
    (fun s y => ⟨s + 1, barLayerIncl_mem_stage M L (Nat.lt_succ_self s) y⟩)
    (fun _ _ ⟨n, hn⟩ ⟨m, hm⟩ => ⟨max n m,
      add_mem (barStageV_mono M L (le_max_left n m) hn)
        (barStageV_mono M L (le_max_right n m) hm)⟩)

open DirectSum in
/-- A family of length-preserving maps, one on each layer, as an endomorphism of the bar. -/
noncomputable def barLayerMap (M : C.RightModule) (L : C.LeftModule)
    (G : ∀ s, (barLayer M L s).V →ₗ[k] (barLayer M L s).V) :
    (barTensor M L).V →ₗ[k] (barTensor M L).V :=
  show (⨁ s : ℕ, (barLayer M L s).V) →ₗ[k] (⨁ s : ℕ, (barLayer M L s).V) from
    DirectSum.lmap G

theorem barLayerMap_incl (M : C.RightModule) (L : C.LeftModule)
    (G : ∀ s, (barLayer M L s).V →ₗ[k] (barLayer M L s).V) (s : ℕ) (x : (barLayer M L s).V) :
    barLayerMap M L G (barLayerIncl M L s x) = barLayerIncl M L s (G s x) :=
  DirectSum.lmap_lof G s x

/-- Error of a family of length-preserving maps against the full differential. When each map
contracts the internal differential of its layer, this lowers bar length (X l.253-258). -/
noncomputable def barResidual (M : C.RightModule) (L : C.LeftModule)
    (G : ∀ s, (barLayer M L s).V →ₗ[k] (barLayer M L s).V) :
    (barTensor M L).V →ₗ[k] (barTensor M L).V :=
  LinearMap.id - ((barTensor M L).d ∘ₗ barLayerMap M L G +
    barLayerMap M L G ∘ₗ (barTensor M L).d)

theorem barResidual_apply (M : C.RightModule) (L : C.LeftModule)
    (G : ∀ s, (barLayer M L s).V →ₗ[k] (barLayer M L s).V) (x : (barTensor M L).V) :
    barResidual M L G x = x - ((barTensor M L).d (barLayerMap M L G x) +
      barLayerMap M L G ((barTensor M L).d x)) := rfl

/-- The residual is a chain endomorphism, independently of the contraction identity. -/
theorem barResidual_d (M : C.RightModule) (L : C.LeftModule)
    (G : ∀ s, (barLayer M L s).V →ₗ[k] (barLayer M L s).V) (x : (barTensor M L).V) :
    (barTensor M L).d (barResidual M L G x) = barResidual M L G ((barTensor M L).d x) := by
  simp only [barResidual_apply, map_sub, map_add, GComplex.d_d, map_zero, zero_add, add_zero]

section Layerwise

variable (M : C.RightModule) (L : C.LeftModule)
  (G : ∀ s, (barLayer M L s).V →ₗ[k] (barLayer M L s).V)
  (hG : ∀ s x, (barLayer M L s).d (G s x) + G s ((barLayer M L s).d x) = x)
include hG

theorem barResidual_incl_zero (x : (barLayer M L 0).V) :
    barResidual M L G (barLayerIncl M L 0 x) = 0 := by
  simp only [barResidual_apply, barLayerMap_incl, barTensor_d_layerIncl_zero]
  rw [← map_add, hG 0 x, sub_self]

theorem barResidual_incl_succ (s : ℕ) (x : (barLayer M L (s + 1)).V) :
    barResidual M L G (barLayerIncl M L (s + 1) x) =
      -barLayerIncl M L s (barOuter M L s (G (s + 1) x) + G s (barOuter M L s x)) := by
  simp only [barResidual_apply, barLayerMap_incl, barTensor_d_layerIncl_succ, map_add]
  rw [eq_sub_of_add_eq (hG (s + 1) x), map_sub]
  abel

/-- The contraction error lowers the actual bar filtration by one (X l.253-258). -/
theorem barResidual_stage (n : ℕ) :
    barStageV M L (n + 1) ≤ (barStageV M L n).comap (barResidual M L G) := by
  refine barStageV_le M L (n + 1) fun s hs x => ?_
  cases s with
  | zero => simp only [Submodule.mem_comap, barResidual_incl_zero M L G hG, Submodule.zero_mem]
  | succ s =>
    rw [Submodule.mem_comap, barResidual_incl_succ M L G hG]
    exact neg_mem (barLayerIncl_mem_stage M L (Nat.lt_of_succ_lt_succ hs) _)

/-- A cycle of finite bar length bounds when the internal layers contract. The induction
is on actual support, so unbounded complexes cause no convergence problem (X l.253-258). -/
theorem barStageV_cycle_bounds (n : ℕ) (x : (barTensor M L).V) (hx : x ∈ barStageV M L n)
    (hc : (barTensor M L).d x = 0) : ∃ y, (barTensor M L).d y = x := by
  induction n generalizing x with
  | zero =>
    exact ⟨0, by simpa only [map_zero] using
      (show x = 0 from by simpa only [barStageV_zero, Submodule.mem_bot] using hx).symm⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih (barResidual M L G x) (barResidual_stage M L G hG n hx)
      (by rw [barResidual_d, hc, map_zero])
    refine ⟨barLayerMap M L G x + y, ?_⟩
    rw [map_add, hy, barResidual_apply, hc, map_zero, add_zero]
    abel

/-- If every internal bar layer is contractible, the bar tensor is acyclic, over any commutative
ring (X l.253-258). -/
theorem barTensor_acyclic_of_layer_contractions : (barTensor M L).Acyclic :=
  GComplex.acyclic_of_cycles_bound fun x hc =>
    (barStageV_exhaustive M L x).elim fun n hx => barStageV_cycle_bounds M L G hG n x hx hc

end Layerwise

/-! ### Contracting the left module -/

/-- An objectwise linear contraction induces contractions of all internal bar layers.
The Koszul signs are supplied by `mapLayer true` (X l.253-258). -/
theorem mapLayer_contraction (M : C.RightModule) (L : C.LeftModule)
    (g : ∀ c, (L.obj c).V →ₗ[k] (L.obj c).V)
    (hg : ∀ c x, (L.obj c).d (g c x) + g c ((L.obj c).d x) = x)
    (s : ℕ) (x : (barLayer M L s).V) :
    (barLayer M L s).d (mapLayer true M g s x) +
      mapLayer true M g s ((barLayer M L s).d x) = x := by
  simpa only [sg_true, neg_smul, one_smul, sub_neg_eq_add, Bool.not_true, mapLayer_id] using
    mapLayer_d true M g (fun _ => LinearMap.id)
      (fun c x => by simpa only [sg_true, neg_smul, one_smul, sub_neg_eq_add,
        LinearMap.id_apply] using hg c x) s x

/-- Contractible objectwise left modules have acyclic bar tensors with every right
module, over any commutative ring (X l.253-258). -/
theorem barTensor_acyclic_of_contractions (M : C.RightModule) (L : C.LeftModule)
    (g : ∀ c, (L.obj c).V →ₗ[k] (L.obj c).V)
    (hg : ∀ c x, (L.obj c).d (g c x) + g c ((L.obj c).d x) = x) :
    (barTensor M L).Acyclic :=
  barTensor_acyclic_of_layer_contractions M L (mapLayer true M g) (mapLayer_contraction M L g hg)

/-- Over a field, the actual direct-sum bar tensor with an objectwise acyclic left module
is acyclic. No connective hypothesis is needed on the right module (X l.253-258). -/
theorem barTensor_acyclic {K : Type} [Field K] {D : DGCat K}
    (M : D.RightModule) (L : D.LeftModule) (hL : ∀ c, (L.obj c).Acyclic) :
    (barTensor M L).Acyclic := by
  choose g hg using fun c => (hL c).exists_contraction
  exact barTensor_acyclic_of_contractions M L g hg

/-! ### Contracting the right module -/

/-- Objectwise linear maps of a right module, acting on the first factor of a layer:
`m ⊗ t ↦ f m ⊗ t`. -/
noncomputable def mapRLayerV (M : C.RightModule) (W : C.Obj → GComplex k)
    (f : ∀ c, (M.obj c).V →ₗ[k] (M.obj c).V) : (layerW M W).V →ₗ[k] (layerW M W).V :=
  show BarLayerV M W →ₗ[k] BarLayerV M W from
    DirectSum.lmap (fun c => TensorProduct.map (f c) (LinearMap.id : (W c).V →ₗ[k] (W c).V))

open TensorProduct in
theorem mapRLayerV_gen (M : C.RightModule) (W : C.Obj → GComplex k)
    (f : ∀ c, (M.obj c).V →ₗ[k] (M.obj c).V) (c : C.Obj) (m : (M.obj c).V) (t : (W c).V) :
    mapRLayerV M W f (layerGen M W c m t) = layerGen M W c (f c m) t := by
  classical
  exact DirectSum.lmap_lof
    (fun c => TensorProduct.map (f c) (LinearMap.id : (W c).V →ₗ[k] (W c).V)) c (m ⊗ₜ[k] t)

/-- A contraction of the first factor contracts a layer when it anticommutes with the parity
operator, which the Koszul sign `d (m ⊗ t) = d m ⊗ t + sgn m ⊗ d t` requires. -/
theorem mapRLayerV_contraction (M : C.RightModule) (W : C.Obj → GComplex k)
    (f : ∀ c, (M.obj c).V →ₗ[k] (M.obj c).V)
    (hf : ∀ c x, (M.obj c).d (f c x) + f c ((M.obj c).d x) = x)
    (hodd : ∀ c x, f c ((M.obj c).sgn x) = -(M.obj c).sgn (f c x)) (x : (layerW M W).V) :
    (layerW M W).d (mapRLayerV M W f x) + mapRLayerV M W f ((layerW M W).d x) = x := by
  suffices h : (layerW M W).d ∘ₗ mapRLayerV M W f + mapRLayerV M W f ∘ₗ (layerW M W).d =
      LinearMap.id from LinearMap.congr_fun h x
  refine layerW_ext fun c m t => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, mapRLayerV_gen,
    layerW_d_gen, map_add, hodd, map_neg, LinearMap.neg_apply]
  conv_rhs => rw [← hf c m]
  rw [map_add, LinearMap.add_apply]
  abel

/-- Contractible objectwise right modules have acyclic bar tensors with every left module, when
the contractions anticommute with the parity operators (X l.253-258). -/
theorem barTensor_acyclic_of_right_contractions (M : C.RightModule) (L : C.LeftModule)
    (f : ∀ c, (M.obj c).V →ₗ[k] (M.obj c).V)
    (hf : ∀ c x, (M.obj c).d (f c x) + f c ((M.obj c).d x) = x)
    (hodd : ∀ c x, f c ((M.obj c).sgn x) = -(M.obj c).sgn (f c x)) :
    (barTensor M L).Acyclic :=
  barTensor_acyclic_of_layer_contractions M L (fun s => mapRLayerV M (barT L s) f)
    (fun s => mapRLayerV_contraction M (barT L s) f hf hodd)

/-- Over a field, the actual direct-sum bar tensor with an objectwise acyclic right module
is acyclic, for arbitrary left modules (X l.253-258). -/
theorem barTensor_acyclic_right {K : Type} [Field K] {D : DGCat K}
    (M : D.RightModule) (L : D.LeftModule) (hM : ∀ c, (M.obj c).Acyclic) :
    (barTensor M L).Acyclic := by
  choose f hf hodd using fun c => (hM c).exists_odd_contraction
  exact barTensor_acyclic_of_right_contractions M L f hf hodd

/-! ### Additivity of the maps induced by objectwise linear maps -/

private theorem acyclicMapStep_add (o : Bool) {W W' : C.Obj → GComplex k}
    (g₁ g₂ : ∀ c, (W c).V →ₗ[k] (W' c).V) (c : C.Obj) :
    mapStep o (fun c => g₁ c + g₂ c) c = mapStep o g₁ c + mapStep o g₂ c := by
  refine barStep_ext fun c' a t => ?_
  simp only [mapStep_gen, LinearMap.add_apply, map_add]

private theorem acyclicMapT_add (o : Bool) {L L' : C.LeftModule}
    (g₁ g₂ : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) :
    ∀ (s : ℕ) (c : C.Obj), mapT o (fun c => g₁ c + g₂ c) s c =
      mapT o g₁ s c + mapT o g₂ s c
  | 0 => fun _ => rfl
  | s + 1 => fun c =>
    (congrArg (fun f => mapStep o f c) (funext fun c => acyclicMapT_add o g₁ g₂ s c)).trans
      (acyclicMapStep_add o (mapT o g₁ s) (mapT o g₂ s) c)

private theorem acyclicMapLayerW_add (o : Bool) (M : C.RightModule) {W W' : C.Obj → GComplex k}
    (g₁ g₂ : ∀ c, (W c).V →ₗ[k] (W' c).V) :
    mapLayerW o M (fun c => g₁ c + g₂ c) = mapLayerW o M g₁ + mapLayerW o M g₂ := by
  refine layerW_ext fun c m t => ?_
  simp only [mapLayerW_gen, LinearMap.add_apply, map_add]

private theorem acyclicMapLayer_add (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (g₁ g₂ : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) (s : ℕ) :
    mapLayer o M (fun c => g₁ c + g₂ c) s = mapLayer o M g₁ s + mapLayer o M g₂ s :=
  (congrArg (fun f => mapLayerW o M f) (funext fun c => acyclicMapT_add o g₁ g₂ s c)).trans
    (acyclicMapLayerW_add o M (mapT o g₁ s) (mapT o g₂ s))

private theorem acyclicBarMapV_add (o : Bool) (M : C.RightModule) {L L' : C.LeftModule}
    (g₁ g₂ : ∀ c, (L.obj c).V →ₗ[k] (L'.obj c).V) :
    barMapV o M (fun c => g₁ c + g₂ c) = barMapV o M g₁ + barMapV o M g₂ := by
  refine barTensor_ext fun s x => ?_
  simp only [barMapV_incl, acyclicMapLayer_add, LinearMap.add_apply, map_add]

/-! ### Exactness of the bar cone on total cohomology -/

variable {L L' : C.LeftModule}

/-- The second projection of a cone of modules at one object (X l.253-258). -/
def coneQ (φ : L.Hom L') (c : C.Obj) :
    ((LeftModule.cone φ).obj c).V →ₗ[k] (L'.obj c).V :=
  LinearMap.snd k (L.obj c).V (L'.obj c).V

/-- The second projection of the bar cone, as a linear map (X l.253-258).
It need not be a chain map. -/
noncomputable def barConeQ (M : C.RightModule) (φ : L.Hom L') :
    (barTensor M (LeftModule.cone φ)).V →ₗ[k] (barTensor M L').V :=
  barMapV false M (coneQ φ)

theorem barConeQ_I (M : C.RightModule) (φ : L.Hom L') (x : (barTensor M L').V) :
    barConeQ M φ (barConeI M φ x) = x :=
  (barMapV_comp false false M (coneQ φ) (coneI φ) x).trans (barMapV_id M x)

theorem barCone_decomp (M : C.RightModule) (φ : L.Hom L')
    (u : (barTensor M (LeftModule.cone φ)).V) :
    barConeJ M φ (barConeP M φ u) + barConeI M φ (barConeQ M φ u) = u := by
  rw [barConeJ, barConeP, barConeI, barConeQ, barMapV_comp, barMapV_comp,
    Bool.xor_self, Bool.xor_self, ← LinearMap.add_apply, ← acyclicBarMapV_add]
  exact (barMapV_congr (L := LeftModule.cone φ) (L' := LeftModule.cone φ)
    false M (g' := fun _ => LinearMap.id)
    (fun _ p => Prod.ext (add_zero p.1) (zero_add p.2)) u).trans (barMapV_id M u)

/-- Exactness at the first bar tensor, without a homogeneous representative hypothesis
(X l.253-258). -/
theorem barCone_exact_total (M : C.RightModule) (φ : L.Hom L')
    (hcone : (barTensor M (LeftModule.cone φ)).Acyclic)
    (z : (barTensor M L).V) (hz : (barTensor M L).d z = 0)
    (w : (barTensor M L').V) (hw : (barTensor M L').d w = (barMap M φ).f z) :
    ∃ v, (barTensor M L).d v = z := by
  have hJ : (barTensor M (LeftModule.cone φ)).d (barConeJ M φ z) =
      barConeI M φ ((barMap M φ).f z) := by
    simpa only [hz, map_zero, add_zero] using barConeJ_d M φ z
  have hu : (barTensor M (LeftModule.cone φ)).d
      (barConeJ M φ z - barConeI M φ w) = 0 := by
    rw [map_sub, hJ, barConeI_d, hw, sub_self]
  obtain ⟨u, hu'⟩ := hcone.cycle_bounds _ hu
  have hP : (barTensor M L).d (barConeP M φ u) + z = 0 := by
    simpa only [hu', map_sub, barConeP_J, barConeP_I, sub_zero] using barConeP_d M φ u
  exact ⟨-barConeP M φ u, (map_neg _ _).trans
    (neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hP))⟩

theorem barMap_mapH_eq_zero_of_cone (M : C.RightModule) (φ : L.Hom L')
    (hcone : (barTensor M (LeftModule.cone φ)).Acyclic)
    (ξ : (barTensor M L).H) (hξ : (barMap M φ).mapH ξ = 0) : ξ = 0 := by
  obtain ⟨z, hz, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.cls_eq_zero_iff_exists] at hξ
  exact (GComplex.cls_eq_zero_iff_exists _ z hz).mpr
    (hξ.elim fun w hw => barCone_exact_total M φ hcone z hz w hw)

/-- An acyclic tested cone gives surjectivity on total cohomology (X l.253-258). -/
theorem barMap_surjective_of_cone (M : C.RightModule) (φ : L.Hom L')
    (hcone : (barTensor M (LeftModule.cone φ)).Acyclic) :
    Function.Surjective (barMap M φ).mapH := by
  intro ξ
  obtain ⟨w, hw, rfl⟩ := GComplex.exists_cls ξ
  obtain ⟨u, hu⟩ := hcone.cycle_bounds (barConeI M φ w) (by rw [barConeI_d, hw, map_zero])
  have hp : (barTensor M L).d (barConeP M φ u) = 0 := by
    simpa only [hu, barConeP_I, add_zero] using barConeP_d M φ u
  have hJ : (barTensor M (LeftModule.cone φ)).d (barConeJ M φ (barConeP M φ u)) =
      barConeI M φ ((barMap M φ).f (barConeP M φ u)) := by
    simpa only [hp, map_zero, add_zero] using barConeJ_d M φ (barConeP M φ u)
  have he := congrArg (barTensor M (LeftModule.cone φ)).d (barCone_decomp M φ u)
  rw [map_add, hJ, barConeI_d, ← map_add, hu] at he
  have hw' : (barMap M φ).f (barConeP M φ u) +
      (barTensor M L').d (barConeQ M φ u) = w :=
    Function.LeftInverse.injective (barConeQ_I M φ) he
  exact ⟨(barTensor M L).cls (barConeP M φ u) hp,
    ((barMap M φ).mapH_cls _ hp).trans
      (GComplex.cls_eq_of_sub_eq_d _ hw ((barMap M φ).map_closed hp)
        (barConeQ M φ u) (eq_sub_of_add_eq' hw')).symm⟩

/-- An acyclic tested module cone makes the induced bar map a quasi-isomorphism
(X l.253-258). -/
theorem barMap_quasiIso_of_cone (M : C.RightModule) (φ : L.Hom L')
    (hcone : (barTensor M (LeftModule.cone φ)).Acyclic) : (barMap M φ).QuasiIso :=
  ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr
      (barMap_mapH_eq_zero_of_cone M φ hcone)),
    barMap_surjective_of_cone M φ hcone⟩

/-- The direct-sum two-sided bar preserves objectwise quasi-isomorphisms of left modules
over a field, for arbitrary right modules (X l.253-258; F l.214-216). -/
theorem barMap_quasiIso {K : Type} [Field K] {D : DGCat K}
    (M : D.RightModule) {A B : D.LeftModule} (φ : A.Hom B)
    (hφ : ∀ c, (φ.app c).QuasiIso) : (barMap M φ).QuasiIso :=
  barMap_quasiIso_of_cone M φ (barTensor_acyclic M (LeftModule.cone φ)
    (fun c => (φ.app c).acyclic_cone (hφ c)))

end ExoticS4.DGCat
