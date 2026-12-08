import ExoticS4.Paper.Manifold.SatelliteCornerCompatibility

/-!
# Smooth atlas on the compact marked satellite bar

The two physical banks, four inner cuff charts and three charts of the joining
annulus give half-space coordinates on the original compact pushout.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite
namespace BarAtlas

open AnnulusEndpoint

private def pants (p : ℕ) (hp : Odd p) : OpenPartialHomeomorph (Bar p hp) RegularPants.Bank :=
  have : Nonempty RegularPants.Bank := ⟨(InnerCorner.bankChange p hp false false).symm ((1,0),0)⟩
  ((RegularPants.toBar_isOpenEmbedding p hp).toOpenPartialHomeomorph _).symm

private def exterior (p : ℕ) (hp : Odd p) : OpenPartialHomeomorph (Bar p hp) (ExteriorBank.away p hp) :=
  have : Nonempty (ExteriorBank.away p hp) := ⟨(ExteriorBank.change p hp none).symm ((1,0),0)⟩
  ((ExteriorBank.includeBank_isOpenEmbedding p hp).toOpenPartialHomeomorph _).symm

private def inner (p : ℕ) (hp : Odd p) (a : Bool × Bool) : OpenPartialHomeomorph (Bar p hp) CornerSpace :=
  (InnerCorner.chart p hp a.1 a.2).trans smoothCornerCoordinates.toOpenPartialHomeomorph

private theorem exterior_avoids_pants (p : ℕ) (hp : Odd p) (x : ExteriorBank.away p hp) :
    ExteriorBank.includeBank p hp x ∉ range (fromPants p hp) := by
  rintro ⟨z,hz⟩
  obtain ⟨u,-,hu⟩ := (bar_identify_iff p hp z x.val).mp hz
  exact x.property ⟨u,hu⟩

private theorem pants_exterior (p : ℕ) (hp : Odd p) : Disjoint (pants p hp).source (exterior p hp).source := by
  apply disjoint_left.mpr
  rintro _ ⟨z,-,rfl⟩ ⟨w,-,hw⟩
  exact exterior_avoids_pants p hp w ⟨_,hw.symm⟩

private theorem inner_exterior (p : ℕ) (hp : Odd p) (a : Bool × Bool) :
    Disjoint (inner p hp a).source (exterior p hp).source := by
  apply disjoint_left.mpr
  rintro _ hi ⟨w,-,rfl⟩
  obtain ⟨q,-,-,hq⟩ := (InnerCorner.mem_chart_source_iff p hp a.1 a.2 _).mp hi.1
  exact exterior_avoids_pants p hp w ⟨_,hq⟩

private theorem inner_outer (p : ℕ) (hp : Odd p) (a : Bool × Bool) (i : Option Bool) :
    Disjoint (inner p hp a).source (typedChart p hp i).source := by
  apply disjoint_left.mpr
  intro x hi ho
  apply disjoint_left.mp (InnerCorner.disjoint_outer_patch p hp a.1) hi.1.1
  cases i <;> exact ho.1.1

section Change

variable {X Y X' Y' M : Type*}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace M]
  {E F H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] {J : ModelWithCorners ℝ E H} {L : ModelWithCorners ℝ F K}
  [ChartedSpace H X] [ChartedSpace K Y] [ChartedSpace (EuclideanHalfSpace 3) X'] [ChartedSpace (EuclideanHalfSpace 3) Y']

private def after (a : OpenPartialHomeomorph M X) (d : X ≃ₘ⟮J,𝓡∂ 3⟯ X') :
    OpenPartialHomeomorph M X' := a.trans d.toHomeomorph.toOpenPartialHomeomorph

private theorem after_smooth (a : OpenPartialHomeomorph M X) (b : OpenPartialHomeomorph M Y)
    (d : X ≃ₘ⟮J,𝓡∂ 3⟯ X') (v : Y ≃ₘ⟮L,𝓡∂ 3⟯ Y')
    (h : ContMDiffOn J L ∞ (a.symm.trans b) (a.symm.trans b).source) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ((after a d).symm.trans (after b v))
      ((after a d).symm.trans (after b v)).source := by
  intro q hq
  have hs : d.symm q ∈ (a.symm.trans b).source := ⟨hq.1.2,hq.2.1⟩
  exact ((v.contMDiff.contMDiffAt.comp _ ((h _ hs).contMDiffAt ((a.symm.trans b).open_source.mem_nhds hs))).comp
    _ d.symm.contMDiff.contMDiffAt).contMDiffWithinAt

private theorem smooth_disjoint (a : OpenPartialHomeomorph M X) (b : OpenPartialHomeomorph M Y)
    (hd : Disjoint a.source b.source) : ContMDiffOn J L ∞ (a.symm.trans b) (a.symm.trans b).source :=
  fun _ h ↦ (disjoint_left.mp hd (a.map_target h.1) h.2).elim

private theorem smooth_same (a : OpenPartialHomeomorph M X) :
    ContMDiffOn J J ∞ (a.symm.trans a) (a.symm.trans a).source :=
  contMDiff_id.contMDiffOn.congr fun _ h ↦ a.right_inv h.1

end Change

private inductive Piece where
  | pants | exterior | inner (a : Bool × Bool) | outer (i : Option Bool)

private abbrev Target (p : ℕ) (hp : Odd p) : Piece → Type
  | .pants => RegularPants.Bank
  | .exterior => ExteriorBank.away p hp
  | .inner _ | .outer _ => cornerDomain

private instance (p : ℕ) (hp : Odd p) (j : Piece) : TopologicalSpace (Target p hp j) := by
  cases j <;> dsimp [Target] <;> infer_instance
private instance (p : ℕ) (hp : Odd p) (j : Piece) : ChartedSpace (EuclideanHalfSpace 3) (Target p hp j) := by
  cases j <;> dsimp [Target] <;> infer_instance
private instance (p : ℕ) (hp : Odd p) (j : Piece) : IsManifold (𝓡∂ 3) ∞ (Target p hp j) := by
  cases j <;> dsimp [Target] <;> infer_instance

private def place (p : ℕ) (hp : Odd p) : (j : Piece) → OpenPartialHomeomorph (Bar p hp) (Target p hp j)
  | .pants => after (pants p hp) (Diffeomorph.refl (𝓡∂ 3) _ ∞)
  | .exterior => after (exterior p hp) (Diffeomorph.refl (𝓡∂ 3) _ ∞)
  | .inner a => after (inner p hp a) cornerDiffeomorph
  | .outer i => after (typedChart p hp i) cornerDiffeomorph

private theorem compatible (p : ℕ) (hp : Odd p) (i j : Piece) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ((place p hp i).symm.trans (place p hp j))
      ((place p hp i).symm.trans (place p hp j)).source := by
  cases i <;> cases j <;> apply after_smooth
  case pants.pants | exterior.exterior => exact smooth_same _
  case pants.exterior => exact smooth_disjoint _ _ (pants_exterior p hp)
  case exterior.pants => exact smooth_disjoint _ _ (pants_exterior p hp).symm
  case inner.exterior a => exact smooth_disjoint _ _ (inner_exterior p hp a)
  case exterior.inner a => exact smooth_disjoint _ _ (inner_exterior p hp a).symm
  case inner.outer a i => exact smooth_disjoint _ _ (inner_outer p hp a i)
  case outer.inner i a => exact smooth_disjoint _ _ (inner_outer p hp a i).symm
  case inner.inner a b =>
    by_cases h : a = b
    · subst b; exact smooth_same _
    exact smooth_disjoint _ _ (disjoint_left.mpr fun _ ha hb ↦
      disjoint_left.mp (InnerCorner.disjoint_chart_sources p hp h) ha.1 hb.1)
  case outer.outer i j => exact typedChart_compatible p hp i j
  case pants.inner a => exact InnerCorner.bankChange_smooth p hp a.1 a.2
  case inner.pants a => exact InnerCorner.bankChange_symm_smooth p hp a.1 a.2
  case pants.outer i => exact RegularPants.outerChange_smooth p hp i
  case outer.pants i => exact RegularPants.outerChange_symm_smooth p hp i
  case exterior.outer i => exact ExteriorBank.change_smooth p hp i
  case outer.exterior i => exact ExteriorBank.change_symm_smooth p hp i

private theorem covers (p : ℕ) (hp : Odd p) (x : Bar p hp) : ∃ i, x ∈ (place p hp i).source := by
  rcases RegularPants.bar_cover p hp x with ⟨w,rfl⟩ | ⟨c,u,h⟩ | ⟨w,rfl⟩ | h | h | h
  · exact ⟨.pants,⟨⟨w,mem_univ _,rfl⟩,mem_univ _⟩⟩
  · exact ⟨.inner (c,u),⟨⟨h,mem_univ _⟩,mem_univ _⟩⟩
  · exact ⟨.exterior,⟨⟨w,mem_univ _,rfl⟩,mem_univ _⟩⟩
  · exact ⟨.outer none,⟨(Set.ext_iff.mp (typedChart_middle_source p hp) _).mpr h,mem_univ _⟩⟩
  · exact ⟨.outer (some false),⟨(Set.ext_iff.mp (typedChart_endpoint_source p hp false) _).mpr h,mem_univ _⟩⟩
  · exact ⟨.outer (some true),⟨(Set.ext_iff.mp (typedChart_endpoint_source p hp true) _).mpr h,mem_univ _⟩⟩

private def domain (p : ℕ) (hp : Odd p) (j : Piece) : Opens (Target p hp j) :=
  ⟨(place p hp j).target,(place p hp j).open_target⟩

private def incl (p : ℕ) (hp : Odd p) (j : Piece) (q : domain p hp j) : Bar p hp :=
  (place p hp j).symm q.val

private theorem incl_open (p : ℕ) (hp : Odd p) (j : Piece) : IsOpenEmbedding (incl p hp j) := by
  let e := place p hp j
  exact e.open_source.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.symm.isOpenEmbedding

private theorem incl_cover (p : ℕ) (hp : Odd p) (x : Bar p hp) : ∃ i y, incl p hp i y = x := by
  obtain ⟨i,hi⟩ := covers p hp x
  exact ⟨i,⟨place p hp i x,(place p hp i).map_source hi⟩,(place p hp i).left_inv hi⟩

private theorem overlap (p : ℕ) (hp : Odd p) (i j : Piece) (x : domain p hp i) (y : domain p hp j)
    (hxy : incl p hp i x = incl p hp j y) :
    ∃ T : domain p hp i → domain p hp j, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ T x ∧
      incl p hp j ∘ T =ᶠ[𝓝 x] incl p hp i := by
  classical
  let a := place p hp i
  let b := place p hp j
  let g := a.symm.trans b
  have hx : incl p hp i x ∈ b.source := hxy.symm ▸ b.map_target y.property
  have hs : x.val ∈ g.source := ⟨x.property,hx⟩
  let T (u : domain p hp i) : domain p hp j :=
    if h : g u.val ∈ b.target then ⟨g u.val,h⟩ else y
  have near : ∀ᶠ u in 𝓝 x, incl p hp i u ∈ b.source :=
    (incl_open p hp i).continuous.continuousAt (b.open_source.mem_nhds hx)
  have he : Subtype.val ∘ T =ᶠ[𝓝 x] g ∘ Subtype.val := by
    filter_upwards [near] with u hu
    exact congrArg Subtype.val (dite_eq_left (b.map_source hu) : T u = _)
  have hg := ((compatible p hp i j _ hs).contMDiffAt (g.open_source.mem_nhds hs)).comp x
    (isLocalDiffeomorph_subtype_val x).contMDiffAt
  refine ⟨T,(TauCeti.ContMDiffAt.subtypeVal_comp_iff (domain p hp j) T x).mp (hg.congr_of_eventuallyEq he),?_⟩
  filter_upwards [near] with u hu
  change b.symm (T u).val = incl p hp i u
  rw [show T u = ⟨g u.val,b.map_source hu⟩ from dite_eq_left _]
  exact b.left_inv hu

/-- The compact satellite bar in its physical pants, exterior and annulus charts. -/
instance barChartedSpace (p : ℕ) (hp : Odd p) : ChartedSpace (EuclideanHalfSpace 3) (Bar p hp) :=
  TauCeti.chartedSpaceOfIsOpenEmbedding (incl_open p hp) (incl_cover p hp)

/-- The marked compact satellite pushout is a smooth three-manifold with boundary. -/
instance barIsManifold (p : ℕ) (hp : Odd p) : IsManifold (𝓡∂ 3) ∞ (Bar p hp) :=
  TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding (incl_open p hp) (incl_cover p hp) (overlap p hp)

private theorem incl_local (p : ℕ) (hp : Odd p) (j : Piece) :
    IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (incl p hp j) :=
  TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (incl_open p hp) (incl_cover p hp) (overlap p hp) j

private theorem place_local (p : ℕ) (hp : Odd p) (i : Piece) {x : Bar p hp} (hx : x ∈ (place p hp i).source) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (place p hp i) x := by
  let e := place p hp i
  let q : domain p hp i := ⟨e x,e.map_source hx⟩
  have he : e ∘ incl p hp i = (Subtype.val : domain p hp i → Target p hp i) :=
    funext fun y ↦ e.right_inv y.property
  have hg := IsLocalDiffeomorphAt.of_comp_right (e := incl p hp i) (f := (e : Bar p hp → Target p hp i))
    ((he.symm ▸ isLocalDiffeomorph_subtype_val q) : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ _ q) (incl_local p hp i q)
  exact (show incl p hp i q = x from e.left_inv hx) ▸ hg

private theorem place_symm_local (p : ℕ) (hp : Odd p) (i : Piece) {x : Target p hp i} (hx : x ∈ (place p hp i).target) :
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (place p hp i).symm x :=
  IsLocalDiffeomorphAt.of_comp_right (e := (Subtype.val : domain p hp i → Target p hp i))
    (f := ((place p hp i).symm : Target p hp i → Bar p hp))
    (incl_local p hp i ⟨x,hx⟩) (isLocalDiffeomorph_subtype_val _)

/-- The regular physical pants bank preserves the smooth charts at every point. -/
theorem pants_local (p : ℕ) (hp : Odd p) :
    IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (RegularPants.toBar p hp) :=
  fun x ↦ place_symm_local p hp .pants (x := x) ⟨mem_univ _,mem_univ _⟩

/-- Inclusion of the unglued open part of the compact satellite exterior is smooth up to its boundary. -/
theorem exterior_local (p : ℕ) (hp : Odd p) :
    IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ (ExteriorBank.includeBank p hp) :=
  fun x ↦ place_symm_local p hp .exterior (x := x) ⟨mem_univ _,mem_univ _⟩

/-- All four original rounded inner-cuff charts give smooth angular half-plane coordinates. -/
theorem inner_local (p : ℕ) (hp : Odd p) (c u : Bool) {x : Bar p hp}
    (hx : x ∈ (InnerCorner.chart p hp c u).source) :
    IsLocalDiffeomorphAt (𝓡∂ 3) CornerModel ∞ (fun w ↦ smoothCornerCoordinates (InnerCorner.chart p hp c u w)) x := by
  exact IsLocalDiffeomorphAt.of_comp_left (f := cornerDiffeomorph)
    (e := fun w ↦ smoothCornerCoordinates (InnerCorner.chart p hp c u w))
    (place_local p hp (.inner (c,u)) ⟨⟨hx,mem_univ _⟩,mem_univ _⟩) (cornerDiffeomorph.isLocalDiffeomorph _)
    (smoothCornerCoordinates.continuous.continuousAt.comp ((InnerCorner.chart p hp c u).continuousAt hx))

/-- The signed middle chart and both original endpoint charts are smooth on their exact sources. -/
theorem outer_local (p : ℕ) (hp : Odd p) (i : Option Bool) {x : Bar p hp} (hx : x ∈ (typedChart p hp i).source) :
    IsLocalDiffeomorphAt (𝓡∂ 3) CornerModel ∞ (typedChart p hp i) x :=
  IsLocalDiffeomorphAt.of_comp_left (f := cornerDiffeomorph) (e := (typedChart p hp i : Bar p hp → CornerSpace))
    (place_local p hp (.outer i) ⟨hx,mem_univ _⟩) (cornerDiffeomorph.isLocalDiffeomorph _)
    ((typedChart p hp i).continuousAt hx)

end BarAtlas
end ExoticS4.KnotBar.Satellite.MarkedSatellite
