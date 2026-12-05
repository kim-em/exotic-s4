/-
The radial input-ball germ as a product collar (F l.590-598).
-/
module

public import ExoticS4.Lib.Movie.Germs
public import TauCeti.Geometry.Manifold.Instances.Cylinder

/-!
# The input-ball collar dictionary

Use TauCeti's smooth polar coordinates, with the unit sphere at time one. The
surface's full defining map becomes independent of the radial coordinate; on the
exterior side its carrier becomes the spherical link times a half-interval.
Only the specified ball chart is used. This does not shrink or move input balls.
The spherical link atlas and finite components are the separate GM.1d adapter.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie.RadialCollar

open Set Metric Filter TauCeti
open scoped Manifold ContDiff Topology

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- The parameter space of the input sphere in its specified ball chart. -/
abbrev Sphere := sphere (0 : E4) 1

/-- The same defining normal map, read on the input sphere (F l.596-598). -/
def linkMap (L : FramedLink) : Sphere → E2 := fun u => L.f u

/-- The specified input chart in smooth polar coordinates. -/
def chart {W : Type} (β : E4 → W) : Sphere × ℝ → W := β ∘ polar

/-- The radial collar keeps the full normal defining map constant in time, so no
framing twist is forgotten (F l.596-598). -/
theorem comp_polar (L : FramedLink) : L.f ∘ polar = linkMap L ∘ Prod.fst := by
  exact funext fun p => by
    simpa only [Function.comp_apply, polar_apply, linkMap] using
      (L.f_smul (Real.exp (p.2 - 1)) (Real.exp_pos _) (p.1 : E4))

variable {W : Type}

/-- The existing radial boundary condition at a point of the ambient ball chart. -/
def RadialCondition (S : SurfaceData W) (β : E4 → W) (L : FramedLink) (y : E4) : Prop :=
  S.f (β y) = L.f y ∧ (1 ≤ ‖y‖ → (β y ∈ S.carrier ↔ y ∈ L.cone))

/-- The same condition in product coordinates, retaining the normal map, on the
exterior half of the collar (F l.590-598). -/
def ProductCondition (S : SurfaceData W) (β : E4 → W) (L : FramedLink)
    (p : Sphere × ℝ) : Prop :=
  S.f (chart β p) = linkMap L p.1 ∧
    (1 ≤ p.2 → (chart β p ∈ S.carrier ↔ (p.1 : E4) ∈ L.cone))

/-- F l.590-598: polar coordinates identify both the actual surface carrier and its
framing equation, including which half of the collar is outside the input ball. -/
theorem condition_polar_iff (S : SurfaceData W) (β : E4 → W) (L : FramedLink)
    (p : Sphere × ℝ) : RadialCondition S β L (polar p) ↔ ProductCondition S β L p := by
  simp only [RadialCondition, ProductCondition, chart, Function.comp_apply,
    polar_apply, linkMap, norm_smul, norm_eq_of_mem_sphere p.1,
    Real.norm_of_nonneg (Real.exp_pos (p.2 - 1)).le, mul_one,
    Real.one_le_exp_iff, sub_nonneg,
    L.f_smul _ (Real.exp_pos _) _, L.smul_mem_cone _ (Real.exp_pos _) _]

/-- A ball chart becomes smooth local product coordinates along its input sphere.
This is a statement about the given chart, not a comparison of unrelated ball charts. -/
theorem isLocalDiffeomorphAt_chart [TopologicalSpace W] [ChartedSpace E4 W]
    [IsManifold (𝓡 4) ∞ W]
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {β : E4 → W}
    (hβ : IsBallChart o β) (u : Sphere) :
    IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (chart β) (u, (1 : ℝ)) := by
  obtain ⟨U, _, hBU, _, hβU⟩ := hβ
  exact IsLocalDiffeomorphAt.comp
    (hg := by simpa only [polar_apply, sub_self, Real.exp_zero, one_smul] using
      (hβU (u : E4) (hBU (sphere_subset_closedBall u.property))).1)
    (hf := isLocalDiffeomorph_polar (n := 3) (u, (1 : ℝ)))

/-- The existing boundary germ on a neighbourhood of the whole input sphere. -/
def IsRadialGerm (S : SurfaceData W) (β : E4 → W) (L : FramedLink) : Prop :=
  ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1), RadialCondition S β L y

/-- A product germ near every point of the spherical time-one slice, with the fixed
normal defining map and the exterior carrier (F l.590-598). -/
def IsProductGerm (S : SurfaceData W) (β : E4 → W) (L : FramedLink) : Prop :=
  ∀ u : Sphere, ∀ᶠ p in 𝓝 (u, (1 : ℝ)), ProductCondition S β L p

/-- The existing radial germ gives the full product collar germ (F l.590-598). -/
theorem productGerm_of_radialGerm (S : SurfaceData W) (β : E4 → W) (L : FramedLink)
    (h : IsRadialGerm S β L) : IsProductGerm S β L := by
  intro u
  have hb : polar (u, (1 : ℝ)) ∈ sphere (0 : E4) 1 := by
    simpa only [polar_apply, sub_self, Real.exp_zero, one_smul] using u.property
  exact (((isOpenEmbedding_polar (V := E4)).continuous.tendsto (u, (1 : ℝ))).eventually
    ((show ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1), RadialCondition S β L y from h).filter_mono
      (nhds_le_nhdsSet hb))).mono fun p hp => (condition_polar_iff S β L p).mp hp

/-- Product collar data recover exactly the existing radial germ. The inverse uses
that TauCeti polar coordinates are an open embedding (F l.590-598). -/
theorem radialGerm_of_productGerm (S : SurfaceData W) (β : E4 → W) (L : FramedLink)
    (h : IsProductGerm S β L) : IsRadialGerm S β L := by
  apply eventually_nhdsSet_iff_forall.mpr
  intro y hy
  have hrad : ∀ᶠ p in 𝓝 ((⟨y, hy⟩ : Sphere), (1 : ℝ)),
      RadialCondition S β L (polar p) :=
    (h ⟨y, hy⟩).mono fun p hp => (condition_polar_iff S β L p).mpr hp
  have hmap : ∀ᶠ z in Filter.map (polar (V := E4))
      (𝓝 ((⟨y, hy⟩ : Sphere), (1 : ℝ))), RadialCondition S β L z :=
    Filter.eventually_map.mpr hrad
  simpa only [(isOpenEmbedding_polar (V := E4)).map_nhds_eq, polar_apply,
    sub_self, Real.exp_zero, one_smul] using hmap

/-- F l.590-598: equivalence with the exact existing collar condition, rather than a
weaker equality of unframed carriers. -/
theorem radialGerm_iff_productGerm (S : SurfaceData W) (β : E4 → W) (L : FramedLink) :
    IsRadialGerm S β L ↔ IsProductGerm S β L :=
  ⟨productGerm_of_radialGerm S β L, radialGerm_of_productGerm S β L⟩

variable [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
  {c : SurfaceData W}

/-- F l.590-598: each actual filling has the specified smooth product collar with its
unchanged input link and label. No replacement filling or new label identification is used. -/
theorem filling_collar (F : Filling H W o c) (i : Fin F.n) :
    IsProductGerm F.surface (F.chart i) (F.link i) ∧
      ∀ u : Sphere, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
        (chart (F.chart i)) (u, (1 : ℝ)) :=
  ⟨productGerm_of_radialGerm F.surface (F.chart i) (F.link i) (F.collar i),
    isLocalDiffeomorphAt_chart (F.isBallChart i)⟩

end ExoticS4.Movie.RadialCollar
