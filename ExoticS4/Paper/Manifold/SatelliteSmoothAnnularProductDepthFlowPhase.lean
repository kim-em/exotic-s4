import ExoticS4.Paper.Manifold.SatelliteSmoothAnnularProductDepthFlow
import ExoticS4.Paper.Manifold.SatelliteSmoothAnnularProductPhase
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Parametrized isotopy from an annular product defined by a depth flow

The upper parametrization determines a circle diffeomorphism when its image agrees with
the upper boundary of the product. If this diffeomorphism has degree one, phase
interpolation gives the prescribed parametrizations with the full annulus as its track
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Manifold Set TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] [IsManifold J ∞ M]

private abbrev CircleDiff := Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle

section UpperPhase

variable (P : SmoothEmbedding ((𝓡 1).prod (𝓡∂ 1)) J ∞ (Circle × unitInterval) M)
  (g : SmoothEmbedding (𝓡 1) J ∞ Circle M)

/-- Given an annular smooth embedding `P`, a circle smooth embedding `g`, and equality of
`range g` with the time-one boundary of `P`, the induced circle diffeomorphism from `g` to
the time-one circle of `P` (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
def smoothAnnularProductUpperPhase
    (h : range g = range (fun w : Circle ↦ P (w, 1))) : CircleDiff :=
  (g.isSmoothEmbedding.exists_diffeomorph_of_range_eq
    (isSmoothEmbedding_smoothAnnularProductSlice P 1) h).choose

/-- Given an annular smooth embedding `P`, a circle smooth embedding `g`, and equality of
`range g` with the time-one boundary of `P`, the upper phase identifies the two upper circle
parametrizations pointwise (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem smoothAnnularProductUpperPhase_apply
    (h : range g = range (fun w : Circle ↦ P (w, 1))) (w : Circle) :
    P (smoothAnnularProductUpperPhase P g h w, 1) = g w :=
  (g.isSmoothEmbedding.exists_diffeomorph_of_range_eq
    (isSmoothEmbedding_smoothAnnularProductSlice P 1) h).choose_spec w

/-- Given an annular smooth embedding `P` whose time-zero boundary is `f`, a circle smooth
embedding `g` with the same image as the time-one boundary of `P`, and degree one for the
induced upper phase diffeomorphism, there is a smooth isotopy from `f` to `g` whose compact
track is `range P` (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_smoothIsotopyOfSmoothAnnularProductWithUpperParametrization
    {f : C^∞⟮𝓡 1, Circle; J, M⟯} (h₀ : ∀ w, P (w, 0) = f w)
    (h : range g = range (fun w : Circle ↦ P (w, 1)))
    (hdeg : (smoothAnnularProductUpperPhase P g h).toHomeomorph.toContinuousMap.circleDegree = 1) :
    ∃ F : SmoothIsotopy f g.toContMDiffMap, range F = range P ∧ IsCompact (range F) := by
  have hid : (Diffeomorph.refl (𝓡 1) Circle ∞).toHomeomorph.toContinuousMap.circleDegree = 1 :=
    ContinuousMap.circleDegree_id
  exact exists_smoothIsotopyOfSmoothAnnularProductWithBoundaryDiffeomorphisms P
    (Diffeomorph.refl (𝓡 1) Circle ∞) (smoothAnnularProductUpperPhase P g h) hid hdeg
    h₀ (smoothAnnularProductUpperPhase_apply P g h)

end UpperPhase

variable [T2Space M] (φ : Flow ℝ M)
  (hφ : ContMDiff (𝓘(ℝ).prod J) J ∞ (fun p : ℝ × M ↦ φ p.1 p.2))
  (depth : C^∞⟮J, M; 𝓘(ℝ), ℝ⟯)
  (f g : SmoothEmbedding (𝓡 1) J ∞ Circle M) {a b : ℝ} (hab : a < b)
  (hdim : Module.finrank ℝ E = 2)

/-- Given a jointly smooth flow `φ` on a boundaryless Hausdorff smooth surface advancing
`depth` at unit speed from `a` to `b` on `f`, a circle smooth embedding `g` covering
`depth ⁻¹' {b}` whose backward flow lies in `range f`, and degree one for every upper phase
diffeomorphism induced by `φ (b - a)`, there is a smooth isotopy from `f` to `g` whose compact
track is the image of `smoothAnnularProductOfDepthFlow`
(Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_smoothIsotopyOfDepthFlow
    (hdepth : ∀ (w : Circle) (t : unitInterval),
      depth (φ ((b - a) * (t : ℝ)) (f w)) = a + (b - a) * (t : ℝ))
    (hg : range g = depth ⁻¹' {b})
    (hback : ∀ w, φ (-(b - a)) (g w) ∈ range f)
    (hdeg : ∀ e : CircleDiff, (∀ w, φ (b - a) (f (e w)) = g w) →
      e.toHomeomorph.toContinuousMap.circleDegree = 1) :
    ∃ F : SmoothIsotopy f.toContMDiffMap g.toContMDiffMap,
      range F = range (smoothAnnularProductOfDepthFlow φ hφ depth f hab hdim hdepth) ∧
      IsCompact (range F) := by
  let P := smoothAnnularProductOfDepthFlow φ hφ depth f hab hdim hdepth
  have hend : range g = range (fun w : Circle ↦ P (w, 1)) :=
    (range_smoothAnnularProductOfDepthFlow_one φ hφ depth f hab hdim hdepth hg hback).symm
  apply exists_smoothIsotopyOfSmoothAnnularProductWithUpperParametrization P g
    (smoothAnnularProductOfDepthFlow_zero φ hφ depth f hab hdim hdepth) hend
  apply hdeg (smoothAnnularProductUpperPhase P g hend)
  intro w
  simpa only [P, smoothAnnularProductOfDepthFlow_one] using
    smoothAnnularProductUpperPhase_apply P g hend w

include hφ hab hdim in
/-- Given a jointly smooth flow `φ` on a boundaryless Hausdorff smooth surface advancing
`depth` by signed elapsed time within `Icc a b`, circle smooth embeddings `f` and `g` covering
`depth ⁻¹' {a}` and `depth ⁻¹' {b}`, and degree one for every upper phase diffeomorphism
induced by `φ (b - a)`, there is a smooth isotopy from `f` to `g` whose compact track is the
closed band `depth ⁻¹' Icc a b` (Paper X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_smoothIsotopyOfDepthFlowOnBand
    (hf : range f = depth ⁻¹' {a}) (hg : range g = depth ⁻¹' {b})
    (hadvance : ∀ x t, depth x ∈ Icc a b → depth x + t ∈ Icc a b →
      depth (φ t x) = depth x + t)
    (hdeg : ∀ e : CircleDiff, (∀ w, φ (b - a) (f (e w)) = g w) →
      e.toHomeomorph.toContinuousMap.circleDegree = 1) :
    ∃ F : SmoothIsotopy f.toContMDiffMap g.toContMDiffMap,
      range F = depth ⁻¹' Icc a b ∧ IsCompact (range F) := by
  have hdepth (w : Circle) (t : unitInterval) :
      depth (φ ((b - a) * (t : ℝ)) (f w)) = a + (b - a) * (t : ℝ) := by
    have hw : depth (f w) = a := mem_singleton_iff.mp (hf.subset (mem_range_self w))
    have hwBand : depth (f w) ∈ Icc a b := hw.symm ▸ left_mem_Icc.mpr hab.le
    have ht : depth (f w) + (b - a) * (t : ℝ) ∈ Icc a b := by
      rw [hw]
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hab.le) t.property.1)
      · nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr t.property.2)]
    simpa only [hw] using hadvance (f w) ((b - a) * (t : ℝ)) hwBand ht
  have hback (x : M) (hx : x ∈ depth ⁻¹' Icc a b) : depth (φ (a - depth x) x) = a := by
    have htime : depth x + (a - depth x) = a := by ring
    exact (hadvance x (a - depth x) hx (htime.symm ▸ left_mem_Icc.mpr hab.le)).trans htime
  have hbackUpper (w : Circle) : φ (-(b - a)) (g w) ∈ range f := by
    have hw : depth (g w) = b := mem_singleton_iff.mp (hg.subset (mem_range_self w))
    have hwBand : g w ∈ depth ⁻¹' Icc a b := by
      change depth (g w) ∈ Icc a b
      rw [hw]
      exact right_mem_Icc.mpr hab.le
    rw [hf]
    apply mem_singleton_iff.mpr
    simpa only [hw, neg_sub] using hback (g w) hwBand
  obtain ⟨F, hF, hcompact⟩ :=
    exists_smoothIsotopyOfDepthFlow φ hφ depth f g hab hdim hdepth hg hbackUpper hdeg
  exact ⟨F, hF.trans (range_smoothAnnularProductOfDepthFlow φ hφ depth f hab hdim hdepth hf hback),
    hcompact⟩

end ExoticS4.KnotBar.Satellite
