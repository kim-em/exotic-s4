/-
Unified assembly of signed ball movie readings, nested restriction, normalized
completeness, foam Hom evaluation functoriality, and Lee cobordism sign and
spectator-graft coherence (Paper F §§1–2 l.585–601, 1272–1306; C3/C5a).
-/
module

public import ExoticS4.Lib.Movie.AdaptedReadingBall
public import ExoticS4.Lib.Movie.ReadingCutLink
public import ExoticS4.Lib.Movie.BallReadings
public import ExoticS4.Lib.Movie.NestedReadingComparison
public import ExoticS4.Lib.Movie.ReadingOverlap
public import ExoticS4.Lib.Movie.NormalizedBallCompleteness
public import ExoticS4.Lib.Movie.SignedBallHom
public import ExoticS4.Lib.Movie.SignedBallFragment
public import ExoticS4.Lib.Movie.SignedModelPlacement
public import ExoticS4.Lib.Movie.LeeClosedSheet
public import ExoticS4.Lib.Movie.LeeSpectator
public import ExoticS4.Lib.Movie.LeeSplitFilm

/-!
# Signed ball reading and Lee cobordism assembly

This module unifies the signed ball movie reading pipeline and its Lee cobordism
evaluation interface into four pure-library layers:

1. **Adapted reading-ball atlas and cut-link packaging (`AdaptedReadingBallSystem`):**
   Packages centered framing-adapted reading balls (`AdaptedReadingBall`), finite
   adapted covers of compact sheet subsets, transverse spherical cut links and
   admissible poles (`ReadingCutLink`), and Euclidean ball-filling witnesses from
   adapted movies and collared sheets (`BallReadings`).

2. **Nested-ball restriction, overlap coherence, and normalized completeness:**
   Combines `NestedReadingComparison`, `ReadingOverlap`, `NormalizedBallCompleteness`,
   and `SignedModelPlacement` to prove path-independent equivalence of calibrated
   signed ball readings across nested pairs, connected overlapping ball families,
   Whitney-normalized relative isotopies, and placed exceptional models.

3. **Signed ball-to-foam Hom evaluation functoriality:**
   Wires `SignedBallHom`, `SignedBallAtlas`, `SignedBallArrow`, and
   `SignedBallFragment` with contravariant precomposition and covariant
   postcomposition chain maps on `FoamCat.homComplex K L`, proving representation-
   and isotopy-independent classes in `(FoamCat.homComplex K L).Hdeg 0 q` together
   with specialization compatibility under `FoamCat₀.reduceHomComplex`.

4. **Lee cobordism sign and disjoint-union graft coherence:**
   Unifies `LeeClosedSheet`, `LeeSpectator`, and `LeeSplitFilm` (together with
   `LeeGraft`, `LeeSurfaceParity`, and `LeeRoundedMovie`) into a single signed Lee
   cobordism evaluation theorem covering closed-split word evaluation, relative
   isotopy invariance, disjoint-union spectator factorization, and closed-sheet
   Euler parity and orientation-weight exponents.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SignedBallReadingAssembly

open CategoryTheory Filter Function Metric Relation Set TauCeti
open Gl2 Gl2.Tangle
open scoped BigOperators ContDiff ContinuousMap Manifold TensorProduct Topology

/-! ### Section 1: Adapted reading-ball atlas and cut-link packaging -/

section AdaptedAtlas

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- A single centered framing-adapted reading ball for `F` inside a prescribed
open set `V`, retaining its positive normal rescaling factor and straight-model
agreement throughout the padded ball of radius two (F l.587–598). -/
structure AdaptedReadingBallData (F : Filling H X o c) (V : Set X) where
  /-- The regular sheet point at the centre of the reading ball. -/
  center : X
  /-- Oriented ball chart mapping `0` to `center`. -/
  chart : E4 → X
  /-- Uniform positive rescaling of the ordered normal framing on `ball 0 2`. -/
  scale : ℝ
  /-- Orientation-preserving smooth ball-chart certificate. -/
  isBallChart : IsBallChart o chart
  /-- The chart is centred at `center`. -/
  centerEq : chart 0 = center
  /-- Positivity of the normal framing scale factor. -/
  scalePos : 0 < scale
  /-- Padded straight-model carrier and ordered framing equation on `ball 0 2`. -/
  model : ∀ z ∈ ball (0 : E4) 2,
    chart z ∈ V ∧ (chart z ∈ F.surface.carrier ↔ (AdaptedReadingBall.axes z).2 = 0) ∧
      F.surface.f (chart z) = scale • (AdaptedReadingBall.axes z).2

namespace AdaptedReadingBallData

variable {F : Filling H X o c} {V : Set X}

/-- The centre of an adapted reading ball lies on the carrier of `F` (F l.587–598). -/
theorem center_mem_carrier (d : AdaptedReadingBallData F V) :
    d.center ∈ F.surface.carrier := by
  have h0 : (0 : E4) ∈ ball (0 : E4) 2 := mem_ball_self (by norm_num)
  rw [← d.centerEq]
  exact (d.model 0 h0).2.1.mpr (by simp [map_zero])

/-- The centre of an adapted reading ball lies in its reading interior (F l.587–598). -/
theorem center_mem_readingInterior (d : AdaptedReadingBallData F V) :
    d.center ∈ readingInterior d.chart :=
  ⟨0, mem_ball_self zero_lt_one, d.centerEq⟩

/-- Two adapted reading balls assign the same ordered normal value at every
common physical point in their padded balls (F l.596–598). -/
theorem normal_eq_on_overlap (d₁ d₂ : AdaptedReadingBallData F V)
    {z w : E4} (hz : z ∈ ball (0 : E4) 2) (hw : w ∈ ball (0 : E4) 2)
    (same : d₁.chart z = d₂.chart w) :
    d₁.scale • (AdaptedReadingBall.axes z).2 = d₂.scale • (AdaptedReadingBall.axes w).2 :=
  AdaptedReadingBall.normal_eq_on_overlap (fun u hu => (d₁.model u hu).2.2)
    (fun u hu => (d₂.model u hu).2.2) hz hw same

/-- Every regular sheet contact in a ball-free open set admits a centered
adapted reading ball (F l.587–598). -/
theorem exists_at (F : Filling H X o c) {x : X} (hx : x ∈ F.surface.carrier)
    {V : Set X} (hV : IsOpen V) (hxV : x ∈ V)
    (clear : ∀ y ∈ V, y ∉ ⋃ i, F.chart i '' ball (0 : E4) 1) :
    ∃ d : AdaptedReadingBallData F V, d.center = x :=
  let ⟨β, r, hβ, h0, hr, hmodel⟩ := AdaptedReadingBall.exists_adapted_ball F hx hV hxV clear
  ⟨⟨x, β, r, hβ, h0, hr, hmodel⟩, rfl⟩

end AdaptedReadingBallData

/-- A transverse reading sphere together with a chosen admissible stereographic
pole off its cut link (F l.589–601, 692–701). -/
structure SphericalCutLinkPackage (F : Filling H X o c) where
  /-- The underlying transverse reading sphere. -/
  cutSphere : TransverseReadingSphere F
  /-- A stereographic pole on the unit sphere avoiding the cut link. -/
  pole : LinkPole cutSphere.framedLink

namespace SphericalCutLinkPackage

variable {F : Filling H X o c} (P : SphericalCutLinkPackage F)

/-- The framed cut link on the unit sphere of the reading chart (F l.589–598). -/
abbrev framedLink : FramedLink := P.cutSphere.framedLink

/-- Construct a cut-link package from any transverse reading sphere by selecting
an admissible pole off the cut link (F l.590–591). -/
def ofTransverseSphere (C : TransverseReadingSphere F) : SphericalCutLinkPackage F :=
  ⟨C, Classical.choice C.nonempty_pole⟩

/-- The spherical cut-link support equals the unit-sphere preimage of `F`
(F l.589–598, 692–701). -/
theorem linkSupport_eq :
    linkSupport P.framedLink = sphere (0 : E4) 1 ∩ P.cutSphere.chart ⁻¹' F.surface.carrier :=
  P.cutSphere.linkSupport_eq

/-- The physical image of the spherical cut link is the zero-level intersection
with `F` (F l.692–701). -/
theorem image_linkSupport :
    P.cutSphere.chart '' linkSupport P.framedLink =
      F.surface.carrier ∩ P.cutSphere.height ⁻¹' {0} :=
  P.cutSphere.image_linkSupport

/-- The pulled-back ordered normal equation agrees on the entire unit sphere
(F l.589–598). -/
theorem framedLink_equation (p : sphere (0 : E4) 1) :
    P.framedLink.f p = F.surface.f (P.cutSphere.chart p) :=
  P.cutSphere.framedLink_equation p

/-- The chosen pole maps outside the carrier of `F` (F l.590–591). -/
theorem pole_avoids : P.cutSphere.chart P.pole.point ∉ F.surface.carrier :=
  P.cutSphere.pole_avoids P.pole

/-- Stereographic coordinates see exactly the preimage of `F` (F l.590–601). -/
theorem pole_support :
    P.pole.support = (P.cutSphere.chart ∘ P.pole.lift) ⁻¹' F.surface.carrier :=
  P.cutSphere.pole_support P.pole

/-- Both ordered framing coordinates pull back unchanged in stereographic
coordinates (F l.590–601). -/
theorem pole_equation (x : EuclideanSpace ℝ (Fin 3)) :
    P.pole.equation x = F.surface.f (P.cutSphere.chart (P.pole.lift x)) :=
  P.cutSphere.pole_equation P.pole x

end SphericalCutLinkPackage

/-- An adapted reading ball inside an open set disjoint from `closedInputRegion F`
supplies a rescaled transverse reading sphere and stereographic pole package whose
link support and ordered normal equation match the straight model (F l.589–601). -/
theorem AdaptedReadingBallData.exists_cutLinkPackage {F : Filling H X o c} {V : Set X}
    (d : AdaptedReadingBallData F V) (hclear : Disjoint V (closedInputRegion F)) :
    ∃ (r : ℝ) (P : SphericalCutLinkPackage F),
      r ∈ Ioo (1 : ℝ) 2 ∧
      P.cutSphere.chart = (fun z => d.chart (r • z)) ∧
      linkSupport P.framedLink =
        sphere (0 : E4) 1 ∩ {z | (AdaptedReadingBall.axes z).2 = 0} ∧
      (∀ p : sphere (0 : E4) 1,
        P.framedLink.f p = (r * d.scale) • (AdaptedReadingBall.axes (p : E4)).2) ∧
      (∀ x : EuclideanSpace ℝ (Fin 3),
        P.pole.equation x =
          (r * d.scale) • (AdaptedReadingBall.axes (P.pole.lift x)).2) := by
  obtain ⟨U, hU, hball1, hinj, hloc⟩ := d.isBallChart
  obtain ⟨ε, hε, hthick⟩ :=
    (isCompact_closedBall (0 : E4) 1).exists_thickening_subset_open hU hball1
  let b : ℝ := min (1 + ε / 2) (3 / 2)
  have hb1 : (1 : ℝ) < b := lt_min (by linarith) (by norm_num)
  have hb2 : b < 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hballB : closedBall (0 : E4) b ⊆ U := by
    intro z hz
    apply hthick
    rw [Metric.mem_thickening_iff]
    by_cases hz1 : ‖z‖ ≤ 1
    · exact ⟨z, mem_closedBall_zero_iff.mpr hz1, by simpa using hε⟩
    · have hzpos : 0 < ‖z‖ := lt_trans zero_lt_one (not_le.mp hz1)
      let y : E4 := ‖z‖⁻¹ • z
      have hy : y ∈ closedBall (0 : E4) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hzpos.ne']
      have hdist : dist z y = ‖z‖ - 1 := by
        rw [dist_eq_norm]
        have hsub : z - y = (1 - ‖z‖⁻¹) • z := by
          rw [sub_smul, one_smul]
        have hnonneg : 0 ≤ 1 - ‖z‖⁻¹ :=
          sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hz1)))
        rw [hsub, norm_smul, Real.norm_of_nonneg hnonneg,
          sub_mul, one_mul, inv_mul_cancel₀ hzpos.ne']
      refine ⟨y, hy, ?_⟩
      have hzb : ‖z‖ ≤ 1 + ε / 2 := (mem_closedBall_zero_iff.mp hz).trans (min_le_left _ _)
      linarith
  have hshellClear : Disjoint (d.chart '' {z : E4 | 1 < ‖z‖ ∧ ‖z‖ < b}) (closedInputRegion F) := by
    refine hclear.mono_left ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (d.model z (mem_ball_zero_iff.mpr (hz.2.trans hb2))).1
  obtain ⟨r, hr, C, hC⟩ :=
    TransverseReadingSphere.exists_inShell F le_rfl hb1 hU hballB hinj hloc hshellClear
  have hr2 : r < 2 := hr.2.trans hb2
  have hrpos : 0 < r := zero_lt_one.trans hr.1
  let P : SphericalCutLinkPackage F := SphericalCutLinkPackage.ofTransverseSphere C
  have hscaleMem : ∀ z : E4, z ∈ sphere (0 : E4) 1 → r • z ∈ ball (0 : E4) 2 := fun z hz => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrpos.le,
      mem_sphere_zero_iff_norm.mp hz, mul_one]
    exact hr2
  have hlinkEq : linkSupport P.framedLink =
      sphere (0 : E4) 1 ∩ {z | (AdaptedReadingBall.axes z).2 = 0} := by
    rw [P.linkSupport_eq]
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, P,
      SphericalCutLinkPackage.ofTransverseSphere, hC]
    refine and_congr_right fun hz => ?_
    rw [(d.model (r • z) (hscaleMem z hz)).2.1, map_smul, Prod.smul_snd, smul_eq_zero]
    exact or_iff_right hrpos.ne'
  have hframeEq : ∀ p : sphere (0 : E4) 1,
      P.framedLink.f p = (r * d.scale) • (AdaptedReadingBall.axes (p : E4)).2 := by
    intro p
    rw [P.framedLink_equation p]
    change F.surface.f (C.chart p) = _
    rw [hC, (d.model (r • (p : E4)) (hscaleMem p p.property)).2.2,
      map_smul, Prod.smul_snd, smul_smul, mul_comm]
  refine ⟨r, P, ⟨hr.1, hr2⟩, hC, hlinkEq, hframeEq, fun x => ?_⟩
  rw [P.pole_equation x]
  have hxS : P.pole.lift x ∈ sphere (0 : E4) 1 :=
    mem_sphere_zero_iff_norm.mpr (P.pole.norm_lift x)
  exact (P.framedLink_equation ⟨P.pole.lift x, hxS⟩).symm.trans
    (hframeEq ⟨P.pole.lift x, hxS⟩)

/-- A finite adapted reading-ball covering system for a compact subset `K` of a
regular ball-free portion of `F` inside an open region `V` (F l.587–601). -/
structure AdaptedReadingBallSystem (F : Filling H X o c) (K V : Set X) where
  /-- Finite set of centres chosen from `K`. -/
  nodes : Finset K
  /-- Adapted reading ball centred at each chosen node. -/
  ballAt : nodes → AdaptedReadingBallData F V
  /-- Each ball is centred at its indexing node. -/
  centerAt : ∀ i : nodes, (ballAt i).center = i.val.val
  /-- The interiors of the reading balls cover the compact set `K`. -/
  covers : ∀ x ∈ K, ∃ i : nodes, x ∈ interior (readingInterior (ballAt i).chart)

namespace AdaptedReadingBallSystem

variable {F : Filling H X o c} {K V : Set X}

/-- Every compact subset of the regular ball-free sheet inside an open set `V`
admits a finite `AdaptedReadingBallSystem` (F l.587–598). -/
theorem exists_of_compact (F : Filling H X o c) {K V : Set X} (hK : IsCompact K)
    (hs : K ⊆ F.surface.carrier) (hV : IsOpen V) (hKV : K ⊆ V)
    (clear : ∀ y ∈ V, y ∉ ⋃ i, F.chart i '' ball (0 : E4) 1) :
    Nonempty (AdaptedReadingBallSystem F K V) := by
  obtain ⟨s, β, r, hdata, hcov⟩ :=
    AdaptedReadingBall.exists_finite_adapted_cover F hK hs hV hKV clear
  exact ⟨⟨s, fun i => ⟨i.val.val, β i, r i, (hdata i).1, (hdata i).2.1, (hdata i).2.2.1,
    (hdata i).2.2.2⟩, fun _ => rfl, hcov⟩⟩

/-- Any reading context built on a chart of an `AdaptedReadingBallSystem` admits
`F` after choosing its finite jointly ordinary product patches (F l.587–598). -/
theorem exists_admission_at {S : Syntax (Filling H X o c)}
    (sys : AdaptedReadingBallSystem F K V) (i : sys.nodes)
    (b : BallReadingContext S) (hchart : b.chart.val = (sys.ballAt i).chart)
    (hcompat : b.compatible F) :
    ∃ (patches : Finset BallProductPatch)
      (ho : OrdinaryProtectedProfiles (protectedProfilePoints
        (closedBall 0 1 ∩ b.chart.val ⁻¹' closure (b.collars : Set X)) patches)),
      let B : BallReadingContext S := { b with productPatches := patches, ordinaryProfiles := ho }
      B.admissible F :=
  AdaptedReadingBall.exists_admission b F hcompat (sys.ballAt i).scalePos
    (fun z hz => by
      rw [hchart]
      exact (sys.ballAt i).model z hz |>.2)

/-- A collar-fixing ball-supported motion based on a chart of an
`AdaptedReadingBallSystem` admits both endpoints in one refined reading context
(F l.587–601). -/
theorem exists_common_admission_at {S : Syntax (Filling H X o c)}
    (sys : AdaptedReadingBallSystem F K V) (i : sys.nodes)
    (b : BallReadingContext S) (hchart : b.chart.val = (sys.ballAt i).chart)
    {G : Filling H X o c} (hF : b.compatible F) (hG : b.compatible G)
    {W : Set X} (hW : IsOpen W) (room : closure (b.collars : Set X) ⊆ W)
    (motion : RelativeBallIsotopic b.chart.val W F G) :
    ∃ B : BallReadingContext S, B.chart = b.chart ∧ B.collars = b.collars ∧
      B.admissible F ∧ B.admissible G ∧ RelativeBallIsotopic B.chart.val B.collars F G :=
  AdaptedReadingBall.exists_common_admission b hF hG (sys.ballAt i).scalePos
    (fun z hz => by
      rw [hchart]
      exact (sys.ballAt i).model z hz |>.2)
    hW room motion

/-- When the ambient open region `V` clears `closedInputRegion F`, every chart
in an `AdaptedReadingBallSystem` extracts a rescaled `SphericalCutLinkPackage`
with straight-model link support and ordered normal equation (F l.589–601). -/
theorem exists_cutLinkFamily (sys : AdaptedReadingBallSystem F K V)
    (hclear : Disjoint V (closedInputRegion F)) :
    ∃ (r : sys.nodes → ℝ) (P : sys.nodes → SphericalCutLinkPackage F),
      ∀ i : sys.nodes,
        r i ∈ Ioo (1 : ℝ) 2 ∧
        (P i).cutSphere.chart = (fun z => (sys.ballAt i).chart (r i • z)) ∧
        linkSupport (P i).framedLink =
          sphere (0 : E4) 1 ∩ {z | (AdaptedReadingBall.axes z).2 = 0} ∧
        (∀ p : sphere (0 : E4) 1,
          (P i).framedLink.f p =
            (r i * (sys.ballAt i).scale) • (AdaptedReadingBall.axes (p : E4)).2) := by
  choose r P hr hchart hsupp hframe _ using
    fun i : sys.nodes => (sys.ballAt i).exists_cutLinkPackage hclear
  exact ⟨r, P, fun i => ⟨hr i, hchart i, hsupp i, hframe i⟩⟩

end AdaptedReadingBallSystem

section BallReadingWitnesses

variable {B : Type} [TopologicalSpace B] [ChartedSpace (Fin 2 → ℝ) B]
  [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ B] {q : B → E4}
  {L : FramedLink} {n : ℕ}

/-- Packaged ball-filling witness produced from an `AdaptedSurfaceMovie`,
retaining the read band, differential, ambient framing germ, regular
continuation, and labelled input-ball bijection (F l.582–601). -/
structure MovieBallFillingWitness {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {C₀ : Type} {D : DiagramBoundary C₀}
    {D₀ D₁ : FramedDiagram P k D} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {E C M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace C] [TopologicalSpace M] [ChartedSpace C M] {I : ModelWithCorners ℝ E C}
    {G : MovieTrace T V} {a b : ℝ}
    (reading : AdaptedSurfaceMovie (I := I) (M := M) G a b D D₀ D₁)
    (φ : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V)
    (q : B → E4) (balls : Fin n → PastingBall H (W := E4) stdOrientation)
    (K carrier : Set E4) (L : FramedLink) where
  /-- The constructed Euclidean ball filling. -/
  filling : BallFilling H L
  /-- Exact carrier identification. -/
  carrierEq : filling.surface.carrier = carrier
  /-- Exact band intersection with the read movie slice. -/
  bandEq : filling.surface.carrier ∩ φ ⁻¹' (Prod.fst ⁻¹' Icc a b) =
    φ ⁻¹' (reading.embedding '' (reading.height ⁻¹' Icc a b))
  /-- Agreement of normal differentials along the embedded interior. -/
  fderivEq : ∀ z, fderiv ℝ filling.surface.f (q z) = fderiv ℝ (reading.normal ∘ φ) (q z)
  /-- Germ agreement of the defining framing on the protected set and read band. -/
  germEq : filling.surface.f =ᶠ[𝓝ˢ (K ∪ φ ⁻¹' (reading.embedding '' (reading.height ⁻¹' Icc a b)))]
    (reading.normal ∘ φ)
  /-- Existence of a regular continuation off the open input balls. -/
  continuation : Nonempty (RegularContinuation filling.surface (⋃ i, filling.chart i '' ball 0 1))
  /-- Bijection identifying the supplied pasting balls and their labels. -/
  inputEquiv : Fin n ≃ Fin filling.n
  /-- Exact chart and tag preservation under `inputEquiv`. -/
  inputMatch : ∀ i, filling.chart (inputEquiv i) = (balls i).chart ∧
    filling.tag (inputEquiv i) = ⟨(balls i).link, (balls i).label⟩

/-- Existence of a `MovieBallFillingWitness` from adapted movie band and radial
collar data (F l.582–601). -/
theorem exists_movieBallFillingWitness {R : Type*} [CommRing R] {P : Gl2.Pigments R}
    {k Label : Type*} {T : LocalTemplates P k Label} {C₀ : Type} {D : DiagramBoundary C₀}
    {D₀ D₁ : FramedDiagram P k D} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {E C M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace C] [TopologicalSpace M] [ChartedSpace C M] {I : ModelWithCorners ℝ E C}
    {G : MovieTrace T V} {a b : ℝ}
    (balls : Fin n → PastingBall H (W := E4) stdOrientation)
    (reading : AdaptedSurfaceMovie (I := I) (M := M) G a b D D₀ D₁)
    (φ : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V)
    (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => (balls i).closedBall))
    {K carrier : Set E4} (hK : IsClosed K) (hclosed : IsClosed carrier)
    (hband : carrier ∩ φ ⁻¹' (Prod.fst ⁻¹' Icc a b) =
      φ ⁻¹' (reading.embedding '' (reading.height ⁻¹' Icc a b)))
    (hext : ∀ z, φ (q z) ∉ reading.embedding '' (reading.height ⁻¹' Icc a b) →
      q z ∈ carrier ∧ FramedAt (⟨carrier, reading.normal ∘ φ⟩ : SurfaceData E4)
        (⋃ i, (balls i).openBall) (q z))
    (hmiss : Disjoint carrier (⋃ i, (balls i).openBall))
    (hinner : range q \ ⋃ i, (balls i).openBall ⊆ carrier)
    (hboundary : carrier \ range q ⊆ ⋃ i, (balls i).chart '' sphere 0 1)
    (hKchart : ∀ i, (balls i).chart '' sphere 0 1 ⊆ K)
    (hcollar : ∀ i, (balls i).CollaredBy ⟨carrier, reading.normal ∘ φ⟩)
    (hend : ∀ᶠ x in cocompact E4, x ∈ K ∧ reading.normal (φ x) = L.f x ∧
      (x ∈ carrier ↔ x ∈ L.cone)) :
    Nonempty (MovieBallFillingWitness reading φ q balls K carrier L) := by
  obtain ⟨F, hcar, hbd, hfd, hgm, hct, e, hmatch⟩ :=
    reading.exists_ballFilling balls φ hq hdisjoint hK hclosed hband hext
      hmiss hinner hboundary hKchart hcollar hend
  exact ⟨⟨F, hcar, hbd, hfd, hgm, hct, e, hmatch⟩⟩

/-- Packaged ball-filling witness produced from compatible collared cap sheets
(F l.698–713). -/
structure CollaredBallFillingWitness
    (balls : Fin n → PastingBall H (W := E4) stdOrientation)
    (interior collar : CollaredSheet E4 (⋃ i, (balls i).openBall))
    (hcompat : interior.Compatible collar)
    (q : B → E4) (K carrier : Set E4) (L : FramedLink) where
  /-- The constructed Euclidean ball filling. -/
  filling : BallFilling H L
  /-- Exact carrier identification. -/
  carrierEq : filling.surface.carrier = carrier
  /-- Agreement of normal differentials with the pasted sheet along `q`. -/
  fderivEq : ∀ b, fderiv ℝ filling.surface.f (q b) =
    fderiv ℝ (interior.paste collar hcompat).surface.f (q b)
  /-- Germ agreement of the framing with the protected collar on `K`. -/
  germEq : filling.surface.f =ᶠ[𝓝ˢ K] collar.surface.f
  /-- Existence of a regular continuation off the open input balls. -/
  continuation : Nonempty (RegularContinuation filling.surface (⋃ i, filling.chart i '' ball 0 1))
  /-- Bijection identifying the supplied pasting balls and their labels. -/
  inputEquiv : Fin n ≃ Fin filling.n
  /-- Exact chart and tag preservation under `inputEquiv`. -/
  inputMatch : ∀ i, filling.chart (inputEquiv i) = (balls i).chart ∧
    filling.tag (inputEquiv i) = ⟨(balls i).link, (balls i).label⟩

/-- Existence of a `CollaredBallFillingWitness` from compatible interior and
collar cap extensions (F l.698–713). -/
theorem exists_collaredBallFillingWitness
    (balls : Fin n → PastingBall H (W := E4) stdOrientation)
    (interior collar : CollaredSheet E4 (⋃ i, (balls i).openBall))
    (hcompat : interior.Compatible collar)
    (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    (hqI : range q ⊆ (interior.paste collar hcompat).surface.carrier)
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => (balls i).closedBall))
    {K carrier : Set E4} (hK : IsClosed K) (hKV : K ⊆ collar.domain) (hclosed : IsClosed carrier)
    (hmiss : Disjoint carrier (⋃ i, (balls i).openBall))
    (hinner : range q \ ⋃ i, (balls i).openBall ⊆ carrier)
    (hboundary : carrier \ range q ⊆ ⋃ i, (balls i).chart '' sphere 0 1)
    (hKchart : ∀ i, (balls i).chart '' sphere 0 1 ⊆ K)
    (hcollar : ∀ i, (balls i).CollaredBy ⟨carrier, collar.surface.f⟩)
    (hend : ∀ᶠ x in cocompact E4, x ∈ K ∧ collar.surface.f x = L.f x ∧
      (x ∈ carrier ↔ x ∈ L.cone)) :
    Nonempty (CollaredBallFillingWitness balls interior collar hcompat q K carrier L) := by
  obtain ⟨F, hcar, hfd, hgm, hct, e, hmatch⟩ :=
    CollaredSheet.exists_ballFilling balls interior collar hcompat hq hqI hdisjoint hK hKV
      hclosed hmiss hinner hboundary hKchart hcollar hend
  exact ⟨⟨F, hcar, hfd, hgm, hct, e, hmatch⟩⟩

end BallReadingWitnesses

end AdaptedAtlas

/-! ### Section 2: Nested-ball restriction, overlap coherence, and normalized completeness -/

section NestedAndNormalized

universe u v w

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

/-- For a nested pair `ReadingBallInside b₀.chart.val b₁.chart.val`, package the
open nested exterior, the collared nested reading motion, exterior germ
preservation along all shell times, stationary terminal germs, and composed
input-ball factorizations (F l.585–601). -/
theorem nested_restriction_package {b₀ b₁ : BallReadingContext S}
    {F : Filling H X o c} {p q : S.Presentation}
    (inside : ReadingBallInside b₀.chart.val b₁.chart.val)
    (hp : b₀.representsRel p F) (hq : b₁.representsRel q F) :
    IsOpen (b₀.nestedExterior b₁) ∧
    b₁.chart.val '' sphere (0 : E4) 1 ⊆ b₀.nestedExterior b₁ ∧
    ∃ N : BallReadingContext.NestedReadingMotion b₀ b₁ F p q,
      (∀ s : ℝ, ((shellFilling N.leftFilling N.motion s).surface.restrictRegion
        (b₀.nestedExterior b₁)).SameGerm
          (N.leftFilling.surface.restrictRegion (b₀.nestedExterior b₁))) ∧
      (∀ s : ℝ, 3 / 4 ≤ s →
        RealizesMotion (shellFilling N.leftFilling N.motion s) N.rightFilling
          (Diffeotopy.refl (𝓡 4) ∞ X) N.labels) ∧
      (∀ (G : Filling H X o c) (i : Fin G.n),
        G.chart i '' closedBall (0 : E4) 1 ⊆ b₀.chart.val '' ball 0 1 →
        ∃ (α γ δ : E4 → E4),
          IsBallChart stdOrientation α ∧ IsBallChart stdOrientation γ ∧
          IsBallChart stdOrientation δ ∧
          b₀.chart.val =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] b₁.chart.val ∘ α ∧
          G.chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] b₀.chart.val ∘ γ ∧
          G.chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] b₁.chart.val ∘ δ ∧
          δ =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] α ∘ γ) := by
  obtain ⟨hOpen, hSphere⟩ := BallReadingContext.nestedExterior_open_and_contains_sphere inside
  obtain ⟨N⟩ := BallReadingContext.exists_nestedReadingMotion inside hp hq
  exact ⟨hOpen, hSphere, N, fun s => N.exterior_germ inside s,
    fun s hs => N.terminal_germs hs,
    fun G i hwithin => BallReadingContext.exists_nested_input_factors inside G i hwithin⟩

/-- Compare two admissible readings across a nested pair `ReadingBallInside`
using a decorated shell reading on the induced `NestedReadingMotion`
(F l.585–601). -/
theorem nested_restriction_compare {b₀ b₁ : BallReadingContext S} {F : Filling H X o c}
    {hi : b₀.admissible F} {hj : b₁.admissible F}
    (p₀ : b₀.syntaxIn.Presentation) (p₁ : b₁.syntaxIn.Presentation)
    (hp : b₀.syntaxIn.represents p₀ ⟨F, hi⟩) (hq : b₁.syntaxIn.represents p₁ ⟨F, hj⟩)
    (T₀ : BallMovieTargets S b₀.admissible b₀.adapted b₀.representsRel b₀.localStep
      b₀.chart b₀.collars)
    (T₁ : BallMovieTargets S b₁.admissible b₁.adapted b₁.representsRel b₁.localStep
      b₁.chart b₁.collars)
    (N : BallReadingContext.NestedReadingMotion b₀ b₁ F p₀.val p₁.val)
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {A : FlagFamily M} {catalogue : FlagModelCatalogue}
    (D : DecoratedShellReading S A catalogue (shellFilling N.leftFilling N.motion))
    (left : ∀ h, let m := (D.read 0 h).val
      b₀.adapted m ∧ S.represents m F ∧ b₀.reads m N.leftFilling N.leftSlice)
    (right : ∀ h, let m := (D.read 1 h).val
      b₁.adapted m ∧ S.represents m F ∧ b₁.reads m N.rightFilling N.rightSlice) :
    Relation.EqvGen S.step p₀.val p₁.val :=
  N.compare p₀ p₁ hp hq T₀ T₁ D left right

/-- Path-independent comparison across a connected overlapping family of reading
contexts: if every nested pair `ReadingBallInside` carries a decorated shell
comparison on its induced `NestedReadingMotion`, then any two presentations of
`F` in any two contexts of the family are equivalent in `S` (F l.585–601). -/
theorem compare_overlapping_readings_of_nested_shells {ι : Type w}
    (B : ι → BallReadingContext S) {F : Filling H X o c}
    (admit : ∀ i, (B i).admissible F)
    (read : ∀ i, (B i).syntaxIn.Presentation)
    (realizes : ∀ i, (B i).syntaxIn.represents (read i) ⟨F, admit i⟩)
    (targets : ∀ i, BallMovieTargets S (B i).admissible (B i).adapted (B i).representsRel
      (B i).localStep (B i).chart (B i).collars)
    (connected : IsPreconnected (⋃ i, readingInterior (B i).chart.val))
    (refine : ∀ i j, (readingInterior (B i).chart.val ∩ readingInterior (B j).chart.val).Nonempty →
      ∃ k, ReadingBallInside (B k).chart.val (B i).chart.val ∧
        ReadingBallInside (B k).chart.val (B j).chart.val)
    (nestedShell : ∀ i j, ReadingBallInside (B i).chart.val (B j).chart.val →
      ∃ (N : BallReadingContext.NestedReadingMotion (B i) (B j) F (read i).val (read j).val)
        (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace FlagSourcePlane M)
        (A : FlagFamily M) (catalogue : FlagModelCatalogue)
        (D : DecoratedShellReading S A catalogue (shellFilling N.leftFilling N.motion)),
        (∀ h, let m := (D.read 0 h).val
          (B i).adapted m ∧ S.represents m F ∧ (B i).reads m N.leftFilling N.leftSlice) ∧
        (∀ h, let m := (D.read 1 h).val
          (B j).adapted m ∧ S.represents m F ∧ (B j).reads m N.rightFilling N.rightSlice))
    {i j : ι} {p : (B i).syntaxIn.Presentation} {q : (B j).syntaxIn.Presentation}
    (hp : (B i).syntaxIn.represents p ⟨F, admit i⟩)
    (hq : (B j).syntaxIn.represents q ⟨F, admit j⟩) :
    Relation.EqvGen S.step p.val q.val :=
  compare_of_nested_readings B admit read realizes targets connected refine
    (fun i j hij => by
      obtain ⟨N, M, _, _, A, catalogue, D, hleft, hright⟩ := nestedShell i j hij
      exact N.compare (read i) (read j) (realizes i) (realizes j)
        (targets i) (targets j) D hleft hright)
    hp hq

/-- Any two representations of a shared filling in arbitrary reading contexts
are joined simultaneously by a collared ambient overlap diffeotopy and by a
finite zigzag of strict `ReadingBallInside` inclusions between their ball charts
(F l.585–601). -/
theorem exists_collared_overlap_and_ball_zigzag
    {b₀ b₁ : BallReadingContext S} {m n : S.Presentation} {F : Filling H X o c}
    (hm : b₀.representsRel m F) (hn : b₁.representsRel n F) :
    EqvGen (fun a b : {f : E4 → X // IsBallChart o f} =>
      ReadingBallInside a.val b.val) b₀.chart b₁.chart ∧
    ∃ (G₀ G₁ : Filling H X o c) (g₀ : OrdinaryBallSlice b₀.chart.val G₀)
      (g₁ : OrdinaryBallSlice b₁.chart.val G₁), b₀.reads m G₀ g₀ ∧ b₁.reads n G₁ g₁ ∧
      ∃ (Φ : Diffeotopy (𝓡 4) ∞ X) (e : Fin G₀.n ≃ Fin G₁.n),
        RealizesMotion G₀ G₁ Φ e ∧ Φ.IsCollared ∧ ∀ t x,
        (x ∉ readingInterior b₀.chart.val ∨ x ∈ b₀.collars) →
        (x ∉ readingInterior b₁.chart.val ∨ x ∈ b₁.collars) → Φ (t, x) = x :=
  ⟨readingBalls_connected_by_restriction b₀.chart b₁.chart,
    BallReadingContext.exists_collared_overlap hm hn⟩

/-- Packaged geometric and calibrated-marking data ensuring normalized ball
completeness for a fixed reading context and model catalogue (F l.587–601). -/
structure NormalizedCompletenessSystem (b : BallReadingContext S)
    (catalogue : FlagModelCatalogue) : Prop where
  /-- Every relative isotopy between Whitney-normalized endpoints admits a
  classified physical ball movie. -/
  geometric : b.ClassifiedBallMotions catalogue
  /-- Every classified physical ball movie admits calibrated marked readings. -/
  marked : ∀ {F G : Filling H X o c} (D : b.PhysicalBallMovie F G),
    BallReadingContext.PhysicalBallMovie.Classified b catalogue D →
      Nonempty (b.CalibratedMarkedReadings catalogue D)

attribute [local instance] BallReadingContext.PhysicalBallMovie.topology
  BallReadingContext.PhysicalBallMovie.charts
  BallReadingContext.PhysicalBallMovie.manifold

namespace NormalizedCompletenessSystem

variable {b : BallReadingContext S} {catalogue : FlagModelCatalogue}

/-- Build a `NormalizedCompletenessSystem` from generic physical ball motions
and local model charts (F l.587–601). -/
theorem ofGenericMotions
    (generic : ∀ {F G : Filling H X o c}, b.HasProductCollars F → b.HasProductCollars G →
      ∀ (p : OrdinaryBallSlice b.chart.val F) (q : OrdinaryBallSlice b.chart.val G),
        p.WhitneyNormalized → q.WhitneyNormalized →
        RelativeBallIsotopic b.chart.val b.collars F G →
        ∃ D : b.PhysicalBallMovie F G,
          FlagGeneric D.family ∧ FlagModelLocalData catalogue D.family)
    (marked : ∀ {F G : Filling H X o c} (D : b.PhysicalBallMovie F G),
      BallReadingContext.PhysicalBallMovie.Classified b catalogue D →
        Nonempty (b.CalibratedMarkedReadings catalogue D)) :
    NormalizedCompletenessSystem b catalogue :=
  ⟨fun hF hG p q wp wq motion =>
    let ⟨D, hgen, hmod⟩ := generic hF hG p q wp wq motion
    ⟨D, BallReadingContext.PhysicalBallMovie.classified_of_generic b catalogue D hgen hmod⟩,
   marked⟩

/-- Normalized completeness in `b.normalizedSyntax` (F l.587–601). -/
theorem complete (sys : NormalizedCompletenessSystem b catalogue) :
    b.normalizedSyntax.Complete
      (fun F G => RelativeBallIsotopic b.chart.val b.collars F.val G.val) :=
  b.normalized_complete_of_classified catalogue sys.geometric sys.marked

/-- Forget the normalized relative restriction to obtain global equivalence in
`S.step` for any two normalized representations of relatively ball-isotopic
fillings (F l.587–601). -/
theorem complete_global (sys : NormalizedCompletenessSystem b catalogue)
    {F G : {F : Filling H X o c // b.normalizedAdmissible F}}
    {m n : b.normalizedSyntax.Presentation}
    (hm : b.normalizedSyntax.represents m F) (hn : b.normalizedSyntax.represents n G)
    (motion : RelativeBallIsotopic b.chart.val b.collars F.val G.val) :
    Relation.EqvGen S.step m.val n.val :=
  Quot.eqvGen_exact (b.normalizedSyntax.eval_eq_of_moves (fun p => Quot.mk S.step p.val)
    (fun _ _ hstep => Quot.sound hstep.1) (sys.complete m n F G hm hn motion))

end NormalizedCompletenessSystem

section SignedModelAndNormalized

variable {A : Type u} [Category.{v} A] [Preadditive A] {K L U V : Cx A}

/-- A placed exceptional model (`FlagModelChart`) whose calibrated reference
maps are homotopic gives a `SignedReferencePair` and equal signed homotopy
classes for its two actual boundary readings (F l.596–601, 1272–1302). -/
theorem placed_signed_model_referencePair
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {family : FlagFamily M} {catalogue : FlagModelCatalogue}
    {point : ExceptionalPoint family}
    {Presentation : Type*} {recut : Presentation → Presentation → Prop}
    {reads : ExceptionalModel.Charts → Presentation × Presentation → Prop}
    (chart : FlagModelChart catalogue point)
    (boundary : ExceptionalModel.BoundaryReading (catalogue.family chart.variant) recut reads)
    (pair : Presentation × Presentation)
    (track : ExceptionalModel.ChamberReading chart.deformation recut reads pair
      (boundary.sides chart.parameter))
    (eval : Presentation → (K ⟶ L))
    (cylinder : ∀ x y, recut x y → Cx.Homotopic (eval x) (eval y))
    (source : K ≅ U) (target : L ≅ V) (f g : U ⟶ V)
    (calibrated : let ref := boundary.sides (catalogue.family chart.variant).reference
      Gl2.Tangle.Movie.SignedEvaluatorComparison source target (eval ref.1) (eval ref.2)
        f g Cx.Homotopic)
    (href : Cx.Homotopic f g) :
    SignedReferencePair (eval pair.1) (eval pair.2) ∧
      Quot.mk Cx.Homotopic (eval pair.1) = Quot.mk Cx.Homotopic (eval pair.2) := by
  have hcomp :=
    chart.signed_comparison boundary pair track eval cylinder source target f g calibrated
  exact ⟨⟨U, V, source, target, f, g, hcomp, href⟩, Quot.sound (hcomp.homotopic href)⟩

/-- Lift a placed exceptional model comparison directly into a certified move in
`S.signedMoves eval` (F l.596–605, 1272–1302). -/
theorem signedMoves_of_placed_model {S : Syntax.{0, w} (Filling H X o c)}
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {family : FlagFamily M} {catalogue : FlagModelCatalogue}
    {point : ExceptionalPoint family}
    {recut : S.Presentation → S.Presentation → Prop}
    {reads : ExceptionalModel.Charts → S.Presentation × S.Presentation → Prop}
    (chart : FlagModelChart catalogue point)
    (boundary : ExceptionalModel.BoundaryReading (catalogue.family chart.variant) recut reads)
    (pair : S.Presentation × S.Presentation)
    (track : ExceptionalModel.ChamberReading chart.deformation recut reads pair
      (boundary.sides chart.parameter))
    (eval : S.Presentation → (K ⟶ L))
    (cylinder : ∀ x y, recut x y → Cx.Homotopic (eval x) (eval y))
    (source : K ≅ U) (target : L ≅ V) (f g : U ⟶ V)
    (calibrated : let ref := boundary.sides (catalogue.family chart.variant).reference
      Gl2.Tangle.Movie.SignedEvaluatorComparison source target (eval ref.1) (eval ref.2)
        f g Cx.Homotopic)
    (href : Cx.Homotopic f g)
    (hstep : S.step pair.1 pair.2) :
    (S.signedMoves eval).step pair.1 pair.2 ∧
      Quot.mk Cx.Homotopic (eval pair.1) = Quot.mk Cx.Homotopic (eval pair.2) := by
  obtain ⟨hpair, hquot⟩ := placed_signed_model_referencePair chart boundary pair track
    eval cylinder source target f g calibrated href
  exact ⟨⟨hstep, hpair⟩, hquot⟩

/-- A `NormalizedCompletenessSystem` on the certified signed language
`b.signedMoves read` yields path-independent equality of signed homotopy
classes across normalized relative ball isotopies (F l.587–605, 1272–1302). -/
theorem NormalizedCompletenessSystem.signedClass_eq_of_relativeIsotopic
    {S : Syntax.{0, w} (Filling H X o c)}
    {b : BallReadingContext S} {read : S.Presentation → (K ⟶ L)}
    {catalogue : FlagModelCatalogue}
    (sys : NormalizedCompletenessSystem (b.signedMoves read) catalogue)
    {F G : {F : Filling H X o c // (b.signedMoves read).normalizedAdmissible F}}
    {m n : (b.signedMoves read).normalizedSyntax.Presentation}
    (hm : (b.signedMoves read).normalizedSyntax.represents m F)
    (hn : (b.signedMoves read).normalizedSyntax.represents n G)
    (motion : RelativeBallIsotopic b.chart.val b.collars F.val G.val) :
    Quot.mk Cx.Homotopic (read m.val) = Quot.mk Cx.Homotopic (read n.val) :=
  S.signedClass_eq_of_moves read (sys.complete_global hm hn motion)

end SignedModelAndNormalized

end NestedAndNormalized

/-! ### Section 3: Signed ball-to-foam Hom evaluation functoriality -/

section FoamHomFunctoriality

universe w

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {B : Type}

private theorem gcomplexHom_ext {A B : GComplex k} {f g : GComplex.Hom A B} (h : f.f = g.f) :
    f = g := by
  cases f
  cases g
  simp only [GComplex.Hom.mk.injEq]
  exact h

/-- A chain map with zero underlying matrix represents the zero class in
`(FoamCat.homComplex K L).H` (F l.1272–1302). -/
theorem movieHomClass_of_zero_f {K L : Cx (FoamCat P k B)} (q : ℤ)
    (f : K ⟶ (FoamCat.shiftCx q).obj L) (hf : f.f = 0) :
    FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ f) = 0 := by
  change (FoamCat.homComplex K L).cls (FoamCat.homIncl K L q f.f) _ = 0
  have hzero : FoamCat.homIncl K L q f.f = 0 :=
    (congrArg (FoamCat.homIncl K L q) hf).trans (map_zero (FoamCat.homIncl K L q))
  exact (GComplex.cls_congr _ _ (map_zero (FoamCat.homComplex K L).d) hzero).trans rfl

/-- `FoamCat.movieHomClass` is additive on chain-map representatives in the same
quantum summand (F l.1272–1302). -/
theorem movieHomClass_of_add_f {K L : Cx (FoamCat P k B)} (q : ℤ)
    (f g h : K ⟶ (FoamCat.shiftCx q).obj L) (hadd : h.f = f.f + g.f) :
    FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ h) =
      FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ f) +
        FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ g) := by
  change (FoamCat.homComplex K L).cls (FoamCat.homIncl K L q h.f) _ = _
  have hsum : FoamCat.homIncl K L q h.f =
      FoamCat.homIncl K L q f.f + FoamCat.homIncl K L q g.f :=
    (congrArg (FoamCat.homIncl K L q) hadd).trans (map_add (FoamCat.homIncl K L q) f.f g.f)
  exact (GComplex.cls_congr _ _
    (by rw [map_add, FoamCat.homIncl_closed q f, FoamCat.homIncl_closed q g, add_zero])
    hsum).trans rfl

/-- `FoamCat.movieHomClass` is `k`-homogeneous on chain-map representatives in
the same quantum summand (F l.1272–1302). -/
theorem movieHomClass_of_smul_f {K L : Cx (FoamCat P k B)} (q : ℤ) (r : k)
    (f h : K ⟶ (FoamCat.shiftCx q).obj L) (hsmul : h.f = r • f.f) :
    FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ h) =
      r • FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ f) := by
  change (FoamCat.homComplex K L).cls (FoamCat.homIncl K L q h.f) _ = _
  have hsc : FoamCat.homIncl K L q h.f = r • FoamCat.homIncl K L q f.f :=
    (congrArg (FoamCat.homIncl K L q) hsmul).trans (map_smul (FoamCat.homIncl K L q) r f.f)
  exact (GComplex.cls_congr _ _
    (by rw [map_smul, FoamCat.homIncl_closed q f, smul_zero]) hsc).trans rfl

/-- Precomposition by a degree-zero chain map `g : K' ⟶ K` on the quantum-`q`
summand of `FoamCat.homComplex` (F l.1272–1302). -/
def precompHomComplexQ {K' K : Cx (FoamCat P k B)} (g : K' ⟶ K)
    (L : Cx (FoamCat P k B)) (q : ℤ) :
    GComplex.Hom (FoamCat.homComplexQ K L q) (FoamCat.homComplexQ K' L q) where
  f := CategoryTheory.Linear.comp K'.X K.X ((FoamCat.shiftCx q).obj L).X g.f
  comm := by
    apply LinearMap.ext
    intro f
    let f' : K.X ⟶ ((FoamCat.shiftCx q).obj L).X := f
    change g.f ≫ Cx.homDifferential (k := k) K ((FoamCat.shiftCx q).obj L) f' =
      Cx.homDifferential (k := k) K' ((FoamCat.shiftCx q).obj L) (g.f ≫ f')
    have hg : Cx.homDifferential (k := k) K' K g.f = 0 := g.closed
    rw [Cx.homDifferential_comp K' K ((FoamCat.shiftCx q).obj L) g.f f',
      hg, Limits.zero_comp, add_zero]
  deg_le h r f hf := by
    let f' : K.X ⟶ ((FoamCat.shiftCx q).obj L).X := f
    change f' ∈ Cx.homBideg (k := k) K ((FoamCat.shiftCx q).obj L) h (r - q) at hf
    change g.f ≫ f' ∈ Cx.homBideg (k := k) K' ((FoamCat.shiftCx q).obj L) h (r - q)
    by_cases hr : r - q = 0
    · simp only [Cx.homBideg, ite_eq_left hr] at hf ⊢
      exact (g.deg.comp hf).of_eq (zero_add h)
    · simp only [Cx.homBideg, ite_eq_right hr, Submodule.mem_bot] at hf ⊢
      rw [hf, Limits.comp_zero]

/-- Contravariant precomposition chain map on the full bigraded foam Hom
complex `FoamCat.homComplex` (F l.1272–1302). -/
def precompHomComplex {K' K : Cx (FoamCat P k B)} (g : K' ⟶ K)
    (L : Cx (FoamCat P k B)) :
    GComplex.Hom (FoamCat.homComplex K L) (FoamCat.homComplex K' L) :=
  GComplex.Hom.sumFamily (precompHomComplexQ g L)

/-- Postcomposition by a degree-zero chain map `h : L ⟶ L'` on the quantum-`q`
summand of `FoamCat.homComplex` (F l.1272–1302). -/
def postcompHomComplexQ (K : Cx (FoamCat P k B)) {L L' : Cx (FoamCat P k B)}
    (h : L ⟶ L') (q : ℤ) :
    GComplex.Hom (FoamCat.homComplexQ K L q) (FoamCat.homComplexQ K L' q) where
  f := (CategoryTheory.Linear.comp K.X ((FoamCat.shiftCx q).obj L).X
    ((FoamCat.shiftCx q).obj L').X).flip ((FoamCat.shiftCx q).map h).f
  comm := by
    apply LinearMap.ext
    intro f
    let f' : K.X ⟶ ((FoamCat.shiftCx q).obj L).X := f
    let hq := (FoamCat.shiftCx q).map h
    change Cx.homDifferential (k := k) K ((FoamCat.shiftCx q).obj L) f' ≫ hq.f =
      Cx.homDifferential (k := k) K ((FoamCat.shiftCx q).obj L') (f' ≫ hq.f)
    have hqClosed :
        Cx.homDifferential (k := k) ((FoamCat.shiftCx q).obj L)
          ((FoamCat.shiftCx q).obj L') hq.f = 0 := hq.closed
    rw [Cx.homDifferential_comp K ((FoamCat.shiftCx q).obj L) ((FoamCat.shiftCx q).obj L') f' hq.f,
      hqClosed, Limits.comp_zero, zero_add]
    have hsign : Cx.matrixSign (k := k) ((FoamCat.shiftCx q).obj L)
        ((FoamCat.shiftCx q).obj L') hq.f = hq.f := by
      simpa using Cx.matrixSign_of_homog (k := k) hq.deg
    rw [hsign]
  deg_le d r f hf := by
    let f' : K.X ⟶ ((FoamCat.shiftCx q).obj L).X := f
    let hq := (FoamCat.shiftCx q).map h
    change f' ∈ Cx.homBideg (k := k) K ((FoamCat.shiftCx q).obj L) d (r - q) at hf
    change f' ≫ hq.f ∈ Cx.homBideg (k := k) K ((FoamCat.shiftCx q).obj L') d (r - q)
    by_cases hr : r - q = 0
    · simp only [Cx.homBideg, ite_eq_left hr] at hf ⊢
      exact (hf.comp hq.deg).of_eq (add_zero d)
    · simp only [Cx.homBideg, ite_eq_right hr, Submodule.mem_bot] at hf ⊢
      rw [hf, Limits.zero_comp]

/-- Covariant postcomposition chain map on the full bigraded foam Hom complex
`FoamCat.homComplex` (F l.1272–1302). -/
def postcompHomComplex (K : Cx (FoamCat P k B)) {L L' : Cx (FoamCat P k B)}
    (h : L ⟶ L') :
    GComplex.Hom (FoamCat.homComplex K L) (FoamCat.homComplex K L') :=
  GComplex.Hom.sumFamily (postcompHomComplexQ K h)

/-- Identity law for contravariant precomposition on `FoamCat.homComplex`
(F l.1272–1302). -/
theorem precompHomComplex_id (K L : Cx (FoamCat P k B)) :
    precompHomComplex (𝟙 K) L = GComplex.Hom.id (FoamCat.homComplex K L) := by
  let : DecidableEq ℤ := Classical.decEq ℤ
  apply gcomplexHom_ext
  apply DirectSum.linearMap_ext
  intro q
  apply LinearMap.ext
  intro f
  let f' : K.X ⟶ ((FoamCat.shiftCx q).obj L).X := f
  change DirectSum.lmap (fun r => (precompHomComplexQ (𝟙 K) L r).f)
      (DirectSum.lof k ℤ (fun r => (FoamCat.homComplexQ K L r).V) q f') =
    DirectSum.lof k ℤ (fun r => (FoamCat.homComplexQ K L r).V) q f'
  rw [DirectSum.lmap_lof]
  exact congrArg (DirectSum.lof k ℤ (fun r => (FoamCat.homComplexQ K L r).V) q)
    (Category.id_comp f')

/-- Composition law for contravariant precomposition on `FoamCat.homComplex`
(F l.1272–1302). -/
theorem precompHomComplex_comp {K'' K' K : Cx (FoamCat P k B)}
    (g₁ : K'' ⟶ K') (g₂ : K' ⟶ K) (L : Cx (FoamCat P k B)) :
    precompHomComplex (g₁ ≫ g₂) L =
      (precompHomComplex g₁ L).comp (precompHomComplex g₂ L) := by
  let : DecidableEq ℤ := Classical.decEq ℤ
  apply gcomplexHom_ext
  apply DirectSum.linearMap_ext
  intro q
  apply LinearMap.ext
  intro f
  let f' : K.X ⟶ ((FoamCat.shiftCx q).obj L).X := f
  change DirectSum.lmap (fun r => (precompHomComplexQ (g₁ ≫ g₂) L r).f)
      (DirectSum.lof k ℤ (fun r => (FoamCat.homComplexQ K L r).V) q f') =
    DirectSum.lmap (fun r => (precompHomComplexQ g₁ L r).f)
      (DirectSum.lmap (fun r => (precompHomComplexQ g₂ L r).f)
        (DirectSum.lof k ℤ (fun r => (FoamCat.homComplexQ K L r).V) q f'))
  rw [DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof]
  exact congrArg (DirectSum.lof k ℤ (fun r => (FoamCat.homComplexQ K'' L r).V) q)
    (Category.assoc g₁.f g₂.f f')

/-- Identity law for covariant postcomposition on `FoamCat.homComplex`
(F l.1272–1302). -/
theorem postcompHomComplex_id (K L : Cx (FoamCat P k B)) :
    postcompHomComplex K (𝟙 L) = GComplex.Hom.id (FoamCat.homComplex K L) := by
  let : DecidableEq ℤ := Classical.decEq ℤ
  apply gcomplexHom_ext
  apply DirectSum.linearMap_ext
  intro q
  apply LinearMap.ext
  intro f
  let f' : K.X ⟶ ((FoamCat.shiftCx q).obj L).X := f
  change DirectSum.lmap (fun r => (postcompHomComplexQ K (𝟙 L) r).f)
      (DirectSum.lof k ℤ (fun r => (FoamCat.homComplexQ K L r).V) q f') =
    DirectSum.lof k ℤ (fun r => (FoamCat.homComplexQ K L r).V) q f'
  rw [DirectSum.lmap_lof]
  have hid : ((FoamCat.shiftCx q).map (𝟙 L)).f = 𝟙 ((FoamCat.shiftCx q).obj L).X :=
    congrArg Cx.Hom.f ((FoamCat.shiftCx q).map_id L)
  exact congrArg (DirectSum.lof k ℤ (fun r => (FoamCat.homComplexQ K L r).V) q)
    ((congrArg (fun t => f' ≫ t) hid).trans (Category.comp_id f'))

/-- Composition law for covariant postcomposition on `FoamCat.homComplex`
(F l.1272–1302). -/
theorem postcompHomComplex_comp (K : Cx (FoamCat P k B)) {L L' L'' : Cx (FoamCat P k B)}
    (h₁ : L ⟶ L') (h₂ : L' ⟶ L'') :
    postcompHomComplex K (h₁ ≫ h₂) =
      (postcompHomComplex K h₂).comp (postcompHomComplex K h₁) := by
  let : DecidableEq ℤ := Classical.decEq ℤ
  apply gcomplexHom_ext
  apply DirectSum.linearMap_ext
  intro q
  apply LinearMap.ext
  intro f
  let f' : K.X ⟶ ((FoamCat.shiftCx q).obj L).X := f
  change DirectSum.lmap (fun r => (postcompHomComplexQ K (h₁ ≫ h₂) r).f)
      (DirectSum.lof k ℤ (fun r => (FoamCat.homComplexQ K L r).V) q f') =
    DirectSum.lmap (fun r => (postcompHomComplexQ K h₂ r).f)
      (DirectSum.lmap (fun r => (postcompHomComplexQ K h₁ r).f)
        (DirectSum.lof k ℤ (fun r => (FoamCat.homComplexQ K L r).V) q f'))
  rw [DirectSum.lmap_lof, DirectSum.lmap_lof, DirectSum.lmap_lof]
  have hcomp : ((FoamCat.shiftCx q).map (h₁ ≫ h₂)).f =
      ((FoamCat.shiftCx q).map h₁).f ≫ ((FoamCat.shiftCx q).map h₂).f :=
    congrArg Cx.Hom.f ((FoamCat.shiftCx q).map_comp h₁ h₂)
  exact congrArg (DirectSum.lof k ℤ (fun r => (FoamCat.homComplexQ K L'' r).V) q)
    ((congrArg (fun t => f' ≫ t) hcomp).trans (Category.assoc f' _ _).symm)

/-- Precomposition acts on `FoamCat.movieHomClass` by precomposing the movie
representative (F l.1272–1302). -/
theorem precompHomComplex_movieHomClass {K' K L : Cx (FoamCat P k B)}
    (g : K' ⟶ K) (q : ℤ) (f : K ⟶ (FoamCat.shiftCx q).obj L) :
    (precompHomComplex g L).mapH (FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ f)) =
      FoamCat.movieHomClass (K := K') (L := L) q (Quot.mk _ (g ≫ f)) := by
  apply GComplex.cls_congr
  exact letI : DecidableEq ℤ := Classical.decEq ℤ
    DirectSum.lmap_lof (fun r => (precompHomComplexQ g L r).f) q f.f

/-- Postcomposition acts on `FoamCat.movieHomClass` by postcomposing the movie
representative with the shifted chain map (F l.1272–1302). -/
theorem postcompHomComplex_movieHomClass {K L L' : Cx (FoamCat P k B)}
    (h : L ⟶ L') (q : ℤ) (f : K ⟶ (FoamCat.shiftCx q).obj L) :
    (postcompHomComplex K h).mapH (FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ f)) =
      FoamCat.movieHomClass (K := K) (L := L') q (Quot.mk _ (f ≫ (FoamCat.shiftCx q).map h)) := by
  apply GComplex.cls_congr
  exact letI : DecidableEq ℤ := Classical.decEq ℤ
    DirectSum.lmap_lof (fun r => (postcompHomComplexQ K h r).f) q f.f

/-- Specialization of a signed movie class lands in the reduced bidegree `(0, q)`
(F l.1272–1283). -/
theorem reduce_movieHomClass_mem {K L : Cx (FoamCat P k B)} (q : ℤ)
    (movie : Quot (Cx.Homotopic (K := K) (L := (FoamCat.shiftCx q).obj L))) :
    (FoamCat₀.reduceHomComplex K L).mapH (FoamCat.movieHomClass (K := K) (L := L) q movie) ∈
      (FoamCat₀.homComplex (FoamCat₀.reduceCx.obj K) (FoamCat₀.reduceCx.obj L)).Hdeg 0 q :=
  (FoamCat₀.reduceHomComplex K L).mapH_mem_Hdeg (FoamCat.movieHomClass_mem q movie)

/-- A `SignedReferencePair` identifies the corresponding foam Hom classes in
`(FoamCat.homComplex K L).H` (F l.1272–1302). -/
theorem movieHomClass_eq_of_signedReferencePair {K L : Cx (FoamCat P k B)} (q : ℤ)
    {f g : K ⟶ (FoamCat.shiftCx q).obj L} (h : SignedReferencePair f g) :
    FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ f) =
      FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ g) :=
  let ⟨_, _, _, _, _, _, comp, href⟩ := h
  FoamCat.movieHom_eq_of_homotopic q (comp.homotopic href)

/-- A placed exceptional model with homotopic calibrated reference maps produces
equal foam Hom classes for its two boundary readings (F l.596–601, 1272–1302). -/
theorem movieHomClass_eq_of_placed_model {K L U V : Cx (FoamCat P k B)} (q : ℤ)
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {family : FlagFamily M} {catalogue : FlagModelCatalogue}
    {point : ExceptionalPoint family}
    {Presentation : Type*} {recut : Presentation → Presentation → Prop}
    {reads : ExceptionalModel.Charts → Presentation × Presentation → Prop}
    (chart : FlagModelChart catalogue point)
    (boundary : ExceptionalModel.BoundaryReading (catalogue.family chart.variant) recut reads)
    (pair : Presentation × Presentation)
    (track : ExceptionalModel.ChamberReading chart.deformation recut reads pair
      (boundary.sides chart.parameter))
    (eval : Presentation → (K ⟶ (FoamCat.shiftCx q).obj L))
    (cylinder : ∀ x y, recut x y → Cx.Homotopic (eval x) (eval y))
    (source : K ≅ U) (target : (FoamCat.shiftCx q).obj L ≅ V) (f g : U ⟶ V)
    (calibrated : let ref := boundary.sides (catalogue.family chart.variant).reference
      Gl2.Tangle.Movie.SignedEvaluatorComparison source target (eval ref.1) (eval ref.2)
        f g Cx.Homotopic)
    (href : Cx.Homotopic f g) :
    FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ (eval pair.1)) =
      FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ (eval pair.2)) :=
  movieHomClass_eq_of_signedReferencePair q
    (placed_signed_model_referencePair chart boundary pair track eval cylinder
      source target f g calibrated href).1

section AtlasAndEvaluator

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, w} (Filling H X o c)}
  {K L : Cx (FoamCat P k B)} {q : ℤ}

/-- The foam Hom class of a certified signed ball atlas lies in bidegree `(0, q)`
(F l.578–605, 1272–1302). -/
theorem foamHomClass_mem {ι : Type w} {choices : ι → BallReadingContext S}
    {read : S.Presentation → (K ⟶ (FoamCat.shiftCx q).obj L)}
    (atlas : SignedBallAtlas choices read) (F : Filling H X o c) :
    atlas.foamHomClass F ∈ (FoamCat.homComplex K L).Hdeg 0 q :=
  FoamCat.movieHomClass_mem q (atlas.arrow F)

/-- Any two presentations of the same filling evaluate to the same class in
`(FoamCat.homComplex K L).H` (F l.585–605, 1294–1302). -/
theorem foamHomClass_eq_of_represents_pair {ι : Type w} {choices : ι → BallReadingContext S}
    {read : S.Presentation → (K ⟶ (FoamCat.shiftCx q).obj L)}
    (atlas : SignedBallAtlas choices read) {F : Filling H X o c} {m n : S.Presentation}
    (hm : S.represents m F) (hn : S.represents n F) :
    FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ (read m)) =
      FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ (read n)) :=
  (atlas.foamHomClass_of_represents hm).symm.trans (atlas.foamHomClass_of_represents hn)

/-- Certified signed moves connecting representatives of `F` and `G` identify
their `SignedBallAtlas.foamHomClass` values (F l.585–605, 1272–1302). -/
theorem foamHomClass_eq_of_signedMoves {ι : Type w} {choices : ι → BallReadingContext S}
    {read : S.Presentation → (K ⟶ (FoamCat.shiftCx q).obj L)}
    (atlas : SignedBallAtlas choices read) {F G : Filling H X o c} {m n : S.Presentation}
    (hm : S.represents m F) (hn : S.represents n G)
    (h : Relation.EqvGen (S.signedMoves read).step m n) :
    atlas.foamHomClass F = atlas.foamHomClass G := by
  rw [atlas.foamHomClass_of_represents hm, atlas.foamHomClass_of_represents hn]
  exact congrArg (FoamCat.movieHomClass (K := K) (L := L) q)
    (S.signedClass_eq_of_moves read h)

/-- A local signed comparison across a motion fragment `F ↦ move F Φ` preserves
`SignedBallAtlas.foamHomClass` (F l.587–605, 1272–1302). -/
theorem foamHomClass_eq_of_motion_fragment {ι : Type w} {choices : ι → BallReadingContext S}
    {read : S.Presentation → (K ⟶ (FoamCat.shiftCx q).obj L)}
    (atlas : SignedBallAtlas choices read) {F : Filling H X o c}
    {Φ : Diffeotopy (𝓡 4) ∞ X} {p qm : S.Presentation}
    (hp : S.represents p F) (hq : S.represents qm (move F Φ))
    (fragment : Relation.EqvGen (S.signedMoves read).step p qm) :
    atlas.foamHomClass F = atlas.foamHomClass (move F Φ) :=
  foamHomClass_eq_of_signedMoves atlas hp hq fragment

/-- A ball-supported collared motion fixing an open neighbourhood of `b.collars`
preserves `SignedBallAtlas.foamHomClass` (F l.587–605, 1272–1302). -/
theorem foamHomClass_eq_of_collared_motion {ι : Type w} {choices : ι → BallReadingContext S}
    {read : S.Presentation → (K ⟶ (FoamCat.shiftCx q).obj L)}
    (atlas : SignedBallAtlas choices read) (b : BallReadingContext S)
    (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) {W : Set X} (hW : IsOpen W)
    (room : closure (b.collars : Set X) ⊆ W)
    (outside : ∀ t x, x ∉ b.chart.val '' ball (0 : E4) 1 → Φ (t, x) = x)
    (fixed : ∀ t x, x ∈ W → Φ (t, x) = x)
    (admitted : b.admissible F) (compatible : b.compatible (move F Φ))
    (targets : ∀ (patches : Set BallProductPatch)
      (href : ∀ Q ∈ patches, ∃ P ∈ b.productPatches,
        Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube),
      let B := (b.refinePatches patches href).signedMoves read
      BallMovieTargets (S.signedMoves read) B.admissible B.adapted B.representsRel
        B.localStep B.chart B.collars) :
    atlas.foamHomClass F = atlas.foamHomClass (move F Φ) := by
  obtain ⟨p, qm, hp, hq, hmoves, _⟩ :=
    b.exists_signed_comparison_of_collared_motion read F Φ hW room outside fixed
      admitted compatible targets
  exact foamHomClass_eq_of_signedMoves atlas hp hq hmoves

/-- A decorated shell read in the certified signed language preserves the foam
Hom class between its left and right endpoints (F l.596–605, 1272–1302). -/
theorem foamHomClass_eq_of_decorated_shell
    (read : S.Presentation → (K ⟶ (FoamCat.shiftCx q).obj L))
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {flag : FlagFamily M} {catalogue : FlagModelCatalogue} {shell : ℝ → Filling H X o c}
    (D : DecoratedShellReading (S.signedMoves read) flag catalogue shell)
    {a b : ℝ} (cover : FiniteModelCoverOn catalogue flag a b) :
    FoamCat.movieHomClass (K := K) (L := L) q
        (Quot.mk _ (read (D.read a cover.left_nonexceptional).val)) =
      FoamCat.movieHomClass (K := K) (L := L) q
        (Quot.mk _ (read (D.read b cover.right_nonexceptional).val)) :=
  congrArg (FoamCat.movieHomClass (K := K) (L := L) q)
    (S.signedClass_eq_of_decorated_shell read D cover)

/-- Precomposition acts functorially on `SignedBallAtlas.foamHomClass` for any
representative of `F` (F l.1272–1302). -/
theorem precomp_foamHomClass_of_represents {ι : Type w} {choices : ι → BallReadingContext S}
    {read : S.Presentation → (K ⟶ (FoamCat.shiftCx q).obj L)}
    (atlas : SignedBallAtlas choices read) {K' : Cx (FoamCat P k B)} (g : K' ⟶ K)
    {F : Filling H X o c} {m : S.Presentation} (hm : S.represents m F) :
    (precompHomComplex g L).mapH (atlas.foamHomClass F) =
      FoamCat.movieHomClass (K := K') (L := L) q (Quot.mk _ (g ≫ read m)) := by
  rw [atlas.foamHomClass_of_represents hm]
  exact precompHomComplex_movieHomClass g q (read m)

/-- Postcomposition acts functorially on `SignedBallAtlas.foamHomClass` for any
representative of `F` (F l.1272–1302). -/
theorem postcomp_foamHomClass_of_represents {ι : Type w} {choices : ι → BallReadingContext S}
    {read : S.Presentation → (K ⟶ (FoamCat.shiftCx q).obj L)}
    (atlas : SignedBallAtlas choices read) {L' : Cx (FoamCat P k B)} (h : L ⟶ L')
    {F : Filling H X o c} {m : S.Presentation} (hm : S.represents m F) :
    (postcompHomComplex K h).mapH (atlas.foamHomClass F) =
      FoamCat.movieHomClass (K := K) (L := L') q
        (Quot.mk _ (read m ≫ (FoamCat.shiftCx q).map h)) := by
  rw [atlas.foamHomClass_of_represents hm]
  exact postcompHomComplex_movieHomClass h q (read m)

/-- Specialization of `SignedBallAtlas.foamHomClass F` acts directly on any
actual representative `m` of `F` in the selected quantum summand
(F l.1272–1302). -/
theorem reduce_foamHomClass_of_represents {ι : Type w} {choices : ι → BallReadingContext S}
    {read : S.Presentation → (K ⟶ (FoamCat.shiftCx q).obj L)}
    (atlas : SignedBallAtlas choices read) {F : Filling H X o c} {m : S.Presentation}
    (hm : S.represents m F) :
    let reduction := FoamCat₀.reduceCx (P := P) (k := k) (C := B)
    let K₀ := reduction.obj K
    let L₀ := reduction.obj L
    let f₀ : K₀ ⟶ (FoamCat₀.shiftCx q).obj L₀ := reduction.map (read m)
    (FoamCat₀.reduceHomComplex K L).mapH (atlas.foamHomClass F) =
      (FoamCat₀.homComplex K₀ L₀).cls (FoamCat₀.homIncl K₀ L₀ q f₀.f)
        (FoamCat₀.homIncl_closed (K := K₀) (L := L₀) q f₀) := by
  rw [atlas.foamHomClass_of_represents hm]
  exact FoamCat.reduce_movieHomClass q (read m)

/-- Specialization of `SignedBallAtlas.foamHomClass F` lies in reduced bidegree
`(0, q)` (F l.1272–1283). -/
theorem reduce_foamHomClass_mem {ι : Type w} {choices : ι → BallReadingContext S}
    {read : S.Presentation → (K ⟶ (FoamCat.shiftCx q).obj L)}
    (atlas : SignedBallAtlas choices read) (F : Filling H X o c) :
    (FoamCat₀.reduceHomComplex K L).mapH (atlas.foamHomClass F) ∈
      (FoamCat₀.homComplex (FoamCat₀.reduceCx.obj K) (FoamCat₀.reduceCx.obj L)).Hdeg 0 q :=
  reduce_movieHomClass_mem q (atlas.arrow F)

/-- The homogeneous foam Hom class induced by a global `SignedBallEvaluator`
and a geometric `BallMovieAtlas` (F l.578–605, 1272–1302). -/
def evaluatorFoamHomClass {ι : Type w} {choices : ι → BallReadingContext S}
    (D : SignedBallEvaluator S K ((FoamCat.shiftCx q).obj L))
    (atlas : BallMovieAtlas choices) (F : Filling H X o c) :
    (FoamCat.homComplex K L).H :=
  FoamCat.movieHomClass (K := K) (L := L) q (D.arrow atlas F)

/-- `evaluatorFoamHomClass` lies in bidegree `(0, q)` (F l.1272–1283). -/
theorem evaluatorFoamHomClass_mem {ι : Type w} {choices : ι → BallReadingContext S}
    (D : SignedBallEvaluator S K ((FoamCat.shiftCx q).obj L))
    (atlas : BallMovieAtlas choices) (F : Filling H X o c) :
    evaluatorFoamHomClass D atlas F ∈ (FoamCat.homComplex K L).Hdeg 0 q :=
  FoamCat.movieHomClass_mem q (D.arrow atlas F)

/-- Any presentation of `F` computes `evaluatorFoamHomClass D atlas F`
(F l.585–605, 1294–1302). -/
theorem evaluatorFoamHomClass_of_represents {ι : Type w} {choices : ι → BallReadingContext S}
    (D : SignedBallEvaluator S K ((FoamCat.shiftCx q).obj L))
    (atlas : BallMovieAtlas choices) {F : Filling H X o c} {m : S.Presentation}
    (hm : S.represents m F) :
    evaluatorFoamHomClass D atlas F =
      FoamCat.movieHomClass (K := K) (L := L) q (Quot.mk _ (D.read m)) :=
  congrArg (FoamCat.movieHomClass (K := K) (L := L) q) (D.arrow_of_represents atlas hm)

/-- **Full isotopy invariance of signed ball-to-foam evaluation:** isotopic
labelled fillings induce the exact same class in `(FoamCat.homComplex K L).H`
(F l.585–605, 1272–1302). -/
theorem evaluatorFoamHomClass_eq_of_isotopic {ι : Type w} {choices : ι → BallReadingContext S}
    (D : SignedBallEvaluator S K ((FoamCat.shiftCx q).obj L))
    (atlas : BallMovieAtlas choices) {F G : Filling H X o c}
    (hFG : Filling.Isotopic F G) :
    evaluatorFoamHomClass D atlas F = evaluatorFoamHomClass D atlas G := by
  obtain ⟨m, hm⟩ := atlas.presents F
  obtain ⟨n, hn⟩ := atlas.presents G
  rw [evaluatorFoamHomClass_of_represents D atlas hm,
    evaluatorFoamHomClass_of_represents D atlas hn]
  exact congrArg (FoamCat.movieHomClass (K := K) (L := L) q)
    (S.eval_eq_of_isotopic atlas.complete (fun p => Quot.mk Cx.Homotopic (D.read p))
      (fun _ _ step => D.class_eq_of_step step) hm hn hFG)

/-- Specialization of `evaluatorFoamHomClass` is invariant under `Filling.Isotopic`
(F l.1272–1302). -/
theorem reduce_evaluatorFoamHomClass_eq_of_isotopic {ι : Type w}
    {choices : ι → BallReadingContext S}
    (D : SignedBallEvaluator S K ((FoamCat.shiftCx q).obj L))
    (atlas : BallMovieAtlas choices) {F G : Filling H X o c}
    (hFG : Filling.Isotopic F G) :
    (FoamCat₀.reduceHomComplex K L).mapH (evaluatorFoamHomClass D atlas F) =
      (FoamCat₀.reduceHomComplex K L).mapH (evaluatorFoamHomClass D atlas G) :=
  congrArg (FoamCat₀.reduceHomComplex K L).mapH
    (evaluatorFoamHomClass_eq_of_isotopic D atlas hFG)

end AtlasAndEvaluator

end FoamHomFunctoriality

/-! ### Section 4: Lee cobordism sign and disjoint-union graft coherence -/

section LeeCoherence

open LeeFilling Gl2.Tangle.MovieTool Gl2.Tangle.MovieTool.BentMorse

/-- Unified Euler parity and orientation-weight exponent law for any closed
sheet of a Lee ball filling (F l.1294–1306; Ren–Willis equation (12)). -/
theorem closedSheet_euler_and_exponent {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) (c : Sheet F) (e : EndRadius F)
    (hIn : ∀ i z, inputSheet F i z ≠ c) (hOut : ∀ z, e.outputSheet z ≠ c) :
    Even (sheetEuler F c) ∧
    2 * exponent F e.outputSheet c = -sheetEuler F c ∧
    exponent F e.outputSheet c = (-sheetEuler F c) / 2 ∧
    (sheetEuler F c = 0 → exponent F e.outputSheet c = 0) ∧
    (sheetEuler F c = 2 → exponent F e.outputSheet c = -1) := by
  have heven := even_sheetEuler_of_noBoundary F c e hIn hOut
  have htwo := two_mul_exponent_of_noBoundary F c e hIn hOut
  refine ⟨heven, htwo, by omega, fun h0 => by omega, fun h2 => by omega⟩

/-- The closed-sheet exponent is independent of the choice of conical cutoff
radius `e` (F l.1294–1306). -/
theorem closedSheet_exponent_indep {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) (c : Sheet F) (e₁ e₂ : EndRadius F) :
    exponent F e₁.outputSheet c = exponent F e₂.outputSheet c := by
  rw [e₁.outputSheet_eq e₂]

/-- Evaluate an embedded spectator union with a connected split-saddle graft
on every spectator label tuple, combining `LeeSpectator.operation_union_graft`
with `LeeGraft.operation_graft_connected` (F l.1294–1306, 1351–1354). -/
theorem spectatorUnion_graft_connected_evaluation {L K M : FramedLink}
    {B D : BallFilling Label L} {i : Fin B.n} {G : BallFilling Label (B.link i)}
    {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    {Sp : BallFilling Label K} {T : BallFilling Label M}
    {uIdx : Fin T.n ≃ Fin D.n ⊕ Fin Sp.n}
    (u : IsSpectatorUnion D Sp T uIdx)
    [ConnectedSpace B.surface.carrier] [ConnectedSpace G.surface.carrier]
    (hB : B.n = 1) (positive : 0 < G.n) (hG : G.IsInUnitBall)
    (graft : B.IsSubstAlong i G D a) (hL : Nat.card (LinkComponent L) = 2)
    (seam : linkSupport (B.link i) ≃ₜ Circle) (b : EndRadius B)
    (pants : Core B b.radius ≃ₜ planarSurface 2)
    (w : ∀ j, Label (Sp.link j)) :
    operation T (u.assembleLabels D.label w) =
      operationWithSpectator Sp u.splitBoundary
        (operation B (Function.update B.label i (operation G G.label))) w :=
  u.operation_union_graft
    (operation_graft_connected hB positive hG graft hL seam b pants) w

/-- Evaluate an embedded spectator union with a capped connected graft along
any single circular seam (F l.1294–1306, 1351–1354). -/
theorem spectatorUnion_graft_capping_evaluation {L K M' : FramedLink}
    {C : Type} [TopologicalSpace C] [T2Space C] [CompactSpace C] [ConnectedSpace C]
    [ChartedSpace (Fin 2 → ℝ) C] [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ C]
    {B D : BallFilling Label L} {i : Fin B.n} {G : BallFilling Label (B.link i)}
    {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    {Sp : BallFilling Label K} {T : BallFilling Label M'}
    {uIdx : Fin T.n ≃ Fin D.n ⊕ Fin Sp.n}
    (u : IsSpectatorUnion D Sp T uIdx)
    [ConnectedSpace B.surface.carrier] [ConnectedSpace G.surface.carrier]
    (hB : B.n = 1) (hG : G.IsInUnitBall) (graft : B.IsSubstAlong i G D a)
    (seam : linkSupport (B.link i) ≃ₜ Circle) (c : Sheet B)
    (o : HomologicalOrientation C (Fin 2 → ℝ) 2) {P : Set C} (hP : P.Finite)
    (sheet : {x : B.surface.carrier // ConnectedComponents.mk x = c} ≃ₕ ↥Pᶜ)
    (points : P ≃ LinkComponent L ⊕ InputCircle B)
    (w : ∀ j, Label (Sp.link j)) :
    operation T (u.assembleLabels D.label w) =
      operationWithSpectator Sp u.splitBoundary
        (operation B (Function.update B.label i (operation G G.label))) w :=
  u.operation_union_graft
    (operation_graft_connected_of_capping hB hG graft seam c o hP sheet points) w

section SignedClosedSplit

variable {R A : Type} [CommRing R] [CommRing A] [Algebra ℚ R] [Algebra ℚ A]
  [Invertible (2 : R)] [Invertible (2 : A)] {P : Pigments R}
  {Event : Type} {T : LocalTemplates P ℚ Event} {B : DiagramBoundary Empty}
  {realizes : SphericalLinkRealization P ℚ B} {G : SphericalMovieGeometry T B realizes}

/-- Specializing the closed split source foam object agrees definitionally with
`saddleSource` over the specialized pigments (F l.1272–1283). -/
theorem specialize_closedSplitSource_eq (φ : R →ₐ[ℚ] A) (b : Bool) :
    (FoamCat.specialize (B := Empty) P φ).obj
      ((FoamCat.reindex (noCuts Unit)).obj
        ((FoamCat.reindex (Bent.cut b)).obj FoamCat.swapArcs)) =
    (FoamCat.reindex (noCuts Unit)).obj
      (saddleSource (P := P.map φ.toRingHom) (k := ℚ) true b) := rfl

/-- Specializing the closed split target foam object agrees definitionally with
`saddleTarget` over the specialized pigments (F l.1272–1283). -/
theorem specialize_closedSplitTarget_eq (φ : R →ₐ[ℚ] A) (b : Bool) :
    (FoamCat.specialize (B := Empty) P φ).obj
      ((FoamCat.reindex (noCuts Unit)).obj
        ((FoamCat.reindex (Bent.cut b)).obj (FoamCat.swapArcs.surgery false true))) =
    (FoamCat.reindex (noCuts Unit)).obj
      (saddleTarget (P := P.map φ.toRingHom) (k := ℚ) true b) := rfl

/-- Quantum shift disappears on objects under `generatedLeeFunctor`
(F l.1196–1200, 1272–1283). -/
theorem generatedLee_shiftCx_obj (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1)
    (q : ℤ) (K : Cx (FoamCat P ℚ Empty)) :
    (Cx.map (SignedSphericalMovies.generatedLeeFunctor (P := P) φ hLee)).obj
      ((FoamCat.shiftCx q).obj K) =
    (Cx.map (SignedSphericalMovies.generatedLeeFunctor (P := P) φ hLee)).obj K := rfl

/-- Canonical source single-term isomorphism for the closed split word, typed
directly in the specialized `saddleSource` state module (F l.1272–1283, 1294–1306). -/
def closedSplitSourceIso (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1) (b : Bool) :
    (Cx.map (SignedSphericalMovies.generatedLeeFunctor (P := P) φ hLee)).obj
      (Diagram.close (noCuts Unit) (.close (Bent.cut b) (.flat FoamCat.swapArcs))).complex ≅
    Cx.single ((FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
      ((FoamCat.reindex (noCuts Unit)).obj
        (saddleSource (P := P.map φ.toRingHom) (k := ℚ) true b))) 0 :=
  (closedSplitSourceChart φ hLee b).trans
    (eqToIso (congrArg
      (fun Z => Cx.single ((FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj Z) 0)
      (specialize_closedSplitSource_eq (P := P) φ b)))

/-- Canonical target single-term isomorphism for the closed split word, typed
directly in the specialized `saddleTarget` state module (F l.1272–1283, 1294–1306). -/
def closedSplitTargetIso (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1) (b : Bool) :
    (Cx.map (SignedSphericalMovies.generatedLeeFunctor (P := P) φ hLee)).obj
      (Diagram.close (noCuts Unit)
        (.close (Bent.cut b) (.flat (FoamCat.swapArcs.surgery false true)))).complex ≅
    Cx.single ((FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
      ((FoamCat.reindex (noCuts Unit)).obj
        (saddleTarget (P := P.map φ.toRingHom) (k := ℚ) true b))) 0 :=
  (closedSplitTargetChart φ hLee b).trans
    (eqToIso (congrArg
      (fun Z => Cx.single ((FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj Z) 0)
      (specialize_closedSplitTarget_eq (P := P) φ b)))

/-- Full source endpoint chart for a closed split presentation in `G`, typed
directly on `(G.diagram source).diagram.complex` (F l.1272–1283, 1294–1306). -/
def closedSplitSourceChartOf (G : SphericalMovieGeometry T B realizes)
    (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1) {source : FramedLink} (b : Bool)
    (src : (G.diagram source).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat FoamCat.swapArcs))) :
    (Cx.map (SignedSphericalMovies.generatedLeeFunctor (P := P) φ hLee)).obj
      (G.diagram source).diagram.complex ≅
    Cx.single ((FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
      ((FoamCat.reindex (noCuts Unit)).obj
        (saddleSource (P := P.map φ.toRingHom) (k := ℚ) true b))) 0 :=
  ((Cx.map (SignedSphericalMovies.generatedLeeFunctor (P := P) φ hLee)).mapIso
      (eqToIso (congrArg Diagram.complex src))).trans
    (closedSplitSourceIso φ hLee b)

/-- Full target endpoint chart for a closed split presentation in `G`, absorbing
the target quantum normalization directly into `(G.diagram target).diagram.complex`
(F l.1272–1283, 1294–1306). -/
def closedSplitTargetChartOf (G : SphericalMovieGeometry T B realizes)
    (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1) {target : FramedLink} (q : ℤ) (b : Bool)
    (dst : (G.shiftedTarget target q).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat (FoamCat.swapArcs.surgery false true)))) :
    (Cx.map (SignedSphericalMovies.generatedLeeFunctor (P := P) φ hLee)).obj
      (G.diagram target).diagram.complex ≅
    Cx.single ((FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).obj
      ((FoamCat.reindex (noCuts Unit)).obj
        (saddleTarget (P := P.map φ.toRingHom) (k := ℚ) true b))) 0 :=
  (eqToIso (generatedLee_shiftCx_obj (P := P) φ hLee q
      (G.diagram target).diagram.complex).symm).trans
    (((Cx.map (SignedSphericalMovies.generatedLeeFunctor (P := P) φ hLee)).mapIso
        (G.targetNormalization target q)).symm.trans
      (((Cx.map (SignedSphericalMovies.generatedLeeFunctor (P := P) φ hLee)).mapIso
          (eqToIso (congrArg Diagram.complex dst))).trans
        (closedSplitTargetIso φ hLee b)))

set_option backward.isDefEq.respectTransparency false in
/-- Exact closed-split word identity rewritten into the canonical endpoint charts
`closedSplitSourceChartOf` and `closedSplitTargetChartOf`
(F l.1272–1283, 1294–1306). -/
theorem generatedLeeChain_closedSplitWord_of
    (M : SignedSphericalMovies G) (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1)
    {source target : FramedLink} {q : ℤ}
    (m : G.Presentation source target q) (b : Bool)
    (src : (G.diagram source).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat FoamCat.swapArcs)))
    (dst : (G.shiftedTarget target q).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat (FoamCat.swapArcs.surgery false true))))
    (word : HEq (G.film m).toAlgebra (closedSplitWord (Event := TemplateEvent T) b)) :
    (closedSplitSourceChartOf G φ hLee b src).inv ≫ M.generatedLeeChain φ hLee m ≫
        (closedSplitTargetChartOf G φ hLee q b dst).hom =
      Cx.singleMap ((FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)).map
        (closedSaddle (P := P.map φ.toRingHom) true b)) 0 := by
  have hraw := M.generatedLeeChain_closedSplitWord φ hLee m b src dst word
  unfold closedSplitSourceChartOf closedSplitTargetChartOf closedSplitSourceIso closedSplitTargetIso
  simp only [Iso.trans_inv, Iso.trans_hom, eqToIso_refl, Iso.refl_inv, Iso.refl_hom,
    Category.id_comp, Category.comp_id, Category.assoc] at hraw ⊢
  exact (Category.id_comp _).trans hraw

/-- Exact closed-split word presentation evaluates the generated Lee cobordism
on a positive-arity graft into a rounded split, with no external homotopy
hypothesis required (F l.1272–1283, 1294–1306, 1351–1354). -/
theorem generatedLeeCobordism_closedSplitWord_graft
    (M : SignedSphericalMovies G) (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1)
    {source target : FramedLink} (S : SphericalCobordism source target)
    (C : S.RoundedSplitCharts) (out : Bool ≃ LinkComponent target)
    (seam : linkSupport source ≃ₜ Circle) (b : Bool)
    (hPigment : ((P.map φ.toRingHom).r false : A) ^ 2 = 2)
    {q : ℤ} (m : G.Presentation source target q) (hm : G.represents m S)
    (src : (G.diagram source).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat FoamCat.swapArcs)))
    (dst : (G.shiftedTarget target q).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat (FoamCat.swapArcs.surgery false true))))
    (word : HEq (G.film m).toAlgebra (closedSplitWord (Event := TemplateEvent T) b))
    {F : BallFilling Label source} {D : BallFilling Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    (v : Label source) {a : Fin D.n ≃ {j : Fin S.filling.n // j ≠ S.inputIndex} ⊕ Fin F.n}
    (graft : (S.labelled v).IsSubstAlong S.inputIndex F D a) :
    let States := FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)
    let sourceChart := closedSplitSourceChartOf G φ hLee b src
    let targetChart := closedSplitTargetChartOf G φ hLee q b dst
    let x : States.obj ((FoamCat.reindex (noCuts Unit)).obj
        (saddleSource (P := P.map φ.toRingHom) (k := ℚ) true b)) :=
      ⟨splitInputState (P.map φ.toRingHom) (fun c => LeeFilling.evaluate F (fun _ => c)),
        splitInputState_mem (P.map φ.toRingHom) hPigment _⟩
    ∃ y : States.obj ((FoamCat.reindex (noCuts Unit)).obj
        (saddleTarget (P := P.map φ.toRingHom) (k := ℚ) true b)),
      Subtype.val y = splitOutputState (P.map φ.toRingHom)
        (fun σ => LeeFilling.evaluate D (σ ∘ out.symm)) ∧
      M.generatedLeeCobordism φ hLee S
          (Cx.chainClass₀ (SignedSphericalMovies.singletonLabel x ≫ sourceChart.inv)) =
        Cx.chainClass₀ (SignedSphericalMovies.singletonLabel y ≫ targetChart.inv) :=
  M.generatedLeeCobordism_roundedSplit_graft φ hLee S C out seam b hPigment hm
    (closedSplitSourceChartOf G φ hLee b src) (closedSplitTargetChartOf G φ hLee q b dst)
    (Cx.Homotopic.of_eq (generatedLeeChain_closedSplitWord_of M φ hLee m b src dst word))
    positive hF v graft

/-- **Unified signed Lee cobordism, closed-split film, disjoint-union spectator,
and closed-sheet coherence theorem** (Paper F l.1272–1306, 1351–1354):
for a rounded split cobordism `S` presented by `closedSplitWord`, any isotopic
cobordism `S'` with a positive-arity graft `D`, and any embedded spectator union
`U = D ⊔ Sp`:
1. `M.generatedLeeCobordism φ hLee S'` maps the incoming Lee state of `F` to
   the exact outgoing Lee state of `D` in the canonical closed-split charts;
2. the geometric orientation sum of `S.labelled v` has exact split signs `(+2, -2)`
   and vanishes on mixed colourings;
3. for every spectator label tuple `w`, `operation U (u.assembleLabels D.label w)`
   factors through the substituted graft and the spectator; and
4. every closed sheet `c` of `U` has even Euler characteristic and exact exponent
   `2 * exponent U e.outputSheet c = -sheetEuler U c`. -/
theorem signed_lee_cobordism_spectator_graft_coherence
    (M : SignedSphericalMovies G) (φ : R →ₐ[ℚ] A) (hLee : φ P.teeVal = 1)
    {source target K Mlink : FramedLink}
    {S S' : SphericalCobordism source target} (motion : S.Isotopic S')
    (C : S.RoundedSplitCharts) (out : Bool ≃ LinkComponent target)
    (seam : linkSupport source ≃ₜ Circle) (b : Bool)
    (hPigment : ((P.map φ.toRingHom).r false : A) ^ 2 = 2)
    {q : ℤ} (m : G.Presentation source target q) (hm : G.represents m S)
    {q' : ℤ} (n : G.Presentation source target q') (hn : G.represents n S')
    (src : (G.diagram source).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat FoamCat.swapArcs)))
    (dst : (G.shiftedTarget target q).diagram =
      .close (noCuts Unit) (.close (Bent.cut b) (.flat (FoamCat.swapArcs.surgery false true))))
    (word : HEq (G.film m).toAlgebra (closedSplitWord (Event := TemplateEvent T) b))
    {F : BallFilling Label source} {D : BallFilling Label target}
    [ConnectedSpace F.surface.carrier] (positive : 0 < F.n) (hF : F.IsInUnitBall)
    (v : Label source)
    {a : Fin D.n ≃ {j : Fin S'.filling.n // j ≠ S'.inputIndex} ⊕ Fin F.n}
    (graft : (S'.labelled v).IsSubstAlong S'.inputIndex F D a)
    {Sp : BallFilling Label K} {U : BallFilling Label Mlink}
    {uIdx : Fin U.n ≃ Fin D.n ⊕ Fin Sp.n}
    (u : IsSpectatorUnion D Sp U uIdx) :
    let States := FoamCat.leeStates (k := ℚ) ((P.map_teeVal φ).trans hLee)
    let sourceChart := closedSplitSourceChartOf G φ hLee b src
    let targetChart := closedSplitTargetChartOf G φ hLee q b dst
    let x : States.obj ((FoamCat.reindex (noCuts Unit)).obj
        (saddleSource (P := P.map φ.toRingHom) (k := ℚ) true b)) :=
      ⟨splitInputState (P.map φ.toRingHom) (fun c => LeeFilling.evaluate F (fun _ => c)),
        splitInputState_mem (P.map φ.toRingHom) hPigment _⟩
    (∃ y : States.obj ((FoamCat.reindex (noCuts Unit)).obj
        (saddleTarget (P := P.map φ.toRingHom) (k := ℚ) true b)),
      Subtype.val y = splitOutputState (P.map φ.toRingHom)
        (fun σ => LeeFilling.evaluate D (σ ∘ out.symm)) ∧
      M.generatedLeeCobordism φ hLee S'
          (Cx.chainClass₀ (SignedSphericalMovies.singletonLabel x ≫ sourceChart.inv)) =
        Cx.chainClass₀ (SignedSphericalMovies.singletonLabel y ≫ targetChart.inv)) ∧
    ((fun σ => LeeFilling.evaluate (S.labelled v) (σ ∘ out.symm)) =
      splitCoordinates (fun c => v (fun _ => c))) ∧
    (∀ w : ∀ j, Label (Sp.link j),
      operation U (u.assembleLabels D.label w) =
        operationWithSpectator Sp u.splitBoundary
          (operation (S'.labelled v)
            (Function.update (S'.labelled v).label S'.inputIndex (operation F F.label))) w) ∧
    (∀ (c : Sheet U) (e : EndRadius U),
      (∀ i z, inputSheet U i z ≠ c) → (∀ z, e.outputSheet z ≠ c) →
      Even (sheetEuler U c) ∧ 2 * exponent U e.outputSheet c = -sheetEuler U c) := by
  dsimp only
  have hlee := M.generatedLeeCobordism_roundedSplit_graft_of_isotopic φ hLee motion
    C out seam b hPigment hm hn
    (closedSplitSourceChartOf G φ hLee b src) (closedSplitTargetChartOf G φ hLee q b dst)
    (Cx.Homotopic.of_eq (generatedLeeChain_closedSplitWord_of M φ hLee m b src dst word))
    positive hF v graft
  have hsplit := S.evaluate_roundedSplit C out seam v
  have hcard : Nat.card (LinkComponent target) = 2 :=
    (Nat.card_congr out).symm.trans (by rw [Nat.card_eq_fintype_card]; decide)
  let C' := C.transport motion
  let : ConnectedSpace (S'.labelled v).surface.carrier := C'.connectedSpace_carrier
  have hgraftEq : operation D D.label =
      operation (S'.labelled v)
        (Function.update (S'.labelled v).label S'.inputIndex (operation F F.label)) :=
    operation_graft_connected S'.one positive hF graft hcard seam
      (unitEndRadius S'.inUnitBall) C'.coreHomeomorph
  exact ⟨hlee, hsplit, fun w => u.operation_union_graft hgraftEq w,
    fun c e hIn hOut => ⟨even_sheetEuler_of_noBoundary U c e hIn hOut,
      two_mul_exponent_of_noBoundary U c e hIn hOut⟩⟩

end SignedClosedSplit

end LeeCoherence

end ExoticS4.Movie.SignedBallReadingAssembly
