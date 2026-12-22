/- Physical crossings of smooth spherical link projections (F l.582–586, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.SmoothSphericalProjection

/-!
# Physical crossing sheets

The over sheet is selected by its actual third coordinate. Both sheet labels
are points of the positively parametrized original component circles.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti SmoothLinkProjectionGenericity
open scoped ContDiff Manifold Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Projection to the first two actual pole coordinates (F l.582–586). -/
def plane : E3 →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

/-- The fixed right inverse to the planar projection (F l.582–586). -/
def planeLift : (ℝ × ℝ) →L[ℝ] E3 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1)

/-- The two polynomial displacements are exactly the two planar coordinates
(F l.582–586). -/
theorem rightInverse_plane : RightInverse planeLift plane := by
  intro w
  simp [plane, planeLift, EuclideanSpace.proj, EuclideanSpace.single]

/-- The remaining coordinate orders the physical sheets (F l.582–586). -/
def height : E3 →L[ℝ] ℝ := EuclideanSpace.proj 2

/-- The planar coordinates and height together recover the entire ambient
point, so distinct sheets cannot have tied heights (F l.582–586). -/
theorem point_eq_of_plane_height_eq {x y : E3} (hp : plane x = plane y)
    (hh : height x = height y) : x = y := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp_all [plane, height, EuclideanSpace.proj, Prod.ext_iff]

/-- Choose one actual regular smooth perturbation of the given link in the
specified pole chart, with coefficient norm less than one (F l.582–586). -/
def coefficient (L : FramedLink) (p : LinkPole L) : ProjectionPolynomial E3 (ℝ × ℝ) 2 :=
  (exists_regular_ambient_perturbation L p plane planeLift rightInverse_plane
    (by simp [Module.finrank_prod]) (ρ := 1) zero_lt_one).choose

/-- All regular projection conditions hold for the same chosen coefficients
(F l.582–586). -/
theorem regular (L : FramedLink) (p : LinkPole L) :
    IsRegularCircleProjection (planarPerturbation plane planeLift
      (SphericalLinkCircles.projected L p) (coefficient L p)) :=
  (exists_regular_ambient_perturbation L p plane planeLift rightInverse_plane
    (by simp [Module.finrank_prod]) (ρ := 1) zero_lt_one).choose_spec.2.1

/-- The original component and positive circle parameter of a sheet
(F l.582–586, 1272–1283). -/
abbrev Parameter (L : FramedLink) := Σ _ : Fin (SphericalLinkCircles.count L), Circle

/-- The actual smooth spatial point of a labelled sheet (F l.582–586). -/
def point (L : FramedLink) (p : LinkPole L) (x : Parameter L) : E3 :=
  circlePerturbation planeLift (SphericalLinkCircles.projected L p x.1)
    (coefficient L p, x.2)

/-- The ambient comparison obtained when selecting these same coefficients
preserves the positive circle orientation (F l.1189–1195, 1272–1283). -/
theorem exists_positive_ambient_comparison (L : FramedLink) (p : LinkPole L) :
    ∃ e : Fin (SphericalLinkCircles.count L) → Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
    ∃ Φ : Diffeotopy (𝓡 3) ∞ E3, ∃ K : Set E3,
      (∀ i z, TauCeti.Manifold.Orientation.IsOrientationPreservingAt
        circleOrientation circleOrientation (e i) z) ∧
      IsCompact K ∧ (∀ t y, y ∉ K → Φ (t, y) = y) ∧
      (∀ i z, Φ (1, SphericalLinkCircles.projected L p i z) =
        point L p ⟨i, (e i).symm z⟩) ∧
      ∀ i z, SphericalLinkCircles.transportedEquation L p Φ 1
        (point L p ⟨i, (e i).symm z⟩) = 0 :=
  (exists_regular_ambient_perturbation L p plane planeLift rightInverse_plane
    (by simp [Module.finrank_prod]) (ρ := 1) zero_lt_one).choose_spec.2.2

/-- All the selected spatial circles are embedded and pairwise disjoint,
using their single simultaneous ambient comparison (F l.582–586). -/
theorem injective_point (L : FramedLink) (p : LinkPole L) : Injective (point L p) := by
  obtain ⟨e, Φ, K, -, -, -, hend, -⟩ := exists_positive_ambient_comparison L p
  intro x y h
  apply (Equiv.sigmaCongrRight fun i => (e i).toEquiv).injective
  apply injective_sphericalLinkParameters L p
  apply Φ.final.injective
  simpa only [Diffeomorph.coe_toEquiv, Equiv.sigmaCongrRight_apply,
    Diffeotopy.final_apply, hend,
    Diffeomorph.symm_apply_apply, Sigma.eta] using h

/-- Each selected spatial component is a smooth embedding, as certified by
its immersed projection and compact source circle (F l.582–586). -/
theorem isSmoothEmbedding_component (L : FramedLink) (p : LinkPole L)
    (i : Fin (SphericalLinkCircles.count L)) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (fun z => point L p ⟨i, z⟩) := by
  have hs : ContMDiff (𝓡 1) (𝓡 3) ∞ (fun z => point L p ⟨i, z⟩) :=
    (contMDiff_circlePerturbation planeLift
      (SphericalLinkCircles.contMDiff_projected L p i)).comp
        (contMDiff_const.prodMk contMDiff_id)
  refine ⟨hs.isImmersion_of_isImmersion_comp (g := plane) (by simp)
    (fun _ => (plane.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
    ((regular L p).1 i), ?_⟩
  exact (hs.continuous.isClosedEmbedding fun z w h =>
    congrArg (fun x : Parameter L => x.2)
      (show (⟨i, z⟩ : Parameter L) = ⟨i, w⟩ from injective_point L p h)).isEmbedding

/-- The same actual smooth link carries every physical crossing sheet and
has the positive framed ambient comparison above (F l.1189–1195). -/
def smoothLink (L : FramedLink) (p : LinkPole L) :
    SmoothLinkEmbedding (𝓡 3) E3 (SphericalLinkCircles.count L) where
  component i := SmoothEmbedding.ofIsSmoothEmbedding (fun z => point L p ⟨i, z⟩)
    (isSmoothEmbedding_component L p i)
  pairwiseDisjoint_range := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro a ⟨z, hz⟩ ⟨w, hw⟩
    exact hij (congrArg Sigma.fst
      (show (⟨i, z⟩ : Parameter L) = ⟨j, w⟩ from injective_point L p
        (by simpa only [SmoothEmbedding.ofIsSmoothEmbedding_apply] using hz.trans hw.symm)))

/-- The actual projected position of an original labelled sheet
(F l.582–586). -/
def projectedPoint (L : FramedLink) (p : LinkPole L) (x : Parameter L) : ℝ × ℝ :=
  plane (point L p x)

/-- The entire ordered double-point locus is finite, including crossings
between different components (F l.582–586). -/
theorem finite_orderedCrossings (L : FramedLink) (p : LinkPole L) :
    (crossingPairs (projectedPoint L p)).Finite :=
  (regular L p).2.2.2

/-- Actual crossing pairs have different physical heights (F l.582–586). -/
theorem height_ne (L : FramedLink) (p : LinkPole L) {x y : Parameter L}
    (hne : x ≠ y) (hp : projectedPoint L p x = projectedPoint L p y) :
    height (point L p x) ≠ height (point L p y) :=
  fun hh => hne (injective_point L p (point_eq_of_plane_height_eq hp hh))

/-- A physical crossing is indexed once by putting the higher sheet first.
Both source points and their original component labels are retained
(F l.582–586, 1272–1283). -/
def Crossing (L : FramedLink) (p : LinkPole L) :=
  {q : Parameter L × Parameter L // q.1 ≠ q.2 ∧
    projectedPoint L p q.1 = projectedPoint L p q.2 ∧
    height (point L p q.2) < height (point L p q.1)}

/-- Only actual link crossings enter this finite type (F l.582–586). -/
instance (L : FramedLink) (p : LinkPole L) : Finite (Crossing L p) :=
  Set.Finite.to_subtype (s := {q : Parameter L × Parameter L |
    q.1 ≠ q.2 ∧ projectedPoint L p q.1 = projectedPoint L p q.2 ∧
      height (point L p q.2) < height (point L p q.1)})
    ((finite_orderedCrossings L p).subset (fun _ h => ⟨h.1, h.2.1⟩))

/-- The over sheet, with its original positive component parameter
(F l.582–586, 1272–1283). -/
def overSheet {L : FramedLink} {p : LinkPole L} (c : Crossing L p) : Parameter L := c.val.1

/-- The under sheet of the same actual crossing (F l.582–586). -/
def underSheet {L : FramedLink} {p : LinkPole L} (c : Crossing L p) : Parameter L := c.val.2

/-- Every crossing has two distinct source sheets (F l.582–586). -/
theorem over_ne_under {L : FramedLink} {p : LinkPole L} (c : Crossing L p) :
    overSheet c ≠ underSheet c := c.property.1

/-- Both labelled sheets project to the same physical point (F l.582–586). -/
theorem projected_over_eq_under {L : FramedLink} {p : LinkPole L} (c : Crossing L p) :
    projectedPoint L p (overSheet c) = projectedPoint L p (underSheet c) := c.property.2.1

/-- Physical height distinguishes the over sheet from the under sheet
(F l.582–586). -/
theorem height_under_lt_over {L : FramedLink} {p : LinkPole L} (c : Crossing L p) :
    height (point L p (underSheet c)) < height (point L p (overSheet c)) := c.property.2.2

/-- Enumerate actual crossing pairs without auxiliary crossings
(F l.582–586). -/
def crossingEnumeration (L : FramedLink) (p : LinkPole L) :
    Fin (Nat.card (Crossing L p)) ≃ Crossing L p := (Finite.equivFin (Crossing L p)).symm

/-- Every distinct pair with equal planar image is exactly one physical
crossing, in one of its two sheet orders (F l.582–586). -/
theorem exists_crossing (L : FramedLink) (p : LinkPole L) {x y : Parameter L}
    (hne : x ≠ y) (hp : projectedPoint L p x = projectedPoint L p y) :
    ∃ c : Crossing L p,
      (overSheet c = x ∧ underSheet c = y) ∨ (overSheet c = y ∧ underSheet c = x) := by
  rcases lt_or_gt_of_ne (height_ne L p hne hp) with hlt | hgt
  · exact ⟨⟨(y, x), hne.symm, hp.symm, hlt⟩, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨⟨(x, y), hne, hp, hgt⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- No third source sheet lies over a crossing of the actual projection
(F l.582–586). -/
theorem no_third_sheet (L : FramedLink) (p : LinkPole L) {x y z : Parameter L}
    (hxy : x ≠ y) (hy : projectedPoint L p y = projectedPoint L p x)
    (hz : projectedPoint L p z = projectedPoint L p x) : z = x ∨ z = y := by
  by_contra hne
  have ht : Injective ![x, y, z] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hn : ¬ ∀ j : Fin 3, projectedPoint L p (![x, y, z] j) = projectedPoint L p x :=
    (regular L p).2.2.1 (fun j => (![x, y, z] j).1) (fun j => (![x, y, z] j).2)
      (by simpa only [Sigma.eta] using ht)
  exact hn (by simp [Fin.forall_fin_succ, hy, hz])

/-- Each projected crossing is indexed exactly once, by its physical over
sheet. The finite enumeration has no duplicate crossings (F l.582–586). -/
theorem crossing_projection_injective (L : FramedLink) (p : LinkPole L) :
    Injective (fun c : Crossing L p => projectedPoint L p (overSheet c)) := by
  intro c d hproj
  have ho : overSheet d = overSheet c ∨ overSheet d = underSheet c :=
    no_third_sheet L p (over_ne_under c) (projected_over_eq_under c).symm hproj.symm
  have hu : underSheet d = overSheet c ∨ underSheet d = underSheet c :=
    no_third_sheet L p (over_ne_under c) (projected_over_eq_under c).symm
      ((projected_over_eq_under d).symm.trans hproj.symm)
  apply Subtype.ext
  have hh := And.intro (height_under_lt_over c) (height_under_lt_over d)
  grind [overSheet, underSheet, Prod.ext_iff]

end ExoticS4.Movie.SmoothSphericalCrossings
