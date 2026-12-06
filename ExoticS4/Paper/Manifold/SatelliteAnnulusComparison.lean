import ExoticS4.Paper.Characters.DetectionPrimes
import ExoticS4.Paper.Construction
import ExoticS4.Paper.Manifold.MarkedPantsWord
import ExoticS4.Paper.Manifold.SatelliteBandDisk
import TauCeti.Geometry.Manifold.Instances.Sphere

/-! # Comparing the satellite annulus with a bar factor

X 857–879, 1445–1455. The outer pants collar uses radius `2+s`, height `t`
and meridian parameter `θ`. On the torus side the longitude parameter is
`exp(t-1/2)`. The signed normal reverses across the join. The closed-cover
comparison below keeps the full annulus parametrization.
-/

open TauCeti Topology Set CategoryTheory Limits
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

/-- Change from pants collar parameters to satellite torus collar parameters
along the meridional annulus of (2.6), X 861–867. -/
def annulusTransition (q : Circle × ℝ × ℝ) : Circle × Circle × ℝ :=
  (q.1, Circle.exp (q.2.1 - 1 / 2), -q.2.2)

/-- Inverse on the longitude branch about the marked basepoint (X 861–867). -/
def annulusTransitionInv (q : Circle × Circle × ℝ) : Circle × ℝ × ℝ :=
  (q.1, Complex.arg (q.2.1 : ℂ) + 1 / 2, -q.2.2)

theorem annulusTransition_left {q : Circle × ℝ × ℝ} (h : |q.2.1 - 1 / 2| < Real.pi) :
    annulusTransitionInv (annulusTransition q) = q := by
  simp only [annulusTransitionInv, annulusTransition, Circle.arg_exp (abs_lt.mp h).1 (abs_lt.mp h).2.le,
    sub_add_cancel, neg_neg]

theorem annulusTransition_right (q : Circle × Circle × ℝ) :
    annulusTransition (annulusTransitionInv q) = q := by
  simp [annulusTransition, annulusTransitionInv, Circle.exp_arg]

/-- Smooth forward transition, including both ends of the compact height interval. -/
theorem annulusTransition_smooth :
    ContMDiff ((𝓡 1).prod ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
      ((𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ))) ∞ annulusTransition :=
  contMDiff_fst.prodMk ((contMDiff_circleExp.comp
    ((contMDiff_fst.comp contMDiff_snd).sub contMDiff_const)).prodMk
    (contMDiff_snd.comp contMDiff_snd).neg)

/-- The inverse is smooth on the branch containing the whole glued strip. -/
theorem annulusTransitionInv_smooth :
    ContMDiffOn ((𝓡 1).prod ((𝓡 1).prod 𝓘(ℝ, ℝ)))
      ((𝓡 1).prod ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) ∞ annulusTransitionInv
      {q | |Complex.arg (q.2.1 : ℂ)| < Real.pi} := fun q hq ↦
  (contMDiffAt_fst.prodMk ((((contMDiffAt_circle_arg hq).comp q
    (contMDiff_fst.comp contMDiff_snd).contMDiffAt).add contMDiffAt_const).prodMk
    (contMDiff_snd.comp contMDiff_snd).contMDiffAt.neg)).contMDiffWithinAt

variable (p : ℕ) (hp : Odd p)

/-- The zero-normal restriction gives the actual point of the compact pushout,
on the entire attaching strip of (2.6). -/
theorem annulusTransition_on_attachment (θ : Circle) (t : I) :
    fromPants p hp (outerCuff θ, t) =
      fromExterior p hp (knotBoundary p hp
        ((annulusTransition (θ, t.val, 0)).1, (annulusTransition (θ, t.val, 0)).2.1)) :=
  (bar_identify_iff p hp _ _).mpr ⟨(θ, t), rfl, rfl⟩


/-- Geometric data on a specified bar factor for comparing its compact part
with the satellite pushout (X 861–867). The common annulus is parametrized on
both sides, including its meridian and longitude directions. -/
structure AnnulusCover (H : CollaredGenusTwoEnd) where
  /-- The pants product of (2.6) mapped into the chosen compact factor. -/
  pants : C(Pants × I, H.closedPiece)
  /-- The satellite exterior with its surviving meridional annulus. -/
  exterior : C(Exterior p hp, H.closedPiece)
  pants_injective : Function.Injective pants
  exterior_injective : Function.Injective exterior
  covers : range pants ∪ range exterior = univ
  overlap : ∀ x y, pants x = exterior y ↔
    ∃ q : Circle × I, pantsAnnulus q = x ∧ meridionalAnnulus p hp q = y

namespace AnnulusCover

variable {p hp} {H : CollaredGenusTwoEnd} (A : AnnulusCover p hp H)

private theorem square : IsPushout (TopCat.ofHom pantsAnnulus)
    (TopCat.ofHom (meridionalAnnulus p hp)) (TopCat.ofHom A.pants) (TopCat.ofHom A.exterior) :=
  IsPushout.of_isClosedEmbedding_of_range_union_range
    (TopCat.ext fun q ↦ (A.overlap _ _).mpr ⟨q, rfl, rfl⟩)
    (A.pants.continuous.isClosedEmbedding A.pants_injective)
    (A.exterior.continuous.isClosedEmbedding A.exterior_injective)
    A.covers (fun x y ↦ (A.overlap x y).mp)

/-- The homeomorphism onto this factor's compact piece obtained by pasting
the two constituent maps, X (2.6). -/
def comparison : Bar p hp ≃ₜ H.closedPiece := TopCat.homeoOfIso A.square.isoPushout.symm

theorem comparison_pants (x : Pants × I) :
    A.comparison (fromPants p hp x) = A.pants x :=
  ConcreteCategory.congr_hom A.square.inl_isoPushout_inv x

theorem comparison_exterior (y : Exterior p hp) :
    A.comparison (fromExterior p hp y) = A.exterior y :=
  ConcreteCategory.congr_hom A.square.inr_isoPushout_inv y

/-- Read compact-bar loops using a single access path and the marked group
isomorphism of the chosen factor (X 864–879, 1476). -/
def reading {B : BarGroups} {i : Fin 3} (bar : MarkedBarSpace B i)
    (A : AnnulusCover p hp bar.space)
    (tail : Path bar.space.basepoint (A.comparison (fromMiddlePants p hp (outerCuff 1))).val) :
    PathGroup (Bar p hp) (fromMiddlePants p hp (outerCuff 1)) →* B.H i :=
  bar.groupEquiv.toMonoidHom.comp <| (PathGroup.conjPath tail).toMonoidHom.comp <|
    PathGroup.map ((ContinuousMap.subtypeVal _).comp A.comparison.toContinuousMap) _

/-- The two based self-circle checks determine the reading of *every* word in
the pants constituent (X 864–867, 1505–1512). This also applies to a third
vertex word chosen after an open condition has been specified. -/
theorem reading_pants {B : BarGroups} {i : Fin 3} (bar : MarkedBarSpace B i)
    (A : AnnulusCover p hp bar.space) (tail)
    (ha : reading bar A tail (PathGroup.map (fromMiddlePants p hp) _ innerMeridianOne) = B.selfA i)
    (hb : reading bar A tail (PathGroup.map (fromMiddlePants p hp) _ innerMeridianZero) = B.selfB i)
    (g : PathGroup Pants (outerCuff 1)) :
    reading bar A tail (PathGroup.map (fromMiddlePants p hp) _ g) =
      FreeGroup.lift ![B.selfA i, B.selfB i] (pantsPresentation g) :=
  let f := ((reading bar A tail).comp (PathGroup.map (fromMiddlePants p hp) _)).comp
    pantsPresentation.symm.toMonoidHom
  have e₀ := pantsPresentation.symm_apply_eq.mpr pantsPresentation_innerMeridians.1.symm
  have e₁ := pantsPresentation.symm_apply_eq.mpr pantsPresentation_innerMeridians.2.symm
  have he : f = FreeGroup.lift ![B.selfA i, B.selfB i] := FreeGroup.ext_hom _ _
    (Fin.forall_fin_two.mpr ⟨by simpa [f, e₀] using ha, by simpa [f, e₁] using hb⟩)
  by simpa [f] using DFunLike.congr_fun he (pantsPresentation g)

/-- After identifying the two self meridians, the based satellite meridian
automatically reads their product, for the same access path (X 864–867). -/
theorem reading_meridian {B : BarGroups} {i : Fin 3} (bar : MarkedBarSpace B i)
    (A : AnnulusCover p hp bar.space) (tail)
    (ha : reading bar A tail (PathGroup.map (fromMiddlePants p hp) _ innerMeridianOne) = B.selfA i)
    (hb : reading bar A tail (PathGroup.map (fromMiddlePants p hp) _ innerMeridianZero) = B.selfB i) :
    reading bar A tail (pathClass ((Circle.expLoop.map (barMeridian p hp).continuous).cast
      (outerCuff_eq_meridian p hp 1) (outerCuff_eq_meridian p hp 1))) =
        B.selfA i * B.selfB i :=
  (congrArg (reading bar A tail) (innerMeridians_eq_barMeridian p hp).symm).trans
    ((map_mul (reading bar A tail) _ _).trans (congrArg₂ (· * ·) ha hb))

section Detection

open Characters.DetectionPrimes

variable (S : KnotBarSphere bar03 bar12)
  (cover : AnnulusCover bar03 (show Odd bar03 from ⟨139523, rfl⟩) (S.placedBar 0).marked.space)

/-- The circle times the additional band block placed in the actual detector cut,
once the two constituent embeddings in bar 03 are given (X 652–656, 1445–1450). -/
def bandInCut : C(Circle × (I × I × BandDisk.Normal), S.X) :=
  let block := (ContinuousMap.subtypeVal _).comp <|
    cover.comparison.toContinuousMap.comp (BandDisk.thickening bar03 _)
  (S.placedBar 0).place.comp ((ContinuousMap.id Circle).prodMap block)

/-- The placed block is embedded and lies on the nonnegative side of this very cut.
This specializes to the ordered primes `(279047, 20173)`. -/
theorem bandInCut_spec : IsClosedEmbedding (bandInCut S cover) ∧
    ∀ q, 0 ≤ S.cutY.f (bandInCut S cover q) :=
  ⟨(bandInCut S cover).continuous.isClosedEmbedding (fun _ _ h ↦
    have he := (S.placedBar 0).place_embedding.injective h
    Prod.ext (congrArg (fun q : Circle × (S.placedBar 0).marked.space.carrier ↦ q.1) he)
      ((BandDisk.thickening_closed bar03 _).injective <| cover.comparison.injective <|
        Subtype.ext (congrArg (fun q : Circle × (S.placedBar 0).marked.space.carrier ↦ q.2) he))),
   fun q ↦ (S.placedBar 0).closedPiece_nonneg q.1 _ (cover.comparison
     (BandDisk.thickening bar03 _ q.2)).property⟩

end Detection
end AnnulusCover

end ExoticS4.KnotBar.Satellite.MarkedSatellite
