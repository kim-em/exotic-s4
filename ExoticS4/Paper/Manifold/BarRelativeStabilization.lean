module

public import ExoticS4.Paper.Manifold.BarHeegaard
public import ExoticS4.Paper.Manifold.BarSelfTransport
public import Mathlib.GroupTheory.FreeGroup.Basic

/-! # Smooth relative stabilization data

The local cancellation criterion is Scharlemann, §3.1, Lemma 3.1, pp.8–9.
The application is X 1502–1504 and 1513–1522. These definitions assert no
existence and contain no pants or satellite word prescription.
-/

@[expose] public section

open Set Metric Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

/-- Finitely many disjoint parametrized annular ribbons on a splitting
surface. The transverse parameter specifies their surface framings
(X 976–978, 1445–1455). -/
structure BarSurfaceRibbons {H : CollaredGenusTwoEnd} {g : ℕ}
    (S : BarHeegaardSurface H g) (r : ℕ) where
  /-- Smooth annular coordinates extending the closed ribbon. -/
  annulus : Fin r → OpenPartialHomeomorph (Circle × ℝ) S.carrier
  source_contains : ∀ a, (univ ×ˢ Icc (-1 : ℝ) 1) ⊆ (annulus a).source
  smooth : ∀ a, ContMDiffOn ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞
    (annulus a) (annulus a).source
  symm_smooth : ∀ a, ContMDiffOn 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
    (annulus a).symm (annulus a).target
  disjoint : Pairwise fun a b => Disjoint
    (annulus a '' (univ ×ˢ Icc (-1 : ℝ) 1))
    (annulus b '' (univ ×ˢ Icc (-1 : ℝ) 1))

/-- The actual framed ribbon in the three-manifold (X 976–978). -/
noncomputable def BarSurfaceRibbons.ribbon {H : CollaredGenusTwoEnd} {g r : ℕ}
    {S : BarHeegaardSurface H g} (R : BarSurfaceRibbons S r) (a : Fin r) : Set H.carrier :=
  (S.incl ∘ R.annulus a) '' (univ ×ˢ Icc (-1 : ℝ) 1)

/-- The positive inclusion, based at an actual point of the handlebody
(X 1513–1518). Its codomain is the collared end, which is the group used
by the marked bar, rather than an unrelated abstract free group. -/
noncomputable def BarHeegaardSplitting.positiveInclusion
    {H : CollaredGenusTwoEnd} {g : ℕ} (S : BarHeegaardSplitting H g)
    {v : H.carrier} (hv : v ∈ S.positive) :
    PathGroup S.positive ⟨v, hv⟩ →* PathGroup H.carrier v :=
  PathGroup.map ⟨Subtype.val, continuous_subtypeVal⟩ ⟨v, hv⟩

/-- An elementary stabilization in an interior coordinate ball. The old
splitting is the equatorial disk in that ball, the sides agree outside it,
and the new splitting has a cancelling pair of smooth compressing disks
whose boundaries meet transversely once. This is the local criterion of
Scharlemann, §3.1, Lemma 3.1, pp.8–9 (X 1502–1504).

The linear independence condition excludes a tangency at the unique
intersection of the two disk boundaries. Both complete disk systems of
the new splitting are part of `T`, separately from this cancelling pair. -/
structure BarElementaryStabilization {H : CollaredGenusTwoEnd} {g : ℕ}
    (S : BarHeegaardSplitting H g) (T : BarHeegaardSplitting H (g + 1)) where
  /-- Smooth coordinates on a neighborhood of the closed support ball. -/
  ball : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) H.carrier
  source_contains : closedBall 0 1 ⊆ ball.source
  smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ × ℝ) ∞ ball ball.source
  symm_smooth : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
    ball.symm ball.target
  interior_ball : ball '' closedBall 0 1 ⊆ interior H.closedPiece
  old_positive : S.positive ∩ (ball '' closedBall 0 1) =
    ball '' {p | p ∈ closedBall 0 1 ∧ p 2 ≤ 0}
  old_negative : S.negative ∩ (ball '' closedBall 0 1) =
    ball '' {p | p ∈ closedBall 0 1 ∧ 0 ≤ p 2}
  positive_outside : S.positive \ (ball '' closedBall 0 1) =
    T.positive \ (ball '' closedBall 0 1)
  negative_outside : S.negative \ (ball '' closedBall 0 1) =
    T.negative \ (ball '' closedBall 0 1)
  /-- The positive compressing disk in the local cancelling pair. -/
  positiveDisk : BarDiskSystem T.surface T.positive 1
  /-- The negative compressing disk in the local cancelling pair. -/
  negativeDisk : BarDiskSystem T.surface T.negative 1
  positive_disk_inside : positiveDisk.disk 0 '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆
    ball '' Metric.ball 0 1
  negative_disk_inside : negativeDisk.disk 0 '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆
    ball '' Metric.ball 0 1
  /-- The unique intersection of the two compressing-disk boundaries. -/
  crossing : H.carrier
  boundary_intersection :
    (positiveDisk.disk 0 '' (sphere (0 : ℂ) 1 ×ˢ {0})) ∩
      (negativeDisk.disk 0 '' (sphere (0 : ℂ) 1 ×ˢ {0})) = {crossing}
  /-- Angular parameter of the intersection on the positive disk boundary. -/
  positiveParameter : ℝ
  /-- Angular parameter of the intersection on the negative disk boundary. -/
  negativeParameter : ℝ
  positive_crossing : positiveDisk.disk 0 ((Circle.exp positiveParameter : ℂ), 0) = crossing
  negative_crossing : negativeDisk.disk 0 ((Circle.exp negativeParameter : ℂ), 0) = crossing
  transverse : LinearIndependent ℝ (fun i : Fin 2 => if i = 0 then
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ)
      (fun t : ℝ => positiveDisk.disk 0 ((Circle.exp t : ℂ), 0)) positiveParameter) 1
    else (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℝ)
      (fun t : ℝ => negativeDisk.disk 0 ((Circle.exp t : ℂ), 0)) negativeParameter) 1)

/-- `n` local stabilizations with the original based generator images and
framed ribbons retained (X 976–978, 1445–1455, 1502–1504, 1513–1522).
Equality of the parametrized ribbons on the closed transverse interval
preserves their cores and their surface framings, not just their sets. -/
structure BarRelativeStabilization {H : CollaredGenusTwoEnd} {g r : ℕ}
    (S : BarHeegaardSplitting H g) (v : H.carrier) (hv : v ∈ S.positive)
    (basis : FreeGroup (Fin g) ≃* PathGroup S.positive ⟨v, hv⟩)
    (R : BarSurfaceRibbons S.surface r) (n : ℕ) where
  /-- The successive actual splittings, including both complete disk systems. -/
  splitting : (k : Fin (n + 1)) → BarHeegaardSplitting H (g + k.val)
  initial : splitting 0 = S
  /-- The elementary local change between each consecutive pair. -/
  step : (k : Fin n) → BarElementaryStabilization (splitting k.castSucc) (splitting k.succ)
  avoids_point : ∀ k, v ∉ (step k).ball '' closedBall 0 1
  avoids_ribbons : ∀ k a, Disjoint ((step k).ball '' closedBall 0 1) (R.ribbon a)
  point_mem : v ∈ (splitting (Fin.last n)).positive
  /-- The final positive free basis, with old and new positions distinguished. -/
  extendedBasis : FreeGroup (Fin g ⊕ Fin n) ≃*
    PathGroup (splitting (Fin.last n)).positive ⟨v, point_mem⟩
  old_images : ∀ j, (splitting (Fin.last n)).positiveInclusion point_mem
    (extendedBasis (FreeGroup.of (.inl j))) = S.positiveInclusion hv (basis (FreeGroup.of j))
  new_images : ∀ j, (splitting (Fin.last n)).positiveInclusion point_mem
    (extendedBasis (FreeGroup.of (.inr j))) = 1
  positive_surjective : Function.Surjective ((splitting (Fin.last n)).positiveInclusion point_mem)
  /-- The same framed ribbons on the final surface. -/
  ribbons : BarSurfaceRibbons (splitting (Fin.last n)).surface r
  ribbons_preserved : ∀ a u t, t ∈ Icc (-1 : ℝ) 1 →
    (splitting (Fin.last n)).surface.incl (ribbons.annulus a (u, t)) =
      S.surface.incl (R.annulus a (u, t))

end ExoticS4.KnotBar
