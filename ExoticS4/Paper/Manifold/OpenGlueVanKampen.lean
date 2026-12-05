/-
Groupoid van Kampen for the open manifold attachments of paper X, Section 2.
-/
module

public import ExoticS4.Paper.Manifold.OpenGlue
public import TauCeti.AlgebraicTopology.FundamentalGroupoid.Pushout

/-!
# Fundamental groupoids of open attachments

Paper X l.718–732 uses groupoid van Kampen for the graph of spaces formed by attaching the
bars to `O`. Every manifold attachment in this model uses `OpenGlue`. Its two open images
cover the glued space, and their intersection is the image of the attaching source.

We apply both forms of Tau Ceti's two-set theorem to this actual cover. The marked-basepoint
version retains the requirement that the markings meet every path component of both pieces
and their intersection. No connectedness of an attaching region is assumed. Instantiating
this with geometric bars still requires their attaching maps and the component markings;
the theorem alone is not a marked presentation of the exterior group.
-/

@[expose] public section

open Set CategoryTheory Limits

namespace ExoticS4.OpenGlue

universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  (e : OpenPartialHomeomorph M N)

/-- The left piece, as its actual image in the glued space. -/
abbrev leftImage : Set (OpenGlue e) := range (inl e)

/-- The right piece, as its actual image in the glued space. -/
abbrev rightImage : Set (OpenGlue e) := range (inr e)

/-- The two pieces give an open cover, including for disconnected attaching regions. -/
theorem interior_images_cover :
    interior (leftImage e) ∪ interior (rightImage e) = univ := by
  simpa only [(isOpenEmbedding_inl (e := e)).isOpen_range.interior_eq,
    (isOpenEmbedding_inr (e := e)).isOpen_range.interior_eq] using
      range_inl_union_range_inr (e := e)

/-- Unconditional groupoid van Kampen for an open attachment. The overlap is
`inl e '' e.source` by `range_inl_inter_range_inr` (paper X l.718–732). -/
theorem isPushout_fundamentalGroupoid :
    IsPushout (C := Grpd.{u, u})
      (Z := Grpd.of (FundamentalGroupoid ↥(leftImage e ∩ rightImage e)))
      (X := Grpd.of (FundamentalGroupoid (leftImage e)))
      (Y := Grpd.of (FundamentalGroupoid (rightImage e)))
      (P := Grpd.of (FundamentalGroupoid (OpenGlue e)))
      (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_left))
      (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_right))
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal (leftImage e)))
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal (rightImage e))) := by
  exact TauCeti.isPushout_fundamentalGroupoid (interior_images_cover e)

/-- Groupoid van Kampen on a chosen set of markings. The three hypotheses state exactly
which path components the markings must meet (paper X l.718–732). In particular, disconnected
attaching regions require markings in every component; no single-basepoint reduction is made. -/
theorem isPushout_fundamentalGroupoidOn (S : Set (OpenGlue e))
    (hSL : ∀ x ∈ leftImage e, ∃ y ∈ S, JoinedIn (leftImage e) x y)
    (hSR : ∀ x ∈ rightImage e, ∃ y ∈ S, JoinedIn (rightImage e) x y)
    (hSLR : ∀ x ∈ leftImage e ∩ rightImage e,
      ∃ y ∈ S, JoinedIn (leftImage e ∩ rightImage e) x y) :
    IsPushout (C := Grpd.{u, u})
      (Z := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' S : Set ↥(leftImage e ∩ rightImage e))))
      (X := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' S : Set (leftImage e))))
      (Y := Grpd.of (TauCeti.FundamentalGroupoidOn
        (Subtype.val ⁻¹' S : Set (rightImage e))))
      (P := Grpd.of (TauCeti.FundamentalGroupoidOn S))
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.inclusion inter_subset_left) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.inclusion inter_subset_right) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.subtypeVal (leftImage e)) fun _ h ↦ h)
      (TauCeti.FundamentalGroupoidOn.map
        (ContinuousMap.subtypeVal (rightImage e)) fun _ h ↦ h) := by
  exact TauCeti.isPushout_fundamentalGroupoidOn hSL hSR hSLR (interior_images_cover e)

end ExoticS4.OpenGlue
