import ExoticS4.Paper.Manifold.FourPlatCrossingInsideUntwist
import ExoticS4.Paper.Manifold.FourPlatCrossingInnerCircuit

/-!
# The inside meridians in the lower round half

Both original inside whiskers give the unrotated lower classes. The two negative
circuits inserted into the inward whisker are null below the crossing
(X, lines 947–955 and 1034–1039).
-/

open TauCeti Set Topology Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private theorem map_cast_path {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x y x' y' : X} (p : Path x y) (f : C(X, Y)) (hx : x' = x) (hy : y' = y) :
    (p.cast hx hy).map f.continuous =
      (p.map f.continuous).cast (congrArg f hx) (congrArg f hy) := by
  subst x' y'
  rfl

/-- Given the outer and inner annulus crossings of an inward whisker at a lower cutoff height,
the untwisted whisker represents the original path class in the lower round half because both
inserted circuits contract (X, lines 947–955 and 1034–1039). -/
theorem InsideMeridianWhisker.untwisted_inward_lower_homotopic {h : Height} {i : Fin 4}
    (W : InsideMeridianWhisker h i) (hh : cutoff ≤ directed false h.val) {s t : I}
    (hs : normSq (W.whisker s).val = h.val / 2 + 7 / 16)
    (ht : normSq (W.whisker t).val = h.val / 2 + 3 / 8) :
    (W.untwisted.map (roundSliceLevel false h hh).continuous).Homotopic
      (W.whisker.map (roundSliceLevel false h hh).continuous) := by
  let γ := W.whisker
  let f := roundSliceLevel false h hh
  let a := γ.subpath 0 s
  let b := γ.subpath s t
  let c := γ.subpath t 1
  let q := innerCircuitAt h (γ t) ht
  let plain := a.trans (b.trans c)
  let twisted := a.trans ((b.trans (q.symm.trans q.symm)).trans c)
  have he : Path.Homotopic.Quotient.mk (q.map f.continuous).symm = .refl (f (γ t)) :=
    Path.Homotopic.Quotient.eq.mpr (innerCircuitAt_false_homotopic h hh _ _).symm₂
  have hdelete : (twisted.map f.continuous).Homotopic (plain.map f.continuous) := by
    apply Path.Homotopic.Quotient.eq.mp
    simp only [twisted, plain, Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
      he, Path.Homotopic.Quotient.trans_refl]
  have hsplit : plain.Homotopic (γ.subpath 0 1) := by
    apply Path.Homotopic.Quotient.eq.mp
    simp only [plain, a, b, c, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.mk_subpath_trans_mk_subpath]
  have hcomp := (hdelete.trans (hsplit.map f)).pathCast
    (congrArg f γ.source.symm) (congrArg f γ.target.symm)
  rw [← map_cast_path twisted f γ.source.symm γ.target.symm,
    ← map_cast_path (γ.subpath 0 1) f γ.source.symm γ.target.symm,
    Path.subpath_zero_one] at hcomp
  exact ((W.untwisted_inward s t (W.outer_time_lt_inner_time hs ht).le hs ht).map f).trans hcomp

/-- Given a height at or beyond the lower cutoff, the small positive physical meridians of the
negative outer and inner punctures give respectively `g₀` and `g₁⁻¹`, using whiskers from the
common original inside mark in the upper half of the crossing disk
(X, lines 947–955 and 1034–1039). -/
theorem exists_insideLowerMeridianWords (h : Height) (hh : cutoff ≤ directed false h.val) :
    ∃ (W₀ : InsideMeridianWhisker h 0) (W₁ : InsideMeridianWhisker h 1),
      W₀.IsSmallAndInUpperDisk ∧ W₁.IsSmallAndInUpperDisk ∧
      ∀ l : Arrow (roundStar false).center (insideRoundMark false h hh),
        W₀.basedNativeRoundMeridian false hh l = (roundStar false).stableLetter () 0 ∧
        W₁.basedNativeRoundMeridian false hh l = ((roundStar false).stableLetter () 1)⁻¹ := by
  obtain ⟨W₀, W₁, h₀, h₁, hUpper₀, hUpper₁⟩ := exists_insideCommonMeridianWhiskers h
  obtain ⟨s, ⟨_, _, hs⟩, _⟩ := h₁ (h.val / 2 + 7 / 16) ⟨by linarith, le_rfl⟩
  obtain ⟨t, ⟨_, _, ht⟩, _⟩ := h₁ (h.val / 2 + 3 / 8) ⟨le_rfl, by linarith⟩
  refine ⟨W₀, W₁, hUpper₀, hUpper₁, fun l => ⟨?_, ?_⟩⟩
  · have H := W₀.untwisted_outer (fun u => (h₀ u).le)
    rw [W₀.basedNativeRoundMeridian_eq_of_whisker false hh l (by rw [H])]
    exact W₀.meridianBall.basedRoundMeridian_lower hh _ hUpper₀.1
  · rw [W₁.basedNativeRoundMeridian_eq_of_whisker false hh l
      (W₁.untwisted_inward_lower_homotopic hh hs ht)]
    exact W₁.meridianBall.basedRoundMeridian_lower hh _ hUpper₁.1

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
