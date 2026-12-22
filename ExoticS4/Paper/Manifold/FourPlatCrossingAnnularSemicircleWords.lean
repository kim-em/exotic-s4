import ExoticS4.Paper.Manifold.FourPlatCrossingAnnularTransport

/-!
# Upper inner boundary circuits on the two transverse semicircles

The positive inner boundary circuit has a constant word when based along a whisker in a fixed
transverse piece of the upper round half. The two words use opposite orders of the letters.
-/

open TauCeti Set Topology Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

set_option backward.isDefEq.respectTransparency false in
private theorem basedCircuit_eq_of_transport {X : Type*} [TopologicalSpace X]
    {U : Set X} {u a b : U} (l : Arrow u b)
    (p : Path a.val b.val) (hp : ∀ t, p t ∈ U)
    (A : Path a.val a.val) (B : Path b.val b.val)
    (h : (A.trans p).Homotopic (p.trans B)) :
    ∃ k : Arrow u a,
      l.map (into U) ▷ Path.Homotopic.Quotient.mk B ▷ (l.map (into U)).symm =
      k.map (into U) ▷ Path.Homotopic.Quotient.mk A ▷ (k.map (into U)).symm := by
  let d : Arrow a b := Path.Homotopic.Quotient.mk (restrictPath p U hp)
  have hd : d.map (into U) = Path.Homotopic.Quotient.mk p := by
    rw [← Path.Homotopic.Quotient.mk_map]
    rfl
  have he := Path.Homotopic.Quotient.eq.mpr h
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, ← hd] at he
  refine ⟨l ▷ d.symm, ?_⟩
  have hb : Path.Homotopic.Quotient.mk B =
      (d.map (into U)).symm ▷ Path.Homotopic.Quotient.mk A ▷ d.map (into U) := by
    simpa [Path.Homotopic.Quotient.trans_assoc] using
      (congrArg (fun k : Arrow a.val b.val ↦ (d.map (into U)).symm ▷ k) he).symm
  rw [hb]
  simp [map_trans, map_rev, Path.Homotopic.Quotient.trans_assoc]

private theorem annularPositive_sign (h : Height) :
    0 ≤ (sliceAnnularPoint h (1, 1)).val.im := by
  change 0 ≤ (((Real.sqrt (sliceAnnulusRadiusSq h 1) : ℝ) : ℂ) * Complex.I *
    ((1 : Circle) : ℂ)).im
  simp [Complex.mul_im]

private theorem annularPositive_circuit (h : Height) (hh : cutoff ≤ directed true h.val) :
    (innerCircuitAt h (sliceAnnularPoint h (1, 1)) (sliceAnnularPoint_one_normSq h 1)).map
      (roundSliceLevel true h hh).continuous = roundAnnularCircle true h hh := by
  apply Path.ext
  funext t
  change roundSliceLevel true h hh _ = roundSliceLevel true h hh (sliceAnnularPoint h (1, _))
  congr 1
  apply Subtype.ext
  change (((Real.sqrt (sliceAnnulusRadiusSq h 1) : ℝ) : ℂ) * Complex.I *
    ((1 : Circle) : ℂ)) * (Circle.expLoop t : ℂ) =
    ((Real.sqrt (sliceAnnulusRadiusSq h 1) : ℝ) : ℂ) * Complex.I * (Circle.expLoop t : ℂ)
  simp

/-- The positive inner boundary circuit at any point of the closed positive transverse
semicircle represents `g₀ * g₁⁻¹` with any basing in the positive transverse piece
(paper X, lines 947–955 and 1034–1039). -/
theorem innerCircuitAt_true_positive_word (h : Height) (hh : cutoff ≤ directed true h.val)
    (q : Slice h) (hq : normSq q.val = h.val / 2 + 3 / 8) (hs : 0 ≤ q.val.im)
    (l : Arrow (roundStar true).center
      (⟨roundSliceLevel true h hh q,
        roundSliceLevel_mem_cover_of_weak_sign true true h hh q hs⟩ : roundCover true true)) :
    toLoop (l.map (into (roundCover true true)) ▷
      Path.Homotopic.Quotient.mk
        ((innerCircuitAt h q hq).map (roundSliceLevel true h hh).continuous) ▷
      (l.map (into (roundCover true true))).symm) =
      (roundStar true).stableLetter () 0 * ((roundStar true).stableLetter () 1)⁻¹ := by
  obtain ⟨p, _, hp, htransport⟩ := exists_innerCircuitAt_semicircle_transport true true h hh
    (sliceAnnularPoint h (1, 1)) q (sliceAnnularPoint_one_normSq h 1) hq (annularPositive_sign h) hs
  obtain ⟨k, hk⟩ := basedCircuit_eq_of_transport (U := roundCover true true)
    (a := roundAnnularBase true h hh) l (p.map (roundSliceLevel true h hh).continuous) hp
    _ _ htransport
  rw [annularPositive_circuit h hh] at hk
  exact (congrArg toLoop hk).trans (roundAnnularTurn_word true h hh k)

/-- The positive inner boundary circuit at any point of the closed negative transverse
semicircle represents `g₁⁻¹ * g₀` with any basing in the negative transverse piece preceded
by the preferred connector (paper X, lines 947–955 and 1034–1039). -/
theorem innerCircuitAt_true_negative_word (h : Height) (hh : cutoff ≤ directed true h.val)
    (q : Slice h) (hq : normSq q.val = h.val / 2 + 3 / 8) (hs : q.val.im ≤ 0)
    (l : Arrow ((roundStar true).sideBasepoint ())
      (⟨roundSliceLevel true h hh q, roundSliceLevel_mem_cover_of_weak_sign true false h hh q
        (neg_nonneg.mpr hs)⟩ : roundCover true false)) :
    let a := (roundStar true).connectingPath () (roundStar true).preferred ▷
      l.map (into (roundCover true false))
    toLoop (a ▷
      Path.Homotopic.Quotient.mk
        ((innerCircuitAt h q hq).map (roundSliceLevel true h hh).continuous) ▷
      a.symm) =
      ((roundStar true).stableLetter () 1)⁻¹ * (roundStar true).stableLetter () 0 := by
  have hr : 0 ≤ directed false (annularRightSlice h).val.im := by
    simp [annularRightSlice_re, directed]
  obtain ⟨p, _, hp, htransport⟩ := exists_innerCircuitAt_semicircle_transport true false h hh
    (annularRightSlice h) q (annularRightSlice_normSq h) hq hr (neg_nonneg.mpr hs)
  dsimp only
  rw [roundStar_connectingPath_preferred]
  erw [Path.Homotopic.Quotient.refl_trans]
  obtain ⟨k, hk⟩ := basedCircuit_eq_of_transport (U := roundCover true false)
    (a := roundAnnularRightBase h hh) l (p.map (roundSliceLevel true h hh).continuous)
    hp _ _ htransport
  exact (congrArg toLoop hk).trans (innerCircuitAt_true_right_word h hh k)

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
