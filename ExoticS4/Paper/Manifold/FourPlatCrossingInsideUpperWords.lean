import ExoticS4.Paper.Manifold.FourPlatCrossingAnnularSemicircleWords
import ExoticS4.Paper.Manifold.FourPlatCrossingInsideUntwist

/-!
# The two inside meridian words in the upper round half

The outer whisker is fixed by angular untwisting. The inner whisker acquires two negative
circuits at the inner boundary of the annulus, which conjugate its positive meridian.
See X, lines 947–955 and 1034–1039.
-/

open TauCeti Set Topology Complex
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

private theorem insertedTurns_class {X : Type*} [TopologicalSpace X] {a b : X}
    (γ : Path a b) (s t : I) (turn : Path (γ t) (γ t)) :
    Path.Homotopic.Quotient.mk
        (((γ.subpath 0 s).trans (((γ.subpath s t).trans (turn.symm.trans turn.symm)).trans
          (γ.subpath t 1))).cast γ.source.symm γ.target.symm) =
      Path.Homotopic.Quotient.mk ((γ.subpath 0 t).cast γ.source.symm rfl) ▷
        (Path.Homotopic.Quotient.mk turn).symm ▷ (Path.Homotopic.Quotient.mk turn).symm ▷
        Path.Homotopic.Quotient.mk ((γ.subpath t 1).cast rfl γ.target.symm) := by
  rw [Path.cast_trans _ _ _ rfl, Path.cast_trans _ _ _ rfl, Path.cast_trans _ _ _ rfl]
  have h := (Path.Homotopic.subpath_trans_subpath γ 0 s t).pathCast γ.source.symm rfl
  rw [Path.cast_trans _ _ _ rfl] at h
  have he := Path.Homotopic.Quotient.eq.mpr h
  rw [Path.Homotopic.Quotient.mk_trans] at he
  rw [← he]
  simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

private theorem splitWhisker_class {X : Type*} [TopologicalSpace X] {a b : X}
    (γ : Path a b) (t : I) :
    Path.Homotopic.Quotient.mk ((γ.subpath 0 t).cast γ.source.symm rfl) ▷
      Path.Homotopic.Quotient.mk ((γ.subpath t 1).cast rfl γ.target.symm) =
      Path.Homotopic.Quotient.mk γ := by
  have h := (Path.Homotopic.subpath_trans_subpath γ 0 t 1).pathCast γ.source.symm γ.target.symm
  rw [Path.cast_trans _ _ _ rfl, Path.subpath_zero_one] at h
  exact Path.Homotopic.Quotient.eq.mpr h

private theorem cast_trans_right {X : Type*} [TopologicalSpace X] {a b c c' : X}
    (p : Arrow a b) (q : Arrow b c) (e : c' = c) :
    (p ▷ q).cast rfl e = p ▷ q.cast rfl e := by
  subst c'
  simp

private theorem twoNegativeTurns_conj {X : Type*} [TopologicalSpace X] {a b c : X}
    (p : Arrow a b) (r : Arrow b c) (u : Arrow b b) (m : Arrow c c) :
    let twisted := p ▷ u.symm ▷ u.symm ▷ r
    let plain := p ▷ r
    let U := toLoop (p ▷ u ▷ p.symm)
    toLoop (twisted ▷ m ▷ twisted.symm) =
      U⁻¹ * U⁻¹ * toLoop (plain ▷ m ▷ plain.symm) * U * U := by
  dsimp only
  apply toPathClass_injective
  simp [Path.Homotopic.Quotient.trans_assoc]

namespace InsideMeridianWhisker

variable {h : Height} (hh : cutoff ≤ directed true h.val)

/-- Given a small positive meridian of the outer negative puncture at or above the upper
cutoff and an inside whisker lying at or beyond the outer annulus boundary, the native
based meridian has word `g₀⁻¹` (X, lines 947–955 and 1034–1039). -/
theorem basedNativeRoundMeridian_upper_outer_word (W : InsideMeridianWhisker h 0)
    (l : Arrow (roundStar true).center (insideRoundMark true h hh))
    (hsmall : W.meridianBall.radius < min (inner h) (outer h - inner h))
    (hrad : ∀ t, h.val / 2 + 7 / 16 ≤ normSq (W.whisker t).val) :
    W.basedNativeRoundMeridian true hh l = ((roundStar true).stableLetter () 0)⁻¹ := by
  have he := W.untwisted_outer hrad
  rw [W.basedNativeRoundMeridian_eq_of_whisker true hh l
    (by rw [he])]
  exact W.meridianBall.basedRoundMeridian_upper hh _ hsmall

/-- Given a small positive inner meridian at or above the upper cutoff and both annulus
crossings of its inside whisker, the native whisker conjugates the positive meridian `g₀`
by two negative turns of `g₀ * g₁⁻¹` (X, lines 947–955 and 1034–1039). -/
theorem basedNativeRoundMeridian_upper_inner_word (W : InsideMeridianWhisker h 1)
    (l : Arrow (roundStar true).center (insideRoundMark true h hh))
    (hsmall : W.meridianBall.radius < min (inner h) (outer h - inner h))
    (s t : I) (hs : normSq (W.whisker s).val = h.val / 2 + 7 / 16)
    (ht : normSq (W.whisker t).val = h.val / 2 + 3 / 8) :
    let u := (roundStar true).stableLetter () 0 * ((roundStar true).stableLetter () 1)⁻¹
    W.basedNativeRoundMeridian true hh l =
      u⁻¹ * u⁻¹ * (roundStar true).stableLetter () 0 * u * u := by
  let f := roundSliceLevel true h hh
  let γ := W.whisker
  let turn := innerCircuitAt h (γ t) ht
  let pre := Path.Homotopic.Quotient.mk ((γ.subpath 0 t).cast γ.source.symm rfl)
  let post := Path.Homotopic.Quotient.mk ((γ.subpath t 1).cast rfl γ.target.symm)
  let w := W.positiveWhisker true hh
  let endpoint : roundCover true true :=
    ⟨f (γ t), roundSliceLevel_mem_cover_of_weak_sign true true h hh (γ t) (W.im_nonneg t)⟩
  let k : Arrow (roundStar true).center endpoint :=
    l ▷ Path.Homotopic.Quotient.mk ((w.subpath 0 t).cast w.source.symm rfl)
  let a : Arrow (roundHalfMark true 2) (f (insideSliceMark h)) :=
    l.map (into (roundCover true true))
  let p : Arrow (roundHalfMark true 2) (f (γ t)) := k.map (into (roundCover true true))
  let μ := W.meridianBall.roundMeridian true hh
  let r : Arrow (f (γ t)) (W.meridianBall.roundMeridianBase true hh).val :=
    (post.map f).cast rfl μ.source
  let u : Arrow (f (γ t)) (f (γ t)) := (Path.Homotopic.Quotient.mk turn).map f
  let m := Path.Homotopic.Quotient.mk (μ.cast μ.source μ.source)
  have hp : a ▷ pre.map f = p := by
    dsimp only [p, k]
    erw [map_trans]
    rfl
  have hplain : (l ▷ Path.Homotopic.Quotient.mk w).map (into (roundCover true true)) = p ▷ r := by
    erw [map_trans]
    have hw : (Path.Homotopic.Quotient.mk w).map (into (roundCover true true)) =
        ((Path.Homotopic.Quotient.mk γ).map f).cast rfl μ.source := by
      erw [← Path.Homotopic.Quotient.mk_map, W.positiveWhisker_map]
      rfl
    change a ▷ (Path.Homotopic.Quotient.mk w).map (into (roundCover true true)) = p ▷ r
    erw [hw, ← splitWhisker_class γ t, map_trans, cast_trans_right,
      ← Path.Homotopic.Quotient.trans_assoc, hp]
    rfl
  have htwisted : a ▷
      Path.Homotopic.Quotient.mk ((W.untwisted.map f.continuous).cast rfl μ.source) =
      p ▷ u.symm ▷ u.symm ▷ r := by
    have H := Path.Homotopic.Quotient.eq.mpr
      (W.untwisted_inward s t (W.outer_time_lt_inner_time hs ht).le hs ht)
    rw [insertedTurns_class γ s t turn] at H
    erw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map, H]
    simp only [map_trans, map_rev, cast_trans_right, ← Path.Homotopic.Quotient.trans_assoc]
    rw [hp]
    rfl
  have hu : toLoop (p ▷ u ▷ p.symm) =
      (roundStar true).stableLetter () 0 * ((roundStar true).stableLetter () 1)⁻¹ :=
    innerCircuitAt_true_positive_word h hh (γ t) ht (W.im_nonneg t) k
  have hm : toLoop ((p ▷ r) ▷ m ▷ (p ▷ r).symm) = (roundStar true).stableLetter () 0 := by
    rw [← hplain]
    exact W.meridianBall.basedRoundMeridian_upper hh _ hsmall
  change toLoop ((a ▷ Path.Homotopic.Quotient.mk ((W.untwisted.map f.continuous).cast
    rfl μ.source)) ▷ m ▷ (a ▷ Path.Homotopic.Quotient.mk ((W.untwisted.map f.continuous).cast
    rfl μ.source)).symm) = _
  rw [htwisted]
  have hconj := twoNegativeTurns_conj p r u m
  dsimp only at hconj
  erw [hu, hm] at hconj
  exact hconj

end InsideMeridianWhisker

/-- Given a height at or above the upper cutoff, the two small positive physical meridians
have the stated words with a common basing from the original inside mark and whiskers in
the upper half of the crossing disk
(X, lines 947–955 and 1034–1039). -/
theorem exists_insideCutoffUpperMeridianWords (h : Height) (hh : cutoff ≤ directed true h.val) :
    ∃ (W₀ : InsideMeridianWhisker h 0) (W₁ : InsideMeridianWhisker h 1),
      W₀.IsSmallAndInUpperDisk ∧ W₁.IsSmallAndInUpperDisk ∧
      ∀ l : Arrow (roundStar true).center (insideRoundMark true h hh),
      let u := (roundStar true).stableLetter () 0 * ((roundStar true).stableLetter () 1)⁻¹
      W₀.basedNativeRoundMeridian true hh l = ((roundStar true).stableLetter () 0)⁻¹ ∧
        W₁.basedNativeRoundMeridian true hh l =
          u⁻¹ * u⁻¹ * (roundStar true).stableLetter () 0 * u * u := by
  obtain ⟨W₀, W₁, h₀, h₁, hUpper₀, hUpper₁⟩ := exists_insideCommonMeridianWhiskers h
  obtain ⟨s, hs, _⟩ := h₁ (h.val / 2 + 7 / 16) ⟨by linarith, le_rfl⟩
  obtain ⟨t, ht, _⟩ := h₁ (h.val / 2 + 3 / 8) ⟨le_rfl, by linarith⟩
  exact ⟨W₀, W₁, hUpper₀, hUpper₁, fun l => ⟨W₀.basedNativeRoundMeridian_upper_outer_word hh l
    hUpper₀.1 (fun a => (h₀ a).le),
    W₁.basedNativeRoundMeridian_upper_inner_word hh l hUpper₁.1 s t hs.2.2 ht.2.2⟩⟩

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
