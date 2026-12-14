import ExoticS4.Paper.Manifold.SatelliteDisjointSupportedHomeomorph
import ExoticS4.Paper.Manifold.SatellitePositiveBoundaryComparison

/-!
# Positive satellite boundary comparisons with disjoint supports

Finitely many source homeomorphisms supported in disjoint sets give one
comparison with the same three cuff parameters (X, lines 652–656 and 864–883).
-/

open Set TauCeti

namespace ExoticS4.KnotBar.Satellite

open MarkedSatellite CornerRounding

variable {p : ℕ} {hp : Odd p}
  {D : PreferredSmoothCuff p hp} {ι : Type*} [Finite ι]
  {U S : ι → Set positiveSatelliteBoundaryMarking.carrier}

/-- Given a positive satellite boundary comparison `C` and finitely many cuff-fixing source
homeomorphisms `e i` fixing the complements of subsets `S i ⊆ U i` of pairwise disjoint sets
`U i`, there exists a positive boundary comparison `K` with the same cuff parameters that agrees
with `(e i).trans C.homeomorph` on each `U i` and with `C.homeomorph` off `⋃ i, S i`
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_disjointSupportedPositiveBoundaryComparison
    (C : PositiveSatelliteBoundaryComparison p hp D)
    (e : ι → positiveSatelliteBoundaryMarking.carrier ≃ₜ positiveSatelliteBoundaryMarking.carrier)
    (hdisj : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hsub : ∀ i, S i ⊆ U i) (hfix : ∀ i, EqOn (e i) id (S i)ᶜ)
    (hcuff : ∀ i j w, e i (positiveSatelliteBoundaryMarking.cuff j w) =
      positiveSatelliteBoundaryMarking.cuff j w) :
    ∃ K : PositiveSatelliteBoundaryComparison p hp D,
      (∀ i, EqOn K.homeomorph ((e i).trans C.homeomorph) (U i)) ∧
      EqOn K.homeomorph C.homeomorph (⋃ i, S i)ᶜ := by
  obtain ⟨a, ha, hafix⟩ := exists_disjointSupportedHomeomorph e hdisj hsub hfix
  have hmark (j : Fin 3) (w : Circle) :
      a (positiveSatelliteBoundaryMarking.cuff j w) =
        positiveSatelliteBoundaryMarking.cuff j w := by
    by_cases h : positiveSatelliteBoundaryMarking.cuff j w ∈ ⋃ i, S i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact (ha i (hsub i hi)).trans (hcuff i j w)
    · exact hafix h
  refine ⟨⟨a.trans C.homeomorph, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro w
    simpa only [Homeomorph.trans_apply, hmark] using C.selfZero w
  · intro w
    simpa only [Homeomorph.trans_apply, hmark] using C.selfOne w
  · intro w
    simpa only [Homeomorph.trans_apply, hmark] using C.external w
  · exact fun i _ hx ↦ congrArg C.homeomorph (ha i hx)
  · exact fun _ hx ↦ congrArg C.homeomorph (hafix hx)

end ExoticS4.KnotBar.Satellite
