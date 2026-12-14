import ExoticS4.Paper.Manifold.SatelliteDisjointRegularOuterRimSupports
import ExoticS4.Paper.Manifold.SatelliteBoundaryComparisonGerm
import ExoticS4.Paper.Manifold.SatelliteDisjointSupportedHomeomorph

/-!
# Assembly of supported boundary comparisons on the four regular outer rim patches

Given four supported corrections to a boundary comparison with the rescaled
cuff parametrizations, disjointness of the regular outer rim patches gives a
single boundary comparison that preserves the three cuff maps pointwise
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open CornerRounding DrilledTube StandardMarking

variable {p : ℕ} {hp : Odd p}

private abbrev IntrinsicBoundary := ↥((𝓡∂ 3).boundary (Bar p hp))
private abbrev BoundaryComparison (p : ℕ) (hp : Odd p) :=
  MarkedSurface ≃ₜ IntrinsicBoundary (p := p) (hp := hp)

open private isOpen_regularOuterRimPatch from
  ExoticS4.Paper.Manifold.SatelliteDisjointRegularOuterRimSupports

/-- Suppose each supplied comparison agrees with `B` away from the preimage
under `B` of a compact set in its regular outer rim patch. If the four patches
are pairwise disjoint and the compact sets avoid all three cuff images under
`B`, the assembled comparison has the same pointwise cuff parametrizations
as `B`. It agrees with the respective comparison on the preimage under `B`
of each patch and has its germ over that patch. Off the union of the compact
sets it agrees with `B` and has its germ there
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_fourRegularRimCorrections (n : ℤ) (s : I) (ε r : ℝ)
    (B : BoundaryComparison p hp)
    (hB : ∀ (j : Fin 3) (w : Circle), physicalBar p hp (B (markedCuff j w)).val =
      (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val)
    (Bᵢ : Bool × Bool → BoundaryComparison p hp)
    (K : Bool × Bool → Set (IntrinsicBoundary (p := p) (hp := hp)))
    (hdisj : Pairwise fun i j ↦ Disjoint
      (regularOuterRimPatch p hp i ε r) (regularOuterRimPatch p hp j ε r))
    (hK : ∀ i, IsCompact (K i)) (hsub : ∀ i, K i ⊆ regularOuterRimPatch p hp i ε r)
    (hfix : ∀ i, EqOn (Bᵢ i) B (B ⁻¹' K i)ᶜ)
    (hcuff : ∀ i j w, B (markedCuff j w) ∉ K i) :
    ∃ B' : BoundaryComparison p hp,
      (∀ (j : Fin 3) (w : Circle), physicalBar p hp (B' (markedCuff j w)).val =
        (threeCuffs p hp n s j (modelCuffPhase p hp n j w)).val) ∧
      (∀ i, EqOn B' (Bᵢ i) (B ⁻¹' regularOuterRimPatch p hp i ε r)) ∧
      EqOn B' B (B ⁻¹' ⋃ i, K i)ᶜ ∧
      (∀ i y, y ∈ regularOuterRimPatch p hp i ε r → BoundaryComparisonGermEq B' (Bᵢ i) y) ∧
      (∀ y ∉ ⋃ i, K i, BoundaryComparisonGermEq B' B y) := by
  let e (i : Bool × Bool) := B.symm.trans (Bᵢ i)
  have he (i) : EqOn (e i) id (K i)ᶜ := by
    intro y hy
    change Bᵢ i (B.symm y) = y
    have hy' : B.symm y ∉ B ⁻¹' K i := by
      change B (B.symm y) ∉ K i
      rwa [B.apply_symm_apply]
    rw [hfix i hy', B.apply_symm_apply]
  obtain ⟨a, ha, hafix⟩ := exists_disjointSupportedHomeomorph e hdisj hsub he
  let B' := B.trans a
  have hpatch (i) : EqOn B' (Bᵢ i) (B ⁻¹' regularOuterRimPatch p hp i ε r) := by
    intro x hx
    change a (B x) = Bᵢ i x
    rw [ha i hx]
    change Bᵢ i (B.symm (B x)) = Bᵢ i x
    rw [B.symm_apply_apply]
  have hoff : EqOn B' B (B ⁻¹' ⋃ i, K i)ᶜ := fun x hx ↦ hafix hx
  refine ⟨B', ?_, hpatch, hoff, ?_, ?_⟩
  · intro j w
    have hc : markedCuff j w ∉ B ⁻¹' ⋃ i, K i := by
      intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hcuff i j w hi
    rw [hoff hc]
    exact hB j w
  · intro i y hy
    have hx : (Bᵢ i).symm y ∈ B ⁻¹' regularOuterRimPatch p hp i ε r := by
      by_contra hn
      have hk : (Bᵢ i).symm y ∉ B ⁻¹' K i := fun h ↦ hn (hsub i h)
      have heq : y = B ((Bᵢ i).symm y) :=
        ((Bᵢ i).apply_symm_apply y).symm.trans (hfix i hk)
      apply hn
      change B ((Bᵢ i).symm y) ∈ regularOuterRimPatch p hp i ε r
      rwa [← heq]
    have hpre : B'.symm y = (Bᵢ i).symm y := by
      apply B'.injective
      rw [B'.apply_symm_apply, hpatch i hx, (Bᵢ i).apply_symm_apply]
    refine ⟨hpre, ?_⟩
    rw [hpre]
    filter_upwards [((isOpen_regularOuterRimPatch p hp i ε r).preimage B.continuous).mem_nhds hx]
      with x h
    exact hpatch i h
  · intro y hy
    have hx : B.symm y ∉ B ⁻¹' ⋃ i, K i := by
      change B (B.symm y) ∉ ⋃ i, K i
      rwa [B.apply_symm_apply]
    have hpre : B'.symm y = B.symm y := by
      apply B'.injective
      rw [B'.apply_symm_apply, hoff hx, B.apply_symm_apply]
    have hclosed : IsClosed (⋃ i, K i) := isClosed_iUnion_of_finite fun i ↦ (hK i).isClosed
    refine ⟨hpre, ?_⟩
    rw [hpre]
    filter_upwards [(hclosed.isOpen_compl.preimage B.continuous).mem_nhds hx] with x h
    exact hoff h

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
