module

public import ExoticS4.Lib.Gluing.SweepAlgebra.SignedBend
public import ExoticS4.Lib.Gl2.Tangle.Movie.GridRegionSampling

/-!
# Bend phases after changing the planar placement

Apply mmA's common-grid comparison to the marked regions of a bend disk
(F l.1746–1780, 2675–2685). Both transpose comparisons retain the integer
Morse phase on the specified incoming slice. Marked dots and pockets are
transported on the same mesh.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MovieMove.Grid

open CategoryTheory FoamCat Set Filter TauCeti.Contour
open scoped Topology

variable {ι μ : Type*} [Finite ι] [Finite μ]

/-- The containment test uses the physical marked region, independently on
each side of the chart. Any incident grid square at a probe is allowed. -/
def sampledInside {δ : ℝ} (hδ : 0 < δ) {K : ι → Set ℂ} (compact : ∀ i, IsCompact (K i))
    (q : μ → Point) (i : ι) (j : μ) : Bool :=
  decide (regionWinding (occupied (compact i) hδ) (q j) ≠ 0)

private theorem eventually_sampledInside_eq {K : ι → Set ℂ} (compact : ∀ i, IsCompact (K i))
    (e : OpenPartialHomeomorph ℂ ℂ) (covered : ∀ i, K i ⊆ e.source)
    (z : μ → ℂ) (marks : ∀ j, z j ∈ e.source) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∀ q q' : μ → Point,
      (∀ j, z j ∈ gridSquare δ (q j)) → (∀ j, e (z j) ∈ gridSquare δ (q' j)) →
      sampledInside hδ compact q = sampledInside hδ
        (fun i => (compact i).image_of_continuousOn (e.continuousOn.mono (covered i))) q' := by
  filter_upwards [common_mesh_chart e K compact covered z marks] with δ h hδ q q' hq hq'
  funext i j
  unfold sampledInside
  rw [h hδ i j _ _ (hq j) (hq' j)]

/-- The sign tests for both plain bends and the pocket conventions agree on all
marked inputs in a common sufficiently fine mesh (R10 #666, F l.1775–1780).
The two tabulations of regions and sample squares can differ. -/
theorem placedRead {K : ι → Set ℂ} (compact : ∀ i, IsCompact (K i))
    (e : OpenPartialHomeomorph ℂ ℂ) (covered : ∀ i, K i ⊆ e.source)
    (z : μ → ℂ) (marks : ∀ j, z j ∈ e.source) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∀ q q' : μ → Point,
      (∀ j, z j ∈ gridSquare δ (q j)) → (∀ j, e (z j) ∈ gridSquare δ (q' j)) →
      let left := sampledInside hδ compact q
      let right := sampledInside hδ
        (fun i => (compact i).image_of_continuousOn (e.continuousOn.mono (covered i))) q'
      ∀ blue red active p, markedRead left blue red p = markedRead right blue red p ∧
        markedEdge left blue active red p = markedEdge right blue active red p := by
  filter_upwards [eventually_sampledInside_eq compact e covered z marks] with δ h hδ q q' hq hq'
  dsimp only
  have same := h hδ q q' hq hq'
  rw [same]
  exact fun _ _ _ _ => ⟨rfl, rfl⟩

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R} {C : Type}

/-- The signed cup and the signed cap both transpose to the corresponding
opposite matrix in the new chart. The birth and death may use independently
marked incoming slices (F l.1248–1255, 2675–2685). -/
theorem placed_bend_mates (X : FoamCat P k C) {K : ι → Set ℂ}
    (compact : ∀ i, IsCompact (K i)) (e : OpenPartialHomeomorph ℂ ℂ)
    (covered : ∀ i, K i ⊆ e.source) (z : μ → ℂ) (marks : ∀ j, z j ∈ e.source) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ hδ : 0 < δ, ∀ q q' : μ → Point,
      (∀ j, z j ∈ gridSquare δ (q j)) → (∀ j, e (z j) ∈ gridSquare δ (q' j)) →
      let left := markedRead (sampledInside hδ compact q)
      let right := markedRead (sampledInside hδ
        (fun i => (compact i).image_of_continuousOn (e.continuousOn.mono (covered i))) q')
      ∀ b₁ r₁ p₁ b₂ r₂ p₂,
        (dualMap ((left b₁ r₁ p₁).2 • X.circleCup)).val =
          ((right b₁ r₁ p₁).2 • (dualObj X).circleCap).val ∧
        (dualMap ((left b₂ r₂ p₂).2 • X.circleCap)).val =
          ((right b₂ r₂ p₂).2 • (dualObj X).circleCup).val := by
  filter_upwards [eventually_sampledInside_eq compact e covered z marks] with δ h hδ q q' hq hq'
  dsimp only
  have same := h hδ q q' hq hq'
  rw [same]
  exact fun _ _ _ _ _ _ => ⟨rfl, rfl⟩

end ExoticS4.Gl2.Tangle.MovieMove.Grid
