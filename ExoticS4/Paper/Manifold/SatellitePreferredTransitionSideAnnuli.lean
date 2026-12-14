import ExoticS4.Paper.Manifold.SatellitePreferredTransitionActualSideAnnuliAssembly

/-!
# Joint selection of the preferred side annuli

The two compact annuli share a target depth orientation and a latitude depth
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

/-- Source depth sign for the lower (`false`) and upper (`true`) side of the preferred cuff
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
def preferredTransitionSideSign (side : Bool) : ℝ := if side then 1 else -1

/-- Two parametrized annuli in the target cylinder with a common target depth orientation
and latitude depth (X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
structure PreferredTransitionSideAnnuli where
  /-- The common target depth orientation. -/
  orientation : ℝ
  /-- The common absolute depth of the two latitudes. -/
  depth : ℝ
  /-- The closed annulus on each side of the preferred cuff. -/
  annulus : Bool → Set (Circle × ℝ)
  /-- Topological parametrizations of the annuli. -/
  parametrization : ∀ side, (Circle × I) ≃ₜ annulus side

/-- Given `0 < R < L` and an open embedding of the cuff buffer fixing depth zero,
there are two compact annuli in the respective truncated source images. They lie at
depth at least `S.depth` in the corresponding oriented target half-cylinders. Their
parametrizations realize the prescribed outer levels at time zero and the horizontal
latitudes at time one
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransitionSideAnnuli_withOrientation {L R : ℝ}
    (hR : 0 < R) (hRL : R < L)
    {E : preferredTransitionCuffBuffer L → Circle × ℝ} (hE : IsOpenEmbedding E)
    (hE₀ : ∀ (w : Circle) (h₀ : |(0 : ℝ)| < L), E ⟨(w, 0), h₀⟩ = (w, 0)) :
    ∃ S : PreferredTransitionSideAnnuli, (S.orientation = 1 ∨ S.orientation = -1) ∧
      0 < S.depth ∧ ∀ side, IsCompact (S.annulus side) ∧
        S.annulus side ⊆ E '' {q | preferredTransitionSideSign side * q.val.2 ∈ Ioc 0 R} ∧
        (∀ q ∈ S.annulus side,
          S.depth ≤ (preferredTransitionSideSign side * S.orientation) * q.2) ∧
        (∀ w, (S.parametrization side (w, 0)).val =
          preferredTransitionCuffCoordinates E (w, preferredTransitionSideSign side * R)) ∧
        (∀ w, (S.parametrization side (w, 1)).val =
          (w, (preferredTransitionSideSign side * S.orientation) * S.depth)) := by
  obtain ⟨orientation, depth, horientation, hdepth, _, _, hside⟩ :=
    exists_preferredTransition_actualSideAnnuli hR hRL hE hE₀
  obtain ⟨A₀, hcompact₀, hsub₀, hdepth₀, F₀, houter₀, hlatitude₀⟩ := hside (-1) (Or.inr rfl)
  obtain ⟨A₁, hcompact₁, hsub₁, hdepth₁, F₁, houter₁, hlatitude₁⟩ := hside 1 (Or.inl rfl)
  let A : Bool → Set (Circle × ℝ)
    | false => A₀
    | true => A₁
  let F : ∀ side, (Circle × I) ≃ₜ A side
    | false => F₀
    | true => F₁
  refine ⟨⟨orientation, depth, A, F⟩, horientation, hdepth, fun side ↦ ?_⟩
  cases side
  · exact ⟨hcompact₀, hsub₀, hdepth₀, houter₀, hlatitude₀⟩
  · exact ⟨hcompact₁, hsub₁, hdepth₁, houter₁, hlatitude₁⟩

end ExoticS4.KnotBar.Satellite
