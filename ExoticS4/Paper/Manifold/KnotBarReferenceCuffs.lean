import ExoticS4.Paper.Manifold.KnotBarModelPants
import ExoticS4.Paper.Manifold.KnotBarModelCuts
import ExoticS4.Paper.Manifold.PlanarHandlebodyWallCollars

/-! # C7 cuffs incident to the reference vertex

For X 1489–1496 the three edges at vertex zero admit disjoint actual wall
annuli. Their original angular parameters are retained. The comparison
with the disk-dual generators and the complementary pants are separate
geometric obligations.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval
noncomputable section

namespace ExoticS4.KnotBar.Pants

open PlanarHandlebody

/-- The three reference edges, unchanged by subdivision (X 1493–1504). -/
def referenceEdge {n : ℕ} (r : Fin 3) : Edge n := .inl (![0, 1, 2] r)

/-- The nonreference endpoints of those edges (X 1493–1496). -/
def referenceNeighbor {n : ℕ} (r : Fin 3) : Vertex n := .inl (![1, 2, 19] r)

/-- Ordered endpoints retain the reference vertex first (X 1493–1496). -/
theorem edge_referenceEdge (n : ℕ) (r : Fin 3) :
    edge (referenceEdge (n := n) r) = (.inl 0, referenceNeighbor r) := by
  fin_cases r <;> rfl

/-- The three endpoint walls are distinct (X 1493–1496). -/
theorem referenceNeighbor_injective (n : ℕ) :
    Injective (referenceNeighbor (n := n)) := by
  simpa only [referenceNeighbor, Injective, Sum.inl.injEq] using
    (show Injective (![1, 2, 19] : Fin 3 → Fin 28) from by decide)

/-- All three endpoints are nonreference vertices (X 1493–1496). -/
theorem referenceNeighbor_ne_zero {n : ℕ} (r : Fin 3) :
    referenceNeighbor (n := n) r ≠ .inl 0 := by
  fin_cases r <;> simp [referenceNeighbor]

/-- Reference-edge words have the inverse nonreference orientation
(X 1493–1496). This is an equation of free words. -/
theorem cuffWord_referenceEdge {n : ℕ} (r : Fin 3) :
    cuffWord (referenceEdge (n := n) r) = (vertexWord (referenceNeighbor r))⁻¹ := by
  simp [cuffWord, edge_referenceEdge]

/-- These are distinct edge labels (X 1493–1496). -/
theorem referenceEdge_injective (n : ℕ) : Injective (referenceEdge (n := n)) :=
  fun _ _ h => referenceNeighbor_injective n
    (by simpa only [edge_referenceEdge, Prod.snd] using congrArg (fun e => (edge e).2) h)

private theorem seed_referenceEdge_iff (e : Fin 78) :
    (Seed.edge e).1 = 0 ∨ (Seed.edge e).2 = 0 ↔
      ∃ r : Fin 3, e = (![0, 1, 2] : Fin 3 → Fin 78) r := by
  revert e; decide

/-- All edges incident to vertex zero, including after any subdivision,
are exactly these three edges (X 1493–1504). -/
theorem referenceEdge_iff {n : ℕ} (e : Edge n) :
    (edge e).1 = .inl 0 ∨ (edge e).2 = .inl 0 ↔ ∃ r, e = referenceEdge r := by
  cases e with
  | inl e => simpa only [edge, Sum.inl.injEq, referenceEdge] using seed_referenceEdge_iff e
  | inr e =>
    rcases e with ⟨j,t⟩
    fin_cases t <;> simp [edge, referenceEdge, tip]
    split_ifs <;> simp

/-- The circle assigned to a reference edge in the actual boundary
(X 1489–1496). Its disk-dual word comparison remains to be proved. -/
def referenceCuff {n : ℕ} (r : Fin 3) : C(Circle, ModelBoundary n) :=
  modelVertexCircle (referenceNeighbor r)

/-- Every reference-edge circle is a closed embedding in the actual boundary
(X 1489–1496). -/
theorem referenceCuff_isClosedEmbedding {n : ℕ} (r : Fin 3) :
    IsClosedEmbedding (referenceCuff (n := n) r) :=
  wallCoreCircle_isClosedEmbedding (vertexWallEquiv n (referenceNeighbor r))

/-- The actual parametrized reference-edge circles are smooth (X 1489–1496). -/
theorem referenceCuff_smooth {n : ℕ} (r : Fin 3) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (referenceCuff (n := n) r) :=
  wallCoreCircle_smooth (vertexWallEquiv n (referenceNeighbor r))

/-- The three reference-edge circles are pairwise disjoint (X 1489–1496). -/
theorem referenceCuffs_disjoint {n : ℕ} {r s : Fin 3} (hrs : r ≠ s) :
    Disjoint (range (referenceCuff (n := n) r)) (range (referenceCuff (n := n) s)) :=
  wallCores_disjoint ((vertexWallEquiv n).injective.ne ((referenceNeighbor_injective n).ne hrs))

/-- Complete real transverse coordinates around each reference-edge circle
(X 1489–1496). -/
def referenceCuffCollar {n : ℕ} (r : Fin 3) :
    OpenPartialHomeomorph (Circle × ℝ) (ModelBoundary n) :=
  wallCollar (vertexWallEquiv n (referenceNeighbor r))

/-- The full collar source is available (X 1489–1496). -/
@[simp] theorem referenceCuffCollar_source {n : ℕ} (r : Fin 3) :
    (referenceCuffCollar (n := n) r).source = univ := rfl

/-- The image is the actual open wall (X 1489–1496). -/
theorem referenceCuffCollar_target {n : ℕ} (r : Fin 3) :
    (referenceCuffCollar (n := n) r).target =
      openWallRange (vertexWallEquiv n (referenceNeighbor r)) :=
  wallCollar_target _

/-- Ambient coordinates for every angle and every real transverse parameter
(X 1489–1496). -/
theorem referenceCuffCollar_val {n : ℕ} (r : Fin 3) (u : Circle) (t : ℝ) :
    (referenceCuffCollar (n := n) r (u, t)).val.val =
      (wallPoint (vertexWallEquiv n (referenceNeighbor r)) u,
        2 / Real.pi * Real.arctan t) :=
  wallCollarMap_val _ u t

/-- The original angular circle is the collar zero section (X 1489–1496). -/
theorem referenceCuffCollar_zero {n : ℕ} (r : Fin 3) (u : Circle) :
    referenceCuffCollar (n := n) r (u, 0) = referenceCuff r u :=
  wallCollar_zero _ u

/-- Different reference-edge annuli are disjoint (X 1489–1496). -/
theorem referenceCuffCollars_disjoint {n : ℕ} {r s : Fin 3} (hrs : r ≠ s) :
    Disjoint (referenceCuffCollar (n := n) r).target (referenceCuffCollar s).target :=
  wallCollars_disjoint ((vertexWallEquiv n).injective.ne ((referenceNeighbor_injective n).ne hrs))

/-- Smoothness of the complete annular parameters (X 1489–1496). -/
theorem referenceCuffCollar_smooth {n : ℕ} (r : Fin 3) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (referenceCuffCollar (n := n) r) :=
  wallCollar_smooth _

/-- The inverse annular parameters are smooth on the actual wall
(X 1489–1496). -/
theorem referenceCuffCollar_symm_smooth {n : ℕ} (r : Fin 3) :
    ContMDiffOn (𝓡 2) ((𝓡 1).prod 𝓘(ℝ)) ∞ (referenceCuffCollar (n := n) r).symm
      (referenceCuffCollar r).target :=
  wallCollar_symm_smooth _

end ExoticS4.KnotBar.Pants
