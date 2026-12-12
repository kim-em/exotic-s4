module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

import ExoticS4.Lib.Topology.CurveCollar

/-!
# Fixing a collar of the endpoints of a neat curve

The embedding has a compact source and is transverse to the boundary of the
complement. The comparison fixes a closed subcollar in a genuine smooth source
collar. It concerns the core embedding of F l.319–324, 391–393.
-/

@[expose] public noncomputable section

namespace ExoticS4.External.DiffTop

open Set Manifold TauCeti TauCeti.EuclideanHalfSpace
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
  [IsManifold (𝓡∂ 1) ∞ M] [CompactSpace M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] [T2Space N]

/-- F l.319–324, 391–393. Neat curves are embedded, meet the bank precisely
at their endpoints, and are transverse there. -/
abbrev NeatCurve (M N : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] :=
  {f : C^∞⟮𝓡∂ 1, M; 𝓡∂ 3, N⟯ // IsSmoothEmbedding (𝓡∂ 1) (𝓡∂ 3) ∞ f ∧
    (∀ x, (𝓡∂ 3).IsBoundaryPoint (f x) ↔ (𝓡∂ 1).IsBoundaryPoint x) ∧
    ∀ x (hx : (𝓡∂ 3).IsBoundaryPoint (f x)),
      (mfderiv (𝓡∂ 1) (𝓡∂ 3) f x).toLinearMap.range ⊔
        (mfderiv (𝓡 2) (𝓡∂ 3) (Subtype.val : ↥((𝓡∂ 3).boundary N) → N)
          ⟨f x, hx⟩).toLinearMap.range = ⊤}

/-- The neat embeddings with the prescribed endpoints of a reference curve. -/
abbrev NeatCurve.FixedEnds (ref : NeatCurve M N) :=
  {f : NeatCurve M N // EqOn f.val ref.val ((𝓡∂ 1).boundary M)}

/-- Fix the closed inner half of a genuine collar. Cerf, *Topologie de certains
espaces de plongements* (1961), II §5, p. 331 Corollaire 3 and p. 337 Proposition 9,
as stated in Kosanović–Teichner, *A space level light bulb theorem in all dimensions*,
Proposition 2.10 and its application to a closed collar in §3. Applied to a compact
one-manifold with endpoints and the prescribed reference embedding, for the unframed core
in F l.319–324, 391–393. -/
theorem isWeakHomotopyEquivalence_fixCurveCollar_of_nonempty [CompactSpace N]
    [Nonempty ↥((𝓡∂ 1).boundary M)] (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) :
    (ContinuousMap.subtypeVal
      {f : ref.FixedEnds | ∀ x (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ 1 / 2 →
        f.val.val (c (x, t)) = ref.val (c (x, t))}).IsWeakHomotopyEquivalence :=
  Nonempty.elim ‹Nonempty ↥((𝓡∂ 1).boundary M)› fun _ =>
    ExoticS4.CurveCollar.isWeakHomotopyEquivalence_fixCurveCollar_of_nonempty ref c

omit [CompactSpace M] [T2Space M] [T2Space N] in
/-- With no endpoints the collar condition is vacuous, so the inclusion is a
homeomorphism. -/
theorem isWeakHomotopyEquivalence_fixCurveCollar_of_isEmpty
    [IsEmpty ↥((𝓡∂ 1).boundary M)] (ref : NeatCurve M N) (c : SmoothCollar 0 ∞ M) :
    (ContinuousMap.subtypeVal
      {f : ref.FixedEnds | ∀ x (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ 1 / 2 →
        f.val.val (c (x, t)) = ref.val (c (x, t))}).IsWeakHomotopyEquivalence :=
  Homeomorph.isWeakHomotopyEquivalence
    (Topology.IsEmbedding.subtypeVal.toHomeomorphOfSurjective
      fun f => ⟨⟨f, fun x => isEmptyElim x⟩, rfl⟩)

/-- Fixing the closed subcollar induces a weak equivalence whether or not the
source has endpoints. Used in F l.319–324, 391–393. -/
theorem isWeakHomotopyEquivalence_fixCurveCollar [CompactSpace N] (ref : NeatCurve M N)
    (c : SmoothCollar 0 ∞ M) :
    (ContinuousMap.subtypeVal
      {f : ref.FixedEnds | ∀ x (t : normalIioOpens 1), (t.val.val 0 : ℝ) ≤ 1 / 2 →
        f.val.val (c (x, t)) = ref.val (c (x, t))}).IsWeakHomotopyEquivalence :=
  (isEmpty_or_nonempty ↥((𝓡∂ 1).boundary M)).elim
    (fun h => letI := h; isWeakHomotopyEquivalence_fixCurveCollar_of_isEmpty ref c)
    (fun h => letI := h; isWeakHomotopyEquivalence_fixCurveCollar_of_nonempty ref c)

end ExoticS4.External.DiffTop
