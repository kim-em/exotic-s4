# DiffTop admissions: discharge log

Standing log for the effort to discharge the "standard, to be discharged"
differential-topology admissions listed in [admissions.md](admissions.md).
Newest entries at the bottom. Results, failures and blockers included.

## 2026-12-08 — superseded by upstream

Upstream `kim-em/exotic-s4` `main` (merged into this fork) contains
`bc45567` "feat: prove normal-line coordinates for a surface circle (#1162)" by
PatrickKinnear (2026-12-07T14:33-08:00), which proves
`exists_surfaceCircle_normalCoordinates` by the same construction this log was
pursuing: rotate a smooth unit tangent field on the circle by the ambient right
angle, normalize, apply `TauCeti.SmoothEmbedding.exists_intrinsicUnitSection`, then
`unitSectionDiffeomorph`. It uses `set_option maxSynthPendingDepth 1` because the
normal-bundle fibre instances time out at the default depth.

Consequences for this log:
- The section below on `exists_surfaceCircle_normalCoordinates` is superseded;
  the admission is discharged upstream and its row was removed from
  `blueprint/admissions.md` upstream.
- Our partial progress on that proof (the `wField`/instance setup) was not
  merged; the upstream version is what now builds.
- This log's remaining value is the negative results: the `Circle`/`sphere`
  `RiemannianBundle` local-instance bridge, the `maxSynthPendingDepth` timeout,
  and the analysis of the other admissions.

## 2026-12-07 — status snapshot (superseded above)

Scope: the nine admissions in `ExoticS4/External/DiffTop*.lean`. Fuchsia entries
are honest about what is *not* done. Nothing below is a proof until CI
agrees; every `sorry` remains a `sorry` unless stated.

### `exists_surfaceCircle_normalCoordinates` (DiffTopSurfaceCircle.lean) — in progress, compiles with `sorry`

Goal: trivialize the rank-1 normal bundle of a smooth embedding of the circle into
an oriented Riemannian surface, with the trivialization carrying each basepoint
`z` to fibre zero (Martelli 4.7.5). Proved collar theorem `exists_surfaceCircle_collar` in terms of it (Lean, this file).

Landed so far:
- Ambient orientation/metric setup: `nonempty_contMDiffRiemannianMetric` for the
  tangent bundle; `RiemannianBundle` + `IsContMDiffRiemannianBundle` instances installed.
- Normal bundle instances: `normalSpaceFiberBundle` / `normalSpaceVectorBundle` /
  `normalRiemannianMetric` installed; `IsContMDiffRiemannianBundle` for the normal
  bundle proved via `isContMDiffRiemannianBundle_normalRiemannianMetric`.
- Instance-resolution gotcha recorded: the scoped `Bundle` instances for
  `NormedAddCommGroup` / `InnerProductSpace` on the normal fibers only fire when the
  bundle family is introduced by `let F : Circle → Type := fun x => …` and used as a
  local `letI` before the metric instance; direct `letI := e.normalSpaceVectorBundle …`
  into the goal does not discharge `∀ x, NormedAddCommGroup (F x)` for the
  `isContMDiffRiemannianBundle_normalRiemannianMetric` hypothesis.

Remaining:
1. Define `wField z := tangentMap (𝓡 1) (𝓡 2) e ⟨z, circleRotationField z⟩`
   (smoothness proved in scratch: `(ContMDiff.contMDiff_tangentMap e.contMDiff (by simp)).comp circleRotationField.contMDiff`).
2. `uField z := J (wField z)` is a smooth ambient normal field, nonzero, orthogonal
   to the tangent line (tangent line is spanned by `wField`; `J w ⟂ w` by
   `inner_rightAngleRotation_self`). Needs a nonzero argument from
   `mfderiv_injective` (rotation field is nonzero, embedding, so `wField z ≠ 0`,
   and `J` is invertible since `J ∘ J = -id`).
3. Normalize: `ν := ⟪uField, uField⟫⁻¹ᐟ² • uField`, smooth on the nonzero set via
   `ContMDiff.inner_bundle` + `TauCeti.ContMDiff.sqrt` + `ContMDiff.inv₀`.
4. Apply `TauCeti.SmoothEmbedding.exists_intrinsicUnitSection` to get a smooth unit
   section `u` of the normal bundle; then
   `TauCeti.VectorBundle.unitSectionDiffeomorph` gives
   `(Circle × ℝ) ≃ₘ TotalSpace ℝ F` with `τ (z, 0) = zeroSection`.
5. `finrank ℝ ℝ = 1` for the `hF` argument of `unitSectionDiffeomorph`; needs the
   ambient `Fact (finrank ℝ ℂ = 1 + 1)` trick already in place.

### Assembly step verified end-to-end (2026-12-08)

A separate scratch development (/tmp/scratch/agent_assembly.lean) verified the
entire back half of the normal-coordinate construction:

- `TauCeti.SmoothEmbedding.exists_intrinsicUnitSection` consumes
  `ν : (x) → TangentSpace J (f x)` with `ContMDiff` and `‖ν x‖ = 1`,
  `ν x ∈ orthogonalNormalSpace I J f x`, and produces a unit intrinsic section `u`,
  with `‖u x‖ = 1` and `f.normalRepresentative x hn (u x) = ν x`.
- `TauCeti.VectorBundle.unitSectionDiffeomorph (𝓡 1) ℝ F (Module.finrank_self ℝ)
  huCont huUnit` then gives
  `τ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ), (𝓡 1).prod 𝓘(ℝ)⟯ TotalSpace ℝ F`
  with `τ (z, 0) = zeroSection ℝ F z`; `rfl` closes the final step
  (`zeroSection` vs `TotalSpace.mk' _ _ 0` after `zero_smul`).
- `refine ⟨τ, _⟩` unifies directly with the goal; no massaging needed. `𝓘(ℝ)` is
  `modelWithCornersSelf ℝ ℝ`; `(𝓡 1).prod 𝓘(ℝ)` and `(𝓡 1).prod 𝓘(ℝ, ℝ)` coincide.
- `ν` cannot be a theorem binder (the `‖ν z‖` hypothesis needs the `RiemannianBundle`
  instance that only exists inside the proof); it enters as a hypothesis on the
  lemma/as `have` inside the proof.

Remaining obligations, all on the unit-field side: construct
`ν z := J (mfderiv (𝓡 1) (𝓡 2) e z (circleRotationField z)) / ‖…‖` or the
unnormalized version + `exists_intrinsicUnitSection`'s requirement of ‖ν z‖ = 1.
Concretely: prove (i) the J-rotated field is smooth along `e`, (ii) nonzero and
orthogonal to the tangent line (hence in `orthogonalNormalSpace`), (iii) normalize
to unit length with `ContMDiff.sqrt` + `ContMDiff.inv₀`.

### exists_neatSurfaceCollars (DiffTop.lean) — split, core admits remaining

The proof of the wrapper is now real: `exists_ambientCollar_of_neat` (new private
admission) encapsulates the geometric input; `exists_neatSurfaceCollars` itself is
proved from it plus `TauCeti.nonempty_smoothCollar`. What remains for the core is a
neat tubular-neighbourhood theorem for manifolds with boundary, which TauCeti lacks
(`exists_diffeomorph_normalBundle_subset` requires boundaryless `I`, `J`). See the
docstring on `exists_ambientCollar_of_neat` for the precise missing library inputs
and why the doubling trick fails. Documented there, not proved.

### `exists_round_fourCornerCircle` (DiffTopCurveRounding.lean) — partial analysis, unchanged admission

Proved and committed-worthy facts:
- `cornerModel ε x = sqrt (x² + ε² * smoothTransition (1 - x²/ε²))` is `C^∞`
  (`contDiff_cornerModel`).
- `cornerModel ε x = |x|` for `ε ≤ |x|` (`cornerModel_eq_abs`).
Remaining work is written into the file comment: local chart straightening of the
cross, gluing four copies along the circle, and the local-to-global isotopy — none
of it formalized. Admission unchanged.

### `continuous_ambientTangentProlongation` (DiffTopTangent.lean) — blocked, documented

Not discharged. The file now records precisely why: no formal statement exists that
"the `m`-th iterated tangent of `f` is a universal polynomial in the `(≤ m+1)`-th
jet of `f`" (Faà di Bruno in the chart of the tangent bundle). Without it the weak
Whitney continuity statement cannot be reduced to `ContMDiffMap.continuous_chartIteratedFDeriv`.
Suggested route recorded in the file.

### `exists_cappedSurface_withPunctureBijection` (DiffTopSurfaceCapping.lean) — untouched

Scouting says this needs attaching disks along boundary circles (Lee 9.29). Lean
side: no ready `AttachDisks`/`boundary connected sum` API found; the proof needs
(i) boundary of compact surface is a compact 1-manifold, (ii) each component is a
circle, (iii) attach disks and show connectedness + puncture bijection. Feasible but
a multi-file construction; not started beyond reading.

### Other four DiffTop admissions — not started

Cerf collar / critical values (`hasSupportedBallSections_interior`,
`hasSupportedLinearSections_interior`, `isWeakHomotopyEquivalence_positiveInputJet`,
`exists_morseCriticalValueCrossings`) and the two moving blow-ups need Cerf-style
isotopy/jet arguments with no current formalization; expected to remain admitted.

## 2026-12-08 — independent uField development (redundant, not landed)

While upstream `bc45567` was already merged, a parallel effort produced an
independent proof of the same theorem in `/tmp/scratch/agent_ufield.lean`.
Verified facts from that run (kept for the record; nothing landed):

- `circleRotationField` is stated at `sphere (0 : ℂ) 1`; `Circle` is defeq but
  typeclass resolution does not see through it. The working bridge is a local
  instance `RiemannianBundle fun _ : Circle ↦ TangentSpace (𝓡 1) ‹Circle› :=
  inferInstanceAs (RiemannianBundle fun y : sphere (0 : ℂ) 1 ↦ TangentSpace (𝓡 1) y)`,
  which makes `Norm`/`NormedAddCommGroup` fire on `TangentSpace (𝓡 1) z`.
- `TauCeti.norm_circleRotationField` does not elaborate at `z : Circle` for the
  same reason; use the `finrank_tangentSpace`/`finrank_euclideanSpace_fin` route
  to get a nonzero tangent vector instead.
- `finrank ℝ (TangentSpace (𝓡 1) z) = 1` via `finrank_tangentSpace` +
  `finrank_euclideanSpace_fin`; nontriviality via `Module.finrank_pos_iff_exists_ne_zero`.
- `contMDiff_tangentMap` + `circleRotationField.contMDiff` compiles fine;
  `o.rightAngleAlmostComplexStructure.contMDiff_apply` works for the rotated field;
  injectivity of J follows from `square_neg` (`J ∘ J = -id`).
- One `rw [map_smul]` remained unsolved at the time the work was abandoned.

No Lean file from that effort was committed; the merged upstream proof subsumes it.

## 2026-12-08 — corner-rounding helper landed upstream; fork-only delta is DiffTop.lean

- Upstream `main` merged our PR #1318 (`b6925ba`, merged 2026-12-08T05:44:55Z by kim-em):
  `cornerModel`, `contDiff_cornerModel`, `cornerModel_eq_abs`, and the `DiffTopTangent.lean`
  obstruction note are now upstream. Fork `main` is merged with `upstream/main` (`bb22d67`).
- The fork's remaining unmerged delta vs upstream is now exactly two files:
  `ExoticS4/External/DiffTop.lean` (the `exists_ambientCollar_of_neat` split, 58 lines)
  and this log. Both were deliberately left out of PR #1318 because they introduce a new
  `sorry`-backed admission rather than discharging one. If upstream wants them, they can be
  upstreamed, but the admission split is a judgement call for maintainers, not for us.
- `DiffTop.lean`'s `exists_neatSurfaceCollars` still reduces to the single new admission
  `exists_ambientCollar_of_neat`; `TauCeti.nonempty_smoothCollar` discharges the rest.
- Upstream `bc45567` discharged `exists_surfaceCircle_normalCoordinates`; the `Circle`/`sphere`
  `RiemannianBundle` instance-synthesis failure we hit (and our `local instance` bridge)
  turned out not to be needed for the final proof, which uses
  `maxSynthPendingDepth 1` + `TauCeti.RoundCircle`-style reasoning from `Riemannian/Sphere/Circle.lean`.

## 2026-12-09 — upstream discharged capping and neat collars; fork delta collapsing

Upstream merged, while this log still claimed the capping admission was blocked:

- PR #1358 (sqrt-of-2) proves `exists_cappedSurface_withPunctureBijection` via new
  `ExoticS4/Lib/Topology/SurfaceCap.lean` (`exists_circle_connectedComponent`, `CapData.*`).
  The blocker identified below (missing smooth classification of compact 1-manifolds) was
  resolved upstream, including the 1-manifold parametrization. Our capping lemmas are obsolete.
- `ExoticS4.exists_smoothCollar_comp_eq` (`ExoticS4/Lib/Topology/NeatCollar.lean`) discharges
  the neat-collar input used by `exists_neatSurfaceCollars`, removing the private
  `exists_ambientCollar_of_neat` admission that had been fork-only.
- Upstream also supplies `ExoticS4.Lib.Topology.CriticalValueCrossings` and
  `ExoticS4.NeatTube.exists_neatSurfaceTube_aux`, which the external file now uses directly.

Consequences:
- `ExoticS4/External/DiffTopSurfaceCapping.lean` now contains no `sorry`; it delegates to
  `SurfaceCap.exists_capped`.
- `ExoticS4/External/DiffTop.lean` delegates `exists_neatSurfaceCollars` to
  `exists_smoothCollar_comp_eq`; the fork-only private admission is deleted.
- This log's earlier "hard blocker" conclusions are stale and retained only for history.
- Process lesson: check open PRs and merged-to-main before concluding an admission is blocked;
  this session lost ~1 day of analysis to a stale assessment.

[OBSOLETE — see 2026-12-09 correction above] ## 2026-12-08 (later) — capping admission: hard blocker is the 1-manifold classification

Read `DiffTopSurfaceCapping.lean` end-to-end and the dependencies it would need.
Findings, verified against the pinned checkout:

- `BoundaryPushout` (`TauCeti/Geometry/Manifold/Boundary/Pushout.lean`) and its smooth
  version (`Gluing/Boundary.lean`) construct `M ∪_e N` with collars, and give
  `contMDiff_inl`, `contMDiff_inr`, `maximalAtlas_chartedSpace_eq`. So the *gluing* step is
  available for one disk across one boundary component.
- `PunctureFilling` (`TauCeti/Topology/PunctureFilling.lean` and
  `Instances/PunctureFilling.lean`) fills punctures created by removing disk centres; it needs
  `IsOpenEmbedding` of each punctured disk, which holds for the interior of an attached disk.
- `BoundaryPushout` is **binary**. Capping several boundary components means iterating it over a
  `Fin n` family, which needs an induction with an "attaching one disk preserves the
  hypotheses" lemma — none of which exists yet.
- The missing mathematical input is a **classification of compact `C^k` 1-manifolds**: every
  connected component of `(𝓡∂ 2).boundary N` is diffeomorphic to `Circle`. Searched Mathlib
  and TauCeti: no such theorem exists (`Boundary/OneDimensional.lean` counts boundary points;
  `Topology/JordanCurve` has `IsJordanCurve`; Mathlib knows `Circle` but never classifies).
  Without it there is no way to produce the attaching diffeomorphisms `∂disk ≃ component`.
- Therefore `exists_cappedSurface_withPunctureBijection` cannot be discharged now. Any proof
  would have to develop the classification (or at least the "orientable closed 1-manifold ⇒
  circle" half) from scratch. Estimated: a multi-session project, comparable in size to the
  Cerf-theory admissions. Not started, and should not be started by half-measures.

What was landed instead (builds clean, only the pre-existing `sorry` warning):

- `isCompact_boundary`, `compactSpace_boundary`, `locallyConnectedSpace_boundary`,
  `finite_connectedComponents_boundary` in `ExoticS4/External/DiffTopSurfaceCapping.lean`.
  The boundary of a compact manifold with boundary is compact and has finitely many
  connected components. The wrapper `exists_cappedSurface` now uses
  `finite_connectedComponents_boundary` directly instead of re-deriving it inline.
- These are the two facts that were previously buried inside the unproved wrapper and are
  genuinely needed for `P.Finite`.

Consequences for planning: `exists_cappedSurface` / `exists_cappedSurface_withPunctureBijection`
stay admitted. `LeeSurfaceParity`'s `exists_cappedSurface` hypothesis remains an external input.

[OBSOLETE — see 2026-12-09 correction above] ## 2026-12-08 (later) — admission triage; nothing else is a bounded discharge

Re-checked every remaining `sorry` in `ExoticS4/External` plus the paper-side admissions:

- `hasSupportedBallSections_interior`, `hasSupportedLinearSections_interior`,
  `isWeakHomotopyEquivalence_positiveInputJet`, `exists_morseCriticalValueCrossings` —
  Cerf theory; no Lean formalisation exists anywhere; still blocked as before.
- `exists_neatSurfaceCollars` / `exists_ambientCollar_of_neat` — neat tubular neighbourhood;
  upstream still has no such theorem. Unchanged.
- `exists_neatSurfaceTube` — same class.
- `continuous_ambientTangentProlongation` — still needs Faà di Bruno for jets of the tangent
  bundle; unchanged.
- `isWeakHomotopyEquivalence_fixCurveCollar_of_nonempty` — needs Cerf/Koszul-style isotopy
  extension for circles in a 2-dimensional source; unchanged.
- `exists_movingBlowupAtlas` — Melrose b-corner blow-up atlas; unchanged.
- `exists_round_fourCornerCircle` — Wall §2.6; `cornerModel` landed upstream via PR #1318;
  the remaining work is a genuine 1-manifold isotopy argument; unchanged.
- Paper-side: `exists_derivedGluingTheory` (C3), `exists_detectionSetup`, `exists_annularComparison`
  — these are "construct the whole gluing theory" statements, not lemmas. Not attackable.
- `DiffTopTangent.lean`, `DiffTopBlowup.lean`, `DiffTopCurveCollar.lean` — unchanged.

Conclusion: the fork's remaining admissions are all blocked on infrastructure that does not
exist in either dependency. The productive lane is (a) small upstreamable lemmas that are
genuinely true and useful (landed: boundary component finiteness), and (b) reducing each
admission to explicit, checkable subgoals so a later session can attack them one at a time.
