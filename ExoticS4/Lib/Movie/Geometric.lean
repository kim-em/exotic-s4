/-
Concrete geometric targets for K.12geo (F l.578-605, 692-713).
-/
module

public import ExoticS4.Lib.Movie.AmbientFragmentation
public import ExoticS4.Lib.Movie.DiscPlacement
public import ExoticS4.Lib.Movie.LocalFactors
public import Mathlib.Logic.Relation
public import TauCeti.Geometry.Manifold.RegularValue.Level.Open
public import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Geometric leaves and local reduction

These targets use the actual framed germs, oriented ball charts, and ambient isotopies
of `Lib/Lasagna`. All definitions are explicit. The admitted theorems are scaffolding,
not a construction of a diagrammatic movie functor. See `blueprint/blueprint-movies.md`.

The local-fragmentation target reduces ambient isotopy to isotopies supported in a
ball. A separate theorem must identify those local geometric isotopies with the
syntactic movie comparisons of K.4. Neither implication is automatic.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Metric Filter
open scoped Manifold ContDiff Topology

/-- The spherical support of the project's cone-and-germ framed link. -/
def linkSupport (L : FramedLink) : Set E4 := L.cone ∩ sphere 0 1

/-- F l.590-591: the spherical link admits a choice of pole disjoint from it.
This is only pole avoidance, not regular diagram projection or change-of-pole invariance.
If the whole sphere were covered, radial invariance would make the defining germ
locally zero at a cone point, contradicting its surjective derivative. -/
theorem exists_link_pole (L : FramedLink) :
    ∃ p : E4, p ∈ sphere 0 1 ∧ p ∉ linkSupport L := by
  by_contra! h
  have hnorm (y : E4) (hy : y ≠ 0) : ‖‖y‖⁻¹ • y‖ = 1 := by
    simp [norm_smul, norm_inv, norm_ne_zero_iff.mpr hy]
  have hz (y : E4) (hy : y ≠ 0) : L.f y = 0 :=
    (L.f_smul ‖y‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hy)) y).symm.trans
      (L.f_eq_zero _ (h _ (by simpa [mem_sphere, dist_zero_right] using hnorm y hy)).1)
  let p : E4 := EuclideanSpace.single 0 1
  have heq : L.f =ᶠ[𝓝 p] fun _ => (0 : E2) :=
    (eventually_ne_nhds (show p ≠ 0 by simp [p])).mono hz
  have hsurj := L.submersion p (h p (by simp [p])).1
  rw [heq.fderiv_eq, fderiv_const_apply] at hsurj
  obtain ⟨v, hv⟩ := hsurj (EuclideanSpace.single 0 1)
  simpa using congrArg (fun w : E2 => w 0) hv

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- A cut at height `t` is transverse to the framed surface when the derivative of
`(S.f, height)` has rank three there. This explicitly imposes transversality to the
surface, which ambient regularity of `height` alone does not imply (F l.692). -/
def TransverseLevel (S : SurfaceData X) (height : X → ℝ) (t : ℝ) : Prop :=
  ∀ x ∈ S.carrier, height x = t →
    Function.Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x))

/-- F l.692-700: generic parallel cuts are transverse to a closed framed surface.
The surface has no input holes here; the labelled version requires clearing the balls.
The carrier has TauCeti's regular-level atlas; Sard is applied to the restriction of
`height` to that two-dimensional manifold, not to the ambient four-manifold. -/
theorem dense_transverseLevels (S : SurfaceData X) (hS : IsFramedSurface S ∅)
    (height : X → ℝ) (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height) :
    Dense {t | TransverseLevel S height t} := by
  obtain ⟨U, hU, hSU, hUz⟩ := mem_nhdsSet_iff_exists.mp hS.zeros
  have hp : ∀ x, x ∈ S.carrier ↔ x ∈ (⟨U, hU⟩ : TopologicalSpace.Opens X) ∧ S.f x = 0 :=
    fun x => ⟨fun hx => ⟨hSU hx, hS.f_eq_zero x hx⟩,
      fun hx => (hUz hx.1 hx.2).resolve_right (notMem_empty x)⟩
  have hf : ∀ x, x ∈ S.carrier → ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ S.f x :=
    fun _ hx => subset_of_mem_nhdsSet hS.smooth hx
  have hr : ∀ x, x ∈ S.carrier → TauCeti.IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) S.f x :=
    fun x hx => TauCeti.isRegularPoint_iff.mpr (hS.submersion x hx)
  let := TauCeti.regularLevelOnChartedSpace (fun x hx => (hf x hx).of_le (by simp))
    hp hr (show Module.finrank ℝ E4 - Module.finrank ℝ E2 = 2 by simp)
  have := TauCeti.isManifold_regularLevelOn (by simp : (1 : ℕ∞ω) ≤ ∞) hf hp hr
    (show Module.finrank ℝ E4 - Module.finrank ℝ E2 = 2 by simp)
  have : CompactSpace S.carrier := isCompact_iff_compactSpace.mp hS.isClosed.isCompact
  have he := TauCeti.isSmoothEmbedding_coe_regularLevelOn (by simp : (1 : ℕ∞ω) ≤ ∞)
    hf hp hr (show Module.finrank ℝ E4 - Module.finrank ℝ E2 = 2 by simp)
  have hheight : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x : S.carrier => height x) := hh.comp he.contMDiff
  refine (hheight.dense_isRegularValue (by simp)).mono ?_
  intro t ht x hx hxt
  have hsurj := TauCeti.isRegularPoint_iff.mp (ht.isRegularPoint (x := ⟨x, hx⟩) hxt)
  have hcomp := mfderiv_comp (f := (Subtype.val : S.carrier → X)) (g := height)
    ⟨x, hx⟩ ((hh x).mdifferentiableAt (by simp))
    ((he.contMDiff ⟨x, hx⟩).mdifferentiableAt (by simp))
  simp only [Function.comp_def] at hcomp
  rw [hcomp] at hsurj
  have hker := TauCeti.range_mfderiv_coe_regularLevelOn
    (fun x hx => (hf x hx).of_le (by simp)) hp hr
    (show Module.finrank ℝ E4 - Module.finrank ℝ E2 = 2 by simp) ⟨x, hx⟩
  rintro ⟨a, b⟩
  obtain ⟨v, hv⟩ := hS.submersion x hx a
  obtain ⟨w, hw⟩ := hsurj (b - mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x v)
  have hwzero : mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x
      (mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) (Subtype.val : S.carrier → X) ⟨x, hx⟩ w) = 0 :=
    LinearMap.mem_ker.mp (hker ▸ (LinearMap.mem_range.mpr ⟨w, rfl⟩))
  refine ⟨v + mfderiv 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4)
    (Subtype.val : S.carrier → X) ⟨x, hx⟩ w, ?_⟩
  apply Prod.ext
  all_goals simp only [ContinuousLinearMap.prod_apply, map_add, hv, hwzero,
    Prod.fst_add, Prod.snd_add, add_zero]
  simpa only [ContinuousLinearMap.comp_apply, add_comm] using (eq_sub_iff_add_eq.mp hw)

/-- A closed smooth four-manifold has an oriented reading ball, including for
a stationary fragment with empty support (F l.585–601). -/
theorem exists_ballChart (o : X.Orientation) : ∃ β : E4 → X, IsBallChart o β :=
  let ⟨f, _, hfo⟩ := exists_oriented_embedding_mem (o := o)
    isOpen_univ (mem_univ (Classical.choice inferInstance : X))
  let ⟨β, hβ, _, _⟩ := exists_ballChart_cover_compact f hfo isCompact_empty
    (empty_subset (range f))
  ⟨β, hβ⟩

/-- The identity fragment tests coverage at every unrestricted filling (F l.587–601). -/
theorem BallSupportedChange.refl (F : Filling H X o c) : BallSupportedChange F F :=
  let ⟨_, hβ⟩ := exists_ballChart o
  by simpa only [move_refl] using ballSupportedChange_move F hβ
       (TauCeti.Diffeotopy.refl (𝓡 4) ∞ X) (fun t x _ => TauCeti.Diffeotopy.refl_apply (t, x))

/-- F l.587-601, geometric local reduction, restricted to closed `X` as consumed by
`ClosedEvaluation.evalFilling_isotopic`. Finite equivalence closure includes inverse
comparisons and harmless reindexing/germ changes. The finite ambient factors are
constructed by `exists_supported_factorization`; actual intermediate fillings and
the terminal germ/reindex change are supplied by `SupportedMotion.eqvGen_of_factorization`.
This does not assert Carter-Saito completeness. -/
theorem isotopic_local_generation (F G : Filling H X o c) (h : F.Isotopic G) :
    Relation.EqvGen BallSupportedChange F G := by
  obtain ⟨Φ, e, hmotion⟩ := h
  obtain ⟨L, hfinal, -⟩ := exists_supported_factorization (o := o) Φ
  obtain ⟨β, hβ⟩ := exists_ballChart o
  exact SupportedMotion.eqvGen_of_factorization
    (show RealizesMotion F G Φ e from hmotion) hβ L hfinal.symm

/-- F l.588-598, 700-701: shrink/move labelled balls off a regular cutting face, transporting
the entire filling. The cut is fixed; this does not assert that every intermediate
filling in an isotopy is transverse. Global source discs and small targets off the cut
are constructed from the existing collared charts; the ambient disc theorem transports
the links, dependent labels and full framed germs. -/
theorem exists_isotopic_balls_off_cut (F : Filling H X o c) (height : X → ℝ)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ height)
    (hr : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0) :
    ∃ G : Filling H X o c, F.Isotopic G ∧
      ∀ i, Disjoint (G.chart i '' closedBall (0 : E4) 1) (height ⁻¹' {0}) := by
  obtain ⟨G, hFG, -, hclear⟩ := exists_isotopic_locally_generated_balls_avoiding F
    (isClosed_singleton.preimage hh.continuous) (dense_compl_regular_cut height hr)
  exact ⟨G, hFG, hclear⟩

end ExoticS4.Movie
