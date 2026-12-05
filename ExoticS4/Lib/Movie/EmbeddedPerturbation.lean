/-
Ambient realization of small embedded perturbations for GM.2 (F l.587-598).
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Small perturbations as relative ambient motions

The scalar Morse approximation in `Height` does not by itself perturb an embedded
surface. Here a smooth ambient displacement with Lipschitz constant less than one
has an explicit isotopy through embeddings. Compactly supported displacements are
then realized on any prescribed compact set by a compactly supported diffeotopy
fixing the exterior of the displacement region. The time change is TauCeti's
`smoothTransition`, with the same endpoints.

These are analytic realization lemmas for F l.587-598, not a surface-projection
genericity theorem. Constructing displacements which realize arbitrary relative
Morse perturbations, separating event heights, and treating projected double,
triple and branch strata remain GM.2 obligations.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Manifold ContDiff Topology NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {u : V → V} {k : ℝ≥0}

/-- F l.587-598: a Lipschitz-small smooth ambient displacement has an explicit
isotopy through embeddings. No compactness or surface regularity is needed here. -/
def displacementIsotopy (hu : ContDiff ℝ ∞ u) (hlip : LipschitzWith k u) (hk : k < 1) :
    SmoothIsotopy (⟨id, contMDiff_id⟩ : C^∞⟮𝓘(ℝ, V), V; 𝓘(ℝ, V), V⟯)
      ⟨fun x => x + u x, contMDiff_id.add hu.contMDiff⟩ where
  toContMDiffMap := ⟨fun p => p.2 + (p.1 : ℝ) • u p.2,
    contMDiff_snd.add ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).smul
      (hu.contMDiff.comp contMDiff_snd))⟩
  map_zero_left x := by simp
  map_one_left x := by simp
  isSmoothEmbedding t := by
    convert (isSmoothEmbedding_diffeomorph
      (I := 𝓘(ℝ, V)) (n := ∞)
      ((hlip.const_smul_of_norm_le_one (a := (t : ℝ)) (by
        simpa only [Real.norm_eq_abs, abs_of_nonneg t.property.1] using t.property.2)
        ).idAddDiffeomorph (n := ∞) hk ((contDiff_const (c := (t : ℝ))).smul hu) (by simp))) using 1
    exact (LipschitzWith.coe_idAddDiffeomorph _ _ _ _).symm

/-- The displacement motion has the literal straight-line formula. -/
@[simp] theorem displacementIsotopy_apply (hu : ContDiff ℝ ∞ u)
    (hlip : LipschitzWith k u) (hk : k < 1) (t : unitInterval) (x : V) :
    (displacementIsotopy hu hlip hk).toContMDiffMap (t, x) = x + (t : ℝ) • u x := rfl

/-- The straight-line motion fixes the complement of the displacement support. -/
theorem displacementIsotopy_eq_of_notMem_tsupport (hu : ContDiff ℝ ∞ u)
    (hlip : LipschitzWith k u) (hk : k < 1) (t : unitInterval)
    {x : V} (hx : x ∉ tsupport u) : (displacementIsotopy hu hlip hk).toContMDiffMap (t, x) = x := by
  simp only [displacementIsotopy_apply, image_eq_zero_of_notMem_tsupport hx,
    smul_zero, add_zero]

/-- An injective slice fixing the exterior cannot carry an interior point outside.
This supplies the protected-set hypothesis of relative isotopy extension. -/
theorem displacementIsotopy_mem (hu : ContDiff ℝ ∞ u)
    (hlip : LipschitzWith k u) (hk : k < 1) {U : Set V} (hsupp : tsupport u ⊆ U)
    (t : unitInterval) {x : V} (hx : x ∈ U) :
    (displacementIsotopy hu hlip hk).toContMDiffMap (t, x) ∈ U := by
  by_contra hn
  have hfix := displacementIsotopy_eq_of_notMem_tsupport hu hlip hk t
    (fun h => hn (hsupp h))
  have heq : (displacementIsotopy hu hlip hk).toContMDiffMap (t, x) = x :=
    ((displacementIsotopy hu hlip hk).isSmoothEmbedding t).isEmbedding.injective hfix
  exact hn (heq.symm ▸ hx)

variable [FiniteDimensional ℝ V]

/-- F l.587-598: realize a compactly supported small displacement on any compact
portion of an embedded surface by a compactly supported ambient motion. The whole
motion fixes the complement of `U`, so any collars and cut faces there stay fixed.
The formula uses a stationary smooth change of time and has the prescribed endpoint.
This does not construct a displacement satisfying Morse or projection genericity. -/
theorem exists_relativeDisplacement (hu : ContDiff ℝ ∞ u)
    (hlip : LipschitzWith k u) (hk : k < 1) (hcompact : HasCompactSupport u)
    {U A : Set V} (hU : IsOpen U) (hsupp : tsupport u ⊆ U) (hA : IsCompact A) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∈ A, Φ (t, x) =
        x + (unitInterval.smoothTransition t : ℝ) • u x) ∧
      ∀ t, ∀ x ∉ U, Φ (t, x) = x := by
  obtain ⟨Φ, K, hK, hout, hΦ, hfix⟩ :=
    (displacementIsotopy hu hlip hk).exists_diffeotopy_apply_eq_of_forall_notMem
      (m := (⊤ : ℕ∞)) hcompact hA hU.isClosed_compl
      (fun t x hx => not_not.mpr (displacementIsotopy_mem hu hlip hk hsupp t (hsupp hx)))
      (fun t x _ hx => displacementIsotopy_eq_of_notMem_tsupport hu hlip hk t hx)
      (by simp) (by simp)
  exact ⟨Φ, K, hK, hout, hΦ, hfix⟩

/-- F l.587-598: realize a supplied compactly supported scalar perturbation in a
height direction. The quantitative hypothesis concerns the actual ambient vector
displacement `δ • v`. Its restriction to a surface must still be chosen Morse and
projection-generic by a separate construction. Protected exterior points stay fixed. -/
theorem exists_relativeHeightPerturbation (height : V →L[ℝ] ℝ) (v : V)
    (hv : height v = 1) {δ : V → ℝ} (hδ : ContDiff ℝ ∞ δ)
    (hlip : LipschitzWith k (fun x => δ x • v)) (hk : k < 1)
    (hcompact : HasCompactSupport δ) {U A : Set V} (hU : IsOpen U)
    (hsupp : tsupport δ ⊆ U) (hA : IsCompact A) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ x ∉ K, Φ (t, x) = x) ∧
      (∀ t, ∀ x ∉ U, Φ (t, x) = x) ∧
      ∀ t, ∀ x ∈ A, height (Φ (t, x)) =
        height x + (unitInterval.smoothTransition t : ℝ) * δ x := by
  obtain ⟨Φ, K, hK, hout, hΦ, hfix⟩ := exists_relativeDisplacement
    (hδ.smul contDiff_const) hlip hk hcompact.smul_right hU
    ((tsupport_smul_subset_left δ (fun _ => v)).trans hsupp) hA
  refine ⟨Φ, K, hK, hout, hfix, fun t x hx => ?_⟩
  have heq : Φ (t, x) = x + (unitInterval.smoothTransition t : ℝ) • (δ x • v) :=
    hΦ t x hx
  simpa only [map_add, map_smul, hv, smul_eq_mul, mul_one] using congrArg height heq

end ExoticS4.Movie
