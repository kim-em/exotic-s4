/-
Quantitative relative link interpolation (F l.582–586, 596–601).
-/
module

public import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Basic
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Relative stability of parametrized links

A displacement given on the source, with chord and tangent error strictly less
than the original embedding, has an explicit straight-line isotopy. Compact
relative motions extend to compactly supported ambient diffeotopies. These
criteria control all components at once, including chords joining distinct
components. No ambient extension of the displacement is assumed.

The estimates are explicit hypotheses. Constructing their uniform margin from
finite-atlas `C¹` closeness, and applying this to an actual polygon rounding,
remain separate steps in F l.582–586 and 596–601.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti Manifold
open scoped Manifold ContDiff Topology

section Chords

variable {A V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A displacement small on all chords preserves injectivity throughout the
straight-line interpolation. This includes mixed-component separation. -/
theorem injective_add_smul_of_chord_bound {f u : A → V}
    (hf : Injective f) {c t : ℝ} (hc : c < 1) (ht : ‖t‖ ≤ 1)
    (hsmall : ∀ x y, ‖u x - u y‖ ≤ c * ‖f x - f y‖) :
    Injective (fun x => f x + t • u x) := by
  intro x y hxy
  have heq : f x - f y = t • (u y - u x) := by
    simpa only [smul_sub, sub_eq_sub_iff_add_eq_add, add_comm] using hxy
  have hle : ‖f x - f y‖ ≤ c * ‖f x - f y‖ :=
    (congrArg norm heq).le.trans ((norm_smul t (u y - u x)).le.trans
      ((mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans
        ((one_mul _).le.trans (by simpa only [norm_sub_rev] using hsmall x y))))
  have hz : ‖f x - f y‖ = 0 := by nlinarith [norm_nonneg (f x - f y)]
  exact hf (sub_eq_zero.mp (norm_eq_zero.mp hz))

/-- The same estimate on tangent vectors preserves injectivity of the differential. -/
theorem injective_add_smul_of_linear_bound {D : Type*}
    [AddCommGroup D] [TopologicalSpace D] [Module ℝ D] (f u : D →L[ℝ] V)
    (hf : Injective f) {c t : ℝ} (hc : c < 1) (ht : ‖t‖ ≤ 1)
    (hsmall : ∀ v, ‖u v‖ ≤ c * ‖f v‖) :
    Injective (f + t • u) := by
  change Injective (fun v => f v + t • u v)
  exact injective_add_smul_of_chord_bound (f := fun v => f v) (u := fun v => u v)
    hf hc ht (fun v w => by simpa only [map_sub] using hsmall (v - w))

end Chords

section Manifold

variable {E V H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]

/-- Quantitative embedding stability for a displacement on the source itself.
The chord bound prevents global collisions; the differential bound preserves
immersion. Both hold uniformly for every interpolation time. -/
theorem isSmoothEmbedding_add_smul_of_bounds
    {f u : M → V} (hf : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) {c t : ℝ} (hc : c < 1) (ht : ‖t‖ ≤ 1)
    (hchord : ∀ x y, ‖u x - u y‖ ≤ c * ‖f x - f y‖)
    (htangent : ∀ x v, ‖mvfderiv I u x v‖ ≤
      c * ‖mvfderiv I f x v‖) :
    IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (fun x => f x + t • u x) := by
  have hs : ContMDiff I 𝓘(ℝ, V) ∞ (fun x => f x + t • u x) :=
    hf.contMDiff.add ((contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => t)).smul hu)
  refine ⟨hs.isImmersion_of_injective_mfderiv (by simp) ?_,
    (hs.continuous.isClosedEmbedding
      (injective_add_smul_of_chord_bound hf.isEmbedding.injective hc ht hchord)).isEmbedding⟩
  intro x
  rw [← injective_mvfderiv_iff]
  change Injective (mvfderiv I (f + t • u) x)
  rw [mvfderiv_add (hf.contMDiff.mdifferentiableAt (by simp))
    ((hu.mdifferentiableAt (by simp)).const_smul t), mvfderiv_const_smul_field]
  exact injective_add_smul_of_linear_bound _ _
    (injective_mvfderiv_iff.mpr (hf.isImmersion.mfderiv_injective (by simp) x))
    hc ht (htangent x)

/-- The actual straight-line isotopy supplied by the source chord and tangent
bounds. No isotopy, local template, or ambient extension is supplied as input. -/
def linkDisplacementIsotopy
    {f u : M → V} (hf : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) {c : ℝ} (hc : c < 1)
    (hchord : ∀ x y, ‖u x - u y‖ ≤ c * ‖f x - f y‖)
    (htangent : ∀ x v, ‖mvfderiv I u x v‖ ≤ c * ‖mvfderiv I f x v‖) :
    SmoothIsotopy (⟨f, hf.contMDiff⟩ : C^∞⟮I, M; 𝓘(ℝ, V), V⟯)
      ⟨fun x => f x + u x, hf.contMDiff.add hu⟩ where
  toContMDiffMap := ⟨fun p => f p.2 + (p.1 : ℝ) • u p.2,
    (hf.contMDiff.comp contMDiff_snd).add
      ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).smul (hu.comp contMDiff_snd))⟩
  map_zero_left x := by simp
  map_one_left x := by simp
  isSmoothEmbedding t := by
    change IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (fun x => f x + (t : ℝ) • u x)
    exact isSmoothEmbedding_add_smul_of_bounds hf hu hc
      (by simpa only [Real.norm_eq_abs, abs_of_nonneg t.property.1] using t.property.2)
      hchord htangent

/-- The source isotopy retains its explicit displacement formula. -/
@[simp] theorem linkDisplacementIsotopy_apply
    {f u : M → V} (hf : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) {c : ℝ} (hc : c < 1)
    (hchord : ∀ x y, ‖u x - u y‖ ≤ c * ‖f x - f y‖)
    (htangent : ∀ x v, ‖mvfderiv I u x v‖ ≤ c * ‖mvfderiv I f x v‖)
    (t : unitInterval) (x : M) :
    (linkDisplacementIsotopy hf hu hc hchord htangent).toContMDiffMap (t, x) =
      f x + (t : ℝ) • u x := rfl

/-- F l.596–601: source-level small perturbations extend to a compactly
supported ambient diffeotopy fixing a closed protected set. The explicit distance
margin keeps the entire moving support away from that set. Thus prescribed
boundary collars can be protected as closed subsets of the ambient space. -/
theorem exists_relativeLinkDisplacement
    {f u : M → V} (hf : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f)
    (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) {c : ℝ} (hc : c < 1)
    (hchord : ∀ x y, ‖u x - u y‖ ≤ c * ‖f x - f y‖)
    (htangent : ∀ x v, ‖mvfderiv I u x v‖ ≤ c * ‖mvfderiv I f x v‖)
    {C : Set V} (hC : IsClosed C)
    (hclear : ∀ x ∈ tsupport u, ∀ y ∈ C, ‖u x‖ < dist (f x) y) :
    ∃ Φ : Diffeotopy 𝓘(ℝ, V) ∞ V, ∃ K : Set V, IsCompact K ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t, ∀ y ∈ C, Φ (t, y) = y) ∧
      (∀ t x, Φ (t, f x) = f x + (unitInterval.smoothTransition t : ℝ) • u x) ∧
      ∀ x, Φ.final (f x) = f x + u x := by
  have havoid (t : unitInterval) (x : M) (hx : x ∈ tsupport u) :
      f x + (t : ℝ) • u x ∉ C := by
    intro hy
    have hlt := hclear x hx _ hy
    rw [dist_self_add_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1] at hlt
    exact (not_lt_of_ge (mul_le_of_le_one_left (norm_nonneg _) t.property.2)) hlt
  obtain ⟨Φ, K, hK, hout, hΦ, hfix⟩ :=
    (linkDisplacementIsotopy hf hu hc hchord htangent).exists_diffeotopy_apply_eq_of_forall_notMem
      (m := (⊤ : ℕ∞)) (isClosed_tsupport u).isCompact isCompact_univ hC
      (fun t x hx => havoid t x hx)
      (fun t x _ hx => by
        change f x + (t : ℝ) • u x = f x
        simp only [image_eq_zero_of_notMem_tsupport hx, smul_zero, add_zero])
      (by simp) (by simp)
  have hform (t : unitInterval) (x : M) :
      Φ (t, f x) = f x + (unitInterval.smoothTransition t : ℝ) • u x :=
    hΦ t x (mem_univ x)
  refine ⟨Φ, K, hK, hout, hfix, hform, fun x => ?_⟩
  simpa only [Diffeotopy.final_apply, Set.Icc.coe_one,
    unitInterval.smoothTransition_one, one_smul] using hform 1 x

end Manifold

end ExoticS4.Movie
