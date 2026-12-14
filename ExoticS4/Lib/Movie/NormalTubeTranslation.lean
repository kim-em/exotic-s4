/- Smooth translation in ordered normal coordinates (F l.596–598, 1272–1283). -/
module

public import ExoticS4.Lib.Movie.SphericalLinkTubes
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension
import TauCeti.Geometry.Manifold.SmoothIsotopy.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.PartialDiffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
# Smooth normal translations with a full framed neighbourhood

A smooth normal section translates an entire smaller tube, retaining the circle
parameter. Isotopy extension on a closed normal disc will retain the full
ordered defining germ, rather than only the zero set or normal derivative.
This does not assert that the inscribed polygons are normal graphs.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.NormalTubeTranslation

open Set Function TauCeti Manifold
open scoped Manifold ContDiff Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "J" => ModelWithCorners.prod (𝓡 1) 𝓘(ℝ, E2)

/-- Translation by a smooth normal section, without changing the circle
parameter or the order of the normal coordinates (F l.1272–1283). -/
def translation (s : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, E2), E2⟯) (t : ℝ) :
    (Circle × E2) ≃ₘ^∞⟮J, J⟯ (Circle × E2) where
  toEquiv :=
    { toFun := fun x => (x.1, x.2 + t • s x.1)
      invFun := fun x => (x.1, x.2 - t • s x.1)
      left_inv := fun x => Prod.ext rfl (add_sub_cancel_right x.2 _)
      right_inv := fun x => Prod.ext rfl (sub_add_cancel x.2 _) }
  contMDiff_toFun := show ContMDiff J J ∞
    (fun x : Circle × E2 => (x.1, x.2 + t • s x.1)) from
      contMDiff_fst.prodMk (contMDiff_snd.add
        ((contMDiff_const : ContMDiff J 𝓘(ℝ, ℝ) ∞
          (fun _ : Circle × E2 => t)).smul (s.contMDiff.comp contMDiff_fst)))
  contMDiff_invFun := show ContMDiff J J ∞
    (fun x : Circle × E2 => (x.1, x.2 - t • s x.1)) from
      contMDiff_fst.prodMk (contMDiff_snd.sub
        ((contMDiff_const : ContMDiff J 𝓘(ℝ, ℝ) ∞
          (fun _ : Circle × E2 => t)).smul (s.contMDiff.comp contMDiff_fst)))

/-- Evaluate translation in the original product coordinates (F l.1272–1283). -/
@[simp] theorem translation_apply (s : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, E2), E2⟯)
    (t : ℝ) (x : Circle × E2) : translation s t x = (x.1, x.2 + t • s x.1) := rfl

/-- The closed normal disc used for extension lies inside this open tube (F l.596–598). -/
def disc (r : ℝ) : TopologicalSpace.Opens (Circle × E2) :=
  ⟨univ ×ˢ Metric.ball 0 r, isOpen_univ.prod Metric.isOpen_ball⟩

/-- A translated open tube stays within a larger normal disc when its section
has the stated uniform norm bound (F l.596–598). -/
theorem translation_mem {s : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, E2), E2⟯}
    {r R : ℝ} (hs : ∀ z, ‖s z‖ ≤ R - r) (t : unitInterval) (x : disc r) :
    (translation s t x).2 ∈ Metric.ball (0 : E2) R := by
  have ht : ‖(t : ℝ) • s x.val.1‖ ≤ ‖s x.val.1‖ := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1, one_mul] using
      mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg (s x.val.1))
  have hx : ‖x.val.2‖ < r := by
    simpa only [Metric.mem_ball, dist_zero_right] using x.property.2
  change dist (x.val.2 + (t : ℝ) • s x.val.1) 0 < R
  exact (dist_zero_right _).trans_lt ((norm_add_le _ _).trans_lt
    ((add_le_add (le_refl ‖x.val.2‖) ht).trans_lt ((add_lt_add_of_lt_of_le hx (hs _)).trans_eq
      (by ring : r + (R - r) = R))))

/-- A smooth embedding into a coordinate domain remains embedded after applying
its smooth tubular coordinates (F l.596–598). -/
theorem embedding_in_tube {r : ℝ}
    (τ : PartialDiffeomorph J (𝓡 3) (Circle × E2) E3 ∞)
    {f : disc r → Circle × E2} (hf : IsSmoothEmbedding J J ∞ f)
    (hmem : ∀ x, f x ∈ τ.source) : IsSmoothEmbedding J (𝓡 3) ∞ (τ ∘ f) := by
  have hs := τ.contMDiffOn.comp_contMDiff hf.contMDiff hmem
  refine ⟨hs.isImmersion_of_injective_mfderiv (by simp) ?_,
    τ.toOpenPartialHomeomorph.isEmbedding_restrict.comp (hf.isEmbedding.codRestrict τ.source hmem)⟩
  exact fun x => injective_mfderiv_comp
    ((τ.isLocalDiffeomorphAt J (𝓡 3) ∞ (hmem x)).isInvertible_mfderiv (by simp)).injective
    (hf.isImmersion.mfderiv_injective (by simp) x)

/-- The straight-line normal translation is a smooth isotopy of the entire
open smaller tube, with its circle parameters fixed (F l.596–598, 1272–1283). -/
def translationIsotopy (s : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, E2), E2⟯) (r : ℝ) :
    SmoothIsotopy (⟨Subtype.val, contMDiff_subtypeVal⟩ : C^∞⟮J, disc r; J, Circle × E2⟯)
      ⟨fun x => translation s 1 x, (translation s 1).contMDiff.comp contMDiff_subtypeVal⟩ where
  toContMDiffMap := ⟨fun y => (y.2.val.1, y.2.val.2 + (y.1 : ℝ) • s y.2.val.1),
    ((contMDiff_fst.comp contMDiff_subtypeVal).comp contMDiff_snd).prodMk
      (((contMDiff_snd.comp contMDiff_subtypeVal).comp contMDiff_snd).add
        ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).smul
          (s.contMDiff.comp ((contMDiff_fst.comp contMDiff_subtypeVal).comp contMDiff_snd))))⟩
  map_zero_left x := by simp
  map_one_left _x := by rfl
  isSmoothEmbedding t := isSmoothEmbedding_diffeomorph_comp
    (IsSmoothEmbedding.of_opens (disc r)) (translation s t)

/-- A smooth normal section gives an actual smoothly embedded parametrized
circle. Its parameter is the original circle coordinate (F l.1272–1283). -/
theorem normalGraph_embedding
    (τ : PartialDiffeomorph J (𝓡 3) (Circle × E2) E3 ∞)
    (s : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, E2), E2⟯)
    (hmem : ∀ z, (z, s z) ∈ τ.source) :
    IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (fun z => τ (z, s z)) :=
  τ.isSmoothEmbedding_graph s.contMDiff (by simp) hmem

/-- Translating a smaller tube inside the coordinate domain gives smooth
embeddings at every time (F l.596–598). -/
theorem translatedEmbedding {r R : ℝ}
    (τ : PartialDiffeomorph J (𝓡 3) (Circle × E2) E3 ∞)
    (s : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, E2), E2⟯)
    (hτ : (disc R : Set (Circle × E2)) ⊆ τ.source)
    (hs : ∀ z, ‖s z‖ ≤ R - r) (t : unitInterval) :
    IsSmoothEmbedding J (𝓡 3) ∞ (fun x : disc r => τ (translation s t x)) :=
  embedding_in_tube τ ((translationIsotopy s r).isSmoothEmbedding t)
    (fun x => hτ ⟨mem_univ _, translation_mem hs t x⟩)

/-- Bundle the moving tube at a fixed time (F l.596–598). -/
def translatedMap {r R : ℝ}
    (τ : PartialDiffeomorph J (𝓡 3) (Circle × E2) E3 ∞)
    (s : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, E2), E2⟯)
    (hτ : (disc R : Set (Circle × E2)) ⊆ τ.source)
    (hs : ∀ z, ‖s z‖ ≤ R - r) (t : unitInterval) : C^∞⟮J, disc r; 𝓡 3, E3⟯ :=
  ⟨fun x => τ (translation s t x), (translatedEmbedding τ s hτ hs t).contMDiff⟩

/-- A smooth isotopy of a whole smaller tube in the actual ambient three-space,
with straight-line normal coordinates (F l.596–598, 1272–1283). -/
def tubeIsotopy {r R : ℝ}
    (τ : PartialDiffeomorph J (𝓡 3) (Circle × E2) E3 ∞)
    (s : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, E2), E2⟯)
    (hτ : (disc R : Set (Circle × E2)) ⊆ τ.source)
    (hs : ∀ z, ‖s z‖ ≤ R - r) :
    SmoothIsotopy (translatedMap τ s hτ hs 0) (translatedMap τ s hτ hs 1) where
  toContMDiffMap := ⟨fun y => τ ((translationIsotopy s r).toContMDiffMap y),
    τ.contMDiffOn.comp_contMDiff (translationIsotopy s r).contMDiff
      (fun y => hτ ⟨mem_univ _, translation_mem hs y.1 y.2⟩)⟩
  map_zero_left _x := rfl
  map_one_left _x := rfl
  isSmoothEmbedding t := translatedEmbedding τ s hτ hs t

/-- Include a closed normal disc into a larger open tube (F l.596–598). -/
def closedDiscMap {a r : ℝ} (har : a < r) :
    Circle × Metric.closedBall (0 : E2) a → disc r :=
  fun x => ⟨(x.1, x.2.val), mem_univ _, Metric.closedBall_subset_ball har x.2.property⟩

/-- The closed normal disc is a compact subset of the open tube (F l.596–598). -/
theorem compact_closedDisc {a r : ℝ} (har : a < r) :
    IsCompact (range (closedDiscMap har)) := by
  exact isCompact_range ((continuous_fst.prodMk
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)

/-- Extend the explicit normal translation on an entire closed disc to a
compactly supported ambient diffeotopy fixing the complement of the original
tube. The formula retains the full ordered normal germ (F l.1272–1283). -/
theorem exists_relativeTranslation {a r R : ℝ} (har : a < r)
    (τ : PartialDiffeomorph J (𝓡 3) (Circle × E2) E3 ∞)
    (s : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, E2), E2⟯)
    (hτ : (disc R : Set (Circle × E2)) ⊆ τ.source)
    (hs : ∀ z, ‖s z‖ ≤ R - r) :
    ∃ Φ : Diffeotopy (𝓡 3) ∞ E3, ∃ K : Set E3, IsCompact K ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      (∀ t, ∀ y ∉ τ.target, Φ (t, y) = y) ∧
      ∀ t z v, ‖v‖ ≤ a → Φ (t, τ (z, v)) =
        τ (z, v + (unitInterval.smoothTransition t : ℝ) • s z) := by
  obtain ⟨Φ, K, hK, hout, hΦ, hfix⟩ :=
    (tubeIsotopy τ s hτ hs).exists_diffeotopy_apply_eq_of_forall_notMem
      (m := (⊤ : ℕ∞)) (compact_closedDisc har) (compact_closedDisc har)
      τ.open_target.isClosed_compl
      (fun t x _ => notMem_compl_iff.mpr
        (τ.map_source (hτ ⟨mem_univ _, translation_mem hs t x⟩)))
      (fun _ _ hx hn => (hn hx).elim) (by simp) (by simp)
  refine ⟨Φ, K, hK, hout, hfix, fun t z v hv => ?_⟩
  have hv' : v ∈ Metric.closedBall (0 : E2) a := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  have h := hΦ t _ (mem_range_self (z, (⟨v, hv'⟩ : Metric.closedBall (0 : E2) a)))
  rw [← SmoothIsotopy.toContMDiffMap_apply] at h
  simpa [translatedMap, tubeIsotopy, translationIsotopy, closedDiscMap] using h

end ExoticS4.Movie.NormalTubeTranslation
