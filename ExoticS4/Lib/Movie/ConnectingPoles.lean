/-
Connecting admissible poles by a smooth path missing the actual labelled link (F l.590–598).
-/
module

public import ExoticS4.Lib.Movie.PolePath
public import TauCeti.Geometry.Manifold.Sard.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Choosing a pole path

In four-space, the intermediate points whose straight segment to a given
pole can meet the cone on the link lie in a null set. Choose an intermediate
point outside the two bad sets, join by two segments, and normalize radially.
A smooth clock stops at the join and on the end bands.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LinkPole

open Set Metric Function TauCeti Real
open scoped Manifold ContDiff Topology

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

local notation "Sphere" => sphere (0 : E4) 1

/-- Points lying in the span of a pole and some point of the link, or on the
pole line itself. The extra line also handles the empty link. -/
private def badIntermediate (L : FramedLink) (a : E4) : Set E4 :=
  range (fun t : ℝ => t • a) ∪
    range (fun z : (ℝ × ℝ) × linkSupport L => z.1.1 • a + z.1.2 • (z.2 : E4))

private theorem isNullSet_badIntermediate (L : FramedLink) (a : E4) :
    IsNullSet (𝓡 4) (badIntermediate L a) := by
  let := framedLinkChartedSpace L
  let := isManifold_framedLink L
  have hLink : ContMDiff 𝓘(ℝ, Fin 1 → ℝ) (𝓡 4) ∞
      (Subtype.val : linkSupport L → E4) := (isSmoothEmbedding_framedLink L).contMDiff
  have hLine : ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ (fun t : ℝ => t • a) :=
    contMDiff_id.smul contMDiff_const
  have hSpan : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin 1 → ℝ))
      (𝓡 4) ∞ (fun z : (ℝ × ℝ) × linkSupport L => z.1.1 • a + z.1.2 • (z.2 : E4)) :=
    ((contMDiff_fst.comp contMDiff_fst).smul contMDiff_const).add
      ((contMDiff_snd.comp contMDiff_fst).smul (hLink.comp contMDiff_snd))
  exact (hLine.mdifferentiable (by simp) |>.isNullSet_range_of_finrank_lt_finrank (by simp)).union
    (hSpan.mdifferentiable (by simp) |>.isNullSet_range_of_finrank_lt_finrank (by simp))

private theorem segment_avoids_cone {L : FramedLink} {a z : E4} (ha : a ≠ 0)
    (haL : a ∉ L.cone) (hz : z ∉ badIntermediate L a) (s : ℝ) :
    (1 - s) • a + s • z ≠ 0 ∧ (1 - s) • a + s • z ∉ L.cone := by
  by_cases hs : s = 0
  · simpa [hs] using And.intro ha haL
  have hscale : s⁻¹ • ((1 - s) • a + s • z) = (s⁻¹ * (1 - s)) • a + z := by
    rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul]
  constructor
  · intro heq
    apply hz
    refine Or.inl ⟨-(s⁻¹ * (1 - s)), ?_⟩
    rw [heq, smul_zero, eq_comm, add_eq_zero_iff_eq_neg] at hscale
    simpa only [neg_smul, neg_neg] using congrArg Neg.neg hscale
  · intro hcone
    let v := (1 - s) • a + s • z
    have hv : v ≠ 0 := fun hv => L.zero_notMem (hv ▸ hcone)
    let u : linkSupport L := ⟨‖v‖⁻¹ • v,
      (L.smul_mem_cone _ (inv_pos.mpr (norm_pos_iff.mpr hv)) _).mpr hcone,
      mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩
    have hvu : v = ‖v‖ • (u : E4) := by
      simp only [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
    apply hz
    refine Or.inr ⟨((-(s⁻¹ * (1 - s)), s⁻¹ * ‖v‖), u), ?_⟩
    change (-(s⁻¹ * (1 - s))) • a + (s⁻¹ * ‖v‖) • (u : E4) = z
    change s⁻¹ • v = _ at hscale
    rw [hvu, smul_smul] at hscale
    rw [neg_smul, hscale, neg_add_cancel_left]

/-- The two given admissible poles are joined by a globally smooth pole path
avoiding the original spherical link. It is constant before zero and after
one. The path is selected in the link complement, with no assertion that two
selections are homotopic there (F l.590–598, MWW Definition 4.10). -/
theorem exists_smooth_path {L : FramedLink} (p q : LinkPole L) :
    ∃ γ : ℝ → Sphere,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧
      (∀ t ≤ 0, γ t = p.point) ∧ (∀ t ≥ 1, γ t = q.point) ∧
      ∀ t, (γ t : E4) ∉ linkSupport L := by
  obtain ⟨z, hz⟩ := ((isNullSet_badIntermediate L p.point).union
    (isNullSet_badIntermediate L q.point)).dense_compl.nonempty
  have hpz : z ∉ badIntermediate L p.point := fun h => hz (Or.inl h)
  have hqz : z ∉ badIntermediate L q.point := fun h => hz (Or.inr h)
  have hp := segment_avoids_cone (ne_zero_of_mem_unit_sphere p.point)
    (fun hp => p.avoids ⟨hp, p.point.property⟩) hpz
  have hq := segment_avoids_cone (ne_zero_of_mem_unit_sphere q.point)
    (fun hq => q.avoids ⟨hq, q.point.property⟩) hqz
  let a (t : ℝ) := smoothTransition (2 * t)
  let b (t : ℝ) := smoothTransition (2 * t - 1)
  let v (t : ℝ) : E4 := (1 - a t) • (p.point : E4) + (a t - b t) • z + b t • (q.point : E4)
  have hbad (t : ℝ) : v t ≠ 0 ∧ v t ∉ L.cone := by
    rcases le_total t (1/2 : ℝ) with ht | ht
    · have hb : b t = 0 := smoothTransition.zero_of_nonpos (by linarith)
      simpa only [v, hb, sub_zero, zero_smul, add_zero] using hp (a t)
    · have ha : a t = 1 := smoothTransition.one_of_one_le (by linarith)
      have heq : v t = (1 - (1 - b t)) • (q.point : E4) + (1 - b t) • z := by
        simp only [v, ha, sub_self, zero_smul, add_zero, sub_sub_cancel, add_comm]
      rw [heq]
      exact hq (1 - b t)
  have ha : ContDiff ℝ ∞ a := smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hb : ContDiff ℝ ∞ b :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hv : ContDiff ℝ ∞ v :=
    ((((contDiff_const.sub ha).smul contDiff_const).add ((ha.sub hb).smul contDiff_const)).add
      (hb.smul contDiff_const))
  let γ : ℝ → Sphere := fun t => ⟨‖v t‖⁻¹ • v t,
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (hbad t).1)⟩
  refine ⟨γ, ?_, ?_, ?_, ?_⟩
  · have hnorm : ContDiff ℝ ∞ (fun t => ‖v t‖) := hv.norm ℝ (fun t => (hbad t).1)
    have hNormalized := ((hnorm.inv (fun t => norm_ne_zero_iff.mpr (hbad t).1)).smul hv).contMDiff
    exact hNormalized.codRestrict_sphere (fun t => (γ t).property)
  · intro t ht
    have ha₀ : a t = 0 := smoothTransition.zero_of_nonpos (by linarith)
    have hb₀ : b t = 0 := smoothTransition.zero_of_nonpos (by linarith)
    apply Subtype.ext
    simp [γ, v, ha₀, hb₀, norm_eq_of_mem_sphere p.point]
  · intro t ht
    have ha₁ : a t = 1 := smoothTransition.one_of_one_le (by linarith)
    have hb₁ : b t = 1 := smoothTransition.one_of_one_le (by linarith)
    apply Subtype.ext
    simp [γ, v, ha₁, hb₁, norm_eq_of_mem_sphere q.point]
  · intro t h
    exact (hbad t).2 ((L.smul_mem_cone _ (inv_pos.mpr (norm_pos_iff.mpr (hbad t).1)) _).mp h.1)

/-- The two poles admit a specified oriented connecting placement with
stationary end bands, using quaternionic left multiplication for the axes.
The pole avoids the actual link for the entire motion (F l.590–598). -/
theorem exists_connectingPlacement {L : FramedLink} (p q : LinkPole L) :
    ∃ A : PolePlacement (⊤ : TopologicalSpace.Opens ℝ),
      (∀ (t : (⊤ : TopologicalSpace.Opens ℝ)) x, (t : ℝ) ≤ 0 → A.motion (t, x) = (t, x)) ∧
      (∀ (t : (⊤ : TopologicalSpace.Opens ℝ)) x, 1 ≤ (t : ℝ) →
        A.motion (t, x) =
          (t, (PolePlacement.quaternionRotation p.point q.point).unitSphereEquiv x)) ∧
      (∀ (t : (⊤ : TopologicalSpace.Opens ℝ)) x,
        let o := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereOrientation
        Manifold.Orientation.IsOrientationPreservingAt o o (fun y => (A.motion (t, y)).2) x) ∧
      ∀ t, (A.pole p.point t : E4) ∉ linkSupport L := by
  obtain ⟨γ, hγ, hStart, hEnd, hAvoid⟩ := exists_smooth_path p q
  let τ : (⊤ : TopologicalSpace.Opens ℝ) → Sphere := γ ∘ Subtype.val
  let hτ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ τ := hγ.comp contMDiff_subtypeVal
  refine ⟨PolePlacement.ofSpherePath p.point τ hτ, ?_, ?_,
    PolePlacement.ofSpherePath_preserves_orientation p.point τ hτ, ?_⟩
  · exact fun t x ht => PolePlacement.ofSpherePath_returns p.point τ hτ t (hStart t ht) x
  · intro t x ht
    rw [PolePlacement.ofSpherePath_motion, show τ t = q.point from hEnd t ht]
  · intro t
    simpa only [PolePlacement.ofSpherePath_pole, τ, Function.comp_apply] using hAvoid t

end ExoticS4.Movie.LinkPole
