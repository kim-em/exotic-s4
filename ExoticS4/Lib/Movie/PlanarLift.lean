/-
Depth-bounded ambient lifts of planar paths (F l.582–586, 596–601).
-/
module

public import ExoticS4.Lib.Movie.GermTransport
public import TauCeti.Geometry.Manifold.Instances.Icc

/-!
# Supported planar paths in the spatial chart

The spatial coordinates are depth followed by two planar coordinates. A smooth
cutoff in depth lifts the specified planar path on the entire active depth band
and makes the lift stationary far from that band. The lift preserves crossing
fibers and depth order in the band, and transports the full defining map by
pullback. Identifying the recut expressions with the endpoint tangles and
computing their signed cylinders are separate geometric realization obligations.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Manifold ContDiff Topology

variable (Φ : Diffeotopy 𝓘(ℝ, E2) ∞ E2)

/-- Lift a planar diffeotopy to the spatial chart by using a depth-dependent clock
(F l.582–586). Its inverse uses the same clock, since depth stays fixed. -/
def planarDepthLift {cutoff : ℝ → unitInterval}
    (hcutoff : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ cutoff) :
    Diffeotopy (𝓘(ℝ).prod 𝓘(ℝ, E2)) ∞ (ℝ × E2) := by
  let timeAndPoint := fun p : unitInterval × (ℝ × E2) =>
    (p.1 * cutoff p.2.1, p.2.2)
  have htime : ContMDiff ((𝓡∂ 1).prod (𝓘(ℝ).prod 𝓘(ℝ, E2)))
      ((𝓡∂ 1).prod 𝓘(ℝ, E2)) ∞ timeAndPoint := by
    exact (((contMDiff_mul (I := 𝓡∂ 1) (n := ω)).of_le (by simp : ∞ ≤ ω)).comp
      (contMDiff_fst.prodMk (hcutoff.comp (contMDiff_fst.comp contMDiff_snd)))).prodMk
        (contMDiff_snd.comp contMDiff_snd)
  exact
    { toDiffeomorph :=
        { toEquiv :=
            { toFun := fun p => (p.1, p.2.1, Φ (timeAndPoint p))
              invFun := fun p => (p.1, p.2.1, Φ.symm (timeAndPoint p))
              left_inv := fun p => Prod.ext rfl (Prod.ext rfl
                (Φ.symm_apply_mk_apply (p.1 * cutoff p.2.1) p.2.2))
              right_inv := fun p => Prod.ext rfl (Prod.ext rfl
                (Φ.apply_mk_symm_apply (p.1 * cutoff p.2.1) p.2.2)) }
          contMDiff_toFun := contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
            (Φ.contMDiff.comp htime))
          contMDiff_invFun := contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
            (Φ.symm.contMDiff.comp htime)) }
      fst_apply := fun _ => rfl
      snd_apply_zero' := fun p => by
        change (p.1, Φ (0 * cutoff p.1, p.2)) = p
        simp }

/-- The clock affects planar motion only, and can be set equal to one on the
whole strand neighbourhood (F l.582–586). -/
theorem planarDepthLift_apply {cutoff : ℝ → unitInterval}
    (hcutoff : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ cutoff) (t : unitInterval) (p : ℝ × E2) :
    planarDepthLift Φ hcutoff (t, p) = (p.1, Φ (t * cutoff p.1, p.2)) := rfl

/-- A common compact depth cutoff is one on the full depth band (F l.582–586). -/
private def depthCutoff (a b d : ℝ) : unitInterval :=
  unitInterval.smoothTransition (d - a + 1) * unitInterval.smoothTransition (b - d + 1)

private theorem smooth_depthCutoff (a b : ℝ) :
    ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ (depthCutoff a b) :=
  ((contMDiff_mul (I := 𝓡∂ 1) (n := ω)).of_le (by simp : ∞ ≤ ω)).comp
    (((contMDiff_id.sub contMDiff_const).add contMDiff_const).smoothTransition (by simp) |>.prodMk
      (((contMDiff_const.sub contMDiff_id).add contMDiff_const).smoothTransition (by simp)))

/-- F l.582–586, 596–601: a compactly supported ambient planar path acts on every
strand in the depth band at exactly the same time. The whole lift has explicit
compact support and fixes the cylinder over the protected planar region. The
region can contain separate open collars for all blue ends and the exterior. -/
theorem exists_supportedPlanarLift {K C : Set E2} (hK : IsCompact K)
    (hout : ∀ t x, x ∉ K → Φ (t, x) = x)
    (hfix : ∀ t x, x ∈ C → Φ (t, x) = x) (a b : ℝ) :
    ∃ Ψ : Diffeotopy (𝓘(ℝ).prod 𝓘(ℝ, E2)) ∞ (ℝ × E2),
      (∃ L : Set (ℝ × E2), IsCompact L ∧ ∀ t p, p ∉ L → Ψ (t, p) = p) ∧
      (∀ t p, p.2 ∈ C → Ψ (t, p) = p) ∧
      (∀ t p, (Ψ (t, p)).1 = p.1) ∧
      (∀ t p, p.1 ∈ Icc a b → Ψ (t, p) = (p.1, Φ (t, p.2))) := by
  refine ⟨planarDepthLift Φ (smooth_depthCutoff a b),
    ⟨Icc (a - 1) (b + 1) ×ˢ K, isCompact_Icc.prod hK, ?_⟩,
    fun t p hp => Prod.ext rfl (hfix _ _ hp), fun _ _ => rfl, ?_⟩
  · intro t p hp
    rw [planarDepthLift_apply]
    refine Prod.ext rfl ?_
    rcases not_and_or.mp hp with hd | hx
    · rcases not_and_or.mp hd with hlo | hhi
      · have hzero : unitInterval.smoothTransition (p.1 - a + 1) = 0 :=
          unitInterval.smoothTransition_of_nonpos (by linarith [lt_of_not_ge hlo])
        simp [depthCutoff, hzero]
      · have hzero : unitInterval.smoothTransition (b - p.1 + 1) = 0 :=
          unitInterval.smoothTransition_of_nonpos (by linarith [lt_of_not_ge hhi])
        simp [depthCutoff, hzero]
    · exact hout _ _ hx
  · intro t p hp
    have hlo : unitInterval.smoothTransition (p.1 - a + 1) = 1 :=
      unitInterval.smoothTransition_of_one_le (by linarith [hp.1])
    have hhi : unitInterval.smoothTransition (b - p.1 + 1) = 1 :=
      unitInterval.smoothTransition_of_one_le (by linarith [hp.2])
    simp [planarDepthLift_apply, depthCutoff, hlo, hhi]

/-- The two projected points remain coincident exactly when they were coincident
before the planar path, and their depth order remains the same (F l.582–586). -/
theorem planarLift_crossing {Ψ : Diffeotopy (𝓘(ℝ).prod 𝓘(ℝ, E2)) ∞ (ℝ × E2)}
    {a b : ℝ} (hΨ : ∀ t p, p.1 ∈ Icc a b → Ψ (t, p) = (p.1, Φ (t, p.2)))
    (t : unitInterval) {p q : ℝ × E2} (hp : p.1 ∈ Icc a b) (hq : q.1 ∈ Icc a b) :
    ((Ψ (t, p)).2 = (Ψ (t, q)).2 ∧ (Ψ (t, p)).1 < (Ψ (t, q)).1) ↔
      p.2 = q.2 ∧ p.1 < q.1 := by
  simpa only [hΨ t p hp, hΨ t q hq, ← Diffeotopy.timeSlice_apply] using
    (and_congr ((EquivLike.injective (Φ.timeSlice t)).eq_iff (a := p.2) (b := q.2))
      (Iff.rfl : p.1 < q.1 ↔ p.1 < q.1))

/-- F l.596–598: the ambient path transports the complete defining map at every
point and time, including in the independently protected blue end collars. -/
theorem planarLift_pullback (S : SurfaceData (ℝ × E2))
    (Ψ : Diffeotopy (𝓘(ℝ).prod 𝓘(ℝ, E2)) ∞ (ℝ × E2))
    (t : unitInterval) (p : ℝ × E2) :
    (S.map (Ψ.timeSlice t).toEquiv).f (Ψ (t, p)) = S.f p := by
  rw [← Diffeotopy.timeSlice_apply]
  exact congrArg S.f ((Ψ.timeSlice t).symm_apply_apply p)

end ExoticS4.Movie
