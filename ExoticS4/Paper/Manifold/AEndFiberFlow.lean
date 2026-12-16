/-
A parameter-preserving flow for the A-end germ comparison.
-/
module

public import ExoticS4.Paper.Manifold.AEndMotions
public import TauCeti.Geometry.Manifold.ContMDiff.Prod
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete

/-!
# Integrating in the comparison parameter while holding the braid time fixed

The time-dependent field on `ℝ × ℂ` has zero first component. Integrating in
the comparison parameter gives a family of plane diffeomorphisms that depends
smoothly on both variables. Exact prescribed disk paths are obtained by
uniqueness of the time-dependent flow (X l.492–495).
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar

/-- Lift a compactly supported parameter-dependent plane field, and integrate
it in the first variable. The first coordinate of the lifted flow stays
constant, so the result is a family of plane diffeomorphisms. An integral path
known on an open interval containing two times agrees with the flow there
(X l.492–495). -/
theorem exists_aEndFiberFlow {X : ℝ → ℝ → ℂ → ℂ} {K : Set (ℝ × ℂ)}
    (hX : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℂ) => X p.1 p.2.1 p.2.2))
    (hK : IsCompact K) (hout : ∀ a t z, (t, z) ∉ K → X a t z = 0) :
    ∃ L : AEndPlaneMotion (ℝ × ℝ),
      (∀ t z, L.atTime (0, t) z = z) ∧
      (∀ a t z, (∀ u, X u t z = 0) → L.atTime (a, t) z = z) ∧
      (∀ {γ : ℝ → ℂ} {l r a t : ℝ}, (0 : ℝ) ∈ Ioo l r → a ∈ Ioo l r →
        (∀ u ∈ Ioo l r, HasDerivAt γ (X u t (γ u)) u) →
        L.atTime (a, t) (γ 0) = γ a) := by
  let I := 𝓘(ℝ, ℝ × ℂ)
  let Y (a : ℝ) (p : ℝ × ℂ) : TangentSpace I p := (0, X a p.1 p.2)
  have hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × (ℝ × ℂ) => (⟨p.2, Y p.1 p.2⟩ : TangentBundle I (ℝ × ℂ))) := by
    have hV : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞
        (fun p : ℝ × (ℝ × ℂ) => ((0 : ℝ), X p.1 p.2.1 p.2.2)) :=
      contMDiff_prod_modelWithCornersSelf_iff.mpr (contDiff_const.prodMk hX).contMDiff
    have hp := contMDiff_snd.prodMk hV
    rw [chartedSpaceSelf_prod (H := ℝ × ℂ) (H' := ℝ × ℂ)] at hp
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := I)).comp hp
  have hY₁ := hY.of_le (m := 1) (by simp)
  have hYout (a : ℝ) (p : ℝ × ℂ) (hp : p ∉ K) : Y a p = 0 := by
    change (0, X a p.1 p.2) = (0, 0)
    rw [hout a p.1 p.2 hp]
  have hcomplete := isCompleteVectorField_timeDependentSuspensionField hY₁ hK hYout
  have hfst (a b : ℝ) (p : ℝ × ℂ) :
      (timeDependentFlowOf Y a b p).1 = p.1 := by
    have hd (v : ℝ) : HasDerivAt (fun u => (timeDependentFlowOf Y a u p).1) 0 v := by
      have hdom : ((a, v), p) ∈ timeDependentFlowDomain Y :=
        mem_timeDependentFlowDomain.mpr (hcomplete.mem_flowDomain (v - a) (a, p))
      have hflow := hasMFDerivAt_timeDependentFlowOf hY₁ hdom
      have hh := (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp v hflow.hasFDerivAt
      convert hh.hasDerivAt using 1
      · rfl
      · change 0 = (1 : ℝ) * 0
        simp
    simpa only [timeDependentFlowOf_self] using
      is_const_of_deriv_eq_zero (fun v => (hd v).differentiableAt) (fun v => (hd v).deriv) b a
  have hsmooth : ContDiff ℝ ∞
      (fun p : (ℝ × ℝ) × (ℝ × ℂ) => timeDependentFlowOf Y p.1.1 p.1.2 p.2) :=
    (contMDiff_prod_modelWithCornersSelf_iff.mp
      (contMDiff_prod_prod_modelWithCornersSelf_iff.mp
        (contMDiff_timeDependentFlowOf hcomplete (by simp) hY))).contDiff
  have hforward : ContDiff ℝ ∞
      (fun p : (ℝ × ℝ) × ℂ => (timeDependentFlowOf Y 0 p.1.1 (p.1.2, p.2)).2) :=
    contDiff_snd.comp (hsmooth.comp
      ((contDiff_const.prodMk (contDiff_fst.comp contDiff_fst)).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
  have hinverse : ContDiff ℝ ∞
      (fun p : (ℝ × ℝ) × ℂ => (timeDependentFlowOf Y p.1.1 0 (p.1.2, p.2)).2) :=
    contDiff_snd.comp (hsmooth.comp
      (((contDiff_fst.comp contDiff_fst).prodMk contDiff_const).prodMk
        ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)))
  let L : AEndPlaneMotion (ℝ × ℝ) :=
    { atTime p :=
        { toFun z := (timeDependentFlowOf Y 0 p.1 (p.2, z)).2
          invFun z := (timeDependentFlowOf Y p.1 0 (p.2, z)).2
          left_inv z := by
            have heq : (p.2, (timeDependentFlowOf Y 0 p.1 (p.2, z)).2) =
                timeDependentFlowOf Y 0 p.1 (p.2, z) := Prod.ext (hfst 0 p.1 (p.2, z)).symm rfl
            dsimp only
            rw [heq, timeDependentFlowOf_trans hcomplete hY₁, timeDependentFlowOf_self]
          right_inv z := by
            have heq : (p.2, (timeDependentFlowOf Y p.1 0 (p.2, z)).2) =
                timeDependentFlowOf Y p.1 0 (p.2, z) := Prod.ext (hfst p.1 0 (p.2, z)).symm rfl
            dsimp only
            rw [heq, timeDependentFlowOf_trans hcomplete hY₁, timeDependentFlowOf_self]
          contMDiff_toFun := (hforward.comp (contDiff_const.prodMk contDiff_id)).contMDiff
          contMDiff_invFun := (hinverse.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
      smooth := hforward
      smooth_symm := hinverse }
  refine ⟨L, ?_, ?_, ?_⟩
  · intro t z
    change (timeDependentFlowOf Y 0 0 (t, z)).2 = z
    rw [timeDependentFlowOf_self]
  · intro a t z hz
    change (timeDependentFlowOf Y 0 a (t, z)).2 = z
    have hYfix (u : ℝ) : Y u (t, z) = 0 := by
      change (0, X u t z) = (0, 0)
      rw [hz u]
    rw [timeDependentFlowOf_eq_self_of_forall_eq_zero hY₁ hYfix]
  · intro γ l r a t h₀ ha hγ
    have heq : timeDependentFlowOf Y 0 a (t, γ 0) = (t, γ a) :=
      timeDependentFlowOf_eq_of_hasMFDerivAt hY₁ (γ := fun u => (t, γ u))
        (fun u hu => ((hasDerivAt_const u t).prodMk (hγ u hu)).hasFDerivAt.hasMFDerivAt) h₀ ha
    exact congrArg Prod.snd heq

end ExoticS4.KnotBar
