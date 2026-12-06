module

public import ExoticS4.Lib.Movie.ProjectionBranch
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.Calculus.Morse.Splitting
import TauCeti.Analysis.Calculus.Morse.CriticalPointContinuation

/-!
# The reduced MM7 height normal form

F l.599–601 and S8 §5.1. Work on the unordered double-point chart with
outer parameter `s` and boundary coordinate `ξ`. The hypotheses are on a
smooth extension of its height across `ξ=0`. TauCeti supplies a smooth
vertical critical section and a parametric Morse chart. Recenter the fibre
chart at the boundary and use the mixed derivative to invert the parameter.
-/

@[expose] public noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace ExoticS4.Movie.ProjectionBranch.MM7

/-- The reduced branch height admits a smooth completed square at its vertical
critical point. This construction can be shifted back to the boundary `ξ=0`. -/
private theorem exists_reduced_height_square {h : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : W ∈ 𝓝 0) (hsmooth : ContDiffOn ℝ ∞ h W)
    (hcrit : fderiv ℝ (fun v => h (0, v)) 0 = 0)
    (hH : (fderiv ℝ (fderiv ℝ (fun v => h (0, v))) 0).IsInvertible) :
    ∃ (a : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (ε : ℝ),
      v 0 = 0 ∧ (ε = 1 ∨ ε = -1) ∧ (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ v z) ∧
      deriv (fun ξ => v (0, ξ)) 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), h z = a z.1 + ε * v z ^ 2 := by
  obtain ⟨c, U, hU, h0U, hc0, hc, -, hcCrit, -⟩ :=
    TauCeti.exists_vertical_critical_section_of_contDiffOn (n := ∞)
      (W := W) hW hsmooth hcrit hH (by simp)
  have hHc : (fderiv ℝ (fderiv ℝ (fun v => h (0, v))) (c 0)).IsInvertible := by
    simpa only [hc0] using hH
  obtain ⟨ψ, U', V, hU', hV, h0U', h0V, -, hsource, -, hψfst, hcenter, -, hψ, hψinv, heq⟩ :=
    TauCeti.exists_normalized_splitting_chart_of_contDiffOn (n := ⊤)
      (W := W) (by rw [hc0]; exact hW) hsmooth hU h0U
      hc hcCrit hHc (by simp)
  have h0ψ : (0 : ℝ × ℝ) ∈ ψ.source := by
    rw [hsource]
    exact ⟨h0U', by simpa [hc0] using h0V⟩
  let : Unique (Fin (Module.finrank ℝ ℝ)) := by
    simpa only [Module.finrank_self] using (inferInstance : Unique (Fin 1))
  let i : Fin (Module.finrank ℝ ℝ) := default
  let v (z : ℝ × ℝ) : ℝ := (ψ z).2 i
  let ε : ℝ := if i.val < TauCeti.morseIndex (fun x => h (0, x)) (c 0) then -1 else 1
  have hψ0 : ψ (0 : ℝ × ℝ) = (0, 0) := by
    change ψ (0, 0) = (0, 0)
    simpa only [hc0] using hcenter 0
  refine ⟨fun s => h (s, c s), v, ε, by simp [v, hψ0], by dsimp [ε]; split_ifs <;> simp, ?_, ?_, ?_⟩
  · filter_upwards [ψ.open_source.mem_nhds h0ψ] with z hz
    exact (EuclideanSpace.proj i).contDiff.contDiffAt.comp z
      (hψ.contDiffAt (ψ.open_source.mem_nhds hz)).snd
  · have hψD := ((hψ.contDiffAt (ψ.open_source.mem_nhds h0ψ)).differentiableAt
      (by simp)).hasFDerivAt
    have hξ : HasDerivAt (fun ξ : ℝ => ((0 : ℝ), ξ)) ((0 : ℝ), 1) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)
    have hline := hψD.comp_hasDerivAt 0 hξ
    let w := fderiv ℝ ψ (0 : ℝ × ℝ) (0, 1)
    have hw₁ : w.1 = 0 := by
      have hfst := (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivAt 0 hline
      exact (hfst.congr_of_eventuallyEq (Eventually.of_forall fun ξ =>
        (hψfst (0, ξ)).symm)).unique (hasDerivAt_const 0 0)
    have hv' : HasDerivAt (fun ξ => v (0, ξ)) (w.2 i) 0 := by
      exact ((EuclideanSpace.proj i).hasFDerivAt (x := (ψ (0, 0)).2)).comp_hasDerivAt 0 hline.snd
    intro hz
    have hw₂ : w.2 = 0 := by
      ext j
      rw [Subsingleton.elim j i]
      exact hv'.deriv.symm.trans hz
    have hinj := (ψ.isInvertible_fderiv_of_contDiffOn hψ hψinv (by simp) h0ψ).injective
    have he : ((0 : ℝ), (1 : ℝ)) = 0 :=
      hinj ((Prod.ext hw₁ hw₂).trans (map_zero _).symm)
    simpa using congrArg Prod.snd he
  · filter_upwards [ψ.open_source.mem_nhds h0ψ] with z hz
    simpa only [Fintype.sum_unique, ε, i, v] using heq z hz

private theorem eventually_boundary_deriv_of_square {h v : ℝ × ℝ → ℝ} {a : ℝ → ℝ} {ε : ℝ}
    (hv : ContDiffAt ℝ ∞ v 0)
    (heq : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), h z = a z.1 + ε * v z ^ 2) :
    ∀ᶠ s in 𝓝 (0 : ℝ),
      deriv (fun ξ => h (s, ξ)) 0 = ε * (2 * v (s, 0) * deriv (fun ξ => v (s, ξ)) 0) := by
  have heq' := heq
  change ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), h z = a z.1 + ε * v z ^ 2 at heq'
  rw [nhds_prod_eq] at heq'
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 heq'
  have hb : ContinuousAt (fun s : ℝ => (s, (0 : ℝ))) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hdiff := hb.eventually (hv.eventually_differentiableAt (by simp))
  filter_upwards [hp, hdiff] with s hs hd
  have hslice : DifferentiableAt ℝ (fun ξ => v (s, ξ)) 0 :=
    hd.comp 0 ((differentiableAt_const s).prodMk differentiableAt_id)
  have hvd := ((hslice.hasDerivAt.pow 2).const_mul ε).const_add (a s)
  have he : (fun ξ => h (s, ξ)) =ᶠ[𝓝 0] fun ξ => a s + ε * v (s, ξ) ^ 2 :=
    hq.mono fun ξ hξ => hpq hs hξ
  simpa using (hvd.congr_of_eventuallyEq he).deriv

/-- Center the Morse chart at the branch boundary to obtain the reduced MM7
polynomial. Both coordinate functions are smooth with nonzero transverse
derivative, and the inward derivative is positive. -/
theorem exists_reduced_height_normalization {h : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : W ∈ 𝓝 0) (hsmooth : ContDiffOn ℝ ∞ h W)
    (hcrit : fderiv ℝ (fun v => h (0, v)) 0 = 0)
    (hH : (fderiv ℝ (fderiv ℝ (fun v => h (0, v))) 0).IsInvertible)
    (hmix : deriv (fun s => deriv (fun ξ => h (s, ξ)) 0) 0 ≠ 0) :
    ∃ (σ : ℝ → ℝ) (u : ℝ × ℝ → ℝ) (ε : ℝ),
      σ 0 = 0 ∧ (∀ s, u (s, 0) = 0) ∧ (ε = 1 ∨ ε = -1) ∧
      (∀ᶠ s in 𝓝 0, ContDiffAt ℝ ∞ σ s) ∧ (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ u z) ∧
      deriv σ 0 ≠ 0 ∧ 0 < deriv (fun ξ => u (0, ξ)) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), h z - h (z.1, 0) = ε * reducedHeight (σ z.1, u z) := by
  obtain ⟨a, v, ε, hv0, hε, hvNear, hvξ, heq⟩ :=
    exists_reduced_height_square hW hsmooth hcrit hH
  have hv := hvNear.self_of_nhds
  let boundary (s : ℝ) : ℝ × ℝ := (s, 0)
  let boundaryPoint (z : ℝ × ℝ) : ℝ × ℝ := (z.1, 0)
  let d := deriv (fun ξ => v (0, ξ)) 0
  let sign : ℝ := if 0 < d then 1 else -1
  let σ (s : ℝ) := sign * (-2 * v (boundary s))
  let u (z : ℝ × ℝ) := sign * (v z - v (boundaryPoint z))
  have hb : ContDiff ℝ ∞ boundary := contDiff_id.prodMk contDiff_const
  have hb' : ContDiff ℝ ∞ boundaryPoint := contDiff_fst.prodMk contDiff_const
  have hvb := hv.comp (f := boundary) 0 hb.contDiffAt
  have hDb : HasDerivAt (fun s => v (s, 0)) (deriv (fun s => v (s, 0)) 0) 0 :=
    (hvb.differentiableAt (by simp)).hasDerivAt
  have hvD := hv.contDiffAt_deriv_snd (m := 1) (by simp)
  have hDξ : DifferentiableAt ℝ (fun s => deriv (fun ξ => v (s, ξ)) 0) 0 :=
    (hvD.comp (f := boundary) 0 (hb.of_le (by simp)).contDiffAt).differentiableAt (by simp)
  have hDb_ne : deriv (fun s => v (s, 0)) 0 ≠ 0 := by
    intro hz
    apply hmix
    have hd := ((((hDb.const_mul 2).mul hDξ.hasDerivAt).const_mul ε).congr_of_eventuallyEq
      (eventually_boundary_deriv_of_square hv heq)).deriv
    have hv00 : v (0, 0) = 0 := hv0
    simpa [hz, hv00] using hd
  have hsign : sign ^ 2 = 1 := by dsimp [sign]; split_ifs <;> norm_num
  have hσ0 : σ 0 = 0 := by change sign * (-2 * v 0) = 0; rw [hv0, mul_zero, mul_zero]
  refine ⟨σ, u, ε, hσ0, fun s => by simp [u, boundaryPoint], hε, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hb.continuous.continuousAt.eventually hvNear] with s hs
    exact contDiffAt_const.mul (contDiffAt_const.mul (hs.comp s hb.contDiffAt))
  · filter_upwards [hvNear, hb'.continuous.continuousAt.eventually hvNear] with z hz hz'
    exact contDiffAt_const.mul (hz.sub (hz'.comp z hb'.contDiffAt))
  · rw [((hDb.const_mul (-2)).const_mul sign).deriv]
    have hs : sign ≠ 0 := by intro hz; simp [hz] at hsign
    exact mul_ne_zero hs (mul_ne_zero (by norm_num) hDb_ne)
  · have HV := hv.comp (f := fun ξ : ℝ => ((0 : ℝ), ξ)) 0
      (contDiffAt_const.prodMk contDiffAt_id)
    have hd : HasDerivAt (fun ξ => v (0, ξ)) d 0 :=
      (HV.differentiableAt (by simp)).hasDerivAt
    rw [((hd.sub_const (v (0, 0))).const_mul sign).deriv]
    dsimp [sign]
    split_ifs with h
    · simpa using h
    · have hd_ne : d ≠ 0 := hvξ
      simpa using neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hd_ne)
  · filter_upwards [heq, hb'.continuous.continuousAt.eventually heq] with z hz hz'
    change h (z.1, 0) = a z.1 + ε * v (z.1, 0) ^ 2 at hz'
    rw [hz, hz']
    unfold σ u boundary boundaryPoint reducedHeight
    ring_nf
    nlinarith [congrArg (fun k => ε * k * (v z ^ 2 - v (z.1, 0) ^ 2)) hsign]

/-- The branch-preserving scalar coordinates have a smooth local inverse on the
resolved parameter/height chart. The outer parameter only depends on the
original outer parameter. -/
theorem exists_reduced_height_chart {h : ℝ × ℝ → ℝ} {W : Set (ℝ × ℝ)}
    (hW : W ∈ 𝓝 0) (hsmooth : ContDiffOn ℝ ∞ h W)
    (hcrit : fderiv ℝ (fun v => h (0, v)) 0 = 0)
    (hH : (fderiv ℝ (fderiv ℝ (fun v => h (0, v))) 0).IsInvertible)
    (hmix : deriv (fun s => deriv (fun ξ => h (s, ξ)) 0) 0 ≠ 0) :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (σ : ℝ → ℝ) (ε : ℝ),
      0 ∈ e.source ∧ e 0 = 0 ∧
      (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ e z) ∧ (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ e.symm z) ∧
      (∀ z, (e z).1 = σ z.1) ∧ (∀ s, (e (s, 0)).2 = 0) ∧
      0 < deriv (fun ξ => (e (0, ξ)).2) 0 ∧ (ε = 1 ∨ ε = -1) ∧
      ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), h z - h (z.1, 0) = ε * reducedHeight (e z) := by
  obtain ⟨σ, u, ε, hσ0, hu0, hε, hσNear, huNear, hσ', hu', heq⟩ :=
    exists_reduced_height_normalization hW hsmooth hcrit hH hmix
  let G (z : ℝ × ℝ) := (σ z.1, u z)
  have hσ := hσNear.self_of_nhds
  have hu := huNear.self_of_nhds
  have hGNear : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ G z := by
    filter_upwards [continuous_fst.continuousAt.eventually hσNear, huNear] with z hz hz'
    exact (hz.comp z contDiffAt_fst).prodMk hz'
  have hG := hGNear.self_of_nhds
  let D := fderiv ℝ G (0 : ℝ × ℝ)
  let a := deriv σ 0
  let b := deriv (fun ξ => u (0, ξ)) 0
  have hGD := (hG.differentiableAt (by simp)).hasFDerivAt
  have hA : D (1, 0) = (a, 0) := by
    have hs : HasDerivAt (fun s : ℝ => (s, (0 : ℝ))) (1, 0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)
    have ha : HasDerivAt (fun s => G (s, 0)) (a, 0) 0 := by
      simpa only [G, hu0] using ((hσ.differentiableAt (by simp)).hasDerivAt.prodMk
        (hasDerivAt_const 0 (0 : ℝ)))
    exact (hGD.comp_hasDerivAt_of_eq 0 hs rfl).unique ha
  have hB : D (0, 1) = (0, b) := by
    have hξ : HasDerivAt (fun ξ : ℝ => ((0 : ℝ), ξ)) (0, 1) 0 :=
      (hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0)
    have hb : HasDerivAt (fun ξ => G (0, ξ)) (0, b) 0 := by
      exact (hasDerivAt_const 0 (σ 0)).prodMk
        ((hu.comp (f := fun ξ : ℝ => ((0 : ℝ), ξ)) 0
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
    exact (hGD.comp_hasDerivAt 0 hξ).unique hb
  have hD (z : ℝ × ℝ) : D z = (a * z.1, b * z.2) := by
    have hz : z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    calc
      D z = D (z.1 • (1, 0) + z.2 • (0, 1)) := congrArg D hz
      _ = (a * z.1, b * z.2) := by
        rw [map_add, map_smul, map_smul, hA, hB]
        simp [mul_comm]
  let invD : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hInvert : D.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := invD)
    all_goals ext <;> simp [invD, hD, show a ≠ 0 from hσ', show b ≠ 0 from ne_of_gt hu']
  obtain ⟨L, hL⟩ := hInvert
  have hL' : HasFDerivAt G L.toContinuousLinearMap 0 := hL.symm ▸ hGD
  let e := hG.toOpenPartialHomeomorph G hL' (by simp)
  have hG0 : G 0 = 0 := Prod.ext hσ0 (hu0 0)
  have hsource : 0 ∈ e.source := hG.mem_toOpenPartialHomeomorph_source hL' (by simp)
  have htarget : 0 ∈ e.target := hG0 ▸ e.map_source hsource
  have he0 : e 0 = 0 := hG0
  have hsymm0 : e.symm 0 = 0 :=
    (congrArg e.symm he0.symm).trans (e.left_inv hsource)
  have hnear : ∀ᶠ z in 𝓝 0, (fderiv ℝ G z).IsInvertible :=
    (hG.continuousAt_fderiv (by simp)).eventually
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨L, hL⟩)
  have hinvNear : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ e.symm z := by
    have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by
      simpa only [hsymm0] using (e.symm.continuousAt htarget).tendsto
    filter_upwards [e.open_target.mem_nhds htarget, ht.eventually hGNear, ht.eventually hnear]
      with z hz hz' ⟨A, hA⟩
    exact e.contDiffAt_symm hz (hA.symm ▸ (hz'.differentiableAt (by simp)).hasFDerivAt) hz'
  exact ⟨e, σ, ε, hsource, hG0, hGNear, hinvNear, fun _ => rfl, hu0, hu', hε, heq⟩

end ExoticS4.Movie.ProjectionBranch.MM7
