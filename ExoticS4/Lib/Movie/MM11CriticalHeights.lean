module

public import ExoticS4.Lib.Movie.FlagMorseSheet
public import TauCeti.Analysis.Calculus.Morse.Cerf.BirthDeath.Chart
import ExoticS4.Lib.Movie.ProjectionAtlasAdapters
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Physical critical heights at a birth–death

F l.587–601. The rank and cubic tests on the height of the actual family give
the Cerf chart. Its additive constant cancels in the critical-value difference.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily

open Set Filter Function Module TauCeti
open scoped Manifold ContDiff Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M}

private theorem birthDeath_chart_jets {s : ℝ} {p : M} (h : A.IsHeightBirthDeath s p) :
    let f := A.heightInChart p
    let x := chartAt FlagSourcePlane p p
    ContDiffAt ℝ ∞ (uncurry f) (s, x) ∧ fderiv ℝ (f s) x = 0 ∧
      ∃ v, (fderiv ℝ (fderiv ℝ (f s)) x).ker = ℝ ∙ v ∧
        fderiv ℝ (fderiv ℝ (fderiv ℝ (f s))) x v v v * deriv (fun t => fderiv ℝ (f t) x) s v ≠ 0 :=
  let f := A.heightInChart p
  let x := chartAt FlagSourcePlane p p
  let H := fderiv ℝ (fderiv ℝ (f s)) x
  let ⟨hc, v, w, hv, hw, h3, ht⟩ := h
  have hxU := mem_chart_target FlagSourcePlane p
  have hf : ContDiffAt ℝ ∞ (uncurry f) (s, x) :=
    ((contDiffOn_family_chart A.smooth p).fst.snd.snd).contDiffAt
      ((isOpen_univ.prod (chartAt FlagSourcePlane p).open_target).mem_nhds ⟨mem_univ _, hxU⟩)
  have hcx : fderiv ℝ (f s) x = 0 := (A.heightInChart_fderiv_eq_zero_iff p s hxU).mpr
    (by simpa [x, (chartAt FlagSourcePlane p).left_inv (mem_chart_source _ _)] using hc)
  have hh : H v = 0 :=
    ContinuousLinearMap.ext fun u => by simpa [H, iteratedFDeriv_two_apply] using hv u
  have hw' : H w w ≠ 0 := by simpa [H, flagHessian, iteratedFDeriv_two_apply] using hw
  have h3' : fderiv ℝ (fderiv ℝ (fderiv ℝ (f s))) x v v v ≠ 0 := by
    simpa [iteratedFDeriv_three_apply] using h3
  have hv0 : v ≠ 0 := fun he => h3' (by simp [he])
  have hproper : H.ker ≠ ⊤ := fun he =>
    have hmem : w ∈ H.ker := he ▸ Submodule.mem_top
    hw' (congrArg (fun L : FlagSourcePlane →L[ℝ] ℝ => L w) (LinearMap.mem_ker.mp hmem))
  have hdim := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hproper)
  have hker : H.ker = ℝ ∙ v := (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hh) (by
      simpa [finrank_span_singleton hv0, finrank_top, finrank_prod] using hdim)).symm
  have hG : ContDiffAt ℝ 1 (fun t => fderiv ℝ (f t) x) s :=
    (hf.fderiv_slice (m := 1) (by simp)).comp s
    (contDiffAt_id.prodMk (contDiffAt_const (c := x)))
  have hlin := (hG.differentiableAt one_ne_zero).hasDerivAt.clm_apply (hasDerivAt_const s v)
  have hμ : (deriv (fun t => fderiv ℝ (f t) x) s) v ≠ 0 :=
    fun hz => ht (hlin.deriv.trans (by simp [hz]))
  ⟨hf, hcx, v, hker, mul_ne_zero h3' hμ⟩

/-- In the Cerf chart of the actual source height, the two axial critical
values differ by four thirds of the cube of the square root of the normalized
parameter (F l.599–601, MM11). The actual outer parameter is preserved. -/
theorem IsHeightBirthDeath.exists_value_chart {s : ℝ} {p : M} (h : A.IsHeightBirthDeath s p) :
    let f := A.heightInChart p
    let x := chartAt FlagSourcePlane p p
    let Y := EuclideanSpace ℝ (Fin (finrank ℝ FlagSourcePlane - 1))
    ∃ (σ c : ℝ → ℝ) (e : OpenPartialHomeomorph (ℝ × FlagSourcePlane) (ℝ × ℝ × Y)),
      σ s = 0 ∧ deriv σ s ≠ 0 ∧ (s, x) ∈ e.source ∧ e (s, x) = (s, 0, 0) ∧
      (∀ z ∈ e.source, (e z).1 = z.1) ∧ (∀ z ∈ e.target, (e.symm z).1 = z.1) ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      (∀ z ∈ e.source, f z.1 z.2 = birthDeathPotential (σ z.1) (e z).2.1 + c z.1 +
        ∑ i, (if i.val < morseIndex (f s) x then -1 else 1) * (e z).2.2 i ^ 2) ∧
      ∀ᶠ t in 𝓝 s, (t, -√(σ t), (0 : Y)) ∈ e.target ∧ (t, √(σ t), (0 : Y)) ∈ e.target ∧
        f t (e.symm (t, -√(σ t), 0)).2 - f t (e.symm (t, √(σ t), 0)).2 =
          4 * σ t * √(σ t) / 3 :=
  let f := A.heightInChart p
  let x := chartAt FlagSourcePlane p p
  let ⟨hf, hcx, v, hker, hn⟩ := birthDeath_chart_jets h
  let ⟨σ, c, e, hσ, _, hσ0, hσd, he0, hec, htime, hitime, he, hi, read⟩ :=
    exists_birthDeathPotential_chart (k := 0) (hf.of_le (by norm_num)) hcx hker hn
  have hsqrt : Tendsto (fun t => √(σ t)) (𝓝 s) (𝓝 0) := by
    simpa [hσ0, Function.comp_def] using
      (Real.continuous_sqrt.comp hσ.continuous).continuousAt (x := s) |>.tendsto
  have htarget := e.open_target.mem_nhds (hec ▸ e.map_source he0)
  have target {a : ℝ → ℝ} (ha : Tendsto a (𝓝 s) (𝓝 0)) :
      ∀ᶠ t in 𝓝 s, (t, a t, 0) ∈ e.target :=
    (tendsto_id.prodMk_nhds (ha.prodMk_nhds tendsto_const_nhds)).eventually htarget
  have axis {t b : ℝ} (hb : (t, b, 0) ∈ e.target) :
      f t (e.symm (t, b, 0)).2 = birthDeathPotential (σ t) b + c t := by
    simpa [hitime _ hb, e.right_inv hb] using read _ (e.map_target hb)
  ⟨σ, c, e, hσ0, fun hz => (not_lt_of_ge (le_of_eq (by simp [hz]))) hσd, he0, hec,
    htime, hitime, he, hi, read,
    ((target (by simpa using hsqrt.neg)).and (target hsqrt)).mono fun t ⟨hm, hp⟩ =>
      ⟨hm, hp, by
        change f t _ - f t _ = _
        rw [axis hm, axis hp, birthDeathPotential_neg_sqrt, birthDeathPotential_sqrt]
        ring⟩⟩

/-- In a single source neighborhood the height distinguishes all distinct
critical points at each nearby time, on both sides of an MM11 (F l.599–601).
The test for criticality uses the actual spatial differential. -/
theorem IsHeightBirthDeath.eventually_injOn_critical_height {s : ℝ} {p : M}
    (h : A.IsHeightBirthDeath s p) :
    ∃ V ∈ 𝓝 (chartAt FlagSourcePlane p p), ∀ᶠ t in 𝓝 s,
      InjOn (A.heightInChart p t) {y ∈ V | fderiv ℝ (A.heightInChart p t) y = 0} :=
  let f := A.heightInChart p
  let x := chartAt FlagSourcePlane p p
  let n := finrank ℝ FlagSourcePlane - 1
  let Y := EuclideanSpace ℝ (Fin n)
  letI : Unique (Fin n) := by
    simpa [n, FlagSourcePlane, finrank_prod] using (inferInstance : Unique (Fin 1))
  let i : Fin n := default
  let ε : ℝ := if i.val < morseIndex (f s) x then -1 else 1
  have hε : ε ≠ 0 := by dsimp [ε]; split_ifs <;> norm_num
  let ⟨σ, c, e, _, _, hsite, _, time, invtime, _, smoothInv, read, _⟩ := h.exists_value_chart
  let C := chartAt FlagSourcePlane p
  have U := e.open_source.inter (isOpen_univ.prod C.open_target)
  have base : (s, x) ∈ e.source ∩ (univ ×ˢ C.target) := ⟨hsite, mem_univ _, mem_chart_target _ _⟩
  let ⟨T, hT, V, hV, box⟩ := mem_nhds_prod_iff.mp (U.mem_nhds base)
  have atCrit {t : ℝ} {y : FlagSourcePlane} (hy : (t, y) ∈ e.source)
      (hyC : y ∈ C.target) (hc : fderiv ℝ (f t) y = 0) :
      (e (t, y)).2.1 ^ 2 = σ t ∧ (e (t, y)).2.2 = 0 :=
    let a := (e (t, y)).2.1
    let w := (e (t, y)).2.2
    have heq : e (t, y) = (t, a, w) := Prod.ext (time _ hy) rfl
    have htgt : (t, a, w) ∈ e.target := heq ▸ e.map_source hy
    have at0 : e.symm (t, a, w) = (t, y) := heq ▸ e.left_inv hy
    have sm := (smoothInv.contDiffAt (e.open_target.mem_nhds htgt)).differentiableAt one_ne_zero
    have hf : DifferentiableAt ℝ (f t) y :=
      have hc' := ((contDiffOn_family_chart A.smooth p).fst.snd.snd).contDiffAt
        ((isOpen_univ.prod C.open_target).mem_nhds
          (show (t, y) ∈ univ ×ˢ C.target from ⟨mem_univ _, hyC⟩))
      (hc'.comp (f := fun z => (t, z)) y
        (contDiff_prodMk_right t).contDiffAt).differentiableAt (by simp)
    let P (q : ℝ × Y) := birthDeathPotential (σ t) q.1 + c t + ε * (q.2 i) ^ 2
    have targetN : ∀ᶠ q : ℝ × Y in 𝓝 (a, w), (t, q) ∈ e.target :=
      (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (e.open_target.mem_nhds htgt)
    have eqn : P =ᶠ[𝓝 (a, w)] fun q => f t (e.symm (t, q)).2 :=
      targetN.mono fun q hq => by
        simpa [P, ε, i, Fintype.sum_unique, invtime _ hq, e.right_inv hq] using
          (read _ (e.map_target hq)).symm
    have hz : HasFDerivAt (f t) 0 (e.symm (t, a, w)).2 :=
      by simpa only [at0, hc] using hf.hasFDerivAt
    have dInv := (sm.comp (a, w) ((differentiableAt_const t).prodMk differentiableAt_id)).snd
    have dP : HasFDerivAt P 0 (a, w) := by
      simpa using (hz.comp (a, w) dInv.hasFDerivAt).congr_of_eventuallyEq eqn
    have da := dP.comp_hasDerivAt (f := fun z : ℝ => (z, w)) a
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a w))
    have da' : HasDerivAt (fun z => P (z, w)) (a ^ 2 - σ t) a :=
      ((hasDerivAt_birthDeathPotential (σ t) a).add_const (c t)).add_const (ε * (w i) ^ 2)
    have dw := dP.comp_hasDerivAt_of_eq (f := fun z : ℝ => (a, z • w)) (1 : ℝ)
      ((hasDerivAt_const 1 a).prodMk ((hasDerivAt_id 1).smul_const w)) (by simp)
    have dw' : HasDerivAt (fun z : ℝ => P (a, z • w))
        (ε * (2 * (1 * w i) ^ 1 * (1 * w i))) 1 :=
      by simpa [P, PiLp.smul_apply, smul_eq_mul, Function.comp_def] using
        ((((hasDerivAt_id (1 : ℝ)).mul_const (w i)).pow 2).const_mul ε).const_add
          (birthDeathPotential (σ t) a + c t)
    have wi : w i = 0 := by
      simpa [hε] using dw'.unique dw
    ⟨sub_eq_zero.mp (da'.unique da), by ext j; simpa [w, Subsingleton.elim j i] using wi⟩
  ⟨V, hV, (show ∀ᶠ t : ℝ in 𝓝 s, t ∈ T from hT).mono fun t ht y hy z hz he =>
    have by₁ := box ⟨ht, hy.1⟩
    have bz₁ := box ⟨ht, hz.1⟩
    have cy := atCrit by₁.1 by₁.2.2 hy.2
    have cz := atCrit bz₁.1 bz₁.2.2 hz.2
    let a := (e (t, y)).2.1
    let b := (e (t, z)).2.1
    have height : birthDeathPotential (σ t) a = birthDeathPotential (σ t) b := by
      simpa [read _ by₁.1, read _ bz₁.1, cy.2, cz.2, Fintype.sum_unique,
        time _ by₁.1, time _ bz₁.1, f] using he
    have ab : a = b := by
      have ha : a ^ 2 = σ t := cy.1
      have hb : b ^ 2 = σ t := cz.1
      have eq : a ^ 3 = b ^ 3 := by
        rw [birthDeathPotential_apply, birthDeathPotential_apply] at height
        linear_combination (-3 / 2 : ℝ) * height + (3 / 2 * a) * ha - (3 / 2 * b) * hb
      exact (Odd.strictMono_pow (by decide : Odd 3)).injective eq
    congrArg Prod.snd (e.injOn by₁.1 bz₁.1 (Prod.ext ((time _ by₁.1).trans (time _ bz₁.1).symm)
      (Prod.ext ab (cy.2.trans cz.2.symm))))⟩

end ExoticS4.Movie.FlagFamily
