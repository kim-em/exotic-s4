module

public import ExoticS4.Lib.Annular.BlowupTransition
public import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Parametric
import TauCeti.Geometry.Manifold.Diffeomorph.NormedSpace

/-!
# Correcting an input chart on a compact parameter family

In coordinates centred and framed by the input, two charts have a transition
fixing zero and tangent to the identity. F 319–324 and 388–398 require a
product on a collar of the exceptional sphere. A spatial cutoff realizes the
nonlinear transition near zero by an ambient diffeomorphism supported inside
the prescribed chamber. Its inverse removes the nonlinear germ.
-/

@[expose] public noncomputable section

open Set Filter Metric Function TauCeti
open scoped ContDiff Manifold Topology NNReal

namespace ExoticS4.Annular.FamilyCollarCorrection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A common spatial cutoff works for every normalized transition whose
derivative is sufficiently close to the identity on the doubled ball. -/
private theorem uniformCutoff :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧
      EqOn χ 1 (closedBall 0 r) ∧ EqOn χ 0 (closedBall 0 (2*r))ᶜ ∧
      ∀ f : E → E, f 0 = 0 → (∀ x ∈ closedBall 0 (2*r), ContDiffAt ℝ ∞ f x) →
        (∀ x ∈ closedBall 0 (2*r), ‖fderiv ℝ f x - ContinuousLinearMap.id ℝ E‖ ≤ δ) →
        ∃ e : E ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ E, ∀ x, e x = x + χ x • (f x - x) := by
  obtain ⟨C, hC, cut⟩ := exists_cutoff_fderiv_bound (E := E)
  refine ⟨(2 * (1 + 2*C))⁻¹, by positivity, fun r hr ↦ ?_⟩
  obtain ⟨χ, D, smooth, unit, inner, outer, deriv, bound, -, -⟩ := cut 0 r hr
  refine ⟨χ, smooth ⊤, fun _ hx ↦ inner _ hx, fun _ hx ↦ outer _ (not_le.mp hx),
    fun f hzero hf hclose ↦ ?_⟩
  have hs : tsupport χ ⊆ closedBall 0 (2*r) :=
    closure_minimal (fun x hx ↦ not_lt.mp (fun h ↦ hx (outer x h))) isClosed_closedBall
  apply ((smooth ⊤).contDiff_cutoff_perturbation_of_contDiffAt
    (fun x hx ↦ hf x (hs hx))).exists_diffeomorph_apply_eq_of_norm_fderiv_sub_id_le
    (by simp) (by norm_num : (2 : ℝ≥0)⁻¹ < 1)
  intro x
  by_cases hx : x ∈ closedBall 0 (2*r)
  · have hd (y : E) (hy : y ∈ closedBall 0 (2*r)) :=
      ((hf y hy).differentiableAt (by simp)).hasFDerivAt.sub (hasFDerivAt_id y)
    exact ((deriv x).differentiableAt.norm_fderiv_cutoff_perturbation_sub_id_le
      ((hf x hx).differentiableAt (by simp))).trans <| (add_le_add
        (mul_le_mul (by simpa [Real.norm_of_nonneg (unit x).1] using (unit x).2)
          (hclose x hx) (norm_nonneg _) zero_le_one)
        (mul_le_mul (by simpa only [(deriv x).fderiv] using bound x)
          (norm_sub_le_of_norm_fderiv_sub_id_le hzero hd hclose hx) (norm_nonneg _)
          (by positivity))).trans_eq (by push_cast; field_simp)
  · simp [fderiv_cutoff_perturbation_eq_id_of_notMem_tsupport (fun h ↦ hx (hs h))]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]

omit [FiniteDimensional ℝ E] [CompleteSpace P] in
private theorem continuousAt_spatialDerivative {f : P × E → E} {z : P × E}
    (hf : ContDiffAt ℝ ∞ f z) :
    ContinuousAt (fun q : P × E ↦ fderiv ℝ (fun x ↦ f (q.1,x)) q.2) z :=
  ((hf.comp (z, z.2) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    ).fderiv (f := fun (q : P × E) (x : E) ↦ f (q.1,x)) (m := 0) (n := ∞)
      contDiffAt_snd (by simp)).continuousAt

/-- A correction uses one radius and one spatial cutoff throughout a
parameter patch. The cutoff formula also fixes every already identical slice. -/
structure Correction (f : P × E → E) (W : Set P) (r : ℝ) where
  /-- Ambient spatial diffeomorphism at each parameter in the patch. -/
  changeChart : P → E ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ E
  smooth : ContDiffOn ℝ ∞ (fun z : P × E ↦ changeChart z.1 z.2) (W ×ˢ univ)
  smooth_inv : ContDiffOn ℝ ∞ (fun z : P × E ↦ (changeChart z.1).symm z.2) (W ×ˢ univ)
  inner : ∀ p ∈ W, EqOn (changeChart p) (fun x ↦ f (p,x)) (closedBall 0 r)
  outer : ∀ p ∈ W, EqOn (changeChart p) id (closedBall 0 (2*r))ᶜ
  stationary : ∀ p ∈ W, ∀ x, f (p,x) = x → changeChart p x = x

/-- F 319–324, 388–393, 397–398. On a compact smooth family, realize
the full normalized transition by a smoothly varying diffeomorphism in
any prescribed radius. Outside twice the common inner radius it is the
identity. Both directions vary smoothly on an open parameter patch. -/
theorem exists_correction {f : P × E → E} {O : Set (P × E)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) {Q : Set P} (hQ : IsCompact Q)
    (hin : Q ×ˢ {(0 : E)} ⊆ O) (hzero : ∀ p, (p,0) ∈ O → f (p,0) = 0)
    (hjet : ∀ p ∈ Q, fderiv ℝ (fun x ↦ f (p,x)) 0 = ContinuousLinearMap.id ℝ E)
    {R : ℝ} (hR : 0 < R) :
    ∃ (W : Set P) (r : ℝ), IsOpen W ∧ Q ⊆ W ∧ 0 < r ∧ 2*r < R ∧
      W ×ˢ closedBall 0 (2*r) ⊆ O ∧ Nonempty (Correction f W r) := by
  obtain ⟨δ, hδ, cutoff⟩ := uniformCutoff (E := E)
  let good := {z : P × E | z ∈ O ∧
    ‖fderiv ℝ (fun x ↦ f (z.1,x)) z.2 - ContinuousLinearMap.id ℝ E‖ < δ}
  have hgood : Q ×ˢ {(0 : E)} ⊆ interior good := fun ⟨p,x⟩ ⟨hp,hx⟩ ↦
    let hz := hin (show (p,(0 : E)) ∈ Q ×ˢ {(0 : E)} from ⟨hp,rfl⟩)
    let hc := continuousAt_spatialDerivative ((hf _ hz).contDiffAt (hO.mem_nhds hz))
    (show x = 0 from hx).symm ▸ mem_interior_iff_mem_nhds.mpr (inter_mem (hO.mem_nhds hz)
      ((hc.sub continuousAt_const).norm.eventually_lt continuousAt_const
        (by simpa [hjet p hp] using hδ)))
  obtain ⟨W,V,hW,hV,hQW,hV0,hWV⟩ := generalized_tube_lemma hQ isCompact_singleton
    isOpen_interior hgood
  obtain ⟨a, ha, hav⟩ := Metric.mem_nhds_iff.mp ((hV.inter (isOpen_ball (x := (0 : E))
    (ε := R))).mem_nhds ⟨hV0 rfl, mem_ball_self hR⟩)
  let r := min a R / 4
  have hr : 0 < r := div_pos (lt_min ha hR) (by norm_num)
  have hrad : 2*r < min a R := by dsimp [r]; linarith [lt_min ha hR]
  have valid (p : P) (hp : p ∈ W) (x : E) (hx : x ∈ closedBall 0 (2*r)) :
      (p,x) ∈ good := interior_subset (hWV ⟨hp,(hav ((closedBall_subset_ball
        (hrad.trans_le (min_le_left a R))) hx)).1⟩)
  obtain ⟨χ, hχ, inner, outer, realization⟩ := cutoff r hr
  let g (z : P × E) := z.2 + χ z.2 • (f z - z.2)
  have localRealization (p : P) (hp : p ∈ W) : ∃ e : E ≃ₘ⟮𝓘(ℝ,E), 𝓘(ℝ,E)⟯ E,
      ∀ x, e x = g (p,x) := realization _ (hzero p (valid p hp 0 (mem_closedBall_self
        (by positivity))).1) (fun x hx ↦ ((hf _ (valid p hp x hx).1).contDiffAt
          (hO.mem_nhds (valid p hp x hx).1)).comp x (contDiffAt_const.prodMk contDiffAt_id))
        (fun x hx ↦ (valid p hp x hx).2.le)
  classical
  let e (p : P) := if hp : p ∈ W then (localRealization p hp).choose
    else Diffeomorph.refl 𝓘(ℝ,E) E ∞
  have formula (p : P) (hp : p ∈ W) (x : E) : e p x = g (p,x) := by
    simpa only [e, dite_eq_left hp] using (localRealization p hp).choose_spec x
  have geq (p : P) (hp : p ∈ W) : (fun x ↦ g (p,x)) = e p :=
    funext fun x ↦ (formula p hp x).symm
  have gs : ContDiffOn ℝ ∞ g (W ×ˢ univ) := by
    intro z hz
    by_cases hx : z.2 ∈ closedBall 0 (2*r)
    · exact (contDiffAt_snd.add ((hχ.contDiffAt.comp z contDiffAt_snd).smul
        (((hf z (valid _ hz.1 _ hx).1).contDiffAt (hO.mem_nhds (valid _ hz.1 _ hx).1)
          ).sub contDiffAt_snd))).contDiffWithinAt
    · exact (contDiffAt_snd.congr_of_eventuallyEq
        ((continuous_snd.tendsto z).eventually (isClosed_closedBall.isOpen_compl.mem_nhds hx)
          |>.mono fun y hy ↦ by simp [g, show χ y.2 = 0 from outer hy])).contDiffWithinAt
  have invSmooth := gs.parametric_invFun_of_injective_fderiv hW (by simp)
    (fun p hp ↦ (geq p hp) ▸ (e p).bijective)
    (fun p hp x ↦ (geq p hp) ▸ ((e p).fderiv_bijective (by simp) x).injective) rfl
  refine ⟨W,r,hW,hQW,hr,hrad.trans_le (min_le_right _ _),
    fun z hz ↦ (valid _ hz.1 _ hz.2).1, ⟨{
    changeChart := e
    smooth := gs.congr fun z hz ↦ formula _ hz.1 _
    smooth_inv := invSmooth.congr ?_
    inner := fun p hp x hx ↦ by simp [formula p hp, g, show χ x = 1 from inner hx]
    outer := fun p hp x hx ↦ by simp [formula p hp, g, show χ x = 0 from outer hx]
    stationary := fun p hp x hx ↦ by simp [formula p hp, g, hx] }⟩⟩
  intro z hz
  simpa only [geq _ hz.1] using ((e z.1).injective
    (((e z.1).apply_symm_apply z.2).trans (invFun_eq (f := ⇑(e z.1)) ((e z.1).surjective z.2)).symm))

/-- Interpolate from the identity to a normalized input transition. The
cutoff will turn these local maps into ambient diffeomorphisms. -/
def interpolate (f : P × E → E) (z : (ℝ × P) × E) : E :=
  z.2 + z.1.1 • (f (z.1.2, z.2) - z.2)

/-- F 319–324 and 391–393. The correction can be made by an isotopy. One
spatial radius works throughout time and on the whole compact family, with
both maps smooth. Identity slices of the original transition stay fixed. -/
theorem exists_correctionIsotopy {f : P × E → E} {O : Set (P × E)} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) {Q : Set P} (hQ : IsCompact Q)
    (hin : Q ×ˢ {(0 : E)} ⊆ O) (hzero : ∀ p, (p,0) ∈ O → f (p,0) = 0)
    (hjet : ∀ p ∈ Q, HasFDerivAt (fun x ↦ f (p,x)) (ContinuousLinearMap.id ℝ E) 0)
    {R : ℝ} (hR : 0 < R) :
    ∃ (W : Set (ℝ × P)) (r : ℝ), IsOpen W ∧ Icc 0 1 ×ˢ Q ⊆ W ∧ 0 < r ∧ 2*r < R ∧
      ∃ c : Correction (interpolate f) W r,
        (∀ p ∈ Q, ∀ x, c.changeChart (0,p) x = x) ∧
        (∀ p ∈ Q, EqOn (c.changeChart (1,p)) (fun x ↦ f (p,x)) (closedBall 0 r)) ∧
        ∀ t ∈ Icc 0 1, ∀ p ∈ Q, ∀ x, f (p,x) = x → c.changeChart (t,p) x = x := by
  let π (z : (ℝ × P) × E) := (z.1.2,z.2)
  have hπ : ContDiff ℝ ∞ π := (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hs : ContDiffOn ℝ ∞ (interpolate f) (π ⁻¹' O) := contDiffOn_snd.add
    ((contDiff_fst.comp contDiff_fst).contDiffOn.smul
      ((hf.comp hπ.contDiffOn (fun _ hx ↦ hx)).sub contDiffOn_snd))
  have hd (s : ℝ × P) (hsQ : s ∈ Icc 0 1 ×ˢ Q) :
      fderiv ℝ (fun x ↦ interpolate f (s,x)) 0 = ContinuousLinearMap.id ℝ E := by
    simpa only [Pi.add_def, Pi.sub_def, Pi.smul_def, id_eq, interpolate, sub_self, smul_zero, add_zero] using
      ((hasFDerivAt_id (0 : E)).add (((hjet _ hsQ.2).sub
        (hasFDerivAt_id (0 : E))).const_smul s.1)).fderiv
  obtain ⟨W,r,hW,hQW,hr,hsmall,-,⟨c⟩⟩ := exists_correction
    (hO.preimage hπ.continuous) hs (isCompact_Icc.prod hQ)
    (fun z hz ↦ hin ⟨hz.1.2,hz.2⟩)
    (fun s h ↦ by simp [interpolate, hzero _ h]) hd hR
  exact ⟨W,r,hW,hQW,hr,hsmall,c,
    fun p hp x ↦ c.stationary _ (hQW ⟨left_mem_Icc.mpr zero_le_one,hp⟩) x (by simp [interpolate]),
    fun p hp x hx ↦ (c.inner _ (hQW ⟨right_mem_Icc.mpr zero_le_one,hp⟩) hx).trans
      (by simp [interpolate]), fun t ht p hp x hx ↦
        c.stationary _ (hQW ⟨ht,hp⟩) x (by simp [interpolate, hx])⟩

section Overlap
omit [FiniteDimensional ℝ E] [CompleteSpace P]

variable {a b : P → OpenPartialHomeomorph E E} {U V : Set P} {r s : ℝ}
  (A : Correction (fun z ↦ a z.1 z.2) U r) (B : Correction (fun z ↦ b z.1 z.2) V s)

/-- The transition between two parametrizations of a common reference collar,
after correcting both charts. It uses the actual inverse chart on the overlap. -/
def overlap (p : P) (x : E) : E :=
  (B.changeChart p).symm (b p ((a p).symm (A.changeChart p x)))

/-- F 388–393. Any two corrections relative to the same reference chart
give the identity on the entire common ball, including their angular
and radial coordinates. The cutoffs may have different transition annuli. -/
theorem overlap_eqOn (p : P) (hp : p ∈ U ∩ V)
    (ha : closedBall 0 (min r s) ⊆ (a p).source) :
    EqOn (overlap A B p) id (closedBall 0 (min r s)) := by
  intro x hx
  simp only [overlap, A.inner p hp.1 (closedBall_subset_closedBall (min_le_left r s) hx),
    (a p).left_inv (ha hx), ← B.inner p hp.2 (closedBall_subset_closedBall (min_le_right r s) hx),
    Diffeomorph.symm_apply_apply, id_eq]

/-- F 319–324 and 388–393. The lifted changes agree as germs of smooth
maps in the doubled polar variables. In particular their derivatives on
the angular representatives agree even on the exceptional sphere. -/
theorem overlap_polar_germ (p : P) (hp : p ∈ U ∩ V)
    (ha : closedBall 0 (min r s) ⊆ (a p).source) {z : E × ℝ × E}
    (hc : z.1 ∈ ball 0 (min r s)) (hx : z.1 + z.2.1 • z.2.2 ∈ ball 0 (min r s)) :
    polarChange (overlap A B p) =ᶠ[𝓝 z] polarChange id := by
  have eqn := overlap_eqOn A B p hp ha
  have ht : Continuous (fun q : E × ℝ × E ↦ q.1 + q.2.1 • q.2.2) := by fun_prop
  filter_upwards [(continuous_fst.tendsto z).eventually (isOpen_ball.mem_nhds hc),
    (ht.tendsto z).eventually (isOpen_ball.mem_nhds hx)] with q hq hqx
  exact polarChange_congr (eventuallyEq_of_mem (isOpen_ball.mem_nhds hq)
    (eqn.mono ball_subset_closedBall)) (eqn (ball_subset_closedBall hqx))

/-- F 319–324, 388–393. Every unit ray and every tangent representative
in its doubled polar chart have the same coordinates under both corrected
charts, simultaneously on the common collar and at radius zero. -/
theorem overlap_preserves_polar_collar (p : P) (hp : p ∈ U ∩ V)
    (ha : closedBall 0 (min r s) ⊆ (a p).source)
    {t : ℝ} (ht : |t| < min r s) {u : E} (hu : ‖u‖ = 1) :
    polarChange (overlap A B p) (0,t,u) = (0,t,u) ∧
      fderiv ℝ (polarChange (overlap A B p)) (0,t,u) =
        fderiv ℝ (polarChange (id : E → E)) (0,t,u) :=
  let germ := overlap_polar_germ A B p hp ha (z := (0,t,u))
    (mem_ball_self ((abs_nonneg t).trans_lt ht))
    (by simpa [mem_ball, norm_smul, hu, Real.norm_eq_abs] using ht)
  ⟨germ.eq_of_nhds.trans (polarChange_id 0 t hu), germ.fderiv_eq⟩

end Overlap
end ExoticS4.Annular.FamilyCollarCorrection
