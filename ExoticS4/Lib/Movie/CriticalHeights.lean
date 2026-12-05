/-
Distinct critical heights for GM.2 (F l.587-598, 698-713).
-/
module

public import ExoticS4.Lib.Movie.CutMorse
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Separating critical heights by supported ambient perturbations

Work on a compact part of the boundaryless continued sheet. The protected exterior
is assumed regular: a fixed critical point could not have its value separated from
another fixed critical point by a relative perturbation. Ambient bumps are locally
constant near every critical point, retaining its Morse germ up to an additive
constant. Only finitely many scalar coefficients fail to separate the values.
Projection strata and product/elementary slab realization are separate obligations.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti
open scoped Manifold ContDiff Topology NNReal

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- F l.587-598: interpolate prescribed constant germs on a finite ambient set,
with compact support inside the allowed open region. -/
theorem exists_supportedFiniteGerms {S : Set V} (hS : S.Finite)
    {U : Set V} (hU : IsOpen U) (hSU : S ⊆ U) (w : S → ℝ) :
    ∃ B : V → ℝ, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧ tsupport B ⊆ U ∧
      ∀ p : S, B =ᶠ[𝓝 p.val] (fun _ => w p) := by
  classical
  let := hS.fintype
  have hb (p : S) : ∃ β : V → ℝ, ContDiff ℝ ∞ β ∧ HasCompactSupport β ∧
      tsupport β ⊆ U \ (S \ {p.val}) ∧ β =ᶠ[𝓝 p.val] (fun _ => 1) := by
    obtain ⟨β, hβ, hβone, hβc, hβs, -⟩ :=
      (isCompact_singleton : IsCompact ({p.val} : Set V)).exists_contMDiff_one_nhds_tsupport_subset
        𝓘(ℝ, V) (hU.sdiff (hS.sdiff (t := {p.val})).isClosed)
        (by simpa using hSU p.property)
    exact ⟨β, hβ.contDiff, hβc, hβs, by
      simpa only [nhdsSet_singleton, Filter.EventuallyEq] using hβone⟩
  choose β hβ hβc hβs hβone using hb
  let B : V → ℝ := ∑ p : S, (fun y => w p * β p y)
  have hB : ContDiff ℝ ∞ B :=
    by simpa only [B, Finset.sum_fn] using
      (ContDiff.sum (s := Finset.univ) fun p _ => (contDiff_const (c := w p)).mul (hβ p))
  have hBc : HasCompactSupport B :=
    HasCompactSupport.finset_sum fun p _ => (hβc p).mul_left
  have hBs : tsupport B ⊆ U := Finset.sum_induction _ (fun f : V → ℝ => tsupport f ⊆ U)
    (fun f g hf hg => (tsupport_add f g).trans (union_subset hf hg))
    (by simp) (fun p _ => tsupport_mul_subset_right.trans ((hβs p).trans sdiff_subset))
  refine ⟨B, hB, hBc, hBs, fun p => ?_⟩
  have hg (q : S) : β q =ᶠ[𝓝 p.val] (fun _ => if q = p then 1 else 0) := by
    by_cases h : q = p
    · simpa [h] using hβone p
    · simpa only [ite_eq_right h, Filter.EventuallyEq, Pi.zero_apply] using
        (notMem_tsupport_iff_eventuallyEq.mp (fun hp =>
          (hβs q hp).2 ⟨p.property, fun hpq => h (Subtype.ext hpq.symm)⟩))
  refine (Filter.eventually_all.mpr hg).mono (fun y hy => ?_)
  simp [B, Finset.sum_apply, hy]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]

/-- Local regularity is open in the scalar coefficient and source point.
This is the specialized stability calculation used in F l.587-598. -/
private theorem eventually_regular_add_smul {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) (hg : ContMDiffAt I 𝓘(ℝ) 1 g x)
    (hx : x ∉ criticalPoints I f) :
    ∀ᶠ p : ℝ × M in 𝓝 (0, x), p.2 ∉ criticalPoints I (f + p.1 • g) := by
  let e := extChartAt I x
  have hF := hf.contDiffAt_comp_extChartAt_symm
  have hG := hg.contDiffAt_comp_extChartAt_symm
  have h0 : fderiv ℝ (f ∘ e.symm) (e x) ≠ 0 := by
    simpa only [mem_criticalPoints,
      mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero (mem_extChartAt_source x)] using hx
  have hcont : ContinuousAt (fun q : ℝ × E =>
      fderiv ℝ (f ∘ e.symm) q.2 + q.1 • fderiv ℝ (g ∘ e.symm) q.2) (0, e x) :=
    ((hF.fderiv_right (m := 0) le_rfl).continuousAt.comp (x := (0, e x))
      continuousAt_snd).add (continuousAt_fst.smul
        ((hG.fderiv_right (m := 0) le_rfl).continuousAt.comp (x := (0, e x)) continuousAt_snd))
  have hne : ∀ᶠ q : ℝ × E in 𝓝 (0, e x),
      fderiv ℝ (f ∘ e.symm) q.2 + q.1 • fderiv ℝ (g ∘ e.symm) q.2 ≠ 0 :=
    hcont.eventually_ne (by simpa using h0)
  have hdiff : ∀ᶠ z in 𝓝 (e x),
      DifferentiableAt ℝ (f ∘ e.symm) z ∧ DifferentiableAt ℝ (g ∘ e.symm) z := by
    filter_upwards [hF.eventually (by simp), hG.eventually (by simp)] with z hFz hGz
    exact ⟨hFz.differentiableAt one_ne_zero, hGz.differentiableAt one_ne_zero⟩
  have hmap : Tendsto (fun p : ℝ × M => (p.1, e p.2)) (𝓝 (0, x)) (𝓝 (0, e x)) :=
    (continuousAt_fst.prodMk
      ((continuousAt_extChartAt x).comp (x := (0, x)) continuousAt_snd)).tendsto
  filter_upwards [hmap.eventually hne, hmap.eventually (hdiff.prod_inr_nhds 0),
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) x)]
      with ⟨t, y⟩ hy hdy hys
  simpa only [mem_criticalPoints,
    mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero hys,
    show extChartAt I x = e from rfl, Pi.add_comp, Pi.smul_comp,
    fderiv_add hdy.1 (hdy.2.const_smul t),
    fderiv_const_smul hdy.2] using hy

/-- F l.587-598: locally constant increments near the original critical points
preserve the exact critical set on a compact portion for sufficiently small coefficients. -/
theorem eventually_criticalPoints_inter_eq_add_smul
    {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    {A : Set M} (hA : IsCompact A)
    (hconst : ∀ x ∈ criticalPoints I f ∩ A, ∃ c : ℝ, g =ᶠ[𝓝 x] (fun _ => c)) :
    ∀ᶠ t : ℝ in 𝓝 0, criticalPoints I (f + t • g) ∩ A = criticalPoints I f ∩ A := by
  let O : Set M := ⋃ c : ℝ, {x | ∀ᶠ y in 𝓝 x, g y = c}
  have hO : IsOpen O := isOpen_iUnion fun _ => isOpen_setOfPred_eventually_nhds
  have hcritO : criticalPoints I f ∩ A ⊆ O :=
    fun x hx => (hconst x hx).elim fun c hc => mem_iUnion.mpr ⟨c, hc⟩
  have heq (t : ℝ) (x : M) (hx : x ∈ O) :
      x ∈ criticalPoints I (f + t • g) ↔ x ∈ criticalPoints I f := by
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx
    exact ((show (f + t • g) =ᶠ[𝓝 x] (fun y => f y + t * c) from
      hc.mono fun y hy => congrArg (fun r => f y + t * r) hy).mem_criticalPoints_iff).trans
        (by simp only [mem_criticalPoints, mvfderiv_add_const])
  have hreg : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ A \ O, x ∉ criticalPoints I (f + t • g) :=
    (hA.diff hO).eventually_forall_of_forall_eventually fun x hx =>
      eventually_regular_add_smul ((hf.of_le (by simp)).contMDiffAt)
        ((hg.of_le (by simp)).contMDiffAt) (fun hc => hx.2 (hcritO ⟨hc, hx.1⟩))
  refine hreg.mono (fun t ht => Set.ext fun x => ?_)
  by_cases hxA : x ∈ A
  · by_cases hxO : x ∈ O
    · simpa only [mem_inter_iff, hxA, and_true] using heq t x hxO
    · simp only [mem_inter_iff, ht x ⟨hxA, hxO⟩,
        show x ∉ criticalPoints I f from fun hc => hxO (hcritO ⟨hc, hxA⟩), false_and]
  · simp only [mem_inter_iff, hxA, and_false]

/-- A finite family of affine values with distinct nonzero slopes separates
arbitrarily near zero and avoids any specified finite family of cut heights
(F l.587-598, 698-713). -/
theorem exists_near_separated_affine {P C : Type*} [Finite P] [Finite C]
    (a w : P → ℝ) (hw : Injective w) (hw0 : ∀ p, w p ≠ 0) (b : C → ℝ)
    {N : Set ℝ} (hN : N ∈ 𝓝 0) :
    ∃ t ∈ N, Injective (fun p => a p + t * w p) ∧
      ∀ p c, a p + t * w p ≠ b c := by
  let bad : Set ℝ :=
    range (fun pq : P × P => (a pq.2 - a pq.1) / (w pq.1 - w pq.2)) ∪
    range (fun pc : P × C => (b pc.2 - a pc.1) / w pc.1)
  have hbad : bad.Finite := (finite_range _).union (finite_range _)
  obtain ⟨t, ht, htN⟩ := (hbad.countable.dense_compl ℝ).inter_nhds_nonempty hN
  refine ⟨t, htN, fun p q hpq => ?_, fun p c hpc => ?_⟩
  · by_contra hne
    apply ht (Or.inl ⟨(p, q), ?_⟩)
    exact (div_eq_iff (sub_ne_zero.mpr (fun h => hne (hw h)))).mpr (by linarith)
  · apply ht (Or.inr ⟨(p, c), ?_⟩)
    exact (div_eq_iff (hw0 p)).mpr (by linarith)

omit [I.Boundaryless] [IsManifold I ∞ M] in
/-- Adding a constant retains the nondegenerate critical germ, as needed when
separating heights without changing their local models (F l.587-598). -/
theorem nondegenerate_add_const {f : M → ℝ} {x : M}
    (hf : IsManifoldNondegenerateCriticalPoint I f x) (c : ℝ) :
    IsManifoldNondegenerateCriticalPoint I (fun y => f y + c) x := by
  exact (isManifoldNondegenerateCriticalPoint_iff I).mpr (by
    simpa only [comp_def] using (isNondegenerateCriticalPoint_add_const_iff c).mpr
      ((isManifoldNondegenerateCriticalPoint_iff I).mp hf))


/-- F l.587-598, 698-713: separate all critical heights on a compact embedded
portion, avoiding finitely many boundary/cut heights. The protected exterior is
regular. The increment has arbitrarily small uniform norm and Lipschitz constant,
compact support in `U`, exactly the original critical set on `A`, and the original
Morse germs up to additive constants. -/
theorem exists_smallAmbientDistinctHeights
    {e : M → V} (he : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯) {A : Set M} (hA : IsCompact A)
    (hm : IsMorseOn I f A) {U : Set V} (hU : IsOpen U)
    (hregular : criticalPoints I f ∩ A ⊆ e ⁻¹' U)
    {cuts : Set ℝ} (hcuts : cuts.Finite) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ δ : V → ℝ, ∃ k : ℝ≥0,
      ContDiff ℝ ∞ δ ∧ HasCompactSupport δ ∧ tsupport δ ⊆ U ∧
      LipschitzWith k δ ∧ k < ε ∧ (∀ y, ‖δ y‖ < ε) ∧
      IsMorseOn I (fun x => f x + δ (e x)) A ∧
      criticalPoints I (fun x => f x + δ (e x)) ∩ A = criticalPoints I f ∩ A ∧
      InjOn (fun x => f x + δ (e x)) (criticalPoints I f ∩ A) ∧
      (∀ x ∈ criticalPoints I f ∩ A, f x + δ (e x) ∉ cuts) ∧
      ∀ x ∈ criticalPoints I f ∩ A, ∃ c : ℝ,
        (fun y => f y + δ (e y)) =ᶠ[𝓝 x] (fun y => f y + c) := by
  classical
  let S := criticalPoints I f ∩ A
  have hS : S.Finite := finite_criticalPoints_inter_of_isMorseOn f.contMDiff hA hm
  let T := e '' S
  have hT : T.Finite := hS.image e
  let := hS.fintype
  let := hT.fintype
  let := hcuts.fintype
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat T
  let w : T → ℝ := fun p => (n p : ℝ) + 1
  have hw : Injective w := fun p q h => hn (Nat.cast_inj.mp (add_right_cancel h))
  have hw0 : ∀ p, w p ≠ 0 := fun p => ne_of_gt (by positivity)
  obtain ⟨B, hB, hBc, hBs, hBgerm⟩ := exists_supportedFiniteGerms hT hU
    (image_subset_iff.mpr hregular) w
  let j : S → T := fun p => ⟨e p.val, ⟨p.val, p.property, rfl⟩⟩
  have hj : Injective j := fun p q hpq =>
    Subtype.ext (he.isEmbedding.injective (congrArg Subtype.val hpq))
  let g : M → ℝ := B ∘ e
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := hB.contMDiff.comp he.isImmersion.contMDiff
  have hgj (p : S) : g =ᶠ[𝓝 p.val] (fun _ => w (j p)) :=
    (hBgerm (j p)).comp_tendsto (he.isEmbedding.continuous.tendsto p.val)
  have hcrit := eventually_criticalPoints_inter_eq_add_smul f.contMDiff hg hA
    (fun x hx => ⟨w (j ⟨x, hx⟩), hgj ⟨x, hx⟩⟩)
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hBc hB (by simp)
  obtain ⟨C, hC⟩ := (hBc.isCompact_range hB.continuous).isBounded.exists_norm_le
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖₊ * L < ε :=
    (continuous_nnNorm.mul_const L).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  have hval : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ * C < (ε : ℝ) :=
    (continuous_norm.mul_const C).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  obtain ⟨t, ⟨hct, hlt, hvt⟩, hinj, havoid⟩ := exists_near_separated_affine
    (fun p : S => f p.val) (fun p => w (j p)) (hw.comp hj)
    (fun p => hw0 (j p)) (fun c : cuts => c.val) (hcrit.and (hsmall.and hval))
  have hshift (p : S) : (fun y => f y + t * B (e y)) =ᶠ[𝓝 p.val]
      (fun y => f y + t * w (j p)) :=
    (hgj p).mono fun y hy => congrArg (fun r => f y + t * r) hy
  have hfn : (fun x => f x + t * B (e x)) = f + t • g :=
    funext fun x => congrArg (fun r => f x + r) (smul_eq_mul t (g x)).symm
  have hct' : criticalPoints I (fun x => f x + t * B (e x)) ∩ A = S :=
    (congrArg (fun h => criticalPoints I h ∩ A) hfn).trans hct
  refine ⟨fun y => t * B y, ‖t‖₊ * L, contDiff_const.mul hB, hBc.mul_left,
    tsupport_mul_subset_right.trans hBs,
    by simpa only [comp_def, smul_eq_mul] using (lipschitzWith_smul t).comp hL,
    hlt, fun y => ?_, ?_, hct', ?_, ?_, fun x hx => ⟨t * w (j ⟨x, hx⟩), hshift ⟨x, hx⟩⟩⟩
  · simpa only [norm_mul] using
      (mul_le_mul_of_nonneg_left (hC (B y) (mem_range_self y)) (norm_nonneg t)).trans_lt hvt
  · refine isMorseOn_iff_criticalPoints.mpr
      ⟨(f.contMDiff.add (contMDiff_const.mul hg)).contMDiffOn, fun x hx hc => ?_⟩
    have hp : x ∈ S := hct' ▸ (show x ∈ criticalPoints I (fun x => f x + t * B (e x)) ∩ A
      from ⟨hc, hx⟩)
    exact (nondegenerate_add_const
      (hm.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx hp.1)
      (t * w (j ⟨x, hp⟩))).congr_of_eventuallyEq (hshift ⟨x, hp⟩).symm
  · intro x hx y hy hxy
    exact congrArg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      ((hshift ⟨x, hx⟩).eq_of_nhds.symm.trans (hxy.trans (hshift ⟨y, hy⟩).eq_of_nhds)))
  · intro x hx hc
    exact havoid ⟨x, hx⟩ ⟨_, hc⟩ (hshift ⟨x, hx⟩).eq_of_nhds.symm

end ExoticS4.Movie
