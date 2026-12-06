/-
Smooth parameter control for finite fragmentation residuals (F l.587-601).
-/
module

public import ExoticS4.Lib.Movie.CutoffFactors
public import ExoticS4.Lib.Movie.TimeCharts
public import TauCeti.Geometry.Manifold.Diffeomorph.Family
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Smooth residual families

The spatial induction is controlled near a compact set of parameters where the
residual is the identity. Smoothness gives new C¹ bounds after every correction;
no estimate for an original increment is reused for a later residual.
-/

@[expose] public section
noncomputable section
namespace ExoticS4.Movie
open Set Filter Metric Function
open scoped Manifold ContDiff Topology NNReal

/-- Two real time parameters used to control successive spatial residuals. -/
abbrev FragmentParameter := ℝ × ℝ
/-- The boundaryless smooth model for the two fragmentation parameters. -/
abbrev FragmentModel := 𝓘(ℝ, FragmentParameter)

variable {X : ClosedSmooth4} {o : X.Orientation}

/-- Read a global disc as a partial diffeomorphism with full source. -/
def globalDiscChart (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) :
    PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞ where
  toPartialEquiv :=
    ((f.isLocalDiffeomorph rfl (by simp)).isLocalHomeomorph.isOpenEmbedding_of_injective
      f.isEmbedding.injective).toOpenPartialHomeomorph f |>.toPartialEquiv
  open_source := isOpen_univ
  open_target :=
    ((f.isLocalDiffeomorph rfl (by simp)).isLocalHomeomorph.isOpenEmbedding_of_injective
      f.isEmbedding.injective).toOpenPartialHomeomorph f |>.open_target
  contMDiffOn_toFun := f.contMDiff.contMDiffOn
  contMDiffOn_invFun := by
    intro x hx
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at hx
    obtain ⟨y, rfl⟩ := hx
    exact (((f.isLocalDiffeomorph rfl (by simp) y).contMDiffAt_comp_iff le_rfl).mp
      (contMDiffAt_id.congr_of_eventuallyEq (Eventually.of_forall fun z =>
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv f
          ((f.isLocalDiffeomorph rfl (by simp)).isLocalHomeomorph.isOpenEmbedding_of_injective
      f.isEmbedding.injective)))).contMDiffWithinAt

@[simp] theorem globalDiscChart_source
    (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) :
    (globalDiscChart f).source = univ := by
  simp [globalDiscChart]

@[simp] theorem globalDiscChart_apply
    (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (y : E4) :
    globalDiscChart f y = f y := by
  simp [globalDiscChart]

/-- A fixed compact coordinate support makes the extended family jointly smooth.
The family is only required to have the exact coordinate formula and fixed exterior. -/
theorem contMDiff_disc_family
    (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    {K : Set E4} (hK : IsCompact K)
    {u : FragmentParameter → E4 → E4}
    (hu : ContDiff ℝ ∞ (uncurry u))
    {A : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X}
    (hA : ∀ p y, A p (f y) = f (y + u p y))
    (hfix : ∀ p x, x ∉ f '' K → A p x = x) :
    ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
      (fun q : FragmentParameter × X => A q.1 q.2) := by
  intro q
  by_cases hx : q.2 ∈ range f
  · obtain ⟨y, hy⟩ := hx
    suffices ContMDiffAt (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
        ((fun q : FragmentParameter × X => A q.1 q.2) ∘ Prod.map id f) (q.1, y) from
      by simpa only [Prod.map_apply, Diffeomorph.coe_refl, id_eq, hy, Prod.eta] using
        (((Diffeomorph.refl FragmentModel FragmentParameter ∞).isLocalDiffeomorph.prodMap
          (f.isLocalDiffeomorph rfl (by simp))) (q.1, y)).contMDiffAt_comp_iff le_rfl |>.mp this
    exact (f.contMDiff.comp
      (contMDiff_snd.add (hu.contMDiff.comp
        (contMDiff_fst.prodMk_space contMDiff_snd)))).contMDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall (fun w => hA w.1 w.2))
  · exact contMDiffAt_snd.congr_of_eventuallyEq
      (Filter.eventually_of_mem
        ((hK.image f.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
          (fun h => hx (image_subset_range _ _ h)) |> prod_mem_nhds Filter.univ_mem)
        (fun w hw => hfix w.1 w.2 hw.2))

/-- Coordinate expression of a residual family, on its genuine chart domain. -/
def discCoordinate (R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X)
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞) (p : FragmentParameter) (y : E4) : E4 :=
  ψ.symm (R p (ψ y))

/-- Every smooth residual has a jointly smooth coordinate expression wherever
both its source and its image lie in the chart. -/
theorem contMDiffAt_discCoordinate
    {R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X}
    (hR : ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
      (fun q : FragmentParameter × X => R q.1 q.2))
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞) {q : FragmentParameter × E4}
    (hy : q.2 ∈ ψ.source) (himage : R q.1 (ψ q.2) ∈ ψ.target) :
    ContMDiffAt (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞ (uncurry (discCoordinate R ψ)) q := by
  exact (ψ.symm.contMDiffOn.contMDiffAt (ψ.open_target.mem_nhds himage)).comp q
    (hR.contMDiffAt.comp q (contMDiffAt_fst.prodMk
      ((ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hy)).comp q contMDiffAt_snd)))

/-- A smooth scalar cutoff globalizes a locally smooth displacement, including
when parameter and spatial variables have different dimensions. -/
theorem contDiff_cutoff_family {χ : FragmentParameter × E4 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) {v : FragmentParameter × E4 → E4}
    (hv : ∀ q ∈ tsupport χ, ContDiffAt ℝ ∞ v q) :
    ContDiff ℝ ∞ (fun q => χ q • v q) := by
  refine contDiff_iff_contDiffAt.mpr fun q => ?_
  by_cases hq : q ∈ tsupport χ
  · exact hχ.contDiffAt.smul (hv q hq)
  · exact (contDiffAt_const (c := (0 : E4))).congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq.mp hq).mono fun w hw => by
        simp only [hw, Pi.zero_apply, zero_smul])

/-- A stationary residual has exactly the identity derivative in every valid chart. -/
theorem fderiv_discCoordinate_id
    {R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X}
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞) {p : FragmentParameter}
    (hp : R p = Diffeomorph.refl (𝓡 4) X ∞) {y : E4} (hy : y ∈ ψ.source) :
    fderiv ℝ (discCoordinate R ψ p) y = ContinuousLinearMap.id ℝ E4 := by
  exact (show discCoordinate R ψ p =ᶠ[𝓝 y] id from
    Filter.eventually_of_mem (ψ.open_source.mem_nhds hy) (fun z hz =>
      (congrArg ψ.symm (congrFun (congrArg DFunLike.coe hp) (ψ z))).trans
        (ψ.left_inv hz))).fderiv_eq.trans fderiv_id

/-- C¹ bounds for a new residual follow from its own smoothness and stationarity.
The bounds hold on an open parameter neighbourhood of any compact stationary set. -/
theorem exists_residual_coordinate_neighbourhood
    {R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X}
    (hR : ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
      (fun q : FragmentParameter × X => R q.1 q.2))
    {T : Set FragmentParameter}
    (hstationary : ∀ p ∈ T, R p = Diffeomorph.refl (𝓡 4) X ∞)
    (ψ : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 X ∞)
    {K : Set E4} (hK : IsCompact K) (hsource : K ⊆ ψ.source)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set FragmentParameter, IsOpen U ∧ T ⊆ U ∧
      ∀ p ∈ U, ∀ y ∈ K, R p (ψ y) ∈ ψ.target ∧
        ‖discCoordinate R ψ p y - y‖ < ε ∧
        ‖fderiv ℝ (discCoordinate R ψ p) y - ContinuousLinearMap.id ℝ E4‖ < ε := by
  have hnear (p : FragmentParameter) (hp : p ∈ T) (y : E4) (hy : y ∈ K) :
      ∀ᶠ q : FragmentParameter × E4 in 𝓝 (p, y),
        R q.1 (ψ q.2) ∈ ψ.target ∧
        ‖discCoordinate R ψ q.1 q.2 - q.2‖ < ε ∧
        ‖fderiv ℝ (discCoordinate R ψ q.1) q.2 - ContinuousLinearMap.id ℝ E4‖ < ε := by
    have himage : R p (ψ y) ∈ ψ.target := by
      simpa only [hstationary p hp, Diffeomorph.coe_refl, id_eq] using ψ.map_source (hsource hy)
    have hf := contMDiffAt_discCoordinate hR ψ (q := (p, y)) (hsource hy) himage
    have hval : ∀ᶠ q : FragmentParameter × E4 in 𝓝 (p, y),
        ‖discCoordinate R ψ q.1 q.2 - q.2‖ < ε :=
      (hf.continuousAt.sub continuousAt_snd).norm.eventually_lt continuousAt_const
        (by simpa only [Pi.sub_apply, uncurry_apply_pair, discCoordinate,
          hstationary p hp, Diffeomorph.coe_refl, id_eq, PartialDiffeomorph.symm,
          ψ.left_inv (hsource hy),
          sub_self, norm_zero] using hε)
    have hderiv : ∀ᶠ q : FragmentParameter × E4 in 𝓝 (p, y),
        ‖fderiv ℝ (discCoordinate R ψ q.1) q.2 - ContinuousLinearMap.id ℝ E4‖ < ε :=
      (((hf.fderiv_right (n := 0) (by simp)).continuousAt).sub
        continuousAt_const).norm.eventually_lt
        continuousAt_const (by simpa only [Pi.sub_apply,
          fderiv_discCoordinate_id ψ (hstationary p hp) (hsource hy), sub_self, norm_zero] using hε)
    have hmove : ContinuousAt (fun q : FragmentParameter × E4 => R q.1 (ψ q.2)) (p, y) :=
      hR.continuous.continuousAt.comp (continuousAt_fst.prodMk
        ((ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds (hsource hy))).continuousAt.comp
          continuousAt_snd))
    exact Filter.Eventually.and (hmove.preimage_mem_nhds (ψ.open_target.mem_nhds himage))
      (hval.and hderiv)
  exact ⟨interior {p | ∀ y ∈ K, R p (ψ y) ∈ ψ.target ∧
      ‖discCoordinate R ψ p y - y‖ < ε ∧
      ‖fderiv ℝ (discCoordinate R ψ p) y - ContinuousLinearMap.id ℝ E4‖ < ε},
    isOpen_interior, fun p hp => mem_interior_iff_mem_nhds.mpr
      (hK.eventually_forall_of_forall_eventually (fun y hy => hnear p hp y hy)),
    fun _ hp => interior_subset hp⟩

/-- Localize a smooth stationary residual family with one parameter cutoff.
All parameters yield small smooth displacements; near the stationary compact set
these are the exact spatial cutoff corrections. -/
theorem exists_residual_cutoff_family
    {R : FragmentParameter → X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X}
    (hR : ContMDiff (FragmentModel.prod (𝓡 4)) (𝓡 4) ∞
      (fun q : FragmentParameter × X => R q.1 q.2))
    {T : Set FragmentParameter} (hT : IsCompact T)
    (hstationary : ∀ p ∈ T, R p = Diffeomorph.refl (𝓡 4) X ∞)
    (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X)
    {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ) :
    ∃ (U : Set FragmentParameter) (u : FragmentParameter → E4 → E4),
      IsOpen U ∧ T ⊆ U ∧ ContDiff ℝ ∞ (uncurry u) ∧
      (∀ p, LipschitzWith (1 / 2) (u p)) ∧
      (∀ p y, y ∉ tsupport χ → u p y = 0) ∧
      (∀ p ∈ U, ∀ y, χ y = 1 → f (y + u p y) = R p (f y)) ∧
      (∀ p y, R p (f y) = f y → u p y = 0) := by
  obtain ⟨ε, hε, hlocal⟩ := exists_lipschitz_cutoff_displacement hχ hcompact
  obtain ⟨V, hV, hTV, hsmall⟩ := exists_residual_coordinate_neighbourhood hR hstationary
    (globalDiscChart f) hcompact (by simp) hε
  obtain ⟨θ, hθ, hθrange, hTθ, -, hθV⟩ := hT.exists_contDiff_cutoff hV hTV
  refine ⟨interior (θ ⁻¹' {1}),
    fun p y => θ p • (χ y • (discCoordinate R (globalDiscChart f) p y - y)),
    isOpen_interior, hTθ, ?_, ?_, ?_, ?_, ?_⟩
  · suffices ContDiff ℝ ∞ (fun q : FragmentParameter × E4 =>
        (θ q.1 * χ q.2) • (discCoordinate R (globalDiscChart f) q.1 q.2 - q.2)) from
      by simpa only [Function.uncurry_def, mul_smul] using this
    refine contDiff_cutoff_family ((hθ.comp contDiff_fst).mul (hχ.comp contDiff_snd)) ?_
    intro q hq
    have hq' : q.1 ∈ V ∧ q.2 ∈ tsupport χ :=
      ⟨hθV ((tsupport_comp_subset_preimage θ continuous_fst) (tsupport_mul_subset_left hq)),
        (tsupport_comp_subset_preimage χ continuous_snd) (tsupport_mul_subset_right hq)⟩
    exact (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffAt_discCoordinate hR (globalDiscChart f) (q := q) (by simp)
        (hsmall q.1 hq'.1 q.2 hq'.2).1).comp q
          (contDiff_fst.contMDiff.contMDiffAt.prodMk contDiff_snd.contMDiff.contMDiffAt))).sub
        contDiffAt_snd
  · intro p
    by_cases hp : p ∈ tsupport θ
    · refine (hlocal (discCoordinate R (globalDiscChart f) p) ?_
        (fun y hy => (hsmall p (hθV hp) y hy).2.1.le)
        (fun y hy => (hsmall p (hθV hp) y hy).2.2.le)).2.2.const_smul_of_norm_le_one
          (by simpa only [Real.norm_of_nonneg (hθrange (mem_range_self p)).1] using
            (hθrange (mem_range_self p)).2)
      exact fun y hy => contMDiffAt_iff_contDiffAt.mp
        ((contMDiffAt_discCoordinate hR (globalDiscChart f) (q := (p, y)) (by simp)
          (hsmall p (hθV hp) y hy).1).comp y (contMDiffAt_const.prodMk contMDiffAt_id))
    · exact LipschitzWith.of_dist_le_mul fun x y => by
        simpa only [image_eq_zero_of_notMem_tsupport hp, zero_smul, dist_self] using
          mul_nonneg (NNReal.coe_nonneg (1 / 2)) (dist_nonneg (x := x) (y := y))
  · exact fun p y hy => by simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul, smul_zero]
  · intro p hp y hy
    have hpθ : θ p = 1 := mem_singleton_iff.mp (mem_preimage.mp (interior_subset hp))
    have hmem : p ∈ V ∧ y ∈ tsupport χ :=
      ⟨hθV (subset_tsupport θ (by simp [mem_support, hpθ])),
        subset_tsupport χ (by simp [mem_support, hy])⟩
    simpa only [hpθ, hy, one_smul, add_sub_cancel, discCoordinate,
      PartialDiffeomorph.symm, globalDiscChart_apply] using
      (globalDiscChart f).right_inv (hsmall p hmem.1 y hmem.2).1
  · exact fun p y hpy => by
      simp [discCoordinate, globalDiscChart, hpy, PartialDiffeomorph.symm,
        Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

end ExoticS4.Movie
