module

public import ExoticS4.Lib.Movie.LeeGraftGeometry
import ExoticS4.Lib.Movie.LinkCharts
import TauCeti.Topology.Connected.Basic
public import TauCeti.AlgebraicTopology.Cellular.Dimension
public import TauCeti.Geometry.Manifold.Exhaustion
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.Morse.Generic.Inequalities
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Orientation

/-!
# Finite homology models of the compact Lee sheets

A compact core is a regular sublevel of the actual smooth continuation. A
proper Morse replacement provides finitely many cells and bounds their
dimensions by the dimension of the continuation (F l.1294–1306, 1351–1354).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Set Filter Function Metric Module TauCeti Topology Topology.RelCWComplex
open scoped Manifold ContDiff ContinuousMap RealInnerProductSpace

/-- The finite-type input in the surface Euler formula. The cellular model
ensures genuinely finite homology ranks, and the surface dimension bounds
the degrees appearing in the Euler number (F l.1294–1306). -/
structure FiniteSurfaceType (X : Type) [TopologicalSpace X] : Prop where
  finiteCW : FiniteCWType X
  betti_vanish : ∀ n ≥ 3, bettiNumber ℚ X n = 0

/-- The finite-type certificate transfers along a homotopy equivalence
(F l.1294–1306). -/
theorem FiniteSurfaceType.of_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (h : FiniteSurfaceType Y) : FiniteSurfaceType X where
  finiteCW := letI := h.finiteCW; e.finiteCWType
  betti_vanish n hn := (e.bettiNumber_eq ℚ n).trans (h.betti_vanish n hn)

/-- A compact regular sublevel of a smooth boundaryless two-manifold has a
finite CW model with cells of dimension at most two. The ambient continuation
can be noncompact (F l.1294–1306). -/
private theorem finiteSurfaceType_of_regularSublevel {M : Type} [TopologicalSpace M]
    [T2Space M] [SigmaCompactSpace M] [ChartedSpace (Fin 2 → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M] {f : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ f)
    (hreg : IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) f 0)
    (hK : IsCompact {x | f x ≤ 0}) : FiniteSurfaceType {x | f x ≤ 0} := by
  let I := 𝓘(ℝ, Fin 2 → ℝ)
  let K : Set M := {x | f x ≤ 0}
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let A := CompactExhaustion.choice M
  obtain ⟨j, hj⟩ := A.exists_superset_of_isCompact hK
  let N := interior (A (j + 1))
  have hKN : K ⊆ N := hj.trans (A.subset_interior_succ j)
  have hN : IsCompact (closure N) := (A.isCompact _).of_isClosed_subset isClosed_closure
    (closure_minimal interior_subset (A.isCompact _).isClosed)
  obtain ⟨q, hqP, hq₀, hqN⟩ :=
    (exists_contMDiffMap_isProperMap_nonneg_eqOn_zero_iff_isCompact_closure I).mpr hN
  obtain ⟨l, hl⟩ := (hK.image hf.continuous).bddBelow
  let lb := min l 0
  have hlb (x : M) : lb ≤ f x := by
    by_cases hx : x ∈ K
    · exact (min_le_left _ _).trans (hl (mem_image_of_mem _ hx))
    · exact (min_le_right _ _).trans (le_of_not_ge hx)
  let F : M → ℝ := fun x => f x + q x
  have hF : ContMDiff I 𝓘(ℝ) ∞ F := hf.add q.contMDiff
  have hFP : IsProperMap F := isProperMap_iff_isCompact_preimage.mpr
    ⟨hF.continuous, fun S hS => by
      obtain ⟨u, hu⟩ := hS.bddAbove
      exact (hqP.isCompact_preimage (isCompact_Icc (a := 0) (b := u - lb))).of_isClosed_subset
        (hS.isClosed.preimage hF.continuous) fun x hx =>
          ⟨hq₀ x, by linarith [hlb x, show F x ≤ u from hu hx]⟩⟩
  have hFK : {x | F x ≤ 0} = K := by
    ext x
    change F x ≤ 0 ↔ f x ≤ 0
    exact ⟨fun h => le_trans (le_add_of_nonneg_right (hq₀ x)) h,
      fun h => by simpa [F, hqN (hKN h)] using h⟩
  have hFreg : IsRegularValue I 𝓘(ℝ) F 0 := isRegularValue_iff.mpr fun x hx => by
    have hxK : x ∈ K := hFK ▸ hx.le
    have he : F =ᶠ[𝓝 x] f := by
      filter_upwards [isOpen_interior.mem_nhds (hKN hxK)] with y hy
      simp [F, hqN hy]
    have hx₀ : f x = 0 := he.eq_of_nhds.symm.trans hx
    rw [isRegularPoint_iff_mvfderiv_ne_zero, he.mvfderiv_eq]
    exact isRegularPoint_iff_mvfderiv_ne_zero.mp (isRegularValue_iff.mp hreg x hx₀)
  obtain ⟨g, hg, hFg, hsub⟩ :=
    exists_isMorse_isRegularValue_sublevel_eq hF hFP one_pos {0} (by simpa using hFreg)
  obtain ⟨hg₀, hgK⟩ := hsub 0 (by simp)
  let a := lb - 2
  have ha (x : M) : a < g x := by
    have h := (abs_lt.mp (hFg x)).1
    change -1 < g x - (f x + q x) at h
    dsimp [a]
    linarith [hlb x, hq₀ x]
  have ha₀ : a ≤ 0 := by dsimp [a, lb]; linarith [min_le_right l (0 : ℝ)]
  have hag : IsRegularValue I 𝓘(ℝ) g a :=
    isRegularValue_of_notMem_range (fun ⟨x, hx⟩ => (ha x).ne' hx)
  let : IsEmpty {x | g x ≤ a} := ⟨fun x => (ha x).not_ge x.property⟩
  have hband : IsCompact (g ⁻¹' Icc a 0) :=
    (hFP.isCompact_preimage (isCompact_Icc (a := a - 1) (b := 1))).of_isClosed_subset
      (isClosed_Icc.preimage hg.contMDiff.continuous) fun x hx => by
        obtain ⟨h₁, h₂⟩ := abs_lt.mp (hFg x)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨W, _, _, _, hW, ⟨e⟩, hcells⟩ := hg.exists_cwComplex_homotopyEquiv_sublevel
    ha₀ hband hag hg₀ PEmpty.{1} Homeomorph.empty.toHomotopyEquiv
  let : RelCWComplex.Finite (univ : Set W) := hW
  let model := ((Homeomorph.setCongr (hgK.trans hFK).symm).toHomotopyEquiv.trans e.symm).trans
    (Homeomorph.Set.univ W).symm.toHomotopyEquiv
  refine ⟨model.finiteCWType, fun n hn => ?_⟩
  have hcrit : {x ∈ criticalPoints I g ∩ g ⁻¹' Ioc a 0 | manifoldMorseIndex I g x = n} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => by
      have hindex : manifoldMorseIndex I g x ≤ 2 :=
        manifoldMorseIndex_le_finrank.trans_eq (Module.finrank_fin_fun ℝ)
      exact (not_le_of_gt (lt_of_lt_of_le (by decide : 2 < 3) hn)) (hx.2 ▸ hindex)
  have : IsEmpty (cell (univ : Set PEmpty.{1}) n) := ⟨fun c => (map n c 0).elim⟩
  have : IsEmpty (cell (univ : Set W) n) := (ENat.card_eq_zero_iff_empty _).mp (by
    rw [hcells, hcrit, encard_empty, (ENat.card_eq_zero_iff_empty _).mpr inferInstance, zero_add])
  rw [bettiNumber_def]
  exact ModuleCat.finrank_eq_zero_of_isZero
    (model.isZero_singularHomology_of_isEmpty_cell (ModuleCat.of ℚ ℚ) n)

/-- The compact core is a regular sublevel of an oriented continuation.
Its boundary equation records the incoming spheres and the chosen conical
cut, for the intrinsic capping of the sheets (F l.590–598, 1294–1306). -/
theorem exists_regular_core_of_strict_cut {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) {R r : ℝ} (hR : 0 < R) (hr : r < R)
    (hballs : ∀ j, F.chart j '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) R)
    (hcone : ∀ y : E4, r ≤ ‖y‖ → F.surface.f y = L.f y ∧
      (y ∈ F.surface.carrier ↔ y ∈ L.cone)) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SigmaCompactSpace M)
      (_ : ChartedSpace (Fin 2 → ℝ) M) (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M)
      (f : M → ℝ), Nonempty (Manifold.Orientation 𝓘(ℝ, Fin 2 → ℝ) M (Fin 2)) ∧
      ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) ∞ f ∧
      IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ) f 0 ∧
      ∃ e : Core F R ≃ₜ {x | f x ≤ 0}, ∀ x,
        f (e x).val = 0 ↔ ‖x.val.val‖ = R ∨
          x.val.val ∈ ⋃ j, F.chart j '' sphere (0 : E4) 1 := by
  obtain ⟨C⟩ := exists_regularContinuation F.isFramedSurface
  let g := fun j => (exists_inputBallFunction (F.isBallChart j)).some
  let := C.chartedSpace
  let := C.isManifold
  let I := 𝓘(ℝ, Fin 2 → ℝ)
  let : LocallyCompactSpace C.sheet.carrier := Manifold.locallyCompact_of_finiteDimensional I
  let b : C^∞⟮𝓡 4, E4; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun y => R ^ 2 - ‖y‖ ^ 2, contMDiff_const.sub (contDiff_norm_sq ℝ).contMDiff⟩
  let s : C.sheet.carrier → ℝ := fun x => b x.val
  let c := FillingCut.cut F g C
  let f : C.sheet.carrier → ℝ := c * s
  have hs : ContMDiff I 𝓘(ℝ) ∞ s := b.contMDiff.comp C.isSmoothEmbedding.contMDiff
  have hc : ContMDiff I 𝓘(ℝ) ∞ c := FillingCut.smooth_cut F g C
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := hc.mul hs
  have hcneg (x : C.sheet.carrier) (hx : R ≤ ‖x.val‖) : c x < 0 := by
    apply neg_lt_zero.mpr
    exact Finset.prod_pos fun j _ => lt_of_not_ge fun h =>
      (not_lt_of_ge hx) (mem_ball_zero_iff.mp (hballs j ((Set.ext_iff.mp (g j).nonpos _).mp h)))
  have hspos (x : C.sheet.carrier) (hx : ‖x.val‖ < R) : 0 < s x := by
    change 0 < R ^ 2 - ‖x.val‖ ^ 2
    nlinarith [norm_nonneg x.val]
  have hsneg (x : C.sheet.carrier) (hx : R < ‖x.val‖) : s x < 0 := by
    change R ^ 2 - ‖x.val‖ ^ 2 < 0
    nlinarith
  have hszero (x : C.sheet.carrier) (hx : ‖x.val‖ = R) : s x = 0 := by
    change R ^ 2 - ‖x.val‖ ^ 2 = 0
    rw [hx, sub_self]
  have hsub (x : C.sheet.carrier) :
      f x ≤ 0 ↔ x.val ∈ F.surface.carrier ∧ ‖x.val‖ ≤ R := by
    change c x * s x ≤ 0 ↔ _
    rw [← FillingCut.cut_nonpos F g C x]
    change c x * s x ≤ 0 ↔ c x ≤ 0 ∧ ‖x.val‖ ≤ R
    rcases lt_trichotomy ‖x.val‖ R with h | h | h
    · exact ⟨fun hx => ⟨nonpos_of_mul_nonpos_left hx (hspos x h), h.le⟩,
        fun hx => mul_nonpos_of_nonpos_of_nonneg hx.1 (hspos x h).le⟩
    · simp [hszero x h, h, (hcneg x h.ge).le]
    · simp [(mul_pos_of_neg_of_neg (hcneg x h.le) (hsneg x h)).not_ge, h.not_ge]
  have hreg : IsRegularValue I 𝓘(ℝ) f 0 := isRegularValue_iff.mpr fun x hx => by
    change c x * s x = 0 at hx
    rcases mul_eq_zero.mp hx with h | h
    · have hn : ‖x.val‖ < R := lt_of_not_ge fun he => (hcneg x he).ne h
      exact regularPoint_mul_of_zero (hc x) (hs x) h (hspos x hn).ne'
        (isRegularValue_iff.mp (FillingCut.regular_cut F g C) x h)
    · have hn : ‖x.val‖ = R := by
        rcases lt_trichotomy ‖x.val‖ R with he | he | he
        · exact ((hspos x he).ne' h).elim
        · exact he
        · exact ((hsneg x he).ne h).elim
      have hxC : x.val ∈ F.surface.carrier :=
        (FillingCut.cut_nonpos F g C x).mp (hcneg x hn.ge).le
      have hxcone := (hcone x.val (hr.le.trans hn.ge)).2.mp hxC
      let v := (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val).symm x.val
      have heq : F.surface.f =ᶠ[𝓝 x.val] L.f := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
          (show r < ‖x.val‖ from hn ▸ hr)] with y hy
        exact (hcone y (le_of_lt hy)).1
      have hv : mvfderiv (𝓡 4) F.surface.f x.val v = 0 := by
        rw [heq.mvfderiv_eq]
        simpa only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, v,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using
          framedLink_fderiv_radial L hxcone
      have hb : mvfderiv (𝓡 4) b x.val v ≠ 0 := by
        change mvfderiv (𝓡 4) (fun y : E4 => R ^ 2 - ‖y‖ ^ 2) x.val v ≠ 0
        simp only [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, v,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
          fderiv_const_sub, (hasStrictFDerivAt_norm_sq x.val).hasFDerivAt.fderiv,
          neg_apply, add_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hn, neg_ne_zero,
          two_nsmul]
        positivity
      rw [show f = s * c from mul_comm _ _]
      exact regularPoint_mul_of_zero (hs x) (hc x) h (hcneg x hn.ge).ne
        (C.regular_restrict_of_tangent b x v hv hb)
  let homeo : Core F R ≃ₜ {x | f x ≤ 0} :=
    { toFun := fun x => ⟨⟨x.val.val, ((C.carrier_iff _).mp x.val.property).1,
        ((C.carrier_iff _).mp x.val.property).2.1⟩, (hsub _).mpr ⟨x.val.property, x.property⟩⟩
      invFun := fun x => ⟨⟨x.val.val, ((hsub _).mp x.property).1⟩, ((hsub _).mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨C.sheet.carrier, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, f, ⟨C.orientation stdOrientation⟩, hf, hreg, homeo, ?_⟩
  intro x
  change c (homeo x).val * s (homeo x).val = 0 ↔ _
  rw [mul_eq_zero, or_comm]
  refine or_congr ?_ ?_
  · change R ^ 2 - ‖x.val.val‖ ^ 2 = 0 ↔ ‖x.val.val‖ = R
    constructor
    · intro h
      nlinarith [norm_nonneg x.val.val, x.property]
    · intro h
      rw [h, sub_self]
  · exact neg_eq_zero.trans (FillingCut.product_zero F g x.val.val)

private theorem finiteSurfaceType_core_of_strict_cut {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) {R r : ℝ} (hR : 0 < R) (hr : r < R)
    (hballs : ∀ j, F.chart j '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) R)
    (hcone : ∀ y : E4, r ≤ ‖y‖ → F.surface.f y = L.f y ∧
      (y ∈ F.surface.carrier ↔ y ∈ L.cone)) : FiniteSurfaceType (Core F R) := by
  obtain ⟨M, _, _, _, _, _, f, _, hf, hreg, homeo, _⟩ :=
    exists_regular_core_of_strict_cut F hR hr hballs hcone
  let := compactSpace_core F R
  have hK : IsCompact {x | f x ≤ 0} :=
    isCompact_iff_compactSpace.mpr (homeo.compactSpace)
  exact FiniteSurfaceType.of_equiv homeo.toHomotopyEquiv
    (finiteSurfaceType_of_regularSublevel hf hreg hK)

/-- The closed, collared and eventually conical carrier in a ball filling has
finite surface type. The comparison uses a cutoff strictly beyond every input
ball and within the conical end (F l.1294–1306, 1351–1354). -/
theorem finiteSurfaceType_carrier {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) : FiniteSurfaceType F.surface.carrier := by
  obtain ⟨r, hr, hb, hc⟩ := F.exists_radius
  let R := r + 1
  have hrR : r < R := lt_add_one r
  let e : EndRadius F := ⟨R, hr.trans hrR, fun y hy => (hc y (hrR.le.trans hy)).2⟩
  exact FiniteSurfaceType.of_equiv e.coreHomotopyEquiv
    (finiteSurfaceType_core_of_strict_cut F e.pos hrR
      (fun j => (hb j).trans (ball_subset_ball hrR.le)) hc)

/-- Every conical core has the finite two-dimensional homology of the
original carrier, including the unit core used for substitution
(F l.1294–1306, 1351–1354). -/
theorem finiteSurfaceType_core {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) (e : EndRadius F) : FiniteSurfaceType (Core F e.radius) :=
  FiniteSurfaceType.of_equiv e.coreHomotopyEquiv.symm (finiteSurfaceType_carrier F)


variable {H : FramedLink → Type} {L : FramedLink} {F : BallFilling H L}

/-- The two types of boundary points on the compact core: those on the
outgoing cut and those on one of the closed input spheres (F l.590–598). -/
abbrev CoreBoundary (e : EndRadius F) :=
  {x : Core F e.radius // ‖x.val.val‖ = e.radius ∨
    x.val.val ∈ ⋃ i, F.chart i '' sphere (0 : E4) 1}

variable (e : EndRadius F)
  (inside : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) e.radius)

private theorem norm_outputPoint (z : linkSupport L) : ‖(e.point z).val‖ = e.radius := by
  change ‖e.radius • z.val‖ = e.radius
  rw [norm_smul, Real.norm_of_nonneg e.pos.le, mem_sphere_zero_iff_norm.mp z.property.2, mul_one]

include inside in
private theorem inputPoint_inside (i : Fin F.n) (z : linkSupport (F.link i)) :
    ‖(inputPoint F i z).val‖ < e.radius :=
  mem_ball_zero_iff.mp (inside i (mem_image_of_mem _ (sphere_subset_closedBall z.property.2)))

include inside in
private def coreBoundaryPoint :
    linkSupport L ⊕ ((i : Fin F.n) × linkSupport (F.link i)) → CoreBoundary e
  | .inl z => ⟨⟨e.point z, (norm_outputPoint e z).le⟩, .inl (norm_outputPoint e z)⟩
  | .inr ⟨i, z⟩ => ⟨⟨inputPoint F i z, (inputPoint_inside e inside i z).le⟩,
      .inr (mem_iUnion.mpr ⟨i, mem_image_of_mem _ z.property.2⟩)⟩

include inside in
/-- The cutoff boundary is parametrized by the actual outgoing and input
links. The parametrization is the radial ray at the cutoff on the outgoing
bank and the original closed ball chart on each incoming bank
(F l.590–598, 1294–1306). -/
@[no_expose] def coreBoundaryHomeomorph :
    (linkSupport L ⊕ ((i : Fin F.n) × linkSupport (F.link i))) ≃ₜ CoreBoundary e := by
  let g := coreBoundaryPoint e inside
  have inj : Injective g := by
    intro z w h
    have he := congrArg (fun x : CoreBoundary e => x.val.val.val) h
    rcases z with z | ⟨i, z⟩ <;> rcases w with w | ⟨j, w⟩
    · exact congrArg Sum.inl (Subtype.ext (smul_right_injective E4 e.pos.ne' he))
    · exact ((inputPoint_inside e inside j w).ne
        ((congrArg norm he).symm.trans (norm_outputPoint e z))).elim
    · exact ((inputPoint_inside e inside i z).ne
        ((congrArg norm he).trans (norm_outputPoint e w))).elim
    · change F.chart i z.val = F.chart j w.val at he
      have hij : i = j := by
        by_contra hn
        exact disjoint_left.mp (F.disjoint hn)
          (mem_image_of_mem _ (sphere_subset_closedBall z.property.2))
          (he.symm ▸ mem_image_of_mem _ (sphere_subset_closedBall w.property.2))
      subst j
      obtain ⟨U, _, hU, hInjective, _⟩ := F.isBallChart i
      exact congrArg (fun a : linkSupport (F.link i) =>
        (Sum.inr ⟨i, a⟩ : linkSupport L ⊕ ((j : Fin F.n) × linkSupport (F.link j))))
        (Subtype.ext (hInjective (hU (sphere_subset_closedBall z.property.2))
          (hU (sphere_subset_closedBall w.property.2)) he))
  have surj : Surjective g := by
    intro x
    rcases x.property with h | h
    · let z : linkSupport L := ⟨e.radius⁻¹ • x.val.val.val,
        (L.smul_mem_cone _ (inv_pos.mpr e.pos) _).mpr
          ((e.cone _ h.ge).mp x.val.val.property),
        mem_sphere_zero_iff_norm.mpr (by simp [norm_smul, h, abs_of_pos e.pos, e.pos.ne'])⟩
      exact ⟨.inl z, Subtype.ext (Subtype.ext (Subtype.ext (by
        change e.radius • (e.radius⁻¹ • x.val.val.val) = x.val.val.val
        simp [smul_smul, e.pos.ne'])))⟩
    · obtain ⟨i, y, hy, hey⟩ := mem_iUnion.mp h
      have hl : y ∈ (F.link i).cone :=
        (((subset_of_mem_nhdsSet (F.collar i)) hy).2 (mem_sphere_zero_iff_norm.mp hy).ge).mp
          (hey.symm ▸ x.val.val.property)
      exact ⟨.inr ⟨i, ⟨y, hl, hy⟩⟩, Subtype.ext (Subtype.ext (Subtype.ext hey))⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨inj, surj⟩)
    (continuous_sum_dom.mpr ⟨(e.continuous_point.subtype_mk _).subtype_mk _,
      continuous_sigma fun i => ((continuous_inputPoint F i).subtype_mk _).subtype_mk _⟩)

@[simp]
theorem coreBoundaryHomeomorph_inl (z : linkSupport L) :
    (coreBoundaryHomeomorph e inside (.inl z)).val.val = e.point z := by
  change (coreBoundaryPoint e inside (.inl z)).val.val = _
  rfl

@[simp]
theorem coreBoundaryHomeomorph_inr (i : Fin F.n) (z : linkSupport (F.link i)) :
    (coreBoundaryHomeomorph e inside (.inr ⟨i, z⟩)).val.val = inputPoint F i z := by
  change (coreBoundaryPoint e inside (.inr ⟨i, z⟩)).val.val = _
  rfl


private def componentsOfDiscreteFibres {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology B] {q : A → B} (hq : Continuous q)
    (fibres : ∀ b : B, IsConnected (q ⁻¹' {b})) : ConnectedComponents A ≃ B := by
  refine Equiv.ofBijective hq.connectedComponentsLift ⟨?_, ?_⟩
  · intro a b eq
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    change q x = q y at eq
    exact (ConnectedComponents.coe_eq_coe'.mpr
      ((fibres (q x)).isPreconnected.subset_connectedComponent rfl eq.symm)).symm
  · intro b
    obtain ⟨x, hx⟩ := (fibres b).nonempty
    exact ⟨.mk x, hx⟩

private theorem isConnected_linkFibre (ℓ : FramedLink) (j : LinkComponent ℓ) :
    IsConnected (ConnectedComponents.mk ⁻¹' {j} : Set (linkSupport ℓ)) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe j
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

/-- The connected boundary components of a cutoff sheet are indexed by the
incident outgoing and incoming circles, using their actual placements
(F l.590–598, 1294–1306). -/
@[no_expose] def coreBoundaryComponents (c : Sheet F)
    (inside : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) e.radius) :
    ConnectedComponents {x : CoreBoundary e // ConnectedComponents.mk x.val.val = c} ≃
      {j // e.outputSheet j = c} ⊕
        {j : (i : Fin F.n) × LinkComponent (F.link i) // inputSheet F j.1 j.2 = c} := by
  let Points := linkSupport L ⊕ ((i : Fin F.n) × linkSupport (F.link i))
  let Incoming := (i : Fin F.n) × LinkComponent (F.link i)
  let Circles := LinkComponent L ⊕ Incoming
  let read : Points → Circles := Sum.map ConnectedComponents.mk
    (Sigma.map id fun _ => ConnectedComponents.mk)
  let sheet : Circles → Sheet F := Sum.elim e.outputSheet (fun j => inputSheet F j.1 j.2)
  let p := coreBoundaryHomeomorph e inside
  have hread : Continuous read := continuous_sum_dom.mpr
    ⟨continuous_inl.comp ConnectedComponents.continuous_coe,
      continuous_inr.comp (continuous_sigma_map.mpr fun _ => ConnectedComponents.continuous_coe)⟩
  have hsheet (x : Points) : sheet (read x) = ConnectedComponents.mk (p x).val.val := by
    rcases x with z | ⟨i, z⟩
    · exact (congrArg ConnectedComponents.mk (coreBoundaryHomeomorph_inl e inside z)).symm
    · exact (congrArg ConnectedComponents.mk (coreBoundaryHomeomorph_inr e inside i z)).symm
  have hfibres (j : Circles) : IsConnected (read ⁻¹' {j}) := by
    rcases j with j | ⟨i, j⟩
    · have hset : read ⁻¹' {Sum.inl j} = Sum.inl '' (ConnectedComponents.mk ⁻¹' {j}) := by
        ext (x | ⟨k, x⟩) <;> simp [read, Points, Circles]
      rw [hset]
      exact (isConnected_linkFibre L j).image _ continuous_inl.continuousOn
    · let insert : linkSupport (F.link i) → Points := fun z => .inr ⟨i, z⟩
      have hset : read ⁻¹' {Sum.inr ⟨i, j⟩} = insert '' (ConnectedComponents.mk ⁻¹' {j}) := by
        ext (x | ⟨k, x⟩)
        · simp [read, insert, Points, Circles]
        · constructor
          · intro h
            change (Sum.inr (⟨k, ConnectedComponents.mk x⟩ : Incoming) : Circles) =
              Sum.inr ⟨i, j⟩ at h
            have h' := Sum.inr.inj h
            have hki : k = i := congrArg Sigma.fst h'
            subst k
            have hj := Sigma.mk.inj h'
            exact ⟨x, eq_of_heq hj.2, rfl⟩
          · rintro ⟨z, hz, he⟩
            change ConnectedComponents.mk z = j at hz
            rw [← he]
            exact congrArg (fun j' : LinkComponent (F.link i) => (Sum.inr ⟨i, j'⟩ : Circles)) hz
      rw [hset]
      exact (isConnected_linkFibre (F.link i) j).image _
        (show Continuous insert from continuous_inr.comp (continuous_sigmaMk (i := i))).continuousOn
  let region : Set Points := {x | sheet (read x) = c}
  let Region := ↥region
  let Index := {j : Circles // sheet j = c}
  let q : Region → Index := fun x => ⟨read x.val, x.property⟩
  have qcont : Continuous q := (hread.comp continuous_subtypeVal).subtype_mk _
  have qfibres (j : Index) : IsConnected (q ⁻¹' {j}) := by
    have hset : (Subtype.val : Region → Points) '' (q ⁻¹' {j}) = read ⁻¹' {j.val} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact congrArg Subtype.val (show q y = j from hy)
      · intro hx
        refine ⟨⟨x, ?_⟩, ?_, rfl⟩
        · exact (congrArg sheet (show read x = j.val from hx)).trans j.property
        · exact Subtype.ext hx
    have hind : IsInducing (Subtype.val : Region → Points) := IsInducing.subtypeVal
    exact hind.isConnected_image.mp (hset.symm ▸ hfibres j.val)
  let p' : Region ≃ₜ {x : CoreBoundary e // ConnectedComponents.mk x.val.val = c} :=
    p.subtype (fun x => (hsheet x).symm ▸ Iff.rfl)
  have hp_connected : Bijective p'.symm.continuous.connectedComponentsMap :=
    p'.symm.isQuotientMap.isCoinducing.connectedComponentsMap_bijective
      (fun x => by
        rw [show p'.symm ⁻¹' {x} = {p' x} by ext y; simp [Homeomorph.symm_apply_eq]]
        exact isConnected_singleton)
  exact (Equiv.ofBijective _ hp_connected).trans
    ((componentsOfDiscreteFibres qcont qfibres).trans Equiv.subtypeSum)


/-- Each sheet has a compact connected oriented model with its boundary
identified pointwise with the incident part of the original cutoff boundary.
The model is intrinsically two-dimensional, even for knotted boundary links
(F l.590–598, 1294–1306). -/
theorem exists_compact_oriented_sheet (F : BallFilling H L) (c : Sheet F) :
    ∃ (e : EndRadius F) (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : SecondCountableTopology N) (_ : CompactSpace N) (_ : ConnectedSpace N)
      (_ : ChartedSpace (EuclideanHalfSpace 2) N) (_ : IsManifold (𝓡∂ 2) ∞ N),
      (∀ j, F.chart j '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) e.radius) ∧
      Nonempty (Manifold.Orientation (𝓡∂ 2) N (Fin 2)) ∧
      Nonempty ({x : F.surface.carrier // ConnectedComponents.mk x = c} ≃ₕ N) ∧
      Nonempty (↥((𝓡∂ 2).boundary N) ≃ₜ
        {x : CoreBoundary e // ConnectedComponents.mk x.val.val = c}) := by
  obtain ⟨r, hr, hballs, hcone⟩ := F.exists_radius
  have hr' := lt_add_one r
  let d : EndRadius F := ⟨r + 1, hr.trans hr', fun y hy => (hcone y (hr'.le.trans hy)).2⟩
  have hdisks : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) d.radius :=
    fun i => (hballs i).trans (ball_subset_ball hr'.le)
  obtain ⟨M, _, _, _, _, _, f, ⟨o⟩, hf, hreg, v, hzero⟩ :=
    exists_regular_core_of_strict_cut F d.pos hr' hdisks hcone
  let D := {x : M | f x ≤ 0}
  have hdim : finrank ℝ (Fin 2 → ℝ) = 1 + 1 := by simp
  let : ChartedSpace (EuclideanHalfSpace 2) D :=
    scalarRegularSublevelChartedSpace (hf.of_le (by simp)) hreg hdim
  let : IsManifold (𝓡∂ 2) ∞ D := isManifold_scalarRegularSublevel hreg hdim (by simp) hf
  let := (exists_fillingSurfaceAtlas F).choose
  let : LocallyConnectedSpace F.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) F.surface.carrier
  let Q : Set D := {y | ConnectedComponents.mk (v.symm y).val = c}
  have hQ : IsClopen Q := (isClopen_discrete {c}).preimage
    (ConnectedComponents.continuous_coe.comp (continuous_subtypeVal.comp v.symm.continuous))
  let N : TopologicalSpace.Opens D := ⟨Q, hQ.2⟩
  let K := {x : Core F d.radius // ConnectedComponents.mk x.val = c}
  let w : K ≃ₜ N := v.subtype (fun x => by
    change ConnectedComponents.mk x.val = c ↔ ConnectedComponents.mk (v.symm (v x)).val = c
    rw [Homeomorph.symm_apply_apply])
  let := compactSpace_core F d.radius
  let : CompactSpace D := v.compactSpace
  let : CompactSpace N := isCompact_iff_compactSpace.mp hQ.1.isCompact
  let : SecondCountableTopology D := v.symm.secondCountableTopology
  have hconn : ConnectedSpace {x : F.surface.carrier // ConnectedComponents.mk x = c} := by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe c
    subst c
    have h : {y : F.surface.carrier | ConnectedComponents.mk y = ConnectedComponents.mk x} =
        connectedComponent x := Set.ext fun _ => ConnectedComponents.coe_eq_coe'
    change ConnectedSpace ↥{y : F.surface.carrier | ConnectedComponents.mk y = _}
    rw [h]
    exact isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : ConnectedSpace N :=
    (w.surjective.comp (d.coreSheetHomotopyEquiv_surjective c)).connectedSpace
      (w.continuous.comp (d.coreSheetHomotopyEquiv c).continuous)
  have hbound (x : K) :
      w x ∈ (𝓡∂ 2).boundary N ↔ ‖x.val.val.val‖ = d.radius ∨
        x.val.val.val ∈ ⋃ i, F.chart i '' sphere (0 : E4) 1 := by
    rw [ModelWithCorners.boundary_open]
    change v x.val ∈ (𝓡∂ 2).boundary D ↔ _
    rw [boundary_scalarRegularSublevel hreg hdim (by simp : 1 ≤ (∞ : ℕ∞ω)) hf]
    exact hzero x.val
  let b := w.subtype (fun x => (hbound x).symm)
  let swap :
      {x : K // ‖x.val.val.val‖ = d.radius ∨
        x.val.val.val ∈ ⋃ i, F.chart i '' sphere (0 : E4) 1} ≃ₜ
      {x : CoreBoundary d // ConnectedComponents.mk x.val.val = c} :=
    { toFun := fun x => ⟨(⟨x.val.val, x.property⟩ : CoreBoundary d), x.val.property⟩
      invFun := fun x => ⟨(⟨x.val.val, x.property⟩ : K), x.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _
      continuous_invFun := ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _).subtype_mk _ }
  exact ⟨d, N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hdisks, ⟨(o.scalarRegularSublevel
      (hf.of_le (by simp)) hreg hdim).restrict N⟩,
    ⟨(d.coreSheetHomotopyEquiv c).trans w.toHomotopyEquiv⟩, ⟨b.symm.trans swap⟩⟩

end ExoticS4.Movie.LeeFilling
