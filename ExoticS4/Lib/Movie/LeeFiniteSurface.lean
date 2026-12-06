module

public import ExoticS4.Lib.Movie.LeeGraftGeometry
public import TauCeti.AlgebraicTopology.Cellular.Dimension
public import TauCeti.Geometry.Manifold.Exhaustion
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.Morse.Generic.Inequalities

/-!
# Finite homology models of the compact Lee sheets

A compact core is a regular sublevel of the actual smooth continuation. A
proper Morse replacement provides finitely many cells and bounds their
dimensions by the dimension of the continuation (F l.1294–1306, 1351–1354).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Set Filter Function Metric TauCeti Topology Topology.RelCWComplex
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

private theorem finiteSurfaceType_core_of_strict_cut {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) {R r : ℝ} (hR : 0 < R) (hr : r < R)
    (hballs : ∀ j, F.chart j '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) R)
    (hcone : ∀ y : E4, r ≤ ‖y‖ → F.surface.f y = L.f y ∧
      (y ∈ F.surface.carrier ↔ y ∈ L.cone)) : FiniteSurfaceType (Core F R) := by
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

end ExoticS4.Movie.LeeFilling
