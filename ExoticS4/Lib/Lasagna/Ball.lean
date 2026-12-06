/-
The skein lasagna module of the four-ball is the link homology of the boundary link.
-/
module

public import ExoticS4.Lib.Lasagna.Map

/-!
# The skein lasagna module of the four-ball

MWW Example 5.4 (sweeparound.tex l.1791-1804): "If `W` is a standard 4-ball with
`L ⊂ ∂W = S³`, then the evaluation of lasagna fillings induces an isomorphism
`ev : S₀(W; L) ≅ KhR(S³, L)`."

Here the four-ball with boundary link `ℓ` is `ℝ⁴` with the cone over `ℓ` as boundary condition,
and the statement is `Skein.ballEquiv : Skein A ℝ⁴ std (cone ℓ) ≃ₗ[k] A.H ℓ`. The proof is that
of MWW: the evaluation respects the relations (`ev_isotopic`, `ev_subst` and multilinearity); the
radial filling `F_v` (`Filling.radial`) has evaluation `v` (`ev_radial`); and every filling `F`
is obtained from a radial filling labelled by `ev F` by substituting a rescaled copy of `F` into
its input ball (`Filling.isSubst_radial_scale`), so `F ∼ F_{ev F}`.
-/

@[expose] public section

namespace ExoticS4

open scoped Manifold ContDiff Topology
open Metric Set Filter TauCeti.Manifold.Orientation

/-- Scaling by a positive real, as a diffeomorphism of `ℝ⁴`. -/
noncomputable def scaleDiffeo (t : ℝ) (ht : 0 < t) : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 :=
  (ContinuousLinearEquiv.smulLeft (M₁ := E4) (R₁ := ℝ) (Units.mk0 t ht.ne')).toDiffeomorph

@[simp] theorem scaleDiffeo_apply (t : ℝ) (ht : 0 < t) (y : E4) : scaleDiffeo t ht y = t • y :=
  rfl

@[simp] theorem scaleDiffeo_symm_apply (t : ℝ) (ht : 0 < t) (y : E4) :
    (scaleDiffeo t ht).symm y = t⁻¹ • y :=
  rfl

/-- Scaling by a positive real preserves the standard orientation of `ℝ⁴`. -/
theorem isOrientationPreservingAt_scaleDiffeo (t : ℝ) (ht : 0 < t) (y : E4) :
    IsOrientationPreservingAt stdOrientation stdOrientation (scaleDiffeo t ht) y := by
  refine isOrientationPreservingAt_of_det_pos stdOrientation
    (ContinuousLinearEquiv.smulLeft (M₁ := E4) (R₁ := ℝ) (Units.mk0 t ht.ne')) ?_ y
  have : ((ContinuousLinearEquiv.smulLeft (M₁ := E4) (R₁ := ℝ) (Units.mk0 t ht.ne') :
      E4 ≃L[ℝ] E4) : E4 →ₗ[ℝ] E4) = t • LinearMap.id := by
    ext y
    rfl
  rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos ht _

/-- Scaling by a positive real is an oriented ball chart of `ℝ⁴`. -/
theorem isBallChart_smul (t : ℝ) (ht : 0 < t) :
    IsBallChart stdOrientation (fun y : E4 => t • y) :=
  ⟨univ, isOpen_univ, subset_univ _, (smul_right_injective E4 ht.ne').injOn, fun y _ =>
    ⟨(scaleDiffeo t ht).isLocalDiffeomorph y, isOrientationPreservingAt_scaleDiffeo t ht y⟩⟩

namespace FramedLink

variable (ℓ : FramedLink)

theorem mem_cone_iff_normalize {y : E4} (hy : y ≠ 0) : y ∈ ℓ.cone ↔ ‖y‖⁻¹ • y ∈ ℓ.cone :=
  (ℓ.smul_mem_cone _ (inv_pos.2 (norm_pos_iff.2 hy)) y).symm

/-- The part of the cone outside a ball of positive radius is closed. -/
theorem isClosed_cone_inter (r : ℝ) (hr : 0 < r) : IsClosed (ℓ.cone ∩ {y | r ≤ ‖y‖}) := by
  have hs : IsClosed {y : E4 | r ≤ ‖y‖} := isClosed_le continuous_const continuous_norm
  have hcont : ContinuousOn (fun y : E4 => ‖y‖⁻¹ • y) {y : E4 | r ≤ ‖y‖} := by
    refine ContinuousOn.smul (ContinuousOn.inv₀ continuous_norm.continuousOn fun y hy => ?_)
      continuousOn_id
    exact (hr.trans_le hy).ne'
  have := hcont.preimage_isClosed_of_isClosed hs ℓ.isClosed
  convert this using 1
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_sphere_iff_norm, sub_zero]
  constructor
  · rintro ⟨hy, hr'⟩
    have hy0 : y ≠ 0 := norm_pos_iff.1 (hr.trans_le hr')
    refine ⟨hr', (ℓ.mem_cone_iff_normalize hy0).1 hy, ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy0)]
  · rintro ⟨hr', hy, -⟩
    have hy0 : y ≠ 0 := norm_pos_iff.1 (hr.trans_le hr')
    exact ⟨(ℓ.mem_cone_iff_normalize hy0).2 hy, hr'⟩

/-- The part of the cone over a framed link outside the open ball of radius `r` is a framed
surface in the complement of that ball. -/
theorem isFramedSurface_cone_inter (r : ℝ) (hr : 0 < r) :
    IsFramedSurface (W := E4) ⟨ℓ.cone ∩ {y | r ≤ ‖y‖}, ℓ.f⟩ (ball (0 : E4) r) where
  isClosed := ℓ.isClosed_cone_inter r hr
  disjoint := by
    rw [disjoint_left]
    rintro y ⟨-, hy⟩ hy'
    rw [mem_ball_zero_iff] at hy'
    exact absurd hy (not_le.2 hy')
  f_eq_zero y hy := ℓ.f_eq_zero y hy.1
  smooth := (ℓ.smooth.filter_mono (nhdsSet_mono inter_subset_left)).mono
    fun y hy => hy.contMDiffAt
  zeros := (ℓ.zeros.filter_mono (nhdsSet_mono inter_subset_left)).mono fun y hy h0 => by
    rcases le_or_gt r ‖y‖ with h | h
    · exact .inl ⟨hy h0, h⟩
    · exact .inr (mem_ball_zero_iff.2 h)
  submersion y hy := by
    rw [mfderiv_eq_fderiv]
    exact ℓ.submersion y hy.1

end FramedLink

namespace Filling

variable {H : FramedLink → Type} {ℓ : FramedLink}

/-- **The radial filling** `F_v` of the four-ball (MWW Example 5.4): one input ball, the round
ball of radius `r`, labelled `v`, and the cone over `ℓ` outside it. -/
noncomputable def radial (ℓ : FramedLink) (r : ℝ) (hr : 0 < r) (v : H ℓ) : BallFilling H ℓ where
  n := 1
  chart _ y := r • y
  link _ := ℓ
  label _ := v
  surface := ⟨ℓ.cone ∩ {y | r ≤ ‖y‖}, ℓ.f⟩
  isBallChart _ := isBallChart_smul r hr
  disjoint := Subsingleton.pairwise
  isFramedSurface := by
    have := ℓ.isFramedSurface_cone_inter r hr
    convert this using 1
    ext y
    simp only [mem_iUnion, mem_image, mem_ball_zero_iff, exists_const]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      simpa using mul_lt_mul_of_pos_left hz hr
    · intro hy
      refine ⟨r⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]
      simpa using hy
  collar _ := Eventually.of_forall fun y => ⟨ℓ.f_smul r hr y, fun hy => by
    simp only [mem_inter_iff, ℓ.smul_mem_cone r hr, mem_ofPred_eq, norm_smul,
      Real.norm_of_nonneg hr.le, and_iff_left_iff_imp]
    exact fun _ => le_mul_of_one_le_right hr.le hy⟩
  end_eq := by
    filter_upwards [(isCompact_closedBall (0 : E4) r).compl_mem_cocompact] with y hy
    have hy' : r ≤ ‖y‖ := by
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
      exact hy.le
    exact ⟨rfl, by simp [FramedLink.toSurfaceData, hy']⟩

theorem radial_isRadial (ℓ : FramedLink) (r : ℝ) (hr : 0 < r) (v : H ℓ) :
    (radial ℓ r hr v).IsRadial v :=
  ⟨rfl, r, hr, rfl, Eventually.of_forall fun _ => rfl, rfl, Eventually.of_forall fun _ => rfl⟩

theorem radial_updateLabel (ℓ : FramedLink) (r : ℝ) (hr : 0 < r) (v w : H ℓ) :
    (radial ℓ r hr v).updateLabel (0 : Fin 1) w = radial ℓ r hr w := by
  have : Function.update (radial ℓ r hr v).label (0 : Fin 1) w = fun _ => w := by
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [hi]
    exact Function.update_self _ _ _
  simp only [updateLabel, this]
  rfl

/-- The cone over a link is its own push-forward under scaling. -/
theorem isMapOf_scale (ℓ : FramedLink) (t : ℝ) (ht : 0 < t) :
    ℓ.toSurfaceData.IsMapOf (scaleDiffeo t ht).toEquiv ℓ.toSurfaceData :=
  Eventually.of_forall fun y =>
    ⟨(ℓ.f_smul t⁻¹ (inv_pos.2 ht) y).symm, (ℓ.smul_mem_cone t⁻¹ (inv_pos.2 ht) y).symm⟩

/-- Rescale a filling of the four-ball. -/
noncomputable def scale (G : BallFilling H ℓ) (t : ℝ) (ht : 0 < t) : BallFilling H ℓ :=
  G.map (scaleDiffeo t ht) (isOrientationPreservingAt_scaleDiffeo t ht) (isMapOf_scale ℓ t ht)

/-- Every filling of the four-ball is conical outside a ball containing its input balls. -/
theorem exists_radius (G : BallFilling H ℓ) :
    ∃ R : ℝ, 0 < R ∧ (∀ j, G.chart j '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) R) ∧
      ∀ y : E4, R ≤ ‖y‖ → G.surface.f y = ℓ.f y ∧ (y ∈ G.surface.carrier ↔ y ∈ ℓ.cone) := by
  obtain ⟨K, hK, hKc⟩ := mem_cocompact.1 G.end_eq
  have hballs : IsCompact (⋃ j, G.chart j '' closedBall (0 : E4) 1) := by
    refine isCompact_iUnion fun j => ?_
    obtain ⟨U, -, hU, -, hloc⟩ := G.isBallChart j
    exact (isCompact_closedBall 0 1).image_of_continuousOn fun y hy =>
      ((hloc y (hU hy)).1.contMDiffAt.continuousAt).continuousWithinAt
  obtain ⟨R, hR⟩ := (hK.union hballs).isBounded.subset_ball (0 : E4)
  refine ⟨max R 1, lt_max_of_lt_right one_pos, fun j => ?_, fun y hy => ?_⟩
  · exact ((subset_iUnion _ j).trans subset_union_right).trans
      (hR.trans (ball_subset_ball (le_max_left _ _)))
  · refine hKc fun hyK => ?_
    have := hR (.inl hyK)
    rw [mem_ball_zero_iff] at this
    exact absurd (this.trans_le (le_max_left _ _)) (not_lt.2 hy)

/-- A rescaled filling lies in the unit ball once the scaling factor is small enough. -/
theorem scale_isInUnitBall (G : BallFilling H ℓ) {R : ℝ} (hR : 0 < R)
    (hballs : ∀ j, G.chart j '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) R)
    (hcone : ∀ y : E4, R ≤ ‖y‖ → G.surface.f y = ℓ.f y ∧ (y ∈ G.surface.carrier ↔ y ∈ ℓ.cone))
    {s : ℝ} (hs : R < s) :
    (G.scale s⁻¹ (inv_pos.2 (hR.trans hs))).IsInUnitBall := by
  have hs0 : 0 < s := hR.trans hs
  refine ⟨fun j => ?_, R / s, (div_lt_one hs0).2 hs, fun y hy => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have := hballs j ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at this ⊢
    change ‖s⁻¹ • G.chart j z‖ < 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_lt_iff₀ hs0, mul_one]
    exact this.trans hs
  · have hy' : R ≤ ‖s • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      rwa [div_le_iff₀' hs0] at hy
    have := hcone (s • y) hy'
    have key : ∀ z : E4, (scaleDiffeo s⁻¹ (inv_pos.2 hs0)).toEquiv.symm z = s • z := fun z => by
      change (s⁻¹)⁻¹ • z = s • z
      rw [inv_inv]
    simp only [scale, map_surface, SurfaceData.map_f, SurfaceData.mem_map_carrier, key]
    rwa [ℓ.f_smul s hs0, ℓ.smul_mem_cone s hs0] at this

/-- **Every filling of the four-ball is a substitution into a radial filling** (MWW Example 5.4,
"we observe `F₁ ∼ F_v`"): `G` is obtained from the radial filling of radius `s` by substituting
the rescaled filling `s⁻¹ • G` into its input ball. -/
theorem isSubst_radial_scale (G : BallFilling H ℓ) {R : ℝ} (hR : 0 < R)
    (hcone : ∀ y : E4, R ≤ ‖y‖ → G.surface.f y = ℓ.f y ∧ (y ∈ G.surface.carrier ↔ y ∈ ℓ.cone))
    {s : ℝ} (hs : R < s) (v : H ℓ) :
    (radial ℓ s (hR.trans hs) v).IsOrderedSubst (0 : Fin 1)
      (G.scale s⁻¹ (inv_pos.2 (hR.trans hs))) G := by
  have hs0 : 0 < s := hR.trans hs
  have hE : IsEmpty {j : Fin (radial (H := H) ℓ s hs0 v).n // j ≠ (0 : Fin 1)} :=
    ⟨fun j => j.property (Subsingleton.elim (α := Fin 1) _ _)⟩
  have key : ∀ z : E4, (scaleDiffeo s⁻¹ (inv_pos.2 hs0)).toEquiv.symm z = s • z := fun z => by
    change (s⁻¹)⁻¹ • z = s • z
    rw [inv_inv]
  refine ⟨(@Equiv.emptySum _ (Fin G.n) hE).symm, ?_, fun j => hE.elim j,
    fun j => ⟨rfl, Eventually.of_forall fun y => ?_⟩, ?_, ?_, Eventually.of_forall fun y => ?_⟩
  · intro a b hab
    change 0 * (G.n + 1) + a.val < 0 * (G.n + 1) + b.val
    simpa using hab
  · change G.chart j y = s • (s⁻¹ • G.chart j y)
    rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]
  · ext y
    change y ∈ G.surface.carrier ↔ y ∈ ℓ.cone ∩ {y | s ≤ ‖y‖} ∪
      (fun z : E4 => s • z) '' ((G.surface.map (scaleDiffeo s⁻¹ _).toEquiv).carrier ∩
        closedBall (0 : E4) 1)
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_image, SurfaceData.mem_map_carrier,
      key, mem_closedBall, dist_zero_right]
    constructor
    · intro hy
      rcases le_or_gt s ‖y‖ with h | h
      · exact .inl ⟨((hcone y (hs.le.trans h)).2).1 hy, h⟩
      · refine .inr ⟨s⁻¹ • y, ⟨by rwa [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul], ?_⟩,
          by rw [smul_smul, mul_inv_cancel₀ hs0.ne', one_smul]⟩
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hs0.le, inv_mul_le_iff₀ hs0, mul_one]
        exact h.le
    · rintro (⟨hy, h⟩ | ⟨z, ⟨hz, -⟩, rfl⟩)
      · exact ((hcone y (hs.le.trans h)).2).2 hy
      · exact hz
  · have hopen : IsOpen {y : E4 | R < ‖y‖} := isOpen_lt continuous_const continuous_norm
    refine mem_of_superset (hopen.mem_nhdsSet.2 fun y hy => hs.trans_le hy.2) fun y hy => ?_
    exact (hcone y (le_of_lt hy)).1
  · change G.surface.f (s • y) = G.surface.f ((scaleDiffeo s⁻¹ _).toEquiv.symm y)
    rw [key]

end Filling

namespace Skein

variable {k : Type} [CommRing k] {A : LasagnaAlgebra k} {ℓ : FramedLink}

/-- **The evaluation** `ev : S₀(B⁴; ℓ) → H ℓ` (MWW Example 5.4): "equivalent lasagna fillings of
`W` have equal evaluation". -/
noncomputable def ballEval (A : LasagnaAlgebra k) (ℓ : FramedLink) :
    Skein A E4 stdOrientation ℓ.toSurfaceData →ₗ[k] A.H ℓ :=
  lift (fun G => A.ev G) (fun G G' _ h => A.ev_isotopic G G' h)
    (fun G i G₀ G' _ hG₀ h hv => A.ev_subst G i G₀ G' hG₀ h hv)
    (fun G i v w => A.ev_update_add G i v w) (fun G i a v => A.ev_update_smul G i a v)

@[simp] theorem ballEval_mk (G : BallFilling A.H ℓ) : ballEval A ℓ (mk G) = A.ev G :=
  lift_mk _ _ _ _ _ G

/-- The evaluation of a filling of the four-ball does not change under rescaling into the unit
ball. This is derived from `ev_subst` and `ev_radial`, not assumed. -/
theorem ev_scale (G : BallFilling A.H ℓ) {R : ℝ} (hR : 0 < R)
    (hballs : ∀ j, G.chart j '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) R)
    (hcone : ∀ y : E4, R ≤ ‖y‖ → G.surface.f y = ℓ.f y ∧ (y ∈ G.surface.carrier ↔ y ∈ ℓ.cone))
    {s : ℝ} (hs : R < s) : A.ev (G.scale s⁻¹ (inv_pos.2 (hR.trans hs))) = A.ev G := by
  have hs0 : 0 < s := hR.trans hs
  have h := A.ev_subst_ordered
    (Filling.radial ℓ s hs0 (A.ev (G.scale s⁻¹ (inv_pos.2 hs0)))) (0 : Fin 1)
    (G.scale s⁻¹ (inv_pos.2 hs0)) G (G.scale_isInUnitBall hR hballs hcone hs)
    (G.isSubst_radial_scale hR hcone hs _) rfl
  rw [h]
  exact (A.ev_radial _ _ (Filling.radial_isRadial ℓ s hs0 _)).symm

/-- **Every filling of the four-ball is equivalent to the radial filling labelled by its
evaluation** (MWW Example 5.4: `F₁ ∼ F_v`). -/
theorem mk_eq_mk_radial (G : BallFilling A.H ℓ) {R : ℝ} (hR : 0 < R)
    (hballs : ∀ j, G.chart j '' closedBall (0 : E4) 1 ⊆ ball (0 : E4) R)
    (hcone : ∀ y : E4, R ≤ ‖y‖ → G.surface.f y = ℓ.f y ∧ (y ∈ G.surface.carrier ↔ y ∈ ℓ.cone))
    {s : ℝ} (hs : R < s) : mk G = mk (Filling.radial ℓ s (hR.trans hs) (A.ev G)) := by
  rw [← ev_scale G hR hballs hcone hs]
  exact (mk_eq_of_isSubst (G.scale_isInUnitBall hR hballs hcone hs)
    (G.isSubst_radial_scale hR hcone hs _) rfl).symm

/-- Radial fillings with the same label have the same class, whatever their radii. -/
theorem mk_radial_eq {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (v : A.H ℓ) :
    mk (A := A) (Filling.radial ℓ r hr v) = mk (Filling.radial ℓ r' hr' v) := by
  have key : ∀ (ρ : ℝ) (hρ : 0 < ρ) (s : ℝ) (hs : 2 * ρ < s),
      mk (A := A) (Filling.radial ℓ ρ hρ v) =
        mk (Filling.radial ℓ s ((mul_pos two_pos hρ).trans hs) v) := by
    intro ρ hρ s hs
    have h := mk_eq_mk_radial (A := A) (Filling.radial ℓ ρ hρ v) (mul_pos two_pos hρ) (R := 2 * ρ)
      ?_ ?_ hs
    · rwa [A.ev_radial _ _ (Filling.radial_isRadial ℓ ρ hρ v)] at h
    · rintro j _ ⟨z, hz, rfl⟩
      rw [mem_closedBall, dist_zero_right] at hz
      rw [mem_ball_zero_iff]
      change ‖ρ • z‖ < 2 * ρ
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      nlinarith
    · intro y hy
      have : ρ ≤ ‖y‖ := by linarith
      exact ⟨rfl, by simp [Filling.radial, FramedLink.toSurfaceData, this]⟩
  rw [key r hr (2 * r + 2 * r' + 1) (by linarith), key r' hr' (2 * r + 2 * r' + 1) (by linarith)]

/-- The section `v ↦ [F_v]` of the evaluation, as a linear map. -/
noncomputable def ballSection (A : LasagnaAlgebra k) (ℓ : FramedLink) :
    A.H ℓ →ₗ[k] Skein A E4 stdOrientation ℓ.toSurfaceData where
  toFun v := mk (Filling.radial ℓ 1 one_pos v)
  map_add' v w := by
    have e : ∀ u : A.H ℓ, mk (A := A) (Filling.radial ℓ 1 one_pos u) =
        mk ((Filling.radial ℓ 1 one_pos v).updateLabel (0 : Fin 1) u) := fun u => by
      rw [Filling.radial_updateLabel]
    rw [e (v + w), e v, e w]
    exact mk_updateLabel_add _ _ _ _
  map_smul' a v := by
    have e : ∀ u : A.H ℓ, mk (A := A) (Filling.radial ℓ 1 one_pos u) =
        mk ((Filling.radial ℓ 1 one_pos v).updateLabel (0 : Fin 1) u) := fun u => by
      rw [Filling.radial_updateLabel]
    rw [e (a • v), e v]
    exact mk_updateLabel_smul _ _ _ _

/-- **The skein lasagna module of the four-ball** (MWW Example 5.4): evaluation is an
isomorphism `S₀(B⁴; ℓ) ≅ H ℓ`. -/
noncomputable def ballEquiv (A : LasagnaAlgebra k) (ℓ : FramedLink) :
    Skein A E4 stdOrientation ℓ.toSurfaceData ≃ₗ[k] A.H ℓ :=
  LinearEquiv.ofLinearMap (ballEval A ℓ) (ballSection A ℓ)
    (LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      exact (ballEval_mk _).trans (A.ev_radial _ _ (Filling.radial_isRadial ℓ 1 one_pos v)))
    (hom_ext fun G => by
      obtain ⟨R, hR, hballs, hcone⟩ := G.exists_radius
      simp only [LinearMap.comp_apply, LinearMap.id_apply, ballEval_mk]
      rw [mk_eq_mk_radial G hR hballs hcone (lt_add_one R)]
      exact mk_radial_eq _ _ _)

@[simp] theorem ballEquiv_mk (G : BallFilling A.H ℓ) : ballEquiv A ℓ (mk G) = A.ev G :=
  ballEval_mk G

end Skein

end ExoticS4
