import ExoticS4.Paper.Manifold.SatelliteSmoothNormalFrame
import TauCeti.Geometry.Manifold.TubularNeighborhood.NearestPoint

/-!
# Uniform smooth tubes for the satellite knots

The moving frame gives coordinates on the normal discs in a stereographic
chart. On a uniform metric neighborhood of the entire knot the inverse first
takes the smooth nearest-point retraction and then reads the displacement in
the two smooth frame coordinates.
-/

open TauCeti Set Topology TopologicalSpace Manifold Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.NormalFraming

/-- All complex normal displacements strictly below a common radius. -/
def discDomain (δ : ℝ) : Opens (Circle × ℂ) :=
  ⟨{q | ‖q.2‖ < δ}, isOpen_lt continuous_snd.norm continuous_const⟩

/-- The open metric neighborhood of the full stereographic knot image. -/
def tubeTarget (f : Circle → Space) (δ : ℝ) : Opens Space :=
  ⟨thickening δ (range f),isOpen_thickening⟩

namespace Frame

variable {f : Circle → Space} (F : Frame f)

/-- Normal addition in complex frame coordinates. -/
def normalAddition (q : Circle × ℂ) : Space := f q.1 + F.displacement q

theorem smooth_normalAddition (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Space) ∞ F.normalAddition :=
  (hf.comp contMDiff_fst).add F.smooth_displacement

private theorem to_target (δ : ℝ) (q : discDomain δ) :
    F.normalAddition q ∈ tubeTarget f δ := by
  apply mem_thickening_iff.mpr
  refine ⟨f q.val.1,mem_range_self _,?_⟩
  rw [normalAddition,dist_eq_norm,add_sub_cancel_left,F.norm_displacement]
  exact q.property

/-- In every prescribed neighborhood of a compact smooth knot, the framed normal discs
of some fixed radius give a diffeomorphism onto the metric thickening of that radius.
The base coordinate of the inverse is a nearest point of the knot. -/
theorem exists_uniform_tube (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (hi : ∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, Space) f z)) (hinj : Injective f)
    (U : Set Space) (hU : IsOpen U) (hsub : range f ⊆ U) :
    ∃ δ > 0, (tubeTarget f δ : Set Space) ⊆ U ∧
      ∃ e : (discDomain δ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ),𝓘(ℝ, Space)⟯ (tubeTarget f δ),
        (∀ q, (e q).val = F.normalAddition q) ∧
        ∀ x, IsMinOn (fun z ↦ dist x.val (f z)) univ (e.symm x).val.1 := by
  obtain ⟨ε,hε,he⟩ := exists_isOpenEmbedding_normalTube (hf.of_le (by simp)) hi hinj
  have hI := injOn_iff_injective.mpr he.injective
  obtain ⟨b,hb,hbε,r,hr,-,hmin,-⟩ :=
    exists_contMDiffOn_nearestPoint_retraction (n := ∞) hf (by simp) hi hε hI
  obtain ⟨s,hs,hsU⟩ := (isCompact_range hf.continuous).exists_thickening_subset_open hU hsub
  let δ := min b s
  have hδ : 0 < δ := lt_min hb hs
  have hδb : δ ≤ b := min_le_left _ _
  have hδU : (tubeTarget f δ : Set Space) ⊆ U := (thickening_mono (min_le_right _ _) _).trans hsU
  have hd := hf.mdifferentiable (by simp)
  have nearest (q : discDomain δ) : r (F.normalAddition q) = q.val.1 := by
    apply eq_fst_of_isMinOn_dist_of_mem_normalTube hd hI (p := (q.val.1,F.displacement q))
    · apply mem_normalTube.mpr
      refine ⟨F.displacement_mem q.val.1 q.val.2,?_⟩
      rw [F.norm_displacement]
      exact lt_of_lt_of_le q.property (hδb.trans hbε)
    · exact hmin _
  have normal (x : tubeTarget f δ) : x.val - f (r x.val) ∈ normalSubspace (𝓡 1) f (r x.val) :=
    sub_mem_normalSubspace_of_isLocalMin (hd _) ((hmin _).isLocalMin Filter.univ_mem)
  let inv (x : tubeTarget f δ) := (r x.val,F.coordinates (r x.val,x.val - f (r x.val)))
  have inv_mem (x : tubeTarget f δ) : inv x ∈ discDomain δ := by
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := mem_thickening_iff.mp x.property
    change ‖F.coordinates _‖ < δ
    rw [← F.norm_displacement (r x.val), F.displacement_coordinates _ _ (normal x), ← dist_eq_norm]
    exact ((hmin x.val) (mem_univ z)).trans_lt hz
  have rs : ContMDiff 𝓘(ℝ, Space) (𝓡 1) ∞ (fun x : tubeTarget f δ ↦ r x.val) :=
    hr.comp_contMDiff contMDiff_subtypeVal fun x ↦ thickening_mono hδb _ x.property
  have is : ContMDiff 𝓘(ℝ, Space) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ inv :=
    rs.prodMk (F.smooth_coordinates.comp (rs.prodMk (contMDiff_subtypeVal.sub (hf.comp rs))))
  refine ⟨δ,hδ,hδU,⟨⟨fun q ↦ ⟨F.normalAddition q,F.to_target δ q⟩,
    fun x ↦ ⟨inv x,inv_mem x⟩,?_,?_⟩,?_,?_⟩,fun _ ↦ rfl,fun x ↦ hmin x.val⟩
  · intro q
    apply Subtype.ext
    change (r (F.normalAddition q),F.coordinates (r (F.normalAddition q),
      F.normalAddition q - f (r (F.normalAddition q)))) = q.val
    rw [nearest]
    exact Prod.ext rfl (by simp [normalAddition,F.coordinates_displacement])
  · intro x
    apply Subtype.ext
    change f (r x.val) + F.displacement (r x.val,F.coordinates (r x.val,x.val - f (r x.val))) = x.val
    rw [F.displacement_coordinates _ _ (normal x)]
    abel
  · exact (TauCeti.ContMDiff.subtypeVal_comp_iff (tubeTarget f δ) _).1
      ((F.smooth_normalAddition hf).comp contMDiff_subtypeVal)
  · exact (TauCeti.ContMDiff.subtypeVal_comp_iff (discDomain δ) _).1 is

end Frame

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- A smooth tube about the entire parametrized knot, with prescribed ambient support.
The open chart includes a neighborhood on both sides of each smaller closed normal torus. -/
theorem exists_sphere_tube (K : SmoothCircleEmbedding (𝓡 3) CompanionSphere)
    (U : Set CompanionSphere) (hU : IsOpen U) (hKU : range K ⊆ U) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (V : Opens CompanionSphere), (V : Set CompanionSphere) ⊆ U ∧
      ∃ e : (discDomain δ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ),𝓡 3⟯ V,
        ∀ z : Circle, (e ⟨(z,0),by change ‖(0 : ℂ)‖ < δ; simpa using hδ⟩).val = K z := by
  obtain ⟨p,hp,⟨F⟩⟩ := exists_stereographic_frame K
  let c := extChartAt (𝓡 3) (-p)
  have hc : c = (stereographic' 3 p).toPartialEquiv := by
    simp only [c,extChartAt,OpenPartialHomeomorph.extend,modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl,chartAt_sphere,neg_neg]
  have hs (z) : K z ∈ c.source := by
    rw [hc,stereographic'_source]
    exact fun h ↦ hp ⟨z,mem_singleton_iff.mp h⟩
  let f : Circle → Space := c ∘ K
  have hd (z) : ContMDiffAt (𝓡 3) 𝓘(ℝ, Space) ∞ c (K z) :=
    contMDiffAt_extChartAt' (by simpa only [c,extChartAt_source] using hs z)
  have hsm : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f := fun z ↦ (hd z).comp z (K.contMDiff z)
  have hi (z) : Injective (mfderiv (𝓡 1) 𝓘(ℝ, Space) f z) := by
    rw [show f = c ∘ K from rfl, mfderiv_comp z ((hd z).mdifferentiableAt (by simp))
      (K.contMDiff.mdifferentiableAt (by simp))]
    exact (isInvertible_mfderiv_extChartAt (hs z)).injective.comp (K.isImmersion.mfderiv_injective (by simp) z)
  let d := stereographicDiffeomorph (n := 3) p
  let g : Space → CompanionSphere := fun x ↦ (d.symm x).val
  have hg (z) : g (f z) = K z := by
    change (stereographic' 3 p).symm (c (K z)) = K z
    rw [hc]
    exact (stereographic' 3 p).left_inv (hc ▸ hs z)
  have hginj : Injective f := fun _ _ h ↦ K.isEmbedding.injective ((hg _).symm.trans ((congrArg g h).trans (hg _)))
  have gOpen : IsOpenEmbedding g := ((⟨{p}ᶜ,isOpen_compl_singleton⟩ : Opens CompanionSphere).isOpenEmbedding').comp
    d.symm.toHomeomorph.isOpenEmbedding
  have gDiff : IsLocalDiffeomorph 𝓘(ℝ, Space) (𝓡 3) ∞ g :=
    fun x ↦ (d.symm.isLocalDiffeomorph x).comp (hg := isLocalDiffeomorph_subtype_val (d.symm x))
  have F' : Frame f := by
    change Frame (c ∘ K)
    rw [hc]
    exact F
  obtain ⟨δ,hδ,hsub,e,he,-⟩ := F'.exists_uniform_tube hsm hi hginj (g ⁻¹' U)
    (hU.preimage gOpen.continuous) (by rintro _ ⟨z,rfl⟩; change g (f z) ∈ U; rw [hg]; exact hKU (mem_range_self z))
  let j : discDomain δ → CompanionSphere := fun q ↦ g (e q).val
  have jOpen : IsOpenEmbedding j := gOpen.comp ((tubeTarget f δ).isOpenEmbedding'.comp e.toHomeomorph.isOpenEmbedding)
  have jDiff : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ j :=
    fun q ↦ ((e.isLocalDiffeomorph q).comp (hg := isLocalDiffeomorph_subtype_val (e q))).comp
      (hg := gDiff (e q).val)
  let V : Opens CompanionSphere := ⟨range j,jOpen.isOpen_range⟩
  let v : discDomain δ → V := fun q ↦ ⟨j q,mem_range_self _⟩
  have vDiff : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ v := fun q ↦
    IsLocalDiffeomorphAt.of_comp_left (e := v) (f := (Subtype.val : V → CompanionSphere))
      (jDiff q) (isLocalDiffeomorph_subtype_val (v q)) (jOpen.continuous.subtype_mk _).continuousAt
  refine ⟨δ,hδ,V,?_,vDiff.diffeomorphOfBijective ⟨fun _ _ h ↦ jOpen.injective (congrArg (Subtype.val : V → CompanionSphere) h),
    fun ⟨_,q,hq⟩ ↦ ⟨q,Subtype.ext hq⟩⟩,?_⟩
  · rintro _ ⟨q,rfl⟩
    exact hsub (e q).property
  · intro z
    change g (e ⟨(z,0),_⟩).val = K z
    rw [he]
    simpa [Frame.normalAddition,Frame.displacement] using hg z

/-- Embed the standard closed solid torus at half the radius of a smooth tube chart. -/
def closedDisc (δ : ℝ) (hδ : 0 < δ) (q : SolidTorus) : discDomain δ :=
  ⟨(q.2,(δ / 2) • (q.1 : ℂ)),by
    change ‖(δ / 2) • (q.1 : ℂ)‖ < δ
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.mp q.1.property)).trans_lt (by linarith)⟩

private theorem closedDisc_continuous (δ : ℝ) (hδ : 0 < δ) : Continuous (closedDisc δ hδ) :=
  Continuous.subtype_mk (continuous_snd.prodMk
    ((continuous_subtypeVal.comp continuous_fst).const_smul (δ / 2))) _

private theorem closedDisc_injective (δ : ℝ) (hδ : 0 < δ) : Injective (closedDisc δ hδ) := by
  intro a b h
  have he := congrArg (Subtype.val : discDomain δ → Circle × ℂ) h
  exact Prod.ext (Subtype.ext (smul_right_injective _ (by positivity : δ / 2 ≠ 0) (congrArg Prod.snd he)))
    (congrArg Prod.fst he)

private theorem image_closedDisc (δ : ℝ) (hδ : 0 < δ) :
    closedDisc δ hδ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1} =
      {q : discDomain δ | ‖q.val.2‖ < δ / 2} := by
  have hr : 0 < δ / 2 := by positivity
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    change ‖(δ / 2) • (x.1 : ℂ)‖ < δ / 2
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_lt_iff_lt_one_right hr).mpr hx
  · intro h
    let w := (δ / 2)⁻¹ • q.val.2
    have hw : ‖w‖ < 1 := by
      rw [show ‖w‖ = (δ / 2)⁻¹ * ‖q.val.2‖ by rw [show w = (δ / 2)⁻¹ • q.val.2 from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]]
      exact (inv_mul_lt_one₀ hr).mpr h
    refine ⟨(⟨w,mem_closedBall_zero_iff.mpr hw.le⟩,q.val.1),hw,Subtype.ext (Prod.ext rfl ?_)⟩
    change (δ / 2) • ((δ / 2)⁻¹ • q.val.2) = q.val.2
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]

/-- A solid torus is smoothly parametrized if its entire closed image is read by restricting
one ambient smooth chart on a larger open disc bundle. -/
def SmoothParametrization (Φ : SolidTorus → CompanionSphere) : Prop :=
  ∃ (δ : ℝ) (hδ : 0 < δ) (V : Opens CompanionSphere)
    (e : (discDomain δ) ≃ₘ⟮(𝓡 1).prod 𝓘(ℝ, ℂ),𝓡 3⟯ V),
    ∀ q, Φ q = (e (closedDisc δ hδ q)).val

/-- Smoothly parametrized compact solid-torus neighborhoods of a sphere knot can be
chosen inside every neighborhood of its image. -/
theorem exists_smoothSolidTorus (K : SmoothCircleEmbedding (𝓡 3) CompanionSphere)
    (U : Set CompanionSphere) (hU : U ∈ 𝓝ˢ (range K)) :
    ∃ Φ : SolidTorus → CompanionSphere, IsSolidTorusNeighborhood K Φ ∧
      SmoothParametrization Φ ∧ range Φ ⊆ U := by
  obtain ⟨δ,hδ,V,hV,e,hcore⟩ := exists_sphere_tube K (interior U) isOpen_interior
    (subset_interior_iff_mem_nhdsSet.mpr hU)
  let j : discDomain δ → CompanionSphere := fun q ↦ (e q).val
  have hj : IsOpenEmbedding j := V.isOpenEmbedding'.comp e.toHomeomorph.isOpenEmbedding
  let Φ := j ∘ closedDisc δ hδ
  refine ⟨Φ,⟨?_,?_,?_⟩,⟨δ,hδ,V,e,fun _ ↦ rfl⟩,?_⟩
  · exact hj.isEmbedding.comp ((closedDisc_continuous δ hδ).isClosedEmbedding (closedDisc_injective δ hδ)).isEmbedding
  · intro z
    have h : closedDisc δ hδ (0,z) = ⟨(z,0),by change ‖(0 : ℂ)‖ < δ; simpa using hδ⟩ :=
      Subtype.ext (Prod.ext rfl (by simp [closedDisc]))
    exact (congrArg j h).trans (hcore z)
  · change IsOpen ((j ∘ closedDisc δ hδ) '' _)
    rw [Set.image_comp,image_closedDisc]
    exact hj.isOpenMap _ (isOpen_lt (continuous_snd.comp continuous_subtypeVal).norm continuous_const)
  · rintro _ ⟨q,rfl⟩
    exact interior_subset (hV (e (closedDisc δ hδ q)).property)

/-- The two actual four-plat components admit disjoint smoothly parametrized solid tori. -/
theorem exists_fourPlat_smoothTubes :
    ∃ Φ : Fin 2 → SolidTorus → CompanionSphere,
      IsSolidTorusLinkNeighborhood (fun i ↦ FourPlat.link i) Φ ∧ ∀ i, SmoothParametrization (Φ i) :=
  exists_isSolidTorusLinkNeighborhood_and_of_forall_nhdsSet FourPlat.link.pairwiseDisjoint_range
    fun i U hU ↦ exists_smoothSolidTorus (FourPlat.link i) U hU

/-- The companion can be reselected with a smooth solid-torus extension while keeping the
entire parametrized core and the containment in its specified normal-exponential tube. -/
theorem exists_companion_smoothTube (p : ℕ) (hp : Odd p) :
    ∃ Φ : SolidTorus → CompanionSphere, IsSolidTorusNeighborhood (companionKnot p hp) Φ ∧
      SmoothParametrization Φ ∧ range Φ ⊆ {x | (companionTube (companionKnot p hp)).equation x < 0} :=
  exists_smoothSolidTorus (companionKnot p hp) _
    ((isOpen_lt (companionTube (companionKnot p hp)).equation.contMDiff.continuous continuous_const).mem_nhdsSet.mpr
      (range_subset_iff.mpr (companionTube (companionKnot p hp)).equation_knot_neg))

end ExoticS4.KnotBar.Satellite.NormalFraming
