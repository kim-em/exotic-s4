import ExoticS4.Paper.Manifold.CompanionAnnulus
import TauCeti.Analysis.Normed.Lp.ProdLp.Sphere
import TauCeti.Topology.Circle.Normalize

/-!
# Radial coordinates around the companion splitting torus

The two phases and the radius of the first complex coordinate give a chart on
the complement of the two axes. The Clifford torus is the slice with both
radii equal. These coordinates retain the marked annulus of X l.980–989.
-/

noncomputable section

open TauCeti Metric Set Topology
open scoped Real

namespace ExoticS4.KnotBar.Satellite

/-- The round companion sphere written in its two complex coordinates. -/
def companionComplexCoordinates : C(CompanionSphere, ℂ × ℂ) :=
  ⟨fun x ↦ (complexProdToEuclideanFour.symm (x : EuclideanSpace ℝ (Fin 4))).ofLp, by
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).continuous.comp
      (complexProdToEuclideanFour.symm.continuous.comp continuous_subtypeVal)⟩

theorem companionComplexCoordinates_injective : Function.Injective companionComplexCoordinates :=
  WithLp.ofLp_injective 2 |>.comp (complexProdToEuclideanFour.symm.injective.comp Subtype.val_injective)

theorem companionComplexCoordinates_sq (x : CompanionSphere) :
    ‖(companionComplexCoordinates x).1‖ ^ 2 + ‖(companionComplexCoordinates x).2‖ ^ 2 = 1 := by
  let y : sphere (0 : WithLp 2 (ℂ × ℂ)) 1 :=
    ⟨complexProdToEuclideanFour.symm x, mem_sphere_zero_iff_norm.mpr
      (complexProdToEuclideanFour.symm.norm_map _ |>.trans
        (mem_sphere_zero_iff_norm.mp x.property))⟩
  exact sq_norm_fst_add_sq_norm_snd_eq_one y

/-- The part of the sphere in which both angular coordinates are defined. -/
def companionOffAxes : Set CompanionSphere :=
  {x | (companionComplexCoordinates x).1 ≠ 0 ∧ (companionComplexCoordinates x).2 ≠ 0}

theorem isOpen_companionOffAxes : IsOpen companionOffAxes :=
  (isClosed_singleton.isOpen_compl.preimage companionComplexCoordinates.continuous.fst).inter
    (isClosed_singleton.isOpen_compl.preimage companionComplexCoordinates.continuous.snd)

private abbrev Radius := Ioo (0 : ℝ) 1

private theorem complementaryRadius_pos (r : Radius) : 0 < √(1 - (r : ℝ) ^ 2) :=
  Real.sqrt_pos.2 (by nlinarith [r.property.1, r.property.2])

private def radialPair (q : (Circle × Circle) × Radius) : ℂ × ℂ :=
  ((q.2 : ℝ) • (q.1.1 : ℂ), √(1 - (q.2 : ℝ) ^ 2) • (q.1.2 : ℂ))

private theorem norm_radialPair_fst (q : (Circle × Circle) × Radius) :
    ‖(radialPair q).1‖ = (q.2 : ℝ) := by
  simp [radialPair, abs_of_pos q.2.property.1]

private theorem norm_radialPair_snd (q : (Circle × Circle) × Radius) :
    ‖(radialPair q).2‖ = √(1 - (q.2 : ℝ) ^ 2) := by
  simp [radialPair, Real.sqrt_nonneg]

private theorem norm_radialPair (q : (Circle × Circle) × Radius) :
    ‖complexProdToEuclideanFour (WithLp.toLp 2 (radialPair q))‖ = 1 := by
  rw [complexProdToEuclideanFour.norm_map, ← Real.sqrt_sq (norm_nonneg _),
    WithLp.prod_norm_sq_eq_of_L2]
  change √(‖(radialPair q).1‖ ^ 2 + ‖(radialPair q).2‖ ^ 2) = 1
  rw [norm_radialPair_fst, norm_radialPair_snd,
    Real.sq_sqrt (le_of_lt (by nlinarith [q.2.property.1, q.2.property.2] :
      0 < 1 - (q.2 : ℝ) ^ 2))]
  ring_nf
  exact Real.sqrt_one

private def radialSphere (q : (Circle × Circle) × Radius) : CompanionSphere :=
  ⟨complexProdToEuclideanFour (WithLp.toLp 2 (radialPair q)),
    mem_sphere_zero_iff_norm.mpr (norm_radialPair q)⟩

private theorem companionComplexCoordinates_radialSphere (q : (Circle × Circle) × Radius) :
    companionComplexCoordinates (radialSphere q) = radialPair q := by
  change (complexProdToEuclideanFour.symm (complexProdToEuclideanFour
    (WithLp.toLp 2 (radialPair q)))).ofLp = radialPair q
  rw [LinearIsometryEquiv.symm_apply_apply]

private theorem continuous_radialSphere : Continuous radialSphere := by
  apply Continuous.subtype_mk
  change Continuous (fun q ↦ complexProdToEuclideanFour (WithLp.toLp 2 (radialPair q)))
  apply complexProdToEuclideanFour.continuous.comp
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.continuous.comp
  unfold radialPair
  fun_prop

private def radialIn (q : (Circle × Circle) × Radius) : companionOffAxes :=
  ⟨radialSphere q, by
    change (companionComplexCoordinates (radialSphere q)).1 ≠ 0 ∧
      (companionComplexCoordinates (radialSphere q)).2 ≠ 0
    rw [companionComplexCoordinates_radialSphere]
    exact ⟨norm_ne_zero_iff.mp ((norm_radialPair_fst q).trans_ne q.2.property.1.ne'),
      norm_ne_zero_iff.mp ((norm_radialPair_snd q).trans_ne (complementaryRadius_pos q.2).ne')⟩⟩

private def firstCoordinate : C(companionOffAxes, ℂ) :=
  ⟨fun x ↦ (companionComplexCoordinates x).1,
    companionComplexCoordinates.continuous.fst.comp continuous_subtypeVal⟩

private def secondCoordinate : C(companionOffAxes, ℂ) :=
  ⟨fun x ↦ (companionComplexCoordinates x).2,
    companionComplexCoordinates.continuous.snd.comp continuous_subtypeVal⟩

private theorem firstCoordinate_ne_zero (x : companionOffAxes) : firstCoordinate x ≠ 0 :=
  x.property.1

private theorem secondCoordinate_ne_zero (x : companionOffAxes) : secondCoordinate x ≠ 0 :=
  x.property.2

private def radialOut (x : companionOffAxes) : (Circle × Circle) × Radius :=
  ((firstCoordinate.normalizeToCircle firstCoordinate_ne_zero x,
    secondCoordinate.normalizeToCircle secondCoordinate_ne_zero x),
    ⟨‖firstCoordinate x‖, by
      have h := companionComplexCoordinates_sq x
      have h₁ : 0 < ‖firstCoordinate x‖ := norm_pos_iff.mpr x.property.1
      have h₂ : 0 < ‖secondCoordinate x‖ := norm_pos_iff.mpr x.property.2
      change ‖firstCoordinate x‖ ^ 2 + ‖secondCoordinate x‖ ^ 2 = 1 at h
      exact ⟨h₁, by nlinarith⟩⟩)

private theorem continuous_radialOut : Continuous radialOut := by
  apply Continuous.prodMk
  · exact (firstCoordinate.normalizeToCircle _).continuous.prodMk
      (secondCoordinate.normalizeToCircle _).continuous
  · exact firstCoordinate.continuous.norm.subtype_mk _

private theorem radialIn_radialOut (x : companionOffAxes) : radialIn (radialOut x) = x := by
  apply Subtype.ext
  apply companionComplexCoordinates_injective
  change companionComplexCoordinates (radialSphere (radialOut x)) = companionComplexCoordinates x
  rw [companionComplexCoordinates_radialSphere]
  have h := companionComplexCoordinates_sq x
  change ‖firstCoordinate x‖ ^ 2 + ‖secondCoordinate x‖ ^ 2 = 1 at h
  have hs : √(1 - ‖firstCoordinate x‖ ^ 2) = ‖secondCoordinate x‖ := by
    rw [show 1 - ‖firstCoordinate x‖ ^ 2 = ‖secondCoordinate x‖ ^ 2 by linarith,
      Real.sqrt_sq (norm_nonneg _)]
  apply Prod.ext
  · change ‖firstCoordinate x‖ • (firstCoordinate.normalizeToCircle _ x : ℂ) = firstCoordinate x
    rw [Complex.real_smul, ContinuousMap.norm_mul_normalizeToCircle_apply]
  · change √(1 - ‖firstCoordinate x‖ ^ 2) • (secondCoordinate.normalizeToCircle _ x : ℂ) =
      secondCoordinate x
    rw [hs, Complex.real_smul, ContinuousMap.norm_mul_normalizeToCircle_apply]

private theorem radialOut_radialIn (q : (Circle × Circle) × Radius) : radialOut (radialIn q) = q := by
  have h : companionComplexCoordinates (radialIn q : CompanionSphere) = radialPair q :=
    companionComplexCoordinates_radialSphere q
  have h₁ : ‖firstCoordinate (radialIn q)‖ = (q.2 : ℝ) :=
    (congrArg (fun z : ℂ × ℂ ↦ ‖z.1‖) h).trans (norm_radialPair_fst q)
  have h₂ : ‖secondCoordinate (radialIn q)‖ = √(1 - (q.2 : ℝ) ^ 2) :=
    (congrArg (fun z : ℂ × ℂ ↦ ‖z.2‖) h).trans (norm_radialPair_snd q)
  apply Prod.ext
  · apply Prod.ext <;> apply Circle.ext
    · change (firstCoordinate.normalizeToCircle _ (radialIn q) : ℂ) = (q.1.1 : ℂ)
      rw [ContinuousMap.coe_normalizeToCircle_apply, h₁]
      change (companionComplexCoordinates (radialIn q : CompanionSphere)).1 / _ = _
      rw [h]
      simpa [radialPair, Complex.real_smul, mul_comm ((q.2 : ℝ) : ℂ)] using
        (mul_div_cancel_right₀ (q.1.1 : ℂ)
          (Complex.ofReal_ne_zero.mpr q.2.property.1.ne'))
    · change (secondCoordinate.normalizeToCircle _ (radialIn q) : ℂ) = (q.1.2 : ℂ)
      rw [ContinuousMap.coe_normalizeToCircle_apply, h₂]
      change (companionComplexCoordinates (radialIn q : CompanionSphere)).2 / _ = _
      rw [h]
      simpa [radialPair, Complex.real_smul, mul_comm ((√(1 - (q.2 : ℝ) ^ 2) : ℝ) : ℂ)] using
        (mul_div_cancel_right₀ (q.1.2 : ℂ)
          (Complex.ofReal_ne_zero.mpr (complementaryRadius_pos q.2).ne'))
  · exact Subtype.ext h₁

/-- Angular coordinates and the first radius identify the open region off the two axes
with the product of the Clifford torus and the interval of strictly intermediate radii. -/
def companionRadialChart : ((Circle × Circle) × Radius) ≃ₜ companionOffAxes where
  toFun := radialIn
  invFun := radialOut
  left_inv := radialOut_radialIn
  right_inv := radialIn_radialOut
  continuous_toFun := continuous_radialSphere.subtype_mk _
  continuous_invFun := continuous_radialOut

theorem companionRadialChart_coordinates (q : Circle × Circle) (r : Radius) :
    companionComplexCoordinates (companionRadialChart (q, r) : CompanionSphere) =
      ((r : ℝ) • (q.1 : ℂ), √(1 - (r : ℝ) ^ 2) • (q.2 : ℂ)) :=
  companionComplexCoordinates_radialSphere (q, r)

/-- The first coordinate radius on the Clifford torus. -/
def cliffordRadius : Radius :=
  ⟨(√2)⁻¹, inv_pos.2 (Real.sqrt_pos.2 two_pos), by
    rw [inv_lt_one₀ (Real.sqrt_pos.2 two_pos)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]⟩

private theorem sq_cliffordRadius : (cliffordRadius : ℝ) ^ 2 = 1 / 2 := by
  change ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

private theorem complementaryRadius_cliffordRadius :
    √(1 - (cliffordRadius : ℝ) ^ 2) = cliffordRadius := by
  have hr : 1 - (cliffordRadius : ℝ) ^ 2 = (cliffordRadius : ℝ) ^ 2 := by
    rw [sq_cliffordRadius]
    norm_num
  rw [hr, Real.sqrt_sq (le_of_lt cliffordRadius.property.1)]

/-- At the equal-radii slice, radial coordinates are the original angular parametrization. -/
theorem companionRadialChart_cliffordRadius (q : Circle × Circle) :
    (companionRadialChart (q, cliffordRadius) : CompanionSphere) = cliffordPoint q := by
  apply Subtype.ext
  change complexProdToEuclideanFour (WithLp.toLp 2 (radialPair (q, cliffordRadius))) =
    ((√2)⁻¹ : ℝ) • complexProdToEuclideanFour
      (WithLp.toLp 2 ((q.1 : ℂ), (q.2 : ℂ)))
  rw [← complexProdToEuclideanFour.map_smul]
  congr 1
  apply WithLp.ofLp_injective 2
  change (cliffordRadius.val • (q.1 : ℂ), √(1 - cliffordRadius.val ^ 2) • (q.2 : ℂ)) =
    (cliffordRadius.val • (q.1 : ℂ), cliffordRadius.val • (q.2 : ℂ))
  rw [complementaryRadius_cliffordRadius]

theorem companionComplexCoordinates_cliffordPoint (q : Circle × Circle) :
    companionComplexCoordinates (cliffordPoint q) =
      ((cliffordRadius : ℝ) • (q.1 : ℂ), (cliffordRadius : ℝ) • (q.2 : ℂ)) := by
  rw [← companionRadialChart_cliffordRadius, companionRadialChart_coordinates,
    complementaryRadius_cliffordRadius]

/-- In the sphere, equality of the two complex radii describes the Clifford torus. -/
theorem mem_range_cliffordPoint_iff (x : CompanionSphere) :
    x ∈ range cliffordPoint ↔
      ‖(companionComplexCoordinates x).1‖ = ‖(companionComplexCoordinates x).2‖ := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [companionComplexCoordinates_cliffordPoint]
    simp
  · intro h
    have hn := companionComplexCoordinates_sq x
    have hpos : 0 < ‖(companionComplexCoordinates x).1‖ := by
      rw [← h] at hn
      nlinarith [norm_nonneg (companionComplexCoordinates x).1]
    let y : companionOffAxes :=
      ⟨x, ⟨norm_pos_iff.mp hpos, norm_pos_iff.mp (h ▸ hpos)⟩⟩
    obtain ⟨⟨q, r⟩, hr⟩ := companionRadialChart.surjective y
    have hx : (companionRadialChart (q, r) : CompanionSphere) = x := congrArg Subtype.val hr
    have hf : ‖(companionComplexCoordinates x).1‖ = (r : ℝ) := by
      rw [← hx, companionRadialChart_coordinates]
      exact norm_radialPair_fst (q, r)
    rw [← h, hf] at hn
    have hrad : r = cliffordRadius := by
      apply Subtype.ext
      nlinarith [sq_cliffordRadius, r.property.1, cliffordRadius.property.1]
    subst r
    exact ⟨q, (companionRadialChart_cliffordRadius q).symm.trans hx⟩

private def annulusPhases (p : ℕ) (hp : Odd p) : Set (Circle × Circle) :=
  cliffordPoint ⁻¹' (range (companionKnot p hp))ᶜ

private theorem isOpen_annulusPhases (p : ℕ) (hp : Odd p) : IsOpen (annulusPhases p hp) :=
  ((isCompact_range (companionKnot p hp).isEmbedding.continuous).isClosed.isOpen_compl).preimage
    cliffordPoint.continuous

private theorem cliffordPoint_annulusPhases (p : ℕ) (hp : Odd p) :
    range (fun q : annulusPhases p hp ↦ cliffordPoint q.val) =
      range cliffordPoint \ range (companionKnot p hp) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨⟨q.val, rfl⟩, q.property⟩
  · rintro ⟨⟨q, rfl⟩, h⟩
    exact ⟨⟨q, h⟩, rfl⟩

private def annulusPhaseChart (p : ℕ) (hp : Odd p) : CompanionAnnulus ≃ₜ annulusPhases p hp :=
  (companionAnnulusChart p hp).trans
    (((cliffordPoint_embedding.comp
      (IsEmbedding.subtypeVal (p := fun q ↦ q ∈ annulusPhases p hp))).toHomeomorph.trans
        (.setCongr (cliffordPoint_annulusPhases p hp))).symm)

private theorem cliffordPoint_annulusPhaseChart (p : ℕ) (hp : Odd p) (a : CompanionAnnulus) :
    cliffordPoint (annulusPhaseChart p hp a).val = (companionAnnulusChart p hp a : CompanionSphere) := by
  let e := (cliffordPoint_embedding.comp
    (IsEmbedding.subtypeVal (p := fun q ↦ q ∈ annulusPhases p hp))).toHomeomorph.trans
      (.setCongr (cliffordPoint_annulusPhases p hp))
  exact congrArg Subtype.val (e.apply_symm_apply (companionAnnulusChart p hp a))

private def annulusRadialIn (p : ℕ) (hp : Odd p) (x : CompanionAnnulus × Radius) :
    CompanionSphere :=
  companionRadialChart ((annulusPhaseChart p hp x.1).val, x.2)

private theorem annulusRadialIn_isOpenEmbedding (p : ℕ) (hp : Odd p) :
    IsOpenEmbedding (annulusRadialIn p hp) := by
  exact (isOpen_companionOffAxes.isOpenEmbedding_subtypeVal.comp
    (companionRadialChart.isOpenEmbedding.comp
      (((isOpen_annulusPhases p hp).isOpenEmbedding_subtypeVal.comp
        (annulusPhaseChart p hp).isOpenEmbedding).prodMap (Homeomorph.refl Radius).isOpenEmbedding)))

/-- The whole open radial neighborhood of the physical annulus, omitting the two axes
and the radial cylinder with the companion slope. -/
def companionAnnulusPatch (p : ℕ) (hp : Odd p) : Set CompanionSphere :=
  range (annulusRadialIn p hp)

theorem isOpen_companionAnnulusPatch (p : ℕ) (hp : Odd p) : IsOpen (companionAnnulusPatch p hp) :=
  (annulusRadialIn_isOpenEmbedding p hp).isOpen_range

/-- Product chart for the open annular patch through the companion splitting torus. -/
def companionAnnulusCollar (p : ℕ) (hp : Odd p) :
    CompanionAnnulus × Radius ≃ₜ companionAnnulusPatch p hp :=
  (annulusRadialIn_isOpenEmbedding p hp).isEmbedding.toHomeomorph

/-- The central slice of the patch is exactly the original marked companion annulus. -/
theorem companionAnnulusCollar_cliffordRadius (p : ℕ) (hp : Odd p) (a : CompanionAnnulus) :
    (companionAnnulusCollar p hp (a, cliffordRadius) : CompanionSphere) =
      (companionAnnulusChart p hp a : CompanionSphere) :=
  (companionRadialChart_cliffordRadius (annulusPhaseChart p hp a).val).trans
    (cliffordPoint_annulusPhaseChart p hp a)

/-- Every point of the open radial patch avoids the actual companion curve. -/
theorem companionAnnulusPatch_subset_complement (p : ℕ) (hp : Odd p) :
    companionAnnulusPatch p hp ⊆ (range (companionKnot p hp))ᶜ := by
  rintro _ ⟨⟨a, r⟩, rfl⟩ ⟨z, hz⟩
  let q := (annulusPhaseChart p hp a).val
  let w : Circle × Circle := (z ^ (2 : ℕ), z ^ p)
  have hw : (companionRadialChart (w, cliffordRadius) : CompanionSphere) = companionKnot p hp z :=
    (companionRadialChart_cliffordRadius w).trans (cliffordPoint_knot p hp z)
  have eq : companionRadialChart (w, cliffordRadius) = companionRadialChart (q, r) :=
    Subtype.ext (hw.trans hz)
  have hqw : w = q := congrArg Prod.fst (companionRadialChart.injective eq)
  exact (annulusPhaseChart p hp a).property ⟨z, (cliffordPoint_knot p hp z).symm.trans
    (congrArg cliffordPoint hqw)⟩

/-- The patch contains the entire separating Clifford surface in the knot complement. -/
theorem companionAnnulus_subset_patch (p : ℕ) (hp : Odd p) :
    range cliffordPoint \ range (companionKnot p hp) ⊆ companionAnnulusPatch p hp := by
  intro x hx
  obtain ⟨a, ha⟩ := (companionAnnulusChart p hp).surjective ⟨x, hx⟩
  exact ⟨(a, cliffordRadius), (companionAnnulusCollar_cliffordRadius p hp a).trans
    (congrArg Subtype.val ha)⟩

end ExoticS4.KnotBar.Satellite
