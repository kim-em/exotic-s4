import ExoticS4.Paper.Manifold.FourPlatPeripheral

/-!
# The common crossing meridian for the four-plat lower caps

At the upper point of the crossing-disk parallel, the normal circle first
travels above the cutting disk. The longitude used in the lower-cap equations
lives on the same torus (X l.947–958, l.1034–1039).
-/

open Set Topology unitInterval

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

/-- The radius and height in the normal plane of the crossing circle (X Figure 4).
The disk-side point is at angle zero. -/
private def normalCoord (u : Circle) : ℝ × ℝ :=
  (1 - (u : ℂ).re / 12, (u : ℂ).im / 12)

private theorem normalCoord_radius (u : Circle) :
    11 / 12 ≤ (normalCoord u).1 ∧ (normalCoord u).1 ≤ 13 / 12 := by
  have h := abs_le.mp ((Complex.abs_re_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))
  exact ⟨by change 11 / 12 ≤ 1 - (u : ℂ).re / 12; linarith [h.2],
    by change 1 - (u : ℂ).re / 12 ≤ 13 / 12; linarith [h.1]⟩

private theorem normalCoord_height (u : Circle) :
    -1 / 12 ≤ (normalCoord u).2 ∧ (normalCoord u).2 ≤ 1 / 12 := by
  have h := abs_le.mp ((Complex.abs_im_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))
  exact ⟨by change -1 / 12 ≤ (u : ℂ).im / 12; linarith [h.1],
    by change (u : ℂ).im / 12 ≤ 1 / 12; linarith [h.2]⟩

private def peripheralCoord (q : Circle × Circle) : ℂ × ℝ :=
  ((normalCoord q.1).1 • (Complex.I * (q.2 : ℂ)) - 1, (normalCoord q.1).2)

private theorem peripheralCoord_continuous : Continuous peripheralCoord := by
  unfold peripheralCoord normalCoord
  fun_prop

private theorem peripheralCoord_radius (q : Circle × Circle) :
    ‖(peripheralCoord q).1 + 1‖ = (normalCoord q.1).1 := by
  rw [peripheralCoord, sub_add_cancel, norm_smul, norm_mul, Complex.norm_I, Circle.norm_coe,
    mul_one, Real.norm_of_nonneg ((by norm_num : (0 : ℝ) ≤ 11 / 12).trans
      (normalCoord_radius q.1).1), mul_one]

private theorem strand_re_abs_ge {z : Circle} (h : -1 / 12 ≤ (strand z).2) :
    1 / 4 ≤ |(z : ℂ).re| := by
  apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp
  rw [sq_abs]
  change -1 / 12 ≤ 2 * (z : ℂ).re ^ 2 - 1 + (z : ℂ).im / 2 at h
  nlinarith [Complex.im_le_norm (z : ℂ), Circle.norm_coe z]

private theorem peripheralCoord_avoids_strand (q : Circle × Circle) :
    peripheralCoord q ∉ range strand := by
  rintro ⟨z, hz⟩
  have hh : (strand z).2 = (normalCoord q.1).2 := congrArg Prod.snd hz
  obtain ⟨hlo, hhi⟩ := normalCoord_height q.1
  have hre := lowerStrand_real (by linarith : (strand z).2 ≤ 3 / 4)
  have h := peripheralCoord_radius q
  rw [← hz, hre, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
    Real.norm_eq_abs] at h
  obtain ⟨hrlo, hrhi⟩ := normalCoord_radius q.1
  have hx := abs_le.mp ((Complex.abs_re_le_norm (z : ℂ)).trans_eq (Circle.norm_coe z))
  have hsmall := strand_re_abs_ge (hlo.trans_eq hh.symm)
  rw [abs_of_nonneg (by linarith [hx.1])] at h
  have hb : |(z : ℂ).re| ≤ 1 / 12 := abs_le.mpr
    ⟨by linarith, by linarith⟩
  linarith

private theorem peripheralCoord_avoids_crossing (q : Circle × Circle) :
    peripheralCoord q ∉ range crossing := by
  rintro ⟨z, hz⟩
  have hh : (normalCoord q.1).2 = 0 := (congrArg Prod.snd hz).symm
  have hr := peripheralCoord_radius q
  rw [← hz] at hr
  have hr' : (normalCoord q.1).1 = 1 := hr.symm.trans (by simp [crossing])
  have hc : (q.1 : ℂ).re ^ 2 + (q.1 : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe q.1
  have hx : (q.1 : ℂ).re = 0 := by linarith [show 1 - (q.1 : ℂ).re / 12 = 1 from hr']
  have hy : (q.1 : ℂ).im = 0 := by linarith [show (q.1 : ℂ).im / 12 = 0 from hh]
  simp [hx, hy] at hc

private theorem peripheralCoord_mem (q : Circle × Circle) :
    chart (peripheralCoord q) ∈ LinkComplement := by
  intro h
  obtain ⟨i, z, hz⟩ := mem_iUnion.mp h
  fin_cases i
  · exact peripheralCoord_avoids_strand q ⟨z, chart_embedding.isEmbedding.injective hz⟩
  · exact peripheralCoord_avoids_crossing q ⟨z, chart_embedding.isEmbedding.injective hz⟩

/-- An explicit torus around the plotted crossing circle. The first coordinate
runs in its normal plane and the second goes along its disk parallel (X l.947–958). -/
def crossingPeripheralTorus : C(Circle × Circle, LinkComplement) :=
  ⟨fun q ↦ ⟨chart (peripheralCoord q), peripheralCoord_mem q⟩,
    (chart_embedding.contMDiff.continuous.comp peripheralCoord_continuous).subtype_mk _⟩

private theorem crossingPeripheralTorus_base :
    crossingPeripheralTorus (1, 1) = crossingParallelBase := by
  apply Subtype.ext
  rw [← crossingDiskParallel.source, crossingDiskParallel_chart]
  norm_num [crossingPeripheralTorus, peripheralCoord, normalCoord, Complex.real_smul]

/-- The normal circle of the crossing component, based at the disk parallel and
traversing the upper half of the normal plane first (X l.947–958). -/
def crossingDiskMeridian : Path crossingParallelBase crossingParallelBase :=
  ((Circle.expLoop.prod (Path.refl (1 : Circle))).map crossingPeripheralTorus.continuous).cast
    crossingPeripheralTorus_base.symm crossingPeripheralTorus_base.symm

/-- The same crossing meridian based at the upper annular point (X l.1034–1039). -/
def capCrossingMeridian : PathGroup LinkComplement capTwistBase :=
  PathGroup.conjPath twistToCrossingParallel (pathClass crossingDiskMeridian)

private theorem torusLongitude_loop :
    (((Path.refl (1 : Circle)).prod Circle.expLoop).map crossingPeripheralTorus.continuous).cast
      crossingPeripheralTorus_base.symm crossingPeripheralTorus_base.symm =
        crossingDiskParallel := by
  apply Path.ext
  funext t
  apply Subtype.ext
  rw [crossingDiskParallel_chart]
  change chart (peripheralCoord (1, Circle.expLoop t)) = _
  have hi : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by simp [Circle.coe_exp]
  have hr : (1 - 12⁻¹ : ℂ) = 11 / 12 := by ring
  simp [peripheralCoord, normalCoord, Circle.expLoop, Circle.exp_add, hi, hr]

/-- The two loops on the plotted crossing torus commute in the link complement
(X l.953–958, l.1034–1037). -/
theorem crossingDiskMeridian_commutes :
    Commute (pathClass crossingDiskMeridian) (pathClass crossingDiskParallel) := by
  let m := pathClass (Circle.expLoop.prod (Path.refl (1 : Circle)))
  let l := pathClass ((Path.refl (1 : Circle)).prod Circle.expLoop)
  let e := pathGroupEquiv.trans (TauCeti.torusFundamentalGroupMulEquiv (1, 1))
  have h := (Commute.all (e m) (e l)).map e.symm
  simp only [MulEquiv.symm_apply_apply] at h
  rw [crossingDiskMeridian, ← torusLongitude_loop, ← PathGroup.mapOfEq_pathClass,
    ← PathGroup.mapOfEq_pathClass]
  exact h.map (PathGroup.mapOfEq crossingPeripheralTorus crossingPeripheralTorus_base)

/-- The common meridian commutes with the positive disk longitude in the upper
cap marking (X l.953–958, l.1036–1039). -/
theorem capCrossingMeridian_commutes :
    Commute capCrossingMeridian
      (pathClass upperMeridian₁ * upperTwistWord⁻¹ *
        (pathClass upperMeridian₁)⁻¹ * upperTwistWord) := by
  rw [← crossingParallel_word]
  exact crossingDiskMeridian_commutes.map (PathGroup.conjPath twistToCrossingParallel)

private theorem cap_relations_iff {G : Type*} [Group G] (u v m : G)
    (h : Commute m (u * ((u⁻¹ * v) ^ 2)⁻¹ * u⁻¹ * (u⁻¹ * v) ^ 2)) :
    let d := (u⁻¹ * v) ^ 2
    m * u * m⁻¹ = v ↔ m * (d⁻¹ * u⁻¹ * d) * m⁻¹ = d⁻¹ * v⁻¹ * d := by
  dsimp only
  let d := (u⁻¹ * v) ^ 2
  have hv : u * (d⁻¹ * u⁻¹ * d) = v * (d⁻¹ * v⁻¹ * d) := by
    simp only [d, pow_two]
    group
  have hprod : (m * u * m⁻¹) * (m * (d⁻¹ * u⁻¹ * d) * m⁻¹) =
      v * (d⁻¹ * v⁻¹ * d) := calc
    _ = m * (u * d⁻¹ * u⁻¹ * d) * m⁻¹ := by group
    _ = u * (d⁻¹ * u⁻¹ * d) := by
      change Commute m (u * d⁻¹ * u⁻¹ * d) at h
      rw [h.eq]
      group
    _ = _ := hv
  exact ⟨fun h₁ ↦ mul_left_cancel (h₁ ▸ hprod), fun h₂ ↦ mul_right_cancel (h₂ ▸ hprod)⟩

/-- For this geometric crossing meridian either based lower-cap equation
implies the other. The commutation needed for the cancellation comes from
the actual crossing torus (X l.953–958, l.1037–1039). -/
theorem lowerCap_relations_iff :
    capCrossingMeridian * pathClass upperMeridian₁ * capCrossingMeridian⁻¹ =
        pathClass upperMeridian₃ ↔
      capCrossingMeridian *
        (upperTwistWord⁻¹ * (pathClass upperMeridian₁)⁻¹ * upperTwistWord) *
          capCrossingMeridian⁻¹ =
        upperTwistWord⁻¹ * (pathClass upperMeridian₃)⁻¹ * upperTwistWord :=
  cap_relations_iff _ _ _ capCrossingMeridian_commutes

end

end ExoticS4.KnotBar.Satellite.FourPlat
