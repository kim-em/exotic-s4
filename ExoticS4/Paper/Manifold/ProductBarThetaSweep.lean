module

public import ExoticS4.Paper.Manifold.ProductBarThetaOuter
import all ExoticS4.Paper.Manifold.ProductBarThetaOuter
import all ExoticS4.Paper.Manifold.ProductBarThetaBand
import all ExoticS4.Paper.Manifold.ProductBarThetaBridge
import all ExoticS4.Paper.Manifold.ProductBarCore
import TauCeti.Topology.Homotopy.Path
import ExoticS4.Paper.Manifold.PathSquare

/-!
# A surface homotopy from the outer cuff to the theta spine

Slide the sides of the band to its center line. This restores both complete attaching
parallels. Rotate each annulus along the remaining subarc of the bridge to its self
circle. Both steps take place on the rounded surface (X l.1619–1624).
-/

public noncomputable section

open Set Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.ProductBar.ThetaBand

private def footTime (u : Bool) : I := (center_mem_bridge (level u)).choose

private theorem footTime_spec (u : Bool) : thetaBridge (footTime u) = point (mid, level u) :=
  (center_mem_bridge (level u)).choose_spec

private theorem start_spec (u : Bool) : thetaBridge (level u) = selfCuff u 1 := by
  cases u <;> first | exact thetaBridge.source | exact thetaBridge.target

/-- The part of the joining arc from each self circle to the center of its band foot. -/
private def bridgeLeg (u : Bool) : Path (selfCuff u 1) (point (mid, level u)) :=
  (thetaBridge.subpath (level u) (footTime u)).cast (start_spec u).symm (footTime_spec u).symm

private theorem bridge_height_anti : Antitone (fun r : I => (thetaBridge r).val.val.2) := by
  intro a b hab
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.strictAntiOn_cos.antitoneOn _ _ (mul_le_mul_of_nonneg_left hab Real.pi_pos.le)
  all_goals exact ⟨mul_nonneg Real.pi_pos.le (unitInterval.nonneg _),
    mul_le_of_le_one_right Real.pi_pos.le (unitInterval.le_one _)⟩

private theorem bridge_radius (r : I) :
    (thetaBridge r).val.val.2 ^ 2 = 3/2 + 2 * (bridgeCircle r : ℂ).re := by
  have he := height_sq (thetaBridge r)
  change _ ^ 2 = 2 + (bridgeCircle r : ℂ).re + (↑((bridgeCircle r)⁻¹) : ℂ).re - 1/2 at he
  rw [Circle.coe_inv_eq_conj, Complex.conj_re] at he
  linarith only [he]

private theorem leg_mem (u : Bool) (r : I) : bridgeLeg u r ∈ annulus u := by
  let j := footTime u
  have hend := (meets_annulus (mid, level u) u).mpr rfl
  rw [← footTime_spec u] at hend
  have hr : bridgeLeg u r ∈ thetaBridge '' uIcc (level u) j :=
    Path.range_subpath thetaBridge (level u) j ▸ mem_range_self r
  obtain ⟨k, hk, he⟩ := hr
  rw [← he]
  cases u
  · rw [uIcc_of_ge (show j ≤ level false from unitInterval.le_one _)] at hk
    have hh := bridge_height_anti hk.1
    obtain ⟨h₀, hr⟩ := hend
    change (thetaBridge j).val.val.2 ≤ 0 at h₀
    change (4/5 : ℝ) ≤ (bridgeCircle j : ℂ).re at hr
    refine ⟨hh.trans h₀, ?_⟩
    change (4/5 : ℝ) ≤ (bridgeCircle k : ℂ).re
    nlinarith only [bridge_radius k, bridge_radius j, hr, sq_le_sq' (a := (thetaBridge j).val.val.2)
      (b := -(thetaBridge k).val.val.2) (by linarith) (by linarith)]
  · rw [uIcc_of_le (show level true ≤ j from unitInterval.nonneg _)] at hk
    have hh := bridge_height_anti hk.2
    obtain ⟨h₀, hr⟩ := hend
    change 0 ≤ (thetaBridge j).val.val.2 at h₀
    change (4/5 : ℝ) ≤ (↑((bridgeCircle j)⁻¹) : ℂ).re at hr
    refine ⟨h₀.trans hh, ?_⟩
    change (4/5 : ℝ) ≤ (↑((bridgeCircle k)⁻¹) : ℂ).re
    rw [Circle.coe_inv_eq_conj, Complex.conj_re] at hr ⊢
    nlinarith only [bridge_radius k, bridge_radius j, hr, pow_le_pow_left₀ h₀ hh 2]

private def legCoords (u : Bool) : C(I, Strip) :=
  (annulusHomeomorph u).symm.toContinuousMap.comp
    ⟨fun t => ⟨bridgeLeg u t, leg_mem u t⟩, (bridgeLeg u).continuous.subtype_mk _⟩

private theorem legCoords_spec (u : Bool) (t : I) :
    liftStrip u (legCoords u t) = bridgeLeg u t :=
  congrArg Subtype.val ((annulusHomeomorph u).apply_symm_apply _)

private theorem lift_inj (u : Bool) : Function.Injective (liftStrip u) :=
  Subtype.val_injective.comp (annulusHomeomorph u).injective

private def centralLoop (u : Bool) : Path (point (mid, level u)) (point (mid, level u)) where
  toFun t := bank u (Circle.expLoop t)
  continuous_toFun := (bank_continuous u).comp Circle.expLoop.continuous
  source' := by rw [Circle.expLoop.source, ← bank_foot, phase_mid, one_pow]
  target' := by rw [Circle.expLoop.target, ← bank_foot, phase_mid, one_pow]

private def selfTurn (u : Bool) := Circle.expLoop.map (selfCuff u).continuous

private theorem self_zero (u : Bool) (z : Circle) :
    liftStrip u (z, ⟨0, by norm_num⟩) = selfCuff u z := by
  have hp : parallel ⟨0, by norm_num⟩ = 1 := by
    apply Circle.ext
    apply Complex.ext <;> norm_num [parallel]
  have ht := ((mem_range_selfCuff u _).mp ⟨z, rfl⟩).1
  have he := height_sq (selfCuff u z)
  apply Subtype.ext
  apply Subtype.ext
  cases u
  · rw [selfCuff_vertical_torus] at he
    refine Prod.ext (by rw [selfCuff_vertical_torus]; exact Prod.ext hp rfl) ?_
    change -1 * Real.sqrt (3/2 + _ + _) = _
    change 0 < -1 * _ at ht
    simp only [hp, Circle.coe_one, Complex.one_re, torusRadiusSq] at he ⊢
    rw [show 3/2 + (z : ℂ).re + 1 = (selfCuff false z).val.val.2 ^ 2 by linarith,
      Real.sqrt_sq_eq_abs, abs_of_neg (by linarith)]; ring
  · rw [selfCuff_horizontal_torus] at he
    refine Prod.ext (by rw [selfCuff_horizontal_torus]; exact Prod.ext rfl hp) ?_
    change 1 * Real.sqrt (3/2 + _ + _) = _
    change 0 < 1 * _ at ht
    simp only [hp, Circle.coe_one, Complex.one_re, torusRadiusSq] at he ⊢
    rw [show 3/2 + (z : ℂ).re + 1 = (selfCuff true z).val.val.2 ^ 2 by linarith,
      Real.sqrt_sq (by linarith)]; ring

private def rotateSquare (u : Bool) : C(I × I, RoundedBoundary) where
  toFun p := liftStrip u (Circle.expLoop p.1 * (legCoords u p.2).1, (legCoords u p.2).2)
  continuous_toFun := (liftStrip_continuous u).comp
    (((Circle.expLoop.continuous.comp continuous_fst).mul
      (continuous_fst.comp ((legCoords u).continuous.comp continuous_snd))).prodMk
        (continuous_snd.comp ((legCoords u).continuous.comp continuous_snd)))

private theorem rotate_zero (u : Bool) (t : I) : selfTurn u t = rotateSquare u (t, 0) := by
  have hz : legCoords u 0 = (1, ⟨0, by norm_num⟩) := (lift_inj u)
    ((legCoords_spec u 0).trans ((bridgeLeg u).source.trans (self_zero u 1).symm))
  change selfCuff u _ = liftStrip u _
  rw [hz, mul_one, self_zero]

private theorem rotate_one (u : Bool) (t : I) : centralLoop u t = rotateSquare u (t, 1) := by
  have he : bank u 1 = point (mid, level u) := by simpa [phase_mid] using bank_foot u mid
  have hz := (lift_inj u) ((legCoords_spec u 1).trans ((bridgeLeg u).target.trans he.symm))
  change legCoords u 1 = (1 * offset u, _) at hz
  change liftStrip u _ = liftStrip u _
  rw [hz, one_mul]

private theorem rotate_end (u : Bool) (r : I) (x : I) (hx : Circle.expLoop x = 1) :
    bridgeLeg u r = rotateSquare u (x, r) := by
  change _ = liftStrip u (Circle.expLoop x * _, _)
  rw [hx, one_mul]
  exact (legCoords_spec u r).symm

private def widthAt (right : Bool) (r : I) : Width :=
  Icc.convexComb mid (edge right) r

private theorem widthAt_cont (e : Bool) : Continuous (widthAt e) := by
  unfold widthAt; fun_prop

private def footArc (u e : Bool) :
    Path (point (mid, level u)) (point (edge e, level u)) where
  toFun r := point (widthAt e r, level u)
  continuous_toFun := point_continuous.comp ((widthAt_cont e).prodMk continuous_const)
  source' := by simp [widthAt]
  target' := by simp [widthAt]

private def middle : Path (point (mid, level true)) (point (mid, level false)) where
  toFun t := point (mid, t)
  continuous_toFun := point_continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := rfl

private theorem bridge_leg_square :
    ((bridgeLeg true).trans middle).Homotopic (thetaBridge.trans (bridgeLeg false)) := by
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hs : IsSimplyConnected (range thetaBridge) := by
    rw [← image_univ, thetaBridge_isEmbedding.isSimplyConnected_image]
    exact (Homeomorph.Set.univ I).toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance
  have hl (u : Bool) (t : I) : bridgeLeg u t ∈ range thetaBridge := ⟨_, rfl⟩
  exact ⟨(Path.exists_homotopy_forall_mem_of_isSimplyConnected hs
    (p := (bridgeLeg true).trans middle) (q := thetaBridge.trans (bridgeLeg false))
    (fun t => by rw [Path.trans_apply]; split <;> first | exact hl _ _ | exact center_mem_bridge _)
    (fun t => by rw [Path.trans_apply]; split <;> exact mem_range_self _)
    ).choose⟩

private def spreadSquare (u : Bool) : C(I × I, RoundedBoundary) where
  toFun p := bank u (Circle.exp ((1 - p.1.val) * angle (widthAt true p.2) +
    p.1.val * (2 * Real.pi - angle (widthAt true p.2))))
  continuous_toFun := (bank_continuous u).comp (Circle.exp.continuous.comp (by
    unfold angle; have := widthAt_cont true; fun_prop))

private theorem spread_zero (u : Bool) (t : I) : centralLoop u t = spreadSquare u (t, 0) := by
  change bank u (Circle.expLoop t) = bank u (Circle.exp _)
  simp [widthAt, angle, mid, Circle.expLoop_apply, mul_comm]

private theorem spread_one (u : Bool) (t : I) : bankPath u t = spreadSquare u (t, 1) := by
  change bank u (Circle.exp (longAngle t)) = bank u (Circle.exp _)
  simp [widthAt, longAngle, alpha]

private theorem widthAt_neg (r : I) : angle (widthAt false r) = -angle (widthAt true r) := by
  unfold angle
  have he : (widthAt false r).val = -(widthAt true r).val := by
    change (1-r.val)*0 + r.val * -(1/16) = -((1-r.val)*0 + r.val*(1/16)); ring
  rw [he, Real.arcsin_neg, mul_neg]

private theorem spread_right (u : Bool) (r : I) : footArc u true r = spreadSquare u (0, r) := by
  change point _ = bank u (Circle.exp _)
  simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, phase_angle, bank_foot]

private theorem spread_left (u : Bool) (r : I) : footArc u false r = spreadSquare u (1, r) := by
  change point _ = bank u (Circle.exp _)
  simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_two_pi, one_mul, ← widthAt_neg,
    phase_angle, bank_foot]

private def sideSquare (e : Bool) : C(I × I, RoundedBoundary) :=
  ⟨fun p => point (widthAt e p.2, p.1),
    point_continuous.comp (((widthAt_cont e).comp continuous_snd).prodMk continuous_fst)⟩

private theorem flip_square {X : Type*} [TopologicalSpace X] {a b c d : X}
    {u : Path a b} {v : Path c d} {f : Path a c} {g : Path b d}
    (h : (f.trans v).Homotopic (u.trans g)) :
    (g.trans v.symm).Homotopic (u.symm.trans f) := by
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at h ⊢
  have he := congrArg
    (fun w => ((Path.Homotopic.Quotient.mk u).symm.trans w).trans
      (Path.Homotopic.Quotient.mk v).symm) h
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk u).symm (Path.Homotopic.Quotient.mk u),
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans] using he.symm

private theorem side_square (e : Bool) :
    ((footArc true e).trans (sidePath e)).Homotopic (middle.trans (footArc false e)) :=
  (homotopic_of_square (sideSquare e) _ _ _ _ (fun s => by
    change point _ = point (widthAt e 0, s); simp [widthAt]) (fun _ => rfl) (fun _ => rfl)
    (fun s => by change point _ = point (widthAt e 1, s); simp [widthAt])).symm

private theorem bank_square (u : Bool) :
    ((footArc u true).trans (bankPath u)).Homotopic ((centralLoop u).trans (footArc u false)) :=
  (homotopic_of_square (spreadSquare u) _ _ _ _ (spread_zero u) (spread_left u)
    (spread_right u) (spread_one u)).symm

private theorem rotate_square (u : Bool) :
    ((bridgeLeg u).trans (centralLoop u)).Homotopic ((selfTurn u).trans (bridgeLeg u)) :=
  (homotopic_of_square (rotateSquare u) _ _ _ _ (rotate_zero u)
    (fun t => rotate_end u t 1 Circle.expLoop.target)
    (fun t => rotate_end u t 0 Circle.expLoop.source) (rotate_one u)).symm

private theorem compose_squares {X : Type*} [TopologicalSpace X] {a b c x y z : X}
    {f : Path a x} {g : Path b y} {k : Path c z}
    {u : Path a b} {v : Path b c} {p : Path x y} {q : Path y z}
    (hp : (f.trans p).Homotopic (u.trans g)) (hq : (g.trans q).Homotopic (v.trans k)) :
    (f.trans (p.trans q)).Homotopic ((u.trans v).trans k) := by
  rw [← Path.Homotopic.Quotient.eq] at hp hq ⊢
  simp only [Path.Homotopic.Quotient.mk_trans] at hp hq ⊢
  rw [← Path.Homotopic.Quotient.trans_assoc, hp, Path.Homotopic.Quotient.trans_assoc, hq,
    ← Path.Homotopic.Quotient.trans_assoc]

private def centralWord :=
  ((((centralLoop true).trans middle).trans (centralLoop false).symm).trans middle.symm)

/-- A basing path on the rounded surface through the center of the upper band foot. -/
def cuffAccess : Path (selfCuff true 1) outerBase :=
  (bridgeLeg true).trans (footArc true true)

/-- A loop around the outer boundary is homotopic on the surface to the spine word,
with the actual basing path accounted for (X l.1619–1624). -/
theorem outerPath_surface_word :
    (cuffAccess.trans outerPath).Homotopic
      (((((Circle.expLoop.map (selfCuff true).continuous).trans thetaBridge).trans
        (Circle.expLoop.map (selfCuff false).continuous).symm).trans thetaBridge.symm).trans
          cuffAccess) := by
  have hs := compose_squares (compose_squares (compose_squares (bank_square true)
    (side_square false)) (flip_square (bank_square false))) (flip_square (side_square true))
  have hr := compose_squares (compose_squares (compose_squares (rotate_square true)
    bridge_leg_square) (flip_square (rotate_square false))) (flip_square bridge_leg_square)
  change ((footArc true true).trans outerPath).Homotopic
    (centralWord.trans (footArc true true)) at hs
  change ((bridgeLeg true).trans centralWord).Homotopic _ at hr
  exact (((Path.Homotopic.trans_assoc _ _ _).trans
    ((Path.Homotopic.refl _).hcomp hs)).trans (Path.Homotopic.trans_assoc _ _ _).symm).trans
    ((hr.hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_assoc _ _ _))

private theorem self_mem_annulus (u : Bool) (z : Circle) : selfCuff u z ∈ annulus u :=
  liftStrip_range u ▸ ⟨_, self_zero u z⟩

private theorem rim_disjoint_self (u b : Bool) :
    Disjoint (attachingRim u) (range (selfCuff b)) := by
  apply disjoint_left.mpr
  rintro _ ⟨v, he⟩ ⟨z, rfl⟩
  by_cases h : u = b
  · subst b
    rw [← self_zero u z] at he
    have hi := congrArg (fun p : Strip => p.2.val) (lift_inj u he)
    cases u <;> norm_num [bank] at hi
  · have hA : selfCuff b z ∈ annulus u := he ▸ liftStrip_range u ▸ mem_range_self _
    have hB := self_mem_annulus b z
    cases u <;> cases b <;> first | exact h rfl |
      exact disjoint_left.mp annuli_disjoint hA hB | exact disjoint_left.mp annuli_disjoint hB hA

private theorem band_avoids_self (s : Width) (t : I) (b : Bool) :
    point (s, t) ∉ range (selfCuff b) := by
  rintro ⟨z, hz⟩
  have ht := (meets_annulus (s,t) b).mp (hz ▸ self_mem_annulus b z)
  change t = level b at ht
  subst t
  exact disjoint_left.mp (rim_disjoint_self b b) ⟨_, bank_foot b s⟩ ⟨z, hz⟩

/-- The embedded outer circle misses both marked self circles, including at all
four attaching corners (X l.1619–1624). -/
theorem outerCuff_disjoint_self (b : Bool) :
    Disjoint (range outerCuff) (range (selfCuff b)) := by
  rw [outerCuff_range]
  apply disjoint_left.mpr
  rintro q (((hu | ⟨t, rfl⟩) | hl) | ⟨t, rfl⟩)
  · exact disjoint_left.mp (rim_disjoint_self true b) hu.1
  · exact band_avoids_self _ _ _
  · exact disjoint_left.mp (rim_disjoint_self false b) hl.1
  · exact band_avoids_self _ _ _

/-- A full smooth self-cuff collar of uniform positive width misses the outer curve,
on each of the two sheets (X l.1620–1624). -/
theorem selfCollar_avoids_outer (b : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : Circle, ∀ s : ℝ, |s| < ε →
      selfCuffCollar b (z, s) ∉ range outerCuff := by
  have hc : Continuous (selfCuffCollar b) :=
    continuousOn_univ.mp ((selfCuffCollar_source b) ▸
      (selfCuffCollar b).toOpenPartialHomeomorph.continuousOn)
  have ho := (isCompact_range outerCuff.continuous).isClosed.isOpen_compl.preimage hc
  have hz : univ ×ˢ ({0} : Set ℝ) ⊆ (selfCuffCollar b) ⁻¹' (range outerCuff)ᶜ := by
    rintro ⟨z, s⟩ ⟨-, hs⟩
    obtain rfl : s = 0 := hs
    change selfCuffCollar b (z, 0) ∉ range outerCuff
    rw [selfCuffCollar_zero]
    exact fun h => disjoint_left.mp (outerCuff_disjoint_self b) h (mem_range_self _)
  obtain ⟨U, V, -, hV, hU, h₀, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton ho hz
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV 0 (h₀ (mem_singleton 0))
  refine ⟨ε, hε, fun z s hs => hUV ⟨hU (mem_univ z), hsub ?_⟩⟩
  simpa using hs

end ExoticS4.KnotBar.ProductBar.ThetaBand
