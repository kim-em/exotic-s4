import ExoticS4.Paper.Manifold.DrilledBarBoundary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The connecting band of the satellite external cuff

X 869–875 joins the two end meridians by an arc in the four-holed boundary
surface. The band is made of a strip in each end pants and the strip following
the chosen winding in the complementary annulus.
-/

open TauCeti Set Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.DrilledTube

/-- Angular parameters of the narrow connecting strip, in radians (X 869–874). -/
abbrev CuffAngle := Icc (-(1 / 4) : ℝ) (1 / 4)

private def stripRadius (s : I) : ℝ := 1 / 4 + 7 / 4 * s.val

private def stripPoint (s : I) (θ : CuffAngle) : ℂ :=
  ((1 - s.val : ℝ) : ℂ) + (stripRadius s : ℂ) * (Circle.exp θ.val : ℂ)

private theorem stripRadius_pos (s : I) : 0 < stripRadius s := by
  dsimp [stripRadius]
  linarith [s.property.1]

private theorem stripPoint_mem (s : I) (θ : CuffAngle) :
    stripPoint s θ ∈ StandardMarking.compactPants := by
  constructor
  · have hcos : (1 / 2 : ℝ) ≤ Real.cos θ.val := by
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := θ.val),
        mul_nonneg (sub_nonneg.mpr θ.property.2) (sub_nonneg.mpr θ.property.1)]
    have h := Complex.re_le_norm (stripPoint s θ)
    have he : (stripPoint s θ).re = 1 - s.val + stripRadius s * Real.cos θ.val := by
      simp [stripPoint, Complex.mul_re, Circle.coe_exp, Complex.exp_re]
    rw [he] at h
    have hm := mul_nonneg (stripRadius_pos s).le (sub_nonneg.mpr hcos)
    dsimp [stripRadius] at h hm
    linarith [s.property.2]
  · constructor
    · have h := norm_sub_norm_le
          ((stripRadius s : ℂ) * (Circle.exp θ.val : ℂ)) (s.val : ℂ)
      have he : stripPoint s θ - 1 =
          (stripRadius s : ℂ) * (Circle.exp θ.val : ℂ) - (s.val : ℂ) := by
        simp only [stripPoint, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [he]
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (stripRadius_pos s).le, Real.norm_of_nonneg s.property.1] at h
      simp only [stripRadius, Circle.coe_exp] at h ⊢
      linarith [s.property.1]
    · have h := norm_add_le (((1 - s.val : ℝ) : ℂ))
          ((stripRadius s : ℂ) * (Circle.exp θ.val : ℂ))
      simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (stripRadius_pos s).le,
        Real.norm_of_nonneg (sub_nonneg.mpr s.property.2)] at h
      dsimp [stripPoint, stripRadius]
      dsimp [stripRadius] at h
      linarith [s.property.2]

/-- Strip in one end pants, from the meridian about 1 to the common outer cuff.
The intermediate circles are strictly nested and only a narrow sector is used
(X 869–874). -/
def endStrip : C(I × CuffAngle, Pants) :=
  ⟨fun q ↦ ⟨stripPoint q.1 q.2, stripPoint_mem q.1 q.2⟩,
    (show Continuous (fun q : I × CuffAngle ↦ stripPoint q.1 q.2) by
      dsimp [stripPoint, stripRadius]
      fun_prop).subtype_mk _⟩

private theorem stripPoint_height_le {s t : I} {θ φ : CuffAngle}
    (e : stripPoint s θ = stripPoint t φ) (h : s.val ≤ t.val) : t.val ≤ s.val := by
  have he : (stripRadius t : ℂ) * (Circle.exp φ.val : ℂ) =
      (stripRadius s : ℂ) * (Circle.exp θ.val : ℂ) + ((t.val - s.val : ℝ) : ℂ) := by
    dsimp [stripPoint] at e
    simp only [Complex.ofReal_sub, Circle.coe_exp] at e ⊢
    linear_combination -e
  have hb := norm_add_le ((stripRadius s : ℂ) * (Circle.exp θ.val : ℂ))
    ((t.val - s.val : ℝ) : ℂ)
  rw [← he] at hb
  simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (stripRadius_pos s).le, Real.norm_of_nonneg (stripRadius_pos t).le,
    Real.norm_of_nonneg (sub_nonneg.mpr h)] at hb
  dsimp [stripRadius] at hb
  linarith

/-- The two coordinates of the end strip are embedded in the physical pants
(X 869–874). -/
theorem endStrip_closed : IsClosedEmbedding endStrip := by
  refine endStrip.continuous.isClosedEmbedding ?_
  rintro ⟨s, θ⟩ ⟨t, φ⟩ he
  have e : stripPoint s θ = stripPoint t φ := congrArg Subtype.val he
  have hst : s = t := Subtype.ext <| (le_total s.val t.val).elim
    (fun h ↦ h.antisymm (stripPoint_height_le e h))
    (fun h ↦ (stripPoint_height_le e.symm h).antisymm h)
  subst t
  have hw : Circle.exp θ.val = Circle.exp φ.val := Subtype.ext <|
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (stripRadius_pos s).ne')
      (add_left_cancel e)
  exact Prod.ext rfl (Subtype.ext <| Circle.exp_injOn_Icc
    (by linarith [Real.pi_gt_three]) θ.property φ.property hw)

theorem endStrip_outer (θ : CuffAngle) : endStrip (1, θ) = outerCuff (Circle.exp θ.val) := by
  apply Subtype.ext
  norm_num [endStrip, stripPoint, stripRadius, outerCuff]

theorem endStrip_inner (θ : CuffAngle) :
    (endStrip (0, θ) : ℂ) = 1 + (Circle.exp θ.val : ℂ) / 4 := by
  simp [endStrip, stripPoint, stripRadius, div_eq_inv_mul]

variable (p : ℕ) (hp : Odd p)

/-- The end strip in the physical drilled filling at the chosen height (X 869–874). -/
def physicalEndStrip (t : I) : C(I × CuffAngle, physicalExterior p hp) :=
  (physicalSlice p hp t).comp endStrip

private def outsideHeight (s : I) : ℝ := 1 / 2 + (2 * Real.pi - 1) * s.val

private def outsideAngle (n : ℤ) (q : I × CuffAngle) : ℝ :=
  n * (2 * Real.pi) * q.1.val + q.2.val

/-- Widen the outside spanning arc by the same angular coordinate at both end
pants. Integral winding makes the end angles agree exactly (X 871–874). -/
def outsideStrip (n : ℤ) : C(I × CuffAngle, physicalExterior p hp) :=
  (physicalTorus p hp).comp ⟨fun q ↦ (Circle.exp (outsideAngle n q),
    Circle.exp (outsideHeight q.1)), by
      dsimp [outsideAngle, outsideHeight]
      fun_prop⟩

private theorem outsideHeight_bounds (s : I) :
    outsideHeight s ∈ Icc (1 / 2 : ℝ) (-(1 / 2) + 2 * Real.pi) := by
  have hpos : 0 < 2 * Real.pi - 1 := by linarith [Real.pi_gt_three]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hpos.le s.property.1),
    by dsimp [outsideHeight]; linarith [mul_le_mul_of_nonneg_left s.property.2 hpos.le]⟩

/-- The complementary annulus contains a closed embedded strip of the prescribed
winding (X 871–874). -/
theorem outsideStrip_closed (n : ℤ) : IsClosedEmbedding (outsideStrip p hp n) := by
  refine (outsideStrip p hp n).continuous.isClosedEmbedding ?_
  rintro ⟨s, θ⟩ ⟨t, φ⟩ e
  have he := (physicalTorus_closed p hp).injective e
  have hh := Circle.exp_injOn_Icc (by linarith :
    -(1 / 2 : ℝ) + 2 * Real.pi - 1 / 2 < 2 * Real.pi)
    (outsideHeight_bounds s) (outsideHeight_bounds t) (congrArg Prod.snd he)
  have hst : s = t := Subtype.ext <| mul_left_cancel₀
    (by linarith [Real.pi_gt_three] : 2 * Real.pi - 1 ≠ 0) (add_left_cancel hh)
  subst t
  have ha := congrArg Prod.fst he
  change Circle.exp (outsideAngle n (s, θ)) = Circle.exp (outsideAngle n (s, φ)) at ha
  simp only [outsideAngle, Circle.exp_add, mul_left_cancel_iff] at ha
  exact Prod.ext rfl (Subtype.ext <| Circle.exp_injOn_Icc
    (by linarith [Real.pi_gt_three]) θ.property φ.property ha)

/-- At width zero this strip uses precisely the spanning arc of the longitude
calculation (X 872–879). -/
theorem outsideStrip_center (n : ℤ) (s : I) :
    outsideStrip p hp n (s, ⟨0, by norm_num⟩) = spanningArc p hp n s := by
  change physicalTorus p hp (Circle.exp (_ + 0), _) = physicalTorus p hp (Circle.exp _, _)
  simp only [add_zero]
  rfl

/-- The high side of the pants strip glues to the starting edge of the complementary
strip at its original angular coordinates (X 869–874). -/
theorem outsideStrip_start (n : ℤ) (θ : CuffAngle) :
    outsideStrip p hp n (0, θ) = physicalEndStrip p hp 1 (1, θ) := by
  rw [physicalEndStrip, ContinuousMap.comp_apply, endStrip_outer]
  change outsideStrip p hp n (0, θ) = physicalAnnulus p hp (Circle.exp θ.val, 1)
  rw [physicalAnnulus_eq_torus]
  apply congrArg (physicalTorus p hp)
  refine Prod.ext (by simp [outsideAngle]) ?_
  change Circle.exp (outsideHeight 0) = Circle.exp (1 - 1 / 2)
  apply congrArg Circle.exp
  norm_num [outsideHeight]

/-- The low side of the pants strip glues to the terminal edge of the complementary
strip, since its meridian angle made an integral number of turns (X 869–874). -/
theorem outsideStrip_end (n : ℤ) (θ : CuffAngle) :
    outsideStrip p hp n (1, θ) = physicalEndStrip p hp 0 (1, θ) := by
  rw [physicalEndStrip, ContinuousMap.comp_apply, endStrip_outer]
  change outsideStrip p hp n (1, θ) = physicalAnnulus p hp (Circle.exp θ.val, 0)
  rw [physicalAnnulus_eq_torus]
  apply congrArg (physicalTorus p hp)
  refine Prod.ext ?_ ?_
  · change Circle.exp (outsideAngle n (1, θ)) = Circle.exp θ.val
    change Circle.exp (n * (2 * Real.pi) * 1 + θ.val) = Circle.exp θ.val
    rw [mul_one, Circle.exp_add,
      Circle.exp_int_mul_two_pi, one_mul]
  · change Circle.exp (outsideHeight 1) = Circle.exp (0 - 1 / 2)
    rw [show outsideHeight 1 = (0 - 1 / 2) + 2 * Real.pi by norm_num [outsideHeight]; ring,
      Circle.exp_add_two_pi]

private theorem physicalSlice_eq_torus_iff (x : Pants) (t : I) (w v : Circle) :
    physicalSlice p hp t x = physicalTorus p hp (w, v) ↔
      x = outerCuff w ∧ longitudeArc t = v := by
  constructor
  · intro e
    obtain ⟨q, hq, e⟩ := (bar_identify_iff p hp _ _).mp ((physicalBar p hp).injective e)
    have he : (q.1, longitudeArc q.2) = (w, v) := (knotBoundary_closed p hp).injective e
    have ht : q.2 = t := congrArg Prod.snd hq
    exact ⟨(congrArg Prod.fst hq).symm.trans (congrArg outerCuff (congrArg Prod.fst he)),
      ht ▸ congrArg Prod.snd he⟩
  · rintro ⟨rfl, rfl⟩
    exact physicalAnnulus_eq_torus p hp w t

private theorem stripPoint_norm_lt {s : I} (hs : s ≠ 1) (θ : CuffAngle) :
    ‖stripPoint s θ‖ < 2 := by
  have h := norm_add_le (((1 - s.val : ℝ) : ℂ))
    ((stripRadius s : ℂ) * (Circle.exp θ.val : ℂ))
  simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (stripRadius_pos s).le,
    Real.norm_of_nonneg (sub_nonneg.mpr s.property.2)] at h
  have hs' : s.val < 1 := lt_of_le_of_ne s.property.2 (fun e ↦ hs (Subtype.ext e))
  dsimp [stripPoint, stripRadius]
  dsimp [stripRadius] at h
  linarith

private theorem outsideHeight_eq_end (s : I) (t : I) (e : Circle.exp (outsideHeight s) =
    longitudeArc t) : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  rcases eq_or_ne s 1 with rfl | hs
  · right
    have h : Circle.exp (outsideHeight 1) = longitudeArc 0 := by
      change Circle.exp (outsideHeight 1) = Circle.exp (0 - 1 / 2)
      rw [show outsideHeight 1 = (0 - 1 / 2) + 2 * Real.pi by
        norm_num [outsideHeight]; ring, Circle.exp_add_two_pi]
    have ha (v : I) : Complex.arg (longitudeArc v : ℂ) = v.val - 1 / 2 := by
      apply Circle.arg_exp <;> linarith [v.property.1, v.property.2, Real.pi_gt_three]
    exact ⟨rfl, Subtype.ext (by
      linarith [ha t, ha 0, congrArg (fun z : Circle ↦ Complex.arg z.val) (e.symm.trans h)])⟩
  · left
    have hs' : s.val < 1 := lt_of_le_of_ne s.property.2 (fun e ↦ hs (Subtype.ext e))
    have hpos : 0 < 2 * Real.pi - 1 := by linarith [Real.pi_gt_three]
    have h := Circle.exp_injOn_Ico (a := -(1 / 2)) (b := -(1 / 2) + 2 * Real.pi)
      (by linarith) (x₁ := outsideHeight s)
      ⟨by linarith [(outsideHeight_bounds s).1],
        by dsimp [outsideHeight]; linarith [mul_lt_mul_of_pos_left hs' hpos]⟩
      (x₂ := t.val - 1 / 2)
      ⟨by linarith [t.property.1], by linarith [Real.pi_gt_three, t.property.2]⟩ e
    have hz : s.val = 0 := by
      by_contra hs0
      have hmul := mul_pos hpos (lt_of_le_of_ne s.property.1 (Ne.symm hs0))
      dsimp [outsideHeight] at h
      linarith [t.property.2]
    dsimp [outsideHeight] at h
    refine ⟨Subtype.ext hz, Subtype.ext ?_⟩
    rw [hz, mul_zero, add_zero] at h
    change t.val = (1 : ℝ)
    linarith

/-- The two distinct end pants remain disjoint, including their outer cuffs
(X 869–871). -/
theorem endPants_disjoint : Disjoint (range (physicalSlice p hp 0))
    (range (physicalSlice p hp 1)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨x, rfl⟩ ⟨y, he⟩
  have he' := (fromPants_closed p hp).injective ((physicalBar p hp).injective he)
  exact zero_ne_one (congrArg Prod.snd he').symm

/-- The three strips meet only along the two specified transverse edges of the band
on the boundary (X 869–874). -/
theorem physicalEndStrip_eq_outsideStrip_iff (n : ℤ) (t : I) (s u : I) (θ φ : CuffAngle) :
    physicalEndStrip p hp t (s, θ) = outsideStrip p hp n (u, φ) ↔
      s = 1 ∧ θ = φ ∧ ((t = 1 ∧ u = 0) ∨ (t = 0 ∧ u = 1)) := by
  constructor
  · intro e
    have h := (physicalSlice_eq_torus_iff p hp (endStrip (s, θ)) t _ _).mp e
    have hs : s = 1 := by
      by_contra hn
      have hlt := stripPoint_norm_lt hn θ
      change ‖(endStrip (s, θ) : ℂ)‖ < 2 at hlt
      rw [h.1] at hlt
      simp [outerCuff] at hlt
    subst s
    rcases outsideHeight_eq_end u t h.2.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← outsideStrip_start p hp n θ] at e
      exact ⟨rfl, congrArg Prod.snd ((outsideStrip_closed p hp n).injective e),
        Or.inl ⟨rfl, rfl⟩⟩
    · rw [← outsideStrip_end p hp n θ] at e
      exact ⟨rfl, congrArg Prod.snd ((outsideStrip_closed p hp n).injective e),
        Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (outsideStrip_start p hp n θ).symm
    · exact (outsideStrip_end p hp n θ).symm

private abbrev Physical := physicalExterior p hp

private def slicePath {A : Type*} [TopologicalSpace A] (F : C(I × A, Physical p hp)) :
    Path (F.curry 0) (F.curry 1) where
  toFun := F.curry
  continuous_toFun := F.curry.continuous
  source' := rfl
  target' := rfl

private def connectorPaths (n : ℤ) :
    Path ((physicalEndStrip p hp 0).curry 0) ((physicalEndStrip p hp 1).curry 0) :=
  let low := slicePath p hp (physicalEndStrip p hp 0)
  let high := slicePath p hp (physicalEndStrip p hp 1)
  let outside := (slicePath p hp (outsideStrip p hp n)).cast
    (ContinuousMap.ext (outsideStrip_start p hp n · |>.symm))
    (ContinuousMap.ext (outsideStrip_end p hp n · |>.symm))
  (low.trans outside.symm).trans high.symm

/-- The connecting band, parametrized from the low strand meridian to the high
strand meridian across the complementary annulus (X 869–874). -/
def connectingBand (n : ℤ) : C(I × CuffAngle, Physical p hp) :=
  (connectorPaths p hp n).toContinuousMap.uncurry

private theorem connectingBand_pieces (n : ℤ) (t : I) (θ : CuffAngle) :
    (∃ s : I, s.val = 4 * t.val ∧ connectingBand p hp n (t, θ) =
        physicalEndStrip p hp 0 (s, θ)) ∨
    (∃ s : I, s.val = 2 - 4 * t.val ∧ t.val > 1 / 4 ∧ connectingBand p hp n (t, θ) =
        outsideStrip p hp n (s, θ)) ∨
    (∃ s : I, s.val = 2 - 2 * t.val ∧ t.val > 1 / 2 ∧ connectingBand p hp n (t, θ) =
        physicalEndStrip p hp 1 (s, θ)) := by
  have he : connectingBand p hp n (t, θ) = (connectorPaths p hp n t) θ := rfl
  simp only [he, connectorPaths, Path.trans_apply]
  by_cases h : t.val ≤ 1 / 2
  · simp only [dite_eq_left h]
    split_ifs with h₀
    · exact Or.inl ⟨_, by dsimp; ring, rfl⟩
    · exact Or.inr (Or.inl ⟨_, by dsimp [unitInterval.coe_symm_eq]; ring,
        by linarith, rfl⟩)
  · simp only [dite_eq_right h]
    exact Or.inr (Or.inr ⟨_, by dsimp [unitInterval.coe_symm_eq]; ring, lt_of_not_ge h, rfl⟩)

private theorem physicalEndStrip_closed (t : I) :
    IsClosedEmbedding (physicalEndStrip p hp t) :=
  (physicalEndStrip p hp t).continuous.isClosedEmbedding fun _ _ e ↦
    endStrip_closed.injective <| congrArg Prod.fst <|
      (fromPants_closed p hp).injective ((physicalBar p hp).injective e)

/-- The three strips paste to a single embedded band in the drilled source
(X 869–874). -/
theorem connectingBand_closed (n : ℤ) : IsClosedEmbedding (connectingBand p hp n) := by
  refine (connectingBand p hp n).continuous.isClosedEmbedding ?_
  rintro ⟨t, θ⟩ ⟨u, φ⟩ he
  rcases connectingBand_pieces p hp n t θ with ⟨s, hs, e⟩ | ⟨s, hs, ht, e⟩ | ⟨s, hs, ht, e⟩ <;>
    rcases connectingBand_pieces p hp n u φ with ⟨v, hv, f⟩ | ⟨v, hv, hu, f⟩ | ⟨v, hv, hu, f⟩
  all_goals rw [e, f] at he
  · have eq := (physicalEndStrip_closed p hp 0).injective he
    have heθ : θ = φ := congrArg Prod.snd eq
    exact Prod.ext (Subtype.ext (by linarith [congrArg (fun q : I × CuffAngle ↦ q.1.val) eq])) heθ
  · rcases (physicalEndStrip_eq_outsideStrip_iff p hp n 0 s v θ φ).mp he with
      ⟨_, _, ⟨h, _⟩ | ⟨_, rfl⟩⟩
    · exact (zero_ne_one h).elim
    · change (1 : ℝ) = 2 - 4 * u.val at hv
      linarith
  · exact False.elim (Set.disjoint_left.mp (endPants_disjoint p hp)
      ⟨endStrip (s, θ), rfl⟩ ⟨endStrip (v, φ), he.symm⟩)
  · rcases (physicalEndStrip_eq_outsideStrip_iff p hp n 0 v s φ θ).mp he.symm with
      ⟨_, _, ⟨h, _⟩ | ⟨_, rfl⟩⟩
    · exact (zero_ne_one h).elim
    · change (1 : ℝ) = 2 - 4 * t.val at hs
      linarith
  · have eq := (outsideStrip_closed p hp n).injective he
    have heθ : θ = φ := congrArg Prod.snd eq
    exact Prod.ext (Subtype.ext (by linarith [congrArg (fun q : I × CuffAngle ↦ q.1.val) eq])) heθ
  · rcases (physicalEndStrip_eq_outsideStrip_iff p hp n 1 v s φ θ).mp he.symm with
      ⟨rfl, _, _ | ⟨h, _⟩⟩
    · change (1 : ℝ) = 2 - 2 * u.val at hv
      linarith
    · exact (one_ne_zero h).elim
  · exact False.elim (Set.disjoint_left.mp (endPants_disjoint p hp)
      ⟨endStrip (v, φ), rfl⟩ ⟨endStrip (s, θ), he⟩)
  · rcases (physicalEndStrip_eq_outsideStrip_iff p hp n 1 s v θ φ).mp he with
      ⟨rfl, _, _ | ⟨h, _⟩⟩
    · change (1 : ℝ) = 2 - 2 * t.val at hs
      linarith
    · exact (one_ne_zero h).elim
  · have eq := (physicalEndStrip_closed p hp 1).injective he
    have heθ : θ = φ := congrArg Prod.snd eq
    exact Prod.ext (Subtype.ext (by linarith [congrArg (fun q : I × CuffAngle ↦ q.1.val) eq])) heθ

private def evalAt (θ : CuffAngle) : C(C(CuffAngle, Physical p hp), Physical p hp) :=
  ⟨fun f ↦ f θ, continuous_eval_const θ⟩

/-- The lengthwise arc of the band at a given angular coordinate (X 869–874). -/
def connectingArc (n : ℤ) (θ : CuffAngle) :
    Path (physicalEndStrip p hp 0 (0, θ)) (physicalEndStrip p hp 1 (0, θ)) :=
  (connectorPaths p hp n).map (evalAt p hp θ).continuous

theorem connectingArc_apply (n : ℤ) (θ : CuffAngle) (s : I) :
    connectingArc p hp n θ s = connectingBand p hp n (s, θ) := rfl

private def anglePlus (s : I) : CuffAngle :=
  ⟨s.val / 4, by constructor <;> linarith [s.property.1, s.property.2]⟩

private def angleMinus (s : I) : CuffAngle :=
  ⟨-(s.val / 4), by constructor <;> linarith [s.property.1, s.property.2]⟩

private def travelAngle (q : I × I) : ℝ :=
  q.2.val / 4 + (2 * Real.pi - q.2.val / 2) * q.1.val

private def remainingMeridian (t : I) : C(I × I, Physical p hp) :=
  (physicalSlice p hp t).comp <| oneCuffSweep.comp
    ⟨fun q ↦ (Circle.exp (travelAngle q), 1), by dsimp [travelAngle]; fun_prop⟩

private theorem remainingMeridian_start (t s : I) :
    remainingMeridian p hp t (0, s) = physicalEndStrip p hp t (0, anglePlus s) := by
  apply congrArg (physicalSlice p hp t)
  apply Subtype.ext
  rw [endStrip_inner]
  change (oneCuffSweep (Circle.exp (travelAngle (0, s)), 1) : ℂ) = _
  rw [show travelAngle (0, s) = s.val / 4 by simp [travelAngle]]
  exact oneCuffSweep_top _

private theorem remainingMeridian_end (t s : I) :
    remainingMeridian p hp t (1, s) = physicalEndStrip p hp t (0, angleMinus s) := by
  apply congrArg (physicalSlice p hp t)
  apply Subtype.ext
  rw [endStrip_inner]
  change (oneCuffSweep (Circle.exp (travelAngle (1, s)), 1) : ℂ) = _
  rw [show travelAngle (1, s) = -(s.val / 4) + 2 * Real.pi by
    simp only [travelAngle, show ((1 : I) : ℝ) = 1 from rfl, mul_one]; ring,
    Circle.exp_add_two_pi]
  exact oneCuffSweep_top _

private theorem travelAngle_bounds (v : I) :
    travelAngle (v, 1) ∈ Icc (1 / 4 : ℝ) (2 * Real.pi - 1 / 4) := by
  have h : 0 < 2 * Real.pi - 1 / 2 := by linarith [Real.pi_gt_three]
  change 1 / 4 ≤ 1 / 4 + (2 * Real.pi - 1 / 2) * v.val ∧
    1 / 4 + (2 * Real.pi - 1 / 2) * v.val ≤ 2 * Real.pi - 1 / 4
  exact ⟨le_add_of_nonneg_right (mul_nonneg h.le v.property.1),
    by linarith [mul_le_mul_of_nonneg_left v.property.2 h.le]⟩

/-- The part of either strand meridian outside the band is an embedded long arc
(X 873–875). -/
theorem remainingMeridian_closed (t : I) :
    IsClosedEmbedding (fun v : I ↦ remainingMeridian p hp t (v, 1)) := by
  refine ((remainingMeridian p hp t).continuous.comp
    (continuous_id.prodMk continuous_const)).isClosedEmbedding ?_
  intro u v he
  have he' := congrArg Prod.fst <| (fromPants_closed p hp).injective <|
    (physicalBar p hp).injective he
  have hw := congrArg (fun z : Pants ↦ z.val) he'
  change (oneCuffSweep (Circle.exp (travelAngle (u, 1)), 1) : ℂ) =
    (oneCuffSweep (Circle.exp (travelAngle (v, 1)), 1) : ℂ) at hw
  rw [oneCuffSweep_top, oneCuffSweep_top] at hw
  have eq := Circle.exp_injOn_Icc (by linarith :
    2 * Real.pi - 1 / 4 - 1 / 4 < 2 * Real.pi)
    (travelAngle_bounds u) (travelAngle_bounds v)
    (Subtype.ext ((div_left_inj₀ (by norm_num : (4 : ℂ) ≠ 0)).mp (add_left_cancel hw)))
  change 1 / 4 + (2 * Real.pi - 1 / 2) * u.val =
    1 / 4 + (2 * Real.pi - 1 / 2) * v.val at eq
  exact Subtype.ext <| mul_left_cancel₀ (by linarith [Real.pi_gt_three]) (add_left_cancel eq)

private theorem longAngle_eq_short (θ : CuffAngle) (v : I)
    (he : Circle.exp θ.val = Circle.exp (travelAngle (v, 1))) :
    (θ = anglePlus 1 ∧ v = 0) ∨ (θ = angleMinus 1 ∧ v = 1) := by
  have bounds := travelAngle_bounds v
  change 1 / 4 ≤ travelAngle (v, 1) ∧ travelAngle (v, 1) ≤ 2 * Real.pi - 1 / 4 at bounds
  have hv : travelAngle (v, 1) ∈ Ico (0 : ℝ) (2 * Real.pi) :=
    ⟨by linarith [bounds.1], by linarith [bounds.2]⟩
  have hwidth : (2 * Real.pi) - 0 ≤ 2 * Real.pi := by rw [sub_zero]
  have htravel : travelAngle (v, 1) = 1 / 4 + (2 * Real.pi - 1 / 2) * v.val := rfl
  have hpos : 0 < 2 * Real.pi - 1 / 2 := by linarith [Real.pi_gt_three]
  rcases le_or_gt 0 θ.val with hp | hm
  · have eq := Circle.exp_injOn_Ico hwidth
      ⟨hp, by linarith [θ.property.2, Real.pi_gt_three]⟩ hv he
    have ha : θ.val = 1 / 4 := by linarith [bounds.1, θ.property.2]
    have hz : (2 * Real.pi - 1 / 2) * v.val = 0 := by linarith
    exact Or.inl ⟨Subtype.ext ha, Subtype.ext ((mul_eq_zero.mp hz).resolve_left hpos.ne')⟩
  · have eq := Circle.exp_injOn_Ico hwidth (x₁ := θ.val + 2 * Real.pi)
      ⟨by linarith [θ.property.1, Real.pi_gt_three], by linarith⟩ hv
      ((Circle.exp_add_two_pi θ.val).trans he)
    have ha : θ.val = -(1 / 4) := by linarith [bounds.2, θ.property.1]
    have hz : (2 * Real.pi - 1 / 2) * v.val = (2 * Real.pi - 1 / 2) * 1 := by linarith
    exact Or.inr ⟨Subtype.ext ha, Subtype.ext (mul_left_cancel₀ hpos.ne' hz)⟩

/-- A long meridian arc meets its end strip only at the two endpoints of the
attaching edge (X 873–875). -/
theorem endStrip_eq_remainingMeridian_iff (t u v : I) (θ : CuffAngle) :
    physicalEndStrip p hp t (u, θ) = remainingMeridian p hp t (v, 1) ↔
      u = 0 ∧ ((θ = anglePlus 1 ∧ v = 0) ∨ (θ = angleMinus 1 ∧ v = 1)) := by
  constructor
  · intro he
    have he' := congrArg Prod.fst <| (fromPants_closed p hp).injective <|
      (physicalBar p hp).injective he
    have hw := congrArg (fun z : Pants ↦ z.val) he'
    change stripPoint u θ =
      (oneCuffSweep (Circle.exp (travelAngle (v, 1)), 1) : ℂ) at hw
    rw [oneCuffSweep_top] at hw
    have hn : ‖stripPoint u θ - 1‖ = 1 / 4 := by rw [hw, add_sub_cancel_left]; simp
    have h := norm_sub_norm_le ((stripRadius u : ℂ) * (Circle.exp θ.val : ℂ)) (u.val : ℂ)
    have heq : (stripRadius u : ℂ) * (Circle.exp θ.val : ℂ) - (u.val : ℂ) =
        stripPoint u θ - 1 := by
      simp only [stripPoint, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [heq, hn, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (stripRadius_pos u).le, Real.norm_of_nonneg u.property.1] at h
    have hu : u = 0 := Subtype.ext <| by
      change u.val = (0 : ℝ)
      dsimp [stripRadius] at h
      exact le_antisymm (by linarith) u.property.1
    subst u
    change (endStrip (0, θ) : ℂ) = _ at hw
    rw [endStrip_inner] at hw
    exact ⟨rfl, longAngle_eq_short θ v
      (Subtype.ext ((div_left_inj₀ (by norm_num : (4 : ℂ) ≠ 0)).mp (add_left_cancel hw)))⟩
  · rintro ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (remainingMeridian_start p hp t 1).symm
    · exact (remainingMeridian_end p hp t 1).symm

/-- The ends of the connecting band are its only intersections with the two
long meridian arcs. The two possible angles label the transverse endpoints
(X 873–875). -/
theorem connectingBand_eq_remainingMeridian_iff (n : ℤ) (t : Bool) (s v : I) (θ : CuffAngle) :
    connectingBand p hp n (s, θ) = remainingMeridian p hp (if t then 1 else 0) (v, 1) ↔
      s = (if t then 1 else 0) ∧ ((θ = anglePlus 1 ∧ v = 0) ∨ (θ = angleMinus 1 ∧ v = 1)) := by
  constructor
  · intro he
    let h := if t then (1 : I) else 0
    have hr : remainingMeridian p hp h (v, 1) ∈ range (physicalSlice p hp h) :=
      ⟨_, rfl⟩
    rcases connectingBand_pieces p hp n s θ with ⟨u, hu, e⟩ | ⟨u, hu, _, e⟩ | ⟨u, hu, _, e⟩
    · rw [e] at he
      cases t
      · obtain ⟨rfl, hv⟩ := (endStrip_eq_remainingMeridian_iff p hp 0 u v θ).mp he
        exact ⟨Subtype.ext (by change s.val = 0; change 0 = 4 * s.val at hu; linarith), hv⟩
      · exact False.elim (Set.disjoint_left.mp (endPants_disjoint p hp)
          ⟨endStrip (u, θ), rfl⟩ (he.symm ▸ hr))
    · rw [e] at he
      let x := oneCuffSweep (Circle.exp (travelAngle (v, 1)), 1)
      have htor := (physicalSlice_eq_torus_iff p hp x h _ _).mp he.symm
      have eq := congrArg (fun z : Pants ↦ z.val) htor.1
      change (oneCuffSweep (Circle.exp (travelAngle (v, 1)), 1) : ℂ) = _ at eq
      rw [oneCuffSweep_top] at eq
      have hn := norm_add_le (1 : ℂ) ((Circle.exp (travelAngle (v, 1)) : ℂ) / 4)
      rw [eq] at hn
      norm_num [outerCuff] at hn
    · rw [e] at he
      cases t
      · exact False.elim (Set.disjoint_left.mp (endPants_disjoint p hp)
          (he ▸ hr) ⟨endStrip (u, θ), rfl⟩)
      · obtain ⟨rfl, hv⟩ := (endStrip_eq_remainingMeridian_iff p hp 1 u v θ).mp he
        exact ⟨Subtype.ext (by change s.val = 1; change 0 = 2 - 2 * s.val at hu; linarith), hv⟩
  · intro he
    obtain ⟨rfl, hc⟩ := he
    have hb : connectingBand p hp n ((if t then 1 else 0), θ) =
        physicalEndStrip p hp (if t then 1 else 0) (0, θ) := by
      cases t
      · exact (connectingArc p hp n θ).source
      · exact (connectingArc p hp n θ).target
    exact hb.trans ((endStrip_eq_remainingMeridian_iff p hp _ 0 v θ).mpr ⟨rfl, hc⟩)

private def bandSide (n : ℤ) (angle : I → CuffAngle) (hc : Continuous angle) :
    C(I × I, Physical p hp) :=
  (connectingBand p hp n).comp ⟨_, continuous_fst.prodMk (hc.comp continuous_snd)⟩

private theorem bandSide_start (n : ℤ) (angle : I → CuffAngle) (hc : Continuous angle) :
    (bandSide p hp n angle hc).curry 0 = fun (s : I) ↦ physicalEndStrip p hp 0 (0, angle s) := by
  funext s
  exact (connectingArc p hp n (angle s)).source

private theorem bandSide_end (n : ℤ) (angle : I → CuffAngle) (hc : Continuous angle) :
    (bandSide p hp n angle hc).curry 1 = fun (s : I) ↦ physicalEndStrip p hp 1 (0, angle s) := by
  funext s
  exact (connectingArc p hp n (angle s)).target

private def cuffPaths (n : ℤ) :
    Path ((remainingMeridian p hp 0).curry 0) ((remainingMeridian p hp 0).curry 0) :=
  let low := slicePath p hp (remainingMeridian p hp 0)
  let high := slicePath p hp (remainingMeridian p hp 1)
  let minus := bandSide p hp n angleMinus ((by fun_prop : Continuous fun s : I ↦
    -(s.val / 4)).subtype_mk _)
  let plus := bandSide p hp n anglePlus ((by fun_prop : Continuous fun s : I ↦
    s.val / 4).subtype_mk _)
  let lower := (slicePath p hp minus).cast
    (ContinuousMap.ext (fun s ↦ (remainingMeridian_end p hp 0 s).trans
      (congrFun (bandSide_start p hp n angleMinus _) s).symm))
    (ContinuousMap.ext (fun s ↦ (remainingMeridian_end p hp 1 s).trans
      (congrFun (bandSide_end p hp n angleMinus _) s).symm))
  let upper := (slicePath p hp plus).cast
    (ContinuousMap.ext (fun s ↦ (remainingMeridian_start p hp 0 s).trans
      (congrFun (bandSide_start p hp n anglePlus _) s).symm))
    (ContinuousMap.ext (fun s ↦ (remainingMeridian_start p hp 1 s).trans
      (congrFun (bandSide_end p hp n anglePlus _) s).symm))
  ((low.trans lower).trans high.symm).trans upper.symm

/-- The perimeter loop at each band width (X 873–879). At positive width it
follows the remaining low meridian, the lower edge of the band, the reversed
remaining high meridian and the reversed upper edge of the band. -/
def externalPerimeter (n : ℤ) (s : I) :
    Path (remainingMeridian p hp 0 (0, s)) (remainingMeridian p hp 0 (0, s)) :=
  (cuffPaths p hp n).map (continuous_eval_const s)

private def perimeterTrack : Path (remainingMeridian p hp 0 (0, 0))
    (remainingMeridian p hp 0 (0, 1)) where
  toFun := (remainingMeridian p hp 0).curry 0
  continuous_toFun := ((remainingMeridian p hp 0).curry 0).continuous
  source' := rfl
  target' := rfl

/-- Shrinking the band transports the class of its perimeter along the moving
low-meridian basepoint (X 873–879). -/
theorem perimeter_shrink (n : ℤ) :
    PathGroup.conjPath (perimeterTrack p hp) (pathClass (externalPerimeter p hp n 1)) =
      pathClass (externalPerimeter p hp n 0) := by
  apply conjPath_eq_of_homotopic
  exact homotopic_of_square (cuffPaths p hp n).toContinuousMap.uncurry
    (externalPerimeter p hp n 0) (perimeterTrack p hp) (perimeterTrack p hp)
    (externalPerimeter p hp n 1)
    (fun _ ↦ rfl) (fun s ↦ congrArg (fun f : C(I, Physical p hp) ↦ f s)
      (cuffPaths p hp n).target.symm)
    (fun s ↦ congrArg (fun f : C(I, Physical p hp) ↦ f s) (cuffPaths p hp n).source.symm)
    (fun _ ↦ rfl)

private def centerAngle : CuffAngle := ⟨0, by norm_num⟩

private theorem center_inner (t : I) :
    remainingMeridian p hp t (0, 0) = physicalEndStrip p hp t (0, centerAngle) :=
  (remainingMeridian_start p hp t 0).trans <| congrArg
    (fun θ ↦ physicalEndStrip p hp t (0, θ)) (Subtype.ext (by norm_num [anglePlus, centerAngle]))

private theorem center_outer (t : I) :
    physicalEndStrip p hp t (1, centerAngle) = endBase p hp t := by
  rw [physicalEndStrip, ContinuousMap.comp_apply, endStrip_outer]
  exact congrArg (fun w ↦ physicalSlice p hp t (outerCuff w)) Circle.exp_zero

private def radialIn (t : I) :
    Path (endBase p hp t) (remainingMeridian p hp t (0, 0)) where
  toFun u := physicalEndStrip p hp t (unitInterval.symm u, centerAngle)
  continuous_toFun := (physicalEndStrip p hp t).continuous.comp
    (unitInterval.continuous_symm.prodMk continuous_const)
  source' := (congrArg (fun v ↦ physicalEndStrip p hp t (v, centerAngle))
    unitInterval.symm_zero).trans (center_outer p hp t)
  target' := (congrArg (fun v ↦ physicalEndStrip p hp t (v, centerAngle))
    unitInterval.symm_one).trans (center_inner p hp t).symm

private theorem center_base (t : I) :
    remainingMeridian p hp t (0, 0) = physicalSlice p hp t (oneCuffSweep (1, 1)) := by
  change physicalSlice p hp t (oneCuffSweep (Circle.exp (travelAngle (0, 0)), 1)) = _
  rw [show travelAngle (0, 0) = 0 by simp [travelAngle], Circle.exp_zero]

private def centerMeridian (t : I) : Path (remainingMeridian p hp t (0, 0))
    (remainingMeridian p hp t (0, 0)) :=
  (oneCuffLoop.map (physicalSlice p hp t).continuous).cast
    (center_base p hp t) (center_base p hp t)

private def access (t : I) : Path (endBase p hp t) (remainingMeridian p hp t (0, 0)) :=
  (oneCuffAccess.map (physicalSlice p hp t).continuous).cast rfl (center_base p hp t)

private def reparamRadius (s : I) : I :=
  ⟨4 * s.val / (1 + 3 * s.val), ⟨div_nonneg (by linarith [s.property.1])
    (by linarith [s.property.1]), (div_le_one (by linarith [s.property.1])).mpr
    (by linarith [s.property.2])⟩⟩

private theorem access_homotopic (t : I) : (radialIn p hp t).Homotopic (access p hp t) := by
  have hc : Continuous reparamRadius := by
    have hv : Continuous (fun s : I ↦ (s.val : ℝ)) := continuous_subtypeVal
    have h₁ : Continuous (fun s : I ↦ 4 * s.val) := continuous_const.mul hv
    have h₂ : Continuous (fun s : I ↦ 1 + 3 * s.val) :=
      continuous_const.add (continuous_const.mul hv)
    exact (h₁.div h₂ (fun s ↦ ne_of_gt (show 0 < 1 + 3 * s.val by
      linarith [s.property.1]))).subtype_mk _
  have hh := Path.Homotopy.reparam (radialIn p hp t) reparamRadius hc
    (Subtype.ext (by norm_num [reparamRadius])) (Subtype.ext (by norm_num [reparamRadius]))
  refine ⟨hh.cast rfl ?_⟩
  apply Path.ext
  funext s
  change physicalSlice p hp t (endStrip (unitInterval.symm (reparamRadius s), centerAngle)) =
    physicalSlice p hp t (oneCuffAccess s)
  apply congrArg (physicalSlice p hp t)
  apply Subtype.ext
  rw [oneCuffAccess_apply]
  change stripPoint (unitInterval.symm (reparamRadius s)) centerAngle = _
  simp only [stripPoint, stripRadius, centerAngle, Circle.exp_zero, Circle.coe_one, mul_one,
    unitInterval.coe_symm_eq, reparamRadius]
  push_cast
  have hn : 0 < 1 + 3 * s.val := by linarith [s.property.1]
  have hn' : (1 + 3 * (s.val : ℂ)) ≠ 0 := by exact_mod_cast hn.ne'
  have hden : (1 + (s.val : ℂ) * 3) ≠ 0 := by rwa [mul_comm (s.val : ℂ) 3]
  field_simp [hn', hden]
  ring

private theorem centerMeridian_word (t : I) :
    PathGroup.conjPath (radialIn p hp t) (pathClass (centerMeridian p hp t)) =
      endWord p hp t innerMeridianOne := by
  rw [PathGroup.conjPath_pathClass]
  refine (pathClass_eq (((access_homotopic p hp t).hcomp
    (.refl (centerMeridian p hp t))).hcomp (access_homotopic p hp t).symm₂)).trans ?_
  have he := (endWord_self_circles p hp t).1
  rw [PathGroup.conjPath_pathClass] at he
  rw [he]
  apply congrArg pathClass
  apply Path.ext
  funext s
  simp only [Path.trans_apply]
  split_ifs <;> rfl

private def centerConnector (n : ℤ) : Path (remainingMeridian p hp 0 (0, 0))
    (remainingMeridian p hp 1 (0, 0)) :=
  (((radialIn p hp 0).symm).trans (outsidePath p hp n).symm).trans (radialIn p hp 1)

private theorem connectingBand_center (n : ℤ) (s : I) :
    connectingBand p hp n (s, centerAngle) = centerConnector p hp n s := by
  change (connectorPaths p hp n s) centerAngle = _
  simp only [connectorPaths, centerConnector, Path.trans_apply]
  split_ifs
  · change physicalEndStrip p hp 0 (_, centerAngle) =
      physicalEndStrip p hp 0 (unitInterval.symm (unitInterval.symm _), centerAngle)
    rw [unitInterval.symm_symm]
  · exact outsideStrip_center p hp n _
  · rfl

private theorem externalPerimeter_zero (n : ℤ) :
    externalPerimeter p hp n 0 =
      (((centerMeridian p hp 0).trans (centerConnector p hp n)).trans
        (centerMeridian p hp 1).symm).trans (centerConnector p hp n).symm := by
  apply Path.ext
  funext s
  change (cuffPaths p hp n s) (0 : I) = _
  simp only [cuffPaths, Path.trans_apply]
  have hmer (t v : I) : remainingMeridian p hp t (v, 0) = centerMeridian p hp t v := by
    change physicalSlice p hp t (oneCuffSweep (Circle.exp (travelAngle (v, 0)), 1)) =
      physicalSlice p hp t (oneCuffSweep (Circle.expLoop v, 1))
    rw [Circle.expLoop_apply, show travelAngle (v, 0) = 2 * Real.pi * v.val by simp [travelAngle]]
  split_ifs
  · exact hmer _ _
  · change connectingBand p hp n (_, angleMinus 0) = _
    rw [show angleMinus 0 = centerAngle by apply Subtype.ext; norm_num [angleMinus, centerAngle]]
    exact connectingBand_center p hp n _
  · exact hmer _ _
  · change connectingBand p hp n (_, anglePlus 0) = _
    rw [show anglePlus 0 = centerAngle by apply Subtype.ext; norm_num [anglePlus, centerAngle]]
    exact connectingBand_center p hp n _

private theorem pathClass_perimeter {X : Type*} [TopologicalSpace X] {x y : X}
    (a : Path x x) (b : Path y y) (γ : Path x y) :
    pathClass (((a.trans γ).trans b.symm).trans γ.symm) =
      pathClass a * PathGroup.conjPath γ (pathClass b)⁻¹ := by
  rw [← pathClass_symm, PathGroup.conjPath_pathClass, ← pathClass_trans]
  exact pathClass_eq (((Path.Homotopic.trans_assoc a γ b.symm).hcomp
    (.refl γ.symm)).trans (Path.Homotopic.trans_assoc a (γ.trans b.symm) γ.symm))

/-- A tail from the common low outer-cuff basepoint to the start of the physical
external perimeter, following the band width along the low strand (X 873–879). -/
def externalPerimeterTail : Path (endBase p hp 0) (remainingMeridian p hp 0 (0, 1)) :=
  (radialIn p hp 0).trans (perimeterTrack p hp)

/-- The oriented perimeter of the physical band with the two remaining meridian
arcs reads the external return at the common low outer-cuff basepoint (X 873–879). -/
theorem externalPerimeter_return :
    PathGroup.conjPath (externalPerimeterTail p hp)
        (pathClass (externalPerimeter p hp longitudeWinding 1)) =
      externalReturn p hp innerMeridianOne := by
  rw [externalPerimeterTail, PathGroup.conjPath_trans, perimeter_shrink,
    externalPerimeter_zero, pathClass_perimeter, map_mul, centerMeridian_word]
  simp only [centerConnector, PathGroup.conjPath_trans, PathGroup.conjPath_symm,
    MulEquiv.apply_symm_apply, map_inv, centerMeridian_word, externalReturn]

open scoped commutatorElement in
/-- The physical external perimeter reads the specified commutator with the inverse
preferred longitude at the same basepoint (X 873–879, 960–961). -/
theorem externalPerimeter_commutator :
    PathGroup.conjPath (externalPerimeterTail p hp)
        (pathClass (externalPerimeter p hp longitudeWinding 1)) =
      ⁅endWord p hp 0 innerMeridianOne,
        (pathClass (peripheralLoop p hp (closingLoop longitudeWinding)))⁻¹⁆ :=
  (externalPerimeter_return p hp).trans <| externalReturn_eq p hp _ _
    (closingLoop_degrees _).1 (closingLoop_degrees _).2

open scoped commutatorElement in
/-- A comparison that carries the based marked cuff to this physical perimeter
forces the same commutator in the selected detector's own bar group (X 876–883).
The hypotheses specify the based cuff comparison and the self and longitude
calibrations in that factor. -/
theorem placed_externalCuff_eq {p p₂ : ℕ} {hp : Odd p} (S : KnotBarSphere p p₂)
    (f : C(physicalExterior p hp, (S.placedBar 0).marked.space.carrier))
    (tail : Path (S.placedBar 0).marked.space.basepoint (f (endBase p hp 0)))
    (h : let δ := tail.trans ((externalPerimeterTail p hp).map f.continuous)
      let cuff := (externalPerimeter p hp longitudeWinding 1).map f.continuous
      ((S.placedBar 0).marked.space.basedCuff 2).Homotopic ((δ.trans cuff).trans δ.symm))
    (ha : placedReading S f tail (endWord p hp 0 innerMeridianOne) = S.bars.selfA 0)
    (hl : placedReading S f tail (pathClass (peripheralLoop p hp (closingLoop longitudeWinding))) =
      S.bars.long 0) :
    S.bars.ext 0 = ⁅S.bars.selfA 0, (S.bars.long 0)⁻¹⁆ := by
  let B := (S.placedBar 0).marked
  calc
    _ = B.groupEquiv (pathClass (B.space.basedCuff 2)) := B.external_eq.symm
    _ = B.groupEquiv (PathGroup.conjPath
        (tail.trans ((externalPerimeterTail p hp).map f.continuous))
        (pathClass ((externalPerimeter p hp longitudeWinding 1).map f.continuous))) := by
      rw [PathGroup.conjPath_pathClass, pathClass_eq h]
    _ = placedReading S f tail (externalReturn p hp innerMeridianOne) := by
      rw [PathGroup.conjPath_trans, ← PathGroup.map_pathClass, ← PathGroup.map_conjPath,
        externalPerimeter_return]
      rfl
    _ = _ := placed_externalReturn S f tail ha hl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.DrilledTube
