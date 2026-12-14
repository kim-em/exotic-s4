module

public import ExoticS4.Lib.Movie.FoamCupModel
public import ExoticS4.Lib.Movie.MorseModelEndpoints
public import ExoticS4.Lib.Movie.SphericalEvaluation
public import ExoticS4.Lib.Movie.TraceAssembly
public import ExoticS4.Lib.Movie.MovingTraceRecut

/-! # Exchange of two separated births

The two labelled cups have disjoint projected supports. Their birth heights
cross transversely while the upper product collars retain the same circles
and ordered normal equations (F l.587–605, 1272–1283).
-/

public noncomputable section

namespace ExoticS4.Movie.DisjointBirthExchange

open CategoryTheory Set Filter Function Gl2.Tangle Gl2.Blanchet
open scoped ContDiff Manifold Topology

/-- The first factor lies in the left half-plane and the second in the right
half-plane throughout the exchange (F l.599–601). -/
def centre (right : Bool) : DiskPlane :=
  EuclideanSpace.single 0 (if right then 2 else -2)

/-- The starting times of two short cups vary in opposite directions
(F l.599–601). -/
def start (s : ℝ) (right : Bool) : ℝ :=
  1 / 2 + (if right then -s else s) / 4

/-- Convert the movie height to the squared source radius in the cup model
(F l.587–598, 1272–1279). -/
def squaredSourceRadius (s : ℝ) (right : Bool) (t : ℝ) : ℝ :=
  (32 * (t - start s right) - 1) / 3

/-- Squared spatial radius of the collared cup at the actual height
(F l.587–598, 1272–1279). -/
def squaredRadius (s : ℝ) (right : Bool) (t : ℝ) : ℝ :=
  let q := squaredSourceRadius s right t
  q / FoamCupModel.radialDenominator q

local notation "V" => (DiskPlane × ℝ)
local notation "W" => SlabSpace V

/-- The first normal increases with height at the birth. The second normal
is the depth. The whole defining equation is retained at the regular ends
(F l.596–598, 1276–1279). -/
def cup (s : ℝ) (right : Bool) : SurfaceData W :=
  ⟨{w | squaredRadius s right w.1 = ‖w.2.1 - centre right‖ ^ 2 ∧ w.2.2 = 0},
    fun w => WithLp.toLp 2 ![squaredRadius s right w.1 - ‖w.2.1 - centre right‖ ^ 2, w.2.2]⟩

/-- The singular height of the labelled birth (F l.587–601). -/
def birthHeight (s : ℝ) (right : Bool) : ℝ := start s right + 1 / 32

/-- The two event heights coincide transversely at parameter zero. Their
difference gives the two orderings without changing the factor labels
(F l.599–601). -/
theorem birthHeight_difference (s : ℝ) :
    birthHeight s false - birthHeight s true = s / 2 := by
  simp only [birthHeight, start, Bool.false_eq_true, ite_false, ite_true]
  ring

private theorem denominator_pos (q : ℝ) : 0 < FoamCupModel.radialDenominator q :=
  zero_lt_one.trans_le (FoamCupModel.one_le_radialDenominator q)

private theorem cup_radius_bound (s : ℝ) (right : Bool) (t : ℝ) :
    squaredRadius s right t ≤ 1 / 2 := by
  let q := squaredSourceRadius s right t
  change q / FoamCupModel.radialDenominator q ≤ 1 / 2
  by_cases hq : q ≤ 1 / 2
  · apply (div_le_iff₀ (denominator_pos q)).mpr
    linarith [FoamCupModel.one_le_radialDenominator q]
  · rw [FoamCupModel.radialDenominator_outer (le_of_not_ge hq)]
    apply (div_le_iff₀ (by linarith : 0 < 4 * q)).mpr
    linarith

private def halfPlane (right : Bool) : Set W :=
  if right then {w | 0 < w.2.1 0} else {w | w.2.1 0 < 0}

private theorem isOpen_halfPlane (right : Bool) : IsOpen (halfPlane right) := by
  cases right
  · exact isOpen_lt ((EuclideanSpace.proj 0).continuous.comp continuous_snd.fst) continuous_const
  · exact isOpen_lt continuous_const ((EuclideanSpace.proj 0).continuous.comp continuous_snd.fst)

private theorem mem_halfPlane {s : ℝ} (right : Bool) {w : W} (hw : w ∈ (cup s right).carrier) :
    w ∈ halfPlane right := by
  have h := hw.1.symm.trans_le (cup_radius_bound s right w.1)
  have hn : ‖w.2.1 - centre right‖ < 1 := by
    nlinarith [norm_nonneg (w.2.1 - centre right)]
  have hcoord : |w.2.1 0 - centre right 0| < 1 :=
    (PiLp.norm_apply_le (w.2.1 - centre right) 0).trans_lt hn
  obtain ⟨hl, hr⟩ := abs_lt.mp hcoord
  cases right <;> simp [centre, EuclideanSpace.single, halfPlane] at * <;> linarith

/-- The projected cups lie in disjoint half-planes, including during the
transverse coincidence of their two birth heights (F l.599–601). -/
theorem projected_separated (s : ℝ) {x y : W} (hx : x ∈ (cup s false).carrier)
    (hy : y ∈ (cup s true).carrier) : x.2.1 0 < 0 ∧ 0 < y.2.1 0 :=
  ⟨mem_halfPlane false hx, mem_halfPlane true hy⟩

/-- Below the birth the actual slice is empty (F l.587–598, 1272–1279). -/
theorem cup_empty_below (s : ℝ) (right : Bool) {t : ℝ} (ht : t < birthHeight s right) :
    (sectionAt (cup s right) t).carrier = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hq : squaredSourceRadius s right t < 0 := by
    unfold squaredSourceRadius birthHeight at *
    linarith
  have hr : squaredRadius s right t < 0 := div_neg_of_neg_of_pos hq (denominator_pos _)
  exact (not_lt_of_ge (sq_nonneg ‖z.1 - centre right‖)) (hz.1 ▸ hr)

/-- The fixed outgoing circle and its full ordered defining map in the
specified half-plane (F l.587–598, 1276–1279). -/
def circleProfile (right : Bool) : SurfaceData V :=
  ⟨{z | 1 / 4 = ‖z.1 - centre right‖ ^ 2 ∧ z.2 = 0},
    fun z => WithLp.toLp 2 ![1 / 4 - ‖z.1 - centre right‖ ^ 2, z.2]⟩

/-- On the upper collar the entire defining equation is constant in height,
independently of the position of the birth (F l.587–598, 692–700). -/
theorem cup_product_above (s : ℝ) (right : Bool) {t : ℝ}
    (ht : start s right + 1 / 8 ≤ t) :
    sectionAt (cup s right) t = circleProfile right := by
  have hq : 1 / 2 ≤ squaredSourceRadius s right t := by
    unfold squaredSourceRadius
    linarith
  have hr : squaredRadius s right t = 1 / 4 := by
    change squaredSourceRadius s right t /
      FoamCupModel.radialDenominator (squaredSourceRadius s right t) = _
    rw [FoamCupModel.radialDenominator_outer hq]
    field_simp [ne_of_gt (by linarith : 0 < squaredSourceRadius s right t)]
  simp only [sectionAt, cup, circleProfile, hr, preimage_ofPred_eq]

/-- At the birth the first defining coordinate is exactly the shifted
positive Morse equation, up to a positive height scaling. The second
coordinate remains the original depth (F l.1272–1279). -/
theorem cup_normal_near_birth (s : ℝ) (right : Bool) (w : W)
    (hw : squaredSourceRadius s right w.1 ≤ 1 / 4) :
    (cup s right).f w = WithLp.toLp 2
      ![(32 / 3) * (w.1 - birthHeight s right) - ‖w.2.1 - centre right‖ ^ 2, w.2.2] := by
  have he : FoamCupModel.radialDenominator (squaredSourceRadius s right w.1) = 1 := by
    have hq : 4 * squaredSourceRadius s right w.1 - 1 ≤ 0 := by linarith
    simp [FoamCupModel.radialDenominator, Real.smoothTransition.zero_of_nonpos hq]
  have hr : squaredRadius s right w.1 = (32 / 3) * (w.1 - birthHeight s right) := by
    change squaredSourceRadius s right w.1 /
      FoamCupModel.radialDenominator (squaredSourceRadius s right w.1) = _
    rw [he, div_one]
    unfold squaredSourceRadius birthHeight
    ring
  simp only [cup, hr]


/-- The parametrized continuation of the cup, using the same radial
rescaling as the collared foam cup (F l.587–598, 1272–1279). -/
def parametrization (s : ℝ) (right : Bool) (x : DiskPlane) : W :=
  let p := FoamCupModel.parametrization x
  (start s right + p.2 / 8, centre right + p.1, 0)

/-- Each continued sheet is smoothly embedded, including the central
critical point and the fixed upper collar (F l.587–601). -/
theorem isSmoothEmbedding_parametrization (s : ℝ) (right : Bool) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, DiskPlane) 𝓘(ℝ, W) ∞ (parametrization s right) := by
  let F := FoamCupModel.parametrization
  let G (w : W) := (w.2.1 - centre right, 8 * (w.1 - start s right))
  have hG : ContDiff ℝ ∞ G := by
    unfold G
    fun_prop
  have hF : ContDiff ℝ ∞ (parametrization s right) :=
    (contDiff_const.add (FoamCupModel.contDiff_parametrization.snd.div_const 8)).prodMk
      ((contDiff_const.add FoamCupModel.contDiff_parametrization.fst).prodMk contDiff_const)
  have hInv : LeftInverse G (fun x =>
      (start s right + x.2 / 8, centre right + x.1, 0) : DiskPlane × ℝ → W) := by
    intro x
    exact Prod.ext (add_sub_cancel_left _ _) (by dsimp [G]; ring)
  exact hF.contMDiff.isSmoothEmbedding_of_leftInverse (by simp)
    ((FoamCupModel.contDiff_retract.comp hG).of_le (by simp)).contMDiff
    (fun x => (congrArg FoamCupModel.retract (hInv (F x))).trans
      (FoamCupModel.leftInverse_retract x))

private theorem parametrization_radius (s : ℝ) (right : Bool) (x : DiskPlane) :
    squaredSourceRadius s right (parametrization s right x).1 = ‖x‖ ^ 2 := by
  unfold squaredSourceRadius parametrization FoamCupModel.parametrization
  dsimp only
  ring

private theorem radialScale_sq (q : ℝ) :
    FoamCupModel.radialScale q ^ 2 = (FoamCupModel.radialDenominator q)⁻¹ := by
  rw [FoamCupModel.radialScale, inv_pow, Real.sq_sqrt (denominator_pos q).le]

/-- The continued ordered equations are exactly the embedded parametrized
cup, at all heights including the product collar (F l.587–598, 1272–1279). -/
theorem cup_carrier (s : ℝ) (right : Bool) :
    (cup s right).carrier = range (parametrization s right) := by
  ext w
  constructor
  · intro hw
    let q := squaredSourceRadius s right w.1
    let x := Real.sqrt (FoamCupModel.radialDenominator q) • (w.2.1 - centre right)
    have hq : q / FoamCupModel.radialDenominator q = ‖w.2.1 - centre right‖ ^ 2 := hw.1
    have hx : ‖x‖ ^ 2 = q := by
      rw [show x = _ from rfl, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, Real.sq_sqrt (denominator_pos q).le, ← hq]
      field_simp [(denominator_pos q).ne']
    refine ⟨x, Prod.ext ?_ (Prod.ext ?_ hw.2.symm)⟩
    · change start s right + (1 + 3 * ‖x‖ ^ 2) / 4 / 8 = w.1
      rw [hx]
      unfold q squaredSourceRadius
      ring
    · change centre right + FoamCupModel.radialScale (‖x‖ ^ 2) • x = w.2.1
      rw [hx, show x = _ from rfl, FoamCupModel.radialScale, smul_smul,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (denominator_pos q)).ne', one_smul,
        add_sub_cancel]
  · rintro ⟨x, rfl⟩
    refine ⟨?_, rfl⟩
    change squaredRadius s right (parametrization s right x).1 =
      ‖centre right + FoamCupModel.radialScale (‖x‖ ^ 2) • x - centre right‖ ^ 2
    unfold squaredRadius
    rw [parametrization_radius, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (FoamCupModel.radialScale_pos _).le, mul_pow, radialScale_sq,
      div_eq_mul_inv, mul_comm]


/-- At any fixed height the labelled projected points of the two cups are
injectively parametrized. In particular no crossing enters the exchange
(F l.582–601). -/
theorem projected_at_height_injective (s : ℝ) {l r : Bool} {x y : DiskPlane}
    (ht : (parametrization s l x).1 = (parametrization s r y).1)
    (hp : (parametrization s l x).2.1 = (parametrization s r y).2.1) :
    l = r ∧ x = y := by
  have h := fun b z => (Set.ext_iff.mp (cup_carrier s b) (parametrization s b z)).mpr
    (mem_range_self z)
  have hb : l = r := by
    cases l <;> cases r
    · rfl
    · have hsep := projected_separated s (h false x) (h true y)
      rw [hp] at hsep
      exact (hsep.1.not_gt hsep.2).elim
    · have hsep := projected_separated s (h false y) (h true x)
      rw [hp] at hsep
      exact (hsep.1.not_gt hsep.2).elim
    · rfl
  subst r
  refine ⟨rfl, (isSmoothEmbedding_parametrization s l).isEmbedding.injective ?_⟩
  exact Prod.ext ht (Prod.ext hp rfl)

/-- The only height-critical point of each continued cup is its central
point. Its height is the one used in the transverse exchange
(F l.587–601, 1272–1279). -/
theorem height_critical_iff (s : ℝ) (right : Bool) (x : DiskPlane) :
    fderiv ℝ (fun y => (parametrization s right y).1) x = 0 ↔ x = 0 := by
  have hd := ((FoamCupModel.hasFDerivAt_height x).const_smul (8 : ℝ)⁻¹).const_add (start s right)
  have he : (fun y => (parametrization s right y).1) =
      fun y => start s right + (8 : ℝ)⁻¹ • (FoamCupModel.parametrization y).2 := by
    ext y
    simp [parametrization, div_eq_inv_mul]
  simp only [Pi.smul_apply] at hd
  rw [he, hd.fderiv, ← (FoamCupModel.height_critical_iff x),
    (FoamCupModel.hasFDerivAt_height x).fderiv]
  simp

/-- The two temporal orders put the other cup in the empty or stationary
part throughout each critical band. The former statement is about the
carrier and the latter identifies the full normal equation
(F l.596–605, 1272–1279). -/
theorem fixed_exteriors (first : Bool) :
    let s : ℝ := if first then 1 else -1
    (∀ t ≤ (1 / 2 : ℝ), (sectionAt (cup s (!first)) t).carrier = ∅) ∧
    (∀ t ≥ (1 / 2 : ℝ), sectionAt (cup s first) t = circleProfile first) := by
  dsimp only
  constructor
  · intro t ht
    apply cup_empty_below
    cases first <;> simp [birthHeight, start] <;> linarith
  · intro t ht
    apply cup_product_above
    cases first <;> simp [start] <;> linarith

/-- Disjoint union in the fixed order of the projected supports, with its
defining equation taken from the appropriate half-plane (F l.599–601). -/
def separatedUnion (left right : SurfaceData W) : SurfaceData W :=
  ⟨left.carrier ∪ right.carrier, fun w => if w.2.1 0 < 0 then left.f w else right.f w⟩

/-- The framed trace of the two cups, before cutting to a movie band
(F l.587–605). -/
def family (s : ℝ) : SurfaceData W :=
  separatedUnion (cup s false) (cup s true)

/-- The passive half-plane contains the product of the completed circle
or is empty (F l.596–601). -/
def stationary (right present : Bool) : SurfaceData W :=
  if present then productTrace (circleProfile right) univ else ⟨∅, 0⟩

private theorem start_bounds {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (right : Bool) :
    1 / 4 ≤ start s right ∧ start s right ≤ 3 / 4 := by
  have a := hs.1
  have b := hs.2
  cases right <;> simp [start] <;> constructor <;> linarith

/-- The lower collar is empty for the whole family. On the upper collar,
both circles retain their full original product equations
(F l.587–605, 692–700). -/
theorem family_fixed_ends {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    (∀ t ≤ (1 / 4 : ℝ), (sectionAt (family s) t).carrier = ∅) ∧
    ∀ t ≥ (7 / 8 : ℝ), sectionAt (family s) t =
      sectionAt (separatedUnion (stationary false true) (stationary true true)) t := by
  constructor
  · intro t ht
    have he (b : Bool) : (sectionAt (cup s b) t).carrier = ∅ :=
      cup_empty_below _ _ (by unfold birthHeight; linarith [(start_bounds hs b).1])
    change (sectionAt (cup s false) t).carrier ∪ (sectionAt (cup s true) t).carrier = ∅
    rw [he, he, empty_union]
  · intro t ht
    have h (b : Bool) : sectionAt (cup s b) t = sectionAt (stationary b true) t := by
      rw [cup_product_above _ _ (by linarith [(start_bounds hs b).2])]
      simp [stationary, sectionAt, productTrace]
    let union (a b : SurfaceData V) : SurfaceData V :=
      ⟨a.carrier ∪ b.carrier, fun z => if z.1 0 < 0 then a.f z else b.f z⟩
    change union (sectionAt (cup s false) t) (sectionAt (cup s true) t) =
      union (sectionAt (stationary false true) t) (sectionAt (stationary true true) t)
    rw [h, h]

/-- One active cup in its half-plane, with the prescribed product in the
other half-plane (F l.596–601, 1272–1279). -/
def clipTrace (s : ℝ) (right present : Bool) : SurfaceData W :=
  if right then separatedUnion (stationary false present) (cup s true)
  else separatedUnion (cup s false) (stationary true present)

private theorem stationary_subset_halfPlane (right present : Bool) :
    (stationary right present).carrier ⊆ halfPlane right := by
  cases present
  · simp [stationary]
  · intro w hw
    have h := cup_product_above 0 right (t := 1) (by cases right <;> norm_num [start])
    have hc : w.2 ∈ (sectionAt (cup 0 right) 1).carrier :=
      h.symm ▸ (show w.2 ∈ (circleProfile right).carrier from hw.2)
    have hw' := mem_halfPlane right (w := (1, w.2)) hc
    cases right <;> simpa [halfPlane] using hw'

private theorem clipTrace_placement (s : ℝ) (right present : Bool) :
    (clipTrace s right present).SameGerm
      (pasteSurface (cup s right) (stationary (!right) present)
        (halfPlane right) (halfPlane (!right))) := by
  have hL : (cup s right).carrier ⊆ halfPlane right := fun _ => mem_halfPlane right
  have hR := stationary_subset_halfPlane (!right) present
  have hi : (cup s right).carrier ∩ halfPlane right = (cup s right).carrier :=
    inter_eq_left.mpr hL
  have hj : (stationary (!right) present).carrier ∩ halfPlane (!right) =
      (stationary (!right) present).carrier := inter_eq_left.mpr hR
  have hc : (clipTrace s right present).carrier =
      (cup s right).carrier ∪ (stationary (!right) present).carrier := by
    cases right <;> simp [clipTrace, separatedUnion, union_comm]
  refine ⟨hc.trans (by rw [pasteSurface, hi, hj]), ?_⟩
  have hnear : ∀ᶠ w in 𝓝ˢ (clipTrace s right present).carrier,
      w ∈ halfPlane right ∪ halfPlane (!right) :=
    ((isOpen_halfPlane right).union (isOpen_halfPlane (!right))).mem_nhdsSet.mpr
      (hc ▸ union_subset_union hL hR)
  filter_upwards [hnear] with w hw
  cases right
  · rfl
  · change 0 < w.2.1 0 ∨ w.2.1 0 < 0 at hw
    rcases hw with hp | hn
    · simp only [clipTrace, separatedUnion, pasteSurface, halfPlane, ite_true, Bool.not_true,
        Bool.false_eq_true, ite_false, hp.not_gt]
      exact (piecewise_eq_of_mem _ _ _ hp).symm
    · simp only [clipTrace, separatedUnion, pasteSurface, halfPlane, ite_true, Bool.not_true,
        Bool.false_eq_true, ite_false, hn]
      exact (piecewise_eq_of_notMem _ _ _ hn.not_gt).symm


/-- The parameter value with the specified factor occurring first
(F l.599–601). -/
def orderParameter (first : Bool) : ℝ := if first then 1 else -1

private theorem clipTrace_early (first : Bool) :
    let s := orderParameter first
    (traceOn (family s) (Icc 0 (1 / 2))).SameGerm
      (traceOn (clipTrace s first false) (Icc 0 (1 / 2))) := by
  dsimp only
  let s := orderParameter first
  have he (t : ℝ) (ht : t ≤ 1 / 2) :=
    (fixed_exteriors first).1 t ht
  have hc : (traceOn (family s) (Icc 0 (1 / 2))).carrier =
      (traceOn (cup s first) (Icc 0 (1 / 2))).carrier := by
    ext w
    have hab (b : Bool) (hb : b = !first) (ht : w.1 ≤ 1 / 2) :
        w ∉ (cup s b).carrier := by
      have h := he w.1 ht
      change (sectionAt (cup s (!first)) w.1).carrier = ∅ at h
      rw [hb]
      exact fun hw => (Set.notMem_empty w.2) (h ▸ hw)
    change (w ∈ (cup s false).carrier ∪ (cup s true).carrier ∧ w.1 ∈ Icc 0 (1 / 2)) ↔
      (w ∈ (cup s first).carrier ∧ w.1 ∈ Icc 0 (1 / 2))
    cases first <;> simp only [mem_union, mem_Icc]
    · exact ⟨fun ⟨hw, ht⟩ => ⟨hw.resolve_right (hab true rfl ht.2), ht⟩,
        fun ⟨hw, ht⟩ => ⟨Or.inl hw, ht⟩⟩
    · exact ⟨fun ⟨hw, ht⟩ => ⟨hw.resolve_left (hab false rfl ht.2), ht⟩,
        fun ⟨hw, ht⟩ => ⟨Or.inr hw, ht⟩⟩
  refine ⟨hc.trans (by cases first <;>
    simp [s, traceOn, SurfaceData.restrictRegion, clipTrace, stationary, separatedUnion]), ?_⟩
  have hnear : ∀ᶠ w in 𝓝ˢ (traceOn (family s) (Icc 0 (1 / 2))).carrier,
      w ∈ halfPlane first :=
    (isOpen_halfPlane first).mem_nhdsSet.mpr fun _ hw => mem_halfPlane first (hc ▸ hw).1
  filter_upwards [hnear] with w hw
  cases first
  · change w.2.1 0 < 0 at hw
    simp [traceOn, SurfaceData.restrictRegion, family, clipTrace, separatedUnion, hw]
  · change 0 < w.2.1 0 at hw
    simp [traceOn, SurfaceData.restrictRegion, family, clipTrace, separatedUnion, hw.not_gt]

private theorem clipTrace_late (first : Bool) :
    let s := orderParameter first
    (traceOn (family s) (Icc (1 / 2) 1)).SameGerm
      (traceOn (clipTrace s (!first) true) (Icc (1 / 2) 1)) := by
  dsimp only
  let s := orderParameter first
  have hprofile (t : ℝ) (ht : 3 / 8 < t) :
      sectionAt (cup s first) t = circleProfile first := by
    apply cup_product_above
    cases first <;> norm_num [s, orderParameter, start] <;> linarith
  have hp (w : W) (hw : 3 / 8 < w.1) :
      (w ∈ (cup s first).carrier ↔ w ∈ (stationary first true).carrier) ∧
      (cup s first).f w = (stationary first true).f w := by
    have h := hprofile w.1 hw
    exact ⟨by simpa [sectionAt, stationary, productTrace, iff_comm] using
      Set.ext_iff.mp (congrArg SurfaceData.carrier h) w.2,
      congrArg (fun S => S.f w.2) h⟩
  refine ⟨?_, ?_⟩
  · ext w
    change (_ ∧ w.1 ∈ Icc (1 / 2) 1) ↔ (_ ∧ w.1 ∈ Icc (1 / 2) 1)
    apply and_congr_left
    intro ht
    have he := (hp w (by linarith [ht.1])).1
    cases first <;> simp only [family, clipTrace, Bool.not_false, Bool.not_true,
      ite_true, ite_false, Bool.false_eq_true, separatedUnion, mem_union] <;> rw [he]
  · have hnear : ∀ᶠ w in 𝓝ˢ (traceOn (family s) (Icc (1 / 2) 1)).carrier,
        (3 / 8 : ℝ) < w.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhdsSet.mpr fun _ hw =>
        lt_of_lt_of_le (by norm_num) hw.2.1
    filter_upwards [hnear] with w hw
    have he := (hp w hw).2
    cases first <;> simp only [traceOn, SurfaceData.restrictRegion, family, clipTrace,
      Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true, separatedUnion] <;>
      rw [he]


section Words

variable {R k : Type} [CommRing R] (P : Gl2.Pigments R)

local notation "B" => MorseModel.closedBoundary
local notation "D₀" => MorseModel.emptyDiagram (P := P) (k := k) 0
local notation "D₁" => MorseModel.roundDiagram (P := P) (k := k) 0 (-1)

private def factor (present : Bool) : FramedDiagram P k B := if present then D₁ else D₀

private def pairDecoration (A D : FramedDiagram P k B) :
    DiagramDecoration B (Diagram.close Function.Embedding.ofIsEmpty
      (A.diagram.tensor D.diagram)) where
  components := A.decoration.components + D.decoration.components
  boundaryComponent := Sum.elim Empty.elim Empty.elim
  boundary_shape _ := Or.inl (fun x => nomatch x)
  overComponent := Fin.addCases
    (fun i => Fin.castAdd D.decoration.components (A.decoration.overComponent i))
    (fun i => Fin.natAdd A.decoration.components (D.decoration.overComponent i))
  underComponent := Fin.addCases
    (fun i => Fin.castAdd D.decoration.components (A.decoration.underComponent i))
    (fun i => Fin.natAdd A.decoration.components (D.decoration.underComponent i))
  correction := Fin.addCases A.decoration.correction D.decoration.correction

/-- Insert the left birth beside the right stationary factor (F l.599–601). -/
def leftContext (right : Bool) : FramedContext P k B B where
  algebra := .close Function.Embedding.ofIsEmpty (.left .hole (factor P right).diagram)
  decorate A := pairDecoration P A (factor P right)

/-- Insert the right birth beside the left stationary factor (F l.599–601). -/
def rightContext (left : Bool) : FramedContext P k B B where
  algebra := .close Function.Embedding.ofIsEmpty (.right (factor P left).diagram .hole)
  decorate D := pairDecoration P (factor P left) D

/-- A still of the exchange has one factor for each fixed projected disk.
A newly born circle has correction zero and outgoing shift `-1`
(F l.1272–1283). -/
def still (left right : Bool) : FramedDiagram P k B :=
  (leftContext P right).plug (factor P left)

/-- Each local birth is labelled by its support and by the chosen family
parameter in the collared model `cup` (F l.587–598, 1272–1279). -/
inductive BirthClip : {C : Type} → {B' : DiagramBoundary C} →
    {D E : FramedDiagram P k B'} → Morse D.diagram E.diagram → Type
  | birth (s : ℝ) (right : Bool) :
    BirthClip (D := D₀) (E := D₁) (MorseModel.birth 0)

/-- The exterior of either birth is the stationary factor in the other
half-plane, empty or the outgoing circle (F l.596–601, 1272–1279). -/
inductive Exterior : {C C' : Type} → {B₀ : DiagramBoundary C} → {B₁ : DiagramBoundary C'} →
    FramedContext P k B₀ B₁ → Type
  | leftHole (present : Bool) : Exterior (leftContext (k := k) P present)
  | rightHole (present : Bool) : Exterior (rightContext (k := k) P present)

/-- The local vocabulary of the two placed births (F l.587–601). -/
def templates : LocalTemplates P k Empty where
  additional _ _ _ _ := Empty
  morse _ _ _ m := BirthClip P m
  exterior := Exterior P

private def leftClip (s : ℝ) (right : Bool) :
    FramedMovie (templates (k := k) P) (still P false right) (still P true right) :=
  .inContext (leftContext P right) (Exterior.leftHole right)
    (.morse (MorseModel.birth 0) (BirthClip.birth s false))

private def rightClip (s : ℝ) (left : Bool) :
    FramedMovie (templates (k := k) P) (still P left false) (still P left true) :=
  .inContext (rightContext P left) (Exterior.rightHole left)
    (.morse (MorseModel.birth 0) (BirthClip.birth s true))

/-- The first birth in the chosen temporal order (F l.599–601). -/
def firstClip (first : Bool) :
    FramedMovie (templates (k := k) P) (still P false false) (still P (!first) first) :=
  match first with
  | false => leftClip P (orderParameter false) false
  | true => rightClip P (orderParameter true) false

/-- The birth after the common cut in the chosen temporal order (F l.599–601). -/
def secondClip (first : Bool) :
    FramedMovie (templates (k := k) P) (still P (!first) first) (still P true true) :=
  match first with
  | false => rightClip P (orderParameter false) true
  | true => leftClip P (orderParameter true) true

/-- When the left birth comes first, the right factor is initially empty
and the left circle is the exterior of the second clip (F l.599–601). -/
def leftFirst : FramedMovie (templates (k := k) P) (still P false false) (still P true true) :=
  (firstClip P false).then (secondClip P false)

/-- When the right birth comes first, the left factor is initially empty
and the right circle is the exterior of the second clip (F l.599–601). -/
def rightFirst : FramedMovie (templates (k := k) P) (still P false false) (still P true true) :=
  (firstClip P true).then (secondClip P true)

private def placement (right present : Bool) : TraceExterior V where
  placement := Diffeomorph.refl (slabModel V) W ∞
  height_eq _ := rfl
  innerDomain := ⟨halfPlane right, isOpen_halfPlane right⟩
  outerDomain := ⟨halfPlane (!right), isOpen_halfPlane (!right)⟩
  exterior := stationary (!right) present

private theorem placement_attach (right present : Bool) (S : SurfaceData W) :
    (placement right present).attach S =
      pasteSurface S (stationary (!right) present) (halfPlane right) (halfPlane (!right)) := by
  have h : S.map (Equiv.refl W) = S := by
    cases S
    simp [SurfaceData.map]
  unfold TraceExterior.attach placement
  change pasteSurface (S.map (Equiv.refl W)) (stationary (!right) present)
    (halfPlane right) (halfPlane (!right)) = _
  rw [h]

/-- Use the existing movie trace interpreter, with the two actual cup
continuations and their fixed product exteriors (F l.582–605, 692–700). -/
def traceTemplates
    (identityProfile : ∀ {C : Type} {B' : DiagramBoundary C},
      FramedDiagram P k B' → SurfaceData V) :
    MovieTrace.Templates (templates (k := k) P) V where
  still := identityProfile
  morse _ _ _ c := match c with | .birth s right => cup s right
  additional _ _ _ e := e.model.elim
  exterior _ _ _ e := match e with
    | .leftHole present => placement false present
    | .rightHole present => placement true present
  cut a b _ _ := (a + b) / 2

/-- Interpreting the two actual clips in either word produces the indicated
framed trace on the whole band, with its full defining equation at the
common cut. The stationary identity profile is immaterial for these two
words (F l.596–605, 692–700). -/
theorem wordClips_paste (first : Bool)
    (identityProfile : ∀ {C : Type} {B' : DiagramBoundary C},
      FramedDiagram P k B' → SurfaceData V) :
    let G := MovieTrace.ofTemplates (traceTemplates P identityProfile)
    let L := G.trace 0 (1 / 2) (firstClip P first)
    let R := G.trace (1 / 2) 1 (secondClip P first)
    SurfaceData.Pastes (traceOn (family (orderParameter first)) (Icc 0 1)) L R ∧
      (traceOn L {1 / 2}).SameGerm (traceOn R {1 / 2}) := by
  let G := MovieTrace.ofTemplates (traceTemplates P identityProfile)
  have hl : (traceOn (clipTrace (orderParameter first) first false) (Icc 0 (1 / 2))).SameGerm
      (G.trace 0 (1 / 2) (firstClip P first)) := by
    cases first <;>
      simp only [G, MovieTrace.ofTemplates, firstClip, leftClip, rightClip,
        MovieTrace.Templates.extend, traceTemplates, placement_attach] <;>
      exact traceOn_sameGerm (clipTrace_placement _ _ _) _
  have hr : (traceOn (clipTrace (orderParameter first) (!first) true) (Icc (1 / 2) 1)).SameGerm
      (G.trace (1 / 2) 1 (secondClip P first)) := by
    cases first <;>
      simp only [G, MovieTrace.ofTemplates, secondClip, leftClip, rightClip,
        MovieTrace.Templates.extend, traceTemplates, placement_attach] <;>
      exact traceOn_sameGerm (clipTrace_placement _ _ _) _
  refine pastes_of_traceOn (by norm_num) (by norm_num) inter_subset_right ?_ ?_
  · rw [traceOn_traceOn, inter_eq_right.mpr (Icc_subset_Icc le_rfl (by norm_num))]
    exact (clipTrace_early first).trans hl
  · rw [traceOn_traceOn, inter_eq_right.mpr (Icc_subset_Icc (by norm_num) le_rfl)]
    exact (clipTrace_late first).trans hr

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Both orders use the same decorated source, target and attaching words.
Both factorization laws hold for every evaluator (F l.599–605). -/
def localMove {X Y : FramedDiagram P k B}
    (before : FramedMovie (templates P) X (still P false false))
    (after : FramedMovie (templates P) (still P true true) Y) :
    SphericalLocalMove (before.then ((leftFirst P).then after))
      (before.then ((rightFirst P).then after)) where
  Port := Empty
  exterior := .hole
  source := (still P false false).diagram
  target := (still P true true).diagram
  left := (leftFirst P).toAlgebra
  right := (rightFirst P).toAlgebra
  before := before.toAlgebra
  after := after.toAlgebra
  left_word _ := rfl
  right_word _ := rfl

/-- Graded interchange identifies the two placed chain maps before taking
homology. The sphere closure is applied to that very interchange square
(F l.599–601, 1282–1283). -/
theorem rawMap_eq
    (evaluate : ∀ {C : Type} {A D : Diagram P k C},
      TemplateEvent (templates P) A D → (A.complex ⟶ D.complex)) :
    (leftFirst P).rawMap evaluate = (rightFirst P).rawMap evaluate := by
  let H : DiagramContext P k (Empty ⊕ Empty) Empty :=
    .close Function.Embedding.ofIsEmpty .hole
  let X := (D₀).diagram
  let Y := (D₁).diagram
  let f := (MorseModel.birth (P := P) (k := k) 0).map
  let f₀ : (X.tensor X).complex ⟶ (Y.tensor X).complex :=
    (DiagramContext.left .hole X).map f
  let g₀ : (Y.tensor X).complex ⟶ (Y.tensor Y).complex :=
    (DiagramContext.right Y .hole).map f
  let g₁ : (X.tensor X).complex ⟶ (X.tensor Y).complex :=
    (DiagramContext.right X .hole).map f
  let f₁ : (X.tensor Y).complex ⟶ (Y.tensor Y).complex :=
    (DiagramContext.left .hole Y).map f
  have h : f₀ ≫ g₀ = g₁ ≫ f₁ := DiagramContext.disjoint_naturality f f
  change H.map f₀ ≫ H.map g₀ = H.map g₁ ≫ H.map f₁
  exact (H.map_comp f₀ g₀).symm.trans
    ((congrArg (fun u => H.map (X := X.tensor X) (Y := Y.tensor Y) u) h).trans
      (H.map_comp g₁ f₁))

/-- The task 21 comparison at these two births with any common attaching
words (F l.599–605, 1282–1283). -/
theorem homotopic {X Y : FramedDiagram P k B}
    (before : FramedMovie (templates P) X (still P false false))
    (after : FramedMovie (templates P) (still P true true) Y)
    (evaluate : ∀ {C : Type} {A D : Diagram P k C},
      TemplateEvent (templates P) A D → (A.complex ⟶ D.complex)) :
    Cx.Homotopic
      ((before.then ((leftFirst P).then after)).rawMap evaluate)
      ((before.then ((rightFirst P).then after)).rawMap evaluate) :=
  (localMove P before after).homotopic (Cx.Homotopic.of_eq (rawMap_eq P evaluate))

end Words

end ExoticS4.Movie.DisjointBirthExchange
