/- A fixed-collar antiparallel Reidemeister II band (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.PlacedPositiveCurl
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM9
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

/-! # An antiparallel Reidemeister II band with stationary exterior -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings.AntiparallelBigon

open Set
open scoped ContDiff Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Icc (-1 / 16 : ℝ) (1 / 16)

/-- The moving sheets are fixed whenever the row satisfies `v² ≥ 1/2`. -/
def cutoff (v : ℝ) : ℝ := Real.smoothTransition (2 - 4 * v ^ 2)

/-- The difference of the two horizontal profiles has the ordinary
quadratic tangency in the core and is stationary at the two ends
(F l.596–601, 1272–1279). -/
def coefficient (t v : ℝ) : ℝ := cutoff v * (v ^ 2 - t) + (1 - cutoff v)

theorem coefficient_core (t : ℝ) {v : ℝ} (hv : v ^ 2 ≤ 1 / 4) :
    coefficient t v = v ^ 2 - t := by
  simp [coefficient, cutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 4 * v ^ 2)]

theorem coefficient_exterior (t : ℝ) {v : ℝ} (hv : 1 / 2 ≤ v ^ 2) :
    coefficient t v = 1 := by
  simp [coefficient, cutoff, Real.smoothTransition.zero_of_nonpos (by linarith : 2 - 4 * v ^ 2 ≤ 0)]

private theorem coefficient_pos_of_outside {t v : ℝ} (ht : t ≤ 1 / 16) (hv : 1 / 4 ≤ v ^ 2) :
    0 < coefficient t v := by
  have hc₀ : 0 ≤ cutoff v := Real.smoothTransition.nonneg _
  have hc₁ : cutoff v ≤ 1 := Real.smoothTransition.le_one _
  have hp := mul_nonneg hc₀ (show 0 ≤ v ^ 2 - t - 3 / 16 by linarith)
  have hq := mul_nonneg (sub_nonneg.mpr hc₁) (show 0 ≤ (1 : ℝ) - 3 / 16 by norm_num)
  unfold coefficient
  linarith

/-- In the full height interval, the two sheets meet in projection
precisely on the quadratic double-point fold (F l.596–601, 1272–1275). -/
theorem coefficient_zero_iff {t v : ℝ} (ht : t ∈ I) :
    coefficient t v = 0 ↔ v ^ 2 = t := by
  rcases le_or_gt (v ^ 2) (1 / 4) with h | h
  · rw [coefficient_core t h, sub_eq_zero]
  · exact ⟨fun he => ((coefficient_pos_of_outside ht.2 h.le).ne' he).elim,
      fun he => False.elim ((show ¬v ^ 2 = t by linarith [ht.2]) he)⟩

/-- The closing circle `v² + u² = 4` gives the two opposing strands with
two stationary return arcs, one at each end (F l.1272–1279). -/
def graph (b : ℝ) (z : ℝ × (ℝ × ℝ)) : SlabSpace E3 :=
  (z.1, WithLp.toLp 2 ![b + 100 + z.2.2 * coefficient z.1 z.2.1, z.2.1, z.2.2])

/-- Both ordered normal offsets agree with the fixed exterior near all
four ports, since the common coefficient there is one (F l.1272–1279). -/
def normal (b : ℝ) (z : SlabSpace E3) : ℝ × ℝ :=
  (z.2 0 - (b + 100) - z.2 2 * coefficient z.1 (z.2 1),
    4 - (z.2 1) ^ 2 - (z.2 2) ^ 2)

theorem normal_exterior (b t r : ℝ) (z : E3) (hz : 1 / 2 ≤ (z 1) ^ 2) :
    normal b (t, z) = normal b (r, z) := by
  simp only [normal, coefficient_exterior _ hz]

/-- The full continued band is an embedded graph in height and the
circle coordinates (F l.1272–1279). -/
theorem graph_isSmoothEmbedding (b : ℝ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, SlabSpace E3) ∞ (graph b) :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hf : ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) =>
      ![b + 100 + z.2.2 * coefficient z.1 z.2.1, z.2.1, z.2.2]) :=
    contDiff_pi.mpr (fun i => by
      fin_cases i
      · change ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) =>
          b + 100 + z.2.2 * coefficient z.1 z.2.1)
        fun_prop [coefficient, cutoff]
      · exact contDiff_fst.comp contDiff_snd
      · exact contDiff_snd.comp contDiff_snd)
  have hg : ContDiff ℝ ∞ (graph b) := contDiff_fst.prodMk (e.symm.contDiff.comp hf)
  have hl : ContDiff ℝ ∞ (fun z : SlabSpace E3 =>
      (z.1, EuclideanSpace.proj 1 z.2, EuclideanSpace.proj 2 z.2)) :=
    contDiff_fst.prodMk (((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).prodMk
      ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd))
  hg.contMDiff.isSmoothEmbedding_of_leftInverse (by simp) (hl.of_le (by simp)).contMDiff
    (fun z => by simp [graph])

/-- The cylinder with the ordered defining map of the two moving sheets
and their stationary return arcs (F l.1272–1279). -/
def core (b : ℝ) : SurfaceData (SlabSpace E3) :=
  ⟨graph b '' {z | |z.1| < 1 ∧ z.2.1 ^ 2 + z.2.2 ^ 2 = 4},
    fun z => WithLp.toLp 2 ![(normal b z).1, (normal b z).2]⟩

/-- The zero set of the defining map within the continued height range
is exactly the moving cylinder (F l.1272–1279). -/
theorem core_mem_iff (b : ℝ) (z : SlabSpace E3) :
    z ∈ (core b).carrier ↔ |z.1| < 1 ∧ normal b z = (0, 0) := by
  constructor
  · rintro ⟨⟨t, v, u⟩, ⟨ht, hu⟩, rfl⟩
    exact ⟨ht, Prod.ext (by simp [normal, graph]) (by
      change 4 - v ^ 2 - u ^ 2 = 0
      linarith)⟩
  · rintro ⟨ht, hn⟩
    have hx : z.2 0 - (b + 100) - z.2 2 * coefficient z.1 (z.2 1) = 0 := congrArg Prod.fst hn
    have hu : 4 - (z.2 1) ^ 2 - (z.2 2) ^ 2 = 0 := congrArg Prod.snd hn
    exact ⟨(z.1, z.2 1, z.2 2), ⟨ht, by linarith⟩, Prod.ext rfl (PiLp.ext fun i => by
      fin_cases i <;> simp [graph]; linarith)⟩

private theorem abs_coefficient_le {t v : ℝ} (ht : |t| ≤ 1) (hv : v ^ 2 ≤ 4) :
    |coefficient t v| ≤ 5 := by
  have hc₀ : 0 ≤ cutoff v := Real.smoothTransition.nonneg _
  have hc₁ : cutoff v ≤ 1 := Real.smoothTransition.le_one _
  have hv' : |v ^ 2 - t| ≤ 5 :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg v)]; linarith)
  calc
    _ ≤ |cutoff v * (v ^ 2 - t)| + |1 - cutoff v| := abs_add_le _ _
    _ = cutoff v * |v ^ 2 - t| + (1 - cutoff v) := by
      rw [abs_mul, abs_of_nonneg hc₀, abs_of_nonneg (sub_nonneg.mpr hc₁)]
    _ ≤ cutoff v * 5 + (1 - cutoff v) := by gcongr
    _ ≤ _ := by linarith

/-- The entire bigon and both return arcs lie in the half-plane disjoint
from the original projected link and vertex squares (F l.1272–1275). -/
theorem core_separated (b : ℝ) (z : SlabSpace E3) (hz : z ∈ (core b).carrier) :
    b + 1 < z.2 0 := by
  obtain ⟨⟨t, v, u⟩, ⟨ht, hu⟩, rfl⟩ := hz
  have h' : |u| ≤ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg v], by nlinarith [sq_nonneg v]⟩
  have hc : |coefficient t v| ≤ 5 := abs_coefficient_le ht.le (by nlinarith [sq_nonneg u])
  have hx : |u * coefficient t v| ≤ 10 := by
    rw [abs_mul]
    exact (mul_le_mul h' hc (abs_nonneg _) (by norm_num)).trans (by norm_num)
  change b + 1 < b + 100 + u * coefficient t v
  linarith [(abs_le.mp hx).1]

/-- All projected double points of the placed circle are the two
opposite depths on the same row of the fold (F l.596–601, 1272–1275). -/
theorem double_point_iff {b t v w u d : ℝ} (ht : t ∈ I)
    (hc : v ^ 2 + u ^ 2 = 4) (hd : w ^ 2 + d ^ 2 = 4) (hne : (v, u) ≠ (w, d)) :
    plane (graph b (t, v, u)).2 = plane (graph b (t, w, d)).2 ↔
      w = v ∧ d = -u ∧ v ^ 2 = t := by
  constructor
  · intro he
    have hrow : v = w := congrArg (fun q : ℝ × ℝ => q.2) he
    subst w
    have hu : u ≠ d := fun h => hne (congrArg (Prod.mk v) h)
    have hsign : d = -u :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : d ^ 2 = u ^ 2)).resolve_left (Ne.symm hu)
    have he' : u * coefficient t v = d * coefficient t v := add_left_cancel (congrArg Prod.fst he)
    have hz : (u - d) * coefficient t v = 0 := by rw [sub_mul, he', sub_self]
    exact ⟨rfl, hsign, (coefficient_zero_iff ht).mp
      ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hu))⟩
  · rintro ⟨hw, hdepth, hv⟩
    subst w d
    change (b + 100 + u * coefficient t v, v) = (b + 100 + -u * coefficient t v, v)
    simp [(coefficient_zero_iff ht).mpr hv]

/-- The four ports at the two stationary rows have the indicated
opposite depths. They pair within each row along the return arcs
(F l.1272–1279). -/
theorem port_depths {v u : ℝ} (hv : v = -1 ∨ v = 1) :
    v ^ 2 + u ^ 2 = 4 ↔ u = -Real.sqrt 3 ∨ u = Real.sqrt 3 := by
  have h : v ^ 2 = 1 := by rcases hv with rfl | rfl <;> norm_num
  rw [h]
  simpa only [show (-1 : ℝ) ^ 2 = 1 by norm_num] using PositiveCurl.port_depths u

/-- The two oriented projected sheets in the central disk, with the
positive depth sheet moving up and the negative depth sheet moving down
along the oriented closing circle (F l.1272–1279). -/
def sheet (upper : Bool) (t v : ℝ) : ℝ × ℝ :=
  ((if upper then 1 else -1) * Real.sqrt (4 - v ^ 2) * coefficient t v, v)

private theorem sheet_derivative (upper : Bool) {v : ℝ} (hv : v ^ 2 = 1 / 16) :
    HasDerivAt (sheet upper (1 / 16))
      ((if upper then 1 else -1) * Real.sqrt (4 - v ^ 2) * (2 * v), 1) v := by
  have hg := ((hasDerivAt_const v (4 : ℝ)).sub ((hasDerivAt_id v).pow 2)).sqrt
    (by change 4 - v ^ 2 ≠ 0; rw [hv]; norm_num)
  have hq : HasDerivAt (fun r : ℝ => r ^ 2 - 1 / 16) (2 * v) v := by
    convert ((hasDerivAt_id v).pow 2).sub_const (1 / 16 : ℝ) using 1 <;> norm_num [id]
  have hm := (hg.const_mul (if upper then 1 else -1 : ℝ)).mul hq
  simp only [hv, sub_self, mul_zero, zero_add] at hm
  refine (hm.prodMk (hasDerivAt_id v)).congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_lt (continuous_id.pow 2) continuous_const).mem_nhds
    (show v ^ 2 < (1 / 4 : ℝ) by rw [hv]; norm_num))] with w hw
  change w ^ 2 < (1 / 4 : ℝ) at hw
  exact Prod.ext (by rw [sheet, coefficient_core _ hw.le]; rfl) rfl

/-- The tangent on the lower sheet uses decreasing row coordinate.
With the overpass first, the lower crossing of the bigon is positive
and its upper crossing is negative (F l.1272–1283). -/
theorem upper_cut_crossing_signs :
    (0 < ExceptionalQuadruple.planarDet (deriv (sheet true (1 / 16)) (-1 / 4))
      (-deriv (sheet false (1 / 16)) (-1 / 4))) ∧
    (ExceptionalQuadruple.planarDet (deriv (sheet true (1 / 16)) (1 / 4))
      (-deriv (sheet false (1 / 16)) (1 / 4)) < 0) := by
  simp only [(sheet_derivative _ (v := -1 / 4) (by norm_num)).deriv,
    (sheet_derivative _ (v := 1 / 4) (by norm_num)).deriv]
  have hp : 0 < Real.sqrt (4 - (1 / 4 : ℝ) ^ 2) := Real.sqrt_pos.mpr (by norm_num)
  norm_num [ExceptionalQuadruple.planarDet] at hp ⊢

/-- Each of the two rows `v = ±1/4` at the upper cut has precisely
one pair of projected crossing preimages at opposite depths
(F l.1272–1282). -/
theorem upper_cut_crossing (b v : ℝ) (hv : v = -1 / 4 ∨ v = 1 / 4) :
    let u := Real.sqrt (4 - v ^ 2)
    0 < u ∧ v ^ 2 + u ^ 2 = 4 ∧
      plane (graph b (1 / 16, v, u)).2 = plane (graph b (1 / 16, v, -u)).2 := by
  have hq : v ^ 2 = (1 / 16 : ℝ) := by rcases hv with rfl | rfl <;> norm_num
  have h : 0 < 4 - v ^ 2 := by rw [hq]; norm_num
  have hd : v ^ 2 + (Real.sqrt (4 - v ^ 2)) ^ 2 = 4 := by rw [Real.sq_sqrt h.le]; ring
  have he : (v, Real.sqrt (4 - v ^ 2)) ≠ (v, -Real.sqrt (4 - v ^ 2)) :=
    fun h' => (Real.sqrt_pos.mpr h).ne' (by linarith [congrArg Prod.snd h'])
  exact ⟨Real.sqrt_pos.mpr h, hd,
    (double_point_iff (by norm_num) hd (by simpa only [neg_sq] using hd) he).mpr
      ⟨rfl, rfl, hq⟩⟩

/-- The stationary link is attached on the other side of the placement
line, preserving the normal germs on both sides (F l.1272–1279). -/
def continuation (L : FramedLink) (p : LinkPole L) (b : ℝ) : SurfaceData (SlabSpace E3) :=
  (SplitBirth.exterior L p b).attach (core b)

/-- The continued trace contains precisely the stationary spectator
and the active circle (F l.1272–1279). -/
theorem continuation_mem_iff (L : FramedLink) (p : LinkPole L) (b : ℝ)
    (hb : ∀ a : Parameter L, point L p a 0 < b) (t : ℝ) (z : E3) :
    (t, z) ∈ (continuation L p b).carrier ↔
      z ∈ (SplitBirth.profile L p).carrier ∨ (t, z) ∈ (core b).carrier :=
  SplitBirth.attach_mem_iff L p b hb (core b) (core_separated b) t z

/-- Near the original link, both normal offsets are precisely the
spectator's original ones (F l.1272–1279). -/
theorem continuation_exterior (L : FramedLink) (p : LinkPole L) (b : ℝ)
    (z : SlabSpace E3) (hz : z.2 0 < b + 1) :
    (continuation L p b).f z = normalEquation L p z.2 :=
  (TraceExterior.attach_agrees_exterior (SplitBirth.exterior L p b) (core b) (fun w hw =>
    (lt_asymm (show b + 1 < w.2 0 from hw.1) (show w.2 0 < b + 1 from hw.2)).elim) z hz).2

/-- The defining map of the attached surface in the event half-plane is
the original ordered pair of normal offsets (F l.1272–1279). -/
theorem continuation_core (L : FramedLink) (p : LinkPole L) (b : ℝ)
    (z : SlabSpace E3) (hz : b + 1 < z.2 0) :
    (continuation L p b).f z = (core b).f z :=
  (SplitBirth.attach_agrees_core L p b (core b) z hz).2

/-- The differential on the vertical vector is computed in both ordered
normal coordinates at the actual points on the closing circle
(F l.1276–1282). -/
theorem vertical_derivative (b t v u : ℝ) :
    HasDerivAt (fun d : ℝ =>
      normal b (t, WithLp.toLp 2 ![b + 100 + u * coefficient t v, v, d]))
      (-coefficient t v, -2 * u) u := by
  convert
    ((hasDerivAt_const u (u * coefficient t v)).sub
      ((hasDerivAt_id u).mul_const (coefficient t v))).prodMk
        ((hasDerivAt_const u (4 - v ^ 2)).sub ((hasDerivAt_id u).pow 2)) using 1
  · funext d
    apply Prod.ext
    · change b + 100 + u * coefficient t v - (b + 100) - d * coefficient t v = _
      change _ = u * coefficient t v - d * coefficient t v
      ring
    · rfl
  · apply Prod.ext <;> dsimp <;> ring

/-- Contract the vertical normal covector through nonzero complex values. -/
def verticalNormalHomotopy (t : ℝ) : C(unitInterval × Circle, ℂ) where
  toFun p :=
    let w := PositiveCurl.circleCoordinates p.2
    ⟨-(1 - (p.1 : ℝ)) * coefficient t w.1 - (p.1 : ℝ), (1 - (p.1 : ℝ)) * (-2 * w.2)⟩
  continuous_toFun := by
    let g := fun p : unitInterval × Circle =>
      let w := PositiveCurl.circleCoordinates p.2
      (-(1 - (p.1 : ℝ)) * coefficient t w.1 - (p.1 : ℝ), (1 - (p.1 : ℝ)) * (-2 * w.2))
    change Continuous (Complex.equivRealProdCLM.symm ∘ g)
    apply Complex.equivRealProdCLM.symm.continuous.comp
    dsimp [g]
    fun_prop [coefficient, cutoff, PositiveCurl.circleCoordinates]

/-- The contraction avoids zero throughout, including at the two poles
of the parameter circle (F l.1276–1282). -/
theorem verticalNormalHomotopy_ne_zero (t : ℝ) (p : unitInterval × Circle) :
    verticalNormalHomotopy t p ≠ 0 := by
  rcases p with ⟨a, z⟩
  let w := PositiveCurl.circleCoordinates z
  intro h
  have hi : (1 - (a : ℝ)) * (-2 * w.2) = 0 := congrArg Complex.im h
  have hr : -(1 - (a : ℝ)) * coefficient t w.1 - (a : ℝ) = 0 := congrArg Complex.re h
  rcases mul_eq_zero.mp hi with he | he
  · have ha : (a : ℝ) = 1 := by linarith
    simp [ha] at hr
  · have hw : w.2 = 0 := by linarith
    have hc : w.1 ^ 2 + w.2 ^ 2 = 4 := PositiveCurl.circleCoordinates_sq z
    rw [coefficient_exterior _ (by rw [hw] at hc; linarith : 1 / 2 ≤ w.1 ^ 2)] at hr
    linarith

/-- The two regular cuts have zero physical normal correction. Along
this entire movie the vertical normal phase contracts to the constant
`-1`, since at a zero of the depth coordinate the circle lies in the
stationary return arcs (F l.1276–1282). -/
theorem verticalPhase_degree (t : ℝ) :
    (((verticalNormalHomotopy t).normalizeToCircle (verticalNormalHomotopy_ne_zero t)).comp
      (⟨fun z => (0, z), continuous_const.prodMk continuous_id⟩ :
        C(Circle, unitInterval × Circle))).circleDegree = 0 := by
  let f := (verticalNormalHomotopy t).normalizeToCircle (verticalNormalHomotopy_ne_zero t)
  have hh : (f.comp ⟨fun z => (0, z), continuous_const.prodMk continuous_id⟩).Homotopic
      (ContinuousMap.const Circle (-1)) :=
    ⟨{ toContinuousMap := f
       map_zero_left := fun _ => rfl
       map_one_left := fun z => Circle.ext (by
         have hz : verticalNormalHomotopy t (1, z) = (-1 : ℂ) :=
           Complex.ext (by simp [verticalNormalHomotopy]) (by simp [verticalNormalHomotopy])
         simp [f, hz]) }⟩
  rw [hh.circleDegree_eq, ContinuousMap.circleDegree_const]

section Film

open CategoryTheory Gl2.Tangle

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

local notation "B₀" => MorseModel.closedBoundary

/-- Number the bottom and top port pairs in cyclic order from the
bottom-left corner. Each return arc joins an outgoing port to the
incoming port in its row (F l.1272–1279). -/
def boundary : DiagramBoundary Bool where
  count := 2
  order :=
    { toFun := Sum.elim (fun b => if b then 2 else 0) (fun b => if b then 3 else 1)
      invFun := ![.inl false, .inr false, .inl true, .inr true]
      left_inv := by decide
      right_inv := by decide }
  out_even := by decide
  in_odd := by decide
  blueIn := Sum.elim (fun _ => false) (fun _ => true)
  blue_balanced := by decide

/-- The sheet label is its depth sign, increasing the row coordinate on
the positive depth sheet and decreasing it on the negative depth sheet
(F l.1272–1279). -/
def portSheet : Bool ⊕ Bool → Bool := Sum.elim id not

/-- Physical row and depth coordinates of all four labelled ports
(F l.1272–1279). -/
def port (q : Bool ⊕ Bool) : ℝ × ℝ :=
  (if q.elim id id then 1 else -1, if portSheet q then Real.sqrt 3 else -Real.sqrt 3)

/-- The outgoing and incoming ends identified by closing a cut are the
opposite depths of the same stationary return arc (F l.1272–1279). -/
theorem return_port (c : Bool) :
    (port (.inl c)).1 = (port (.inr c)).1 ∧
      (port (.inl c)).2 = -(port (.inr c)).2 :=
  by cases c <;> simp [port, portSheet]

/-- Following either oriented strand through the disk sends its incoming
label to the opposite outgoing label, as in the exchanged matching
(F l.1272–1279). -/
theorem through_port (c : Bool) :
    (port (.inr c)).1 = -(port (.inl (!c))).1 ∧
      (port (.inr c)).2 = (port (.inl (!c))).2 :=
  by cases c <;> simp [port, portSheet]

/-- All four ports are stationary throughout the event (F l.1272–1279). -/
theorem graph_port_fixed (b t r : ℝ) (q : Bool ⊕ Bool) :
    (graph b (t, port q)).2 = (graph b (r, port q)).2 := by
  have hv : 1 / 2 ≤ (port q).1 ^ 2 := by
    rcases q with q | q <;> cases q <;> norm_num [port]
  simp only [graph, coefficient_exterior _ hv]

/-- The actual crossing order is positive then negative at the upper
cut, with the exchanged matching at the lower cut (F l.1272–1283). -/
def diagram (upper : Bool) : Diagram P k Bool :=
  if upper then ReidemeisterDiagram.antiparallelBigon else ReidemeisterDiagram.r2Strands

/-- Before closure the two blue sheets are distinct components and their
fixed normal coordinates have zero relative correction (F l.1276–1282). -/
def endpoint (upper : Bool) : FramedDiagram P k boundary where
  diagram := diagram upper
  decoration :=
    { components := 2
      boundaryComponent := fun q => if portSheet q then 1 else 0
      boundary_shape := by decide
      overComponent := fun _ => 1
      underComponent := fun _ => 0
      correction := fun _ => 0 }

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Both crossings are between the two different strands inside the
disk (F l.1276–1282). -/
theorem endpoint_writhe (upper : Bool) (i : Fin 2) :
    (endpoint (P := P) (k := k) upper).ledger.writhe i = 0 := by
  let E := endpoint (P := P) (k := k) upper
  change (∑ j : Fin E.diagram.crossings, E.decoration.crossingContribution i j) = 0
  exact Finset.sum_eq_zero fun j _ =>
    E.decoration.crossingContribution_of_mixed i j (show (1 : Fin 2) ≠ 0 by decide)

/-- Neither time direction changes the oriented strands or their
blackboard framing relative to the fixed collars (F l.1276–1282). -/
def framing (upper : Bool) :
    BlackboardTransport (endpoint (P := P) (k := k) upper) (endpoint (!upper)) where
  component := Equiv.refl (Fin 2)
  boundary _ := rfl
  writhe i := (endpoint_writhe (!upper) i).trans (endpoint_writhe upper i).symm
  correction _ := rfl

/-- Closing a labelled return arc identifies the components at its two
ports (F l.1272–1279). -/
def ClosedComponents {C : Type} {B : DiagramBoundary C} (E : FramedDiagram P k B)
    (θ : Equiv.Perm C := Equiv.refl C) :=
  Quot (fun i j => ∃ c : C,
    i = E.decoration.boundaryComponent (.inl c) ∧ j = E.decoration.boundaryComponent (.inr (θ c)))

instance {C : Type} {B : DiagramBoundary C} (E : FramedDiagram P k B) (θ : Equiv.Perm C) :
    Finite (ClosedComponents E θ) := inferInstanceAs (Finite (Quot _))

/-- The label of an open component in the closed diagram (F l.1272–1279). -/
def closedComponent {C : Type} {B : DiagramBoundary C} (E : FramedDiagram P k B)
    (i : Fin E.decoration.components) (θ : Equiv.Perm C := Equiv.refl C) :
    Fin (Nat.card (ClosedComponents E θ)) :=
  Finite.equivFin _ (Quot.mk _ i)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The two physical sheets of the event are joined by the stationary
return arc to the same closed component (F l.1272–1279). -/
theorem closedComponent_eq (upper : Bool) :
    closedComponent (endpoint (P := P) (k := k) upper) (0 : Fin 2) =
      closedComponent (endpoint (P := P) (k := k) upper) (1 : Fin 2) :=
  congrArg (Finite.equivFin _) (Quot.sound ⟨false, rfl, rfl⟩)

/-- Close each return arc at its two labelled ends. An incident sheet
carries its closed component label, and the framing correction adds
over the open pieces (F l.1272–1279). -/
def closeDiagram {C : Type} {B : DiagramBoundary C} (E : FramedDiagram P k B)
    (θ : Equiv.Perm C := Equiv.refl C) : FramedDiagram P k B₀ where
  diagram := .close Function.Embedding.ofIsEmpty (.reglue θ E.diagram)
  decoration :=
    { components := Nat.card (ClosedComponents E θ)
      boundaryComponent := Sum.elim Empty.elim Empty.elim
      boundary_shape := fun _ => Or.inl (fun x => nomatch x)
      overComponent := fun j => closedComponent E (E.decoration.overComponent j) θ
      underComponent := fun j => closedComponent E (E.decoration.underComponent j) θ
      correction := fun i =>
        ∑ j, if closedComponent E j θ = i then E.decoration.correction j else 0 }

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The normal correction of the closed active component is zero,
agreeing with the vertical normal phase of the actual circle
(F l.1276–1282). -/
theorem closed_correction (upper : Bool) (i : Fin (Nat.card (ClosedComponents
    (endpoint (P := P) (k := k) upper)))) (t : ℝ) :
    (closeDiagram (endpoint upper)).ledger.correction i =
      -(((verticalNormalHomotopy t).normalizeToCircle (verticalNormalHomotopy_ne_zero t)).comp
        (⟨fun z => (0, z), continuous_const.prodMk continuous_id⟩ :
        C(Circle, unitInterval × Circle))).circleDegree := by
  rw [verticalPhase_degree]
  simp [closeDiagram, FramedDiagram.ledger, endpoint]

/-- Pair the two marked return arcs within their respective rows
(F l.1272–1279). -/
def closingContext : DiagramContext P k Bool Empty :=
  .close Function.Embedding.ofIsEmpty (.reglue (Equiv.refl Bool) .hole)

/-- Close the two return arcs, then place the active circle to the
right of the unchanged spectator (F l.1272–1279). -/
def context (D : Diagram P k Empty) : DiagramContext P k Bool Empty :=
  .close Function.Embedding.ofIsEmpty (.reglue (Equiv.refl _) (.right D closingContext))

/-- Close the two labelled return arcs in the framed context before
taking the disjoint union with the spectator (F l.1272–1279). -/
def framedContext (D : FramedDiagram P k B₀) : FramedContext P k boundary B₀ where
  algebra := context D.diagram
  decorate E := (SplitBirth.framedContext D).decorate (closeDiagram E)

/-- The placement keeps the original link and all its vertex squares in
the same pole coordinates, disjoint from the active circle
(F l.1272–1279). -/
inductive Exterior : {C C' : Type} → {B : DiagramBoundary C} →
    {B' : DiagramBoundary C'} → FramedContext P k B B' → Type
  | split {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
      (hK : ∀ v, IsVertexSquare L p v (K v))
      (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
      (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b) :
      Exterior (framedContext (globalFramedDiagram hK hdisj P k))

/-- The placement of the full continued band determined by the exterior
(F l.1272–1279). -/
def Exterior.continued {C C' : Type} {B : DiagramBoundary C} {B' : DiagramBoundary C'}
    {H : FramedContext P k B B'} : Exterior H → SurfaceData (SlabSpace E3)
  | .split (L := L) (p := p) _ _ b _ => continuation L p b

/-- The two time directions of the antiparallel bigon with these four
fixed physical ports (F l.1272–1283). -/
inductive Cell : {C : Type} → (B : DiagramBoundary C) → AdditionalKind Empty →
    FramedDiagram P k B → FramedDiagram P k B → Type
  | insert : Cell boundary (.reidemeisterTwo .antiparallel .create)
      (endpoint false) (endpoint true)
  | remove : Cell boundary (.reidemeisterTwo .antiparallel .remove)
      (endpoint true) (endpoint false)

/-- The local vocabulary with the physically placed bigon
(F l.1272–1283). -/
def templates : LocalTemplates P k Empty where
  additional := Cell
  morse _ _ _ _ := Empty
  exterior := Exterior

/-- The forward antiparallel Reidemeister II event (F l.1272–1283). -/
def insertion : AdditionalTemplate (templates (P := P) (k := k)) boundary
    (.reidemeisterTwo .antiparallel .create) (endpoint false) (endpoint true) :=
  ⟨framing false, .insert⟩

/-- The reverse antiparallel Reidemeister II event (F l.1272–1283). -/
def removal : AdditionalTemplate (templates (P := P) (k := k)) boundary
    (.reidemeisterTwo .antiparallel .remove) (endpoint true) (endpoint false) :=
  ⟨framing true, .remove⟩

/-- Evaluate the forward and backward events by the signed antiparallel
RII inclusion and projection (F l.1272–1283). -/
def evaluator : (templates (P := P) (k := k)).SignedEvaluator :=
  fun g => match g.model with
  | .insert => FoamCat.RII.antiparallelInclusion
  | .remove => FoamCat.RII.antiparallelProjection

/-- The signed forward and reverse maps use the same surviving
coefficient on each boundary pigment state (F l.1272–1283). -/
theorem survivor_entries (σ : Bool → Bool) :
    FoamCat.movieCoefficient () (false, true) σ (FoamCat.RII.expandC σ)
      (evaluator (insertion (P := P) (k := k))) = 1 ∧
    FoamCat.movieCoefficient (false, true) () (FoamCat.RII.expandC σ) σ
      (evaluator (removal (P := P) (k := k))) = 1 :=
  ⟨MovieMove.MM9.antiparallel_insert_coefficient σ, MovieMove.MM9.antiparallel_remove_coefficient σ⟩

/-- The placed antiparallel insertion between the two framed endpoints
of the cut band (F l.1272–1283). -/
def film (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D)) :
    FramedMovie templates ((framedContext D).plug (endpoint false))
      ((framedContext D).plug (endpoint true)) :=
  .inContext (framedContext D) ext (.additional (.reidemeisterTwo .antiparallel .create) insertion)

/-- The placed antiparallel removal in the same spectator
(F l.1272–1283). -/
def reverseFilm (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D)) :
    FramedMovie templates ((framedContext D).plug (endpoint true))
      ((framedContext D).plug (endpoint false)) :=
  .inContext (framedContext D) ext (.additional (.reidemeisterTwo .antiparallel .remove) removal)

/-- The complex of the closed active cut together with the unchanged
spectator (F l.1272–1283). -/
def bandComplex (D : Diagram P k Empty) (upper : Bool) : Cx (FoamCat P k Empty) :=
  ((context D).plug (diagram upper)).complex

/-- Evaluate the placed forward word in the grading of the two
closed cuts (F l.1272–1283). -/
def bandMap (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D)) :
    bandComplex D.diagram false ⟶ bandComplex D.diagram true :=
  (film D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluator)

/-- Evaluate the placed reverse word in the same grading
(F l.1272–1283). -/
def bandReverseMap (D : FramedDiagram P k B₀) (ext : Exterior (framedContext D)) :
    bandComplex D.diagram true ⟶ bandComplex D.diagram false :=
  (reverseFilm D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluator)

/-- The recut cylinder of the spectator tensored with the closed active
diagram (F l.1272–1283). -/
def recut {D E : Diagram P k Empty} (r : MovieTool.Recut D E) (U : Diagram P k Bool) :
    MovieTool.Recut ((context D).plug U) ((context E).plug U) :=
  SplitBirth.recut r (closingContext.plug U)

/-- The chain-map square for a recut of the stationary spectator
(F l.1272–1283). -/
def recutSquare {D E : Diagram P k Empty} {U V : Diagram P k Bool}
    (r : MovieTool.Recut D E) (f : U.complex ⟶ V.complex) : Prop :=
  (context D).map f ≫ (recut r V).iso.hom = (recut r U).iso.hom ≫ (context E).map f

private theorem recut_map {D E : Diagram P k Empty} {U V : Diagram P k Bool}
    (r : MovieTool.Recut D E) (f : U.complex ⟶ V.complex) : recutSquare r f :=
  SplitBirth.recut_map r (closingContext.map f)

/-- Both signed antiparallel maps commute with a recut already on the
chain complexes (F l.1272–1283). -/
theorem recut_insertion_removal {D E : Diagram P k Empty} (r : MovieTool.Recut D E) :
    recutSquare (U := diagram false) (V := diagram true) r (evaluator insertion) ∧
    recutSquare (U := diagram true) (V := diagram false) r (evaluator removal) :=
  ⟨recut_map (U := diagram false) (V := diagram true) r (evaluator insertion),
    recut_map (U := diagram true) (V := diagram false) r (evaluator removal)⟩

end Film

end ExoticS4.Movie.SmoothSphericalCrossings.AntiparallelBigon
