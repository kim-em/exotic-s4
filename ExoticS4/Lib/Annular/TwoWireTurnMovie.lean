module

public import ExoticS4.Lib.Annular.MarkedFootBraid
public import ExoticS4.Lib.Annular.TwoWireBraidTest
public import ExoticS4.Lib.Annular.TwoWireCorner
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Projecting the transported two-wire bigon

In the parallel bigon coordinates, keep the first wire at the origin and both
normal markings horizontal. Record the second wire in horizontal position
and depth. A quadratic excursion gives a relative RII movie. A circuit
with the same framed endpoints has the opposite sign at the second crossing.
We use the two actual signs to select the signed cube in this chart
(F 720–723, 822–825, 1272–1283, 1541–1543).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.TwoWireTurnMovie

open scoped unitInterval Topology
open TwoWireCorner CategoryTheory Gl2 Gl2.Tangle

/-- Depth of the second wire during the removal (F 822–825). -/
def depth (s t : ℝ) := -(1 - s) * t * (1 - t)

/-- Horizontal position relative to the first wire (F 822–825). -/
def horizontal (s t : ℝ) := 1 + 16 / 3 * depth s t

/-- Material coordinate transverse to the displacement of the second wire
(F 820–824). -/
def transverse (w : ℝ × ℝ) := w.1 - (16 / 3) * w.2

/-- A smooth ambient shear, constant as a translation on each marked strip.
Its parameter is the actual displacement in depth (F 820–824). -/
def shear (d : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  let v := d * Real.smoothTransition (3 * transverse w - 1)
  (w.1 + (16 / 3) * v, w.2 + v)

/-- The entire deformation, including its dependence on the amount of
transport, is smooth (F 820–824). -/
theorem smooth_shear {n : ℕ∞} : ContDiff ℝ n (fun z : ℝ × (ℝ × ℝ) => shear z.1 z.2) := by
  dsimp only [shear, transverse]
  fun_prop

private theorem transverse_shear (d : ℝ) (w : ℝ × ℝ) :
    transverse (shear d w) = transverse w := by
  simp only [transverse, shear]
  ring

private theorem shear_add (d e : ℝ) (w : ℝ × ℝ) :
    shear e (shear d w) = shear (d + e) w := by
  rw [shear, transverse_shear]
  dsimp only [shear]
  ext <;> ring

/-- The inverse shear reverses the displacement. Both maps are smooth by
the same joint formula (F 820–824). -/
def transport (d : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := shear d
  invFun := shear (-d)
  left_inv w := by rw [shear_add]; simp [shear]
  right_inv w := by rw [shear_add]; simp [shear]
  continuous_toFun :=
    (smooth_shear (n := 0)).continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun :=
    (smooth_shear (n := 0)).continuous.comp (continuous_const.prodMk continuous_id)

/-- The transport is the identity on a neighbourhood of the first wire and
a pure translation on a neighbourhood of the second. Thus it transports
the framed germs, including both ordered normal directions (F 822–824). -/
theorem transport_strips (d : ℝ) (w : ℝ × ℝ) :
    (transverse w ≤ 1 / 3 → transport d w = w) ∧
    (2 / 3 ≤ transverse w → transport d w = (w.1 + (16 / 3) * d, w.2 + d)) := by
  constructor <;> intro h
  · simp [transport, shear, Real.smoothTransition.zero_of_nonpos (show 3 * transverse w - 1 ≤ 0 by
      linarith)]
  · simp [transport, shear, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * transverse w - 1 by
      linarith)]

/-- At every point of the corner the same ambient isotopy takes the two
original wires to the two independently projected positions (F 817–825). -/
theorem transport_wires (s t : ℝ) : transport (depth s t) (0,0) = (0,0) ∧
    transport (depth s t) (1,0) = (horizontal s t, depth s t) := by
  refine ⟨(transport_strips _ _).1 (by norm_num [transverse]), ?_⟩
  simpa only [horizontal, zero_add] using
    (transport_strips (depth s t) (1,0)).2 (by norm_num [transverse])

/-- The same physical second wire throughout the straightening (F 820–825). -/
def wire : C(I × I, ℂ) :=
  ⟨fun z => ⟨horizontal z.1 z.2, depth z.1 z.2⟩, by
    apply Complex.equivRealProdCLM.symm.continuous.comp (f := fun z : I × I =>
      (horizontal z.1 z.2, depth z.1 z.2))
    unfold horizontal depth
    fun_prop⟩

/-- The strands never collide, even at the singular projection (F 822–825). -/
theorem disjoint (z : I × I) : (0 : ℂ) ≠ wire z := by
  intro h
  have x : 0 = horizontal z.1 z.2 := congrArg Complex.re h
  have y : 0 = depth z.1 z.2 := congrArg Complex.im h
  simp [horizontal, ← y] at x

/-- The movie retains both ordered wires and both normal vectors through the
critical projection (F 820–825, 1541–1543). -/
def movie : C(I × I, Chart) := TwoWireCorner.read 0 wire disjoint 1 1

/-- The strands encoded by the coordinates really are zero and the quadratic wire
(F 822–825). -/
theorem movie_points (s t : I) : points (movie (s,t)) = (0, wire (s,t)) :=
  points_read 0 wire disjoint 1 1 (s,t)

private theorem flat {z : I × I} (h : wire z = 1) : movie z = base := by
  refine Prod.ext rfl (Prod.ext ?_ (funext fun i => ?_))
  · simp [movie, TwoWireCorner.read, h]
  · fin_cases i
    · apply Circle.ext
      simp [movie, TwoWireCorner.read, h]
    · rfl
    · rfl

/-- The flat end of the deformation and both time-boundary fibres are fixed
as marked configurations (F 822–825). -/
theorem movie_boundary (s t : I) (h : s = 1 ∨ t = 0 ∨ t = 1) : movie (s,t) = base := by
  apply flat
  rcases h with rfl | rfl | rfl <;> apply Complex.ext <;> simp [wire, horizontal, depth]

/-- Use the horizontal band for tangle time and the vertical band for the
RII deformation. Both cut orders parametrize one square of framed wires
(F 817–825). -/
def corner : C(I × I, Chart) := movie.comp ⟨Prod.swap, continuous_swap⟩

/-- The isotopy between the two orders of the cuts, relative to both
framed ends (F 817–825). -/
def cornerSlide := (LiftedBandCorner.slide (LiftedBandCorner.boundaryRoute false)
  (LiftedBandCorner.boundaryRoute true)).map corner

/-- Any two cut routes in this square have exactly the same three swept
angles. Thus the endpoint hypothesis of the two-wire flag interpolation is
automatic for every list of cuts in the physical corner (F 827–855). -/
theorem route_angles (p q : Path ((0, 0) : I × I) (1, 1)) (i : Fin 3) :
    Circle.angleChange (phase (p.map corner.continuous) i) =
      Circle.angleChange (phase (q.map corner.continuous) i) :=
  (homotopic_iff _ _).mp ⟨(LiftedBandCorner.slide p q).map corner⟩ i

/-- The first horizontal edge gives precisely the excursion; the other three
edges are stationary. Thus horizontal-first gives a bigon, and vertical-first
gives the crossingless product (F 817–825, 1272–1283). -/
theorem corner_edges (t : I) : corner (t,0) = movie (0,t) ∧
    corner (1,t) = base ∧ corner (0,t) = base ∧ corner (t,1) = base :=
  ⟨rfl, movie_boundary _ _ (Or.inr (Or.inr rfl)),
    movie_boundary _ _ (Or.inr (Or.inl rfl)), movie_boundary _ _ (Or.inl rfl)⟩

/-- At the initial face the two transverse crossings occur at exactly one
quarter and three quarters (F 822–825, 1272–1283). -/
theorem initial_crossings (t : ℝ) : horizontal 0 t = 0 ↔ t = 1 / 4 ∨ t = 3 / 4 := by
  have factor : horizontal 0 t = (t - 1 / 4) * (t - 3 / 4) * (16 / 3) := by
    unfold horizontal depth
    ring
  simp [factor, mul_eq_zero, sub_eq_zero]

/-- A smooth product-end clock. It equals the original clock throughout
the crossing and tangency region (F 720–723, 822–824). -/
def clock (t : ℝ) : ℝ :=
  t * Real.smoothTransition (16 * t - 1) + (1 - t) * Real.smoothTransition (16 * t - 14)

/-- The clock is smooth on the ambient real line (F 822–824). -/
theorem smooth_clock {n : ℕ∞} : ContDiff ℝ n clock := by
  unfold clock
  fun_prop

private theorem clock_initial {t : ℝ} (h : t ≤ 1 / 16) : clock t = 0 := by
  simp [clock, Real.smoothTransition.zero_of_nonpos (show 16 * t - 1 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 16 * t - 14 ≤ 0 by linarith)]

private theorem clock_final {t : ℝ} (h : 15 / 16 ≤ t) : clock t = 1 := by
  simp [clock, Real.smoothTransition.one_of_one_le (show 1 ≤ 16 * t - 1 by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ 16 * t - 14 by linarith)]

/-- The common crossing and tangency window retains its original clock (F 1272–1283). -/
theorem clock_middle {t : ℝ} (h : t ∈ Set.Icc (1 / 8) (7 / 8)) : clock t = t := by
  simp [clock, Real.smoothTransition.one_of_one_le (show 1 ≤ 16 * t - 1 by linarith [h.1]),
    Real.smoothTransition.zero_of_nonpos (show 16 * t - 14 ≤ 0 by linarith [h.2])]

/-- The end-collaring clock preserves the interval (F 822–824). -/
theorem clock_range (t : I) : clock t ∈ Set.Icc (0 : ℝ) 1 := by
  have a := t.property.1
  have b := sub_nonneg.mpr t.property.2
  refine ⟨add_nonneg (mul_nonneg a (Real.smoothTransition.nonneg _))
    (mul_nonneg b (Real.smoothTransition.nonneg _)), ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (16 * t - 1)) a
  have h₂ := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (16 * t - 14)) b
  unfold clock
  linarith

/-- Collaring either parameter uses the same smooth real clock (F 822–824). -/
def clockI : C(I, I) := ⟨fun t => ⟨clock t, clock_range t⟩,
  by apply Continuous.subtype_mk; unfold clock; fun_prop⟩

/-- The entire square with product end collars and smooth sheet transport
(F 720–723, 817–825). -/
def collaredCorner := corner.comp (clockI.prodMap clockI)

/-- Both physical end collars are exactly stationary at every deformation
time. The projected critical events are all in the unchanged central band
(F 822–824, 1272–1283). -/
theorem collared_ends (s t : I) (h : (t : ℝ) ≤ 1 / 16 ∨ 15 / 16 ≤ (t : ℝ)) :
    collaredCorner (t,s) = base := by
  change movie (clockI s, clockI t) = base
  rcases h with h | h
  · exact movie_boundary _ _ (.inr (.inl (Subtype.ext (clock_initial h))))
  · exact movie_boundary _ _ (.inr (.inr (Subtype.ext (clock_final h))))

/-- Reparametrization creates no extra crossings or crossing signs. On the
two outer regions its value stays strictly outside the two roots
(F 822–825, 1272–1283). -/
theorem collared_crossings (t : I) : horizontal 0 (clock t) = 0 ↔
    (t : ℝ) = 1 / 4 ∨ (t : ℝ) = 3 / 4 := by
  rw [initial_crossings]
  by_cases left : (t : ℝ) < 1 / 8
  · have h : clock t ≤ (t : ℝ) := by
      simp only [clock, Real.smoothTransition.zero_of_nonpos (show 16*(t : ℝ)-14 ≤ 0 by linarith),
        mul_zero, add_zero]
      simpa using mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) t.property.1
    constructor <;> rintro (h' | h') <;> exfalso <;> linarith
  by_cases right : (7 / 8 : ℝ) < t
  · have h : (t : ℝ) ≤ clock t := by
      simp only [clock, Real.smoothTransition.one_of_one_le (show 1 ≤ 16*(t : ℝ)-1 by linarith),
        mul_one, le_add_iff_nonneg_right]
      exact mul_nonneg (sub_nonneg.mpr t.property.2) (Real.smoothTransition.nonneg _)
    constructor <;> rintro (h' | h') <;> exfalso <;> linarith
  rw [clock_middle ⟨le_of_not_gt left, le_of_not_gt right⟩]

/-- After the tangency there are no projected crossings anywhere in the
movie (F 1272–1283). -/
theorem after_tangency (s t : I) (h : 1 / 4 < (s : ℝ)) : 0 < horizontal s t := by
  have side := mul_nonneg (sub_nonneg.mpr s.property.2) (sq_nonneg (2 * (t : ℝ) - 1))
  unfold horizontal depth
  nlinarith

/-- A single quadratic tangency removes both crossings. Its depth is nonzero
and its displacement in movie time unfolds the tangency (F 1272–1283). -/
theorem tangency (t : ℝ) : horizontal (1 / 4) t = (2 * t - 1) ^ 2 ∧
    depth (1 / 4) (1 / 2) = -3 / 16 ∧
    deriv (fun s => horizontal s (1 / 2)) (1 / 4) = 4 / 3 := by
  refine ⟨by unfold horizontal depth; ring, by norm_num [depth], ?_⟩
  convert (by fun_prop : DifferentiableAt ℝ (fun s : ℝ => s) (1 / 4)).hasDerivAt.const_mul (4 / 3)
    |>.deriv using 1 <;> simp [horizontal, depth]
  ring

private theorem velocity (t : ℝ) : deriv (horizontal 0) t = (16 / 3) * (2 * t - 1) := by
  unfold horizontal depth
  simp only [sub_zero, neg_mul, one_mul]
  convert (((hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))).neg
    |>.const_mul (16 / 3) |>.const_add 1).deriv using 1 <;> simp
  ring

/-- The first crossing is positive, the second negative in the
(horizontal, time) orientation. The signed chart can thus be selected from
the projection itself (F 822–825, 1272–1283). -/
theorem initial_signs :
    deriv (horizontal 0) (1 / 4) * depth 0 (1 / 4) = 1 / 2 ∧
    deriv (horizontal 0) (3 / 4) * depth 0 (3 / 4) = -1 / 2 := by
  norm_num [velocity, depth]

/-- The smooth end collars preserve both measured crossing determinants,
including the horizontal velocity (F 822–825, 1272–1283). -/
theorem collared_signs :
    let sign := fun t : ℝ => deriv (fun u => horizontal 0 (clock u)) t * depth 0 (clock t)
    sign (1 / 4) = 1 / 2 ∧ sign (3 / 4) = -1 / 2 := by
  have unchanged (t : ℝ) (h : t ∈ Set.Ioo (1 / 8) (7 / 8)) :
      deriv (fun u => horizontal 0 (clock u)) t * depth 0 (clock t) =
        deriv (horizontal 0) t * depth 0 t := by
    have same : (fun u => horizontal 0 (clock u)) =ᶠ[nhds t] horizontal 0 :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds h) fun _ hu =>
        congrArg (horizontal 0) (clock_middle ⟨hu.1.le, hu.2.le⟩)
    rw [same.deriv_eq, clock_middle ⟨h.1.le, h.2.le⟩]
  exact ⟨(unchanged _ (by constructor <;> norm_num)).trans initial_signs.1,
    (unchanged _ (by constructor <;> norm_num)).trans initial_signs.2⟩

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- Both projections have a positive first crossing. At the second crossing the
measured determinant selects the corresponding oriented smoothing in the
parallel bigon chart (F 1272–1283, 1541–1543). -/
def readBigon (second : {d : ℝ // d ≠ 0}) : Diagram P k Bool :=
  if 0 < second.val then TwoWireBraidTest.fullTwist else ReidemeisterDiagram.parallelBigon

/-- Measured determinant at the later crossing of the excursion (F 1272–1283). -/
def secondSign : {d : ℝ // d ≠ 0} :=
  ⟨deriv (horizontal 0) (3 / 4) * depth 0 (3 / 4), by rw [initial_signs.2]; norm_num⟩

/-- The signed projection of the quadratic excursion reduces by the parallel
RII movie (F 1272–1283). -/
def remove : Cx.HEquiv (readBigon (P := P) (k := k) secondSign).complex
    (Cx.single FoamCat.swapArcs 0) := by
  simp only [readBigon, secondSign, initial_signs.2,
    ite_eq_right (by norm_num : ¬ (0 : ℝ) < -1 / 2)]
  exact FoamCat.parallelEquiv

open RadialClosure in
/-- Transporting the marked product cut along this calculated removal and
back in any presented exterior gives the direct marked cylinder up to foam
homotopy (F 1539–1545). -/
theorem marked_reduction {E : Type} (H : DiagramContext P k Bool (E ⊕ Unit)) :
    let e := H.mapHEquiv (X := readBigon secondSign) (Y := ReidemeisterDiagram.r2Strands)
      remove
    let S := Cx.mapNatTrans (closedSlideNat (P := P) (k := k) (B := E))
    Cx.Homotopic (((Cx.map (subdivideFoot true ⋙ close)).map e.hom ≫ S.app _) ≫
      (Cx.map (subdivideFoot false ⋙ close)).map e.inv) (S.app _) :=
  footSlide_transport_ends _

/-- Reindex the two actual ends of the moving bigon. The marked foot is
the second crossing strand itself (F 817–825, 1541–1543). -/
def markSecond : DiagramContext P k Bool (Unit ⊕ Unit) :=
  .close ⟨Sum.elim (fun _ => false) (fun _ => true), by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> first | rfl | contradiction⟩ .hole

open RadialClosure in
/-- The preceding reduction acts with the moving wire at the foot. The
marked boundary has precisely the two original wires (F 822–825). -/
theorem moving_foot_reduction :
    let e := (markSecond (P := P) (k := k)).mapHEquiv
      (X := readBigon secondSign) (Y := ReidemeisterDiagram.r2Strands) remove
    let S := Cx.mapNatTrans (closedSlideNat (P := P) (k := k) (B := Unit))
    Cx.Homotopic (((Cx.map (subdivideFoot true ⋙ close)).map e.hom ≫ S.app _) ≫
      (Cx.map (subdivideFoot false ⋙ close)).map e.inv) (S.app _) :=
  marked_reduction markSecond

/-- In the same parallel chart the circuit's second crossing is positive.
Its cube admits no reduction to any crossingless end (F 822–825, 1541–1543). -/
theorem circuit_obstruction [Nontrivial R] (X : FoamCat P k Bool) (t : I) (ht : (t : ℝ) = 3 / 4) :
    ¬ Nonempty (Cx.HEquiv (readBigon (P := P) (k := k)
      ⟨deriv (fun r : ℝ => Real.cos (2 * Real.pi * r)) t * (points (circuit t)).2.im, by
        rw [circuit_crossing_sign t ((circuit_crossings t).mpr (Or.inr ht))]
        positivity⟩).complex
        (Cx.single X 0)) := by
  have sign : 0 < deriv (fun r : ℝ => Real.cos (2 * Real.pi * r)) t * (points (circuit t)).2.im :=
    by
      rw [circuit_crossing_sign t ((circuit_crossings t).mpr (Or.inr ht))]
      positivity
  simp only [readBigon, ite_eq_left sign]
  exact TwoWireBraidTest.no_flat_reduction X

end ExoticS4.Annular.TwoWireTurnMovie
