import ExoticS4.Paper.Manifold.GenusTwoSurface
import ExoticS4.Lib.Gluing.TorusPairDisk
import ExoticS4.Lib.Annular.MeridionalSlabs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cuff annulus cut by the three real seams

For the thickened-pants test of F l.254–266 and X l.4030–4055, take the compact
planar pants with holes at zero and one. Its real locus cuts it into the upper
and lower chambers. Use radius about zero and the interval depth as normal
coordinates. The same movie on the negative and middle real intervals makes
the two cups. The interval beyond the second hole misses the entire lift.
-/

noncomputable section

namespace ExoticS4.PantsCuffMovie

open KnotBar.StandardMarking Set
open scoped Topology unitInterval ContDiff

/-- Movie time agrees with ordinary time at the minimum and stops in an output
collar so the two outgoing circles are product-framed (F l.197–207, 245–250). -/
def clock (t : ℝ) : ℝ :=
  1 - (1 - t) * (1 - Real.smoothTransition (8 * t - 5))

/-- Height of the cup in radial coordinates before straightening the output
collar (F l.249–253). -/
def cupHeight (r : ℝ) : ℝ := 1 / 2 + 128 * (r - 7 / 16) ^ 2

/-- The first and second coordinates read the radial cup and the page depth.
Only the positive centre of the disk collapse meets this family (F l.220–228). -/
def coordinates (t r h : ℝ) : E2 := !₂[2 + cupHeight r - clock t, 4 * (h - 3 / 4)]

/-- The movie lives on the product of movie time with the thickened compact
pants (F l.237–250). -/
abbrev Movie := I × ↥compactPants × I

/-- The clock is unchanged around the transverse birth (F l.245–250). -/
theorem clock_early {t : ℝ} (ht : t ≤ 5 / 8) : clock t = t := by
  simp [clock, Real.smoothTransition.zero_of_nonpos (show 8 * t - 5 ≤ 0 by linarith)]

/-- The outgoing collar is stationary (F l.237–250). -/
theorem clock_late {t : ℝ} (ht : 3 / 4 ≤ t) : clock t = 1 := by
  simp [clock, Real.smoothTransition.one_of_one_le (show 1 ≤ 8 * t - 5 by linarith)]

private theorem clock_le_one (t : I) : clock t ≤ 1 := by
  exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr t.property.2)
    (sub_nonneg.mpr (Real.smoothTransition.le_one _)))

@[fun_prop] private theorem continuous_clock : Continuous clock :=
  continuous_const.sub ((continuous_const.sub continuous_id).mul (continuous_const.sub
    (Real.smoothTransition.continuous.comp ((continuous_const.mul continuous_id).sub
      continuous_const))))

private theorem continuous_coordinates :
    Continuous fun x : ℝ × ℝ × ℝ => coordinates x.1 x.2.1 x.2.2 := by
  exact (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isInducing.continuous_iff.mpr
    (continuous_pi <| Fin.forall_fin_two.mpr ⟨
      (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ =>
        2 + (1 / 2 + 128 * (x.2.1 - 7 / 16) ^ 2) - clock x.1),
      (by fun_prop : Continuous fun x : ℝ × ℝ × ℝ => 4 * (x.2.2 - 3 / 4))⟩)

/-- Read the normal disk at a point of the actual pants movie (F l.220–228). -/
def normalDisk : C(Movie, E2) where
  toFun x := coordinates x.1 ‖(x.2.1 : ℂ)‖ x.2.2
  continuous_toFun := continuous_coordinates.comp (f :=
    fun x : Movie => ((x.1 : ℝ), ‖(x.2.1 : ℂ)‖, (x.2.2 : ℝ)))
    (show Continuous (fun x : Movie => ((x.1 : ℝ), ‖(x.2.1 : ℂ)‖, (x.2.2 : ℝ))) by
      fun_prop)

/-- The cuff movie with the pulled-back normal framing (F l.245–250). -/
def annulus : SurfaceData Movie := TorusPairDisk.surface.pullback normalDisk

/-- The Thom path of the full annulus, available before choosing either
occupied seam (F l.220–228, 943–960). -/
def lift (T : ThomModel) : FramedLift T annulus :=
  (TorusPairDisk.lift T).pullback normalDisk

/-- The two opposite normal centers of the disk used in the lifted movies (F 220–228). -/
theorem mem_pair {z : E2} : z ∈ torusPoints 1 ↔
    z 1 = 0 ∧ (z 0 = 1 ∨ z 0 = 2) := by
  exact and_congr_right fun _ =>
    ⟨fun ⟨m, hm, hn, he⟩ => (show m = 1 ∨ m = 2 by omega).elim
      (fun h => Or.inl (by simpa [h] using he)) (fun h => Or.inr (by simpa [h] using he)),
      fun h => h.elim (fun e => ⟨1, by decide, by decide, by simpa using e⟩)
        (fun e => ⟨2, by decide, by decide, by simpa using e⟩)⟩

private theorem first_ne_one (t : I) (r : ℝ) : 2 + cupHeight r - clock t ≠ 1 := by
  exact fun h => (by nlinarith [clock_le_one t, sq_nonneg (r - 7 / 16)] :
    2 + (1 / 2 + 128 * (r - 7 / 16) ^ 2) - clock t ≠ 1) h

/-- On the entire movie the zero set is the radial cup graph at fixed depth
(F l.245–250, 263–266). -/
theorem mem_annulus (x : Movie) : x ∈ annulus.carrier ↔
    (x.2.2 : ℝ) = 3 / 4 ∧ cupHeight ‖(x.2.1 : ℂ)‖ = clock x.1 := by
  exact (mem_pair (z := normalDisk x)).trans (show
    (4 * ((x.2.2 : ℝ) - 3 / 4) = 0 ∧
      (2 + cupHeight ‖(x.2.1 : ℂ)‖ - clock x.1 = 1 ∨
       2 + cupHeight ‖(x.2.1 : ℂ)‖ - clock x.1 = 2)) ↔ _ by
      grind [first_ne_one])

/-- The radial support of the two outgoing circles (F l.245–250). -/
theorem height_eq_one (r : ℝ) : cupHeight r = 1 ↔ r = 3 / 8 ∨ r = 1 / 2 := by
  exact (show 1 / 2 + 128 * (r - 7 / 16) ^ 2 = 1 ↔ _ by
    constructor <;> grind)

/-- In the output collar the two actual parallels have depths and radii
independent of time (F l.237–250). -/
theorem output {x : Movie} (ht : 3 / 4 ≤ (x.1 : ℝ)) : x ∈ annulus.carrier ↔
    (x.2.2 : ℝ) = 3 / 4 ∧ (‖(x.2.1 : ℂ)‖ = 3 / 8 ∨ ‖(x.2.1 : ℂ)‖ = 1 / 2) := by
  rw [mem_annulus, clock_late ht, height_eq_one]

/-- Near the unique minimum in each radial section the sheet is the standard
quadratic cup at fixed depth (F l.245–253). -/
theorem early_section {x : Movie} (ht : (x.1 : ℝ) ≤ 5 / 8) : x ∈ annulus.carrier ↔
    (x.2.2 : ℝ) = 3 / 4 ∧ (x.1 : ℝ) = 1 / 2 + 128 * (‖(x.2.1 : ℂ)‖ - 7 / 16) ^ 2 := by
  simp only [mem_annulus, clock_early ht, cupHeight, eq_comm (a := (x.1 : ℝ))]

private theorem disk_path_off (T : ThomModel) (s : I) (x : Movie)
    (off : 9 / 4 ≤ 2 + cupHeight ‖(x.2.1 : ℂ)‖ - clock x.1 ∨
      1 / 4 ≤ |4 * ((x.2.2 : ℝ) - 3 / 4)|) : (lift T).path (s, x) = T.zero := by
  exact TorusPairDisk.lift_path_off T s (normalDisk x) (fun h => off.elim
    (fun hr => (by linarith [(abs_lt.mp h.1).2] : ¬ 9 / 4 ≤ (normalDisk x) 0) hr)
    (fun hd => hd.not_gt h.2))

/-- The input collar has the constant null lift on every point (F l.220–228). -/
theorem input_path (T : ThomModel) (s : I) (x : Movie) (ht : (x.1 : ℝ) ≤ 1 / 8) :
    (lift T).path (s, x) = T.zero := by
  exact disk_path_off T s x (Or.inl (by
    rw [clock_early (by linarith)]
    unfold cupHeight
    nlinarith [sq_nonneg (‖(x.2.1 : ℂ)‖ - 7 / 16)]))

private theorem far_height {r : ℝ} (hr : r ≤ 1 / 3 ∨ 2 / 3 ≤ r) : 5 / 4 ≤ cupHeight r := by
  exact show 5 / 4 ≤ 1 / 2 + 128 * (r - 7 / 16) ^ 2 from by
    rcases hr with lo | hi <;> nlinarith [sq_nonneg (r - 1 / 3), sq_nonneg (r - 2 / 3)]

/-- All lift times are stationary near the boundary of the pants and at the
two depth ends. In particular the unused seam beyond the second hole has
the empty lift throughout (F l.220–228, 943–960). -/
theorem exterior_path (T : ThomModel) (s : I) (x : Movie)
    (off : (‖(x.2.1 : ℂ)‖ ≤ 1 / 3 ∨ 2 / 3 ≤ ‖(x.2.1 : ℂ)‖) ∨
      1 / 4 ≤ |4 * ((x.2.2 : ℝ) - 3 / 4)|) : (lift T).path (s, x) = T.zero := by
  exact disk_path_off T s x (off.imp_left fun h => by linarith [far_height h, clock_le_one x.1])

/-- Every angular ray meets the compact pants through the full cuff collar
used in the movie (F l.254–266). -/
theorem mem_pants_of_radius {z : ℂ} (lo : 1 / 4 ≤ ‖z‖) (hi : ‖z‖ ≤ 3 / 4) :
    z ∈ compactPants := by
  exact ⟨lo, by linarith [norm_sub_norm_le (1 : ℂ) z, norm_sub_rev z (1 : ℂ), norm_one (α := ℂ)],
    by linarith⟩

/-- The common boundary of the upper and lower half-pants consists of
these three disjoint real intervals (F l.254–266, X l.4030–4035). -/
theorem real_mem_pants (r : ℝ) : (r : ℂ) ∈ compactPants ↔
    r ∈ Icc (-2) (-(1 / 4)) ∨ r ∈ Icc (1 / 4) (3 / 4) ∨ r ∈ Icc (5 / 4) 2 := by
  simp only [compactPants, mem_ofPred_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, le_abs, abs_le, mem_Icc]
  grind

/-- The movie times on the two branches of the radial cup share the signed
parameter `u` about the tip (F l.245–253). -/
def movieTime (u : ℝ) : ℝ := (1 + u ^ 2) / 2

private def offset (t : ℝ) : ℝ := Real.sqrt ((clock t - 1 / 2) / 128)

/-- Signed radius along the cup. The two branches join at radius 7/16
(F l.245–253). -/
def radius (u : ℝ) : ℝ :=
  7 / 16 + if u ≤ 0 then -offset (movieTime u) else offset (movieTime u)

private theorem time_bounds {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    1 / 2 ≤ movieTime u ∧ movieTime u ≤ 1 := by
  exact ⟨by dsimp [movieTime]; nlinarith [sq_nonneg u],
    by dsimp [movieTime]; nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (show 0 ≤ 1 + u by
      linarith [hu.1])]⟩

private theorem clock_ge {t : ℝ} (ht : t ≤ 1) : t ≤ clock t := by
  exact (show t ≤ 1 - (1 - t) * (1 - Real.smoothTransition (8 * t - 5)) by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (Real.smoothTransition.nonneg (8 * t - 5))])

private theorem offset_sq {t : ℝ} (lo : 1 / 2 ≤ t) (hi : t ≤ 1) :
    offset t ^ 2 = (clock t - 1 / 2) / 128 := by
  exact Real.sq_sqrt (by linarith [clock_ge hi])

private theorem radius_sq {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    (radius u - 7 / 16) ^ 2 = (clock (movieTime u) - 1 / 2) / 128 := by
  simpa [radius, apply_ite (fun w : ℝ => w ^ 2)] using
    offset_sq (time_bounds hu).1 (time_bounds hu).2

private theorem radius_bounds {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    3 / 8 ≤ radius u ∧ radius u ≤ 1 / 2 := by
  have h := clock_le_one (⟨movieTime u, by linarith [(time_bounds hu).1],
    (time_bounds hu).2⟩ : I)
  exact (by change clock (movieTime u) ≤ 1 at h; constructor <;>
    nlinarith [radius_sq hu, sq_nonneg (radius u - 3 / 8), sq_nonneg (radius u - 1 / 2)])

private theorem continuous_offset_time : Continuous (fun u => offset (movieTime u)) := by
  unfold offset movieTime
  fun_prop

@[fun_prop] private theorem continuous_radius : Continuous radius := by
  exact continuous_const.add (continuous_offset_time.neg.if_le continuous_offset_time
    continuous_id continuous_const (fun x (hx : x = 0) => by
      norm_num [hx, offset, movieTime, clock_early (show (1 / 2 : ℝ) ≤ 5 / 8 by norm_num)]))

/-- The signed interval across the annulus. Zero is the cup tip and the
endpoints lie on the two different outgoing circles (F l.245–253). -/
abbrev Across := Icc (-1 : ℝ) 1

private theorem polar_norm (a : Circle) (u : Across) :
    ‖((radius u : ℝ) : ℂ) * a‖ = radius u := by
  simp [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ radius u by
    linarith [(radius_bounds u.property).1])]

/-- Angular and signed radial coordinates in the physical movie
(F l.245–253, 263–266). -/
def point (a : Circle) (u : Across) : Movie :=
  (⟨movieTime u, by linarith [(time_bounds u.property).1], (time_bounds u.property).2⟩,
    ⟨((radius u : ℝ) : ℂ) * a, mem_pants_of_radius
      (by rw [polar_norm]; linarith [(radius_bounds u.property).1])
      (by rw [polar_norm]; linarith [(radius_bounds u.property).2])⟩,
    ⟨3 / 4, by norm_num, by norm_num⟩)

private theorem point_mem (a : Circle) (u : Across) : point a u ∈ annulus.carrier := by
  exact (mem_annulus _).mpr ⟨rfl, by
    change cupHeight ‖((radius u : ℝ) : ℂ) * a‖ = clock (movieTime u)
    rw [polar_norm, cupHeight, radius_sq u.property]
    ring⟩

private theorem radius_lt_mid {u : Across} : radius u < 7 / 16 ↔ (u : ℝ) < 0 := by
  have hp (hn : (u : ℝ) ≠ 0) : 0 < offset (movieTime u) := Real.sqrt_pos.mpr (by
    nlinarith [clock_ge (time_bounds u.property).2, sq_pos_of_ne_zero hn,
      show movieTime u = (1 + (u : ℝ) ^ 2) / 2 from rfl])
  rcases lt_trichotomy (u : ℝ) 0 with hn | hz | hn
  · simp [radius, hn.le, hp hn.ne, hn]
  · norm_num [hz, radius, offset, movieTime, clock, Real.smoothTransition.zero_of_nonpos (by
      norm_num : (-1 : ℝ) ≤ 0)]
  · simp [radius, hn.not_ge, hn.not_gt, (hp hn.ne').not_gt]

private theorem point_injective : Function.Injective (Function.uncurry point) := by
  rintro ⟨a, u⟩ ⟨b, v⟩ h
  have ht : movieTime u = movieTime v := congrArg (fun x : Movie => (x.1 : ℝ)) h
  have hc : ((radius u : ℝ) : ℂ) * a = ((radius v : ℝ) : ℂ) * b :=
    congrArg (fun x : Movie => (x.2.1 : ℂ)) h
  have hr : radius u = radius v := (polar_norm a u).symm.trans
    ((congrArg norm hc).trans (polar_norm b v))
  have hs : (u : ℝ) < 0 ↔ (v : ℝ) < 0 := radius_lt_mid.symm.trans (hr ▸ radius_lt_mid)
  have he : (u : ℝ) ^ 2 = (v : ℝ) ^ 2 := by unfold movieTime at ht; linarith
  have huv : u = v := Subtype.ext (by rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with e | e <;> grind)
  subst v
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (show radius u ≠ 0 by linarith [(radius_bounds u.property).1])) hc)) rfl

private theorem radial_preimage (t : I) (r : ℝ) (h : cupHeight r = clock t) :
    ∃ u : Across, movieTime u = t ∧ radius u = r := by
  have lo : 1 / 2 ≤ (t : ℝ) := by
    by_contra! ht
    rw [clock_early (by linarith)] at h
    dsimp [cupHeight] at h
    nlinarith [sq_nonneg (r - 7 / 16)]
  let v := Real.sqrt (2 * (t : ℝ) - 1)
  have hv : v ^ 2 = 2 * (t : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv1 : v ≤ 1 := by nlinarith [t.property.2, sq_nonneg (v - 1)]
  have hoff : offset t = |r - 7 / 16| := by
    unfold offset
    rw [← h, cupHeight, show (1 / 2 + 128 * (r - 7 / 16) ^ 2 - 1 / 2) / 128 =
        (r - 7 / 16) ^ 2 by ring, Real.sqrt_sq_eq_abs]
  by_cases hr : r ≤ 7 / 16
  · have ht : movieTime (-v) = t := by dsimp [movieTime]; nlinarith
    exact ⟨⟨-v, by constructor <;> linarith⟩, ht, by
      simp [radius, neg_nonpos.mpr hv0, ht, hoff, abs_of_nonpos (sub_nonpos.mpr hr)]⟩
  · have ht : movieTime v = t := by dsimp [movieTime]; linarith
    have hvp : 0 < v := by
      by_contra! hn
      have he : (t : ℝ) = 1 / 2 := by nlinarith [show v = 0 by linarith]
      rw [he, clock_early (by norm_num)] at h
      unfold cupHeight at h
      nlinarith [sq_pos_of_pos (sub_pos.mpr (lt_of_not_ge hr))]
    exact ⟨⟨v, by constructor <;> linarith⟩, ht, by
      simp [radius, hvp.not_ge, ht, hoff, abs_of_pos (sub_pos.mpr (lt_of_not_ge hr))]⟩

private theorem point_surjective (x : Movie) (hx : x ∈ annulus.carrier) :
    ∃ p : Circle × Across, point p.1 p.2 = x := by
  obtain ⟨hd, hg⟩ := (mem_annulus _).mp hx
  obtain ⟨u, ht, hr⟩ := radial_preimage _ _ hg
  let z : ℂ := x.2.1
  have hz : 0 < ‖z‖ := by change 0 < ‖(x.2.1 : ℂ)‖; linarith [(radius_bounds u.property).1]
  let a : Circle := ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    simp [hz.ne'])⟩
  refine ⟨(a, u), Prod.ext (Subtype.ext ht) (Prod.ext (Subtype.ext ?_) (Subtype.ext hd.symm))⟩
  change (radius u : ℂ) * (z / (‖z‖ : ℂ)) = z
  rw [hr]
  exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hz.ne')

private theorem continuous_point : Continuous (Function.uncurry point) := by
  unfold Function.uncurry point movieTime
  fun_prop

/-- The support of this particular lifted filling is the compact annulus
itself (F l.245–250). The angular coordinate records the physical ray in the pants. -/
def parametrization : Circle × Across ≃ₜ ↥annulus.carrier :=
  let f (p : Circle × Across) : ↥annulus.carrier := ⟨point p.1 p.2, point_mem _ _⟩
  let h : Function.Bijective f := ⟨fun _ _ eq => point_injective (congrArg Subtype.val eq),
    fun x => (point_surjective x x.property).imp fun _ eq => Subtype.ext eq⟩
  (Equiv.ofBijective f h).toHomeomorphOfContinuousClosed
    (continuous_point.subtype_mk _) (continuous_point.subtype_mk _).isClosedMap

/-- The two real longitudes of a cuff are the signed cut positions (F 378–385). -/
theorem circle_im_zero (a : Circle) :
    (a : ℂ).im = 0 ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro hi
    have hs : (a : ℂ).re ^ 2 = (1 : ℝ) ^ 2 := by
      simpa [a.norm_coe, hi] using (Complex.sq_norm_sub_sq_im (a : ℂ)).symm
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).imp
      (fun e => Subtype.ext (Complex.ext e hi))
      (fun e => Subtype.ext (Complex.ext e (by simp [hi])))
  · rintro (rfl | rfl) <;> simp

/-- The complete real cut meets the parametrized annulus in exactly two
intervals, one at each of the two displayed angles (F l.254–266). -/
theorem point_on_cut (a : Circle) (u : Across) :
    ((point a u).2.1 : ℂ).im = 0 ↔ a = 1 ∨ a = -1 := by
  exact (show (((radius u : ℝ) : ℂ) * a).im = 0 ↔ (a : ℂ).im = 0 by
    simp [Complex.mul_im, show radius u ≠ 0 by linarith [(radius_bounds u.property).1]]).trans
    (circle_im_zero a)

/-- The two intervals lie on the middle and negative seams, respectively.
Their ordered endpoints are the two parallel cuff circles (F l.254–266). -/
theorem occupied_seams (u : Across) :
    ((point 1 u).2.1 : ℂ).re ∈ Icc (1 / 4) (3 / 4) ∧
    ((point (-1) u).2.1 : ℂ).re ∈ Icc (-2) (-(1 / 4)) := by
  simp only [point, Circle.coe_one, mul_one, Complex.ofReal_re, Circle.coe_neg,
    mul_neg, Complex.neg_re, mem_Icc]
  constructor <;> constructor <;>
    linarith [(radius_bounds u.property).1, (radius_bounds u.property).2]

/-- The occupied radial collar seen at an arbitrary angle in either chamber
(F l.254–266). Its central rays have angles `1` and `-1`. -/
abbrev RadialMovie := I × Icc (1 / 4 : ℝ) (3 / 4) × I

private theorem norm_on_ray (a : Circle) (r : Icc (1 / 4 : ℝ) (3 / 4)) :
    ‖((r : ℝ) : ℂ) * a‖ = r := by
  simp [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (r : ℝ) by linarith [r.property.1])]

/-- Place the radial coordinates in the compact pants, retaining the movie
time and page depth (F l.254–266, 943–960). -/
def ray (a : Circle) : C(RadialMovie, Movie) where
  toFun x := (x.1, ⟨((x.2.1 : ℝ) : ℂ) * a, mem_pants_of_radius
    (by rw [norm_on_ray]; exact x.2.1.property.1)
    (by rw [norm_on_ray]; exact x.2.1.property.2)⟩, x.2.2)
  continuous_toFun := by fun_prop

private theorem disk_on_ray (a : Circle) (x : RadialMovie) :
    normalDisk (ray a x) = coordinates x.1 x.2.1 x.2.2 := by
  exact congrArg (fun r => coordinates x.1 r x.2.2) (norm_on_ray a x.2.1)

/-- Every normal germ, collapse value and lift time on both occupied cuts
is the pullback of the *same* disk value. Varying the angular parameter
through either bank preserves all three (F l.223–228, 943–960). -/
theorem read_ray (T : ThomModel) (a : Circle) (x : RadialMovie) (s : I) :
    annulus.f (ray a x) = torusGerm (coordinates x.1 x.2.1 x.2.2) ∧
    (lift T).collapse (ray a x) = (TorusPairDisk.lift T).collapse (coordinates x.1 x.2.1 x.2.2) ∧
    (lift T).path (s, ray a x) = (TorusPairDisk.lift T).path (s, coordinates x.1 x.2.1 x.2.2) := by
  exact ⟨congrArg torusGerm (disk_on_ray a x),
    congrArg (TorusPairDisk.lift T).collapse (disk_on_ray a x),
    congrArg (fun z => (TorusPairDisk.lift T).path (s, z)) (disk_on_ray a x)⟩

private theorem cupHeight_derivative (r : ℝ) : HasDerivAt cupHeight (256 * (r - 7 / 16)) r := by
  exact (show HasDerivAt cupHeight _ r from
    (((((hasDerivAt_id r).sub_const (7 / 16)).pow 2).const_mul 128).const_add (1 / 2))).congr_deriv
      (by simp; ring)

private theorem radial_derivative (t r h : ℝ) (onSheet : cupHeight r = clock t) :
    HasDerivAt (fun w => torusGerm (coordinates t w h) 0)
      (256 * (r - 7 / 16) * Real.pi) r := by
  have hd := (((((cupHeight_derivative r).const_add 2).sub_const (clock t)).mul_const
    Real.pi).sin)
  change HasDerivAt (fun w => Real.sin ((2 + cupHeight w - clock t) * Real.pi)) _ r
  simpa only [onSheet, add_sub_cancel_right, Real.cos_two_pi, one_mul] using hd

/-- The actual normal map in the output collar has opposite radial
derivatives on the two parallels; its depth derivative is positive at both.
These are the product normal coordinates used at either cup (F l.237–253). -/
theorem output_framings {t : ℝ} (ht : 3 / 4 ≤ t) (h r : ℝ) :
    HasDerivAt (fun w => torusGerm (coordinates t w h) 0) (-16 * Real.pi) (3 / 8) ∧
    HasDerivAt (fun w => torusGerm (coordinates t w h) 0) (16 * Real.pi) (1 / 2) ∧
    HasDerivAt (fun d => torusGerm (coordinates t r d) 1) 4 h := by
  refine ⟨?_, ?_, ?_⟩
  · convert radial_derivative t (3 / 8) h (by norm_num [cupHeight, clock_late ht]) using 1
    ring
  · convert radial_derivative t (1 / 2) h (by norm_num [cupHeight, clock_late ht]) using 1
    ring
  · exact (((hasDerivAt_id h).sub_const (3 / 4)).const_mul 4).congr_deriv (by norm_num)

/-- In radial coordinates the full normal equation is smooth, including
at the transition to the product collar (F l.245–250, 381–384). -/
theorem smooth_normal : ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ =>
    torusGerm (coordinates x.1 x.2.1 x.2.2)) := by
  apply contDiff_torusGerm.comp
  refine contDiff_euclidean.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · change ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => 2 + cupHeight x.2.1 - clock x.1)
    have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    unfold clock cupHeight
    fun_prop
  · change ContDiff ℝ ∞ (fun x : ℝ × ℝ × ℝ => 4 * (x.2.2 - 3 / 4))
    fun_prop

private theorem seam_height (u : Across) (θ : ℝ) :
    ((point (Circle.exp θ) u).2.1 : ℂ).im = radius u * Real.sin θ := by
  simp [point, Circle.coe_exp, Complex.exp_mul_I, Complex.mul_im, ← Complex.ofReal_sin]

/-- The real seam height has nonzero derivative across both cut arcs,
including the cup minima (F l.223–228, 381–384). -/
theorem cut_transverse (u : Across) :
    HasDerivAt (fun θ => ((point (Circle.exp θ) u).2.1 : ℂ).im) (radius u) 0 ∧
    HasDerivAt (fun θ => ((point (Circle.exp θ) u).2.1 : ℂ).im) (-radius u) Real.pi ∧
    0 < radius u := by
  simp only [seam_height]
  exact ⟨by simpa using (Real.hasDerivAt_sin 0).const_mul (radius u),
    by simpa using (Real.hasDerivAt_sin Real.pi).const_mul (radius u),
    by linarith [(radius_bounds u.property).1]⟩

open Annular.MeridionalCut

/-- Each vertex sheet is a rectangle with the cup parameter running across it.
The second rectangle returns to the first cup (F l.254–266, 427–438). -/
def sector (returning : Bool) : C(I × Across, ↥annulus.carrier) :=
  parametrization.toContinuousMap.comp (slab returning)

/-- The occupied seam arcs are the only identifications of the two vertex
sheets. The radial parameter matches pointwise at both seams (F l.427–438). -/
theorem sector_overlap (p q : I × Across) : sector false p = sector true q ↔
    p.2 = q.2 ∧ ((p.1 = 1 ∧ q.1 = 0) ∨ (p.1 = 0 ∧ q.1 = 1)) := by
  exact parametrization.injective.eq_iff.trans slab_overlap

/-- Independently specified continuous markings on the two vertex disks
descend to this annulus precisely by matching both actual cups. The target
can itself be a space of paths (F l.254–266, 943–960). -/
theorem sew_sectors {Y : Type*} [TopologicalSpace Y] (f g : C(I × Across, Y))
    (middle : ∀ u, f (0, u) = g (1, u)) (negative : ∀ u, f (1, u) = g (0, u)) :
    ∃! h : C(↥annulus.carrier, Y), h.comp (sector false) = f ∧ h.comp (sector true) = g := by
  obtain ⟨h, ⟨hf, hg⟩, unique⟩ := existsUnique_sew_slabs f g middle negative
  refine ⟨h.comp parametrization.symm.toContinuousMap, ⟨?_, ?_⟩, ?_⟩
  · exact ContinuousMap.ext fun x => (congrArg h (parametrization.symm_apply_apply _)).trans
      (ContinuousMap.congr_fun hf x)
  · exact ContinuousMap.ext fun x => (congrArg h (parametrization.symm_apply_apply _)).trans
      (ContinuousMap.congr_fun hg x)
  · intro k hk
    have eq := unique (k.comp parametrization.toContinuousMap) hk
    exact ContinuousMap.ext fun x => (congrArg k (parametrization.apply_symm_apply x).symm).trans
      (ContinuousMap.congr_fun eq (parametrization.symm x))

end ExoticS4.PantsCuffMovie
