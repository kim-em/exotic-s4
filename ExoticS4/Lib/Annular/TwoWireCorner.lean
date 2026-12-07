module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import TauCeti.Topology.Circle.Degree
public import TauCeti.Topology.Circle.Normalize
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Module

/-!
# Relative motion of two marked wires in a normal plane

For two ordered, distinct points use the first position, the logarithm of the
distance to the second, and its direction. Two more phases specify the marked
unit vectors in the oriented normal plane. A path of such configurations
retains the pure braid even when the endpoint permutation and both individual
frame turns vanish (F 720–723, 822–824, 1541–1543).
-/

@[expose] public noncomputable section

open scoped unitInterval

namespace ExoticS4.Annular.TwoWireCorner

/-- The three phases are the direction from the first point to the second,
and the two unit frame vectors, in this order (F 822–824, 1541–1543). -/
abbrev Chart := ℂ × ℝ × (Fin 3 → Circle)

/-- The two wires in physical normal-plane coordinates (F 819–824). -/
def points (x : Chart) : ℂ × ℂ := (x.1, x.1 + Real.exp x.2.1 * (x.2.2 0 : ℂ))

/-- No member of the chart has a collision (F 820–825). -/
theorem points_ne (x : Chart) : (points x).1 ≠ (points x).2 := by
  simp [points]

variable {P : Type} [TopologicalSpace P]

/-- Read actual disjoint endpoint paths and their independently transported
unit vectors in the normal plane (F 720–723, 820–824). -/
def read (a b : C(P, ℂ)) (separated : ∀ t, a t ≠ b t) (u v : C(P, Circle)) : C(P, Chart) :=
  let d := (b - a).normalizeToCircle (fun t => sub_ne_zero.mpr (separated t).symm)
  ⟨fun t => (a t, Real.log ‖b t - a t‖, ![d t, u t, v t]), a.continuous.prodMk
    (((b.continuous.sub a.continuous).norm.log fun t => norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (separated t).symm)).prodMk (continuous_pi fun i => by
        fin_cases i <;> first | exact d.continuous | exact u.continuous | exact v.continuous))⟩

/-- The positive radius and displacement direction reconstruct both physical
points, before taking any homotopy classes (F 820–824). -/
theorem points_read (a b : C(P, ℂ)) (h : ∀ t, a t ≠ b t)
    (u v : C(P, Circle)) (t : P) :
    points (read a b h u v t) = (a t, b t) := by
  have hn : 0 < ‖b t - a t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (h t).symm)
  exact Prod.ext rfl (by simp [points, read, Real.exp_log hn, hn.ne',
    mul_comm (‖b t - a t‖ : ℂ)])

variable {x y : Chart}

/-- Read one of the three geometric phases on a path of framed ends
(F 720–723, 1539–1543). -/
def phase (p : Path x y) (i : Fin 3) : Path (x.2.2 i) (y.2.2 i) :=
  p.map ((continuous_apply i).comp continuous_snd.snd)

/-- Real lift starting at the prescribed initial argument (F 822–824). -/
def angle {a b : Circle} (p : Path a b) : C(I, ℝ) :=
  Circle.isCoveringMap_exp.liftPath p.toContinuousMap (Complex.arg a) (by simp [Circle.exp_arg])

private theorem angle_zero {a b : Circle} (p : Path a b) : angle p 0 = Complex.arg a :=
  Circle.isCoveringMap_exp.liftPath_zero ..

private theorem exp_angle {a b : Circle} (p : Path a b) (t : I) : Circle.exp (angle p t) = p t :=
  congr_fun (Circle.isCoveringMap_exp.liftPath_lifts p.toContinuousMap _ _) t

private theorem angle_end {a b : Circle} (p q : Path a b)
    (h : Circle.angleChange p = Circle.angleChange q) : angle p 1 = angle q 1 :=
  by
    linarith only [Circle.angleChange_eq_sub p (angle p).continuous (exp_angle p),
      Circle.angleChange_eq_sub q (angle q).continuous (exp_angle q), angle_zero p, angle_zero q, h]

/-- Interpolate the three *lifted* angles and the two linear coordinates.
The construction fixes both ends and gives disjoint marked strands at every
intermediate time (F 720–723, 820–825). -/
def straighten (p q : Path x y)
    (h : ∀ i, Circle.angleChange (phase p i) = Circle.angleChange (phase q i)) : p.Homotopy q where
  toFun z := ((1 - (z.1 : ℝ)) • (p z.2).1 + (z.1 : ℝ) • (q z.2).1,
    (1 - (z.1 : ℝ)) * (p z.2).2.1 + (z.1 : ℝ) * (q z.2).2.1,
    fun i => Circle.exp ((1 - (z.1 : ℝ)) * angle (phase p i) z.2 +
      (z.1 : ℝ) * angle (phase q i) z.2))
  continuous_toFun := by fun_prop
  map_zero_left _ := by simp [exp_angle, phase]
  map_one_left _ := by simp [exp_angle, phase]
  prop' s t ht := by
    have ends (i : Fin 3) : angle (phase p i) t = angle (phase q i) t :=
      ht.elim (fun e => e ▸ (angle_zero _).trans (angle_zero _).symm)
        (fun e => e ▸ angle_end _ _ (h i))
    rcases ht with rfl | rfl <;>
      simp [-Circle.exp_add, ends, ← add_mul, exp_angle]

/-- Exact test for a straightening through ordered two-wire configurations.
Its necessity also applies when a proposed ambient motion has been restricted
to the wires (F 720–723, 822–825, 1541–1543). -/
theorem homotopic_iff (p q : Path x y) : p.Homotopic q ↔
    ∀ i, Circle.angleChange (phase p i) = Circle.angleChange (phase q i) :=
  ⟨fun ⟨H⟩ i => Circle.angleChange_eq_of_homotopic
    ⟨H.map ⟨_, (continuous_apply i).comp continuous_snd.snd⟩⟩,
    fun h => ⟨straighten p q h⟩⟩

open Convexity
/-- Barycentric combinations in the real coordinates of the lifted chart (F 827–855). -/
local instance liftedConvexSpace : ConvexSpace ℝ (ℂ × ℝ × (Fin 3 → ℝ)) := ConvexSpace.ofModule

/-- Linear coordinates for the whole tracked pair before passing through the
three circle coverings (F 822–824, 827–839). -/
def liftTrack (p : Path x y) : C(I, ℂ × ℝ × (Fin 3 → ℝ)) :=
  ⟨fun t => ((p t).1, (p t).2.1, fun i => angle (phase p i) t), by fun_prop⟩

/-- Restore the physical phases after interpolation (F 822–824). -/
def lower : C(ℂ × ℝ × (Fin 3 → ℝ), Chart) :=
  ⟨fun z => (z.1, z.2.1, fun i => Circle.exp (z.2.2 i)), by fun_prop⟩

private theorem lower_lift (p : Path x y) (t : I) : lower (liftTrack p t) = p t :=
  Prod.ext rfl (Prod.ext rfl (funext fun i => exp_angle (phase p i) t))

variable {J K : Type} [Fintype J] [Fintype K]

/-- All routes of a flag at once. Averaging in the covering space keeps the
separation positive and the frames nonzero (F 827–839, 849–855). -/
def flag (p : J → Path x y) : C(StdSimplex ℝ J × I, Chart) :=
  lower.comp ⟨fun z => z.1.iConvexComb (fun j => liftTrack (p j) z.2), by
    simp only [iConvexComb_eq_sum,
      Finsupp.sum_fintype _ (fun _ r => r • _) (fun _ => zero_smul _ _)]
    fun_prop⟩

/-- Every vertex recovers its original motion (F 827–839). -/
theorem flag_vertex (p : J → Path x y) (j : J) (t : I) :
    flag p (.single j, t) = p j t := by
  simpa only [flag, ContinuousMap.comp_apply, ContinuousMap.coe_mk, iConvexComb_single]
    using lower_lift (p j) t

/-- Restricting by *any* vertex map gives the comparison of the restricted
list. This includes first, last and internal deletions and repetitions
(F 834–852). -/
theorem flag_map (f : J → K) (p : K → Path x y) (s : StdSimplex ℝ J) (t : I) :
    flag p (s.map f, t) = flag (p ∘ f) (s,t) :=
  congrArg lower (iConvexComb_map s f _)

/-- When the three swept angles agree at every vertex, the entire simplex is
relative to the two marked ends (F 822–824, 849–855). -/
theorem flag_ends (p : J → Path x y) (j : J)
    (h : ∀ k i, Circle.angleChange (phase (p k) i) = Circle.angleChange (phase (p j) i))
    (s : StdSimplex ℝ J) (t : I) (ht : t ∈ ({0,1} : Set I)) :
    flag p (s,t) = p j t := by
  have eqv (k : J) : liftTrack (p k) t = liftTrack (p j) t :=
    ht.elim (fun e => e ▸ Prod.ext (by simp [liftTrack]) (Prod.ext (by simp [liftTrack])
      (funext fun _ => (angle_zero _).trans (angle_zero _).symm)))
      (fun e => e ▸ Prod.ext (by simp [liftTrack]) (Prod.ext (by simp [liftTrack])
        (funext fun i => angle_end _ _ (h k i))))
  simpa only [flag, ContinuousMap.comp_apply, ContinuousMap.coe_mk, eqv, iConvexComb_const]
    using lower_lift (p j) t

/-- Interpolate a flag upstairs before evaluating its physical phases (F 827–855). -/
def liftedFlag (p : J → Path x y) (s : StdSimplex ℝ J) :
    C(I, ℂ × ℝ × (Fin 3 → ℝ)) :=
  ⟨fun t => s.iConvexComb (fun j => liftTrack (p j) t), by
    simp only [iConvexComb_eq_sum,
      Finsupp.sum_fintype _ (fun _ r => r • _) (fun _ => zero_smul _ _)]
    fun_prop⟩

/-- Each interpolated framed reading is itself a route with the original
ends, so it can be used as an input to a longer flag (F 827–852). -/
def flagPath (p : J → Path x y) (j : J)
    (h : ∀ k i, Circle.angleChange (phase (p k) i) = Circle.angleChange (phase (p j) i))
    (s : StdSimplex ℝ J) : Path x y where
  toContinuousMap := lower.comp (liftedFlag p s)
  source' := (flag_ends p j h s 0 (Or.inl rfl)).trans (p j).source
  target' := (flag_ends p j h s 1 (Or.inr rfl)).trans (p j).target

private theorem lift_flagPath (p : J → Path x y) (j : J)
    (h : ∀ k i, Circle.angleChange (phase (p k) i) = Circle.angleChange (phase (p j) i))
    (s : StdSimplex ℝ J) (t : I) :
    liftTrack (flagPath p j h s) t = liftedFlag p s t := by
  refine Prod.ext ?_ ?_
  · rfl
  refine Prod.ext ?_ ?_
  · rfl
  funext i
  let v : C(I, ℝ) := ⟨fun u => (liftedFlag p s u).2.2 i, by fun_prop⟩
  have start (k : J) : liftTrack (p k) 0 = (x.1, x.2.1, fun l => Complex.arg (x.2.2 l)) :=
    Prod.ext (by simp [liftTrack]) (Prod.ext (by simp [liftTrack]) (funext fun _ => angle_zero _))
  have initial : v 0 = Complex.arg (x.2.2 i) := by
    simp only [v, liftedFlag, ContinuousMap.coe_mk, start, iConvexComb_const]
  have hv : v = angle (phase (flagPath p j h s) i) :=
    (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr ⟨rfl, initial⟩
  exact (congrArg (fun w : C(I, ℝ) => w t) hv).symm

/-- Substituting barycentric comparisons into a longer flag agrees with the
single flattened comparison as a physical framed reading at every time.
The inner flags can have different weights and share arbitrary vertices
(F 833–839, 849–855). -/
theorem flag_substitute (p : J → Path x y) (j : J)
    (h : ∀ k i, Circle.angleChange (phase (p k) i) = Circle.angleChange (phase (p j) i))
    (outer : StdSimplex ℝ K) (inner : K → StdSimplex ℝ J) (t : I) :
    flag (fun k => flagPath p j h (inner k)) (outer,t) =
      flag p (outer.iConvexComb inner,t) := by
  change lower (outer.iConvexComb (fun k => liftTrack (flagPath p j h (inner k)) t)) = _
  simp only [lift_flagPath]
  exact congrArg lower (iConvexComb_assoc outer inner (fun k => liftTrack (p k) t))

/-- Stationary points at zero and one with both marked vectors horizontal
(F 822–824). -/
abbrev base : Chart := (0, 0, fun _ => 1)

/-- One clockwise circuit of the second wire around the first. The two
individual frame vectors remain constant (F 822–824, 1541–1543). -/
def circuit : Path base base where
  toFun t := (0, 0, ![Circle.exp (-(2 * Real.pi * t)), 1, 1])
  continuous_toFun := continuous_const.prodMk (continuous_const.prodMk (continuous_pi
    fun i => by fin_cases i <;> first | exact continuous_const | fun_prop))
  source' := by exact Prod.ext rfl (Prod.ext rfl (funext fun i => by fin_cases i <;> simp))
  target' := by exact Prod.ext rfl (Prod.ext rfl (funext fun i => by fin_cases i <;> simp))

/-- The projected position and depth of the second strand, in that order.
Both coordinates are measured relative to the stationary first strand
(F 822–824, 1541–1543). -/
theorem circuit_coordinates (t : I) :
    ((points (circuit t)).2.re, (points (circuit t)).2.im) =
      (Real.cos (2 * Real.pi * t), -Real.sin (2 * Real.pi * t)) := by
  have e : (points (circuit t)).2 = (Circle.exp (-(2 * Real.pi * t)) : ℂ) := by
    simp only [points, circuit, Path.coe_mk_mk, Real.exp_zero,
      Complex.ofReal_one, one_mul, zero_add]
    rfl
  rw [e, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg]

/-- The normal projection has exactly two crossings. No generic subdivision
or supplied braid word is used (F 822–824, 1541–1543). -/
theorem circuit_crossings (t : I) :
    (points (circuit t)).2.re = 0 ↔ (t : ℝ) = 1 / 4 ∨ (t : ℝ) = 3 / 4 := by
  rw [show (points (circuit t)).2.re = _ from congrArg Prod.fst (circuit_coordinates t)]
  have hp := Real.pi_pos
  have half : Real.pi / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  constructor
  · intro hz
    by_cases ht : 2 * Real.pi * t ≤ Real.pi
    · have e := Real.injOn_cos ⟨mul_nonneg (mul_nonneg (by norm_num) hp.le) t.property.1, ht⟩ half
        (hz.trans Real.cos_pi_div_two.symm)
      exact Or.inl ((mul_left_cancel₀ hp.ne') (show Real.pi * (t : ℝ) =
        Real.pi * (1 / 4) by linarith))
    · have range : 2 * Real.pi - 2 * Real.pi * t ∈ Set.Icc 0 Real.pi :=
        ⟨by nlinarith [mul_le_mul_of_nonneg_left t.property.2 hp.le], by linarith⟩
      have e := Real.injOn_cos range half ((Real.cos_two_pi_sub _).trans
        (hz.trans Real.cos_pi_div_two.symm))
      exact Or.inr ((mul_left_cancel₀ hp.ne') (show Real.pi * (t : ℝ) =
        Real.pi * (3 / 4) by linarith))
  · rintro (ht | ht)
    · rw [ht, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    · rw [ht, show 2 * Real.pi * (3 / 4) = 2 * Real.pi - Real.pi / 2 by ring,
        Real.cos_two_pi_sub, Real.cos_pi_div_two]

/-- The product of the relative horizontal velocity and depth is positive at
both crossings. In the oriented (horizontal, time) plane this is the sign
of the determinant of the overstrand tangent followed by the understrand
tangent. Thus both crossings have the same positive sign (F 1272–1283). -/
theorem circuit_crossing_sign (t : I) (ht : (points (circuit t)).2.re = 0) :
    deriv (fun s : ℝ => Real.cos (2 * Real.pi * s)) t * (points (circuit t)).2.im =
      2 * Real.pi := by
  have hz : Real.cos (2 * Real.pi * t) = 0 :=
    (congrArg Prod.fst (circuit_coordinates t)).symm.trans ht
  have hs := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [hz] at hs
  have clock : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) (t : ℝ) := by
    simpa using (hasDerivAt_id (t : ℝ)).const_mul (2 * Real.pi)
  have velocity := clock.cos.deriv
  rw [velocity, show (points (circuit t)).2.im = _ from congrArg Prod.snd (circuit_coordinates t)]
  linear_combination 2 * Real.pi * hs

/-- Trivial endpoint permutation and constant individual frames do not remove
the residual braid (F 822–824, 1541–1543). -/
theorem circuit_not_stationary : ¬ circuit.Homotopic (Path.refl base) := by
  intro H
  have he := (homotopic_iff _ _).mp H 0
  have winding := Circle.angleChange_eq_sub (phase circuit 0)
    (θ := fun t => -(2 * Real.pi * t)) (by fun_prop) (fun _ => rfl)
  have flat : phase (Path.refl base) 0 = Path.refl (base.2.2 0) := rfl
  rw [winding, flat, Circle.angleChange_refl] at he
  simp at he

end ExoticS4.Annular.TwoWireCorner
