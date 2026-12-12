module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Moving a shrink through a unary tree of framed graphs

The records are coordinates for the axial chart of S3-04 (F l.378–398, 427–438).
The spike checks the ball inequalities, disjoint supports and product collars
that realize these formulas as framed shell extensions. The face equalities
below keep the whole graph and its lifted normal angle.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.FramedShellTree

open scoped ContDiff

/-- Coordinates of the terminal input and the zero-extended graph maps.
In the chart the two functions are smooth and supported away from the ports
(F l.313–324, 382–389). -/
@[ext] structure Shell where
  /-- Axial coordinate of the terminal input center (F l.386–389). -/
  center : ℝ
  /-- Isotropic derivative scale of its affine parametrization (F l.388–390). -/
  radius : ℝ
  /-- Transverse displacement of the strand from the axis (F l.382–389). -/
  height : ℝ → ℝ
  /-- Lifted normal angle relative to the unit graph normal and vertical (F l.382–389). -/
  angle : ℝ → ℝ

namespace Shell

/-- Actual graph point and ordered normal pair in the ambient Euclidean coordinates.
The frame rotates the unit graph normal and the positive third coordinate vector
(F l.382–389). -/
def framedPoint (A : Shell) (x : ℝ) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  let m := deriv A.height x
  let d := Real.sqrt (1 + m ^ 2)
  let c := Real.cos (A.angle x)
  let s := Real.sin (A.angle x)
  ((x, A.height x, 0), (-m * c / d, c / d, s), (m * s / d, -s / d, c))

/-- Insert by the positive affine similarity of the input. In the chart the
inner and outer profiles have disjoint supports and their sum sews the
unchanged product germs (F l.313–324, 427–430). -/
def graft (A B : Shell) : Shell where
  center := A.center + A.radius * B.center
  radius := A.radius * B.radius
  height x := A.height x + A.radius * B.height ((x - A.center) / A.radius)
  angle x := A.angle x + B.angle ((x - A.center) / A.radius)

/-- Extend by the radial product and attenuate the graph and its chosen angle
lift. The new interval is already zero in both profiles (F l.382–393). -/
def shrink (A : Shell) (t : ℝ) : Shell where
  center := A.center
  radius := t * A.radius
  height x := t * A.height x
  angle x := t * A.angle x

private theorem localCoord_comp (x a b c r : ℝ) (hb : b ≠ 0) (hr : r ≠ 0) :
    (x - (a + b * c)) / (b * r) = ((x - a) / b - c) / r := by
  field_simp
  ring

/-- Contracting an inner tree edge commutes with positive affine placement and
sews the same two framing functions (F l.321–324, 427–435). -/
theorem graft_assoc (A B C : Shell) (ha : A.radius ≠ 0) (hb : B.radius ≠ 0) :
    (A.graft B).graft C = A.graft (B.graft C) := by
  ext x <;> simp [graft, localCoord_comp _ _ _ _ _ ha hb, mul_add, add_assoc, mul_assoc]

@[simp] theorem shrink_one (A : Shell) : A.shrink 1 = A := by
  ext x <;> simp [shrink]

/-- Consecutive relative straightenings multiply their scales and agree on
the whole lifted profile (F l.326–337, 386–393). -/
theorem shrink_shrink (A : Shell) (r s : ℝ) : (A.shrink r).shrink s = A.shrink (s * r) := by
  ext x <;> simp [shrink, mul_assoc]

/-- Distribute the shrink on the two sides of one graft (F l.386–398). -/
def two (E A : Shell) (r t : ℝ) : Shell :=
  ((E.shrink r).graft A).shrink t

/-- Distribute three factors among the parent, child and leaf (F l.321–324,
386–398). Their product is the final shrink of the derivative scale. -/
def three (E A B : Shell) (r s t : ℝ) : Shell :=
  ((two E A r s).graft B).shrink t

/-- One edge of the comparison triangle leaves the final graft untouched
(F l.427–435). -/
theorem three_last_one (E A B : Shell) (r s : ℝ) :
    three E A B r s 1 = (two E A r s).graft B := shrink_one _

/-- On the opposite outer edge the first graft has already happened
(F l.427–435). -/
theorem three_first_one (E A B : Shell) (s t : ℝ) :
    three E A B 1 s t = two (E.graft A) B s t := by
  simp [three, two]

/-- On the direct edge the intermediate tree level is forgotten: the whole
coordinate record equals the two-level comparison for the composite graft,
including its graph and its normal angle (F l.321–324, 434–435). -/
theorem three_middle_one (E A B : Shell) (r t : ℝ) (he : E.radius ≠ 0)
    (ha : A.radius ≠ 0) (hr : r ≠ 0) :
    three E A B r 1 t = two E (A.graft B) r t := by
  simp [three, two, graft_assoc (E.shrink r) A B (mul_ne_zero hr he) ha]

/-- The terminal similarity has constant derivative throughout the triangle
with cumulative scales `q ≤ v ≤ u ≤ 1` (F l.388–390). -/
theorem three_radius (E A B : Shell) (q u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    (three E A B u (v / u) (q / v)).radius = q * E.radius * A.radius * B.radius := by
  simp [three, two, shrink, graft, field, mul_comm, mul_left_comm, mul_assoc]

/-- Joint smoothness of the moving center, derivative scale and both graph
evaluations on the positive-scale neighborhood of the triangle. Smooth zero
extensions in world coordinates also handle a disappearing product interval
(F l.382–398). -/
theorem three_contDiffAt (E A B : Shell) (q : ℝ) (p : (ℝ × ℝ) × ℝ)
    (hu : 0 < p.1.1) (hv : 0 < p.1.2) (he : 0 < E.radius) (ha : 0 < A.radius)
    (hE : ContDiff ℝ ∞ E.height) (hA : ContDiff ℝ ∞ A.height) (hB : ContDiff ℝ ∞ B.height)
    (kE : ContDiff ℝ ∞ E.angle) (kA : ContDiff ℝ ∞ A.angle) (kB : ContDiff ℝ ∞ B.angle) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦
      let S := three E A B z.1.1 (z.1.2 / z.1.1) (q / z.1.2)
      (S.center, S.radius, S.height z.2, S.angle z.2)) p := by
  dsimp [three, two, shrink, graft]
  fun_prop (disch := positivity)

/-- Jointly smooth height and angle give a smooth family of actual framed
points, including both normal vectors recomputed after straightening
(F l.382–393). -/
theorem framedPoint_contDiffAt {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (S : P → Shell) (p : P × ℝ)
    (hh : ContDiffAt ℝ ∞ (fun z : P × ℝ ↦ (S z.1).height z.2) p)
    (hk : ContDiffAt ℝ ∞ (fun z : P × ℝ ↦ (S z.1).angle z.2) p) :
    ContDiffAt ℝ ∞ (fun z : P × ℝ ↦ (S z.1).framedPoint z.2) p := by
  have haux : ContDiffAt ℝ ∞ (fun z : (P × ℝ) × ℝ ↦ (S z.1.1).height z.2) (p, p.2) :=
    hh.comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hm : ContDiffAt ℝ ∞ (fun z : P × ℝ ↦ deriv (S z.1).height z.2) p :=
    (haux.fderiv (f := fun (z : P × ℝ) x ↦ (S z.1).height x)
      contDiffAt_snd (m := ∞) (by simp)).clm_apply (g := fun _ ↦ (1 : ℝ)) contDiffAt_const
  have hc := hk.cos
  have hs := hk.sin
  have hd := (contDiffAt_const (c := (1 : ℝ)) |>.add (hm.pow 2)).sqrt (by positivity)
  dsimp [framedPoint]
  fun_prop (disch := positivity)

/-- In particular the actual points and ordered normal frames vary smoothly
all the way to each tree face at positive scales (F l.382–398, 427–435). -/
theorem three_framedPoint_contDiffAt (E A B : Shell) (q : ℝ) (p : (ℝ × ℝ) × ℝ)
    (hu : 0 < p.1.1) (hv : 0 < p.1.2) (he : 0 < E.radius) (ha : 0 < A.radius)
    (hE : ContDiff ℝ ∞ E.height) (hA : ContDiff ℝ ∞ A.height) (hB : ContDiff ℝ ∞ B.height)
    (kE : ContDiff ℝ ∞ E.angle) (kA : ContDiff ℝ ∞ A.angle) (kB : ContDiff ℝ ∞ B.angle) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ ↦
      (three E A B z.1.1 (z.1.2 / z.1.1) (q / z.1.2)).framedPoint z.2) p :=
  let h := three_contDiffAt E A B q p hu hv he ha hE hA hB kE kA kB
  framedPoint_contDiffAt (fun w ↦ three E A B w.1 (w.2 / w.1) (q / w.2)) p
    h.snd.snd.fst h.snd.snd.snd

/-- A right-hand collar bound in world coordinates. The input pole lies to
the left and the full profile is product above the bound (F l.380–384). -/
structure ProductAbove (A : Shell) (wall : ℝ) : Prop where
  radius_pos : 0 < A.radius
  pole_le : A.center + A.radius ≤ wall
  readings : ∀ x, wall < x → A.height x = 0 ∧ A.angle x = 0

/-- Shrinking extends the product collar and fixes each boundary face above its bound
(F l.382–398). -/
theorem ProductAbove.shrink {A : Shell} {wall t : ℝ} (h : A.ProductAbove wall)
    (ht : t ∈ Set.Ioc 0 1) : (A.shrink t).ProductAbove wall where
  radius_pos := mul_pos ht.1 h.radius_pos
  pole_le := (add_le_add_right (mul_le_of_le_one_left h.radius_pos.le ht.2) _).trans h.pole_le
  readings x hx := by simp [Shell.shrink, (h.readings x hx).1, (h.readings x hx).2]

/-- Affine insertion of a port collared at the unit wall respects the same
product boundary faces, for both graph and angle (F l.427–430). -/
theorem ProductAbove.graft {A B : Shell} {wall : ℝ} (h : A.ProductAbove wall)
    (k : B.ProductAbove 1) : (A.graft B).ProductAbove wall where
  radius_pos := mul_pos h.radius_pos k.radius_pos
  pole_le := calc
    _ = A.center + A.radius * (B.center + B.radius) := by simp [Shell.graft, mul_add, add_assoc]
    _ ≤ A.center + A.radius := by
      simpa using add_le_add_right (mul_le_mul_of_nonneg_left k.pole_le h.radius_pos.le) A.center
    _ ≤ wall := h.pole_le
  readings x hx := by
    have hk : 1 < (x - A.center) / A.radius :=
      (lt_div_iff₀ h.radius_pos).2 (by linarith [h.pole_le])
    simp [Shell.graft, (h.readings x hx).1, (h.readings x hx).2,
      (k.readings _ hk).1, (k.readings _ hk).2]

/-- The whole three-stage comparison has the prescribed product region for
any three positive shrink factors at most one (F l.382–398, 427–435). -/
theorem ProductAbove.three {E A B : Shell} {wall r s t : ℝ}
    (hE : E.ProductAbove wall) (hA : A.ProductAbove 1) (hB : B.ProductAbove 1)
    (hr : r ∈ Set.Ioc 0 1) (hs : s ∈ Set.Ioc 0 1) (ht : t ∈ Set.Ioc 0 1) :
    (three E A B r s t).ProductAbove wall :=
  ((((hE.shrink hr).graft hA).shrink hs).graft hB).shrink ht

/-- The actual ordered normal vectors on both sides of a cut above the wall.
Equality holds on the entire open collar, hence survives forgetting a cut
(F l.382–384, 434–435). -/
theorem ProductAbove.framedPoint_eq {A : Shell} {wall x : ℝ}
    (h : A.ProductAbove wall) (hx : wall < x) :
    A.framedPoint x = ((x, 0, 0), (0, 1, 0), (0, 0, 1)) := by
  have hz : A.height =ᶠ[nhds x] (fun _ ↦ 0) :=
    Filter.eventually_of_mem (lt_mem_nhds hx) fun y hy ↦ (h.readings y hy).1
  simp [framedPoint, hz.deriv_eq, (h.readings x hx).1, (h.readings x hx).2]

/-- The two comparison paths bound a triangle of cumulative scales. At
a path parameter with diagonal value `d` and staged values `u,v`, the
linear interpolation stays in that triangle. This is the relative filler
used in S3-04 (F l.321–324, 386–398). -/
theorem interpolate_scales {q d u v l : ℝ} (hd : d ∈ Set.Icc q 1)
    (hv : q ≤ v) (hvu : v ≤ u) (hu : u ≤ 1) (hl : l ∈ Set.Icc 0 1) :
    let U := (1 - l) * d + l * u
    let V := (1 - l) * d + l * v
    q ≤ V ∧ V ≤ U ∧ U ≤ 1 := by
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hl.2) (sub_nonneg.mpr hd.1),
            mul_nonneg hl.1 (sub_nonneg.mpr hv)],
    add_le_add_right (mul_le_mul_of_nonneg_left hvu hl.1) _,
    by nlinarith [mul_nonneg (sub_nonneg.mpr hl.2) (sub_nonneg.mpr hd.2),
            mul_nonneg hl.1 (sub_nonneg.mpr hu)]⟩

end Shell
end ExoticS4.Annular.FramedShellTree
