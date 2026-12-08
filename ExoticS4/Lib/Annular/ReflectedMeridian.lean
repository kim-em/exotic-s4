module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The doubled product bend at the radial wire

In a small angular neighborhood use coordinates (angle, radius, height). The bent
straight strand and its height reflection are opposite halves of a meridional
oval. Viewing the split hoop obliquely gives the two sites of F 3757–3766.
Angular displacements over the *same meridional disk* straighten relative to
the two feet, carrying every angular ribbon offset (X 4685–4698).

Conversely, sector containment and outside angular monotonicity alone allow
inserting a local trefoil (closure of the 2-braid σ₁³) inside the closing
sector; Fox 3-coloring invariance distinguishes its closure from the unknot.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.ReflectedMeridian

open scoped ContDiff

/-- Subtract the indicated fraction of the angular displacement of the meridional
disk. The transverse coordinates continue to label its points (X 4687–4692). -/
def slide (a : ℝ × ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 - t * a p.2, p.2)

/-- All angular pushoffs keep their prescribed offsets through the slide.
In particular the final map straightens the full ribbon (X 4696–4698). -/
theorem slide_ribbon (a : ℝ × ℝ → ℝ) (t u : ℝ) (p : ℝ × ℝ) :
    slide a t (a p + u, p) = ((1 - t) * a p + u, p) :=
  Prod.ext (by dsimp [slide]; ring) rfl

/-- The motion fixes entire angular fibres over any unchanged foot collar. -/
theorem slide_relative {a : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : a p = 0) (t u : ℝ) :
    slide a t (u, p) = (u, p) := by simp [slide, h]

/-- The paths of local coordinate maps are ambient equivalences, also for large bends. -/
def slideEquiv (a : ℝ × ℝ → ℝ) (t : ℝ) : (ℝ × ℝ × ℝ) ≃ (ℝ × ℝ × ℝ) where
  toFun := slide a t
  invFun := slide a (-t)
  left_inv p := Prod.ext (by dsimp [slide]; ring) rfl
  right_inv p := Prod.ext (by dsimp [slide]; ring) rfl

/-- Smooth dependence on time and space. The same formula at negative time
gives the smooth inverse (X 4685–4698). -/
theorem smooth_slide {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ × ℝ) => slide a q.1 q.2) := by
  simpa only [slide] using (show ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ × ℝ) =>
    (q.2.1 - q.1 * a q.2.2, q.2.2)) from by fun_prop)

/-- Oblique annular diagram coordinates. Height is retained separately as the
over/under crossing sign. This changes the view, leaving the two feet in space. -/
def diagram (ε : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ := (p.1 + ε * p.2.2, p.2.1)

/-- No two points of the meridional disk have the same oblique projection. -/
theorem diskDiagram_injective {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (fun p : ℝ × ℝ => diagram ε (0, p)) :=
  fun _ _ h => Prod.ext (congrArg Prod.snd h)
    (mul_left_cancel₀ hε (by simpa [diagram] using congrArg Prod.fst h))

/-- The reflected circle and the exterior wire have exactly the two projected
crossings of the split-hoop calculation (F 3757–3766). The sign of the core
height chooses the side. Here the first coordinate of the wire is its actual
angular coordinate before projecting. -/
theorem wire_meets_hoop_iff (ε c s x z : ℝ) (hoop : x ^ 2 + z ^ 2 = 1) :
    diagram ε (0, x, z) = diagram ε (s, 0, c) ↔
      x = 0 ∧ ((z = 1 ∧ s = ε * (1 - c)) ∨ (z = -1 ∧ s = ε * (-1 - c))) := by
  simp only [diagram, Prod.mk.injEq, zero_add]
  grind

/-- At both crossings the exterior wire is on the same side of the *whole*
meridional disk. The other placement reverses both height values (X 4685–4692). -/
theorem wire_outside_disk {x z c : ℝ} (disk : x ^ 2 + z ^ 2 ≤ 1) :
    (1 < c → z < c) ∧ (c < -1 → c < z) := by
  constructor <;> intro h <;> nlinarith [sq_nonneg x, sq_nonneg (z - c)]

/-- Rotate the angular first normal to a vector in the viewing kernel.
Its angular component stays positive on the whole interval, so the field is
never tangent even at the two extremal feet of the meridional oval.
This compares framings for the diagram, leaving the ribbon in space fixed. -/
theorem frame_to_view {ε : ℝ} (tilt : 0 < ε) :
    let v := fun t : ℝ => (1 - t + t * ε, (0 : ℝ), -t)
    v 0 = (1, 0, 0) ∧ diagram ε (v 1) = (0, 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < (v t).1 := by
  refine ⟨by simp, by simp [diagram], fun t ht => ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | pos
  · simp
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos pos tilt)

/-- The oriented planar crossing determinant of the longitude with the oblique
image of the meridional tangent at the indicated point (F 3757–3764). -/
def crossingDet (ε x z : ℝ) : ℝ :=
  let tangent := diagram ε (0, -z, x)
  let wire := diagram ε (1, 0, 0)
  wire.1 * tangent.2 - wire.2 * tangent.1

/-- At the marked and reflected sites the two oriented determinants have
opposite unit signs before applying the common over/under convention. -/
theorem opposite_crossings (ε : ℝ) :
    crossingDet ε 0 1 = -1 ∧ crossingDet ε 0 (-1) = 1 := by
  simp [crossingDet, diagram]

/-- The correction on the reversed blue traversal is uniquely one positive
red longitude. This is the homology of the red chain with multiplicity one,
before making the local trivalent cancellation (X 4477–4482, 4584–4596). -/
theorem red_longitude {n r : ℤ} (traversal : n = 1 ∨ n = -1) :
    n + 2 * r = 1 ↔ (n = 1 ∧ r = 0) ∨ (n = -1 ∧ r = 1) := by omega

section Shifts

/-- Centered `(2h, 2q)` bidegree shift for the two smoothings of the split-hoop
Reidemeister-II pair (F 3757–3769, X 4685–4702). Using doubled coordinates
keeps the half-integer centered shifts exact in `ℤ × ℤ`. -/
def doubledSmoothingShift (isSubobject : Bool) : ℤ × ℤ :=
  if isSubobject then (1, -1) else (-1, 1)

/-- Centered `(2h, 2q)` shift of the remaining curl after resolving the chosen
site: positive curl on the earlier quotient term, negative curl on the later
subobject term (F 1281–1282, 3757–3769). -/
def doubledCurlShift (isSubobject : Bool) : ℤ × ℤ :=
  if isSubobject then (-1, 3) else (1, -3)

/-- Doubled closing shift `(0, 2)` corresponding to `(h, q) = (0, 1)` from the
undotted disk unit of `RadialClosure.close` (X 4689–4695). -/
def doubledClosingShift : ℤ × ℤ := (0, 2)

/-- Total doubled `(2h, 2q)` shift of the closed earlier quotient (`false`) and
later subobject (`true`) on either placement side (X 4696–4702). -/
def doubledClosedShift (isSubobject : Bool) : ℤ × ℤ :=
  let s := doubledSmoothingShift isSubobject
  let c := doubledCurlShift isSubobject
  (s.1 + c.1 + doubledClosingShift.1, s.2 + c.2 + doubledClosingShift.2)

/-- After adding the closing shift, the quotient lands at `(h, q) = (0, 0)` and
the subobject lands at `(h, q) = (0, 2)`, giving `(δ, q) = (0, 0)` and `(2, 2)`
respectively (X 4696–4702). -/
theorem doubledClosedShift_values :
    doubledClosedShift false = (0, 0) ∧ doubledClosedShift true = (0, 4) := by
  decide

/-- The `(t, q)` coordinate evaluation of (7.1) on `(n, Q, q_*)` at scalar degree `d`
for the positive (`true`) and negative (`false`) placements (X 4584–4597). -/
def torusInternalReading (pos : Bool) (d n qStar : ℤ) : ℤ × ℤ :=
  if pos then (n, qStar) else (-n, qStar + d - n)

/-- On both placements `i_+` and `i_-`, the table of X 4584–4596 assigns
`(t, q) = (1, 0)` to `H`, `(-1, 0)` to `L`, and `(0, 0)` to `i_±(det)`. -/
theorem placement_table_readings :
    torusInternalReading true 1 1 0 = (1, 0) ∧
    torusInternalReading true 1 (-1) 0 = (-1, 0) ∧
    torusInternalReading true 2 0 0 = (0, 0) ∧
    torusInternalReading false 1 (-1) (-2) = (1, 0) ∧
    torusInternalReading false 1 1 0 = (-1, 0) ∧
    torusInternalReading false 2 0 (-2) = (0, 0) := by
  decide

/-- In both placements, `E = L^2 ⊗ det^{-1}` has `Q(E) = 2 Q(L) - Q(det) = 1`
and `n(E) = ∓ 2`, so at `(δ, q) = (2, 1)` the homological degree is `h = 1`
(X 4734–4737). -/
theorem twist_E_grades :
    (2 * (1 : ℤ) - 1 = 1 ∧ 2 * (-1 : ℤ) - 0 = -2) ∧
    (2 * (0 : ℤ) - (-1) = 1 ∧ 2 * (1 : ℤ) - 0 = 2) ∧
    (2 : ℤ) - 1 = 1 := by
  decide

end Shifts

section TrefoilObstruction

/-- The Fox 3-coloring relation at a crossing with over-strand `b` and
under-strands `a, c` in `ZMod 3`: `2 b = a + c`. -/
def fox3Rel (a b c : ZMod 3) : Prop :=
  2 * b = a + c

/-- A 3-coloring of the standard 3-crossing trefoil diagram (closure of the
2-braid `σ₁³`), indexed by its three arcs `Fin 3` (PI-n05l, X 4696–4698). -/
def IsTrefoil3Coloring (f : Fin 3 → ZMod 3) : Prop :=
  fox3Rel (f 0) (f 1) (f 2) ∧
  fox3Rel (f 1) (f 2) (f 0) ∧
  fox3Rel (f 2) (f 0) (f 1)

/-- The identity `Fin 3 → ZMod 3` is a nonconstant Fox 3-coloring of the
trefoil (closure of `σ₁³`). -/
theorem trefoil_has_nontrivial_3coloring :
    ∃ f : Fin 3 → ZMod 3, IsTrefoil3Coloring f ∧ f 0 ≠ f 1 := by
  refine ⟨fun i => (i.val : ZMod 3), ?_, by decide⟩
  simp only [IsTrefoil3Coloring, fox3Rel]
  decide

/-- A Fox 3-coloring of the trefoil is determined by any two adjacent arcs,
since `a + b + c = 0` in `ZMod 3` (equivalently `c = -(a + b)`). -/
theorem isTrefoil3Coloring_iff (f : Fin 3 → ZMod 3) :
    IsTrefoil3Coloring f ↔ f 0 + f 1 + f 2 = 0 := by
  simp only [IsTrefoil3Coloring, fox3Rel]
  have h : ∀ x y z : ZMod 3,
      (2 * y = x + z ∧ 2 * z = y + x ∧ 2 * x = z + y) ↔ x + y + z = 0 := by
    decide
  exact h (f 0) (f 1) (f 2)

/-- The trefoil admits exactly 9 Fox 3-colorings (determinant 3: 3² = 9),
strictly more than the 3 colorings of the 0-crossing unknot (determinant 1). -/
def trefoil3ColoringEquiv :
    { f : Fin 3 → ZMod 3 // IsTrefoil3Coloring f } ≃ ZMod 3 × ZMod 3 where
  toFun := fun ⟨f, _⟩ => (f 0, f 1)
  invFun := fun ⟨a, b⟩ =>
    ⟨![a, b, -(a + b)], (isTrefoil3Coloring_iff _).2 (by simp)⟩
  left_inv := fun ⟨f, hf⟩ => by
    apply Subtype.ext
    ext i
    have hsum := (isTrefoil3Coloring_iff f).1 hf
    fin_cases i
    · rfl
    · rfl
    · change -(f 0 + f 1) = f 2
      exact eq_of_sub_eq_zero (by linear_combination -hsum)
  right_inv := fun ⟨_, _⟩ => rfl

/-- The trefoil admits 9 Fox 3-colorings whereas the 0-crossing unknot admits 3
(PI-n05l, X 4696–4698). -/
theorem trefoil_3coloring_card :
    Nat.card { f : Fin 3 → ZMod 3 // IsTrefoil3Coloring f } = 9 ∧
    Nat.card (ZMod 3) = 3 := by
  constructor
  · rw [Nat.card_congr trefoil3ColoringEquiv]
    simp
  · simp

/-- Local Reidemeister-I invariance of Fox 3-colorings: a self-crossing with
over-strand `a` forces the returning under-strand `b` to equal `a`. -/
theorem fox3_reidemeister1 (a b : ZMod 3) : fox3Rel a a b ↔ b = a := by
  simp only [fox3Rel]
  revert a b; decide

/-- Local Reidemeister-II invariance of Fox 3-colorings: crossing a strand `a`
twice under the same over-strand `b` uniquely determines the hidden inner arc
`m = 2b - a` and forces the exiting strand `c` to equal `a`. -/
theorem fox3_reidemeister2 (a b c : ZMod 3) :
    (∃! m : ZMod 3, fox3Rel a b m ∧ fox3Rel m b c) ↔ c = a := by
  simp only [ExistsUnique, fox3Rel]
  revert a b c; decide

/-- Local Reidemeister-III invariance of Fox 3-colorings: sliding an over-strand
`t` across a crossing between middle strand `m` and bottom strand `b` gives the
same unique internal coloring and boundary constraint on both sides. -/
theorem fox3_reidemeister3 (t m m' b b' : ZMod 3) :
    (∃! v : ZMod 3, fox3Rel m t m' ∧ fox3Rel b t v ∧ fox3Rel v m' b') ↔
    (∃! u : ZMod 3, fox3Rel b m u ∧ fox3Rel m t m' ∧ fox3Rel u t b') := by
  simp only [ExistsUnique, fox3Rel]
  revert t m m' b b'; decide

end TrefoilObstruction

end ExoticS4.Annular.ReflectedMeridian
