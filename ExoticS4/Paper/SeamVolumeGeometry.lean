module

public import ExoticS4.Paper.Polygon
public import ExoticS4.Paper.Manifold.PolygonWords
public import TauCeti.Topology.Circle.Degree

/-!
# The two marked representatives of the seam volume

X 8096–8120. Use the boundary orientation of the page, time first in its cylinder,
and a collar coordinate increasing from the smaller seam to the larger. The positive
torus is on the smaller bank. Both representatives use this one slot chart.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.SeamVolume

open scoped unitInterval Topology

/-- The strip departing each slot in the directed circuits (2.3). The Boolean is
Table 2 traversal direction and does not reorient the page normal plane. -/
def departing : Fin 11 → Fin 11 × Bool :=
  ![(0,true), (2,true), (9,true), (1,true), (3,true), (10,false),
    (5,false), (4,true), (8,false), (6,false), (7,false)]

/-- The leg at each end of a slot. At 1|3 and 2|3 the section is the
intermediate slope on both banks (X 525–535, 658–671). -/
def slotLegs (e : Fin 11) : (Fin 8 × Fin 12) × (Fin 8 × Fin 12) :=
  let (lo, hi) := polygonSlotSeams e
  let mid : Option (Fin 12) := if e = 3 then some 8 else if e = 6 then some 9 else none
  ((lo, mid.getD (hi.castLE (by decide))), (hi, mid.getD (lo.castLE (by decide))))

/-- A bijection by actual departing bank, stronger than equality of counts.
The indicated strip occurs in the ordered circuit, starts at this slot, and
reads this polygon. The two section changes contribute no strip (X 658–671). -/
theorem departing_bank (e : Fin 11) :
    let m := departing e
    let p := KnotBar.PolygonPassage.strip m.1 m.2
    p ∈ KnotBar.polygonPassages (Handles.MatchedArcs.slotPolygon e) ∧
    (p.ends.1 = (slotLegs e).1 ∨ p.ends.1 = (slotLegs e).2) ∧
    Handles.MatchedArcs.matchPolygon m.1 = Handles.MatchedArcs.slotPolygon e := by
  decide +revert

/-- The bank bijection covers every exposed strip once (X 665–671). -/
def stripOfSlot : Fin 11 ≃ Fin 11 :=
  Equiv.ofBijective (fun e => (departing e).1) (by decide)

/-- Coefficients of the compatible relative fundamental chains of the eight trimmed
cores and eleven slot collars (X 8098–8106). -/
abbrev Pieces := Fin 8 ⊕ Fin 11

/-- Coefficients on the smaller and larger banks in the same oriented torus coordinate.
Outward normal first gives opposite signs for core and collar at each bank (X 8102–8107). -/
def banks (c : Pieces → ℤ) (e : Fin 11) : ℤ × ℤ :=
  (c (.inl (polygonSlotSeams e).1) - c (.inr e), c (.inr e) - c (.inl (polygonSlotSeams e).2))

/-- Bound the numerator by the oriented cores (X 8042–8044). -/
def cores : Pieces → ℤ := Sum.elim (fun _ => 1) (fun _ => 0)

/-- Bound the slot pairs by the negative collars (X 8109–8115). -/
def negCollars : Pieces → ℤ := Sum.elim (fun _ => 0) (fun _ => -1)

/-- The signed sheets agree at *each* bank. Their lift difference has coefficient
one on *every* piece of the level, including the cable cores (X 8106–8117). -/
theorem boundary_and_level (e : Fin 11) :
    banks cores e = (1, -1) ∧ banks negCollars e = (1, -1) ∧
      cores - negCollars = fun _ => 1 :=
  ⟨rfl, rfl, funext fun i => by cases i <;> rfl⟩

/-- Normal coordinates on the two signed sheets. Write time plus i times collar
depth. The smaller-bank torus has frame (time,depth), the larger-bank torus
(time,−depth). During exchange only their centers move (X 8106–8113).
The torus factor of both charts is the identity. -/
def normalChart (phase : Circle) (positive : Bool) (z : ℂ) : ℂ :=
  if positive then -((phase : ℂ) * Complex.I) + z
  else (phase : ℂ) * Complex.I + (starRingEnd ℂ) z

/-- Translation retains the complete signed normal coordinate throughout the
exchange, uniformly on the torus (X 8107–8113). -/
theorem chart_difference (q : Circle) (b : Bool) (z : ℂ) :
    normalChart q b z - normalChart q b 0 = if b then z else (starRingEnd ℂ) z := by
  cases b <;> simp [normalChart]

/-- The two centers stay two units apart. Thus disks of radius strictly less
than one give disjoint framed push-offs throughout the path (X 8108–8113). -/
theorem chart_separation (q : Circle) :
    dist (normalChart q true 0) (normalChart q false 0) = 2 := by
  simp [normalChart, dist_eq_norm, ← neg_add', ← two_mul]

/-- Half-turn in the collar-time disk (X 8110–8113). -/
def halfTurn : Path (1 : Circle) (-1) where
  toFun s := Circle.exp (Real.pi * s)
  continuous_toFun := Circle.isCoveringMap_exp.continuous.comp
    (continuous_const.mul continuous_subtypeVal)
  source' := by simp
  target' := Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])

/-- The negative bank of the actual cut contains the page. After collar stretching,
its remaining boundary is the zero level (X 449–463, 8116–8120). -/
abbrev PageBank {X : ClosedSmooth4} (cut : Cut X) := ↥(cut.bank .neg)

/-- Normalized increasing collar height, extended by zero beyond depth one.
The remaining boundary has height one (X 8116–8119). -/
def height {X : ClosedSmooth4} (cut : Cut X) : C(PageBank cut, unitInterval) where
  toFun x := ⟨max 0 (1 + cut.f x), le_max_left _ _,
    max_le zero_le_one (add_le_of_nonpos_right (show cut.f x ≤ 0 from x.property))⟩
  continuous_toFun := (continuous_const.max
    (continuous_const.add (cut.smooth.continuous.comp continuous_subtypeVal))).subtype_mk _

/-- A displacement on the attached side, fixed on the remaining boundary.
The circle models the difference of Thom trivializations (X 8116–8120, F 220–228). -/
abbrev Displacement {X : ClosedSmooth4} (cut : Cut X) :=
  {f : C(PageBank cut, Circle) // ∀ x : PageBank cut, cut.f x = 0 → f x = 1}

/-- Sweep the positive generator through the attached collar. At time zero it
is the level displacement. At time one it is constant. The free boundary stays
fixed for every intermediate time (X 8114–8120). -/
def sweep {X : ClosedSmooth4} (cut : Cut X) (s : unitInterval) : Displacement cut :=
  ⟨⟨fun x => Circle.expLoop (max s (height cut x)), Circle.expLoop.continuous.comp
      (continuous_const.max (height cut).continuous)⟩, fun x hx =>
    have h : height cut x = 1 := Subtype.ext (by simp [height, hx])
    (congrArg Circle.expLoop ((congrArg (max s) h).trans (max_eq_right s.property.2))).trans
      Circle.expLoop.target⟩

/-- Read the lift difference from the reference negative collars on an increasing
interval over the interior of core 0. The coefficients of the fundamental
chains count the signed intersections with that interval (X 8114–8119). -/
def liftReading {X : ClosedSmooth4} (cut : Cut X) (c : Pieces → ℤ) : Displacement cut :=
  let n := c (.inl 0) - negCollars (.inl 0)
  ⟨⟨fun x => (sweep cut 0).val x ^ n, (sweep cut 0).val.continuous.zpow n⟩,
    fun x hx => by simp [(sweep cut 0).property x hx]⟩

/-- The marked family simultaneously exchanges the oriented framed push-offs in
all eleven disjoint charts and contracts the numerator-minus-denominator lift on
the attached page (X 8106–8120). -/
def pagePath {X : ClosedSmooth4} (cut : Cut X) :
    Path ((1 : Circle), sweep cut 0) ((-1 : Circle), sweep cut 1) where
  toFun s := (halfTurn s, sweep cut s)
  continuous_toFun := halfTurn.continuous.prodMk ((ContinuousMap.continuous_of_continuous_uncurry
    (fun s => (sweep cut s).val)
    (Circle.expLoop.continuous.comp (continuous_fst.max ((height cut).continuous.comp
      continuous_snd)))).subtype_mk _)
  source' := Prod.ext halfTurn.source rfl
  target' := Prod.ext halfTurn.target rfl

/-- At the numerator the signed level gives one increasing loop. At the denominator
the displacement is pointwise trivial (X 8114–8120). -/
theorem sweep_ends {X : ClosedSmooth4} (cut : Cut X) (x : PageBank cut) :
    (sweep cut 0).val x = Circle.expLoop (height cut x) ∧ (sweep cut 1).val x = 1 :=
  ⟨congrArg Circle.expLoop (max_eq_right (height cut x).property.1),
    (congrArg Circle.expLoop (max_eq_left (height cut x).property.2)).trans Circle.expLoop.target⟩

/-- The path for the two independently specified bounding chains,
with their respective ordered normal charts (X 8098–8120). -/
def framedPath {X : ClosedSmooth4} (cut : Cut X) :
    Path ((1 : Circle), liftReading cut cores) ((-1 : Circle), liftReading cut negCollars) :=
  have hN : liftReading cut cores = sweep cut 0 :=
    Subtype.ext (ContinuousMap.ext fun _ => by simp [liftReading, cores, negCollars])
  have hD : liftReading cut negCollars = sweep cut 1 :=
    Subtype.ext (ContinuousMap.ext fun x => by simp [liftReading, (sweep_ends cut x).2])
  by simpa only [hN, hD] using pagePath cut

/-- The unnormalized numerator and denominator have the same framed, lifted
component after attachment (X 8113–8120). -/
theorem framed_level {X : ClosedSmooth4} (cut : Cut X) :
    ZerothHomotopy.mk ((1 : Circle), liftReading cut cores) =
      ZerothHomotopy.mk ((-1 : Circle), liftReading cut negCollars) :=
  ZerothHomotopy.sound (framedPath cut)

end ExoticS4.SeamVolume
