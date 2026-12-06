module

public import ExoticS4.Spikes.AlternatingR3Simple
public import ExoticS4.Lib.Gl2.Tangle.Movie.R3PlacedBlocks
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM9
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM4
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM7Entries
public import ExoticS4.Lib.Gl2.Tangle.Movie.NormalizationAudit

/-!
# Calibrating the two antiparallel R2 sites of ETW (3-7)

ETW lines 1425–1433 and 1595–1626. At the west site the raw inclusion
has the sign of the measured cup-saddle. At the east site it is the
negative of that cup-saddle. Use the same normalization on the inverse
of each site. The entry below is the circle correction, rather than the
other degree-zero vertex of the R2 equivalence.
-/

@[expose] public noncomputable section
namespace ExoticS4.Spikes.AlternatingR3

open CategoryTheory Gl2 Gl2.Tangle FoamCat MovieTool.MM7Recut

set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- On the circle vertex the named inclusion is minus edge then cup. -/
theorem inclusion_entry (s : Bool) :
    ((RII.antiparallelInclusion (P := P) (k := k)).f () (true, false)).val
      (fun _ => s) (nestedState s (!s)) =
      -((P.r s : R) * (↑(P.r (!s))⁻¹ : R)) := by
  dsimp only [RII.antiparallelInclusion]
  simp only [FoamCat.comp_val, FoamCat.neg_val, Matrix.mul_neg, Matrix.neg_apply]
  rw [neg_inj, Matrix.mul_apply, Finset.sum_eq_single (RII.expandC (fun _ => s))]
  · rw [RII.isoC_hom_apply, RII.edgeD_val, Matrix.diagonal_mul, RII.gamma_apply]
    simp [Web.bigonResolution_adm, RII.expandC, nestedState, RII.boundary, Web.chi,
      funext_iff]
  · intro b _ hb
    simp only [RII.isoC_hom_apply, Web.chi, Int.reduceSub, Int.reduceNeg, ite_mul, one_mul,
      zero_mul, ite_eq_right_iff]
    exact fun he => (hb he).elim
  · simp

/-- Normalize the whole primitive bigon equivalence by the site of its circle.
The original inverse homotopies also apply at the negated site. -/
def siteEquiv (eastSite : Bool) :
    Cx.HEquiv (RII.antiCx (P := P) (k := k)) (Cx.single swapArcs 0) :=
  if eastSite then Cx.negatedHEquiv (k := ℤ) antiparallelEquiv else antiparallelEquiv

/-- The independently measured cup agrees with the signed chain inclusion,
with any color on the untouched circle and either physical pigment. -/
theorem site_birth (r s t : Bool) :
    ((siteEquiv (P := P) (k := k) r).inv.f () (true,false)).val
      (fun _ => s) (nestedState s (!s)) =
      bentBirth P r (fun _ => s, t) (fun _ => s, !s, t) := by
  cases r <;> simp [siteEquiv, Cx.negatedHEquiv, Cx.smulMap, Movie.MM4.equiv_inv,
    bentBirth, bent_phases, inclusion_entry]

/-- The last antiparallel site uses its genuine inverse chain map and the
incoming blue slice of the cap, including the old circle. -/
theorem site_death (r s t : Bool) :
    ((siteEquiv (P := P) (k := k) (!r)).hom.f (true,false) ()).val
      (nestedState s (!s)) (fun _ => s) =
      bentDeath P r (fun _ => s, t, !s) (fun _ => s, t) := by
  cases r <;> simp [siteEquiv, Cx.negatedHEquiv, Cx.smulMap, Movie.MM4.equiv_hom,
    bentDeath, bent_phases, r2Projection_entry, Web.chi, mul_comm]

/-- At the all-oriented vertex the two types of actual crossing leaves both
have homological degree zero. Every graded interchange at this vertex has
sign +1, for any order of the crossings of (3-6), F lines 1281–1283. -/
theorem oriented_leaf_degrees {C : Type} (X : FoamCat P k C) {a b : X.E} (h : a ≠ b) :
    (X.posCrossing h).deg true = 0 ∧ (X.negCrossing h).deg false = 0 := ⟨rfl, rfl⟩

open MovieTool.R3Input MovieTool.R3Placement MovieMove.MM9

/-- The middle grouped primitive, read in the indicated temporal direction.
The strip calculation of #525 holds for every carried coloring. -/
def middleEntry (r height : Bool) (colors : Fin 3 → Bool) : R :=
  if r then backwardCoefficient (p := height) (q := height) (r := height)
    (braidEquiv (P := P) (k := k) height).inv colors
  else forwardCoefficient (p := height) (q := height) (r := height)
    (braidEquiv (P := P) (k := k) height).hom colors

theorem middle_one (r height : Bool) (colors : Fin 3 → Bool) :
    middleEntry (P := P) (k := k) r height colors = 1 := by
  cases r <;> cases height
  · exact ReidemeisterThree.negative_forwardCoefficient (P := P) (k := k) colors
  · exact ReidemeisterThree.positive_forwardCoefficient (P := P) (k := k) colors
  · exact ReidemeisterThree.negative_backwardCoefficient (P := P) (k := k) colors
  · exact ReidemeisterThree.positive_backwardCoefficient (P := P) (k := k) colors

/-- Multiply the independently read simple entries of the five primitive
chain maps in temporal order. On the grouped and parallel cylinders the
coefficient is independent of all spectator pigments. -/
def entriesThrough (r s : Bool) (p q : Bool → Bool) (middle : R) : R :=
  ((siteEquiv (P := P) (k := k) r).inv.f () (true,false)).val
      (fun _ => s) (nestedState s (!s)) *
    movieCoefficient () (true,false) p (RII.expandC p) (RII.Parallel.inclusion (P := P) (k := k)) *
    middle *
    movieCoefficient (true,false) () (RII.expandC q) q (RII.Parallel.projection (P := P) (k := k)) *
    ((siteEquiv (P := P) (k := k) (!r)).hom.f (true,false) ()).val
      (nestedState s (!s)) (fun _ => s)

/-- The two uniform grouped representatives with the four signed R2 entries. -/
def primitiveEntries (r height s : Bool) (p q : Bool → Bool) (colors : Fin 3 → Bool) : R :=
  entriesThrough (P := P) (k := k) r s p q (middleEntry (P := P) (k := k) r height colors)

/-- The other four entries fix the relative scalar for any grouped primitive.
The native favorite coefficient is a unit, so this also detects an incorrect sign. -/
theorem entriesThrough_eq (r s : Bool) (p q : Bool → Bool) (middle : R) :
    entriesThrough (P := P) (k := k) r s p q middle =
      middle * monkey P r (fun _ => s, !s) (fun _ => s, !s) := by
  rw [entriesThrough, parallel_insert_coefficient, parallel_remove_coefficient,
    site_birth (t := !s), site_death (t := !s)]
  cases r <;> simp [bentBirth, bentDeath, monkey, bent_phases, reference_phase] <;> ring

/-- Coefficient of a candidate for the printed mixed middle in its physical
time direction. The two endpoints are the actual grouped words of #269. -/
def printedEntry (r : Bool) (e : Cx.HEquiv (leftSigned (P := P) (k := k) true true false).complex
    (rightSigned true true false).complex) (colors : Fin 3 → Bool) : R :=
  if r then backwardCoefficient (p := true) (q := true) (r := false) e.inv colors
  else forwardCoefficient (p := true) (q := true) (r := false) e.hom colors

/-- For the printed overpasses, the five primitive entries match the native
monkey saddle exactly when the independently implemented mixed R3 entry is +1. -/
theorem printed_eq_iff (r s : Bool) (p q : Bool → Bool)
    (e : Cx.HEquiv (leftSigned (P := P) (k := k) true true false).complex
      (rightSigned true true false).complex) (colors : Fin 3 → Bool) :
    entriesThrough (P := P) (k := k) r s p q (printedEntry r e colors) =
      monkey P r (fun _ => s, !s) (fun _ => s, !s) ↔ printedEntry r e colors = 1 := by
  have favorite := favorite_entry P r s 1 1 1 1
  rw [five_eq_monkey] at favorite
  rw [entriesThrough_eq, favorite]
  simp

/-- The chain representatives on the five simple entries give exactly
the independent Euler weight of the native cap, cubic disk and cup. -/
theorem primitive_eq_monkey (r height s : Bool) (p q : Bool → Bool) (colors : Fin 3 → Bool) :
    primitiveEntries (P := P) (k := k) r height s p q colors =
      monkey P r (fun _ => s, !s) (fun _ => s, !s) := by
  rw [primitiveEntries, entriesThrough_eq, middle_one, one_mul]

end ExoticS4.Spikes.AlternatingR3
