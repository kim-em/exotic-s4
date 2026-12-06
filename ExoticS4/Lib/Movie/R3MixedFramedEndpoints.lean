/- Framed height orders for the signed R3 braid endpoints (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.R3FramedEndpoints

/-!
# Mixed framed R3 endpoints

The grouped projected charts use the same physical end order for all six
height orders. The signs of the three pairs, in the order 12, 02, 01,
are the signed leaves of the `121` word. The other word reverses this order.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.R3Placement

open Gl2.Tangle MovieTool.R3Input
open ExceptionalQuadruple (Plane planarDet)
open scoped ContDiff Topology

set_option backward.isDefEq.respectTransparency false

/-- A sheet's depth is its rank among the three sheets, relative to sheet zero. -/
def mixedDepth (p q r : Bool) (i : Fin 3) : ℝ :=
  let z₀ : ℝ := (q.toNat : ℝ) + r.toNat
  (![z₀, (p.toNat : ℝ) + (!r).toNat, ((!p).toNat : ℝ) + (!q).toNat] i) - z₀

/-- The canonical heights have the required signs in physical pair order 01, 02, 12. -/
theorem mixedDepth_signs (p q r : Bool) (h : Compatible p q r) :
    heightSigns (mixedDepth p q r) = (r, q, p) := by
  cases p <;> cases q <;> cases r <;> simp [Compatible] at h
  all_goals norm_num [heightSigns, mixedDepth, Bool.toNat, Matrix.cons_val]

/-- Compatible signs give distinct overpass depths. -/
theorem mixedDepth_injective (p q r : Bool) (h : Compatible p q r) :
    Function.Injective (mixedDepth p q r) := by
  intro i j he
  cases p <;> cases q <;> cases r <;> simp [Compatible] at h
  all_goals fin_cases i <;> fin_cases j <;>
    norm_num [mixedDepth, Bool.toNat, Matrix.cons_val] at he <;> rfl

/-- On the two uniform inputs the new heights are exactly the existing heights. -/
theorem mixedDepth_uniform (b : Bool) : mixedDepth b b b = depth b := by
  funext i
  cases b <;> fin_cases i <;> norm_num [mixedDepth, Bool.toNat, depth, Matrix.cons_val]

/-- Reversing all three crossing signs reflects the chosen depths. -/
theorem mixedDepth_mirror (p q r : Bool) :
    mixedDepth (!p) (!q) (!r) = fun i => -mixedDepth p q r i := by
  funext i
  cases p <;> cases q <;> cases r <;> fin_cases i <;>
    norm_num [mixedDepth, Bool.toNat, Matrix.cons_val]

/-- The same two ordered transverse coordinates, now at arbitrary prescribed depths. -/
def heightTube (z : Fin 3 → ℝ) (s y : ℝ) (i : Fin 3) (n : Plane) : Plane × ℝ :=
  ((horizontal s y i + n.1, y), z i + n.2)

/-- Reflection of the lift reverses the depth coordinate of the normal frame. -/
theorem heightTube_mirror (p q r : Bool) (s y : ℝ) (i : Fin 3) (n : Plane) :
    heightTube (mixedDepth (!p) (!q) (!r)) s y i (n.1, -n.2) =
      let lift := heightTube (mixedDepth p q r) s y i n
      (lift.1, -lift.2) := by
  simp [heightTube, mixedDepth_mirror, add_comm]

/-- The prescribed height lift is smooth in the movie, strand and normal coordinates. -/
theorem heightTube_smooth (z : Fin 3 → ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x : (ℝ × ℝ) × Plane => heightTube z x.1.1 x.1.2 i x.2) := by
  fin_cases i <;> fun_prop [heightTube, horizontal, cutoff]

/-- The ordered transverse frame stays fixed outside the same active collar. -/
theorem heightTube_fixed (z : Fin 3 → ℝ) (s y : ℝ) (i : Fin 3) (n : Plane)
    (h : 1 / 8 ≤ y ^ 2) : heightTube z s y i n = heightTube z 0 y i n := by
  fin_cases i <;> simp [heightTube, horizontal, cutoff_exterior h]

/-- Distinct depths keep the lifted centre strands disjoint at every movie time. -/
theorem heightTube_disjoint (z : Fin 3 → ℝ) (hz : Function.Injective z)
    (s y y' : ℝ) {i j : Fin 3} (h : i ≠ j) :
    heightTube z s y i (0, 0) ≠ heightTube z s y' j (0, 0) := by
  intro he
  exact h (hz (by simpa [heightTube] using congrArg Prod.snd he))

/-- The three projected crossing levels are independent of the chosen lift heights. -/
theorem heightTube_crossings (z : Fin 3 → ℝ) (s y : ℝ) (hs : |s| ≤ 1 / 8) :
    ((heightTube z s y 0 (0, 0)).1 = (heightTube z s y 1 (0, 0)).1 ↔ y = s) ∧
    ((heightTube z s y 0 (0, 0)).1 = (heightTube z s y 2 (0, 0)).1 ↔ y = 0) ∧
    ((heightTube z s y 1 (0, 0)).1 = (heightTube z s y 2 (0, 0)).1 ↔ y = -s) := by
  simpa [heightTube] using crossing_levels s y hs

/-- Order the two sheets of a crossing with the overpass first. -/
def rankAt (z : Fin 3 → ℝ) (a : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  if z a.2 < z a.1 then a else a.swap

/-- Read the all-up crossing sign from the ordered actual projected tangents. -/
def signAt (z : Fin 3 → ℝ) (a : Fin 3 × Fin 3) : Bool :=
  let c := rankAt z a
  decide (0 < planarDet (tangent false c.1) (tangent false c.2))

/-- The determinants at the three physical pairs agree with the height comparisons. -/
theorem signAt_pairs (z : Fin 3 → ℝ) :
    (signAt z (0, 1), signAt z (0, 2), signAt z (1, 2)) = heightSigns z := by
  by_cases h01 : z 1 < z 0 <;> by_cases h02 : z 2 < z 0 <;> by_cases h12 : z 2 < z 1
  all_goals norm_num [signAt, rankAt, heightSigns, tangent, planarDet, h01, h02, h12]

/-- The measured sign survives an orientation-preserving planar chart change. -/
theorem signAt_planarChart (z : Fin 3 → ℝ) (a : Fin 3 × Fin 3) (φ : Plane → Plane)
    (s y : ℝ) (hy : y ^ 2 < 1 / 16)
    (meet : horizontal s y (rankAt z a).1 = horizontal s y (rankAt z a).2)
    (hφ : DifferentiableAt ℝ φ (horizontal s y (rankAt z a).1, y))
    (hJac : 0 < jacobian (fderiv ℝ φ (horizontal s y (rankAt z a).1, y))) :
    decide (0 < planarDet
        (deriv (fun v => φ (horizontal s v (rankAt z a).1, v)) y)
        (deriv (fun v => φ (horizontal s v (rankAt z a).2, v)) y)) = signAt z a := by
  rw [placed_determinant φ s y hy _ _ meet hφ]
  exact Bool.decide_congr (mul_pos_iff_of_pos_left hJac)

private theorem pairs_distinct (left : Bool) (i : Fin 3) :
    (pairs left i).1 ≠ (pairs left i).2 := by
  decide +revert

/-- In either word each designated overpass has strictly greater actual depth. -/
theorem rankAt_pairs (z : Fin 3 → ℝ) (hz : Function.Injective z)
    (left : Bool) (i : Fin 3) :
    z (rankAt z (pairs left i)).2 < z (rankAt z (pairs left i)).1 := by
  unfold rankAt
  split
  next h => exact h
  next h =>
    exact lt_of_le_of_ne (le_of_not_gt h) (fun he => pairs_distinct left i (hz he))

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}

/-- The exact primitive #269 endpoints in either sign order. -/
def mixedWord (left p q r : Bool) : Diagram P k (Fin 3) :=
  if left then leftSigned p q r else rightSigned p q r

/-- Each of the mixed expressions contains three crossing leaves. -/
theorem mixedWord_count (left p q r : Bool) :
    (mixedWord (P := P) (k := k) left p q r).crossings = 3 := by
  cases left <;> cases p <;> cases q <;> cases r <;> rfl

/-- The geometric sign labels match the leaves of the actual signed expression. -/
theorem mixedWord_crossingSign (left p q r : Bool) (h : Compatible p q r) (i : Fin 3) :
    Movie.Diagram.crossingSign (mixedWord (P := P) (k := k) left p q r)
        (i.cast (mixedWord_count left p q r).symm) =
      (bif signAt (mixedDepth p q r) (pairs left i) then .positive else .negative) := by
  have hs := signAt_pairs (mixedDepth p q r)
  rw [mixedDepth_signs p q r h] at hs
  have h01 := congrArg Prod.fst hs
  have h02 := congrArg (fun b : Bool × Bool × Bool => b.2.1) hs
  have h12 := congrArg (fun b : Bool × Bool × Bool => b.2.2) hs
  have hc : signAt (mixedDepth p q r) (pairs left i) =
      (if left then ![p, q, r] i else ![r, q, p] i) := by
    cases left <;> fin_cases i
    · exact h01
    · exact h02
    · exact h12
    · exact h12
    · exact h02
    · exact h01
  rw [hc]
  cases left <;> cases p <;> cases q <;> cases r <;> fin_cases i <;> rfl

/-- The like-oriented mixed charts keep the physical components and actual overpasses. -/
def mixedFramed (left p q r : Bool) (reference : Fin 3 → ℤ) :
    FramedDiagram P k (boundary (fun _ => true)) where
  diagram := mixedWord left p q r
  decoration :=
    { components := 3
      boundaryComponent := endSheet
      boundary_shape := by decide
      overComponent := fun i =>
        (rankAt (mixedDepth p q r) (pairs left (i.cast (mixedWord_count left p q r)))).1
      underComponent := fun i =>
        (rankAt (mixedDepth p q r) (pairs left (i.cast (mixedWord_count left p q r)))).2
      correction := reference }

/-- There is no self-writhe contribution at a crossing between distinct sheets. -/
theorem mixedFramed_selfWrithe (left p q r : Bool) (h : Compatible p q r)
    (reference : Fin 3 → ℤ) (i : Fin 3) :
    (mixedFramed (P := P) (k := k) left p q r reference).decoration.selfWrithe i = 0 := by
  unfold DiagramDecoration.selfWrithe
  apply Finset.sum_eq_zero
  intro j _
  apply DiagramDecoration.crossingContribution_of_mixed
  exact fun he => (rankAt_pairs (mixedDepth p q r) (mixedDepth_injective p q r h) left
    (j.cast (mixedWord_count left p q r))).ne (congrArg (mixedDepth p q r) he.symm)

/-- Either direction of the placed mixed R3 carries the same framed component ledger. -/
def mixedFramedTransport (left p q r : Bool) (h : Compatible p q r)
    (reference : Fin 3 → ℤ) :
    BlackboardTransport (mixedFramed (P := P) (k := k) left p q r reference)
      (mixedFramed (!left) p q r reference) where
  component := Equiv.refl _
  boundary _ := rfl
  writhe i :=
    (mixedFramed_selfWrithe (!left) p q r h reference i).trans
      (mixedFramed_selfWrithe left p q r h reference i).symm
  correction _ := rfl

end ExoticS4.Movie.R3Placement
