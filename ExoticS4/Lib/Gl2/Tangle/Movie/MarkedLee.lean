/- Marked Lee comparisons for placed local movies (F l.1272–1283, 1302–1306). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MatchingLee
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM13
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM14
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10LeftEvents

/-!
# Lee comparisons for the mirrored negative MM13 chart and the MM14 cuts

The two MM13 readings use the separately signed cup, band and cap maps of
the left and right completions. MM14 uses the comparison of the two cuts
through their computed Reidemeister II survivors.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MovieMove

open CategoryTheory

variable {R S k : Type} [CommRing R] [CommRing S] [CommRing k]
  [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)] {P : Pigments R}

local notation "Read[" φ "]" => Cx.map (FoamCat.readSpecialization P φ)

namespace MM13

open FoamCat R10

/-- The two left/right cup–band readings give the same Lee movie map in the
mirrored negative chart, after placement in any presented exterior
(F l.1272–1283, 1302–1306, ETW Figure 12). -/
theorem lee_down (φ : R →ₐ[k] S) {C : Type} (H : DiagramContext P k Bool C) :
    Cx.Homotopic
      (Read[φ].map (H.map (X := .flat (twoArcs.shiftBy (-1)))
        (Y := .negative (twoArcs.shiftBy 1) false true Bool.false_ne_true)
        (LeftEvents.insertion twoArcs false ≫ LeftEvents.saddleDown twoArcs Bool.false_ne_true)))
      (Read[φ].map (H.map (X := .flat (twoArcs.shiftBy (-1)))
        (Y := .negative (twoArcs.shiftBy 1) false true Bool.false_ne_true)
        (RightEvents.insertion twoArcs true ≫
          RightEvents.saddleDown twoArcs Bool.false_ne_true))) := by
  exact (H.map_homotopic (.of_eq LeftEvents.downward)).map _

/-- The reverse split–cap readings give the same Lee movie map in every
presented exterior (F l.1272–1283, 1302–1306, ETW Figure 12). -/
theorem lee_up (φ : R →ₐ[k] S) {C : Type} (H : DiagramContext P k Bool C) :
    Cx.Homotopic
      (Read[φ].map (H.map (X := .negative twoArcs false true Bool.false_ne_true)
        (Y := .flat twoArcs) (LeftEvents.saddleUp ≫ LeftEvents.removal twoArcs false)))
      (Read[φ].map (H.map (X := .negative twoArcs false true Bool.false_ne_true)
        (Y := .flat twoArcs)
        (RightEvents.saddleUp twoArcs Bool.false_ne_true ≫ RightEvents.removal twoArcs true))) := by
  exact (H.map_homotopic (.of_eq LeftEvents.upward)).map _

/-- At the simple resolution of the downward chart, forgetting quantum degree
and specializing still detects the sign of the separately evaluated events
(F l.1302–1306, ETW Lemma 4.18). -/
theorem lee_down_entry (φ : R →ₐ[k] S) (right : Bool) :
    φ (((P.r false)⁻¹ : Rˣ) : R) ^ 2 *
      ((Read[φ].map (downComparisonChain (twoArcs (P := P) (k := k)) Bool.false_ne_true right)).f
        () false).val id id = 1 := by
  change φ (((P.r false)⁻¹ : Rˣ) : R) ^ 2 *
    φ (((downComparisonChain (twoArcs (P := P) (k := k)) Bool.false_ne_true right).f
      () false).val id id) = 1
  simpa only [downCoefficient, map_mul, map_pow, map_one] using
    congrArg φ (down_one (P := P) (k := k) right)

/-- Reversing just one of the two signed readings in the downward chart cannot
be absorbed by a Lee homotopy (F l.1302–1306, ETW Lemma 4.18). -/
theorem lee_down_not_homotopic_neg [CharZero S] (φ : R →ₐ[k] S) :
    ¬ Cx.Homotopic
      (Read[φ].map (downComparisonChain (twoArcs (P := P) (k := k)) Bool.false_ne_true false))
      (Read[φ].map (Cx.smulMap (-1 : k)
        (downComparisonChain twoArcs Bool.false_ne_true true))) := by
  rintro ⟨H⟩
  have hz : H.h = 0 := by
    refine Mat_.hom_ext _ _ fun i j => Classical.byContradiction fun hn => ?_
    exact (show (bif j then (1 : ℤ) else 0) ≠ 0 + (-1) from
      by cases (j : Bool) <;> decide) (H.deg i j hn)
  have heq := H.eq
  rw [hz, Limits.comp_zero, Limits.zero_comp, add_zero, zero_add] at heq
  have hcoeff := congrArg (fun f => φ (((P.r false)⁻¹ : Rˣ) : R) ^ 2 * f.val id id)
    (congrFun (congrFun heq ()) false)
  have hneg :
      ((Read[φ].map (Cx.smulMap (-1 : k)
        (downComparisonChain (twoArcs (P := P) (k := k)) Bool.false_ne_true true))).f
        () false).val id id =
      -((Read[φ].map (downComparisonChain (twoArcs (P := P) (k := k)) Bool.false_ne_true true)).f
        () false).val id id := by
    change φ (((-1 : k) •
      (downComparisonChain (twoArcs (P := P) (k := k)) Bool.false_ne_true true).f
        () false).val id id) = -φ _
    simp only [neg_one_smul, FoamCat.neg_val]
    let m : Matrix (Bool → Bool) (Bool → Bool) R :=
      ((downComparisonChain (twoArcs (P := P) (k := k)) Bool.false_ne_true true).f
        () false).val
    change φ ((-m) id id) = -φ (m id id)
    rw [Matrix.neg_apply, map_neg]
  rw [hneg, mul_neg, lee_down_entry φ false, lee_down_entry φ true] at hcoeff
  norm_num at hcoeff

end MM13

namespace MM14

/-- At either RII alignment, transporting the birth to the other presented
cut by the RII comparison agrees in the unfiltered Lee category
(F l.1272–1283, 1302–1306, Bar-Natan §8.3, l.1470–1475). -/
theorem lee_down (φ : R →ₐ[k] S) (parallel : Bool) :
    Cx.Homotopic
      (Read[φ].map ((down (P := P) (k := k) parallel false).map Event.map) ≫
        Read[φ].map (endpointComparison parallel).hom)
      (Read[φ].map ((down parallel true).map Event.map)) := by
  exact .of_eq ((Functor.map_comp _ _ _).symm.trans
    (congrArg Read[φ].map (down_endpointComparison parallel)))

/-- The corresponding death reading uses the same cut comparison in reverse
composition order (F l.1272–1283, 1302–1306, Bar-Natan §8.3, l.1470–1475). -/
theorem lee_up (φ : R →ₐ[k] S) (parallel : Bool) :
    Cx.Homotopic
      (Read[φ].map (endpointComparison (P := P) (k := k) parallel).hom ≫
        Read[φ].map ((up parallel true).map Event.map))
      (Read[φ].map ((up parallel false).map Event.map)) := by
  exact .of_eq ((Functor.map_comp _ _ _).symm.trans
    (congrArg Read[φ].map (up_endpointComparison parallel)))

end MM14
end ExoticS4.Gl2.Tangle.MovieMove
