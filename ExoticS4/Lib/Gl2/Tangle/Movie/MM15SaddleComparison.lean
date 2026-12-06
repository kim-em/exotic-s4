/- The placed front saddle in T2 colour coordinates (BN l.956–978, F l.1346–1354). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15PlacedEntries
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15RecutEntries

/-!
# The front saddle after the MM15 recut

The calculation uses the actual entries of the placed chain map and the
explicit subdivision cylinders, retaining the free circle pigment until the
circle is split.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM15

open CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem iso_transport_val {C : Type} {X Y U V : FoamCat P k C}
    (hX : X = U) (hY : Y = V) (f : X ⟶ Y) (σ : U.E → Bool) (τ : V.E → Bool) :
    ((eqToIso hX).inv ≫ f ≫ (eqToIso hY).hom).val σ τ =
      f.val (σ ∘ cast (congrArg FoamCat.E hX)) (τ ∘ cast (congrArg FoamCat.E hY)) := by
  cases hX
  cases hY
  simp
  rfl

/-- A diagonal entry of the actual front saddle map, recut to the first
insertion in both adjacent webs. -/
def recutSaddleEntry (negativeFirst after i j : Bool) :
    stripStageObj (P := P) (k := k) after false i j (stripDegree i j + 0) 1 ⟶
      stripStageObj after true i j (stripDegree i j + 1) 1 :=
  (stripStageCylinder after false i j (stripDegree i j + 0)).hom ≫
    (eqToIso (placed_vertex negativeFirst after false i j)).inv ≫
    (placedSaddle negativeFirst after).f
      (stripVertex negativeFirst after false i j) (stripVertex negativeFirst after true i j) ≫
    (eqToIso (placed_vertex negativeFirst after true i j)).hom ≫
    (stripStageCylinder after true i j (stripDegree i j + 1)).inv

set_option maxHeartbeats 650000 in
-- Unfold the dependent arc types of the two placed vertices.
/-- The actual recut entry is a saddle with the prescribed boundary pigment.
At a circle vertex the independent target colour must match that pigment. -/
theorem recutSaddleEntry_coefficient (negativeFirst after i j : Bool)
    (σ : Fin 3 → Bool) (t : Bool) :
    let p := frontPigments after i j
    (recutSaddleEntry (P := P) (k := k) negativeFirst after i j).val
        (stripInitial after false i j σ false) (stripInitial after true i j σ t) =
      Web.chi (if hasCircle after true i j then t = σ p.1 else σ p.1 = σ p.2) *
        Spikes.T2.saddle P (σ p.1) (σ p.2) := by
  intro p
  let X := stripVertex (P := P) (k := k) negativeFirst after false i j
  let Y := stripVertex (P := P) (k := k) negativeFirst after true i j
  let φ := (placedSaddle (P := P) (k := k) negativeFirst after).f X Y
  let hX := placed_vertex (P := P) (k := k) negativeFirst after false i j
  let hY := placed_vertex (P := P) (k := k) negativeFirst after true i j
  simpa only [recutSaddleEntry, Category.assoc, stripEncode_initial] using
    (stripStageCylinder_transport_apply after false i j after true i j
      (stripDegree i j + 0) (stripDegree i j + 1) ((eqToIso hX).inv ≫ φ ≫ (eqToIso hY).hom)
      (stripInitial after false i j σ false) (stripInitial after true i j σ t)
      (stripInitial_adm after false i j σ false) (stripInitial_adm after true i j σ t)).trans
        (by
          rw [stripEncode_initial, stripEncode_initial, iso_transport_val]
          change placedSaddleEntry (P := P) (k := k) negativeFirst after i j i j
            (stripColour after false i j σ false) (stripColour after true i j σ t) = _
          rw [placedSaddleEntry_diagonal]
          exact frontSaddle_coefficient after i j σ t)

private theorem frontPigments_eq_of_circle (after i j : Bool)
    (h : hasCircle after true i j = true) :
    (frontPigments after i j).1 = (frontPigments after i j).2 := by
  decide +revert

/-- In the cup and dotted-cup coordinates, the split has entries `dot p` and
`1`. The cap weights are those of the dotted cap and undotted cap, respectively. -/
theorem recutSaddleEntry_split (negativeFirst after i j b : Bool)
    (σ : Fin 3 → Bool) (h : hasCircle after true i j = true) :
    let p := σ (frontPigments after i j).1
    (∑ t : Bool, (recutSaddleEntry (P := P) (k := k) negativeFirst after i j).val
        (stripInitial after false i j σ false) (stripInitial after true i j σ t) *
      (((P.r t)⁻¹ : Rˣ) : R) * (if b then 1 else Spikes.T2.dot P t)) =
      if b then 1 else Spikes.T2.dot P p := by
  dsimp only
  simp only [recutSaddleEntry_coefficient, h, frontPigments_eq_of_circle after i j h,
    Spikes.T2.saddle, Web.chi, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Units.mul_inv]

end ExoticS4.Gl2.Tangle.MovieMove.MM15
