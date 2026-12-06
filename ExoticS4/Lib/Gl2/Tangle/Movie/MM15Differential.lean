/- The two signed crossings in the MM15 strip (BN l.956–975; F l.1324–1354). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15SaddleComparison

/-!
# MM15 crossing coefficients

Both strips use the same order of cube vertices. The crossing coefficients
are computed before the circle splitting so that the split and merge use the
cap and cup weights of the generated foam category.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM15

open CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The initial smoothing state of a crossing edge. -/
def edgeSource (second other : Bool) : Bool × Bool :=
  if second then (other, false) else (false, other)

/-- The terminal smoothing state of a crossing edge. -/
def edgeTarget (second other : Bool) : Bool × Bool :=
  if second then (other, true) else (true, other)

/-- The boundary colours used by the crossing saddle. A split or merge has
only one boundary colour at the two active arcs. -/
def crossingPigments (after turned second other : Bool) : Fin 3 × Fin 3 :=
  if turned then
    if after then
      if second then (if other then (2, 2) else (0, 2))
      else if other then (0, 2) else (0, 0)
    else
      if second then (if other then (1, 2) else (2, 2))
      else if other then (1, 1) else (2, 1)
  else if second then (if other then (1, 2) else (0, 2)) else (0, 1)

/-- Whether the indexed strip resolution contains a bare circle. -/
def edgeHasCircle (after turned : Bool) (p : Bool × Bool) : Bool :=
  hasCircle after turned p.1 p.2

/-- The equality of pigments required by the crossing saddle. -/
abbrev edgeColourCondition (after turned second other : Bool)
    (σ : Fin 3 → Bool) (s t : Bool) : Prop :=
  let p := crossingPigments after turned second other
  if edgeHasCircle after turned (edgeSource second other) then s = σ p.1
  else if edgeHasCircle after turned (edgeTarget second other) then t = σ p.1
  else σ p.1 = σ p.2

private theorem edgeColourTable (after turned second other : Bool)
    (σ : Fin 3 → Bool) (s t : Bool) :
    let u := edgeSource second other
    let v := edgeTarget second other
    let p := crossingPigments after turned second other
    let S := stripColour after turned u.1 u.2 σ s
    let T := stripColour after turned v.1 v.2 σ t
    let a := crossingArcs after second 0
    let b := crossingArcs after second (siteArc second)
    (S = T ∧ S a = S b ↔ edgeColourCondition after turned second other σ s t) ∧
      (edgeColourCondition after turned second other σ s t → S a = σ p.1) := by
  decide +revert

omit [Invertible (2 : R)] in
/-- Before splitting off any circle, each crossing saddle carries the
listed pigment and preserves the three outgoing colours. -/
theorem crossingSaddle_coefficient (after turned second other : Bool)
    (σ : Fin 3 → Bool) (s t : Bool) :
    let u := edgeSource second other
    let v := edgeTarget second other
    let p := crossingPigments after turned second other
    (placedWeb after turned u.1 u.2).saddleMat P (crossingArcs after second 0)
        (crossingArcs after second (siteArc second))
        (stripColour after turned u.1 u.2 σ s) (stripColour after turned v.1 v.2 σ t) =
      Web.chi (edgeColourCondition after turned second other σ s t) *
        (P.r (σ p.1) : R) := by
  intro u v p
  obtain ⟨hc, ha⟩ := edgeColourTable after turned second other σ s t
  simp only [Web.saddleMat, Matrix.diagonal_apply, stripColour_adm, true_and]
  by_cases h : edgeColourCondition after turned second other σ s t
  · rw [ite_eq_left (hc.mpr h).1, Web.chi_pos (hc.mpr h).2, Web.chi_pos h, ha h]
  · rw [Web.chi_neg h, zero_mul]
    split_ifs with he
    · rw [Web.chi_neg fun ha => h (hc.mp ⟨he, ha⟩), zero_mul]
    · rfl

/-- The stored shift of a strip vertex, including the front saddle. -/
def vertexShift (turned : Bool) (p : Bool × Bool) : ℤ :=
  stripDegree p.1 p.2 + (if turned then 1 else 0)

/-- Transport an actual crossing differential to the web before the last
five subdivisions, with the first insertion still present. -/
def recutCrossingEntry (negativeFirst after turned : Bool) (u v : Bool × Bool) :
    stripStageObj (P := P) (k := k) after turned u.1 u.2 (vertexShift turned u) 1 ⟶
      stripStageObj after turned v.1 v.2 (vertexShift turned v) 1 :=
  let D := (saddleContext (P := P) (k := k) negativeFirst after).plug
    (.flat (if turned then front after else strip))
  (stripStageCylinder after turned u.1 u.2 (vertexShift turned u)).hom ≫
    (eqToIso (placed_vertex negativeFirst after turned u.1 u.2)).inv ≫
    D.complex.d (stripVertex negativeFirst after turned u.1 u.2)
      (stripVertex negativeFirst after turned v.1 v.2) ≫
    (eqToIso (placed_vertex negativeFirst after turned v.1 v.2)).hom ≫
    (stripStageCylinder after turned v.1 v.2 (vertexShift turned v)).inv

private theorem transport_val {C : Type} {X Y U V : FoamCat P k C}
    (hX : X = U) (hY : Y = V) (f : X ⟶ Y) (σ : U.E → Bool) (τ : V.E → Bool) :
    ((eqToIso hX).inv ≫ f ≫ (eqToIso hY).hom).val σ τ =
      f.val (σ ∘ cast (congrArg FoamCat.E hX)) (τ ∘ cast (congrArg FoamCat.E hY)) := by
  cases hX
  cases hY
  simp
  rfl

set_option maxHeartbeats 650000 in
-- Elaborate the two dependent strip vertex types.
/-- A coefficient of the recut differential evaluates the original
differential on the two encoded strip colourings. -/
theorem recutCrossingEntry_apply (negativeFirst after turned : Bool) (u v : Bool × Bool)
    (σ τ : Fin 3 → Bool) (s t : Bool) :
    (recutCrossingEntry (P := P) (k := k) negativeFirst after turned u v).val
        (stripInitial after turned u.1 u.2 σ s) (stripInitial after turned v.1 v.2 τ t) =
      placedDifferentialEntry (P := P) (k := k) negativeFirst after turned u.1 u.2 v.1 v.2
        (stripColour after turned u.1 u.2 σ s) (stripColour after turned v.1 v.2 τ t) := by
  let D := (saddleContext (P := P) (k := k) negativeFirst after).plug
    (.flat (if turned then front after else strip))
  let hX := placed_vertex (P := P) (k := k) negativeFirst after turned u.1 u.2
  let hY := placed_vertex (P := P) (k := k) negativeFirst after turned v.1 v.2
  let f := D.complex.d (stripVertex negativeFirst after turned u.1 u.2)
    (stripVertex negativeFirst after turned v.1 v.2)
  simpa only [recutCrossingEntry, Category.assoc, stripEncode_initial, transport_val,
    placedDifferentialEntry, hX, hY, f, D] using
    stripStageCylinder_transport_apply after turned u.1 u.2 after turned v.1 v.2
      (vertexShift turned u) (vertexShift turned v)
      ((eqToIso hX).inv ≫ f ≫ (eqToIso hY).hom)
      (stripInitial after turned u.1 u.2 σ s) (stripInitial after turned v.1 v.2 τ t)
      (stripInitial_adm after turned u.1 u.2 σ s) (stripInitial_adm after turned v.1 v.2 τ t)

private theorem stripInitial_bdOut (after turned i j : Bool) (σ : Fin 3 → Bool) (s : Bool) :
    (stripStage after turned i j 1).bdOut (stripInitial after turned i j σ s) = σ := by
  cases h : hasCircle after turned i j <;>
    simp [stripStage, stripInitial, h, Web.subdivide, Web.addCircle, Web.extend] <;> rfl

/-- The crossing differential has zero coefficients between distinct
outgoing boundary colours, including at the circle vertices. -/
theorem recutCrossingEntry_off_boundary (negativeFirst after turned : Bool) (u v : Bool × Bool)
    (σ τ : Fin 3 → Bool) (s t : Bool) (h : σ ≠ τ) :
    (recutCrossingEntry (P := P) (k := k) negativeFirst after turned u v).val
        (stripInitial after turned u.1 u.2 σ s) (stripInitial after turned v.1 v.2 τ t) = 0 :=
  Classical.byContradiction fun hn => h (by
    let f := recutCrossingEntry (P := P) (k := k) negativeFirst after turned u v
    have hc := f.property.supported
      (stripInitial after turned u.1 u.2 σ s) (stripInitial after turned v.1 v.2 τ t) hn
    simpa only [stripStageObj, stripInitial_bdOut] using hc.2.2.1)

/-- The original Koszul sign on the crossing edge. -/
def crossingSign (negativeFirst second other : Bool) : R :=
  if second && (negativeFirst == other) then -1 else 1

/-- The actual recut crossing entry has the T2 pigment and the original
Koszul sign. The independent circle colour is retained until delooping. -/
theorem recutCrossingEntry_coefficient (negativeFirst after turned second other : Bool)
    (σ : Fin 3 → Bool) (s t : Bool) :
    let u := edgeSource second other
    let v := edgeTarget second other
    let p := crossingPigments after turned second other
    (recutCrossingEntry (P := P) (k := k) negativeFirst after turned u v).val
        (stripInitial after turned u.1 u.2 σ s) (stripInitial after turned v.1 v.2 σ t) =
      crossingSign negativeFirst second other *
        (Web.chi (edgeColourCondition after turned second other σ s t) *
          (P.r (σ p.1) : R)) := by
  dsimp only
  rw [recutCrossingEntry_apply (P := P) (k := k) negativeFirst after turned
    (edgeSource second other) (edgeTarget second other) σ σ s t]
  cases second with
  | false =>
    simp only [edgeSource, edgeTarget, crossingSign, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, one_mul, placedDifferential_first]
    exact crossingSaddle_coefficient (P := P) after turned false other σ s t
  | true =>
    simp only [edgeSource, edgeTarget, crossingSign, Bool.true_and, ite_true]
    refine (congrFun (congrFun (placedDifferential_second (P := P) (k := k)
      negativeFirst after turned other) (stripColour after turned other false σ s))
      (stripColour after turned other true σ t)).trans ?_
    by_cases h : (negativeFirst == other) = true
    · simp only [h, ite_true, Matrix.neg_apply, neg_one_mul, neg_inj]
      exact crossingSaddle_coefficient (P := P) after turned true other σ s t
    · simp only [h, Bool.false_eq_true, ite_false, one_mul]
      exact crossingSaddle_coefficient (P := P) after turned true other σ s t

/-- The coefficient of a circle cup or cap at the selected pigment. -/
def circleWeight (t : Bool) (dotted : Bool) : R :=
  (((P.r t)⁻¹ : Rˣ) : R) * (if dotted then Spikes.T2.dot P t else 1)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem matchingState (p : Matching) (σ : Fin 3 → Bool) :
    (matching (P := P) (k := k) p).web.Adm σ := fun a h => (h ⟨a, rfl⟩).elim

/-- The weights on the source are those of the actual undotted and dotted cups. -/
theorem circleCup_weight (p : Matching) (σ : Fin 3 → Bool) (s a : Bool) :
    (if a then (matching (P := P) (k := k) p).circleDotCup.val σ (Web.extend s σ)
     else (matching (P := P) (k := k) p).circleCup.val σ (Web.extend s σ)) =
      circleWeight (P := P) s a := by
  let W := (matching (P := P) (k := k) p).web
  have hb : W.birthMat P σ (Web.extend s σ) = ((P.r s)⁻¹ : Rˣ) := by
    rw [Web.birthMat, Web.chi_pos ⟨matchingState (P := P) (k := k) p σ, rfl⟩, one_mul]
    rfl
  have hs : W.addCircle.Adm (Web.extend s σ) :=
    Web.addCircle_adm.mpr (matchingState (P := P) (k := k) p σ)
  cases a with
  | false => exact hb.trans (mul_one _).symm
  | true =>
    change (W.birthMat P ⬝ W.addCircle.dotMat P none) σ (Web.extend s σ) = _
    rw [Web.dotMat, Matrix.mul_diagonal, hb, Web.chi_pos hs, one_mul]
    rfl

/-- The target uses the cap dual to its chosen cup coordinate. -/
theorem circleCap_weight (p : Matching) (σ : Fin 3 → Bool) (t b : Bool) :
    (if b then (matching (P := P) (k := k) p).circleCap.val (Web.extend t σ) σ
     else (matching (P := P) (k := k) p).circleDotCap.val (Web.extend t σ) σ) =
      circleWeight (P := P) t (!b) := by
  let W := (matching (P := P) (k := k) p).web
  have hd : W.deathMat P (Web.extend t σ) σ = ((P.r t)⁻¹ : Rˣ) := by
    rw [Web.deathMat, Web.chi_pos ⟨matchingState (P := P) (k := k) p σ, rfl⟩, one_mul]
    rfl
  have ht : W.addCircle.Adm (Web.extend t σ) :=
    Web.addCircle_adm.mpr (matchingState (P := P) (k := k) p σ)
  cases b with
  | false =>
    change (W.addCircle.dotMat P none ⬝ W.deathMat P) (Web.extend t σ) σ = _
    rw [Web.dotMat, Matrix.diagonal_mul, hd, Web.chi_pos ht, one_mul, mul_comm]
    rfl
  | true => exact hd.trans (mul_one _).symm

/-- Apply the source cup or target cap weights to a recut edge. -/
def weightCrossing (sourceCircle targetCircle : Bool)
    (F : Bool → Bool → R) (a b : Bool) : R :=
  if sourceCircle then ∑ s : Bool, circleWeight (P := P) s a * F s false
  else if targetCircle then ∑ t : Bool, F false t * circleWeight (P := P) t (!b)
  else F false false

/-- Read an actual differential block in the cup and dotted-cup coordinates.
A cup on the source is paired with the dual cap on the target. -/
def readCrossingBlock (negativeFirst after turned : Bool) (u v : Bool × Bool)
    (σ : Fin 3 → Bool) (a b : Bool) : R :=
  weightCrossing (P := P) (edgeHasCircle after turned u) (edgeHasCircle after turned v)
    (fun s t => (recutCrossingEntry (P := P) (k := k) negativeFirst after turned u v).val
      (stripInitial after turned u.1 u.2 σ s) (stripInitial after turned v.1 v.2 σ t)) a b

/-- The four possible edges of the actual recut cube. -/
abbrev readCrossing (negativeFirst after turned second other : Bool)
    (σ : Fin 3 → Bool) (a b : Bool) : R :=
  readCrossingBlock (P := P) (k := k) negativeFirst after turned
    (edgeSource second other) (edgeTarget second other) σ a b

private theorem root_times_inv (t : Bool) (dotted : Bool) :
    (P.r t : R) * circleWeight (P := P) t dotted =
      if dotted then Spikes.T2.dot P t else 1 := by
  rw [circleWeight, ← mul_assoc, Units.mul_inv, one_mul]

private theorem inv_times_root (t : Bool) (dotted : Bool) :
    circleWeight (P := P) t dotted * (P.r t : R) =
      if dotted then Spikes.T2.dot P t else 1 :=
  (mul_comm _ _).trans (root_times_inv (P := P) t dotted)

private theorem readCrossing_formula (negativeFirst after turned second other : Bool)
    (σ : Fin 3 → Bool) (a b : Bool) :
    let u := edgeSource second other
    let v := edgeTarget second other
    let p := crossingPigments after turned second other
    readCrossing (P := P) (k := k) negativeFirst after turned second other σ a b =
      crossingSign negativeFirst second other *
        (if edgeHasCircle after turned u then (if a then Spikes.T2.dot P (σ p.1) else 1)
         else if edgeHasCircle after turned v then (if !b then Spikes.T2.dot P (σ p.1) else 1)
         else Spikes.T2.saddle P (σ p.1) (σ p.2)) := by
  dsimp only [readCrossing, readCrossingBlock]
  simp only [recutCrossingEntry_coefficient, weightCrossing, edgeColourCondition]
  by_cases hu : edgeHasCircle after turned (edgeSource second other) = true
  · simp only [hu, ite_true, Web.chi, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    rw [mul_left_comm, inv_times_root, mul_ite]
  by_cases hv : edgeHasCircle after turned (edgeTarget second other) = true
  · simp only [hu, hv, Bool.false_eq_true, ite_true, ite_false, Web.chi, ite_mul, one_mul,
      zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    rw [mul_assoc, root_times_inv, mul_ite]
  · simp only [hu, hv, Bool.false_eq_true, ite_false, Web.chi, Spikes.T2.saddle, ite_mul,
      mul_ite, one_mul, zero_mul, mul_zero]

/-- The through cube differential reads the four nonzero positions of
T2's braid matrix, for either strip placement and either crossing order. -/
theorem readCrossing_through (negativeFirst after second other : Bool) (σ : Fin 3 → Bool) :
    let u := edgeSource second other
    let v := edgeTarget second other
    readCrossing (P := P) (k := k) negativeFirst after false second other σ false false =
      Spikes.T2.braidD P (σ 0) (σ 1) (σ 2) (epsilon negativeFirst)
        (stripIndex v.1 v.2) (stripIndex u.1 u.2) := by
  cases negativeFirst <;> cases second <;> cases other <;>
    simp [readCrossing_formula, crossingSign, edgeHasCircle, hasCircle, crossingPigments,
      Spikes.T2.braidD, stripIndex, edgeSource, edgeTarget, epsilon]

/-- The T2 index of the chosen matching or circle summand. -/
def turnbackIndex (after : Bool) (p : Bool × Bool) (dotted : Bool) : Fin 5 :=
  if p.1 && p.2 then 4
  else if !p.1 && !p.2 then 0
  else if after then
    if p.1 then (if dotted then 2 else 1) else 3
  else
    if p.2 then (if dotted then 3 else 2) else 1

/-- The before and after turnback differential entries, read over the full
boundary colour set, are exactly the T2 matrices with their signed columns. -/
theorem readCrossing_turnback (negativeFirst after second other : Bool)
    (σ : Fin 3 → Bool) (a b : Bool) :
    let u := edgeSource second other
    let v := edgeTarget second other
    let D := if after then Spikes.T2.afterD P (σ 0) (σ 2) (epsilon negativeFirst)
      else Spikes.T2.beforeD P (σ 1) (σ 2) (epsilon negativeFirst)
    readCrossing (P := P) (k := k) negativeFirst after true second other σ a b =
      D (turnbackIndex after v b) (turnbackIndex after u a) := by
  cases negativeFirst <;> cases after <;> cases second <;> cases other <;> cases a <;> cases b <;>
    simp [readCrossing_formula, crossingSign, edgeHasCircle, hasCircle, crossingPigments,
      Spikes.T2.beforeD, Spikes.T2.afterD, turnbackIndex, edgeSource, edgeTarget, epsilon,
      Spikes.T2.saddle, eq_comm] <;> split_ifs <;> simp_all

private theorem readCrossingBlock_zero (negativeFirst after turned : Bool) (u v : Bool × Bool)
    (σ : Fin 3 → Bool) (a b : Bool)
    (h : stripDegree v.1 v.2 ≠ stripDegree u.1 u.2 + 1) :
    readCrossingBlock (P := P) (k := k) negativeFirst after turned u v σ a b = 0 := by
  let D := (saddleContext (P := P) (k := k) negativeFirst after).plug
    (.flat (if turned then front after else strip))
  let i := stripVertex (P := P) (k := k) negativeFirst after turned u.1 u.2
  let j := stripVertex (P := P) (k := k) negativeFirst after turned v.1 v.2
  have hd : D.complex.d i j = 0 := Classical.byContradiction fun hn =>
    h (by simpa only [D, i, j, placed_degree] using D.complex.d_deg i j hn)
  have he : recutCrossingEntry (P := P) (k := k) negativeFirst after turned u v = 0 := by
    have hd' := hd
    dsimp only [D, i, j] at hd'
    simp only [recutCrossingEntry, hd', Limits.zero_comp, Limits.comp_zero]
  simp only [readCrossingBlock, he, FoamCat.zero_val, Matrix.zero_apply, weightCrossing,
    mul_zero, zero_mul, Finset.sum_const_zero, ite_self]

/-- The through smoothing states in T2 order. -/
def throughStates : Fin 4 → Bool × Bool := ![(false, false), (true, false),
  (false, true), (true, true)]

/-- The turnback states in T2 order, with the dotted-cup coordinate indicated. -/
def turnbackStates (after : Bool) : Fin 5 → (Bool × Bool) × Bool :=
  if after then ![((false, false), false), ((true, false), false), ((true, false), true),
    ((false, true), false), ((true, true), false)]
  else ![((false, false), false), ((true, false), false), ((false, true), false),
    ((false, true), true), ((true, true), false)]

/-- The differential of the through cube, read after recutting. -/
def readPlacedBraidDifferential (negativeFirst after : Bool) (σ : Fin 3 → Bool) :
    Matrix (Fin 4) (Fin 4) R :=
  fun j i => readCrossingBlock (P := P) (k := k) negativeFirst after false
    (throughStates i) (throughStates j) σ false false

/-- The differential of either turnback cube, read after recutting and
splitting its circle. -/
def readPlacedTurnbackDifferential (negativeFirst after : Bool) (σ : Fin 3 → Bool) :
    Matrix (Fin 5) (Fin 5) R :=
  fun j i => readCrossingBlock (P := P) (k := k) negativeFirst after true
    (turnbackStates after i).1 (turnbackStates after j).1 σ
    (turnbackStates after i).2 (turnbackStates after j).2

set_option maxHeartbeats 950000 in
-- Check the possible indexed blocks, including the structural zeros.
/-- The full transported braid differential equals the T2 matrix. -/
theorem readPlacedBraidDifferential_eq (negativeFirst after : Bool) (σ : Fin 3 → Bool) :
    readPlacedBraidDifferential (P := P) (k := k) negativeFirst after σ =
      Spikes.T2.braidD P (σ 0) (σ 1) (σ 2) (epsilon negativeFirst) := by
  refine Matrix.ext fun j i => ?_
  fin_cases i <;> fin_cases j
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst after false
      (false, false) (false, false) σ false false (by decide)).trans rfl
  · exact readCrossing_through (P := P) (k := k) negativeFirst after false false σ
  · exact readCrossing_through (P := P) (k := k) negativeFirst after true false σ
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst after false
      (false, false) (true, true) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst after false
      (true, false) (false, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst after false
      (true, false) (true, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst after false
      (true, false) (false, true) σ false false (by decide)).trans rfl
  · exact readCrossing_through (P := P) (k := k) negativeFirst after true true σ
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst after false
      (false, true) (false, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst after false
      (false, true) (true, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst after false
      (false, true) (false, true) σ false false (by decide)).trans rfl
  · exact readCrossing_through (P := P) (k := k) negativeFirst after false true σ
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst after false
      (true, true) (false, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst after false
      (true, true) (true, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst after false
      (true, true) (false, true) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst after false
      (true, true) (true, true) σ false false (by decide)).trans rfl

set_option maxHeartbeats 1400000 in
-- The circle creates one more index in each turnback cube.
/-- Both full transported turnback differentials equal their T2 matrices. -/
theorem readPlacedTurnbackDifferential_eq (negativeFirst after : Bool) (σ : Fin 3 → Bool) :
    readPlacedTurnbackDifferential (P := P) (k := k) negativeFirst after σ =
      if after then Spikes.T2.afterD P (σ 0) (σ 2) (epsilon negativeFirst)
      else Spikes.T2.beforeD P (σ 1) (σ 2) (epsilon negativeFirst) := by
  refine Matrix.ext fun j i => ?_
  cases after <;> fin_cases i <;> fin_cases j
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (false, false) (false, false) σ false false (by decide)).trans rfl
  · exact readCrossing_turnback (P := P) (k := k) negativeFirst false false false σ false false
  · exact readCrossing_turnback (P := P) (k := k) negativeFirst false true false σ false false
  · exact readCrossing_turnback (P := P) (k := k) negativeFirst false true false σ false true
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (false, false) (true, true) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (true, false) (false, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (true, false) (true, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (true, false) (false, true) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (true, false) (false, true) σ false true (by decide)).trans rfl
  · exact readCrossing_turnback (P := P) (k := k) negativeFirst false true true σ false false
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (false, true) (false, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (false, true) (true, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (false, true) (false, true) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (false, true) (false, true) σ false true (by decide)).trans rfl
  · exact readCrossing_turnback (P := P) (k := k) negativeFirst false false true σ false false
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (false, true) (false, false) σ true false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (false, true) (true, false) σ true false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (false, true) (false, true) σ true false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (false, true) (false, true) σ true true (by decide)).trans rfl
  · exact readCrossing_turnback (P := P) (k := k) negativeFirst false false true σ true false
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (true, true) (false, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (true, true) (true, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (true, true) (false, true) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (true, true) (false, true) σ false true (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst false true
      (true, true) (true, true) σ false false (by decide)).trans rfl

  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (false, false) (false, false) σ false false (by decide)).trans rfl
  · exact readCrossing_turnback (P := P) (k := k) negativeFirst true false false σ false false
  · exact readCrossing_turnback (P := P) (k := k) negativeFirst true false false σ false true
  · exact readCrossing_turnback (P := P) (k := k) negativeFirst true true false σ false false
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (false, false) (true, true) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (true, false) (false, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (true, false) (true, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (true, false) (true, false) σ false true (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (true, false) (false, true) σ false false (by decide)).trans rfl
  · exact readCrossing_turnback (P := P) (k := k) negativeFirst true true true σ false false
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (true, false) (false, false) σ true false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (true, false) (true, false) σ true false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (true, false) (true, false) σ true true (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (true, false) (false, true) σ true false (by decide)).trans rfl
  · exact readCrossing_turnback (P := P) (k := k) negativeFirst true true true σ true false
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (false, true) (false, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (false, true) (true, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (false, true) (true, false) σ false true (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (false, true) (false, true) σ false false (by decide)).trans rfl
  · exact readCrossing_turnback (P := P) (k := k) negativeFirst true false true σ false false
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (true, true) (false, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (true, true) (true, false) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (true, true) (true, false) σ false true (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (true, true) (false, true) σ false false (by decide)).trans rfl
  · exact (readCrossingBlock_zero (P := P) (k := k) negativeFirst true true
      (true, true) (true, true) σ false false (by decide)).trans rfl

end ExoticS4.Gl2.Tangle.MovieMove.MM15
