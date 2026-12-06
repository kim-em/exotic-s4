/- Kernel verification of MWW Proposition 3.13, lines 686–694. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientData

/-!
# The twelve signed coefficient comparisons

In each of the four passages, nine of the coloured chain equations relate a
matching coefficient to one already determined, starting at the parallel
entry. Lean checks each such equation, including that its multiplier has
Gaussian norm a power of two. It then checks the comparison on all eight
boundary colourings with both circle summands.
-/

public section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients

open scoped BigOperators

/-- In order, the front matching generators and the back matching generators. -/
def coefficientVariables (r : Bool) : List Variable :=
  monomials true r false ++ monomials true r true

private theorem coefficientVariables_length (r : Bool) :
    (coefficientVariables r).length = 20 := by
  cases r <;> decide +kernel

private theorem states_length : states.length = 9 := by decide
private theorem resolutions_length : resolutions.length = 8 := by decide

private def variableAt (r : Bool) (i : Fin 20) : Variable :=
  (coefficientVariables r).get (i.cast (coefficientVariables_length r).symm)

private def entry (back : Bool) (x y : State) (boundary : SweepResolution)
    (v : Variable) : Coeff :=
  if v.back == back && v.source == x && v.target == y then weight v boundary else 0

private def chain (r back : Bool) (x y : State) (boundary : SweepResolution)
    (v : Variable) : Coeff :=
  if v.back != back then 0 else
    let s := !back
    let a := if v.target == y then differential false ((s, s), r) x v.source boundary else 0
    let b := if v.source == x then differential true ((r, s), s) v.target y boundary else 0
    if a == 0 && b == 0 then 0 else (a - b) * weight v boundary


private structure Step where
  back : Bool
  source : Fin 9
  target : Fin 9
  boundary : Fin 8
  known : Fin 20
  next : Fin 20

/-- A sequence of equations starting from the parallel coefficients (0 and 10).
Each equation will be checked against the signed cube and the matching span. -/
private def steps (r : Bool) : List Step :=
  if r then
    [⟨false, 1, 0, 0, 0, 1⟩, ⟨false, 2, 0, 0, 0, 2⟩, ⟨false, 3, 1, 0, 2, 3⟩,
      ⟨false, 3, 2, 0, 1, 4⟩, ⟨false, 4, 0, 0, 0, 5⟩, ⟨false, 7, 1, 0, 2, 9⟩,
      ⟨false, 8, 3, 0, 9, 6⟩, ⟨false, 6, 1, 0, 6, 7⟩, ⟨false, 6, 4, 0, 7, 8⟩,
      ⟨true, 0, 1, 0, 10, 11⟩, ⟨true, 0, 2, 0, 10, 14⟩, ⟨true, 1, 0, 0, 10, 15⟩,
      ⟨true, 2, 3, 0, 11, 18⟩, ⟨true, 3, 1, 0, 11, 12⟩, ⟨true, 1, 5, 0, 12, 16⟩,
      ⟨true, 3, 8, 0, 12, 13⟩, ⟨true, 1, 7, 0, 13, 17⟩, ⟨true, 3, 2, 0, 13, 19⟩]
  else
    [⟨false, 0, 4, 0, 0, 1⟩, ⟨false, 2, 0, 0, 0, 2⟩, ⟨false, 2, 5, 1, 2, 3⟩,
      ⟨false, 2, 7, 0, 3, 5⟩, ⟨false, 3, 4, 0, 5, 4⟩, ⟨false, 4, 0, 0, 0, 6⟩,
      ⟨false, 4, 5, 0, 1, 7⟩, ⟨false, 4, 7, 0, 6, 8⟩, ⟨false, 7, 1, 0, 2, 9⟩,
      ⟨true, 0, 1, 0, 10, 11⟩, ⟨true, 0, 2, 0, 10, 15⟩, ⟨true, 0, 4, 0, 10, 12⟩,
      ⟨true, 2, 3, 0, 11, 18⟩, ⟨true, 2, 7, 0, 12, 14⟩, ⟨true, 1, 7, 0, 14, 17⟩,
      ⟨true, 3, 8, 0, 14, 13⟩, ⟨true, 1, 5, 0, 13, 16⟩, ⟨true, 4, 5, 0, 16, 19⟩]

private def model (r : Bool) (i : Fin 20) : Coeff :=
  if i.val ∈ (if r then [3, 7, 12, 13, 15, 19] else [5, 8, 16, 17]) then -1 else 1

private def Step.row (r : Bool) (s : Step) (i : Fin 20) : Coeff :=
  chain r s.back (states.get (s.source.cast states_length.symm))
    (states.get (s.target.cast states_length.symm))
    (resolutions.get (s.boundary.cast resolutions_length.symm)) (variableAt r i)

private def conjugate (a : Coeff) : Coeff := ⟨a.re, -a.im⟩

private def unitCheck (a : Coeff) : Bool :=
  let norm := (a * conjugate a).re.toNat
  a * conjugate a == 2 ^ norm.log2

private def single (j : Fin 20) (c : Coeff) (i : Fin 20) : Coeff :=
  if i = j then c else 0

private def Step.scale (r : Bool) (s : Step) : Coeff :=
  s.row r s.next * model r s.next

private def Step.check (r : Bool) (s : Step) : Bool :=
  unitCheck (s.scale r) &&
    (List.finRange 20).all fun i => s.row r i ==
      single s.next (s.scale r * model r s.next) i -
        single s.known (s.scale r * model r s.known) i

private def checkSteps (r : Bool) : List Step → List (Fin 20) → Bool
  | [], known => (List.finRange 20).all known.contains
  | s :: ss, known =>
      known.contains s.known && (s.check r && checkSteps r ss (s.next :: known))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- Normalize the selected chain equations and check the eighteen multipliers together.
private theorem checkSteps_true (r : Bool) : checkSteps r (steps r) [0, 10] = true := by
  cases r <;> decide +kernel

private def testComparison (r : Bool) (x y : State) (b : SweepResolution) : Coeff :=
  ((List.finRange 20).map fun i =>
    (entry false x y b (variableAt r i) -
      phase x y * entry true x y b (variableAt r i)) * model r i).sum

private def checkComparisons (r : Bool) (x : State) : Bool :=
  states.all fun y =>
    if sweepEqualGradePair x.resolution y.resolution then
      resolutions.all fun b => testComparison r x y b == 0
    else true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- Check all target summands and all boundary colourings for each source summand.
private theorem checkComparisons_true (r : Bool) (i : Fin 9) :
    checkComparisons r (states.get (i.cast states_length.symm)) = true := by
  cases r <;> fin_cases i <;> decide +kernel

set_option maxHeartbeats 0 in
-- Compare with a singleton in the list computed from the signed matching degrees.
private theorem parallelEntry (r back : Bool) (i : Fin 20) :
    entry back parallel parallel parallel.resolution (variableAt r i) =
      single (if back then 10 else 0) 1 i := by
  cases r <;> cases back <;> decide +revert

variable {R : Type*} [CommRing R]

private def read (φ : Coeff →+* R) (v : Fin 20 → R) (a : Fin 20 → Coeff) : R :=
  ∑ i, φ (a i) * v i

/-- The normalized coefficient of a passage in one boundary colouring. -/
def coefficient (φ : Coeff →+* R) (r : Bool) (v : Fin 20 → R)
    (back : Bool) (x y : State) (b : SweepResolution) : R :=
  read φ v (fun i => entry back x y b (variableAt r i))

/-- The normalized coefficient of source differential followed by the map,
minus the map followed by target differential. -/
def chainEquation (φ : Coeff →+* R) (r : Bool) (v : Fin 20 → R)
    (back : Bool) (x y : State) (b : SweepResolution) : R :=
  read φ v (fun i => chain r back x y b (variableAt r i))

private theorem read_single (φ : Coeff →+* R) (v : Fin 20 → R) (j : Fin 20) (c : Coeff) :
    read φ v (single j c) = φ c * v j := by
  classical
  simp [read, single, apply_ite]

private theorem read_sub (φ : Coeff →+* R) (v : Fin 20 → R) (a b : Fin 20 → Coeff) :
    read φ v (fun i => a i - b i) = read φ v a - read φ v b := by
  simp only [read, map_sub, sub_mul, Finset.sum_sub_distrib]

private theorem read_mul (φ : Coeff →+* R) (v : Fin 20 → R) (c : Coeff)
    (a : Fin 20 → Coeff) :
    read φ v (fun i => c * a i) = φ c * read φ v a := by
  simp only [read, map_mul, mul_assoc, Finset.mul_sum]

private theorem eq_of_checkStep [Invertible (2 : R)] (φ : Coeff →+* R) (v : Fin 20 → R)
    (r : Bool) (s : Step) (h : s.check r = true) (hz : read φ v (s.row r) = 0) :
    φ (model r s.next) * v s.next = φ (model r s.known) * v s.known := by
  obtain ⟨hu, he⟩ := Bool.and_eq_true_iff.mp h
  have hrow : s.row r = fun i => single s.next (s.scale r * model r s.next) i -
      single s.known (s.scale r * model r s.known) i := by
    funext i
    exact beq_iff_eq.mp (List.all_eq_true.mp he i (List.mem_finRange i))
  rw [hrow, read_sub, read_single, read_single, map_mul, map_mul, mul_assoc, mul_assoc] at hz
  have hn := congrArg φ (beq_iff_eq.mp hu)
  rw [map_mul, map_pow, map_ofNat] at hn
  have hunit : IsUnit (φ (s.scale r)) :=
    isUnit_of_mul_isUnit_left (hn ▸ (isUnit_of_invertible (2 : R)).pow _)
  exact hunit.mul_right_inj.mp (sub_eq_zero.mp hz)

private theorem eq_of_checkSteps [Invertible (2 : R)] (φ : Coeff →+* R)
    (r : Bool) (v : Fin 20 → R) (ss : List Step) (known : List (Fin 20))
    (h : checkSteps r ss known = true) (hz : ∀ s ∈ ss, read φ v (s.row r) = 0)
    (hk : ∀ i ∈ known, φ (model r i) * v i = v 0) :
    ∀ i, φ (model r i) * v i = v 0 := by
  induction ss generalizing known with
  | nil =>
    intro i
    exact hk i (List.contains_iff_mem.mp (List.all_eq_true.mp h i (List.mem_finRange i)))
  | cons s ss ih =>
    obtain ⟨hm, hh⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hstep, hrest⟩ := Bool.and_eq_true_iff.mp hh
    apply ih _ hrest (fun j hj => hz j (List.mem_cons_of_mem _ hj))
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (eq_of_checkStep φ v r s hstep (hz s List.mem_cons_self)).trans
        (hk s.known (List.contains_iff_mem.mp hm))
    · exact hk j hj

private theorem model_square (r : Bool) (i : Fin 20) : model r i * model r i = 1 := by
  unfold model
  split_ifs <;> simp

private theorem model_parallel (r : Bool) : model r 0 = 1 ∧ model r 10 = 1 := by
  cases r <;> decide

/-- The twelve eligible resolution pairs, with both circle summands and all
eight boundary colourings, agree with the first-external-turnback phase.
The coefficient vectors may be arbitrary solutions of the filtered chain
equations with a common parallel coefficient. MWW Proposition 3.13,
lines 686–694. -/
theorem coefficient_eq_phase_mul [Invertible (2 : R)] (φ : Coeff →+* R) (r : Bool)
    (v : Fin 20 → R)
    (hpar : coefficient φ r v false parallel parallel parallel.resolution =
      coefficient φ r v true parallel parallel parallel.resolution)
    (hchain : ∀ back x y b, x ∈ states → y ∈ states → b ∈ resolutions →
      chainEquation φ r v back x y b = 0)
    (x y : State) (b : SweepResolution) (hx : x ∈ states) (hy : y ∈ states)
    (hb : b ∈ resolutions) (hxy : sweepEqualGradePair x.resolution y.resolution) :
    coefficient φ r v false x y b = φ (phase x y) * coefficient φ r v true x y b := by
  have hbase : v 0 = v 10 := by simpa [coefficient, parallelEntry, read_single] using hpar
  have hmodel := eq_of_checkSteps φ r v _ _ (checkSteps_true r)
    (fun s _ => hchain s.back _ _ _ (List.get_mem _ _) (List.get_mem _ _) (List.get_mem _ _))
    (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · rw [(model_parallel r).1, map_one, one_mul]
      · rw [(model_parallel r).2, map_one, one_mul, hbase])
  have hv (i : Fin 20) : v i = φ (model r i) * v 0 := by
    rw [← hmodel i, ← mul_assoc, ← map_mul, model_square, map_one, one_mul]
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
  have hc := checkComparisons_true r (j.cast states_length)
  simp only [Fin.cast_cast, Fin.cast_eq_self] at hc
  have hy' := List.all_eq_true.mp hc y hy
  rw [ite_eq_left hxy] at hy'
  have he := congrArg φ (beq_iff_eq.mp (List.all_eq_true.mp hy' b hb))
  rw [testComparison, ← List.ofFn_eq_map, Fin.sum_ofFn, map_sum, map_zero] at he
  apply sub_eq_zero.mp
  rw [coefficient, coefficient, ← read_mul, ← read_sub]
  rw [← zero_mul (v 0), ← he, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [hv i, map_mul, mul_assoc]

end ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients
