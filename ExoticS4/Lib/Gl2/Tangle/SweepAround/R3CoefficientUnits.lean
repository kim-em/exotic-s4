/- Quantum units for the sweep coefficient equations, MWW lines 624–694. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3CoefficientMatching

/-!
# Quantum units for matching coefficients

The degree-one unit is the false pigment divided by two. The Gaussian
coefficient formulas use this same choice for both signed passages.
-/

public section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients

open scoped BigOperators

variable {R : Type} [CommRing R]

/-- The unit used to read a quantum-degree-one coefficient (MWW lines 624–667). -/
def quantumUnit [Invertible (2 : R)] (P : Pigments R) : Rˣ :=
  P.r false * (unitOfInvertible (2 : R))⁻¹

@[simp] theorem two_mul_quantumUnit [Invertible (2 : R)] (P : Pigments R) :
    2 * (quantumUnit P : R) = (P.r false : R) := by
  change (2 : R) * ((P.r false : R) * ⅟(2 : R)) = _
  rw [mul_left_comm, mul_invOf_self, mul_one]

private theorem pigment_mul_pigmentInv (c : Bool) : pigment c * pigmentInv c = 1 := by
  cases c <;> decide

private theorem pigmentHom_pigmentInv_eq (P : Pigments R) (c : Bool) :
    pigmentHom P (pigmentInv c) = (↑((P.r c)⁻¹) : R) * (P.r false : R) := by
  apply (P.r c).isUnit.mul_left_cancel
  calc
    (P.r c : R) * pigmentHom P (pigmentInv c) =
        pigmentHom P (pigment c * pigmentInv c) * (P.r false : R) := by
      rw [← pigmentHom_pigment_mul P c, map_mul]
      ring
    _ = (P.r c : R) * ((↑((P.r c)⁻¹) : R) * (P.r false : R)) := by
      rw [pigment_mul_pigmentInv, map_one, ← mul_assoc, Units.mul_inv]

private theorem labels_mem (c : Fin 3) : c ∈ labels := by
  fin_cases c <;> decide

private theorem cycles_mem (x y : State) (c : Fin 3) :
    c ∈ cycles x y ↔ representative x y c = c := by
  simp [cycles, labels_mem]

private theorem invariant_iff (x y : State) (b : SweepResolution) :
    matchingRelative x y ∈ colourStabilizer (bit b) ↔
      labels.all (fun c => bit b c == bit b (representative x y c)) = true := by
  rw [List.all_eq_true]
  exact ⟨fun h c _ => beq_iff_eq.mpr (eq_of_sameCycle h (representative_cycle x y c)),
    fun h c => by
      have he : representative x y (matchingRelative x y c) = representative x y c := by
        rw [matchingRelative_apply, representative_step]
      exact (beq_iff_eq.mp (h _ (labels_mem _))).trans
        ((congrArg (bit b) he).trans (beq_iff_eq.mp (h _ (labels_mem _))).symm)⟩

private theorem lam_representatives (P : Pigments R) (x y : State) (b : SweepResolution)
    (h : matchingRelative x y ∈ colourStabilizer (bit b)) :
    P.lam (matchingRelative x y) (bit b) =
      ((cycles x y).map fun c => (↑((P.r (bit b c))⁻¹) : R)).prod := by
  classical
  rw [P.lam_apply_of_mem h, Units.coe_prod]
  let f (c : Fin 3) : R := (↑((P.r (bit b c))⁻¹) : R)
  calc
    _ = ∏ c : {c : Fin 3 // representative x y c = c}, f c := by
      refine Fintype.prod_equiv (matchingCycleEquiv x y) _ _ fun C => ?_
      have hc := (matchingCycleEquiv x y).symm_apply_apply C
      rw [matchingCycleEquiv_symm_apply] at hc
      exact congrArg (fun t => (↑((P.r t)⁻¹) : R))
        (eq_of_sameCycle h (Quotient.exact ((Quotient.out_eq C).trans hc.symm)))
    _ = _ := by
      rw [← Finset.prod_subtype (cycles x y).toFinset
        (fun c => List.mem_toFinset.trans (cycles_mem x y c)) f]
      exact List.prod_toFinset f (by exact List.Nodup.filter _ (by decide : labels.Nodup))

private theorem theta_labels (P : Pigments R) (b : SweepResolution) :
    P.theta (bit b) = (labels.map fun c => (P.r (bit b c) : R)).prod := by
  simp only [Pigments.theta, labels, Fin.prod_univ_three, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, mul_assoc]

private theorem product_mul_constant {α : Type*} (l : List α) (f : α → R) (a : R) :
    (l.map fun c => f c * a).prod = (l.map f).prod * a ^ l.length := by
  change (l.map fun c => f c * Function.const α a c).prod = _
  rw [List.prod_map_mul (f := f) (g := Function.const α a), List.map_const_fun, List.prod_replicate]

/-- The undotted matching generator has exactly the certified weight once
the common unit is restored in its quantum degree (MWW lines 624–694). -/
theorem matchingWeight_eq [Invertible (2 : R)] (P : Pigments R)
    (back : Bool) (x y : State) (b : SweepResolution) :
    P.theta (bit b) * P.lam (matchingRelative x y) (bit b) =
      pigmentHom P (weight ⟨back, x, y, none⟩ b) *
        (quantumUnit P : R) ^ (3 - (cycles x y).length) := by
  by_cases h : matchingRelative x y ∈ colourStabilizer (bit b)
  · let n := (cycles x y).length
    let d := 3 - n
    let a := (labels.map fun c => pigment (bit b c)).prod
    let l := ((cycles x y).map fun c => pigmentInv (bit b c)).prod
    let u := (P.r false : R)
    have ht : P.theta (bit b) = pigmentHom P a * u ^ 3 := by
      rw [theta_labels]
      dsimp only [a]
      rw [map_list_prod, List.map_map]
      have hlen : labels.length = 3 := by decide
      simpa only [Function.comp_def, pigmentHom_pigment_mul, hlen] using
        product_mul_constant labels (fun c => pigmentHom P (pigment (bit b c))) (P.r false : R)
    have hl : pigmentHom P l = P.lam (matchingRelative x y) (bit b) * u ^ n := by
      rw [lam_representatives P x y b h]
      dsimp only [l]
      rw [map_list_prod, List.map_map]
      simpa only [Function.comp_def, pigmentHom_pigmentInv_eq] using
        product_mul_constant (cycles x y) (fun c => (↑((P.r (bit b c))⁻¹) : R)) (P.r false : R)
    have hd : d + n = 3 := Nat.sub_add_cancel (List.length_filter_le _ _)
    have hu : (2 : R) ^ d * (quantumUnit P : R) ^ d = u ^ d := by
      rw [← mul_pow, two_mul_quantumUnit]
    have hw : weight ⟨back, x, y, none⟩ b = 2 ^ d * a * l := by
      simp only [weight, (invariant_iff x y b).mp h, ite_true, Option.elim, mul_one]
      rfl
    rw [hw, map_mul, map_mul, map_pow, map_ofNat]
    apply ((P.r false).isUnit.pow n).mul_right_cancel
    change (_ * _) * u ^ n = _
    have hp : u ^ 3 = u ^ d * u ^ n := by rw [← pow_add, hd]
    rw [ht, hl, hp]
    linear_combination
      -(pigmentHom P a * P.lam (matchingRelative x y) (bit b) * u ^ n * u ^ n) * hu
  · simp only [P.lam_apply_of_not_mem h, mul_zero, weight,
      Bool.eq_false_iff.mpr (mt (invariant_iff x y b).mpr h), Bool.false_eq_true,
      ite_false, map_zero, zero_mul]

section Entries

open CategoryTheory

variable {P : Pigments R} {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The coefficients of any filtered degree-zero component read the
undotted weight in the same units as the finite certificate. -/
theorem matchingEntry_weight (s r : Bool)
    (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (i j : ResolvedState)
    (hd : degree ((s, s), r) i.val.resolution = degree ((r, s), s) j.val.resolution)
    (hfil : external false ((s, s), r) i.val.resolution ≤
      external true ((r, s), s) j.val.resolution) :
    ∃ a : k, ∀ b : SweepResolution,
      (matchingEntry s r F i j).val (bit b) (bit b) =
        if j.val.shift.degree - i.val.shift.degree = 3 - ((cycles i.val j.val).length : ℤ)
        then algebraMap k R a * (pigmentHom P (weight ⟨!s, i.val, j.val, none⟩ b) *
          (quantumUnit P : R) ^ (3 - (cycles i.val j.val).length))
        else 0 := by
  obtain ⟨a, ha⟩ := matchingEntry_shape s r F i j hd hfil
  refine ⟨a, fun b => ?_⟩
  split_ifs with h
  · rw [ha, ite_eq_left h]
    change (a • (Matrix.diagonal (P.theta * P.lam (matchingRelative i.val j.val)) :
      Matrix (Fin 3 → Bool) (Fin 3 → Bool) R)) (bit b) (bit b) = _
    rw [Matrix.smul_apply, Matrix.diagonal_apply_eq, Algebra.smul_def, Pi.mul_apply,
      matchingWeight_eq P (!s)]
  · rw [ha, ite_eq_right h]
    rfl

end Entries

/-- The measured saddle coefficient, in the original pigment units. -/
def saddleValue (P : Pigments R) (w : Bool) (x : SweepResolution) (j : Fin 3)
    (b : SweepResolution) (t : Bool) : R :=
  pigmentHom P (saddle w x j b t) * (P.r false : R)

/-- The raw circle factor is shared by the cup and cap. The dotted factor
includes the dot on the same circle pigment. -/
def circleFactor [Invertible (2 : R)] (P : Pigments R) (t : Bool) (dotted : Bool) : R :=
  if dotted then (P.r t : R) * ⅟(2 : R) else ↑((P.r t)⁻¹)

section CircleMaps

open scoped Web

variable {P : Pigments R} {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

private theorem inverse_mul_dot (t : Bool) :
    (↑((P.r t)⁻¹) : R) * P.dot (none : Option (Fin 3)) (Web.extend t (fun _ => false)) =
      (P.r t : R) * ⅟(2 : R) := by
  simp only [Pigments.dot, Web.extend_none, pow_two]
  rw [mul_left_comm (↑((P.r t)⁻¹) : R), ← mul_assoc (↑((P.r t)⁻¹) : R),
    Units.inv_mul, one_mul, mul_comm]

/-- In the bare-circle chart underlying the signed cube, either actual
delooping cup contributes the stated inverse or dotted pigment. -/
theorem circleCup_factor (w : Bool) (n : ℤ) (t dotted : Bool) (σ : Fin 3 → Bool) :
    let X : FoamCat P k (Fin 3) := ⟨Fin 3, smoothing w true, n⟩
    (if dotted then X.circleDotCup.val σ (Web.extend t σ)
      else X.circleCup.val σ (Web.extend t σ)) = circleFactor P t dotted := by
  dsimp only
  let W := smoothing w true
  have hb : W.birthMat P σ (Web.extend t σ) = ((P.r t)⁻¹ : Rˣ) := by
    rw [Web.birthMat, Web.chi_pos ⟨smoothing_adm w true σ, rfl⟩, one_mul]
    rfl
  cases dotted
  · exact hb
  · change (W.birthMat P ⬝ W.addCircle.dotMat P none) σ (Web.extend t σ) = _
    rw [Web.dotMat, Matrix.mul_diagonal, hb, Web.chi_pos
      (Web.addCircle_adm.mpr (smoothing_adm w true σ)), one_mul]
    exact inverse_mul_dot (P := P) t

/-- In the same chart the actual cap dual to the inclusion uses the same
circle factors, with dotted and undotted roles interchanged. -/
theorem circleCap_factor (w : Bool) (n : ℤ) (t dotted : Bool) (σ : Fin 3 → Bool) :
    let X : FoamCat P k (Fin 3) := ⟨Fin 3, smoothing w true, n⟩
    (if dotted then X.circleDotCap.val (Web.extend t σ) σ
      else X.circleCap.val (Web.extend t σ) σ) = circleFactor P t dotted := by
  dsimp only
  let W := smoothing w true
  have hb : W.deathMat P (Web.extend t σ) σ = ((P.r t)⁻¹ : Rˣ) := by
    rw [Web.deathMat, Web.chi_pos ⟨smoothing_adm w true σ, rfl⟩, one_mul]
    rfl
  cases dotted
  · exact hb
  · change (W.addCircle.dotMat P none ⬝ W.deathMat P) (Web.extend t σ) σ = _
    rw [Web.dotMat, Matrix.diagonal_mul, hb, Web.chi_pos
      (Web.addCircle_adm.mpr (smoothing_adm w true σ)), one_mul, mul_comm]
    exact inverse_mul_dot (P := P) t

end CircleMaps

private theorem pigment_mul_quantumUnit [Invertible (2 : R)] (P : Pigments R) (t : Bool) :
    pigmentHom P (pigment t) * (quantumUnit P : R) = (P.r t : R) * ⅟(2 : R) := by
  change pigmentHom P (pigment t) * ((P.r false : R) * ⅟(2 : R)) = _
  rw [← mul_assoc, pigmentHom_pigment_mul]

private theorem saddle_circle_factor [Invertible (2 : R)] (P : Pigments R) (a : Coeff)
    (t dot : Bool) :
    pigmentHom P a * (P.r false : R) * circleFactor P t dot =
      (if dot then pigmentHom P (2 * a * pigment t) else pigmentHom P (a * pigmentInv t)) *
        (quantumUnit P : R) ^ (if dot then 2 else 0) := by
  cases dot
  · simp only [Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one, map_mul, circleFactor,
      pigmentHom_pigmentInv_eq]
    ring
  · simp only [↓reduceIte, map_mul, map_ofNat, circleFactor]
    rw [← pigment_mul_quantumUnit, ← two_mul_quantumUnit P]
    ring

/-- The circle weights as read in the original split presentation. A
non-circle edge is a single saddle. At either side of the split circle, sum
the product of the saddle and the corresponding cup or cap over its pigment. -/
def edgeValue [Invertible (2 : R)] (P : Pigments R) (w : Bool) (j : Fin 3)
    (x y : State) (b : SweepResolution) : R :=
  match x.shift, y.shift with
  | .ordinary, .ordinary => saddleValue P w x.resolution j b false
  | .high, .ordinary => ([false, true].map fun t =>
      saddleValue P w x.resolution j b t * circleFactor P t false).sum
  | .low, .ordinary => ([false, true].map fun t =>
      saddleValue P w x.resolution j b t * circleFactor P t true).sum
  | .ordinary, .high => ([false, true].map fun t =>
      saddleValue P w y.resolution j b t * circleFactor P t true).sum
  | .ordinary, .low => ([false, true].map fun t =>
      saddleValue P w y.resolution j b t * circleFactor P t false).sum
  | _, _ => 0

/-- Restoring the quantum unit in the degree of each split saddle reproduces
its raw cap or cup factors (MWW lines 624–667). -/
theorem edgeWeight_eq [Invertible (2 : R)] (P : Pigments R) (w : Bool)
    (j : Fin 3) (x y : State) (b : SweepResolution) :
    edgeValue P w j x y b =
      pigmentHom P (edgeCoefficient w j x y b) *
        (quantumUnit P : R) ^ (Int.toNat (1 + y.shift.degree - x.shift.degree)) := by
  obtain ⟨x, sx⟩ := x
  obtain ⟨y, sy⟩ := y
  cases sx <;> cases sy
  all_goals simp only [edgeValue, edgeCoefficient, CircleShift.degree, saddleValue, map_zero,
    zero_mul, Int.reduceAdd, Int.reduceSub, Int.reduceToNat, pow_one, map_list_sum,
    List.map_map, Function.comp_def]
  · rw [map_mul, map_ofNat, mul_assoc, mul_left_comm (2 : R), two_mul_quantumUnit]
  all_goals simp only [saddle_circle_factor, Bool.false_eq_true, ↓reduceIte,
    ← List.sum_map_mul_right]

/-- The sum of raw local contributions for the specified physical cube indices. -/
def differentialValue [Invertible (2 : R)] (P : Pigments R) (w : Bool)
    (signs : SweepResolution) (x y : State) (b : SweepResolution) : R :=
  ((labels.filter (isEdge signs x.resolution y.resolution)).map fun j =>
    edgeValue P w j x y b).sum

/-- The unsigned quantum scaling is common to all terms of a differential
entry between two named summands, independent of the crossing sign. -/
theorem differentialWeight_eq [Invertible (2 : R)] (P : Pigments R) (w : Bool)
    (signs : SweepResolution) (x y : State) (b : SweepResolution) :
    differentialValue P w signs x y b = pigmentHom P (differential w signs x y b) *
      (quantumUnit P : R) ^ (Int.toNat (1 + y.shift.degree - x.shift.degree)) := by
  simp only [differentialValue, differential, edgeWeight_eq, ← List.sum_map_mul_right,
    map_list_sum, List.map_map, Function.comp_def]

end ExoticS4.Gl2.Tangle.ReidemeisterThree.SweepCoefficients
