module

public import ExoticS4.Paper.Handles.MatchedJacobian
public import ExoticS4.Paper.Characters.MatchingTrace

/-!
# Signed trace coordinates from the squared exterior traces

X 6102–6129 reconstructs three external commutator traces by polarization and
recovers the remaining two signed traces by division. The calculation works over a
commutative ring with the indicated ordinary denominators inverted.
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open ExoticS4.Characters PairTraceSquares

variable {R : Type} [CommRing R]

/-- The four signed polygon traces and the product trace of bar 45 (X l.6124–6129). -/
structure SignedHandleTraces (R : Type) where
  /-- The first self trace on bar 03. -/
  x : R
  /-- The second self trace on bar 03. -/
  y : R
  /-- The first self trace on bar 12. -/
  X : R
  /-- The second self trace on bar 12. -/
  Y : R
  /-- The product trace on bar 45. -/
  z : R

/-- The three squared exterior trace tuples in bar order 03, 12, 45 (X l.6105–6112). -/
def exteriorTraceSquares (a : ActiveData R) (t : SignedHandleTraces R) :
    Fin 3 → PairTraceSquares R :=
  ![ofTraces t.x t.y a.c03, ofTraces t.X t.Y a.c12, ofTraces t.X t.x t.z]

/-- Recover the signed traces from the three exterior trace tuples (X l.6102–6129).
The three divisors are `xc`, `YC`, and `Xx`, respectively. -/
def recoverExteriorTraces (half : R) (a : ActiveData R) (p : Fin 3 → PairTraceSquares R) :
    SignedHandleTraces R :=
  let x := (p 0).externalTrace half a.h03
  let y := (p 1).externalTrace half a.h12
  let Y := (p 2).externalTrace half 1
  let X := (p 1).mixed half * Ring.inverse (Y * a.c12)
  let z := (p 2).mixed half * Ring.inverse (X * x)
  ⟨x, y, X, Y, z⟩

private theorem recover_mul (m b : R) (hb : IsUnit b) :
    (m * Ring.inverse b) * b = m :=
  Ring.inverse_mul_cancel_right b m hb

private theorem recover_sq (m b v : R) (hb : IsUnit b) (hm : m ^ 2 = v * b ^ 2) :
    (m * Ring.inverse b) ^ 2 = v := by
  apply (hb.pow 2).mul_right_cancel
  rw [← mul_pow, recover_mul m b hb, hm]

private theorem square_eq_of_unit_sum {a b : R} (h : a ^ 2 = b ^ 2)
    (hu : IsUnit (a + b)) : a = b := by
  apply sub_eq_zero.mp
  apply hu.mul_right_cancel
  rw [zero_mul]
  linear_combination h

/-- The reconstruction recovers exactly the original signed trace coordinates
on the matching locus (X l.6102–6129). -/
theorem recoverExteriorTraces_exteriorTraceSquares (half : R) (hhalf : half * 2 = 1)
    (a : ActiveData R) (t : SignedHandleTraces R)
    (heq : IsMatched a.c03 a.h03 a.c12 a.h12 t.x t.y t.X t.Y (2 * t.z - t.X * t.x))
    (h12 : IsUnit (t.Y * a.c12)) (h45 : IsUnit (t.X * t.x)) :
    recoverExteriorTraces half a (exteriorTraceSquares a t) = t := by
  have hx : (ofTraces t.x t.y a.c03).externalTrace half a.h03 = t.x := by
    rw [externalTrace_ofTraces _ _ _ _ _ hhalf]
    linear_combination -heq.first
  have hy : (ofTraces t.X t.Y a.c12).externalTrace half a.h12 = t.y := by
    rw [externalTrace_ofTraces _ _ _ _ _ hhalf]
    linear_combination -heq.second
  have hY : (ofTraces t.X t.x t.z).externalTrace half 1 = t.Y := by
    rw [externalTrace_ofTraces _ _ _ _ _ hhalf]
    have hu : IsUnit (4 : R) := IsUnit.of_mul_eq_one (half ^ 2)
      (by linear_combination (2 * half + 1) * hhalf)
    apply hu.mul_left_cancel
    linear_combination heq.third
  have hX : (ofTraces t.X t.Y a.c12).mixed half * Ring.inverse (t.Y * a.c12) = t.X := by
    rw [mixed_ofTraces _ _ _ _ hhalf, mul_assoc t.X t.Y a.c12]
    exact Ring.mul_inverse_cancel_right _ _ h12
  have hz : (ofTraces t.X t.x t.z).mixed half * Ring.inverse (t.X * t.x) = t.z := by
    rw [mixed_ofTraces _ _ _ _ hhalf, mul_comm (t.X * t.x) t.z]
    exact Ring.mul_inverse_cancel_right _ _ h45
  change SignedHandleTraces.mk
    ((ofTraces t.x t.y a.c03).externalTrace half a.h03)
    ((ofTraces t.X t.Y a.c12).externalTrace half a.h12)
    ((ofTraces t.X t.Y a.c12).mixed half *
      Ring.inverse ((ofTraces t.X t.x t.z).externalTrace half 1 * a.c12))
    ((ofTraces t.X t.x t.z).externalTrace half 1)
    ((ofTraces t.X t.x t.z).mixed half * Ring.inverse
      (((ofTraces t.X t.Y a.c12).mixed half *
        Ring.inverse ((ofTraces t.X t.x t.z).externalTrace half 1 * a.c12)) *
        (ofTraces t.x t.y a.c03).externalTrace half a.h03)) = t
  rw [hx, hy, hY, hX, hz]

private theorem sqTrace_eq_of_signed (p : PairTraceSquares R) (half u v w : R)
    (hhalf : half * 2 = 1) (h₀ : u ^ 2 = p.left) (h₁ : v ^ 2 = p.right)
    (h₂ : w ^ 2 = p.product) (hm : p.mixed half = u * v * w) :
    ofTraces u v w = p := by
  have hdiff : (u * v - w) ^ 2 = p.quotient := by
    simp only [mixed, twiceMixed] at hm
    linear_combination 2 * hm - (p.left * p.right + p.product - p.quotient) * hhalf +
      v ^ 2 * h₀ + p.left * h₁ + h₂
  cases p
  simp only [ofTraces] at *
  congr

/-- Recovering signed coordinates and then squaring returns each prescribed
exterior trace. The sum in the hypothesis is the sign test on bar 03 from
X 6116–6122. The reconstructed coordinates satisfy all three matching equations
(X l.6124–6129). -/
theorem exteriorTraceSquares_recoverExteriorTraces (half : R) (hhalf : half * 2 = 1)
    (a : ActiveData R) (p : Fin 3 → PairTraceSquares R)
    (hm : ∀ i, ((p i).mixed half) ^ 2 = (p i).left * (p i).right * (p i).product)
    (hc : (p 0).product = a.c03 ^ 2) (hC : (p 1).product = a.c12 ^ 2)
    (hx : ((p 0).externalTrace half a.h03) ^ 2 = (p 0).left)
    (hy : ((p 1).externalTrace half a.h12) ^ 2 = (p 0).right)
    (hY : ((p 2).externalTrace half 1) ^ 2 = (p 1).right)
    (h45x : (p 2).right = (p 0).left) (h45X : (p 2).left = (p 1).left)
    (h03u : IsUnit ((recoverExteriorTraces half a p).x * a.c03))
    (h12u : IsUnit ((recoverExteriorTraces half a p).Y * a.c12))
    (h45u : IsUnit ((recoverExteriorTraces half a p).X * (recoverExteriorTraces half a p).x))
    (h03s : IsUnit ((p 0).mixed half * Ring.inverse ((recoverExteriorTraces half a p).x * a.c03) +
      (recoverExteriorTraces half a p).y)) :
    let t := recoverExteriorTraces half a p
    exteriorTraceSquares a t = p ∧
      IsMatched a.c03 a.h03 a.c12 a.h12 t.x t.y t.X t.Y (2 * t.z - t.X * t.x) := by
  let t := recoverExteriorTraces half a p
  let b := (p 0).mixed half * Ring.inverse (t.x * a.c03)
  have hx' : t.x ^ 2 = (p 0).left := hx
  have hy' : t.y ^ 2 = (p 0).right := hy
  have hY' : t.Y ^ 2 = (p 1).right := hY
  have hb : b ^ 2 = t.y ^ 2 := by
    apply recover_sq _ _ _ h03u
    rw [hm, mul_pow, hx', hy', hc]
    ring
  have hby : b = t.y := square_eq_of_unit_sum hb h03s
  have hm₀ : (p 0).mixed half = t.x * t.y * a.c03 := by
    have he := recover_mul ((p 0).mixed half) (t.x * a.c03) h03u
    change b * (t.x * a.c03) = _ at he
    rw [hby] at he
    linear_combination -he
  have hX : t.X ^ 2 = (p 1).left := by
    change ((p 1).mixed half * Ring.inverse (t.Y * a.c12)) ^ 2 = _
    apply recover_sq _ _ _ h12u
    rw [hm, mul_pow, hY', hC, mul_assoc]
  have hz : t.z ^ 2 = (p 2).product := by
    change ((p 2).mixed half * Ring.inverse (t.X * t.x)) ^ 2 = _
    apply recover_sq _ _ _ h45u
    rw [hm, mul_pow, hX, hx', h45x, h45X]
    ring
  have hm₁ : (p 1).mixed half = t.X * t.Y * a.c12 := by
    rw [mul_assoc]
    exact (recover_mul _ _ h12u).symm
  have hm₂ : (p 2).mixed half = t.X * t.x * t.z := by
    rw [mul_comm]
    exact (recover_mul _ _ h45u).symm
  have h₀ := sqTrace_eq_of_signed (p 0) half t.x t.y a.c03 hhalf hx' hy' hc.symm hm₀
  have h₁ := sqTrace_eq_of_signed (p 1) half t.X t.Y a.c12 hhalf hX hY' hC.symm hm₁
  have h₂ := sqTrace_eq_of_signed (p 2) half t.X t.x t.z hhalf
    (hX.trans h45X.symm) (hx'.trans h45x.symm) hz hm₂
  refine ⟨by funext i; fin_cases i <;> assumption, ⟨?_, ?_, ?_⟩⟩
  · change (p 0).externalTrace half a.h03 - 2 = _
    rw [← h₀, externalTrace_ofTraces _ _ _ _ _ hhalf]
    ring
  · change (p 1).externalTrace half a.h12 - 2 = _
    rw [← h₁, externalTrace_ofTraces _ _ _ _ _ hhalf]
    ring
  · change _ = _ + 4 * ((p 2).externalTrace half 1 - 2)
    rw [← h₂, externalTrace_ofTraces _ _ _ _ _ hhalf]
    ring

/-- The exterior test for the chosen minor, expressed using only the four squared
traces of each free pair and the fixed longitude parameters (X l.6105–6109,
6140–6146, 6174–6177). -/
def squaredExteriorMinor (half : R) (a : ActiveData R) (p : Fin 3 → PairTraceSquares R) : R :=
  2 ^ 10 * a.h03 ^ 2 * a.h12 ^ 2 * (p 2).left * (p 2).right *
    ((p 2).externalTrace half 1) ^ 2 * ((p 1).externalTrace half a.h12) ^ 2 *
    ((p 0).externalTrace half a.h03) ^ 2 *
    secondTracePivotSquare (p 0).left (p 0).right (p 0).product (p 0).quotient *
    secondTracePivotSquare (p 1).left (p 1).right (p 1).product (p 1).quotient *
    productTracePivotSquare (p 2).left (p 2).right (p 2).product (p 2).quotient

/-- The ordinary polynomial test used by the pivot is the pullback of a function of
the squared exterior traces (X l.6105–6109, 6140–6146, 6174–6177). This formula
holds before imposing the matching equations. -/
theorem eval_exteriorMinorTest {k : Type} [CommRing k] [Algebra k R]
    (a : ActiveData k) (v : Coordinate → R) (half : R) (hhalf : half * 2 = 1) :
    let c := algebraMap k R a.c03
    let C := algebraMap k R a.c12
    let h := algebraMap k R a.h03
    let H := algebraMap k R a.h12
    MvPolynomial.aeval v (exteriorMinorTest a) =
      squaredExteriorMinor half ⟨c, C, h, H⟩
        ![ofTraces (v (.inl .a03)) (v (.inl .b03)) c,
          ofTraces (v (.inl .a12)) (v (.inl .b12)) C,
          ofTraces (v (.inl .a45)) (v (.inl .b45)) (v (.inl .ab45))] := by
  have hlong (h a b c : R) : (ofTraces a b c).externalTrace half h =
      2 + h * (a ^ 2 + b ^ 2 + c ^ 2 - c * a * b - 4) := by
    rw [externalTrace_ofTraces _ _ _ _ _ hhalf]
    ring
  have hfree (a b d : R) : (ofTraces a b d).externalTrace half 1 =
      a ^ 2 + b ^ 2 + d ^ 2 - a * b * d - 2 := by
    rw [externalTrace_ofTraces _ _ _ _ _ hhalf]
    ring
  dsimp only
  simp only [exteriorMinorTest, squaredExteriorMinor, map_pow, map_mul, map_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [hfree, hlong, hlong]
  simp only [longitudeCommutator, freeCommutator, map_pow, map_add, map_mul, map_sub, map_ofNat,
    secondTracePivotSquare, productTracePivotSquare, ofTraces, handle, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C]

end ExoticS4.Handles.MatchedArcs
