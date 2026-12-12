/-
Twisted cocenter label bijection and cable-seam algebra presentation (Paper X, Lemma 10.5).
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Twisted cocenter count and cable-seam cocenter algebra (Lemma 10.5)

Blueprint `blueprint/notes-C-sec8-10.md`, §C item 9 (Paper X, Lemma 10.5, l. 6314–6335).

In bidegree `(0, 0)`, the fixed twisted-cocenter labels `(ν, ν; λ)` satisfy `ν ≡ λ (mod 2)`,
and the monomials `t_L^i * t_R^j * b^ε` (`ε ∈ {0, 1}`) have highest labels
`(2i + ε, 2i + ε; 2j + ε)`, hitting each fixed label exactly once.

## Main definitions and results

* `TwistedLabel`, `twistedLabelEquiv`: explicit bijection between
  `{p : ℕ × ℕ // p.1 % 2 = p.2 % 2}` and `ℕ × ℕ × Fin 2` matching `(ν, λ)` with
  `(i, j, ε)` where `ν = 2 * i + ε` and `λ = 2 * j + ε`.
* `twistedSlice`, `twistedSlice_odd_eq_empty`, `card_twistedLabel_sum_eq`,
  `card_twistedSliceEven`, `card_twistedSliceOdd`: odd total-sum slices are empty, and the
  degree-`2 * d` slice has cardinality `2 * d + 1`, splitting into `d + 1` even-entry labels
  (`ε = 0`) and `d` odd-entry labels (`ε = 1`).
* `CableCocenterAlg R`: explicit commutative `R`-algebra model of
  `R[t_L, t_R][b] / (b² - t_L * t_R)` with generators `tL`, `tR`, `b`, relation
  `b_sq : b ^ 2 = tL * tR`, and universal property `lift` / `liftEquiv`.
* `monomialBasis`: explicit `R`-module basis of `CableCocenterAlg R` indexed by
  `TwistedLabel`, sending `(2i + ε, 2j + ε) ↦ tL^i * tR^j * b^ε`.
* `signInvolution`, `fixedSubalgebra_eq`, `veroneseHom_injective`, `isDomain`:
  the `R`-algebra involution `b ↦ -b` fixing `tL, tR` has fixed subalgebra equal to the image
  of `R[t_L, t_R]` whenever `IsRegular (2 : R)`, and the Veronese embedding `tL ↦ u²`,
  `tR ↦ v²`, `b ↦ u * v` is injective, showing `CableCocenterAlg R` is an integral domain
  whenever `R` is.
-/

@[expose] public section

namespace ExoticS4.TwistedCocenterCount

/-! ### Twisted cocenter labels and monomial bijection -/

/-- A fixed twisted-cocenter label `(ν, λ)` satisfying the parity condition `ν ≡ λ (mod 2)`. -/
abbrev TwistedLabel : Type :=
  {p : ℕ × ℕ // p.1 % 2 = p.2 % 2}

/-- Explicit bijection between fixed twisted-cocenter labels `(ν, λ)` (`ν ≡ λ (mod 2)`) and
monomial exponent triples `(i, j, ε)` with `ν = 2 * i + ε` and `λ = 2 * j + ε`. -/
def twistedLabelEquiv : TwistedLabel ≃ ℕ × ℕ × Fin 2 where
  toFun p := (p.val.1 / 2, p.val.2 / 2, ⟨p.val.1 % 2, Nat.mod_lt _ (by decide)⟩)
  invFun t := ⟨(2 * t.1 + t.2.2.val, 2 * t.2.1 + t.2.2.val), by omega⟩
  left_inv p := by
    rcases p with ⟨⟨ν, lam⟩, h⟩
    apply Subtype.ext
    apply Prod.ext <;> dsimp only <;> omega
  right_inv t := by
    rcases t with ⟨i, j, ⟨e, he⟩⟩
    refine Prod.ext (by dsimp only; omega)
      (Prod.ext (by dsimp only; omega) (Fin.ext (by dsimp only; omega)))

@[simp]
theorem twistedLabelEquiv_apply (p : TwistedLabel) :
    twistedLabelEquiv p = (p.val.1 / 2, p.val.2 / 2, ⟨p.val.1 % 2, Nat.mod_lt _ (by decide)⟩) :=
  rfl

@[simp]
theorem twistedLabelEquiv_symm_apply (i j : ℕ) (ε : Fin 2) :
    (twistedLabelEquiv.symm (i, j, ε)).val = (2 * i + ε.val, 2 * j + ε.val) :=
  rfl

theorem twistedLabel_fst_eq (p : TwistedLabel) :
    p.val.1 = 2 * (twistedLabelEquiv p).1 + (twistedLabelEquiv p).2.2.val := by
  have := congrArg (fun q : TwistedLabel => q.val.1) (twistedLabelEquiv.symm_apply_apply p)
  simpa using this.symm

theorem twistedLabel_snd_eq (p : TwistedLabel) :
    p.val.2 = 2 * (twistedLabelEquiv p).2.1 + (twistedLabelEquiv p).2.2.val := by
  have := congrArg (fun q : TwistedLabel => q.val.2) (twistedLabelEquiv.symm_apply_apply p)
  simpa using this.symm

theorem twistedLabel_sum_eq (p : TwistedLabel) :
    p.val.1 + p.val.2 =
      2 * ((twistedLabelEquiv p).1 + (twistedLabelEquiv p).2.1 +
        (twistedLabelEquiv p).2.2.val) := by
  have h1 := twistedLabel_fst_eq p
  have h2 := twistedLabel_snd_eq p
  omega

/-! ### Degree-slice cardinalities -/

/-- The finite slice of twisted-cocenter labels `(ν, λ)` with total degree `ν + λ = n`. -/
def twistedSlice (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
    (fun p => p.1 + p.2 = n ∧ p.1 % 2 = p.2 % 2)

@[simp]
theorem mem_twistedSlice {n : ℕ} {p : ℕ × ℕ} :
    p ∈ twistedSlice n ↔ p.1 + p.2 = n ∧ p.1 % 2 = p.2 % 2 := by
  simp only [twistedSlice, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h
  omega

/-- Every odd total-sum slice of twisted-cocenter labels is empty. -/
theorem twistedSlice_odd_eq_empty (d : ℕ) : twistedSlice (2 * d + 1) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_twistedSlice] at hp
  omega

theorem card_twistedSlice_odd (d : ℕ) : (twistedSlice (2 * d + 1)).card = 0 := by
  rw [twistedSlice_odd_eq_empty, Finset.card_empty]

/-- The degree-`2 * d` slice of twisted-cocenter labels has cardinality `2 * d + 1`. -/
theorem card_twistedLabel_sum_eq (d : ℕ) : (twistedSlice (2 * d)).card = 2 * d + 1 := by
  conv_rhs => rw [← Finset.card_range (2 * d + 1)]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    rw [mem_twistedSlice] at hp
    rw [Finset.mem_range]
    omega
  · intro p hp q hq hpq
    rw [mem_twistedSlice] at hp hq
    exact Prod.ext hpq (by omega)
  · intro a ha
    rw [Finset.mem_range] at ha
    exact ⟨(a, 2 * d - a), by rw [mem_twistedSlice]; omega, rfl⟩

/-- The even-entry subslice of `twistedSlice (2 * d)` (corresponding to `ε = 0`, `t_L^i t_R^j`). -/
def twistedSliceEven (d : ℕ) : Finset (ℕ × ℕ) :=
  (twistedSlice (2 * d)).filter (fun p => p.1 % 2 = 0)

/-- The odd-entry subslice of `twistedSlice (2 * d)` (corresponding to `ε = 1`, `t_L^i t_R^j b`). -/
def twistedSliceOdd (d : ℕ) : Finset (ℕ × ℕ) :=
  (twistedSlice (2 * d)).filter (fun p => p.1 % 2 = 1)

/-- The even-entry degree-`2 * d` slice (`ε = 0`) has cardinality `d + 1`. -/
theorem card_twistedSliceEven (d : ℕ) : (twistedSliceEven d).card = d + 1 := by
  conv_rhs => rw [← Finset.card_range (d + 1)]
  refine Finset.card_bij (fun p _ => p.1 / 2) ?_ ?_ ?_
  · intro p hp
    simp only [twistedSliceEven, Finset.mem_filter, mem_twistedSlice] at hp
    rw [Finset.mem_range]
    omega
  · intro p hp q hq hpq
    simp only [twistedSliceEven, Finset.mem_filter, mem_twistedSlice] at hp hq
    exact Prod.ext (by omega) (by omega)
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨(2 * i, 2 * (d - i)), ?_, by omega⟩
    simp only [twistedSliceEven, Finset.mem_filter, mem_twistedSlice]
    omega

/-- The odd-entry degree-`2 * d` slice (`ε = 1`) has cardinality `d`. -/
theorem card_twistedSliceOdd (d : ℕ) : (twistedSliceOdd d).card = d := by
  conv_rhs => rw [← Finset.card_range d]
  refine Finset.card_bij (fun p _ => p.1 / 2) ?_ ?_ ?_
  · intro p hp
    simp only [twistedSliceOdd, Finset.mem_filter, mem_twistedSlice] at hp
    rw [Finset.mem_range]
    omega
  · intro p hp q hq hpq
    simp only [twistedSliceOdd, Finset.mem_filter, mem_twistedSlice] at hp hq
    exact Prod.ext (by omega) (by omega)
  · intro i hi
    rw [Finset.mem_range] at hi
    refine ⟨(2 * i + 1, 2 * (d - 1 - i) + 1), ?_, by omega⟩
    simp only [twistedSliceOdd, Finset.mem_filter, mem_twistedSlice]
    omega

theorem card_twistedSliceEven_add_odd (d : ℕ) :
    (twistedSliceEven d).card + (twistedSliceOdd d).card = (twistedSlice (2 * d)).card := by
  rw [card_twistedSliceEven, card_twistedSliceOdd, card_twistedLabel_sum_eq]
  omega

/-! ### The cable-seam cocenter algebra `R[t_L, t_R][b] / (b² - t_L * t_R)` -/

/-- Explicit model of the cable-seam cocenter algebra
`R[t_L, t_R][b] / (b² - t_L * t_R)` as pairs `(even, odd)` of polynomials in
`R[t_L, t_R]` representing `even + odd * b`. -/
@[ext]
structure CableCocenterAlg (R : Type*) [CommRing R] where
  /-- The coefficient of `1` in `R[t_L, t_R]`. -/
  even : MvPolynomial (Fin 2) R
  /-- The coefficient of `b` in `R[t_L, t_R]`. -/
  odd : MvPolynomial (Fin 2) R

namespace CableCocenterAlg

noncomputable section

variable {R : Type*} [CommRing R]

instance : Zero (CableCocenterAlg R) := ⟨⟨0, 0⟩⟩
instance : One (CableCocenterAlg R) := ⟨⟨1, 0⟩⟩
instance : Add (CableCocenterAlg R) := ⟨fun x y => ⟨x.even + y.even, x.odd + y.odd⟩⟩
instance : Neg (CableCocenterAlg R) := ⟨fun x => ⟨-x.even, -x.odd⟩⟩
instance : Sub (CableCocenterAlg R) := ⟨fun x y => ⟨x.even - y.even, x.odd - y.odd⟩⟩
instance : Mul (CableCocenterAlg R) :=
  ⟨fun x y =>
    ⟨x.even * y.even + MvPolynomial.X 0 * MvPolynomial.X 1 * x.odd * y.odd,
     x.even * y.odd + x.odd * y.even⟩⟩
instance : SMul ℕ (CableCocenterAlg R) := ⟨fun n x => ⟨n • x.even, n • x.odd⟩⟩
instance : SMul ℤ (CableCocenterAlg R) := ⟨fun n x => ⟨n • x.even, n • x.odd⟩⟩
instance : NatCast (CableCocenterAlg R) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (CableCocenterAlg R) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] theorem zero_even : (0 : CableCocenterAlg R).even = 0 := rfl
@[simp] theorem zero_odd : (0 : CableCocenterAlg R).odd = 0 := rfl
@[simp] theorem one_even : (1 : CableCocenterAlg R).even = 1 := rfl
@[simp] theorem one_odd : (1 : CableCocenterAlg R).odd = 0 := rfl
@[simp] theorem add_even (x y : CableCocenterAlg R) : (x + y).even = x.even + y.even := rfl
@[simp] theorem add_odd (x y : CableCocenterAlg R) : (x + y).odd = x.odd + y.odd := rfl
@[simp] theorem neg_even (x : CableCocenterAlg R) : (-x).even = -x.even := rfl
@[simp] theorem neg_odd (x : CableCocenterAlg R) : (-x).odd = -x.odd := rfl
@[simp] theorem sub_even (x y : CableCocenterAlg R) : (x - y).even = x.even - y.even := rfl
@[simp] theorem sub_odd (x y : CableCocenterAlg R) : (x - y).odd = x.odd - y.odd := rfl

@[simp]
theorem mul_even (x y : CableCocenterAlg R) :
    (x * y).even = x.even * y.even + MvPolynomial.X 0 * MvPolynomial.X 1 * x.odd * y.odd :=
  rfl

@[simp]
theorem mul_odd (x y : CableCocenterAlg R) :
    (x * y).odd = x.even * y.odd + x.odd * y.even :=
  rfl

@[simp] theorem nsmul_even (n : ℕ) (x : CableCocenterAlg R) : (n • x).even = n • x.even := rfl
@[simp] theorem nsmul_odd (n : ℕ) (x : CableCocenterAlg R) : (n • x).odd = n • x.odd := rfl
@[simp] theorem zsmul_even (n : ℤ) (x : CableCocenterAlg R) : (n • x).even = n • x.even := rfl
@[simp] theorem zsmul_odd (n : ℤ) (x : CableCocenterAlg R) : (n • x).odd = n • x.odd := rfl
@[simp] theorem natCast_even (n : ℕ) : (n : CableCocenterAlg R).even = n := rfl
@[simp] theorem natCast_odd (n : ℕ) : (n : CableCocenterAlg R).odd = 0 := rfl
@[simp] theorem intCast_even (n : ℤ) : (n : CableCocenterAlg R).even = n := rfl
@[simp] theorem intCast_odd (n : ℤ) : (n : CableCocenterAlg R).odd = 0 := rfl

instance : CommRing (CableCocenterAlg R) where
  add_assoc _ _ _ := by apply CableCocenterAlg.ext <;> simp [add_assoc]
  zero_add _ := by apply CableCocenterAlg.ext <;> simp
  add_zero _ := by apply CableCocenterAlg.ext <;> simp
  nsmul n x := n • x
  nsmul_zero _ := by apply CableCocenterAlg.ext <;> simp
  nsmul_succ _ _ := by apply CableCocenterAlg.ext <;> simp [add_smul]
  zsmul n x := n • x
  zsmul_zero' _ := by apply CableCocenterAlg.ext <;> simp
  zsmul_succ' _ _ := by apply CableCocenterAlg.ext <;> simp [add_smul, add_comm]
  zsmul_neg' _ _ := by apply CableCocenterAlg.ext <;> (simp; ring)
  neg_add_cancel _ := by apply CableCocenterAlg.ext <;> simp
  sub_eq_add_neg _ _ := by apply CableCocenterAlg.ext <;> simp [sub_eq_add_neg]
  add_comm _ _ := by apply CableCocenterAlg.ext <;> simp [add_comm]
  left_distrib _ _ _ := by apply CableCocenterAlg.ext <;> (simp; ring)
  right_distrib _ _ _ := by apply CableCocenterAlg.ext <;> (simp; ring)
  zero_mul _ := by apply CableCocenterAlg.ext <;> simp
  mul_zero _ := by apply CableCocenterAlg.ext <;> simp
  mul_assoc _ _ _ := by apply CableCocenterAlg.ext <;> (simp; ring)
  one_mul _ := by apply CableCocenterAlg.ext <;> simp
  mul_one _ := by apply CableCocenterAlg.ext <;> simp
  mul_comm _ _ := by apply CableCocenterAlg.ext <;> (simp; ring)
  natCast_zero := by apply CableCocenterAlg.ext <;> simp
  natCast_succ _ := by apply CableCocenterAlg.ext <;> simp
  intCast_ofNat _ := by apply CableCocenterAlg.ext <;> simp
  intCast_negSucc _ := by apply CableCocenterAlg.ext <;> simp

instance : SMul R (CableCocenterAlg R) :=
  ⟨fun r x => ⟨r • x.even, r • x.odd⟩⟩

@[simp] theorem smul_even (r : R) (x : CableCocenterAlg R) : (r • x).even = r • x.even := rfl
@[simp] theorem smul_odd (r : R) (x : CableCocenterAlg R) : (r • x).odd = r • x.odd := rfl

instance : Algebra R (CableCocenterAlg R) where
  algebraMap :=
    { toFun := fun r => ⟨MvPolynomial.C r, 0⟩
      map_one' := by apply CableCocenterAlg.ext <;> simp
      map_mul' := fun _ _ => by apply CableCocenterAlg.ext <;> simp
      map_zero' := by apply CableCocenterAlg.ext <;> simp
      map_add' := fun _ _ => by apply CableCocenterAlg.ext <;> simp }
  commutes' _ _ := mul_comm _ _
  smul_def' r x := by apply CableCocenterAlg.ext <;> simp [MvPolynomial.smul_eq_C_mul]

@[simp]
theorem algebraMap_even (r : R) :
    (algebraMap R (CableCocenterAlg R) r).even = MvPolynomial.C r :=
  rfl

@[simp]
theorem algebraMap_odd (r : R) :
    (algebraMap R (CableCocenterAlg R) r).odd = 0 :=
  rfl

/-- The left boundary trace generator `t_L`. -/
def tL : CableCocenterAlg R := ⟨MvPolynomial.X 0, 0⟩

/-- The right boundary trace generator `t_R`. -/
def tR : CableCocenterAlg R := ⟨MvPolynomial.X 1, 0⟩

/-- The cable-seam class `b` satisfying `b² = t_L * t_R`. -/
def b : CableCocenterAlg R := ⟨0, 1⟩

@[simp] theorem tL_even : (tL : CableCocenterAlg R).even = MvPolynomial.X 0 := rfl
@[simp] theorem tL_odd : (tL : CableCocenterAlg R).odd = 0 := rfl
@[simp] theorem tR_even : (tR : CableCocenterAlg R).even = MvPolynomial.X 1 := rfl
@[simp] theorem tR_odd : (tR : CableCocenterAlg R).odd = 0 := rfl
@[simp] theorem b_even : (b : CableCocenterAlg R).even = 0 := rfl
@[simp] theorem b_odd : (b : CableCocenterAlg R).odd = 1 := rfl

/-- The defining quadratic relation `b² = t_L * t_R` of the cable-seam cocenter algebra. -/
theorem b_sq : (b : CableCocenterAlg R) ^ 2 = tL * tR := by
  apply CableCocenterAlg.ext <;> simp [sq]

/-- The canonical inclusion `R[t_L, t_R] →ₐ[R] CableCocenterAlg R` sending `p ↦ (p, 0)`. -/
def ofPoly : MvPolynomial (Fin 2) R →ₐ[R] CableCocenterAlg R where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' _ _ := by apply CableCocenterAlg.ext <;> simp
  map_zero' := rfl
  map_add' _ _ := by apply CableCocenterAlg.ext <;> simp
  commutes' _ := rfl

@[simp] theorem ofPoly_even (p : MvPolynomial (Fin 2) R) : (ofPoly p).even = p := rfl
@[simp] theorem ofPoly_odd (p : MvPolynomial (Fin 2) R) : (ofPoly p).odd = 0 := rfl
@[simp] theorem ofPoly_X_zero : ofPoly (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) = tL :=
  rfl
@[simp] theorem ofPoly_X_one : ofPoly (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) = tR :=
  rfl

@[simp]
theorem ofPoly_mul_b (p : MvPolynomial (Fin 2) R) : ofPoly p * b = ⟨0, p⟩ := by
  apply CableCocenterAlg.ext <;> simp

theorem ofPoly_injective : Function.Injective (ofPoly (R := R)) :=
  fun _ _ h => congrArg CableCocenterAlg.even h

theorem eq_ofPoly_add_ofPoly_mul_b (a : CableCocenterAlg R) :
    a = ofPoly a.even + ofPoly a.odd * b := by
  apply CableCocenterAlg.ext <;> simp

/-! #### Universal property -/

/-- Universal property of `CableCocenterAlg R`: any triple `(x, y, z)` in an `R`-algebra `S`
with `z² = x * y` induces a unique `R`-algebra homomorphism sending `(tL, tR, b) ↦ (x, y, z)`. -/
def lift {S : Type*} [CommRing S] [Algebra R S]
    (x y z : S) (hz : z ^ 2 = x * y) : CableCocenterAlg R →ₐ[R] S where
  toFun a :=
    let φ := MvPolynomial.aeval (R := R) (fun i : Fin 2 => if i = 0 then x else y)
    φ a.even + φ a.odd * z
  map_one' := by simp
  map_mul' a c := by
    dsimp only
    set φ := MvPolynomial.aeval (R := R) (fun i : Fin 2 => if i = 0 then x else y)
    have hmul :
        (φ a.even + φ a.odd * z) * (φ c.even + φ c.odd * z) =
          φ a.even * φ c.even + z ^ 2 * φ a.odd * φ c.odd +
            (φ a.even * φ c.odd + φ a.odd * φ c.even) * z := by ring
    rw [hmul, hz]
    simp [φ, map_add, map_mul]
  map_zero' := by simp
  map_add' a c := by simp [map_add]; ring
  commutes' r := by simp

@[simp]
theorem lift_ofPoly {S : Type*} [CommRing S] [Algebra R S]
    (x y z : S) (hz : z ^ 2 = x * y) (p : MvPolynomial (Fin 2) R) :
    lift (R := R) x y z hz (ofPoly p) =
      MvPolynomial.aeval (R := R) (fun i : Fin 2 => if i = 0 then x else y) p := by
  simp [lift]

@[simp]
theorem lift_tL {S : Type*} [CommRing S] [Algebra R S] (x y z : S) (hz : z ^ 2 = x * y) :
    lift (R := R) x y z hz tL = x := by
  simp [lift]

@[simp]
theorem lift_tR {S : Type*} [CommRing S] [Algebra R S] (x y z : S) (hz : z ^ 2 = x * y) :
    lift (R := R) x y z hz tR = y := by
  simp [lift]

@[simp]
theorem lift_b {S : Type*} [CommRing S] [Algebra R S] (x y z : S) (hz : z ^ 2 = x * y) :
    lift (R := R) x y z hz b = z := by
  simp [lift]

/-- Two `R`-algebra homomorphisms out of `CableCocenterAlg R` agree iff they agree on
`tL`, `tR`, and `b`. -/
theorem algHom_ext {S : Type*} [CommRing S] [Algebra R S]
    {f g : CableCocenterAlg R →ₐ[R] S}
    (hL : f tL = g tL) (hR : f tR = g tR) (hb : f b = g b) : f = g := by
  have hpoly : f.comp ofPoly = g.comp ofPoly := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simpa using hL
    · simpa using hR
  ext a
  rw [eq_ofPoly_add_ofPoly_mul_b a, map_add, map_add, map_mul, map_mul, hb]
  have h1 := AlgHom.congr_fun hpoly a.even
  have h2 := AlgHom.congr_fun hpoly a.odd
  simp only [AlgHom.comp_apply] at h1 h2
  rw [h1, h2]

/-- Equivalence between `R`-algebra homomorphisms `CableCocenterAlg R →ₐ[R] S` and triples
`(x, y, z)` in `S` satisfying `z² = x * y`. -/
def liftEquiv {S : Type*} [CommRing S] [Algebra R S] :
    (CableCocenterAlg R →ₐ[R] S) ≃ {t : S × S × S // t.2.2 ^ 2 = t.1 * t.2.1} where
  toFun f := ⟨(f tL, f tR, f b), by rw [← map_pow, b_sq, map_mul]⟩
  invFun t := lift t.val.1 t.val.2.1 t.val.2.2 t.property
  left_inv f := algHom_ext (lift_tL _ _ _ _) (lift_tR _ _ _ _) (lift_b _ _ _ _)
  right_inv t := by
    rcases t with ⟨⟨x, y, z⟩, hz⟩
    exact Subtype.ext (Prod.ext (lift_tL x y z hz)
      (Prod.ext (lift_tR x y z hz) (lift_b x y z hz)))

/-! ### Monomial basis indexed by `TwistedLabel` -/

/-- Equivalence between exponent functions `Fin 2 →₀ ℕ` and pairs `ℕ × ℕ`. -/
def finTwoFinsuppEquiv : (Fin 2 →₀ ℕ) ≃ ℕ × ℕ where
  toFun d := (d 0, d 1)
  invFun p := Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  left_inv d := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext <;> simp

theorem monomial_finTwoFinsuppEquiv_symm (i j : ℕ) :
    MvPolynomial.monomial (finTwoFinsuppEquiv.symm (i, j)) (1 : R) =
      MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j := by
  simp only [finTwoFinsuppEquiv, Equiv.coe_fn_symm_mk]
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]

/-- Equivalence between `(ℕ × ℕ) ⊕ (ℕ × ℕ)` and `ℕ × ℕ × Fin 2`. -/
def prodSumEquiv : ((ℕ × ℕ) ⊕ (ℕ × ℕ)) ≃ ℕ × ℕ × Fin 2 where
  toFun
    | Sum.inl (i, j) => (i, j, 0)
    | Sum.inr (i, j) => (i, j, 1)
  invFun
    | (i, j, ⟨0, _⟩) => Sum.inl (i, j)
    | (i, j, ⟨1, _⟩) => Sum.inr (i, j)
  left_inv
    | Sum.inl (_, _) => rfl
    | Sum.inr (_, _) => rfl
  right_inv
    | (_, _, ⟨0, _⟩) => rfl
    | (_, _, ⟨1, _⟩) => rfl

/-- Underlying `R`-linear equivalence `CableCocenterAlg R ≃ₗ[R] R[t_L, t_R] × R[t_L, t_R]`. -/
def equivProd (R : Type*) [CommRing R] :
    CableCocenterAlg R ≃ₗ[R] MvPolynomial (Fin 2) R × MvPolynomial (Fin 2) R where
  toFun a := (a.even, a.odd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The monomial `R`-basis of `MvPolynomial (Fin 2) R` indexed by `ℕ × ℕ`. -/
def polyBasis (R : Type*) [CommRing R] :
    Module.Basis (ℕ × ℕ) R (MvPolynomial (Fin 2) R) :=
  (MvPolynomial.basisMonomials (Fin 2) R).reindex finTwoFinsuppEquiv

@[simp]
theorem polyBasis_apply (i j : ℕ) :
    polyBasis R (i, j) = MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j := by
  simp [polyBasis, monomial_finTwoFinsuppEquiv_symm]

/-- Explicit `R`-module basis of `CableCocenterAlg R` indexed by `TwistedLabel`, sending
`(2i + ε, 2j + ε)` to `tL^i * tR^j * b^ε`. -/
def monomialBasis (R : Type*) [CommRing R] :
    Module.Basis TwistedLabel R (CableCocenterAlg R) :=
  (((polyBasis R).prod (polyBasis R)).map (equivProd R).symm).reindex
    (prodSumEquiv.trans twistedLabelEquiv.symm)

theorem monomialBasis_symm_apply (i j : ℕ) (ε : Fin 2) :
    monomialBasis R (twistedLabelEquiv.symm (i, j, ε)) = tL ^ i * tR ^ j * b ^ ε.val := by
  rcases ε with ⟨e, he⟩
  have hcase : e = 0 ∨ e = 1 := by omega
  rcases hcase with rfl | rfl
  · simp only [monomialBasis, Module.Basis.reindex_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, prodSumEquiv, Equiv.coe_fn_symm_mk,
      Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply,
      LinearMap.coe_inl, equivProd, LinearEquiv.coe_symm_mk, polyBasis_apply, pow_zero, mul_one]
    rw [← ofPoly_X_zero, ← ofPoly_X_one, ← map_pow, ← map_pow, ← map_mul]
    rfl
  · simp only [monomialBasis, Module.Basis.reindex_apply, Equiv.symm_trans_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, prodSumEquiv, Equiv.coe_fn_symm_mk,
      Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply,
      LinearMap.coe_inr, equivProd, LinearEquiv.coe_symm_mk, polyBasis_apply, pow_one]
    rw [← ofPoly_X_zero, ← ofPoly_X_one, ← map_pow, ← map_pow, ← map_mul, ofPoly_mul_b]

theorem monomialBasis_apply (p : TwistedLabel) :
    monomialBasis R p =
      tL ^ (twistedLabelEquiv p).1 * tR ^ (twistedLabelEquiv p).2.1 *
        b ^ (twistedLabelEquiv p).2.2.val := by
  have hp : twistedLabelEquiv.symm (twistedLabelEquiv p) = p :=
    twistedLabelEquiv.symm_apply_apply p
  conv_lhs => rw [← hp]
  exact monomialBasis_symm_apply _ _ _

theorem monomialBasis_linearIndependent (R : Type*) [CommRing R] :
    LinearIndependent R (monomialBasis R) :=
  (monomialBasis R).linearIndependent

theorem monomialBasis_span (R : Type*) [CommRing R] :
    Submodule.span R (Set.range (monomialBasis R)) = ⊤ :=
  (monomialBasis R).span_eq

/-! ### Sign involution, fixed subalgebra, and integral domain -/

/-- The `R`-algebra involution on `CableCocenterAlg R` fixing `tL`, `tR` and negating `b`. -/
def signInvolution : CableCocenterAlg R ≃ₐ[R] CableCocenterAlg R where
  toFun a := ⟨a.even, -a.odd⟩
  invFun a := ⟨a.even, -a.odd⟩
  left_inv _ := by apply CableCocenterAlg.ext <;> simp
  right_inv _ := by apply CableCocenterAlg.ext <;> simp
  map_mul' _ _ := by apply CableCocenterAlg.ext <;> simp [add_comm]
  map_add' _ _ := by apply CableCocenterAlg.ext <;> simp [add_comm]
  map_smul' _ _ := by apply CableCocenterAlg.ext <;> simp

@[simp] theorem signInvolution_even (a : CableCocenterAlg R) :
    (signInvolution a).even = a.even := rfl
@[simp] theorem signInvolution_odd (a : CableCocenterAlg R) :
    (signInvolution a).odd = -a.odd := rfl
@[simp] theorem signInvolution_tL : signInvolution (tL : CableCocenterAlg R) = tL := by
  apply CableCocenterAlg.ext <;> simp
@[simp] theorem signInvolution_tR : signInvolution (tR : CableCocenterAlg R) = tR := by
  apply CableCocenterAlg.ext <;> simp
@[simp] theorem signInvolution_b : signInvolution (b : CableCocenterAlg R) = -b := by
  apply CableCocenterAlg.ext <;> simp
@[simp] theorem signInvolution_ofPoly (p : MvPolynomial (Fin 2) R) :
    signInvolution (ofPoly p) = ofPoly p := by
  apply CableCocenterAlg.ext <;> simp
@[simp] theorem signInvolution_apply_apply (a : CableCocenterAlg R) :
    signInvolution (signInvolution a) = a := by
  apply CableCocenterAlg.ext <;> simp
@[simp] theorem signInvolution_symm : (signInvolution (R := R)).symm = signInvolution := rfl

/-- The `R`-subalgebra of `CableCocenterAlg R` fixed by `signInvolution`. -/
def fixedSubalgebra (R : Type*) [CommRing R] : Subalgebra R (CableCocenterAlg R) where
  carrier := {a | signInvolution a = a}
  mul_mem' {a c} ha hc := by
    change signInvolution (a * c) = a * c
    rw [map_mul, ha, hc]
  one_mem' := map_one signInvolution
  add_mem' {a c} ha hc := by
    change signInvolution (a + c) = a + c
    rw [map_add, ha, hc]
  zero_mem' := map_zero signInvolution
  algebraMap_mem' r := signInvolution.commutes r

@[simp]
theorem mem_fixedSubalgebra {a : CableCocenterAlg R} :
    a ∈ fixedSubalgebra R ↔ signInvolution a = a :=
  Iff.rfl

theorem ofPoly_range_le_fixedSubalgebra :
    (ofPoly (R := R)).range ≤ fixedSubalgebra R := by
  rintro _ ⟨p, rfl⟩
  exact signInvolution_ofPoly p

/-- When `2` is regular in `R`, the subalgebra fixed by `signInvolution` is precisely the
image of `R[t_L, t_R]`. -/
theorem fixedSubalgebra_eq (h2 : IsRegular (2 : R)) :
    fixedSubalgebra R = (ofPoly (R := R)).range := by
  refine le_antisymm ?_ ofPoly_range_le_fixedSubalgebra
  intro a ha
  rw [mem_fixedSubalgebra] at ha
  have hodd : -a.odd = a.odd := congrArg CableCocenterAlg.odd ha
  have hodd_zero : a.odd = 0 := by
    ext m
    have hcoeff : -(a.odd.coeff m) = a.odd.coeff m := by
      simpa using congrArg (fun p : MvPolynomial (Fin 2) R => p.coeff m) hodd
    have hmul : (2 : R) * a.odd.coeff m = (2 : R) * 0 := by
      rw [two_mul, mul_zero]
      exact eq_neg_iff_add_eq_zero.mp hcoeff.symm
    exact h2.left hmul
  exact ⟨a.even, by apply CableCocenterAlg.ext <;> simp [hodd_zero]⟩

/-- The Veronese `R`-algebra homomorphism `CableCocenterAlg R →ₐ[R] R[u, v]` sending
`tL ↦ u²`, `tR ↦ v²`, `b ↦ u * v`. -/
def veroneseHom (R : Type*) [CommRing R] :
    CableCocenterAlg R →ₐ[R] MvPolynomial (Fin 2) R :=
  lift (MvPolynomial.X 0 ^ 2) (MvPolynomial.X 1 ^ 2)
    (MvPolynomial.X 0 * MvPolynomial.X 1) (by ring)

theorem veroneseHom_monomialBasis (p : TwistedLabel) :
    veroneseHom R (monomialBasis R p) =
      MvPolynomial.monomial (finTwoFinsuppEquiv.symm p.val) 1 := by
  rw [monomialBasis_apply, map_mul, map_mul, map_pow, map_pow, map_pow]
  simp only [veroneseHom, lift_tL, lift_tR, lift_b]
  rw [mul_pow, ← pow_mul, ← pow_mul, monomial_finTwoFinsuppEquiv_symm]
  have h1 := twistedLabel_fst_eq p
  have h2 := twistedLabel_snd_eq p
  rw [h1, h2, pow_add, pow_add]
  ring

/-- The Veronese embedding `tL ↦ u²`, `tR ↦ v²`, `b ↦ u * v` is injective over any
commutative ring `R`. -/
theorem veroneseHom_injective (R : Type*) [CommRing R] :
    Function.Injective (veroneseHom R) := by
  have hli : LinearIndependent R (fun p : TwistedLabel => veroneseHom R (monomialBasis R p)) := by
    have hfun : (fun p : TwistedLabel => veroneseHom R (monomialBasis R p)) =
        (MvPolynomial.basisMonomials (Fin 2) R) ∘ (fun p : TwistedLabel =>
          finTwoFinsuppEquiv.symm p.val) := by
      funext p
      exact veroneseHom_monomialBasis p
    rw [hfun]
    exact (MvPolynomial.basisMonomials (Fin 2) R).linearIndependent.comp _
      (finTwoFinsuppEquiv.symm.injective.comp Subtype.val_injective)
  intro a c hac
  rw [← sub_eq_zero]
  have hsub : veroneseHom R (a - c) = 0 := by rw [map_sub, hac, sub_self]
  let w := (monomialBasis R).repr (a - c)
  have hsum : ∑ p ∈ w.support, w p • veroneseHom R (monomialBasis R p) = 0 := by
    have hrep := (monomialBasis R).linearCombination_repr (a - c)
    calc
      ∑ p ∈ w.support, w p • veroneseHom R (monomialBasis R p)
          = veroneseHom R (∑ p ∈ w.support, w p • monomialBasis R p) := by
            simp [map_sum, map_smul]
      _ = veroneseHom R (a - c) := by
            rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrep
            rw [hrep]
      _ = 0 := hsub
  have hw : w = 0 := by
    ext p
    by_cases hp : p ∈ w.support
    · exact linearIndependent_iff'.mp hli w.support (fun q => w q) hsum p hp
    · exact Finsupp.notMem_support_iff.mp hp
  exact (monomialBasis R).repr.injective (by simpa [w] using hw)

/-- Over any integral domain `R`, the cable-seam cocenter algebra
`R[t_L, t_R][b] / (b² - t_L * t_R)` is an integral domain. -/
instance isDomain [IsDomain R] : IsDomain (CableCocenterAlg R) := by
  have hnt : Nontrivial (CableCocenterAlg R) :=
    ⟨⟨0, 1, fun h => zero_ne_one (α := R)
      (by simpa using congrArg (fun a : CableCocenterAlg R => a.even.coeff 0) h)⟩⟩
  have hnz : NoZeroDivisors (CableCocenterAlg R) :=
    Function.Injective.noZeroDivisors (veroneseHom R) (veroneseHom_injective R)
      (map_zero _) (map_mul _)
  exact NoZeroDivisors.to_isDomain _

end

end CableCocenterAlg

end ExoticS4.TwistedCocenterCount
