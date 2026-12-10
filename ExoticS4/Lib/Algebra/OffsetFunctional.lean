/-
The offset functional on the even lattice of a torus junction.
-/
module

public import Mathlib

/-!
# The offset functional at a junction

Paper X, Section 5.4 (M l.3149–3159) and the argument at X l.3200–3212 (the paragraph before
Proposition 5.1): at a junction `e` with gluing torus `T_e`, write `Λ_e ≅ ℤ²` for
`H₁(T_e; ℤ)`, let `x` be the regular fibre (primitive) and `y` a second primitive vector. The
**first offset functional** at `e` is `v ↦ det x v`, where `det (a, b) (c, d) = a * d - b * c`.

The paper's claim is:

> "the kernel on `2Λ_e` is twice the first primitive axis. Its values at the second incidence
>  are precisely `2|det_e| ℤ`, where `|det_e|` is the intersection number of the two primitive
>  fiber axes."

These two facts are proved here in pure `ℤ²`:

* `det_eq_zero_imp_smul`: for primitive `x`, `det x v = 0` forces `v = m • x`.
* `even_smul_of_even`: if in addition `v` has even coordinates, then `m` is even, so
  `v ∈ 2ℤ • x`.
* `det_smul`, `det_range`: the values of `det y` on `2ℤ • x` are exactly `2 * det y x * ℤ`,
  which equals `2 |det (x, y)| ℤ` up to sign (see `abs_det_comm`).

The formalization works over `ℤ` with `det x v` in place of the linear-algebraic language;
`Primitive x` packages `x ≠ 0 ∧ gcd x.1 x.2 = 1`.
-/

@[expose] public section

namespace ExoticS4.OffsetFunctional

/-- The determinant pairing on `ℤ²`: `det (a, b) (c, d) = a * d - b * c`. -/
def det (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

@[simp] theorem det_self (u : ℤ × ℤ) : det u u = 0 := by simp [det]; ring
@[simp] theorem det_zero_left (v : ℤ × ℤ) : det (0, 0) v = 0 := by simp [det]
theorem det_neg_right (u v : ℤ × ℤ) : det u (-v) = -det u v := by simp [det]; ring

/-- `x` is primitive: its coordinates are coprime. -/
def Primitive (x : ℤ × ℤ) : Prop := x ≠ 0 ∧ Int.gcd x.1 x.2 = 1

/-- If `x` is primitive and `det x v = 0`, then `v` is a scalar multiple of `x`. -/
theorem det_eq_zero_imp_smul {x v : ℤ × ℤ} (hx : Primitive x) (h : det x v = 0) :
    ∃ m : ℤ, v = (m * x.1, m * x.2) := by
  have h0 : x.1 * v.2 = x.2 * v.1 := by
    have := h
    simp only [det] at this
    linarith
  rcases hx with ⟨hxne, hgcd⟩
  by_cases hx1 : x.1 = 0
  · obtain ⟨x1, x2⟩ := x
    simp only at hx1 h0 ⊢
    subst hx1
    have hx2 : x2 ≠ 0 := by
      intro h2
      exact hxne (Prod.ext rfl h2)
    have hx2u : x2 = 1 ∨ x2 = -1 := by
      have hg : x2.natAbs = 1 := by
        have h1 : Int.gcd (0 : ℤ) x2 = 1 := hgcd
        simpa [Int.gcd_zero_left] using h1
      have hu : IsUnit x2 := Int.isUnit_iff_natAbs_eq.mpr hg
      exact Int.isUnit_eq_one_or hu
    have h2' : v.1 = 0 := by
      have h0' : x2 * v.1 = 0 := by simpa using h0.symm
      rcases eq_zero_or_eq_zero_of_mul_eq_zero h0' with h | h
      · exact absurd h hx2
      · exact h
    rcases hx2u with h | h
    · refine ⟨v.2, ?_⟩; subst h; ext <;> simp [h2']
    · refine ⟨-v.2, ?_⟩; subst h; ext <;> simp [h2']
  · by_cases hx2 : x.2 = 0
    · obtain ⟨x1, x2⟩ := x
      simp only at hx2 ⊢
      subst hx2
      have h0' : x1 * v.2 = 0 := by simpa using h0
      have hzero : v.2 = 0 := by
        rcases eq_zero_or_eq_zero_of_mul_eq_zero h0' with h | h
        · exact absurd h hx1
        · exact h
      have hx1u : x1 = 1 ∨ x1 = -1 := by
        have hg : x1.natAbs = 1 := by
          have h1 : Int.gcd x1 (0 : ℤ) = 1 := hgcd
          simpa [Int.gcd_zero_right] using h1
        have hu : IsUnit x1 := Int.isUnit_iff_natAbs_eq.mpr hg
        exact Int.isUnit_eq_one_or hu
      rcases hx1u with h | h
      · refine ⟨v.1, ?_⟩; subst h; ext <;> simp [hzero]
      · refine ⟨-v.1, ?_⟩; subst h; ext <;> simp [hzero]
    · obtain ⟨k, hk⟩ : x.1 ∣ v.1 := by
        have hdvd : x.1 ∣ v.1 * x.2 := ⟨v.2, by rw [mul_comm]; exact h0.symm⟩
        have hone : Int.gcd x.1 x.2 = 1 := hgcd
        exact Int.dvd_of_dvd_mul_left_of_gcd_one hdvd hone
      refine ⟨k, ?_⟩
      have hq : v.2 = k * x.2 := by
        have e : x.1 * v.2 = x.1 * (k * x.2) := by
          have h0' : x.1 * v.2 = x.2 * v.1 := h0
          rw [show v.1 = x.1 * k from hk] at h0'
          rw [h0']
          ring
        exact mul_left_cancel₀ hx1 e
      ext <;> simp [hk, hq, mul_comm]

/-- If `x` is primitive and `v` has even coordinates with `det x v = 0`, then the scalar is
even. -/
theorem even_smul_of_even {x v : ℤ × ℤ} (hx : Primitive x)
    (hpar : ∃ a b : ℤ, v.1 = 2 * a ∧ v.2 = 2 * b)
    (h : det x v = 0) :
    ∃ k : ℤ, v = (2 * k * x.1, 2 * k * x.2) := by
  obtain ⟨m, rfl⟩ := det_eq_zero_imp_smul hx h
  obtain ⟨a, b, h1, h2⟩ := hpar
  have hnotboth : ¬ (Even x.1 ∧ Even x.2) := by
    rintro ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩
    have hdvd : (2 : ℤ) ∣ (x.1.gcd x.2 : ℤ) := by
      have hnat : (2 : ℕ) ∣ x.1.natAbs.gcd x.2.natAbs := by
        apply Nat.dvd_gcd
        · obtain ⟨c, hc⟩ := (show (2 : ℤ) ∣ x.1 from ⟨k1, by rw [hk1, two_mul]⟩)
          refine ⟨c.natAbs, ?_⟩
          rw [hc, Int.natAbs_mul]
          simp
        · obtain ⟨c, hc⟩ := (show (2 : ℤ) ∣ x.2 from ⟨k2, by rw [hk2, two_mul]⟩)
          refine ⟨c.natAbs, ?_⟩
          rw [hc, Int.natAbs_mul]
          simp
      simpa [Int.gcd] using Int.natCast_dvd_natCast.mpr hnat
    rw [hx.2] at hdvd
    exact absurd hdvd (by norm_num)
  rcases Int.even_or_odd m with hm | hm
  · obtain ⟨k, hk⟩ := hm
    refine ⟨k, ?_⟩
    show (m * x.1, m * x.2) = (2 * k * x.1, 2 * k * x.2)
    have h1' : m * x.1 = 2 * k * x.1 := by rw [hk]; ring
    have h2' : m * x.2 = 2 * k * x.2 := by rw [hk]; ring
    rw [h1', h2']
  · exfalso
    have h1' : m * x.1 = 2 * a := h1
    have h2' : m * x.2 = 2 * b := h2
    have hx1 : Even x.1 := by
      rcases Int.even_or_odd x.1 with hodd | hodd
      · exact hodd
      · exfalso
        have hmul : Odd (m * x.1) := hm.mul hodd
        rw [h1'] at hmul
        exact Int.not_even_iff_odd.mpr hmul ⟨a, by rw [two_mul]⟩
    have hx2 : Even x.2 := by
      rcases Int.even_or_odd x.2 with hodd | hodd
      · exact hodd
      · exfalso
        have hmul : Odd (m * x.2) := hm.mul hodd
        rw [h2'] at hmul
        exact Int.not_even_iff_odd.mpr hmul ⟨b, by rw [two_mul]⟩
    exact hnotboth ⟨hx1, hx2⟩

/-- If `v = 2k • x` then `det y v = 2k * det y x`. -/
theorem det_smul (y x : ℤ × ℤ) (k : ℤ) :
    det y (2 * k * x.1, 2 * k * x.2) = 2 * k * det y x := by
  simp [det]; ring

/-- `|det (x, y)| = |det (y, x)|`. -/
theorem abs_det_comm (x y : ℤ × ℤ) : |det x y| = |det y x| := by
  have h : det x y = -det y x := by simp [det]; ring
  rw [h, abs_neg]

/-- The values of `det y` on `2ℤ • x` are exactly `2 * det y x * ℤ`. -/
theorem det_smul_eq (x y : ℤ × ℤ) (k : ℤ) :
    det y (2 * k * x.1, 2 * k * x.2) = 2 * k * det y x :=
  det_smul y x k

/-- The image of `k ↦ det y (2k • x)` is the principal ideal `(2 * det y x)` in `ℤ`. -/
theorem det_range (x y : ℤ × ℤ) :
    Set.range (fun k : ℤ => det y (2 * k * x.1, 2 * k * x.2)) =
      Set.range (fun k : ℤ => 2 * k * det y x) := by
  ext z
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    simpa using (det_smul_eq x y k).symm
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simpa using det_smul_eq x y k⟩

/-- The image of the second offset functional on `2ℤ • x` is the principal ideal
`2 * |det x y| • ℤ` in `ℤ`. Together with `even_smul_of_even`, this is the paper's
`2 |det_e| ℤ` claim (X l.2749–2754). -/
theorem det_image_eq (x y : ℤ × ℤ) :
    Set.range (fun k : ℤ => det y (2 * k * x.1, 2 * k * x.2)) =
      Set.range (fun k : ℤ => (2 * |det x y|) * k) := by
  rw [det_range]
  by_cases h : det y x < 0
  · have habs : |det y x| = -det y x := abs_of_neg h
    have hsymm : |det x y| = -det y x := by rw [abs_det_comm, habs]
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨-k, by rw [hsymm]; ring⟩
    · rintro ⟨k, rfl⟩
      exact ⟨-k, by rw [hsymm]; ring⟩
  · have habs : |det y x| = det y x := abs_of_nonneg (not_lt.mp h)
    have hsymm : |det x y| = det y x := by rw [abs_det_comm, habs]
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [hsymm]; ring⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [hsymm]; ring⟩

end ExoticS4.OffsetFunctional
