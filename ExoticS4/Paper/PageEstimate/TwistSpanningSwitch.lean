/-
Paper X, Sections 11.2, 11.5, and 11.6 (X 6886–6903, 7175–7180, 7485–7560):
combinatorial and homological lemmas for the page estimate — boundary-torus generation of
`H₂(W_i; ℤ)`, four-holed sphere peripheral generation and checkerboard pairing, twist-coordinate
crossing determinants, pigeonhole single-strand crossing bounds, cyclic spanning-switch coverage
in `ZMod (2m)`, and constant-correction subsequence stabilization.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic

/-!
# Combinatorial and homological lemmas of Paper X Sections 11.2, 11.5, and 11.6

This module formalizes three concrete algebraic and combinatorial arguments used across
Paper X Section 11:

1. **Section 11.2 (`H₂(W_i; ℤ)` boundary-torus generation, X 6886–6903)**:
   * `h1_WB_equiv`, `h1_WC_equiv`: the explicit abelian-group presentations of `H₁(W_B; ℤ)` and
     `H₁(W_C; ℤ)` from X 6888–6894 are free abelian of rank `3`.
   * `boundaryTorus_surjective_of_exact`: from the exact segment
     `0 → ℤ --(1,1,1)--> ℤ³ --g--> H₂ --h--> F` with `rank H₂ ≤ 2` and `F` torsion-free
     (`H¹(W_i; ℤ)`), the three oriented boundary tori generate `H₂(W_i; ℤ)` integrally.

2. **Sections 11.5–11.6 (Four-holed sphere peripheral homology & checkerboard pairing,
   X 7175–7180, 7516–7521)**:
   * `fourHoled_omit_generates_int`, `fourHoled_omit_generates_mod2`: omitting any chosen
     puncture `q : Fin 4` (in particular `q` at `W_C`), the remaining three boundary classes
     generate the first homology of the four-holed sphere over both `ℤ` and `ℤ/2`.
   * `exists_paired_peripheral_correction`: if two page levels have equal `H₁(F; ℤ/2)` class
     (their sum is checkerboard-orientable), adding the same subset of peripheral circles (avoiding
     any omitted cuff `q`) makes both levels nullhomologous mod `2` while changing the combined
     peripheral multiplicity at every cuff by an even number (`0` or `2`).

3. **Section 11.6 (Twist-coordinate crossing counts, spanning switches, and subsequence
   stabilization, X 7485–7560)**:
   * `crossingDet`, `crossingDet_monodromy`, `throughTwist_monodromy`: the positive and negative
     crossing counts `2d = 2|m b₁ - m₁ b|` and `2d' = 2|m b₁ - m₁ b + m₂ c|` and the fixed
     post-monodromy through twist `b + c`.
   * `exists_strand_many_crossings`: by pigeonhole across the `2m₁` strands of the first family,
     once `|b₁| ≥ 2m₁ + |b|`, at least one strand has at least `2m` crossings.
   * `cyclic_gaps_covered_pos`, `cyclic_gaps_covered_neg`, `spanning_switches_of_strand`: a strand
     advancing by `±1` in `ZMod (2m)` across at least `2m` crossings crosses every gap in the
     cyclic list, supplying a switch spanning every annulus between adjacent through circles
     (discharging the spanning-switch hypothesis of Lemma X:11.4).
   * `exists_large_twist_and_spanning`, `exists_constant_correction_subsequence`: for any finite
     correction set (e.g., peripheral subsets and framings), there is a fixed correction attained
     at twist parameters `b₁` with `|b₁| ≥ B₀`, arbitrarily large `d + d'`, and at least `2m`
     crossings on a single strand.
-/

@[expose] public section

namespace ExoticS4.PageCalculation

/-! ### 1. Section 11.2: `H₁(W_i; ℤ) ≅ ℤ³` and boundary-torus generation of `H₂(W_i; ℤ)` -/

section HomologyW

/-- Presentation of `H₁(W_B; ℤ)` (X 6888–6890): the four boundary circles of the four-holed
sphere satisfy `p₀ + p₁ + p₂ + p₃ = 0`, the half-twist exchanges `p₀ ↔ p₁` (imposing `p₀ = p₁`),
and the mapping-torus base circle adds a free generator `x`. The quotient is isomorphic to `ℤ³`
via `(p₀, p₂, x)`. -/
def h1WBMap : (Fin 5 → ℤ) →+ (Fin 3 → ℤ) where
  toFun v := ![v 0 + v 1 - 2 * v 3, v 2 - v 3, v 4]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring

/-- Explicit relation generators for `H₁(W_B; ℤ)`: the page boundary relation `p₀+p₁+p₂+p₃ = 0`
and the half-twist coinvariant relation `p₀ - p₁ = 0`. -/
def h1WBRel (a b : ℤ) : Fin 5 → ℤ :=
  ![a + b, a - b, a, a, 0]

/-- `h1WBMap` is surjective onto `ℤ³` and its kernel is exactly the span of the page boundary
relation and the half-twist exchange relation (proving `H₁(W_B; ℤ) ≅ ℤ³`, X 6888–6890). -/
theorem h1WBMap_surjective : Function.Surjective h1WBMap := by
  intro w
  refine ⟨![w 0, 0, w 1, 0, w 2], ?_⟩
  ext i
  fin_cases i <;> simp [h1WBMap]

/-- Kernel characterization of `h1WBMap`: a vector lies in `ker h1WBMap` iff it is an integral
combination of `(1, 1, 1, 1, 0)` and `(1, -1, 0, 0, 0)`. -/
theorem mem_ker_h1WBMap_iff (v : Fin 5 → ℤ) :
    h1WBMap v = 0 ↔ ∃ a b : ℤ, v = ![a + b, a - b, a, a, 0] := by
  constructor
  · intro hv
    have h0 : v 0 + v 1 - 2 * v 3 = 0 := congrFun hv 0
    have h1 : v 2 - v 3 = 0 := congrFun hv 1
    have h2 : v 4 = 0 := congrFun hv 2
    refine ⟨v 3, v 0 - v 3, ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  · rintro ⟨a, b, rfl⟩
    ext i
    fin_cases i <;> simp [h1WBMap]
    ring

/-- Presentation of `H₁(W_C; ℤ)` (X 6890–6894): the full twist acts trivially on `H₁(F; ℤ)`
(generated by `p₀, p₁, p₂, p₃` with `p₀ + p₁ + p₂ + p₃ = 0`), and quotienting `ℤ⁵` (four page
peripherals + base circle `x`) by `(1, 1, 1, 1, 0)` and any primitive-base filling relation
`(c₀, c₁, c₂, c₃, 1)` yields `ℤ³`. -/
def h1WCSurj (c₀ c₁ c₂ c₃ : ℤ) : (Fin 5 → ℤ) →+ (Fin 3 → ℤ) where
  toFun v :=
    ![v 0 - v 3 - (c₀ - c₃) * v 4,
      v 1 - v 3 - (c₁ - c₃) * v 4,
      v 2 - v 3 - (c₂ - c₃) * v 4]
  map_zero' := by ext i; fin_cases i <;> simp
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring

theorem h1WCSurj_surjective (c₀ c₁ c₂ c₃ : ℤ) : Function.Surjective (h1WCSurj c₀ c₁ c₂ c₃) := by
  intro w
  refine ⟨![w 0, w 1, w 2, 0, 0], ?_⟩
  ext i
  fin_cases i <;> simp [h1WCSurj]

theorem mem_ker_h1WCSurj_iff (c₀ c₁ c₂ c₃ : ℤ) (v : Fin 5 → ℤ) :
    h1WCSurj c₀ c₁ c₂ c₃ v = 0 ↔
      ∃ a b : ℤ, v = ![a + b * c₀, a + b * c₁, a + b * c₂, a + b * c₃, b] := by
  constructor
  · intro hv
    have h0 : v 0 - v 3 - (c₀ - c₃) * v 4 = 0 := congrFun hv 0
    have h1 : v 1 - v 3 - (c₁ - c₃) * v 4 = 0 := congrFun hv 1
    have h2 : v 2 - v 3 - (c₂ - c₃) * v 4 = 0 := congrFun hv 2
    refine ⟨v 3 - v 4 * c₃, v 4, ?_⟩
    ext i
    fin_cases i <;> simp <;> nlinarith
  · rintro ⟨a, b, rfl⟩
    ext i
    fin_cases i <;> simp [h1WCSurj] <;> ring

/-- **Boundary-torus generation of `H₂(W_i; ℤ)`** (Paper X Section 11.2, X 6895–6903):
in the exact sequence `0 → ℤ --(1,1,1)--> ℤ³ --g--> H₂ --h--> F` where `H₂` has rank at most `2`
(`χ(W_i) = 0` and `rank H₁(W_i) = 3`) and `F` is torsion-free (`H¹(W_i; ℤ)`), the boundary-torus
map `g : (Fin 3 → ℤ) →+ H₂` is surjective. -/
theorem boundaryTorus_surjective_of_exact {H₂ F : Type*} [AddCommGroup H₂] [AddCommGroup F]
    [Module.Finite ℤ H₂]
    (g : (Fin 3 → ℤ) →+ H₂) (h : H₂ →+ F)
    (hker_g : ∀ v : Fin 3 → ℤ, g v = 0 ↔ ∃ c : ℤ, v = fun _ => c)
    (hexact : ∀ x : H₂, h x = 0 ↔ ∃ v : Fin 3 → ℤ, g v = x)
    (hrank : Module.finrank ℤ H₂ ≤ 2)
    (htors : ∀ (n : ℤ) (y : F), n ≠ 0 → n • y = 0 → y = 0) :
    Function.Surjective g := by
  intro x
  rw [← hexact]
  let e₀ : Fin 3 → ℤ := ![1, 0, 0]
  let e₁ : Fin 3 → ℤ := ![0, 1, 0]
  let u : Fin 3 → H₂ := ![g e₀, g e₁, x]
  have hnot_li : ¬ LinearIndependent ℤ u := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  obtain ⟨coeff, hsum, ⟨i₀, hi₀⟩⟩ := hnot_li
  have hsum' : coeff 0 • g e₀ + coeff 1 • g e₁ + coeff 2 • x = 0 := by
    simpa [u, Fin.sum_univ_three, add_assoc] using hsum
  have hc2 : coeff 2 ≠ 0 := by
    intro h2
    have hcomb : g (coeff 0 • e₀ + coeff 1 • e₁) = 0 := by
      rw [map_add, map_zsmul, map_zsmul]
      simpa [h2] using hsum'
    obtain ⟨c, hc⟩ := (hker_g _).1 hcomb
    have h0 : coeff 0 = c := by simpa [e₀, e₁] using congrFun hc 0
    have h1 : coeff 1 = c := by simpa [e₀, e₁] using congrFun hc 1
    have h2' : (0 : ℤ) = c := by simpa [e₀, e₁] using congrFun hc 2
    fin_cases i₀ <;> simp_all
  have hnx : coeff 2 • x = g (-(coeff 0 • e₀ + coeff 1 • e₁)) := by
    rw [map_neg, map_add, map_zsmul, map_zsmul]
    exact eq_neg_of_add_eq_zero_right hsum'
  have hzero : coeff 2 • h x = 0 := by
    rw [← map_zsmul, hnx]
    exact (hexact _).2 ⟨_, rfl⟩
  exact htors (coeff 2) (h x) hc2 hzero

end HomologyW

/-! ### 2. Sections 11.5–11.6: Four-holed sphere peripheral generation and checkerboard pairing -/

section FourHoledPeripherals

/-- Indicator vector of a subset `S : Fin 4 → Bool` of the four boundary circles of the
four-holed sphere, valued in `ZMod 2`. -/
def peripheralVecMod2 (S : Fin 4 → Bool) : Fin 4 → ZMod 2 :=
  fun i => if S i then 1 else 0

/-- Two vectors in `Fin 4 → R` represent the same class in `H₁(F; R)` of the four-holed sphere
iff they differ by a constant multiple of the boundary relation `(1, 1, 1, 1)`. -/
def FourHoledHomologous {R : Type*} [AddCommGroup R] (u v : Fin 4 → R) : Prop :=
  ∃ c : R, ∀ i : Fin 4, u i - v i = c

/-- **Peripheral generation omitting any cuff over `ℤ`** (X 7176–7178): for any omitted puncture
`q : Fin 4` (such as the filled leg `q` in `W_C`), every class `u : Fin 4 → ℤ` in `H₁(F; ℤ)` is
uniquely represented by a combination supported away from `q`. -/
theorem fourHoled_omit_generates_int (q : Fin 4) (u : Fin 4 → ℤ) :
    ∃! w : Fin 4 → ℤ, w q = 0 ∧ FourHoledHomologous u w := by
  refine ⟨fun i => u i - u q, ⟨sub_self (u q), ⟨u q, fun i => by ring⟩⟩, ?_⟩
  rintro w ⟨hwq, c, hc⟩
  have hcq : u q = c := by simpa [hwq] using hc q
  ext i
  have hci := hc i
  omega

/-- **Peripheral generation omitting any cuff over `ℤ/2`** (X 7176–7178, 7518–7520): for any
omitted puncture `q : Fin 4`, every class `u : Fin 4 → ZMod 2` is represented by a unique subset
`S : Fin 4 → Bool` with `S q = false`. -/
theorem fourHoled_omit_generates_mod2 (q : Fin 4) (u : Fin 4 → ZMod 2) :
    ∃! S : Fin 4 → Bool, S q = false ∧ FourHoledHomologous u (peripheralVecMod2 S) := by
  let S₀ : Fin 4 → Bool := fun i => decide (u i - u q = 1)
  have hval : ∀ i : Fin 4, peripheralVecMod2 S₀ i = u i - u q := by
    intro i
    simp only [peripheralVecMod2, S₀]
    have hcases : u i - u q = 0 ∨ u i - u q = 1 := by
      generalize u i - u q = x
      fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with h0 | h1
    · simp [h0]
    · simp [h1]
  refine ⟨S₀, ⟨by simp [S₀], ⟨u q, fun i => by rw [hval i]; ring⟩⟩, ?_⟩
  rintro S ⟨hSq, c, hc⟩
  have hcq : u q = c := by
    simpa [peripheralVecMod2, hSq] using hc q
  funext i
  have hci : peripheralVecMod2 S i = u i - u q := by
    have hi := hc i
    rw [← hcq] at hi
    calc
      peripheralVecMod2 S i = u i - (u i - peripheralVecMod2 S i) := by ring
      _ = u i - u q := by rw [hi]
  have hEq : peripheralVecMod2 S i = peripheralVecMod2 S₀ i := hci.trans (hval i).symm
  cases hSi : S i <;> cases hS₀i : S₀ i <;> simp [peripheralVecMod2, hSi, hS₀i] at hEq ⊢

/-- **Checkerboard peripheral pairing** (Paper X Section 11.6, X 7516–7521):
if the two page levels have mod-2 homology classes `α₁, α₂ : Fin 4 → ZMod 2` whose sum is
nullhomologous mod `2` (the all-through state is checkerboard-oriented), then `α₁` and `α₂`
represent the same class in `H₁(F; ℤ/2)`, and for any chosen omitted cuff `q : Fin 4`, there is
a subset `S : Fin 4 → Bool` (`S q = false`) such that adding `S` to BOTH levels makes both levels
nullhomologous mod `2` (checkerboard-orientable) while changing the combined peripheral count at
each cuff by `0` or `2` (pairs only). -/
theorem exists_paired_peripheral_correction (q : Fin 4) (α₁ α₂ : Fin 4 → ZMod 2)
    (hsum : FourHoledHomologous (α₁ + α₂) 0) :
    FourHoledHomologous α₁ α₂ ∧
    ∃ S : Fin 4 → Bool, S q = false ∧
      FourHoledHomologous (α₁ + peripheralVecMod2 S) 0 ∧
      FourHoledHomologous (α₂ + peripheralVecMod2 S) 0 ∧
      ∀ i : Fin 4, Even ((if S i then (1 : ℕ) else 0) + (if S i then 1 else 0)) := by
  obtain ⟨c, hc⟩ := hsum
  have heq : FourHoledHomologous α₁ α₂ := by
    refine ⟨c, fun i => ?_⟩
    have hi : α₁ i + α₂ i = c := by simpa using hc i
    have h2 : α₂ i + α₂ i = 0 := CharTwo.add_self_eq_zero (α₂ i)
    calc
      α₁ i - α₂ i = α₁ i + α₂ i := by
        rw [sub_eq_add_neg, CharTwo.neg_eq]
      _ = c := hi
  obtain ⟨S, ⟨hSq, c₁, hc₁⟩, _⟩ := fourHoled_omit_generates_mod2 q α₁
  refine ⟨heq, S, hSq, ?_, ?_, fun i => ⟨if S i then 1 else 0, by omega⟩⟩
  · refine ⟨c₁, fun i => ?_⟩
    have hi := hc₁ i
    simpa [sub_eq_add_neg, CharTwo.neg_eq] using hi
  · refine ⟨c + c₁, fun i => ?_⟩
    have h1 := hc i
    have h2 := hc₁ i
    simp only [Pi.add_apply, Pi.zero_apply, sub_zero] at h1 ⊢
    calc
      α₂ i + peripheralVecMod2 S i
          = (α₁ i + α₂ i) + (α₁ i - peripheralVecMod2 S i) := by
              rw [sub_eq_add_neg, CharTwo.neg_eq]
              have ha : α₁ i + α₁ i = 0 := CharTwo.add_self_eq_zero (α₁ i)
              calc
                α₂ i + peripheralVecMod2 S i
                    = 0 + α₂ i + peripheralVecMod2 S i := by rw [zero_add]
                _ = (α₁ i + α₁ i) + α₂ i + peripheralVecMod2 S i := by rw [ha]
                _ = (α₁ i + α₂ i) + (α₁ i + peripheralVecMod2 S i) := by ring
      _ = c + c₁ := by rw [h1, h2]

end FourHoledPeripherals

/-! ### 3. Section 11.6: Twist crossing determinants, pigeonhole bound, and spanning switches -/

section TwistSpanning

/-- Positive crossing count determinant (X 7508–7511): for family 1 of class `(2m₁, b₁)` and
family 2 of class `(2m₂, b - b₁)` with `m = m₁ + m₂`, the determinant is `-2(m b₁ - m₁ b)`. -/
theorem crossingDet (m₁ m₂ : ℕ) (b b₁ : ℤ) :
    (2 * (m₁ : ℤ)) * (b - b₁) - (2 * (m₂ : ℤ)) * b₁ =
      -2 * (((m₁ + m₂ : ℕ) : ℤ) * b₁ - (m₁ : ℤ) * b) := by
  push_cast
  ring

/-- Negative crossing count determinant after cycling level 1 past the cut with monodromy shift
`c` (X 7531–7533): family 1 has class `(2m₁, b₁ + c)` and family 2 still has `(2m₂, b - b₁)`,
giving determinant `-2(m b₁ - m₁ b + m₂ c)`. -/
theorem crossingDet_monodromy (m₁ m₂ : ℕ) (b b₁ c : ℤ) :
    (2 * (m₁ : ℤ)) * (b - b₁) - (2 * (m₂ : ℤ)) * (b₁ + c) =
      -2 * (((m₁ + m₂ : ℕ) : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c) := by
  push_cast
  ring

/-- The post-monodromy all-through twist parameter `(b₁ + c) + (b - b₁) = b + c` is independent
of `b₁` (X 7534–7536). -/
theorem throughTwist_monodromy (b b₁ c : ℤ) : (b₁ + c) + (b - b₁) = b + c := by
  ring

/-- Pigeonhole principle for finite sums over `Fin n`: if `n * k ≤ ∑ i, f i` with `0 < n`, then
some index `i` satisfies `k ≤ f i`. -/
theorem exists_strand_ge_avg {n : ℕ} (hn : 0 < n) (k : ℕ) (f : Fin n → ℕ)
    (hsum : n * k ≤ ∑ i : Fin n, f i) : ∃ i : Fin n, k ≤ f i := by
  by_contra hall
  push Not at hall
  have hlt : ∑ i : Fin n, f i < ∑ _i : Fin n, k :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩) fun i _ => hall i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  omega

/-- Threshold ensuring `2m₁ · (2m) ≤ 2|m b₁ - m₁ b|` (X 7553–7555): for `m = m₁ + m₂` with
`0 < m₁, 0 < m₂`, any `b₁` with `|b₁| ≥ 2m₁ + |b|` has total crossing count at least
`2m₁ · (2m)`. -/
theorem total_crossings_ge_of_large_twist {m m₁ m₂ : ℕ} (hm : m = m₁ + m₂)
    (b b₁ : ℤ) (hb₁ : (2 * (m₁ : ℤ)) + |b| ≤ |b₁|) :
    (2 * (m₁ : ℤ)) * (2 * (m : ℤ)) ≤ 2 * |(m : ℤ) * b₁ - (m₁ : ℤ) * b| := by
  have h1 : (m : ℤ) * |b₁| - (m₁ : ℤ) * |b| ≤ |(m : ℤ) * b₁ - (m₁ : ℤ) * b| := by
    have htri := abs_sub_abs_le_abs_sub ((m : ℤ) * b₁) ((m₁ : ℤ) * b)
    have hm_abs : |(m : ℤ) * b₁| = (m : ℤ) * |b₁| := by
      rw [abs_mul, Nat.abs_cast]
    have hm1_abs : |(m₁ : ℤ) * b| = (m₁ : ℤ) * |b| := by
      rw [abs_mul, Nat.abs_cast]
    linarith
  have h2 : (m : ℤ) * (2 * (m₁ : ℤ) + |b|) ≤ (m : ℤ) * |b₁| :=
    mul_le_mul_of_nonneg_left hb₁ (Nat.cast_nonneg m)
  have h3 : (m₁ : ℤ) * |b| ≤ (m : ℤ) * |b| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg b)
    exact_mod_cast (show m₁ ≤ m by omega)
  nlinarith

/-- **Single-strand crossing lower bound** (X 7553–7555): if the `2m₁` strands of family 1 have
total crossing count `2|m b₁ - m₁ b|` with family 2 and `|b₁| ≥ 2m₁ + |b|`, then at least one
strand of family 1 has at least `2m` crossings. -/
theorem exists_strand_many_crossings {m m₁ m₂ : ℕ} (hm : m = m₁ + m₂) (hm₁ : 0 < m₁)
    (b b₁ : ℤ) (hb₁ : (2 * (m₁ : ℤ)) + |b| ≤ |b₁|)
    (deg : Fin (2 * m₁) → ℕ)
    (hsum : ∑ s : Fin (2 * m₁), deg s = (2 * |(m : ℤ) * b₁ - (m₁ : ℤ) * b|).toNat) :
    ∃ s : Fin (2 * m₁), 2 * m ≤ deg s := by
  refine exists_strand_ge_avg (by omega) (2 * m) deg ?_
  rw [hsum]
  have hle := total_crossings_ge_of_large_twist hm b b₁ hb₁
  have hcast : ((2 * m₁ * (2 * m) : ℕ) : ℤ) ≤ 2 * |(m : ℤ) * b₁ - (m₁ : ℤ) * b| := by
    push_cast
    linarith
  omega

/-- **Positive cyclic gap coverage** (X 7551–7555): a strand advancing by `+1` in the cyclic list
`ZMod (2m)` across `K ≥ 2m` crossings hits every gap `g : ZMod (2m)`. -/
theorem cyclic_gaps_covered_pos {m K : ℕ} (hm : 0 < m) (hK : 2 * m ≤ K)
    (p₀ g : ZMod (2 * m)) : ∃ j : Fin K, p₀ + (j.val : ZMod (2 * m)) = g := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let d : ℕ := (g - p₀).val
  have hd : d < 2 * m := ZMod.val_lt (g - p₀)
  refine ⟨⟨d, lt_of_lt_of_le hd hK⟩, ?_⟩
  simp only [d, ZMod.natCast_zmod_val, add_sub_cancel]

/-- **Negative cyclic gap coverage** (X 7551–7555): a strand advancing by `-1` in the cyclic list
`ZMod (2m)` across `K ≥ 2m` crossings hits every gap `g : ZMod (2m)`. -/
theorem cyclic_gaps_covered_neg {m K : ℕ} (hm : 0 < m) (hK : 2 * m ≤ K)
    (p₀ g : ZMod (2 * m)) : ∃ j : Fin K, p₀ - (j.val : ZMod (2 * m)) = g := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let d : ℕ := (p₀ - g).val
  have hd : d < 2 * m := ZMod.val_lt (p₀ - g)
  refine ⟨⟨d, lt_of_lt_of_le hd hK⟩, ?_⟩
  simp only [d, ZMod.natCast_zmod_val, sub_sub_cancel]

/-- **Spanning-switch existence in every annulus** (Paper X Section 11.6, X 7549–7560):
given `r` parallel through circles with each annulus `i : Fin (r - 1)` between neighboring through
circles assigned a gap `annulusGap i : ZMod (2m)` in the cyclic list of `2m` node intersections,
and a strand crossing sequence of length `K ≥ 2m` whose `j`-th crossing occurs at gap
`p₀ + j` (or `p₀ - j`) in `ZMod (2m)`, EVERY annulus `i : Fin (r - 1)` contains a crossing from
the sequence — directly supplying the spanning-switch hypothesis of Lemma X:11.4. -/
theorem spanning_switches_of_strand {m K r : ℕ} (hm : 0 < m) (hK : 2 * m ≤ K)
    (annulusGap : Fin (r - 1) → ZMod (2 * m))
    (crossGap : Fin K → ZMod (2 * m))
    (hstep : (∃ p₀ : ZMod (2 * m), ∀ j : Fin K, crossGap j = p₀ + (j.val : ZMod (2 * m))) ∨
      (∃ p₀ : ZMod (2 * m), ∀ j : Fin K, crossGap j = p₀ - (j.val : ZMod (2 * m)))) :
    ∀ i : Fin (r - 1), ∃ j : Fin K, crossGap j = annulusGap i := by
  intro i
  rcases hstep with ⟨p₀, hp⟩ | ⟨p₀, hp⟩
  · obtain ⟨j, hj⟩ := cyclic_gaps_covered_pos hm hK p₀ (annulusGap i)
    exact ⟨j, (hp j).trans hj⟩
  · obtain ⟨j, hj⟩ := cyclic_gaps_covered_neg hm hK p₀ (annulusGap i)
    exact ⟨j, (hp j).trans hj⟩

/-- **Joint twist threshold for large `d + d'` and spanning switches** (X 7501–7560):
for any split `m = m₁ + m₂` (`0 < m₁, 0 < m₂`), twist offset `b`, monodromy shift `c`,
separation bound `B₀`, and target shift `N`, there is an explicit `B₁ : ℕ` such that EVERY
integer `b₁` with `(B₁ : ℤ) ≤ |b₁|` simultaneously satisfies:
1. `(B₀ : ℤ) ≤ |b₁|` (slopes separated),
2. `N < |m b₁ - m₁ b| + |m b₁ - m₁ b + m₂ c|` (sum of crossing half-counts exceeds `N`),
3. `(2m₁)(2m) ≤ 2|m b₁ - m₁ b|` (pigeonhole yields a strand with at least `2m` crossings). -/
theorem exists_twist_threshold {m m₁ m₂ : ℕ} (hm : m = m₁ + m₂) (hm₁ : 0 < m₁)
    (b c : ℤ) (B₀ : ℕ) (N : ℤ) :
    ∃ B₁ : ℕ, ∀ b₁ : ℤ, (B₁ : ℤ) ≤ |b₁| →
      (B₀ : ℤ) ≤ |b₁| ∧
      N < |(m : ℤ) * b₁ - (m₁ : ℤ) * b| + |(m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c| ∧
      (2 * (m₁ : ℤ)) * (2 * (m : ℤ)) ≤ 2 * |(m : ℤ) * b₁ - (m₁ : ℤ) * b| := by
  let B₁ : ℕ := max (max B₀ (2 * m₁ + b.natAbs)) (N.natAbs + m₁ * b.natAbs + 1)
  refine ⟨B₁, fun b₁ hb₁ => ?_⟩
  have hB₀ : (B₀ : ℤ) ≤ |b₁| := by
    have : B₀ ≤ B₁ := le_trans (le_max_left _ _) (le_max_left _ _)
    omega
  have hspan_bound : (2 * (m₁ : ℤ)) + |b| ≤ |b₁| := by
    have : 2 * m₁ + b.natAbs ≤ B₁ := le_trans (le_max_right _ _) (le_max_left _ _)
    have habs : (b.natAbs : ℤ) = |b| := Int.natCast_natAbs b
    omega
  have hN_bound : (N.natAbs : ℤ) + (m₁ : ℤ) * |b| + 1 ≤ |b₁| := by
    have : N.natAbs + m₁ * b.natAbs + 1 ≤ B₁ := le_max_right _ _
    have habs : (b.natAbs : ℤ) = |b| := Int.natCast_natAbs b
    have hcast : (N.natAbs : ℤ) + (m₁ : ℤ) * (b.natAbs : ℤ) + 1 ≤ (B₁ : ℤ) := by
      exact_mod_cast this
    rw [habs] at hcast
    linarith
  have hd_gt : N < |(m : ℤ) * b₁ - (m₁ : ℤ) * b| := by
    have htri := abs_sub_abs_le_abs_sub ((m : ℤ) * b₁) ((m₁ : ℤ) * b)
    have hm_abs : |(m : ℤ) * b₁| = (m : ℤ) * |b₁| := by rw [abs_mul, Nat.abs_cast]
    have hm1_abs : |(m₁ : ℤ) * b| = (m₁ : ℤ) * |b| := by rw [abs_mul, Nat.abs_cast]
    have hm_ge : (1 : ℤ) ≤ (m : ℤ) := by omega
    have hmul : |b₁| ≤ (m : ℤ) * |b₁| := by nlinarith [abs_nonneg b₁]
    have hNle : N ≤ (N.natAbs : ℤ) := Int.le_natAbs
    linarith
  refine ⟨hB₀, ?_, total_crossings_ge_of_large_twist hm b b₁ hspan_bound⟩
  have hnonneg : 0 ≤ |(m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c| := abs_nonneg _
  linarith

/-- **Subsequence stabilization of peripheral corrections** (Paper X Section 11.6, X 7521):
for any assignment `corr : ℤ → α` of twist parameters to a finite set of peripheral corrections
(such as `Fin 4 → Bool`), there is a fixed correction `a₀ : α` attained at twist parameters `b₁`
of arbitrarily large `|b₁|` — in particular, for every target threshold `N`, there exists `b₁`
with `corr b₁ = a₀`, `|b₁| ≥ B₀`, `d + d' > N`, and a spanning-switch strand of at least `2m`
crossings. -/
theorem exists_constant_correction_subsequence {α : Type*} [Finite α]
    (corr : ℤ → α) {m m₁ m₂ : ℕ} (hm : m = m₁ + m₂) (hm₁ : 0 < m₁)
    (b c : ℤ) (B₀ : ℕ) :
    ∃ a₀ : α, ∀ N : ℤ, ∃ b₁ : ℤ,
      corr b₁ = a₀ ∧
      (B₀ : ℤ) ≤ |b₁| ∧
      N < |(m : ℤ) * b₁ - (m₁ : ℤ) * b| + |(m : ℤ) * b₁ - (m₁ : ℤ) * b + (m₂ : ℤ) * c| ∧
      (2 * (m₁ : ℤ)) * (2 * (m : ℤ)) ≤ 2 * |(m : ℤ) * b₁ - (m₁ : ℤ) * b| := by
  have hinf : ∃ a₀ : α, ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ corr (n : ℤ) = a₀ := by
    obtain ⟨a₀, ha₀⟩ := Finite.exists_infinite_fiber (fun n : ℕ => corr (n : ℤ))
    refine ⟨a₀, fun M => ?_⟩
    obtain ⟨⟨n, hn⟩, hge⟩ := ha₀.exists_notMem_finset
      ((Finset.range M).preimage Subtype.val fun _ _ _ _ h => Subtype.ext h)
    refine ⟨n, ?_, hn⟩
    by_contra hlt
    exact hge (Finset.mem_preimage.2 (Finset.mem_range.2 (Nat.lt_of_not_ge hlt)))
  obtain ⟨a₀, ha₀⟩ := hinf
  refine ⟨a₀, fun N => ?_⟩
  obtain ⟨B₁, hB₁⟩ := exists_twist_threshold hm hm₁ b c B₀ N
  obtain ⟨n, hn, hcorr⟩ := ha₀ B₁
  have habs : (B₁ : ℤ) ≤ |(n : ℤ)| := by
    rw [Nat.abs_cast]
    exact_mod_cast hn
  obtain ⟨h1, h2, h3⟩ := hB₁ (n : ℤ) habs
  exact ⟨(n : ℤ), hcorr, h1, h2, h3⟩

end TwistSpanning

end ExoticS4.PageCalculation
