import ExoticS4.Paper.Characters.ConcreteMatchedPin
import ExoticS4.Paper.Characters.ConcretePinExternalRigidity
import ExoticS4.Paper.Characters.CycleFaceEigenbasis
import ExoticS4.Paper.Characters.CycleFaceOpen
import ExoticS4.Paper.Characters.DistinctFieldPrescriptions
import ExoticS4.Paper.Characters.UnconditionalPinTests
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Subst

/-!
# Cycle-face prescriptions, non-square discriminants, and open avoidance

Connect the mod-41 pin-slice specialization theorems (`UnconditionalPinTests`), the concrete rigid
matched pin (`ConcreteMatchedPin`, `ConcretePinExternalRigidity`), and basis-free meridian
diagonalization (`CycleFaceEigenbasis`) for cycle faces (blueprint I.24; paper X, lines
1471–1473, 1523–1603):

1. **Order-to-regularity implication:** a unit whose square has order exceeding `1` (in particular
   exceeding `√|E| + 1`) satisfies `(u : E) ^ 2 ≠ 1`.
2. **Distinct-field cycle-face trace prescriptions** (X l.1552–1577, 1591–1594):
   given the function-field / finite-type trace and unit-defect hypotheses, for any `N : ℕ`, a
   single zone word realizes arbitrary trace pairs `±(s j, t j)` on the two free edges
   `(w⁻¹, μ * w⁻¹)` simultaneously at `N` distinct odd-degree test fields, without requiring
   manual pre-diagonalization of `μ`.
3. **Two-test non-square cycle-face discriminant products** (X l.1552–1603):
   given the geometric function-field and unit-defect hypotheses, over two distinct odd-degree
   test fields, a zone word produces a discriminant product `d * d'` that is a unit at both test
   primes, splits at test 0, fails to split at test 1, and is a non-square in the geometric
   function field `G`, simultaneously across all four shared meridians.
4. **Concrete rigid matched pin cycle-face Zariski-open avoidance** (X l.1471–1473, 1579–1594):
   base-change and conjugation invariance of `SL₂` Zariski density wire
   `MatchedPinData.dense_constituent` directly into `CycleFaceOpen.exists_word_on_cycleFace_open`
   over every algebraically closed extension `L` of the pin field, eliminating manual
   diagonalization of the cycle word `μ`.
-/

namespace ExoticS4.Characters.Marking

open Matrix ProjectiveLine TauCeti
open scoped MatrixGroups Polynomial

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

section OrderRegularity

/-- A unit whose square has multiplicative order strictly greater than `1` is regular:
its square differs from `1` (X l.1567–1577). -/
theorem unit_sq_ne_one_of_one_lt_orderOf {R : Type*} [Monoid R] (u : Rˣ)
    (h : 1 < orderOf (u ^ 2)) : (u : R) ^ 2 ≠ 1 := by
  intro he
  have hu : u ^ 2 = 1 := Units.ext he
  rw [hu, orderOf_one] at h
  exact lt_irrefl 1 h

/-- Order-to-regularity bridge: the large-order bound `(Fintype.card E).sqrt + 1 < orderOf (u ^ 2)`
produced by `UnconditionalPinTests` implies `(u : E) ^ 2 ≠ 1` (X l.1545–1551, 1567–1577). -/
theorem unit_sq_ne_one_of_fintypeCard_sqrt_lt_orderOf {E : Type*} [Monoid E] [Fintype E]
    (u : Eˣ) (h : (Fintype.card E).sqrt + 1 < orderOf (u ^ 2)) : (u : E) ^ 2 ≠ 1 :=
  unit_sq_ne_one_of_one_lt_orderOf u (lt_of_le_of_lt (Nat.le_add_left 1 _) h)

end OrderRegularity

section OddExtensionHelpers

private theorem odd_finrank_oddExtension {B : Type} [Field B] [Finite B] [CharP B 41]
    {N : ℕ} (d : ℕ) (j : Fin N) :
    Odd (Module.finrank B (FiniteField.Extension B 41 (2 * (d + j.val) + 1))) := by
  rw [FiniteField.finrank_extension B 41 (2 * (d + j.val) + 1)]
  exact ⟨d + j.val, rfl⟩

private theorem four_le_natCard_oddExtension {B : Type} [Field B] [Finite B] [CharP B 41]
    {N : ℕ} (d : ℕ) (j : Fin N) :
    4 ≤ Nat.card (FiniteField.Extension B 41 (2 * (d + j.val) + 1)) := by
  let E := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  let : CharP E 41 := charP_of_injective_algebraMap (algebraMap B E).injective 41
  exact (by decide : 4 ≤ 41).trans (Nat.le_of_dvd Nat.card_pos (dvd_card_field (p := 41)))

private theorem natCard_oddExtension_injective {B : Type} [Field B] [Finite B] [CharP B 41]
    {N : ℕ} (d : ℕ) :
    Function.Injective fun j : Fin N ↦
      Nat.card (FiniteField.Extension B 41 (2 * (d + j.val) + 1)) := by
  intro j k h
  have heq := (FiniteField.natCard_extension B 41 (2 * (d + j.val) + 1)).symm.trans
    (h.trans (FiniteField.natCard_extension B 41 (2 * (d + k.val) + 1)))
  have hdeg : 2 * (d + j.val) + 1 = 2 * (d + k.val) + 1 :=
    Nat.pow_right_injective Finite.one_lt_card heq
  exact Fin.ext (by omega)

private theorem surjective_each_of_surjective_pi {Γ ι : Type*}
    {G : ι → Type*} [∀ j, One (G j)] {f : ∀ j, Γ → G j}
    (hf : Function.Surjective fun w j ↦ f j w) (j : ι) :
    Function.Surjective (f j) := by
  classical
  intro g
  obtain ⟨w, hw⟩ := hf (fun k ↦ if h : k = j then h ▸ g else 1)
  exact ⟨w, by simpa using congrFun hw j⟩

private theorem exists_unconditional_pin_evaluations_on_ring {B A F : Type}
    [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] [IsIntegrallyClosed A]
    [Field F] [Algebra B F] [Algebra A F] [IsScalarTower B A F] [IsFractionRing A F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : A) (hs : s ≠ 0)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B s ((meridian k).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i))))
    (N minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ ev : ∀ j, A →ₐ[B] E j,
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        ∀ i, Function.Surjective fun w j ↦ projectiveQuotient (E j)
          (SpecialLinearGroup.map (ev j).toRingHom (ρ i w)) := by
  let U := Localization.Away s
  let ι : A →ₐ[B] U := IsScalarTower.toAlgHom B A U
  let ρU (i : Fin 6) : Γ i →* SL(2, U) := (SpecialLinearGroup.map ι.toRingHom).comp (ρ i)
  have hWordU (i : Fin 6) : ρU i (word i) =
      SpecialLinearGroup.map (algebraMap A U) (meridian (shared i)) := by
    ext a b
    simp [ρU, ι, hWord i]
  have htestU (i : Fin 6) : IsUnit (squareWordDefect (ρU i (u i)) (ρU i (v i))) := by
    change IsUnit (squareWordDefect (SpecialLinearGroup.map ι.toRingHom (ρ i (u i)))
      (SpecialLinearGroup.map ι.toRingHom (ρ i (v i))))
    rw [← map_squareWordDefect]
    exact (htest i).map ι.toRingHom
  have hOpen : ∀ (E : Type) [Field E] [Fintype E] [Algebra B E] [CharP E 41]
      (x : U →ₐ[B] E) (i : Fin 6) (y : QuadraticLine E 41),
      2 < Nat.card (MulAction.orbit
        (((projectiveQuotient E).comp (SpecialLinearGroup.map x.toRingHom)).comp
          (ρU i)).range y) := fun E _ _ _ _ x i y ↦
    two_lt_card_orbit_of_isUnit_squareWordDefect 41 (ρU i) (u i) (v i) (htestU i) x.toRingHom y
  obtain ⟨d, hd, xU, hprim, hord, hsurj⟩ :=
    exists_pin_projective_prescriptions_with_meridian_orders_of_functionField
      (B := B) (C := A) (F := F) hF hex s hs trace eigenvalue chart meridian meridianChart
      ρU word shared hEigen hWordU hOpen N minDegree
  let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  let ev (j : Fin N) : A →ₐ[B] E j := (xU j).comp ι
  refine ⟨d, hd, ev, fun j i ↦ hprim j i, fun j k ↦ ?_, fun i ↦ ?_⟩
  · have hu : Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) =
        Units.map (xU j).toRingHom.toMonoidHom
          (Units.map (algebraMap A U).toMonoidHom (eigenvalue k)) :=
      Units.ext rfl
    rw [hu]
    exact hord j k
  · have hmap : (fun w j ↦ projectiveQuotient (E j)
        (SpecialLinearGroup.map (ev j).toRingHom (ρ i w))) =
        (fun w j ↦ projectiveQuotient (E j)
          (SpecialLinearGroup.map (xU j).toRingHom (ρU i w))) := by
      funext w j
      congr 1
    rw [hmap]
    exact hsurj i

end OddExtensionHelpers

section CycleFacePrescriptions

/-- Basis-free form of `DistinctFieldPrescriptions.exists_word_on_cycleFace_distinct_tests`
(X l.1552–1577, 1591–1594). The unit eigenvalue `z i` of `ρ i μ` supplies a determinant-one
eigenbasis over `F i` via `exists_SL2_conj_diagonal_of_unit_root`, and trace invariance under
conjugation returns the prescribed free-edge traces `(s i, t i)` up to simultaneous sign at
each test field without pre-diagonalizing `μ`. -/
theorem exists_word_on_cycleFace_distinct_tests_of_unit_root {Γ ι : Type*} [Group Γ] [Finite ι]
    (F : ι → Type*) [∀ i, Field (F i)] [∀ i, NeZero (2 : F i)]
    (hsize : ∀ i, 4 ≤ Nat.card (F i))
    (hcard : Function.Injective fun i ↦ Nat.card (F i))
    (ρ : ∀ i, Γ →* SL(2, F i))
    (hρ : ∀ i, Function.Surjective ((projectiveQuotient (F i)).comp (ρ i)))
    (μ : Γ) (z : ∀ i, (F i)ˣ)
    (hz : ∀ i, (ρ i μ).val.charpoly.IsRoot (z i : F i))
    (hreg : ∀ i, (z i : F i) ^ 2 ≠ 1)
    (s t : ∀ i, F i) :
    ∃ w : Γ, ∀ i,
      (SL2.tr (ρ i w⁻¹) = s i ∧ SL2.tr (ρ i (μ * w⁻¹)) = t i) ∨
      (SL2.tr (ρ i w⁻¹) = -s i ∧ SL2.tr (ρ i (μ * w⁻¹)) = -t i) := by
  choose P hP using fun i ↦ exists_SL2_conj_diagonal_of_unit_root (ρ i μ) (z i) (hz i) (hreg i)
  let σ (i : ι) : Γ →* SL(2, F i) := (MulAut.conj (P i)).toMonoidHom.comp (ρ i)
  have hσ (i : ι) : Function.Surjective ((projectiveQuotient (F i)).comp (σ i)) := by
    let π := projectiveQuotient (F i)
    let basis := MulAut.conj (π (P i))
    intro g
    obtain ⟨v, hv⟩ := hρ i (basis.symm g)
    refine ⟨v, ?_⟩
    calc π (σ i v)
        = basis (π (ρ i v)) := by
          simp only [σ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
            map_mul, map_inv, basis]
      _ = g := hv ▸ basis.apply_symm_apply g
  obtain ⟨w, hw⟩ := exists_word_on_cycleFace_distinct_tests F hsize hcard σ hσ μ
    (fun i ↦ (z i : F i)) (fun i ↦ (z i).ne_zero) hreg hP s t
  have htr (i : ι) (g : Γ) : SL2.tr (σ i g) = SL2.tr (ρ i g) := SL2.tr_conj _ _
  exact ⟨w, fun i ↦ by simpa only [htr] using hw i⟩

/-- I.24, X l.1552–1577 and 1591–1594. Distinct-field cycle-face trace prescriptions, given a
normal finite-type affine model `A` of a function field `F` over its exact finite field of
constants `B` of characteristic 41 (`hF`, `hex`), trace charts, unit eigenvalues, and unit
squared-word defects (`htest`).

For any `N` and `minDegree`, there exist `d ≥ minDegree` and evaluations `ev` into the `N`
distinct odd-degree extensions `E j = FiniteField.Extension B 41 (2 * (d + j) + 1)` with
primitive zone-trace generation and large meridian orders such that, for every zone `i`,
meridian index `k`, element `μ : Γ i` having `eigenvalue k` as a root of `(ρ i μ).val.charpoly`,
and arbitrary target trace pairs `(s₀ j, t₀ j) : E j × E j`, a single word `w : Γ i` realizes
`(tr(ρ_j(w⁻¹)), tr(ρ_j(μ * w⁻¹))) = ±(s₀ j, t₀ j)` simultaneously at all `N` test fields. -/
theorem exists_unconditional_cycleFace_trace_prescriptions_of_functionField {B A F : Type}
    [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] [IsIntegrallyClosed A]
    [Field F] [Algebra B F] [Algebra A F] [IsScalarTower B A F] [IsFractionRing A F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : A) (hs : s ≠ 0)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B s ((meridian k).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i))))
    (N minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ ev : ∀ j, A →ₐ[B] E j,
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        ∀ (i : Fin 6) (k : Fin 4) (μ : Γ i),
          (ρ i μ).val.charpoly.IsRoot (eigenvalue k : A) →
          ∀ (s₀ t₀ : ∀ j, E j),
            ∃ w : Γ i, ∀ j,
              let ρj := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i)
              (SL2.tr (ρj w⁻¹) = s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = t₀ j) ∨
              (SL2.tr (ρj w⁻¹) = -s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = -t₀ j) := by
  obtain ⟨d, hd, ev, hprim, hord, hsurj⟩ :=
    exists_unconditional_pin_evaluations_on_ring hF hex s hs trace eigenvalue chart meridian
      meridianChart ρ word shared hEigen hWord u v htest N minDegree
  let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  let (j : Fin N) : CharP (E j) 41 :=
    charP_of_injective_algebraMap (algebraMap B (E j)).injective 41
  let (j : Fin N) : NeZero (2 : E j) :=
    NeZero.of_not_dvd (R := E j) (n := 2) (p := 41) (by decide)
  refine ⟨d, hd, ev, hprim, hord, fun i k μ hμ s₀ t₀ ↦ ?_⟩
  let ρj (j : Fin N) : Γ i →* SL(2, E j) := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i)
  let zj (j : Fin N) : (E j)ˣ := Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k)
  have hz (j : Fin N) : (ρj j μ).val.charpoly.IsRoot (zj j : E j) := by
    change ((ρ i μ).val.map (ev j).toRingHom).charpoly.IsRoot (ev j (eigenvalue k : A))
    rw [Matrix.charpoly_map]
    exact hμ.map (ev j).toRingHom
  have hreg (j : Fin N) : (zj j : E j) ^ 2 ≠ 1 :=
    unit_sq_ne_one_of_one_lt_orderOf (zj j) (lt_of_le_of_lt (Nat.le_add_left 1 _) (hord j k))
  have hρj (j : Fin N) : Function.Surjective ((projectiveQuotient (E j)).comp (ρj j)) :=
    surjective_each_of_surjective_pi (hsurj i) j
  exact exists_word_on_cycleFace_distinct_tests_of_unit_root E
    (four_le_natCard_oddExtension d) (natCard_oddExtension_injective d) ρj hρj μ zj hz hreg s₀ t₀

/-- I.24, X l.1523–1577 and 1591–1594. Distinct-field cycle-face trace prescriptions, given a
finite-type integral domain `A` over `ZMod 41` carrying six transcendental zone traces, four
meridian matrices with unit eigenvalues and transcendental squared traces, and six zone
representations with shared meridian words and unit squared-word defects. -/
theorem exists_unconditional_cycleFace_trace_prescriptions_of_finiteType
    {A : Type} [CommRing A] [IsDomain A] [Algebra (ZMod 41) A] [Algebra.FiniteType (ZMod 41) A]
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)]
    (trace : Fin 6 → A) (htrace : ∀ i, Transcendental (ZMod 41) (trace i))
    (meridian : Fin 4 → SL(2, A))
    (hmeridian : ∀ k, Transcendental (ZMod 41) ((meridian k).val.trace ^ 2))
    (eigenvalue : Fin 4 → Aˣ)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i)))) :
    ∃ (B : Type) (_ : Field B) (_ : Finite B) (_ : CharP B 41),
      ∀ (N minDegree : ℕ), ∃ d : ℕ, minDegree ≤ d ∧
        let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
        ∃ ev : ∀ j, A →ₐ[ZMod 41] E j,
          (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
          (∀ j k, (Nat.card (E j)).sqrt + 1 <
            orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
          ∀ (i : Fin 6) (k : Fin 4) (μ : Γ i),
            (ρ i μ).val.charpoly.IsRoot (eigenvalue k : A) →
            ∀ (s₀ t₀ : ∀ j, E j),
              ∃ w : Γ i, ∀ j,
                let ρj := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i)
                (SL2.tr (ρj w⁻¹) = s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = t₀ j) ∨
                (SL2.tr (ρj w⁻¹) = -s₀ j ∧ SL2.tr (ρj (μ * w⁻¹)) = -t₀ j) := by
  obtain ⟨B, _, _, _, hpres⟩ :=
    exists_pin_projective_prescriptions_of_finiteType trace htrace meridian hmeridian
      eigenvalue hEigen ρ word shared hWord u v htest
  refine ⟨B, inferInstance, inferInstance, inferInstance, fun N minDegree ↦ ?_⟩
  obtain ⟨d, hd, ev, hprim, hord, hsurj⟩ := hpres N minDegree
  let E (j : Fin N) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  let (j : Fin N) : CharP (E j) 41 :=
    charP_of_injective_algebraMap (algebraMap B (E j)).injective 41
  let (j : Fin N) : NeZero (2 : E j) :=
    NeZero.of_not_dvd (R := E j) (n := 2) (p := 41) (by decide)
  refine ⟨d, hd, ev, hprim, hord, fun i k μ hμ s₀ t₀ ↦ ?_⟩
  let ρj (j : Fin N) : Γ i →* SL(2, E j) := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i)
  let zj (j : Fin N) : (E j)ˣ := Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k)
  have hz (j : Fin N) : (ρj j μ).val.charpoly.IsRoot (zj j : E j) := by
    change ((ρ i μ).val.map (ev j).toRingHom).charpoly.IsRoot (ev j (eigenvalue k : A))
    rw [Matrix.charpoly_map]
    exact hμ.map (ev j).toRingHom
  have hreg (j : Fin N) : (zj j : E j) ^ 2 ≠ 1 :=
    unit_sq_ne_one_of_one_lt_orderOf (zj j) (lt_of_le_of_lt (Nat.le_add_left 1 _) (hord j k))
  have hρj (j : Fin N) : Function.Surjective ((projectiveQuotient (E j)).comp (ρj j)) :=
    surjective_each_of_surjective_pi (hsurj i) j
  exact exists_word_on_cycleFace_distinct_tests_of_unit_root E
    (four_le_natCard_oddExtension d) (natCard_oddExtension_injective d) ρj hρj μ zj hz hreg s₀ t₀

end CycleFacePrescriptions

section CycleFaceNonSquare

/-- I.24, X l.1552–1603. Two-test non-square cycle-face discriminant theorem.
Combines `exists_pin_projective_prescriptions_with_meridian_orders_of_functionField`
(`UnconditionalPinTests`) with `exists_word_on_cycleFace_of_meridian_root`:
given a normal finite-type affine model `A` of a function field `C` over its exact finite field
of constants `B` of characteristic 41 with geometric compositum `G`, six zone groups with unit
`squareWordDefect`, and four shared meridians with unit eigenvalues `eigenvalue : Fin 4 → Aˣ`,
there exist two distinct odd-degree test fields `E j = FiniteField.Extension B 41 (2 * (d + j) + 1)`
and evaluations `ev : ∀ j : Fin 2, A →ₐ[B] E j` such that for every zone `i`, meridian index `k`,
and element `μ : Γ i` having `eigenvalue k` as a root of `(ρ i μ).val.charpoly`, there is a zone
word `w : Γ i` whose cycle-face discriminant product `d₁ * d₂` is a unit at both test primes,
splits on `w⁻¹` at both tests, splits on `μ * w⁻¹` at test 0 and fails to split at test 1, is a
square at `ev 0`, is a non-square at `ev 1`, and is a non-square in the geometric function
field `G`. -/
theorem exists_unconditional_cycleFace_nonsquare_discriminants
    {B A G : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] [IsIntegrallyClosed A]
    [Field G] [Algebra B G] [Algebra (AlgebraicClosure B) G]
    [IsScalarTower B (AlgebraicClosure B) G] {C : IntermediateField B G}
    [Algebra A C] [IsScalarTower B A C] [IsFractionRing A C]
    (hF : IsFunctionField B C) (hex : IsIntegrallyClosedIn B C)
    (hgeom : TauCeti.constantCompositum C (AlgebraicClosure B) G = ⊤)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : A) (hs : s ≠ 0)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B s ((meridian k).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i))))
    (minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin 2) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ ev : ∀ j, A →ₐ[B] E j,
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        ∀ (i : Fin 6) (k : Fin 4) (μ : Γ i),
          (ρ i μ).val.charpoly.IsRoot (eigenvalue k : A) →
          ∃ w : Γ i,
            let σ (j : Fin 2) := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ i)
            let d₁ := traceDiscriminant (ρ i w⁻¹)
            let d₂ := traceDiscriminant (ρ i (μ * w⁻¹))
            (∀ j,
              let q := RingHom.ker (ev j).toRingHom
              letI : q.IsPrime := RingHom.ker_isPrime (ev j).toRingHom
              IsUnit (algebraMap A (Localization.AtPrime q) d₁) ∧
                IsUnit (algebraMap A (Localization.AtPrime q) d₂)) ∧
            (∀ j, (σ j w⁻¹).val.charpoly.Splits) ∧
            (σ 0 (μ * w⁻¹)).val.charpoly.Splits ∧ ¬ (σ 1 (μ * w⁻¹)).val.charpoly.Splits ∧
            IsSquare (ev 0 (d₁ * d₂)) ∧ ¬ IsSquare (ev 1 (d₁ * d₂)) ∧
            ¬ IsSquare ((algebraMap A C (d₁ * d₂) : C) : G) := by
  obtain ⟨d, hd, ev, hprim, hord, hsurj⟩ :=
    exists_unconditional_pin_evaluations_on_ring (F := C) hF hex s hs trace eigenvalue chart
      meridian meridianChart ρ word shared hEigen hWord u v htest 2 minDegree
  let E (j : Fin 2) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
  have hchar : ringChar B ≠ 2 := by
    rw [ringChar.eq B 41]
    decide
  refine ⟨d, hd, ev, hprim, hord, fun i k μ hμ ↦ ?_⟩
  have hreg (j : Fin 2) : ev j (eigenvalue k : A) ^ 2 ≠ 1 :=
    unit_sq_ne_one_of_one_lt_orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k))
      (lt_of_le_of_lt (Nat.le_add_left 1 _) (hord j k))
  have hρj (j : Fin 2) :
      Function.Surjective (((projectiveQuotient (E j)).comp
        (SpecialLinearGroup.map (ev j).toRingHom)).comp (ρ i)) :=
    surjective_each_of_surjective_pi (hsurj i) j
  exact exists_word_on_cycleFace_of_meridian_root hchar hex hgeom E
    (odd_finrank_oddExtension d) (four_le_natCard_oddExtension d)
    (natCard_oddExtension_injective d) ev (ρ i) hρj μ (eigenvalue k) hμ hreg

/-- I.24, X l.1552–1603. Simultaneous two-test non-square cycle-face discriminant theorem across
all four shared meridians: using a single pair of distinct odd-degree test fields `E 0, E 1`
and evaluations `ev 0, ev 1`, choose one zone word `w m : Γ (zone m)` for each shared meridian
`m : Fin 4` whose cycle-face discriminant product `d₁ * d₂` is a unit at both test primes,
splits at test 0, fails to split at test 1, is a square at `ev 0`, is a non-square at `ev 1`,
and is a non-square in the geometric function field `G`. -/
theorem exists_unconditional_cycleFace_nonsquare_discriminants_meridians
    {B A G : Type} [Field B] [Finite B] [CharP B 41]
    [CommRing A] [Algebra B A] [Algebra.FiniteType B A] [IsIntegrallyClosed A]
    [Field G] [Algebra B G] [Algebra (AlgebraicClosure B) G]
    [IsScalarTower B (AlgebraicClosure B) G] {C : IntermediateField B G}
    [Algebra A C] [IsScalarTower B A C] [IsFractionRing A C]
    (hF : IsFunctionField B C) (hex : IsIntegrallyClosedIn B C)
    (hgeom : TauCeti.constantCompositum C (AlgebraicClosure B) G = ⊤)
    {Γ : Fin 6 → Type} [∀ i, Group (Γ i)] (s : A) (hs : s ≠ 0)
    (trace : Fin 6 → A) (eigenvalue : Fin 4 → Aˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B s (trace i))
    (meridian : Fin 4 → SL(2, A))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B s ((meridian k).val.trace ^ 2))
    (ρ : ∀ i, Γ i →* SL(2, A)) (word : ∀ i, Γ i) (shared : Fin 6 → Fin 4)
    (hEigen : ∀ k, (meridian k).val.charpoly.IsRoot (eigenvalue k : A))
    (hWord : ∀ i, ρ i (word i) = meridian (shared i))
    (u v : ∀ i, Γ i) (htest : ∀ i, IsUnit (squareWordDefect (ρ i (u i)) (ρ i (v i))))
    (zone : Fin 4 → Fin 6) (μ : ∀ m, Γ (zone m))
    (hμ : ∀ m, (ρ (zone m) (μ m)).val.charpoly.IsRoot (eigenvalue m : A))
    (minDegree : ℕ) :
    ∃ d : ℕ, minDegree ≤ d ∧
      let E (j : Fin 2) := FiniteField.Extension B 41 (2 * (d + j.val) + 1)
      ∃ (ev : ∀ j, A →ₐ[B] E j) (w : ∀ m : Fin 4, Γ (zone m)),
        (∀ j i, Subfield.closure {ev j (trace i)} = ⊤) ∧
        (∀ j k, (Nat.card (E j)).sqrt + 1 <
          orderOf (Units.map (ev j).toRingHom.toMonoidHom (eigenvalue k) ^ 2)) ∧
        ∀ m : Fin 4,
          let σ (j : Fin 2) := (SpecialLinearGroup.map (ev j).toRingHom).comp (ρ (zone m))
          let d₁ := traceDiscriminant (ρ (zone m) (w m)⁻¹)
          let d₂ := traceDiscriminant (ρ (zone m) (μ m * (w m)⁻¹))
          (∀ j,
            let q := RingHom.ker (ev j).toRingHom
            letI : q.IsPrime := RingHom.ker_isPrime (ev j).toRingHom
            IsUnit (algebraMap A (Localization.AtPrime q) d₁) ∧
              IsUnit (algebraMap A (Localization.AtPrime q) d₂)) ∧
          (∀ j, (σ j (w m)⁻¹).val.charpoly.Splits) ∧
          (σ 0 (μ m * (w m)⁻¹)).val.charpoly.Splits ∧
            ¬ (σ 1 (μ m * (w m)⁻¹)).val.charpoly.Splits ∧
          IsSquare (ev 0 (d₁ * d₂)) ∧ ¬ IsSquare (ev 1 (d₁ * d₂)) ∧
          ¬ IsSquare ((algebraMap A C (d₁ * d₂) : C) : G) := by
  obtain ⟨d, hd, ev, hprim, hord, hall⟩ :=
    exists_unconditional_cycleFace_nonsquare_discriminants hF hex hgeom s hs trace eigenvalue
      chart meridian meridianChart ρ word shared hEigen hWord u v htest minDegree
  choose w hw using fun m : Fin 4 ↦ hall (zone m) m (μ m) (hμ m)
  exact ⟨d, hd, ev, w, hprim, hord, hw⟩

end CycleFaceNonSquare

section CycleFaceZariskiOpen

private theorem linearMap_eval_algebraMap {K L σ : Type*} [Field K] [Field L] [Algebra K L]
    [Finite σ] (f : L →ₗ[K] K) (Q : MvPolynomial σ L) (x : σ → K) :
    f (MvPolynomial.eval (fun a ↦ algebraMap K L (x a)) Q) =
      MvPolynomial.eval x (∑ m ∈ Q.support, MvPolynomial.monomial m (f (Q.coeff m))) := by
  classical
  let := Fintype.ofFinite σ
  rw [MvPolynomial.eval_eq', map_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hprod : (∏ a : σ, algebraMap K L (x a) ^ m a) =
      algebraMap K L (∏ a : σ, x a ^ m a) := by
    simp only [map_prod, map_pow]
  rw [hprod, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm,
    MvPolynomial.eval_monomial]
  congr 1
  exact (Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)).symm

private theorem mvPolynomial_eq_zero_of_eval_algebraMap_eq_zero {K L : Type*} [Field K]
    [Infinite K] [Field L] [Algebra K L] :
    ∀ {n : ℕ} (R : MvPolynomial (Fin n) L),
      (∀ v : Fin n → K, MvPolynomial.eval (fun i ↦ algebraMap K L (v i)) R = 0) → R = 0
  | 0, R, hR => by
    have h0 : MvPolynomial.constantCoeff R = 0 := by
      have := hR Fin.elim0
      rwa [show MvPolynomial.eval (fun i : Fin 0 ↦ algebraMap K L (Fin.elim0 i)) R =
        MvPolynomial.constantCoeff R from by
          rw [← MvPolynomial.eval_zero]
          congr 2; funext i; exact i.elim0] at this
    ext m
    have hm : m = 0 := Finsupp.ext fun i ↦ i.elim0
    subst hm
    simpa [MvPolynomial.constantCoeff_eq] using h0
  | n + 1, R, hR => by
    classical
    let p : (MvPolynomial (Fin n) L)[X] := MvPolynomial.finSuccEquiv L n R
    suffices hp : p = 0 from
      (MvPolynomial.finSuccEquiv L n).injective (hp.trans (map_zero _).symm)
    refine AddMonoidAlgebra.ext (Finsupp.ext fun d ↦ ?_)
    change p.coeff d = (0 : (MvPolynomial (Fin n) L)[X]).coeff d
    rw [Polynomial.coeff_zero]
    apply mvPolynomial_eq_zero_of_eval_algebraMap_eq_zero (K := K)
    intro v
    let ev : MvPolynomial (Fin n) L →+* L := MvPolynomial.eval (fun i ↦ algebraMap K L (v i))
    let q : L[X] := p.map ev
    have hq_root : ∀ t : K, q.IsRoot (algebraMap K L t) := by
      intro t
      rw [Polynomial.IsRoot.def]
      let w : Fin (n + 1) → K := Fin.cons t v
      have h1 := MvPolynomial.eval_eq_eval_mv_eval'
        (fun i ↦ algebraMap K L (v i)) (algebraMap K L t) R
      have hcons : Fin.cons (algebraMap K L t) (fun i ↦ algebraMap K L (v i)) =
          fun i ↦ algebraMap K L (w i) := by
        funext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
      rw [hcons, hR w] at h1
      exact h1.symm
    have hinf : Set.Infinite {x : L | q.IsRoot x} :=
      (Set.infinite_range_of_injective (algebraMap K L).injective).mono (by
        rintro _ ⟨t, rfl⟩; exact hq_root t)
    have hq0 : q = 0 := by
      by_contra hne
      have hfin : {x : L | q.IsRoot x}.Finite :=
        q.roots.toFinset.finite_toSet.subset fun x hx ↦
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hx)
      exact hinf hfin
    have hc : q.coeff d = 0 := by rw [hq0, Polynomial.coeff_zero]
    simpa [q, ev] using hc

private theorem eval_sl2_cleared_chart {L : Type*} [Field L]
    (Q : MvPolynomial (Fin 2 × Fin 2) L) (M : SL(2, L)) :
    let D := Q.totalDegree
    let R : MvPolynomial (Fin 3) L := ∑ m ∈ Q.support,
      MvPolynomial.C (Q.coeff m) *
        MvPolynomial.X 0 ^ (m (0, 0) + (D - m (1, 1))) *
        MvPolynomial.X 1 ^ m (0, 1) *
        MvPolynomial.X 2 ^ m (1, 0) *
        (1 + MvPolynomial.X 1 * MvPolynomial.X 2) ^ m (1, 1)
    MvPolynomial.eval ![M.val 0 0, M.val 0 1, M.val 1 0] R =
      M.val 0 0 ^ D * MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q := by
  classical
  intro D R
  have hdet : 1 + M.val 0 1 * M.val 1 0 = M.val 0 0 * M.val 1 1 := by
    have h := M.property
    rw [Matrix.det_fin_two] at h
    linear_combination -h
  rw [map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : m (1, 1) ≤ D := by
    refine le_trans ?_ (Finset.le_sup (f := fun s : (Fin 2 × Fin 2) →₀ ℕ ↦ s.sum fun _ e ↦ e) hm)
    by_cases hmem : (1, 1) ∈ m.support
    · exact Finset.single_le_sum (f := fun ij ↦ m ij) (fun _ _ ↦ Nat.zero_le _) hmem
    · simp [Finsupp.notMem_support_iff.mp hmem]
  have hprod : (∏ ij : Fin 2 × Fin 2, M.val ij.1 ij.2 ^ m ij) =
      M.val 0 0 ^ m (0, 0) * M.val 0 1 ^ m (0, 1) * M.val 1 0 ^ m (1, 0) *
        M.val 1 1 ^ m (1, 1) := by
    rw [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]
    ring
  rw [hprod]
  simp only [map_mul, map_add, map_one, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, hdet, mul_pow]
  have hpow : M.val 0 0 ^ (m (0, 0) + (D - m (1, 1))) * M.val 0 0 ^ m (1, 1) =
      M.val 0 0 ^ D * M.val 0 0 ^ m (0, 0) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc Q.coeff m * M.val 0 0 ^ (m (0, 0) + (D - m (1, 1))) * M.val 0 1 ^ m (0, 1) *
        M.val 1 0 ^ m (1, 0) * (M.val 0 0 ^ m (1, 1) * M.val 1 1 ^ m (1, 1))
      = Q.coeff m * (M.val 0 0 ^ (m (0, 0) + (D - m (1, 1))) * M.val 0 0 ^ m (1, 1)) *
          M.val 0 1 ^ m (0, 1) * M.val 1 0 ^ m (1, 0) * M.val 1 1 ^ m (1, 1) := by ring
    _ = Q.coeff m * (M.val 0 0 ^ D * M.val 0 0 ^ m (0, 0)) *
          M.val 0 1 ^ m (0, 1) * M.val 1 0 ^ m (1, 0) * M.val 1 1 ^ m (1, 1) := by rw [hpow]
    _ = M.val 0 0 ^ D * (Q.coeff m * (M.val 0 0 ^ m (0, 0) * M.val 0 1 ^ m (0, 1) *
          M.val 1 0 ^ m (1, 0) * M.val 1 1 ^ m (1, 1))) := by ring

/-- Base change of `SL₂` Zariski density: if `ρ : G →* SL(2, K)` is Zariski dense over a
characteristic-zero field `K`, then its base change to any extension field `L` of `K` is
Zariski dense in `SL(2, L)` (X l.1156–1157, 1471–1473). -/
theorem sl2_zariski_dense_extendScalars {K L G : Type*} [Field K] [CharZero K]
    [Field L] [Algebra K L] [Group G] (ρ : G →* SL(2, K))
    (hdense : ∀ P : MvPolynomial (Fin 2 × Fin 2) K,
      (∀ g, MvPolynomial.eval (fun ij ↦ (ρ g).val ij.1 ij.2) P = 0) →
      ∀ A : SL(2, K), MvPolynomial.eval (fun ij ↦ A.val ij.1 ij.2) P = 0) :
    let σ := (SpecialLinearGroup.map (algebraMap K L)).comp ρ
    ∀ Q : MvPolynomial (Fin 2 × Fin 2) L,
      (∀ g, MvPolynomial.eval (fun ij ↦ (σ g).val ij.1 ij.2) Q = 0) →
      ∀ M : SL(2, L), MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q = 0 := by
  classical
  have : CharZero L := Algebra.charZero_of_charZero K L
  intro σ Q hQ
  have hK : ∀ A : SL(2, K),
      MvPolynomial.eval (fun ij ↦ algebraMap K L (A.val ij.1 ij.2)) Q = 0 := by
    intro A
    let b := Module.Basis.ofVectorSpace K L
    apply b.repr.injective
    ext α
    rw [map_zero, Finsupp.zero_apply]
    change b.coord α (MvPolynomial.eval (fun ij ↦ algebraMap K L (A.val ij.1 ij.2)) Q) = 0
    rw [linearMap_eval_algebraMap]
    apply hdense
    intro g
    rw [← linearMap_eval_algebraMap]
    have hg : MvPolynomial.eval (fun ij ↦ algebraMap K L ((ρ g).val ij.1 ij.2)) Q = 0 := hQ g
    rw [hg, map_zero]
  let D := Q.totalDegree
  let R : MvPolynomial (Fin 3) L := ∑ m ∈ Q.support,
    MvPolynomial.C (Q.coeff m) *
      MvPolynomial.X 0 ^ (m (0, 0) + (D - m (1, 1))) *
      MvPolynomial.X 1 ^ m (0, 1) *
      MvPolynomial.X 2 ^ m (1, 0) *
      (1 + MvPolynomial.X 1 * MvPolynomial.X 2) ^ m (1, 1)
  have hXR : MvPolynomial.X 0 * R = 0 := by
    apply mvPolynomial_eq_zero_of_eval_algebraMap_eq_zero (K := K)
    intro v
    by_cases hv0 : v 0 = 0
    · simp [hv0]
    · let A : SL(2, K) := ⟨!![v 0, v 1; v 2, (1 + v 1 * v 2) / v 0], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp [hv0]
        ring⟩
      let AL : SL(2, L) := SpecialLinearGroup.map (algebraMap K L) A
      have hvec : (fun i : Fin 3 ↦ algebraMap K L (v i)) =
          ![AL.val 0 0, AL.val 0 1, AL.val 1 0] := by
        funext i
        fin_cases i <;> rfl
      rw [map_mul, hvec, eval_sl2_cleared_chart Q AL]
      have hQA : MvPolynomial.eval (fun ij ↦ AL.val ij.1 ij.2) Q = 0 := hK A
      rw [hQA, mul_zero, mul_zero]
  have hR0 : R = 0 := (mul_eq_zero.mp hXR).resolve_left (MvPolynomial.X_ne_zero 0)
  have hopen : ∀ M : SL(2, L), M.val 0 0 ≠ 0 →
      MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q = 0 := by
    intro M hM0
    have hchart : MvPolynomial.eval ![M.val 0 0, M.val 0 1, M.val 1 0] R =
        M.val 0 0 ^ D * MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q :=
      eval_sl2_cleared_chart Q M
    have h0 : M.val 0 0 ^ D * MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q = 0 := by
      rw [← hchart, hR0, map_zero]
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero D hM0)
  intro M
  by_cases hM0 : M.val 0 0 ≠ 0
  · exact hopen M hM0
  · push Not at hM0
    have hM01 : M.val 0 1 ≠ 0 := by
      intro h01
      have hdet := M.property
      rw [Matrix.det_fin_two, hM0, h01] at hdet
      simp at hdet
    let U : Matrix (Fin 2) (Fin 2) L[X] := !![1, 0; Polynomial.X, 1]
    let p : L[X] := MvPolynomial.eval₂ Polynomial.C
      (fun ij : Fin 2 × Fin 2 ↦ (M.val.map Polynomial.C * U) ij.1 ij.2) Q
    have hp_eval (t : L) : p.eval t =
        MvPolynomial.eval (fun ij : Fin 2 × Fin 2 ↦ (M.val * !![1, 0; t, 1]) ij.1 ij.2) Q := by
      have hhom : (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C
          (fun ij : Fin 2 × Fin 2 ↦ (M.val.map Polynomial.C * U) ij.1 ij.2)) =
          MvPolynomial.eval (fun ij : Fin 2 × Fin 2 ↦ (M.val * !![1, 0; t, 1]) ij.1 ij.2) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          simp
        · intro ij
          rcases ij with ⟨a, b⟩
          fin_cases a <;> fin_cases b <;>
            simp [U, Matrix.mul_apply, Fin.sum_univ_two]
      exact RingHom.congr_fun hhom Q
    have hp_root (t : L) (ht : t ≠ 0) : p.IsRoot t := by
      rw [Polynomial.IsRoot.def, hp_eval]
      let Et : SL(2, L) := ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩
      have hEntry : (M * Et).val 0 0 ≠ 0 := by
        have hval : (M * Et).val 0 0 = M.val 0 1 * t := by
          change (M.val * !![1, 0; t, 1]) 0 0 = M.val 0 1 * t
          simp [Matrix.mul_apply, Fin.sum_univ_two, hM0]
        rw [hval]
        exact mul_ne_zero hM01 ht
      exact hopen (M * Et) hEntry
    have hinf : Set.Infinite {t : L | p.IsRoot t} :=
      (Set.infinite_univ.sdiff (Set.finite_singleton (0 : L))).mono (by
        intro t ht
        exact hp_root t (Set.notMem_singleton_iff.mp ht.2))
    have hp0 : p = 0 := by
      by_contra hne
      have hfin : {t : L | p.IsRoot t}.Finite :=
        p.roots.toFinset.finite_toSet.subset fun t ht ↦
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ht)
      exact hinf hfin
    have h0 := hp_eval 0
    rw [hp0, Polynomial.eval_zero] at h0
    have hI : (!![(1 : L), 0; 0, 1] : Matrix (Fin 2) (Fin 2) L) = 1 := by
      ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [hI, mul_one] at h0
    exact h0.symm

private theorem exists_unit_root_of_trace_sq_ne_four {L : Type*} [Field L] [IsAlgClosed L]
    (M : SL(2, L)) (hreg : SL2.tr M ^ 2 ≠ 4) :
    ∃ z : Lˣ, M.val.charpoly.IsRoot (z : L) ∧ (z : L) ^ 2 ≠ 1 := by
  have hdeg : M.val.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_fin_two, M.property]
    have hd : (Polynomial.X ^ 2 - Polynomial.C M.val.trace * Polynomial.X + Polynomial.C 1 :
        L[X]).degree = 2 := by compute_degree!
    rw [hd]
    decide
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root M.val.charpoly hdeg
  have h : z ^ 2 - SL2.tr M * z + 1 = 0 := by
    simpa only [Polynomial.IsRoot.def, Matrix.charpoly_fin_two, M.property, SL2.tr,
      Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C] using hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at h
  have hsq : z ^ 2 ≠ 1 := by
    intro h1
    apply hreg
    have htr : SL2.tr M * z = 2 := by linear_combination -h + h1
    have htr2 : SL2.tr M ^ 2 * z ^ 2 = 4 := by
      calc SL2.tr M ^ 2 * z ^ 2 = (SL2.tr M * z) ^ 2 := by ring
        _ = 2 ^ 2 := by rw [htr]
        _ = 4 := by norm_num
    simpa [h1] using htr2
  exact ⟨Units.mk0 z hz0, hz, hsq⟩

/-- Basis-free form of `CycleFaceOpen.exists_word_on_cycleFace_open` (X l.1471–1473, 1579–1594).
Given any Zariski-dense representation `ρ : W →* SL(2, L)` over an algebraically closed field `L`
and an element `μ : W` whose squared trace is transcendental over `k` (hence `tr(ρ μ)² ≠ 4`),
`exists_SL2_conj_diagonal_of_unit_root` automatically diagonalizes `ρ μ` over `L` and produces a
word `w : W` avoiding the zero locus of any nonzero `P : MvPolynomial (Fin 2) (Polynomial k)`. -/
theorem exists_word_on_cycleFace_open_of_dense {k L W : Type*} [Field k] [Field L]
    [IsAlgClosed L] [Algebra k L] [Group W] (ρ : W →* SL(2, L))
    (μ : W) (htr : Transcendental k (SL2.tr (ρ μ) ^ 2))
    (hdense : ∀ Q : MvPolynomial (Fin 2 × Fin 2) L,
      (∀ w, MvPolynomial.eval (fun ij ↦ (ρ w).val ij.1 ij.2) Q = 0) →
      ∀ M : SL(2, L), MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q = 0)
    (P : MvPolynomial (Fin 2) (Polynomial k)) (hP : P ≠ 0) :
    ∃ w : W, MvPolynomial.eval₂ (Polynomial.aeval (SL2.tr (ρ μ) ^ 2)).toRingHom
      ![SL2.tr (ρ w) ^ 2, SL2.tr (ρ (μ * w⁻¹)) ^ 2] P ≠ 0 := by
  have hreg4 : SL2.tr (ρ μ) ^ 2 ≠ 4 := fun h4 ↦ htr (h4 ▸ isAlgebraic_natCast 4)
  obtain ⟨z, hz, hreg⟩ := exists_unit_root_of_trace_sq_ne_four (ρ μ) hreg4
  obtain ⟨C, hC⟩ := exists_SL2_conj_diagonal_of_unit_root (ρ μ) z hz hreg
  let σ : W →* SL(2, L) := (MulAut.conj C).toMonoidHom.comp ρ
  have htrσ (g : W) : SL2.tr (σ g) = SL2.tr (ρ g) := SL2.tr_conj _ _
  have hsubst (A B G : Matrix (Fin 2) (Fin 2) L) (Q : MvPolynomial (Fin 2 × Fin 2) L) :
      MvPolynomial.eval (fun ij ↦ G ij.1 ij.2) (Matrix.mvPolynomialSubst A B Q) =
        MvPolynomial.eval (fun ij ↦ (A * G * B) ij.1 ij.2) Q := by
    simpa using aeval_mvPolynomialSubst A B G Q (S := L)
  have hdenseσ : ∀ Q : MvPolynomial (Fin 2 × Fin 2) L,
      (∀ w, MvPolynomial.eval (fun ij ↦ (σ w).val ij.1 ij.2) Q = 0) →
      ∀ M : SL(2, L), MvPolynomial.eval (fun ij ↦ M.val ij.1 ij.2) Q = 0 := by
    intro Q hQ M
    have hpull := hdense (Matrix.mvPolynomialSubst C.val C⁻¹.val Q) (fun w ↦ by
      rw [hsubst]
      exact hQ w) (C⁻¹ * M * C)
    have hconj : C.val * (C⁻¹ * M * C).val * C⁻¹.val = M.val :=
      congrArg Subtype.val (show C * (C⁻¹ * M * C) * C⁻¹ = M by group)
    rw [hsubst, hconj] at hpull
    exact hpull
  obtain ⟨w, hw⟩ := exists_word_on_cycleFace_open σ z.ne_zero hreg μ hC
    (by rwa [htrσ]) hdenseσ P hP
  exact ⟨w, by simpa only [htrσ] using hw⟩

/-- Cycle-face Zariski-open avoidance on any constituent `(i, j)` (`i ≠ 2 ∨ j = 0`) of a
`MatchedPinData K B` over any algebraically closed characteristic-zero extension `L` of `K`
(paper X, lines 1471–1473, 1579–1594).

Transcendence of `tr(ρ μ)²` over `ℚ` automatically implies regularity `tr(ρ μ)² ≠ 4`, so `ρ μ`
diagonalizes over `L` via `exists_SL2_conj_diagonal_of_unit_root`, and `pin.dense_constituent`
transfers to `L` via `sl2_zariski_dense_extendScalars`. -/
theorem exists_word_on_cycleFace_open_of_matchedPin {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] [IsAlgClosed L] [Algebra K L] {B : BarGroups}
    (pin : MatchedPinData K B) (i j : Fin 3) (hij : i ≠ 2 ∨ j = 0)
    (μ : B.piece i j) (htr : Transcendental ℚ (SL2.tr (pin.ρ i (B.incl i j μ)) ^ 2))
    (P : MvPolynomial (Fin 2) (Polynomial ℚ)) (hP : P ≠ 0) :
    let ρL := (SpecialLinearGroup.map (algebraMap K L)).comp ((pin.ρ i).comp (B.incl i j))
    ∃ w : B.piece i j, MvPolynomial.eval₂ (Polynomial.aeval (SL2.tr (ρL μ) ^ 2)).toRingHom
      ![SL2.tr (ρL w) ^ 2, SL2.tr (ρL (μ * w⁻¹)) ^ 2] P ≠ 0 := by
  let ρK : B.piece i j →* SL(2, K) := (pin.ρ i).comp (B.incl i j)
  let ρL : B.piece i j →* SL(2, L) := (SpecialLinearGroup.map (algebraMap K L)).comp ρK
  have htrL : Transcendental ℚ (SL2.tr (ρL μ) ^ 2) := by
    have hmap : SL2.tr (ρL μ) ^ 2 = algebraMap K L (SL2.tr (ρK μ) ^ 2) := by
      rw [map_pow]
      congr 1
      exact (AddMonoidHom.map_trace (algebraMap K L) (ρK μ).val).symm
    rw [hmap]
    exact (transcendental_algebraMap_iff (algebraMap K L).injective).mpr htr
  have hdenseL := sl2_zariski_dense_extendScalars (L := L) ρK (pin.dense_constituent i j hij)
  exact exists_word_on_cycleFace_open_of_dense ρL μ htrL hdenseL P hP

/-- Direct `K`-valued form of `exists_word_on_cycleFace_open_of_matchedPin` over the pin's own
field `K` (without assuming `[IsAlgClosed K]`), obtained by passing to `AlgebraicClosure K` and
pulling back along the injective algebra map `K → AlgebraicClosure K` (X l.1471–1473,
1579–1594). -/
theorem exists_word_on_cycleFace_open_of_matchedPin_self {K : Type} [Field K] [CharZero K]
    {B : BarGroups} (pin : MatchedPinData K B) (i j : Fin 3) (hij : i ≠ 2 ∨ j = 0)
    (μ : B.piece i j) (htr : Transcendental ℚ (SL2.tr (pin.ρ i (B.incl i j μ)) ^ 2))
    (P : MvPolynomial (Fin 2) (Polynomial ℚ)) (hP : P ≠ 0) :
    let ρK := (pin.ρ i).comp (B.incl i j)
    ∃ w : B.piece i j, MvPolynomial.eval₂ (Polynomial.aeval (SL2.tr (ρK μ) ^ 2)).toRingHom
      ![SL2.tr (ρK w) ^ 2, SL2.tr (ρK (μ * w⁻¹)) ^ 2] P ≠ 0 := by
  let L := AlgebraicClosure K
  have : CharZero L := Algebra.charZero_of_charZero K L
  let ρK := (pin.ρ i).comp (B.incl i j)
  let ρL := (SpecialLinearGroup.map (algebraMap K L)).comp ρK
  obtain ⟨w, hw⟩ := exists_word_on_cycleFace_open_of_matchedPin (L := L) pin i j hij μ htr P hP
  refine ⟨w, fun h0 ↦ hw ?_⟩
  have hmap (g : B.piece i j) : SL2.tr (ρL g) ^ 2 = algebraMap K L (SL2.tr (ρK g) ^ 2) := by
    rw [map_pow]
    congr 1
    exact (AddMonoidHom.map_trace (algebraMap K L) (ρK g).val).symm
  have haeval : (Polynomial.aeval (SL2.tr (ρL μ) ^ 2) (R := ℚ)).toRingHom =
      (algebraMap K L).comp (Polynomial.aeval (SL2.tr (ρK μ) ^ 2) (R := ℚ)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro q
      simp [IsScalarTower.algebraMap_apply ℚ K L]
    · simp [hmap μ]
  have heval : MvPolynomial.eval₂ (Polynomial.aeval (SL2.tr (ρL μ) ^ 2)).toRingHom
      ![SL2.tr (ρL w) ^ 2, SL2.tr (ρL (μ * w⁻¹)) ^ 2] P =
      algebraMap K L (MvPolynomial.eval₂ (Polynomial.aeval (SL2.tr (ρK μ) ^ 2)).toRingHom
        ![SL2.tr (ρK w) ^ 2, SL2.tr (ρK (μ * w⁻¹)) ^ 2] P) := by
    rw [MvPolynomial.hom_eval₂, ← haeval]
    congr 1
    funext idx
    fin_cases idx
    · exact hmap w
    · exact hmap (μ * w⁻¹)
  rw [heval, h0, map_zero]

/-- **Concrete rigid matched pin with cycle-face Zariski-open avoidance**
(paper X, Proposition 3.2(1)–(2) and lines 1471–1473, 1579–1594; blueprint I.24).

Combines `ConcreteMatchedPin.exists_concrete_rigid_matchedPin`, `ConcretePinExternalRigidity`,
and `exists_word_on_cycleFace_open_of_matchedPin`: there exist distinct primes `5 ≤ p₁ < p₂`,
an algebraically closed characteristic-zero field `K`, and a rigid matched pin
`pin : MatchedPinData K (satelliteBarGroups p₁ p₂ hp₁ hp₂)` such that for every algebraically
closed characteristic-zero extension `L` of `K`, every constituent `(i, j)` (`i ≠ 2 ∨ j = 0`),
every constituent element `μ` with transcendental squared trace over `ℚ`, and every nonzero
principal open polynomial `P : MvPolynomial (Fin 2) (Polynomial ℚ)`, there exists a constituent
word `w` at which `P` is nonzero on `(tr(ρ_L w)², tr(ρ_L (μ * w⁻¹))²)` (and likewise over `K`
itself). -/
theorem exists_concrete_rigid_pin_with_cycleFace_open :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K)
      (pin : MatchedPinData K (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂)),
      p₁.Prime ∧ p₂.Prime ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      pin.Rigid ∧ pin.AffineRigid ∧ pin.Realizable ∧
      (∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] [Algebra K L]
        (i j : Fin 3) (_ : i ≠ 2 ∨ j = 0)
        (μ : (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂).piece i j),
        Transcendental ℚ
          (SL2.tr (pin.ρ i ((KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂).incl i j μ)) ^ 2) →
        ∀ (P : MvPolynomial (Fin 2) (Polynomial ℚ)), P ≠ 0 →
          let ρL := (SpecialLinearGroup.map (algebraMap K L)).comp
            ((pin.ρ i).comp ((KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂).incl i j))
          ∃ w : (KnotBar.Satellite.satelliteBarGroups p₁ p₂ hp₁ hp₂).piece i j,
            MvPolynomial.eval₂ (Polynomial.aeval (SL2.tr (ρL μ) ^ 2)).toRingHom
              ![SL2.tr (ρL w) ^ 2, SL2.tr (ρL (μ * w⁻¹)) ^ 2] P ≠ 0) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, K, _, _, _, pin, hp₁_prime, hp₂_prime, hp₁5, hp12, hrigid⟩ :=
    exists_concrete_rigid_matchedPin
  exact ⟨p₁, p₂, hp₁, hp₂, K, inferInstance, inferInstance, inferInstance, pin,
    hp₁_prime, hp₂_prime, hp₁5, hp12,
    hrigid,
    satellitePin_affineRigid pin hrigid,
    satellitePin_realizable pin,
    fun L _ _ _ _ i j hij μ htr P hP ↦
      exists_word_on_cycleFace_open_of_matchedPin (L := L) pin i j hij μ htr P hP⟩

end CycleFaceZariskiOpen

end ExoticS4.Characters.Marking
