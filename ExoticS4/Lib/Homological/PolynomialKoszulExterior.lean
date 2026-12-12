/-
Cobar cohomology of `𝔾_a^n`, antisymmetrization projector `cobarAlt`, and cohomology injectivity
`cobarAntisymCohom_injective` (supporting Paper X Thm. 8.5(1), l.5454, l.6158–6159, and
`blueprint/notes-C-sec8-10.md` §B.6).
-/
module

public import ExoticS4.Lib.Homological.AdditiveCobarShuffle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Koszul Resolution, `Tor`/`Ext` Exterior Algebra, and `𝔾_a^n` Cobar Cohomology

Continuing `ExoticS4.Lib.Homological.AdditiveCobarShuffle` (and publicly re-exporting the entire
polynomial Koszul resolution, `Tor`/`Ext` exterior algebra, and `𝔾_a^n` cobar complex stack):
proves `cobarAntisymMap_cobarCup_deg1_coboundary`, `cobarAlt_comp_dCobar = 0`,
`cobarAlt_cobarAntisymMap`, and cohomology injectivity `cobarAntisymCohom_injective`.
-/

@[expose] public noncomputable section

namespace ExoticS4.PolynomialKoszulExterior

open scoped TensorProduct DirectSum

section CobarAntisym

variable {k : Type*} [CommRing k] {n : ℕ}

/-- Explicit coboundary witness in degree 2 relating the antisymmetrized wedge product and the
cobar cup product: `cobarAntisymMap 2 (a ∧ b) - 2 • (cobarAntisymMap 1 a ⌣ cobarAntisymMap 1 b)`
lies in `range (dCobar 1)`. -/
theorem cobarAntisymMap_cobarCup_deg1_coboundary (k : Type*) [CommRing k] (n : ℕ)
    (a b : ExtTerm k n 1) :
    cobarAntisymMap k n 2 (wedgeProd k n 1 1 a b) -
      (2 : ℤ) • cobarCup k n 1 1 (cobarAntisymMap k n 1 a) (cobarAntisymMap k n 1 b) ∈
      LinearMap.range (dCobar k n 1) := by
  let w : CobarTerm k n 1 :=
    ∑ i : Fin n, ∑ j : Fin n,
      (a ⟨{i}, Finset.card_singleton i⟩ * b ⟨{j}, Finset.card_singleton j⟩) •
        (MvPolynomial.X ((0 : Fin 1), i) * MvPolynomial.X ((0 : Fin 1), j))
  refine ⟨w, ?_⟩
  have hd_pair : ∀ i j : Fin n,
      dCobar k n 1 (MvPolynomial.X ((0 : Fin 1), i) * MvPolynomial.X ((0 : Fin 1), j)) =
        -(MvPolynomial.X ((0 : Fin 2), i) * MvPolynomial.X ((1 : Fin 2), j) +
          MvPolynomial.X ((0 : Fin 2), j) * MvPolynomial.X ((1 : Fin 2), i)) := by
    intro i j
    rw [dCobar_apply, Fin.sum_univ_three]
    have h0 : cobarFace k n 1 (0 : Fin 3) (MvPolynomial.X ((0 : Fin 1), i) *
        MvPolynomial.X ((0 : Fin 1), j)) =
        MvPolynomial.X ((1 : Fin 2), i) * MvPolynomial.X ((1 : Fin 2), j) := by
      simp [cobarFaceGen]
    have h1 : cobarFace k n 1 (1 : Fin 3) (MvPolynomial.X ((0 : Fin 1), i) *
        MvPolynomial.X ((0 : Fin 1), j)) =
        (MvPolynomial.X ((0 : Fin 2), i) + MvPolynomial.X ((1 : Fin 2), i)) *
          (MvPolynomial.X ((0 : Fin 2), j) + MvPolynomial.X ((1 : Fin 2), j)) := by
      simp [cobarFaceGen]
    have h2 : cobarFace k n 1 (2 : Fin 3) (MvPolynomial.X ((0 : Fin 1), i) *
        MvPolynomial.X ((0 : Fin 1), j)) =
        MvPolynomial.X ((0 : Fin 2), i) * MvPolynomial.X ((0 : Fin 2), j) := by
      simp [cobarFaceGen]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_one_smul,
      show (-1 : ℤ) ^ 2 = 1 by decide, h0, h1, h2]
    ring
  -- Express `cobarAntisymMap 1 v` explicitly as `∑ i, v {i} • X (0, i)`.
  have hdeg1 : ∀ v : ExtTerm k n 1,
      cobarAntisymMap k n 1 v =
        ∑ i : Fin n, v ⟨{i}, Finset.card_singleton i⟩ • MvPolynomial.X ((0 : Fin 1), i) := by
    intro v
    let e : Fin n ≃ FinSubset n 1 :=
      { toFun := fun i => ⟨{i}, Finset.card_singleton i⟩
        invFun := fun s => (Finset.card_eq_one.mp s.property).choose
        left_inv := fun i =>
          (Finset.singleton_injective
            (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec).symm
        right_inv := fun s =>
          Subtype.ext (Finset.card_eq_one.mp s.property).choose_spec.symm }
    unfold cobarAntisymMap
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    unfold cobarAntisymBasis cobarPermMonomial
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))]
    · simp only [Equiv.Perm.sign_one, Units.val_one, one_smul, Equiv.Perm.coe_one, id_eq,
        Fin.prod_univ_one]
      have h0 : ({i} : Finset (Fin n)).orderEmbOfFin (Finset.card_singleton i) 0 = i := by
        have hmem := Finset.orderEmbOfFin_mem ({i} : Finset (Fin n)) (Finset.card_singleton i) 0
        exact Finset.mem_singleton.mp hmem
      simp [e, h0]
    · intro σ _ hσ; exact absurd (Subsingleton.elim σ 1) hσ
    · intro h; exact absurd (Finset.mem_univ _) h
  change dCobar k n 1 w =
    cobarAntisymMap k n (1 + 1) (wedgeProd k n 1 1 a b) -
      (2 : ℤ) • cobarCup k n 1 1 (cobarAntisymMap k n 1 a) (cobarAntisymMap k n 1 b)
  rw [cobarAntisymMap_wedgeProd, hdeg1 a, hdeg1 b]
  simp only [w, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hd_pair,
    Finset.smul_sum, smul_neg, ← Finset.sum_sub_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hsh : cobarShuffle k n 1 1 (MvPolynomial.X ((0 : Fin 1), i))
      (MvPolynomial.X ((0 : Fin 1), j)) =
      MvPolynomial.X ((0 : Fin 2), i) * MvPolynomial.X ((1 : Fin 2), j) -
        MvPolynomial.X ((0 : Fin 2), j) * MvPolynomial.X ((1 : Fin 2), i) := by
    let _ : DecidablePred (IsShuffle 1 1) := Classical.decPred _
    change ∑ τ ∈ Finset.univ.filter (IsShuffle 1 1),
      (Equiv.Perm.sign τ : ℤ) • cobarPermAct k τ
        (cobarCup k n 1 1 (MvPolynomial.X ((0 : Fin 1), i))
          (MvPolynomial.X ((0 : Fin 1), j))) = _
    have hfilt : Finset.univ.filter (IsShuffle 1 1) = Finset.univ := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, IsShuffle]
      exact ⟨fun a b h => absurd h (by omega), fun a b h => absurd h (by omega)⟩
    rw [hfilt]
    have huniv2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
        {1, Equiv.swap (0 : Fin 2) 1} := by
      ext τ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : τ 0 = 0
      · left; refine Equiv.Perm.ext fun x => ?_; fin_cases x
        · exact h0
        · have hne : τ 1 ≠ 0 := fun h => by
            have := τ.injective (h.trans h0.symm); exact absurd this (by decide)
          have hlt := (τ 1).isLt
          have h1 : τ 1 = 1 := Fin.ext (by omega)
          exact h1
      · right; refine Equiv.Perm.ext fun x => ?_
        have h01 : τ 0 = 1 := Fin.ext (by have := (τ 0).isLt; omega)
        fin_cases x
        · simp [h01]
        · have h10 : τ 1 = 0 := by
            have hne : τ 1 ≠ 1 := fun h => by
              have := τ.injective (h.trans h01.symm); exact absurd this (by decide)
            exact Fin.ext (by have := (τ 1).isLt; omega)
          simp [h10]
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap (0 : Fin 2) 1 := by
      intro h; have := Equiv.Perm.congr_fun h 0; simp at this
    rw [huniv2, Finset.sum_pair hne, Equiv.Perm.sign_one, Equiv.Perm.sign_swap (by decide)]
    simp only [Units.val_one, one_smul, Units.val_neg, neg_one_smul, cobarPermAct, cobarCup,
      LinearMap.coe_mk, AddHom.coe_mk, map_mul, MvPolynomial.rename_X, Equiv.Perm.coe_one, id_eq,
      Fin.reduceNatAdd]
    have h00 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 2) := rfl
    rw [h00, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  have hcup : cobarCup k n 1 1 (MvPolynomial.X ((0 : Fin 1), i))
      (MvPolynomial.X ((0 : Fin 1), j)) =
      MvPolynomial.X ((0 : Fin 2), i) * MvPolynomial.X ((1 : Fin 2), j) := by
    simp [cobarCup]
  rw [hsh, hcup]
  rw [← mul_smul (b _), ← mul_smul (b _), mul_comm (b _) (a _), two_smul, ← smul_add,
    ← smul_sub, ← smul_neg]
  congr 1
  ring

/-- The antisymmetrization projector `Alt_p(F) = ∑_{σ ∈ S_p} sign(σ) • (σ · F)`
on `C^p(𝔾_a^n, k)`. -/
def cobarAlt (k : Type*) [CommRing k] (n p : ℕ) :
    CobarTerm k n p →ₗ[k] CobarTerm k n p :=
  ∑ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℤ) • (cobarPermAct k σ).toLinearMap

theorem cobarAlt_apply (p : ℕ) (F : CobarTerm k n p) :
    cobarAlt k n p F =
      ∑ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℤ) • cobarPermAct k σ F := by
  simp [cobarAlt]

/-- `cobarAlt` annihilates all cobar coboundaries integrally over any commutative ring `k`:
`Alt_{p+1} ∘ d^p = 0`. -/
theorem cobarAlt_comp_dCobar (k : Type*) [CommRing k] (n p : ℕ) :
    (cobarAlt k n (p + 1)).comp (dCobar k n p) = 0 := by
  refine LinearMap.ext fun F => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, dCobar_apply, map_sum, map_zsmul]
  -- Middle faces `1 ≤ m ≤ p` are symmetric under swapping slots `j` and `j + 1`, so `Alt` kills
  -- them.
  have hmid : ∀ j : Fin p,
      cobarAlt k n (p + 1) (cobarFace k n p j.succ.castSucc F) = 0 := by
    intro j
    rw [cobarAlt_apply]
    have hswap_fix : cobarPermAct k (Equiv.swap j.castSucc j.succ)
        (cobarFace k n p j.succ.castSucc F) = cobarFace k n p j.succ.castSucc F := by
      have hcomp : (cobarPermAct k (Equiv.swap j.castSucc j.succ)).comp
          (cobarFace k n p j.succ.castSucc) = cobarFace k n p j.succ.castSucc := by
        refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
        simp only [AlgHom.comp_apply, cobarFace_X, cobarFaceGen, cobarPermAct]
        by_cases h1 : j < r
        · have h1' : j.succ.castSucc.val ≤ r.val := by
            simp only [Fin.val_castSucc, Fin.val_succ]
            exact h1
          have hne1 : r.succ ≠ j.castSucc := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hne2 : r.succ ≠ j.succ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp only [h1', ↓reduceIte, MvPolynomial.rename_X,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · have h1' : ¬ (j.succ.castSucc.val ≤ r.val) := by
            simp only [Fin.val_castSucc, Fin.val_succ]
            have : r.val ≤ j.val := not_lt.mp h1
            omega
          by_cases h2 : j = r
          · subst h2
            have h2' : j.succ.castSucc.val = j.val + 1 := by simp
            have hnr : ¬ (j.val + 1 ≤ j.val) := by omega
            simp only [↓reduceIte, h2', hnr, map_add, MvPolynomial.rename_X,
              Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
          · have h2' : ¬ (j.succ.castSucc.val = r.val + 1) := by
              intro h; apply h2; exact Fin.ext (by simp at h; omega)
            have hne1 : r.castSucc ≠ j.castSucc := by
              intro h; apply h2; exact (Fin.castSucc_injective _ h).symm
            have hne2 : r.castSucc ≠ j.succ := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp only [h1', h2', ↓reduceIte, MvPolynomial.rename_X,
              Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact AlgHom.congr_fun hcomp F
    have hne : j.castSucc ≠ j.succ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hreidx : ∑ σ : Equiv.Perm (Fin (p + 1)),
        (Equiv.Perm.sign σ : ℤ) • cobarPermAct k σ (cobarFace k n p j.succ.castSucc F) =
        ∑ σ : Equiv.Perm (Fin (p + 1)),
          (Equiv.Perm.sign σ : ℤ) • cobarPermAct k σ⁻¹ (cobarFace k n p j.succ.castSucc F) := by
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin (p + 1)))) _ _ fun σ => ?_
      simp
    rw [hreidx]
    refine sum_perm_sign_eq_zero_of_swap_inv hne _ fun σ => ?_
    rw [mul_inv_rev, Equiv.swap_inv, cobarPermAct_mul, hswap_fix]
  -- Boundary faces `m = 0` and `m = Fin.last (p + 1)` are related by `finRotate (p + 1)`.
  have hrot : cobarPermAct k (finRotate (p + 1)) (cobarFace k n p (Fin.last (p + 1)) F) =
      cobarFace k n p 0 F := by
    have hcomp : (cobarPermAct k (finRotate (p + 1))).comp (cobarFace k n p (Fin.last (p + 1))) =
        cobarFace k n p 0 := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      have h1 : ¬ ((Fin.last (p + 1)).val ≤ r.val) := by simp
      have h2 : ¬ ((Fin.last (p + 1)).val = r.val + 1) := by simp; omega
      have h0 : (0 : Fin (p + 2)).val ≤ r.val := Nat.zero_le _
      simp only [AlgHom.comp_apply, cobarFace_X, cobarFaceGen, h1, h2, h0, ↓reduceIte,
        cobarPermAct, MvPolynomial.rename_X]
      congr 1
      refine Prod.ext ?_ rfl
      rw [← Fin.cycleRange_last, Fin.cycleRange_of_lt (Fin.castSucc_lt_last r)]
      apply Fin.ext
      simp
    exact AlgHom.congr_fun hcomp F
  have halt_rot : cobarAlt k n (p + 1) (cobarFace k n p 0 F) =
      ((-1 : ℤ) ^ p) • cobarAlt k n (p + 1) (cobarFace k n p (Fin.last (p + 1)) F) := by
    rw [← hrot, cobarAlt_apply, cobarAlt_apply, Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight (finRotate (p + 1))) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, cobarPermAct_mul, smul_smul, map_mul, sign_finRotate,
      Nat.add_sub_cancel, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    have hcoeff : (-1 : ℤ) ^ p * ((Equiv.Perm.sign σ : ℤ) * (-1 : ℤ) ^ p) =
        (Equiv.Perm.sign σ : ℤ) := by
      rw [mul_comm ((-1 : ℤ) ^ p), mul_assoc, ← pow_add, ← two_mul, pow_mul,
        show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, mul_one]
    rw [hcoeff]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, pow_zero, one_smul,
    Fin.castSucc_zero]
  simp_rw [hmid, smul_zero, Finset.sum_const_zero, add_zero, halt_rot, ← add_smul]
  rw [pow_succ, mul_neg_one, add_neg_cancel, zero_smul]

/-- `cobarAlt` acts on the image of `cobarAntisymMap` as scalar multiplication by `p!`. -/
theorem cobarAlt_cobarAntisymMap (k : Type*) [CommRing k] (n p : ℕ) (v : ExtTerm k n p) :
    cobarAlt k n p (cobarAntisymMap k n p v) = (p.factorial : ℕ) • cobarAntisymMap k n p v := by
  have hbasis : ∀ s : FinSubset n p,
      cobarAlt k n p (cobarAntisymBasis k s) = (p.factorial : ℕ) • cobarAntisymBasis k s := by
    intro s
    rw [cobarAlt_apply]
    have hact : ∀ σ : Equiv.Perm (Fin p),
        cobarPermAct k σ (cobarAntisymBasis k s) =
          (Equiv.Perm.sign σ : ℤ) • cobarAntisymBasis k s := by
      intro σ
      unfold cobarAntisymBasis
      rw [map_sum, Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun τ => ?_
      simp only [Equiv.coe_mulRight, map_zsmul, cobarPermAct_cobarPermMonomial, smul_smul,
        map_mul, map_inv, Units.val_mul, Int.units_inv_eq_self]
      have hsq : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hcoeff : (Equiv.Perm.sign σ : ℤ) *
          ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ)) = (Equiv.Perm.sign τ : ℤ) := by
        rw [mul_comm (Equiv.Perm.sign σ : ℤ), mul_assoc, hsq, mul_one]
      rw [hcoeff]
      rfl
    simp_rw [hact, smul_smul]
    have hsq : ∀ σ : Equiv.Perm (Fin p), (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 :=
      fun σ => by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp_rw [hsq, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
  unfold cobarAntisymMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hbasis, Finset.smul_sum,
    smul_comm (p.factorial : ℕ)]

/-- Cobar cocycles `Z^p(𝔾_a^n, k) = ker(d^p)`. -/
def cobarCocycles (k : Type*) [CommRing k] (n p : ℕ) : Submodule k (CobarTerm k n p) :=
  LinearMap.ker (dCobar k n p)

/-- Cobar coboundaries `B^p(𝔾_a^n, k) ⊆ Z^p(𝔾_a^n, k)`. -/
def cobarCoboundaries (k : Type*) [CommRing k] (n : ℕ) :
    (p : ℕ) → Submodule k (cobarCocycles k n p)
  | 0 => ⊥
  | p + 1 => (LinearMap.range (dCobar k n p)).comap (cobarCocycles k n (p + 1)).subtype

/-- Rational/algebraic cobar cohomology `H^p(𝔾_a^n, k) = Z^p / B^p`. -/
def CobarCohom (k : Type*) [CommRing k] (n p : ℕ) :=
  cobarCocycles k n p ⧸ cobarCoboundaries k n p

instance : AddCommGroup (CobarCohom k n p) :=
  inferInstanceAs (AddCommGroup (cobarCocycles k n p ⧸ cobarCoboundaries k n p))

instance : Module k (CobarCohom k n p) :=
  inferInstanceAs (Module k (cobarCocycles k n p ⧸ cobarCoboundaries k n p))

/-- The induced cohomology map `Λ^p(k^n) →ₗ[k] H^p(𝔾_a^n, k)` from antisymmetrization. -/
def cobarAntisymCohom (k : Type*) [CommRing k] (n p : ℕ) :
    ExtTerm k n p →ₗ[k] CobarCohom k n p :=
  (cobarCoboundaries k n p).mkQ.comp
    ((cobarAntisymMap k n p).codRestrict (cobarCocycles k n p) fun v => by
      rw [cobarCocycles, LinearMap.mem_ker]
      exact LinearMap.congr_fun (dCobar_comp_cobarAntisymMap k n p) v)

/-- **Injectivity of antisymmetrization in cobar cohomology** (Paper X Thm 8.5(1)):
whenever `p!` is regular (not a zero-divisor) in `k` (in particular over any `ℚ`-algebra or
characteristic-zero domain), `cobarAntisymCohom : Λ^p(k^n) →ₗ[k] H^p(𝔾_a^n, k)` is injective. -/
theorem cobarAntisymCohom_injective (k : Type*) [CommRing k] (n p : ℕ)
    (hreg : IsRegular (p.factorial : k)) :
    Function.Injective (cobarAntisymCohom k n p) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  cases p with
  | zero =>
    have hmem : (⟨cobarAntisymMap k n 0 v, by
        rw [cobarCocycles, LinearMap.mem_ker]
        exact LinearMap.congr_fun (dCobar_comp_cobarAntisymMap k n 0) v⟩ :
        cobarCocycles k n 0) ∈ cobarCoboundaries k n 0 :=
      (Submodule.Quotient.mk_eq_zero (cobarCoboundaries k n 0)).mp hv
    rw [cobarCoboundaries, Submodule.mem_bot, Subtype.ext_iff] at hmem
    exact cobarAntisymMap_injective k n 0 (by simpa using hmem)
  | succ p =>
    have hmem : (⟨cobarAntisymMap k n (p + 1) v, by
        rw [cobarCocycles, LinearMap.mem_ker]
        exact LinearMap.congr_fun (dCobar_comp_cobarAntisymMap k n (p + 1)) v⟩ :
        cobarCocycles k n (p + 1)) ∈ cobarCoboundaries k n (p + 1) :=
      (Submodule.Quotient.mk_eq_zero (cobarCoboundaries k n (p + 1))).mp hv
    rw [cobarCoboundaries, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hmem
    rcases hmem with ⟨F, hF⟩
    change dCobar k n p F = cobarAntisymMap k n (p + 1) v at hF
    have halt : cobarAlt k n (p + 1) (cobarAntisymMap k n (p + 1) v) = 0 := by
      rw [← hF]
      exact LinearMap.congr_fun (cobarAlt_comp_dCobar k n p) F
    rw [cobarAlt_cobarAntisymMap] at halt
    have hleft := congrArg (cobarAntisymLeftInv k n (p + 1)) halt
    have hinv : cobarAntisymLeftInv k n (p + 1) (cobarAntisymMap k n (p + 1) v) = v :=
      LinearMap.congr_fun (cobarAntisymLeftInv_comp k n (p + 1)) v
    rw [map_nsmul, map_zero, hinv] at hleft
    funext s
    have hs : ((p + 1).factorial : k) * v s = 0 := by
      have := congrFun hleft s
      simpa [nsmul_eq_mul] using this
    exact hreg.left (by simpa using hs)

end CobarAntisym

end ExoticS4.PolynomialKoszulExterior
