/-
Algebraic cobar complex of `𝔾_a^n`, face maps, `dCobar_sq = 0`, cup and shuffle products,
and integral injectivity of the antisymmetrization map `cobarAntisymMap`.
-/
module

public import ExoticS4.Lib.Homological.PolynomialKoszulExtAlgebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Cobar Complex of `𝔾_a^n` and Antisymmetrization Map

Continuing `ExoticS4.Lib.Homological.PolynomialKoszulExtAlgebra`: defines `CobarTerm`,
`cobarFace`, `dCobar`, `cobarCup`, `cobarShuffle`, and `cobarAntisymMap`, proving
`dCobar_sq`, `cobarCup_leibniz`, `dCobar_comp_cobarAntisymMap`, and `cobarAntisymMap_injective`.
-/

@[expose] public noncomputable section

namespace ExoticS4.PolynomialKoszulExterior

open scoped TensorProduct DirectSum

/-! ### Section 4: Cobar Complex of `𝔾_a^n` and Antisymmetrization Map -/

section CobarAntisym

variable {k : Type*} [CommRing k] {n : ℕ}

/-- Degree-`p` cochains of the algebraic cobar complex of `𝔾_a^n`:
`C^p(𝔾_a^n, k) = O((𝔾_a^n)^p) = MvPolynomial (Fin p × Fin n) k`.
The variable `X (r, i)` represents `1 ⊗ ... ⊗ x_i ⊗ ... ⊗ 1` in the `r`-th tensor factor. -/
abbrev CobarTerm (k : Type*) [CommRing k] (n p : ℕ) :=
  MvPolynomial (Fin p × Fin n) k

/-- Generator image for the `m`-th cosimplicial face map `δ_m : C^p(𝔾_a^n) →ₐ[k] C^{p+1}(𝔾_a^n)`.
* `m = 0` inserts `1` on the left (`r ↦ r + 1`),
* `1 ≤ m ≤ p` applies the additive comultiplication `Δ(x_i) = x_i ⊗ 1 + 1 ⊗ x_i` at slot `m - 1`,
* `m = p + 1` inserts `1` on the right (`r ↦ r`). -/
def cobarFaceGen (k : Type*) [CommRing k] {n : ℕ} (p : ℕ) (m : Fin (p + 2)) :
    Fin p × Fin n → CobarTerm k n (p + 1) :=
  fun x =>
    if m.val ≤ x.fst.val then MvPolynomial.X (x.fst.succ, x.snd)
    else if m.val = x.fst.val + 1 then
      MvPolynomial.X (x.fst.castSucc, x.snd) + MvPolynomial.X (x.fst.succ, x.snd)
    else MvPolynomial.X (x.fst.castSucc, x.snd)

/-- The `m`-th cosimplicial face map `δ_m : C^p(𝔾_a^n, k) →ₐ[k] C^{p+1}(𝔾_a^n, k)`. -/
def cobarFace (k : Type*) [CommRing k] (n p : ℕ) (m : Fin (p + 2)) :
    CobarTerm k n p →ₐ[k] CobarTerm k n (p + 1) :=
  MvPolynomial.aeval (cobarFaceGen k p m)

@[simp]
theorem cobarFace_X (p : ℕ) (m : Fin (p + 2)) (r : Fin p) (i : Fin n) :
    cobarFace k n p m (MvPolynomial.X (r, i)) = cobarFaceGen k p m (r, i) :=
  MvPolynomial.aeval_X _ _

/-- Cosimplicial identity for the cobar face maps of `𝔾_a^n`:
for `a ≤ b`, `δ_{b+1} ∘ δ_a = δ_a ∘ δ_b`. -/
theorem cobarFace_comp (k : Type*) [CommRing k] (n p : ℕ) {a b : Fin (p + 2)} (hab : a ≤ b) :
    (cobarFace k n (p + 1) b.succ).comp (cobarFace k n p a) =
      (cobarFace k n (p + 1) a.castSucc).comp (cobarFace k n p b) := by
  refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
  have hab' : a.val ≤ b.val := hab
  simp only [AlgHom.comp_apply, cobarFace_X, cobarFaceGen]
  by_cases ha1 : a.val ≤ r.val
  · have ha_lt : a.castSucc.val ≤ r.succ.val := by simp; omega
    by_cases hb1 : b.val ≤ r.val
    · have hb_le : b.succ.val ≤ r.succ.val := by simp; omega
      simp only [ha1, hb1, ↓reduceIte, cobarFace_X, cobarFaceGen, hb_le, ha_lt]
    · by_cases hb2 : b.val = r.val + 1
      · have hb_not : ¬ (b.succ.val ≤ r.succ.val) := by simp; omega
        have hb_eq : b.succ.val = r.succ.val + 1 := by simp; omega
        have ha_cast : a.castSucc.val ≤ r.castSucc.val := by simp; omega
        simp only [ha1, hb1, ↓reduceIte]
        simp only [hb2, ↓reduceIte, map_add, cobarFace_X, cobarFaceGen]
        simp only [hb_not, ha_cast, ha_lt, ↓reduceIte]
        simp only [hb_eq, ↓reduceIte]
        have heq1 : r.castSucc.succ = r.succ.castSucc := by ext; simp
        rw [heq1]
      · have hb_not : ¬ (b.succ.val ≤ r.succ.val) := by simp; omega
        have hb_neq : ¬ (b.succ.val = r.succ.val + 1) := by simp; omega
        have ha_cast : a.castSucc.val ≤ r.castSucc.val := by simp; omega
        simp only [ha1, hb1, hb2, ↓reduceIte, cobarFace_X, cobarFaceGen, hb_not, hb_neq, ha_cast]
        have heq1 : r.castSucc.succ = r.succ.castSucc := by ext; simp
        rw [heq1]
  · by_cases ha2 : a.val = r.val + 1
    · have hb_not1 : ¬ (b.val ≤ r.val) := by omega
      by_cases hb2 : b.val = r.val + 1
      · have h1 : ¬ (b.succ.val ≤ r.castSucc.val) := by simp; omega
        have h2 : ¬ (b.succ.val = r.castSucc.val + 1) := by simp; omega
        have h3 : ¬ (b.succ.val ≤ r.succ.val) := by simp; omega
        have h4 : b.succ.val = r.succ.val + 1 := by simp; omega
        have h5 : ¬ (a.castSucc.val ≤ r.castSucc.val) := by simp; omega
        have h6 : a.castSucc.val = r.castSucc.val + 1 := by simp; omega
        have h7 : a.castSucc.val ≤ r.succ.val := by simp; omega
        simp only [ha1, hb_not1, ↓reduceIte]
        simp only [ha2, hb2, ↓reduceIte, map_add, cobarFace_X, cobarFaceGen]
        simp only [h1, h2, h3, h5, h7, ↓reduceIte]
        simp only [h4, h6, ↓reduceIte]
        have heq1 : r.castSucc.succ = r.succ.castSucc := by ext; simp
        rw [heq1]
        ring
      · have h1 : ¬ (b.succ.val ≤ r.castSucc.val) := by simp; omega
        have h2 : ¬ (b.succ.val = r.castSucc.val + 1) := by simp; omega
        have h3 : ¬ (b.succ.val ≤ r.succ.val) := by simp; omega
        have h4 : ¬ (b.succ.val = r.succ.val + 1) := by simp; omega
        have h5 : ¬ (a.castSucc.val ≤ r.castSucc.val) := by simp; omega
        have h6 : a.castSucc.val = r.castSucc.val + 1 := by simp; omega
        simp only [ha1, hb_not1, ↓reduceIte]
        simp only [ha2, hb2, ↓reduceIte, map_add, cobarFace_X, cobarFaceGen]
        simp only [h1, h3, h5, ↓reduceIte]
        simp only [h2, h4, h6, ↓reduceIte]
        have heq1 : r.castSucc.succ = r.succ.castSucc := by ext; simp
        rw [heq1]
    · have hb_not1 : ¬ (b.val ≤ r.val) := by omega
      have hb_not2 : ¬ (b.val = r.val + 1) := by omega
      have h1 : ¬ (b.succ.val ≤ r.castSucc.val) := by simp; omega
      have h2 : ¬ (b.succ.val = r.castSucc.val + 1) := by simp; omega
      have h3 : ¬ (a.castSucc.val ≤ r.castSucc.val) := by simp; omega
      have h4 : ¬ (a.castSucc.val = r.castSucc.val + 1) := by simp; omega
      simp only [ha1, ha2, hb_not1, hb_not2, ↓reduceIte, cobarFace_X]
      simp only [cobarFaceGen, h1, h2, h3, h4, ↓reduceIte]

/-- The algebraic cobar differential `d^p : C^p(𝔾_a^n, k) →ₗ[k] C^{p+1}(𝔾_a^n, k)`. -/
def dCobar (k : Type*) [CommRing k] (n p : ℕ) :
    CobarTerm k n p →ₗ[k] CobarTerm k n (p + 1) :=
  ∑ m : Fin (p + 2), ((-1 : ℤ) ^ m.val) • (cobarFace k n p m).toLinearMap

theorem dCobar_apply (p : ℕ) (f : CobarTerm k n p) :
    dCobar k n p f = ∑ m : Fin (p + 2), ((-1 : ℤ) ^ m.val) • cobarFace k n p m f := by
  simp [dCobar]

/-- The cobar differential squares to zero: `d^{p+1} ∘ d^p = 0` over any commutative ring `k`. -/
theorem dCobar_sq (k : Type*) [CommRing k] (n p : ℕ) :
    (dCobar k n (p + 1)).comp (dCobar k n p) = 0 := by
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, dCobar_apply, map_sum, map_zsmul,
    Finset.smul_sum, smul_smul, ← pow_add]
  rw [Finset.sum_comm]
  have hprod : ∑ m : Fin (p + 3), ∑ a : Fin (p + 2),
      ((-1 : ℤ) ^ (a.val + m.val)) •
        cobarFace k n (p + 1) m (cobarFace k n p a f) =
      ∑ q : Fin (p + 3) × Fin (p + 2),
        ((-1 : ℤ) ^ (q.fst.val + q.snd.val)) •
          cobarFace k n (p + 1) q.fst (cobarFace k n p q.snd f) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => ?_
    rw [add_comm a.val m.val]
  rw [hprod]
  let U : Finset (Fin (p + 3) × Fin (p + 2)) :=
    Finset.univ.filter fun q => q.snd.val < q.fst.val
  let L : Finset (Fin (p + 3) × Fin (p + 2)) :=
    Finset.univ.filter fun q => q.fst.val ≤ q.snd.val
  let P : Finset (Fin (p + 2) × Fin (p + 2)) :=
    Finset.univ.filter fun q => q.fst ≤ q.snd
  have hdisj : Disjoint U L := by
    rw [Finset.disjoint_filter]
    intro q _ h1 h2; omega
  have huniv : (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2))) = U ∪ L := by
    ext q
    simp only [U, L, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hU : ∑ q ∈ U, ((-1 : ℤ) ^ (q.fst.val + q.snd.val)) •
      cobarFace k n (p + 1) q.fst (cobarFace k n p q.snd f) =
      ∑ q ∈ P, ((-1 : ℤ) ^ (q.snd.succ.val + q.fst.val)) •
        cobarFace k n (p + 1) q.snd.succ (cobarFace k n p q.fst f) := by
    symm
    refine Finset.sum_bij (fun q _ => (q.snd.succ, q.fst)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [P, U, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ] at hq ⊢
      exact Nat.lt_succ_of_le hq
    · intro q₁ _ q₂ _ h
      have h1 : q₁.snd = q₂.snd := Fin.succ_injective _ (congrArg Prod.fst h)
      have h2 : q₁.fst = q₂.fst := congrArg Prod.snd h
      exact Prod.ext h2 h1
    · intro q hq
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hpos : q.fst ≠ 0 := by
        intro h0; rw [h0] at hq; simp at hq
      refine ⟨(q.snd, q.fst.pred hpos), ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val,
          Fin.val_pred]
        omega
      · exact Prod.ext (Fin.succ_pred q.fst hpos) rfl
    · intro _ _; rfl
  have hL : ∑ q ∈ L, ((-1 : ℤ) ^ (q.fst.val + q.snd.val)) •
      cobarFace k n (p + 1) q.fst (cobarFace k n p q.snd f) =
      ∑ q ∈ P, ((-1 : ℤ) ^ (q.fst.castSucc.val + q.snd.val)) •
        cobarFace k n (p + 1) q.fst.castSucc (cobarFace k n p q.snd f) := by
    symm
    refine Finset.sum_bij (fun q _ => (q.fst.castSucc, q.snd)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [P, L, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hq ⊢
      exact hq
    · intro q₁ _ q₂ _ h
      have h1 : q₁.fst = q₂.fst :=
        Fin.castSucc_injective _ (congrArg (fun q : Fin (p + 3) × Fin (p + 2) => q.fst) h)
      have h2 : q₁.snd = q₂.snd := congrArg (fun q : Fin (p + 3) × Fin (p + 2) => q.snd) h
      exact Prod.ext h1 h2
    · intro q hq
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      have hlt : q.fst.val < p + 2 := lt_of_le_of_lt hq q.snd.isLt
      refine ⟨(⟨q.fst.val, hlt⟩, q.snd), ?_, ?_⟩
      · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
        exact hq
      · exact Prod.ext (Fin.ext rfl) rfl
    · intro _ _; rfl
  rw [huniv, Finset.sum_union hdisj, hU, hL, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun q hq => ?_
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hq
  have hcomp := AlgHom.congr_fun (cobarFace_comp k n p hq) f
  simp only [AlgHom.comp_apply] at hcomp
  rw [hcomp, ← add_smul, Fin.val_succ, Fin.val_castSucc]
  have hsign : (-1 : ℤ) ^ (q.snd.val + 1 + q.fst.val) +
      (-1 : ℤ) ^ (q.fst.val + q.snd.val) = 0 := by
    rw [show q.snd.val + 1 + q.fst.val = (q.fst.val + q.snd.val) + 1 by omega, pow_succ,
      mul_neg_one, neg_add_cancel]
  rw [hsign, zero_smul]

/-- Reindexing `CobarTerm k n a →ₐ[k] CobarTerm k n b` along an equality `a = b`. -/
def cobarCast {a b : ℕ} (h : a = b) : CobarTerm k n a →ₐ[k] CobarTerm k n b :=
  MvPolynomial.rename fun x => (Fin.cast h x.fst, x.snd)

/-- The cup product `⌣ : C^p(𝔾_a^n, k) →ₗ[k] C^q(𝔾_a^n, k) →ₗ[k] C^{p+q}(𝔾_a^n, k)`,
given by tensor concatenation of cochains. -/
def cobarCup (k : Type*) [CommRing k] (n p q : ℕ) :
    CobarTerm k n p →ₗ[k] CobarTerm k n q →ₗ[k] CobarTerm k n (p + q) where
  toFun f :=
    { toFun := fun g =>
        MvPolynomial.rename (fun x : Fin p × Fin n => (Fin.castAdd q x.fst, x.snd)) f *
          MvPolynomial.rename (fun x : Fin q × Fin n => (Fin.natAdd p x.fst, x.snd)) g
      map_add' := fun g₁ g₂ => by simp [map_add, mul_add]
      map_smul' := fun r g => by simp [map_smul] }
  map_add' f₁ f₂ := by
    refine LinearMap.ext fun g => ?_
    simp [map_add, add_mul]
  map_smul' r f := by
    refine LinearMap.ext fun g => ?_
    simp [map_smul]

private theorem cobarFace_cobarCup_left {p q : ℕ} (a : Fin (p + 1))
    (f : CobarTerm k n p) (g : CobarTerm k n q) :
    cobarFace k n (p + q) ⟨a.val, by omega⟩ (cobarCup k n p q f g) =
      cobarCast (Nat.add_right_comm p 1 q)
        (cobarCup k n (p + 1) q (cobarFace k n p a.castSucc f) g) := by
  simp only [cobarCup, cobarCast, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
  congr 1
  · have h : (cobarFace k n (p + q) ⟨a.val, by omega⟩).comp
        (MvPolynomial.rename (fun x : Fin p × Fin n => (Fin.castAdd q x.fst, x.snd))) =
        ((MvPolynomial.rename (fun x : Fin (p + 1 + q) × Fin n =>
          (Fin.cast (Nat.add_right_comm p 1 q) x.fst, x.snd))).comp
          (MvPolynomial.rename (fun x : Fin (p + 1) × Fin n =>
            (Fin.castAdd q x.fst, x.snd)))).comp (cobarFace k n p a.castSucc) := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, cobarFace_X, cobarFaceGen,
        Fin.val_castAdd, Fin.val_castSucc]
      by_cases h1 : a.val ≤ r.val
      · simp only [h1, ↓reduceIte, MvPolynomial.rename_X]
        congr 1
      · by_cases h2 : a.val = r.val + 1
        · simp only [h1, ↓reduceIte]
          simp only [h2, ↓reduceIte, map_add, MvPolynomial.rename_X]
          congr 1
        · simp only [h1, h2, ↓reduceIte, MvPolynomial.rename_X]
          congr 1
    exact AlgHom.congr_fun h f
  · have h : (cobarFace k n (p + q) ⟨a.val, by omega⟩).comp
        (MvPolynomial.rename (fun x : Fin q × Fin n => (Fin.natAdd p x.fst, x.snd))) =
        (MvPolynomial.rename (fun x : Fin (p + 1 + q) × Fin n =>
          (Fin.cast (Nat.add_right_comm p 1 q) x.fst, x.snd))).comp
          (MvPolynomial.rename (fun x : Fin q × Fin n => (Fin.natAdd (p + 1) x.fst, x.snd))) := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      have hle : a.val ≤ (Fin.natAdd p r).val := by simp; omega
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, cobarFace_X, cobarFaceGen, hle,
        ↓reduceIte]
      congr 1; exact Prod.ext (Fin.ext (by simp; omega)) rfl
    exact AlgHom.congr_fun h g

private theorem cobarFace_cobarCup_right {p q : ℕ} (b : Fin (q + 1))
    (f : CobarTerm k n p) (g : CobarTerm k n q) :
    cobarFace k n (p + q) ⟨p + 1 + b.val, by omega⟩ (cobarCup k n p q f g) =
      cobarCup k n p (q + 1) f (cobarFace k n q b.succ g) := by
  simp only [cobarCup, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
  congr 1
  · have h : (cobarFace k n (p + q) ⟨p + 1 + b.val, by omega⟩).comp
        (MvPolynomial.rename (fun x : Fin p × Fin n => (Fin.castAdd q x.fst, x.snd))) =
        MvPolynomial.rename (fun x : Fin p × Fin n => (Fin.castAdd (q + 1) x.fst, x.snd)) := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      have h1 : ¬ (p + 1 + b.val ≤ (Fin.castAdd q r).val) := by simp; omega
      have h2 : ¬ (p + 1 + b.val = (Fin.castAdd q r).val + 1) := by simp; omega
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, cobarFace_X, cobarFaceGen, h1, h2,
        ↓reduceIte]
      congr 1
    exact AlgHom.congr_fun h f
  · have h : (cobarFace k n (p + q) ⟨p + 1 + b.val, by omega⟩).comp
        (MvPolynomial.rename (fun x : Fin q × Fin n => (Fin.natAdd p x.fst, x.snd))) =
        (MvPolynomial.rename (fun x : Fin (q + 1) × Fin n =>
          (Fin.natAdd p x.fst, x.snd))).comp (cobarFace k n q b.succ) := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      simp only [AlgHom.comp_apply, MvPolynomial.rename_X, cobarFace_X, cobarFaceGen,
        Fin.val_natAdd, Fin.val_succ]
      by_cases h1 : b.val + 1 ≤ r.val
      · have h1' : p + 1 + b.val ≤ p + r.val := by omega
        simp only [h1, h1', ↓reduceIte, MvPolynomial.rename_X]
        congr 1
      · have h1' : ¬ (p + 1 + b.val ≤ p + r.val) := by omega
        by_cases h2 : b.val + 1 = r.val + 1
        · have h2' : p + 1 + b.val = p + r.val + 1 := by omega
          simp only [h1, h1', ↓reduceIte]
          simp only [h2, h2', ↓reduceIte, map_add, MvPolynomial.rename_X]
          congr 1
        · have h2' : ¬ (p + 1 + b.val = p + r.val + 1) := by omega
          simp only [h1, h1', h2, h2', ↓reduceIte, MvPolynomial.rename_X]
          congr 1
    exact AlgHom.congr_fun h g

private theorem cobarCup_face_last_eq_zero {p q : ℕ}
    (f : CobarTerm k n p) (g : CobarTerm k n q) :
    cobarCast (Nat.add_right_comm p 1 q)
        (cobarCup k n (p + 1) q (cobarFace k n p (Fin.last (p + 1)) f) g) =
      cobarCup k n p (q + 1) f (cobarFace k n q 0 g) := by
  simp only [cobarCup, cobarCast, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
  congr 1
  · have h : ((MvPolynomial.rename (fun x : Fin (p + 1 + q) × Fin n =>
        (Fin.cast (Nat.add_right_comm p 1 q) x.fst, x.snd))).comp
        (MvPolynomial.rename (fun x : Fin (p + 1) × Fin n =>
          (Fin.castAdd q x.fst, x.snd)))).comp (cobarFace k n p (Fin.last (p + 1))) =
        MvPolynomial.rename (fun x : Fin p × Fin n => (Fin.castAdd (q + 1) x.fst, x.snd)) := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      have h1 : ¬ ((Fin.last (p + 1)).val ≤ r.val) := by simp
      have h2 : ¬ ((Fin.last (p + 1)).val = r.val + 1) := by simp; omega
      simp only [AlgHom.comp_apply, cobarFace_X, cobarFaceGen, h1, h2, ↓reduceIte,
        MvPolynomial.rename_X]
      congr 1
    exact AlgHom.congr_fun h f
  · have h : (MvPolynomial.rename (fun x : Fin (p + 1 + q) × Fin n =>
        (Fin.cast (Nat.add_right_comm p 1 q) x.fst, x.snd))).comp
        (MvPolynomial.rename (fun x : Fin q × Fin n => (Fin.natAdd (p + 1) x.fst, x.snd))) =
        (MvPolynomial.rename (fun x : Fin (q + 1) × Fin n =>
          (Fin.natAdd p x.fst, x.snd))).comp (cobarFace k n q 0) := by
      refine MvPolynomial.algHom_ext fun ⟨r, i⟩ => ?_
      have h1 : (0 : Fin (q + 2)).val ≤ r.val := Nat.zero_le _
      simp only [AlgHom.comp_apply, cobarFace_X, cobarFaceGen, h1, ↓reduceIte,
        MvPolynomial.rename_X]
      congr 1; exact Prod.ext (Fin.ext (by simp; omega)) rfl
    exact AlgHom.congr_fun h g

/-- Graded Leibniz rule for the cobar differential and cup product:
`d^{p+q}(f ⌣ g) = (d^p f) ⌣ g + (-1)^p (f ⌣ d^q g)`. -/
theorem cobarCup_leibniz (k : Type*) [CommRing k] (n p q : ℕ)
    (f : CobarTerm k n p) (g : CobarTerm k n q) :
    dCobar k n (p + q) (cobarCup k n p q f g) =
      cobarCast (Nat.add_right_comm p 1 q) (cobarCup k n (p + 1) q (dCobar k n p f) g) +
        ((-1 : ℤ) ^ p) • cobarCup k n p (q + 1) f (dCobar k n q g) := by
  rw [dCobar_apply, dCobar_apply, dCobar_apply]
  simp only [map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply, Finset.smul_sum,
    smul_smul, ← pow_add]
  let L : Finset (Fin (p + q + 2)) := Finset.univ.filter fun m => m.val ≤ p
  let R : Finset (Fin (p + q + 2)) := Finset.univ.filter fun m => p < m.val
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_filter]; intro m _ h1 h2; omega
  have huniv : (Finset.univ : Finset (Fin (p + q + 2))) = L ∪ R := by
    ext m
    simp only [L, R, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  rw [huniv, Finset.sum_union hdisj]
  have hL : ∑ m ∈ L, ((-1 : ℤ) ^ m.val) • cobarFace k n (p + q) m (cobarCup k n p q f g) =
      ∑ a : Fin (p + 1), ((-1 : ℤ) ^ a.val) •
        cobarCast (Nat.add_right_comm p 1 q)
          (cobarCup k n (p + 1) q (cobarFace k n p a.castSucc f) g) := by
    symm
    refine Finset.sum_bij (fun a _ => ⟨a.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro a _; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro a₁ _ a₂ _ h; exact Fin.ext (congrArg (fun x : Fin (p + q + 2) => x.val) h)
    · intro m hm
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact ⟨⟨m.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro a _; rw [cobarFace_cobarCup_left a f g]
  have hR : ∑ m ∈ R, ((-1 : ℤ) ^ m.val) • cobarFace k n (p + q) m (cobarCup k n p q f g) =
      ∑ b : Fin (q + 1), ((-1 : ℤ) ^ (p + (b.val + 1))) •
        cobarCup k n p (q + 1) f (cobarFace k n q b.succ g) := by
    symm
    refine Finset.sum_bij (fun b _ => ⟨p + 1 + b.val, by omega⟩) ?_ ?_ ?_ ?_
    · intro b _; simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · intro b₁ _ b₂ _ h
      exact Fin.ext (by
        have := congrArg (fun x : Fin (p + q + 2) => x.val) h
        dsimp at this; omega)
    · intro m hm
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hm
      refine ⟨⟨m.val - (p + 1), by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
    · intro b _
      rw [cobarFace_cobarCup_right b f g]
      congr 2; dsimp; omega
  rw [hL, hR]
  conv_rhs =>
    arg 1
    rw [Fin.sum_univ_castSucc]
  conv_rhs =>
    arg 2
    rw [Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, add_zero]
  rw [cobarCup_face_last_eq_zero f g]
  have hcancel : ((-1 : ℤ) ^ (p + 1)) • cobarCup k n p (q + 1) f (cobarFace k n q 0 g) +
      ((-1 : ℤ) ^ p) • cobarCup k n p (q + 1) f (cobarFace k n q 0 g) = 0 := by
    rw [← add_smul, pow_succ, mul_neg_one, neg_add_cancel, zero_smul]
  calc
    (∑ a : Fin (p + 1), (-1 : ℤ) ^ a.val •
        cobarCast (Nat.add_right_comm p 1 q)
          (cobarCup k n (p + 1) q (cobarFace k n p a.castSucc f) g)) +
      ∑ b : Fin (q + 1), (-1 : ℤ) ^ (p + (b.val + 1)) •
        cobarCup k n p (q + 1) f (cobarFace k n q b.succ g)
      = (∑ a : Fin (p + 1), (-1 : ℤ) ^ a.val •
          cobarCast (Nat.add_right_comm p 1 q)
            (cobarCup k n (p + 1) q (cobarFace k n p a.castSucc f) g)) +
        (0 + ∑ b : Fin (q + 1), (-1 : ℤ) ^ (p + (b.val + 1)) •
          cobarCup k n p (q + 1) f (cobarFace k n q b.succ g)) := by rw [zero_add]
    _ = _ := by
      rw [← hcancel]
      abel

/-- Action of a permutation `σ : Equiv.Perm (Fin p)` on `CobarTerm k n p` by permuting the
`p` tensor slots. -/
def cobarPermAct (k : Type*) [CommRing k] {n p : ℕ} (σ : Equiv.Perm (Fin p)) :
    CobarTerm k n p →ₐ[k] CobarTerm k n p :=
  MvPolynomial.rename fun x => (σ x.fst, x.snd)

theorem cobarPermAct_one {p : ℕ} (F : CobarTerm k n p) :
    cobarPermAct k (1 : Equiv.Perm (Fin p)) F = F := by
  change MvPolynomial.rename (fun x : Fin p × Fin n => (x.fst, x.snd)) F = F
  have hid : (fun x : Fin p × Fin n => (x.fst, x.snd)) = id := funext fun ⟨_, _⟩ => rfl
  rw [hid, MvPolynomial.rename_id]
  rfl

theorem cobarPermAct_mul {p : ℕ} (σ τ : Equiv.Perm (Fin p)) (F : CobarTerm k n p) :
    cobarPermAct k (σ * τ) F = cobarPermAct k σ (cobarPermAct k τ F) := by
  unfold cobarPermAct
  rw [← AlgHom.comp_apply, MvPolynomial.rename_comp_rename]
  rfl

/-- A `(p, q)`-shuffle is a permutation `τ : Equiv.Perm (Fin (p + q))` that is strictly increasing
on the first `p` slots and on the last `q` slots. -/
def IsShuffle (p q : ℕ) (τ : Equiv.Perm (Fin (p + q))) : Prop :=
  (∀ i j : Fin p, i < j → τ (Fin.castAdd q i) < τ (Fin.castAdd q j)) ∧
  (∀ i j : Fin q, i < j → τ (Fin.natAdd p i) < τ (Fin.natAdd p j))

/-- The signed shuffle product `C^p(𝔾_a^n, k) →ₗ[k] C^q(𝔾_a^n, k) →ₗ[k] C^{p+q}(𝔾_a^n, k)`. -/
def cobarShuffle (k : Type*) [CommRing k] (n p q : ℕ) :
    CobarTerm k n p →ₗ[k] CobarTerm k n q →ₗ[k] CobarTerm k n (p + q) :=
  letI : DecidablePred (IsShuffle p q) := Classical.decPred _
  { toFun := fun f =>
      { toFun := fun g =>
          ∑ τ ∈ Finset.univ.filter (IsShuffle p q),
            (Equiv.Perm.sign τ : ℤ) • cobarPermAct k τ (cobarCup k n p q f g)
        map_add' := fun g₁ g₂ => by
          simp only [map_add, smul_add, Finset.sum_add_distrib]
        map_smul' := fun r g => by
          simp only [map_smul, RingHom.id_apply, Finset.smul_sum, smul_comm r] }
    map_add' := fun f₁ f₂ => by
      refine LinearMap.ext fun g => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, smul_add,
        Finset.sum_add_distrib]
    map_smul' := fun r f => by
      refine LinearMap.ext fun g => ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
        RingHom.id_apply, Finset.smul_sum, smul_comm r] }

/-- A multilinear tensor of primitive generators `x_{f 0} ⊗ ... ⊗ x_{f (p-1)}`
in `C^p(𝔾_a^n, k)`. -/
def cobarPermMonomial (k : Type*) [CommRing k] {n p : ℕ} (f : Fin p → Fin n) :
    CobarTerm k n p :=
  ∏ r : Fin p, MvPolynomial.X (r, f r)

/-- Monomial exponent of `cobarPermMonomial k f`. -/
def cobarPermExp {p : ℕ} (f : Fin p → Fin n) : (Fin p × Fin n) →₀ ℕ :=
  ∑ r : Fin p, Finsupp.single (r, f r) 1

theorem cobarPermMonomial_eq_monomial {p : ℕ} (f : Fin p → Fin n) :
    cobarPermMonomial k f = MvPolynomial.monomial (cobarPermExp f) (1 : k) := by
  unfold cobarPermMonomial cobarPermExp
  have h : ∀ (s : Finset (Fin p)),
      ∏ r ∈ s, (MvPolynomial.X (r, f r) : CobarTerm k n p) =
        MvPolynomial.monomial (∑ r ∈ s, Finsupp.single (r, f r) 1) (1 : k) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  exact h Finset.univ

theorem cobarPermAct_cobarPermMonomial {p : ℕ} (σ : Equiv.Perm (Fin p)) (f : Fin p → Fin n) :
    cobarPermAct k σ (cobarPermMonomial k f) = cobarPermMonomial k (f ∘ σ.symm) := by
  unfold cobarPermAct cobarPermMonomial
  rw [map_prod]
  simp only [MvPolynomial.rename_X]
  refine Fintype.prod_equiv σ _ _ fun r => ?_
  simp

private def skipMonomial (k : Type*) [CommRing k] {n p : ℕ}
    (f : Fin p → Fin n) (j : Fin (p + 1)) : CobarTerm k n (p + 1) :=
  ∏ r : Fin p, MvPolynomial.X (j.succAbove r, f r)

/-- Every tensor product of primitive coordinate functions `x_{f 0} ⊗ ... ⊗ x_{f (p-1)}`
is a cobar cocycle: `d^p(x_{f 0} ⊗ ... ⊗ x_{f (p-1)}) = 0`. -/
theorem dCobar_cobarPermMonomial {p : ℕ} (f : Fin p → Fin n) :
    dCobar k n p (cobarPermMonomial k f) = 0 := by
  rw [dCobar_apply]
  have hface0 : cobarFace k n p 0 (cobarPermMonomial k f) = skipMonomial k f 0 := by
    unfold cobarPermMonomial skipMonomial
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp [cobarFaceGen]
  have hfacelast : cobarFace k n p (Fin.last (p + 1)) (cobarPermMonomial k f) =
      skipMonomial k f (Fin.last p) := by
    unfold cobarPermMonomial skipMonomial
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    have h1 : ¬ (p < r.val) := by omega
    have h2 : ¬ (p = r.val) := by omega
    simp [cobarFaceGen, h1, h2]
  have hfacemid : ∀ j : Fin p,
      cobarFace k n p j.succ.castSucc (cobarPermMonomial k f) =
        skipMonomial k f j.castSucc + skipMonomial k f j.succ := by
    intro j
    unfold cobarPermMonomial
    rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hgen_j : cobarFace k n p j.succ.castSucc (MvPolynomial.X (j, f j)) =
        MvPolynomial.X (j.castSucc, f j) + MvPolynomial.X (j.succ, f j) := by
      simp [cobarFaceGen]
    rw [hgen_j, add_mul, add_comm (MvPolynomial.X (j.castSucc, f j) * _)]
    congr 1
    · unfold skipMonomial
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · have hja : j.castSucc.succAbove j = j.succ :=
          Fin.succAbove_of_le_castSucc j.castSucc j le_rfl
        rw [hja]
      · refine Finset.prod_congr rfl fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        rcases lt_or_gt_of_ne hrj with hlt | hgt
        · have h1 : ¬ (j < r) := not_lt.mpr (le_of_lt hlt)
          have h2 : j.val ≠ r.val := fun h => hrj (Fin.ext h.symm)
          have hja : j.castSucc.succAbove r = r.castSucc :=
            Fin.succAbove_of_castSucc_lt j.castSucc r (Fin.castSucc_lt_castSucc_iff.mpr hlt)
          simp [cobarFaceGen, h1, h2, hja]
        · have hja : j.castSucc.succAbove r = r.succ :=
            Fin.succAbove_of_le_castSucc j.castSucc r
              (Fin.castSucc_le_castSucc_iff.mpr (le_of_lt hgt))
          simp [cobarFaceGen, hgt, hja]
    · unfold skipMonomial
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · have hja : j.succ.succAbove j = j.castSucc :=
          Fin.succAbove_of_castSucc_lt j.succ j Fin.castSucc_lt_succ
        rw [hja]
      · refine Finset.prod_congr rfl fun r hr => ?_
        have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
        rcases lt_or_gt_of_ne hrj with hlt | hgt
        · have h1 : ¬ (j < r) := not_lt.mpr (le_of_lt hlt)
          have h2 : j.val ≠ r.val := fun h => hrj (Fin.ext h.symm)
          have hja : j.succ.succAbove r = r.castSucc :=
            Fin.succAbove_of_castSucc_lt j.succ r (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hlt)
              Fin.castSucc_lt_succ)
          simp [cobarFaceGen, h1, h2, hja]
        · have hja : j.succ.succAbove r = r.succ :=
            Fin.succAbove_of_le_castSucc j.succ r (by simp [Fin.le_iff_val_le_val]; omega)
          simp [cobarFaceGen, hgt, hja]
  -- Telescope the alternating sum over `Fin (p + 2)`.
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ, pow_zero, one_smul,
    Fin.castSucc_zero]
  rw [hface0, hfacelast]
  simp_rw [hfacemid, smul_add, Finset.sum_add_distrib]
  have hleft : skipMonomial k f 0 +
      ∑ j : Fin p, ((-1 : ℤ) ^ (j.val + 1)) • skipMonomial k f j.succ =
      ∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) • skipMonomial k f i := by
    rw [Fin.sum_univ_succ]
    simp
  have hright : (∑ j : Fin p, ((-1 : ℤ) ^ (j.val + 1)) • skipMonomial k f j.castSucc) +
      ((-1 : ℤ) ^ (p + 1)) • skipMonomial k f (Fin.last p) =
      ∑ i : Fin (p + 1), ((-1 : ℤ) ^ (i.val + 1)) • skipMonomial k f i := by
    rw [Fin.sum_univ_castSucc]
    simp
  have htel : (∑ i : Fin (p + 1), ((-1 : ℤ) ^ i.val) • skipMonomial k f i) +
      (∑ i : Fin (p + 1), ((-1 : ℤ) ^ (i.val + 1)) • skipMonomial k f i) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← add_smul, pow_succ, mul_neg_one, add_neg_cancel, zero_smul]
  calc
    skipMonomial k f 0 +
      ((∑ j : Fin p, (-1 : ℤ) ^ (j.val + 1) • skipMonomial k f j.castSucc) +
        ∑ j : Fin p, (-1 : ℤ) ^ (j.val + 1) • skipMonomial k f j.succ) +
      (-1 : ℤ) ^ (p + 1) • skipMonomial k f (Fin.last p)
      = (skipMonomial k f 0 +
          ∑ j : Fin p, (-1 : ℤ) ^ (j.val + 1) • skipMonomial k f j.succ) +
        ((∑ j : Fin p, (-1 : ℤ) ^ (j.val + 1) • skipMonomial k f j.castSucc) +
          (-1 : ℤ) ^ (p + 1) • skipMonomial k f (Fin.last p)) := by abel
    _ = 0 := by rw [hleft, hright, htel]

/-- The antisymmetrized cobar basis element associated to a `p`-subset `s : FinSubset n p`:
`∑_{σ ∈ S_p} sign(σ) • (x_{i_{σ(0)}} ⊗ ... ⊗ x_{i_{σ(p-1)}})`. -/
def cobarAntisymBasis (k : Type*) [CommRing k] {n p : ℕ} (s : FinSubset n p) :
    CobarTerm k n p :=
  ∑ σ : Equiv.Perm (Fin p),
    (Equiv.Perm.sign σ : ℤ) •
      cobarPermMonomial k (fun r => s.val.orderEmbOfFin s.property (σ r))

/-- The antisymmetrization map `ExtTerm k n p →ₗ[k] CobarTerm k n p` sending
`e_{i_0} ∧ ... ∧ e_{i_{p-1}} ↦ ∑_{σ ∈ S_p} sign(σ) • (x_{i_{σ(0)}} ⊗ ... ⊗ x_{i_{σ(p-1)}})`. -/
def cobarAntisymMap (k : Type*) [CommRing k] (n p : ℕ) :
    ExtTerm k n p →ₗ[k] CobarTerm k n p where
  toFun v := ∑ s : FinSubset n p, v s • cobarAntisymBasis k s
  map_add' v₁ v₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r v := by simp [mul_smul, Finset.smul_sum]

@[simp]
theorem cobarAntisymMap_single {p : ℕ} (s : FinSubset n p) (a : k) :
    cobarAntisymMap k n p (extSingle s a) = a • cobarAntisymBasis k s := by
  unfold cobarAntisymMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ hts
    rw [extSingle_eq_of_ne hts, zero_smul]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Every antisymmetrized tensor is a cobar cocycle: `d^p ∘ cobarAntisymMap = 0`. -/
theorem dCobar_comp_cobarAntisymMap (k : Type*) [CommRing k] (n p : ℕ) :
    (dCobar k n p).comp (cobarAntisymMap k n p) = 0 := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, cobarAntisymMap, LinearMap.coe_mk,
    AddHom.coe_mk, map_sum, map_smul, cobarAntisymBasis, map_zsmul, dCobar_cobarPermMonomial,
    smul_zero, Finset.sum_const_zero]

/-- Explicit integral `k`-linear left inverse of `cobarAntisymMap`, extracting the coefficient
of the strictly increasing monomial `x_{i_0} ⊗ ... ⊗ x_{i_{p-1}}` for each `s : FinSubset n p`. -/
def cobarAntisymLeftInv (k : Type*) [CommRing k] (n p : ℕ) :
    CobarTerm k n p →ₗ[k] ExtTerm k n p where
  toFun F s := F.coeff (cobarPermExp (fun r => s.val.orderEmbOfFin s.property r))
  map_add' F₁ F₂ := by
    funext s; simp [AddMonoidAlgebra.coeff_add]
  map_smul' r F := by
    funext s; simp [AddMonoidAlgebra.coeff_smul]

theorem cobarPermExp_inj {p : ℕ} {f g : Fin p → Fin n}
    (h : cobarPermExp f = cobarPermExp g) : f = g := by
  funext r
  have hr : cobarPermExp f (r, f r) = cobarPermExp g (r, f r) := congrArg (fun e => e (r, f r)) h
  have hval : ∀ (h' : Fin p → Fin n) (x : Fin p × Fin n),
      cobarPermExp h' x = if h' x.fst = x.snd then 1 else 0 := by
    intro h' ⟨r', i'⟩
    unfold cobarPermExp
    change (Finsupp.applyAddHom (r', i')) (∑ r : Fin p, Finsupp.single (r, h' r) 1) = _
    rw [map_sum, Finset.sum_eq_single r']
    · simp [Finsupp.applyAddHom_apply, Finsupp.single_apply, Prod.ext_iff, eq_comm]
    · intro r'' _ hne
      simp [Finsupp.applyAddHom_apply, Finsupp.single_apply, Prod.ext_iff, hne.symm]
    · intro hr'
      exact absurd (Finset.mem_univ r') hr'
  rw [hval f (r, f r), hval g (r, f r)] at hr
  simp only [↓reduceIte] at hr
  by_contra hne
  have hne' : g r ≠ f r := Ne.symm hne
  simp [hne'] at hr

/-- `cobarAntisymLeftInv` is a strict left inverse to `cobarAntisymMap` over any commutative
ring `k`. -/
theorem cobarAntisymLeftInv_comp (k : Type*) [CommRing k] (n p : ℕ) :
    (cobarAntisymLeftInv k n p).comp (cobarAntisymMap k n p) = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun s => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, cobarAntisymLeftInv, cobarAntisymMap,
    LinearMap.coe_mk, AddHom.coe_mk, cobarAntisymBasis]
  have hcoeff : ∀ (F : CobarTerm k n p),
      F.coeff (cobarPermExp fun r => s.val.orderEmbOfFin s.property r) =
        MvPolynomial.lcoeff k (cobarPermExp fun r => s.val.orderEmbOfFin s.property r) F :=
    fun _ => rfl
  rw [hcoeff, map_sum]
  rw [Finset.sum_eq_single s]
  · rw [map_smul, map_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin p))]
    · rw [map_zsmul, Equiv.Perm.sign_one, Units.val_one, one_smul]
      change v s • (cobarPermMonomial k (fun r => s.val.orderEmbOfFin s.property r)).coeff
        (cobarPermExp fun r => s.val.orderEmbOfFin s.property r) = v s
      rw [cobarPermMonomial_eq_monomial, MvPolynomial.coeff_monomial]
      simp
    · intro σ _ hσ
      rw [map_zsmul]
      change (Equiv.Perm.sign σ : ℤ) •
        (cobarPermMonomial k (fun r => s.val.orderEmbOfFin s.property (σ r))).coeff
          (cobarPermExp fun r => s.val.orderEmbOfFin s.property r) = 0
      rw [cobarPermMonomial_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : cobarPermExp (fun r => s.val.orderEmbOfFin s.property (σ r)) ≠
          cobarPermExp (fun r => s.val.orderEmbOfFin s.property r) := by
        intro heq
        apply hσ
        have hf := cobarPermExp_inj heq
        exact Equiv.Perm.ext fun r =>
          (s.val.orderEmbOfFin s.property).injective (congrFun hf r)
      simp [Ne.symm hne]
    · intro h1
      exact absurd (Finset.mem_univ _) h1
  · intro t _ hts
    rw [map_smul, map_sum]
    have hzero : ∑ σ : Equiv.Perm (Fin p),
        MvPolynomial.lcoeff k (cobarPermExp fun r => s.val.orderEmbOfFin s.property r)
          ((Equiv.Perm.sign σ : ℤ) •
            cobarPermMonomial k (fun r => t.val.orderEmbOfFin t.property (σ r))) = 0 := by
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [map_zsmul]
      change (Equiv.Perm.sign σ : ℤ) •
        (cobarPermMonomial k (fun r => t.val.orderEmbOfFin t.property (σ r))).coeff
          (cobarPermExp fun r => s.val.orderEmbOfFin s.property r) = 0
      rw [cobarPermMonomial_eq_monomial, MvPolynomial.coeff_monomial]
      have hne : cobarPermExp (fun r => t.val.orderEmbOfFin t.property (σ r)) ≠
          cobarPermExp (fun r => s.val.orderEmbOfFin s.property r) := by
        intro heq
        apply hts
        have hf := cobarPermExp_inj heq
        apply Subtype.ext
        ext x
        rw [← Finset.mem_coe, ← Finset.mem_coe, ← Finset.range_orderEmbOfFin t.val t.property,
          ← Finset.range_orderEmbOfFin s.val s.property]
        simp only [Set.mem_range]
        constructor
        · rintro ⟨r, rfl⟩
          exact ⟨σ.symm r, by have := congrFun hf (σ.symm r); simpa using this.symm⟩
        · rintro ⟨r, rfl⟩
          exact ⟨σ r, congrFun hf r⟩
      simp [Ne.symm hne]
    rw [hzero, smul_zero]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- The antisymmetrization map `ExtTerm k n p →ₗ[k] CobarTerm k n p` is injective over any
commutative ring `k`. -/
theorem cobarAntisymMap_injective (k : Type*) [CommRing k] (n p : ℕ) :
    Function.Injective (cobarAntisymMap k n p) :=
  Function.LeftInverse.injective (g := cobarAntisymLeftInv k n p) fun v => by
    simpa using LinearMap.congr_fun (cobarAntisymLeftInv_comp k n p) v


end CobarAntisym

end ExoticS4.PolynomialKoszulExterior
