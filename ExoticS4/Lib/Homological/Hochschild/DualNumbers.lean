/-
Normalized Hochschild chain complex and homology of the dual numbers `k[X]/(X²)`
with `|X| = (0, 2)` (Paper X §§7.1–7.2, l. 3982–4007, 4442–4461).
-/
module

public import ExoticS4.Lib.Homological.GComplex
public import ExoticS4.Lib.Homological.Cohomology
public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Normalized Hochschild homology of `k[X]/(X²)`

Explicit construction of the normalized Hochschild chain complex `dualNormalizedComplex k` of
`DualNumber k ≃ k[X]/(X²)` with `|X| = (0, 2)` (Paper X §§7.1–7.2, l. 3982–4007, 4442–4461;
`blueprint/notes-B-sec6-7.md` Headline 2 & §C.3(a)).

In bar length `n ≥ 0` (`h = -n`), the basis consists of `e0 k n` (`1 ⊗ X^{⊗ n}`) in bidegree
`(-n, 2n)` and `e1 k n` (`X ⊗ X^{⊗ n}`) in bidegree `(-n, 2n + 2)`. The differential has bidegree
`(1, 0)` with `d (e0 0) = 0`, `d (e0 (n + 1)) = (1 + (-1)^(n + 1)) • e1 n`, and `d (e1 n) = 0`.
When `2` is invertible in `k`, the nonvanishing cohomology is one-dimensional in `(0, 0)`,
`(0, 2)`, `(-(2m + 1), 4m + 2)`, and `(-(2m + 2), 4m + 6)`, and zero elsewhere; hence `CohHLE 0`,
`CohGE 0`, and the nonvanishing `(δ, q)` sequence is `(0, 0), (1, 2), (2, 2), (3, 6), (4, 6), …`.

## Main definitions and results

* `dualNormalizedComplex`: the normalized Hochschild complex of `k[X]/(X²)` as a `GComplex k`.
* `cohomologyZeroZeroEquiv`, `cohomologyZeroTwoEquiv`, `cohomologyZeroEquiv`,
  `cohomologyZeroSupEquiv`: identification of `HH_0` with `DualNumber k`.
* `cohomologyOddEquiv`, `Hdeg_odd_upper_eq_bot`: odd bar degrees `n = 2m + 1`.
* `cohomologyEvenPosEquiv`, `Hdeg_evenPos_lower_eq_bot`: positive even bar degrees `n = 2m + 2`.
* `finrank_Hdeg_dualNormalized`, `finrank_Hδ_dualNormalized`, `dualNormalizedComplex_cohGE_zero`,
  `dualNormalizedComplex_cohHLE_zero`, `survivingQ_initial`: complete `finrank` tables, support
  bounds, and the nonvanishing `(δ, q)` sequence.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.DualNumbers

open ExoticS4 GComplex

/-! ### Basis generators and internal bigrading -/

/-- Basis index for the normalized Hochschild chain complex of `k[X]/(X²)`:
`zero n` indexes `1 ⊗ X^{⊗ n}` in `(-n, 2n)`, and `one n` indexes `X ⊗ X^{⊗ n}` in
`(-n, 2n + 2)`. -/
inductive Gen : Type
  | zero (n : ℕ)
  | one (n : ℕ)
  deriving DecidableEq

/-- The bidegree `(h, q)` of a normalized Hochschild generator. -/
def Gen.bideg : Gen → ℤ × ℤ
  | .zero n => (-(n : ℤ), 2 * (n : ℤ))
  | .one n => (-(n : ℤ), 2 * (n : ℤ) + 2)

/-- Distinct generators occupy distinct bidegrees. -/
theorem Gen.bideg_injective : Function.Injective Gen.bideg := by
  rintro (n | n) (m | m) h <;> simp only [Gen.bideg, Prod.mk.injEq] at h
  · exact congrArg Gen.zero (by omega)
  · omega
  · omega
  · exact congrArg Gen.one (by omega)

section Complex

variable (k : Type) [CommRing k]

/-- The basis chain `1 ⊗ X^{⊗ n}` in bidegree `(-n, 2n)`. -/
abbrev e0 (n : ℕ) : Gen →₀ k := Finsupp.single (.zero n) 1

/-- The basis chain `X ⊗ X^{⊗ n}` in bidegree `(-n, 2n + 2)`. -/
abbrev e1 (n : ℕ) : Gen →₀ k := Finsupp.single (.one n) 1

/-- The homogeneous submodule of bidegree `(h, q)`. -/
def dualDeg (h q : ℤ) : Submodule k (Gen →₀ k) where
  carrier := {x | ∀ g : Gen, g.bideg ≠ (h, q) → x g = 0}
  zero_mem' := by simp
  add_mem' ha hb g hg := by simp [ha g hg, hb g hg]
  smul_mem' c a ha g hg := by simp [ha g hg]

theorem single_mem_dualDeg (g : Gen) (c : k) :
    Finsupp.single g c ∈ dualDeg k g.bideg.1 g.bideg.2 :=
  fun _ hg' => Finsupp.single_eq_of_ne (fun h => hg' (h ▸ rfl))

/-- Every homogeneous element in bidegree `g.bideg` is a scalar multiple of `single g 1`. -/
theorem eq_smul_single_of_mem_dualDeg {g : Gen} {x : Gen →₀ k}
    (hx : x ∈ dualDeg k g.bideg.1 g.bideg.2) : x = x g • Finsupp.single g 1 := by
  ext g'
  by_cases hg' : g' = g
  · subst hg'; simp
  · have hne : g'.bideg ≠ (g.bideg.1, g.bideg.2) := fun h => hg' (Gen.bideg_injective h)
    rw [hx g' hne, Finsupp.smul_apply, Finsupp.single_eq_of_ne hg', smul_zero]

theorem dualDeg_eq_bot_of_forall_ne {h q : ℤ} (hnone : ∀ g : Gen, g.bideg ≠ (h, q)) :
    dualDeg k h q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  ext g
  simpa using hx g (hnone g)

theorem dualDeg_isInternal : DirectSum.IsInternal (fun p : ℤ × ℤ => dualDeg k p.1 p.2) := by
  refine isInternal_of_proj (fun p : ℤ × ℤ => dualDeg k p.1 p.2) (fun _ : Gen => k) Gen.bideg
    (fun g => Finsupp.lapply g) ?_ (fun _ g hne _ hx => hx g hne) (fun _ hx => Finsupp.ext hx)
  rw [eq_top_iff]
  intro x _
  induction x using Finsupp.induction with
  | zero => exact zero_mem _
  | single_add g c f _ _ hf =>
    exact add_mem (Submodule.mem_iSup_of_mem g.bideg (single_mem_dualDeg k g c))
      (hf Submodule.mem_top)

/-! ### Differential, parity operator, and `dualNormalizedComplex` -/

/-- Image of a basis generator under the normalized Hochschild differential. -/
def dualDiffGen : Gen → (Gen →₀ k)
  | .zero 0 => 0
  | .zero (n + 1) => (1 + (-1 : k) ^ (n + 1)) • e1 k n
  | .one _ => 0

/-- The normalized Hochschild differential on `Gen →₀ k`. -/
def dualDiff : (Gen →₀ k) →ₗ[k] (Gen →₀ k) :=
  Finsupp.linearCombination k (dualDiffGen k)

/-- The parity operator `(-1)^h` on `Gen →₀ k`. -/
def dualSgn : (Gen →₀ k) →ₗ[k] (Gen →₀ k) :=
  Finsupp.linearCombination k fun g =>
    (((Int.negOnePow g.bideg.1 : ℤˣ) : ℤ) : k) • Finsupp.single g 1

theorem dualDiff_single (g : Gen) (c : k) :
    dualDiff k (Finsupp.single g c) = c • dualDiffGen k g := by
  simp [dualDiff]

theorem dualDiff_apply_zero (x : Gen →₀ k) (n : ℕ) : dualDiff k x (.zero n) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add g c f _ _ hf =>
    rw [map_add, Finsupp.add_apply, hf, add_zero, dualDiff_single]
    rcases g with (_ | m) | m <;> simp [dualDiffGen, e1]

theorem dualDiff_apply_one (x : Gen →₀ k) (n : ℕ) :
    dualDiff k x (.one n) = (1 + (-1 : k) ^ (n + 1)) * x (.zero (n + 1)) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add g c f _ _ hf =>
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply, mul_add, hf, dualDiff_single]
    congr 1
    rcases g with (_ | m) | m
    · simp [dualDiffGen]
    · by_cases hmn : m = n
      · subst hmn; simp only [dualDiffGen, e1, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]; ring
      · have h0 : Gen.zero (n + 1) ≠ Gen.zero (m + 1) := fun h =>
          hmn (Nat.succ.inj (Gen.zero.inj h)).symm
        have h1 : Gen.one n ≠ Gen.one m := fun h => hmn (Gen.one.inj h).symm
        rw [dualDiffGen, e1, Finsupp.smul_apply, Finsupp.smul_apply,
          Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h0, smul_zero, smul_zero, mul_zero]
    · simp [dualDiffGen]

theorem dualDiff_apply_one_even (x : Gen →₀ k) (m : ℕ) :
    dualDiff k x (.one (2 * m)) = 0 := by
  rw [dualDiff_apply_one, pow_succ, pow_mul]
  norm_num

theorem dualDiff_apply_one_odd (x : Gen →₀ k) (m : ℕ) :
    dualDiff k x (.one (2 * m + 1)) = 2 * x (.zero (2 * m + 2)) := by
  rw [dualDiff_apply_one, show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
  norm_num

theorem dualDiff_comp_self : dualDiff k ∘ₗ dualDiff k = 0 := by
  refine Finsupp.lhom_ext' fun g => LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, dualDiff_single]
  rcases g with (_ | n) | n
  · simp [dualDiffGen]
  · rw [dualDiffGen, map_smul, map_smul, e1, dualDiff_single, dualDiffGen]
    simp
  · simp [dualDiffGen]

theorem dualDiff_mem_dualDeg (h q : ℤ) (x : Gen →₀ k) (hx : x ∈ dualDeg k h q) :
    dualDiff k x ∈ dualDeg k (h + 1) q := by
  intro g hg
  cases g with
  | zero n => exact dualDiff_apply_zero k x n
  | one n =>
    rw [dualDiff_apply_one]
    have hne : (Gen.zero (n + 1)).bideg ≠ (h, q) := fun heq => hg <| by
      simp only [Gen.bideg, Prod.mk.injEq] at heq ⊢; omega
    rw [hx _ hne, mul_zero]

theorem dualSgn_apply (x : Gen →₀ k) (g : Gen) :
    dualSgn k x g = (((Int.negOnePow g.bideg.1 : ℤˣ) : ℤ) : k) * x g := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add g' c f _ _ hf =>
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply, mul_add, hf]
    congr 1
    simp only [dualSgn, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
    by_cases hgg : g' = g
    · subst hgg; simp [mul_comm]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hgg), Finsupp.single_eq_of_ne (Ne.symm hgg),
        mul_zero, mul_zero, mul_zero]

theorem dualSgn_of_mem_dualDeg (h q : ℤ) (x : Gen →₀ k) (hx : x ∈ dualDeg k h q) :
    dualSgn k x = ((Int.negOnePow h : ℤˣ) : ℤ) • x := by
  ext g
  rw [dualSgn_apply, Finsupp.smul_apply, ← Int.cast_smul_eq_zsmul k, smul_eq_mul]
  by_cases hg : g.bideg = (h, q)
  · rw [congrArg Prod.fst hg]
  · rw [hx g hg, mul_zero, mul_zero]

/-- The explicit normalized Hochschild chain complex of `DualNumber k ≃ k[X]/(X²)` with
`|X| = (0, 2)` (Paper X §§7.1–7.2). Reducible so `.V`, `.deg`, and `.d` unfold transparently. -/
@[reducible] def dualNormalizedComplex : GComplex k where
  V := Gen →₀ k
  deg := dualDeg k
  d := dualDiff k
  sgn := dualSgn k
  isInternal := dualDeg_isInternal k
  d_sq := dualDiff_comp_self k
  d_deg := dualDiff_mem_dualDeg k
  sgn_deg := dualSgn_of_mem_dualDeg k

theorem e0_mem_deg (n : ℕ) :
    e0 k n ∈ (dualNormalizedComplex k).deg (-(n : ℤ)) (2 * (n : ℤ)) :=
  single_mem_dualDeg k (.zero n) 1

theorem e1_mem_deg (n : ℕ) :
    e1 k n ∈ (dualNormalizedComplex k).deg (-(n : ℤ)) (2 * (n : ℤ) + 2) :=
  single_mem_dualDeg k (.one n) 1

theorem d_e0_zero : (dualNormalizedComplex k).d (e0 k 0) = 0 := by
  simp [e0, dualDiff_single, dualDiffGen]

theorem d_e0_succ (n : ℕ) :
    (dualNormalizedComplex k).d (e0 k (n + 1)) = (1 + (-1 : k) ^ (n + 1)) • e1 k n := by
  simp [e0, dualDiff_single, dualDiffGen]

theorem d_e0_odd (m : ℕ) : (dualNormalizedComplex k).d (e0 k (2 * m + 1)) = 0 := by
  rw [d_e0_succ, pow_succ, pow_mul]; norm_num

theorem d_e0_even_succ (m : ℕ) :
    (dualNormalizedComplex k).d (e0 k (2 * m + 2)) = (2 : k) • e1 k (2 * m + 1) := by
  rw [d_e0_succ, show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; norm_num

theorem d_e1 (n : ℕ) : (dualNormalizedComplex k).d (e1 k n) = 0 := by
  simp [e1, dualDiff_single, dualDiffGen]

theorem deg_eq_bot_of_h_pos {h q : ℤ} (hh : 0 < h) : (dualNormalizedComplex k).deg h q = ⊥ :=
  dualDeg_eq_bot_of_forall_ne k fun g heq => by
    cases g <;> simp only [Gen.bideg, Prod.mk.injEq] at heq <;> omega

theorem deg_eq_bot_of_delta_neg {h q : ℤ} (hδ : h + q < 0) :
    (dualNormalizedComplex k).deg h q = ⊥ :=
  dualDeg_eq_bot_of_forall_ne k fun g heq => by
    cases g <;> simp only [Gen.bideg, Prod.mk.injEq] at heq <;> omega

/-! ### Uniform cohomology identification for surviving generators -/

/-- Transport `Hdeg` along equal bidegrees. -/
def hdegCast {h₁ q₁ h₂ q₂ : ℤ} (hh : h₁ = h₂) (hq : q₁ = q₂) :
    (dualNormalizedComplex k).Hdeg h₁ q₁ ≃ₗ[k] (dualNormalizedComplex k).Hdeg h₂ q₂ :=
  LinearEquiv.ofEq _ _ (by rw [hh, hq])

/-- When the differential vanishes on coordinate `g`, taking coordinate `g` descends to `H`. -/
def coordH (g : Gen) (hb : ∀ y, (dualNormalizedComplex k).d y g = 0) :
    (dualNormalizedComplex k).H →ₗ[k] k :=
  Submodule.liftQ _ ((Finsupp.lapply g).comp (dualNormalizedComplex k).cocycles.subtype) <| by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    change (dualNormalizedComplex k).d y = x at hy
    change x g = 0
    rw [← hy]
    exact hb y

@[simp]
theorem coordH_cls (g : Gen) (hb : ∀ y, (dualNormalizedComplex k).d y g = 0)
    (x : Gen →₀ k) (hx : (dualNormalizedComplex k).d x = 0) :
    coordH k g hb ((dualNormalizedComplex k).cls x hx) = x g :=
  rfl

/-- If `g` is a cocycle never hit by `d`, then `Hdeg g.bideg.1 g.bideg.2 ≃ₗ[k] k`. -/
def hdegEquivOfGen (g : Gen)
    (hd : (dualNormalizedComplex k).d (Finsupp.single g 1) = 0)
    (hb : ∀ y, (dualNormalizedComplex k).d y g = 0) :
    (dualNormalizedComplex k).Hdeg g.bideg.1 g.bideg.2 ≃ₗ[k] k where
  toFun ξ := coordH k g hb ξ.val
  invFun c :=
    ⟨(dualNormalizedComplex k).cls (c • Finsupp.single g 1) (by rw [map_smul, hd, smul_zero]),
      (dualNormalizedComplex k).cls_mem_Hdeg _
        (Submodule.smul_mem _ c (single_mem_dualDeg k g 1))⟩
  map_add' _ _ := map_add (coordH k g hb) _ _
  map_smul' _ _ := map_smul (coordH k g hb) _ _
  left_inv := fun ⟨ξ, hξ⟩ => by
    apply Subtype.ext
    obtain ⟨x, hx, hdeg, rfl⟩ := (dualNormalizedComplex k).exists_cls_of_mem_Hdeg hξ
    exact (dualNormalizedComplex k).cls_congr _ _ (eq_smul_single_of_mem_dualDeg k hdeg).symm
  right_inv c := by
    simp [coordH_cls]

theorem hdegEquivOfGen_symm_apply (g : Gen)
    (hd : (dualNormalizedComplex k).d (Finsupp.single g 1) = 0)
    (hb : ∀ y, (dualNormalizedComplex k).d y g = 0) (c : k) :
    ((hdegEquivOfGen k g hd hb).symm c : (dualNormalizedComplex k).H) =
      (dualNormalizedComplex k).cls (c • Finsupp.single g 1) (by rw [map_smul, hd, smul_zero]) :=
  rfl

theorem Hdeg_eq_bot_of_deg_eq_bot {h q : ℤ} (hbot : (dualNormalizedComplex k).deg h q = ⊥) :
    (dualNormalizedComplex k).Hdeg h q = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  obtain ⟨x, hx, hdeg, rfl⟩ := (dualNormalizedComplex k).exists_cls_of_mem_Hdeg hξ
  rw [hbot, Submodule.mem_bot] at hdeg
  exact ((dualNormalizedComplex k).cls_congr _ (map_zero _) hdeg).trans (map_zero (Submodule.mkQ _))

/-! ### Degree `0` cohomology: `HH_0(k[X]/(X²)) ≃ₗ[k] DualNumber k` -/

/-- `HH_0(k[X]/(X²))` in bidegree `(0, 0)` (diagonal `(δ, q) = (0, 0)`), generated by `[1]`. -/
def cohomologyZeroZeroEquiv : (dualNormalizedComplex k).Hdeg 0 0 ≃ₗ[k] k :=
  hdegEquivOfGen k (.zero 0) (d_e0_zero k) (fun y => dualDiff_apply_zero k y 0)

theorem cohomologyZeroZeroEquiv_symm_val (c : k) :
    ((cohomologyZeroZeroEquiv k).symm c : (dualNormalizedComplex k).H) =
      (dualNormalizedComplex k).cls (c • e0 k 0) (by rw [map_smul, d_e0_zero, smul_zero]) :=
  rfl

/-- `HH_0(k[X]/(X²))` in bidegree `(0, 2)` (diagonal `(δ, q) = (2, 2)`), generated by `[X]`. -/
def cohomologyZeroTwoEquiv : (dualNormalizedComplex k).Hdeg 0 2 ≃ₗ[k] k :=
  hdegEquivOfGen k (.one 0) (d_e1 k 0) (fun y => dualDiff_apply_one_even k y 0)

theorem cohomologyZeroTwoEquiv_symm_val (c : k) :
    ((cohomologyZeroTwoEquiv k).symm c : (dualNormalizedComplex k).H) =
      (dualNormalizedComplex k).cls (c • e1 k 0) (by rw [map_smul, d_e1, smul_zero]) :=
  rfl

/-- Explicit `k`-linear equivalence `(k × k) ≃ₗ[k] DualNumber k`. -/
def prodEquivDualNumber : (k × k) ≃ₗ[k] DualNumber k where
  toFun p := TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
  invFun z := (TrivSqZeroExt.fst z, TrivSqZeroExt.snd z)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp

/-- Direct-sum identification `H^{0,0} ⊕ H^{0,2} ≃ₗ[k] DualNumber k`, sending `([1], 0) ↦ 1` and
`(0, [X]) ↦ ε`. -/
def cohomologyZeroEquiv :
    ((dualNormalizedComplex k).Hdeg 0 0 × (dualNormalizedComplex k).Hdeg 0 2) ≃ₗ[k]
      DualNumber k :=
  (LinearEquiv.prodCongr (cohomologyZeroZeroEquiv k) (cohomologyZeroTwoEquiv k)).trans
    (prodEquivDualNumber k)

theorem cohomologyZeroEquiv_symm_one :
    ((cohomologyZeroEquiv k).symm 1).1.val =
      (dualNormalizedComplex k).cls (e0 k 0) (d_e0_zero k) := by
  change ((cohomologyZeroZeroEquiv k).symm 1 : (dualNormalizedComplex k).H) = _
  rw [cohomologyZeroZeroEquiv_symm_val]
  exact (dualNormalizedComplex k).cls_congr _ _ (one_smul k (e0 k 0))

theorem cohomologyZeroEquiv_symm_eps :
    ((cohomologyZeroEquiv k).symm DualNumber.eps).2.val =
      (dualNormalizedComplex k).cls (e1 k 0) (d_e1 k 0) := by
  change ((cohomologyZeroTwoEquiv k).symm 1 : (dualNormalizedComplex k).H) = _
  rw [cohomologyZeroTwoEquiv_symm_val]
  exact (dualNormalizedComplex k).cls_congr _ _ (one_smul k (e1 k 0))

/-- In homological degree `0`, cohomology is supported solely in `q = 0` and `q = 2`. -/
theorem iSup_Hdeg_zero :
    (⨆ q : ℤ, (dualNormalizedComplex k).Hdeg 0 q) =
      (dualNormalizedComplex k).Hdeg 0 0 ⊔ (dualNormalizedComplex k).Hdeg 0 2 := by
  apply le_antisymm
  · refine iSup_le fun q => ?_
    by_cases h0 : q = 0
    · subst h0; exact le_sup_left
    · by_cases h2 : q = 2
      · subst h2; exact le_sup_right
      · rw [Hdeg_eq_bot_of_deg_eq_bot k (dualDeg_eq_bot_of_forall_ne k fun g heq => by
          cases g <;> simp only [Gen.bideg, Prod.mk.injEq] at heq <;> omega)]
        exact bot_le
  · exact sup_le (le_iSup (fun q : ℤ => (dualNormalizedComplex k).Hdeg 0 q) 0)
      (le_iSup (fun q : ℤ => (dualNormalizedComplex k).Hdeg 0 q) 2)

/-- Internal direct-sum identification `H^{0,0} ⊔ H^{0,2} ≃ₗ[k] DualNumber k`. -/
def cohomologyZeroSupEquiv :
    ↥((dualNormalizedComplex k).Hdeg 0 0 ⊔ (dualNormalizedComplex k).Hdeg 0 2) ≃ₗ[k]
      DualNumber k where
  toFun ξ :=
    TrivSqZeroExt.inl (coordH k (.zero 0) (fun y => dualDiff_apply_zero k y 0) ξ.val) +
    TrivSqZeroExt.inr (coordH k (.one 0) (fun y => dualDiff_apply_one_even k y 0) ξ.val)
  invFun z :=
    ⟨((cohomologyZeroZeroEquiv k).symm (TrivSqZeroExt.fst z) : (dualNormalizedComplex k).H) +
      ((cohomologyZeroTwoEquiv k).symm (TrivSqZeroExt.snd z) : (dualNormalizedComplex k).H),
      Submodule.add_mem_sup ((cohomologyZeroZeroEquiv k).symm _).property
        ((cohomologyZeroTwoEquiv k).symm _).property⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  left_inv := fun ⟨ξ, hξ⟩ => by
    apply Subtype.ext
    rcases Submodule.mem_sup.mp hξ with ⟨ξ0, hξ0, ξ2, hξ2, rfl⟩
    obtain ⟨x0, hx0, hd0, rfl⟩ := (dualNormalizedComplex k).exists_cls_of_mem_Hdeg hξ0
    obtain ⟨x2, hx2, hd2, rfl⟩ := (dualNormalizedComplex k).exists_cls_of_mem_Hdeg hξ2
    have h0 : x0 = x0 (.zero 0) • e0 k 0 := eq_smul_single_of_mem_dualDeg k hd0
    have h2 : x2 = x2 (.one 0) • e1 k 0 := eq_smul_single_of_mem_dualDeg k hd2
    have hx0_one : x0 (.one 0) = 0 := hd0 (.one 0) (by decide)
    have hx2_zero : x2 (.zero 0) = 0 := hd2 (.zero 0) (by decide)
    simp only [map_add, coordH_cls, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
      add_zero, zero_add, hx2_zero, hx0_one, cohomologyZeroZeroEquiv_symm_val,
      cohomologyZeroTwoEquiv_symm_val]
    exact congrArg₂ (· + ·)
      ((dualNormalizedComplex k).cls_congr _ _ h0.symm)
      ((dualNormalizedComplex k).cls_congr _ _ h2.symm)
  right_inv z := by
    ext
    · simp only [map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        add_zero, cohomologyZeroZeroEquiv_symm_val, cohomologyZeroTwoEquiv_symm_val, coordH_cls,
        Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      rw [Finsupp.single_eq_of_ne (by decide), mul_zero, add_zero]
    · simp only [map_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        zero_add, cohomologyZeroZeroEquiv_symm_val, cohomologyZeroTwoEquiv_symm_val, coordH_cls,
        Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      rw [Finsupp.single_eq_of_ne (by decide), mul_zero, zero_add]

/-! ### Odd bar degrees `n = 2m + 1` and positive even bar degrees `n = 2m + 2` -/

/-- For every odd `n = 2m + 1`, `Hdeg (-(2m + 1)) (4m + 2) ≃ₗ[k] k`, generated by
`[1 ⊗ X^{⊗(2m+1)}]` in diagonal bidegree `(δ, q) = (2m + 1, 4m + 2)`. -/
def cohomologyOddEquiv (m : ℕ) :
    (dualNormalizedComplex k).Hdeg (-(2 * (m : ℤ) + 1)) (4 * (m : ℤ) + 2) ≃ₗ[k] k :=
  (hdegCast k (by simp [Gen.bideg]) (by simp [Gen.bideg]; ring)).trans
    (hdegEquivOfGen k (.zero (2 * m + 1)) (d_e0_odd k m)
      (fun y => dualDiff_apply_zero k y (2 * m + 1)))

/-- When `2` is invertible, `e1 (2m + 1) = ⅟2 • d (e0 (2m + 2))` is a boundary, so
`Hdeg (-(2m + 1)) (4m + 4) = ⊥`. -/
theorem Hdeg_odd_upper_eq_bot [Invertible (2 : k)] (m : ℕ) :
    (dualNormalizedComplex k).Hdeg (-(2 * (m : ℤ) + 1)) (4 * (m : ℤ) + 4) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  obtain ⟨x, hx, hdeg, rfl⟩ := (dualNormalizedComplex k).exists_cls_of_mem_Hdeg hξ
  have hdeg' : x ∈ dualDeg k (Gen.one (2 * m + 1)).bideg.1 (Gen.one (2 * m + 1)).bideg.2 := by
    have h1 : (Gen.one (2 * m + 1)).bideg.1 = -(2 * (m : ℤ) + 1) := by simp [Gen.bideg]
    have h2 : (Gen.one (2 * m + 1)).bideg.2 = 4 * (m : ℤ) + 4 := by simp [Gen.bideg]; ring
    rwa [h1, h2]
  have hxeq : x = x (.one (2 * m + 1)) • e1 k (2 * m + 1) := eq_smul_single_of_mem_dualDeg k hdeg'
  rw [(dualNormalizedComplex k).cls_eq_zero_iff_exists]
  refine ⟨(x (.one (2 * m + 1)) * ⅟(2 : k)) • e0 k (2 * m + 2), ?_⟩
  rw [map_smul, d_e0_even_succ, smul_smul, mul_assoc, invOf_mul_self, mul_one, ← hxeq]

/-- For every positive even `n = 2m + 2`, `Hdeg (-(2m + 2)) (4m + 6) ≃ₗ[k] k`, generated by
`[X ⊗ X^{⊗(2m+2)}]` in diagonal bidegree `(δ, q) = (2m + 4, 4m + 6)`. -/
def cohomologyEvenPosEquiv (m : ℕ) :
    (dualNormalizedComplex k).Hdeg (-(2 * (m : ℤ) + 2)) (4 * (m : ℤ) + 6) ≃ₗ[k] k :=
  (hdegCast k (by simp [Gen.bideg]) (by simp [Gen.bideg]; ring)).trans
    (hdegEquivOfGen k (.one (2 * m + 2)) (d_e1 k (2 * m + 2))
      (fun y => by simpa [Nat.mul_add] using dualDiff_apply_one_even k y (m + 1)))

/-- When `2` is invertible, `d (e0 (2m + 2)) = 2 • e1 (2m + 1)` has zero kernel on scalars, so
`Hdeg (-(2m + 2)) (4m + 4) = ⊥`. -/
theorem Hdeg_evenPos_lower_eq_bot [Invertible (2 : k)] (m : ℕ) :
    (dualNormalizedComplex k).Hdeg (-(2 * (m : ℤ) + 2)) (4 * (m : ℤ) + 4) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro ξ hξ
  obtain ⟨x, hx, hdeg, rfl⟩ := (dualNormalizedComplex k).exists_cls_of_mem_Hdeg hξ
  have hdeg' : x ∈ dualDeg k (Gen.zero (2 * m + 2)).bideg.1 (Gen.zero (2 * m + 2)).bideg.2 := by
    have h1 : (Gen.zero (2 * m + 2)).bideg.1 = -(2 * (m : ℤ) + 2) := by simp [Gen.bideg]
    have h2 : (Gen.zero (2 * m + 2)).bideg.2 = 4 * (m : ℤ) + 4 := by simp [Gen.bideg]; ring
    rwa [h1, h2]
  have hxeq : x = x (.zero (2 * m + 2)) • e0 k (2 * m + 2) := eq_smul_single_of_mem_dualDeg k hdeg'
  have h2c : (2 : k) * x (.zero (2 * m + 2)) = 0 := by
    have h0 := congrArg (fun f : Gen →₀ k => f (.one (2 * m + 1))) hx
    simpa [dualDiff_apply_one_odd] using h0
  have hc : x (.zero (2 * m + 2)) = 0 := by
    simpa [← mul_assoc] using congrArg (fun a => ⅟(2 : k) * a) h2c
  exact ((dualNormalizedComplex k).cls_congr _ (map_zero _) (by rw [hxeq, hc, zero_smul])).trans
    (map_zero (Submodule.mkQ _))

/-! ### Complete vanishing table, support bounds, and `(δ, q)` sequence -/

/-- The surviving bidegrees `(h, q)` of `HH_*(k[X]/(X²))` when `2` is invertible. -/
def IsSurvivingBideg (h q : ℤ) : Prop :=
  (h = 0 ∧ q = 0) ∨
  (∃ m : ℕ, h = -(2 * (m : ℤ) + 1) ∧ q = 4 * (m : ℤ) + 2) ∨
  (∃ m : ℕ, h = -(2 * (m : ℤ)) ∧ q = 4 * (m : ℤ) + 2)

/-- Quantum degree `q` of the unique surviving class in diagonal degree `δ = d ≥ 0`:
`(0, 0), (1, 2), (2, 2), (3, 6), (4, 6), …` (`notes-B-sec6-7.md`, l. 16). -/
def survivingQ : ℕ → ℤ
  | 0 => 0
  | d + 1 => 4 * ((d / 2 : ℕ) : ℤ) + 2

/-- Initial values of the nonvanishing `(δ, q)` sequence: `(0, 0), (1, 2), (2, 2), (3, 6), (4, 6)`.
-/
theorem survivingQ_initial :
    survivingQ 0 = 0 ∧ survivingQ 1 = 2 ∧ survivingQ 2 = 2 ∧
      survivingQ 3 = 6 ∧ survivingQ 4 = 6 := by
  decide

theorem isSurvivingBideg_iff_exists_delta {h q : ℤ} :
    IsSurvivingBideg h q ↔ ∃ d : ℕ, h + q = (d : ℤ) ∧ q = survivingQ d := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩)
    · exact ⟨0, by simp [survivingQ]⟩
    · exact ⟨2 * m + 1, by push_cast; ring, by simp [survivingQ]⟩
    · exact ⟨2 * m + 2, by push_cast; ring, by
        have hdiv : (2 * m + 1) / 2 = m := by omega
        simp [survivingQ, hdiv]⟩
  · rintro ⟨d, hd, rfl⟩
    cases d with
    | zero =>
      left
      simp only [survivingQ, Nat.cast_zero, add_zero] at hd
      exact ⟨hd, rfl⟩
    | succ d =>
      rcases Nat.even_or_odd' d with ⟨m, rfl | rfl⟩
      · right; left
        have hdiv : (2 * m) / 2 = m := by omega
        simp only [survivingQ, hdiv] at hd ⊢
        exact ⟨m, by omega, rfl⟩
      · right; right
        have hdiv : (2 * m + 1) / 2 = m := by omega
        simp only [survivingQ, hdiv] at hd ⊢
        exact ⟨m, by omega, rfl⟩

/-- Every non-surviving bidegree has zero cohomology when `2` is invertible. -/
theorem Hdeg_eq_bot_of_not_surviving [Invertible (2 : k)] {h q : ℤ}
    (hns : ¬ IsSurvivingBideg h q) : (dualNormalizedComplex k).Hdeg h q = ⊥ := by
  by_cases hex : ∃ g : Gen, g.bideg = (h, q)
  · rcases hex with ⟨g, hg⟩
    cases g with
    | zero n =>
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · cases m with
        | zero => exact (hns (Or.inl (by simpa [Gen.bideg] using hg.symm))).elim
        | succ m =>
          have hh : h = -(2 * (m : ℤ) + 2) := by
            have := congrArg Prod.fst hg; simp [Gen.bideg] at this; omega
          have hq : q = 4 * (m : ℤ) + 4 := by
            have := congrArg Prod.snd hg; simp [Gen.bideg] at this; omega
          rw [hh, hq]; exact Hdeg_evenPos_lower_eq_bot k m
      · refine (hns (Or.inr (Or.inl ⟨m, ?_, ?_⟩))).elim
        · have := congrArg Prod.fst hg; simp [Gen.bideg] at this; omega
        · have := congrArg Prod.snd hg; simp [Gen.bideg] at this; omega
    | one n =>
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · refine (hns (Or.inr (Or.inr ⟨m, ?_, ?_⟩))).elim
        · have := congrArg Prod.fst hg; simp [Gen.bideg] at this; omega
        · have := congrArg Prod.snd hg; simp [Gen.bideg] at this; omega
      · have hh : h = -(2 * (m : ℤ) + 1) := by
          have := congrArg Prod.fst hg; simp [Gen.bideg] at this; omega
        have hq : q = 4 * (m : ℤ) + 4 := by
          have := congrArg Prod.snd hg; simp [Gen.bideg] at this; omega
        rw [hh, hq]; exact Hdeg_odd_upper_eq_bot k m
  · push Not at hex
    exact Hdeg_eq_bot_of_deg_eq_bot k (dualDeg_eq_bot_of_forall_ne k hex)

/-- All nonvanishing cohomology lies in homological degrees `h ≤ 0`. -/
theorem dualNormalizedComplex_cohHLE_zero : (dualNormalizedComplex k).CohHLE 0 :=
  fun _ _ hh => Hdeg_eq_bot_of_deg_eq_bot k (deg_eq_bot_of_h_pos k hh)

/-- All nonvanishing cohomology lies in diagonal degrees `δ = h + q ≥ 0`. -/
theorem dualNormalizedComplex_cohGE_zero : (dualNormalizedComplex k).CohGE 0 := by
  intro m hm
  rw [GComplex.Hδ, iSup_eq_bot]
  exact fun _ => Hdeg_eq_bot_of_deg_eq_bot k (deg_eq_bot_of_delta_neg k (by omega))

/-- For `d : ℕ` and invertible `2`, `H_δ^d` is concentrated in `(d - survivingQ d, survivingQ d)`.
-/
theorem Hδ_nat_eq_Hdeg [Invertible (2 : k)] (d : ℕ) :
    (dualNormalizedComplex k).Hδ (d : ℤ) =
      (dualNormalizedComplex k).Hdeg ((d : ℤ) - survivingQ d) (survivingQ d) := by
  rw [GComplex.Hδ]
  apply le_antisymm
  · refine iSup_le fun h => ?_
    by_cases hh : h = (d : ℤ) - survivingQ d
    · subst hh
      rw [show (d : ℤ) - ((d : ℤ) - survivingQ d) = survivingQ d by ring]
    · rw [Hdeg_eq_bot_of_not_surviving k]
      · exact bot_le
      · rw [isSurvivingBideg_iff_exists_delta]
        rintro ⟨d', hd', hq⟩
        have : d' = d := by omega
        subst this; omega
  · have hq : (d : ℤ) - ((d : ℤ) - survivingQ d) = survivingQ d := by ring
    simpa only [hq] using
      le_iSup (fun h : ℤ => (dualNormalizedComplex k).Hdeg h ((d : ℤ) - h))
        ((d : ℤ) - survivingQ d)

/-- Explicit `k`-linear equivalence `H_δ^d ≃ₗ[k] k` for every `d : ℕ` when `2` is invertible. -/
def HδNatEquiv [Invertible (2 : k)] (d : ℕ) :
    (dualNormalizedComplex k).Hδ (d : ℤ) ≃ₗ[k] k :=
  (LinearEquiv.ofEq _ _ (Hδ_nat_eq_Hdeg k d)).trans <|
    match d with
    | 0 => (hdegCast k (by simp [survivingQ]) (by simp [survivingQ])).trans
        (cohomologyZeroZeroEquiv k)
    | d + 1 =>
      if hpar : d % 2 = 0 then
        (hdegCast k (by simp only [survivingQ]; omega) rfl).trans
          (cohomologyOddEquiv k (d / 2))
      else
        match hm : d / 2 with
        | 0 => (hdegCast k
            (by simp only [survivingQ, hm]; omega)
            (by simp [survivingQ, hm])).trans (cohomologyZeroTwoEquiv k)
        | m + 1 => (hdegCast k
            (by simp only [survivingQ, hm]; omega)
            (by simp only [survivingQ, hm]; omega)).trans (cohomologyEvenPosEquiv k m)

end Complex

/-! ### Complete `finrank` tables over fields of characteristic `≠ 2` -/

open Classical in
/-- Complete bidegree `finrank` table for the normalized Hochschild homology of `k[X]/(X²)` over
any field `k` with `(2 : k) ≠ 0`. -/
theorem finrank_Hdeg_dualNormalized {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (h q : ℤ) :
    Module.finrank k ((dualNormalizedComplex k).Hdeg h q) =
      if IsSurvivingBideg h q then 1 else 0 := by
  let : Invertible (2 : k) := invertibleOfNonzero h2
  split_ifs with hs
  · rcases hs with ⟨rfl, rfl⟩ | ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
    · exact (cohomologyZeroZeroEquiv k).finrank_eq.trans (Module.finrank_self k)
    · exact (cohomologyOddEquiv k m).finrank_eq.trans (Module.finrank_self k)
    · cases m with
      | zero =>
        exact ((hdegCast k (by norm_num) (by norm_num)).trans
          (cohomologyZeroTwoEquiv k)).finrank_eq.trans (Module.finrank_self k)
      | succ m =>
        exact ((hdegCast k (by push_cast; ring) (by push_cast; ring)).trans
          (cohomologyEvenPosEquiv k m)).finrank_eq.trans (Module.finrank_self k)
  · rw [Hdeg_eq_bot_of_not_surviving k hs, finrank_bot]

open Classical in
/-- Complete bidegree `finrank` table in characteristic zero. -/
theorem finrank_Hdeg_dualNormalized_charZero {k : Type} [Field k] [CharZero k] (h q : ℤ) :
    Module.finrank k ((dualNormalizedComplex k).Hdeg h q) =
      if IsSurvivingBideg h q then 1 else 0 :=
  finrank_Hdeg_dualNormalized two_ne_zero h q

/-- Complete diagonal `finrank` table: `dim_k H_δ^m = 1` for `m ≥ 0` and `0` for `m < 0`. -/
theorem finrank_Hδ_dualNormalized {k : Type} [Field k] (h2 : (2 : k) ≠ 0) (m : ℤ) :
    Module.finrank k ((dualNormalizedComplex k).Hδ m) = if 0 ≤ m then 1 else 0 := by
  let : Invertible (2 : k) := invertibleOfNonzero h2
  split_ifs with hm
  · lift m to ℕ using hm
    exact (HδNatEquiv k m).finrank_eq.trans (Module.finrank_self k)
  · rw [dualNormalizedComplex_cohGE_zero k m (by omega), finrank_bot]

end ExoticS4.Hochschild.DualNumbers
