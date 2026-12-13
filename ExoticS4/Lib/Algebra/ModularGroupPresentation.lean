/-
Universal property of `SL₂(ℤ)`, abelianizations `SL₂(ℤ)ᵃᵇ ≃ ℤ/12` and `PSL₂(ℤ)ᵃᵇ ≃ ℤ/6`,
and the Artin 3-strand braid group epimorphism `B₃ → SL₂(ℤ)`.
-/
module

public import ExoticS4.Lib.Algebra.ModularGroupFreeProduct

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal Property of `SL₂(ℤ)`, Abelianizations, and `B₃ → SL₂(ℤ)`

Continuing `ExoticS4.Lib.Algebra.ModularGroupFreeProduct` (supporting the `B₃` / `SL₂(ℤ)`
context of Paper X §2.1–2.2, l.492, l.736):

1. Universal property of `SL₂(ℤ)` (`sl2ZLiftSW`, `sl2ZLift`, `sl2ZLiftOfBraid`).
2. Abelianizations `abelianizationSL2ZEquiv : Abelianization SL2Z ≃* Multiplicative (ZMod 12)`
   and `abelianizationPSL2ZEquiv : Abelianization PSL2Z ≃* Multiplicative (ZMod 6)`.
3. Artin 3-strand braid group `ArtinB3`, Garside half-twist `garsideDelta`,
   `artinB3QuotEquivSL2Z`, and `artinB3QuotCenterEquivPSL2Z`.
-/

@[expose] public noncomputable section

namespace ExoticS4.ModularGroupPresentation

open Matrix Matrix.SpecialLinearGroup Monoid

open scoped MatrixGroups

/-! ### 3. Universal property of `SL₂(ℤ)` (`sl2ZLiftSW`, `sl2ZLift`, `sl2ZLiftOfBraid`) -/

/-- Presentation relations for `⟨s, w | s² = w³, s⁴ = 1⟩` over `Bool` (`false ↦ s`, `true ↦ w`). -/
def sl2ZPresRels : Set (FreeGroup Bool) :=
  {FreeGroup.of false ^ 2 * (FreeGroup.of true ^ 3)⁻¹, FreeGroup.of false ^ 4}

/-- Abstract presented group `⟨s, w | s² = w³, s⁴ = 1⟩`. -/
abbrev SL2ZPres : Type := PresentedGroup sl2ZPresRels

/-- Generator `s` of `SL2ZPres`. -/
def presS : SL2ZPres := PresentedGroup.of false

/-- Generator `w` of `SL2ZPres`. -/
def presW : SL2ZPres := PresentedGroup.of true

lemma presS_sq_eq_presW_cube : presS ^ 2 = presW ^ 3 := by
  apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
  left; rfl

lemma presS_pow_four : presS ^ 4 = 1 := by
  have h : PresentedGroup.mk sl2ZPresRels (FreeGroup.of false ^ 4) = 1 :=
    PresentedGroup.one_of_mem (Or.inr rfl)
  simpa [presS, PresentedGroup.of] using h

lemma presS_sq_mem_center : presS ^ 2 ∈ Subgroup.center SL2ZPres := by
  rw [Subgroup.mem_center_iff]
  intro g
  have hmem : g ∈ Subgroup.centralizer ({presS ^ 2} : Set SL2ZPres) := by
    have htop : Subgroup.closure (Set.range (PresentedGroup.of : Bool → SL2ZPres)) = ⊤ :=
      PresentedGroup.closure_range_of sl2ZPresRels
    have hle : Subgroup.closure (Set.range (PresentedGroup.of : Bool → SL2ZPres)) ≤
        Subgroup.centralizer ({presS ^ 2} : Set SL2ZPres) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨b, rfl⟩
      simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
      rintro _ rfl
      cases b with
      | false =>
        change presS ^ 2 * presS = presS * presS ^ 2
        group
      | true =>
        change presS ^ 2 * presW = presW * presS ^ 2
        rw [presS_sq_eq_presW_cube]
        group
    rw [htop] at hle
    exact hle trivial
  exact (Subgroup.mem_centralizer_iff.mp hmem (presS ^ 2) rfl).symm

/-- Canonical homomorphism `⟨s, w | s² = w³, s⁴ = 1⟩ →* SL₂(ℤ)`. -/
def sl2ZPresToSL2Z : SL2ZPres →* SL2Z :=
  PresentedGroup.toGroup (f := fun b => if b then W else S) <| by
    intro r hr
    rcases hr with rfl | rfl
    · simp [S_sq_eq_W_cube]
    · simp [S_pow_four]

lemma sl2ZPresToSL2Z_presS : sl2ZPresToSL2Z presS = S := by
  simp [sl2ZPresToSL2Z, presS]

lemma sl2ZPresToSL2Z_presW : sl2ZPresToSL2Z presW = W := by
  simp [sl2ZPresToSL2Z, presW]

lemma sl2ZPresToSL2Z_surjective : Function.Surjective sl2ZPresToSL2Z := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← SL2Z_generated_by_S_W, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact ⟨presS, sl2ZPresToSL2Z_presS⟩
  · exact ⟨presW, sl2ZPresToSL2Z_presW⟩

lemma sl2ZPresToSL2Z_injective : Function.Injective sl2ZPresToSL2Z := by
  set Z : Subgroup SL2ZPres := Subgroup.zpowers (presS ^ 2)
  have hZ_center : Z ≤ Subgroup.center SL2ZPres := by
    rw [Subgroup.zpowers_le]
    exact presS_sq_mem_center
  have : Z.Normal := Subgroup.normal_of_le_center hZ_center
  set q : SL2ZPres →* SL2ZPres ⧸ Z := QuotientGroup.mk' Z
  have hqS2 : q presS ^ 2 = 1 := by
    rw [← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact Subgroup.mem_zpowers (presS ^ 2)
  have hqW3 : q presW ^ 3 = 1 := by
    rw [← map_pow, ← presS_sq_eq_presW_cube, map_pow, hqS2]
  set α : Monoid.Coprod C2 C3 →* SL2ZPres ⧸ Z :=
    Monoid.Coprod.lift (zmodHom (q presS) hqS2) (zmodHom (q presW) hqW3)
  set β : PSL2Z →* SL2ZPres ⧸ Z := α.comp psl2ZEquivFreeProduct.toMonoidHom
  have hcomp : β.comp (proj.comp sl2ZPresToSL2Z) = q := by
    have hgen := PresentedGroup.closure_range_of sl2ZPresRels
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨b, rfl⟩
    cases b with
    | false =>
      change β (proj (sl2ZPresToSL2Z presS)) = q presS
      rw [sl2ZPresToSL2Z_presS]
      change α (psl2ZEquivFreeProduct sBar) = q presS
      simp [α, genC2]
    | true =>
      change β (proj (sl2ZPresToSL2Z presW)) = q presW
      rw [sl2ZPresToSL2Z_presW]
      change α (psl2ZEquivFreeProduct wBar) = q presW
      simp [α, genC3]
  rw [injective_iff_map_eq_one]
  intro x hx
  have hqx : q x = 1 := by
    rw [← hcomp]
    simp [hx]
  have hxZ : x ∈ Z := by
    rwa [← QuotientGroup.ker_mk' Z, MonoidHom.mem_ker]
  rcases hxZ with ⟨k, rfl⟩
  dsimp only at hx ⊢
  have hz2 : (presS ^ 2) ^ 2 = 1 := by
    rw [← pow_mul]; exact presS_pow_four
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : m + m = 2 * m := by ring
    rw [h2, zpow_mul, zpow_two, ← sq, hz2, one_zpow]
  · have hodd : (presS ^ 2) ^ (2 * m + 1) = presS ^ 2 := by
      rw [zpow_add, zpow_mul, zpow_two, ← sq, hz2, one_zpow, zpow_one, one_mul]
    rw [hodd] at hx
    rw [map_pow, sl2ZPresToSL2Z_presS, S_sq] at hx
    exact absurd hx.symm one_ne_neg_one_SL2Z

/-- Presentation isomorphism `⟨s, w | s² = w³, s⁴ = 1⟩ ≃* SL₂(ℤ)`. -/
def sl2ZPresEquivSL2Z : SL2ZPres ≃* SL2Z :=
  MulEquiv.ofBijective sl2ZPresToSL2Z ⟨sl2ZPresToSL2Z_injective, sl2ZPresToSL2Z_surjective⟩

lemma sl2Z_hom_ext_SW {G : Type*} [Group G] {φ ψ : SL2Z →* G}
    (hS : φ S = ψ S) (hW : φ W = ψ W) : φ = ψ := by
  apply MonoidHom.eq_of_eqOn_dense SL2Z_generated_by_S_W
  intro x hx
  rcases hx with rfl | rfl
  · exact hS
  · exact hW

lemma sl2Z_hom_ext_SU {G : Type*} [Group G] {φ ψ : SL2Z →* G}
    (hS : φ S = ψ S) (hU : φ U = ψ U) : φ = ψ := by
  apply MonoidHom.eq_of_eqOn_dense SL2Z_generated_by_S_U
  intro x hx
  rcases hx with rfl | rfl
  · exact hS
  · exact hU

lemma sl2Z_hom_ext_AB {G : Type*} [Group G] {φ ψ : SL2Z →* G}
    (hA : φ A = ψ A) (hB : φ B = ψ B) : φ = ψ := by
  apply MonoidHom.eq_of_eqOn_dense SL2Z_generated_by_A_B
  intro x hx
  rcases hx with rfl | rfl
  · exact hA
  · exact hB

/-- Universal property of `SL₂(ℤ)` on generators `S` and `W = T * S`:
given `s, w : G` with `s ^ 2 = w ^ 3` and `s ^ 4 = 1`, there is a unique homomorphism
`φ : SL2Z →* G` with `φ S = s` and `φ W = w`. -/
def sl2ZLiftSW {G : Type*} [Group G] (s w : G) (h23 : s ^ 2 = w ^ 3) (h4 : s ^ 4 = 1) :
    SL2Z →* G :=
  (PresentedGroup.toGroup (rels := sl2ZPresRels) (f := fun b => if b then w else s) <| by
    intro r hr
    rcases hr with rfl | rfl
    · simp [h23]
    · simp [h4]).comp sl2ZPresEquivSL2Z.symm.toMonoidHom

@[simp]
lemma sl2ZLiftSW_S {G : Type*} [Group G] (s w : G) (h23 : s ^ 2 = w ^ 3) (h4 : s ^ 4 = 1) :
    sl2ZLiftSW s w h23 h4 S = s := by
  have h : sl2ZPresEquivSL2Z.symm S = presS := by
    apply sl2ZPresEquivSL2Z.injective
    rw [MulEquiv.apply_symm_apply]
    exact sl2ZPresToSL2Z_presS.symm
  simp [sl2ZLiftSW, h, presS]

@[simp]
lemma sl2ZLiftSW_W {G : Type*} [Group G] (s w : G) (h23 : s ^ 2 = w ^ 3) (h4 : s ^ 4 = 1) :
    sl2ZLiftSW s w h23 h4 W = w := by
  have h : sl2ZPresEquivSL2Z.symm W = presW := by
    apply sl2ZPresEquivSL2Z.injective
    rw [MulEquiv.apply_symm_apply]
    exact sl2ZPresToSL2Z_presW.symm
  simp [sl2ZLiftSW, h, presW]

lemma sl2ZLiftSW_unique {G : Type*} [Group G] (s w : G) (h23 : s ^ 2 = w ^ 3) (h4 : s ^ 4 = 1)
    {φ : SL2Z →* G} (hS : φ S = s) (hW : φ W = w) : φ = sl2ZLiftSW s w h23 h4 :=
  sl2Z_hom_ext_SW (by simp [hS]) (by simp [hW])

/-- Universal property of `SL₂(ℤ)` on generators `S` and `U = S * T`:
given `s, u : G` with `s ^ 2 = u ^ 3` and `s ^ 4 = 1`, there is a unique homomorphism
`φ : SL2Z →* G` with `φ S = s` and `φ U = u`. -/
def sl2ZLift {G : Type*} [Group G] (s u : G) (h23 : s ^ 2 = u ^ 3) (h4 : s ^ 4 = 1) :
    SL2Z →* G :=
  sl2ZLiftSW s (s⁻¹ * u * s) (by
    calc
      s ^ 2 = s⁻¹ * s ^ 2 * s := by group
      _ = s⁻¹ * u ^ 3 * s := by rw [h23]
      _ = (s⁻¹ * u * s) ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; group) h4

@[simp]
lemma sl2ZLift_S {G : Type*} [Group G] (s u : G) (h23 : s ^ 2 = u ^ 3) (h4 : s ^ 4 = 1) :
    sl2ZLift s u h23 h4 S = s :=
  sl2ZLiftSW_S _ _ _ _

@[simp]
lemma sl2ZLift_U {G : Type*} [Group G] (s u : G) (h23 : s ^ 2 = u ^ 3) (h4 : s ^ 4 = 1) :
    sl2ZLift s u h23 h4 U = u := by
  rw [U_eq_S_mul_W_mul_S_inv, map_mul, map_mul, map_inv, sl2ZLift, sl2ZLiftSW_S, sl2ZLiftSW_W]
  group

lemma sl2ZLift_unique {G : Type*} [Group G] (s u : G) (h23 : s ^ 2 = u ^ 3) (h4 : s ^ 4 = 1)
    {φ : SL2Z →* G} (hS : φ S = s) (hU : φ U = u) : φ = sl2ZLift s u h23 h4 :=
  sl2Z_hom_ext_SU (by simp [hS]) (by simp [hU])

/-- Universal property of `SL₂(ℤ)` on braid generators `A = [[1, 1], [0, 1]]` and
`B = [[1, 0], [-1, 1]]`: given `a, b : G` satisfying `a * b * a = b * a * b` and
`(a * b * a) ^ 4 = 1`, there is a unique homomorphism `φ : SL2Z →* G` with `φ A = a` and
`φ B = b`. -/
def sl2ZLiftOfBraid {G : Type*} [Group G] (a b : G)
    (hbraid : a * b * a = b * a * b) (h4 : (a * b * a) ^ 4 = 1) : SL2Z →* G :=
  sl2ZLiftSW (a * b * a)⁻¹ (a * b)⁻¹ (by
    rw [inv_pow, inv_pow]
    congr 1
    calc
      (a * b * a) ^ 2 = (a * b * a) * (a * b * a) := sq _
      _ = (a * b * a) * (b * a * b) := by rw [hbraid]
      _ = (a * b) ^ 3 := by rw [pow_succ, sq]; group)
    (by rw [inv_pow, h4, inv_one])

@[simp]
lemma sl2ZLiftOfBraid_A {G : Type*} [Group G] (a b : G)
    (hbraid : a * b * a = b * a * b) (h4 : (a * b * a) ^ 4 = 1) :
    sl2ZLiftOfBraid a b hbraid h4 A = a := by
  rw [A_eq_W_mul_S_inv, map_mul, map_inv, sl2ZLiftOfBraid, sl2ZLiftSW_W, sl2ZLiftSW_S]
  group

@[simp]
lemma sl2ZLiftOfBraid_B {G : Type*} [Group G] (a b : G)
    (hbraid : a * b * a = b * a * b) (h4 : (a * b * a) ^ 4 = 1) :
    sl2ZLiftOfBraid a b hbraid h4 B = b := by
  rw [B_eq_S_inv_mul_W, map_mul, map_inv, sl2ZLiftOfBraid, sl2ZLiftSW_S, sl2ZLiftSW_W, inv_inv,
    hbraid]
  group

lemma sl2ZLiftOfBraid_unique {G : Type*} [Group G] (a b : G)
    (hbraid : a * b * a = b * a * b) (h4 : (a * b * a) ^ 4 = 1)
    {φ : SL2Z →* G} (hA : φ A = a) (hB : φ B = b) : φ = sl2ZLiftOfBraid a b hbraid h4 :=
  sl2Z_hom_ext_AB (by simp [hA]) (by simp [hB])

/-! ### 4. Abelianizations `SL₂(ℤ)ᵃᵇ ≃* ℤ/12` and `PSL₂(ℤ)ᵃᵇ ≃* ℤ/6` -/

/-- Canonical character `SL₂(ℤ) →* Multiplicative (ZMod 12)` sending
`T ↦ 1`, `S ↦ -3 = 9`, `U, W ↦ -2 = 10`, `-1 ↦ 6`. -/
def sl2ZToZMod12 : SL2Z →* Multiplicative (ZMod 12) :=
  sl2ZLiftSW (Multiplicative.ofAdd (9 : ZMod 12)) (Multiplicative.ofAdd (10 : ZMod 12))
    (by decide) (by decide)

@[simp]
lemma sl2ZToZMod12_S : sl2ZToZMod12 S = Multiplicative.ofAdd (9 : ZMod 12) :=
  sl2ZLiftSW_S _ _ _ _

@[simp]
lemma sl2ZToZMod12_W : sl2ZToZMod12 W = Multiplicative.ofAdd (10 : ZMod 12) :=
  sl2ZLiftSW_W _ _ _ _

@[simp]
lemma sl2ZToZMod12_T : sl2ZToZMod12 T = Multiplicative.ofAdd (1 : ZMod 12) := by
  rw [T_eq_W_mul_S_inv, map_mul, map_inv, sl2ZToZMod12_W, sl2ZToZMod12_S]
  decide

@[simp]
lemma sl2ZToZMod12_U : sl2ZToZMod12 U = Multiplicative.ofAdd (10 : ZMod 12) := by
  rw [U, map_mul, sl2ZToZMod12_S, sl2ZToZMod12_T]
  decide

@[simp]
lemma sl2ZToZMod12_neg_one : sl2ZToZMod12 (-1) = Multiplicative.ofAdd (6 : ZMod 12) := by
  rw [← S_sq, map_pow, sl2ZToZMod12_S]
  decide

@[simp]
lemma sl2ZToZMod12_A : sl2ZToZMod12 A = Multiplicative.ofAdd (1 : ZMod 12) :=
  sl2ZToZMod12_T

@[simp]
lemma sl2ZToZMod12_B : sl2ZToZMod12 B = Multiplicative.ofAdd (1 : ZMod 12) := by
  rw [B_eq_S_inv_mul_W, map_mul, map_inv, sl2ZToZMod12_S, sl2ZToZMod12_W]
  decide

lemma ab_T_pow_twelve : (Group.Abelianization.of T) ^ 12 = 1 := by
  set t := Group.Abelianization.of T
  set s := Group.Abelianization.of S
  set w := Group.Abelianization.of W
  have hw : w = t * s := by simp [w, t, s, W]
  have h23 : s ^ 2 = w ^ 3 := by
    rw [← map_pow, ← map_pow, S_sq_eq_W_cube]
  have h4 : s ^ 4 = 1 := by
    rw [← map_pow, S_pow_four, map_one]
  have hts : t ^ 3 * s = 1 := by
    rw [hw, mul_pow] at h23
    have h1 := congr_arg (· * (s ^ 2)⁻¹) h23
    simpa [pow_succ, mul_assoc] using h1.symm
  have h12 : (t ^ 3 * s) ^ 4 = 1 := by rw [hts, one_pow]
  rw [mul_pow, ← pow_mul, h4, mul_one] at h12
  exact h12

/-- The abelianization of `SL₂(ℤ)` is isomorphic to `ℤ/12` (sending `[T] ↦ 1`). -/
def abelianizationSL2ZEquiv : Group.Abelianization SL2Z ≃* Multiplicative (ZMod 12) :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift sl2ZToZMod12)
    (zmodHom (Group.Abelianization.of T) ab_T_pow_twelve)
    (by
      apply Group.Abelianization.hom_ext
      apply sl2Z_hom_ext_SW
      · change zmodHom (Group.Abelianization.of T) ab_T_pow_twelve (sl2ZToZMod12 S) =
          Group.Abelianization.of S
        rw [sl2ZToZMod12_S]
        have hval : zmodHom (Group.Abelianization.of T) ab_T_pow_twelve
            (Multiplicative.ofAdd (9 : ZMod 12)) = (Group.Abelianization.of T) ^ 9 := by
          simpa using zmodHom_ofAdd_natCast (Group.Abelianization.of T) ab_T_pow_twelve 9
        rw [hval]
        set t := Group.Abelianization.of T
        set s := Group.Abelianization.of S
        have h23 : s ^ 2 = (t * s) ^ 3 := by
          rw [← map_mul, ← map_pow, ← map_pow, ← W, S_sq_eq_W_cube]
        rw [mul_pow] at h23
        have hts : t ^ 3 * s = 1 := by
          have h1 := congr_arg (· * (s ^ 2)⁻¹) h23
          simpa [pow_succ, mul_assoc] using h1.symm
        calc
          t ^ 9 = t ^ 9 * (t ^ 3 * s) := by rw [hts, mul_one]
          _ = t ^ 12 * s := by rw [← mul_assoc, ← pow_add]
          _ = s := by rw [ab_T_pow_twelve, one_mul]
      · change zmodHom (Group.Abelianization.of T) ab_T_pow_twelve (sl2ZToZMod12 W) =
          Group.Abelianization.of W
        rw [sl2ZToZMod12_W]
        have hval : zmodHom (Group.Abelianization.of T) ab_T_pow_twelve
            (Multiplicative.ofAdd (10 : ZMod 12)) = (Group.Abelianization.of T) ^ 10 := by
          simpa using zmodHom_ofAdd_natCast (Group.Abelianization.of T) ab_T_pow_twelve 10
        rw [hval]
        set t := Group.Abelianization.of T
        set s := Group.Abelianization.of S
        have h23 : s ^ 2 = (t * s) ^ 3 := by
          rw [← map_mul, ← map_pow, ← map_pow, ← W, S_sq_eq_W_cube]
        rw [mul_pow] at h23
        have hts : t ^ 3 * s = 1 := by
          have h1 := congr_arg (· * (s ^ 2)⁻¹) h23
          simpa [pow_succ, mul_assoc] using h1.symm
        calc
          t ^ 10 = t ^ 9 * t := by rw [pow_succ]
          _ = t ^ 9 * (t ^ 3 * s) * t := by rw [hts, mul_one]
          _ = t ^ 12 * (t * s) := by
            rw [← mul_assoc (t ^ 9), ← pow_add, mul_assoc (t ^ 12), mul_comm s t]
          _ = t * s := by rw [ab_T_pow_twelve, one_mul]
          _ = Group.Abelianization.of W := by simp [t, s, W])
    (by
      apply zmodHom_ext
      simp)

@[simp]
lemma abelianizationSL2ZEquiv_of_T :
    abelianizationSL2ZEquiv (Group.Abelianization.of T) = Multiplicative.ofAdd (1 : ZMod 12) :=
  sl2ZToZMod12_T

@[simp]
lemma abelianizationSL2ZEquiv_of_S :
    abelianizationSL2ZEquiv (Group.Abelianization.of S) = Multiplicative.ofAdd (9 : ZMod 12) :=
  sl2ZToZMod12_S

@[simp]
lemma abelianizationSL2ZEquiv_of_W :
    abelianizationSL2ZEquiv (Group.Abelianization.of W) = Multiplicative.ofAdd (10 : ZMod 12) :=
  sl2ZToZMod12_W

@[simp]
lemma abelianizationSL2ZEquiv_of_neg_one :
    abelianizationSL2ZEquiv (Group.Abelianization.of (-1 : SL2Z)) =
      Multiplicative.ofAdd (6 : ZMod 12) :=
  sl2ZToZMod12_neg_one

/-- Canonical character `PSL₂(ℤ) →* Multiplicative (ZMod 6)` sending
`proj T ↦ 1`, `sBar ↦ 3`, `wBar ↦ 4 = -2`. -/
def psl2ZToZMod6 : PSL2Z →* Multiplicative (ZMod 6) :=
  (Monoid.Coprod.lift
    (zmodHom (Multiplicative.ofAdd (3 : ZMod 6)) (by decide))
    (zmodHom (Multiplicative.ofAdd (4 : ZMod 6)) (by decide))).comp
    psl2ZEquivFreeProduct.toMonoidHom

@[simp]
lemma psl2ZToZMod6_sBar : psl2ZToZMod6 sBar = Multiplicative.ofAdd (3 : ZMod 6) := by
  simp [psl2ZToZMod6, genC2]

@[simp]
lemma psl2ZToZMod6_wBar : psl2ZToZMod6 wBar = Multiplicative.ofAdd (4 : ZMod 6) := by
  simp [psl2ZToZMod6, genC3]

@[simp]
lemma psl2ZToZMod6_proj_T : psl2ZToZMod6 (proj T) = Multiplicative.ofAdd (1 : ZMod 6) := by
  rw [T_eq_W_mul_S_inv, map_mul, map_inv, map_mul, map_inv]
  change psl2ZToZMod6 wBar * (psl2ZToZMod6 sBar)⁻¹ = _
  rw [psl2ZToZMod6_wBar, psl2ZToZMod6_sBar]
  decide

lemma ab_tBar_pow_six : (Group.Abelianization.of (proj T)) ^ 6 = 1 := by
  have ht : Group.Abelianization.of (proj T) =
      Group.Abelianization.of wBar * (Group.Abelianization.of sBar)⁻¹ := by
    rw [T_eq_W_mul_S_inv, map_mul, map_inv, map_mul, map_inv]; rfl
  rw [ht, mul_pow, inv_pow, ← map_pow, ← map_pow]
  have hw6 : wBar ^ 6 = 1 := by
    have h : wBar ^ 6 = (wBar ^ 3) ^ 2 := by rw [← pow_mul]
    rw [h, wBar_cube, one_pow]
  have hs6 : sBar ^ 6 = 1 := by
    have h : sBar ^ 6 = (sBar ^ 2) ^ 3 := by rw [← pow_mul]
    rw [h, sBar_sq, one_pow]
  rw [hw6, hs6, map_one, inv_one, one_mul]

/-- The abelianization of `PSL₂(ℤ)` is isomorphic to `ℤ/6` (sending `[proj T] ↦ 1`). -/
def abelianizationPSL2ZEquiv : Group.Abelianization PSL2Z ≃* Multiplicative (ZMod 6) :=
  MonoidHom.toMulEquiv
    (Group.Abelianization.lift psl2ZToZMod6)
    (zmodHom (Group.Abelianization.of (proj T)) ab_tBar_pow_six)
    (by
      apply Group.Abelianization.hom_ext
      apply MonoidHom.ext
      intro y
      rcases proj_surjective y with ⟨g, rfl⟩
      have hcomp :
          ((zmodHom (Group.Abelianization.of (proj T)) ab_tBar_pow_six).comp
            (Group.Abelianization.lift psl2ZToZMod6)).comp
            (Group.Abelianization.of.comp proj) =
          Group.Abelianization.of.comp proj := by
        apply sl2Z_hom_ext_SW
        · change zmodHom (Group.Abelianization.of (proj T)) ab_tBar_pow_six
            (psl2ZToZMod6 sBar) = Group.Abelianization.of sBar
          rw [psl2ZToZMod6_sBar]
          have hval : zmodHom (Group.Abelianization.of (proj T)) ab_tBar_pow_six
              (Multiplicative.ofAdd (3 : ZMod 6)) = (Group.Abelianization.of (proj T)) ^ 3 := by
            simpa using zmodHom_ofAdd_natCast (Group.Abelianization.of (proj T)) ab_tBar_pow_six 3
          rw [hval]
          have ht : Group.Abelianization.of (proj T) =
              Group.Abelianization.of wBar * (Group.Abelianization.of sBar)⁻¹ := by
            rw [T_eq_W_mul_S_inv, map_mul, map_inv, map_mul, map_inv]; rfl
          rw [ht, mul_pow, inv_pow, ← map_pow, ← map_pow, wBar_cube, map_one, one_mul]
          have hs3 : sBar ^ 3 = sBar := by rw [pow_succ, sBar_sq, one_mul]
          have hsinv : sBar⁻¹ = sBar := inv_eq_of_mul_eq_one_right (by simpa [sq] using sBar_sq)
          rw [hs3, ← map_inv, hsinv]
        · change zmodHom (Group.Abelianization.of (proj T)) ab_tBar_pow_six
            (psl2ZToZMod6 wBar) = Group.Abelianization.of wBar
          rw [psl2ZToZMod6_wBar]
          have hval : zmodHom (Group.Abelianization.of (proj T)) ab_tBar_pow_six
              (Multiplicative.ofAdd (4 : ZMod 6)) = (Group.Abelianization.of (proj T)) ^ 4 := by
            simpa using zmodHom_ofAdd_natCast (Group.Abelianization.of (proj T)) ab_tBar_pow_six 4
          rw [hval]
          have ht : Group.Abelianization.of (proj T) =
              Group.Abelianization.of wBar * (Group.Abelianization.of sBar)⁻¹ := by
            rw [T_eq_W_mul_S_inv, map_mul, map_inv, map_mul, map_inv]; rfl
          rw [ht, mul_pow, inv_pow, ← map_pow, ← map_pow]
          have hw4 : wBar ^ 4 = wBar := by rw [pow_succ, wBar_cube, one_mul]
          have hs4 : sBar ^ 4 = 1 := by
            have h : sBar ^ 4 = (sBar ^ 2) ^ 2 := by rw [← pow_mul]
            rw [h, sBar_sq, one_pow]
          rw [hw4, hs4, map_one, inv_one, mul_one]
      exact DFunLike.congr_fun hcomp g)
    (by
      apply zmodHom_ext
      simp)

@[simp]
lemma abelianizationPSL2ZEquiv_of_T :
    abelianizationPSL2ZEquiv (Group.Abelianization.of (proj T)) =
      Multiplicative.ofAdd (1 : ZMod 6) :=
  psl2ZToZMod6_proj_T

@[simp]
lemma abelianizationPSL2ZEquiv_of_sBar :
    abelianizationPSL2ZEquiv (Group.Abelianization.of sBar) =
      Multiplicative.ofAdd (3 : ZMod 6) :=
  psl2ZToZMod6_sBar

@[simp]
lemma abelianizationPSL2ZEquiv_of_wBar :
    abelianizationPSL2ZEquiv (Group.Abelianization.of wBar) =
      Multiplicative.ofAdd (4 : ZMod 6) :=
  psl2ZToZMod6_wBar

/-! ### 5. Artin 3-strand braid group `B₃` and exact epimorphism `B₃ → SL₂(ℤ)` -/

/-- The single Artin braid relator `σ₁ σ₂ σ₁ (σ₂ σ₁ σ₂)⁻¹` in `FreeGroup (Fin 2)`. -/
def artinB3Rel : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
    (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹

/-- The 3-strand Artin braid group `B₃ = ⟨σ₁, σ₂ | σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂⟩`. -/
abbrev ArtinB3 : Type := PresentedGroup ({artinB3Rel} : Set (FreeGroup (Fin 2)))

/-- First Artin braid generator `σ₁ ∈ B₃`. -/
def sigma1 : ArtinB3 := PresentedGroup.of (0 : Fin 2)

/-- Second Artin braid generator `σ₂ ∈ B₃`. -/
def sigma2 : ArtinB3 := PresentedGroup.of (1 : Fin 2)

/-- The Artin braid relation `σ₁ σ₂ σ₁ = σ₂ σ₁ σ₂` in `B₃`. -/
theorem braid_rel : sigma1 * sigma2 * sigma1 = sigma2 * sigma1 * sigma2 := by
  apply PresentedGroup.mk_eq_mk_of_mul_inv_mem
  rfl

/-- The Garside half-twist `Δ = σ₁ σ₂ σ₁ ∈ B₃`. -/
def garsideDelta : ArtinB3 := sigma1 * sigma2 * sigma1

lemma garsideDelta_eq_alt : garsideDelta = sigma2 * sigma1 * sigma2 :=
  braid_rel

/-- `Δ² = (σ₁ σ₂)³` in `B₃`. -/
theorem garsideDelta_sq_eq_cube : garsideDelta ^ 2 = (sigma1 * sigma2) ^ 3 := by
  calc
    garsideDelta ^ 2 = (sigma1 * sigma2 * sigma1) * (sigma1 * sigma2 * sigma1) := sq _
    _ = (sigma1 * sigma2 * sigma1) * (sigma2 * sigma1 * sigma2) := by rw [braid_rel]
    _ = (sigma1 * sigma2) ^ 3 := by rw [pow_succ, sq]; group

lemma garsideDelta_mul_sigma1 : garsideDelta * sigma1 = sigma2 * garsideDelta := by
  calc
    garsideDelta * sigma1 = (sigma2 * sigma1 * sigma2) * sigma1 := by rw [garsideDelta_eq_alt]
    _ = sigma2 * (sigma1 * sigma2 * sigma1) := by group
    _ = sigma2 * garsideDelta := rfl

lemma garsideDelta_mul_sigma2 : garsideDelta * sigma2 = sigma1 * garsideDelta := by
  calc
    garsideDelta * sigma2 = (sigma1 * sigma2 * sigma1) * sigma2 := rfl
    _ = sigma1 * (sigma2 * sigma1 * sigma2) := by group
    _ = sigma1 * garsideDelta := by rw [garsideDelta_eq_alt]

lemma garsideDelta_sq_mul_sigma1 : garsideDelta ^ 2 * sigma1 = sigma1 * garsideDelta ^ 2 := by
  rw [sq, mul_assoc, garsideDelta_mul_sigma1, ← mul_assoc, garsideDelta_mul_sigma2, mul_assoc]

lemma garsideDelta_sq_mul_sigma2 : garsideDelta ^ 2 * sigma2 = sigma2 * garsideDelta ^ 2 := by
  rw [sq, mul_assoc, garsideDelta_mul_sigma2, ← mul_assoc, garsideDelta_mul_sigma1, mul_assoc]

/-- The full twist `Δ² = (σ₁ σ₂)³` lies in the center of `B₃`. -/
theorem garsideDelta_sq_mem_center : garsideDelta ^ 2 ∈ Subgroup.center ArtinB3 := by
  rw [Subgroup.mem_center_iff]
  intro g
  have hmem : g ∈ Subgroup.centralizer ({garsideDelta ^ 2} : Set ArtinB3) := by
    have htop := PresentedGroup.closure_range_of ({artinB3Rel} : Set (FreeGroup (Fin 2)))
    have hle : Subgroup.closure
        (Set.range (PresentedGroup.of : Fin 2 → ArtinB3)) ≤
        Subgroup.centralizer ({garsideDelta ^ 2} : Set ArtinB3) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
      rintro _ rfl
      fin_cases i
      · exact garsideDelta_sq_mul_sigma1
      · exact garsideDelta_sq_mul_sigma2
    rw [htop] at hle
    exact hle trivial
  exact (Subgroup.mem_centralizer_iff.mp hmem (garsideDelta ^ 2) rfl).symm

/-- `Δ⁴` lies in the center of `B₃`. -/
theorem garsideDelta_pow_four_mem_center : garsideDelta ^ 4 ∈ Subgroup.center ArtinB3 := by
  have h : garsideDelta ^ 4 = (garsideDelta ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h]
  exact Subgroup.pow_mem _ garsideDelta_sq_mem_center 2

instance normal_zpowers_garsideDelta_sq : (Subgroup.zpowers (garsideDelta ^ 2)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr garsideDelta_sq_mem_center)

instance normal_zpowers_garsideDelta_pow_four : (Subgroup.zpowers (garsideDelta ^ 4)).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr garsideDelta_pow_four_mem_center)

lemma artinB3_hom_ext {G : Type*} [Group G] {φ ψ : ArtinB3 →* G}
    (h1 : φ sigma1 = ψ sigma1) (h2 : φ sigma2 = ψ sigma2) : φ = ψ := by
  apply MonoidHom.eq_of_eqOn_dense
    (PresentedGroup.closure_range_of ({artinB3Rel} : Set (FreeGroup (Fin 2))))
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact h1
  · exact h2

/-- Canonical homomorphism `B₃ →* SL₂(ℤ)` sending `σ₁ ↦ A = [[1, 1], [0, 1]]` and
`σ₂ ↦ B = [[1, 0], [-1, 1]]`. -/
def artinB3ToSL2Z : ArtinB3 →* SL2Z :=
  PresentedGroup.toGroup (f := fun i : Fin 2 => if i = 0 then A else B) <| by
    intro r hr
    rcases hr with rfl
    simp [artinB3Rel, braid_rel_SL2Z]

@[simp]
lemma artinB3ToSL2Z_sigma1 : artinB3ToSL2Z sigma1 = A := by
  simp [artinB3ToSL2Z, sigma1]

@[simp]
lemma artinB3ToSL2Z_sigma2 : artinB3ToSL2Z sigma2 = B := by
  simp [artinB3ToSL2Z, sigma2]

@[simp]
lemma artinB3ToSL2Z_garsideDelta : artinB3ToSL2Z garsideDelta = S⁻¹ := by
  simp [garsideDelta, A_mul_B_mul_A_eq_S_inv]

@[simp]
lemma artinB3ToSL2Z_garsideDelta_sq : artinB3ToSL2Z (garsideDelta ^ 2) = -1 := by
  rw [map_pow, artinB3ToSL2Z_garsideDelta, inv_pow, S_sq, inv_neg, inv_one]

@[simp]
lemma artinB3ToSL2Z_garsideDelta_pow_four : artinB3ToSL2Z (garsideDelta ^ 4) = 1 := by
  have h : garsideDelta ^ 4 = (garsideDelta ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h, map_pow, artinB3ToSL2Z_garsideDelta_sq, neg_one_sq_SL2Z]

lemma artinB3ToSL2Z_surjective : Function.Surjective artinB3ToSL2Z := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← SL2Z_generated_by_A_B, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · exact ⟨sigma1, artinB3ToSL2Z_sigma1⟩
  · exact ⟨sigma2, artinB3ToSL2Z_sigma2⟩

/-- Inverse homomorphism `SL₂(ℤ) →* B₃ / ⟨Δ⁴⟩` constructed via `sl2ZLiftOfBraid`. -/
def sl2ZToArtinB3Quot4 : SL2Z →* ArtinB3 ⧸ Subgroup.zpowers (garsideDelta ^ 4) :=
  sl2ZLiftOfBraid
    (QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 4)) sigma1)
    (QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 4)) sigma2)
    (by simp only [← map_mul, braid_rel])
    (by
      rw [← map_mul, ← map_mul, ← map_pow]
      change QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 4)) (garsideDelta ^ 4) = 1
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact Subgroup.mem_zpowers _)

/-- The canonical epimorphism `B₃ →* SL₂(ℤ)` is surjective with exact kernel `⟨Δ⁴⟩`. -/
theorem artinB3ToSL2Z_surjective_ker :
    Function.Surjective artinB3ToSL2Z ∧
      artinB3ToSL2Z.ker = Subgroup.zpowers (garsideDelta ^ 4) := by
  refine ⟨artinB3ToSL2Z_surjective, le_antisymm ?_ ?_⟩
  · have hcomp :
        sl2ZToArtinB3Quot4.comp artinB3ToSL2Z =
          QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 4)) := by
      apply artinB3_hom_ext
      · simp [sl2ZToArtinB3Quot4]
      · simp [sl2ZToArtinB3Quot4]
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hq : QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 4)) x = 1 := by
      rw [← hcomp]
      simp [hx]
    rwa [← QuotientGroup.ker_mk' (Subgroup.zpowers (garsideDelta ^ 4)), MonoidHom.mem_ker]
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    exact artinB3ToSL2Z_garsideDelta_pow_four

/-- Exact quotient isomorphism `B₃ / ⟨Δ⁴⟩ ≃* SL₂(ℤ)`. -/
def artinB3QuotEquivSL2Z : ArtinB3 ⧸ Subgroup.zpowers (garsideDelta ^ 4) ≃* SL2Z :=
  MonoidHom.toMulEquiv
    (QuotientGroup.lift (Subgroup.zpowers (garsideDelta ^ 4)) artinB3ToSL2Z <| by
      intro x hx
      rw [artinB3ToSL2Z_surjective_ker.2]
      exact hx)
    sl2ZToArtinB3Quot4
    (by
      apply QuotientGroup.monoidHom_ext
      apply artinB3_hom_ext
      · simp [sl2ZToArtinB3Quot4]
      · simp [sl2ZToArtinB3Quot4])
    (by
      apply sl2Z_hom_ext_AB
      · simp [sl2ZToArtinB3Quot4]
      · simp [sl2ZToArtinB3Quot4])

/-- Canonical epimorphism `B₃ →* PSL₂(ℤ)`. -/
def artinB3ToPSL2Z : ArtinB3 →* PSL2Z :=
  proj.comp artinB3ToSL2Z

lemma artinB3ToPSL2Z_surjective : Function.Surjective artinB3ToPSL2Z :=
  proj_surjective.comp artinB3ToSL2Z_surjective

/-- Inverse homomorphism `PSL₂(ℤ) →* B₃ / ⟨Δ²⟩` via `PSL₂(ℤ) ≃* (ℤ/2) ∗ (ℤ/3)`. -/
def psl2ZToArtinB3Quot2 : PSL2Z →* ArtinB3 ⧸ Subgroup.zpowers (garsideDelta ^ 2) :=
  let q := QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 2))
  (Monoid.Coprod.lift
    (zmodHom (q garsideDelta)⁻¹ (by
      rw [inv_pow, ← map_pow, inv_eq_one, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact Subgroup.mem_zpowers _))
    (zmodHom (q (sigma1 * sigma2))⁻¹ (by
      rw [inv_pow, ← map_pow, ← garsideDelta_sq_eq_cube, inv_eq_one, ← MonoidHom.mem_ker,
        QuotientGroup.ker_mk']
      exact Subgroup.mem_zpowers _))).comp psl2ZEquivFreeProduct.toMonoidHom

@[simp]
lemma psl2ZToArtinB3Quot2_sBar :
    psl2ZToArtinB3Quot2 sBar =
      (QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 2)) garsideDelta)⁻¹ := by
  simp [psl2ZToArtinB3Quot2, genC2]

@[simp]
lemma psl2ZToArtinB3Quot2_wBar :
    psl2ZToArtinB3Quot2 wBar =
      (QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 2)) (sigma1 * sigma2))⁻¹ := by
  simp [psl2ZToArtinB3Quot2, genC3]

private lemma psl2ZToArtinB3Quot2_comp :
    psl2ZToArtinB3Quot2.comp artinB3ToPSL2Z =
      QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 2)) := by
  apply artinB3_hom_ext
  · simp only [MonoidHom.comp_apply, artinB3ToPSL2Z, artinB3ToSL2Z_sigma1]
    rw [A_eq_W_mul_S_inv, map_mul, map_inv, map_mul, map_inv]
    change psl2ZToArtinB3Quot2 wBar * (psl2ZToArtinB3Quot2 sBar)⁻¹ = _
    rw [psl2ZToArtinB3Quot2_wBar, psl2ZToArtinB3Quot2_sBar, inv_inv, ← map_inv, ← map_mul]
    congr 1
    dsimp [garsideDelta]
    group
  · simp only [MonoidHom.comp_apply, artinB3ToPSL2Z, artinB3ToSL2Z_sigma2]
    rw [B_eq_S_inv_mul_W, map_mul, map_inv, map_mul, map_inv]
    change (psl2ZToArtinB3Quot2 sBar)⁻¹ * psl2ZToArtinB3Quot2 wBar = _
    rw [psl2ZToArtinB3Quot2_sBar, psl2ZToArtinB3Quot2_wBar, inv_inv, ← map_inv, ← map_mul]
    congr 1
    have h : garsideDelta * (sigma1 * sigma2)⁻¹ = sigma2 := by
      rw [garsideDelta_eq_alt]
      group
    exact h

/-- The canonical epimorphism `B₃ →* PSL₂(ℤ)` is surjective with exact kernel `⟨Δ²⟩`. -/
theorem ker_artinB3ToPSL2Z : artinB3ToPSL2Z.ker = Subgroup.zpowers (garsideDelta ^ 2) := by
  apply le_antisymm
  · intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hq : QuotientGroup.mk' (Subgroup.zpowers (garsideDelta ^ 2)) x = 1 := by
      rw [← psl2ZToArtinB3Quot2_comp]
      simp [hx]
    rwa [← QuotientGroup.ker_mk' (Subgroup.zpowers (garsideDelta ^ 2)), MonoidHom.mem_ker]
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    simp [artinB3ToPSL2Z, proj_neg_one]

/-- Exact quotient isomorphism `B₃ / ⟨Δ²⟩ ≃* PSL₂(ℤ)`. -/
def artinB3QuotCenterEquivPSL2Z : ArtinB3 ⧸ Subgroup.zpowers (garsideDelta ^ 2) ≃* PSL2Z :=
  MonoidHom.toMulEquiv
    (QuotientGroup.lift (Subgroup.zpowers (garsideDelta ^ 2)) artinB3ToPSL2Z <| by
      intro x hx
      rw [ker_artinB3ToPSL2Z]
      exact hx)
    psl2ZToArtinB3Quot2
    (by
      apply QuotientGroup.monoidHom_ext
      exact psl2ZToArtinB3Quot2_comp)
    (by
      apply MonoidHom.ext
      intro y
      rcases artinB3ToPSL2Z_surjective y with ⟨x, rfl⟩
      have hx := DFunLike.congr_fun psl2ZToArtinB3Quot2_comp x
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at hx ⊢
      rw [hx]
      rfl)

end ExoticS4.ModularGroupPresentation
