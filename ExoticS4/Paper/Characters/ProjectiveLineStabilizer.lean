module

public import ExoticS4.Paper.Characters.FiniteProjectiveImage
public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

/-!
# Affine coordinates on the projective line

These calculations give the fixed line at infinity and the affine action of
its stabilizer used in the replacement for X l.1546–1551.
-/

@[expose] public section

namespace ExoticS4.Characters.ProjectiveLine

open Matrix Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {K : Type*} [Field K]

/-- The line spanned by the first coordinate vector (X l.1546–1551). -/
def infinity (K : Type*) [Field K] : ℙ K (Fin 2 → K) :=
  .mk K ![1, 0] (fun h ↦ one_ne_zero (congrFun h 0))

/-- The projective line with representative `(t, 1)` (X l.1546–1551). -/
def affine (t : K) : ℙ K (Fin 2 → K) :=
  .mk K ![t, 1] (fun h ↦ one_ne_zero (congrFun h 1))

/-- The affine coordinate is unique (X l.1546–1551). -/
theorem affine_injective : Function.Injective (@affine K _) := by
  intro x y h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ ..).mp h
  have ha₁ : a = 1 := by simpa using congrFun ha 1
  simpa [ha₁] using (congrFun ha 0).symm

/-- The two affine charts meet along the complement of infinity (X l.1546–1551). -/
theorem affine_ne_infinity (x : K) : affine x ≠ infinity K := by
  intro h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ ..).mp h
  simpa using congrFun ha 1

/-- Every projective point is infinity or has an affine coordinate (X l.1546–1551). -/
theorem eq_infinity_or_exists_affine (x : ℙ K (Fin 2 → K)) :
    x = infinity K ∨ ∃ t, x = affine t := by
  induction x using Projectivization.ind with
  | _ v hv =>
    by_cases h : v 1 = 0
    · exact Or.inl ((mk_eq_mk_iff' _ ..).mpr ⟨v 0, by
        ext i
        fin_cases i <;> simp [h]⟩)
    · exact Or.inr ⟨v 0 / v 1, (mk_eq_mk_iff' _ ..).mpr ⟨v 1, by
        ext i
        fin_cases i <;> simp [mul_div_cancel₀ _ h]⟩⟩

/-- An invariant projective point is represented by an eigenvector (X l.1546–1551). -/
theorem smul_mk_eq_iff (g : SL(2, K)) {v : Fin 2 → K} (hv : v ≠ 0) :
    projectiveQuotient K g • mk K v hv = mk K v hv ↔ ∃ a : K, g.val *ᵥ v = a • v := by
  rw [show projectiveQuotient K g • mk K v hv = g • mk K v hv from rfl, smul_mk]
  exact (mk_eq_mk_iff' _ ..).trans (exists_congr fun _ ↦ eq_comm)

/-- A determinant-one lift fixes infinity exactly when it is upper triangular
(X l.1546–1551). -/
theorem smul_infinity_eq_iff (g : SL(2, K)) :
    projectiveQuotient K g • infinity K = infinity K ↔ g 1 0 = 0 := by
  rw [infinity, smul_mk_eq_iff]
  constructor
  · rintro ⟨a, ha⟩
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 1
  · intro hg
    refine ⟨g 0 0, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg]

/-- In the stabilizer of infinity, the determinant equation is the product of
the two diagonal entries (X l.1546–1551). -/
theorem upper_diag_mul (g : SL(2, K)) (hg : g 1 0 = 0) : g 0 0 * g 1 1 = 1 := by
  simpa only [Matrix.det_fin_two, hg, mul_zero, sub_zero] using g.property

/-- The projective action of `[[a,b],[0,d]]` on affine coordinates is
`t ↦ (a/d)t + b/d` (X l.1546–1551). -/
theorem upper_smul_affine (g : SL(2, K)) (hg : g 1 0 = 0) (t : K) :
    projectiveQuotient K g • affine t = affine ((g 0 0 * t + g 0 1) / g 1 1) := by
  have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one (upper_diag_mul g hg)
  rw [affine, show projectiveQuotient K g • mk K ![t, 1] _ = g • mk K ![t, 1] _ from rfl,
    smul_mk, affine, mk_eq_mk_iff']
  refine ⟨g 1 1, ?_⟩
  change _ = g.val *ᵥ _
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg, mul_div_cancel₀ _ hd]


/-- The upper root group of the projective line, parametrized additively
(X l.1546–1551). -/
def translation (K : Type*) [Field K] : Multiplicative K →* PSL(2, K) :=
  (projectiveQuotient K).comp
    (SpecialLinearGroup.transvectionHom (zero_ne_one : (0 : Fin 2) ≠ 1))

/-- The upper root group fixes infinity (X l.1546–1551). -/
@[simp] theorem translation_smul_infinity (x : K) :
    translation K (Multiplicative.ofAdd x) • infinity K = infinity K := by
  apply (smul_infinity_eq_iff _).mpr
  simp [SpecialLinearGroup.transvectionHom_apply, SpecialLinearGroup.transvection_coe]

/-- The upper root group acts by addition on the affine chart (X l.1546–1551). -/
@[simp] theorem translation_smul_affine (x t : K) :
    translation K (Multiplicative.ofAdd x) • affine t = affine (t + x) := by
  simpa [translation, SpecialLinearGroup.transvectionHom_apply,
    SpecialLinearGroup.transvection_coe] using
    upper_smul_affine (SpecialLinearGroup.transvection
      (zero_ne_one : (0 : Fin 2) ≠ 1) x) (by simp [SpecialLinearGroup.transvection_coe]) t

/-- The root group embeds in the projective group (X l.1546–1551). -/
theorem translation_injective : Function.Injective (translation K) := by
  intro x y h
  change Multiplicative.ofAdd x.toAdd = Multiplicative.ofAdd y.toAdd
  congr 1
  apply affine_injective
  change translation K (Multiplicative.ofAdd x.toAdd) =
    translation K (Multiplicative.ofAdd y.toAdd) at h
  have hx := translation_smul_affine x.toAdd (0 : K)
  have hy := translation_smul_affine y.toAdd (0 : K)
  exact (congrArg affine (zero_add x.toAdd)).symm.trans
    (hx.symm.trans ((congrArg (fun g : PSL(2, K) ↦ g • affine (0 : K)) h).trans
      (hy.trans (congrArg affine (zero_add y.toAdd)))))

/-- Every element fixing infinity acts by a unique affine transformation
on the complement (X l.1546–1551). -/
theorem exists_affine_action (g : MulAction.stabilizer PSL(2, K) (infinity K)) :
    ∃ a : Kˣ, ∃ b : K, ∀ t : K, g.val • affine t = affine ((a : K) * t + b) := by
  obtain ⟨m, hm⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, K)) g.val
  change projectiveQuotient K m = g.val at hm
  have hu := (smul_infinity_eq_iff m).mp (hm ▸ (g.property : g.val • infinity K = infinity K))
  have hd := upper_diag_mul m hu
  refine ⟨Units.mk0 (m 0 0 / m 1 1)
    (div_ne_zero (left_ne_zero_of_mul_eq_one hd) (right_ne_zero_of_mul_eq_one hd)),
    m 0 1 / m 1 1, fun t ↦ ?_⟩
  rw [← hm, upper_smul_affine m hu, add_div, Units.val_mk0, div_mul_eq_mul_div]

/-- The coefficients of the affine action are determined by its values
at zero and one (X l.1546–1551). -/
theorem affine_action_unique {g : PSL(2, K)} {a b c d : K}
    (h : ∀ t : K, g • affine t = affine (a * t + b))
    (h' : ∀ t : K, g • affine t = affine (c * t + d)) : a = c ∧ b = d := by
  have h₀ := affine_injective ((h 0).symm.trans (h' 0))
  have h₁ := affine_injective ((h 1).symm.trans (h' 1))
  simp only [mul_zero, zero_add] at h₀
  simp only [mul_one, h₀, add_left_inj] at h₁
  exact ⟨h₁, h₀⟩

/-- The constant coefficient of the affine transformation in the stabilizer
of infinity (X l.1546–1551). -/
noncomputable def offset (g : MulAction.stabilizer PSL(2, K) (infinity K)) : K :=
  (exists_affine_action g).choose_spec.choose

/-- The multiplier character of the stabilizer of infinity (X l.1546–1551). -/
noncomputable def multiplier (K : Type*) [Field K] :
    MulAction.stabilizer PSL(2, K) (infinity K) →* Kˣ where
  toFun g := (exists_affine_action g).choose
  map_one' := Units.ext ((affine_action_unique ((exists_affine_action 1).choose_spec.choose_spec)
    (c := 1) (d := 0) (fun t ↦ by simp)).1)
  map_mul' g h := Units.ext
    ((affine_action_unique ((exists_affine_action (g * h)).choose_spec.choose_spec)
      (d := ((exists_affine_action g).choose : K) * offset h + offset g)
      (fun t ↦ by
        change (g.val * h.val) • affine t = _
        rw [mul_smul, (exists_affine_action h).choose_spec.choose_spec,
          (exists_affine_action g).choose_spec.choose_spec]
        congr 1
        simp only [Units.val_mul, offset]
        ring)).1)

/-- The affine action is given by its multiplier and offset (X l.1546–1551). -/
theorem smul_affine (g : MulAction.stabilizer PSL(2, K) (infinity K)) (t : K) :
    g.val • affine t = affine ((multiplier K g : Kˣ) * t + offset g) :=
  (exists_affine_action g).choose_spec.choose_spec t

/-- The multiplier of a triangular determinant-one lift is the ratio of its
diagonal entries (X l.1546–1551). -/
theorem multiplier_eq_div (g : SL(2, K)) (hg : g 1 0 = 0) :
    (multiplier K ⟨projectiveQuotient K g, (smul_infinity_eq_iff g).mpr hg⟩ : Kˣ).val =
      g 0 0 / g 1 1 :=
  (affine_action_unique (smul_affine _) (fun t ↦ by
    rw [upper_smul_affine g hg, add_div, div_mul_eq_mul_div])).1

/-- Two elements of the stabilizer with the same affine action are equal
(X l.1546–1551). -/
theorem stabilizer_ext {g h : MulAction.stabilizer PSL(2, K) (infinity K)}
    (heq : ∀ t : K, g.val • affine t = h.val • affine t) : g = h := by
  apply Subtype.ext
  apply Matrix.ProjectiveSpecialLinearGroup.toPermHom_injective
  ext x
  obtain rfl | ⟨t, rfl⟩ := eq_infinity_or_exists_affine x
  · exact g.property.trans h.property.symm
  · exact heq t

/-- The multiplier kernel consists exactly of the translations
(X l.1546–1551). -/
theorem multiplier_eq_one_iff (g : MulAction.stabilizer PSL(2, K) (infinity K)) :
    multiplier K g = 1 ↔ ∃ x : K, g.val = translation K (Multiplicative.ofAdd x) := by
  constructor
  · intro hg
    refine ⟨offset g, congrArg Subtype.val (stabilizer_ext
      (h := ⟨_, translation_smul_infinity (offset g)⟩) ?_)⟩
    intro t
    simp [smul_affine g, hg]
  · rintro ⟨x, hx⟩
    apply Units.ext
    exact (affine_action_unique (smul_affine g)
      (c := 1) (d := x) (fun t ↦ by simp [hx])).1


/-- Conjugation in the stabilizer acts on the translation parameter through
the multiplier character (X l.1546–1551). -/
theorem mul_translation_eq_translation_mul
    (g : MulAction.stabilizer PSL(2, K) (infinity K)) (x : K) :
    g.val * translation K (Multiplicative.ofAdd x) =
      translation K (Multiplicative.ofAdd ((multiplier K g : Kˣ) * x)) * g.val := by
  let t (a : K) : MulAction.stabilizer PSL(2, K) (infinity K) :=
    ⟨translation K (Multiplicative.ofAdd a), translation_smul_infinity a⟩
  apply congrArg Subtype.val (stabilizer_ext (g := g * t x)
    (h := t ((multiplier K g : Kˣ) * x) * g) ?_)
  intro y
  change (g.val * translation K (Multiplicative.ofAdd x)) • affine y =
    (translation K (Multiplicative.ofAdd ((multiplier K g : Kˣ) * x)) * g.val) • affine y
  simp only [mul_smul, translation_smul_affine, smul_affine]
  congr 1
  ring

/-- A nonidentity translation fixes only the point at infinity
(X l.1546–1551). -/
theorem translation_smul_eq_iff {x : K} (hx : x ≠ 0) (y : ℙ K (Fin 2 → K)) :
    translation K (Multiplicative.ofAdd x) • y = y ↔ y = infinity K := by
  obtain rfl | ⟨t, rfl⟩ := eq_infinity_or_exists_affine y
  · simp
  · simp only [translation_smul_affine, affine_ne_infinity, iff_false]
    exact fun h ↦ hx (add_left_cancel ((affine_injective h).trans (add_zero t).symm))

/-- An element fixing infinity with nontrivial multiplier fixes exactly one affine
point, whose coordinate solves its affine fixed-point equation (X l.1546–1551). -/
theorem smul_affine_eq_iff_of_multiplier_ne_one
    (g : MulAction.stabilizer PSL(2, K) (infinity K)) (hg : multiplier K g ≠ 1) (t : K) :
    g.val • affine t = affine t ↔
      t = offset g / (1 - (multiplier K g : Kˣ).val) := by
  have ha : 1 - (multiplier K g : Kˣ).val ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hg (Units.ext h.symm))
  rw [smul_affine, affine_injective.eq_iff, eq_div_iff ha]
  constructor <;> intro h <;> linear_combination -h

open scoped Classical in
/-- A nonidentity element fixing infinity has one or two fixed points, according
as its multiplier is trivial or nontrivial (X l.1546–1551). -/
theorem card_fixedBy_stabilizer (g : MulAction.stabilizer PSL(2, K) (infinity K))
    (hg : g ≠ 1) :
    Nat.card (MulAction.fixedBy (ℙ K (Fin 2 → K)) g.val) =
      if multiplier K g = 1 then 1 else 2 := by
  classical
  by_cases ha : multiplier K g = 1
  · rw [ite_eq_left ha]
    obtain ⟨a, heq⟩ := (multiplier_eq_one_iff g).mp ha
    have ha₀ : a ≠ 0 := fun h ↦ hg (Subtype.ext (by
      rw [heq, h]
      exact map_one (translation K)))
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨infinity K, g.property⟩, fun ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
    exact (translation_smul_eq_iff ha₀ y).mp (heq ▸ hy)
  · rw [ite_eq_right ha]
    let t := offset g / (1 - (multiplier K g : Kˣ).val)
    let x : MulAction.fixedBy (ℙ K (Fin 2 → K)) g.val := ⟨infinity K, g.property⟩
    let y : MulAction.fixedBy (ℙ K (Fin 2 → K)) g.val :=
      ⟨affine t, (smul_affine_eq_iff_of_multiplier_ne_one g ha t).mpr rfl⟩
    have hyx : y ≠ x := fun h ↦ affine_ne_infinity t (congrArg Subtype.val h)
    let f : Fin 2 → MulAction.fixedBy (ℙ K (Fin 2 → K)) g.val := ![x, y]
    refine (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm.trans (by simp)
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [f, hyx.symm]
    · intro z
      obtain hz | ⟨s, hs⟩ := eq_infinity_or_exists_affine z.val
      · exact ⟨0, Subtype.ext hz.symm⟩
      · have hfix : g.val • affine s = affine s := hs ▸ z.property
        have hst := (smul_affine_eq_iff_of_multiplier_ne_one g ha s).mp hfix
        exact ⟨1, Subtype.ext (hst ▸ hs).symm⟩


/-- An element with nontrivial multiplier has the order of its multiplier.
Its powers fix the same finite point, and only the identity translation can
fix a finite point (X l.1546–1551). -/
theorem orderOf_eq_orderOf_multiplier (g : MulAction.stabilizer PSL(2, K) (infinity K))
    (hg : multiplier K g ≠ 1) : orderOf g = orderOf (multiplier K g) := by
  apply Nat.dvd_antisymm _ (orderOf_map_dvd (multiplier K) g)
  apply orderOf_dvd_of_pow_eq_one
  let n := orderOf (multiplier K g)
  let t := offset g / (1 - (multiplier K g : Kˣ).val)
  have ht := (smul_affine_eq_iff_of_multiplier_ne_one g hg t).mpr rfl
  have hpow : (g ^ n).val • affine t = affine t := by
    rw [Subgroup.coe_pow]
    have hn := MulAction.mem_fixedBy_zpow ht (n : ℤ)
    simpa using hn
  obtain ⟨a, ha⟩ := (multiplier_eq_one_iff (g ^ n)).mp
    (by rw [map_pow, pow_orderOf_eq_one])
  have ha₀ : a = 0 := by
    rw [ha, translation_smul_affine] at hpow
    exact add_left_cancel ((affine_injective hpow).trans (add_zero t).symm)
  apply Subtype.ext
  rw [ha, ha₀]
  exact map_one (translation K)

end ExoticS4.Characters.ProjectiveLine
