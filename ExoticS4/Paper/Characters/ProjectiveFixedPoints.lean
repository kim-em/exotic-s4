module

public import ExoticS4.Paper.Characters.ProjectiveLineStabilizer
public import Mathlib.FieldTheory.Finite.Extension
public import TauCeti.LinearAlgebra.Projectivization.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.GroupTheory.PGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import Mathlib.Tactic

/-!
# Fixed points in the quadratic extension of a finite field

The incidence calculation for X l.1546–1551 takes place in the quadratic
extension, which contains at least one eigenline of every determinant-one
matrix. The order-`p` elements have one fixed point and that point is rational
over the original field.
-/

@[expose] public section

namespace ExoticS4.Characters.ProjectiveLine

open Matrix Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {F K : Type*} [Field F] [Field K]

/-- Base change of determinant-one projective matrices (X l.1546–1551). -/
def mapProjectiveMatrix (f : F →+* K) : PSL(2, F) →* PSL(2, K) :=
  QuotientGroup.map (Subgroup.center SL(2, F)) (Subgroup.center SL(2, K))
    (Matrix.SpecialLinearGroup.map f) (fun g hg ↦
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr
        ((Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg).imp
          (fun h ↦ by rw [h]; simp) (fun h ↦ by rw [h]; simp)))

/-- The base change of a projective lift is given by applying the field map
to its entries (X l.1546–1551). -/
@[simp] theorem mapProjectiveMatrix_quotient (f : F →+* K) (g : SL(2, F)) :
    mapProjectiveMatrix f (projectiveQuotient F g) =
      projectiveQuotient K (Matrix.SpecialLinearGroup.map f g) := rfl

/-- Base change does not identify distinct projective matrices (X l.1546–1551). -/
theorem mapProjectiveMatrix_injective (f : F →+* K) :
    Function.Injective (mapProjectiveMatrix f) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, F)) g
  change mapProjectiveMatrix f (projectiveQuotient F m) = 1 at hg
  rw [mapProjectiveMatrix_quotient] at hg
  change (Matrix.SpecialLinearGroup.map f m : PSL(2, K)) = 1 at hg
  rw [QuotientGroup.eq_one_iff] at hg
  change (m : PSL(2, F)) = 1
  rw [QuotientGroup.eq_one_iff]
  apply Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr
  rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg with h | h
  · exact Or.inl (Matrix.SpecialLinearGroup.map_injective f.injective (by simpa using h))
  · exact Or.inr (Matrix.SpecialLinearGroup.map_injective f.injective (by simpa using h))

/-- Projective points and matrices base change equivariantly (X l.1546–1551). -/
theorem mapProjective_smul (f : F →+* K) (g : PSL(2, F)) (x : ℙ F (Fin 2 → F)) :
    f.mapProjective (g • x) = mapProjectiveMatrix f g • f.mapProjective x := by
  obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, F)) g
  induction x using Projectivization.ind with
  | _ v hv =>
    change f.mapProjective (m • mk F v hv) =
      projectiveQuotient K (Matrix.SpecialLinearGroup.map f m) • f.mapProjective (mk F v hv)
    rw [show projectiveQuotient K (Matrix.SpecialLinearGroup.map f m) •
      f.mapProjective (mk F v hv) =
        Matrix.SpecialLinearGroup.map f m • f.mapProjective (mk F v hv) from rfl]
    simp only [smul_mk, RingHom.mapProjective_mk]
    apply (mk_eq_mk_iff' _ ..).mpr
    refine ⟨1, ?_⟩
    rw [one_smul]
    change (Matrix.SpecialLinearGroup.map f m).val *ᵥ (f ∘ v) = f ∘ (m.val *ᵥ v)
    exact (funext (f.map_mulVec m.val v)).symm

variable {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] in
/-- The cardinality of a finite field is divisible by its characteristic
(X l.1546–1551). -/
theorem dvd_card_field [Finite K] : p ∣ Nat.card K := by
  let : Fintype K := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  obtain ⟨n, _, hn⟩ := FiniteField.card K p
  rw [hn]
  exact dvd_pow_self _ n.ne_zero

/-- A nonidentity translation has order the field characteristic (X l.1546–1551). -/
theorem orderOf_translation {a : K} (ha : a ≠ 0) :
    orderOf (translation K (Multiplicative.ofAdd a)) = p := by
  apply orderOf_eq_prime
  · rw [← map_pow]
    have h : (Multiplicative.ofAdd a : Multiplicative K) ^ p = 1 :=
      show p • a = 0 by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    rw [h, map_one]
  · intro h
    exact ha (translation_injective (h.trans (map_one (translation K)).symm))

/-- The stabilizer multiplier is trivial precisely for nonidentity elements
of order the characteristic (X l.1546–1551). -/
theorem multiplier_eq_one_iff_orderOf [Finite K]
    (g : MulAction.stabilizer PSL(2, K) (infinity K)) (hg : g.val ≠ 1) :
    multiplier K g = 1 ↔ orderOf g.val = p := by
  constructor
  · intro hc
    obtain ⟨a, ha⟩ := (multiplier_eq_one_iff g).mp hc
    rw [ha]
    exact orderOf_translation (p := p) (fun h ↦ hg (ha.trans (h ▸ map_one (translation K))))
  · intro ho
    have hd := orderOf_map_dvd (multiplier K) g
    rw [← Subgroup.orderOf_coe, ho] at hd
    obtain h | h := (Nat.dvd_prime (Fact.out : Nat.Prime p)).mp hd
    · exact orderOf_eq_one_iff.mp h
    · have he : p ∣ Nat.card K - 1 := by
        rw [← Nat.card_units, ← h]
        exact orderOf_dvd_natCard (x := multiplier K g)
      have hq := dvd_card_field (K := K) (p := p)
      have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
      have hc : Nat.card K - 1 + 1 = Nat.card K := Nat.sub_add_cancel Nat.card_pos
      have hone : p ∣ 1 := (Nat.dvd_add_iff_right he).mpr (by rwa [hc])
      exact (hp.not_ge (Nat.le_of_dvd Nat.one_pos hone)).elim

open scoped Classical in
/-- Every nonidentity projective element fixing at least one point of a finite
projective line has one fixed point if its order is the characteristic, and
two otherwise (X l.1546–1551). -/
theorem card_fixedBy_eq_if [Finite K] {g : PSL(2, K)} (hg : g ≠ 1)
    {x : ℙ K (Fin 2 → K)} (hx : g • x = x) :
    Nat.card (MulAction.fixedBy (ℙ K (Fin 2 → K)) g) = if orderOf g = p then 1 else 2 := by
  classical
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq SL(2, K) x (infinity K)
  let v := projectiveQuotient K u
  change v • x = infinity K at hu
  let g' := v * g * v⁻¹
  have hfix : g' • infinity K = infinity K := by
    rw [← hu, show g' = v * g * v⁻¹ from rfl, mul_smul, mul_smul, inv_smul_smul, hx]
  have hne : g' ≠ 1 := fun h ↦
    hg ((MulAut.conj v).injective (h.trans (map_one (MulAut.conj v)).symm))
  let gInf : MulAction.stabilizer PSL(2, K) (infinity K) := ⟨g', hfix⟩
  have he := card_fixedBy_stabilizer gInf (fun h ↦ hne (congrArg Subtype.val h))
  rw [if_congr (multiplier_eq_one_iff_orderOf (p := p) gInf hne) rfl rfl] at he
  change Nat.card (MulAction.fixedBy (ℙ K (Fin 2 → K)) g') =
    (if orderOf g' = p then 1 else 2) at he
  have hord : orderOf g' = orderOf g := (MulAut.conj v).orderOf_eq g
  rw [hord] at he
  have e : MulAction.fixedBy (ℙ K (Fin 2 → K)) g ≃
      MulAction.fixedBy (ℙ K (Fin 2 → K)) g' :=
    (MulAction.toPerm v).subtypeEquiv (fun y ↦ by
      change g • y = y ↔ g' • (v • y) = v • y
      simp only [g', mul_smul, inv_smul_smul, smul_left_cancel_iff])
  exact (Nat.card_congr e).trans he


open Polynomial in
/-- Every projective matrix over a finite field acquires a fixed point over
the quadratic extension. One irreducible factor of its characteristic
polynomial suffices (X l.1546–1551). -/
theorem exists_fixed_point_quadratic [Finite F] [CharP F p] (g : PSL(2, F)) :
    ∃ x : ℙ (FiniteField.Extension F p 2) (Fin 2 → FiniteField.Extension F p 2),
      mapProjectiveMatrix (algebraMap F (FiniteField.Extension F p 2)) g • x = x := by
  let E := FiniteField.Extension F p 2
  let f := algebraMap F E
  obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, F)) g
  let c := m.val.charpoly
  have hc : c.natDegree = 2 := by simp [c]
  obtain ⟨a, ha, hac⟩ := exists_irreducible_of_natDegree_pos (show 0 < c.natDegree by simp [hc])
  have had : a.natDegree ∣ 2 := by
    have hpos := ha.natDegree_pos
    have hle := natDegree_le_of_dvd hac (by simpa [c] using m.val.charpoly_monic.ne_zero)
    have he : a.natDegree = 1 ∨ a.natDegree = 2 := by omega
    rcases he with h | h <;> simp [h]
  have hs : (a.map f).Splits :=
    (IsSplittingField.splits E (X ^ Nat.card F ^ 2 - X)).of_dvd
      (map_ne_zero (X_pow_sub_X_ne_zero (Nat.one_lt_pow (by decide) Finite.one_lt_card)))
      (map_dvd f (ha.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp had))
  have hd0 : (a.map f).natDegree ≠ (0 : ℕ) := by simpa [f] using ha.natDegree_pos.ne'
  obtain ⟨z, hz⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne hd0)
  have hcroot : (c.map f).IsRoot z := by
    rw [IsRoot.def]
    obtain ⟨b, hb⟩ := hac
    rw [hb, Polynomial.map_mul, eval_mul, hz, zero_mul]
  let M := Matrix.SpecialLinearGroup.map f m
  let L : Module.End E (Fin 2 → E) := M.val.mulVecLin
  have he : L.HasEigenvalue z := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    change M.val.mulVecLin.charpoly.IsRoot z
    rw [Matrix.charpoly_mulVecLin]
    exact (Matrix.charpoly_map m.val f) ▸ hcroot
  obtain ⟨v, hv⟩ := he.exists_hasEigenvector
  refine ⟨mk E v hv.2, ?_⟩
  change mapProjectiveMatrix f (projectiveQuotient F m) • mk E v hv.2 = _
  rw [mapProjectiveMatrix_quotient, smul_mk_eq_iff]
  exact ⟨z, hv.apply_eq_smul⟩

/-- A finite subgroup of characteristic-power order fixes a rational projective
point. The projective line has cardinality `q+1`, prime to the characteristic
(X l.1546–1551). -/
theorem exists_fixed_point_of_isPGroup [Finite K] (P : Subgroup PSL(2, K))
    (hP : IsPGroup p P) :
    ∃ x : ℙ K (Fin 2 → K), ∀ g : P, g.val • x = x := by
  have hcard : Nat.card (ℙ K (Fin 2 → K)) = Nat.card K + 1 :=
    Projectivization.card_of_finrank_two _ _ (by simp)
  have hndvd : ¬ p ∣ Nat.card (ℙ K (Fin 2 → K)) := by
    rw [hcard, ← Nat.dvd_add_iff_right (dvd_card_field (K := K) (p := p))]
    exact (Fact.out : Nat.Prime p).not_dvd_one
  obtain ⟨x, hx⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card (ℙ K (Fin 2 → K)) hndvd
  exact ⟨x, hx⟩

end ExoticS4.Characters.ProjectiveLine
