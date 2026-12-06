module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.IntegralDomain
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Individual projective images from opposite root groups

For the individual surjection in X l.1537–1552, it suffices to realize the
transvections in both directions on a basis over the prime field. The argument
uses only the transvection identities and elementary generation of `SL₂`.
-/

@[expose] public section

namespace ExoticS4.Characters

open Matrix Module
open scoped MatrixGroups

variable {p : ℕ} {F : Type*} [Field F] [Module (ZMod p) F]

/-- A root subgroup is recovered from its basis parameters by addition and inversion
(X l.1546–1551, an elementary sufficient criterion). -/
theorem transvection_mem_of_additive_basis {ι : Type*} (basis : Basis ι (ZMod p) F)
    (H : Subgroup SL(2, F)) {i j : Fin 2} (hij : i ≠ j)
    (h : ∀ k, SpecialLinearGroup.transvection hij (basis k) ∈ H) (x : F) :
    SpecialLinearGroup.transvection hij x ∈ H := by
  let parameters : AddSubgroup F :=
    { carrier := {c | SpecialLinearGroup.transvection hij c ∈ H}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by
        simpa only [Set.mem_ofPred_eq, SpecialLinearGroup.transvection_add] using H.mul_mem ha hb
      neg_mem' := fun ha ↦ by
        simpa only [Set.mem_ofPred_eq, SpecialLinearGroup.transvection_inv] using H.inv_mem ha }
  have hspan : Submodule.span (ZMod p) (Set.range basis) ≤
      AddSubgroup.toZModSubmodule p parameters :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr h)
  rw [basis.span_eq] at hspan
  exact hspan (Submodule.mem_top (R := ZMod p) (x := x))

private theorem eq_top_of_root_transvections {E : Type*} [Field E]
    (H : Subgroup SL(2, E))
    (hupper : ∀ c, SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) c ∈ H)
    (hlower : ∀ c, SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) c ∈ H) :
    H = ⊤ := by
  apply le_antisymm le_top
  intro g _
  refine SL2.transvection_induction (· ∈ H) ?_ (fun _ _ ↦ H.mul_mem) g
  intro i j hij c
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hupper c
  · exact hlower c
  · exact (hij rfl).elim

/-- A subgroup containing both opposite root subgroups on a prime-field basis is
all of `SL₂` (X l.1546–1551, with the basis hypothesis in place of classification). -/
theorem eq_top_of_opposite_root_basis {ι : Type*} (basis : Basis ι (ZMod p) F)
    (H : Subgroup SL(2, F))
    (hupper : ∀ k, SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (basis k) ∈ H)
    (hlower : ∀ k, SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (basis k) ∈ H) :
    H = ⊤ :=
  eq_top_of_root_transvections H (transvection_mem_of_additive_basis basis H _ hupper)
    (transvection_mem_of_additive_basis basis H _ hlower)

/-- One full upper root subgroup and one matrix moving its fixed line generate `SL₂`
(X l.1546–1551). The moving matrix is made antidiagonal by two upper transvections. -/
theorem eq_top_of_upper_transvections_of_moving_line {E : Type*} [Field E]
    (H : Subgroup SL(2, E))
    (hupper : ∀ x, SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) x ∈ H)
    {M : SL(2, E)} (hM : M ∈ H) (hc : M 1 0 ≠ 0) : H = ⊤ := by
  let U := SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (F := E)
  let W := U (-(M 0 0 / M 1 0)) * M * U (-(M 1 1 / M 1 0))
  have hW : W ∈ H := H.mul_mem (H.mul_mem (hupper _) hM) (hupper _)
  have h0 : W 0 0 = 0 := by
    simp [W, U, SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two, hc]
  have h1 : W 1 1 = 0 := by
    simp [W, U, SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
      mul_comm (M 1 0), hc]
  have hWc : W 1 0 ≠ 0 := by
    simpa [W, U, SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two] using hc
  have hlower (x : E) : SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) x ∈ H := by
    let a := -((W 1 0) ^ 2)
    have ha : a ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hWc)
    have h := SpecialLinearGroup.antidiagonal_mul_transvection
      (zero_ne_one : (0 : Fin 2) ≠ 1) h0 h1 (x / a)
    change W * U (x / a) = SpecialLinearGroup.transvection one_ne_zero (a * (x / a)) * W at h
    rw [mul_comm a, div_mul_cancel₀ _ ha, ← mul_inv_eq_iff_eq_mul] at h
    exact h ▸ H.mul_mem (H.mul_mem hW (hupper _)) (H.inv_mem hW)
  exact eq_top_of_root_transvections H hupper hlower

/-- The quotient by the scalar centre used for the prescriptions of X l.1546–1552. -/
def projectiveQuotient (F : Type*) [Field F] : SL(2, F) →* PSL(2, F) :=
  QuotientGroup.mk' (Subgroup.center SL(2, F))

/-- The individual projective surjection of X l.1546–1552 follows if words in the
representation realize the upper and lower transvections on an additive basis.
The certificates are equalities in the projective quotient, so either sign of
a determinant-one lift is allowed. -/
theorem surjective_projective_of_root_words {Γ ι : Type*} [Group Γ]
    (basis : Basis ι (ZMod p) F) (ρ : Γ →* SL(2, F))
    (hupper : ∀ k, ∃ w, projectiveQuotient F (ρ w) =
      projectiveQuotient F
        (SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (basis k)))
    (hlower : ∀ k, ∃ w, projectiveQuotient F (ρ w) =
      projectiveQuotient F
        (SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (basis k))) :
    Function.Surjective ((projectiveQuotient F).comp ρ) := by
  let H := ((projectiveQuotient F).comp ρ).range.comap (projectiveQuotient F)
  have hH := eq_top_of_opposite_root_basis basis H hupper hlower
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, F)) q
  have hg : g ∈ H := by rw [hH]; trivial
  exact hg

/-- A full upper root group in the projective image and a word moving its fixed line
suffice for the individual surjection of X l.1546–1552. -/
theorem surjective_projective_of_upper_root_words {E Γ : Type*} [Field E] [Group Γ]
    (ρ : Γ →* SL(2, E))
    (hupper : ∀ x, ∃ w, projectiveQuotient E (ρ w) = projectiveQuotient E
      (SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) x))
    {g : Γ} (hg : (ρ g) 1 0 ≠ 0) : Function.Surjective ((projectiveQuotient E).comp ρ) := by
  let H := ((projectiveQuotient E).comp ρ).range.comap (projectiveQuotient E)
  have hH := eq_top_of_upper_transvections_of_moving_line H hupper ⟨g, rfl⟩ hg
  intro q
  obtain ⟨M, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, E)) q
  have hM : M ∈ H := by rw [hH]; trivial
  exact hM

/-- In the form of the individual image assertion in X l.1546–1552, every
determinant-one matrix is the value of a word up to sign. -/
theorem exists_eq_or_neg_of_projective_surjective {E Γ : Type*} [Field E] [Group Γ]
    (ρ : Γ →* SL(2, E)) (h : Function.Surjective ((projectiveQuotient E).comp ρ))
    (g : SL(2, E)) : ∃ w, ρ w = g ∨ ρ w = -g := by
  obtain ⟨w, hw⟩ := h (projectiveQuotient E g)
  obtain ⟨z, hz, hwz⟩ := (QuotientGroup.mk'_eq_mk' (Subgroup.center SL(2, E))).mp hw
  rcases SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hz with rfl | rfl
  · exact ⟨w, Or.inl (by simpa using hwz)⟩
  · exact ⟨w, Or.inr (by simpa [mul_neg_one] using congrArg Neg.neg hwz)⟩

/-- Scalars preserving an additive subgroup of a finite field form a subfield.
This is the field that bounds the multiplier image in the proof of X l.1546–1551. -/
def translationMultiplierField {E : Type*} [Field E] [Finite E] (V : AddSubgroup E) :
    Subfield E where
  carrier := {a | ∀ v ∈ V, a * v ∈ V}
  zero_mem' := fun _ _ ↦ by simpa only [zero_mul] using V.zero_mem
  one_mem' := fun _ hv ↦ by simpa only [one_mul] using hv
  add_mem' := fun ha hb v hv ↦ by rw [add_mul]; exact V.add_mem (ha v hv) (hb v hv)
  mul_mem' := fun ha hb v hv ↦ by rw [mul_assoc]; exact ha _ (hb v hv)
  neg_mem' := fun ha v hv ↦ by rw [neg_mul]; exact V.neg_mem (ha v hv)
  inv_mem' a ha v hv := by
    by_cases h : a = 0
    · simpa only [h, _root_.inv_zero, zero_mul] using V.zero_mem
    · let f (x : V) : V := ⟨a * x, ha x x.property⟩
      have hf : Function.Injective f := fun x y hxy ↦
        Subtype.ext (mul_left_cancel₀ h (congrArg Subtype.val hxy))
      obtain ⟨x, hx⟩ := Finite.surjective_of_injective hf ⟨v, hv⟩
      have hax : a * (x : E) = v := congrArg Subtype.val hx
      rw [← hax, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
      exact x.property

/-- A nonzero proper translation subgroup has at most `√q` scalar multipliers in
its multiplier field (including zero), as used for X l.1546–1551. -/
theorem card_sq_translationMultiplierField_le {E : Type*} [Field E] [Finite E]
    {V : AddSubgroup E} (hV : V ≠ ⊤) {v : E} (hv : v ∈ V) (hv₀ : v ≠ 0) :
    Nat.card (translationMultiplierField V) ^ 2 ≤ Nat.card E := by
  let L := translationMultiplierField V
  have hL : L ≠ ⊤ := by
    intro heq
    refine hV (top_unique fun x _ ↦ ?_)
    have ha : x / v ∈ L := heq ▸ Subfield.mem_top _
    have hx := ha v hv
    simpa only [div_mul_cancel₀ x hv₀] using hx
  have hdeg : 2 ≤ Module.finrank L E := by
    by_contra! h
    have hpos : 0 < Module.finrank L E := Module.finrank_pos
    have h1 : Module.finrank L E = 1 := by omega
    refine hL (top_unique fun x _ ↦ ?_)
    obtain ⟨y, hy⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h1).2 x
    exact hy ▸ y.property
  change Nat.card L ^ 2 ≤ Nat.card E
  rw [Module.natCard_eq_pow_finrank (K := L) (V := E)]
  exact Nat.pow_le_pow_right Nat.card_pos hdeg

/-- Count fixed-point incidences of nonidentity elements by summing, over each
orbit, the group order minus the orbit size (X l.1546–1551). -/
theorem sum_card_fixedBy_ne_one_eq_sum_card_sub_orbit
    {G X : Type*} [Group G] [MulAction G X] [Fintype G] [Finite X] [DecidableEq G]
    [Fintype (MulAction.orbitRel.Quotient G X)] :
    (∑ g ∈ Finset.univ.erase (1 : G), Nat.card (MulAction.fixedBy X g)) =
      ∑ o : MulAction.orbitRel.Quotient G X,
        (Fintype.card G - Nat.card (MulAction.orbit G o.out)) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let (g : G) : Fintype (MulAction.fixedBy X g) := Fintype.ofFinite _
  let (o : MulAction.orbitRel.Quotient G X) : Fintype (MulAction.orbit G o.out) :=
    Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  have hBurnside := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  have hOne : Fintype.card (MulAction.fixedBy X (1 : G)) = Fintype.card X :=
    Fintype.card_congr ⟨Subtype.val, (fun x ↦ ⟨x, one_smul G x⟩), (fun _ ↦ rfl), (fun _ ↦ rfl)⟩
  have hClass : (∑ o : MulAction.orbitRel.Quotient G X,
      Fintype.card (MulAction.orbit G o.out)) = Fintype.card X := by
    rw [← Fintype.card_sigma, Fintype.card_congr (MulAction.selfEquivSigmaOrbits G X).symm]
  have hOrbit (o : MulAction.orbitRel.Quotient G X) :
      Fintype.card (MulAction.orbit G o.out) ≤ Fintype.card G :=
    Fintype.card_le_of_surjective
      (fun g : G ↦ (⟨g • o.out, MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩⟩ : MulAction.orbit G o.out))
      (fun ⟨x, hx⟩ ↦ (MulAction.mem_orbit_iff.mp hx).imp fun _ h ↦ Subtype.ext h)
  have hErase := Finset.sum_erase_add _ (Finset.mem_univ (1 : G))
    (f := fun g ↦ Fintype.card (MulAction.fixedBy X g))
  rw [hOne, hBurnside] at hErase
  rw [Finset.sum_tsub_distrib _ (fun o _ ↦ hOrbit o), hClass, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_id]
  simpa only [Nat.add_sub_cancel] using congrArg (fun n : ℕ ↦ n - Fintype.card X) hErase

/-- The integer fixed-point bound of X l.1546–1551 for an orbit with a translation
kernel of order `s` and multiplier image of order `c`, and a second orbit with no
translations and stabilizer of order `t`. The first two summands in `hcount` count
nonidentity stabilizer incidences on these two orbits. The last summand accounts
for the elements that fix only one point. -/
theorem tame_stabilizer_le_multiplier_add_two {s c t groupOrder wildOrbit tameOrbit : ℕ}
    (hs : 5 ≤ s) (hc : c < s) (ht : 0 < t)
    (hwildPos : 0 < wildOrbit) (hwild : wildOrbit ≤ groupOrder) (htame : tameOrbit ≤ groupOrder)
    (hwildOrder : wildOrbit * (s * c) = groupOrder)
    (htameOrder : tameOrbit * t = groupOrder)
    (hcount : (groupOrder - wildOrbit) + (groupOrder - tameOrbit) + wildOrbit * (s - 1) ≤
      2 * (groupOrder - 1)) : t ≤ c + 2 := by
  have hsplit : wildOrbit * (s - 1) = wildOrbit * (s - 2) + wildOrbit := by
    rw [show s - 1 = (s - 2) + 1 by omega, Nat.mul_add, Nat.mul_one]
  have hbudget : wildOrbit * (s - 2) < tameOrbit := by
    omega
  have hbound : wildOrbit * (t * (s - 2)) < wildOrbit * (s * c) := calc
    _ = (wildOrbit * (s - 2)) * t := by ac_rfl
    _ < tameOrbit * t := Nat.mul_lt_mul_of_pos_right hbudget ht
    _ = _ := htameOrder.trans hwildOrder.symm
  by_contra! hlarge
  have hsc : s * c ≤ (c + 3) * (s - 2) := calc
    _ = (s - 2 + 2) * c := by rw [Nat.sub_add_cancel (by omega : 2 ≤ s)]
    _ = c * (s - 2) + 2 * c := by ring
    _ ≤ c * (s - 2) + 3 * (s - 2) := Nat.add_le_add_left (by omega) _
    _ = _ := by ring
  exact (not_le_of_gt hbound) (Nat.mul_le_mul_left _
    (hsc.trans (Nat.mul_le_mul_right _ (by omega))))

open scoped Classical in
/-- The trace squares of split elements whose eigenvalue ratios have order at most `m`
occupy at most `m` times the divisor count of `q - 1` values (X l.1537–1545, with the
large-order meridian test). -/
theorem card_trace_sq_of_short_ratio_le_divisors {E : Type*} [Field E] [Fintype E] (m : ℕ) :
    ((Finset.univ.filter fun r : Eˣ ↦ orderOf r ≤ m).image
      (fun r : Eˣ ↦ (2 : E) + (r : E) + (↑(r⁻¹) : E))).card ≤
      (Fintype.card E - 1).divisors.card * m := by
  classical
  let divisors := (Fintype.card E - 1).divisors.filter (· ≤ m)
  let roots (d : ℕ) := Finset.univ.filter (fun r : Eˣ ↦ r ^ d = 1)
  have hq : 0 < Fintype.card E - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hsub : (Finset.univ.filter fun r : Eˣ ↦ orderOf r ≤ m) ⊆ divisors.biUnion roots := by
    intro r hr
    refine Finset.mem_biUnion.mpr ⟨orderOf r, Finset.mem_filter.mpr ⟨?_,
      (Finset.mem_filter.mp hr).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_orderOf_eq_one _⟩⟩
    exact Nat.mem_divisors.mpr ⟨Fintype.card_units (α := E) ▸ orderOf_dvd_card, hq.ne'⟩
  refine Finset.card_image_le.trans ((Finset.card_le_card hsub).trans ?_)
  calc
    (divisors.biUnion roots).card ≤ ∑ d ∈ divisors, (roots d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ divisors, m := by
      apply Finset.sum_le_sum
      intro d hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos
        (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hq
      exact (IsCyclic.card_pow_eq_one_le (α := Eˣ) hdpos).trans (Finset.mem_filter.mp hd).2
    _ = divisors.card * m := by simp
    _ ≤ (Fintype.card E - 1).divisors.card * m :=
      Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)

end ExoticS4.Characters
