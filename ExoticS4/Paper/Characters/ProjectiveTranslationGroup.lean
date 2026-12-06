module

public import ExoticS4.Paper.Characters.ProjectiveFixedPoints
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Translation kernels of projective subgroups

The multiplier and translation sizes at a rational point control the number
of fixed-point incidences in the replacement for X l.1546–1551.
-/

@[expose] public section

namespace ExoticS4.Characters.ProjectiveLine

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {F : Type*} [Field F]

/-- The parameters of the upper root group lying in a projective subgroup
(X l.1546–1551). -/
def translationParameters (H : Subgroup PSL(2, F)) : AddSubgroup F where
  carrier := {a | translation F (Multiplicative.ofAdd a) ∈ H}
  zero_mem' := by change translation F 1 ∈ H; rw [map_one]; exact H.one_mem
  add_mem' ha hb := by
    change translation F (Multiplicative.ofAdd _ * Multiplicative.ofAdd _) ∈ H
    exact map_mul (translation F) _ _ ▸ H.mul_mem ha hb
  neg_mem' ha := by
    change translation F (Multiplicative.ofAdd _)⁻¹ ∈ H
    exact map_inv (translation F) _ ▸ H.inv_mem ha

/-- The multiplier of the upper triangular part of a projective subgroup
(X l.1546–1551). -/
noncomputable def stabilizerMultiplier (H : Subgroup PSL(2, F)) :
    MulAction.stabilizer H (infinity F) →* Fˣ :=
  (multiplier F).comp
    { toFun := fun g ↦ ⟨g.val.val, g.property⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }

/-- The kernel of the subgroup stabilizer's multiplier is parametrized by the
translations lying in the subgroup (X l.1546–1551). -/
noncomputable def translationParametersEquivKer (H : Subgroup PSL(2, F)) :
    translationParameters H ≃ (stabilizerMultiplier H).ker :=
  Equiv.ofBijective
    (fun a ↦ ⟨⟨⟨translation F (Multiplicative.ofAdd a.val), a.property⟩,
      translation_smul_infinity a.val⟩, (multiplier_eq_one_iff _).mpr ⟨a.val, rfl⟩⟩)
    ⟨fun x y h ↦ Subtype.ext (translation_injective
      (congrArg (fun z : (stabilizerMultiplier H).ker ↦ z.val.val.val) h)),
    fun g ↦ by
      have he := (multiplier_eq_one_iff ⟨g.val.val.val, g.val.property⟩).mp g.property
      obtain ⟨a, ha⟩ := he
      have hm : translation F (Multiplicative.ofAdd a) ∈ H := by
        rw [← ha]
        exact g.val.val.property
      exact ⟨⟨a, hm⟩, Subtype.ext (Subtype.ext (Subtype.ext ha.symm))⟩⟩

/-- The order of the stabilizer is the translation count times the multiplier
count (X l.1546–1551). -/
theorem card_stabilizer_eq_card_translationParameters_mul_card_multiplier (H : Subgroup PSL(2, F)) :
    Nat.card (MulAction.stabilizer H (infinity F)) =
      Nat.card (translationParameters H) * Nat.card (stabilizerMultiplier H).range := by
  rw [Nat.card_congr (translationParametersEquivKer H), Subgroup.card_ker_mul_card_range]

/-- Multipliers of the subgroup stabilizer preserve its translation parameters
(X l.1546–1551). -/
theorem mul_mem_translationParameters (H : Subgroup PSL(2, F))
    (g : (stabilizerMultiplier H).range) {a : F} (ha : a ∈ translationParameters H) :
    (g.val : F) * a ∈ translationParameters H := by
  obtain ⟨u, hu⟩ := g.property
  have he := mul_translation_eq_translation_mul ⟨u.val.val, u.property⟩ a
  have he' : u.val.val * translation F (Multiplicative.ofAdd a) * u.val.val⁻¹ =
      translation F (Multiplicative.ofAdd ((stabilizerMultiplier H u : Fˣ) * a)) :=
    (mul_inv_eq_iff_eq_mul).mpr he
  rw [← hu]
  change translation F (Multiplicative.ofAdd _) ∈ H
  rw [← he']
  exact H.mul_mem (H.mul_mem u.val.property ha) (H.inv_mem u.val.property)

/-- On any nonzero translation parameter the multipliers act freely, so their
number is strictly smaller than the size of the translation group
(X l.1546–1551). -/
theorem card_multiplier_lt_card_translationParameters [Finite F] (H : Subgroup PSL(2, F))
    {a : F} (ha : a ∈ translationParameters H) (ha₀ : a ≠ 0) :
    Nat.card (stabilizerMultiplier H).range < Nat.card (translationParameters H) := by
  let f (g : (stabilizerMultiplier H).range) : translationParameters H :=
    ⟨(g.val : F) * a, mul_mem_translationParameters H g ha⟩
  have hf : Function.Injective f := fun g h he ↦ Subtype.ext (Units.ext
    (mul_right_cancel₀ ha₀ (congrArg Subtype.val he)))
  have hns : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨g, hg⟩ := hs 0
    exact mul_ne_zero (Units.ne_zero g.val) ha₀ (congrArg Subtype.val hg)
  let : Fintype (stabilizerMultiplier H).range := Fintype.ofFinite _
  let : Fintype (translationParameters H) := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective f hf hns

/-- If the nonzero translation group is proper, its stabilizer has at most
`⌊√q⌋ - 1` multipliers (X l.1546–1551). -/
theorem card_multiplier_add_one_le_sqrt [Finite F] (H : Subgroup PSL(2, F))
    (hH : translationParameters H ≠ ⊤) {a : F} (ha : a ∈ translationParameters H)
    (ha₀ : a ≠ 0) :
    Nat.card (stabilizerMultiplier H).range + 1 ≤ (Nat.card F).sqrt := by
  let L := translationMultiplierField (translationParameters H)
  let f (g : (stabilizerMultiplier H).range) : L :=
    ⟨g.val, fun _ hx ↦ mul_mem_translationParameters H g hx⟩
  have hf : Function.Injective f := fun g h he ↦ Subtype.ext (Units.ext (congrArg Subtype.val he))
  have hns : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨g, hg⟩ := hs 0
    exact Units.ne_zero g.val (congrArg Subtype.val hg)
  have hl : Nat.card L ≤ (Nat.card F).sqrt :=
    Nat.le_sqrt'.mpr (card_sq_translationMultiplierField_le hH ha ha₀)
  let : Fintype (stabilizerMultiplier H).range := Fintype.ofFinite _
  let : Fintype L := Fintype.ofFinite _
  have hlt : Nat.card (stabilizerMultiplier H).range < Nat.card L := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_injective_not_surjective f hf hns
  exact hlt.trans_le hl


/-- At infinity, the order-`p` elements of the stabilizer are exactly the
nonidentity translations (X l.1546–1551). -/
theorem card_orderOf_stabilizer_eq_card_translationParameters_sub_one
    [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p] (H : Subgroup PSL(2, F)) :
    Nat.card {g : MulAction.stabilizer H (infinity F) // orderOf g = p} =
      Nat.card (translationParameters H) - 1 := by
  classical
  let S := MulAction.stabilizer H (infinity F)
  let m := stabilizerMultiplier H
  have horder (g : S) : orderOf g = p ↔ m g = 1 ∧ g ≠ 1 := by
    have hp : 1 ≠ p := (Fact.out : Nat.Prime p).ne_one.symm
    by_cases hg : g = 1
    · simp [hg, hp]
    · have hne : g.val.val ≠ 1 := fun h ↦ hg (Subtype.ext (Subtype.ext h))
      let u : MulAction.stabilizer PSL(2, F) (infinity F) := ⟨g.val.val, g.property⟩
      have he := multiplier_eq_one_iff_orderOf (p := p) u hne
      have ho : orderOf u.val = orderOf g :=
        (Subgroup.orderOf_coe g.val).trans (Subgroup.orderOf_coe g)
      rw [ho] at he
      exact he.symm.trans (and_iff_left hg).symm
  have e : {g : S // orderOf g = p} ≃ {g : m.ker // g ≠ 1} :=
    ⟨fun g ↦ ⟨⟨g.val, (horder g.val).mp g.property |>.1⟩,
      fun h ↦ (horder g.val).mp g.property |>.2 (congrArg Subtype.val h)⟩,
     fun g ↦ ⟨g.val.val, (horder g.val.val).mpr ⟨g.val.property,
       fun h ↦ g.property (Subtype.ext h)⟩⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_congr (translationParametersEquivKer H)]
  change Nat.card {g : m.ker // g ≠ 1} = Nat.card m.ker - 1
  let : Fintype m.ker := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp

/-- A nonunipotent element fixing infinity has order bounded by the size of
the multiplier group of the subgroup stabilizer (X l.1546–1551). -/
theorem orderOf_le_card_multiplier [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]
    (H : Subgroup PSL(2, F)) (g : MulAction.stabilizer H (infinity F))
    (hne : g.val.val ≠ 1) (hg : orderOf g ≠ p) :
    orderOf g ≤ Nat.card (stabilizerMultiplier H).range := by
  let u : MulAction.stabilizer PSL(2, F) (infinity F) := ⟨g.val.val, g.property⟩
  have he : orderOf u.val = orderOf g :=
    (Subgroup.orderOf_coe g.val).trans (Subgroup.orderOf_coe g)
  have hmult : multiplier F u ≠ 1 := fun h ↦ hg
    (he ▸ (multiplier_eq_one_iff_orderOf (p := p) u hne).mp h)
  have horder : orderOf g = orderOf (stabilizerMultiplier H g) := by
    exact (he.symm.trans (Subgroup.orderOf_coe u)).trans (orderOf_eq_orderOf_multiplier u hmult)
  rw [horder]
  exact Nat.le_of_dvd Nat.card_pos ((stabilizerMultiplier H).range.orderOf_dvd_natCard
    ⟨g, rfl⟩)

end ExoticS4.Characters.ProjectiveLine
