module

public import ExoticS4.Paper.ChargeTorsion
public import ExoticS4.Paper.NeutralSewing.InterfaceCharge
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Structure of the interface charge groups

For the finite interface and slot presentations of X l.2692–2710, 2763–2812,
the torsion subgroup is finite and the quotient by torsion is free of finite rank.
-/

public section

namespace ExoticS4.ChargeStructure

open AddCommGroup Submodule
open scoped DirectSum

variable (G : Type*) [AddCommGroup G] [Module.Finite ℤ G]

/-- The torsion subgroup of a finitely generated abelian group is finite
(structure theorem applied in X l.2790–2796). -/
theorem fg_torsion_finite : Finite (AddCommGroup.torsion G) := by
  rw [← torsion_int]
  exact Module.finite_of_fg_torsion (Submodule.torsion ℤ G) (@torsion_isTorsion ℤ G _ _ _)

/-- The quotient by torsion is free of finite rank (X l.2790–2796). -/
theorem torsionQuotient_free :
    ∃ r : ℕ, Nonempty ((G ⧸ AddCommGroup.torsion G) ≃+ (Fin r → ℤ)) := by
  rw [← torsion_int]
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := G ⧸ Submodule.torsion ℤ G)
  exact ⟨r, ⟨b.equivFun.toAddEquiv⟩⟩

/-- Splitting off the free quotient gives the free and torsion summands
of a finitely generated abelian group (X l.2790–2796). -/
theorem free_prod_torsion :
    ∃ r : ℕ, Nonempty (G ≃+ (Fin r → ℤ) × AddCommGroup.torsion G) := by
  obtain ⟨r, ⟨e⟩⟩ := torsionQuotient_free G
  rw [← torsion_int] at e ⊢
  let T := Submodule.torsion ℤ G
  obtain ⟨s, hs⟩ := Module.projective_lifting_property _ LinearMap.id T.mkQ_surjective
  have split := lequivProdOfRightSplitExact T.injective_subtype
    (T.range_subtype.trans T.ker_mkQ.symm) hs
  exact ⟨r, ⟨split.symm.toAddEquiv.trans (AddEquiv.prodComm.trans
    (e.prodCongr (AddEquiv.refl _)))⟩⟩

/-- The torsion summand is a finite direct sum of cyclic groups (X l.2790–2796). -/
theorem exists_torsion_equiv_directSum_zmod :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ),
      (∀ i, 1 < d i) ∧ Nonempty (AddCommGroup.torsion G ≃+ ⨁ i, ZMod (d i)) := by
  have := fg_torsion_finite G
  exact equiv_directSum_zmod_of_finite' _

open NeutralSewing

variable {Slot Piece Match : Type}

/-- Free and torsion summands of the incidence quotient (X l.2692–2710). -/
theorem incidenceCharge_structure [Finite Slot] (I : Interface Slot Piece) :
    Finite (AddCommGroup.torsion I.IncidenceCharge) ∧
      ∃ r : ℕ, Nonempty (I.IncidenceCharge ≃+ (Fin r → ℤ) ×
      AddCommGroup.torsion I.IncidenceCharge) := by
  have := Interface.incidenceCharge_fg I
  exact ⟨fg_torsion_finite _, free_prod_torsion _⟩

/-- Free and torsion summands of the match quotient (X l.2763–2792). -/
theorem matchCharge_structure [Fintype Slot] [Finite Match] (I : Interface Slot Piece)
    (M : Interface.MatchMarks Slot Match) :
    Finite (AddCommGroup.torsion (I.MatchCharge M)) ∧
      ∃ r : ℕ, Nonempty (I.MatchCharge M ≃+ (Fin r → ℤ) ×
      AddCommGroup.torsion (I.MatchCharge M)) := by
  have := Interface.matchCharge_fg I M
  exact ⟨fg_torsion_finite _, free_prod_torsion _⟩

open ChargeTorsion

/-- In the slot presentation the torsion summand has exponent two (X l.2805–2844). -/
theorem slotChargeGroup_structure :
    Finite (AddCommGroup.torsion SlotChargeGroup) ∧
    (∃ r : ℕ, Nonempty (SlotChargeGroup ≃+ (Fin r → ℤ) × AddCommGroup.torsion SlotChargeGroup)) ∧
      ∀ x : AddCommGroup.torsion SlotChargeGroup, 2 • x = 0 := by
  have : IsAddFG slotLattice := Interface.addSubgroup_intPi_fg slotLattice
  have : IsAddFG SlotChargeGroup := Interface.quotient_fg _
  refine ⟨fg_torsion_finite _, free_prod_torsion _, fun x => slotChargeTorsionEquiv.injective ?_⟩
  rw [map_nsmul, map_zero]
  exact two_nsmul_matchChargeTorsion (slotChargeTorsionEquiv x)

end ExoticS4.ChargeStructure
