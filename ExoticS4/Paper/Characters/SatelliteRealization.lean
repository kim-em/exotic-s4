module

public import ExoticS4.Lib.Algebra.IntegralMeridian
public import ExoticS4.Paper.Manifold.SatelliteGroup

/-!
# Gluing vertex representations on a knot bar

X l.2132-2136 uses the link and companion representations on the satellite of
X l.956-961, and then attaches the free pair along the meridian (X l.857-888).
Both constructions below act on the groups presented by the indicated
relations. The input consists of actual determinant-one representations.
-/

@[expose] public section

namespace ExoticS4.Characters.SatelliteRealization

open Matrix SL2 PeripheralTrace KnotBar.Satellite

section Basis

variable {K : Type*} [CommRing K]

local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) K

/-- Change basis by an element of `GL₂` in a determinant-one representation. -/
def changeBasis (C : Matˣ) : SL₂ →* SL₂ where
  toFun g := ⟨(C : Mat) * (g : Mat) * ↑(C⁻¹), by
    rw [Matrix.det_mul, Matrix.det_mul, g.det_coe, mul_one, ← Matrix.det_mul]
    simp⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := by
    apply Subtype.ext
    change (C : Mat) * ((g : Mat) * h) * (↑(C⁻¹) : Mat) =
      ((C : Mat) * g * (↑(C⁻¹) : Mat)) * ((C : Mat) * h * (↑(C⁻¹) : Mat))
    simp [mul_assoc]

@[simp] theorem trace_changeBasis (C : Matˣ) (g : SL₂) :
    tr (changeBasis C g) = tr g := by
  change ((C : Mat) * (g : Mat) * (↑(C⁻¹) : Mat)).trace = (g : Mat).trace
  rw [Matrix.trace_mul_comm, ← mul_assoc]
  simp

private theorem eq_changeBasis_of_intertwines (C : Matˣ) (g h : SL₂)
    (hc : (g : Mat) * C = (C : Mat) * h) : g = changeBasis C h := by
  apply Subtype.ext
  change (g : Mat) = (C : Mat) * (h : Mat) * (↑(C⁻¹) : Mat)
  rw [← hc, mul_assoc]
  simp

end Basis

section Integral

variable {K : Type*} [CommRing K] [IsLocalRing K]
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) K

/-- Matching three peripheral traces suffices to glue the representations of the
link and companion groups. The distinguished regular element is the longitude
of the crossing circle, identified with the meridian of the companion. -/
theorem exists_integral_satellite_rep {L T : Type*} [Group L] [Group T]
    (mJ lJ : L) (mT lT : T) (hJ : Commute mJ lJ) (hT : Commute lT mT)
    (ρ : L →* SL₂) (σ : T →* SL₂)
    (hm : tr (ρ lJ) = tr (σ mT)) (hl : tr (ρ mJ) = tr (σ lT))
    (hp : tr (ρ (lJ * mJ)) = tr (σ (mT * lT))) (hreg : IsUnit (tr (ρ lJ) ^ 2 - 4)) :
    ∃ (R : GroupOf mJ lJ mT lT →* SL₂) (C : Matˣ),
      (∀ x, R (link mJ lJ mT lT x) = ρ x) ∧
      ∀ y, R (companion mJ lJ mT lT y) = changeBasis C (σ y) := by
  obtain ⟨C, hC⟩ := exists_integral_meridian_intertwiner (ρ lJ) (σ mT) hm hreg
  have hg (g h : SL₂) (c : Commute g h) : Commute (g : Mat) (h : Mat) :=
    congrArg (fun x : SL₂ => (x : Mat)) c.eq
  have hC' := intertwines_of_trace_pairings_of_unit (ρ lJ) (σ mT) (ρ mJ) (σ lT) (C : Mat) hm
    hreg hC (hg _ _ (hJ.map ρ)) (hg _ _ (hT.map σ)) hl
    (by simpa only [map_mul, tr, SpecialLinearGroup.coe_mul] using hp)
  let σ' := (changeBasis C).comp σ
  have hm' : ρ lJ = σ' mT := eq_changeBasis_of_intertwines C _ _ hC
  have hl' : ρ mJ = σ' lT := eq_changeBasis_of_intertwines C _ _ hC'
  exact ⟨lift mJ lJ mT lT ρ σ' hl' hm', C,
    lift_link mJ lJ mT lT ρ σ' hl' hm', lift_companion mJ lJ mT lT ρ σ' hl' hm'⟩

end Integral

variable {K : Type*} [Field K]
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) K

/-- Matching three peripheral traces suffices to glue the representations of the
link and companion groups. The distinguished regular element is the longitude
of the crossing circle, identified with the meridian of the companion. -/
theorem exists_satellite_rep {L T : Type*} [Group L] [Group T]
    (mJ lJ : L) (mT lT : T) (hJ : Commute mJ lJ) (hT : Commute lT mT)
    (ρ : L →* SL₂) (σ : T →* SL₂)
    (hm : tr (ρ lJ) = tr (σ mT)) (hl : tr (ρ mJ) = tr (σ lT))
    (hp : tr (ρ (lJ * mJ)) = tr (σ (mT * lT))) (hreg : tr (ρ lJ) ^ 2 ≠ 4) :
    ∃ (R : GroupOf mJ lJ mT lT →* SL₂) (C : Matˣ),
      (∀ x, R (link mJ lJ mT lT x) = ρ x) ∧
      ∀ y, R (companion mJ lJ mT lT y) = changeBasis C (σ y) :=
  exists_integral_satellite_rep mJ lJ mT lT hJ hT ρ σ hm hl hp
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hreg))

/-- Attach the free pair along `ab = μ` by one further change of basis.
The knot-side representation is preserved on every element, and the free-side
representation is conjugated by the same matrix on every word. -/
theorem exists_knotBar_rep {π : Type*} [Group π] (μ : π) (ρ : π →* SL₂)
    (σ : FreeGroup (Fin 2) →* SL₂)
    (hm : tr (ρ μ) = tr (σ (FreeGroup.of 0 * FreeGroup.of 1)))
    (hreg : tr (ρ μ) ^ 2 ≠ 4) :
    ∃ (R : Pi1.KnotBarGroup π μ →* SL₂) (C : Matˣ),
      (∀ x : π, R (QuotientGroup.mk (Monoid.Coprod.inr x)) = ρ x) ∧
      ∀ w : FreeGroup (Fin 2),
        R (QuotientGroup.mk (Monoid.Coprod.inl w)) = changeBasis C (σ w) := by
  obtain ⟨C, hC⟩ := exists_meridian_intertwiner _ _ hm hreg
  let σ' := (changeBasis C).comp σ
  have he : σ' (FreeGroup.of 0 * FreeGroup.of 1) = ρ μ :=
    (eq_changeBasis_of_intertwines C _ _ hC).symm
  let f := Monoid.Coprod.lift σ' ρ
  have hf : Subgroup.normalClosure {Pi1.knotBarRel π μ} ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    change f (Monoid.Coprod.inl (FreeGroup.of 0 * FreeGroup.of 1) * (Monoid.Coprod.inr μ)⁻¹) = 1
    rw [map_mul, map_inv]
    change σ' (FreeGroup.of 0 * FreeGroup.of 1) * (ρ μ)⁻¹ = 1
    rw [he, mul_inv_cancel]
  refine ⟨QuotientGroup.lift _ f hf, C, ?_, ?_⟩
  · intro x
    simp [f]
  · intro w
    simp [f, σ']

end ExoticS4.Characters.SatelliteRealization
