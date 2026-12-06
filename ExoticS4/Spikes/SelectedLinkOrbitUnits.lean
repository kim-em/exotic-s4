import ExoticS4.Paper.Characters.ProjectiveOrbitTraceTest
import ExoticS4.Spikes.SelectedDetectionLinks

/-!
# Squared-word commutator units on the two selected link branches

On the common valuation ring of the detection branches, the squared-word test
of X l.1537–1552 is integral in the meridian and product traces. Its residue
on each branch is nonzero (X l.1353–1377).
-/

open ExoticS4.Characters ExoticS4.Characters.ProjectiveLine IsLocalRing

namespace ExoticS4.Spikes.U04Periodic

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

variable {K : Type*} [Field K] [Algebra (ZMod 41) K] {V : ValuationSubring K}

/-- Integral trace expression for the defect of the two squared strand meridians. -/
def SelectedLink.orbitDefect {x : K} {n : ℤ} {t₀ c₀ : ResidueField V}
    (M : SelectedLink V x n t₀ c₀) : V :=
  M.c ^ 4 * (M.t - 2) * (M.t + 2 - M.c ^ 2)

/-- The integral expression reads the squared-word commutator on the actual strand matrices. -/
theorem SelectedLink.coe_orbitDefect {x : K} {n : ℤ} {t₀ c₀ : ResidueField V}
    (M : SelectedLink V x n t₀ c₀) : (M.orbitDefect : K) = squareWordDefect M.u M.v := by
  rw [squareWordDefect_eq, DoubleTwist.trace_commutator_eq M.first_trace M.second_trace,
    M.product_trace, M.first_trace, M.second_trace]
  change (M.c : K) ^ 4 * ((M.t : K) - 2) * ((M.t : K) + 2 - (M.c : K) ^ 2) = _
  ring

/-- The two trace coordinates determine the specialization of the defect. -/
theorem SelectedLink.residue_orbitDefect {x : K} {n : ℤ} {t₀ c₀ : ResidueField V}
    (M : SelectedLink V x n t₀ c₀) :
    residue V M.orbitDefect = c₀ ^ 4 * (t₀ - 2) * (t₀ + 2 - c₀ ^ 2) := by
  simp only [SelectedLink.orbitDefect, map_mul, map_pow, map_sub, map_ofNat, map_add,
    M.meridian_residue, M.product_residue]

/-- The squared-word defects at the two ordered detection links come from
units of their common valuation ring, with residues 22 and 23 respectively.
The identifications in the ambient field use the matrices on the selected branches. -/
theorem selected_link_orbit_units {x y : K}
    (M : SelectedLink V x (-558094) 22 23) (N : SelectedLink V y (-40346) 13 23) :
    ∃ a b : Vˣ,
      residue V a = 22 ∧ ((a : V) : K) = squareWordDefect M.u M.v ∧
      residue V b = 23 ∧ ((b : V) : K) = squareWordDefect N.u N.v := by
  let : CharP K 41 := charP_of_injective_algebraMap (algebraMap (ZMod 41) K).injective 41
  let : CharP V 41 := V.subtype.charP Subtype.val_injective 41
  let f := (residue V).comp (ZMod.castHom (dvd_refl 41) V)
  have hM : residue V M.orbitDefect = 22 := by
    rw [M.residue_orbitDefect]
    simpa only [map_mul, map_pow, map_sub, map_ofNat, map_add] using congrArg f
      (by decide : (23 : ZMod 41) ^ 4 * (22 - 2) * (22 + 2 - 23 ^ 2) = 22)
  have hN : residue V N.orbitDefect = 23 := by
    rw [N.residue_orbitDefect]
    simpa only [map_mul, map_pow, map_sub, map_ofNat, map_add] using congrArg f
      (by decide : (23 : ZMod 41) ^ 4 * (13 - 2) * (13 + 2 - 23 ^ 2) = 23)
  have hMu : IsUnit M.orbitDefect := (residue_ne_zero_iff_isUnit _).mp (by
    rw [hM]
    simpa only [map_ofNat, map_zero] using f.injective.ne (by decide : (22 : ZMod 41) ≠ 0))
  have hNu : IsUnit N.orbitDefect := (residue_ne_zero_iff_isUnit _).mp (by
    rw [hN]
    simpa only [map_ofNat, map_zero] using f.injective.ne (by decide : (23 : ZMod 41) ≠ 0))
  exact ⟨hMu.unit, hNu.unit, hMu.unit_spec.symm ▸ hM, hMu.unit_spec.symm ▸ M.coe_orbitDefect,
    hNu.unit_spec.symm ▸ hN, hNu.unit_spec.symm ▸ N.coe_orbitDefect⟩

end ExoticS4.Spikes.U04Periodic
