/- The phase from the two active external turnbacks in MWW lines 586–601, 686–694. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3EqualGrade
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SignedAssembly

/-!
# The local RIII phase and the RII half-state signs

A placement that reads the same spectator half-state at both ends and reads
the indicated active smoothing at the remaining slot has precisely the
coefficient phase. Reordering the slots does not change the RII sign.
-/

public section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open SweepAround

private theorem halfTurnbackCount_snoc {n : ℕ} (rest : Fin n → Bool) (a : Bool) :
    halfTurnbackCount (Fin.snoc rest a) = halfTurnbackCount rest + a.toNat := by
  simp [halfTurnbackCount, Fin.sum_univ_castSucc]

private theorem halfTurnbackCount_perm {n : ℕ} (e : Equiv.Perm (Fin n))
    (state : Fin n → Bool) :
    halfTurnbackCount (state ∘ e) = halfTurnbackCount state :=
  Equiv.sum_comp e (fun i => (state i).toNat)

/-- On a placed half-state identified with the active turnback and a common
spectator state, the product of the two RII signs is the local RIII phase.
The two endpoint orders can be chosen independently. MWW lines 586–601 and
686–694. -/
theorem sweepExternalPhase_eq_halfSign {R : Type*} [CommRing R] {n : ℕ}
    (x y : SweepResolution) (rest : Fin n → Bool)
    (sourceOrder targetOrder : Equiv.Perm (Fin (n + 1))) :
    sweepExternalPhase (R := R) x y =
      riiSign (halfTurnbackCount (Fin.snoc rest x.1.1 ∘ sourceOrder)) *
        riiSign (halfTurnbackCount (Fin.snoc rest y.1.2 ∘ targetOrder)) := by
  rw [halfTurnbackCount_perm, halfTurnbackCount_perm, halfTurnbackCount_snoc,
    halfTurnbackCount_snoc]
  simp only [sweepExternalPhase, riiSign, pow_add]
  have h := riiSign_sq (R := R) (halfTurnbackCount rest)
  simp only [riiSign] at h
  calc
    _ = 1 * ((-1 : R) ^ x.1.1.toNat * (-1 : R) ^ y.1.2.toNat) := (one_mul _).symm
    _ = ((-1 : R) ^ halfTurnbackCount rest * (-1 : R) ^ halfTurnbackCount rest) *
        ((-1 : R) ^ x.1.1.toNat * (-1 : R) ^ y.1.2.toNat) :=
      congrArg (· * ((-1 : R) ^ x.1.1.toNat * (-1 : R) ^ y.1.2.toNat)) h.symm
    _ = _ := by ring

end ExoticS4.Gl2.Tangle.ReidemeisterThree
