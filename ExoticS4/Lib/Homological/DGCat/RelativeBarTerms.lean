/-
The normalized relative bar terms and their lower bounds (X l.3806–3811, 8148–8152).
-/
module

public import ExoticS4.Lib.Homological.DGCat.DerivedChangeOfRings
public import ExoticS4.Lib.Homological.DGCat.RelativeBarLayers
public import ExoticS4.Lib.Homological.DGCat.RelativeBarShift

/-!
# The normalized relative bar terms

Each unshifted term is an actual induced left module. The change-of-rings
map and the bar associator move its cofiber letters onto the right test,
where strictness increases the bound once per letter.
-/

@[expose] public section

namespace ExoticS4.DGCat

open Strict GComplex

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- The restricted left coefficient after tensoring with `n` relative cofiber letters
(X l.8148–8151). -/
noncomputable def DGFunctor.relativeLeftTerm (F : DGFunctor C D) (L : D.LeftModule) :
    ℕ → C.LeftModule
  | 0 => F.restrictLeft L
  | n + 1 => F.relativeCofiber.tensorLeft (F.relativeLeftTerm L n)

/-- The unshifted left `D`-module `D ⊗ᴸ_C cofib(C → D)^{⊗ᴸ_C n} ⊗ᴸ_C L|_C`
(X l.8148–8151). -/
noncomputable def DGFunctor.relativeLayer (F : DGFunctor C D) (L : D.LeftModule)
    (n : ℕ) : D.LeftModule :=
  F.induceLeft (F.relativeLeftTerm L n)

/-- Testing against one cofiber raises the right module's bound by one (X l.3808–3810). -/
theorem DGFunctor.relativeCofiber_test_cohGE (F : DGFunctor C D) (hF : F.IsStrict)
    (M : C.RightModule) {n : ℤ} (hM : M.CohGE n) :
    (F.relativeCofiber.tensorRight M).CohGE (n + 1) := fun c =>
  show (barTensor M (F.relativeCofiber.left c)).CohGE (n + 1) from by
    rw [F.relativeCofiber_left, add_comm n 1]
    exact (hF c).1.add_test_bound M hM

private theorem relativeLeftTerm_cohGE (F : DGFunctor C D) (hF : F.IsStrict)
    (L : D.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d)
    (n : ℕ) (M : C.RightModule) {m : ℤ} (hM : M.CohGE m) :
    (barTensor M (F.relativeLeftTerm L n)).CohGE (d + m + n) := by
  induction n generalizing M m with
  | zero => simpa [DGFunctor.relativeLeftTerm] using hL.add_test_bound M hM
  | succ n ih =>
    have h := ih (F.relativeCofiber.tensorRight M)
      (F.relativeCofiber_test_cohGE hF M hM)
    have ha := barModuleAssoc_quasiIso M F.relativeCofiber (F.relativeLeftTerm L n)
    have h' := GComplex.CohGE.of_injective _ ha.1 h
    simpa only [DGFunctor.relativeLeftTerm, Nat.cast_succ, add_assoc, add_comm, add_left_comm]
      using h'

/-- The unshifted tested term has diagonal bound `d + n` when the restricted
left module has bound `d` and the right test is connective (X l.3808–3811). -/
theorem DGFunctor.relativeLayer_cohGE {K : Type} [Field K] {A B : DGCat K}
    (F : DGFunctor A B) (hF : F.IsStrict) (M : B.RightModule) (hM : M.CohGE 0)
    (L : B.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) (n : ℕ) :
    (barTensor M (F.relativeLayer L n)).CohGE (d + n) :=
  (F.derivedChangeOfRings_cohGE_iff M (F.relativeLeftTerm L n) (d + n)).2
    (by simpa only [add_zero] using
      relativeLeftTerm_cohGE F hF L hL n (F.restrictRight M) (fun c => hM (F.obj c)))

/-- The tested length-`n` coefficient, with its homological shift by `-n`
in the direct-sum relative realization (X l.8148–8152). -/
noncomputable def DGFunctor.shiftedRelativeLayer (F : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule) (n : ℕ) : GComplex k :=
  (GComplex.shift^[n]) (barTensor M (F.relativeLayer L n))

private theorem iterate_shift_cohGE {T : GComplex k} {d : ℤ} (n : ℕ)
    (hT : T.CohGE (d + n)) : ((GComplex.shift^[n]) T).CohGE d := by
  induction n generalizing T with
  | zero => simpa using hT
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((GComplex.shift_cohGE_iff T (d + n)).2
      (by simpa only [Nat.cast_succ, add_assoc] using hT))

/-- The homological shift at length `n` cancels the increase by `n`
from the cofiber factors (X l.3810–3811, 8150–8152). -/
theorem DGFunctor.shiftedRelativeLayer_cohGE {K : Type} [Field K] {A B : DGCat K}
    (F : DGFunctor A B) (hF : F.IsStrict) (M : B.RightModule) (hM : M.CohGE 0)
    (L : B.LeftModule) {d : ℤ} (hL : (F.restrictLeft L).HasRelativeBound d) (n : ℕ) :
    (F.shiftedRelativeLayer M L n).CohGE d :=
  iterate_shift_cohGE n (F.relativeLayer_cohGE hF M hM L hL n)

end ExoticS4.DGCat
