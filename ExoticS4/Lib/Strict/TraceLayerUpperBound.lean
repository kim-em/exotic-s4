/-
Upper bounds for the normalized cyclic layers.
X l.5857–5864.
-/
module

public import ExoticS4.Lib.Strict.TraceLengthBound
public import ExoticS4.Lib.Homological.GComplexInverse
public import ExoticS4.Lib.Homological.UpperBound

/-!
# Homological upper bounds for normalized cyclic layers

The identity quotient preserves the bound at zero. A length-`n` tail uses
`n` suspended reduced arrows and an unsuspended coefficient. This gives
the stronger bound `m - n` when the coefficient has bound `m`.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Trace

open DGCat GComplex

variable {k : Type} [Field k] {C : DGCat k}

private theorem identities_le_degree_zero (a b : C.Obj) :
    identities C a b ≤ (C.Hom a b).deg 0 0 :=
  Submodule.span_le.mpr (by
    rintro f ⟨rfl, rfl⟩
    exact C.id_deg a)

/-- Reduction by scalar identities preserves the nonpositive Hom bound.
The removed subcomplex is supported at bidegree `(0,0)` (X l.5862–5864). -/
theorem reducedCohHLE (a b : C.Obj) (h : (C.Hom a b).CohHLE 0) :
    (reducedComplex C a b).CohHLE 0 := by
  apply h.quotient
  intro i q hi
  rw [eq_bot_iff]
  intro x hx
  have h00 := identities_le_degree_zero a b x.property
  have hproj := (C.Hom a b).proj_of_mem (i, q) hx
  have hproj0 := (C.Hom a b).proj_of_mem_ne (p := (i, q)) (r := (0, 0))
    (fun e => by have := congrArg Prod.fst e; omega) h00
  exact (Submodule.mem_bot k).mpr (Subtype.ext (hproj.symm.trans hproj0))

variable (P : Bimodule C C)
  (hHom : ∀ a b, (C.Hom a b).CohHLE 0) {bound : ℤ}
  (hP : ∀ a b, (P.obj a b).CohHLE bound)

include hHom hP in
/-- After suspending the arrows, a normalized tail of length `n` has
cohomology supported in `h ≤ bound - n` (X l.5862–5864). -/
theorem tailCohHLE (a : C.Obj) (n : ℕ) (c : C.Obj) :
    (tailComplex P a n c).CohHLE (bound - n) := by
  induction n generalizing c with
  | zero => simpa only [tailComplex, Nat.cast_zero, sub_zero] using hP a c
  | succ n ih =>
    apply CohHLE.sum
    intro b
    have ht := ((reducedCohHLE b c (hHom b c)).shift).tensor (ih b)
    convert ht using 1
    omega

include hHom hP in
/-- The length-`n` cyclic layer inherits the normalized tail bound
(X l.5862–5864). -/
theorem layerCohHLE (n : ℕ) : (layerComplex P n).CohHLE (bound - n) := by
  apply CohHLE.sum
  intro a
  let E := tailEquiv P a n a
  let ψ := transportInv (tailComplex P a n a) E
  exact CohHLE.of_injective ψ (ψ.quasiIso_of_bijective E.symm.bijective).1
    (tailCohHLE P hHom hP a n a)

include hHom hP in
/-- The realized cyclic bar has the same uniform bound as its coefficient,
provided that the seam Homs are cohomologically nonpositive (X l.5862–5864). -/
theorem complexCohHLE : (complex P).CohHLE bound :=
  cohHLE_of_layer P fun n h q hh => layerCohHLE P hHom hP n h q
    ((sub_le_self bound (Int.natCast_nonneg n)).trans_lt hh)

omit hHom hP in
/-- The strict pants trace has no positive cohomology when its generators'
ordinary and transported Homs are cohomologically nonpositive
(X l.5862–5864). -/
theorem twistedDiagonalCohHLE (T : DGFunctor C C)
    (hHom : ∀ a b, (C.Hom a b).CohHLE 0)
    (hTwisted : ∀ a b, (C.Hom a (T.obj b)).CohHLE 0) :
    (twistedComplex (Bimodule.diagonal C) T).CohHLE 0 :=
  complexCohHLE ((Bimodule.diagonal C).twist T) hHom hTwisted

end ExoticS4.Strict.Trace
