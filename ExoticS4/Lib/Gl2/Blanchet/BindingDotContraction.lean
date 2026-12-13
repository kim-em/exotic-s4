module

public import ExoticS4.Lib.Gl2.Blanchet.BoundaryDotAction

/-!
# Dot movement in arbitrary closed Blanchet contractions

The dot matrix may be moved between the two ordered sides of any
binding in the full state sum. All other bindings and facet states
remain arbitrary (BHPW (2.8), l.500–502, l.762–767).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra

namespace BindingDot

variable {B : Type} [Fintype B]

open Classical in
/-- Separate the two indices of one specified binding from all others,
without exchanging its ordered sides (BHPW l.478–487, 730–747). -/
def split (s : B) : ((B × Fin 2) → Fin 2) ≃
    (Fin 2 × Fin 2) × (({t : B // t ≠ s} × Fin 2) → Fin 2) where
  toFun i := ((i (s, 0), i (s, 1)), fun t => i (t.1, t.2))
  invFun k t := if h : t.1 = s then (if t.2 = 0 then k.1.1 else k.1.2)
    else k.2 (⟨t.1, h⟩, t.2)
  left_inv := by
    intro i
    funext ⟨t, j⟩
    fin_cases j <;> by_cases h : t = s <;> simp [h]
  right_inv := by
    rintro ⟨⟨a, b⟩, i⟩
    ext t <;> simp_all
    simp [t.1.property]

omit [Fintype B] in
open Classical in
/-- Updating one specified side changes only its separated binding
coordinate (BHPW l.478–487, 762–767). -/
theorem split_update (s : B) (a : Fin 2 × Fin 2)
    (i : ({t : B // t ≠ s} × Fin 2) → Fin 2) (j k : Fin 2) :
    @Function.update (B × Fin 2) (fun _ => Fin 2)
      (fun a b => Classical.propDecidable (a = b)) ((split s).symm (a, i)) (s, j) k =
      (split s).symm ((if j = 0 then (k, a.2) else (a.1, k)), i) := by
  funext ⟨t, l⟩
  fin_cases j <;> fin_cases l <;> by_cases h : t = s <;>
    simp [split, h]

variable (R : Type*) [CommRing R]

/-- The ordered binding weight in the closed Blanchet evaluation
(BHPW (2.23), l.730–747). -/
def weight (i : (B × Fin 2) → Fin 2) : Coeff R :=
  ∏ s, seam R (RankTwo.basis R (i (s, 0))) (RankTwo.basis R (i (s, 1))) 1

open Classical in
/-- Separate a chosen binding weight from the product at all other
bindings (BHPW (2.23), l.730–747). -/
theorem weight_split (s : B) (a : Fin 2 × Fin 2)
    (i : ({t : B // t ≠ s} × Fin 2) → Fin 2) :
    weight R ((split s).symm (a, i)) =
      seam R (RankTwo.basis R a.1) (RankTwo.basis R a.2) 1 *
        ∏ t : {t : B // t ≠ s},
          seam R (RankTwo.basis R (i (t, 0))) (RankTwo.basis R (i (t, 1))) 1 := by
  rw [weight, ← (Equiv.optionSubtypeNe s).prod_comp]
  simp only [Fintype.prod_option, Equiv.optionSubtypeNe_none, Equiv.optionSubtypeNe_some]
  simp only [split, Equiv.coe_fn_mk, Equiv.symm_mk, ↓reduceDIte, ↓reduceIte]
  exact congrArg (_ * ·) (Finset.prod_congr rfl (fun t _ => by simp [t.property]))

open Classical in
/-- Contraction of arbitrary blue boundary coefficients with every
ordered binding (BHPW (2.23), l.730–747). -/
def contraction (f : ((B × Fin 2) → Fin 2) → Coeff R) : Coeff R :=
  ∑ i, f i * weight R i

open Classical in
/-- Reindex the entire state sum by the two coordinates at one binding
and the independent indices at the other bindings (BHPW l.730–747). -/
theorem contraction_split (s : B) (f : ((B × Fin 2) → Fin 2) → Coeff R) :
    contraction R f =
      ∑ i : ({t : B // t ≠ s} × Fin 2) → Fin 2,
      ∑ a : Fin 2, ∑ b : Fin 2,
        f ((split s).symm ((a, b), i)) *
          seam R (RankTwo.basis R a) (RankTwo.basis R b) 1 *
            ∏ t : {t : B // t ≠ s},
              seam R (RankTwo.basis R (i (t, 0))) (RankTwo.basis R (i (t, 1))) 1 := by
  rw [contraction, ← (split s).symm.sum_comp (fun i => f i * weight R i)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_prod_type, weight_split, mul_assoc]

open Classical in
/-- Dot movement at any one binding in an arbitrary simultaneous
contraction, before imposing any quotient (BHPW l.762–767). -/
theorem contraction_dot (s : B) (f : ((B × Fin 2) → Fin 2) → Coeff R) :
    contraction R (boundaryDot R (s, 0) f) +
      contraction R (boundaryDot R (s, 1) f) =
        (MvPolynomial.X 0 : Coeff R) * contraction R f := by
  rw [contraction_split R s, contraction_split R s, contraction_split R s,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [boundaryDot, split_update]
  simp [split, Fin.sum_univ_two, seam_coordinates, RankTwo.basis_zero, RankTwo.basis_one]
  ring

end BindingDot

namespace ClosedPrefoam

variable (F : ClosedPrefoam) (R : Type*) [CommRing R]

/-- Add a dot to one original blue facet, keeping the entire closed
prefoam incidence and all genera (BHPW l.500–502, 762–767). -/
def addDot (K : F.blue.Component) : ClosedPrefoam :=
  { F with dots := F.blue.addDot F.dots K }

/-- Dot movement on any binding of any closed prefoam. The two incident
blue facets may even coincide; no field or characteristic restriction
is needed (BHPW (2.8), l.500–502, l.762–767). -/
theorem eval_addDot_binding (s : F.Binding) :
    (F.addDot (F.blue.boundary (s, 0))).eval R +
      (F.addDot (F.blue.boundary (s, 1))).eval R =
        (MvPolynomial.X 0 : Coeff R) * F.eval R := by
  change F.red.redState R * BindingDot.contraction R
      (F.blue.blueState R (F.blue.addDot F.dots (F.blue.boundary (s, 0)))) +
    F.red.redState R * BindingDot.contraction R
      (F.blue.blueState R (F.blue.addDot F.dots (F.blue.boundary (s, 1)))) =
      (MvPolynomial.X 0 : Coeff R) * (F.red.redState R *
        BindingDot.contraction R (F.blue.blueState R F.dots))
  rw [FacetSurface.blueState_addDot, FacetSurface.blueState_addDot]
  simpa only [mul_add, mul_left_comm] using
    congrArg (F.red.redState R * ·)
      (BindingDot.contraction_dot R s (F.blue.blueState R F.dots))

end ClosedPrefoam

end ExoticS4.Gl2.Blanchet
