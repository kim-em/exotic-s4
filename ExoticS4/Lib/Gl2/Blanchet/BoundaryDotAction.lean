module

public import ExoticS4.Lib.Gl2.Blanchet.WebTubeDetachment

/-!
# Dots at specified cut-boundary circles

Multiplication by a dot on a blue facet can be transferred to any one of
its cut-boundary circles. These are coefficients of the original facet
states, before sewing, over the full equivariant ring
(BHPW (2.8), l.500–502, (2.23), l.730–747, l.762–767).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra

variable (R : Type*) [CommRing R]

open Classical in
/-- Matrix multiplication by `x` on a specified circle coefficient.
The relation is `x² = e₁ x - e₂` (BHPW l.500–502, 710–714). -/
def boundaryDot {B : Type} (b : B) (f : (B → Fin 2) → Coeff R)
    (i : B → Fin 2) : Coeff R :=
  if i b = 0 then -(MvPolynomial.X 1 : Coeff R) * f (Function.update i b 1)
  else f (Function.update i b 0) + (MvPolynomial.X 0 : Coeff R) * f (Function.update i b 1)

namespace FacetSurface

variable {B : Type} [Fintype B] (S : FacetSurface B)

open Classical in
/-- Adding one dot retains every original facet and boundary attachment
(BHPW (2.8), l.500–502). -/
def addDot (dots : S.Component → ℕ) (K : S.Component) : S.Component → ℕ :=
  Function.update dots K (dots K + 1)

open Classical in
/-- The part of a facet coefficient away from a distinguished boundary
circle, including all genus and dot factors (BHPW l.730–747). -/
def boundaryDecoration (dots : S.Component → ℕ) (b : B) (i : B → Fin 2) : Blue R :=
  blueHandle R ^ S.genus (S.boundary b) * RankTwo.x R ^ dots (S.boundary b) *
    ∏ c ∈ Finset.univ.erase b,
      if S.boundary c = S.boundary b then blueDual R (i c) else 1

open Classical in
/-- Isolate one actual blue boundary factor in its connected facet
(BHPW (2.23), l.730–747). -/
theorem blueStateCoefficient_boundary (dots : S.Component → ℕ) (b : B)
    (i : B → Fin 2) :
    blueStateCoefficient R (S.genus (S.boundary b)) (dots (S.boundary b))
      (fun c : {c // S.boundary c = S.boundary b} => i c.val) =
      blueTrace R (S.boundaryDecoration R dots b i * blueDual R (i b)) := by
  simp only [blueStateCoefficient, boundaryDecoration]
  rw [TubeDetachment.facetBoundary_prod (fun c => S.boundary c = S.boundary b)
    (fun c => blueDual R (i c))]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
  simp only [ite_true, mul_assoc]

open Classical in
/-- The other connected facet coefficients, before any sewing
(BHPW (2.23), l.730–747). -/
def otherBoundaryFacets (dots : S.Component → ℕ) (b : B) (i : B → Fin 2) : Coeff R :=
  ∏ K ∈ Finset.univ.erase (S.boundary b),
    blueStateCoefficient R (S.genus K) (dots K)
      (fun c : {c // S.boundary c = K} => i c.val)

/-- The original facet state is linear in the factor at any chosen
boundary circle (BHPW l.730–747). -/
def boundaryValue (dots : S.Component → ℕ) (b : B) (i : B → Fin 2)
    (a : Blue R) : Coeff R :=
  blueTrace R (S.boundaryDecoration R dots b i * a) * S.otherBoundaryFacets R dots b i

open Classical in
/-- Recover the full state from the chosen boundary factor and all
the remaining original facet coefficients (BHPW l.730–747). -/
theorem blueState_boundary (dots : S.Component → ℕ) (b : B) (i : B → Fin 2) :
    S.blueState R dots i = S.boundaryValue R dots b i (blueDual R (i b)) := by
  rw [blueState, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (S.boundary b)),
    blueStateCoefficient_boundary]
  rfl

open Classical in
/-- The factors away from a chosen circle do not depend on its index
(BHPW l.730–747). -/
theorem boundaryDecoration_update (dots : S.Component → ℕ) (b : B)
    (i : B → Fin 2) (j : Fin 2) :
    S.boundaryDecoration R dots b (Function.update i b j) =
      S.boundaryDecoration R dots b i := by
  exact congrArg (blueHandle R ^ S.genus (S.boundary b) *
    RankTwo.x R ^ dots (S.boundary b) * ·)
    (Finset.prod_congr rfl (fun c hc =>
      if_congr Iff.rfl
        (congrArg (blueDual R) (Function.update_of_ne (Finset.ne_of_mem_erase hc) j i)) rfl))

open Classical in
/-- Other facet coefficients do not involve the chosen circle's index
(BHPW l.730–747). -/
theorem otherBoundaryFacets_update (dots : S.Component → ℕ) (b : B)
    (i : B → Fin 2) (j : Fin 2) :
    S.otherBoundaryFacets R dots b (Function.update i b j) =
      S.otherBoundaryFacets R dots b i := by
  refine Finset.prod_congr rfl (fun K hK => congrArg
    (blueStateCoefficient R (S.genus K) (dots K)) (funext (fun c => ?_)))
  exact Function.update_of_ne
    (fun h => (Finset.ne_of_mem_erase hK) (c.property.symm.trans (congrArg S.boundary h))) j i

open Classical in
/-- The separated boundary functional does not use the chosen index
(BHPW l.730–747). -/
theorem boundaryValue_update (dots : S.Component → ℕ) (b : B)
    (i : B → Fin 2) (j : Fin 2) (a : Blue R) :
    S.boundaryValue R dots b (Function.update i b j) a =
      S.boundaryValue R dots b i a := by
  simp only [boundaryValue, boundaryDecoration_update, otherBoundaryFacets_update]

open Classical in
/-- Adding a dot changes the chosen facet decoration by multiplication
by `x`, with every other boundary factor retained (BHPW l.762–767). -/
theorem boundaryDecoration_addDot (dots : S.Component → ℕ) (b : B) (i : B → Fin 2) :
    S.boundaryDecoration R (S.addDot dots (S.boundary b)) b i =
      S.boundaryDecoration R dots b i * RankTwo.x R := by
  simp only [boundaryDecoration, addDot, Function.update_self, pow_succ]
  ring

open Classical in
/-- Adding a dot to the chosen facet leaves all other coefficients
unchanged (BHPW l.730–747, 762–767). -/
theorem otherBoundaryFacets_addDot (dots : S.Component → ℕ) (b : B) (i : B → Fin 2) :
    S.otherBoundaryFacets R (S.addDot dots (S.boundary b)) b i =
      S.otherBoundaryFacets R dots b i := by
  exact Finset.prod_congr rfl (fun K hK => congrArg
    (fun d => blueStateCoefficient R (S.genus K) d
      (fun c : {c // S.boundary c = K} => i c.val))
    (Function.update_of_ne (Finset.ne_of_mem_erase hK) _ dots))

open Classical in
/-- A facet dot acts at any prescribed boundary circle of that facet
(BHPW (2.8), l.500–502, proof of Theorem 2.13, l.762–767). -/
theorem blueState_addDot_boundary (dots : S.Component → ℕ) (b : B) (i : B → Fin 2) :
    S.blueState R (S.addDot dots (S.boundary b)) i =
      S.boundaryValue R dots b i (RankTwo.x R * blueDual R (i b)) := by
  rw [blueState_boundary, boundaryValue, boundaryDecoration_addDot,
    otherBoundaryFacets_addDot, mul_assoc]
  rfl

open Classical in
/-- A dot on an arbitrary facet is multiplication by the circle dot
matrix on any one of its boundary circles (BHPW l.762–767). -/
theorem blueState_addDot (dots : S.Component → ℕ) (b : B) :
    S.blueState R (S.addDot dots (S.boundary b)) =
      boundaryDot R b (S.blueState R dots) := by
  funext i
  simp only [blueState_addDot_boundary, boundaryDot, blueState_boundary (R := R) S dots b,
    boundaryValue_update, Function.update_self]
  generalize i b = j
  fin_cases j <;> norm_num [boundaryValue, blueTrace, RankTwo.sphereTrace_apply,
    QuadraticAlgebra.im_mul, blueDual_zero, blueDual_one, e_def]
  all_goals ring

end FacetSurface

end ExoticS4.Gl2.Blanchet
