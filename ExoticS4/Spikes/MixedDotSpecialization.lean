import ExoticS4.Lib.Strict.TraceSlide
import ExoticS4.Lib.Gl2.Free

/-!
# A specialization obstruction to the mixed two-cut test

F 1201–1247, X 3982–3996, 4030–4055. The residual word 1[X] was
detected on the T = 0 fiber. Compute the same word in the relative cyclic
bar when the dot has square T in the base. We forget quantum grading here:
a boundary already on the underlying complex cannot be detected by changing
the quantum degree of a closed functional.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ExoticS4.Spikes.MixedDotSpecialization

open DGCat Strict Strict.Trace

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

private abbrev cat (R A : Type) [CommRing R] [CommRing A] [Algebra R A] :=
  DGCat.ofAlgebra (k := R) A

private abbrev coeff (R A : Type) [CommRing R] [CommRing A] [Algebra R A] :=
  Bimodule.diagonal (cat R A)

/-- The normalized chain a[X], relative to the indicated coefficient ring. -/
def one (R : Type) [CommRing R] {A : Type} [CommRing A] [Algebra R A] (x a : A) :=
  insertOne (coeff R A) () () x a

private theorem one_smul_left (r : R) (x a : A) :
    one R (r • x) a = r • one R x a := by
  simp only [one, insertOne, prepend, map_smul, ← TensorProduct.smul_tmul']

private theorem one_smul_right (r : R) (x a : A) :
    one R x (r • a) = r • one R x a := by
  simp only [one, insertOne, prepend, TensorProduct.tmul_smul, map_smul]

/-- In the repo's suspended order the boundary of X[X|X] is minus
2T times 1[X]. The middle product X² is a base scalar, so its reduced
bar slot vanishes (F 214–217, X 3982–3996). -/
theorem two_dot_boundary (T : R) (x : A) (hx : x * x = T • (1 : A)) :
    (complex (coeff R A)).d (insertTwo (coeff R A) () () () x x x) =
      -((2 * T) • one R x 1) :=
  have h := d_insertTwo_even (coeff R A) () () ()
    (GComplex.mem_ofModule_deg_zero (k := R) A x)
    (GComplex.mem_ofModule_deg_zero (k := R) A x)
    (GComplex.mem_ofModule_deg_zero (k := R) A x) rfl rfl rfl
  have h' : _ = one R (x * x) x - one R x (x * x) - one R x (x * x) := h
  have h1 : one R (1 : A) x = 0 := insertOne_id (coeff R A) () x
  h'.trans (by simp [hx, one_smul_left, one_smul_right, h1, mul_smul, two_smul, sub_eq_add_neg])

/-- A chain primitive in the actual normalized cyclic complex whenever 2T
is invertible. This kills this word against a closure of any degree. -/
theorem mixed_letter_boundary (T : R) (x : A) (hx : x * x = T • (1 : A))
    (unit : IsUnit (2 * T)) :
    ∃ y, (complex (coeff R A)).d y = one R x 1 :=
  let u := unit.unit
  have h : (complex (coeff R A)).d (insertTwo (coeff R A) () () () x x x) =
      -((u : R) • one R x 1) := unit.unit_spec ▸ two_dot_boundary T x hx
  ⟨-(↑u⁻¹ : R) • insertTwo (coeff R A) () () () x x x, by
    simp only [map_smul, h, smul_neg, smul_smul, neg_mul, Units.inv_mul, neg_smul, one_smul, neg_neg]⟩

/-- For the actual coloring dot in any invertible-pigment realization,
including the Laurent realization used for the closed curl, both 2 and
T = (r₀²/2)² are units. Thus the unshifted word from the T=0 dot algebra
cannot survive this common scalar extension (F 1201–1247). -/
theorem pigment_letter_boundary [Invertible (2 : R)] (P : Gl2.Pigments R) :
    ∃ y, (complex (coeff R (Gl2.ColFun Unit R))).d y = one R (P.dot ()) 1 :=
  mixed_letter_boundary P.teeVal (P.dot ())
    ((P.dot_mul_dot ()).trans (funext fun _ => (mul_one _).symm))
    ((isUnit_of_invertible (2 : R)).mul
      (((isUnit_of_invertible (⅟(2 : R))).mul ((P.r false).isUnit.pow 2)).pow 2))

end ExoticS4.Spikes.MixedDotSpecialization
