module

public import Mathlib

/-!
# The two-color crossing matrix

F:3.1 (F l.1641-1661) and the matrix part of F:3.2 (l.1741-1745),
for arbitrary modules `A`, `B`, with the saddles supplied as linear maps.
The scalar `q` stands for the product `a z` of the normalization unit and weight difference.
-/

@[expose] public section

namespace ExoticS4.SweepAlgebra.Crossing

variable {R A B : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- The positive curved crossing differential on `A ⊕ B`. -/
def positive (q : R) (s : A →ₗ[R] B) (t : B →ₗ[R] A) : Module.End R (A × B) :=
  ((q • t).comp (LinearMap.snd R A B)).prod (s.comp (LinearMap.fst R A B))

/-- The negative curved crossing differential on `A ⊕ B`. -/
def negative (q : R) (s : A →ₗ[R] B) (t : B →ₗ[R] A) : Module.End R (A × B) :=
  (t.comp (LinearMap.snd R A B)).prod ((q • s).comp (LinearMap.fst R A B))

/-- Both crossing differentials square to the same block curvature. -/
theorem positive_sq (q : R) (s : A →ₗ[R] B) (t : B →ₗ[R] A) :
    (positive q s t).comp (positive q s t) =
      (q • t.comp s).prodMap (q • s.comp t) := by
  ext x <;> simp [positive]

/-- The second curvature calculation; the neck-cutting identities identify these
diagonal blocks with the geometric potential `W` (F l.1652-1661). -/
theorem negative_sq (q : R) (s : A →ₗ[R] B) (t : B →ₗ[R] A) :
    (negative q s t).comp (negative q s t) =
      (q • t.comp s).prodMap (q • s.comp t) := by
  ext x <;> simp [negative]

/-- Passage `diag(q⁻¹, 1)`, with inverse scalar supplied explicitly. -/
def passage (r : R) : Module.End R (A × B) :=
  (r • LinearMap.id).prodMap LinearMap.id

/-- When the weight difference is a unit, the passage is an isomorphism. -/
theorem passage_inverse (q r : R) (h : q * r = 1) :
    (passage (A := A) (B := B) q).comp (passage r) = LinearMap.id := by
  ext x <;> simp [passage, smul_smul, mul_comm r q, h]

/-- F:3.2: the passage intertwines the two curved differentials. -/
theorem passage_intertwines (q r : R) (h : r * q = 1)
    (s : A →ₗ[R] B) (t : B →ₗ[R] A) :
    (passage r).comp (positive q s t) = (negative q s t).comp (passage r) := by
  ext x <;> simp [passage, positive, negative, smul_smul, h, mul_comm q r]

/-- The cleared passage `z c = diag(a⁻¹, z)` is regular before inverting `z`. -/
def cleared (aInv z : R) : Module.End R (A × B) :=
  (aInv • LinearMap.id).prodMap (z • LinearMap.id)

/-- At coincidence the cleared passage is projection onto the `A` smoothing followed
by inclusion, up to the normalization unit (F l.1743-1745). -/
theorem cleared_at_zero (aInv : R) :
    cleared (A := A) (B := B) aInv 0 =
      (aInv • LinearMap.inl R A B).comp (LinearMap.fst R A B) := by
  ext x <;> simp [cleared]

/-- The regular inverse passage specializes through the complementary `B` smoothing. -/
theorem inverse_at_zero :
    cleared (A := A) (B := B) 0 1 =
      (LinearMap.inr R A B).comp (LinearMap.snd R A B) := by
  ext x <;> simp [cleared]

end ExoticS4.SweepAlgebra.Crossing
