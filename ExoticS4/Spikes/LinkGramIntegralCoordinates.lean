import ExoticS4.Lib.Algebra.Gram

/-!
# Integral coordinates from a unit trace Gram determinant

A unit trace Gram determinant recovers basis coordinates over a coefficient ring.
Triple traces and traces against the identity give the multiplication and unit
coefficients. The same inverse Gram solution specializes along any ring map
(R09, X lines 2086–2105 and 3500–3501).
-/

open Matrix
open Module (Basis)

namespace ExoticS4.GramMatrix

variable {R S K : Type*} [CommRing R] [CommRing S] [Field K] {n m : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) K
local notation "Gram" => Matrix (Fin m) (Fin m) R

/-- Solve the row trace-pairing equations by one inverse Gram matrix
(R09, X lines 2086–2105). -/
noncomputable def traceCoordinates (G : Gram) (y : Fin m → R) : Fin m → R :=
  y ᵥ* G⁻¹

/-- A unit Gram determinant makes the trace-pairing equations characterize
the inverse Gram solution over the coefficient ring (R09, X lines 2086–2105). -/
theorem eq_traceCoordinates_iff (G : Gram) (hG : IsUnit G.det) (y c : Fin m → R) :
    c = traceCoordinates G y ↔ c ᵥ* G = y := by
  constructor
  · rintro rfl
    simp [traceCoordinates, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hG]
  · intro hc
    rw [traceCoordinates, ← hc, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hG,
      Matrix.vecMul_one]

/-- The inverse Gram solution commutes with arbitrary scalar reduction, where
the reduced Gram determinant is still a unit (R09, X lines 2086–2105 and 3500–3501). -/
theorem map_traceCoordinates (f : R →+* S) (G : Gram) (hG : IsUnit G.det) (y : Fin m → R) :
    f ∘ traceCoordinates G y = traceCoordinates (G.map f) (f ∘ y) := by
  have hmap : IsUnit (G.map f).det := by
    change IsUnit (f.mapMatrix G).det
    rw [← f.map_det]
    exact hG.map f
  apply (eq_traceCoordinates_iff _ hmap _ _).mpr
  funext i
  rw [← RingHom.map_vecMul, (eq_traceCoordinates_iff G hG _ _).mp rfl]
  rfl

/-- The images of the integral coefficients are the unique solution of the
reduced trace equations (R09, X lines 2086–2105 and 3500–3501). -/
theorem eq_map_traceCoordinates_iff (f : R →+* S) (G : Gram) (hG : IsUnit G.det)
    (y : Fin m → R) (c : Fin m → S) :
    c = f ∘ traceCoordinates G y ↔ c ᵥ* G.map f = f ∘ y := by
  rw [map_traceCoordinates f G hG]
  apply eq_traceCoordinates_iff
  change IsUnit (f.mapMatrix G).det
  rw [← f.map_det]
  exact hG.map f

/-- The solution of the integral trace equations gives the exact ambient basis
coordinates (R09, X lines 2086–2105). -/
theorem map_traceCoordinates_eq_repr (f : R →+* K) (b : Basis (Fin m) K Mat)
    (G : Gram) (hG : IsUnit G.det) (hgram : G.map f = gramMatrix b) (X : Mat)
    (y : Fin m → R) (hy : ∀ i, f (y i) = (X * b i).trace) :
    f ∘ traceCoordinates G y = fun i ↦ b.repr X i := by
  have hmap : IsUnit (gramMatrix b).det := by
    rw [← hgram]
    change IsUnit (f.mapMatrix G).det
    rw [← f.map_det]
    exact hG.map f
  rw [map_traceCoordinates f G hG, hgram]
  symm
  apply (eq_traceCoordinates_iff _ hmap _ _).mpr
  funext i
  change (∑ j, b.repr X j * gramMatrix b j i) = f (y i)
  rw [hy, sum_mul_gramMatrix_eq_trace_sum_smul, ← Finset.sum_mul, b.sum_repr]

/-- The inverse Gram formula supplies the unique integral coefficient vector
of the ambient matrix when the scalar inclusion is injective
(R09, X lines 2086–2105). -/
theorem sum_smul_eq_iff_eq_traceCoordinates (f : R →+* K) (hf : Function.Injective f)
    (b : Basis (Fin m) K Mat) (G : Gram) (hG : IsUnit G.det)
    (hgram : G.map f = gramMatrix b) (X : Mat)
    (y : Fin m → R) (hy : ∀ i, f (y i) = (X * b i).trace) (c : Fin m → R) :
    (∑ i, f (c i) • b i) = X ↔ c = traceCoordinates G y := by
  have hcoords := map_traceCoordinates_eq_repr f b G hG hgram X y hy
  constructor
  · intro hc
    funext i
    apply hf
    calc
      f (c i) = b.repr X i := by
        rw [← hc]
        simp [Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq']
      _ = f (traceCoordinates G y i) := (congrFun hcoords i).symm
  · rintro rfl
    calc
      (∑ i, f (traceCoordinates G y i) • b i) = ∑ i, b.repr X i • b i :=
        Finset.sum_congr rfl fun i _ ↦ congrArg (· • b i) (congrFun hcoords i)
      _ = X := b.sum_repr X

/-- The inverse Gram matrix computes all multiplication coefficients
from triple traces and the unit coefficients from single traces.
Each vector specializes by \`map_traceCoordinates\`
(R09, X lines 2086–2105 and 3500–3501). -/
theorem traceCoordinates_mul_one (f : R →+* K) (b : Basis (Fin m) K Mat)
    (G : Gram) (hG : IsUnit G.det) (hgram : G.map f = gramMatrix b)
    (T : Fin m → Fin m → Fin m → R) (U : Fin m → R)
    (hT : ∀ i j k, f (T i j k) = (b i * b j * b k).trace)
    (hU : ∀ k, f (U k) = (b k).trace) :
    (∀ i j, (∑ k, f (traceCoordinates G (T i j) k) • b k) = b i * b j) ∧
    (∑ k, f (traceCoordinates G U k) • b k) = 1 := by
  have hexp (X : Mat) (y : Fin m → R) (hy : ∀ i, f (y i) = (X * b i).trace) :
      (∑ i, f (traceCoordinates G y i) • b i) = X := by
    exact (congrArg (fun c : Fin m → K ↦ ∑ i, c i • b i)
      (map_traceCoordinates_eq_repr f b G hG hgram X y hy)).trans (b.sum_repr X)
  exact ⟨fun i j ↦ hexp _ _ (hT i j), hexp 1 U (by simpa only [one_mul] using hU)⟩

/-- The coordinate lattice is closed under multiplication when the basis
products have integral coordinates. The product vector is the contraction
with those multiplication coefficients (R09, X lines 2086–2105). -/
theorem sum_smul_mul_sum_smul (f : R →+* K) (b : Basis (Fin m) K Mat)
    (C : Fin m → Fin m → Fin m → R)
    (hC : ∀ i j, (∑ k, f (C i j k) • b k) = b i * b j)
    (u v : Fin m → R) :
    (∑ i, f (u i) • b i) * (∑ j, f (v j) • b j) =
      ∑ k, f (∑ i, ∑ j, u i * v j * C i j k) • b k := by
  calc
    _ = ∑ i, ∑ j, f (u i * v j) • (b i * b j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, ← map_mul, mul_comm (v j)]
    _ = ∑ i, ∑ j, ∑ k, f (u i * v j * C i j k) • b k := by
      simp only [← hC, Finset.smul_sum, map_mul, mul_smul]
    _ = ∑ i, ∑ k, ∑ j, f (u i * v j * C i j k) • b k :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, f (u i * v j * C i j k) • b k := Finset.sum_comm
    _ = _ := by simp only [map_sum, Finset.sum_smul]

end ExoticS4.GramMatrix
