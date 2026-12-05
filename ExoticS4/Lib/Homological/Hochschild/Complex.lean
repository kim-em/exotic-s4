module

public import ExoticS4.Lib.Homological.Hochschild.Grading

/-!
# The positive cyclic Hochschild complex

The actual tensor quotient, its internal bigrading and its square-zero cyclic boundary
assemble into a `GComplex`. Each face removes one bar letter and preserves total quantum
weight, so the boundary has bidegree `(1,0)` (paper X, lines 3980–3984). Positive bar letters
imply the chain support `h ≤ 0` and `h + q ≥ 0`.

This is an algebraic complex. Identifying the positive bar letters with normalization
relative to matching identities, and identifying this complex with geometric annular
Homs, are separate obligations.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild

variable {k : Type} [CommRing k] {C : DGCat k}

/-- The cyclic boundary of one word has the expected bidegree. -/
theorem boundaryEval_mem {a b : C.Obj} (g : Arrow C b a) (p : Path C a b) :
    boundaryEval (cyclic C g p) ∈ degree C (-(p.length : ℤ) + 1)
      ((g.weight + p.weight : ℕ) : ℤ) := by
  exact (boundaryEval_eq g p).symm ▸ sub_mem (firstEval_mem g p)
    (by simpa [Path.length, Path.weight] using tailEval_mem g (.nil a) p)

/-- The descended differential has bidegree `(1,0)` on all tensors. -/
theorem boundary_mem {h q : ℤ} {x : Chains C} (hx : x ∈ degree C h q) :
    boundary C x ∈ degree C (h + 1) q := by
  refine (degree_le (S := (degree C (h + 1) q).comap (boundary C)) ?_) hx
  exact fun ⟨a, b, g, p⟩ hw => by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
    simpa only [Submodule.mem_comap, boundary_tensor, cyclic, OpenWord.hdeg,
      OpenWord.weight] using boundaryEval_mem g p

/-- The positive cyclic tensor complex of the homological-degree-zero part of `C`.
The identification with relative idempotent normalization is not assumed here. -/
def complex (C : DGCat k) : GComplex k where
  V := Chains C
  deg := degree C
  d := boundary C
  sgn := parity
  isInternal := degree_isInternal
  d_sq := boundary_sq C
  d_deg := fun _ _ _ hx => boundary_mem hx
  sgn_deg := fun _ _ _ hx => parity_of_mem hx

/-- Positive homological chain degrees vanish (X:3980–3984). -/
theorem complex_degree_h {h q : ℤ} (hh : 0 < h) : (complex C).deg h q = ⊥ :=
  degree_h C hh

/-- Negative combined chain degrees vanish (X:3980–3984). -/
theorem complex_degree_delta {h q : ℤ} (hq : h + q < 0) : (complex C).deg h q = ⊥ :=
  degree_delta C hq

end ExoticS4.Hochschild
