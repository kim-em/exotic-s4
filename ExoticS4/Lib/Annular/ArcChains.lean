module

public import ExoticS4.Lib.Gl2.Disk
public import ExoticS4.Lib.Homological.Hochschild.Complex

/-!
# Positive cyclic chains of the matching arc category

This file specializes the actual cyclic tensor modules to `Arc₀`, restricted to the
noncrossing matchings. Composition is inherited from `Arc₀.dgCat`, so every face uses
Khovanov's surgery product from `Gl2/Saddle.lean` (paper X, lines 3980-3995).

This is a library prerequisite for the annular cut model, not an `AnnularTheory` or an
identification with geometric annular Homs. The raw boundary squares to zero in all lengths
(`Hochschild/Differential.lean`), descends through multilinearity (`Descent.lean`), and
is assembled with its internal bigrading in `Hochschild/Complex.lean`.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Gl2.Annular

open CategoryTheory Equiv

variable {O : Type} [Fintype O] {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- The number of cycles of a permutation is at most the number of points. -/
theorem circles_le (a b : Arc P k O) : Arc₀.circles a b ≤ Fintype.card O := by
  classical
  exact Fintype.card_le_of_surjective (Quotient.mk _) Quotient.mk_surjective

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- Every dotted basis arrow has nonnegative quantum degree. -/
theorem dotted_degree_nonneg (a b : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    0 ≤ Arc₀.degree a b S := by
  have := circles_le a b
  dsimp [Arc₀.degree]
  omega

variable (hT : Transcendental k P.teeVal)

/-- There are no negative-degree morphisms in the arc category. -/
theorem homDeg_neg (a b : Arc P k O) {q : ℤ} (hq : q < 0) :
    Arc₀.homDeg hT a b q = ⊥ := by
  apply Submodule.span_eq_bot.2
  rintro _ ⟨⟨S, hS⟩, rfl⟩
  exact (not_lt_of_ge (hS ▸ dotted_degree_nonneg a b S) hq).elim

/-- The disk category with actual matching objects and actual `Arc₀` morphisms. The
reference matching only chooses representatives in the permutation model. -/
def matchingDisk {m : ℕ} (r : Matching m) : DGCat k :=
  (Arc₀.dgCat hT).pullback (Matching.toArc P k r)

/-- Cyclic tensor chain module of the actual matching disk category. -/
abbrev chains {m : ℕ} (r : Matching m) := Hochschild.Chains (matchingDisk hT r)

/-- The cyclic boundary on the actual matching tensor quotient (X:3980–3984). -/
def boundary {m : ℕ} (r : Matching m) : chains hT r →ₗ[k] chains hT r :=
  Hochschild.boundary (matchingDisk hT r)

/-- The matching tensor boundary squares to zero in every bar length. -/
theorem boundary_sq {m : ℕ} (r : Matching m) :
    boundary hT r ∘ₗ boundary hT r = 0 := Hochschild.boundary_sq _

/-- The actual positive cyclic tensor `GComplex` of the matching disk category
(X:3980–3984). Relative idempotent normalization and the geometric comparison are separate. -/
def complex {m : ℕ} (r : Matching m) : GComplex k :=
  Hochschild.complex (matchingDisk hT r)

/-- Its homogeneous piece, defined on the same underlying tensor quotient. -/
def degree {m : ℕ} (r : Matching m) (h q : ℤ) :
    Submodule k (chains hT r) := Hochschild.degree (matchingDisk hT r) h q

/-- The annular homological support bound holds for the constructed tensor modules. -/
theorem degree_h {m : ℕ} (r : Matching m) {h q : ℤ} (hh : 0 < h) :
    degree hT r h q = ⊥ := Hochschild.degree_h _ hh

/-- The annular combined-degree support bound holds for the constructed tensor modules. -/
theorem degree_delta {m : ℕ} (r : Matching m) {h q : ℤ} (hq : h + q < 0) :
    degree hT r h q = ⊥ := Hochschild.degree_delta _ hq

/-- The assembled complex has no chains in positive homological degrees. -/
theorem complex_degree_h {m : ℕ} (r : Matching m) {h q : ℤ} (hh : 0 < h) :
    (complex hT r).deg h q = ⊥ := degree_h hT r hh

/-- The assembled complex has no chains in negative combined degrees. -/
theorem complex_degree_delta {m : ℕ} (r : Matching m) {h q : ℤ} (hq : h + q < 0) :
    (complex hT r).deg h q = ⊥ := degree_delta hT r hq

end ExoticS4.Gl2.Annular
