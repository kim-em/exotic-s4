/-
Paper X, Section 13: the local product-cap input to the torus calculation.
-/
module

public import ExoticS4.Lib.Homological.GComplex

/-!
# The product cap and its marked parallel pairs

X l.8164-8172 uses a cap supported away from every cutting collar. Its coefficient complex,
empty filling and operation adding one oppositely oriented parallel pair must be retained
through the comparison, rather than remembering just the empty vector. This file specifies
that local input; it does not construct the geometric cap or assert its naturality.
-/

@[expose] public section

namespace ExoticS4.Survival

variable {k : Type} [CommRing k]

/-- The marked coefficient of `T² × D²` at its empty boundary, with the operation inserting
one parallel pair (X l.8164-8170; F:1.1(1),(4), F l.245-250, 267-280).

This is local geometric input, still to be constructed from the gluing theory. In particular
the insertion is a degree-zero chain map, not an arbitrary sequence of closed vectors. -/
structure ProductCap (k : Type) [CommRing k] where
  /-- The local cap coefficient complex (X l.8164-8170). -/
  C : GComplex k
  /-- The cycle of the empty cap filling (X l.8164-8169). -/
  empty : C.V
  empty_closed : C.d empty = 0
  empty_deg : empty ∈ C.deg 0 0
  /-- Insertion of one oppositely oriented parallel pair (X l.8164-8170). -/
  pair : GComplex.Hom C C

namespace ProductCap

variable (P : ProductCap k)

/-- The marked filling by `j` parallel pairs, using disjoint product push-offs in the normal
disk (X l.8164-8169). -/
def term : ℕ → P.C.V
  | 0 => P.empty
  | j + 1 => P.pair.f (term j)

theorem term_closed (j : ℕ) : P.C.d (P.term j) = 0 := by
  induction j with
  | zero => exact P.empty_closed
  | succ j ih => simp only [term, ← P.pair.comm_apply, ih, map_zero]

theorem term_deg (j : ℕ) : P.term j ∈ P.C.deg 0 0 := by
  induction j with
  | zero => exact P.empty_deg
  | succ j ih => exact P.pair.deg_le 0 0 ih

/-- The class of the marked cap filling (X l.8165-8170). -/
def cls (j : ℕ) : P.C.H := P.C.cls (P.term j) (P.term_closed j)

/-- Adding the next local pair induces the corresponding operation on cohomology
(X l.8169-8170). -/
theorem cls_succ (j : ℕ) : P.cls (j + 1) = P.pair.mapH (P.cls j) := rfl

/-- A chain map carries a marked cap class to the class of its pasted cycle
(F:1.1(4), F l.275-280). -/
theorem map_cls {B : GComplex k} (f : GComplex.Hom P.C B) (j : ℕ)
    (h : B.d (f.f (P.term j)) = 0) :
    f.mapH (P.cls j) = B.cls (f.f (P.term j)) h := rfl

/-- The scalar calculation of X l.8171-8172 from the single-pair normalization of
Theorem 10.6 (X l.6381-6383, 6451-6453). Preservation of the empty class alone is
insufficient: `hpair` retains locality in the cap coefficient and `hscal` identifies
the geometric pair operation with multiplication by the squared trace. -/
theorem map_cls_eq_powers {A V : Type} [Monoid A] [AddCommGroup V] [Module k V]
    (f : P.C.H →ₗ[k] V) (insert : V →ₗ[k] V) (scal : A → V) (t : A)
    (hzero : f (P.cls 0) = scal 1)
    (hpair : f ∘ₗ P.pair.mapH = insert ∘ₗ f)
    (hscal : ∀ a, insert (scal a) = scal (t * a)) :
    ∀ j : ℕ, f (P.cls j) = scal (t ^ j) :=
  Nat.rec (by simpa only [pow_zero] using hzero) fun j ih =>
    calc
      f (P.cls (j + 1)) = f (P.pair.mapH (P.cls j)) := congrArg f (P.cls_succ j)
      _ = insert (f (P.cls j)) := LinearMap.congr_fun hpair (P.cls j)
      _ = insert (scal (t ^ j)) := congrArg insert ih
      _ = scal (t * t ^ j) := hscal _
      _ = scal (t ^ (j + 1)) := congrArg scal (pow_succ' t j).symm

end ProductCap

/-- A pointed linear comparison can kill the first torus variable: the qualification needed
in interpreting "vacuum-preserving" in X l.3742-3745, 8170-8171. This is an algebraic
counterexample to that inference, not to the geometric maps in the paper. -/
theorem vacuum_preserving_insufficient [Nontrivial k] :
    ∃ f : Polynomial k →ₗ[k] Polynomial k,
      f 1 = 1 ∧ f Polynomial.X = 0 ∧ (Polynomial.X : Polynomial k) ≠ 0 :=
  ⟨(Polynomial.aeval (0 : Polynomial k)).toLinearMap, by simp, by simp, Polynomial.X_ne_zero⟩

end ExoticS4.Survival
