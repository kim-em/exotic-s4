import ExoticS4.Lib.Homological.GComplex
import ExoticS4.Paper.PlanarHom.Degree

/-!
# The repeated-leg bound in Theorem 5.B

See `blueprint/spikes/S6b.md` for the page and disk cuts supplying the bound in
X l.2675–2687. Here we compute the grading of the two-cuff disk words and use
the project's bigraded cohomology to turn a uniform bound into orthogonality.
-/

namespace ExoticS4.Spikes.S6b

/-- For the empty page index and offset tuples (2,0,0) and (0,2,0), the vertex
has two two-interval circles. Each of the `i+j` reduced disk letters is a dot of
weight two. Compute twice the quantum degree as twice delta minus twice h
using X l.4030–4055, with h = -(i+j). -/
theorem twoCuff_quantum (i j dots : ℕ) :
    PlanarHom.twiceDelta [2, 2] dots (List.replicate (i + j) 2) + 2 * (i + j : ℤ) =
      4 * (dots + i + j : ℤ) := by
  simp [PlanarHom.twiceDelta, List.sum_replicate]; ring

private theorem greatest_supported_h {k : Type} [CommRing k] {C : GComplex k}
    {H h q : ℤ} (bound : C.CohHLE H) (nonzero : C.Hdeg h q ≠ ⊥) :
    ∃ top, (∃ w, C.Hdeg top w ≠ ⊥) ∧ ∀ z, (∃ w, C.Hdeg z w ≠ ⊥) → z ≤ top :=
  Int.exists_greatest_of_bdd
    ⟨H, fun z ⟨w, hw⟩ => le_of_not_gt fun hz => hw (bound z w hz)⟩ ⟨h, q, nonzero⟩

/-- X l.2683–2685. For a fixed disk test, a finite upper bound and divisibility by
the lattice parameter in positive degrees sharpen the upper bound to zero. Dividing
by the parameter raises h by two and lowers q by two. -/
theorem cohHLE_zero_of_division {k : Type} [CommRing k] (C : GComplex k) {H : ℤ}
    (bound : C.CohHLE H)
    (divide : ∀ h q, 0 < h → C.Hdeg h q ≠ ⊥ → C.Hdeg (h + 2) (q - 2) ≠ ⊥) :
    C.CohHLE 0 := by
  intro h q hh
  by_contra hnonzero
  obtain ⟨top, ⟨q₀, htop⟩, hmax⟩ := greatest_supported_h bound hnonzero
  have hpos := lt_of_lt_of_le hh (hmax h ⟨q, hnonzero⟩)
  exact (by omega : ¬top + 2 ≤ top) (hmax _ ⟨_, divide top q₀ hpos htop⟩)

/-- X l.2667–2687. If the uniform bound holds and the even fiber lines transport
nonzero bidegrees by the commutation shift, unequal offsets force vanishing in every
bidegree. The hypothesis on shifts only asks for a nonzero matrix entry. -/
theorem Hdeg_eq_bot_of_fiber_shifts {k : Type} [CommRing k] (C : GComplex k)
    {H n n' : ℤ} (bound : C.CohHLE H) (hne : n ≠ n')
    (shift : ∀ h q t : ℤ, C.Hdeg h q ≠ ⊥ →
      C.Hdeg (h + 2 * t * (n - n')) (q - 2 * t * (n - n')) ≠ ⊥)
    (h q : ℤ) : C.Hdeg h q = ⊥ := by
  by_contra hnonzero
  obtain ⟨top, ⟨q₀, htop⟩, hmax⟩ :=
    greatest_supported_h bound hnonzero
  exact hne (by linarith [hmax _ ⟨_, shift top q₀ 1 htop⟩, hmax _ ⟨_, shift top q₀ (-1) htop⟩])

end ExoticS4.Spikes.S6b
