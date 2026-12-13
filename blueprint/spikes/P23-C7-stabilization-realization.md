# C7 smooth relative stabilization and the remaining geometric construction

Kim decision 09, as supplied in the task, authorizes precisely two cited
standard admissions: relative Heegaard existence (#2043) and smooth relative
stabilization (the prose in #2045). This branch contains #2045 and current
main, including #2048 and the product-bar pants completion in #2061. It adds just the second admission. It stays draft,
stacked on #2045, without auto-merge, for the coordinator to review and land
all three PRs by hand. No GitHub comments are posted.

The exact additional Lean theorem in `External/DiffTopKnotBar.lean` is:

```lean
theorem exists_barRelativeStabilization {H : CollaredGenusTwoEnd} {g r : ℕ}
    (S : BarHeegaardSplitting H g) (v : H.carrier) (hv : v ∈ S.positive)
    (basis : FreeGroup (Fin g) ≃* PathGroup S.positive ⟨v, hv⟩)
    (R : BarSurfaceRibbons S.surface r) (n : ℕ) :
    Nonempty (BarRelativeStabilization S v hv basis R n)
```

The specialization is to the actual compact side of a collared genus-two
bar, the caller of #2043, rather than an additional general manifold
interface. The fundamental group is taken in the collared end, as in
`MarkedBarSpace`. `BarRelativeStabilization` in
`Manifold/BarRelativeStabilization.lean` contains a sequence of genus `g+k`
splittings, starting at `S`. Each adjacent pair agrees outside a smooth
interior coordinate ball. The old surface is an equatorial disk there;
the new splitting has a cancelling pair of smooth compressing disks with
boundaries meeting transversely once. The explicit tangent-vector
independence condition excludes a tangency. Every new splitting includes
both complete disk systems through `BarHeegaardSplitting`.

The balls avoid `v` and the given closed annular ribbons. A final positive
free basis indexed by `Fin g ⊕ Fin n` has the original ambient images on
`Fin g` and image one on `Fin n`; the positive inclusion is surjective.
The final parametrized ribbons agree with the original ones on the entire
closed transverse interval. In particular they agree on a neighborhood of
the core, preserving the surface framing, rather than just the core or
its isotopy class. No actual surgery ribbon is constructed by this theorem.

The citation is M. Scharlemann, *Heegaard splittings of compact
3-manifolds*, arXiv:math/0007144 (2000), §3.1, p.8, Lemma 3.1, pp.8–9;
§2.3, pp.4–5 gives the handle description, and §2.4, pp.6–7 the smooth
Morse description. The docstring explains the smooth relative
specialization and why the clauses follow from local cancelling
one/two-handle pairs and the relative handle decomposition. The source
does not state all clauses together as one numbered theorem. In #2045,
the page-5 reference to §2.3 points into that section; it begins on p.4.
This is a citation precision, not a problem with X.

`Manifold/KnotBarStabilization.lean` chooses an actual positive point from
the complete compression homeomorphism to the ball. Its target theorem
combines the new admission with #2048's `stabilization_genus_iff`, reaching
`max 27 (h + 7)` with at least seven new generators. The simultaneous
theorem first uses #2043/#2045 to choose the initial splittings of both
actual marked knot bars, and then gives this stabilization for each
supplied initial positive free basis and each family of already placed
ribbons. The quantification over bases is conditional and does not assert
that one has been constructed. The old fixed-genus theorem in #2045 needs
`Pants.genus 0` after #2048; that API adjustment is included.

The first unproved statement required to use the stabilization on these
initial splittings is, with implicit `{H : CollaredGenusTwoEnd} {h : ℕ}`:

```lean
(S : BarHeegaardSplitting H h) →
  Nonempty (FreeGroup (Fin h) ≃* PathGroup S.positive S.positivePoint)
```

This is the free-basis theorem for a handlebody presented by its complete
co-core system. It is standard, but neither authorized admission supplies
it as an output: the second explicitly takes a given free basis. No third
admission is added. The existing complete-disk record provides a ball
after cutting; the corresponding van Kampen or deformation-retraction
proof has not been formalized here. This is a missing Lean proof, not a
claimed error in the mathematical statement at X 1492–1494.

Beyond that first missing theorem, the planar dual-graph exterior with
its based free basis and oriented edge-meridian pants must be identified
smoothly with the positive handlebody (X 1489–1496, 1512–1513). The two
algebraic basis changes proved in #2041 must be realized by smooth pants
on that splitting (X 1518–1522), and both actual surgery ribbons must first
be placed with their prescribed surface framings (X 976–978, 1445–1455).
Preserving given ribbons does not place them. The knot-bar realization
input in `ReducedDetectionPin` / `ReducedDetectionInputs` is therefore
retained; `Detection.lean` is unchanged. Main's full-component independence
result, including its parameterized-genus adapter from #2048, remains
proved and unchanged (X 1595–1618, PI-042). Its geometric realization is
still PI-040. No contradiction to X was found.

Duplicate PI-040, PI-040a, PI-041, PI-042 and PI-n15f rows produced by the
union merge were consolidated, retaining main's latest statuses and the
additional #2045 evidence. PI-040 and PI-042 record this precise boundary.
`Main.lean` and `PLAN.md` are unchanged.

Validation: the lint import list was regenerated immediately before the
final full local `lake build` (35,045 jobs), which passed, and again
immediately before the final full local `lake lint`, which passed. The
positive-point construction and exact genus budget have only `propext`,
`Classical.choice` and `Quot.sound` in their kernel dependencies. The two
conditional stabilization consumers additionally inherit `sorryAx` from
the authorized external admissions. There is one new source `sorry`
relative to #2045 and two relative to main, both in `DiffTopKnotBar.lean`.
