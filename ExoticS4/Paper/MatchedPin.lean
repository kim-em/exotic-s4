/-
Paper X, Part I, Section 3: matched characters on the three handle bars, their deformations
and their rigidity (Proposition 3.2), and narrow Heegaard markings (Proposition 3.4).
-/
module

public import ExoticS4.Paper.Construction

/-!
# Matched characters and the pin (paper X, Section 3)

A *pin* is a generic solution of the matching equations (3.6)-(3.7) realized by `SL₂`
representations of the three handle bars. Blueprint nodes I.14-I.24.

The explicit quartic and the mod-101 certificate of Proposition 3.2(2) are formalized in
`ExoticS4/Certificate/` by another agent; the field `MatchedPin.rigid` is where that result
connects.
-/

@[expose] public section

namespace ExoticS4

open Matrix

variable {k : Type} [Field k]

/-- The Jacobian of the matching equations (3.6)-(3.7) in the variables `(x, y, X, Y, Z)`,
with the knot data `(c, h, C, H')` fixed. -/
def matchingJacobian (c h C H' x y X Y Z : k) : Matrix (Fin 3) (Fin 5) k :=
  !![1 - h * (2 * x - c * y), -h * (2 * y - c * x), 0, 0, 0;
     0, 1, -H' * (2 * X - C * Y), -H' * (2 * Y - C * X), 0;
     -2 * x * (X ^ 2 - 4), 0, -2 * X * (x ^ 2 - 4), -4, 2 * Z]

/-- The polygon matching conditions on a class function `τ` of the three bar groups (the table
at X l.1128-1133): polygon `0` carries the self circles of seams `0, 5` and the external circle
of bar `03`; polygon `1` the self circle of seam `3` and the external circle of bar `12`;
polygon `2` the self circles of seams `1, 4`; polygon `3` the self circle of seam `2` and the
external circle of bar `45`. -/
structure PolygonMatched (B : BarGroups) {K : Type} (τ : ∀ i, B.H i → K) (t : Fin 4 → K) :
    Prop where
  p0 : τ 0 (B.selfA 0) = t 0 ∧ τ 2 (B.selfB 2) = t 0 ∧ τ 0 (B.ext 0) = t 0
  p1 : τ 0 (B.selfB 0) = t 1 ∧ τ 1 (B.ext 1) = t 1
  p2 : τ 1 (B.selfA 1) = t 2 ∧ τ 2 (B.selfA 2) = t 2
  p3 : τ 1 (B.selfB 1) = t 3 ∧ τ 2 (B.ext 2) = t 3

/-- **External words** of a bar (X l.1146-1152): "By an external character of a knot bar we mean
the tuple of squared traces of all words on its link exterior, companion exterior and free pair.
This includes the two gluing peripheral groups. We also retain the squared trace of the external
circle. For bar 45 we retain all squared traces on the handlebody."

An external word of bar `i` is either a word of one of its constituent groups or the external
circle. Mixed words of the amalgamated bar group are *not* external: their traces change when a
constituent representation is conjugated by the centralizer of the subgroup along which it is
glued (X l.1026-1027, 1151-1152), and Proposition 3.2 says nothing about them. -/
inductive ExternalWord (B : BarGroups) (i : Fin 3) : Type
  /-- A word of the `j`-th constituent group. -/
  | piece (j : Fin 3) (g : B.piece i j)
  /-- The external circle. -/
  | circle

/-- The element of the bar group read by an external word. -/
def ExternalWord.eval {B : BarGroups} {i : Fin 3} : ExternalWord B i → B.H i
  | .piece j g => B.incl i j g
  | .circle => B.ext i

/-- A narrow Heegaard marking of one bar (**Proposition 3.4**, node I.24; X l.1456-1629):
cuffs of a pants decomposition of a (stabilized) Heegaard surface, such that in each pair of
pants the three eigenvalue ratios of the cuffs are multiplicatively independent modulo
algebraic constants.

* `two_le_genus`: the Heegaard surface has genus at least two, the case of the thickened
  once-punctured torus, "parallel to its genus-two boundary" (X l.1474-1475). So there are at
  least three cuffs and two pairs of pants.
* `pants_cover`: the pants are those of a pants decomposition of a closed surface, so every
  cuff is a leg of pants exactly twice.
* `independent`: Proposition 3.4(2) (X l.1464-1468).

With these the structure cannot be instantiated with no pants (review
`blueprint/astra-skeleton-review.md`, item 9), and `independent` forces the traces of the
cuffs to be transcendental over `ℚ`; in particular no marking exists over `ℚ̄`, which is why
`exists_detectionSetup` is stated over `ℂ`. The Heegaard surface, its disk systems and
Proposition 3.4(1) ("each pants curve has a representative in a single vertex group",
X l.1462-1463) are not recorded: the three-manifold `H` is not formalized. -/
structure NarrowMarking [CharZero k] {G : Type} [Group G]
    (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) k) where
  /-- The genus of the Heegaard surface. -/
  genus : ℕ
  two_le_genus : 2 ≤ genus
  /-- The cuffs, as conjugacy class representatives. -/
  cuff : Fin (3 * genus - 3) → G
  /-- The three cuffs of each pair of pants. -/
  pants : Fin (2 * genus - 2) → Fin 3 → Fin (3 * genus - 3)
  pants_cover : ∀ c : Fin (3 * genus - 3),
    Nat.card {l : Fin (2 * genus - 2) × Fin 3 // pants l.1 l.2 = c} = 2
  independent : ∀ (P : Fin (2 * genus - 2)) (r : Fin 3 → k),
    (∀ i, r i ≠ 0 ∧ r i + (r i)⁻¹ = (ρ (cuff (pants P i))).val.trace ^ 2 - 2) →
    ∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic ℚ (∏ i, r i ^ e i)

/-- **The pin** (nodes I.15, I.18-I.24): matched `SL₂` representations of the three handle bars
at a generic point of the matching equations.

* `eqs`: equations (3.6)-(3.7) (node I.20; X l.1140-1146).
* `matched`: the trace table (X l.1128-1133).
* `dense`: Proposition 3.2(1), "The image on every constituent is Zariski dense in `SL₂`"
  (X l.1158).
* `jacobian`: Proposition 3.2(1), "With the two knot characters fixed, the equations cut out a
  smooth surface at this point and `x, y, X, Y` each have nonzero differential" (node I.21;
  X l.1158-1160): deleting the column of any one of `x, y, X, Y` leaves a matrix of rank three.
* `generic`: `c² ≠ 4`, `h ≠ 0` and likewise on the second knot (node I.18; X l.1079-1101).
* `rigid`: **Proposition 3.2(2)** (node I.22; X l.1161-1163, proof l.1208-1313): "Over any
  algebraically closed extension of the resulting field of characteristic zero, a family of
  external characters on any nonempty open subset of `P¹` through this point is constant if
  its squared traces are regular and its generic point comes from projective representations
  of the three bars with matching polygon squared traces."

  Encoding: `L` is the algebraically closed extension of the pin's field `k`. The open subset
  of `P¹` is the complement of the finite set `bad` in the affine line over `L`, and `s₀ ∉ bad`
  is the parameter of the pin. The family is the collection `r i w ∈ L(τ)` of squared traces of
  the *external words* `w` (`ExternalWord`), each regular off `bad`, with value at `s₀` the
  squared trace of the pin. The generic point comes from representations `ρ'` of the three bar
  groups over an algebraic closure of `L(τ)` whose polygon squared traces match. The
  conclusion is that every `r i w` is constant.

  Only external words are constrained. For arbitrary words of the amalgamated bar group the
  statement would be false: conjugating the knot-group constituent by `diag(z, z⁻¹)` in an
  eigenbasis of the meridian preserves every hypothesis and moves mixed traces.

  Two deviations from the text. The generic point is taken from `SL₂` rather than projective
  representations; the paper reduces to this case ("Projective representations of each
  `π₁(H)` lift over an algebraically closed field", X l.1271-1275). An open subset of `P¹`
  containing the point at infinity is not covered directly; it reduces to the stated case by a
  fractional linear change of parameter.
* `marking`: Proposition 3.4 (node I.24). -/
structure MatchedPin (k : Type) [Field k] [CharZero k] (B : BarGroups) where
  /-- The representations of the three bar groups. -/
  ρ : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) k
  /-- Knot data and polygon traces. -/
  (c h C H' x y X Y Z : k)
  eqs : MatchingEquations c h C H' x y X Y Z
  matched : PolygonMatched B (fun i g => (ρ i g).val.trace) ![x, y, X, Y]
  tr_c : (ρ 0 (B.selfA 0 * B.selfB 0)).val.trace = c
  tr_C : (ρ 1 (B.selfA 1 * B.selfB 1)).val.trace = C
  h_def : h * (c ^ 2 - 4) = (ρ 0 (B.long 0)).val.trace ^ 2 - 4
  H'_def : H' * (C ^ 2 - 4) = (ρ 1 (B.long 1)).val.trace ^ 2 - 4
  Z_def : Z = 2 * (ρ 2 (B.selfA 2 * B.selfB 2)).val.trace - X * x
  generic : c ^ 2 ≠ 4 ∧ h ≠ 0 ∧ C ^ 2 ≠ 4 ∧ H' ≠ 0
  dense : ∀ (i : Fin 3) (P : MvPolynomial (Fin 2 × Fin 2) k),
    (∀ g, MvPolynomial.eval (fun ij => (ρ i g).val ij.1 ij.2) P = 0) →
    ∀ A : Matrix.SpecialLinearGroup (Fin 2) k, MvPolynomial.eval (fun ij => A.val ij.1 ij.2) P = 0
  jacobian : ∀ v : Fin 4,
    ((matchingJacobian c h C H' x y X Y Z).submatrix id (Fin.succAbove v.castSucc)).rank = 3
  rigid : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L]
    (ρ' : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure (RatFunc L)))
    (r : ∀ i, ExternalWord B i → RatFunc L) (t' : Fin 4 → AlgebraicClosure (RatFunc L))
    (bad : Finset L) (s₀ : L), s₀ ∉ bad →
    (∀ i w, algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (r i w) =
      (ρ' i w.eval).val.trace ^ 2) →
    (∀ i w, ∀ a ∉ bad, (r i w).denom.eval a ≠ 0) →
    (∀ i w, (r i w).eval (RingHom.id L) s₀ = algebraMap k L ((ρ i w.eval).val.trace ^ 2)) →
    PolygonMatched B (fun i g => (ρ' i g).val.trace ^ 2) t' →
    ∀ i w, ∃ a : L, r i w = RatFunc.C a
  /-- Narrow Heegaard markings of the three bars. -/
  marking : ∀ i, NarrowMarking (ρ i)

/-- **Node I.17** (X l.1068-1078; external: Macasieb-Petersen-van Luijk, Theorem 1.1): the
character curve (3.2)-(3.3) of the double twist knot `D(n)` has genus `|n| - 1`, so "a map from
an open rational curve to this locus is constant". Stated for rational functions
`(s, t, c²)` satisfying the two relations away from the reducible locus. -/
theorem doubleTwistCurve_rational_constant [CharZero k] [IsAlgClosed k] (n : ℕ) (hn : 10 ≤ n)
    (s t c2 : RatFunc k) (hs : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (hrel : chebS s (n - 1) = chebS s n * (1 - t * (t - 1) * (t + 2 - c2)))
    (hirr : (t - 2) * (t + 2 - c2) ≠ 0) (ht : t ≠ 0) :
    ∃ a b : k, t = RatFunc.C a ∧ c2 = RatFunc.C b := by
  sorry

/-- **Node I.21**, linear algebra: the Jacobian condition of the pin says that each of the four
polygon traces has nonzero differential on the tangent space of the matching surface. -/
theorem MatchedPin.exists_tangent [CharZero k] {B : BarGroups} (P : MatchedPin k B)
    (v : Fin 4) :
    ∃ ξ : Fin 5 → k, (matchingJacobian P.c P.h P.C P.H' P.x P.y P.X P.Y P.Z).mulVec ξ = 0 ∧
      ξ v.castSucc ≠ 0 := by
  set J := matchingJacobian P.c P.h P.C P.H' P.x P.y P.X P.Y P.Z with hJ
  set M := J.submatrix id (Fin.succAbove v.castSucc) with hM
  have hr : Module.finrank k (LinearMap.range M.mulVecLin) = Module.finrank k (Fin 3 → k) := by
    rw [Matrix.finrank_range_mulVecLin, hM, hJ, P.jacobian v]; simp
  have htop : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq hr
  obtain ⟨η, hη⟩ : ∃ η, M.mulVec η = J.mulVec (Pi.single v.castSucc 1) := by
    have : J.mulVec (Pi.single v.castSucc 1) ∈ LinearMap.range M.mulVecLin := by
      rw [htop]; trivial
    exact this
  have hins : J.mulVec (Fin.insertNth v.castSucc (0 : k) η) = M.mulVec η := by
    ext i
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.submatrix_apply, id]
    rw [Fin.sum_univ_succAbove _ v.castSucc]
    simp
  refine ⟨Pi.single v.castSucc 1 - Fin.insertNth v.castSucc (0 : k) η, ?_, ?_⟩
  · rw [Matrix.mulVec_sub, hins, hη, sub_self]
  · simp

end ExoticS4
