/-
Paper X, Part I, Section 3: matched characters on the three handle bars, their deformations
and their rigidity (Proposition 3.2), and narrow Heegaard markings (Proposition 3.4).
-/
module

public import ExoticS4.Paper.Construction
public import ExoticS4.Paper.Characters.DoubleTwistCurve

/-!
# Matched characters and the pin (paper X, Section 3)

A *pin* is a generic solution of the matching equations (3.6)-(3.7) realized by `SL₂`
representations of the three handle bars. Blueprint nodes I.14-I.24.

The explicit quartic and the mod-101 certificate of Proposition 3.2(2) are formalized in
`ExoticS4/Certificate/` by another agent; the field `MatchedPin.affineRigid` is where that
result connects, through `MatchedPinData.Rigid.affineRigid`. The underlying data can be constructed before proving rigidity.
-/

@[expose] public section

namespace ExoticS4

open Matrix
open KnotBar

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

/-- A narrow Heegaard marking of bar `i` (**Proposition 3.4**, node I.24; X l.1456-1629), in
the combinatorial form produced by its proof ("Realizing the cuff words", X l.1491-1500).

The positive handlebody of a (stabilized) Heegaard splitting of genus `g` is identified with the
exterior of the planar trivalent graph dual to a triangulation of the sphere with `g + 1`
vertices. "Taking the crossing through face 0 as reference gives a free basis `x₁, …, x_g` of
the exterior group. Put `x₀ = 1`. The meridian for a triangulation edge `ij` reads `x_i x_j⁻¹`
up to conjugation and inversion. The three legs of a pair of pants correspond to the sides of
one triangle." The triangulation has `3g - 3` edges (the cuffs) and `2g - 2` triangles (the
pairs of pants).

* `word`: the images in `π₁ H` of `x₀ = 1, x₁, …, x_g`. They generate, because "the inclusion of
  the positive handlebody induces a surjection on fundamental groups" (X l.1519-1520).
* `edge`, `pants`, `triangle`, `two_faces`: the word indexing from the dual triangulation.
* `bar`, `splitting`, `embeddedPants`, `cuffClass_eq`: the actual marked factor, its relative
  Heegaard splitting with both complete disk systems, and a geometric pants decomposition.
  The cuff loops read the indicated words under the marked fundamental-group comparison.
* `narrow`: Proposition 3.4(1), "The conjugacy class of each pants curve has a representative in
  a single vertex group."
* `independent`: Proposition 3.4(2) in characteristic zero, "In each pair of pants the three
  eigenvalue ratios at the pin are multiplicatively independent modulo algebraic constants."
  An eigenvalue ratio `r` of a determinant-one matrix of trace `τ` satisfies
  `r + r⁻¹ = τ² - 2`. The ratios are taken in an algebraic closure of `k`, where they always
  exist: quantifying over ratios in `k` would make the condition vacuous for a cuff whose
  eigenvalues are not in `k`. In particular every cuff has a transcendental squared trace
  (`NarrowMarking.transcendental_sq_trace`), which is the form used at X l.1464-1468.

`two_le_genus` excludes the empty marking: the handlebody of a bar has genus at least two (bar `45`
uses the genus-two boundary itself, X l.1470-1471, with the theta graph: three vertices, three
edges, two triangles).

The residue-characteristic assertions in Proposition 3.4(2) and (3) are separate construction
obligations. The independence statement uses a pin field with transcendental parameters. -/
structure NarrowMarking [CharZero k] (B : BarGroups) (i : Fin 3)
    (ρ : B.H i →* Matrix.SpecialLinearGroup (Fin 2) k) where
  /-- The genus of the Heegaard surface. -/
  genus : ℕ
  two_le_genus : 2 ≤ genus
  /-- The images of `x₀ = 1, x₁, …, x_g` in `π₁ H`. -/
  word : Fin (genus + 1) → B.H i
  word_zero : word 0 = 1
  generates : Subgroup.closure (Set.range word) = ⊤
  /-- The two vertices of each edge of the triangulation. -/
  edge : Fin (3 * genus - 3) → Fin (genus + 1) × Fin (genus + 1)
  /-- The three edges of each triangle. -/
  pants : Fin (2 * genus - 2) → Fin 3 → Fin (3 * genus - 3)
  triangle : ∀ P, ∃ a b c : Fin (genus + 1), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    s((edge (pants P 0)).1, (edge (pants P 0)).2) = s(a, b) ∧
    s((edge (pants P 1)).1, (edge (pants P 1)).2) = s(b, c) ∧
    s((edge (pants P 2)).1, (edge (pants P 2)).2) = s(a, c)
  two_faces : ∀ e, (Finset.univ.filter fun P => ∃ t, pants P t = e).card = 2
  /-- The actual bar factor, with its marked identification of the fundamental group. -/
  bar : MarkedBarSpace B i
  /-- A relative splitting of that factor and both complete nonseparating disk systems. -/
  splitting : BarHeegaardSplitting bar.space genus
  /-- Embedded cuffs and complementary pants on that same splitting surface. -/
  embeddedPants : BarPantsDecomposition splitting.surface pants
  /-- The word tested below is read by the oriented, based, embedded cuff. -/
  cuffClass_eq : ∀ e, bar.groupEquiv (embeddedPants.cuffClass e) =
    word (edge e).1 * (word (edge e).2)⁻¹
  narrow : ∀ e, ∃ (j : Fin 3) (g : B.H i),
    g * (word (edge e).1 * (word (edge e).2)⁻¹) * g⁻¹ ∈ (B.incl i j).range
  independent : ∀ (P : Fin (2 * genus - 2)) (r : Fin 3 → AlgebraicClosure k),
    (∀ t, r t ≠ 0 ∧ r t + (r t)⁻¹ = algebraMap k (AlgebraicClosure k)
      ((ρ (word (edge (pants P t)).1 * (word (edge (pants P t)).2)⁻¹)).val.trace ^ 2 - 2)) →
    ∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic ℚ (∏ t, r t ^ e t)

/-- The cuff word of an edge of the triangulation: `x_i x_j⁻¹` (X l.1498-1499). -/
def NarrowMarking.cuff [CharZero k] {B : BarGroups} {i : Fin 3}
    {ρ : B.H i →* Matrix.SpecialLinearGroup (Fin 2) k} (M : NarrowMarking B i ρ)
    (e : Fin (3 * M.genus - 3)) : B.H i :=
  M.word (M.edge e).1 * (M.word (M.edge e).2)⁻¹

/-- The three cuffs of a pair of pants satisfy the boundary relation of the pair of pants: up to
inversion they are `x_a x_b⁻¹`, `x_b x_c⁻¹` and `x_a x_c⁻¹`, and
`(x_a x_b⁻¹) (x_b x_c⁻¹) = x_a x_c⁻¹`. -/
theorem NarrowMarking.pants_relation [CharZero k] {B : BarGroups} {i : Fin 3}
    {ρ : B.H i →* Matrix.SpecialLinearGroup (Fin 2) k} (M : NarrowMarking B i ρ)
    (P : Fin (2 * M.genus - 2)) :
    ∃ u v w : B.H i, u * v = w ∧
      (M.cuff (M.pants P 0) = u ∨ M.cuff (M.pants P 0) = u⁻¹) ∧
      (M.cuff (M.pants P 1) = v ∨ M.cuff (M.pants P 1) = v⁻¹) ∧
      (M.cuff (M.pants P 2) = w ∨ M.cuff (M.pants P 2) = w⁻¹) := by
  obtain ⟨a, b, c, -, -, -, h0, h1, h2⟩ := M.triangle P
  refine ⟨M.word a * (M.word b)⁻¹, M.word b * (M.word c)⁻¹, M.word a * (M.word c)⁻¹,
    by group, ?_, ?_, ?_⟩
  · rcases Sym2.eq_iff.mp h0 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [NarrowMarking.cuff, h, h']
  · rcases Sym2.eq_iff.mp h1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [NarrowMarking.cuff, h, h']
  · rcases Sym2.eq_iff.mp h2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [NarrowMarking.cuff, h, h']

/-- Every cuff of a narrow marking that lies on a pair of pants has a transcendental squared
trace at the pin (X l.1464-1468). -/
theorem NarrowMarking.transcendental_sq_trace [CharZero k] {B : BarGroups} {i : Fin 3}
    {ρ : B.H i →* Matrix.SpecialLinearGroup (Fin 2) k} (M : NarrowMarking B i ρ)
    (P : Fin (2 * M.genus - 2)) (t : Fin 3) :
    Transcendental ℚ ((ρ (M.cuff (M.pants P t))).val.trace ^ 2) := by
  classical
  intro halg
  let K := AlgebraicClosure k
  let τ : Fin 3 → k := fun t => (ρ (M.cuff (M.pants P t))).val.trace ^ 2 - 2
  have hex : ∀ t, ∃ r : K, r ≠ 0 ∧ r + r⁻¹ = algebraMap k K (τ t) := by
    intro t
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ 2 - Polynomial.C (algebraMap k K (τ t)) * Polynomial.X + 1)
      (by
        have : (Polynomial.X ^ 2 - Polynomial.C (algebraMap k K (τ t)) * Polynomial.X + 1
            : Polynomial K).degree = 2 := by compute_degree!
        rw [this]; norm_num)
    have hr' : r ^ 2 - algebraMap k K (τ t) * r + 1 = 0 := by simpa using hr
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr'
    refine ⟨r, hr0, ?_⟩
    field_simp
    linear_combination hr'
  choose r hr0 hr using hex
  refine M.independent P r (fun t => ⟨hr0 t, hr t⟩) (Pi.single t 1) (by simp) ?_
  have hprod : ∏ s, r s ^ (Pi.single t (1 : ℤ) : Fin 3 → ℤ) s = r t := by
    rw [Finset.prod_eq_single t] <;> simp +contextual
  rw [hprod]
  have hτ : IsIntegral ℚ (algebraMap k K (τ t)) := by
    have h2 : IsAlgebraic ℚ (τ t) := by
      have := halg.sub (isAlgebraic_algebraMap (R := ℚ) (A := k) 2)
      simpa [τ] using this
    exact (h2.algebraMap (A := K)).isIntegral
  have hint : IsAlgebraic ℚ (r t) := by
    have h2 : r t ^ 2 - algebraMap k K (τ t) * r t + 1 = 0 := by
      have := hr t
      have h0 := hr0 t
      field_simp at this
      linear_combination this
    let A := integralClosure ℚ K
    let a : A := ⟨algebraMap k K (τ t), hτ⟩
    have hA : IsIntegral A (r t) := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1, ?_, ?_⟩
      · monicity!
      · simpa [a, Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul] using h2
    have hmem : r t ∈ integralClosure A K := hA
    rw [integralClosure_idem] at hmem
    obtain ⟨y, hy⟩ := Algebra.mem_bot.mp hmem
    rw [← hy]
    exact y.property.isAlgebraic
  exact hint

/-- Proposition 3.4(2) applies to the loop read on the geometric Heegaard surface
(X l.1464–1469). -/
theorem NarrowMarking.transcendental_geometric_sq_trace [CharZero k] {B : BarGroups} {i : Fin 3}
    {ρ : B.H i →* Matrix.SpecialLinearGroup (Fin 2) k} (M : NarrowMarking B i ρ)
    (P : Fin (2 * M.genus - 2)) (t : Fin 3) :
    Transcendental ℚ
      ((ρ (M.bar.groupEquiv (M.embeddedPants.cuffClass (M.pants P t)))).val.trace ^ 2) := by
  simpa only [M.cuffClass_eq, NarrowMarking.cuff] using M.transcendental_sq_trace P t

/-- A narrow marking has at least one pair of pants and at least three cuffs. -/
theorem NarrowMarking.pos [CharZero k] {B : BarGroups} {i : Fin 3}
    {ρ : B.H i →* Matrix.SpecialLinearGroup (Fin 2) k} (M : NarrowMarking B i ρ) :
    0 < 2 * M.genus - 2 ∧ 3 ≤ 3 * M.genus - 3 := by
  have := M.two_le_genus
  omega

/-- **The pin** (nodes I.15, I.18-I.24): matched `SL₂` representations of the three handle bars
at a generic point of the matching equations.

* `eqs`: equations (3.6)-(3.7) (node I.20; X l.1140-1146).
* `matched`: the trace table (X l.1128-1133).
* `dense_constituent`: Proposition 3.2(1), density on each constituent (X l.1156-1157).
* `jacobian`: Proposition 3.2(1), "With the two knot characters fixed, the equations cut out a
  smooth surface at this point and `x, y, X, Y` each have nonzero differential" (node I.21;
  X l.1158-1160): deleting the column of any one of `x, y, X, Y` leaves a matrix of rank three.
* `generic`: `c² ≠ 4`, `h ≠ 0` and likewise on the second knot (node I.18; X l.1079-1101).
* `regular_gluing`: the link-companion meridian `W = λ_J = μ_T` has `tr(W)² ≠ 4` on each
  knot bar (X l.1025). This is a separate peripheral curve from the satellite longitude in
  `h_def` and `H'_def`. In Section 3.2, `s = tr W` is the character-curve coordinate
  (X l.1036-1043, 1068-1078); the generic active characters of Proposition 3.2 avoid `s = ±2`
  (X l.1153-1155). These are the additional open conditions used at X l.2130-2138.
-/
structure MatchedPinData (k : Type) [Field k] [CharZero k] (B : BarGroups) where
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
  /-- Regular semisimplicity of the link-companion gluing meridians at the pin
  (X l.1025, 2130-2138), separate from the knot-meridian conditions in `generic`. -/
  regular_gluing : ∀ i : Fin 2, (ρ i.castSucc (B.gluingMeridian i)).val.trace ^ 2 ≠ 4
  /-- Density on each of the three vertices of a knot bar and the single vertex of bar 45
  (X l.1156-1157, 1195-1207). The link minor at X l.3500 uses vertex 1. -/
  dense_constituent : ∀ (i j : Fin 3), (i ≠ 2 ∨ j = 0) →
    ∀ P : MvPolynomial (Fin 2 × Fin 2) k,
    (∀ g : B.piece i j, MvPolynomial.eval (fun ij => (ρ i (B.incl i j g)).val ij.1 ij.2) P = 0) →
    ∀ A : Matrix.SpecialLinearGroup (Fin 2) k, MvPolynomial.eval (fun ij => A.val ij.1 ij.2) P = 0
  jacobian : ∀ v : Fin 4,
    ((matchingJacobian c h C H' x y X Y Z).submatrix id (Fin.succAbove v.castSucc)).rank = 3

/-- **Proposition 3.2(2)** (node I.22; X l.1161-1163, proof l.1208-1313): "Over any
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
fractional linear change of parameter. -/
def MatchedPinData.Rigid [CharZero k] {B : BarGroups} (pin : MatchedPinData k B) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L]
    (ρ' : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure (RatFunc L)))
    (r : ∀ i, ExternalWord B i → RatFunc L) (t' : Fin 4 → AlgebraicClosure (RatFunc L))
    (bad : Finset L) (s₀ : L), s₀ ∉ bad →
    (∀ i w, algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (r i w) =
      (ρ' i w.eval).val.trace ^ 2) →
    (∀ i w, ∀ a ∉ bad, (r i w).denom.eval a ≠ 0) →
    (∀ i w, (r i w).eval (RingHom.id L) s₀ = algebraMap k L ((pin.ρ i w.eval).val.trace ^ 2)) →
    PolygonMatched B (fun i g => (ρ' i g).val.trace ^ 2) t' →
    ∀ i w, ∃ a : L, r i w = RatFunc.C a

/-- **Proposition 3.2(2) on the affine line** (X l.1161–1163 with the domain of
X l.2206–2207): a family of external squared traces which is regular on the whole affine line
over an algebraically closed extension `L`, comes at its generic point from `SL₂`
representations of the three bars with matching polygon squared traces, and passes through
the pin, is constant.

This is the instance `bad = ∅` of `MatchedPinData.Rigid`
(`MatchedPinData.Rigid.affineRigid`). It is the only form of rigidity consumed in one colour:
"In the individual test there is only a single root and the domain is an affine line"
(X l.2206–2207). The two forms differ: three product bars `S¹ × Σ₁,₁ × I` satisfy this one and
not `Rigid` (`ExoticS4.Spikes.ProductBar.rigidity_forms_differ`). -/
def MatchedPinData.AffineRigid [CharZero k] {B : BarGroups} (pin : MatchedPinData k B) : Prop :=
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L]
    (ρ' : ∀ i, B.H i →* Matrix.SpecialLinearGroup (Fin 2) (AlgebraicClosure (RatFunc L)))
    (r : ∀ i, ExternalWord B i → RatFunc L) (t' : Fin 4 → AlgebraicClosure (RatFunc L))
    (s₀ : L),
    (∀ i w, algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (r i w) =
      (ρ' i w.eval).val.trace ^ 2) →
    (∀ i w, ∀ a, (r i w).denom.eval a ≠ 0) →
    (∀ i w, (r i w).eval (RingHom.id L) s₀ = algebraMap k L ((pin.ρ i w.eval).val.trace ^ 2)) →
    PolygonMatched B (fun i g => (ρ' i g).val.trace ^ 2) t' →
    ∀ i w, ∃ a : L, r i w = RatFunc.C a

/-- A pin with rigidity and narrow Heegaard markings (X l.1160–1165, 1456–1629).

The rigidity field is rigidity on the affine line, the form used by the proof of Theorem 5.A
(X l.2205–2219) and the only form used anywhere in the chain to Theorem 1.2. The paper proves
the stronger `MatchedPinData.Rigid` for the knot bars (Proposition 3.2(2)); it implies this
field by `MatchedPinData.Rigid.affineRigid`. Stating the weaker field makes every structure
built on a pin (`VacuumSewing` with Lemma 6.6 and Theorem 6.8, `PolygonModule`,
`PageEstimate`, `DetectionSetup`) independent of which bars satisfy the `P¹` form. -/
structure MatchedPin (k : Type) [Field k] [CharZero k] (B : BarGroups)
    extends MatchedPinData k B where
  /-- Rigidity of the external squared traces on a family over the whole affine line through
  the pin (X l.1161–1163, 2206–2207). -/
  affineRigid : toMatchedPinData.AffineRigid
  /-- Narrow Heegaard markings of the three bars. -/
  marking : ∀ i, NarrowMarking B i (ρ i)

/-- Whole-bar density follows by restriction to vertex zero (X l.1156-1157). -/
theorem MatchedPin.dense [CharZero k] {B : BarGroups} (pin : MatchedPin k B) (i : Fin 3)
    (P : MvPolynomial (Fin 2 × Fin 2) k)
    (h : ∀ g, MvPolynomial.eval (fun ij => (pin.ρ i g).val ij.1 ij.2) P = 0) :
    ∀ A : Matrix.SpecialLinearGroup (Fin 2) k,
      MvPolynomial.eval (fun ij => A.val ij.1 ij.2) P = 0 :=
  pin.dense_constituent i 0 (.inr rfl) P (fun g => h (B.incl i 0 g))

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
