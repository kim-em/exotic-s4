import Mathlib
import ExoticS4.Certificate.Quartic
import ExoticS4.Paper.Characters.Trace

/-!
# External inputs of Section 3 (scaffolding: every theorem here is `sorry`)

Section 3 of "Exotic four-spheres detected by Khovanov homology" uses several theorems from
algebraic geometry and finite group theory which are not in Mathlib (checked against the Mathlib
revision pinned by this repository: there is no Lang–Weil estimate, no theory of elliptic
surfaces, of the geometric genus or of uniruledness, no genus of a curve over a general field, no
classification of the subgroups of `PSL₂(q)`, and no determination of `Aut PSL₂(q)`).

This file states, as theorems with proof `sorry`, the exact forms in which the paper uses them.
Nothing here is proved. No definition in this file is `sorry`.

| Theorem | Source | Used at (paper lines) |
|---|---|---|
| `doubleTwist_rational_constant` | Macasieb–Petersen–van Luijk [36, Theorem 1.1] | 1068–1078, 1282 |
| `matchingSurface_not_uniruled` | Weil [39, §2]; Miranda [38, (II.5.2), (III.4.3)] | 1236–1255 |
| `lang_weil` | Lang–Weil [40] | 1538–1541 |
| `dickson_SL2` | Dickson [41, §260] | 1543–1549 |
| `aut_PSL2_sq_trace` | Steinberg [42, Theorem 12.5.1] | 1553–1555 |

Each statement is a *derived* form: it is the consequence that the paper draws from the cited
theorem, phrased in elementary terms, because the objects of the cited theorem (genus, elliptic
surface, uniruled) cannot be stated with Mathlib as it stands. The docstrings record how each
form follows from the cited source. These derivations have been checked only on paper.

Sanity check for `doubleTwist_rational_constant`, independent of [36]: by (3.4) the curve is
the double cover `z² = (s - 2)² S_{n-1}(s)² + 4 (S_{n-1}(s) - S_{n-2}(s))²` of the `s`-line; the
right-hand side has degree `2|n|`, and a computer algebra check shows that it is squarefree for
`n = ±10, ±14, ±22`, which gives a geometrically irreducible hyperelliptic curve of genus
`|n| - 1`, in agreement with the statement.
-/

open Polynomial

namespace ExoticS4.Characters.External

open ExoticS4.Certificate

/-! ### The character curve of the double-twist knots -/

/-- **External (Macasieb–Petersen–van Luijk [36, Theorem 1.1]); paper lines 1068–1078, 1282.**

Paper: "In characteristic zero the curve in `(s, y_t)` is geometrically irreducible and its smooth
projective model has genus `|n| - 1`. […] Since `|n| ≥ 10`, a map from an open rational curve to
this locus is constant, even after extending the algebraically closed ground field."

Form stated: over an algebraically closed field `k` of characteristic zero, for `n = ±2p` with
`p ≥ 5` prime, any `k(τ)`-valued point `(s, t, c²)` of the equations (3.2)–(3.3) with `d₀ ≠ 0`
is constant. A geometrically irreducible curve whose smooth projective model has genus
`|n| - 1 ≥ 9` admits no nonconstant rational map from `ℙ¹`; by
`DoubleTwist.curve_of_relation` and `DoubleTwist.relation_of_curve` the equations (3.2)–(3.3)
with `d₀ ≠ 0` are equivalent to (3.4), in which `t = 1/y_t` and `c²` are functions of
`(s, y_t)`.

The Chebyshev polynomials `S_j` of the paper are `Polynomial.Chebyshev.S`. -/
theorem doubleTwist_rational_constant {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) {n : ℤ} (hn : n = 2 * p ∨ n = -(2 * p)) {s t c2 : RatFunc k}
    (h32 : s = 2 + t ^ 2 * ((t - 2) * (t + 2 - c2)))
    (h33 : (Chebyshev.S (RatFunc k) (n - 2)).eval s =
      (Chebyshev.S (RatFunc k) (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c2)))
    (hd : (t - 2) * (t + 2 - c2) ≠ 0) :
    ∃ s₀ t₀ c₀ : k, s = RatFunc.C s₀ ∧ t = RatFunc.C t₀ ∧ c2 = RatFunc.C c₀ := by
  sorry

/-! ### The matching surface is not uniruled -/

/-- The `j`-invariant `1728 · 4I³/(4I³ - J₄²) ∈ k(T)` of the Jacobian of the generic fibre
`(U Z)² = F(U)` of the matching surface over the `T`-line (paper line 1239), for parameters
`q, Q, h, H' ∈ k`. -/
noncomputable def jInvariant {k : Type*} [Field k] (q Q h H' : k) : RatFunc k :=
  1728 * (4 * invI (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X ^ 3) /
    (4 * invI (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X ^ 3 -
      invJ (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X ^ 2)

/-- **External (Weil [39, §2]; Miranda [38, (II.5.2), (III.4.3)]; birational invariance of
`p_g`); paper lines 1236–1255.**

Paper: the generic fibre of the matching surface over the `T`-line is `(U Z)² = F(U)`; "The
binary quartic discriminant is proportional to `4I³ - J₄²`, which is nonzero, so the generic
cover has genus one. By Weil's formula […] `j = 1728 · 4I³/(4I³ - J₄²)` […] has degree 36. […]
`12 χ(𝒪) ≥ deg(j) = 36`, and the Jacobian has nonzero geometric genus, since
`p_g ≥ χ(𝒪) - 1`. […] the pullback of a nonzero regular two-form is nonzero. This rules out
uniruledness in characteristic zero. […] If a rational curve over an extension passed through
its geometric generic point, spreading its parametrization would give a dominating family of
rational curves over `k`. Thus any map from an open rational curve through the chosen generic
point and into this fixed surface is constant."

Form stated: let `k` be algebraically closed of characteristic zero and let `q, Q, h, H' ∈ k`
be parameters for which `j ∈ k(T)` has degree 36 (hypothesis `hdeg`: the degree of a rational
function is the larger of the degrees of its numerator and denominator in lowest terms; this
forces `4I³ - J₄² ≠ 0`). Let `L` be any field extension of `k` and let `T, U, Z ∈ L(τ)` satisfy
`(U Z)² = F(U)`, with `T, U` algebraically independent over `k` (the image of the rational
curve contains the generic point of the surface; this is implied by the paper's hypothesis that
the curve passes through the geometric generic point). Then `T, U, Z` are constant.

The hypothesis `hdeg` is what `ExoticS4.Characters.j_degree_certified` (which rests on
`ExoticS4.Certificate.certificate_char_zero`) proves at `(q, Q, h, H') = (2, 3, 1, 2)` over `ℚ`.
Not formalised: the base change of that certificate from `ℚ` to `k`, and the paper's passage to
a nonempty Zariski open set of parameters by semicontinuity. -/
theorem matchingSurface_not_uniruled {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {q Q h H' : k}
    (hdeg : max (jInvariant q Q h H').num.natDegree (jInvariant q Q h H').denom.natDegree = 36)
    {L : Type*} [Field L] [Algebra k L] {T U Z : RatFunc L}
    (hTU : ∀ P : MvPolynomial (Fin 2) k, P ≠ 0 →
      MvPolynomial.eval₂ ((RatFunc.C (K := L)).comp (algebraMap k L)) ![T, U] P ≠ 0)
    (hsurf : let ι : k → RatFunc L := fun a => RatFunc.C (algebraMap k L a)
      (U * Z) ^ 2 = a₄ (ι q) (ι Q) (ι h) (ι H') T * U ^ 4 + a₃ (ι q) (ι Q) (ι h) (ι H') T * U ^ 3
        + a₂ (ι q) (ι Q) (ι h) (ι H') T * U ^ 2 + a₁ (ι q) (ι Q) (ι h) (ι H') T * U
        + a₀ (ι q) (ι Q) (ι h) (ι H') T) :
    ∃ T₀ U₀ Z₀ : L, T = RatFunc.C T₀ ∧ U = RatFunc.C U₀ ∧ Z = RatFunc.C Z₀ := by
  sorry

/-! ### Finite fields: point counts and subgroups of `SL₂` -/

/-- **External (Lang–Weil [40]); paper lines 1538–1541.**

Paper: "the Lang–Weil estimate `q^s + O(q^{s-1/2})` for `S`", for a smooth geometrically
integral model `S` of dimension `s` over a finite field.

Form stated (affine case, which suffices after shrinking `S`): let `A` be a finitely generated
algebra over a finite field `F` such that `A ⊗_F F̄` is a domain, of Krull dimension `s`. Then
there is a constant `C` such that for every finite field extension `E` of `F` the number of
`E`-points of `Spec A` differs from `|E|^s` by at most `C |E|^{s - 1/2}`. -/
theorem lang_weil {F : Type} [Field F] [Fintype F] {A : Type} [CommRing A] [Algebra F A]
    [Algebra.FiniteType F A] (hA : IsDomain (TensorProduct F (AlgebraicClosure F) A)) {s : ℕ}
    (hs : ringKrullDim A = s) :
    ∃ C : ℝ, ∀ (E : Type) [Field E] [Fintype E] [Algebra F E],
      |(Nat.card (A →ₐ[F] E) : ℝ) - (Fintype.card E : ℝ) ^ s| ≤
        C * (Fintype.card E : ℝ) ^ ((s : ℝ) - 1 / 2) := by
  sorry

open Matrix in
/-- **External (Dickson [41, §260]); paper lines 1543–1549.**

Paper: "At each of the chosen points the projective image in every zone is `PSL₂(q)`. Indeed
Dickson's subgroup classification leaves only the line stabilizers, torus normalizers,
exceptional groups, and subfield groups as possible proper subgroups. The open and order tests
exclude the first three possibilities. For a projective subfield matrix represented by `M` over
the proper subfield, its squared trace after determinant-one normalization is
`(tr M)² / det M`, in that subfield, contradicting the choice of `f`."

Form stated: let `F` be a finite field of odd characteristic and `G ≤ SL₂(F)` a subgroup which

* fixes no line of `F̄²` (`hline`),
* preserves no unordered pair of lines of `F̄²` (`hpair`),
* contains a semisimple element of projective order greater than 5 (`hord`),
* contains an element whose squared trace lies in no proper subfield of `F` (`hgen`).

Then the image of `G` in `PSL₂(F)` is everything: every element of `SL₂(F)` is `± ` an element
of `G`. -/
theorem dickson_SL2 {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (G : Subgroup (SpecialLinearGroup (Fin 2) F))
    (hline : ¬ ∃ v : Fin 2 → AlgebraicClosure F, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : AlgebraicClosure F,
      (g.val.map (algebraMap F (AlgebraicClosure F))) *ᵥ v = c • v)
    (hpair : ¬ ∃ v w : Fin 2 → AlgebraicClosure F,
      LinearIndependent (AlgebraicClosure F) ![v, w] ∧ ∀ g ∈ G,
        ((∃ c : AlgebraicClosure F, (g.val.map (algebraMap F (AlgebraicClosure F))) *ᵥ v = c • v) ∧
          (∃ c : AlgebraicClosure F, (g.val.map (algebraMap F (AlgebraicClosure F))) *ᵥ w = c • w))
        ∨ ((∃ c : AlgebraicClosure F, (g.val.map (algebraMap F (AlgebraicClosure F))) *ᵥ v = c • w)
          ∧ (∃ c : AlgebraicClosure F,
            (g.val.map (algebraMap F (AlgebraicClosure F))) *ᵥ w = c • v)))
    (hord : ∃ g ∈ G, g.val.trace ^ 2 ≠ 4 ∧
      ∀ m ∈ Finset.Icc 1 5, (g ^ m).val ≠ 1 ∧ (g ^ m).val ≠ -1)
    (hgen : ∃ g ∈ G, Subfield.closure {g.val.trace ^ 2} = ⊤) :
    ∀ x : SpecialLinearGroup (Fin 2) F, ∃ y ∈ G, y.val = x.val ∨ y.val = -x.val := by
  sorry

open Matrix in
/-- **External (Steinberg [42, Theorem 12.5.1]: every automorphism of `PSL₂(q)` is projective
semilinear); paper lines 1553–1555.**

Paper: "By Steinberg's automorphism theorem, every automorphism of `PSL₂(q)` is projective
semilinear, so this linkage would identify the two squared traces `f` up to Frobenius."

Form stated: for a finite field `F` of characteristic `p` and an automorphism `φ` of `PSL₂(F)`
there is `e` such that `tr² (φ g) = (tr² g)^{p^e}` for all `g`, where `tr²` is the squared trace
of either lift to `SL₂(F)`. -/
theorem aut_PSL2_sq_trace {F : Type*} [Field F] [Fintype F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (φ : ProjectiveSpecialLinearGroup (Fin 2) F ≃* ProjectiveSpecialLinearGroup (Fin 2) F) :
    ∃ e : ℕ, ∀ g g' : SpecialLinearGroup (Fin 2) F,
      φ (QuotientGroup.mk g) = QuotientGroup.mk g' →
        g'.val.trace ^ 2 = (g.val.trace ^ 2) ^ p ^ e := by
  sorry

end ExoticS4.Characters.External
