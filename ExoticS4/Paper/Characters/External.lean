import Mathlib
import ExoticS4.Certificate.Quartic
import ExoticS4.Paper.Characters.Trace
import ExoticS4.Paper.Characters.TranscendentalDensity
import ExoticS4.Paper.Characters.DoubleTwistCurve
import ExoticS4.Paper.Characters.Longitude
import ExoticS4.Paper.Characters.MatchingRigidity

/-!
# Inputs of Section 3 from algebraic geometry and finite group theory

Section 3 of "Exotic four-spheres detected by Khovanov homology" uses several theorems from
algebraic geometry and finite group theory which are not in Mathlib (checked against the Mathlib
revision pinned by this repository: there is no Lang–Weil estimate, no theory of elliptic
surfaces, of the geometric genus or of uniruledness, no genus of a curve over a general field, no
classification of the subgroups of `PSL₂(q)`, and no determination of `Aut PSL₂(q)`).

The matching-surface theorem follows from the explicit Weierstrass charts in
`MatchingRigidity.lean`. The longitude theorem uses the explicit point in `Longitude.lean`.
The density proof uses torus interpolation in `TranscendentalDensity.lean`. The other two
results in the table are external inputs.

| Theorem | Source | Used at (paper lines) |
|---|---|---|
| `matchingSurface_not_uniruled` | `MatchingRigidity.lean` | 1253–1265, 1308–1309 |
| `longitude_trace_ne` | algebraic witness in `Longitude.lean` | 1088–1100 |
| `zariski_dense_SL2` | torus interpolation in `TranscendentalDensity.lean` | 1195–1207 |
| `dickson_SL2` | Dickson [41, §260] | 1543–1549 |
| `aut_PSL2_sq_trace` | Steinberg [42, Theorem 12.5.1] | 1553–1555 |

Each external statement expresses the consequence used in the paper in elementary terms.
The docstrings record how the statements follow from their sources.
The mod-41 route for I.24 uses the conditional curve count in `MarkingTestFields.lean`.

The rational-family consequence of Macasieb–Petersen–van Luijk [36, Theorem 1.1] used at
lines 1068–1078 and 1282 is proved in `DoubleTwistCurve.lean` from the hyperelliptic model
of (3.4) and Lüroth's theorem.
-/

open Polynomial

namespace ExoticS4.Characters.External

open ExoticS4.Certificate

/-! ### The matching surface is not uniruled -/

/-- **Matching-surface rigidity (X 1253–1265 and 1308–1309).**

The proof uses the explicit covariant coordinates on the short Weierstrass equation.
Direct local order estimates give the two-form pole conditions on the parameter line.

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

The hypothesis `hdeg` is proved in `ExoticS4.Characters.Generic.exists_open_j_degree` for all
parameters outside the zero set of a nonzero polynomial, over every field in which `6 ≠ 0`
(and in `ExoticS4.Characters.Generic.j_degree_spec` at `(2, 3, 1, 2)` over every field of
characteristic zero). -/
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
  apply matching_family_constant_of_degree hdeg hTU
  simpa only [eval_quarticAt, IsScalarTower.algebraMap_eq k L (RatFunc L),
    RatFunc.algebraMap_eq_C, RingHom.comp_apply] using hsurf

/-! ### Generic nonvanishing of `h` and Zariski density -/

open Matrix in
/-- **Longitude nonvanishing, paper lines 1088–1100.** The point at `tr w = -2`
constructed in `DoubleTwist.exists_longitude_trace_ne` has longitude trace greater than two.

Paper: "we use the fact that `J(4, 2n)` is hyperbolic for the values of `n` in question. […] At
complete holonomy, the derivative of the logarithmic longitude eigenvalue with respect to the
logarithmic meridian eigenvalue is nonreal. Hence the longitude, and also any nonzero power of
it, has nonconstant trace there. Irreducibility of the projective character curve now gives
generic nonvanishing of `h`."

Form stated: for `n = ±2p` and every `m ≠ 0` there is an irreducible `SL₂(ℂ)` representation of
the group of `D(n)` (a pair `u, v` of equal trace satisfying the relator, with commutator trace
`≠ 2`) at which the `m`-th power of the peripheral element `ℓ = w(v,u)ⁿ w(u,v)ⁿ` has
`(tr ℓᵐ)² ≠ 4`. By (3.5) this says that `h`, computed with `ℓᵐ` as longitude, does not vanish
identically on the character curve.

The paper does not display its longitude. `ℓ` is the standard longitude of the two-bridge
presentation `⟨u, v | W u = v W⟩`, `W = wⁿ`: the product of `W` and its reverse word, which here
equals `w(v,u)ⁿ` (the exponent sum of `u` in `w` is zero). It commutes with `u` by
`ExoticS4.Characters.DoubleTwist.longitude_commute`. The paper's longitude is a nonzero power
of the preferred longitude (lines 1090–1093), whence the quantification over `m`. -/
theorem longitude_trace_ne {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {n : ℤ}
    (hn : n = 2 * p ∨ n = -(2 * p)) {m : ℤ} (hm : m ≠ 0) :
    ∃ u v : SpecialLinearGroup (Fin 2) ℂ, SL2.tr u = SL2.tr v ∧
      DoubleTwist.w u v ^ n * u * (DoubleTwist.w u v ^ n)⁻¹ = v ∧
      SL2.tr (u * v * u⁻¹ * v⁻¹) ≠ 2 ∧
      SL2.tr ((DoubleTwist.w v u ^ n * DoubleTwist.w u v ^ n) ^ m) ^ 2 ≠ 4 := by
  have hsize : 5 ≤ 2 * p := by simpa [two_mul] using Nat.add_le_add hp5 hp.pos.le
  have hpos : (0 : ℤ) < 2 * p := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 5) hsize
  have hn0 : n ≠ 0 := hn.elim (fun h ↦ h ▸ hpos.ne') (fun h ↦ h ▸ neg_ne_zero.mpr hpos.ne')
  have heven : Even n := by
    rcases hn with h | h
    · exact ⟨p, by omega⟩
    · exact ⟨-(p : ℤ), by omega⟩
  obtain ⟨u, v, htr, hrel, hirr, hpow⟩ := DoubleTwist.exists_longitude_trace_ne hn0 heven
  exact ⟨u, v, htr, hrel, hirr, hpow m hm⟩

open Matrix in
/-- **Algebraic subgroup density in `SL₂` (X l.1195–1207).**

Paper: "An infinite proper algebraic subgroup of `SL₂` preserving no line normalizes a torus.
Its connected component is solvable, and if it has unipotent radical the entire group fixes the
line fixed by that radical. This proves density, also on the generic good reductions."

Form stated: over an algebraically closed field, an infinite subgroup of `SL₂(K)` which fixes
no line and preserves no unordered pair of lines is Zariski dense: a polynomial in the four
matrix entries vanishing on the subgroup vanishes on `SL₂(K)`. The proof takes a
large cyclic subgroup in a split torus and applies the torus density criterion. -/
theorem zariski_dense_SL2 {K : Type*} [Field K] [IsAlgClosed K]
    (G : Subgroup (SpecialLinearGroup (Fin 2) K)) (hinf : Infinite G)
    (hline : ¬ ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : K, g.val *ᵥ v = c • v)
    (hpair : ¬ ∃ v w : Fin 2 → K, LinearIndependent K ![v, w] ∧ ∀ g ∈ G,
      ((∃ c : K, g.val *ᵥ v = c • v) ∧ ∃ c : K, g.val *ᵥ w = c • w) ∨
        ((∃ c : K, g.val *ᵥ v = c • w) ∧ ∃ c : K, g.val *ᵥ w = c • v))
    (P : MvPolynomial (Fin 2 × Fin 2) K)
    (hP : ∀ g ∈ G, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0)
    (A : SpecialLinearGroup (Fin 2) K) : MvPolynomial.eval (fun ij => A.val ij.1 ij.2) P = 0 :=
  letI := hinf
  TranscendentalDensity.zariski_dense_of_infinite G hline hpair P hP A

/-! ### Finite fields: subgroups of `SL₂` -/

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
