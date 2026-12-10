/-
The radial grading lattice with the determinant pairing, as a based quantum torus.
-/
module

public import ExoticS4.Lib.Algebra.LatticeThirdCohomology
public import TauCeti.Algebra.QuantumTorus.Basic

/-!
# The radial lattice quantum torus

Paper X §7.3 (l.5161–5174) uses the lattice `Λ = {(d, n) ∈ ℤ² : d ≡ n (mod 2)}` with the
bilinear form `ω(u, v) = detPair u v / 2` (`detPair u v = u.1 * v.2 - u.2 * v.1`) as the
indexing set for the radial-fiber lines of the "radial" realization. This file records the
facts about that lattice and that form that sit underneath the monoidal claim:

* `radialLattice` is an alternating bilinear form on `Λ`, so the `TauCeti` quantum torus
  `QuantumTorus R ↥Λ ω u` is defined and alternating;
* the normalized-monomial multiplication law specializes to
  `monomial u ω a * monomial u ω b = (u ^ (ω a b)) • monomial u ω (a + b)`
  (`latticeMonomial_mul`, a restatement of `QuantumTorus.monomial_mul_monomial`);
* the radical of `ω` on `Λ` is zero (`radical_eq_bot`), so the alternating form is
  nondegenerate.

The associator cocycle — the class in `H³(Λ, kˣ)` — is `ExoticS4.Lib.Algebra.RadialLambda`;
its trivialization is `ExoticS4.LatticeThirdCohomology.radialLattice_units_h3_trivial`.
Nothing here constructs the tensor category of graded lines, nor any fiber functor, nor the
braiding: those are not formalized.
-/

@[expose] public section

namespace ExoticS4.RadialQuantumTorus

open ExoticS4.RadialLambda ExoticS4.LatticeThirdCohomology

/-- The determinant pairing, restricted to the radial lattice, as a bilinear form on a
`ℤ`-module. The form `ω(u, v) = detPair u v` is alternating on `ℤ²`, hence alternating on `Λ`. -/
def latticeForm : LinearMap.BilinForm ℤ ↥radialLatticeAddSubgroup :=
  LinearMap.mk₂ ℤ
    (fun u v => detPair u.val v.val)
    (fun u v w => by
      obtain ⟨⟨c1, d1⟩, h₁⟩ := u
      obtain ⟨⟨c2, d2⟩, h₂⟩ := v
      obtain ⟨⟨c3, d3⟩, h₃⟩ := w
      change detPair (c1 + c2, d1 + d2) (c3, d3)
        = detPair (c1, d1) (c3, d3) + detPair (c2, d2) (c3, d3)
      simp only [detPair]
      ring)
    (fun c u v => by
      obtain ⟨⟨d, n⟩, h⟩ := u
      obtain ⟨⟨c1, d1⟩, _⟩ := v
      change detPair (c * d, c * n) (c1, d1) = c * detPair (d, n) (c1, d1)
      simp only [detPair]
      ring)
    (fun u v w => by
      obtain ⟨⟨c1, d1⟩, _⟩ := u
      obtain ⟨⟨c2, d2⟩, _⟩ := v
      obtain ⟨⟨c3, d3⟩, _⟩ := w
      change detPair (c1, d1) (c2 + c3, d2 + d3)
        = detPair (c1, d1) (c2, d2) + detPair (c1, d1) (c3, d3)
      simp only [detPair]
      ring)
    (fun c u v => by
      obtain ⟨⟨d, n⟩, _⟩ := u
      obtain ⟨⟨c1, d1⟩, _⟩ := v
      change detPair (d, n) (c * c1, c * d1) = c * detPair (d, n) (c1, d1)
      simp only [detPair]
      ring)

@[simp] theorem latticeForm_apply (u v : ↥radialLatticeAddSubgroup) :
    latticeForm u v = detPair u.val v.val := rfl

/-- The restricted pairing is alternating. -/
theorem latticeForm_isAlt : latticeForm.IsAlt := by
  intro u
  simp only [latticeForm_apply, detPair]
  ring

/-- Multiplication of normalized monomials in the quantum torus on the radial lattice:
`X^u X^v = u ^ (ω u v) • X^(u+v)` with `ω = latticeForm`. This is the multiplication law used
in X §7.3 l.5161–5174. -/
theorem latticeMonomial_mul {R : Type*} [CommRing R] (u : Rˣ) (a b : ↥radialLatticeAddSubgroup) :
    TauCeti.QuantumTorus.monomial u latticeForm a *
        TauCeti.QuantumTorus.monomial u latticeForm b =
      ((u ^ (latticeForm a b) : Rˣ) : R) •
        TauCeti.QuantumTorus.monomial u latticeForm (a + b) :=
  TauCeti.QuantumTorus.monomial_mul_monomial a b

/-- The basis of `Λ` used throughout: `(1, 1)` and `(1, -1)`. -/
def latticeBasisVec (i : Fin 2) : ↥radialLatticeAddSubgroup :=
  ![⟨(1, 1), by change (1 : ℤ) % 2 = 1 % 2; decide⟩,
    ⟨(1, -1), by change (1 : ℤ) % 2 = -1 % 2; decide⟩] i

/-- The radial lattice pairing evaluates on the basis: `ω ((1,1), (1,-1)) = -2`. -/
theorem latticeForm_basis :
    latticeForm (latticeBasisVec 0) (latticeBasisVec 1) = -2 := by
  simp [latticeForm, latticeBasisVec, detPair]

/-- The radical of the restricted pairing is trivial: if `detPair u v = 0` for every `v ∈ Λ`,
then `u = 0`. The two test vectors `(1, 1)` and `(1, -1)` suffice. This is the alternating-form
input to the classification of the center of the quantum torus on `Λ` (X §7.3). -/
theorem radical_eq_bot :
    (LinearMap.ker latticeForm).toAddSubgroup = ⊥ := by
  ext u
  simp only [Submodule.mem_toAddSubgroup]
  constructor
  · intro hu
    have hu' : ∀ v : ↥radialLatticeAddSubgroup, detPair u.val v.val = 0 := by
      intro v
      have h : latticeForm u = 0 := LinearMap.mem_ker.mp hu
      have := DFunLike.congr_fun h v
      simpa using this
    have h1 : detPair u.val ((1 : ℤ), (1 : ℤ)) = 0 :=
      hu' ⟨((1 : ℤ), (1 : ℤ)), by change (1 : ℤ) % 2 = (1 : ℤ) % 2; rfl⟩
    have h2 : detPair u.val ((1 : ℤ), (-1 : ℤ)) = 0 :=
      hu' ⟨((1 : ℤ), (-1 : ℤ)), by change (1 : ℤ) % 2 = (-1 : ℤ) % 2; decide⟩
    obtain ⟨⟨d, n⟩, _⟩ := u
    simp only [detPair] at h1 h2
    have hd : d = 0 := by omega
    have hn : n = 0 := by omega
    exact Subtype.ext (Prod.ext hd hn)
  · rintro rfl
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun v => by simp [latticeForm])

end ExoticS4.RadialQuantumTorus
