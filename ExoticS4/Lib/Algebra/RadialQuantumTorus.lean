/-
The normalized determinant pairing on the radial lattice, and the corresponding quantum torus.
-/
module

public import ExoticS4.Lib.Algebra.RadialLambda
public import TauCeti.Algebra.QuantumTorus.Basic

/-!
# The radial lattice and its normalized determinant pairing

The winding lattice `Λ = {(d, n) ∈ ℤ² : d ≡ n (mod 2)}` of Paper X §7.3 (l.5140–5180,
`RadialLambda.lean`) is the set of labels of the radial-fiber lines. This file defines the
normalized pairing

`ω u v = detPair u v / 2`,

which is integral on `Λ × Λ` because `detPair` is even there (`detPair_even`), and records the
facts about it that the quantum-torus formalism needs:

* `latticeForm`: `ω` as a `ℤ`-valued alternating bilinear form on `↥Λ` (`latticeForm_isAlt`);
* `latticeForm_basis`: `ω((1, 1), (1, -1)) = -1`;
* `radical_eq_bot`: the radical of `ω` in `Λ` is trivial, i.e. the induced map `Λ → Hom(Λ, ℤ)`
  is injective;
* `latticeMonomial_mul`: the multiplication law
  `monomial u ω a * monomial u ω b = (u ^ ω a b) • monomial u ω (a + b)`, a restatement of
  `QuantumTorus.monomial_mul_monomial` specialized to `radialLatticeAddSubgroup`.

**Scope.** Paper X §7.3 does not state this pairing. It records the labeling rule
`l_k l_k' = l_{k+k'} [<k,k'>/2]` (l.5161–5174) and the vanishing of the obstructing 3-cocycle;
the identification of `<k, k'>` with `detPair k k'` and of `[<k,k'>/2]` with the exponent
`u ^ (detPair k k' / 2)` is this formalization's choice, matching the blueprint note
(`blueprint/notes-A-sec4-5.md`, "Quantum-torus twist"). Nothing here constructs the category of
graded lines, a fiber functor, a braiding, or an associator, and nothing here concerns
`H³(Λ, kˣ)`; see `RadialAssociator.lean` and `LatticeThirdCohomology.lean` for the associator
layer. Alternation is not needed for the algebra construction of the quantum torus; it enters
the inverse and commutation formulas of `TauCeti.QuantumTorus`. No classification of the center
of the quantum torus is claimed or proved here.
-/

@[expose] public section

namespace ExoticS4.RadialQuantumTorus

open ExoticS4.RadialLambda

private theorem detPair_add_left (u v w : ℤ × ℤ) :
    detPair (u + v) w = detPair u w + detPair v w := by
  simp only [detPair, Prod.fst_add, Prod.snd_add]
  ring

private theorem detPair_add_right (u v w : ℤ × ℤ) :
    detPair u (v + w) = detPair u v + detPair u w := by
  simp only [detPair, Prod.fst_add, Prod.snd_add]
  ring

private theorem detPair_smul_left (c : ℤ) (u v : ℤ × ℤ) :
    detPair (c • u) v = c * detPair u v := by
  simp only [detPair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem detPair_smul_right (c : ℤ) (u v : ℤ × ℤ) :
    detPair u (c • v) = c * detPair u v := by
  simp only [detPair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem half_add_of_even {a b : ℤ} (ha : Even a) (hb : Even b) :
    (a + b) / 2 = a / 2 + b / 2 := by
  obtain ⟨p, rfl⟩ := ha
  obtain ⟨q, rfl⟩ := hb
  omega

private theorem half_mul_left_of_even (c a : ℤ) (ha : Even a) :
    (c * a) / 2 = c * (a / 2) := by
  obtain ⟨d, rfl⟩ := ha
  have h : (d + d) / 2 = d := by omega
  have h2 : c * (d + d) = 2 * (c * d) := by ring
  rw [h2, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0), h]

/-- The normalized determinant pairing `ω u v = detPair u v / 2`, integer-valued on `Λ × Λ`
and bilinear. Well-defined because `detPair` is even on `Λ × Λ` (`detPair_even`). -/
def latticeForm : LinearMap.BilinForm ℤ ↥radialLatticeAddSubgroup :=
  LinearMap.mk₂ ℤ
    (fun u v => detPair u.val v.val / 2)
    (fun u v w => by
      have hu : u.val ∈ radialLattice := u.property
      have hv : v.val ∈ radialLattice := v.property
      have hw : w.val ∈ radialLattice := w.property
      rw [show (u + v).val = u.val + v.val from rfl, detPair_add_left,
        half_add_of_even (detPair_even hu hw) (detPair_even hv hw)])
    (fun c u v => by
      have hu : u.val ∈ radialLattice := u.property
      have hv : v.val ∈ radialLattice := v.property
      rw [show (c • u).val = c • u.val from rfl, detPair_smul_left,
        half_mul_left_of_even c _ (detPair_even hu hv), smul_eq_mul])
    (fun u v w => by
      have hu : u.val ∈ radialLattice := u.property
      have hv : v.val ∈ radialLattice := v.property
      have hw : w.val ∈ radialLattice := w.property
      rw [show (v + w).val = v.val + w.val from rfl, detPair_add_right,
        half_add_of_even (detPair_even hu hv) (detPair_even hu hw)])
    (fun c u v => by
      have hu : u.val ∈ radialLattice := u.property
      have hv : v.val ∈ radialLattice := v.property
      rw [show (c • v).val = c • v.val from rfl, detPair_smul_right,
        half_mul_left_of_even c _ (detPair_even hu hv), smul_eq_mul])

@[simp] theorem latticeForm_apply (u v : ↥radialLatticeAddSubgroup) :
    latticeForm u v = detPair u.val v.val / 2 := rfl

/-- The normalized pairing is alternating. -/
theorem latticeForm_isAlt : latticeForm.IsAlt := by
  intro u
  change detPair u.val u.val / 2 = 0
  have h : detPair u.val u.val = 0 := by
    simp only [detPair]
    ring
  rw [h]
  rfl

/-- `(1, 1)` as an element of `Λ`. -/
def basisVec₁ : ↥radialLatticeAddSubgroup :=
  ⟨(1, 1), by change (1 : ℤ) % 2 = 1 % 2; decide⟩

/-- `(1, -1)` as an element of `Λ`. -/
def basisVec₂ : ↥radialLatticeAddSubgroup :=
  ⟨(1, -1), by change (1 : ℤ) % 2 = (-1 : ℤ) % 2; decide⟩

/-- The normalized pairing evaluates on the two test vectors: `ω((1, 1), (1, -1)) = -1`. -/
theorem latticeForm_basis :
    latticeForm basisVec₁ basisVec₂ = -1 := by
  rfl

/-- Multiplication of normalized monomials in the based quantum torus on the radial lattice:
`X^a X^b = u ^ (ω a b) • X^(a + b)`.

This is `QuantumTorus.monomial_mul_monomial` with the form specialized to `latticeForm`; the
unit exponent `ω a b = detPair a b / 2` matches the `[<k,k'>/2]` twist in the blueprint note
(`blueprint/notes-A-sec4-5.md`, "Quantum-torus twist"). No claim is made here about the
paper's monoidal category of radial-fiber lines. -/
theorem latticeMonomial_mul {R : Type*} [CommRing R] (u : Rˣ) (a b : ↥radialLatticeAddSubgroup) :
    TauCeti.QuantumTorus.monomial u latticeForm a *
        TauCeti.QuantumTorus.monomial u latticeForm b =
      ((u ^ (latticeForm a b) : Rˣ) : R) •
        TauCeti.QuantumTorus.monomial u latticeForm (a + b) :=
  TauCeti.QuantumTorus.monomial_mul_monomial a b

/-- The radical of `ω` in `Λ` is trivial: if `ω u v = 0` for every `v ∈ Λ`, then `u = 0`.
The two vectors `(1, 1)` and `(1, -1)` suffice as test vectors. This is a statement about the
linear algebra of `ω`; no classification of the center of the quantum torus is claimed or proved
here. -/
theorem radical_eq_bot :
    (LinearMap.ker latticeForm).toAddSubgroup = ⊥ := by
  ext u
  simp only [Submodule.mem_toAddSubgroup]
  constructor
  · intro hu
    have hu' : ∀ v : ↥radialLatticeAddSubgroup, detPair u.val v.val = 0 := by
      intro v
      have h : latticeForm u = 0 := LinearMap.mem_ker.mp hu
      have h' := DFunLike.congr_fun h v
      rw [latticeForm_apply] at h'
      simp only [LinearMap.zero_apply] at h'
      obtain ⟨k, hk⟩ := detPair_even u.property v.property
      omega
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
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun v => by simp)

end ExoticS4.RadialQuantumTorus
