/-
Chase–Harrison–Rosenberg Galois ring extensions, Galois coordinates,
trace surjectivity, and Galois descent for semilinear modules.
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.Tactic.Ring

/-!
# Chase–Harrison–Rosenberg Galois Ring Extensions and Module Descent

This pure-Mathlib module formalizes **Chase–Harrison–Rosenberg (CHR) Galois descent** for a finite
group `G` acting by `R`-algebra automorphisms on a commutative `R`-algebra `S`, over an arbitrary
commutative ring `R` (with no field, local, Noetherian, or `|G|`-invertibility assumptions).

## Main definitions and results

1. **CHR Galois ring extensions (`IsGaloisRingExt G R S`)**:
   * `galoisMap G R S : S ⊗[R] S →ₐ[R] (G → S)`, sending `s₁ ⊗ₜ s₂ ↦ fun g => s₁ * (g • s₂)`.
   * `IsGaloisRingExt G R S`: `algebraMap R S` is injective, its image is precisely the fixed
     subring `S^G`, and `galoisMap G R S` is bijective (`galoisTensorEquiv : S ⊗[R] S ≃ₐ[R] G → S`).
   * **CHR Galois coordinates** (`GaloisCoords G S`): finite sequences `x, y : Fin n → S` with
     `∑ i, x i * (g • y i) = if g = 1 then 1 else 0` for all `g : G`.
     We prove `galoisMap_surjective_iff_exists_coords`, `galoisMap_bijective_iff_exists_coords`,
     and `isGaloisRingExt_iff_exists_coords`.
   * **Concrete examples**:
     - `isGaloisRingExt_trivialTorsor`: the split `G`-torsor `TrivialTorsor G R` (`G → R` with
       left-translation action `(g • f) h = f (g⁻¹ * h)`).
     - `isGaloisRingExt_quadRoot`: the quadratic root extension
       `QuadExt R u = R[X] ⧸ Ideal.span {X^2 - C (u : R)}` for any commutative ring `R` with
       `IsUnit (2 : R)` and `u : Rˣ`, with `Multiplicative (ZMod 2)` acting by `X ↦ ±X`.

2. **Galois trace, projectivity, finiteness, and trace surjectivity**:
   * `galoisTraceR G R S : S →ₗ[R] R` satisfying `algebraMap R S (galoisTraceR s) = ∑ g, g • s`.
   * Explicit finite dual basis from CHR coordinates (`galoisTraceR_dual_basis`), yielding
     `galois_finite : Module.Finite R S` and `galois_projective : Module.Projective R S`.
   * `exists_galoisTrace_eq_one` and `galois_trace_surjective` over ANY commutative ring `R`
     (proved via the dual basis identity + Krull's theorem + Nakayama's determinant trick).
   * `galoisRetract G R S : S →ₗ[R] R`, an `R`-linear splitting of `algebraMap R S`.

3. **Semilinear `G`-modules and Galois descent equivalence**:
   * `SemilinearGModule G S M`: `g • (s • m) = (g • s) • (g • m)`.
   * `invariants G R S M : Submodule R M`, the `R`-module `M^G` of `G`-invariants.
   * `galoisDescentEquiv : S ⊗[R] invariants G R S M ≃ₗ[S] M` for every semilinear `G`-module `M`
     (no finiteness assumption on `M`).
   * `galoisAscentEquiv : N ≃ₗ[R] invariants G R S (S ⊗[R] N)` for every `R`-module `N`.
   * Full Hom-bijection `invariantsHomEquiv`, `baseChangeHomEquiv`, and endomorphism algebra
     descent `invariantsEndEquiv : semilinearEnd G R S M ≃ₐ[R] Module.End R (invariants G R S M)`.

4. **Exactness, descent of projectivity/finiteness, and tensor product descent**:
   * `invariants_exact` (plus `invariants_injective_of_injective` and
     `invariants_surjective_of_surjective`): `M ↦ M^G` is exact even when `|G|` is not invertible.
   * `invariants_projective_of_projective`, `invariants_finite_of_finite`,
     `projective_iff_invariants_projective`, `finite_iff_invariants_finite`.
   * `invariantsTensorEquiv : invariants G R S (M₁ ⊗[S] M₂) ≃ₗ[R]
       invariants G R S M₁ ⊗[R] invariants G R S M₂`.
-/

@[expose] public noncomputable section

namespace ExoticS4.GaloisTorsorDescent

open scoped TensorProduct
open TensorProduct

/-! ### Section 1: Group action automorphisms and the CHR Galois map -/

section GaloisMap

variable (G R S : Type*) [Group G] [CommRing R] [CommRing S] [Algebra R S]
  [MulSemiringAction G S] [SMulCommClass G R S]

/-- `G` fixes the image of `algebraMap R S`. -/
theorem smul_algebraMap (g : G) (r : R) :
    g • algebraMap R S r = algebraMap R S r := by
  rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

/-- The `R`-algebra endomorphism of `S` given by the action of `g : G`. -/
def actionAlgHom (g : G) : S →ₐ[R] S where
  toFun s := g • s
  map_one' := smul_one g
  map_mul' s₁ s₂ := smul_mul' g s₁ s₂
  map_zero' := smul_zero g
  map_add' s₁ s₂ := smul_add g s₁ s₂
  commutes' r := smul_algebraMap G R S g r

@[simp]
theorem actionAlgHom_apply (g : G) (s : S) : actionAlgHom G R S g s = g • s :=
  rfl

/-- The `R`-algebra automorphism of `S` given by the action of `g : G`. -/
def actionAlgEquiv (g : G) : S ≃ₐ[R] S :=
  AlgEquiv.ofAlgHom (actionAlgHom G R S g) (actionAlgHom G R S g⁻¹)
    (by ext s; simp)
    (by ext s; simp)

@[simp]
theorem actionAlgEquiv_apply (g : G) (s : S) : actionAlgEquiv G R S g s = g • s :=
  rfl

@[simp]
theorem actionAlgEquiv_symm_apply (g : G) (s : S) :
    (actionAlgEquiv G R S g).symm s = g⁻¹ • s :=
  rfl

/-- The subalgebra of `G`-fixed elements of `S`. -/
def fixedSubalgebra : Subalgebra R S where
  carrier := { s : S | ∀ g : G, g • s = s }
  mul_mem' {a b} ha hb g := by rw [smul_mul', ha g, hb g]
  one_mem' g := smul_one g
  add_mem' {a b} ha hb g := by rw [smul_add, ha g, hb g]
  zero_mem' g := smul_zero g
  algebraMap_mem' r g := smul_algebraMap G R S g r

@[simp]
theorem mem_fixedSubalgebra {s : S} :
    s ∈ fixedSubalgebra G R S ↔ ∀ g : G, g • s = s :=
  Iff.rfl

/-- The canonical Chase–Harrison–Rosenberg Galois map `S ⊗[R] S →ₐ[R] (G → S)`,
sending `s₁ ⊗ₜ s₂` to `fun g => s₁ * (g • s₂)`. -/
def galoisMap : S ⊗[R] S →ₐ[R] (G → S) :=
  Algebra.TensorProduct.lift
    (AlgHom.pi (fun _ : G => AlgHom.id R S))
    (AlgHom.pi (fun g : G => actionAlgHom G R S g))
    (fun _ _ => Commute.all _ _)

@[simp]
theorem galoisMap_tmul (s₁ s₂ : S) (g : G) :
    galoisMap G R S (s₁ ⊗ₜ[R] s₂) g = s₁ * (g • s₂) :=
  rfl

/-- A Chase–Harrison–Rosenberg (CHR) Galois extension of commutative rings:
`algebraMap R S` identifies `R` with the fixed subring `S^G`, and the canonical
Galois map `S ⊗[R] S →ₐ[R] (G → S)` is bijective. -/
class IsGaloisRingExt (G R S : Type*) [Group G] [Fintype G] [DecidableEq G]
    [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S] : Prop where
  algebraMap_injective : Function.Injective (algebraMap R S)
  fixedPoints_eq_range : ∀ s : S, (∀ g : G, g • s = s) ↔ s ∈ Set.range (algebraMap R S)
  galoisMap_bijective : Function.Bijective (galoisMap G R S)

/-- Convenience constructor for `IsGaloisRingExt` requiring only the forward implication
`(∀ g, g • s = s) → s ∈ Set.range (algebraMap R S)`. -/
theorem IsGaloisRingExt.mk' [Fintype G] [DecidableEq G]
    (hinj : Function.Injective (algebraMap R S))
    (hfix : ∀ s : S, (∀ g : G, g • s = s) → s ∈ Set.range (algebraMap R S))
    (hbij : Function.Bijective (galoisMap G R S)) :
    IsGaloisRingExt G R S where
  algebraMap_injective := hinj
  fixedPoints_eq_range s :=
    ⟨hfix s, by rintro ⟨r, rfl⟩ g; exact smul_algebraMap G R S g r⟩
  galoisMap_bijective := hbij

/-- The CHR Galois `R`-algebra isomorphism `S ⊗[R] S ≃ₐ[R] (G → S)`. -/
def galoisTensorEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] :
    S ⊗[R] S ≃ₐ[R] (G → S) :=
  AlgEquiv.ofBijective (galoisMap G R S) IsGaloisRingExt.galoisMap_bijective

@[simp]
theorem galoisTensorEquiv_tmul [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    (s₁ s₂ : S) (g : G) :
    galoisTensorEquiv G R S (s₁ ⊗ₜ[R] s₂) g = s₁ * (g • s₂) :=
  rfl

/-- For a CHR Galois ring extension, `R` is canonically isomorphic as an `R`-algebra
to the fixed subalgebra `S^G`. -/
def fixedSubalgebraEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] :
    R ≃ₐ[R] fixedSubalgebra G R S :=
  AlgEquiv.ofBijective (Algebra.ofId R (fixedSubalgebra G R S))
    ⟨fun _ _ h => IsGaloisRingExt.algebraMap_injective (G := G) (S := S)
        (congrArg Subtype.val h),
     fun ⟨s, hs⟩ => by
       obtain ⟨r, hr⟩ := (IsGaloisRingExt.fixedPoints_eq_range (G := G) (R := R) s).mp hs
       exact ⟨r, Subtype.ext hr⟩⟩

@[simp]
theorem fixedSubalgebraEquiv_apply [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (r : R) :
    (fixedSubalgebraEquiv G R S r : S) = algebraMap R S r :=
  rfl

/-- Bijection `R ≃ MulAction.fixedPoints G S` induced by `algebraMap R S`. -/
def fixedPointsEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] :
    R ≃ MulAction.fixedPoints G S where
  toFun r := ⟨algebraMap R S r, fun g => smul_algebraMap G R S g r⟩
  invFun s := (fixedSubalgebraEquiv G R S).symm ⟨s.val, s.property⟩
  left_inv r := by
    apply IsGaloisRingExt.algebraMap_injective (G := G) (S := S)
    exact congrArg Subtype.val ((fixedSubalgebraEquiv G R S).apply_symm_apply
      ⟨algebraMap R S r, fun g => smul_algebraMap G R S g r⟩)
  right_inv s := by
    ext
    exact congrArg Subtype.val ((fixedSubalgebraEquiv G R S).apply_symm_apply ⟨s.val, s.property⟩)

end GaloisMap

/-! ### Section 2: Chase–Harrison–Rosenberg Galois coordinates -/

section GaloisCoords

/-- Chase–Harrison–Rosenberg (CHR) Galois coordinates for a group action of `G` on `S`:
finite sequences `x, y : Fin n → S` satisfying `∑ i, x i * (g • y i) = δ_{g, 1}`. -/
structure GaloisCoords (G S : Type*) [Group G] [DecidableEq G]
    [CommRing S] [MulSemiringAction G S] where
  /-- Number of coordinate pairs. -/
  n : ℕ
  /-- Left coordinates. -/
  x : Fin n → S
  /-- Right coordinates. -/
  y : Fin n → S
  /-- The CHR Kronecker delta relation `∑ i, x i * (g • y i) = δ_{g, 1}`. -/
  sum_mul_smul : ∀ g : G, ∑ i : Fin n, x i * (g • y i) = if g = 1 then 1 else 0

namespace GaloisCoords

variable {G S : Type*} [Group G] [DecidableEq G] [CommRing S] [MulSemiringAction G S]

/-- Swapped form of the CHR relation: `∑ i, (g • x i) * y i = δ_{g, 1}`. -/
theorem sum_smul_mul (c : GaloisCoords G S) (g : G) :
    ∑ i : Fin c.n, (g • c.x i) * c.y i = if g = 1 then 1 else 0 := by
  have h1 : ∑ i : Fin c.n, (g • c.x i) * c.y i =
      g • ∑ i : Fin c.n, c.x i * (g⁻¹ • c.y i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul', smul_inv_smul]
  rw [h1, c.sum_mul_smul g⁻¹]
  by_cases hg : g = 1
  · subst hg; simp
  · have hginv : g⁻¹ ≠ 1 := inv_ne_one.mpr hg
    simp [hg, hginv]

/-- Generalized shifted form: `∑ i, (g • x i) * (h • y i) = δ_{g, h}`. -/
theorem sum_smul_mul_smul (c : GaloisCoords G S) (g h : G) :
    ∑ i : Fin c.n, (g • c.x i) * (h • c.y i) = if g = h then 1 else 0 := by
  have h1 : ∑ i : Fin c.n, (g • c.x i) * (h • c.y i) =
      g • ∑ i : Fin c.n, c.x i * ((g⁻¹ * h) • c.y i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul', ← mul_smul, mul_inv_cancel_left]
  rw [h1, c.sum_mul_smul (g⁻¹ * h)]
  by_cases hgh : g = h
  · subst hgh; simp
  · have hne : g⁻¹ * h ≠ 1 := by
      intro heq
      exact hgh (eq_of_inv_mul_eq_one heq)
    simp [hgh, hne]

end GaloisCoords

variable (G R S : Type*) [Group G]
  [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]

/-- The explicit section `(G → S) → S ⊗[R] S` constructed from CHR Galois coordinates `c`,
sending `f ↦ ∑ g, ∑ i, (f g * (g • x i)) ⊗ₜ y i`. -/
def galoisMapInvOfCoords [Fintype G] [DecidableEq G] (c : GaloisCoords G S) (f : G → S) :
    S ⊗[R] S :=
  ∑ g : G, ∑ i : Fin c.n, (f g * (g • c.x i)) ⊗ₜ[R] c.y i

theorem galoisMap_comp_invOfCoords [Fintype G] [DecidableEq G] (c : GaloisCoords G S) (f : G → S) :
    galoisMap G R S (galoisMapInvOfCoords G R S c f) = f := by
  ext h
  simp only [galoisMapInvOfCoords, map_sum, Finset.sum_apply, galoisMap_tmul]
  calc
    ∑ g : G, ∑ i : Fin c.n, f g * (g • c.x i) * (h • c.y i)
        = ∑ g : G, f g * ∑ i : Fin c.n, (g • c.x i) * (h • c.y i) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    _ = ∑ g : G, f g * (if g = h then 1 else 0) := by
          refine Finset.sum_congr rfl fun g _ => by rw [c.sum_smul_mul_smul]
    _ = f h := by simp

theorem galoisMapInvOfCoords_comp_galoisMap [Fintype G] [DecidableEq G]
    (hfix : ∀ s : S, (∀ g : G, g • s = s) → s ∈ Set.range (algebraMap R S))
    (c : GaloisCoords G S) (u : S ⊗[R] S) :
    galoisMapInvOfCoords G R S c (galoisMap G R S u) = u := by
  have hadd : ∀ u₁ u₂ : S ⊗[R] S,
      galoisMapInvOfCoords G R S c (galoisMap G R S (u₁ + u₂)) =
      galoisMapInvOfCoords G R S c (galoisMap G R S u₁) +
      galoisMapInvOfCoords G R S c (galoisMap G R S u₂) := by
    intro u₁ u₂
    simp only [map_add, galoisMapInvOfCoords, Pi.add_apply, add_mul, add_tmul,
      Finset.sum_add_distrib]
  induction u with
  | add u₁ u₂ ih₁ ih₂ =>
    rw [hadd, ih₁, ih₂]
  | tmul a b =>
    simp only [galoisMapInvOfCoords, galoisMap_tmul]
    rw [Finset.sum_comm]
    have hstep : ∀ i : Fin c.n,
        ∑ g : G, (a * (g • b) * (g • c.x i)) ⊗ₜ[R] c.y i =
        a ⊗ₜ[R] ((∑ g : G, g • (b * c.x i)) * c.y i) := by
      intro i
      have hinv : ∀ h : G, h • (∑ g : G, g • (b * c.x i)) = ∑ g : G, g • (b * c.x i) := by
        intro h
        rw [Finset.smul_sum]
        refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
        simp [mul_smul]
      obtain ⟨r, hr⟩ := hfix (∑ g : G, g • (b * c.x i)) hinv
      calc
        ∑ g : G, (a * (g • b) * (g • c.x i)) ⊗ₜ[R] c.y i
            = (∑ g : G, a * (g • (b * c.x i))) ⊗ₜ[R] c.y i := by
              rw [← TensorProduct.sum_tmul]
              congr 1
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [smul_mul', mul_assoc]
        _ = (a * ∑ g : G, g • (b * c.x i)) ⊗ₜ[R] c.y i := by rw [← Finset.mul_sum]
        _ = (r • a) ⊗ₜ[R] c.y i := by
              rw [← hr, Algebra.smul_def, mul_comm]
        _ = a ⊗ₜ[R] (r • c.y i) := TensorProduct.smul_tmul r a (c.y i)
        _ = a ⊗ₜ[R] ((∑ g : G, g • (b * c.x i)) * c.y i) := by
              rw [Algebra.smul_def, hr]
    simp_rw [hstep, ← TensorProduct.tmul_sum]
    congr 1
    calc
      ∑ i : Fin c.n, (∑ g : G, g • (b * c.x i)) * c.y i
          = ∑ i : Fin c.n, ∑ g : G, (g • b) * ((g • c.x i) * c.y i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [smul_mul', mul_assoc]
      _ = ∑ g : G, (g • b) * ∑ i : Fin c.n, (g • c.x i) * c.y i := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ g : G, (g • b) * (if g = 1 then 1 else 0) := by
            refine Finset.sum_congr rfl fun g _ => by rw [c.sum_smul_mul]
      _ = b := by simp

/-- The CHR Galois map is surjective if and only if CHR Galois coordinates exist. -/
theorem galoisMap_surjective_iff_exists_coords [Finite G] [DecidableEq G] :
    Function.Surjective (galoisMap G R S) ↔ Nonempty (GaloisCoords G S) := by
  let _ : Fintype G := Fintype.ofFinite G
  constructor
  · intro hsurj
    obtain ⟨u, hu⟩ := hsurj (Pi.single (1 : G) (1 : S))
    obtain ⟨n, x, y, rfl⟩ := TensorProduct.exists_sum_tmul_eq u
    refine ⟨⟨n, x, y, fun g => ?_⟩⟩
    have hg := congrFun hu g
    simpa [map_sum, Finset.sum_apply, Pi.single_apply] using hg
  · rintro ⟨c⟩ f
    exact ⟨galoisMapInvOfCoords G R S c f, galoisMap_comp_invOfCoords G R S c f⟩

/-- Under the fixed-ring condition, the CHR Galois map is bijective if and only if
CHR Galois coordinates exist. -/
theorem galoisMap_bijective_iff_exists_coords [Finite G] [DecidableEq G]
    (hfix : ∀ s : S, (∀ g : G, g • s = s) → s ∈ Set.range (algebraMap R S)) :
    Function.Bijective (galoisMap G R S) ↔ Nonempty (GaloisCoords G S) := by
  let _ : Fintype G := Fintype.ofFinite G
  constructor
  · intro hbij
    exact (galoisMap_surjective_iff_exists_coords G R S).mp hbij.2
  · rintro ⟨c⟩
    refine ⟨?_, (galoisMap_surjective_iff_exists_coords G R S).mpr ⟨c⟩⟩
    intro u₁ u₂ h
    have h₁ := galoisMapInvOfCoords_comp_galoisMap G R S hfix c u₁
    have h₂ := galoisMapInvOfCoords_comp_galoisMap G R S hfix c u₂
    rw [← h₁, ← h₂, h]

/-- Full coordinate characterization of `IsGaloisRingExt G R S`. -/
theorem isGaloisRingExt_iff_exists_coords [Fintype G] [DecidableEq G] :
    IsGaloisRingExt G R S ↔
      Function.Injective (algebraMap R S) ∧
      (∀ s : S, (∀ g : G, g • s = s) → s ∈ Set.range (algebraMap R S)) ∧
      Nonempty (GaloisCoords G S) := by
  constructor
  · intro h
    refine ⟨h.algebraMap_injective, fun s hs => (h.fixedPoints_eq_range s).mp hs, ?_⟩
    exact (galoisMap_surjective_iff_exists_coords G R S).mp h.galoisMap_bijective.2
  · rintro ⟨hinj, hfix, hcoords⟩
    exact IsGaloisRingExt.mk' G R S hinj hfix
      ((galoisMap_bijective_iff_exists_coords G R S hfix).mpr hcoords)

/-- Extract CHR Galois coordinates from any `IsGaloisRingExt G R S`. -/
theorem GaloisCoords.ofIsGaloisRingExt [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] :
    Nonempty (GaloisCoords G S) :=
  (galoisMap_surjective_iff_exists_coords G R S).mp
    (IsGaloisRingExt.galoisMap_bijective (G := G) (R := R) (S := S)).2

end GaloisCoords

/-! ### Section 3: Concrete examples of CHR Galois ring extensions -/

section Examples

/-! #### Example 1: The trivial (split) `G`-torsor `G → R` -/

/-- Wrapper for `G → R` equipped with the left-translation `G`-action
`(g • f).toFun h = f.toFun (g⁻¹ * h)`, avoiding instance conflicts with `Pi.mulAction`. -/
@[ext]
structure TrivialTorsor (G R : Type*) where
  /-- Underlying function `G → R`. -/
  toFun : G → R

namespace TrivialTorsor

variable {G R : Type*}

/-- Equivalence between `TrivialTorsor G R` and `G → R`. -/
def equivFun : TrivialTorsor G R ≃ (G → R) where
  toFun := toFun
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance [CommRing R] : CommRing (TrivialTorsor G R) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add f g := ⟨f.toFun + g.toFun⟩
  neg f := ⟨-f.toFun⟩
  sub f g := ⟨f.toFun - g.toFun⟩
  mul f g := ⟨f.toFun * g.toFun⟩
  nsmul n f := ⟨n • f.toFun⟩
  zsmul n f := ⟨n • f.toFun⟩
  npow n f := ⟨f.toFun ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc a b c := by ext h; exact add_assoc _ _ _
  zero_add a := by ext h; exact zero_add _
  add_zero a := by ext h; exact add_zero _
  nsmul_zero a := by ext h; exact zero_nsmul _
  nsmul_succ n a := by ext h; exact succ_nsmul _ _
  neg_add_cancel a := by ext h; exact neg_add_cancel _
  sub_eq_add_neg a b := by ext h; exact sub_eq_add_neg _ _
  zsmul_zero' a := by ext h; exact zero_zsmul _
  zsmul_succ' n a := by ext h; exact SubNegMonoid.zsmul_succ' n (a.toFun h)
  zsmul_neg' n a := by ext h; exact SubNegMonoid.zsmul_neg' n (a.toFun h)
  add_comm a b := by ext h; exact add_comm _ _
  left_distrib a b c := by ext h; exact left_distrib _ _ _
  right_distrib a b c := by ext h; exact right_distrib _ _ _
  zero_mul a := by ext h; exact zero_mul _
  mul_zero a := by ext h; exact mul_zero _
  mul_assoc a b c := by ext h; exact mul_assoc _ _ _
  one_mul a := by ext h; exact one_mul _
  mul_one a := by ext h; exact mul_one _
  npow_zero a := by ext h; exact pow_zero _
  npow_succ n a := by ext h; exact pow_succ _ _
  mul_comm a b := by ext h; exact mul_comm _ _
  natCast_zero := by ext h; exact Nat.cast_zero
  natCast_succ n := by ext h; exact Nat.cast_succ n
  intCast_ofNat n := by ext h; exact Int.cast_natCast n
  intCast_negSucc n := by ext h; exact Int.cast_negSucc n

@[simp] theorem zero_toFun [CommRing R] (h : G) : (0 : TrivialTorsor G R).toFun h = 0 := rfl
@[simp] theorem one_toFun [CommRing R] (h : G) : (1 : TrivialTorsor G R).toFun h = 1 := rfl
@[simp] theorem add_toFun [CommRing R] (f g : TrivialTorsor G R) (h : G) :
    (f + g).toFun h = f.toFun h + g.toFun h := rfl
@[simp] theorem mul_toFun [CommRing R] (f g : TrivialTorsor G R) (h : G) :
    (f * g).toFun h = f.toFun h * g.toFun h := rfl

theorem sum_toFun [CommRing R] {ι : Type*} (s : Finset ι) (f : ι → TrivialTorsor G R) (h : G) :
    (∑ i ∈ s, f i).toFun h = ∑ i ∈ s, (f i).toFun h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance [CommRing R] : Algebra R (TrivialTorsor G R) where
  smul r f := ⟨fun h => r * f.toFun h⟩
  algebraMap :=
    { toFun := fun r => ⟨fun _ => r⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  commutes' r f := by ext h; exact mul_comm r (f.toFun h)
  smul_def' r f := rfl

@[simp]
theorem algebraMap_toFun [CommRing R] (r : R) (h : G) :
    (algebraMap R (TrivialTorsor G R) r).toFun h = r :=
  rfl

/-- The left-translation action `(g • f).toFun h = f.toFun (g⁻¹ * h)` on `TrivialTorsor G R`. -/
instance [Group G] [CommRing R] : MulSemiringAction G (TrivialTorsor G R) where
  smul g f := ⟨fun h => f.toFun (g⁻¹ * h)⟩
  one_smul f := by ext h; exact congrArg f.toFun (by simp)
  mul_smul g₁ g₂ f := by ext h; exact congrArg f.toFun (by simp [mul_assoc])
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

@[simp]
theorem smul_toFun [Group G] [CommRing R] (g : G) (f : TrivialTorsor G R) (h : G) :
    (g • f).toFun h = f.toFun (g⁻¹ * h) :=
  rfl

instance [Group G] [CommRing R] : SMulCommClass G R (TrivialTorsor G R) where
  smul_comm _ _ _ := rfl

instance [Group G] [CommRing R] : SMulCommClass R G (TrivialTorsor G R) where
  smul_comm _ _ _ := rfl

/-- The split `G`-torsor `TrivialTorsor G R` is a CHR Galois ring extension of `R`
for any finite group `G` and any commutative ring `R`. -/
theorem isGaloisRingExt_trivialTorsor (G R : Type*) [Group G] [Fintype G] [DecidableEq G]
    [CommRing R] :
    IsGaloisRingExt G R (TrivialTorsor G R) := by
  rw [isGaloisRingExt_iff_exists_coords]
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ r₂ h
    exact congrArg (fun f => f.toFun 1) h
  · intro f hf
    refine ⟨f.toFun 1, ?_⟩
    ext h
    have hh := congrArg (fun u => u.toFun h) (hf h)
    simpa [smul_toFun] using hh
  · let e : G ≃ Fin (Fintype.card G) := Fintype.equivFin G
    refine ⟨⟨Fintype.card G,
      fun i => ⟨Pi.single (e.symm i) (1 : R)⟩,
      fun i => ⟨Pi.single (e.symm i) (1 : R)⟩,
      fun g => ?_⟩⟩
    ext h
    rw [sum_toFun]
    have hif : (if g = 1 then (1 : TrivialTorsor G R) else 0).toFun h =
        if g = 1 then (1 : R) else 0 := by
      split_ifs <;> rfl
    rw [hif]
    simp only [mul_toFun, smul_toFun]
    rw [Fintype.sum_equiv e.symm _ (fun k : G =>
      (Pi.single k (1 : R) : G → R) h * (Pi.single k (1 : R) : G → R) (g⁻¹ * h))
      (fun _ => rfl)]
    rw [Finset.sum_eq_single h]
    · simp only [Pi.single_eq_same, one_mul, Pi.single_apply]
      by_cases hg : g = 1
      · subst hg; simp
      · have hne : g⁻¹ * h ≠ h := by
          intro heq
          have : g⁻¹ = 1 := mul_right_cancel (heq.trans (one_mul h).symm)
          exact hg (inv_eq_one.mp this)
        simp [hg, hne]
    · intro k _ hk
      simp [Pi.single_eq_of_ne (Ne.symm hk)]
    · intro hmem
      exact absurd (Finset.mem_univ h) hmem

end TrivialTorsor

/-! #### Example 2: Quadratic root extension `R[X] / (X^2 - u)` -/

open Polynomial in
/-- The quadratic root extension `R[X] ⧸ Ideal.span {X^2 - C (u : R)}`,
defined via `AdjoinRoot`. -/
abbrev QuadExt (R : Type*) [CommRing R] (u : Rˣ) : Type _ :=
  AdjoinRoot (X ^ 2 - C (u : R))

namespace QuadExt

open Polynomial

/-- The Galois group `C₂ = Multiplicative (ZMod 2)` of a quadratic root extension. -/
abbrev QuadGroup : Type := Multiplicative (ZMod 2)

/-- The sign character `QuadGroup → ℤ` sending `1 ↦ 1` and the nontrivial element to `-1`. -/
def signVal (g : QuadGroup) : ℤ :=
  if g = 1 then 1 else -1

theorem signVal_one : signVal 1 = 1 := rfl

theorem signVal_mul (g₁ g₂ : QuadGroup) :
    signVal (g₁ * g₂) = signVal g₁ * signVal g₂ := by
  decide +revert

theorem signVal_sq (g : QuadGroup) : signVal g ^ 2 = 1 := by
  decide +revert

/-- The nontrivial generator of `QuadGroup = Multiplicative (ZMod 2)`. -/
def conjGen : QuadGroup := Multiplicative.ofAdd (1 : ZMod 2)

theorem conjGen_ne_one : conjGen ≠ 1 := by decide

theorem signVal_conjGen : signVal conjGen = -1 := by decide

theorem quadGroup_eq_one_or_conjGen (g : QuadGroup) : g = 1 ∨ g = conjGen := by
  decide +revert

variable {R : Type*} [CommRing R] (u : Rˣ)

/-- The polynomial `X^2 - C (u : R)` is monic over any commutative ring `R`. -/
theorem quadPoly_monic : (X ^ 2 - C (u : R) : R[X]).Monic := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow 2)
    calc
      (C (u : R) : R[X]).degree ≤ 0 := Polynomial.degree_C_le
      _ < (2 : WithBot ℕ) := by decide
      _ = (X ^ 2 : R[X]).degree := by rw [Polynomial.degree_X_pow]; rfl

theorem quadPoly_natDegree [Nontrivial R] : (X ^ 2 - C (u : R) : R[X]).natDegree = 2 := by
  have hlt : (C (u : R) : R[X]).natDegree < (X ^ 2 : R[X]).natDegree := by
    rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]
    omega
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- The distinguished square root `θ = AdjoinRoot.root (X^2 - C u)` in `QuadExt R u`. -/
def root : QuadExt R u :=
  AdjoinRoot.root (X ^ 2 - C (u : R))

theorem root_sq : root u ^ 2 = algebraMap R (QuadExt R u) (u : R) := by
  have h : Polynomial.aeval (root u) (X ^ 2 - C (u : R)) = 0 :=
    (AdjoinRoot.aeval_eq (X ^ 2 - C (u : R))).trans (AdjoinRoot.mk_self)
  simp only [map_sub, map_pow, aeval_X, aeval_C] at h
  exact sub_eq_zero.mp h

/-- The `R`-algebra endomorphism of `QuadExt R u` sending `θ ↦ (signVal g) • θ`. -/
def signAlgHom (g : QuadGroup) : QuadExt R u →ₐ[R] QuadExt R u :=
  AdjoinRoot.liftAlgHom (X ^ 2 - C (u : R)) (Algebra.ofId R (QuadExt R u))
    (signVal g • root u) <| by
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hsq : (signVal g • root u) ^ 2 = root u ^ 2 := by
      rcases quadGroup_eq_one_or_conjGen g with rfl | rfl
      · simp [signVal_one]
      · simp [signVal_conjGen]
    rw [hsq, root_sq]
    exact sub_self _

@[simp]
theorem signAlgHom_root (g : QuadGroup) :
    signAlgHom u g (root u) = signVal g • root u :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem signAlgHom_one : signAlgHom u 1 = AlgHom.id R (QuadExt R u) := by
  apply AdjoinRoot.algHom_ext
  change signAlgHom u 1 (root u) = root u
  rw [signAlgHom_root, signVal_one, one_zsmul]

theorem signAlgHom_mul (g₁ g₂ : QuadGroup) :
    signAlgHom u (g₁ * g₂) = (signAlgHom u g₁).comp (signAlgHom u g₂) := by
  apply AdjoinRoot.algHom_ext
  change signAlgHom u (g₁ * g₂) (root u) = signAlgHom u g₁ (signAlgHom u g₂ (root u))
  rw [signAlgHom_root, signAlgHom_root, map_zsmul, signAlgHom_root, signVal_mul]
  rcases quadGroup_eq_one_or_conjGen g₁ with rfl | rfl <;>
    rcases quadGroup_eq_one_or_conjGen g₂ with rfl | rfl <;>
    simp [signVal_one, signVal_conjGen]

/-- The `QuadGroup`-action on `QuadExt R u` by `R`-algebra automorphisms sending `θ ↦ ±θ`. -/
instance mulSemiringAction : MulSemiringAction QuadGroup (QuadExt R u) where
  smul g s := signAlgHom u g s
  one_smul s := by
    change signAlgHom u 1 s = s
    rw [signAlgHom_one]; rfl
  mul_smul g₁ g₂ s := by
    change signAlgHom u (g₁ * g₂) s = signAlgHom u g₁ (signAlgHom u g₂ s)
    rw [signAlgHom_mul]; rfl
  smul_zero g := map_zero (signAlgHom u g)
  smul_add g s₁ s₂ := map_add (signAlgHom u g) s₁ s₂
  smul_one g := map_one (signAlgHom u g)
  smul_mul g s₁ s₂ := map_mul (signAlgHom u g) s₁ s₂

instance smulCommClass : SMulCommClass QuadGroup R (QuadExt R u) where
  smul_comm g r s := map_smul (signAlgHom u g) r s

instance smulCommClass_symm : SMulCommClass R QuadGroup (QuadExt R u) :=
  SMulCommClass.symm QuadGroup R (QuadExt R u)

@[simp]
theorem smul_root (g : QuadGroup) : g • root u = signVal g • root u :=
  signAlgHom_root u g

/-- Explicit `R`-basis `{1, θ}` of `QuadExt R u` over any nontrivial commutative ring `R`. -/
def quadBasis [Nontrivial R] : Module.Basis (Fin 2) R (QuadExt R u) :=
  (AdjoinRoot.powerBasis' (quadPoly_monic u)).basis.reindex
    (finCongr (quadPoly_natDegree u))

theorem quadBasis_zero [Nontrivial R] : quadBasis u 0 = 1 := by
  simp only [quadBasis, Module.Basis.coe_reindex, Function.comp_apply,
    PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  exact pow_zero _

theorem quadBasis_one [Nontrivial R] : quadBasis u 1 = root u := by
  simp only [quadBasis, Module.Basis.coe_reindex, Function.comp_apply,
    PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, root]
  exact pow_one _

theorem eq_add_mul_root [Nontrivial R] (s : QuadExt R u) :
    ∃ a b : R, s = algebraMap R (QuadExt R u) a + algebraMap R (QuadExt R u) b * root u := by
  let c := (quadBasis u).repr s
  refine ⟨c 0, c 1, ?_⟩
  have hsum := ((quadBasis u).sum_repr s).symm
  rw [Fin.sum_univ_two, quadBasis_zero, quadBasis_one] at hsum
  simpa [c, Algebra.smul_def] using hsum

theorem coeff_eq_zero_of_add_mul_root_eq_zero [Nontrivial R] {a b : R}
    (h : algebraMap R (QuadExt R u) a + algebraMap R (QuadExt R u) b * root u = 0) :
    a = 0 ∧ b = 0 := by
  have hlin : a • quadBasis u 0 + b • quadBasis u 1 = 0 := by
    simpa [quadBasis_zero, quadBasis_one, Algebra.smul_def] using h
  have hrepr := congrArg (quadBasis u).repr hlin
  simp only [map_add, map_smul, map_zero, Module.Basis.repr_self] at hrepr
  constructor
  · have h0 := congrArg (fun f : Fin 2 →₀ R => f 0) hrepr
    simpa using h0
  · have h1 := congrArg (fun f : Fin 2 →₀ R => f 1) hrepr
    simpa using h1

/-- Explicit CHR Galois coordinates for `QuadExt R u` when `IsUnit (2 : R)`:
`x₀ = 1/2, y₀ = 1`, `x₁ = (2u)⁻¹ θ, y₁ = θ`. -/
def quadGaloisCoords (h2 : IsUnit (2 : R)) : GaloisCoords QuadGroup (QuadExt R u) where
  n := 2
  x := ![algebraMap R (QuadExt R u) ((h2.unit⁻¹ : Rˣ) : R),
         algebraMap R (QuadExt R u) (((h2.unit⁻¹ * u⁻¹ : Rˣ) : R)) * root u]
  y := ![1, root u]
  sum_mul_smul g := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_one, smul_root]
    have h2inv : algebraMap R (QuadExt R u) ((h2.unit⁻¹ : Rˣ) : R) * 2 = 1 := by
      have : ((h2.unit⁻¹ : Rˣ) : R) * 2 = 1 := by
        simp
      rw [← map_ofNat (algebraMap R (QuadExt R u)) 2, ← map_mul, this, map_one]
    have huinv : algebraMap R (QuadExt R u) (((h2.unit⁻¹ * u⁻¹ : Rˣ) : R)) *
        (root u * root u) = algebraMap R (QuadExt R u) ((h2.unit⁻¹ : Rˣ) : R) := by
      rw [← sq, root_sq, ← map_mul]
      congr 1
      simp [Units.val_mul, mul_assoc]
    rcases quadGroup_eq_one_or_conjGen g with rfl | rfl
    · simp only [signVal_one, one_zsmul, ↓reduceIte, mul_one, mul_assoc]
      rw [huinv, ← mul_two]
      exact h2inv
    · simp only [signVal_conjGen, neg_smul, one_zsmul, mul_neg, mul_one,
        conjGen_ne_one, ↓reduceIte, mul_assoc]
      rw [huinv, add_neg_cancel]

/-- For ANY commutative ring `R` with `IsUnit (2 : R)` and any unit `u : Rˣ`,
the quadratic extension `QuadExt R u = R[X] ⧸ (X^2 - u)` with `Multiplicative (ZMod 2)`
acting by `X ↦ ±X` is a CHR Galois ring extension of `R`. -/
theorem isGaloisRingExt_quadRoot (h2 : IsUnit (2 : R)) :
    IsGaloisRingExt QuadGroup R (QuadExt R u) := by
  rw [isGaloisRingExt_iff_exists_coords]
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton (QuadExt R u) := by
      refine subsingleton_of_zero_eq_one ?_
      rw [← map_zero (algebraMap R (QuadExt R u)), ← map_one (algebraMap R (QuadExt R u))]
      congr 1
      exact Subsingleton.elim _ _
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,
           fun _ _ => ⟨0, Subsingleton.elim _ _⟩,
           ⟨quadGaloisCoords u h2⟩⟩
  · refine ⟨?_, ?_, ⟨quadGaloisCoords u h2⟩⟩
    · intro r₁ r₂ h
      have hsub : algebraMap R (QuadExt R u) (r₁ - r₂) +
          algebraMap R (QuadExt R u) 0 * root u = 0 := by
        rw [map_sub, map_zero, zero_mul, add_zero, sub_eq_zero]
        exact h
      exact sub_eq_zero.mp (coeff_eq_zero_of_add_mul_root_eq_zero u hsub).left
    · intro s hs
      obtain ⟨a, b, rfl⟩ := eq_add_mul_root u s
      have hneg := hs conjGen
      simp only [smul_add, smul_mul', smul_algebraMap, smul_root, signVal_conjGen,
        neg_smul, one_zsmul, mul_neg] at hneg
      have h2b : algebraMap R (QuadExt R u) 0 +
          algebraMap R (QuadExt R u) (2 * b) * root u = 0 := by
        have hdiff : (algebraMap R (QuadExt R u) a + algebraMap R (QuadExt R u) b * root u) -
            (algebraMap R (QuadExt R u) a + -(algebraMap R (QuadExt R u) b * root u)) = 0 :=
          sub_eq_zero.mpr hneg.symm
        rw [map_zero, zero_add, map_mul, map_ofNat]
        have : (2 : QuadExt R u) * algebraMap R (QuadExt R u) b * root u =
            (algebraMap R (QuadExt R u) a + algebraMap R (QuadExt R u) b * root u) -
            (algebraMap R (QuadExt R u) a + -(algebraMap R (QuadExt R u) b * root u)) := by ring
        rw [this, hdiff]
      have hb0 : 2 * b = 0 := (coeff_eq_zero_of_add_mul_root_eq_zero u h2b).right
      have hb : b = 0 := h2.mul_right_eq_zero.mp hb0
      exact ⟨a, by simp [hb]⟩

end QuadExt

end Examples

/-! ### Section 4: Galois trace, projectivity, finiteness, and trace surjectivity -/

section TraceAndProjectivity

variable (G R S : Type*) [Group G] [Fintype G]
  [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]

/-- The Galois trace `s ↦ ∑ g : G, g • s` as an `R`-linear endomorphism of `S`. -/
def galoisTrace : S →ₗ[R] S where
  toFun s := ∑ g : G, g • s
  map_add' s₁ s₂ := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' r s := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => smul_comm g r s

@[simp]
theorem galoisTrace_apply (s : S) : galoisTrace G R S s = ∑ g : G, g • s :=
  rfl

/-- The Galois trace of any element of `S` is `G`-invariant. -/
theorem galoisTrace_smul (g : G) (s : S) :
    g • galoisTrace G R S s = galoisTrace G R S s := by
  simp only [galoisTrace_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  simp [mul_smul]

variable [DecidableEq G]

/-- The Galois trace `galoisTraceR : S →ₗ[R] R` landing in the base ring `R`,
uniquely characterized by `algebraMap R S (galoisTraceR s) = ∑ g : G, g • s`. -/
def galoisTraceR [IsGaloisRingExt G R S] : S →ₗ[R] R :=
  let toFixed : S →ₗ[R] fixedSubalgebra G R S :=
    { toFun := fun s => ⟨galoisTrace G R S s, fun g => galoisTrace_smul G R S g s⟩
      map_add' := fun s₁ s₂ => Subtype.ext (map_add (galoisTrace G R S) s₁ s₂)
      map_smul' := fun r s => Subtype.ext (map_smul (galoisTrace G R S) r s) }
  ((fixedSubalgebraEquiv G R S).symm.toLinearMap).comp toFixed

@[simp]
theorem algebraMap_galoisTraceR [IsGaloisRingExt G R S] (s : S) :
    algebraMap R S (galoisTraceR G R S s) = ∑ g : G, g • s :=
  congrArg Subtype.val ((fixedSubalgebraEquiv G R S).apply_symm_apply
    ⟨galoisTrace G R S s, fun g => galoisTrace_smul G R S g s⟩)

theorem galoisTraceR_smul_G [IsGaloisRingExt G R S] (g : G) (s : S) :
    galoisTraceR G R S (g • s) = galoisTraceR G R S s := by
  apply IsGaloisRingExt.algebraMap_injective (G := G) (S := S)
  simp only [algebraMap_galoisTraceR]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
  simp [mul_smul]

/-- Explicit finite dual basis identity for `S` over `R` from any CHR Galois coordinates `c`:
`∑ i, galoisTraceR (s * x i) • y i = s`. -/
theorem galoisTraceR_dual_basis [IsGaloisRingExt G R S] (c : GaloisCoords G S) (s : S) :
    ∑ i : Fin c.n, (galoisTraceR G R S (s * c.x i)) • c.y i = s := by
  calc
    ∑ i : Fin c.n, (galoisTraceR G R S (s * c.x i)) • c.y i
        = ∑ i : Fin c.n, (∑ g : G, g • (s * c.x i)) * c.y i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Algebra.smul_def, algebraMap_galoisTraceR]
    _ = ∑ i : Fin c.n, ∑ g : G, (g • s) * ((g • c.x i) * c.y i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [smul_mul', mul_assoc]
    _ = ∑ g : G, (g • s) * ∑ i : Fin c.n, (g • c.x i) * c.y i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ g : G, (g • s) * (if g = 1 then 1 else 0) := by
          refine Finset.sum_congr rfl fun g _ => by rw [c.sum_smul_mul]
    _ = s := by simp

/-- Every CHR Galois ring extension `S` is finitely generated as an `R`-module. -/
theorem galois_finite [IsGaloisRingExt G R S] : Module.Finite R S := by
  obtain ⟨c⟩ := GaloisCoords.ofIsGaloisRingExt G R S
  let ψ : (Fin c.n → R) →ₗ[R] S :=
    { toFun := fun v => ∑ i : Fin c.n, v i • c.y i
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => mul_smul r (v i) (c.y i) }
  refine Module.Finite.of_surjective ψ fun s => ?_
  exact ⟨fun i => galoisTraceR G R S (s * c.x i), galoisTraceR_dual_basis G R S c s⟩

/-- Every CHR Galois ring extension `S` is a projective `R`-module (direct summand of `R^n`). -/
theorem galois_projective [IsGaloisRingExt G R S] : Module.Projective R S := by
  obtain ⟨c⟩ := GaloisCoords.ofIsGaloisRingExt G R S
  let φ : S →ₗ[R] (Fin c.n → R) :=
    LinearMap.pi fun i => (galoisTraceR G R S).comp (LinearMap.mulRight R (c.x i))
  let ψ : (Fin c.n → R) →ₗ[R] S :=
    { toFun := fun v => ∑ i : Fin c.n, v i • c.y i
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => mul_smul r (v i) (c.y i) }
  refine Module.Projective.of_split φ ψ ?_
  ext s
  exact galoisTraceR_dual_basis G R S c s

/-- **Chase–Harrison–Rosenberg trace surjectivity**: for any CHR Galois ring extension `S / R`
over an arbitrary commutative ring `R`, there exists `t : S` with `galoisTraceR G R S t = 1`. -/
theorem exists_galoisTrace_eq_one [IsGaloisRingExt G R S] :
    ∃ t : S, galoisTraceR G R S t = 1 := by
  let I : Ideal R := LinearMap.range (galoisTraceR G R S)
  suffices hI : I = ⊤ by
    have h1 : (1 : R) ∈ I := by rw [hI]; trivial
    exact h1
  by_contra hne
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
  obtain ⟨c⟩ := GaloisCoords.ofIsGaloisRingExt G R S
  have : Module.Finite R S := galois_finite G R S
  have hle : (⊤ : Submodule R S) ≤ m • (⊤ : Submodule R S) := by
    intro s _
    rw [← galoisTraceR_dual_basis G R S c s]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hmem : galoisTraceR G R S (s * c.x i) ∈ m := hIm ⟨s * c.x i, rfl⟩
    exact Submodule.smul_mem_smul hmem Submodule.mem_top
  obtain ⟨r, hr, hkill⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m (⊤ : Submodule R S)
      Module.Finite.fg_top hle
  have hr0 : r = 0 := by
    apply IsGaloisRingExt.algebraMap_injective (G := G) (S := S)
    rw [Algebra.algebraMap_eq_smul_one, map_zero]
    exact hkill 1 Submodule.mem_top
  rw [hr0, zero_sub] at hr
  have h1m : (1 : R) ∈ m := by simpa using m.neg_mem hr
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m h1m isUnit_one)

/-- The Galois trace `galoisTraceR G R S : S →ₗ[R] R` is surjective. -/
theorem galois_trace_surjective [IsGaloisRingExt G R S] :
    Function.Surjective (galoisTraceR G R S) := by
  obtain ⟨t, ht⟩ := exists_galoisTrace_eq_one G R S
  intro r
  exact ⟨r • t, by rw [map_smul, ht, smul_eq_mul, mul_one]⟩

/-- Combined statement: a CHR Galois ring extension is finite projective over `R`
with surjective Galois trace. -/
theorem galois_projective_and_trace_surjective [IsGaloisRingExt G R S] :
    Module.Projective R S ∧ Module.Finite R S ∧ Function.Surjective (galoisTraceR G R S) :=
  ⟨galois_projective G R S, galois_finite G R S, galois_trace_surjective G R S⟩

/-- A chosen trace-one element `t ∈ S` with `galoisTraceR G R S t = 1`. -/
def traceOneElem [IsGaloisRingExt G R S] : S :=
  (exists_galoisTrace_eq_one G R S).choose

@[simp]
theorem galoisTraceR_traceOneElem [IsGaloisRingExt G R S] :
    galoisTraceR G R S (traceOneElem G R S) = 1 :=
  (exists_galoisTrace_eq_one G R S).choose_spec

@[simp]
theorem sum_smul_traceOneElem [IsGaloisRingExt G R S] :
    ∑ g : G, g • traceOneElem G R S = 1 := by
  rw [← algebraMap_galoisTraceR G R S, galoisTraceR_traceOneElem, map_one]

/-- An `R`-linear retraction `S →ₗ[R] R` of `algebraMap R S`, given by `s ↦ tr(t * s)`. -/
def galoisRetract [IsGaloisRingExt G R S] : S →ₗ[R] R :=
  (galoisTraceR G R S).comp (LinearMap.mulLeft R (traceOneElem G R S))

theorem galoisRetract_apply [IsGaloisRingExt G R S] (s : S) :
    galoisRetract G R S s = galoisTraceR G R S (traceOneElem G R S * s) :=
  rfl

@[simp]
theorem galoisRetract_one [IsGaloisRingExt G R S] :
    galoisRetract G R S 1 = 1 := by
  simp [galoisRetract_apply]

@[simp]
theorem galoisRetract_algebraMap [IsGaloisRingExt G R S] (r : R) :
    galoisRetract G R S (algebraMap R S r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, galoisRetract_one, smul_eq_mul, mul_one]

end TraceAndProjectivity

/-! ### Section 5: Semilinear `G`-modules, invariants, descent & ascent equivalences -/

section SemilinearDescent

/-- A semilinear `G`-module over `S`: an `S`-module `M` carrying a distributive `G`-action
compatible with the `G`-action on `S`, i.e. `g • (s • m) = (g • s) • (g • m)`. -/
class SemilinearGModule (G S M : Type*) [Group G] [CommRing S] [MulSemiringAction G S]
    [AddCommGroup M] [Module S M] [DistribMulAction G M] : Prop where
  smul_smul_eq : ∀ (g : G) (s : S) (m : M), g • (s • m) = (g • s) • (g • m)

export SemilinearGModule (smul_smul_eq)

section BasicSemilinear

variable {G R S M : Type*} [Group G] [CommRing R] [CommRing S] [Algebra R S]
  [MulSemiringAction G S] [SMulCommClass G R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [DistribMulAction G M] [SemilinearGModule G S M]

/-- The `G`-action on any semilinear `G`-module commutes with the base `R`-action. -/
theorem SemilinearGModule.smul_comm_base (S : Type*) [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass G R S]
    [Module S M] [IsScalarTower R S M] [SemilinearGModule G S M]
    (g : G) (r : R) (m : M) :
    g • (r • m) = r • (g • m) := by
  rw [← algebraMap_smul S r m, smul_smul_eq, smul_algebraMap G R S g r, algebraMap_smul]

/-- `S` itself is a semilinear `G`-module over `S`. -/
instance semilinearGModule_self : SemilinearGModule G S S where
  smul_smul_eq g s₁ s₂ := smul_mul' g s₁ s₂

/-- For any `R`-module `N`, `S ⊗[R] N` with Mathlib's `TensorProduct.leftDistribMulAction`
(`g • (s ⊗ₜ n) = (g • s) ⊗ₜ n`) is a semilinear `G`-module over `S`. -/
instance semilinearGModule_baseChange [SMulCommClass R G S]
    {N : Type*} [AddCommGroup N] [Module R N] :
    SemilinearGModule G S (S ⊗[R] N) where
  smul_smul_eq g a u := by
    induction u with
    | tmul s n =>
      change g • ((a * s) ⊗ₜ[R] n) = (g • a) • ((g • s) ⊗ₜ[R] n)
      simp [TensorProduct.smul_tmul', smul_mul']
    | add u₁ u₂ ih₁ ih₂ =>
      rw [smul_add, smul_add, ih₁, ih₂, smul_add, smul_add]

end BasicSemilinear

section InvariantsAndEquivs

variable (G R S : Type*) [Group G]
  [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]

/-- The `R`-submodule `M^G` of `G`-invariant elements of a semilinear `G`-module `M`. -/
def invariants (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] : Submodule R M where
  carrier := { m : M | ∀ g : G, g • m = m }
  add_mem' {m₁ m₂} h₁ h₂ g := by rw [smul_add, h₁ g, h₂ g]
  zero_mem' g := smul_zero g
  smul_mem' r {m} hm g := by rw [SemilinearGModule.smul_comm_base S, hm g]

@[simp]
theorem mem_invariants {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M] {m : M} :
    m ∈ invariants G R S M ↔ ∀ g : G, g • m = m :=
  Iff.rfl

/-- The `R`-linear trace map `M →ₗ[R] M^G`, sending `m ↦ ∑ g : G, g • m`. -/
def traceToInvariants [Fintype G] (M : Type*) [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M] :
    M →ₗ[R] invariants G R S M where
  toFun m := ⟨∑ g : G, g • m, fun h => by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    simp [mul_smul]⟩
  map_add' m₁ m₂ := Subtype.ext (by simp [smul_add, Finset.sum_add_distrib])
  map_smul' r m := Subtype.ext (by
    simp only [RingHom.id_apply, SetLike.val_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => SemilinearGModule.smul_comm_base S g r m)

@[simp]
theorem traceToInvariants_apply [Fintype G] {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M] (m : M) :
    (traceToInvariants G R S M m : M) = ∑ g : G, g • m :=
  rfl

/-- The `R`-linear retraction `M →ₗ[R] M^G`, sending `m ↦ ∑ g, g • (t • m)` where `tr(t) = 1`.
This splits the inclusion `M^G ↪ M`, showing `M^G` is always an `R`-direct summand of `M`. -/
def invariantsRetract [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (M : Type*)
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    M →ₗ[R] invariants G R S M :=
  (traceToInvariants G R S M).comp
    ((LinearMap.lsmul S M (traceOneElem G R S)).restrictScalars R)

@[simp]
theorem invariantsRetract_apply [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] {M : Type*}
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [DistribMulAction G M]
    [SemilinearGModule G S M] (m : M) :
    (invariantsRetract G R S M m : M) = ∑ g : G, g • (traceOneElem G R S • m) :=
  rfl

/-- `invariantsRetract` is a left inverse to `(invariants G R S M).subtype`. -/
theorem invariantsRetract_comp_subtype [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    (invariantsRetract G R S M).comp (invariants G R S M).subtype = LinearMap.id := by
  ext ⟨m, hm⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply,
    invariantsRetract_apply]
  calc
    ∑ g : G, g • (traceOneElem G R S • m)
        = ∑ g : G, (g • traceOneElem G R S) • m := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [smul_smul_eq, hm g]
    _ = (∑ g : G, g • traceOneElem G R S) • m := Finset.sum_smul.symm
    _ = m := by rw [sum_smul_traceOneElem, one_smul]

/-- The canonical `S`-linear descent map `S ⊗[R] M^G →ₗ[S] M`, sending `s ⊗ₜ m ↦ s • m`. -/
def descentMap (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    S ⊗[R] invariants G R S M →ₗ[S] M :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun s =>
        { toFun := fun m => s • (m : M)
          map_add' := fun m₁ m₂ => smul_add s (m₁ : M) (m₂ : M)
          map_smul' := fun r m => by
            simp only [SetLike.val_smul, RingHom.id_apply]
            rw [← algebraMap_smul S r (m : M), smul_comm, algebraMap_smul] }
      map_add' := fun s₁ s₂ => by ext m; exact add_smul s₁ s₂ (m : M)
      map_smul' := fun a s => by ext m; exact mul_smul a s (m : M) }

@[simp]
theorem descentMap_tmul {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M]
    (s : S) (m : invariants G R S M) :
    descentMap G R S M (s ⊗ₜ[R] m) = s • (m : M) :=
  rfl

/-- The descent map `S ⊗[R] M^G →ₗ[S] M` is `G`-equivariant. -/
theorem descentMap_smul_G [SMulCommClass R G S] {M : Type*} [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M]
    (g : G) (u : S ⊗[R] invariants G R S M) :
    descentMap G R S M (g • u) = g • descentMap G R S M u := by
  induction u with
  | tmul s m =>
    rw [TensorProduct.smul_tmul', descentMap_tmul, descentMap_tmul, smul_smul_eq, m.property g]
  | add u₁ u₂ ih₁ ih₂ =>
    rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]

/-- **Galois Descent Equivalence for Modules**: for every semilinear `G`-module `M` over a
CHR Galois ring extension `S / R` (with no finiteness assumption on `M`), the canonical map
`S ⊗[R] M^G →ₗ[S] M` is an `S`-linear isomorphism. -/
def galoisDescentEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (M : Type*)
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    S ⊗[R] invariants G R S M ≃ₗ[S] M := by
  let c : GaloisCoords G S := (GaloisCoords.ofIsGaloisRingExt G R S).some
  let invFun : M → S ⊗[R] invariants G R S M :=
    fun m => ∑ i : Fin c.n, c.x i ⊗ₜ[R] traceToInvariants G R S M (c.y i • m)
  refine LinearEquiv.ofBijective (descentMap G R S M) ⟨?_, ?_⟩
  · have hinv_add : ∀ m₁ m₂ : M, invFun (m₁ + m₂) = invFun m₁ + invFun m₂ := by
      intro m₁ m₂
      simp [invFun, smul_add, map_add, tmul_add, Finset.sum_add_distrib]
    have hleft : ∀ u : S ⊗[R] invariants G R S M, invFun (descentMap G R S M u) = u := by
      intro u
      induction u with
      | add u₁ u₂ ih₁ ih₂ => rw [map_add, hinv_add, ih₁, ih₂]
      | tmul s m =>
        simp only [descentMap_tmul, invFun]
        have hterm : ∀ i : Fin c.n,
            traceToInvariants G R S M (c.y i • (s • (m : M))) =
            galoisTraceR G R S (c.y i * s) • m := by
          intro i
          ext
          simp only [traceToInvariants_apply, SetLike.val_smul]
          calc
            ∑ g : G, g • (c.y i • (s • (m : M)))
                = ∑ g : G, (g • (c.y i * s)) • (m : M) := by
                  refine Finset.sum_congr rfl fun g _ => ?_
                  rw [← mul_smul, smul_smul_eq, m.property g]
            _ = (∑ g : G, g • (c.y i * s)) • (m : M) := Finset.sum_smul.symm
            _ = galoisTraceR G R S (c.y i * s) • (m : M) := by
                  rw [← algebraMap_galoisTraceR G R S, algebraMap_smul]
        simp_rw [hterm, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
        congr 1
        calc
          ∑ i : Fin c.n, galoisTraceR G R S (c.y i * s) • c.x i
              = ∑ i : Fin c.n, (∑ g : G, g • (c.y i * s)) * c.x i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Algebra.smul_def, algebraMap_galoisTraceR]
          _ = ∑ i : Fin c.n, ∑ g : G, (g • s) * (c.x i * (g • c.y i)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun g _ => ?_
                rw [smul_mul']
                ring
          _ = ∑ g : G, (g • s) * ∑ i : Fin c.n, c.x i * (g • c.y i) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum _ _ _).symm
          _ = ∑ g : G, (g • s) * (if g = 1 then 1 else 0) := by
                refine Finset.sum_congr rfl fun g _ => by rw [c.sum_mul_smul]
          _ = s := by simp
    intro u₁ u₂ h
    rw [← hleft u₁, ← hleft u₂, h]
  · intro m
    refine ⟨invFun m, ?_⟩
    simp only [invFun, map_sum, descentMap_tmul, traceToInvariants_apply]
    calc
      ∑ i : Fin c.n, c.x i • ∑ g : G, g • (c.y i • m)
          = ∑ i : Fin c.n, ∑ g : G, (c.x i * (g • c.y i)) • (g • m) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [smul_smul_eq, smul_smul]
      _ = ∑ g : G, (∑ i : Fin c.n, c.x i * (g • c.y i)) • (g • m) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => Finset.sum_smul.symm
      _ = ∑ g : G, (if g = 1 then (1 : S) else 0) • (g • m) := by
            refine Finset.sum_congr rfl fun g _ => congrArg (· • (g • m)) (c.sum_mul_smul g)
      _ = m := by
            simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]

@[simp]
theorem galoisDescentEquiv_tmul [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] {M : Type*}
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] [DistribMulAction G M]
    [SemilinearGModule G S M] (s : S) (m : invariants G R S M) :
    galoisDescentEquiv G R S M (s ⊗ₜ[R] m) = s • (m : M) :=
  rfl

@[simp]
theorem galoisDescentEquiv_symm_mem_invariants [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    {M : Type*} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] (m : invariants G R S M) :
    (galoisDescentEquiv G R S M).symm (m : M) = (1 : S) ⊗ₜ[R] m := by
  apply (galoisDescentEquiv G R S M).injective
  simp

theorem galoisDescentEquiv_smul_G [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    [SMulCommClass R G S] {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M]
    (g : G) (u : S ⊗[R] invariants G R S M) :
    galoisDescentEquiv G R S M (g • u) = g • galoisDescentEquiv G R S M u :=
  descentMap_smul_G G R S g u

theorem galoisDescentEquiv_symm_smul_G [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    [SMulCommClass R G S] {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M]
    (g : G) (m : M) :
    (galoisDescentEquiv G R S M).symm (g • m) = g • (galoisDescentEquiv G R S M).symm m := by
  apply (galoisDescentEquiv G R S M).injective
  rw [LinearEquiv.apply_symm_apply, galoisDescentEquiv_smul_G, LinearEquiv.apply_symm_apply]

/-- The canonical `R`-linear ascent map `N →ₗ[R] (S ⊗[R] N)^G`, sending `n ↦ 1 ⊗ₜ n`. -/
def ascentMap [SMulCommClass R G S] (N : Type*) [AddCommGroup N] [Module R N] :
    N →ₗ[R] invariants G R S (S ⊗[R] N) where
  toFun n := ⟨(1 : S) ⊗ₜ[R] n, fun g => by rw [TensorProduct.smul_tmul', smul_one]⟩
  map_add' n₁ n₂ := Subtype.ext (tmul_add 1 n₁ n₂)
  map_smul' r n := Subtype.ext (by
    simp only [RingHom.id_apply, SetLike.val_smul, TensorProduct.tmul_smul])

@[simp]
theorem ascentMap_apply [SMulCommClass R G S] {N : Type*} [AddCommGroup N] [Module R N] (n : N) :
    (ascentMap G R S N n : S ⊗[R] N) = (1 : S) ⊗ₜ[R] n :=
  rfl

/-- The `R`-linear retraction `S ⊗[R] N →ₗ[R] N` induced by `galoisRetract : S →ₗ[R] R`,
sending `s ⊗ₜ n ↦ (galoisRetract s) • n`. -/
def baseChangeRetract [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (N : Type*)
    [AddCommGroup N] [Module R N] :
    S ⊗[R] N →ₗ[R] N :=
  TensorProduct.lift
    { toFun := fun s => (galoisRetract G R S s) • LinearMap.id
      map_add' := fun s₁ s₂ => by ext n; simp [map_add, add_smul]
      map_smul' := fun r s => by ext n; simp [map_smul, mul_smul] }

@[simp]
theorem baseChangeRetract_tmul [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] {N : Type*}
    [AddCommGroup N] [Module R N] (s : S) (n : N) :
    baseChangeRetract G R S N (s ⊗ₜ[R] n) = (galoisRetract G R S s) • n :=
  rfl

/-- Key identity: for every `u : S ⊗[R] N`, `∑ g, g • (t • u) = 1 ⊗ₜ (baseChangeRetract u)`. -/
theorem sum_smul_traceOneElem_baseChange [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    [SMulCommClass R G S] {N : Type*} [AddCommGroup N] [Module R N] (u : S ⊗[R] N) :
    ∑ g : G, g • (traceOneElem G R S • u) = (1 : S) ⊗ₜ[R] baseChangeRetract G R S N u := by
  induction u with
  | add u₁ u₂ ih₁ ih₂ =>
    simp only [smul_add, Finset.sum_add_distrib, map_add, tmul_add, ih₁, ih₂]
  | tmul s n =>
    simp only [baseChangeRetract_tmul, galoisRetract_apply]
    change ∑ g : G, g • ((traceOneElem G R S * s) ⊗ₜ[R] n) =
      (1 : S) ⊗ₜ[R] (galoisTraceR G R S (traceOneElem G R S * s) • n)
    calc
      ∑ g : G, g • ((traceOneElem G R S * s) ⊗ₜ[R] n)
          = ∑ g : G, (g • (traceOneElem G R S * s)) ⊗ₜ[R] n := by
            refine Finset.sum_congr rfl fun g _ => TensorProduct.smul_tmul' _ _ _
      _ = (∑ g : G, g • (traceOneElem G R S * s)) ⊗ₜ[R] n :=
            (TensorProduct.sum_tmul _ _ _).symm
      _ = (galoisTraceR G R S (traceOneElem G R S * s) • (1 : S)) ⊗ₜ[R] n := by
            rw [← algebraMap_galoisTraceR G R S, Algebra.algebraMap_eq_smul_one]
      _ = (1 : S) ⊗ₜ[R] (galoisTraceR G R S (traceOneElem G R S * s) • n) :=
            TensorProduct.smul_tmul _ _ _

/-- **Galois Ascent Equivalence**: for every `R`-module `N`, `N ≃ₗ[R] (S ⊗[R] N)^G` via
`n ↦ 1 ⊗ₜ n` with inverse `baseChangeRetract`. -/
def galoisAscentEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] [SMulCommClass R G S]
    (N : Type*) [AddCommGroup N] [Module R N] :
    N ≃ₗ[R] invariants G R S (S ⊗[R] N) :=
  LinearEquiv.ofLinearMap
    (ascentMap G R S N)
    ((baseChangeRetract G R S N).comp (invariants G R S (S ⊗[R] N)).subtype)
    (by
      ext ⟨u, hu⟩
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply, ascentMap_apply]
      rw [← sum_smul_traceOneElem_baseChange G R S u]
      calc
        ∑ g : G, g • (traceOneElem G R S • u)
            = ∑ g : G, (g • traceOneElem G R S) • u := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [smul_smul_eq, hu g]
        _ = (∑ g : G, g • traceOneElem G R S) • u := Finset.sum_smul.symm
        _ = u := by rw [sum_smul_traceOneElem, one_smul])
    (by
      ext n
      simp)

@[simp]
theorem galoisAscentEquiv_apply [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    [SMulCommClass R G S] {N : Type*} [AddCommGroup N] [Module R N] (n : N) :
    (galoisAscentEquiv G R S N n : S ⊗[R] N) = (1 : S) ⊗ₜ[R] n :=
  rfl

@[simp]
theorem galoisAscentEquiv_symm_apply [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    [SMulCommClass R G S] {N : Type*} [AddCommGroup N] [Module R N]
    (u : invariants G R S (S ⊗[R] N)) :
    (galoisAscentEquiv G R S N).symm u = baseChangeRetract G R S N (u : S ⊗[R] N) :=
  rfl

end InvariantsAndEquivs

end SemilinearDescent

/-! ### Section 6: Hom-bijection, endomorphism descent, and functorial equivalence -/

section HomAndEndDescent

variable (G R S : Type*) [Group G]
  [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]

/-- The `R`-submodule of `G`-equivariant `S`-linear maps `M₁ →ₗ[S] M₂`. -/
def semilinearHom (M₁ M₂ : Type*) [AddCommGroup M₁] [Module S M₁] [DistribMulAction G M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂] :
    Submodule R (M₁ →ₗ[S] M₂) where
  carrier := { f : M₁ →ₗ[S] M₂ | ∀ (g : G) (m : M₁), f (g • m) = g • f m }
  add_mem' {f₁ f₂} h₁ h₂ g m := by simp [h₁ g m, h₂ g m, smul_add]
  zero_mem' g m := by simp
  smul_mem' r {f} hf g m := by
    simp only [LinearMap.smul_apply]
    rw [hf g m, SemilinearGModule.smul_comm_base S]

@[simp]
theorem mem_semilinearHom {M₁ M₂ : Type*} [AddCommGroup M₁] [Module S M₁] [DistribMulAction G M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂] {f : M₁ →ₗ[S] M₂} :
    f ∈ semilinearHom G R S M₁ M₂ ↔ ∀ (g : G) (m : M₁), f (g • m) = g • f m :=
  Iff.rfl

/-- The `R`-subalgebra of `G`-equivariant `S`-linear endomorphisms of `M`. -/
def semilinearEnd (M : Type*) [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M] :
    Subalgebra R (Module.End S M) where
  carrier := { f : Module.End S M | ∀ (g : G) (m : M), f (g • m) = g • f m }
  mul_mem' {f₁ f₂} h₁ h₂ g m := by
    change f₁ (f₂ (g • m)) = g • f₁ (f₂ m)
    rw [h₂ g m, h₁ g (f₂ m)]
  one_mem' _ _ := rfl
  add_mem' {f₁ f₂} h₁ h₂ g m := by simp [h₁ g m, h₂ g m, smul_add]
  zero_mem' g m := by simp
  algebraMap_mem' r g m := by
    rw [Module.algebraMap_end_apply, Module.algebraMap_end_apply,
      SemilinearGModule.smul_comm_base S]

@[simp]
theorem mem_semilinearEnd {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M]
    {f : Module.End S M} :
    f ∈ semilinearEnd G R S M ↔ ∀ (g : G) (m : M), f (g • m) = g • f m :=
  Iff.rfl

/-- Functorial action of `invariants` on a `G`-equivariant `S`-linear map `f : M₁ →ₗ[S] M₂`. -/
def invariantsMap {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [Module S M₁]
    [IsScalarTower R S M₁] [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ (g : G) (m : M₁), f (g • m) = g • f m) :
    invariants G R S M₁ →ₗ[R] invariants G R S M₂ where
  toFun m := ⟨f (m : M₁), fun g => by rw [← hf g (m : M₁), m.property g]⟩
  map_add' m₁ m₂ := Subtype.ext (map_add f (m₁ : M₁) (m₂ : M₁))
  map_smul' r m := Subtype.ext (by
    simp only [SetLike.val_smul, RingHom.id_apply]
    rw [← algebraMap_smul S r (m : M₁), map_smul, algebraMap_smul])

@[simp]
theorem invariantsMap_apply {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [Module S M₁]
    [IsScalarTower R S M₁] [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ (g : G) (m : M₁), f (g • m) = g • f m) (m : invariants G R S M₁) :
    (invariantsMap G R S f hf m : M₂) = f (m : M₁) :=
  rfl

theorem invariantsMap_id {M : Type*} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower R S M] [DistribMulAction G M] [SemilinearGModule G S M] :
    invariantsMap G R S (LinearMap.id : M →ₗ[S] M) (fun _ _ => rfl) = LinearMap.id :=
  rfl

theorem invariantsMap_comp {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    [AddCommGroup M₃] [Module R M₃] [Module S M₃] [IsScalarTower R S M₃]
    [DistribMulAction G M₃] [SemilinearGModule G S M₃]
    (f : M₂ →ₗ[S] M₃) (hf : ∀ g m, f (g • m) = g • f m)
    (h : M₁ →ₗ[S] M₂) (hh : ∀ g m, h (g • m) = g • h m) :
    invariantsMap G R S (f.comp h) (fun g m => by simp [hh, hf]) =
      (invariantsMap G R S f hf).comp (invariantsMap G R S h hh) :=
  rfl

/-- Naturality of `descentMap` with respect to `G`-equivariant `S`-linear maps. -/
theorem descentMap_naturality {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ g m, f (g • m) = g • f m) :
    f.comp (descentMap G R S M₁) =
      (descentMap G R S M₂).comp ((invariantsMap G R S f hf).baseChange S) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s m
  simp

end HomAndEndDescent

/-- Base change of an `R`-linear map `φ : N₁ →ₗ[R] N₂` is `G`-equivariant. -/
theorem baseChange_smul_G (G R S : Type*) [Group G] [CommRing R] [CommRing S] [Algebra R S]
    [MulSemiringAction G S] [SMulCommClass R G S] {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (φ : N₁ →ₗ[R] N₂) (g : G) (u : S ⊗[R] N₁) :
    φ.baseChange S (g • u) = g • φ.baseChange S u := by
  induction u with
  | tmul s n => simp [TensorProduct.smul_tmul']
  | add u₁ u₂ ih₁ ih₂ => rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]

section HomEquivs

variable (G R S : Type*) [Group G]
  [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]

/-- Naturality of `ascentMap` with respect to `R`-linear maps. -/
theorem ascentMap_naturality [SMulCommClass R G S] {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (φ : N₁ →ₗ[R] N₂) :
    (invariantsMap G R S (φ.baseChange S) (baseChange_smul_G G R S φ)).comp
        (ascentMap G R S N₁) =
      (ascentMap G R S N₂).comp φ := by
  ext n
  simp

/-- **Hom-bijection for Galois Descent**: `G`-equivariant `S`-linear maps `M₁ →ₗ[S] M₂`
correspond bijectively (and `R`-linearly) to `R`-linear maps `M₁^G →ₗ[R] M₂^G`. -/
def invariantsHomEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂] :
    semilinearHom G R S M₁ M₂ ≃ₗ[R] (invariants G R S M₁ →ₗ[R] invariants G R S M₂) where
  toFun f := invariantsMap G R S f.val f.property
  map_add' _ _ := by ext m; rfl
  map_smul' _ _ := by ext m; rfl
  invFun φ :=
    ⟨(galoisDescentEquiv G R S M₂).toLinearMap.comp
      ((φ.baseChange S).comp (galoisDescentEquiv G R S M₁).symm.toLinearMap),
     fun g m => by
      have : SMulCommClass R G S := SMulCommClass.symm G R S
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [galoisDescentEquiv_symm_smul_G, baseChange_smul_G, galoisDescentEquiv_smul_G]⟩
  left_inv f := by
    ext m
    have hnat := descentMap_naturality G R S f.val f.property
    change descentMap G R S M₂
      ((invariantsMap G R S f.val f.property).baseChange S
        ((galoisDescentEquiv G R S M₁).symm m)) = f.val m
    rw [← LinearMap.comp_apply, ← hnat, LinearMap.comp_apply]
    exact congrArg f.val ((galoisDescentEquiv G R S M₁).apply_symm_apply m)
  right_inv φ := by
    ext m
    change (galoisDescentEquiv G R S M₂)
      ((φ.baseChange S) ((galoisDescentEquiv G R S M₁).symm (m : M₁))) = (φ m : M₂)
    simp

@[simp]
theorem invariantsHomEquiv_apply [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (f : semilinearHom G R S M₁ M₂) (m : invariants G R S M₁) :
    (invariantsHomEquiv G R S M₁ M₂ f m : M₂) = f.val (m : M₁) :=
  rfl

/-- **Base-change Hom-bijection**: `R`-linear maps `N₁ →ₗ[R] N₂` correspond bijectively
(and `R`-linearly) to `G`-equivariant `S`-linear maps `S ⊗[R] N₁ →ₗ[S] S ⊗[R] N₂`. -/
def baseChangeHomEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] [SMulCommClass R G S]
    (N₁ N₂ : Type*) [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂] :
    (N₁ →ₗ[R] N₂) ≃ₗ[R] semilinearHom G R S (S ⊗[R] N₁) (S ⊗[R] N₂) where
  toFun φ := ⟨φ.baseChange S, baseChange_smul_G G R S φ⟩
  map_add' φ₁ φ₂ := Subtype.ext (LinearMap.baseChange_add φ₁ φ₂)
  map_smul' r φ := Subtype.ext (LinearMap.baseChange_smul r φ)
  invFun f :=
    (galoisAscentEquiv G R S N₂).symm.toLinearMap.comp
      ((invariantsMap G R S f.val f.property).comp (galoisAscentEquiv G R S N₁).toLinearMap)
  left_inv φ := by
    ext n
    change baseChangeRetract G R S N₂ ((φ.baseChange S) ((1 : S) ⊗ₜ[R] n)) = φ n
    simp
  right_inv f := by
    apply (invariantsHomEquiv G R S (S ⊗[R] N₁) (S ⊗[R] N₂)).injective
    ext u
    have hu : (u : S ⊗[R] N₁) = (1 : S) ⊗ₜ[R] (galoisAscentEquiv G R S N₁).symm u := by
      have h := congrArg Subtype.val ((galoisAscentEquiv G R S N₁).apply_symm_apply u)
      exact h.symm
    change ((LinearMap.baseChange S _) (u : S ⊗[R] N₁)) = f.val (u : S ⊗[R] N₁)
    rw [hu, LinearMap.baseChange_tmul]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    have h2 := congrArg Subtype.val
      ((galoisAscentEquiv G R S N₂).apply_symm_apply (invariantsMap G R S f.val f.property u))
    rw [← hu]
    exact h2

/-- **Endomorphism Algebra Descent**: the `R`-algebra of `G`-equivariant `S`-endomorphisms of `M`
is isomorphic to `Module.End R (invariants G R S M)`. -/
def invariantsEndEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (M : Type*)
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    semilinearEnd G R S M ≃ₐ[R] Module.End R (invariants G R S M) :=
  AlgEquiv.ofLinearEquiv
    ({ toFun := fun f => invariantsMap G R S f.val f.property
       invFun := fun φ =>
         let g := (invariantsHomEquiv G R S M M).symm φ
         ⟨g.val, g.property⟩
       left_inv := fun f => Subtype.ext (congrArg Subtype.val
         ((invariantsHomEquiv G R S M M).left_inv ⟨f.val, f.property⟩))
       right_inv := fun φ => (invariantsHomEquiv G R S M M).right_inv φ
       map_add' := fun _ _ => by ext m; rfl
       map_smul' := fun _ _ => by ext m; rfl } :
      semilinearEnd G R S M ≃ₗ[R] Module.End R (invariants G R S M))
    (fun _ _ => by ext m; rfl)

@[simp]
theorem invariantsEndEquiv_apply [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] {M : Type*}
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M]
    (f : semilinearEnd G R S M) (m : invariants G R S M) :
    (invariantsEndEquiv G R S M f m : M) = f.val (m : M) :=
  rfl

end HomEquivs

/-! ### Section 7: Exactness, descent of projectivity/finiteness, and tensor product descent -/

section ExactnessAndProperties

variable (G R S : Type*) [Group G]
  [CommRing R] [CommRing S] [Algebra R S] [MulSemiringAction G S] [SMulCommClass G R S]

/-! #### Exactness of `M ↦ M^G` -/

/-- Taking `G`-invariants preserves injective `G`-equivariant `S`-linear maps. -/
theorem invariants_injective_of_injective {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ g m, f (g • m) = g • f m)
    (hinj : Function.Injective f) :
    Function.Injective (invariantsMap G R S f hf) := by
  intro m₁ m₂ h
  exact Subtype.ext (hinj (congrArg Subtype.val h))

/-- Taking `G`-invariants preserves surjective `G`-equivariant `S`-linear maps,
even when `|G|` is NOT invertible in `R`. -/
theorem invariants_surjective_of_surjective [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ g m, f (g • m) = g • f m)
    (hsurj : Function.Surjective f) :
    Function.Surjective (invariantsMap G R S f hf) := by
  intro y
  obtain ⟨x, hx⟩ := hsurj (y : M₂)
  refine ⟨invariantsRetract G R S M₁ x, Subtype.ext ?_⟩
  simp only [invariantsMap_apply, invariantsRetract_apply, map_sum]
  calc
    ∑ g : G, f (g • (traceOneElem G R S • x))
        = ∑ g : G, (g • traceOneElem G R S) • (y : M₂) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [hf, map_smul, hx, smul_smul_eq, y.property g]
    _ = (∑ g : G, g • traceOneElem G R S) • (y : M₂) := Finset.sum_smul.symm
    _ = (y : M₂) := by rw [sum_smul_traceOneElem, one_smul]

/-- **Exactness of Galois invariants**: `M ↦ M^G` preserves exactness of every sequence
`M₁ → M₂ → M₃` of `G`-equivariant `S`-linear maps (without requiring `|G|` to be a unit). -/
theorem invariants_exact [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    [AddCommGroup M₃] [Module R M₃] [Module S M₃] [IsScalarTower R S M₃]
    [DistribMulAction G M₃] [SemilinearGModule G S M₃]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ g m, f (g • m) = g • f m)
    (h : M₂ →ₗ[S] M₃) (hh : ∀ g m, h (g • m) = g • h m)
    (hex : Function.Exact f h) :
    Function.Exact (invariantsMap G R S f hf) (invariantsMap G R S h hh) := by
  intro y
  constructor
  · intro hy
    have hy0 : h (y : M₂) = 0 := congrArg Subtype.val hy
    obtain ⟨x, hx⟩ := (hex (y : M₂)).mp hy0
    refine ⟨invariantsRetract G R S M₁ x, Subtype.ext ?_⟩
    simp only [invariantsMap_apply, invariantsRetract_apply, map_sum]
    calc
      ∑ g : G, f (g • (traceOneElem G R S • x))
          = ∑ g : G, (g • traceOneElem G R S) • (y : M₂) := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [hf, map_smul, hx, smul_smul_eq, y.property g]
      _ = (∑ g : G, g • traceOneElem G R S) • (y : M₂) := Finset.sum_smul.symm
      _ = (y : M₂) := by rw [sum_smul_traceOneElem, one_smul]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((hex (f (x : M₁))).mpr ⟨(x : M₁), rfl⟩)

/-- Taking `G`-invariants preserves short exact sequences of semilinear `G`-modules. -/
theorem invariants_shortExact [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    [AddCommGroup M₃] [Module R M₃] [Module S M₃] [IsScalarTower R S M₃]
    [DistribMulAction G M₃] [SemilinearGModule G S M₃]
    (f : M₁ →ₗ[S] M₂) (hf : ∀ g m, f (g • m) = g • f m)
    (h : M₂ →ₗ[S] M₃) (hh : ∀ g m, h (g • m) = g • h m)
    (hinj : Function.Injective f) (hex : Function.Exact f h)
    (hsurj : Function.Surjective h) :
    Function.Injective (invariantsMap G R S f hf) ∧
      Function.Exact (invariantsMap G R S f hf) (invariantsMap G R S h hh) ∧
      Function.Surjective (invariantsMap G R S h hh) :=
  ⟨invariants_injective_of_injective G R S f hf hinj,
   invariants_exact G R S f hf h hh hex,
   invariants_surjective_of_surjective G R S h hh hsurj⟩

/-! #### Descent of projectivity and finiteness -/

/-- **Descent of Projectivity**: if a semilinear `G`-module `M` is projective over `S`,
then its `G`-invariants `M^G` form a projective `R`-module. -/
theorem invariants_projective_of_projective [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] [Module.Projective S M] :
    Module.Projective R (invariants G R S M) := by
  have : Module.Projective R S := galois_projective G R S
  have : Module.Projective R M := Module.Projective.trans R S M
  exact Module.Projective.of_split (invariants G R S M).subtype
    (invariantsRetract G R S M) (invariantsRetract_comp_subtype G R S M)

/-- **Descent of Finiteness**: if a semilinear `G`-module `M` is finitely generated over `S`,
then its `G`-invariants `M^G` form a finitely generated `R`-module. -/
theorem invariants_finite_of_finite [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] [Module.Finite S M] :
    Module.Finite R (invariants G R S M) := by
  have : Module.Finite R S := galois_finite G R S
  have : Module.Finite R M := Module.Finite.trans S M
  refine Module.Finite.of_surjective (invariantsRetract G R S M) fun m => ⟨m, ?_⟩
  exact congrArg (fun L => L m) (invariantsRetract_comp_subtype G R S M)

/-- `M` is a projective `S`-module if and only if `M^G` is a projective `R`-module. -/
theorem projective_iff_invariants_projective [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    Module.Projective S M ↔ Module.Projective R (invariants G R S M) := by
  constructor
  · intro _
    exact invariants_projective_of_projective G R S M
  · intro _
    exact Module.Projective.of_equiv (galoisDescentEquiv G R S M)

private theorem finite_baseChange_of_finite {N : Type*} [AddCommGroup N] [Module R N]
    [Module.Finite R N] : Module.Finite S (S ⊗[R] N) := by
  classical
  refine ⟨?_⟩
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := N)
  refine ⟨t.image (fun x => (1 : S) ⊗ₜ[R] x), Submodule.eq_top_iff'.mpr fun u => ?_⟩
  induction u with
  | add u₁ u₂ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | tmul a x =>
    have hx : x ∈ Submodule.span R (t : Set N) := by rw [ht]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      have hmem : (1 : S) ⊗ₜ[R] y ∈ Submodule.span S
          ((t.image (fun z => (1 : S) ⊗ₜ[R] z) : Finset (S ⊗[R] N)) : Set (S ⊗[R] N)) :=
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      exact Submodule.smul_mem _ a hmem
    | zero =>
      rw [tmul_zero]
      exact Submodule.zero_mem _
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [tmul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r y _ ih =>
      rw [TensorProduct.tmul_smul, ← algebraMap_smul S r]
      exact Submodule.smul_mem _ (algebraMap R S r) ih

/-- `M` is a finitely generated `S`-module if and only if `M^G` is a finitely generated
`R`-module. -/
theorem finite_iff_invariants_finite [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [DistribMulAction G M] [SemilinearGModule G S M] :
    Module.Finite S M ↔ Module.Finite R (invariants G R S M) := by
  constructor
  · intro _
    exact invariants_finite_of_finite G R S M
  · intro _
    have : Module.Finite S (S ⊗[R] invariants G R S M) := finite_baseChange_of_finite R S
    exact Module.Finite.equiv (galoisDescentEquiv G R S M)

/-! #### Descent of tensor products -/

/-- Wrapper of an `S`-module `P` with scalar multiplication twisted by `g : G`:
`s • ⟨p⟩ = ⟨(g • s) • p⟩`. Used to construct semilinear maps out of `M₁ ⊗[S] M₂`
via `TensorProduct.lift` without local instance diamonds. -/
structure TwistedTensor (G S P : Type*) (g : G) where
  /-- Underlying element of `P`. -/
  val : P

instance {G S P : Type*} {g : G} [AddCommGroup P] :
    AddCommGroup (TwistedTensor G S P g) where
  zero := ⟨0⟩
  add a b := ⟨a.val + b.val⟩
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩
  zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := congrArg TwistedTensor.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg TwistedTensor.mk (zero_add a.val)
  add_zero a := congrArg TwistedTensor.mk (add_zero a.val)
  nsmul_zero a := congrArg TwistedTensor.mk (zero_nsmul a.val)
  nsmul_succ n a := congrArg TwistedTensor.mk (succ_nsmul a.val n)
  neg_add_cancel a := congrArg TwistedTensor.mk (neg_add_cancel a.val)
  sub_eq_add_neg a b := congrArg TwistedTensor.mk (sub_eq_add_neg a.val b.val)
  zsmul_zero' a := congrArg TwistedTensor.mk (zero_zsmul a.val)
  zsmul_succ' n a := congrArg TwistedTensor.mk (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := congrArg TwistedTensor.mk (SubNegMonoid.zsmul_neg' n a.val)
  add_comm a b := congrArg TwistedTensor.mk (add_comm a.val b.val)

instance {G S P : Type*} {g : G} [Group G] [CommRing S] [MulSemiringAction G S]
    [AddCommGroup P] [Module S P] : Module S (TwistedTensor G S P g) where
  smul s a := ⟨(g • s) • a.val⟩
  one_smul a := congrArg TwistedTensor.mk (by rw [smul_one, one_smul])
  mul_smul s₁ s₂ a := congrArg TwistedTensor.mk (by
    change (g • (s₁ * s₂)) • a.val = (g • s₁) • ((g • s₂) • a.val)
    rw [smul_mul', mul_smul])
  smul_zero s := congrArg TwistedTensor.mk (smul_zero _)
  smul_add s a b := congrArg TwistedTensor.mk (smul_add _ a.val b.val)
  add_smul s₁ s₂ a := congrArg TwistedTensor.mk (by
    change (g • (s₁ + s₂)) • a.val = (g • s₁) • a.val + (g • s₂) • a.val
    rw [smul_add, add_smul])
  zero_smul a := congrArg TwistedTensor.mk (by rw [smul_zero, zero_smul])

/-- Auxiliary `AddMonoidHom` giving the diagonal action `m₁ ⊗ₜ m₂ ↦ (g • m₁) ⊗ₜ (g • m₂)`
on `M₁ ⊗[S] M₂` for a fixed `g : G`. -/
def diagTensorSmulHom {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module S M₁] [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module S M₂] [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (g : G) : M₁ ⊗[S] M₂ →+ M₁ ⊗[S] M₂ :=
  let unwrap : TwistedTensor G S (M₁ ⊗[S] M₂) g →+ M₁ ⊗[S] M₂ :=
    { toFun := TwistedTensor.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let bil : M₁ →ₗ[S] M₂ →ₗ[S] TwistedTensor G S (M₁ ⊗[S] M₂) g :=
    { toFun := fun m₁ =>
        { toFun := fun m₂ => ⟨(g • m₁) ⊗ₜ[S] (g • m₂)⟩
          map_add' := fun a b => congrArg TwistedTensor.mk (by rw [smul_add, tmul_add])
          map_smul' := fun s m₂ => congrArg TwistedTensor.mk (by
            simp only [RingHom.id_apply]
            change (g • m₁) ⊗ₜ[S] (g • (s • m₂)) = (g • s) • ((g • m₁) ⊗ₜ[S] (g • m₂))
            rw [smul_smul_eq, TensorProduct.tmul_smul]) }
      map_add' := fun a b => by
        ext m₂
        exact congrArg TwistedTensor.mk (by
          change (g • (a + b)) ⊗ₜ[S] (g • m₂) =
            (g • a) ⊗ₜ[S] (g • m₂) + (g • b) ⊗ₜ[S] (g • m₂)
          rw [smul_add, add_tmul])
      map_smul' := fun s m₁ => by
        ext m₂
        exact congrArg TwistedTensor.mk (by
          simp only [RingHom.id_apply]
          change (g • (s • m₁)) ⊗ₜ[S] (g • m₂) = (g • s) • ((g • m₁) ⊗ₜ[S] (g • m₂))
          rw [smul_smul_eq, TensorProduct.smul_tmul']) }
  unwrap.comp (TensorProduct.lift bil).toAddMonoidHom

@[simp]
theorem diagTensorSmulHom_tmul {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module S M₁] [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module S M₂] [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    (g : G) (m₁ : M₁) (m₂ : M₂) :
    diagTensorSmulHom G S g (m₁ ⊗ₜ[S] m₂) = (g • m₁) ⊗ₜ[S] (g • m₂) :=
  rfl

/-- The diagonal `DistribMulAction G (M₁ ⊗[S] M₂)` sending
`g • (m₁ ⊗ₜ[S] m₂) = (g • m₁) ⊗ₜ[S] (g • m₂)`.
Exposed as a `def` rather than a global instance to avoid diamonds with
`TensorProduct.leftDistribMulAction`. -/
@[instance_reducible]
def diagDistribMulAction (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module S M₁] [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module S M₂] [DistribMulAction G M₂] [SemilinearGModule G S M₂] :
    DistribMulAction G (M₁ ⊗[S] M₂) where
  smul g u := diagTensorSmulHom G S g u
  one_smul u := by
    induction u with
    | tmul m₁ m₂ =>
      change diagTensorSmulHom G S 1 (m₁ ⊗ₜ[S] m₂) = m₁ ⊗ₜ[S] m₂
      simp [diagTensorSmulHom_tmul]
    | add u₁ u₂ ih₁ ih₂ =>
      change diagTensorSmulHom G S 1 (u₁ + u₂) = u₁ + u₂
      rw [map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
  mul_smul g₁ g₂ u := by
    induction u with
    | tmul m₁ m₂ =>
      change diagTensorSmulHom G S (g₁ * g₂) (m₁ ⊗ₜ[S] m₂) =
        diagTensorSmulHom G S g₁ (diagTensorSmulHom G S g₂ (m₁ ⊗ₜ[S] m₂))
      simp [diagTensorSmulHom_tmul, mul_smul]
    | add u₁ u₂ ih₁ ih₂ =>
      change diagTensorSmulHom G S (g₁ * g₂) (u₁ + u₂) =
        diagTensorSmulHom G S g₁ (diagTensorSmulHom G S g₂ (u₁ + u₂))
      rw [map_add, map_add, map_add]
      exact congrArg₂ (· + ·) ih₁ ih₂
  smul_zero g := map_zero _
  smul_add g u₁ u₂ := map_add _ u₁ u₂

theorem diagSemilinearGModule (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module S M₁] [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module S M₂] [DistribMulAction G M₂] [SemilinearGModule G S M₂] :
    @SemilinearGModule G S (M₁ ⊗[S] M₂) _ _ _ _ _ (diagDistribMulAction G S M₁ M₂) := by
  let : DistribMulAction G (M₁ ⊗[S] M₂) := diagDistribMulAction G S M₁ M₂
  refine ⟨fun g s u => ?_⟩
  induction u with
  | tmul m₁ m₂ =>
    change diagTensorSmulHom G S g ((s • m₁) ⊗ₜ[S] m₂) =
      (g • s) • diagTensorSmulHom G S g (m₁ ⊗ₜ[S] m₂)
    rw [diagTensorSmulHom_tmul, diagTensorSmulHom_tmul, smul_smul_eq, TensorProduct.smul_tmul']
  | add u₁ u₂ ih₁ ih₂ =>
    rw [smul_add, smul_add, ih₁, ih₂, smul_add, smul_add]

/-- **Tensor Product Descent**: for any two semilinear `G`-modules `M₁, M₂` over a CHR Galois
ring extension `S / R` and any semilinear `G`-action on `M₁ ⊗[S] M₂` acting diagonally on pure
tensors (`g • (m₁ ⊗ₜ m₂) = (g • m₁) ⊗ₜ (g • m₂)`), we have a canonical `R`-linear isomorphism
`(M₁ ⊗[S] M₂)^G ≃ₗ[R] M₁^G ⊗[R] M₂^G`. -/
def invariantsTensorEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    [DistribMulAction G (M₁ ⊗[S] M₂)] [SemilinearGModule G S (M₁ ⊗[S] M₂)]
    (hdiag : ∀ (g : G) (m₁ : M₁) (m₂ : M₂), g • (m₁ ⊗ₜ[S] m₂) = (g • m₁) ⊗ₜ[S] (g • m₂)) :
    invariants G R S (M₁ ⊗[S] M₂) ≃ₗ[R] invariants G R S M₁ ⊗[R] invariants G R S M₂ := by
  have : SMulCommClass R G S := SMulCommClass.symm G R S
  let Φ : S ⊗[R] (invariants G R S M₁ ⊗[R] invariants G R S M₂) ≃ₗ[S] M₁ ⊗[S] M₂ :=
    (TensorProduct.AlgebraTensorModule.distribBaseChange R S
        (invariants G R S M₁) (invariants G R S M₂)).trans
      (TensorProduct.congr (galoisDescentEquiv G R S M₁) (galoisDescentEquiv G R S M₂))
  have hΦ_tmul : ∀ (s : S) (m₁ : invariants G R S M₁) (m₂ : invariants G R S M₂),
      Φ (s ⊗ₜ[R] (m₁ ⊗ₜ[R] m₂)) = (s • (m₁ : M₁)) ⊗ₜ[S] (m₂ : M₂) := by
    intro s m₁ m₂
    simp [Φ]
  have hΦ_G : ∀ (g : G) (u : S ⊗[R] (invariants G R S M₁ ⊗[R] invariants G R S M₂)),
      Φ (g • u) = g • Φ u := by
    intro g u
    induction u with
    | add u₁ u₂ ih₁ ih₂ => rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]
    | tmul s v =>
      induction v with
      | add v₁ v₂ ih₁ ih₂ =>
        rw [tmul_add, smul_add, map_add, map_add, smul_add, ih₁, ih₂]
      | tmul m₁ m₂ =>
        rw [TensorProduct.smul_tmul', hΦ_tmul, hΦ_tmul, hdiag, smul_smul_eq,
          m₁.property g, m₂.property g]
  have hΦsymm_G : ∀ (g : G) (z : M₁ ⊗[S] M₂), Φ.symm (g • z) = g • Φ.symm z := by
    intro g z
    apply Φ.injective
    rw [LinearEquiv.apply_symm_apply, hΦ_G, LinearEquiv.apply_symm_apply]
  let eInv : invariants G R S (S ⊗[R] (invariants G R S M₁ ⊗[R] invariants G R S M₂)) ≃ₗ[R]
      invariants G R S (M₁ ⊗[S] M₂) :=
    LinearEquiv.ofLinearMap
      (invariantsMap G R S Φ.toLinearMap hΦ_G)
      (invariantsMap G R S Φ.symm.toLinearMap hΦsymm_G)
      (by ext z; simp)
      (by ext u; simp)
  exact ((galoisAscentEquiv G R S (invariants G R S M₁ ⊗[R] invariants G R S M₂)).trans eInv).symm

@[simp]
theorem invariantsTensorEquiv_symm_tmul [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S]
    {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂]
    [DistribMulAction G (M₁ ⊗[S] M₂)] [SemilinearGModule G S (M₁ ⊗[S] M₂)]
    (hdiag : ∀ (g : G) (m₁ : M₁) (m₂ : M₂), g • (m₁ ⊗ₜ[S] m₂) = (g • m₁) ⊗ₜ[S] (g • m₂))
    (m₁ : invariants G R S M₁) (m₂ : invariants G R S M₂) :
    ((invariantsTensorEquiv G R S M₁ M₂ hdiag).symm (m₁ ⊗ₜ[R] m₂) : M₁ ⊗[S] M₂) =
      (m₁ : M₁) ⊗ₜ[S] (m₂ : M₂) := by
  simp [invariantsTensorEquiv]

/-- Specialized tensor product descent using the canonical diagonal action
`diagDistribMulAction`. -/
def invariantsDiagTensorEquiv [Fintype G] [DecidableEq G] [IsGaloisRingExt G R S] (M₁ M₂ : Type*)
    [AddCommGroup M₁] [Module R M₁] [Module S M₁] [IsScalarTower R S M₁]
    [DistribMulAction G M₁] [SemilinearGModule G S M₁]
    [AddCommGroup M₂] [Module R M₂] [Module S M₂] [IsScalarTower R S M₂]
    [DistribMulAction G M₂] [SemilinearGModule G S M₂] :
    letI : DistribMulAction G (M₁ ⊗[S] M₂) := diagDistribMulAction G S M₁ M₂
    letI : SemilinearGModule G S (M₁ ⊗[S] M₂) := diagSemilinearGModule G S M₁ M₂
    invariants G R S (M₁ ⊗[S] M₂) ≃ₗ[R] invariants G R S M₁ ⊗[R] invariants G R S M₂ :=
  letI : DistribMulAction G (M₁ ⊗[S] M₂) := diagDistribMulAction G S M₁ M₂
  letI : SemilinearGModule G S (M₁ ⊗[S] M₂) := diagSemilinearGModule G S M₁ M₂
  invariantsTensorEquiv G R S M₁ M₂ (diagTensorSmulHom_tmul G S)

end ExactnessAndProperties

end ExoticS4.GaloisTorsorDescent
