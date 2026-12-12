/-
Low-degree Chevalley–Eilenberg Lie algebra cohomology (`H⁰`, `H¹`, `H²`), the 5-term
Hochschild–Serre inflation–restriction exact sequence, the Casimir coboundary lemma,
and Whitehead's first lemma for `sl₂`.
-/
module

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Cochain
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-!
# Low-Degree Chevalley–Eilenberg Cohomology, Inflation–Restriction, and Whitehead's First Lemma

Pure-Mathlib algebraic library supporting Paper X §7.5 (l. 4821–4826), Lemma 7.9, Lemma 8.2,
and Lemma 10.7 (l. 6553–6577) (`blueprint/notes-B-sec6-7.md` §C.6 and `blueprint/notes-C-sec8-10.md`
§C.5).

## Main contents

1. **Low-degree Chevalley–Eilenberg complex (`d0`, `d1`, `d2`, `H0`, `H1`, `H2`)**:
   Over any commutative ring `k`, for a Lie algebra `L` and a `LieModule k L M`:
   * `CE1 k L M`, `CE2 k L M` (reusing `LieModule.Cohomology.twoCochain`), and alternating
     trilinear `CE3 k L M`, with differentials `d0`, `d1`, `d2` satisfying `d1_comp_d0` and
     `d2_comp_d1`.
   * Invariants `invariants k L M = H0 k L M`, cocycles `Z1`, `Z2`, coboundaries `B1`, `B2`,
     and cohomology modules `H1 k L M`, `H2 k L M`.
2. **Ideal–quotient action and the 5-term Hochschild–Serre inflation–restriction sequence**:
   Given a Lie ideal `N : LieIdeal k L` with quotient `L ⧸ N`:
   * `invariants k N M` carries a canonical `LieModule k (L ⧸ N)` structure.
   * The canonical `L`-action on `CE1 k N M` preserves `Z1 k N M` and `B1 k N M`; the inner
     `N`-action is trivial on `H1 k N M` (`ideal_action_H1_eq_zero`), descending to a genuine
     `LieModule k (L ⧸ N) (H1 k N M)` and `Q`-invariants `invariants k (L ⧸ N) (H1 k N M)`.
   * The inflation and restriction maps `inf1`, `res1`, `inf2` are defined over any `CommRing k`,
     with exactness `inf1_injective`, `ker_res1_eq_range_inf1`, and the immediate vanishing
     corollary `h1_eq_bot_of_ideal_quotient`.
   * Under `[Module.Projective k (L ⧸ N)]` (automatic over any field `k`), the transgression map
     `transgression : invariants k (L ⧸ N) (H1 k N M) →ₗ[k] H2 k (L ⧸ N) (invariants k N M)` is
     constructed, given explicitly in terms of any `k`-linear section `s : L ⧸ N →ₗ[k] L`
     (`transgression_mkH1_of_section`), and completes the full 5-term exact sequence via
     `ker_transgression_eq_range_res1` and `ker_inf2_eq_range_transgression`.
3. **Casimir coboundary lemma and Whitehead's first lemma for `sl₂`**:
   * `casimir_cocycle_identity` and `casimir_coboundary_lemma`: for any finite family of pairs
     `(x i, y i)` with Casimir operator `casimirOp x y m = ∑ i, ⁅x i, ⁅y i, m⁆⁆` satisfying the
     Killing-dual invariance identity (which is proved automatically from any dual basis of an
     invariant bilinear form in `killing_dual_invariance_of_dualBasis`), every 1-cocycle `f`
     satisfies `casimirOp x y (f z) = ⁅z, ∑ i, ⁅x i, f (y i)⁆⁆`. When `casimirOp x y` is
     bijective, `Subsingleton (H1 k L M)` (`subsingleton_H1_of_casimir_bijective`).
   * `whitehead_first_sl2` and `whitehead_first_sl2_matrix`: instantiated with the integral
     doubled Casimir `sl2Casimir2 h e f m = 2 • ⁅e, ⁅f, m⁆⁆ + 2 • ⁅f, ⁅e, m⁆⁆ + ⁅h, ⁅h, m⁆⁆`
     (requiring no division by `2` in its construction!), yielding `H¹(sl₂, M) = 0` whenever
     `sl2Casimir2` is bijective on `M` (including the adjoint representation when `IsUnit (8 : k)`
     and any module with invertible scalar Casimir eigenvalue).
-/

@[expose] public section

namespace ExoticS4.ChevalleyEilenbergInfRes

open LieModule.Cohomology

/-! ### Section 1: Low-degree Chevalley–Eilenberg complex -/

section Complex

variable (k L M : Type*) [CommRing k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup M] [Module k M]

/-- Degree-1 Chevalley–Eilenberg cochains `L →ₗ[k] M`. -/
abbrev CE1 := oneCochain k L M

/-- Degree-2 Chevalley–Eilenberg cochains (alternating bilinear maps `L × L → M`). -/
abbrev CE2 := twoCochain k L M

/-- Degree-3 Chevalley–Eilenberg cochains (alternating trilinear maps `L × L × L → M`). -/
def CE3 : Submodule k (L →ₗ[k] L →ₗ[k] L →ₗ[k] M) where
  carrier := {c | (∀ x z, c x x z = 0) ∧ (∀ x y, c x y y = 0) ∧ (∀ x y, c x y x = 0)}
  add_mem' {a b} ha hb :=
    ⟨fun x z => by simp [ha.1 x z, hb.1 x z],
     fun x y => by simp [ha.2.1 x y, hb.2.1 x y],
     fun x y => by simp [ha.2.2 x y, hb.2.2 x y]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' r {c} hc :=
    ⟨fun x z => by simp [hc.1 x z],
     fun x y => by simp [hc.2.1 x y],
     fun x y => by simp [hc.2.2 x y]⟩

@[simp]
lemma mem_CE3_iff {c : L →ₗ[k] L →ₗ[k] L →ₗ[k] M} :
    c ∈ CE3 k L M ↔ (∀ x z, c x x z = 0) ∧ (∀ x y, c x y y = 0) ∧ (∀ x y, c x y x = 0) :=
  Iff.rfl

variable [LieRingModule L M] [LieModule k L M]

/-- Degree-0 Chevalley–Eilenberg differential `(d0 m) x = ⁅x, m⁆`. -/
def d0 : M →ₗ[k] CE1 k L M where
  toFun m :=
    { toFun := fun x => ⁅x, m⁆
      map_add' := fun x y => add_lie x y m
      map_smul' := fun r x => smul_lie r x m }
  map_add' m₁ m₂ := by ext x; exact lie_add x m₁ m₂
  map_smul' r m := by ext x; exact lie_smul r x m

@[simp]
lemma d0_apply (m : M) (x : L) : d0 k L M m x = ⁅x, m⁆ := rfl

/-- Degree-1 Chevalley–Eilenberg differential `d1 f x y = ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆`. -/
abbrev d1 : CE1 k L M →ₗ[k] CE2 k L M := d₁₂ k L M

@[simp]
lemma d1_apply (f : CE1 k L M) (x y : L) :
    d1 k L M f x y = ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆ := rfl

/-- Degree-2 Chevalley–Eilenberg differential `CE2 → CE3`. -/
def d2 : CE2 k L M →ₗ[k] CE3 k L M :=
  (d₂₃ k L M).codRestrict (CE3 k L M) fun ω => by
    refine ⟨fun x z => ?_, fun x y => ?_, fun x y => ?_⟩
    · simp only [d₂₃_apply, twoCochain_alt, lie_self, lie_zero, map_zero, LinearMap.zero_apply]
      abel
    · simp only [d₂₃_apply, twoCochain_alt, lie_self, lie_zero, map_zero, LinearMap.zero_apply]
      abel
    · simp only [d₂₃_apply, twoCochain_alt, lie_self, lie_zero, map_zero, LinearMap.zero_apply]
      rw [← twoCochain_skew ω x y, ← lie_skew x y, lie_neg, map_neg, LinearMap.neg_apply]
      abel

@[simp]
lemma d2_apply (ω : CE2 k L M) (x y z : L) :
    (d2 k L M ω).val x y z =
      ⁅x, ω y z⁆ - ⁅y, ω x z⁆ + ⁅z, ω x y⁆ - ω ⁅x, y⁆ z + ω ⁅x, z⁆ y - ω ⁅y, z⁆ x :=
  rfl

/-- `d1 ∘ d0 = 0`: every inner derivation is a 1-cocycle. -/
theorem d1_comp_d0 : (d1 k L M).comp (d0 k L M) = 0 := by
  ext m x y
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d1_apply, d0_apply,
    twoCochain_val_apply, Submodule.coe_zero]
  rw [lie_lie]
  abel

/-- `d2 ∘ d1 = 0`: every 2-coboundary is a 2-cocycle. -/
theorem d2_comp_d1 : (d2 k L M).comp (d1 k L M) = 0 := by
  ext f x y z
  have h := LinearMap.congr_fun (d₂₃_comp_d₁₂ k L M) f
  have h' := congr_arg (fun T => T x y z) h
  simpa [d2] using h'

/-- The `L`-invariants `M^L = {m ∈ M | ∀ x : L, ⁅x, m⁆ = 0}`. -/
abbrev invariants : LieSubmodule k L M := LieModule.maxTrivSubmodule k L M

/-- Degree-0 Chevalley–Eilenberg cohomology `H⁰(L, M) = M^L`. -/
abbrev H0 := invariants k L M

lemma mem_invariants_iff {m : M} : m ∈ invariants k L M ↔ ∀ x : L, ⁅x, m⁆ = 0 :=
  LieModule.mem_maxTrivSubmodule k L M m

lemma ker_d0_eq_invariants : LinearMap.ker (d0 k L M) = (invariants k L M).toSubmodule := by
  ext m
  simp [LinearMap.mem_ker, LinearMap.ext_iff]

/-- The `k`-submodule of 1-cocycles (Lie derivations `L → M`). -/
def Z1 : Submodule k (CE1 k L M) := LinearMap.ker (d1 k L M)

lemma mem_Z1_iff {f : CE1 k L M} :
    f ∈ Z1 k L M ↔ ∀ x y : L, f ⁅x, y⁆ = ⁅x, f y⁆ - ⁅y, f x⁆ := by
  simp only [Z1, LinearMap.mem_ker]
  constructor
  · intro hf x y
    have h := congr_arg (fun ω : CE2 k L M => ω x y) hf
    change ⁅x, f y⁆ - ⁅y, f x⁆ - f ⁅x, y⁆ = 0 at h
    exact (sub_eq_zero.mp h).symm
  · intro hf
    apply Subtype.ext
    ext x y
    simp only [twoCochain_val_apply, d1_apply, Submodule.coe_zero, LinearMap.zero_apply, hf x y,
      sub_self]

/-- The `k`-submodule of 1-coboundaries (inner derivations `x ↦ ⁅x, m⁆`). -/
def B1 : Submodule k (CE1 k L M) := LinearMap.range (d0 k L M)

lemma mem_B1_iff {f : CE1 k L M} :
    f ∈ B1 k L M ↔ ∃ m : M, ∀ x : L, f x = ⁅x, m⁆ := by
  simp [B1, LinearMap.mem_range, LinearMap.ext_iff, eq_comm]

lemma B1_le_Z1 : B1 k L M ≤ Z1 k L M := by
  rintro f ⟨m, rfl⟩
  rw [Z1, LinearMap.mem_ker]
  simpa using LinearMap.congr_fun (d1_comp_d0 k L M) m

/-- 1-coboundaries viewed as a submodule of 1-cocycles `Z1 k L M`. -/
def B1inZ1 : Submodule k (Z1 k L M) := (B1 k L M).comap (Z1 k L M).subtype

lemma mem_B1inZ1_iff {f : Z1 k L M} : f ∈ B1inZ1 k L M ↔ (f : CE1 k L M) ∈ B1 k L M :=
  Iff.rfl

/-- First Chevalley–Eilenberg cohomology `H¹(L, M) = Z¹(L, M) / B¹(L, M)`. -/
abbrev H1 := Z1 k L M ⧸ B1inZ1 k L M

/-- Quotient projection `Z¹(L, M) → H¹(L, M)`. -/
def mkH1 : Z1 k L M →ₗ[k] H1 k L M := (B1inZ1 k L M).mkQ

lemma mkH1_surjective : Function.Surjective (mkH1 k L M) :=
  Submodule.Quotient.mk_surjective _

lemma mkH1_eq_zero_iff {f : Z1 k L M} :
    mkH1 k L M f = 0 ↔ ∃ m : M, ∀ x : L, f.val x = ⁅x, m⁆ := by
  rw [mkH1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_B1inZ1_iff, mem_B1_iff]

lemma mkH1_eq_iff {f g : Z1 k L M} :
    mkH1 k L M f = mkH1 k L M g ↔ ∃ m : M, ∀ x : L, f.val x - g.val x = ⁅x, m⁆ := by
  rw [← sub_eq_zero, ← map_sub, mkH1_eq_zero_iff]
  rfl

/-- `H¹(L, M)` is trivial iff every 1-cocycle is a 1-coboundary. -/
theorem subsingleton_H1_iff :
    Subsingleton (H1 k L M) ↔ ∀ f : CE1 k L M, f ∈ Z1 k L M → f ∈ B1 k L M := by
  constructor
  · intro h f hf
    have h0 : mkH1 k L M ⟨f, hf⟩ = 0 := Subsingleton.elim _ _
    rw [mkH1_eq_zero_iff] at h0
    exact (mem_B1_iff k L M).mpr h0
  · intro h
    refine ⟨fun a b => ?_⟩
    obtain ⟨f, rfl⟩ := mkH1_surjective k L M a
    obtain ⟨g, rfl⟩ := mkH1_surjective k L M b
    have hf : mkH1 k L M f = 0 :=
      (mkH1_eq_zero_iff k L M).mpr ((mem_B1_iff k L M).mp (h f.val f.property))
    have hg : mkH1 k L M g = 0 :=
      (mkH1_eq_zero_iff k L M).mpr ((mem_B1_iff k L M).mp (h g.val g.property))
    rw [hf, hg]

/-- The `k`-submodule of 2-cocycles `ker d2`. -/
def Z2 : Submodule k (CE2 k L M) := LinearMap.ker (d2 k L M)

lemma mem_Z2_iff {ω : CE2 k L M} :
    ω ∈ Z2 k L M ↔ ∀ x y z : L,
      ⁅x, ω y z⁆ - ⁅y, ω x z⁆ + ⁅z, ω x y⁆ - ω ⁅x, y⁆ z + ω ⁅x, z⁆ y - ω ⁅y, z⁆ x = 0 := by
  simp only [Z2, LinearMap.mem_ker]
  constructor
  · intro h x y z
    have h' := congr_arg (fun T : CE3 k L M => T.val x y z) h
    simpa [d2_apply] using h'
  · intro h
    apply Subtype.ext
    ext x y z
    simpa [d2_apply] using h x y z

lemma Z2_eq_twoCocycle : Z2 k L M = twoCocycle k L M := by
  ext ω
  simp only [Z2, twoCocycle, LinearMap.mem_ker]
  constructor
  · intro h
    simpa [d2] using congr_arg Subtype.val h
  · intro h
    exact Subtype.ext h

/-- The `k`-submodule of 2-coboundaries `range d1`. -/
def B2 : Submodule k (CE2 k L M) := LinearMap.range (d1 k L M)

lemma mem_B2_iff {ω : CE2 k L M} : ω ∈ B2 k L M ↔ ∃ g : CE1 k L M, d1 k L M g = ω :=
  Iff.rfl

lemma B2_le_Z2 : B2 k L M ≤ Z2 k L M := by
  rintro ω ⟨g, rfl⟩
  rw [Z2, LinearMap.mem_ker]
  simpa using LinearMap.congr_fun (d2_comp_d1 k L M) g

/-- 2-coboundaries viewed as a submodule of 2-cocycles `Z2 k L M`. -/
def B2inZ2 : Submodule k (Z2 k L M) := (B2 k L M).comap (Z2 k L M).subtype

lemma mem_B2inZ2_iff {ω : Z2 k L M} : ω ∈ B2inZ2 k L M ↔ (ω : CE2 k L M) ∈ B2 k L M :=
  Iff.rfl

/-- Second Chevalley–Eilenberg cohomology `H²(L, M) = Z²(L, M) / B²(L, M)`. -/
abbrev H2 := Z2 k L M ⧸ B2inZ2 k L M

/-- Quotient projection `Z²(L, M) → H²(L, M)`. -/
def mkH2 : Z2 k L M →ₗ[k] H2 k L M := (B2inZ2 k L M).mkQ

lemma mkH2_surjective : Function.Surjective (mkH2 k L M) :=
  Submodule.Quotient.mk_surjective _

lemma mkH2_eq_zero_iff {ω : Z2 k L M} :
    mkH2 k L M ω = 0 ↔ ∃ g : CE1 k L M, d1 k L M g = ω.val := by
  rw [mkH2, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_B2inZ2_iff, mem_B2_iff]

lemma mkH2_eq_iff {ω₁ ω₂ : Z2 k L M} :
    mkH2 k L M ω₁ = mkH2 k L M ω₂ ↔ ∃ g : CE1 k L M, d1 k L M g = ω₁.val - ω₂.val := by
  rw [← sub_eq_zero, ← map_sub, mkH2_eq_zero_iff]
  rfl

end Complex

/-! ### Section 2: Ideal–quotient actions and the 5-term inflation–restriction sequence -/

section IdealQuotient

variable {k L M : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
  (N : LieIdeal k L)

/-! #### 2.1: Quotient Lie module structure on `M^N = invariants k N M` -/

lemma lie_mem_invariants_ideal (x : L) {m : M} (hm : m ∈ invariants k N M) :
    ⁅x, m⁆ ∈ invariants k N M := by
  rw [mem_invariants_iff] at hm ⊢
  intro n
  have h1 : ⁅(n : L), m⁆ = 0 := hm n
  have h2 : ⁅⁅(n : L), x⁆, m⁆ = 0 := hm ⟨⁅(n : L), x⁆, lie_mem_left k L N n x n.property⟩
  rw [LieIdeal.coe_bracket_of_module, leibniz_lie, h2, h1, lie_zero, add_zero]

/-- Quotient bracket `(L ⧸ N) × M^N → M^N` given by `⁅N.mkQ x, m⁆ = ⁅x, m⁆`. -/
instance invariantsBracketQuot : Bracket (L ⧸ N) (invariants k N M) where
  bracket q m :=
    Quotient.liftOn' q (fun x => ⟨⁅x, (m : M)⁆, lie_mem_invariants_ideal N x m.property⟩)
      fun x y hxy => by
        apply Subtype.ext
        have hmem : x - y ∈ N := by
          rw [Submodule.quotientRel_def] at hxy
          simpa [sub_eq_add_neg] using hxy
        have h0 : ⁅x - y, (m : M)⁆ = 0 := by
          have := (mem_invariants_iff k N M).mp m.property ⟨x - y, hmem⟩
          simpa using this
        rw [sub_lie] at h0
        exact sub_eq_zero.mp h0

@[simp]
lemma coe_bracket_mkQ_invariants (x : L) (m : invariants k N M) :
    ((⁅N.mkQ x, m⁆ : invariants k N M) : M) = ⁅x, (m : M)⁆ := rfl

@[simp]
lemma coe_bracket_mk_invariants (x : L) (m : invariants k N M) :
    ((⁅(LieSubmodule.Quotient.mk x : L ⧸ N), m⁆ : invariants k N M) : M) = ⁅x, (m : M)⁆ := rfl

/-- `M^N` is a `LieRingModule` over the quotient Lie algebra `L ⧸ N`. -/
instance invariantsLieRingModuleQuot : LieRingModule (L ⧸ N) (invariants k N M) where
  add_lie q₁ q₂ m := by
    obtain ⟨x₁, rfl⟩ := N.surjective_mkQ q₁
    obtain ⟨x₂, rfl⟩ := N.surjective_mkQ q₂
    apply Subtype.ext
    rw [← map_add, coe_bracket_mkQ_invariants, LieSubmodule.coe_add,
      coe_bracket_mkQ_invariants, coe_bracket_mkQ_invariants, add_lie]
  lie_add q m₁ m₂ := by
    obtain ⟨x, rfl⟩ := N.surjective_mkQ q
    apply Subtype.ext
    rw [coe_bracket_mkQ_invariants, LieSubmodule.coe_add, LieSubmodule.coe_add,
      coe_bracket_mkQ_invariants, coe_bracket_mkQ_invariants, lie_add]
  leibniz_lie q₁ q₂ m := by
    obtain ⟨x₁, rfl⟩ := N.surjective_mkQ q₁
    obtain ⟨x₂, rfl⟩ := N.surjective_mkQ q₂
    apply Subtype.ext
    rw [← LieHom.map_lie, LieSubmodule.coe_add, coe_bracket_mkQ_invariants,
      coe_bracket_mkQ_invariants, coe_bracket_mkQ_invariants, coe_bracket_mkQ_invariants,
      coe_bracket_mkQ_invariants]
    exact leibniz_lie x₁ x₂ (m : M)

/-- `M^N` is a `LieModule` over the quotient Lie algebra `L ⧸ N`. -/
instance invariantsLieModuleQuot : LieModule k (L ⧸ N) (invariants k N M) where
  smul_lie r q m := by
    obtain ⟨x, rfl⟩ := N.surjective_mkQ q
    apply Subtype.ext
    rw [← map_smul, coe_bracket_mkQ_invariants, LieSubmodule.coe_smul,
      coe_bracket_mkQ_invariants, smul_lie]
  lie_smul r q m := by
    obtain ⟨x, rfl⟩ := N.surjective_mkQ q
    apply Subtype.ext
    rw [coe_bracket_mkQ_invariants, LieSubmodule.coe_smul, LieSubmodule.coe_smul,
      coe_bracket_mkQ_invariants, lie_smul]

/-! #### 2.2: `L`-action on `CE1 k N M`, `Z1 k N M`, `B1 k N M` and `L ⧸ N`-action on `H1 k N M` -/

lemma lie_CE1_apply (x : L) (f : CE1 k N M) (n : N) :
    ⁅x, f⁆ n = ⁅x, f n⁆ - f ⁅x, n⁆ := rfl

lemma lie_mem_Z1_ideal (x : L) {f : CE1 k N M} (hf : f ∈ Z1 k N M) :
    ⁅x, f⁆ ∈ Z1 k N M := by
  rw [mem_Z1_iff] at hf ⊢
  intro a b
  have hleib : ⁅x, ⁅a, b⁆⁆ = ⁅⁅x, a⁆, b⁆ + ⁅a, ⁅x, b⁆⁆ := by
    apply Subtype.ext
    exact leibniz_lie x (a : L) (b : L)
  simp only [lie_CE1_apply, hleib, map_add, hf a b, hf ⁅x, a⁆ b, hf a ⁅x, b⁆, lie_sub]
  have h1 : ⁅x, ⁅a, f b⁆⁆ = ⁅⁅x, a⁆, f b⁆ + ⁅a, ⁅x, f b⁆⁆ := by
    rw [LieIdeal.coe_bracket_of_module, LieIdeal.coe_bracket_of_module,
      LieIdeal.coe_bracket_of_module]
    exact leibniz_lie x (a : L) (f b)
  have h2 : ⁅x, ⁅b, f a⁆⁆ = ⁅⁅x, b⁆, f a⁆ + ⁅b, ⁅x, f a⁆⁆ := by
    rw [LieIdeal.coe_bracket_of_module, LieIdeal.coe_bracket_of_module,
      LieIdeal.coe_bracket_of_module]
    exact leibniz_lie x (b : L) (f a)
  rw [h1, h2]
  abel

lemma lie_d0_ideal (x : L) (m : M) :
    ⁅x, d0 k N M m⁆ = d0 k N M ⁅x, m⁆ := by
  ext n
  simp only [lie_CE1_apply, d0_apply, LieIdeal.coe_bracket_of_module]
  have h : ⁅x, ⁅(n : L), m⁆⁆ = ⁅⁅x, (n : L)⁆, m⁆ + ⁅(n : L), ⁅x, m⁆⁆ :=
    leibniz_lie x (n : L) m
  change ⁅x, ⁅(n : L), m⁆⁆ - ⁅⁅x, (n : L)⁆, m⁆ = ⁅(n : L), ⁅x, m⁆⁆
  rw [h]
  abel

lemma lie_mem_B1_ideal (x : L) {f : CE1 k N M} (hf : f ∈ B1 k N M) :
    ⁅x, f⁆ ∈ B1 k N M := by
  rcases hf with ⟨m, rfl⟩
  exact ⟨⁅x, m⁆, (lie_d0_ideal N x m).symm⟩

/-- Inner `N`-action on a 1-cocycle `f ∈ Z¹(N, M)` is the 1-coboundary `d0 (f n)`. -/
lemma ideal_lie_Z1_eq_d0 (n : N) {f : CE1 k N M} (hf : f ∈ Z1 k N M) :
    ⁅(n : L), f⁆ = d0 k N M (f n) := by
  ext a
  have hfa : f ⁅n, a⁆ = ⁅n, f a⁆ - ⁅a, f n⁆ := (mem_Z1_iff k N M).mp hf n a
  have hna : (⁅(n : L), a⁆ : N) = ⁅n, a⁆ := Subtype.ext rfl
  rw [lie_CE1_apply, hna, hfa, d0_apply, LieIdeal.coe_bracket_of_module,
    LieIdeal.coe_bracket_of_module]
  abel

/-- Action of `L` on 1-cocycles `Z¹(N, M)`. -/
instance instBracketZ1Ideal : Bracket L (Z1 k N M) where
  bracket x f := ⟨⁅x, f.val⁆, lie_mem_Z1_ideal N x f.property⟩

@[simp]
lemma coe_bracket_Z1_ideal (x : L) (f : Z1 k N M) :
    ((⁅x, f⁆ : Z1 k N M) : CE1 k N M) = ⁅x, (f : CE1 k N M)⁆ := rfl

instance instLieRingModuleZ1Ideal : LieRingModule L (Z1 k N M) where
  add_lie x y f := Subtype.ext (add_lie x y f.val)
  lie_add x f g := Subtype.ext (lie_add x f.val g.val)
  leibniz_lie x y f := Subtype.ext (leibniz_lie x y f.val)

instance instLieModuleZ1Ideal : LieModule k L (Z1 k N M) where
  smul_lie r x f := Subtype.ext (smul_lie r x f.val)
  lie_smul r x f := Subtype.ext (lie_smul r x f.val)

/-- Action of `L` on `H¹(N, M)`, induced from `Z¹(N, M)`. -/
instance instBracketH1Ideal : Bracket L (H1 k N M) where
  bracket x :=
    (B1inZ1 k N M).liftQ
      ((mkH1 k N M).comp (LieModule.toEnd k L (Z1 k N M) x)) fun f hf => by
        rw [LinearMap.mem_ker]
        change mkH1 k N M ⁅x, f⁆ = 0
        rw [mkH1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_B1inZ1_iff]
        exact lie_mem_B1_ideal N x hf

@[simp]
lemma bracket_mkH1_ideal (x : L) (f : Z1 k N M) :
    ⁅x, mkH1 k N M f⁆ = mkH1 k N M ⁅x, f⁆ := rfl

instance instLieRingModuleH1Ideal : LieRingModule L (H1 k N M) where
  add_lie x y c := by
    obtain ⟨f, rfl⟩ := mkH1_surjective k N M c
    rw [bracket_mkH1_ideal, bracket_mkH1_ideal, bracket_mkH1_ideal, add_lie, map_add]
  lie_add x c₁ c₂ := by
    obtain ⟨f₁, rfl⟩ := mkH1_surjective k N M c₁
    obtain ⟨f₂, rfl⟩ := mkH1_surjective k N M c₂
    rw [← map_add, bracket_mkH1_ideal, bracket_mkH1_ideal, bracket_mkH1_ideal, lie_add, map_add]
  leibniz_lie x y c := by
    obtain ⟨f, rfl⟩ := mkH1_surjective k N M c
    rw [bracket_mkH1_ideal, bracket_mkH1_ideal, bracket_mkH1_ideal, bracket_mkH1_ideal,
      bracket_mkH1_ideal, leibniz_lie, map_add]

instance instLieModuleH1Ideal : LieModule k L (H1 k N M) where
  smul_lie r x c := by
    obtain ⟨f, rfl⟩ := mkH1_surjective k N M c
    rw [bracket_mkH1_ideal, bracket_mkH1_ideal, smul_lie, map_smul]
  lie_smul r x c := by
    obtain ⟨f, rfl⟩ := mkH1_surjective k N M c
    rw [← map_smul, bracket_mkH1_ideal, bracket_mkH1_ideal, lie_smul, map_smul]

/-- The inner `N`-action on `H¹(N, M)` is trivial. -/
theorem ideal_action_H1_eq_zero (n : N) (c : H1 k N M) :
    ⁅(n : L), c⁆ = 0 := by
  obtain ⟨f, rfl⟩ := mkH1_surjective k N M c
  rw [bracket_mkH1_ideal, mkH1_eq_zero_iff]
  refine ⟨f.val n, fun a => ?_⟩
  have h := LinearMap.congr_fun (ideal_lie_Z1_eq_d0 N n f.property) a
  exact h

/-- Quotient bracket `(L ⧸ N) × H¹(N, M) → H¹(N, M)`. -/
instance instBracketH1Quot : Bracket (L ⧸ N) (H1 k N M) where
  bracket q c :=
    Quotient.liftOn' q (fun x => ⁅x, c⁆) fun x y hxy => by
      have hmem : x - y ∈ N := by
        rw [Submodule.quotientRel_def] at hxy
        simpa [sub_eq_add_neg] using hxy
      have h0 : ⁅x - y, c⁆ = 0 := ideal_action_H1_eq_zero N ⟨x - y, hmem⟩ c
      rw [sub_lie] at h0
      exact sub_eq_zero.mp h0

@[simp]
lemma mkQ_bracket_H1 (x : L) (c : H1 k N M) :
    ⁅N.mkQ x, c⁆ = ⁅x, c⁆ := rfl

@[simp]
lemma mk_bracket_H1 (x : L) (c : H1 k N M) :
    ⁅(LieSubmodule.Quotient.mk x : L ⧸ N), c⁆ = ⁅x, c⁆ := rfl

/-- `H¹(N, M)` is a `LieRingModule` over the quotient `L ⧸ N`. -/
instance instLieRingModuleH1Quot : LieRingModule (L ⧸ N) (H1 k N M) where
  add_lie q₁ q₂ c := by
    obtain ⟨x₁, rfl⟩ := N.surjective_mkQ q₁
    obtain ⟨x₂, rfl⟩ := N.surjective_mkQ q₂
    rw [← map_add, mkQ_bracket_H1, mkQ_bracket_H1, mkQ_bracket_H1, add_lie]
  lie_add q c₁ c₂ := by
    obtain ⟨x, rfl⟩ := N.surjective_mkQ q
    rw [mkQ_bracket_H1, mkQ_bracket_H1, mkQ_bracket_H1, lie_add]
  leibniz_lie q₁ q₂ c := by
    obtain ⟨x₁, rfl⟩ := N.surjective_mkQ q₁
    obtain ⟨x₂, rfl⟩ := N.surjective_mkQ q₂
    rw [← LieHom.map_lie, mkQ_bracket_H1, mkQ_bracket_H1, mkQ_bracket_H1,
      mkQ_bracket_H1, mkQ_bracket_H1, leibniz_lie]

/-- `H¹(N, M)` is a `LieModule` over the quotient `L ⧸ N`. -/
instance instLieModuleH1Quot : LieModule k (L ⧸ N) (H1 k N M) where
  smul_lie r q c := by
    obtain ⟨x, rfl⟩ := N.surjective_mkQ q
    rw [← map_smul, mkQ_bracket_H1, mkQ_bracket_H1, smul_lie]
  lie_smul r q c := by
    obtain ⟨x, rfl⟩ := N.surjective_mkQ q
    rw [mkQ_bracket_H1, mkQ_bracket_H1, lie_smul]

lemma mem_invariants_H1_iff (f : Z1 k N M) :
    mkH1 k N M f ∈ invariants k (L ⧸ N) (H1 k N M) ↔
      ∀ x : L, ∃ m : M, ∀ n : N, ⁅x, f.val n⁆ - f.val ⁅x, n⁆ = ⁅(n : L), m⁆ := by
  rw [mem_invariants_iff]
  constructor
  · intro h x
    have hx := h (N.mkQ x)
    rw [mkQ_bracket_H1, bracket_mkH1_ideal, mkH1_eq_zero_iff] at hx
    rcases hx with ⟨m, hm⟩
    refine ⟨m, fun n => ?_⟩
    have hn := hm n
    rw [LieIdeal.coe_bracket_of_module] at hn
    exact hn
  · intro h q
    obtain ⟨x, rfl⟩ := N.surjective_mkQ q
    rw [mkQ_bracket_H1, bracket_mkH1_ideal, mkH1_eq_zero_iff]
    rcases h x with ⟨m, hm⟩
    refine ⟨m, fun n => ?_⟩
    rw [LieIdeal.coe_bracket_of_module]
    exact hm n

/-! #### 2.3: Inflation and restriction maps (`inf1`, `res1`, `inf2`) -/

/-- Inflation on 1-cochains `CE¹(L ⧸ N, M^N) → CE¹(L, M)`. -/
def inf1Cochain : CE1 k (L ⧸ N) (invariants k N M) →ₗ[k] CE1 k L M where
  toFun f := (invariants k N M).toSubmodule.subtype.comp (f.comp N.mkQ.toLinearMap)
  map_add' f₁ f₂ := by ext x; rfl
  map_smul' r f := by ext x; rfl

@[simp]
lemma inf1Cochain_apply (f : CE1 k (L ⧸ N) (invariants k N M)) (x : L) :
    inf1Cochain N f x = (f (N.mkQ x) : M) := rfl

lemma inf1Cochain_mem_Z1 {f : CE1 k (L ⧸ N) (invariants k N M)}
    (hf : f ∈ Z1 k (L ⧸ N) (invariants k N M)) :
    inf1Cochain N f ∈ Z1 k L M := by
  rw [mem_Z1_iff] at hf ⊢
  intro x y
  have h := congr_arg Subtype.val (hf (N.mkQ x) (N.mkQ y))
  rw [← LieHom.map_lie, LieSubmodule.coe_sub, coe_bracket_mkQ_invariants,
    coe_bracket_mkQ_invariants] at h
  exact h

lemma inf1Cochain_d0 (m : invariants k N M) :
    inf1Cochain N (d0 k (L ⧸ N) (invariants k N M) m) = d0 k L M (m : M) := by
  ext x
  rfl

/-- Inflation on 1-cocycles `Z¹(L ⧸ N, M^N) → Z¹(L, M)`. -/
def inf1Z1 : Z1 k (L ⧸ N) (invariants k N M) →ₗ[k] Z1 k L M :=
  ((inf1Cochain N).comp (Z1 k (L ⧸ N) (invariants k N M)).subtype).codRestrict
    (Z1 k L M) fun f => inf1Cochain_mem_Z1 N f.property

/-- Inflation map `inf¹ : H¹(L ⧸ N, M^N) → H¹(L, M)`. -/
def inf1 : H1 k (L ⧸ N) (invariants k N M) →ₗ[k] H1 k L M :=
  (B1inZ1 k (L ⧸ N) (invariants k N M)).liftQ
    ((mkH1 k L M).comp (inf1Z1 N)) fun f hf => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, mkH1_eq_zero_iff]
      rcases hf with ⟨m, hm⟩
      refine ⟨(m : M), fun x => ?_⟩
      change (f.val (N.mkQ x) : M) = ⁅x, (m : M)⁆
      have h := congr_arg Subtype.val (LinearMap.congr_fun hm (N.mkQ x))
      rw [d0_apply, coe_bracket_mkQ_invariants] at h
      exact h.symm

@[simp]
lemma inf1_mkH1 (f : Z1 k (L ⧸ N) (invariants k N M)) :
    inf1 N (mkH1 k (L ⧸ N) (invariants k N M) f) = mkH1 k L M (inf1Z1 N f) := rfl

omit [LieRingModule L M] [LieModule k L M] in
/-- Restriction on 1-cochains `CE¹(L, M) → CE¹(N, M)`. -/
def res1Cochain : CE1 k L M →ₗ[k] CE1 k N M where
  toFun f := f.comp N.toSubmodule.subtype
  map_add' f₁ f₂ := by ext n; rfl
  map_smul' r f := by ext n; rfl

omit [LieRingModule L M] [LieModule k L M] in
@[simp]
lemma res1Cochain_apply (f : CE1 k L M) (n : N) :
    res1Cochain N f n = f (n : L) := rfl

lemma res1Cochain_mem_Z1 {f : CE1 k L M} (hf : f ∈ Z1 k L M) :
    res1Cochain N f ∈ Z1 k N M := by
  rw [mem_Z1_iff] at hf ⊢
  intro a b
  simpa [res1Cochain_apply, LieIdeal.coe_bracket_of_module] using hf (a : L) (b : L)

/-- Restriction on 1-cocycles `Z¹(L, M) → Z¹(N, M)`. -/
def res1Z1 : Z1 k L M →ₗ[k] Z1 k N M :=
  ((res1Cochain N).comp (Z1 k L M).subtype).codRestrict
    (Z1 k N M) fun f => res1Cochain_mem_Z1 N f.property

/-- Restriction map `H¹(L, M) → H¹(N, M)` (before codRestricting to `Q`-invariants). -/
def res1Raw : H1 k L M →ₗ[k] H1 k N M :=
  (B1inZ1 k L M).liftQ ((mkH1 k N M).comp (res1Z1 N)) fun f hf => by
    rw [LinearMap.mem_ker]
    rcases hf with ⟨m, hm⟩
    change mkH1 k N M (res1Z1 N f) = 0
    rw [mkH1_eq_zero_iff]
    refine ⟨m, fun n => ?_⟩
    have h := LinearMap.congr_fun hm (n : L)
    simpa [d0_apply, res1Z1, res1Cochain_apply, LieIdeal.coe_bracket_of_module] using h.symm

lemma res1Raw_mem_invariants (c : H1 k L M) :
    res1Raw N c ∈ invariants k (L ⧸ N) (H1 k N M) := by
  obtain ⟨f, rfl⟩ := mkH1_surjective k L M c
  change mkH1 k N M (res1Z1 N f) ∈ invariants k (L ⧸ N) (H1 k N M)
  rw [mem_invariants_H1_iff]
  intro x
  refine ⟨f.val x, fun n => ?_⟩
  have h := (mem_Z1_iff k L M).mp f.property x (n : L)
  change ⁅x, f.val (n : L)⁆ - f.val ⁅x, (n : L)⁆ = ⁅(n : L), f.val x⁆
  rw [h]
  abel

/-- Restriction map `res¹ : H¹(L, M) → H¹(N, M)^(L ⧸ N)`. -/
def res1 : H1 k L M →ₗ[k] invariants k (L ⧸ N) (H1 k N M) :=
  (res1Raw N).codRestrict (invariants k (L ⧸ N) (H1 k N M)).toSubmodule
    (res1Raw_mem_invariants N)

@[simp]
lemma coe_res1_mkH1 (f : Z1 k L M) :
    (res1 N (mkH1 k L M f) : H1 k N M) = mkH1 k N M (res1Z1 N f) := rfl

/-- Inflation on 2-cochains `CE²(L ⧸ N, M^N) → CE²(L, M)`. -/
def inf2Cochain : CE2 k (L ⧸ N) (invariants k N M) →ₗ[k] CE2 k L M where
  toFun ω :=
    { val :=
      { toFun := fun x =>
          { toFun := fun y => (ω (N.mkQ x) (N.mkQ y) : M)
            map_add' := fun y₁ y₂ => by simp [map_add]
            map_smul' := fun r y => by simp [map_smul] }
        map_add' := fun x₁ x₂ => by ext y; simp [map_add]
        map_smul' := fun r x => by ext y; simp [map_smul] }
      property := fun x => by simp [twoCochain_alt] }
  map_add' ω₁ ω₂ := by apply Subtype.ext; ext x y; rfl
  map_smul' r ω := by apply Subtype.ext; ext x y; rfl

@[simp]
lemma inf2Cochain_apply (ω : CE2 k (L ⧸ N) (invariants k N M)) (x y : L) :
    inf2Cochain N ω x y = (ω (N.mkQ x) (N.mkQ y) : M) := rfl

lemma inf2Cochain_d1 (f : CE1 k (L ⧸ N) (invariants k N M)) :
    inf2Cochain N (d1 k (L ⧸ N) (invariants k N M) f) = d1 k L M (inf1Cochain N f) := by
  apply Subtype.ext
  ext x y
  change ((d1 k (L ⧸ N) (invariants k N M) f (N.mkQ x) (N.mkQ y) : invariants k N M) : M) =
    ⁅x, (f (N.mkQ y) : M)⁆ - ⁅y, (f (N.mkQ x) : M)⁆ - (f (N.mkQ ⁅x, y⁆) : M)
  rw [d1_apply, LieHom.map_lie, LieSubmodule.coe_sub, LieSubmodule.coe_sub,
    coe_bracket_mkQ_invariants, coe_bracket_mkQ_invariants]

lemma inf2Cochain_mem_Z2 {ω : CE2 k (L ⧸ N) (invariants k N M)}
    (hω : ω ∈ Z2 k (L ⧸ N) (invariants k N M)) :
    inf2Cochain N ω ∈ Z2 k L M := by
  rw [mem_Z2_iff] at hω ⊢
  intro x y z
  have h := congr_arg Subtype.val (hω (N.mkQ x) (N.mkQ y) (N.mkQ z))
  simp only [LieSubmodule.coe_sub, LieSubmodule.coe_add, LieSubmodule.coe_zero,
    coe_bracket_mkQ_invariants, ← LieHom.map_lie] at h
  exact h

/-- Inflation on 2-cocycles `Z²(L ⧸ N, M^N) → Z²(L, M)`. -/
def inf2Z2 : Z2 k (L ⧸ N) (invariants k N M) →ₗ[k] Z2 k L M :=
  ((inf2Cochain N).comp (Z2 k (L ⧸ N) (invariants k N M)).subtype).codRestrict
    (Z2 k L M) fun ω => inf2Cochain_mem_Z2 N ω.property

/-- Inflation map `inf² : H²(L ⧸ N, M^N) → H²(L, M)`. -/
def inf2 : H2 k (L ⧸ N) (invariants k N M) →ₗ[k] H2 k L M where
  toFun u :=
    Quotient.liftOn' u (fun ω => mkH2 k L M (inf2Z2 N ω)) fun ω₁ ω₂ h => by
      rw [Submodule.quotientRel_def, mem_B2inZ2_iff, mem_B2_iff] at h
      rcases h with ⟨g, hg⟩
      rw [mkH2_eq_iff]
      refine ⟨inf1Cochain N g, ?_⟩
      change d1 k L M (inf1Cochain N g) = inf2Cochain N ω₁.val - inf2Cochain N ω₂.val
      rw [← inf2Cochain_d1 N g, hg]
      apply Subtype.ext
      ext x y
      rfl
  map_add' u₁ u₂ := by
    obtain ⟨ω₁, rfl⟩ := mkH2_surjective k (L ⧸ N) (invariants k N M) u₁
    obtain ⟨ω₂, rfl⟩ := mkH2_surjective k (L ⧸ N) (invariants k N M) u₂
    change mkH2 k L M (inf2Z2 N (ω₁ + ω₂)) =
      mkH2 k L M (inf2Z2 N ω₁) + mkH2 k L M (inf2Z2 N ω₂)
    rw [LinearMap.map_add, LinearMap.map_add]
  map_smul' r u := by
    obtain ⟨ω, rfl⟩ := mkH2_surjective k (L ⧸ N) (invariants k N M) u
    change mkH2 k L M (inf2Z2 N (r • ω)) = r • mkH2 k L M (inf2Z2 N ω)
    rw [LinearMap.map_smul, LinearMap.map_smul]

@[simp]
lemma inf2_mkH2 (ω : Z2 k (L ⧸ N) (invariants k N M)) :
    inf2 N (mkH2 k (L ⧸ N) (invariants k N M) ω) = mkH2 k L M (inf2Z2 N ω) := rfl

/-! #### 2.4: Exactness at `H¹(L ⧸ N, M^N)` and `H¹(L, M)` (no section needed) -/

/-- Exactness at the first term: `inf¹ : H¹(L ⧸ N, M^N) → H¹(L, M)` is injective. -/
theorem inf1_injective : Function.Injective (inf1 N (M := M)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  obtain ⟨f, rfl⟩ := mkH1_surjective k (L ⧸ N) (invariants k N M) c
  rw [LinearMap.mem_ker, inf1_mkH1, mkH1_eq_zero_iff] at hc
  rcases hc with ⟨m, hm⟩
  have hmN : m ∈ invariants k N M := by
    rw [mem_invariants_iff]
    intro n
    have h0 := hm (n : L)
    have hq : N.mkQ (n : L) = 0 := N.mkQ_eq_zero.mpr n.property
    change (f.val (N.mkQ (n : L)) : M) = ⁅(n : L), m⁆ at h0
    rw [hq, map_zero] at h0
    simpa [LieIdeal.coe_bracket_of_module] using h0.symm
  rw [mkH1_eq_zero_iff]
  refine ⟨⟨m, hmN⟩, fun q => ?_⟩
  obtain ⟨x, rfl⟩ := N.surjective_mkQ q
  apply Subtype.ext
  exact hm x

/-- Exactness at the second term: `ker (res¹) = range (inf¹)`. -/
theorem ker_res1_eq_range_inf1 :
    LinearMap.ker (res1 N (M := M)) = LinearMap.range (inf1 N (M := M)) := by
  apply le_antisymm
  · intro c hc
    obtain ⟨f, rfl⟩ := mkH1_surjective k L M c
    rw [LinearMap.mem_ker] at hc
    have hres : mkH1 k N M (res1Z1 N f) = 0 := congr_arg Subtype.val hc
    rw [mkH1_eq_zero_iff] at hres
    rcases hres with ⟨m, hm⟩
    set f' : CE1 k L M := f.val - d0 k L M m
    have hf'_Z1 : f' ∈ Z1 k L M :=
      sub_mem f.property (B1_le_Z1 k L M ⟨m, rfl⟩)
    have hf'_N : ∀ n : N, f' (n : L) = 0 := fun n => by
      simp only [f', LinearMap.sub_apply, d0_apply]
      have hn : f.val (n : L) = ⁅(n : L), m⁆ := by
        simpa [res1Z1, res1Cochain_apply, LieIdeal.coe_bracket_of_module] using hm n
      rw [hn, sub_self]
    have hf'_inv : ∀ x : L, f' x ∈ invariants k N M := by
      intro x
      rw [mem_invariants_iff]
      intro n
      have hcoc := (mem_Z1_iff k L M).mp hf'_Z1 x (n : L)
      have h1 : f' (n : L) = 0 := hf'_N n
      have h2 : f' ⁅x, (n : L)⁆ = 0 := hf'_N ⟨⁅x, (n : L)⁆, N.lie_mem n.property⟩
      rw [h1, h2, lie_zero, zero_sub] at hcoc
      have : ⁅(n : L), f' x⁆ = 0 := neg_eq_zero.mp hcoc.symm
      simpa [LieIdeal.coe_bracket_of_module] using this
    let g0 : (L ⧸ N) →ₗ[k] M :=
      N.toSubmodule.liftQ f' fun x hx => LinearMap.mem_ker.mpr (hf'_N ⟨x, hx⟩)
    let g : CE1 k (L ⧸ N) (invariants k N M) :=
      g0.codRestrict (invariants k N M).toSubmodule fun q => by
        induction q using Submodule.Quotient.induction_on with | H x =>
        exact hf'_inv x
    have hg_Z1 : g ∈ Z1 k (L ⧸ N) (invariants k N M) := by
      rw [mem_Z1_iff]
      intro q₁ q₂
      obtain ⟨x₁, rfl⟩ := N.surjective_mkQ q₁
      obtain ⟨x₂, rfl⟩ := N.surjective_mkQ q₂
      apply Subtype.ext
      rw [← LieHom.map_lie, LieSubmodule.coe_sub, coe_bracket_mkQ_invariants,
        coe_bracket_mkQ_invariants]
      exact (mem_Z1_iff k L M).mp hf'_Z1 x₁ x₂
    refine ⟨mkH1 k (L ⧸ N) (invariants k N M) ⟨g, hg_Z1⟩, ?_⟩
    rw [inf1_mkH1, mkH1_eq_iff]
    refine ⟨-m, fun x => ?_⟩
    change f' x - f.val x = ⁅x, -m⁆
    simp [f', lie_neg]
  · rintro _ ⟨d, rfl⟩
    obtain ⟨g, rfl⟩ := mkH1_surjective k (L ⧸ N) (invariants k N M) d
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change (res1 N (inf1 N (mkH1 k (L ⧸ N) (invariants k N M) g)) : H1 k N M) = 0
    rw [inf1_mkH1, coe_res1_mkH1, mkH1_eq_zero_iff]
    refine ⟨0, fun n => ?_⟩
    change (g.val (N.mkQ (n : L)) : M) = ⁅n, (0 : M)⁆
    rw [N.mkQ_eq_zero.mpr n.property, map_zero, lie_zero]
    rfl

/-- Ideal–quotient vanishing criterion (Paper X Lemma 10.7): if `H¹(N, M) = 0` and
`H¹(L ⧸ N, M^N) = 0`, then `H¹(L, M) = 0`. Holds over any commutative ring `k` without
requiring a splitting of `L → L ⧸ N`. -/
theorem h1_eq_bot_of_ideal_quotient
    [Subsingleton (H1 k N M)] [Subsingleton (H1 k (L ⧸ N) (invariants k N M))] :
    Subsingleton (H1 k L M) := by
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ c : H1 k L M, c = 0 := fun c => by
    have hker : c ∈ LinearMap.ker (res1 N (M := M)) := by
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ _
    rw [ker_res1_eq_range_inf1 N] at hker
    rcases hker with ⟨d, rfl⟩
    rw [Subsingleton.elim d 0, map_zero]
  rw [hzero a, hzero b]

/-! #### 2.5: Transgression map and full 5-term exact sequence -/

/-- A 1-cochain `F : CE¹(L, M)` whose coboundary `d1 F` vanishes on `N` descends uniquely to a
2-cocycle `τ ∈ Z²(L ⧸ N, M^N)` satisfying `inf2Cochain τ = d1 F`. -/
def descendedCocycle (F : CE1 k L M) (hF : ∀ (x : L) (n : N), d1 k L M F x (n : L) = 0) :
    Z2 k (L ⧸ N) (invariants k N M) := by
  have hF_left : ∀ (n : N) (y : L), d1 k L M F (n : L) y = 0 := fun n y => by
    rw [← twoCochain_skew (d1 k L M F) y (n : L), hF y n, neg_zero]
  have hF_inv : ∀ x y : L, d1 k L M F x y ∈ invariants k N M := by
    intro x y
    rw [mem_invariants_iff]
    intro n
    have hd2 := LinearMap.congr_fun (d2_comp_d1 k L M) F
    have h0 := congr_arg (fun T : CE3 k L M => T.val (n : L) x y) hd2
    change ⁅(n : L), d1 k L M F x y⁆ - ⁅x, d1 k L M F (n : L) y⁆ +
      ⁅y, d1 k L M F (n : L) x⁆ - d1 k L M F ⁅(n : L), x⁆ y +
      d1 k L M F ⁅(n : L), y⁆ x - d1 k L M F ⁅x, y⁆ (n : L) = 0 at h0
    have h1 : d1 k L M F (n : L) y = 0 := hF_left n y
    have h2 : d1 k L M F (n : L) x = 0 := hF_left n x
    have h3 : d1 k L M F ⁅(n : L), x⁆ y = 0 :=
      hF_left ⟨⁅(n : L), x⁆, lie_mem_left k L N n x n.property⟩ y
    have h4 : d1 k L M F ⁅(n : L), y⁆ x = 0 :=
      hF_left ⟨⁅(n : L), y⁆, lie_mem_left k L N n y n.property⟩ x
    have h5 : d1 k L M F ⁅x, y⁆ (n : L) = 0 := hF ⁅x, y⁆ n
    rw [h1, h2, h3, h4, h5] at h0
    simp only [lie_zero, sub_zero, add_zero] at h0
    simpa [LieIdeal.coe_bracket_of_module] using h0
  let liftInner (x : L) : (L ⧸ N) →ₗ[k] invariants k N M :=
    (N.toSubmodule.liftQ (d1 k L M F x)
      fun y hy => LinearMap.mem_ker.mpr (hF x ⟨y, hy⟩)).codRestrict
      (invariants k N M).toSubmodule fun q => by
        induction q using Submodule.Quotient.induction_on with | H y =>
        exact hF_inv x y
  let raw : (L ⧸ N) →ₗ[k] (L ⧸ N) →ₗ[k] invariants k N M :=
    N.toSubmodule.liftQ
      { toFun := liftInner
        map_add' := fun x₁ x₂ => by
          ext q
          induction q using Submodule.Quotient.induction_on with | H y =>
          change d1 k L M F (x₁ + x₂) y = d1 k L M F x₁ y + d1 k L M F x₂ y
          simp [map_add]
        map_smul' := fun r x => by
          ext q
          induction q using Submodule.Quotient.induction_on with | H y =>
          change d1 k L M F (r • x) y = r • d1 k L M F x y
          simp [map_smul] }
      fun x hx => by
        rw [LinearMap.mem_ker]
        ext q
        induction q using Submodule.Quotient.induction_on with | H y =>
        change d1 k L M F x y = 0
        exact hF_left ⟨x, hx⟩ y
  let τ : CE2 k (L ⧸ N) (invariants k N M) :=
    { val := raw
      property := fun q => by
        induction q using Submodule.Quotient.induction_on with | H x =>
        apply Subtype.ext
        change d1 k L M F x x = 0
        exact twoCochain_alt (d1 k L M F) x }
  refine ⟨τ, ?_⟩
  rw [mem_Z2_iff]
  intro q₁ q₂ q₃
  obtain ⟨x, rfl⟩ := N.surjective_mkQ q₁
  obtain ⟨y, rfl⟩ := N.surjective_mkQ q₂
  obtain ⟨z, rfl⟩ := N.surjective_mkQ q₃
  apply Subtype.ext
  have hd2 := LinearMap.congr_fun (d2_comp_d1 k L M) F
  have h0 := congr_arg (fun T : CE3 k L M => T.val x y z) hd2
  change ⁅x, d1 k L M F y z⁆ - ⁅y, d1 k L M F x z⁆ + ⁅z, d1 k L M F x y⁆ -
    d1 k L M F ⁅x, y⁆ z + d1 k L M F ⁅x, z⁆ y - d1 k L M F ⁅y, z⁆ x = 0 at h0
  simp only [LieSubmodule.coe_sub, LieSubmodule.coe_add, LieSubmodule.coe_zero,
    coe_bracket_mkQ_invariants, ← LieHom.map_lie]
  exact h0

@[simp]
lemma coe_descendedCocycle_mkQ (F : CE1 k L M)
    (hF : ∀ (x : L) (n : N), d1 k L M F x (n : L) = 0) (x y : L) :
    ((descendedCocycle N F hF).val (N.mkQ x) (N.mkQ y) : M) = d1 k L M F x y := rfl

lemma inf2Cochain_descendedCocycle (F : CE1 k L M)
    (hF : ∀ (x : L) (n : N), d1 k L M F x (n : L) = 0) :
    inf2Cochain N (descendedCocycle N F hF).val = d1 k L M F := by
  apply Subtype.ext
  ext x y
  rfl

/-- Two extensions `F₁, F₂ : CE¹(L, M)` whose restrictions to `N` lie in the same cohomology class
in `H¹(N, M)` induce the same cohomology class in `H²(L ⧸ N, M^N)`. -/
theorem mkH2_descendedCocycle_eq (F₁ F₂ : CE1 k L M)
    (hF₁ : ∀ (x : L) (n : N), d1 k L M F₁ x (n : L) = 0)
    (hF₂ : ∀ (x : L) (n : N), d1 k L M F₂ x (n : L) = 0)
    (hres : ∃ m : M, ∀ n : N, F₁ (n : L) - F₂ (n : L) = ⁅(n : L), m⁆) :
    mkH2 k (L ⧸ N) (invariants k N M) (descendedCocycle N F₁ hF₁) =
      mkH2 k (L ⧸ N) (invariants k N M) (descendedCocycle N F₂ hF₂) := by
  rcases hres with ⟨m, hm⟩
  set G : CE1 k L M := F₁ - F₂ - d0 k L M m
  have hG_N : ∀ n : N, G (n : L) = 0 := fun n => by
    simp [G, hm n, d0_apply]
  have hd1G : d1 k L M G = d1 k L M F₁ - d1 k L M F₂ := by
    have h0 : d1 k L M (d0 k L M m) = 0 := by
      simpa using LinearMap.congr_fun (d1_comp_d0 k L M) m
    simp [G, map_sub, h0]
  have hG_inv : ∀ x : L, G x ∈ invariants k N M := by
    intro x
    rw [mem_invariants_iff]
    intro n
    have hxn : d1 k L M G x (n : L) = 0 := by
      rw [hd1G]
      change d1 k L M F₁ x (n : L) - d1 k L M F₂ x (n : L) = 0
      rw [hF₁ x n, hF₂ x n, sub_self]
    rw [d1_apply] at hxn
    have h1 : G (n : L) = 0 := hG_N n
    have h2 : G ⁅x, (n : L)⁆ = 0 := hG_N ⟨⁅x, (n : L)⁆, N.lie_mem n.property⟩
    rw [h1, h2, lie_zero, zero_sub, sub_zero] at hxn
    have : ⁅(n : L), G x⁆ = 0 := neg_eq_zero.mp hxn
    simpa [LieIdeal.coe_bracket_of_module] using this
  let g0 : (L ⧸ N) →ₗ[k] M :=
    N.toSubmodule.liftQ G fun x hx => LinearMap.mem_ker.mpr (hG_N ⟨x, hx⟩)
  let g : CE1 k (L ⧸ N) (invariants k N M) :=
    g0.codRestrict (invariants k N M).toSubmodule fun q => by
      induction q using Submodule.Quotient.induction_on with | H x =>
      exact hG_inv x
  rw [mkH2_eq_iff]
  refine ⟨g, ?_⟩
  apply Subtype.ext
  ext q₁ q₂
  obtain ⟨x, rfl⟩ := N.surjective_mkQ q₁
  obtain ⟨y, rfl⟩ := N.surjective_mkQ q₂
  have h := congr_arg (fun ω : CE2 k L M => ω x y) hd1G
  change ((d1 k (L ⧸ N) (invariants k N M) g (N.mkQ x) (N.mkQ y) : invariants k N M) : M) =
    (((descendedCocycle N F₁ hF₁).val (N.mkQ x) (N.mkQ y) : invariants k N M) : M) -
      (((descendedCocycle N F₂ hF₂).val (N.mkQ x) (N.mkQ y) : invariants k N M) : M)
  rw [d1_apply, ← LieHom.map_lie]
  simp only [LieSubmodule.coe_sub, coe_bracket_mkQ_invariants, coe_descendedCocycle_mkQ]
  exact h

/-- Given a `k`-linear section `s : L ⧸ N →ₗ[k] L` of `N.mkQ` and a linear coboundary lift
`α : L ⧸ N →ₗ[k] M` witnessing `Q`-invariance of `f ∈ Z¹(N, M)`, constructs the extension
`F(x) = f(x - s(π x)) + α(π x)` whose coboundary vanishes on `N`. -/
def extensionOfSection (s : (L ⧸ N) →ₗ[k] L) (hs : ∀ q, N.mkQ (s q) = q)
    (f : Z1 k N M) (α : (L ⧸ N) →ₗ[k] M)
    (hα : ∀ (q : L ⧸ N) (n : N), ⁅s q, f.val n⁆ - f.val ⁅s q, n⁆ = ⁅(n : L), α q⁆) :
    { F : CE1 k L M //
      (∀ n : N, F (n : L) = f.val n) ∧
      (∀ (x : L) (n : N), d1 k L M F x (n : L) = 0) ∧
      (∀ q : L ⧸ N, F (s q) = α q) } := by
  let projN : L →ₗ[k] N :=
    (LinearMap.id - s.comp N.mkQ.toLinearMap).codRestrict N.toSubmodule fun x => by
      change x - s (N.mkQ x) ∈ N
      rw [← N.mkQ_eq_zero, map_sub, hs, sub_self]
  let F : CE1 k L M := f.val.comp projN + α.comp N.mkQ.toLinearMap
  have hFN : ∀ n : N, F (n : L) = f.val n := fun n => by
    have hq : N.mkQ (n : L) = 0 := N.mkQ_eq_zero.mpr n.property
    have hp : projN (n : L) = n := by
      apply Subtype.ext
      change (n : L) - s (N.mkQ (n : L)) = (n : L)
      simp [hq]
    simp [F, hp, hq]
  have hFs : ∀ q : L ⧸ N, F (s q) = α q := fun q => by
    have hp : projN (s q) = 0 := by
      apply Subtype.ext
      change s q - s (N.mkQ (s q)) = 0
      simp [hs q]
    simp [F, hp, hs q]
  refine ⟨F, hFN, ?_, hFs⟩
  intro x n
  have hdecomp : x = s (N.mkQ x) + (projN x : L) := by
    change x = s (N.mkQ x) + (x - s (N.mkQ x))
    abel
  have hF_sq : d1 k L M F (s (N.mkQ x)) (n : L) = 0 := by
    rw [d1_apply, hFN n, hFs (N.mkQ x)]
    have hbr : F ⁅s (N.mkQ x), (n : L)⁆ = f.val ⁅s (N.mkQ x), n⁆ :=
      hFN ⟨⁅s (N.mkQ x), (n : L)⁆, N.lie_mem n.property⟩
    rw [hbr]
    have h := hα (N.mkQ x) n
    rw [← sub_eq_zero] at h
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
  have hF_pn : d1 k L M F (projN x : L) (n : L) = 0 := by
    rw [d1_apply, hFN (projN x), hFN n]
    have hbr : F ⁅(projN x : L), (n : L)⁆ = f.val ⁅projN x, n⁆ :=
      hFN ⟨⁅(projN x : L), (n : L)⁆, N.lie_mem n.property⟩
    rw [hbr, (mem_Z1_iff k N M).mp f.property (projN x) n]
    simp [LieIdeal.coe_bracket_of_module]
  rw [hdecomp, map_add, LinearMap.add_apply, hF_sq, hF_pn, add_zero]

/-- When `L ⧸ N` is projective over `k` (automatic over a field), every `Q`-invariant class
`c ∈ H¹(N, M)^(L ⧸ N)` admits an extension `F : CE¹(L, M)` whose restriction to `N` represents
`c` and whose coboundary `d1 F` vanishes on `N`. -/
theorem exists_extension_of_invariants [Module.Projective k (L ⧸ N)]
    (c : invariants k (L ⧸ N) (H1 k N M)) :
    ∃ (f : Z1 k N M) (F : CE1 k L M),
      mkH1 k N M f = c.val ∧
      (∀ n : N, F (n : L) = f.val n) ∧
      (∀ (x : L) (n : N), d1 k L M F x (n : L) = 0) := by
  obtain ⟨f, hf⟩ := mkH1_surjective k N M c.val
  have hsurj : Function.Surjective N.mkQ.toLinearMap := N.surjective_mkQ
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N.mkQ.toLinearMap LinearMap.id hsurj
  have hs_apply : ∀ q, N.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  have hinv : ∀ q : L ⧸ N, ⁅s q, f.val⁆ ∈ B1 k N M := fun q => by
    have hq := (mem_invariants_H1_iff N f).mp (hf.symm ▸ c.property) (s q)
    rw [mem_B1_iff]
    simpa [lie_CE1_apply, LieIdeal.coe_bracket_of_module] using hq
  let ψ : (L ⧸ N) →ₗ[k] B1 k N M :=
    { toFun := fun q => ⟨⁅s q, f.val⁆, hinv q⟩
      map_add' := fun q₁ q₂ => Subtype.ext (by simp [map_add, add_lie])
      map_smul' := fun r q => Subtype.ext (by simp [map_smul, smul_lie]) }
  let d0Onto : M →ₗ[k] B1 k N M := (d0 k N M).rangeRestrict
  have hd0_surj : Function.Surjective d0Onto := LinearMap.surjective_rangeRestrict _
  obtain ⟨α, hα⟩ := Module.projective_lifting_property d0Onto ψ hd0_surj
  have hα_apply : ∀ (q : L ⧸ N) (n : N),
      ⁅s q, f.val n⁆ - f.val ⁅s q, n⁆ = ⁅(n : L), α q⁆ := fun q n => by
    have h := congr_arg (fun b : B1 k N M => b.val n) (LinearMap.congr_fun hα q)
    change d0 k N M (α q) n = ⁅s q, f.val n⁆ - f.val ⁅s q, n⁆ at h
    rw [d0_apply, LieIdeal.coe_bracket_of_module] at h
    exact h.symm
  obtain ⟨F, hFN, hFd1, _⟩ := extensionOfSection N s hs_apply f α hα_apply
  exact ⟨f, F, hf, hFN, hFd1⟩

/-- The transgression map `H¹(N, M)^(L ⧸ N) → H²(L ⧸ N, M^N)` in the 5-term Hochschild–Serre
exact sequence, defined whenever `L ⧸ N` is projective over `k` (automatic over a field). -/
noncomputable def transgression [Module.Projective k (L ⧸ N)] :
    invariants k (L ⧸ N) (H1 k N M) →ₗ[k] H2 k (L ⧸ N) (invariants k N M) := by
  let toFun : invariants k (L ⧸ N) (H1 k N M) → H2 k (L ⧸ N) (invariants k N M) := fun c =>
    let h := exists_extension_of_invariants N c
    let F := (h.choose_spec).choose
    let hFd1 := (h.choose_spec).choose_spec.2.2
    mkH2 k (L ⧸ N) (invariants k N M) (descendedCocycle N F hFd1)
  have hchar : ∀ (c : invariants k (L ⧸ N) (H1 k N M)) (f : Z1 k N M) (F : CE1 k L M)
      (_hfc : mkH1 k N M f = c.val)
      (hFN : ∀ n : N, F (n : L) = f.val n)
      (hFd1 : ∀ (x : L) (n : N), d1 k L M F x (n : L) = 0),
      toFun c = mkH2 k (L ⧸ N) (invariants k N M) (descendedCocycle N F hFd1) := by
    intro c f F hfc hFN hFd1
    dsimp only [toFun]
    set h := exists_extension_of_invariants N c
    set f₀ := h.choose
    set F₀ := h.choose_spec.choose
    have hf₀ : mkH1 k N M f₀ = c.val := h.choose_spec.choose_spec.1
    have hF₀N : ∀ n : N, F₀ (n : L) = f₀.val n := h.choose_spec.choose_spec.2.1
    have hF₀d1 : ∀ (x : L) (n : N), d1 k L M F₀ x (n : L) = 0 := h.choose_spec.choose_spec.2.2
    have hsame : mkH1 k N M f₀ = mkH1 k N M f := hf₀.trans hfc.symm
    rw [mkH1_eq_iff] at hsame
    rcases hsame with ⟨m, hm⟩
    exact mkH2_descendedCocycle_eq N F₀ F hF₀d1 hFd1
      ⟨m, fun n => by simpa [hF₀N n, hFN n, LieIdeal.coe_bracket_of_module] using hm n⟩
  refine
    { toFun := toFun
      map_add' := fun c₁ c₂ => ?_
      map_smul' := fun r c => ?_ }
  · obtain ⟨f₁, F₁, hf₁, hF₁N, hF₁d1⟩ := exists_extension_of_invariants N c₁
    obtain ⟨f₂, F₂, hf₂, hF₂N, hF₂d1⟩ := exists_extension_of_invariants N c₂
    have hadd_d1 : ∀ (x : L) (n : N), d1 k L M (F₁ + F₂) x (n : L) = 0 := fun x n => by
      simp [map_add, hF₁d1 x n, hF₂d1 x n]
    rw [hchar c₁ f₁ F₁ hf₁ hF₁N hF₁d1, hchar c₂ f₂ F₂ hf₂ hF₂N hF₂d1,
      hchar (c₁ + c₂) (f₁ + f₂) (F₁ + F₂) (by simp [hf₁, hf₂])
        (fun n => by simp [hF₁N n, hF₂N n]) hadd_d1,
      ← map_add]
    congr 1
    apply Subtype.ext; apply Subtype.ext
    ext q₁ q₂
    induction q₁ using Submodule.Quotient.induction_on with | H x =>
    induction q₂ using Submodule.Quotient.induction_on with | H y =>
    change d1 k L M (F₁ + F₂) x y = d1 k L M F₁ x y + d1 k L M F₂ x y
    simp [map_add]
  · obtain ⟨f, F, hf, hFN, hFd1⟩ := exists_extension_of_invariants N c
    have hsmul_d1 : ∀ (x : L) (n : N), d1 k L M (r • F) x (n : L) = 0 := fun x n => by
      simp [map_smul, hFd1 x n]
    rw [hchar c f F hf hFN hFd1,
      hchar (r • c) (r • f) (r • F) (by simp [hf])
        (fun n => by simp [hFN n]) hsmul_d1,
      RingHom.id_apply, ← map_smul]
    congr 1
    apply Subtype.ext; apply Subtype.ext
    ext q₁ q₂
    induction q₁ using Submodule.Quotient.induction_on with | H x =>
    induction q₂ using Submodule.Quotient.induction_on with | H y =>
    change d1 k L M (r • F) x y = r • d1 k L M F x y
    simp [map_smul]

/-- Characterization of `transgression` via any extension `F : CE¹(L, M)` of a representative `f`
with `d1 F` vanishing on `N`. -/
theorem transgression_eq_mkH2_descendedCocycle [Module.Projective k (L ⧸ N)]
    (c : invariants k (L ⧸ N) (H1 k N M)) (f : Z1 k N M) (F : CE1 k L M)
    (hfc : mkH1 k N M f = c.val)
    (hFN : ∀ n : N, F (n : L) = f.val n)
    (hFd1 : ∀ (x : L) (n : N), d1 k L M F x (n : L) = 0) :
    transgression N c = mkH2 k (L ⧸ N) (invariants k N M) (descendedCocycle N F hFd1) := by
  dsimp only [transgression, LinearMap.coe_mk, AddHom.coe_mk]
  set h := exists_extension_of_invariants N c
  set f₀ := h.choose
  set F₀ := h.choose_spec.choose
  have hf₀ : mkH1 k N M f₀ = c.val := h.choose_spec.choose_spec.1
  have hF₀N : ∀ n : N, F₀ (n : L) = f₀.val n := h.choose_spec.choose_spec.2.1
  have hF₀d1 : ∀ (x : L) (n : N), d1 k L M F₀ x (n : L) = 0 := h.choose_spec.choose_spec.2.2
  have hsame : mkH1 k N M f₀ = mkH1 k N M f := hf₀.trans hfc.symm
  rw [mkH1_eq_iff] at hsame
  rcases hsame with ⟨m, hm⟩
  exact mkH2_descendedCocycle_eq N F₀ F hF₀d1 hFd1
    ⟨m, fun n => by simpa [hF₀N n, hFN n, LieIdeal.coe_bracket_of_module] using hm n⟩

/-- Explicit section formula for the transgression map: given a `k`-linear section
`s : L ⧸ N →ₗ[k] L` and coboundary lift `α : L ⧸ N →ₗ[k] M`, `transgression c` is represented by
`τ(q₁, q₂) = ⁅s q₁, α q₂⁆ - ⁅s q₂, α q₁⁆ - α ⁅q₁, q₂⁆ - f(⁅s q₁, s q₂⁆ - s ⁅q₁, q₂⁆)`. -/
theorem transgression_mkH1_of_section [Module.Projective k (L ⧸ N)]
    (s : (L ⧸ N) →ₗ[k] L) (hs : ∀ q, N.mkQ (s q) = q)
    (f : Z1 k N M) (hf_inv : mkH1 k N M f ∈ invariants k (L ⧸ N) (H1 k N M))
    (α : (L ⧸ N) →ₗ[k] M)
    (hα : ∀ (q : L ⧸ N) (n : N), ⁅s q, f.val n⁆ - f.val ⁅s q, n⁆ = ⁅(n : L), α q⁆) :
    ∃ τ : Z2 k (L ⧸ N) (invariants k N M),
      transgression N ⟨mkH1 k N M f, hf_inv⟩ = mkH2 k (L ⧸ N) (invariants k N M) τ ∧
      ∀ q₁ q₂ : L ⧸ N,
        (τ.val q₁ q₂ : M) =
          ⁅s q₁, α q₂⁆ - ⁅s q₂, α q₁⁆ - α ⁅q₁, q₂⁆ -
            f.val ⟨⁅s q₁, s q₂⁆ - s ⁅q₁, q₂⁆, by
              rw [← N.mkQ_eq_zero, map_sub, LieHom.map_lie, hs, hs, hs, sub_self]⟩ := by
  obtain ⟨F, hFN, hFd1, hFs⟩ := extensionOfSection N s hs f α hα
  refine ⟨descendedCocycle N F hFd1,
    transgression_eq_mkH2_descendedCocycle N ⟨mkH1 k N M f, hf_inv⟩ f F rfl hFN hFd1,
    fun q₁ q₂ => ?_⟩
  have hq₁ : N.mkQ (s q₁) = q₁ := hs q₁
  have hq₂ : N.mkQ (s q₂) = q₂ := hs q₂
  conv_lhs => rw [← hq₁, ← hq₂]
  rw [coe_descendedCocycle_mkQ N F hFd1 (s q₁) (s q₂), d1_apply, hFs q₁, hFs q₂]
  have hcurv : ⁅s q₁, s q₂⁆ - s ⁅q₁, q₂⁆ ∈ N := by
    rw [← N.mkQ_eq_zero, map_sub, LieHom.map_lie, hs, hs, hs, sub_self]
  have hF_br : F ⁅s q₁, s q₂⁆ =
      α ⁅q₁, q₂⁆ + f.val ⟨⁅s q₁, s q₂⁆ - s ⁅q₁, q₂⁆, hcurv⟩ := by
    have hsplit : ⁅s q₁, s q₂⁆ = s ⁅q₁, q₂⁆ + (⟨⁅s q₁, s q₂⁆ - s ⁅q₁, q₂⁆, hcurv⟩ : N) := by
      simp
    conv_lhs => rw [hsplit]
    rw [map_add, hFs ⁅q₁, q₂⁆, hFN ⟨⁅s q₁, s q₂⁆ - s ⁅q₁, q₂⁆, hcurv⟩]
  rw [hF_br, sub_add_eq_sub_sub]

/-- Exactness at the third term: `ker (transgression) = range (res¹)`. -/
theorem ker_transgression_eq_range_res1 [Module.Projective k (L ⧸ N)] :
    LinearMap.ker (transgression N (M := M)) = LinearMap.range (res1 N (M := M)) := by
  apply le_antisymm
  · intro c hc
    rw [LinearMap.mem_ker] at hc
    obtain ⟨f, F, hfc, hFN, hFd1⟩ := exists_extension_of_invariants N c
    rw [transgression_eq_mkH2_descendedCocycle N c f F hfc hFN hFd1, mkH2_eq_zero_iff] at hc
    rcases hc with ⟨g, hg⟩
    set F' : CE1 k L M := F - inf1Cochain N g
    have hF'_Z1 : F' ∈ Z1 k L M := by
      rw [Z1, LinearMap.mem_ker, map_sub]
      rw [← inf2Cochain_d1 N g, hg, inf2Cochain_descendedCocycle N F hFd1, sub_self]
    refine ⟨mkH1 k L M ⟨F', hF'_Z1⟩, ?_⟩
    apply Subtype.ext
    rw [coe_res1_mkH1, ← hfc]
    congr 1
    apply Subtype.ext
    ext n
    change F (n : L) - (g (N.mkQ (n : L)) : M) = f.val n
    rw [hFN n, N.mkQ_eq_zero.mpr n.property, map_zero, Submodule.coe_zero, sub_zero]
  · rintro _ ⟨a, rfl⟩
    obtain ⟨F, rfl⟩ := mkH1_surjective k L M a
    rw [LinearMap.mem_ker]
    have hFd1 : ∀ (x : L) (n : N), d1 k L M F.val x (n : L) = 0 := fun x n => by
      have h0 : d1 k L M F.val = 0 := F.property
      rw [h0]
      rfl
    rw [transgression_eq_mkH2_descendedCocycle N (res1 N (mkH1 k L M F)) (res1Z1 N F) F.val rfl
      (fun _ => rfl) hFd1, mkH2_eq_zero_iff]
    refine ⟨0, ?_⟩
    apply Subtype.ext
    ext q₁ q₂
    obtain ⟨x, rfl⟩ := N.surjective_mkQ q₁
    obtain ⟨y, rfl⟩ := N.surjective_mkQ q₂
    have h0 : d1 k L M F.val = 0 := F.property
    change ((d1 k (L ⧸ N) (invariants k N M) 0 (N.mkQ x) (N.mkQ y) : invariants k N M) : M) =
      (((descendedCocycle N F.val hFd1).val (N.mkQ x) (N.mkQ y) : invariants k N M) : M)
    rw [map_zero, coe_descendedCocycle_mkQ, h0]
    rfl

/-- Exactness at the fourth term: `ker (inf²) = range (transgression)`. -/
theorem ker_inf2_eq_range_transgression [Module.Projective k (L ⧸ N)] :
    LinearMap.ker (inf2 N (M := M)) = LinearMap.range (transgression N (M := M)) := by
  apply le_antisymm
  · intro u hu
    obtain ⟨ω, rfl⟩ := mkH2_surjective k (L ⧸ N) (invariants k N M) u
    rw [LinearMap.mem_ker, inf2_mkH2, mkH2_eq_zero_iff] at hu
    rcases hu with ⟨F, hF⟩
    change d1 k L M F = inf2Cochain N ω.val at hF
    have hFd1 : ∀ (x : L) (n : N), d1 k L M F x (n : L) = 0 := fun x n => by
      rw [hF, inf2Cochain_apply, N.mkQ_eq_zero.mpr n.property, map_zero, Submodule.coe_zero]
    have hf_Z1 : res1Cochain N F ∈ Z1 k N M := by
      rw [mem_Z1_iff]
      intro a b
      have h0 := hFd1 (a : L) b
      rw [d1_apply] at h0
      have hsub := sub_eq_zero.mp h0
      simpa [res1Cochain_apply, LieIdeal.coe_bracket_of_module] using hsub.symm
    let f : Z1 k N M := ⟨res1Cochain N F, hf_Z1⟩
    have hf_inv : mkH1 k N M f ∈ invariants k (L ⧸ N) (H1 k N M) := by
      rw [mem_invariants_H1_iff]
      intro x
      refine ⟨F x, fun n => ?_⟩
      have h0 := hFd1 x n
      rw [d1_apply] at h0
      change ⁅x, F (n : L)⁆ - F ⁅x, (n : L)⁆ = ⁅(n : L), F x⁆
      have h1 : ⁅x, F (n : L)⁆ - ⁅(n : L), F x⁆ - F ⁅x, (n : L)⁆ = 0 := h0
      rw [← sub_eq_zero]
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h1
    refine ⟨⟨mkH1 k N M f, hf_inv⟩, ?_⟩
    rw [transgression_eq_mkH2_descendedCocycle N ⟨mkH1 k N M f, hf_inv⟩ f F rfl (fun _ => rfl) hFd1]
    congr 1
    apply Subtype.ext; apply Subtype.ext
    ext q₁ q₂
    induction q₁ using Submodule.Quotient.induction_on with | H x =>
    induction q₂ using Submodule.Quotient.induction_on with | H y =>
    change d1 k L M F x y = (ω.val (N.mkQ x) (N.mkQ y) : M)
    rw [hF, inf2Cochain_apply]
  · rintro _ ⟨c, rfl⟩
    obtain ⟨f, F, hfc, hFN, hFd1⟩ := exists_extension_of_invariants N c
    rw [LinearMap.mem_ker, transgression_eq_mkH2_descendedCocycle N c f F hfc hFN hFd1,
      inf2_mkH2, mkH2_eq_zero_iff]
    exact ⟨F, (inf2Cochain_descendedCocycle N F hFd1).symm⟩

end IdealQuotient

/-! ### Section 3: Casimir coboundary lemma and Whitehead's first lemma for `sl₂` -/

section Casimir

variable {k L M ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
  [Fintype ι]

/-- The Casimir operator `m ↦ ∑ i, ⁅x i, ⁅y i, m⁆⁆` associated to a finite family of pairs
`(x i, y i)` in `L`. -/
def casimirOp (x y : ι → L) : M →ₗ[k] M where
  toFun m := ∑ i : ι, ⁅x i, ⁅y i, m⁆⁆
  map_add' m₁ m₂ := by simp [lie_add, Finset.sum_add_distrib]
  map_smul' r m := by simp [lie_smul, Finset.smul_sum]

@[simp]
lemma casimirOp_apply (x y : ι → L) (m : M) :
    casimirOp (k := k) x y m = ∑ i : ι, ⁅x i, ⁅y i, m⁆⁆ := rfl

/-- Universal Casimir 1-cocycle identity (requires no centrality or invariance assumptions):
for every 1-cocycle `f ∈ Z¹(L, M)` and every `z : L`,
`⁅z, ∑ i, ⁅x i, f (y i)⁆⁆ = casimirOp x y (f z) + ∑ i, (⁅⁅z, x i⁆, f (y i)⁆ + ⁅x i, f ⁅z, y i⁆⁆)`.
-/
theorem casimir_cocycle_identity (x y : ι → L) {f : CE1 k L M} (hf : f ∈ Z1 k L M) (z : L) :
    ⁅z, ∑ i : ι, ⁅x i, f (y i)⁆⁆ =
      casimirOp (k := k) x y (f z) +
        ∑ i : ι, (⁅⁅z, x i⁆, f (y i)⁆ + ⁅x i, f ⁅z, y i⁆⁆) := by
  rw [lie_sum, casimirOp_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcoc : ⁅z, f (y i)⁆ = f ⁅z, y i⁆ + ⁅y i, f z⁆ := by
    have h := (mem_Z1_iff k L M).mp hf z (y i)
    rw [h]
    abel
  rw [leibniz_lie, hcoc, lie_add]
  abel

/-- **Casimir coboundary lemma**: if the Killing-dual invariance sum vanishes on `f ∈ Z¹(L, M)`,
then `casimirOp x y (f z) = ⁅z, ∑ i, ⁅x i, f (y i)⁆⁆` for all `z : L`. -/
theorem casimir_coboundary_lemma (x y : ι → L) {f : CE1 k L M} (hf : f ∈ Z1 k L M)
    (hinv : ∀ z : L, ∑ i : ι, (⁅⁅z, x i⁆, f (y i)⁆ + ⁅x i, f ⁅z, y i⁆⁆) = 0) (z : L) :
    casimirOp (k := k) x y (f z) = ⁅z, ∑ i : ι, ⁅x i, f (y i)⁆⁆ := by
  rw [casimir_cocycle_identity x y hf z, hinv z, add_zero]

/-- Killing-dual invariance for all `g : L →ₗ[k] M` automatically implies that `casimirOp x y`
commutes with the `L`-action on `M`. -/
theorem casimirOp_lie_comm (x y : ι → L)
    (hinv : ∀ (g : L →ₗ[k] M) (z : L), ∑ i : ι, (⁅⁅z, x i⁆, g (y i)⁆ + ⁅x i, g ⁅z, y i⁆⁆) = 0)
    (z : L) (m : M) :
    ⁅z, casimirOp (k := k) x y m⁆ = casimirOp (k := k) x y ⁅z, m⁆ := by
  let g : L →ₗ[k] M := d0 k L M m
  have hg := hinv g z
  rw [← sub_eq_zero]
  have hdiff : ⁅z, casimirOp (k := k) x y m⁆ - casimirOp (k := k) x y ⁅z, m⁆ =
      ∑ i : ι, (⁅⁅z, x i⁆, g (y i)⁆ + ⁅x i, g ⁅z, y i⁆⁆) := by
    simp only [casimirOp_apply, lie_sum, ← Finset.sum_sub_distrib, g, d0_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [leibniz_lie z (x i), leibniz_lie z (y i), lie_add]
    abel
  rw [hdiff, hg]

/-- Any dual basis `(x, y)` for an invariant bilinear form `B : L →ₗ[k] L →ₗ[k] k` satisfies the
Killing-dual invariance identity for every linear map `g : L →ₗ[k] M`. -/
theorem killing_dual_invariance_of_dualBasis (B : L →ₗ[k] L →ₗ[k] k)
    (hB : ∀ z a b : L, B ⁅z, a⁆ b + B a ⁅z, b⁆ = 0)
    (x y : ι → L)
    (hx : ∀ a : L, ∑ i : ι, B a (y i) • x i = a)
    (hy : ∀ b : L, ∑ i : ι, B (x i) b • y i = b)
    (g : L →ₗ[k] M) (z : L) :
    ∑ i : ι, (⁅⁅z, x i⁆, g (y i)⁆ + ⁅x i, g ⁅z, y i⁆⁆) = 0 := by
  have h1 : ∑ i : ι, ⁅⁅z, x i⁆, g (y i)⁆ =
      ∑ j : ι, ∑ i : ι, B ⁅z, x i⁆ (y j) • ⁅x j, g (y i)⁆ := by
    calc ∑ i : ι, ⁅⁅z, x i⁆, g (y i)⁆
        = ∑ i : ι, ⁅∑ j : ι, B ⁅z, x i⁆ (y j) • x j, g (y i)⁆ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hx ⁅z, x i⁆]
      _ = ∑ i : ι, ∑ j : ι, B ⁅z, x i⁆ (y j) • ⁅x j, g (y i)⁆ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [sum_lie, smul_lie]
      _ = ∑ j : ι, ∑ i : ι, B ⁅z, x i⁆ (y j) • ⁅x j, g (y i)⁆ := Finset.sum_comm
  have h2 : ∑ j : ι, ⁅x j, g ⁅z, y j⁆⁆ =
      ∑ j : ι, ∑ i : ι, B (x i) ⁅z, y j⁆ • ⁅x j, g (y i)⁆ := by
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ⁅x j, g ⁅z, y j⁆⁆
        = ⁅x j, g (∑ i : ι, B (x i) ⁅z, y j⁆ • y i)⁆ := by rw [hy ⁅z, y j⁆]
      _ = ∑ i : ι, B (x i) ⁅z, y j⁆ • ⁅x j, g (y i)⁆ := by
          simp [map_sum, map_smul, lie_sum, lie_smul]
  rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← add_smul, hB z (x i) (y j), zero_smul]

/-- **Whitehead's first lemma (abstract Casimir criterion)**: if `casimirOp x y` is `L`-equivariant,
bijective on `M`, and satisfies the Killing-dual invariance identity on every 1-cocycle, then
`H¹(L, M) = 0`. -/
theorem subsingleton_H1_of_casimir_bijective (x y : ι → L)
    (hcomm : ∀ (z : L) (m : M), ⁅z, casimirOp (k := k) x y m⁆ = casimirOp (k := k) x y ⁅z, m⁆)
    (hinv : ∀ (f : CE1 k L M), f ∈ Z1 k L M →
      ∀ z : L, ∑ i : ι, (⁅⁅z, x i⁆, f (y i)⁆ + ⁅x i, f ⁅z, y i⁆⁆) = 0)
    (hbij : Function.Bijective (casimirOp (k := k) (M := M) x y)) :
    Subsingleton (H1 k L M) := by
  rw [subsingleton_H1_iff]
  intro f hf
  rw [mem_B1_iff]
  let e : M ≃ₗ[k] M := LinearEquiv.ofBijective (casimirOp (k := k) x y) hbij
  refine ⟨e.symm (∑ i : ι, ⁅x i, f (y i)⁆), fun z => ?_⟩
  apply hbij.1
  have h1 : casimirOp (k := k) x y (f z) = ⁅z, ∑ i : ι, ⁅x i, f (y i)⁆⁆ :=
    casimir_coboundary_lemma x y hf (hinv f hf) z
  have h2 : casimirOp (k := k) x y (e.symm (∑ i : ι, ⁅x i, f (y i)⁆)) =
      ∑ i : ι, ⁅x i, f (y i)⁆ := e.apply_symm_apply _
  rw [h1, ← hcomm z, h2]

end Casimir

/-! ### Section 4: Whitehead's first lemma for `sl₂` -/

section SL2

variable {k L M : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]

/-- The integral doubled Casimir operator of an `sl₂` triple `(h, e, f)` on an `L`-module `M`:
`C₂(m) = 2 • ⁅e, ⁅f, m⁆⁆ + 2 • ⁅f, ⁅e, m⁆⁆ + ⁅h, ⁅h, m⁆⁆`. No division by `2` is needed. -/
def sl2Casimir2 (h e f : L) : M →ₗ[k] M :=
  casimirOp (k := k) (![(2 : k) • e, (2 : k) • f, h] : Fin 3 → L) (![f, e, h] : Fin 3 → L)

lemma sl2Casimir2_apply (h e f : L) (m : M) :
    sl2Casimir2 (k := k) h e f m =
      (2 : k) • ⁅e, ⁅f, m⁆⁆ + (2 : k) • ⁅f, ⁅e, m⁆⁆ + ⁅h, ⁅h, m⁆⁆ := by
  simp [sl2Casimir2, casimirOp_apply, Fin.sum_univ_three, smul_lie]

/-- Killing-dual invariance for the doubled Casimir `C₂ = 2 e f + 2 f e + h²` of any triple
satisfying the `sl₂` relations `⁅e, f⁆ = h`, `⁅h, e⁆ = 2 • e`, `⁅h, f⁆ = -(2 • f)` and
spanning `L`. -/
theorem sl2_killing_dual_invariance {h e f : L}
    (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = 2 • e) (hhf : ⁅h, f⁆ = -(2 • f))
    (hspan : Submodule.span k ({e, f, h} : Set L) = ⊤)
    (g : L →ₗ[k] M) (z : L) :
    ∑ i : Fin 3,
      (⁅⁅z, (![(2 : k) • e, (2 : k) • f, h] : Fin 3 → L) i⁆, g ((![f, e, h] : Fin 3 → L) i)⁆ +
       ⁅(![(2 : k) • e, (2 : k) • f, h] : Fin 3 → L) i,
        g ⁅z, (![f, e, h] : Fin 3 → L) i⁆⁆) = 0 := by
  have hhe' : ⁅h, e⁆ = (2 : k) • e := by simpa [two_smul] using hhe
  have hhf' : ⁅h, f⁆ = -((2 : k) • f) := by simpa [two_smul] using hhf
  have hfe : ⁅f, e⁆ = -h := by rw [← lie_skew, hef]
  have heh : ⁅e, h⁆ = -((2 : k) • e) := by rw [← lie_skew, hhe']
  have hfh : ⁅f, h⁆ = (2 : k) • f := by rw [← lie_skew, hhf', neg_neg]
  let S : L →ₗ[k] M :=
    { toFun := fun u =>
        (2 : k) • ⁅⁅u, e⁆, g f⁆ + (2 : k) • ⁅e, g ⁅u, f⁆⁆ +
        (2 : k) • ⁅⁅u, f⁆, g e⁆ + (2 : k) • ⁅f, g ⁅u, e⁆⁆ +
        ⁅⁅u, h⁆, g h⁆ + ⁅h, g ⁅u, h⁆⁆
      map_add' := fun u₁ u₂ => by
        simp only [add_lie, map_add, lie_add, smul_add]
        abel
      map_smul' := fun r u => by
        simp only [smul_lie, map_smul, lie_smul, RingHom.id_apply, smul_add, smul_comm r (2 : k)] }
  have hSeq : ∀ u,
      ∑ i : Fin 3,
        (⁅⁅u, (![(2 : k) • e, (2 : k) • f, h] : Fin 3 → L) i⁆, g ((![f, e, h] : Fin 3 → L) i)⁆ +
         ⁅(![(2 : k) • e, (2 : k) • f, h] : Fin 3 → L) i,
          g ⁅u, (![f, e, h] : Fin 3 → L) i⁆⁆) = S u := fun u => by
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      lie_smul, smul_lie]
    abel
  rw [hSeq]
  have hz : z ∈ Submodule.span k ({e, f, h} : Set L) := hspan.symm ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ (map_zero S)
    (fun u v _ _ hu hv => by rw [map_add, hu, hv, add_zero])
    (fun r u _ hu => by rw [map_smul, hu, smul_zero]) hz
  intro u hu
  rcases hu with rfl | rfl | rfl
  · simp only [S, LinearMap.coe_mk, AddHom.coe_mk, lie_self, hef, heh,
      map_zero, map_neg, map_smul, lie_zero, zero_lie, lie_neg, neg_lie, smul_lie, lie_smul,
      smul_zero]
    abel
  · simp only [S, LinearMap.coe_mk, AddHom.coe_mk, lie_self, hfe, hfh,
      map_zero, map_neg, map_smul, lie_zero, zero_lie, lie_neg, neg_lie, smul_lie, lie_smul,
      smul_zero, smul_neg]
    abel
  · simp only [S, LinearMap.coe_mk, AddHom.coe_mk, lie_self, hhe', hhf',
      map_zero, map_neg, map_smul, lie_zero, zero_lie, lie_neg, neg_lie, smul_lie, lie_smul,
      smul_neg]
    abel

/-- The doubled `sl₂` Casimir `C₂` commutes with the `L`-action on every `L`-module `M`. -/
theorem sl2Casimir2_lie_comm {h e f : L}
    (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = 2 • e) (hhf : ⁅h, f⁆ = -(2 • f))
    (hspan : Submodule.span k ({e, f, h} : Set L) = ⊤) (z : L) (m : M) :
    ⁅z, sl2Casimir2 (k := k) h e f m⁆ = sl2Casimir2 (k := k) h e f ⁅z, m⁆ :=
  casimirOp_lie_comm _ _ (sl2_killing_dual_invariance hef hhe hhf hspan) z m

/-- On every 1-cocycle `φ ∈ Z¹(L, M)`, the doubled `sl₂` Casimir produces an explicit coboundary:
`C₂(φ z) = ⁅z, 2 • ⁅e, φ f⁆ + 2 • ⁅f, φ e⁆ + ⁅h, φ h⁆⁆`. -/
theorem sl2Casimir2_cocycle {h e f : L}
    (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = 2 • e) (hhf : ⁅h, f⁆ = -(2 • f))
    (hspan : Submodule.span k ({e, f, h} : Set L) = ⊤)
    {φ : CE1 k L M} (hφ : φ ∈ Z1 k L M) (z : L) :
    sl2Casimir2 (k := k) h e f (φ z) =
      ⁅z, (2 : k) • ⁅e, φ f⁆ + (2 : k) • ⁅f, φ e⁆ + ⁅h, φ h⁆⁆ := by
  have h := casimir_coboundary_lemma
    (![(2 : k) • e, (2 : k) • f, h] : Fin 3 → L) (![f, e, h] : Fin 3 → L)
    hφ (sl2_killing_dual_invariance hef hhe hhf hspan φ) z
  simpa [sl2Casimir2, Fin.sum_univ_three, smul_lie] using h

/-- **Whitehead's first lemma for `sl₂`**: for any Lie algebra `L` spanned by an `sl₂` triple
`(h, e, f)` and any `L`-module `M` on which the doubled Casimir `C₂` is bijective,
`H¹(L, M) = 0`. -/
theorem whitehead_first_sl2 {h e f : L}
    (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = 2 • e) (hhf : ⁅h, f⁆ = -(2 • f))
    (hspan : Submodule.span k ({e, f, h} : Set L) = ⊤)
    (hbij : Function.Bijective (sl2Casimir2 (k := k) (M := M) h e f)) :
    Subsingleton (H1 k L M) :=
  subsingleton_H1_of_casimir_bijective _ _
    (sl2Casimir2_lie_comm hef hhe hhf hspan)
    (fun φ _ => sl2_killing_dual_invariance hef hhe hhf hspan φ)
    hbij

/-- Whitehead's first lemma stated directly for Mathlib's `IsSl2Triple`. -/
theorem whitehead_first_sl2_triple {h e f : L} (t : IsSl2Triple h e f)
    (hspan : Submodule.span k ({e, f, h} : Set L) = ⊤)
    (hbij : Function.Bijective (sl2Casimir2 (k := k) (M := M) h e f)) :
    Subsingleton (H1 k L M) :=
  whitehead_first_sl2 t.lie_e_f t.lie_h_e_nsmul t.lie_h_f_nsmul hspan hbij

/-- Whitehead's first lemma for `sl₂` on any module where `C₂` acts by an invertible scalar `c`. -/
theorem whitehead_first_sl2_of_scalar_casimir {h e f : L}
    (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = 2 • e) (hhf : ⁅h, f⁆ = -(2 • f))
    (hspan : Submodule.span k ({e, f, h} : Set L) = ⊤)
    (c : k) (hc : IsUnit c) (hact : ∀ m : M, sl2Casimir2 (k := k) h e f m = c • m) :
    Subsingleton (H1 k L M) := by
  refine whitehead_first_sl2 hef hhe hhf hspan ?_
  rcases hc with ⟨u, rfl⟩
  constructor
  · intro m₁ m₂ h
    have h' : (u : k) • m₁ = (u : k) • m₂ := by simpa [hact] using h
    have := congr_arg (fun m => (u⁻¹ : kˣ) • m) h'
    simpa [Units.smul_def, smul_smul] using this
  · intro m
    refine ⟨(u⁻¹ : kˣ) • m, ?_⟩
    rw [hact, Units.smul_def, smul_smul, Units.mul_inv, one_smul]

/-- On a primitive (highest-weight) vector `v` of weight `μ` (`⁅e, v⁆ = 0`, `⁅h, v⁆ = μ • v`),
the doubled Casimir acts by the scalar `μ * (μ + 2)`. -/
theorem sl2Casimir2_of_primitive {h e f : L} (hef : ⁅e, f⁆ = h)
    {v : M} {μ : k} (he : ⁅e, v⁆ = 0) (hh : ⁅h, v⁆ = μ • v) :
    sl2Casimir2 (k := k) h e f v = (μ * (μ + 2)) • v := by
  rw [sl2Casimir2_apply, he, lie_zero, smul_zero, add_zero]
  have hef_v : ⁅e, ⁅f, v⁆⁆ = μ • v := by
    rw [leibniz_lie, hef, hh, he, lie_zero, add_zero]
  rw [hef_v, hh, lie_smul, hh, smul_smul, smul_smul, ← add_smul]
  congr 1
  rw [mul_add, add_comm, mul_comm 2 μ]

/-- On the adjoint representation of `sl₂`, the doubled Casimir acts as scalar multiplication
by `8`. -/
theorem sl2Casimir2_adjoint {h e f : L}
    (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = 2 • e) (hhf : ⁅h, f⁆ = -(2 • f))
    (hspan : Submodule.span k ({e, f, h} : Set L) = ⊤) (x : L) :
    sl2Casimir2 (k := k) h e f x = (8 : k) • x := by
  have hhe' : ⁅h, e⁆ = (2 : k) • e := by simpa [two_smul] using hhe
  have hhf' : ⁅h, f⁆ = -((2 : k) • f) := by simpa [two_smul] using hhf
  have hfe : ⁅f, e⁆ = -h := by rw [← lie_skew, hef]
  have heh : ⁅e, h⁆ = -((2 : k) • e) := by rw [← lie_skew, hhe']
  have hfh : ⁅f, h⁆ = (2 : k) • f := by rw [← lie_skew, hhf', neg_neg]
  have hx : x ∈ Submodule.span k ({e, f, h} : Set L) := hspan.symm ▸ Submodule.mem_top
  refine Submodule.span_induction ?_ (by simp)
    (fun u v _ _ hu hv => by rw [map_add, hu, hv, smul_add])
    (fun r u _ hu => by rw [map_smul, hu, smul_comm]) hx
  intro u hu
  rcases hu with rfl | rfl | rfl
  · rw [sl2Casimir2_apply, hfe, lie_neg, heh, neg_neg, lie_self, lie_zero, hhe', lie_smul, hhe']
    simp only [smul_smul, smul_zero, add_zero, ← add_smul]
    norm_num
  · rw [sl2Casimir2_apply, lie_self, lie_zero, hef, hfh, hhf', lie_neg, lie_smul, hhf']
    simp only [smul_neg, neg_neg, smul_smul, smul_zero, zero_add, ← add_smul]
    norm_num
  · rw [sl2Casimir2_apply, hfh, lie_smul, hef, heh, lie_neg, lie_smul, hfe, lie_self, lie_zero]
    simp only [smul_neg, neg_neg, smul_smul, add_zero, ← add_smul]
    norm_num

/-- Every derivation of `sl₂` is inner (`H¹(sl₂, sl₂) = 0`) whenever `8` is a unit in `k`
(e.g. over any field of characteristic `≠ 2`). -/
theorem whitehead_first_sl2_adjoint {h e f : L}
    (hef : ⁅e, f⁆ = h) (hhe : ⁅h, e⁆ = 2 • e) (hhf : ⁅h, f⁆ = -(2 • f))
    (hspan : Submodule.span k ({e, f, h} : Set L) = ⊤) (h8 : IsUnit (8 : k)) :
    Subsingleton (H1 k L L) :=
  whitehead_first_sl2_of_scalar_casimir hef hhe hhf hspan 8 h8
    (sl2Casimir2_adjoint hef hhe hhf hspan)

/-! #### Concrete instantiation on Mathlib's matrix Lie algebra `sl (Fin 2) k` -/

open LieAlgebra.SpecialLinear

/-- Standard upper-triangular generator `E = !![0, 1; 0, 0]` of `sl (Fin 2) k`. -/
def sl2MatE (k : Type*) [CommRing k] : sl (Fin 2) k :=
  ⟨!![0, 1; 0, 0], by simp [sl, Matrix.trace_fin_two]⟩

/-- Standard lower-triangular generator `F = !![0, 0; 1, 0]` of `sl (Fin 2) k`. -/
def sl2MatF (k : Type*) [CommRing k] : sl (Fin 2) k :=
  ⟨!![0, 0; 1, 0], by simp [sl, Matrix.trace_fin_two]⟩

/-- Standard diagonal Cartan generator `H = !![1, 0; 0, -1]` of `sl (Fin 2) k`. -/
def sl2MatH (k : Type*) [CommRing k] : sl (Fin 2) k :=
  ⟨!![1, 0; 0, -1], by simp [sl, Matrix.trace_fin_two]⟩

lemma sl2Mat_bracket_E_F : ⁅sl2MatE k, sl2MatF k⁆ = sl2MatH k := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2MatE, sl2MatF, sl2MatH]

lemma sl2Mat_bracket_H_E : ⁅sl2MatH k, sl2MatE k⁆ = 2 • sl2MatE k := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2MatE, sl2MatH, two_smul]

lemma sl2Mat_bracket_H_F : ⁅sl2MatH k, sl2MatF k⁆ = -(2 • sl2MatF k) := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sl2MatF, sl2MatH, two_smul, sub_eq_add_neg]

lemma sl2Mat_span_eq_top :
    Submodule.span k ({sl2MatE k, sl2MatF k, sl2MatH k} : Set (sl (Fin 2) k)) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  have htr : A.val 0 0 + A.val 1 1 = 0 := by
    have h := A.property
    simpa [sl, Matrix.trace_fin_two] using h
  have hA11 : A.val 1 1 = -A.val 0 0 := eq_neg_of_add_eq_zero_right htr
  have hdecomp : A = A.val 0 1 • sl2MatE k + A.val 1 0 • sl2MatF k + A.val 0 0 • sl2MatH k := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sl2MatE, sl2MatF, sl2MatH, hA11]
  rw [hdecomp]
  refine add_mem (add_mem ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Whitehead's first lemma for the concrete matrix Lie algebra `sl (Fin 2) k`:
if the doubled Casimir `C₂` is bijective on a `sl (Fin 2) k`-module `V`, then
`H¹(sl (Fin 2) k, V) = 0`. -/
theorem whitehead_first_sl2_matrix {V : Type*} [AddCommGroup V] [Module k V]
    [LieRingModule (sl (Fin 2) k) V] [LieModule k (sl (Fin 2) k) V]
    (hbij : Function.Bijective
      (sl2Casimir2 (k := k) (M := V) (sl2MatH k) (sl2MatE k) (sl2MatF k))) :
    Subsingleton (H1 k (sl (Fin 2) k) V) :=
  whitehead_first_sl2 (sl2Mat_bracket_E_F (k := k)) (sl2Mat_bracket_H_E (k := k))
    (sl2Mat_bracket_H_F (k := k)) (sl2Mat_span_eq_top (k := k)) hbij

/-- Every derivation of `sl (Fin 2) k` is inner whenever `8` is a unit in `k`. -/
theorem whitehead_first_sl2_matrix_adjoint (h8 : IsUnit (8 : k)) :
    Subsingleton (H1 k (sl (Fin 2) k) (sl (Fin 2) k)) :=
  whitehead_first_sl2_adjoint (sl2Mat_bracket_E_F (k := k)) (sl2Mat_bracket_H_E (k := k))
    (sl2Mat_bracket_H_F (k := k)) (sl2Mat_span_eq_top (k := k)) h8

end SL2

end ExoticS4.ChevalleyEilenbergInfRes
