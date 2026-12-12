/-
Algebraic mapping torus chain complex, Wang exact sequence, Euler characteristic vanishing,
and explicit integral homology computations for mapping tori (including `W_B` and `W_C`).
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Algebraic Mapping Torus and Wang Exact Sequence

This module formalizes the algebraic mapping torus of a chain complex endomorphism, its Wang
long and short exact sequences in homology, the vanishing of its Euler characteristic, and
explicit integral homology computations for punctured-surface mapping tori — including the
pieces `W_B` and `W_C` appearing in Paper X (l. 6886–6903; see `blueprint/notes-D-sec11-15.md`
§C item 11).

## Main definitions and results

* `ChainComplex`, `ChainMap`, `Homology`, `ChainComplex.shift`: self-contained `ℕ`-graded chain
  complexes of `R`-modules, chain maps, induced homology maps, and degree shift `C[-1]`.
* `mappingTorus`: for a chain endomorphism `φ : ChainMap C C`, the algebraic mapping torus
  (mapping cone of `φ - id`) with `(mappingTorus C φ)_0 = C_0`,
  `(mappingTorus C φ)_{n+1} = C_{n+1} × C_n`, and boundary
  `(x, y) ↦ (d x + (φ - id) y, - d y)`.
* `incl`, `proj`, `ker_proj_eq_range_incl`: the chain-level short exact sequence
  `0 → C → mappingTorus C φ → C[-1] → 0`.
* `ker_inclHomology_eq_range_monodromyDiff`, `ker_projHomology_eq_range_inclHomology`,
  `ker_monodromyDiff_eq_range_projHomology`: the **Wang long exact sequence** in homology.
* `wangDegreeZeroEquiv`, `wangIncl`, `wangProj`, `wangIncl_injective`, `wangProj_surjective`,
  `ker_wangProj_eq_range_wangIncl`: the **Wang short exact sequence**
  `0 → coker(φ_* - id : H_{n+1}) → H_{n+1}(mappingTorus C φ) → ker(φ_* - id : H_n) → 0`.
* `eulerCharChain_mappingTorus_eq_zero`, `eulerCharHomology_mappingTorus_eq_zero`: vanishing
  of the Euler characteristic `χ = 0` at both chain and homology levels (the latter via
  rank-nullity on the Wang sequence).
* `degree01HomologyZero`, `degree01HomologyOne`, `degree01HomologyTwo`,
  `degree01_homology_ge_three`: general computation when fiber homology is concentrated in
  degrees `0` and `1`.
* `puncturedSurfaceComplex`, `matrixMappingTorus`: explicit cellular model for a fiber with
  `H_0 = ℤ`, `H_1 = ℤ^r`, `H_{≥2} = 0` and monodromy matrix `A : Matrix (Fin r) (Fin r) ℤ`.
* Explicit integral homology computations:
  - `W_C` (`complexWC`, identity monodromy on `ℤ²`): `H_0 ≃ ℤ`, `H_1 ≃ ℤ³`, `H_2 ≃ ℤ²`, `χ = 0`.
  - `W_B` (`complexWB`, half-twist swap `!![0, 1, 0; 1, 0, 0; 0, 0, 1]` on `ℤ³`):
    `H_0 ≃ ℤ`, `H_1 ≃ ℤ³`, `H_2 ≃ ℤ²`, `χ = 0`.
  - `k`-fold Dehn twist `!![1, k; 0, 1] ∈ SL_2(ℤ)`: `H_1 ≃ ℤ × (ZMod k × ℤ)` (explicit
    `k`-torsion detection) and `H_2 ≃ ℤ` for `k ≠ 0`.
  - Unipotent transvection `!![1, k, 0; 0, 1, 0; 0, 0, 1] ∈ SL_3(ℤ)`: `H_1 ≃ ℤ × (ZMod k × ℤ²)`
    and `H_2 ≃ ℤ²` for `k ≠ 0` (free `H_1 ≃ ℤ³`, `H_2 ≃ ℤ²` when `k = 1`).
  - Unimodular `A - 1` monodromies (figure-eight knot `!![2, 1; 1, 1]`, trefoil
    `!![1, -1; 1, 0]`): `H_0 ≃ ℤ`, `H_1 ≃ ℤ`, `H_n = 0` for `n ≥ 2`.
-/

@[expose] public noncomputable section

namespace ExoticS4.MappingTorusHomology

universe u v

/-! ### `ℕ`-graded chain complexes and homology -/

section ChainComplexes

variable (R : Type v) [CommRing R]

/-- An `ℕ`-graded chain complex of `R`-modules with degree-`-1` differential
`d n : obj (n + 1) →ₗ[R] obj n`. -/
structure ChainComplex where
  /-- The underlying `R`-module in homological degree `n`. -/
  obj : ℕ → Type u
  /-- Additive commutative group structure on each degree. -/
  [addCommGroup : ∀ n, AddCommGroup (obj n)]
  /-- `R`-module structure on each degree. -/
  [module : ∀ n, Module R (obj n)]
  /-- The boundary differential from degree `n + 1` to degree `n`. -/
  d : ∀ n, obj (n + 1) →ₗ[R] obj n
  /-- The chain complex condition `d_n ∘ d_{n+1} = 0`. -/
  d_comp_d : ∀ n (x : obj (n + 2)), d n (d (n + 1) x) = 0

attribute [instance] ChainComplex.addCommGroup ChainComplex.module

variable {R}

/-- Cycles in degree `n` of a chain complex `C`: every `0`-chain is a cycle, and an
`(n + 1)`-chain is a cycle iff it lies in `ker (C.d n)`. -/
def ChainComplex.cycles (C : ChainComplex.{u} R) : (n : ℕ) → Submodule R (C.obj n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (C.d n)

/-- Boundaries in degree `n` of a chain complex `C`, i.e., `range (C.d n)`. -/
def ChainComplex.boundaries (C : ChainComplex.{u} R) (n : ℕ) : Submodule R (C.obj n) :=
  LinearMap.range (C.d n)

/-- Every boundary is a cycle. -/
theorem ChainComplex.boundaries_le_cycles (C : ChainComplex.{u} R) :
    ∀ n, C.boundaries n ≤ C.cycles n
  | 0 => le_top
  | n + 1 => by
      rintro _ ⟨x, rfl⟩
      exact C.d_comp_d n x

/-- The submodule of boundaries inside the module of cycles in degree `n`. -/
def ChainComplex.boundariesSub (C : ChainComplex.{u} R) (n : ℕ) :
    Submodule R (C.cycles n) :=
  (C.boundaries n).comap (C.cycles n).subtype

/-- The `n`-th homology `R`-module `Z_n(C) / B_n(C)` of a chain complex `C`. -/
abbrev Homology (C : ChainComplex.{u} R) (n : ℕ) : Type u :=
  C.cycles n ⧸ C.boundariesSub n

/-- The quotient map sending an `n`-cycle to its homology class in `Homology C n`. -/
def homologyMk (C : ChainComplex.{u} R) (n : ℕ) : C.cycles n →ₗ[R] Homology C n :=
  Submodule.mkQ (C.boundariesSub n)

/-- Every homology class is represented by a cycle. -/
theorem homologyMk_surjective (C : ChainComplex.{u} R) (n : ℕ) :
    Function.Surjective (homologyMk C n) :=
  Submodule.mkQ_surjective _

/-- A cycle represents `0` in homology iff it is a boundary `C.d n w`. -/
theorem homologyMk_eq_zero_iff (C : ChainComplex.{u} R) (n : ℕ) (z : C.cycles n) :
    homologyMk C n z = 0 ↔ ∃ w : C.obj (n + 1), C.d n w = z.val := by
  change Submodule.Quotient.mk z = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

/-- Two cycles represent the same homology class iff their difference is a boundary. -/
theorem homologyMk_eq_iff (C : ChainComplex.{u} R) (n : ℕ) (z₁ z₂ : C.cycles n) :
    homologyMk C n z₁ = homologyMk C n z₂ ↔ ∃ w : C.obj (n + 1), C.d n w = z₁.val - z₂.val := by
  rw [← sub_eq_zero, ← map_sub, homologyMk_eq_zero_iff]
  rfl

/-- A chain map between `ℕ`-graded chain complexes of `R`-modules. -/
@[ext]
structure ChainMap (C D : ChainComplex.{u} R) where
  /-- The underlying `R`-linear map in each degree. -/
  f : ∀ n, C.obj n →ₗ[R] D.obj n
  /-- Commutativity with the boundary differentials. -/
  comm : ∀ n (x : C.obj (n + 1)), D.d n (f (n + 1) x) = f n (C.d n x)

namespace ChainMap

/-- The identity chain map on `C`. -/
def id (C : ChainComplex.{u} R) : ChainMap C C where
  f _ := LinearMap.id
  comm _ _ := rfl

/-- Composition of chain maps. -/
def comp {C D E : ChainComplex.{u} R} (g : ChainMap D E) (f : ChainMap C D) : ChainMap C E where
  f n := (g.f n).comp (f.f n)
  comm n x := by
    change E.d n (g.f (n + 1) (f.f (n + 1) x)) = g.f n (f.f n (C.d n x))
    rw [g.comm, f.comm]

instance {C D : ChainComplex.{u} R} : Zero (ChainMap C D) where
  zero := ⟨fun _ ↦ 0, fun _ _ ↦ by simp⟩

instance {C D : ChainComplex.{u} R} : Add (ChainMap C D) where
  add g h :=
    ⟨fun n ↦ g.f n + h.f n, fun n x ↦ by
      simp only [LinearMap.add_apply, map_add, g.comm, h.comm]⟩

instance {C D : ChainComplex.{u} R} : Neg (ChainMap C D) where
  neg g := ⟨fun n ↦ -g.f n, fun n x ↦ by simp [g.comm]⟩

instance {C D : ChainComplex.{u} R} : Sub (ChainMap C D) where
  sub g h :=
    ⟨fun n ↦ g.f n - h.f n, fun n x ↦ by
      simp only [LinearMap.sub_apply, map_sub, g.comm, h.comm]⟩

/-- The induced `R`-linear map on `n`-cycles. -/
def mapCycles {C D : ChainComplex.{u} R} (g : ChainMap C D) :
    ∀ n, C.cycles n →ₗ[R] D.cycles n
  | 0 => (g.f 0).restrict (fun _ _ ↦ trivial)
  | n + 1 =>
      (g.f (n + 1)).restrict fun x hx ↦ by
        change D.d n (g.f (n + 1) x) = 0
        rw [g.comm, hx, map_zero]

@[simp]
theorem mapCycles_coe {C D : ChainComplex.{u} R} (g : ChainMap C D) :
    ∀ n (z : C.cycles n), (g.mapCycles n z : D.obj n) = g.f n z.val
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- The induced `R`-linear map on `n`-th homology `H_n(C) →ₗ[R] H_n(D)`. -/
def mapHomology {C D : ChainComplex.{u} R} (g : ChainMap C D) (n : ℕ) :
    Homology C n →ₗ[R] Homology D n :=
  Submodule.liftQ (C.boundariesSub n) ((homologyMk D n).comp (g.mapCycles n)) <| by
    rintro z ⟨w, hw⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, homologyMk_eq_zero_iff]
    refine ⟨g.f (n + 1) w, ?_⟩
    rw [g.comm]
    change g.f n (C.d n w) = (g.mapCycles n z).val
    rw [hw, mapCycles_coe]
    rfl

@[simp]
theorem mapHomology_mk {C D : ChainComplex.{u} R} (g : ChainMap C D) (n : ℕ) (z : C.cycles n) :
    g.mapHomology n (homologyMk C n z) = homologyMk D n (g.mapCycles n z) :=
  rfl

@[simp]
theorem mapHomology_id (C : ChainComplex.{u} R) (n : ℕ) :
    (ChainMap.id C).mapHomology n = LinearMap.id := by
  ext z
  change homologyMk C n ((ChainMap.id C).mapCycles n z) = homologyMk C n z
  congr 1
  exact Subtype.ext (by simp [ChainMap.id])

@[simp]
theorem mapHomology_comp {C D E : ChainComplex.{u} R} (g : ChainMap D E) (f : ChainMap C D)
    (n : ℕ) :
    (g.comp f).mapHomology n = (g.mapHomology n).comp (f.mapHomology n) := by
  ext z
  change homologyMk E n ((g.comp f).mapCycles n z) =
    homologyMk E n (g.mapCycles n (f.mapCycles n z))
  congr 1
  exact Subtype.ext (by simp [ChainMap.comp])

@[simp]
theorem mapHomology_sub {C D : ChainComplex.{u} R} (g h : ChainMap C D) (n : ℕ) :
    (g - h).mapHomology n = g.mapHomology n - h.mapHomology n := by
  ext z
  change homologyMk D n ((g - h).mapCycles n z) =
    homologyMk D n (g.mapCycles n z) - homologyMk D n (h.mapCycles n z)
  rw [← map_sub]
  congr 1
  exact Subtype.ext (by simp [HSub.hSub, Sub.sub])

end ChainMap

/-! ### Degree-shifted chain complex `C[-1]` -/

/-- The shifted chain complex `C[-1]`, with `PUnit` in degree `0`, `C.obj n` in degree `n + 1`,
and negated boundary `- C.d n` in degree `n + 1` so that projection from the mapping torus is
a chain map. -/
def ChainComplex.shift (C : ChainComplex.{u} R) : ChainComplex.{u} R where
  obj
    | 0 => PUnit
    | n + 1 => C.obj n
  addCommGroup
    | 0 => inferInstanceAs (AddCommGroup PUnit)
    | n + 1 => C.addCommGroup n
  module
    | 0 => inferInstanceAs (Module R PUnit)
    | n + 1 => C.module n
  d
    | 0 => 0
    | n + 1 => -C.d n
  d_comp_d
    | 0, _ => rfl
    | n + 1, x => by
        change -C.d n (-C.d (n + 1) x) = 0
        rw [map_neg, neg_neg, C.d_comp_d n x]

/-- Degree-`0` homology of the shifted complex `C[-1]` is trivial. -/
instance shiftHomologyZero_subsingleton (C : ChainComplex.{u} R) :
    Subsingleton (Homology C.shift 0) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨⟨⟨⟩, _⟩, rfl⟩ := homologyMk_surjective C.shift 0 a
  obtain ⟨⟨⟨⟩, _⟩, rfl⟩ := homologyMk_surjective C.shift 0 b
  rfl

/-- The canonical isomorphism `H_{n+1}(C[-1]) ≃ₗ[R] H_n(C)`. -/
def shiftHomologyEquiv (C : ChainComplex.{u} R) (n : ℕ) :
    Homology C.shift (n + 1) ≃ₗ[R] Homology C n := by
  have hcyc : C.shift.cycles (n + 1) = C.cycles n := by
    cases n with
    | zero =>
        ext x
        change (0 : C.obj 0 →ₗ[R] PUnit) x = 0 ↔ True
        simp
    | succ m =>
        ext x
        change -(C.d m x) = 0 ↔ C.d m x = 0
        exact neg_eq_zero
  have hmem : ∀ z : C.shift.cycles (n + 1), z.val ∈ C.cycles n := fun z ↦ hcyc ▸ z.property
  have hmem' : ∀ z : C.cycles n, z.val ∈ C.shift.cycles (n + 1) := fun z ↦ hcyc.symm ▸ z.property
  let toCycles : C.shift.cycles (n + 1) →ₗ[R] C.cycles n :=
    { toFun := fun z ↦ ⟨z.val, hmem z⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let invCycles : C.cycles n →ₗ[R] C.shift.cycles (n + 1) :=
    { toFun := fun z ↦ ⟨z.val, hmem' z⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let toH : Homology C.shift (n + 1) →ₗ[R] Homology C n :=
    Submodule.liftQ (C.shift.boundariesSub (n + 1)) ((homologyMk C n).comp toCycles) <| by
      rintro z ⟨w, hw⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, homologyMk_eq_zero_iff]
      let w' : C.obj (n + 1) := w
      refine ⟨-w', ?_⟩
      change C.d n (-w') = z.val
      have hw' : -C.d n w' = z.val := hw
      rw [map_neg]
      exact hw'
  let invH : Homology C n →ₗ[R] Homology C.shift (n + 1) :=
    Submodule.liftQ (C.boundariesSub n) ((homologyMk C.shift (n + 1)).comp invCycles) <| by
      rintro z ⟨w, hw⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, homologyMk_eq_zero_iff]
      let w' : C.obj (n + 1) := w
      refine ⟨-w', ?_⟩
      change -C.d n (-w') = z.val
      rw [map_neg, neg_neg]
      exact hw
  refine LinearEquiv.ofLinearMap toH invH ?_ ?_
  · ext z
    rfl
  · ext z
    rfl

end ChainComplexes

/-! ### Algebraic mapping torus and the Wang exact sequence -/

section MappingTorus

variable {R : Type v} [CommRing R]

/-- The algebraic mapping torus `mappingTorus C φ` (mapping cone of `φ - id`), with
degree `0` equal to `C_0`, degree `n + 1` equal to `C_{n+1} × C_n`, and boundary
`(x, y) ↦ (d x + (φ - id) y, - d y)`. -/
def mappingTorus (C : ChainComplex.{u} R) (φ : ChainMap C C) : ChainComplex.{u} R where
  obj
    | 0 => C.obj 0
    | n + 1 => C.obj (n + 1) × C.obj n
  addCommGroup
    | 0 => C.addCommGroup 0
    | n + 1 => @Prod.instAddCommGroup _ _ (C.addCommGroup (n + 1)) (C.addCommGroup n)
  module
    | 0 => C.module 0
    | n + 1 => @Prod.instModule _ _ _ _ _ _ (C.module (n + 1)) (C.module n)
  d
    | 0 =>
        { toFun := fun p ↦ C.d 0 p.fst + (φ.f 0 p.snd - p.snd)
          map_add' := fun p q ↦ by
            simp only [Prod.fst_add, Prod.snd_add, map_add]
            abel
          map_smul' := fun r p ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add,
              smul_sub] }
    | n + 1 =>
        { toFun := fun p ↦ (C.d (n + 1) p.fst + (φ.f (n + 1) p.snd - p.snd), -C.d n p.snd)
          map_add' := fun p q ↦ by
            apply Prod.ext
            · simp only [Prod.fst_add, Prod.snd_add, map_add]
              abel
            · simp only [Prod.snd_add, map_add, neg_add]
          map_smul' := fun r p ↦ by
            apply Prod.ext
            · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add,
                smul_sub]
            · simp only [Prod.smul_snd, map_smul, RingHom.id_apply, smul_neg] }
  d_comp_d
    | 0, ⟨x, y⟩ => by
        change C.d 0 (C.d 1 x + (φ.f 1 y - y)) + (φ.f 0 (-C.d 0 y) - -C.d 0 y) = 0
        rw [map_add, map_sub, C.d_comp_d 0 x, φ.comm 0 y, map_neg]
        abel
    | n + 1, ⟨x, y⟩ => by
        apply Prod.ext
        · change C.d (n + 1) (C.d (n + 2) x + (φ.f (n + 2) y - y)) +
              (φ.f (n + 1) (-C.d (n + 1) y) - -C.d (n + 1) y) = 0
          rw [map_add, map_sub, C.d_comp_d (n + 1) x, φ.comm (n + 1) y, map_neg]
          abel
        · change -C.d n (-C.d (n + 1) y) = 0
          rw [map_neg, neg_neg, C.d_comp_d n y]

/-- The canonical chain inclusion `C → mappingTorus C φ`. -/
def incl (C : ChainComplex.{u} R) (φ : ChainMap C C) : ChainMap C (mappingTorus C φ) where
  f
    | 0 => LinearMap.id
    | n + 1 => LinearMap.inl R (C.obj (n + 1)) (C.obj n)
  comm
    | 0, x => by
        change C.d 0 x + (φ.f 0 0 - 0) = C.d 0 x
        simp
    | n + 1, x => by
        apply Prod.ext
        · change C.d (n + 1) x + (φ.f (n + 1) 0 - 0) = C.d (n + 1) x
          simp
        · change -C.d n 0 = 0
          simp

/-- The canonical chain projection `mappingTorus C φ → C[-1]`. -/
def proj (C : ChainComplex.{u} R) (φ : ChainMap C C) : ChainMap (mappingTorus C φ) C.shift where
  f
    | 0 => 0
    | n + 1 => LinearMap.snd R (C.obj (n + 1)) (C.obj n)
  comm
    | 0, _ => rfl
    | _ + 1, _ => rfl

/-- The chain inclusion `incl C φ` is injective in every degree. -/
theorem incl_injective (C : ChainComplex.{u} R) (φ : ChainMap C C) :
    ∀ n, Function.Injective ((incl C φ).f n)
  | 0 => Function.injective_id
  | _ + 1 => fun _ _ h ↦ congrArg Prod.fst h

/-- The chain projection `proj C φ` is surjective in every degree. -/
theorem proj_surjective (C : ChainComplex.{u} R) (φ : ChainMap C C) :
    ∀ n, Function.Surjective ((proj C φ).f n)
  | 0 => fun _ ↦ ⟨0, rfl⟩
  | _ + 1 => fun y ↦ ⟨(0, y), rfl⟩

/-- Chain-level exactness of `0 → C → mappingTorus C φ → C[-1] → 0` in every degree. -/
theorem ker_proj_eq_range_incl (C : ChainComplex.{u} R) (φ : ChainMap C C) :
    ∀ n, LinearMap.ker ((proj C φ).f n) = LinearMap.range ((incl C φ).f n)
  | 0 => by
      ext x
      simp only [proj, incl, LinearMap.ker_zero, Submodule.mem_top, true_iff]
      exact ⟨x, rfl⟩
  | _ + 1 => by
      ext ⟨x, y⟩
      change y = 0 ↔ ∃ x', (x', 0) = (x, y)
      constructor
      · intro hy
        exact ⟨x, Prod.ext rfl hy.symm⟩
      · rintro ⟨x', hx'⟩
        exact (congrArg Prod.snd hx').symm

/-- The monodromy difference operator `φ_* - id : H_n(C) →ₗ[R] H_n(C)`. -/
def monodromyDiff (C : ChainComplex.{u} R) (φ : ChainMap C C) (n : ℕ) :
    Homology C n →ₗ[R] Homology C n :=
  φ.mapHomology n - LinearMap.id

/-- The induced map `incl_* : H_n(C) →ₗ[R] H_n(mappingTorus C φ)`. -/
def inclHomology (C : ChainComplex.{u} R) (φ : ChainMap C C) (n : ℕ) :
    Homology C n →ₗ[R] Homology (mappingTorus C φ) n :=
  (incl C φ).mapHomology n

/-- The connecting/projection map `proj_* : H_{n+1}(mappingTorus C φ) →ₗ[R] H_n(C)`. -/
def projHomology (C : ChainComplex.{u} R) (φ : ChainMap C C) (n : ℕ) :
    Homology (mappingTorus C φ) (n + 1) →ₗ[R] Homology C n :=
  (shiftHomologyEquiv C n).toLinearMap.comp ((proj C φ).mapHomology (n + 1))

private theorem cycle_mappingTorus_fst_eq (C : ChainComplex.{u} R) (φ : ChainMap C C) :
    ∀ n (p : (mappingTorus C φ).cycles (n + 1)),
      C.d n p.val.fst + (φ.f n p.val.snd - p.val.snd) = 0
  | 0, p => p.property
  | _ + 1, p => congrArg Prod.fst p.property

private theorem cycle_mappingTorus_snd_mem (C : ChainComplex.{u} R) (φ : ChainMap C C) :
    ∀ n (p : (mappingTorus C φ).cycles (n + 1)), p.val.snd ∈ C.cycles n
  | 0, _ => trivial
  | m + 1, p => by
      have h : -C.d m p.val.snd = 0 := congrArg Prod.snd p.property
      exact neg_eq_zero.mp h

@[simp]
private theorem projHomology_mk (C : ChainComplex.{u} R) (φ : ChainMap C C) (n : ℕ)
    (p : (mappingTorus C φ).cycles (n + 1)) :
    projHomology C φ n (homologyMk (mappingTorus C φ) (n + 1) p) =
      homologyMk C n ⟨p.val.snd, cycle_mappingTorus_snd_mem C φ n p⟩ :=
  rfl

/-- In degree `0`, `incl_* : H_0(C) → H_0(mappingTorus C φ)` is surjective. -/
theorem inclHomology_zero_surjective (C : ChainComplex.{u} R) (φ : ChainMap C C) :
    Function.Surjective (inclHomology C φ 0) := by
  intro x
  obtain ⟨z, rfl⟩ := homologyMk_surjective (mappingTorus C φ) 0 x
  exact ⟨homologyMk C 0 ⟨z.val, trivial⟩, rfl⟩

/-- **Wang exactness at `H_n(C)`**: `ker(incl_*) = range(φ_* - id)` for every `n : ℕ`. -/
theorem ker_inclHomology_eq_range_monodromyDiff (C : ChainComplex.{u} R) (φ : ChainMap C C)
    (n : ℕ) :
    LinearMap.ker (inclHomology C φ n) = LinearMap.range (monodromyDiff C φ n) := by
  ext x
  obtain ⟨z, rfl⟩ := homologyMk_surjective C n x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  cases n with
  | zero =>
      simp only [inclHomology, ChainMap.mapHomology_mk, homologyMk_eq_zero_iff]
      constructor
      · rintro ⟨⟨u, v⟩, huv⟩
        refine ⟨homologyMk C 0 ⟨v, trivial⟩, ?_⟩
        rw [monodromyDiff, LinearMap.sub_apply, LinearMap.id_apply, ChainMap.mapHomology_mk,
          ← map_sub, homologyMk_eq_iff]
        refine ⟨-u, ?_⟩
        change C.d 0 (-u) = (φ.f 0 v - v) - z.val
        have h' : C.d 0 u + (φ.f 0 v - v) = z.val := huv
        rw [map_neg, ← h']
        abel
      · rintro ⟨y, hy⟩
        obtain ⟨v, rfl⟩ := homologyMk_surjective C 0 y
        rw [monodromyDiff, LinearMap.sub_apply, LinearMap.id_apply, ChainMap.mapHomology_mk,
          ← map_sub, homologyMk_eq_iff] at hy
        obtain ⟨u, hu⟩ := hy
        refine ⟨(-u, v.val), ?_⟩
        change C.d 0 (-u) + (φ.f 0 v.val - v.val) = z.val
        have h' : C.d 0 u = (φ.f 0 v.val - v.val) - z.val := hu
        rw [map_neg, h']
        abel
  | succ m =>
      simp only [inclHomology, ChainMap.mapHomology_mk, homologyMk_eq_zero_iff]
      constructor
      · rintro ⟨⟨u, v⟩, huv⟩
        have h1 : C.d (m + 1) u + (φ.f (m + 1) v - v) = z.val := congrArg Prod.fst huv
        have h2 : -C.d m v = 0 := congrArg Prod.snd huv
        have hv : v ∈ C.cycles (m + 1) := neg_eq_zero.mp h2
        refine ⟨homologyMk C (m + 1) ⟨v, hv⟩, ?_⟩
        rw [monodromyDiff, LinearMap.sub_apply, LinearMap.id_apply, ChainMap.mapHomology_mk,
          ← map_sub, homologyMk_eq_iff]
        refine ⟨-u, ?_⟩
        change C.d (m + 1) (-u) = (φ.f (m + 1) v - v) - z.val
        rw [map_neg, ← h1]
        abel
      · rintro ⟨y, hy⟩
        obtain ⟨v, rfl⟩ := homologyMk_surjective C (m + 1) y
        rw [monodromyDiff, LinearMap.sub_apply, LinearMap.id_apply, ChainMap.mapHomology_mk,
          ← map_sub, homologyMk_eq_iff] at hy
        obtain ⟨u, hu⟩ := hy
        refine ⟨(-u, v.val), ?_⟩
        apply Prod.ext
        · change C.d (m + 1) (-u) + (φ.f (m + 1) v.val - v.val) = z.val
          have h' : C.d (m + 1) u = (φ.f (m + 1) v.val - v.val) - z.val := hu
          rw [map_neg, h']
          abel
        · change -C.d m v.val = 0
          rw [v.property, neg_zero]

/-- **Wang exactness at `H_{n+1}(mappingTorus C φ)`**: `ker(proj_*) = range(incl_*)` for every
`n : ℕ`. -/
theorem ker_projHomology_eq_range_inclHomology (C : ChainComplex.{u} R) (φ : ChainMap C C)
    (n : ℕ) :
    LinearMap.ker (projHomology C φ n) = LinearMap.range (inclHomology C φ (n + 1)) := by
  ext x
  obtain ⟨p, rfl⟩ := homologyMk_surjective (mappingTorus C φ) (n + 1) x
  rw [LinearMap.mem_ker, LinearMap.mem_range, projHomology_mk, homologyMk_eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩
    have hp1 : C.d n p.val.fst + (φ.f n p.val.snd - p.val.snd) = 0 :=
      cycle_mappingTorus_fst_eq C φ n p
    have hw' : C.d n w = p.val.snd := hw
    let z : C.obj (n + 1) := p.val.fst + (φ.f (n + 1) w - w)
    have hz : z ∈ C.cycles (n + 1) := by
      change C.d n (p.val.fst + (φ.f (n + 1) w - w)) = 0
      rw [map_add, map_sub, φ.comm n w, hw']
      exact hp1
    refine ⟨homologyMk C (n + 1) ⟨z, hz⟩, ?_⟩
    rw [inclHomology, ChainMap.mapHomology_mk, homologyMk_eq_iff]
    refine ⟨(0, w), ?_⟩
    apply Prod.ext
    · change C.d (n + 1) 0 + (φ.f (n + 1) w - w) = z - p.val.fst
      simp [z]
    · change -C.d n w = 0 - p.val.snd
      rw [hw', zero_sub]
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := homologyMk_surjective C (n + 1) y
    rw [inclHomology, ChainMap.mapHomology_mk, homologyMk_eq_iff] at hy
    obtain ⟨⟨u, v⟩, huv⟩ := hy
    have h2 : -C.d n v = 0 - p.val.snd := congrArg Prod.snd huv
    refine ⟨v, ?_⟩
    rw [zero_sub] at h2
    exact neg_inj.mp h2

/-- **Wang exactness at `H_n(C)` (connecting step)**: `ker(φ_* - id) = range(proj_*)` for every
`n : ℕ`. -/
theorem ker_monodromyDiff_eq_range_projHomology (C : ChainComplex.{u} R) (φ : ChainMap C C)
    (n : ℕ) :
    LinearMap.ker (monodromyDiff C φ n) = LinearMap.range (projHomology C φ n) := by
  ext x
  obtain ⟨y, rfl⟩ := homologyMk_surjective C n x
  rw [LinearMap.mem_ker, LinearMap.mem_range, monodromyDiff, LinearMap.sub_apply,
    LinearMap.id_apply, ChainMap.mapHomology_mk, ← map_sub, homologyMk_eq_zero_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hu' : C.d n u = φ.f n y.val - y.val := by
      simpa only [Submodule.coe_sub, ChainMap.mapCycles_coe] using hu
    have hmem : (-u, y.val) ∈ (mappingTorus C φ).cycles (n + 1) := by
      cases n with
      | zero =>
          change C.d 0 (-u) + (φ.f 0 y.val - y.val) = 0
          rw [map_neg, hu', neg_add_cancel]
      | succ m =>
          apply Prod.ext
          · change C.d (m + 1) (-u) + (φ.f (m + 1) y.val - y.val) = 0
            rw [map_neg, hu', neg_add_cancel]
          · change -C.d m y.val = 0
            rw [y.property, neg_zero]
    refine ⟨homologyMk (mappingTorus C φ) (n + 1) ⟨(-u, y.val), hmem⟩, ?_⟩
    rw [projHomology_mk]
  · rintro ⟨a, ha⟩
    obtain ⟨p, rfl⟩ := homologyMk_surjective (mappingTorus C φ) (n + 1) a
    rw [projHomology_mk, homologyMk_eq_iff] at ha
    obtain ⟨w, hw⟩ := ha
    have hp1 : C.d n p.val.fst + (φ.f n p.val.snd - p.val.snd) = 0 :=
      cycle_mappingTorus_fst_eq C φ n p
    have hw' : C.d n w = p.val.snd - y.val := hw
    refine ⟨-(p.val.fst + (φ.f (n + 1) w - w)), ?_⟩
    simp only [Submodule.coe_sub, ChainMap.mapCycles_coe]
    rw [map_neg, map_add, map_sub, φ.comm n w, hw', map_sub]
    calc
      -(C.d n p.val.fst + (φ.f n p.val.snd - φ.f n y.val - (p.val.snd - y.val)))
          = -(C.d n p.val.fst + (φ.f n p.val.snd - p.val.snd)) + (φ.f n y.val - y.val) := by abel
      _ = φ.f n y.val - y.val := by rw [hp1, neg_zero, zero_add]

/-! ### Wang short exact sequences and splittings -/

/-- Degree-`0` Wang isomorphism: `H_0(mappingTorus C φ) ≃ₗ[R] coker(φ_* - id : H_0(C) → H_0(C))`. -/
def wangDegreeZeroEquiv (C : ChainComplex.{u} R) (φ : ChainMap C C) :
    Homology (mappingTorus C φ) 0 ≃ₗ[R]
      (Homology C 0 ⧸ LinearMap.range (monodromyDiff C φ 0)) :=
  (LinearMap.quotKerEquivOfSurjective (inclHomology C φ 0)
      (inclHomology_zero_surjective C φ)).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_inclHomology_eq_range_monodromyDiff C φ 0))

/-- Left map in the degree-`(n + 1)` Wang short exact sequence:
`coker(φ_* - id : H_{n+1}(C)) →ₗ[R] H_{n+1}(mappingTorus C φ)`. -/
def wangIncl (C : ChainComplex.{u} R) (φ : ChainMap C C) (n : ℕ) :
    (Homology C (n + 1) ⧸ LinearMap.range (monodromyDiff C φ (n + 1))) →ₗ[R]
      Homology (mappingTorus C φ) (n + 1) :=
  Submodule.liftQ _ (inclHomology C φ (n + 1))
    (ker_inclHomology_eq_range_monodromyDiff C φ (n + 1)).ge

/-- Right map in the degree-`(n + 1)` Wang short exact sequence:
`H_{n+1}(mappingTorus C φ) →ₗ[R] ker(φ_* - id : H_n(C))`. -/
def wangProj (C : ChainComplex.{u} R) (φ : ChainMap C C) (n : ℕ) :
    Homology (mappingTorus C φ) (n + 1) →ₗ[R] LinearMap.ker (monodromyDiff C φ n) :=
  (projHomology C φ n).codRestrict (LinearMap.ker (monodromyDiff C φ n)) fun x ↦ by
    rw [ker_monodromyDiff_eq_range_projHomology]
    exact ⟨x, rfl⟩

/-- `wangIncl` is injective. -/
theorem wangIncl_injective (C : ChainComplex.{u} R) (φ : ChainMap C C) (n : ℕ) :
    Function.Injective (wangIncl C φ n) := by
  rw [← LinearMap.ker_eq_bot, wangIncl, Submodule.ker_liftQ,
    ker_inclHomology_eq_range_monodromyDiff]
  exact Submodule.mkQ_map_self _

/-- `wangProj` is surjective. -/
theorem wangProj_surjective (C : ChainComplex.{u} R) (φ : ChainMap C C) (n : ℕ) :
    Function.Surjective (wangProj C φ n) := by
  rintro ⟨y, hy⟩
  rw [ker_monodromyDiff_eq_range_projHomology] at hy
  obtain ⟨x, rfl⟩ := hy
  exact ⟨x, rfl⟩

/-- Exactness in the middle of the Wang short exact sequence: `ker(wangProj) = range(wangIncl)`. -/
theorem ker_wangProj_eq_range_wangIncl (C : ChainComplex.{u} R) (φ : ChainMap C C) (n : ℕ) :
    LinearMap.ker (wangProj C φ n) = LinearMap.range (wangIncl C φ n) := by
  ext x
  rw [LinearMap.mem_ker, wangProj, Subtype.ext_iff, LinearMap.codRestrict_apply,
    ZeroMemClass.coe_zero, ← LinearMap.mem_ker, ker_projHomology_eq_range_inclHomology,
    LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨Submodule.Quotient.mk y, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨y, rfl⟩

/-- Splitting of a short exact sequence `0 → A --i--> B --p--> C → 0` equipped with a linear
section `s : C →ₗ[R] B` (`p ∘ s = id`). -/
def splitShortExact {A B C : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (i : A →ₗ[R] B) (p : B →ₗ[R] C) (s : C →ₗ[R] B)
    (hi : Function.Injective i) (hker : LinearMap.ker p = LinearMap.range i)
    (hsec : ∀ c, p (s c) = c) : B ≃ₗ[R] A × C := by
  have hsub : ∀ b, b - s (p b) ∈ LinearMap.range i := by
    intro b
    rw [← hker, LinearMap.mem_ker, map_sub, hsec, sub_self]
  let retr : B →ₗ[R] A :=
    { toFun := fun b ↦ (hsub b).choose
      map_add' := fun b₁ b₂ ↦ hi <| by
        have h1 := (hsub b₁).choose_spec
        have h2 := (hsub b₂).choose_spec
        have h12 := (hsub (b₁ + b₂)).choose_spec
        rw [h12, map_add, map_add, map_add, h1, h2]
        abel
      map_smul' := fun r b ↦ hi <| by
        have h1 := (hsub b).choose_spec
        have hr := (hsub (r • b)).choose_spec
        simp only [RingHom.id_apply]
        rw [hr, map_smul, map_smul, map_smul, h1, smul_sub] }
  have hretr : ∀ b, i (retr b) = b - s (p b) := fun b ↦ (hsub b).choose_spec
  refine LinearEquiv.ofLinearMap (retr.prod p) (i.coprod s) ?_ ?_
  · apply LinearMap.ext
    rintro ⟨a, c⟩
    have hpa : p (i a) = 0 := by
      rw [← LinearMap.mem_ker, hker]
      exact ⟨a, rfl⟩
    apply Prod.ext
    · apply hi
      change i (retr (i a + s c)) = i a
      rw [hretr, map_add, hpa, zero_add, hsec, add_sub_cancel_right]
    · change p (i a + s c) = c
      rw [map_add, hpa, zero_add, hsec]
  · apply LinearMap.ext
    intro b
    change i (retr b) + s (p b) = b
    rw [hretr, sub_add_cancel]

/-- Any short exact sequence `0 → A → B → C → 0` splits when `C` has a basis (is free). -/
def splitShortExactOfBasis {A B C ι : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (i : A →ₗ[R] B) (p : B →ₗ[R] C)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hker : LinearMap.ker p = LinearMap.range i) (b : Module.Basis ι R C) :
    B ≃ₗ[R] A × C :=
  let s : C →ₗ[R] B := b.constr R fun k ↦ (hp (b k)).choose
  splitShortExact i p s hi hker fun c ↦ by
    have hcomp : p.comp s = LinearMap.id :=
      b.ext fun k ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, s, Module.Basis.constr_basis]
        exact (hp (b k)).choose_spec
    exact LinearMap.congr_fun hcomp c

/-- The Wang short exact sequence splits whenever `ker(φ_* - id : H_n(C))` has a basis. -/
def wangShortExactSplitOfBasis (C : ChainComplex.{u} R) (φ : ChainMap C C)
    (n : ℕ) {ι : Type*} (b : Module.Basis ι R (LinearMap.ker (monodromyDiff C φ n))) :
    Homology (mappingTorus C φ) (n + 1) ≃ₗ[R]
      (Homology C (n + 1) ⧸ LinearMap.range (monodromyDiff C φ (n + 1))) ×
        LinearMap.ker (monodromyDiff C φ n) :=
  splitShortExactOfBasis (wangIncl C φ n) (wangProj C φ n)
    (wangIncl_injective C φ n) (wangProj_surjective C φ n)
    (ker_wangProj_eq_range_wangIncl C φ n) b

/-- When `H_{n+1}(C) = 0`, the Wang projection is an isomorphism
`H_{n+1}(mappingTorus C φ) ≃ₗ[R] ker(φ_* - id : H_n(C))`. -/
def wangEquivKerOfSubsingleton (C : ChainComplex.{u} R) (φ : ChainMap C C) (n : ℕ)
    [Subsingleton (Homology C (n + 1))] :
    Homology (mappingTorus C φ) (n + 1) ≃ₗ[R] LinearMap.ker (monodromyDiff C φ n) :=
  LinearEquiv.ofBijective (wangProj C φ n)
    ⟨by
        rw [← LinearMap.ker_eq_bot, ker_wangProj_eq_range_wangIncl]
        rw [eq_bot_iff]
        rintro _ ⟨q, rfl⟩
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
        have hy : y = 0 := Subsingleton.elim y 0
        subst hy
        simp,
      wangProj_surjective C φ n⟩

/-- When both `H_{n+1}(C)` and `H_n(C)` vanish, `H_{n+1}(mappingTorus C φ)` also vanishes. -/
theorem wangSubsingletonOfSubsingleton (C : ChainComplex.{u} R) (φ : ChainMap C C) (n : ℕ)
    [Subsingleton (Homology C (n + 1))] [Subsingleton (Homology C n)] :
    Subsingleton (Homology (mappingTorus C φ) (n + 1)) :=
  (wangEquivKerOfSubsingleton C φ n).toEquiv.subsingleton

end MappingTorus

/-! ### Euler characteristic vanishing (`χ = 0`) -/

section EulerCharacteristic

/-- Chain-level Euler characteristic `∑_{n=0}^N (-1)^n finrank_R(C_n)`. -/
def eulerCharChain {R : Type v} [CommRing R] (C : ChainComplex.{u} R) (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * (Module.finrank R (C.obj n) : ℤ)

/-- Homology-level Euler characteristic `∑_{n=0}^N (-1)^n finrank_K(H_n(C))`. -/
def eulerCharHomology {K : Type v} [Field K] (C : ChainComplex.{u} K) (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.range (N + 1), (-1 : ℤ) ^ n * (Module.finrank K (Homology C n) : ℤ)

private theorem alternating_telescope (a : ℕ → ℤ) (N : ℕ) :
    a 0 + ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ (k + 1) * (a (k + 1) + a k) =
      (-1 : ℤ) ^ (N + 1) * a (N + 1) := by
  induction N with
  | zero =>
      simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      ring

/-- **Chain-level Euler characteristic vanishing**: for any bounded complex of finite free
`R`-modules over a ring with `StrongRankCondition` (in particular `ℤ` or any field),
`χ(mappingTorus C φ) = 0`. -/
theorem eulerCharChain_mappingTorus_eq_zero {R : Type v} [CommRing R] [StrongRankCondition R]
    (C : ChainComplex.{u} R) (φ : ChainMap C C) (N : ℕ)
    [∀ n, Module.Free R (C.obj n)] [∀ n, Module.Finite R (C.obj n)]
    (hbound : Subsingleton (C.obj (N + 1))) :
    eulerCharChain (mappingTorus C φ) (N + 1) = 0 := by
  unfold eulerCharChain
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul]
  have hterm :
      ∀ k, (-1 : ℤ) ^ (k + 1) * (Module.finrank R ((mappingTorus C φ).obj (k + 1)) : ℤ) =
        (-1 : ℤ) ^ (k + 1) *
          ((Module.finrank R (C.obj (k + 1)) : ℤ) + (Module.finrank R (C.obj k) : ℤ)) := by
    intro k
    have hprod :
        Module.finrank R ((mappingTorus C φ).obj (k + 1)) =
          Module.finrank R (C.obj (k + 1)) + Module.finrank R (C.obj k) :=
      Module.finrank_prod
    rw [hprod, Nat.cast_add]
  have hsum :
      ∑ k ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (k + 1) * (Module.finrank R ((mappingTorus C φ).obj (k + 1)) : ℤ) =
        ∑ k ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (k + 1) *
            ((Module.finrank R (C.obj (k + 1)) : ℤ) + (Module.finrank R (C.obj k) : ℤ)) :=
    Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [hsum, add_comm]
  change (Module.finrank R (C.obj 0) : ℤ) + _ = 0
  rw [alternating_telescope (fun k ↦ (Module.finrank R (C.obj k) : ℤ)) N]
  have hzero : Module.finrank R (C.obj (N + 1)) = 0 := Module.finrank_zero_of_subsingleton
  simp [hzero]

/-- Rank-nullity consequence: for any endomorphism `f` of a finite-dimensional vector space,
`dim(coker f) = dim(ker f)`. -/
theorem finrank_coker_eq_finrank_ker {K : Type v} [Field K] {V : Type u}
    [AddCommGroup V] [Module K V] [Module.Finite K V] (f : V →ₗ[K] V) :
    Module.finrank K (V ⧸ LinearMap.range f) = Module.finrank K (LinearMap.ker f) := by
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range f)
  have h2 := LinearMap.finrank_range_add_finrank_ker f
  omega

/-- Over a field `K`, the `0`-th Betti number of `mappingTorus C φ` equals
`dim ker(φ_* - id : H_0(C))`. -/
theorem finrank_mappingTorus_homology_zero {K : Type v} [Field K]
    (C : ChainComplex.{u} K) (φ : ChainMap C C) [Module.Finite K (Homology C 0)] :
    Module.finrank K (Homology (mappingTorus C φ) 0) =
      Module.finrank K (LinearMap.ker (monodromyDiff C φ 0)) := by
  rw [(wangDegreeZeroEquiv C φ).finrank_eq, finrank_coker_eq_finrank_ker]

/-- Over a field `K`, the `(n + 1)`-st Betti number of `mappingTorus C φ` equals
`dim ker(φ_* - id : H_{n+1}(C)) + dim ker(φ_* - id : H_n(C))`. -/
theorem finrank_mappingTorus_homology_succ {K : Type v} [Field K]
    (C : ChainComplex.{u} K) (φ : ChainMap C C) (n : ℕ)
    [Module.Finite K (Homology C n)] [Module.Finite K (Homology C (n + 1))] :
    Module.finrank K (Homology (mappingTorus C φ) (n + 1)) =
      Module.finrank K (LinearMap.ker (monodromyDiff C φ (n + 1))) +
        Module.finrank K (LinearMap.ker (monodromyDiff C φ n)) := by
  let b := Module.Basis.ofVectorSpace K (LinearMap.ker (monodromyDiff C φ n))
  let e := wangShortExactSplitOfBasis C φ n b
  rw [e.finrank_eq, Module.finrank_prod, finrank_coker_eq_finrank_ker]

/-- **Homology-level Euler characteristic vanishing**: directly from rank-nullity on the Wang
exact sequence, `eulerCharHomology (mappingTorus C φ) (N + 1) = 0` for any homologically bounded
complex with finite-dimensional homology over a field `K`. -/
theorem eulerCharHomology_mappingTorus_eq_zero {K : Type v} [Field K]
    (C : ChainComplex.{u} K) (φ : ChainMap C C) (N : ℕ)
    [∀ n, Module.Finite K (Homology C n)]
    (hbound : Subsingleton (Homology C (N + 1))) :
    eulerCharHomology (mappingTorus C φ) (N + 1) = 0 := by
  unfold eulerCharHomology
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, finrank_mappingTorus_homology_zero]
  have hsum :
      ∑ k ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (k + 1) * (Module.finrank K (Homology (mappingTorus C φ) (k + 1)) : ℤ) =
        ∑ k ∈ Finset.range (N + 1),
          (-1 : ℤ) ^ (k + 1) *
            ((Module.finrank K (LinearMap.ker (monodromyDiff C φ (k + 1))) : ℤ) +
              (Module.finrank K (LinearMap.ker (monodromyDiff C φ k)) : ℤ)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [finrank_mappingTorus_homology_succ, Nat.cast_add]
  rw [hsum, add_comm,
    alternating_telescope
      (fun k ↦ (Module.finrank K (LinearMap.ker (monodromyDiff C φ k)) : ℤ)) N]
  have hzero : Module.finrank K (LinearMap.ker (monodromyDiff C φ (N + 1))) = 0 :=
    Module.finrank_zero_of_subsingleton
  simp [hzero]

end EulerCharacteristic

/-! ### Fiber homology concentrated in degrees `0` and `1` -/

section DegreeZeroOne

variable {R : Type v} [CommRing R]

/-- Transporting a quotient `V₁ / range f₁` along a linear equivalence `e : V₁ ≃ₗ[R] V₂`
intertwining `f₁` and `f₂`. -/
def cokerEquivOfConj {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] (e : V₁ ≃ₗ[R] V₂)
    (f₁ : V₁ →ₗ[R] V₁) (f₂ : V₂ →ₗ[R] V₂) (h : ∀ x, e (f₁ x) = f₂ (e x)) :
    (V₁ ⧸ LinearMap.range f₁) ≃ₗ[R] (V₂ ⧸ LinearMap.range f₂) := by
  let toMap : (V₁ ⧸ LinearMap.range f₁) →ₗ[R] (V₂ ⧸ LinearMap.range f₂) :=
    Submodule.mapQ (LinearMap.range f₁) (LinearMap.range f₂) e.toLinearMap <| by
      rintro _ ⟨x, rfl⟩
      exact ⟨e x, (h x).symm⟩
  let invMap : (V₂ ⧸ LinearMap.range f₂) →ₗ[R] (V₁ ⧸ LinearMap.range f₁) :=
    Submodule.mapQ (LinearMap.range f₂) (LinearMap.range f₁) e.symm.toLinearMap <| by
      rintro _ ⟨y, rfl⟩
      refine ⟨e.symm y, ?_⟩
      apply e.injective
      simp [h]
  refine LinearEquiv.ofLinearMap toMap invMap ?_ ?_
  · apply LinearMap.ext
    intro q
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    simp [toMap, invMap]
  · apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ q
    simp [toMap, invMap]

/-- Transporting a kernel `ker f₁` along a linear equivalence `e : V₁ ≃ₗ[R] V₂` intertwining
`f₁` and `f₂`. -/
def kerEquivOfConj {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁]
    [AddCommGroup V₂] [Module R V₂] (e : V₁ ≃ₗ[R] V₂)
    (f₁ : V₁ →ₗ[R] V₁) (f₂ : V₂ →ₗ[R] V₂) (h : ∀ x, e (f₁ x) = f₂ (e x)) :
    LinearMap.ker f₁ ≃ₗ[R] LinearMap.ker f₂ where
  toFun x := ⟨e x.val, by
    change f₂ (e x.val) = 0
    rw [← h, x.property, map_zero]⟩
  invFun y := ⟨e.symm y.val, by
    change f₁ (e.symm y.val) = 0
    apply e.injective
    rw [h, e.apply_symm_apply, map_zero]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' _ _ := Subtype.ext (map_add e _ _)
  map_smul' _ _ := Subtype.ext (map_smul e _ _)

/-- For any chain complex `C` with `H_0(C) ≃ₗ[R] R` on which `φ_* = id`,
`H_0(mappingTorus C φ) ≃ₗ[R] R`. -/
def degree01HomologyZero (C : ChainComplex.{u} R) (φ : ChainMap C C)
    (e0 : Homology C 0 ≃ₗ[R] R) (hφ0 : φ.mapHomology 0 = LinearMap.id) :
    Homology (mappingTorus C φ) 0 ≃ₗ[R] R := by
  have hdiff : monodromyDiff C φ 0 = 0 := by
    rw [monodromyDiff, hφ0, sub_self]
  have hbot : LinearMap.range (monodromyDiff C φ 0) = ⊥ := by
    rw [hdiff, LinearMap.range_zero]
  exact (wangDegreeZeroEquiv C φ).trans
    ((Submodule.quotEquivOfEq _ _ hbot).trans ((Submodule.quotEquivOfEqBot ⊥ rfl).trans e0))

/-- For any chain complex `C` with `H_0(C) ≃ₗ[R] R` (`φ_* = id`) and `H_1(C) ≃ₗ[R] V`
(intertwining `φ_*` with `M : V →ₗ[R] V`),
`H_1(mappingTorus C φ) ≃ₗ[R] R × coker(M - id)`. -/
def degree01HomologyOne (C : ChainComplex.{u} R) (φ : ChainMap C C)
    {V : Type*} [AddCommGroup V] [Module R V] (M : V →ₗ[R] V)
    (e0 : Homology C 0 ≃ₗ[R] R) (hφ0 : φ.mapHomology 0 = LinearMap.id)
    (e1 : Homology C 1 ≃ₗ[R] V) (hφ1 : ∀ x, e1 (φ.mapHomology 1 x) = M (e1 x)) :
    Homology (mappingTorus C φ) 1 ≃ₗ[R] R × (V ⧸ LinearMap.range (M - LinearMap.id)) := by
  have hker0 : LinearMap.ker (monodromyDiff C φ 0) = ⊤ := by
    rw [monodromyDiff, hφ0, sub_self, LinearMap.ker_zero]
  let eKer0 : LinearMap.ker (monodromyDiff C φ 0) ≃ₗ[R] R :=
    (LinearEquiv.ofEq _ _ hker0).trans (Submodule.topEquiv.trans e0)
  let b0 : Module.Basis (Fin 1) R (LinearMap.ker (monodromyDiff C φ 0)) :=
    (Module.Basis.singleton (Fin 1) R).map eKer0.symm
  let eSplit := wangShortExactSplitOfBasis C φ 0 b0
  let eCoker := cokerEquivOfConj e1 (monodromyDiff C φ 1) (M - LinearMap.id) fun x ↦ by
    simp only [monodromyDiff, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hφ1]
  exact eSplit.trans ((LinearEquiv.prodCongr eCoker eKer0).trans (LinearEquiv.prodComm R _ _))

/-- For any chain complex `C` with `H_1(C) ≃ₗ[R] V` (intertwining `φ_*` with `M`) and `H_2(C) = 0`,
`H_2(mappingTorus C φ) ≃ₗ[R] ker(M - id)`. -/
def degree01HomologyTwo (C : ChainComplex.{u} R) (φ : ChainMap C C)
    {V : Type*} [AddCommGroup V] [Module R V] (M : V →ₗ[R] V)
    (e1 : Homology C 1 ≃ₗ[R] V) (hφ1 : ∀ x, e1 (φ.mapHomology 1 x) = M (e1 x))
    [Subsingleton (Homology C 2)] :
    Homology (mappingTorus C φ) 2 ≃ₗ[R] LinearMap.ker (M - LinearMap.id) :=
  (wangEquivKerOfSubsingleton C φ 1).trans
    (kerEquivOfConj e1 (monodromyDiff C φ 1) (M - LinearMap.id) fun x ↦ by
      simp only [monodromyDiff, LinearMap.sub_apply, LinearMap.id_apply, map_sub, hφ1])

/-- For any chain complex `C` with `H_{n+2}(C) = 0` for all `n`, `H_{n+3}(mappingTorus C φ) = 0`
for all `n`. -/
theorem degree01_homology_ge_three (C : ChainComplex.{u} R) (φ : ChainMap C C)
    [∀ n, Subsingleton (Homology C (n + 2))] (n : ℕ) :
    Subsingleton (Homology (mappingTorus C φ) (n + 3)) :=
  wangSubsingletonOfSubsingleton C φ (n + 2)

end DegreeZeroOne

/-! ### Cellular model for punctured surfaces / free groups `F_r` and matrix monodromies -/

section PuncturedSurfaceModel

variable (R : Type v) [CommRing R]

/-- Minimal cellular chain complex of a bouquet of `r` circles `∨_r S¹` (deformation retract of
an `(r + 1)`-punctured sphere): `R` in degree `0`, `Fin r → R` in degree `1`, `PUnit` in
degrees `≥ 2`, with zero differentials. -/
def puncturedSurfaceComplex (r : ℕ) : ChainComplex.{v, v} R where
  obj
    | 0 => R
    | 1 => Fin r → R
    | _ + 2 => PUnit
  addCommGroup
    | 0 => inferInstanceAs (AddCommGroup R)
    | 1 => inferInstanceAs (AddCommGroup (Fin r → R))
    | _ + 2 => inferInstanceAs (AddCommGroup PUnit)
  module
    | 0 => inferInstanceAs (Module R R)
    | 1 => inferInstanceAs (Module R (Fin r → R))
    | _ + 2 => inferInstanceAs (Module R PUnit)
  d _ := 0
  d_comp_d _ _ := rfl

instance puncturedSurfaceComplex_free (r : ℕ) :
    ∀ n, Module.Free R ((puncturedSurfaceComplex R r).obj n)
  | 0 => inferInstanceAs (Module.Free R R)
  | 1 => inferInstanceAs (Module.Free R (Fin r → R))
  | _ + 2 => inferInstanceAs (Module.Free R PUnit)

instance puncturedSurfaceComplex_finite (r : ℕ) :
    ∀ n, Module.Finite R ((puncturedSurfaceComplex R r).obj n)
  | 0 => inferInstanceAs (Module.Finite R R)
  | 1 => inferInstanceAs (Module.Finite R (Fin r → R))
  | _ + 2 => inferInstanceAs (Module.Finite R PUnit)

/-- Chain endomorphism of `puncturedSurfaceComplex R r` acting as `id` on degree `0` and `M` on
degree `1`. -/
def fiberMonodromy {r : ℕ} (M : (Fin r → R) →ₗ[R] (Fin r → R)) :
    ChainMap (puncturedSurfaceComplex R r) (puncturedSurfaceComplex R r) where
  f
    | 0 => LinearMap.id
    | 1 => M
    | _ + 2 => 0
  comm n x := by
    cases n with
    | zero =>
        change (0 : R) = LinearMap.id (0 : R)
        rfl
    | succ m =>
        cases m with
        | zero =>
            change (0 : Fin r → R) = M 0
            exact (map_zero M).symm
        | succ _ => rfl

/-- `H_0(puncturedSurfaceComplex R r) ≃ₗ[R] R`. -/
def puncturedSurfaceH0 (r : ℕ) :
    Homology (puncturedSurfaceComplex R r) 0 ≃ₗ[R] R :=
  let evalZ : (puncturedSurfaceComplex R r).cycles 0 →ₗ[R] R :=
    { toFun := fun z ↦ z.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let mkZ : R →ₗ[R] (puncturedSurfaceComplex R r).cycles 0 :=
    { toFun := fun v ↦ ⟨v, trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ evalZ <| by
      rintro z ⟨w, hw⟩
      exact hw.symm)
    ((homologyMk (puncturedSurfaceComplex R r) 0).comp mkZ)
    (LinearMap.ext fun _ ↦ rfl)
    (by
      ext z
      rfl)

/-- `H_1(puncturedSurfaceComplex R r) ≃ₗ[R] (Fin r → R)`. -/
def puncturedSurfaceH1 (r : ℕ) :
    Homology (puncturedSurfaceComplex R r) 1 ≃ₗ[R] (Fin r → R) :=
  let evalZ : (puncturedSurfaceComplex R r).cycles 1 →ₗ[R] (Fin r → R) :=
    { toFun := fun z ↦ z.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let mkZ : (Fin r → R) →ₗ[R] (puncturedSurfaceComplex R r).cycles 1 :=
    { toFun := fun v ↦ ⟨v, rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ evalZ <| by
      rintro z ⟨w, hw⟩
      exact hw.symm)
    ((homologyMk (puncturedSurfaceComplex R r) 1).comp mkZ)
    (LinearMap.ext fun _ ↦ rfl)
    (by
      ext z
      rfl)

/-- `H_{n+2}(puncturedSurfaceComplex R r) = 0` for all `n`. -/
instance puncturedSurface_H_ge_two (r n : ℕ) :
    Subsingleton (Homology (puncturedSurfaceComplex R r) (n + 2)) := by
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨⟨⟨⟩, _⟩, rfl⟩ := homologyMk_surjective _ (n + 2) a
  obtain ⟨⟨⟨⟩, _⟩, rfl⟩ := homologyMk_surjective _ (n + 2) b
  rfl

/-- `fiberMonodromy R M` induces the identity on `H_0`. -/
theorem fiberMonodromy_H0 {r : ℕ} (M : (Fin r → R) →ₗ[R] (Fin r → R)) :
    (fiberMonodromy R M).mapHomology 0 = LinearMap.id := by
  ext z
  rfl

/-- `fiberMonodromy R M` induces `M` on `H_1`. -/
theorem fiberMonodromy_H1 {r : ℕ} (M : (Fin r → R) →ₗ[R] (Fin r → R))
    (x : Homology (puncturedSurfaceComplex R r) 1) :
    puncturedSurfaceH1 R r ((fiberMonodromy R M).mapHomology 1 x) =
      M (puncturedSurfaceH1 R r x) := by
  obtain ⟨z, rfl⟩ := homologyMk_surjective _ 1 x
  rfl

/-- Integral mapping torus chain complex of an `r × r` integer monodromy matrix `A`. -/
def matrixMappingTorus {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) : ChainComplex.{0, 0} ℤ :=
  mappingTorus (puncturedSurfaceComplex ℤ r) (fiberMonodromy ℤ A.mulVecLin)

/-- `(A - 1).mulVecLin = A.mulVecLin - LinearMap.id`. -/
theorem mulVecLin_sub_one {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    (A - 1).mulVecLin = A.mulVecLin - LinearMap.id := by
  ext v i
  simp

/-- `H_0(matrixMappingTorus A) ≃ₗ[ℤ] ℤ`. -/
def matrixMappingTorusH0 {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    Homology (matrixMappingTorus A) 0 ≃ₗ[ℤ] ℤ :=
  degree01HomologyZero _ _ (puncturedSurfaceH0 ℤ r) (fiberMonodromy_H0 ℤ _)

/-- `H_1(matrixMappingTorus A) ≃ₗ[ℤ] ℤ × coker(A - I)`. -/
def matrixMappingTorusH1 {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    Homology (matrixMappingTorus A) 1 ≃ₗ[ℤ]
      ℤ × ((Fin r → ℤ) ⧸ LinearMap.range (A - 1).mulVecLin) := by
  rw [mulVecLin_sub_one]
  exact degree01HomologyOne _ _ A.mulVecLin
    (puncturedSurfaceH0 ℤ r) (fiberMonodromy_H0 ℤ _)
    (puncturedSurfaceH1 ℤ r) (fiberMonodromy_H1 ℤ _)

/-- `H_2(matrixMappingTorus A) ≃ₗ[ℤ] ker(A - I)`. -/
def matrixMappingTorusH2 {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    Homology (matrixMappingTorus A) 2 ≃ₗ[ℤ] LinearMap.ker (A - 1).mulVecLin := by
  rw [mulVecLin_sub_one]
  exact degree01HomologyTwo _ _ A.mulVecLin
    (puncturedSurfaceH1 ℤ r) (fiberMonodromy_H1 ℤ _)

/-- `H_{n+3}(matrixMappingTorus A) = 0` for every `n : ℕ`. -/
theorem matrixMappingTorus_H_ge_three {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (n : ℕ) :
    Subsingleton (Homology (matrixMappingTorus A) (n + 3)) :=
  degree01_homology_ge_three _ _ n

/-- Chain-level Euler characteristic of any `matrixMappingTorus A` vanishes: `χ = 0`. -/
theorem matrixMappingTorus_eulerCharChain {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) :
    eulerCharChain (matrixMappingTorus A) 2 = 0 :=
  eulerCharChain_mappingTorus_eq_zero (puncturedSurfaceComplex ℤ r)
    (fiberMonodromy ℤ A.mulVecLin) 1 (inferInstanceAs (Subsingleton PUnit))

end PuncturedSurfaceModel

/-! ### Explicit monodromy computations (`id`, `W_C`, `W_B`, Dehn twists, transvections, Anosov) -/

section ExplicitMonodromies

/-- Linear equivalence `(ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (Fin (r + 1) → ℤ)` via `Fin.cons`. -/
def finConsLinearEquiv (r : ℕ) : (ℤ × (Fin r → ℤ)) ≃ₗ[ℤ] (Fin (r + 1) → ℤ) where
  toFun p := Fin.cons p.fst p.snd
  invFun v := (v 0, Fin.tail v)
  left_inv p := Prod.ext rfl (by ext i; rfl)
  right_inv v := by
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  map_add' p q := by
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i
  map_smul' c p := by
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i

/-! #### Identity monodromy and `W_C` (Paper X, l. 6886–6903) -/

/-- `H_1(T(F_r, id)) ≃ₗ[ℤ] ℤ^{r+1}` for the product mapping torus `F_r × S¹`. -/
def idMappingTorusH1 (r : ℕ) :
    Homology (matrixMappingTorus (1 : Matrix (Fin r) (Fin r) ℤ)) 1 ≃ₗ[ℤ]
      (Fin (r + 1) → ℤ) := by
  have hzero : ((1 : Matrix (Fin r) (Fin r) ℤ) - 1).mulVecLin = 0 := by
    ext v i
    simp
  have hrange : LinearMap.range ((1 : Matrix (Fin r) (Fin r) ℤ) - 1).mulVecLin = ⊥ := by
    rw [hzero, LinearMap.range_zero]
  let eCoker :
      ((Fin r → ℤ) ⧸ LinearMap.range ((1 : Matrix (Fin r) (Fin r) ℤ) - 1).mulVecLin) ≃ₗ[ℤ]
        (Fin r → ℤ) :=
    (Submodule.quotEquivOfEq _ _ hrange).trans (Submodule.quotEquivOfEqBot ⊥ rfl)
  exact (matrixMappingTorusH1 (1 : Matrix (Fin r) (Fin r) ℤ)).trans
    ((LinearEquiv.prodCongr (LinearEquiv.refl ℤ ℤ) eCoker).trans (finConsLinearEquiv r))

/-- `H_2(T(F_r, id)) ≃ₗ[ℤ] ℤ^r` for the product mapping torus `F_r × S¹`. -/
def idMappingTorusH2 (r : ℕ) :
    Homology (matrixMappingTorus (1 : Matrix (Fin r) (Fin r) ℤ)) 2 ≃ₗ[ℤ] (Fin r → ℤ) := by
  have hzero : ((1 : Matrix (Fin r) (Fin r) ℤ) - 1).mulVecLin = 0 := by
    ext v i
    simp
  have hker : LinearMap.ker ((1 : Matrix (Fin r) (Fin r) ℤ) - 1).mulVecLin = ⊤ := by
    rw [hzero, LinearMap.ker_zero]
  exact (matrixMappingTorusH2 (1 : Matrix (Fin r) (Fin r) ℤ)).trans
    ((LinearEquiv.ofEq _ _ hker).trans Submodule.topEquiv)

/-- Monodromy matrix of `W_C` on `H_1(P; ℤ) ≃ ℤ²` (the `q`-filled 4-holed page is a 3-holed
sphere `P`, on which the full twist acts trivially on `H_1`). -/
def monodromyWC : Matrix (Fin 2) (Fin 2) ℤ := 1

/-- Chain complex model of the mapping torus `W_C` (Paper X, l. 6886–6903). -/
def complexWC : ChainComplex.{0, 0} ℤ := matrixMappingTorus monodromyWC

/-- `H_0(W_C; ℤ) ≃ₗ[ℤ] ℤ`. -/
def homologyZeroWC : Homology complexWC 0 ≃ₗ[ℤ] ℤ :=
  matrixMappingTorusH0 monodromyWC

/-- `H_1(W_C; ℤ) ≃ₗ[ℤ] ℤ³` (free of rank `3`, Paper X l. 6886–6903). -/
def homologyOneWC : Homology complexWC 1 ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  idMappingTorusH1 2

/-- `H_2(W_C; ℤ) ≃ₗ[ℤ] ℤ²` (free of rank `2`, Paper X l. 6886–6903). -/
def homologyTwoWC : Homology complexWC 2 ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  idMappingTorusH2 2

/-- `H_n(W_C; ℤ) = 0` for `n ≥ 3`. -/
theorem H_ge_three_WC (n : ℕ) : Subsingleton (Homology complexWC (n + 3)) :=
  matrixMappingTorus_H_ge_three monodromyWC n

/-- `rank H_0(W_C) = 1`, `rank H_1(W_C) = 3`, `rank H_2(W_C) = 2`, and `1 - 3 + 2 = 0`. -/
theorem betti_WC :
    Module.finrank ℤ (Homology complexWC 0) = 1 ∧
      Module.finrank ℤ (Homology complexWC 1) = 3 ∧
      Module.finrank ℤ (Homology complexWC 2) = 2 ∧
      (Module.finrank ℤ (Homology complexWC 0) : ℤ) -
        (Module.finrank ℤ (Homology complexWC 1) : ℤ) +
        (Module.finrank ℤ (Homology complexWC 2) : ℤ) = 0 := by
  have h0 : Module.finrank ℤ (Homology complexWC 0) = 1 := by
    rw [homologyZeroWC.finrank_eq, Module.finrank_self]
  have h1 : Module.finrank ℤ (Homology complexWC 1) = 3 := by
    rw [homologyOneWC.finrank_eq, Module.finrank_fin_fun]
  have h2 : Module.finrank ℤ (Homology complexWC 2) = 2 := by
    rw [homologyTwoWC.finrank_eq, Module.finrank_fin_fun]
  exact ⟨h0, h1, h2, by omega⟩

/-! #### Half-twist monodromy `W_B` on `ℤ³` (Paper X, l. 6886–6903) -/

/-- Monodromy matrix of `W_B` on `H_1(F; ℤ) ≃ ℤ³`: the half-twist on the four-holed page `F`
exchanging the two cuffs `p ↔ q` and fixing `y, z`. -/
def monodromyWB : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, 0; 1, 0, 0; 0, 0, 1]

/-- `monodromyWB` is an involution (`M_B² = I`), hence lies in `GL_3(ℤ)`. -/
theorem monodromyWB_sq : monodromyWB * monodromyWB = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `det(monodromyWB) = -1`. -/
theorem monodromyWB_det : monodromyWB.det = -1 := by
  decide

/-- Chain complex model of the mapping torus `W_B` (Paper X, l. 6886–6903). -/
def complexWB : ChainComplex.{0, 0} ℤ := matrixMappingTorus monodromyWB

/-- Explicit action of `monodromyWB - 1` on `ℤ³`: `(a, b, c) ↦ (b - a, a - b, 0)`. -/
theorem monodromyWB_sub_one_apply (v : Fin 3 → ℤ) :
    (monodromyWB - 1).mulVecLin v = ![v 1 - v 0, v 0 - v 1, 0] := by
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, monodromyWB]

/-- Explicit cokernel `coker(M_B - I) ≃ₗ[ℤ] ℤ²` via `(a, b, c) ↦ (a + b, c)`. -/
def cokerMonodromyWBSubOne :
    ((Fin 3 → ℤ) ⧸ LinearMap.range (monodromyWB - 1).mulVecLin) ≃ₗ[ℤ] (Fin 2 → ℤ) := by
  let q : (Fin 3 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun v ↦ ![v 0 + v 1, v 2]
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · simp; abel
        · simp
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [mul_add] }
  have hsurj : Function.Surjective q := fun w ↦
    ⟨![w 0, 0, w 1], by ext i; fin_cases i <;> simp [q]⟩
  have hker : LinearMap.ker q = LinearMap.range (monodromyWB - 1).mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hv
      have h0 : v 0 + v 1 = 0 := congrFun hv 0
      have h2 : v 2 = 0 := congrFun hv 1
      refine ⟨![0, v 0, 0], ?_⟩
      rw [monodromyWB_sub_one_apply]
      ext i
      fin_cases i
      · simp
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_sub]
        change -v 0 = v 1
        omega
      · simp [h2]
    · rintro ⟨u, rfl⟩
      rw [monodromyWB_sub_one_apply]
      ext i
      fin_cases i <;> simp [q]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective q hsurj)

/-- Explicit kernel `ker(M_B - I) ≃ₗ[ℤ] ℤ²` via `(a, a, c) ↔ (a, c)`. -/
def kerMonodromyWBSubOne :
    LinearMap.ker (monodromyWB - 1).mulVecLin ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![v.val 0, v.val 2]
  invFun w := ⟨![w 0, w 0, w 1], by
    rw [LinearMap.mem_ker, monodromyWB_sub_one_apply]
    ext i
    fin_cases i <;> simp⟩
  left_inv v := by
    apply Subtype.ext
    have hv : (monodromyWB - 1).mulVecLin v.val = 0 := v.property
    rw [monodromyWB_sub_one_apply] at hv
    have h01 : v.val 1 - v.val 0 = 0 := congrFun hv 0
    ext i
    fin_cases i
    · rfl
    · change v.val 0 = v.val 1
      omega
    · rfl
  right_inv w := by
    ext i
    fin_cases i <;> rfl
  map_add' _ _ := by
    ext i
    fin_cases i <;> rfl
  map_smul' _ _ := by
    ext i
    fin_cases i <;> rfl

/-- `H_0(W_B; ℤ) ≃ₗ[ℤ] ℤ`. -/
def homologyZeroWB : Homology complexWB 0 ≃ₗ[ℤ] ℤ :=
  matrixMappingTorusH0 monodromyWB

/-- `H_1(W_B; ℤ) ≃ₗ[ℤ] ℤ³` (free of rank `3`, Paper X l. 6886–6903). -/
def homologyOneWB : Homology complexWB 1 ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  (matrixMappingTorusH1 monodromyWB).trans
    ((LinearEquiv.prodCongr (LinearEquiv.refl ℤ ℤ) cokerMonodromyWBSubOne).trans
      (finConsLinearEquiv 2))

/-- `H_2(W_B; ℤ) ≃ₗ[ℤ] ℤ²` (free of rank `2`, Paper X l. 6886–6903). -/
def homologyTwoWB : Homology complexWB 2 ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (matrixMappingTorusH2 monodromyWB).trans kerMonodromyWBSubOne

/-- `H_n(W_B; ℤ) = 0` for `n ≥ 3`. -/
theorem H_ge_three_WB (n : ℕ) : Subsingleton (Homology complexWB (n + 3)) :=
  matrixMappingTorus_H_ge_three monodromyWB n

/-- `rank H_0(W_B) = 1`, `rank H_1(W_B) = 3`, `rank H_2(W_B) = 2`, and `1 - 3 + 2 = 0`. -/
theorem betti_WB :
    Module.finrank ℤ (Homology complexWB 0) = 1 ∧
      Module.finrank ℤ (Homology complexWB 1) = 3 ∧
      Module.finrank ℤ (Homology complexWB 2) = 2 ∧
      (Module.finrank ℤ (Homology complexWB 0) : ℤ) -
        (Module.finrank ℤ (Homology complexWB 1) : ℤ) +
        (Module.finrank ℤ (Homology complexWB 2) : ℤ) = 0 := by
  have h0 : Module.finrank ℤ (Homology complexWB 0) = 1 := by
    rw [homologyZeroWB.finrank_eq, Module.finrank_self]
  have h1 : Module.finrank ℤ (Homology complexWB 1) = 3 := by
    rw [homologyOneWB.finrank_eq, Module.finrank_fin_fun]
  have h2 : Module.finrank ℤ (Homology complexWB 2) = 2 := by
    rw [homologyTwoWB.finrank_eq, Module.finrank_fin_fun]
  exact ⟨h0, h1, h2, by omega⟩

/-! #### `k`-fold Dehn twist `!![1, k; 0, 1] ∈ SL_2(ℤ)` and explicit torsion detection -/

/-- The `k`-fold Dehn twist / transvection matrix `[[1, k], [0, 1]] ∈ SL_2(ℤ)`. -/
def dehnTwistMatrix (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, k; 0, 1]

/-- `det(dehnTwistMatrix k) = 1`. -/
theorem dehnTwistMatrix_det (k : ℤ) : (dehnTwistMatrix k).det = 1 := by
  simp [dehnTwistMatrix, Matrix.det_fin_two]

/-- `dehnTwistMatrix k` is inverted by `dehnTwistMatrix (-k)`. -/
theorem dehnTwistMatrix_mul_neg (k : ℤ) : dehnTwistMatrix k * dehnTwistMatrix (-k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dehnTwistMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit action of `dehnTwistMatrix k - 1` on `ℤ²`: `(a, b) ↦ (k * b, 0)`. -/
theorem dehnTwist_sub_one_apply (k : ℤ) (v : Fin 2 → ℤ) :
    (dehnTwistMatrix k - 1).mulVecLin v = ![k * v 1, 0] := by
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_two, dehnTwistMatrix]

/-- Explicit cokernel `coker(T_k - I) ≃ₗ[ℤ] ZMod k × ℤ`, detecting exact `k`-torsion. -/
def cokerDehnTwistSubOne (k : ℕ) :
    ((Fin 2 → ℤ) ⧸ LinearMap.range (dehnTwistMatrix (k : ℤ) - 1).mulVecLin) ≃ₗ[ℤ]
      ZMod k × ℤ := by
  let q : (Fin 2 → ℤ) →ₗ[ℤ] ZMod k × ℤ :=
    { toFun := fun v ↦ ((v 0 : ZMod k), v 1)
      map_add' := fun u v ↦ by
        apply Prod.ext
        · simp [Int.cast_add]
        · rfl
      map_smul' := fun c v ↦ by
        apply Prod.ext
        · simp [zsmul_eq_mul]
        · simp }
  have hsurj : Function.Surjective q := fun ⟨a, b⟩ ↦ by
    obtain ⟨a₀, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨![a₀, b], rfl⟩
  have hker : LinearMap.ker q = LinearMap.range (dehnTwistMatrix (k : ℤ) - 1).mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hv
      have h0 : (v 0 : ZMod k) = 0 := congrArg Prod.fst hv
      have h1 : v 1 = 0 := congrArg Prod.snd hv
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      obtain ⟨c, hc⟩ := h0
      refine ⟨![0, c], ?_⟩
      rw [dehnTwist_sub_one_apply]
      ext i
      fin_cases i
      · simpa using hc.symm
      · simpa using h1.symm
    · rintro ⟨u, rfl⟩
      rw [dehnTwist_sub_one_apply]
      apply Prod.ext
      · change (((k : ℤ) * u 1 : ℤ) : ZMod k) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_mul_right _ _
      · rfl
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective q hsurj)

/-- Explicit kernel `ker(T_k - I) ≃ₗ[ℤ] ℤ` whenever `k ≠ 0`. -/
def kerDehnTwistSubOne {k : ℤ} (hk : k ≠ 0) :
    LinearMap.ker (dehnTwistMatrix k - 1).mulVecLin ≃ₗ[ℤ] ℤ where
  toFun v := v.val 0
  invFun a := ⟨![a, 0], by
    rw [LinearMap.mem_ker, dehnTwist_sub_one_apply]
    ext i
    fin_cases i <;> simp⟩
  left_inv v := by
    apply Subtype.ext
    have hv : (dehnTwistMatrix k - 1).mulVecLin v.val = 0 := v.property
    rw [dehnTwist_sub_one_apply] at hv
    have hmul : k * v.val 1 = 0 := congrFun hv 0
    have hv1 : v.val 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hk
    ext i
    fin_cases i
    · rfl
    · simpa using hv1.symm
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `H_1` of the `k`-fold Dehn-twist mapping torus on the punctured torus is
`ℤ × (ZMod k × ℤ)` (exhibiting `k`-torsion for `k ≥ 2`). -/
def dehnTwistMappingTorusH1 (k : ℕ) :
    Homology (matrixMappingTorus (dehnTwistMatrix (k : ℤ))) 1 ≃ₗ[ℤ] ℤ × (ZMod k × ℤ) :=
  (matrixMappingTorusH1 (dehnTwistMatrix (k : ℤ))).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℤ ℤ) (cokerDehnTwistSubOne k))

/-- `H_2` of the `k`-fold Dehn-twist mapping torus (`k ≠ 0`) is `ℤ`. -/
def dehnTwistMappingTorusH2 {k : ℤ} (hk : k ≠ 0) :
    Homology (matrixMappingTorus (dehnTwistMatrix k)) 2 ≃ₗ[ℤ] ℤ :=
  (matrixMappingTorusH2 (dehnTwistMatrix k)).trans (kerDehnTwistSubOne hk)

/-- For a single Dehn twist (`k = 1`), `H_1 ≃ₗ[ℤ] ℤ²` is torsion-free. -/
def dehnTwistOneH1 :
    Homology (matrixMappingTorus (dehnTwistMatrix 1)) 1 ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  let eZMod1 : (ZMod 1 × ℤ) ≃ₗ[ℤ] ℤ :=
    { toFun := Prod.snd
      invFun := fun b ↦ (0, b)
      left_inv := fun ⟨a, _⟩ ↦ Prod.ext (Subsingleton.elim 0 a) rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (dehnTwistMappingTorusH1 1).trans
    ((LinearEquiv.prodCongr (LinearEquiv.refl ℤ ℤ)
        (eZMod1.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ).symm)).trans
      (finConsLinearEquiv 1))

/-! #### Rank-1 unipotent transvection `!![1, k, 0; 0, 1, 0; 0, 0, 1] ∈ SL_3(ℤ)` -/

/-- Rank-1 unipotent transvection `U_k = I + k E_{01} ∈ SL_3(ℤ)`. -/
def transvection3Matrix (k : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, k, 0; 0, 1, 0; 0, 0, 1]

/-- `det(transvection3Matrix k) = 1`. -/
theorem transvection3Matrix_det (k : ℤ) : (transvection3Matrix k).det = 1 := by
  simp [transvection3Matrix, Matrix.det_fin_three]

/-- Explicit action of `transvection3Matrix k - 1` on `ℤ³`: `(a, b, c) ↦ (k * b, 0, 0)`. -/
theorem transvection3_sub_one_apply (k : ℤ) (v : Fin 3 → ℤ) :
    (transvection3Matrix k - 1).mulVecLin v = ![k * v 1, 0, 0] := by
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, transvection3Matrix]

/-- Explicit cokernel `coker(U_k - I) ≃ₗ[ℤ] ZMod k × ℤ²`. -/
def cokerTransvection3SubOne (k : ℕ) :
    ((Fin 3 → ℤ) ⧸ LinearMap.range (transvection3Matrix (k : ℤ) - 1).mulVecLin) ≃ₗ[ℤ]
      ZMod k × (Fin 2 → ℤ) := by
  let q : (Fin 3 → ℤ) →ₗ[ℤ] ZMod k × (Fin 2 → ℤ) :=
    { toFun := fun v ↦ ((v 0 : ZMod k), ![v 1, v 2])
      map_add' := fun u v ↦ by
        apply Prod.ext
        · simp [Int.cast_add]
        · ext i; fin_cases i <;> rfl
      map_smul' := fun c v ↦ by
        apply Prod.ext
        · simp [zsmul_eq_mul]
        · ext i; fin_cases i <;> simp }
  have hsurj : Function.Surjective q := fun ⟨a, w⟩ ↦ by
    obtain ⟨a₀, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨![a₀, w 0, w 1], Prod.ext rfl ?_⟩
    ext i
    fin_cases i <;> rfl
  have hker :
      LinearMap.ker q = LinearMap.range (transvection3Matrix (k : ℤ) - 1).mulVecLin := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hv
      have h0 : (v 0 : ZMod k) = 0 := congrArg Prod.fst hv
      have hw : ![v 1, v 2] = 0 := congrArg Prod.snd hv
      have h1 : v 1 = 0 := congrFun hw 0
      have h2 : v 2 = 0 := congrFun hw 1
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      obtain ⟨c, hc⟩ := h0
      refine ⟨![0, c, 0], ?_⟩
      rw [transvection3_sub_one_apply]
      ext i
      fin_cases i
      · simpa using hc.symm
      · simpa using h1.symm
      · simpa using h2.symm
    · rintro ⟨u, rfl⟩
      rw [transvection3_sub_one_apply]
      apply Prod.ext
      · change (((k : ℤ) * u 1 : ℤ) : ZMod k) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact dvd_mul_right _ _
      · ext i
        fin_cases i <;> rfl
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective q hsurj)

/-- Explicit kernel `ker(U_k - I) ≃ₗ[ℤ] ℤ²` whenever `k ≠ 0`. -/
def kerTransvection3SubOne {k : ℤ} (hk : k ≠ 0) :
    LinearMap.ker (transvection3Matrix k - 1).mulVecLin ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![v.val 0, v.val 2]
  invFun w := ⟨![w 0, 0, w 1], by
    rw [LinearMap.mem_ker, transvection3_sub_one_apply]
    ext i
    fin_cases i <;> simp⟩
  left_inv v := by
    apply Subtype.ext
    have hv : (transvection3Matrix k - 1).mulVecLin v.val = 0 := v.property
    rw [transvection3_sub_one_apply] at hv
    have hmul : k * v.val 1 = 0 := congrFun hv 0
    have hv1 : v.val 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hk
    ext i
    fin_cases i
    · rfl
    · simpa using hv1.symm
    · rfl
  right_inv w := by
    ext i
    fin_cases i <;> rfl
  map_add' _ _ := by
    ext i
    fin_cases i <;> rfl
  map_smul' _ _ := by
    ext i
    fin_cases i <;> rfl

/-- For the primitive transvection `U_1 = I + E_{01}` on `ℤ³`, `H_1 ≃ₗ[ℤ] ℤ³`. -/
def transvection3OneH1 :
    Homology (matrixMappingTorus (transvection3Matrix 1)) 1 ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  let eZMod1 : (ZMod 1 × (Fin 2 → ℤ)) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := Prod.snd
      invFun := fun w ↦ (0, w)
      left_inv := fun ⟨a, _⟩ ↦ Prod.ext (Subsingleton.elim 0 a) rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  (matrixMappingTorusH1 (transvection3Matrix 1)).trans
    ((LinearEquiv.prodCongr (LinearEquiv.refl ℤ ℤ)
      ((cokerTransvection3SubOne 1).trans eZMod1)).trans (finConsLinearEquiv 2))

/-- For any nonzero transvection `U_k` (`k ≠ 0`) on `ℤ³`, `H_2 ≃ₗ[ℤ] ℤ²`. -/
def transvection3H2 {k : ℤ} (hk : k ≠ 0) :
    Homology (matrixMappingTorus (transvection3Matrix k)) 2 ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  (matrixMappingTorusH2 (transvection3Matrix k)).trans (kerTransvection3SubOne hk)

/-! #### Unimodular `A - 1` monodromies (figure-eight knot and trefoil) -/

/-- Whenever `det(A - I)` is a unit in `ℤ` (`±1`), `H_1(matrixMappingTorus A) ≃ₗ[ℤ] ℤ`. -/
def unimodularDiffH1 {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (hunit : IsUnit (A - 1).det) :
    Homology (matrixMappingTorus A) 1 ≃ₗ[ℤ] ℤ := by
  have hsurj : Function.Surjective (A - 1).mulVecLin := by
    intro y
    refine ⟨(A - 1)⁻¹.mulVecLin y, ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv _ hunit,
      Matrix.mulVecLin_one, LinearMap.id_apply]
  have hrange : LinearMap.range (A - 1).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have : Subsingleton ((Fin r → ℤ) ⧸ LinearMap.range (A - 1).mulVecLin) := by
    rw [hrange]
    infer_instance
  let eDrop :
      (ℤ × ((Fin r → ℤ) ⧸ LinearMap.range (A - 1).mulVecLin)) ≃ₗ[ℤ] ℤ :=
    { toFun := Prod.fst
      invFun := fun a ↦ (a, 0)
      left_inv := fun ⟨_, q⟩ ↦ Prod.ext rfl (Subsingleton.elim 0 q)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (matrixMappingTorusH1 A).trans eDrop

/-- Whenever `det(A - I)` is a unit in `ℤ` (`±1`), `H_2(matrixMappingTorus A) = 0`. -/
theorem unimodularDiff_H2 {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ)
    (hunit : IsUnit (A - 1).det) :
    Subsingleton (Homology (matrixMappingTorus A) 2) := by
  have hinj : Function.Injective (A - 1).mulVecLin := by
    intro x y hxy
    have hmul := congrArg (A - 1)⁻¹.mulVecLin hxy
    simpa only [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,
      Matrix.nonsing_inv_mul _ hunit, Matrix.mulVecLin_one, LinearMap.id_apply] using hmul
  have hker : LinearMap.ker (A - 1).mulVecLin = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have : Subsingleton (LinearMap.ker (A - 1).mulVecLin) := by
    rw [hker]
    infer_instance
  exact (matrixMappingTorusH2 A).toEquiv.subsingleton

/-- Pseudo-Anosov monodromy `!![2, 1; 1, 1] ∈ SL_2(ℤ)` of the figure-eight knot complement. -/
def figureEightMonodromy : Matrix (Fin 2) (Fin 2) ℤ :=
  !![2, 1; 1, 1]

/-- `H_1` of the figure-eight knot mapping torus is `ℤ`. -/
def figureEightH1 :
    Homology (matrixMappingTorus figureEightMonodromy) 1 ≃ₗ[ℤ] ℤ :=
  unimodularDiffH1 figureEightMonodromy (by
    have h : (figureEightMonodromy - 1).det = -1 := by decide
    rw [h]
    exact isUnit_one.neg)

/-- `H_2` of the figure-eight knot mapping torus is `0`. -/
theorem figureEight_H2 :
    Subsingleton (Homology (matrixMappingTorus figureEightMonodromy) 2) :=
  unimodularDiff_H2 figureEightMonodromy (by
    have h : (figureEightMonodromy - 1).det = -1 := by decide
    rw [h]
    exact isUnit_one.neg)

/-- Order-`6` periodic monodromy `!![1, -1; 1, 0] ∈ SL_2(ℤ)` of the trefoil knot complement. -/
def trefoilMonodromy : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, -1; 1, 0]

/-- `H_1` of the trefoil knot mapping torus is `ℤ`. -/
def trefoilH1 :
    Homology (matrixMappingTorus trefoilMonodromy) 1 ≃ₗ[ℤ] ℤ :=
  unimodularDiffH1 trefoilMonodromy (by
    have h : (trefoilMonodromy - 1).det = 1 := by decide
    rw [h]
    exact isUnit_one)

/-- `H_2` of the trefoil knot mapping torus is `0`. -/
theorem trefoil_H2 :
    Subsingleton (Homology (matrixMappingTorus trefoilMonodromy) 2) :=
  unimodularDiff_H2 trefoilMonodromy (by
    have h : (trefoilMonodromy - 1).det = 1 := by decide
    rw [h]
    exact isUnit_one)

end ExplicitMonodromies

end ExoticS4.MappingTorusHomology
