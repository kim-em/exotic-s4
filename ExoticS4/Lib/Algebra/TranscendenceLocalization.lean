/-
Transcendence in a localization.

The powers of a `k`-transcendental element stay linearly independent over `k` after localizing
the ambient domain at a submonoid of non-zero-divisors. The existing
`ExoticS4.linearIndependent_pow_of_transcendental` proves linear independence in the original
ring; this file carries the same conclusion into a localization. The transcendence input to the
proof of Theorem 1.2 (X l.8177-8180, item 6 of the proof sketch; ledger row A.2 in PLAN.md) uses
the conclusion in the localized chart ring.
-/
module

public import Mathlib
public import ExoticS4.Lib.Algebra.Toolkit

/-!
# Transcendence in a localization

If `t` is transcendental over a field `k` in a commutative ring `A`, and `S ⊆ A` is a submonoid
of non-zero-divisors, then the powers of `algebraMap A (Localization S) t` are linearly
independent over `k`, with `k` mapped into the localization.

The hypothesis on `S` is needed for injectivity of `A → Localization S`. Mathlib's
`IsLocalization.LinearIndependent.localization_localization` instead localizes the base ring;
here the base field is fixed, so injectivity of `k → Localization S` follows from `A → S`
being injective and `k` mapping into `A`.

Paper citation: X l.8177-8180 (item 6 of the proof of Theorem 1.2), where `A_f` is the
localization of the order-zero chart ring at the denominators and the linear independence of
the powers of `t` in `A_f` over `k` is the algebraic input to the independence of the classes
`c_j`.
-/

@[expose] public section

namespace ExoticS4

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- With `hS : S ≤ nonZeroDivisors A`, the composite `k → A → Localization S` is injective,
hence so is `k → Localization S` (they agree by the scalar tower). Requires `A` to be
nontrivial; no `IsDomain` hypothesis is needed.

Paper: X l.8177-8180 (A.2 in PLAN.md). -/
theorem injective_comp_algebraMap_localization {S : Submonoid A} [Nontrivial A]
    (hS : S ≤ nonZeroDivisors A) :
    Function.Injective ((algebraMap A (Localization S)) ∘ (algebraMap k A)) :=
  (IsLocalization.injective (M := S) (R := A) (S := Localization S) hS).comp
    (algebraMap k A).injective

/-- A `k`-linearly independent family in `A` remains `k`-linearly independent in
`Localization S` for `S` a submonoid of non-zero-divisors. Requires `A` nontrivial; no
`IsDomain` hypothesis is needed, only `S ≤ nonZeroDivisors A`, via `IsLocalization.injective`. -/
theorem linearIndependent_map_localization {ι : Type*} {S : Submonoid A} [Nontrivial A]
    (hS : S ≤ nonZeroDivisors A) {v : ι → A}
    (hv : LinearIndependent k v) :
    LinearIndependent k (fun i => algebraMap A (Localization S) (v i)) := by
  have hinj : Function.Injective (algebraMap A (Localization S)) :=
    IsLocalization.injective (M := S) (R := A) (S := Localization S) hS
  let f : A →ₗ[k] (Localization S) :=
    { toFun := algebraMap A (Localization S)
      map_add' := fun x y => map_add _ x y
      map_smul' := fun c x => by
        simp only [Algebra.smul_def, RingHom.id_apply, map_mul]
        rw [← IsScalarTower.algebraMap_apply k A (Localization S) c] }
  have hinjf : Function.Injective f := fun x y h => hinj h
  exact hv.map' f (LinearMap.ker_eq_bot.mpr hinjf)

/-- The powers of a `k`-transcendental element stay `k`-linearly independent in `Localization S`
when `S` consists of non-zero-divisors. Paper: X l.8177-8180 (A.2 in PLAN.md); used for the
localized chart ring in the proof of Theorem 1.2.
Requires `A` nontrivial; no `IsDomain` hypothesis is needed. -/
theorem linearIndependent_pow_of_transcendental_localization {S : Submonoid A} [Nontrivial A]
    (hS : S ≤ nonZeroDivisors A)
    (t : A) (ht : Transcendental k t) :
    LinearIndependent k (fun j : ℕ => (algebraMap A (Localization S) t) ^ j) := by
  have hpow := linearIndependent_pow_of_transcendental (k := k) (A := A) t ht
  have hmap := linearIndependent_map_localization (k := k) (A := A) hS hpow
  simpa [map_pow] using hmap

end ExoticS4
