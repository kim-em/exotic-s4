/-
Smooth localized infinite arc ring `ArcRingLoc F e`, polynomial isomorphism
`arcRingEquivMvPolynomial`, domain transfer `isDomain_arcRing_of_isDomain`, and the
Hensel–arc bijection (Paper X §10.1, Lemma 10.1, l.3852, l.6031, l.6090).
-/
module

public import ExoticS4.Lib.Algebra.SmoothJetBundleIso
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Smooth Localized Arc Rings and Domain Transfer (Paper X Lemma 10.1)

Continuing `ExoticS4.Lib.Algebra.SmoothJetBundleIso` (and publicly re-exporting the entire
multivariate Taylor, Hensel lifting, and smooth jet/arc bundle library): proves
`arcRingEquivMvPolynomial`, `isDomain_arcRing_of_isDomain`, and `arcRingLocHomEquivFreeSeries`
(Paper X §10.1, Lemma 10.1, l.3852, l.6031, l.6090).
-/

@[expose] public noncomputable section

namespace ExoticS4.SmoothJetBundleHensel

open scoped BigOperators
open MvPolynomial

section ArcRings

variable {R : Type*} [CommRing R]

/-! #### 5.1 Smooth Localized Arc Ring `ArcRingLoc F e`, Polynomial Isomorphism & Domain Transfer -/

/-- The Jacobian minor element in the infinite arc ring `ArcRing F`, pulled back from
`JetRing F 0`. -/
def arcMinor {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) :
    ArcRing F :=
  jetToArc F 0 (jetMinor₀ F e)

@[simp]
theorem jetToArc_jetMinor {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    jetToArc F N (jetMinor F e N) = arcMinor F e := by
  unfold jetMinor arcMinor
  rw [← AlgHom.comp_apply, jetToArc_comp_transition]

/-- The smooth localized infinite-order arc ring
`ArcRingLoc F e := Localization.Away (arcMinor F e)`. -/
abbrev ArcRingLoc {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : Type _ :=
  Localization.Away (arcMinor F e)

/-- Canonical localization map `ArcRing F →ₐ[R] ArcRingLoc F e`. -/
def arcLocMk {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) :
    ArcRing F →ₐ[R] ArcRingLoc F e :=
  IsScalarTower.toAlgHom R (ArcRing F) (ArcRingLoc F e)

/-- The image of the arc variable `X_{j, k}` in `ArcRingLoc F e`. -/
def arcLocVar {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (j : Fin n) (k : ℕ) : ArcRingLoc F e :=
  arcLocMk F e (arcRingVar F j k)

theorem arcRingLoc_algHom_ext {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    {φ ψ : ArcRingLoc F e →ₐ[R] S}
    (h : ∀ j k, φ (arcLocVar F e j k) = ψ (arcLocVar F e j k)) :
    φ = ψ := by
  have harc : φ.comp (arcLocMk F e) = ψ.comp (arcLocMk F e) := arcRing_algHom_ext F h
  have hring : φ.toRingHom.comp (algebraMap (ArcRing F) (ArcRingLoc F e)) =
      ψ.toRingHom.comp (algebraMap (ArcRing F) (ArcRingLoc F e)) :=
    congrArg AlgHom.toRingHom harc
  exact AlgHom.toRingHom_injective
    (IsLocalization.ringHom_ext (Submonoid.powers (arcMinor F e)) hring)

/-- Canonical `R`-algebra map `jetToArcLoc F e N : JetRingLoc F e N →ₐ[R] ArcRingLoc F e`. -/
def jetToArcLoc {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (N : ℕ) : JetRingLoc F e N →ₐ[R] ArcRingLoc F e :=
  IsLocalization.Away.liftAlgHom (jetMinor F e N)
    (f := (arcLocMk F e).comp (jetToArc F N))
    (by
      rw [AlgHom.comp_apply, jetToArc_jetMinor]
      exact IsLocalization.Away.algebraMap_isUnit (arcMinor F e))

@[simp]
theorem jetToArcLoc_mk {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (x : JetRing F N) :
    jetToArcLoc F e N (jetLocMk F e N x) = arcLocMk F e (jetToArc F N x) := by
  unfold jetToArcLoc jetLocMk
  exact IsLocalization.Away.lift_eq (jetMinor F e N)
    (g := ((arcLocMk F e).comp (jetToArc F N)).toRingHom)
    (by
      change IsUnit (arcLocMk F e (jetToArc F N (jetMinor F e N)))
      rw [jetToArc_jetMinor]
      exact IsLocalization.Away.algebraMap_isUnit (arcMinor F e)) x

@[simp]
theorem jetToArcLoc_var {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) (j : Fin n) (k : Fin (N + 1)) :
    jetToArcLoc F e N (jetLocVar F e N j k) = arcLocVar F e j (k : ℕ) := by
  simp [jetLocVar, arcLocVar]

theorem jetToArcLoc_comp_transition {m n d M N : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (hMN : M ≤ N) :
    (jetToArcLoc F e N).comp (jetTransitionLoc F e hMN) = jetToArcLoc F e M := by
  apply jetRingLoc_algHom_ext
  intro j k
  simp

/-- Canonical `JetRingLoc F e 0`-algebra structure on `ArcRingLoc F e` via `jetToArcLoc F e 0`. -/
instance instAlgebraArcRingLocBase {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) : Algebra (JetRingLoc F e 0) (ArcRingLoc F e) :=
  (jetToArcLoc F e 0).toRingHom.toAlgebra

instance instIsScalarTowerArcRingLocBase {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    IsScalarTower R (JetRingLoc F e 0) (ArcRingLoc F e) :=
  IsScalarTower.of_algebraMap_eq fun r => ((jetToArcLoc F e 0).commutes r).symm

/-- `JetRingLoc F e 0`-algebra homomorphism
`JetRingLoc F e N →ₐ[JetRingLoc F e 0] ArcRingLoc F e`. -/
def jetToArcLocBase {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    (N : ℕ) : JetRingLoc F e N →ₐ[JetRingLoc F e 0] ArcRingLoc F e where
  toRingHom := (jetToArcLoc F e N).toRingHom
  commutes' x := by
    rw [algebraMap_jetRingLocBase_apply]
    change (jetToArcLoc F e N).comp (jetTransitionLoc F e (Nat.zero_le N)) x = jetToArcLoc F e 0 x
    rw [jetToArcLoc_comp_transition]

/-- Compatibility of a `JetRingLoc F e 0`-algebra cocone after restricting to `JetRing F N`. -/
theorem arcRingLoc_colimit_compat {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    [Algebra (JetRingLoc F e 0) S] [IsScalarTower R (JetRingLoc F e 0) S]
    (φ : ∀ N : ℕ, JetRingLoc F e N →ₐ[JetRingLoc F e 0] S)
    (hφ : ∀ M N (hMN : M ≤ N), (φ N).comp (jetTransitionLocBase F e hMN) = φ M)
    (M N : ℕ) (hMN : M ≤ N) :
    (((φ N).restrictScalars R).comp (jetLocMk F e N)).comp (jetTransition F hMN) =
      ((φ M).restrictScalars R).comp (jetLocMk F e M) := by
  apply jetRing_algHom_ext
  intro j k
  have htr := AlgHom.congr_fun (hφ M N hMN) (jetLocVar F e M j k)
  simpa [jetLocVar] using htr

/-- The image of `arcMinor F e` under an `ArcRing F` colimit lift from `JetRingLoc F e N` is a
unit. -/
theorem arcRingLoc_colimit_isUnit {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    [Algebra (JetRingLoc F e 0) S] [IsScalarTower R (JetRingLoc F e 0) S]
    (φ : ∀ N : ℕ, JetRingLoc F e N →ₐ[JetRingLoc F e 0] S)
    (hφ : ∀ M N (hMN : M ≤ N), (φ N).comp (jetTransitionLocBase F e hMN) = φ M) :
    IsUnit
      (arcRingColimitLift F (fun N => ((φ N).restrictScalars R).comp (jetLocMk F e N))
        (arcRingLoc_colimit_compat F e φ hφ) (arcMinor F e)) := by
  have hcomp := AlgHom.congr_fun
    (arcRingColimitLift_comp F (fun N => ((φ N).restrictScalars R).comp (jetLocMk F e N))
      (arcRingLoc_colimit_compat F e φ hφ) 0)
    (jetMinor F e 0)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.coe_restrictScalars', jetToArc_jetMinor] at hcomp
  rw [hcomp]
  exact (IsLocalization.Away.algebraMap_isUnit (jetMinor F e 0)).map (φ 0)

/-- Colimit lift out of `ArcRingLoc F e` as a `JetRingLoc F e 0`-algebra homomorphism. -/
def arcRingLocColimitLift {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    [Algebra (JetRingLoc F e 0) S] [IsScalarTower R (JetRingLoc F e 0) S]
    (φ : ∀ N : ℕ, JetRingLoc F e N →ₐ[JetRingLoc F e 0] S)
    (hφ : ∀ M N (hMN : M ≤ N), (φ N).comp (jetTransitionLocBase F e hMN) = φ M) :
    ArcRingLoc F e →ₐ[JetRingLoc F e 0] S :=
  let Φ₀ : ArcRing F →ₐ[R] S :=
    arcRingColimitLift F (fun N => ((φ N).restrictScalars R).comp (jetLocMk F e N))
      (arcRingLoc_colimit_compat F e φ hφ)
  let ΦR : ArcRingLoc F e →ₐ[R] S :=
    IsLocalization.Away.liftAlgHom (arcMinor F e) (f := Φ₀) (arcRingLoc_colimit_isUnit F e φ hφ)
  { toRingHom := ΦR.toRingHom
    commutes' := fun x => by
      have h0 : ΦR.comp (jetToArcLoc F e 0) = (φ 0).restrictScalars R := by
        apply jetRingLoc_algHom_ext
        intro j k
        have h1 : ΦR (arcLocMk F e (arcRingVar F j (k : ℕ))) = Φ₀ (arcRingVar F j (k : ℕ)) :=
          IsLocalization.Away.lift_eq (arcMinor F e) (arcRingLoc_colimit_isUnit F e φ hφ)
            (arcRingVar F j (k : ℕ))
        have h2 := AlgHom.congr_fun
          (arcRingColimitLift_comp F (fun N => ((φ N).restrictScalars R).comp (jetLocMk F e N))
            (arcRingLoc_colimit_compat F e φ hφ) 0)
          (jetRingVar F 0 j k)
        simp only [AlgHom.comp_apply, jetToArcLoc_var, arcLocVar]
        rw [h1]
        simpa [Φ₀, jetToArc_var, jetLocVar] using h2
      have hx := AlgHom.congr_fun h0 x
      change ΦR (jetToArcLoc F e 0 x) = algebraMap (JetRingLoc F e 0) S x
      rw [AlgHom.comp_apply] at hx
      rw [hx]
      exact (φ 0).commutes x }

theorem arcRingLocColimitLift_comp {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    [Algebra (JetRingLoc F e 0) S] [IsScalarTower R (JetRingLoc F e 0) S]
    (φ : ∀ N : ℕ, JetRingLoc F e N →ₐ[JetRingLoc F e 0] S)
    (hφ : ∀ M N (hMN : M ≤ N), (φ N).comp (jetTransitionLocBase F e hMN) = φ M) (N : ℕ) :
    (arcRingLocColimitLift F e φ hφ).comp (jetToArcLocBase F e N) = φ N := by
  apply jetRingLoc_baseAlgHom_ext F e N
  intro j k
  simp only [AlgHom.comp_apply]
  change (arcRingLocColimitLift F e φ hφ) (jetToArcLoc F e N (jetLocVar F e N j k)) = _
  rw [jetToArcLoc_var, arcLocVar]
  have h1 : (arcRingLocColimitLift F e φ hφ) (arcLocMk F e (arcRingVar F j (k : ℕ))) =
      arcRingColimitLift F (fun M => ((φ M).restrictScalars R).comp (jetLocMk F e M))
        (arcRingLoc_colimit_compat F e φ hφ) (arcRingVar F j (k : ℕ)) :=
    IsLocalization.Away.lift_eq (arcMinor F e) (arcRingLoc_colimit_isUnit F e φ hφ)
      (arcRingVar F j (k : ℕ))
  rw [h1]
  have hcomp := AlgHom.congr_fun
    (arcRingColimitLift_comp F (fun M => ((φ M).restrictScalars R).comp (jetLocMk F e M))
      (arcRingLoc_colimit_compat F e φ hφ) N)
    (jetRingVar F N j k)
  simpa [jetToArc_var, jetLocVar] using hcomp

theorem arcRingLocColimitLift_unique {m n d : ℕ} {S : Type*} [CommRing S] [Algebra R S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    [Algebra (JetRingLoc F e 0) S] [IsScalarTower R (JetRingLoc F e 0) S]
    {Φ₁ Φ₂ : ArcRingLoc F e →ₐ[JetRingLoc F e 0] S}
    (h : ∀ N : ℕ, Φ₁.comp (jetToArcLocBase F e N) = Φ₂.comp (jetToArcLocBase F e N)) :
    Φ₁ = Φ₂ := by
  have hR : Φ₁.restrictScalars R = Φ₂.restrictScalars R := by
    apply arcRingLoc_algHom_ext F e
    intro j k
    have hk := AlgHom.congr_fun (h k) (jetLocVar F e k j (Fin.last k))
    simpa [jetToArcLocBase, jetToArcLoc_var] using hk
  ext x
  exact AlgHom.congr_fun hR x

/-- Compatibility of the polynomial embeddings `JetRingLoc F e N → MvPolynomial (Fin d × ℕ) A₀`
with the smooth jet transitions `jetTransitionLocBase`. -/
theorem arcToPoly_compat {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (M N : ℕ) (hMN : M ≤ N) :
    ((MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin N → ℕ))).comp
        (jetRingLocEquivMvPolynomial F e N).toAlgHom).comp (jetTransitionLocBase F e hMN) =
      (MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin M → ℕ))).comp
        (jetRingLocEquivMvPolynomial F e M).toAlgHom := by
  apply AlgHom.ext
  intro x
  change MvPolynomial.rename (Prod.map id Fin.val)
      (jetRingLocEquivMvPolynomial F e N (jetTransitionLoc F e hMN x)) =
    MvPolynomial.rename (Prod.map id Fin.val) (jetRingLocEquivMvPolynomial F e M x)
  rw [jetRingLocEquivMvPolynomial_transition, MvPolynomial.rename_rename]
  rfl

/-- **Infinite-order smooth arc polynomial isomorphism (`arcRingEquivMvPolynomial`)**:
over the smooth Jacobian minor locus `JetRingLoc F e 0`, the localized infinite arc ring
`ArcRingLoc F e` is canonically `JetRingLoc F e 0`-algebra isomorphic to the polynomial ring
`MvPolynomial (Fin d × ℕ) (JetRingLoc F e 0)` in countably many free-jet variables. -/
def arcRingEquivMvPolynomial {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    ArcRingLoc F e ≃ₐ[JetRingLoc F e 0] MvPolynomial (Fin d × ℕ) (JetRingLoc F e 0) :=
  let toPoly : ArcRingLoc F e →ₐ[JetRingLoc F e 0] MvPolynomial (Fin d × ℕ) (JetRingLoc F e 0) :=
    arcRingLocColimitLift F e
      (fun N =>
        (MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin N → ℕ))).comp
          (jetRingLocEquivMvPolynomial F e N).toAlgHom)
      (arcToPoly_compat F e)
  let fromPoly : MvPolynomial (Fin d × ℕ) (JetRingLoc F e 0) →ₐ[JetRingLoc F e 0] ArcRingLoc F e :=
    MvPolynomial.aeval fun lk : Fin d × ℕ => arcLocVar F e (e (Sum.inr lk.1)) (lk.2 + 1)
  AlgEquiv.ofAlgHom toPoly fromPoly
    (by
      apply MvPolynomial.algHom_ext
      rintro ⟨l, k⟩
      simp only [AlgHom.comp_apply, AlgHom.id_apply, fromPoly, MvPolynomial.aeval_X]
      have hvar : arcLocVar F e (e (Sum.inr l)) (k + 1) =
          jetToArcLocBase F e (k + 1)
            (jetLocVar F e (k + 1) (e (Sum.inr l)) (Fin.last k).succ) := by
        change arcLocVar F e (e (Sum.inr l)) (k + 1) =
          jetToArcLoc F e (k + 1) (jetLocVar F e (k + 1) (e (Sum.inr l)) (Fin.last k).succ)
        rw [jetToArcLoc_var]
        rfl
      rw [hvar]
      have hcomp := AlgHom.congr_fun
        (arcRingLocColimitLift_comp F e
          (fun N =>
            (MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin N → ℕ))).comp
              (jetRingLocEquivMvPolynomial F e N).toAlgHom)
          (arcToPoly_compat F e) (k + 1))
        (jetLocVar F e (k + 1) (e (Sum.inr l)) (Fin.last k).succ)
      rw [AlgHom.comp_apply] at hcomp
      change toPoly (jetToArcLocBase F e (k + 1) _) = _
      rw [hcomp]
      change MvPolynomial.rename (Prod.map id Fin.val)
          (jetRingLocEquivMvPolynomial F e (k + 1)
            (jetLocVar F e (k + 1) (e (Sum.inr l)) (Fin.last k).succ)) = MvPolynomial.X (l, k)
      rw [jetRingLocEquivMvPolynomial_freeVar, MvPolynomial.rename_X]
      rfl)
    (by
      apply arcRingLocColimitLift_unique F e
      intro N
      rw [AlgHom.comp_assoc]
      have hcomp := arcRingLocColimitLift_comp F e
        (fun M =>
          (MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin M → ℕ))).comp
            (jetRingLocEquivMvPolynomial F e M).toAlgHom)
        (arcToPoly_compat F e) N
      change fromPoly.comp (toPoly.comp (jetToArcLocBase F e N)) =
        (AlgHom.id _ _).comp (jetToArcLocBase F e N)
      rw [hcomp, AlgHom.id_comp]
      apply AlgHom.ext
      intro x
      set p := jetRingLocEquivMvPolynomial F e N x
      have hx : x = (jetRingLocEquivMvPolynomial F e N).symm p := by
        simp [p]
      rw [hx]
      change fromPoly (MvPolynomial.rename (Prod.map id Fin.val)
          (jetRingLocEquivMvPolynomial F e N ((jetRingLocEquivMvPolynomial F e N).symm p))) =
        jetToArcLocBase F e N ((jetRingLocEquivMvPolynomial F e N).symm p)
      rw [AlgEquiv.apply_symm_apply]
      induction p using MvPolynomial.induction_on with
      | C c =>
        rw [MvPolynomial.rename_C]
        change fromPoly (algebraMap (JetRingLoc F e 0) _ c) =
          jetToArcLocBase F e N ((jetRingLocEquivMvPolynomial F e N).symm
            (algebraMap (JetRingLoc F e 0) _ c))
        rw [AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes]
      | add p q hp hq =>
        simp only [map_add, hp, hq]
      | mul_X p lk hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp]
        congr 1
        rw [MvPolynomial.rename_X, jetRingLocEquivMvPolynomial_symm_X]
        change fromPoly (MvPolynomial.X (lk.1, (lk.2 : ℕ))) =
          jetToArcLoc F e N (jetLocVar F e N (e (Sum.inr lk.1)) lk.2.succ)
        rw [jetToArcLoc_var]
        simp [fromPoly])

/-- Compatibility of `arcRingEquivMvPolynomial` with `jetToArcLoc F e N`. -/
theorem arcRingEquivMvPolynomial_jetToArcLoc {m n d : ℕ}
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ)
    (x : JetRingLoc F e N) :
    arcRingEquivMvPolynomial F e (jetToArcLoc F e N x) =
      MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin N → ℕ))
        (jetRingLocEquivMvPolynomial F e N x) := by
  have hcomp := AlgHom.congr_fun
    (arcRingLocColimitLift_comp F e
      (fun M =>
        (MvPolynomial.rename (Prod.map (id : Fin d → Fin d) (Fin.val : Fin M → ℕ))).comp
          (jetRingLocEquivMvPolynomial F e M).toAlgHom)
      (arcToPoly_compat F e) N) x
  exact hcomp

/-- `ℕ+`-indexed version of `arcRingEquivMvPolynomial` matching positive jet orders `k ∈ ℕ+`. -/
def arcRingEquivMvPolynomialPNat {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    ArcRingLoc F e ≃ₐ[JetRingLoc F e 0] MvPolynomial (Fin d × ℕ+) (JetRingLoc F e 0) :=
  (arcRingEquivMvPolynomial F e).trans <|
    MvPolynomial.renameEquiv (JetRingLoc F e 0)
      (Equiv.prodCongr (Equiv.refl (Fin d)) Equiv.pnatEquivNat.symm)

/-- Leading-minor specialization of `arcRingEquivMvPolynomial` for `m ≤ n` (`d = n - m`). -/
def arcRingLeadingEquivMvPolynomial {m n : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (hmn : m ≤ n) :
    ArcRingLoc F (leadingSplit hmn) ≃ₐ[JetRingLoc F (leadingSplit hmn) 0]
      MvPolynomial (Fin (n - m) × ℕ) (JetRingLoc F (leadingSplit hmn) 0) :=
  arcRingEquivMvPolynomial F (leadingSplit hmn)

/-- **Injectivity of `jetToArcLoc F e N`**: every smooth jet ring embeds injectively into the
smooth infinite-order arc ring `ArcRingLoc F e`. -/
theorem jetToArcLoc_injective {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) (N : ℕ) :
    Function.Injective (jetToArcLoc F e N) := by
  intro x y hxy
  have h1 := congrArg (arcRingEquivMvPolynomial F e) hxy
  rw [arcRingEquivMvPolynomial_jetToArcLoc, arcRingEquivMvPolynomial_jetToArcLoc] at h1
  have hinj : Function.Injective (Prod.map (id : Fin d → Fin d) (Fin.val : Fin N → ℕ)) :=
    Function.Injective.prodMap Function.injective_id Fin.val_injective
  exact (jetRingLocEquivMvPolynomial F e N).injective (MvPolynomial.rename_injective _ hinj h1)

/-- **Freeness of the smooth arc ring (`arcRingLoc_free`)**: `ArcRingLoc F e` is a free module
over `JetRingLoc F e 0`. -/
theorem arcRingLoc_free {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    Module.Free (JetRingLoc F e 0) (ArcRingLoc F e) :=
  Module.Free.of_equiv (arcRingEquivMvPolynomial F e).symm.toLinearEquiv

/-- **Flatness of the smooth arc ring (`arcRingLoc_flat`)**: `ArcRingLoc F e` is a flat module
over `JetRingLoc F e 0`. -/
theorem arcRingLoc_flat {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) :
    Module.Flat (JetRingLoc F e 0) (ArcRingLoc F e) := by
  have := arcRingLoc_free F e
  exact Module.Flat.of_free

/-- **Paper X Lemma 10.1 — Domain transfer to the infinite arc ring**
(`isDomain_arcRing_of_isDomain`):
if the smooth locus base ring `JetRingLoc F e 0` is an integral domain, then the entire
infinite-order arc ring `ArcRingLoc F e` is an integral domain. -/
theorem isDomain_arcRing_of_isDomain {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) [IsDomain (JetRingLoc F e 0)] :
    IsDomain (ArcRingLoc F e) :=
  (arcRingEquivMvPolynomial F e).toRingEquiv.isDomain_iff.2 inferInstance

/-- If the base coordinate ring `JetRing F 0` is an integral domain and the Jacobian minor
`jetMinor₀ F e` is nonzero, then the smooth infinite-order arc ring `ArcRingLoc F e` is an
integral domain. -/
theorem isDomain_arcRing_of_base_isDomain {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) [IsDomain (JetRing F 0)] (hΔ : jetMinor₀ F e ≠ 0) :
    IsDomain (ArcRingLoc F e) := by
  have hΔ' : jetMinor F e 0 ≠ 0 := by
    simpa [jetMinor, jetTransition_refl] using hΔ
  have : IsDomain (JetRingLoc F e 0) :=
    IsLocalization.Away.isDomain (S := JetRingLoc F e 0) hΔ'
  exact isDomain_arcRing_of_isDomain F e

/-- **Reducedness transfer to the infinite arc ring (`isReduced_arcRing_of_isReduced`)**:
if `JetRingLoc F e 0` is reduced, then `ArcRingLoc F e` is reduced. -/
theorem isReduced_arcRing_of_isReduced {m n d : ℕ} (F : Fin m → MvPolynomial (Fin n) R)
    (e : Fin m ⊕ Fin d ≃ Fin n) [IsReduced (JetRingLoc F e 0)] :
    IsReduced (ArcRingLoc F e) := by
  rw [isReduced_iff]
  intro x ⟨k, hk⟩
  have hmap : ((arcRingEquivMvPolynomial F e) x) ^ k = 0 := by
    rw [← map_pow, hk, map_zero]
  have hzero : (arcRingEquivMvPolynomial F e) x = 0 :=
    (isReduced_iff _).1 inferInstance _ ⟨k, hmap⟩
  exact (arcRingEquivMvPolynomial F e).injective (by rwa [map_zero])

/-- **Hensel–Arc Ring Bijection (`arcRingLocHomEquivFreeSeries`)**:
for any `JetRingLoc F e 0`-algebra `S`, `JetRingLoc F e 0`-algebra homomorphisms
`ArcRingLoc F e →ₐ[JetRingLoc F e 0] S` correspond bijectively to arbitrary higher-order
free-coordinate Taylor coefficients `Fin d × ℕ → S`. -/
def arcRingLocHomEquivFreeSeries {m n d : ℕ} {S : Type*} [CommRing S]
    (F : Fin m → MvPolynomial (Fin n) R) (e : Fin m ⊕ Fin d ≃ Fin n)
    [Algebra (JetRingLoc F e 0) S] :
    (ArcRingLoc F e →ₐ[JetRingLoc F e 0] S) ≃ (Fin d × ℕ → S) where
  toFun φ lk := φ (arcLocVar F e (e (Sum.inr lk.1)) (lk.2 + 1))
  invFun c := (MvPolynomial.aeval c).comp (arcRingEquivMvPolynomial F e).toAlgHom
  left_inv φ := by
    apply AlgHom.ext
    intro x
    set p := arcRingEquivMvPolynomial F e x
    have hx : x = (arcRingEquivMvPolynomial F e).symm p := by simp [p]
    rw [hx]
    change MvPolynomial.aeval (fun lk => φ (arcLocVar F e (e (Sum.inr lk.1)) (lk.2 + 1)))
        (arcRingEquivMvPolynomial F e ((arcRingEquivMvPolynomial F e).symm p)) =
      φ ((arcRingEquivMvPolynomial F e).symm p)
    rw [AlgEquiv.apply_symm_apply]
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.aeval_C]
      change algebraMap (JetRingLoc F e 0) S a =
        φ ((arcRingEquivMvPolynomial F e).symm (algebraMap (JetRingLoc F e 0) _ a))
      rw [AlgEquiv.commutes, AlgHom.commutes]
    | add p q hp hq =>
      simp only [map_add, hp, hq]
    | mul_X p lk hp =>
      rw [map_mul, map_mul, map_mul, hp]
      congr 1
      rw [MvPolynomial.aeval_X]
      congr 1
      symm
      rw [AlgEquiv.symm_apply_eq]
      have hvar : arcLocVar F e (e (Sum.inr lk.1)) (lk.2 + 1) =
          jetToArcLoc F e (lk.2 + 1)
            (jetLocVar F e (lk.2 + 1) (e (Sum.inr lk.1)) (Fin.last lk.2).succ) := by
        rw [jetToArcLoc_var]
        rfl
      rw [hvar, arcRingEquivMvPolynomial_jetToArcLoc,
        jetRingLocEquivMvPolynomial_freeVar, MvPolynomial.rename_X]
      rfl
  right_inv c := by
    ext ⟨l, k⟩
    change MvPolynomial.aeval c
      (arcRingEquivMvPolynomial F e (arcLocVar F e (e (Sum.inr l)) (k + 1))) = c (l, k)
    have hvar : arcLocVar F e (e (Sum.inr l)) (k + 1) =
        jetToArcLoc F e (k + 1)
          (jetLocVar F e (k + 1) (e (Sum.inr l)) (Fin.last k).succ) := by
      rw [jetToArcLoc_var]
      rfl
    rw [hvar, arcRingEquivMvPolynomial_jetToArcLoc,
      jetRingLocEquivMvPolynomial_freeVar, MvPolynomial.rename_X, MvPolynomial.aeval_X]
    rfl

end ArcRings

end ExoticS4.SmoothJetBundleHensel
