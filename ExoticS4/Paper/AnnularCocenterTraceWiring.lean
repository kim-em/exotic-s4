/-
Wiring `MatchingTraceComparison` into `AnnularCocenterComparison`,
`AnnularComparisonAssembly`, `AnnularComparison`, and `Gl2DiskTheory.arc`
(paper X, Proposition 7.2(1), lines 3980–4012, 4115–4130, 4442–4467, 4721–4745).
-/

import ExoticS4.Lib.Annular.MatchingTraceComparison
import ExoticS4.Lib.Gl2.Tangle.Movie.VacuumComparison
import ExoticS4.Lib.Strict.TraceAlexanderWhitneyList
import ExoticS4.Lib.Strict.TraceQuasiIso
import ExoticS4.Paper.AnnularCocenterComparison

/-!
# Wiring the strict diagonal trace comparison into annular cocenter bounds

This module connects the strict diagonal Hochschild trace comparisons of
`ExoticS4.Lib.Annular.MatchingTraceComparison` to `SignedPowerExcision`, `AnnularComparison`,
and the concrete arc disk theory `Gl2DiskTheory.arc` of `ExoticS4.Lib.Gl2.Disk`:

1. **Quasi-invariance of strict diagonal traces under dg quasi-equivalences**
   (`Strict.Trace.diagonalPushHom_quasiIso`): over a field `k`, a dg functor `F : DGFunctor C D`
   that is bijective on objects, quasi-fully-faithful, and preserves vanishing of object
   identities induces a quasi-isomorphism
   `Trace.complex (Bimodule.diagonal C) → Trace.complex (Bimodule.diagonal D)`.
2. **Matching foam and arc disk trace comparisons**:
   - Direct quasi-isomorphisms from `Hochschild.Unreduced.complex (foamMatchingDisk P r)` to
     `Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))`,
     `Trace.complex (Bimodule.diagonal (matchingDisk hT r))`, and
     `Trace.complex (Bimodule.diagonal ((Gl2DiskTheory.arc P hT).disk m))` (via strict
     change-of-reference dg isomorphism `matchingDiskChangeRef hT r₁ r₂`), as well as into
     `Trace.complex (Bimodule.diagonal D)` along any object-bijective quasi-fully-faithful dg
     functor from `matchingDisk hT r` or `foamMatchingDisk P r`, given `Field k`,
     `Invertible (2 : R)`, and `hT : Transcendental k P.teeVal`.
3. **Discharging `weightTwoEquiv`, `weightTwo_bound`, and `adjoint_of_balanced_tests`**
   (paper X, lines 4442–4467, 4721–4745): both for any `Gl2DiskTheory k` equipped with an
   object-bijective quasi-fully-faithful dg functor from `foamMatchingDisk` or `matchingDisk`,
   and directly for `Gl2DiskTheory.arc` (given `SignedPowerExcision`).
4. **Direct Proposition 7.2(1) transfer to signed annular Homs** (paper X, lines 3980–4012):
   `AnnularCutModel`, `CohHLE 0`, `CohGE 0`, concentration on `δ = 0` (`Hdeg h q = ⊥` for
   `h + q = 0`, `h ≠ 0`), and exact Catalan rank `catalan m` in bidegree `(0, 0)` for
   `B.Ann.Hom (B.core P) (B.core Q)` under `SignedPowerExcision` and for
   `A.Ann.Hom (A.core P) (A.core Q)` under `AnnularComparison`.
5. **Binary and multi-track external-product transfer across `SignedPowerExcision`**
   (paper X, lines 4115–4130): `AnnularCutModel`, `CohHLE 0`, `CohGE 0`, `δ = 0` concentration,
   and Catalan-product rank for binary tensor products, binary external-product traces, and
   arbitrary finite `PlanarHom.trackTensor` products of signed annular Homs.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Strict diagonal trace pushforward and quasi-equivalences -/

namespace ExoticS4.Strict.Trace

open DGCat GComplex DirectSum TensorProduct

section DiagonalPushRing

variable {k : Type} [CommRing k]

/-- Equality transport as a bigraded chain isomorphism. -/
private def homOfEq {A B : GComplex k} (h : A = B) : GComplex.Hom A B :=
  h ▸ GComplex.Hom.id A

private theorem sumIncl_cast {I : Type} {B : I → GComplex k} {i₁ i₂ : I} (h : i₁ = i₂)
    (w : (B i₁).V) :
    GComplex.sumIncl B i₂ ((homOfEq (congrArg B h)).f w) = GComplex.sumIncl B i₁ w := by
  subst h
  rfl

/-- The canonical diagonal bimodule coefficient map induced by a dg functor. -/
def diagonalPushCoefficient {C D : DGCat k} (F : DGFunctor C D) :
    Bimodule.Hom (Bimodule.diagonal C)
      (((Bimodule.diagonal D).restrictSource F).restrictTarget F) where
  app a b := F.map a b
  natural_right a b d x f := F.map_comp a b d f x
  natural_left c d e g x := F.map_comp c d e x g

/-- Pushforward of strict normalized diagonal Hochschild chains along a dg functor. -/
def diagonalPushHom {C D : DGCat k} (F : DGFunctor C D) :
    GComplex.Hom (complex (Bimodule.diagonal C)) (complex (Bimodule.diagonal D)) :=
  pushHom (diagonalPushCoefficient F)

private theorem pushHom_diagonal_eq_id_of_eq {C : DGCat k} {H : DGFunctor C C}
    (hH : H = DGFunctor.id C)
    (ψ : Bimodule.Hom (Bimodule.diagonal C)
      (((Bimodule.diagonal C).restrictSource H).restrictTarget H))
    (happ : ∀ a b, (ψ.app a b).f = (H.map a b).f) :
    pushHom ψ = GComplex.Hom.id (complex (Bimodule.diagonal C)) := by
  subst hH
  have hψ : ψ = idPushCoefficient (Bimodule.diagonal C) := by
    cases ψ with
    | mk app nr nl =>
      congr 1
      funext a b
      exact GComplex.Hom.ext (happ a b)
  rw [hψ, pushHom_id]

/-- Functoriality of `diagonalPushHom` on strict left-inverse dg functors. -/
theorem diagonalPushHom_comp_eq_id {C D : DGCat k} (F : DGFunctor C D) (G : DGFunctor D C)
    (hGF : G.compFunctor F = DGFunctor.id C) :
    (diagonalPushHom G).comp (diagonalPushHom F) =
      GComplex.Hom.id (complex (Bimodule.diagonal C)) := by
  rw [diagonalPushHom, diagonalPushHom, ← pushHom_comp]
  exact pushHom_diagonal_eq_id_of_eq hGF _ fun _ _ => rfl

/-- Mutually inverse dg functors induce quasi-isomorphisms on strict diagonal traces over any
commutative ring `k`. -/
theorem diagonalPushHom_quasiIso_of_inverse {C D : DGCat k} (F : DGFunctor C D)
    (G : DGFunctor D C) (hFG : F.compFunctor G = DGFunctor.id D)
    (hGF : G.compFunctor F = DGFunctor.id C) : (diagonalPushHom F).QuasiIso := by
  have hl : Function.LeftInverse (diagonalPushHom G).mapH (diagonalPushHom F).mapH := fun ξ => by
    rw [← GComplex.Hom.mapH_comp, diagonalPushHom_comp_eq_id F G hGF, GComplex.Hom.mapH_id]
  have hr : Function.RightInverse (diagonalPushHom G).mapH (diagonalPushHom F).mapH := fun ξ => by
    rw [← GComplex.Hom.mapH_comp, diagonalPushHom_comp_eq_id G F hFG, GComplex.Hom.mapH_id]
  exact ⟨hl.injective, hr.surjective⟩

/-- Induced chain map on reduced bar slots `reducedComplex C a b → reducedComplex D (F a) (F b)`
for any dg functor `F`. -/
def reducedFunctorMap {C D : DGCat k} (F : DGFunctor C D) (a b : C.Obj) :
    GComplex.Hom (reducedComplex C a b) (reducedComplex D (F.obj a) (F.obj b)) where
  f := (identities C a b).mapQ (identities D (F.obj a) (F.obj b)) (F.map a b).f (by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨rfl, rfl⟩
    change (F.map a a).f (C.id a) ∈ identities D (F.obj a) (F.obj a)
    rw [F.map_id a]
    exact Submodule.subset_span ⟨rfl, rfl⟩)
  comm := LinearMap.ext ((identities C a b).mkQ_surjective.forall.2 fun x => by
    change reduce D (F.obj a) (F.obj b) ((F.map a b).f ((C.Hom a b).d x)) =
      reduce D (F.obj a) (F.obj b) ((D.Hom (F.obj a) (F.obj b)).d ((F.map a b).f x))
    rw [(F.map a b).comm_apply x])
  deg_le h q := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(F.map a b).f x, (F.map a b).deg_le h q hx, rfl⟩

theorem reducedFunctorMap_reduce {C D : DGCat k} (F : DGFunctor C D) (a b : C.Obj)
    (x : (C.Hom a b).V) :
    (reducedFunctorMap F a b).f (reduce C a b x) = reduce D (F.obj a) (F.obj b) ((F.map a b).f x) :=
  rfl

/-- Shift functor on bigraded chain maps `A → B` to `A[1] → B[1]`. -/
private def shiftHom {A B : GComplex k} (φ : GComplex.Hom A B) : GComplex.Hom A.shift B.shift where
  f := φ.f
  comm := by
    change φ.f ∘ₗ (-A.d) = (-B.d) ∘ₗ φ.f
    rw [LinearMap.comp_neg, LinearMap.neg_comp, φ.comm]
  deg_le h q := φ.deg_le (h + 1) q

end DiagonalPushRing

section DiagonalPushField

variable {k : Type} [Field k]

private theorem shiftHom_quasiIso {A B : GComplex k} {φ : GComplex.Hom A B} (hφ : φ.QuasiIso) :
    (shiftHom φ).QuasiIso := by
  have hcyc : ∀ (X : GComplex k) (x : X.V), X.shift.d x = 0 ↔ X.d x = 0 := fun X x => by
    change -X.d x = 0 ↔ X.d x = 0
    exact neg_eq_zero
  have hcob : ∀ (X : GComplex k) (x : X.V), (∃ y, X.shift.d y = x) ↔ (∃ y, X.d y = x) :=
    fun X x =>
      ⟨fun ⟨y, hy⟩ => ⟨-y, by simpa [GComplex.shift] using hy⟩,
       fun ⟨y, hy⟩ => ⟨-y, by simpa [GComplex.shift] using hy⟩⟩
  constructor
  · intro ξ₁ ξ₂ h
    obtain ⟨x₁, hx₁, rfl⟩ := A.shift.exists_cls ξ₁
    obtain ⟨x₂, hx₂, rfl⟩ := A.shift.exists_cls ξ₂
    have h1 : A.d x₁ = 0 := (hcyc A x₁).1 hx₁
    have h2 : A.d x₂ = 0 := (hcyc A x₂).1 hx₂
    have hb1 : B.shift.d (φ.f x₁) = 0 :=
      (hcyc B (φ.f x₁)).2 ((φ.comm_apply x₁).symm.trans (by rw [h1, map_zero]))
    have hb2 : B.shift.d (φ.f x₂) = 0 :=
      (hcyc B (φ.f x₂)).2 ((φ.comm_apply x₂).symm.trans (by rw [h2, map_zero]))
    have hbsub : B.shift.d (φ.f (x₁ - x₂)) = 0 := by
      rw [map_sub, map_sub, hb1, hb2, sub_self]
    rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls] at h
    have hsub : B.shift.cls (φ.f (x₁ - x₂)) hbsub = 0 := by
      have heq : B.shift.cls (φ.f (x₁ - x₂)) hbsub =
          B.shift.cls (φ.f x₁) hb1 - B.shift.cls (φ.f x₂) hb2 := by
        have hdiff : B.shift.d (φ.f x₁ - φ.f x₂) = 0 := by rw [map_sub, hb1, hb2, sub_self]
        change Submodule.Quotient.mk
            (p := B.shift.coboundaries.comap B.shift.cocycles.subtype)
            (⟨φ.f (x₁ - x₂), hbsub⟩ : B.shift.cocycles) =
          Submodule.Quotient.mk
            (p := B.shift.coboundaries.comap B.shift.cocycles.subtype)
            (⟨φ.f x₁ - φ.f x₂, hdiff⟩ : B.shift.cocycles)
        congr 1
        exact Subtype.ext (map_sub φ.f x₁ x₂)
      rw [heq, sub_eq_zero]
      exact h
    obtain ⟨y, hy⟩ := (B.shift.cls_eq_zero_iff_exists _ hbsub).1 hsub
    obtain ⟨y', hy'⟩ := (hcob B _).1 ⟨y, hy⟩
    have hAsub : A.d (x₁ - x₂) = 0 := by rw [map_sub, h1, h2, sub_self]
    have hA0 : φ.mapH (A.cls (x₁ - x₂) hAsub) = 0 := by
      rw [φ.mapH_cls, B.cls_eq_zero_iff_exists]
      exact ⟨y', hy'⟩
    have hAcls : A.cls (x₁ - x₂) hAsub = 0 := hφ.1 (hA0.trans (map_zero φ.mapH).symm)
    obtain ⟨z, hz⟩ := (A.cls_eq_zero_iff_exists _ hAsub).1 hAcls
    obtain ⟨z', hz'⟩ := (hcob A _).2 ⟨z, hz⟩
    exact A.shift.cls_eq_of_sub_eq_d hx₁ hx₂ z' hz'
  · intro η
    obtain ⟨y, hy, rfl⟩ := B.shift.exists_cls η
    let y₀ : B.V := y
    have hy' : B.d y₀ = 0 := (hcyc B y₀).1 hy
    obtain ⟨ξ, hξ⟩ := hφ.2 (B.cls y₀ hy')
    obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
    have hx' : A.shift.d x = 0 := (hcyc A x).2 hx
    rw [φ.mapH_cls] at hξ
    have hfx : B.d (φ.f x) = 0 := (φ.comm_apply x).symm.trans (by rw [hx, map_zero])
    have hsubd : B.d (φ.f x - y₀) = 0 := by rw [map_sub, hfx, hy', sub_self]
    have hsub : B.cls (φ.f x - y₀) hsubd = 0 := by
      have heq : B.cls (φ.f x - y₀) hsubd = B.cls (φ.f x) hfx - B.cls y₀ hy' := rfl
      rw [heq, sub_eq_zero]
      exact hξ
    obtain ⟨w, hw⟩ := (B.cls_eq_zero_iff_exists _ hsubd).1 hsub
    obtain ⟨w', hw'⟩ := (hcob B _).2 ⟨w, hw⟩
    refine ⟨A.shift.cls x hx', ?_⟩
    rw [(shiftHom φ).mapH_cls]
    exact B.shift.cls_eq_of_sub_eq_d _ hy w' hw'

private theorem mem_identities_self {C : DGCat k} (a : C.Obj) {x : (C.Hom a a).V}
    (hx : x ∈ identities C a a) : ∃ c : k, x = c • C.id a := by
  have hle : identities C a a ≤ Submodule.span k {C.id a} := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨h, rfl⟩
    cases h
    exact Submodule.subset_span rfl
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hle hx)
  exact ⟨c, hc.symm⟩

private theorem smul_id_mem_identities {C : DGCat k} (a : C.Obj) (c : k) :
    c • C.id a ∈ identities C a a :=
  Submodule.smul_mem _ c (Submodule.subset_span ⟨rfl, rfl⟩)

/-- A quasi-fully-faithful dg functor that is injective on objects and preserves vanishing of
object identities induces a quasi-isomorphism on every reduced bar-slot complex
`reducedComplex C a b → reducedComplex D (F a) (F b)`. -/
theorem reducedFunctorMap_quasiIso {C D : DGCat k} (F : DGFunctor C D)
    (hobj : Function.Injective F.obj) (hff : F.IsQuasiFullyFaithful)
    (hid : ∀ a : C.Obj, C.id a = 0 ↔ D.id (F.obj a) = 0) (a b : C.Obj) :
    (reducedFunctorMap F a b).QuasiIso := by
  have hsq : (reducedFunctorMap F a b).comp (reduceHom C a b) =
      (reduceHom D (F.obj a) (F.obj b)).comp (F.map a b) :=
    GComplex.Hom.ext (LinearMap.ext fun _ => rfl)
  have hbot_case : identities C a b = ⊥ → identities D (F.obj a) (F.obj b) = ⊥ →
      (reducedFunctorMap F a b).QuasiIso := fun hI hJ => by
    have hrC : (reduceHom C a b).QuasiIso :=
      (reduceHom C a b).quasiIso_of_bijective
        ⟨(LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans hI)),
          (identities C a b).mkQ_surjective⟩
    have hrD : (reduceHom D (F.obj a) (F.obj b)).QuasiIso :=
      (reduceHom D (F.obj a) (F.obj b)).quasiIso_of_bijective
        ⟨(LinearMap.ker_eq_bot.1 ((Submodule.ker_mkQ _).trans hJ)),
          (identities D (F.obj a) (F.obj b)).mkQ_surjective⟩
    have hcomp : ((reducedFunctorMap F a b).comp (reduceHom C a b)).QuasiIso := by
      rw [hsq]
      exact hrD.comp (hff a b)
    have hbij : Function.Bijective ((reducedFunctorMap F a b).mapH ∘ (reduceHom C a b).mapH) := by
      have heq : ((reducedFunctorMap F a b).mapH ∘ (reduceHom C a b).mapH) =
          ((reducedFunctorMap F a b).comp (reduceHom C a b)).mapH :=
        funext fun x => (GComplex.Hom.mapH_comp _ _ x).symm
      rw [heq]
      exact hcomp
    exact (Function.Bijective.of_comp_iff _ hrC).1 hbij
  by_cases hab : a = b
  · subst hab
    by_cases hid0 : C.id a = 0
    · have hidD : D.id (F.obj a) = 0 := (hid a).1 hid0
      have hI : identities C a a = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        obtain ⟨c, rfl⟩ := mem_identities_self a hx
        rw [hid0, smul_zero]
        exact (Submodule.mem_bot k).2 rfl
      have hJ : identities D (F.obj a) (F.obj a) = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        obtain ⟨c, rfl⟩ := mem_identities_self (F.obj a) hx
        rw [hidD, smul_zero]
        exact (Submodule.mem_bot k).2 rfl
      exact hbot_case hI hJ
    · have hidD : D.id (F.obj a) ≠ 0 := fun h => hid0 ((hid a).2 h)
      let A := C.Hom a a
      let B := D.Hom (F.obj a) (F.obj a)
      let f := F.map a a
      let rA := reduceHom C a a
      let rB := reduceHom D (F.obj a) (F.obj a)
      let fbar := reducedFunctorMap F a a
      have hf : f.QuasiIso := hff a a
      constructor
      · intro ξ₁ ξ₂ hEq
        suffices hker : ∀ ξ : (reducedComplex C a a).H, fbar.mapH ξ = 0 → ξ = 0 by
          have hsub : fbar.mapH (ξ₁ - ξ₂) = 0 := by rw [map_sub, hEq, sub_self]
          exact sub_eq_zero.1 (hker (ξ₁ - ξ₂) hsub)
        intro ξ hξ
        obtain ⟨xbar, hxbar, rfl⟩ := (reducedComplex C a a).exists_cls ξ
        obtain ⟨x, rfl⟩ := (identities C a a).mkQ_surjective xbar
        have hdx_mem : A.d x ∈ identities C a a := by
          rw [← Submodule.Quotient.mk_eq_zero]
          exact (rA.comm_apply x).trans hxbar
        obtain ⟨c, hc⟩ := mem_identities_self a hdx_mem
        rw [fbar.mapH_cls, (reducedComplex D (F.obj a) (F.obj a)).cls_eq_zero_iff_exists] at hξ
        obtain ⟨ybar, hybar⟩ := hξ
        obtain ⟨y, rfl⟩ := (identities D (F.obj a) (F.obj a)).mkQ_surjective ybar
        have hdiff_mem : f.f x - B.d y ∈ identities D (F.obj a) (F.obj a) := by
          rw [← Submodule.Quotient.mk_eq_zero]
          change rB.f (f.f x - B.d y) = 0
          rw [map_sub, rB.comm_apply y, sub_eq_zero]
          exact hybar.symm
        obtain ⟨c', hc'⟩ := mem_identities_self (F.obj a) hdiff_mem
        have hc0 : c = 0 := by
          have h1 : B.d (f.f x - B.d y) = 0 := by
            rw [hc', map_smul, D.id_closed (F.obj a), smul_zero]
          have h2 : B.d (f.f x - B.d y) = c • D.id (F.obj a) := by
            rw [map_sub, B.d_d, sub_zero, ← f.comm_apply x, hc, map_smul, F.map_id a]
          have h3 : c • D.id (F.obj a) = 0 := h2.symm.trans h1
          exact (smul_eq_zero.1 h3).resolve_right hidD
        have hdx0 : A.d x = 0 := by rw [hc, hc0, zero_smul]
        let x' : A.V := x - c' • C.id a
        have hdx' : A.d x' = 0 := by
          rw [map_sub, hdx0, map_smul, C.id_closed a, smul_zero, sub_self]
        have hfx' : f.f x' = B.d y := by
          rw [map_sub, map_smul, F.map_id a]
          exact sub_eq_iff_eq_add.2 (eq_add_of_sub_eq' hc')
        have hcls0 : f.mapH (A.cls x' hdx') = 0 := by
          rw [f.mapH_cls, B.cls_eq_zero_iff_exists]
          exact ⟨y, hfx'.symm⟩
        have hA0 : A.cls x' hdx' = 0 := hf.1 (hcls0.trans (map_zero f.mapH).symm)
        obtain ⟨z, hz⟩ := (A.cls_eq_zero_iff_exists x' hdx').1 hA0
        rw [(reducedComplex C a a).cls_eq_zero_iff_exists]
        refine ⟨rA.f z, ?_⟩
        rw [← rA.comm_apply z, hz]
        change rA.f (x - c' • C.id a) = rA.f x
        rw [map_sub, map_smul]
        have hr0 : rA.f (C.id a) = 0 := reduce_id C a
        rw [hr0, smul_zero, sub_zero]
      · intro η
        obtain ⟨ybar, hybar, rfl⟩ := (reducedComplex D (F.obj a) (F.obj a)).exists_cls η
        obtain ⟨y, rfl⟩ := (identities D (F.obj a) (F.obj a)).mkQ_surjective ybar
        have hdy_mem : B.d y ∈ identities D (F.obj a) (F.obj a) := by
          rw [← Submodule.Quotient.mk_eq_zero]
          exact (rB.comm_apply y).trans hybar
        obtain ⟨c, hc⟩ := mem_identities_self (F.obj a) hdy_mem
        have hid_closed : A.d (c • C.id a) = 0 := by rw [map_smul, C.id_closed a, smul_zero]
        have hfc0 : f.mapH (A.cls (c • C.id a) hid_closed) = 0 := by
          rw [f.mapH_cls, B.cls_eq_zero_iff_exists]
          exact ⟨y, hc.trans (by rw [map_smul, F.map_id a])⟩
        have hc0_cls : A.cls (c • C.id a) hid_closed = 0 := hf.1 (hfc0.trans (map_zero f.mapH).symm)
        obtain ⟨x₀, hx₀⟩ := (A.cls_eq_zero_iff_exists _ hid_closed).1 hc0_cls
        have hdy0 : B.d (y - f.f x₀) = 0 := by
          rw [map_sub, ← f.comm_apply x₀, hx₀, map_smul, F.map_id a, hc, sub_self]
        obtain ⟨ξ₁, hξ₁⟩ := hf.2 (B.cls (y - f.f x₀) hdy0)
        obtain ⟨x₁, hx₁, rfl⟩ := A.exists_cls ξ₁
        rw [f.mapH_cls] at hξ₁
        have hfx₁ : B.d (f.f x₁) = 0 := (f.comm_apply x₁).symm.trans (by rw [hx₁, map_zero])
        have hsubd : B.d (f.f x₁ - (y - f.f x₀)) = 0 := by rw [map_sub, hfx₁, hdy0, sub_self]
        have hsub : B.cls (f.f x₁ - (y - f.f x₀)) hsubd = 0 := by
          have heq : B.cls (f.f x₁ - (y - f.f x₀)) hsubd =
              B.cls (f.f x₁) hfx₁ - B.cls (y - f.f x₀) hdy0 := rfl
          rw [heq, sub_eq_zero]
          exact hξ₁
        obtain ⟨w, hw⟩ := (B.cls_eq_zero_iff_exists _ hsubd).1 hsub
        have hx_closed : (reducedComplex C a a).d (rA.f (x₀ + x₁)) = 0 := by
          rw [← rA.comm_apply, map_add, hx₀, hx₁, add_zero]
          exact (Submodule.Quotient.mk_eq_zero _).2 (smul_id_mem_identities a c)
        refine ⟨(reducedComplex C a a).cls (rA.f (x₀ + x₁)) hx_closed, ?_⟩
        rw [fbar.mapH_cls]
        refine (reducedComplex D (F.obj a) (F.obj a)).cls_eq_of_sub_eq_d _ hybar (rB.f w) ?_
        rw [← rB.comm_apply w, hw]
        change rB.f (f.f x₁ - (y - f.f x₀)) = rB.f (f.f (x₀ + x₁)) - rB.f y
        rw [map_add, ← map_sub]
        congr 1
        abel
  · exact hbot_case (identities_eq_bot C hab) (identities_eq_bot D fun h => hab (hobj h))

private theorem lmap_sumIncl {I : Type} {A B : I → GComplex k}
    (f : ∀ i, GComplex.Hom (A i) (B i)) (i : I) (x : (A i).V) :
    DirectSum.lmap (fun i => (f i).f) (GComplex.sumIncl A i x) =
      GComplex.sumIncl B i ((f i).f x) := by
  classical
  exact DirectSum.lmap_lof (fun i => (f i).f) i x

private def sumMap {I : Type} {A B : I → GComplex k}
    (f : ∀ i, GComplex.Hom (A i) (B i)) : GComplex.Hom (GComplex.sum I A) (GComplex.sum I B) where
  f := DirectSum.lmap fun i => (f i).f
  comm := by
    classical
    refine GComplex.sum_ext fun i x => ?_
    change DirectSum.lmap (fun i => (f i).f) ((GComplex.sum I A).d (GComplex.sumIncl A i x)) =
      (GComplex.sum I B).d (DirectSum.lmap (fun i => (f i).f) (GComplex.sumIncl A i x))
    rw [GComplex.sum_d_incl, lmap_sumIncl, lmap_sumIncl, GComplex.sum_d_incl, (f i).comm_apply]
  deg_le h q := by
    classical
    refine GComplex.sum_deg_le fun i x hx => ?_
    change DirectSum.lmap (fun i => (f i).f) (GComplex.sumIncl A i x) ∈ (GComplex.sum I B).deg h q
    rw [lmap_sumIncl]
    exact GComplex.sumIncl_mem B i ((f i).deg_le h q hx)

private theorem sumMap_quasiIso {I : Type} {A B : I → GComplex k}
    (f : ∀ i, GComplex.Hom (A i) (B i)) (hf : ∀ i, (f i).QuasiIso) : (sumMap f).QuasiIso := by
  apply GComplex.Hom.quasiIso_of_acyclic_cone
  apply GComplex.acyclic_of_cycles_bound
  classical
  intro z hz
  change (⨁ i, (A i).V) × (⨁ i, (B i).V) at z
  obtain ⟨u, v⟩ := z
  choose s hs using fun i => ((f i).acyclic_cone (hf i)).exists_contraction
  have hz' (i : I) : (GComplex.cone (f i)).d (u i, v i) = 0 := by
    have hi := congrArg
      (fun w : (⨁ i, (A i).V) × (⨁ i, (B i).V) => (w.1 i, w.2 i)) hz
    rw [GComplex.cone_d_apply] at hi ⊢
    exact hi
  let u' := DFinsupp.zipWith (fun i a b => (s i (a, b)).1)
    (fun i => congrArg Prod.fst (map_zero (s i))) u v
  let v' := DFinsupp.zipWith (fun i a b => (s i (a, b)).2)
    (fun i => congrArg Prod.snd (map_zero (s i))) u v
  have he (i : I) : (GComplex.cone (f i)).d (s i (u i, v i)) = (u i, v i) := by
    simpa only [hz' i, map_zero, add_zero] using hs i (u i, v i)
  refine ⟨(u', v'), ?_⟩
  rw [GComplex.cone_d_apply]
  refine Prod.ext (DFinsupp.ext fun i => ?_) (DFinsupp.ext fun i => ?_)
  · change (show (⨁ i, (A i).V) from -(GComplex.sum I A).d u') i = u i
    rw [DFinsupp.neg_apply]
    have h := he i
    rw [GComplex.cone_d_apply] at h
    exact congrArg Prod.fst h
  · exact congrArg Prod.snd (he i)

private def sumReindex {I J : Type} (e : I → J) {A : I → GComplex k} {B : J → GComplex k}
    (f : ∀ i, GComplex.Hom (A i) (B (e i))) :
    GComplex.Hom (GComplex.sum I A) (GComplex.sum J B) :=
  GComplex.sumLiftHom fun i => (GComplex.sumInclHom B (e i)).comp (f i)

private theorem sumReindex_quasiIso {I J : Type} (e : I → J) (he : Function.Bijective e)
    {A : I → GComplex k} {B : J → GComplex k} (f : ∀ i, GComplex.Hom (A i) (B (e i)))
    (hf : ∀ i, (f i).QuasiIso) : (sumReindex e f).QuasiIso := by
  let eqv := Equiv.ofBijective e he
  let reindex : GComplex.Hom (GComplex.sum I (fun i => B (e i))) (GComplex.sum J B) :=
    GComplex.sumLiftHom fun i => GComplex.sumInclHom B (e i)
  let reindexInv : GComplex.Hom (GComplex.sum J B) (GComplex.sum I (fun i => B (e i))) :=
    GComplex.sumLiftHom fun j =>
      (GComplex.sumInclHom (fun i => B (e i)) (eqv.symm j)).comp
        (homOfEq (congrArg B (eqv.apply_symm_apply j).symm))
  have hcomp : sumReindex e f = reindex.comp (sumMap f) := by
    refine GComplex.Hom.ext (GComplex.sum_ext fun i x => ?_)
    change (sumReindex e f).f (GComplex.sumIncl A i x) =
      reindex.f ((sumMap f).f (GComplex.sumIncl A i x))
    rw [sumReindex, GComplex.sumLiftHom_incl]
    have hsm : (sumMap f).f (GComplex.sumIncl A i x) =
        GComplex.sumIncl (fun i => B (e i)) i ((f i).f x) := lmap_sumIncl f i x
    rw [hsm]
    change GComplex.sumIncl B (e i) ((f i).f x) =
      reindex.f (GComplex.sumIncl (fun i => B (e i)) i ((f i).f x))
    rw [GComplex.sumLiftHom_incl]
    rfl
  have hbij : Function.Bijective reindex.f := by
    refine ⟨Function.LeftInverse.injective (g := reindexInv.f) fun x => ?_,
      Function.RightInverse.surjective (g := reindexInv.f) fun y => ?_⟩
    · suffices h : reindexInv.f ∘ₗ reindex.f = LinearMap.id from LinearMap.congr_fun h x
      refine GComplex.sum_ext fun i z => ?_
      change reindexInv.f (reindex.f (GComplex.sumIncl (fun i => B (e i)) i z)) =
        GComplex.sumIncl (fun i => B (e i)) i z
      rw [GComplex.sumLiftHom_incl]
      change reindexInv.f (GComplex.sumIncl B (e i) z) = _
      rw [GComplex.sumLiftHom_incl]
      change GComplex.sumIncl (fun i => B (e i)) (eqv.symm (e i))
          ((homOfEq (congrArg B (eqv.apply_symm_apply (e i)).symm)).f z) = _
      have hsi : i = eqv.symm (e i) := (eqv.symm_apply_apply i).symm
      have hcast : congrArg B (eqv.apply_symm_apply (e i)).symm =
          congrArg (fun i => B (e i)) hsi := Subsingleton.elim _ _
      rw [hcast]
      exact sumIncl_cast (B := fun i => B (e i)) hsi z
    · suffices h : reindex.f ∘ₗ reindexInv.f = LinearMap.id from LinearMap.congr_fun h y
      refine GComplex.sum_ext fun j z => ?_
      change reindex.f (reindexInv.f (GComplex.sumIncl B j z)) = GComplex.sumIncl B j z
      rw [GComplex.sumLiftHom_incl]
      change reindex.f (GComplex.sumIncl (fun i => B (e i)) (eqv.symm j)
          ((homOfEq (congrArg B (eqv.apply_symm_apply j).symm)).f z)) = _
      rw [GComplex.sumLiftHom_incl]
      exact sumIncl_cast (B := B) (eqv.apply_symm_apply j).symm z
  rw [hcomp]
  exact (reindex.quasiIso_of_bijective hbij).comp (sumMap_quasiIso f hf)

private theorem tensorMap_quasiIso {A A' B B' : GComplex k} {f : GComplex.Hom A A'}
    {g : GComplex.Hom B B'} (hf : f.QuasiIso) (hg : g.QuasiIso) : (f.tensorMap g).QuasiIso := by
  apply (Function.Bijective.of_comp_iff _ (GComplex.kunnethMap_bijective A B)).mp
  change Function.Bijective ((f.tensorMap g).mapH ∘ₗ GComplex.kunnethMap A B)
  rw [GComplex.kunnethMap_natural]
  exact (GComplex.kunnethMap_bijective A' B').comp (TensorProduct.map_bijective hf hg)

private def pushTailComplex {C D : DGCat k} (F : DGFunctor C D) (a : C.Obj) :
    (n : ℕ) → (c : C.Obj) →
      GComplex.Hom (tailComplex (Bimodule.diagonal C) a n c)
        (tailComplex (Bimodule.diagonal D) (F.obj a) n (F.obj c))
  | 0, c => F.map a c
  | n + 1, c => sumReindex F.obj fun b =>
      (shiftHom (reducedFunctorMap F b c)).tensorMap (pushTailComplex F a n b)

private theorem pushTailComplex_quasiIso {C D : DGCat k} (F : DGFunctor C D)
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful)
    (hid : ∀ a : C.Obj, C.id a = 0 ↔ D.id (F.obj a) = 0) (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj), (pushTailComplex F a n c).QuasiIso
  | 0, c => hff a c
  | n + 1, c => sumReindex_quasiIso F.obj hobj _ fun b =>
      tensorMap_quasiIso (shiftHom_quasiIso (reducedFunctorMap_quasiIso F hobj.1 hff hid b c))
        (pushTailComplex_quasiIso F hobj hff hid a n b)

private theorem congrLinearEquiv_lof {I : Type} [DecidableEq I] {M N : I → Type}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]
    (e : ∀ i, M i ≃ₗ[k] N i) (i : I) (x : M i) :
    DirectSum.congrLinearEquiv e (DirectSum.lof k I M i x) =
      DirectSum.lof k I N i (e i x) :=
  DirectSum.lmap_lof (fun j => (e j).toLinearMap) i x

private theorem pushTailEquiv_natural {C D : DGCat k} (F : DGFunctor C D) (a : C.Obj) :
    ∀ (n : ℕ) (c : C.Obj) (x : (tailComplex (Bimodule.diagonal C) a n c).V),
      tailEquiv (Bimodule.diagonal D) (F.obj a) n (F.obj c) ((pushTailComplex F a n c).f x) =
        pushNormalizedTail (diagonalPushCoefficient F) a n c
          (tailEquiv (Bimodule.diagonal C) a n c x)
  | 0, _, _ => rfl
  | n + 1, c, x => by
    classical
    let P := Bimodule.diagonal C
    let Q := Bimodule.diagonal D
    let φ := diagonalPushCoefficient F
    suffices h : (tailEquiv Q (F.obj a) (n + 1) (F.obj c)).toLinearMap ∘ₗ
          (pushTailComplex F a (n + 1) c).f =
        pushNormalizedTail φ a (n + 1) c ∘ₗ (tailEquiv P a (n + 1) c).toLinearMap from
      LinearMap.congr_fun h x
    refine GComplex.sum_ext (A := fun b =>
      ((reducedComplex C b c).shift).tensor (tailComplex P a n b)) fun b z => ?_
    refine TensorProduct.inductionOn z (fun u t => ?_)
      (fun z₁ z₂ h₁ h₂ => by
        simp only [LinearMap.comp_apply, map_add] at h₁ h₂ ⊢
        rw [h₁, h₂])
    obtain ⟨f, rfl⟩ := (identities C b c).mkQ_surjective u
    obtain ⟨w, hw⟩ := normalizeTail_surjective P a n b (tailEquiv P a n b t)
    have hL : tailEquiv Q (F.obj a) (n + 1) (F.obj c)
        ((pushTailComplex F a (n + 1) c).f
          (GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor (tailComplex P a n b))
            b (reduce C b c f ⊗ₜ[k] t))) =
        prepend Q (F.obj a) n (F.obj b) (F.obj c) ((F.map b c).f f)
          (tailEquiv Q (F.obj a) n (F.obj b) ((pushTailComplex F a n b).f t)) := by
      change tailEquiv Q (F.obj a) (n + 1) (F.obj c)
          ((sumReindex F.obj fun d => (shiftHom (reducedFunctorMap F d c)).tensorMap
            (pushTailComplex F a n d)).f
            (GComplex.sumIncl _ b (reduce C b c f ⊗ₜ[k] t))) = _
      rw [sumReindex, GComplex.sumLiftHom_incl]
      exact (congrLinearEquiv_lof (fun d => TensorProduct.congr
          (LinearEquiv.refl k (Reduced D d (F.obj c)))
          (tailEquiv Q (F.obj a) n d)) (F.obj b)
          (reduce D (F.obj b) (F.obj c) ((F.map b c).f f) ⊗ₜ[k]
            (pushTailComplex F a n b).f t)).trans rfl
    have hR : tailEquiv P a (n + 1) c
        (GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor (tailComplex P a n b))
          b (reduce C b c f ⊗ₜ[k] t)) =
        normalizeTail P a (n + 1) c (barGen C (barT (P.left a) n) c b f w) := by
      rw [normalizeTail_gen, hw]
      exact (congrLinearEquiv_lof (fun d => TensorProduct.congr
          (LinearEquiv.refl k (Reduced C d c)) (tailEquiv P a n d)) b
          (reduce C b c f ⊗ₜ[k] t)).trans rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change tailEquiv Q (F.obj a) (n + 1) (F.obj c)
        ((pushTailComplex F a (n + 1) c).f
          (GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor (tailComplex P a n b))
            b (reduce C b c f ⊗ₜ[k] t))) =
      pushNormalizedTail φ a (n + 1) c
        (tailEquiv P a (n + 1) c
          (GComplex.sumIncl (fun b => ((reducedComplex C b c).shift).tensor (tailComplex P a n b))
            b (reduce C b c f ⊗ₜ[k] t)))
    rw [hL, hR, pushNormalizedTail_normalize, F.pushBarT_gen, normalizeTail_gen,
      ← pushNormalizedTail_normalize φ a n b w, hw, ← pushTailEquiv_natural F a n b t]

private def pushNormalizedTailHom {C D : DGCat k} (F : DGFunctor C D) (a : C.Obj) (n : ℕ)
    (c : C.Obj) :
    GComplex.Hom (normalizedTail (Bimodule.diagonal C) a n c)
      (normalizedTail (Bimodule.diagonal D) (F.obj a) n (F.obj c)) :=
  (GComplex.transportMap _ (tailEquiv (Bimodule.diagonal D) (F.obj a) n (F.obj c))).comp
    ((pushTailComplex F a n c).comp
      (GComplex.transportInv _ (tailEquiv (Bimodule.diagonal C) a n c)))

private theorem pushNormalizedTailHom_f {C D : DGCat k} (F : DGFunctor C D) (a : C.Obj) (n : ℕ)
    (c : C.Obj) :
    (pushNormalizedTailHom F a n c).f =
      pushNormalizedTail (diagonalPushCoefficient F) a n c := by
  refine LinearMap.ext fun x => ?_
  change tailEquiv (Bimodule.diagonal D) (F.obj a) n (F.obj c)
      ((pushTailComplex F a n c).f
        ((tailEquiv (Bimodule.diagonal C) a n c).symm x)) = _
  rw [pushTailEquiv_natural, LinearEquiv.apply_symm_apply]
  rfl

private theorem pushNormalizedTailHom_quasiIso {C D : DGCat k} (F : DGFunctor C D)
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful)
    (hid : ∀ a : C.Obj, C.id a = 0 ↔ D.id (F.obj a) = 0) (a : C.Obj) (n : ℕ) (c : C.Obj) :
    (pushNormalizedTailHom F a n c).QuasiIso :=
  ((GComplex.transportMap _
      (tailEquiv (Bimodule.diagonal D) (F.obj a) n (F.obj c))).quasiIso_of_bijective
    (tailEquiv (Bimodule.diagonal D) (F.obj a) n (F.obj c)).bijective).comp
    ((pushTailComplex_quasiIso F hobj hff hid a n c).comp
      ((GComplex.transportInv _ (tailEquiv (Bimodule.diagonal C) a n c)).quasiIso_of_bijective
        (tailEquiv (Bimodule.diagonal C) a n c).symm.bijective))

private def pushLayerComplexHom {C D : DGCat k} (F : DGFunctor C D) (n : ℕ) :
    GComplex.Hom (layerComplex (Bimodule.diagonal C) n)
      (layerComplex (Bimodule.diagonal D) n) :=
  sumReindex F.obj fun a => pushNormalizedTailHom F a n a

private theorem pushLayerComplexHom_f {C D : DGCat k} (F : DGFunctor C D) (n : ℕ) :
    (pushLayerComplexHom F n).f = pushNormalizedLayer (diagonalPushCoefficient F) n := by
  classical
  refine GComplex.sum_ext
    (A := fun a => normalizedTail (Bimodule.diagonal C) a n a) fun a x => ?_
  have hL : (pushLayerComplexHom F n).f
      (GComplex.sumIncl (fun b => normalizedTail (Bimodule.diagonal C) b n b) a x) =
      GComplex.sumIncl (fun b => normalizedTail (Bimodule.diagonal D) b n b) (F.obj a)
        (pushNormalizedTail (diagonalPushCoefficient F) a n a x) := by
    have h1 := GComplex.sumLiftHom_incl
      (A := fun b => normalizedTail (Bimodule.diagonal C) b n b)
      (fun b => (GComplex.sumInclHom (fun d => normalizedTail (Bimodule.diagonal D) d n d)
        (F.obj b)).comp (pushNormalizedTailHom F b n b)) a x
    refine h1.trans ?_
    change GComplex.sumIncl (fun b => normalizedTail (Bimodule.diagonal D) b n b) (F.obj a)
        ((pushNormalizedTailHom F a n a).f x) = _
    rw [pushNormalizedTailHom_f]
    rfl
  have hR : pushNormalizedLayer (diagonalPushCoefficient F) n
      (GComplex.sumIncl (fun b => normalizedTail (Bimodule.diagonal C) b n b) a x) =
      GComplex.sumIncl (fun b => normalizedTail (Bimodule.diagonal D) b n b) (F.obj a)
        (pushNormalizedTail (diagonalPushCoefficient F) a n a x) := by
    exact (DirectSum.toModule_lof k
      (M := fun b => Tail (Bimodule.diagonal C) b n b) a x).trans rfl
  exact hL.trans hR.symm

private theorem pushLayerComplexHom_quasiIso {C D : DGCat k} (F : DGFunctor C D)
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful)
    (hid : ∀ a : C.Obj, C.id a = 0 ↔ D.id (F.obj a) = 0) (n : ℕ) :
    (pushLayerComplexHom F n).QuasiIso :=
  sumReindex_quasiIso F.obj hobj _ fun a =>
    pushNormalizedTailHom_quasiIso F hobj hff hid a n a

private theorem pushNormalized_apply_length {C D : DGCat k} (F : DGFunctor C D)
    (u : Chains (Bimodule.diagonal C)) (n : ℕ) :
    (pushNormalized (diagonalPushCoefficient F) u) n =
      pushNormalizedLayer (diagonalPushCoefficient F) n (u n) := by
  let P := Bimodule.diagonal C
  let Q := Bimodule.diagonal D
  let φ := diagonalPushCoefficient F
  suffices h : DirectSum.component k ℕ (Layer Q) n ∘ₗ pushNormalized φ =
      pushNormalizedLayer φ n ∘ₗ DirectSum.component k ℕ (Layer P) n from
    LinearMap.congr_fun h u
  refine DirectSum.linearMap_ext k fun m => LinearMap.ext fun x => ?_
  change (pushNormalized φ (DirectSum.lof k ℕ (Layer P) m x)) n =
    pushNormalizedLayer φ n ((DirectSum.lof k ℕ (Layer P) m x) n)
  have hpush : pushNormalized φ (DirectSum.lof k ℕ (Layer P) m x) =
      DirectSum.lof k ℕ (Layer Q) m (pushNormalizedLayer φ m x) := by
    refine (DirectSum.toModule_lof k (M := Layer P) m x).trans ?_
    exact lof_dec_irrel (k := k) (N := Layer Q)
      (fun i j => Classical.propDecidable (i = j)) instDecidableEqNat m _
  rw [hpush]
  by_cases hmn : m = n
  · subst hmn
    exact (DirectSum.of_eq_same m (pushNormalizedLayer φ m x)).trans
      (congrArg (pushNormalizedLayer φ m) (DirectSum.of_eq_same m x).symm)
  · change DFinsupp.single m (pushNormalizedLayer φ m x) n =
      pushNormalizedLayer φ n (DFinsupp.single m x n)
    rw [DFinsupp.single_eq_of_ne (Ne.symm hmn), DFinsupp.single_eq_of_ne (Ne.symm hmn), map_zero]

private def pushConeProj {C D : DGCat k} (F : DGFunctor C D) (n : ℕ) :
    (GComplex.cone (diagonalPushHom F)).V →ₗ[k] (GComplex.cone (pushLayerComplexHom F n)).V :=
  LinearMap.prodMap
    (DirectSum.component k ℕ (Layer (Bimodule.diagonal C)) n)
    (DirectSum.component k ℕ (Layer (Bimodule.diagonal D)) n)

private def pushConeInsert {C D : DGCat k} (F : DGFunctor C D) (n : ℕ) :
    (GComplex.cone (pushLayerComplexHom F n)).V →ₗ[k] (GComplex.cone (diagonalPushHom F)).V :=
  LinearMap.prodMap
    (DirectSum.lof k ℕ (Layer (Bimodule.diagonal C)) n)
    (DirectSum.lof k ℕ (Layer (Bimodule.diagonal D)) n)

private def pushConeFace {C D : DGCat k} (F : DGFunctor C D) (n : ℕ) :
    (GComplex.cone (pushLayerComplexHom F (n + 1))).V →ₗ[k]
      (GComplex.cone (pushLayerComplexHom F n)).V :=
  LinearMap.prodMap (-boundaryLayer (Bimodule.diagonal C) n)
    (boundaryLayer (Bimodule.diagonal D) n)

private theorem pushConeProj_d {C D : DGCat k} (F : DGFunctor C D) (n : ℕ)
    (z : (GComplex.cone (diagonalPushHom F)).V) :
    pushConeProj F n ((GComplex.cone (diagonalPushHom F)).d z) =
      (GComplex.cone (pushLayerComplexHom F n)).d (pushConeProj F n z) +
        pushConeFace F n (pushConeProj F (n + 1) z) := by
  let P := Bimodule.diagonal C
  let Q := Bimodule.diagonal D
  change Chains P × Chains Q at z
  rcases z with ⟨u, v⟩
  rw [GComplex.cone_d_apply]
  change ((show Chains P from -(complex P).d u) n,
      ((show Chains Q from (diagonalPushHom F).f u) + (show Chains Q from (complex Q).d v)) n) =
    (show Layer P n × Layer Q n from (GComplex.cone (pushLayerComplexHom F n)).d (u n, v n)) +
      (-boundaryLayer P n (u (n + 1)), boundaryLayer Q n (v (n + 1)))
  rw [GComplex.cone_d_apply, DFinsupp.neg_apply, DFinsupp.add_apply, d_apply_length,
    d_apply_length, pushLayerComplexHom_f]
  change (-((show Layer P n from (layerComplex P n).d (u n)) + boundaryLayer P n (u (n + 1))),
      pushNormalized (diagonalPushCoefficient F) u n +
        ((show Layer Q n from (layerComplex Q n).d (v n)) + boundaryLayer Q n (v (n + 1)))) = _
  rw [pushNormalized_apply_length F u n]
  exact Prod.ext (neg_add _ _) (add_assoc _ _ _).symm

private theorem pushConeProj_insert_same {C D : DGCat k} (F : DGFunctor C D) (n : ℕ)
    (z : (GComplex.cone (pushLayerComplexHom F n)).V) :
    pushConeProj F n (pushConeInsert F n z) = z :=
  Prod.ext (DirectSum.lof_apply k (M := Layer (Bimodule.diagonal C)) n z.1)
    (DirectSum.lof_apply k (M := Layer (Bimodule.diagonal D)) n z.2)

private theorem pushConeProj_insert_ne {C D : DGCat k} (F : DGFunctor C D) {m n : ℕ} (h : m ≠ n)
    (z : (GComplex.cone (pushLayerComplexHom F m)).V) :
    pushConeProj F n (pushConeInsert F m z) = 0 :=
  Prod.ext (DFinsupp.single_eq_of_ne h.symm) (DFinsupp.single_eq_of_ne h.symm)

private theorem pushCone_cycle_bounds_of_cutoff {C D : DGCat k} (F : DGFunctor C D)
    (h : ∀ n, (pushLayerComplexHom F n).QuasiIso) (N : ℕ)
    (z : (GComplex.cone (diagonalPushHom F)).V)
    (hz : (GComplex.cone (diagonalPushHom F)).d z = 0)
    (hs : ∀ n, N ≤ n → pushConeProj F n z = 0) :
    ∃ y, (GComplex.cone (diagonalPushHom F)).d y = z := by
  induction N generalizing z with
  | zero =>
    have hzero : z = 0 :=
      Prod.ext (DFinsupp.ext fun n => congrArg Prod.fst (hs n (Nat.zero_le n)))
        (DFinsupp.ext fun n => congrArg Prod.snd (hs n (Nat.zero_le n)))
    exact ⟨0, (map_zero _).trans hzero.symm⟩
  | succ n ih =>
    have htop := pushConeProj_d F n z
    rw [hz, hs (n + 1) le_rfl, map_zero, map_zero, add_zero] at htop
    obtain ⟨y, hy⟩ := ((pushLayerComplexHom F n).acyclic_cone (h n)).cycle_bounds _ htop.symm
    let y' := pushConeInsert F n y
    let z' := z - (GComplex.cone (diagonalPushHom F)).d y'
    have hz' : (GComplex.cone (diagonalPushHom F)).d z' = 0 := by
      change (GComplex.cone (diagonalPushHom F)).d
        (z - (GComplex.cone (diagonalPushHom F)).d y') = 0
      rw [map_sub, hz, GComplex.d_d, sub_zero]
    have hs' (m : ℕ) (hm : n ≤ m) : pushConeProj F m z' = 0 := by
      change pushConeProj F m (z - (GComplex.cone (diagonalPushHom F)).d y') = 0
      rw [map_sub, pushConeProj_d, pushConeProj_insert_ne F (by omega : n ≠ m + 1) y,
        map_zero, add_zero]
      rcases eq_or_lt_of_le hm with rfl | hlt
      · rw [pushConeProj_insert_same, hy, sub_self]
      · rw [pushConeProj_insert_ne F hlt.ne, map_zero, hs m hlt, sub_zero]
    obtain ⟨w, hw⟩ := ih z' hz' hs'
    exact ⟨w + y', (map_add _ _ _).trans (hw ▸ sub_add_cancel _ _)⟩

/-- Over a field `k`, a dg functor `F : DGFunctor C D` that is bijective on objects,
quasi-fully-faithful, and preserves vanishing of object identities induces a quasi-isomorphism
on strict normalized diagonal Hochschild chains (paper X, lines 3980–3993, 5868–5869). -/
theorem diagonalPushHom_quasiIso {C D : DGCat k} (F : DGFunctor C D)
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful)
    (hid : ∀ a : C.Obj, C.id a = 0 ↔ D.id (F.obj a) = 0) :
    (diagonalPushHom F).QuasiIso := by
  apply GComplex.Hom.quasiIso_of_acyclic_cone
  apply GComplex.acyclic_of_cycles_bound
  intro z hz
  obtain ⟨m, hm⟩ := exists_cutoff (Bimodule.diagonal C) z.1
  obtain ⟨n, hn⟩ := exists_cutoff (Bimodule.diagonal D) z.2
  exact pushCone_cycle_bounds_of_cutoff F (pushLayerComplexHom_quasiIso F hobj hff hid)
    (max m n) z hz fun i hi =>
      Prod.ext (hm i ((le_max_left m n).trans hi)) (hn i ((le_max_right m n).trans hi))

/-- If every identity of `C` represents a nonzero cohomology class, then any quasi-fully-faithful
dg functor `F : DGFunctor C D` automatically preserves nonvanishing of object identities. -/
theorem id_eq_zero_iff_of_cls_ne_zero {C D : DGCat k} (F : DGFunctor C D)
    (hff : F.IsQuasiFullyFaithful)
    (hC : ∀ a : C.Obj, (C.Hom a a).cls (C.id a) (C.id_closed a) ≠ 0) (a : C.Obj) :
    C.id a = 0 ↔ D.id (F.obj a) = 0 := by
  have hC0 : C.id a ≠ 0 := fun h => hC a (by
    rw [(C.Hom a a).cls_eq_zero_iff_exists]
    exact ⟨0, (map_zero _).trans h.symm⟩)
  have hD0 : D.id (F.obj a) ≠ 0 := fun h => by
    have hcls : (F.map a a).mapH ((C.Hom a a).cls (C.id a) (C.id_closed a)) = 0 := by
      rw [(F.map a a).mapH_cls, (D.Hom (F.obj a) (F.obj a)).cls_eq_zero_iff_exists]
      exact ⟨0, (map_zero _).trans (h.symm.trans (F.map_id a).symm)⟩
    exact hC a ((hff a a).1 (hcls.trans (map_zero _).symm))
  exact ⟨fun h => (hC0 h).elim, fun h => (hD0 h).elim⟩

/-- When every identity of `C` is nonzero in cohomology, any object-bijective
quasi-fully-faithful dg functor `F : DGFunctor C D` induces a quasi-isomorphism on strict
diagonal Hochschild traces. -/
theorem diagonalPushHom_quasiIso_of_cls_ne_zero {C D : DGCat k} (F : DGFunctor C D)
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful)
    (hC : ∀ a : C.Obj, (C.Hom a a).cls (C.id a) (C.id_closed a) ≠ 0) :
    (diagonalPushHom F).QuasiIso :=
  diagonalPushHom_quasiIso F hobj hff (id_eq_zero_iff_of_cls_ne_zero F hff hC)

end DiagonalPushField

end ExoticS4.Strict.Trace

/-! ### Section 2: Reference-matching independence and disk trace comparisons -/

namespace ExoticS4.Gl2.Annular

open CategoryTheory Equiv DGCat Strict Hochschild Tangle.MatchingModel

section ReferenceChangeRing

variable {O : Type} [Fintype O] {R k : Type} [CommRing R] [Invertible (2 : R)]
  [CommRing k] [Algebra k R] {P : Pigments R}

private def homComplexEq (hT : Transcendental k P.teeVal) {a₁ a₂ b₁ b₂ : Arc P k O}
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    GComplex.Hom (Arc₀.homComplex hT a₁ b₁) (Arc₀.homComplex hT a₂ b₂) :=
  congrArg₂ (Arc₀.homComplex hT) ha hb ▸ GComplex.Hom.id (Arc₀.homComplex hT a₁ b₁)

private theorem homComplexEq_id (hT : Transcendental k P.teeVal) {a₁ a₂ : Arc P k O}
    (ha : a₁ = a₂) :
    (homComplexEq hT ha ha).f (𝟙 ((Arc₀.reduce P k O).obj a₁)) =
      𝟙 ((Arc₀.reduce P k O).obj a₂) := by
  subst ha
  rfl

private theorem homComplexEq_comp (hT : Transcendental k P.teeVal)
    {a₁ a₂ b₁ b₂ c₁ c₂ : Arc P k O} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂)
    (f : (Arc₀.reduce P k O).obj a₁ ⟶ (Arc₀.reduce P k O).obj b₁)
    (g : (Arc₀.reduce P k O).obj b₁ ⟶ (Arc₀.reduce P k O).obj c₁) :
    (homComplexEq hT ha hc).f (f ≫ g) =
      (homComplexEq hT ha hb).f f ≫ (homComplexEq hT hb hc).f g := by
  subst ha; subst hb; subst hc
  rfl

private theorem homComplexEq_reduce (hT : Transcendental k P.teeVal)
    {a₁ a₂ b₁ b₂ : Arc P k O} (ha : a₁ = a₂) (hb : b₁ = b₂) (f : a₁ ⟶ b₁) :
    (homComplexEq hT ha hb).f ((Arc₀.reduce P k O).map f) =
      (Arc₀.reduce P k O).map
        (⟨f.val, by subst ha; subst hb; exact f.property⟩ : a₂ ⟶ b₂) := by
  subst ha; subst hb
  rfl

omit [Fintype O] [Invertible (2 : R)] [CommRing k] [Algebra k R] in
private theorem leftMul_perm_eq (τ : Perm O) (a b : Arc P k O) :
    (τ * b.perm)⁻¹ * (τ * a.perm) = b.perm⁻¹ * a.perm := by
  rw [mul_inv_rev, mul_assoc, ← mul_assoc τ⁻¹ τ a.perm, inv_mul_cancel, one_mul]

/-- Left translation of permutations as an automorphism of `Arc P k O`. -/
def arcLeftMulFunctor (τ : Perm O) : Arc P k O ⥤ Arc P k O where
  obj a := ⟨τ * a.perm⟩
  map {a b} f := ⟨f.val, (leftMul_perm_eq τ a b).symm ▸ f.property⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

private theorem arcLeftMulFunctor_teeRel (τ : Perm O) ⦃a b : Arc P k O⦄ (f g : a ⟶ b)
    (h : Arc.teeRel f g) :
    Arc.teeRel ((arcLeftMulFunctor (k := k) (P := P) τ).map f)
      ((arcLeftMulFunctor (k := k) (P := P) τ).map g) := by
  change f.val - g.val ∈ P.teeSub k ((τ * b.perm)⁻¹ * (τ * a.perm))
  rw [leftMul_perm_eq τ a b]
  exact h

/-- Left translation of permutations on the `T = 0` fibre `Arc₀ P k O`. -/
def arcZeroLeftMulFunctor (τ : Perm O) : Arc₀ P k O ⥤ Arc₀ P k O :=
  CategoryTheory.Quotient.lift Arc.teeRel
    ((arcLeftMulFunctor (k := k) (P := P) τ) ⋙ Arc₀.reduce P k O)
    fun _ _ _ _ h => CategoryTheory.Quotient.sound _ (arcLeftMulFunctor_teeRel τ _ _ h)

private theorem arcZeroLeftMulFunctor_map_reduce (τ : Perm O) {a b : Arc P k O} (f : a ⟶ b) :
    (arcZeroLeftMulFunctor (k := k) (P := P) τ).map ((Arc₀.reduce P k O).map f) =
      (Arc₀.reduce P k O).map ((arcLeftMulFunctor (k := k) (P := P) τ).map f) :=
  rfl

private theorem arcZeroLeftMulFunctor_map_add (τ : Perm O) {a b : Arc P k O}
    (f g : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) :
    (arcZeroLeftMulFunctor (k := k) (P := P) τ).map (f + g) =
      (arcZeroLeftMulFunctor (k := k) (P := P) τ).map f +
        (arcZeroLeftMulFunctor (k := k) (P := P) τ).map g := by
  obtain ⟨f', rfl⟩ := Arc₀.map_surjective f
  obtain ⟨g', rfl⟩ := Arc₀.map_surjective g
  rw [← (Arc₀.reduce P k O).map_add, arcZeroLeftMulFunctor_map_reduce,
    arcZeroLeftMulFunctor_map_reduce, arcZeroLeftMulFunctor_map_reduce,
    ← (Arc₀.reduce P k O).map_add]
  rfl

private theorem arcZeroLeftMulFunctor_map_smul (τ : Perm O) {a b : Arc P k O} (c : k)
    (f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) :
    (arcZeroLeftMulFunctor (k := k) (P := P) τ).map (c • f) =
      c • (arcZeroLeftMulFunctor (k := k) (P := P) τ).map f := by
  obtain ⟨f', rfl⟩ := Arc₀.map_surjective f
  rw [← (Arc₀.reduce P k O).map_smul, arcZeroLeftMulFunctor_map_reduce,
    arcZeroLeftMulFunctor_map_reduce, ← (Arc₀.reduce P k O).map_smul]
  rfl

private theorem arcZeroLeftMulFunctor_map_zero (τ : Perm O) {a b : Arc P k O} :
    (arcZeroLeftMulFunctor (k := k) (P := P) τ).map
      (0 : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) = 0 := by
  have h := arcZeroLeftMulFunctor_map_smul (k := k) (P := P) τ (0 : k)
    (0 : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b)
  simpa only [zero_smul] using h

open Classical in
private theorem dotted_cast_mem (hT : Transcendental k P.teeVal) {π₁ π₂ : Perm O} (hπ : π₁ = π₂)
    (S : Finset (_root_.Quotient (Perm.SameCycle.setoid π₁)))
    (a₀ b₀ : Arc P k O) (h0 : b₀.perm⁻¹ * a₀.perm = π₂) (q : ℤ)
    (hdeg : (Fintype.card O : ℤ) -
        (Fintype.card (_root_.Quotient (Perm.SameCycle.setoid π₁)) : ℕ) + 2 * S.card = q) :
    (Arc₀.reduce P k O).map
        (⟨(P.homBasis hT π₁ (0, S)).val, by
          rw [h0, ← hπ]; exact (P.homBasis hT π₁ (0, S)).property⟩ : a₀ ⟶ b₀) ∈
      Arc₀.homDeg hT a₀ b₀ q := by
  subst hπ
  have hcard : ∀ (σ₁ σ₂ : Perm O) (h : σ₁ = σ₂)
      (T : Finset (_root_.Quotient (Perm.SameCycle.setoid σ₁))),
      (Fintype.card (_root_.Quotient (Perm.SameCycle.setoid σ₂)) : ℤ) =
        Fintype.card (_root_.Quotient (Perm.SameCycle.setoid σ₁)) ∧
      ((h ▸ T : Finset (_root_.Quotient (Perm.SameCycle.setoid σ₂))).card : ℤ) = T.card ∧
      (P.homBasis hT σ₂ (0, h ▸ T)).val = (P.homBasis hT σ₁ (0, T)).val := by
    intro σ₁ σ₂ h T
    subst h
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hc1, hc2, hval⟩ := hcard π₁ (b₀.perm⁻¹ * a₀.perm) h0.symm S
  let S' : Finset (_root_.Quotient (Perm.SameCycle.setoid (b₀.perm⁻¹ * a₀.perm))) :=
    h0.symm ▸ S
  have hdeg' : Arc₀.degree a₀ b₀ S' = q := by
    unfold Arc₀.degree Arc₀.circles
    rw [hc1, hc2]
    exact hdeg
  have heq : (⟨(P.homBasis hT π₁ (0, S)).val, by
        rw [h0]; exact (P.homBasis hT π₁ (0, S)).property⟩ : a₀ ⟶ b₀) =
      Arc₀.homBasis hT a₀ b₀ (0, S') :=
    Subtype.ext hval.symm
  rw [heq]
  exact Submodule.subset_span ⟨⟨S', hdeg'⟩, rfl⟩

private theorem arcZeroLeftMulFunctor_mem_homDeg (hT : Transcendental k P.teeVal) (τ : Perm O)
    (a b : Arc P k O) (q : ℤ) {x : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b}
    (hx : x ∈ Arc₀.homDeg hT a b q) :
    (arcZeroLeftMulFunctor (k := k) (P := P) τ).map x ∈
      Arc₀.homDeg hT ⟨τ * a.perm⟩ ⟨τ * b.perm⟩ q := by
  let a' : Arc P k O := ⟨τ * a.perm⟩
  let b' : Arc P k O := ⟨τ * b.perm⟩
  let φ : ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) →ₗ[k]
      ((Arc₀.reduce P k O).obj a' ⟶ (Arc₀.reduce P k O).obj b') :=
    { toFun := (arcZeroLeftMulFunctor (k := k) (P := P) τ).map
      map_add' := fun f g => arcZeroLeftMulFunctor_map_add τ f g
      map_smul' := fun c f => arcZeroLeftMulFunctor_map_smul τ c f }
  change φ x ∈ Arc₀.homDeg hT a' b' q
  have hle : Arc₀.homDeg hT a b q ≤ (Arc₀.homDeg hT a' b' q).comap φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨S, hS⟩, rfl⟩
    exact dotted_cast_mem hT (leftMul_perm_eq τ a b).symm S a' b' rfl q hS
  exact hle hx

/-- Left translation of permutations as a strict dg automorphism of `Arc₀.dgCat hT`. -/
def arcLeftMulDG (hT : Transcendental k P.teeVal) (τ : Perm O) :
    DGFunctor (Arc₀.dgCat (O := O) hT) (Arc₀.dgCat (O := O) hT) where
  obj a := ⟨τ * a.perm⟩
  map a b :=
    { f :=
        { toFun := (arcZeroLeftMulFunctor (k := k) (P := P) τ).map
          map_add' := fun f g => arcZeroLeftMulFunctor_map_add τ f g
          map_smul' := fun c f => arcZeroLeftMulFunctor_map_smul τ c f }
      comm := rfl
      deg_le h q x hx := by
        change x ∈ (if h = 0 then Arc₀.homDeg hT a b q else ⊥) at hx
        change (arcZeroLeftMulFunctor (k := k) (P := P) τ).map x ∈
          (if h = 0 then Arc₀.homDeg hT ⟨τ * a.perm⟩ ⟨τ * b.perm⟩ q else ⊥)
        by_cases hh : h = 0
        · rw [ite_eq_left hh] at hx ⊢
          exact arcZeroLeftMulFunctor_mem_homDeg hT τ a b q hx
        · rw [ite_eq_right hh] at hx ⊢
          rw [(Submodule.mem_bot k).1 hx, arcZeroLeftMulFunctor_map_zero τ]
          exact (Submodule.mem_bot k).2 rfl }
  map_id a := (arcZeroLeftMulFunctor (k := k) (P := P) τ).map_id ((Arc₀.reduce P k O).obj a)
  map_comp a b c f g :=
    (arcZeroLeftMulFunctor (k := k) (P := P) τ).map_comp f g

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
private theorem toArc_changeRef {m : ℕ} (r₁ r₂ a : Matching m) :
    (⟨Matching.evenPerm r₁ r₂ * (Matching.toArc P k r₁ a).perm⟩ :
      Arc P k (Matching.Evens m)) = Matching.toArc P k r₂ a := by
  change (⟨Matching.evenPerm r₁ r₂ * Matching.evenPerm a r₁⟩ :
    Arc P k (Matching.Evens m)) = ⟨Matching.evenPerm a r₂⟩
  rw [Matching.evenPerm_mul a r₁ r₂]

/-- Strict change-of-reference dg isomorphism `matchingDisk hT r₁ → matchingDisk hT r₂`
between two reference matchings `r₁, r₂ : Matching m`. -/
def matchingDiskChangeRef (hT : Transcendental k P.teeVal) {m : ℕ} (r₁ r₂ : Matching m) :
    DGFunctor (matchingDisk hT r₁) (matchingDisk hT r₂) where
  obj a := a
  map a b :=
    (homComplexEq hT (toArc_changeRef (P := P) (k := k) r₁ r₂ a)
      (toArc_changeRef (P := P) (k := k) r₁ r₂ b)).comp
      ((arcLeftMulDG (O := Matching.Evens m) hT (Matching.evenPerm r₁ r₂)).map
        (Matching.toArc P k r₁ a) (Matching.toArc P k r₁ b))
  map_id a := by
    let a' : Matching m := a
    exact (congrArg (homComplexEq hT (toArc_changeRef (P := P) (k := k) r₁ r₂ a')
        (toArc_changeRef (P := P) (k := k) r₁ r₂ a')).f
      ((arcZeroLeftMulFunctor (k := k) (P := P) (Matching.evenPerm r₁ r₂)).map_id
        ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r₁ a')))).trans
      (homComplexEq_id hT (toArc_changeRef (P := P) (k := k) r₁ r₂ a'))
  map_comp a b c f g := by
    let a' : Matching m := a
    let b' : Matching m := b
    let c' : Matching m := c
    change (homComplexEq hT (toArc_changeRef (P := P) (k := k) r₁ r₂ a')
        (toArc_changeRef (P := P) (k := k) r₁ r₂ c')).f
        ((arcZeroLeftMulFunctor (k := k) (P := P) (Matching.evenPerm r₁ r₂)).map (f ≫ g)) =
      (homComplexEq hT (toArc_changeRef (P := P) (k := k) r₁ r₂ a')
        (toArc_changeRef (P := P) (k := k) r₁ r₂ b')).f
        ((arcZeroLeftMulFunctor (k := k) (P := P) (Matching.evenPerm r₁ r₂)).map f) ≫
      (homComplexEq hT (toArc_changeRef (P := P) (k := k) r₁ r₂ b')
        (toArc_changeRef (P := P) (k := k) r₁ r₂ c')).f
        ((arcZeroLeftMulFunctor (k := k) (P := P) (Matching.evenPerm r₁ r₂)).map g)
    rw [(arcZeroLeftMulFunctor (k := k) (P := P) (Matching.evenPerm r₁ r₂)).map_comp]
    exact homComplexEq_comp hT (toArc_changeRef (P := P) (k := k) r₁ r₂ a')
      (toArc_changeRef (P := P) (k := k) r₁ r₂ b')
      (toArc_changeRef (P := P) (k := k) r₁ r₂ c') _ _

private theorem matchingDiskChangeRef_map_reduce (hT : Transcendental k P.teeVal) {m : ℕ}
    (r₁ r₂ a b : Matching m) (f : Matching.toArc P k r₁ a ⟶ Matching.toArc P k r₁ b) :
    ((matchingDiskChangeRef hT r₁ r₂).map a b).f ((Arc₀.reduce P k (Matching.Evens m)).map f) =
      (Arc₀.reduce P k (Matching.Evens m)).map
        (⟨f.val, by
          have h1 := Matching.toArc_perm a b P k r₁
          have h2 := Matching.toArc_perm a b P k r₂
          rw [h2, ← h1]
          exact f.property⟩ : Matching.toArc P k r₂ a ⟶ Matching.toArc P k r₂ b) := by
  change (homComplexEq hT (toArc_changeRef (P := P) (k := k) r₁ r₂ a)
      (toArc_changeRef (P := P) (k := k) r₁ r₂ b)).f
      ((Arc₀.reduce P k (Matching.Evens m)).map
        ((arcLeftMulFunctor (k := k) (P := P) (Matching.evenPerm r₁ r₂)).map f)) = _
  exact homComplexEq_reduce hT (toArc_changeRef (P := P) (k := k) r₁ r₂ a)
    (toArc_changeRef (P := P) (k := k) r₁ r₂ b) _

private theorem dgFunctor_eq_of_same_obj {C D : DGCat k} {F G : DGFunctor C D}
    (hobj : F.obj = G.obj) (hmap : ∀ a b, HEq (F.map a b) (G.map a b)) : F = G := by
  cases F with
  | mk objF mapF idF compF =>
    cases G with
    | mk objG mapG idG compG =>
      dsimp only at hobj hmap
      subst hobj
      have hm : mapF = mapG := by
        funext a b
        exact eq_of_heq (hmap a b)
      subst hm
      rfl

/-- Composition law for reference-matching change-of-base dg functors. -/
theorem matchingDiskChangeRef_comp (hT : Transcendental k P.teeVal) {m : ℕ}
    (r₁ r₂ r₃ : Matching m) :
    (matchingDiskChangeRef hT r₂ r₃).compFunctor (matchingDiskChangeRef hT r₁ r₂) =
      matchingDiskChangeRef hT r₁ r₃ := by
  refine dgFunctor_eq_of_same_obj rfl fun a b => heq_of_eq ?_
  refine GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  obtain ⟨f, rfl⟩ := Arc₀.map_surjective x
  change ((matchingDiskChangeRef hT r₂ r₃).map a b).f
      (((matchingDiskChangeRef hT r₁ r₂).map a b).f
        ((Arc₀.reduce P k (Matching.Evens m)).map f)) =
    ((matchingDiskChangeRef hT r₁ r₃).map a b).f
      ((Arc₀.reduce P k (Matching.Evens m)).map f)
  rw [matchingDiskChangeRef_map_reduce, matchingDiskChangeRef_map_reduce,
    matchingDiskChangeRef_map_reduce]

/-- Identity law for reference-matching change-of-base dg functors. -/
theorem matchingDiskChangeRef_self (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m) :
    matchingDiskChangeRef hT r r = DGFunctor.id (matchingDisk hT r) := by
  refine dgFunctor_eq_of_same_obj rfl fun a b => heq_of_eq ?_
  refine GComplex.Hom.ext (LinearMap.ext fun x => ?_)
  obtain ⟨f, rfl⟩ := Arc₀.map_surjective x
  rw [matchingDiskChangeRef_map_reduce]
  rfl

/-- Strict chain isomorphism changing the reference matching on strict diagonal matching traces. -/
def matchingDiskTraceChangeRef (hT : Transcendental k P.teeVal) {m : ℕ} (r₁ r₂ : Matching m) :
    GComplex.Hom (Trace.complex (Bimodule.diagonal (matchingDisk hT r₁)))
      (Trace.complex (Bimodule.diagonal (matchingDisk hT r₂))) :=
  Trace.diagonalPushHom (matchingDiskChangeRef hT r₁ r₂)

/-- `matchingDiskTraceChangeRef` is a quasi-isomorphism over any commutative ring `k`. -/
theorem matchingDiskTraceChangeRef_quasiIso (hT : Transcendental k P.teeVal) {m : ℕ}
    (r₁ r₂ : Matching m) : (matchingDiskTraceChangeRef hT r₁ r₂).QuasiIso :=
  Trace.diagonalPushHom_quasiIso_of_inverse (matchingDiskChangeRef hT r₁ r₂)
    (matchingDiskChangeRef hT r₂ r₁)
    ((matchingDiskChangeRef_comp hT r₂ r₁ r₂).trans (matchingDiskChangeRef_self hT r₂))
    ((matchingDiskChangeRef_comp hT r₁ r₂ r₁).trans (matchingDiskChangeRef_self hT r₁))

/-! ### Unreduced foam to strict diagonal trace comparisons (`CommRing k`) -/

private theorem quasiIsomorphic_of_hom_quasiIso {A B : GComplex k} {φ : GComplex.Hom A B}
    (hφ : φ.QuasiIso) : A.QuasiIsomorphic B :=
  ⟨A, GComplex.Hom.id A, φ, (GComplex.DeformationRetract.id A).project_quasiIso, hφ⟩

/-- Direct bigraded chain map from `Hochschild.Unreduced.complex (foamMatchingDisk P r)` to
`Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))` via `normalizedComplex hT r`
(paper X, lines 3980–3993). -/
def unreducedFoamToStrictFoamTrace (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m) :
    GComplex.Hom (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r))
      (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))) :=
  (strictFoamTraceComparisonInv hT r).comp (foamCutMap hT r)

/-- `unreducedFoamToStrictFoamTrace` is a quasi-isomorphism over any commutative ring `k`. -/
theorem unreducedFoamToStrictFoamTrace_quasiIso (hT : Transcendental k P.teeVal) {m : ℕ}
    (r : Matching m) : (unreducedFoamToStrictFoamTrace hT r).QuasiIso :=
  (strictFoamTraceComparisonInv_quasiIso hT r).comp (foamCutMap_quasiIso hT r)

/-- Quasi-isomorphism between `Hochschild.Unreduced.complex (foamMatchingDisk P r)` and
`Trace.complex (Bimodule.diagonal (foamMatchingDisk P r))`, given `hT : Transcendental k P.teeVal`
(paper X, lines 3980–3993). -/
theorem foamMatchingDisk_unreduced_quasiIsomorphic_trace (hT : Transcendental k P.teeVal) {m : ℕ}
    (r : Matching m) :
    (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r)).QuasiIsomorphic
      (Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) P r))) :=
  quasiIsomorphic_of_hom_quasiIso (unreducedFoamToStrictFoamTrace_quasiIso hT r)

/-- Direct bigraded chain map from `Hochschild.Unreduced.complex (foamMatchingDisk P r)` to
`Trace.complex (Bimodule.diagonal (matchingDisk hT r))` (paper X, lines 3980–3993). -/
def unreducedFoamToStrictMatchingTrace (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m) :
    GComplex.Hom (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r))
      (Trace.complex (Bimodule.diagonal (matchingDisk hT r))) :=
  (strictMatchingTraceComparisonInv hT r).comp (foamCutMap hT r)

/-- `unreducedFoamToStrictMatchingTrace` is a quasi-isomorphism over any commutative ring `k`. -/
theorem unreducedFoamToStrictMatchingTrace_quasiIso (hT : Transcendental k P.teeVal) {m : ℕ}
    (r : Matching m) : (unreducedFoamToStrictMatchingTrace hT r).QuasiIso :=
  (strictMatchingTraceComparisonInv_quasiIso hT r).comp (foamCutMap_quasiIso hT r)

/-- Quasi-isomorphism between `Hochschild.Unreduced.complex (foamMatchingDisk P r)` and
`Trace.complex (Bimodule.diagonal (matchingDisk hT r))`, given `hT : Transcendental k P.teeVal`
(paper X, lines 3980–3993). -/
theorem matchingDisk_unreduced_quasiIsomorphic_trace (hT : Transcendental k P.teeVal) {m : ℕ}
    (r : Matching m) :
    (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r)).QuasiIsomorphic
      (Trace.complex (Bimodule.diagonal (matchingDisk hT r))) :=
  quasiIsomorphic_of_hom_quasiIso (unreducedFoamToStrictMatchingTrace_quasiIso hT r)

end ReferenceChangeRing

section FieldComparisons

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

/-- Every identity morphism in `matchingDisk hT r` represents a nonzero cohomology class. -/
theorem matchingDisk_id_cls_ne_zero {m : ℕ} (r a : Matching m) :
    ((matchingDisk hT r).Hom a a).cls ((matchingDisk hT r).id a)
      ((matchingDisk hT r).id_closed a) ≠ 0 := by
  intro h
  obtain ⟨y, hy⟩ := (((matchingDisk hT r).Hom a a).cls_eq_zero_iff_exists _ _).1 h
  have hid0 : ((matchingDisk hT r).id a) = 0 := hy.symm
  have hr : Module.finrank k (Arc₀.homDeg hT (Matching.toArc P k r a)
      (Matching.toArc P k r a) 0) = 1 := by
    rw [Matching.finrank_homDeg_toArc a a P k hT r 0, a.circleCount_self, arcRank,
      Finset.sum_eq_single 0]
    · simp
    · intro j hj hj0
      have := (Finset.mem_filter.mp hj).2
      omega
    · intro hm
      exact absurd (Finset.mem_filter.mpr ⟨by simp, by simp⟩) hm
  have hnt := Module.nontrivial_of_finrank_eq_succ hr
  obtain ⟨⟨f, _⟩, ⟨g, _⟩, hne⟩ := hnt.exists_pair_ne
  apply hne
  apply Subtype.ext
  have h0 : ∀ u : (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
      (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a), u = 0 := fun u => by
    have hu : (𝟙 ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a))) ≫ u = u :=
      Category.id_comp u
    rw [← hu]
    change (matchingDisk hT r).id a ≫ u = 0
    rw [hid0, Limits.zero_comp]
  exact (h0 f).trans (h0 g).symm

include hT in
/-- Every identity morphism in `foamMatchingDisk P r` represents a nonzero cohomology class. -/
theorem foamMatchingDisk_id_cls_ne_zero {m : ℕ} (r a : Matching m) :
    ((foamMatchingDisk (k := k) P r).Hom a a).cls ((foamMatchingDisk (k := k) P r).id a)
      ((foamMatchingDisk (k := k) P r).id_closed a) ≠ 0 := by
  intro h
  let F := noncrossingDGComparison P hT r
  have hmap : (F.map a a).mapH (((foamMatchingDisk (k := k) P r).Hom a a).cls
      ((foamMatchingDisk (k := k) P r).id a) ((foamMatchingDisk (k := k) P r).id_closed a)) = 0 :=
    by rw [h, map_zero]
  rw [(F.map a a).mapH_cls] at hmap
  exact matchingDisk_id_cls_ne_zero hT r a
    (((matchingDisk hT r).Hom a a).cls_congr _ _ (F.map_id a).symm |>.trans hmap)

/-- Direct quasi-isomorphism from `Hochschild.Unreduced.complex (foamMatchingDisk P r)` to
`Trace.complex (Bimodule.diagonal D)` induced by an object-bijective quasi-fully-faithful dg
functor `matchingDisk hT r → D`. -/
def unreducedFoamToTraceOfMatchingFunctor {m : ℕ} (r : Matching m) {D : DGCat k}
    (F : DGFunctor (matchingDisk hT r) D) :
    GComplex.Hom (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r))
      (Trace.complex (Bimodule.diagonal D)) :=
  (Trace.diagonalPushHom F).comp (unreducedFoamToStrictMatchingTrace hT r)

theorem unreducedFoamToTraceOfMatchingFunctor_quasiIso {m : ℕ} (r : Matching m) {D : DGCat k}
    (F : DGFunctor (matchingDisk hT r) D) (hobj : Function.Bijective F.obj)
    (hff : F.IsQuasiFullyFaithful) :
    (unreducedFoamToTraceOfMatchingFunctor hT r F).QuasiIso :=
  (Trace.diagonalPushHom_quasiIso_of_cls_ne_zero F hobj hff
    (matchingDisk_id_cls_ne_zero hT r)).comp
    (unreducedFoamToStrictMatchingTrace_quasiIso hT r)

/-- Quasi-isomorphism between `Hochschild.Unreduced.complex (foamMatchingDisk P r)` and
`Trace.complex (Bimodule.diagonal D)` for any object-bijective quasi-fully-faithful dg functor
`matchingDisk hT r → D` (paper X, lines 3980–3993, 4442–4467). -/
theorem unreducedFoam_quasiIsomorphic_of_matchingFunctor {m : ℕ} (r : Matching m) {D : DGCat k}
    (F : DGFunctor (matchingDisk hT r) D) (hobj : Function.Bijective F.obj)
    (hff : F.IsQuasiFullyFaithful) :
    (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r)).QuasiIsomorphic
      (Trace.complex (Bimodule.diagonal D)) :=
  quasiIsomorphic_of_hom_quasiIso
    (unreducedFoamToTraceOfMatchingFunctor_quasiIso hT r F hobj hff)

/-- Direct quasi-isomorphism from `Hochschild.Unreduced.complex (foamMatchingDisk P r)` to
`Trace.complex (Bimodule.diagonal D)` induced by an object-bijective quasi-fully-faithful dg
functor `foamMatchingDisk P r → D`. -/
def unreducedFoamToTraceOfFoamFunctor {m : ℕ} (r : Matching m) {D : DGCat k}
    (F : DGFunctor (foamMatchingDisk (k := k) P r) D) :
    GComplex.Hom (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r))
      (Trace.complex (Bimodule.diagonal D)) :=
  (Trace.diagonalPushHom F).comp (unreducedFoamToStrictFoamTrace hT r)

theorem unreducedFoamToTraceOfFoamFunctor_quasiIso {m : ℕ} (r : Matching m) {D : DGCat k}
    (F : DGFunctor (foamMatchingDisk (k := k) P r) D) (hobj : Function.Bijective F.obj)
    (hff : F.IsQuasiFullyFaithful) :
    (unreducedFoamToTraceOfFoamFunctor hT r F).QuasiIso :=
  (Trace.diagonalPushHom_quasiIso_of_cls_ne_zero F hobj hff
    (foamMatchingDisk_id_cls_ne_zero hT r)).comp
    (unreducedFoamToStrictFoamTrace_quasiIso hT r)

include hT in
/-- Quasi-isomorphism between `Hochschild.Unreduced.complex (foamMatchingDisk P r)` and
`Trace.complex (Bimodule.diagonal D)` for any object-bijective quasi-fully-faithful dg functor
`foamMatchingDisk P r → D` (paper X, lines 3980–3993, 4442–4467). -/
theorem unreducedFoam_quasiIsomorphic_of_foamFunctor {m : ℕ} (r : Matching m) {D : DGCat k}
    (F : DGFunctor (foamMatchingDisk (k := k) P r) D) (hobj : Function.Bijective F.obj)
    (hff : F.IsQuasiFullyFaithful) :
    (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r)).QuasiIsomorphic
      (Trace.complex (Bimodule.diagonal D)) :=
  quasiIsomorphic_of_hom_quasiIso
    (unreducedFoamToTraceOfFoamFunctor_quasiIso hT r F hobj hff)

/-- Quasi-isomorphism between `Hochschild.Unreduced.complex (foamMatchingDisk P r)` and any
complex `X` receiving a quasi-isomorphism from
`Trace.complex (Bimodule.diagonal (matchingDisk hT r))`. -/
theorem unreducedFoam_quasiIsomorphic_of_traceQuasiIso {m : ℕ} (r : Matching m) {X : GComplex k}
    (φ : GComplex.Hom (Trace.complex (Bimodule.diagonal (matchingDisk hT r))) X)
    (hφ : φ.QuasiIso) :
    (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r)).QuasiIsomorphic X :=
  quasiIsomorphic_of_hom_quasiIso
    (hφ.comp (unreducedFoamToStrictMatchingTrace_quasiIso hT r))

/-! ### Comparison for the concrete arc disk theory `Gl2DiskTheory.arc` -/

/-- The `m`-th disk category of `Gl2DiskTheory.arc P hT` is literally `matchingDisk hT` at the
chosen reference matching `Classical.choice ⟨r⟩`. -/
theorem arcDiskTheory_disk_eq {m : ℕ} (r : Matching m) :
    (Gl2DiskTheory.arc P hT).disk m = matchingDisk hT (Classical.choice ⟨r⟩) :=
  rfl

/-- Strict dg isomorphism `matchingDisk hT r → (Gl2DiskTheory.arc P hT).disk m` for any
reference matching `r : Matching m`. -/
def matchingToArcDiskDG {m : ℕ} (r : Matching m) :
    DGFunctor (matchingDisk hT r) ((Gl2DiskTheory.arc P hT).disk m) :=
  matchingDiskChangeRef hT r (Classical.choice ⟨r⟩)

/-- Strict inverse dg isomorphism `(Gl2DiskTheory.arc P hT).disk m → matchingDisk hT r`. -/
def arcDiskToMatchingDG {m : ℕ} (r : Matching m) :
    DGFunctor ((Gl2DiskTheory.arc P hT).disk m) (matchingDisk hT r) :=
  matchingDiskChangeRef hT (Classical.choice ⟨r⟩) r

/-- Strict dg isomorphism `foamMatchingDisk P r → (Gl2DiskTheory.arc P hT).disk m`. -/
def foamToArcDiskDG {m : ℕ} (r : Matching m) :
    DGFunctor (foamMatchingDisk (k := k) P r) ((Gl2DiskTheory.arc P hT).disk m) :=
  (matchingToArcDiskDG hT r).compFunctor (noncrossingDGComparison P hT r)

/-- Strict chain isomorphism on diagonal traces from `matchingDisk hT r` to
`(Gl2DiskTheory.arc P hT).disk m`. -/
def matchingToArcDiskTrace {m : ℕ} (r : Matching m) :
    GComplex.Hom (Trace.complex (Bimodule.diagonal (matchingDisk hT r)))
      (Trace.complex (Bimodule.diagonal ((Gl2DiskTheory.arc P hT).disk m))) :=
  matchingDiskTraceChangeRef hT r (Classical.choice ⟨r⟩)

/-- `matchingToArcDiskTrace` is a quasi-isomorphism (given `Field k` and
`hT : Transcendental k P.teeVal`). -/
theorem matchingToArcDiskTrace_quasiIso {m : ℕ} (r : Matching m) :
    (matchingToArcDiskTrace hT r).QuasiIso :=
  matchingDiskTraceChangeRef_quasiIso hT r (Classical.choice ⟨r⟩)

/-- Strict chain isomorphism from the diagonal trace of `(Gl2DiskTheory.arc P hT).disk m` to
`normalizedComplex hT r`. -/
def arcDiskTraceToNormalized {m : ℕ} (r : Matching m) :
    GComplex.Hom (Trace.complex (Bimodule.diagonal ((Gl2DiskTheory.arc P hT).disk m)))
      (normalizedComplex hT r) :=
  (strictMatchingTraceComparison hT r).comp
    (matchingDiskTraceChangeRef hT (Classical.choice ⟨r⟩) r)

/-- `arcDiskTraceToNormalized` is a quasi-isomorphism (given `Field k` and
`hT : Transcendental k P.teeVal`). -/
theorem arcDiskTraceToNormalized_quasiIso {m : ℕ} (r : Matching m) :
    (arcDiskTraceToNormalized hT r).QuasiIso :=
  (strictMatchingTraceComparison_quasiIso hT r).comp
    (matchingDiskTraceChangeRef_quasiIso hT (Classical.choice ⟨r⟩) r)

/-- Direct quasi-isomorphism from `Hochschild.Unreduced.complex (foamMatchingDisk P r)` to
`Trace.complex (Bimodule.diagonal ((Gl2DiskTheory.arc P hT).disk m))`. -/
def unreducedFoamToArcDiskTrace {m : ℕ} (r : Matching m) :
    GComplex.Hom (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r))
      (Trace.complex (Bimodule.diagonal ((Gl2DiskTheory.arc P hT).disk m))) :=
  (matchingToArcDiskTrace hT r).comp (unreducedFoamToStrictMatchingTrace hT r)

theorem unreducedFoamToArcDiskTrace_quasiIso {m : ℕ} (r : Matching m) :
    (unreducedFoamToArcDiskTrace hT r).QuasiIso :=
  (matchingToArcDiskTrace_quasiIso hT r).comp
    (unreducedFoamToStrictMatchingTrace_quasiIso hT r)

/-- Quasi-isomorphism between `Hochschild.Unreduced.complex (foamMatchingDisk P r)` and the
diagonal trace of `(Gl2DiskTheory.arc P hT).disk m`, given `Field k` and
`hT : Transcendental k P.teeVal` (paper X, lines 3980–3993, 4442–4467). -/
theorem unreducedFoam_quasiIsomorphic_arcDiskTrace {m : ℕ} (r : Matching m) :
    (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) P r)).QuasiIsomorphic
      (Trace.complex (Bimodule.diagonal ((Gl2DiskTheory.arc P hT).disk m))) :=
  quasiIsomorphic_of_hom_quasiIso (unreducedFoamToArcDiskTrace_quasiIso hT r)

end FieldComparisons

end ExoticS4.Gl2.Annular

/-! ### Section 3: Discharging `weightTwoEquiv`, `weightTwo_bound`, and
`adjoint_of_balanced_tests` -/

namespace ExoticS4.SignedPowerExcision

open CategoryTheory TauCeti DGCat Strict Gl2.Annular

section GeneralDiskTheory

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
  {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations T} {cut : Annular.GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut) {P Q : List Bool} (i : SignedCutIndex P Q)
  (r : Matching i.pairs)

include E hT

/-- Identify the weight-two cohomology of a signed annular cut with the positive arc model,
given an object-bijective quasi-fully-faithful dg functor `matchingDisk hT r → T.disk i.pairs`
(paper X, lines 4442–4464). -/
def weightTwoEquivOfMatchingFunctor (F : DGFunctor (matchingDisk hT r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    (complex hT r).Hdeg 0 2 ≃ₗ[k] (B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2 :=
  E.weightTwoEquiv hT i r (unreducedFoam_quasiIsomorphic_of_matchingFunctor hT r F hobj hff)

/-- Finite-dimensionality and outer-mark upper bound on weight-two annular cohomology from an
object-bijective quasi-fully-faithful dg functor `matchingDisk hT r → T.disk i.pairs`
(paper X, lines 4454–4464). -/
theorem weightTwo_bound_of_matchingFunctor (F : DGFunctor (matchingDisk hT r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    Module.Finite k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ∧
      Module.finrank k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ≤
        halfCount (2 * i.pairs) 2 :=
  E.weightTwo_bound hT i r (unreducedFoam_quasiIsomorphic_of_matchingFunctor hT r F hobj hff)

/-- Identify the weight-two cohomology of a signed annular cut with the positive arc model,
given an object-bijective quasi-fully-faithful dg functor `foamMatchingDisk pig r → T.disk i.pairs`
(paper X, lines 4442–4464). -/
def weightTwoEquivOfFoamFunctor (F : DGFunctor (foamMatchingDisk (k := k) pig r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    (complex hT r).Hdeg 0 2 ≃ₗ[k] (B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2 :=
  E.weightTwoEquiv hT i r (unreducedFoam_quasiIsomorphic_of_foamFunctor hT r F hobj hff)

/-- Finite-dimensionality and outer-mark upper bound on weight-two annular cohomology from an
object-bijective quasi-fully-faithful dg functor `foamMatchingDisk pig r → T.disk i.pairs`
(paper X, lines 4454–4464). -/
theorem weightTwo_bound_of_foamFunctor
    (F : DGFunctor (foamMatchingDisk (k := k) pig r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    Module.Finite k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ∧
      Module.finrank k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ≤
        halfCount (2 * i.pairs) 2 :=
  E.weightTwo_bound hT i r (unreducedFoam_quasiIsomorphic_of_foamFunctor hT r F hobj hff)

omit i r

/-- Adjoint multiplicity isomorphism test from object-bijective quasi-fully-faithful dg functors
`matchingDisk hT (ref e) → T.disk (idx e).pairs` (paper X, lines 4459–4467, 4721–4745). -/
theorem adjoint_of_balanced_tests_of_matchingFunctors
    {Adj M : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)}
    (ι : Adj ⟶ M) [Mono ι]
    (power : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (separates : (ObjectProperty.ofObj power).IsSeparating) (feet : ℕ → List Bool)
    (idx : ∀ e, SignedCutIndex (feet e) []) (arity : ∀ e, (idx e).pairs = e)
    (ref : ∀ e, Matching (idx e).pairs)
    (F : ∀ e, DGFunctor (matchingDisk hT (ref e)) (T.disk (idx e).pairs))
    (hobj : ∀ e, Function.Bijective (F e).obj)
    (hff : ∀ e, (F e).IsQuasiFullyFaithful)
    (homIso : ∀ e, (power e ⟶ M) ≃ₗ[k] (B.Ann.Hom (B.core (feet e)) (B.core [])).Hdeg 0 2)
    (tensorRule : ∀ e, halfCount (2 * e) 2 ≤ Module.finrank k (power e ⟶ Adj)) : IsIso ι :=
  E.adjoint_of_balanced_tests hT ι power separates feet idx arity ref
    (fun e => unreducedFoam_quasiIsomorphic_of_matchingFunctor hT (ref e) (F e) (hobj e) (hff e))
    homIso tensorRule

/-- Adjoint multiplicity isomorphism test from object-bijective quasi-fully-faithful dg functors
`foamMatchingDisk pig (ref e) → T.disk (idx e).pairs` (paper X, lines 4459–4467, 4721–4745). -/
theorem adjoint_of_balanced_tests_of_foamFunctors
    {Adj M : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)}
    (ι : Adj ⟶ M) [Mono ι]
    (power : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (separates : (ObjectProperty.ofObj power).IsSeparating) (feet : ℕ → List Bool)
    (idx : ∀ e, SignedCutIndex (feet e) []) (arity : ∀ e, (idx e).pairs = e)
    (ref : ∀ e, Matching (idx e).pairs)
    (F : ∀ e, DGFunctor (foamMatchingDisk (k := k) pig (ref e)) (T.disk (idx e).pairs))
    (hobj : ∀ e, Function.Bijective (F e).obj)
    (hff : ∀ e, (F e).IsQuasiFullyFaithful)
    (homIso : ∀ e, (power e ⟶ M) ≃ₗ[k] (B.Ann.Hom (B.core (feet e)) (B.core [])).Hdeg 0 2)
    (tensorRule : ∀ e, halfCount (2 * e) 2 ≤ Module.finrank k (power e ⟶ Adj)) : IsIso ι :=
  E.adjoint_of_balanced_tests hT ι power separates feet idx arity ref
    (fun e => unreducedFoam_quasiIsomorphic_of_foamFunctor hT (ref e) (F e) (hobj e) (hff e))
    homIso tensorRule

end GeneralDiskTheory

section ConcreteArcDiskTheory

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
  {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations (Gl2DiskTheory.arc pig hT)}
  {cut : Annular.GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut)

/-- Quasi-isomorphism between `Hochschild.Unreduced.complex (foamMatchingDisk pig r)` and
`i.chains (Gl2DiskTheory.arc pig hT)`, given `Field k` and `hT : Transcendental k pig.teeVal`
(paper X, lines 3980–3993, 4442–4464). -/
theorem arc_unreducedFoam_quasiIsomorphic {P Q : List Bool} (i : SignedCutIndex P Q)
    (r : Matching i.pairs) :
    (Hochschild.Unreduced.complex (foamMatchingDisk (k := k) pig r)).QuasiIsomorphic
      (i.chains (Gl2DiskTheory.arc pig hT)) :=
  unreducedFoam_quasiIsomorphic_arcDiskTrace hT r

include E

/-- Weight-two cohomology equivalence for `Gl2DiskTheory.arc pig hT`, given
`E : SignedPowerExcision op cut` (paper X, lines 4442–4464). -/
def arcWeightTwoEquiv {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs) :
    (complex hT r).Hdeg 0 2 ≃ₗ[k] (B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2 :=
  E.weightTwoEquiv hT i r (arc_unreducedFoam_quasiIsomorphic hT i r)

/-- Weight-two finiteness and outer-mark bound for `Gl2DiskTheory.arc pig hT`, given
`E : SignedPowerExcision op cut` (paper X, lines 4454–4464). -/
theorem arc_weightTwo_bound {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs) :
    Module.Finite k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ∧
      Module.finrank k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 2) ≤
        halfCount (2 * i.pairs) 2 :=
  E.weightTwo_bound hT i r (arc_unreducedFoam_quasiIsomorphic hT i r)

/-- Adjoint multiplicity isomorphism test for `Gl2DiskTheory.arc pig hT`, given
`E : SignedPowerExcision op cut` and separating balanced tests
(paper X, lines 4459–4467, 4721–4745). -/
theorem arc_adjoint_of_balanced_tests
    {Adj M : ComoduleCat.{0, 0, 0} k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k)}
    (ι : Adj ⟶ M) [Mono ι]
    (power : ℕ → ComoduleCat k (ProjectiveGeneralLinear.coordinateHopfAlgebra 2 k))
    (separates : (ObjectProperty.ofObj power).IsSeparating) (feet : ℕ → List Bool)
    (idx : ∀ e, SignedCutIndex (feet e) []) (arity : ∀ e, (idx e).pairs = e)
    (ref : ∀ e, Matching (idx e).pairs)
    (homIso : ∀ e, (power e ⟶ M) ≃ₗ[k] (B.Ann.Hom (B.core (feet e)) (B.core [])).Hdeg 0 2)
    (tensorRule : ∀ e, halfCount (2 * e) 2 ≤ Module.finrank k (power e ⟶ Adj)) : IsIso ι :=
  E.adjoint_of_balanced_tests hT ι power separates feet idx arity ref
    (fun e => arc_unreducedFoam_quasiIsomorphic hT (idx e) (ref e)) homIso tensorRule

end ConcreteArcDiskTheory

/-! ### Section 4A: Proposition 7.2(1) transfer across `SignedPowerExcision` -/

section Prop72SignedPowerExcision

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
  {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations T} {cut : Annular.GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut) {P Q : List Bool} (i : SignedCutIndex P Q)
  (r : Matching i.pairs)

include E hT

/-- `AnnularCutModel` for `B.Ann.Hom (B.core P) (B.core Q)` from an object-bijective
quasi-fully-faithful dg functor `matchingDisk hT r → T.disk i.pairs`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
def annularCutModelOfMatchingFunctor (F : DGFunctor (matchingDisk hT r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    AnnularCutModel (B.Ann.Hom (B.core P) (B.core Q)) where
  C := normalizedComplex hT r
  quasiIso :=
    ⟨Trace.complex (Bimodule.diagonal (matchingDisk hT r)),
      (E.glue i).comp (Trace.diagonalPushHom F),
      strictMatchingTraceComparison hT r,
      (E.glue_quasiIso i).comp
        (Trace.diagonalPushHom_quasiIso_of_cls_ne_zero F hobj hff
          (matchingDisk_id_cls_ne_zero hT r)),
      strictMatchingTraceComparison_quasiIso hT r⟩
  deg_h _ _ := normalizedComplex_degree_h hT r
  deg_delta _ _ := normalizedComplex_degree_delta hT r

theorem hom_cohHLE_of_matchingFunctor (F : DGFunctor (matchingDisk hT r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    (B.Ann.Hom (B.core P) (B.core Q)).CohHLE 0 :=
  (E.annularCutModelOfMatchingFunctor hT i r F hobj hff).cohHLE

theorem hom_cohGE_of_matchingFunctor (F : DGFunctor (matchingDisk hT r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    (B.Ann.Hom (B.core P) (B.core Q)).CohGE 0 :=
  (E.annularCutModelOfMatchingFunctor hT i r F hobj hff).cohGE

/-- Concentration on `δ = 0` for signed annular Homs under `SignedPowerExcision`
(paper X, Proposition 7.2(1), lines 3980–4012). -/
theorem hom_Hdeg_eq_bot_of_matchingFunctor (F : DGFunctor (matchingDisk hT r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (B.Ann.Hom (B.core P) (B.core Q)).Hdeg h q = ⊥ :=
  (E.annularCutModelOfMatchingFunctor hT i r F hobj hff).Hdeg_eq_bot
    (Gl2.BrundanStroppel.normalizedComplex_brundanStroppelBound hT r) hq hh

/-- Exact Catalan rank in bidegree `(0, 0)` for signed annular Homs under `SignedPowerExcision`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
theorem hom_finrank_Hdeg_zero_of_matchingFunctor
    (F : DGFunctor (matchingDisk hT r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    Module.finrank k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 0) = catalan i.pairs :=
  (E.annularCutModelOfMatchingFunctor hT i r F hobj hff).finrank_Hdeg_zero.trans
    (finrank_normalized_degree_zero hT r)

/-- `AnnularCutModel` for `B.Ann.Hom (B.core P) (B.core Q)` from an object-bijective
quasi-fully-faithful dg functor `foamMatchingDisk pig r → T.disk i.pairs`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
def annularCutModelOfFoamFunctor
    (F : DGFunctor (foamMatchingDisk (k := k) pig r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    AnnularCutModel (B.Ann.Hom (B.core P) (B.core Q)) where
  C := normalizedComplex hT r
  quasiIso :=
    ⟨Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) pig r)),
      (E.glue i).comp (Trace.diagonalPushHom F),
      strictFoamTraceComparison hT r,
      (E.glue_quasiIso i).comp
        (Trace.diagonalPushHom_quasiIso_of_cls_ne_zero F hobj hff
          (foamMatchingDisk_id_cls_ne_zero hT r)),
      strictFoamTraceComparison_quasiIso hT r⟩
  deg_h _ _ := normalizedComplex_degree_h hT r
  deg_delta _ _ := normalizedComplex_degree_delta hT r

theorem hom_cohHLE_of_foamFunctor
    (F : DGFunctor (foamMatchingDisk (k := k) pig r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    (B.Ann.Hom (B.core P) (B.core Q)).CohHLE 0 :=
  (E.annularCutModelOfFoamFunctor hT i r F hobj hff).cohHLE

theorem hom_cohGE_of_foamFunctor
    (F : DGFunctor (foamMatchingDisk (k := k) pig r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    (B.Ann.Hom (B.core P) (B.core Q)).CohGE 0 :=
  (E.annularCutModelOfFoamFunctor hT i r F hobj hff).cohGE

theorem hom_Hdeg_eq_bot_of_foamFunctor
    (F : DGFunctor (foamMatchingDisk (k := k) pig r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (B.Ann.Hom (B.core P) (B.core Q)).Hdeg h q = ⊥ :=
  (E.annularCutModelOfFoamFunctor hT i r F hobj hff).Hdeg_eq_bot
    (Gl2.BrundanStroppel.normalizedComplex_brundanStroppelBound hT r) hq hh

theorem hom_finrank_Hdeg_zero_of_foamFunctor
    (F : DGFunctor (foamMatchingDisk (k := k) pig r) (T.disk i.pairs))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    Module.finrank k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 0) = catalan i.pairs :=
  (E.annularCutModelOfFoamFunctor hT i r F hobj hff).finrank_Hdeg_zero.trans
    (finrank_normalized_degree_zero hT r)

end Prop72SignedPowerExcision

/-- Signed cut index for the `n`-th positive core power `x^{+, …, +}`. -/
def positivePowerCut (n : ℕ) :
    SignedCutIndex (List.replicate n true) (List.replicate n true) where
  pairs := n
  length_eq := by simp [two_mul]
  winding_eq := rfl

section Prop72ArcSignedPowerExcision

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
  {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations (Gl2DiskTheory.arc pig hT)}
  {cut : Annular.GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut)

include E

/-- `AnnularCutModel` for `B.Ann.Hom (B.core P) (B.core Q)` over `Gl2DiskTheory.arc pig hT`,
given `E : SignedPowerExcision op cut` (paper X, Proposition 7.2(1), lines 3980–3993). -/
def arcAnnularCutModel {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs) :
    AnnularCutModel (B.Ann.Hom (B.core P) (B.core Q)) where
  C := normalizedComplex hT r
  quasiIso :=
    ⟨i.chains (Gl2DiskTheory.arc pig hT),
      E.glue i,
      arcDiskTraceToNormalized hT r,
      E.glue_quasiIso i,
      arcDiskTraceToNormalized_quasiIso hT r⟩
  deg_h _ _ := normalizedComplex_degree_h hT r
  deg_delta _ _ := normalizedComplex_degree_delta hT r

theorem arc_hom_cohHLE {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs) :
    (B.Ann.Hom (B.core P) (B.core Q)).CohHLE 0 :=
  (E.arcAnnularCutModel hT i r).cohHLE

theorem arc_hom_cohGE {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs) :
    (B.Ann.Hom (B.core P) (B.core Q)).CohGE 0 :=
  (E.arcAnnularCutModel hT i r).cohGE

/-- Concentration on `δ = 0` for `B.Ann.Hom (B.core P) (B.core Q)` over `Gl2DiskTheory.arc pig hT`,
given `E : SignedPowerExcision op cut` (paper X, Proposition 7.2(1), lines 3980–4012). -/
theorem arc_hom_Hdeg_eq_bot {P Q : List Bool} (i : SignedCutIndex P Q) (r : Matching i.pairs)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (B.Ann.Hom (B.core P) (B.core Q)).Hdeg h q = ⊥ :=
  (E.arcAnnularCutModel hT i r).Hdeg_eq_bot
    (Gl2.BrundanStroppel.normalizedComplex_brundanStroppelBound hT r) hq hh

/-- Catalan rank in bidegree `(0, 0)` for `B.Ann.Hom (B.core P) (B.core Q)` over
`Gl2DiskTheory.arc pig hT`, given `E : SignedPowerExcision op cut`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
theorem arc_hom_finrank_Hdeg_zero {P Q : List Bool} (i : SignedCutIndex P Q)
    (r : Matching i.pairs) :
    Module.finrank k ((B.Ann.Hom (B.core P) (B.core Q)).Hdeg 0 0) = catalan i.pairs :=
  (E.arcAnnularCutModel hT i r).finrank_Hdeg_zero.trans (finrank_normalized_degree_zero hT r)

/-- `end_rank` Catalan identity for the `n`-th positive core power over `Gl2DiskTheory.arc pig hT`,
given `E : SignedPowerExcision op cut` (paper X, Proposition 7.2(1), lines 3980–3993). -/
theorem arc_end_rank (n : ℕ) (r : Matching n) :
    Module.finrank k
        ((B.Ann.Hom (B.core (List.replicate n true))
          (B.core (List.replicate n true))).Hdeg 0 0) =
      catalan n :=
  E.arc_hom_finrank_Hdeg_zero hT (positivePowerCut n) r

end Prop72ArcSignedPowerExcision

end ExoticS4.SignedPowerExcision

/-! ### Section 4B: Proposition 7.2(1) transfer across `AnnularComparison` -/

namespace ExoticS4.AnnularComparison

open DGCat Strict Gl2.Annular

section Prop72AnnularComparison

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
  {T : Gl2DiskTheory k} {A : AnnularTheory k} (C : AnnularComparison T A)
  (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
  (hw : coreWinding P = coreWinding Q) (r : Matching m)

include C hT hm hw

/-- `AnnularCutModel` for `A.Ann.Hom (A.core P) (A.core Q)` under `AnnularComparison T A`,
from an object-bijective quasi-fully-faithful dg functor `matchingDisk hT r → T.disk m`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
def annularCutModelOfMatchingFunctor (F : DGFunctor (matchingDisk hT r) (T.disk m))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    AnnularCutModel (A.Ann.Hom (A.core P) (A.core Q)) where
  C := normalizedComplex hT r
  quasiIso :=
    ⟨Trace.complex (Bimodule.diagonal (matchingDisk hT r)),
      (C.glue P Q m hm hw).comp (Trace.diagonalPushHom F),
      strictMatchingTraceComparison hT r,
      (C.glue_quasiIso P Q m hm hw).comp
        (Trace.diagonalPushHom_quasiIso_of_cls_ne_zero F hobj hff
          (matchingDisk_id_cls_ne_zero hT r)),
      strictMatchingTraceComparison_quasiIso hT r⟩
  deg_h _ _ := normalizedComplex_degree_h hT r
  deg_delta _ _ := normalizedComplex_degree_delta hT r

theorem hom_cohHLE_of_matchingFunctor (F : DGFunctor (matchingDisk hT r) (T.disk m))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    (A.Ann.Hom (A.core P) (A.core Q)).CohHLE 0 :=
  (C.annularCutModelOfMatchingFunctor hT P Q m hm hw r F hobj hff).cohHLE

theorem hom_cohGE_of_matchingFunctor (F : DGFunctor (matchingDisk hT r) (T.disk m))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    (A.Ann.Hom (A.core P) (A.core Q)).CohGE 0 :=
  (C.annularCutModelOfMatchingFunctor hT P Q m hm hw r F hobj hff).cohGE

theorem hom_Hdeg_eq_bot_of_matchingFunctor (F : DGFunctor (matchingDisk hT r) (T.disk m))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (A.Ann.Hom (A.core P) (A.core Q)).Hdeg h q = ⊥ :=
  (C.annularCutModelOfMatchingFunctor hT P Q m hm hw r F hobj hff).Hdeg_eq_bot
    (Gl2.BrundanStroppel.normalizedComplex_brundanStroppelBound hT r) hq hh

theorem hom_finrank_Hdeg_zero_of_matchingFunctor (F : DGFunctor (matchingDisk hT r) (T.disk m))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    Module.finrank k ((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 0) = catalan m :=
  (C.annularCutModelOfMatchingFunctor hT P Q m hm hw r F hobj hff).finrank_Hdeg_zero.trans
    (finrank_normalized_degree_zero hT r)

/-- `AnnularCutModel` for `A.Ann.Hom (A.core P) (A.core Q)` under `AnnularComparison T A`,
from an object-bijective quasi-fully-faithful dg functor `foamMatchingDisk pig r → T.disk m`
(paper X, Proposition 7.2(1), lines 3980–3993). -/
def annularCutModelOfFoamFunctor
    (F : DGFunctor (foamMatchingDisk (k := k) pig r) (T.disk m))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    AnnularCutModel (A.Ann.Hom (A.core P) (A.core Q)) where
  C := normalizedComplex hT r
  quasiIso :=
    ⟨Trace.complex (Bimodule.diagonal (foamMatchingDisk (k := k) pig r)),
      (C.glue P Q m hm hw).comp (Trace.diagonalPushHom F),
      strictFoamTraceComparison hT r,
      (C.glue_quasiIso P Q m hm hw).comp
        (Trace.diagonalPushHom_quasiIso_of_cls_ne_zero F hobj hff
          (foamMatchingDisk_id_cls_ne_zero hT r)),
      strictFoamTraceComparison_quasiIso hT r⟩
  deg_h _ _ := normalizedComplex_degree_h hT r
  deg_delta _ _ := normalizedComplex_degree_delta hT r

theorem hom_cohHLE_of_foamFunctor
    (F : DGFunctor (foamMatchingDisk (k := k) pig r) (T.disk m))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    (A.Ann.Hom (A.core P) (A.core Q)).CohHLE 0 :=
  (C.annularCutModelOfFoamFunctor hT P Q m hm hw r F hobj hff).cohHLE

theorem hom_cohGE_of_foamFunctor
    (F : DGFunctor (foamMatchingDisk (k := k) pig r) (T.disk m))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    (A.Ann.Hom (A.core P) (A.core Q)).CohGE 0 :=
  (C.annularCutModelOfFoamFunctor hT P Q m hm hw r F hobj hff).cohGE

theorem hom_Hdeg_eq_bot_of_foamFunctor
    (F : DGFunctor (foamMatchingDisk (k := k) pig r) (T.disk m))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (A.Ann.Hom (A.core P) (A.core Q)).Hdeg h q = ⊥ :=
  (C.annularCutModelOfFoamFunctor hT P Q m hm hw r F hobj hff).Hdeg_eq_bot
    (Gl2.BrundanStroppel.normalizedComplex_brundanStroppelBound hT r) hq hh

theorem hom_finrank_Hdeg_zero_of_foamFunctor
    (F : DGFunctor (foamMatchingDisk (k := k) pig r) (T.disk m))
    (hobj : Function.Bijective F.obj) (hff : F.IsQuasiFullyFaithful) :
    Module.finrank k ((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 0) = catalan m :=
  (C.annularCutModelOfFoamFunctor hT P Q m hm hw r F hobj hff).finrank_Hdeg_zero.trans
    (finrank_normalized_degree_zero hT r)

end Prop72AnnularComparison

section Prop72ArcAnnularComparison

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
  {A : AnnularTheory k} (C : AnnularComparison (Gl2DiskTheory.arc pig hT) A)

include C

/-- `AnnularCutModel` for `A.Ann.Hom (A.core P) (A.core Q)` given
`C : AnnularComparison (Gl2DiskTheory.arc pig hT) A` (paper X, Proposition 7.2(1),
lines 3980–3993). -/
def arcAnnularCutModel (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) (r : Matching m) :
    AnnularCutModel (A.Ann.Hom (A.core P) (A.core Q)) where
  C := normalizedComplex hT r
  quasiIso :=
    ⟨Trace.complex (Bimodule.diagonal ((Gl2DiskTheory.arc pig hT).disk m)),
      C.glue P Q m hm hw,
      arcDiskTraceToNormalized hT r,
      C.glue_quasiIso P Q m hm hw,
      arcDiskTraceToNormalized_quasiIso hT r⟩
  deg_h _ _ := normalizedComplex_degree_h hT r
  deg_delta _ _ := normalizedComplex_degree_delta hT r

theorem arc_hom_cohHLE (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) (r : Matching m) :
    (A.Ann.Hom (A.core P) (A.core Q)).CohHLE 0 :=
  (C.arcAnnularCutModel hT P Q m hm hw r).cohHLE

theorem arc_hom_cohGE (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) (r : Matching m) :
    (A.Ann.Hom (A.core P) (A.core Q)).CohGE 0 :=
  (C.arcAnnularCutModel hT P Q m hm hw r).cohGE

/-- Concentration on `δ = 0` for `A.Ann.Hom (A.core P) (A.core Q)` given
`C : AnnularComparison (Gl2DiskTheory.arc pig hT) A` (paper X, Proposition 7.2(1),
lines 3980–4012). -/
theorem arc_hom_Hdeg_eq_bot (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) (r : Matching m) {h q : ℤ} (hq : h + q = 0)
    (hh : h ≠ 0) :
    (A.Ann.Hom (A.core P) (A.core Q)).Hdeg h q = ⊥ :=
  (C.arcAnnularCutModel hT P Q m hm hw r).Hdeg_eq_bot
    (Gl2.BrundanStroppel.normalizedComplex_brundanStroppelBound hT r) hq hh

/-- Catalan rank in bidegree `(0, 0)` for `A.Ann.Hom (A.core P) (A.core Q)` given
`C : AnnularComparison (Gl2DiskTheory.arc pig hT) A` (paper X, Proposition 7.2(1),
lines 3980–3993). -/
theorem arc_hom_finrank_Hdeg_zero (P Q : List Bool) (m : ℕ) (hm : P.length + Q.length = 2 * m)
    (hw : coreWinding P = coreWinding Q) (r : Matching m) :
    Module.finrank k ((A.Ann.Hom (A.core P) (A.core Q)).Hdeg 0 0) = catalan m :=
  (C.arcAnnularCutModel hT P Q m hm hw r).finrank_Hdeg_zero.trans
    (finrank_normalized_degree_zero hT r)

/-- `end_rank` Catalan identity for the `n`-th positive core power given
`C : AnnularComparison (Gl2DiskTheory.arc pig hT) A` (paper X, Proposition 7.2(1),
lines 3980–3993). -/
theorem arc_end_rank (n : ℕ) (r : Matching n) :
    Module.finrank k
        ((A.Ann.Hom (A.core (List.replicate n true))
          (A.core (List.replicate n true))).Hdeg 0 0) =
      catalan n :=
  C.arc_hom_finrank_Hdeg_zero hT (List.replicate n true) (List.replicate n true) n
    (by simp [two_mul]) rfl r

end Prop72ArcAnnularComparison

end ExoticS4.AnnularComparison

/-! ### Section 5: Binary and multi-track external-product transfer across
`SignedPowerExcision` -/

namespace ExoticS4.SignedPowerExcision

open CategoryTheory DGCat Strict TensorProduct Gl2.Annular

section ExternalProductHelpers

variable {k : Type} [Field k]

private def eqHom {A B : GComplex k} (h : A = B) : GComplex.Hom A B :=
  h ▸ GComplex.Hom.id A

private theorem eqHom_quasiIso {A B : GComplex k} (h : A = B) : (eqHom h).QuasiIso := by
  subst h
  exact (GComplex.DeformationRetract.id A).project_quasiIso

private theorem tensorMap_quasiIso_field {A A' B B' : GComplex k} {f : GComplex.Hom A A'}
    {g : GComplex.Hom B B'} (hf : f.QuasiIso) (hg : g.QuasiIso) : (f.tensorMap g).QuasiIso := by
  apply (Function.Bijective.of_comp_iff _ (GComplex.kunnethMap_bijective A B)).mp
  change Function.Bijective ((f.tensorMap g).mapH ∘ₗ GComplex.kunnethMap A B)
  rw [GComplex.kunnethMap_natural]
  exact (GComplex.kunnethMap_bijective A' B').comp (TensorProduct.map_bijective hf hg)

/-- Functoriality of `PlanarHom.trackTensor` on a list of chain maps. -/
private def trackTensorMap {α : Type} (A B : α → GComplex k) :
    (xs : List α) → (∀ x ∈ xs, GComplex.Hom (A x) (B x)) →
      GComplex.Hom (PlanarHom.trackTensor k (xs.map A)) (PlanarHom.trackTensor k (xs.map B))
  | [], _ => GComplex.Hom.id (GComplex.unit k)
  | x :: xs, φ =>
      (φ x (List.mem_cons_self ..)).tensorMap
        (trackTensorMap A B xs fun y hy => φ y (List.mem_cons_of_mem x hy))

private theorem trackTensorMap_quasiIso {α : Type} (A B : α → GComplex k) :
    ∀ (xs : List α) (φ : ∀ x ∈ xs, GComplex.Hom (A x) (B x)),
      (∀ x (hx : x ∈ xs), (φ x hx).QuasiIso) → (trackTensorMap A B xs φ).QuasiIso
  | [], _, _ => (GComplex.DeformationRetract.id (GComplex.unit k)).project_quasiIso
  | x :: xs, φ, hφ =>
      tensorMap_quasiIso_field (hφ x (List.mem_cons_self ..))
        (trackTensorMap_quasiIso A B xs (fun y hy => φ y (List.mem_cons_of_mem x hy))
          fun y hy => hφ y (List.mem_cons_of_mem x hy))

end ExternalProductHelpers

section BinaryTransfer

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
  {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations T} {cut : Annular.GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut)
  {P₁ Q₁ P₂ Q₂ : List Bool} (i₁ : SignedCutIndex P₁ Q₁) (i₂ : SignedCutIndex P₂ Q₂)
  (r₁ : Matching i₁.pairs) (r₂ : Matching i₂.pairs)

private theorem normalizedPair_deg_h_local :
    ∀ h q : ℤ, 0 < h →
      ((normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)).deg h q = ⊥ :=
  GComplex.tensor_deg_h
    (fun _ _ hh => normalizedComplex_degree_h hT r₁ hh)
    (fun _ _ hh => normalizedComplex_degree_h hT r₂ hh)

private theorem normalizedPair_deg_delta_local :
    ∀ h q : ℤ, h + q < 0 →
      ((normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)).deg h q = ⊥ :=
  GComplex.tensor_deg_delta
    (fun _ _ hq => normalizedComplex_degree_delta hT r₁ hq)
    (fun _ _ hq => normalizedComplex_degree_delta hT r₂ hq)

private theorem normalizedPair_bs_local :
    ((normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)).BrundanStroppelBound :=
  GComplex.BrundanStroppelBound.tensor
    (Gl2.BrundanStroppel.normalizedComplex_brundanStroppelBound hT r₁)
    (Gl2.BrundanStroppel.normalizedComplex_brundanStroppelBound hT r₂)
    (fun _ _ hq => normalizedComplex_degree_delta hT r₁ hq)
    (fun _ _ hq => normalizedComplex_degree_delta hT r₂ hq)

private theorem normalizedPair_finrank_deg_zero_local :
    Module.finrank k (((normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)).deg 0 0) =
      catalan i₁.pairs * catalan i₂.pairs := by
  rw [GComplex.finrank_tensor_deg_zero
      (fun _ _ hh => normalizedComplex_degree_h hT r₁ hh)
      (fun _ _ hq => normalizedComplex_degree_delta hT r₁ hq)
      (fun _ _ hh => normalizedComplex_degree_h hT r₂ hh)
      (fun _ _ hq => normalizedComplex_degree_delta hT r₂ hq),
    finrank_normalized_degree_zero hT r₁, finrank_normalized_degree_zero hT r₂]

include E

/-- Binary Alexander–Whitney glued chain map from the external-product strict diagonal trace of
two signed disk cuts to the tensor product of their annular Hom complexes
(paper X, lines 4115–4130). -/
def gluePairExternalTrace :
    GComplex.Hom
      (Trace.complex ((Bimodule.diagonal (T.disk i₁.pairs)).boxtimes
        (Bimodule.diagonal (T.disk i₂.pairs))))
      ((B.Ann.Hom (B.core P₁) (B.core Q₁)).tensor (B.Ann.Hom (B.core P₂) (B.core Q₂))) :=
  ((E.glue i₁).tensorMap (E.glue i₂)).comp
    (Trace.alexanderWhitney (Bimodule.diagonal (T.disk i₁.pairs))
      (Bimodule.diagonal (T.disk i₂.pairs)))

/-- `gluePairExternalTrace` is a quasi-isomorphism over any field `k`. -/
theorem gluePairExternalTrace_quasiIso :
    (E.gluePairExternalTrace i₁ i₂).QuasiIso :=
  (tensorMap_quasiIso_field (E.glue_quasiIso i₁) (E.glue_quasiIso i₂)).comp
    (Trace.ezDeformationRetract (Bimodule.diagonal (T.disk i₁.pairs))
      (Bimodule.diagonal (T.disk i₂.pairs))).project_quasiIso

include hT

/-- Binary `AnnularCutModel` for
`(B.Ann.Hom (B.core P₁) (B.core Q₁)).tensor (B.Ann.Hom (B.core P₂) (B.core Q₂))`
from object-bijective quasi-fully-faithful dg functors on each factor
(paper X, Proposition 7.2(1), lines 4115–4130). -/
def pairCutModelOfMatchingFunctors
    (F₁ : DGFunctor (matchingDisk hT r₁) (T.disk i₁.pairs))
    (hobj₁ : Function.Bijective F₁.obj) (hff₁ : F₁.IsQuasiFullyFaithful)
    (F₂ : DGFunctor (matchingDisk hT r₂) (T.disk i₂.pairs))
    (hobj₂ : Function.Bijective F₂.obj) (hff₂ : F₂.IsQuasiFullyFaithful) :
    AnnularCutModel
      ((B.Ann.Hom (B.core P₁) (B.core Q₁)).tensor (B.Ann.Hom (B.core P₂) (B.core Q₂))) where
  C := (normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)
  quasiIso :=
    ⟨(Trace.complex (Bimodule.diagonal (matchingDisk hT r₁))).tensor
        (Trace.complex (Bimodule.diagonal (matchingDisk hT r₂))),
      ((E.glue i₁).comp (Trace.diagonalPushHom F₁)).tensorMap
        ((E.glue i₂).comp (Trace.diagonalPushHom F₂)),
      (strictMatchingTraceComparison hT r₁).tensorMap (strictMatchingTraceComparison hT r₂),
      tensorMap_quasiIso_field
        ((E.glue_quasiIso i₁).comp
          (Trace.diagonalPushHom_quasiIso_of_cls_ne_zero F₁ hobj₁ hff₁
            (matchingDisk_id_cls_ne_zero hT r₁)))
        ((E.glue_quasiIso i₂).comp
          (Trace.diagonalPushHom_quasiIso_of_cls_ne_zero F₂ hobj₂ hff₂
            (matchingDisk_id_cls_ne_zero hT r₂))),
      tensorMap_quasiIso_field
        (strictMatchingTraceComparison_quasiIso hT r₁)
        (strictMatchingTraceComparison_quasiIso hT r₂)⟩
  deg_h := normalizedPair_deg_h_local hT i₁ i₂ r₁ r₂
  deg_delta := normalizedPair_deg_delta_local hT i₁ i₂ r₁ r₂

theorem pair_cohHLE_of_matchingFunctors
    (F₁ : DGFunctor (matchingDisk hT r₁) (T.disk i₁.pairs))
    (hobj₁ : Function.Bijective F₁.obj) (hff₁ : F₁.IsQuasiFullyFaithful)
    (F₂ : DGFunctor (matchingDisk hT r₂) (T.disk i₂.pairs))
    (hobj₂ : Function.Bijective F₂.obj) (hff₂ : F₂.IsQuasiFullyFaithful) :
    ((B.Ann.Hom (B.core P₁) (B.core Q₁)).tensor (B.Ann.Hom (B.core P₂) (B.core Q₂))).CohHLE 0 :=
  (E.pairCutModelOfMatchingFunctors hT i₁ i₂ r₁ r₂ F₁ hobj₁ hff₁ F₂ hobj₂ hff₂).cohHLE

theorem pair_cohGE_of_matchingFunctors
    (F₁ : DGFunctor (matchingDisk hT r₁) (T.disk i₁.pairs))
    (hobj₁ : Function.Bijective F₁.obj) (hff₁ : F₁.IsQuasiFullyFaithful)
    (F₂ : DGFunctor (matchingDisk hT r₂) (T.disk i₂.pairs))
    (hobj₂ : Function.Bijective F₂.obj) (hff₂ : F₂.IsQuasiFullyFaithful) :
    ((B.Ann.Hom (B.core P₁) (B.core Q₁)).tensor (B.Ann.Hom (B.core P₂) (B.core Q₂))).CohGE 0 :=
  (E.pairCutModelOfMatchingFunctors hT i₁ i₂ r₁ r₂ F₁ hobj₁ hff₁ F₂ hobj₂ hff₂).cohGE

theorem pair_Hdeg_eq_bot_of_matchingFunctors
    (F₁ : DGFunctor (matchingDisk hT r₁) (T.disk i₁.pairs))
    (hobj₁ : Function.Bijective F₁.obj) (hff₁ : F₁.IsQuasiFullyFaithful)
    (F₂ : DGFunctor (matchingDisk hT r₂) (T.disk i₂.pairs))
    (hobj₂ : Function.Bijective F₂.obj) (hff₂ : F₂.IsQuasiFullyFaithful)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    ((B.Ann.Hom (B.core P₁) (B.core Q₁)).tensor (B.Ann.Hom (B.core P₂) (B.core Q₂))).Hdeg h q =
      ⊥ :=
  (E.pairCutModelOfMatchingFunctors hT i₁ i₂ r₁ r₂ F₁ hobj₁ hff₁ F₂ hobj₂ hff₂).Hdeg_eq_bot
    (normalizedPair_bs_local hT i₁ i₂ r₁ r₂) hq hh

theorem pair_finrank_Hdeg_zero_of_matchingFunctors
    (F₁ : DGFunctor (matchingDisk hT r₁) (T.disk i₁.pairs))
    (hobj₁ : Function.Bijective F₁.obj) (hff₁ : F₁.IsQuasiFullyFaithful)
    (F₂ : DGFunctor (matchingDisk hT r₂) (T.disk i₂.pairs))
    (hobj₂ : Function.Bijective F₂.obj) (hff₂ : F₂.IsQuasiFullyFaithful) :
    Module.finrank k
        (((B.Ann.Hom (B.core P₁) (B.core Q₁)).tensor
          (B.Ann.Hom (B.core P₂) (B.core Q₂))).Hdeg 0 0) =
      catalan i₁.pairs * catalan i₂.pairs :=
  (E.pairCutModelOfMatchingFunctors hT i₁ i₂ r₁ r₂ F₁ hobj₁ hff₁ F₂ hobj₂ hff₂).finrank_Hdeg_zero
    |>.trans (normalizedPair_finrank_deg_zero_local hT i₁ i₂ r₁ r₂)

end BinaryTransfer

section ArcBinaryTransfer

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
  {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations (Gl2DiskTheory.arc pig hT)}
  {cut : Annular.GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut)
  {P₁ Q₁ P₂ Q₂ : List Bool} (i₁ : SignedCutIndex P₁ Q₁) (i₂ : SignedCutIndex P₂ Q₂)
  (r₁ : Matching i₁.pairs) (r₂ : Matching i₂.pairs)

include E i₁ i₂ r₁ r₂

/-- Binary `AnnularCutModel` for the tensor product of two signed annular Hom complexes over
`Gl2DiskTheory.arc pig hT`, given `E : SignedPowerExcision op cut`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
def arcPairCutModel :
    AnnularCutModel
      ((B.Ann.Hom (B.core P₁) (B.core Q₁)).tensor (B.Ann.Hom (B.core P₂) (B.core Q₂))) where
  C := (normalizedComplex hT r₁).tensor (normalizedComplex hT r₂)
  quasiIso :=
    ⟨Trace.complex ((Bimodule.diagonal ((Gl2DiskTheory.arc pig hT).disk i₁.pairs)).boxtimes
        (Bimodule.diagonal ((Gl2DiskTheory.arc pig hT).disk i₂.pairs))),
      E.gluePairExternalTrace i₁ i₂,
      ((arcDiskTraceToNormalized hT r₁).tensorMap (arcDiskTraceToNormalized hT r₂)).comp
        (Trace.alexanderWhitney
          (Bimodule.diagonal ((Gl2DiskTheory.arc pig hT).disk i₁.pairs))
          (Bimodule.diagonal ((Gl2DiskTheory.arc pig hT).disk i₂.pairs))),
      E.gluePairExternalTrace_quasiIso i₁ i₂,
      (tensorMap_quasiIso_field
        (arcDiskTraceToNormalized_quasiIso hT r₁)
        (arcDiskTraceToNormalized_quasiIso hT r₂)).comp
        (Trace.ezDeformationRetract
          (Bimodule.diagonal ((Gl2DiskTheory.arc pig hT).disk i₁.pairs))
          (Bimodule.diagonal ((Gl2DiskTheory.arc pig hT).disk i₂.pairs))).project_quasiIso⟩
  deg_h := normalizedPair_deg_h_local hT i₁ i₂ r₁ r₂
  deg_delta := normalizedPair_deg_delta_local hT i₁ i₂ r₁ r₂

theorem arc_pair_cohHLE :
    ((B.Ann.Hom (B.core P₁) (B.core Q₁)).tensor (B.Ann.Hom (B.core P₂) (B.core Q₂))).CohHLE 0 :=
  (E.arcPairCutModel hT i₁ i₂ r₁ r₂).cohHLE

theorem arc_pair_cohGE :
    ((B.Ann.Hom (B.core P₁) (B.core Q₁)).tensor (B.Ann.Hom (B.core P₂) (B.core Q₂))).CohGE 0 :=
  (E.arcPairCutModel hT i₁ i₂ r₁ r₂).cohGE

theorem arc_pair_Hdeg_eq_bot {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    ((B.Ann.Hom (B.core P₁) (B.core Q₁)).tensor (B.Ann.Hom (B.core P₂) (B.core Q₂))).Hdeg h q =
      ⊥ :=
  (E.arcPairCutModel hT i₁ i₂ r₁ r₂).Hdeg_eq_bot (normalizedPair_bs_local hT i₁ i₂ r₁ r₂) hq hh

theorem arc_pair_finrank_Hdeg_zero :
    Module.finrank k
        (((B.Ann.Hom (B.core P₁) (B.core Q₁)).tensor
          (B.Ann.Hom (B.core P₂) (B.core Q₂))).Hdeg 0 0) =
      catalan i₁.pairs * catalan i₂.pairs :=
  (E.arcPairCutModel hT i₁ i₂ r₁ r₂).finrank_Hdeg_zero.trans
    (normalizedPair_finrank_deg_zero_local hT i₁ i₂ r₁ r₂)

end ArcBinaryTransfer

/-! ### Multi-track `PlanarHom.trackTensor` transfer across `SignedPowerExcision` -/

/-- A single track in a multi-track signed annular cut: source and target core sign lists,
their compatible `SignedCutIndex`, and a reference crossingless matching. -/
structure SignedCutTrack where
  /-- Source core sign list. -/
  source : List Bool
  /-- Target core sign list. -/
  target : List Bool
  /-- Compatible signed meridional cut index. -/
  index : SignedCutIndex source target
  /-- Reference noncrossing matching of `2 * index.pairs` points. -/
  ref : Matching index.pairs

/-- The list of annular Hom complexes associated to a list of signed cut tracks. -/
abbrev signedHomTracks {k : Type} [Field k] (B : AnnularCoreGeometry k)
    (tracks : List SignedCutTrack) : List (GComplex k) :=
  tracks.map fun t => B.Ann.Hom (B.core t.source) (B.core t.target)

/-- The list of matching arities and reference matchings underlying a list of signed cut tracks. -/
abbrev signedMatchingTracks (tracks : List SignedCutTrack) : List (Σ m : ℕ, Matching m) :=
  tracks.map fun t => ⟨t.index.pairs, t.ref⟩

/-- The list of strict diagonal disk trace complexes associated to a list of signed cut tracks. -/
abbrev signedChainTracks {k : Type} [Field k] (T : Gl2DiskTheory k)
    (tracks : List SignedCutTrack) : List (GComplex k) :=
  tracks.map fun t => t.index.chains T

/-- The list of bundled diagonal disk endobimodules associated to a list of signed cut tracks. -/
abbrev signedEndoBimodules {k : Type} [Field k] (T : Gl2DiskTheory k)
    (tracks : List SignedCutTrack) : List (Trace.EndoBimodule k) :=
  tracks.map fun t => ⟨T.disk t.index.pairs, Bimodule.diagonal (T.disk t.index.pairs)⟩

section MultiTrackTransfer

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
  {T : Gl2DiskTheory k} {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations T} {cut : Annular.GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut)

private theorem matchingTracks_deg_h (tracks : List SignedCutTrack) :
    ∀ h q : ℤ, 0 < h →
      (PlanarHom.trackTensor k
        (PlanarHom.matchingTrackComplexes (k := k) hT (signedMatchingTracks tracks))).deg h q =
        ⊥ :=
  PlanarHom.trackTensor_deg_h fun C hC => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact fun _ _ hh => normalizedComplex_degree_h hT t.2 hh

private theorem matchingTracks_deg_delta (tracks : List SignedCutTrack) :
    ∀ h q : ℤ, h + q < 0 →
      (PlanarHom.trackTensor k
        (PlanarHom.matchingTrackComplexes (k := k) hT (signedMatchingTracks tracks))).deg h q =
        ⊥ :=
  PlanarHom.trackTensor_deg_delta fun C hC => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.1 hC
    exact fun _ _ hq => normalizedComplex_degree_delta hT t.2 hq

private theorem signedEndoBimodules_traces (tracks : List SignedCutTrack) :
    ((signedEndoBimodules T tracks).map fun P => Trace.complex P.2) =
      signedChainTracks T tracks := by
  simp only [signedEndoBimodules, signedChainTracks, List.map_map]
  rfl

private theorem matchingTrackComplexes_eq_map (tracks : List SignedCutTrack) :
    PlanarHom.matchingTrackComplexes (k := k) hT (signedMatchingTracks tracks) =
      tracks.map fun t => normalizedComplex hT t.ref := by
  simp only [PlanarHom.matchingTrackComplexes, signedMatchingTracks, List.map_map]
  rfl

include E

/-- Multi-track glued chain map from the iterated external-product strict diagonal trace of a list
of signed disk cuts to `PlanarHom.trackTensor k (signedHomTracks B tracks)`
(paper X, lines 4115–4130). -/
def glueTrackTensorExternal (tracks : List SignedCutTrack) :
    GComplex.Hom (Trace.complex (Trace.boxtimesList (signedEndoBimodules T tracks)).2)
      (PlanarHom.trackTensor k (signedHomTracks B tracks)) :=
  let htr : PlanarHom.trackTensor k
      ((signedEndoBimodules T tracks).map fun P => Trace.complex P.2) =
      PlanarHom.trackTensor k (signedChainTracks T tracks) :=
    congrArg (PlanarHom.trackTensor k) (signedEndoBimodules_traces (T := T) tracks)
  let glueAll : GComplex.Hom (PlanarHom.trackTensor k (signedChainTracks T tracks))
      (PlanarHom.trackTensor k (signedHomTracks B tracks)) :=
    trackTensorMap (fun t : SignedCutTrack => t.index.chains T)
      (fun t : SignedCutTrack => B.Ann.Hom (B.core t.source) (B.core t.target)) tracks
      fun t _ => E.glue t.index
  glueAll.comp ((eqHom htr).comp (Trace.alexanderWhitneyList (signedEndoBimodules T tracks)))

/-- `glueTrackTensorExternal` is a quasi-isomorphism over any field `k`. -/
theorem glueTrackTensorExternal_quasiIso (tracks : List SignedCutTrack) :
    (E.glueTrackTensorExternal tracks).QuasiIso := by
  have htr : PlanarHom.trackTensor k
      ((signedEndoBimodules T tracks).map fun P => Trace.complex P.2) =
      PlanarHom.trackTensor k (signedChainTracks T tracks) :=
    congrArg (PlanarHom.trackTensor k) (signedEndoBimodules_traces (T := T) tracks)
  have hglue : (trackTensorMap (fun t : SignedCutTrack => t.index.chains T)
      (fun t : SignedCutTrack => B.Ann.Hom (B.core t.source) (B.core t.target)) tracks
      fun t _ => E.glue t.index).QuasiIso :=
    trackTensorMap_quasiIso _ _ tracks _ fun t _ => E.glue_quasiIso t.index
  exact hglue.comp ((eqHom_quasiIso htr).comp
    (Trace.alexanderWhitneyList_quasiIso (signedEndoBimodules T tracks)))

include hT

/-- Multi-track `AnnularCutModel` for `PlanarHom.trackTensor k (signedHomTracks B tracks)`
from per-track object-bijective quasi-fully-faithful dg functors
(paper X, Proposition 7.2(1), lines 4115–4130). -/
def trackTensorCutModelOfMatchingFunctors (tracks : List SignedCutTrack)
    (F : ∀ t ∈ tracks, DGFunctor (matchingDisk hT t.ref) (T.disk t.index.pairs))
    (hobj : ∀ t (ht : t ∈ tracks), Function.Bijective (F t ht).obj)
    (hff : ∀ t (ht : t ∈ tracks), (F t ht).IsQuasiFullyFaithful) :
    AnnularCutModel (PlanarHom.trackTensor k (signedHomTracks B tracks)) :=
  let src : SignedCutTrack → GComplex k := fun t =>
    Trace.complex (Bimodule.diagonal (matchingDisk hT t.ref))
  let tgt : SignedCutTrack → GComplex k := fun t =>
    B.Ann.Hom (B.core t.source) (B.core t.target)
  let norm : SignedCutTrack → GComplex k := fun t => normalizedComplex hT t.ref
  let hnorm : PlanarHom.trackTensor k (tracks.map norm) =
      PlanarHom.trackTensor k
        (PlanarHom.matchingTrackComplexes (k := k) hT (signedMatchingTracks tracks)) :=
    congrArg (PlanarHom.trackTensor k) (matchingTrackComplexes_eq_map hT tracks).symm
  { C := PlanarHom.trackTensor k
      (PlanarHom.matchingTrackComplexes (k := k) hT (signedMatchingTracks tracks))
    quasiIso :=
      ⟨PlanarHom.trackTensor k (tracks.map src),
        trackTensorMap src tgt tracks
          (fun t ht => (E.glue t.index).comp (Trace.diagonalPushHom (F t ht))),
        (eqHom hnorm).comp
          (trackTensorMap src norm tracks fun t _ => strictMatchingTraceComparison hT t.ref),
        trackTensorMap_quasiIso src tgt tracks _ fun t ht =>
          (E.glue_quasiIso t.index).comp
            (Trace.diagonalPushHom_quasiIso_of_cls_ne_zero (F t ht) (hobj t ht) (hff t ht)
              (matchingDisk_id_cls_ne_zero hT t.ref)),
        (eqHom_quasiIso hnorm).comp
          (trackTensorMap_quasiIso src norm tracks _ fun t _ =>
            strictMatchingTraceComparison_quasiIso hT t.ref)⟩
    deg_h := matchingTracks_deg_h hT tracks
    deg_delta := matchingTracks_deg_delta hT tracks }

theorem trackTensor_cohHLE_of_matchingFunctors (tracks : List SignedCutTrack)
    (F : ∀ t ∈ tracks, DGFunctor (matchingDisk hT t.ref) (T.disk t.index.pairs))
    (hobj : ∀ t (ht : t ∈ tracks), Function.Bijective (F t ht).obj)
    (hff : ∀ t (ht : t ∈ tracks), (F t ht).IsQuasiFullyFaithful) :
    (PlanarHom.trackTensor k (signedHomTracks B tracks)).CohHLE 0 :=
  (E.trackTensorCutModelOfMatchingFunctors hT tracks F hobj hff).cohHLE

theorem trackTensor_cohGE_of_matchingFunctors (tracks : List SignedCutTrack)
    (F : ∀ t ∈ tracks, DGFunctor (matchingDisk hT t.ref) (T.disk t.index.pairs))
    (hobj : ∀ t (ht : t ∈ tracks), Function.Bijective (F t ht).obj)
    (hff : ∀ t (ht : t ∈ tracks), (F t ht).IsQuasiFullyFaithful) :
    (PlanarHom.trackTensor k (signedHomTracks B tracks)).CohGE 0 :=
  (E.trackTensorCutModelOfMatchingFunctors hT tracks F hobj hff).cohGE

theorem trackTensor_Hdeg_eq_bot_of_matchingFunctors (tracks : List SignedCutTrack)
    (F : ∀ t ∈ tracks, DGFunctor (matchingDisk hT t.ref) (T.disk t.index.pairs))
    (hobj : ∀ t (ht : t ∈ tracks), Function.Bijective (F t ht).obj)
    (hff : ∀ t (ht : t ∈ tracks), (F t ht).IsQuasiFullyFaithful)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (PlanarHom.trackTensor k (signedHomTracks B tracks)).Hdeg h q = ⊥ :=
  (E.trackTensorCutModelOfMatchingFunctors hT tracks F hobj hff).Hdeg_eq_bot
    (PlanarHom.matchingTrackComplexes_brundanStroppelBound hT (signedMatchingTracks tracks)) hq hh

theorem trackTensor_finrank_Hdeg_zero_of_matchingFunctors (tracks : List SignedCutTrack)
    (F : ∀ t ∈ tracks, DGFunctor (matchingDisk hT t.ref) (T.disk t.index.pairs))
    (hobj : ∀ t (ht : t ∈ tracks), Function.Bijective (F t ht).obj)
    (hff : ∀ t (ht : t ∈ tracks), (F t ht).IsQuasiFullyFaithful) :
    Module.finrank k ((PlanarHom.trackTensor k (signedHomTracks B tracks)).Hdeg 0 0) =
      (tracks.map fun t => catalan t.index.pairs).prod := by
  have h1 := PlanarHom.quasiIso_matchingTrackComplexes_finrank_Hdeg_zero hT
    (E.trackTensorCutModelOfMatchingFunctors hT tracks F hobj hff).quasiIso
  simpa only [signedMatchingTracks, List.map_map, Function.comp_def] using h1

end MultiTrackTransfer

section ArcMultiTrackTransfer

variable {k R : Type} [Field k] [CommRing R] [Invertible (2 : R)] [Algebra k R]
  {pig : Gl2.Pigments R} (hT : Transcendental k pig.teeVal)
  {B : AnnularCoreGeometry k} {irrep : ℕ × ℤ → ModuleCat k}
  {op : SignedCutOperations (Gl2DiskTheory.arc pig hT)}
  {cut : Annular.GeometricLabelCut B.core B.pure irrep}
  (E : SignedPowerExcision op cut)

include E

/-- Multi-track `AnnularCutModel` for `PlanarHom.trackTensor k (signedHomTracks B tracks)` over
`Gl2DiskTheory.arc pig hT`, given `E : SignedPowerExcision op cut`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
def arcTrackTensorCutModel (tracks : List SignedCutTrack) :
    AnnularCutModel (PlanarHom.trackTensor k (signedHomTracks B tracks)) :=
  let T0 := Gl2DiskTheory.arc pig hT
  let ch : SignedCutTrack → GComplex k := fun t => t.index.chains T0
  let norm : SignedCutTrack → GComplex k := fun t => normalizedComplex hT t.ref
  let htr : PlanarHom.trackTensor k
      ((signedEndoBimodules T0 tracks).map fun P => Trace.complex P.2) =
      PlanarHom.trackTensor k (tracks.map ch) :=
    congrArg (PlanarHom.trackTensor k) (signedEndoBimodules_traces (T := T0) tracks)
  let hnorm : PlanarHom.trackTensor k (tracks.map norm) =
      PlanarHom.trackTensor k
        (PlanarHom.matchingTrackComplexes (k := k) hT (signedMatchingTracks tracks)) :=
    congrArg (PlanarHom.trackTensor k) (matchingTrackComplexes_eq_map hT tracks).symm
  { C := PlanarHom.trackTensor k
      (PlanarHom.matchingTrackComplexes (k := k) hT (signedMatchingTracks tracks))
    quasiIso :=
      ⟨Trace.complex (Trace.boxtimesList (signedEndoBimodules T0 tracks)).2,
        E.glueTrackTensorExternal tracks,
        (eqHom hnorm).comp
          ((trackTensorMap ch norm tracks fun t _ => arcDiskTraceToNormalized hT t.ref).comp
            ((eqHom htr).comp (Trace.alexanderWhitneyList (signedEndoBimodules T0 tracks)))),
        E.glueTrackTensorExternal_quasiIso tracks,
        (eqHom_quasiIso hnorm).comp
          ((trackTensorMap_quasiIso ch norm tracks _ fun t _ =>
              arcDiskTraceToNormalized_quasiIso hT t.ref).comp
            ((eqHom_quasiIso htr).comp
              (Trace.alexanderWhitneyList_quasiIso (signedEndoBimodules T0 tracks))))⟩
    deg_h := matchingTracks_deg_h hT tracks
    deg_delta := matchingTracks_deg_delta hT tracks }

theorem arc_trackTensor_cohHLE (tracks : List SignedCutTrack) :
    (PlanarHom.trackTensor k (signedHomTracks B tracks)).CohHLE 0 :=
  (E.arcTrackTensorCutModel hT tracks).cohHLE

theorem arc_trackTensor_cohGE (tracks : List SignedCutTrack) :
    (PlanarHom.trackTensor k (signedHomTracks B tracks)).CohGE 0 :=
  (E.arcTrackTensorCutModel hT tracks).cohGE

/-- Multi-track concentration on `δ = 0` for `PlanarHom.trackTensor k (signedHomTracks B tracks)`
over `Gl2DiskTheory.arc pig hT`, given `E : SignedPowerExcision op cut`
(paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem arc_trackTensor_Hdeg_eq_bot (tracks : List SignedCutTrack)
    {h q : ℤ} (hq : h + q = 0) (hh : h ≠ 0) :
    (PlanarHom.trackTensor k (signedHomTracks B tracks)).Hdeg h q = ⊥ :=
  (E.arcTrackTensorCutModel hT tracks).Hdeg_eq_bot
    (PlanarHom.matchingTrackComplexes_brundanStroppelBound hT (signedMatchingTracks tracks)) hq hh

/-- Multi-track Catalan-product rank in bidegree `(0, 0)` for
`PlanarHom.trackTensor k (signedHomTracks B tracks)` over `Gl2DiskTheory.arc pig hT`, given
`E : SignedPowerExcision op cut` (paper X, Proposition 7.2(1), lines 4115–4130). -/
theorem arc_trackTensor_finrank_Hdeg_zero (tracks : List SignedCutTrack) :
    Module.finrank k ((PlanarHom.trackTensor k (signedHomTracks B tracks)).Hdeg 0 0) =
      (tracks.map fun t => catalan t.index.pairs).prod := by
  have h1 := PlanarHom.quasiIso_matchingTrackComplexes_finrank_Hdeg_zero hT
    (E.arcTrackTensorCutModel hT tracks).quasiIso
  simpa only [signedMatchingTracks, List.map_map, Function.comp_def] using h1

end ArcMultiTrackTransfer

end ExoticS4.SignedPowerExcision
