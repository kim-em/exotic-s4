/-
Restriction of relative bounds along a strict dg functor (X 8139–8142).
-/
module

public import ExoticS4.Lib.Homological.DGCat.DerivedChangeOfRings
public import ExoticS4.Lib.Homological.DGCat.LeftBarCone
public import ExoticS4.Lib.Homological.Filtration
public import ExoticS4.Lib.Strict.BarRightUnit
public import ExoticS4.Lib.Strict.BimoduleTwist

/-!
# Change of rings for strict restriction

Test restriction by inducing the test module. The strictness cofiber controls
connectivity of induction on each side. For right induction the other
reassociation and the representable augmentation give the tested change-of-rings formula.
-/

@[expose] public section

namespace ExoticS4.DGCat

open Strict TensorProduct

variable {k : Type} [Field k] {C D : DGCat k}

/-- Inducing a connective left module along a strict functor gives a connective
left module (the right-handed version of X 8139–8141). -/
theorem DGFunctor.induceLeft_cohGE_of_strict (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (T : C.LeftModule) (hT : T.CohGE 0) : (F.induceLeft T).CohGE 0 := by
  intro b
  obtain ⟨a, rfl⟩ := hsurj b
  let φ := F.coyonedaMap a
  have hSource : (barTensor (C.coyoneda a) T).CohGE 0 :=
    GComplex.CohGE.of_injective (coyonedaAug T a) (coyonedaAug_quasiIso T a).1 (hT a)
  have hCofiber : (barTensor (RightModule.cone φ) T).CohGE 0 :=
    fun n hn => (hF a).2 T hT n (by omega)
  have hCone := GComplex.CohGE.of_surjective (rightBarCone φ T)
    ((rightBarCone φ T).quasiIso_of_bijective (rightBarCone_bijective φ T)).2 hCofiber
  exact GComplex.cohGE_of_cone (barMapRight φ T) hSource hCone

/-- The right-module analogue of H.7. The tested tensor after restriction is
computed by a connective induced test by change of rings (X 8139–8142). -/
theorem RightModule.HasRelativeBound.restrict_of_strict (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict) {M : D.RightModule}
    {n : ℤ} (hM : M.HasRelativeBound n) : (F.restrictRight M).HasRelativeBound n :=
  fun T hT => (F.derivedChangeOfRings_cohGE_iff M T n).mp
    (hM (F.induceLeft T) (F.induceLeft_cohGE_of_strict hsurj hF T hT))

/-- Derived induction of right modules, using the diagonal of the target with
its covariant action restricted (X 8139–8141). -/
noncomputable def DGFunctor.induceRight (F : DGFunctor C D) (T : C.RightModule) :
    D.RightModule :=
  ((Bimodule.diagonal D).restrictTarget F).tensorRight T

/-- Tensoring the same bimodule with a left target module computes restriction
by the representable augmentation (X 8140–8142). -/
noncomputable def DGFunctor.tensorLeftAug (F : DGFunctor C D) (P : D.LeftModule) :
    (((Bimodule.diagonal D).restrictTarget F).tensorLeft P).Hom (F.restrictLeft P) where
  app a := coyonedaAug P (F.obj a)
  natural a b f x :=
    LinearMap.congr_fun (coyonedaAug_post P (F.obj a) (F.obj b) ((F.map a b).f f)) x

/-- The change-of-rings bound for an induced right test. This is the handedness
used by the lower path of (13.1) (X 8139–8142). -/
theorem DGFunctor.derivedChangeOfRingsRight_cohGE_iff (F : DGFunctor C D)
    (T : C.RightModule) (P : D.LeftModule) (n : ℤ) :
    (barTensor (F.induceRight T) P).CohGE n ↔ (barTensor T (F.restrictLeft P)).CohGE n := by
  let Q := (Bimodule.diagonal D).restrictTarget F
  let reassoc : GComplex.Hom (barTensor (F.induceRight T) P) (barTensor T (Q.tensorLeft P)) :=
    Bimodule.barAssocInv P.asBimodule Q T.asBimodule () ()
  have hReassoc : reassoc.QuasiIso :=
    Bimodule.barAssocInv_quasiIso P.asBimodule Q T.asBimodule () ()
  let aug := barMap T (F.tensorLeftAug P)
  have hAug : aug.QuasiIso :=
    barMap_quasiIso T (F.tensorLeftAug P) fun a => coyonedaAug_quasiIso P (F.obj a)
  exact ⟨fun h => GComplex.CohGE.of_surjective aug hAug.2
    (GComplex.CohGE.of_surjective reassoc hReassoc.2 h),
    fun h => GComplex.CohGE.of_injective reassoc hReassoc.1
      (GComplex.CohGE.of_injective aug hAug.1 h)⟩

/-- Induction along a strict functor preserves connectivity of right tests
for the lower path of (13.1) (X 8139–8141). -/
theorem DGFunctor.induceRight_cohGE_of_strict (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (T : C.RightModule) (hT : T.CohGE 0) : (F.induceRight T).CohGE 0 := by
  intro b
  obtain ⟨a, rfl⟩ := hsurj b
  let φ := F.yonedaMap a
  have hSource : (barTensor T (C.yoneda a)).CohGE 0 := yoneda_hasRelativeBound C a T hT
  have hCofiber : (barTensor T (LeftModule.cone φ)).CohGE 0 :=
    fun n hn => (hF a).1 T hT n (by omega)
  have hCone := GComplex.CohGE.of_injective (leftBarCone T φ)
    (leftBarCone_quasiIso T φ).1 hCofiber
  exact GComplex.cohGE_of_cone (barMap T φ) hSource hCone

/-- The unpointed restriction of left-module relative bounds along a strict
functor, as used before the sector split of the page module (X 8139–8142). -/
theorem LeftModule.HasRelativeBound.restrictAlongStrict (F : DGFunctor C D)
    (hsurj : Function.Surjective F.obj) (hF : F.IsStrict) {P : D.LeftModule}
    {n : ℤ} (hP : P.HasRelativeBound n) : (F.restrictLeft P).HasRelativeBound n :=
  fun T hT => (F.derivedChangeOfRingsRight_cohGE_iff T P n).mp
    (hP (F.induceRight T) (F.induceRight_cohGE_of_strict hsurj hF T hT))

/-- The lower-path bound for a composite, with the same chain actions as
restriction along the composite functor (X 8139–8142, H.7). -/
theorem LeftModule.HasRelativeBound.restrictCompositeAlongStrict {E : DGCat k}
    (F : DGFunctor C D) (hsurj : Function.Surjective F.obj) (hF : F.IsStrict)
    (G : DGFunctor D E) {L : E.LeftModule} {n : ℤ}
    (hL : (G.restrictLeft L).HasRelativeBound n) :
    ((F.comp G).restrictLeft L).HasRelativeBound n := by
  let φ : (F.restrictLeft (G.restrictLeft L)).Hom ((F.comp G).restrictLeft L) :=
    { app := fun c => GComplex.Hom.id (L.obj (G.obj (F.obj c)))
      natural := fun _ _ _ _ => rfl }
  exact (LeftModule.HasRelativeBound.of_quasiIso φ
    (fun c => (φ.app c).quasiIso_of_bijective Function.bijective_id) n).mp
    (hL.restrictAlongStrict F hsurj hF)

end ExoticS4.DGCat
