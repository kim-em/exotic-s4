module

public import ExoticS4.Lib.Homological.DGCat.ConeComparison
public import ExoticS4.Lib.Homological.DGCat.DerivedChangeOfRings
public import ExoticS4.Lib.Homological.DGCat.InducedCone
public import ExoticS4.Lib.Strict.BarUnit

/-! # Localization of a marked module arrow

A comparison of the module and its free pointing induces the comparison of
tested cones in X l.7624–7632, l.7687–7689 and l.7962–7964.
-/

@[expose] public section

namespace ExoticS4.DGCat.DGFunctor

open Strict TensorProduct

variable {k : Type} [Field k] {C D : DGCat k}

/-- Induction of a based representable, with the target action retained. -/
noncomputable def induceRepresentable (F : DGFunctor C D) (a : C.Obj) :
    (F.induceLeft (C.yoneda a)).Hom (D.yoneda (F.obj a)) :=
  (Bimodule.leftUnitHom (Bimodule.ofFunctor F)).left a

/-- The induced representable augmentation carries the length-zero generator to the same
target identity (X l.7628–7632). -/
theorem induceRepresentable_unit (F : DGFunctor C D) (a : C.Obj) :
    ((F.induceRepresentable a).app (F.obj a)).f
      ((yonedaUnit ((Bimodule.ofFunctor F).right (F.obj a)) a).f (D.id (F.obj a))) =
      D.id (F.obj a) :=
  yonedaAug_unit _ _ _

/-- One map of induced modules compares the two markings. The free-source map is
the canonical representable augmentation. This square preserves the empty filling
at length zero and determines the cofiber comparison. -/
structure MarkedInduction (F : DGFunctor C D) {a : C.Obj}
    {L : C.LeftModule} {L' : D.LeftModule} (η : (C.yoneda a).Hom L)
    (η' : (D.yoneda (F.obj a)).Hom L') where
  /-- The comparison from the induced coefficient to the localized coefficient. -/
  map : (F.induceLeft L).Hom L'
  quasiIso : ∀ d, (map.app d).QuasiIso
  square : ∀ d x, (map.app d).f ((((Bimodule.ofFunctor F).mapTensorLeft η).app d).f x) =
    (η'.app d).f (((F.induceRepresentable a).app d).f x)

variable {F : DGFunctor C D} {a : C.Obj} {L : C.LeftModule} {L' : D.LeftModule}
  {η : (C.yoneda a).Hom L} {η' : (D.yoneda (F.obj a)).Hom L'}

/-- The same localization comparison before taking the cofiber, tested against any
right module (X l.7687–7689). -/
theorem MarkedInduction.test (P : MarkedInduction F η η') (T : D.RightModule) :
    GComplex.QuasiIsomorphic (barTensor (F.restrictRight T) L) (barTensor T L') :=
  ⟨barTensor T (F.induceLeft L), F.derivedChangeOfRings T L, barMap T P.map,
    F.derivedChangeOfRings_quasiIso T L, barMap_quasiIso T P.map P.quasiIso⟩

/-- The map of cones preserves the suspended augmentation on the first coordinate. -/
noncomputable def MarkedInduction.coneMap (P : MarkedInduction F η η') :
    (LeftModule.cone ((Bimodule.ofFunctor F).mapTensorLeft η)).Hom (LeftModule.cone η') :=
  LeftModule.coneComparison _ η' (F.induceRepresentable a) P.map P.square

/-- On the suspended free generator, the comparison has the ordinary target
unit in its first coordinate (X l.7628–7632). -/
theorem MarkedInduction.coneMap_suspendedUnit (P : MarkedInduction F η η') :
    (P.coneMap.app (F.obj a)).f
      ((yonedaUnit ((Bimodule.ofFunctor F).right (F.obj a)) a).f (D.id (F.obj a)), 0) =
      (D.id (F.obj a), 0) :=
  Prod.ext (F.induceRepresentable_unit a) (map_zero (P.map.app (F.obj a)).f)

/-- The tested cone comparison is derived from the same marked square
(X l.7624–7632, l.7962–7964). -/
theorem MarkedInduction.testCone (P : MarkedInduction F η η') (T : D.RightModule) :
    GComplex.QuasiIsomorphic (barTensor (F.restrictRight T) (LeftModule.cone η))
      (barTensor T (LeftModule.cone η')) := by
  let B := Bimodule.ofFunctor F
  let α := B.tensorLeftModuleCone η
  have hα : ∀ d, (α.app d).QuasiIso :=
    fun d => (α.app d).quasiIso_of_bijective (B.tensorLeftModuleCone_bijective η d)
  have hv : ∀ d, (P.coneMap.app d).QuasiIso :=
    fun d => GComplex.coneComparison_quasiIso _ _ _ _ (P.square d)
      (Bimodule.leftUnitHom_quasiIso B a d) (P.quasiIso d)
  let f := F.derivedChangeOfRings T (LeftModule.cone η)
  let g := barMap T α
  refine ⟨_, f.comp g, barMap T P.coneMap, ?_, barMap_quasiIso T P.coneMap hv⟩
  have hf := F.derivedChangeOfRings_quasiIso T (LeftModule.cone η)
  have hg := barMap_quasiIso T α hα
  have he : (f.comp g).mapH = f.mapH.comp g.mapH :=
    LinearMap.ext fun x => GComplex.Hom.mapH_comp _ _ x
  rw [GComplex.Hom.QuasiIso, he]
  exact ⟨hf.1.comp hg.1, hf.2.comp hg.2⟩

/-- The cone comparison with the target vacuum read at an identified object. -/
theorem MarkedInduction.testConeAt {b : D.Obj} (e : F.obj a = b)
    (θ : (D.yoneda b).Hom L') (P : MarkedInduction F η (e.symm ▸ θ))
    (T : D.RightModule) :
    GComplex.QuasiIsomorphic (barTensor (F.restrictRight T) (LeftModule.cone η))
      (barTensor T (LeftModule.cone θ)) := by
  subst b
  exact P.testCone T

end ExoticS4.DGCat.DGFunctor
