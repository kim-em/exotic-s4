module

public import ExoticS4.Lib.Homological.DGCat.ConeComparison
public import ExoticS4.Lib.Homological.DGCat.DerivedChangeOfRings
public import ExoticS4.Lib.Homological.DGCat.InducedCone
public import ExoticS4.Lib.Homological.DGCat.RelativeBarCounit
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

/-- The comparison induced by an ordinary cap map. Its augmentation applies
the target action at length zero (X l.7624–7632, l.8003–8014). -/
noncomputable def inducedCapMap (F : DGFunctor C D) (φ : L.Hom (F.restrictLeft L')) :
    (F.induceLeft L).Hom L' where
  app d := ((F.relativeAug L').app d).comp (((Bimodule.ofFunctor F).mapTensorLeft φ).app d)
  natural d e g x :=
    (congrArg ((F.relativeAug L').app e).f
      (((Bimodule.ofFunctor F).mapTensorLeft φ).app_actL d e g x)).trans
      ((F.relativeAug L').app_actL d e g _)

private theorem capMap_point (φ : L.Hom (F.restrictLeft L'))
    (h : (φ.app a).f ((η.app a).f (C.id a)) = (η'.app (F.obj a)).f (D.id (F.obj a)))
    (c : C.Obj) (u : (C.Hom a c).V) :
    (φ.app c).f ((η.app c).f u) = (η'.app (F.obj c)).f ((F.map a c).f u) := by
  have e := (congrArg (φ.app c).f (η.app_actL a c u (C.id a))).trans
      ((φ.app_actL a c u ((η.app a).f (C.id a))).trans
        (congrArg (L'.actL (F.obj a) (F.obj c) ((F.map a c).f u)) h |>.trans
          (η'.app_actL (F.obj a) (F.obj c) ((F.map a c).f u) (D.id (F.obj a))).symm))
  change (φ.app c).f ((η.app c).f (C.compL a a c u (C.id a))) =
    (η'.app (F.obj c)).f (D.compL (F.obj a) (F.obj a) (F.obj c) ((F.map a c).f u)
      (D.id (F.obj a))) at e
  simpa only [compL_id] using e

private theorem inducedCapMap_square (φ : L.Hom (F.restrictLeft L'))
    (h : (φ.app a).f ((η.app a).f (C.id a)) = (η'.app (F.obj a)).f (D.id (F.obj a)))
    (d : D.Obj) (x : ((F.induceLeft (C.yoneda a)).obj d).V) :
    ((F.inducedCapMap φ).app d).f ((((Bimodule.ofFunctor F).mapTensorLeft η).app d).f x) =
      (η'.app d).f (((F.induceRepresentable a).app d).f x) := by
  let M := (Bimodule.ofFunctor F).right d
  let lhs := ((F.inducedCapMap φ).app d).f ∘ₗ (((Bimodule.ofFunctor F).mapTensorLeft η).app d).f
  let rhs := (η'.app d).f ∘ₗ ((F.induceRepresentable a).app d).f
  exact LinearMap.congr_fun (show lhs = rhs from barTensor_ext fun n y => by
    cases n with
    | zero =>
      exact LinearMap.congr_fun (layerW_ext
        (f := lhs ∘ₗ barLayerIncl M (C.yoneda a) 0)
        (g := rhs ∘ₗ barLayerIncl M (C.yoneda a) 0) fun c m u => by
          change ((F.relativeAug L').app d).f
              ((barMap M φ).f ((barMap M η).f ((barPair M (C.yoneda a) c).f (m ⊗ₜ u)))) =
            (η'.app d).f ((yonedaAug M a).f (barLayerIncl M (C.yoneda a) 0
              (layerGen M (C.yoneda a).obj c m u)))
          exact (congrArg (fun z => ((F.relativeAug L').app d).f ((barMap M φ).f z))
            (barMap_pair M η c m u)).trans
            ((congrArg ((F.relativeAug L').app d).f (barMap_pair M φ c m _)).trans
              ((F.relativeAugApp_pair L' d c m _).trans
                ((congrArg (L'.actL (F.obj c) d m) (capMap_point φ h c u)).trans
                  ((η'.app_actL (F.obj c) d m ((F.map a c).f u)).symm.trans
                    (congrArg (η'.app d).f
                      ((yonedaAugV_incl M a 0 _).trans (yonedaAug0_gen M a c m u))).symm))))) y
    | succ n =>
      change (F.relativeAugApp L' d).f
          (barMapV false M (fun c => (φ.app c).f)
            (barMapV false M (fun c => (η.app c).f) (barLayerIncl M (C.yoneda a) (n + 1) y))) =
        (η'.app d).f ((yonedaAug M a).f (barLayerIncl M (C.yoneda a) (n + 1) y))
      erw [barMapV_incl, barMapV_incl, F.relativeAugApp_succ, yonedaAug_incl_succ, map_zero]) x

/-- A cap comparison at the ordinary level determines the square on every
bar length from its value on the empty filling. The comparison of fractions
is then the single quasi-isomorphism check on the canonical induced map
(X l.7624–7632, l.7687–7689). -/
@[no_expose] noncomputable def MarkedInduction.ofCapMap (φ : L.Hom (F.restrictLeft L'))
    (h : (φ.app a).f ((η.app a).f (C.id a)) = (η'.app (F.obj a)).f (D.id (F.obj a)))
    (hφ : ∀ d, ((F.inducedCapMap φ).app d).QuasiIso) : MarkedInduction F η η' where
  map := F.inducedCapMap φ
  quasiIso := hφ
  square := inducedCapMap_square φ h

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
