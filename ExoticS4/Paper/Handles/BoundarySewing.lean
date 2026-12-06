/-
Full-cofiber change of rings for diagram (13.1), X l.8017–8038.
-/
module

public import ExoticS4.Lib.Homological.DGCat.DerivedChangeOfRings
public import ExoticS4.Lib.Homological.DGCat.RelativeBarLayers
public import ExoticS4.Lib.Homological.Survival
public import ExoticS4.Lib.Strict.BarRightUnit
public import ExoticS4.Lib.Strict.RelativeFubini

/-! # The two full-cofiber sewing comparisons -/

@[expose] public section

namespace ExoticS4.Handles

open DGCat Strict TensorProduct

variable {k : Type} [Field k] {U V F G : DGCat k}

/-- The central two-sided bar of C and S over J, with its two maps into A.
The length-zero comparison sends a pair of units to the common unit. This
pins the bimodule comparison to the specified extensions (X l.5476–5482). -/
structure CentralExtension {J C S A : DGCat k} (jS : J.DGFunctor S) (jC : J.DGFunctor C)
    (sA : S.DGFunctor A) (cA : C.DGFunctor A) where
  square : jS.comp sA = jC.comp cA
  /-- The bimodule realization of the central tensor on the indicated cut. -/
  bar : Bimodule.Hom
    (((Bimodule.diagonal S).restrictTarget jS).tensor (Bimodule.ofFunctor jC))
    ((Bimodule.ofFunctor sA).restrictTarget cA)
  bar_qi : ∀ s c, (bar.app s c).QuasiIso
  unit_pair : ∀ j, HEq
    ((bar.app (jS.obj j) (jC.obj j)).f
      ((barPair ((Bimodule.ofFunctor jC).right (jC.obj j))
        (((Bimodule.diagonal S).restrictTarget jS).left (jS.obj j)) j).f
        (C.id (jC.obj j) ⊗ₜ S.id (jS.obj j))))
    (A.id (sA.obj (jS.obj j)))

/-- A bar comparison for one seam replacement. The cut square identifies the
same local map in the sewn arrow. Both maps compare entire cofibers, naturally
for the exterior actions on the sewn bank (including every arrow in the image
of a retained slot). See X l.8031–8038. -/
structure SewnCofibers (f : U.DGFunctor V) (g : F.DGFunctor G) where
  /-- Place the old local seam in the source sewing. -/
  source : U.DGFunctor F
  /-- Place the new local seam in the target sewing. -/
  target : V.DGFunctor G
  square : source.comp g = f.comp target
  /-- Both sewn algebras are read on the same cut and with the same exterior
  factor, with the full local algebra substituted only on the local bank. -/
  cut : DGCat k
  /-- The portion of the sewing outside the seam replacement. -/
  exterior : DGCat k
  /-- Place the cut collars on the exterior bank. -/
  cutToExterior : cut.DGFunctor exterior
  /-- Place the cut collars on the seam bank before replacement. -/
  cutToLocal : cut.DGFunctor U
  /-- The exterior action in the source sewing. -/
  exteriorSource : exterior.DGFunctor F
  /-- The exterior action in the target sewing. -/
  exteriorTarget : exterior.DGFunctor G
  exterior_square : exteriorSource.comp g = exteriorTarget
  /-- The bar with the old local seam factor. -/
  sourceBar : CentralExtension cutToExterior cutToLocal exteriorSource source
  /-- The bar with the new local seam factor on the same cut. -/
  targetBar : CentralExtension cutToExterior (cutToLocal.comp f) exteriorTarget target
  source_surj : Function.Surjective source.obj
  /-- Induce the local left cofiber along the source placement. -/
  left : Bimodule.Hom (f.relativeCofiber.tensor (Bimodule.ofFunctor source))
    (g.relativeCofiber.restrictSource source)
  left_qi : ∀ a b, (left.app a b).QuasiIso
  /-- Induce the local right cofiber along the reflected source placement. -/
  right : Bimodule.Hom (((Bimodule.diagonal F).restrictTarget source).tensor f.relativeCofiber)
    (g.relativeCofiber.restrictTarget source)
  right_qi : ∀ a b, (right.app a b).QuasiIso
  /-- The unit word is the original map of cones in the commuting square. -/
  left_unit : ∀ a b (x : (U.Hom a b).V) (y : (V.Hom (f.obj a) (f.obj b)).V),
    HEq ((left.app a (source.obj b)).f
      ((barPair ((Bimodule.ofFunctor source).right (source.obj b)) (f.leftCofiber a) b).f
        (F.id (source.obj b) ⊗ₜ (x, y))))
      ((source.map a b).f x, (target.map (f.obj a) (f.obj b)).f y)
  right_unit : ∀ a b (x : (U.Hom a b).V) (y : (V.Hom (f.obj a) (f.obj b)).V),
    HEq ((right.app (source.obj a) b).f
      ((barPair (f.rightCofiber b) (((Bimodule.diagonal F).restrictTarget source).left
        (source.obj a)) a).f ((x, y) ⊗ₜ F.id (source.obj a))))
      ((source.map a b).f x, (target.map (f.obj a) (f.obj b)).f y)

/-- A slot that acts through the unchanged exterior of the common bar,
X l.7997–8014, 8031–8038. -/
def SewnCofibers.Retains {Z : DGCat k} {f : U.DGFunctor V} {g : F.DGFunctor G}
    (P : SewnCofibers f g) (slot : Z.DGFunctor F) : Prop :=
  ∃ place : Z.DGFunctor P.exterior, place.comp P.exteriorSource = slot

/-- X l.8034–8037, applied to the left module of the full cofiber. Its zigzag
uses the bar of the bimodule comparison and the canonical reassociation. -/
theorem SewnCofibers.left_test {f : U.DGFunctor V} {g : F.DGFunctor G}
    (P : SewnCofibers f g) (a : U.Obj) (T : F.RightModule) :
    GComplex.QuasiIsomorphic (barTensor (P.source.restrictRight T) (f.leftCofiber a))
      (barTensor T (g.leftCofiber (P.source.obj a))) :=
  ⟨_, P.source.derivedChangeOfRings T (f.leftCofiber a), barMap T (P.left.left a),
    P.source.derivedChangeOfRings_quasiIso T (f.leftCofiber a),
    barMap_quasiIso T (P.left.left a) (P.left_qi a)⟩

private noncomputable def restrictLeftAug (i : U.DGFunctor F) (T : F.LeftModule) :
    (Bimodule.contractLeft T ((Bimodule.diagonal F).restrictTarget i)).Hom (i.restrictLeft T) where
  app a := coyonedaAug T (i.obj a)
  natural a b f x :=
    LinearMap.congr_fun (coyonedaAug_post T (i.obj a) (i.obj b) ((i.map a b).f f)) x

/-- X l.8037–8038, applied to the reflected full cofiber. The comparison uses
the left representable augmentation after reassociation. -/
theorem SewnCofibers.right_test {f : U.DGFunctor V} {g : F.DGFunctor G}
    (P : SewnCofibers f g) (a : U.Obj) (T : F.LeftModule) :
    GComplex.QuasiIsomorphic (barTensor (f.rightCofiber a) (P.source.restrictLeft T))
      (barTensor (g.rightCofiber (P.source.obj a)) T) :=
  let Q := (Bimodule.diagonal F).restrictTarget P.source
  let L := f.rightCofiber a
  let α := Bimodule.relativeFubiniInv L Q T
  let β := barMap L (restrictLeftAug P.source T)
  have hα' := Bimodule.barAssocInv_quasiIso (Bimodule.ofLeftModule T) Q
    (Bimodule.ofRightModule L) (scalarObj k) (scalarObj k)
  have hβ := barMap_quasiIso L (restrictLeftAug P.source T)
    (fun b => coyonedaAug_quasiIso T (P.source.obj b))
  have hmap : (β.comp α).mapH = β.mapH.comp α.mapH :=
    LinearMap.ext (GComplex.Hom.mapH_comp β α)
  ⟨_, β.comp α, barMapRight (P.right.right a) T,
    show Function.Bijective (β.comp α).mapH from
      hmap.symm ▸ ⟨hβ.1.comp hα'.1, hβ.2.comp hα'.2⟩,
    barMapRight_quasiIso (P.right.right a) T (fun b => P.right_qi b a)⟩

/-- Once the full-cofiber comparisons are supplied, restriction of a connective
test proves strictness of the sewn arrow on both sides (X l.8034–8038). -/
theorem SewnCofibers.strict {f : U.DGFunctor V} {g : F.DGFunctor G}
    (P : SewnCofibers f g) (h : f.IsStrict) : g.IsStrict := by
  intro b
  obtain ⟨a, rfl⟩ := P.source_surj b
  exact ⟨fun T hT => GComplex.CohGE.of_quasiIsomorphic
    (P.left_test a T) ((h a).1 (P.source.restrictRight T) (fun c => hT (P.source.obj c))),
    fun T hT => GComplex.CohGE.of_quasiIsomorphic
      (P.right_test a T) ((h a).2 (P.source.restrictLeft T) (fun c => hT (P.source.obj c)))⟩

end ExoticS4.Handles
