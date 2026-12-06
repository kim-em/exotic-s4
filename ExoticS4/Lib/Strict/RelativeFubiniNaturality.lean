/-
Naturality of the relative Hom Fubini comparison.
Route S K.9; F l.427–438, 549–576 and 661–662.
-/
module

public import ExoticS4.Lib.Strict.RelativeFubini
public import ExoticS4.Lib.Strict.BarCoherence

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Strict.Bimodule

open DGCat

variable {k : Type} [CommRing k] {C D : DGCat k}

/-- A map of right modules preserves the unused scalar action. -/
def ofRightModuleHom {R R' : D.RightModule} (φ : R.Hom R') :
    Hom (ofRightModule R) (ofRightModule R') where
  app a _ := φ.app a
  natural_right a b _ x f := φ.natural a b f x
  natural_left a _ _ (s : k) x := map_smul (φ.app a).f s x

/-- A map of left modules preserves the unused scalar action. -/
def ofLeftModuleHom {L L' : C.LeftModule} (φ : L.Hom L') :
    Hom (ofLeftModule L) (ofLeftModule L') where
  app _ a := φ.app a
  natural_right _ _ d x (s : k) := map_smul (φ.app d).f s x
  natural_left _ a b f x := φ.natural a b f x

variable {L L' : C.LeftModule} {P P' : Bimodule C D} {R R' : D.RightModule}

/-- Map all three coefficients when the left seam is contracted first. -/
def relativeFubiniMapLeft (φ : L.Hom L') (ψ : Hom P P') (χ : R.Hom R') :
    GComplex.Hom (barTensor R (contractLeft L P)) (barTensor R' (contractLeft L' P')) :=
  (((ofLeftModuleHom φ).tensor ψ).tensor (ofRightModuleHom χ)).app (scalarObj k) (scalarObj k)

/-- Map all three coefficients when the right seam is contracted first. -/
def relativeFubiniMapRight (φ : L.Hom L') (ψ : Hom P P') (χ : R.Hom R') :
    GComplex.Hom (barTensor (contractRight P R) L) (barTensor (contractRight P' R') L') :=
  ((ofLeftModuleHom φ).tensor (ψ.tensor (ofRightModuleHom χ))).app (scalarObj k) (scalarObj k)

/-- The full relative Hom reassociation commutes with strict maps in all three
coefficients (F l.661–662). -/
theorem relativeFubini_natural (φ : L.Hom L') (ψ : Hom P P') (χ : R.Hom R') :
    (relativeFubini R' P' L').comp (relativeFubiniMapLeft φ ψ χ) =
      (relativeFubiniMapRight φ ψ χ).comp (relativeFubini R P L) :=
  congrArg (fun f => f.app (scalarObj k) (scalarObj k))
    (associatorHom_natural (ofLeftModuleHom φ) ψ (ofRightModuleHom χ))

/-- Naturality also holds in the inverse direction on the full bar complexes. -/
theorem relativeFubiniInv_natural (φ : L.Hom L') (ψ : Hom P P') (χ : R.Hom R') :
    (relativeFubiniInv R' P' L').comp (relativeFubiniMapRight φ ψ χ) =
      (relativeFubiniMapLeft φ ψ χ).comp (relativeFubiniInv R P L) :=
  congrArg (fun f => f.app (scalarObj k) (scalarObj k))
    (associatorInvHom_natural (ofLeftModuleHom φ) ψ (ofRightModuleHom χ))

end ExoticS4.Strict.Bimodule
