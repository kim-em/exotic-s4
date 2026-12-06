module

public import ExoticS4.Lib.Homological.DGCat.WidthDiagonal

/-!
# Pairing the width triangle with both caps

The algebraic comparison in X l.2224–2228 has an explicit cofiber map on the
two-sided bars. Its cone uses the same positive and negative modules on both
terms, so it retains all bar lengths at both caps.
-/

@[expose] public noncomputable section

namespace ExoticS4.Strict.Bimodule

open DGCat GComplex

variable {k : Type} [Field k] {C D : DGCat k} {P Q : Bimodule C D}
    (φ : Hom P Q) (M : D.RightModule) (L : C.LeftModule)

/-- Pair a bimodule cofiber with both modules and move the cone outside both
bar constructions (X l.2224–2228). -/
def Hom.pairedCofiber :
    GComplex.Hom (barTensor M (φ.cofiber.tensorLeft L)) (cone (barMap M (φ.tensorLeft L))) :=
  ((leftBarCone M (φ.tensorLeft L)).inverse (leftBarCone_bijective _ _)).comp
    (barMap M (φ.tensorLeftCofiber L))

/-- Both cap pairings preserve the cofiber over a field (X l.2224–2228). -/
theorem Hom.pairedCofiber_quasiIso : (φ.pairedCofiber M L).QuasiIso :=
  let u := barMap M (φ.tensorLeftCofiber L)
  let v := leftBarCone M (φ.tensorLeft L)
  let inv := v.inverse (leftBarCone_bijective _ _)
  have hu := barMap_quasiIso M (φ.tensorLeftCofiber L) (φ.tensorLeftCofiber_quasiIso L)
  have hv : inv.QuasiIso := inv.quasiIso_of_bijective
    (LinearEquiv.ofBijective v.f (leftBarCone_bijective _ _)).symm.bijective
  show Function.Bijective (inv.comp u).mapH from
    (show (inv.comp u).mapH = inv.mapH.comp u.mapH from
      LinearMap.ext fun x => GComplex.Hom.mapH_comp inv u x) ▸ hv.comp hu

end ExoticS4.Strict.Bimodule

namespace ExoticS4.DGCat.DGFunctor

open Strict Strict.Bimodule GComplex

variable {k : Type} [Field k] {C D : DGCat k} (J : DGFunctor C D)
    (M : D.RightModule) (L : D.LeftModule)

/-- The bar of the width diagonal cofiber with the two specified caps computes
the cone of the diagonal composition paired with those caps (X l.2224–2228). -/
def widthPairedCone :
    GComplex.Hom (barTensor M ((J.widthCofiber (diagonal D)).tensorLeft L))
      (cone (barMap M ((J.widthCounit (diagonal D)).tensorLeft L))) :=
  (J.widthCounit (diagonal D)).pairedCofiber M L

/-- No separate cofiber comparison for the positive cap is required in the
field model of the diagonal triangle (X l.2224–2228). -/
theorem widthPairedCone_quasiIso : (J.widthPairedCone M L).QuasiIso :=
  (J.widthCounit (diagonal D)).pairedCofiber_quasiIso M L

end ExoticS4.DGCat.DGFunctor
