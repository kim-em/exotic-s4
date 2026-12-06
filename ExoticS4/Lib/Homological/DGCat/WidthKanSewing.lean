module

public import ExoticS4.Lib.Homological.DGCat.WidthPairing

/-!
# Sewing two extended caps over the quotient

X l.2224–2228 pairs the restricted quotient diagonal with the original
caps. Reassociation and co-Yoneda compute this pairing by extending both
caps to the quotient and taking their bar there.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.DGFunctor

open Strict Bimodule GComplex

variable {k : Type} [Field k] {D Q : DGCat k} (π : DGFunctor D Q)
    (M : D.RightModule) (L : D.LeftModule)

/-- Restrict both arguments of the target diagonal to the original objects.
For a geometric quotient this is the last bimodule of X l.2227. -/
def quotientDiagonal : Bimodule D D :=
  (Bimodule.ofFunctor π).restrictTarget π

/-- Restriction of the induced positive cap has the right action of the
same restricted quotient diagonal (X l.2224–2228, 2241–2242). -/
def restrictInducedCap :
    (π.quotientDiagonal.tensorRight M).Hom (π.restrictRight (π.induceRight M)) where
  app _ := GComplex.Hom.id _
  natural a b f x := by rfl

/-- The two-ended Kan comparison, pointing from the diagonal pairing to the
bar with restricted induced positive cap (X l.2224–2228). -/
def quotientDiagonalPairing :
    GComplex.Hom (barTensor M (π.quotientDiagonal.tensorLeft L))
      (barTensor (π.restrictRight (π.induceRight M)) L) :=
  (barMapRight (π.restrictInducedCap M) L).comp (barModuleAssoc M π.quotientDiagonal L)

/-- The actual bar over the quotient with both Kan-extended caps and the
original-cap pairing with its restricted diagonal map by quasi-isomorphisms
to the same complex. The comparison holds for every dg quotient functor
and retains arbitrary cap coefficients and all bar lengths (X l.2224–2228). -/
theorem quotientSewing_zigzag :
    (π.quotientDiagonalPairing M L).QuasiIso ∧
      (π.derivedChangeOfRings (π.induceRight M) L).QuasiIso :=
  let u := barModuleAssoc M π.quotientDiagonal L
  let v := barMapRight (π.restrictInducedCap M) L
  have hu := barModuleAssoc_quasiIso M π.quotientDiagonal L
  have hv := barMapRight_quasiIso (π.restrictInducedCap M) L
    fun _ => (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id
  ⟨show Function.Bijective (v.comp u).mapH from
    (show (v.comp u).mapH = v.mapH.comp u.mapH from
      LinearMap.ext fun x => GComplex.Hom.mapH_comp v u x) ▸ hv.comp hu,
    π.derivedChangeOfRings_quasiIso (π.induceRight M) L⟩

variable {C : DGCat k} (J : DGFunctor C D)
    (φ : (J.widthCofiber (diagonal D)).Hom π.quotientDiagonal)
    (hφ : ∀ a b, (φ.app a b).QuasiIso)

/-- Given the restricted Hom comparison in the dg diagonal triangle, pair the
third term with the actual two extended caps over the chosen target. This
separates the quotient identification from derived Kan extension (X l.2224–2228). -/
def widthPairingQuotient :
    (barTensor M ((J.widthCofiber (diagonal D)).tensorLeft L)).H ≃ₗ[k]
      (barTensor (π.induceRight M) (π.induceLeft L)).H :=
  let f := barMap M (φ.tensorLeft L)
  have hf : f.QuasiIso := barMap_quasiIso M (φ.tensorLeft L) fun b =>
    barMapRight_quasiIso (φ.right b) L fun a => hφ a b
  let hz := π.quotientSewing_zigzag M L
  (LinearEquiv.ofBijective f.mapH hf).trans
    ((LinearEquiv.ofBijective _ hz.1).trans (LinearEquiv.ofBijective _ hz.2).symm)

/-- Identify the algebraic composition cone with quotient sewing in homology
whenever the quotient realizes the diagonal triangle (X l.2224–2228). -/
def widthConeQuotient :
    (cone (barMap M ((J.widthCounit (diagonal D)).tensorLeft L))).H ≃ₗ[k]
      (barTensor (π.induceRight M) (π.induceLeft L)).H :=
  (LinearEquiv.ofBijective _ (J.widthPairedCone_quasiIso M L)).symm.trans
    (π.widthPairingQuotient M L J φ hφ)

/-- With representable positive cap the cone of the actual restricted bar map
also computes quotient sewing. The negative cap is unrestricted (X l.2224–2228). -/
def representableWidthConeQuotient (b : D.Obj) :
    (cone (J.restrictedBarComparison (D.coyoneda b) L)).H ≃ₗ[k]
      (barTensor (π.induceRight (D.coyoneda b)) (π.induceLeft L)).H :=
  let W := J.widthCofiber (diagonal D)
  let cap := LinearEquiv.ofBijective _ (J.representableConeComparison_quasiIso L b)
  let diag := LinearEquiv.ofBijective _ (J.widthDiagonalCapComparison_quasiIso L b)
  let aug := LinearEquiv.ofBijective _ (coyonedaAug_quasiIso (W.tensorLeft L) b)
  cap.trans (diag.symm.trans (aug.symm.trans (π.widthPairingQuotient (D.coyoneda b) L J φ hφ)))

end ExoticS4.DGCat.DGFunctor
