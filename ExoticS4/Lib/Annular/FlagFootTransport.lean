module

public import ExoticS4.Lib.Annular.WindingQuotient
public import ExoticS4.Lib.Annular.MarkedFootBraid

/-!
# Marked flag transport and the foot slide

In the routed foam model the change of closing foot is a specific cylinder.
Under an enhanced realization square, pushing its mixed counit gives that
same closed cylinder on parallel coefficients (X 4685–4695, F 817–825).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.RadialClosure

open CategoryTheory Gl2 Gl2.Tangle

variable {k R B : Type} [CommRing k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {Base Flag : Type*} [Category* Base] [Category* Flag]
  {pull : Base ⥤ Flag} {push : Flag ⥤ Base}
  {parallel : Base ⥤ FoamCat P k B} {coeff : FoamCat P k B ⥤ Base}
  {radial : Flag ⥤ FoamCat P k (B ⊕ Unit)} {flag : FoamCat P k (B ⊕ Unit) ⥤ Flag}
  (p : pull ⊣ push) (a : parallel ⊣ coeff) (r : radial ⊣ flag)
  (square : pull ⋙ radial ≅ parallel ⋙ place)

/-- The actual change of routed foot after flag pushforward, given the left
realization square, on the specified mixed counit (X 4685–4695). -/
theorem pushedFootSlide (Y : FoamCat P k (B ⊕ Unit)) :
    let X := (subdivideFoot true ⋙ close).obj Y
    p.homEquiv _ _ (r.homEquiv _ _ (square.hom.app (coeff.obj X) ≫
      place.map (a.counit.app X) ≫ (footAdjunction true).counit.app Y)) ≫
        (flagPushIso p a r (footAdjunction false) square).hom.app Y =
          coeff.map (closedFootSlide Y) := by
  rw [closedFootSlide_eq_mate_counit]
  exact flagPushIso_mate p a r (footAdjunction false) square _

end ExoticS4.Annular.RadialClosure
