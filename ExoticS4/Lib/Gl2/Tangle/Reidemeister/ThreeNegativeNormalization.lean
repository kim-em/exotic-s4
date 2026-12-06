/- Direct negative R3 primitive coefficient audits (F l.1272–1283). -/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeOrientedEntries

/-! # Direct negative R3 normalization
Both tested primitive coefficients are computed on the actual Gaussian maps.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]


/-- On the oriented resolution both word cylinders are exactly the same foam. -/
theorem orientedCylinder_hom_eq :
    (normalCylinder (P := P) (k := k) true 4 0).hom =
      (normalCylinder false 4 0).hom := by
  ext σ τ
  simp only [normalCylinder_hom_apply, normalExpand_oriented]

/-- The tested forward primitive block is exactly the identity foam. -/
theorem negative_forwardEntry_id :
    MovieTool.R3Input.forwardEntry (p := false) (q := false) (r := false)
      (negativeHom (P := P) (k := k)) = 𝟙 _ := by
  rw [negativeForwardEntry_cylinder, ← orientedCylinder_hom_eq, Iso.inv_hom_id]
  rfl

/-- The reverse primitive block is independently the identity foam. -/
theorem negative_backwardEntry_id :
    MovieTool.R3Input.backwardEntry (p := false) (q := false) (r := false)
      (negativeInv (P := P) (k := k)) = 𝟙 _ := by
  rw [negativeBackwardEntry_cylinder, orientedCylinder_hom_eq, Iso.inv_hom_id]
  rfl

/-- Direct +1 forward audit for every boundary colouring, at mmB's exact signed input. -/
theorem negative_forwardCoefficient (σ : Fin 3 → Bool) :
    MovieTool.R3Input.forwardCoefficient (p := false) (q := false) (r := false)
      (negativeHom (P := P) (k := k)) σ = 1 := by
  simpa only [MovieTool.R3Input.forwardCoefficient, negative_forwardEntry_id] using
    MovieTool.R3Input.oriented_identity_coefficient (P := P) (k := k) σ

/-- Direct +1 backward audit on the independently computed inverse entry. -/
theorem negative_backwardCoefficient (σ : Fin 3 → Bool) :
    MovieTool.R3Input.backwardCoefficient (p := false) (q := false) (r := false)
      (negativeInv (P := P) (k := k)) σ = 1 := by
  simpa only [MovieTool.R3Input.backwardCoefficient, negative_backwardEntry_id] using
    MovieTool.R3Input.oriented_identity_coefficient (P := P) (k := k) σ

/-- The negative explicit R3 equivalence meets both primitive normalization targets of #269. -/
theorem negative_orientedNormalization :
    MovieTool.R3Input.OrientedNormalization (p := false) (q := false) (r := false)
      (negativeEquiv (P := P) (k := k)) :=
  ⟨negative_forwardCoefficient, negative_backwardCoefficient⟩

end ExoticS4.Gl2.Tangle.ReidemeisterThree
