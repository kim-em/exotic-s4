import ExoticS4.Paper.Manifold.SatelliteSmoothHalfAnnulus
import ExoticS4.Paper.Manifold.SatelliteCutPantsModels
import ExoticS4.Paper.Manifold.SatelliteIntrinsicFaces

/-!
# Smoothed polar coordinates on the two physical cut sides

The radial change fixes both walls and preserves the angle and bar height in the
model of the attaching pants and the knot-bar boundary (X, lines 648–655 and 856–874).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval Manifold ContDiff

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open EndPantsAnnuli SeparatingSlit DrilledTube

private def radial (b : Bool) := (smoothHalfAnnulus b).trans (halfAnnulus b).symm

private theorem radial_fst (b : Bool) (x : Circle × I) : (radial b x).1 = x.1 := by
  unfold radial smoothHalfAnnulus
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  rfl

private theorem radial_wall (b : Bool) (w : Circle) {u : I} (hu : u = 0 ∨ u = 1) :
    radial b (w,u) = (w,u) := by
  rcases hu with rfl | rfl
  · simp [radial, smoothHalfAnnulus_inner]
  · simp [radial, smoothHalfAnnulus_outer]

private theorem radial_snd (b : Bool) (x : Circle × I) {u : I} (hu : u = 0 ∨ u = 1) :
    (radial b x).2 = u ↔ x.2 = u := by
  constructor
  · intro h
    have heq : radial b x = (x.1,u) := Prod.ext (radial_fst b x) h
    have he := (radial b).injective (heq.trans (radial_wall b x.1 hu).symm)
    exact congrArg Prod.snd he
  · intro h
    simpa [← h] using congrArg Prod.snd (radial_wall b x.1 (u := x.2) (h.symm ▸ hu))

private theorem radial_mem (b : Bool) (x : (Circle × I) × I) :
    (radial b x.1, x.2) ∈ polarSide b ↔ x ∈ polarSide b := by
  simp only [polarSide, mem_ofPred_eq, radial_snd b x.1 (u := 0) (Or.inl rfl),
    radial_snd b x.1 (u := 1) (Or.inr rfl), radial_fst]

private def radialSide (b : Bool) : polarSide b ≃ₜ polarSide b where
  toFun x := ⟨(radial b x.val.1,x.val.2), (radial_mem b _).mpr x.property⟩
  invFun x := ⟨((radial b).symm x.val.1,x.val.2), (radial_mem b _).mp (by simp)⟩
  left_inv x := Subtype.ext (Prod.ext ((radial b).symm_apply_apply _) rfl)
  right_inv x := Subtype.ext (Prod.ext ((radial b).apply_symm_apply _) rfl)
  continuous_toFun := ((((radial b).continuous.comp continuous_fst).prodMk continuous_snd).comp
    continuous_subtypeVal).subtype_mk _
  continuous_invFun := ((((radial b).symm.continuous.comp continuous_fst).prodMk
    continuous_snd).comp continuous_subtypeVal).subtype_mk _

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The smoothed polar parametrization of a complementary side of the separating cut
in the satellite boundary model of X, lines 648–655 and 867–874. -/
def smoothPolarHomeomorph (b : Bool) : polarSide b ≃ₜ cutSide p hp n b :=
  (radialSide b).trans (polarHomeomorph p hp n b)

/-- On either radial wall the original and smoothed parametrizations coincide
in the satellite boundary model of X, lines 648–655 and 867–874. -/
theorem smoothPolarHomeomorph_wall (b : Bool) (x : polarSide b)
    (hx : x.val.1.2 = 0 ∨ x.val.1.2 = 1) :
    smoothPolarHomeomorph p hp n b x = polarHomeomorph p hp n b x :=
  congrArg (polarHomeomorph p hp n b) (Subtype.ext (Prod.ext (radial_wall b x.val.1.1 hx) rfl))

/-- The inverse placement gives the smoothed planar point and the original height
in the product model of X, lines 856–866. -/
theorem smoothPolarHomeomorph_placement (b : Bool) (x : polarSide b) :
    ((placementHomeomorph p hp n).symm (smoothPolarHomeomorph p hp n b x).val).val =
      ((smoothHalfAnnulus b x.val.1).val,x.val.2) := by
  change ((placementHomeomorph p hp n).symm (placementHomeomorph p hp n _)).val = _
  rw [Homeomorph.symm_apply_apply]
  exact Prod.ext (congrArg Subtype.val ((halfAnnulus b).apply_symm_apply _)) rfl

open AnnulusEndpoint SmoothRadialModel

/-- The open cylinder of strict radial parameters used to model the end pants of
X, lines 856–866. -/
def strictParameters : TopologicalSpace.Opens (Circle × ℝ) :=
  ⟨Prod.snd ⁻¹' Ioo 0 1, isOpen_Ioo.preimage continuous_snd⟩

private def intervalPair (x : strictParameters) : Circle × I :=
  (x.val.1, ⟨x.val.2,x.property.1.le,x.property.2.le⟩)

open private coord_inner from ExoticS4.Paper.Manifold.SatelliteCutPantsModels

private def planarEnd (b : Bool) (x : strictParameters) : BarAtlas.endFace := by
  let a := intervalPair x
  let v := radial b a
  have h₀ : v.2 ≠ 0 := fun h ↦ x.property.1.ne' (congrArg Subtype.val
    ((radial_snd b a (u := 0) (Or.inl rfl)).mp h))
  have h₁ : v.2 ≠ 1 := fun h ↦ x.property.2.ne (congrArg Subtype.val
    ((radial_snd b a (u := 1) (Or.inr rfl)).mp h))
  have he : halfAnnulus b v = smoothHalfAnnulus b a := (halfAnnulus b).apply_symm_apply _
  have hn := (coord_inner b (v,0)).not.mpr h₀
  change ¬(‖(halfAnnulus b v).val.val‖ = 1/4 ∨ ‖(halfAnnulus b v).val.val-1‖ = 1/4) at hn
  refine ⟨(smoothHalfAnnulus b a).val.val, ?_⟩
  rw [← he]
  exact ⟨lt_of_le_of_ne (halfAnnulus b v).val.property.1 (fun h ↦ hn (.inl h.symm)),
    lt_of_le_of_ne (halfAnnulus b v).val.property.2.1 (fun h ↦ hn (.inr h.symm)),
    (halfAnnulus_before_outer b v.1 h₁).1⟩

private theorem planarEnd_local (b : Bool) (x : strictParameters) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℂ) ∞ (planarEnd b) x := by
  have h := (isLocalDiffeomorph_subtype_val x).comp
    (hg := smoothHalfAnnulus_local b x.val x.property)
  have he : (Subtype.val : BarAtlas.endFace → ℂ) ∘ planarEnd b =
      (fun z : Circle × ℝ ↦ ray b z.1 (RadialCollar.profile cutoff b z.1 z.2)) ∘ Subtype.val := by
    funext y
    exact smoothHalfAnnulus_apply_coe b (intervalPair y)
  have hc := h.contMDiffAt.continuousAt
  rw [← he] at h hc
  exact IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) h
    (isLocalDiffeomorph_subtype_val _) (IsInducing.subtypeVal.continuousAt_iff.mpr hc)

/-- The compact bar atlas for the satellite model of X, lines 856–866. -/
local instance smoothPolarSideBarCharts :
    ChartedSpace (EuclideanHalfSpace (2+1)) (Bar p hp) :=
  BarAtlas.barChartedSpace p hp

/-- The smooth structure on the compact bar in the model of X, lines 856–866. -/
local instance smoothPolarSideBarManifold :
    IsManifold (𝓡∂ (2+1)) ∞ (Bar p hp) :=
  BarAtlas.barIsManifold p hp

/-- The induced smooth structure on the boundary of the compact bar model of
X, lines 856–866. -/
local instance smoothPolarSideBoundaryManifold :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- The strict radial parametrization of an end face in the smooth boundary model
of X, lines 856–866. -/
def smoothPolarEnd (e b : Bool) (x : strictParameters) :=
  (BarAtlas.endFaceDiffeomorph p hp e (planarEnd b x)).val

/-- The strict end chart agrees pointwise with the closed end placement
in the model of X, lines 856–866. -/
theorem smoothPolarEnd_coe (e b : Bool) (x : strictParameters) :
    (smoothPolarEnd p hp e b x).val =
      fromPants p hp
        ((smoothHalfAnnulus b (x.val.1, ⟨x.val.2, x.property.1.le, x.property.2.le⟩)).val,
          endpointHeight e) := rfl

/-- The smoothed coordinates give a local diffeomorphism into the open end face
in the boundary model of X, lines 856–866. -/
theorem smoothPolarEnd_local (e b : Bool) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ,ℝ)) (𝓡 2) ∞ (smoothPolarEnd p hp e b) :=
  fun x ↦ ((planarEnd_local b x).comp
    (hg := (BarAtlas.endFaceDiffeomorph p hp e).isLocalDiffeomorph _)).comp
      (hg := isLocalDiffeomorph_subtype_val _)

/-- Inclusion of the strict radial parameters into either horizontal face of the
cut side in the model of X, lines 648–655 and 867–874. -/
def polarEndParameter (e b : Bool) (x : strictParameters) : polarSide b :=
  ⟨(intervalPair x,endpointHeight e), by
    have h₀ : (intervalPair x).2 ≠ 0 := fun h ↦ x.property.1.ne' (congrArg Subtype.val h)
    have h₁ : (intervalPair x).2 ≠ 1 := fun h ↦ x.property.2.ne (congrArg Subtype.val h)
    refine ⟨?_, fun h ↦ (h₁ h).elim, fun h ↦ h₀ h.1⟩
    cases e
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)⟩

/-- The intrinsic smooth end parametrization and the cut-side parametrization agree
under physical placement in the model of X, lines 856–874. -/
theorem smoothPolarHomeomorph_end (e b : Bool) (x : strictParameters) :
    (smoothPolarHomeomorph p hp n b (polarEndParameter e b x)).val.val =
      physicalBar p hp (smoothPolarEnd p hp e b x).val := by
  let y := smoothPolarHomeomorph p hp n b (polarEndParameter e b x)
  let a := (smoothHalfAnnulus b (intervalPair x)).val
  let r : retainedFaces :=
    ⟨(a, endpointHeight e), by cases e <;> simp [retainedFaces, endpointHeight]⟩
  have h : (placementHomeomorph p hp n).symm y.val = ⟨r.val,Or.inl r.property⟩ :=
    Subtype.ext (smoothPolarHomeomorph_placement p hp n b _)
  have hy := congrArg Subtype.val ((placementHomeomorph p hp n).apply_symm_apply y.val).symm
  rw [h] at hy
  refine hy.trans ?_
  change physicalBar p hp (boundarySurface p hp (boundaryTwist n ⟨r.val,Or.inl r.property⟩)) = _
  rw [boundaryTwist_retained, boundarySurface_retained]
  rfl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
