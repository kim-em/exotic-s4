import ExoticS4.Paper.Manifold.SatelliteBoundaryRadialRescaledComparison
import ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialEndPantsLocal

/-!
# Open horizontal ends of the rescaled radial boundary comparison

The inverse interval rescaling preserves strict radial parameters and is smooth
in both directions. The marked pants coordinates give local diffeomorphisms
into the corresponding rounded open ends of the rescaled boundary comparison
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883).
-/

open TauCeti Set Topology Manifold
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants

open EndPantsAnnuli InnerRadialRescale DrilledTube CornerRounding StandardMarking

attribute [local instance] finrank_real_complex_fact'

private abbrev PlaneDiff := ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ
private abbrev cylinderModel := (𝓡 1).prod 𝓘(ℝ, ℝ)

private def strictRadius (x : strictParameters) : I :=
  ⟨x.val.2, x.property.1.le, x.property.2.le⟩

/-- Apply the inverse radial rescaling to a strict end parameter and retain its
phase (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def rescaledStrictEndParameter (x : strictParameters) : strictParameters := by
  let r := intervalHomeomorph.symm (strictRadius x)
  have he (v : I) (hv : v = 0 ∨ v = 1) (h : r = v) : strictRadius x = v := by
    apply intervalHomeomorph.symm.injective
    rcases hv with rfl | rfl
    · exact h.trans innerRadialParameterChange.zero.symm
    · exact h.trans innerRadialParameterChange.one.symm
  have h₀ : (0 : ℝ) ≠ r.val := fun h ↦
    x.property.1.ne' (congrArg Subtype.val (he 0 (Or.inl rfl) (Subtype.ext h.symm)))
  have h₁ : r.val ≠ 1 := fun h ↦
    x.property.2.ne (congrArg Subtype.val (he 1 (Or.inr rfl) (Subtype.ext h)))
  exact ⟨(x.val.1, r.val), lt_of_le_of_ne r.property.1 h₀, lt_of_le_of_ne r.property.2 h₁⟩

/-- The strict parameter change is the ambient smooth real inverse in the
radial coordinate (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem rescaledStrictEndParameter_val (x : strictParameters) :
    (rescaledStrictEndParameter x).val = (x.val.1, realHomeomorph.symm x.val.2) :=
  rfl

private def inverseRadiusDiff : ℝ ≃ₘ[ℝ] ℝ where
  toEquiv := realHomeomorph.symm.toEquiv
  contMDiff_toFun := realHomeomorph_symm_contDiff.contMDiff
  contMDiff_invFun := rescale_contDiff.contMDiff

/-- The inverse radial rescaling restricts to a local diffeomorphism of the
strict parameter cylinder (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem rescaledStrictEndParameter_local (x : strictParameters) :
    IsLocalDiffeomorphAt cylinderModel cylinderModel ∞ rescaledStrictEndParameter x := by
  have h : IsLocalDiffeomorphAt cylinderModel cylinderModel ∞
      ((Subtype.val : strictParameters → Circle × ℝ) ∘ rescaledStrictEndParameter) x :=
    (isLocalDiffeomorph_subtype_val («I» := cylinderModel) x).comp
      (hg := ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph x.val.1).prodMap
        (inverseRadiusDiff.isLocalDiffeomorph x.val.2))
  exact IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) h
    (isLocalDiffeomorph_subtype_val _)
    (IsInducing.subtypeVal.continuousAt_iff.mpr h.contMDiffAt.continuousAt)

/-- Rescaling a strict polar end parameter commutes with its inclusion in the
original cut side (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem rescaledPolarPoint_polarEndParameter (e b : Bool) (x : strictParameters) :
    rescaledPolarPoint b (polarEndParameter e b x) =
      polarEndParameter e b (rescaledStrictEndParameter x) :=
  Subtype.ext rfl

/-- The compact bar atlas used to induce the boundary atlas (Paper X, lines 861–867). -/
local instance rescaledEndBarCharts (p : ℕ) (hp : Odd p) :
    ChartedSpace (EuclideanHalfSpace (2 + 1)) (Bar p hp) :=
  BarAtlas.barChartedSpace p hp

/-- The smooth structure of the compact bar (Paper X, lines 861–867). -/
local instance rescaledEndBarManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡∂ (2 + 1)) ∞ (Bar p hp) :=
  BarAtlas.barIsManifold p hp

/-- The induced smooth structure on the boundary of the compact bar
(Paper X, lines 861–867). -/
local instance rescaledEndBoundaryManifold (p : ℕ) (hp : Odd p) :
    IsManifold (𝓡 2) ∞ ↥((𝓡∂ 3).boundary (Bar p hp)) :=
  isManifold_boundary (n := 2) (k := ∞) (Bar p hp)

/-- The parametrization of the rounded open end precomposed with the inverse
radial rescaling (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def roundedRescaledPolarEnd (p : ℕ) (hp : Odd p) (s : I) (e b : Bool) (x : strictParameters) :=
  roundedPolarEnd p hp s e b (rescaledStrictEndParameter x)

/-- The rescaled end parametrization is a local diffeomorphism at every strict
parameter (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem roundedRescaledPolarEnd_local (p : ℕ) (hp : Odd p) (s : I) (e b : Bool)
    (x : strictParameters) :
    IsLocalDiffeomorphAt cylinderModel (𝓡 2) ∞ (roundedRescaledPolarEnd p hp s e b) x :=
  (rescaledStrictEndParameter_local x).comp
    (hg := roundedPolarEnd_local p hp s e b (rescaledStrictEndParameter x))

open private roundedPolarEnd_place
  from ExoticS4.Paper.Manifold.SatelliteIntrinsicRadialEndPantsLocal

/-- The rounded open-end parametrization and the rescaled physical placement map
agree in the physical compact bar (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem roundedRescaledPolarEnd_place (p : ℕ) (hp : Odd p) (n : ℤ)
    (s : I) (e b : Bool) (x : strictParameters) :
    (radialRescaledPhysicalBoundary p hp n s
      (physicalAmbient p hp n s (polarHomeomorph p hp n b (polarEndParameter e b x)).val)).val =
        physicalBar p hp (roundedRescaledPolarEnd p hp s e b x).val := by
  rw [radialRescaledPhysicalBoundary_polar, rescaledPolarPoint_polarEndParameter]
  exact roundedPolarEnd_place p hp n s e b (rescaledStrictEndParameter x)

attribute [local irreducible]
  radialRescaledPhysicalBoundary roundedRescaledPolarEnd normalizedEndPoint

/-- Given planar diffeomorphisms fixing zero and one and a marked homeomorphism
with the resulting rescaled physical placement formula on the pants, the
homeomorphism has the prescribed rounded open-end values and is a local
diffeomorphism in the pants coordinates at each strict end point
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem intrinsicRadialRescaledStandardBoundary_end_local (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1)
    (H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp))
    (hH : ∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
      (radialRescaledPhysicalBoundary p hp n s
        ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val)
    (i : Fin 2) (e : Bool) (x : strictParameters) :
    let b := decide (i = 1)
    let z := normalizedEndPoint (E b) (hE b).1 (hE b).2 e b x
    H (pantsInclusion i z) = roundedRescaledPolarEnd p hp s e b x ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun v ↦ H (pantsInclusion i v)) z := by
  let b := decide (i = 1)
  let Z := normalizedEndPoint (E b) (hE b).1 (hE b).2 e b
  have hZ (y : strictParameters) :
      H (pantsInclusion i (Z y)) = roundedRescaledPolarEnd p hp s e b y := by
    apply Subtype.ext
    apply (physicalBar p hp).injective
    rw [hH]
    change (radialRescaledPhysicalBoundary p hp n s
      ((normalizedChart p hp n s b (E b)).symm (Z y).val)).val = _
    rw [normalizedChart_end_symm]
    exact roundedRescaledPolarEnd_place p hp n s e b y
  refine ⟨hZ x, ?_⟩
  have hcomp : (fun v ↦ H (pantsInclusion i v)) ∘ Z =
      roundedRescaledPolarEnd p hp s e b := funext hZ
  exact IsLocalDiffeomorphAt.of_comp_right
    (hcomp.symm ▸ roundedRescaledPolarEnd_local p hp s e b x)
    (normalizedEndPoint_local (E b) (hE b).1 (hE b).2 e b x)

/-- There are planar diffeomorphisms fixing zero and one such that, for every
rounding parameter, a marked homeomorphism realizes the rescaled pants, cuff,
and exterior collar placement formulas. The homeomorphism has the prescribed
values and is a local diffeomorphism at the strict parameters of both horizontal
ends on each pants component (Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exists_intrinsicRadialRescaledStandardBoundary_end_local (p : ℕ) (hp : Odd p) (n : ℤ) :
    ∃ (E : Bool → PlaneDiff) (hE : ∀ b, E b 0 = 0 ∧ E b 1 = 1), ∀ s : I,
      ∃ H : MarkedSurface ≃ₜ (𝓡∂ 3).boundary (Bar p hp),
        (∀ (i : Fin 2) (z : planarPants), physicalBar p hp (H (pantsInclusion i z)).val =
          (radialRescaledPhysicalBoundary p hp n s
            ((normalizedChart p hp n s (decide (i = 1)) (E (decide (i = 1)))).symm z.val)).val) ∧
        (∀ (r : Fin 3) (w : Circle), physicalBar p hp (H (markedCuff r w)).val =
          (threeCuffs p hp n s r (modelCuffPhase p hp n r w)).val) ∧
        (∀ x : Circle × ℝ, physicalBar p hp (H (cuffInclusion 2 x)).val =
          (radialRescaledPhysicalBoundary p hp n s (polarCollar p hp n s x)).val) ∧
        ∀ (i : Fin 2) (e : Bool) (x : strictParameters),
          let b := decide (i = 1)
          let z := normalizedEndPoint (E b) (hE b).1 (hE b).2 e b x
          H (pantsInclusion i z) = roundedRescaledPolarEnd p hp s e b x ∧
            IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun v ↦ H (pantsInclusion i v)) z := by
  obtain ⟨E, hE, h⟩ := exists_intrinsicRadialRescaledStandardBoundary p hp n
  refine ⟨E, hE, fun s ↦ ?_⟩
  obtain ⟨H, hp', hc, he⟩ := h s
  exact ⟨H, hp', hc, he,
    intrinsicRadialRescaledStandardBoundary_end_local p hp n s E hE H hp'⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
