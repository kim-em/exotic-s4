import ExoticS4.Paper.Manifold.GenusTwoSurface
import ExoticS4.Paper.Manifold.MarkedSatelliteGluing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The meridional annulus attachment of the satellite bar

The bar of X (2.6), l.857–870 attaches the outer annulus of a compact pants
product to an annulus around the meridian of the knot. The construction below
uses the remaining labeled torus of the glued satellite and the same planar
pants truncation as the genus-two surface.
-/

open TauCeti Topology Set CategoryTheory Limits
open scoped unitInterval

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

/-- The same closed pants as the truncation of the standard genus-two marking. -/
abbrev Pants := ↥StandardMarking.compactPants

instance : CompactSpace Pants :=
  isCompact_iff_compactSpace.mp StandardMarking.isCompact_compactPants

/-- Positive outer cuff enclosing the two finite holes (X l.861–864). -/
def outerCuff : C(Circle, Pants) :=
  ⟨fun z ↦ ⟨2 * (z : ℂ), by
    have h : ‖2 * (z : ℂ)‖ = 2 := by simp
    have ht := norm_sub_norm_le (2 * (z : ℂ)) 1
    change (1 / 4 : ℝ) ≤ ‖2 * (z : ℂ)‖ ∧ (1 / 4 : ℝ) ≤ ‖2 * (z : ℂ) - 1‖ ∧
      ‖2 * (z : ℂ)‖ ≤ 2
    rw [h]
    rw [h, norm_one] at ht
    exact ⟨by norm_num, by linarith, le_rfl⟩⟩,
   continuous_induced_rng.mpr (continuous_const.mul continuous_subtypeVal)⟩

private theorem outerCuff_injective : Function.Injective outerCuff := by
  intro x y h
  have e : 2 * (x : ℂ) = 2 * (y : ℂ) := congrArg (fun w : Pants ↦ (w : ℂ)) h
  exact Subtype.ext (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) e)

/-- A compact interval in the longitude direction, centered on the torus basepoint. -/
def longitudeArc : C(I, Circle) := ⟨fun t ↦ Circle.exp (t.val - 1 / 2), by fun_prop⟩

private theorem longitudeArc_injective : Function.Injective longitudeArc := by
  intro s t h
  have arg (u : I) : Complex.arg (longitudeArc u : ℂ) = u.val - 1 / 2 := by
    apply Circle.arg_exp <;> linarith [u.property.1, u.property.2, Real.pi_gt_three]
  apply Subtype.ext
  linarith [arg s, arg t, congrArg (fun z : Circle ↦ Complex.arg z.val) h]

/-- The outer boundary annulus in the pants product. -/
def pantsAnnulus : C(Circle × I, Pants × I) :=
  ⟨fun q ↦ (outerCuff q.1, q.2), (outerCuff.continuous.comp continuous_fst).prodMk continuous_snd⟩

private theorem pantsAnnulus_closed : IsClosedEmbedding pantsAnnulus :=
  pantsAnnulus.continuous.isClosedEmbedding fun _ _ h ↦
    Prod.ext (outerCuff_injective (congrArg (fun q : Pants × I ↦ q.1) h))
      (congrArg (fun q : Pants × I ↦ q.2) h)

variable (p : ℕ) (hp : Odd p)

/-- The annulus about the meridian on the four-plat boundary of the satellite. -/
def meridionalAnnulus : C(Circle × I, Exterior p hp) :=
  (knotBoundary p hp).comp
    ⟨fun q ↦ (q.1, longitudeArc q.2), continuous_fst.prodMk (longitudeArc.continuous.comp
      continuous_snd)⟩

private theorem meridionalAnnulus_closed : IsClosedEmbedding (meridionalAnnulus p hp) :=
  (meridionalAnnulus p hp).continuous.isClosedEmbedding fun _ _ h ↦ by
    have he := (knotBoundary_closed p hp).injective h
    exact Prod.ext (congrArg (fun q : Circle × Circle ↦ q.1) he)
      (longitudeArc_injective (congrArg (fun q : Circle × Circle ↦ q.2) he))

private abbrev pantsIn := TopCat.ofHom pantsAnnulus
private abbrev satelliteIn := TopCat.ofHom (meridionalAnnulus p hp)

/-- The compact topological bar in (2.6), glued at the actual meridional annulus. -/
abbrev Bar : TopCat := pushout pantsIn (satelliteIn p hp)

/-- Inclusion of the compact pants product in the topological bar. -/
abbrev fromPants := pushout.inl pantsIn (satelliteIn p hp)

/-- Inclusion of the marked satellite exterior in the topological bar. -/
abbrev fromExterior := pushout.inr pantsIn (satelliteIn p hp)

private theorem barSquare :
    IsPushout pantsIn (satelliteIn p hp) (fromPants p hp) (fromExterior p hp) :=
  IsPushout.of_hasPushout _ _

instance : CompactSpace (Bar p hp) := TauCeti.TopCat.compactSpace_of_isPushout (barSquare p hp)

instance : T2Space (Bar p hp) :=
  TauCeti.TopCat.t2Space_of_isPushout_of_isClosedEmbedding (barSquare p hp) pantsAnnulus_closed
    (meridionalAnnulus_closed p hp)

instance : SecondCountableTopology (Bar p hp) :=
  TauCeti.TopCat.secondCountableTopology_of_isPushout (barSquare p hp) pantsAnnulus_closed
    (meridionalAnnulus_closed p hp)

/-- The pants product embeds as a closed constituent. -/
theorem fromPants_closed : IsClosedEmbedding (fromPants p hp) :=
  TauCeti.TopCat.isClosedEmbedding_of_isPushout (barSquare p hp) (meridionalAnnulus_closed p hp)

/-- The marked satellite exterior embeds as a closed constituent. -/
theorem fromExterior_closed : IsClosedEmbedding (fromExterior p hp) :=
  TauCeti.TopCat.isClosedEmbedding_of_isPushout (barSquare p hp).flip pantsAnnulus_closed

/-- Only corresponding annulus points are identified. -/
theorem bar_identify_iff (x : Pants × I) (y : Exterior p hp) :
    fromPants p hp x = fromExterior p hp y ↔
      ∃ q : Circle × I, pantsAnnulus q = x ∧ meridionalAnnulus p hp q = y :=
  Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
    ((forget TopCat).map_isPushout (barSquare p hp)).isColimit pantsAnnulus_closed.injective x y

/-- At midheight the positively oriented outer cuff and meridian agree pointwise.
At `z = 1` this also fixes the common basepoint of (2.6). -/
theorem outerCuff_eq_meridian (z : Circle) :
    fromPants p hp (outerCuff z, (⟨1 / 2, by constructor <;> norm_num⟩ : I)) =
      fromExterior p hp (knotBoundary p hp (z, 1)) := by
  apply (bar_identify_iff p hp _ _).mpr
  refine ⟨(z, ⟨1 / 2, by constructor <;> norm_num⟩), rfl, ?_⟩
  change knotBoundary p hp (z, Circle.exp (1 / 2 - 1 / 2)) = _
  simp

end ExoticS4.KnotBar.Satellite.MarkedSatellite
