import ExoticS4.Paper.Manifold.PathSquare
import ExoticS4.Paper.Manifold.BarPantsCollar

/-!
# The external circle of one trefoil bar

X lines 868–879 compare the paths between the two copies of a strand meridian.
We retain their endpoints in the fundamental groupoid. A finite quotient of the
trefoil example distinguishes changing the winding in X lines 871–873 by one.
-/

namespace ExoticS4.Spikes.KnotBarPeripheral

open CategoryTheory
open scoped unitInterval

open KnotBar BarPantsCollar

/-- The candidate midpoint sections in bar 12, on the actual two collar
components of any certified piece. The input fiber makes one positive turn;
the right attaching map reverses it and reflects the pants (X lines 603,
615–617). Both images follow the same external cuff at opposite heights. -/
theorem midpointTracks (H : KnotBarPiece) (t : I) :
    collar H 0 1 0 ((Circle.expLoop.symm t)⁻¹, (legLoop 2 t, 0)) =
      (1, H.space.collar (H.space.boundary.cuffCollar 2 (Circle.expLoop t, -1), 0)) ∧
    collar H 1 0 0 (Circle.expLoop.symm t, (legLoop 2 (unitInterval.symm t), 0)) =
      (Circle.expLoop.symm t,
        H.space.collar (H.space.boundary.cuffCollar 2 (Circle.expLoop t, 1), 0)) := by
  simp [collar_leg, pantsLegCuff, pantsLegReversed, pantsLegHeight, PantsShear.boundaryLoop,
    PantsShear.multiplierLoop, Path.symm_apply]
  apply inv_mul_eq_one.mpr
  apply Circle.ext
  change (Circle.expLoop.symm t : ℂ) = PantsShear.phase (0 + (2 : ℂ) * (Circle.expLoop.symm t : ℂ))
  simpa only [zero_add, Complex.ofReal_ofNat] using
    (PantsShear.phase_pos_mul (r := 2) (by norm_num) (Circle.expLoop.symm t)).symm

/-- The square on the actual strand annulus transports its positive meridian
between the two ends (X lines 868–879). It works after inclusion in the bar. -/
theorem strandAnnulus_transport {X : Type*} [TopologicalSpace X] (F : C(Circle × I, X)) :
    let cuff := fun j : I ↦ (Circle.expLoop.prod (Path.refl j)).map F.continuous
    let strand := ((Path.refl (1 : Circle)).prod Path.id).map F.continuous
    ((cuff 0).trans strand).Homotopic (strand.trans (cuff 1)) := by
  apply KnotBar.homotopic_of_square
    ⟨fun st ↦ F (Circle.expLoop st.1, st.2),
      F.continuous.comp ((Circle.expLoop.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  all_goals simp [Path.prod_coe]

/-- In path order, go around the first cuff, follow the outside path, go around
the second cuff backwards and return. Transport along the strand annulus is
the single input to the commutator calculation of X lines 876–879. -/
theorem externalCuff {X : Type*} [TopologicalSpace X] {p q : FundamentalGroupoid X}
    (a : p ⟶ p) (a' : q ⟶ q) (strand outside : p ⟶ q)
    (parallel : a' = inv strand ≫ a ≫ strand) :
    a ≫ outside ≫ inv a' ≫ inv outside =
      a ≫ (outside ≫ inv strand) ≫ inv a ≫ inv (outside ≫ inv strand) := by
  simp [parallel]

/-- Moving the common tail past the first meridian makes the two oriented
pants boundaries inverse, by the meridional amalgam (X lines 864–879). -/
theorem complementaryCuff {G : Type*} [Group G] (a b l : G) (h : Commute (a * b) l) :
    a * (b * l * b⁻¹ * l⁻¹) * a⁻¹ = (a * l * a⁻¹ * l⁻¹)⁻¹ := by
  simpa [mul_assoc] using congrArg (fun x ↦ x * b⁻¹ * l⁻¹ * a⁻¹) h.eq

/-- In the right trefoil presentation (3.1), `p = 3`, these images satisfy
the trefoil relator and the meridional gluing of (2.6). A single extra
meridional winding in X lines 871–879 makes the external cuff map to one. -/
theorem trefoilWindingTest :
    let bT : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
    let axis : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 3 4
    let meridian := bT * axis⁻¹
    let longitude := bT ^ 2 * (meridian ^ 6)⁻¹
    let selfA : Equiv.Perm (Fin 5) := Equiv.swap 0 1
    let selfB := selfA⁻¹ * meridian
    bT ^ 2 = axis ^ 3 ∧ selfA * selfB = meridian ∧
      (selfA * longitude * selfA⁻¹ * longitude⁻¹) (0 : Fin 5) = 3 ∧
      selfA * (longitude * meridian) * selfA⁻¹ * (longitude * meridian)⁻¹ = 1 := by
  decide +kernel

end ExoticS4.Spikes.KnotBarPeripheral
