import ExoticS4.Paper.DetectionKnotBarPants
import ExoticS4.Paper.Manifold.KnotBarStabilizedModelPants
import ExoticS4.Paper.Manifold.PlanarHandlebodyGapCuffWords

/-! # Reduced C7 from smooth planar source pants

Starting with any supplied initial splittings, the existing dual bases,
relative stabilization and decision-12 diffeomorphism construct the target
markings (X 1490–1522, 1595–1618). Only the smooth source pants and their
solid cuff classes remain geometric inputs to this conditional assembly.
-/

open Set
open scoped Manifold ContDiff

noncomputable section
namespace ExoticS4

open KnotBar

variable {m : DetectionManifold}
  {pin₀ : MatchedPinData ℂ
    (Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)}
  {hmer : Characters.SatellitePinMeridianTranscendental pin₀}
  (cuffs : ∀ n, Fin (3 * Pants.genus n - 3) → C(Circle, Pants.ModelBoundary n))
  (tails : ∀ n r, Path (Pants.modelCutBasepoint n) (cuffs n r 1).val)
  (pants : ∀ n, SurfacePantsComplement (𝓡 2) _ (Pants.indexedPants n) (cuffs n))
  {β_M : ∀ n, FreeGroup (Pants.BasisLabel n) ≃*
    PathGroup (Pants.ModelHandlebody n) (Pants.modelCutBasepoint n)}
  (cuff_classes : ∀ n r, IsConj (planarBasedCuffClass (cuffs n) (tails n) r)
    (β_M n (Pants.cuffWord ((Pants.edgeEquiv n).symm r))))

include pants cuff_classes in
/-- Stabilize the two supplied initial splittings, prescribe the canonical
independent words and construct reduced C7 from the source smooth pants
(X 1500–1522, 1595–1618). No positive basis, target genus, inclusion
surjectivity or reserved-generator equation is assumed. -/
theorem ReducedDetectionPin.nonempty_of_initialSplittings_and_planarPants
    {g : Fin 2 → ℕ}
    (S : (i : Fin 2) → BarHeegaardSplitting
      (m.sphere.placedBar i.castSucc).marked.space (g i)) :
    Nonempty (ReducedDetectionPin m pin₀ hmer) := by
  choose n hn R hR using fun i : Fin 2 =>
    exists_knotPantsRealization_of_initialSplitting m.groups.bars
      (m.sphere.placedBar i.castSucc).marked (S i)
      (fun n => Characters.independentKnotPantsWords m.groups.bars pin₀ hmer n i)
      cuffs tails pants (β_M := β_M) cuff_classes
  exact ⟨ReducedDetectionPin.ofKnotPantsRealizations R hR⟩

include pants cuff_classes in
/-- The source smooth pants and their solid cuff classes suffice for reduced
C7, using the inherited relative Heegaard existence and stabilization
admissions and the approved decision-12 identification (X 1445–1522).
This constructs no satellite surgery ribbons and asserts no source-pants
existence. The preceding theorem accepts an independently constructed
initial splitting instead. -/
theorem ReducedDetectionPin.nonempty_of_planarPants :
    Nonempty (ReducedDetectionPin m pin₀ hmer) := by
  obtain ⟨g, S, _⟩ := exists_initialKnotBarSplittings
    (fun i => (m.sphere.placedBar i.castSucc).marked)
  exact ReducedDetectionPin.nonempty_of_initialSplittings_and_planarPants
    cuffs tails pants (β_M := β_M) cuff_classes S

/-- The diameter circles with their original angular parameters, as used
by the radial annuli (X 1493–1496). -/
def planarGapCircles (n : ℕ) : Fin (3 * Pants.genus n - 3) → C(Circle, Pants.ModelBoundary n) :=
  fun r => ⟨PlanarHandlebody.drawingGapCuff ((Pants.edgeEquiv n).symm r),
    (PlanarHandlebody.drawingGapCuff_smooth ((Pants.edgeEquiv n).symm r)).continuous⟩

/-- The oriented gap circles, indexed by their original triangulation edges
(X 1493–1496). -/
def planarGapCuffs (n : ℕ) : Fin (3 * Pants.genus n - 3) → C(Circle, Pants.ModelBoundary n) :=
  fun r => PlanarHandlebody.orientedDrawingGapCuff ((Pants.edgeEquiv n).symm r)

private abbrev gapCollarModel := (𝓡 1).prod 𝓘(ℝ, ℝ)

private def gapCollarParameter (reversed : Bool) :
    (Circle × ℝ) ≃ₘ⟮gapCollarModel, gapCollarModel⟯ (Circle × ℝ) :=
  if reversed then
    { toFun := fun p => (p.1⁻¹, p.2)
      invFun := fun p => (p.1⁻¹, p.2)
      left_inv := fun _ => Prod.ext (inv_inv _) rfl
      right_inv := fun _ => Prod.ext (inv_inv _) rfl
      contMDiff_toFun := contMDiff_fst.inv.prodMk contMDiff_snd
      contMDiff_invFun := contMDiff_fst.inv.prodMk contMDiff_snd }
  else Diffeomorph.refl gapCollarModel _ ∞

private theorem gapCollarParameter_apply (reversed : Bool) (p : Circle × ℝ) :
    gapCollarParameter reversed p = (if reversed then p.1⁻¹ else p.1, p.2) := by
  cases reversed <;> rfl

private theorem planarGapCuffs_range {n : ℕ} (r : Fin (3 * Pants.genus n - 3)) :
    range (planarGapCuffs n r) = range (planarGapCircles n r) := by
  cases h : PlanarHandlebody.drawingGapCuffReversed ((Pants.edgeEquiv n).symm r)
  · have hc : planarGapCuffs n r = planarGapCircles n r := by
      apply ContinuousMap.ext
      intro u
      simp [planarGapCuffs, planarGapCircles, PlanarHandlebody.orientedDrawingGapCuff, h]
    rw [hc]
  · have hc : planarGapCuffs n r =
        (planarGapCircles n r).comp (Homeomorph.inv Circle).toContinuousMap := by
      apply ContinuousMap.ext
      intro u
      simp [planarGapCuffs, planarGapCircles, PlanarHandlebody.orientedDrawingGapCuff, h]
    rw [hc, ContinuousMap.coe_comp, Homeomorph.coe_toContinuousMap, range_comp,
      (Homeomorph.inv Circle).surjective.range_eq, image_univ]

/-- Reversing the required cuff angles preserves the annular depths, the
complementary pants and the pointwise leg equations (X 1493–1496). -/
def orientPlanarGapPants {n : ℕ}
    (D : SurfacePantsComplement (𝓡 2) _ (Pants.indexedPants n) (planarGapCircles n)) :
    SurfacePantsComplement (𝓡 2) _ (Pants.indexedPants n) (planarGapCuffs n) :=
  let rev := fun e => PlanarHandlebody.drawingGapCuffReversed ((Pants.edgeEquiv n).symm e)
  let param := fun e => gapCollarParameter (rev e)
  { cuffCollar := fun e => (param e).toHomeomorph.transOpenPartialHomeomorph (D.cuffCollar e)
    collar_source := fun e => by
      change (param e) ⁻¹' (D.cuffCollar e).source = univ
      rw [D.collar_source, preimage_univ]
    collar_zero := fun e u => by
      change D.cuffCollar e (param e (u, 0)) = _
      cases h : PlanarHandlebody.drawingGapCuffReversed ((Pants.edgeEquiv n).symm e) <;>
        simpa [param, rev, gapCollarParameter_apply, planarGapCuffs, planarGapCircles,
          PlanarHandlebody.orientedDrawingGapCuff, h] using
            D.collar_zero e (if rev e then u⁻¹ else u)
    collar_smooth := fun e =>
      (D.collar_smooth e).comp (param e).contMDiff.contMDiffOn (fun _ hp => hp)
    collar_symm_smooth := fun e =>
      (param e).symm.contMDiff.comp_contMDiffOn (D.collar_symm_smooth e)
    collars_disjoint := D.collars_disjoint
    chart := D.chart
    chart_target := D.chart_target
    chart_smooth := D.chart_smooth
    chart_symm_smooth := D.chart_symm_smooth
    charts_disjoint := D.charts_disjoint
    complement_eq := by simpa only [planarGapCuffs_range] using D.complement_eq
    side := D.side
    reversed := fun P r => xor (rev (Pants.indexedPants n P r)) (D.reversed P r)
    leg_collar := fun P r t => by
      let e := Pants.indexedPants n P r
      change (D.chart P).symm _ = D.cuffCollar e
        (param e (if xor (rev e) (D.reversed P r) then Circle.expLoop.symm t else Circle.expLoop t,
          if D.side P r then 1 else -1))
      cases h : rev e <;> cases h' : D.reversed P r <;>
        simpa [param, gapCollarParameter_apply, h, h', -Circle.expLoop_apply, -Path.symm_apply,
          StandardMarking.expLoop_reverse] using
          D.leg_collar P r t
    both_sides := D.both_sides }

/-- With the relative homotopies for the real-gap cuffs, smooth complementary
pants for those cuffs suffice for the supplied-splitting construction.
The source marking in decision 12 uses their common cumulative basis
(X 1493–1496, 1512–1522). -/
theorem ReducedDetectionPin.nonempty_of_initialSplittings_and_gapPants
    {g : Fin 2 → ℕ}
    (S : (i : Fin 2) → BarHeegaardSplitting
      (m.sphere.placedBar i.castSucc).marked.space (g i))
    (D : ∀ n, SurfacePantsComplement (𝓡 2) _ (Pants.indexedPants n) (planarGapCircles n)) :
    Nonempty (ReducedDetectionPin m pin₀ hmer) := by
  refine ReducedDetectionPin.nonempty_of_initialSplittings_and_planarPants
    planarGapCuffs (fun n r => PlanarHandlebody.orientedDrawingGapTail ((Pants.edgeEquiv n).symm r))
    (fun n => orientPlanarGapPants (D n)) (β_M := PlanarHandlebody.gapFreeBasis) (fun n r => ?_) S
  have h := PlanarHandlebody.orientedDrawingGapCuff_word ((Pants.edgeEquiv n).symm r)
  exact h ▸ IsConj.refl _

end ExoticS4
