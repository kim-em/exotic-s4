module

public import ExoticS4.Lib.Movie.LeeGraft
public import ExoticS4.Lib.Movie.SphericalLasagna
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.LocallyFinite

/-!
# The compact core of a rounded split

Cut the planar model across the gap between its two outgoing holes. Compatible
coordinates on the corresponding closed regions of the spherical shell give
a homeomorphism of the whole core (F l.1294–1306).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalCobordism

open Set TauCeti LeeFilling

variable {source target : FramedLink} (S : SphericalCobordism source target)

/-- The three closed regions of the compact model, with cuts through the gap
between the removed disks (F l.1294–1306). -/
def pantsRegion : Fin 3 → Set (planarSurface 2) :=
  ![{z | z.val.re ≤ -(1 / 4 : ℝ)},
    {z | z.val.re ∈ Icc (-(1 / 4 : ℝ)) (1 / 4)},
    {z | (1 / 4 : ℝ) ≤ z.val.re}]

private theorem pantsRegion_cover : ⋃ j, pantsRegion j = univ := by
  ext z
  simp only [mem_iUnion, mem_univ, iff_true]
  exact if hl : z.val.re ≤ -(1 / 4 : ℝ) then ⟨0, hl⟩
    else if hr : (1 / 4 : ℝ) ≤ z.val.re then ⟨2, hr⟩
    else ⟨1, le_of_not_ge hl, le_of_not_ge hr⟩

/-- Closed charts on the actual rounded core for the middle region and the
two regions containing the outgoing cuffs. The seam condition compares
pairs of points in the ambient core (F l.1294–1306). -/
structure RoundedSplitCharts where
  /-- The two cuff regions and middle region as subsets of the actual unit core. -/
  region : Fin 3 → Set (Core S.filling 1)
  closed_region : ∀ j, IsClosed (region j)
  cover : ⋃ j, region j = univ
  /-- The placed chart for each closed region of the core. -/
  chart : ∀ j, region j ≃ₜ pantsRegion j
  seam : ∀ {j k} (x : region j) (y : region k),
    (chart j x).val = (chart k y).val ↔ x.val = y.val

namespace RoundedSplitCharts

/-- Restrict a comparison with the model to the three closed regions on
the actual core (F l.1299–1306). -/
def ofCoreHomeomorph {S : SphericalCobordism source target}
    (e : Core S.filling 1 ≃ₜ planarSurface 2) :
    S.RoundedSplitCharts where
  region j := e ⁻¹' pantsRegion j
  closed_region j := (show IsClosed (pantsRegion j) by
    fin_cases j <;> first
      | exact isClosed_le (by fun_prop) (by fun_prop)
      | exact isClosed_Icc.preimage (by fun_prop)).preimage e.continuous
  cover := by rw [← preimage_iUnion, pantsRegion_cover, preimage_univ]
  chart j := e.subtype fun _ => Iff.rfl
  seam x y := e.injective.eq_iff

/-- An injective planar reading of the compact core with the indicated
two-hole image determines the closed charts and their seam equations.
Compactness supplies continuity of all inverse coordinates (F l.1299–1306). -/
def ofPlanarCoordinates {S : SphericalCobordism source target}
    (p : C(Core S.filling 1, ℂ)) (injective : Function.Injective p)
    (image : range p = planarSurface 2) : S.RoundedSplitCharts :=
  letI := compactSpace_core S.filling 1
  ofCoreHomeomorph ((p.continuous.isClosedEmbedding injective).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr image))

variable {S} (C : S.RoundedSplitCharts)

private theorem mem_some_region (x : Core S.filling 1) : ∃ j, x ∈ C.region j :=
  mem_iUnion.mp (C.cover.symm ▸ mem_univ x)

private def planarPoint (x : Core S.filling 1) : planarSurface 2 :=
  (C.chart (C.mem_some_region x).choose ⟨x, (C.mem_some_region x).choose_spec⟩).val

private theorem planarPoint_eq {j : Fin 3} (x : C.region j) :
    C.planarPoint x.val = (C.chart j x).val :=
  (C.seam _ x).mpr rfl

/-- Paste the three charts to obtain the core homeomorphism. The inverse is
continuous by compactness of the actual unit core (F l.1294–1306). -/
@[no_expose] def coreHomeomorph : Core S.filling 1 ≃ₜ planarSurface 2 := by
  have hc : Continuous C.planarPoint := by
    apply (locallyFinite_of_finite C.region).continuous C.cover C.closed_region
    intro j
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtypeVal.comp (C.chart j).continuous).congr
      (fun x => (C.planarPoint_eq x).symm)
  letI := compactSpace_core S.filling 1
  refine (Equiv.ofBijective C.planarPoint ⟨?_, ?_⟩).toHomeomorphOfContinuousClosed
    hc hc.isClosedMap
  · intro x y hxy
    obtain ⟨j, hj⟩ := C.mem_some_region x
    obtain ⟨k, hk⟩ := C.mem_some_region y
    exact (C.seam ⟨x, hj⟩ ⟨y, hk⟩).mp
      ((C.planarPoint_eq ⟨x, hj⟩).symm.trans (hxy.trans (C.planarPoint_eq ⟨y, hk⟩)))
  · intro z
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (pantsRegion_cover.symm ▸ mem_univ z)
    let x := (C.chart j).symm ⟨z, hj⟩
    exact ⟨x.val, (C.planarPoint_eq x).trans (congrArg Subtype.val
      ((C.chart j).apply_symm_apply ⟨z, hj⟩))⟩

/-- The actual core is carried to the same planar coordinates on each chart
(F l.1294–1306). -/
theorem coreHomeomorph_apply {j : Fin 3} (x : C.region j) :
    C.coreHomeomorph x.val = (C.chart j x).val :=
  C.planarPoint_eq x

include C in
/-- The rounded shell has one component. First compare its unit core with
the twice-punctured plane, then retract the conical end (F l.1294–1306). -/
theorem connectedSpace_carrier : ConnectedSpace S.filling.surface.carrier := by
  have h : IsPathConnected (({(-1 : ℂ), 1} : Set ℂ)ᶜ) :=
    ((Set.finite_singleton (1 : ℂ)).insert (-1)).countable.isPathConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
  let : PathConnectedSpace ↥(({(-1 : ℂ), 1} : Set ℂ)ᶜ) :=
    isPathConnected_iff_pathConnectedSpace.mp h
  let b : EndRadius S.filling := unitEndRadius (G := S.filling) S.inUnitBall
  let e : ContinuousMap.HomotopyEquiv S.filling.surface.carrier (Core S.filling 1) :=
    b.coreHomotopyEquiv
  exact ((e.trans C.coreHomeomorph.toHomotopyEquiv).trans
    planarPantsHomotopyEquiv).connectedSpace_iff.mpr inferInstance

end RoundedSplitCharts
end ExoticS4.Movie.SphericalCobordism
