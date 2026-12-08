import ExoticS4.Paper.Manifold.CompanionLongitude
import TauCeti.Topology.Circle.Punctured
import TauCeti.Topology.Covering.PuncturedDisc

/-!
# The local meridian group of the selected companion tube

The original tube of X l.956–989 has an open neighborhood of the marked
core point with a punctured disc times a contractible circle arc as its
complement. The based generator is the actual half-radius meridian of the
selected peripheral torus.
-/

open TauCeti Metric Set Topology

noncomputable section

namespace ExoticS4.KnotBar.Satellite.CompanionTubeLocal

private abbrev Disc := ↥(ball (0 : ℂ) 1 \ {0})
private abbrev Arc := {z : Circle | z ≠ -1}
private abbrev arcBase : Arc := ⟨1, (Circle.neg_ne_self 1).symm⟩

private instance arc_contractible : ContractibleSpace Arc :=
  (contractible_iff_id_nullhomotopic _).2 ⟨_, ⟨circleChordHomotopy.toHomotopy⟩⟩

private abbrev tube (p : ℕ) (hp : Odd p) :=
  (companionTube (companionKnot p hp)).peripheralTube

private abbrev tubeNeighborhood (p : ℕ) (hp : Odd p) :=
  (companionTube (companionKnot p hp)).peripheralTube_isNeighborhood

private def insideTube : Set SolidTorus := {q | ‖(q.1 : ℂ)‖ < 1}
private def localCoordinates : Set SolidTorus := {q | ‖(q.1 : ℂ)‖ < 1 ∧ q.2 ≠ -1}

/-- An open neighborhood of the chosen core point in the actual original tube.
The meridian of the selected half-radius tube also lies here. -/
def region (p : ℕ) (hp : Odd p) : Set CompanionSphere :=
  tube p hp '' localCoordinates

theorem region_isOpen (p : ℕ) (hp : Odd p) : IsOpen (region p hp) := by
  let f : insideTube → CompanionSphere := fun q ↦ tube p hp q.val
  have hf : IsOpenEmbedding f := by
    refine ⟨(tubeNeighborhood p hp).isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
    rw [show range f = tube p hp '' insideTube by
      ext x
      exact ⟨fun ⟨q, hq⟩ ↦ ⟨q.val, q.property, hq⟩,
        fun ⟨q, hq, hx⟩ ↦ ⟨⟨q, hq⟩, hx⟩⟩]
    exact (tubeNeighborhood p hp).isOpen_image
  let P : Set insideTube := {q | q.val.2 ≠ -1}
  have hP : IsOpen P :=
    isClosed_singleton.isOpen_compl.preimage (continuous_snd.comp continuous_subtypeVal)
  have he : f '' P = region p hp := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.val, ⟨q.property, hq⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq.1⟩, hq.2, rfl⟩
  rw [← he]
  exact hf.isOpenMap _ hP

theorem core_mem_region (p : ℕ) (hp : Odd p) : companionKnot p hp 1 ∈ region p hp :=
  ⟨(0, 1), ⟨by simp, arcBase.property⟩, (tubeNeighborhood p hp).apply_zero 1⟩

private def inSolid (q : Disc × Arc) : SolidTorus :=
  (⟨q.1.val, (ball_subset_closedBall q.1.property.1)⟩, q.2.val)

private theorem inSolid_embedding : IsEmbedding inSolid := by
  have h : IsEmbedding (fun z : Disc ↦ (⟨z.val, ball_subset_closedBall z.property.1⟩ :
      closedBall (0 : ℂ) 1)) := by
    exact IsEmbedding.inclusion
      (show ball (0 : ℂ) 1 \ {0} ⊆ closedBall (0 : ℂ) 1 from sdiff_subset.trans ball_subset_closedBall)
  exact h.prodMap IsEmbedding.subtypeVal

private def coordinateIn (p : ℕ) (hp : Odd p) (q : Disc × Arc) : CompanionSphere :=
  tube p hp (inSolid q)

private theorem coordinateIn_embedding (p : ℕ) (hp : Odd p) : IsEmbedding (coordinateIn p hp) :=
  (tubeNeighborhood p hp).isEmbedding.comp inSolid_embedding

private theorem coordinateIn_range (p : ℕ) (hp : Odd p) :
    range (coordinateIn p hp) = region p hp \ range (companionKnot p hp) := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨⟨inSolid q, ⟨mem_ball_zero_iff.mp q.1.property.1, q.2.property⟩, rfl⟩, ?_⟩
    rintro ⟨z, hz⟩
    have he := (tubeNeighborhood p hp).isEmbedding.injective
      (((tubeNeighborhood p hp).apply_zero z).trans hz)
    exact q.1.property.2 (mem_singleton_iff.mpr (congrArg (fun y : SolidTorus ↦ y.1.val) he).symm)
  · rintro ⟨⟨q, hq, rfl⟩, hK⟩
    have hn : q.1.val ≠ 0 := by
      intro h
      have he : q = (0, q.2) := Prod.ext (Subtype.ext h) rfl
      exact hK ⟨q.2, ((tubeNeighborhood p hp).apply_zero q.2).symm.trans (congrArg (tube p hp) he).symm⟩
    exact ⟨(⟨q.1.val, mem_ball_zero_iff.mpr hq.1, hn⟩, ⟨q.2, hq.2⟩),
      congrArg (tube p hp) (Prod.ext (Subtype.ext rfl) rfl)⟩

/-- The selected local region with the actual companion curve removed. -/
abbrev PuncturedRegion (p : ℕ) (hp : Odd p) := ↥(region p hp \ range (companionKnot p hp))

/-- The exact original selected tube coordinates on the punctured local region. -/
def localChart (p : ℕ) (hp : Odd p) : Disc × Arc ≃ₜ PuncturedRegion p hp :=
  (coordinateIn_embedding p hp).toHomeomorph.trans (Homeomorph.setCongr (coordinateIn_range p hp))

/-- Inclusion of the punctured local region into the actual companion complement. -/
def includeLocal (p : ℕ) (hp : Odd p) :
    C(PuncturedRegion p hp, ↥((range (companionKnot p hp))ᶜ)) :=
  ContinuousMap.inclusion (sdiff_subset_compl _ _)

/-- The local region's basepoint on the marked selected peripheral meridian. -/
def localBase (p : ℕ) (hp : Odd p) : PuncturedRegion p hp :=
  localChart p hp (puncturedDiscBasepoint, arcBase)

private def discEquiv (p : ℕ) (hp : Odd p) : ContinuousMap.HomotopyEquiv Disc (PuncturedRegion p hp) :=
  (ContinuousMap.HomotopyEquiv.prodContractibleAt Disc arcBase).trans (localChart p hp).toHomotopyEquiv

/-- The positive half-radius meridian in the selected punctured tube. -/
def localMeridian (p : ℕ) (hp : Odd p) : Path (localBase p hp) (localBase p hp) :=
  puncturedDiscCircle.map (discEquiv p hp).continuous

theorem puncturedRegion_pathConnected (p : ℕ) (hp : Odd p) :
    PathConnectedSpace (PuncturedRegion p hp) := by
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have hsmall : sphere (0 : ℂ) (1 / 2) ⊆ ball 0 1 := sphere_subset_ball (by norm_num)
  let e := ((convex_ball (0 : ℂ) 1).starConvex (mem_ball_self one_pos)).sphereHomotopyEquiv hpos hsmall
  let _ : PathConnectedSpace Disc :=
    ((sphereCircleHomeomorph 0 hpos).symm.toHomotopyEquiv.trans e).pathConnectedSpace
  exact (discEquiv p hp).pathConnectedSpace

/-- This circle traces exactly the selected peripheral meridian in the round sphere. -/
theorem localMeridian_coe (p : ℕ) (hp : Odd p) (t : unitInterval) :
    (localMeridian p hp t : CompanionSphere) =
      ((companionTube (companionKnot p hp)).torusInComplement (Circle.expLoop t, 1) : CompanionSphere) := by
  rw [NormalCompanionTube.torusInComplement]
  change tube p hp (inSolid (puncturedDiscCircle t, arcBase)) =
    (((companionTube (companionKnot p hp)).collaredTube_isNeighborhood.exteriorFrontierHomeomorph
      (Circle.expLoop t, 1)) : CompanionSphere)
  rw [IsSolidTorusNeighborhood.coe_exteriorFrontierHomeomorph_apply]
  apply congrArg (tube p hp)
  apply Prod.ext
  · apply Subtype.ext
    rw [SolidTorus.coe_halve_fst]
    change (puncturedDiscCircle t : ℂ) = (2⁻¹ : ℝ) • (Circle.expLoop t : ℂ)
    rw [coe_puncturedDiscCircle_apply, Circle.expLoop_apply, Circle.coe_exp, Complex.real_smul]
    simp [circleMap, one_div, Complex.ofReal_inv]
  · rfl

theorem localBase_in_coreComplement (p : ℕ) (hp : Odd p) :
    includeLocal p hp (localBase p hp) =
      (companionTube (companionKnot p hp)).torusInComplement (1, 1) := by
  apply Subtype.ext
  change (localBase p hp : CompanionSphere) = _
  simpa only [Path.source] using localMeridian_coe p hp 0

/-- Every local based class is a power of the actual positive peripheral meridian. -/
theorem localMeridian_generates (p : ℕ) (hp : Odd p)
    (γ : FundamentalGroup (PuncturedRegion p hp) (localBase p hp)) :
    ∃ n : ℤ, γ = (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (localMeridian p hp))) ^ n := by
  obtain ⟨q, rfl⟩ := ((discEquiv p hp).fundamentalGroup_map_bijective puncturedDiscBasepoint).2 γ
  have hq : q ∈ Subgroup.zpowers (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk puncturedDiscCircle)) := by
    rw [zpowers_puncturedDiscCircle_eq_top]
    exact Subgroup.mem_top _
  obtain ⟨n, hn⟩ := hq
  refine ⟨n, ?_⟩
  rw [← hn, map_zpow]
  exact congrArg (· ^ n) (FundamentalGroup.map_fromPath
    (discEquiv p hp).toFun puncturedDiscBasepoint puncturedDiscCircle)

end ExoticS4.KnotBar.Satellite.CompanionTubeLocal
