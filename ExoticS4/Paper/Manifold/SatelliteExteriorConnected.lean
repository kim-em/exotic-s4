import ExoticS4.Paper.Manifold.MarkedSatelliteGluing
import Mathlib.Topology.Subpath

/-!
# Path-connected compact exteriors in the marked satellite construction

The frontier of each removed open solid torus is the actual tube's boundary torus.
Reroute a path between its first and last encounters with the tube through this
frontier. This gives path-connectedness of both compact exteriors and hence of their
gluing along the marked crossing torus (X l.947–961).
-/

open Set Filter Topology Metric TauCeti
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite

private theorem isPathConnected_diff_of_frontier {X : Type*} [TopologicalSpace X]
    {U D : Set X} (hU : IsPathConnected U) (hD : IsOpen D)
    (hF : IsPathConnected (frontier D)) (hFU : frontier D ⊆ U) :
    IsPathConnected (U \ D) := by
  have hsub : frontier D ⊆ U \ D := fun x hx ↦ ⟨hFU hx, fun h ↦ hx.2 (hD.interior_eq.symm ▸ h)⟩
  refine isPathConnected_iff.mpr ⟨hF.nonempty.mono hsub, ?_⟩
  intro x hx y hy
  obtain ⟨γ,hγ⟩ := hU.joinedIn x hx.1 y hy.1
  let times := γ ⁻¹' D
  by_cases htimes : times.Nonempty
  · let a := sInf times
    let b := sSup times
    have hmin (t : I) (ht : t ∈ times) : a ≤ t := csInf_le ⟨0,fun _ _ ↦ bot_le⟩ ht
    have hmax (t : I) (ht : t ∈ times) : t ≤ b := le_csSup ⟨1,fun _ _ ↦ le_top⟩ ht
    have hopen := hD.preimage γ.continuous
    have ha : a ∉ times := by
      intro ha
      have ha0 : (0 : I) < a := bot_lt_iff_ne_bot.mpr fun h ↦ by
        have hmem : γ 0 ∈ D := by
          change γ a ∈ D at ha
          rwa [show a = 0 from h] at ha
        exact hx.2 (γ.source ▸ hmem)
      let _ := nhdsLT_neBot_of_exists_lt ⟨0,ha0⟩
      have hn : ∀ᶠ t in 𝓝[<] a, t ∈ times := nhdsWithin_le_nhds (hopen.mem_nhds ha)
      obtain ⟨t,ht,hta⟩ := (hn.and self_mem_nhdsWithin).exists
      exact (not_lt_of_ge (hmin t ht)) hta
    have hb : b ∉ times := by
      intro hb
      have hb1 : b < (1 : I) := lt_top_iff_ne_top.mpr fun h ↦ by
        have hmem : γ 1 ∈ D := by
          change γ b ∈ D at hb
          rwa [show b = 1 from h] at hb
        exact hy.2 (γ.target ▸ hmem)
      let _ := nhdsGT_neBot_of_exists_gt ⟨1,hb1⟩
      have hn : ∀ᶠ t in 𝓝[>] b, t ∈ times := nhdsWithin_le_nhds (hopen.mem_nhds hb)
      obtain ⟨t,ht,hbt⟩ := (hn.and self_mem_nhdsWithin).exists
      exact (not_lt_of_ge (hmax t ht)) hbt
    have hcl (t : I) (ht : t ∈ closure times) : γ t ∈ closure D :=
      closure_mono (image_preimage_subset _ _)
        (image_closure_subset_closure_image γ.continuous (mem_image_of_mem _ ht))
    have habdry : γ a ∈ frontier D := by
      rw [frontier, hD.interior_eq]
      exact ⟨hcl a (csInf_mem_closure htimes ⟨0,fun _ _ ↦ bot_le⟩), ha⟩
    have hbbdry : γ b ∈ frontier D := by
      rw [frontier, hD.interior_eq]
      exact ⟨hcl b (csSup_mem_closure htimes ⟨1,fun _ _ ↦ le_top⟩), hb⟩
    have hfirst : JoinedIn (U \ D) (γ 0) (γ a) := by
      refine ⟨γ.subpath 0 a, fun t ↦ ?_⟩
      have ht := mem_range_self t (f := γ.subpath 0 a)
      rw [γ.range_subpath_of_le 0 a bot_le] at ht
      obtain ⟨u,hu,he⟩ := ht
      rw [← he]
      exact ⟨hγ u, fun h ↦ ha (le_antisymm hu.2 (hmin u h) ▸ h)⟩
    have hlast : JoinedIn (U \ D) (γ b) (γ 1) := by
      refine ⟨γ.subpath b 1, fun t ↦ ?_⟩
      have ht := mem_range_self t (f := γ.subpath b 1)
      rw [γ.range_subpath_of_le b 1 le_top] at ht
      obtain ⟨u,hu,he⟩ := ht
      rw [← he]
      exact ⟨hγ u, fun h ↦ hb (le_antisymm (hmax u h) hu.1 ▸ h)⟩
    simpa only [γ.source, γ.target] using
      (hfirst.trans ((hF.joinedIn _ habdry _ hbbdry).mono hsub)).trans hlast
  · exact ⟨γ, fun t ↦ ⟨hγ t, fun ht ↦ htimes ⟨t,ht⟩⟩⟩

private def openTubeImage {X : Type*} (Φ : SolidTorus → X) : Set X :=
  Φ '' {q : SolidTorus | ‖(q.1 : ℂ)‖ < 1}

private theorem tubeFrontier_pathConnected {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : Circle → X} {Φ : SolidTorus → X} (h : IsSolidTorusNeighborhood f Φ) :
    IsPathConnected (frontier (openTubeImage Φ)) := by
  rw [openTubeImage, h.frontier_image]
  exact isPathConnected_range h.isEmbedding_comp_boundaryInclusion.continuous

private theorem sphereThree_pathConnected : PathConnectedSpace CompanionSphere :=
  isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by norm_num [finrank_euclideanSpace_fin]))
      (0 : EuclideanSpace ℝ (Fin 4)) zero_le_one)

/-- The compact two-component link exterior in the chosen half-radius tubes is path connected. -/
theorem _root_.ExoticS4.KnotBar.FourPlat.exterior_pathConnected :
    PathConnectedSpace FourPlat.Exterior := by
  let _ := sphereThree_pathConnected
  let Φ (i : Fin 2) := FourPlat.tubes i ∘ SolidTorus.halve
  let h := FourPlat.tubes_isNeighborhood.comp_halve
  have h0 := isPathConnected_diff_of_frontier (isPathConnected_univ (X := CompanionSphere))
    (h.neighborhood 0).isOpen_image (tubeFrontier_pathConnected (h.neighborhood 0)) (subset_univ _)
  have h10 : frontier (openTubeImage (Φ 1)) ⊆ univ \ openTubeImage (Φ 0) := by
    rw [openTubeImage, (h.neighborhood 1).frontier_image]
    rintro z ⟨q,rfl⟩
    refine ⟨mem_univ _, ?_⟩
    rintro ⟨v,-,hv⟩
    exact (h.pairwiseDisjoint_range (by decide : (0 : Fin 2) ≠ 1)).ne_of_mem
      (mem_range_self v) (mem_range_self (SolidTorus.boundaryInclusion q)) hv
  have h1 := isPathConnected_diff_of_frontier h0 (h.neighborhood 1).isOpen_image
    (tubeFrontier_pathConnected (h.neighborhood 1)) h10
  apply isPathConnected_iff_pathConnectedSpace.mp
  change IsPathConnected (linkExterior Φ)
  have he : linkExterior Φ = (univ \ openTubeImage (Φ 0)) \ openTubeImage (Φ 1) := by
    ext z
    simp [linkExterior_def, knotExterior, openTubeImage, Fin.forall_fin_two]
  exact he.symm ▸ h1

namespace MarkedSatellite

variable (p : ℕ) (hp : Odd p)

/-- The companion exterior in its chosen collared solid torus is path connected. -/
theorem companion_pathConnected : PathConnectedSpace (Companion p hp) := by
  let _ := sphereThree_pathConnected
  let h := (companionTube (companionKnot p hp)).collaredTube_isNeighborhood
  have hc := isPathConnected_diff_of_frontier (isPathConnected_univ (X := CompanionSphere))
    h.isOpen_image (tubeFrontier_pathConnected h) (subset_univ _)
  apply isPathConnected_iff_pathConnectedSpace.mp
  simpa [knotExterior, sdiff_eq] using hc

/-- The actual satellite exterior is path connected through the common crossing torus. -/
theorem exterior_pathConnected : PathConnectedSpace (Exterior p hp) := by
  let _ := FourPlat.exterior_pathConnected
  let _ := companion_pathConnected p hp
  have hL := isPathConnected_range (fromLink p hp).hom.continuous
  have hR := isPathConnected_range (fromCompanion p hp).hom.continuous
  have he := identify p hp (1,1)
  have hmeet : (range (fromLink p hp) ∩ range (fromCompanion p hp)).Nonempty :=
    ⟨_, mem_range_self _, ⟨_, he.symm⟩⟩
  exact pathConnectedSpace_iff_univ.mpr ((covers p hp) ▸ hL.union hR hmeet)

end MarkedSatellite

end ExoticS4.KnotBar.Satellite
