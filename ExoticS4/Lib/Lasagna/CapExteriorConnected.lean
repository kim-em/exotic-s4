module

public import ExoticS4.Lib.Lasagna.CapNormalMeridian
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Paths in the complement of the polygon caps

Deleting a closed unit torus-disk from a connected open set containing its
whole chart leaves it connected. The chart meets the new exterior in a torus
times a connected normal annulus. Induction applies to the disjoint charts,
and local path connectedness of the ambient manifold gives paths (X 816–856).
-/

@[expose] public section

namespace ExoticS4.TorusCap

open Set Metric

private theorem preconnected_of_open_union {Y : Type*} [TopologicalSpace Y] {U V : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (huv : IsPreconnected (U ∪ V))
    (hi : IsPreconnected (U ∩ V)) : IsPreconnected U := by
  intro A B hA hB hcover hUA hUB
  by_contra hn
  have hd : Disjoint (U ∩ A) (U ∩ B) := by
    refine disjoint_left.mpr fun x hx hy ↦ hn ⟨x, hx.1, hx.2, hy.2⟩
  have hsub : U ∩ V ⊆ (U ∩ A) ∪ (U ∩ B) := by
    rintro x ⟨hx, -⟩
    exact (hcover hx).elim (fun ha ↦ .inl ⟨hx, ha⟩) (fun hb ↦ .inr ⟨hx, hb⟩)
  have extend {S T : Set Y} (hS : IsOpen S) (hT : IsOpen T) (hST : Disjoint S T)
      (hc : U ⊆ S ∪ T) (hs : S.Nonempty) (ht : T.Nonempty)
      (hSU : S ⊆ U) (hTU : T ⊆ U) (hVS : U ∩ V ⊆ S) : False := by
    have hc' : U ∪ V ⊆ (S ∪ V) ∪ T := by
      intro x hx
      rcases hx with hx | hx
      · exact (hc hx).elim (fun hs ↦ .inl (.inl hs)) .inr
      · exact .inl (.inr hx)
    obtain ⟨x, hx⟩ := ht
    obtain ⟨y, hyS⟩ := hs
    obtain ⟨z, -, hz, hzT⟩ := huv (S ∪ V) T (hS.union hV) hT hc'
      ⟨y, .inl (hSU hyS), .inl hyS⟩ ⟨x, .inl (hTU hx), hx⟩
    exact disjoint_left.mp hST (hz.elim id fun hzV ↦ hVS ⟨hTU hzT, hzV⟩) hzT
  rcases hi.subset_or_subset (hU.inter hA) (hU.inter hB) hd hsub with h | h
  · exact extend (hU.inter hA) (hU.inter hB) hd
      (fun x hx ↦ (hcover hx).elim (fun ha ↦ .inl ⟨hx, ha⟩) (fun hb ↦ .inr ⟨hx, hb⟩))
      hUA hUB inter_subset_left inter_subset_left h
  · exact extend (hU.inter hB) (hU.inter hA) hd.symm
      (fun x hx ↦ (hcover hx).elim (fun ha ↦ .inr ⟨hx, ha⟩) (fun hb ↦ .inl ⟨hx, hb⟩))
      hUB hUA inter_subset_left inter_subset_left h

private theorem connected_normal_annulus : IsConnected {v : E2 | 1 < ‖v‖} := by
  let S := sphere (0 : E2) 1
  have hs : IsConnected S := isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by simp [E2])) 0 zero_le_one
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hs
  let : ConnectedSpace (Ioi (1 : ℝ)) := isConnected_iff_connectedSpace.mp isConnected_Ioi
  let f (z : S × Ioi (1 : ℝ)) : E2 := z.2.val • z.1.val
  have hr : range f = {v : E2 | 1 < ‖v‖} := by
    ext v
    constructor
    · rintro ⟨⟨u, r⟩, rfl⟩
      have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      have hr : 1 < (r : ℝ) := r.property
      simpa [f, norm_smul, hu, Real.norm_of_nonneg (zero_le_one.trans hr.le)] using hr
    · intro hv
      have hv' : 1 < ‖v‖ := hv
      have hpos : 0 < ‖v‖ := zero_lt_one.trans hv'
      refine ⟨⟨⟨‖v‖⁻¹ • v, ?_⟩, ⟨‖v‖, hv'⟩⟩, ?_⟩
      · apply mem_sphere_zero_iff_norm.mpr
        simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), hpos.ne']
      · simp [f, smul_smul, hpos.ne']
  rw [← hr]
  exact isConnected_range (by dsimp [f]; fun_prop)

variable {X : ClosedSmooth4}

private def unitDiskImage (C : TorusCap X) : Set X := C.ι '' {p | ‖p.2‖ ≤ 1}

private theorem isClosed_unitDiskImage (C : TorusCap X) : IsClosed (unitDiskImage C) := by
  have h : IsCompact ((univ : Set (Circle × Circle)) ×ˢ closedBall (0 : E2) 1) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have he : ((univ : Set (Circle × Circle)) ×ˢ closedBall (0 : E2) 1) = {p | ‖p.2‖ ≤ 1} := by
    ext p
    simp [Metric.mem_closedBall]
  rw [he] at h
  exact (h.image C.smooth.continuous).isClosed

private theorem connected_remove_cap (C : TorusCap X) {S : Set X}
    (ho : IsOpen S) (hs : IsConnected S) (hCS : range C.ι ⊆ S) :
    IsConnected (S \ unitDiskImage C) := by
  let U := S \ unitDiskImage C
  let V := range C.ι
  have hUV : U ∪ V = S := by
    ext x
    constructor
    · exact fun h ↦ h.elim And.left (fun hV ↦ hCS hV)
    · intro hx
      by_cases hD : x ∈ unitDiskImage C
      · obtain ⟨p, -, rfl⟩ := hD
        exact .inr ⟨p, rfl⟩
      · exact .inl ⟨hx, hD⟩
  have hchart : U ∩ V = C.ι '' ((univ : Set (Circle × Circle)) ×ˢ {v : E2 | 1 < ‖v‖}) := by
    ext x
    constructor
    · rintro ⟨hU, ⟨p, rfl⟩⟩
      refine ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩
      change 1 < ‖p.2‖
      exact lt_of_not_ge (fun h ↦ hU.2 ⟨p, h, rfl⟩)
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      refine ⟨⟨hCS ⟨p, rfl⟩, ?_⟩, ⟨p, rfl⟩⟩
      rintro ⟨q, hq, he⟩
      change 1 < ‖p.2‖ at hp
      change ‖q.2‖ ≤ 1 at hq
      obtain rfl := C.injective he
      exact (not_le_of_gt hp) hq
  have hi : IsConnected (U ∩ V) := by
    rw [hchart]
    exact (isConnected_univ.prod connected_normal_annulus).image C.ι C.smooth.continuous.continuousOn
  have hconn : IsPreconnected (U ∪ V) := by
    rw [hUV]
    exact hs.isPreconnected
  exact ⟨hi.nonempty.mono inter_subset_left, preconnected_of_open_union
    (ho.sdiff (isClosed_unitDiskImage C)) C.isOpenEmbedding.isOpen_range
    hconn hi.isPreconnected⟩

/-- The common exterior of a finite family of disjoint torus-cap charts is path connected. -/
theorem exterior_pathConnectedSpace {ι : Type*} [Finite ι] (cap : ι → TorusCap X)
    (disj : ∀ i j, i ≠ j → Disjoint (range (cap i).ι) (range (cap j).ι)) :
    PathConnectedSpace (exterior cap) := by
  classical
  let := Fintype.ofFinite ι
  let U (s : Finset ι) := (⋃ i ∈ s, unitDiskImage (cap i))ᶜ
  have H (s : Finset ι) : IsOpen (U s) ∧ IsConnected (U s) := by
    induction s using Finset.induction_on with
    | empty => simpa [U] using (show IsOpen (univ : Set X) ∧ IsConnected univ from
        ⟨isOpen_univ, isConnected_univ⟩)
    | @insert i s hi ih =>
      have he : U (insert i s) = U s \ unitDiskImage (cap i) := by
        ext x
        simp [U, and_comm]
      rw [he]
      refine ⟨ih.1.sdiff (isClosed_unitDiskImage _), connected_remove_cap _ ih.1 ih.2 ?_⟩
      intro x hx hbad
      obtain ⟨j, hj, p, -, he⟩ := mem_iUnion₂.mp hbad
      exact disjoint_left.mp (disj i j fun hij ↦ hi (hij ▸ hj)) hx ⟨p, he⟩
  obtain ⟨ho, hc⟩ := H Finset.univ
  let : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E4 X
  apply isPathConnected_iff_pathConnectedSpace.mp
  simpa [U, unitDiskImage] using ho.isConnected_iff_isPathConnected.mp hc

end ExoticS4.TorusCap
