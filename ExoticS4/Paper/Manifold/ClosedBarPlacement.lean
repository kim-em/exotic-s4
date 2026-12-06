import ExoticS4.Paper.Manifold.BarHeegaard
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-! # Recognizing the compact image in a placed bar

X 649–656, 857–879. In a connected collared factor a compact image with frontier on
the zero slice and nonempty interior fills precisely the closed piece. The nonnegative collar ray
must be closed in the ambient factor, as it is for a proper outward collar.
-/

open Set Topology

namespace ExoticS4.KnotBar.CollaredGenusTwoEnd

variable (H : CollaredGenusTwoEnd) {K : Set H.carrier}

/-- Compact sets omit a positive level of any fixed collar line when the nonnegative
ray is closed (X 649–656). -/
private theorem misses_positive (b : H.boundary.carrier) (hK : IsCompact K)
    (hr : IsClosed (H.collar '' {q | 0 ≤ q.2})) :
    ∃ t : ℝ, 0 < t ∧ H.collar (b, t) ∉ K :=
  let ray := H.collar '' {q | 0 ≤ q.2}
  have ht : K ∩ ray ⊆ H.collar.target := fun _ ⟨_, q, _, e⟩ ↦
    e ▸ H.collar.map_source (H.collar_source ▸ mem_univ q)
  have hc := (hK.inter_right hr).image_of_continuousOn
    (continuous_snd.continuousOn.comp (H.collar.continuousOn_symm.mono ht) (mapsTo_univ _ _))
  let ⟨M, hM⟩ := hc.bddAbove
  let t := max M 0 + 1
  have hpos : 0 < t := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
  have hlarge : M < t := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
  ⟨t, hpos, fun hk ↦ hlarge.not_ge <| hM <|
    ⟨H.collar (b, t), ⟨hk, (show H.collar (b, t) ∈ ray from ⟨(b, t), hpos.le, rfl⟩)⟩,
      congrArg Prod.snd (H.collar.left_inv (H.collar_source ▸ mem_univ (b, t)))⟩⟩

/-- Each connected collar interval missing zero lies on just one side of a closed
image whose frontier is confined to the marked boundary (X 649–656). -/
private theorem collar_side (hc : IsClosed K) (hf : frontier K ⊆ range H.boundaryMap)
    {J : Set ℝ} (hJ : IsPreconnected J) (hz : 0 ∉ J) :
    H.collar '' (univ ×ˢ J) ⊆ interior K ∨ H.collar '' (univ ×ˢ J) ⊆ Kᶜ :=
  have hconn := (isPreconnected_univ.prod hJ).image _ H.continuous_collar.continuousOn
  have hn (q : H.boundary.carrier × ℝ) (hq : q.2 ∈ J) : H.collar q ∉ frontier K :=
    fun h ↦ let ⟨b, e⟩ := hf h
            have eq : q.2 = 0 := (congrArg Prod.snd (H.isOpenEmbedding_collar.injective
              (show H.collar (b, 0) = H.collar q from e))).symm
            hz (eq ▸ hq)
  hconn.subset_or_subset isOpen_interior hc.isOpen_compl
    (Set.disjoint_left.mpr fun _ h hk ↦ hk (interior_subset h))
    (fun _ ⟨q, hq, e⟩ ↦ e ▸
      (Classical.em (H.collar q ∈ K)).elim
        (fun hk ↦ Or.inl ((mem_interior_iff_notMem_frontier hk).2 (hn q hq.2))) Or.inr)

private theorem outward_subset_compl (hK : IsCompact K)
    (hr : IsClosed (H.collar '' {q | 0 ≤ q.2}))
    (hf : frontier K ⊆ range H.boundaryMap) :
    H.collar '' (univ ×ˢ Ioi (0 : ℝ)) ⊆ Kᶜ :=
  let b := H.boundary.cuff 0 1
  let ⟨t, ht, he⟩ := H.misses_positive b hK hr
  (H.collar_side hK.isClosed hf (J := Ioi 0) isPreconnected_Ioi (lt_irrefl (0 : ℝ))).resolve_left
    (fun h ↦ he (interior_subset (h ⟨(b, t), ⟨mem_univ _, ht⟩, rfl⟩)))

/-- A compact candidate with frontier on the marked zero slice is the specified
closed piece as soon as it contains one negative collar point (X 649–656, 857–867).
This tests the image in the ambient factor of the chosen cut. -/
private theorem eq_closedPiece_of_inward (hK : IsCompact K)
    (hr : IsClosed (H.collar '' {q | 0 ≤ q.2}))
    (hf : frontier K ⊆ range H.boundaryMap)
    {b : H.boundary.carrier} {s : ℝ} (hs : s < 0) (hb : H.collar (b, s) ∈ K) :
    K = H.closedPiece :=
  have sides := H.collar_side hK.isClosed hf (J := Iio 0) isPreconnected_Iio (lt_irrefl (0 : ℝ))
  have neg := sides.resolve_right (fun h ↦ h ⟨(b, s), ⟨mem_univ _, hs⟩, rfl⟩ hb)
  have pos := H.outward_subset_compl hK hr hf
  have nonpos (c : H.boundary.carrier) {u : ℝ} (hu : u ≤ 0) : H.collar (c, u) ∈ K :=
    have hclosed := hK.isClosed.preimage
      (H.continuous_collar.comp (continuous_const.prodMk continuous_id))
    have hsub : Iio (0 : ℝ) ⊆ (fun v ↦ H.collar (c, v)) ⁻¹' K :=
      fun v hv ↦ (interior_subset (s := K)) (neg ⟨(c, v), ⟨mem_univ _, hv⟩, rfl⟩)
    hclosed.closure_subset_iff.mpr hsub ((closure_Iio (0 : ℝ)).symm ▸ hu)
  let ray := H.collar '' {q | 0 ≤ q.2}
  have atFrontier {x : H.carrier} (hx : x ∈ frontier K) : x ∈ range H.collar :=
    let ⟨c, e⟩ := hf hx
    ⟨(c, 0), e⟩
  have hopen : K ∪ ray = interior K ∪ range H.collar :=
    Subset.antisymm
      (fun x hx ↦ hx.elim (fun hk ↦
        (Classical.em (x ∈ frontier K)).elim (fun h ↦ Or.inr (atFrontier h))
          (fun h ↦ Or.inl ((mem_interior_iff_notMem_frontier hk).2 h)))
        (fun h ↦ Or.inr (image_subset_range _ _ h)))
      (fun _ hx ↦ hx.elim (fun h ↦ Or.inl (interior_subset h))
        (fun ⟨q, e⟩ ↦ e ▸ (le_total q.2 0).elim (fun h ↦ Or.inl (nonpos q.1 h))
          (fun h ↦ Or.inr ⟨q, h, rfl⟩)))
  have hfull : K ∪ ray = univ := IsClopen.eq_univ
    ⟨hK.isClosed.union hr, hopen ▸ isOpen_interior.union H.isOpenEmbedding_collar.isOpen_range⟩
    ⟨_, Or.inl hb⟩
  Subset.antisymm
    (fun _ hk ⟨q, hq, e⟩ ↦ pos ⟨q, ⟨mem_univ _, hq⟩, e⟩ hk)
    (fun x hx ↦ (show x ∈ K ∪ ray from hfull ▸ mem_univ x).elim id
      (fun ⟨q, _, e⟩ ↦ e ▸ nonpos q.1 (le_of_not_gt (fun h ↦ hx ⟨q, h, e⟩))))

/-- In a connected factor with closed outward ray, a compact image with nonempty
interior and frontier on the marked zero slice fills exactly the compact side
of the cut (X 649–656, 857–867). No sign choice at a point is needed. -/
theorem eq_closedPiece_of_frontier (hK : IsCompact K)
    (hr : IsClosed (H.collar '' {q | 0 ≤ q.2}))
    (hf : frontier K ⊆ range H.boundaryMap) (hi : (interior K).Nonempty) :
    K = H.closedPiece :=
  have pos := H.outward_subset_compl hK hr hf
  have out (c : H.boundary.carrier) {u : ℝ} (hu : 0 ≤ u) : H.collar (c, u) ∉ interior K :=
    have hclosed := isOpen_interior.isClosed_compl.preimage
      (H.continuous_collar.comp (continuous_const.prodMk continuous_id))
    have hsub : Ioi (0 : ℝ) ⊆ (fun v ↦ H.collar (c, v)) ⁻¹' (interior K)ᶜ :=
      fun v hv hk ↦ pos ⟨(c, v), ⟨mem_univ _, hv⟩, rfl⟩ (interior_subset hk)
    hclosed.closure_subset_iff.mpr hsub ((closure_Ioi (0 : ℝ)).symm ▸ hu)
  have hproper : interior K ≠ univ := fun e ↦
    out (H.boundary.cuff 0 1) le_rfl (e ▸ mem_univ _)
  let ⟨x, hx⟩ := nonempty_frontier_iff.mpr ⟨hi, hproper⟩
  let ⟨b, eb⟩ := hf (frontier_interior_subset hx)
  have hm : x ∈ range H.collar := ⟨(b, 0), eb⟩
  let ⟨_, ⟨⟨c, t⟩, rfl⟩, hk⟩ := mem_closure_iff.mp (frontier_subset_closure hx)
    _ H.isOpenEmbedding_collar.isOpen_range hm
  H.eq_closedPiece_of_inward hK hr hf (lt_of_not_ge fun h ↦ out c h hk) (interior_subset hk)

/-- Recognition from the source boundary (X 649–656, 857–867). For a compact
candidate with a nonempty three-dimensional charted part, it suffices to place the
remaining points on the zero slice. Invariance of domain supplies the interior
and frontier tests; no surjectivity or smoothness is assumed of the placement. -/
theorem range_eq_closedPiece_of_boundary {D : Type*} [TopologicalSpace D] [CompactSpace D]
    (U : Set D) [Nonempty U] [ChartedSpace (ℂ × ℝ) U]
    (f : C(D, H.carrier)) (hf : Function.Injective f)
    (hr : IsClosed (H.collar '' {q | 0 ≤ q.2})) (hb : MapsTo f Uᶜ (range H.boundaryMap)) :
    range f = H.closedPiece :=
  let g : U → H.carrier := fun x ↦ f x.val
  have hg := (f.continuous.comp continuous_subtypeVal).isOpenEmbedding_of_injective
    (E := ℂ × ℝ) (F := ℂ × ℝ) (f := g) (hf.comp Subtype.val_injective) rfl
  have hint : range g ⊆ interior (range f) :=
    interior_maximal (fun _ ⟨x, e⟩ ↦ ⟨x.val, e⟩) hg.isOpen_range
  have hc := isCompact_range f.continuous
  have front {y} (hy : y ∈ frontier (range f)) : y ∈ range H.boundaryMap :=
    let ⟨x, e⟩ := hc.isClosed.frontier_subset hy
    e ▸ hb (fun hu ↦ hy.2 (hint ⟨⟨x, hu⟩, e⟩))
  H.eq_closedPiece_of_frontier hc hr (fun _ ↦ front) ((range_nonempty g).mono hint)

end ExoticS4.KnotBar.CollaredGenusTwoEnd

namespace ExoticS4.KnotBar.BarHeegaardSplitting

/-- The positive side of the surgery-compatible splitting misses the whole original
boundary (X 1445–1455). In particular the strip co-core with its feet still on
the strand annuli must be moved before it can be one of the positive disks. -/
theorem positive_disjoint_boundary {H : CollaredGenusTwoEnd} {g : ℕ}
    (S : BarHeegaardSplitting H g) : Disjoint S.positive (range H.boundaryMap) :=
  Set.disjoint_left.mpr fun x hx hb ↦
    have hi := S.surface.range_subset (S.meets ▸ (show x ∈ S.positive ∩ S.negative from
      ⟨hx, S.boundary_negative hb⟩))
    let ⟨b, e⟩ := hb
    have hclosed := (isOpen_interior (s := H.closedPiece)).isClosed_compl.preimage
      (H.continuous_collar.comp (continuous_const.prodMk continuous_id))
    have hsub : Ioi (0 : ℝ) ⊆ (fun t ↦ H.collar (b, t)) ⁻¹' (interior H.closedPiece)ᶜ :=
      fun t ht hk ↦ interior_subset hk ⟨(b, t), ht, rfl⟩
    have hz := hclosed.closure_subset_iff.mpr hsub
      (show (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) from (closure_Ioi (0 : ℝ)).symm ▸ (le_refl (0 : ℝ)))
    hz (show H.boundaryMap b ∈ interior H.closedPiece from e.symm ▸ hi)

end ExoticS4.KnotBar.BarHeegaardSplitting
