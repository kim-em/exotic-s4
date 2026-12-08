import ExoticS4.Paper.Manifold.SeamBarAttachment

/-!
# Compact double of a marked knot-bar factor

Reflect the open genus-two collar to join two copies of a marked bar factor. The closed
outward rays force the identifying graph to be closed. The two compact cores, together
with the common zero slice, cover the double (X l.618–623, 857–869).
-/

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.CollaredGenusTwoEnd

noncomputable section

variable (H : CollaredGenusTwoEnd)

private def reflect : (H.boundary.carrier × ℝ) ≃ₜ (H.boundary.carrier × ℝ) :=
  (Homeomorph.refl H.boundary.carrier).prodCongr (Homeomorph.neg ℝ)

/-- Swap the two inward directions at the zero slice of the marked collar. -/
def doubleGlue : OpenPartialHomeomorph H.carrier H.carrier :=
  H.collar.symm.trans ((reflect H).toOpenPartialHomeomorph.trans H.collar)

@[simp] theorem doubleGlue_source : (H.doubleGlue).source = H.collar.target := by
  simp [doubleGlue, H.collar_source]

private theorem doubleGlue_symm : H.doubleGlue.symm = H.doubleGlue := by
  have hr : (reflect H).symm = reflect H := by ext ⟨x, t⟩ <;> rfl
  simp only [doubleGlue, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc,
    ← Homeomorph.symm_toOpenPartialHomeomorph, hr]

private theorem doubleGlue_target : H.doubleGlue.target = H.doubleGlue.source :=
  congrArg (fun e : OpenPartialHomeomorph H.carrier H.carrier ↦ e.source) (doubleGlue_symm H)

private theorem collar_source_mem (p : H.boundary.carrier × ℝ) : p ∈ H.collar.source := by
  rw [H.collar_source]; exact mem_univ _

/-- In the marked collar, the gluing preserves the boundary point and reverses the height. -/
theorem doubleGlue_apply_collar (p : H.boundary.carrier × ℝ) :
    H.doubleGlue (H.collar p) = H.collar (p.1, -p.2) := by
  change H.collar (reflect H (H.collar.symm (H.collar p))) = _
  rw [H.collar.left_inv (collar_source_mem H p)]
  rfl

/-- The double has two open copies of the given end. -/
abbrev Double := OpenGlue H.doubleGlue

private def nonnegativeCollar : Set H.carrier :=
  H.collar '' {p | 0 ≤ p.2}

private theorem nonnegativeCollar_subset : H.nonnegativeCollar ⊆ H.doubleGlue.source := by
  rintro _ ⟨p, -, rfl⟩
  rw [H.doubleGlue_source]
  exact H.collar.map_source (collar_source_mem H p)

private theorem isClosed_graph_nonnegative (h : H.IsClosedRays) :
    IsClosed {p : H.carrier × H.carrier | p.1 ∈ H.nonnegativeCollar ∧ H.doubleGlue p.1 = p.2} := by
  let f : H.nonnegativeCollar → H.carrier := fun x ↦ H.doubleGlue x.val
  have hf : Continuous f :=
    H.doubleGlue.continuousOn.comp_continuous continuous_subtypeVal
      (fun x ↦ nonnegativeCollar_subset H x.property)
  let ι : H.nonnegativeCollar × H.carrier → H.carrier × H.carrier := Prod.map Subtype.val id
  have hι : IsClosedEmbedding ι := (h 0 le_rfl).isClosedEmbedding_subtypeVal.prodMap
    (Homeomorph.refl H.carrier).isClosedEmbedding
  convert hι.isClosedMap _ hf.isClosed_graph using 1
  ext ⟨x, y⟩
  constructor
  · rintro ⟨hx, hxy⟩
    exact ⟨(⟨x, hx⟩, y), hxy, rfl⟩
  · rintro ⟨⟨x, y⟩, hxy, he⟩
    rw [← he]
    exact ⟨x.property, hxy⟩

/-- On each closed half of the identifying graph, its nonnegative coordinate determines
the other coordinate continuously. -/
theorem isClosed_graph_doubleGlue (h : H.IsClosedRays) : IsClosed (OpenGlue.graph H.doubleGlue) := by
  let G : Set (H.carrier × H.carrier) :=
    {p | p.1 ∈ H.nonnegativeCollar ∧ H.doubleGlue p.1 = p.2}
  have hg : IsClosed G := isClosed_graph_nonnegative H h
  have he : OpenGlue.graph H.doubleGlue = G ∪ Prod.swap ⁻¹' G := by
    ext ⟨x, y⟩
    change (x ∈ H.doubleGlue.source ∧ H.doubleGlue x = y) ↔
      (x ∈ H.nonnegativeCollar ∧ H.doubleGlue x = y) ∨
        (y ∈ H.nonnegativeCollar ∧ H.doubleGlue y = x)
    constructor
    · rintro ⟨hx, rfl⟩
      rw [H.doubleGlue_source, ← H.collar.image_source_eq_target, H.collar_source] at hx
      obtain ⟨p, -, rfl⟩ := hx
      rcases le_total 0 p.2 with hp | hp
      · exact .inl ⟨⟨p, hp, rfl⟩, rfl⟩
      · rw [doubleGlue_apply_collar]
        exact .inr ⟨⟨(p.1, -p.2), neg_nonneg.mpr hp, rfl⟩, by
          rw [doubleGlue_apply_collar]; simp⟩
    · rintro (⟨hx, hxy⟩ | ⟨hy, rfl⟩)
      · exact ⟨nonnegativeCollar_subset H hx, hxy⟩
      · have hy' := nonnegativeCollar_subset H hy
        exact ⟨doubleGlue_target H ▸ H.doubleGlue.map_source hy', by
          simpa only [doubleGlue_symm H] using H.doubleGlue.left_inv hy'⟩
  rw [he]
  exact hg.union (hg.preimage continuous_swap)

/-- Closed outward rays give a Hausdorff double. -/
theorem double_t2Space (h : H.IsClosedRays) : T2Space H.Double :=
  OpenGlue.t2Space (H.isClosed_graph_doubleGlue h)

private def doubleCore : Set H.carrier := H.core ∪ range (fun x ↦ H.collar (x, 0))

private theorem isCompact_doubleCore : IsCompact H.doubleCore :=
  H.compact_core.union (isCompact_range (H.continuous_collar.comp
    (continuous_id.prodMk continuous_const)))

private theorem reflect_mem_core (p : H.boundary.carrier × ℝ) (hp : 0 < p.2) :
    H.collar (p.1, -p.2) ∈ H.core := by
  have hc : H.collar (p.1, -p.2) ∈ H.core ∪ H.nonnegativeCollar := by
    rw [nonnegativeCollar, H.core_cover]; trivial
  refine hc.resolve_right ?_
  rintro ⟨q, hq, he⟩
  have he' := congrArg Prod.snd (H.isOpenEmbedding_collar.injective he)
  dsimp at he'
  exact (not_le_of_gt hp) (neg_nonneg.mp (he' ▸ hq))

private theorem core_or_reflected_core (x : H.carrier) :
    x ∈ H.doubleCore ∨ (x ∈ H.doubleGlue.source ∧ H.doubleGlue x ∈ H.doubleCore) := by
  have hx : x ∈ H.core ∪ H.nonnegativeCollar := by rw [nonnegativeCollar, H.core_cover]; trivial
  rcases hx with hx | ⟨⟨z, t⟩, ht, rfl⟩
  · exact .inl (.inl hx)
  · have ht' : 0 ≤ t := ht
    rcases eq_or_lt_of_le ht' with h | h
    · exact .inl (.inr ⟨z, by simp only [← h]⟩)
    · refine .inr ⟨nonnegativeCollar_subset H ⟨(z, t), ht, rfl⟩, .inl ?_⟩
      rw [doubleGlue_apply_collar]
      exact reflect_mem_core H (z, t) h

/-- The copies of the compact core and zero slice cover the double. -/
theorem double_compactSpace : CompactSpace H.Double := by
  apply OpenGlue.compactSpace (isCompact_doubleCore H) (isCompact_doubleCore H)
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨x | x, rfl⟩ := OpenGlue.mk_surjective (e := H.doubleGlue) x
  · rcases core_or_reflected_core H x with hx | ⟨hx, hx'⟩
    · exact .inl ⟨x, hx, rfl⟩
    · exact .inr ⟨H.doubleGlue x, hx', (OpenGlue.inl_eq_inr hx).symm⟩
  · rcases core_or_reflected_core H x with hx | ⟨hx, hx'⟩
    · exact .inr ⟨x, hx, rfl⟩
    · have hxt : x ∈ H.doubleGlue.target := (doubleGlue_target H).symm ▸ hx
      refine .inl ⟨H.doubleGlue x, hx', ?_⟩
      change OpenGlue.inl H.doubleGlue (H.doubleGlue x) = OpenGlue.inr H.doubleGlue x
      simpa only [doubleGlue_symm H] using (OpenGlue.inr_eq_inl hxt).symm

private theorem doubleGlue_smooth : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞
    H.doubleGlue H.doubleGlue.source := by
  rw [doubleGlue_source]
  have hr : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞
      (reflect H) := contMDiff_fst.prodMk contMDiff_snd.neg
  have hc : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ × ℝ) ∞ H.collar :=
    contMDiffOn_univ.mp (H.collar_source ▸ H.collar_smooth)
  exact (hc.comp hr).comp_contMDiffOn H.collar_symm_smooth

/-- The two open factors give the compact double a smooth atlas. -/
theorem double_isManifold :
    letI := OpenGlue.chartedSpace (H := ℂ × ℝ) H.doubleGlue
    IsManifold 𝓘(ℝ, ℂ × ℝ) ∞ H.Double :=
  OpenGlue.isManifold (doubleGlue_smooth H) (by
    simpa only [doubleGlue_symm H, doubleGlue_target H] using doubleGlue_smooth H)

end

end ExoticS4.KnotBar.CollaredGenusTwoEnd
