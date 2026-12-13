import ExoticS4.Paper.Manifold.ModelPantsEnds
import ExoticS4.Paper.Manifold.OpenGlueMap

/-! # A surface obtained by gluing finitely many pants

X 1489–1496 describes the boundary pants by their edge incidence. Given a
bijection of pants legs with the two sides of each cuff, this module constructs
the compact Hausdorff surface, disjoint full annular coordinates and the exact
complementary planar pants. No embedding into a three-manifold is asserted.
-/

open Set Topology Function
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar.ModelPants

open StandardMarking

section DisjointCharts

universe u

variable {ι : Type*} {X Y : Type u} [Nonempty ι] [TopologicalSpace X] [TopologicalSpace Y]

open Classical in
private noncomputable def sourceIndex (E : ι → OpenPartialHomeomorph X Y) (x : X) : ι :=
  if h : ∃ i, x ∈ (E i).source then h.choose else Classical.arbitrary ι

private theorem sourceIndex_eq (E : ι → OpenPartialHomeomorph X Y)
    (hE : Pairwise fun i j ↦ Disjoint (E i).source (E j).source)
    {i : ι} {x : X} (hx : x ∈ (E i).source) : sourceIndex E x = i := by
  classical
  let h : ∃ j, x ∈ (E j).source := ⟨i, hx⟩
  rw [sourceIndex, dite_eq_left h]
  by_contra hne
  exact disjoint_left.mp (hE hne) h.choose_spec hx

/-- Partial charts with pairwise disjoint sources and targets form one partial chart (X
  1489–1496). -/
private noncomputable def assemble (E : ι → OpenPartialHomeomorph X Y)
    (hS : Pairwise fun i j ↦ Disjoint (E i).source (E j).source)
    (hT : Pairwise fun i j ↦ Disjoint (E i).target (E j).target) :
    OpenPartialHomeomorph X Y where
  toFun x := E (sourceIndex E x) x
  invFun y := (E (sourceIndex (fun i ↦ (E i).symm) y)).symm y
  source := ⋃ i, (E i).source
  target := ⋃ i, (E i).target
  map_source' x hx := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [sourceIndex_eq E hS hi]
    exact mem_iUnion_of_mem i ((E i).map_source hi)
  map_target' y hy := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    rw [sourceIndex_eq (fun i ↦ (E i).symm) hT hi]
    exact mem_iUnion_of_mem i ((E i).map_target hi)
  left_inv' x hx := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [sourceIndex_eq E hS hi, sourceIndex_eq (fun i ↦ (E i).symm) hT ((E i).map_source hi)]
    exact (E i).left_inv hi
  right_inv' y hy := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    rw [sourceIndex_eq (fun i ↦ (E i).symm) hT hi, sourceIndex_eq E hS ((E i).map_target hi)]
    exact (E i).right_inv hi
  open_source := isOpen_iUnion fun i ↦ (E i).open_source
  open_target := isOpen_iUnion fun i ↦ (E i).open_target
  continuousOn_toFun := by
    rw [continuousOn_iUnion_iff_of_isOpen fun i ↦ (E i).open_source]
    exact fun i ↦ (E i).continuousOn.congr fun _ hx ↦ by rw [sourceIndex_eq E hS hx]
  continuousOn_invFun := by
    rw [continuousOn_iUnion_iff_of_isOpen fun i ↦ (E i).open_target]
    exact fun i ↦ (E i).symm.continuousOn.congr fun _ hy ↦ by
      rw [sourceIndex_eq (fun j ↦ (E j).symm) hT hy]

private theorem graph_assemble (E : ι → OpenPartialHomeomorph X Y) (hS hT) :
    OpenGlue.graph (assemble E hS hT) = ⋃ i, OpenGlue.graph (E i) := by
  ext ⟨x, y⟩
  simp only [OpenGlue.graph, mem_ofPred_eq, mem_iUnion]
  rw [show (assemble E hS hT).source = ⋃ i, (E i).source from rfl, mem_iUnion]
  change ((∃ i, x ∈ (E i).source) ∧ E (sourceIndex E x) x = y) ↔
    ∃ i, x ∈ (E i).source ∧ E i x = y
  constructor
  · rintro ⟨⟨i, hi⟩, he⟩
    exact ⟨i, hi, by rwa [sourceIndex_eq E hS hi] at he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨⟨i, hi⟩, by rwa [sourceIndex_eq E hS hi]⟩

end DisjointCharts

variable {m e : ℕ}
  (pairing : (Fin m × Fin 3) ≃ (Fin e × Bool))

/-- The disjoint union of the annular cuff coordinates (X 1489–1496). -/
abbrev CuffPieces (e : ℕ) := Σ _ : Fin e, Circle × ℝ

/-- The disjoint union of the planar pants coordinates (X 1489–1496). -/
abbrev PantsPieces (m : ℕ) := Σ _ : Fin m, planarPants

private noncomputable def cuffTag (j : Fin e) : OpenPartialHomeomorph (Circle × ℝ) (CuffPieces e) :=
  IsOpenEmbedding.toOpenPartialHomeomorph (Sigma.mk (β := fun _ : Fin e ↦ Circle × ℝ) j)
    (show IsOpenEmbedding (Sigma.mk (β := fun _ : Fin e ↦ Circle × ℝ) j) from
      IsOpenEmbedding.sigmaMk)

private noncomputable def pantsTag (i : Fin m) : OpenPartialHomeomorph planarPants (PantsPieces
    m) :=
  IsOpenEmbedding.toOpenPartialHomeomorph (Sigma.mk (β := fun _ : Fin m ↦ planarPants) i)
    (show IsOpenEmbedding (Sigma.mk (β := fun _ : Fin m ↦ planarPants) i) from
      IsOpenEmbedding.sigmaMk)

private noncomputable def legChart (ir : Fin m × Fin 3) :
    OpenPartialHomeomorph (CuffPieces e) (PantsPieces m) :=
  ((cuffTag ((pairing ir).1)).symm.trans (cuffToPants (pairing ir).2 ir.2)).trans (pantsTag ir.1)

private theorem cuffTag_symm_mk (j : Fin e) (p : Circle × ℝ) :
    (cuffTag j).symm ⟨j, p⟩ = p :=
  IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _

private theorem pantsTag_symm_mk (i : Fin m) (z : planarPants) :
    (pantsTag i).symm ⟨i, z⟩ = z :=
  IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _

private theorem legChart_apply (ir : Fin m × Fin 3) (p : Circle × ℝ) :
    (legChart pairing) ir ⟨(pairing ir).1, p⟩ = ⟨ir.1, cuffToPants (pairing ir).2 ir.2 p⟩ := by
  change pantsTag ir.1 (cuffToPants (pairing ir).2 ir.2
    ((cuffTag ((pairing ir).1)).symm ⟨(pairing ir).1, p⟩)) = _
  rw [cuffTag_symm_mk]
  rfl

private theorem mem_legChart_source (ir : Fin m × Fin 3) (p : (CuffPieces e)) :
    p ∈ ((legChart pairing) ir).source ↔
      p.1 = (pairing ir).1 ∧ p.2 ∈ (cuffToPants (pairing ir).2 ir.2).source := by
  simp only [legChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    mem_inter_iff, mem_preimage]
  have hs : (pantsTag ir.1).source = univ :=
    IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have ht : (cuffTag ((pairing ir).1)).target =
      range (Sigma.mk (β := fun _ : Fin e ↦ Circle × ℝ) ((pairing ir).1)) :=
    IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  simp only [hs, ht, mem_univ, and_true]
  obtain ⟨j, q⟩ := p
  constructor
  · rintro ⟨⟨q', h⟩, hp⟩
    cases h
    exact ⟨rfl, by simpa only [cuffTag_symm_mk] using hp⟩
  · rintro ⟨rfl, hp⟩
    exact ⟨⟨q, rfl⟩, by simpa only [cuffTag_symm_mk] using hp⟩

private theorem mem_legChart_target (ir : Fin m × Fin 3) (z : (PantsPieces m)) :
    z ∈ ((legChart pairing) ir).target ↔
      z.1 = ir.1 ∧ z.2 ∈ (cuffToPants (pairing ir).2 ir.2).target := by
  simp only [legChart, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
    mem_inter_iff, mem_preimage]
  have hs : (cuffTag ((pairing ir).1)).source = univ :=
    IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have ht : (pantsTag ir.1).target =
      range (Sigma.mk (β := fun _ : Fin m ↦ planarPants) ir.1) :=
    IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
  simp only [hs, ht, mem_univ, and_true]
  obtain ⟨j, q⟩ := z
  constructor
  · rintro ⟨⟨q', h⟩, hz⟩
    cases h
    exact ⟨rfl, by simpa only [pantsTag_symm_mk] using hz⟩
  · rintro ⟨rfl, hz⟩
    exact ⟨⟨q, rfl⟩, by simpa only [pantsTag_symm_mk] using hz⟩

private theorem cuffSide_injective :
    Injective (fun ir : Fin m × Fin 3 ↦
      ((pairing ir).1, (pairing ir).2)) := pairing.injective

private theorem legChart_disjoint_sources : Pairwise fun ir js : Fin m × Fin 3 ↦
    Disjoint ((legChart pairing) ir).source ((legChart pairing) js).source := by
  intro ir js hne
  refine disjoint_left.mpr fun p hp hq ↦ ?_
  obtain ⟨hi, hp⟩ := ((mem_legChart_source pairing) ir p).mp hp
  obtain ⟨hj, hq⟩ := ((mem_legChart_source pairing) js p).mp hq
  rw [cuffToPants_source] at hp hq
  apply hne ((cuffSide_injective pairing) (Prod.ext (hi.symm.trans hj) ?_))
  cases h₁ : (pairing ir).2 <;> cases h₂ : (pairing js).2 <;>
    simp_all [legFlip, cuffFlip, cuffAngleFlip] <;> linarith

private theorem legChart_disjoint_targets : Pairwise fun ir js : Fin m × Fin 3 ↦
    Disjoint ((legChart pairing) ir).target ((legChart pairing) js).target := by
  intro ir js hne
  refine disjoint_left.mpr fun z hz hw ↦ ?_
  obtain ⟨hi, hz⟩ := ((mem_legChart_target pairing) ir z).mp hz
  obtain ⟨hj, hw⟩ := ((mem_legChart_target pairing) js z).mp hw
  rw [cuffToPants_target] at hz hw
  exact endCoords_disjoint z.2.property
    (fun h ↦ hne (Prod.ext (hi.symm.trans hj) h)) ⟨hz, hw⟩

variable [NeZero m]

/-- Simultaneously identify the two sides of each cuff with the prescribed pants ends (X
  1489–1496). -/
noncomputable def markingGlue : OpenPartialHomeomorph (CuffPieces e) (PantsPieces m) :=
  assemble (legChart pairing) (legChart_disjoint_sources pairing) (legChart_disjoint_targets
    pairing)

omit [NeZero m] in
private theorem graph_legChart (ir : Fin m × Fin 3) (p : (CuffPieces e)) (z : (PantsPieces m)) :
    (p, z) ∈ OpenGlue.graph ((legChart pairing) ir) ↔
      p.1 = (pairing ir).1 ∧ z.1 = ir.1 ∧
      cuffDisk (legFlip ((pairing ir).2) p.2) = endCoord ir.2 z.2 := by
  change (p ∈ ((legChart pairing) ir).source ∧ (legChart pairing) ir p = z) ↔ _
  rw [(mem_legChart_source pairing)]
  constructor
  · rintro ⟨⟨hp, hs⟩, rfl⟩
    have happly : (legChart pairing) ir p = ⟨ir.1, cuffToPants (pairing ir).2 ir.2 p.2⟩ := by
      obtain ⟨j, q⟩ := p
      cases hp
      exact (legChart_apply pairing) _ _
    rw [happly]
    exact ⟨hp, rfl, (cuffToPants_eq_iff _ _ _ _).mp ⟨hs, rfl⟩⟩
  · rintro ⟨hp, hz, he⟩
    obtain ⟨hs, he⟩ := (cuffToPants_eq_iff _ _ _ _).mpr he
    refine ⟨⟨hp, hs⟩, ?_⟩
    obtain ⟨j, q⟩ := p
    obtain ⟨k, w⟩ := z
    cases hp
    cases hz
    change cuffToPants (pairing ir).2 ir.2 q = w at he
    change (legChart pairing) ir ⟨(pairing ir).1, q⟩ = ⟨ir.1, w⟩
    rw [(legChart_apply pairing), he]

/-- The topological surface determined by the cuff-side bijection (X 1489–1496). -/
abbrev MarkedSurface := OpenGlue (markingGlue pairing)

omit [NeZero m] in
private theorem isClosed_graph_legChart (ir : Fin m × Fin 3) :
    IsClosed (OpenGlue.graph ((legChart pairing) ir)) := by
  let j := (pairing ir).1
  let flip := legFlip ((pairing ir).2)
  let tag : (Circle × ℝ) × planarPants → (CuffPieces e) × (PantsPieces m) :=
    Prod.map (Sigma.mk (β := fun _ : Fin e ↦ Circle × ℝ) j)
      (Sigma.mk (β := fun _ : Fin m ↦ planarPants) ir.1)
  have hj : IsClosedEmbedding (Sigma.mk (β := fun _ : Fin e ↦ Circle × ℝ) j) :=
    IsClosedEmbedding.sigmaMk
  have hi : IsClosedEmbedding (Sigma.mk (β := fun _ : Fin m ↦ planarPants) ir.1) :=
    IsClosedEmbedding.sigmaMk
  have ht : IsClosedEmbedding tag := hj.prodMap hi
  have hc : Continuous (fun z : planarPants ↦ endCoord ir.2 z) := by
    obtain ⟨i, r⟩ := ir
    fin_cases r
    · exact continuous_subtypeVal
    · exact continuous_subtypeVal.sub continuous_const
    · exact (continuous_const.mul continuous_subtypeVal).inv₀
        fun z ↦ mul_ne_zero (by norm_num) z.property.1
  have he : OpenGlue.graph ((legChart pairing) ir) =
      tag '' {p | cuffDisk (flip p.1) = endCoord ir.2 p.2} := by
    ext ⟨p, z⟩
    rw [(graph_legChart pairing)]
    constructor
    · rintro ⟨hp, hz, h⟩
      obtain ⟨jp, pp⟩ := p
      obtain ⟨jz, zz⟩ := z
      cases hp
      cases hz
      exact ⟨(pp, zz), h, rfl⟩
    · rintro ⟨⟨pp, zz⟩, h, he⟩
      cases he
      exact ⟨rfl, rfl, h⟩
  rw [he]
  exact ht.isClosedMap _ (isClosed_eq
    (continuous_cuffDisk.comp (flip.continuous.comp continuous_fst)) (hc.comp continuous_snd))

/-- The finitely many attaching branches all have closed graphs (X 1489–1496). -/
theorem isClosed_graph_markingGlue : IsClosed (OpenGlue.graph (markingGlue pairing)) := by
  rw [markingGlue, graph_assemble]
  exact isClosed_iUnion_of_finite (isClosed_graph_legChart pairing)

instance : T2Space (MarkedSurface pairing) := OpenGlue.t2Space (isClosed_graph_markingGlue pairing)

/-- The inclusion of one complete cuff cylinder (X 1489–1496). -/
noncomputable def cuffInclusion (j : Fin e) (p : Circle × ℝ) : (MarkedSurface pairing) :=
  OpenGlue.inl (markingGlue pairing) ⟨j, p⟩

/-- The inclusion of one complete planar pants (X 1489–1496). -/
noncomputable def pantsInclusion (i : Fin m) (z : planarPants) : (MarkedSurface pairing) :=
  OpenGlue.inr (markingGlue pairing) ⟨i, z⟩

theorem isOpenEmbedding_cuffInclusion (j : Fin e) : IsOpenEmbedding ((cuffInclusion pairing) j) :=
  OpenGlue.isOpenEmbedding_inl.comp IsOpenEmbedding.sigmaMk

theorem isOpenEmbedding_pantsInclusion (i : Fin m) : IsOpenEmbedding ((pantsInclusion pairing) i) :=
  OpenGlue.isOpenEmbedding_inr.comp IsOpenEmbedding.sigmaMk

/-- Exact gluing relation between a cuff point and a pants point (X 1489–1496). -/
theorem cuffInclusion_eq_pantsInclusion (j : Fin e) (p : Circle × ℝ) (i : Fin m)
    (z : planarPants) :
    (cuffInclusion pairing) j p = (pantsInclusion pairing) i z ↔
      ∃ r, j = (pairing (i, r)).1 ∧
        cuffDisk (legFlip ((pairing (i, r)).2) p) = endCoord r z := by
  change (OpenGlue.inl (markingGlue pairing) ⟨j, p⟩ = OpenGlue.inr (markingGlue pairing) ⟨i, z⟩) ↔ _
  rw [OpenGlue.inl_eq_inr_iff]
  change ((⟨j, p⟩, ⟨i, z⟩) ∈ OpenGlue.graph (markingGlue pairing)) ↔ _
  rw [markingGlue, graph_assemble, mem_iUnion]
  constructor
  · rintro ⟨⟨k, r⟩, h⟩
    obtain ⟨hj, hk, he⟩ := ((graph_legChart pairing) _ _ _).mp h
    change i = k at hk
    subst k
    exact ⟨r, hj, he⟩
  · rintro ⟨r, hr, he⟩
    exact ⟨(i, r), ((graph_legChart pairing) _ _ _).mpr ⟨hr, rfl, he⟩⟩

omit [NeZero m] in
private theorem cuffSide_surjective :
    Surjective (fun ir : Fin m × Fin 3 ↦
      ((pairing ir).1, (pairing ir).2)) := pairing.surjective

private theorem cuffDisk_flip_source (b : Bool) (p : Circle × ℝ)
    (hb : b = decide (0 < p.2)) (hp : p.2 ≠ 0) :
    0 < (legFlip b p).2 := by
  subst b
  by_cases ht : 0 < p.2
  · simp [ht, legFlip, cuffAngleFlip]
  · simpa [ht, legFlip, cuffFlip, cuffAngleFlip] using lt_of_le_of_ne (le_of_not_gt ht) hp

/-- Away from its middle circle, a cuff lies in one of the attaching pants (X 1489–1496). -/
theorem exists_pants_of_cuff (j : Fin e) (p : Circle × ℝ) (hp : p.2 ≠ 0) :
    ∃ i r z, j = (pairing (i, r)).1 ∧ (cuffInclusion pairing) j p = (pantsInclusion pairing) i z ∧
      cuffDisk (legFlip ((pairing (i, r)).2) p) = endCoord r z := by
  obtain ⟨⟨i, r⟩, h⟩ := (cuffSide_surjective pairing) (j, decide (0 < p.2))
  have hj : j = (pairing (i, r)).1 := (congrArg Prod.fst h).symm
  have ht : 0 < (legFlip ((pairing (i, r)).2) p).2 :=
    cuffDisk_flip_source _ p (congrArg Prod.snd h) hp
  let z := cuffToPants (pairing (i, r)).2 r p
  have hs : p ∈ (cuffToPants (pairing (i, r)).2 r).source := by
    rw [cuffToPants_source]
    exact ht
  have he := (cuffToPants_eq_iff (pairing (i, r)).2 r p z).mp ⟨hs, rfl⟩
  exact ⟨i, r, z, hj, ((cuffInclusion_eq_pantsInclusion pairing) _ _ _ _).mpr ⟨r, hj, he⟩, he⟩

/-- The marked circle is the zero-height slice of its embedded cuff chart (X 1489–1496). -/
noncomputable def markedCuff (j : Fin e) : C(Circle, (MarkedSurface pairing)) where
  toFun u := (cuffInclusion pairing) j (u, 0)
  continuous_toFun := ((isOpenEmbedding_cuffInclusion pairing) j).continuous.comp
    (continuous_id.prodMk continuous_const)

theorem isEmbedding_markedCuff (j : Fin e) : IsEmbedding ((markedCuff pairing) j) :=
  ((isOpenEmbedding_cuffInclusion pairing) j).isEmbedding.comp (isEmbedding_prodMkLeft 0)

theorem disjoint_markedCuffs : Pairwise fun j k ↦ Disjoint (range ((markedCuff pairing) j))
    (range ((markedCuff pairing) k)) := by
  intro j k hjk
  refine disjoint_left.mpr ?_
  rintro _ ⟨u, rfl⟩ ⟨v, h⟩
  exact hjk ((congrArg Sigma.fst (OpenGlue.inl_injective h)).symm)

/-- The pants are precisely the complement of all marked circles (X 1489–1496). -/
theorem pants_complement_cuffs :
    (⋃ i, range ((pantsInclusion pairing) i)) = (⋃ j, range ((markedCuff pairing) j))ᶜ := by
  ext x
  constructor
  · rintro hx
    rw [mem_iUnion] at hx
    obtain ⟨i, z, rfl⟩ := hx
    rw [mem_compl_iff, mem_iUnion]
    rintro ⟨j, u, h⟩
    obtain ⟨r, -, he⟩ := ((cuffInclusion_eq_pantsInclusion pairing) j (u, 0) i z).mp h
    have hne := endCoord_ne_zero r z.property
    rw [← he] at hne
    have hzero : (legFlip ((pairing (i, r)).2) (u, 0)).2 = 0 := by
      cases hb : (pairing (i, r)).2 <;> simp [legFlip, cuffFlip, cuffAngleFlip]
    have hpos := (cuffDisk_ne_zero_iff _).mp hne
    rw [hzero] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  · intro hx
    obtain ⟨p | z, rfl⟩ := OpenGlue.mk_surjective (e := (markingGlue pairing)) x
    · obtain ⟨j, p⟩ := p
      have hne : p.2 ≠ 0 := by
        intro h
        apply hx
        exact mem_iUnion_of_mem j ⟨p.1, congrArg ((cuffInclusion pairing) j) (Prod.ext rfl h.symm)⟩
      obtain ⟨i, r, z, -, he, -⟩ := (exists_pants_of_cuff pairing) j p hne
      exact mem_iUnion_of_mem i ⟨z, he.symm⟩
    · exact mem_iUnion_of_mem z.1 ⟨z.2, rfl⟩

private theorem abs_legFlip_height (b : Bool) (p : Circle × ℝ) :
    |(legFlip b p).2| = |p.2| := by
  cases b
  · exact abs_neg _
  · rfl

private theorem abs_legFlip_symm_height (b : Bool) (p : Circle × ℝ) :
    |((legFlip b).symm p).2| = |p.2| := by
  rw [← abs_legFlip_height b ((legFlip b).symm p), Homeomorph.apply_symm_apply]

private def cuffCompact (e : ℕ) : Set (CuffPieces e) :=
  ⋃ j, Sigma.mk j '' ((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1)

private def pantsCompact (m : ℕ) : Set (PantsPieces m) :=
  ⋃ i, Sigma.mk i '' ((↑) ⁻¹' compactPants : Set planarPants)

private theorem isCompact_cuffCompact : IsCompact (cuffCompact e) :=
  isCompact_iUnion fun _ ↦ (isCompact_univ.prod isCompact_Icc).image continuous_sigmaMk

omit [NeZero m] in
private theorem isCompact_pantsCompact : IsCompact (pantsCompact m) :=
  isCompact_iUnion fun _ ↦ (IsInducing.subtypeVal.isCompact_preimage' isCompact_compactPants
    (by rw [Subtype.range_coe]; exact compactPants_subset_pants)).image continuous_sigmaMk

/-- Compactness of the closed marked surface follows from truncated pants and compact
height intervals in the cuffs (X 1489–1496). -/
instance : CompactSpace (MarkedSurface pairing) := by
  apply OpenGlue.compactSpace isCompact_cuffCompact isCompact_pantsCompact
  apply eq_univ_of_forall
  intro x
  obtain ⟨p | z, rfl⟩ := OpenGlue.mk_surjective (e := (markingGlue pairing)) x
  · obtain ⟨j, p⟩ := p
    change (cuffInclusion pairing) j p ∈ _
    by_cases hp : |p.2| ≤ 1
    · exact Or.inl ⟨⟨j, p⟩, mem_iUnion_of_mem j ⟨p, ⟨trivial, abs_le.mp hp⟩, rfl⟩, rfl⟩
    · have hp₀ : p.2 ≠ 0 := by intro h; simp [h] at hp
      obtain ⟨i, r, z, -, he, hd⟩ := (exists_pants_of_cuff pairing) j p hp₀
      have ht : 0 < (legFlip ((pairing (i, r)).2) p).2 :=
        (cuffDisk_ne_zero_iff _).mp (hd ▸ endCoord_ne_zero r z.property)
      have ht' : ¬ (legFlip ((pairing (i, r)).2) p).2 ≤ 1 := by
        intro h
        apply hp
        rwa [← abs_legFlip_height ((pairing (i, r)).2) p, abs_of_pos ht]
      have hq : (1 / 4 : ℝ) < ‖endCoord r z‖ := by
        rw [← hd, norm_cuffDisk]
        exact lt_of_not_ge (fun h ↦ ht' ((cuffRadius_le_quarter_iff ht).mp h))
      have hr : endCoord r z ∈ endDisk := by
        rw [← hd]
        exact cuffDisk_mem_endDisk _ ht
      have hc : (z : ℂ) ∈ compactPants := (mem_compactPants_iff z).mpr fun s ↦ by
        by_cases hsr : r = s
        · exact hsr ▸ hq.le
        · by_contra! hs
          exact endCoords_disjoint z.property hsr ⟨hr,
            norm_pos_iff.mpr (endCoord_ne_zero s z.property), by linarith⟩
      exact Or.inr ⟨⟨i, z⟩, mem_iUnion_of_mem i ⟨z, hc, rfl⟩, he.symm⟩
  · obtain ⟨i, z⟩ := z
    change (pantsInclusion pairing) i z ∈ _
    by_cases hz : (z : ℂ) ∈ compactPants
    · exact Or.inr ⟨⟨i, z⟩, mem_iUnion_of_mem i ⟨z, hz, rfl⟩, rfl⟩
    · rw [mem_compactPants_iff, not_forall] at hz
      obtain ⟨r, hr⟩ := hz
      have hr' := lt_of_not_ge hr
      have hD : endCoord r z ∈ endDisk :=
        ⟨norm_pos_iff.mpr (endCoord_ne_zero r z.property), by linarith⟩
      let q := cuffDiskInv (endCoord r z)
      let f := legFlip ((pairing (i, r)).2)
      let p := f.symm q
      have hf : f p = q := f.apply_symm_apply q
      have he : cuffDisk (f p) = endCoord r z := by rw [hf]; exact cuffDisk_cuffDiskInv hD
      have ht : 0 < q.2 := (cuffDisk_ne_zero_iff q).mp (by
        rw [← hf, he]
        exact endCoord_ne_zero r z.property)
      have hq : q.2 ≤ 1 := (cuffRadius_le_quarter_iff ht).mp (by
        rw [← norm_cuffDisk, ← hf, he]
        exact hr'.le)
      have hp : p.2 ∈ Icc (-1 : ℝ) 1 := by
        apply abs_le.mp
        change |((legFlip ((pairing (i, r)).2)).symm q).2| ≤ 1
        rwa [abs_legFlip_symm_height, abs_of_pos ht]
      let j := (pairing (i, r)).1
      have hpz : (cuffInclusion pairing) j p = (pantsInclusion pairing) i z :=
        ((cuffInclusion_eq_pantsInclusion pairing) j p i z).mpr ⟨r, rfl, he⟩
      exact Or.inl ⟨⟨j, p⟩, mem_iUnion_of_mem j ⟨p, ⟨trivial, hp⟩, rfl⟩, hpz⟩

/-- The marked leg in the planar pants, regarded as a point of the open subtype (X 1489–1496). -/
noncomputable def pantsLegPoint (r : Fin 3) (t : I) : planarPants :=
  ⟨PantsShear.legLoop r t, PantsShear.legLoop_mem r t⟩

/-- All positive pants loops have the prescribed cuff direction and height
in the actual quotient (X 1489–1496). -/
theorem pantsLegPoint_eq_cuff (i : Fin m) (r : Fin 3) (t : I) :
    (pantsInclusion pairing) i (pantsLegPoint r t) =
      (cuffInclusion pairing) ((pairing (i, r)).1)
        ((if (pairing (i, r)).2 then Circle.expLoop.symm t else Circle.expLoop t),
          (if (pairing (i, r)).2 then 1 else -1 : ℝ)) := by
  symm
  apply ((cuffInclusion_eq_pantsInclusion pairing) _ _ _ _).mpr
  refine ⟨r, rfl, ?_⟩
  change _ = endCoord r (PantsShear.legLoop r t)
  rw [endCoord_legLoop, expLoop_reverse]
  have hrad : cuffRadius 1 = (1 / 4 : ℝ) := by norm_num [cuffRadius]
  have hrev : legFlip (pairing (i, r)).2
      ((if (pairing (i, r)).2 then (Circle.expLoop t)⁻¹ else Circle.expLoop t),
        (if (pairing (i, r)).2 then 1 else -1 : ℝ)) = (Circle.expLoop t, 1) := by
    cases hb : (pairing (i, r)).2 <;>
      simp [legFlip, cuffFlip, cuffAngleFlip]
  rw [hrev]
  norm_num [cuffDisk, hrad]

end ExoticS4.KnotBar.ModelPants
