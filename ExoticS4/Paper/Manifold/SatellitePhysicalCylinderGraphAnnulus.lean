import ExoticS4.Paper.Manifold.SatelliteCylinderClosedBand
import Batteries.Tactic.OpenPrivate

/-!
# Image of a closed cylinder band between two depth graphs

An embedded closed band whose boundary images are two ordered continuous
graphs fills the closed annulus between the graphs, provided its interior
image is open. The intermediate value theorem supplies an intersection
with the strict graph annulus (X, lines 652–656 and 864–883).
-/

open TauCeti Function Set Topology

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev PhysicalCylinder := Circle × ℝ

/-- The closed cylinder band between two constant depths
(X, lines 652–656 and 864–883). -/
abbrev ClosedCylinderBand (a b : ℝ) : Set PhysicalCylinder :=
  Prod.snd ⁻¹' Icc a b

/-- The points of the closed band at strictly intermediate depths
(X, lines 652–656 and 864–883). -/
abbrev CylinderBandInterior (a b : ℝ) : Set (ClosedCylinderBand a b) :=
  {q | q.val.2 ∈ Ioo a b}

/-- The cylinder section at a specified depth of the closed band
(X, lines 652–656 and 864–883). -/
def cylinderBandSection {a b t : ℝ} (ht : t ∈ Icc a b) (w : Circle) : ClosedCylinderBand a b :=
  ⟨(w, t), ht⟩

/-- The graph annulus with both boundary graphs included
(X, lines 652–656 and 864–883). -/
def closedGraphAnnulus (A B : Circle → ℝ) : Set PhysicalCylinder :=
  {y | y.2 ∈ Icc (A y.1) (B y.1)}

/-- The points lying strictly between the two depth graphs
(X, lines 652–656 and 864–883). -/
def openGraphAnnulus (A B : Circle → ℝ) : Set PhysicalCylinder :=
  {y | y.2 ∈ Ioo (A y.1) (B y.1)}

open private snd_preimage_eq_prod isPreconnected_depthBand
  from ExoticS4.Paper.Manifold.SatelliteCylinderClosedBand

/-- A boundary parametrization with surjective angular coordinate has the
entire prescribed depth graph as its image (X, lines 652–656 and 864–883). -/
theorem cylinderBandSection_range_eq_graph {a b t : ℝ} (ht : t ∈ Icc a b)
    (f : ClosedCylinderBand a b → PhysicalCylinder) (A : Circle → ℝ)
    {phase : Circle → Circle} (hphase : Surjective phase)
    (h : ∀ w, f (cylinderBandSection ht w) = (phase w, A (phase w))) :
    range (f ∘ cylinderBandSection ht) = range (fun w : Circle ↦ (w, A w)) := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨phase w, (h w).symm⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := hphase w
    exact ⟨v, h v⟩

private theorem cylinderBandInterior_preconnected (a b : ℝ) :
    IsPreconnected (CylinderBandInterior a b) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [show Subtype.val '' CylinderBandInterior a b =
    (Prod.snd : PhysicalCylinder → ℝ) ⁻¹' Ioo a b from ?_]
  · exact isPreconnected_depthBand isPreconnected_Ioo
  · ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hy
      exact ⟨⟨y, Ioo_subset_Icc_self hy⟩, hy, rfl⟩

private theorem closedCylinderBand_isCompact (a b : ℝ) :
    IsCompact (ClosedCylinderBand a b) := by
  rw [ClosedCylinderBand, snd_preimage_eq_prod]
  exact isCompact_univ.prod isCompact_Icc

private theorem cylinderBand_boundary_depth {a b : ℝ} {q : ClosedCylinderBand a b}
    (hq : q ∉ CylinderBandInterior a b) : q.val.2 = a ∨ q.val.2 = b := by
  have h : q.val.2 ∈ Icc a b := q.property
  by_contra! hne
  exact hq ⟨lt_of_le_of_ne h.1 hne.1.symm, lt_of_le_of_ne h.2 hne.2⟩

private theorem boundaryImage_eq_graphs {a b : ℝ} (hab : a ≤ b)
    (f : ClosedCylinderBand a b → PhysicalCylinder) {A B : Circle → ℝ}
    (h₀ : range (f ∘ cylinderBandSection (left_mem_Icc.mpr hab)) =
      range (fun w : Circle ↦ (w, A w)))
    (h₁ : range (f ∘ cylinderBandSection (right_mem_Icc.mpr hab)) =
      range (fun w : Circle ↦ (w, B w))) :
    f '' (CylinderBandInterior a b)ᶜ =
      range (fun w : Circle ↦ (w, A w)) ∪ range (fun w : Circle ↦ (w, B w)) := by
  rw [← h₀, ← h₁]
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    rcases cylinderBand_boundary_depth hq with h | h
    · exact Or.inl ⟨q.val.1, congrArg f (Subtype.ext (Prod.ext rfl h.symm))⟩
    · exact Or.inr ⟨q.val.1, congrArg f (Subtype.ext (Prod.ext rfl h.symm))⟩
  · rintro (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact ⟨cylinderBandSection (left_mem_Icc.mpr hab) w, fun h ↦ lt_irrefl _ h.1, rfl⟩
    · exact ⟨cylinderBandSection (right_mem_Icc.mpr hab) w, fun h ↦ lt_irrefl _ h.2, rfl⟩

private theorem openGraphAnnulus_isOpen {A B : Circle → ℝ}
    (hA : Continuous A) (hB : Continuous B) : IsOpen (openGraphAnnulus A B) :=
  (isOpen_lt (hA.comp continuous_fst) continuous_snd).inter
    (isOpen_lt continuous_snd (hB.comp continuous_fst))

private theorem closedGraphAnnulus_isClosed {A B : Circle → ℝ}
    (hA : Continuous A) (hB : Continuous B) : IsClosed (closedGraphAnnulus A B) :=
  (isClosed_le (hA.comp continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd (hB.comp continuous_fst))

private theorem closedGraphAnnulus_eq_union {A B : Circle → ℝ}
    (hAB : ∀ w, A w < B w) :
    closedGraphAnnulus A B = openGraphAnnulus A B ∪
      (range (fun w : Circle ↦ (w, A w)) ∪ range (fun w : Circle ↦ (w, B w))) := by
  ext y
  constructor
  · rintro ⟨hl, hu⟩
    rcases lt_or_eq_of_le hl with hl | hl
    · rcases lt_or_eq_of_le hu with hu | hu
      · exact Or.inl ⟨hl, hu⟩
      · exact Or.inr (Or.inr ⟨y.1, Prod.ext rfl hu.symm⟩)
    · exact Or.inr (Or.inl ⟨y.1, Prod.ext rfl hl⟩)
  · rintro (hy | (⟨w, rfl⟩ | ⟨w, rfl⟩))
    · exact Ioo_subset_Icc_self hy
    · exact ⟨le_rfl, (hAB w).le⟩
    · exact ⟨(hAB w).le, le_rfl⟩

private theorem openGraphAnnulus_preconnected {A B : Circle → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hAB : ∀ w, A w < B w) :
    IsPreconnected (openGraphAnnulus A B) := by
  let F (q : PhysicalCylinder) : PhysicalCylinder :=
    (q.1, A q.1 + q.2 * (B q.1 - A q.1))
  have hF : Continuous F := continuous_fst.prodMk ((hA.comp continuous_fst).add
    (continuous_snd.mul ((hB.sub hA).comp continuous_fst)))
  have he : F '' ((univ : Set Circle) ×ˢ Ioo (0 : ℝ) 1) = openGraphAnnulus A B := by
    ext y
    constructor
    · rintro ⟨⟨w, t⟩, ⟨_, ht⟩, rfl⟩
      have hgap := sub_pos.mpr (hAB w)
      change A w < A w + t * (B w - A w) ∧ A w + t * (B w - A w) < B w
      exact ⟨by linarith [mul_pos ht.1 hgap],
        by linarith [mul_lt_mul_of_pos_right ht.2 hgap]⟩
    · intro hy
      have hgap := sub_pos.mpr (hAB y.1)
      let t := (y.2 - A y.1) / (B y.1 - A y.1)
      have ht : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (sub_pos.mpr hy.1) hgap, (div_lt_one hgap).mpr (sub_lt_sub_right hy.2 _)⟩
      refine ⟨(y.1, t), ⟨mem_univ _, ht⟩, Prod.ext rfl ?_⟩
      change A y.1 + (y.2 - A y.1) / (B y.1 - A y.1) * (B y.1 - A y.1) = y.2
      rw [div_mul_cancel₀ _ (ne_of_gt hgap)]
      ring
  rw [← he]
  exact (isPreconnected_univ.prod isPreconnected_Ioo).image F hF.continuousOn

private theorem subset_union_compl_of_disjoint {X : Type*} {S U D V : Set X}
    (hV : V = U ∪ D) (hSD : Disjoint S D) : S ⊆ U ∪ Vᶜ := by
  intro y hy
  by_cases hv : y ∈ V
  · rw [hV] at hv
    exact Or.inl (hv.resolve_right (disjoint_left.mp hSD hy))
  · exact Or.inr hv

/-- Two ordered boundary graph images and a single common interior point
identify the closed image and the open interior image of the embedded
cylinder band (X, lines 652–656 and 864–883). -/
theorem cylinderBand_embedding_graphAnnulus_common_image {a b : ℝ} (hab : a ≤ b)
    (f : ClosedCylinderBand a b → PhysicalCylinder) (hf : IsEmbedding f)
    (hopen : IsOpen (f '' CylinderBandInterior a b)) {A B : Circle → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hAB : ∀ w, A w < B w)
    (h₀ : range (f ∘ cylinderBandSection (left_mem_Icc.mpr hab)) =
      range (fun w : Circle ↦ (w, A w)))
    (h₁ : range (f ∘ cylinderBandSection (right_mem_Icc.mpr hab)) =
      range (fun w : Circle ↦ (w, B w)))
    (hmeet : (f '' CylinderBandInterior a b ∩ openGraphAnnulus A B).Nonempty) :
    range f = closedGraphAnnulus A B ∧
      f '' CylinderBandInterior a b = openGraphAnnulus A B ∧
      ∀ q, f q ∈ openGraphAnnulus A B ↔ q ∈ CylinderBandInterior a b := by
  let S := CylinderBandInterior a b
  let D := range (fun w : Circle ↦ (w, A w)) ∪ range (fun w : Circle ↦ (w, B w))
  let G := closedGraphAnnulus A B
  let U := openGraphAnnulus A B
  have hD : f '' Sᶜ = D := boundaryImage_eq_graphs hab f h₀ h₁
  have hG : G = U ∪ D := closedGraphAnnulus_eq_union hAB
  have hrange : range f = f '' S ∪ D := by
    rw [← hD, ← image_union, union_compl_self, image_univ]
  have hdis : Disjoint (f '' S) D := by
    rw [← hD]
    refine disjoint_left.mpr ?_
    rintro y ⟨q, hq, rfl⟩ ⟨v, hv, he⟩
    exact hv ((hf.injective he).symm ▸ hq)
  have huD : Disjoint U D := by
    refine disjoint_left.mpr ?_
    rintro y hy (⟨w, rfl⟩ | ⟨w, rfl⟩)
    · exact lt_irrefl _ hy.1
    · exact lt_irrefl _ hy.2
  have ho : IsOpen U := openGraphAnnulus_isOpen hA hB
  have hc : IsClosed G := closedGraphAnnulus_isClosed hA hB
  have hs : IsPreconnected (f '' S) :=
    (cylinderBandInterior_preconnected a b).image f hf.continuous.continuousOn
  have hr : IsClosed (range f) := by
    let : CompactSpace (ClosedCylinderBand a b) :=
      isCompact_iff_compactSpace.mp (closedCylinderBand_isCompact a b)
    exact (isCompact_range hf.continuous).isClosed
  have hUG : U ⊆ G := fun _ h ↦ Ioo_subset_Icc_self h
  have hIf : f '' S = U := Subset.antisymm
    (hs.subset_left_of_subset_union ho hc.isOpen_compl
      (disjoint_left.mpr fun _ hy hn ↦ hn (hUG hy))
      (subset_union_compl_of_disjoint hG hdis) hmeet)
    ((openGraphAnnulus_preconnected hA hB hAB).subset_left_of_subset_union hopen hr.isOpen_compl
      (disjoint_left.mpr fun _ hy hn ↦ hn (image_subset_range _ _ hy))
      (subset_union_compl_of_disjoint hrange huD) (inter_comm _ _ ▸ hmeet))
  refine ⟨hrange.trans ((congrArg (· ∪ D) hIf).trans hG.symm), hIf, fun q ↦ ?_⟩
  change f q ∈ U ↔ q ∈ S
  rw [← hIf]
  constructor
  · rintro ⟨v, hv, he⟩
    exact hf.injective he ▸ hv
  · exact fun hq ↦ mem_image_of_mem _ hq

/-- The interior of the embedded band meets the strict graph annulus already
by continuity and the prescribed lower and upper boundary images
(X, lines 652–656 and 864–883). -/
theorem cylinderBandInterior_meets_graphAnnulus {a b : ℝ} (hab : a ≤ b)
    (f : ClosedCylinderBand a b → PhysicalCylinder) (hf : Continuous f)
    {A B : Circle → ℝ} (hA : Continuous A) (hB : Continuous B) (hAB : ∀ w, A w < B w)
    (h₀ : range (f ∘ cylinderBandSection (left_mem_Icc.mpr hab)) =
      range (fun w : Circle ↦ (w, A w)))
    (h₁ : range (f ∘ cylinderBandSection (right_mem_Icc.mpr hab)) =
      range (fun w : Circle ↦ (w, B w))) :
    (f '' CylinderBandInterior a b ∩ openGraphAnnulus A B).Nonempty := by
  let g (y : PhysicalCylinder) := y.2 - (A y.1 + B y.1) / 2
  have hg : Continuous g := continuous_snd.sub
    (((hA.add hB).comp continuous_fst).div_const 2)
  let : PreconnectedSpace (ClosedCylinderBand a b) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_depthBand isPreconnected_Icc)
  have hpre : IsPreconnected (univ : Set (ClosedCylinderBand a b)) := isPreconnected_univ
  obtain ⟨w₀, hw₀⟩ := h₀.symm ▸ (mem_range_self (1 : Circle) :
    (1, A 1) ∈ range (fun w : Circle ↦ (w, A w)))
  obtain ⟨w₁, hw₁⟩ := h₁.symm ▸ (mem_range_self (1 : Circle) :
    (1, B 1) ∈ range (fun w : Circle ↦ (w, B w)))
  let q₀ := cylinderBandSection (left_mem_Icc.mpr hab) w₀
  let q₁ := cylinderBandSection (right_mem_Icc.mpr hab) w₁
  have hg₀ : g (f q₀) < 0 := by
    change f q₀ = (1, A 1) at hw₀
    rw [hw₀]
    change A 1 - (A 1 + B 1) / 2 < 0
    linarith [hAB (1 : Circle)]
  have hg₁ : 0 < g (f q₁) := by
    change f q₁ = (1, B 1) at hw₁
    rw [hw₁]
    change 0 < B 1 - (A 1 + B 1) / 2
    linarith [hAB (1 : Circle)]
  obtain ⟨q, _, hq⟩ := hpre.intermediate_value
    (mem_univ q₀) (mem_univ q₁) (hg.comp hf).continuousOn
    (show (0 : ℝ) ∈ Icc (g (f q₀)) (g (f q₁)) from ⟨hg₀.le, hg₁.le⟩)
  have hy : f q ∈ openGraphAnnulus A B := by
    change (f q).2 - (A (f q).1 + B (f q).1) / 2 = 0 at hq
    have hh := hAB (f q).1
    exact ⟨by linarith, by linarith⟩
  have hqI : q ∈ CylinderBandInterior a b := by
    by_contra hn
    have he := mem_image_of_mem f (show q ∈ (CylinderBandInterior a b)ᶜ from hn)
    rw [boundaryImage_eq_graphs hab f h₀ h₁] at he
    rcases he with ⟨w, hw⟩ | ⟨w, hw⟩
    · rw [← hw] at hy
      exact lt_irrefl _ hy.1
    · rw [← hw] at hy
      exact lt_irrefl _ hy.2
  exact ⟨f q, mem_image_of_mem f hqI, hy⟩

/-- A continuous embedded closed cylinder band with open interior image and
the two prescribed ordered graph boundaries fills the entire graph annulus
(X, lines 652–656 and 864–883). -/
theorem cylinderBand_image_eq_graphAnnulus {a b : ℝ} (hab : a ≤ b)
    (f : ClosedCylinderBand a b → PhysicalCylinder) (hf : IsEmbedding f)
    (hopen : IsOpen (f '' CylinderBandInterior a b)) {A B : Circle → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hAB : ∀ w, A w < B w)
    (h₀ : range (f ∘ cylinderBandSection (left_mem_Icc.mpr hab)) =
      range (fun w : Circle ↦ (w, A w)))
    (h₁ : range (f ∘ cylinderBandSection (right_mem_Icc.mpr hab)) =
      range (fun w : Circle ↦ (w, B w))) :
    range f = closedGraphAnnulus A B ∧
      f '' CylinderBandInterior a b = openGraphAnnulus A B ∧
      ∀ q, f q ∈ openGraphAnnulus A B ↔ q ∈ CylinderBandInterior a b :=
  cylinderBand_embedding_graphAnnulus_common_image hab f hf hopen hA hB hAB h₀ h₁
    (cylinderBandInterior_meets_graphAnnulus hab f hf.continuous hA hB hAB h₀ h₁)

end ExoticS4.KnotBar.SignedDepth
