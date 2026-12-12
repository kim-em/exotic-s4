import ExoticS4.Paper.Manifold.MarkedAnnulusAttachment

/-!
# The surviving torus collar of the satellite

The unglued four-plat tube gives a one-sided product neighborhood of the meridional
annulus in the compact satellite exterior of X (2.6), l.861–867.
-/

open TauCeti Set Topology CategoryTheory Limits
open scoped unitInterval NNReal

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

private abbrev raw := halveBicollar (FourPlat.tubes 0)

private theorem raw_mem (q : Circle × Circle) (s : ℝ) :
    raw (q, s) ∈ linkExterior (fun i ↦ FourPlat.tubes i ∘ SolidTorus.halve) ↔ 0 ≤ s := by
  have he := congrArg ((q, s) ∈ ·)
    (FourPlat.tubes_isNeighborhood.neighborhood 0).preimage_halveBicollar_knotExterior
  change (raw (q,s) ∈ knotExterior (Φ := FourPlat.tubes 0 ∘ SolidTorus.halve)) = (True ∧ 0 ≤ s) at he
  simp only [true_and, eq_iff_iff] at he
  simp only [linkExterior,mem_iInter]
  constructor
  · exact fun h ↦ he.mp (h 0)
  · intro hs i
    by_cases h : i = 0
    · simpa [h] using he.mpr hs
    · rw [mem_knotExterior]
      rintro ⟨x, -, hx⟩
      exact (FourPlat.tubes_isNeighborhood.pairwiseDisjoint_range h).ne_of_mem
        (mem_range_self (SolidTorus.halve x)) (range_halveBicollar_subset _ (mem_range_self (q,s))) hx

private abbrev emb := (FourPlat.tubes_isNeighborhood.neighborhood 0).isBicollar_halveBicollar

private def linkCollar : (Circle × Circle) × ℝ≥0 → FourPlat.Exterior :=
  fun x ↦ ⟨raw (x.1, x.2), (raw_mem ..).mpr x.2.property⟩

private theorem linkCollar_open : IsOpenEmbedding linkCollar := by
  have h : IsEmbedding (fun x : (Circle × Circle) × ℝ≥0 ↦ raw (x.1, (x.2 : ℝ))) :=
    emb.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  refine ⟨h.codRestrict _ _, ?_⟩
  have he : range linkCollar = Subtype.val ⁻¹' range raw := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨(q.1,q.2),rfl⟩
    · rintro ⟨⟨q,s⟩,hs⟩
      have hmem := (raw_mem q s).mp (hs.symm ▸ x.property)
      exact ⟨(q,⟨s,hmem⟩),Subtype.ext hs⟩
  rw [he]
  exact emb.isOpenEmbedding.isOpen_range.preimage continuous_subtypeVal

variable (p : ℕ) (hp : Odd p)

/-- The half of the labeled knot tube outside its drilled core, in the glued
satellite exterior. Its real coordinate is the signed bicollar parameter. -/
def knotBoundaryCollar : C((Circle × Circle) × ℝ≥0, Exterior p hp) :=
  (fromLink p hp).hom.comp ⟨linkCollar, linkCollar_open.continuous⟩

theorem knotBoundaryCollar_zero (q : Circle × Circle) :
    knotBoundaryCollar p hp (q,0) = knotBoundary p hp q := by
  apply congrArg (fromLink p hp)
  exact Subtype.ext (emb.apply_zero q)

private theorem linkCollar_ne_crossing (x : (Circle × Circle) × ℝ≥0) (q : Circle × Circle) :
    linkCollar x ≠ FourPlat.crossingBoundary q := by
  intro h
  have ht := FourPlat.tubes_isNeighborhood.pairwiseDisjoint_range (by decide : (0 : Fin 2) ≠ 1)
  exact ht.ne_of_mem (range_halveBicollar_subset _ (mem_range_self (x.1,(x.2 : ℝ))))
    (mem_range_self (SolidTorus.halve (SolidTorus.boundaryInclusion (FourPlat.crossingCoordinates q))))
    (congrArg Subtype.val h)

theorem knotBoundaryCollar_disjoint :
    Disjoint (range (knotBoundaryCollar p hp)) (range (fromCompanion p hp)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
  obtain ⟨q, hq, -⟩ := (identify_iff p hp _ _).mp hy.symm
  exact linkCollar_ne_crossing x q hq.symm

/-- The tube collar has open image even after gluing in the companion along the
other boundary torus. -/
theorem knotBoundaryCollar_isOpenEmbedding : IsOpenEmbedding (knotBoundaryCollar p hp) := by
  refine ⟨(fromLink_closed p hp).isEmbedding.comp linkCollar_open.isEmbedding, ?_⟩
  have he : (range (knotBoundaryCollar p hp))ᶜ =
      (fromLink p hp) '' (range linkCollar)ᶜ ∪ range (fromCompanion p hp) := by
    ext y
    constructor
    · intro hy
      rcases (covers p hp).symm ▸ (mem_univ y) with ⟨x,rfl⟩ | h
      · exact Or.inl ⟨x, fun ⟨u,hu⟩ ↦ hy ⟨u,congrArg (fromLink p hp) hu⟩,rfl⟩
      · exact Or.inr h
    · rintro (⟨x,hx,rfl⟩ | hc) ⟨u,hu⟩
      · exact hx ⟨u,(fromLink_closed p hp).injective hu⟩
      · exact disjoint_left.mp (knotBoundaryCollar_disjoint p hp) ⟨u,hu⟩ hc
  apply isClosed_compl_iff.mp
  rw [he]
  exact ((fromLink_closed p hp).isClosedMap _ linkCollar_open.isOpen_range.isClosed_compl).union
    (fromCompanion_closed p hp).isClosed_range

/-- The tube collar meets the pants constituent exactly in the zero-normal meridional strip,
with its marked angle and full compact longitude interval. -/
theorem pants_eq_fromCollar_iff (x : Pants × I) (q : Circle × Circle) (r : ℝ≥0) :
    fromPants p hp x = fromExterior p hp (knotBoundaryCollar p hp (q,r)) ↔
      ∃ u : Circle × I, pantsAnnulus u = x ∧ (u.1,longitudeArc u.2) = q ∧ r = 0 := by
  rw [bar_identify_iff]
  constructor
  · rintro ⟨u,hu,he⟩
    have eq : knotBoundaryCollar p hp ((u.1,longitudeArc u.2),0) =
        knotBoundaryCollar p hp (q,r) :=
      (knotBoundaryCollar_zero p hp _).trans he
    have h := (knotBoundaryCollar_isOpenEmbedding p hp).injective eq
    exact ⟨u,hu,congrArg Prod.fst h,(congrArg Prod.snd h).symm⟩
  · rintro ⟨u,hu,rfl,rfl⟩
    exact ⟨u,hu,(knotBoundaryCollar_zero p hp _).symm⟩

/-- An open neighborhood of the entire attaching strip, including its endpoint circles,
in the actual compact satellite bar. -/
def annulusNeighborhood : Set (Bar p hp) :=
  (fromPants p hp) '' {x : Pants × I | 3 / 2 < ‖(x.1 : ℂ)‖} ∪
    (fromExterior p hp) '' range (knotBoundaryCollar p hp)

theorem annulusNeighborhood_preimage_pants :
    (fromPants p hp) ⁻¹' annulusNeighborhood p hp =
      {x : Pants × I | 3 / 2 < ‖(x.1 : ℂ)‖} := by
  ext x
  constructor
  · rintro (⟨y,hy,he⟩ | ⟨_,⟨⟨q,r⟩,rfl⟩,he⟩)
    · exact (fromPants_closed p hp).injective he ▸ hy
    · obtain ⟨u,rfl,-⟩ := (pants_eq_fromCollar_iff p hp x q r).mp he.symm
      change 3 / 2 < ‖2 * (u.1 : ℂ)‖
      norm_num [norm_mul]
  · exact fun h ↦ Or.inl ⟨x,h,rfl⟩

theorem annulusNeighborhood_preimage_exterior :
    (fromExterior p hp) ⁻¹' annulusNeighborhood p hp = range (knotBoundaryCollar p hp) := by
  ext y
  constructor
  · rintro (⟨x,-,he⟩ | ⟨x,hx,he⟩)
    · obtain ⟨u,-,rfl⟩ := (bar_identify_iff p hp x y).mp he
      exact ⟨((u.1,longitudeArc u.2),0),knotBoundaryCollar_zero p hp _⟩
    · exact (fromExterior_closed p hp).injective he ▸ hx
  · exact fun h ↦ Or.inr ⟨y,h,rfl⟩

theorem isOpen_annulusNeighborhood : IsOpen (annulusNeighborhood p hp) := by
  apply isClosed_compl_iff.mp
  rw [TauCeti.TopCat.isClosed_iff_of_isPushout (IsPushout.of_hasPushout
    (TopCat.ofHom pantsAnnulus) (TopCat.ofHom (meridionalAnnulus p hp))),
    preimage_compl, preimage_compl, annulusNeighborhood_preimage_pants,
    annulusNeighborhood_preimage_exterior]
  exact ⟨(isOpen_lt continuous_const ((continuous_subtypeVal.comp continuous_fst).norm)).isClosed_compl,
    (knotBoundaryCollar_isOpenEmbedding p hp).isOpen_range.isClosed_compl⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite
