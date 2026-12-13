import ExoticS4.Paper.Manifold.ModelPantsSurface
import ExoticS4.Paper.Manifold.GenusTwoEuler

/-! # Singular Euler characteristic of finite pants gluing

The annuli and half-annulus overlaps contribute zero, and each complementary
pants contributes minus one (X 1489–1496). The genus is therefore determined
by the number of the actual glued pants, rather than by an assigned label.
-/

open Set Topology TopologicalSpace
open OAI.AlgebraicTopology OAI.AlgebraicTopology.AugmentedSingular

namespace ExoticS4.KnotBar.ModelPants

open StandardMarking

variable {m e : ℕ} [NeZero m]
  (pairing : (Fin m × Fin 3) ≃ (Fin e × Bool))

private noncomputable def cuffRanges : Set (MarkedSurface pairing) := ⋃ j, range ((cuffInclusion
    pairing) j)

private noncomputable def pantsRanges : Set (MarkedSurface pairing) := ⋃ i, range
    ((pantsInclusion pairing) i)

private theorem euler_cuffRanges : HasEulerCharacteristic ℚ (cuffRanges pairing) 0 := by
  have hd : Pairwise fun j k ↦ Disjoint (range ((cuffInclusion pairing) j)) (range
    ((cuffInclusion pairing) k)) := by
    intro j k h
    refine disjoint_left.mpr ?_
    rintro _ ⟨p, rfl⟩ ⟨q, he⟩
    exact h (congrArg Sigma.fst (OpenGlue.inl_injective he.symm))
  unfold cuffRanges
  have he := euler_finite_union (X := (MarkedSurface pairing)) (fun j ↦ range ((cuffInclusion
    pairing) j)) (fun _ ↦ 0)
    (fun j ↦ ((isOpenEmbedding_cuffInclusion pairing) j).isOpen_range) hd
    (fun j ↦ HasEulerCharacteristic.homeomorph
      ((isOpenEmbedding_cuffInclusion pairing) j).isEmbedding.toHomeomorph euler_cuff)
  rw [Finset.sum_const_zero] at he
  exact he

private theorem euler_pantsRanges : HasEulerCharacteristic ℚ (pantsRanges pairing) (-(m : ℤ)) := by
  have hd : Pairwise fun i j ↦ Disjoint (range ((pantsInclusion pairing) i)) (range
    ((pantsInclusion pairing) j)) := by
    intro i j h
    refine disjoint_left.mpr ?_
    rintro _ ⟨p, rfl⟩ ⟨q, he⟩
    exact h (congrArg Sigma.fst (OpenGlue.inr_injective he.symm))
  unfold pantsRanges
  have he := euler_finite_union (X := (MarkedSurface pairing)) (fun i ↦ range ((pantsInclusion
    pairing) i)) (fun _ ↦ -1)
    (fun i ↦ ((isOpenEmbedding_pantsInclusion pairing) i).isOpen_range) hd
    (fun i ↦ HasEulerCharacteristic.homeomorph
      ((isOpenEmbedding_pantsInclusion pairing) i).isEmbedding.toHomeomorph euler_planarPants)
  simpa using he

private noncomputable def legRange (ir : Fin m × Fin 3) : Set (MarkedSurface pairing) :=
  (cuffInclusion pairing) ((pairing ir).1) '' (cuffToPants (pairing ir).2 ir.2).source

private theorem legRanges_disjoint : Pairwise fun ir js ↦ Disjoint ((legRange pairing) ir)
    ((legRange pairing) js) := by
  intro ir js hne
  refine disjoint_left.mpr ?_
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
  have he := OpenGlue.inl_injective h
  have htags := congrArg Sigma.fst he
  have hpos := congrArg (fun a : CuffPieces e ↦ a.2) he
  change q = p at hpos
  subst q
  have hi := pairing.injective
  apply hne (hi (Prod.ext htags.symm ?_))
  rw [cuffToPants_source] at hp hq
  cases h₁ : (pairing ir).2 <;> cases h₂ : (pairing js).2 <;>
    simp_all [legFlip, cuffFlip, cuffAngleFlip] <;> linarith

private theorem overlap_eq_legRanges :
    (cuffRanges pairing) ∩ (pantsRanges pairing) = ⋃ ir, (legRange pairing) ir := by
  ext x
  constructor
  · rintro ⟨hx, hy⟩
    obtain ⟨j, p, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨i, z, he⟩ := mem_iUnion.mp hy
    obtain ⟨r, hj, he⟩ := ((cuffInclusion_eq_pantsInclusion pairing) j p i z).mp he.symm
    exact mem_iUnion_of_mem (i, r) ⟨p, ((cuffToPants_eq_iff (pairing (i, r)).2 r p z).mpr he).1,
      by rw [hj]⟩
  · intro hx
    obtain ⟨⟨i, r⟩, p, hp, rfl⟩ := mem_iUnion.mp hx
    let j := (pairing (i, r)).1
    let z := cuffToPants (pairing (i, r)).2 r p
    have he := ((cuffInclusion_eq_pantsInclusion pairing) j p i z).mpr
      ⟨r, rfl, (cuffToPants_eq_iff (pairing (i, r)).2 r p z).mp ⟨hp, rfl⟩⟩
    exact ⟨mem_iUnion_of_mem j ⟨p, rfl⟩, mem_iUnion_of_mem i ⟨z, he.symm⟩⟩

omit [NeZero m] in
private theorem euler_halfCuff (b : Bool) (r : Fin 3) :
    HasEulerCharacteristic ℚ (cuffToPants b r).source 0 := by
  let P := (OpenPartialHomeomorph.refl Circle).prod Real.expPartialHomeomorph
  have hP : P.source = univ := univ_prod_univ
  let e := (Homeomorph.setCongr hP.symm).trans P.toHomeomorphSourceTarget
  have h := HasEulerCharacteristic.homeomorph ((Homeomorph.Set.univ _).symm.trans e) euler_cuff
  rw [cuffToPants_source]
  exact HasEulerCharacteristic.homeomorph
    ((legFlip (b)).subtype
      (p := fun x ↦ 0 < (legFlip (b) x).2)
      (q := fun x ↦ x ∈ P.target)
      (fun x ↦ ⟨fun hx ↦ ⟨trivial, hx⟩, fun hx ↦ hx.2⟩)).symm h

private theorem euler_markingOverlap :
    HasEulerCharacteristic ℚ ((cuffRanges pairing) ∩ (pantsRanges pairing) : Set (MarkedSurface
      pairing)) 0 := by
  rw [(overlap_eq_legRanges pairing)]
  simpa using euler_finite_union (legRange pairing) (fun _ ↦ 0)
    (fun ir ↦ ((isOpenEmbedding_cuffInclusion pairing) _).isOpenMap _ (cuffToPants (pairing ir).2
      ir.2).open_source)
    (legRanges_disjoint pairing)
    (fun ir ↦ HasEulerCharacteristic.homeomorph
      (((isOpenEmbedding_cuffInclusion pairing) _).isEmbedding.homeomorphImage _)
      (euler_halfCuff (pairing ir).2 ir.2))

/-- The glued surface has singular Euler characteristic minus its number of pants (X 1489–1496). -/
theorem euler_markedSurface : HasEulerCharacteristic ℚ (MarkedSurface pairing) (-(m : ℤ)) := by
  have hC : IsOpen (cuffRanges pairing) :=
    isOpen_iUnion fun j ↦ ((isOpenEmbedding_cuffInclusion pairing) j).isOpen_range
  have hP : IsOpen (pantsRanges pairing) :=
    isOpen_iUnion fun i ↦ ((isOpenEmbedding_pantsInclusion pairing) i).isOpen_range
  have hc : univ ⊆ interior (cuffRanges pairing) ∪ interior (pantsRanges pairing) := by
    rw [hC.interior_eq, hP.interior_eq]
    intro x _
    obtain ⟨p | z, rfl⟩ := OpenGlue.mk_surjective (e := (markingGlue pairing)) x
    · exact Or.inl (mem_iUnion_of_mem p.1 ⟨p.2, rfl⟩)
    · exact Or.inr (mem_iUnion_of_mem z.1 ⟨z.2, rfl⟩)
  simpa using HasEulerCharacteristic.open_cover hc (euler_cuffRanges pairing) (euler_pantsRanges
    pairing)
    (euler_markingOverlap pairing)

end ExoticS4.KnotBar.ModelPants
