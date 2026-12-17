import ExoticS4.Paper.Manifold.SatelliteBoundaryHandleAttachment

/-! # The retained pants product in the boundary-handle complement

Cutting the actual band at X l.1445–1451 leaves a fixed compact planar
region times the original height interval. This identifies the remaining
planar collar problem without changing the compact bar or its smooth atlas.
-/

open Set Topology CategoryTheory Limits
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk

/-- The closed planar region left after removing the open band between the
two inner cuffs (X l.1445–1451). -/
def retainedPants : Set Pants :=
  {z | ¬ ((z : ℂ).im ∈ Ioo (-(1 / 8) : ℝ) (1 / 8) ∧
    (z : ℂ).re ∈ Ioo (0 : ℝ) 1)}

/-- The remaining planar region is closed in the compact pants
(X l.1445–1451). -/
theorem isClosed_retainedPants : IsClosed retainedPants := by
  exact ((isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_subtypeVal)).inter
    (isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_subtypeVal))).isClosed_compl

instance : CompactSpace retainedPants :=
  isCompact_iff_compactSpace.mp isClosed_retainedPants.isCompact

/-- The cut removes the same planar band at every height
(X l.1445–1451). -/
theorem middlePants_compl_eq_product :
    middlePantsᶜ = retainedPants ×ˢ (univ : Set I) := by
  exact Set.ext fun _ ↦ ⟨fun h ↦ ⟨h, mem_univ _⟩, fun h ↦ h.1⟩

/-- Separate the retained planar coordinate and the unchanged product
height (X l.1445–1451). -/
def retainedProductHomeomorph : ↥(middlePantsᶜ) ≃ₜ retainedPants × I where
  toFun q := (⟨q.val.1, q.property⟩, q.val.2)
  invFun q := ⟨(q.1.val, q.2), q.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_subtypeVal).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtypeVal)
  continuous_invFun :=
    ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).subtype_mk _

/-- The original pants inclusion on the retained planar product
(X l.1445–1451). -/
def retainedInPants : C(retainedPants × I, Pants × I) :=
  ⟨fun q ↦ (q.1.val, q.2),
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd⟩

/-- The attaching outer cuff survives the cut at every height
(X l.1445–1451). -/
theorem pantsAnnulus_mem_retained (q : Circle × I) :
    (pantsAnnulus q).1 ∈ retainedPants := by
  rintro ⟨hy, hx⟩
  have hn : ‖((pantsAnnulus q).1 : ℂ)‖ = 2 := by
    simp [pantsAnnulus, outerCuff]
  nlinarith [hx.2, Complex.sq_norm_sub_sq_re ((pantsAnnulus q).1 : ℂ),
    mul_nonneg hx.1.le (show 0 ≤ 1 - ((pantsAnnulus q).1 : ℂ).re by linarith [hx.2]),
    mul_nonneg (show 0 ≤ ((pantsAnnulus q).1 : ℂ).im + 1 / 8 by linarith [hy.1])
      (show 0 ≤ 1 / 8 - ((pantsAnnulus q).1 : ℂ).im by linarith [hy.2])]

/-- The original outer annulus, now regarded as a boundary annulus of the
retained planar product (X l.1445–1451). -/
def retainedAnnulus : C(Circle × I, retainedPants × I) :=
  ⟨fun q ↦ (⟨(pantsAnnulus q).1, pantsAnnulus_mem_retained q⟩, q.2),
    ((continuous_fst.comp pantsAnnulus.continuous).subtype_mk _).prodMk continuous_snd⟩

private theorem pantsBlock_foot_mem_retained (i : Fin 2) (q : I × I) :
    (pantsBlock (q.1, q.2, footLevel i)).1 ∈ retainedPants := by
  change ¬ ((footLevel i).val ∈ Ioo (-(1 / 8) : ℝ) (1 / 8) ∧ _)
  fin_cases i <;> norm_num [footLevel]

/-- Each actual handle foot in the retained planar product, with the same
arc and height parameters as the original band (X l.1445–1451). -/
def retainedFoot (i : Fin 2) : C(I × I, retainedPants × I) :=
  ⟨fun q ↦ (⟨(pantsBlock (q.1, q.2, footLevel i)).1,
      pantsBlock_foot_mem_retained i q⟩, q.2),
    ((continuous_fst.comp (pantsBlock.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))).subtype_mk _).prodMk
        continuous_snd⟩

/-- Restriction does not change the parametrization of the outer annulus
(X l.1445–1451). -/
@[simp] theorem retainedInPants_annulus (q : Circle × I) :
    retainedInPants (retainedAnnulus q) = pantsAnnulus q := rfl

variable (p : ℕ) (hp : Odd p)

/-- Inclusion of the actual retained pants product in the compact cut
complement (X l.1445–1451). -/
def retainedInComplement : C(retainedPants × I, cutComplement p hp) :=
  ⟨fun q ↦ ⟨fromPants p hp (retainedInPants q),
      (Set.ext_iff.mp (fromPants_preimage_cutComplement p hp) _).mpr q.1.property⟩,
    ((fromPants p hp).hom.continuous.comp retainedInPants.continuous).subtype_mk _⟩

/-- The retained planar product remains a closed embedded constituent
of the actual cut complement (X l.1445–1451). -/
theorem retainedInComplement_closed : IsClosedEmbedding (retainedInComplement p hp) := by
  exact (retainedInComplement p hp).continuous.isClosedEmbedding fun a b h ↦
    Prod.ext (Subtype.ext (congrArg (fun q : Pants × I ↦ q.1)
      ((fromPants_closed p hp).injective (congrArg Subtype.val h))))
      (congrArg (fun q : Pants × I ↦ q.2)
        ((fromPants_closed p hp).injective (congrArg Subtype.val h)))

/-- The same meridional annulus is identified in the actual cut complement,
with its original parameters (X l.1445–1451). -/
theorem retainedInComplement_annulus (q : Circle × I) :
    retainedInComplement p hp (retainedAnnulus q) =
      exteriorInComplement p hp (meridionalAnnulus p hp q) := by
  exact Subtype.ext ((bar_identify_iff p hp _ _).mpr ⟨q, rfl, rfl⟩)

/-- The explicit planar foot is precisely the original foot in the
compact cut complement (X l.1445–1451). -/
@[simp] theorem retainedInComplement_foot (i : Fin 2) (q : I × I) :
    retainedInComplement p hp (retainedFoot i q) =
      feetInComplement p hp (i, q) := rfl

/-- Every point of the cut complement belongs to the original exterior or
to the retained planar product (X l.1445–1451). -/
theorem retained_exterior_cover :
    range (retainedInComplement p hp) ∪ range (exteriorInComplement p hp) = univ := by
  apply eq_univ_of_forall
  exact fun x ↦ ((Set.ext_iff.mp (cutComplement_eq_exterior_union_pants p hp)
    x.val).mp x.property).elim
      (fun ⟨y, hy⟩ ↦ Or.inr ⟨y, Subtype.ext hy⟩)
      (fun ⟨q, hq, h⟩ ↦ Or.inl ⟨(⟨q.1, hq⟩, q.2), Subtype.ext h⟩)

/-- The retained product and exterior are identified only along the
original meridional annulus (X l.1445–1451). -/
theorem retained_exterior_overlap (x : retainedPants × I) (y : Exterior p hp) :
    retainedInComplement p hp x = exteriorInComplement p hp y ↔
      ∃ q : Circle × I, retainedAnnulus q = x ∧ meridionalAnnulus p hp q = y := by
  exact ⟨fun h ↦
    let ⟨q, hq, he⟩ := (bar_identify_iff p hp _ _).mp (congrArg Subtype.val h)
    ⟨q, Prod.ext (Subtype.ext (congrArg (fun q : Pants × I ↦ q.1) hq))
      (congrArg (fun q : Pants × I ↦ q.2) hq), he⟩,
    fun ⟨q, hq, he⟩ ↦ (congrArg (retainedInComplement p hp) hq).symm.trans
      ((retainedInComplement_annulus p hp q).trans
        (congrArg (exteriorInComplement p hp) he))⟩

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk
