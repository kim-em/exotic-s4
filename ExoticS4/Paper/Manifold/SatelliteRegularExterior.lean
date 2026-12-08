import ExoticS4.Paper.Manifold.SatelliteCompanionSeam
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Topology

/-!
# The regular companion exterior inside the marked satellite bar

The peripheral torus of X l.947–961 lies strictly inside the smooth normal tube
of the torus knot. The complement of the closed peripheral tube is an open
subset of the ambient sphere. Its inclusion into the actual bar of (2.6)
retains the entire compact regular exterior, including its boundary.
-/

open TauCeti Set Topology TopologicalSpace CategoryTheory Limits
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.RegularExterior

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

variable (p : ℕ) (hp : Odd p)

private abbrev T := companionTube (companionKnot p hp)

/-- The native open sphere region outside the closed marked peripheral tube. -/
abbrev native : Opens CompanionSphere := (T p hp).collaredTube_isNeighborhood.openExterior

private def inclusion (x : native p hp) : Companion p hp :=
  ⟨x, (T p hp).collaredTube_isNeighborhood.openExterior_subset_knotExterior x.property⟩

private theorem inclusion_isEmbedding : IsEmbedding (inclusion p hp) :=
  IsEmbedding.subtypeVal.codRestrict _ _

private theorem native_iff (y : Companion p hp) :
    (y : CompanionSphere) ∈ native p hp ↔ y ∉ range (companionBoundary p hp) := by
  change (y : CompanionSphere) ∈ (range (T p hp).collaredTube)ᶜ ↔ _
  rw [← knotExterior_sdiff_range]
  change (_ ∧ _) ↔ _
  rw [and_iff_right y.property]
  constructor
  · rintro hy ⟨u,rfl⟩
    exact hy ⟨(T p hp).gluingCoordinates u,
      ((T p hp).collaredTube_isNeighborhood.coe_exteriorFrontierHomeomorph_apply _).symm⟩
  · rintro hy ⟨u,hu⟩
    obtain ⟨q,rfl⟩ := (T p hp).gluingCoordinates.surjective u
    exact hy ⟨q,Subtype.ext (((T p hp).collaredTube_isNeighborhood.coe_exteriorFrontierHomeomorph_apply _).trans hu)⟩

/-- The actual map from the native open sphere into the compact satellite bar. -/
def barMap (x : native p hp) : Bar p hp :=
  fromExterior p hp (fromCompanion p hp (inclusion p hp x))

private theorem avoidsLink (x : native p hp) (z : FourPlat.Exterior) :
    fromLink p hp z ≠ fromCompanion p hp (inclusion p hp x) := by
  intro h
  obtain ⟨q,-,hq⟩ := (identify_iff p hp _ _).mp h
  exact ((native_iff p hp _).mp x.property) ⟨q,hq⟩

/-- Precisely the portion outside both the pants and link constituents comes from the
open ambient sphere model. -/
theorem range_barMap :
    range (barMap p hp) =
      (range (fromPants p hp) ∪ range ((fromExterior p hp) ∘ (fromLink p hp)))ᶜ := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩ (⟨z,hz⟩ | ⟨z,hz⟩)
    · obtain ⟨q,-,hq⟩ := (bar_identify_iff p hp _ _).mp hz
      exact avoidsLink p hp x _ hq
    · exact avoidsLink p hp x z ((fromExterior_closed p hp).injective hz)
  · intro hy
    have hc := TauCeti.TopCat.range_union_range_of_isPushout
      (IsPushout.of_hasPushout (TopCat.ofHom pantsAnnulus) (TopCat.ofHom (meridionalAnnulus p hp)))
    obtain h | ⟨z,rfl⟩ := hc.symm ▸ mem_univ y
    · exact (hy (Or.inl h)).elim
    obtain ⟨l,rfl⟩ | ⟨c,rfl⟩ := (covers p hp).symm ▸ mem_univ z
    · exact (hy (Or.inr ⟨l,rfl⟩)).elim
    have h : (c : CompanionSphere) ∈ native p hp := (native_iff p hp c).2 (by
      rintro ⟨q,rfl⟩
      exact hy (Or.inr ⟨FourPlat.crossingBoundary q,congrArg (fromExterior p hp) (identify p hp q)⟩))
    exact ⟨⟨c,h⟩,rfl⟩

theorem barMap_isOpenEmbedding : IsOpenEmbedding (barMap p hp) := by
  refine ⟨(fromExterior_closed p hp).isEmbedding.comp
    ((fromCompanion_closed p hp).isEmbedding.comp (inclusion_isEmbedding p hp)), ?_⟩
  rw [range_barMap]
  exact ((fromPants_closed p hp).isClosed_range.union
    ((fromExterior_closed p hp).comp (fromLink_closed p hp)).isClosed_range).isOpen_compl

/-- Exactly the negative-depth part of the signed seam is in the open companion chart. -/
theorem seam_preimage_native :
    CompanionSeam.barChart p hp ⁻¹' range (barMap p hp) =
      {u | (u.2 : ℝ) < 0} := by
  ext u
  by_cases hu : 0 ≤ (u.2 : ℝ)
  · have hm : u ∈ range IsCollar.signedInl := by rwa [IsCollar.range_signedInl]
    obtain ⟨q,rfl⟩ := hm
    rw [Set.mem_preimage, range_barMap, CompanionSeam.barChart_link]
    exact iff_of_false (fun h ↦ h (Or.inr ⟨_,rfl⟩)) (not_lt.mpr hu)
  · have hneg : (u.2 : ℝ) < 0 := lt_of_not_ge hu
    have hm : u ∈ range IsCollar.signedInr := IsCollar.range_signedInr.symm ▸ hneg.le
    obtain ⟨q,rfl⟩ := hm
    refine iff_of_true ?_ hneg
    let y := CompanionSeam.companionHalf p hp q
    have hn : (y : CompanionSphere) ∈ native p hp := (native_iff p hp y).2 (by
      rintro ⟨a,ha⟩
      have eq := (CompanionSeam.isCollar_companionHalf p hp).isOpenEmbedding.injective
        (((CompanionSeam.isCollar_companionHalf p hp).apply_zero a).trans ha)
      have hd : (0 : ℝ) = (q.2 : ℝ) := congrArg (fun v ↦ (v.2 : ℝ)) eq
      rw [IsCollar.coe_signedInr_snd, ← hd, neg_zero] at hneg
      exact lt_irrefl _ hneg)
    exact ⟨⟨y,hn⟩,(congrArg (fromExterior p hp)
      (CompanionSeam.exteriorChart_companion p hp q)).symm⟩

/-- A uniform two-sided neighborhood of the regular level is outside the entire
marked peripheral tube. The bound also applies to every point of the companion seam collar. -/
theorem exists_equation_gap :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ range (T p hp).peripheralTube, (T p hp).equation x ≤ -ε := by
  obtain ⟨y,hy,hm⟩ := (isCompact_range (T p hp).peripheralTube_isNeighborhood.isEmbedding.continuous).exists_isMaxOn
    (Set.range_nonempty _) (T p hp).equation.contMDiff.continuous.continuousOn
  exact ⟨-(T p hp).equation y,neg_pos.mpr ((T p hp).peripheralTube_inside hy),fun x hx ↦ by
    rw [neg_neg]
    exact hm hx⟩

/-- The complete regular sublevel exterior lies in the open sphere chart, including every
point of its normal-sphere boundary. -/
def regularInNative (x : torusCompanionExterior p hp) : native p hp :=
  ⟨x, fun ⟨u,hu⟩ ↦ (not_lt_of_ge (neg_nonpos.mp x.property))
    (hu ▸ (T p hp).peripheralTube_inside (mem_range_self (SolidTorus.halve u)))⟩

private theorem neg_regular : IsRegularValue (𝓡 3) 𝓘(ℝ) (fun x ↦ -(T p hp).equation x) 0 := by
  change IsRegularValue (𝓡 3) 𝓘(ℝ) (-((T p hp).equation : CompanionSphere → ℝ)) 0
  rw [isRegularValue_neg_iff, neg_zero]
  exact (T p hp).regular

private theorem regularVal_smooth :
    ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : torusCompanionExterior p hp → CompanionSphere) := by
  exact contMDiff_subtypeVal_scalarRegularSublevel (neg_regular p hp) (by simp : Module.finrank ℝ
    (EuclideanSpace ℝ (Fin 3)) = 2 + 1) (by simp) (T p hp).equation.contMDiff.neg

/-- In the native sphere smooth structure the original compact regular exterior includes
smoothly up to its boundary. -/
theorem regularInNative_smooth :
    ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (regularInNative p hp) := by
  exact (TauCeti.ContMDiff.subtypeVal_comp_iff (native p hp) _).1 (regularVal_smooth p hp)

/-- A closed embedding of the whole compact smooth exterior in the actual topological bar. -/
theorem regularInBar_isClosedEmbedding :
    IsClosedEmbedding (barMap p hp ∘ regularInNative p hp) :=
  ((barMap_isOpenEmbedding p hp).continuous.comp (regularInNative_smooth p hp).continuous).isClosedEmbedding
    ((barMap_isOpenEmbedding p hp).injective.comp (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : native p hp → CompanionSphere) h)))

/-- The companion equation restricted to the native open sphere region has the same
regular zero level. -/
theorem native_equation_regular :
    IsRegularValue (𝓡 3) 𝓘(ℝ) (fun x : native p hp ↦ -(T p hp).equation x) 0 :=
  isRegularValue_iff.mpr fun x hx ↦
    ((neg_regular p hp).isRegularPoint hx).comp (isRegularPoint_subtype_val x)

/-- In the native sphere region the image is exactly the original regular domain. -/
theorem range_regularInNative :
    range (regularInNative p hp) = {x : native p hp | -(T p hp).equation x ≤ 0} := by
  ext x
  exact ⟨fun ⟨u,hu⟩ ↦ hu ▸ u.property,fun hx ↦ ⟨⟨x,hx⟩,rfl⟩⟩

/-- The intrinsic boundary of the regular exterior is precisely its frontier in the actual bar. -/
theorem frontier_regularInBar :
    frontier (range (barMap p hp ∘ regularInNative p hp)) =
      (barMap p hp ∘ regularInNative p hp) '' (𝓡∂ 3).boundary (torusCompanionExterior p hp) := by
  let c := barMap p hp
  let j := regularInNative p hp
  have he := barMap_isOpenEmbedding p hp
  have hc := (regularInBar_isClosedEmbedding p hp).isClosed_range
  have hfront : c ⁻¹' frontier (range (c ∘ j)) = {x | (T p hp).equation x.val = 0} := by
    rw [he.isOpenMap.preimage_frontier_eq_frontier_preimage he.continuous, Set.range_comp,
      Set.preimage_image_eq _ he.injective, range_regularInNative,
      (native_equation_regular p hp).frontier_setOfPred_le
        ((T p hp).equation.contMDiff.continuous.comp continuous_subtypeVal).neg]
    ext x
    exact neg_eq_zero
  ext y
  constructor
  · intro hy
    obtain ⟨x,rfl⟩ := hc.closure_eq ▸ frontier_subset_closure hy
    refine ⟨x,?_,rfl⟩
    rw [(T p hp).exterior_boundary]
    exact Set.ext_iff.mp hfront (j x) |>.mp hy
  · rintro ⟨x,hx,rfl⟩
    rw [(T p hp).exterior_boundary] at hx
    exact Set.ext_iff.mp hfront (j x) |>.mpr hx

end ExoticS4.KnotBar.Satellite.MarkedSatellite.RegularExterior
