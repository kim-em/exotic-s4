module

public import ExoticS4.Lib.Movie.FoamCupReflection
public import ExoticS4.Lib.Movie.FoamPresentation

/-!
# Chronological boundary markings for the cup and cap

The boundary is an actual oriented circle in the disk, parametrized by
the standard complex circle, and the empty web is the other end. The
underlying elementary prefoam has its one disk and one boundary circle
prescribed by this parametrization (BHPW l.458–487, 597–627).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamCupModel

open ExoticS4.Gl2.Blanchet Set Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

/-- The standard oriented identification of the complex plane with the
actual disk plane (BHPW l.597–620). -/
def complexPlane : ℂ ≃ₗᵢ[ℝ] DiskPlane := Complex.orthonormalBasisOneI.repr

/-- The standard circle is smoothly embedded in its complex plane
(BHPW l.597–620). -/
def circleInclusion : TauCeti.SmoothCircleEmbedding 𝓘(ℝ, ℂ) ℂ :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (fun z : Circle => (z : ℂ))
    ⟨contMDiff_coe_sphere.isImmersion_of_injective_mfderiv (by simp)
      (fun z => injective_mvfderiv_subtypeVal_sphere z), IsEmbedding.subtypeVal⟩

/-- The half-radius oriented circle marking of the cup target
(BHPW l.597–620). -/
def circleParametrization (z : Circle) : DiskPlane := (1 / 2 : ℝ) • complexPlane z

/-- The actual boundary circle is smooth and embedded, with its
parametrization fixing the orientation (BHPW l.597–620). -/
theorem isSmoothEmbedding_circleParametrization :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, DiskPlane) ∞ circleParametrization := by
  let e := complexPlane.toContinuousLinearEquiv.trans
    (LinearEquiv.smulOfNeZero ℝ DiskPlane (1 / 2) (by norm_num)).toContinuousLinearEquiv
  exact e.toDiffeomorph.isSmoothEmbedding_comp (by simp)
    (by simpa only [circleInclusion,
      TauCeti.SmoothEmbedding.coe_ofIsSmoothEmbedding] using circleInclusion.isSmoothEmbedding)

/-- The marking has radius exactly one half (BHPW l.597–620). -/
@[simp] theorem norm_circleParametrization (z : Circle) :
    ‖circleParametrization z‖ = 1 / 2 := by
  simp [circleParametrization, norm_smul, complexPlane.norm_map]

/-- The marking covers precisely the circle occurring in every outgoing
product section (BHPW l.597–620). -/
theorem range_circleParametrization : range circleParametrization = boundaryCircle := by
  apply Set.Subset.antisymm
  · rintro y ⟨z, rfl⟩
    simpa only [boundaryCircle, Metric.mem_sphere, dist_zero_right] using
      norm_circleParametrization z
  · intro y hy
    refine ⟨⟨complexPlane.symm ((2 : ℝ) • y), ?_⟩, ?_⟩
    · apply mem_sphere_zero_iff_norm.mpr
      norm_num [complexPlane.symm.norm_map, norm_smul,
        show ‖y‖ = 1 / 2 from mem_sphere_zero_iff_norm.mp hy]
    · change (1 / 2 : ℝ) • complexPlane (complexPlane.symm ((2 : ℝ) • y)) = y
      rw [complexPlane.apply_symm_apply, smul_smul]
      norm_num

/-- The half-radius outgoing circle as a disk-web object, with no
boundary endpoints (BHPW l.597–620). -/
def circleTangle : EmbeddedBlueTangle 0 1 where
  arc := Fin.elim0
  circles := TauCeti.SmoothLinkEmbedding.singleton
    (TauCeti.SmoothEmbedding.ofIsSmoothEmbedding circleParametrization
      isSmoothEmbedding_circleParametrization)
  arc_disjoint := fun i => Fin.elim0 i
  arc_circle_disjoint := fun i => Fin.elim0 i
  arc_interior := fun i => Fin.elim0 i
  arc_boundary := fun i => Fin.elim0 i
  circle_interior := by
    intro i z
    simpa only [TauCeti.SmoothLinkEmbedding.singleton_apply,
      TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply, norm_circleParametrization]
      using (by norm_num : (1 / 2 : ℝ) < 1)

/-- The actual target disk web occupies exactly the circle marking
(BHPW l.597–620). -/
theorem circleTangle_carrier : circleTangle.carrier = boundaryCircle := by
  ext y
  simp only [EmbeddedBlueTangle.carrier, EmbeddedBlueTangle.parametrization,
    circleTangle, mem_range, Sum.exists, Sigma.exists, IsEmpty.exists_iff,
    false_or, TauCeti.SmoothLinkEmbedding.singleton_apply,
    TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply]
  simpa only [Sum.elim_inr, exists_const, mem_range] using
    Set.ext_iff.mp range_circleParametrization y

/-- A point of the source boundary is sent to the prescribed marked
outgoing point at height one (BHPW l.597–620). -/
theorem parametrization_boundary (z : Circle) :
    parametrization (complexPlane z) = (circleParametrization z, 1) := by
  simp only [parametrization, complexPlane.norm_map, Circle.norm_coe, one_pow,
    radialScale_outer (by norm_num : (1 / 2 : ℝ) ≤ 1), Real.sqrt_one]
  norm_num [circleParametrization]

/-- The elementary prefoam of the cup is its one prescribed blue disk
(BHPW l.458–487, 597–620). -/
def cupPrefoam : PresentedFoam (FoamElementary.blueWeb (Fin 1)) := PresentedFoam.disk

/-- The cap prefoam reverses the boundary and facet orientations of
that same disk (BHPW (2.20), l.621–627). -/
def capPrefoam : PresentedFoam (FoamElementary.blueWeb (Fin 1)).reverse :=
  cupPrefoam.reflect

/-- The abstract cup boundary label has the actual marked circle as its
image. There is only one label (BHPW l.458–487, 597–620). -/
def markedCircle (_ : Fin 1) : Circle → DiskPlane := circleParametrization

/-- Every prescribed boundary circle of the elementary cup is realized
by its actual outgoing circle (BHPW l.458–487, 597–620). -/
theorem range_markedCircle (i : Fin 1) : range (markedCircle i) = circleTangle.carrier :=
  range_circleParametrization.trans circleTangle_carrier.symm

/-- The elementary cup has the Euler characteristic of a disk (BHPW (2.18), l.608–615). -/
theorem cupPrefoam_eulerChar (K : (cupPrefoam.forget.surface false).Component) :
    (cupPrefoam.forget.surface false).toNilPreFoam.eulerChar K = 1 := by
  change ((FoamElementary.planar 1).surface false).toNilPreFoam.eulerChar K = 1
  norm_num only [FoamElementary.planar_eulerChar, Nat.cast_one]

/-- The forgetful map of the reflected cap is the actual reversed
prefoam (BHPW (2.20), l.621–627). -/
theorem capPrefoam_forget : capPrefoam.forget = cupPrefoam.forget.reverse := rfl

end ExoticS4.Movie.FoamCupModel

namespace ExoticS4.Movie.FoamCupModel

open ExoticS4.Gl2.Blanchet Set Function Topology

/-- The cup misses the entire side annulus, at every height. Thus no
vertical boundary is concealed by the rounded boundary circle
(BHPW l.597–620). -/
theorem cup_inter_radialBand : cup ∩ (radialBand (1 / 8) ×ˢ univ) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨⟨x, rfl⟩, hz⟩
  exact (not_le_of_gt (by norm_num : (3 / 4 : ℝ) < 1 - 1 / 8))
    (hz.1.1.trans (norm_parametrization_le (x : DiskPlane)))

/-- The non-product cup satisfies the actual radial side condition of
the disk-web interface; its endpoint set is empty (BHPW l.597–620). -/
theorem hasRadialSide_cup : circleTangle.HasRadialSide cup (1 / 8) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [cup_inter_radialBand]
  simp only [DiskPlacement.cylinder, range_eq_empty, empty_prod]

/-- Reflection retains the empty radial side boundary for the cap
(BHPW (2.20), l.621–627). -/
theorem hasRadialSide_cap : circleTangle.HasRadialSide cap (1 / 8) :=
  hasRadialSide_cup.reflect circleTangle

/-- The cap has the marked circle at its source and no outgoing web
(BHPW (2.20), l.621–627). -/
theorem hasProductEnds_cap_tangle :
    DiskPlacement.HasProductEnds cap circleTangle.carrier ∅ (1 / 8) := by
  simpa only [circleTangle_carrier] using hasProductEnds_cap

/-- The cup has the empty source and precisely the embedded target web
(BHPW l.597–620). -/
theorem hasProductEnds_cup_tangle :
    DiskPlacement.HasProductEnds cup ∅ circleTangle.carrier (1 / 8) := by
  simpa only [circleTangle_carrier] using hasProductEnds_cup

/-- The cup carries no dot before decoration (BHPW l.458–464). -/
theorem cupPrefoam_dots (K : (cupPrefoam.forget.surface false).Component) :
    cupPrefoam.forget.dots K = 0 := rfl

/-- The cap carries the same prescribed zero-dot decoration
(BHPW (2.20), l.621–627). -/
theorem capPrefoam_dots (K : (capPrefoam.forget.surface false).Component) :
    capPrefoam.forget.dots K = 0 := rfl

/-- The cap retains the disk Euler characteristic under boundary
reindexing (BHPW (2.18)–(2.20), l.608–627). -/
theorem capPrefoam_eulerChar (K : (capPrefoam.forget.surface false).Component) :
    (capPrefoam.forget.surface false).toNilPreFoam.eulerChar K = 1 := by
  change ((cupPrefoam.forget.surface false).reindexBoundary _).toNilPreFoam.eulerChar K = 1
  exact ((cupPrefoam.forget.surface false).reindexBoundary_eulerChar _ K).trans
    (cupPrefoam_eulerChar K)

/-- The elementary cup has degree minus one, with no boundary endpoints
or dots (BHPW (2.18), l.608–615). -/
theorem cupPrefoam_degree (K : (cupPrefoam.forget.surface false).Component) :
    -(cupPrefoam.forget.surface false).toNilPreFoam.eulerChar K +
      2 * (cupPrefoam.forget.dots K : ℤ) = -1 := by
  simp only [cupPrefoam_eulerChar, cupPrefoam_dots, Nat.cast_zero, mul_zero, add_zero]

/-- The reflected cap has the same degree minus one
(BHPW (2.18)–(2.20), l.608–627). -/
theorem capPrefoam_degree (K : (capPrefoam.forget.surface false).Component) :
    -(capPrefoam.forget.surface false).toNilPreFoam.eulerChar K +
      2 * (capPrefoam.forget.dots K : ℤ) = -1 := by
  simp only [capPrefoam_eulerChar, capPrefoam_dots, Nat.cast_zero, mul_zero, add_zero]

/-- The single blue facet of the computed cup prefoam is realized by
the actual closed disk parametrization (BHPW l.458–487, 597–620). -/
def cupFacetParametrization :
    (cupPrefoam.forget.surface false).Component → Source → DiskPlane × ℝ
  | () => diskParametrization

/-- The single blue cap facet uses the reflected parametrization
(BHPW (2.20), l.621–627). -/
def capFacetParametrization :
    (capPrefoam.forget.surface false).Component → Source → DiskPlane × ℝ
  | () => capParametrization

/-- Every computed cup facet is the prescribed entire embedded disk
(BHPW l.458–487, 597–620). -/
theorem range_cupFacet (K : (cupPrefoam.forget.surface false).Component) :
    range (cupFacetParametrization K) = cup := by
  cases K
  rfl

/-- Every computed cap facet is the prescribed entire reflected disk
(BHPW (2.20), l.621–627). -/
theorem range_capFacet (K : (capPrefoam.forget.surface false).Component) :
    range (capFacetParametrization K) = cap := by
  cases K
  exact range_capParametrization

/-- The realization includes the full cup and omits no facet
(BHPW l.458–487, 597–620). -/
theorem iUnion_cupFacet : ⋃ K, range (cupFacetParametrization K) = cup := by
  let : Nonempty (cupPrefoam.forget.surface false).Component := ⟨()⟩
  simp only [range_cupFacet, iUnion_const]

/-- The realization also includes the full cap
(BHPW (2.20), l.621–627). -/
theorem iUnion_capFacet : ⋃ K, range (capFacetParametrization K) = cap := by
  let : Nonempty (capPrefoam.forget.surface false).Component := ⟨()⟩
  simp only [range_capFacet, iUnion_const]

end ExoticS4.Movie.FoamCupModel
