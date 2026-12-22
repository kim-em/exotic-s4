import ExoticS4.Paper.Manifold.FourPlatCapLocalMeridian
import TauCeti.Topology.Circle.Normalize

/-!
# The compact boundary meridian and the first upper cap meridian

A sufficiently small tube neighborhood of an interior point of the left inner strand
lies in the interior twist-box coordinates. The fundamental group of the punctured
tube neighborhood is infinite cyclic. The cap contour has degree one in the
moving plane, so it represents a generator. The positive compact boundary
meridian then represents the first upper cap meridian to a signed power after
change of basepoint (X, lines 947–961 and 1028–1039).
-/

open TauCeti Manifold Set Topology Metric Filter
open scoped unitInterval Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat

attribute [local instance] finrank_euclideanSpace_fin_succ_fact finrank_real_complex_fact'

private abbrev AmbientSphere := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev TubeBox (ε : ℝ) :=
  ↥(Ioo (-ε) ε ×ˢ ball (0 : ℂ) ε)
private abbrev TubePuncturedBox (ε : ℝ) :=
  Ioo (-ε) ε × ↥(ball (0 : ℂ) ε \ {0})

private def tubeBoxCoordinates (z : Circle) {ε : ℝ} (hε : ε ≤ 1) :
    C(TubeBox ε, SolidTorus) :=
  ⟨fun p ↦ (⟨p.val.2, mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp p.property.2).le.trans hε)⟩, Circle.exp p.val.1 * z),
    ((continuous_snd.comp continuous_subtypeVal).subtype_mk _).prodMk (by fun_prop)⟩

private def tubeBoxPlacement (z : Circle) {ε : ℝ} (hε : ε ≤ 1) :
    C(TubeBox ε, AmbientSphere) :=
  ⟨fun p ↦ tubes 0 (tubeBoxCoordinates z hε p),
    (tubes_isNeighborhood.neighborhood 0).isEmbedding.continuous.comp
      (tubeBoxCoordinates z hε).continuous⟩

private theorem tubeBoxCoordinates_injective (z : Circle) {ε : ℝ} (hε : ε ≤ 1) :
    Function.Injective (tubeBoxCoordinates z hε) := by
  intro p q hpq
  have he : Circle.exp p.val.1 * z = Circle.exp q.val.1 * z := congrArg Prod.snd hpq
  have hi := Circle.exp_injOn_Icc
    (a := -ε) (b := ε) (by linarith [Real.pi_gt_three])
    ⟨p.property.1.1.le, p.property.1.2.le⟩
      ⟨q.property.1.1.le, q.property.1.2.le⟩ (mul_right_cancel he)
  exact Subtype.ext (Prod.ext hi
    (congrArg (fun x : SolidTorus ↦ (x.1 : ℂ)) hpq))

private theorem tubeBoxPlacement_isOpenEmbedding (z : Circle) {ε : ℝ} (hε : ε ≤ 1) :
    IsOpenEmbedding (tubeBoxPlacement z hε) := by
  let U : TopologicalSpace.Opens (ℝ × ℂ) :=
    ⟨Ioo (-ε) ε ×ˢ ball (0 : ℂ) ε, isOpen_Ioo.prod isOpen_ball⟩
  let : ChartedSpace (ℝ × ℂ) (TubeBox ε) := inferInstanceAs (ChartedSpace (ℝ × ℂ) U)
  exact (tubeBoxPlacement z hε).continuous.isOpenEmbedding_of_injective
    (E := ℝ × ℂ) (F := EuclideanSpace ℝ (Fin 3))
    ((tubes_isNeighborhood.neighborhood 0).isEmbedding.injective.comp
      (tubeBoxCoordinates_injective z hε))
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])

private theorem tubeBoxPlacement_center (z : Circle) {ε : ℝ} (hε : ε ≤ 1) (hp : 0 < ε) :
    tubeBoxPlacement z hε ⟨(0, 0), ⟨⟨by linarith, hp⟩, mem_ball_self hp⟩⟩ = link 0 z := by
  change tubes 0 (⟨0, _⟩, Circle.exp 0 * z) = _
  rw [Circle.exp_zero, one_mul]
  exact (tubes_isNeighborhood.neighborhood 0).apply_zero z

private theorem tubeBoxPlacement_mem_complement (z : Circle) {ε : ℝ} (hε : ε ≤ 1)
    (q : TubeBox ε) : tubeBoxPlacement z hε q ∈ LinkComplement ↔ q.val.2 ≠ 0 := by
  constructor
  · intro hn he
    apply hn
    refine mem_iUnion_of_mem (0 : Fin 2) ?_
    exact ((tubes_isNeighborhood.neighborhood 0).apply_mem_range_iff _).2 he
  · intro hne hn
    obtain ⟨i, hi⟩ := mem_iUnion.mp hn
    rcases eq_or_ne i 0 with rfl | hi₀
    · exact hne (((tubes_isNeighborhood.neighborhood 0).apply_mem_range_iff _).1 hi)
    · exact disjoint_left.mp (tubes_isNeighborhood.pairwiseDisjoint_range hi₀)
        (image_subset_range _ _ ((tubes_isNeighborhood.neighborhood i).range_subset_image hi))
        ⟨_, rfl⟩

private def TubePuncturedBox.toBox {ε : ℝ} (p : TubePuncturedBox ε) : TubeBox ε :=
  ⟨(p.1.val, p.2.val), p.1.property, p.2.property.1⟩

private def tubePuncturedBoxPlacement (z : Circle) {ε : ℝ} (hε : ε ≤ 1) :
    C(TubePuncturedBox ε, LinkComplement) :=
  ⟨fun p ↦ ⟨tubeBoxPlacement z hε p.toBox,
    (tubeBoxPlacement_mem_complement z hε _).2 (fun h ↦ p.2.property.2 h)⟩,
    ((tubeBoxPlacement z hε).continuous.comp
      (((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)).subtype_mk _⟩

private theorem exists_small_tubeBoxPlacement (z : Circle) {U : Set AmbientSphere}
    (hU : U ∈ 𝓝 (link 0 z)) {R : ℝ} (hR : 0 < R) :
    ∃ ε : ℝ, ∃ hε : ε ≤ 1, 0 < ε ∧ ε ≤ R ∧ range (tubeBoxPlacement z hε) ⊆ U := by
  let center : TubeBox 1 := ⟨(0, 0), ⟨by norm_num, mem_ball_self zero_lt_one⟩⟩
  have hz : tubeBoxPlacement z le_rfl center = link 0 z :=
    tubeBoxPlacement_center z le_rfl zero_lt_one
  have hu : (tubeBoxPlacement z le_rfl) ⁻¹' U ∈ 𝓝 center :=
    (tubeBoxPlacement z le_rfl).continuous.continuousAt.preimage_mem_nhds (hz ▸ hU)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hu
  let ε := min (r / 2) (min 1 R)
  have hε : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hεR : ε ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, lt_min (half_pos hr) (lt_min zero_lt_one hR), hεR, ?_⟩
  rintro _ ⟨u, rfl⟩
  let v : TubeBox 1 := ⟨u.val, ⟨⟨by linarith [u.property.1.1], u.property.1.2.trans_le hε⟩,
    ball_subset_ball hε u.property.2⟩⟩
  change tubeBoxPlacement z le_rfl v ∈ U
  apply hsub
  change dist v center < r
  rw [Subtype.dist_eq]
  change dist u.val (0, 0) < r
  rw [Prod.dist_eq, dist_zero_right, dist_zero_right, max_lt_iff, Real.norm_eq_abs]
  exact ⟨(abs_lt.mpr u.property.1).trans_le (min_le_left _ _) |>.trans (by linarith),
    (mem_ball_zero_iff.mp u.property.2).trans_le (min_le_left _ _) |>.trans (by linarith)⟩


private theorem tubePuncturedBoxPlacement_isEmbedding (z : Circle) {ε : ℝ} (hε : ε ≤ 1) :
    IsEmbedding (tubePuncturedBoxPlacement z hε) := by
  have he : IsEmbedding (@TubePuncturedBox.toBox ε) := by
    let f : TubePuncturedBox ε → ℝ × ℂ := Prod.map Subtype.val Subtype.val
    have hf : IsEmbedding f := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
    exact hf.codRestrict (Ioo (-ε) ε ×ˢ ball (0 : ℂ) ε)
      (fun p ↦ ⟨p.1.property, p.2.property.1⟩)
  exact ((tubeBoxPlacement_isOpenEmbedding z hε).isEmbedding.comp he).codRestrict _ _

private theorem tubePuncturedBoxPlacement_range (z : Circle) {ε : ℝ} (hε : ε ≤ 1)
    (x : LinkComplement) (hx : (x : AmbientSphere) ∈ range (tubeBoxPlacement z hε)) :
    x ∈ range (tubePuncturedBoxPlacement z hε) := by
  obtain ⟨u, hu⟩ := hx
  have hne : u.val.2 ≠ 0 := (tubeBoxPlacement_mem_complement z hε u).1 (hu ▸ x.property)
  refine ⟨(⟨u.val.1, u.property.1⟩, ⟨u.val.2, u.property.2, by simpa using hne⟩), ?_⟩
  exact Subtype.ext hu

private def tubeTwistInteriorCoordinates (z : Circle) {ε : ℝ} {hε : ε ≤ 1}
    (h : range (tubeBoxPlacement z hε) ⊆ range twistInteriorPlacement) :
    C(TubePuncturedBox ε, TwistInterior) :=
  twistInteriorPlacement_isOpenEmbedding.isEmbedding.toHomeomorph.symm.toContinuousMap.comp
    ⟨fun u ↦ ⟨tubeBoxPlacement z hε u.toBox, h ⟨_, rfl⟩⟩,
      ((tubeBoxPlacement z hε).continuous.comp
        (((continuous_subtypeVal.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd)).subtype_mk _)).subtype_mk _⟩

private theorem tubeTwistInteriorCoordinates_placement (z : Circle) {ε : ℝ} {hε : ε ≤ 1}
    (h : range (tubeBoxPlacement z hε) ⊆ range twistInteriorPlacement)
    (u : TubePuncturedBox ε) :
    twistInteriorPlacement (tubeTwistInteriorCoordinates z h u) =
      (tubePuncturedBoxPlacement z hε u : AmbientSphere) := by
  let e := twistInteriorPlacement_isOpenEmbedding.isEmbedding.toHomeomorph
  exact congrArg Subtype.val (e.apply_symm_apply ⟨tubeBoxPlacement z hε u.toBox, h ⟨_, rfl⟩⟩)

private def tubeTwistDirection (z : Circle) {ε : ℝ} {hε : ε ≤ 1}
    (h : range (tubeBoxPlacement z hε) ⊆ range twistInteriorPlacement) :
    C(TubePuncturedBox ε, Circle) :=
  leftPunctureDirection.comp ⟨fun q ↦ ⟨(tubeTwistInteriorCoordinates z h q).val.1,
      (twistInteriorPlacement_mem_complement _).1 (by
        rw [tubeTwistInteriorCoordinates_placement z h q]
        exact (tubePuncturedBoxPlacement z hε q).property)⟩,
    ((continuous_fst.comp continuous_subtypeVal).comp
      (tubeTwistInteriorCoordinates z h).continuous).subtype_mk _⟩

private def liftLoop {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : C(A, B)} (hf : IsEmbedding f) {x : B} (q : Path x x)
    (hq : ∀ t, q t ∈ range f) :
    Path (hf.toHomeomorph.symm ⟨x, q.source ▸ hq 0⟩)
      (hf.toHomeomorph.symm ⟨x, q.source ▸ hq 0⟩) where
  toFun t := hf.toHomeomorph.symm ⟨q t, hq t⟩
  continuous_toFun := hf.toHomeomorph.symm.continuous.comp (q.continuous.subtype_mk _)
  source' := congrArg hf.toHomeomorph.symm (Subtype.ext q.source)
  target' := congrArg hf.toHomeomorph.symm (Subtype.ext q.target)

private theorem liftLoop_map_apply {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {f : C(A, B)} (hf : IsEmbedding f) {x : B} (q : Path x x)
    (hq : ∀ t, q t ∈ range f) (t : I) :
    f (liftLoop hf q hq t) = q t :=
  congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨q t, hq t⟩)

private def windingHom {X : Type} [TopologicalSpace X] (d : C(X, Circle)) (x : X) :
    PathGroup X x →* Multiplicative ℤ :=
  (MulEquiv.inv (Multiplicative ℤ)).toMonoidHom.comp
    ((Circle.fundamentalGroupMulEquiv (d x)).toMonoidHom.comp
      ((FundamentalGroup.map d x).comp pathGroupEquiv.toMonoidHom))

private theorem windingHom_pathClass {X : Type} [TopologicalSpace X] (d : C(X, Circle))
    {x : X} (q : Path x x) :
    windingHom d x (pathClass q) = Multiplicative.ofAdd (Circle.degree (q.map d.continuous)) := by
  change (Circle.fundamentalGroupMulEquiv (d x)
    (FundamentalGroup.map d x (pathGroupEquiv (pathClass q))))⁻¹ = _
  rw [pathGroupEquiv_pathClass, FundamentalGroup.map_fromPath, ← Path.map_symm,
    Circle.fundamentalGroupMulEquiv_fromPath, Circle.degree_symm]
  change -(-Circle.degree (q.map d.continuous)) = _
  exact neg_neg _

private theorem windingHom_conjPath {X : Type} [TopologicalSpace X] (d : C(X, Circle))
    {x y : X} (p : Path x y) (q : Path y y) :
    windingHom d x (PathGroup.conjPath p (pathClass q)) =
      windingHom d y (pathClass q) := by
  rw [PathGroup.conjPath_pathClass, windingHom_pathClass, windingHom_pathClass]
  apply congrArg Multiplicative.ofAdd
  have he := Circle.degree_symm_trans_trans (q.map d.continuous) (p.map d.continuous).symm
  rw [Path.symm_symm] at he
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
  exact (Circle.degree_eq_of_homotopic (Path.Homotopic.trans_assoc _ _ _)).trans he


private def tubeBoxBase {ε : ℝ} (hε : 0 < ε) : TubePuncturedBox ε :=
  (⟨0, by constructor <;> linarith⟩,
    ⟨(↑(ε / 2 : ℝ) : ℂ), by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
      linarith, by simpa using (half_pos hε).ne'⟩)

private def tubeBoxLoop {ε : ℝ} (hε : 0 < ε) :
    Path (tubeBoxBase hε) (tubeBoxBase hε) :=
  (Path.refl (tubeBoxBase hε).1).prod ((0 : ℂ).loopAround (tubeBoxBase hε).2)

private theorem tubeBoxLoop_apply_coe (z : Circle) {ε : ℝ} (hε : ε ≤ 1) (hp : 0 < ε)
    (t : I) :
    tubePuncturedBoxPlacement z hε (tubeBoxLoop hp t) =
      knotTubeMeridian (ε / 2) (half_pos hp) (by linarith) z t := by
  apply Subtype.ext
  change tubes 0 (⟨((0 : ℂ).loopAround (tubeBoxBase hp).2 t : ℂ), _⟩, Circle.exp 0 * z) =
    tubes 0 (⟨(ε / 2 : ℝ) • (Circle.expLoop t : ℂ), _⟩, z)
  apply congrArg (tubes 0)
  apply Prod.ext
  · apply Subtype.ext
    change ((0 : ℂ).loopAround (tubeBoxBase hp).2 t : ℂ) =
      (ε / 2 : ℝ) • (Circle.expLoop t : ℂ)
    rw [Complex.coe_loopAround_apply, Circle.expLoop_apply, Circle.coe_exp, Complex.real_smul]
    simp [tubeBoxBase]
  · simp

private theorem tubeBoxLoop_exists_zpow {ε : ℝ} (hp : 0 < ε) :
    ∀ x : PathGroup (TubePuncturedBox ε) (tubeBoxBase hp),
      ∃ n : ℤ, (pathClass (tubeBoxLoop hp)) ^ n = x := by
  let : ContractibleSpace (Ioo (-ε) ε) :=
    (convex_Ioo (-ε) ε).contractibleSpace ⟨0, by constructor <;> linarith⟩
  let : SimplyConnectedSpace (Ioo (-ε) ε) := SimplyConnectedSpace.ofContractible _
  intro x
  let d : C(TubePuncturedBox ε, Circle) := ((0 : ℂ).directionFrom (ball 0 ε)).comp ContinuousMap.snd
  let W := windingHom d (tubeBoxBase hp)
  have he := fundamentalGroupMulEquiv_comp_map_directionFrom_comp_snd_bijective (tubeBoxBase hp)
  have hW : Function.Bijective W :=
    (MulEquiv.inv (Multiplicative ℤ)).bijective.comp (he.comp pathGroupEquiv.bijective)
  have hn : W (pathClass (tubeBoxLoop hp)) = Multiplicative.ofAdd 1 := by
    rw [windingHom_pathClass]
    apply congrArg Multiplicative.ofAdd
    apply (Circle.degree_congr _ (((0 : ℂ).loopAround (tubeBoxBase hp).2).map
      ((0 : ℂ).directionFrom (ball 0 ε)).continuous) (fun _ ↦ rfl)).trans
    apply Complex.degree_map_directionFrom_of_eq_circleMap
      (p := 0) (r := ε / 2) (φ := 0)
    intro t
    rw [Complex.coe_loopAround_apply]
    simp [tubeBoxBase, circleMap, mul_comm]
  have hgen : Subgroup.zpowers (pathClass (tubeBoxLoop hp)) = ⊤ :=
    (MulEquiv.ofBijective W hW).zpowers_eq_top_of_apply_eq_ofAdd_one hn
  have hx : x ∈ Subgroup.zpowers (pathClass (tubeBoxLoop hp)) := hgen ▸ Subgroup.mem_top x
  simpa [Subgroup.mem_zpowers_iff] using hx

private theorem shrunkLeftCapLoop_range (a : I) (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1)
    {U : Set AmbientSphere}
    (hU : U ∈ 𝓝 (twistInteriorPlacement ⟨(boxModelPuncture 1, (a : ℝ)), ha⟩)) :
    ∃ δ : I, ∃ hδ : 0 < (δ : ℝ), ∀ t : I, (shrunkLeftCapLoop δ hδ a t : AmbientSphere) ∈ U := by
  let x : TwistInterior := ⟨(boxModelPuncture 1, (a : ℝ)), ha⟩
  have h : twistInteriorPlacement ⁻¹' U ∈ 𝓝 x :=
    twistInteriorPlacement.continuous.continuousAt.preimage_mem_nhds hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
  let δ : I := ⟨min (r / 4) 1, (le_min (by positivity) zero_le_one), min_le_right _ _⟩
  have hδ : 0 < (δ : ℝ) := lt_min (by positivity) zero_lt_one
  refine ⟨δ, hδ, fun t ↦ ?_⟩
  rw [shrunkLeftCapLoop_twistInteriorPlacement δ hδ a ha]
  apply hsub
  change dist (⟨(shrunkLeftCapCoordinate δ t, (a : ℝ)), ha⟩ : TwistInterior) x < r
  rw [Subtype.dist_eq]
  change dist (shrunkLeftCapCoordinate δ t, (a : ℝ)) (boxModelPuncture 1, (a : ℝ)) < r
  rw [Prod.dist_eq, dist_self, max_lt_iff]
  refine ⟨(shrunkLeftCapCoordinate_dist_le δ t).trans_lt ?_, hr⟩
  have hle : (δ : ℝ) ≤ r / 4 := min_le_left _ _
  linarith

private theorem direction_liftedCapLoop_degree (z : Circle) {ε : ℝ} (hε : ε ≤ 1)
    (h : range (tubeBoxPlacement z hε) ⊆ range twistInteriorPlacement)
    (δ : I) (hδ : 0 < (δ : ℝ)) (a : I) (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hq : ∀ t : I, shrunkLeftCapLoop δ hδ a t ∈ range (tubePuncturedBoxPlacement z hε)) :
    Circle.degree ((liftLoop (tubePuncturedBoxPlacement_isEmbedding z hε)
      (shrunkLeftCapLoop δ hδ a) hq).map (tubeTwistDirection z h).continuous) = 1 := by
  rw [← twistBoxLeftDiskLoop_degree]
  apply Circle.degree_congr _ _
  intro t
  let T := tubePuncturedBoxPlacement_isEmbedding z hε
  let u := liftLoop T (shrunkLeftCapLoop δ hδ a) hq t
  have he : tubeTwistInteriorCoordinates z h u =
      ⟨(shrunkLeftCapCoordinate δ t, (a : ℝ)), ha⟩ := by
    apply twistInteriorPlacement_isOpenEmbedding.injective
    rw [tubeTwistInteriorCoordinates_placement z h u,
      ← shrunkLeftCapLoop_twistInteriorPlacement δ hδ a ha]
    exact congrArg Subtype.val (liftLoop_map_apply T (shrunkLeftCapLoop δ hδ a) hq t)
  apply Circle.ext
  change (tubeTwistDirection z h u : ℂ) = (leftPunctureDirection (twistBoxLeftDiskLoop t) : ℂ)
  change (leftPunctureDirection ⟨(tubeTwistInteriorCoordinates z h u).val.1, _⟩ : ℂ) = _
  simp only [leftPunctureDirection, ContinuousMap.comp_apply, Complex.coe_directionFrom_apply]
  have he₁ := congrArg (fun x : TwistInterior ↦ x.val.1) he
  change (tubeTwistInteriorCoordinates z h u).val.1 = shrunkLeftCapCoordinate δ t at he₁
  change ((tubeTwistInteriorCoordinates z h u).val.1 - (-(1 / 2) : ℂ)) /
      ‖(tubeTwistInteriorCoordinates z h u).val.1 - (-(1 / 2) : ℂ)‖ = _
  rw [he₁, shrunkLeftCapCoordinate, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hδ.le, Complex.real_smul, Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hδ.ne')]
  rfl

private theorem tubeBoxLoop_conjugacy (z : Circle) {ε : ℝ} (hε : ε ≤ 1) (hp : 0 < ε)
    (h : range (tubeBoxPlacement z hε) ⊆ range twistInteriorPlacement)
    (δ : I) (hδ : 0 < (δ : ℝ)) (a : I) (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hq : ∀ t : I, shrunkLeftCapLoop δ hδ a t ∈ range (tubePuncturedBoxPlacement z hε)) :
    let T := tubePuncturedBoxPlacement_isEmbedding z hε
    let q := liftLoop T (shrunkLeftCapLoop δ hδ a) hq
    ∃ p : Path (tubeBoxBase hp) (T.toHomeomorph.symm
        ⟨shrunkLeftCapBase δ hδ a, (shrunkLeftCapLoop δ hδ a).source ▸ hq 0⟩),
      ∃ n : ℤ, n * Circle.degree ((tubeBoxLoop hp).map (tubeTwistDirection z h).continuous) = 1 ∧
        PathGroup.conjPath p (pathClass q) = (pathClass (tubeBoxLoop hp)) ^ n := by
  let T := tubePuncturedBoxPlacement_isEmbedding z hε
  let q := liftLoop T (shrunkLeftCapLoop δ hδ a) hq
  let hI : ContractibleSpace (Ioo (-ε) ε) :=
    (convex_Ioo (-ε) ε).contractibleSpace ⟨0, by constructor <;> linarith⟩
  let : PathConnectedSpace ↥(ball (0 : ℂ) ε \ {0}) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (TauCeti.isPathConnected_ball_sdiff_singleton
        (by simp [Complex.rank_real_complex]) (0 : ℂ) hp)
  let p := PathConnectedSpace.somePath (tubeBoxBase hp)
    (T.toHomeomorph.symm ⟨shrunkLeftCapBase δ hδ a, (shrunkLeftCapLoop δ hδ a).source ▸ hq 0⟩)
  obtain ⟨n, hn⟩ := tubeBoxLoop_exists_zpow hp (PathGroup.conjPath p (pathClass q))
  refine ⟨p, n, ?_, hn.symm⟩
  let d := tubeTwistDirection z h
  have hmul := congrArg (windingHom d (tubeBoxBase hp)) hn
  rw [map_zpow, windingHom_conjPath, windingHom_pathClass, windingHom_pathClass,
    direction_liftedCapLoop_degree z hε h δ hδ a ha hq] at hmul
  have hn' := congrArg Multiplicative.toAdd hmul
  change n * Circle.degree ((tubeBoxLoop hp).map d.continuous) = 1 at hn'
  exact hn'


/-- The portion of the spherical complement covered by the interior moving
coordinates (X l.947–950, l.1034–1035). -/
abbrev TwistInteriorComplement :=
  {x : LinkComplement // (x : AmbientSphere) ∈ range twistInteriorPlacement}

private def twistInteriorLinkCoordinates : C(TwistInteriorComplement, TwistInterior) :=
  twistInteriorPlacement_isOpenEmbedding.isEmbedding.toHomeomorph.symm.toContinuousMap.comp
    ⟨fun x ↦ ⟨x.val.val, x.property⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩

private theorem twistInteriorLinkCoordinates_apply (x : TwistInteriorComplement) :
    twistInteriorPlacement (twistInteriorLinkCoordinates x) = x.val.val :=
  congrArg Subtype.val
    (twistInteriorPlacement_isOpenEmbedding.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨x.val.val, x.property⟩)

/-- The direction from the left inner puncture in normalized horizontal coordinates
on the link complement (X, lines 947–950 and 1034–1035). -/
def twistInteriorLinkDirection : C(TwistInteriorComplement, Circle) :=
  leftPunctureDirection.comp ⟨fun x ↦ ⟨(twistInteriorLinkCoordinates x).val.1,
      (twistInteriorPlacement_mem_complement _).1 (by
        rw [twistInteriorLinkCoordinates_apply]
        exact x.val.property)⟩,
    ((continuous_fst.comp continuous_subtypeVal).comp
      twistInteriorLinkCoordinates.continuous).subtype_mk _⟩

private def twistInteriorRelativeFamily : C(I × TwistInteriorComplement, ℂ) where
  toFun p :=
    let q := twistInteriorLinkCoordinates p.2
    twistBoxPlaneIsotopy p.1 q.time q.val.1 - twistBoxPlaneIsotopy p.1 q.time (boxModelPuncture 1)
  continuous_toFun := by
    let X : C(I × TwistInteriorComplement, TwistInterior) :=
      twistInteriorLinkCoordinates.comp ContinuousMap.snd
    let T : C(I × TwistInteriorComplement, I) :=
      (⟨TwistInterior.time, TwistInterior.continuous_time⟩ : C(TwistInterior, I)).comp X
    let Z : C(I × TwistInteriorComplement, ℂ) :=
      (ContinuousMap.fst.comp (ContinuousMap.subtypeVal _)).comp X
    let F : C(I × I × ℂ, ℂ) :=
      ⟨fun p ↦ twistBoxPlaneIsotopy p.1 p.2.1 p.2.2, continuous_twistBoxPlaneIsotopy⟩
    let f := F.comp (ContinuousMap.fst.prodMk (T.prodMk Z))
    let g := F.comp (ContinuousMap.fst.prodMk (T.prodMk
      (ContinuousMap.const (I × TwistInteriorComplement) (boxModelPuncture 1))))
    change Continuous (fun p ↦ f p - g p)
    exact f.continuous.sub g.continuous

private theorem twistInteriorRelativeFamily_ne (p : I × TwistInteriorComplement) :
    twistInteriorRelativeFamily p ≠ 0 := by
  intro h
  let q := twistInteriorLinkCoordinates p.2
  have he : twistBoxPlaneIsotopy p.1 q.time q.val.1 =
      twistBoxPlaneIsotopy p.1 q.time (boxModelPuncture 1) := sub_eq_zero.mp h
  have he' := twistBoxPlaneIsotopy_injective p.1 q.time he
  have hc : twistInteriorPlacement q ∈ LinkComplement := by
    rw [twistInteriorLinkCoordinates_apply]
    exact p.2.val.property
  exact (twistInteriorPlacement_mem_complement q).1 hc ⟨1, he'.symm⟩

/-- The horizontal displacement from the left inner strand in ambient coordinates
at the same height (X, lines 947–961 and 1034–1035). -/
def twistInteriorPhysicalNormal : C(TwistInteriorComplement, ℂ) :=
  twistInteriorRelativeFamily.comp ((ContinuousMap.const TwistInteriorComplement (1 : I)).prodMk
    (ContinuousMap.id _))

private theorem twistInteriorPhysicalNormal_ne (p : TwistInteriorComplement) :
    twistInteriorPhysicalNormal p ≠ 0 :=
  twistInteriorRelativeFamily_ne (1, p)

/-- Given ambient coordinates `x` of a point in the interior link complement,
its horizontal displacement from the left inner strand equals the first coordinate
minus the strand position at the second coordinate (X, lines 947–950 and 1034–1035). -/
theorem twistInteriorPhysicalNormal_eq_chart (p : TwistInteriorComplement) (x : ℂ × ℝ)
    (hx : chart x = p.val.val) : twistInteriorPhysicalNormal p =
      x.1 - leftInnerStrandProfile x.2 := by
  let q := twistInteriorLinkCoordinates p
  have he := chart_embedding.isEmbedding.injective
    ((twistInteriorLinkCoordinates_apply p).trans hx.symm)
  change (twistBoxPlane q.time q.val.1, (twistBoxHeight q.time : ℝ)) = x at he
  have h₁ : twistBoxPlane q.time q.val.1 = x.1 := congrArg Prod.fst he
  have h₂ : (twistBoxHeight q.time : ℝ) = x.2 := congrArg Prod.snd he
  change twistBoxPlaneIsotopy 1 q.time q.val.1 -
    twistBoxPlaneIsotopy 1 q.time (boxModelPuncture 1) =
    x.1 - leftInnerStrandProfile x.2
  rw [twistBoxPlaneIsotopy_one, twistBoxPlaneIsotopy_one, h₁, twistBoxPlane_apply_puncture,
    ← h₂, leftInnerStrandProfile_eq]

/-- The direction of the horizontal displacement from the left inner strand
in ambient coordinates (X, lines 947–961 and 1034–1035). -/
def twistInteriorPhysicalDirection : C(TwistInteriorComplement, Circle) :=
  twistInteriorPhysicalNormal.normalizeToCircle twistInteriorPhysicalNormal_ne

/-- The plane isotopy induces a homotopy from the direction in normalized coordinates
to the direction in ambient coordinates. Injectivity keeps the horizontal displacement
from the left inner strand nonzero (X, lines 947–961 and 1034–1035). -/
def twistInteriorPhysicalDirectionHomotopy :
    twistInteriorLinkDirection.Homotopy twistInteriorPhysicalDirection where
  toContinuousMap := twistInteriorRelativeFamily.normalizeToCircle twistInteriorRelativeFamily_ne
  map_zero_left p := Circle.ext (by
    let q := twistInteriorLinkCoordinates p
    have hn : twistInteriorPlacement q ∈ LinkComplement := by
      rw [twistInteriorLinkCoordinates_apply]
      exact p.val.property
    let u : ↥((range boxModelPuncture)ᶜ) :=
      ⟨q.val.1, (twistInteriorPlacement_mem_complement q).1 hn⟩
    change (twistInteriorRelativeFamily.normalizeToCircle twistInteriorRelativeFamily_ne
      (0, p) : ℂ) = (leftPunctureDirection u : ℂ)
    rw [ContinuousMap.coe_normalizeToCircle_apply, leftPunctureDirection_coe]
    have he : twistInteriorRelativeFamily (0, p) = (u : ℂ) - (-(1 / 2) : ℂ) := by
      change twistBoxPlaneIsotopy 0 q.time q.val.1 -
        twistBoxPlaneIsotopy 0 q.time (boxModelPuncture 1) = _
      rw [twistBoxPlaneIsotopy_zero, twistBoxPlaneIsotopy_zero]
      rfl
    rw [he])
  map_one_left p := rfl

/-- Given a longitude and a positive radius whose tube meridian lies in the interior
twist-box coordinates, regard that positive meridian as a based loop in their
intersection with the link complement (X, lines 947–961 and 1034–1035). -/
def knotTubeMeridianInTwistInterior (z : Circle) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (h : ∀ t : I, (knotTubeMeridian r hr hr' z t : AmbientSphere) ∈ range twistInteriorPlacement) :
    let a : TwistInteriorComplement := ⟨knotTubeMeridianCircle r hr hr' z 1,
      (knotTubeMeridian r hr hr' z).source ▸ h 0⟩
    Path a a :=
  let p := knotTubeMeridian r hr hr' z
  { toFun := fun t ↦ ⟨p t, h t⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }

/-- Given a positive tube meridian in the interior twist-box coordinates, take
its winding number about the left inner puncture in the moving plane
(X, lines 947–961 and 1034–1035). -/
def knotTubeMeridianDegree (z : Circle) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (h : ∀ t : I, (knotTubeMeridian r hr hr' z t : AmbientSphere) ∈ range twistInteriorPlacement) :
    ℤ :=
  Circle.degree ((knotTubeMeridianInTwistInterior z r hr hr' h).map
    twistInteriorLinkDirection.continuous)

/-- Given a positive tube meridian in the interior twist-box coordinates, its
winding number also equals the degree of the normalized horizontal displacement
from the left inner strand in ambient coordinates (X, lines 947–961 and 1034–1035). -/
theorem knotTubeMeridianDegree_eq_physicalDirection (z : Circle) (r : ℝ)
    (hr : 0 < r) (hr' : r ≤ 1)
    (h : ∀ t : I, (knotTubeMeridian r hr hr' z t : AmbientSphere) ∈ range twistInteriorPlacement) :
    knotTubeMeridianDegree z r hr hr' h =
      Circle.degree ((knotTubeMeridianInTwistInterior z r hr hr' h).map
        twistInteriorPhysicalDirection.continuous) := by
  let p := knotTubeMeridianInTwistInterior z r hr hr' h
  let H := twistInteriorPhysicalDirectionHomotopy
  let F : C(I × I, Circle) := H.toContinuousMap.comp
    ⟨fun q ↦ (q.1, p q.2), continuous_fst.prodMk (p.continuous.comp continuous_snd)⟩
  apply Circle.degree_eq_of_homotopy _ _ F
  · intro t
    exact H.map_zero_left (p t)
  · intro t
    exact H.map_one_left (p t)
  · intro t
    exact congrArg (fun u ↦ H (t, u)) (p.source.trans p.target.symm)

private theorem tubeTwistDirection_matches (z : Circle) {ε : ℝ} {hε : ε ≤ 1}
    (h : range (tubeBoxPlacement z hε) ⊆ range twistInteriorPlacement) (u : TubePuncturedBox ε) :
    tubeTwistDirection z h u =
      twistInteriorLinkDirection ⟨tubePuncturedBoxPlacement z hε u, h ⟨u.toBox, rfl⟩⟩ := by
  apply congrArg leftPunctureDirection
  apply Subtype.ext
  apply congrArg (fun x : TwistInterior ↦ x.val.1)
  apply twistInteriorPlacement_isOpenEmbedding.injective
  rw [tubeTwistInteriorCoordinates_placement, twistInteriorLinkCoordinates_apply]

private theorem tubeMeridianDegree_eq (z : Circle) {ε : ℝ} (hε : ε ≤ 1) (hp : 0 < ε)
    (h : range (tubeBoxPlacement z hε) ⊆ range twistInteriorPlacement)
    (hr' : ε / 2 ≤ 1)
    (hm : ∀ t : I, (knotTubeMeridian (ε / 2) (half_pos hp) hr' z t : AmbientSphere) ∈
      range twistInteriorPlacement) :
    Circle.degree ((tubeBoxLoop hp).map (tubeTwistDirection z h).continuous) =
      knotTubeMeridianDegree z (ε / 2) (half_pos hp) hr' hm := by
  apply Circle.degree_congr _ _
  intro t
  change tubeTwistDirection z h (tubeBoxLoop hp t) =
    twistInteriorLinkDirection ⟨knotTubeMeridian (ε / 2) (half_pos hp) hr' z t, hm t⟩
  rw [tubeTwistDirection_matches]
  apply congrArg twistInteriorLinkDirection
  exact Subtype.ext (tubeBoxLoop_apply_coe z hε hp t)

/-- At longitude `z`, every tube meridian circle of positive radius less than `ε`
lies in the interior twist-box coordinates (X, lines 947–961 and 1034–1035). -/
def KnotTubeMeridiansInTwist (z : Circle) (ε : ℝ) (hε : ε ≤ 1) : Prop :=
  ∀ (r : Ioo (0 : ℝ) ε) (u : Circle),
    (knotTubeMeridianCircle r.val r.property.1 (r.property.2.le.trans hε) z u : AmbientSphere) ∈
      range twistInteriorPlacement

/-- Given a positive radius below the bound for the tube, regard the corresponding
meridian circle as a map to the link complement in the interior twist-box
coordinates (X, lines 947–961 and 1034–1035). -/
def knotTubeMeridianCircleInTwist {z : Circle} {ε : ℝ} {hε : ε ≤ 1}
    (h : KnotTubeMeridiansInTwist z ε hε) (r : Ioo (0 : ℝ) ε) :
    C(Circle, TwistInteriorComplement) :=
  ⟨fun u ↦ ⟨knotTubeMeridianCircle r.val r.property.1 (r.property.2.le.trans hε) z u, h r u⟩,
    (knotTubeMeridianCircle r.val r.property.1
      (r.property.2.le.trans hε) z).continuous.subtype_mk _⟩

private def interpolateTubeRadius {ε : ℝ} (r s : Ioo (0 : ℝ) ε) (t : I) :
    Ioo (0 : ℝ) ε :=
  ⟨(1 - (t : ℝ)) * r.val + (t : ℝ) * s.val, by
    simpa only [smul_eq_mul] using
      (convex_Ioo (0 : ℝ) ε) r.property s.property (sub_nonneg.mpr t.property.2) t.property.1
        (sub_add_cancel 1 (t : ℝ))⟩

private theorem interpolateTubeRadius_continuous {ε : ℝ} (r s : Ioo (0 : ℝ) ε) :
    Continuous (interpolateTubeRadius r s) :=
  (show Continuous (fun t : I ↦ (1 - (t : ℝ)) * r.val + (t : ℝ) * s.val)
    by fun_prop).subtype_mk _

/-- Given two positive radii below the bound for the tube, linear interpolation
gives a homotopy of their meridian circles in the link complement in the interior
twist-box coordinates. The longitude and meridian angle stay fixed
(X, lines 947–961 and 1034–1035). -/
def knotTubeMeridianRadialHomotopyInTwist {z : Circle} {ε : ℝ} {hε : ε ≤ 1}
    (h : KnotTubeMeridiansInTwist z ε hε) (r s : Ioo (0 : ℝ) ε) :
    (knotTubeMeridianCircleInTwist h r).Homotopy (knotTubeMeridianCircleInTwist h s) where
  toFun p := knotTubeMeridianCircleInTwist h (interpolateTubeRadius r s p.1) p.2
  continuous_toFun := ((continuous_knotTubeMeridianCircle z).comp
    (((continuous_subtypeVal.comp ((interpolateTubeRadius_continuous r s).comp
      continuous_fst)).subtype_mk (fun p : I × Circle ↦
        ⟨(interpolateTubeRadius r s p.1).property.1,
          (interpolateTubeRadius r s p.1).property.2.le.trans hε⟩)).prodMk
            continuous_snd)).subtype_mk _
  map_zero_left u := by
    have e : interpolateTubeRadius r s 0 = r := Subtype.ext (by simp [interpolateTubeRadius])
    exact congrArg (fun radius ↦ knotTubeMeridianCircleInTwist h radius u) e
  map_one_left u := by
    have e : interpolateTubeRadius r s 1 = s := Subtype.ext (by simp [interpolateTubeRadius])
    exact congrArg (fun radius ↦ knotTubeMeridianCircleInTwist h radius u) e

/-- The radial homotopy is the actual normal circle at the interpolated radius
(X l.947–961, l.1034–1035). -/
theorem knotTubeMeridianRadialHomotopyInTwist_apply {z : Circle} {ε : ℝ} {hε : ε ≤ 1}
    (h : KnotTubeMeridiansInTwist z ε hε) (r s : Ioo (0 : ℝ) ε) (t : I) (u : Circle) :
    ((knotTubeMeridianRadialHomotopyInTwist h r s) (t, u) : LinkComplement) =
      knotTubeMeridianCircle ((1 - (t : ℝ)) * r.val + (t : ℝ) * s.val)
        (interpolateTubeRadius r s t).property.1
        ((interpolateTubeRadius r s t).property.2.le.trans hε) z u := rfl

/-- Given two positive radii below the same bound for the tube, the meridians
have the same winding number in the moving plane (X, lines 947–961 and 1034–1035). -/
theorem knotTubeMeridianDegree_eq_of_radial {z : Circle} {ε : ℝ} {hε : ε ≤ 1}
    (h : KnotTubeMeridiansInTwist z ε hε) (r s : Ioo (0 : ℝ) ε) :
    knotTubeMeridianDegree z r.val r.property.1 (r.property.2.le.trans hε)
      (fun t ↦ h r (Circle.expLoop t)) =
      knotTubeMeridianDegree z s.val s.property.1 (s.property.2.le.trans hε)
        (fun t ↦ h s (Circle.expLoop t)) := by
  let H := knotTubeMeridianRadialHomotopyInTwist h r s
  let F : C(I × I, Circle) := twistInteriorLinkDirection.comp
    (H.toContinuousMap.comp
      ⟨fun p ↦ (p.1, Circle.expLoop p.2),
        continuous_fst.prodMk (Circle.expLoop.continuous.comp continuous_snd)⟩)
  unfold knotTubeMeridianDegree
  apply Circle.degree_eq_of_homotopy _ _ F
  · intro t
    exact congrArg twistInteriorLinkDirection (H.map_zero_left (Circle.expLoop t))
  · intro t
    exact congrArg twistInteriorLinkDirection (H.map_one_left (Circle.expLoop t))
  · intro t
    exact congrArg (fun u ↦ twistInteriorLinkDirection (H (t, u)))
      (Circle.expLoop.source.trans Circle.expLoop.target.symm)

private theorem knotTubeMeridiansInTwist_of_tubeBox (z : Circle) {ε : ℝ} {hε : ε ≤ 1}
    (h : range (tubeBoxPlacement z hε) ⊆ range twistInteriorPlacement) (hp : 0 < ε) :
    KnotTubeMeridiansInTwist z ε hε := by
  intro r u
  let x : TubeBox ε := ⟨(0, r.val • (u : ℂ)), ⟨by constructor <;> linarith,
    mem_ball_zero_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg r.property.1.le,
      Circle.norm_coe, mul_one]; exact r.property.2)⟩⟩
  apply h
  refine ⟨x, ?_⟩
  change tubes 0 (⟨r.val • (u : ℂ), _⟩, Circle.exp 0 * z) =
    tubes 0 (⟨r.val • (u : ℂ), _⟩, z)
  rw [Circle.exp_zero, one_mul]

/-- Given an interior level and the tube longitude of its left inner puncture,
there is a positive radius bound such that every smaller positive tube meridian
lies in the interior twist-box coordinates and has the same moving-plane degree,
equal to `1` or `-1` (X, lines 947–961 and 1034–1035). -/
theorem leftInnerKnotTubeMeridianDegree_stable (a : I) (ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1)
    (z : Circle)
    (hz : link 0 z = twistInteriorPlacement ⟨(boxModelPuncture 1, (a : ℝ)), ha⟩) :
    ∃ (ε : ℝ) (hε : ε ≤ 1) (_ : 0 < ε) (h : KnotTubeMeridiansInTwist z ε hε) (n : ℤ),
      (n = 1 ∨ n = -1) ∧ ∀ r : Ioo (0 : ℝ) ε,
        knotTubeMeridianDegree z r.val r.property.1 (r.property.2.le.trans hε)
          (fun t ↦ h r (Circle.expLoop t)) = n := by
  let o : TwistInterior := ⟨(boxModelPuncture 1, (a : ℝ)), ha⟩
  have hU : range twistInteriorPlacement ∈ 𝓝 (link 0 z) :=
    twistInteriorPlacement_isOpenEmbedding.isOpen_range.mem_nhds ⟨o, hz.symm⟩
  obtain ⟨ε, hε, hp, _, h⟩ := exists_small_tubeBoxPlacement z hU zero_lt_one
  have hV : range (tubeBoxPlacement z hε) ∈ 𝓝 (twistInteriorPlacement o) := by
    refine (tubeBoxPlacement_isOpenEmbedding z hε).isOpen_range.mem_nhds ?_
    exact ⟨⟨(0, 0), ⟨⟨by linarith, hp⟩, mem_ball_self hp⟩⟩,
      (tubeBoxPlacement_center z hε hp).trans hz⟩
  obtain ⟨δ, hδ, hδrange⟩ := shrunkLeftCapLoop_range a ha hV
  have hq (t : I) : shrunkLeftCapLoop δ hδ a t ∈ range (tubePuncturedBoxPlacement z hε) :=
    tubePuncturedBoxPlacement_range z hε _ (hδrange t)
  obtain ⟨_, k, hk, _⟩ := tubeBoxLoop_conjugacy z hε hp h δ hδ a ha hq
  let hmem := knotTubeMeridiansInTwist_of_tubeBox z h hp
  let s : Ioo (0 : ℝ) ε := ⟨ε / 2, half_pos hp, half_lt_self hp⟩
  let n := knotTubeMeridianDegree z s.val s.property.1 (s.property.2.le.trans hε)
    (fun t ↦ hmem s (Circle.expLoop t))
  refine ⟨ε, hε, hp, hmem, n, ?_, fun r ↦ knotTubeMeridianDegree_eq_of_radial hmem r s⟩
  have hn := tubeMeridianDegree_eq z hε hp h (s.property.2.le.trans hε)
    (fun t ↦ hmem s (Circle.expLoop t))
  change Circle.degree ((tubeBoxLoop hp).map (tubeTwistDirection z h).continuous) = n at hn
  rw [hn] at hk
  exact Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm k n ▸ hk)

private theorem mapConjugationPower {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} {x' y' : Y} (hx : f x = x') (hy : f y = y')
    (p : Path x y) (a : Path y y) (b : Path x x) (n : ℤ)
    (h : PathGroup.conjPath p (pathClass a) = (pathClass b) ^ n) :
    PathGroup.conjPath ((p.map f.continuous).cast hx.symm hy.symm)
      (pathClass ((a.map f.continuous).cast hy.symm hy.symm)) =
        (pathClass ((b.map f.continuous).cast hx.symm hx.symm)) ^ n := by
  subst x'
  subst y'
  have he := congrArg (PathGroup.map f x) h
  simpa only [Path.cast_rfl_rfl, PathGroup.map_conjPath, PathGroup.map_pathClass, map_zpow] using he

set_option maxHeartbeats 800000 in
-- The endpoint casts compare the tube and twist-box coordinate maps.
set_option backward.isDefEq.respectTransparency false in
/-- Given the tube longitude of the left inner puncture at interior parameter `1 / 2`
and a positive radius bound, some smaller positive tube meridian has moving-plane
degree `n = ±1`. A path from the upper cap basepoint identifies the positive compact
boundary meridian with the `-n` power of the first upper cap meridian in path order
(X, lines 947–961 and 1028–1039). -/
theorem knotBoundaryMeridian_capTwistBase_orientation_bounded (w z : Circle)
    (hz : link 0 z = twistInteriorPlacement ⟨(boxModelPuncture 1, 1 / 2), by norm_num⟩)
    {R : ℝ} (hR : 0 < R) :
    ∃ (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
      (hm : ∀ t : I, (knotTubeMeridian r hr hr' z t : AmbientSphere) ∈
        range twistInteriorPlacement)
      (γ : Path capTwistBase (exteriorInComplement (knotMeridianBase w))),
      r < R ∧
      let n := knotTubeMeridianDegree z r hr hr' hm
      (n = 1 ∨ n = -1) ∧ PathGroup.conjPath γ
        (pathClass ((knotBoundaryMeridian w).map exteriorInComplement.continuous)) =
          (pathClass upperMeridian₁) ^ (-n) := by
  let a : I := ⟨1 / 2, by norm_num⟩
  have ha : (a : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num [a]
  let o : TwistInterior := ⟨(boxModelPuncture 1, (a : ℝ)), ha⟩
  have hU : range twistInteriorPlacement ∈ 𝓝 (link 0 z) := by
    refine twistInteriorPlacement_isOpenEmbedding.isOpen_range.mem_nhds ?_
    exact ⟨o, hz.symm⟩
  obtain ⟨ε, hε, hp, hεR, h⟩ := exists_small_tubeBoxPlacement z hU hR
  have hV : range (tubeBoxPlacement z hε) ∈ 𝓝 (twistInteriorPlacement o) := by
    refine (tubeBoxPlacement_isOpenEmbedding z hε).isOpen_range.mem_nhds ?_
    exact ⟨⟨(0, 0), ⟨⟨by linarith, hp⟩, mem_ball_self hp⟩⟩,
      (tubeBoxPlacement_center z hε hp).trans hz⟩
  obtain ⟨δ, hδ, hδrange⟩ := shrunkLeftCapLoop_range a ha hV
  let F := tubePuncturedBoxPlacement z hε
  let T := tubePuncturedBoxPlacement_isEmbedding z hε
  let cap := shrunkLeftCapLoop δ hδ a
  have hq (t : I) : cap t ∈ range F := tubePuncturedBoxPlacement_range z hε _ (hδrange t)
  let c := T.toHomeomorph.symm ⟨shrunkLeftCapBase δ hδ a, cap.source ▸ hq 0⟩
  let q := liftLoop T cap hq
  obtain ⟨p, n, hn, hpower⟩ := tubeBoxLoop_conjugacy z hε hp h δ hδ a ha hq
  have hr' : ε / 2 ≤ 1 := by linarith
  let s := knotTubeMeridianCircle (ε / 2) (half_pos hp) hr' z 1
  let l := knotTubeMeridian (ε / 2) (half_pos hp) hr' z
  have he₀ : F (tubeBoxBase hp) = s := by
    simpa only [Path.source] using tubeBoxLoop_apply_coe z hε hp 0
  have he₁ : F c = shrunkLeftCapBase δ hδ a :=
    congrArg Subtype.val (T.toHomeomorph.apply_symm_apply
      ⟨shrunkLeftCapBase δ hδ a, cap.source ▸ hq 0⟩)
  let p' := (p.map F.continuous).cast he₀.symm he₁.symm
  have hel : ((tubeBoxLoop hp).map F.continuous).cast he₀.symm he₀.symm = l := by
    apply Path.ext
    funext t
    exact tubeBoxLoop_apply_coe z hε hp t
  have heq : (q.map F.continuous).cast he₁.symm he₁.symm = cap := by
    apply Path.ext
    funext t
    exact liftLoop_map_apply T cap hq t
  have hpower' := mapConjugationPower F he₀ he₁ p q (tubeBoxLoop hp) n hpower
  rw [hel, heq] at hpower'
  obtain ⟨b, hb⟩ := upperMeridian₁_shrunkLeftCapLoop δ hδ a
  let k := b.trans p'.symm
  have hk : (PathGroup.conjPath k (pathClass l)) ^ n = (pathClass upperMeridian₁)⁻¹ := by
    rw [← map_zpow, ← hpower']
    change PathGroup.conjPath (b.trans p'.symm)
      (PathGroup.conjPath p' (pathClass cap)) = _
    rw [PathGroup.conjPath_trans, PathGroup.conjPath_symm, MulEquiv.symm_apply_apply]
    exact hb
  let longitudePath : Path w z := PathConnectedSpace.somePath _ _
  let v := knotBoundaryToTubeMeridian longitudePath (ε / 2) (half_pos hp) hr'
  have hv := knotBoundaryToTubeMeridian_pathClass longitudePath (ε / 2) (half_pos hp) hr'
  have hv' : PathGroup.conjPath v.symm
      (pathClass ((knotBoundaryMeridian w).map exteriorInComplement.continuous)) = pathClass l := by
    rw [PathGroup.conjPath_symm, ← hv, MulEquiv.symm_apply_apply]
  have hm (t : I) : (l t : AmbientSphere) ∈ range twistInteriorPlacement := by
    have hh := congrArg Subtype.val (tubeBoxLoop_apply_coe z hε hp t)
    change tubeBoxPlacement z hε (tubeBoxLoop hp t).toBox = (l t : AmbientSphere) at hh
    rw [← hh]
    exact h ⟨_, rfl⟩
  have hn' := hn
  rw [tubeMeridianDegree_eq z hε hp h hr' hm] at hn'
  refine ⟨ε / 2, half_pos hp, hr', hm, k.trans v.symm, by linarith, ?_⟩
  rw [PathGroup.conjPath_trans, hv']
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hn' with ⟨hn₀, hn₁⟩ | ⟨hn₀, hn₁⟩
  · refine ⟨Or.inl hn₁, ?_⟩
    rw [hn₀, zpow_one] at hk
    simpa only [hn₁, zpow_neg_one] using hk
  · refine ⟨Or.inr hn₁, ?_⟩
    rw [hn₀, zpow_neg_one] at hk
    simpa only [hn₁, inv_inv, neg_neg, zpow_one] using congrArg Inv.inv hk

/-- Given the longitude of the positive compact boundary meridian, a path from the
upper cap basepoint identifies it in path order with a power of the first upper cap
meridian. The exponent is the negative of the winding number of a sufficiently small
positive tube meridian in the moving plane (X, lines 947–961 and 1028–1039). -/
theorem knotBoundaryMeridian_capTwistBase_orientation (w : Circle) :
    ∃ (z : Circle) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
      (hm : ∀ t : I, (knotTubeMeridian r hr hr' z t : AmbientSphere) ∈
        range twistInteriorPlacement)
      (γ : Path capTwistBase (exteriorInComplement (knotMeridianBase w))),
      let n := knotTubeMeridianDegree z r hr hr' hm
      (n = 1 ∨ n = -1) ∧ PathGroup.conjPath γ
        (pathClass ((knotBoundaryMeridian w).map exteriorInComplement.continuous)) =
          (pathClass upperMeridian₁) ^ (-n) := by
  obtain ⟨z, hz⟩ := twistInteriorPlacement_innerLeft ⟨1 / 2, by norm_num⟩
  obtain ⟨r, hr, hr', hm, γ, _, hn, hγ⟩ :=
    knotBoundaryMeridian_capTwistBase_orientation_bounded w z hz zero_lt_one
  exact ⟨z, r, hr, hr', hm, γ, hn, hγ⟩

/-- Given a longitude on the surviving component, there is a path in the spherical link
complement from the upper cap basepoint to the positive compact boundary meridian basepoint.
In path order the former basepoint then gives the first upper cap meridian to exponent
`1` or `-1` (X, lines 947–961 and 1028–1039). -/
theorem knotBoundaryMeridian_capTwistBase (w : Circle) :
    ∃ γ : Path capTwistBase (exteriorInComplement (knotMeridianBase w)), ∃ n : ℤ,
      (n = 1 ∨ n = -1) ∧ PathGroup.conjPath γ
        (pathClass ((knotBoundaryMeridian w).map exteriorInComplement.continuous)) =
          (pathClass upperMeridian₁) ^ n := by
  obtain ⟨z, r, hr, hr', hm, γ, hn, h⟩ := knotBoundaryMeridian_capTwistBase_orientation w
  refine ⟨γ, -knotTubeMeridianDegree z r hr hr' hm, ?_, h⟩
  rcases hn with hp | hp <;> rw [hp] <;> norm_num

/-- Given a longitude on the surviving component, after change of basepoint to the upper
cap basepoint the positive compact boundary meridian gives the reversed first upper cap
loop to exponent `1` or `-1` in composition order (X, lines 947–961 and 1028–1039). -/
theorem knotBoundaryMeridian_capTwistBase_compOrder (w : Circle) :
    ∃ γ : Path capTwistBase (exteriorInComplement (knotMeridianBase w)), ∃ n : ℤ,
      (n = 1 ∨ n = -1) ∧ pathGroupEquiv (PathGroup.conjPath γ
        (pathClass ((knotBoundaryMeridian w).map exteriorInComplement.continuous))) =
          (FundamentalGroup.fromPath (.mk upperMeridian₁.symm)) ^ n := by
  obtain ⟨γ, n, hn, h⟩ := knotBoundaryMeridian_capTwistBase w
  refine ⟨γ, n, hn, ?_⟩
  rw [h, map_zpow, pathGroupEquiv_pathClass]

end ExoticS4.KnotBar.Satellite.FourPlat
