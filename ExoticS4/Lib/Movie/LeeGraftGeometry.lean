module

public import ExoticS4.Lib.Movie.LeeOrientationSum
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.MayerVietoris
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus

/-!
# The sheets of a Lee graft along one circle

The union here is the carrier prescribed by `Filling.IsSubstAlong`. The piece
inside the input chart is cut at radius one, where it meets the outer sheet
in the actual link of the hole (F l.1294–1306, 1351–1354).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Set Metric Filter Topology Function
open scoped unitInterval ContinuousMap

variable {H : FramedLink → Type} {L : FramedLink}

/-- Truncate the conical filling at radius `r`. For a graft, the inner sheet
is inserted using the core at radius one (F l.1294–1306). -/
abbrev Core (G : BallFilling H L) (r : ℝ) :=
  {x : G.surface.carrier // ‖x.val‖ ≤ r}

/-- A radial cutoff is compact because the actual surface is closed in Euclidean space
(F l.1294–1306). -/
theorem compactSpace_core (G : BallFilling H L) (r : ℝ) : CompactSpace (Core G r) := by
  have h := G.isFramedSurface.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall (0 : E4) r)
  exact isCompact_iff_compactSpace.mp
    (by simpa only [Set.preimage, mem_closedBall_zero_iff] using h)

namespace EndRadius

variable {G : BallFilling H L} (e : EndRadius G)

private def cutoffScale (x : E4) : ℝ := e.radius / max e.radius ‖x‖

private theorem cutoffScale_eq_one {x : E4} (hx : ‖x‖ ≤ e.radius) :
    e.cutoffScale x = 1 := by
  simp [cutoffScale, max_eq_left hx, e.pos.ne']

private theorem cutoffScale_pos (x : E4) : 0 < e.cutoffScale x :=
  div_pos e.pos (e.pos.trans_le (le_max_left _ _))

private theorem norm_cutoff (x : E4) : ‖e.cutoffScale x • x‖ ≤ e.radius := by
  by_cases hx : ‖x‖ ≤ e.radius
  · simpa [e.cutoffScale_eq_one hx] using hx
  · have hn : 0 < ‖x‖ := e.pos.trans (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (e.cutoffScale_pos x).le,
      cutoffScale, max_eq_right (le_of_not_ge hx), div_mul_cancel₀ _ hn.ne']

private def cutoffHomotopy (t : I) (x : E4) : E4 :=
  (e.cutoffScale x + (t : ℝ) * (1 - e.cutoffScale x)) • x

private theorem cutoffHomotopy_mem (t : I) (x : G.surface.carrier) :
    e.cutoffHomotopy t x.val ∈ G.surface.carrier := by
  by_cases hx : ‖x.val‖ ≤ e.radius
  · simp [cutoffHomotopy, e.cutoffScale_eq_one hx, x.property]
  · have hle : e.radius ≤ ‖x.val‖ := le_of_not_ge hx
    have hnorm : 0 < ‖x.val‖ := e.pos.trans_le hle
    have hq : e.cutoffScale x.val ≤ 1 := by
      exact (div_le_one (e.pos.trans_le (le_max_left _ _))).2 (le_max_left _ _)
    have ht : 0 ≤ (t : ℝ) * (1 - e.cutoffScale x.val) :=
      mul_nonneg t.property.1 (sub_nonneg.mpr hq)
    have hp : 0 < e.cutoffScale x.val + (t : ℝ) * (1 - e.cutoffScale x.val) :=
      (e.cutoffScale_pos x.val).trans_le (le_add_of_nonneg_right ht)
    have hn : e.radius ≤ ‖e.cutoffHomotopy t x.val‖ := by
      rw [cutoffHomotopy, norm_smul, Real.norm_of_nonneg hp.le, add_mul]
      have hqval : e.cutoffScale x.val * ‖x.val‖ = e.radius := by
        rw [cutoffScale, max_eq_right hle, div_mul_cancel₀ _ hnorm.ne']
      exact hqval ▸ le_add_of_nonneg_right (mul_nonneg ht (norm_nonneg _))
    exact (e.cone _ hn).mpr ((L.smul_mem_cone _ hp _).mpr ((e.cone _ hle).mp x.property))

private theorem continuous_cutoffHomotopy : Continuous (uncurry (e.cutoffHomotopy)) := by
  have hq : Continuous e.cutoffScale :=
    continuous_const.div (continuous_const.max continuous_norm)
      fun _ => (e.pos.trans_le (le_max_left _ _)).ne'
  exact ((hq.comp continuous_snd).add (continuous_subtypeVal.comp continuous_fst |>.mul
    (continuous_const.sub (hq.comp continuous_snd)))).smul continuous_snd

/-- Cutting the conical end preserves the homotopy type of the actual punctured
surface. The homotopy fixes the whole compact core (F l.1294–1306). -/
@[no_expose] def coreHomotopyEquiv : G.surface.carrier ≃ₕ Core G e.radius where
  toFun := ⟨fun x => ⟨⟨e.cutoffHomotopy 0 x.val, e.cutoffHomotopy_mem 0 x⟩,
    by simpa [cutoffHomotopy] using e.norm_cutoff x.val⟩,
    ((e.continuous_cutoffHomotopy.comp (continuous_const.prodMk continuous_subtypeVal)).subtype_mk
      (e.cutoffHomotopy_mem 0)).subtype_mk (fun x => by
        change ‖e.cutoffHomotopy 0 x.val‖ ≤ e.radius
        simpa [cutoffHomotopy] using e.norm_cutoff x.val)⟩
  invFun := ⟨Subtype.val, continuous_subtypeVal⟩
  left_inv := ⟨{
    toFun := fun p => ⟨e.cutoffHomotopy p.1 p.2.val, e.cutoffHomotopy_mem p.1 p.2⟩
    continuous_toFun := (e.continuous_cutoffHomotopy.comp
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
    map_zero_left := fun _ => rfl
    map_one_left := fun x => Subtype.ext (by simp [cutoffHomotopy]) }⟩
  right_inv := by
    refine ⟨{
      toContinuousMap := ContinuousMap.snd
      map_zero_left := ?_
      map_one_left := fun _ => rfl }⟩
    intro x
    exact Subtype.ext (Subtype.ext (by simp [cutoffHomotopy, e.cutoffScale_eq_one x.property]))

/-- The conical retraction hits every point of the compact core (F l.1294–1306). -/
theorem coreHomotopyEquiv_surjective : Surjective e.coreHomotopyEquiv := by
  intro x
  exact ⟨x.val, Subtype.ext (Subtype.ext (by
    simp [coreHomotopyEquiv, cutoffHomotopy, e.cutoffScale_eq_one x.property]))⟩


/-- The conical cutoff restricts to a homotopy equivalence on each actual
sheet. Every track of the radial deformation stays in the sheet of its
initial point (F l.590–598, 1294–1306). -/
@[no_expose] def coreSheetHomotopyEquiv (c : Sheet G) :
    {x : G.surface.carrier // ConnectedComponents.mk x = c} ≃ₕ
      {x : Core G e.radius // ConnectedComponents.mk x.val = c} := by
  let A := e.coreHomotopyEquiv
  let H := A.left_inv.some
  let := (exists_fillingSurfaceAtlas G).choose
  let : LocallyConnectedSpace G.surface.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) G.surface.carrier
  have track (t : I) (x : G.surface.carrier) : ConnectedComponents.mk (H (t, x)) =
      ConnectedComponents.mk x := by
    have h := ConnectedComponents.continuous_coe.comp
      (H.continuous.comp (continuous_id.prodMk continuous_const) :
        Continuous (fun s : I => H (s, x)))
    exact (h.isConst_of_preconnectedSpace t 1).trans (congrArg _ (H.apply_one x))
  have cut (x : G.surface.carrier) :
      ConnectedComponents.mk (A x).val = ConnectedComponents.mk x :=
    (congrArg ConnectedComponents.mk (H.apply_zero x)).symm.trans (track 0 x)
  refine {
    toFun := ⟨fun x => ⟨A x.val, (cut x.val).trans x.property⟩,
      (A.continuous.comp continuous_subtypeVal).subtype_mk _⟩
    invFun := ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
    left_inv := ⟨{
      toFun := fun p => ⟨H (p.1, p.2.val), (track p.1 p.2.val).trans p.2.property⟩
      continuous_toFun := (H.continuous.comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
      map_zero_left := fun x => Subtype.ext (H.apply_zero x.val)
      map_one_left := fun x => Subtype.ext (H.apply_one x.val) }⟩
    right_inv := ⟨{
      toFun := fun p => p.2
      continuous_toFun := continuous_snd
      map_zero_left := ?_
      map_one_left := fun x => rfl }⟩ }
  intro x
  exact Subtype.ext (Subtype.ext (Subtype.ext (by
    simp [A, coreHomotopyEquiv, cutoffHomotopy, e.cutoffScale_eq_one x.val.property])))


theorem coreSheetHomotopyEquiv_surjective (c : Sheet G) :
    Surjective (e.coreSheetHomotopyEquiv c) := by
  intro x
  exact ⟨⟨x.val.val, x.property⟩, Subtype.ext (Subtype.ext (Subtype.ext (by
    change e.cutoffHomotopy 0 x.val.val.val = x.val.val.val
    simp [cutoffHomotopy, e.cutoffScale_eq_one x.val.property])))⟩

end EndRadius

variable {B : BallFilling H L} {i : Fin B.n} {G : BallFilling H (B.link i)}

/-- The outer carrier and the inserted carrier intersect in exactly the
image of the seam link, by the input collar and the open hole of `B`
(F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
theorem graft_intersection (hG : G.IsInUnitBall) :
    B.surface.carrier ∩ B.chart i '' (G.surface.carrier ∩ closedBall 0 1) =
      B.chart i '' linkSupport (B.link i) := by
  obtain ⟨r, hr, hcone⟩ := hG.2
  ext x
  constructor
  · rintro ⟨hx, y, ⟨hGy, hy⟩, rfl⟩
    have hy₁ : 1 ≤ ‖y‖ := le_of_not_gt fun h =>
      Set.disjoint_left.mp B.isFramedSurface.disjoint hx
        (mem_iUnion.mpr ⟨i, mem_image_of_mem _ (mem_ball_zero_iff.mpr h)⟩)
    exact ⟨y, ⟨((hcone y (hr.le.trans hy₁)).2.mp hGy),
      mem_sphere_zero_iff_norm.mpr (hy₁.antisymm' (mem_closedBall_zero_iff.mp hy))⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    let z : linkSupport (B.link i) := ⟨y, hy⟩
    have hy₁ : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp z.property.2
    exact ⟨(inputPoint B i z).property, y,
      ⟨(hcone y (hy₁ ▸ hr.le)).2.mpr z.property.1, sphere_subset_closedBall z.property.2⟩, rfl⟩

/-- The chart identifies the seam with the actual spherical link, preserving its
subspace topology (F l.1294–1306). -/
@[no_expose] def graftSeamHomeomorph (hG : G.IsInUnitBall) :
    linkSupport (B.link i) ≃ₜ
      ↥(B.surface.carrier ∩ B.chart i '' (G.surface.carrier ∩ closedBall 0 1)) := by
  let f : linkSupport (B.link i) → E4 := fun z => B.chart i z.val
  have hf : Continuous f := (B.isBallChart i).continuousOn.comp_continuous continuous_subtypeVal
    fun z => sphere_subset_closedBall z.property.2
  have hj : Injective f := by
    obtain ⟨U, -, hU, hinj, -⟩ := B.isBallChart i
    exact fun x y h => Subtype.ext (hinj (hU (sphere_subset_closedBall x.property.2))
      (hU (sphere_subset_closedBall y.property.2)) h)
  have hr : range f = B.chart i '' linkSupport (B.link i) := by
    change range (B.chart i ∘ Subtype.val) = _
    rw [range_comp, Subtype.range_coe]
  exact (hf.isClosedEmbedding hj).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (hr.trans (graft_intersection hG).symm))

/-- The unit sphere is an end cutoff for a filling collared inside that sphere
(F l.1294–1306). -/
def unitEndRadius {G : BallFilling H L} (hG : G.IsInUnitBall) : EndRadius G :=
  ⟨1, zero_lt_one, fun y hy =>
    (hG.2.choose_spec.2 y (hG.2.choose_spec.1.le.trans hy)).2⟩

variable {D : BallFilling H L} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}

/-- If the exterior shell and the inserted filling are connected, the actual graft
has one sheet. The common point is read on the seam circle (F l.1294–1306). -/
theorem graft_connected (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    [ConnectedSpace B.surface.carrier] [PreconnectedSpace G.surface.carrier]
    (seam : linkSupport (B.link i) ≃ₜ Circle) : ConnectedSpace D.surface.carrier := by
  apply isConnected_iff_connectedSpace.mp
  rw [graft.2.2.1]
  have hc : IsConnected B.surface.carrier := isConnected_iff_connectedSpace.mpr inferInstance
  let e := unitEndRadius hG
  let f : Core G e.radius → E4 := fun x => B.chart i x.val.val
  have hf : Continuous f := (B.isBallChart i).continuousOn.comp_continuous
    (continuous_subtypeVal.comp continuous_subtypeVal)
    fun x => mem_closedBall_zero_iff.mpr x.property
  have hrange : range (f ∘ e.coreHomotopyEquiv) =
      B.chart i '' (G.surface.carrier ∩ closedBall 0 1) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      let z := e.coreHomotopyEquiv y
      exact ⟨z.val.val, ⟨z.val.property, mem_closedBall_zero_iff.mpr z.property⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hball⟩, rfl⟩
      obtain ⟨z, hz⟩ := e.coreHomotopyEquiv_surjective
        ⟨⟨y, hy⟩, mem_closedBall_zero_iff.mp hball⟩
      exact ⟨z, congrArg f hz⟩
  have hi := isPreconnected_range (hf.comp e.coreHomotopyEquiv.continuous)
  rw [hrange] at hi
  have hs : (B.surface.carrier ∩ B.chart i '' (G.surface.carrier ∩ closedBall 0 1)).Nonempty := by
    rw [graft_intersection hG]
    exact ⟨_, mem_image_of_mem _ (seam.symm 1).property⟩
  exact ⟨hc.nonempty.mono subset_union_left, hc.isPreconnected.union' hs hi⟩

/-- Restrict the two orientations of the connected graft to the two sheets. The
condition on the pair is agreement on the unique seam circle. Both available
orientations restrict to the same reversal bit on each side (Ren–Willis l.428–438). -/
def connectedGraftOrientations [Unique (Sheet B)] [Unique (Sheet G)] [Unique (Sheet D)] :
    (Sheet D → Bool) ≃ {p : (Sheet B → Bool) × (Sheet G → Bool) // p.1 default = p.2 default} where
  toFun s := ⟨(fun _ => s default, fun _ => s default), rfl⟩
  invFun p := fun _ => p.val.1 default
  left_inv s := funext fun c => congrArg s (Subsingleton.elim default c)
  right_inv p := Subtype.ext (Prod.ext
    (funext fun c => congrArg p.val.1 (Subsingleton.elim default c))
    (funext fun c => p.property.trans (congrArg p.val.2 (Subsingleton.elim default c))))

open TauCeti

/-- The three rational Betti numbers used in the surface formula (Ren–Willis l.433–438). -/
private def euler012 (X : Type) [TopologicalSpace X] : ℤ :=
  (bettiNumber ℚ X 0 : ℤ) - bettiNumber ℚ X 1 + bettiNumber ℚ X 2

private theorem euler012_graftCore (F : BallFilling H L) (e : EndRadius F)
    [Subsingleton (Sheet F)] (c : Sheet F) : sheetEuler F c = euler012 (Core F e.radius) := by
  have hall : {x : F.surface.carrier | ConnectedComponents.mk x = c} = univ :=
    eq_univ_of_forall fun _ => Subsingleton.elim _ _
  let h := (Homeomorph.setCongr hall).trans (Homeomorph.Set.univ F.surface.carrier)
  let d : {x : F.surface.carrier // ConnectedComponents.mk x = c} ≃ₕ Core F e.radius :=
    h.toHomotopyEquiv.trans e.coreHomotopyEquiv
  change euler012 {x : F.surface.carrier // ConnectedComponents.mk x = c} = _
  rw [euler012, euler012, d.bettiNumber_eq ℚ 0, d.bettiNumber_eq ℚ 1, d.bettiNumber_eq ℚ 2]

private theorem eulerChar_eq_euler012 (X : Type) [TopologicalSpace X] [FiniteCWType X]
    (vanish : ∀ n ≥ 3, bettiNumber ℚ X n = 0) : eulerChar X = euler012 X := by
  rw [eulerChar_eq_finsum_finrank_singularHomology X ℚ]
  simp only [← bettiNumber_def]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 3) _ (fun n hn => by
    by_contra h
    exact hn (by simp [vanish n (Nat.le_of_not_lt (by simpa using h))]))]
  simp [Finset.sum_range_succ, euler012, sub_eq_add_neg]

/-- A finite two-dimensional model of the compact core computes the connected sheet
Euler number (Ren–Willis Prop. 2.8(5), equation (12)). -/
theorem sheetEuler_eq_eulerChar_core (F : BallFilling H L) (e : EndRadius F)
    [Subsingleton (Sheet F)] [FiniteCWType (Core F e.radius)] (c : Sheet F)
    (vanish : ∀ n ≥ 3, bettiNumber ℚ (Core F e.radius) n = 0) :
    sheetEuler F c = eulerChar (Core F e.radius) :=
  (euler012_graftCore F e c).trans (eulerChar_eq_euler012 _ vanish).symm

/-- Euler additivity on the connected graft, using a collar-thickened open cover of its
actual carrier. The cover comparisons identify its pieces with the compact cores and
its overlap with the seam link. Finite CW type and the degree-two bound are needed
for the three Betti numbers used by `sheetEuler` (F l.1294–1306, 1351–1354;
Ren–Willis Prop. 2.8(5), equation (12)). -/
theorem sheetEuler_graft_of_openCover (hG : G.IsInUnitBall) (b : EndRadius B) (d : EndRadius D)
    [Subsingleton (Sheet B)] [Subsingleton (Sheet G)] [Subsingleton (Sheet D)]
    (cB : Sheet B) (cG : Sheet G) (cD : Sheet D)
    [FiniteCWType (Core B b.radius)] [FiniteCWType (Core G (unitEndRadius hG).radius)]
    [FiniteCWType (Core D d.radius)]
    (hB : ∀ n ≥ 3, bettiNumber ℚ (Core B b.radius) n = 0)
    (hi : ∀ n ≥ 3, bettiNumber ℚ (Core G (unitEndRadius hG).radius) n = 0)
    (hD : ∀ n ≥ 3, bettiNumber ℚ (Core D d.radius) n = 0)
    {U V : Set D.surface.carrier} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (outer : U ≃ₕ Core B b.radius) (inner : V ≃ₕ Core G (unitEndRadius hG).radius)
    (overlap : ↥(U ∩ V) ≃ₕ linkSupport (B.link i)) (seam : linkSupport (B.link i) ≃ₜ Circle) :
    sheetEuler D cD = sheetEuler B cB + sheetEuler G cG := by
  let := d.coreHomotopyEquiv.finiteCWType
  let := outer.finiteCWType
  let := inner.finiteCWType
  let circ := overlap.trans seam.toHomotopyEquiv
  let := circ.finiteCWType
  have h := eulerChar_add_eulerChar_inter_of_union_eq_univ hU hV hUV
  rw [d.coreHomotopyEquiv.eulerChar_eq, circ.eulerChar_eq, eulerChar_circle, add_zero,
    outer.eulerChar_eq, inner.eulerChar_eq, eulerChar_eq_euler012 _ hD,
    eulerChar_eq_euler012 _ hB, eulerChar_eq_euler012 _ hi] at h
  rw [euler012_graftCore D d cD, euler012_graftCore B b cB,
    euler012_graftCore G (unitEndRadius hG) cG]
  exact h

end ExoticS4.Movie.LeeFilling
