import ExoticS4.Paper.Manifold.SatelliteBoundaryHandleCut
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.Immersion.Differential

/-! # Smooth local foot disks at the satellite cuff corners

X l.1445–1451. Fixing the angular coordinate in each existing smooth
inner-cuff chart gives an embedded half-plane transverse to the bar boundary.
The half-plane passes through the corresponding corner of each actual foot.
These are local smooth replacements, not a global rounded foot or an isotopy
of the original foot. Compatibility on their overlaps with the regular
band remains a separate construction.
-/

open Set Topology TopologicalSpace Manifold TauCeti Filter
open scoped unitInterval ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk

open AnnulusEndpoint

/-- The existing inner-cuff chart in its actual smooth angular and half-space
coordinates, at a corner of either foot (X l.1445–1451). -/
def cornerCoordinates (p : ℕ) (hp : Odd p) (c u : Bool) :
    OpenPartialHomeomorph (Bar p hp) CornerSpace :=
  (InnerCorner.chart p hp c u).trans smoothCornerCoordinates.toOpenPartialHomeomorph

/-- The original cuff-corner coordinates are local smooth diffeomorphisms
in the actual bar atlas (X l.1445–1451). -/
theorem cornerCoordinates_local (p : ℕ) (hp : Odd p) (c u : Bool)
    {x : Bar p hp} (hx : x ∈ (cornerCoordinates p hp c u).source) :
    IsLocalDiffeomorphAt (𝓡∂ 3) CornerModel ∞ (cornerCoordinates p hp c u) x :=
  BarAtlas.inner_local p hp c u hx.1

private theorem cornerCoordinates_symm_smooth (p : ℕ) (hp : Odd p) (c u : Bool)
    {q : CornerSpace} (hq : q ∈ (cornerCoordinates p hp c u).target) :
    ContMDiffAt CornerModel (𝓡∂ 3) ∞ (cornerCoordinates p hp c u).symm q := by
  let e := cornerCoordinates p hp c u
  have hx : e.symm q ∈ e.source := e.map_target hq
  have h := cornerCoordinates_local p hp c u hx
  have he : e.symm ∘ e =ᶠ[𝓝 (e.symm q)] id := by
    filter_upwards [e.open_source.mem_nhds hx] with x hx'
    exact e.left_inv hx'
  have hc : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (e.symm ∘ e) (e.symm q) :=
    contMDiffAt_id.congr_of_eventuallyEq he
  have hi := (h.contMDiffAt_comp_iff le_rfl).mp hc
  change ContMDiffAt CornerModel (𝓡∂ 3) ∞ e.symm (e (e.symm q)) at hi
  rwa [e.right_inv hq] at hi

/-- The supplied corner chart and its inverse as a smooth partial
identification in the original atlas (X l.1445–1451). -/
def cornerPartialDiffeomorph (p : ℕ) (hp : Odd p) (c u : Bool) :
    PartialDiffeomorph (𝓡∂ 3) CornerModel (Bar p hp) CornerSpace ∞ where
  toPartialEquiv := (cornerCoordinates p hp c u).toPartialEquiv
  open_source := (cornerCoordinates p hp c u).open_source
  open_target := (cornerCoordinates p hp c u).open_target
  contMDiffOn_toFun := fun _ hx ↦
    (cornerCoordinates_local p hp c u hx).contMDiffAt.contMDiffWithinAt
  contMDiffOn_invFun := fun _ hq ↦
    (cornerCoordinates_symm_smooth p hp c u hq).contMDiffWithinAt

/-- The smooth two-dimensional half-plane model of a local foot disk
(X l.1445–1451). -/
abbrev footHalfPlaneModel := 𝓘(ℝ).prod (𝓡∂ 1)

private def angularSlice (θ : Circle) (q : ℝ × EuclideanHalfSpace 1) : CornerSpace :=
  ((θ, q.1), q.2)

private theorem angularSlice_smooth (θ : Circle) :
    ContMDiff footHalfPlaneModel CornerModel ∞ (angularSlice θ) :=
  (contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd

private theorem angularSlice_embedding (θ : Circle) : IsEmbedding (angularSlice θ) :=
  Function.LeftInverse.isEmbedding
    (f := fun q : CornerSpace ↦ (q.1.2, q.2)) (g := angularSlice θ)
    (fun _ ↦ rfl) (by fun_prop) (angularSlice_smooth θ).continuous

/-- The exact open half-plane domain on which the constant-angle disk is in
the original cuff chart (X l.1445–1451). -/
def cornerDiskDomain (p : ℕ) (hp : Odd p) (c u : Bool) (θ : Circle) :
    Opens (ℝ × EuclideanHalfSpace 1) :=
  ⟨angularSlice θ ⁻¹' (cornerCoordinates p hp c u).target,
    (cornerCoordinates p hp c u).open_target.preimage (angularSlice_smooth θ).continuous⟩

/-- A smooth local foot disk through the specified cuff corner in the
actual bar; its boundary is on the intrinsic bar boundary (X l.1445–1451). -/
def cornerDisk (p : ℕ) (hp : Odd p) (c u : Bool) (θ : Circle)
    (q : cornerDiskDomain p hp c u θ) : Bar p hp :=
  (cornerCoordinates p hp c u).symm (angularSlice θ q.val)

/-- The local replacement has exactly constant meridian angle in the
existing smooth cuff-corner coordinates (X l.1445–1451). -/
@[simp] theorem cornerDisk_coordinates (p : ℕ) (hp : Odd p) (c u : Bool) (θ : Circle)
    (q : cornerDiskDomain p hp c u θ) :
    cornerCoordinates p hp c u (cornerDisk p hp c u θ q) = ((θ, q.val.1), q.val.2) :=
  (cornerCoordinates p hp c u).right_inv q.property

/-- Each local replacement is smooth all the way to its boundary through
the cuff corner (X l.1445–1451). -/
theorem cornerDisk_smooth (p : ℕ) (hp : Odd p) (c u : Bool) (θ : Circle) :
    ContMDiff footHalfPlaneModel (𝓡∂ 3) ∞ (cornerDisk p hp c u θ) := by
  intro q
  exact (cornerCoordinates_symm_smooth p hp c u q.property).comp q
    ((angularSlice_smooth θ).comp contMDiff_subtypeVal).contMDiffAt

/-- Each local replacement is embedded in the actual bar, with the original
cuff chart as a left inverse to its coordinate inclusion (X l.1445–1451). -/
theorem cornerDisk_embedding (p : ℕ) (hp : Odd p) (c u : Bool) (θ : Circle) :
    IsEmbedding (cornerDisk p hp c u θ) := by
  let e := cornerCoordinates p hp c u
  let s : cornerDiskDomain p hp c u θ → e.target :=
    fun q ↦ ⟨angularSlice θ q.val, q.property⟩
  have hs : IsEmbedding s :=
    IsEmbedding.subtypeVal.of_comp_iff.mp
      ((angularSlice_embedding θ).comp IsEmbedding.subtypeVal)
  exact e.open_source.isOpenEmbedding_subtypeVal.isEmbedding.comp
    (e.toHomeomorphSourceTarget.symm.isEmbedding.comp hs)

/-- The local disk has injective differential also at its boundary. Thus
it is a genuine smooth disk germ, rather than only a smooth point map
(X l.1445–1451). -/
theorem cornerDisk_immersive (p : ℕ) (hp : Odd p) (c u : Bool) (θ : Circle)
    (q : cornerDiskDomain p hp c u θ) :
    Function.Injective (mfderiv footHalfPlaneModel (𝓡∂ 3) (cornerDisk p hp c u θ) q) := by
  let proj : CornerSpace → ℝ × EuclideanHalfSpace 1 := fun z ↦ (z.1.2, z.2)
  have hproj : ContMDiff CornerModel footHalfPlaneModel ∞ proj :=
    (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd
  have ha : Function.Injective (mfderiv footHalfPlaneModel CornerModel
      (angularSlice θ) q.val) :=
    mfderiv_injective_of_leftInverse (hproj.mdifferentiableAt (by simp))
      ((angularSlice_smooth θ).mdifferentiableAt (by simp)) (fun _ ↦ rfl)
  have hs : Function.Injective (mfderiv footHalfPlaneModel CornerModel
      (angularSlice θ ∘ Subtype.val) q) :=
    injective_mfderiv_comp ha
      (bijective_mfderiv_subtype_val q).injective
  have hi : IsLocalDiffeomorphAt CornerModel (𝓡∂ 3) ∞
      (cornerCoordinates p hp c u).symm (angularSlice θ q.val) :=
    isLocalDiffeomorphAt_of_eqOn (Φ := (cornerPartialDiffeomorph p hp c u).symm)
      q.property (fun _ _ ↦ rfl)
  exact injective_mfderiv_comp (hi.mfderivToContinuousLinearEquiv (by simp)).injective hs

/-- At the original cuff circle the smooth chart retains the angular
parameter and sends both transverse parameters to zero (X l.1445–1451). -/
theorem cornerCoordinates_cuff (p : ℕ) (hp : Odd p) (c u : Bool) (θ : Circle) :
    fromPants p hp (InnerCorner.cuff c θ, endpointHeight u) ∈
      (cornerCoordinates p hp c u).source ∧
    cornerCoordinates p hp c u
      (fromPants p hp (InnerCorner.cuff c θ, endpointHeight u)) = ((θ, 0), 0) := by
  obtain ⟨hs, he⟩ := InnerCorner.chart_cuff p hp c u θ
  refine ⟨⟨hs, mem_univ _⟩, ?_⟩
  change smoothCornerCoordinates (InnerCorner.chart p hp c u _) = _
  rw [he]
  exact Prod.ext rfl EuclideanHalfSpace.normalRay_zero

/-- Every angular disk domain contains the origin, so none of the local
replacements is empty at its intended cuff point (X l.1445–1451). -/
theorem cornerDiskDomain_zero (p : ℕ) (hp : Odd p) (c u : Bool) (θ : Circle) :
    (0, 0) ∈ cornerDiskDomain p hp c u θ := by
  obtain ⟨hs, he⟩ := cornerCoordinates_cuff p hp c u θ
  change angularSlice θ (0, 0) ∈ (cornerCoordinates p hp c u).target
  change ((θ, 0), 0) ∈ (cornerCoordinates p hp c u).target
  rw [← he]
  exact (cornerCoordinates p hp c u).map_source hs

/-- The local smooth disk passes through the same physical cuff point as
its original foot corner (X l.1445–1451). -/
theorem cornerDisk_zero (p : ℕ) (hp : Odd p) (c u : Bool) (θ : Circle) :
    cornerDisk p hp c u θ ⟨(0, 0), cornerDiskDomain_zero p hp c u θ⟩ =
      fromPants p hp (InnerCorner.cuff c θ, endpointHeight u) := by
  obtain ⟨hs, he⟩ := cornerCoordinates_cuff p hp c u θ
  change (cornerCoordinates p hp c u).symm ((θ, 0), 0) = _
  rw [← he]
  exact (cornerCoordinates p hp c u).left_inv hs

private theorem corner_boundary_iff (q : CornerSpace) :
    CornerModel.IsBoundaryPoint q ↔ q.2.val 0 = 0 := by
  rw [(cornerDiffeomorph.isLocalDiffeomorph q).isBoundaryPoint_iff (by simp),
    ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val]
  have h := TauCeti.ModelWithCorners.mem_boundary_euclideanHalfSpace_iff (n := 2)
    (e := OpenPartialHomeomorph.refl (EuclideanHalfSpace 3))
    (x := (cornerDiffeomorph q).val) (mem_univ _)
  exact h.trans (by rw [show
    ((OpenPartialHomeomorph.refl (EuclideanHalfSpace 3)) (cornerDiffeomorph q).val).val 0 =
      q.2.val 0 from EuclideanHalfSpace.collarDiffeomorph_apply_zero (k := ∞) 2 _])

/-- The local foot disk meets the intrinsic bar boundary in exactly its
half-plane boundary. The inward normal coordinate is unchanged by the
parametrization (X l.1445–1451). -/
theorem cornerDisk_mem_boundary_iff (p : ℕ) (hp : Odd p) (c u : Bool) (θ : Circle)
    (q : cornerDiskDomain p hp c u θ) :
    cornerDisk p hp c u θ q ∈ (𝓡∂ 3).boundary (Bar p hp) ↔ q.val.2.val 0 = 0 := by
  have hx := (cornerCoordinates p hp c u).map_target q.property
  have hl := cornerCoordinates_local p hp c u hx
  change (𝓡∂ 3).IsBoundaryPoint
    ((cornerCoordinates p hp c u).symm (angularSlice θ q.val)) ↔ _
  rw [hl.isBoundaryPoint_iff (by simp), corner_boundary_iff,
    (cornerCoordinates p hp c u).right_inv q.property]
  rfl

/-- The meridian angle of an actual foot at either inner cuff. Its imaginary
part is four times the retained normal parameter (X l.1445–1451). -/
def footCornerAngle (i : Fin 2) (c : Bool) : Circle :=
  ⟨4 * (arc (endpointHeight c).val (footLevel i).val - InnerCorner.holeCenter c), by
    apply mem_sphere_zero_iff_norm.mpr
    have hn : ‖arc (endpointHeight c).val (footLevel i).val - InnerCorner.holeCenter c‖ =
        1 / 4 := by
      cases c
      · simpa [endpointHeight, InnerCorner.holeCenter] using (arc_ends (footLevel i)).1
      · exact (arc_ends (footLevel i)).2
    rw [norm_mul, hn]
    norm_num⟩

private theorem footCornerAngle_cuff (i : Fin 2) (c : Bool) (t : I) :
    (pantsBlock (endpointHeight c, t, footLevel i)).1 =
      InnerCorner.cuff c (footCornerAngle i c) := by
  apply Subtype.ext
  rw [InnerCorner.cuff_coe]
  change arc _ _ = InnerCorner.holeCenter c + (1 / 4 : ℂ) *
    (4 * (arc _ _ - InnerCorner.holeCenter c))
  ring

/-- The smooth local replacement passes through the corresponding corner
of the actual retained foot, pointwise in the original bar (X l.1445–1451). -/
theorem cornerDisk_zero_eq_foot (p : ℕ) (hp : Odd p) (i : Fin 2) (c u : Bool) :
    cornerDisk p hp c u (footCornerAngle i c)
      ⟨(0, 0), cornerDiskDomain_zero p hp c u (footCornerAngle i c)⟩ =
      foot p hp i (endpointHeight c, endpointHeight u) := by
  rw [cornerDisk_zero]
  change fromPants p hp (InnerCorner.cuff c (footCornerAngle i c), endpointHeight u) =
    fromPants p hp (pantsBlock (endpointHeight c, endpointHeight u, footLevel i))
  exact congrArg (fromPants p hp)
    (Prod.ext (footCornerAngle_cuff i c (endpointHeight u)).symm rfl)

private theorem footCornerAngle_injective (c : Bool) :
    Function.Injective (fun i ↦ footCornerAngle i c) := by
  intro i j he
  have him := congrArg (fun θ : Circle ↦ (θ : ℂ).im) he
  have hc : (InnerCorner.holeCenter c).im = 0 := by
    cases c <;> norm_num [InnerCorner.holeCenter]
  change (4 * (arc _ _ - InnerCorner.holeCenter c)).im =
    (4 * (arc _ _ - InnerCorner.holeCenter c)).im at him
  norm_num [Complex.mul_im, Complex.sub_im, hc, arc] at him
  fin_cases i <;> fin_cases j <;> norm_num [footLevel] at *

/-- In each cuff chart the two smooth local foot disks are disjoint,
because their retained meridian angles differ (X l.1448–1451). -/
theorem cornerDisks_disjoint (p : ℕ) (hp : Odd p) (c u : Bool) :
    Pairwise fun i j ↦ Disjoint (range (cornerDisk p hp c u (footCornerAngle i c)))
      (range (cornerDisk p hp c u (footCornerAngle j c))) := by
  intro i j hij
  apply disjoint_range_iff.mpr
  intro a b he
  have hc := congrArg (cornerCoordinates p hp c u) he
  rw [cornerDisk_coordinates, cornerDisk_coordinates] at hc
  exact hij (footCornerAngle_injective c (congrArg (fun z : CornerSpace ↦ z.1.1) hc))

/-- All eight local replacements at the four corners of both feet are
pairwise disjoint in the actual bar. Distinct cuffs or endpoint heights
have disjoint original chart sources (X l.1448–1451). -/
theorem footCornerDisks_disjoint (p : ℕ) (hp : Odd p) :
    Pairwise fun a b : Fin 2 × (Bool × Bool) ↦
      Disjoint (range (cornerDisk p hp a.2.1 a.2.2 (footCornerAngle a.1 a.2.1)))
        (range (cornerDisk p hp b.2.1 b.2.2 (footCornerAngle b.1 b.2.1))) := by
  intro a b hab
  by_cases hc : a.2 = b.2
  · have hi : a.1 ≠ b.1 := fun h ↦ hab (Prod.ext h hc)
    rcases a with ⟨i, c, u⟩
    rcases b with ⟨j, d, v⟩
    change (c, u) = (d, v) at hc
    cases hc
    exact cornerDisks_disjoint p hp c u hi
  · apply disjoint_range_iff.mpr
    intro x y he
    have hx : cornerDisk p hp a.2.1 a.2.2 (footCornerAngle a.1 a.2.1) x ∈
        (InnerCorner.chart p hp a.2.1 a.2.2).source :=
      ((cornerCoordinates p hp a.2.1 a.2.2).map_target x.property).1
    have hy : cornerDisk p hp b.2.1 b.2.2 (footCornerAngle b.1 b.2.1) y ∈
        (InnerCorner.chart p hp b.2.1 b.2.2).source :=
      ((cornerCoordinates p hp b.2.1 b.2.2).map_target y.property).1
    exact disjoint_left.mp (InnerCorner.disjoint_chart_sources p hp hc) hx (he ▸ hy)

end ExoticS4.KnotBar.Satellite.MarkedSatellite.BandDisk
