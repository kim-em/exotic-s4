module

public import ExoticS4.Lib.Gluing.Sweep
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalIndex

/-!
# The integral Thom collapse on a cut torus

X l.2228–2235 restricts the chosen integral lift to a torus and evaluates the
result on its fundamental class. Hurewicz detects the collapse before applying
the classifying map of the normal sphere.
-/

@[expose] public noncomputable section

namespace ExoticS4

open ContinuousMap TauCeti CategoryTheory
open scoped Topology.Homotopy

/-- The based normal generator of an integral Thom model is injective on
integral second homology (X l.2228–2235, F l.220–228). -/
theorem ThomModel.sphere_injective_H₂ (T : ThomModel) :
    Function.Injective (singularHomologyMap ℤ 2 T.sphere) :=
  let e : OnePoint E2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp)
  letI := e.toHomotopyEquiv.simplyConnectedSpace_of_sphere_euclideanSpace (n := 2) le_rfl
  let hS := fun j (hj : j < 2) =>
    subsingleton_homotopyGroup_of_lt_two (OnePoint.infty : OnePoint E2) hj
  let hK := fun j (hj : j < 2) => T.isK₂.subsingleton_homotopyGroup (Nat.ne_of_lt hj)
  let S := HomotopyGroup.hurewiczAddEquiv (n := 0) hS
  let K := HomotopyGroup.hurewiczAddEquiv (n := 0) hK
  have square (a) :=
    HomotopyGroup.hurewiczAddEquiv_naturality (n := 0) hS hK T.sphere T.sphere_infty a
  fun x y h =>
    let a := S.symm x
    let b := S.symm y
    have h' : singularHomologyMap ℤ 2 T.sphere (S a) =
        singularHomologyMap ℤ 2 T.sphere (S b) :=
      (congrArg (singularHomologyMap ℤ 2 T.sphere) (S.apply_symm_apply x)).trans
        (h.trans (congrArg (singularHomologyMap ℤ 2 T.sphere) (S.apply_symm_apply y)).symm)
    have hab := K.injective ((square a).symm.trans (h'.trans (square b)))
    have eq : a = b :=
      Additive.toMul.injective (T.sphere_generator.1 (Additive.ofMul.injective hab))
    (S.apply_symm_apply x).symm.trans ((congrArg S eq).trans (S.apply_symm_apply y))

/-- The normal-sphere collapse of an integrally lifted presentation kills
second homology. The nullhomotopy supplied by the lift is in the
classifying space, so detection on the normal sphere is needed
(X l.2228–2235). -/
theorem FramedLift.collapse_H₂ {T : ThomModel} {W : Type} [TopologicalSpace W]
    {S : SurfaceData W} (L : FramedLift T S) :
    singularHomologyMap ℤ 2 L.collapse = 0 :=
  let pt := ContinuousMap.const W PUnit.unit
  let base := ContinuousMap.const PUnit T.zero
  haveI : Subsingleton (((singularChains ℤ).obj (TopCat.of PUnit)).homology 2) :=
    ModuleCat.subsingleton_of_isZero (isZero_singularHomologyFunctor_of_contractibleSpace
      (ModuleCat.of ℤ ℤ) (TopCat.of PUnit) (by decide : 2 ≠ 0))
  have h := singularHomologyMap_eq_of_homotopic ℤ 2 ⟨L.path.symm⟩
  LinearMap.ext fun x => T.sphere_injective_H₂ <| calc
    _ = singularHomologyMap ℤ 2 (T.sphere.comp L.collapse) x :=
      (singularHomologyMap_comp T.sphere L.collapse x).symm
    _ = singularHomologyMap ℤ 2 (base.comp pt) x := LinearMap.congr_fun h x
    _ = singularHomologyMap ℤ 2 base (singularHomologyMap ℤ 2 pt x) :=
      singularHomologyMap_comp base pt x
    _ = singularHomologyMap ℤ 2 base 0 := congrArg _ (Subsingleton.elim _ _)
    _ = 0 := map_zero _
    _ = _ := (map_zero _).symm

private theorem degree_zero_of_H₂ {M N E F : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    (o : HomologicalOrientation M E 2) (o' : HomologicalOrientation N F 2)
    (hE : Module.finrank ℝ E = 2) (hF : Module.finrank ℝ F = 2)
    (f : C(M, N)) (h : singularHomologyMap ℤ 2 f = 0) : o.degree o' hE f = 0 :=
  let α := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).mapIso
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso
  let eqv := (α.app (TopCat.of N)).toLinearEquiv
  have image : o.mapFundamentalClass hE f = 0 :=
    (o.mapFundamentalClass_def hE f).trans <| eqv.injective
      ((ConcreteCategory.congr_hom (α.hom.naturality (TopCat.ofHom f))
        (o.fundamentalClass hE)).trans
        ((LinearMap.congr_fun h _).trans (map_zero eqv).symm))
  (o'.fundamentalClassEquiv hF).injective
    ((o'.fundamentalClassEquiv_apply hF _).trans
      ((o.mapFundamentalClass_eq_degree_smul o' hE hF f).symm.trans
        (image.trans (map_zero _).symm)))

section FiniteProfile

variable {M N E F : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    (o : HomologicalOrientation M E 2) (o' : HomologicalOrientation N F 2)
    (hE : Module.finrank ℝ E = 2) (hF : Module.finrank ℝ F = 2) (e : OnePoint E2 ≃ₜ N)

include hE hF in
/-- Evaluate a finite profile on a compact oriented cut surface. The support is
the zero fibre of its actual lifted normal collapse (X l.2228–2235). -/
theorem FramedLift.sum_localIndex {T : ThomModel} {A : SurfaceData M} (L : FramedLift T A)
    (points : Finset M) (hp : A.carrier = ↑points) :
    ∑ x ∈ points, o.localIndex o' (e.toContinuousMap.comp L.collapse) x = 0 := by
  let f := e.toContinuousMap.comp L.collapse
  have fiber : f ⁻¹' {e ((0 : E2) : OnePoint E2)} = ↑points :=
    (Set.ext fun _ => e.injective.eq_iff).trans (L.zero_fiber.trans hp)
  have finite := fiber.symm ▸ points.finite_toSet
  have indices := o.degree_eq_sum_localIndex o' hE hF f.continuous.isProperMap finite
  have eq : finite.toFinset = points := Finset.coe_injective (finite.coe_toFinset.trans fiber)
  have zero : singularHomologyMap ℤ 2 f = 0 :=
    LinearMap.ext fun x => (singularHomologyMap_comp e.toContinuousMap L.collapse x).trans
      ((congrArg (singularHomologyMap ℤ 2 e.toContinuousMap)
        (LinearMap.congr_fun L.collapse_H₂ x)).trans (map_zero _))
  exact eq ▸ indices.symm.trans (degree_zero_of_H₂ o o' hE hF f zero)

end FiniteProfile

/-- Along either bank of a collared cut, the endpoint indices sum to zero
on the same marked profile (F l.254–266, X l.2228–2235). -/
theorem Cut.Seam.PieceTangle.sum_boundary_localIndex {X : ClosedSmooth4} {cut : Cut X}
    {S : cut.Seam} {T : ThomModel} {p : S.LiftedEndpoints T} {side : Cut.Side}
    (b : S.PieceTangle side p) {N E F : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ConnectedSpace N] [T2Space S.carrier] [CompactSpace S.carrier]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S.carrier]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    (o : HomologicalOrientation S.carrier E 2) (o' : HomologicalOrientation N F 2)
    (hE : Module.finrank ℝ E = 2) (hF : Module.finrank ℝ F = 2) (e : OnePoint E2 ≃ₜ N) :
    ∑ x ∈ p.ends.points, o.localIndex o'
      (e.toContinuousMap.comp (b.lift.collapse.comp (S.boundaryInclusion side))) x = 0 :=
  (b.lift.pullback (S.boundaryInclusion side)).sum_localIndex o o' hE hF e p.ends.points
    ((congrArg SurfaceData.carrier b.germ_eq).trans p.carrier_eq)

namespace SweepGeometry

variable {W : Type} [TopologicalSpace W] {T : ThomModel} (G : SweepGeometry W T)

/-- The continuous placement of an interior torus slice (X l.2228–2235). -/
def sliceMap (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    C(Circle × Circle, W) :=
  letI := G.charted
  ⟨fun x => G.collar t (x, s), (G.collar t).toOpenPartialHomeomorph.continuousOn.comp_continuous
    (continuous_id.prodMk continuous_const) (fun x => G.collar_source t ▸ ⟨Set.mem_univ x, hs⟩)⟩

variable {G} (p : G.LiftedPresentation)

/-- The zero fibre of the restricted collapse is exactly the collection
of colored feet of the original geometric tangle (X l.2228–2235). -/
theorem slice_zero_fiber (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    (p.lift.collapse.comp (G.sliceMap t hs)) ⁻¹' {((0 : E2) : OnePoint E2)} =
      ⋃ i, p.feet t s i :=
  Set.ext fun x => (Set.ext_iff.mp p.lift.zero_fiber (G.collar t (x, s))).trans
    ((Set.ext_iff.mp p.carrier_eq (G.collar t (x, s))).trans
      (by simp only [Set.mem_iUnion, LiftedPresentation.feet, Set.mem_ofPred_eq]))

/-- In the one-color case (or for a separately lifted color) this is the
zero fibre counted by that color's geometric width (X l.2032–2035, 2233–2235). -/
theorem slice_zero_fiber_single [Subsingleton (Fin G.numColors)] (i : Fin G.numColors)
    (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    (p.lift.collapse.comp (G.sliceMap t hs)) ⁻¹' {((0 : E2) : OnePoint E2)} =
      p.feet t s i :=
  letI : Nonempty (Fin G.numColors) := ⟨i⟩
  (slice_zero_fiber p t hs).trans (Set.iUnion_eq_const fun j =>
    congrArg (p.feet t s) (Subsingleton.elim j i))

/-- On any transverse level the collapse has a finite zero fibre
(X l.2228–2235). -/
theorem slice_zero_fiber_finite (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1)
    (h : p.Transverse t s) :
    ((p.lift.collapse.comp (G.sliceMap t hs)) ⁻¹' {((0 : E2) : OnePoint E2)}).Finite :=
  (slice_zero_fiber p t hs).symm ▸ Set.finite_iUnion fun i =>
    @Set.toFinite _ (p.feet t s i)
      (@Finite.of_equiv _ _ (h i).1 (p.feetEquivConfiguration t hs i).symm)

/-- Read the actual normal collapse on the selected torus in a sphere
chart. The finite zero fibre consists of the colored feet (X l.2228–2235). -/
def sliceCollapse {N : Type} [TopologicalSpace N] (e : OnePoint E2 ≃ₜ N)
    (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) : C(Circle × Circle, N) :=
  e.toContinuousMap.comp (p.lift.collapse.comp (G.sliceMap t hs))

/-- The sphere chart retains the finite fibre of the collapse (X l.2228–2235). -/
theorem sliceCollapse_fiber {N : Type} [TopologicalSpace N] (e : OnePoint E2 ≃ₜ N)
    (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) :
    sliceCollapse p e t hs ⁻¹' {e ((0 : E2) : OnePoint E2)} =
      (p.lift.collapse.comp (G.sliceMap t hs)) ⁻¹' {((0 : E2) : OnePoint E2)} :=
  Set.ext fun _ => e.injective.eq_iff

/-- Product charts on the two circle coordinates of the cut torus (X l.2228–2235). -/
local instance : ChartedSpace SweepNormal (Circle × Circle) :=
  prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (EuclideanSpace ℝ (Fin 1)) Circle

/-- The geometric local indices of all transverse feet sum to zero on the
cut torus. For separated colors this calculation applies to each separately
lifted color of X l.2032–2035, 2228–2235. -/
theorem sum_foot_localIndex {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F N] (o : HomologicalOrientation (Circle × Circle) SweepNormal 2)
    (o' : HomologicalOrientation N F 2) (hF : Module.finrank ℝ F = 2) (e : OnePoint E2 ≃ₜ N)
    (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (h : p.Transverse t s) :
    let f := sliceCollapse p e t hs
    let finite := (sliceCollapse_fiber p e t hs).symm ▸ slice_zero_fiber_finite p t hs h
    ∑ x ∈ finite.toFinset, o.localIndex o' f x = 0 :=
  let finite := (sliceCollapse_fiber p e t hs).symm ▸ slice_zero_fiber_finite p t hs h
  have dim : Module.finrank ℝ SweepNormal = 2 := by simp [SweepNormal, Module.finrank_prod]
  let L := p.lift.pullback (G.sliceMap t hs)
  L.sum_localIndex o o' dim hF e finite.toFinset
    (L.zero_fiber.symm.trans ((sliceCollapse_fiber p e t hs).symm.trans finite.coe_toFinset.symm))

/-- The individual color with the defining germ of the given framed link.
X l.2032–2035, 2228–2235 uses a separate integral lift of each such surface. -/
def LiftedPresentation.colorSurface (i : Fin G.numColors) : SurfaceData W :=
  ⟨p.wire i, p.surface.f⟩

/-- In the single-color version of Theorem 5.A the lift already carried by
the presentation supplies the required individual lift (X l.2034–2035). -/
def LiftedPresentation.singleColorLift [Subsingleton (Fin G.numColors)] (i : Fin G.numColors) :
    FramedLift T (p.colorSurface i) :=
  letI : Nonempty (Fin G.numColors) := ⟨i⟩
  have carrier : p.surface.carrier = p.wire i :=
    p.carrier_eq.trans (Set.iUnion_eq_const fun j => congrArg p.wire (Subsingleton.elim j i))
  { collapse := p.lift.collapse
    tube := p.lift.tube
    isOpen_tube := p.lift.isOpen_tube
    carrier_subset := carrier.symm.subset.trans p.lift.carrier_subset
    normal := p.lift.normal
    zero_fiber := p.lift.zero_fiber.trans carrier
    outside := p.lift.outside
    path := p.lift.path }

section Color

variable {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    (o : HomologicalOrientation (Circle × Circle) SweepNormal 2)
    (o' : HomologicalOrientation N F 2) (hF : Module.finrank ℝ F = 2) (e : OnePoint E2 ≃ₜ N)
    (t : Fin G.numCuts) {s : ℝ} (hs : s ∈ Set.Ioo (-1 : ℝ) 1) (h : p.Transverse t s)

include hF in
/-- The compact cut torus has index sum zero for each separately lifted
color, even when the other colors also meet the torus (X l.2228–2235). -/
theorem sum_color_localIndex (i : Fin G.numColors) (L : FramedLift T (p.colorSurface i))
    [Fintype (p.feet t s i)] :
    ∑ x : p.feet t s i, o.localIndex o'
      (e.toContinuousMap.comp (L.collapse.comp (G.sliceMap t hs))) x.val = 0 := by
  have dim : Module.finrank ℝ SweepNormal = 2 := by simp [SweepNormal, Module.finrank_prod]
  let points := (p.feet t s i).toFinset
  exact (Finset.sum_set_coe (p.feet t s i)).trans
    ((L.pullback (G.sliceMap t hs)).sum_localIndex o o' dim hF e points
      (Set.coe_toFinset (p.feet t s i)).symm)

include hF h in
/-- The per-color lifts remove the global counting hypothesis in the balanced
width condition. It suffices to calibrate the local degree against the chosen
normal determinant at each foot (X l.2233–2236, F l.2814–2817). -/
theorem balanced_of_localIndex (L : ∀ i, FramedLift T (p.colorSurface i))
    (calibrate : ∀ i (x : p.feet t s i), o.localIndex o'
      (e.toContinuousMap.comp ((L i).collapse.comp (G.sliceMap t hs))) x.val =
        (SignType.sign (p.footDet t s x.val) : ℤ)) : p.Balanced t s := by
  classical
  intro i
  let : Finite (p.configuration (G.slice t s) i) := (h i).1
  let : Finite (p.feet t s i) := Finite.of_equiv _ (p.feetEquivConfiguration t hs i).symm
  let := Fintype.ofFinite (p.feet t s i)
  have signed (x : p.feet t s i) : (SignType.sign (p.footDet t s x.val) : ℤ) =
      (if 0 < p.footDet t s x.val then 1 else 0) -
      (if p.footDet t s x.val < 0 then 1 else 0) := by
    rcases lt_trichotomy (p.footDet t s x.val) 0 with hn | hz | hp
    · simp [sign_neg hn, hn, hn.not_gt]
    · simp [hz]
    · simp [sign_pos hp, hp, hp.not_gt]
  have count := sum_color_localIndex p o o' hF e t hs i (L i)
  simp only [calibrate, signed, Finset.sum_sub_distrib, Finset.sum_boole, sub_eq_zero] at count
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using (Int.ofNat_inj.mp count)

end Color

/-- At separated colours, use the specified lift for each summand of the
signed count. The F:4.4 leading arrow is then a denominator at any positive
component with calibrated transverse feet (X l.2228–2237). -/
theorem leading_of_colorLocalIndex {k : Type} [Field k] {X : ClosedSmooth4} {orX : X.Orientation}
    {cut : Cut X} {face : FaceTheory k orX cut T} {Y : SweepFaceGeometry face}
    (S : SweepTheory k face Y)
    (q : Y.geometry.AdaptedPresentation) (t : Fin Y.geometry.numCuts) (i : Fin Y.geometry.numColors)
    {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    (o : HomologicalOrientation (Circle × Circle) SweepNormal 2)
    (o' : HomologicalOrientation N F 2) (hF : Module.finrank ℝ F = 2) (e : OnePoint E2 ≃ₜ N)
    (band : q.toLiftedPresentation.IdentityBand t) (width : 0 < q.width t i)
    (calibrate : ∀ j (x : q.toLiftedPresentation.feet t 0 j),
      o.localIndex o' (e.toContinuousMap.comp
        ((q.colorLift j).collapse.comp (Y.geometry.sliceMap t (s := 0) (by norm_num)))) x.val =
        (SignType.sign (q.toLiftedPresentation.footDet t 0 x.val) : ℤ)) :
    (Strict.LowerWidth.thick (S.perfectPage.generators Y q t i)).trW
      (S.perfectPage.leadingArrow Y q t i (S.collarReading q t i)) :=
  S.atCuts.leading q t i band
    (balanced_of_localIndex q.toLiftedPresentation o o' hF e t (by norm_num) (q.transverse t)
      q.colorLift calibrate) width

/-- On a positive single-color cut, the integral lift already present in the
presentation supplies the global balance used by F:4.4 once the two local sign
conventions agree. The leading arrow then becomes invertible in the
lower-width quotient (X l.2233–2238). -/
theorem leading_of_localIndex {k : Type} [Field k] {X : ClosedSmooth4} {orX : X.Orientation}
    {cut : Cut X} {face : FaceTheory k orX cut T} {Y : SweepFaceGeometry face}
    (S : SweepTheory k face Y) [Subsingleton (Fin Y.geometry.numColors)]
    (q : Y.geometry.AdaptedPresentation) (t : Fin Y.geometry.numCuts) (i : Fin Y.geometry.numColors)
    {N F : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [ChartedSpace F N]
    (o : HomologicalOrientation (Circle × Circle) SweepNormal 2)
    (o' : HomologicalOrientation N F 2) (hF : Module.finrank ℝ F = 2) (e : OnePoint E2 ≃ₜ N)
    (band : q.toLiftedPresentation.IdentityBand t) (width : 0 < q.width t i)
    (calibrate : ∀ j (x : q.toLiftedPresentation.feet t 0 j),
      o.localIndex o' (sliceCollapse q.toLiftedPresentation e t (s := 0) (by norm_num)) x.val =
        (SignType.sign (q.toLiftedPresentation.footDet t 0 x.val) : ℤ)) :
    (Strict.LowerWidth.thick (S.perfectPage.generators Y q t i)).trW
      (S.perfectPage.leadingArrow Y q t i (S.collarReading q t i)) :=
  S.atCuts.leading q t i band
    (balanced_of_localIndex q.toLiftedPresentation o o' hF e t (by norm_num) (q.transverse t)
      q.toLiftedPresentation.singleColorLift calibrate) width

end SweepGeometry

end ExoticS4
