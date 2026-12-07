module

public import ExoticS4.Lib.Gluing.OmittedDiskPlacement
public import ExoticS4.Lib.Gluing.BandSlideFilling
public import ExoticS4.Lib.Strict.BarPushforward
import ExoticS4.Lib.Movie.LeeRoundedRecognition

/-!
# Recognizing a signed disk cylinder in two punctured charts

The local spherical movie lives between radii one half and one. Its input
and output links determine the normal germs across the two rims. Thus on
this shell one may compare the two fillings in their actual punctured charts
(F 582–605, 2712–2717, 2770–2772).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalCobordism

open Set Metric Filter TauCeti
open scoped Topology Manifold ContDiff

variable {i o : FramedLink}

/-- The closed shell on which the independently presented signed disk movies
must be compared (F 582–605, 2770–2772). -/
def markedShell : Set E4 := {x | (1 / 2 : ℝ) ≤ ‖x‖} ∩ closedBall 0 1

instance : CompactSpace markedShell :=
  isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : E4) 1).inter_left
    (isClosed_le continuous_const continuous_norm))

private theorem unscale (y : E4) : (1 / 2 : ℝ) • ((2 : ℝ) • y) = y := by
  norm_num [smul_smul]

private theorem no_inner_surface (c : SphericalCobordism i o) (x : E4) (hx : ‖x‖ < 1 / 2) :
    x ∉ c.filling.surface.carrier :=
  let z := (2 : ℝ) • x
  have hz : z ∈ ball (0 : E4) 1 := mem_ball_zero_iff.mpr (by
    change ‖(2 : ℝ) • x‖ < 1
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith)
  have placed := subset_of_mem_nhdsSet c.input_chart (ball_subset_closedBall hz)
  fun h => disjoint_left.mp c.filling.isFramedSurface.disjoint h <|
    mem_iUnion.mpr ⟨c.inputIndex, z, hz, placed.trans (unscale x)⟩

private theorem inner_frame (c : SphericalCobordism i o) (x : E4) (hx : ‖x‖ = 1 / 2) :
    ∀ᶠ y in 𝓝 x, c.filling.surface.f y = i.f ((2 : ℝ) • y) :=
  let z := (2 : ℝ) • x
  have hz : z ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.mpr (by
    norm_num [z, norm_smul, hx])
  have frame := eventually_nhdsSet_iff_forall.mp (c.filling.collar c.inputIndex) z hz
  have chart := eventually_nhdsSet_iff_forall.mp c.input_chart z (sphere_subset_closedBall hz)
  have radial : ∀ᶠ u in 𝓝 z, c.filling.surface.f ((1 / 2 : ℝ) • u) = i.f u :=
    (frame.and chart).mono (fun u h =>
      (congrArg c.filling.surface.f h.2).symm.trans
        (h.1.1.trans (congrArg (fun l : FramedLink => l.f u) c.input)))
  ((continuous_const_smul (2 : ℝ) : Continuous (fun v : E4 => (2 : ℝ) • v)).continuousAt.eventually
    radial).mono (fun y h => (congrArg c.filling.surface.f (unscale y)).symm.trans h)

/-- Agreement of the carrier and ordered equation on the closed shell
gives a stationary isotopy relative to the two full end collars. The inner
ball and the unbounded outgoing cone need no independent chart comparison
(F 582–605, 2712–2717, 2770–2772). -/
theorem isotopic_of_shell (c c' : SphericalCobordism i o)
    (shell : ∀ x ∈ markedShell,
      (x ∈ c'.filling.surface.carrier ↔ x ∈ c.filling.surface.carrier) ∧
      c'.filling.surface.f x = c.filling.surface.f x) : c.Isotopic c' := by
  exact
    let ⟨r, hr, out⟩ := c.inUnitBall.2
    let ⟨r', hr', out'⟩ := c'.inUnitBall.2
    have on (y : E4) (hy : 1 / 2 ≤ ‖y‖) :
        (y ∈ c'.filling.surface.carrier ↔ y ∈ c.filling.surface.carrier) ∧
          c'.filling.surface.f y = c.filling.surface.f y :=
      (le_or_gt ‖y‖ 1).elim (fun hu => shell y ⟨hy, mem_closedBall_zero_iff.mpr hu⟩)
        (fun hu => let a := out y (hr.trans hu).le
                   let b := out' y (hr'.trans hu).le
                   ⟨b.2.trans a.2.symm, b.1.trans a.1.symm⟩)
    have carrier (y : E4) : y ∈ c'.filling.surface.carrier ↔ y ∈ c.filling.surface.carrier :=
      (lt_or_ge ‖y‖ (1 / 2)).elim
        (fun h => iff_of_false (no_inner_surface c' y h) (no_inner_surface c y h))
        (fun h => (on y h).1)
    have frame (x : E4) (hx : x ∈ c.filling.surface.carrier) :
        ∀ᶠ y in 𝓝 x, c'.filling.surface.f y = c.filling.surface.f y :=
      (lt_or_eq_of_le (le_of_not_gt (fun h => no_inner_surface c x h hx))).elim
        (fun h => (show ∀ᶠ y in 𝓝 x, 1 / 2 < ‖y‖ from
          (isOpen_lt continuous_const continuous_norm).mem_nhds h).mono
          (fun _ hy => (on _ (le_of_lt hy)).2))
        (fun h => ((inner_frame c' x h.symm).and (inner_frame c x h.symm)).mono
          (fun _ z => z.1.trans z.2.symm))
    Isotopic.of_roundedGerms (Diffeotopy.refl (𝓡 4) ∞ E4)
      (show (1 / 2 : ℝ) < 3 / 4 by norm_num) (show (3 / 4 : ℝ) < 1 by norm_num)
      (fun _ _ _ => Diffeotopy.refl_apply _) (by
        simpa only [Diffeotopy.final_refl, Diffeomorph.coe_refl, image_id,
          Diffeomorph.symm_refl, id_eq] using
          (fun x (hx : x ∈ (c.filling.surface.carrier ∪ c'.filling.surface.carrier) ∩
              closedBall 0 1) =>
            (frame x (hx.1.elim id (carrier x).mp)).mono (fun y he => ⟨carrier y, he⟩) :
            ∀ x ∈ (c.filling.surface.carrier ∪ c'.filling.surface.carrier) ∩ closedBall 0 1,
              ∀ᶠ y in 𝓝 x, (y ∈ c'.filling.surface.carrier ↔ y ∈ c.filling.surface.carrier) ∧
                c'.filling.surface.f y = c.filling.surface.f y))

open Annular.MeridionalCut PageDisk

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [T2Space Q]
  {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
  {T : ThomModel} (π : C(W, Q)) (d : Bool → PageDisk (Q := Q)) (e : C(markedShell, W))
  {n : SimplexCategoryᵒᵖ}

/-- Read an independently presented spherical cylinder on the three
pieces of its own punctured chart, at a specified parameter. This tests
the geometric carrier and the ordered normal equation (F 582–605, 2770–2772). -/
def ReadsChart (c : SphericalCobordism i o) (D : PageDisk (Q := Q))
    (v : (patchFamilies T (D.chartLeg π)).obj n) (p : SimplexCategory.toTop₀.obj n.unop) : Prop :=
  ∀ j (x : markedShell) (hx : π (e x) ∈ D.region j),
    (x.val ∈ c.filling.surface.carrier ↔ (p, ⟨e x, hx⟩) ∈ (v.val j).surface.carrier) ∧
      c.filling.surface.f x.val = (v.val j).surface.f (p, ⟨e x, hx⟩)

/-- Reading one presentation can be checked after sewing that presentation's
three patches. The test includes the points on both rims (F 2712–2717, 2770–2772). -/
theorem readsChart_iff_sew (c : SphericalCobordism i o) (D : PageDisk (Q := Q))
    (v : (patchFamilies T (D.chartLeg π)).obj n) (p : SimplexCategory.toTop₀.obj n.unop) :
    c.ReadsChart π e D v p ↔
      let G := (familySewing T _ (D.chartCover π)).hom.app n v
      ∀ x : markedShell, (x.val ∈ c.filling.surface.carrier ↔ (p, e x) ∈ G.surface.carrier) ∧
        c.filling.surface.f x.val = G.surface.f (p, e x) :=
  let I := familySewing T _ (D.chartCover π)
  have piece (j : Part) : ((I.hom.app n v).pullback
      ((ContinuousMap.id _).prodMap (D.chartLeg π j))).surface = (v.val j).surface :=
    congrArg (fun a => (a.val j).surface) ((I.app n).toEquiv.left_inv v)
  have atPoint (j : Part) (x : π ⁻¹' D.region j) :
      ((p, x.val) ∈ (I.hom.app n v).surface.carrier ↔ (p,x) ∈ (v.val j).surface.carrier) ∧
        (I.hom.app n v).surface.f (p,x.val) = (v.val j).surface.f (p,x) :=
    ⟨Set.ext_iff.mp (congrArg SurfaceData.carrier (piece j)) (p,x),
      congrArg (fun S => S.f (p,x)) (piece j)⟩
  ⟨fun h x =>
    let ⟨j, hj⟩ := D.region_cover (π (e x))
    let a := atPoint j ⟨e x, hj⟩
    let r := h j x hj
    ⟨r.1.trans a.1.symm, r.2.trans a.2.symm⟩,
   fun h j x hx =>
    let a := atPoint j ⟨e x, hx⟩
    ⟨(h x).1.trans a.1, (h x).2.trans a.2⟩⟩

/-- A cylinder read in one punctured chart also presents the independently
restored second chart, retaining its annulus. The common marked refinement
determines this transfer before choosing any movie presentation (F 2712–2717). -/
theorem readsChart_transfer (s : (patchFamilies T (commonLeg π d)).obj n)
    (p : SimplexCategory.toTop₀.obj n.unop) (c : SphericalCobordism i o) :
    c.ReadsChart π e (d false) ((fillOther π d T false).hom.app n s) p ↔
      c.ReadsChart π e (d true) ((fillOther π d T true).hom.app n s) p := by
  exact (c.readsChart_iff_sew π e _ _ p).trans <|
    (congrArg (fun G : (germFamilies T W).obj n =>
      ∀ x : markedShell, (x.val ∈ c.filling.surface.carrier ↔ (p, e x) ∈ G.surface.carrier) ∧
        c.filling.surface.f x.val = G.surface.f (p,e x))
      (congrArg (fun f => f.app n s) (fill_orders π d T))).to_iff.trans
      (c.readsChart_iff_sew π e _ _ p).symm

/-- Two separate cylinder presentations of the actual two restorations
are isotopic relative to both spherical rims. Local recognition is tested
in each cylinder's own punctured chart (F 2712–2717, 2770–2772). -/
theorem isotopic_of_disk_restorations (s : (patchFamilies T (commonLeg π d)).obj n)
    (p : SimplexCategory.toTop₀.obj n.unop) (c : Bool → SphericalCobordism i o)
    (read : ∀ b, (c b).ReadsChart π e (d b) ((fillOther π d T b).hom.app n s) p) :
    (c false).Isotopic (c true) :=
  let a := ((c false).readsChart_iff_sew π e _ _ p).mp
    (((c false).readsChart_transfer π d e s p).mp (read false))
  let b := ((c true).readsChart_iff_sew π e _ _ p).mp (read true)
  isotopic_of_shell _ _ fun x hx =>
    let w : markedShell := ⟨x,hx⟩
    ⟨(b w).1.trans (a w).1.symm, (b w).2.trans (a w).2.symm⟩

end ExoticS4.Movie.SphericalCobordism

namespace ExoticS4.PageDisk

open Annular.MeridionalCut CategoryTheory

variable {Q W k : Type} [CommRing k] [TopologicalSpace Q] [ChartedSpace E2 Q] [T2Space Q]
  [TopologicalSpace W] [CompactSpace W] [T2Space W] {T : ThomModel}
  (π : C(W, Q)) (d : Bool → PageDisk (Q := Q)) {n : SimplexCategoryᵒᵖ}

/-- The foam coefficient complex in one parameter degree has a summand
for each global marked movie simplex (F 313–324, 354–368). -/
abbrev familyCoefficients (T : ThomModel) (W : Type) [TopologicalSpace W]
    (n : SimplexCategoryᵒᵖ) (A : GComplex k) :=
  GComplex.sum ((germFamilies T W).obj n) (fun _ => A)

/-- Place a coefficient in the summand indexed by its actual two-stage
filling, before the exterior substitution relations (F 2712–2717). -/
def placeOrder (s : (patchFamilies T (commonLeg π d)).obj n) (A : GComplex k) (b : Bool) :
    GComplex.Hom A (familyCoefficients T W n A) :=
  GComplex.sumInclHom (fun _ => A) (((fillOther π d T b).hom ≫ (fillLast π d T b).hom).app n s)

theorem placeOrder_eq (s : (patchFamilies T (commonLeg π d)).obj n) (A : GComplex k) :
    placeOrder π d s A false = placeOrder π d s A true := by
  simp only [placeOrder, fill_orders]

end ExoticS4.PageDisk

namespace ExoticS4.SignedBallMarking

open DGCat Strict Strict.Trace SignedSweepReading Gl2.Tangle Movie CategoryTheory TensorProduct
open Annular.MeridionalCut PageDisk SphericalCobordism

variable {k : Type} [Field k] {DT : Gl2DiskTheory k} {A : CoherentDiskAlgebra k DT}
  {L : LasagnaTheory k} (M : SignedBallMarking A L)
  {Q W : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [T2Space Q]
  [TopologicalSpace W] [CompactSpace W] [T2Space W] {T : ThomModel}
  (π : C(W, Q)) (d : Bool → PageDisk (Q := Q)) (e : C(markedShell, W))
  {t : SimplexCategoryᵒᵖ} (s : (patchFamilies T (commonLeg π d)).obj t)
  (p : SimplexCategory.toTop₀.obj t.unop) {i o : FramedLink}
  (c : Bool → SphericalCobordism i o)

local notation "D" => M.evaluator.signed
local notation "G" => M.evaluator.signed.spherical
local notation "q" => M.evaluator.signed.spherical.quantumDegree (c false)

/-- In the coefficient complex of the marked families, the two actual chart
placements of the signed trace and a locally recognized spherical cylinder
differ by a boundary in every Laurent order. Each term uses its own filled
simplex. The disk presentation at the second end is arbitrary
(F 2712–2717, 2744–2755, 2770–2772). -/
theorem disk_restorations_boundary
    (read : ∀ b, (c b).ReadsChart π e (d b) ((fillOther π d T b).hom.app t s) p)
    (m : (G).Presentation i o q) (hm : (G).represents m (c true))
    {C : DGCat k} (P : Bimodule C C) {a b : C.Obj} (f : Segment (C.Hom b a))
    (g : Segment (P.obj a b)) (n : ℤ) (x : ((D).linkComplex i).cocycles) :
    let B := (complex P).tensor ((D).linkComplex o)
    let E := familyCoefficients T W t B
    let film := ((G).film m).rawMap (D).signedMovies.eventMap ≫ ((G).targetNormalization o q).hom
    let y : ((D).linkComplex o).V := (M.cylinderAction (c false)).f x.val
    let z : ((D).linkComplex o).V := (FoamCat.Reduced.fillingAction Diagram.vacuum q film).f x.val
    ∃ u : E.V, E.d u =
      (placeOrder π d s B false).f ((closeSegments P f g true n).val ⊗ₜ[k] y) -
      (placeOrder π d s B true).f ((closeSegments P f g false n).val ⊗ₜ[k] z) := by
  exact
    let B := (complex P).tensor ((D).linkComplex o)
    let iso := isotopic_of_disk_restorations π d e s p c read
    let ⟨_, _, h⟩ := M.recut_filling_boundary (c false) iso m hm P f g n
      (placeOrder π d s B false) x
    ⟨_, h.trans (by rw [← placeOrder_eq π d s ((complex P).tensor ((D).linkComplex o))])⟩

end ExoticS4.SignedBallMarking
