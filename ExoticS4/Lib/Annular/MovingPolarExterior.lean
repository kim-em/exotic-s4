module

public import ExoticS4.Lib.Annular.PolarExterior
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Framed tangles at one moving infinitesimal input

F 385–398 replaces a ball by its sphere of directions. In a whole Euclidean
input chart keep the physical position and the direction in the labelled
frame. The exterior topology measures the core and both tangent lifts in
this fixed ambient product. Recovering signed radius by an inner product
gives an inverse which remains smooth on the exceptional sphere.
-/

@[expose] public noncomputable section

open Set Function Manifold Metric TauCeti
open scoped ContDiff Manifold Topology RealInnerProductSpace TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular.MovingPolarExterior

section Curves

variable {H M K N K' N' V V' : Type*} [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace K]
  [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ V K} [IsManifold J ∞ N]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [TopologicalSpace K']
  [TopologicalSpace N'] [ChartedSpace K' N'] {J' : ModelWithCorners ℝ V' K'} [IsManifold J' ∞ N']

/-- Evaluate a curve and its two tangent representatives in smooth ambient coordinates. -/
def mapCurve (g : C^∞⟮J, N; J', N'⟯) (f : FramedCurveMaps I J M N) :
    FramedCurveMaps I J' M N' :=
  (g.comp f.1, fun j ↦ ContMDiffMap.comp
    (⟨tangentMap J J' g, g.contMDiff.contMDiff_tangentMap (by simp)⟩ :
    C^∞⟮J.tangent, TangentBundle J N; J'.tangent, TangentBundle J' N'⟯) (f.2 j))

omit [IsManifold I ∞ M] in
/-- The retraction identity on the actual tangent representatives follows
from the chain rule, also where the blowdown by itself loses rank. -/
theorem mapCurve_leftInverse (g : C^∞⟮J, N; J', N'⟯) (h : C^∞⟮J', N'; J, N⟯)
    (inv : LeftInverse h g) (f : FramedCurveMaps I J M N) :
    mapCurve h (mapCurve g f) = f := by
  refine Prod.ext (ContMDiffMap.ext fun x ↦ inv _) (funext fun j ↦ ContMDiffMap.ext fun x ↦ ?_)
  exact (tangentMap_comp_at (f := g) (g := h) (f.2 j x)
    (h.mdifferentiableAt) (g.mdifferentiableAt)).symm.trans
      (by rw [show ⇑h ∘ ⇑g = id from funext inv, tangentMap_id]; rfl)

variable {P L D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace L]
  [TopologicalSpace P] [ChartedSpace L P] {IP : ModelWithCorners ℝ D L} [IsManifold IP ∞ P]

/-- A jointly smooth ambient coordinate map acts continuously on all weak Whitney curve data
over arbitrary continuous parameter families. -/
theorem continuous_mapCurve [FiniteDimensional ℝ V] (g : P → C^∞⟮J, N; J', N'⟯)
    (hg : ContMDiff (IP.prod J) J' ∞ (fun z : P × N ↦ g z.1 z.2)) :
    Continuous (fun z : P × FramedCurveMaps I J M N ↦ mapCurve (g z.1) z.2) := by
  have hcore : Continuous g := hg.continuous_manifoldWeakWhitney
  let tg (p : P) : C^∞⟮J.tangent, TangentBundle J N; J'.tangent, TangentBundle J' N'⟯ :=
    ⟨tangentMap J J' (g p), (g p).contMDiff.contMDiff_tangentMap (by simp)⟩
  have ht : Continuous tg := (hg.contMDiff_tangentMap_family (f := fun p ↦ ⇑(g p))
    (by simp : ∞ + 1 ≤ ∞)).continuous_manifoldWeakWhitney
  exact (ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    ((hcore.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_pi fun j ↦ ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
        ((ht.comp continuous_fst).prodMk ((continuous_apply j).comp
          (continuous_snd.comp continuous_snd))))

end Curves

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0 : E) 1
local instance : Fact (Module.finrank ℝ E = 2 + 1) := ⟨by simp⟩
local notation "L" => E →L[ℝ] E
local notation "D" => E × L
local notation "JD" => ModelWithCorners.prod 𝓘(ℝ, E) 𝓘(ℝ, L)
local notation "Y" => ℝ × S
local notation "JY" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 2)
local notation "X" => E × S
local notation "JX" => ModelWithCorners.prod 𝓘(ℝ, E) (𝓡 2)

/-- Physical position and the frame label of its direction, through signed radius zero.
Restricting to nonnegative radii gives the one-centre incidence blowup. -/
def incidence (d : D) (y : Y) : X := (d.1 + d.2 (y.1 • (y.2 : E)), y.2)

/-- Signed radius in a moving frame. Supply the inverse linear frame in the second entry.
This map extends smoothly off the incidence locus in the ambient product. -/
def readRadius (d : D) (x : X) : Y := (inner ℝ (d.2 (x.1 - d.1)) (x.2 : E), x.2)

theorem smooth_incidence : ContMDiff ((JD).prod JY) JX ∞ (uncurry incidence) := by
  change ContMDiff _ _ _ (fun z : D × Y ↦
    (z.1.1 + z.1.2 (z.2.1 • (z.2.2 : E)), z.2.2))
  exact ((contMDiff_fst.comp contMDiff_fst).add
    ((contMDiff_snd.comp contMDiff_fst).clm_apply ((contMDiff_fst.comp contMDiff_snd).smul
      (contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_snd))))).prodMk
        (contMDiff_snd.comp contMDiff_snd)

theorem smooth_readRadius : ContMDiff ((JD).prod JX) JY ∞ (uncurry readRadius) :=
  ((contDiff_inner (𝕜 := ℝ)).contMDiff.comp
    (((contMDiff_snd.comp contMDiff_fst).clm_apply ((contMDiff_fst.comp contMDiff_snd).sub
      (contMDiff_fst.comp contMDiff_fst))).prodMk_space
        (contMDiff_coe_sphere.comp (contMDiff_snd.comp contMDiff_snd)))).prodMk
          (contMDiff_snd.comp contMDiff_snd)

/-- Evaluating in the inverse frame recovers the signed radius and direction, including
at the entire exceptional sphere. -/
theorem read_incidence (c : E) (A : E ≃L[ℝ] E) :
    LeftInverse (readRadius (c, A.symm)) (incidence (c, A)) := by
  intro y
  simp [readRadius, incidence, real_inner_smul_left]

/-- Bundled incidence map on signed polar coordinates. -/
def writeMap (d : D) : C^∞⟮JY, Y; JX, X⟯ :=
  ⟨incidence d, smooth_incidence.comp (contMDiff_const.prodMk contMDiff_id)⟩

/-- Bundled signed-radius coordinate map on position and direction. -/
def readMap (d : D) : C^∞⟮JX, X; JY, Y⟯ :=
  ⟨readRadius d, smooth_readRadius.comp (contMDiff_const.prodMk contMDiff_id)⟩

universe u

variable {B : Type u} [TopologicalSpace B] (center : B → E) (frame : B → E ≃L[ℝ] E)
  {H : Type*} {M : Type u} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ ℝ H} [IsManifold I ∞ M] {ι : Type*}
  (source : SourceCollars I M ι) (target : TargetCollars JY Y ι) (region bank : Set Y)

local notation "Fiber" => FramedExterior source target region bank

/-- F 385–393. The actual core and two tangent lifts in the incidence
coordinates (world position, marked direction). The total topology is induced
from their weak Whitney topology in the fixed ambient product. -/
def Exterior := {z : B × FramedCurveMaps I JX M X //
  ∃ f : Fiber, mapCurve (writeMap (center z.1, frame z.1)) f.val = z.2}

local notation "Ext" => Exterior center frame source target region bank

instance : TopologicalSpace Ext := inferInstanceAs (TopologicalSpace (Subtype _))

/-- A marked moving frame and its inverse each give a continuous coordinate map
of the spatial variable. The parameter itself only has to be topological. -/
structure ContinuousFrame : Prop where
  center_cont : Continuous center
  forward_cont : Continuous (fun b ↦ (frame b : L))
  inverse_cont : Continuous (fun b ↦ ((frame b).symm : L))

variable {center frame}

theorem continuous_write (h : ContinuousFrame center frame) :
    Continuous (fun z : B × FramedCurveMaps I JY M Y ↦
      mapCurve (writeMap (center z.1, frame z.1)) z.2) :=
  (continuous_mapCurve (I := I) (M := M) (IP := JD) (J := JY) (J' := JX)
    writeMap smooth_incidence).comp
    (((h.center_cont.prodMk h.forward_cont).comp continuous_fst).prodMk continuous_snd)

set_option maxHeartbeats 600000 in
-- The inverse-radius tangent family unfolds both product manifold models during elaboration.
theorem continuous_read (h : ContinuousFrame center frame) :
    Continuous (fun z : B × FramedCurveMaps I JX M X ↦
      mapCurve (readMap (center z.1, (frame z.1).symm)) z.2) :=
  (continuous_mapCurve (I := I) (M := M) (IP := JD) (J := JX) (J' := JY)
    readMap smooth_readRadius).comp
    (((h.center_cont.prodMk h.inverse_cont).comp continuous_fst).prodMk continuous_snd)

omit [TopologicalSpace B] [IsManifold I ∞ M] in
theorem read_write (b : B) (f : FramedCurveMaps I JY M Y) :
    mapCurve (readMap (center b, (frame b).symm)) (mapCurve (writeMap (center b, frame b)) f) = f :=
  mapCurve_leftInverse _ _ (read_incidence _ _) f

/-- F 388–393. In the whole one-centre chart the moving incidence exterior
is a product over the moving framed centres. Projecting the ambient tangent
lifts back to the signed polar chart recovers the intrinsic normal framing. -/
def exteriorProduct (h : ContinuousFrame center frame) : Ext ≃ₜ B × Fiber := by
  let read (z : Ext) := mapCurve (readMap (center z.val.1, (frame z.val.1).symm)) z.val.2
  let take (z : Ext) : Fiber := z.property.choose
  have chosen (z : Ext) : (take z).val = read z :=
    (read_write z.val.1 (take z).val).symm.trans
      (congrArg (mapCurve (readMap (center z.val.1, (frame z.val.1).symm)))
        z.property.choose_spec)
  let put (v : B × Fiber) : Ext := ⟨(v.1,
    mapCurve (writeMap (center v.1, frame v.1)) v.2.val), ⟨v.2, rfl⟩⟩
  have ct : Continuous take := continuous_induced_rng.mpr
    (((continuous_read h).comp continuous_subtypeVal).congr fun z ↦ (chosen z).symm)
  exact { toFun := fun z ↦ (z.val.1, take z)
          invFun := put
          left_inv := fun z ↦ Subtype.ext (Prod.ext rfl z.property.choose_spec)
          right_inv := fun v ↦ Prod.ext rfl (Subtype.ext ((chosen (put v)).trans
            (read_write v.1 v.2.val)))
          continuous_toFun := (continuous_fst.comp continuous_subtypeVal).prodMk ct
          continuous_invFun := (continuous_fst.prodMk ((continuous_write h).comp
            (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))).subtype_mk _ }

/-- Projection of the measured framed incidence exterior to its moving input data. -/
def projection : C(Ext, B) := ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtypeVal⟩

/-- F 392–393, 397–398. The actual weak Whitney projection in the whole
one-input chart has the homotopy lifting property (including empty fibres). -/
theorem serreFibration_projection (h : ContinuousFrame center frame) :
    TopCat.serreFibrations (_root_.TopCat.ofHom
      (projection source target region bank (center := center) (frame := frame))) :=
  IsHurewiczFibration.mem_serreFibrations.{0, u}
    (p := _root_.TopCat.ofHom (projection source target region bank))
    ((isHurewiczFibration_fst Fiber).comp_homeomorph (exteriorProduct source target region bank h))

/-- The whole Euclidean framed-centre base, with the operator topology on
the general linear group. Restriction to a chamber and to positive determinant
is obtained by precomposing the centre and frame maps with subtype inclusion. -/
theorem continuous_allFrames :
    ContinuousFrame (Prod.fst : E × Lˣ → E)
      (fun d ↦ ContinuousLinearEquiv.unitsEquiv ℝ E d.2) :=
  ⟨continuous_fst, Units.continuous_val.comp continuous_snd,
    Units.continuous_coe_inv.comp continuous_snd⟩

/-- F 386–390. On the retained half the image is exactly the incidence
equation in the moving input frame. At the centre every direction survives. -/
theorem mem_half_incidence_iff (c : E) (A : E ≃L[ℝ] E) (x : X) :
    (∃ y : Y, 0 ≤ y.1 ∧ incidence (c, A) y = x) ↔
      A.symm (x.1 - c) = ‖A.symm (x.1 - c)‖ • (x.2 : E) := by
  constructor
  · rintro ⟨⟨r, u⟩, hr, rfl⟩
    simp [incidence, norm_smul, Real.norm_of_nonneg hr]
  · intro eqn
    exact ⟨(‖A.symm (x.1 - c)‖, x.2), norm_nonneg _, Prod.ext
      (by simpa only [incidence, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel] using
        congrArg (fun v : E ↦ c + A v) eqn.symm) rfl⟩

section InputFrames

variable {n : ℕ} {U : Set E} {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E (Fin 3)}

local notation "Centers" => LinearInputConfiguration n U coordinates ambient

/-- Extract the labelled jet directly from the tangent frame bundle in a Euclidean
chamber. The domain identification takes the Euclidean norm on the input coordinates. -/
def inputFrame (i : Fin n) (b : Centers) : E ≃L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).trans (b.val i).frameEquiv

/-- F 386–393. The centre and both frame operators used in the incidence
projection are continuous for the library's actual framed configuration topology. -/
theorem continuous_inputFrame (i : Fin n) :
    ContinuousFrame (fun b : Centers ↦ (b.val i).proj) (inputFrame i) := by
  have eval : Continuous (fun b : Centers ↦ b.val i) :=
    (continuous_apply i).comp continuous_subtypeVal
  have fw : Continuous (fun b : Centers ↦ (inputFrame i b : L)) :=
    continuous_clm_apply.mpr fun w ↦ (continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous).comp
        ((FrameBundle.continuous_frameEquiv_apply
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ) w)).comp eval)
  exact ⟨FrameBundle.continuous_proj.comp eval, fw, continuous_iff_continuousAt.mpr
    fun b ↦ by simpa only [Function.comp_def, ContinuousLinearMap.inverse_equiv] using
      ((contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) (inputFrame i b)).continuousAt.comp
        (f := fun z : Centers ↦ (inputFrame i z : L))
        (fw.continuousAt (x := b)))⟩

end InputFrames
end ExoticS4.Annular.MovingPolarExterior
