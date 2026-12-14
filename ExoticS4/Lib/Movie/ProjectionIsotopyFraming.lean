module

public import ExoticS4.Lib.Movie.PlanarIsotopyPortRecut

/-! # Decorations under spatial isotopies covering planar isotopies

The labelled crossing sheets can move in depth and the ordered normal equations
can vary with height. The mirrored crossing signs and integral corrections of
the transported diagram stay fixed (F l.596–605, 692–700, 1272–1283).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings.CollaredProjectionIsotopy

open Set Function TauCeti
open scoped ContDiff Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => ℝ × ℝ
local notation "v₃" => (EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : E3)

variable (A : CollaredProjectionIsotopy) (L : FramedLink) (p : LinkPole L)

private theorem spatial_zero (z : E3) : A.spatial 0 z = z :=
  A.spatial_fixed 0 (Or.inl (by norm_num)) z

/-- Crossing sheets keep their depth order because equality of depths on
a common projection fibre would violate spatial injectivity (F l.1272–1275). -/
theorem height_under_lt_over_spatial {L : FramedLink} {p : LinkPole L}
    (t : ℝ) (c : Crossing L p) :
    height (A.spatial t (point L p (underSheet c))) <
      height (A.spatial t (point L p (overSheet c))) := by
  let f (u : ℝ) := height (A.spatial u (point L p (overSheet c))) -
    height (A.spatial u (point L p (underSheet c)))
  have hf : Continuous f :=
    (height.continuous.comp (A.spatial_smooth.continuous.comp
      (continuous_id.prodMk continuous_const))).sub
        (height.continuous.comp (A.spatial_smooth.continuous.comp
          (continuous_id.prodMk continuous_const)))
  have hpos : 0 < f 0 := by
    simpa only [f, A.spatial_zero, sub_pos] using height_under_lt_over c
  apply sub_pos.mp
  change 0 < f t
  by_contra! ht
  obtain ⟨u, hu⟩ := intermediate_value_univ t 0 hf ⟨ht, hpos.le⟩
  apply over_ne_under c
  apply injective_point L p
  apply (A.spatial u).injective
  refine point_eq_of_plane_height_eq ?_ (sub_eq_zero.mp hu)
  change plane (A.spatial u (point L p (overSheet c))) =
    plane (A.spatial u (point L p (underSheet c)))
  rw [A.plane_spatial, A.plane_spatial]
  exact congrArg (A.planar.atHeight u) (projected_over_eq_under c)

/-- The actual signed tangents in the moved projection give the original
mirrored crossing signs (F l.1272–1283). -/
theorem mirroredSign_spatial {L : FramedLink} {p : LinkPole L}
    (t : ℝ) (c : Crossing L p) :
    let tangent := fun x : Parameter L =>
      deriv (fun u => plane (A.spatial t (point L p ⟨x.1, Circle.exp u⟩))) (Complex.arg x.2)
    signOfArea (crossingDet (tangent (underSheet c)) (tangent (overSheet c))) =
      mirroredSign c := by
  simpa only [A.plane_spatial, A.planar.plane_spatial] using A.planar.mirroredSign_spatial t c

private theorem plane_inverse (t : ℝ) (z : E3) :
    plane ((A.spatial t).symm z) = (A.planar.atHeight t).symm (plane z) :=
  (A.planar.atHeight t).injective
    ((A.plane_spatial t ((A.spatial t).symm z)).symm.trans
      ((congrArg plane ((A.spatial t).apply_symm_apply z)).trans
        ((A.planar.atHeight t).apply_symm_apply (plane z)).symm))

private theorem inverse_vertical (t : ℝ) (w : E3) :
    let d := fderiv ℝ (A.spatial t).symm w v₃
    d = height d • v₃ ∧ height d ≠ 0 := by
  let d := fderiv ℝ (A.spatial t).symm w v₃
  have hp : plane v₃ = 0 := by simp [plane, EuclideanSpace.proj, EuclideanSpace.single]
  have hv : height v₃ = 1 := by simp [height, EuclideanSpace.proj, EuclideanSpace.single]
  have h₁ := plane.hasFDerivAt.comp w
    ((A.spatial t).symm.contMDiff.contDiff.differentiable (by simp) w).hasFDerivAt
  have h₂ := ((A.planar.atHeight t).symm.contMDiff.contDiff.differentiable
    (by simp) (plane w)).hasFDerivAt.comp w plane.hasFDerivAt
  have h := h₁.fderiv.symm.trans
    ((congrArg (fun f : E3 → Plane => fderiv ℝ f w)
      (funext (A.plane_inverse t))).trans h₂.fderiv)
  have hd : plane d = 0 := by
    simpa only [d, ContinuousLinearMap.comp_apply, hp, map_zero] using
      congrArg (fun B : E3 →L[ℝ] Plane => B v₃) h
  have he : d = height d • v₃ :=
    point_eq_of_plane_height_eq (by rw [map_smul, hp, smul_zero, hd])
      (by rw [map_smul, hv, smul_eq_mul, mul_one])
  refine ⟨he, fun hz => ?_⟩
  have hinv := ((A.spatial t).symm.contMDiff.contDiff.differentiable (by simp) w).hasFDerivAt
  have hfor := ((A.spatial t).contMDiff.contDiff.differentiable (by simp)
    ((A.spatial t).symm w)).hasFDerivAt
  have hid : (fderiv ℝ (A.spatial t) ((A.spatial t).symm w)).comp
      (fderiv ℝ (A.spatial t).symm w) = ContinuousLinearMap.id ℝ E3 :=
    (hfor.comp w hinv).fderiv.symm.trans
      ((congrArg (fun f : E3 → E3 => fderiv ℝ f w)
        (funext (A.spatial t).apply_symm_apply)).trans fderiv_fun_id)
  have hleft : LeftInverse (fderiv ℝ (A.spatial t) ((A.spatial t).symm w))
      (fderiv ℝ (A.spatial t).symm w) := fun z =>
    congrArg (fun B : E3 →L[ℝ] E3 => B z) hid
  have hinj := hleft.injective
  have hv0 := hinj (show d = (fderiv ℝ (A.spatial t).symm w) 0 by
    rw [he, hz, zero_smul, map_zero])
  simpa only [hv, map_zero, one_ne_zero] using congrArg height hv0

local notation "traceOf" => A.trace (RegularPort.projectionProfile L p)

/-- The actual vertical normal coordinate in the moving section, computed
from the derivative of the whole transported germ (F l.1276–1279). -/
def movingVerticalCoordinate (i : Fin (SphericalLinkCircles.count L)) (t : ℝ) (z : Circle) : ℂ :=
  normalComplex (fderiv ℝ (sectionAt traceOf t).f (A.spatial t (point L p ⟨i, z⟩)) v₃)

/-- The moving vertical vector remains transverse and has a nonzero normal
coordinate (F l.1276–1279). -/
theorem movingVerticalCoordinate_ne_zero
    (i : Fin (SphericalLinkCircles.count L)) (t : ℝ) (z : Circle) :
    A.movingVerticalCoordinate L p i t z ≠ 0 := by
  let x := point L p ⟨i, z⟩
  let w := A.spatial t x
  let d := fderiv ℝ (A.spatial t).symm w v₃
  have hN := ((contDiffAt_normalEquation L p i z).differentiableAt (by simp)).hasFDerivAt
  have hI := ((A.spatial t).symm.contMDiff.contDiff.differentiable (by simp) w).hasFDerivAt
  have hInv : (A.spatial t).symm w = x := (A.spatial t).symm_apply_apply x
  have hN' : HasFDerivAt (normalEquation L p) (fderiv ℝ (normalEquation L p) x)
      ((A.spatial t).symm w) := by simpa only [hInv] using hN
  have hd := (A.normal t).hasFDerivAt.comp w (hN'.comp w hI)
  have he : fderiv ℝ (sectionAt traceOf t).f w v₃ =
      A.normal t (height d • fderiv ℝ (normalEquation L p) x v₃) := by
    unfold sectionAt trace RegularPort.projectionProfile
    change fderiv ℝ (A.normal t ∘ normalEquation L p ∘ (A.spatial t).symm) w v₃ = _
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    change A.normal t (fderiv ℝ (normalEquation L p) x d) = _
    conv_lhs => rw [show d = height d • v₃ from (A.inverse_vertical t w).1, map_smul]
  intro h
  change normalComplex (fderiv ℝ (sectionAt traceOf t).f w v₃) = 0 at h
  rw [he] at h
  have hz := normalComplex.injective
    (h.trans (map_zero normalComplex).symm)
  have hz' := (A.normal t).injective (hz.trans (map_zero (A.normal t)).symm)
  exact (smul_ne_zero (A.inverse_vertical t w).2
    (normalEquation_vertical_ne_zero L p ⟨i, z⟩)) hz'

/-- The actual normal coordinate varies continuously in the height and the
original positive component parameter (F l.1276–1279). -/
theorem continuous_movingVerticalCoordinate (i : Fin (SphericalLinkCircles.count L)) :
    Continuous (fun q : ℝ × Circle => A.movingVerticalCoordinate L p i q.1 q.2) := by
  let F := (traceOf).f
  let g (q : ℝ × Circle) : ℝ × E3 := (q.1, A.spatial q.1 (point L p ⟨i, q.2⟩))
  have hinv : ContDiff ℝ ∞ (fun q : ℝ × E3 => (A.spatial q.1).symm q.2) := by
    have h := Diffeomorph.contMDiff_symm_family (f := A.spatial) A.spatial_smooth (by simp)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff
  have hg : Continuous g := continuous_fst.prodMk
    (A.spatial_smooth.continuous.comp (continuous_fst.prodMk
      ((isSmoothEmbedding_component L p i).contMDiff.continuous.comp continuous_snd)))
  have hF (q : ℝ × Circle) : ContDiffAt ℝ ∞ F (g q) := by
    have hN : ContDiffAt ℝ ∞ (normalEquation L p) ((A.spatial q.1).symm (g q).2) := by
      simpa only [g, Diffeomorph.symm_apply_apply] using contDiffAt_normalEquation L p i q.2
    have hc : ContDiffAt ℝ ∞
        (fun r : ℝ × E3 => normalEquation L p ((A.spatial r.1).symm r.2)) (g q) :=
      hN.comp (g q) hinv.contDiffAt
    unfold F trace RegularPort.projectionProfile
    exact A.normal_smooth.contDiffAt.comp (g q) (contDiff_fst.contDiffAt.prodMk hc)
  have he (q : ℝ × Circle) : A.movingVerticalCoordinate L p i q.1 q.2 =
      normalComplex (fderiv ℝ F (g q) (0, v₃)) := by
    have hd : HasFDerivAt F (fderiv ℝ F (g q)) (q.1, (g q).2) :=
      ((hF q).differentiableAt (by simp)).hasFDerivAt
    have h := hd.comp (g q).2 (hasFDerivAt_prodMk_right q.1 (g q).2)
    change normalComplex (fderiv ℝ (F ∘ fun y => (q.1, y)) (g q).2 v₃) = _
    rw [h.fderiv]
    rfl
  simp only [he]
  exact continuous_iff_continuousAt.mpr fun q => normalComplex.continuous.continuousAt.comp
    ((((hF q).continuousAt_fderiv (by simp)).comp (hg.continuousAt)).clm_apply continuousAt_const)

/-- The normal coordinate gives a continuous circle-valued phase across all
levels, including those at which depth or the normal frame changes (F l.1276–1283). -/
def movingPhase (i : Fin (SphericalLinkCircles.count L)) : C(ℝ × Circle, Circle) :=
  (⟨fun q => A.movingVerticalCoordinate L p i q.1 q.2,
    continuous_movingVerticalCoordinate A L p i⟩ : C(ℝ × Circle, ℂ)).normalizeToCircle
      (fun q => movingVerticalCoordinate_ne_zero A L p i q.1 q.2)

/-- The blackboard correction is constant on each labelled component of the
spatial isotopy. The homotopy uses the actual vertical normal coordinate
throughout the band (F l.1276–1283). -/
theorem movingPhase_correction (i : Fin (SphericalLinkCircles.count L)) (t : ℝ) :
    -((A.movingPhase L p i).curry t).circleDegree = framingCorrection L p i := by
  let phase := A.movingPhase L p i
  have hom : (phase.curry 0).Homotopic (phase.curry t) :=
    ⟨{ toFun := fun q => phase ((q.1 : ℝ) * t, q.2)
       continuous_toFun := phase.continuous.comp
         ((continuous_fst.subtypeVal.mul continuous_const).prodMk continuous_snd)
       map_zero_left := fun z => by simp
       map_one_left := fun z => by simp }⟩
  have hzero : phase.curry 0 = verticalPhase L p i := by
    apply ContinuousMap.ext
    intro z
    apply Circle.ext
    simp only [phase, movingPhase, ContinuousMap.curry_apply,
      ContinuousMap.coe_normalizeToCircle_apply, ContinuousMap.coe_mk, movingVerticalCoordinate,
      A.spatial_zero, A.sectionAt_eq_of_collar _ (Or.inl (by norm_num : (0 : ℝ) ≤ 1 / 4)),
      verticalPhase, verticalCoordinate, RegularPort.projectionProfile]
  rw [← hom.circleDegree_eq, hzero, framingCorrection]

end ExoticS4.Movie.SmoothSphericalCrossings.CollaredProjectionIsotopy

namespace ExoticS4.Movie.SmoothSphericalCrossings.RegularPort

open Gl2.Tangle TauCeti

variable {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
  {hK : ∀ v, IsVertexSquare L p v (K v)}
  (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
  {i : Fin (Nat.card (projectionVertices L p))} (g : RegularPort hK i)
  {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type)

/-- The transported still keeps the original component and crossing labels.
Compute its normal correction from the full defining equation at the moving
section (F l.1272–1283). -/
def movingFramed (A : CollaredProjectionIsotopy) (a : ℝ) (s : Bool × Bool) :
    FramedDiagram P k MorseModel.closedBoundary :=
  let D := g.framed hdisj P k s.1 s.2
  { D with decoration := { D.decoration with
      correction := fun j => -((A.movingPhase L p j).curry a).circleDegree } }

/-- The labelled decorated expression used by the recut word is exactly the
transported expression, with its original stored quantum shift
(F l.1272–1283). -/
theorem movingFramed_eq (A : CollaredProjectionIsotopy) (a : ℝ) (s : Bool × Bool) :
    g.movingFramed hdisj P k A a s = g.framed hdisj P k s.1 s.2 := by
  let D := g.framed hdisj P k s.1 s.2
  have hc : (fun j : Fin D.decoration.components => -((A.movingPhase L p j).curry a).circleDegree) =
      D.decoration.correction :=
    funext fun j => A.movingPhase_correction L p j a
  unfold movingFramed
  change { D with decoration := { D.decoration with correction := _ } } = D
  rw [hc]

end ExoticS4.Movie.SmoothSphericalCrossings.RegularPort
