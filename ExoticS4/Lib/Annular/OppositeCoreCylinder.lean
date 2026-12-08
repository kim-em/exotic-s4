module

public import ExoticS4.Lib.Annular.MeridionalSlabs
public import ExoticS4.Lib.Movie.NormalGauge
public import ExoticS4.Lib.Gluing.CollaredCut
public import Mathlib.RingTheory.Complex
public import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The product cylinder on two oppositely oriented cores

At the two distinct transverse points of X 1748–1756, the ordered normal
map is complex linear on one core and conjugate linear on the other. The
actual defining map is constant along longitude and along movie time.
The two slabs used in F 574–576 therefore present the same full framed cylinder
at both joins.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open Set TauCeti
open scoped unitInterval ComplexConjugate ContDiff

/-- An ordered transverse defining map for a positive core at `p` and a
negative core at `q`, with product framing along the longitude (X 1748–1756). -/
def pairEquation (p q z : ℂ) : ℂ := (z - p) * conj (z - q)

theorem pairEquation_zero (p q z : ℂ) : pairEquation p q z = 0 ↔ z = p ∨ z = q := by
  simp only [pairEquation, mul_eq_zero, map_eq_zero, sub_eq_zero]

theorem pairEquation_smooth (p q : ℂ) : ContDiff ℝ ∞ (pairEquation p q) :=
  (contDiff_id.sub contDiff_const).mul
    (Complex.conjCLE.contDiff.comp (contDiff_id.sub contDiff_const))

set_option backward.isDefEq.respectTransparency false in
/-- The transverse derivative, in ordered complex coordinates. -/
theorem pairEquation_deriv (p q z : ℂ) :
    HasFDerivAt (pairEquation p q)
      ((z - p) • Complex.conjCLE.toContinuousLinearMap +
        conj (z - q) • ContinuousLinearMap.id ℝ ℂ) z := by
  unfold pairEquation
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id, Pi.mul_def, id_eq,
    Complex.conjCLE_apply] using
    (((hasFDerivAt_id (𝕜 := ℝ) z).sub_const p).mul
    (Complex.conjCLE.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const q)))

/-- The positive and negative normal maps are constant complex multiples of
the identity and conjugation. The multipliers are nonzero for disjoint cores. -/
theorem pairEquation_frames {p q : ℂ} (hne : p ≠ q) :
    (∀ v, fderiv ℝ (pairEquation p q) p v = conj (p - q) * v) ∧
    (∀ v, fderiv ℝ (pairEquation p q) q v = (q - p) * conj v) ∧
    conj (p - q) ≠ 0 ∧ q - p ≠ 0 := by
  refine ⟨fun v => ?_, fun v => ?_,
    (map_ne_zero _).mpr (sub_ne_zero.mpr hne), sub_ne_zero.mpr hne.symm⟩
  all_goals simp [(pairEquation_deriv p q _).fderiv]

/-- The two real transverse Jacobians have opposite signs at the two feet,
with their magnitudes fixed by the actual placements (X 1744–1756). -/
theorem pairEquation_determinants {p q : ℂ} (hne : p ≠ q) :
    (fderiv ℝ (pairEquation p q) p).toLinearMap.det = Complex.normSq (p - q) ∧
    (fderiv ℝ (pairEquation p q) q).toLinearMap.det = -Complex.normSq (q - p) := by
  obtain ⟨hp, hq, _, _⟩ := pairEquation_frames hne
  have ep : (fderiv ℝ (pairEquation p q) p).toLinearMap =
      Algebra.lmul ℝ ℂ (conj (p - q)) := LinearMap.ext hp
  have eq : (fderiv ℝ (pairEquation p q) q).toLinearMap =
      (Algebra.lmul ℝ ℂ (q - p)).comp Complex.conjAe.toLinearEquiv.toLinearMap :=
    LinearMap.ext hq
  simp only [ep, eq, LinearMap.det_comp, ← Algebra.norm_apply, Algebra.norm_complex_apply,
    Complex.normSq_conj, Complex.det_conjAe, mul_neg, mul_one, and_self]

/-- The actual cylinder in movie time times the solid torus. Its defining
map retains both normal coordinates of the two product-framed cores. -/
def coreCylinder (p q : Disk) : SurfaceData (I × SolidTorus) where
  carrier := {w | w.2.2 = p ∨ w.2.2 = q}
  f w := Movie.normalComplex.symm (pairEquation p q w.2.2)

/-- The prescribed support is exactly the zero locus of its ordered normal map. -/
theorem coreCylinder_zero (p q : Disk) (w : I × SolidTorus) :
    (coreCylinder p q).f w = 0 ↔ w ∈ (coreCylinder p q).carrier := by
  simp [coreCylinder, pairEquation_zero, Subtype.ext_iff]

/-- The same two oriented paths as in the meridional degree calculation are
the components of every time slice (X 1744–1756). -/
theorem coreCylinder_slice (p q : Disk) (t : I) :
    (fun z => (t, z)) ⁻¹' (coreCylinder p q).carrier =
      range (sewArc (coreInterval p true)) ∪ range (sewArc (coreInterval q false)) := by
  ext z
  simp [coreCylinder, range_sewArc_coreInterval]

/-- Both charts carry the same ordered normal function at every movie time
and depth. Equality of the two normal functions remembers the framing. -/
theorem coreCylinder_slab (p q : Disk) (b : Bool) (t s : I) (z : Disk) :
    (coreCylinder p q).f (t, slab b (s, z)) =
      Movie.normalComplex.symm (pairEquation p q z) := rfl

/-- The two cylinder presentations determine its entire normal map, including its
values at the two disks. This uses the cover of the actual solid torus.
Movie time and the transverse points are retained in both presentations. -/
theorem coreCylinder_unique (p q : Disk) (N : I × SolidTorus → E2)
    (h : ∀ b t s z, N (t, slab b (s, z)) = Movie.normalComplex.symm (pairEquation p q z)) :
    N = (coreCylinder p q).f := funext fun w => by
  obtain ⟨b, ⟨s, z⟩, hs⟩ := slab_cover w.2
  exact (congrArg (fun v => N (w.1, v)) hs.symm).trans <|
    (h b w.1 s z).trans ((coreCylinder_slab p q b w.1 s z).symm.trans
      (congrArg (fun v => (coreCylinder p q).f (w.1, v)) hs))

/-- If one longitude meets both signed ends of a `Cut.Seam.ProductCollar`
away from the marked meridian, it meets that real seam again away from the
mark. Thus a single separating height cannot implement the meridional
self-cut of F 263–266. The two-slab construction uses F 574–576. -/
theorem second_seam_on_core {W : ClosedSmooth4} {cut : Cut W} {S : cut.Seam}
    (C : S.ProductCollar) (place : C(SolidTorus, cut.Face)) (x : Disk)
    {s t : I} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1)
    (u v : S.carrier)
    (neg : place (close (s, x)) = C.placeBand (C.endInBand .neg u))
    (pos : place (close (t, x)) = C.placeBand (C.endInBand .pos v)) :
    ∃ z : Circle, z ≠ 1 ∧ place (z, x) ∈ S.carrier := by
  let height : C(SolidTorus, ℝ) :=
    ⟨fun w => S.g (place w),
      S.smooth.continuous.comp (continuous_subtypeVal.comp place.continuous)⟩
  have hn : height (close (s, x)) = -C.width :=
    (congrArg (fun y : cut.Face => S.g y) neg).trans (C.height _)
  have hp : height (close (t, x)) = C.width :=
    (congrArg (fun y : cut.Face => S.g y) pos).trans (C.height _)
  exact second_zero_of_opposite_signs height x hs hst ht
    (hn.symm ▸ hp.symm ▸ Icc_subset_uIcc ⟨neg_nonpos.mpr C.width_pos.le, C.width_pos.le⟩)

end ExoticS4.Annular.MeridionalCut
