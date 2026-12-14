/- Actual side colours of regular vertex squares (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothNormalCoordinates
public import ExoticS4.Lib.Movie.SmoothCrossingOrientation

/-!
# The two coloured sectors of a regular vertex square

The upper and lower coordinate rectangles map into the actual whole-link
complement. Their winding colours are constant. The original positive blue
parameter makes the coordinate Jacobian positive on the complete square.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff Manifold

variable {L : FramedLink} {p : LinkPole L}

/-- The actual arc coordinates remain invertible throughout the selected
inverse-coordinate domain (F l.1189–1195, 1272–1275). -/
theorem isLocalDiffeomorphAt_arcParametrization_of_mem (x : Parameter L)
    {u : ℝ × ℝ} (hu : u ∈ (arcCoordinates L p x).target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (arcParametrization L p x) u :=
  isLocalDiffeomorphAt_of_eqOn (Φ := (arcCoordinates L p x).symm) hu
    (fun _v hv => Eq.symm (
      ((isLocalDiffeomorphAt_arcParametrization L p x).localInverse_right_inv
        ((arcCoordinates L p x).symm.map_source hv)).symm.trans
          (congrArg (arcParametrization L p x) ((arcCoordinates L p x).right_inv hv))))

/-- The positive blue tangent and its frozen left normal give positive
coordinate orientation at the original regular point
(F l.1189–1195, 1272–1275). -/
theorem planarJacobian_arc_base_pos (x : Parameter L) :
    0 < planarJacobian (arcParametrization L p x) (arcParameter L x) := by
  simpa [planarJacobian, (hasFDerivAt_arcParametrization L p x).fderiv,
    crossingTangentMap] using crossingDet_arcNormal_pos L p x

/-- Every point of the same regular square, including its two physical
ports, has positive coordinate Jacobian (F l.1189–1195, 1272–1275). -/
theorem planarJacobian_arc_pos (x : Parameter L) {δ : ℝ} (hδ : 0 ≤ δ)
    (htarget : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target)
    {u : ℝ × ℝ} (hu : u ∈ Metric.closedBall (arcParameter L x) δ) :
    0 < planarJacobian (arcParametrization L p x) u :=
  pos_of_mul_pos_left
    (planarJacobian_mul_pos_on_square (contDiff_arcParametrization L p x) _ hδ
      (fun _ hv => isLocalDiffeomorphAt_arcParametrization_of_mem x (htarget hv)) hu)
    (planarJacobian_arc_base_pos x).le

/-- The two open sectors of a regular square: `true` is above the
original positive horizontal blue branch (F l.1189–1195, 1272–1275). -/
def arcSquareSector (x : Parameter L) (δ : ℝ) (upper : Bool) : Set (ℝ × ℝ) :=
  Ioo (Complex.arg x.2 - δ) (Complex.arg x.2 + δ) ×ˢ
    (if upper then Ioo 0 δ else Ioo (-δ) 0)

/-- Both regular-square sectors are connected rectangles
(F l.1189–1195, 1272–1275). -/
theorem isPreconnected_arcSquareSector (x : Parameter L) (δ : ℝ) (upper : Bool) :
    IsPreconnected (arcSquareSector x δ upper) :=
  Bool.rec (isPreconnected_Ioo.prod isPreconnected_Ioo)
    (isPreconnected_Ioo.prod isPreconnected_Ioo) upper

/-- Sector points lie in the same closed square and off its horizontal
axis (F l.1189–1195, 1272–1275). -/
theorem arcSquareSector_subset (x : Parameter L) (δ : ℝ) (upper : Bool) :
    arcSquareSector x δ upper ⊆
      {u | u ∈ Metric.closedBall (arcParameter L x) δ ∧ u.2 ≠ 0} :=
  fun u hu => by
    cases upper <;> simp [arcSquareSector] at hu <;>
      grind [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, arcParameter,
        max_le_iff, abs_le]

/-- Actual complement points in the two regular-square sectors
(F l.1189–1195, 1272–1275). -/
def arcSquareSectorMap (x : Parameter L) (δ : ℝ)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0)
    (upper : Bool) (u : arcSquareSector x δ upper) : ProjectionComplement L p :=
  ⟨Complex.equivRealProdCLM.symm (arcParametrization L p x u), fun y hy =>
    (arcSquareSector_subset x δ upper u.property).2
      ((htrace u (arcSquareSector_subset x δ upper u.property).1).mp
        ⟨y, Complex.equivRealProdCLM.symm.injective hy⟩)⟩

/-- The two physical sector maps are continuous in the same original
link complement (F l.1189–1195, 1272–1275). -/
theorem continuous_arcSquareSectorMap (x : Parameter L) (δ : ℝ)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0)
    (upper : Bool) : Continuous (arcSquareSectorMap x δ htrace upper) :=
  continuous_induced_rng.mpr
    ((Complex.equivRealProdCLM.symm.continuous.comp
      (contDiff_arcParametrization L p x).continuous).comp continuous_subtypeVal)

/-- A specified interior point of either actual regular-square sector
(F l.1189–1195, 1272–1275). -/
def arcSquareSectorPoint (x : Parameter L) {δ : ℝ} (hδ : 0 < δ) (upper : Bool) :
    arcSquareSector x δ upper :=
  ⟨(Complex.arg x.2, if upper then δ / 2 else -(δ / 2)), by
    cases upper <;>
      simp [arcSquareSector, hδ, half_pos hδ, half_lt_self hδ]⟩

/-- The actual winding colour of either regular-square sector
(F l.1189–1195, 1272–1275). -/
def arcSquareSectorParity (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0)
    (upper : Bool) : ZMod 2 :=
  regionParity L p (arcSquareSectorMap x δ htrace upper (arcSquareSectorPoint x hδ upper))

/-- Every physical point of either regular-square sector has the same
actual winding colour as its selected interior point
(F l.1189–1195, 1272–1275). -/
theorem regionParity_arcSquareSectorMap (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0)
    (upper : Bool) (u : arcSquareSector x δ upper) :
    regionParity L p (arcSquareSectorMap x δ htrace upper u) =
      arcSquareSectorParity x hδ htrace upper :=
  letI := Subtype.preconnectedSpace (isPreconnected_arcSquareSector x δ upper)
  ((isLocallyConstant_regionParity L p).comp_continuous
    (continuous_arcSquareSectorMap x δ htrace upper)).apply_eq_of_preconnectedSpace u _

/-- The two actual regular-square sector colours differ by the original
blue winding jump. The upper side is left in the positive parameter
(F l.1189–1195, 1272–1275). -/
theorem arcSquareSectorParity_upper_eq_lower_add_one (x : Parameter L)
    (hx : IsRegularArcPoint L p x) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0) :
    arcSquareSectorParity x hδ htrace true = arcSquareSectorParity x hδ htrace false + 1 :=
  (exists_checkerboard_jump L p hx).elim fun ε hε =>
    let h := min δ ε / 2
    have hh : 0 < h ∧ h < δ ∧ h < ε :=
      ⟨half_pos (lt_min hδ hε.1),
        (half_lt_self (lt_min hδ hε.1)).trans_le (min_le_left _ _),
        (half_lt_self (lt_min hδ hε.1)).trans_le (min_le_right _ _)⟩
    let vp : arcSquareSector x δ true :=
      ⟨(Complex.arg x.2, h),
        ⟨⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩, hh.1, hh.2.1⟩⟩
    let vn : arcSquareSector x δ false :=
      ⟨(Complex.arg x.2, -h),
        ⟨⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩,
          neg_lt_neg hh.2.1, neg_lt_zero.mpr hh.1⟩⟩
    (hε.2 h ⟨hh.1, hh.2.2⟩).elim fun hp hrest => hrest.elim fun hn hjump =>
      have ep : arcSquareSectorMap x δ htrace true vp = ⟨_, hp⟩ :=
        Subtype.ext (complex_arcParametrization_normal L p x h)
      have en : arcSquareSectorMap x δ htrace false vn = ⟨_, hn⟩ :=
        Subtype.ext (by simpa only [arcSquareSectorMap, vn, neg_smul, ← sub_eq_add_neg] using
          complex_arcParametrization_normal L p x (-h))
      (regionParity_arcSquareSectorMap x hδ htrace true vp).symm.trans
        ((congrArg (regionParity L p) ep).trans
          (hjump.2.1.trans (congrArg (fun z : ZMod 2 => z + 1)
            ((congrArg (regionParity L p) en).symm.trans
              (regionParity_arcSquareSectorMap x hδ htrace false vn)))))

end ExoticS4.Movie.SmoothSphericalCrossings
