/- Regular two-port pieces of the actual projection (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothRegularAttachment
public import ExoticS4.Lib.Movie.SmoothExteriorWeb

/-!
# The regular square as a flat diagram leaf

The whole interval follows the original angular parameter. It is smooth
and regular and retains its exact two ports. The actual winding colours
determine its checkerboard direction.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology
open scoped ContDiff

variable {L : FramedLink} {p : LinkPole L}

/-- The whole diameter, extended along the unchanged original angular
parameter (F l.1189–1195, 1272–1275). -/
def regularSquareArc (x : Parameter L) (δ : ℝ) (t : ℝ) : ℝ × ℝ :=
  (Complex.arg x.2 + δ * (2 * t - 1), 0)

/-- Both coordinate endpoints are the exact original regular ports
(F l.1189–1195, 1272–1275). -/
theorem regularSquareArc_endpoint (x : Parameter L) (δ : ℝ) (right : Bool) :
    regularSquareArc x δ (if right then 1 else 0) = arcSquarePort x δ right := by
  cases right <;> norm_num [regularSquareArc, arcSquarePort]

/-- The whole closed interval stays inside the original coordinate square
(F l.1189–1195, 1272–1275). -/
theorem regularSquareArc_mem_closedBall (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    regularSquareArc x δ t ∈ Metric.closedBall (arcParameter L x) δ := by
  simp only [arcParameter, regularSquareArc, Metric.mem_closedBall, Prod.dist_eq,
    dist_self_add_left, norm_mul, Real.norm_eq_abs, abs_of_pos hδ, dist_self, sup_le_iff]
  exact ⟨mul_le_of_le_one_right hδ.le (abs_le.mpr
    ⟨by linarith [ht.1], by linarith [ht.2]⟩), hδ.le⟩

/-- The unchanged physical diameter in the actual projection plane
(F l.1189–1195, 1272–1275). -/
def regularPieceArc (x : Parameter L) (δ : ℝ) (t : ℝ) : ℝ × ℝ :=
  arcParametrization L p x (regularSquareArc x δ t)

/-- This continuation is exactly the original positive angular arc
(F l.1189–1195, 1272–1275). -/
theorem regularPieceArc_eq_angular (x : Parameter L) (δ t : ℝ) :
    regularPieceArc (p := p) x δ t =
      angularProjection L p x.1 (Complex.arg x.2 + δ * (2 * t - 1)) :=
  arcParametrization_axis L p x _

/-- The physical regular interval is smooth without modifying any
original source parameter (F l.1189–1195, 1272–1275). -/
theorem contDiff_regularPieceArc (x : Parameter L) (δ : ℝ) :
    ContDiff ℝ ∞ (regularPieceArc (p := p) x δ) :=
  (contDiff_arcParametrization L p x).comp
    ((contDiff_const.add (contDiff_const.mul
      ((contDiff_const.mul contDiff_id).sub contDiff_const))).prodMk contDiff_const)

/-- Every point of the closed physical interval stays in the original
regular square (F l.1189–1195, 1272–1275). -/
theorem regularPieceArc_mem_square (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (t : unitInterval) : regularPieceArc (p := p) x δ t ∈
      arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ :=
  ⟨_, regularSquareArc_mem_closedBall x hδ t.property, rfl⟩

/-- Each endpoint is the same original physical regular-square port
(F l.1189–1195, 1272–1275). -/
theorem regularPieceArc_endpoint (x : Parameter L) (δ : ℝ) (right : Bool) :
    regularPieceArc (p := p) x δ (if right then 1 else 0) =
      arcParametrization L p x (arcSquarePort x δ right) :=
  congrArg (arcParametrization L p x) (regularSquareArc_endpoint x δ right)

/-- The coordinate diameter is injective on its whole continuation
(F l.1189–1195, 1272–1275). -/
theorem injective_regularSquareArc (x : Parameter L) {δ : ℝ} (hδ : 0 < δ) :
    Injective (regularSquareArc x δ) := by
  intro t u h
  simpa [regularSquareArc, hδ.ne'] using congrArg Prod.fst h

/-- The whole closed physical interval is injective in the original
coordinate domain (F l.1189–1195, 1272–1275). -/
theorem injective_regularPieceArc (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target) :
    Injective (fun t : unitInterval => regularPieceArc (p := p) x δ t) :=
  fun t u h => Subtype.ext (injective_regularSquareArc x hδ
    (((isLocalDiffeomorphAt_arcParametrization L p x).localInverse_left_inv
      (ht (regularSquareArc_mem_closedBall x hδ t.property))).symm.trans
        ((congrArg (arcCoordinates L p x) h).trans
          ((isLocalDiffeomorphAt_arcParametrization L p x).localInverse_left_inv
            (ht (regularSquareArc_mem_closedBall x hδ u.property))))))

/-- The whole regular piece is closed embedded in the actual plane
(F l.1189–1195, 1272–1275). -/
theorem isClosedEmbedding_regularPieceArc (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (ht : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target) :
    IsClosedEmbedding (fun t : unitInterval => regularPieceArc (p := p) x δ t) :=
  ((contDiff_regularPieceArc (p := p) x δ).continuous.comp continuous_subtypeVal).isClosedEmbedding
    (injective_regularPieceArc x hδ ht)

/-- The physical derivative uses the unchanged angular velocity
(F l.1189–1195, 1272–1275). -/
theorem hasDerivAt_regularPieceArc (x : Parameter L) (δ t : ℝ) :
    HasDerivAt (regularPieceArc (p := p) x δ)
      ((δ * 2) • deriv (angularProjection L p x.1)
        (Complex.arg x.2 + δ * (2 * t - 1))) t := by
  convert ((contDiff_angularProjection L p x.1).differentiable (by simp)
    _).hasDerivAt.scomp t
      (((((hasDerivAt_id t).const_mul 2).sub_const 1).const_mul δ).const_add
        (Complex.arg x.2)) using 1
  all_goals first
    | exact funext fun s => regularPieceArc_eq_angular x δ s
    | simp

/-- The entire physical regular continuation has nonzero derivative
(F l.1189–1195, 1272–1275). -/
theorem deriv_regularPieceArc_ne_zero (x : Parameter L) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    deriv (regularPieceArc (p := p) x δ) t ≠ 0 :=
  (hasDerivAt_regularPieceArc (p := p) x δ t).deriv.symm ▸
    smul_ne_zero (mul_ne_zero hδ.ne' (by norm_num))
      (deriv_angularProjection_ne_zero L p x.1 _)

/-- Checkerboard direction determined by the actual upper-sector colour
(F l.1189–1195, 1272–1275). -/
def regularCheckerboardForward (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0) : Bool :=
  decide (arcSquareSectorParity x hδ htrace true = 1)

/-- Reorienting by the actual shading puts the shaded side on the left
along the whole regular piece (F l.1189–1195, 1272–1275). -/
theorem regularCheckerboardForward_colors (x : Parameter L) (hx : IsRegularArcPoint L p x)
    {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0) :
    let f := regularCheckerboardForward x hδ htrace
    let upper := arcSquareSectorParity x hδ htrace true
    let lower := arcSquareSectorParity x hδ htrace false
    (if f then upper else lower) = 1 ∧ (if f then lower else upper) = 0 :=
  have h : ∀ l r : ZMod 2, l = r + 1 →
      (if decide (l = 1) then l else r) = 1 ∧
      (if decide (l = 1) then r else l) = 0 := by decide
  h _ _ (arcSquareSectorParity_upper_eq_lower_add_one x hx hδ htrace)

/-- The regular piece contributes the one-arc flat object, with its two
ends both cut (F l.1189–1195, 1272–1275). -/
def regularPieceObject {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type) :
    Gl2.Tangle.FoamCat P k (Fin 1) where
  E := Fin 1
  web := ⟨Equiv.refl _, Function.Embedding.refl _⟩
  shift := 0

/-- The regular square supplies a flat leaf of the existing syntax
(F l.1189–1195, 1272–1275). -/
def regularPieceDiagram {R : Type} [CommRing R] (P : Gl2.Pigments R) (k : Type) :
    Gl2.Tangle.Diagram P k (Fin 1) := .flat (regularPieceObject P k)

/-- A regular square creates no crossing leaf
(F l.1189–1195, 1272–1275). -/
theorem regularPieceDiagram_crossings {R : Type} [CommRing R]
    (P : Gl2.Pigments R) (k : Type) : (regularPieceDiagram P k).crossings = 0 := rfl

variable {K : projectionVertices L p → Set (ℝ × ℝ)}
    {hK : ∀ v, IsVertexSquare L p v (K v)}
    {hdisj : Pairwise (fun v w => Disjoint (K v) (K w))}

/-- The actual exterior and the regular piece have the same checkerboard
direction at their common physical port (F l.1189–1195, 1272–1275). -/
theorem ExteriorArc.checkerboardForward_at_regular
    (a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj))
    {t : ℝ} (ht : t ∈ Icc a.interval.lower a.interval.upper) (x : Parameter L)
    {δ : ℝ} (hδ : 0 < δ)
    (htarget : Metric.closedBall (arcParameter L x) δ ⊆ (arcCoordinates L p x).target)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0)
    (right : Bool)
    (hport : angularProjection L p a.component t =
      arcParametrization L p x (arcSquarePort x δ right)) :
    a.checkerboardForward = regularCheckerboardForward x hδ htrace :=
  congrArg (fun z : ZMod 2 => decide (z = 1))
    (a.leftParity_eq_arcSquareSectorParity ht x hδ htarget htrace right hport)

/-- Every point of the original coordinate diameter occurs in the
constructed closed interval (F l.1189–1195, 1272–1275). -/
theorem exists_regularSquareArc (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    {u : ℝ × ℝ} (hu : u ∈ Metric.closedBall (arcParameter L x) δ) (haxis : u.2 = 0) :
    ∃ t : unitInterval, regularSquareArc x δ t = u := by
  have hdist : |u.1 - Complex.arg x.2| ≤ δ :=
    (le_max_left _ _).trans (show max |u.1 - Complex.arg x.2| |u.2| ≤ δ from by
      simpa only [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, arcParameter, sub_zero]
        using hu)
  refine ⟨⟨(u.1 - Complex.arg x.2 + δ) / (2 * δ), ?_⟩, ?_⟩
  · exact ⟨div_nonneg (by linarith [(abs_le.mp hdist).1]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp hdist).2])⟩
  · apply Prod.ext
    all_goals dsimp [regularSquareArc]
    all_goals first | exact haxis.symm | field_simp
    ring

/-- The regular piece covers exactly the whole original link trace in
its square, including both ports (F l.1189–1195, 1272–1275). -/
theorem range_regularPieceArc (x : Parameter L) {δ : ℝ} (hδ : 0 < δ)
    (htrace : ∀ u ∈ Metric.closedBall (arcParameter L x) δ,
      arcParametrization L p x u ∈ range (projectedPoint L p) ↔ u.2 = 0) :
    range (fun t : unitInterval => regularPieceArc (p := p) x δ t) =
      (arcParametrization L p x '' Metric.closedBall (arcParameter L x) δ) ∩
        range (projectedPoint L p) :=
  Set.Subset.antisymm
    (fun _ ⟨t, ht⟩ => ht ▸ ⟨regularPieceArc_mem_square x hδ t,
      ⟨_, (regularPieceArc_eq_angular x δ t).symm⟩⟩)
    (fun _ ⟨⟨u, hu, hy⟩, hl⟩ =>
      (exists_regularSquareArc x hδ hu ((htrace u hu).mp (hy.symm ▸ hl))).elim
        fun t ht => ⟨t, (congrArg (arcParametrization L p x) ht).trans hy⟩)

end ExoticS4.Movie.SmoothSphericalCrossings
