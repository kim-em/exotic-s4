/- Checkerboard colors along embedded exterior arcs (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothExteriorIncidence
public import ExoticS4.Lib.Movie.PlanarJacobian
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Normal neighborhoods of the actual exterior arcs

A narrow planar normal neighborhood of a closed exterior interval avoids the
whole projected link off its zero section. Its two connected sides therefore
have constant actual winding colors, with the existing regular-arc jump.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti SmoothLinkProjectionGenericity
open scoped ContDiff Manifold Topology

variable (L : FramedLink) (p : LinkPole L)

/-- The original positively parametrized planar component
(F l.1189–1195, 1272–1275). -/
def angularProjection (i : Fin (SphericalLinkCircles.count L)) (t : ℝ) : ℝ × ℝ :=
  projectedPoint L p ⟨i, Circle.exp t⟩

/-- Smoothness holds across every angular lift (F l.1189–1195, 1272–1275). -/
theorem contDiff_angularProjection (i : Fin (SphericalLinkCircles.count L)) :
    ContDiff ℝ ∞ (angularProjection L p i) :=
  contMDiff_iff_contDiff.mp ((contMDiff_projectedPoint L p i).comp contMDiff_circleExp)

/-- The positive quarter-turn normal along the actual component
(F l.1189–1195, 1272–1275). -/
def angularNormal (i : Fin (SphericalLinkCircles.count L)) (t : ℝ) : ℝ × ℝ :=
  (-(deriv (angularProjection L p i) t).2, (deriv (angularProjection L p i) t).1)

/-- The moving planar normal is smooth (F l.1189–1195, 1272–1275). -/
theorem contDiff_angularNormal (i : Fin (SphericalLinkCircles.count L)) :
    ContDiff ℝ ∞ (angularNormal L p i) :=
  (contDiff_angularProjection L p i).deriv'.snd.neg.prodMk
    (contDiff_angularProjection L p i).deriv'.fst

/-- Actual normal displacements, with the original blue parameter
retained exactly (F l.1189–1195, 1272–1275). -/
def planarNormalRibbon (i : Fin (SphericalLinkCircles.count L)) (u : ℝ × ℝ) : ℝ × ℝ :=
  angularProjection L p i u.1 + u.2 • angularNormal L p i u.1

/-- Joint smoothness of the actual planar normal displacement
(F l.1189–1195, 1272–1275). -/
theorem contDiff_planarNormalRibbon (i : Fin (SphericalLinkCircles.count L)) :
    ContDiff ℝ ∞ (planarNormalRibbon L p i) :=
  ((contDiff_angularProjection L p i).comp contDiff_fst).add
    (contDiff_snd.smul ((contDiff_angularNormal L p i).comp contDiff_fst))

/-- The zero section is the original projected component
(F l.1189–1195, 1272–1275). -/
theorem planarNormalRibbon_zero (i : Fin (SphericalLinkCircles.count L)) (t : ℝ) :
    planarNormalRibbon L p i (t, (0 : ℝ)) = angularProjection L p i t := by
  simp only [planarNormalRibbon, zero_smul, add_zero]

/-- The original tangent and its left normal are the two derivative
columns along the zero section (F l.1189–1195, 1272–1275). -/
theorem hasFDerivAt_planarNormalRibbon_zero (i : Fin (SphericalLinkCircles.count L)) (t : ℝ) :
    HasFDerivAt (planarNormalRibbon L p i)
      (crossingTangentMap (deriv (angularProjection L p i) t) (angularNormal L p i t))
      (t, (0 : ℝ)) := by
  convert (((contDiff_angularProjection L p i).differentiable (by simp) t).hasDerivAt
    |>.hasFDerivAt.comp
    (t, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ))))).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (t, (0 : ℝ)))).smul
        (((contDiff_angularNormal L p i).differentiable (by simp) t).hasDerivAt.hasFDerivAt.comp
          (t, (0 : ℝ)) (hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ)))))) using 1
  all_goals ext <;> simp [planarNormalRibbon, crossingTangentMap, Function.comp_def]

/-- Projected angular tangents never vanish, including away from the
principal angular interval (F l.1189–1195, 1272–1275). -/
theorem deriv_angularProjection_ne_zero (i : Fin (SphericalLinkCircles.count L)) (t : ℝ) :
    deriv (angularProjection L p i) t ≠ 0 :=
  (deriv_comp_circleExp_ne_zero_and_range_mfderiv
    (((regular L p).1 i).mfderiv_injective (by simp) _)).1

/-- The tangent and its moving left normal are positively oriented
(F l.1189–1195, 1272–1275). -/
theorem crossingDet_angularNormal_pos (i : Fin (SphericalLinkCircles.count L)) (t : ℝ) :
    0 < crossingDet (deriv (angularProjection L p i) t) (angularNormal L p i t) :=
  have hv := deriv_angularProjection_ne_zero L p i t
  Classical.byCases
    (fun h1 : (deriv (angularProjection L p i) t).1 = 0 =>
      have h2 : (deriv (angularProjection L p i) t).2 ≠ 0 :=
        fun hz => hv (Prod.ext h1 hz)
      show 0 < (deriv (angularProjection L p i) t).1 * (deriv (angularProjection L p i) t).1 -
        (deriv (angularProjection L p i) t).2 * (-(deriv (angularProjection L p i) t).2) from
          by nlinarith [sq_pos_of_ne_zero h2])
    (fun h1 : (deriv (angularProjection L p i) t).1 ≠ 0 =>
      show 0 < (deriv (angularProjection L p i) t).1 * (deriv (angularProjection L p i) t).1 -
        (deriv (angularProjection L p i) t).2 * (-(deriv (angularProjection L p i) t).2) from
          by nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (deriv (angularProjection L p i) t).2])

/-- The normal displacement is a genuine planar coordinate map near
each zero-section point (F l.1189–1195, 1272–1275). -/
theorem isLocalDiffeomorphAt_planarNormalRibbon_zero
    (i : Fin (SphericalLinkCircles.count L)) (t : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (planarNormalRibbon L p i) (t, (0 : ℝ)) := by
  apply isLocalDiffeomorphAt_of_fderiv_eq
    (contDiff_planarNormalRibbon L p i).contDiffOn isOpen_univ (mem_univ _) (by simp)
    (e := (LinearMap.linearEquivOfInjective
      (crossingTangentMap (deriv (angularProjection L p i) t) (angularNormal L p i t)).toLinearMap
      (injective_crossingTangentMap _ _ (crossingDet_angularNormal_pos L p i t).ne')
      rfl).toContinuousLinearEquiv)
  exact (hasFDerivAt_planarNormalRibbon_zero L p i t).fderiv.symm

variable {L p}
    {K : projectionVertices L p → Set (ℝ × ℝ)}
    {hK : ∀ v, IsVertexSquare L p v (K v)}
    {hdisj : Pairwise (fun v w => Disjoint (K v) (K w))}

namespace ExteriorArc

variable (a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj))

/-- The embedded closed exterior arc has an open normal coordinate
neighborhood on which the actual displacement map is injective
(F l.1189–1195, 1272–1275). -/
theorem exists_injective_normalRibbon_neighborhood :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧
      Icc a.interval.lower a.interval.upper ×ˢ ({0} : Set ℝ) ⊆ U ∧
      InjOn (planarNormalRibbon L p a.component) U := by
  have hinj : InjOn (planarNormalRibbon L p a.component)
      (Icc a.interval.lower a.interval.upper ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨t, h⟩ ⟨ht, rfl⟩ ⟨s, h⟩ ⟨hs, rfl⟩ he
    exact Prod.ext
      (congrArg Subtype.val (a.isClosedEmbedding_projectedArc.injective
        (show a.projectedArc ⟨t, ht⟩ = a.projectedArc ⟨s, hs⟩ from
          (planarNormalRibbon_zero L p _ t).symm.trans
            (he.trans (planarNormalRibbon_zero L p _ s))))) rfl
  exact (hinj.exists_isOpen_superset_isLocalDiffeomorphOn
    (isCompact_Icc.prod isCompact_singleton)
    (by rintro ⟨t, h⟩ ⟨ht, rfl⟩; exact isLocalDiffeomorphAt_planarNormalRibbon_zero L p _ t)).imp
      (fun U hU => ⟨hU.1, hU.2.1, hU.2.2.1⟩)

/-- A uniform normal neighborhood of the entire closed exterior arc
misses the whole projected link away from its zero section. Compactness
excludes other components and nonlocal parts of the same component
(F l.1189–1195, 1272–1275). -/
theorem exists_normalRibbon_avoiding_projection :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc a.interval.lower a.interval.upper,
      ∀ h : ℝ, |h| < ε → h ≠ 0 →
        planarNormalRibbon L p a.component (t, h) ∉ range (projectedPoint L p) :=
  a.exists_injective_normalRibbon_neighborhood.elim fun U hU =>
    let S := componentParameter a.component '' {t : ℝ | (t, (0 : ℝ)) ∈ U}
    have hS : IsOpen S := (isOpenMap_componentParameter a.component) _
      (hU.1.preimage (continuous_id.prodMk continuous_const))
    let V := (projectedPoint L p '' Sᶜ)ᶜ
    have hV : IsOpen V :=
      ((continuous_projectedPoint L p).isClosedMap _ hS.isClosed_compl).isOpen_compl
    have hcoreV : ∀ t ∈ Icc a.interval.lower a.interval.upper,
        planarNormalRibbon L p a.component (t, (0 : ℝ)) ∈ V :=
      fun t ht ⟨x, hx, hpx⟩ =>
        have he : x = ⟨a.component, Circle.exp t⟩ :=
          isRegularArcPoint_of_projected_notMem_vertices L p (a.notMem_vertices ht) x
            (congrArg Complex.equivRealProdCLM.symm
              (hpx.trans (planarNormalRibbon_zero L p _ t)))
        hx (he.symm ▸ (show (⟨a.component, Circle.exp t⟩ : Parameter L) ∈ S from
          ⟨t, hU.2.1 ⟨ht, rfl⟩, rfl⟩))
    let T := Icc a.interval.lower a.interval.upper ×ˢ ({0} : Set ℝ)
    let W := U ∩ planarNormalRibbon L p a.component ⁻¹' V
    have hW : IsOpen W := hU.1.inter
      (hV.preimage (contDiff_planarNormalRibbon L p _).continuous)
    have hTW : T ⊆ W := fun ⟨t, h⟩ ⟨ht, hh⟩ =>
      (show h = 0 from hh).symm ▸ And.intro (hU.2.1 ⟨ht, rfl⟩) (hcoreV t ht)
    ((isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hW hTW).elim
      fun ε hε => ⟨ε, hε.1, fun t ht h hh hne =>
        have hu : (t, h) ∈ W := hε.2 (Metric.mem_cthickening_of_dist_le
          (t, h) (t, (0 : ℝ)) ε T ⟨ht, rfl⟩ (by
            simpa only [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
              max_eq_right (abs_nonneg h)] using hh.le))
        fun ⟨x, hx⟩ =>
          have hxS : x ∈ S := Classical.byContradiction
            (fun hn => hu.2 ⟨x, hn, hx⟩)
          hxS.elim fun s hs =>
            have he : planarNormalRibbon L p a.component (s, (0 : ℝ)) =
                planarNormalRibbon L p a.component (t, h) :=
              (planarNormalRibbon_zero L p _ s).trans
                ((congrArg (projectedPoint L p) hs.2).trans hx)
            hne (congrArg Prod.snd (hU.2.2 hu.1 hs.1 he.symm))⟩

/-- A point on one of the two normal sides of the entire closed exterior
arc, in the actual complement. `true` is the left side in the original
positive blue orientation (F l.1189–1195, 1272–1275). -/
def normalSidePoint {ε : ℝ}
    (havoid : ∀ t ∈ Icc a.interval.lower a.interval.upper,
      ∀ h : ℝ, |h| < ε → h ≠ 0 →
        planarNormalRibbon L p a.component (t, h) ∉ range (projectedPoint L p))
    (left : Bool) (u : Icc a.interval.lower a.interval.upper × Ioo (0 : ℝ) ε) :
    ProjectionComplement L p :=
  ⟨Complex.equivRealProdCLM.symm (planarNormalRibbon L p a.component
      (u.1, if left then (u.2 : ℝ) else -(u.2 : ℝ))),
    fun x hx => havoid u.1 u.1.property (if left then (u.2 : ℝ) else -(u.2 : ℝ))
      (by cases left <;> simpa [abs_of_pos u.2.property.1] using u.2.property.2)
      (by cases left <;> simpa using u.2.property.1.ne')
      ⟨x, Complex.equivRealProdCLM.symm.injective hx⟩⟩

/-- Each entire normal side varies continuously in the actual complement
(F l.1189–1195, 1272–1275). -/
theorem continuous_normalSidePoint {ε : ℝ}
    (havoid : ∀ t ∈ Icc a.interval.lower a.interval.upper,
      ∀ h : ℝ, |h| < ε → h ≠ 0 →
        planarNormalRibbon L p a.component (t, h) ∉ range (projectedPoint L p))
    (left : Bool) : Continuous (a.normalSidePoint havoid left) :=
  continuous_induced_rng.mpr
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((contDiff_planarNormalRibbon L p _).continuous.comp
        ((continuous_subtypeVal.comp continuous_fst).prodMk
          (by
            cases left
            · simpa only [Bool.false_eq_true, ↓reduceIte, Function.comp_def, Pi.neg_def] using
                (continuous_subtypeVal.comp continuous_snd).neg
            · simpa only [↓reduceIte, Function.comp_def] using
                continuous_subtypeVal.comp continuous_snd))))

/-- Actual winding parity is constant on each whole side of the closed
exterior arc, including its two attachments (F l.1189–1195, 1272–1275). -/
theorem regionParity_normalSidePoint_eq {ε : ℝ}
    (havoid : ∀ t ∈ Icc a.interval.lower a.interval.upper,
      ∀ h : ℝ, |h| < ε → h ≠ 0 →
        planarNormalRibbon L p a.component (t, h) ∉ range (projectedPoint L p))
    (left : Bool) (u v : Icc a.interval.lower a.interval.upper × Ioo (0 : ℝ) ε) :
    regionParity L p (a.normalSidePoint havoid left u) =
      regionParity L p (a.normalSidePoint havoid left v) :=
  letI := Subtype.preconnectedSpace (isPreconnected_Icc (a := a.interval.lower)
    (b := a.interval.upper))
  letI := Subtype.preconnectedSpace (isPreconnected_Ioo (a := (0 : ℝ)) (b := ε))
  ((isLocallyConstant_regionParity L p).comp_continuous
    (a.continuous_normalSidePoint havoid left)).apply_eq_of_preconnectedSpace u v

/-- Choose the actual color of each whole normal side at a specified
normal point over the initial attachment (F l.1189–1195, 1272–1275). -/
def normalSideParity {ε : ℝ} (hε : 0 < ε)
    (havoid : ∀ t ∈ Icc a.interval.lower a.interval.upper,
      ∀ h : ℝ, |h| < ε → h ≠ 0 →
        planarNormalRibbon L p a.component (t, h) ∉ range (projectedPoint L p))
    (left : Bool) : ZMod 2 :=
  regionParity L p (a.normalSidePoint havoid left
    (⟨a.interval.lower, left_mem_Icc.mpr a.interval.lower_lt_upper.le⟩,
      ⟨ε / 2, half_pos hε, half_lt_self hε⟩))

/-- Every normal point along a side has its selected actual color
(F l.1189–1195, 1272–1275). -/
theorem regionParity_eq_normalSideParity {ε : ℝ} (hε : 0 < ε)
    (havoid : ∀ t ∈ Icc a.interval.lower a.interval.upper,
      ∀ h : ℝ, |h| < ε → h ≠ 0 →
        planarNormalRibbon L p a.component (t, h) ∉ range (projectedPoint L p))
    (left : Bool) (u : Icc a.interval.lower a.interval.upper × Ioo (0 : ℝ) ε) :
    regionParity L p (a.normalSidePoint havoid left u) = a.normalSideParity hε havoid left :=
  a.regionParity_normalSidePoint_eq havoid left u _

/-- A different proved normal radius gives the same actual side colors.
They agree at a common sufficiently small normal point over the initial
attachment (F l.1189–1195, 1272–1275). -/
theorem normalSideParity_eq_of_other_radius {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (havoid : ∀ t ∈ Icc a.interval.lower a.interval.upper,
      ∀ h : ℝ, |h| < ε → h ≠ 0 →
        planarNormalRibbon L p a.component (t, h) ∉ range (projectedPoint L p))
    (havoid' : ∀ t ∈ Icc a.interval.lower a.interval.upper,
      ∀ h : ℝ, |h| < η → h ≠ 0 →
        planarNormalRibbon L p a.component (t, h) ∉ range (projectedPoint L p))
    (left : Bool) : a.normalSideParity hε havoid left = a.normalSideParity hη havoid' left :=
  let h := min ε η / 2
  have hh : 0 < h ∧ h < ε ∧ h < η :=
    ⟨half_pos (lt_min hε hη),
      (half_lt_self (lt_min hε hη)).trans_le (min_le_left _ _),
      (half_lt_self (lt_min hε hη)).trans_le (min_le_right _ _)⟩
  let t : Icc a.interval.lower a.interval.upper :=
    ⟨a.interval.lower, left_mem_Icc.mpr a.interval.lower_lt_upper.le⟩
  let u : Icc a.interval.lower a.interval.upper × Ioo (0 : ℝ) ε :=
    (t, ⟨h, hh.1, hh.2.1⟩)
  let v : Icc a.interval.lower a.interval.upper × Ioo (0 : ℝ) η :=
    (t, ⟨h, hh.1, hh.2.2⟩)
  (a.regionParity_eq_normalSideParity hε havoid left u).symm.trans
    ((congrArg (regionParity L p)
      (show a.normalSidePoint havoid left u = a.normalSidePoint havoid' left v from
        Subtype.ext rfl)).trans (a.regionParity_eq_normalSideParity hη havoid' left v))

/-- Along an exterior interval the moving left normal is the same
positive quarter-turn as in the original blue winding jump
(F l.1189–1195, 1272–1275). -/
theorem angularNormal_eq_arcNormal {t : ℝ} (ht : t ∈ Icc a.interval.lower a.interval.upper) :
    angularNormal L p a.component t = arcNormal L p ⟨a.component, Circle.exp t⟩ := by
  simp only [angularNormal, arcNormal, blueVelocity, a.arg_exp ht]
  rfl

/-- The actual normal neighborhood uses precisely the normal test points
of the global winding jump, with no orientation reversal
(F l.1189–1195, 1272–1275). -/
theorem complex_planarNormalRibbon {t : ℝ} (ht : t ∈ Icc a.interval.lower a.interval.upper)
    (h : ℝ) :
    Complex.equivRealProdCLM.symm (planarNormalRibbon L p a.component (t, h)) =
      complexPoint L p ⟨a.component, Circle.exp t⟩ +
        h • (Complex.I * complexVelocity L p ⟨a.component, Circle.exp t⟩) := by
  simp only [planarNormalRibbon, map_add, map_smul, a.angularNormal_eq_arcNormal ht,
    complex_arcNormal, angularProjection, complexPoint]

/-- The colors on the two whole normal sides differ by one, with left
minus right computed in the original positive blue orientation
(F l.1189–1195, 1272–1275). -/
theorem normalSideParity_left_eq_right_add_one {ε : ℝ} (hε : 0 < ε)
    (havoid : ∀ t ∈ Icc a.interval.lower a.interval.upper,
      ∀ h : ℝ, |h| < ε → h ≠ 0 →
        planarNormalRibbon L p a.component (t, h) ∉ range (projectedPoint L p)) :
    a.normalSideParity hε havoid true = a.normalSideParity hε havoid false + 1 := by
  obtain ⟨δ, hδ, hj⟩ := exists_checkerboard_jump L p
    (isRegularArcPoint_of_projected_notMem_vertices L p
      (a.notMem_vertices (left_mem_Icc.mpr a.interval.lower_lt_upper.le)))
  let h := min ε δ / 2
  have hh : 0 < h ∧ h < ε ∧ h < δ :=
    ⟨half_pos (lt_min hε hδ),
      (half_lt_self (lt_min hε hδ)).trans_le (min_le_left _ _),
      (half_lt_self (lt_min hε hδ)).trans_le (min_le_right _ _)⟩
  obtain ⟨hp, hn, hjump⟩ := hj h ⟨hh.1, hh.2.2⟩
  let u : Icc a.interval.lower a.interval.upper × Ioo (0 : ℝ) ε :=
    (⟨a.interval.lower, left_mem_Icc.mpr a.interval.lower_lt_upper.le⟩, ⟨h, hh.1, hh.2.1⟩)
  have heplus : a.normalSidePoint havoid true u = ⟨_, hp⟩ := Subtype.ext
    (a.complex_planarNormalRibbon (left_mem_Icc.mpr a.interval.lower_lt_upper.le) h)
  have heminus : a.normalSidePoint havoid false u = ⟨_, hn⟩ := Subtype.ext (by
    simpa only [normalSidePoint, Bool.false_eq_true, ↓reduceIte, u, neg_smul,
      ← sub_eq_add_neg] using
      a.complex_planarNormalRibbon (left_mem_Icc.mpr a.interval.lower_lt_upper.le) (-h))
  exact (a.regionParity_eq_normalSideParity hε havoid true u).symm.trans
    ((congrArg (regionParity L p) heplus).trans
      (hjump.2.1.trans (congrArg (fun z : ZMod 2 => z + 1)
        ((congrArg (regionParity L p) heminus.symm).trans
          (a.regionParity_eq_normalSideParity hε havoid false u)))))

/-- Select the proved positive radius of the actual whole-arc normal
neighborhood (F l.1189–1195, 1272–1275). -/
def normalRadius : ℝ := a.exists_normalRibbon_avoiding_projection.choose

/-- The selected radius is positive (F l.1189–1195, 1272–1275). -/
theorem normalRadius_pos : 0 < a.normalRadius :=
  a.exists_normalRibbon_avoiding_projection.choose_spec.1

/-- The selected normal neighborhood avoids the whole projected link
away from the original arc (F l.1189–1195, 1272–1275). -/
theorem normalRadius_avoids_projection : ∀ t ∈ Icc a.interval.lower a.interval.upper,
    ∀ h : ℝ, |h| < a.normalRadius → h ≠ 0 →
      planarNormalRibbon L p a.component (t, h) ∉ range (projectedPoint L p) :=
  a.exists_normalRibbon_avoiding_projection.choose_spec.2

/-- The actual winding color on the left of the positively oriented
closed exterior arc (F l.1189–1195, 1272–1275). -/
def leftParity : ZMod 2 :=
  a.normalSideParity a.normalRadius_pos a.normalRadius_avoids_projection true

/-- The actual winding color on its right (F l.1189–1195, 1272–1275). -/
def rightParity : ZMod 2 :=
  a.normalSideParity a.normalRadius_pos a.normalRadius_avoids_projection false

/-- The two whole-arc colors are opposite, with the original blue
orientation fixing their order (F l.1189–1195, 1272–1275). -/
theorem leftParity_eq_rightParity_add_one : a.leftParity = a.rightParity + 1 :=
  a.normalSideParity_left_eq_right_add_one a.normalRadius_pos a.normalRadius_avoids_projection

/-- Checkerboard orientation agrees with the positive blue parameter
exactly when its left side is shaded (F l.1189–1195, 1272–1275). -/
def checkerboardForward : Bool := decide (a.leftParity = 1)

/-- With shaded regions on the left, reversing the positive blue
parameter interchanges the two actual normal sides
(F l.1189–1195, 1272–1275). -/
theorem checkerboardForward_colors :
    (if a.checkerboardForward then a.leftParity else a.rightParity) = 1 ∧
      (if a.checkerboardForward then a.rightParity else a.leftParity) = 0 :=
  have h : ∀ l r : ZMod 2, l = r + 1 →
      (if decide (l = 1) then l else r) = 1 ∧
      (if decide (l = 1) then r else l) = 0 := by decide
  h _ _ a.leftParity_eq_rightParity_add_one

/-- Reorient the two actual exterior ends by the checkerboard orientation.
The first Boolean coordinate is `true` for checkerboard outgoing, `false`
for checkerboard incoming (F l.1189–1195, 1272–1275). -/
def checkerboardEndOrder : Equiv.Perm Bool :=
  if a.checkerboardForward then Equiv.refl _ else Equiv.boolNot

end ExteriorArc

/-- The finite checkerboard incoming and outgoing exterior ends attach
bijectively to the same physical square ports. Reversing an arc changes
its orientation without changing its geometric attachments
(F l.1189–1195, 1272–1275). -/
def checkerboardExteriorPortEquiv :
    (ExteriorArc (K := K) (hK := hK) (hdisj := hdisj) × Bool) ≃ squarePorts L p K :=
  (Equiv.prodCongrRight (fun a => a.checkerboardEndOrder)).trans exteriorPortEquiv

end ExoticS4.Movie.SmoothSphericalCrossings
