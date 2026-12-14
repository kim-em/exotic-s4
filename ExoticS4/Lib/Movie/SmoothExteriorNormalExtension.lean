/- Normal neighbourhoods across exterior attachments (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothExteriorCheckerboard

/-!
# Extending exterior normal coordinates across the attachments

The same original component and angular parameter extend the actual normal
neighbourhood across both endpoints. Off the zero section this neighbourhood
avoids the whole projected link, including its portions in the vertex squares.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology SmoothLinkProjectionGenericity
open scoped ContDiff Manifold

variable {L : FramedLink} {p : LinkPole L}
    {K : projectionVertices L p → Set (ℝ × ℝ)}
    {hK : ∀ v, IsVertexSquare L p v (K v)}
    {hdisj : Pairwise (fun v w => Disjoint (K v) (K w))}

namespace ExteriorArc

variable (a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj))

/-- The whole closed exterior interval lies in an open normal neighbourhood
whose nonzero section avoids the full projection. Openness retains the original
source beyond both attachments (F l.1189–1195, 1272–1275). -/
theorem exists_open_normalRibbon_avoiding_projection :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧
      Icc a.interval.lower a.interval.upper ×ˢ ({0} : Set ℝ) ⊆ W ∧
      ∀ u ∈ W, u.2 ≠ 0 →
        planarNormalRibbon L p a.component u ∉ range (projectedPoint L p) :=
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
    let W := U ∩ planarNormalRibbon L p a.component ⁻¹' V
    have hW : IsOpen W := hU.1.inter
      (hV.preimage (contDiff_planarNormalRibbon L p _).continuous)
    have hTW : Icc a.interval.lower a.interval.upper ×ˢ ({0} : Set ℝ) ⊆ W :=
      fun ⟨t, h⟩ ⟨ht, hh⟩ =>
        (show h = 0 from hh).symm ▸ And.intro (hU.2.1 ⟨ht, rfl⟩) (hcoreV t ht)
    ⟨W, hW, hTW, fun u hu hne ⟨x, hx⟩ =>
      have hxS : x ∈ S := Classical.byContradiction (fun hn => hu.2 ⟨x, hn, hx⟩)
      hxS.elim fun s hs =>
        have he : planarNormalRibbon L p a.component (s, (0 : ℝ)) =
            planarNormalRibbon L p a.component u :=
          (planarNormalRibbon_zero L p _ s).trans
            ((congrArg (projectedPoint L p) hs.2).trans hx)
        hne (congrArg Prod.snd (hU.2.2 hu.1 hs.1 he.symm))⟩

/-- A uniform open rectangle extends the same normal coordinates beyond
both endpoints and avoids the entire link off the zero section
(F l.1189–1195, 1272–1275). -/
theorem exists_extended_normalRibbon_avoiding_projection :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Ioo (a.interval.lower - ε) (a.interval.upper + ε),
      ∀ h : ℝ, |h| < ε → h ≠ 0 →
        planarNormalRibbon L p a.component (t, h) ∉ range (projectedPoint L p) :=
  a.exists_open_normalRibbon_avoiding_projection.elim fun W hW =>
    ((isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open
      hW.1 hW.2.1).elim fun ε hε =>
      ⟨ε, hε.1, fun t ht h hh hne =>
        let s := max a.interval.lower (min a.interval.upper t)
        have hs : s ∈ Icc a.interval.lower a.interval.upper :=
          ⟨le_max_left _ _, max_le a.interval.lower_lt_upper.le (min_le_left _ _)⟩
        have hdist : dist (t, h) (s, (0 : ℝ)) ≤ ε := by
          grind [Prod.dist_eq, Real.dist_eq, sub_zero, max_le_iff, abs_le]
        hW.2.2 (t, h) (hε.2 (Metric.mem_cthickening_of_dist_le
          (t, h) (s, (0 : ℝ)) ε _ ⟨hs, rfl⟩ hdist)) hne⟩

/-- Select the proved uniform extension across the same two physical
attachments (F l.1189–1195, 1272–1275). -/
def extensionRadius : ℝ := a.exists_extended_normalRibbon_avoiding_projection.choose

/-- The selected extension has positive width (F l.1189–1195, 1272–1275). -/
theorem extensionRadius_pos : 0 < a.extensionRadius :=
  a.exists_extended_normalRibbon_avoiding_projection.choose_spec.1

/-- The extended nonzero normal sections avoid every projected component
(F l.1189–1195, 1272–1275). -/
theorem extensionRadius_avoids_projection :
    ∀ t ∈ Ioo (a.interval.lower - a.extensionRadius) (a.interval.upper + a.extensionRadius),
      ∀ h : ℝ, |h| < a.extensionRadius → h ≠ 0 →
        planarNormalRibbon L p a.component (t, h) ∉ range (projectedPoint L p) :=
  a.exists_extended_normalRibbon_avoiding_projection.choose_spec.2

/-- A normal point on either side of the extended original component,
including the portions beyond the exterior attachments. `true` denotes
left in the positive blue orientation (F l.1189–1195, 1272–1275). -/
def extendedNormalSidePoint (left : Bool)
    (u : Ioo (a.interval.lower - a.extensionRadius)
      (a.interval.upper + a.extensionRadius) × Ioo (0 : ℝ) a.extensionRadius) :
    ProjectionComplement L p :=
  ⟨Complex.equivRealProdCLM.symm (planarNormalRibbon L p a.component
      (u.1, if left then (u.2 : ℝ) else -(u.2 : ℝ))),
    fun x hx => a.extensionRadius_avoids_projection u.1 u.1.property
      (if left then (u.2 : ℝ) else -(u.2 : ℝ))
      (by cases left <;> simpa [abs_of_pos u.2.property.1] using u.2.property.2)
      (by cases left <;> simpa using u.2.property.1.ne')
      ⟨x, Complex.equivRealProdCLM.symm.injective hx⟩⟩

/-- The extended normal sides vary continuously in the same full-link
complement (F l.1189–1195, 1272–1275). -/
theorem continuous_extendedNormalSidePoint (left : Bool) :
    Continuous (a.extendedNormalSidePoint left) :=
  continuous_induced_rng.mpr
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((contDiff_planarNormalRibbon L p _).continuous.comp
        ((continuous_subtypeVal.comp continuous_fst).prodMk
          (Bool.rec
            (by simpa only [Bool.false_eq_true, ↓reduceIte, Function.comp_def, Pi.neg_def] using
              (continuous_subtypeVal.comp continuous_snd).neg)
            (by simpa only [↓reduceIte, Function.comp_def] using
              continuous_subtypeVal.comp continuous_snd) left))))

/-- Each side has constant winding colour across both attachments;
the component and positive blue parameter are unchanged
(F l.1189–1195, 1272–1275). -/
theorem regionParity_extendedNormalSidePoint_eq (left : Bool)
    (u v : Ioo (a.interval.lower - a.extensionRadius)
      (a.interval.upper + a.extensionRadius) × Ioo (0 : ℝ) a.extensionRadius) :
    regionParity L p (a.extendedNormalSidePoint left u) =
      regionParity L p (a.extendedNormalSidePoint left v) :=
  letI := Subtype.preconnectedSpace (isPreconnected_Ioo
    (a := a.interval.lower - a.extensionRadius) (b := a.interval.upper + a.extensionRadius))
  letI := Subtype.preconnectedSpace (isPreconnected_Ioo (a := (0 : ℝ)) (b := a.extensionRadius))
  ((isLocallyConstant_regionParity L p).comp_continuous
    (a.continuous_extendedNormalSidePoint left)).apply_eq_of_preconnectedSpace u v

/-- The colours on the extension are exactly the already constructed
whole-exterior side colours. A common normal point over the initial
attachment compares the two independently chosen radii
(F l.1189–1195, 1272–1275). -/
theorem regionParity_extendedNormalSidePoint (left : Bool)
    (u : Ioo (a.interval.lower - a.extensionRadius)
      (a.interval.upper + a.extensionRadius) × Ioo (0 : ℝ) a.extensionRadius) :
    regionParity L p (a.extendedNormalSidePoint left u) =
      if left then a.leftParity else a.rightParity :=
  let h := min a.extensionRadius a.normalRadius / 2
  have hh : 0 < h ∧ h < a.extensionRadius ∧ h < a.normalRadius :=
    ⟨half_pos (lt_min a.extensionRadius_pos a.normalRadius_pos),
      (half_lt_self (lt_min a.extensionRadius_pos a.normalRadius_pos)).trans_le
        (min_le_left _ _),
      (half_lt_self (lt_min a.extensionRadius_pos a.normalRadius_pos)).trans_le
        (min_le_right _ _)⟩
  have ht : a.interval.lower ∈
      Ioo (a.interval.lower - a.extensionRadius) (a.interval.upper + a.extensionRadius) :=
    ⟨sub_lt_self _ a.extensionRadius_pos,
      a.interval.lower_lt_upper.trans (lt_add_of_pos_right _ a.extensionRadius_pos)⟩
  let v : Ioo (a.interval.lower - a.extensionRadius)
      (a.interval.upper + a.extensionRadius) × Ioo (0 : ℝ) a.extensionRadius :=
    (⟨a.interval.lower, ht⟩, ⟨h, hh.1, hh.2.1⟩)
  let w : Icc a.interval.lower a.interval.upper × Ioo (0 : ℝ) a.normalRadius :=
    (⟨a.interval.lower, left_mem_Icc.mpr a.interval.lower_lt_upper.le⟩,
      ⟨h, hh.1, hh.2.2⟩)
  have he : a.extendedNormalSidePoint left v =
      a.normalSidePoint a.normalRadius_avoids_projection left w := Subtype.ext rfl
  (a.regionParity_extendedNormalSidePoint_eq left u v).trans
    ((congrArg (regionParity L p) he).trans
      ((a.regionParity_eq_normalSideParity a.normalRadius_pos
        a.normalRadius_avoids_projection left w).trans
          (Bool.rec rfl rfl left)))

end ExteriorArc

end ExoticS4.Movie.SmoothSphericalCrossings
