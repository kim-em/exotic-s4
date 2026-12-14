/- Transverse colour comparisons at exterior attachments (F l.1189–1195, 1272–1275). -/
module

public import ExoticS4.Lib.Movie.SmoothNormalCoordinates
public import ExoticS4.Lib.Movie.SmoothCrossingMarkedBoundary

/-!
# Comparing actual winding colours through an attachment

A positively transverse smooth curve has the same winding colour as the
left normal side of the original exterior arc. The inverse normal coordinates
and their derivative determine the sign; no independent choice of colour is made.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Function TauCeti Topology Filter
open scoped ContDiff Manifold

variable {L : FramedLink} {p : LinkPole L}
    {K : projectionVertices L p → Set (ℝ × ℝ)}
    {hK : ∀ v, IsVertexSquare L p v (K v)}
    {hdisj : Pairwise (fun v w => Disjoint (K v) (K w))}

namespace ExteriorArc

variable (a : ExteriorArc (K := K) (hK := hK) (hdisj := hdisj))

/-- Every positively transverse smooth curve through a closed exterior
point enters the side with the same actual left winding colour, including
at either attachment (F l.1189–1195, 1272–1275). -/
theorem exists_leftParity_of_transverse_curve {t : ℝ}
    (ht : t ∈ Icc a.interval.lower a.interval.upper) {γ : ℝ → ℝ × ℝ} {w : ℝ × ℝ}
    (hγ : HasDerivAt γ w 0) (hγzero : γ 0 = angularProjection L p a.component t)
    (hw : 0 < crossingDet (deriv (angularProjection L p a.component) t) w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ Ioo 0 ε,
      ∃ y : ProjectionComplement L p,
        Complex.equivRealProdCLM y.val = γ h ∧ regionParity L p y = a.leftParity :=
  let e := planarNormalCoordinates L p a.component t
  have he : DifferentiableAt ℝ e (γ 0) :=
    hγzero.symm ▸ differentiableAt_planarNormalCoordinates L p a.component t
  have hder : HasDerivAt (fun h => (e (γ h)).2) (fderiv ℝ e (γ 0) w).2 0 :=
    (he.hasFDerivAt.comp_hasDerivAt 0 hγ).snd
  have hezero : e (γ 0) = (t, (0 : ℝ)) :=
    (congrArg e hγzero).trans (planarNormalCoordinates_base L p a.component t)
  have hdpos : 0 < (fderiv ℝ e (γ 0) w).2 :=
    hγzero.symm ▸ planarNormalCoordinates_snd_pos L p a.component t hw
  (exists_positive_of_hasDerivAt_zero hder (congrArg Prod.snd hezero) hdpos).elim
    fun δ hδ =>
      let V := Ioo (a.interval.lower - a.extensionRadius)
        (a.interval.upper + a.extensionRadius) ×ˢ Ioo (-a.extensionRadius) a.extensionRadius
      have hV : IsOpen V := isOpen_Ioo.prod isOpen_Ioo
      have htV : e (γ 0) ∈ V := hezero.symm ▸
        ⟨⟨(sub_lt_self _ a.extensionRadius_pos).trans_le ht.1,
          ht.2.trans_lt (lt_add_of_pos_right _ a.extensionRadius_pos)⟩,
          ⟨neg_lt_zero.mpr a.extensionRadius_pos, a.extensionRadius_pos⟩⟩
      have hs : γ 0 ∈ e.source := hγzero.symm ▸
        (planarNormalRibbon_zero L p a.component t) ▸
          (isLocalDiffeomorphAt_planarNormalRibbon_zero L p a.component t).localInverse_mem_source
      have hnear : ∀ᶠ h in 𝓝 (0 : ℝ), γ h ∈ e.source ∧ e (γ h) ∈ V :=
        (hγ.continuousAt.eventually (e.open_source.mem_nhds hs)).and
          ((he.continuousAt.comp hγ.continuousAt).eventually (hV.mem_nhds htV))
      (Metric.mem_nhds_iff.mp hnear).elim fun r hr =>
        ⟨min δ r, lt_min hδ.1 hr.1, fun h hh =>
          have hhr : h ∈ Metric.ball (0 : ℝ) r := by
            simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh.1] using
              hh.2.trans_le (min_le_right _ _)
          have hhnear := hr.2 hhr
          let u : Ioo (a.interval.lower - a.extensionRadius)
              (a.interval.upper + a.extensionRadius) × Ioo (0 : ℝ) a.extensionRadius :=
            (⟨(e (γ h)).1, hhnear.2.1⟩,
              ⟨(e (γ h)).2, hδ.2 h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩,
                hhnear.2.2.2⟩)
          ⟨a.extendedNormalSidePoint true u,
            by simpa only [extendedNormalSidePoint, ↓reduceIte,
              ContinuousLinearEquiv.apply_symm_apply, u, e, planarNormalCoordinates, Prod.eta] using
              IsLocalDiffeomorphAt.localInverse_right_inv
                (isLocalDiffeomorphAt_planarNormalRibbon_zero L p a.component t) hhnear.1,
            a.regionParity_extendedNormalSidePoint true u⟩⟩

end ExteriorArc

end ExoticS4.Movie.SmoothSphericalCrossings
