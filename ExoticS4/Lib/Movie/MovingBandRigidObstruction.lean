module

public import ExoticS4.Lib.Movie.MovingRegularPortRecut
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-! # A regular framed band that is not piecewise rigid

Finite subdivision pastes the original moving normal equations. In fixed pole
coordinates, it cannot in general make the spatial motion of every piece rigid.
This tests a proposed implementation of the changes of cuts in F l.596–605,
692–700 and 1272–1283.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FramedMovie.ProductCuts

open Set

/-- The closed subbands in the finite subdivision, in order of height
(F l.692–700). -/
def subbands : {l r : ℝ} → ProductCuts l r → List (ℝ × ℝ)
  | l, r, .single _ => [(l, r)]
  | _, _, .split left right => left.subbands ++ right.subbands

private theorem eq_on_of_eq_on_subbands {A : Type*} (f : ℝ → A) :
    {l r : ℝ} → (cuts : ProductCuts l r) →
      (∀ b ∈ cuts.subbands, EqOn f (fun _ => f b.1) (Icc b.1 b.2)) →
      EqOn f (fun _ => f l) (Icc l r)
  | _, _, .single _, h, _, ht => h _ (List.mem_cons_self ..) ht
  | _, _, .split (m := m) left right, h, t, ht =>
      let hl := eq_on_of_eq_on_subbands f left
        (fun b hb => h b (List.mem_append_left right.subbands hb))
      let hr := eq_on_of_eq_on_subbands f right
        (fun b hb => h b (List.mem_append_right left.subbands hb))
      if hm : t ≤ m then hl ⟨ht.1, hm⟩
      else (hr ⟨le_of_not_ge hm, ht.2⟩).trans (hl ⟨left.ordered, le_rfl⟩)

/-- If a quantity changes on a subdivided band then it changes on a closed
subband, measured from the actual lower section (F l.692–700). -/
theorem exists_subband_ne {A : Type*} {f : ℝ → A} {l r t : ℝ} (cuts : ProductCuts l r)
    (ht : t ∈ Icc l r) (h : f t ≠ f l) :
    ∃ b ∈ cuts.subbands, ∃ s ∈ Icc b.1 b.2, f s ≠ f b.1 :=
  Classical.byContradiction fun hsub => h (eq_on_of_eq_on_subbands f cuts
    (fun b hb s hs => Classical.byContradiction fun hne => hsub ⟨b, hb, s, hs, hne⟩) ht)

end ExoticS4.Movie.FramedMovie.ProductCuts

namespace ExoticS4.Movie.SmoothSphericalCrossings

open Set Filter TauCeti
open scoped ContDiff Manifold Pointwise Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private def scale (t : ℝ) : ℝ := 1 + BandTranslation.bump t

private theorem scale_pos (t : ℝ) : 0 < scale t :=
  lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right BandTranslation.bump.nonneg)

private theorem scale_collar {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : scale t = 1 := by
  simp only [scale, BandTranslation.bump_zero h, add_zero]

private theorem scale_midpoint : scale (1 / 2) = 2 := by
  norm_num [scale, BandTranslation.bump.one_of_mem_closedBall (x := 1 / 2)
    (by norm_num [BandTranslation.bump])]

private theorem exists_dilation_transport {K : Set E3} (hK : IsCompact K) :
    ∃ (P : SpatialTransport E3 0 (∅ : Set E3)) (U : Set E3),
      IsOpen U ∧ K ⊆ U ∧ ∀ t, EqOn (P.motion t) (fun z => scale t • z) U :=
  let G : ℝ × E3 → E3 := fun z => scale z.1 • z.2
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞ G :=
    (contMDiff_const.add (BandTranslation.bump.contDiff.contMDiff.comp contMDiff_fst)).smul
      contMDiff_snd
  have hs (t : ℝ) : Manifold.IsSmoothEmbedding 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞
      (fun z => G (t, z)) :=
    isSmoothEmbedding_continuousLinearEquiv
      (LinearEquiv.smulOfNeZero ℝ E3 (scale t) (scale_pos t).ne').toContinuousLinearEquiv
  let ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : E3)
  let U := Metric.ball (0 : E3) (r + 1)
  let A := Metric.closedBall (0 : E3) (r + 1)
  let ⟨P, hP⟩ := exists_exactSpatialTransport hG hs (show IsCompact A from isCompact_closedBall ..)
    (c := 1 / 4) (d := 3 / 4)
    (fun t ht z _ => by
      simp only [G, scale_collar (Or.inl ht), scale_collar (Or.inl le_rfl)])
    (fun t ht z _ => by
      simp only [G, scale_collar (Or.inr ht), scale_collar (Or.inr le_rfl)])
    (by norm_num) (C := ∅) isClosed_empty (by simp) 0
  ⟨P, U, Metric.isOpen_ball, hr.trans (Metric.closedBall_subset_ball (lt_add_one r)),
    fun t z hz => by
      simpa only [G, scale_collar (Or.inl (show (0 : ℝ) ≤ 1 / 4 by norm_num)), one_smul] using
        hP t z (Metric.ball_subset_closedBall hz)⟩

private theorem section_carrier_image (P : SpatialTransport E3 0 (∅ : Set E3))
    (S : SurfaceData E3) (t : ℝ) :
    (sectionAt (P.movingTrace S) t).carrier = (P.motion t) '' S.carrier :=
  ((P.motion t).toEquiv.image_eq_preimage_symm S.carrier).symm

private theorem section_sameGerm_at_collar (P : SpatialTransport E3 0 (∅ : Set E3))
    (S : SurfaceData E3) {U : Set E3} (hU : IsOpen U) (hSU : S.carrier ⊆ U)
    {t : ℝ} (ht : EqOn (P.motion t) id U) : S.SameGerm (sectionAt (P.movingTrace S) t) :=
  have hinv (z : E3) (hz : z ∈ U) : (P.motion t).symm z = z :=
    (P.motion t).symm_apply_eq.mpr (ht hz).symm
  have hnear : ∀ᶠ z in 𝓝ˢ S.carrier, z ∈ U := hU.mem_nhdsSet.mpr hSU
  ⟨(section_carrier_image P S t).trans
      ((image_congr (fun _ hz => ht (hSU hz))).trans (image_id _)) |>.symm,
    hnear.mono fun z hz => congrArg S.f (hinv z hz).symm⟩

/-- A projected framed link with two distinct spatial points admits a supported
regular band with fixed collar germs and variable spatial diameter. Every finite subdivision
pastes its actual framed trace. In each subdivision some subband cannot be
obtained from its lower section by a family of spatial isometries in the fixed
pole coordinates. This also rules out the translations used for the decorated
words in `translatedLocalMove` (F l.596–605, 692–700 and 1272–1283). -/
theorem exists_framedBand_no_piecewiseRigid (L : FramedLink) (p : LinkPole L)
    (hL : (range (point L p)).Nontrivial) :
    ∃ P : SpatialTransport E3 0 (∅ : Set E3),
      let S : SurfaceData E3 := ⟨range (point L p), normalEquation L p⟩
      let T := P.movingTrace S
      (∀ t, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → S.SameGerm (sectionAt T t)) ∧
      ∀ cuts : FramedMovie.ProductCuts 0 1,
        cuts.movingTrace P S = traceOn T (Icc 0 1) ∧
        ∃ b ∈ cuts.subbands, ∃ t ∈ Icc b.1 b.2,
          ¬ ∃ g : E3 → E3, Isometry g ∧
            g '' (sectionAt T b.1).carrier = (sectionAt T t).carrier :=
  let S : SurfaceData E3 := ⟨range (point L p), normalEquation L p⟩
  have hK : IsCompact S.carrier := BandTranslation.compact_range_point L p
  let ⟨P, U, hU, hSU, hP⟩ := exists_dilation_transport hK
  let T := P.movingTrace S
  let D := fun t => Metric.diam (sectionAt T t).carrier
  have hD (t : ℝ) : D t = ‖scale t‖ * Metric.diam S.carrier :=
    calc D t = Metric.diam (scale t • S.carrier) :=
           congrArg Metric.diam ((section_carrier_image P S t).trans
             ((image_congr (fun _ hz => hP t (hSU hz))).trans image_smul))
      _ = _ := diam_smul₀ _ _
  have hmid : D (1 / 2) = 2 * Metric.diam S.carrier := by
    simpa only [scale_midpoint, Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))] using hD (1 / 2)
  have hstart : D 0 = Metric.diam S.carrier := by
    simpa only [scale_collar (Or.inl (show (0 : ℝ) ≤ 1 / 4 by norm_num)), norm_one, one_mul]
      using hD 0
  have hdiam : 0 < Metric.diam S.carrier := Metric.diam_pos hL hK.isBounded
  have hdiff : D (1 / 2) ≠ D 0 := ne_of_gt (by linarith only [hmid, hstart, hdiam])
  ⟨P, fun t ht => section_sameGerm_at_collar P S hU hSU (fun z hz => by
      simpa only [scale_collar ht, one_smul, id_eq] using hP t hz),
    fun cuts =>
      let ⟨b, hb, t, ht, hne⟩ := cuts.exists_subband_ne (by constructor <;> norm_num) hdiff
      ⟨cuts.movingTrace_eq P S, b, hb, t, ht,
        fun ⟨g, hg, he⟩ => hne ((congrArg Metric.diam he).symm.trans
          (hg.diam_image (sectionAt T b.1).carrier))⟩⟩

end ExoticS4.Movie.SmoothSphericalCrossings
