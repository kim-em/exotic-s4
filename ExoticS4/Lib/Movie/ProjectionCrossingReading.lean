module

public import ExoticS4.Lib.Movie.FlagQuadrupleCharts
public import ExoticS4.Lib.Movie.ExceptionalQuadruple
import Mathlib.Tactic.Linarith

/-!
# Reading ordinary crossings in the actual projection and height

F l.587–601. In standard source charts, invert the transverse still-pair
equation at the actual projected crossing. The two lifts remain on their
physical sheets. Their height is the prescribed height, and their depth
order comes from the embedding.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily

open Filter Function Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- The depth forgotten by projection (F l.587–601). -/
def depth (A : FlagFamily M) (s : ℝ) (p : M) : ℝ := (A.embed s p).2

/-- The depth order of distinct lifts of a common projection is strict
(F l.587–601). -/
theorem injective_depth_of_multiple (A : FlagFamily M) {k : ℕ} (q : A.multiple k) :
    Injective (fun i => A.depth q.val.1 (q.val.2 i)) :=
  fun i j h => q.property.1 ((A.embedding _).injective (Prod.ext (q.property.2 i j) h))

/-- The depth order extends to a neighborhood of all the actual participating
source points, simultaneously for every pair of labels (F l.587–601). -/
theorem eventually_depth_order_of_multiple (A : FlagFamily M) {k : ℕ} (q : A.multiple k) :
    ∀ᶠ z : ℝ × (Fin k → M) in 𝓝 q.val,
      ∀ i j, A.depth z.1 (z.2 i) < A.depth z.1 (z.2 j) ↔
        A.depth q.val.1 (q.val.2 i) < A.depth q.val.1 (q.val.2 j) := by
  have hcont (i : Fin k) : Continuous (fun z : ℝ × (Fin k → M) => A.depth z.1 (z.2 i)) :=
    (A.smooth.continuous.comp (continuous_fst.prodMk ((continuous_apply i).comp
      continuous_snd))).snd
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  rcases eq_or_ne i j with rfl | hij
  · exact Eventually.of_forall fun _ => iff_of_false (lt_irrefl _) (lt_irrefl _)
  rcases lt_or_gt_of_ne (fun h => hij (A.injective_depth_of_multiple q h)) with h | h
  · exact ((hcont i).continuousAt.eventually_lt (hcont j).continuousAt h).mono
      fun _ hz => iff_of_true hz h
  · exact ((hcont j).continuousAt.eventually_lt (hcont i).continuousAt h).mono
      fun _ hz => iff_of_false (not_lt_of_gt hz) (not_lt_of_gt h)

/-- A local reading of a labelled transverse crossing, with coordinates on
each actual source sheet. Both clocks are physical clocks (F l.587–601). -/
structure StillCrossingReading (A : FlagFamily M) (q : A.multiple 2) where
  /-- Source coordinates of the two crossing points at outer time and movie height. -/
  coordinates : (ℝ × ℝ) → Fin 2 → FlagSourcePlane
  center : coordinates (q.val.1, A.height q.val.1 (q.val.2 0)) = sourceChartCenter q.val.2
  smooth : ContDiffAt ℝ ∞ coordinates (q.val.1, A.height q.val.1 (q.val.2 0))
  /-- The pair is the unique local solution across both time and height. -/
  unique : ∀ᶠ z : (ℝ × ℝ) × (Fin 2 → FlagSourcePlane) in
      𝓝 ((q.val.1, A.height q.val.1 (q.val.2 0)), sourceChartCenter q.val.2),
    A.pairValues q.val.2 (z.1.1, z.2) = (0, z.1.2) ↔ coordinates z.1 = z.2
  /-- The graph consists of solutions of the original still-pair equation. -/
  realizes : ∀ᶠ z : ℝ × ℝ in 𝓝 (q.val.1, A.height q.val.1 (q.val.2 0)),
    A.pairValues q.val.2 (z.1, coordinates z) = (0, z.2)

namespace StillCrossingReading

variable {A : FlagFamily M} {q : A.multiple 2} (R : A.StillCrossingReading q)

/-- The lifted crossing points in the original surface continuation
(F l.587–601). -/
def sources (z : ℝ × ℝ) (i : Fin 2) : M :=
  (chartAt FlagSourcePlane (q.val.2 i)).symm (R.coordinates z i)

@[simp] theorem sources_center :
    R.sources (q.val.1, A.height q.val.1 (q.val.2 0)) = q.val.2 :=
  funext fun i => (congrArg ((chartAt FlagSourcePlane (q.val.2 i)).symm ∘
    (fun f : Fin 2 → FlagSourcePlane => f i)) R.center).trans
    ((chartAt FlagSourcePlane (q.val.2 i)).left_inv (mem_chart_source _ _))

theorem continuousAt_sources :
    ContinuousAt R.sources (q.val.1, A.height q.val.1 (q.val.2 0)) := by
  refine continuousAt_pi.mpr fun i => ?_
  have hc := (continuous_apply i).continuousAt.comp R.smooth.continuousAt
  have ht : R.coordinates (q.val.1, A.height q.val.1 (q.val.2 0)) i ∈
      (chartAt FlagSourcePlane (q.val.2 i)).target :=
    (congrArg (fun f : Fin 2 → FlagSourcePlane => f i) R.center).symm ▸ mem_chart_target _ _
  exact ((chartAt FlagSourcePlane (q.val.2 i)).continuousAt_symm ht).comp
    (f := fun z : ℝ × ℝ => R.coordinates z i) hc

/-- Read both original lifted points at the prescribed height, with the
original strict over/under order (F l.587–601). -/
theorem eventually_reads :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (q.val.1, A.height q.val.1 (q.val.2 0)),
      (z.1, R.sources z) ∈ A.multiple 2 ∧
      (∀ i, A.height z.1 (R.sources z i) = z.2) ∧
      ∀ i j, A.depth z.1 (R.sources z i) < A.depth z.1 (R.sources z j) ↔
        A.depth q.val.1 (q.val.2 i) < A.depth q.val.1 (q.val.2 j) := by
  have ht := continuousAt_fst.prodMk R.continuousAt_sources
  have ht' : Tendsto (fun z : ℝ × ℝ => (z.1, R.sources z))
      (𝓝 (q.val.1, A.height q.val.1 (q.val.2 0))) (𝓝 q.val) := by
    simpa only [ContinuousAt, R.sources_center, Prod.mk.eta] using ht
  filter_upwards [R.realizes, ht'.eventually (A.eventually_depth_order_of_multiple q)]
    with z hz hd
  have hp : A.projection z.1 (R.sources z 1) = A.projection z.1 (R.sources z 0) :=
    sub_eq_zero.mp (congrArg (fun a : (Fin 1 → FlagProjectionSpace) × ℝ => a.1 0) hz)
  have hh : A.height z.1 (R.sources z 0) = z.2 :=
    congrArg (fun a : (Fin 1 → FlagProjectionSpace) × ℝ => a.2) hz
  have hn : R.sources z 0 ≠ R.sources z 1 := fun he =>
    (lt_or_gt_of_ne (A.injective_depth_of_multiple q |>.ne Fin.zero_ne_one)).elim
      (fun h => (hd 0 1).mpr h |>.ne (congrArg (A.depth z.1) he))
      (fun h => (hd 1 0).mpr h |>.ne (congrArg (A.depth z.1) he.symm))
  refine ⟨⟨?_, ?_⟩, ?_, hd⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i
    · exact hh
    · exact (congrArg (fun p : FlagProjectionSpace => p.2.2) hp).trans hh

end StillCrossingReading

/-- Construct the local crossing reading by implicit inversion. This takes
the exact still-pair rank at the actual incidence (F l.587–601). -/
theorem exists_stillCrossingReading [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]
    (A : FlagFamily M) (q : A.multiple 2) (h : A.IsTransverseStillPair q.val.1 q.val.2) :
    Nonempty (A.StillCrossingReading q) := by
  let p := (q.val.1, A.height q.val.1 (q.val.2 0))
  let c := sourceChartCenter q.val.2
  let F := A.pairValues q.val.2
  let G (z : (ℝ × ℝ) × (Fin 2 → FlagSourcePlane)) :=
    F (z.1.1, z.2) - (0, z.1.2)
  have hF := A.contDiffAt_pairValues q.val.1 q.val.2
  have hG : ContDiffAt ℝ ∞ G (p, c) :=
    (hF.comp (p, c) (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub
      (contDiffAt_const.prodMk contDiffAt_fst.snd)
  have hd₀ : A.multipleDifference q.val.2 (p.1, c) = 0 := funext fun i =>
    sub_eq_zero.mpr (by
      simpa only [p, c, sourceChartCenter,
        (chartAt FlagSourcePlane _).left_inv (mem_chart_source _ _)] using
        q.property.2 i.succ 0)
  have hg : G (p, c) = 0 := by
    simp [G, F, pairValues, hd₀, p, c, projectionInSourceCharts, sourceChartCenter, height,
      (chartAt FlagSourcePlane _).left_inv (mem_chart_source _ _)]
  have hF' : fderiv ℝ (fun z => F (p.1, z)) c =
      fderiv ℝ F (p.1, c) ∘L ContinuousLinearMap.inr ℝ ℝ (Fin 2 → FlagSourcePlane) :=
    (((hF.differentiableAt (by simp)).hasFDerivAt.comp c
      (hasFDerivAt_prodMk_right p.1 c))).fderiv
  have hG' : fderiv ℝ (fun z => G (p, z)) c =
      fderiv ℝ G (p, c) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin 2 → FlagSourcePlane) :=
    (((hG.differentiableAt (by simp)).hasFDerivAt.comp c
      (hasFDerivAt_prodMk_right p c))).fderiv
  have hd : fderiv ℝ (fun z => G (p, z)) c = fderiv ℝ (fun z => F (p.1, z)) c :=
    ((((hF.differentiableAt (by simp)).hasFDerivAt.comp c
      (hasFDerivAt_prodMk_right p.1 c))).sub_const
        ((0 : Fin 1 → FlagProjectionSpace), p.2)).fderiv.trans hF'.symm
  have hi : (fderiv ℝ G (p, c) ∘L
      ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Fin 2 → FlagSourcePlane)).IsInvertible :=
    hG' ▸ hd.symm ▸ hF'.symm ▸ h.isInvertible_pairValues
  exact ⟨⟨hG.implicitFunction (by simp) hi, hG.implicitFunction_apply_self (by simp) hi,
    hG.contDiffAt_implicitFunction (by simp) hi,
    (hG.eventually_apply_eq_iff_implicitFunction (by simp) hi).mono fun z hz => by
      simpa only [hg, G, sub_eq_zero] using hz,
    (hG.eventually_apply_implicitFunction (by simp) hi).mono fun z hz => by
      simpa only [hg, G, sub_eq_zero] using hz⟩⟩

section CrossingSign

variable [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M]

/-- The actual projected sheet in the source chart at `p` (F l.587–601). -/
def sheetProjection (A : FlagFamily M) (p : M) (z : ℝ × FlagSourcePlane) :
    FlagProjectionSpace :=
  A.projection z.1 ((chartAt FlagSourcePlane p).symm z.2)

private theorem smooth_sheetProjection (A : FlagFamily M) (s : ℝ) (p : M) :
    ContDiffAt ℝ ∞ (A.sheetProjection p) (s, chartAt FlagSourcePlane p p) :=
  let x : Fin 1 → M := fun _ => p
  let z := (s, chartAt FlagSourcePlane p p)
  have hm : ContDiffAt ℝ ∞ (fun w : ℝ × FlagSourcePlane => (w.1, fun _ : Fin 1 => w.2)) z :=
    contDiffAt_fst.prodMk (contDiffAt_pi.mpr fun _ => contDiffAt_snd)
  have h : ContDiffAt ℝ ∞ (fun w : ℝ × FlagSourcePlane =>
      A.projectionInSourceCharts x (w.1, fun _ : Fin 1 => w.2) 0) z :=
    (A.contDiffAt_projectionInSourceCharts s x 0).comp z
      (f := fun w : ℝ × FlagSourcePlane => (w.1, fun _ : Fin 1 => w.2)) hm
  h

/-- The source derivative of the projected sheet with outer time fixed
(F l.587–601). -/
def spatialDerivative (A : FlagFamily M) (p : M) (z : ℝ × FlagSourcePlane) :
    FlagSourcePlane →L[ℝ] FlagProjectionSpace :=
  fderiv ℝ (fun w => A.sheetProjection p (z.1, w)) z.2

/-- Rotate the height gradient in the oriented source chart (F l.587–601). -/
def heightTangent (L : FlagSourcePlane →L[ℝ] FlagProjectionSpace) : FlagSourcePlane :=
  ((L (0, 1)).2.2, -(L (1, 0)).2.2)

/-- Project the height-level tangent into the two still coordinates (F l.587–601). -/
def stillTangent (L : FlagSourcePlane →L[ℝ] FlagProjectionSpace) : FlagSourcePlane :=
  ((L (heightTangent L)).1, (L (heightTangent L)).2.1)

private def heightLinear (L : FlagSourcePlane →L[ℝ] FlagProjectionSpace) :
    FlagSourcePlane →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) ∘L L

private theorem heightTangent_height (L : FlagSourcePlane →L[ℝ] FlagProjectionSpace) :
    (L (heightTangent L)).2.2 = 0 := by
  let H := heightLinear L
  have hv : heightTangent L = H (0, 1) • ((1, 0) : FlagSourcePlane) -
      H (1, 0) • ((0, 1) : FlagSourcePlane) := by
    ext <;> simp [H, heightLinear, heightTangent]
  change H (heightTangent L) = 0
  rw [hv, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (H (0, 1)), sub_self]

private theorem heightTangent_ne_zero {L : FlagSourcePlane →L[ℝ] FlagProjectionSpace}
    (v : FlagSourcePlane) (h : (L v).2.2 ≠ 0) : heightTangent L ≠ 0 := by
  let H := heightLinear L
  intro h0
  have h₀ : H (0, 1) = 0 := congrArg Prod.fst h0
  have h₁ : H (1, 0) = 0 := neg_eq_zero.mp (congrArg Prod.snd h0)
  have hv : v = v.1 • ((1, 0) : FlagSourcePlane) + v.2 • ((0, 1) : FlagSourcePlane) := by
    ext <;> simp
  apply h
  change H v = 0
  calc
    H v = H (v.1 • (1, 0) + v.2 • (0, 1)) := congrArg H hv
    _ = 0 := by rw [map_add, map_smul, map_smul, h₀, h₁, smul_zero, smul_zero, add_zero]

private theorem planarDet_ne_zero_of_inj {a b : FlagSourcePlane}
    (h : ∀ u v : ℝ, u • a = v • b → u = 0 ∧ v = 0) :
    ExceptionalQuadruple.planarDet a b ≠ 0 := by
  intro hz
  have h1 : b.1 • a = a.1 • b := Prod.ext (mul_comm _ _) (by
    exact (mul_comm _ _).trans (sub_eq_zero.mp hz).symm)
  obtain ⟨hb, ha⟩ := h _ _ h1
  have h2 : b.2 • a = a.2 • b := Prod.ext (by simp [hb, ha]) (mul_comm _ _)
  obtain ⟨_, ha₂⟩ := h _ _ h2
  have ha0 : a = 0 := Prod.ext ha ha₂
  exact one_ne_zero (h 1 0 (by simp [ha0])).1

private theorem pairValues_derivative (A : FlagFamily M) (s : ℝ) (x : Fin 2 → M) :
    let L i := A.spatialDerivative (x i) (s, sourceChartCenter x i)
    ∀ v : Fin 2 → FlagSourcePlane,
      fderiv ℝ (fun w => A.pairValues x (s, w)) (sourceChartCenter x) v =
        (fun i : Fin 1 => L i.succ (v i.succ) - L 0 (v 0), (L 0 (v 0)).2.2) := by
  intro L v
  let z := sourceChartCenter x
  have hp (i : Fin 2) : HasFDerivAt (fun w : Fin 2 → FlagSourcePlane =>
      A.sheetProjection (x i) (s, w i))
      (L i ∘L ContinuousLinearMap.proj i) z := by
    let e : (Fin 2 → FlagSourcePlane) →L[ℝ] FlagSourcePlane := ContinuousLinearMap.proj i
    have hslice : HasFDerivAt (fun u => A.sheetProjection (x i) (s, u)) (L i) (z i) :=
      (((A.smooth_sheetProjection s (x i)).differentiableAt (by simp)).hasFDerivAt.comp (z i)
        (hasFDerivAt_prodMk_right s (z i))).differentiableAt.hasFDerivAt
    exact hslice.comp z e.hasFDerivAt
  have hd := (hasFDerivAt_pi.mpr fun i : Fin 1 => (hp i.succ).sub (hp 0)).prodMk (hp 0).snd.snd
  exact congrArg (fun d : (Fin 2 → FlagSourcePlane) →L[ℝ]
    (Fin 1 → FlagProjectionSpace) × ℝ => d v) hd.fderiv

private theorem transverse_tangents (A : FlagFamily M) {s : ℝ} {x : Fin 2 → M}
    (h : A.IsTransverseStillPair s x) :
    let L i := A.spatialDerivative (x i) (s, sourceChartCenter x i)
    ExceptionalQuadruple.planarDet (stillTangent (L 0)) (stillTangent (L 1)) ≠ 0 := by
  intro L
  let D := fderiv ℝ (fun w => A.pairValues x (s, w)) (sourceChartCenter x)
  have hd := A.pairValues_derivative s x
  have hs : Surjective D := h
  obtain ⟨w, hw⟩ := hs (0, 1)
  have hw₀ : (L 0 (w 0)).2.2 = 1 := congrArg Prod.snd ((hd w).symm.trans hw)
  have hw₁ : L 1 (w 1) = L 0 (w 0) :=
    sub_eq_zero.mp (congrArg (fun y : (Fin 1 → FlagProjectionSpace) × ℝ => y.1 0)
      ((hd w).symm.trans hw))
  have hn₀ := heightTangent_ne_zero (w 0) (hw₀ ▸ one_ne_zero)
  have hn₁ := heightTangent_ne_zero (w 1) (hw₁ ▸ hw₀ ▸ one_ne_zero)
  have hi : Injective D :=
    ((ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
      (by simp [FlagSourcePlane, FlagProjectionSpace, Module.finrank_pi_fintype,
        Module.finrank_prod])).mpr hs).injective
  apply planarDet_ne_zero_of_inj
  intro u v huv
  let r : Fin 2 → FlagSourcePlane := ![u • heightTangent (L 0), v • heightTangent (L 1)]
  have hd_r : D r = 0 := by
    have hr₀ : r 0 = u • heightTangent (L 0) := rfl
    have hr₁ : r 1 = v • heightTangent (L 1) := rfl
    have he : L 1 (r 1) = L 0 (r 0) := by
      rw [hr₀, hr₁, map_smul, map_smul]
      exact Prod.ext (congrArg (fun w : FlagSourcePlane => w.1) huv.symm)
        (Prod.ext (congrArg (fun w : FlagSourcePlane => w.2) huv.symm)
          (by
            change v * (heightLinear (L 1)) (heightTangent (L 1)) =
              u * (heightLinear (L 0)) (heightTangent (L 0))
            rw [show (heightLinear (L 1)) (heightTangent (L 1)) = 0 from heightTangent_height _,
              show (heightLinear (L 0)) (heightTangent (L 0)) = 0 from heightTangent_height _,
              mul_zero, mul_zero]))
    refine (hd r).trans (Prod.ext (funext fun i => ?_) ?_)
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact sub_eq_zero.mpr he
    · change heightLinear (L 0) (r 0) = 0
      rw [hr₀, map_smul, show heightLinear (L 0) (heightTangent (L 0)) = 0 from
        heightTangent_height _, smul_zero]
  have hr := hi (hd_r.trans D.map_zero.symm)
  exact ⟨(smul_eq_zero.mp (congrFun hr 0)).resolve_right hn₀,
    (smul_eq_zero.mp (congrFun hr 1)).resolve_right hn₁⟩

namespace StillCrossingReading

variable {A : FlagFamily M} {q : A.multiple 2}

/-- The oriented projected tangent of an actual still. The Boolean records
whether the standard source chart agrees with the chosen orientation. The
height gradient determines the oriented tangent within that chart
(F l.587–601). -/
def tangent (R : A.StillCrossingReading q) (positiveChart : Fin 2 → Bool)
    (z : ℝ × ℝ) (i : Fin 2) : FlagSourcePlane :=
  let v := stillTangent (A.spatialDerivative (q.val.2 i) (z.1, R.coordinates z i))
  if positiveChart i then v else -v

/-- Signed determinant in overpass-first order. Its positive sign is read
from the actual source orientation and lift, with larger depth over
(F l.587–601). -/
def crossingDet (R : A.StillCrossingReading q) (positiveChart : Fin 2 → Bool)
    (z : ℝ × ℝ) : ℝ :=
  let a := R.tangent positiveChart z 0
  let b := R.tangent positiveChart z 1
  if A.depth z.1 (R.sources z 1) < A.depth z.1 (R.sources z 0) then
    ExceptionalQuadruple.planarDet a b else ExceptionalQuadruple.planarDet b a

/-- The centre has a nonzero signed determinant for every choice of source
orientations, as a consequence of the actual still-pair rank (F l.587–601). -/
theorem crossingDet_center_ne_zero (R : A.StillCrossingReading q)
    (h : A.IsTransverseStillPair q.val.1 q.val.2) (o : Fin 2 → Bool) :
    R.crossingDet o (q.val.1, A.height q.val.1 (q.val.2 0)) ≠ 0 := by
  have hn := A.transverse_tangents h
  simp only [crossingDet, tangent, R.center]
  split <;> split <;> split <;>
    simp only [ExceptionalQuadruple.planarDet, Prod.fst_neg, Prod.snd_neg] at hn ⊢ <;>
    intro hz <;> apply hn <;> linarith only [hz]

private theorem continuousAt_tangent (R : A.StillCrossingReading q) (o : Fin 2 → Bool) (i : Fin 2) :
    ContinuousAt (fun z => R.tangent o z i) (q.val.1, A.height q.val.1 (q.val.2 0)) := by
  let z := (q.val.1, A.height q.val.1 (q.val.2 0))
  let p := q.val.2 i
  let g (w : ℝ × ℝ) := (w.1, R.coordinates w i)
  have hg : ContinuousAt g z :=
    continuousAt_fst.prodMk ((continuous_apply i).continuousAt.comp R.smooth.continuousAt)
  have hc : g z = (q.val.1, chartAt FlagSourcePlane p p) :=
    Prod.ext rfl (congrArg (fun f : Fin 2 → FlagSourcePlane => f i) R.center)
  have haux : ContDiffAt ℝ ∞
      (fun w : (ℝ × FlagSourcePlane) × FlagSourcePlane => A.sheetProjection p (w.1.1, w.2))
      ((q.val.1, chartAt FlagSourcePlane p p), chartAt FlagSourcePlane p p) :=
    (A.smooth_sheetProjection q.val.1 p).comp _
      (f := fun w : (ℝ × FlagSourcePlane) × FlagSourcePlane => (w.1.1, w.2))
      (g := A.sheetProjection p)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hs : ContDiffAt ℝ 0 (A.spatialDerivative p) (g z) := hc.symm ▸
    (haux.fderiv (f := fun w v => A.sheetProjection p (w.1, v)) contDiffAt_snd (by simp))
  have hD : ContinuousAt (A.spatialDerivative p ∘ g) z := hs.continuousAt.comp hg
  have hv : ContinuousAt (fun w => stillTangent (A.spatialDerivative p (g w))) z := by
    unfold stillTangent heightTangent
    fun_prop
  by_cases hi : o i = true
  · simpa [tangent, hi] using hv
  · have hn : ContinuousAt (fun w => -stillTangent (A.spatialDerivative p (g w))) z := by
      fun_prop
    simpa [tangent, hi] using hn

/-- The sign read from the actual tangents and depth is locally constant
through nearby readings of the same crossing (F l.587–601). -/
theorem eventually_sign (R : A.StillCrossingReading q)
    (h : A.IsTransverseStillPair q.val.1 q.val.2) (o : Fin 2 → Bool) :
    ∀ᶠ z in 𝓝 (q.val.1, A.height q.val.1 (q.val.2 0)),
      (0 < R.crossingDet o z ↔ 0 < R.crossingDet o (q.val.1, A.height q.val.1 (q.val.2 0))) ∧
        R.crossingDet o z ≠ 0 := by
  let c := (q.val.1, A.height q.val.1 (q.val.2 0))
  let D (i j : Fin 2) (z : ℝ × ℝ) :=
    ExceptionalQuadruple.planarDet (R.tangent o z i) (R.tangent o z j)
  have hD (i j : Fin 2) : ContinuousAt (D i j) c := by
    have hi := R.continuousAt_tangent o i
    have hj := R.continuousAt_tangent o j
    exact (hi.fst.mul hj.snd).sub (hi.snd.mul hj.fst)
  have hEq : R.crossingDet o =ᶠ[𝓝 c]
      (if A.depth q.val.1 (q.val.2 1) < A.depth q.val.1 (q.val.2 0) then D 0 1 else D 1 0) :=
    R.eventually_reads.mono fun z hz => by
      simp only [crossingDet, D, hz.2.2 1 0]
      split <;> rfl
  have hcont : ContinuousAt (R.crossingDet o) c :=
    (by split <;> exact hD .. : ContinuousAt
      (if A.depth q.val.1 (q.val.2 1) < A.depth q.val.1 (q.val.2 0) then D 0 1 else D 1 0) c).congr
        hEq.symm
  rcases lt_or_gt_of_ne (R.crossingDet_center_ne_zero h o) with hn | hp
  · exact (hcont.eventually_lt continuousAt_const hn).mono
      fun _ hn' => ⟨iff_of_false (not_lt_of_gt hn') (not_lt_of_gt hn), hn'.ne⟩
  · exact (continuousAt_const.eventually_lt hcont hp).mono
      fun _ hp' => ⟨iff_of_true hp' hp, hp'.ne'⟩

end StillCrossingReading

end CrossingSign

end ExoticS4.Movie.FlagFamily
