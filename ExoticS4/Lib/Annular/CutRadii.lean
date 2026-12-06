module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Tactic.FunProp

/-!
# Positive-radius representatives at fixed meridional cuts

In a metrizable family of ball charts with centers off the cuts, keep a positive
radius through which the entire compact collection of inputs misses the cuts. Forgetting
this radius is a homotopy equivalence, also for moving centers and fixed ordered lists
of levels (F l.380–398). This treats the input supports. Framed tangle extensions
through the shells require additional data.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridionalCut

open Set Metric
open scoped unitInterval ContinuousMap

variable {B : Type*} [PseudoMetricSpace B]

/-- The forbidden radius pairs include the chart's outer wall and every meeting
between the compact family of ball points and the closed cut (F l.380–392).
The compact parameter can range over the disjoint union of finitely many model balls.
The readout may retain both the level and the point if the levels vary. -/
def forbiddenRadii {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y]
    (read : C((B × ℝ) × K, Y)) (cut : Set Y) : Set (B × ℝ) :=
  {p | 1 ≤ p.2} ∪ Prod.fst '' (read ⁻¹' cut)

/-- Compactness makes a ball meeting a closed cut a closed condition in the
parameter and radius together (F l.386–398). -/
theorem isClosed_forbiddenRadii {K Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace Y] (read : C((B × ℝ) × K, Y)) {cut : Set Y} (hc : IsClosed cut) :
    IsClosed (forbiddenRadii read cut) :=
  (isClosed_le continuous_const continuous_snd).union
    (isClosedMap_fst_of_compactSpace _ (hc.preimage read.continuous))

variable (bad : Set (B × ℝ))

/-- Every concentric shell through this positive radius clears the cuts
(F l.386–392). -/
def clearRadii (b : B) : Set ℝ :=
  {r | 0 < r ∧ ∀ s ∈ Icc 0 r, (b, s) ∉ bad}

omit [PseudoMetricSpace B] in
/-- At fixed centers, intermediate choices of clear radius remain clear
(F l.386–398). -/
theorem convex_clearRadii (b : B) : Convex ℝ (clearRadii bad b) :=
  convex_iff_ordConnected.mpr ⟨fun _ hx _ hy _ hz ↦
    ⟨hx.1.trans_le hz.1, fun s hs ↦ hy.2 s ⟨hs.1, hs.2.trans hz.2⟩⟩⟩

/-- Half the distance to the forbidden parameter-radius pairs supplies a
continuous choice of positive scale, without choosing a cut (F l.386–398). -/
def clearanceRadius : C(B, ℝ) where
  toFun b := infDist (b, 0) bad / 2
  continuous_toFun :=
    ((continuous_infDist_pt bad).comp (continuous_id.prodMk continuous_const)).div_const 2

/-- The chosen radius clears every shell, including the final closed ball
(F l.386–398). -/
theorem clearanceRadius_mem (hc : IsClosed bad) (hzero : ∀ b, (b, 0) ∉ bad)
    (hne : bad.Nonempty) (b : B) : clearanceRadius bad b ∈ clearRadii bad b := by
  have hp : 0 < infDist (b, 0) bad :=
    (infDist_pos_iff_notMem_closure hne).mp (by simpa only [hc.closure_eq] using hzero b)
  exact ⟨half_pos hp, fun s hs hbad ↦
    ((show s ≤ infDist (b, 0) bad / 2 from hs.2).trans_lt (half_lt_self hp)).not_ge
      (by simpa only [dist_prod_same_left, Real.dist_eq, zero_sub, abs_neg,
            abs_of_nonneg (show 0 ≤ s from hs.1)] using infDist_le_dist_of_mem (x := (b, 0)) hbad)⟩

/-- For compact input charts, forgetting a common clear positive scale is a homotopy
equivalence over the center-clear base. The inverse selects a scale continuously.
The homotopy holds the base parameter (hence the levels and centers) fixed throughout
(F l.386–398). -/
def forgetRadiusEquiv {K Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace Y] (read : C((B × ℝ) × K, Y)) (cut : Set Y) (hc : IsClosed cut)
    (hcenter : ∀ b z, read ((b, 0), z) ∉ cut) :
    {p : B × ℝ // p.2 ∈ clearRadii (forbiddenRadii read cut) p.1} ≃ₕ B :=
  let bad := forbiddenRadii read cut
  let E := {p : B × ℝ // p.2 ∈ clearRadii bad p.1}
  let forget : C(E, B) := ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtypeVal⟩
  let safe (b : B) : clearanceRadius bad b ∈ clearRadii bad b :=
    clearanceRadius_mem bad (isClosed_forbiddenRadii read hc)
      (fun b ↦ fun h ↦ h.elim (fun hwall ↦ (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) hwall)
        (fun ⟨⟨_, z⟩, hz, rfl⟩ ↦ hcenter b z hz)) ⟨(b, 1), Or.inl (le_refl (1 : ℝ))⟩ b
  let sectionMap : C(B, E) := ⟨fun b ↦ ⟨(b, clearanceRadius bad b), safe b⟩,
    (continuous_id.prodMk (clearanceRadius bad).continuous).subtype_mk _⟩
  { toFun := forget
    invFun := sectionMap
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩
    left_inv := ⟨{
      toFun := fun p ↦ ⟨(forget p.2, AffineMap.lineMap (clearanceRadius bad (forget p.2))
        p.2.val.2 (p.1 : ℝ)), (convex_clearRadii bad _).lineMap_mem
          (safe (forget p.2)) p.2.property p.1.property⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        simp only [AffineMap.lineMap_apply_module]
        fun_prop
      map_zero_left := fun _ ↦ Subtype.ext (Prod.ext rfl (AffineMap.lineMap_apply_zero _ _))
      map_one_left := fun _ ↦ Subtype.ext (Prod.ext rfl (AffineMap.lineMap_apply_one _ _)) }⟩ }

/-- At a clear radius, every chart point lies off the cut. Any child placed in its
parent's compact model ball therefore inherits every listed cut, with its actual
placement unchanged (F l.380–384, 427–430). -/
theorem clear_under_insertion {K Y L : Type*} [TopologicalSpace K] [TopologicalSpace Y]
    (read : C((B × ℝ) × K, Y)) (cut : Set Y) {b : B} {r : ℝ}
    (hr : r ∈ clearRadii (forbiddenRadii read cut) b) (child : L → K) (z : L) :
    read ((b, r), child z) ∉ cut :=
  fun h ↦ hr.2 r ⟨hr.1.le, le_rfl⟩ (Or.inr ⟨((b, r), child z), h, rfl⟩)

end ExoticS4.Annular.MeridionalCut
