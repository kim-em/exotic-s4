module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadruple point model (MM10)

Four affine sheets give the local tetrahedral movie change (F l.599–601,
Queffelec–Walker §4.4, §4.9). Their ordered planar tangent directions retain a
continuous invariant even under smooth ambient changes respecting the flag.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple

open Filter Function
open scoped ContDiff Topology

/-- Coordinates of a projected still. -/
abbrev Plane := ℝ × ℝ
/-- Still coordinates together with the movie height. -/
abbrev Projected := Plane × ℝ
/-- Projected movie coordinates together with the over/under depth. -/
abbrev Ambient := Projected × ℝ

/-- Signed affine equations for the four projected sheets, in depth order. -/
def sheetEquation (m s t : ℝ) : Fin 4 → Plane → ℝ
  | 0, p => p.2
  | 1, p => p.1
  | 2, p => p.2 - p.1 - t
  | 3, p => p.2 - m * p.1 + t - s

/-- Parametrized sheet, with source coordinates `(u,t)` and constant depth. -/
def sheet (m s : ℝ) : Fin 4 → Plane → Ambient
  | 0, q => (((q.1, 0), q.2), 0)
  | 1, q => (((0, q.1), q.2), 1)
  | 2, q => (((q.1, q.1 + q.2), q.2), 2)
  | 3, q => (((q.1, m * q.1 - q.2 + s), q.2), 3)

/-- The plane equations describe the actual level projections of the lifts. -/
theorem mem_projected_sheet_iff (m s t : ℝ) (i : Fin 4) (p : Plane) :
    (∃ u, (sheet m s i (u, t)).1.1 = p) ↔ sheetEquation m s t i p = 0 := by
  fin_cases i <;> simp [sheet, sheetEquation, Prod.ext_iff] <;> grind

/-- The lifted sheets are jointly smooth in the isotopy parameter and source. -/
theorem smooth_sheet (m : ℝ) (i : Fin 4) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => sheet m z.1 i z.2) := by
  fin_cases i <;> simp only [sheet] <;> fun_prop

/-- Each sheet is an embedded graph with continuous inverse from two ambient coordinates. -/
theorem isEmbedding_sheet (m s : ℝ) (i : Fin 4) : Topology.IsEmbedding (sheet m s i) := by
  let coordinates (p : Ambient) : Plane :=
    (if i = 1 then p.1.1.2 else p.1.1.1, p.1.2)
  have hleft : LeftInverse coordinates (sheet m s i) := by
    intro q
    fin_cases i <;> simp [coordinates, sheet]
  exact hleft.isEmbedding (by unfold coordinates; split_ifs <;> fun_prop)
    ((smooth_sheet m i).continuous.comp (continuous_const.prodMk continuous_id))

/-- The unique possible triple height after omitting the given sheet. -/
def tripleHeight (m s : ℝ) : Fin 4 → ℝ
  | 0 => s / 2
  | 1 => s / (m + 1)
  | 2 => s
  | 3 => 0

/-- A point on all three sheets obtained by omitting the given index. -/
def triplePoint (m s : ℝ) : Fin 4 → Plane
  | 0 => (0, s / 2)
  | 1 => (-tripleHeight m s 1, 0)
  | 2 => (0, 0)
  | 3 => (0, 0)

/-- At the quadruple incidence all four affine equations vanish together. -/
theorem quadruple_iff (m s t : ℝ) (p : Plane) :
    (∀ i, sheetEquation m s t i p = 0) ↔ s = 0 ∧ t = 0 ∧ p = 0 := by
  simp [Fin.forall_fin_succ, sheetEquation, Prod.ext_iff]
  grind

/-- A three-sheet concurrence fixes both its movie height and its planar point. -/
theorem triple_iff (m s t : ℝ) (p : Plane) (hm : 1 < m) (i : Fin 4) :
    (∀ j, j ≠ i → sheetEquation m s t j p = 0) ↔
      t = tripleHeight m s i ∧ p = triplePoint m s i := by
  fin_cases i <;> simp [Fin.forall_fin_succ, sheetEquation, triplePoint, tripleHeight, Prod.ext_iff]
  all_goals grind

/-- The four projected surface equations meet transversely in `(s,t,x,y)`. -/
def incidenceCoordinates (m : ℝ) : ((ℝ × ℝ) × Plane) ≃ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun z := ((z.2.2, z.2.1), (z.2.2 - z.2.1 - z.1.2,
    z.2.2 - m * z.2.1 + z.1.2 - z.1.1))
  invFun w :=
    let t := w.1.1 - w.1.2 - w.2.1
    ((w.1.1 - m * w.1.2 + t - w.2.2, t), (w.1.2, w.1.1))
  left_inv z := by ext <;> dsimp <;> ring
  right_inv w := by ext <;> dsimp <;> ring
  map_add' z w := by ext <;> simp <;> ring
  map_smul' a z := by ext <;> simp <;> ring

/-- The positive side reads the four triple events in omitted-sheet order `3,1,0,2`. -/
theorem triple_order_pos {m s : ℝ} (hm : 1 < m) (hs : 0 < s) :
    tripleHeight m s 3 < tripleHeight m s 1 ∧ tripleHeight m s 1 < tripleHeight m s 0 ∧
      tripleHeight m s 0 < tripleHeight m s 2 := by
  simp only [tripleHeight]
  exact ⟨by positivity, div_lt_div_of_pos_left hs (by norm_num) (by linarith), by linarith⟩

/-- The negative side reads the same four triple events in the opposite order. -/
theorem triple_order_neg {m s : ℝ} (hm : 1 < m) (hs : s < 0) :
    tripleHeight m s 2 < tripleHeight m s 0 ∧ tripleHeight m s 0 < tripleHeight m s 1 ∧
      tripleHeight m s 1 < tripleHeight m s 3 := by
  have hp := triple_order_pos hm (neg_pos.mpr hs)
  exact ⟨by simpa [tripleHeight, neg_div] using hp.2.2,
    by simpa [tripleHeight, neg_div] using hp.2.1,
    by simpa [tripleHeight, neg_div] using hp.1⟩

/-- Planar tangent directions of the four strands, at every level. -/
def direction (m : ℝ) : Fin 4 → Plane
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | 3 => (1, m)

/-- The determinant of the two planar tangent columns. -/
def planarDet (a b : Plane) : ℝ := a.1 * b.2 - a.2 * b.1

/-- None of the four R3 levels coincides with a pairwise tangency. -/
theorem pairwise_transverse {m : ℝ} (hm : 1 < m) {i j : Fin 4} (hij : i ≠ j) :
    planarDet (direction m i) (direction m j) ≠ 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [planarDet, direction] at * <;> linarith

/-- The affine strands have the stated derivatives at their central concurrence. -/
theorem central_strand (m : ℝ) (i : Fin 4) (u : ℝ) :
    (sheet m 0 i (u, 0)).1.1 = u • direction m i := by
  fin_cases i <;> simp [sheet, direction, mul_comm]

/-- Ordered projective equivalence retains the parameter of the fourth tangent line. -/
theorem parameter_eq_of_ordered_tangents {m n : ℝ} (A : Plane ≃ₗ[ℝ] Plane)
    (c : Fin 4 → ℝ) (h : ∀ i, A (direction m i) = c i • direction n i) : m = n := by
  have heq (a b : ℝ) : A (a, b) = a • A (1, 0) + b • A (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hsum : A (direction m 2) = A (direction m 0) + A (direction m 1) := by
    simpa only [direction, one_smul] using heq 1 1
  have hfour : A (direction m 3) = A (direction m 0) + m • A (direction m 1) := by
    simpa only [direction, one_smul] using heq 1 m
  simp only [h] at hsum hfour
  simp only [Fin.isValue, direction, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero,
    Prod.mk_add_mk, add_zero, zero_add, Prod.ext_iff] at hsum hfour
  have hc : c 0 ≠ 0 := by
    intro hz
    simpa [hz, direction] using A.injective ((h 0).trans (show _ = A 0 by simp [hz]))
  exact (mul_left_cancel₀ hc (by simpa [hfour.1, ← hsum.2, hsum.1, mul_comm m] using hfour.2)).symm

/-- Parameters whose ordered tangent lines can be sent to a given ordered tuple. -/
def orderedParameters (target : Fin 4 → Plane) : Set ℝ :=
  {m | ∃ (A : Plane ≃ₗ[ℝ] Plane) (c : Fin 4 → ℝˣ),
    ∀ i, A (direction m i) = (c i : ℝ) • target i}

/-- Restricting a smooth flag equivalence to the central plane produces the ordered
tangent equivalence, by differentiating each actual affine strand. -/
theorem orderedParameters_of_planar_chart {m : ℝ} {target : Fin 4 → Plane}
    (φ : Plane → Plane) (A : Plane ≃L[ℝ] Plane)
    (hφ : HasFDerivAt φ A.toContinuousLinearMap 0)
    (strand : Fin 4 → ℝ → Plane) (ρ : Fin 4 → ℝ → ℝ) (c : Fin 4 → ℝˣ)
    (hρ : ∀ i, HasDerivAt (ρ i) (c i : ℝ) 0)
    (hstrand : ∀ i, HasDerivAt (strand i) (target i) (ρ i 0))
    (hchart : ∀ i, ∀ᶠ u in 𝓝 (0 : ℝ), φ ((sheet m 0 i (u, 0)).1.1) = strand i (ρ i u)) :
    m ∈ orderedParameters target := by
  refine ⟨A.toLinearEquiv, c, fun i => ?_⟩
  have ha := hφ.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id (0 : ℝ)).smul_const (direction m i)) (by simp)
  exact (one_smul ℝ (direction m i) ▸ ha).unique
    (((hstrand i).scomp 0 (hρ i)).congr_of_eventuallyEq (by
      simpa only [Filter.EventuallyEq, Function.comp_def, id, central_strand] using hchart i))

/-- An ordered tangent tuple can account for at most one parameter. -/
theorem orderedParameters_subsingleton (target : Fin 4 → Plane) :
    (orderedParameters target).Subsingleton := by
  rintro m ⟨A, c, hc⟩ n ⟨B, d, hd⟩
  refine parameter_eq_of_ordered_tangents (A.trans B.symm)
    (fun i => ((c i * (d i)⁻¹ : ℝˣ) : ℝ)) ?_
  intro i
  apply B.injective
  simp only [LinearEquiv.trans_apply, B.apply_symm_apply, map_smul, hc, hd, smul_smul,
    ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one]

/-- Allowing sheet permutations leaves a finite set of parameters per target tuple. -/
theorem unorderedParameters_finite (target : Fin 4 → Plane) :
    (⋃ σ : Equiv.Perm (Fin 4), orderedParameters (target ∘ σ)).Finite :=
  Set.finite_iUnion fun σ => (orderedParameters_subsingleton (target ∘ σ)).finite

/-- Even with arbitrary sheet permutations, finitely many fixed tuples cannot model
all the affine transverse quadruple points with parameter greater than one. -/
theorem exists_parameter_outside_catalogue {ι : Type*} [Finite ι]
    (target : ι → Fin 4 → Plane) :
    ∃ m > 1, ∀ i (σ : Equiv.Perm (Fin 4)), m ∉ orderedParameters (target i ∘ σ) := by
  have hfinite := Set.finite_iUnion fun i => unorderedParameters_finite (target i)
  obtain ⟨m, hm, hnot⟩ := (Set.Ioi_infinite (1 : ℝ)).exists_notMem_finite hfinite
  exact ⟨m, hm, fun i σ h => hnot (Set.mem_iUnion_of_mem i (Set.mem_iUnion_of_mem σ h))⟩

/-- A globally flag-preserving map that is the identity outside a compact
ambient set induces the identity on the entire projected space. Each depth
line contains a point outside the compact support. -/
theorem projection_eq_of_compact_support {W : Type*} [TopologicalSpace W]
    (f : W × ℝ → W × ℝ) (g : W → W) (K : Set (W × ℝ)) (hK : IsCompact K)
    (hfix : ∀ z ∉ K, f z = z) (hflag : ∀ z, (f z).1 = g z.1) : g = id := by
  obtain ⟨b, hb⟩ := (hK.image continuous_snd).bddAbove
  exact funext fun p =>
    (hflag (p, b + 1)).symm.trans (congrArg Prod.fst (hfix (p, b + 1) fun h =>
      (not_le_of_gt (lt_add_one b)) (hb ⟨(p, b + 1), h, rfl⟩)))

end ExoticS4.Movie.ExceptionalQuadruple
