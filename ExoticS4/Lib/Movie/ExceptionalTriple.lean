module

public import ExoticS4.Lib.Movie.ExceptionalQuadruple

/-!
# Triple confluence and triple incidence at double-curve tangency (MM5 and MM6)

F l.599–601 and Queffelec–Walker §4.4. The three displayed affine or quadratic
strands have separate, constant depths. In MM5 the triple locus folds over the
outer parameter. In MM6 a specific pair has an ordinary projected tangency at
the same height as an R3 incidence at the exceptional parameter.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalTriple

open ExceptionalQuadruple (Ambient Plane planarDet)
open scoped ContDiff

/-- MM5, with two fixed axes and a third line translating by `t²-s`. -/
def confluence (s : ℝ) : Fin 3 → Plane → Ambient
  | 0, q => (((q.1, 0), q.2), 0)
  | 1, q => (((0, q.1), q.2), 1)
  | 2, q => (((q.1, q.1 + q.2 ^ 2 - s), q.2), 2)

/-- MM6, with a fixed horizontal line, a parabola and a vertical test strand. -/
def atTangency (s : ℝ) : Fin 3 → Plane → Ambient
  | 0, q => (((q.1, 0), q.2), 0)
  | 1, q => (((q.1, q.1 ^ 2 + q.2), q.2), 1)
  | 2, q => (((s, q.1), q.2), 2)

/-- Three actual sheets have a common planar point at level `(s,t)`. -/
def Concurrent (e : ℝ → Fin 3 → Plane → Ambient) (s t : ℝ) (p : Plane) : Prop :=
  ∀ i, ∃ u, (e s i (u, t)).1.1 = p

/-- MM5's triple-incidence curve is `s=t²`; all three level tangents are
pairwise transverse. -/
theorem confluence_iff (s t : ℝ) (p : Plane) :
    Concurrent confluence s t p ↔ s = t ^ 2 ∧ p = 0 := by
  simp [Concurrent, confluence, Fin.forall_fin_succ, Prod.ext_iff]
  grind

/-- The two triple levels after the fold are on opposite sides of zero. -/
theorem confluence_levels {s : ℝ} (hs : 0 < s) (t : ℝ) :
    Concurrent confluence s t 0 ↔ t = -Real.sqrt s ∨ t = Real.sqrt s := by
  rw [confluence_iff]
  grind [Real.sq_sqrt (le_of_lt hs), sq_eq_sq_iff_eq_or_eq_neg]

/-- MM6 has one R3 incidence at `t=-s²`, on the side `x=s` of the tangency. -/
theorem atTangency_concurrent_iff (s t : ℝ) (p : Plane) :
    Concurrent atTangency s t p ↔ t = -(s ^ 2) ∧ p = (s, 0) := by
  simp [Concurrent, atTangency, Fin.forall_fin_succ, Prod.ext_iff]
  grind

/-- For the two graphs of MM6 the first pair is tangent at an intersection
exactly at `t=0`, `x=0`. Away from `s=0` the R3 occurs before this R2. -/
theorem atTangency_pair_iff (x t : ℝ) :
    ((x ^ 2 + t = 0) ∧ planarDet (1, 0) (1, 2 * x) = 0) ↔ x = 0 ∧ t = 0 := by
  grind [planarDet]

end ExoticS4.Movie.ExceptionalTriple
