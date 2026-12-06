module

public import ExoticS4.Lib.Movie.FlagGeneric
public import ExoticS4.Lib.Movie.ExceptionalTriple
public import ExoticS4.Lib.Movie.ExceptionalBranchMovies
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Canonical representatives for the Carter–Saito comparison types

Bar-Natan Figures 11–13, Queffelec–Walker §4.9, and F l.599–601. The finite
index is the existing `ExceptionalKind`. Coordinates are `(x,y,t,w)`.
The quadruple representative has a real slope modulus. Exterior placement,
collars, sheet orientations and full normal framings belong to a realization.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalModel

open ExceptionalQuadruple (Plane Ambient)
open scoped ContDiff

/-- A finite collection of parametrized sheet charts. Each sheet comes with
the source coordinates used in its parametrization. The model
is used on sufficiently small open neighborhoods of the source origins. -/
structure Charts where
  /-- Number of participating source patches. -/
  count : ℕ
  /-- A sheet map in outer parameter, sheet index and local source coordinate. -/
  sheet : ℝ → Fin count → Plane → FlagAmbientSpace

/-- Read the ambient coordinates in the order used by `FlagFamily`. -/
def pack (z : Ambient) : FlagAmbientSpace := ((z.1.1.1, z.1.1.2, z.1.2), z.2)

/-- Insert an existing model given by charts in display coordinates. -/
def Charts.ofPlanar {n : ℕ} (sheet : ℝ → Fin n → Plane → Ambient) : Charts :=
  ⟨n, fun s i p => pack (sheet s i p)⟩

/-- Ordinary local events that can occupy either of the disjoint supports
in a distant exchange. Their sign and direction variants use `FramedVocabulary`. -/
inductive OrdinaryKind
  | r1 | r2 | r3 | birth | death | saddle
  deriving DecidableEq

/-- Continuous or finite local parameters of a comparison type. In particular,
choosing the finite MM10 index does not fix its exact smooth tangent configuration. -/
def Parameters : ExceptionalKind → Type
  | .quadruple => {m : ℝ // 1 < m}
  | .distantExchange => OrdinaryKind × OrdinaryKind
  | _ => Unit

/-- Two graph sheets at distinct depths over planes with coordinates `(t,u)`.
The planar equality is exactly `f s t u = 0`. -/
def doubleGraph (f : ℝ → ℝ → ℝ → ℝ) : Charts :=
  ⟨2, fun s i p =>
    if i = 0 then ((p.2, 0, p.1), 0) else ((p.2, f s p.1 p.2, p.1), 1)⟩

/-- A graph with a prescribed surface height in a fixed depth plane. -/
def heightGraph (h : ℝ → Plane → ℝ) : Charts :=
  ⟨1, fun s _ p => ((p.1, p.2, h s p), 0)⟩

/-- The branch confluences MM1 and MM2; `ε=1` is elliptic. -/
def branchConfluence (ε : ℝ) : Charts :=
  ⟨1, fun s _ p => ((p.2 ^ 2, p.2 * (p.2 ^ 2 + ε * p.1 ^ 2 - s), p.1), p.2)⟩

/-- The branch graph meets its own Morse height point (MM12 and MM13). -/
def branchAtMorse (ε : ℝ) : Charts :=
  ⟨1, fun s _ p => ((p.1 * p.2, p.1, p.2 ^ 2 + ε * p.1 ^ 2 + s * p.1), p.2)⟩

/-- The Morse graph meets a different regular sheet (MM14 and MM15). -/
def sheetAtMorse (ε : ℝ) : Charts :=
  ⟨2, fun s i p =>
    if i = 0 then ((p.1, p.2, p.1 ^ 2 + ε * p.2 ^ 2), 0) else ((s, p.2, p.1), 1)⟩

/-- A representative for a single ordinary event at height zero. Its chart
is shifted in height and translated inside the chosen support for a distant exchange. -/
def ordinary : OrdinaryKind → Charts
  | .r1 => ⟨1, fun _ _ p =>
      ProjectionBranch.HeightGraph.lift ExceptionalBranchMovies.MM8Movie.branchHeight 0 p⟩
  | .r2 => doubleGraph fun _ t u => u ^ 2 - t
  | .r3 => Charts.ofPlanar (n := 3) fun _ i p =>
      ExceptionalQuadruple.sheet 2 0 (i.castLE (by decide)) p
  | .birth => heightGraph fun _ p => p.1 ^ 2 + p.2 ^ 2
  | .death => heightGraph fun _ p => -(p.1 ^ 2 + p.2 ^ 2)
  | .saddle => heightGraph fun _ p => p.1 ^ 2 - p.2 ^ 2

/-- A translation along a planar coordinate and along the movie height. -/
def translate (a b : ℝ) (z : FlagAmbientSpace) : FlagAmbientSpace :=
  ((z.1.1 + a, z.1.2.1, z.1.2.2 + b), z.2)

/-- Ordered charts for two ordinary events in separated projected neighborhoods.
In bounded source neighborhoods about their origins the first still coordinates
are separated by the translations by `-2` and `2`. -/
def distant (a b : OrdinaryKind) : Charts :=
  ⟨(ordinary a).count + (ordinary b).count, fun s i p =>
    match finSumFinEquiv.symm i with
    | .inl j => translate (-2) s ((ordinary a).sheet s j p)
    | .inr j => translate 2 (-s) ((ordinary b).sheet s j p)⟩

/-- The cubic controlling the MM9 double height and the MM11 critical direction. -/
def cubicHeight (s u : ℝ) : ℝ := u ^ 3 - s * u

/-- Its critical-point equation is a quadratic in the source direction. -/
theorem hasDerivAt_cubicHeight (s u : ℝ) :
    HasDerivAt (cubicHeight s) (3 * u ^ 2 - s) u := by
  convert ((hasDerivAt_id u).pow 3).sub ((hasDerivAt_id u).const_mul s) using 1
  · rfl
  · simp

/-- The critical-point equation has a simple derivative except at the cusp. -/
theorem hasDerivAt_cubicSlope (s u : ℝ) :
    HasDerivAt (fun v => 3 * v ^ 2 - s) (6 * u) u := by
  convert (((hasDerivAt_id u).pow 2).const_mul 3).sub_const s using 1
  · rfl
  · simp
    ring

/-- MM9's two sheets meet tangentially precisely on the critical graph of the cubic. -/
theorem cubic_tangency_iff (s t u : ℝ) :
    (t - cubicHeight s u = 0 ∧ deriv (fun v => t - cubicHeight s v) u = 0) ↔
      s = 3 * u ^ 2 ∧ t = -(2 * u ^ 3) := by
  rw [((hasDerivAt_cubicHeight s u).const_sub t).deriv]
  grind [cubicHeight]

/-- The tangency loses its quadratic coefficient at just the central parameter,
level and source. The derivative of the slope there varies with `s`. -/
theorem cubic_exceptional_iff (s t u : ℝ) :
    (t - cubicHeight s u = 0 ∧ deriv (fun v => t - cubicHeight s v) u = 0 ∧
      deriv (fun v => 3 * v ^ 2 - s) u = 0) ↔ (s = 0 ∧ t = 0 ∧ u = 0) := by
  rw [(hasDerivAt_cubicSlope s u).deriv, ← and_assoc, cubic_tangency_iff]
  grind

/-- Choose one displayed representative for each comparison, retaining the
continuous MM10 modulus. These charts supply the model side of a comparison. -/
def charts : (k : ExceptionalKind) → Parameters k → Charts
  | .branchConfluenceElliptic, _ => branchConfluence 1
  | .branchConfluenceHyperbolic, _ => branchConfluence (-1)
  | .doubleConfluenceElliptic, _ => doubleGraph fun s t u => u ^ 2 + t ^ 2 - s
  | .doubleConfluenceHyperbolic, _ => doubleGraph fun s t u => u ^ 2 - t ^ 2 - s
  | .tripleConfluence, _ => Charts.ofPlanar ExceptionalTriple.confluence
  | .tripleAtDoubleExtremum, _ => Charts.ofPlanar ExceptionalTriple.atTangency
  | .horizontalBranch, _ => ⟨1, fun s _ p =>
      ProjectionBranch.HeightGraph.lift ProjectionBranch.MM7.height s p⟩
  | .branchThroughSheet, _ => ⟨2, fun s i p =>
      if i = 0 then ProjectionBranch.HeightGraph.lift
        ExceptionalBranchMovies.MM8Movie.branchHeight s p
      else ExceptionalBranchMovies.MM8Movie.extraSheet s p⟩
  | .doubleHeightCusp, _ => doubleGraph fun s t u => t - cubicHeight s u
  | .quadruple, m => Charts.ofPlanar (ExceptionalQuadruple.sheet m.val)
  | .heightBirthDeath, _ => heightGraph fun s p => cubicHeight s p.1 + p.2 ^ 2
  | .branchAtHeightExtremum, _ => branchAtMorse 1
  | .branchAtHeightSaddle, _ => branchAtMorse (-1)
  | .sheetAtHeightExtremum, _ => sheetAtMorse 1
  | .sheetAtHeightSaddle, _ => sheetAtMorse (-1)
  | .distantExchange, a => distant a.1 a.2

/-- Smoothness is tested jointly in the outer parameter and source coordinates. -/
def Charts.IsSmooth (C : Charts) : Prop :=
  ∀ i, ContDiff ℝ ∞ (fun z : ℝ × Plane => C.sheet z.1 i z.2)

private theorem smooth_doubleGraph {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (fun z : ℝ × Plane => f z.1 z.2.1 z.2.2)) :
    (doubleGraph f).IsSmooth := by
  intro i
  change Fin 2 at i
  by_cases hi : i = 0
  · simp only [doubleGraph, hi, ite_true]
    fun_prop
  · simp only [doubleGraph, hi, ite_false]
    fun_prop

private theorem smooth_heightGraph {h : ℝ → Plane → ℝ}
    (hh : ContDiff ℝ ∞ (fun z : ℝ × Plane => h z.1 z.2)) : (heightGraph h).IsSmooth := by
  intro i
  simp only [heightGraph]
  fun_prop

private theorem smooth_ofPlanar {n : ℕ} {e : ℝ → Fin n → Plane → Ambient}
    (he : ∀ i, ContDiff ℝ ∞ (fun z : ℝ × Plane => e z.1 i z.2)) :
    (Charts.ofPlanar e).IsSmooth := by
  intro i
  simp only [Charts.ofPlanar]
  exact (show ContDiff ℝ ∞ pack by fun_prop [pack]).comp (he i)

/-- The ordinary representative depends smoothly on its displayed source coordinates. -/
theorem smooth_ordinary (a : OrdinaryKind) : (ordinary a).IsSmooth := by
  cases a with
  | r1 =>
    intro i
    change ContDiff ℝ ∞ (fun z : ℝ × Plane =>
      ProjectionBranch.HeightGraph.lift ExceptionalBranchMovies.MM8Movie.branchHeight 0 z.2)
    exact (ProjectionBranch.HeightGraph.smooth_lift_slice
      (by fun_prop [ExceptionalBranchMovies.MM8Movie.branchHeight]) 0).comp contDiff_snd
  | r2 => exact smooth_doubleGraph (f := fun _ t u => u ^ 2 - t) (by fun_prop)
  | r3 =>
    apply smooth_ofPlanar
    intro i
    exact (ExceptionalQuadruple.smooth_sheet 2 (i.castLE (by decide))).comp
      (contDiff_const.prodMk contDiff_snd)
  | birth => exact smooth_heightGraph (h := fun _ p => p.1 ^ 2 + p.2 ^ 2) (by fun_prop)
  | death => exact smooth_heightGraph (h := fun _ p => -(p.1 ^ 2 + p.2 ^ 2)) (by fun_prop)
  | saddle => exact smooth_heightGraph (h := fun _ p => p.1 ^ 2 - p.2 ^ 2) (by fun_prop)

/-- Model sheets for a distant exchange remain smooth as the event heights pass. -/
theorem smooth_distant (a b : OrdinaryKind) : (distant a b).IsSmooth := by
  intro i
  simp only [distant]
  cases hi : finSumFinEquiv.symm i with
  | inl j =>
    simp only [translate]
    have hj := smooth_ordinary a j
    fun_prop
  | inr j =>
    simp only [translate]
    have hj := smooth_ordinary b j
    fun_prop

/-- Every representative in the finite comparison catalogue has jointly smooth
sheet formulas, including the continuously parameterized quadruple family. -/
theorem smooth_charts (k : ExceptionalKind) (p : Parameters k) : (charts k p).IsSmooth := by
  cases k with
  | branchConfluenceElliptic | branchConfluenceHyperbolic =>
    intro i
    simp only [charts, branchConfluence]
    fun_prop
  | doubleConfluenceElliptic | doubleConfluenceHyperbolic | doubleHeightCusp =>
    simp only [charts]
    apply smooth_doubleGraph
    fun_prop [cubicHeight]
  | tripleConfluence =>
    apply smooth_ofPlanar
    intro i
    fin_cases i <;> simp only [ExceptionalTriple.confluence] <;> fun_prop
  | tripleAtDoubleExtremum =>
    apply smooth_ofPlanar
    intro i
    fin_cases i <;> simp only [ExceptionalTriple.atTangency] <;> fun_prop
  | horizontalBranch =>
    intro i
    exact ProjectionBranch.HeightGraph.smooth_lift ProjectionBranch.MM7.smooth_height
  | branchThroughSheet =>
    intro i
    change Fin 2 at i
    fin_cases i
    · exact ProjectionBranch.HeightGraph.smooth_lift (by
        fun_prop [ExceptionalBranchMovies.MM8Movie.branchHeight])
    · exact ExceptionalBranchMovies.MM8Movie.smooth_extraSheet
  | quadruple => exact smooth_ofPlanar (ExceptionalQuadruple.smooth_sheet p.val)
  | heightBirthDeath =>
    simp only [charts]
    apply smooth_heightGraph
    fun_prop [cubicHeight]
  | branchAtHeightExtremum | branchAtHeightSaddle =>
    intro i
    simp only [charts, branchAtMorse]
    fun_prop
  | sheetAtHeightExtremum | sheetAtHeightSaddle =>
    intro i
    change Fin 2 at i
    by_cases hi : i = 0 <;> simp only [charts, sheetAtMorse, hi, ite_true, ite_false] <;> fun_prop
  | distantExchange => exact smooth_distant p.1 p.2

end ExoticS4.Movie.ExceptionalModel
