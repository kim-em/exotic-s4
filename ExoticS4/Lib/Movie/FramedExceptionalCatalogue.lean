module

public import ExoticS4.Lib.Movie.FramedExceptional

/-!
# Framed charts for the exceptional representative families

F l.596–601 and Bar–Natan Figures 11–13. The constructions use the original
geometric representatives of `ExceptionalModel.charts`, including the real
quadruple slope and the two distinct sites of a distant exchange.
-/

public noncomputable section

namespace ExoticS4.Movie.ExceptionalModel

open ExceptionalQuadruple (Plane)
open scoped ContDiff

private inductive Axes
  | xHeight | yHeight | heightDepth | plane | yDepth

private def Axes.read : Axes → FlagAmbientSpace → Plane × Plane
  | .xHeight, ((x, y, t), w) => ((x, t), (y, w))
  | .yHeight, ((x, y, t), w) => ((y, t), (x, w))
  | .heightDepth, ((x, y, t), w) => ((t, w), (x, y))
  | .plane, ((x, y, t), w) => ((x, y), (t, w))
  | .yDepth, ((x, y, t), w) => ((y, w), (x, t))

private def Axes.write : Axes → (Plane × Plane) → FlagAmbientSpace
  | .xHeight, ((x, t), (y, w)) => ((x, y, t), w)
  | .yHeight, ((y, t), (x, w)) => ((x, y, t), w)
  | .heightDepth, ((t, w), (x, y)) => ((x, y, t), w)
  | .plane, ((x, y), (t, w)) => ((x, y, t), w)
  | .yDepth, ((y, w), (x, t)) => ((x, y, t), w)

private def Axes.split (a : Axes) : FlagAmbientSpace ≃ₗ[ℝ] (Plane × Plane) where
  toFun := a.read
  invFun := a.write
  left_inv := by cases a <;> intro p <;> rfl
  right_inv := by cases a <;> intro p <;> rfl
  map_add' := by cases a <;> intro p q <;> rfl
  map_smul' := by cases a <;> intro c p <;> rfl

private def graph (a : Axes) (source : Plane ≃ Plane)
    (base velocity : Plane → Plane) (hb : ContDiff ℝ ∞ base) (hv : ContDiff ℝ ∞ velocity)
    {sheet : ℝ → Plane → FlagAmbientSpace}
    (h : ∀ s p, a.write (source p, base (source p) + s • velocity (source p)) = sheet s p) :
    FramedSheet sheet :=
  (funext fun s => funext (h s)) ▸
    FramedSheet.ofGraph a.split.toContinuousLinearEquiv source base velocity hb hv

private def straightGraph (axes : Axes)
    (base velocity : Plane → Plane) (hb : ContDiff ℝ ∞ base) (hv : ContDiff ℝ ∞ velocity)
    {sheet : ℝ → Plane → FlagAmbientSpace}
    (h : ∀ s p, axes.write (p, base p + s • velocity p) = sheet s p) :
    FramedSheet sheet :=
  graph axes (Equiv.refl _) base velocity hb hv h

private def framedDouble (base velocity : Plane → ℝ)
    (hb : ContDiff ℝ ∞ base) (hv : ContDiff ℝ ∞ velocity)
    (i : Fin 2) :
    FramedSheet (fun s =>
      (doubleGraph (fun s t u => base (t, u) + s * velocity (t, u))).sheet s i) := by
  by_cases hi : i = 0
  · exact graph .xHeight (Equiv.prodComm _ _) (fun _ => 0) (fun _ => 0)
      contDiff_const contDiff_const (by simp [Axes.write, doubleGraph, hi])
  · exact graph .xHeight (Equiv.prodComm _ _) (fun p => (base (p.2, p.1), 1))
      (fun p => (velocity (p.2, p.1), 0))
      ((hb.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_const)
      ((hv.comp (contDiff_snd.prodMk contDiff_fst)).prodMk contDiff_const)
      (by simp [Axes.write, doubleGraph, hi, Prod.smul_mk, smul_eq_mul])

private def framedHeight (base velocity : Plane → ℝ)
    (hb : ContDiff ℝ ∞ base) (hv : ContDiff ℝ ∞ velocity) (i : Fin 1) :
    FramedSheet (fun s => (heightGraph (fun s p => base p + s * velocity p)).sheet s i) :=
  straightGraph .plane (fun p => (base p, 0)) (fun p => (velocity p, 0))
    (hb.prodMk contDiff_const) (hv.prodMk contDiff_const)
    (by simp [Axes.write, heightGraph, Prod.smul_mk, smul_eq_mul])

private def framedBranchConfluence (c : ℝ) (i : Fin 1) :
    FramedSheet (fun s => (branchConfluence c).sheet s i) :=
  straightGraph .heightDepth (fun p => (p.2 ^ 2, p.2 * (p.2 ^ 2 + c * p.1 ^ 2)))
    (fun p => (0, -p.2)) (by fun_prop) (by fun_prop) (by
      intro s p
      simp only [Axes.write, branchConfluence, Prod.smul_mk, smul_eq_mul,
        mul_zero, add_zero]
      congr 3
      ring)

private def framedBranchAtMorse (c : ℝ) (i : Fin 1) :
    FramedSheet (fun s => (branchAtMorse c).sheet s i) :=
  straightGraph .yDepth (fun p => (p.1 * p.2, p.2 ^ 2 + c * p.1 ^ 2))
    (fun p => (0, p.1)) (by fun_prop) (by fun_prop) (by
      simp [Axes.write, branchAtMorse, Prod.smul_mk, smul_eq_mul])

private def framedSheetAtMorse (c : ℝ) (i : Fin 2) :
    FramedSheet (fun s => (sheetAtMorse c).sheet s i) := by
  by_cases hi : i = 0
  · exact straightGraph .plane (fun p => (p.1 ^ 2 + c * p.2 ^ 2, 0)) (fun _ => 0)
      (by fun_prop) contDiff_const (by simp [Axes.write, sheetAtMorse, hi])
  · exact graph .yHeight (Equiv.prodComm _ _) (fun _ => (0, 1)) (fun _ => (1, 0))
      contDiff_const contDiff_const
      (by simp [Axes.write, sheetAtMorse, hi, Prod.smul_mk, smul_eq_mul])

private def framedConfluence : (i : Fin 3) →
    FramedSheet (fun s => (Charts.ofPlanar ExceptionalTriple.confluence).sheet s i)
  | 0 => straightGraph .xHeight (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
      (by simp [Axes.write, Charts.ofPlanar, pack, ExceptionalTriple.confluence])
  | 1 => straightGraph .yHeight (fun _ => (0, 1)) (fun _ => 0) contDiff_const contDiff_const
      (by simp [Axes.write, Charts.ofPlanar, pack, ExceptionalTriple.confluence])
  | 2 => straightGraph .xHeight (fun p => (p.1 + p.2 ^ 2, 2)) (fun _ => (-1, 0))
      (by fun_prop) contDiff_const (by
        simp [Axes.write, Charts.ofPlanar, pack, ExceptionalTriple.confluence, Prod.smul_mk,
          smul_eq_mul, sub_eq_add_neg])

private def framedAtTangency : (i : Fin 3) →
    FramedSheet (fun s => (Charts.ofPlanar ExceptionalTriple.atTangency).sheet s i)
  | 0 => straightGraph .xHeight (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
      (by simp [Axes.write, Charts.ofPlanar, pack, ExceptionalTriple.atTangency])
  | 1 => straightGraph .xHeight (fun p => (p.1 ^ 2 + p.2, 1)) (fun _ => 0) (by fun_prop)
      contDiff_const (by simp [Axes.write, Charts.ofPlanar, pack, ExceptionalTriple.atTangency])
  | 2 => straightGraph .yHeight (fun _ => (0, 2)) (fun _ => (1, 0)) contDiff_const
      contDiff_const (by simp [Axes.write, Charts.ofPlanar, pack, ExceptionalTriple.atTangency,
        Prod.smul_mk, smul_eq_mul])

private def framedQuadruple (m : ℝ) : (i : Fin 4) →
    FramedSheet (fun s => (Charts.ofPlanar (ExceptionalQuadruple.sheet m)).sheet s i)
  | 0 => straightGraph .xHeight (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
      (by simp [Axes.write, Charts.ofPlanar, pack, ExceptionalQuadruple.sheet])
  | 1 => straightGraph .yHeight (fun _ => (0, 1)) (fun _ => 0) contDiff_const contDiff_const
      (by simp [Axes.write, Charts.ofPlanar, pack, ExceptionalQuadruple.sheet])
  | 2 => straightGraph .xHeight (fun p => (p.1 + p.2, 2)) (fun _ => 0)
      (by fun_prop) contDiff_const
      (by simp [Axes.write, Charts.ofPlanar, pack, ExceptionalQuadruple.sheet])
  | 3 => straightGraph .xHeight (fun p => (m * p.1 - p.2, 3)) (fun _ => (1, 0))
      (by fun_prop) contDiff_const (by
        simp [Axes.write, Charts.ofPlanar, pack, ExceptionalQuadruple.sheet, Prod.smul_mk,
          smul_eq_mul])

private def framedOrdinary (a : OrdinaryKind) (i : Fin (ordinary a).count) :
    FramedSheet (fun s => (ordinary a).sheet s i) := by
  cases a with
  | r1 =>
    exact straightGraph .heightDepth (fun p => ((p.1 - p.2 ^ 2) * p.2, p.2 ^ 2))
      (fun _ => 0) (by fun_prop) contDiff_const (by
        simp [Axes.write, ordinary, ProjectionBranch.HeightGraph.lift,
          ProjectionBranch.HeightGraph.projection, ExceptionalBranchMovies.MM8Movie.branchHeight])
  | r2 =>
    convert framedDouble (fun p => p.2 ^ 2 - p.1) (fun _ => 0) (by fun_prop) contDiff_const i
      using 1
    simp [ordinary, doubleGraph]
  | r3 => exact (framedQuadruple 2 (i.castLE (by decide))).stationary
  | birth =>
    convert framedHeight (fun p => p.1 ^ 2 + p.2 ^ 2) (fun _ => 0) (by fun_prop) contDiff_const i
      using 1
    simp [ordinary, heightGraph]
  | death =>
    convert framedHeight (fun p => -(p.1 ^ 2 + p.2 ^ 2)) (fun _ => 0) (by fun_prop) contDiff_const i
      using 1
    simp [ordinary, heightGraph]
  | saddle =>
    convert framedHeight (fun p => p.1 ^ 2 - p.2 ^ 2) (fun _ => 0) (by fun_prop) contDiff_const i
      using 1
    simp [ordinary, heightGraph]

private theorem ordinary_independent (a : OrdinaryKind) (s : ℝ)
    (i : Fin (ordinary a).count) (p : Plane) :
    (ordinary a).sheet s i p = (ordinary a).sheet 0 i p := by
  cases a <;> rfl

private theorem translate_eq_add (x t : ℝ) (z : FlagAmbientSpace) :
    translate x t z = z + ((x, 0, t), 0) := by
  rcases z with ⟨⟨x', y', t'⟩, w'⟩
  simp [translate, Prod.mk_add_mk]

private def framedDistant (a b : OrdinaryKind) (i : Fin (distant a b).count) :
    FramedSheet (fun s => (distant a b).sheet s i) := by
  simp only [distant]
  cases finSumFinEquiv.symm i with
  | inl j =>
    convert (framedOrdinary a j).translate ((-2, 0, 0), 0) ((0, 0, 1), 0) using 1
    funext s p
    change translate (-2) s ((ordinary a).sheet s j p) = _
    rw [ordinary_independent, translate_eq_add]
    simp [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]
  | inr j =>
    convert (framedOrdinary b j).translate ((2, 0, 0), 0) ((0, 0, -1), 0) using 1
    funext s p
    change translate 2 (-s) ((ordinary b).sheet s j p) = _
    rw [ordinary_independent, translate_eq_add]
    simp [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul]

/-- Every sheet in the model catalogue has explicit ordered normal coordinates
and admits the supported ambient realization `FramedSheet.exists_supportedMotion`
on any prescribed compact core whose active portion lies in the allowed open set. -/
def Charts.framed (k : ExceptionalKind) (p : Parameters k) (i : Fin (charts k p).count) :
    FramedSheet (fun s => (charts k p).sheet s i) := by
  cases k with
  | branchConfluenceElliptic => exact framedBranchConfluence 1 i
  | branchConfluenceHyperbolic => exact framedBranchConfluence (-1) i
  | doubleConfluenceElliptic =>
    exact framedDouble (fun p => p.2 ^ 2 + p.1 ^ 2) (fun _ => -1) (by fun_prop)
      contDiff_const i |>.cast (by simp [charts, doubleGraph, sub_eq_add_neg])
  | doubleConfluenceHyperbolic =>
    exact framedDouble (fun p => p.2 ^ 2 - p.1 ^ 2) (fun _ => -1) (by fun_prop)
      contDiff_const i |>.cast (by simp [charts, doubleGraph, sub_eq_add_neg])
  | tripleConfluence => exact framedConfluence i
  | tripleAtDoubleExtremum => exact framedAtTangency i
  | horizontalBranch =>
    exact straightGraph .heightDepth (fun p => ((p.1 - p.2 ^ 4) * p.2, p.2 ^ 2))
      (fun p => (p.2 ^ 3, 0)) (by fun_prop) (by fun_prop) (by
        intro s p
        simp only [Axes.write, charts, ProjectionBranch.HeightGraph.lift,
          ProjectionBranch.HeightGraph.projection, ProjectionBranch.MM7.height,
          Prod.smul_mk, smul_eq_mul, mul_zero, add_zero]
        congr 3
        ring)
  | branchThroughSheet =>
    change Fin 2 at i
    by_cases hi : i = 0
    · exact straightGraph .heightDepth (fun p => ((p.1 - p.2 ^ 2) * p.2, p.2 ^ 2))
        (fun _ => 0) (by fun_prop) contDiff_const (by
          simp [Axes.write, charts, hi, ProjectionBranch.HeightGraph.lift,
            ProjectionBranch.HeightGraph.projection, ExceptionalBranchMovies.MM8Movie.branchHeight])
    · exact graph .xHeight (Equiv.prodComm _ _) (fun p => (-p.2, 2)) (fun _ => (1, 0))
        (by fun_prop) contDiff_const (by
          simp [Axes.write, charts, hi, ExceptionalBranchMovies.MM8Movie.extraSheet,
            Prod.smul_mk, smul_eq_mul, sub_eq_add_neg, add_comm])
  | doubleHeightCusp =>
    exact framedDouble (fun p => p.1 - p.2 ^ 3) Prod.snd (by fun_prop) contDiff_snd i
      |>.cast (by
        funext s p
        simp [charts, doubleGraph, cubicHeight, sub_eq_add_neg, add_comm, add_left_comm])
  | quadruple => exact framedQuadruple p.val i
  | heightBirthDeath =>
    exact framedHeight (fun p => p.1 ^ 3 + p.2 ^ 2) (fun p => -p.1)
      (by fun_prop) (by fun_prop) i |>.cast (by
        funext s p
        simp [charts, heightGraph, cubicHeight, sub_eq_add_neg, add_comm, add_left_comm])
  | branchAtHeightExtremum => exact framedBranchAtMorse 1 i
  | branchAtHeightSaddle => exact framedBranchAtMorse (-1) i
  | sheetAtHeightExtremum => exact framedSheetAtMorse 1 i
  | sheetAtHeightSaddle => exact framedSheetAtMorse (-1) i
  | distantExchange => exact framedDistant p.1 p.2 i

end ExoticS4.Movie.ExceptionalModel
