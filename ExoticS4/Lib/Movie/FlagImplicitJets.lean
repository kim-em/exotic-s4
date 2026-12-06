/-
Dependence of implicit branch coordinates on the highest equation jet
(F l.599–601; S8 §§3, 5.1).
-/
module

public import ExoticS4.Lib.Movie.ProjectionDividedDifference
public import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
public import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
public import TauCeti.Analysis.Calculus.FDeriv.Prod
public import TauCeti.Analysis.Calculus.Jet.Equivalence
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# The highest jet of an implicit graph

When the lower jets of two regular implicit equations agree, the difference
of their highest graph jets is obtained by applying the inverse transverse
linear derivative to the highest equation-jet difference. This is the
implicit differentiation used for the fifth projection jet in S8.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Function Filter TauCeti
open scoped ContDiff Topology

variable {B W : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Response of the highest graph jet, with the lower jets held fixed.
The free coordinate is unchanged by both graphs. The highest equation-jet
difference is evaluated along the first derivative of the graph. -/
theorem iteratedFDeriv_implicitGraph_sub {n : ℕ} (hn : 0 < n)
    {G₀ G₁ : B × ℝ → W} {q₀ q₁ : ℝ → B}
    (hG₀ : ContDiffAt ℝ ∞ G₀ (q₀ 0, 0)) (hG₁ : ContDiffAt ℝ ∞ G₁ (q₀ 0, 0))
    (hq₀ : ContDiffAt ℝ ∞ q₀ 0) (hq₁ : ContDiffAt ℝ ∞ q₁ 0)
    (hzero₀ : (fun u => G₀ (q₀ u, u)) =ᶠ[𝓝 0] 0)
    (hzero₁ : (fun u => G₁ (q₁ u, u)) =ᶠ[𝓝 0] 0)
    (hout : SameJetAt ℝ (n - 1) (q₀ 0, 0) G₁ G₀)
    (hin : SameJetAt ℝ (n - 1) 0 q₁ q₀) :
    (fderiv ℝ (fun b => G₀ (b, 0)) (q₀ 0)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ n q₁ 0 - iteratedFDeriv ℝ n q₀ 0) =
      - ContinuousMultilinearMap.compContinuousLinearMap
        (iteratedFDeriv ℝ n G₁ (q₀ 0, 0) - iteratedFDeriv ℝ n G₀ (q₀ 0, 0))
        (fun _ => fderiv ℝ (fun u => (q₁ u, u)) 0) := by
  let g₀ : ℝ → B × ℝ := fun u => (q₀ u, u)
  let g₁ : ℝ → B × ℝ := fun u => (q₁ u, u)
  have hg₀ : ContDiffAt ℝ ∞ g₀ 0 := hq₀.prodMk contDiffAt_id
  have hg₁ : ContDiffAt ℝ ∞ g₁ 0 := hq₁.prodMk contDiffAt_id
  have he : g₁ 0 = (q₀ 0, 0) := Prod.ext hin.apply_eq rfl
  let P₀ := ftaylorSeries ℝ g₀ 0
  let P₁ := ftaylorSeries ℝ g₁ 0
  let Q₀ := ftaylorSeries ℝ G₀ (q₀ 0, 0)
  let Q₁ := ftaylorSeries ℝ G₁ (q₀ 0, 0)
  have ht₀ : Q₀.taylorComp P₀ n = 0 :=
    (iteratedFDeriv_comp (f := g₀) hG₀ hg₀ (i := n) (by simp)).symm.trans
      (by simpa only [iteratedFDeriv_zero, Pi.zero_apply, Function.comp_def, g₀] using
        (hzero₀.iteratedFDeriv ℝ n).eq_of_nhds)
  have ht₁ : Q₁.taylorComp P₁ n = 0 := by
    have ht := (iteratedFDeriv_comp (f := g₁) (he.symm ▸ hG₁) hg₁ (i := n) (by simp)).symm
    rw [he] at ht
    exact ht.trans
      (by simpa only [iteratedFDeriv_zero, Pi.zero_apply, Function.comp_def, g₁] using
        (hzero₁.iteratedFDeriv ℝ n).eq_of_nhds)
  have hprod (k : ℕ) :
      P₁ k - P₀ k = (ContinuousLinearMap.inl ℝ B ℝ).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k q₁ 0 - iteratedFDeriv ℝ k q₀ 0) := by
    have hp₀ : P₀ k = (iteratedFDeriv ℝ k q₀ 0).prod (iteratedFDeriv ℝ k id (0 : ℝ)) :=
      iteratedFDeriv_prodMk hq₀ (g := id) contDiffAt_id (i := k) (by simp)
    have hp₁ : P₁ k = (iteratedFDeriv ℝ k q₁ 0).prod (iteratedFDeriv ℝ k id (0 : ℝ)) :=
      iteratedFDeriv_prodMk hq₁ (g := id) contDiffAt_id (i := k) (by simp)
    rw [hp₀, hp₁]
    exact ContinuousMultilinearMap.ext fun v => by simp
  have hPlow : ∀ k, 1 ≤ k → k < n → P₁ k = P₀ k := fun k _ hk =>
    sub_eq_zero.mp ((hprod k).trans (ContinuousMultilinearMap.ext fun v => by
      simp [hin.iteratedFDeriv_eq (by omega : k ≤ n - 1)]))
  have hQlow : ∀ k, 1 ≤ k → k < n → Q₁ k = Q₀ k := fun k _ hk =>
    hout.iteratedFDeriv_eq (by omega)
  have hQ₀one : continuousMultilinearCurryFin1 ℝ (B × ℝ) W (Q₀ 1) =
      fderiv ℝ G₀ (q₀ 0, 0) :=
    continuousMultilinearCurryFin1_iteratedFDeriv_one G₀ (q₀ 0, 0)
  have hinEq := FormalMultilinearSeries.taylorComp_sub_taylorComp_of_eq_lt_right Q₀ hn hPlow
  have houtEq := FormalMultilinearSeries.taylorComp_sub_taylorComp_of_eq_lt_left P₁ hQlow
  have hD := fderiv_slice_left (hG₀.differentiableAt (by simp))
  have hRight :
      Q₀.taylorComp P₁ n - Q₀.taylorComp P₀ n =
        (fderiv ℝ (fun b => G₀ (b, 0)) (q₀ 0)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ n q₁ 0 - iteratedFDeriv ℝ n q₀ 0) := by
    rw [hinEq, hQ₀one, hprod n, hD]
    rfl
  calc
    _ = Q₀.taylorComp P₁ n - Q₀.taylorComp P₀ n := hRight.symm
    _ = -(Q₁.taylorComp P₁ n - Q₀.taylorComp P₁ n) := by simp [ht₀, ht₁]
    _ = _ := by
      rw [houtEq]
      simp only [P₁, Q₀, Q₁, ftaylorSeries_apply,
        continuousMultilinearCurryFin1_iteratedFDeriv_one, g₁]

/-- Equal equation jets give equal graph jets when the transverse differential
is injective and the graph basepoints agree. -/
theorem sameJetAt_implicitGraph {n : ℕ} {G₀ G₁ : B × ℝ → W} {q₀ q₁ : ℝ → B}
    (hG₀ : ContDiffAt ℝ ∞ G₀ (q₀ 0, 0)) (hG₁ : ContDiffAt ℝ ∞ G₁ (q₀ 0, 0))
    (hq₀ : ContDiffAt ℝ ∞ q₀ 0) (hq₁ : ContDiffAt ℝ ∞ q₁ 0)
    (hzero₀ : (fun u => G₀ (q₀ u, u)) =ᶠ[𝓝 0] 0)
    (hzero₁ : (fun u => G₁ (q₁ u, u)) =ᶠ[𝓝 0] 0)
    (he : q₁ 0 = q₀ 0)
    (hout : SameJetAt ℝ n (q₀ 0, 0) G₁ G₀)
    (hD : Injective (fderiv ℝ (fun b => G₀ (b, 0)) (q₀ 0))) :
    SameJetAt ℝ n 0 q₁ q₀ := by
  refine sameJetAt_iff.mpr fun m hm => Nat.strong_induction_on m ?_ hm
  intro k ih hk
  rcases k.eq_zero_or_pos with rfl | hpos
  · ext
    simp [he]
  have hLower : SameJetAt ℝ (k - 1) 0 q₁ q₀ :=
    sameJetAt_iff.mpr fun i hi => ih i (by omega) (by omega)
  have h := iteratedFDeriv_implicitGraph_sub hpos hG₀ hG₁ hq₀ hq₁ hzero₀ hzero₁
    (hout.of_le (by omega)) hLower
  refine ContinuousMultilinearMap.ext fun v => hD ?_
  have hv := congrArg (fun l : ℝ [×k]→L[ℝ] W => l v) h
  exact sub_eq_zero.mp (by simpa [hout.iteratedFDeriv_eq hk] using hv)

namespace ProjectionDividedDifference

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace W]

/-- Adding a fifth-order normal monomial to the actual normalized projection
changes the divided equation by a homogeneous quartic. The identity holds at
zero separation as well as on distinct pairs (S8 §§3, 5.1). -/
theorem dividedDifference_add_fifth {f : P × ℝ → W} (hf : ContDiff ℝ ∞ f)
    (v : W) (p : P) (m u : ℝ) :
    dividedDifference (fun z : P × ℝ => f z + z.2 ^ 5 • v) ((p, m), u) =
      dividedDifference f ((p, m), u) + (5 * m ^ 4 + 10 * m ^ 2 * u ^ 2 + u ^ 4) • v := by
  let g (z : P × ℝ) := f z + z.2 ^ 5 • v
  have hg : ContDiff ℝ ∞ g := hf.add ((contDiff_snd.pow 5).smul contDiff_const)
  let lhs (r : ℝ) := dividedDifference g ((p, m), r)
  let rhs (r : ℝ) := dividedDifference f ((p, m), r) +
    (5 * m ^ 4 + 10 * m ^ 2 * r ^ 2 + r ^ 4) • v
  have harg : Continuous (fun r : ℝ => ((p, m), r)) := continuous_const.prodMk continuous_id
  have hl : Continuous lhs := (smooth_dividedDifference hg).continuous.comp harg
  have hpoly : Continuous (fun r : ℝ => 5 * m ^ 4 + 10 * m ^ 2 * r ^ 2 + r ^ 4) := by
    fun_prop
  have hr : Continuous rhs := ((smooth_dividedDifference hf).continuous.comp harg).add
    (hpoly.smul continuous_const)
  have hEq : Set.EqOn lhs rhs ({0} : Set ℝ)ᶜ := fun r hr0 => by
    have hn : (2 : ℝ) * r ≠ 0 := mul_ne_zero (by norm_num) hr0
    apply smul_right_injective W hn
    have hdiff : centeredDifference g ((p, m), r) =
        centeredDifference f ((p, m), r) + ((m + r) ^ 5 - (m - r) ^ 5) • v := by
      simp only [centeredDifference, g, sub_smul]
      abel
    have hpolyEq : (m + r) ^ 5 - (m - r) ^ 5 =
        (2 * r) * (5 * m ^ 4 + 10 * m ^ 2 * r ^ 2 + r ^ 4) := by ring
    calc
      (2 * r) • lhs r = centeredDifference g ((p, m), r) := (centeredDifference_eq hg p m r).symm
      _ = (2 * r) • rhs r := by
        dsimp only [rhs]
        rw [hdiff, centeredDifference_eq hf p m r, hpolyEq, smul_add, smul_smul]
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hl hr hEq) u

end ProjectionDividedDifference

end ExoticS4.Movie
