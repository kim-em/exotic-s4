module

public import ExoticS4.Lib.Movie.ExceptionalQuadrupleFamily
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# A second-order obstruction to exact affine MM10 normal forms

F l.599–601 and Bar-Natan Fig. 12. A quadratic shear of the outer time by
movie height preserves the planar equation of each strand up to substitution.
The four triple-height curves of this curved arrangement cannot all be
straightened by one smooth change preserving the time–height flag.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple

open Filter Function
open scoped ContDiff Topology

/-- The reference quadruple sheets with a quadratic height correction in
the fourth sheet's equation. -/
def curvedSheet (s : ℝ) (i : Fin 4) (q : Plane) : Ambient :=
  sheet 2 (s + q.2 ^ 2) i q

/-- Each lifted curved sheet is jointly smooth in time and its source. -/
theorem smooth_curvedSheet (i : Fin 4) :
    ContDiff ℝ ∞ (fun z : ℝ × Plane => curvedSheet z.1 i z.2) := by
  let S (z : ℝ × Plane) := (z.1 + z.2.2 ^ 2, z.2)
  have hS : ContDiff ℝ ∞ S := by
    dsimp only [S]
    fun_prop
  exact (smooth_sheet 2 i).comp hS

/-- The curved and affine sheets have identical spacetime first jets at the
quadruple point, so all first-order flag tests give the same result. -/
theorem fderiv_curvedSheet (i : Fin 4) :
    fderiv ℝ (fun z : ℝ × Plane => curvedSheet z.1 i z.2) 0 =
      fderiv ℝ (fun z : ℝ × Plane => sheet 2 z.1 i z.2) 0 := by
  let S (z : ℝ × Plane) := (z.1 + z.2.2 ^ 2, z.2)
  let L : (ℝ × Plane) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Plane)
  have hSq : HasFDerivAt (fun z : ℝ × Plane => z.2.2 ^ 2)
      (0 : (ℝ × Plane) →L[ℝ] ℝ) 0 := by
    have h := (L.hasFDerivAt (x := 0)).pow 2
    change HasFDerivAt (fun z : ℝ × Plane => L z ^ 2) _ _
    simpa only [map_zero, Nat.reduceSub, pow_one, nsmul_zero, zero_smul] using h
  have hS : HasFDerivAt S (ContinuousLinearMap.id ℝ (ℝ × Plane)) 0 := by
    have h := ((ContinuousLinearMap.fst ℝ ℝ Plane).hasFDerivAt.add hSq).prodMk
      (ContinuousLinearMap.snd ℝ ℝ Plane).hasFDerivAt
    have hL : ((ContinuousLinearMap.fst ℝ ℝ Plane + 0).prod
        (ContinuousLinearMap.snd ℝ ℝ Plane)) = ContinuousLinearMap.id ℝ (ℝ × Plane) := by
      ext <;> simp
    rw [hL] at h
    exact h
  have h := (smooth_sheet 2 i).differentiable (by simp)
  have hcomp := (h (S 0)).hasFDerivAt.comp 0 hS
  have hS₀ : S 0 = 0 := by simp [S]
  rw [hS₀, ContinuousLinearMap.comp_id] at hcomp
  exact hcomp.fderiv

/-- Parametrize a triple-height curve by its affine model's outer time. -/
def curvedPath (a u : ℝ) : ℝ × ℝ :=
  (u - (a * u) ^ 2, a * u)

private theorem referenceTriple_mul (u : ℝ) (i : Fin 4) :
    tripleHeight 2 u i = tripleHeight 2 1 i * u := by
  fin_cases i <;> simp [tripleHeight, div_eq_mul_inv, mul_comm]

/-- The point on the affine triple at auxiliary time `u` belongs to the
curved triple at the time and height specified by `curvedPath`. -/
theorem curved_triple_iff (s t : ℝ) (p : Plane) (i : Fin 4) :
    (∀ j, j ≠ i → ∃ v, (curvedSheet s j (v, t)).1.1 = p) ↔
      ∃ u, (s, t) = curvedPath (tripleHeight 2 1 i) u ∧ p = triplePoint 2 u i := by
  simp only [curvedSheet, mem_projected_sheet_iff]
  rw [triple_iff 2 (s + t ^ 2) t p (by norm_num) i]
  constructor
  · rintro ⟨ht, hp⟩
    refine ⟨s + t ^ 2, Prod.ext ?_ (ht.trans (referenceTriple_mul _ i)), hp⟩
    change s = s + t ^ 2 - (tripleHeight 2 1 i * (s + t ^ 2)) ^ 2
    rw [← referenceTriple_mul, ← ht]
    ring
  · rintro ⟨u, hu, rfl⟩
    have ht : t = tripleHeight 2 1 i * u := congrArg Prod.snd hu
    have hs : s = u - (tripleHeight 2 1 i * u) ^ 2 := congrArg Prod.fst hu
    have he : s + t ^ 2 = u := by rw [hs, ht]; ring
    exact ⟨he ▸ ht.trans (referenceTriple_mul u i).symm, by rw [he]⟩

private theorem curvedTime_hasDeriv (a u : ℝ) :
    HasDerivAt (fun v => (curvedPath a v).1) (1 - 2 * a ^ 2 * u) u := by
  change HasDerivAt (fun v => v - (a * v) ^ 2) _ _
  convert (hasDerivAt_id u).sub (((hasDerivAt_id u).const_mul a).pow 2) using 1
  · rfl
  · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring

private theorem curvedPath_hasDeriv (a u : ℝ) :
    HasDerivAt (curvedPath a) (1 - 2 * a ^ 2 * u, a) u := by
  have h := (curvedTime_hasDeriv a u).prodMk ((hasDerivAt_id u).const_mul a)
  rw [mul_one] at h
  exact h

private theorem curvedPath_iteratedDeriv (a : ℝ) :
    iteratedDeriv 2 (curvedPath a) 0 = (-2 * a ^ 2, 0) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one,
    show deriv (curvedPath a) = fun u => (1 - 2 * a ^ 2 * u, a) from
      funext fun u => (curvedPath_hasDeriv a u).deriv]
  convert ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * a ^ 2)).const_sub 1).prodMk
    (hasDerivAt_const (0 : ℝ) a)).deriv using 1
  · rfl
  · exact Prod.ext (by ring) rfl

private theorem quadratic_eval (B : Plane [×2]→L[ℝ] ℝ) (a : ℝ) :
    B (fun _ => (1, a)) =
      B ![(1, 0), (1, 0)] +
        a * (B ![(0, 1), (1, 0)] + B ![(1, 0), (0, 1)]) +
        a ^ 2 * B ![(0, 1), (0, 1)] := by
  let C := (continuousMultilinearCurryFin1 ℝ Plane ℝ).toContinuousLinearEquiv
  let L : Plane →L[ℝ] (Plane →L[ℝ] ℝ) := C.toContinuousLinearMap.comp B.curryLeft
  have hB (x y : Plane) : L x y = B ![x, y] := by
    change B (Fin.cons x (Fin.snoc 0 y)) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  have hv : (fun _ : Fin 2 => ((1 : ℝ), a)) = ![(1, a), (1, a)] :=
    funext fun i => by fin_cases i <;> rfl
  rw [hv, ← hB, ← hB, ← hB, ← hB, ← hB]
  have hv' : ((1 : ℝ), a) = (1, 0) + a • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv']
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  ring

private theorem curvedTime_iteratedDeriv (a : ℝ) :
    iteratedDeriv 2 (fun u => (curvedPath a u).1) 0 = -2 * a ^ 2 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ', iteratedDeriv_one,
    show deriv (fun u => (curvedPath a u).1) = fun u => 1 - 2 * a ^ 2 * u from
      funext fun u => (curvedTime_hasDeriv a u).deriv]
  change deriv (1 - (fun u : ℝ => (2 * a ^ 2) * u) ·) 0 = _
  rw [deriv_const_sub, deriv_const_mul_id]
  ring

private theorem curvedPath_zero (a : ℝ) : curvedPath a 0 = 0 := by
  simp [curvedPath]

private theorem curvedPath_smooth (a : ℝ) : ContDiff ℝ 2 (curvedPath a) := by
  unfold curvedPath
  fun_prop

private theorem curved_jet_equations {T : Plane → ℝ} {σ : ℝ → ℝ}
    (hT : ContDiffAt ℝ 2 T 0) (hσ : ContDiffAt ℝ 2 σ 0) {a b : ℝ}
    (h : (T ∘ curvedPath a) =ᶠ[𝓝 0] fun u => b * σ (curvedPath a u).1) :
    fderiv ℝ T 0 (1, a) = b * deriv σ 0 ∧
      iteratedFDeriv ℝ 2 T 0 (fun _ => (1, a)) =
        b * iteratedDeriv 2 σ 0 - 2 * a ^ 3 * fderiv ℝ T 0 (0, 1) := by
  let c (u : ℝ) := (curvedPath a u).1
  have hc₀ : c 0 = 0 := by simp [c, curvedPath]
  have hc₁ : HasDerivAt c 1 0 := by
    simpa only [mul_zero, sub_zero] using (curvedTime_hasDeriv a 0)
  have hp₁ : HasDerivAt (curvedPath a) (1, a) 0 := by
    simpa only [mul_zero, sub_zero] using (curvedPath_hasDeriv a 0)
  have hdT := (hT.differentiableAt (by norm_num)).hasFDerivAt
  have hdσ := (hσ.differentiableAt (by norm_num)).hasDerivAt
  have hT₁ := hdT.comp_hasDerivAt_of_eq 0 hp₁ (curvedPath_zero a).symm
  have hσ₁ : HasDerivAt (σ ∘ c) (deriv σ 0) 0 := by
    rw [← hc₀] at hdσ
    simpa only [one_smul, hc₀] using hdσ.scomp 0 hc₁
  have hfirst := (hT₁.congr_of_eventuallyEq h.symm).unique (hσ₁.const_mul b)
  refine ⟨hfirst, ?_⟩
  have hcurve := curvedPath_smooth a
  have hc : ContDiffAt ℝ 2 c 0 := hcurve.contDiffAt.fst
  have hT' : ContDiffAt ℝ 2 T (curvedPath a 0) := by rwa [curvedPath_zero]
  have hσ' : ContDiffAt ℝ 2 σ (c 0) := by rwa [hc₀]
  have hleft := iteratedDeriv_vcomp_two hT' hcurve.contDiffAt
  have hright := iteratedDeriv_comp_two hσ' hc
  rw [curvedPath_zero, hp₁.deriv, curvedPath_iteratedDeriv] at hleft
  rw [hc₀, hc₁.deriv, show iteratedDeriv 2 c 0 = -2 * a ^ 2 from
    curvedTime_iteratedDeriv a] at hright
  have hsecond := h.iteratedDeriv_eq 2
  change iteratedDeriv 2 (T ∘ curvedPath a) 0 =
    iteratedDeriv 2 (b * (σ ∘ c) ·) 0 at hsecond
  rw [iteratedDeriv_const_mul_field, hleft, hright] at hsecond
  have hscale : ((-2 * a ^ 2 : ℝ), (0 : ℝ)) = (-2 * a ^ 2) • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp
  rw [hscale, map_smul, smul_eq_mul, one_pow, mul_one, mul_add,
    ← mul_assoc b (deriv σ 0), ← hfirst] at hsecond
  have hsplit : ((1 : ℝ), a) = (1, 0) + a • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul] at hsecond
  rw [hsplit]
  linear_combination hsecond

/-- No smooth change of the time–height flag with nonzero time and height
derivatives sends all four curved triple tracks to lines. The four target
slopes are arbitrary, so this also excludes permutations of the labels
and every affine quadruple arrangement in the two-parameter chamber. -/
theorem curved_triples_not_straightenable {T : Plane → ℝ} {σ : ℝ → ℝ}
    (hT : ContDiffAt ℝ 2 T 0) (hσ : ContDiffAt ℝ 2 σ 0)
    (hvert : fderiv ℝ T 0 (0, 1) ≠ 0) (htime : deriv σ 0 ≠ 0)
    (b : Fin 4 → ℝ) :
    ¬ ∀ i : Fin 4, (T ∘ curvedPath (tripleHeight 2 1 i)) =ᶠ[𝓝 0]
      fun u => b i * σ (curvedPath (tripleHeight 2 1 i) u).1 := by
  intro h
  let D := fderiv ℝ T 0
  let B := iteratedFDeriv ℝ 2 T 0
  let k := deriv σ 0
  let l := iteratedDeriv 2 σ 0
  let d := D (0, 1)
  let q₀ := B ![(1, 0), (1, 0)]
  let q₁ := B ![(0, 1), (1, 0)] + B ![(1, 0), (0, 1)]
  let q₂ := B ![(0, 1), (0, 1)]
  have hp (i : Fin 4) :
      let a := tripleHeight 2 1 i
      (q₀ + a * q₁ + a ^ 2 * q₂ + 2 * a ^ 3 * d) * k = (D (1, 0) + a * d) * l := by
    let a := tripleHeight 2 1 i
    obtain ⟨hfirst, hsecond⟩ := curved_jet_equations hT hσ (h i)
    change D (1, a) = b i * k at hfirst
    change B (fun _ => (1, a)) = b i * l - 2 * a ^ 3 * d at hsecond
    have hsplit : ((1 : ℝ), a) = (1, 0) + a • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul] at hfirst
    rw [quadratic_eval] at hsecond
    change q₀ + a * q₁ + a ^ 2 * q₂ = b i * l - 2 * a ^ 3 * d at hsecond
    change (q₀ + a * q₁ + a ^ 2 * q₂ + 2 * a ^ 3 * d) * k = _
    linear_combination k * hsecond - l * hfirst
  have h₀ := hp 0
  have h₁ := hp 1
  have h₂ := hp 2
  have h₃ := hp 3
  norm_num [tripleHeight] at h₀ h₁ h₂ h₃
  have hdk : d * k = 0 := by
    linear_combination -12 * h₀ + (27 / 2 : ℝ) * h₁ + (3 / 2 : ℝ) * h₂ - 3 * h₃
  exact (mul_ne_zero hvert htime) hdk

end ExoticS4.Movie.ExceptionalQuadruple
