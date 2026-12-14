import ExoticS4.Lib.HomotopySphere.AugmentedSingular.EulerOpenCover
import ExoticS4.Lib.Movie.PuncturedSurface
import TauCeti.Geometry.Manifold.Instances.ClosedBall.Basic
import TauCeti.Geometry.Manifold.RegularValue.NormSq

/-! # Genus and the standard compact surfaces with one, two or three boundary circles -/

noncomputable section

open Set TauCeti
open scoped Manifold ContDiff BigOperators

namespace ExoticS4.External.DiffTop

open OAI.AlgebraicTopology.AugmentedSingular (HasEulerCharacteristic)

private def circleFactor (extraHole : Bool) (i : Fin 3) (z : ℂ) : ℝ :=
  ![4 - ‖z‖ ^ 2, ‖z‖ ^ 2 - 1 / 16,
    if extraHole then ‖z - 1‖ ^ 2 - 1 / 16 else 1] i

private theorem circleFactor_smooth (extraHole : Bool) (i : Fin 3) :
    ContDiff ℝ ∞ (circleFactor extraHole i) := by
  have h (c : ℂ) : ContDiff ℝ ∞ (fun z : ℂ ↦ ‖z - c‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  fin_cases i <;> cases extraHole <;>
    first
    | exact contDiff_const.sub (by simpa using h 0)
    | exact (by simpa using h 0 : ContDiff ℝ ∞ (fun z : ℂ ↦ ‖z‖ ^ 2)).sub contDiff_const
    | exact (h 1).sub contDiff_const
    | exact contDiff_const

private theorem large_iff {r : ℝ} (hr : 0 ≤ r) : 4 ≤ r ^ 2 ↔ 2 ≤ r := by
  convert (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) hr) using 1; norm_num

private theorem small_iff {r : ℝ} (hr : 0 ≤ r) : r ^ 2 ≤ 1 / 16 ↔ r ≤ 1 / 4 := by
  convert (sq_le_sq₀ hr (by norm_num : (0 : ℝ) ≤ 1 / 4)) using 1; norm_num

private theorem circleFactor_other_pos (extraHole : Bool) {i j : Fin 3} (hij : i ≠ j)
    (z : ℂ) (hi : circleFactor extraHole i z ≤ 0) : 0 < circleFactor extraHole j z := by
  have h₀ : 1 ≤ ‖z‖ + ‖z - 1‖ := by
    simpa [dist_eq_norm, dist_comm (0 : ℂ) z, dist_comm (1 : ℂ) z] using
      dist_triangle (0 : ℂ) z 1
  have h₁ : ‖z‖ ≤ ‖z - 1‖ + 1 := by
    simpa only [sub_add_cancel, norm_one] using norm_add_le (z - 1) (1 : ℂ)
  have h₂ : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z (1 : ℂ)
  fin_cases i <;> fin_cases j <;> cases extraHole <;>
    norm_num [circleFactor] at * <;>
    by_contra! hn <;>
    simp only [large_iff (norm_nonneg _), small_iff (norm_nonneg _)] at hi hn <;>
    linarith

private theorem circleFactor_regular (extraHole : Bool) (i : Fin 3) (z : ℂ)
    (hz : circleFactor extraHole i z = 0) :
    IsRegularPoint 𝓘(ℝ, ℂ) 𝓘(ℝ) (circleFactor extraHole i) z := by
  have regular (c : ℂ) (r : ℝ) (hr : r ≠ 0) (h : ‖z - c‖ ^ 2 = r) :
      IsRegularPoint 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun u : ℂ ↦ ‖u - c‖ ^ 2 - r) z := by
    have hreg := (isRegularValue_norm_sub_sq c hr).isRegularPoint h
    rw [isRegularPoint_iff_surjective_fderiv] at hreg ⊢
    rwa [fderiv_sub_const]
  have h₀ : IsRegularPoint 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun u : ℂ ↦ 4 - ‖u‖ ^ 2) z ∨
      4 - ‖z‖ ^ 2 ≠ 0 := by
    by_cases hz₀ : 4 - ‖z‖ ^ 2 = 0
    · left
      have h := isRegularPoint_iff_mvfderiv_ne_zero.mp
        (regular 0 4 (by norm_num) (by simpa using (sub_eq_zero.mp hz₀).symm))
      apply isRegularPoint_iff_mvfderiv_ne_zero.mpr
      have he : (fun u : ℂ ↦ 4 - ‖u‖ ^ 2) = -(fun u : ℂ ↦ ‖u - 0‖ ^ 2 - 4) := by
        ext u
        simp [neg_sub]
      rw [he, mvfderiv_neg]
      exact neg_ne_zero.mpr h
    · exact Or.inr hz₀
  fin_cases i
  · exact h₀.resolve_right (by simpa [circleFactor] using hz)
  · change IsRegularPoint 𝓘(ℝ, ℂ) 𝓘(ℝ) (fun u : ℂ ↦ ‖u‖ ^ 2 - 1 / 16) z
    simpa only [sub_zero] using regular 0 (1 / 16) (by norm_num)
      (by simpa only [sub_zero] using sub_eq_zero.mp hz)
  · cases extraHole
    · norm_num [circleFactor] at hz
    · exact regular 1 (1 / 16) (by norm_num) (sub_eq_zero.mp hz)

private def boundaryPolynomial (extraHole : Bool) (z : ℂ) : ℝ :=
  -(∏ i, circleFactor extraHole i z)

private theorem boundaryPolynomial_smooth (extraHole : Bool) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (boundaryPolynomial extraHole) :=
  (ContMDiff.prod fun i _ ↦ (circleFactor_smooth extraHole i).contMDiff).neg

private theorem boundaryPolynomial_regular (extraHole : Bool) :
    IsRegularValue 𝓘(ℝ, ℂ) 𝓘(ℝ) (boundaryPolynomial extraHole) 0 := by
  rw [isRegularValue_iff]
  intro z hz
  have hprod : ∏ i, circleFactor extraHole i z = 0 := neg_eq_zero.mp hz
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  let g (u : ℂ) := -(∏ j ∈ Finset.univ.erase i, circleFactor extraHole j u)
  have hfun : boundaryPolynomial extraHole = circleFactor extraHole i * g := by
    funext u
    rw [boundaryPolynomial,
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ circleFactor extraHole j u) (Finset.mem_univ i)]
    simp [g]
  have hgs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ g :=
    (ContMDiff.prod fun j _ ↦ (circleFactor_smooth extraHole j).contMDiff).neg
  have hgn : g z ≠ 0 := neg_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun j hj ↦
      (circleFactor_other_pos extraHole (Finset.mem_erase.mp hj).1.symm z hi.le).ne')
  rw [hfun]
  exact Movie.regularPoint_mul_of_zero ((circleFactor_smooth extraHole i).contMDiff z)
    (hgs z) hi hgn (circleFactor_regular extraHole i z hi)

/-- A disk of radius two with the open disk of radius one quarter about zero removed.
With a second hole, also remove the open disk of radius one quarter about one. -/
def roundSurface (extraHole : Bool) : Set ℂ := {z | boundaryPolynomial extraHole z ≤ 0}

/-- The standard compact annulus. -/
abbrev standardAnnulus := ↥(roundSurface false)

/-- The standard compact pair of pants. -/
abbrev standardCompactPants := ↥(roundSurface true)

theorem mem_roundSurface (extraHole : Bool) (z : ℂ) :
    z ∈ roundSurface extraHole ↔
      1 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧ (extraHole = true → 1 / 4 ≤ ‖z - 1‖) := by
  change -(∏ i, circleFactor extraHole i z) ≤ 0 ↔ _
  rw [neg_nonpos, Movie.prod_nonneg_iff_of_disjoint _
    (fun i j hij hi ↦ circleFactor_other_pos extraHole hij z hi)]
  have h₀ {r : ℝ} (hr : 0 ≤ r) : 1 / 16 ≤ r ^ 2 ↔ 1 / 4 ≤ r := by
    convert (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1 / 4) hr) using 1; norm_num
  have h₁ : ‖z‖ ^ 2 ≤ 4 ↔ ‖z‖ ≤ 2 := by
    convert (sq_le_sq₀ (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 2)) using 1; norm_num
  have h₀' {r : ℝ} (hr : 0 ≤ r) : (16 : ℝ)⁻¹ ≤ r ^ 2 ↔ (4 : ℝ)⁻¹ ≤ r := by
    simpa only [one_div] using h₀ hr
  cases extraHole <;>
    simp [Fin.forall_fin_succ, circleFactor, sub_nonneg, h₀' (norm_nonneg _), h₁] <;>
    tauto

noncomputable instance (extraHole : Bool) :
    ChartedSpace (EuclideanHalfSpace 2) (roundSurface extraHole) :=
  scalarRegularSublevelChartedSpace ((boundaryPolynomial_smooth extraHole).of_le (by simp))
    (boundaryPolynomial_regular extraHole) (by simp)

instance (extraHole : Bool) : IsManifold (𝓡∂ 2) ∞ (roundSurface extraHole) :=
  isManifold_scalarRegularSublevel (boundaryPolynomial_regular extraHole) (by simp) (by simp)
    (boundaryPolynomial_smooth extraHole)

/-- The genus constraint and the disk, annulus and pants cases of compact orientable surface
classification. The Euler characteristic uses rational singular homology. Hirsch,
*Differential Topology*, Ch. 9 §3, Theorems 3.7 and 3.11, pp. 205 and 207. Used in X 1489–1496. -/
theorem compactConnectedOrientableSurface_genus
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (k : ℕ) (hk : 0 < k)
    (hb : Nat.card (ConnectedComponents ((𝓡∂ 2).boundary M)) = k)
    (χ : ℤ) (hχ : HasEulerCharacteristic ℚ M χ) :
    ∃ p : ℕ, 2 * (p : ℤ) = 2 - χ - k ∧
      (p = 0 → k = 1 → Nonempty (M ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ↥(Metric.closedBall (0 : ℂ) 1))) ∧
      (p = 0 → k = 2 → Nonempty (M ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ standardAnnulus)) ∧
      (p = 0 → k = 3 → Nonempty (M ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ standardCompactPants)) := by
  sorry

end ExoticS4.External.DiffTop
