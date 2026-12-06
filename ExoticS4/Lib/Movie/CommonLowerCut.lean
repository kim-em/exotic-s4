/-
Common transverse refinements of crossing graph cuts (F l.692–706).
-/
module

public import ExoticS4.Lib.Movie.OrderedCutCylinder
public import ExoticS4.Lib.Movie.ParametricCuts
public import TauCeti.Geometry.Manifold.Sard.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A common auxiliary cut for two crossing graphs

Work in the ambient joining collar. The pointwise minimum already misses
all closed balls missed by the two cuts. Smooth the minimum downwards and
translate slightly to a regular level on the continued sheet. The resulting
cut is strictly below both original graphs, giving two honest strip
coordinates even where the original graphs touch or cross.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.OrderedCutCylinder

open Set Metric TauCeti
open scoped Manifold ContDiff Topology

/-- A smooth lower approximation at nonzero scale (F l.692–700). -/
def lowerProfile (ε a b : ℝ) : ℝ :=
  (a + b - Real.sqrt ((a - b)^2 + ε^2)) / 2

theorem lowerProfile_zero (a b : ℝ) : lowerProfile 0 a b = min a b := by
  simpa [lowerProfile, Real.sqrt_sq_eq_abs, abs_sub_comm a b, div_eq_inv_mul] using
    (inf_eq_half_smul_add_sub_abs_sub' (𝕜 := ℝ) a b).symm

/-- Quantitative padding keeps the new graph inside the joining collar. -/
theorem lowerProfile_bounds {ε : ℝ} (he : 0 < ε) (a b : ℝ) :
    min a b - ε / 2 ≤ lowerProfile ε a b ∧ lowerProfile ε a b < min a b :=
  have hl : |a - b| < Real.sqrt ((a - b)^2 + ε^2) := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_lt_sqrt (sq_nonneg (a - b))
      (lt_add_of_pos_right ((a - b)^2) (sq_pos_of_pos he))
  have hu : Real.sqrt ((a - b)^2 + ε^2) ≤ |a - b| + ε :=
    (Real.sqrt_le_iff).2 ⟨add_nonneg (abs_nonneg _) he.le, by
      nlinarith [mul_nonneg (abs_nonneg (a - b)) he.le, sq_abs (a - b)]⟩
  have hm : min a b = (a + b - |a - b|) / 2 := by
    simpa [lowerProfile, Real.sqrt_sq_eq_abs] using (lowerProfile_zero a b).symm
  by rw [hm]; unfold lowerProfile; exact ⟨by linarith, by linarith⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

theorem contMDiff_lowerProfile {f g : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) {ε : ℝ} (he : 0 < ε) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x => lowerProfile ε (f x) (g x)) :=
  have h : ContMDiff I 𝓘(ℝ) ∞ (fun x => (f x - g x)^2 + ε^2) :=
    ((hf.sub hg).pow 2).add contMDiff_const
  have root : ContMDiff I 𝓘(ℝ) ∞ (fun x => √((f x - g x)^2 + ε^2)) :=
    fun x => (Real.contDiffAt_sqrt (ne_of_gt (add_pos_of_nonneg_of_pos
      (sq_nonneg (f x - g x)) (sq_pos_of_pos he)))).comp_contMDiffAt
        (f := fun y => (f y - g y)^2 + ε^2) (h x)
  by simpa only [lowerProfile, div_eq_mul_inv, Pi.mul_def, Pi.add_apply] using
       (((hf.add hg).sub root).mul (contMDiff_const (c := (2 : ℝ)⁻¹)))

/-- Both parameters can vary in a single open square without the new cut
hitting a point of the compact forbidden region (F l.698–701). -/
theorem exists_clear_square {Y : Type*} [TopologicalSpace Y] {f g : Y → ℝ}
    (hf : Continuous f) (hg : Continuous g) {K : Set (Y × ℝ)} (hK : IsCompact K)
    (h₁ : ∀ p ∈ K, p.2 ≠ f p.1) (h₂ : ∀ p ∈ K, p.2 ≠ g p.1) :
    ∃ r > 0, ∀ ε c : ℝ, |ε| < r → |c| < r →
      ∀ p ∈ K, p.2 ≠ lowerProfile ε (f p.1) (g p.1) + c :=
  let height (q : ℝ × (Y × ℝ)) := q.2.2 - lowerProfile q.1 (f q.2.1) (g q.2.1)
  have hh : Continuous height := by unfold height lowerProfile; fun_prop
  have hzero : AvoidsCutOn height K 0 0 := fun p hp => sub_ne_zero.mpr
    ((min_choice (f p.1) (g p.1)).elim
      (fun h e => h₁ p hp (e.trans ((lowerProfile_zero _ _).trans h)))
      (fun h e => h₂ p hp (e.trans ((lowerProfile_zero _ _).trans h))))
  let ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_avoidsCutOn height hh hK).mem_nhds
    (show (0, 0) ∈ {z : ℝ × ℝ | AvoidsCutOn height K z.1 z.2} from hzero))
  ⟨r, hr, fun ε c he hc p hp heq => hball (show (ε, c) ∈ ball (0, 0) r by
    simpa only [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero] using And.intro he hc)
    p hp (by simp only [height, heq, add_sub_cancel_left])⟩

/-- Two arbitrary smooth graphs in one padded joining collar admit a
third, transverse cut strictly below both. The graphs can coincide on a
region, cross repeatedly, or lie on different sides of a labelled ball.
Regularity is tested on the continued sheet in the original coordinates.
The resulting two positive widths supply `coordinates` (F l.692–706). -/
theorem exists_common_lower_cut [FiniteDimensional ℝ E] [I.Boundaryless]
    [IsManifold I ∞ M] [LindelofSpace M]
    {V J Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace J]
    {IY : ModelWithCorners ℝ V J} [TopologicalSpace Y] [ChartedSpace J Y]
    {f g : Y → ℝ} (hf : ContMDiff IY 𝓘(ℝ) ∞ f) (hg : ContMDiff IY 𝓘(ℝ) ∞ g)
    {y : M → Y} {t : M → ℝ} (hy : ContMDiff I IY ∞ y) (ht : ContMDiff I 𝓘(ℝ) ∞ t)
    {K : Set (Y × ℝ)} (hK : IsCompact K)
    (h₁ : ∀ p ∈ K, p.2 ≠ f p.1) (h₂ : ∀ p ∈ K, p.2 ≠ g p.1)
    {padding : ℝ} (hpad : 0 < padding) :
    ∃ (profile : Y → ℝ) (level : ℝ), ContMDiff IY 𝓘(ℝ) ∞ profile ∧
      IsRegularValue I 𝓘(ℝ) (fun x => t x - profile (y x)) level ∧
      (∀ p ∈ K, p.2 ≠ profile p.1 + level) ∧
      ∀ z, min (f z) (g z) - padding < profile z + level ∧
        profile z + level < min (f z) (g z) :=
  let ⟨r, hr, clear⟩ := exists_clear_square hf.continuous hg.continuous hK h₁ h₂
  let ε := min r padding / 2
  have he : 0 < ε := half_pos (lt_min hr hpad)
  have her : ε < r := (half_lt_self (lt_min hr hpad)).trans_le (min_le_left _ _)
  have hep : ε < padding := (half_lt_self (lt_min hr hpad)).trans_le (min_le_right _ _)
  let profile z := lowerProfile ε (f z) (g z)
  have hs : ContMDiff IY 𝓘(ℝ) ∞ profile := contMDiff_lowerProfile hf hg he
  have hd := (ht.sub (hs.comp hy)).dense_isRegularValue (by simp)
  let ⟨c, hc, hlo, hhi⟩ := hd.exists_between (show -ε / 2 < (0 : ℝ) by linarith)
  ⟨profile, c, hs, hc, clear ε c (by simpa only [abs_of_pos he] using her)
    (abs_lt.mpr ⟨by linarith, hhi.trans hr⟩), fun z =>
    let hb := lowerProfile_bounds he (f z) (g z)
    ⟨by dsimp only [profile]; linarith [hb.1], (add_lt_of_neg_right _ hhi).trans hb.2⟩⟩

end ExoticS4.Movie.OrderedCutCylinder
