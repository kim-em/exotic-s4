module

public import ExoticS4.Lib.Movie.SphericalPolePuncture
import ExoticS4.Lib.Movie.EmbeddedPerturbation
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A relative shear of the meridional sweep

The two quarter turns of the circular pole motion have an interval of double
points. A supported shear of the entire punctured cylinder extends the planar
shear of its straight core. It fixes the stationary exterior and open bands
about the three cuts. See MWW (3.1), l.916–918 and l.1089–1095.
-/

public noncomputable section

namespace ExoticS4.Movie

open Set Metric Function TauCeti
open scoped ContDiff Manifold Topology NNReal

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace SphericalMeridianChart.MeridianSweep

open PolePlacement

variable {L : FramedLink} {p : LinkPole L} {x : p.support}
  {C : SphericalMeridianChart p x} (A : C.MeridianSweep)

private def quarterBump : ContDiffBump (1 / 4 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

private def quarterCutoff (t : ℝ) : ℝ :=
  quarterBump t + quarterBump (1 - t)

private theorem quarterCutoff_reflect (t : ℝ) : quarterCutoff (1 - t) = quarterCutoff t := by
  rw [quarterCutoff, quarterCutoff, show 1 - (1 - t) = t by ring, add_comm]

private theorem quarterCutoff_eq_one (t : ℝ) (ht : |t - 1 / 4| ≤ 1 / 16) :
    quarterCutoff t = 1 := by
  have h₁ : quarterBump t = 1 :=
    quarterBump.one_of_mem_closedBall (by simpa [quarterBump, Real.dist_eq] using ht)
  have h₂ : quarterBump (1 - t) = 0 := by
    apply quarterBump.zero_of_le_dist
    change 1 / 8 ≤ dist (1 - t) (1 / 4)
    rw [Real.dist_eq]
    linarith [(abs_le.mp ht).2, le_abs_self (1 - t - 1 / 4)]
  simp [quarterCutoff, h₁, h₂]

private theorem quarterCutoff_eq_zero (t : ℝ)
    (h₁ : 1 / 8 ≤ |t - 1 / 4|) (h₂ : 1 / 8 ≤ |t - 3 / 4|) :
    quarterCutoff t = 0 := by
  have hf : quarterBump t = 0 :=
    quarterBump.zero_of_le_dist (by simpa [quarterBump, Real.dist_eq] using h₁)
  have hb : quarterBump (1 - t) = 0 := by
    apply quarterBump.zero_of_le_dist
    change 1 / 8 ≤ dist (1 - t) (1 / 4)
    rw [Real.dist_eq, show 1 - t - 1 / 4 = -(t - 3 / 4) by ring, abs_neg]
    exact h₂
  simp [quarterCutoff, hf, hb]

private def radiusBump (a : ℝ) (ha : 0 < a) : ContDiffBump (0 : ℝ) :=
  ⟨a, 2 * a, ha, by linarith⟩

private theorem radiusBump_one {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (h : s ≤ a) :
    radiusBump a ha s = 1 :=
  (radiusBump a ha).one_of_mem_closedBall (by simpa [radiusBump, Real.dist_eq, abs_of_nonneg hs])

private theorem radiusBump_zero {a s : ℝ} (ha : 0 < a) (h : 2 * a ≤ s) :
    radiusBump a ha s = 0 :=
  (radiusBump a ha).zero_of_le_dist
    (by simpa [radiusBump, Real.dist_eq, abs_of_nonneg (show 0 ≤ s by linarith)])

private theorem outer_pos : 0 < A.outer := by linarith [A.radius_le, A.radius_pos]

private def radialCutoff (s : ℝ) : ℝ :=
  (1 - radiusBump (1 / A.outer ^ 2) (by have := A.outer_pos; positivity) s) *
    radiusBump (1 / A.radius ^ 2) (by have := A.radius_pos; positivity) s

private theorem radialCutoff_one {s : ℝ} (hl : 2 * (1 / A.outer ^ 2) ≤ s)
    (hu : s ≤ 1 / A.radius ^ 2) : A.radialCutoff s = 1 := by
  have hρ := A.outer_pos
  have hr := A.radius_pos
  have hs : 0 ≤ s := (by positivity : 0 ≤ 2 * (1 / A.outer ^ 2)).trans hl
  simp only [radialCutoff, radiusBump_zero (by positivity) hl,
    radiusBump_one (by positivity) hs hu, sub_zero, mul_one]

private theorem radialCutoff_zero_of_le {s : ℝ} (hs : 0 ≤ s) (h : s ≤ 1 / A.outer ^ 2) :
    A.radialCutoff s = 0 := by
  have hρ := A.outer_pos
  simp only [radialCutoff, radiusBump_one (by positivity) hs h, sub_self, zero_mul]

private theorem radialCutoff_zero_of_ge {s : ℝ} (h : 2 * (1 / A.radius ^ 2) ≤ s) :
    A.radialCutoff s = 0 := by
  have hr := A.radius_pos
  simp only [radialCutoff, radiusBump_zero (by positivity) h, mul_zero]

private def shearDisplacement (q : SlabSpace E3) : SlabSpace E3 :=
  let scalar := quarterCutoff q.1 * A.radialCutoff (‖q.2‖ ^ 2) *
    Real.sin (2 * Real.pi * q.1) * q.2 1 * q.2 2
  (0, scalar • (WithLp.toLp 2 ![1, 0, 0] : E3))

private theorem contDiff_shearDisplacement : ContDiff ℝ ∞ A.shearDisplacement := by
  have ht : ContDiff ℝ ∞ quarterCutoff :=
    quarterBump.contDiff.add (quarterBump.contDiff.comp (contDiff_const.sub contDiff_id))
  have hρ := A.outer_pos
  have hr := A.radius_pos
  have hs : ContDiff ℝ ∞ A.radialCutoff :=
    (contDiff_const.sub (radiusBump _ (by positivity)).contDiff).mul
      (radiusBump _ (by positivity)).contDiff
  have hsq : ContDiff ℝ ∞ (fun z : E3 => ‖z‖ ^ 2) := contDiff_norm_sq ℝ
  unfold shearDisplacement
  exact contDiff_const.prodMk (((((ht.comp contDiff_fst).mul
    (hs.comp (hsq.comp contDiff_snd))).mul ((contDiff_const.mul contDiff_fst).sin)).mul
      ((EuclideanSpace.proj 1).contDiff.comp contDiff_snd)).mul
      ((EuclideanSpace.proj 2).contDiff.comp contDiff_snd) |>.smul contDiff_const)

private theorem support_shearDisplacement :
    tsupport A.shearDisplacement ⊆
      Icc (1 / 8 : ℝ) (7 / 8) ×ˢ closedBall (0 : E3) (Real.sqrt (2 * (1 / A.radius ^ 2))) := by
  apply (isClosed_Icc.prod isClosed_closedBall).closure_subset_iff.mpr
  rintro ⟨t, z⟩ hz
  by_contra hout
  apply hz
  simp only [mem_prod, mem_Icc, mem_closedBall_zero_iff, not_and_or, not_le] at hout
  obtain (h | h) | h := hout
  · rw [shearDisplacement, quarterCutoff_eq_zero _ (by
      linarith [neg_le_abs (t - 1 / 4)]) (by linarith [neg_le_abs (t - 3 / 4)])]
    simp
  · rw [shearDisplacement, quarterCutoff_eq_zero _ (by
      linarith [le_abs_self (t - 1 / 4)]) (by linarith [le_abs_self (t - 3 / 4)])]
    simp
  · rw [shearDisplacement, A.radialCutoff_zero_of_ge]
    · simp
    · exact Real.sq_sqrt (show 0 ≤ 2 * (1 / A.radius ^ 2) by positivity) ▸
        (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr h.le

private theorem exists_shearLipschitz : ∃ K : ℝ≥0, LipschitzWith K A.shearDisplacement := by
  have hc : HasCompactSupport A.shearDisplacement :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure
      A.support_shearDisplacement
  exact ContDiff.lipschitzWith_of_hasCompactSupport hc A.contDiff_shearDisplacement (by simp)

private def shearLipschitz : ℝ≥0 := A.exists_shearLipschitz.choose

private theorem lipschitz_shearDisplacement :
    LipschitzWith A.shearLipschitz A.shearDisplacement :=
  A.exists_shearLipschitz.choose_spec

/-- A positive coefficient for the supported shear of the meridional cylinder
(MWW (3.1), l.916–918). -/
def shearAmplitude : ℝ := 1 / (2 * ((A.shearLipschitz : ℝ) + 1))

theorem shearAmplitude_pos : 0 < A.shearAmplitude := by
  unfold shearAmplitude
  positivity

private theorem shearLipschitz_small : ‖A.shearAmplitude‖₊ * A.shearLipschitz < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_one, coe_nnNorm,
    Real.norm_eq_abs,
    abs_of_pos A.shearAmplitude_pos, shearAmplitude, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith [A.shearLipschitz.coe_nonneg]

/-- The shear extends to a jointly smooth diffeomorphism of the entire slab.
The first coordinate remains the original movie height (MWW (3.1)). -/
def shear : SlabSpace E3 ≃ₘ^∞⟮𝓘(ℝ, SlabSpace E3), 𝓘(ℝ, SlabSpace E3)⟯ SlabSpace E3 :=
  ((lipschitzWith_smul A.shearAmplitude).comp A.lipschitz_shearDisplacement).idAddDiffeomorph
    A.shearLipschitz_small (contDiff_const.smul A.contDiff_shearDisplacement) (by simp)

private theorem shear_apply (q : SlabSpace E3) :
    A.shear q = q + A.shearAmplitude • A.shearDisplacement q := by
  simp only [shear, LipschitzWith.coe_idAddDiffeomorph, Function.comp_apply]

/-- The shear fixes the full exterior of the inversion ball (MWW l.916–918). -/
theorem shear_fixed_exterior (t : ℝ) {z : E3} (hz : ‖z‖ ≤ 1 / A.outer) :
    A.shear (t, z) = (t, z) := by
  have hsq : ‖z‖ ^ 2 ≤ 1 / A.outer ^ 2 := by
    simpa only [div_pow, one_pow] using pow_le_pow_left₀ (norm_nonneg _) hz 2
  simp [A.shear_apply, shearDisplacement, A.radialCutoff_zero_of_le (sq_nonneg _) hsq]

/-- On an open band at each cut, the shear fixes every spatial point, including
the points off the carrier used by its ordered normal equation (MWW (3.1)). -/
theorem shear_fixed_cut {c t : ℝ} (hc : c = 0 ∨ c = 1 / 2 ∨ c = 1)
    (ht : |t - c| < 1 / 8) (z : E3) : A.shear (t, z) = (t, z) := by
  have hzero : quarterCutoff t = 0 := by
    have h := abs_lt.mp ht
    obtain rfl | rfl | rfl := hc
    all_goals
      apply quarterCutoff_eq_zero
      · first | linarith [le_abs_self (t - 1 / 4)] | linarith [neg_le_abs (t - 1 / 4)]
      · first | linarith [le_abs_self (t - 3 / 4)] | linarith [neg_le_abs (t - 3 / 4)]
  simp [A.shear_apply, shearDisplacement, hzero]

/-- The sheared carrier and its complete ordered defining equation are
transported by the same ambient diffeomorphism (MWW l.916–918 and (3.1)). -/
def shearedTrace : SurfaceData (SlabSpace E3) :=
  A.trace.map A.shear.toEquiv

/-- The full ordered normal equation, including its values off the carrier,
is inherited by the perturbed cylinder (MWW l.916–918). -/
theorem shearedTrace_at_shear (q : SlabSpace E3) :
    (A.shear q ∈ A.shearedTrace.carrier ↔ q ∈ A.trace.carrier) ∧
      A.shearedTrace.f (A.shear q) = A.trace.f q := by
  simp [shearedTrace, SurfaceData.map]

private def shearCoefficient (t : ℝ) : ℝ :=
  A.shearAmplitude * quarterCutoff t * Real.sin (2 * Real.pi * t)

private theorem shear_fst (q : SlabSpace E3) : (A.shear q).1 = q.1 := by
  simp [A.shear_apply, shearDisplacement]

private theorem shear_coordinates (t : ℝ) (z : E3) :
    (A.shear (t, z)).2 = WithLp.toLp 2
      ![z 0 + A.shearCoefficient t * A.radialCutoff (‖z‖ ^ 2) * z 1 * z 2, z 1, z 2] := by
  rw [A.shear_apply (t, z)]
  ext j
  fin_cases j
  · simp [shearDisplacement, shearCoefficient, mul_assoc, mul_left_comm]
  · simp [shearDisplacement]
  · simp [shearDisplacement]

/-- Spatial coordinates of material points after the supported ambient shear.
They use the same movie height and the same depth (MWW (3.1)). -/
def shearedRead (t : ℝ) (z : E3) : E3 :=
  (A.shear (t, A.cutoff.read A.radius t z)).2

/-- The core and both joins of the spherical link are carried by the ambient
shear with their original material parameters (MWW l.916–918). -/
theorem shearedTrace_joining_point {u : ℝ} (hu : |u| ≤ A.outer) (t : ℝ) :
    let z : E3 := WithLp.toLp 2 ![u, 0, 0]
    (t, A.shearedRead t z) ∈ A.shearedTrace.carrier ∧
      A.shearedTrace.f (t, A.shearedRead t z) = C.sourceData.f z := by
  intro z
  let q : SlabSpace E3 := (t, A.cutoff.read A.radius t z)
  have hq := (A.joining_point hu (⟨t, trivial⟩ : (⊤ : TopologicalSpace.Opens ℝ))).1
  have h := A.shearedTrace_at_shear q
  have hcoord : A.shear q = (t, A.shearedRead t z) := Prod.ext (A.shear_fst q) rfl
  rw [hcoord] at h
  exact ⟨h.1.mpr hq,
    h.2.trans (A.cutoff.trace_at_read A.radius_pos A.translation_small C.sourceData hq.1).2⟩

private theorem core_radius_sq (t : ℝ) {u : ℝ} (hu : |u| ≤ A.outer / 2) :
    ‖A.cutoff.read A.radius t (WithLp.toLp 2 ![u, 0, 0])‖ ^ 2 =
      1 / (u ^ 2 + A.radius ^ 2) := by
  rw [A.cutoff.read_core hu, norm_meridianRead, div_pow, one_pow]
  congr 1
  simp [meridianPole, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow]
  linear_combination A.radius ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)

private theorem core_radialCutoff (t : ℝ) {u : ℝ} (hu : |u| ≤ A.outer / 2) :
    A.radialCutoff (‖A.cutoff.read A.radius t (WithLp.toLp 2 ![u, 0, 0])‖ ^ 2) = 1 := by
  rw [A.core_radius_sq t hu]
  apply A.radialCutoff_one
  · have hρ := A.outer_pos
    have hr := A.radius_pos
    have huSq : u ^ 2 ≤ (A.outer / 2) ^ 2 := by
      rw [← sq_abs u]
      exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have hrSq := pow_le_pow_left₀ hr.le A.radius_le 2
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · exact one_div_le_one_div_of_le (sq_pos_of_pos A.radius_pos)
      (le_add_of_nonneg_left (sq_nonneg u))

private theorem shearedRead_core (t : ℝ) {u : ℝ} (hu : |u| ≤ A.outer / 2) :
    let q := meridianReadingShear (A.shearCoefficient t) (meridianArc A.radius u t)
    A.shearedRead t (WithLp.toLp 2 ![u, 0, 0]) = WithLp.toLp 2 ![q.1, q.2.1, q.2.2] := by
  dsimp only
  rw [shearedRead, A.shear_coordinates, A.core_radialCutoff t hu,
    A.cutoff.read_core hu, meridianRead_straight]
  simp [meridianReadingShear, mul_assoc]

/-- The first two spatial coordinates of the perturbed meridional strand
(MWW (3.1)). -/
def shearedProjection (t u : ℝ) : ℝ × ℝ :=
  let z := A.shearedRead t (WithLp.toLp 2 ![u, 0, 0])
  (z 0, z 1)

private theorem shearedProjection_core (t : ℝ) {u : ℝ} (hu : |u| ≤ A.outer / 2) :
    A.shearedProjection t u = meridianProjection (A.shearCoefficient t) A.radius u t := by
  rw [shearedProjection, A.shearedRead_core t hu]
  rfl

/-- Both quarter turns have injective planar projection on the whole core of
the actual meridional trace (MWW (3.1), l.916–918). -/
theorem quarter_injOn_core {t : ℝ} (ht : t = 1 / 4 ∨ t = 3 / 4) :
    InjOn (A.shearedProjection t) (Icc (-(A.outer / 2)) (A.outer / 2)) := by
  intro u hu v hv he
  by_contra! hne
  rw [A.shearedProjection_core _ (abs_le.mpr hu),
    A.shearedProjection_core _ (abs_le.mpr hv)] at he
  obtain ⟨hp, hq⟩ := (meridianProjection_eq_iff A.radius_pos hne).mp he
  have htCut : quarterCutoff t = 1 := by
    rcases ht with rfl | rfl
    · exact quarterCutoff_eq_one _ (by norm_num)
    · rw [← quarterCutoff_reflect]
      exact quarterCutoff_eq_one _ (by norm_num)
  have hc : Real.cos (2 * Real.pi * t) = 0 := by
    rcases ht with rfl | rfl
    · rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    · rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hs : Real.sin (2 * Real.pi * t) ≠ 0 := by
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    intro hz
    simp [hc, hz] at h
  have hcoef : A.shearCoefficient t ≠ 0 := by
    simpa [shearCoefficient, htCut] using mul_ne_zero A.shearAmplitude_pos.ne' hs
  have hu₀ : u ≠ 0 := left_ne_zero_of_mul (hp ▸ pow_ne_zero 2 A.radius_pos.ne')
  have hd : u ^ 2 + A.radius ^ 2 ≠ 0 := by have := A.radius_pos; positivity
  exact (mul_ne_zero (mul_ne_zero hcoef (div_ne_zero hu₀ hd)) hs)
    (by simpa only [hc, zero_add] using hq)

end SphericalMeridianChart.MeridianSweep
end ExoticS4.Movie
