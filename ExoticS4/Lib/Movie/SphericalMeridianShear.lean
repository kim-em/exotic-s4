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

/-- The support radius is positive (MWW Lemma 4.11). -/
theorem outer_pos : 0 < A.outer := by linarith [A.radius_le, A.radius_pos]

private def innerRadialCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition ((2 * A.outer ^ 2 / 3) * s - 1)

private def radialCutoff (s : ℝ) : ℝ :=
  A.innerRadialCutoff s * radiusBump (1 / A.radius ^ 2) (by have := A.radius_pos; positivity) s

private theorem innerRadialCutoff_mono : Monotone A.innerRadialCutoff :=
  fun _ _ h => Real.smoothTransition.monotone
    (sub_le_sub_right (mul_le_mul_of_nonneg_left h (by positivity)) _)

private theorem radialCutoff_one {s : ℝ} (hl : 2 * (3 / (2 * A.outer ^ 2)) ≤ s)
    (hu : s ≤ 1 / A.radius ^ 2) : A.radialCutoff s = 1 := by
  have hρ := A.outer_pos
  have hr := A.radius_pos
  have hs : 0 ≤ s := (by positivity : 0 ≤ 2 * (3 / (2 * A.outer ^ 2))).trans hl
  have h : 1 ≤ 2 * A.outer ^ 2 / 3 * s - 1 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hl
    linarith
  simp only [radialCutoff, innerRadialCutoff, Real.smoothTransition.one_of_one_le h,
    radiusBump_one (by positivity) hs hu, mul_one]

private theorem radialCutoff_zero_of_le {s : ℝ} (h : s ≤ 3 / (2 * A.outer ^ 2)) :
    A.radialCutoff s = 0 := by
  have hρ := A.outer_pos
  have hz : 2 * A.outer ^ 2 / 3 * s - 1 ≤ 0 := by
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  rw [radialCutoff, innerRadialCutoff, Real.smoothTransition.zero_of_nonpos hz, zero_mul]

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
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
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
def shearAmplitude : ℝ := min 1 A.radius / (2 * ((A.shearLipschitz : ℝ) + 1))

theorem shearAmplitude_pos : 0 < A.shearAmplitude := by
  unfold shearAmplitude
  exact div_pos (lt_min one_pos A.radius_pos) (by positivity)

/-- The shear is small relative to the radius of the transverse disk
(MWW (3.1), l.433–437). -/
theorem shearAmplitude_le : A.shearAmplitude ≤ A.radius / 2 := by
  unfold shearAmplitude
  exact (div_le_div_of_nonneg_left (lt_min one_pos A.radius_pos).le (by norm_num)
    (by linarith [A.shearLipschitz.coe_nonneg])).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))

private theorem shearLipschitz_small : ‖A.shearAmplitude‖₊ * A.shearLipschitz < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_one, coe_nnNorm,
    Real.norm_eq_abs, abs_of_pos A.shearAmplitude_pos, shearAmplitude, div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity)]
  nlinarith [A.shearLipschitz.coe_nonneg,
    mul_nonneg (sub_nonneg.mpr (min_le_left (1 : ℝ) A.radius)) A.shearLipschitz.coe_nonneg]

/-- The shear extends to a jointly smooth diffeomorphism of the entire slab.
The first coordinate remains the original movie height (MWW (3.1)). -/
def shear : SlabSpace E3 ≃ₘ^∞⟮𝓘(ℝ, SlabSpace E3), 𝓘(ℝ, SlabSpace E3)⟯ SlabSpace E3 :=
  ((lipschitzWith_smul A.shearAmplitude).comp A.lipschitz_shearDisplacement).idAddDiffeomorph
    A.shearLipschitz_small (contDiff_const.smul A.contDiff_shearDisplacement) (by simp)

private theorem shear_apply (q : SlabSpace E3) :
    A.shear q = q + A.shearAmplitude • A.shearDisplacement q := by
  simp only [shear, LipschitzWith.coe_idAddDiffeomorph, Function.comp_apply]

/-- Scaling the supported displacement gives a smooth isotopy from the
identity to the shear. The isotopy fixes the protected regions throughout
and retains the original movie height (MWW l.916–918). -/
def shearIsotopy :
    SmoothIsotopy
      (⟨id, contMDiff_id⟩ : C^∞⟮𝓘(ℝ, SlabSpace E3), SlabSpace E3;
        𝓘(ℝ, SlabSpace E3), SlabSpace E3⟯)
      ⟨A.shear, A.shear.contMDiff⟩ where
  toContMDiffMap := ⟨fun q => q.2 + (q.1 : ℝ) • (A.shearAmplitude • A.shearDisplacement q.2),
    contMDiff_snd.add ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).smul
      (((contDiff_const (c := A.shearAmplitude)).smul A.contDiff_shearDisplacement).contMDiff.comp
        contMDiff_snd))⟩
  map_zero_left q := by simp
  map_one_left q := by simpa using (A.shear_apply q).symm
  isSmoothEmbedding t :=
    (displacementIsotopy (contDiff_const.smul A.contDiff_shearDisplacement)
      ((lipschitzWith_smul A.shearAmplitude).comp A.lipschitz_shearDisplacement)
      A.shearLipschitz_small).isSmoothEmbedding t

/-- The straight-line isotopy to the shear fixes every point fixed by the
shear, and keeps the movie height at every parameter (MWW l.916–918). -/
theorem shearIsotopy_apply (s : unitInterval) (q : SlabSpace E3) :
    A.shearIsotopy.toContMDiffMap (s, q) = q + (s : ℝ) • (A.shear q - q) := by
  rw [A.shear_apply q, add_sub_cancel_left]
  unfold shearIsotopy
  rfl

/-- The shear is the identity on a neighborhood of the full exterior of
the inversion ball (MWW l.916–918). -/
theorem shear_fixed_near_exterior (t : ℝ) {z : E3}
    (hz : ‖z‖ ^ 2 ≤ 3 / (2 * A.outer ^ 2)) : A.shear (t, z) = (t, z) := by
  simp [A.shear_apply, shearDisplacement, A.radialCutoff_zero_of_le hz]

/-- The shear fixes every point of the inversion ball containing the
stationary exterior (MWW l.916–918). -/
theorem shear_fixed_exterior (t : ℝ) {z : E3} (hz : ‖z‖ ≤ 1 / A.outer) :
    A.shear (t, z) = (t, z) := by
  apply A.shear_fixed_near_exterior
  have hsq : ‖z‖ ^ 2 ≤ 1 / A.outer ^ 2 := by
    simpa only [div_pow, one_pow] using pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hρ := A.outer_pos
  exact hsq.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith))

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

/-- The height-dependent coefficient of the planar shear on the core
(MWW (3.1), l.433–437). -/
def shearCoefficient (t : ℝ) : ℝ :=
  A.shearAmplitude * quarterCutoff t * Real.sin (2 * Real.pi * t)

/-- On the plateau the supported shear on the core is the sine shear
(MWW (3.1), l.433–437). -/
theorem shearCoefficient_eq_of_abs_le {t : ℝ} (ht : |t - 1 / 4| ≤ 1 / 16) :
    A.shearCoefficient t = A.shearAmplitude * Real.sin (2 * Real.pi * t) := by
  rw [shearCoefficient, quarterCutoff_eq_one t ht, mul_one]

/-- On the front transfer the second sine factor, from the depth of the
moving strand, makes this normalized coefficient nonnegative
(MWW (3.1), l.433–437). -/
theorem shearCoefficient_mul_sin_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    A.shearCoefficient t * Real.sin (2 * Real.pi * t) ∈ Icc 0 A.shearAmplitude := by
  have hb : quarterBump (1 - t) = 0 := by
    apply quarterBump.zero_of_le_dist
    change 1 / 8 ≤ dist (1 - t) (1 / 4)
    rw [Real.dist_eq]
    linarith [ht.2, le_abs_self (1 - t - 1 / 4)]
  rw [shearCoefficient, quarterCutoff, hb, add_zero, mul_assoc
    (A.shearAmplitude * quarterBump t), ← pow_two, mul_assoc]
  have hs : Real.sin (2 * Real.pi * t) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * t),
      sq_nonneg (Real.cos (2 * Real.pi * t))]
  exact ⟨mul_nonneg A.shearAmplitude_pos.le (mul_nonneg quarterBump.nonneg (sq_nonneg _)),
    mul_le_of_le_one_right A.shearAmplitude_pos.le
    ((mul_le_of_le_one_right quarterBump.nonneg hs).trans quarterBump.le_one)⟩

/-- The shear preserves the original movie height (MWW (3.1)). -/
theorem shear_fst (q : SlabSpace E3) : (A.shear q).1 = q.1 := by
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
@[expose] def shearedRead (t : ℝ) (z : E3) : E3 :=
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

private theorem axis_inversion_norm_sq (r t u : ℝ) :
    ‖meridianRead r t (WithLp.toLp 2 ![u, 0, 0])‖ ^ 2 = 1 / (u ^ 2 + r ^ 2) := by
  rw [norm_meridianRead, div_pow, one_pow]
  congr 1
  simp [meridianPole, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow]
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (2 * Real.pi * t)

private theorem core_radius_sq (t : ℝ) {u : ℝ} (hu : |u| ≤ A.outer / 2) :
    ‖A.cutoff.read A.radius t (WithLp.toLp 2 ![u, 0, 0])‖ ^ 2 =
      1 / (u ^ 2 + A.radius ^ 2) := by
  rw [A.cutoff.read_core hu, axis_inversion_norm_sq]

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
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · exact one_div_le_one_div_of_le (sq_pos_of_pos A.radius_pos)
      (le_add_of_nonneg_left (sq_nonneg u))

/-- The spatial coordinates on the core have the full sine shear, since
the radial cutoff is one there (MWW (3.1), l.433–437). -/
theorem shearedRead_core (t : ℝ) {u : ℝ} (hu : |u| ≤ A.outer / 2) :
    let q := meridianReadingShear (A.shearCoefficient t) (meridianArc A.radius u t)
    A.shearedRead t (WithLp.toLp 2 ![u, 0, 0]) = WithLp.toLp 2 ![q.1, q.2.1, q.2.2] := by
  dsimp only
  rw [shearedRead, A.shear_coordinates, A.core_radialCutoff t hu,
    A.cutoff.read_core hu, meridianRead_straight]
  simp [meridianReadingShear, mul_assoc]

/-- The first two spatial coordinates of the perturbed meridional strand
(MWW (3.1)). -/
@[expose] def shearedProjection (t u : ℝ) : ℝ × ℝ :=
  let z := A.shearedRead t (WithLp.toLp 2 ![u, 0, 0])
  (z 0, z 1)

/-- The core of the actual framed trace uses the rational planar
parametrization (MWW (3.1), l.433–437). -/
theorem shearedProjection_core (t : ℝ) {u : ℝ} (hu : |u| ≤ A.outer / 2) :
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

/-- The complete spatial section stays fixed on open bands at the three
shared cuts, including the defining equation at points off the carrier
(MWW (3.1) and l.916–918). -/
theorem sheared_section_eq {c t : ℝ} (hc : c = 0 ∨ c = 1 / 2 ∨ c = 1)
    (ht : |t - c| < 1 / 8) :
    sectionAt A.shearedTrace t = sectionAt A.trace t := by
  have h (z : E3) := A.shear_fixed_cut hc ht z ▸ A.shearedTrace_at_shear (t, z)
  exact congrArg₂ SurfaceData.mk (Set.ext fun z => (h z).1) (funext fun z => (h z).2)

/-- The sheared front transfer and reversed back transfer use restrictions
of one framed cylinder (MWW (3.1), l.916–918). -/
theorem shearedTrace_pastes :
    SurfaceData.Pastes (traceOn A.shearedTrace (Icc 0 1))
      (traceOn A.shearedTrace (Icc 0 (1 / 2))) (traceOn A.shearedTrace (Icc (1 / 2) 1)) :=
  pastes_traceOn A.shearedTrace (by norm_num) (by norm_num)

/-- At the middle cut the two sheared transfers share the full spatial
section. The outer sections agree as well, with the same ordered defining
equation (MWW (3.1) and Lemma 4.11). -/
theorem sheared_shared_sections :
    sectionAt (traceOn A.shearedTrace (Icc 0 (1 / 2))) (1 / 2) =
      sectionAt (traceOn A.shearedTrace (Icc (1 / 2) 1)) (1 / 2) ∧
    sectionAt (traceOn A.shearedTrace (Icc 0 (1 / 2))) 0 =
      sectionAt (traceOn A.shearedTrace (Icc (1 / 2) 1)) 1 := by
  have h₀ : (0 : ℝ) ∈ Icc 0 (1 / 2) := by norm_num
  have h₁ : (1 : ℝ) ∈ Icc (1 / 2) 1 := by norm_num
  have hm₁ : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2) := by norm_num
  have hm₂ : (1 / 2 : ℝ) ∈ Icc (1 / 2) 1 := by norm_num
  simp only [sectionAt_traceOn_of_mem _ h₀, sectionAt_traceOn_of_mem _ h₁,
    sectionAt_traceOn_of_mem _ hm₁, sectionAt_traceOn_of_mem _ hm₂, true_and]
  have hreturn := A.shared_sections.2
  rw [sectionAt_traceOn_of_mem _ h₀, sectionAt_traceOn_of_mem _ h₁] at hreturn
  rw [A.sheared_section_eq (Or.inl rfl) (by norm_num),
    A.sheared_section_eq (Or.inr (Or.inr rfl)) (by norm_num)]
  exact hreturn

private theorem cos_zero_quarter {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : Real.cos (2 * Real.pi * t) = 0) : t = 1 / 4 ∨ t = 3 / 4 := by
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hc
  have he : 4 * t = 2 * (k : ℝ) + 1 := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    linear_combination 2 * hk
  have hlo : (-1 : ℝ) < k := by linarith [ht.1]
  have hhi : (k : ℝ) < 2 := by linarith [ht.2]
  have hkl : -1 < k := by exact_mod_cast hlo
  have hkh : k < 2 := by exact_mod_cast hhi
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · left
    norm_num at he
    linarith
  · right
    norm_num at he
    linarith

private theorem core_double_coefficient_ne {t u v : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : |u| ≤ A.outer / 2) (hv : |v| ≤ A.outer / 2) (hne : u ≠ v)
    (h : A.shearedProjection t u = A.shearedProjection t v) :
    A.shearCoefficient t * Real.sin (2 * Real.pi * t) ≠ 0 := by
  have he := h
  rw [A.shearedProjection_core _ hu, A.shearedProjection_core _ hv] at he
  obtain ⟨_, hz⟩ := (meridianProjection_eq_iff A.radius_pos hne).mp he
  intro hs
  have hc : Real.cos (2 * Real.pi * t) = 0 := by
    rwa [show A.shearCoefficient t * (u / (u ^ 2 + A.radius ^ 2)) *
      Real.sin (2 * Real.pi * t) = (A.shearCoefficient t * Real.sin (2 * Real.pi * t)) *
        (u / (u ^ 2 + A.radius ^ 2)) by ring, hs, zero_mul, add_zero] at hz
  exact hne (A.quarter_injOn_core (cos_zero_quarter ht hc) (abs_le.mp hu) (abs_le.mp hv) h)

/-- At each height there is at most one unordered pair of distinct core
points with the same planar projection (MWW (3.1), l.916–918). -/
theorem shearedCore_unique_double {t u v w z : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : |u| ≤ A.outer / 2) (hv : |v| ≤ A.outer / 2)
    (hw : |w| ≤ A.outer / 2) (hz : |z| ≤ A.outer / 2)
    (huv : u ≠ v) (hwz : w ≠ z)
    (h₁ : A.shearedProjection t u = A.shearedProjection t v)
    (h₂ : A.shearedProjection t w = A.shearedProjection t z) :
    (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
  have hcoef := A.core_double_coefficient_ne ht hu hv huv h₁
  rw [A.shearedProjection_core _ hu, A.shearedProjection_core _ hv] at h₁
  rw [A.shearedProjection_core _ hw, A.shearedProjection_core _ hz] at h₂
  exact meridianProjection_unique_double A.radius_pos hcoef huv hwz h₁ h₂

/-- Distinct projected core branches have transverse tangents wherever
they meet in the interior of the core (MWW (3.1), l.916–918). -/
theorem shearedCore_double_transverse {t u v : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : |u| < A.outer / 2) (hv : |v| < A.outer / 2) (huv : u ≠ v)
    (h : A.shearedProjection t u = A.shearedProjection t v) :
    let U := deriv (A.shearedProjection t) u
    let V := deriv (A.shearedProjection t) v
    U.1 * V.2 - V.1 * U.2 ≠ 0 := by
  have hcoef := A.core_double_coefficient_ne ht hu.le hv.le huv h
  have hd {w : ℝ} (hw : |w| < A.outer / 2) :
      deriv (A.shearedProjection t) w =
        deriv (fun s => meridianProjection (A.shearCoefficient t) A.radius s t) w := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hw] with z hz
    exact A.shearedProjection_core t (show |z| < A.outer / 2 from hz).le
  rw [A.shearedProjection_core _ hu.le, A.shearedProjection_core _ hv.le] at h
  dsimp only
  rw [hd hu, hd hv]
  exact meridianProjection_double_transverse A.radius_pos hcoef huv h

private theorem sin_reflect (t : ℝ) :
    Real.sin (2 * Real.pi * (1 - t)) = -Real.sin (2 * Real.pi * t) := by
  rw [show 2 * Real.pi * (1 - t) = -(2 * Real.pi * t - 2 * Real.pi) by ring]
  simp

/-- Time reflection keeps the planar projection and negates the depth of
the whole straightened strand (MWW (3.1), l.433–437). -/
theorem shearedRead_axis_reflect (t u : ℝ) :
    let z : E3 := WithLp.toLp 2 ![u, 0, 0]
    A.shearedRead (1 - t) z = WithLp.toLp 2
      ![A.shearedRead t z 0, A.shearedRead t z 1, -A.shearedRead t z 2] := by
  intro z
  let q := A.cutoff.read A.radius t z
  have he : A.cutoff.read A.radius (1 - t) z = WithLp.toLp 2 ![q 0, q 1, -q 2] :=
    A.cutoff.read_axis_reflect t u
  have hn : ‖(WithLp.toLp 2 ![q 0, q 1, -q 2] : E3)‖ ^ 2 = ‖q‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [shearedRead, A.shear_coordinates, he]
  ext j
  fin_cases j <;> simp [hn, shearCoefficient, quarterCutoff_reflect, sin_reflect] <;> rfl

/-- The fixed exterior lies in the closed ball of radius `1 / A.outer`
(MWW Lemma 4.11). -/
theorem meridianRead_exterior_bound {z : E3} (hz : A.outer ≤ ‖z‖) :
    ‖meridianRead 0 0 z‖ ≤ 1 / A.outer := by
  rw [norm_meridianRead, show meridianPole 0 0 = 0 by
    ext j
    fin_cases j <;> simp [meridianPole], sub_zero]
  exact one_div_le_one_div_of_le A.outer_pos hz

/-- The actual perturbed motion is stationary along the exterior after
inversion, with the original ordered defining equation (MWW l.916–918). -/
theorem sheared_stationary_exterior (t : ℝ) {z : E3} (hz : A.outer ≤ ‖z‖) :
    let y := meridianRead 0 0 z
    A.shearedRead t z = y ∧
      ((t, y) ∈ A.shearedTrace.carrier ↔ z ∈ C.sourceData.carrier) ∧
      A.shearedTrace.f (t, y) = C.sourceData.f z := by
  intro y
  have hfix : A.shear (t, y) = (t, y) :=
    A.shear_fixed_exterior t (A.meridianRead_exterior_bound hz)
  have h := A.shearedTrace_at_shear (t, y)
  rw [hfix] at h
  have he := A.stationary_exterior t hz
  exact ⟨by rw [shearedRead, A.cutoff.read_exterior _ hz, hfix],
    h.1.trans he.1, h.2.trans he.2⟩

/-- The shear uses the same projected trajectories for the front and reversed
back transfers, including both joining arcs and the arbitrary exterior
(MWW (3.1)). -/
theorem sheared_front_back_projection (t : ℝ) {z : E3} (hz : z ∈ C.sourceData.carrier) :
    (A.shearedRead (1 - t) z 0, A.shearedRead (1 - t) z 1) =
      (A.shearedRead t z 0, A.shearedRead t z 1) := by
  by_cases h : ‖z‖ < A.outer
  · have he : A.shearedRead (1 - t) z =
        WithLp.toLp 2 ![A.shearedRead t z 0, A.shearedRead t z 1, -A.shearedRead t z 2] := by
      conv_lhs => rw [A.source_axis hz h]
      convert A.shearedRead_axis_reflect t (z 0) using 1
      rw [← A.source_axis hz h]
    rw [he]
    rfl
  · rw [(A.sheared_stationary_exterior (1 - t) (le_of_not_gt h)).1,
      (A.sheared_stationary_exterior t (le_of_not_gt h)).1]

private theorem read_outside_exterior_ball (t : ℝ) {z : E3}
    (hz : ‖z‖ < A.outer) (hne : A.cutoff.read A.radius t z ≠ 0) :
    1 / A.outer < ‖A.cutoff.read A.radius t z‖ := by
  have hnorm := A.cutoff.norm_read (r := A.radius) (t := t) (z := z)
  have hn : 0 < ‖A.cutoff.translate A.radius t z‖ := by
    apply norm_pos_iff.mpr
    intro h
    apply hne
    rw [MeridianCutoff.read, h]
    simp [meridianRead, meridianPole, sweepAxes, EuclideanGeometry.inversion]
  rw [hnorm]
  exact one_div_lt_one_div_of_lt hn
    (A.cutoff.norm_translate_lt A.radius_pos A.translation_small t hz)

private theorem shearedRead_outside_exterior_ball (t : ℝ) {z : E3}
    (hz : ‖z‖ < A.outer) (hne : A.cutoff.read A.radius t z ≠ 0) :
    1 / A.outer < ‖A.shearedRead t z‖ := by
  by_contra! h
  have hq : A.shear (t, A.cutoff.read A.radius t z) = (t, A.shearedRead t z) :=
    Prod.ext (A.shear_fst _) rfl
  have he := A.shear.injective (hq.trans (A.shear_fixed_exterior t h).symm)
  apply (A.read_outside_exterior_ball t hz hne).not_ge
  rwa [show A.cutoff.read A.radius t z = A.shearedRead t z from congrArg Prod.snd he]

/-- At a coincidence with the stationary exterior, the perturbed front
transfer still passes over and the back transfer still passes under.
The estimate applies to the two joining arcs as well as the core
(MWW (3.1) and l.1089–1095). -/
theorem sheared_front_back_crossing {t : ℝ} (ht : t ∈ Ioo 0 (1 / 2)) {z y : E3}
    (hz : z ∈ C.sourceData.carrier) (hzin : ‖z‖ < A.outer) (hy : A.outer ≤ ‖y‖) :
    let front := A.shearedRead t z
    let back := A.shearedRead (1 - t) z
    let still := meridianRead 0 0 y
    (still 0, still 1) = (front 0, front 1) → still 2 < front 2 ∧ back 2 < still 2 := by
  intro front back still he
  have hzaxis := A.source_axis hz hzin
  have hreflect : back = WithLp.toLp 2 ![front 0, front 1, -front 2] := by
    dsimp only [front, back]
    conv_lhs => rw [hzaxis]
    convert A.shearedRead_axis_reflect t (z 0) using 1
    rw [← hzaxis]
  let t' : (⊤ : TopologicalSpace.Opens ℝ) := ⟨t, trivial⟩
  have hne := A.disk.avoids_track t'
  have hzp : z ≠ meridianPole A.radius t := by
    intro h
    apply hne
    rwa [← A.disk.pole_placement t', A.pole_eq t', ← h]
  have hfront := A.shearedRead_outside_exterior_ball t hzin (A.cutoff.read_ne_zero
    A.radius_pos A.translation_small (by linarith [A.radius_le, A.radius_pos]) hzp)
  have hsq := depth_sq_lt_of_norm_lt ((A.meridianRead_exterior_bound hy).trans_lt hfront)
    (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hfrontDepth : 0 ≤ front 2 := by
    dsimp only [front]
    rw [shearedRead, A.shear_coordinates]
    change 0 ≤ A.cutoff.read A.radius t z 2
    conv_rhs => rw [hzaxis]
    rw [A.cutoff.read_axis, meridianRead_straight]
    change 0 ≤ (meridianArc (A.cutoff.χ (WithLp.toLp 2 ![z 0, 0, 0]) * A.radius) (z 0) t).2.2
    apply div_nonneg (mul_nonneg (mul_nonneg (A.cutoff.nonneg _) A.radius_pos.le) _) (by positivity)
    exact (Real.sin_pos_of_pos_of_lt_pi (by positivity [ht.1])
      (by nlinarith only [Real.pi_pos, ht.2, mul_lt_mul_of_pos_left ht.2 Real.pi_pos])).le
  have habs : |still 2| < front 2 :=
    (sq_lt_sq.mp hsq).trans_eq (abs_of_nonneg hfrontDepth)
  rw [hreflect]
  exact ⟨(abs_lt.mp habs).2, (abs_lt.mp habs).1⟩

private theorem norm_axis_sub_axis (u v : ℝ) :
    ‖(WithLp.toLp 2 ![u, 0, 0] : E3) - WithLp.toLp 2 ![v, 0, 0]‖ = |u - v| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs]
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

/-- The normal pole displacement at a material point of the straight strand
and its two joining arcs (MWW Lemma 4.11). -/
@[expose] def axisRadius (u : ℝ) : ℝ :=
  A.cutoff.χ (WithLp.toLp 2 ![u, 0, 0]) * A.radius

/-- The cutoff gives a nonnegative normal displacement (MWW Lemma 4.11). -/
theorem axisRadius_nonneg (u : ℝ) : 0 ≤ A.axisRadius u :=
  mul_nonneg (A.cutoff.nonneg _) A.radius_pos.le

/-- The horizontal shear leaves the second planar coordinate of the
straight strand and both joining arcs unchanged (MWW (3.1), l.433–437). -/
theorem shearedProjection_snd (t u : ℝ) :
    (A.shearedProjection t u).2 = u / (u ^ 2 + A.axisRadius u ^ 2) := by
  rw [shearedProjection, shearedRead, A.shear_coordinates, A.cutoff.read_axis,
    meridianRead_straight]
  rfl

/-- The normal displacement on the straightened arc is one-Lipschitz
in its material coordinate (MWW Lemma 4.11). -/
theorem axisRadius_lipschitz (u v : ℝ) :
    |A.axisRadius u - A.axisRadius v| ≤ |u - v| := by
  let q (w : ℝ) : E3 := WithLp.toLp 2 ![w, 0, 0]
  have hdist := A.cutoff.lipschitz.dist_le_mul (q u) (q v)
  rw [Real.dist_eq, dist_eq_norm, norm_axis_sub_axis] at hdist
  have hsmall : (A.cutoff.bound : ℝ) * A.radius < 1 := by
    simpa only [NNReal.coe_mul, Real.coe_toNNReal _ A.radius_pos.le, NNReal.coe_one] using
      NNReal.coe_lt_coe.mpr A.translation_small
  change |A.cutoff.χ (q u) * A.radius - A.cutoff.χ (q v) * A.radius| ≤ _
  rw [← sub_mul, abs_mul, abs_of_pos A.radius_pos]
  calc
    _ ≤ (A.cutoff.bound : ℝ) * |u - v| * A.radius :=
      mul_le_mul_of_nonneg_right hdist A.radius_pos.le
    _ ≤ |u - v| := by
      rw [mul_right_comm]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsmall.le (abs_nonneg _)

/-- The norm on the straight strand measures absolute distance along its
material parameter (MWW Lemma 4.11). -/
theorem norm_axis_eq_abs (u : ℝ) : ‖(WithLp.toLp 2 ![u, 0, 0] : E3)‖ = |u| := by
  have hz : (WithLp.toLp 2 ![0, 0, 0] : E3) = 0 := by ext j; fin_cases j <;> simp
  simpa only [hz, sub_zero] using norm_axis_sub_axis u 0

private theorem abs_sub_signed_radius (v s : ℝ) :
    |v - (if 0 ≤ v then s else -s)| = |(|v| - s)| := by
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h), show v - -s = -(-v - s) by ring, abs_neg]

private theorem join_cutoff_lower {v : ℝ} (hv : A.outer / 2 < |v|) :
    A.radius - A.axisRadius v ≤ |v| - A.outer / 2 := by
  let a := if 0 ≤ v then A.outer / 2 else -(A.outer / 2)
  have hρ := A.outer_pos
  have ha : |a| = A.outer / 2 := by unfold a; split <;> simp [abs_of_pos (half_pos hρ)]
  have hq : A.axisRadius a = A.radius := by
    unfold axisRadius
    rw [A.cutoff.one (by rw [mem_closedBall_zero_iff, norm_axis_eq_abs, ha])]
    exact one_mul _
  have h := A.axisRadius_lipschitz v a
  rw [hq, abs_sub_signed_radius v _, abs_of_pos (sub_pos.mpr hv)] at h
  linarith [neg_le_abs (A.axisRadius v - A.radius)]

/-- The pole displacement on a join is at most its remaining material
distance to the stationary exterior (MWW Lemma 4.11). -/
theorem join_cutoff_upper {v : ℝ} (hv : |v| ≤ A.outer) :
    A.axisRadius v ≤ A.outer - |v| := by
  let a := if 0 ≤ v then A.outer else -A.outer
  have hρ := A.outer_pos
  have ha : |a| = A.outer := by unfold a; split <;> simp [abs_of_pos hρ]
  have hq : A.axisRadius a = 0 := by
    unfold axisRadius
    rw [A.cutoff.zero _ (by rw [norm_axis_eq_abs, ha]), zero_mul]
  have h := A.axisRadius_lipschitz v a
  rwa [hq, sub_zero, abs_of_nonneg (A.axisRadius_nonneg _), abs_sub_signed_radius v _,
    abs_of_nonpos (sub_nonpos.mpr hv), neg_sub] at h

private theorem norm_read_join_lt_core (t : ℝ) {u v : ℝ}
    (hu : |u| ≤ A.outer / 2) (hv : A.outer / 2 < |v|) :
    ‖A.cutoff.read A.radius t (WithLp.toLp 2 ![v, 0, 0])‖ <
      ‖A.cutoff.read A.radius t (WithLp.toLp 2 ![u, 0, 0])‖ := by
  let a := A.axisRadius v
  have hρ := A.outer_pos
  have hr := A.radius_pos
  have hdom := A.join_cutoff_lower hv
  have hv₀ : 0 < |v| := (half_pos hρ).trans hv
  have hsq : u ^ 2 ≤ (A.outer / 2) ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hdiff : A.radius ^ 2 - a ^ 2 ≤ 2 * A.radius * (|v| - A.outer / 2) := by
    have hm := mul_le_mul_of_nonneg_left hdom (show 0 ≤ 2 * A.radius by positivity)
    change 2 * A.radius * (A.radius - a) ≤ _ at hm
    nlinarith only [sq_nonneg (A.radius - a), hm]
  have hstrict := mul_lt_mul_of_pos_right
    (show 2 * A.radius < |v| + A.outer / 2 by linarith [A.radius_le])
    (sub_pos.mpr hv)
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [A.cutoff.read_axis, axis_inversion_norm_sq, A.core_radius_sq _ hu]
  change 1 / (v ^ 2 + a ^ 2) < 1 / (u ^ 2 + A.radius ^ 2)
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith only [hdiff, hstrict, hsq, sq_abs v]

private theorem radialCutoff_le_one (s : ℝ) : A.radialCutoff s ≤ 1 := by
  have hr := A.radius_pos
  let g := radiusBump (1 / A.radius ^ 2) (by positivity)
  exact (mul_le_of_le_one_left g.nonneg (Real.smoothTransition.le_one _)).trans g.le_one

/-- Neither joining arc meets the projected core at the front quarter
turn. The shear separates the branches on the actual spherical strand
across the boundary of the straight core (MWW (3.1), l.916–918). -/
private theorem front_quarter_core_ne_join {u v : ℝ}
    (hu : |u| ≤ A.outer / 2) (hv : A.outer / 2 < |v|) :
    A.shearedProjection (1 / 4) u ≠ A.shearedProjection (1 / 4) v := by
  let t : ℝ := 1 / 4
  let q (w : ℝ) := A.cutoff.read A.radius t (WithLp.toLp 2 ![w, 0, 0])
  let a (w : ℝ) := A.cutoff.χ (WithLp.toLp 2 ![w, 0, 0]) * A.radius
  have ha (w : ℝ) : 0 ≤ a w := mul_nonneg (A.cutoff.nonneg _) A.radius_pos.le
  have hangle : 2 * Real.pi * t = Real.pi / 2 := by dsimp [t]; ring
  have hx (w : ℝ) : q w 0 = 0 := by
    simp [q, A.cutoff.read_axis, meridianRead_straight, meridianArc, hangle]
  have hy (w : ℝ) : q w 1 = w / (w ^ 2 + a w ^ 2) := by
    simp [q, A.cutoff.read_axis, meridianRead_straight, meridianArc, a]
  have hd (w : ℝ) : 0 ≤ q w 2 := by
    simpa [q, A.cutoff.read_axis, meridianRead_straight, meridianArc, hangle, a] using
      (div_nonneg (ha w) (by positivity) : 0 ≤ a w / (w ^ 2 + a w ^ 2))
  have hw : A.shearCoefficient t ≠ 0 := by
    have ht : quarterCutoff t = 1 := quarterCutoff_eq_one _ (by norm_num [t])
    simpa [shearCoefficient, ht, hangle] using A.shearAmplitude_pos.ne'
  intro h
  change A.shearedProjection t u = A.shearedProjection t v at h
  simp only [shearedProjection, shearedRead, A.shear_coordinates, Prod.mk.injEq] at h
  have hm : q u 1 = q v 1 := h.2
  have hyne : q v 1 ≠ 0 := by
    rw [hy]
    have hv₀ := abs_pos.mp ((half_pos A.outer_pos).trans hv)
    exact div_ne_zero hv₀
      (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv₀) (sq_nonneg _)))
  have hnorm : ‖q v‖ < ‖q u‖ := A.norm_read_join_lt_core _ hu hv
  have hdepth : q v 2 < q u 2 :=
    (sq_lt_sq₀ (hd v) (hd u)).mp (depth_sq_lt_of_norm_lt hnorm ((hx v).trans (hx u).symm) hm.symm)
  have hx' := h.1
  change q u 0 + A.shearCoefficient t * A.radialCutoff (‖q u‖ ^ 2) * q u 1 * q u 2 =
    q v 0 + A.shearCoefficient t * A.radialCutoff (‖q v‖ ^ 2) * q v 1 * q v 2 at hx'
  have hc : A.radialCutoff (‖q u‖ ^ 2) = 1 := A.core_radialCutoff _ hu
  rw [hx, hx, zero_add, zero_add, hc, mul_one, hm] at hx'
  have he : q u 2 = A.radialCutoff (‖q v‖ ^ 2) * q v 2 := by
    apply mul_left_cancel₀ (mul_ne_zero hw hyne)
    linear_combination hx'
  exact (ne_of_gt ((mul_le_of_le_one_left (hd v) (A.radialCutoff_le_one _)).trans_lt hdepth)) he

private def frontQuarterPoint (u : ℝ) : E3 :=
  A.cutoff.read A.radius (1 / 4) (WithLp.toLp 2 ![u, 0, 0])

private theorem frontQuarterPoint_eq (u : ℝ) :
    let a := A.axisRadius u
    A.frontQuarterPoint u = WithLp.toLp 2 ![0, u / (u ^ 2 + a ^ 2), a / (u ^ 2 + a ^ 2)] := by
  dsimp only
  rw [frontQuarterPoint, A.cutoff.read_axis, meridianRead_straight]
  simp only [meridianArc, axisRadius, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, zero_div, mul_one]

private theorem frontQuarterPoint_norm_sq (u : ℝ) :
    ‖A.frontQuarterPoint u‖ ^ 2 = 1 / (u ^ 2 + A.axisRadius u ^ 2) := by
  rw [frontQuarterPoint, A.cutoff.read_axis, axis_inversion_norm_sq]
  rfl

private theorem frontQuarterPoint_radialCutoff {u : ℝ} (hu : A.outer / 2 < |u|) :
    A.radialCutoff (‖A.frontQuarterPoint u‖ ^ 2) =
      A.innerRadialCutoff (‖A.frontQuarterPoint u‖ ^ 2) := by
  have hr := A.radius_pos
  have habs : A.radius ≤ |u| := by linarith [A.radius_le]
  have hsq : A.radius ^ 2 ≤ u ^ 2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ hr.le habs 2
  have h : ‖A.frontQuarterPoint u‖ ^ 2 ≤ 1 / A.radius ^ 2 := by
    rw [A.frontQuarterPoint_norm_sq]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hr)
      (hsq.trans (le_add_of_nonneg_right (sq_nonneg _)))
  simp only [radialCutoff, radiusBump_one (by positivity) (sq_nonneg _) h, mul_one]

private theorem join_abs_sub_eq {u v a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (huv : |u| < |v|) (he : u / a = v / b) :
    |u - v| = |v| - |u| := by
  by_cases hu : 0 ≤ u
  · have hv : 0 ≤ v := by
      by_contra! h
      exact (div_neg_of_neg_of_pos h hb).not_ge (he ▸ div_nonneg hu ha.le)
    rw [abs_of_nonneg hu, abs_of_nonneg hv] at huv ⊢
    rw [abs_of_neg (sub_neg.mpr huv), neg_sub]
  · have hv : v < 0 := by
      by_contra! h
      exact (div_neg_of_neg_of_pos (lt_of_not_ge hu) ha).not_ge (he.symm ▸ div_nonneg h hb.le)
    rw [abs_of_neg (lt_of_not_ge hu), abs_of_neg hv] at huv ⊢
    rw [abs_of_pos (by linarith), neg_sub_neg]

private theorem join_abs_gt_of_innerRadialCutoff_zero {u : ℝ}
    (hu : A.outer / 2 < |u|) (hu' : |u| ≤ A.outer)
    (h : A.innerRadialCutoff (‖A.frontQuarterPoint u‖ ^ 2) = 0) : 3 * A.outer / 4 < |u| := by
  have hρ := A.outer_pos
  have htrans := Real.smoothTransition.zero_iff_nonpos.mp h
  change (2 * A.outer ^ 2 / 3) * ‖A.frontQuarterPoint u‖ ^ 2 - 1 ≤ 0 at htrans
  have hu₀ := abs_pos.mp ((half_pos hρ).trans hu)
  have hDpos : 0 < u ^ 2 + A.axisRadius u ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu₀) (sq_nonneg _)
  have hlarge : 2 * A.outer ^ 2 ≤ 3 * (u ^ 2 + A.axisRadius u ^ 2) := by
    rw [A.frontQuarterPoint_norm_sq, mul_one_div, sub_nonpos,
      div_le_iff₀ hDpos, one_mul, div_le_iff₀ (by norm_num : 0 < (3 : ℝ))] at htrans
    linarith
  by_contra! hf
  have hbound := pow_le_pow_left₀ (A.axisRadius_nonneg _) (A.join_cutoff_upper hu') 2
  have hprod := mul_nonneg (sub_nonneg.mpr hf)
    (show 0 ≤ 2 * (|u| + 3 * A.outer / 4 - A.outer) by linarith)
  nlinarith only [hlarge, hprod, hbound, sq_abs u, sq_pos_of_pos hρ]

/-- At the front quarter turn, two distinct points on the joining arcs
have different projections. In the part fixed by the radial cutoff, the
vertical coordinate separates the points (MWW (3.1), l.916–918). -/
private theorem front_quarter_distinct_joins {u v : ℝ}
    (hu : A.outer / 2 < |u|) (hv : |u| < |v|) (hv' : |v| ≤ A.outer) :
    A.shearedProjection (1 / 4) u ≠ A.shearedProjection (1 / 4) v := by
  let a := A.axisRadius u
  let b := A.axisRadius v
  let U := |u|
  let V := |v|
  let D := u ^ 2 + a ^ 2
  let E := v ^ 2 + b ^ 2
  let q := A.frontQuarterPoint u
  let s := A.frontQuarterPoint v
  have hρ := A.outer_pos
  have hU : 0 < U := (half_pos hρ).trans hu
  have hV : 0 < V := hU.trans hv
  have hD : 0 < D := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_pos.mp hU)) (sq_nonneg _)
  have hE : 0 < E := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (abs_pos.mp hV)) (sq_nonneg _)
  have ha : 0 ≤ a := A.axisRadius_nonneg _
  have hb : 0 ≤ b := A.axisRadius_nonneg _
  have hq : q = WithLp.toLp 2 ![0, u / D, a / D] := A.frontQuarterPoint_eq u
  have hs : s = WithLp.toLp 2 ![0, v / E, b / E] := A.frontQuarterPoint_eq v
  intro h
  have hqxy := A.shear_coordinates (1 / 4) q
  have hsxy := A.shear_coordinates (1 / 4) s
  change (((A.shear (1 / 4, q)).2) 0, ((A.shear (1 / 4, q)).2) 1) =
    (((A.shear (1 / 4, s)).2) 0, ((A.shear (1 / 4, s)).2) 1) at h
  rw [hqxy, hsxy, Prod.mk.injEq] at h
  have hy : u / D = v / E := by simpa [hq, hs] using h.2
  have hdif : a - b ≤ V - U :=
    (le_abs_self _).trans ((A.axisRadius_lipschitz u v).trans_eq (join_abs_sub_eq hD hE hv hy))
  have hdu : a ≤ A.outer - U := A.join_cutoff_upper (hv.le.trans hv')
  have hdv : b ≤ A.outer - V := A.join_cutoff_upper hv'
  have hδ : 0 < V - U := sub_pos.mpr hv
  have hprod := mul_le_mul_of_nonneg_right hdif (add_nonneg ha hb)
  have hsq : D < E := by
    have hgap : 0 < V + U - (a + b) := by linarith [show A.outer / 2 < U from hu]
    dsimp only [D, E]
    nlinarith only [mul_pos hδ hgap, hprod, show U ^ 2 = u ^ 2 from sq_abs u,
      show V ^ 2 = v ^ 2 from sq_abs v]
  have hn : ‖s‖ ^ 2 < ‖q‖ ^ 2 := by
    change ‖A.frontQuarterPoint v‖ ^ 2 < ‖A.frontQuarterPoint u‖ ^ 2
    rw [A.frontQuarterPoint_norm_sq, A.frontQuarterPoint_norm_sq]
    exact one_div_lt_one_div_of_lt hD hsq
  have hcoef : A.shearCoefficient (1 / 4) ≠ 0 := by
    have ht : quarterCutoff (1 / 4) = 1 := quarterCutoff_eq_one _ (by norm_num)
    simpa only [shearCoefficient, ht, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
      Real.sin_pi_div_two, mul_one] using A.shearAmplitude_pos.ne'
  have hne : v / E ≠ 0 := div_ne_zero (abs_pos.mp hV) hE.ne'
  have hx : A.innerRadialCutoff (‖q‖ ^ 2) * (a / D) =
      A.innerRadialCutoff (‖s‖ ^ 2) * (b / E) := by
    apply mul_left_cancel₀ (mul_ne_zero hcoef hne)
    have hx := h.1
    simp only [Matrix.cons_val_zero] at hx
    change q 0 + A.shearCoefficient (1 / 4) * A.radialCutoff (‖q‖ ^ 2) * q 1 * q 2 =
      s 0 + A.shearCoefficient (1 / 4) * A.radialCutoff (‖s‖ ^ 2) * s 1 * s 2 at hx
    rw [show A.radialCutoff (‖q‖ ^ 2) = A.innerRadialCutoff (‖q‖ ^ 2) from
      A.frontQuarterPoint_radialCutoff hu,
      show A.radialCutoff (‖s‖ ^ 2) = A.innerRadialCutoff (‖s‖ ^ 2) from
        A.frontQuarterPoint_radialCutoff (hu.trans hv)] at hx
    have hx' : A.shearCoefficient (1 / 4) * A.innerRadialCutoff (‖q‖ ^ 2) * (v / E) * (a / D) =
        A.shearCoefficient (1 / 4) * A.innerRadialCutoff (‖s‖ ^ 2) * (v / E) * (b / E) := by
      convert hx using 1 <;> simp [hq, hs, hy]
    linear_combination hx'
  have hz : A.innerRadialCutoff (‖q‖ ^ 2) = 0 := by
    have hdepth : b / E < a / D := by
      have hn' := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn
      have hdepth := depth_sq_lt_of_norm_lt hn'
        (by simp [hs, hq]) (by simpa [hs, hq] using hy.symm)
      apply (sq_lt_sq₀ (div_nonneg hb hE.le) (div_nonneg ha hD.le)).mp
      simpa [hs, hq] using hdepth
    apply le_antisymm _ (Real.smoothTransition.nonneg _)
    by_contra! hpos
    have hle := mul_le_mul_of_nonneg_right (A.innerRadialCutoff_mono hn.le) (div_nonneg hb hE.le)
    exact (hle.trans_lt (mul_lt_mul_of_pos_left hdepth hpos)).ne hx.symm
  have hlarge : 3 * A.outer / 4 < U :=
    A.join_abs_gt_of_innerRadialCutoff_zero hu (hv.le.trans hv') hz
  have haSq := pow_le_pow_left₀ ha (show a ≤ A.outer / 4 by linarith) 2
  have hab : a + b ≤ A.outer / 2 := by linarith
  have hUV := mul_le_mul (show 3 * A.outer / 4 ≤ U by linarith)
    (show A.outer / 4 ≤ V - A.outer / 2 by linarith) (by positivity) hU.le
  have hcoeff : 0 < U * V - a ^ 2 - U * (a + b) := by
    nlinarith only [haSq, hUV, mul_le_mul_of_nonneg_left hab hU.le, sq_pos_of_pos hρ]
  have he : U / D = V / E := by
    simpa only [abs_div, abs_of_pos hD, abs_of_pos hE] using congrArg abs hy
  have hcross := (div_eq_div_iff hD.ne' hE.ne').mp he
  dsimp only [D, E] at hcross
  rw [← show U ^ 2 = u ^ 2 from sq_abs u, ← show V ^ 2 = v ^ 2 from sq_abs v] at hcross
  have hf : (V - U) * (U * V - a ^ 2) = U * ((a - b) * (a + b)) := by
    linear_combination hcross
  nlinarith only [hf, mul_pos hδ hcoeff, mul_le_mul_of_nonneg_left hprod hU.le]

private theorem frontQuarter_vertical (u : ℝ) :
    (A.shearedProjection (1 / 4) u).2 = u / (u ^ 2 + A.axisRadius u ^ 2) := by
  rw [shearedProjection, shearedRead, A.shear_coordinates]
  exact congrArg (fun z : E3 => z 1) (A.frontQuarterPoint_eq u)

private theorem front_quarter_injOn_moving :
    InjOn (A.shearedProjection (1 / 4)) (Icc (-A.outer) A.outer) := by
  intro u hu v hv he
  have hu' := abs_le.mpr hu
  have hv' := abs_le.mpr hv
  by_cases hc : |u| ≤ A.outer / 2
  · by_cases hd : |v| ≤ A.outer / 2
    · exact A.quarter_injOn_core (Or.inl rfl) (abs_le.mp hc) (abs_le.mp hd) he
    · exact False.elim (A.front_quarter_core_ne_join hc (lt_of_not_ge hd) he)
  · by_cases hd : |v| ≤ A.outer / 2
    · exact False.elim (A.front_quarter_core_ne_join hd (lt_of_not_ge hc) he.symm)
    · rcases lt_trichotomy |u| |v| with huv | huv | huv
      · exact False.elim (A.front_quarter_distinct_joins (lt_of_not_ge hc) huv hv' he)
      · have hp : u ≠ 0 :=
          abs_pos.mp ((half_pos A.outer_pos).trans (lt_of_not_ge hc))
        rcases abs_eq_abs.mp huv with h | h
        · exact h
        · have he' := congrArg Prod.snd he
          rw [A.frontQuarter_vertical, A.frontQuarter_vertical, h] at he'
          have hDu : 0 < (-v) ^ 2 + A.axisRadius (-v) ^ 2 :=
            add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (h ▸ hp)) (sq_nonneg _)
          have hv₀ : v ≠ 0 := fun hn => hp (by simp [h, hn])
          have hDv : 0 < v ^ 2 + A.axisRadius v ^ 2 :=
            add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hv₀) (sq_nonneg _)
          obtain hn | hn := lt_or_gt_of_ne hv₀
          · exact False.elim ((div_pos (neg_pos.mpr hn) hDu).not_ge
              (he'.symm ▸ (div_neg_of_neg_of_pos hn hDv).le))
          · exact False.elim ((div_pos hn hDv).not_ge
              (he' ▸ (div_neg_of_neg_of_pos (neg_lt_zero.mpr hn) hDu).le))
      · exact False.elim (A.front_quarter_distinct_joins (lt_of_not_ge hd) huv hu' he.symm)

/-- At either quarter turn, the perturbed planar projection is injective
on the moving strand, including both joining arcs up to their stationary
ends. Together with `shearedTrace_joining_point`, this resolves the actual
doubled interval in the spherical meridional cylinder (MWW (3.1),
l.916–918 and l.1089–1095). -/
theorem quarter_injOn_moving {t : ℝ} (ht : t = 1 / 4 ∨ t = 3 / 4) :
    InjOn (A.shearedProjection t) (Icc (-A.outer) A.outer) := by
  rcases ht with rfl | rfl
  · exact A.front_quarter_injOn_moving
  · intro u hu v hv he
    have ht : (3 / 4 : ℝ) = 1 - 1 / 4 := by norm_num
    rw [ht, shearedProjection, A.shearedRead_axis_reflect, shearedProjection,
      A.shearedRead_axis_reflect] at he
    exact A.front_quarter_injOn_moving hu hv he

end SphericalMeridianChart.MeridianSweep
end ExoticS4.Movie
