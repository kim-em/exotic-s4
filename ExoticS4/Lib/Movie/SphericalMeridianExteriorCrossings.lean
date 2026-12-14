/- Crossings with the stationary exterior of the meridional cylinder (MWW (3.1)). -/
module

public import ExoticS4.Lib.Movie.SphericalMeridianReidemeisterOne

/-!
# Crossings with the stationary exterior

The whole projected exterior disk is swept by the central arc. Its second
coordinate specifies the material point, and its first coordinate specifies
the time in the interior of the constant part of the time cutoff.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SphericalMeridianChart.MeridianSweep

open Set PolePlacement
open scoped Real

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {L : FramedLink} {p : LinkPole L} {x : p.support}
  {C : SphericalMeridianChart p x} (A : C.MeridianSweep)

private theorem abs_coordinates_le {X Y R : ℝ} (hR : 0 ≤ R)
    (h : X ^ 2 + Y ^ 2 ≤ R ^ 2) : |X| ≤ R ∧ |Y| ≤ R :=
  ⟨(sq_le_sq₀ (abs_nonneg _) hR).mp (by rw [sq_abs]; nlinarith [sq_nonneg Y]),
   (sq_le_sq₀ (abs_nonneg _) hR).mp (by rw [sq_abs]; nlinarith [sq_nonneg X])⟩

private theorem weighted_coordinates_le {X Y R : ℝ} (hR : 0 ≤ R)
    (h : X ^ 2 + Y ^ 2 ≤ R ^ 2) : 5 / 4 * |X| + 1 / 2 * |Y| ≤ 3 / 2 * R :=
  (sq_le_sq₀ (by positivity) (by positivity)).mp (by
    nlinarith only [h, sq_abs X, sq_abs Y, sq_nonneg (2 * |X| - 5 * |Y|), sq_nonneg R])

private theorem central_parameter_bound {u Y : ℝ} (hu : |u| < A.radius)
    (hY : |Y| ≤ 1 / A.outer) (he : u / (u ^ 2 + A.radius ^ 2) = Y) :
    |u| ≤ A.radius / 2 :=
  have hd : 0 < u ^ 2 + A.radius ^ 2 := by have := A.radius_pos; positivity
  have hu2 : u ^ 2 ≤ A.radius ^ 2 :=
    by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) A.radius_pos.le).mpr hu.le
  have h₁ : |u| * A.outer ≤ u ^ 2 + A.radius ^ 2 := by
    rw [← he, abs_div, abs_of_pos hd, div_le_div_iff₀ hd A.outer_pos, one_mul] at hY
    exact hY
  have h₂ : 2 * A.radius ^ 2 ≤ (A.radius / 2) * A.outer :=
    by nlinarith only [mul_le_mul_of_nonneg_right A.radius_le A.radius_pos.le]
  le_of_mul_le_mul_right (h₁.trans ((by linarith : _ ≤ 2 * A.radius ^ 2).trans h₂)) A.outer_pos

private theorem scaled_coordinates_le {u X Y : ℝ} (hu : |u| < A.radius)
    (he : u / (u ^ 2 + A.radius ^ 2) = Y) (h : X ^ 2 + Y ^ 2 ≤ (1 / A.outer) ^ 2) :
    |(u ^ 2 + A.radius ^ 2) / A.radius * X| + A.shearAmplitude * |Y| ≤ 3 / 8 :=
  have hr := A.radius_pos
  have hR : 0 ≤ 1 / A.outer := by positivity [A.outer_pos]
  have hu' := A.central_parameter_bound hu (abs_coordinates_le hR h).2 he
  have hu2 : u ^ 2 ≤ (A.radius / 2) ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hu'
  have hd : (u ^ 2 + A.radius ^ 2) / A.radius ≤ A.radius * (5 / 4) :=
    (div_le_iff₀ hr).mpr (by nlinarith only [hu2])
  have hb : (u ^ 2 + A.radius ^ 2) / A.radius * |X| + A.shearAmplitude * |Y| ≤
      A.radius * (5 / 4 * |X| + 1 / 2 * |Y|) :=
    calc
      _ ≤ A.radius * (5 / 4) * |X| + (A.radius / 2) * |Y| :=
        add_le_add (mul_le_mul_of_nonneg_right hd (abs_nonneg _))
          (mul_le_mul_of_nonneg_right A.shearAmplitude_le (abs_nonneg _))
      _ = _ := by ring
  have hlast : A.radius * (3 / 2 * (1 / A.outer)) ≤ 3 / 8 :=
    calc
      _ = (3 / 2) * (A.radius / A.outer) := by ring
      _ ≤ (3 / 2) * (1 / 4) := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ A.outer_pos).mpr (by linarith only [A.radius_le])) (by norm_num)
      _ = _ := by norm_num
  (by rw [abs_mul, abs_of_pos (by positivity : 0 < (u ^ 2 + A.radius ^ 2) / A.radius)];
      exact hb.trans ((mul_le_mul_of_nonneg_left (weighted_coordinates_le hR h) hr.le).trans hlast))

private theorem mem_plateau_of_abs_cos_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (h : |Real.cos (2 * π * t)| ≤ 3 / 8) : t ∈ Ioo (3 / 16) (5 / 16) := by
  constructor <;> by_contra! he
  · have hc := strictAntiOn_cos_height.antitoneOn ht
      (by norm_num : (3 / 16 : ℝ) ∈ Icc 0 (1 / 2)) he
    linarith only [hc, (abs_le.mp h).2, cos_at_plateau_start]
  · have hc := strictAntiOn_cos_height.antitoneOn
      (by norm_num : (5 / 16 : ℝ) ∈ Icc 0 (1 / 2)) ht he
    linarith only [hc, (abs_le.mp h).1, cos_at_plateau_end]

private def plateauHorizontal (b t : ℝ) : ℝ :=
  Real.cos (2 * π * t) + b * Real.sin (2 * π * t) ^ 2

private theorem plateauHorizontal_strictAntiOn {b : ℝ} (hb : |b| ≤ 3 / 8) :
    StrictAntiOn (plateauHorizontal b) (Icc 0 (1 / 2)) := by
  intro s hs t ht hst
  have hco := strictAntiOn_cos_height hs ht hst
  have hb' : |b * (Real.cos (2 * π * s) + Real.cos (2 * π * t))| ≤ 3 / 4 := by
    rw [abs_mul]
    have hsum : |Real.cos (2 * π * s) + Real.cos (2 * π * t)| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith only [(Real.abs_cos_le_one (2 * π * s)),
          (Real.abs_cos_le_one (2 * π * t))])
    exact (mul_le_mul hb hsum (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hpos := mul_pos (sub_pos.mpr hco) (show 0 <
      1 - b * (Real.cos (2 * π * s) + Real.cos (2 * π * t)) from
    by linarith only [(abs_le.mp hb').2])
  unfold plateauHorizontal
  linear_combination hpos + b * Real.sin_sq_add_cos_sq (2 * π * t) -
    b * Real.sin_sq_add_cos_sq (2 * π * s)

private theorem exists_plateau_height {a b : ℝ} (h : |a| + |b| ≤ 3 / 8) :
    ∃ t ∈ Ioo (3 / 16 : ℝ) (5 / 16), plateauHorizontal b t = a :=
  have hdiff (t : ℝ) : |b * Real.sin (2 * π * t) ^ 2| ≤ |b| :=
    calc
      _ = |b| * Real.sin (2 * π * t) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin (2 * π * t)))]
      _ ≤ |b| := mul_le_of_le_one_right (abs_nonneg _)
        (by nlinarith only [Real.sin_sq_add_cos_sq (2 * π * t), sq_nonneg (Real.cos (2 * π * t))])
  have hh : a < plateauHorizontal b (3 / 16) := by
    unfold plateauHorizontal
    linarith only [cos_at_plateau_start, (abs_le.mp (hdiff (3 / 16))).1, le_abs_self a, h]
  have hl : plateauHorizontal b (5 / 16) < a := by
    unfold plateauHorizontal
    linarith only [cos_at_plateau_end, (abs_le.mp (hdiff (5 / 16))).2, neg_le_abs a, h]
  have hc : Continuous (plateauHorizontal b) := by unfold plateauHorizontal; fun_prop
  intermediate_value_Ioo' (by norm_num) hc.continuousOn ⟨hl, hh⟩

private theorem normalized_horizontal {u X Y : ℝ} (hu : |u| < A.radius)
    (he : u / (u ^ 2 + A.radius ^ 2) = Y) (t : ℝ) :
    (A.shearedProjection t u).1 = X ↔
      Real.cos (2 * π * t) + (A.shearCoefficient t * Real.sin (2 * π * t)) * Y =
        (u ^ 2 + A.radius ^ 2) / A.radius * X := by
  have hr := A.radius_pos
  have hc : |u| ≤ A.outer / 2 := by linarith [A.radius_le]
  rw [A.shearedProjection_core t hc, meridianProjection_eq_coords, he, Prod.fst,
    div_eq_iff (show u ^ 2 + A.radius ^ 2 ≠ 0 by positivity)]
  constructor <;> intro h <;> field_simp [hr.ne'] at * <;> linear_combination h

/-- Each point of the projected exterior disk is met at a unique height
in the front transfer, for the central parameter with its second
coordinate. The contact occurs strictly inside the constant part of the
time cutoff (MWW (3.1), l.433–437). -/
theorem exists_front_crossing_height {u X Y : ℝ} (hu : |u| < A.radius)
    (he : u / (u ^ 2 + A.radius ^ 2) = Y) (h : X ^ 2 + Y ^ 2 ≤ (1 / A.outer) ^ 2) :
    ∃ t ∈ Ioo (3 / 16 : ℝ) (5 / 16), ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      (A.shearedProjection s u).1 = X ↔ s = t := by
  let a := (u ^ 2 + A.radius ^ 2) / A.radius * X
  let b := A.shearAmplitude * Y
  have hb : |b| = A.shearAmplitude * |Y| := by
    dsimp only [b]
    rw [abs_mul, abs_of_pos A.shearAmplitude_pos]
  have hab : |a| + |b| ≤ 3 / 8 := hb ▸ A.scaled_coordinates_le hu he h
  have in_front {t : ℝ} (ht : t ∈ Ioo (3 / 16 : ℝ) (5 / 16)) :
      t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have plateau_iff {t : ℝ} (ht : t ∈ Ioo (3 / 16 : ℝ) (5 / 16)) :
      (A.shearedProjection t u).1 = X ↔ plateauHorizontal b t = a := by
    have ht' : |t - 1 / 4| ≤ 1 / 16 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [A.normalized_horizontal hu he, A.shearCoefficient_eq_of_abs_le ht', plateauHorizontal]
    rw [show A.shearAmplitude * Real.sin (2 * π * t) * Real.sin (2 * π * t) * Y =
      b * Real.sin (2 * π * t) ^ 2 by dsimp only [b]; ring]
  obtain ⟨t, ht, htEq⟩ := exists_plateau_height hab
  refine ⟨t, ht, fun s hs => ⟨?_, ?_⟩⟩
  swap
  · rintro rfl
    exact (plateau_iff ht).mpr htEq
  intro hsEq
  have hn := (A.normalized_horizontal hu he s).mp hsEq
  have hB := A.shearCoefficient_mul_sin_mem_Icc hs
  have hcos : |Real.cos (2 * π * s)| ≤ 3 / 8 := calc
    _ = |a - (A.shearCoefficient s * Real.sin (2 * π * s)) * Y| :=
      congrArg abs (eq_sub_of_add_eq hn)
    _ ≤ |a| + (A.shearCoefficient s * Real.sin (2 * π * s)) * |Y| := by
      simpa only [abs_mul, abs_of_nonneg hB.1] using
        abs_sub a ((A.shearCoefficient s * Real.sin (2 * π * s)) * Y)
    _ ≤ |a| + |b| := hb.symm ▸ add_le_add_right (mul_le_mul_of_nonneg_right hB.2 (abs_nonneg _)) _
    _ ≤ _ := hab
  have hsPlateau := mem_plateau_of_abs_cos_le hs hcos
  exact (plateauHorizontal_strictAntiOn (show |b| ≤ 3 / 8 by linarith [abs_nonneg a])).injOn
    hs (in_front ht) (((plateau_iff hsPlateau).mp hsEq).trans htEq.symm)

private theorem meridianRead_exterior_planar_bound {z : E3} (hz : A.outer ≤ ‖z‖) :
    let q := meridianRead 0 0 z
    q 0 ^ 2 + q 1 ^ 2 ≤ (1 / A.outer) ^ 2 := by
  intro q
  have hnorm : ‖q‖ ^ 2 ≤ (1 / A.outer) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (A.meridianRead_exterior_bound hz) 2
  have he : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  exact le_trans (by rw [he]; linarith only [sq_nonneg (q 2)]) hnorm

/-- For each stationary exterior point there is exactly one contact
with an interior point of the moving strand in either transfer. The
material parameter and time agree for the front and the back when the
back transfer is run from right to left (MWW (3.1), l.433–437). -/
theorem stationary_exterior_crossing {z : E3} (hz : A.outer ≤ ‖z‖) :
    ∃ t ∈ Ioo (3 / 16 : ℝ) (5 / 16), ∃ u : ℝ, |u| < A.radius ∧
      ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ v : ℝ, |v| < A.outer →
        let q := meridianRead 0 0 z
        (A.shearedProjection s v = (q 0, q 1) ↔ s = t ∧ v = u) ∧
        (A.shearedProjection (1 - s) v = (q 0, q 1) ↔ s = t ∧ v = u) := by
  let q := meridianRead 0 0 z
  have hball : q 0 ^ 2 + q 1 ^ 2 ≤ (1 / A.outer) ^ 2 :=
    A.meridianRead_exterior_planar_bound hz
  obtain ⟨u, ⟨hu, huY⟩, huUnique⟩ := A.existsUnique_central_parameter
    (abs_coordinates_le (by positivity [A.outer_pos]) hball).2
  have formulaY {v : ℝ} (hv : |v| < A.radius) (s : ℝ) :
      (A.shearedProjection s v).2 = v / (v ^ 2 + A.radius ^ 2) := by
    rw [A.shearedProjection_core s (by linarith [A.radius_le, A.outer_pos]),
      meridianProjection_eq_coords]
  have huY' := (formulaY hu 0).symm.trans (huY 0)
  obtain ⟨t, ht, htX⟩ := A.exists_front_crossing_height hu huY' hball
  refine ⟨t, ht, u, hu, fun s hs v hv => ?_⟩
  have hfront : A.shearedProjection s v = (q 0, q 1) ↔ s = t ∧ v = u := by
    constructor
    · intro he
      have hY : (A.shearedProjection s v).2 = q 1 := congrArg Prod.snd he
      have hv' : |v| < A.radius := A.abs_lt_radius_of_matches_exterior hv hz
        (hY.trans (congrArg (fun y : E3 => y 1) (A.sheared_stationary_exterior s hz).1).symm)
      have hEq : v = u := huUnique v ⟨hv', fun s' =>
        (formulaY hv' s').trans ((formulaY hv' s).symm.trans hY)⟩
      subst v
      exact ⟨(htX s hs).mp (congrArg Prod.fst he), rfl⟩
    · rintro ⟨hst, rfl⟩
      exact Prod.ext ((htX s hs).mpr hst) (huY s)
  refine ⟨hfront, ?_⟩
  rw [A.shearedProjection_reflect]
  exact hfront

end ExoticS4.Movie.SphericalMeridianChart.MeridianSweep
