module

public import ExoticS4.Lib.Gl2.Blanchet.RadialMatching

/-!
# Smooth isotopy from matching chords to radial endpoint modifications

The radial disk-web realizations for BHPW l.597–620 and F l.1213–1219
are connected to the original chords by smooth families of embedded arcs.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open Set Function Topology
open scoped Manifold ContDiff

namespace RadialChord

/-- Coordinates for the modified chord in its two endpoint vectors
(BHPW l.597–620). -/
def coordinatesOf (f : ℝ → ℝ) (t : ℝ) : ℝ × ℝ := (f (1 - t), f t)

/-- A global smooth change of coordinates extending the initial graph
of the modified chord (BHPW l.597–620). -/
def initialGraphOf (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun := fun z => (1 - z.1, z.2 + f z.1)
  invFun := fun z => (1 - z.1, z.2 - f (1 - z.1))
  left_inv := fun z => by simp
  right_inv := fun z => by simp
  contMDiff_toFun := ((contDiff_const.sub contDiff_fst).prodMk
    (contDiff_snd.add (hf.comp contDiff_fst))).contMDiff
  contMDiff_invFun := ((contDiff_const.sub contDiff_fst).prodMk
    (contDiff_snd.sub (hf.comp
      (contDiff_const.sub contDiff_fst)))).contMDiff

/-- A global smooth change of coordinates extending the terminal graph
of the modified chord (BHPW l.597–620). -/
def finalGraphOf (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun := fun z => (z.2 + f (1 - z.1), z.1)
  invFun := fun z => (z.2, z.1 - f (1 - z.2))
  left_inv := fun z => by simp
  right_inv := fun z => by simp
  contMDiff_toFun := ((contDiff_snd.add (hf.comp
    (contDiff_const.sub contDiff_fst))).prodMk contDiff_fst).contMDiff
  contMDiff_invFun := (contDiff_snd.prodMk (contDiff_fst.sub
    (hf.comp (contDiff_const.sub contDiff_snd)))).contMDiff

/-- Distinct compact parameter values have distinct modified coordinates
for every sufficiently short endpoint modification (BHPW l.597–620). -/
theorem injective_coordinatesOf {δ : ℝ} {f : ℝ → ℝ} (hδ1 : 4 * δ < 1)
    (hbound : ∀ t, 0 ≤ t → f t ≤ t) (heq : ∀ {t}, 2 * δ ≤ t → f t = t) :
    Injective (fun t : unitInterval => coordinatesOf f t) := by
  suffices h : ∀ s t : unitInterval, s < t → coordinatesOf f s ≠ coordinatesOf f t from
    fun s t hst => le_antisymm
      (le_of_not_gt (fun hts => h t s hts hst.symm))
      (le_of_not_gt (fun hst' => h s t hst' hst))
  intro s t hst he
  by_cases hs : 2 * δ ≤ 1 - (s : ℝ)
  · have hc : 1 - (s : ℝ) = f (1 - (t : ℝ)) := by
      simpa only [coordinatesOf, heq hs] using congrArg Prod.fst he
    linarith [hbound _ (sub_nonneg.mpr t.property.2),
      (show (s : ℝ) < t from hst)]
  · have hc : (s : ℝ) = (t : ℝ) := by
      simpa only [coordinatesOf,
        heq (show 2 * δ ≤ (s : ℝ) by linarith),
        heq (show 2 * δ ≤ (t : ℝ) by exact le_trans (by linarith) hst.le)] using
          congrArg Prod.snd he
    linarith [hbound _ (sub_nonneg.mpr t.property.2),
      (show (s : ℝ) < t from hst)]

/-- The compact modified coordinate curve is a smooth immersion also
through its boundary endpoints (BHPW l.597–620). -/
theorem isImmersion_coordinatesOf {δ : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hδ1 : 4 * δ < 1) (heq : ∀ {t}, 2 * δ ≤ t → f t = t) :
    Manifold.IsImmersion (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun t : unitInterval => coordinatesOf f t) := by
  refine TauCeti.isImmersion_iff_forall_isImmersionAt.mpr (fun t => ?_)
  by_cases ht : (t : ℝ) < 1 - 2 * δ
  · refine ((TauCeti.isSmoothEmbedding_diffeomorph_comp
      (MatchingChord.isSmoothEmbedding_intervalAxis ℝ)
      (initialGraphOf f hf)).isImmersion.isImmersionAt t).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_subtypeVal continuous_const).mem_nhds ht] with s hs
    change (1 - (s : ℝ), 0 + f s) =
      (f (1 - (s : ℝ)), f s)
    simp only [zero_add, heq (show 2 * δ ≤ 1 - (s : ℝ) by linarith)]
  · refine ((TauCeti.isSmoothEmbedding_diffeomorph_comp
      (MatchingChord.isSmoothEmbedding_intervalAxis ℝ)
      (finalGraphOf f hf)).isImmersion.isImmersionAt t).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_subtypeVal).mem_nhds
      (show 2 * δ < (t : ℝ) by linarith)] with s hs
    change (0 + f (1 - (s : ℝ)), (s : ℝ)) =
      (f (1 - (s : ℝ)), f s)
    simp only [zero_add, heq hs.le]

/-- The modified compact coordinate curve is a genuine smooth embedding
with boundary (BHPW l.597–620). -/
def coordinateEmbeddingOf {δ : ℝ} {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hδ1 : 4 * δ < 1) (hbound : ∀ t, 0 ≤ t → f t ≤ t)
    (heq : ∀ {t}, 2 * δ ≤ t → f t = t) :
    TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ) ∞ unitInterval (ℝ × ℝ) :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (fun t => coordinatesOf f t)
    ⟨isImmersion_coordinatesOf hf hδ1 heq,
      ((isImmersion_coordinatesOf hf hδ1 heq).contMDiff.continuous).isClosedEmbedding
        (injective_coordinatesOf hδ1 hbound heq) |>.isEmbedding⟩


/-- Linear interpolation between the original and modified chord
coefficients (BHPW l.597–620). -/
def isotopyCoefficient (δ u t : ℝ) : ℝ := (1 - u) * t + u * coefficient δ t

/-- The coefficient interpolation is jointly smooth in time and arc
parameter, before restricting either interval (BHPW l.597–620). -/
theorem contDiff_isotopyCoefficient (δ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => isotopyCoefficient δ p.1 p.2) := by
  exact ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
    (contDiff_fst.mul ((contDiff_coefficient δ).comp contDiff_snd))

/-- Every interpolated coefficient is bounded by its original
nonnegative coordinate (BHPW l.597–620). -/
theorem isotopyCoefficient_le (δ : ℝ) (u : unitInterval) {t : ℝ} (ht : 0 ≤ t) :
    isotopyCoefficient δ u t ≤ t := by
  dsimp [isotopyCoefficient]
  nlinarith [coefficient_le (δ := δ) ht, u.property.1]

/-- Interpolation fixes every coordinate outside the transition interval
(BHPW l.597–620). -/
theorem isotopyCoefficient_eq {δ t : ℝ} (hδ : 0 < δ) (ht : 2 * δ ≤ t) (u : ℝ) :
    isotopyCoefficient δ u t = t := by
  rw [isotopyCoefficient, coefficient_eq hδ ht]
  ring

/-- The interpolated chord has an actual smooth compact embedding at
every time (BHPW l.597–620). -/
def isotopyEmbedding {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1)
    (x y : DiskPlane) (hdet : x 0 * y 1 - x 1 * y 0 ≠ 0) (u : unitInterval) :
    TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞ unitInterval DiskPlane :=
  let hf := (contDiff_isotopyCoefficient δ).comp (contDiff_const.prodMk contDiff_id)
  let C := coordinateEmbeddingOf hf hδ1 (fun _ ht => isotopyCoefficient_le δ u ht)
    (fun {_} ht => isotopyCoefficient_eq hδ ht u)
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (endpointEquiv x y hdet ∘ C)
    ⟨TauCeti.isImmersion_iff_forall_isImmersionAt.mpr (fun t =>
      TauCeti.isImmersionAt_diffeomorph_comp_of_image_range_eq (endpointEquiv x y hdet)
        (by simp) (endpointEquiv x y hdet).toDiffeomorph (by simp)
        (C.isImmersion.isImmersionAt t)),
      (endpointEquiv x y hdet).toHomeomorph.isEmbedding.comp C.isEmbedding⟩

/-- Every point in the smooth isotopy has the explicit endpoint
coordinate formula (BHPW l.597–620). -/
@[simp] theorem isotopyEmbedding_apply {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1)
    (x y : DiskPlane) (hdet : x 0 * y 1 - x 1 * y 0 ≠ 0) (u t : unitInterval) :
    isotopyEmbedding hδ hδ1 x y hdet u t =
      isotopyCoefficient δ u (1 - (t : ℝ)) • x + isotopyCoefficient δ u t • y := by
  simp only [isotopyEmbedding, TauCeti.SmoothEmbedding.ofIsSmoothEmbedding_apply,
    comp_apply, coordinateEmbeddingOf, endpointEquiv_apply, coordinatesOf, id_eq]

/-- The interpolated chord is the straight-line interpolation of the
original chord and its radial modification (BHPW l.597–620). -/
theorem isotopyEmbedding_eq_combo {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1)
    (x y : DiskPlane) (hdet : x 0 * y 1 - x 1 * y 0 ≠ 0) (u t : unitInterval) :
    isotopyEmbedding hδ hδ1 x y hdet u t =
      (1 - (u : ℝ)) • MatchingChord.segmentPoint x y t + (u : ℝ) • curve δ x y t := by
  simp only [isotopyEmbedding_apply, isotopyCoefficient, curve,
    MatchingChord.segmentPoint, add_smul, smul_add, smul_smul]
  abel

/-- The isotopy is jointly smooth on the two compact intervals,
including every time endpoint and arc endpoint (BHPW l.597–620). -/
theorem contMDiff_isotopyEmbedding {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1)
    (x y : DiskPlane) (hdet : x 0 * y 1 - x 1 * y 0 ≠ 0) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, DiskPlane) ∞
      (fun p : unitInterval × unitInterval => isotopyEmbedding hδ hδ1 x y hdet p.1 p.2) := by
  have hu : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun p : unitInterval × unitInterval => (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have ht : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun p : unitInterval × unitInterval => (p.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  simpa only [isotopyEmbedding_apply, Pi.add_def, Pi.smul_def', Function.comp_def] using
    (((contDiff_isotopyCoefficient δ).contMDiff.comp
      (hu.prodMk_space (contMDiff_const.sub ht))).smul contMDiff_const).add
        (((contDiff_isotopyCoefficient δ).contMDiff.comp
          (hu.prodMk_space ht)).smul contMDiff_const)

/-- The interpolation starts at the exact original chord
(BHPW l.597–620). -/
theorem isotopyEmbedding_zero {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1)
    (x y : DiskPlane) (hdet : x 0 * y 1 - x 1 * y 0 ≠ 0) (t : unitInterval) :
    isotopyEmbedding hδ hδ1 x y hdet 0 t = MatchingChord.segmentPoint x y t := by
  simp only [isotopyEmbedding_eq_combo, Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]

/-- The interpolation ends at the exact radial modification
(BHPW l.597–620). -/
theorem isotopyEmbedding_one {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1)
    (x y : DiskPlane) (hdet : x 0 * y 1 - x 1 * y 0 ≠ 0) (t : unitInterval) :
    isotopyEmbedding hδ hδ1 x y hdet 1 t = curve δ x y t := by
  simp only [isotopyEmbedding_eq_combo, Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]

/-- Every intermediate point lies strictly inside the disk when its
arc parameter is interior (BHPW l.597–620). -/
theorem norm_isotopyEmbedding_lt {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1)
    {a b : ℝ} (hab : a < b) (hdet : MatchingChord.point a 0 * MatchingChord.point b 1 -
      MatchingChord.point a 1 * MatchingChord.point b 0 ≠ 0) (u t : unitInterval)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    ‖isotopyEmbedding hδ hδ1 (MatchingChord.point a) (MatchingChord.point b) hdet u t‖ < 1 := by
  rw [isotopyEmbedding_eq_combo]
  exact mem_ball_zero_iff.mp ((convex_ball (0 : DiskPlane) 1)
    (mem_ball_zero_iff.mpr (MatchingChord.norm_segmentPoint_lt hab.ne ht0 ht1))
    (mem_ball_zero_iff.mpr (norm_curve_lt hδ
      (MatchingChord.norm_point a) (MatchingChord.norm_point b)
      (MatchingChord.injective_point.ne hab.ne) ht0 ht1))
    (sub_nonneg.mpr u.property.2) u.property.1 (sub_add_cancel 1 (u : ℝ)))

/-- At every time the interpolated chord stays within the same uniform
displacement bound from its original compact chord (BHPW l.597–620). -/
theorem dist_isotopyEmbedding_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : 4 * δ < 1)
    (x y : DiskPlane) (hdet : x 0 * y 1 - x 1 * y 0 ≠ 0)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (u t : unitInterval) :
    dist (isotopyEmbedding hδ hδ1 x y hdet u t) (MatchingChord.segmentPoint x y t) ≤
      4 * δ := by
  rw [dist_eq_norm, isotopyEmbedding_eq_combo]
  have he : (1 - (u : ℝ)) • MatchingChord.segmentPoint x y t +
      (u : ℝ) • curve δ x y t - MatchingChord.segmentPoint x y t =
        (u : ℝ) • (curve δ x y t - MatchingChord.segmentPoint x y t) := by
    simp only [sub_smul, one_smul, smul_sub]
    abel
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg u.property.1]
  exact (mul_le_mul_of_nonneg_right u.property.2 (norm_nonneg _)).trans
    (by simpa only [one_mul] using norm_curve_sub_segment_le hδ hx hy t)

end RadialChord
namespace RadialMatching

/-- The smoothly moving arc from a matching chord to its radial
modification (BHPW l.597–620). -/
def isotopyArc {m : ℕ} (a : Matching m) (u : unitInterval) (i : Fin m) :
    TauCeti.SmoothEmbedding (𝓡∂ 1) 𝓘(ℝ, DiskPlane) ∞ unitInterval DiskPlane :=
  RadialChord.isotopyEmbedding (width_pos a) (width_small a)
    (MatchingChord.point ((MatchingChord.lower a i).val.val : ℝ))
    (MatchingChord.point ((a.σ (MatchingChord.lower a i)).val : ℝ))
    (RadialChord.determinant_point_pos (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (by exact_mod_cast (MatchingChord.lower a i).property)).ne' u

/-- The family starts at exactly the compact chord, retaining its
parametrization (BHPW l.597–620). -/
theorem isotopyArc_zero {m : ℕ} (a : Matching m) (i : Fin m) (t : unitInterval) :
    isotopyArc a 0 i t = (MatchingChord.realization a).arc i t := by
  simp only [isotopyArc, RadialChord.isotopyEmbedding_zero, MatchingChord.realization,
    MatchingChord.arc_apply, MatchingChord.chord]

/-- The family ends at exactly the radially modified arc
(BHPW l.597–620). -/
theorem isotopyArc_one {m : ℕ} (a : Matching m) (i : Fin m) (t : unitInterval) :
    isotopyArc a 1 i t = (realization a).arc i t := by
  simp only [isotopyArc, RadialChord.isotopyEmbedding_one, realization,
    realizationWithWidth, arc_apply]

/-- The smooth moving arcs have the same displacement bound at every
time (BHPW l.597–620). -/
theorem dist_isotopyArc_le {m : ℕ} (a : Matching m) (u : unitInterval)
    (i : Fin m) (t : unitInterval) :
    dist (isotopyArc a u i t) ((MatchingChord.realization a).arc i t) ≤ 4 * width a := by
  simpa only [isotopyArc, MatchingChord.realization, MatchingChord.arc_apply,
    MatchingChord.chord] using RadialChord.dist_isotopyEmbedding_le
      (width_pos a) (width_small a) _ _ _ (MatchingChord.norm_point _)
        (MatchingChord.norm_point _) u t

/-- Distinct arcs remain disjoint at every time of the simultaneous
smooth isotopy (BHPW l.597–620). -/
theorem pairwise_disjoint_isotopyArc {m : ℕ} (a : Matching m) (u : unitInterval) :
    Pairwise (fun i j => Disjoint (range (isotopyArc a u i)) (range (isotopyArc a u j))) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
  have htri := dist_triangle ((MatchingChord.realization a).arc i s)
    (isotopyArc a u i s) ((MatchingChord.realization a).arc j t)
  linarith [width_separation a, separation_le a i j hij s t,
    (dist_comm ((MatchingChord.realization a).arc i s) (isotopyArc a u i s)).trans_le
      (dist_isotopyArc_le a u i s),
    (show dist (isotopyArc a u i s) ((MatchingChord.realization a).arc j t) ≤ 4 * width a from
      ht ▸ dist_isotopyArc_le a u j t)]

/-- The entire family is smooth in time and arc parameter up to all
four edges of the compact parameter square (BHPW l.597–620). -/
theorem contMDiff_isotopyArc {m : ℕ} (a : Matching m) (i : Fin m) :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, DiskPlane) ∞
      (fun p : unitInterval × unitInterval => isotopyArc a p.1 i p.2) :=
  RadialChord.contMDiff_isotopyEmbedding _ _ _ _ _

/-- The moving arc is the pointwise convex combination of the original
and radial arc, with both endpoint parametrizations retained
(BHPW l.597–620). -/
theorem isotopyArc_eq_combo {m : ℕ} (a : Matching m) (u : unitInterval)
    (i : Fin m) (t : unitInterval) :
    isotopyArc a u i t = (1 - (u : ℝ)) • (MatchingChord.realization a).arc i t +
      (u : ℝ) • (realization a).arc i t := by
  simpa only [isotopyArc, MatchingChord.realization, MatchingChord.arc_apply,
    MatchingChord.chord, realization, realizationWithWidth, arc_apply] using
      RadialChord.isotopyEmbedding_eq_combo (width_pos a) (width_small a) _ _ _ u t

/-- Every point of the disk boundary is fixed by the arc isotopy,
with its original endpoint label (BHPW l.597–600). -/
theorem isotopyArc_endpoint {m : ℕ} (a : Matching m) (u : unitInterval)
    (i : Fin m) (b : Bool) :
    isotopyArc a u i (if b then 1 else 0) = (MatchingChord.realization a).endpoint (i, b) := by
  rw [isotopyArc_eq_combo]
  change (1 - (u : ℝ)) • (MatchingChord.realization a).endpoint (i, b) +
    (u : ℝ) • (realization a).endpoint (i, b) = _
  rw [endpoint_realization, ← add_smul, sub_add_cancel, one_smul]

/-- The simultaneous smooth family of complete embedded disk tangles,
fixing every endpoint throughout (BHPW l.597–620; F l.1213–1219). -/
def isotopyRealization {m : ℕ} (a : Matching m) (u : unitInterval) : EmbeddedBlueTangle m 0 where
  arc := isotopyArc a u
  circles := TauCeti.SmoothLinkEmbedding.empty
  arc_disjoint := pairwise_disjoint_isotopyArc a u
  arc_circle_disjoint := fun _ j => Fin.elim0 j
  arc_interior := fun i t ht0 ht1 =>
    RadialChord.norm_isotopyEmbedding_lt (width_pos a) (width_small a)
      (by exact_mod_cast (MatchingChord.lower a i).property) _ u t ht0 ht1
  arc_boundary := fun i => ⟨by
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        (congrArg norm (isotopyArc_endpoint a u i false)).trans
          ((MatchingChord.realization a).norm_endpoint i false),
    by simpa only [↓reduceIte] using
      (congrArg norm (isotopyArc_endpoint a u i true)).trans
        ((MatchingChord.realization a).norm_endpoint i true)⟩
  circle_interior := fun j => Fin.elim0 j

end RadialMatching
end ExoticS4.Gl2.Blanchet
