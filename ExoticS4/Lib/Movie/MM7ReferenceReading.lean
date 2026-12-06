/- The decorated reference clips of MM7 (F l.596–601; Bar-Natan Fig. 12, l.1298–1319). -/
module

public import ExoticS4.Spikes.T6
public import ExoticS4.Lib.Movie.MM7LocalClips

/-!
# The decorated MM7 reference word

The crossingless reference and the moving word have the same oriented outer
ends. The moving word has a positive curl insertion, a negative curl insertion
in the returning arc, and an antiparallel R2 removal. Changes of the cut
presentation retain their own constructors and their actual stationary
geometric paths. The signed map of the loop is a separate question.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MM7Endpoints

open Gl2.Tangle

/-- The positively and negatively curled local charts are traversed as
insertions, and the facing branches in the bigon are removed. The
stationary recuts use the separate presentation pairs already computed
on the common lifted arc (F l.596–601, Bar-Natan Fig. 12 l.1298–1319). -/
inductive ReferenceClip : Presentation → Presentation → Type
  | positiveCurl : ReferenceClip .initial .firstCurl
  | negativeCurl : ReferenceClip .secondSource .secondTarget
  | removeBigon : ReferenceClip .bigon .finalMatching
  | recut (r : Recut) : ReferenceClip r.source r.target

namespace ReferenceClip

variable {R : Type} [CommRing R] {P : Gl2.Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Framing rule required at the ends of one reference clip. Recuts
preserve the ledger, while an R1 insertion compensates its signed
writhe change (F l.596–598 and 1272–1283). -/
def Framing (ref : ℤ) {p q : Presentation} (clip : ReferenceClip p q) : Type :=
  let D := p.decorated (P := P) (k := k) ref
  let E := q.decorated (P := P) (k := k) ref
  match clip with
  | .positiveCurl => CurlTransport D E .positive .create
  | .negativeCurl => CurlTransport D E .negative .create
  | .removeBigon | .recut _ => BlackboardTransport D E

private theorem writhe_eq (p : Presentation) (ref : ℤ)
    (i : Fin (p.decorated (P := P) (k := k) ref).decoration.components) :
    (p.decorated (P := P) (k := k) ref).ledger.writhe i =
      match p.scene with
      | .strand => 0
      | .curl => 1
      | .bigon => 0 := by
  cases p <;>
    have hi : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0 <;>
    subst i <;> rfl

private theorem correction_eq (p : Presentation) (ref : ℤ)
    (i : Fin (p.decorated (P := P) (k := k) ref).decoration.components) :
    (p.decorated (P := P) (k := k) ref).ledger.correction i =
      ref - (p.decorated (P := P) (k := k) ref).ledger.writhe i := by
  have h := p.total (P := P) (k := k) ref i
  unfold FrameLedger.total at h
  omega

/-- The actual reference templates have the required component transport
and framing correction on all six cut presentations (F l.596–598 and
1272–1283). -/
def framing (ref : ℤ) {p q : Presentation} (clip : ReferenceClip p q) :
    clip.Framing (P := P) (k := k) ref :=
  match clip with
  | .positiveCurl =>
    { component := Equiv.refl (Fin 1)
      boundary := fun _ => rfl
      active := (0 : Fin 1)
      writhe := fun i => by
        have hi : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0
        simp [ite_eq_left hi, writhe_eq, Presentation.scene, CreationDirection.writheChange,
          CrossingSign.value]
      correction := fun i => by
        have hi : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0
        simp [ite_eq_left hi, correction_eq, writhe_eq, Presentation.scene,
          CreationDirection.writheChange, CrossingSign.value] }
  | .negativeCurl =>
    { component := Equiv.refl (Fin 1)
      boundary := fun _ => rfl
      active := (0 : Fin 1)
      writhe := fun i => by
        have hi : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0
        norm_num [ite_eq_left hi, writhe_eq, Presentation.scene, CreationDirection.writheChange,
          CrossingSign.value]
      correction := fun i => by
        have hi : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i 0
        simp [ite_eq_left hi, correction_eq, writhe_eq, Presentation.scene,
          CreationDirection.writheChange, CrossingSign.value] }
  | .removeBigon =>
    { component := Equiv.refl (Fin 1)
      boundary := fun _ => rfl
      writhe := fun _ => by simp [writhe_eq, Presentation.scene]
      correction := fun _ => by simp [correction_eq, writhe_eq, Presentation.scene] }
  | .recut r => r.framing ref

end ReferenceClip

/-- A finite word of reference clips, with identical decorated
presentations on both sides of each join (F l.596–601). -/
inductive ReferenceWord : Presentation → Presentation → Type
  | identity (p : Presentation) : ReferenceWord p p
  | cons {p q r : Presentation} : ReferenceClip p q → ReferenceWord q r → ReferenceWord p r

namespace ReferenceWord

/-- The moving word of the fixed-end reference loop. All three
nontrivial recut programs are retained (F l.596–601; Bar-Natan
Fig. 12 l.1298–1319). -/
def moving : ReferenceWord .initial .initial :=
  .cons .positiveCurl
    (.cons (.recut .e1)
      (.cons .negativeCurl
        (.cons (.recut .e2)
          (.cons .removeBigon
            (.cons (.recut .e3) (.identity .initial))))))

/-- The crossingless side of the reference comparison on the same
oriented and framed ends (F l.596–601). -/
def stationary : ReferenceWord .initial .initial := .identity .initial

end ReferenceWord

section Geometry

open ProjectionBranch HeightGraph

/-- The lifted still of the fixed-collar T6 model, with the same cubic
branch convention and increasing blue depth (F l.596–601). -/
def referenceLift (p : ℝ × ℝ) (u : ℝ) : Ambient :=
  ((T6.horizontal p u, u ^ 2, p.2), u)

/-- On the active central band the fixed-collar MM7 lift at every
reference parameter is the lift used by the elementary local charts
(F l.596–601). -/
theorem referenceLift_core (p : ℝ × ℝ) (u : ℝ) (hu : u ^ 2 ≤ 1) :
    referenceLift p u = HeightGraph.lift MM7.relativeHeight p.1 (p.2, u) := by
  simp only [referenceLift, T6.horizontal, HeightGraph.lift, HeightGraph.projection,
    MM7.relativeHeight_eq _ _ hu, MM7.height, MM7.depthCutoff,
    Real.smoothTransition.one_of_one_le (show 1 ≤ 2 - u ^ 2 by linarith), one_mul]
  congr 2
  ring

/-- The fixed-collar lift passes through the actual signed quadratic R1
model, with the full triangular normal gauge (F l.596–601). -/
theorem referenceR1_chart (s ε t u : ℝ) (he : ε ^ 2 = 1)
    (hscale : 0 < ε * (u ^ 2 - s)) (hcore : u ^ 2 ≤ 1) :
    r1Chart s ε he (referenceLift (s, t) u) =
      HeightGraph.lift (r1Height ε) 0 (t, Real.sqrt (ε * (u ^ 2 - s)) * u) := by
  rw [referenceLift_core _ _ hcore]
  exact r1Chart_lift s ε t u he hscale hcore

/-- The full T6 normal equation is transported through the local R1
coordinates by the same ordered gauge (F l.596–601). -/
theorem referenceR1_normal (s ε : ℝ) (z : Ambient) (he : ε ^ 2 = 1)
    (hscale : 0 < ε * (z.1.2.1 - s)) (hcore : z.2 ^ 2 ≤ 1) :
    HeightGraph.normal (r1Height ε) 0 (r1Coords s ε z) =
      r1NormalGauge s ε z (T6.normal (s, z.1.2.2) z) := by
  rw [T6.normal_core s z hcore]
  exact r1Normal_r1Coords s ε z he hscale hcore

/-- The fixed-collar lift labels the two exact sheets of the tangency
chart by increasing depth, retaining height up to translation
(F l.596–601). -/
theorem referenceR2_charts (s t u : ℝ) (hu : 0 < u) (hcore : u ^ 2 ≤ 1) :
    r2Chart s (referenceLift (s, t) (-u)) =
      (ExceptionalModel.ordinary .r2).sheet 0 (0 : Fin 2) (t + s ^ 2 / 4, u ^ 2 - s / 2) ∧
    r2Chart s (referenceLift (s, t) u) =
      (ExceptionalModel.ordinary .r2).sheet 0 (1 : Fin 2) (t + s ^ 2 / 4, u ^ 2 - s / 2) := by
  rw [referenceLift_core (s, t) (-u) (by simpa only [neg_sq] using hcore),
    referenceLift_core (s, t) u hcore]
  exact ⟨r2Chart_lower s t u hu hcore, r2Chart_upper s t u hu hcore⟩

/-- The full T6 normal equation on either depth patch is transported to
the corresponding ordinary tangency gauge (F l.596–601). -/
theorem referenceR2_normal (s : ℝ) (upper : Bool) (z : Ambient)
    (hy : 0 < z.1.2.1) (hcore : z.2 ^ 2 ≤ 1)
    (hne : z.2 + (if upper then 1 else -1) * Real.sqrt z.1.2.1 ≠ 0) :
    r2Normal upper (r2Chart s z) =
      r2NormalGauge s (if upper then 1 else -1) z (T6.normal (s, z.1.2.2) z) := by
  rw [T6.normal_core s z hcore]
  exact r2Normal_r2Chart s upper z hy hcore hne

/-- On the active core, the fixed-collar modification has exactly the
designated decorated still, in the model used by the MM7 chart family
(F l.596–601; Bar-Natan Fig. 12 l.1298–1319). -/
theorem referenceLift_scene (s : Scene) (u : ℝ) (hu : u ^ 2 ≤ 1) :
    referenceLift s.level u = s.arc u := by
  exact referenceLift_core s.level u hu

/-- The entire reference lift and ordered normal map agree on both
sides of each change of cut presentation. This uses the stationary
recut in the same actual scene (F l.596–601). -/
theorem referenceLift_recut (r : Recut) (u : ℝ) (z : Ambient) :
    referenceLift r.source.scene.level u = referenceLift r.target.scene.level u ∧
      T6.normal r.source.scene.level z = T6.normal r.target.scene.level z := by
  rw [r.same_scene]
  exact ⟨rfl, rfl⟩

/-- No crossing can enter through the cutoff region of the fixed-end
reference graph. The chosen loop stays within the stated bounds on both
parameters (F l.596–601; Bar-Natan Fig. 12 l.1298–1319). -/
theorem referenceHorizontal_ne_zero_outside_core (p : ℝ × ℝ) (hs : |p.1| ≤ 1 / 4)
    (ht : |p.2| ≤ 1 / 4) (u : ℝ) (hu : 1 ≤ u ^ 2) : T6.horizontal p u ≠ 0 := by
  let χ := MM7.depthCutoff u
  have hχ : 0 ≤ χ := Real.smoothTransition.nonneg _
  have hχ' : χ ≤ 1 := Real.smoothTransition.le_one _
  have hsum : p.2 + p.1 * u ^ 2 ≤ 1 / 4 + 1 / 4 * u ^ 2 := by
    have hs' : p.1 ≤ 1 / 4 := (le_abs_self _).trans hs
    have ht' : p.2 ≤ 1 / 4 := (le_abs_self _).trans ht
    exact add_le_add ht' (mul_le_mul_of_nonneg_right hs' (sq_nonneg u))
  have hbound := calc
    χ * (p.2 + p.1 * u ^ 2) ≤ χ * (1 / 4 + 1 / 4 * u ^ 2) :=
      mul_le_mul_of_nonneg_left hsum hχ
    _ ≤ 1 * (1 / 4 + 1 / 4 * u ^ 2) := mul_le_mul_of_nonneg_right hχ' (by positivity)
    _ < u ^ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg u)]
  have hu' : u ≠ 0 := by rintro rfl; norm_num at hu
  exact mul_ne_zero hu' (ne_of_lt (sub_neg.mpr hbound))

/-- An actual reference still has no double point meeting the outer
depth region, so the cutoff introduces no Reidemeister event there
(F l.596–601; Bar-Natan Fig. 12 l.1298–1319). -/
theorem reference_no_outer_crossing (p : ℝ × ℝ) (hs : |p.1| ≤ 1 / 4)
    (ht : |p.2| ≤ 1 / 4) {u v : ℝ} (hu : 1 ≤ u ^ 2)
    (h : (T6.horizontal p u, u ^ 2) = (T6.horizontal p v, v ^ 2)) : u = v := by
  have hsq : u ^ 2 = v ^ 2 := congrArg Prod.snd h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with heq | heq
  · exact heq
  · have hodd : T6.horizontal p (-u) = -T6.horizontal p u := by
      simp [T6.horizontal, MM7.depthCutoff, show (-u) ^ 4 = u ^ 4 by ring]
    have hx : T6.horizontal p u = T6.horizontal p v := congrArg Prod.fst h
    rw [show v = -u by rw [heq, neg_neg], hodd] at hx
    exact (referenceHorizontal_ne_zero_outside_core p hs ht u hu (by linarith)).elim

end Geometry

namespace ReferenceBottom

open scoped Manifold ContDiff
open ProjectionBranch

/-- The coefficient of the actual T6 lower still. The cutoff applies to
both height parameters, so the two depth collars are stationary in the
whole loop (F l.589–598). -/
def coefficient (s y : ℝ) : ℝ :=
  Real.smoothTransition (2 - y) * (-1 / 16 + s * y) - y ^ 2

/-- The whole lower side is crossingless in the actual fixed-collar
profile, including the cutoff transition band (Bar-Natan Fig. 12,
l.1298–1319). -/
theorem coefficient_neg {s : ℝ} (hs : |s| ≤ 1 / 4) (y : ℝ) : coefficient s y < 0 := by
  have hsy : s * y ≤ |y| / 4 := calc
    _ ≤ |s * y| := le_abs_self _
    _ ≤ (1 / 4) * |y| := by rw [abs_mul]; gcongr
    _ = _ := by ring
  have hbase : (-1 / 16 : ℝ) + s * y - y ^ 2 < 0 := by
    nlinarith [sq_nonneg (|y| - 1 / 8), sq_abs y]
  by_cases hz : Real.smoothTransition (2 - y) = 0
  · have hy : y ≠ 0 := by
      intro hy
      norm_num [hy, Real.smoothTransition.one_of_one_le] at hz
    simp only [coefficient, hz, zero_mul, zero_sub, neg_lt_zero]
    exact sq_pos_of_ne_zero hy
  · let χ := Real.smoothTransition (2 - y)
    have hχ : 0 < χ := lt_of_le_of_ne (Real.smoothTransition.nonneg _) (Ne.symm hz)
    have hχ' : 0 ≤ 1 - χ := sub_nonneg.mpr (Real.smoothTransition.le_one _)
    calc
      coefficient s y = χ * (-1 / 16 + s * y - y ^ 2) + (1 - χ) * (-(y ^ 2)) := by
        unfold coefficient χ
        ring
      _ < 0 := add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hχ hbase)
        (mul_nonpos_of_nonneg_of_nonpos hχ' (neg_nonpos.mpr (sq_nonneg y)))

/-- The actual projection in the mirrored coordinates chosen for the
reference word (F l.1272–1283). -/
def mirrored (s u : ℝ) : ℝ × ℝ := (T6.horizontal (s, -1 / 16) u, u ^ 2)

private theorem horizontal_eq (s u : ℝ) :
    T6.horizontal (s, -1 / 16) u = u * coefficient s (u ^ 2) := by
  simp only [T6.horizontal, coefficient, MM7.depthCutoff]
  ring

/-- The lower side of the fixed-end profile has no double point at any
depth (Bar-Natan Fig. 12, l.1298–1319). -/
theorem injective_mirrored {s : ℝ} (hs : |s| ≤ 1 / 4) : Function.Injective (mirrored s) := by
  intro u v huv
  have hsq := congrArg Prod.snd huv
  change u ^ 2 = v ^ 2 at hsq
  have hX := congrArg Prod.fst huv
  change T6.horizontal (s, -1 / 16) u = T6.horizontal (s, -1 / 16) v at hX
  rw [horizontal_eq, horizontal_eq, hsq] at hX
  exact mul_right_cancel₀ (ne_of_lt (coefficient_neg hs _)) hX

/-- The actual closing comparison of the T6 bottom strip, in mirrored
coordinates. For both signs of depth it keeps squared depth fixed and
rescales the other coordinate by the same positive factor (F l.596–601). -/
def chart (s r : ℝ) (hs : |s| ≤ 1 / 4) (hr : |r| ≤ 1 / 4) :
    (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ) where
  toEquiv :=
    { toFun := fun p => (p.1 * coefficient r p.2 / coefficient s p.2, p.2)
      invFun := fun p => (p.1 * coefficient s p.2 / coefficient r p.2, p.2)
      left_inv := fun p => Prod.ext (by
        dsimp
        field_simp [ne_of_lt (coefficient_neg hs p.2), ne_of_lt (coefficient_neg hr p.2)]) rfl
      right_inv := fun p => Prod.ext (by
        dsimp
        field_simp [ne_of_lt (coefficient_neg hs p.2), ne_of_lt (coefficient_neg hr p.2)]) rfl }
  contMDiff_toFun := contMDiff_iff_contDiff.2 (by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      (p.1 * coefficient r p.2 / coefficient s p.2, p.2))
    refine ((contDiff_fst.mul ?_).div ?_
      (fun p => ne_of_lt (coefficient_neg hs p.2))).prodMk contDiff_snd
    all_goals fun_prop [coefficient])
  contMDiff_invFun := contMDiff_iff_contDiff.2 (by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      (p.1 * coefficient s p.2 / coefficient r p.2, p.2))
    refine ((contDiff_fst.mul ?_).div ?_
      (fun p => ne_of_lt (coefficient_neg hr p.2))).prodMk contDiff_snd
    all_goals fun_prop [coefficient])

/-- The closing planar chart takes the actual fibre at depth `u` to the
fibre at the same depth. In particular it retains the blue orientation
of the displayed strand (F l.596–601). -/
theorem chart_maps (s r : ℝ) (hs : |s| ≤ 1 / 4) (hr : |r| ≤ 1 / 4) (u : ℝ) :
    chart s r hs hr (mirrored s u) = mirrored r u := by
  refine Prod.ext ?_ rfl
  change T6.horizontal (s, -1 / 16) u * coefficient r (u ^ 2) / coefficient s (u ^ 2) =
    T6.horizontal (r, -1 / 16) u
  rw [horizontal_eq, horizontal_eq]
  field_simp [ne_of_lt (coefficient_neg hs (u ^ 2))]

/-- The planar closing chart fixes the complete depth collar
(F l.596–601). The corresponding spatial shear fixes it pointwise and
preserves the entire ordered normal map by `T6.normal_shear`. -/
theorem chart_fixed (s r : ℝ) (hs : |s| ≤ 1 / 4) (hr : |r| ≤ 1 / 4)
    (p : ℝ × ℝ) (hp : 2 ≤ p.2) : chart s r hs hr p = p := by
  have heq : coefficient r p.2 = coefficient s p.2 := by
    simp [coefficient, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hp)]
  refine Prod.ext ?_ rfl
  change p.1 * coefficient r p.2 / coefficient s p.2 = p.1
  rw [heq, mul_div_cancel_right₀ _ (ne_of_lt (coefficient_neg hs p.2))]

/-- At the lower edge, the planar closing chart on the strand and the
full-normal-preserving spatial comparison act on the very same lifted
arc and preserve each depth label (F l.596–601). -/
theorem closingGeometry (s r : ℝ) (hs : |s| ≤ 1 / 4) (hr : |r| ≤ 1 / 4)
    (u : ℝ) (z : ProjectionBranch.HeightGraph.Ambient) :
    chart s r hs hr (mirrored s u) = mirrored r u ∧
      T6.shear (s, -1 / 16) (r, -1 / 16) (referenceLift (s, -1 / 16) u) =
        referenceLift (r, -1 / 16) u ∧
      T6.normal (r, -1 / 16) (T6.shear (s, -1 / 16) (r, -1 / 16) z) =
        T6.normal (s, -1 / 16) z :=
  ⟨chart_maps s r hs hr u, by simp [T6.shear, referenceLift], T6.normal_shear _ _ _⟩

end ReferenceBottom

end ExoticS4.Movie.MM7Endpoints
