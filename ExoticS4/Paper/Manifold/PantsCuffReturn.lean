import ExoticS4.Paper.Manifold.PantsCuffCutLevels

/-!
# Returning through two parallels of the other pants cuff

The auxiliary torus around the hole at one is disjoint from the marked
annulus. At midtime it contributes two essential intermediate components.
The fixed real cuts see two meridian circles on this return surface,
one in each occupied band of the auxiliary cuff (F 254–266, 354–368,
378–385, 569–586).
-/

noncomputable section

namespace ExoticS4.PantsCuffMovie.OtherCuff

open KnotBar.StandardMarking Set
open scoped unitInterval

private def rho (v : Circle) : ℝ := (11 + (v : ℂ).re) / 32

private theorem bounds (v : Circle) : 5/16 ≤ rho v ∧ rho v ≤ 3/8 := by
  have h := abs_le.mp ((Complex.abs_re_le_norm (v : ℂ)).trans_eq v.norm_coe)
  constructor <;> unfold rho <;> linarith [h.1, h.2]

private def plane (u v : Circle) : ℂ := 1 + (rho v : ℂ) * u

private theorem dist_hole (u v : Circle) : ‖plane u v - 1‖ = rho v := by
  simp [plane, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ rho v by linarith [(bounds v).1])]

private theorem in_pants (u v : Circle) : plane u v ∈ compactPants :=
  have dist := dist_hole u v
  have lo := norm_sub_norm_le (1 : ℂ) (plane u v)
  have hi := norm_sub_norm_le (plane u v) (1 : ℂ)
  ⟨by linarith [norm_sub_rev (1 : ℂ) (plane u v), norm_one (α := ℂ), (bounds v).2],
    by linarith [(bounds v).1], by linarith [norm_one (α := ℂ), (bounds v).2]⟩

/-- A closed movie in the stationary output collar. At fixed longitude
the radial and time parameters describe one meridian (F 378–385, 578–586). -/
def point (u v : Circle) : Movie :=
  (⟨(28 + (v : ℂ).im)/32,
    by linarith [(abs_le.mp ((Complex.abs_im_le_norm (v : ℂ)).trans_eq v.norm_coe)).1],
    by linarith [(abs_le.mp ((Complex.abs_im_le_norm (v : ℂ)).trans_eq v.norm_coe)).2]⟩,
    ⟨plane u v, in_pants u v⟩, ⟨1/2, by norm_num, by norm_num⟩)

theorem continuous_point : Continuous (Function.uncurry point) := by
  unfold Function.uncurry point plane rho
  fun_prop

/-- The full torus is embedded. Radius and movie time recover its
meridional angle, then projection about one recovers its longitude
(F 354–368, 378–385). -/
theorem point_injective : Function.Injective (Function.uncurry point) :=
  fun ⟨u,v⟩ ⟨u',v'⟩ eq =>
    have z : plane u v = plane u' v' := congrArg (fun x : Movie => (x.2.1 : ℂ)) eq
    have r : rho v = rho v' := (dist_hole u v).symm.trans
      ((congrArg (fun w : ℂ => ‖w - 1‖) z).trans (dist_hole u' v'))
    have t : (28 + (v : ℂ).im)/32 = (28 + (v' : ℂ).im)/32 :=
      congrArg (fun x : Movie => (x.1 : ℝ)) eq
    have vv : v = v' := Subtype.ext (Complex.ext (by unfold rho at r; linarith) (by linarith))
    have e : (rho v : ℂ) * u = (rho v : ℂ) * u' := add_left_cancel (r ▸ z : plane u v =
      1 + (rho v : ℂ) * u')
    Prod.ext (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
      (show rho v ≠ 0 by linarith [(bounds v).1])) e)) vv

/-- The two movies have disjoint supports, including both birth and death
of the auxiliary parallels (F 354–368, 578–586). -/
theorem disjoint_primary (u v : Circle) : point u v ∉ annulus.carrier :=
  fun h => (by norm_num [point] at * : ((point u v).2.2 : ℝ) ≠ 3/4) ((mem_annulus _).mp h).1

/-- The complete intermediate tangle from this torus consists of the two
longitude circles at meridian angles 1 and -1 (F 354–368). -/
theorem midtime (u v : Circle) :
    ((point u v).1 : ℝ) = 7/8 ↔ v = 1 ∨ v = -1 :=
  (show (28 + (v : ℂ).im)/32 = 7/8 ↔ (v : ℂ).im = 0 by constructor <;> intro h <;> linarith).trans
    (circle_im_zero v)

/-- The full meridian at each of the two real longitudes is the actual
circle in the cut band. No other longitude meets a real cut (F 378–385). -/
theorem cut (u v : Circle) : ((point u v).2.1 : ℂ).im = 0 ↔ u = 1 ∨ u = -1 := by
  simpa [point, plane, Complex.mul_im, show rho v ≠ 0 by linarith [(bounds v).1]] using
    circle_im_zero u

/-- The auxiliary circles on the cut lie in the middle and right seam.
They avoid the negative seam of the primary cuff (F 254–266, 378–385). -/
theorem cut_banks (v : Circle) :
    ((point (-1) v).2.1 : ℂ).re ∈ Icc (1/4) (3/4) ∧
      ((point 1 v).2.1 : ℂ).re ∈ Icc (5/4) 2 := by
  simp only [point, plane, Circle.coe_neg, Circle.coe_one, mul_neg, mul_one, Complex.add_re,
    Complex.neg_re, Complex.ofReal_re, Complex.one_re, mem_Icc]
  exact ⟨⟨by linarith [(bounds v).2], by linarith [(bounds v).1]⟩,
    ⟨by linarith [(bounds v).1], by linarith [(bounds v).2]⟩⟩

/-- Angular projection about the omitted second hole (F 354–368). -/
def direction : C(↥compactPants, Circle) :=
  let z : C(↥compactPants, ℂ) := ⟨fun p => (p : ℂ) - 1, by fun_prop⟩
  have nz (p : ↥compactPants) : ‖z p‖ ≠ 0 := by
    change ‖(p : ℂ) - 1‖ ≠ 0
    linarith [p.property.2.1]
  ⟨fun p => ⟨z p / (‖z p‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by simp [nz p])⟩,
    (z.continuous.div (Complex.continuous_ofReal.comp z.continuous.norm)
      (fun p => Complex.ofReal_ne_zero.mpr (nz p))).subtype_mk _⟩

theorem direction_point (u v : Circle) : direction (point u v).2.1 = u := by
  apply Subtype.ext
  change (plane u v - 1) / (‖plane u v - 1‖ : ℂ) = (u : ℂ)
  rw [dist_hole, plane, add_sub_cancel_left, mul_div_cancel_left₀]
  exact Complex.ofReal_ne_zero.mpr (by linarith [(bounds v).1])

/-- A longitude cannot contract anywhere in the pants, even allowing the
basepoint to travel. In particular neither intermediate component is
contained in an embedded ball (F 354–368, 447–469). -/
theorem no_longitude_contraction (v : Circle) (F : C(I × I, ↥compactPants))
    (initial : ∀ t, F (0, t) = (point (Circle.expLoop t) v).2.1)
    (loops : ∀ s, F (s, 0) = F (s, 1)) (final : ∀ t, F (1, t) = F (1, 0)) : False :=
  have d := Circle.degree_eq_of_homotopy Circle.expLoop (Path.refl (direction (F (1, 0))))
    (direction.comp F) (fun t => (congrArg direction (initial t)).trans (direction_point _ _))
    (fun t => congrArg direction (final t)) (fun s => congrArg direction (loops s))
  one_ne_zero ((Circle.degree_expLoop.symm.trans d).trans (Circle.degree_refl _))

/-- The radial/time equation of the auxiliary torus (F 220–228, 354–368). -/
def meridianNorm (x : Movie) : ℝ :=
  (32 * ‖(x.2.1 : ℂ) - 1‖ - 11)^2 + (32 * (x.1 : ℝ) - 28)^2

private theorem range_point (x : Movie) : x ∈ range (Function.uncurry point) ↔
    (x.2.2 : ℝ) = 1/2 ∧ meridianNorm x = 1 := by
  constructor
  · rintro ⟨⟨u,v⟩, rfl⟩
    refine ⟨rfl, ?_⟩
    change (32 * ‖plane u v - 1‖ - 11)^2 + (32 * ((28 + (v : ℂ).im)/32) - 28)^2 = 1
    rw [dist_hole]
    have h := Complex.sq_norm_sub_sq_re (v : ℂ)
    rw [v.norm_coe] at h
    unfold rho
    nlinarith
  · rintro ⟨depth, norm⟩
    let z : ℂ := ⟨32 * ‖(x.2.1 : ℂ) - 1‖ - 11, 32 * (x.1 : ℝ) - 28⟩
    have hz : ‖z‖ = 1 := by
      have h := Complex.sq_norm_sub_sq_re z
      change _ - (32 * ‖(x.2.1 : ℂ) - 1‖ - 11)^2 = (32 * (x.1 : ℝ) - 28)^2 at h
      unfold meridianNorm at norm
      nlinarith [norm_nonneg z]
    let v : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    refine ⟨(direction x.2.1, v), Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_)
      (Subtype.ext depth.symm))⟩
    · change (28 + (32 * (x.1 : ℝ) - 28))/32 = (x.1 : ℝ)
      ring
    · have r : rho v = ‖(x.2.1 : ℂ) - 1‖ := by
        change (11 + (32 * ‖(x.2.1 : ℂ) - 1‖ - 11))/32 = _
        ring
      change 1 + (rho v : ℂ) * (((x.2.1 : ℂ) - 1) / (‖(x.2.1 : ℂ) - 1‖ : ℂ)) = _
      rw [r, ← mul_div_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr
        (show ‖(x.2.1 : ℂ) - 1‖ ≠ 0
        by linarith [x.2.1.property.2.1]))]
      ring

private def aux : C(Movie, E2) where
  toFun x := !₂[2 + (meridianNorm x - 1)/2, -4 * ((x.2.2 : ℝ) - 1/2)]
  continuous_toFun := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isInducing.continuous_iff.mpr
    (continuous_pi <| Fin.forall_fin_two.mpr ⟨
      (by unfold meridianNorm; fun_prop : Continuous fun x : Movie => 2 + (meridianNorm x - 1)/2),
      (by fun_prop : Continuous fun x : Movie => -4 * ((x.2.2 : ℝ) - 1/2))⟩)

private def blend (x : Movie) : ℝ := Real.smoothTransition (8 * ((x.2.2 : ℝ) - 9 / 16))

/-- One normal disk for the annulus plus the entire return. The coordinate
transition is supported in the empty strip between their depths (F 220–228). -/
def jointDisk : C(Movie, E2) where
  toFun x := (1 - blend x) • aux x + blend x • normalDisk x
  continuous_toFun := by
    have h : Continuous blend := Real.smoothTransition.continuous.comp (by fun_prop)
    exact ((continuous_const.sub h).smul aux.continuous).add (h.smul normalDisk.continuous)

private theorem joint_low {x : Movie} (h : (x.2.2 : ℝ) ≤ 9 / 16) : jointDisk x = aux x := by
  have b : blend x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [jointDisk, b]

private theorem joint_high {x : Movie} (h : 11 / 16 ≤ (x.2.2 : ℝ)) :
    jointDisk x = normalDisk x := by
  have b : blend x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [jointDisk, b]

private theorem joint_middle {x : Movie} (lo : 9 / 16 ≤ (x.2.2 : ℝ))
    (hi : (x.2.2 : ℝ) ≤ 11 / 16) : jointDisk x 1 ≤ -1 / 4 := by
  change (1 - blend x) * (-4 * ((x.2.2 : ℝ) - 1/2)) + blend x * (4 * ((x.2.2 : ℝ) - 3/4)) ≤ _
  have h₀ := Real.smoothTransition.nonneg (8 * ((x.2.2 : ℝ) - 9 / 16))
  have h₁ := Real.smoothTransition.le_one (8 * ((x.2.2 : ℝ) - 9 / 16))
  change 0 ≤ blend x at h₀
  change blend x ≤ 1 at h₁
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr lo),
    mul_nonneg h₀ (sub_nonneg.mpr hi)]

/-- The joint disk cuts out exactly the two physical surfaces (F 220–228, 578–586). -/
theorem joint_carrier : (TorusPairDisk.surface.pullback jointDisk).carrier =
    annulus.carrier ∪ range (Function.uncurry point) := by
  ext x
  rw [Set.mem_union, range_point, mem_annulus]
  change (jointDisk x ∈ torusPoints 1) ↔ _
  rw [mem_pair]
  by_cases lo : (x.2.2 : ℝ) ≤ 9 / 16
  · rw [joint_low lo]
    have pos : 0 ≤ meridianNorm x := by unfold meridianNorm; positivity
    change (-4 * ((x.2.2 : ℝ) - 1/2) = 0 ∧
      (2 + (meridianNorm x-1)/2 = 1 ∨ 2 + (meridianNorm x-1)/2 = 2)) ↔ _
    grind
  · by_cases hi : 11 / 16 ≤ (x.2.2 : ℝ)
    · rw [joint_high hi, ← mem_pair]
      change x ∈ annulus.carrier ↔ _
      rw [mem_annulus]
      simp only [show (x.2.2 : ℝ) ≠ 1/2 by linarith, false_and, or_false]
    · have gap := joint_middle (le_of_not_ge lo) (le_of_not_ge hi)
      simp only [show jointDisk x 1 ≠ 0 by linarith, show (x.2.2 : ℝ) ≠ 3/4 by linarith,
        show (x.2.2 : ℝ) ≠ 1/2 by linarith, false_and, or_false]

/-- The lift of the union is defined before either seam is read. Its
restrictions use the entire common path (F 220–228, 943–960). -/
def jointLift (T : ThomModel) : FramedLift T (TorusPairDisk.surface.pullback jointDisk) :=
  (TorusPairDisk.lift T).pullback jointDisk

/-- The whole path agrees with the previously marked annulus at both ends
of the movie. No deck translate is introduced (F 220–228, 943–960). -/
theorem joint_end_path (T : ThomModel) (s : I) (x : Movie)
    (ht : (x.1 : ℝ) ≤ 13 / 16 ∨ 15 / 16 ≤ (x.1 : ℝ)) :
    (jointLift T).path (s, x) = (PantsCuffMovie.lift T).path (s, x) := by
  change (TorusPairDisk.lift T).path (s, jointDisk x) =
    (TorusPairDisk.lift T).path (s, normalDisk x)
  by_cases hi : 11 / 16 ≤ (x.2.2 : ℝ)
  · rw [joint_high hi]
  have pri : (TorusPairDisk.lift T).path (s, normalDisk x) = T.zero :=
    TorusPairDisk.lift_path_off T s _ fun h => by
      have a := (abs_lt.mp h.2).1
      change -(1/4) < 4 * ((x.2.2 : ℝ) - 3/4) at a
      linarith
  rw [pri]
  apply TorusPairDisk.lift_path_off
  intro h
  by_cases lo : (x.2.2 : ℝ) ≤ 9 / 16
  · rw [joint_low lo] at h
    have a := (abs_lt.mp h.1).2
    change 2 + (meridianNorm x-1)/2 - 3/2 < 3/4 at a
    have t : 4 ≤ (32 * (x.1 : ℝ) - 28)^2 := by
      rcases ht with ht | ht <;> nlinarith [sq_nonneg (32 * (x.1 : ℝ) - 26),
        sq_nonneg (32 * (x.1 : ℝ) - 30)]
    unfold meridianNorm at a
    nlinarith [sq_nonneg (32 * ‖(x.2.1 : ℂ) - 1‖ - 11)]
  · linarith [joint_middle (le_of_not_ge lo) (le_of_not_ge hi), (abs_lt.mp h.2).1]

/-- The longitude reading takes every unordered dot configuration on the
return torus to the cut circle, including collisions (F 354–368, 427–438). -/
def readDots (j : ℕ) := Dots.transport j (ContinuousMap.fst : C(Circle × Circle, Circle))

end ExoticS4.PantsCuffMovie.OtherCuff
