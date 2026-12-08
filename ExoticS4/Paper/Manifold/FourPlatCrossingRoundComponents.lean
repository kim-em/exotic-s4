import ExoticS4.Paper.Manifold.FourPlatCrossingPlanarHalf

/-!
# The components of the planar cut in each crossing half

The upper region has two components inside the circle and one outside. The lower
region has one component inside and two outside. The sign of the physical real
coordinate distinguishes the upper interior components. The sign of the round
circle parameter distinguishes the lower exterior components.
-/

open TauCeti Set Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

/-- Squared radius in the round planar coordinates. -/
def roundRadius (u : ℝ × ℝ) : ℝ := u.1 ^ 2 + u.2 ^ 2

/-- The actual cut at transverse coordinate zero. -/
def roundCut (b : Bool) : Set (ℝ × ℝ) :=
  {u | u ∈ roundBase b ∧ roundRadius u ≠ 1}

private def panel (b : Bool) (i : Fin 3) : Set (ℝ × ℝ) :=
  {u | u ∈ roundBase b ∧
    if b then
      if i = 0 then roundRadius u < 1 ∧ u.1 < 0
      else if i = 1 then roundRadius u < 1 ∧ 0 < u.1
      else 1 < roundRadius u
    else
      if i = 0 then 1 < roundRadius u ∧ u.2 < 0
      else if i = 1 then 1 < roundRadius u ∧ 0 < u.2
      else roundRadius u < 1}

private theorem upper_height {u : ℝ × ℝ} (h : u ∈ roundBase true) :
    cutoff ≤ 2 * u.1 ^ 2 - 1 + u.2 / 2 := h

private theorem lower_height {u : ℝ × ℝ} (h : u ∈ roundBase false) :
    2 * u.1 ^ 2 - 1 + u.2 / 2 ≤ -cutoff := by
  change cutoff ≤ -(2 * u.1 ^ 2 - 1 + u.2 / 2) at h
  linarith

private theorem upper_mem {u : ℝ × ℝ} (h : cutoff ≤ 2 * u.1 ^ 2 - 1 + u.2 / 2) :
    u ∈ roundBase true := h

private theorem lower_mem {u : ℝ × ℝ} (h : 2 * u.1 ^ 2 - 1 + u.2 / 2 ≤ -cutoff) :
    u ∈ roundBase false := by
  change cutoff ≤ -(2 * u.1 ^ 2 - 1 + u.2 / 2)
  linarith

private theorem upper_inner_x_ne_zero {u : ℝ × ℝ} (h : u ∈ roundBase true)
    (hr : roundRadius u < 1) : u.1 ≠ 0 := by
  intro hx
  have hh := upper_height h
  unfold roundRadius at hr
  norm_num [cutoff,hx] at hh hr
  linarith [(abs_lt.mp hr).2]

private theorem lower_outer_s_ne_zero {u : ℝ × ℝ} (h : u ∈ roundBase false)
    (hr : 1 < roundRadius u) : u.2 ≠ 0 := by
  intro hs
  have hh := lower_height h
  unfold roundRadius at hr
  norm_num [cutoff,hs] at hh hr
  have he := (sq_lt_sq₀ (show (0 : ℝ) ≤ 1 by norm_num) (abs_nonneg u.1)).2 hr
  rw [sq_abs] at he
  nlinarith

private theorem panel_subset (b : Bool) (i : Fin 3) : panel b i ⊆ roundCut b := by
  intro u hu
  have hx := hu.1
  refine ⟨hx,?_⟩
  have hr := hu.2
  cases b <;> fin_cases i <;> norm_num at hr <;> grind

private theorem exists_panel {b : Bool} {u : ℝ × ℝ} (hu : u ∈ roundCut b) :
    ∃ i, u ∈ panel b i := by
  rcases hu.2.lt_or_gt with hr | hr
  · cases b
    · exact ⟨2,hu.1,by simpa using hr⟩
    · rcases (upper_inner_x_ne_zero hu.1 hr).lt_or_gt with h | h
      · exact ⟨0,hu.1,by simpa using ⟨hr,h⟩⟩
      · exact ⟨1,hu.1,by simpa using ⟨hr,h⟩⟩
  · cases b
    · rcases (lower_outer_s_ne_zero hu.1 hr).lt_or_gt with h | h
      · exact ⟨0,hu.1,by simpa using ⟨hr,h⟩⟩
      · exact ⟨1,hu.1,by simpa using ⟨hr,h⟩⟩
    · exact ⟨2,hu.1,by simpa using hr⟩

private theorem panel_unique {b : Bool} {u : ℝ × ℝ} {i j : Fin 3}
    (hi : u ∈ panel b i) (hj : u ∈ panel b j) : i = j := by
  have hr := hi.2
  have hs := hj.2
  cases b <;> fin_cases i <;> fin_cases j <;> norm_num at hr hs ⊢ <;> grind

private theorem isOpen_panel (b : Bool) (i : Fin 3) :
    IsOpen ((↑) ⁻¹' panel b i : Set (roundBase b)) := by
  have hrad : Continuous (fun u : roundBase b ↦ roundRadius u.val) := by
    unfold roundRadius; fun_prop
  have hx : Continuous (fun u : roundBase b ↦ u.val.1) :=
    continuous_fst.comp continuous_subtypeVal
  have hs : Continuous (fun u : roundBase b ↦ u.val.2) :=
    continuous_snd.comp continuous_subtypeVal
  have hins : IsOpen {u : roundBase b | roundRadius u.val < 1} := isOpen_lt hrad continuous_const
  have hout : IsOpen {u : roundBase b | 1 < roundRadius u.val} := isOpen_lt continuous_const hrad
  have hnx : IsOpen {u : roundBase b | u.val.1 < 0} := isOpen_lt hx continuous_const
  have hpx : IsOpen {u : roundBase b | 0 < u.val.1} := isOpen_lt continuous_const hx
  have hns : IsOpen {u : roundBase b | u.val.2 < 0} := isOpen_lt hs continuous_const
  have hps : IsOpen {u : roundBase b | 0 < u.val.2} := isOpen_lt continuous_const hs
  cases b <;> fin_cases i
  · convert hout.inter hns using 1
    ext u; simp [panel]
  · convert hout.inter hps using 1
    ext u; simp [panel]
  · convert hins using 1
    ext u; simp [panel]
  · convert hins.inter hnx using 1
    ext u; simp [panel]
  · convert hins.inter hpx using 1
    ext u; simp [panel]
  · convert hout using 1
    ext u; simp [panel]

/-- Fixed physical planar markings for all three complementary regions. -/
def roundCutMark (b : Bool) (i : Fin 3) : ℝ × ℝ :=
  if b then
    if i = 0 then (-9 / 10,0) else if i = 1 then (9 / 10,0) else (0,3)
  else
    if i = 0 then (0,-3 / 2) else if i = 1 then (0,3 / 2) else (0,0)

private theorem roundCutMark_panel (b : Bool) (i : Fin 3) : roundCutMark b i ∈ panel b i := by
  cases b <;> fin_cases i <;>
    norm_num [roundCutMark,panel,roundBase,roundRadius,directed,cutoff,roundHeight]

theorem roundCutMark_mem (b : Bool) (i : Fin 3) : roundCutMark b i ∈ roundCut b :=
  panel_subset b i (roundCutMark_panel b i)

private def mix (t x y : ℝ) : ℝ := (1 - t) * x + t * y

private theorem mix_sq_le {t : ℝ} (ht : t ∈ I) (x y : ℝ) :
    mix t x y ^ 2 ≤ mix t (x ^ 2) (y ^ 2) := by
  have h := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (x-y))
  unfold mix
  nlinarith

private theorem mix_lt_one {t x y : ℝ} (ht : t ∈ I) (hx : x < 1) (hy : y < 1) :
    mix t x y < 1 := by
  have he : 0 < (1-t) * (1-x) + t * (1-y) := by
    rcases ht.1.eq_or_lt with h | h
    · have he : t = 0 := h.symm
      subst t
      simpa using sub_pos.mpr hx
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (by linarith))
        (mul_pos h (by linarith))
  unfold mix
  linarith

private theorem mix_nonneg {t x y : ℝ} (ht : t ∈ I) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ mix t x y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)

private theorem mix_pos {t x y : ℝ} (ht : t ∈ I) (hx : 0 < x) (hy : 0 < y) :
    0 < mix t x y := by
  rcases ht.1.eq_or_lt with h | h
  · have he : t = 0 := h.symm
    subst t
    simpa [mix] using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hx.le) (mul_pos h hy)

private theorem mix_le {t x y z : ℝ} (ht : t ∈ I) (hx : x ≤ z) (hy : y ≤ z) :
    mix t x y ≤ z := by
  have he := mix_nonneg ht (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  unfold mix at he ⊢
  linarith

private theorem le_mix {t x y z : ℝ} (ht : t ∈ I) (hx : z ≤ x) (hy : z ≤ y) :
    z ≤ mix t x y := by
  have he := mix_nonneg ht (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  unfold mix at he ⊢
  linarith

private theorem mix_flip {t x y : ℝ} (ht : t ∈ I) (h : x ≤ y) :
    x ≤ mix t x y ∧ mix t x y ≤ y := ⟨le_mix ht le_rfl h,mix_le ht h le_rfl⟩

private theorem sq_linear_height (t X Y a b : ℝ) :
    2 * mix t X Y - 1 + mix t a b / 2 =
      mix t (2 * X - 1 + a / 2) (2 * Y - 1 + b / 2) := by
  unfold mix
  ring

private theorem upperInner_join {F : Set (ℝ × ℝ)} (sign : ℝ) (hsgn : sign ^ 2 = 1)
    {u v : ℝ × ℝ} (hu : u ∈ roundBase true ∧ roundRadius u < 1 ∧ 0 < sign * u.1)
    (hv : v ∈ roundBase true ∧ roundRadius v < 1 ∧ 0 < sign * v.1)
    (hF : ∀ w : ℝ × ℝ, w ∈ roundBase true ∧ roundRadius w < 1 ∧ 0 < sign * w.1 → w ∈ F) :
    JoinedIn F u v := by
  let f : ℝ → ℝ × ℝ := fun t ↦
    (sign * Real.sqrt (mix t (u.1 ^ 2) (v.1 ^ 2)),mix t u.2 v.2)
  have hc : Continuous f := by unfold f mix; fun_prop
  have getX (x : ℝ) (hx : 0 < sign * x) : sign * Real.sqrt (x ^ 2) = x := by
    have hsx : (sign * x) ^ 2 = x ^ 2 := by rw [mul_pow,hsgn,one_mul]
    rw [← hsx,Real.sqrt_sq hx.le]
    linear_combination x * hsgn
  have hf0 : f 0 = u := by
    refine Prod.ext ?_ ?_
    · change sign * Real.sqrt (mix 0 (u.1 ^ 2) (v.1 ^ 2)) = u.1
      simpa only [mix,sub_zero,one_mul,zero_mul,add_zero] using getX u.1 hu.2.2
    · simp [f,mix]
  have hf1 : f 1 = v := by
    refine Prod.ext ?_ ?_
    · change sign * Real.sqrt (mix 1 (u.1 ^ 2) (v.1 ^ 2)) = v.1
      simpa only [mix,sub_self,zero_mul,one_mul,zero_add] using getX v.1 hv.2.2
    · simp [f,mix]
  refine JoinedIn.ofLine hc.continuousOn hf0 hf1 ?_
  rintro _ ⟨t,ht,rfl⟩
  apply hF
  have hpos : 0 < mix t (u.1 ^ 2) (v.1 ^ 2) :=
    mix_pos ht (sq_pos_of_ne_zero (right_ne_zero_of_mul hu.2.2.ne'))
      (sq_pos_of_ne_zero (right_ne_zero_of_mul hv.2.2.ne'))
  have hX : (f t).1 ^ 2 = mix t (u.1 ^ 2) (v.1 ^ 2) := by
    change (sign * Real.sqrt (mix t (u.1 ^ 2) (v.1 ^ 2))) ^ 2 = _
    rw [mul_pow,hsgn,one_mul,Real.sq_sqrt hpos.le]
  refine ⟨upper_mem ?_,?_,?_⟩
  · rw [hX]
    change cutoff ≤ 2 * mix t (u.1 ^ 2) (v.1 ^ 2) - 1 + mix t u.2 v.2 / 2
    rw [sq_linear_height]
    exact le_mix ht (upper_height hu.1) (upper_height hv.1)
  · unfold roundRadius
    rw [hX]
    have h := mix_sq_le ht u.2 v.2
    have hlt : mix t (roundRadius u) (roundRadius v) < 1 := mix_lt_one ht hu.2.1 hv.2.1
    change mix t (u.1^2) (v.1^2) + (mix t u.2 v.2)^2 < 1
    unfold roundRadius at hlt
    unfold mix at h hlt ⊢
    linarith
  · change 0 < sign * (sign * Real.sqrt (mix t (u.1 ^ 2) (v.1 ^ 2)))
    rw [← mul_assoc,← pow_two,hsgn,one_mul]
    exact Real.sqrt_pos.mpr hpos

private theorem lowerInner_join {u v : ℝ × ℝ}
    (hu : u ∈ panel false 2) (hv : v ∈ panel false 2) :
    JoinedIn (panel false 2) u v := by
  let f : ℝ → ℝ × ℝ := fun t ↦ (mix t u.1 v.1,mix t u.2 v.2)
  have hc : Continuous f := by unfold f mix; fun_prop
  refine JoinedIn.ofLine hc.continuousOn (by simp [f,mix]) (by simp [f,mix]) ?_
  rintro _ ⟨t,ht,rfl⟩
  have hx := mix_sq_le ht u.1 v.1
  have hs := mix_sq_le ht u.2 v.2
  have hur : roundRadius u < 1 := hu.2
  have hvr : roundRadius v < 1 := hv.2
  have hlt := mix_lt_one ht hur hvr
  have hheight := mix_le ht (lower_height hu.1) (lower_height hv.1)
  rw [← sq_linear_height] at hheight
  refine ⟨lower_mem ?_,?_⟩
  · change 2 * mix t u.1 v.1 ^ 2 - 1 + mix t u.2 v.2 / 2 ≤ -cutoff
    linarith
  · change mix t u.1 v.1 ^ 2 + mix t u.2 v.2 ^ 2 < 1
    unfold roundRadius at hlt
    unfold mix at hlt hx hs ⊢
    linarith

private theorem upperOuter_join (u : ℝ × ℝ) (hu : u ∈ panel true 2) :
    JoinedIn (panel true 2) u (0,3) := by
  let m := max 2 |u.1|
  let s : ℝ := if u.1 < 0 then -1 else 1
  have hs : s ^ 2 = 1 := by unfold s; split <;> norm_num
  have hsu : s * |u.1| = u.1 := by
    unfold s
    split
    · rename_i h
      rw [abs_of_neg h]
      ring
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h),one_mul]
  have hm : 2 ≤ m := le_max_left _ _
  have hmu : |u.1| ≤ m := le_max_right _ _
  have hfirst : JoinedIn (panel true 2) u (s * m,u.2) := by
    let f : ℝ → ℝ × ℝ := fun t ↦ (s * mix t |u.1| m,u.2)
    have hc : Continuous f := by unfold f mix; fun_prop
    refine JoinedIn.ofLine hc.continuousOn (by simp [f,mix,hsu]) (by simp [f,mix]) ?_
    rintro _ ⟨t,ht,rfl⟩
    have hmono := (mix_flip ht hmu).1
    have hsq := (sq_le_sq₀ (abs_nonneg u.1) ((abs_nonneg u.1).trans hmono)).2 hmono
    rw [sq_abs] at hsq
    have hx : (f t).1 ^ 2 = mix t |u.1| m ^ 2 := by
      change (s * mix t |u.1| m) ^ 2 = _
      rw [mul_pow,hs,one_mul]
    have hur : 1 < roundRadius u := hu.2
    refine ⟨upper_mem ?_,?_⟩
    · rw [hx]
      change cutoff ≤ 2 * mix t |u.1| m ^ 2 - 1 + u.2 / 2
      linarith [upper_height hu.1]
    · change 1 < (f t).1 ^ 2 + u.2 ^ 2
      unfold roundRadius at hur
      rw [hx]
      linarith
  have hsM : (s * m) ^ 2 = m ^ 2 := by rw [mul_pow,hs,one_mul]
  have hmM : 4 ≤ m ^ 2 := by nlinarith
  have hsecond : JoinedIn (panel true 2) (s*m,u.2) (s*m,3) := by
    let f : ℝ → ℝ × ℝ := fun t ↦ (s*m,mix t u.2 3)
    have hc : Continuous f := by unfold f mix; fun_prop
    refine JoinedIn.ofLine hc.continuousOn (by simp [f,mix]) (by simp [f,mix]) ?_
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨upper_mem ?_,?_⟩
    · change cutoff ≤ 2*(s*m)^2-1+mix t u.2 3/2
      have hh := upper_height hfirst.target_mem.1
      have hc3 : cutoff ≤ 2*(s*m)^2-1+3/2 := by rw [hsM]; norm_num [cutoff]; linarith
      have hb := le_mix ht hh hc3
      unfold mix at hb ⊢
      linarith
    · change 1 < (s*m)^2 + (mix t u.2 3)^2
      rw [hsM]
      linarith [sq_nonneg (mix t u.2 3)]
  have hthird : JoinedIn (panel true 2) (s*m,3) (0,3) := by
    let f : ℝ → ℝ × ℝ := fun t ↦ (mix t (s*m) 0,3)
    have hc : Continuous f := by unfold f mix; fun_prop
    refine JoinedIn.ofLine hc.continuousOn (by simp [f,mix]) (by simp [f,mix]) ?_
    rintro _ ⟨t,_,rfl⟩
    refine ⟨upper_mem ?_,?_⟩
    · change cutoff ≤ 2*(mix t (s*m) 0)^2-1+3/2
      norm_num [cutoff]
      linarith [sq_nonneg (mix t (s*m) 0)]
    · change 1 < (mix t (s*m) 0)^2 + (3 : ℝ)^2
      nlinarith [sq_nonneg (mix t (s*m) 0)]
  exact hfirst.trans (hsecond.trans hthird)

private theorem lowerOuterNegative_join (u : ℝ × ℝ) (hu : u ∈ panel false 0) :
    JoinedIn (panel false 0) u (0,-3/2) := by
  let m := min u.2 (-3/2)
  have hm : m ≤ -3/2 := min_le_right _ _
  have hmu : m ≤ u.2 := min_le_left _ _
  have hur : 1 < roundRadius u ∧ u.2 < 0 := hu.2
  have hmmm : 1 < m ^ 2 := by nlinarith
  have hfirst : JoinedIn (panel false 0) u (u.1,m) := by
    let f : ℝ → ℝ × ℝ := fun t ↦ (u.1,mix t u.2 m)
    have hc : Continuous f := by unfold f mix; fun_prop
    refine JoinedIn.ofLine hc.continuousOn (by simp [f,mix]) (by simp [f,mix]) ?_
    rintro _ ⟨t,ht,rfl⟩
    have hmono := mix_le ht (x := u.2) (y := m) le_rfl hmu
    have hneg := hmono.trans_lt hur.2
    have hsq := (sq_le_sq₀ (neg_nonneg.mpr hur.2.le) (neg_nonneg.mpr hneg.le)).2
      (neg_le_neg hmono)
    rw [neg_sq,neg_sq] at hsq
    refine ⟨lower_mem ?_,?_⟩
    · change 2*u.1^2-1+mix t u.2 m/2 ≤ -cutoff
      linarith [lower_height hu.1]
    · refine ⟨?_,hneg⟩
      change 1 < u.1 ^ 2 + mix t u.2 m ^ 2
      have hr := hur.1
      unfold roundRadius at hr
      linarith
  have hsecond : JoinedIn (panel false 0) (u.1,m) (0,m) := by
    let f : ℝ → ℝ × ℝ := fun t ↦ (mix t u.1 0,m)
    have hc : Continuous f := by unfold f mix; fun_prop
    refine JoinedIn.ofLine hc.continuousOn (by simp [f,mix]) (by simp [f,mix]) ?_
    rintro _ ⟨t,ht,rfl⟩
    have hsq := (mix_sq_le ht u.1 0).trans (mix_le ht le_rfl (by simpa using sq_nonneg u.1))
    refine ⟨lower_mem ?_,?_⟩
    · change 2 * mix t u.1 0 ^ 2 - 1 + m/2 ≤ -cutoff
      have h := lower_height hfirst.target_mem.1
      change 2 * u.1 ^ 2 - 1 + m/2 ≤ -cutoff at h
      linarith
    · change 1 < mix t u.1 0 ^ 2 + m^2 ∧ m < 0
      constructor
      · linarith [sq_nonneg (mix t u.1 0)]
      · linarith
  have hthird : JoinedIn (panel false 0) (0,m) (0,-3/2) := by
    let f : ℝ → ℝ × ℝ := fun t ↦ (0,mix t m (-3/2))
    have hc : Continuous f := by unfold f mix; fun_prop
    refine JoinedIn.ofLine hc.continuousOn (by simp [f,mix]) (by simp [f,mix]) ?_
    rintro _ ⟨t,ht,rfl⟩
    have hb := (mix_flip ht hm).2
    refine ⟨lower_mem ?_,?_⟩
    · change 2 * (0 : ℝ)^2 - 1 + mix t m (-3/2)/2 ≤ -cutoff
      norm_num [cutoff]
      linarith
    · change 1 < (0 : ℝ)^2 + mix t m (-3/2)^2 ∧ mix t m (-3/2) < 0
      constructor <;> nlinarith
  exact hfirst.trans (hsecond.trans hthird)

private theorem lowerOuterPositive_join (u : ℝ × ℝ) (hu : u ∈ panel false 1) :
    JoinedIn (panel false 1) u (0,3/2) := by
  let f : ℝ → ℝ × ℝ := fun t ↦ (Real.sqrt (1-t) * u.1,mix t u.2 (3/2))
  have hc : Continuous f := by unfold f mix; fun_prop
  refine JoinedIn.ofLine hc.continuousOn (by simp [f,mix]) (by simp [f,mix]) ?_
  rintro _ ⟨t,ht,rfl⟩
  have hur : 1 < roundRadius u ∧ 0 < u.2 := hu.2
  have hux : u.1 ^ 2 ≤ 1/2 := by
    have hh := lower_height hu.1
    norm_num [cutoff] at hh
    linarith [hur.2]
  have hus : 1/2 < u.2 := by
    by_contra! h
    have hb := (sq_le_sq₀ hur.2.le (by norm_num : (0 : ℝ) ≤ 1/2)).2 h
    have hr := hur.1
    unfold roundRadius at hr
    nlinarith
  have hX : (f t).1 ^ 2 = mix t (u.1 ^ 2) 0 := by
    change (Real.sqrt (1-t) * u.1) ^ 2 = _
    rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr ht.2)]
    simp [mix]
  refine ⟨lower_mem ?_,?_,mix_pos ht hur.2 (by norm_num)⟩
  · rw [hX]
    change 2 * mix t (u.1 ^ 2) 0 - 1 + mix t u.2 (3/2)/2 ≤ -cutoff
    rw [sq_linear_height]
    exact mix_le ht (lower_height hu.1) (by norm_num [cutoff])
  · change 1 < (f t).1 ^ 2 + mix t u.2 (3/2) ^ 2
    rw [hX]
    by_cases h : 1 ≤ u.2
    · rcases ht.1.eq_or_lt with hzero | hp
      · have : t = 0 := hzero.symm
        subst t
        simpa [mix,roundRadius] using hur.1
      · have hh : 1 < mix t u.2 (3/2) := by
          have a := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h)
          have b := mul_pos hp (by norm_num : (0 : ℝ) < 3/2-1)
          unfold mix
          linarith
        have hsq := (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith)).2 hh
        have hx := mix_nonneg ht (sq_nonneg u.1) (by norm_num : (0 : ℝ) ≤ 0)
        nlinarith
    · have hdelta : 1/2 ≤ 3/2-u.2 := by linarith
      have hg : (1:ℝ) * (1/2) ≤ (2*u.2) * (3/2-u.2) :=
        mul_le_mul (by linarith) hdelta (by norm_num) (by linarith)
      have hd : 0 ≤ 2*u.2*(3/2-u.2) - u.1^2 := by linarith
      have hp := mul_nonneg ht.1 hd
      have hq := sq_nonneg (t*(3/2-u.2))
      have he : mix t (u.1^2) 0 + mix t u.2 (3/2)^2 =
          u.1^2 + u.2^2 + t*(2*u.2*(3/2-u.2)-u.1^2)+(t*(3/2-u.2))^2 := by
        unfold mix
        ring
      rw [he]
      have hr := hur.1
      unfold roundRadius at hr
      linarith

private theorem panel_join_mark (b : Bool) (i : Fin 3) {u : ℝ × ℝ} (hu : u ∈ panel b i) :
    JoinedIn (panel b i) u (roundCutMark b i) := by
  have hv := roundCutMark_panel b i
  cases b <;> fin_cases i
  · exact lowerOuterNegative_join u hu
  · exact lowerOuterPositive_join u hu
  · exact lowerInner_join hu hv
  · have hu' : u ∈ roundBase true ∧ roundRadius u < 1 ∧ u.1 < 0 := hu
    have hv' : roundCutMark true 0 ∈ roundBase true ∧
        roundRadius (roundCutMark true 0) < 1 ∧ (roundCutMark true 0).1 < 0 := hv
    refine upperInner_join (-1) (by norm_num) ?_ ?_ ?_
    · simpa using hu'
    · simpa using hv'
    · intro w hw
      show w ∈ panel true 0
      exact ⟨hw.1,hw.2.1,by simpa using hw.2.2⟩
  · have hu' : u ∈ roundBase true ∧ roundRadius u < 1 ∧ 0 < u.1 := hu
    have hv' : roundCutMark true 1 ∈ roundBase true ∧
        roundRadius (roundCutMark true 1) < 1 ∧ 0 < (roundCutMark true 1).1 := hv
    refine upperInner_join 1 (by norm_num) ?_ ?_ ?_
    · simpa using hu'
    · simpa using hv'
    · intro w hw
      show w ∈ panel true 1
      exact ⟨hw.1,hw.2.1,by simpa using hw.2.2⟩
  · exact upperOuter_join u hu

/-- Label the three planar components in the upper or lower height half. -/
def roundCutComponent (b : Bool) (u : roundCut b) : Fin 3 :=
  Classical.choose (exists_panel u.property)

private theorem component_panel (b : Bool) (u : roundCut b) :
    u.val ∈ panel b (roundCutComponent b u) := Classical.choose_spec (exists_panel u.property)

private theorem component_eq_iff (b : Bool) (u : roundCut b) (i : Fin 3) :
    roundCutComponent b u = i ↔ u.val ∈ panel b i :=
  ⟨fun h ↦ h ▸ component_panel b u,fun h ↦ panel_unique (component_panel b u) h⟩

theorem continuous_roundCutComponent (b : Bool) : Continuous (roundCutComponent b) := by
  refine (IsLocallyConstant.iff_continuous _).mp (IsLocallyConstant.iff_isOpen_fiber.mpr ?_)
  intro i
  let inBase : roundCut b → roundBase b := fun u ↦ ⟨u.val,u.property.1⟩
  have hc : Continuous inBase := continuous_subtypeVal.subtype_mk _
  convert (isOpen_panel b i).preimage hc using 1
  ext u
  exact component_eq_iff b u i

@[simp]
theorem roundCutComponent_mark (b : Bool) (i : Fin 3) :
    roundCutComponent b ⟨roundCutMark b i,roundCutMark_mem b i⟩ = i :=
  (component_eq_iff b _ i).2 (roundCutMark_panel b i)

/-- Every point joins the selected mark in its own planar component. -/
theorem roundCut_join_mark (b : Bool) (u : roundCut b) :
    JoinedIn (roundCut b) u.val (roundCutMark b (roundCutComponent b u)) :=
  (panel_join_mark b _ (component_panel b u)).mono (panel_subset b _)

/-- The labels distinguish precisely the three path components of the planar cut. -/
theorem roundCut_joined_iff (b : Bool) (u v : roundCut b) :
    JoinedIn (roundCut b) u.val v.val ↔ roundCutComponent b u = roundCutComponent b v := by
  constructor
  · intro h
    let γ : Path u v := h.joined_subtype.somePath
    have he := TotallyDisconnectedSpace.eq_of_continuous
      (roundCutComponent b ∘ γ) ((continuous_roundCutComponent b).comp γ.continuous) 0 1
    simpa [Function.comp_def,γ] using he
  · intro h
    exact (roundCut_join_mark b u).trans (by simpa only [h] using (roundCut_join_mark b v).symm)

/-- In the upper half, the two inner components are read by real sign. -/
theorem roundCutComponent_upper (u : roundCut true) :
    roundCutComponent true u =
      if roundRadius u.val < 1 then (if u.val.1 < 0 then 0 else 1) else 2 := by
  by_cases hr : roundRadius u.val < 1
  · rw [ite_eq_left hr]
    by_cases hx : u.val.1 < 0
    · rw [ite_eq_left hx]
      exact (component_eq_iff true u 0).2 ⟨u.property.1,hr,hx⟩
    · rw [ite_eq_right hx]
      have hp := lt_of_le_of_ne (le_of_not_gt hx) (upper_inner_x_ne_zero u.property.1 hr).symm
      exact (component_eq_iff true u 1).2 ⟨u.property.1,hr,hp⟩
  · rw [ite_eq_right hr]
    exact (component_eq_iff true u 2).2 ⟨u.property.1,
      lt_of_le_of_ne (le_of_not_gt hr) u.property.2.symm⟩

/-- In the lower half, the two exterior components are read by the second coordinate sign. -/
theorem roundCutComponent_lower (u : roundCut false) :
    roundCutComponent false u =
      if 1 < roundRadius u.val then (if u.val.2 < 0 then 0 else 1) else 2 := by
  by_cases hr : 1 < roundRadius u.val
  · rw [ite_eq_left hr]
    by_cases hs : u.val.2 < 0
    · rw [ite_eq_left hs]
      exact (component_eq_iff false u 0).2 ⟨u.property.1,hr,hs⟩
    · rw [ite_eq_right hs]
      have hp := lt_of_le_of_ne (le_of_not_gt hs) (lower_outer_s_ne_zero u.property.1 hr).symm
      exact (component_eq_iff false u 1).2 ⟨u.property.1,hr,hp⟩
  · rw [ite_eq_right hr]
    exact (component_eq_iff false u 2).2 ⟨u.property.1,
      lt_of_le_of_ne (le_of_not_gt hr) u.property.2⟩

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
