module

public import ExoticS4.Lib.Movie.ExceptionalModelFamily

/-!
# The triple-height modulus of the MM10 flag

F l.599–601 and Bar-Natan Fig. 12, l.1285–1291 and 1313–1319.
Changing the height coefficient of the fourth affine plane leaves the
four central planar directions fixed. The derivatives of the labelled
triple heights distinguish the new parameters under exact flag changes.
The whole positive chamber has the same strict event order.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalQuadruple

open Set Filter
open scoped ContDiff Topology

/-- Vary the fourth sheet's height coefficient to `-r`, keeping all
three other equations and the planar slope `m`. -/
def heightSlopeSheet (m r s : ℝ) (i : Fin 4) (q : Plane) : Ambient :=
  sheet m (s + (1 - r) * q.2) i q

/-- The four exact planar equations for the two-parameter family. -/
def heightSlopeEquation (m r s t : ℝ) (i : Fin 4) (p : Plane) : ℝ :=
  sheetEquation m (s + (1 - r) * t) t i p

/-- The level equations are the equations of the actual lifted sheets. -/
theorem mem_heightSlopeSheet_iff (m r s t : ℝ) (i : Fin 4) (p : Plane) :
    (∃ u, (heightSlopeSheet m r s i (u, t)).1.1 = p) ↔
      heightSlopeEquation m r s t i p = 0 :=
  mem_projected_sheet_iff m (s + (1 - r) * t) t i p

/-- The fourth sheet still meets all the others only at the central
quadruple point. -/
theorem heightSlope_quadruple_iff (m r s t : ℝ) (p : Plane) :
    (∀ i, heightSlopeEquation m r s t i p = 0) ↔ s = 0 ∧ t = 0 ∧ p = 0 := by
  rw [show (∀ i, heightSlopeEquation m r s t i p = 0) ↔
    (∀ i, sheetEquation m (s + (1 - r) * t) t i p = 0) from Iff.rfl, quadruple_iff]
  grind

/-- Regular four-fold incidence is the original invertible system preceded
by a shear of the outer parameter against the movie height. -/
def heightSlopeCoordinates (m r : ℝ) : ((ℝ × ℝ) × Plane) ≃ₗ[ℝ] ((ℝ × ℝ) × Plane) :=
  let shear : ((ℝ × ℝ) × Plane) ≃ₗ[ℝ] ((ℝ × ℝ) × Plane) :=
    { toFun := fun z => ((z.1.1 + (1 - r) * z.1.2, z.1.2), z.2)
      invFun := fun z => ((z.1.1 - (1 - r) * z.1.2, z.1.2), z.2)
      left_inv := fun z => Prod.ext (Prod.ext (by dsimp; ring) rfl) rfl
      right_inv := fun z => Prod.ext (Prod.ext (by dsimp; ring) rfl) rfl
      map_add' := fun x y => Prod.ext (Prod.ext (by dsimp; ring) rfl) rfl
      map_smul' := fun x y => Prod.ext (Prod.ext (by dsimp; ring) rfl) rfl }
  shear.trans (incidenceCoordinates m)

/-- The four components of the invertible incidence coordinates are the
four sheet equations in the model readout. -/
theorem heightSlopeCoordinates_apply (m r : ℝ) (z : (ℝ × ℝ) × Plane) :
    heightSlopeCoordinates m r z =
      ((heightSlopeEquation m r z.1.1 z.1.2 0 z.2,
        heightSlopeEquation m r z.1.1 z.1.2 1 z.2),
        (heightSlopeEquation m r z.1.1 z.1.2 2 z.2,
          heightSlopeEquation m r z.1.1 z.1.2 3 z.2)) := by
  rfl

/-- A flag-preserving linear change of the outer parameter and height.
The first coordinate depends only on outer time. -/
def affineFlagChange (a b k : ℝ) (hb : b ≠ 0) (hk : k ≠ 0) :
    (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (k * z.1, a * z.1 + b * z.2)
  invFun z := (z.1 / k, (z.2 - a * (z.1 / k)) / b)
  left_inv z := by ext <;> dsimp <;> field_simp [hb, hk] <;> ring
  right_inv z := by ext <;> dsimp <;> field_simp [hb, hk] <;> ring
  map_add' x y := by ext <;> simp <;> ring
  map_smul' x y := by ext <;> simp <;> ring

/-- Exact flag normalization of an affine arrangement once its first three
central planar lines are in horizontal, vertical and diagonal position.
The two remaining coefficients are read by the normalizing height and outer
parameter. The four equations are preserved with their given labels. -/
theorem heightSlope_normalizes_affine (m a b c d s t : ℝ) (hb : b ≠ 0)
    (hk : d - c * a / b ≠ 0) (i : Fin 4) (p : Plane) :
    let z := affineFlagChange a b (d - c * a / b) hb hk (s, t)
    heightSlopeEquation m (-c / b) z.1 z.2 i p =
      match i with
      | 0 => p.2
      | 1 => p.1
      | 2 => p.2 - p.1 - (a * s + b * t)
      | 3 => p.2 - m * p.1 - c * t - d * s := by
  fin_cases i <;> simp only [heightSlopeEquation, affineFlagChange, sheetEquation]
  all_goals try rfl
  change p.2 - m * p.1 + (a * s + b * t) -
      ((d - c * a / b) * s + (1 - -c / b) * (a * s + b * t)) =
    p.2 - m * p.1 - c * t - d * s
  field_simp [hb]
  ring

/-- The triple heights of the two-parameter model, indexed by omitted sheet. -/
def heightSlopeTriple (m r s : ℝ) : Fin 4 → ℝ
  | 0 => s / (r + 1)
  | 1 => s / (m + r)
  | 2 => s / r
  | 3 => 0

/-- The corresponding planar concurrence points, indexed by omitted sheet. -/
def heightSlopePoint (m r s : ℝ) : Fin 4 → Plane
  | 0 => (0, heightSlopeTriple m r s 0)
  | 1 => (-heightSlopeTriple m r s 1, 0)
  | 2 => (0, 0)
  | 3 => (0, 0)

/-- The four unchanged omission labels describe the actual triple points. -/
theorem heightSlope_triple_iff {m r : ℝ} (hm : 1 < m) (hr : 0 < r) (s t : ℝ)
    (p : Plane) (i : Fin 4) :
    (∀ j, j ≠ i → heightSlopeEquation m r s t j p = 0) ↔
      t = heightSlopeTriple m r s i ∧ p = heightSlopePoint m r s i := by
  have hm' : 0 < m := by linarith
  have hmr : 0 < m + r := add_pos hm' hr
  have hr1 : 0 < r + 1 := by positivity
  fin_cases i <;>
    simp [heightSlopeEquation, Fin.forall_fin_succ, sheetEquation, heightSlopeTriple,
      heightSlopePoint, Prod.ext_iff, eq_div_iff hr.ne', eq_div_iff hmr.ne', eq_div_iff hr1.ne'] <;>
    try grind
  constructor
  · rintro ⟨hx, hy, hl⟩
    have hyt : p.2 = t := by simpa [hx, sub_eq_zero] using hy
    have ht : t * (r + 1) = s := by
      rw [hx, hyt, mul_zero, sub_zero] at hl
      linear_combination hl
    exact ⟨ht, hx, hyt ▸ ht⟩
  · rintro ⟨ht, hx, hy⟩
    have hyt : p.2 = t := mul_right_cancel₀ hr1.ne' (hy.trans ht.symm)
    refine ⟨hx, by simp [hx, hyt], ?_⟩
    rw [hx, hyt, mul_zero, sub_zero]
    linear_combination ht

/-- The positive side always has the four R3 levels in order `3,1,0,2`. -/
theorem heightSlope_order_pos {m r s : ℝ} (hm : 1 < m) (hr : 0 < r) (hs : 0 < s) :
    heightSlopeTriple m r s 3 < heightSlopeTriple m r s 1 ∧
      heightSlopeTriple m r s 1 < heightSlopeTriple m r s 0 ∧
      heightSlopeTriple m r s 0 < heightSlopeTriple m r s 2 := by
  have hm' : 0 < m := by linarith
  simp only [heightSlopeTriple]
  exact ⟨div_pos hs (add_pos hm' hr),
    div_lt_div_of_pos_left hs (by positivity) (by linarith),
    div_lt_div_of_pos_left hs hr (by linarith)⟩

/-- The negative side has the opposite order throughout the chamber. -/
theorem heightSlope_order_neg {m r s : ℝ} (hm : 1 < m) (hr : 0 < r) (hs : s < 0) :
    heightSlopeTriple m r s 2 < heightSlopeTriple m r s 0 ∧
      heightSlopeTriple m r s 0 < heightSlopeTriple m r s 1 ∧
      heightSlopeTriple m r s 1 < heightSlopeTriple m r s 3 := by
  have h := heightSlope_order_pos hm hr (neg_pos.mpr hs)
  exact ⟨by simpa [heightSlopeTriple, neg_div] using neg_lt_neg h.2.2,
    by simpa [heightSlopeTriple, neg_div] using neg_lt_neg h.2.1,
    by simpa [heightSlopeTriple, neg_div] using neg_lt_neg h.1⟩

/-- At the quadruple point the planar directions are independent of the
triple-height modulus. -/
theorem heightSlope_central (m r : ℝ) (i : Fin 4) (u : ℝ) :
    (heightSlopeSheet m r 0 i (u, 0)).1.1 = u • direction m i := by
  simpa [heightSlopeSheet] using central_strand m i u

/-- The entire planar still of each sheet has the same tangent direction
at every height and every outer parameter. -/
theorem heightSlopePlanar_deriv (m r s t u : ℝ) (i : Fin 4) :
    HasDerivAt (fun v => (heightSlopeSheet m r s i (v, t)).1.1) (direction m i) u := by
  have ha (v : ℝ) :
      (heightSlopeSheet m r s i (v, t)).1.1 =
        (heightSlopeSheet m r s i (0, t)).1.1 + v • direction m i := by
    fin_cases i <;> simp [heightSlopeSheet, sheet, direction, mul_comm, add_comm, add_assoc,
      sub_eq_add_neg]
  simpa only [one_smul] using
    (((hasDerivAt_id u).smul_const (direction m i)).const_add
      (heightSlopeSheet m r s i (0, t)).1.1).congr_of_eventuallyEq (Eventually.of_forall ha)

/-- With increasing source coordinates and fixed sheet order, all the
crossing determinant signs are the signs at the reference slope 2. -/
theorem heightSlope_crossing_sign {m r s t u v : ℝ} (hm : 1 < m) (i j : Fin 4) :
    0 < planarDet (deriv (fun x => (heightSlopeSheet m r s i (x, t)).1.1) u)
      (deriv (fun x => (heightSlopeSheet m r s j (x, t)).1.1) v) ↔
    0 < planarDet (direction 2 i) (direction 2 j) := by
  rw [(heightSlopePlanar_deriv m r s t u i).deriv, (heightSlopePlanar_deriv m r s t v j).deriv]
  fin_cases i <;> fin_cases j <;> norm_num [planarDet, direction] <;> linarith

private theorem heightSlopeTriple_mul (m r s : ℝ) (i : Fin 4) :
    heightSlopeTriple m r s i = s * heightSlopeTriple m r 1 i := by
  fin_cases i <;> simp [heightSlopeTriple, div_eq_mul_inv]

/-- Any common affine change of the labelled triple-height derivatives
preserves the fourth sheet's height coefficient. The order and the origin
are given by the omission labels. -/
theorem heightSlope_eq_of_affine {m r m' r' offset slope : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : ∀ i, heightSlopeTriple m' r' 1 i = offset + slope * heightSlopeTriple m r 1 i) :
    r = r' := by
  have ho : offset = 0 := by simpa [heightSlopeTriple] using (h 3).symm
  have h₂ := h 2
  have h₀ := h 0
  have hr₁ : 0 < r + 1 := by positivity
  have hr'₁ : 0 < r' + 1 := by positivity
  simp only [heightSlopeTriple, ho, zero_add] at h₂ h₀
  field_simp [hr.ne', hr'.ne'] at h₂
  field_simp [hr₁.ne', hr'₁.ne'] at h₀
  have hs : slope = 1 := by nlinarith
  simpa [hs] using h₂

/-- The exact projected flag change induces one affine transformation of
all four triple-height slopes. Consequently it preserves `r`, even if its
planar part has already matched the invariant `m`. -/
theorem heightSlope_eq_of_flag_change {m r m' r' a : ℝ} {σ : ℝ → ℝ}
    {T : ℝ × ℝ → ℝ} {L : (ℝ × ℝ) →L[ℝ] ℝ}
    (hr : 0 < r) (hr' : 0 < r') (ha : a ≠ 0)
    (hσ : HasDerivAt σ a 0) (hT : HasFDerivAt T L 0)
    (h : ∀ i, (fun s => T (s, heightSlopeTriple m r s i)) =ᶠ[𝓝 0]
      (fun s => heightSlopeTriple m' r' (σ s) i)) :
    r = r' := by
  apply heightSlope_eq_of_affine (m := m) (m' := m') hr hr'
    (offset := L (1, 0) / a) (slope := L (0, 1) / a)
  intro i
  let c := heightSlopeTriple m r 1 i
  let c' := heightSlopeTriple m' r' 1 i
  have hpath : HasDerivAt (fun s => (s, heightSlopeTriple m r s i)) (1, c) 0 := by
    have hp : HasDerivAt (fun s : ℝ => (s, s * c)) (1, c) 0 := by
      simpa only [one_mul, id_eq] using (hasDerivAt_id 0).prodMk ((hasDerivAt_id 0).mul_const c)
    exact hp.congr_of_eventuallyEq
      (.of_forall fun s => Prod.ext rfl (heightSlopeTriple_mul m r s i))
  have h0 : (0, heightSlopeTriple m r 0 i) = (0 : ℝ × ℝ) := by
    rw [heightSlopeTriple_mul, zero_mul]
    rfl
  have hsource := hT.comp_hasDerivAt_of_eq 0 hpath h0.symm
  have htarget : HasDerivAt (fun s => heightSlopeTriple m' r' (σ s) i) (a * c') 0 :=
    (hσ.mul_const c').congr_of_eventuallyEq
      (.of_forall fun s => heightSlopeTriple_mul m' r' (σ s) i)
  have hd : L (1, c) = a * c' := (hsource.congr_of_eventuallyEq (h i).symm).unique htarget
  have hsplit : L (1, c) = L (1, 0) + c * L (0, 1) := by
    rw [show ((1 : ℝ), c) = (1, 0) + c • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
      map_smul, smul_eq_mul]
  change c' = L (1, 0) / a + L (0, 1) / a * c
  field_simp
  linarith

/-- A connected family containing the old MM10 slope chamber as the slice
`r=1`. The two moduli vary independently on this chamber. -/
def heightSlopeFamily : ExceptionalModel.Family where
  Parameter := ↥(Ioi (1 : ℝ) ×ˢ Ioi (0 : ℝ))
  topology := inferInstance
  preconnected := isPreconnected_iff_preconnectedSpace.mp
    ((isConnected_Ioi (a := (1 : ℝ))).prod (isConnected_Ioi (a := (0 : ℝ)))).isPreconnected
  reference := ⟨(2, 1), by norm_num⟩
  count := 4
  sheet p s i z := ExceptionalModel.pack (heightSlopeSheet p.val.1 p.val.2 s i z)
  smooth p i := by
    let F (z : ℝ × Plane) := (z.1 + (1 - p.val.2) * z.2.2, z.2)
    have hF : ContDiff ℝ ∞ F := by
      dsimp only [F]
      fun_prop
    exact (show ContDiff ℝ ∞ ExceptionalModel.pack by fun_prop [ExceptionalModel.pack]).comp
      ((smooth_sheet p.val.1 i).comp hF)
  continuous i := by
    fin_cases i <;> simp only [heightSlopeSheet, sheet, ExceptionalModel.pack] <;> fun_prop

/-- In the slice `r=1` the sheets are literally the previous MM10 sheets. -/
theorem heightSlopeSheet_one (m s : ℝ) (i : Fin 4) (q : Plane) :
    heightSlopeSheet m 1 s i q = sheet m s i q := by
  simp [heightSlopeSheet]

/-- The reference is the same collection of lifted charts as in the
original MM10 catalogue. -/
theorem heightSlopeFamily_reference_charts :
    heightSlopeFamily.charts heightSlopeFamily.reference =
      ExceptionalModel.charts .quadruple ⟨2, by norm_num⟩ := by
  change (⟨4, fun s i z => ExceptionalModel.pack (heightSlopeSheet 2 1 s i z)⟩ :
      ExceptionalModel.Charts) =
    ⟨4, fun s i z => ExceptionalModel.pack (sheet 2 s i z)⟩
  simp only [heightSlopeSheet_one]

/-- The full two-parameter chamber is contractible. -/
theorem contractible_heightSlopeFamily : ContractibleSpace heightSlopeFamily.Parameter := by
  change ContractibleSpace ↥(Ioi (1 : ℝ) ×ˢ Ioi (0 : ℝ))
  exact ((convex_Ioi (𝕜 := ℝ) (1 : ℝ)).prod (convex_Ioi (𝕜 := ℝ) (0 : ℝ))).contractibleSpace
    ⟨(2, 1), by norm_num⟩

end ExoticS4.Movie.ExceptionalQuadruple
