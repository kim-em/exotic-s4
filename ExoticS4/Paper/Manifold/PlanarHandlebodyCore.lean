import ExoticS4.Paper.Manifold.PlanarHandlebodyHandles

/-!
# Contractibility of the core of the planar handle decomposition

At X 1489–1496, the explicit planar core contracts vertically onto the lower
outer semicircle. Its product with the interval is therefore contractible,
which supplies the remaining hypothesis for the closed-handle van Kampen
theorem. A homeomorphism of the compact core with a three-ball is a stronger
statement and is not inferred merely from this contraction.
-/

open TauCeti Set Topology Function
open scoped unitInterval ContinuousMap

noncomputable section
namespace ExoticS4.KnotBar.PlanarHandlebody

private theorem radius_pos (g : ℕ) : 0 < outerRadius g := by
  unfold outerRadius
  positivity

private theorem norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private theorem own_norm_sq {g : ℕ} (i : Fin g) (z : ℂ) :
    ‖z - holeCenter i‖ ^ 2 = (z.re - cutAbscissa i) ^ 2 + z.im ^ 2 := by
  simp only [norm_sq, Complex.sub_re, Complex.sub_im, holeCenter,
    Complex.ofReal_re, Complex.ofReal_im, sub_zero, cutAbscissa]

/-- The closed interval of horizontal coordinates of the planar core
(X 1489–1496). -/
def CoreInterval (g : ℕ) := Icc (-outerRadius g) (outerRadius g)

/-- Horizontal projection from the planar core (X 1489–1496). -/
def coreProjection (g : ℕ) : C(PlanarCore g, CoreInterval g) :=
  ⟨fun z => ⟨z.val.val.re, by
    have h := (Complex.abs_re_le_norm z.val.val).trans z.val.property.1
    exact abs_le.mp h⟩, by fun_prop⟩

/-- The lower outer semicircle, with its horizontal parameter (X 1489–1496). -/
def coreBottom (g : ℕ) (x : CoreInterval g) : ℂ :=
  ⟨x.val, -Real.sqrt (outerRadius g ^ 2 - x.val ^ 2)⟩

private theorem bottom_radicand (g : ℕ) (x : CoreInterval g) :
    0 ≤ outerRadius g ^ 2 - x.val ^ 2 := by
  have hx : |x.val| ≤ outerRadius g := abs_le.mpr x.property
  have hs := (sq_le_sq₀ (abs_nonneg x.val) (radius_pos g).le).mpr hx
  nlinarith [sq_abs x.val]

/-- The parametrized semicircle lies on the outer boundary (X 1489–1496). -/
theorem coreBottom_norm (g : ℕ) (x : CoreInterval g) :
    ‖coreBottom g x‖ = outerRadius g := by
  have hs := Real.sq_sqrt (bottom_radicand g x)
  have hn := norm_sq (coreBottom g x)
  change ‖coreBottom g x‖ ^ 2 = x.val ^ 2 + (-Real.sqrt _) ^ 2 at hn
  nlinarith [norm_nonneg (coreBottom g x), radius_pos g]

private theorem bottom_mem_region (g : ℕ) (x : CoreInterval g) :
    coreBottom g x ∈ Region g := by
  refine ⟨(coreBottom_norm g x).le, fun i => ?_⟩
  have ht : ‖coreBottom g x‖ ≤ ‖coreBottom g x - holeCenter i‖ + ‖holeCenter i‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (coreBottom g x - holeCenter i) (holeCenter i)
  have hc : ‖holeCenter i‖ = cutAbscissa i := by
    change ‖(cutAbscissa i : ℂ)‖ = cutAbscissa i
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cutAbscissa_pos i)]
  rw [coreBottom_norm, hc] at ht
  linarith [cutAbscissa_bound i]

/-- The lower semicircle as a continuous section of the core projection
(X 1489–1496). -/
def coreSection (g : ℕ) : C(CoreInterval g, PlanarCore g) :=
  ⟨fun x => ⟨⟨coreBottom g x, bottom_mem_region g x⟩,
    fun _ => Or.inr (neg_nonpos.mpr (Real.sqrt_nonneg _))⟩, by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (show Continuous (fun x : CoreInterval g =>
          (x.val, -Real.sqrt (outerRadius g ^ 2 - x.val ^ 2))) from by fun_prop)⟩

/-- The bottom point is no higher than any point of its vertical fiber
(X 1489–1496). -/
theorem coreBottom_im_le (g : ℕ) (z : PlanarCore g) :
    (coreBottom g (coreProjection g z)).im ≤ z.val.val.im := by
  have hs := Real.sq_sqrt (bottom_radicand g (coreProjection g z))
  have hn := norm_sq z.val.val
  have hb := (sq_le_sq₀ (norm_nonneg _) (radius_pos g).le).mpr z.val.property.1
  change (Real.sqrt (outerRadius g ^ 2 - z.val.val.re ^ 2)) ^ 2 =
    outerRadius g ^ 2 - z.val.val.re ^ 2 at hs
  change -Real.sqrt (outerRadius g ^ 2 - z.val.val.re ^ 2) ≤ z.val.val.im
  nlinarith [Real.sqrt_nonneg (outerRadius g ^ 2 - z.val.val.re ^ 2)]

/-- The straight vertical deformation to the lower semicircle in ambient
complex coordinates (X 1489–1496). -/
def coreVerticalPoint (g : ℕ) (t : I) (z : PlanarCore g) : ℂ :=
  (1 - (t : ℝ)) • z.val.val + (t : ℝ) • coreBottom g (coreProjection g z)

private theorem vertical_re (g : ℕ) (t : I) (z : PlanarCore g) :
    (coreVerticalPoint g t z).re = z.val.val.re := by
  simp only [coreVerticalPoint, Complex.add_re, Complex.smul_re, smul_eq_mul,
    coreBottom, coreProjection, ContinuousMap.coe_mk]
  ring

private theorem vertical_im_le (g : ℕ) (t : I) (z : PlanarCore g) :
    (coreVerticalPoint g t z).im ≤ z.val.val.im := by
  have hb := coreBottom_im_le g z
  simp only [coreVerticalPoint, Complex.add_im, Complex.smul_im, smul_eq_mul]
  nlinarith [t.property.1]

private theorem vertical_mem_region (g : ℕ) (t : I) (z : PlanarCore g) :
    coreVerticalPoint g t z ∈ Region g := by
  refine ⟨?_, fun i => ?_⟩
  · have hz : z.val.val ∈ Metric.closedBall (0 : ℂ) (outerRadius g) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using z.val.property.1
    have hb : coreBottom g (coreProjection g z) ∈
        Metric.closedBall (0 : ℂ) (outerRadius g) := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (coreBottom_norm g (coreProjection g z)).le
    simpa only [Metric.mem_closedBall, dist_zero_right, coreVerticalPoint] using
      (convex_closedBall (0 : ℂ) (outerRadius g)) hz hb
        (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))
  · rcases z.property i with hx | hy
    · exact hx.trans (by simpa only [Complex.sub_re, holeCenter, Complex.ofReal_re,
        vertical_re, cutAbscissa] using
          Complex.abs_re_le_norm (coreVerticalPoint g t z - holeCenter i))
    · have hv := vertical_im_le g t z
      have hn := own_norm_sq i (coreVerticalPoint g t z)
      have ho := own_norm_sq i z.val.val
      rw [vertical_re] at hn
      have hg : 1 ≤ ‖z.val.val - holeCenter i‖ ^ 2 := one_le_pow₀ (z.val.property.2 i)
      nlinarith [norm_nonneg (coreVerticalPoint g t z - holeCenter i)]

/-- The vertical contraction stays in the actual core, including all strip
attaching sides (X 1489–1496). -/
def coreVerticalDeformation (g : ℕ) :
    (ContinuousMap.id (PlanarCore g)).Homotopy ((coreSection g).comp (coreProjection g)) where
  toFun p := ⟨⟨coreVerticalPoint g p.1 p.2, vertical_mem_region g p.1 p.2⟩,
    fun i => (p.2.property i).elim
      (fun hx => Or.inl (by simpa only [vertical_re] using hx))
      (fun hy => Or.inr ((vertical_im_le g p.1 p.2).trans hy))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    unfold coreVerticalPoint
    have hb : Continuous (fun p : I × PlanarCore g =>
        coreBottom g (coreProjection g p.2)) :=
      (continuous_subtypeVal.comp (continuous_subtypeVal.comp (coreSection g).continuous)).comp
        ((coreProjection g).continuous.comp continuous_snd)
    fun_prop
  map_zero_left z := by apply Subtype.ext; apply Subtype.ext; simp [coreVerticalPoint]
  map_one_left z := by apply Subtype.ext; apply Subtype.ext; simp [coreVerticalPoint, coreSection]

/-- The planar core is homotopy equivalent to the horizontal closed interval
(X 1489–1496), by the explicit vertical deformation. -/
def coreHomotopyEquiv (g : ℕ) : PlanarCore g ≃ₕ CoreInterval g where
  toFun := coreProjection g
  invFun := coreSection g
  left_inv := ⟨(coreVerticalDeformation g).symm⟩
  right_inv := by
    have he : (coreProjection g).comp (coreSection g) = ContinuousMap.id (CoreInterval g) :=
      ContinuousMap.ext fun _ => rfl
    exact he ▸ ContinuousMap.Homotopic.refl (ContinuousMap.id (CoreInterval g))

/-- The planar cut core is contractible (X 1489–1496). -/
theorem contractible_planarCore (g : ℕ) : ContractibleSpace (PlanarCore g) := by
  let : ContractibleSpace (CoreInterval g) :=
    (convex_Icc (-outerRadius g) (outerRadius g)).contractibleSpace
      ⟨0, by constructor <;> linarith [radius_pos g]⟩
  exact (coreHomotopyEquiv g).contractibleSpace

/-- The actual compact solid core is contractible (X 1489–1496).
This proves the core hypothesis needed by the closed-handle van Kampen theorem. -/
theorem contractible_solidCore (g : ℕ) : ContractibleSpace (SolidCore g) := by
  let : ContractibleSpace (PlanarCore g) := contractible_planarCore g
  let : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0, by norm_num⟩
  exact (solidCoreHomeomorph g).symm.contractibleSpace

end ExoticS4.KnotBar.PlanarHandlebody
