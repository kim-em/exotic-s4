import ExoticS4.Paper.Manifold.SatelliteSelfCuffTransitions
import ExoticS4.Paper.Manifold.SatelliteFiniteLegMatch
import ExoticS4.Paper.Manifold.GenusTwoPantsEnds

/-!
# The strict finite-leg equations on the physical satellite boundary

Choose one positive speed for the real collar axis and one smooth change
of the planar chart. The two physical parallels at signed levels minus and
plus one are exactly the fixed positive finite pants legs, pointwise and
based at the original meridian argument. These choices work at every stage
of the external rounding (X l.652–656, 864–883).
-/

open Set Topology Metric
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit PantsShear

private theorem depth_neg (v : ℝ) : slitDepth (-v) = 1-slitDepth v := by
  rw [slitDepth, slitDepth, Real.exp_neg]
  field_simp [Real.exp_ne_zero, (show Real.exp v + 1 ≠ 0 by positivity)]
  ring

/-- Smoothly rescaled signed depth on the full native middle-height interval. -/
def selfHeightHomeomorph (k : ℝ) (hk : 0 < k) : ℝ ≃ₜ InnerHeight :=
  (Homeomorph.mulLeft₀ k hk.ne').trans slitDepthHomeomorph

/-- Native height along the real self collar, with the original middle meridian at zero. -/
def selfHeight (k : ℝ) (hk : 0 < k) (v : ℝ) : InnerHeight := selfHeightHomeomorph k hk v

/-- The signed coordinate recovered from any native height. -/
theorem selfHeightHomeomorph_symm_apply (k : ℝ) (hk : 0 < k) (t : InnerHeight) :
    (selfHeightHomeomorph k hk).symm t = k⁻¹ * slitSignedDepth t.val := rfl

/-- Native wall height is smooth in the real collar parameter. -/
theorem selfHeight_smooth (k : ℝ) (hk : 0 < k) : ContDiff ℝ ∞ (fun v ↦ (selfHeight k hk v).val) :=
  slitDepth_smooth.comp (contDiff_const.mul contDiff_id)

/-- On the full native height interval the signed real inverse is smooth. -/
theorem selfHeight_symm_smooth (k : ℝ) :
    ContDiffOn ℝ ∞ (fun t ↦ k⁻¹*slitSignedDepth t) (Ioo (1/4:ℝ) (3/4)) :=
  contDiffOn_const.mul slitSignedDepth_smooth

private theorem levels {r : ℝ} (hr : 0 < r) (hu : r < 1/15) :
    ∃ (k : ℝ) (hk : 0 < k), ∀ upper : Bool,
      let t := selfHeight k hk (if upper then 1 else -1)
      onBank upper t ∧ bankRadius upper t = if upper then r⁻¹ else r := by
  let m := 4*r/(1+r)
  have he : m*(1+r) = 4*r := div_mul_cancel₀ _ (by positivity)
  have hm : 0 < m := div_pos (by positivity) (by positivity)
  have hl : m < 1/4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  let t : InnerHeight := ⟨1/2+m, by constructor <;> linarith⟩
  let k := slitDepthHomeomorph.symm t
  have hk : 0 < k := by
    change 0 < Real.log ((4*(1/2+m)-1)/(3-4*(1/2+m)))
    apply Real.log_pos
    exact (lt_div_iff₀ (by linarith)).mpr (by linarith)
  have hpos : slitDepth k = 1/2+m := congrArg Subtype.val (slitDepthHomeomorph.apply_symm_apply t)
  have hneg : slitDepth (-k) = 1/2-m := by rw [depth_neg, hpos]; ring
  refine ⟨k,hk,?_⟩
  intro upper
  cases upper
  · change slitDepth (k*(-1)) < 1/2 ∧ (1/2-slitDepth (k*(-1)))/(7/2+slitDepth (k*(-1))) = r
    rw [mul_neg_one, hneg]
    refine ⟨by linarith, (div_eq_iff (by linarith)).mpr ?_⟩
    nlinarith
  · change 1/2 < slitDepth (k*1) ∧ (9/2-slitDepth (k*1))/(slitDepth (k*1)-1/2) = r⁻¹
    rw [mul_one, hpos]
    refine ⟨by linarith, (div_eq_iff (by linarith)).mpr ?_⟩
    field_simp [hr.ne']
    nlinarith

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- The physical self cuff collar on the full real cylinder, with its native angular argument. -/
def realSelfCollar (b : Bool) (k : ℝ) (hk : 0 < k) :
    OpenPartialHomeomorph (Circle × ℝ) (boundaryFaces p hp) :=
  ((Homeomorph.refl Circle).prodCongr (selfHeightHomeomorph k hk)).toOpenPartialHomeomorph.trans (selfCollar p hp n b)

theorem realSelfCollar_apply (b : Bool) (k : ℝ) (hk : 0 < k) (w : Circle) (v : ℝ) :
    realSelfCollar p hp n b k hk (w,v) = selfCollar p hp n b (w,selfHeight k hk v) := rfl

/-- The full real cylinder is the collar source. -/
@[simp] theorem realSelfCollar_source (b : Bool) (k : ℝ) (hk : 0 < k) :
    (realSelfCollar p hp n b k hk).source = univ := by
  simp [realSelfCollar]

/-- Every choice of positive speed retains the same entire marked inner wall. -/
theorem realSelfCollar_target (b : Bool) (k : ℝ) (hk : 0 < k) :
    (realSelfCollar p hp n b k hk).target = selfBand p hp n b := by
  simp [realSelfCollar, selfCollar_target]

/-- The original middle meridian with its marked phase is the zero section. -/
theorem realSelfCollar_zero (b : Bool) (k : ℝ) (hk : 0 < k) (w : Circle) :
    realSelfCollar p hp n b k hk (w,0) = strandMeridian p hp n b w := by
  rw [realSelfCollar_apply, ← selfCollar_mid]
  have h : selfHeight k hk 0 = ⟨1/2, by norm_num⟩ := Subtype.ext (by change slitDepth (k*0)=1/2; simp)
  rw [h]

/-- The physical rounded pants chart after a smooth normalization of the planar marking. -/
def normalizedChart (s : I) (b : Bool) (e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ) :
    OpenPartialHomeomorph (boundaryFaces p hp) ℂ :=
  (roundedChart p hp n s b).trans e.toHomeomorph.toOpenPartialHomeomorph

theorem normalizedChart_source (s : I) (b : Bool) (e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ) :
    (normalizedChart p hp n s b e).source = roundedSide p hp n s b := by
  simp [normalizedChart, roundedChart_source]

theorem normalizedChart_target (s : I) (b : Bool) (e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ) (h₀ : e 0 = 0) (h₁ : e 1 = 1) :
    (normalizedChart p hp n s b e).target = PantsShear.pants := by
  rw [normalizedChart, OpenPartialHomeomorph.trans_target, roundedChart_target]
  change univ ∩ e.symm ⁻¹' PantsShear.pants = _
  rw [univ_inter]
  ext z
  obtain ⟨x, rfl⟩ := e.surjective z
  change (e.symm (e x) ≠ 0 ∧ e.symm (e x) ≠ 1) ↔ e x ≠ 0 ∧ e x ≠ 1
  rw [e.symm_apply_apply]
  have H (i : ℂ) (hi : e i = i) : x ≠ i ↔ e x ≠ i :=
    ⟨fun hx he ↦ hx (e.injective (he.trans hi.symm)), fun hx he ↦ hx (he ▸ hi)⟩
  exact and_congr (H 0 h₀) (H 1 h₁)

private theorem coordinate_signed (b upper : Bool) (c : ℂ) (w : Circle) (t : InnerHeight) :
    bankCoordinate b upper c ((w:ℂ),t.val) =
      (1-(bankRadius upper t : ℂ)*(w:ℂ)/(if b then -c else c))⁻¹ := by
  cases b <;> simp [bankCoordinate, mul_neg, div_neg, neg_div]

/-- The polar distance to the chosen finite puncture before normalization by the outer parallel. -/
def bankParameter (upper : Bool) (t : InnerHeight) : ℝ :=
  if upper then (bankRadius upper t)⁻¹ else bankRadius upper t

private theorem bankParameter_pos (upper : Bool) (t : InnerHeight) (ht : onBank upper t) : 0 < bankParameter upper t := by
  cases upper
  · have hh : t.val < 1/2 := ht
    exact div_pos (by linarith) (by linarith [t.property.1])
  · have hh : 1/2 < t.val := ht
    exact inv_pos.mpr (div_pos (by linarith [t.property.2]) (by linarith))

/-- The normalized pants chart is exactly polar-linear over both entire native wall
neighborhoods, with the original meridian argument on one bank and its inverse on the other. -/
theorem exists_linearSelfBanks (b : Bool) :
    ∃ (R : ℝ) (_ : R ∈ Ioo (0:ℝ) (1/15)) (e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ), e 0 = 0 ∧ e 1 = 1 ∧
      EqOn e id (ball 0 (1/3) ∪ ball 1 (1/3))ᶜ ∧
      ∀ (s : I) (upper : Bool) (t : InnerHeight), onBank upper t → bankParameter upper t ≤ R → ∀ w : Circle,
        (normalizedChart p hp n s b e) (selfCollar p hp n b (w,t)) =
          if upper then ((bankParameter upper t/R : ℝ):ℂ)*((w⁻¹:Circle):ℂ)/4
          else 1+((bankParameter upper t/R : ℝ):ℂ)*(w:ℂ)/4 := by
  let c := bankScale p hp n b
  let d := if b then -c else c
  have hd : d ≠ 0 := by cases b <;> simpa [d,c] using bankScale_ne_zero p hp n _
  obtain ⟨B,hB,H⟩ := exists_linearFiniteMeridians d hd
  let R := min B (1/15)/2
  have hR : 0 < R := div_pos (lt_min hB (by norm_num)) (by norm_num)
  have hb : R < B := by dsimp [R]; linarith [min_le_left B (1/15)]
  have hu : R < 1/15 := by dsimp [R]; linarith [min_le_right B (1/15)]
  obtain ⟨e,h₀,h₁,hf,he⟩ := H hR hb
  refine ⟨R,⟨hR,hu⟩,e,h₀,h₁,hf,?_⟩
  intro s upper t ht htr w
  have h := he (bankParameter_pos upper t ht) htr w
  change e ((roundedChart p hp n s b) (selfCollar p hp n b (w,t))) = _
  rw [roundedChart_selfCollar p hp n s b upper w t ht, coordinate_signed]
  cases upper
  · exact h.1
  · simpa only [bankParameter, ite_true, Complex.ofReal_inv, inv_inv] using h.2

/-- The strict finite leg relations of the pants decomposition on the actual physical self collars.
One planar normalization and one positive real speed serve the entire external rounding. -/
theorem exists_strictSelfLegs (b : Bool) :
    ∃ (k : ℝ) (hk : 0 < k) (e : ℂ ≃ₘ⟮𝓘(ℝ,ℂ), 𝓘(ℝ,ℂ)⟯ ℂ), e 0 = 0 ∧ e 1 = 1 ∧
      EqOn e id (ball 0 (1/3) ∪ ball 1 (1/3))ᶜ ∧
      ∀ (s : I) (upper : Bool) (u : I),
        (normalizedChart p hp n s b e).symm (legLoop (if upper then 0 else 1) u) =
          realSelfCollar p hp n b k hk
            ((if upper then Circle.expLoop.symm u else Circle.expLoop u), if upper then 1 else -1) := by
  obtain ⟨r,hr,e,h₀,h₁,hf,he⟩ := exists_linearSelfBanks p hp n b
  obtain ⟨k,hk,hk'⟩ := levels hr.1 hr.2
  refine ⟨k,hk,e,h₀,h₁,hf,?_⟩
  intro s upper u
  let w := if upper then Circle.expLoop.symm u else Circle.expLoop u
  let v : ℝ := if upper then 1 else -1
  let t := selfHeight k hk v
  have ht : onBank upper t ∧ bankRadius upper t = if upper then r⁻¹ else r := hk' upper
  let x := selfCollar p hp n b (w,t)
  have hx : x ∈ (normalizedChart p hp n s b e).source :=
    ⟨selfCollar_mem_roundedChart p hp n s b upper w t ht.1, mem_univ _⟩
  have hz : (normalizedChart p hp n s b e) x = legLoop (if upper then 0 else 1) u := by
    have hrad : bankParameter upper t = r := by cases upper <;> simp [bankParameter, ht.2]
    have h := he s upper t ht.1 hrad.le w
    rw [hrad, div_self hr.1.ne'] at h
    cases upper
    · exact h.trans (by change 1+((1:ℝ):ℂ)*(Circle.expLoop u:ℂ)/4 = 1+((1/4:ℝ):ℂ)*Circle.expLoop u; push_cast; ring)
    · apply h.trans
      change ((1:ℝ):ℂ)*((Circle.expLoop.symm u)⁻¹ : Circle) / (4:ℂ) = 0+((1/4:ℝ):ℂ)*Circle.expLoop u
      rw [StandardMarking.expLoop_reverse, inv_inv]
      push_cast; ring
  rw [← hz, (normalizedChart p hp n s b e).left_inv hx]
  rfl

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
