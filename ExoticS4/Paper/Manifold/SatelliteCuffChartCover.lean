import ExoticS4.Paper.Manifold.SatelliteCuffRegularArcs

/-!
# Coverage of the rounded physical cuff by smooth chart arcs

The rectangle rim on the marked pants product passes through two end chords
and two vertical wall sections. After rounding, each point lies strictly
inside one of the planar, complementary annulus, or signed corner charts.
-/

open TauCeti Set Topology TopologicalSpace Manifold
open scoped unitInterval Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding
open AnnulusEndpoint BarAtlas DrilledTube SeparatingSlit

open private end_aspect turn_middle phase_cases placed_mem_cuff
  from ExoticS4.Paper.Manifold.SatelliteCuffRegularArcs
open private placed_end ambient_placed move angular_one turn_end wallQ wall_moved wall_placed
  pantsArc pantsArc_val cap length radial_phase width from ExoticS4.Paper.Manifold.SatelliteRoundedCuff


/-- All the parameters are interior to their native chart windows. -/
def OnCuffChart (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (x : physicalExterior p hp) : Prop :=
  (∃ (u : Bool) (q : endFace), ‖q.val‖ < 31/16 ∧ q.val.re = 1/2 ∧
    physicalBar p hp (endFaceDiffeomorph p hp u q).val.val = x) ∨
  (∃ (b : Bool) (t : outsideHeights), 1/16 < (2*Real.pi-1)*t.val ∧
    1/16 < (2*Real.pi-1)*(1-t.val) ∧
    physicalBar p hp (woundOutsideFace p hp n (corePhase b (1/2),t)).val.val = x) ∨
  (∃ (u b : Bool) (v : Band), |v.val| < 1/8 ∧ (physicalArc p hp s u b n (1/2) v).val = x)

private theorem chord_clear {z : ℂ} (h : z.re = 1/2) : 1/4 < ‖z‖ ∧ 1/4 < ‖z-1‖ := by
  have h₀ := Complex.abs_re_le_norm z
  have h₁ := Complex.abs_re_le_norm (z-1)
  rw [h] at h₀
  rw [Complex.sub_re,h,Complex.one_re] at h₁
  norm_num at h₀ h₁
  exact ⟨by linarith,by linarith⟩

private theorem pantsArc_initial_eq (n : ℤ) (u b : Bool) (v : Band) (hv : v.val ≤ 0) :
    (pantsArc u b n 0 v : ℂ) = cap b v.val := by
  have hh : negative 0 v.val = v.val := by simp [negative,min_eq_left hv]
  rw [pantsArc_val n u b 0 v hv,hh,div_self (by linarith [v.property.1] : 2+v.val ≠ 0),
    Complex.ofReal_one,one_mul]

private theorem cap_cases {z : ℂ} (hz : z.re = 1/2) : ∃ b : Bool, cap b (‖z‖-2) = z := by
  have hlen : length (‖z‖-2) = |z.im| := by
    unfold length
    rw [show 2 + (‖z‖-2) = ‖z‖ by ring]
    have h := Complex.sq_norm_sub_sq_re z
    rw [hz] at h
    rw [show ‖z‖^2-1/4 = z.im^2 by linarith,Real.sqrt_sq_eq_abs]
  by_cases h : 0 ≤ z.im
  · exact ⟨true,Complex.ext hz.symm (by simp [cap,sign,hlen,abs_of_nonneg h])⟩
  · exact ⟨false,Complex.ext hz.symm (by simp [cap,sign,hlen,abs_of_neg (lt_of_not_ge h)])⟩

private theorem chart_on_end (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (u : Bool)
    (w : pantsProductBoundary) (ht : w.val.2 = endpointHeight u) (hz : (w.val.1:ℂ).re = 1/2) :
    OnCuffChart p hp n s (physicalAmbient p hp n s (placementHomeomorph p hp n w)).val := by
  let z := (w.val.1:ℂ)
  have he : w.val.2 = 0 ∨ w.val.2 = 1 := by rw [ht]; cases u <;> simp [endpointHeight]
  by_cases h : ‖z‖ ≤ 61/32
  · let q : endFace := ⟨z,(chord_clear hz).1,(chord_clear hz).2,by linarith⟩
    refine Or.inl ⟨u,q,by dsimp [q]; linarith,hz,?_⟩
    have hh : modelAmbient n s w = w := by
      apply Subtype.ext
      refine Prod.ext (Subtype.ext ?_) rfl
      change move n s w.val.2 z = z
      simp [move,end_aspect s (by linarith : ‖z‖ ≤ 31/16),turn_end n s w.val.2 he,angular_one]
    rw [ambient_placed,hh]
    have hw : w = ⟨(w.val.1,w.val.2),Or.inl (he.imp_right Or.inl)⟩ := rfl
    conv_rhs => rw [hw,placed_end p hp n w.val.1 w.val.2 he]
    change physicalBar p hp (fromPants p hp (_,endpointHeight u)) = physicalBar p hp (fromPants p hp _)
    rw [←ht]
    rfl
  · have hb := w.val.1.property.2.2
    change ‖z‖ ≤ 2 at hb
    let v : Band := ⟨‖z‖-2,by constructor <;> linarith [lt_of_not_ge h]⟩
    have hv : v.val ≤ 0 := by dsimp [v]; linarith
    obtain ⟨b,hb'⟩ := cap_cases hz
    refine Or.inr (Or.inr ⟨u,b,v,by change |‖z‖-2| < _; rw [abs_lt]; constructor <;> linarith [lt_of_not_ge h],?_⟩)
    rw [← physicalAmbient_arc]
    apply congrArg (fun y ↦ (physicalAmbient p hp n s y).val)
    apply Subtype.ext
    have heq : pantsArc u b n 0 v = w.val.1 := Subtype.ext ((pantsArc_initial_eq n u b v hv).trans hb')
    have hw : w = ⟨(w.val.1,w.val.2),Or.inl (he.imp_right Or.inl)⟩ := rfl
    rw [hw,placed_end p hp n w.val.1 w.val.2 he]
    change physicalBar p hp (arc p hp 0 u b n (1/2) v) = physicalBar p hp (fromPants p hp _)
    apply congrArg (physicalBar p hp)
    rw [arc,pants_end p hp u _ v hv]
    exact congrArg (fromPants p hp) (Prod.ext heq ht.symm)

private theorem wall_corner (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (b u : Bool)
    (v : Band) (hv : 0 ≤ v.val) (hl : |v.val| < 1/8) :
    OnCuffChart p hp n s
      (physicalAmbient p hp n s (placementHomeomorph p hp n (wallQ (corePhase b (1/2)) (wallParam u v hv)))).val := by
  refine Or.inr (Or.inr ⟨u,b,v,hl,?_⟩)
  rw [← physicalAmbient_arc]
  apply congrArg (fun y ↦ (physicalAmbient p hp n s y).val)
  apply Subtype.ext
  rw [wall_placed]
  have h : outerWallTurn n (corePhase b (1/2),wallParam u v hv) =
      (Circle.exp (polar 0 u b n (1/2) v),wallParam u v hv) :=
    Prod.ext (raw_outer_angle u b n (1/2) v hv).symm rfl
  rw [h]
  exact congrArg (physicalBar p hp) (outer_end p hp u _ v hv)

private theorem chart_on_wall (p : ℕ) (hp : Odd p) (n : ℤ) (s : I) (w : Circle) (t : I)
    (hz : 2*(w:ℂ).re = 1/2) :
    OnCuffChart p hp n s (physicalAmbient p hp n s (placementHomeomorph p hp n (wallQ w t))).val := by
  obtain ⟨b,rfl⟩ := (phase_cases w).mp hz
  have hw : 0 < width := by dsimp [width]; linarith [Real.pi_gt_three]
  by_cases h₀ : width*t.val ≤ 3/32
  · let v : Band := ⟨width*t.val,by constructor <;> linarith [mul_nonneg hw.le t.property.1]⟩
    have hv : 0 ≤ v.val := mul_nonneg hw.le t.property.1
    have ht : wallParam false v hv = t := by
      apply Subtype.ext
      change width*t.val / width = t.val
      field_simp
    rw [←ht]
    exact wall_corner p hp n s b false v hv (by rw [abs_of_nonneg hv]; change width*t.val < _; linarith)
  by_cases h₁ : width*(1-t.val) ≤ 3/32
  · let v : Band := ⟨width*(1-t.val),by constructor <;> linarith [mul_nonneg hw.le (sub_nonneg.mpr t.property.2)]⟩
    have hv : 0 ≤ v.val := mul_nonneg hw.le (sub_nonneg.mpr t.property.2)
    have ht : wallParam true v hv = t := by
      apply Subtype.ext
      change 1 - width*(1-t.val)/width = t.val
      field_simp
      ring
    rw [←ht]
    exact wall_corner p hp n s b true v hv (by rw [abs_of_nonneg hv]; change width*(1-t.val) < _; linarith)
  have ht₀ : 0 < t.val := by by_contra! h; exact h₀ (by linarith [mul_nonpos_of_nonneg_of_nonpos hw.le h])
  have ht₁ : t.val < 1 := by by_contra! h; exact h₁ (by linarith [mul_nonpos_of_nonneg_of_nonpos hw.le (sub_nonpos.mpr h)])
  let t' : outsideHeights := ⟨t.val,ht₀,ht₁⟩
  have h₀' : 1/16 < width*t.val := by linarith
  have h₁' : 1/16 < width*(1-t.val) := by linarith
  refine Or.inr (Or.inl ⟨b,t',h₀',h₁',?_⟩)
  rw [ambient_placed,wall_moved,turn_middle n s t h₀'.le h₁'.le,Circle.exp_zero,one_mul,wall_placed]
  rfl

/-- The two regular chart families and four signed corner arcs exhaust the actual external
cuff. Every parameter belongs to the interior of its chart, including the original four joints. -/
theorem mem_roundedCuff_iff_onCuffChart (p : ℕ) (hp : Odd p) (n : ℤ) (s : I)
    (x : physicalExterior p hp) : x ∈ range (roundedCuff p hp n s) ↔ OnCuffChart p hp n s x := by
  constructor
  · rintro ⟨k,rfl⟩
    let y := (perimeter p hp n).toCircle k
    let w := (placementHomeomorph p hp n).symm y
    have he : placementHomeomorph p hp n w = y := (placementHomeomorph p hp n).apply_symm_apply _
    change OnCuffChart p hp n s (physicalAmbient p hp n s y).val
    rw [←he]
    have hm : (physicalAmbient p hp n s (placementHomeomorph p hp n w)).val ∈ range (roundedCuff p hp n s) := by
      rw [he]
      exact mem_range_self k
    have hz := (placed_mem_cuff p hp n w).mp ((mem_roundedCuff_iff p hp n s _).mp hm)
    rcases w.property with h | ⟨⟨a,t⟩,ha⟩
    · rcases h with h | h | h | h
      · exact chart_on_end p hp n s false w h hz
      · exact chart_on_end p hp n s true w h hz
      · exact ((chord_clear hz).1.ne h.symm).elim
      · exact ((chord_clear hz).2.ne h.symm).elim
    · have hq : wallQ a t = w := Subtype.ext ha
      rw [← hq] at hz ⊢
      apply chart_on_wall
      change ((2:ℂ)*(a:ℂ)).re = _ at hz
      simpa [Complex.mul_re] using hz
  · rintro (⟨u,q,hr,hz,rfl⟩ | ⟨b,t,h₀,h₁,rfl⟩ | ⟨u,b,v,-,rfl⟩)
    · exact (endFace_mem_roundedCuff_iff p hp n s u q hr.le).mpr hz
    · exact (woundOutsideFace_mem_roundedCuff_iff p hp n s _ h₀.le h₁.le).mpr ⟨b,rfl⟩
    · exact physicalArc_mem_roundedCuff p hp n s u b v

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CornerRounding
