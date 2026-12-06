/-
The simultaneous spheres of directions for genuine centres (F l.385–390).
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Direction blowup in Euclidean coordinates

The blowup is the incidence space of a point and its directions from all
centres, with the subspace topology. It is also useful with moving centres:
keep the same equations in the product with the centre configurations.
The defining equations fix the direction away from its corresponding centre
and leave the entire sphere free above that centre.
-/

@[expose] public noncomputable section

open Set Function Metric

namespace ExoticS4.Annular

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The direction from the origin to a nonzero point. -/
def unitDirection (v : V) (hv : v ≠ 0) : sphere (0 : V) 1 :=
  ⟨‖v‖⁻¹ • v, by
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    simp [norm_smul, hn]⟩

theorem norm_smul_unitDirection (v : V) (hv : v ≠ 0) :
    ‖v‖ • (unitDirection v hv : V) = v := by
  simp [unitDirection, smul_smul, norm_ne_zero_iff.mpr hv]

/-- F l.386–390. An arbitrary tuple of labelled direction spheres over the original space.
Use an injective tuple of centres to retain exactly one exceptional sphere at each centre. -/
abbrev DirectionBlowup (c : ι → V) :=
  {z : V × (ι → sphere (0 : V) 1) //
    ∀ i, z.1 - c i = ‖z.1 - c i‖ • (z.2 i : V)}

namespace DirectionBlowup

variable {c : ι → V}

/-- The projection to the original space (F l.386–390). -/
def blowdown : C(DirectionBlowup c, V) :=
  ⟨fun z => z.val.1, continuous_fst.comp continuous_subtypeVal⟩

/-- Away from a given centre its direction is determined by the spatial point. -/
theorem direction_eq (z : DirectionBlowup c) (i : ι) (hi : z.val.1 ≠ c i) :
    z.val.2 i = unitDirection (z.val.1 - c i) (sub_ne_zero.mpr hi) := by
  apply Subtype.ext
  have h := congrArg (fun x : V => ‖z.val.1 - c i‖⁻¹ • x) (z.property i)
  simpa [unitDirection, smul_smul, norm_ne_zero_iff.mpr (sub_ne_zero.mpr hi)] using h.symm

/-- Away from every centre, blowdown is a homeomorphism (F l.386–390). -/
def offCentres :
    {z : DirectionBlowup c // z.val.1 ∉ range c} ≃ₜ {x : V // x ∉ range c} := by
  let dirs (x : {x : V // x ∉ range c}) (i : ι) : sphere (0 : V) 1 :=
    unitDirection (x.val - c i) (sub_ne_zero.mpr (fun he => x.property ⟨i, he.symm⟩))
  have hd (i : ι) : Continuous (fun x => dirs x i) := by
    have h : Continuous (fun x : {x : V // x ∉ range c} => x.val - c i) :=
      continuous_subtypeVal.sub continuous_const
    have hn : Continuous (fun x : {x : V // x ∉ range c} => ‖x.val - c i‖⁻¹) :=
      h.norm.inv₀ fun x => norm_ne_zero_iff.mpr (sub_ne_zero.mpr
        (fun he => x.property ⟨i, he.symm⟩))
    exact (hn.smul h).subtype_mk _
  have hdirs (x : {x : V // x ∉ range c}) (i : ι) :
      x.val - c i = ‖x.val - c i‖ • (dirs x i : V) :=
    (norm_smul_unitDirection (x.val - c i)
      (sub_ne_zero.mpr (fun he => x.property ⟨i, he.symm⟩))).symm
  exact
    { toFun := fun z => ⟨z.val.val.1, z.property⟩
      invFun := fun x => ⟨⟨(x, dirs x), hdirs x⟩, x.property⟩
      left_inv := fun z => Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun i =>
        (z.val.direction_eq i (fun he => z.property ⟨i, he.symm⟩)).symm)))
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_fst.comp (continuous_subtypeVal.comp
        continuous_subtypeVal)).subtype_mk _
      continuous_invFun := ((continuous_subtypeVal.prodMk (continuous_pi hd)).subtype_mk _
        ).subtype_mk _ }

/-- Above a genuine centre, the exceptional fiber is its entire sphere of directions
(F l.386–390). -/
def exceptionalSphere (hc : Injective c) (i : ι) :
    {z : DirectionBlowup c // z.val.1 = c i} ≃ₜ sphere (0 : V) 1 := by
  classical
  let dirs (u : sphere (0 : V) 1) (j : ι) :=
    if h : j = i then u else unitDirection (c i - c j)
      (sub_ne_zero.mpr (fun he => h (hc he.symm)))
  have hdirs (u : sphere (0 : V) 1) (j : ι) :
      c i - c j = ‖c i - c j‖ • (dirs u j : V) := by
    by_cases h : j = i
    · subst j
      simp [dirs]
    · simpa only [dirs, dite_eq_right h] using
        (norm_smul_unitDirection (c i - c j) (sub_ne_zero.mpr (fun he => h (hc he.symm)))).symm
  refine
    { toFun := fun z => z.val.val.2 i
      invFun := fun u => ⟨⟨(c i, dirs u), hdirs u⟩, rfl⟩
      left_inv := ?_
      right_inv := fun u => by simp [dirs]
      continuous_toFun := (continuous_apply i).comp
        (continuous_snd.comp (continuous_subtypeVal.comp continuous_subtypeVal))
      continuous_invFun := ?_ }
  · intro z
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext z.property.symm (funext fun j => ?_)
    by_cases h : j = i
    · subst j
      simp [dirs]
    · have hz := z.val.direction_eq j (fun he => h (hc (he.symm.trans z.property)))
      simpa only [dirs, dite_eq_right h, ← z.property] using hz.symm
  · have hcont (j : ι) : Continuous (fun u : sphere (0 : V) 1 => dirs u j) := by
      by_cases h : j = i
      · change Continuous (fun u : sphere (0 : V) 1 =>
          if hj : j = i then u else unitDirection (c i - c j) _)
        simp only [dite_eq_left h]
        exact continuous_id
      · simpa only [dirs, dite_eq_right h] using
          (continuous_const (X := sphere (0 : V) 1) (y := unitDirection (c i - c j)
            (sub_ne_zero.mpr (fun he => h (hc he.symm)))))
    exact ((continuous_const.prodMk (continuous_pi hcont)).subtype_mk _).subtype_mk _

/-- F l.388–393. In a ball clear of the other inputs the blowup is the product of the full
radial half-interval and the sphere of directions. The chart includes the radius-zero face. -/
def radialHomeomorph (i : ι) {b : ℝ} (hsep : ∀ j ≠ i, b ≤ dist (c i) (c j)) :
    {z : DirectionBlowup c // z.val.1 ∈ ball (c i) b} ≃ₜ Ico (0 : ℝ) b × sphere (0 : V) 1 := by
  classical
  let point (p : Ico (0 : ℝ) b × sphere (0 : V) 1) : V := c i + p.1.val • p.2.val
  have hdiff (p : Ico (0 : ℝ) b × sphere (0 : V) 1) :
      point p - c i = p.1.val • p.2.val := add_sub_cancel_left _ _
  have hnorm (p : Ico (0 : ℝ) b × sphere (0 : V) 1) : ‖point p - c i‖ = p.1.val := by
    have hu : ‖p.2.val‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using p.2.property
    rw [hdiff p, norm_smul, hu, Real.norm_of_nonneg p.1.property.1, mul_one]
  have hpoint (p : Ico (0 : ℝ) b × sphere (0 : V) 1) : point p ∈ ball (c i) b := by
    rw [mem_ball, dist_eq_norm, hnorm p]
    exact p.1.property.2
  have hclear (p : Ico (0 : ℝ) b × sphere (0 : V) 1) (j : ι) (hj : j ≠ i) :
      point p ≠ c j := by
    intro he
    have hp := hpoint p
    rw [he, mem_ball, dist_comm] at hp
    exact (not_lt_of_ge (hsep j hj)) hp
  let dirs (p : Ico (0 : ℝ) b × sphere (0 : V) 1) (j : ι) :=
    if h : j = i then p.2 else unitDirection (point p - c j) (sub_ne_zero.mpr (hclear p j h))
  have hdirs (p : Ico (0 : ℝ) b × sphere (0 : V) 1) (j : ι) :
      point p - c j = ‖point p - c j‖ • (dirs p j : V) := by
    by_cases h : j = i
    · subst j
      rw [hnorm p, hdiff p]
      simp [dirs]
    · simpa only [dirs, dite_eq_right h] using
        (norm_smul_unitDirection (point p - c j) (sub_ne_zero.mpr (hclear p j h))).symm
  let radius (z : {z : DirectionBlowup c // z.val.1 ∈ ball (c i) b}) : Ico (0 : ℝ) b :=
    ⟨‖z.val.val.1 - c i‖, norm_nonneg _, by simpa only [mem_ball, dist_eq_norm] using z.property⟩
  have hpoint_cont : Continuous point :=
    continuous_const.add ((continuous_subtypeVal.comp continuous_fst).smul
      (continuous_subtypeVal.comp continuous_snd))
  have hdirs_cont (j : ι) : Continuous (fun p => dirs p j) := by
    by_cases h : j = i
    · have he : (fun p => dirs p j) = Prod.snd := funext fun p => dite_eq_left h
      rw [he]
      exact continuous_snd
    · have he : (fun p => dirs p j) = fun p =>
          unitDirection (point p - c j) (sub_ne_zero.mpr (hclear p j h)) :=
        funext fun p => dite_eq_right h
      rw [he]
      have hv := hpoint_cont.sub (continuous_const (y := c j))
      have hn := hv.norm.inv₀ fun p => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hclear p j h))
      exact (hn.smul hv).subtype_mk _
  refine
    { toFun := fun z => (radius z, z.val.val.2 i)
      invFun := fun p => ⟨⟨(point p, dirs p), hdirs p⟩, hpoint p⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ((hpoint_cont.prodMk (continuous_pi hdirs_cont)).subtype_mk _
        ).subtype_mk _ }
  · intro z
    let p := (radius z, z.val.val.2 i)
    have hbase : point p = z.val.val.1 := by
      change c i + ‖z.val.val.1 - c i‖ • (z.val.val.2 i : V) = _
      rw [← z.val.property i, add_sub_cancel]
    refine Subtype.ext (Subtype.ext (Prod.ext hbase (funext fun j => ?_)))
    change dirs p j = z.val.val.2 j
    by_cases h : j = i
    · subst j
      simp [dirs, p]
    · have hz := z.val.direction_eq j (hbase ▸ hclear p j h)
      simpa only [dirs, dite_eq_right h, hbase] using hz.symm
  · intro p
    exact Prod.ext (Subtype.ext (hnorm p)) (dite_eq_left rfl)
  · have hx : Continuous
        (fun z : {z : DirectionBlowup c // z.val.1 ∈ ball (c i) b} => z.val.val.1) :=
      continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    exact ((hx.sub continuous_const).norm.subtype_mk _).prodMk
      ((continuous_apply i).comp (continuous_snd.comp
        (continuous_subtypeVal.comp continuous_subtypeVal)))

end DirectionBlowup
end ExoticS4.Annular
