/-
Regular orbits in the global A-end chart.
-/
module

public import ExoticS4.Paper.Manifold.AEndChart

/-!
# The orbit map of seam 3

A positive turn of the action rotates the first coordinate once and the base
coordinate clockwise twice. The invariant complex coordinate is `a² w`.
At fixed base radius it runs through the sphere with `0,4,∞` deleted, and
each inverse image is one free orbit (X l.496–504).
-/

@[expose] public noncomputable section

open Set

namespace ExoticS4.KnotBar

/-- The action in the global chart. Its positive period passes twice around
the original clockwise base circle (X l.496–504). -/
def aEndOrbitMove (u : Circle) (p : aEndModelRegion) : aEndModelRegion :=
  ⟨((u : ℂ) * p.val.1, p.val.2 / (u : ℂ) ^ 2), by
    have hmul : ((u : ℂ) * p.val.1) ^ 2 * (p.val.2 / (u : ℂ) ^ 2) =
        p.val.1 ^ 2 * p.val.2 := by
      field_simp [u.coe_ne_zero]
    exact ⟨by simpa [norm_div, norm_pow] using p.property.1,
      mul_ne_zero u.coe_ne_zero p.property.2.1, hmul ▸ p.property.2.2⟩⟩

instance : MulAction Circle aEndModelRegion where
  smul := aEndOrbitMove
  one_smul p := by
    apply Subtype.ext
    change ((1 : ℂ) * p.val.1, p.val.2 / (1 : ℂ) ^ 2) = p.val
    simp
  mul_smul u v p := by
    apply Subtype.ext
    change (((u : ℂ) * (v : ℂ)) * p.val.1,
      p.val.2 / ((u : ℂ) * (v : ℂ)) ^ 2) =
      ((u : ℂ) * ((v : ℂ) * p.val.1), (p.val.2 / (v : ℂ) ^ 2) / (u : ℂ) ^ 2)
    simp only [mul_assoc, mul_pow, div_div, mul_comm ((v : ℂ) ^ 2)]

/-- The circle action has trivial stabilizers because the middle puncture is
deleted (X l.496–504). -/
theorem aEndOrbitMove_free (u : Circle) (p : aEndModelRegion) (h : aEndOrbitMove u p = p) :
    u = 1 := by
  apply Circle.ext
  have h₁ : (u : ℂ) * p.val.1 = p.val.1 := congrArg (fun q : aEndModelRegion => q.val.1) h
  exact mul_right_cancel₀ p.property.2.1 (h₁.trans (one_mul _).symm)

/-- The complex coordinate of the orbit, together with its radius in the
base (X l.496–504). -/
def aEndOrbitCoordinates (p : aEndModelRegion) : ℂ × ℝ :=
  (p.val.1 ^ 2 * p.val.2, ‖p.val.2‖)

theorem aEndOrbitCoordinates_move (u : Circle) (p : aEndModelRegion) :
    aEndOrbitCoordinates (aEndOrbitMove u p) = aEndOrbitCoordinates p := by
  refine Prod.ext ?_ ?_
  · change ((u : ℂ) * p.val.1) ^ 2 * (p.val.2 / (u : ℂ) ^ 2) = p.val.1 ^ 2 * p.val.2
    field_simp [u.coe_ne_zero]
  · change ‖p.val.2 / (u : ℂ) ^ 2‖ = ‖p.val.2‖
    simp [norm_pow]

/-- The complex coordinate and base radius separate orbits (X l.496–504). -/
theorem aEndOrbitCoordinates_eq_iff (p q : aEndModelRegion) :
    aEndOrbitCoordinates p = aEndOrbitCoordinates q ↔ ∃ u : Circle, aEndOrbitMove u p = q := by
  refine ⟨?_, ?_⟩
  · intro h
    have ha := p.property.2.1
    have hb := q.property.2.1
    have hp : 0 < ‖p.val.2‖ := by linarith [p.property.1]
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change p.val.1 ^ 2 * p.val.2 = q.val.1 ^ 2 * q.val.2 at h₁
    change ‖p.val.2‖ = ‖q.val.2‖ at h₂
    have hn := congrArg norm h₁
    simp only [norm_mul, norm_pow, ← h₂] at hn
    have hs := (sq_eq_sq_iff_eq_or_eq_neg).mp (mul_right_cancel₀ hp.ne' hn)
    have hab : ‖q.val.1‖ = ‖p.val.1‖ := by
      rcases hs with he | he
      · exact he.symm
      · linarith [norm_nonneg p.val.1, norm_pos_iff.mpr hb]
    let u : Circle := ⟨q.val.1 / p.val.1, by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_div, hab, div_self (norm_pos_iff.mpr ha).ne']⟩
    refine ⟨u, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change (q.val.1 / p.val.1) * p.val.1 = q.val.1
      exact div_mul_cancel₀ _ ha
    · change p.val.2 / (q.val.1 / p.val.1) ^ 2 = q.val.2
      field_simp [ha, hb]
      linear_combination h₁
  · rintro ⟨u, rfl⟩
    exact (aEndOrbitCoordinates_move u p).symm

/-- Every point of the complex pair of pants occurs at every base radius
in the A-end collar (X l.496–504). -/
theorem aEndOrbitCoordinates_surj {c : ℂ} {R : ℝ} (hc : c ≠ 0) (hc' : c ≠ 4) (hR : 1 < R) :
    ∃ p : aEndModelRegion, aEndOrbitCoordinates p = (c, R) := by
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hsq : Complex.sqrt (c / R) ^ 2 * (R : ℂ) = c := by
    rw [halfTurnRoot_sq, div_mul_cancel₀ _ hR']
  have ha : Complex.sqrt (c / R) ≠ 0 :=
    halfTurnRoot_ne_zero (div_ne_zero hc hR')
  have hnorm : ‖(R : ℂ)‖ = R := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hm : (Complex.sqrt (c / R), (R : ℂ)) ∈ aEndModelRegion :=
    ⟨hnorm.symm ▸ hR, ha, fun h => hc' (hsq.symm.trans h)⟩
  exact ⟨⟨_, hm⟩, Prod.ext hsq hnorm⟩

end ExoticS4.KnotBar
