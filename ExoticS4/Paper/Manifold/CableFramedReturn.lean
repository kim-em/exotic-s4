/-
The marked geometric returns of the two cable collars (X l.5844–5849, 5865–5871).
-/
import ExoticS4.Paper.Manifold.CableBoundaryCollars
import TauCeti.Analysis.Complex.Determinant
import TauCeti.Topology.Circle.Degree

/-! # The framed angular return

The pants and its two collars use the very same angular unfolding. In the
fibre plane its spatial derivative is the rigid frame rotation. The exchanged
banks meet at one round and return with their original frames at two rounds.
-/

noncomputable section

open scoped unitInterval

namespace ExoticS4.KnotBar.CableBar

/-- Frame transport in the complex fibre plane for the actual angular unfolding
(X l.5844–5849). -/
def angularFrame (t : ℝ) : ℂ →L[ℝ] ℂ :=
  ((1 : ℂ →L[ℂ] ℂ).smulRight (↑(Circle.exp (t / 2)) : ℂ)⁻¹).restrictScalars ℝ

theorem angularFrame_apply (t : ℝ) (z : ℂ) :
    angularFrame t z = z / (Circle.exp (t / 2) : ℂ) := by
  simp [angularFrame, smul_eq_mul, div_eq_mul_inv]

/-- This is the fibre coordinate of the actual unfolding, hence it is also
its spatial derivative in the ambient fibre coordinate (X l.5844–5849). -/
theorem unfoldAngle_fibre_frame (z : HalfTurnFiber) (t : ℝ) :
    (unfoldAngle (z, t)).val.1 = angularFrame t z :=
  (angularFrame_apply t z).symm

theorem hasFDerivAt_angularFibre (z : ℂ) (t : ℝ) :
    HasFDerivAt (fun v : ℂ => v / (Circle.exp (t / 2) : ℂ)) (angularFrame t) z := by
  rw [← funext (angularFrame_apply t)]
  exact (angularFrame t).hasFDerivAt

/-- There is no change of orientation or scale in the parallel framing during
the angular move (X l.5845–5849). -/
theorem angularFrame_det (t : ℝ) : (angularFrame t).det = 1 := by
  rw [angularFrame, ContinuousLinearMap.det_restrictScalars_smulRight_one,
    norm_inv, Circle.norm_coe, inv_one, one_pow]

private theorem angularFrame_comp (s t : ℝ) :
    (angularFrame s).comp (angularFrame t) = angularFrame (s + t) := by
  ext z
  simp only [ContinuousLinearMap.comp_apply, angularFrame_apply, add_div,
    Circle.exp_add, Circle.coe_mul, div_div, mul_comm]

private theorem exp_half_angular_period : Circle.exp ((2 * Real.pi) / 2) = -(1 : Circle) :=
  Circle.ext (by rw [show 2 * Real.pi / 2 = Real.pi by ring, Circle.coe_exp,
    Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one])

/-- The orientation-preserving half-turn transports both vectors of each
marked frame by the same minus sign (X l.5845–5849, 5865–5869). -/
theorem angularFrame_period (z : ℂ) : angularFrame (2 * Real.pi) z = -z := by
  rw [angularFrame_apply, exp_half_angular_period, Circle.coe_neg, Circle.coe_one, div_neg, div_one]

/-- Composition of the two exchanged-bank frame comparisons gives the exact
identity on the frame (X l.5848–5849, 5867–5871). -/
theorem angularFrame_double_period (z : ℂ) : angularFrame (4 * Real.pi) z = z := by
  rw [show 4 * Real.pi = 2 * Real.pi + 2 * Real.pi by ring, ← angularFrame_comp]
  simp [angularFrame_period]

/-- The frame phase in the ambient fibre over one full two-bank return
(X l.5848–5849, 5867–5871). -/
def exchangedFrameLoop : Path ((1 : Circle) ^ (-1 : ℤ)) ((1 : Circle) ^ (-1 : ℤ)) :=
  Circle.expLoop.map (continuous_zpow (-1 : ℤ))

/-- The loop uses the actual derivative of the unfolding, parametrized over
the two angular periods (X l.5844–5849, 5867–5871). -/
theorem exchangedFrameLoop_apply (t : I) :
    (exchangedFrameLoop t : ℂ) = angularFrame (4 * Real.pi * (t : ℝ)) 1 := by
  rw [angularFrame_apply, show 4 * Real.pi * (t : ℝ) / 2 = 2 * Real.pi * (t : ℝ) by ring]
  simp [exchangedFrameLoop, one_div]

/-- The composite return closes the framing at the endpoints and has winding
number `-1` in the ambient fibre frame (X l.5848–5849, 5867–5871). -/
theorem degree_exchangedFrameLoop : Circle.degree exchangedFrameLoop = -1 := by
  simp [exchangedFrameLoop]

/-- The full geometric unfolding also returns to the same point of the
exchanged collar after the two successive seam crossings (X l.5867–5871). -/
theorem cuffUnfold_double_period {U : TopologicalSpace.Opens ℂ} (z : HalfTurnFiber)
    (hz : (z : ℂ) ^ 2 ∈ U) (t : ℝ) :
    cuffUnfold z hz (t + 4 * Real.pi) = cuffUnfold z hz t := by
  apply Subtype.ext
  exact (unfoldAngle_eq_iff _ _).mpr ⟨2, by push_cast; ring, by simp⟩

/-- The two cut banks on the exchanged collar, in the same orbit chart
(X l.5866–5871). -/
def exchangedBank (w : exchangedCuffBase) (sheet : Bool) : cuffRegion exchangedCuffBase :=
  exchangedCuffProduct.symm (w, if sheet then -1 else 1)

/-- The two marked banks exhaust the exchanged collar at the angular cut. -/
theorem exchangedBank_iff_cut (p : cuffRegion exchangedCuffBase) :
    p.val.val.2 = 1 ↔ ∃ sheet : Bool, p = exchangedBank (cuffOrbit p) sheet := by
  let xy := exchangedCuffProduct p
  have hp : exchangedCuffProduct.symm xy = p := exchangedCuffProduct.symm_apply_apply p
  have hx : xy.1 = cuffOrbit p := rfl
  rw [← hp, exchangedCuffProduct_cutAngle_eq_one]
  rw [hp]
  constructor
  · rintro (h | h)
    · exact ⟨false, hp.symm.trans (congrArg exchangedCuffProduct.symm (Prod.ext hx h))⟩
    · exact ⟨true, hp.symm.trans (congrArg exchangedCuffProduct.symm (Prod.ext hx h))⟩
  · rintro ⟨sheet, hs⟩
    have h := congrArg (fun q => (exchangedCuffProduct q).2) hs
    cases sheet <;> simp [xy, exchangedBank] at h ⊢ <;> tauto

/-- One period swaps the named banks at the same orbit coordinate. The endpoint
comparison can therefore be composed in either bank order (X l.5866–5871). -/
theorem exchangedBank_return (z : HalfTurnFiber) (hz : (z : ℂ) ^ 2 ∈ exchangedCuffBase)
    (sheet : Bool) (hs : cuffUnfold z hz 0 = exchangedBank ⟨(z : ℂ) ^ 2, hz⟩ sheet) :
    cuffUnfold z hz (2 * Real.pi) = exchangedBank ⟨(z : ℂ) ^ 2, hz⟩ (!sheet) := by
  apply exchangedCuffProduct.injective
  rw [exchangedCuffProduct_return, hs]
  cases sheet <;> simp [exchangedBank]

end ExoticS4.KnotBar.CableBar
