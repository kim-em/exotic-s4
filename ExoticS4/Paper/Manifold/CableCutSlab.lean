import ExoticS4.Lib.Topology.Manifold4
import ExoticS4.Paper.Manifold.CableFramedReturn
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-! # Smooth half-turn on the thickened cable cut

The two spectator coordinates are the local angular coordinate and the cobordism
height. A full change of the angular lift negates only the pants coordinate.
The same formula restricts to the fixed cuff and to either ordered exchanged bank.
-/

noncomputable section

namespace ExoticS4.KnotBar.CableBar

open Set TopologicalSpace
open scoped Manifold ContDiff

/-- Linear coordinates for the thickened angular cut (X l.5844–5849, 5860–5861). -/
def cutCoordinates : E4 ≃L[ℝ] ℂ × ℝ × ℝ :=
  ContinuousLinearEquiv.ofFinrankEq (by
    norm_num [Module.finrank_prod, Complex.finrank_real_complex])

private def cutNeg : (ℂ × ℝ × ℝ) ≃L[ℝ] ℂ × ℝ × ℝ :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))

/-- The ambient return on the thickened cut. It leaves both spectator
coordinates fixed (X l.5844–5849). -/
def slabNeg : E4 ≃L[ℝ] E4 := (cutCoordinates.trans cutNeg).trans cutCoordinates.symm

@[simp] theorem cutCoordinates_slabNeg (p : E4) :
    cutCoordinates (slabNeg p) = (-(cutCoordinates p).1, (cutCoordinates p).2) :=
  cutCoordinates.apply_symm_apply _

@[simp] theorem slabNeg_involutive : Function.Involutive slabNeg :=
  fun p => cutCoordinates.injective (by simp)

/-- The half-turn preserves the four-dimensional product orientation (X l.5840–5849). -/
theorem slabNeg_det : LinearMap.det (slabNeg : E4 →ₗ[ℝ] E4) = 1 :=
  (LinearMap.det_conj (cutNeg : (ℂ × ℝ × ℝ) →ₗ[ℝ] ℂ × ℝ × ℝ)
    cutCoordinates.symm.toLinearEquiv).trans <|
    show (LinearMap.prodMap (-(LinearMap.id : ℂ →ₗ[ℝ] ℂ))
      (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)).det = 1 by
      rw [LinearMap.det_prodMap, halfTurn_det, LinearMap.det_id, mul_one]

/-- A local angular slab in the thickened cut, restricted to a pants region
and an open set of angular parameters (X l.5844–5849, 5860). -/
def cutSlab (V : Opens ℂ) (J : Opens ℝ) : Opens E4 :=
  ⟨{p | (cutCoordinates p).1 ∈ HalfTurnFiber ∧
        (cutCoordinates p).1 ∈ V ∧ (cutCoordinates p).2.1 ∈ J},
    (HalfTurnFiber.isOpen.preimage (continuous_fst.comp cutCoordinates.continuous)).inter
      ((V.isOpen.preimage (continuous_fst.comp cutCoordinates.continuous)).inter
        (J.isOpen.preimage ((continuous_fst.comp continuous_snd).comp
          cutCoordinates.continuous)))⟩

private theorem slabNeg_mem {V V' : Opens ℂ} {J : Opens ℝ}
    (hV : ∀ z : ℂ, -z ∈ V' ↔ z ∈ V) {p : E4} (hp : p ∈ cutSlab V J) :
    slabNeg p ∈ cutSlab V' J :=
  show (cutCoordinates (slabNeg p)).1 ∈ HalfTurnFiber ∧
      (cutCoordinates (slabNeg p)).1 ∈ V' ∧ (cutCoordinates (slabNeg p)).2.1 ∈ J by
    rw [cutCoordinates_slabNeg]
    exact ⟨(halfTurn ⟨_, hp.1⟩).property, (hV _).2 hp.2.1, hp.2.2⟩

private theorem neg_mem_reverse {V V' : Opens ℂ} (hV : ∀ z : ℂ, -z ∈ V' ↔ z ∈ V)
    (z : ℂ) : -z ∈ V ↔ z ∈ V' :=
  (hV (-z)).symm.trans (by rw [neg_neg])

private def slabNegBetween {V V' : Opens ℂ} (J : Opens ℝ)
    (hV : ∀ z : ℂ, -z ∈ V' ↔ z ∈ V) (p : cutSlab V J) : cutSlab V' J :=
  ⟨slabNeg p, slabNeg_mem hV p.property⟩

private theorem contMDiff_slabNegBetween {V V' : Opens ℂ} (J : Opens ℝ)
    (hV : ∀ z : ℂ, -z ∈ V' ↔ z ∈ V) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (slabNegBetween J hV) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (cutSlab V' J) (slabNegBetween J hV)]
  exact slabNeg.toDiffeomorph.contMDiff.comp contMDiff_subtypeVal

/-- Smooth transport between the two readings of any region of the pants cut
(X l.5844–5849, 5860–5861). Both readings use the same local angle parameter. -/
def cutSlabReturn {V V' : Opens ℂ} (J : Opens ℝ) (hV : ∀ z : ℂ, -z ∈ V' ↔ z ∈ V) :
    cutSlab V J ≃ₘ⟮𝓡 4, 𝓡 4⟯ cutSlab V' J where
  toFun := slabNegBetween J hV
  invFun := slabNegBetween J (neg_mem_reverse hV)
  left_inv p := Subtype.ext (slabNeg_involutive p)
  right_inv p := Subtype.ext (slabNeg_involutive p)
  contMDiff_toFun := contMDiff_slabNegBetween J hV
  contMDiff_invFun := contMDiff_slabNegBetween J (neg_mem_reverse hV)

@[simp] theorem cutSlabReturn_val {V V' : Opens ℂ} (J : Opens ℝ)
    (hV : ∀ z : ℂ, -z ∈ V' ↔ z ∈ V) (p : cutSlab V J) :
    (cutSlabReturn J hV p).val = slabNeg p := rfl

/-- Read an angular slab in the actual cable section, adding the chosen
angular offset to its local parameter (X l.5844–5849, 5860). -/
def unfoldSlab {V : Opens ℂ} {J : Opens ℝ} (s : ℝ) (p : cutSlab V J) : Section :=
  unfoldAngle (⟨(cutCoordinates p).1, p.property.1⟩, (cutCoordinates p).2.1 + s)

/-- The upper-bank reading after one period descends to the same physical cable
point as the lower-bank reading, throughout the slab (X l.5844–5849, 5860–5861). -/
theorem unfoldSlab_return {V V' : Opens ℂ} {J : Opens ℝ}
    (hV : ∀ z : ℂ, -z ∈ V' ↔ z ∈ V) (s : ℝ) (p : cutSlab V J) :
    unfoldSlab (s + 2 * Real.pi) (cutSlabReturn J hV p) = unfoldSlab s p := by
  exact (unfoldAngle_eq_iff _ _).mpr ⟨1,
    by simp [add_assoc], by simp⟩

/-- Applying the deck derivative to a fibre vector before reading the upper
frame gives the same physical vector as the lower reading (X l.5845–5849). -/
theorem angularFrame_return (s : ℝ) (v : ℂ) :
    angularFrame (s + 2 * Real.pi) (-v) = angularFrame s v := by
  simp [angularFrame_apply, add_div, Circle.exp_add,
    show 2 * Real.pi / 2 = Real.pi by ring, Complex.exp_pi_mul_I]

/-- The placement of a thickened slab in the actual section times cobordism
height (X l.5844–5849, 5860–5861). -/
def placeSlab {V : Opens ℂ} {J : Opens ℝ} (s : ℝ) (p : cutSlab V J) :
    Section × ℝ :=
  (unfoldSlab s p, (cutCoordinates p).2.2)

/-- Below one full turn in width, the placement distinguishes the full
coordinates, including the cobordism height (X l.5860–5861). -/
theorem placeSlab_injective {V : Opens ℂ} {J : Opens ℝ}
    (hJ : ∀ a ∈ J, ∀ b ∈ J, |a - b| < 2 * Real.pi) (s : ℝ) :
    Function.Injective (placeSlab (V := V) (J := J) s) := by
  intro p q hpq
  obtain ⟨n, ht, hz⟩ := (unfoldAngle_eq_iff _ _).mp (congrArg Prod.fst hpq)
  have hd := hJ _ p.property.2.2 _ q.property.2.2
  have ht' : (cutCoordinates p).2.1 - (cutCoordinates q).2.1 = (n : ℝ) * (2 * Real.pi) := by
    linarith [ht]
  rw [ht', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hd
  have hn : |n| < 1 := by
    have hreal : |(n : ℝ)| < 1 :=
      (mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp
        (by simpa only [one_mul] using hd)
    exact_mod_cast hreal
  have hn0 : n = 0 := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hn
    omega
  apply Subtype.ext
  apply cutCoordinates.injective
  exact Prod.ext (by simpa [hn0] using hz)
    (Prod.ext (sub_eq_zero.mp (by simpa [hn0] using ht'))
      (congrArg (fun r : Section × ℝ => r.2) hpq))

/-- The two placements are pointwise equal across the transition, including
the cobordism height (X l.5844–5849, 5860–5861). -/
theorem placeSlab_return {V V' : Opens ℂ} {J : Opens ℝ}
    (hV : ∀ z : ℂ, -z ∈ V' ↔ z ∈ V) (s : ℝ) (p : cutSlab V J) :
    placeSlab (s + 2 * Real.pi) (cutSlabReturn J hV p) = placeSlab s p :=
  Prod.ext (unfoldSlab_return hV s p)
    (by simp only [placeSlab, cutSlabReturn_val, cutCoordinates_slabNeg])

/-- The outer cuff on the pants side is the preimage of the marked outer
orbit annulus (X l.5845–5849, 5865–5867). -/
def fixedCutCuff : Opens ℂ :=
  Opens.comap ⟨fun z : ℂ => z ^ 2, continuous_id.pow 2⟩ fixedCuffBase

/-- The two ordinary-hole banks distinguished by the sign of the real
part of the lifted pants coordinate (X l.5866–5869). -/
def exchangedCutCuff (sheet : Bool) : Opens ℂ :=
  Opens.comap ⟨fun z : ℂ => z ^ 2, continuous_id.pow 2⟩ exchangedCuffBase ⊓
    if sheet then ⟨{z | z.re < 0}, isOpen_lt Complex.continuous_re continuous_const⟩
    else ⟨{z | 0 < z.re}, isOpen_lt continuous_const Complex.continuous_re⟩

theorem neg_mem_fixedCutCuff (z : ℂ) : -z ∈ fixedCutCuff ↔ z ∈ fixedCutCuff := by
  simp only [fixedCutCuff, Opens.mem_comap, ContinuousMap.coe_mk, neg_sq]

theorem neg_mem_exchangedCutCuff (sheet : Bool) (z : ℂ) :
    -z ∈ exchangedCutCuff (!sheet) ↔ z ∈ exchangedCutCuff sheet := by
  cases sheet <;> simp [exchangedCutCuff]

end ExoticS4.KnotBar.CableBar
