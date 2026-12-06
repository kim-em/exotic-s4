module

public import ExoticS4.Paper.MatchedPin

/-! # The based meridian in the bar-03 compression test

This computes the one-color value of moving and closing the balanced pair
at the two ends of a marked product strip (X l.3549–3558, 3599–3627).
-/

@[expose] public section

namespace ExoticS4.Sewing.KnotCapCocone

open Matrix Characters.SL2
open scoped Kronecker TensorProduct

variable {k : Type} [Field k]

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) k
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) k
local notation "Mat₄" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k

/-- In the tensor basis of the positive core and its dual, simultaneous
transport acts by the matrix of the lift and the transpose of its inverse
(X l.3569–3575, 3599–3603, 3621–3627). -/
noncomputable def pairedTransport : SL₂ →* Mat₄ where
  toFun G := (G : Mat₂) ⊗ₖ ((G⁻¹ : SL₂) : Mat₂)ᵀ
  map_one' := by
    simpa only [inv_one] using!
      (show (1 : Mat₂) ⊗ₖ (1 : Mat₂)ᵀ = (1 : Mat₄) by rw [transpose_one, one_kronecker_one])
  map_mul' G H := by
    simpa only [_root_.mul_inv_rev] using!
      (show ((G : Mat₂) * (H : Mat₂)) ⊗ₖ
          (((H⁻¹ : SL₂) : Mat₂) * ((G⁻¹ : SL₂) : Mat₂))ᵀ =
          ((G : Mat₂) ⊗ₖ ((G⁻¹ : SL₂) : Mat₂)ᵀ) *
          ((H : Mat₂) ⊗ₖ ((H⁻¹ : SL₂) : Mat₂)ᵀ) by
        rw [transpose_mul, mul_kronecker_mul])

/-- The two actions of a based continuation agree on the product generator
in the lower and upper frames (X l.3599–3605, 3613–3619). -/
theorem pairedTransport_ends (G₀ G₁ Q : SL₂) (h : G₁ * Q = Q * G₀) :
    pairedTransport G₁ * pairedTransport Q = pairedTransport Q * pairedTransport G₀ := by
  simpa only [map_mul] using congrArg pairedTransport h

/-- Closing the transported pair by the bends gives the squared trace
(X l.3552–3554, 3595–3598, 3621–3627). -/
theorem trace_pairedTransport (G : SL₂) : (pairedTransport G).trace = tr G ^ 2 :=
  (trace_kronecker _ _).trans
    ((congrArg (tr G * ·) (trace_transpose _)).trans
      ((congrArg (tr G * ·) (tr_inv G)).trans (pow_two _).symm))

/-- The empty tensor on the product strip preserves the exterior entry
(X l.3551–3552, 3613–3619, 3775–3777). -/
theorem empty_cap {E : Type*} [AddCommGroup E] [Module k E] (e : E) :
    TensorProduct.rid k E (e ⊗ₜ[k] (1 : k)) = e := by
  simp

variable {B : BarGroups} [CharZero k] (pin : MatchedPin k B)

/-- On bar 03 the based meridian is the product of the two marked self
circles. Its closed transport reads the pin's squared trace
(X l.868–879, 1079–1090, 3552–3554, 3621–3627). -/
theorem trace_bar03_meridian :
    (pairedTransport (pin.ρ 0 (B.selfA 0 * B.selfB 0))).trace = pin.c ^ 2 :=
  (trace_pairedTransport _).trans (congrArg (· ^ 2) pin.tr_c)

/-- The open meridian transport is a nonidentity boundary reading on
the balanced word (X l.1079–1090, 3599–3605). -/
theorem bar03_meridian_ne_one :
    pairedTransport (pin.ρ 0 (B.selfA 0 * B.selfB 0)) ≠ (1 : Mat₄) :=
  fun h => pin.generic.1 ((trace_bar03_meridian pin).symm.trans
    ((congrArg Matrix.trace h).trans (by norm_num [Matrix.trace_one, Fintype.card_prod])))

/-- A simply connected disk cannot by itself read the meridian. Any group
reading of a center loop contained in the disk, including one with a
basing path in the bar, gives the closed value four (X l.3599–3605,
3621–3627). -/
theorem trace_disk_loop {D : Type*} [TopologicalSpace D] [SimplyConnectedSpace D]
    {x : D} (γ : Path x x) (read : KnotBar.PathGroup D x →* B.H 0) :
    (pairedTransport (pin.ρ 0 (read (KnotBar.pathClass γ)))).trace = 4 := by
  norm_num [KnotBar.pathClass_eq (SimplyConnectedSpace.paths_homotopic γ (Path.refl x)),
    trace_pairedTransport]

include pin in
/-- A loop read solely inside the trivializing disk cannot have the
marked peripheral class in the knot bar (X l.3599–3605, 3621–3627). -/
theorem disk_loop_ne_bar03_meridian {D : Type*} [TopologicalSpace D] [SimplyConnectedSpace D]
    {x : D} (γ : Path x x) (read : KnotBar.PathGroup D x →* B.H 0) :
    read (KnotBar.pathClass γ) ≠ B.selfA 0 * B.selfB 0 :=
  fun h => pin.generic.1 ((trace_bar03_meridian pin).symm.trans
    ((congrArg (fun g => (pairedTransport (pin.ρ 0 g)).trace) h).symm.trans
      (trace_disk_loop pin γ read)))

/-- For the two readings with the pinned trace, closing the meridian
commutes with the untouched cuff action. The coefficient is evaluated
before contraction with the positive cap (X l.3555–3558, 3613–3619,
3621–3627, 3755–3763). -/
theorem closed_ends {E : Type*} [AddCommGroup E] [Module k E] (u : E →ₗ[k] E) (e : E)
    (G₀ G₁ : SL₂) (h₀ : tr G₀ = pin.c) (h₁ : tr G₁ = pin.c) :
    TensorProduct.rid k E (u e ⊗ₜ[k] (pairedTransport G₁).trace) =
      u (TensorProduct.rid k E (e ⊗ₜ[k] (pairedTransport G₀).trace)) := by
  simp only [trace_pairedTransport, h₀, h₁, TensorProduct.rid_tmul, map_smul]

end ExoticS4.Sewing.KnotCapCocone
