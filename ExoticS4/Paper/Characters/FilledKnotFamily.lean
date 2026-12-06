module

public import ExoticS4.Paper.Characters.DoubleTwist
public import ExoticS4.Paper.Characters.DoubleTwistRationalPoint
public import ExoticS4.Paper.Manifold.SatelliteLink

/-!
# Fixing the double-twist data over the parameter curve

The generic matrices may live over a splitting field. Equation (3.8) recovers the
signed trace of `u * v⁻¹` over the original rational function field. The filled
relator then gives the equations of the double-twist curve over that same field
(X 1279–1285).
-/

public section

open Polynomial

namespace ExoticS4.Characters.DoubleTwist

open SL2

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

variable {L E : Type*} [Field L] [Field E] [Algebra (RatFunc L) E]

local notation "φ" => algebraMap (RatFunc L) E

/-- Two equal meridian traces let us recover the signed product trace from
three squared traces, provided the common meridian trace is nonzero. -/
theorem exists_ratFunc_meridian_product [CharZero E] (u v : SL₂ E) (hv : tr v = tr u)
    (hu : tr u ≠ 0) (c₂ p m : RatFunc L)
    (hc₂ : φ c₂ = tr u ^ 2)
    (hp : φ p = tr (u * v⁻¹) ^ 2) (hm : φ m = tr (u * v) ^ 2) :
    ∃ t : RatFunc L, φ t = tr (u * v⁻¹) := by
  refine ⟨(c₂ ^ 2 + p - m) / (2 * c₂), ?_⟩
  have hc : 2 * tr u ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hu)
  simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_ofNat, hc₂, hp, hm]
  apply (div_eq_iff hc).mpr
  have he := sq_trace_identity u v⁻¹
  rw [tr_inv, inv_inv, hv] at he
  linear_combination -he

private theorem map_cheb_eval (s : RatFunc L) (n : ℤ) :
    φ ((Chebyshev.S (RatFunc L) n).eval s) = (Chebyshev.S E n).eval (φ s) := by
  rw [← eval₂_hom, ← eval_map, Chebyshev.map_S]

/-- The three rational coordinates of the filled pair are constant. The
commutator trace hypothesis gives the irreducibility condition `d₀ ≠ 0` of
(3.2). The longitude and signed product traces descend over the original
parameter field using only the squared meridian trace. -/
theorem constant_trace_data_of_squared [IsAlgClosed L] [CharZero L] [CharZero E]
    {n : ℤ} (hn : 5 ≤ n.natAbs)
    (u v : SL₂ E) (hrel : w u v ^ n * u * (w u v ^ n)⁻¹ = v)
    (hu : tr u ≠ 0) (hirr : tr (u * v * u⁻¹ * v⁻¹) ≠ 2)
    (c₂ p m : RatFunc L) (hc₂ : φ c₂ = tr u ^ 2)
    (hp : φ p = tr (u * v⁻¹) ^ 2) (hm : φ m = tr (u * v) ^ 2) :
    ∃ s₀ t₀ c₀ : L, tr (w u v) = φ (RatFunc.C s₀) ∧
      tr (u * v⁻¹) = φ (RatFunc.C t₀) ∧ c₂ = RatFunc.C c₀ := by
  have hv : tr v = tr u := by rw [← hrel, tr_conj]
  have hne : u ≠ v := by
    rintro rfl
    apply hirr
    rw [mul_assoc u u u⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel, tr_one]
  obtain ⟨t, ht⟩ := exists_ratFunc_meridian_product u v hv hu c₂ p m hc₂ hp hm
  let s := 2 + t ^ 2 * ((t - 2) * (t + 2 - c₂))
  have hs : φ s = tr (w u v) := by
    simp only [s, map_add, map_sub, map_mul, map_pow, map_ofNat, ht, hc₂]
    exact (tr_w rfl hv).symm
  have h33 : (Chebyshev.S (RatFunc L) (n - 2)).eval s =
      (Chebyshev.S (RatFunc L) (n - 1)).eval s * (1 - t * (t - 1) * (t + 2 - c₂)) := by
    apply (algebraMap (RatFunc L) E).injective
    simp only [map_mul, map_sub, map_add, map_ofNat, map_one, map_cheb_eval, hs, ht, hc₂]
    exact (relator_iff rfl hv hne n).mp hrel
  have hd : (t - 2) * (t + 2 - c₂) ≠ 0 := by
    intro hz
    have H := congrArg φ hz
    simp only [map_zero, map_mul, map_sub, map_add, map_ofNat, ht, hc₂,
      ← trace_commutator_eq rfl hv] at H
    exact hirr (sub_eq_zero.mp H)
  obtain ⟨s₀, t₀, c₀, hS, hT, hC⟩ := rational_constant_of_natAbs hn rfl h33 hd
  exact ⟨s₀, t₀, c₀, hs.symm.trans (congrArg φ hS), ht.symm.trans (congrArg φ hT), hC⟩

open KnotBar.Satellite.LinkGroup in
/-- On the marked crossing-circle link, a representation satisfying the twist
slope has constant filled-knot data once the three squared traces descend.
The first coordinate is the signed crossing-circle longitude trace. -/
theorem constant_trace_data_of_filled_link [IsAlgClosed L] [CharZero L] [CharZero E]
    {n : ℤ} (hn : 5 ≤ n.natAbs) (ρ : KnotBar.Satellite.LinkGroup →* SL₂ E)
    (hfill : ρ mJ = ρ lJ ^ n) (hu : tr (ρ u) ≠ 0)
    (hirr : tr (ρ u * ρ v * (ρ u)⁻¹ * (ρ v)⁻¹) ≠ 2)
    (c₂ p m : RatFunc L) (hc₂ : φ c₂ = tr (ρ u) ^ 2)
    (hp : φ p = tr (ρ u * (ρ v)⁻¹) ^ 2) (hm : φ m = tr (ρ u * ρ v) ^ 2) :
    ∃ s₀ t₀ c₀ : L, tr (ρ lJ) = φ (RatFunc.C s₀) ∧
      tr (ρ u * (ρ v)⁻¹) = φ (RatFunc.C t₀) ∧ c₂ = RatFunc.C c₀ := by
  have hw : ρ lJ = w (ρ u) (ρ v) := by
    rw [lJ_eq_doubleTwist_w]
    simp only [w, map_mul, map_inv, map_pow]
  have hrel : w (ρ u) (ρ v) ^ n * ρ u * (w (ρ u) (ρ v) ^ n)⁻¹ = ρ v := by
    rw [← hw, ← hfill, ← map_inv, ← map_mul, ← map_mul, conj_mJ_u]
  rw [hw]
  exact constant_trace_data_of_squared hn _ _ hrel hu hirr c₂ p m hc₂ hp hm

end ExoticS4.Characters.DoubleTwist
