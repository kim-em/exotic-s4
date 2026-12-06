import ExoticS4.Paper.Characters.CyclotomicReduction
import ExoticS4.Paper.Characters.ProjectiveOrbitTraceTest
import ExoticS4.Paper.Manifold.SatelliteCompanion
import TauCeti.RingTheory.Valuation.Basic

/-!
# Squared-word commutators on the selected companion branches

Use the marked meridian and the positive half-power of the braid axis as
the two words on each torus-knot companion of X l.1537–1552. Their product is
the half-turn in the presentation (3.1).
-/

namespace ExoticS4.Spikes.U04Periodic

open Characters Characters.SL2 Characters.ProjectiveLine KnotBar.Satellite Matrix IsLocalRing
open scoped MatrixGroups

variable {K : Type*} [Field K]

/-- On the active component the meridian and the indicated power of the axis
have a squared-word commutator defect determined by the two marked traces. -/
theorem companion_squareWordDefect {p : ℕ} (hp : Odd p) (β : TorusKnotGroup p →* SL(2, K))
    (hb : (β (companionB p) ^ 2).val = -1) :
    let t := tr (β (companionMeridian p))
    let a := tr (β (companionAxis p))
    squareWordDefect (β (companionMeridian p)) (β (companionAxis p ^ ((p - 1) / 2))) =
      t ^ 2 * (2 - a) * (t ^ 2 - 2 - a) := by
  let r := β (companionAxis p)
  let b := β (companionB p)
  let m := (p - 1) / 2
  let d := r ^ m
  have hm : m * 2 + 1 = p := by obtain ⟨k, hk⟩ := hp; dsimp [m]; omega
  have hsq (g : SL(2, K)) : tr (g ^ 2) = tr g ^ 2 - 2 := by
    have h := trace_mul_add_trace_mul_inv g g
    rw [mul_inv_cancel, tr_one] at h
    rw [pow_two]
    linear_combination h
  have hb' : b ^ 2 = -1 := Subtype.ext (by rw [SpecialLinearGroup.coe_neg]; exact hb)
  have hneg (g : SL(2, K)) : tr (-g) = -tr g := by
    simp only [tr, SpecialLinearGroup.coe_neg, trace_neg]
  have hzero : tr b = 0 := by
    have h := hsq b
    rw [hb', hneg, tr_one] at h
    exact eq_zero_of_pow_eq_zero (by linear_combination -h : tr b ^ 2 = 0)
  have hrp : r ^ p = -1 := (map_pow β _ _).symm.trans <|
    (congrArg β (companionB_sq_eq_axis_pow p).symm).trans ((map_pow β _ _).trans hb')
  have hd : d ^ 2 = -r⁻¹ := by
    apply (mul_left_inj r).mp
    change (r ^ m) ^ 2 * r = _
    rw [← pow_mul, ← pow_succ, hm, hrp, neg_mul, inv_mul_cancel]
  have htr : tr d ^ 2 = 2 - tr r := by
    have h := hsq d
    rw [hd, hneg, tr_inv] at h
    linear_combination -h
  let μ := β (companionMeridian p)
  have hμ : μ * d = b := by simp [μ, companionMeridian, b, d, r, m]
  change squareWordDefect μ (β (companionAxis p ^ m)) = _
  rw [map_pow, squareWordDefect_eq]
  change tr μ ^ 2 * tr d ^ 2 * (tr (μ * d * μ⁻¹ * d⁻¹) - 2) = _
  rw [trace_commutator, hμ, hzero, htr]
  change _ = tr μ ^ 2 * (2 - tr r) * (tr μ ^ 2 - 2 - tr r)
  ring

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

private theorem exists_integral_axis (V : ValuationSubring K) [CharP (ResidueField V) 41]
    {z : K} {p : ℕ} [NeZero (p : ResidueField V)] (hp : p ≠ 0)
    (h₁ : ¬ 41 ≡ 1 [MOD p]) (h₂ : ¬ p ∣ 42) (hz : IsPrimitiveRoot (-z) p) :
    ∃ a : V, (a : K) = z + z⁻¹ ∧ frobenius (ResidueField V) 41 (residue V a) ≠ residue V a := by
  have hv := V.valuation.map_eq_one_of_pow_eq_one hp hz.pow_eq_one
  let w : V := ⟨-z, (V.valuation_le_one_iff _).mp hv.le⟩
  have hw : IsPrimitiveRoot w p := hz.of_map_of_injective (f := V.subtype) Subtype.val_injective
  let u := (hw.isUnit hp).unit
  have hu : (u : V) = w := (hw.isUnit hp).unit_spec
  let a : V := -((u : V) + (↑u⁻¹ : V))
  refine ⟨a, ?_, ?_⟩
  · change V.subtype a = _
    simp only [a, map_neg, map_add, map_units_inv, hu]
    change -(-z + (-z)⁻¹) = _
    rw [inv_neg, ← neg_add, neg_neg]
  · let e := residue V w
    have ha : residue V a = -(e + e⁻¹) := by
      simp only [a, map_neg, map_add, map_units_inv, hu, e]
    rw [ha, map_neg, ne_eq, neg_inj]
    intro he
    -- Frobenius carries exponent one to 41. The two traces agree only for
    -- exponents equal up to sign modulo the conductor.
    have heq : 2 + (e ^ 41 + (e ^ 41)⁻¹) = 2 + (e ^ 1 + (e ^ 1)⁻¹) := by
      simpa only [map_add, map_inv₀, frobenius_def, pow_one] using congrArg (2 + ·) he
    exact ((active_sq_trace_specialize_eq_iff (residue V) hw 41 1).mp heq).elim h₁ h₂

/-- For either selected prime and its specified meridian residue in characteristic
41, the defect on the two marked companion words comes from a valuation unit.
The residue formula keeps the axis trace of the chosen companion representation. -/
theorem selected_companion_orbit_unit [Algebra (ZMod 41) K] {p : ℕ} (V : ValuationSubring K)
    (β : TorusKnotGroup p →* SL(2, K)) {z : K} (hz : IsPrimitiveRoot (-z) p)
    (haxis : tr (β (companionAxis p)) = z + z⁻¹) (hb : (β (companionB p) ^ 2).val = -1)
    (t : V) (ht : tr (β (companionMeridian p)) = (t : K))
    (hseed : (p = 279047 ∧ residue V t = 32) ∨ (p = 20173 ∧ residue V t = 22)) :
    ∃ (a : V) (u : Vˣ), (a : K) = tr (β (companionAxis p)) ∧
      ((u : V) : K) =
        squareWordDefect (β (companionMeridian p)) (β (companionAxis p ^ ((p - 1) / 2))) ∧
      residue V u = residue V t ^ 2 * (2 - residue V a) * (residue V t ^ 2 - 2 - residue V a) := by
  let : CharP K 41 := charP_of_injective_algebraMap (algebraMap (ZMod 41) K).injective 41
  let : CharP V 41 := V.subtype.charP Subtype.val_injective 41
  let : CharP (ResidueField V) 41 := CharP.of_ringHom_of_ne_zero (residue V) 41 (by decide)
  let f := (residue V).comp (ZMod.castHom (dvd_refl 41) V)
  have hpn : (p : ResidueField V) ≠ 0 := by
    rcases hseed with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
        f.injective.ne (by decide : (279047 : ZMod 41) ≠ 0)
    · simpa only [Nat.cast_ofNat, map_ofNat, map_zero] using
        f.injective.ne (by decide : (20173 : ZMod 41) ≠ 0)
  let : NeZero (p : ResidueField V) := ⟨hpn⟩
  have hnum : Odd p ∧ p ≠ 0 ∧ ¬ 41 ≡ 1 [MOD p] ∧ ¬ p ∣ 42 := by
    rcases hseed with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  obtain ⟨a, ha, hF⟩ := exists_integral_axis V hnum.2.1 hnum.2.2.1 hnum.2.2.2 hz
  let F := frobenius (ResidueField V) 41
  have htF : F (residue V t) = residue V t := by
    rcases hseed with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h, map_ofNat]
  have ht0 : residue V t ≠ 0 := by
    rcases hseed with ⟨_, h⟩ | ⟨_, h⟩
    · simpa only [h, map_ofNat, map_zero] using f.injective.ne (by decide : (32 : ZMod 41) ≠ 0)
    · simpa only [h, map_ofNat, map_zero] using f.injective.ne (by decide : (22 : ZMod 41) ≠ 0)
  have hne {x : ResidueField V} (hx : F x = x) : x - residue V a ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hF (h ▸ hx)
  let D := t ^ 2 * (2 - a) * (t ^ 2 - 2 - a)
  have hD : residue V D =
      residue V t ^ 2 * (2 - residue V a) * (residue V t ^ 2 - 2 - residue V a) := by
    simp only [D, map_mul, map_pow, map_sub, map_ofNat]
  have hu : IsUnit D := (residue_ne_zero_iff_isUnit D).mp (by
    rw [hD]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ht0) (hne (map_ofNat F 2)))
      (hne (by rw [map_sub, map_pow, htF, map_ofNat])))
  refine ⟨a, hu.unit, ha.trans haxis.symm, ?_, hu.unit_spec.symm ▸ hD⟩
  rw [hu.unit_spec, companion_squareWordDefect hnum.1 β hb, ht, haxis, ← ha]
  rfl

end ExoticS4.Spikes.U04Periodic
