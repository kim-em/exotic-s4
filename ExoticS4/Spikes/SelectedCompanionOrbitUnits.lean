import ExoticS4.Paper.Characters.CyclotomicReduction
import ExoticS4.Paper.Characters.ProjectiveOrbitTraceTest
import ExoticS4.Paper.Manifold.SatelliteCompanion
import TauCeti.RingTheory.Valuation.Basic

/-!
# Squared-word commutators on the selected companion branches

For the companion pair in X l.1537–1552, compute the ordinary commutator of the
braid axis and the meridian, the factor defining the principal open, and the
squared-word test. The defining relation (3.1) also gives the test for the
meridian and the positive half-power of the axis.
-/

namespace ExoticS4.Spikes.U04Periodic

open Characters Characters.SL2 Characters.ProjectiveLine KnotBar.Satellite Matrix IsLocalRing
open scoped MatrixGroups

variable {K : Type*} [Field K]

private theorem companion_marked_traces {p : ℕ} (hp : Odd p) (β : TorusKnotGroup p →* SL(2, K))
    (hb : (β (companionB p) ^ 2).val = -1) :
    let μ := β (companionMeridian p)
    let r := β (companionAxis p)
    let d := β (companionAxis p ^ ((p - 1) / 2))
    tr d ^ 2 = 2 - tr r ∧ tr (μ * d) = 0 ∧ tr (μ * r⁻¹) = tr μ := by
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
  simp only [map_pow]
  refine ⟨htr, hμ ▸ hzero, ?_⟩
  have hμ' : b * d⁻¹ = μ := by rw [← hμ, mul_inv_cancel_right]
  have hbd := trace_mul_add_trace_mul_inv b d
  rw [hμ', hzero, zero_mul] at hbd
  have hr : r⁻¹ = -(d ^ 2) := by rw [hd, neg_neg]
  change tr (μ * r⁻¹) = tr μ
  rw [hr, mul_neg, pow_two, ← mul_assoc, hμ, hneg]
  linear_combination -hbd

/-- On the active component the meridian and the indicated power of the axis
have a squared-word commutator defect determined by the two marked traces. -/
theorem companion_squareWordDefect {p : ℕ} (hp : Odd p) (β : TorusKnotGroup p →* SL(2, K))
    (hb : (β (companionB p) ^ 2).val = -1) :
    let t := tr (β (companionMeridian p))
    let a := tr (β (companionAxis p))
    squareWordDefect (β (companionMeridian p)) (β (companionAxis p ^ ((p - 1) / 2))) =
      t ^ 2 * (2 - a) * (t ^ 2 - 2 - a) := by
  obtain ⟨hd, hμ, _⟩ := companion_marked_traces hp β hb
  dsimp only
  rw [squareWordDefect_eq, trace_commutator, hd, hμ]
  ring

/-- The ordinary commutator defect for the axis and meridian in the S3-08
principal-open factor, expressed in their marked traces. -/
theorem companion_axis_commutator {p : ℕ} (hp : Odd p) (β : TorusKnotGroup p →* SL(2, K))
    (hb : (β (companionB p) ^ 2).val = -1) :
    let r := β (companionAxis p)
    let μ := β (companionMeridian p)
    tr (r * μ * r⁻¹ * μ⁻¹) - 2 = (2 - tr r) * (tr μ ^ 2 - 2 - tr r) := by
  have h := (companion_marked_traces hp β hb).2.2
  let r := β (companionAxis p)
  let μ := β (companionMeridian p)
  change tr (μ * r⁻¹) = tr μ at h
  have hprod := tr_mul_inv μ r
  rw [h, tr_mul_comm μ r] at hprod
  change tr (r * μ * r⁻¹ * μ⁻¹) - 2 = _
  rw [trace_commutator, show tr (r * μ) = tr μ * tr r - tr μ by linear_combination hprod]
  change _ = (2 - tr r) * (tr μ ^ 2 - 2 - tr r)
  ring

/-- The squared-word defect for the blueprint pair is the ordinary defect
times the squares of the two marked traces. -/
theorem companion_axis_squareWordDefect {p : ℕ} (hp : Odd p) (β : TorusKnotGroup p →* SL(2, K))
    (hb : (β (companionB p) ^ 2).val = -1) :
    let a := tr (β (companionAxis p))
    let t := tr (β (companionMeridian p))
    squareWordDefect (β (companionAxis p)) (β (companionMeridian p)) =
      a ^ 2 * t ^ 2 * ((2 - a) * (t ^ 2 - 2 - a)) := by
  rw [squareWordDefect_eq, companion_axis_commutator hp β hb]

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

private theorem selected_companion_trace_units [Algebra (ZMod 41) K] {p : ℕ}
    (V : ValuationSubring K) {z : K} (hz : IsPrimitiveRoot (-z) p) (t : V)
    (hseed : (p = 279047 ∧ residue V t = 32) ∨ (p = 20173 ∧ residue V t = 22)) :
    ∃ a : V, (a : K) = z + z⁻¹ ∧ Odd p ∧ IsUnit a ∧ IsUnit t ∧
      IsUnit ((2 - a) * (t ^ 2 - 2 - a)) := by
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
  refine ⟨a, ha, hnum.1, (residue_ne_zero_iff_isUnit a).mp ?_,
    (residue_ne_zero_iff_isUnit t).mp ht0, (residue_ne_zero_iff_isUnit _).mp ?_⟩
  · exact fun h ↦ hF (h ▸ map_zero F)
  · simp only [map_mul, map_sub, map_ofNat, map_pow]
    exact mul_ne_zero (hne (map_ofNat F 2)) (hne (by rw [map_sub, map_pow, htF, map_ofNat]))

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
  obtain ⟨a, ha, hp, _, htu, hδ⟩ := selected_companion_trace_units V hz t hseed
  have hu := (htu.pow 2).mul hδ
  refine ⟨a, hu.unit, ha.trans haxis.symm, ?_, ?_⟩
  · rw [hu.unit_spec, companion_squareWordDefect hp β hb, ht, haxis, ← ha, mul_assoc]
    rfl
  · simp only [hu.unit_spec, map_mul, map_pow, map_sub, map_ofNat, mul_assoc]

/-- On each selected branch both the ordinary S3-08 principal-open factor
`tr r * tr μ * (tr [r,μ] - 2)` and the squared-word test for the very same
axis and meridian are images of units in the common valuation ring. -/
theorem selected_companion_axis_units [Algebra (ZMod 41) K] {p : ℕ} (V : ValuationSubring K)
    (β : TorusKnotGroup p →* SL(2, K)) {z : K} (hz : IsPrimitiveRoot (-z) p)
    (haxis : tr (β (companionAxis p)) = z + z⁻¹) (hb : (β (companionB p) ^ 2).val = -1)
    (t : V) (ht : tr (β (companionMeridian p)) = (t : K))
    (hseed : (p = 279047 ∧ residue V t = 32) ∨ (p = 20173 ∧ residue V t = 22)) :
    let r := β (companionAxis p)
    let μ := β (companionMeridian p)
    ∃ f d : Vˣ, ((f : V) : K) = tr r * tr μ * (tr (r * μ * r⁻¹ * μ⁻¹) - 2) ∧
      ((d : V) : K) = squareWordDefect r μ := by
  obtain ⟨a, ha, hp, hau, htu, hδ⟩ := selected_companion_trace_units V hz t hseed
  have hf := (hau.mul htu).mul hδ
  have hd := ((hau.pow 2).mul (htu.pow 2)).mul hδ
  refine ⟨hf.unit, hd.unit, ?_, ?_⟩
  · rw [hf.unit_spec, companion_axis_commutator hp β hb, ht, haxis, ← ha]
    rfl
  rw [hd.unit_spec, companion_axis_squareWordDefect hp β hb, ht, haxis, ← ha]
  rfl

end ExoticS4.Spikes.U04Periodic
