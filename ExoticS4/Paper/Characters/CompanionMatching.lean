import ExoticS4.Paper.Characters.Recovery
import Mathlib.GroupTheory.PresentedGroup
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ConjugacyClasses

/-!
# Matching a torus-knot companion to a prescribed meridian

Write `p = 2m + 1` and fix an active eigenvalue `z` with `zᵖ = -1`
and `z² ≠ 1`. For meridian trace `t`, take `r = diag(z,z⁻¹)` and
`b = [[a,1],[-1-a²,-a]]` with `a = t / (z⁻ᵐ-zᵐ)`. The meridian
`b r⁻ᵐ` then has trace `t`. The two entries off the diagonal are both
nonzero precisely when `t² ≠ 2 + z + z⁻¹`. For a regular meridian, a
change of basis identifies the matrix itself with the prescribed one.
This is the companion converse of X §3, following Lemma 3.1.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace ExoticS4.Characters

open SL2

variable {K : Type*} [Field K]

local notation "M₂" => Matrix (Fin 2) (Fin 2) K
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2) K
local notation:1024 "↑ₘ" g:1024 => ((g : SL₂) : M₂)

private def axis (z : K) (hz : z ≠ 0) : SL₂ :=
  ⟨!![z, 0; 0, z⁻¹], by simp [det_fin_two, hz]⟩

private def halfTurn (a : K) : SL₂ :=
  ⟨!![a, 1; -1 - a ^ 2, -a], by simp [det_fin_two]; ring⟩

private theorem axis_pow {z : K} (hz : z ≠ 0) (n : ℕ) :
    ↑ₘ(axis z hz ^ n) = !![z ^ n, 0; 0, (z ^ n)⁻¹] := by
  induction n with
  | zero => simp [one_fin_two]
  | succ n ih =>
    rw [pow_succ]
    change ↑ₘ(axis z hz ^ n) * !![z, 0; 0, z⁻¹] = _
    rw [ih, pow_succ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private theorem halfTurn_trace (a : K) : tr (halfTurn a) = 0 := by
  simp [tr, halfTurn, trace_fin_two]

private theorem halfTurn_sq (a : K) : ↑ₘ(halfTurn a ^ 2) = -1 := by
  rw [pow_two]
  change ↑ₘ(halfTurn a) * ↑ₘ(halfTurn a) = _
  rw [coe_mul_self, halfTurn_trace, zero_smul, zero_sub]

private theorem not_scalar_of_regular {g : SL₂} (h : tr g ^ 2 ≠ 4) :
    ↑ₘg ∉ Set.range (Matrix.scalar (Fin 2)) := by
  rintro ⟨a, ha⟩
  apply h
  have hd := g.det_coe
  rw [← ha] at hd
  have ht : tr g = 2 * a := by rw [tr, ← ha]; simp
  have ha2 : a ^ 2 = 1 := by simpa using hd
  rw [ht, mul_pow, ha2]
  ring

private def conjSL (C : GL (Fin 2) K) : SL₂ →* SL₂ :=
  SpecialLinearGroup.toGLKerEquiv.symm.toMonoidHom.comp
    (((MulAut.conj C).toMonoidHom.comp SpecialLinearGroup.toGL).codRestrict
      GeneralLinearGroup.det.ker fun g ↦ by
        change GeneralLinearGroup.det (C * SpecialLinearGroup.toGL g * C⁻¹) = 1
        simp)

private theorem conjSL_toGL (C : GL (Fin 2) K) (g : SL₂) :
    SpecialLinearGroup.toGL (conjSL C g) = C * SpecialLinearGroup.toGL g * C⁻¹ := by
  apply Units.ext
  rfl

private theorem conjSL_trace (C : GL (Fin 2) K) (g : SL₂) :
    tr (conjSL C g) = tr g := by
  change ((SpecialLinearGroup.toGL (conjSL C g)).val).trace = _
  rw [conjSL_toGL]
  exact Matrix.trace_units_conj C _

private theorem model_pair (m : ℕ) (z t : K) (hzp : z ^ (2 * m + 1) = -1)
    (hz : z ^ 2 ≠ 1) (ht : t ^ 2 ≠ 2 + (z + z⁻¹)) :
    ∃ r b : SL₂, r ^ (2 * m + 1) = b ^ 2 ∧ tr b = 0 ∧ tr r = z + z⁻¹ ∧
      tr (b * (r ^ m)⁻¹) = t ∧ tr (r * b * r⁻¹ * b⁻¹) ≠ 2 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzp
  let u := z ^ m
  have hu : u ≠ 0 := pow_ne_zero m hz0
  have huz : u ^ 2 * z = -1 := by
    change (z ^ m) ^ 2 * z = -1
    rw [← pow_mul, ← pow_succ, Nat.mul_comm m 2]
    exact hzp
  have hu2 : u ^ 2 = -z⁻¹ := by apply (mul_left_inj' hz0).mp; simpa [hz0] using huz
  have hui : (u⁻¹) ^ 2 = -z := by
    simpa only [inv_pow, inv_neg, inv_inv] using congrArg Inv.inv hu2
  let d := u⁻¹ - u
  have hd2 : d ^ 2 = -(2 + (z + z⁻¹)) := by
    dsimp [d]
    rw [sub_sq, hui, hu2]
    field_simp
    ring
  have hd : d ≠ 0 := by
    intro h
    have hueq : u⁻¹ = u := sub_eq_zero.mp h
    have h1 : u ^ 2 = 1 := by
      simpa only [pow_two, hueq] using inv_mul_cancel₀ hu
    rw [h1, one_mul] at huz
    exact hz (by rw [huz]; norm_num)
  let a := t / d
  have ha : 1 + a ^ 2 ≠ 0 := by
    intro he
    apply ht
    have had : a * d = t := div_mul_cancel₀ _ hd
    rw [← had, mul_pow, ← neg_neg (2 + (z + z⁻¹)), ← hd2]
    linear_combination d ^ 2 * he
  have hzz : z - z⁻¹ ≠ 0 := by
    intro h
    exact hz (by simpa only [pow_two, ← sub_eq_zero.mp h] using mul_inv_cancel₀ hz0)
  let r := axis z hz0
  let b := halfTurn a
  refine ⟨r, b, Subtype.ext ?_, halfTurn_trace a, ?_, ?_, ?_⟩
  · rw [axis_pow, hzp, halfTurn_sq]
    simp [one_fin_two]
  · simp [r, axis, tr, trace_fin_two]
  · rw [tr_mul_inv, halfTurn_trace, zero_mul, zero_sub]
    change -(↑ₘb * ↑ₘ(axis z hz0 ^ m)).trace = t
    rw [axis_pow]
    simp only [b, halfTurn, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
      cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, add_zero, zero_add,
      neg_mul]
    change -(a * u + -(a * u⁻¹)) = t
    calc
      _ = a * d := by dsimp [d]; ring
      _ = t := div_mul_cancel₀ _ hd
  · have htrb : tr (r * b) = a * (z - z⁻¹) := by
      change (!![z, 0; 0, z⁻¹] * !![a, 1; -1 - a ^ 2, -a] : M₂).trace = _
      simp [trace_fin_two]
      ring
    have htr : tr r = z + z⁻¹ := by simp [r, axis, tr, trace_fin_two]
    rw [trace_commutator, htr, halfTurn_trace, htrb]
    intro he
    apply (mul_ne_zero (pow_ne_zero 2 hzz) ha)
    have hi : z * z⁻¹ = 1 := mul_inv_cancel₀ hz0
    linear_combination he - 4 * hi

/-- In the active component with axis eigenvalues `z,z⁻¹`, a prescribed
regular meridian `W` is attained by an irreducible companion pair whenever
`(tr W)² ≠ 2 + z + z⁻¹`. The equality `b = W rᵐ` matches the matrix itself. -/
theorem exists_companion_pair_of_regular_meridian (m : ℕ) (z : K) (W : SL₂)
    (hzp : z ^ (2 * m + 1) = -1) (hz : z ^ 2 ≠ 1)
    (hreg : tr W ^ 2 ≠ 4) (hexc : tr W ^ 2 ≠ 2 + (z + z⁻¹)) :
    ∃ r b : SL₂, r ^ (2 * m + 1) = b ^ 2 ∧ ↑ₘ(b ^ 2) = -1 ∧ tr r = z + z⁻¹ ∧
      b = W * r ^ m ∧ ¬ IsReduciblePair ↑ₘr ↑ₘb := by
  obtain ⟨r, b, hrel, hb, hr, hw, hcomm⟩ := model_pair m z (tr W) hzp hz hexc
  let w := b * (r ^ m)⁻¹
  have hrg : tr w ^ 2 ≠ 4 := hw ▸ hreg
  obtain ⟨C, hC⟩ := isConj_iff.mp ((TauCeti.isConj_iff_of_notMem_range_scalar
    (g := SpecialLinearGroup.toGL w) (h := SpecialLinearGroup.toGL W)
    (not_scalar_of_regular hrg) (not_scalar_of_regular hreg)).mpr ⟨hw, by simp⟩)
  have hwC : conjSL C w = W := SpecialLinearGroup.toGL_injective ((conjSL_toGL C w).trans hC)
  refine ⟨conjSL C r, conjSL C b, by simpa using congrArg (conjSL C) hrel, ?_,
    (conjSL_trace C r).trans hr, ?_, not_isReduciblePair_of_trace_commutator ?_⟩
  · rw [pow_two]
    change ↑ₘ(conjSL C b) * ↑ₘ(conjSL C b) = _
    rw [coe_mul_self, conjSL_trace, hb, zero_smul, zero_sub]
  · rw [← hwC, ← map_pow, ← map_mul]
    simp [w]
  · simpa only [← map_inv, ← map_mul, conjSL_trace] using hcomm

/-- In the regular meridian locus the exceptional trace equation excludes
at most two values, counted without multiplicity. -/
theorem exists_companion_exceptional_traces (z : K) :
    ∃ E : Finset K, E.card ≤ 2 ∧ ∀ t : K, t ∈ E ↔ t ^ 2 = 2 + (z + z⁻¹) := by
  classical
  let c := 2 + (z + z⁻¹)
  let P := Polynomial.X ^ 2 - Polynomial.C c
  refine ⟨P.roots.toFinset, P.roots.toFinset_card_le.trans
    (Polynomial.card_roots_X_pow_sub_C (by decide : 0 < 2) c), fun t ↦ ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (by decide) c)]
  simp [Polynomial.IsRoot, c, sub_eq_zero]

/-- The torus-knot presentation used by `KnotBarSphere.companion₁` and
`KnotBarSphere.companion₂`. Generator zero is `b`, generator one is `r`. -/
abbrev CompanionPresentation (p : ℕ) :=
  PresentedGroup ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p)⁻¹} : Set (FreeGroup (Fin 2)))

/-- The oriented companion meridian `b r^{-(p-1)/2}` from (3.1). -/
def companionMeridian (p : ℕ) : CompanionPresentation p :=
  PresentedGroup.of 0 * (PresentedGroup.of 1 ^ ((p - 1) / 2))⁻¹

/-- The preferred longitude from `f = λ μ^{2p}`, with `f = b²`. -/
def companionLongitude (p : ℕ) : CompanionPresentation p :=
  PresentedGroup.of 0 ^ 2 * (companionMeridian p ^ (2 * p))⁻¹

/-- For every admissible axis eigenvalue and every regular meridian away from
the exceptional trace equation, the actual companion presentation has an
irreducible representation with the prescribed meridian and active marker. -/
theorem exists_companion_representation_of_regular_meridian {p : ℕ} (hodd : Odd p)
    {z : K} (hzp : z ^ p = -1) (hz : z ≠ -1) (W : SL₂)
    (hreg : tr W ^ 2 ≠ 4) (hexc : tr W ^ 2 ≠ 2 + (z + z⁻¹)) :
    ∃ ρ : CompanionPresentation p →* SL₂,
      ρ (companionMeridian p) = W ∧ tr (ρ (PresentedGroup.of 1)) = z + z⁻¹ ∧
      ↑ₘ(ρ (PresentedGroup.of 0) ^ 2) = -1 ∧ ↑ₘ(ρ (companionLongitude p)) = -↑ₘ((W ^ (2 * p))⁻¹) ∧
      ¬ IsReduciblePair ↑ₘ(ρ (PresentedGroup.of 1)) ↑ₘ(ρ (PresentedGroup.of 0)) := by
  have hz2 : z ^ 2 ≠ 1 := by
    intro he
    rcases sq_eq_one_iff.mp he with hz1 | hneg
    · exact hz (hz1.trans (by simpa only [hz1, one_pow] using hzp))
    · exact hz hneg
  obtain ⟨m, hp⟩ := hodd
  have hhalf : (p - 1) / 2 = m := by omega
  obtain ⟨r, b, hrb, hb, hr, hw, hi⟩ := exists_companion_pair_of_regular_meridian m z W
    (hp ▸ hzp) hz2 hreg hexc
  let g : Fin 2 → SL₂ := ![b, r]
  have hrel : ∀ s ∈ ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p)⁻¹} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift g s = 1 := by
    rintro _ ⟨⟩
    simp [g, hp, hrb]
  let ρ := PresentedGroup.toGroup hrel
  have hμ : ρ (companionMeridian p) = W := by simp [ρ, companionMeridian, g, hhalf, hw]
  refine ⟨ρ, hμ, ?_, ?_, ?_, ?_⟩
  · simpa [ρ, g] using hr
  · simpa [ρ, g] using hb
  · simp only [companionLongitude, map_mul, map_inv, map_pow, hμ]
    have hgen : ρ (PresentedGroup.of 0) = b := by simp [ρ, g]
    rw [hgen]
    change ↑ₘ(b ^ 2) * ↑ₘ((W ^ (2 * p))⁻¹) = _
    rw [hb, neg_one_mul]
  · simpa [ρ, g] using hi

end ExoticS4.Characters
