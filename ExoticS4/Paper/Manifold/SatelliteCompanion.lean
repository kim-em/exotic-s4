/-
The torus-knot companion presentation and peripheral pair of X Section 3.1.
-/
module

public import ExoticS4.Paper.Manifold.SatelliteFilling

/-!
# The torus-knot companion group

Equation (3.1) of paper X (lines 980–990) presents the companion torus-knot group
`π₁ E(T(2, p))` on generators `b_T` (`0`) and `r` (`1`) with relation `b_T² = r^p = f`,
meridian `μ_T = b_T r^{-(p-1)/2}`, and preferred longitude specified by `f = λ_T μ_T^{2p}`.

This file defines `TorusKnotGroup p` using the exact presentation appearing in
`KnotBarSphere.companion₁` and `KnotBarSphere.companion₂` (`Paper/Construction.lean`,
lines 135–138), proves centrality of the Seifert fiber `f`, commutation of the peripheral
pair `(μ_T, λ_T)`, meridian normal generation for every odd `p` (discharging the companion
hypothesis of `Satellite.normallyGenerated`), the infinite-cyclic specialization at `p = 1`
(connecting to `Satellite.CyclicCompanion`), and the integer homology homomorphism certifying
that `μ_T` has multiplicity `1` and `λ_T` is null-homologous.
-/

@[expose] public section

set_option autoImplicit false

namespace ExoticS4.KnotBar.Satellite

/-- The single relator `b_T² r^{-p}` of the companion torus-knot presentation (X l.987). -/
def torusKnotRelator (p : ℕ) : FreeGroup (Fin 2) :=
  FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p)⁻¹

/-- The companion torus-knot group `⟨b_T, r | b_T² = r^p⟩` of (3.1), X l.987, matching
`KnotBarSphere.companion₁` and `KnotBarSphere.companion₂` definitionally. -/
abbrev TorusKnotGroup (p : ℕ) :=
  PresentedGroup ({torusKnotRelator p} : Set (FreeGroup (Fin 2)))

/-- The order-two exceptional core generator `b_T` of `TorusKnotGroup p` (X l.980–987). -/
def companionB (p : ℕ) : TorusKnotGroup p := PresentedGroup.of 0

/-- The braid-axis generator `r` of `TorusKnotGroup p` (X l.980–987). -/
def companionAxis (p : ℕ) : TorusKnotGroup p := PresentedGroup.of 1

/-- The Seifert fiber `f = b_T²` of `TorusKnotGroup p` (X l.987). -/
def companionFiber (p : ℕ) : TorusKnotGroup p := companionB p ^ 2

/-- The defining relation `b_T² = r^p` in `TorusKnotGroup p` (X l.987). -/
theorem companionB_sq_eq_axis_pow (p : ℕ) :
    companionB p ^ 2 = companionAxis p ^ p := by
  have h : PresentedGroup.mk {torusKnotRelator p}
      (FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ p)⁻¹) = 1 :=
    PresentedGroup.one_of_mem rfl
  rw [map_mul, map_inv, map_pow, map_pow, mul_inv_eq_one] at h
  exact h

/-- The Seifert fiber `f = b_T² = r^p` is central in `TorusKnotGroup p` (X l.987, 1004). -/
theorem commute_companionFiber (p : ℕ) (x : TorusKnotGroup p) :
    Commute (companionFiber p) x := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
  induction w using FreeGroup.induction_on with
  | one => simpa only [map_one] using Commute.one_right (companionFiber p)
  | of i =>
    fin_cases i
    · exact (Commute.refl (companionB p)).pow_left 2
    · change Commute (companionB p ^ 2) (companionAxis p)
      rw [companionB_sq_eq_axis_pow]
      exact (Commute.refl (companionAxis p)).pow_left p
  | inv_of i ih =>
    simpa only [map_inv] using ih.inv_right
  | mul a b iha ihb =>
    simpa only [map_mul] using iha.mul_right ihb

/-- The oriented meridian `μ_T = b_T r^{-(p-1)/2}` of `T(2, p)` from (3.1), X l.987. -/
def companionMeridian (p : ℕ) : TorusKnotGroup p :=
  companionB p * (companionAxis p ^ ((p - 1) / 2))⁻¹

/-- The preferred longitude `λ_T = f μ_T^{-2p}` of `T(2, p)` from `f = λ_T μ_T^{2p}`,
(3.1), X l.987. -/
def companionLongitude (p : ℕ) : TorusKnotGroup p :=
  companionFiber p * (companionMeridian p ^ (2 * p))⁻¹

/-- Equation (3.1), `f = λ_T μ_T^{2p}` (X l.987). -/
theorem companionLongitude_mul_meridian_pow (p : ℕ) :
    companionLongitude p * companionMeridian p ^ (2 * p) = companionFiber p := by
  simp [companionLongitude]

/-- The companion meridian and preferred longitude commute in `TorusKnotGroup p`. -/
theorem commute_companionMeridian_longitude (p : ℕ) :
    Commute (companionMeridian p) (companionLongitude p) := by
  unfold companionLongitude
  exact (commute_companionFiber p (companionMeridian p)).symm.mul_right
    (((Commute.refl (companionMeridian p)).pow_right (2 * p)).inv_right)

/-- For odd `p`, the meridian `μ_T` normally generates `TorusKnotGroup p`
(X l.989, 1003–1004: `p - 2(p - 1)/2 = 1`). -/
theorem normalClosure_companionMeridian {p : ℕ} (hp : Odd p) :
    Subgroup.normalClosure {companionMeridian p} = ⊤ := by
  obtain ⟨m, rfl⟩ := hp
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  have hmer_eq : companionMeridian (2 * m + 1) =
      companionB (2 * m + 1) * (companionAxis (2 * m + 1) ^ m)⁻¹ := by
    rw [companionMeridian, hm]
  let N : Subgroup (TorusKnotGroup (2 * m + 1)) :=
    Subgroup.normalClosure {companionMeridian (2 * m + 1)}
  let q := QuotientGroup.mk' N
  have hmer : q (companionB (2 * m + 1) * (companionAxis (2 * m + 1) ^ m)⁻¹) = 1 := by
    rw [← hmer_eq]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  have hb : q (companionB (2 * m + 1)) = q (companionAxis (2 * m + 1)) ^ m := by
    simpa only [map_mul, map_inv, map_pow, mul_inv_eq_one] using hmer
  have hrel : q (companionB (2 * m + 1)) ^ 2 = q (companionAxis (2 * m + 1)) ^ (2 * m + 1) := by
    simpa only [map_pow] using congrArg q (companionB_sq_eq_axis_pow (2 * m + 1))
  have hr : companionAxis (2 * m + 1) ∈ N := by
    refine (QuotientGroup.eq_one_iff _).1 ?_
    change q (companionAxis (2 * m + 1)) = 1
    rw [hb, ← pow_mul, mul_comm m 2, pow_succ] at hrel
    have hmul : q (companionAxis (2 * m + 1)) ^ (2 * m) * q (companionAxis (2 * m + 1)) =
        q (companionAxis (2 * m + 1)) ^ (2 * m) * 1 := by
      rw [mul_one]
      exact hrel.symm
    exact mul_left_cancel hmul
  have hb1 : companionB (2 * m + 1) ∈ N := by
    refine (QuotientGroup.eq_one_iff _).1 ?_
    change q (companionB (2 * m + 1)) = 1
    have hr1 : q (companionAxis (2 * m + 1)) = 1 := (QuotientGroup.eq_one_iff _).2 hr
    rw [hb, hr1, one_pow]
  rw [eq_top_iff]
  rintro x -
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
  induction w using FreeGroup.induction_on with
  | one => exact one_mem N
  | of i =>
    fin_cases i
    · exact hb1
    · exact hr
  | inv_of i ih =>
    simpa only [map_inv] using inv_mem ih
  | mul a b iha ihb =>
    simpa only [map_mul] using mul_mem iha ihb

/-- Generator values `(p, 2)` in `Multiplicative ℤ` for the abelianization of `TorusKnotGroup p`. -/
def companionGenWeight (p : ℕ) : Fin 2 → Multiplicative ℤ
  | 0 => Multiplicative.ofAdd (p : ℤ)
  | 1 => Multiplicative.ofAdd 2

/-- The abelianization map `TorusKnotGroup p →* Multiplicative ℤ` sending `b_T ↦ p` and `r ↦ 2`
(X l.984–989). -/
def companionAbelianization (p : ℕ) : TorusKnotGroup p →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := companionGenWeight p)
    (by
      rintro _ ⟨⟩
      simp only [torusKnotRelator, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of,
        companionGenWeight]
      apply Multiplicative.toAdd.injective
      simp
      omega)

@[simp] theorem companionAbelianization_b (p : ℕ) :
    companionAbelianization p (companionB p) = Multiplicative.ofAdd (p : ℤ) := by
  simp [companionAbelianization, companionB, companionGenWeight]

@[simp] theorem companionAbelianization_axis (p : ℕ) :
    companionAbelianization p (companionAxis p) = Multiplicative.ofAdd 2 := by
  simp [companionAbelianization, companionAxis, companionGenWeight]

/-- For odd `p`, `companionAbelianization p` sends `μ_T` to `+1` (X l.989). -/
@[simp] theorem companionAbelianization_meridian {p : ℕ} (hp : Odd p) :
    companionAbelianization p (companionMeridian p) = Multiplicative.ofAdd 1 := by
  obtain ⟨m, rfl⟩ := hp
  have hm : (2 * m + 1 - 1) / 2 = m := by omega
  simp only [companionMeridian, hm, map_mul, map_inv, map_pow,
    companionAbelianization_b, companionAbelianization_axis]
  apply Multiplicative.toAdd.injective
  simp
  omega

/-- For odd `p`, the preferred longitude `λ_T` vanishes in the abelianization (X l.987). -/
@[simp] theorem companionAbelianization_longitude {p : ℕ} (hp : Odd p) :
    companionAbelianization p (companionLongitude p) = 1 := by
  simp only [companionLongitude, companionFiber, map_mul, map_inv, map_pow,
    companionAbelianization_meridian hp, companionAbelianization_b]
  apply Multiplicative.toAdd.injective
  simp

/-- At `p = 1`, the companion meridian equals `b_T`. -/
@[simp] theorem companionMeridian_one : companionMeridian 1 = companionB 1 := by
  simp [companionMeridian]

/-- At `p = 1`, the companion preferred longitude is trivial (`1`). -/
@[simp] theorem companionLongitude_one : companionLongitude 1 = 1 := by
  simp [companionLongitude, companionFiber]

/-- Inverse map from `Multiplicative ℤ` to `TorusKnotGroup 1`, evaluating at `b_T`. -/
def fromCyclicOne : Multiplicative ℤ →* TorusKnotGroup 1 :=
  zpowersHom (TorusKnotGroup 1) (companionB 1)

/-- At `p = 1`, `TorusKnotGroup 1` is isomorphic to `Multiplicative ℤ` via `b_T ↦ +1`
(X l.961–962). -/
def torusKnotOneEquiv : TorusKnotGroup 1 ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv (companionAbelianization 1) fromCyclicOne
    (by
      ext i
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      fin_cases i
      · change fromCyclicOne (companionAbelianization 1 (companionB 1)) = companionB 1
        rw [companionAbelianization_b]
        simp [fromCyclicOne]
      · change fromCyclicOne (companionAbelianization 1 (companionAxis 1)) = companionAxis 1
        rw [companionAbelianization_axis]
        simpa [fromCyclicOne] using companionB_sq_eq_axis_pow 1)
    (by
      apply MonoidHom.ext
      intro z
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, fromCyclicOne, zpowersHom_apply,
        map_zpow, companionAbelianization_b]
      exact cyclic_generator_zpow z)

@[simp] theorem torusKnotOneEquiv_b :
    torusKnotOneEquiv (companionB 1) = Multiplicative.ofAdd 1 :=
  companionAbelianization_b 1

/-- Under `torusKnotOneEquiv`, `companionMeridian 1` maps to `+1` (matching `CyclicCompanion`). -/
theorem torusKnotOneEquiv_meridian :
    torusKnotOneEquiv (companionMeridian 1) = Multiplicative.ofAdd 1 := by
  simp

/-- Under `torusKnotOneEquiv`, `companionLongitude 1` maps to `1` (matching `CyclicCompanion`). -/
theorem torusKnotOneEquiv_longitude :
    torusKnotOneEquiv (companionLongitude 1) = 1 := by
  simp

end ExoticS4.KnotBar.Satellite
