module

public import ExoticS4.Paper.Characters.ProjectiveTranslationGroup
public import ExoticS4.Paper.Characters.ProjectiveOrbitCount
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic

/-!
# Large split order forces projective generation

This replaces the individual subgroup classification in X l.1546–1551.
The finite action is on the quadratic extension's projective line. A
large-order split meridian rules out the tame case and forces the whole
translation group at a wild point.
-/

@[expose] public section

namespace ExoticS4.Characters.ProjectiveLine

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

variable {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]

/-- The finite projective line used for the incidence count in X l.1546–1551. -/
abbrev QuadraticLine (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p] :=
  ℙ (FiniteField.Extension F p 2) (Fin 2 → FiniteField.Extension F p 2)

variable (H : Subgroup PSL(2, F))

local notation "E" => FiniteField.Extension F p 2
local notation "f" => algebraMap F E

/-- The action obtained by extending scalars to the quadratic extension
(X l.1546–1551). -/
noncomputable instance quadraticLineAction : MulAction H (QuadraticLine F p) :=
  MulAction.compHom _ ((mapProjectiveMatrix f).comp H.subtype)

private theorem smul_rational (g : H) (x : ℙ F (Fin 2 → F)) :
    RingHom.mapProjective f (g • x) = g • RingHom.mapProjective f x :=
  mapProjective_smul f g.val x

private theorem orderOf_geom (g : H) :
    orderOf (mapProjectiveMatrix f g.val) = orderOf g :=
  (orderOf_injective (mapProjectiveMatrix f) (mapProjectiveMatrix_injective f) g.val).trans
    (Subgroup.orderOf_coe g)

open scoped Classical in
private theorem geometric_fixed_count (g : H) (hg : g ≠ 1) :
    Nat.card (MulAction.fixedBy (QuadraticLine F p) g) = if orderOf g = p then 1 else 2 := by
  let : CharP E p := charP_of_injective_algebraMap (algebraMap F E).injective p
  obtain ⟨x, hx⟩ := exists_fixed_point_quadratic (p := p) g.val
  have hne : mapProjectiveMatrix f g.val ≠ 1 := by
    intro he
    rw [← map_one (mapProjectiveMatrix f)] at he
    exact hg (Subtype.ext (mapProjectiveMatrix_injective f he))
  have he := card_fixedBy_eq_if (p := p) hne hx
  rw [orderOf_geom H] at he
  exact he

private theorem rational_fixed_of_pgroup (P : Subgroup H) (hP : IsPGroup p P) :
    ∃ x : ℙ F (Fin 2 → F), ∀ g : P, g.val • x = x := by
  obtain ⟨x, hx⟩ := exists_fixed_point_of_isPGroup (P.map H.subtype) (hP.map H.subtype)
  exact ⟨x, fun g ↦ hx ⟨g.val.val, Subgroup.mem_map_of_mem _ g.property⟩⟩

private theorem rational_fixed_of_orderOf (g : H) (hg : orderOf g = p) :
    ∃ x : ℙ F (Fin 2 → F), g • x = x := by
  have hP : IsPGroup p (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  obtain ⟨x, hx⟩ := rational_fixed_of_pgroup H _ hP
  exact ⟨x, hx ⟨g, Subgroup.mem_zpowers g⟩⟩

private theorem sylow_fixed_point (P : Sylow p H) :
    ∃ x : QuadraticLine F p, ∀ g : P, g.val • x = x := by
  obtain ⟨x, hx⟩ := rational_fixed_of_pgroup H P P.isPGroup
  exact ⟨RingHom.mapProjective f x, fun g ↦
    (smul_rational H g.val x).symm.trans (congrArg _ (hx g))⟩

private theorem unique_fixed_of_orderOf (g : H) (hg : orderOf g = p) :
    ∃! x : QuadraticLine F p, g • x = x := by
  have hne : g ≠ 1 := fun h ↦ (Fact.out : Nat.Prime p).ne_one (by simpa [h] using hg.symm)
  have he := geometric_fixed_count H g hne
  simp only [hg] at he
  obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.mp he
  exact ⟨x.val, x.property, fun y hy ↦ congrArg Subtype.val (hx ⟨y, hy⟩)⟩

private theorem stabilizer_rational (x : ℙ F (Fin 2 → F)) :
    MulAction.stabilizer H (RingHom.mapProjective f x) = MulAction.stabilizer H x := by
  apply Subgroup.ext
  intro g
  change g • RingHom.mapProjective f x = RingHom.mapProjective f x ↔ g • x = x
  rw [← smul_rational H, (RingHom.mapProjective_injective (ι := Fin 2) f).eq_iff]

private theorem card_stabilizer_rational (x : ℙ F (Fin 2 → F)) :
    Nat.card (MulAction.stabilizer H (RingHom.mapProjective f x)) =
      Nat.card (MulAction.stabilizer H x) :=
  congrArg (fun (S : Subgroup H) ↦ Nat.card S) (stabilizer_rational H x)

private theorem geomet_card_orderOf_stabilizer (x : ℙ F (Fin 2 → F)) :
    Nat.card {g : MulAction.stabilizer H (RingHom.mapProjective f x) // orderOf g = p} =
      Nat.card {g : MulAction.stabilizer H x // orderOf g = p} := by
  let e := MulEquiv.subgroupCongr (stabilizer_rational H x)
  exact Nat.card_congr (e.toEquiv.subtypeEquiv fun g ↦ by
    change orderOf g = p ↔ orderOf (e g) = p
    rw [e.orderOf_eq])

private theorem has_order_p (hNoSmall : ∀ x : QuadraticLine F p,
    2 < Nat.card (MulAction.orbit H x))
    (g : H) {y : ℙ F (Fin 2 → F)} (hgy : g • y = y) (h7 : 7 ≤ orderOf g) :
    ∃ w : H, orderOf w = p := by
  by_contra! hn
  have htwo (a : H) (ha : a ≠ 1) : Nat.card (MulAction.fixedBy (QuadraticLine F p) a) = 2 := by
    rw [geometric_fixed_count H a ha, ite_eq_right (hn a)]
  have hdiv : orderOf g ∣ Nat.card (MulAction.stabilizer H y) :=
    (MulAction.stabilizer H y).orderOf_dvd_natCard hgy
  have hstab : 7 ≤ Nat.card (MulAction.stabilizer H (RingHom.mapProjective f y)) := by
    rw [card_stabilizer_rational H y]
    exact h7.trans (Nat.le_of_dvd Nat.card_pos hdiv)
  obtain ⟨x, hx⟩ := exists_small_orbit_of_two_fixed_points htwo (RingHom.mapProjective f y) hstab
  exact (hNoSmall x).not_ge hx

private theorem eq_top_of_translationParameters_eq_top
    (hH : translationParameters H = ⊤)
    (hNoSmall : ∀ x : QuadraticLine F p, 2 < Nat.card (MulAction.orbit H x)) :
    H = ⊤ := by
  classical
  let x := infinity F
  have hmoving : ∃ g : H, g • x ≠ x := by
    by_contra! h
    have hfix : ∀ g : H, g • RingHom.mapProjective f x = RingHom.mapProjective f x :=
      fun g ↦ (smul_rational H g x).symm.trans (congrArg _ (h g))
    have ho : Nat.card (MulAction.orbit H (RingHom.mapProjective f x)) = 1 := by
      apply Nat.card_eq_one_iff_exists.mpr
      refine ⟨⟨_, MulAction.mem_orbit_self _⟩, fun ⟨y, hy⟩ ↦ Subtype.ext ?_⟩
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hy
      exact hfix g
    have hbig := hNoSmall (RingHom.mapProjective f x)
    omega
  obtain ⟨u, hu⟩ := hmoving
  obtain ⟨m, hm⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, F)) u.val
  change projectiveQuotient F m = u.val at hm
  have hmove : m 1 0 ≠ 0 := fun h ↦ hu (show u.val • infinity F = infinity F by
    rw [← hm]
    exact (smul_infinity_eq_iff m).mpr h)
  let H' := H.comap (projectiveQuotient F)
  have hupper (a : F) :
      Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) a ∈ H' := by
    have ha : a ∈ translationParameters H := hH ▸ AddSubgroup.mem_top a
    change translation F (Multiplicative.ofAdd a) ∈ H at ha
    simpa [H', translation, Matrix.SpecialLinearGroup.transvectionHom_apply] using ha
  have hmem : m ∈ H' := by
    change projectiveQuotient F m ∈ H
    rw [hm]
    exact u.property
  have hH' := eq_top_of_upper_transvections_of_moving_line H' hupper hmem hmove
  apply top_unique
  intro g _
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, F)) g
  exact (show a ∈ H' by rw [hH']; trivial)


private theorem eq_top_of_wild_infinity (hp : 5 ≤ p)
    (hNoSmall : ∀ x : QuadraticLine F p, 2 < Nat.card (MulAction.orbit H x))
    (w : H) (hw : orderOf w = p) (hwfix : w • infinity F = infinity F)
    (g : H) (hg : orderOf g ≠ p) {y : ℙ F (Fin 2 → F)} (hgy : g • y = y)
    (hlarge : (Nat.card F).sqrt + 1 < orderOf g) : H = ⊤ := by
  classical
  let x := infinity F
  let x' := RingHom.mapProjective f x
  let y' := RingHom.mapProjective f y
  let S := MulAction.stabilizer H x
  let s := Nat.card (translationParameters H)
  let c := Nat.card (stabilizerMultiplier H).range
  let u : MulAction.stabilizer PSL(2, F) x := ⟨w.val, hwfix⟩
  have hwne : w.val ≠ 1 := fun he ↦ (Fact.out : Nat.Prime p).ne_one
    (by simpa [show w = 1 from Subtype.ext he] using hw.symm)
  have hmu : multiplier F u = 1 := (multiplier_eq_one_iff_orderOf (p := p) u hwne).mpr
    ((Subgroup.orderOf_coe w).trans hw)
  obtain ⟨a, ha⟩ := (multiplier_eq_one_iff u).mp hmu
  have ha₀ : a ≠ 0 := fun h ↦ hwne (ha.trans (by rw [h]; exact map_one (translation F)))
  have haH : a ∈ translationParameters H := by
    change translation F (Multiplicative.ofAdd a) ∈ H
    rw [← ha]
    exact w.property
  let wk : (stabilizerMultiplier H).ker := ⟨⟨w, hwfix⟩, hmu⟩
  have hwk : orderOf wk = p := by
    rw [← Subgroup.orderOf_coe wk]
    exact (Subgroup.orderOf_mk _ _).trans hw
  have hs : 5 ≤ s := by
    rw [show s = Nat.card (translationParameters H) from rfl,
      Nat.card_congr (translationParametersEquivKer H)]
    exact hp.trans (Nat.le_of_dvd Nat.card_pos (hwk ▸ orderOf_dvd_natCard wk))
  have hc : c < s := card_multiplier_lt_card_translationParameters H haH ha₀
  have hws : w • x' = x' := (smul_rational H w x).symm.trans (congrArg _ hwfix)
  have hgs : g • y' = y' := (smul_rational H g y).symm.trans (congrArg _ hgy)
  apply eq_top_of_translationParameters_eq_top H _ hNoSmall
  by_contra! hproper
  have hsmall : c + 1 ≤ (Nat.card F).sqrt :=
    card_multiplier_add_one_le_sqrt H hproper haH ha₀
  have horder : orderOf g ≤ c + 2 := by
    by_cases hy : y' ∈ MulAction.orbit H x'
    · obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.mp hy
      let g' : H := MulAut.conj b⁻¹ g
      have hg' : g' • x' = x' := by
        change (b⁻¹ * g * b⁻¹⁻¹) • x' = x'
        simp only [inv_inv, mul_smul, hb, hgs]
        rw [← hb, inv_smul_smul]
      have hgg : orderOf g' = orderOf g := (MulAut.conj b⁻¹).orderOf_eq g
      have hfix : g' • x = x := by
        change g' ∈ MulAction.stabilizer H x
        rw [← stabilizer_rational H x]
        exact hg'
      let v : S := ⟨g', hfix⟩
      have hvo : orderOf v = orderOf g := (Subgroup.orderOf_mk _ _).trans hgg
      have hvne : v.val.val ≠ 1 := by
        intro he
        have hv : v = 1 := Subtype.ext (Subtype.ext he)
        rw [hv, orderOf_one] at hvo
        omega
      have hle := orderOf_le_card_multiplier (p := p) H v hvne
        (fun he ↦ hg (hvo.symm.trans he))
      rw [hvo] at hle
      omega
    · have hstab : Nat.card (MulAction.stabilizer H x') = s * c :=
        (card_stabilizer_rational H x).trans
          (card_stabilizer_eq_card_translationParameters_mul_card_multiplier H)
      have horderP := card_orderOf_eq_mul_card_stabilizer (unique_fixed_of_orderOf H)
        (sylow_fixed_point H) hw hws
      rw [geomet_card_orderOf_stabilizer H x,
        card_orderOf_stabilizer_eq_card_translationParameters_sub_one (p := p) H] at horderP
      have hle := card_stabilizer_le_multiplier_add_two (geometric_fixed_count H) x' y' hy
        hs hc hstab horderP
      exact (Nat.le_of_dvd Nat.card_pos
        ((MulAction.stabilizer H y').orderOf_dvd_natCard hgs)).trans hle
  omega


/-- A subgroup whose geometric orbits all have at least three points and
which contains a split element of order greater than `√q + 1) is the
whole projective special linear group (X l.1546–1551).

Here the geometric action is on the quadratic extension, so every element
has a fixed point. The split element is given by a rational fixed point
and an order different from the characteristic. -/
theorem eq_top_of_large_split_order (hp : 5 ≤ p) (hq : 41 ≤ Nat.card F)
    (hNoSmall : ∀ x : QuadraticLine F p, 2 < Nat.card (MulAction.orbit H x))
    (g : H) (hg : orderOf g ≠ p) {y : ℙ F (Fin 2 → F)} (hgy : g • y = y)
    (hlarge : (Nat.card F).sqrt + 1 < orderOf g) : H = ⊤ := by
  classical
  have hq₆ : 6 ≤ (Nat.card F).sqrt := Nat.le_sqrt'.mpr (by omega)
  obtain ⟨w, hw⟩ := has_order_p H hNoSmall g hgy (by omega)
  obtain ⟨x, hx⟩ := rational_fixed_of_orderOf H w hw
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq SL(2, F) x (infinity F)
  let u := projectiveQuotient F m
  change u • x = infinity F at hm
  let H' := H.map (MulAut.conj u).toMonoidHom
  let a : H ≃* H' := (MulAut.conj u).subgroupMap H
  let U := mapProjectiveMatrix f u
  have hact (b : H) (z : QuadraticLine F p) : a b • (U • z) = U • (b • z) := by
    change mapProjectiveMatrix f (u * b.val * u⁻¹) • (U • z) =
      U • (mapProjectiveMatrix f b.val • z)
    simp [U, mul_smul]
  have horbit (z : QuadraticLine F p) :
      Nat.card (MulAction.orbit H z) = Nat.card (MulAction.orbit H' (U • z)) := by
    apply Nat.card_congr ((MulAction.toPerm U).subtypeEquiv ?_)
    intro t
    change t ∈ MulAction.orbit H z ↔ U • t ∈ MulAction.orbit H' (U • z)
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨a b, hact b z⟩
    · rintro ⟨b, hb⟩
      refine ⟨a.symm b, smul_left_cancel U ?_⟩
      exact (hact (a.symm b) z).symm.trans (by simpa only [MulEquiv.apply_symm_apply] using hb)
  have hNoSmall' (z : QuadraticLine F p) : 2 < Nat.card (MulAction.orbit H' z) := by
    have h := hNoSmall (U⁻¹ • z)
    rwa [horbit, smul_inv_smul] at h
  have hwfix : a w • infinity F = infinity F := by
    change (u * w.val * u⁻¹) • infinity F = infinity F
    rw [← hm, mul_smul, mul_smul, inv_smul_smul]
    exact congrArg (fun z : ℙ F (Fin 2 → F) ↦ u • z) hx
  have hgfix : a g • (u • y) = u • y := by
    change (u * g.val * u⁻¹) • (u • y) = u • y
    rw [mul_smul, mul_smul, inv_smul_smul]
    exact congrArg (fun z : ℙ F (Fin 2 → F) ↦ u • z) hgy
  have htop := eq_top_of_wild_infinity H' hp hNoSmall' (a w) ((a.orderOf_eq w).trans hw)
    hwfix (a g) (fun h ↦ hg ((a.orderOf_eq g).symm.trans h)) hgfix
    ((a.orderOf_eq g).symm ▸ hlarge)
  apply top_unique
  intro b _
  have hb : MulAut.conj u b ∈ H' := htop ▸ Subgroup.mem_top _
  obtain ⟨d, hd, hdb⟩ := hb
  exact (MulAut.conj u).injective hdb ▸ hd


omit [Finite F] in
/-- The order of the split eigenvalue ratio divides the projective order
(X l.1537–1551). This direction suffices for the large-order test. -/
theorem orderOf_sq_dvd_projective_order {z : Fˣ} (m : SL(2, F)) {v : Fin 2 → F}
    (hv : v ≠ 0) (heig : m.val *ᵥ v = (z : F) • v) :
    orderOf (z ^ 2) ∣ orderOf (projectiveQuotient F m) := by
  let n := orderOf (projectiveQuotient F m)
  have hs : ((m ^ n : SL(2, F)) : PSL(2, F)) = 1 := by
    change projectiveQuotient F (m ^ n) = 1
    rw [map_pow]
    exact pow_orderOf_eq_one _
  rw [QuotientGroup.eq_one_iff] at hs
  have hsq : (m ^ n) ^ 2 = 1 := by
    rcases Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hs with ha | ha
    · simp [ha]
    · apply Subtype.ext
      simp [ha, pow_two]
  have hpow (k : ℕ) : (m ^ k).val *ᵥ v = (z : F) ^ k • v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, ih,
        Matrix.mulVec_smul, heig, smul_smul, pow_succ]
  have he := hpow (n * 2)
  rw [pow_mul, hsq, Matrix.SpecialLinearGroup.coe_one, one_mulVec] at he
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hz : (z : F) ^ (n * 2) = 1 := by
    apply mul_right_cancel₀ hi
    simpa only [Pi.smul_apply, smul_eq_mul, one_mul] using (congrFun he i).symm
  apply orderOf_dvd_of_pow_eq_one
  apply Units.val_eq_one.mp
  change ((z : F) ^ 2) ^ n = 1
  rwa [← pow_mul, mul_comm 2 n]

/-- A specialization with no invariant point or pair on the quadratic
projective line is projectively surjective if a shared split meridian
passes the large-order ratio test (X l.1537–1551). -/
theorem surjective_projective_of_large_meridian {Γ : Type*} [Group Γ]
    (hp : 5 ≤ p) (hq : 41 ≤ Nat.card F) (ρ : Γ →* SL(2, F))
    (hNoSmall : ∀ x : QuadraticLine F p, 2 <
      Nat.card (MulAction.orbit ((projectiveQuotient F).comp ρ).range x))
    (meridian : Γ) (z : Fˣ) {v : Fin 2 → F} (hv : v ≠ 0)
    (heig : (ρ meridian).val *ᵥ v = (z : F) • v)
    (hlarge : (Nat.card F).sqrt + 1 < orderOf (z ^ 2)) :
    Function.Surjective ((projectiveQuotient F).comp ρ) := by
  let π := (projectiveQuotient F).comp ρ
  let g : π.range := ⟨π meridian, ⟨meridian, rfl⟩⟩
  have hd : orderOf (z ^ 2) ∣ orderOf g :=
    (Subgroup.orderOf_coe g) ▸ orderOf_sq_dvd_projective_order (ρ meridian) hv heig
  have ho : (Nat.card F).sqrt + 1 < orderOf g :=
    hlarge.trans_le (Nat.le_of_dvd (orderOf_pos g) hd)
  have hgp : orderOf g ≠ p := by
    intro h
    have hq₁ : orderOf (z ^ 2) ∣ Nat.card F := (h ▸ hd).trans (dvd_card_field (K := F))
    have hq₂ : orderOf (z ^ 2) ∣ Nat.card F - 1 := by
      rw [← Nat.card_units]
      exact orderOf_dvd_natCard (z ^ 2)
    have hone : orderOf (z ^ 2) ∣ 1 :=
      (Nat.dvd_add_iff_right hq₂).mpr (by rwa [Nat.sub_add_cancel Nat.card_pos])
    have hle := Nat.le_of_dvd Nat.one_pos hone
    omega
  have hfix : g • Projectivization.mk F v hv = Projectivization.mk F v hv :=
    (smul_mk_eq_iff (ρ meridian) hv).mpr ⟨z, heig⟩
  exact π.range_eq_top.mp (eq_top_of_large_split_order π.range hp hq hNoSmall g hgp hfix ho)

end ExoticS4.Characters.ProjectiveLine
