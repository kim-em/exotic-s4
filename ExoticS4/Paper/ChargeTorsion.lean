/-
Paper X, Proposition 5.2: the match part of the torsion of the charge group.
-/
module

public import ExoticS4.Paper.Manifold.Monomial

/-!
# Torsion in the charge group: the polygon calculation (X l.2795-2844)

Proposition 5.2 of paper X states that, for one recipient, the torsion subgroup of the charge
group `Γ = B_Σ ⊕ B_YM` is `(ℤ/2)^5`. Its proof has two independent parts.

* The three connected Heegaard pages contribute `(ℤ/2)^3` (X l.2797-2803).
* The match group `B_YM` contributes `(ℤ/2)^2` (X l.2804-2844).

This file formalizes the second, computational part, starting from the explicit polygon data
the proof uses. By X l.2805-2815, because the slot relation map `J` is injective, a torsion class
of `B_YM` is the same as one rational vector `v = (u, w) ∈ ℚ²` per polygon, taken modulo `2ℤ²`,
whose offsets at every slot of the polygon are integers with a common parity at the pieces of
each bar. These parities are `a, b, c, d` on the bars `03, 12, 45, 67` (X l.2817-2818).

The offsets are linear forms in `(u, w)`. They come from the boundary circuits of (2.3): start
at the outgoing match of the first slot and act on the column `(offset, fiber)` by the match
matrices `T(k)` of `matchT`, with the lists of `k` given at X l.2829-2833. On polygon 1 a
further `T(2)` sits at each midpoint interface. `chargeTransport_return` checks that every
polygon returns with `-1`, and `slotForm_eq_transport` checks that the tabulated forms (X
l.2823-2827) are the first rows of these transports.

The main result `matchChargeTorsionEquiv` identifies the resulting quotient
`MatchChargeTorsion` with `ZMod 2 × ZMod 2`. It records exactly the paper's conclusion: four
classes, all with integral representatives, each killed by two.

The slot presentation of X l.2805-2812 is `SlotChargeGroup`: the lattice `slotLattice` of integer
slot offsets with a common parity on each bar, modulo the image of the slot relation map
`J = slotRelation`. `slotRelation_injective` proves that `J` is injective, and
`slotChargeTorsionEquiv` identifies the torsion of `SlotChargeGroup` with `MatchChargeTorsion`,
hence with `ZMod 2 × ZMod 2` (`slotChargeTorsionEquivZMod`).

**Scope.** The identification of the torsion of the slot presentation with the saturation
quotient (X l.2805-2812) is proved here. Not formalized: the definition of `Γ` itself from
`C₀(Y)`, the match lattices and the incidence functionals `o_l` (X l.2692-2718, 2763-2794); the
polygon presentation is taken from the offset table, whose reading from the oriented incidences
of (2.3) is asserted in the paper (PI-058 in `blueprint/paper-issues.md`). The page contribution
`(ℤ/2)^3` is not formalized.
-/

@[expose] public section

namespace ExoticS4.ChargeTorsion

open ExoticS4.KnotBar

/-! ### The polygon transports -/

/-- The lists of match twists `k` along the four polygons (X l.2829). -/
def chargeKList : Fin 4 → List ℤ := ![[2, 1, 2, 1], [1, 1], [1, 1, 1], [0, 0]]

/-- The extra matrix at the midpoint interface after each match: `T(2)` on polygon 1
(X l.2829-2831), the identity elsewhere. -/
def chargeMidpoint : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ := ![1, matchT 2, 1, 1]

/-- The transport across one match of twist `k` on polygon `j`, followed by its midpoint. -/
def chargeStep (j : Fin 4) (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := chargeMidpoint j * matchT k

/-- The transport of the column `(offset, fiber)` along the first `n` matches of polygon `j`,
starting at the outgoing match of its first slot (X l.2828-2829). -/
def chargeTransport (j : Fin 4) (n : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ((chargeKList j).take n).foldl (fun P k ↦ chargeStep j k * P) 1

/-- Each polygon transport returns with `-1`. With the single negative match of (2.3) the
monodromy is trivial, which is why one `(u, w)` per polygon suffices (X l.2813-2815). -/
theorem chargeTransport_return (j : Fin 4) :
    chargeTransport j (chargeKList j).length = -1 := by
  fin_cases j <;> decide

/-! ### The slot table -/

/-- The eleven slots, polygon by polygon in cyclic match order (X l.2823-2827). -/
def slotPolygon : Fin 11 → Fin 4 := ![0, 0, 0, 0, 1, 1, 2, 2, 2, 3, 3]

/-- The position of each slot along its polygon, counted in matches of `chargeKList`. -/
def slotPosition : Fin 11 → ℕ := ![0, 1, 2, 3, 0, 1, 0, 1, 2, 0, 1]

/-- The seam pair of each slot: `03, 06, 57, 05; 13, 23; 14, 17, 46; 24, 25` (X l.2824-2827). -/
def slotSeams : Fin 11 → Fin 8 × Fin 8 :=
  ![(0, 3), (0, 6), (5, 7), (0, 5), (1, 3), (2, 3), (1, 4), (1, 7), (4, 6), (2, 4), (2, 5)]

/-- Each of the eleven slots of `Y` occurs exactly once. -/
theorem slotSeams_injective : Function.Injective slotSeams := by decide

/-- The offset of `v = (u, w)` at each slot, as the coefficient pair of `(u, w)`
(column "match offsets", X l.2824-2827). -/
def slotForm : Fin 11 → ℤ × ℤ :=
  ![(1, 0), (2, 1), (1, 1), (0, 1), (1, 0), (1, 2), (1, 0), (1, 1), (0, 1), (1, 0), (0, 1)]

/-- The bar whose parity is required at each slot: `a, b, c, d` for the bars `03, 12, 45, 67`
(column "parities", X l.2824-2827). -/
def slotBar : Fin 11 → Fin 4 := ![0, 3, 2, 0, 0, 1, 1, 3, 2, 1, 2]

/-- The tabulated offset forms are the first rows of the polygon transports (X l.2828-2832). -/
theorem slotForm_eq_transport (i : Fin 11) :
    slotForm i = (chargeTransport (slotPolygon i) (slotPosition i) 0 0,
      chargeTransport (slotPolygon i) (slotPosition i) 0 1) := by
  fin_cases i <;> decide

/-- The offset at slot `i` of a rational polygon vector `x = (u, w)`. -/
def slotOffset (i : Fin 11) (x : ℚ × ℚ) : ℚ := (slotForm i).1 * x.1 + (slotForm i).2 * x.2

theorem slotOffset_add (i : Fin 11) (x y : ℚ × ℚ) :
    slotOffset i (x + y) = slotOffset i x + slotOffset i y := by
  simp only [slotOffset, Prod.fst_add, Prod.snd_add]; ring

theorem slotOffset_neg (i : Fin 11) (x : ℚ × ℚ) : slotOffset i (-x) = -slotOffset i x := by
  simp only [slotOffset, Prod.fst_neg, Prod.snd_neg]; ring

/-! ### The saturation and its quotient -/

/-- A family of rational polygon vectors is admissible if all its slot offsets are integers whose
parities are constant on each bar (X l.2815-2818). -/
def IsChargeAdmissible (v : Fin 4 → ℚ × ℚ) : Prop :=
  ∃ p : Fin 4 → ℤ, ∀ i : Fin 11, ∃ n : ℤ, slotOffset i (v (slotPolygon i)) = n ∧
    n ≡ p (slotBar i) [ZMOD 2]

/-- The saturation of the slot relations: admissible rational polygon vectors (X l.2805-2812). -/
def chargeSaturation : AddSubgroup (Fin 4 → ℚ × ℚ) where
  carrier := {v | IsChargeAdmissible v}
  zero_mem' := ⟨0, fun i ↦ ⟨0, by simp [slotOffset], rfl⟩⟩
  add_mem' := by
    rintro v v' ⟨p, hp⟩ ⟨p', hp'⟩
    refine ⟨p + p', fun i ↦ ?_⟩
    obtain ⟨n, hn, hnp⟩ := hp i
    obtain ⟨n', hn', hnp'⟩ := hp' i
    exact ⟨n + n', by simp [slotOffset_add, hn, hn'], Int.ModEq.add hnp hnp'⟩
  neg_mem' := by
    rintro v ⟨p, hp⟩
    refine ⟨-p, fun i ↦ ?_⟩
    obtain ⟨n, hn, hnp⟩ := hp i
    exact ⟨-n, by simp [slotOffset_neg, hn], Int.ModEq.neg hnp⟩

/-- Twice an integral family of polygon vectors. -/
def evenEmbed : (Fin 4 → ℤ × ℤ) →+ (Fin 4 → ℚ × ℚ) where
  toFun m j := (2 * ((m j).1 : ℚ), 2 * ((m j).2 : ℚ))
  map_zero' := by ext <;> simp
  map_add' m m' := by ext j <;> simp <;> ring

/-- The lattice `⊕ 2ℤ²` of actual slot relations, one per polygon. -/
def evenCharges : AddSubgroup (Fin 4 → ℚ × ℚ) := evenEmbed.range

/-- The torsion of `B_YM` in the polygon presentation of X l.2810-2815: admissible rational
polygon vectors modulo `2ℤ²` on each polygon. -/
abbrev MatchChargeTorsion : Type :=
  chargeSaturation ⧸ evenCharges.addSubgroupOf chargeSaturation

/-! ### The classification -/

/-- The standard representative with parity `a` of the bars `03, 12, 67` and free fiber
coordinate `w` on polygon 1 (X l.2835-2843). -/
def chargeRepInt (a w : ℤ) : Fin 4 → ℤ × ℤ := ![(a, a), (a, w), (a, 0), (a, 0)]

/-- The standard representative as a rational family. -/
def chargeRep (a w : ℤ) : Fin 4 → ℚ × ℚ :=
  fun j ↦ (((chargeRepInt a w j).1 : ℚ), ((chargeRepInt a w j).2 : ℚ))

theorem chargeRep_mem (a w : ℤ) : chargeRep a w ∈ chargeSaturation := by
  refine ⟨![a, a, 0, a], fun i ↦ ⟨(slotForm i).1 * (chargeRepInt a w (slotPolygon i)).1 +
    (slotForm i).2 * (chargeRepInt a w (slotPolygon i)).2, by simp [slotOffset, chargeRep], ?_⟩⟩
  simp only [Int.ModEq]
  fin_cases i <;> simp [slotForm, chargeRepInt, slotPolygon, slotBar]
  omega

theorem chargeRep_even (a w : ℤ) :
    chargeRep (2 * a) (2 * w) = evenEmbed ![(a, a), (a, w), (a, 0), (a, 0)] := by
  funext j; fin_cases j <;> simp [chargeRep, chargeRepInt, evenEmbed]

/-- Every admissible family is a standard representative plus an actual relation
(X l.2835-2843: polygon 0 forces `u, w` integral, `d = a`, `c = 0`; polygon 2 forces `b = a`;
on polygon 1 the fiber coordinate `w` is integral with free parity). -/
theorem exists_chargeRep {v : Fin 4 → ℚ × ℚ} (hv : v ∈ chargeSaturation) :
    ∃ a w : ℤ, ∃ m : Fin 4 → ℤ × ℤ, v = chargeRep a w + evenEmbed m := by
  obtain ⟨p, hp⟩ := hv
  obtain ⟨n0, h0, q0⟩ := hp 0
  obtain ⟨n1, h1, q1⟩ := hp 1
  obtain ⟨n2, h2, q2⟩ := hp 2
  obtain ⟨n3, h3, q3⟩ := hp 3
  obtain ⟨n4, h4, q4⟩ := hp 4
  obtain ⟨n5, h5, q5⟩ := hp 5
  obtain ⟨n6, h6, q6⟩ := hp 6
  obtain ⟨n7, h7, q7⟩ := hp 7
  obtain ⟨n8, h8, q8⟩ := hp 8
  obtain ⟨n9, h9, q9⟩ := hp 9
  obtain ⟨n10, h10, q10⟩ := hp 10
  simp only [slotOffset, slotForm, Fin.isValue, Matrix.cons_val_zero, Int.cast_one, slotPolygon,
    one_mul, Int.cast_zero, zero_mul, add_zero, Matrix.cons_val_one, Int.cast_ofNat,
    Matrix.cons_val, zero_add] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  simp only [slotBar, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
  simp only [Int.ModEq] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
  have e1 : n1 = 2 * n0 + n3 := by
    have : (n1 : ℚ) = 2 * n0 + n3 := by linarith
    exact_mod_cast this
  have e2 : n2 = n0 + n3 := by
    have : (n2 : ℚ) = n0 + n3 := by linarith
    exact_mod_cast this
  have e7 : n7 = n6 + n8 := by
    have : (n7 : ℚ) = n6 + n8 := by linarith
    exact_mod_cast this
  obtain ⟨w, hw⟩ : ∃ w : ℤ, n5 = n4 + 2 * w := ⟨(n5 - n4) / 2, by omega⟩
  obtain ⟨k0, hk0⟩ : ∃ k : ℤ, n3 = n0 + 2 * k := ⟨(n3 - n0) / 2, by omega⟩
  obtain ⟨k1, hk1⟩ : ∃ k : ℤ, n4 = n0 + 2 * k := ⟨(n4 - n0) / 2, by omega⟩
  obtain ⟨k2, hk2⟩ : ∃ k : ℤ, n6 = n0 + 2 * k := ⟨(n6 - n0) / 2, by omega⟩
  obtain ⟨k3, hk3⟩ : ∃ k : ℤ, n8 = 2 * k := ⟨n8 / 2, by omega⟩
  obtain ⟨k4, hk4⟩ : ∃ k : ℤ, n9 = n0 + 2 * k := ⟨(n9 - n0) / 2, by omega⟩
  obtain ⟨k5, hk5⟩ : ∃ k : ℤ, n10 = 2 * k := ⟨n10 / 2, by omega⟩
  have c : (n5 : ℚ) = n4 + 2 * w ∧ (n3 : ℚ) = n0 + 2 * k0 ∧ (n4 : ℚ) = n0 + 2 * k1 ∧
      (n6 : ℚ) = n0 + 2 * k2 ∧ (n8 : ℚ) = 2 * k3 ∧ (n9 : ℚ) = n0 + 2 * k4 ∧
      (n10 : ℚ) = 2 * k5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast [hw, hk0, hk1, hk2, hk3, hk4, hk5] <;> ring
  obtain ⟨c5, c3, c4, c6, c8, c9, c10⟩ := c
  refine ⟨n0, w, ![(0, k0), (k1, 0), (k2, k3), (k4, k5)], ?_⟩
  funext j
  fin_cases j <;> ext <;> simp [chargeRep, chargeRepInt, evenEmbed] <;> linarith

/-- The two coordinates used to read a class: `u` on polygon 0 and `w` on polygon 1. -/
theorem exists_int_of_mem {v : Fin 4 → ℚ × ℚ} (hv : v ∈ chargeSaturation) :
    ∃ x y : ℤ, (v 0).1 = x ∧ (v 1).2 = y := by
  obtain ⟨a, w, m, rfl⟩ := exists_chargeRep hv
  exact ⟨a + 2 * (m 0).1, w + 2 * (m 1).2, by simp [chargeRep, chargeRepInt, evenEmbed],
    by simp [chargeRep, chargeRepInt, evenEmbed]⟩

/-- The class of an admissible family: the parity `a` and the parity of `w` on polygon 1. -/
def chargeClass : chargeSaturation →+ ZMod 2 × ZMod 2 where
  toFun v := ((⌊(v.val 0).1⌋ : ZMod 2), (⌊(v.val 1).2⌋ : ZMod 2))
  map_zero' := by simp
  map_add' v v' := by
    obtain ⟨x, y, hx, hy⟩ := exists_int_of_mem v.property
    obtain ⟨x', y', hx', hy'⟩ := exists_int_of_mem v'.property
    simp only [AddSubgroup.coe_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, hx, hy, hx', hy',
      ← Int.cast_add, Int.floor_intCast, Prod.mk_add_mk]

theorem chargeClass_chargeRep (a w : ℤ) :
    chargeClass ⟨chargeRep a w, chargeRep_mem a w⟩ = ((a : ZMod 2), (w : ZMod 2)) := by
  simp [chargeClass, chargeRep, chargeRepInt]

theorem chargeClass_surjective : Function.Surjective chargeClass := by
  rintro ⟨x, y⟩
  refine ⟨⟨chargeRep x.val y.val, chargeRep_mem _ _⟩, ?_⟩
  rw [chargeClass_chargeRep]
  simp

theorem ker_chargeClass : chargeClass.ker = evenCharges.addSubgroupOf chargeSaturation := by
  ext ⟨v, hv⟩
  simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, evenCharges,
    AddMonoidHom.mem_range]
  constructor
  · intro h
    obtain ⟨a, w, m, rfl⟩ := exists_chargeRep hv
    have hc : chargeClass ⟨chargeRep a w + evenEmbed m, hv⟩ =
        chargeClass ⟨chargeRep a w, chargeRep_mem a w⟩ +
          chargeClass ⟨evenEmbed m, by
            simpa using chargeSaturation.sub_mem hv (chargeRep_mem a w)⟩ := by
      rw [← map_add]; rfl
    have he : chargeClass ⟨evenEmbed m, by
        simpa using chargeSaturation.sub_mem hv (chargeRep_mem a w)⟩ = 0 := by
      simp only [chargeClass, AddMonoidHom.coe_mk, ZeroHom.coe_mk, evenEmbed]
      have h1 : ((2 : ℚ) * ((m 0).1 : ℚ)) = ((2 * (m 0).1 : ℤ) : ℚ) := by push_cast; ring
      have h2 : ((2 : ℚ) * ((m 1).2 : ℚ)) = ((2 * (m 1).2 : ℤ) : ℚ) := by push_cast; ring
      rw [h1, h2, Int.floor_intCast, Int.floor_intCast]
      ext <;> simp [show (2 : ZMod 2) = 0 from rfl]
    rw [hc, he, add_zero, chargeClass_chargeRep] at h
    simp only [Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    obtain ⟨⟨a', rfl⟩, ⟨w', rfl⟩⟩ := h
    refine ⟨![(a', a'), (a', w'), (a', 0), (a', 0)] + m, ?_⟩
    rw [map_add, ← chargeRep_even]
    push_cast
    rfl
  · rintro ⟨m, rfl⟩
    simp only [chargeClass, AddMonoidHom.coe_mk, ZeroHom.coe_mk, evenEmbed]
    have h1 : ((2 : ℚ) * ((m 0).1 : ℚ)) = ((2 * (m 0).1 : ℤ) : ℚ) := by push_cast; ring
    have h2 : ((2 : ℚ) * ((m 1).2 : ℚ)) = ((2 * (m 1).2 : ℤ) : ℚ) := by push_cast; ring
    rw [h1, h2, Int.floor_intCast, Int.floor_intCast]
    ext <;> simp [show (2 : ZMod 2) = 0 from rfl]

/-- **Proposition 5.2, match part** (X l.2804-2844): the torsion of `B_YM`, in the polygon
presentation, is `(ℤ/2)^2`. -/
noncomputable def matchChargeTorsionEquiv : MatchChargeTorsion ≃+ ZMod 2 × ZMod 2 :=
  (QuotientAddGroup.quotientAddEquivOfEq ker_chargeClass.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective chargeClass chargeClass_surjective)

/-- Exactly four classes occur (X l.2842-2843). -/
theorem card_matchChargeTorsion : Nat.card MatchChargeTorsion = 4 := by
  rw [Nat.card_congr matchChargeTorsionEquiv.toEquiv]
  simp

/-- Each class is killed by two (X l.2843). -/
theorem two_nsmul_matchChargeTorsion (x : MatchChargeTorsion) : 2 • x = 0 := by
  apply matchChargeTorsionEquiv.injective
  rw [map_nsmul, map_zero]
  ext <;> simp [show (2 : ZMod 2) = 0 from rfl]

/-! ### The slot presentation -/

/-- The slot lattice: integer offsets, one per slot, with a common parity at the pieces of each
bar (X l.2815-2818). -/
def slotLattice : AddSubgroup (Fin 11 → ℤ) where
  carrier := {n | ∃ p : Fin 4 → ℤ, ∀ i, n i ≡ p (slotBar i) [ZMOD 2]}
  zero_mem' := ⟨0, fun _ ↦ rfl⟩
  add_mem' := by
    rintro n n' ⟨p, hp⟩ ⟨p', hp'⟩
    exact ⟨p + p', fun i ↦ (hp i).add (hp' i)⟩
  neg_mem' := by
    rintro n ⟨p, hp⟩
    exact ⟨-p, fun i ↦ (hp i).neg⟩

/-- The slot relation map `J` (X l.2805-2810): the slot offsets of the actual relation `2m` on
each polygon, i.e. the offsets of `evenEmbed m`. -/
def slotRelation : (Fin 4 → ℤ × ℤ) →+ (Fin 11 → ℤ) where
  toFun m i := 2 * ((slotForm i).1 * (m (slotPolygon i)).1 +
    (slotForm i).2 * (m (slotPolygon i)).2)
  map_zero' := by ext; simp
  map_add' m m' := by ext i; simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring

theorem slotRelation_mem (m : Fin 4 → ℤ × ℤ) : slotRelation m ∈ slotLattice :=
  ⟨0, fun _ ↦ Int.modEq_zero_iff_dvd.2 (dvd_mul_right 2 _)⟩

theorem slotOffset_evenEmbed (m : Fin 4 → ℤ × ℤ) (i : Fin 11) :
    slotOffset i (evenEmbed m (slotPolygon i)) = (slotRelation m i : ℚ) := by
  simp only [slotOffset, evenEmbed, slotRelation, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  push_cast; ring

theorem slotOffset_smul (i : Fin 11) (c : ℚ) (x : ℚ × ℚ) :
    slotOffset i (c • x) = c * slotOffset i x := by
  simp only [slotOffset, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- A family of rational polygon vectors is determined by its slot offsets: on every polygon some
two slots have the independent forms `u` and `w`, or `u` and `u + 2w` (X l.2805-2812). -/
theorem eq_of_slotOffset_eq {x y : Fin 4 → ℚ × ℚ}
    (h : ∀ i, slotOffset i (x (slotPolygon i)) = slotOffset i (y (slotPolygon i))) : x = y := by
  have e0 := h 0
  have e3 := h 3
  have e4 := h 4
  have e5 := h 5
  have e6 := h 6
  have e8 := h 8
  have e9 := h 9
  have e10 := h 10
  simp only [slotOffset, slotForm, slotPolygon, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val, Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul, zero_mul, add_zero,
    zero_add] at e0 e3 e4 e5 e6 e8 e9 e10
  funext j
  fin_cases j <;> ext <;> simp <;> linarith

/-- The slot relation map `J` is injective (X l.2805-2806). -/
theorem slotRelation_injective : Function.Injective slotRelation := by
  intro m m' h
  have he : evenEmbed m = evenEmbed m' :=
    eq_of_slotOffset_eq fun i ↦ by rw [slotOffset_evenEmbed, slotOffset_evenEmbed, h]
  funext j
  have h1 := congrArg Prod.fst (congrFun he j)
  have h2 := congrArg Prod.snd (congrFun he j)
  simp only [evenEmbed, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1 h2
  ext
  · exact_mod_cast (mul_right_inj' two_ne_zero).1 h1
  · exact_mod_cast (mul_right_inj' two_ne_zero).1 h2

/-- The slot presentation of the match charges: the slot lattice modulo the image of `J`
(X l.2805-2812). -/
abbrev SlotChargeGroup : Type :=
  slotLattice ⧸ slotRelation.range.addSubgroupOf slotLattice

/-! ### Torsion of the slot presentation -/

/-- The slot offsets of an admissible family, which are integers. -/
noncomputable def chargeOffsets (v : chargeSaturation) (i : Fin 11) : ℤ :=
  ⌊slotOffset i (v.val (slotPolygon i))⌋

theorem chargeOffsets_cast (v : chargeSaturation) (i : Fin 11) :
    (chargeOffsets v i : ℚ) = slotOffset i (v.val (slotPolygon i)) := by
  obtain ⟨p, hp⟩ := v.property
  obtain ⟨n, hn, -⟩ := hp i
  rw [chargeOffsets, hn, Int.floor_intCast]

theorem chargeOffsets_mem (v : chargeSaturation) : chargeOffsets v ∈ slotLattice := by
  obtain ⟨p, hp⟩ := v.property
  refine ⟨p, fun i ↦ ?_⟩
  obtain ⟨n, hn, hnp⟩ := hp i
  have : chargeOffsets v i = n := by exact_mod_cast (chargeOffsets_cast v i).trans hn
  rwa [this]

/-- The slot offsets as a homomorphism into the slot lattice. -/
noncomputable def chargeOffsetHom : chargeSaturation →+ slotLattice where
  toFun v := ⟨chargeOffsets v, chargeOffsets_mem v⟩
  map_zero' := by
    ext i
    simp [chargeOffsets, slotOffset]
  map_add' v v' := by
    ext i
    apply Int.cast_injective (α := ℚ)
    simp only [AddSubgroup.coe_add, Pi.add_apply, Int.cast_add, chargeOffsets_cast,
      slotOffset_add]

/-- The class in the slot presentation of an admissible family. -/
noncomputable def slotChargeMap : chargeSaturation →+ SlotChargeGroup :=
  (QuotientAddGroup.mk' _).comp chargeOffsetHom

theorem slotChargeMap_eq_zero_iff (v : chargeSaturation) :
    slotChargeMap v = 0 ↔ ∃ m, slotRelation m = chargeOffsets v := by
  simp only [slotChargeMap, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
  rfl

/-- Its kernel is the lattice of actual relations (injectivity of the offsets). -/
theorem ker_slotChargeMap :
    slotChargeMap.ker = evenCharges.addSubgroupOf chargeSaturation := by
  ext v
  rw [AddMonoidHom.mem_ker, slotChargeMap_eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, eq_of_slotOffset_eq fun i ↦ ?_⟩
    rw [slotOffset_evenEmbed, hm, chargeOffsets_cast]
  · rintro ⟨m, hm⟩
    refine ⟨m, funext fun i ↦ Int.cast_injective (α := ℚ) ?_⟩
    rw [chargeOffsets_cast, ← slotOffset_evenEmbed, hm]

theorem two_nsmul_mem_evenCharges (v : chargeSaturation) :
    ((2 • v : chargeSaturation) : Fin 4 → ℚ × ℚ) ∈ evenCharges := by
  obtain ⟨a, w, m, hv⟩ := exists_chargeRep v.property
  refine ⟨chargeRepInt a w + m + m, ?_⟩
  rw [AddSubgroup.coe_nsmul, hv]
  funext j
  ext <;> simp [evenEmbed, chargeRep] <;> ring

/-- Its image is exactly the torsion of the slot presentation: a torsion class `[x]` with
`k • x = J m` comes from the admissible family `2m / k` (X l.2805-2812). -/
theorem range_slotChargeMap : slotChargeMap.range = AddCommGroup.torsion SlotChargeGroup := by
  ext x
  rw [AddMonoidHom.mem_range, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨2, two_pos, ?_⟩
    rw [← map_nsmul, ← AddMonoidHom.mem_ker, ker_slotChargeMap, AddSubgroup.mem_addSubgroupOf]
    exact two_nsmul_mem_evenCharges v
  · rintro ⟨k, hk, hkx⟩
    induction x using QuotientAddGroup.induction_on with | H y => ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at hkx
    obtain ⟨m, hm⟩ := hkx
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    have hoff (i : Fin 11) :
        slotOffset i (((k : ℚ)⁻¹ • evenEmbed m) (slotPolygon i)) = (y.val i : ℚ) := by
      rw [Pi.smul_apply, slotOffset_smul, slotOffset_evenEmbed, hm]
      simp only [AddSubgroup.coe_nsmul, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul,
        Int.cast_natCast]
      field_simp
    obtain ⟨p, hp⟩ := y.property
    have hv : (k : ℚ)⁻¹ • evenEmbed m ∈ chargeSaturation := ⟨p, fun i ↦ ⟨y.val i, hoff i, hp i⟩⟩
    refine ⟨⟨_, hv⟩, ?_⟩
    simp only [slotChargeMap, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]
    congr 1
    ext i
    apply Int.cast_injective (α := ℚ)
    exact (chargeOffsets_cast _ i).trans (hoff i)

/-- **Torsion of the slot presentation** (X l.2805-2815): the torsion of the slot lattice modulo
the image of `J` is the polygon quotient `MatchChargeTorsion`. -/
noncomputable def slotChargeTorsionEquiv :
    AddCommGroup.torsion SlotChargeGroup ≃+ MatchChargeTorsion :=
  ((QuotientAddGroup.quotientAddEquivOfEq ker_slotChargeMap.symm).trans
    ((QuotientAddGroup.quotientKerEquivRange slotChargeMap).trans
      (AddEquiv.addSubgroupCongr range_slotChargeMap))).symm

/-- **Proposition 5.2, match part, slot presentation** (X l.2804-2844): the torsion of the slot
presentation of the match charges is `(ℤ/2)^2`. -/
noncomputable def slotChargeTorsionEquivZMod :
    AddCommGroup.torsion SlotChargeGroup ≃+ ZMod 2 × ZMod 2 :=
  slotChargeTorsionEquiv.trans matchChargeTorsionEquiv

theorem card_torsion_slotChargeGroup : Nat.card (AddCommGroup.torsion SlotChargeGroup) = 4 := by
  rw [Nat.card_congr slotChargeTorsionEquiv.toEquiv, card_matchChargeTorsion]

end ExoticS4.ChargeTorsion
