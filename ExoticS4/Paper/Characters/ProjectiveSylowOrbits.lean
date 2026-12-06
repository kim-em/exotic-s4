module

public import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.Tactic

/-!
# The orbit of points fixed by an element of order `p`

Sylow conjugacy makes these points a single orbit when each element of
order `p` has a unique fixed point and each Sylow subgroup has a fixed
point. These are the wild points in the argument for X l.1546–1551.
-/

@[expose] public section

namespace ExoticS4.Characters.ProjectiveLine

variable {G X : Type*} [Group G] [MulAction G X] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- In the setting of X l.1546–1551, a Sylow subgroup containing any
order-`p` element fixes that element's unique fixed point. -/
theorem exists_sylow_le_stabilizer_of_orderOf {g : G} {x : X}
    (hg : orderOf g = p) (_hx : g • x = x)
    (hunique : ∀ y : X, g • y = y → y = x)
    (hfix : ∀ P : Sylow p G, ∃ y : X, ∀ u : P, (u.val : G) • y = y) :
    ∃ P : Sylow p G, g ∈ P ∧ (P : Subgroup G) ≤ MulAction.stabilizer G x := by
  have hcyc : IsPGroup p (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  obtain ⟨P, hP⟩ := hcyc.exists_le_sylow
  have hgP : g ∈ P := hP (Subgroup.mem_zpowers g)
  obtain ⟨y, hy⟩ := hfix P
  have hyx := hunique y (hy ⟨g, hgP⟩)
  exact ⟨P, hgP, fun u hu ↦ hyx ▸ hy ⟨u, hu⟩⟩

/-- The points fixed by an element of order `p` form a single orbit
whenever each such element has a unique fixed point and every Sylow
`p`-subgroup fixes a point (X l.1546–1551). -/
theorem mem_orbit_of_fixed_by_orderOf [Finite G]
    (hunique : ∀ (g : G), orderOf g = p → ∀ x y : X, g • x = x → g • y = y → x = y)
    (hfix : ∀ P : Sylow p G, ∃ y : X, ∀ u : P, (u.val : G) • y = y)
    {g h : G} {x y : X} (hg : orderOf g = p) (hh : orderOf h = p)
    (hx : g • x = x) (hy : h • y = y) : y ∈ MulAction.orbit G x := by
  obtain ⟨P, hgP, _⟩ := exists_sylow_le_stabilizer_of_orderOf hg hx
    (fun z hz ↦ hunique g hg z x hz hx) hfix
  obtain ⟨Q, _, hQy⟩ := exists_sylow_le_stabilizer_of_orderOf hh hy
    (fun z hz ↦ hunique h hh z y hz hy) hfix
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq G P Q
  have hm : MulAut.conj u g ∈ (Q : Subgroup G) := by
    rw [← hu, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
    exact Subgroup.mem_map_of_mem _ hgP
  have ho : orderOf (MulAut.conj u g) = p := ((MulAut.conj u).orderOf_eq g).trans hg
  have hux : MulAut.conj u g • (u • x) = u • x := by
    simp [MulAut.conj_apply, mul_smul, hx]
  exact MulAction.mem_orbit_iff.mpr ⟨u, hunique _ ho _ _ hux (hQy hm)⟩


/-- Count elements of order `p` using their unique fixed points and the
single orbit of these points (X l.1546–1551). -/
theorem card_orderOf_eq_mul_card_stabilizer [Finite G] [Finite X]
    (hunique : ∀ (g : G), orderOf g = p → ∃! x : X, g • x = x)
    (hfix : ∀ P : Sylow p G, ∃ y : X, ∀ u : P, (u.val : G) • y = y)
    {g : G} {x : X} (hg : orderOf g = p) (hx : g • x = x) :
    Nat.card {g : G // orderOf g = p} =
      Nat.card (MulAction.orbit G x) *
        Nat.card {u : MulAction.stabilizer G x // orderOf u = p} := by
  classical
  let A := MulAction.orbit G x
  let P (y : A) := {u : MulAction.stabilizer G y.val // orderOf u = p}
  let e : (Σ y : A, P y) ≃ {g : G // orderOf g = p} :=
    Equiv.ofBijective
      (fun ⟨_, a⟩ ↦ ⟨a.val.val, (Subgroup.orderOf_coe _).trans a.property⟩)
      ⟨by
        rintro ⟨y, a⟩ ⟨z, b⟩ h
        have he : a.val.val = b.val.val := congrArg Subtype.val h
        have ho := (Subgroup.orderOf_coe a.val).trans a.property
        obtain ⟨w, _, hw⟩ := hunique a.val.val ho
        have hy := hw y.val a.val.property
        have hz := hw z.val (he.symm ▸ b.val.property)
        obtain rfl : y = z := Subtype.ext (hy.trans hz.symm)
        congr 1
        exact Subtype.ext (Subtype.ext he),
      by
        intro u
        obtain ⟨y, hy, _⟩ := hunique u.val u.property
        have hy' := mem_orbit_of_fixed_by_orderOf
          (fun a ha s t hs ht ↦ by
            obtain ⟨w, _, hw⟩ := hunique a ha
            exact (hw s hs).trans (hw t ht).symm) hfix hg u.property hx hy
        exact ⟨⟨⟨y, hy'⟩, ⟨⟨u.val, hy⟩, (Subgroup.orderOf_mk _ _).trans u.property⟩⟩, rfl⟩⟩
  have hcard (y : A) : Nat.card (P y) = Nat.card
      {u : MulAction.stabilizer G x // orderOf u = p} := by
    obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp y.property
    let k := MulAction.stabilizerEquivStabilizer ha.symm
    exact (Nat.card_congr (k.toEquiv.subtypeEquiv fun u ↦ by
      change orderOf u = p ↔ orderOf (k u) = p
      rw [k.orderOf_eq])).symm
  let : Fintype A := Fintype.ofFinite _
  let (y : A) : Fintype (P y) := Fintype.ofFinite _
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card (α := Σ y : A, P y), Fintype.card_sigma]
  simp only [← Nat.card_eq_fintype_card, hcard, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rfl

end ExoticS4.Characters.ProjectiveLine
