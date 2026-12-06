/-
The marked link group of `L = D(0) ∪ J` and its twist and meridional fillings (X Section 3.1).
-/
module

public import ExoticS4.Paper.Manifold.SatelliteCompanion
public import ExoticS4.Paper.Characters.DoubleTwist

/-!
# The crossing-circle link group

Paper X Section 3.1 (lines 926–963, Figure 4) and Section 3.2 (lines 1028–1039) construct the
two-component link `L = D(0) ∪ J` from a four-plat with top caps `12, 34` (strand meridians
`u, u⁻¹, v, v⁻¹`), `+2` full twists on strands `23` (conjugating the middle pair by
`c = (u⁻¹ v)²`), the crossing circle `J` around strands `12` with meridian `m_J`, and bottom
caps `14, 23`.

Tracing the four strand meridians through the `+2` full twists and the crossing circle `J` gives
the three-generator, two-relator presentation `LinkGroup` on `u` (`0`), `v` (`1`), `m_J` (`2`):
* bottom cap `14`: `m_J u m_J⁻¹ = v`;
* bottom cap `23`: `m_J (c u⁻¹ c⁻¹) m_J⁻¹ = c v⁻¹ c⁻¹`.

From this presentation we construct and prove without `sorry`:
* the crossing-circle preferred longitude `l_J = u c u⁻¹ c⁻¹ = DoubleTwist.w u v` (X l.1036),
  and `Commute m_J l_J`;
* the first-component meridian `m_D = u` and zero-framed preferred longitude
  `l_D = c⁻¹ m_J⁻¹ c m_J`, and `Commute l_D m_D`;
* the two normal-generation certificates required by `Satellite.normallyGenerated`:
  `Subgroup.normalClosure {m_D, m_J} = ⊤` and `l_J ∈ Subgroup.normalClosure {m_D}`
  (deleting `D(0)` leaves the unknotted crossing circle `J`);
* the meridional filling isomorphism `MeridianFilling m_J ≃* Multiplicative ℤ` (`D(0)` is
  unknotted at the group level, with `m_D ↦ +1` and `l_D ↦ 1`);
* the parity sign character `paritySign : LinkGroup →* ℤˣ` of X l.1010–1014 (`m_D ↦ 1`,
  `m_J ↦ -1`, `l_J ↦ 1`, `l_D ↦ 1`);
* the twist-filling isomorphism `(LinkGroup ⧸ normalClosure {m_J (l_J^n)⁻¹}) ≃* DoubleTwistGroup n`
  for every `n : ℤ`, identifying the `1/n` Dehn filling on `J` with `⟨u, v | w^n u w^{-n} = v⟩`
  (X l.950, 1038).
-/

@[expose] public section

set_option autoImplicit false

namespace ExoticS4.KnotBar.Satellite

/-- The conjugating word `(u⁻¹ v)²` of the `+2` full twists on strands `23` (X l.1034–1036). -/
def linkTwistWord : FreeGroup (Fin 3) :=
  ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1) ^ 2

/-- The crossing-circle longitude word `[u, (u⁻¹ v)²]` in the free group (X l.1036). -/
def linkCrossingWord : FreeGroup (Fin 3) :=
  FreeGroup.of 0 * linkTwistWord * (FreeGroup.of 0)⁻¹ * linkTwistWord⁻¹

/-- First bottom-cap relator `m_J u m_J⁻¹ = v` (cap `14`, X l.1037–1038). -/
def linkRelatorOne : FreeGroup (Fin 3) :=
  FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹

/-- Second bottom-cap relator `m_J (c u⁻¹ c⁻¹) m_J⁻¹ = c v⁻¹ c⁻¹` (cap `23`, X l.1038–1039). -/
def linkRelatorTwo : FreeGroup (Fin 3) :=
  FreeGroup.of 2 * (linkTwistWord * (FreeGroup.of 0)⁻¹ * linkTwistWord⁻¹) *
    (FreeGroup.of 2)⁻¹ * (linkTwistWord * FreeGroup.of 1 * linkTwistWord⁻¹)

/-- The two relators of the crossing-circle link presentation. -/
def linkRelators : Set (FreeGroup (Fin 3)) :=
  {linkRelatorOne, linkRelatorTwo}

/-- The fundamental group presentation of the two-component link `L = D(0) ∪ J`
(X l.926–955, Figure 4). -/
abbrev LinkGroup := PresentedGroup linkRelators

namespace LinkGroup

/-- First top-cap meridian `u` (and meridian `m_D` of the first component `D(0)`). -/
def u : LinkGroup := PresentedGroup.of 0

/-- Second top-cap meridian `v` of `D(0)`. -/
def v : LinkGroup := PresentedGroup.of 1

/-- Meridian `m_D = u` of the first link component `D(0)` (X l.960–961). -/
abbrev mD : LinkGroup := u

/-- Meridian `m_J` of the crossing circle `J` (X l.930, 958). -/
def mJ : LinkGroup := PresentedGroup.of 2

/-- The middle-twist conjugator `c = (u⁻¹ v)²` in `LinkGroup`. -/
def c : LinkGroup := (u⁻¹ * v) ^ 2

/-- Preferred longitude `l_J = u c u⁻¹ c⁻¹` of the crossing circle `J` (X l.953–958, 1036). -/
def lJ : LinkGroup := u * c * u⁻¹ * c⁻¹

/-- Preferred zero-framed longitude `l_D = c⁻¹ m_J⁻¹ c m_J` of `D(0)` in `E(L)`
(X l.954–955, 1013). -/
def lD : LinkGroup := c⁻¹ * mJ⁻¹ * c * mJ

/-- `l_J` equals the word `DoubleTwist.w u v = (v u⁻¹)² (v⁻¹ u)²` of X l.1036. -/
theorem lJ_eq_doubleTwist_w : lJ = ExoticS4.Characters.DoubleTwist.w u v := by
  simp only [lJ, c, ExoticS4.Characters.DoubleTwist.w, pow_two]
  group

/-- First bottom-cap relation `m_J u m_J⁻¹ = v` in `LinkGroup`. -/
theorem conj_mJ_u : mJ * u * mJ⁻¹ = v := by
  have h : PresentedGroup.mk linkRelators linkRelatorOne = 1 :=
    PresentedGroup.one_of_mem (by simp [linkRelators])
  simpa only [linkRelatorOne, u, v, mJ, PresentedGroup.of, map_mul, map_inv, mul_inv_eq_one] using h

/-- Second bottom-cap relation `m_J (c u⁻¹ c⁻¹) m_J⁻¹ = c v⁻¹ c⁻¹` in `LinkGroup`. -/
theorem conj_mJ_second : mJ * (c * u⁻¹ * c⁻¹) * mJ⁻¹ = c * v⁻¹ * c⁻¹ := by
  have h : PresentedGroup.mk linkRelators
      (FreeGroup.of 2 * (linkTwistWord * (FreeGroup.of 0)⁻¹ * linkTwistWord⁻¹) *
        (FreeGroup.of 2)⁻¹ * (linkTwistWord * FreeGroup.of 1 * linkTwistWord⁻¹)) = 1 :=
    PresentedGroup.one_of_mem (by simp [linkRelators, linkRelatorTwo])
  have h' : mJ * (c * u⁻¹ * c⁻¹) * mJ⁻¹ * (c * v * c⁻¹) = 1 := by
    simpa only [linkTwistWord, u, v, mJ, c, PresentedGroup.of,
      map_mul, map_inv, map_pow] using h
  rw [mul_eq_one_iff_eq_inv.mp h']
  group

/-- Positive form `m_J (c u c⁻¹) m_J⁻¹ = c v c⁻¹` of the second bottom-cap relation. -/
theorem conj_mJ_second_pos : mJ * (c * u * c⁻¹) * mJ⁻¹ = c * v * c⁻¹ := by
  have h := congrArg Inv.inv conj_mJ_second
  have hl : (mJ * (c * u⁻¹ * c⁻¹) * mJ⁻¹)⁻¹ = mJ * (c * u * c⁻¹) * mJ⁻¹ := by group
  have hr : (c * v⁻¹ * c⁻¹)⁻¹ = c * v * c⁻¹ := by group
  exact hl.symm.trans (h.trans hr)

/-- Free-group identity equating the top-strand product `u (c u⁻¹ c⁻¹)` with `(c v c⁻¹ v⁻¹)⁻¹`. -/
theorem strand_product_eq {G : Type*} [Group G] (x y : G) :
    y * (((x⁻¹ * y) ^ 2) * y⁻¹ * ((x⁻¹ * y) ^ 2)⁻¹) =
      x * (((x⁻¹ * y) ^ 2) * x⁻¹ * ((x⁻¹ * y) ^ 2)⁻¹) := by
  simp only [pow_two]
  group

/-- The peripheral pair `(m_J, l_J)` of the crossing circle commutes in `LinkGroup`. -/
theorem commute_mJ_lJ : Commute mJ lJ := by
  have h : mJ * lJ * mJ⁻¹ = lJ := by
    calc mJ * lJ * mJ⁻¹
        = (mJ * u * mJ⁻¹) * (mJ * (c * u⁻¹ * c⁻¹) * mJ⁻¹) := by
          simp only [lJ]; group
      _ = v * (c * v⁻¹ * c⁻¹) := by rw [conj_mJ_u, conj_mJ_second]
      _ = u * (c * u⁻¹ * c⁻¹) := strand_product_eq u v
      _ = lJ := by simp only [lJ]; group
  exact mul_inv_eq_iff_eq_mul.mp h

/-- The peripheral pair `(l_D, m_D)` of the first component commutes in `LinkGroup`. -/
theorem commute_lD_mD : Commute lD mD := by
  have h1 : mJ⁻¹ * (c * v * c⁻¹) * mJ = c * u * c⁻¹ := by
    rw [← conj_mJ_second_pos]
    group
  have h2 : c⁻¹ * mJ⁻¹ * c * v = u * c⁻¹ * mJ⁻¹ * c := by
    have h1' : c⁻¹ * (mJ⁻¹ * (c * v * c⁻¹) * mJ) * c = c⁻¹ * (c * u * c⁻¹) * c :=
      congrArg (fun g ↦ c⁻¹ * g * c) h1
    have hl : c⁻¹ * (mJ⁻¹ * (c * v * c⁻¹) * mJ) * c =
        (c⁻¹ * mJ⁻¹ * c * v) * (c⁻¹ * mJ * c) := by group
    have hr : c⁻¹ * (c * u * c⁻¹) * c = u := by group
    rw [hl, hr] at h1'
    have h2' : (c⁻¹ * mJ⁻¹ * c * v) * (c⁻¹ * mJ * c) * (c⁻¹ * mJ⁻¹ * c) =
        u * (c⁻¹ * mJ⁻¹ * c) :=
      congrArg (fun g ↦ g * (c⁻¹ * mJ⁻¹ * c)) h1'
    have hl2 : (c⁻¹ * mJ⁻¹ * c * v) * (c⁻¹ * mJ * c) * (c⁻¹ * mJ⁻¹ * c) =
        c⁻¹ * mJ⁻¹ * c * v := by group
    rw [hl2] at h2'
    simpa only [mul_assoc] using h2'
  change c⁻¹ * mJ⁻¹ * c * mJ * u = u * (c⁻¹ * mJ⁻¹ * c * mJ)
  calc c⁻¹ * mJ⁻¹ * c * mJ * u
      = c⁻¹ * mJ⁻¹ * c * (mJ * u * mJ⁻¹) * mJ := by group
    _ = (c⁻¹ * mJ⁻¹ * c * v) * mJ := by rw [conj_mJ_u]
    _ = (u * c⁻¹ * mJ⁻¹ * c) * mJ := by rw [h2]
    _ = u * (c⁻¹ * mJ⁻¹ * c * mJ) := by simp only [mul_assoc]

/-- The two link meridians `m_D, m_J` normally generate `LinkGroup`
(first hypothesis of `Satellite.normallyGenerated`). -/
theorem normalClosure_meridians : Subgroup.normalClosure {mD, mJ} = ⊤ := by
  let N := Subgroup.normalClosure ({mD, mJ} : Set LinkGroup)
  have hu : u ∈ N := Subgroup.subset_normalClosure (by simp [mD])
  have hmJ : mJ ∈ N := Subgroup.subset_normalClosure (by simp)
  have hv : v ∈ N := by
    rw [← conj_mJ_u]
    exact mul_mem (mul_mem hmJ hu) (inv_mem hmJ)
  rw [eq_top_iff]
  rintro x -
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ x
  induction w using FreeGroup.induction_on with
  | one => exact one_mem N
  | of i =>
    fin_cases i
    · exact hu
    · exact hv
    · exact hmJ
  | inv_of i ih =>
    simpa only [map_inv] using inv_mem ih
  | mul a b iha ihb =>
    simpa only [map_mul] using mul_mem iha ihb

/-- Deleting the first component (`m_D = 1`) kills `l_J`, because `J` is unknotted in `S³`
(second hypothesis of `Satellite.normallyGenerated`, X l.959–960). -/
theorem lJ_mem_normalClosure_mD : lJ ∈ Subgroup.normalClosure {mD} := by
  let N := Subgroup.normalClosure ({mD} : Set LinkGroup)
  let q := QuotientGroup.mk' N
  have hu : q u = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  have hv : q v = 1 := by
    have h := congrArg q conj_mJ_u
    simpa only [map_mul, map_inv, hu, mul_one, mul_inv_cancel] using h.symm
  have hc : q c = 1 := by simp [c, hu, hv]
  rw [← QuotientGroup.eq_one_iff]
  change q lJ = 1
  simp [lJ, hu, hc]

/-- Generator assignment `0, 1 ↦ +1`, `2 ↦ 0` for meridional filling of `J`. -/
def unknotGen : Fin 3 → Multiplicative ℤ
  | 0 => Multiplicative.ofAdd 1
  | 1 => Multiplicative.ofAdd 1
  | 2 => 1

/-- Projection of `LinkGroup` to `Multiplicative ℤ` killing `m_J` and sending `u, v ↦ +1`. -/
def toUnknot : LinkGroup →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := unknotGen)
    (by
      rintro _ (rfl | rfl)
      · simp [linkRelatorOne, unknotGen]
      · simp [linkRelatorTwo, linkTwistWord, unknotGen])

@[simp] theorem toUnknot_u : toUnknot u = Multiplicative.ofAdd 1 := by
  simp [toUnknot, u, unknotGen]

@[simp] theorem toUnknot_v : toUnknot v = Multiplicative.ofAdd 1 := by
  simp [toUnknot, v, unknotGen]

@[simp] theorem toUnknot_mJ : toUnknot mJ = 1 := by
  simp [toUnknot, mJ, unknotGen]

/-- Meridional filling `m_J = 1` of `LinkGroup` descends `toUnknot`. -/
def meridianFillingToInt : MeridianFilling mJ →* Multiplicative ℤ :=
  QuotientGroup.lift _ toUnknot
    (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr toUnknot_mJ))

/-- Inverse map sending `+1` to the class of `m_D` in `MeridianFilling mJ`. -/
def intToMeridianFilling : Multiplicative ℤ →* MeridianFilling mJ :=
  zpowersHom (MeridianFilling mJ) (QuotientGroup.mk mD)

/-- Meridional filling of `J` reduces `LinkGroup` to the infinite cyclic group of the unknot `D(0)`
(X l.930, 961–962). -/
def meridianFillingEquiv : MeridianFilling mJ ≃* Multiplicative ℤ :=
  MonoidHom.toMulEquiv meridianFillingToInt intToMeridianFilling
    (by
      apply (MonoidHom.cancel_right (QuotientGroup.mk'_surjective _)).mp
      ext i
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, QuotientGroup.mk'_apply]
      have hmJ1 : (QuotientGroup.mk mJ : MeridianFilling mJ) = 1 := meridianFilling_eq_one mJ
      have hv_eq : (QuotientGroup.mk v : MeridianFilling mJ) = QuotientGroup.mk u := by
        have h := congrArg (QuotientGroup.mk' (Subgroup.normalClosure {mJ})) conj_mJ_u
        simpa only [QuotientGroup.mk'_apply, map_mul, map_inv, hmJ1, one_mul, inv_one,
          mul_one] using h.symm
      fin_cases i
      · change intToMeridianFilling (toUnknot u) = QuotientGroup.mk u
        rw [toUnknot_u]
        simp [intToMeridianFilling, mD]
      · change intToMeridianFilling (toUnknot v) = QuotientGroup.mk v
        rw [toUnknot_v]
        simpa [intToMeridianFilling, mD] using hv_eq.symm
      · change intToMeridianFilling (toUnknot mJ) = QuotientGroup.mk mJ
        rw [toUnknot_mJ]
        simpa [intToMeridianFilling] using hmJ1.symm)
    (by
      apply MonoidHom.ext
      intro z
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, intToMeridianFilling,
        zpowersHom_apply, map_zpow]
      change (toUnknot mD) ^ Multiplicative.toAdd z = z
      rw [toUnknot_u]
      exact cyclic_generator_zpow z)

/-- Under `meridianFillingEquiv`, `m_D` maps to the generator `+1`. -/
@[simp] theorem meridianFillingEquiv_mD :
    meridianFillingEquiv (QuotientGroup.mk mD) = Multiplicative.ofAdd 1 :=
  toUnknot_u

/-- In `MeridianFilling m_J`, the preferred longitude `l_D` of `D(0)` is trivial (`1`). -/
@[simp] theorem meridianFilling_lD_eq_one :
    (QuotientGroup.mk lD : MeridianFilling mJ) = 1 := by
  have hmJ1 : (QuotientGroup.mk mJ : MeridianFilling mJ) = 1 := meridianFilling_eq_one mJ
  change QuotientGroup.mk' (Subgroup.normalClosure {mJ}) (c⁻¹ * mJ⁻¹ * c * mJ) = 1
  simp only [map_mul, map_inv, QuotientGroup.mk'_apply, hmJ1, inv_one, mul_one, inv_mul_cancel]

/-- Generator assignment `0, 1 ↦ 1`, `2 ↦ -1` for the parity sign character. -/
def parityGen : Fin 3 → ℤˣ
  | 0 => 1
  | 1 => 1
  | 2 => -1

/-- The parity sign character of X l.1010–1014: positive on `D(0)` and negative on `m_J`. -/
def paritySign : LinkGroup →* ℤˣ :=
  PresentedGroup.toGroup (f := parityGen)
    (by
      rintro _ (rfl | rfl)
      · simp [linkRelatorOne, parityGen]
      · simp [linkRelatorTwo, linkTwistWord, parityGen])

@[simp] theorem paritySign_mD : paritySign mD = 1 := by simp [paritySign, mD, u, parityGen]
@[simp] theorem paritySign_v : paritySign v = 1 := by simp [paritySign, v, parityGen]
@[simp] theorem paritySign_mJ : paritySign mJ = -1 := by simp [paritySign, mJ, parityGen]

/-- Both preferred longitudes `l_J` and `l_D` are positive under `paritySign` (X l.1013). -/
@[simp] theorem paritySign_lJ : paritySign lJ = 1 := by
  simp [lJ, c, paritySign_mD, paritySign_v]

@[simp] theorem paritySign_lD : paritySign lD = 1 := by
  simp [lD, c, paritySign_mD, paritySign_v, paritySign_mJ]

/-! ### Twist fillings and the double-twist knot group `D(n)` -/

/-- The word `w = [u, (u⁻¹ v)²]` in the two-generator free group on `u` (`0`) and `v` (`1`). -/
def doubleTwistWWord : FreeGroup (Fin 2) :=
  let c₀ := ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1) ^ 2
  FreeGroup.of 0 * c₀ * (FreeGroup.of 0)⁻¹ * c₀⁻¹

/-- The relator `w^n u w^{-n} v⁻¹` of the double-twist knot `D(n)` (X l.1038). -/
def doubleTwistRelator (n : ℤ) : FreeGroup (Fin 2) :=
  doubleTwistWWord ^ n * FreeGroup.of 0 * (doubleTwistWWord ^ n)⁻¹ * (FreeGroup.of 1)⁻¹

/-- The double-twist knot group `⟨u, v | w^n u w^{-n} = v⟩` of `D(n)` (X l.1030–1039). -/
abbrev DoubleTwistGroup (n : ℤ) :=
  PresentedGroup ({doubleTwistRelator n} : Set (FreeGroup (Fin 2)))

/-- `1/n` Dehn twist filling `m_J = l_J^n` of the crossing circle `J` in `LinkGroup`. -/
abbrev TwistFilling (n : ℤ) :=
  LinkGroup ⧸ Subgroup.normalClosure {mJ * (lJ ^ n)⁻¹}

/-- Generator assignment `0 ↦ u`, `1 ↦ v`, `2 ↦ w^n` in `DoubleTwistGroup n`. -/
def doubleTwistGen (n : ℤ) : Fin 3 → DoubleTwistGroup n
  | 0 => PresentedGroup.of 0
  | 1 => PresentedGroup.of 1
  | 2 =>
    let u₀ : DoubleTwistGroup n := PresentedGroup.of 0
    let v₀ : DoubleTwistGroup n := PresentedGroup.of 1
    let c₀ : DoubleTwistGroup n := (u₀⁻¹ * v₀) ^ 2
    (u₀ * c₀ * u₀⁻¹ * c₀⁻¹) ^ n

/-- Map from `LinkGroup` to `DoubleTwistGroup n` sending `u ↦ u`, `v ↦ v`, `m_J ↦ w^n`. -/
def toDoubleTwistAux (n : ℤ) : LinkGroup →* DoubleTwistGroup n :=
  PresentedGroup.toGroup (f := doubleTwistGen n)
    (by
      let u₀ : DoubleTwistGroup n := PresentedGroup.of 0
      let v₀ : DoubleTwistGroup n := PresentedGroup.of 1
      let c₀ : DoubleTwistGroup n := (u₀⁻¹ * v₀) ^ 2
      let w₀ : DoubleTwistGroup n := u₀ * c₀ * u₀⁻¹ * c₀⁻¹
      have hrel : w₀ ^ n * u₀ * (w₀ ^ n)⁻¹ = v₀ := by
        have h : PresentedGroup.mk {doubleTwistRelator n}
            (doubleTwistWWord ^ n * FreeGroup.of 0 * (doubleTwistWWord ^ n)⁻¹ *
              (FreeGroup.of 1)⁻¹) = 1 :=
          PresentedGroup.one_of_mem rfl
        rw [doubleTwistWWord] at h
        simp only [map_mul, map_inv, map_pow, map_zpow, mul_inv_eq_one] at h
        exact h
      rintro _ (rfl | rfl)
      · simp only [linkRelatorOne, map_mul, map_inv, FreeGroup.lift_apply_of, doubleTwistGen,
          mul_inv_eq_one]
        exact hrel
      · simp only [linkRelatorTwo, linkTwistWord, map_mul, map_inv, map_pow,
          FreeGroup.lift_apply_of, doubleTwistGen]
        change w₀ ^ n * (c₀ * u₀⁻¹ * c₀⁻¹) * (w₀ ^ n)⁻¹ * (c₀ * v₀ * c₀⁻¹) = 1
        have hw_u : c₀ * u₀⁻¹ * c₀⁻¹ = u₀⁻¹ * w₀ := by dsimp only [w₀]; group
        have hw_v : v₀ * (c₀ * v₀⁻¹ * c₀⁻¹) = w₀ := strand_product_eq u₀ v₀
        have hcv : c₀ * v₀⁻¹ * c₀⁻¹ = v₀⁻¹ * w₀ := eq_inv_mul_of_mul_eq hw_v
        have hw_comm : w₀ ^ n * w₀ * (w₀ ^ n)⁻¹ = w₀ := by
          rw [((Commute.refl w₀).zpow_left n).eq, mul_assoc, mul_inv_cancel, mul_one]
        have hconj : w₀ ^ n * (u₀⁻¹ * w₀) * (w₀ ^ n)⁻¹ = v₀⁻¹ * w₀ := by
          calc w₀ ^ n * (u₀⁻¹ * w₀) * (w₀ ^ n)⁻¹
              = (w₀ ^ n * u₀ * (w₀ ^ n)⁻¹)⁻¹ * (w₀ ^ n * w₀ * (w₀ ^ n)⁻¹) := by group
            _ = v₀⁻¹ * w₀ := by rw [hrel, hw_comm]
        rw [hw_u, hconj, ← hcv]
        group)

/-- Descent of `toDoubleTwistAux n` to `TwistFilling n`. -/
def toDoubleTwist (n : ℤ) : TwistFilling n →* DoubleTwistGroup n :=
  QuotientGroup.lift _ (toDoubleTwistAux n)
    (Subgroup.normalClosure_le_normal <| Set.singleton_subset_iff.mpr <| by
      change toDoubleTwistAux n (mJ * (lJ ^ n)⁻¹) = 1
      rw [map_mul, map_inv, map_zpow]
      have h0 : toDoubleTwistAux n u = PresentedGroup.of 0 := by
        simp [toDoubleTwistAux, u, doubleTwistGen]
      have h1 : toDoubleTwistAux n v = PresentedGroup.of 1 := by
        simp [toDoubleTwistAux, v, doubleTwistGen]
      have h2 : toDoubleTwistAux n mJ = doubleTwistGen n 2 := by
        simp [toDoubleTwistAux, mJ]
      have hlJ : toDoubleTwistAux n lJ =
          PresentedGroup.of 0 * ((PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1) ^ 2 *
            (PresentedGroup.of 0)⁻¹ *
            (((PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1) ^ 2)⁻¹ := by
        simp [lJ, c, h0, h1]
      rw [h2, hlJ]
      exact mul_inv_cancel _)

/-- Generator assignment `0 ↦ u`, `1 ↦ v` into `TwistFilling n`. -/
def twistFillingGen (n : ℤ) : Fin 2 → TwistFilling n
  | 0 => QuotientGroup.mk u
  | 1 => QuotientGroup.mk v

/-- Inclusion of `DoubleTwistGroup n` back into `TwistFilling n` via `u, v`. -/
def fromDoubleTwist (n : ℤ) : DoubleTwistGroup n →* TwistFilling n :=
  PresentedGroup.toGroup (f := twistFillingGen n)
    (by
      rintro _ ⟨⟩
      let q : LinkGroup →* TwistFilling n := QuotientGroup.mk' _
      have hmJ : q mJ = q lJ ^ n := by
        have h : q (mJ * (lJ ^ n)⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
        simpa only [map_mul, map_inv, map_zpow, mul_inv_eq_one] using h
      have hconj : q lJ ^ n * q u * (q lJ ^ n)⁻¹ = q v := by
        rw [← hmJ, ← map_inv, ← map_mul, ← map_mul, conj_mJ_u]
      have hlJ_expand : q lJ =
          q u * ((q u)⁻¹ * q v) ^ 2 * (q u)⁻¹ * (((q u)⁻¹ * q v) ^ 2)⁻¹ := by
        simp only [lJ, c, map_mul, map_inv, map_pow]
      rw [hlJ_expand] at hconj
      simp only [doubleTwistRelator, doubleTwistWWord, map_mul, map_inv, map_pow, map_zpow,
        FreeGroup.lift_apply_of, twistFillingGen]
      exact mul_inv_eq_one.mpr hconj)

/-- Filling the crossing circle with slope `m_J = l_J^n` gives `DoubleTwistGroup n`
(X l.950, 1038). -/
def twistFillingEquiv (n : ℤ) : TwistFilling n ≃* DoubleTwistGroup n :=
  MonoidHom.toMulEquiv (toDoubleTwist n) (fromDoubleTwist n)
    (by
      apply (MonoidHom.cancel_right (QuotientGroup.mk'_surjective _)).mp
      ext i
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, QuotientGroup.mk'_apply]
      let q : LinkGroup →* TwistFilling n := QuotientGroup.mk' _
      have hmJ : q mJ = q lJ ^ n := by
        have h : q (mJ * (lJ ^ n)⁻¹) = 1 :=
          (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
        simpa only [map_mul, map_inv, map_zpow, mul_inv_eq_one] using h
      fin_cases i
      · simp [toDoubleTwist, toDoubleTwistAux, fromDoubleTwist, doubleTwistGen,
          twistFillingGen, u]
      · simp [toDoubleTwist, toDoubleTwistAux, fromDoubleTwist, doubleTwistGen,
          twistFillingGen, v]
      · change fromDoubleTwist n (toDoubleTwistAux n mJ) = q mJ
        have h2 : toDoubleTwistAux n mJ = doubleTwistGen n 2 := by
          simp [toDoubleTwistAux, mJ]
        rw [h2]
        simp only [doubleTwistGen, map_zpow, map_mul, map_inv, map_pow]
        have hf0 : fromDoubleTwist n (PresentedGroup.of 0) = q u := rfl
        have hf1 : fromDoubleTwist n (PresentedGroup.of 1) = q v := rfl
        rw [hf0, hf1]
        have hlJ_expand : q u * ((q u)⁻¹ * q v) ^ 2 * (q u)⁻¹ * (((q u)⁻¹ * q v) ^ 2)⁻¹ = q lJ := by
          simp only [lJ, c, map_mul, map_inv, map_pow]
        rw [hlJ_expand, hmJ])
    (by
      ext i
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      fin_cases i <;>
        simp [fromDoubleTwist, toDoubleTwist, toDoubleTwistAux, twistFillingGen,
          doubleTwistGen, u, v])

end LinkGroup

end ExoticS4.KnotBar.Satellite
