/-
The cyclic-companion specialization of the satellite peripheral quotient.
-/
module

public import ExoticS4.Paper.Manifold.SatelliteGroup

/-!
# The cyclic companion case

For the unknot companion in X l.961–962, the companion group is infinite cyclic,
its meridian generates and its preferred longitude is trivial. The peripheral quotient
then reduces to the meridional filling of the crossing-circle boundary of the link group.
This is a group calculation; the geometric unknot exterior and the assertion `K(1)` is an
unknot still require their topological certificates.
-/

@[expose] public section

set_option autoImplicit false

namespace ExoticS4.KnotBar.Satellite

variable {L : Type*} [Group L]

/-- The satellite group with the peripheral group of an unknot as companion. -/
abbrev CyclicCompanion (mJ lJ : L) :=
  GroupOf mJ lJ (Multiplicative.ofAdd (1 : ℤ)) (1 : Multiplicative ℤ)

/-- Meridional filling of the crossing-circle component. -/
abbrev MeridianFilling (mJ : L) := L ⧸ Subgroup.normalClosure {mJ}

/-- The filled meridian is trivial. -/
theorem meridianFilling_eq_one (mJ : L) :
    (QuotientGroup.mk' (Subgroup.normalClosure {mJ})) mJ = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)

/-- Evaluation of the cyclic companion generator at the image of the crossing longitude. -/
def toMeridianFilling (mJ lJ : L) : CyclicCompanion mJ lJ →* MeridianFilling mJ :=
  lift mJ lJ (Multiplicative.ofAdd (1 : ℤ)) (1 : Multiplicative ℤ)
    (QuotientGroup.mk' _) (zpowersHom _ (QuotientGroup.mk lJ))
    (by simpa using meridianFilling_eq_one mJ) (by simp)

/-- In the cyclic-companion quotient the crossing meridian is already trivial. -/
theorem cyclicCompanion_meridian_eq_one (mJ lJ : L) :
    link mJ lJ (Multiplicative.ofAdd (1 : ℤ)) (1 : Multiplicative ℤ) mJ = 1 := by
  simpa only [map_one] using
    meridian_eq mJ lJ (Multiplicative.ofAdd (1 : ℤ)) (1 : Multiplicative ℤ)

/-- The link map descends from meridional filling. -/
def fromMeridianFilling (mJ lJ : L) : MeridianFilling mJ →* CyclicCompanion mJ lJ :=
  QuotientGroup.lift _ (link mJ lJ (Multiplicative.ofAdd (1 : ℤ)) (1 : Multiplicative ℤ))
    (Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.mpr (cyclicCompanion_meridian_eq_one mJ lJ)))

/-- The map to filling sends link elements to their quotient classes. -/
@[simp] theorem toMeridianFilling_link (mJ lJ x : L) :
    toMeridianFilling mJ lJ
      (link mJ lJ (Multiplicative.ofAdd (1 : ℤ)) (1 : Multiplicative ℤ) x) =
      QuotientGroup.mk x := by
  exact lift_link _ _ _ _ _ _ _ _ _

/-- The inverse map on a quotient class is the original link inclusion. -/
@[simp] theorem fromMeridianFilling_mk (mJ lJ x : L) :
    fromMeridianFilling mJ lJ (QuotientGroup.mk x) =
      link mJ lJ (Multiplicative.ofAdd (1 : ℤ)) (1 : Multiplicative ℤ) x := rfl

/-- Companion powers are evaluated at the filled crossing longitude. -/
@[simp] theorem toMeridianFilling_companion (mJ lJ : L) (z : Multiplicative ℤ) :
    toMeridianFilling mJ lJ
      (companion mJ lJ (Multiplicative.ofAdd (1 : ℤ)) (1 : Multiplicative ℤ) z) =
      (QuotientGroup.mk lJ : MeridianFilling mJ) ^ Multiplicative.toAdd z := by
  exact lift_companion _ _ _ _ _ _ _ _ _

/-- Every element of the companion's infinite cyclic group is a power of its meridian. -/
theorem cyclic_generator_zpow (z : Multiplicative ℤ) :
    (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd z = z := by
  apply Multiplicative.toAdd.injective
  simp

/-- The maps cancel on the satellite quotient. -/
theorem from_toMeridianFilling (mJ lJ : L) :
    (fromMeridianFilling mJ lJ).comp (toMeridianFilling mJ lJ) =
      MonoidHom.id (CyclicCompanion mJ lJ) := by
  apply hom_ext mJ lJ (Multiplicative.ofAdd (1 : ℤ)) (1 : Multiplicative ℤ)
  · apply MonoidHom.ext
    intro x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply,
      toMeridianFilling_link, fromMeridianFilling_mk]
  · apply MonoidHom.ext
    intro z
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
    simp only [toMeridianFilling_companion, map_zpow, fromMeridianFilling_mk]
    rw [longitude_eq, ← map_zpow, cyclic_generator_zpow]

/-- The maps cancel on the meridionally filled link group. -/
theorem to_fromMeridianFilling (mJ lJ : L) :
    (toMeridianFilling mJ lJ).comp (fromMeridianFilling mJ lJ) =
      MonoidHom.id (MeridianFilling mJ) := by
  apply (MonoidHom.cancel_right (QuotientGroup.mk'_surjective
    (Subgroup.normalClosure {mJ}))).mp
  apply MonoidHom.ext
  intro x
  exact toMeridianFilling_link mJ lJ x

/-- **Cyclic-companion specialization** (the group input to X l.961–962).
The equivalence fixes every link element and eliminates the cyclic companion generator. -/
def cyclicCompanionEquiv (mJ lJ : L) : CyclicCompanion mJ lJ ≃* MeridianFilling mJ :=
  MonoidHom.toMulEquiv (toMeridianFilling mJ lJ) (fromMeridianFilling mJ lJ)
    (from_toMeridianFilling mJ lJ) (to_fromMeridianFilling mJ lJ)

/-- The cyclic-companion equivalence preserves the whole link-side peripheral marking. -/
@[simp] theorem cyclicCompanionEquiv_link (mJ lJ x : L) :
    cyclicCompanionEquiv mJ lJ
      (link mJ lJ (Multiplicative.ofAdd (1 : ℤ)) (1 : Multiplicative ℤ) x) =
      QuotientGroup.mk x := toMeridianFilling_link mJ lJ x

end ExoticS4.KnotBar.Satellite
