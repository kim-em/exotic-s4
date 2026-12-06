import ExoticS4.Spikes.U04Periodic
import ExoticS4.Spikes.U17
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Torus detection after transfer to a tail

X l.269–280, 1415–1417, 8156–8180 uses the marked cut of the selected sphere.
M l.1637–1651, 1671–1678 gives eventual twist control at an admissible prime.
-/

namespace ExoticS4.Spikes.RetainedDetector

open Characters

/-- X l.269–280, 1415–1417, 8156–8180. The rational torus pairs of any retained member
are independent given the geometric constructions on that member. No constructor on a
discarded sphere is needed. -/
theorem torusPairs_of_retained_constructors {ℓ a b r s : ℕ} (P : PrimePairFamily ℓ a b r s)
    (N i : ℕ) {G : DerivedGluingTheory ℂ}
    {K : KnotBarSphere ((P.tail N).left i) ((P.tail N).right i)} {pin : MatchedPin ℂ K.bars}
    {E : ClosedEvaluation ℂ G.lasagna K.X K.o K.cutY} {A : AnnularTheory ℂ}
    {tie : AnnularComparison G.gl2 A} (C : U17.FixedConstructors G K pin E A tie) :
    LinearIndependent ℚ (C.ordinary.rational.torusPairs K.X K.o (K.cap 0)) :=
  have h₅ := (le_max_right ℓ 4).trans_lt ((P.tail N).lower i)
  (C.setupAt ((P.tail N).prime_left i) ((P.tail N).prime_right i) ((P.tail N).within_pair i)
    (h₅.trans_le (min_le_left ..)) (h₅.trans_le (min_le_right ..)))
      |>.rational_torusPairs_linearIndependent

/-- The four signed twists in M l.1675–1678 at the proposed first pair. -/
def detectorTwists : List ℤ :=
  let m := (((DetectionPrimes.bar03 - 1) / 2 : ℕ) : ℤ)
  let n := (((DetectionPrimes.bar12 - 1) / 2 : ℕ) : ℤ)
  [m, -4 * m, n, -4 * n]

/-- M l.1671–1678. The actual first pair has two factors of 41 on both bars.
For an individual word this allows the stronger bound 1681. -/
theorem detector_twist_fixes_word {R V : Type*} [Ring R] [CharP R 41] [AddCommGroup V]
    [Module R V] (T : Rˣ) (word : V) {d : ℕ} (hd : d ≤ 41 ^ 2)
    (hn : ((T : R) - 1) ^ d • word = 0) {z : ℤ} (hz : z ∈ detectorTwists) :
    (T ^ z) • word = word :=
  SelectedTail.twist_fixes_word T word hn <|
    (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 41 (Nat.clog_le_of_le_pow hd))).trans
      (U04Periodic.detection_twist_divisibility z hz).1

/-- The extra factor at index zero and the indexed bounds at every later pair give a
uniform square divisor on the whole ordered family (X l.1330–1331, M l.1675–1678). -/
theorem detectionFamily_square_dvd (i : ℕ) :
    41 ^ 2 ∣ (U04Periodic.detectionFamily.left i - 1) / 2 ∧
    41 ^ 2 ∣ (U04Periodic.detectionFamily.right i - 1) / 2 :=
  match i with
  | 0 => by decide +kernel
  | j + 1 => U04Periodic.detectionFamily.pow_dvd_twists (by decide)
      (Nat.succ_le_succ (Nat.zero_le j))

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

private abbrev CycleAlgebra := AddMonoidAlgebra (ZMod 41) (ZMod (41 ^ 3))

private noncomputable def cycle : CycleAlgebraˣ :=
  (AddMonoidAlgebra.of (ZMod 41) (ZMod (41 ^ 3))).toHomUnits (Multiplicative.ofAdd 1)

private theorem cycle_order : orderOf cycle = 41 ^ 3 :=
  orderOf_units.symm.trans <| (orderOf_injective (AddMonoidAlgebra.of (ZMod 41) (ZMod (41 ^ 3)))
    AddMonoidAlgebra.of_injective (Multiplicative.ofAdd 1)).trans
    (ZMod.addOrderOf_one _)

/-- M l.1651, 1671–1678. A cyclic group algebra in characteristic 41 has a unipotent
unit for which all four proposed detector powers move the basis vector 1. This tests the
logical implication from unipotence alone. -/
theorem exists_unipotent_moved_by_detector_twists :
    ∃ T : (AddMonoidAlgebra (ZMod 41) (ZMod (41 ^ 3)))ˣ,
      ((T : CycleAlgebra) - 1) ^ (41 ^ 3) = 0 ∧ ∀ z ∈ detectorTwists, T ^ z ≠ 1 :=
  letI : CharP CycleAlgebra 41 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 41) CycleAlgebra).injective 41
  have hp : (cycle : CycleAlgebra) ^ (41 ^ 3) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (orderOf_units.trans cycle_order).dvd
  ⟨cycle, by rw [sub_pow_char_pow_of_commute 41 3 (Commute.one_right _), hp, one_pow, sub_self],
    fun z hz hfix ↦ (U04Periodic.detection_twist_divisibility z hz).2 <|
      by simpa only [cycle_order, Nat.cast_pow, Nat.cast_ofNat] using
        (orderOf_dvd_iff_zpow_eq_one.mpr hfix)⟩

end ExoticS4.Spikes.RetainedDetector
