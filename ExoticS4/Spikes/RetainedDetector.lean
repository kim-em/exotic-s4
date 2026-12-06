import ExoticS4.Paper.Characters.PrimePairFamily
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
  let Q := P.tail N
  have lower := Q.lower i
  have distinct := Q.within_pair i
  (C.setupAt (Q.prime_left i) (Q.prime_right i) (by omega) (by omega) (by omega)
    ).rational_torusPairs_linearIndependent

private abbrev CycleAlgebra := AddMonoidAlgebra (ZMod 41) (ZMod (41 ^ 3))

private noncomputable def cycle : CycleAlgebraˣ :=
  (AddMonoidAlgebra.of (ZMod 41) (ZMod (41 ^ 3))).toHomUnits (Multiplicative.ofAdd 1)

private theorem cycle_order : orderOf cycle = 41 ^ 3 :=
  orderOf_units.symm.trans <| (orderOf_injective _ (AddMonoidAlgebra.of_injective) _).trans
    (ZMod.addOrderOf_one _)

end ExoticS4.Spikes.RetainedDetector
