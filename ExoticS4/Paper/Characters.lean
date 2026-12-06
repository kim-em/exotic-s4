import ExoticS4.Paper.Characters.Trace
import ExoticS4.Paper.Characters.DoubleTwist
import ExoticS4.Paper.Characters.DoubleTwistGenericRepresentation
import ExoticS4.Paper.Characters.TwoPrimeCharacters
import ExoticS4.Paper.Characters.JointTorsionPoints
import ExoticS4.Paper.Characters.PeriodicReduction
import ExoticS4.Paper.Characters.PeriodicDegreeReduction
import ExoticS4.Paper.Characters.PeriodicTwistSequence
import ExoticS4.Paper.Characters.Matching
import ExoticS4.Paper.Characters.MarkingTestFields
import ExoticS4.Paper.Characters.PinProjectiveTests
import ExoticS4.Paper.Characters.External
import ExoticS4.Paper.Characters.GenericOpen
import ExoticS4.Paper.Characters.Recovery
import ExoticS4.Paper.Characters.Descent
import ExoticS4.Paper.Characters.PrimePairFamily
import ExoticS4.Paper.Characters.Galois

/-!
# Section 3 of the paper: knot parameters and simultaneous characters

* `ExoticS4.Paper.Characters.Trace`: `SL₂` trace identities, the Fricke relation, the
  longitude-commutator formula, equations (3.5), (3.7), (3.8).
* `ExoticS4.Paper.Characters.DoubleTwist`: the character curve of the double-twist knots,
  equations (3.2)–(3.4).
* `ExoticS4.Paper.Characters.Matching`: the matching equations (3.6)–(3.7), the double cover
  `(UZ)² = F(U)`, constancy of matched families on the affine line (Proposition 3.2(3)), and the
  `j`-invariant of the Jacobian of the binary quartic.
* `ExoticS4.Paper.Characters.Marking`: the Goursat-type group theory and the diagonal calculation
  in the proof of Proposition 3.4. `MarkingTestFields` handles distinct test fields.
* `ExoticS4.Paper.Characters.PinProjectiveTests`: the large-order test point count and
  simultaneous projective prescriptions in all six zones over distinct odd test degrees,
  conditional on the Hasse–Weil lower bound for the chosen slice.
* `ExoticS4.Paper.Characters.External`: algebraic rigidity results for Section 3.
* `ExoticS4.Paper.Characters.Generic`, `GenericOpen`: the quartic invariants for generic
  parameters; the degree-36 condition holds on a nonempty Zariski open set of parameters.
* `ExoticS4.Paper.Characters.Descent`: descent of that open set from `(q, Q)` to `(c, C)`.
* `ExoticS4.Paper.Characters.GoodPrime`, `PrimePairFamily`: periodic primes and the indexed
  twist-valuation bound of Proposition 3.3.
* `ExoticS4.Paper.Characters.Galois`: the Galois step of Proposition 3.4(2).
* `ExoticS4.Paper.Characters.Companion`: the algebraic half of Lemma 3.1.
* `ExoticS4.Paper.Characters.Recovery`: irreducibility criteria, the longitude of the double-twist
  knot, sign recovery from squared traces, and the density argument.
* `ExoticS4.Paper.Characters.DoubleTwistCurve`: constancy of rational families for both signs,
  from the squarefree discriminant and the positive genus of the double cover.
* `ExoticS4.Paper.Characters.DoubleTwistGenericRepresentation`: representations at a
  transcendental word trace, with nonzero longitude parameter for each nonzero power.
* `ExoticS4.Paper.Characters.PeripheralSpecialization`: peripheral trace coordinates for
  two distinct, arbitrarily large prime twists meet every nonempty principal open over
  the given algebraically closed field of characteristic zero.
* `ExoticS4.Paper.Characters.JointTorsionPoints`: two fixed knot representations with
  transcendental word traces meeting a joint open can be replaced by ground-field
  representations meeting that open with their two words of distinct prime orders.
* `ExoticS4.Paper.Characters.PeriodicReduction`: the two periodic points admit common
  finite-field reduction preserving the word periods and prescribed integral tests.
  `PeriodicDegreeReduction` includes the integral test for degree 36 over the algebraic
  closure of the residue field.
* `ExoticS4.Paper.Characters.PeriodicTwistSequence`: interleaved prime twists with
  growing `ℓ`-parts retain both auxiliary points before and after common reduction.

The numerical certificate of Proposition 3.2 is in `ExoticS4.Certificate.Main`.
-/
