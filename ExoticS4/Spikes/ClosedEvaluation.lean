module

public import ExoticS4.Lib.Homological.DGCat.BarBalance
public import ExoticS4.Lib.Homological.DGCat.Yoneda
public import ExoticS4.Spikes.AnnularSaddles
public import TauCeti.KnotTheory.Khovanov.Frobenius

/-!
# The four-ended product cap in U02

At a cut above the side cup, the first arc of the adjacent matching carries
the one-holed torus insertion. Its two possible length-zero positions have
the same nonzero contraction (F l.267–279, 692–706, 1201–1234).
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.ClosedEvaluation

open DGCat Gl2 TensorProduct
open AnnularSaddles (adjacent p₀)
open scoped TauCeti.Khovanov

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k]
  [Algebra k R] {P : Pigments R} (hT : Transcendental k P.teeVal)

local notation "C" => Gl2.Annular.matchingDisk hT adjacent
local notation "V" => Matching.toArc P k adjacent adjacent
local notation "M" => DGCat.coyoneda C adjacent
local notation "L" => DGCat.yoneda C adjacent

/-- The marked ball label, twice the old-strand dot with identity on the cup strand
(F l.1217–1234, 3703–3706, 4160–4166). -/
def handledDisk : ((C).Hom adjacent adjacent).V :=
  (2 : k) • Arc₀.dotted₀ hT V V {Quotient.mk _ p₀}

theorem handledDisk_ne_zero [CharZero k] : handledDisk hT ≠ 0 :=
  smul_ne_zero two_ne_zero ((Arc₀.linearIndependent_dotted₀ hT V V).ne_zero _)

/-- Before the product-cap shift the dotted cylinder has bidegree (0,2)
by the matching Hom grading in F l.1203–1211. -/
theorem handledDisk_deg : handledDisk hT ∈ ((C).Hom adjacent adjacent).deg 0 2 :=
  (Arc₀.homDeg hT V V 2).smul_mem (2 : k) (Submodule.subset_span
    ⟨⟨{Quotient.mk _ p₀}, by simp [Arc₀.degree, Arc₀.circles_self]⟩, rfl⟩)

/-- Bend the ordinary unknot label into the old rectangle and append the
identity on the cup arc. The two disk basis elements place the identity and
the dot at foot zero respectively (F l.1217–1234, 1293–1302). -/
def placeOnOld (z : DualNumber k) : ((C).Hom adjacent adjacent).V :=
  z.fst • (C).id adjacent +
    z.snd • (show ((C).Hom adjacent adjacent).V from Arc₀.dotted₀ hT V V {Quotient.mk _ p₀})

/-- Substitution with a genus-one disk gives the original marked arrow by
placing the Frobenius split-merge value on the through component
(F l.199–210, 601–605, 4160–4166). -/
theorem place_handle : placeOnOld hT (Coalgebra.handleElem k (DualNumber k)) = handledDisk hT := by
  simp [placeOnOld, handledDisk]
  rfl

/-- Upper and lower cut readings in the two representable product-cap modules.
The common endpoint shift of F (1.2) is suppressed in this chain calculation. -/
def ballBelow : (barTensor M L).V :=
  (barPair M L adjacent).f ((C).id adjacent ⊗ₜ[k] handledDisk hT)

/-- The same filling with its parametrized ball translated through the seam. -/
def ballAbove : (barTensor M L).V :=
  (barPair M L adjacent).f (handledDisk hT ⊗ₜ[k] (C).id adjacent)

/-- The two actual four-foot representatives are the faces of a single signed word
(F l.692–701). The cut letter has quantum degree two. -/
theorem ballCrossing_boundary :
    (barTensor M L).d (crossingWord M L ((C).id adjacent) (handledDisk hT) ((C).id adjacent)) =
      ballBelow hT - ballAbove hT := by
  have faces := crossingWord_boundary M L ((C).id adjacent) (handledDisk hT) ((C).id adjacent)
    ((C).id_closed adjacent) (by rfl) ((C).id_closed adjacent)
  rw [show (L).actL adjacent adjacent (handledDisk hT) ((C).id adjacent) = handledDisk hT from
    (yoneda_actL C adjacent adjacent adjacent _ _).trans
      ((C).compL_id adjacent adjacent (handledDisk hT))] at faces
  rw [show (M).actR adjacent adjacent ((C).id adjacent) (handledDisk hT) = handledDisk hT from
    (C).id_compL adjacent adjacent (handledDisk hT)] at faces
  exact faces

/-- The upper-position representative is closed and contracts to the old-strand
handle, by the co-Yoneda augmentation (F l.567–575, 634–651). -/
theorem contract_ballAbove :
    (yonedaAug M adjacent).mapH ((barTensor M L).cls (ballAbove hT)
      ((yonedaUnit M adjacent).map_closed
        (show ((M).obj adjacent).d (handledDisk hT) = 0 by rfl))) =
      ((C).Hom adjacent adjacent).cls (handledDisk hT) rfl :=
  yonedaAug_mapH_unit M adjacent (((C).Hom adjacent adjacent).cls (handledDisk hT) rfl)

/-- The contraction detects the substituted value in cohomology at four feet.
The specialized matching Hom has zero differential (F l.1193–1211). -/
theorem handledDisk_class_ne_zero [CharZero k] :
    ((C).Hom adjacent adjacent).cls (handledDisk hT) rfl ≠ 0 :=
  (((C).Hom adjacent adjacent).clsMap_bijective rfl).1.ne (handledDisk_ne_zero hT)

end ExoticS4.Spikes.ClosedEvaluation
