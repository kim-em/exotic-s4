/- Both time directions of the signed MM7 reference (F l.1272–1283). -/
module

public import ExoticS4.Spikes.MM7CompletedCup
public import ExoticS4.Lib.Gl2.Tangle.Movie.IntegralHom
public import ExoticS4.Lib.Gl2.Tangle.Movie.NormalizationAudit
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reversal

/-!
# The displayed MM7 comparison and its reverse

Bar-Natan Figure 12 and its Type II argument (l.1698–1725, 1860–1871),
and F l.1272–1283. Reverse the explicit R1/R2 maps and the computed finite
recut cylinders at the exact shifted strand endpoints. The red completion
of `MM7CompletedCup` supplies the sign on the displayed forward clip.
The reverse comparison follows from the same homotopy equivalence.

These statements concern that specified completion and its inverse maps.
The identification of other oriented local templates with this completion
remains separate from these algebraic comparisons.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.MovieMove.MM7
open CategoryTheory MovieTool
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The unnormalized circular clip as a composite of its actual equivalences.
Its inverse reverses both curl maps, the R2 map and each finite cylinder. -/
def rawEquiv :
    Cx.HEquiv (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex
      ReidemeisterDiagram.positiveStrand.complex :=
  let curl := (FoamCat.reidemeisterOnePos (P := P) (k := k)).symm.trans
    (.ofIso MM7Recut.e1.iso)
  let inner := ((MM7Recut.secondExterior (P := P) (k := k)).mapHEquiv
    (X := ReidemeisterDiagram.negativeStrand) (Y := ReidemeisterDiagram.negativeCurl)
    FoamCat.reidemeisterOneNeg.symm).map (FoamCat.shiftFunctor P k Unit 1)
  let removal := ((Bent.exterior false).mapHEquiv
    (X := ReidemeisterDiagram.antiparallelBigon) (Y := ReidemeisterDiagram.r2Strands)
    ReidemeisterEvent.r2AntiparallelRemove.timeEquiv).map
      (FoamCat.shiftFunctor P k Unit 1)
  (((curl.trans inner).trans (.ofIso (MM7Recut.e2.offset 1).iso)).trans removal).trans
    (.ofIso MM7Recut.e3)

/-- The forward map uses exactly the already evaluated overlapping clip. -/
theorem rawEquiv_hom : (rawEquiv (P := P) (k := k)).hom = moving := by
  simp only [rawEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Cx.HEquiv.symm,
    Cx.HEquiv.map, DiagramContext.mapHEquiv, FoamCat.reidemeisterOnePos,
    FoamCat.reidemeisterOneNeg, ReidemeisterEvent.timeEquiv, ReidemeisterEvent.map,
    FoamCat.shiftCx, moving, Category.assoc]

/-- In reverse movie order: the last cylinder, the actual R2 inclusion,
the nested-curl cylinder, the inner R1 projection, the returning-arc
cylinder, and the outer R1 projection (Bar-Natan Figure 12). -/
theorem rawEquiv_inv : (rawEquiv (P := P) (k := k)).inv =
    MM7Recut.e3.inv ≫
      (FoamCat.shiftCx 1).map ((Bent.exterior (P := P) (k := k) false).map
        (X := ReidemeisterDiagram.r2Strands) (Y := ReidemeisterDiagram.antiparallelBigon)
        (FoamCat.RII.antiparallelInclusion (P := P) (k := k))) ≫
      (MM7Recut.e2.offset 1).iso.inv ≫
      (FoamCat.shiftCx 1).map ((MM7Recut.secondExterior (P := P) (k := k)).map
        (X := ReidemeisterDiagram.negativeCurl) (Y := ReidemeisterDiagram.negativeStrand)
        (FoamCat.negativeCurlProjection (P := P) (k := k))) ≫
      MM7Recut.e1.iso.inv ≫ FoamCat.positiveCurlProjection := by
  simp only [rawEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Cx.HEquiv.symm,
    Cx.HEquiv.map, DiagramContext.mapHEquiv, FoamCat.reidemeisterOnePos,
    FoamCat.reidemeisterOneNeg, ReidemeisterEvent.timeEquiv, ReidemeisterEvent.reverse,
    ReidemeisterEvent.map, FoamCat.shiftCx, Category.assoc]

/-- The displayed red completion changes the sign of the inner curl map.
Negating the composite and its explicit inverse records this measured phase. -/
def signedEquiv :
    Cx.HEquiv (ReidemeisterDiagram.positiveStrand (P := P) (k := k)).complex
      ReidemeisterDiagram.positiveStrand.complex :=
  Cx.negatedHEquiv (k := k) rawEquiv

/-- The completed forward map has the sign of the measured inner cup. -/
theorem signedEquiv_hom : (signedEquiv (P := P) (k := k)).hom =
    Cx.smulMap (-1 : k) moving :=
  congrArg (Cx.smulMap (-1 : k)) rawEquiv_hom

/-- The completed MM7 map is the positive strand cylinder, on the whole complex. -/
theorem signed_hom_eq_identity : (signedEquiv (P := P) (k := k)).hom =
    𝟙 ReidemeisterDiagram.positiveStrand.complex :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun i j => by
    simp only [signedEquiv_hom, moving_eq_minus_identity, Cx.smulMap,
      neg_one_smul, neg_neg])

/-- The sign is the one computed event by event in the displayed red completion,
for every common framing correction used by that construction. -/
theorem signed_hom_eq_completedCup (ref : ℤ) :
    (signedEquiv (P := P) (k := k)).hom =
      ExoticS4.Spikes.MM7CompletedCup.moving ref :=
  signed_hom_eq_identity.trans
    (ExoticS4.Spikes.MM7CompletedCup.moving_eq_identity ref).symm

/-- Reversing the explicit maps of the completed clip also gives positive identity.
Single-term endpoints turn the inverse homotopy into an exact equality. -/
theorem signed_inv_eq_identity : (signedEquiv (P := P) (k := k)).inv =
    𝟙 ReidemeisterDiagram.positiveStrand.complex :=
  Cx.single_homotopic_eq (by
    simpa only [signed_hom_eq_identity, Category.comp_id] using
      (signedEquiv (P := P) (k := k)).inv_hom)

private theorem negate_twice {C : Type} {K L : Cx (FoamCat P k C)} (f : K ⟶ L) :
    Cx.smulMap (-1 : k) (Cx.smulMap (-1 : k) f) = f :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun i j => by
    simp only [Cx.smulMap, neg_one_smul, neg_neg])

/-- The actual reversed unnormalized clip has the same sign −1 as the forward clip.
Both inverse maps are constructed by reversing the elementary maps and cylinders. -/
theorem raw_inv_eq_minus_identity : (rawEquiv (P := P) (k := k)).inv =
    Cx.smulMap (-1 : k) (𝟙 ReidemeisterDiagram.positiveStrand.complex) :=
  (negate_twice rawEquiv.inv).symm.trans
    (congrArg (Cx.smulMap (-1 : k)) signed_inv_eq_identity)

/-- The local Hom certificate uses the original integral strand lattice,
with the actual quantum shift +1 at the MM7 endpoints. -/
def integralSimple [CharZero R] :
    Cx.SimpleLocalHom (k := ℤ)
      (ReidemeisterDiagram.positiveStrand (P := P) (k := ℤ)).complex
      ReidemeisterDiagram.positiveStrand.complex :=
  FoamCat.curlStrandSimple 1 0 Int.cast_injective

/-- Positive identity is the generator of this integral Hom line. -/
theorem integralSimple_generator [CharZero R] :
    (integralSimple (P := P)).generator =
      𝟙 (ReidemeisterDiagram.positiveStrand (P := P) (k := ℤ)).complex :=
  FoamCat.identitySimple_generator _ (FoamCat.curlStrand_scalar 1) Int.cast_injective 0

private theorem smulMap_one {C : Type} {K L : Cx (FoamCat P k C)} (f : K ⟶ L) :
    Cx.smulMap (1 : k) f = f :=
  Cx.hom_ext (Mat_.hom_ext _ _ fun i j => by simp only [Cx.smulMap, one_smul])

/-- The stationary strand has coordinate +1 in the integral local Hom. -/
theorem integral_identity_coefficient [CharZero R] :
    (integralSimple (P := P)).coefficient
      (𝟙 (ReidemeisterDiagram.positiveStrand (P := P) (k := ℤ)).complex) = 1 := by
  simpa only [integralSimple_generator, smulMap_one] using
    (integralSimple (P := P)).coefficient_smul 1

/-- Both completed time directions have coordinate +1 on the original
integral strand Hom line, with no generic-fibre rank assumption. -/
theorem integral_coefficients [CharZero R] :
    (integralSimple (P := P)).coefficient (signedEquiv (P := P) (k := ℤ)).hom = 1 ∧
      (integralSimple (P := P)).coefficient (signedEquiv (P := P) (k := ℤ)).inv = 1 := by
  simp only [signed_hom_eq_identity, signed_inv_eq_identity, integral_identity_coefficient,
    and_self]

/-- Before the completion correction, both time directions have integral
coordinate −1. This retains the sign detected by the original MM7 calculation. -/
theorem integral_raw_coefficients [CharZero R] :
    (integralSimple (P := P)).coefficient (rawEquiv (P := P) (k := ℤ)).hom = -1 ∧
      (integralSimple (P := P)).coefficient (rawEquiv (P := P) (k := ℤ)).inv = -1 := by
  simpa only [rawEquiv_hom, moving_eq_minus_identity, raw_inv_eq_minus_identity,
    integralSimple_generator] using
      And.intro ((integralSimple (P := P)).coefficient_smul (-1))
        ((integralSimple (P := P)).coefficient_smul (-1))

/-- The two time directions of the specified signed MM7 clip are
chain-homotopic to the stationary strand movie (F l.1272–1283). -/
theorem comparison :
    Cx.Homotopic (signedEquiv (P := P) (k := k)).hom
        (𝟙 ReidemeisterDiagram.positiveStrand.complex) ∧
      Cx.Homotopic (signedEquiv (P := P) (k := k)).inv
        (𝟙 ReidemeisterDiagram.positiveStrand.complex) :=
  ⟨.of_eq signed_hom_eq_identity, .of_eq signed_inv_eq_identity⟩

/-- Both signed comparisons remain exact after arbitrary presented exterior
insertion and every common quantum shift (F l.1274–1275, 1282–1283). -/
theorem framed_inContext {C : Type} (H : DiagramContext P k Unit C) (n : ℤ) :
    (FoamCat.shiftCx n).map (H.map (signedEquiv (P := P) (k := k)).hom) =
        𝟙 ((FoamCat.shiftCx n).obj
          (H.plug ReidemeisterDiagram.positiveStrand).complex) ∧
      (FoamCat.shiftCx n).map (H.map (signedEquiv (P := P) (k := k)).inv) =
        𝟙 ((FoamCat.shiftCx n).obj
          (H.plug ReidemeisterDiagram.positiveStrand).complex) := by
  simp only [signed_hom_eq_identity, signed_inv_eq_identity, DiagramContext.map_id,
    CategoryTheory.Functor.map_id, and_self]

end ExoticS4.Gl2.Tangle.MovieMove.MM7
