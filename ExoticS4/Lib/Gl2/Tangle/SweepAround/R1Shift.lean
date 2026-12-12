/- The R1 dot comparison as a map of diagram complexes (MWW Lemma 3.9, lines 518–534). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R1Dots
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Beside

/-!
# The R1 dot comparison between diagrams

The dot comparison of `R1Dots.lean` ends at the negative curl with its quantum shift raised by
`2`. That complex is the complex of the negative curl drawn on the shifted web, so the comparison
is a map of diagram complexes and can be placed in any context. The shifted and unshifted strands
and curls are matched, since matches forget the quantum shifts. In these coordinates the negative
R1 insertion is the positive insertion followed by the dot comparison (MWW Lemma 3.9, lines
518–534).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory MovieTool FoamCat ReidemeisterDiagram
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- The negative curl on the web with quantum shift raised by `2`. -/
def negativeCurlTwo : Diagram P k Unit :=
  .close curlEmb (.negative (shiftObj twoArcs 2) false true Bool.false_ne_true)

/-- The complex of the shifted negative curl is the shifted complex of the negative curl. -/
def negativeCurlTwoRecut :
    CubeRecut (negativeCurlTwo (P := P) (k := k)).complex ((shiftCx 2).obj negCurl) where
  vertex := Equiv.refl _
  term i := .identify (by cases i <;> rfl)
  degree i := by cases i <;> rfl
  edge i j := by
    cases i <;> cases j <;> exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The dot comparison, ending at the shifted negative curl. -/
def dotComparison : (positiveCurl (P := P) (k := k)).complex ⟶ negativeCurlTwo.complex :=
  r1DotComparison ≫ negativeCurlTwoRecut.iso.inv

/-- The strands after positive and negative curl removal are matched. -/
def strandShift : (positiveStrand (P := P) (k := k)).Match negativeStrand :=
  ⟨Equiv.refl _, fun _ => ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩⟩

/-- The shifted and unshifted negative curls are matched. -/
def curlShift : (negativeCurlTwo (P := P) (k := k)).Match negativeCurl :=
  ⟨Equiv.refl _, fun i => match i with
    | false => ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩
    | true => ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩⟩

/-- The negative R1 insertion is the positive insertion followed by the dot comparison, in
matched coordinates (MWW Lemma 3.9, lines 518–534). -/
theorem negativeInclusion_sameEntries :
    SameEntries strandShift curlShift
      ((positiveCurlInclusion : (positiveStrand (P := P) (k := k)).complex ⟶ positiveCurl.complex)
        ≫ dotComparison).f
      (negativeCurlInclusion : (negativeStrand (P := P) (k := k)).complex ⟶
        negativeCurl.complex).f := by
  have e : (positiveCurlInclusion : (positiveStrand (P := P) (k := k)).complex ⟶
      positiveCurl.complex) ≫ dotComparison =
      (shiftCx 2).map negativeCurlInclusion ≫ negativeCurlTwoRecut.iso.inv := by
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ negativeCurlTwoRecut.iso.inv) positiveInclusion_dotComparison)
  rw [e]
  refine funext fun u => funext fun b => ?_
  cases b <;> refine Subtype.ext (funext fun σ => funext fun τ => ?_)
  · change _ = ((((shiftCx 2).map negativeCurlInclusion).f ≫ negativeCurlTwoRecut.inverse) u
      _).val σ τ
    erw [Mat_.comp_apply, Fintype.sum_bool]
    simp only [CubeRecut.inverse, negativeCurlTwoRecut, WebRecut.iso]
    erw [dite_eq_right (fun h => Bool.noConfusion h), dite_eq_left rfl, eqToHom_trans,
      eqToHom_refl, Category.comp_id, Limits.comp_zero, zero_add]
    all_goals rfl
  · change _ = ((((shiftCx 2).map negativeCurlInclusion).f ≫ negativeCurlTwoRecut.inverse) u
      _).val σ τ
    erw [Mat_.comp_apply, Fintype.sum_bool]
    simp only [CubeRecut.inverse, negativeCurlTwoRecut, WebRecut.iso]
    erw [dite_eq_left rfl, dite_eq_right (fun h => Bool.noConfusion h), eqToHom_trans,
      eqToHom_refl, Category.comp_id, Limits.comp_zero, add_zero]
    all_goals rfl

end ExoticS4.Gl2.Tangle.SweepAround
