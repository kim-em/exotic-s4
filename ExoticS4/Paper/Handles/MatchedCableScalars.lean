module

public import ExoticS4.Lib.ArcGroup.ArcTranslation
public import ExoticS4.Paper.Handles.CableLegs
public import ExoticS4.Paper.Handles.MatchedArcs

/-!
# Cable-leg scalars on the matched arc chart

The two ordered leg series read polygons 0 and 2. Their joint ordinary tests
are pulled back before passage to the matched arc ring. The regular matched
module then restricts along the graded map of the joint leg ring
(X l.6076–6089, 6417–6432).
-/

@[expose] public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open MvPolynomial
open scoped PowerSeries

variable {k : Type} [CommRing k]

/-- The two matched polygon coordinates in cable-strip order
(X l.605, 6088–6089, 6138–6139). -/
def cableCoordinate (i : Fin 2) : Coordinate := .inr (![0, 2] i)

/-- Include the pullbacks of all joint cable ordinary tests among the ordinary
tests of the chart (X l.6042–6052, 6076–6089). -/
def cableTests (legTests : Set (MvPolynomial (Fin 2) k))
    (tests : Set (MvPolynomial Coordinate k)) : Set (MvPolynomial Coordinate k) :=
  tests ∪ rename cableCoordinate '' legTests

variable (a : ActiveData k) (legTests : Set (MvPolynomial (Fin 2) k))
  (tests : Set (MvPolynomial Coordinate k)) (final : Bool)

/-- The matched arc presentation including the marked leg denominators
(X l.6076–6089). -/
abbrev cableChart := presentation a (cableTests legTests tests) final

/-- The marked chart considered as its own universal point, restricted to the
two cable coordinates and their ordinary-test inverses (X l.6076–6089). -/
def cablePoint : (CableLegs.presentation legTests).Point
    (Ring a (cableTests legTests tests) final) := by
  let Q := cableChart a legTests tests final
  let point := ArcPresentation.Point.ofHom Q (AlgHom.id k Q.Ring)
  let pullTest (f : legTests) : Q.ordinary := ⟨rename cableCoordinate f.val,
    Or.inl (Or.inr ⟨f.val, f.property, rfl⟩)⟩
  refine ⟨point.val ∘ cableCoordinate, fun f => False.elim f.property,
    fun f => point.ordinaryInv (pullTest f), ?_,
    fun f => False.elim f.property, fun f => False.elim f.property⟩
  intro f
  rw [← aeval_rename]
  exact point.ordinary_inv (pullTest f)

/-- On the ordinary and final matched charts the complete leg ring acts by
scalar substitution, including its joint fractions (X l.6426–6429). -/
def cableToMatched :
    CableLegs.Ring legTests →ₐ[k] Ring a (cableTests legTests tests) final :=
  (cablePoint a legTests tests final).eval _

/-- The substitution reads precisely the order of the marked bank
(X l.6076–6089, 6426–6432). -/
theorem cableToMatched_coeff (i : Fin 2) (n : ℕ) :
    cableToMatched a legTests tests final (CableLegs.coeff legTests i n) =
      cableCoeff a (cableTests legTests tests) final i n := by
  rw [cableToMatched, CableLegs.coeff, ArcPresentation.Point.eval_read]
  simp [cablePoint, cableCoeff, polygonCoeff, polygon, cableCoordinate,
    ArcPresentation.Point.ofHom, ArcPresentation.read, ArcPresentation.coeff,
    ArcPresentation.series]

/-- The total arc derivative intertwines the ordered cable action on both
matched opens, including joint ordinary fractions (X l.6423, 6431–6432). -/
theorem cableToMatched_derivative (x : CableLegs.Ring legTests) :
    cableToMatched a legTests tests final ((CableLegs.presentation legTests).derivative x) =
      (cableChart a legTests tests final).derivative (cableToMatched a legTests tests final x) :=
  (CableLegs.presentation legTests).derivative_natural (cableChart a legTests tests final)
    cableCoordinate (cableToMatched a legTests tests final)
    (cableToMatched_coeff a legTests tests final) x

/-- The leg substitution preserves order, including ordinary inverses
(X l.6042–6052, 6072–6089). -/
theorem cableToMatched_homogeneous (n : ℤ) :
    (CableLegs.presentation legTests).homogeneousPart n ≤
      ((cableChart a legTests tests final).homogeneousPart n).comap
        (cableToMatched a legTests tests final).toLinearMap := by
  intro x hx
  change (cablePoint a legTests tests final).eval (CableLegs.presentation legTests) x ∈
    (cableChart a legTests tests final).homogeneousPart n
  refine ArcPresentation.Point.eval_homogeneous _ _ _ ?_ hx
  rintro (⟨i, n⟩ | (f | f))
  · exact Submodule.mem_map.mpr ⟨X (.inl (cableCoordinate i, n)),
      isWeightedHomogeneous_X _ _ _, by
        simp [cablePoint, ArcPresentation.Point.evalVar, ArcPresentation.Point.ofHom]⟩
  · exact Submodule.mem_map.mpr ⟨X (.inr (.inl ⟨rename cableCoordinate f.val,
      Or.inl (Or.inr ⟨f.val, f.property, rfl⟩)⟩)),
      isWeightedHomogeneous_X _ _ _, rfl⟩
  · exact False.elim f.property

/-- The diagonal dg algebra of the actual ordinary or final matched arc ring
(X l.6072–6074, 6428–6432). -/
abbrev cableScalarCategory : DGCat k :=
  @DGCat.ofOrderGradedAlgebra k (Ring a (cableTests legTests tests) final) _ _ _
    (cableChart a legTests tests final).homogeneousPart
    (cableChart a legTests tests final).gradedAlgebra

/-- The graded map that acts on the length-zero matched scalar coefficient
(X l.6426–6432). -/
def cableScalarFunctor : DGCat.DGFunctor (CableLegs.category legTests)
    (cableScalarCategory a legTests tests final) :=
  @DGCat.ofOrderGradedAlgHom k _ _ _ _ (CableLegs.presentation legTests).homogeneousPart
    (CableLegs.presentation legTests).gradedAlgebra _ _ _
    (cableChart a legTests tests final).homogeneousPart
    (cableChart a legTests tests final).gradedAlgebra
    (cableToMatched a legTests tests final) (cableToMatched_homogeneous a legTests tests final)

/-- The regular matched ring as right module over the same graded cable
coefficients as the cable vacuum (X l.6426–6432, 6447–6451). -/
abbrev cableScalarModule : (CableLegs.category legTests).RightModule :=
  (cableScalarFunctor a legTests tests final).restrictRight
    ((cableScalarCategory a legTests tests final).coyoneda ())

/-- Right multiplication by a leg jet reads the corresponding polygon coefficient
(X l.6082–6089, 6426–6432). -/
theorem cableScalarModule_act_coeff (x : Ring a (cableTests legTests tests) final)
    (i : Fin 2) (n : ℕ) :
    (cableScalarModule a legTests tests final).actR () () x (CableLegs.coeff legTests i n) =
      x * cableCoeff a (cableTests legTests tests) final i n := by
  change x * cableToMatched a legTests tests final (CableLegs.coeff legTests i n) = _
  rw [cableToMatched_coeff]

/-- The derivative on the matched chart satisfies the connection rule for the
cable module, including for fractions in either leg (X l.6423, 6429–6432). -/
theorem cableScalarModule_derivative_act (x : Ring a (cableTests legTests tests) final)
    (y : CableLegs.Ring legTests) :
    (cableChart a legTests tests final).derivative
        ((cableScalarModule a legTests tests final).actR () () x y) =
      (cableScalarModule a legTests tests final).actR () ()
          ((cableChart a legTests tests final).derivative x) y +
        (cableScalarModule a legTests tests final).actR () () x
          ((CableLegs.presentation legTests).derivative y) := by
  let f := cableToMatched a legTests tests final
  let d := (cableChart a legTests tests final).derivative
  change d (x * f y) = d x * f y + x * f ((CableLegs.presentation legTests).derivative y)
  rw [cableToMatched_derivative, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The chart module is supported in diagonal degree zero
(X l.6090–6093, 6428–6432). -/
theorem cableScalarModule_cohGE : (cableScalarModule a legTests tests final).CohGE 0 :=
  fun _ => GComplex.ofOrderGrading_cohGE (cableChart a legTests tests final).homogeneousPart
    (cableChart a legTests tests final).homogeneousPart_isInternal

/-- The class of a matched scalar in the actual restricted module
(X l.6447–6451). -/
def cableScalarClass : Ring a (cableTests legTests tests) final →ₗ[k]
    ((cableScalarModule a legTests tests final).obj ()).H :=
  GComplex.ofOrderGradingClass (cableChart a legTests tests final).homogeneousPart
    (cableChart a legTests tests final).homogeneousPart_isInternal

theorem cableScalarClass_injective :
    Function.Injective (cableScalarClass a legTests tests final) :=
  GComplex.ofOrderGradingClass_injective (cableChart a legTests tests final).homogeneousPart
    (cableChart a legTests tests final).homogeneousPart_isInternal

theorem cableScalarClass_mem (x : Ring a (cableTests legTests tests) final) :
    cableScalarClass a legTests tests final x ∈
      ((cableScalarModule a legTests tests final).obj ()).Hδ 0 :=
  GComplex.ofOrderGradingClass_mem (cableChart a legTests tests final).homogeneousPart
    (cableChart a legTests tests final).homogeneousPart_isInternal x

end ExoticS4.Handles.MatchedArcs
