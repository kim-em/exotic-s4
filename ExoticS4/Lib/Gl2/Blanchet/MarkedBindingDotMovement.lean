module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedBindingRepresentatives
public import ExoticS4.Lib.Gl2.Blanchet.WebBindingDotMovement

/-!
# Dot movement in a marked sewing context

The dot added on an original facet becomes a dot on its actual sewn
component. The two sides of an original interval or circular binding
then satisfy BHPW (2.8) in either argument of the whole-web closure
pairing (l.478–487, 500–502, 597–627, 728–767).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet.MarkedWebSewing

open WebPrefoam.MarkedBoundary

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)

/-- The two ordered blue binding sides (BHPW l.478–487). -/
local instance : Fintype (FacetSide false) := Fintype.ofFinite _
/-- The input has finitely many marked blue boundary pieces (BHPW l.616–620). -/
local instance : Fintype (Segment F false (D.sewing false).circleLeft
    (D.sewing false).marksLeft) := Fintype.ofFinite _
/-- The exterior has finitely many marked blue boundary pieces (BHPW l.616–620). -/
local instance : Fintype (Segment G false (D.sewing false).circleRight
    (D.sewing false).marksRight) := Fintype.ofFinite _

/-- Replace the first input's dot decoration in the actual marked
sewing. The original Euler characteristics and cyclically incident
facets determine the geometry of the sewn prefoam (BHPW l.478–487,
500–502, 597–627). -/
def sewWithLeftDots (dots : (F.surface false).Component → ℕ) : WebPrefoam D.outputWeb :=
  { D.webPrefoam h with
    dots := PartialSewing.facetSum (D.sewing false).leftPiece (D.sewing false).rightPiece
      (D.sewing false).leftSurface (D.sewing false).rightSurface dots G.dots }

/-- The original decoration gives the actual marked sewing
(BHPW l.458–464, 597–627). -/
@[simp] theorem sewWithLeftDots_original :
    D.sewWithLeftDots h F.dots = D.webPrefoam h := rfl

/-- A dot on the first input contributes exactly once on its
connected output facet. The exterior dots retain their original
contributions (BHPW l.500–502, 597–627, 762–767). -/
theorem sewWithLeftDots_addDot_dots (dots : (F.surface false).Component → ℕ)
    (K : (F.surface false).Component) :
    (D.sewWithLeftDots h ((F.surface false).addDot dots K)).dots =
      ((D.sewWithLeftDots h dots).addDot ((D.sewing false).facetClass (.inl K))).dots := by
  classical
  funext L
  let facet := (D.sewing false).facetClass
  let combinedDots := Sum.elim dots G.dots
  let sewnDots := (D.sewWithLeftDots h dots).dots
  change (∑ x : {x // facet x = L},
      Sum.elim (Function.update dots K (dots K + 1)) G.dots x.val) =
    Function.update sewnDots (facet (.inl K)) (sewnDots (facet (.inl K)) + 1) L
  have hd : Sum.elim (Function.update dots K (dots K + 1)) G.dots =
      @Function.update _ (fun _ => ℕ) (fun a b => Classical.propDecidable (a = b))
        combinedDots (.inl K) (combinedDots (.inl K) + 1) := by
    funext x
    cases x <;> simp [combinedDots, Function.update_apply]
  rw [hd]
  refine (FacetSurface.sum_fiber_update facet combinedDots (.inl K) L).trans ?_
  by_cases he : facet (.inl K) = L
  · subst L
    rw [ite_eq_left rfl, Function.update_self]
    rfl
  · rw [ite_eq_right he, Function.update_of_ne (Ne.symm he), add_zero]
    rfl

/-- Decorating the first input gives the same prefoam as decorating its
image facet after sewing (BHPW l.500–502, 597–627). -/
theorem sewWithLeftDots_addDot (dots : (F.surface false).Component → ℕ)
    (K : (F.surface false).Component) :
    D.sewWithLeftDots h ((F.surface false).addDot dots K) =
      (D.sewWithLeftDots h dots).addDot ((D.sewing false).facetClass (.inl K)) :=
  congrArg (fun dots : (D.sewing false).Facet → ℕ => { D.webPrefoam h with dots := dots })
    (D.sewWithLeftDots_addDot_dots h dots K)

variable (H : WebPrefoam D.outputWeb) (hH : (D.webPrefoam h).BlueCornersCompatible H)

/-- Changing the first input's dots retains the same closed binding
classes, with the same original interval and circle representatives
(BHPW l.478–487, 500–502, 597–627). -/
def closedBindingEquivWithLeftDots (dots : (F.surface false).Component → ℕ) :
    ((D.sewWithLeftDots h dots).closedWebComposite H hH).Binding ≃
      ((D.webPrefoam h).closedWebComposite H hH).Binding :=
  ((D.sewWithLeftDots h dots).closedBindingNormalization H hH).trans
    ((D.webPrefoam h).closedBindingNormalization H hH).symm

/-- The blue cut facets in the two closures have the same Euler
characteristics (BHPW l.500–502, 525–530, 597–627). -/
theorem sewWithLeftDots_closedBlueEuler (dots : (F.surface false).Component → ℕ)
    (K : ((D.webPrefoam h).closedWebComposite H hH).blue.Component) :
    ((D.sewWithLeftDots h dots).closedWebComposite H hH).blue.toNilPreFoam.eulerChar K =
      ((D.webPrefoam h).closedWebComposite H hH).blue.toNilPreFoam.eulerChar K :=
  ((D.sewWithLeftDots h dots).closedWebComposite_blue_eulerChar H hH K).trans
    ((D.webPrefoam h).closedWebComposite_blue_eulerChar H hH K).symm

/-- The same componentwise Euler comparison holds on the red facets
(BHPW l.458–487, 597–627). -/
theorem sewWithLeftDots_closedRedEuler (dots : (F.surface false).Component → ℕ)
    (K : ((D.webPrefoam h).closedWebComposite H hH).red.Component) :
    ((D.sewWithLeftDots h dots).closedWebComposite H hH).red.toNilPreFoam.eulerChar K =
      ((D.webPrefoam h).closedWebComposite H hH).red.toNilPreFoam.eulerChar K :=
  ((D.sewWithLeftDots h dots).closedWebComposite_red_eulerChar H hH K).trans
    ((D.webPrefoam h).closedWebComposite_red_eulerChar H hH K).symm

/-- Each original binding has the same closed class with either dot
decoration (BHPW l.478–487, 500–502, 597–627). -/
theorem closedBindingEquivWithLeftDots_class (dots : (F.surface false).Component → ℕ)
    (x : (D.webPrefoam h).AllBinding ⊕ H.AllBinding) :
    D.closedBindingEquivWithLeftDots h H hH dots
      ((D.sewWithLeftDots h dots).closedBindingClass H hH x) =
      (D.webPrefoam h).closedBindingClass H hH x := by
  simp only [closedBindingEquivWithLeftDots, WebPrefoam.closedBindingClass,
    Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The comparison preserves both ordered blue slots and the red
slot at each closed binding (BHPW Figure 1, l.478–487, 597–627). -/
theorem sewWithLeftDots_closedAttachment (dots : (F.surface false).Component → ℕ)
    (red : Bool) (s : FacetSide red)
    (b : ((D.sewWithLeftDots h dots).closedWebComposite H hH).Binding) :
    ((D.sewWithLeftDots h dots).closedCutSurface H hH red).boundary (.inl (b, s)) =
      ((D.webPrefoam h).closedCutSurface H hH red).boundary
        (.inl (D.closedBindingEquivWithLeftDots h H hH dots b, s)) := by
  obtain ⟨x, rfl⟩ := (D.sewWithLeftDots h dots).closedBindingClass_surjective H hH b
  rw [D.closedBindingEquivWithLeftDots_class h H hH dots]
  exact ((D.sewWithLeftDots h dots).closedBindingClass_attachment H hH red s x).trans
    ((D.webPrefoam h).closedBindingClass_attachment H hH red s x).symm

variable (R : Type*) [CommRing R]

/-- The dot-moving relation on the original binding, placed in the
actual marked exterior using the sewn dot sums (BHPW l.500–502, 597–627). -/
def contextualBindingDotRelation (b : F.AllBinding) : (D.webPrefoam h).WebCombinations R :=
  Finsupp.single
      ⟨D.sewWithLeftDots h (F.addDot (F.allBindingFacet false (0 : Fin 2) b)).dots,
        fun _ _ => rfl⟩ 1 +
    Finsupp.single
      ⟨D.sewWithLeftDots h (F.addDot (F.allBindingFacet false (1 : Fin 2) b)).dots,
        fun _ _ => rfl⟩ 1 -
      (MvPolynomial.X 0 : Coeff R) • Finsupp.single ⟨D.webPrefoam h, fun _ _ => rfl⟩ 1

/-- The actual contextual relation is the dot-moving relation on the
image binding, including its prescribed positive and negative blue
facets (BHPW l.478–487, 500–502, 597–627, 762–767). -/
theorem contextualBindingDotRelation_eq (b : F.AllBinding) :
    D.contextualBindingDotRelation h R b =
      (D.webPrefoam h).bindingDotRelation R ⟨D.webPrefoam h, fun _ _ => rfl⟩
        (D.allBindingClass h (.inl b)) := by
  simp only [contextualBindingDotRelation, WebPrefoam.bindingDotRelation,
    WebPrefoam.compatibleAddDot, D.allBindingFacet_class h, Sum.elim_inl,
    show ∀ K : (F.surface false).Component,
      (F.addDot K).dots = (F.surface false).addDot F.dots K from fun _ => rfl,
    D.sewWithLeftDots_addDot h, sewWithLeftDots_original]

/-- The contextual relation vanishes in both radicals of the actual
output, against arbitrary closing prefoams. The original binding may
be an interval or circle and can become a circle in the open sewing
(BHPW l.500–502, 597–627, 728–767). -/
theorem contextualBindingDotRelation_mem_radicals (b : F.AllBinding) :
    D.contextualBindingDotRelation h R b ∈
      (D.webPrefoam h).webRadical R ⊓ (D.webPrefoam h).webClosingRadical R :=
  (D.contextualBindingDotRelation_eq h R b).symm ▸
    (D.webPrefoam h).bindingDotRelation_mem_radicals R ⟨D.webPrefoam h, fun _ _ => rfl⟩
      (D.allBindingClass h (.inl b))

/-- The three dot reductions are formed by adding dots to the first
input before computing the sewn dot sums (BHPW l.500–502, 597–627). -/
def contextualDotReduction (dots : (F.surface false).Component → ℕ)
    (K : (F.surface false).Component) : (D.webPrefoam h).WebCombinations R :=
  let oneDot := (F.surface false).addDot dots K
  let twoDots := (F.surface false).addDot oneDot K
  Finsupp.single ⟨D.sewWithLeftDots h twoDots, fun _ _ => rfl⟩ 1 -
    (MvPolynomial.X 0 : Coeff R) • Finsupp.single
      ⟨D.sewWithLeftDots h oneDot, fun _ _ => rfl⟩ 1 +
    (MvPolynomial.X 1 : Coeff R) • Finsupp.single
      ⟨D.sewWithLeftDots h dots, fun _ _ => rfl⟩ 1

/-- Dot reduction applies on the actual sewn facet, retaining every
dot already present there from the exterior (BHPW l.500–502,
597–627, 759–767). -/
theorem contextualDotReduction_eq (dots : (F.surface false).Component → ℕ)
    (K : (F.surface false).Component) :
    D.contextualDotReduction h R dots K =
      (D.webPrefoam h).dotRelation R ⟨D.sewWithLeftDots h dots, fun _ _ => rfl⟩
        ((D.sewing false).facetClass (.inl K))
        ((D.sewWithLeftDots h dots).dots ((D.sewing false).facetClass (.inl K))) := by
  simp only [contextualDotReduction, sewWithLeftDots_addDot]
  simp only [WebPrefoam.dotRelation, WebPrefoam.dotAt, WebPrefoam.withBlueDots,
    WebPrefoam.addDot]
  simp only [D.sewWithLeftDots_addDot_dots h dots K]
  simp only [WebPrefoam.addDot, FacetSurface.addDot, Function.update_self,
    Function.update_idem, Function.update_eq_self]
  rfl

/-- The contextual dot reduction vanishes in each argument of the
actual closure pairing (BHPW l.500–502, 597–627, 728–767). -/
theorem contextualDotReduction_mem_radicals (dots : (F.surface false).Component → ℕ)
    (K : (F.surface false).Component) :
    D.contextualDotReduction h R dots K ∈
      (D.webPrefoam h).webRadical R ⊓ (D.webPrefoam h).webClosingRadical R := by
  rw [D.contextualDotReduction_eq h R dots K]
  exact ⟨(D.webPrefoam h).dotRelation_mem_webRadical R _ _ _,
    (D.webPrefoam h).dotRelation_mem_webClosingRadical R _ _ _⟩

end ExoticS4.Gl2.Blanchet.MarkedWebSewing
