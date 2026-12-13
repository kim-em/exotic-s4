module

public import ExoticS4.Lib.Gl2.Blanchet.SeparatingNeck

/-!
# Separating neck relations in both evaluation radicals

The neck replacements retain all cut-boundary circles, ordered interval
bindings and internal circular bindings of the surrounding prefoam.
The blue relation has both dot placements and the equivariant correction;
the red relation has coefficient `-1` (BHPW (2.7), l.496–498).
They vanish against arbitrary compatible whole-boundary closures in both
arguments. This is part of the forward inclusion in l.757–779, not the
embedded presentation or its reverse kernel inclusion.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

open SeparatingNeck

variable {W : BicoloredWeb} (P : WebPrefoam W) (R : Type*) [CommRing R]

/-- Replace the blue cut surface, retaining the red surface and every
ordered binding and corner (BHPW l.458–487, 496–498, 730–747). -/
abbrev withBlueSurface (F : P.CompatiblePrefoam)
    (S : FacetSurface ((F.val.corners false).Boundary F.val.BindingCircle))
    (d : S.Component → ℕ) : P.CompatiblePrefoam :=
  ⟨{ F.val with
      surface red := match red with
        | false => S
        | true => F.val.surface true
      dots := d }, F.property⟩

/-- The cut side of a separating blue neck. Two distinct facets are
`none` and `some v`; all old boundary attachments are specified by `b`
(BHPW (2.7), l.496–498, l.775–779). -/
abbrev blueNeckCut (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
    (g d : Option C → ℕ)
    (b : (F.val.corners false).Boundary F.val.BindingCircle → Option C) :
    P.CompatiblePrefoam :=
  P.withBlueSurface F (cutSurface g b) d

/-- Join the two blue facet interiors, adding their genera and dots.
No boundary circle or ordered binding is changed
(BHPW (2.7), l.496–498, (2.23), l.730–747). -/
abbrev blueNeckJoined (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
    (v : C) (g d : Option C → ℕ)
    (b : (F.val.corners false).Boundary F.val.BindingCircle → Option C) :
    P.CompatiblePrefoam :=
  P.withBlueSurface F (joinedSurface v g b) (joinNat v d)

open Classical in
/-- Separating blue neck cutting before any original internal binding
is contracted (BHPW l.496–498, 730–747). -/
theorem cutState_blueNeck (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
    (v : C) (g d : Option C → ℕ)
    (b : (F.val.corners false).Boundary F.val.BindingCircle → Option C) :
    cutState R (P.blueNeckJoined F v g d b).val =
      cutState R (P.blueNeckCut F g (addDot d none) b).val +
      cutState R (P.blueNeckCut F g (addDot d (some v)) b).val -
      (MvPolynomial.X 0 : Coeff R) • cutState R (P.blueNeckCut F g d b).val := by
  ext1 i
  simpa only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    cutState_apply, blueNeckCut, blueNeckJoined, withBlueSurface, mul_add, mul_sub,
    mul_left_comm] using
      congrArg ((F.val.surface true).redState R * ·) (blueState_neck R v g d b i)

/-- Separating blue neck cutting retains every original internal
circular binding and its ordered blue sides (BHPW l.496–498, 730–747). -/
theorem boundaryState_blueNeck (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
    (v : C) (g d : Option C → ℕ)
    (b : (F.val.corners false).Boundary F.val.BindingCircle → Option C) :
    boundaryState R (P.blueNeckJoined F v g d b).val =
      boundaryState R (P.blueNeckCut F g (addDot d none) b).val +
      boundaryState R (P.blueNeckCut F g (addDot d (some v)) b).val -
      (MvPolynomial.X 0 : Coeff R) • boundaryState R (P.blueNeckCut F g d b).val := by
  simpa only [boundaryState, map_add, map_sub, map_smul] using
    congrArg ((WebCutBoundary.ofPrefoam F.val).contractCircularBindings R)
      (P.cutState_blueNeck R F v g d b)

/-- The formal disk expansions satisfy separating blue neck cutting
with every original circular binding contracted (BHPW l.496–498, 775–779). -/
theorem boundaryDiskExpansion_blueNeck (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
    (v : C) (g d : Option C → ℕ)
    (b : (F.val.corners false).Boundary F.val.BindingCircle → Option C) :
    P.boundaryDiskExpansion R (P.blueNeckJoined F v g d b) =
      P.boundaryDiskExpansion R (P.blueNeckCut F g (addDot d none) b) +
      P.boundaryDiskExpansion R (P.blueNeckCut F g (addDot d (some v)) b) -
      (MvPolynomial.X 0 : Coeff R) • P.boundaryDiskExpansion R (P.blueNeckCut F g d b) := by
  simpa only [boundaryDiskExpansion, boundaryDiskMap, boundaryDisk,
    map_add, map_sub, map_smul] using
      congrArg (P.boundaryDiskMap R F) (P.boundaryState_blueNeck R F v g d b)

/-- The separating blue neck combination is defined by its actual
facet replacements, independently of evaluation (BHPW l.496–498). -/
def blueSeparatingRelation (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
    (v : C) (g d : Option C → ℕ)
    (b : (F.val.corners false).Boundary F.val.BindingCircle → Option C) :
    P.WebCombinations R :=
  Finsupp.single (P.blueNeckJoined F v g d b) 1 -
    Finsupp.single (P.blueNeckCut F g (addDot d none) b) 1 -
    Finsupp.single (P.blueNeckCut F g (addDot d (some v)) b) 1 +
    (MvPolynomial.X 0 : Coeff R) • Finsupp.single (P.blueNeckCut F g d b) 1

/-- The separating blue neck relation has zero explicit disk expansion
(BHPW l.496–498, 775–779). -/
theorem diskExpansion_blueSeparatingRelation (F : P.CompatiblePrefoam)
    {C : Type} [Fintype C] (v : C) (g d : Option C → ℕ)
    (b : (F.val.corners false).Boundary F.val.BindingCircle → Option C) :
    P.diskExpansion R (P.blueSeparatingRelation R F v g d b) = 0 := by
  simp only [blueSeparatingRelation, map_add, map_sub, map_smul,
    diskExpansion_single, one_smul, boundaryDiskExpansion_blueNeck]
  abel

/-- Separating blue neck cutting belongs to both whole-boundary
evaluation radicals (BHPW l.496–498, 757–779). -/
theorem blueSeparatingRelation_mem_radicals (F : P.CompatiblePrefoam)
    {C : Type} [Fintype C] (v : C) (g d : Option C → ℕ)
    (b : (F.val.corners false).Boundary F.val.BindingCircle → Option C) :
    P.blueSeparatingRelation R F v g d b ∈ P.webRadical R ⊓ P.webClosingRadical R :=
  ⟨P.mem_webRadical_of_diskExpansion_eq_zero R _
      (P.diskExpansion_blueSeparatingRelation R F v g d b),
    P.mem_webClosingRadical_of_diskExpansion_eq_zero R _
      (P.diskExpansion_blueSeparatingRelation R F v g d b)⟩

/-- Replace the red cut surface while retaining every blue facet, its
dots, and all ordered bindings and corners (BHPW l.496–498, 730–747). -/
abbrev withRedSurface (F : P.CompatiblePrefoam)
    (S : FacetSurface ((F.val.corners true).Boundary F.val.BindingCircle)) :
    P.CompatiblePrefoam :=
  ⟨{ F.val with
      surface red := match red with
        | false => F.val.surface false
        | true => S }, F.property⟩

/-- The two distinct red cut facets, with arbitrary original genera
and boundary attachments (BHPW (2.7), l.496–498). -/
abbrev redNeckCut (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
    (g : Option C → ℕ)
    (b : (F.val.corners true).Boundary F.val.BindingCircle → Option C) :
    P.CompatiblePrefoam :=
  P.withRedSurface F (cutSurface g b)

/-- Join two red facet interiors, adding genera and retaining every
old boundary circle (BHPW (2.7), l.496–498, (2.23), l.730–747). -/
abbrev redNeckJoined (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
    (v : C) (g : Option C → ℕ)
    (b : (F.val.corners true).Boundary F.val.BindingCircle → Option C) :
    P.CompatiblePrefoam :=
  P.withRedSurface F (joinedSurface v g b)

/-- Separating red neck cutting before contracting the original
circular bindings (BHPW l.496–498, 730–747). -/
theorem cutState_redNeck (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
    (v : C) (g : Option C → ℕ)
    (b : (F.val.corners true).Boundary F.val.BindingCircle → Option C) :
    cutState R (P.redNeckJoined F v g b).val =
      -cutState R (P.redNeckCut F g b).val := by
  ext1 i
  simpa only [Finsupp.neg_apply, cutState_apply, redNeckCut, redNeckJoined,
    withRedSurface, neg_mul] using
      congrArg (· * (F.val.surface false).blueState R F.val.dots i) (redState_neck R v g b)

/-- Red separating neck cutting retains every ordered original
circular-binding contraction (BHPW l.496–498, 730–747). -/
theorem boundaryState_redNeck (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
    (v : C) (g : Option C → ℕ)
    (b : (F.val.corners true).Boundary F.val.BindingCircle → Option C) :
    boundaryState R (P.redNeckJoined F v g b).val =
      -boundaryState R (P.redNeckCut F g b).val := by
  simpa only [boundaryState, map_neg] using
    congrArg ((WebCutBoundary.ofPrefoam F.val).contractCircularBindings R)
      (P.cutState_redNeck R F v g b)

/-- The formal disk expansions have the negative red separating
neck-cutting sign (BHPW l.496–498, 757–779). -/
theorem boundaryDiskExpansion_redNeck (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
    (v : C) (g : Option C → ℕ)
    (b : (F.val.corners true).Boundary F.val.BindingCircle → Option C) :
    P.boundaryDiskExpansion R (P.redNeckJoined F v g b) =
      -P.boundaryDiskExpansion R (P.redNeckCut F g b) := by
  simpa only [boundaryDiskExpansion, boundaryDiskMap, boundaryDisk, map_neg] using
    congrArg (P.boundaryDiskMap R F) (P.boundaryState_redNeck R F v g b)

/-- The red separating neck combination is defined by the two actual
facet replacements, independently of evaluation (BHPW l.496–498). -/
def redSeparatingRelation (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
    (v : C) (g : Option C → ℕ)
    (b : (F.val.corners true).Boundary F.val.BindingCircle → Option C) :
    P.WebCombinations R :=
  Finsupp.single (P.redNeckJoined F v g b) 1 + Finsupp.single (P.redNeckCut F g b) 1

/-- The red separating neck combination has zero explicit disk
expansion (BHPW l.496–498, 757–779). -/
theorem diskExpansion_redSeparatingRelation (F : P.CompatiblePrefoam)
    {C : Type} [Fintype C] (v : C) (g : Option C → ℕ)
    (b : (F.val.corners true).Boundary F.val.BindingCircle → Option C) :
    P.diskExpansion R (P.redSeparatingRelation R F v g b) = 0 := by
  simp only [redSeparatingRelation, map_add, diskExpansion_single, one_smul,
    boundaryDiskExpansion_redNeck, neg_add_cancel]

/-- Separating red neck cutting belongs to both whole-boundary
evaluation radicals (BHPW l.496–498, 757–779). -/
theorem redSeparatingRelation_mem_radicals (F : P.CompatiblePrefoam)
    {C : Type} [Fintype C] (v : C) (g : Option C → ℕ)
    (b : (F.val.corners true).Boundary F.val.BindingCircle → Option C) :
    P.redSeparatingRelation R F v g b ∈ P.webRadical R ⊓ P.webClosingRadical R :=
  ⟨P.mem_webRadical_of_diskExpansion_eq_zero R _
      (P.diskExpansion_redSeparatingRelation R F v g b),
    P.mem_webClosingRadical_of_diskExpansion_eq_zero R _
      (P.diskExpansion_redSeparatingRelation R F v g b)⟩

/-- The two separating neck families are specified by their actual
facet replacements (BHPW (2.7), l.496–498). -/
inductive SeparatingRelation : P.WebCombinations R → Prop
  | blue (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
      (v : C) (g d : Option C → ℕ)
      (b : (F.val.corners false).Boundary F.val.BindingCircle → Option C) :
      SeparatingRelation (P.blueSeparatingRelation R F v g d b)
  | red (F : P.CompatiblePrefoam) {C : Type} [Fintype C]
      (v : C) (g : Option C → ℕ)
      (b : (F.val.corners true).Boundary F.val.BindingCircle → Option C) :
      SeparatingRelation (P.redSeparatingRelation R F v g b)

/-- The span of separating blue and red neck relations. Embedded
compressing disks, relative isotopy and the remaining embedded local
relations are separate constructions (BHPW l.489–520, 757–779). -/
def separatingRelations : Submodule (Coeff R) (P.WebCombinations R) :=
  Submodule.span (Coeff R) {x | P.SeparatingRelation R x}

/-- All specified separating neck relations lie in both evaluation
radicals (BHPW l.496–498, 757–779). -/
theorem separatingRelations_le_radicals :
    P.separatingRelations R ≤ P.webRadical R ⊓ P.webClosingRadical R := by
  refine Submodule.span_le.mpr (fun x hx => ?_)
  cases hx with
  | blue F v g d b => exact P.blueSeparatingRelation_mem_radicals R F v g d b
  | red F v g b => exact P.redSeparatingRelation_mem_radicals R F v g b

/-- Dot reduction and both types of neck cutting together lie in both
evaluation radicals. This still asserts only the forward inclusion
for these abstract facet replacements (BHPW l.489–520, 757–779). -/
theorem facetRelations_sup_separatingRelations_le_radicals :
    P.facetRelations R ⊔ P.separatingRelations R ≤
      P.webRadical R ⊓ P.webClosingRadical R :=
  sup_le (P.facetRelations_le_radicals R) (P.separatingRelations_le_radicals R)

/-- Every linear combination of the specified dot and neck relations
vanishes against every compatible original linear combination in either
argument (BHPW l.496–502, 757–779). -/
theorem webClosurePairing_facetAndSeparatingRelations (x y : P.WebCombinations R)
    (hx : x ∈ P.facetRelations R ⊔ P.separatingRelations R) :
    P.webClosurePairing R x y = 0 ∧ P.webClosurePairing R y x = 0 :=
  ⟨LinearMap.congr_fun (P.facetRelations_sup_separatingRelations_le_radicals R hx).1 y,
    LinearMap.congr_fun (P.facetRelations_sup_separatingRelations_le_radicals R hx).2 y⟩

end ExoticS4.Gl2.Blanchet.WebPrefoam
