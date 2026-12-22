module

public import ExoticS4.Lib.Gl2.Blanchet.WebSeparatingNeck

/-!
# Sphere removal in arbitrary whole-boundary closures

Adjoining a closed genus-zero blue or red facet does not change any
binding or boundary attachment. Its independent Frobenius coefficient
gives the sphere relations of BHPW (2.6), l.489–494. The replacements
below are abstract prefoams. No ambient placement of a sphere is assumed.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra

namespace FacetSurface

variable {B : Type} [Fintype B] (S : FacetSurface B) (R : Type*) [CommRing R]

/-- Adjoin one closed component of genus `g`. Every original boundary
circle remains on its original component (BHPW l.489–498, 730–747). -/
abbrev withClosedComponent (g : ℕ) : FacetSurface B where
  Component := Option S.Component
  genus u := u.elim g S.genus
  boundary b := some (S.boundary b)

open Classical in
/-- Adjoining a closed blue component multiplies the original state by
its closed Frobenius trace, retaining arbitrary original genera, dots
and boundary circles (BHPW l.489–498, 730–747, 775–779). -/
theorem blueState_withClosedComponent (g d : ℕ) (dots : S.Component → ℕ)
    (i : B → Fin 2) :
    (S.withClosedComponent g).blueState R (fun u => u.elim d dots) i =
      blueTrace R (blueHandle R ^ g * RankTwo.x R ^ d) * S.blueState R dots i := by
  let : IsEmpty {t : B // some (S.boundary t) = (none : Option S.Component)} :=
    ⟨fun t => by cases t.property⟩
  simp only [blueState, withClosedComponent, Fintype.prod_option,
    Option.elim_none, Option.elim_some]
  apply congrArg₂ (· * ·)
  · simp [blueStateCoefficient]
  · refine Finset.prod_congr rfl (fun K _ => ?_)
    apply congrArg (fun z => blueTrace R (blueHandle R ^ S.genus K * RankTwo.x R ^ dots K * z))
    convert (Equiv.subtypeEquivRight (fun t : B =>
      show some (S.boundary t) = some K ↔ S.boundary t = K from
        ⟨Option.some.inj, congrArg some⟩)).prod_comp
          (fun t => blueDual R (i t.val)) using 1
    simp only [Equiv.subtypeEquivRight_apply]
    congr!

open Classical in
/-- A closed red component contributes its genus-dependent counit,
without changing any original facet or boundary circle
(BHPW (2.6)–(2.7), l.489–498, §2.5, l.710–714). -/
theorem redState_withClosedComponent (g : ℕ) :
    (S.withClosedComponent g).redState R = redStateCoefficient R g 0 * S.redState R := by
  simp [redState, withClosedComponent, Fintype.prod_option, boundaryCount]

end FacetSurface

namespace WebPrefoam

variable {W : BicoloredWeb} (P : WebPrefoam W) (R : Type*) [CommRing R]

/-- Adjoin a closed blue component, retaining every original facet,
dot and boundary attachment (BHPW l.489–498, 730–747). -/
abbrev withBlueClosedComponent (F : P.CompatiblePrefoam) (g d : ℕ) :
    P.CompatiblePrefoam :=
  P.withBlueSurface F ((F.val.surface false).withClosedComponent g)
    (fun u => u.elim d F.val.dots)

/-- Adjoin a closed red component, retaining every original cut facet,
blue dot and ordered binding (BHPW l.489–498, 730–747). -/
abbrev withRedClosedComponent (F : P.CompatiblePrefoam) (g : ℕ) :
    P.CompatiblePrefoam :=
  P.withRedSurface F ((F.val.surface true).withClosedComponent g)

/-- A disjoint closed blue component multiplies the full cut state by
its actual Frobenius coefficient (BHPW l.489–498, 730–747, 775–779). -/
theorem cutState_withBlueClosedComponent (F : P.CompatiblePrefoam) (g d : ℕ) :
    cutState R (P.withBlueClosedComponent F g d).val =
      blueTrace R (blueHandle R ^ g * RankTwo.x R ^ d) • cutState R F.val := by
  ext1 i
  simpa only [Finsupp.smul_apply, smul_eq_mul, cutState_apply,
    withBlueClosedComponent, withBlueSurface, mul_left_comm] using
      congrArg ((F.val.surface true).redState R * ·)
        ((F.val.surface false).blueState_withClosedComponent R g d F.val.dots i)

/-- A closed red component contributes its independent counit to the
full original cut state (BHPW l.489–498, 710–714, 730–747). -/
theorem cutState_withRedClosedComponent (F : P.CompatiblePrefoam) (g : ℕ) :
    cutState R (P.withRedClosedComponent F g).val =
      redStateCoefficient R g 0 • cutState R F.val := by
  ext1 i
  simpa only [Finsupp.smul_apply, smul_eq_mul, cutState_apply,
    withRedClosedComponent, withRedSurface, mul_assoc] using
      congrArg (· * (F.val.surface false).blueState R F.val.dots i)
        ((F.val.surface true).redState_withClosedComponent R g)

/-- Closed blue components retain all original ordered circular-binding
contractions (BHPW l.489–498, 730–747). -/
theorem boundaryState_withBlueClosedComponent (F : P.CompatiblePrefoam) (g d : ℕ) :
    boundaryState R (P.withBlueClosedComponent F g d).val =
      blueTrace R (blueHandle R ^ g * RankTwo.x R ^ d) • boundaryState R F.val := by
  simpa only [boundaryState, map_smul] using
    congrArg ((WebCutBoundary.ofPrefoam F.val).contractCircularBindings R)
      (P.cutState_withBlueClosedComponent R F g d)

/-- Closed red components retain all original ordered circular-binding
contractions (BHPW l.489–498, 730–747). -/
theorem boundaryState_withRedClosedComponent (F : P.CompatiblePrefoam) (g : ℕ) :
    boundaryState R (P.withRedClosedComponent F g).val =
      redStateCoefficient R g 0 • boundaryState R F.val := by
  simpa only [boundaryState, map_smul] using
    congrArg ((WebCutBoundary.ofPrefoam F.val).contractCircularBindings R)
      (P.cutState_withRedClosedComponent R F g)

/-- The disk expansion of an adjoined closed blue component is its
independent closed coefficient times the original expansion
(BHPW l.489–498, 730–747, 775–779). -/
theorem boundaryDiskExpansion_withBlueClosedComponent (F : P.CompatiblePrefoam) (g d : ℕ) :
    P.boundaryDiskExpansion R (P.withBlueClosedComponent F g d) =
      blueTrace R (blueHandle R ^ g * RankTwo.x R ^ d) • P.boundaryDiskExpansion R F := by
  simpa only [boundaryDiskExpansion, boundaryDiskMap, boundaryDisk, map_smul] using
    congrArg (P.boundaryDiskMap R F) (P.boundaryState_withBlueClosedComponent R F g d)

/-- The disk expansion of an adjoined closed red component is its
closed coefficient times the original expansion
(BHPW l.489–498, 730–747). -/
theorem boundaryDiskExpansion_withRedClosedComponent (F : P.CompatiblePrefoam) (g : ℕ) :
    P.boundaryDiskExpansion R (P.withRedClosedComponent F g) =
      redStateCoefficient R g 0 • P.boundaryDiskExpansion R F := by
  simpa only [boundaryDiskExpansion, boundaryDiskMap, boundaryDisk, map_smul] using
    congrArg (P.boundaryDiskMap R F) (P.boundaryState_withRedClosedComponent R F g)

/-- An undotted blue sphere has coefficient zero and a once-dotted
blue sphere has coefficient one in the actual disk expansion
(BHPW (2.6), l.489–494). -/
theorem boundaryDiskExpansion_blueSphere (F : P.CompatiblePrefoam) (d : Fin 2) :
    P.boundaryDiskExpansion R (P.withBlueClosedComponent F 0 d.val) =
      (d.val : Coeff R) • P.boundaryDiskExpansion R F := by
  fin_cases d <;> simp [boundaryDiskExpansion_withBlueClosedComponent,
    blueTrace, RankTwo.sphereTrace_apply, QuadraticAlgebra.im_one]

/-- A red sphere has coefficient minus one in the actual disk
expansion (BHPW (2.6), l.489–494). -/
theorem boundaryDiskExpansion_redSphere (F : P.CompatiblePrefoam) :
    P.boundaryDiskExpansion R (P.withRedClosedComponent F 0) =
      -P.boundaryDiskExpansion R F := by
  simp [boundaryDiskExpansion_withRedClosedComponent, redStateCoefficient]

/-- The blue sphere combination has explicit coefficients zero or one,
independently of the evaluator (BHPW (2.6), l.489–494). -/
def blueSphereRelation (F : P.CompatiblePrefoam) (d : Fin 2) : P.WebCombinations R :=
  Finsupp.single (P.withBlueClosedComponent F 0 d.val) 1 -
    (d.val : Coeff R) • Finsupp.single F 1

/-- The red sphere combination uses the explicit coefficient minus
one, independently of the evaluator (BHPW (2.6), l.489–494). -/
def redSphereRelation (F : P.CompatiblePrefoam) : P.WebCombinations R :=
  Finsupp.single (P.withRedClosedComponent F 0) 1 + Finsupp.single F 1

/-- Both blue sphere combinations have zero explicit disk expansion
(BHPW (2.6), l.489–494, l.757–779). -/
theorem diskExpansion_blueSphereRelation (F : P.CompatiblePrefoam) (d : Fin 2) :
    P.diskExpansion R (P.blueSphereRelation R F d) = 0 := by
  simp only [blueSphereRelation, map_sub, map_smul, diskExpansion_single, one_smul,
    boundaryDiskExpansion_blueSphere, sub_self]

/-- Red sphere removal has zero explicit disk expansion
(BHPW (2.6), l.489–494, l.757–779). -/
theorem diskExpansion_redSphereRelation (F : P.CompatiblePrefoam) :
    P.diskExpansion R (P.redSphereRelation R F) = 0 := by
  simp only [redSphereRelation, map_add, diskExpansion_single, one_smul,
    boundaryDiskExpansion_redSphere, neg_add_cancel]

/-- Blue sphere removal belongs to both evaluation radicals, with an
arbitrary original surrounding prefoam (BHPW l.489–494, 757–779). -/
theorem blueSphereRelation_mem_radicals (F : P.CompatiblePrefoam) (d : Fin 2) :
    P.blueSphereRelation R F d ∈ P.webRadical R ⊓ P.webClosingRadical R :=
  ⟨P.mem_webRadical_of_diskExpansion_eq_zero R _ (P.diskExpansion_blueSphereRelation R F d),
    P.mem_webClosingRadical_of_diskExpansion_eq_zero R _
      (P.diskExpansion_blueSphereRelation R F d)⟩

/-- Red sphere removal belongs to both evaluation radicals
(BHPW l.489–494, 757–779). -/
theorem redSphereRelation_mem_radicals (F : P.CompatiblePrefoam) :
    P.redSphereRelation R F ∈ P.webRadical R ⊓ P.webClosingRadical R :=
  ⟨P.mem_webRadical_of_diskExpansion_eq_zero R _ (P.diskExpansion_redSphereRelation R F),
    P.mem_webClosingRadical_of_diskExpansion_eq_zero R _
      (P.diskExpansion_redSphereRelation R F)⟩

/-- Sphere removal with its three explicit coefficients, independently
of evaluation (BHPW (2.6), l.489–494). -/
inductive SphereRelation : P.WebCombinations R → Prop
  | blue (F : P.CompatiblePrefoam) (d : Fin 2) : SphereRelation (P.blueSphereRelation R F d)
  | red (F : P.CompatiblePrefoam) : SphereRelation (P.redSphereRelation R F)

/-- The submodule generated by the three sphere-removal combinations
(BHPW (2.6), l.489–494). -/
def sphereRelations : Submodule (Coeff R) (P.WebCombinations R) :=
  Submodule.span (Coeff R) {x | P.SphereRelation R x}

/-- Every sphere-removal combination lies in both evaluation radicals
(BHPW l.489–494, 757–779). -/
theorem sphereRelations_le_radicals :
    P.sphereRelations R ≤ P.webRadical R ⊓ P.webClosingRadical R := by
  refine Submodule.span_le.mpr (fun x hx => ?_)
  cases hx with
  | blue F d => exact P.blueSphereRelation_mem_radicals R F d
  | red F => exact P.redSphereRelation_mem_radicals R F

/-- Sphere removal, dot reduction and separating and nonseparating
neck cutting on abstract cut facets. These are a specified subset of
BHPW (2.6)–(2.10), l.489–520; dot movement, red detachments and embedded
isotopy have not been imposed by this definition. -/
def surfaceRelations : Submodule (Coeff R) (P.WebCombinations R) :=
  P.facetRelations R ⊔ P.separatingRelations R ⊔ P.sphereRelations R

/-- All specified cut-surface relations lie in both evaluation radicals.
This is the forward inclusion for these relations, with no assertion of
the embedded kernel equality (BHPW l.489–502, 757–779). -/
theorem surfaceRelations_le_radicals :
    P.surfaceRelations R ≤ P.webRadical R ⊓ P.webClosingRadical R :=
  sup_le (P.facetRelations_sup_separatingRelations_le_radicals R)
    (P.sphereRelations_le_radicals R)

/-- The sphere, dot and neck relations vanish against every original
compatible linear combination, in either argument. Closing genera, dots,
internal bindings and interval matchings are unrestricted
(BHPW l.489–502, 730–747, 757–779). -/
theorem webClosurePairing_surfaceRelations (x y : P.WebCombinations R)
    (hx : x ∈ P.surfaceRelations R) :
    P.webClosurePairing R x y = 0 ∧ P.webClosurePairing R y x = 0 :=
  ⟨LinearMap.congr_fun (P.surfaceRelations_le_radicals R hx).1 y,
    LinearMap.congr_fun (P.surfaceRelations_le_radicals R hx).2 y⟩

end WebPrefoam

end ExoticS4.Gl2.Blanchet
