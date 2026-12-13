module

public import ExoticS4.Lib.Gl2.Blanchet.WebStateExpansion

/-!
# Facet dot and handle relations in all whole-boundary closures

The dot reduction of BHPW (2.8), l.500–502, and the nonseparating
blue/red neck-cutting formulas (2.7), l.496–498, are checked on chosen
facets of arbitrary abstract web prefoams. Ordered binding intervals,
circular bindings, other facets and all original genera remain present.
These equations supply cut-surface calculations for the forward
evaluation-kernel inclusion used in BHPW l.757–779. They do not supply the embedded quotient
or the converse inclusion needed for Theorem 2.10, l.594–595, and (2.19),
l.616–620.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra

variable (R : Type*) [CommRing R]

/-- Dot reduction with arbitrary additional dots, before applying a
surface trace (BHPW (2.8), l.500–502; `h = e₁`, `t = -e₂`). -/
theorem blue_dot_power (d : ℕ) :
    RankTwo.x R ^ (d + 2) =
      e 0 * RankTwo.x R ^ (d + 1) - e 1 * RankTwo.x R ^ d := by
  linear_combination (RankTwo.x R ^ d) * RankTwo.x_sq R

/-- Dot reduction retains all boundary factors and arbitrary genus
(BHPW (2.8), l.500–502, l.759–764). -/
theorem blueStateCoefficient_dot_reduction {B : Type} [Fintype B]
    (g d : ℕ) (i : B → Fin 2) :
    blueStateCoefficient R g (d + 2) i =
      (MvPolynomial.X 0 : Coeff R) * blueStateCoefficient R g (d + 1) i -
      (MvPolynomial.X 1 : Coeff R) * blueStateCoefficient R g d i := by
  simp [blueStateCoefficient, blue_dot_power, mul_sub, sub_mul, e_def, ← Algebra.smul_def]

/-- The blue nonseparating neck-cutting identity with all original
handles retained (BHPW (2.7), l.496–498). -/
theorem blue_handle_power (g : ℕ) :
    blueHandle R ^ (g + 1) =
      2 * blueHandle R ^ g * RankTwo.x R - e 0 * blueHandle R ^ g := by
  simp only [pow_succ, blueHandle]
  ring

/-- A blue handle on a connected facet reduces to twice an additional
dot minus `h`, retaining all other dots and boundary factors
(BHPW (2.7), l.496–498, l.775–779). -/
theorem blueStateCoefficient_handle {B : Type} [Fintype B]
    (g d : ℕ) (i : B → Fin 2) :
    blueStateCoefficient R (g + 1) d i =
      2 * blueStateCoefficient R g (d + 1) i -
      (MvPolynomial.X 0 : Coeff R) * blueStateCoefficient R g d i := by
  rw [blueStateCoefficient, blue_handle_power]
  simp [blueStateCoefficient, pow_succ', sub_mul, two_mul, add_mul, e_def,
    ← Algebra.smul_def, mul_assoc]

/-- A red handle has coefficient minus one, with arbitrary remaining
red boundaries (BHPW (2.7), l.496–498, §2.5, l.710–714). -/
theorem redStateCoefficient_handle (g b : ℕ) :
    redStateCoefficient R (g + 1) b = -redStateCoefficient R g b := by
  simp [redStateCoefficient, pow_add]

namespace FacetSurface

variable {B : Type} [Fintype B] (S : FacetSurface B)

open Classical in
/-- Isolate the state of a chosen facet while retaining every other
facet coefficient (BHPW (2.23), l.730–747). -/
theorem blueState_update (dots : S.Component → ℕ) (K : S.Component)
    (d : ℕ) (i : B → Fin 2) :
    S.blueState R (Function.update dots K d) i =
      blueStateCoefficient R (S.genus K) d
        (fun b : {b // S.boundary b = K} => i b.val) *
      ∏ L ∈ Finset.univ.erase K,
        blueStateCoefficient R (S.genus L) (dots L)
          (fun b : {b // S.boundary b = L} => i b.val) := by
  rw [blueState, ← Finset.mul_prod_erase _ _ (Finset.mem_univ K), Function.update_self]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun L hL =>
    congrArg (fun d => blueStateCoefficient R (S.genus L) d
      (fun b : {b // S.boundary b = L} => i b.val))
      (Function.update_of_ne (Finset.ne_of_mem_erase hL) _ _))

open Classical in
/-- Dot reduction on one actual connected blue facet, with all other
components, genera and boundary assignments unchanged
(BHPW (2.8), l.500–502, l.759–764). -/
theorem blueState_dot_reduction (dots : S.Component → ℕ) (K : S.Component)
    (d : ℕ) (i : B → Fin 2) :
    S.blueState R (Function.update dots K (d + 2)) i =
      (MvPolynomial.X 0 : Coeff R) *
        S.blueState R (Function.update dots K (d + 1)) i -
      (MvPolynomial.X 1 : Coeff R) *
        S.blueState R (Function.update dots K d) i := by
  simp only [blueState_update, blueStateCoefficient_dot_reduction, sub_mul, mul_assoc]

open Classical in
/-- Prescribe the genus of one connected facet without changing any
boundary attachment (BHPW (2.7), l.496–498). -/
abbrev genusAt (K : S.Component) (g : ℕ) : FacetSurface B :=
  { S with genus := Function.update S.genus K g }

open Classical in
/-- Isolate a chosen blue facet with prescribed genus and dots; all
other facet coefficients remain original (BHPW l.730–747, 775–779). -/
theorem blueState_genusAt_dotAt (dots : S.Component → ℕ) (K : S.Component)
    (g d : ℕ) (i : B → Fin 2) :
    (S.genusAt K g).blueState R (Function.update dots K d) i =
      blueStateCoefficient R g d
        (fun b : {b // S.boundary b = K} => i b.val) *
      ∏ L ∈ Finset.univ.erase K,
        blueStateCoefficient R (S.genus L) (dots L)
          (fun b : {b // S.boundary b = L} => i b.val) := by
  rw [blueState_update]
  simp only [genusAt, Function.update_self]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun L hL =>
    congrArg (fun g => blueStateCoefficient R g (dots L)
      (fun b : {b // S.boundary b = L} => i b.val))
      (Function.update_of_ne (Finset.ne_of_mem_erase hL) _ _))

open Classical in
/-- Nonseparating blue neck cutting on a chosen facet, with arbitrary
original remaining components and boundary assignments
(BHPW (2.7), l.496–498, l.775–779). -/
theorem blueState_handle (dots : S.Component → ℕ) (K : S.Component)
    (g d : ℕ) (i : B → Fin 2) :
    (S.genusAt K (g + 1)).blueState R (Function.update dots K d) i =
      2 * (S.genusAt K g).blueState R (Function.update dots K (d + 1)) i -
      (MvPolynomial.X 0 : Coeff R) *
        (S.genusAt K g).blueState R (Function.update dots K d) i := by
  rw [blueState_genusAt_dotAt, blueState_genusAt_dotAt, blueState_genusAt_dotAt,
    blueStateCoefficient_handle]
  ring

open Classical in
/-- Isolate a chosen red facet while retaining every other component
and boundary attachment (BHPW (2.23), l.730–747). -/
theorem redState_genusAt (K : S.Component) (g : ℕ) :
    (S.genusAt K g).redState R =
      redStateCoefficient R g (S.boundaryCount K) *
      ∏ L ∈ Finset.univ.erase K,
        redStateCoefficient R (S.genus L) (S.boundaryCount L) := by
  rw [redState, ← Finset.mul_prod_erase _ _ (Finset.mem_univ K)]
  simp only [genusAt, Function.update_self]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun L hL =>
    congrArg (fun g => redStateCoefficient R g (S.boundaryCount L))
      (Function.update_of_ne (Finset.ne_of_mem_erase hL) _ _))

open Classical in
/-- Nonseparating red neck cutting on one chosen facet gives a minus
sign and retains all other genera (BHPW (2.7), l.496–498). -/
theorem redState_handle (K : S.Component) (g : ℕ) :
    (S.genusAt K (g + 1)).redState R = -(S.genusAt K g).redState R := by
  rw [redState_genusAt, redState_genusAt, redStateCoefficient_handle, neg_mul]

end FacetSurface

namespace WebPrefoam

variable {W : BicoloredWeb} (P : WebPrefoam W)

/-- Change only the dots of a compatible prefoam; the original facet
surfaces, ordered bindings and external web are retained
(BHPW (2.8), l.500–502). -/
abbrev withBlueDots (F : P.CompatiblePrefoam)
    (dots : (F.val.surface false).Component → ℕ) : P.CompatiblePrefoam :=
  ⟨{ F.val with dots := dots }, F.property⟩

open Classical in
/-- Prescribe the number of dots on one blue facet, retaining every
other original dot and genus (BHPW (2.8), l.500–502). -/
abbrev dotAt (F : P.CompatiblePrefoam) (K : (F.val.surface false).Component)
    (d : ℕ) : P.CompatiblePrefoam :=
  P.withBlueDots F (Function.update F.val.dots K d)

/-- Dot reduction before contracting any original circular bindings
(BHPW (2.8), l.500–502, (2.23), l.730–747). -/
theorem cutState_dotAt (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (d : ℕ) :
    cutState R (P.dotAt F K (d + 2)).val =
      (MvPolynomial.X 0 : Coeff R) • cutState R (P.dotAt F K (d + 1)).val -
      (MvPolynomial.X 1 : Coeff R) • cutState R (P.dotAt F K d).val := by
  ext1 i
  simpa only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, cutState_apply,
    dotAt, withBlueDots, mul_sub, mul_left_comm] using
    congrArg ((F.val.surface true).redState R * ·)
      ((F.val.surface false).blueState_dot_reduction R F.val.dots K d i)

/-- Dot reduction after every original internal binding has been
contracted in its original order (BHPW (2.8), l.500–502, l.759–764). -/
theorem boundaryState_dotAt (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (d : ℕ) :
    boundaryState R (P.dotAt F K (d + 2)).val =
      (MvPolynomial.X 0 : Coeff R) • boundaryState R (P.dotAt F K (d + 1)).val -
      (MvPolynomial.X 1 : Coeff R) • boundaryState R (P.dotAt F K d).val := by
  simpa only [boundaryState, map_sub, map_smul] using
    congrArg ((WebCutBoundary.ofPrefoam F.val).contractCircularBindings R)
      (P.cutState_dotAt R F K d)

/-- The explicit formal disk expansions obey the dot relation; their
coefficients retain all original genera and binding contractions
(BHPW (2.8), l.500–502, l.775–779). -/
theorem boundaryDiskExpansion_dotAt (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (d : ℕ) :
    P.boundaryDiskExpansion R (P.dotAt F K (d + 2)) =
      (MvPolynomial.X 0 : Coeff R) •
        P.boundaryDiskExpansion R (P.dotAt F K (d + 1)) -
      (MvPolynomial.X 1 : Coeff R) •
        P.boundaryDiskExpansion R (P.dotAt F K d) := by
  simpa only [boundaryDiskExpansion, boundaryDiskMap, boundaryDisk, map_sub, map_smul] using
    congrArg (P.boundaryDiskMap R F) (P.boundaryState_dotAt R F K d)

/-- A formal relation with zero explicit disk expansion vanishes in
every compatible closure (BHPW l.728–747, 775–779). -/
theorem mem_webRadical_of_diskExpansion_eq_zero (x : P.WebCombinations R)
    (h : P.diskExpansion R x = 0) : x ∈ P.webRadical R := by
  apply (Submodule.Quotient.mk_eq_zero _).mp
  simpa only [LinearMap.comp_apply, h, map_zero, Submodule.mkQ_apply] using
    (congrArg (fun f : P.WebCombinations R →ₗ[Coeff R] P.WebStateSpace R => f x)
      (P.mkQ_comp_diskExpansion R)).symm

/-- The dot-reduction combination is specified by the three actual
prefoams, independently of evaluation (BHPW (2.8), l.500–502). -/
def dotRelation (F : P.CompatiblePrefoam) (K : (F.val.surface false).Component)
    (d : ℕ) : P.WebCombinations R :=
  Finsupp.single (P.dotAt F K (d + 2)) 1 -
    (MvPolynomial.X 0 : Coeff R) • Finsupp.single (P.dotAt F K (d + 1)) 1 +
    (MvPolynomial.X 1 : Coeff R) • Finsupp.single (P.dotAt F K d) 1

/-- The dot-reduction combination has zero explicit disk expansion
(BHPW (2.8), l.500–502, l.775–779). -/
theorem diskExpansion_dotRelation (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (d : ℕ) :
    P.diskExpansion R (P.dotRelation R F K d) = 0 := by
  simp only [dotRelation, map_add, map_sub, map_smul, diskExpansion_single, one_smul,
    boundaryDiskExpansion_dotAt]
  abel

/-- The explicitly defined facet dot relation belongs to the left
whole-boundary evaluation radical, with no embedding hypothesis
(BHPW (2.8), l.500–502, l.759–764). -/
theorem dotRelation_mem_webRadical (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (d : ℕ) :
    P.dotRelation R F K d ∈ P.webRadical R :=
  P.mem_webRadical_of_diskExpansion_eq_zero R _ (P.diskExpansion_dotRelation R F K d)

/-- Dot reduction is preserved in every compatible linear closing test,
not just in closures with disk facets (BHPW l.759–764). -/
theorem webClosurePairing_dotRelation (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (d : ℕ) (y : P.WebCombinations R) :
    P.webClosurePairing R (P.dotRelation R F K d) y = 0 :=
  LinearMap.congr_fun (P.dotRelation_mem_webRadical R F K d) y

/-- Expanding the closing argument preserves the entire original
closure functional without assuming symmetry (BHPW l.621–627, 728–747). -/
theorem flip_comp_diskExpansion :
    (P.webClosurePairing R).flip.comp (P.diskExpansion R) =
      (P.webClosurePairing R).flip := by
  refine Finsupp.lhom_ext' fun G => LinearMap.ext_ring ?_
  simpa only [LinearMap.comp_apply, Finsupp.lsingle_apply, diskExpansion_single, one_smul,
    LinearMap.flip_apply] using LinearMap.ext
      (fun x => P.webClosurePairing_boundaryDiskExpansion_right_linear R x G)

/-- Zero disk expansion also implies vanishing in the right evaluation
radical; no symmetry of the reflected pairing is required
(BHPW l.621–627, 728–747). -/
theorem mem_webClosingRadical_of_diskExpansion_eq_zero (x : P.WebCombinations R)
    (h : P.diskExpansion R x = 0) : x ∈ P.webClosingRadical R := by
  simpa only [webClosingRadical, LinearMap.mem_ker, LinearMap.comp_apply, h, map_zero] using
    (congrArg (fun f => f x) (P.flip_comp_diskExpansion R)).symm

/-- Dot reduction belongs to the right evaluation radical as well
(BHPW (2.8), l.500–502, l.759–764). -/
theorem dotRelation_mem_webClosingRadical (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (d : ℕ) :
    P.dotRelation R F K d ∈ P.webClosingRadical R :=
  P.mem_webClosingRadical_of_diskExpansion_eq_zero R _
    (P.diskExpansion_dotRelation R F K d)

/-- Dot reduction in the closing prefoam preserves evaluation against
any original linear combination (BHPW l.621–627, 759–764). -/
theorem webClosurePairing_dotRelation_right (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (d : ℕ) (x : P.WebCombinations R) :
    P.webClosurePairing R x (P.dotRelation R F K d) = 0 :=
  LinearMap.congr_fun (P.dotRelation_mem_webClosingRadical R F K d) x

open Classical in
/-- Prescribe genus and dots on one blue facet. Its component and all
original boundary attachments remain fixed (BHPW (2.7), l.496–498). -/
abbrev withBlueFacetGenusDots (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (g d : ℕ) : P.CompatiblePrefoam :=
  ⟨{ F.val with
      surface red := match red with
        | false => (F.val.surface false).genusAt K g
        | true => F.val.surface true
      dots := Function.update F.val.dots K d }, F.property⟩

/-- Nonseparating blue neck cutting before circular-binding
contraction (BHPW (2.7), l.496–498, (2.23), l.730–747). -/
theorem cutState_withBlueFacetGenusDots (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (g d : ℕ) :
    cutState R (P.withBlueFacetGenusDots F K (g + 1) d).val =
      (2 : Coeff R) • cutState R (P.withBlueFacetGenusDots F K g (d + 1)).val -
      (MvPolynomial.X 0 : Coeff R) • cutState R (P.withBlueFacetGenusDots F K g d).val := by
  ext1 i
  simpa only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, cutState_apply,
    withBlueFacetGenusDots, mul_sub, mul_left_comm] using
    congrArg ((F.val.surface true).redState R * ·)
      ((F.val.surface false).blueState_handle R F.val.dots K g d i)

/-- Nonseparating blue neck cutting retains every original ordered
circular-binding contraction (BHPW l.496–498, 730–747). -/
theorem boundaryState_withBlueFacetGenusDots (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (g d : ℕ) :
    boundaryState R (P.withBlueFacetGenusDots F K (g + 1) d).val =
      (2 : Coeff R) • boundaryState R (P.withBlueFacetGenusDots F K g (d + 1)).val -
      (MvPolynomial.X 0 : Coeff R) • boundaryState R (P.withBlueFacetGenusDots F K g d).val := by
  simpa only [boundaryState, map_sub, map_smul] using
    congrArg ((WebCutBoundary.ofPrefoam F.val).contractCircularBindings R)
      (P.cutState_withBlueFacetGenusDots R F K g d)

/-- The actual formal disk expansions satisfy nonseparating blue neck
cutting with its equivariant correction (BHPW l.496–498, 775–779). -/
theorem boundaryDiskExpansion_withBlueFacetGenusDots (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (g d : ℕ) :
    P.boundaryDiskExpansion R (P.withBlueFacetGenusDots F K (g + 1) d) =
      (2 : Coeff R) • P.boundaryDiskExpansion R (P.withBlueFacetGenusDots F K g (d + 1)) -
      (MvPolynomial.X 0 : Coeff R) •
        P.boundaryDiskExpansion R (P.withBlueFacetGenusDots F K g d) := by
  simpa only [boundaryDiskExpansion, boundaryDiskMap, boundaryDisk, map_sub, map_smul] using
    congrArg (P.boundaryDiskMap R F) (P.boundaryState_withBlueFacetGenusDots R F K g d)

/-- The nonseparating blue neck-cutting combination is defined from
actual facet replacements independently of evaluation
(BHPW (2.7), l.496–498). -/
def blueHandleRelation (F : P.CompatiblePrefoam) (K : (F.val.surface false).Component)
    (g d : ℕ) : P.WebCombinations R :=
  Finsupp.single (P.withBlueFacetGenusDots F K (g + 1) d) 1 -
    (2 : Coeff R) • Finsupp.single (P.withBlueFacetGenusDots F K g (d + 1)) 1 +
    (MvPolynomial.X 0 : Coeff R) • Finsupp.single (P.withBlueFacetGenusDots F K g d) 1

/-- Nonseparating blue neck cutting has zero formal disk expansion
(BHPW l.496–498, 775–779). -/
theorem diskExpansion_blueHandleRelation (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (g d : ℕ) :
    P.diskExpansion R (P.blueHandleRelation R F K g d) = 0 := by
  simp only [blueHandleRelation, map_add, map_sub, map_smul, diskExpansion_single,
    one_smul]
  rw [boundaryDiskExpansion_withBlueFacetGenusDots]
  abel

/-- The blue nonseparating neck-cutting relation vanishes in every
whole-boundary closure in the first argument (BHPW l.496–498, 775–779). -/
theorem blueHandleRelation_mem_webRadical (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (g d : ℕ) :
    P.blueHandleRelation R F K g d ∈ P.webRadical R :=
  P.mem_webRadical_of_diskExpansion_eq_zero R _
    (P.diskExpansion_blueHandleRelation R F K g d)

/-- The same blue neck-cutting relation vanishes in the closing
argument, without symmetry of the pairing (BHPW l.621–627, 775–779). -/
theorem blueHandleRelation_mem_webClosingRadical (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (g d : ℕ) :
    P.blueHandleRelation R F K g d ∈ P.webClosingRadical R :=
  P.mem_webClosingRadical_of_diskExpansion_eq_zero R _
    (P.diskExpansion_blueHandleRelation R F K g d)

/-- Prescribe the genus on one red facet, retaining the original
blue surfaces, dots and ordered binding data (BHPW l.496–498). -/
abbrev withRedFacetGenus (F : P.CompatiblePrefoam)
    (K : (F.val.surface true).Component) (g : ℕ) : P.CompatiblePrefoam :=
  ⟨{ F.val with
      surface red := match red with
        | false => F.val.surface false
        | true => (F.val.surface true).genusAt K g }, F.property⟩

/-- Red nonseparating neck cutting before circular-binding contraction
(BHPW (2.7), l.496–498, (2.23), l.730–747). -/
theorem cutState_withRedFacetGenus (F : P.CompatiblePrefoam)
    (K : (F.val.surface true).Component) (g : ℕ) :
    cutState R (P.withRedFacetGenus F K (g + 1)).val =
      -cutState R (P.withRedFacetGenus F K g).val := by
  ext1 i
  simpa only [Finsupp.neg_apply, cutState_apply, withRedFacetGenus, neg_mul] using
    congrArg (· * (F.val.surface false).blueState R F.val.dots i)
      ((F.val.surface true).redState_handle R K g)

/-- The negative red handle relation retains every original ordered
binding contraction (BHPW l.496–498, 730–747). -/
theorem boundaryState_withRedFacetGenus (F : P.CompatiblePrefoam)
    (K : (F.val.surface true).Component) (g : ℕ) :
    boundaryState R (P.withRedFacetGenus F K (g + 1)).val =
      -boundaryState R (P.withRedFacetGenus F K g).val := by
  simpa only [boundaryState, map_neg] using
    congrArg ((WebCutBoundary.ofPrefoam F.val).contractCircularBindings R)
      (P.cutState_withRedFacetGenus R F K g)

/-- The formal disk expansion has the negative red neck-cutting sign
(BHPW (2.7), l.496–498, l.775–779). -/
theorem boundaryDiskExpansion_withRedFacetGenus (F : P.CompatiblePrefoam)
    (K : (F.val.surface true).Component) (g : ℕ) :
    P.boundaryDiskExpansion R (P.withRedFacetGenus F K (g + 1)) =
      -P.boundaryDiskExpansion R (P.withRedFacetGenus F K g) := by
  simpa only [boundaryDiskExpansion, boundaryDiskMap, boundaryDisk, map_neg] using
    congrArg (P.boundaryDiskMap R F) (P.boundaryState_withRedFacetGenus R F K g)

/-- The red nonseparating neck-cutting combination is defined from
facet replacements independently of evaluation (BHPW l.496–498). -/
def redHandleRelation (F : P.CompatiblePrefoam) (K : (F.val.surface true).Component)
    (g : ℕ) : P.WebCombinations R :=
  Finsupp.single (P.withRedFacetGenus F K (g + 1)) 1 +
    Finsupp.single (P.withRedFacetGenus F K g) 1

/-- The red handle relation has zero formal disk expansion
(BHPW l.496–498, 775–779). -/
theorem diskExpansion_redHandleRelation (F : P.CompatiblePrefoam)
    (K : (F.val.surface true).Component) (g : ℕ) :
    P.diskExpansion R (P.redHandleRelation R F K g) = 0 := by
  simp only [redHandleRelation, map_add, diskExpansion_single, one_smul]
  rw [boundaryDiskExpansion_withRedFacetGenus, neg_add_cancel]

/-- The red neck-cutting relation vanishes in the first evaluation
radical with its original surrounding foam (BHPW l.496–498, 775–779). -/
theorem redHandleRelation_mem_webRadical (F : P.CompatiblePrefoam)
    (K : (F.val.surface true).Component) (g : ℕ) :
    P.redHandleRelation R F K g ∈ P.webRadical R :=
  P.mem_webRadical_of_diskExpansion_eq_zero R _
    (P.diskExpansion_redHandleRelation R F K g)

/-- Red neck cutting vanishes in the closing argument as well
(BHPW l.621–627, 775–779). -/
theorem redHandleRelation_mem_webClosingRadical (F : P.CompatiblePrefoam)
    (K : (F.val.surface true).Component) (g : ℕ) :
    P.redHandleRelation R F K g ∈ P.webClosingRadical R :=
  P.mem_webClosingRadical_of_diskExpansion_eq_zero R _
    (P.diskExpansion_redHandleRelation R F K g)

/-- These three explicit facet relation families are defined by their
local changes, independently of evaluation. This is only a subset of
BHPW (2.6)–(2.10), l.489–520. -/
inductive FacetRelation : P.WebCombinations R → Prop
  | dot (F : P.CompatiblePrefoam) (K : (F.val.surface false).Component) (d : ℕ) :
      FacetRelation (P.dotRelation R F K d)
  | blueHandle (F : P.CompatiblePrefoam) (K : (F.val.surface false).Component) (g d : ℕ) :
      FacetRelation (P.blueHandleRelation R F K g d)
  | redHandle (F : P.CompatiblePrefoam) (K : (F.val.surface true).Component) (g : ℕ) :
      FacetRelation (P.redHandleRelation R F K g)

/-- The submodule generated by dot reduction and nonseparating
blue/red neck cutting. Embedded isotopy, sphere removal, separating
neck cutting and red detachments are not imposed by this definition
(BHPW (2.6)–(2.10), l.489–520). -/
def facetRelations : Submodule (Coeff R) (P.WebCombinations R) :=
  Submodule.span (Coeff R) {x | P.FacetRelation R x}

/-- The explicitly generated facet relations belong to both evaluation
radicals (BHPW l.759–779). No converse inclusion is asserted. -/
theorem facetRelations_le_radicals :
    P.facetRelations R ≤ P.webRadical R ⊓ P.webClosingRadical R := by
  refine Submodule.span_le.mpr (fun x hx => ?_)
  cases hx with
  | dot F K d =>
    exact ⟨P.dotRelation_mem_webRadical R F K d,
      P.dotRelation_mem_webClosingRadical R F K d⟩
  | blueHandle F K g d =>
    exact ⟨P.blueHandleRelation_mem_webRadical R F K g d,
      P.blueHandleRelation_mem_webClosingRadical R F K g d⟩
  | redHandle F K g =>
    exact ⟨P.redHandleRelation_mem_webRadical R F K g,
      P.redHandleRelation_mem_webClosingRadical R F K g⟩

/-- Every linear combination of the three specified facet relations
vanishes against every compatible original linear combination in
either argument (BHPW l.759–779). -/
theorem webClosurePairing_facetRelations (x y : P.WebCombinations R)
    (hx : x ∈ P.facetRelations R) :
    P.webClosurePairing R x y = 0 ∧ P.webClosurePairing R y x = 0 :=
  ⟨LinearMap.congr_fun (P.facetRelations_le_radicals R hx).1 y,
    LinearMap.congr_fun (P.facetRelations_le_radicals R hx).2 y⟩

end WebPrefoam

end ExoticS4.Gl2.Blanchet
