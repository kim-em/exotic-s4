module

public import ExoticS4.Lib.Gl2.Blanchet.WebSurfaceReduction

/-!
# Internal binding counts in the specified surface-relation quotient

The specified sphere, dot and neck relations preserve the number of
internal circular bindings. BHPW also imposes detachment relations
(2.9)–(2.10), l.504–523, before proving the cup basis at l.594–595 and
l.1007–1067. The quotient by `surfaceRelations` alone must be distinguished
from that embedded quotient and from the evaluation-radical quotient.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

variable {W : BicoloredWeb} (P : WebPrefoam W) (R : Type*) [CommRing R]

open Classical in
/-- Retain only prefoams with exactly `n` internal binding circles.
This does not change any retained facet (BHPW l.458–487, 730–747). -/
def bindingCountProjection (n : ℕ) : P.WebCombinations R →ₗ[Coeff R] P.WebCombinations R :=
  Finsupp.lift _ _ _ fun F =>
    if Fintype.card F.val.BindingCircle = n then Finsupp.single F 1 else 0

open Classical in
/-- On a generator the projection tests its actual number of internal
circular bindings (BHPW l.458–487, 730–747). -/
@[simp] theorem bindingCountProjection_single (n : ℕ) (F : P.CompatiblePrefoam)
    (a : Coeff R) :
    P.bindingCountProjection R n (Finsupp.single F a) =
      if Fintype.card F.val.BindingCircle = n then Finsupp.single F a else 0 := by
  simp [bindingCountProjection, Finsupp.lift_apply, smul_ite]

open Classical in
/-- Dot reduction stays in one binding-count summand
(BHPW (2.8), l.500–502). -/
theorem bindingCountProjection_dotRelation (n : ℕ) (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (d : ℕ) :
    P.bindingCountProjection R n (P.dotRelation R F K d) =
      if Fintype.card F.val.BindingCircle = n then P.dotRelation R F K d else 0 := by
  split_ifs with h <;>
    simp [dotRelation, bindingCountProjection_single, dotAt, withBlueDots, h]

open Classical in
/-- Nonseparating blue neck cutting retains the binding count
(BHPW (2.7), l.496–498). -/
theorem bindingCountProjection_blueHandleRelation (n : ℕ) (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (g d : ℕ) :
    P.bindingCountProjection R n (P.blueHandleRelation R F K g d) =
      if Fintype.card F.val.BindingCircle = n then P.blueHandleRelation R F K g d else 0 := by
  split_ifs with h <;>
    simp [blueHandleRelation, bindingCountProjection_single, withBlueFacetGenusDots, h]

open Classical in
/-- Nonseparating red neck cutting retains the binding count
(BHPW (2.7), l.496–498). -/
theorem bindingCountProjection_redHandleRelation (n : ℕ) (F : P.CompatiblePrefoam)
    (K : (F.val.surface true).Component) (g : ℕ) :
    P.bindingCountProjection R n (P.redHandleRelation R F K g) =
      if Fintype.card F.val.BindingCircle = n then P.redHandleRelation R F K g else 0 := by
  split_ifs with h <;>
    simp [redHandleRelation, bindingCountProjection_single, withRedFacetGenus, h]

open Classical in
/-- Separating blue neck cutting retains the binding count
(BHPW (2.7), l.496–498). -/
theorem bindingCountProjection_blueSeparatingRelation (n : ℕ) (F : P.CompatiblePrefoam)
    {C : Type} [Fintype C] (v : C) (g d : Option C → ℕ)
    (b : (F.val.corners false).Boundary F.val.BindingCircle → Option C) :
    P.bindingCountProjection R n (P.blueSeparatingRelation R F v g d b) =
      if Fintype.card F.val.BindingCircle = n then P.blueSeparatingRelation R F v g d b
      else 0 := by
  split_ifs with h <;>
    simp [blueSeparatingRelation, bindingCountProjection_single, blueNeckJoined,
      blueNeckCut, withBlueSurface, h]

open Classical in
/-- Separating red neck cutting retains the binding count
(BHPW (2.7), l.496–498). -/
theorem bindingCountProjection_redSeparatingRelation (n : ℕ) (F : P.CompatiblePrefoam)
    {C : Type} [Fintype C] (v : C) (g : Option C → ℕ)
    (b : (F.val.corners true).Boundary F.val.BindingCircle → Option C) :
    P.bindingCountProjection R n (P.redSeparatingRelation R F v g b) =
      if Fintype.card F.val.BindingCircle = n then P.redSeparatingRelation R F v g b
      else 0 := by
  split_ifs with h <;>
    simp [redSeparatingRelation, bindingCountProjection_single, redNeckJoined,
      redNeckCut, withRedSurface, h]

open Classical in
/-- Blue sphere removal retains the binding count
(BHPW (2.6), l.489–494). -/
theorem bindingCountProjection_blueSphereRelation (n : ℕ) (F : P.CompatiblePrefoam)
    (d : Fin 2) :
    P.bindingCountProjection R n (P.blueSphereRelation R F d) =
      if Fintype.card F.val.BindingCircle = n then P.blueSphereRelation R F d else 0 := by
  split_ifs with h <;>
    simp [blueSphereRelation, bindingCountProjection_single, withBlueClosedComponent,
      withBlueSurface, h]

open Classical in
/-- Red sphere removal retains the binding count
(BHPW (2.6), l.489–494). -/
theorem bindingCountProjection_redSphereRelation (n : ℕ) (F : P.CompatiblePrefoam) :
    P.bindingCountProjection R n (P.redSphereRelation R F) =
      if Fintype.card F.val.BindingCircle = n then P.redSphereRelation R F else 0 := by
  split_ifs with h <;>
    simp [redSphereRelation, bindingCountProjection_single, withRedClosedComponent,
      withRedSurface, h]

/-- Each binding-count projection preserves the specified relation
submodule. Detachment relations are absent here
(BHPW l.489–523, 757–779). -/
theorem bindingCountProjection_surfaceRelations (n : ℕ) :
    P.surfaceRelations R ≤ (P.surfaceRelations R).comap (P.bindingCountProjection R n) := by
  refine sup_le (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
    (Submodule.span_le.mpr ?_)
  · rintro x hx
    have hm : x ∈ P.surfaceRelations R :=
      P.facetRelations_le_surfaceRelations R (Submodule.subset_span hx)
    change P.bindingCountProjection R n x ∈ P.surfaceRelations R
    cases hx <;>
      simp only [bindingCountProjection_dotRelation, bindingCountProjection_blueHandleRelation,
        bindingCountProjection_redHandleRelation] <;>
      split_ifs <;> first | exact hm | exact Submodule.zero_mem _
  · rintro x hx
    have hm : x ∈ P.surfaceRelations R :=
      ((show P.separatingRelations R ≤ P.surfaceRelations R from
        le_sup_right.trans le_sup_left) (Submodule.subset_span hx))
    change P.bindingCountProjection R n x ∈ P.surfaceRelations R
    cases hx <;>
      simp only [bindingCountProjection_blueSeparatingRelation,
        bindingCountProjection_redSeparatingRelation] <;>
      split_ifs <;> first | exact hm | exact Submodule.zero_mem _
  · rintro x hx
    have hm : x ∈ P.surfaceRelations R :=
      (show P.sphereRelations R ≤ P.surfaceRelations R from le_sup_right)
        (Submodule.subset_span hx)
    change P.bindingCountProjection R n x ∈ P.surfaceRelations R
    cases hx <;>
      simp only [bindingCountProjection_blueSphereRelation,
        bindingCountProjection_redSphereRelation] <;>
      split_ifs <;> first | exact hm | exact Submodule.zero_mem _

/-- All specified surface relations have zero formal disk expansion.
This is stronger than the already proved radical inclusion, but still
uses only the specified abstract relations (BHPW l.489–502, 775–779). -/
theorem surfaceRelations_le_ker_diskExpansion :
    P.surfaceRelations R ≤ LinearMap.ker (P.diskExpansion R) := by
  refine sup_le (sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
    (Submodule.span_le.mpr ?_)
  · rintro x hx
    cases hx with
    | dot F K d => exact P.diskExpansion_dotRelation R F K d
    | blueHandle F K g d => exact P.diskExpansion_blueHandleRelation R F K g d
    | redHandle F K g => exact P.diskExpansion_redHandleRelation R F K g
  · rintro x hx
    cases hx with
    | blue F v g d b => exact P.diskExpansion_blueSeparatingRelation R F v g d b
    | red F v g b => exact P.diskExpansion_redSeparatingRelation R F v g b
  · rintro x hx
    cases hx with
    | blue F d => exact P.diskExpansion_blueSphereRelation R F d
    | red F => exact P.diskExpansion_redSphereRelation R F

open Classical in
/-- An expanded disk prefoam has no internal circular bindings. Thus
projection to a positive binding count kills every disk expansion
(BHPW l.728–747, 775–779). -/
theorem bindingCountProjection_diskExpansion (n : ℕ) (hn : n ≠ 0)
    (x : P.WebCombinations R) :
    P.bindingCountProjection R n (P.diskExpansion R x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single F a =>
    simp [boundaryDiskExpansion, boundaryDiskMap, Finsupp.lift_apply, Finsupp.sum, boundaryDisk,
      bindingCountProjection_single, Ne.symm hn]

/-- Positive binding-count projection kills each generator's disk
expansion (BHPW l.728–747, 775–779). -/
theorem bindingCountProjection_boundaryDiskExpansion (n : ℕ) (hn : n ≠ 0)
    (F : P.CompatiblePrefoam) :
    P.bindingCountProjection R n (P.boundaryDiskExpansion R F) = 0 := by
  simpa only [diskExpansion_single, one_smul] using
    P.bindingCountProjection_diskExpansion R n hn (Finsupp.single F 1)

/-- A prefoam with internal bindings and nonzero disk expansion cannot
be identified with that expansion by the specified surface relations.
The missing detachment relations change binding incidence
(BHPW l.504–523, 1007–1067). -/
theorem single_sub_expansion_not_mem_surfaceRelations (F : P.CompatiblePrefoam)
    (hn : Fintype.card F.val.BindingCircle ≠ 0)
    (he : P.boundaryDiskExpansion R F ≠ 0) :
    Finsupp.single F 1 - P.boundaryDiskExpansion R F ∉ P.surfaceRelations R := by
  intro h
  have hp := P.surfaceRelations_le_ker_diskExpansion R
    (P.bindingCountProjection_surfaceRelations R (Fintype.card F.val.BindingCircle) h)
  apply he
  simpa only [LinearMap.mem_ker, map_sub, bindingCountProjection_single, ↓reduceIte,
    bindingCountProjection_boundaryDiskExpansion P R _ hn, sub_zero,
    diskExpansion_single, one_smul] using hp

/-- Every prefoam and its disk expansion agree in both evaluation
arguments. This does not assert membership in `surfaceRelations`
(BHPW l.728–747, 775–779). -/
theorem single_sub_expansion_mem_radicals (F : P.CompatiblePrefoam) :
    Finsupp.single F 1 - P.boundaryDiskExpansion R F ∈
      P.webRadical R ⊓ P.webClosingRadical R := by
  constructor
  · apply (Submodule.Quotient.mk_eq_zero _).mp
    simpa only [← Submodule.mkQ_apply, map_sub, webState] using
      sub_eq_zero.mpr (P.webState_boundaryDiskExpansion R F).symm
  · change (P.webClosurePairing R).flip
      (Finsupp.single F 1 - P.boundaryDiskExpansion R F) = 0
    exact LinearMap.ext (fun x => by
      simpa only [map_sub, LinearMap.sub_apply, LinearMap.flip_apply,
        LinearMap.zero_apply, sub_eq_zero] using
        (P.webClosurePairing_boundaryDiskExpansion_right_linear R x F).symm)

/-- The natural comparison from the specified surface-relation quotient
to universal states. Its existence uses only the forward radical inclusion;
its faithfulness is a separate question (BHPW l.757–779). -/
def surfaceToWebState : P.SurfaceQuotient R →ₗ[Coeff R] P.WebStateSpace R :=
  Submodule.factor ((P.surfaceRelations_le_radicals R).trans inf_le_left)

/-- The natural comparison retains the original prefoam combination
(BHPW l.728–747, 757–779). -/
theorem surfaceToWebState_mk (x : P.WebCombinations R) :
    P.surfaceToWebState R ((P.surfaceRelations R).mkQ x) = (P.webRadical R).mkQ x := rfl


end ExoticS4.Gl2.Blanchet.WebPrefoam
