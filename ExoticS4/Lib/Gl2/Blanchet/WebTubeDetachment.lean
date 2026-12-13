module

public import ExoticS4.Lib.Gl2.Blanchet.WebBindingCount
public import ExoticS4.Lib.Gl2.Blanchet.RedDetachment

/-!
# Local red tube detachment

The two signs of BHPW (2.9), l.504–523, are compared on their actual
cut surfaces: a blue disk and annulus and a red annulus before detachment,
and separate blue and red disks afterwards. The ordered circular binding
is retained until contraction. These are abstract local prefoams; an
embedded presentation theorem is a separate requirement.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet.TubeDetachment

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra

/-- The external blue and red circles in BHPW (2.9), l.504–513. -/
abbrev web := BicoloredWeb.circles Unit Unit

/-- One circular binding and no interval bindings (BHPW l.504–513). -/
def boundary : WebCutBoundary web where
  intervals := FacetCorners.circlesIntervals Unit Unit
  BindingCircle := Unit
  corners := FacetCorners.circles Unit Unit

local instance : IsEmpty web.Vertex := inferInstanceAs (IsEmpty Empty)

local instance (red : Bool) : IsEmpty (boundary.corners red).Circle :=
  inferInstanceAs (IsEmpty ((FacetCorners.circles Unit Unit red).Circle))

/-- Enumerate the two ordered binding sides and external blue circle
(BHPW Figure 1, l.478–487, and (2.9), l.504–513). -/
def blueBoundaryEquiv : (boundary.corners false).Boundary Unit ≃ Fin 3 where
  toFun := Sum.elim (fun b : Unit × Fin 2 => if b.2 = (0 : Fin 2) then 0 else 1)
    (Sum.elim (fun _ => 2) isEmptyElim)
  invFun i := if i = 0 then .inl ((), (0 : Fin 2)) else if i = 1 then .inl ((), (1 : Fin 2))
    else .inr (.inl ⟨.inl (), rfl⟩)
  left_inv := by
    rintro (⟨⟨⟩, i⟩ | (⟨(⟨⟩ | ⟨⟩), h⟩ | c)) <;>
      first | exact isEmptyElim c | (change Fin 2 at i; fin_cases i <;> rfl) | rfl | cases h
  right_inv := by intro i; fin_cases i <;> rfl

/-- The binding and external red circles are the two boundaries of
one annulus (BHPW l.504–513). -/
def redBoundaryEquiv : (boundary.corners true).Boundary Unit ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) isEmptyElim)
  invFun i := if i = 0 then .inl ((), ()) else .inr (.inl ⟨.inr (), rfl⟩)
  left_inv := by
    rintro (⟨⟨⟩, ⟨⟩⟩ | (⟨(⟨⟩ | ⟨⟩), h⟩ | c)) <;>
      first | exact isEmptyElim c | rfl | cases h
  right_inv := by intro i; fin_cases i <;> rfl

/-- The positive side is the inner disk exactly for the positive
version of the detachment (BHPW l.504–523). -/
def blueFacets (positive : Bool) : FacetSurface (Fin 3) where
  Component := Bool
  genus _ := 0
  boundary i := if positive then decide (i = 0) else decide (i = 1)

/-- The actual tube prefoam, including its circular binding and cut
blue disk, blue annulus and red annulus (BHPW l.504–513). -/
def attached (positive : Bool) : WebPrefoam web where
  intervals := boundary.intervals
  BindingCircle := Unit
  corners := boundary.corners
  surface red := match red with
    | false => (blueFacets positive).reindexBoundary blueBoundaryEquiv
    | true => FacetSurface.connected _ 0
  dots _ := 0

/-- The detached blue and red disks with the same external boundary
(BHPW l.504–513). -/
def detached : WebPrefoam web := boundary.external.elementary (fun _ => 0)

/-- There are no external vertices, so every closing prefoam has the
same ordered blue boundary convention (BHPW l.478–487, 504–513). -/
def compatibleAttached (positive : Bool) : detached.CompatiblePrefoam :=
  ⟨attached positive, fun v => isEmptyElim v⟩

/-- The original detached prefoam in its compatible family
(BHPW l.504–513). -/
def compatibleDetached : detached.CompatiblePrefoam :=
  ⟨detached, fun v => isEmptyElim v⟩

variable (R : Type*) [CommRing R]


open Classical in
/-- A product on one facet can be computed by filtering its finite
boundary set (BHPW l.710–714, 730–747). -/
theorem facetBoundary_prod {A : Type} [Fintype A] {M : Type*} [CommMonoid M]
    (p : A → Prop) {F : Fintype {a // p a}} (f : A → M) :
    (∏ a ∈ @Finset.univ {a // p a} F, f a.val) = ∏ a : A, if p a then f a else 1 := by
  simpa only [Finset.prod_filter] using
    (Finset.prod_subtype (Finset.univ.filter p) (by simp) f).symm

/-- The disk counit in the trace-dual basis (BHPW l.710–714). -/
theorem blueTrace_dual (j : Fin 2) :
    blueTrace R (blueDual R j) = if j = 0 then 1 else 0 := by
  simpa [eq_comm] using blueDisk_basis_coefficient R 0 j

/-- Coefficients of the undotted blue disk and annulus, in the actual
three boundary coordinates (BHPW l.504–513, 710–714). -/
theorem blueFacets_state (positive : Bool) (i : Fin 3 → Fin 2) :
    (blueFacets positive).blueState R (fun _ => 0) i =
      if i (if positive then 0 else 1) = 0 then
        blueTrace R (blueDual R (i (if positive then 1 else 0)) * blueDual R (i 2))
      else 0 := by
  classical
  dsimp only [FacetSurface.blueState, blueStateCoefficient, blueFacets]
  simp only [Fintype.prod_bool, pow_zero, one_mul]
  rw [facetBoundary_prod
    (fun b : Fin 3 => (if positive then decide (b = 0) else decide (b = 1)) = true)
    (fun b => blueDual R (i b))]
  rw [facetBoundary_prod
    (fun b : Fin 3 => (if positive then decide (b = 0) else decide (b = 1)) = false)
    (fun b => blueDual R (i b))]
  cases positive <;> simp [Fin.prod_univ_succ, blueTrace_dual, ite_mul]

/-- The red annulus contributes minus one before binding contraction
(BHPW l.504–513, 710–714). -/
theorem attached_redState (positive : Bool) :
    ((attached positive).surface true).redState R = -1 := by
  simp only [attached, FacetSurface.redState, FacetSurface.connected, Fintype.prod_unique,
    redStateCoefficient, FacetSurface.boundaryCount]
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ => trivial)),
    Nat.card_congr redBoundaryEquiv]
  norm_num

/-- The original tube's state coefficient in its three cut-boundary
coordinates, with no closing test used (BHPW l.504–513, 728–747). -/
theorem cutState_attached (positive : Bool) (i : boundary.BlueIndex) :
    WebPrefoam.cutState R (attached positive) i =
      -(if i (.inl ((), (if positive then 0 else 1 : Fin 2))) = 0 then
        blueTrace R
          (blueDual R (i (.inl ((), (if positive then 1 else 0 : Fin 2)))) *
            blueDual R (i (.inr (.inl ⟨.inl (), rfl⟩)))) else 0) := by
  rw [WebPrefoam.cutState_apply, attached_redState]
  change -1 * ((blueFacets positive).reindexBoundary blueBoundaryEquiv).blueState R
    (fun _ => 0) i = _
  rw [FacetSurface.blueState_reindexBoundary]
  erw [blueFacets_state]
  cases positive <;> split_ifs <;> simp_all [blueBoundaryEquiv]

/-- All original cut-state coefficients are contracted with the ordered
binding to compute the external state (BHPW l.728–747). -/
theorem boundaryState_attached_sum (positive : Bool) :
    WebPrefoam.boundaryState R (attached positive) =
      ∑ i : Fin 3 → Fin 2,
        Finsupp.single (fun _ => i 2)
          (-(if i (if positive then 0 else 1) = 0 then
            blueTrace R (blueDual R (i (if positive then 1 else 0)) * blueDual R (i 2))
            else 0) * seam R (RankTwo.basis R (i 0)) (RankTwo.basis R (i 1)) 1) := by
  classical
  rw [WebPrefoam.boundaryState,
    ← Finsupp.univ_sum_single (WebPrefoam.cutState R (attached positive)),
    map_sum]
  change (∑ i : boundary.BlueIndex, boundary.contractCircularBindings R
    (Finsupp.single i (WebPrefoam.cutState R (attached positive) i))) = _
  refine Fintype.sum_equiv (ι := boundary.BlueIndex) (κ := Fin 3 → Fin 2)
    (M := boundary.external.State R)
    (blueBoundaryEquiv.arrowCongr (Equiv.refl (Fin 2))) _ _ (fun i => ?_)
  rw [WebCutBoundary.contractCircularBindings_single, cutState_attached]
  cases positive <;> simp only [Equiv.arrowCongr_apply, blueBoundaryEquiv,
    WebCutBoundary.bindingWeight, boundary, Fintype.prod_unique, Equiv.coe_fn_mk,
    Equiv.symm_mk, Bool.false_eq_true, ↓reduceIte, Fin.isValue, neg_mul,
    ite_mul, zero_mul, Finsupp.single_neg, neg_inj]
  all_goals congr 1
  all_goals funext b
  all_goals rcases b with ⟨b, j⟩ | (⟨(⟨⟩ | ⟨⟩), h⟩ | c)
  all_goals first | exact isEmptyElim b | exact isEmptyElim c | rfl | cases h

/-- Enumerate all three boundary basis indices, without specialization
of the coefficient ring (BHPW l.710–714, 728–747). -/
def tripleEquiv : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun i := (i 0, i 1, i 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv i := by funext j; fin_cases j <;> rfl
  right_inv t := by rcases t with ⟨a, b, c⟩; rfl

/-- Contracting the circular binding gives exactly the signed detached
disk state. The two signs are BHPW (2.9), l.504–523. -/
theorem boundaryState_attached (positive : Bool) :
    WebPrefoam.boundaryState R (attached positive) =
      (if positive then 1 else -1 : Coeff R) •
        WebPrefoam.boundaryState R detached := by
  rw [boundaryState_attached_sum]
  erw [WebPrefoam.boundaryState_elementary]
  rw [← tripleEquiv.symm.sum_comp]
  cases positive <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, tripleEquiv,
    seam_coordinates, blueTrace, RankTwo.sphereTrace_apply, e_def]
  all_goals rfl

/-- Both sides of detachment have the same external cut boundary,
so the scalar equality holds in every original whole-boundary closure,
including arbitrary facet genera, dots and internal bindings
(BHPW l.504–523, 728–747, 774). -/
theorem attached_eval (positive : Bool) (G : WebPrefoam web)
    (h : detached.BlueCornersCompatible G) :
    ((attached positive).closedWebComposite G h).eval R =
      (if positive then 1 else -1 : Coeff R) *
        (detached.closedWebComposite G h).eval R := by
  rw [WebPrefoam.closedWebComposite_eval_boundaryStatePairing,
    WebPrefoam.closedWebComposite_eval_boundaryStatePairing, boundaryState_attached]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- The original closing prefoam may also occupy the first argument;
this uses the independently assigned state, with no symmetry assumption
(BHPW l.504–523, 621–627, 728–747). -/
theorem attached_eval_right (positive : Bool) (G : WebPrefoam web)
    (h : detached.BlueCornersCompatible G) :
    (G.closedWebComposite (attached positive) (fun v s => (h v s).symm)).eval R =
      (if positive then 1 else -1 : Coeff R) *
        (G.closedWebComposite detached (fun v s => (h v s).symm)).eval R := by
  rw [WebPrefoam.closedWebComposite_eval_boundaryStatePairing,
    WebPrefoam.closedWebComposite_eval_boundaryStatePairing, boundaryState_attached]
  simp only [map_smul, smul_eq_mul]
  rfl

end ExoticS4.Gl2.Blanchet.TubeDetachment

namespace ExoticS4.Gl2.Blanchet.WebPrefoam

local instance : IsEmpty TubeDetachment.web.Vertex := inferInstanceAs (IsEmpty Empty)

variable (P : WebPrefoam TubeDetachment.web) (R : Type*) [CommRing R]

/-- The tube diagram in any ordered prefoam family on its local boundary
(BHPW (2.9), l.504–513). -/
def tubeAttached (positive : Bool) : P.CompatiblePrefoam :=
  ⟨TubeDetachment.attached positive, fun v => isEmptyElim v⟩

/-- The detached disks in the same family (BHPW l.504–513). -/
def tubeDetached : P.CompatiblePrefoam :=
  ⟨TubeDetachment.detached, fun v => isEmptyElim v⟩

/-- The red tube detachment as stated in BHPW (2.9), l.504–523,
with its two ordered signs. -/
def tubeRelation (positive : Bool) : P.WebCombinations R :=
  Finsupp.single (P.tubeAttached positive) 1 -
    (if positive then 1 else -1 : Coeff R) • Finsupp.single P.tubeDetached 1

/-- The actual tube's disk expansion is the signed detached diagram.
This is proved from the cut-surface state, before imposing a relation
(BHPW l.504–523, 728–747). -/
theorem boundaryDiskExpansion_tubeAttached (positive : Bool) :
    P.boundaryDiskExpansion R (P.tubeAttached positive) =
      (if positive then 1 else -1 : Coeff R) • Finsupp.single P.tubeDetached 1 := by
  change P.boundaryDiskMap R (P.tubeAttached positive)
    (boundaryState R (TubeDetachment.attached positive)) = _
  rw [TubeDetachment.boundaryState_attached, map_smul]
  erw [boundaryState_elementary]
  simp [boundaryDiskMap, Finsupp.lift_apply]
  rfl

/-- Both signs of the tube relation vanish in both evaluation radicals
against arbitrary compatible closures (BHPW (2.9), l.504–523, 774).
No nondegeneracy or embedded spanning hypothesis is used. -/
theorem tubeRelation_mem_radicals (positive : Bool) :
    P.tubeRelation R positive ∈ P.webRadical R ⊓ P.webClosingRadical R := by
  simpa only [tubeRelation, boundaryDiskExpansion_tubeAttached] using
    P.single_sub_expansion_mem_radicals R (P.tubeAttached positive)

/-- The original pairing vanishes on each tube difference in either
argument, with all closing genera, dots and bindings retained
(BHPW l.504–523, 728–747). -/
theorem webClosurePairing_tubeRelation (positive : Bool) (y : P.WebCombinations R) :
    P.webClosurePairing R (P.tubeRelation R positive) y = 0 ∧
      P.webClosurePairing R y (P.tubeRelation R positive) = 0 :=
  ⟨LinearMap.congr_fun (P.tubeRelation_mem_radicals R positive).1 y,
    LinearMap.congr_fun (P.tubeRelation_mem_radicals R positive).2 y⟩

/-- Add the two local tube relations (2.9) to the specified surface
relations on this boundary. This definition does not yet impose saddle
insertions (2.10), dot movement or embedded isotopy
(BHPW l.489–523). -/
def tubeSurfaceRelations : Submodule (Coeff R) (P.WebCombinations R) :=
  P.surfaceRelations R ⊔ Submodule.span (Coeff R) (Set.range (P.tubeRelation R))

/-- All relations in the enlarged local tube quotient lie in both
actual evaluation radicals (BHPW l.504–523, 728–747). -/
theorem tubeSurfaceRelations_le_radicals :
    P.tubeSurfaceRelations R ≤ P.webRadical R ⊓ P.webClosingRadical R := by
  refine sup_le (P.surfaceRelations_le_radicals R) (Submodule.span_le.mpr ?_)
  rintro x ⟨positive, rfl⟩
  exact P.tubeRelation_mem_radicals R positive

/-- The tube relation is not generated by the old sphere, dot and neck
relations. It changes the circular binding count, unlike every old
generator (BHPW l.489–523). -/
theorem tubeRelation_not_mem_surfaceRelations [Nontrivial R] (positive : Bool) :
    P.tubeRelation R positive ∉ P.surfaceRelations R := by
  have he : P.boundaryDiskExpansion R (P.tubeAttached positive) ≠ 0 := by
    rw [P.boundaryDiskExpansion_tubeAttached]
    cases positive <;> simp
  simpa only [tubeRelation, boundaryDiskExpansion_tubeAttached] using
    P.single_sub_expansion_not_mem_surfaceRelations R (P.tubeAttached positive)
      (by simp [tubeAttached, TubeDetachment.attached]) he

/-- The actual tube relations strictly enlarge the old relation
submodule over every nonzero commutative base ring (BHPW l.504–523). -/
theorem surfaceRelations_lt_tubeSurfaceRelations [Nontrivial R] :
    P.surfaceRelations R < P.tubeSurfaceRelations R := by
  refine lt_of_le_of_ne le_sup_left ?_
  intro h
  exact P.tubeRelation_not_mem_surfaceRelations R true
    (h ▸ (show P.tubeRelation R true ∈ P.tubeSurfaceRelations R from
      (show Submodule.span (Coeff R) (Set.range (P.tubeRelation R)) ≤
        P.tubeSurfaceRelations R from le_sup_right) (Submodule.subset_span ⟨true, rfl⟩)))

/-- The specified local quotient after adding both tube detachments.
This is still a preliminary quotient, rather than the embedded Hom
quotient of BHPW (2.19), l.616–620. -/
abbrev TubeSurfaceQuotient := P.WebCombinations R ⧸ P.tubeSurfaceRelations R

/-- The original generator's class in the enlarged local quotient
(BHPW l.489–523). -/
def tubeSurfaceClass (F : P.CompatiblePrefoam) : P.TubeSurfaceQuotient R :=
  (P.tubeSurfaceRelations R).mkQ (Finsupp.single F 1)

/-- The two tube detachments hold in the explicitly generated quotient,
not just in an evaluation-radical quotient (BHPW l.504–523). -/
theorem tubeSurfaceClass_attached (positive : Bool) :
    P.tubeSurfaceClass R (P.tubeAttached positive) =
      (if positive then 1 else -1 : Coeff R) • P.tubeSurfaceClass R P.tubeDetached := by
  have h := (Submodule.Quotient.mk_eq_zero (P.tubeSurfaceRelations R)).mpr
    ((show Submodule.span (Coeff R) (Set.range (P.tubeRelation R)) ≤
      P.tubeSurfaceRelations R from le_sup_right) (Submodule.subset_span ⟨positive, rfl⟩))
  simpa only [tubeRelation, ← Submodule.mkQ_apply, map_sub, map_smul,
    sub_eq_zero, tubeSurfaceClass] using h

/-- The previous genus/dot reduction remains valid modulo the enlarged
relation submodule. It leaves multiply bounded facets and other internal
bindings, so it does not assert the embedded cup-basis spanning theorem
(BHPW l.496–523, 775–779, 1007–1067). -/
theorem exists_reducedFacets_tubeRelation (x : P.WebCombinations R) :
    ∃ c : {F : P.CompatiblePrefoam // P.ReducedFacets F} →₀ Coeff R,
      x - c.sum (fun F a => Finsupp.single F.val a) ∈ P.tubeSurfaceRelations R := by
  obtain ⟨c, hc⟩ := P.exists_reducedFacets_relation R x
  exact ⟨c, (show P.surfaceRelations R ≤ P.tubeSurfaceRelations R from le_sup_left) hc⟩

/-- Actual closure descends through the enlarged local relation
submodule in both arguments (BHPW l.504–523, 728–747). -/
def tubeSurfaceClosurePairing :
    P.TubeSurfaceQuotient R →ₗ[Coeff R]
      P.TubeSurfaceQuotient R →ₗ[Coeff R] Coeff R :=
  (P.webClosurePairing R).liftQ₂ (P.tubeSurfaceRelations R) (P.tubeSurfaceRelations R)
    (fun _ hx => (P.tubeSurfaceRelations_le_radicals R hx).1)
    (fun _ hx => (P.tubeSurfaceRelations_le_radicals R hx).2)

/-- The descended pairing retains the original actual whole-web
closure on every generator (BHPW l.504–523, 728–747). -/
@[simp] theorem tubeSurfaceClosurePairing_class (F G : P.CompatiblePrefoam) :
    P.tubeSurfaceClosurePairing R (P.tubeSurfaceClass R F) (P.tubeSurfaceClass R G) =
      P.webClosurePairing R (Finsupp.single F 1) (Finsupp.single G 1) := rfl

end ExoticS4.Gl2.Blanchet.WebPrefoam

