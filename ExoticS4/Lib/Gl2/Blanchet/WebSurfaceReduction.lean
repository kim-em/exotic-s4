module

public import ExoticS4.Lib.Gl2.Blanchet.WebSphereRelations

/-!
# Reduction of facet genera and dots modulo surface relations

Dot reduction and nonseparating neck cutting give spanning by abstract
prefoams whose facets have genus zero and whose blue facets have at most
one dot (BHPW (2.7)–(2.8), l.496–502, l.775–779). The quotient here is by
the explicitly generated `surfaceRelations`, not by an evaluation radical.
Boundary attachments and all binding data remain arbitrary. Multiply
bounded facets and internal bindings still have to be reduced before the
embedded cup-basis theorem (l.594–595) and rounding (l.616–620).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Blanchet

namespace FacetSurface

/-- Prescribing a facet's original genus retains the surface
(BHPW l.496–498). -/
@[simp] theorem genusAt_self {B : Type} [Fintype B] (S : FacetSurface B)
    (K : S.Component) : S.genusAt K (S.genus K) = S := by
  classical
  simp only [genusAt, Function.update_eq_self]

end FacetSurface

namespace WebPrefoam

variable {W : BicoloredWeb} (P : WebPrefoam W) (R : Type*) [CommRing R]

/-- The quotient by the specified abstract sphere, dot and neck relations.
This does not impose embedded isotopy or red detachment
(BHPW l.489–520, 757–779). -/
abbrev SurfaceQuotient := P.WebCombinations R ⧸ P.surfaceRelations R

/-- The class of an actual compatible abstract prefoam modulo the specified
surface relations (BHPW l.489–502, 775–779). -/
def surfaceClass (F : P.CompatiblePrefoam) : P.SurfaceQuotient R :=
  (P.surfaceRelations R).mkQ (Finsupp.single F 1)

/-- Nonseparating neck cutting and dot reduction have eliminated the facet
genera and higher dots; no condition on boundary counts or bindings is
imposed (BHPW l.496–502, 775–779). -/
def ReducedFacets (F : P.CompatiblePrefoam) : Prop :=
  (∀ K, (F.val.surface false).genus K = 0) ∧
  (∀ K, F.val.dots K ≤ 1) ∧
  (∀ K, (F.val.surface true).genus K = 0)

/-- The facet dot and handle relations are among the specified surface
relations (BHPW l.496–502). -/
theorem facetRelations_le_surfaceRelations : P.facetRelations R ≤ P.surfaceRelations R :=
  le_sup_left.trans le_sup_left

/-- Dot reduction already holds in the explicit relation quotient,
independently of the closure pairing (BHPW l.500–502). -/
theorem surfaceClass_dotAt (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (d : ℕ) :
    P.surfaceClass R (P.dotAt F K (d + 2)) =
      (MvPolynomial.X 0 : Coeff R) • P.surfaceClass R (P.dotAt F K (d + 1)) -
      (MvPolynomial.X 1 : Coeff R) • P.surfaceClass R (P.dotAt F K d) := by
  have h := (Submodule.Quotient.mk_eq_zero (P.surfaceRelations R)).mpr
    (P.facetRelations_le_surfaceRelations R
      (Submodule.subset_span (FacetRelation.dot (R := R) F K d)))
  simp only [dotRelation, ← Submodule.mkQ_apply, map_add, map_sub, map_smul] at h
  exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp ((sub_add_eq_add_sub _ _ _).symm.trans h))

/-- Blue neck cutting reduces a handle in the explicit relation quotient,
retaining both dot terms (BHPW l.496–498, 775–779). -/
theorem surfaceClass_blueHandle (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (g d : ℕ) :
    P.surfaceClass R (P.withBlueFacetGenusDots F K (g + 1) d) =
      (2 : Coeff R) • P.surfaceClass R (P.withBlueFacetGenusDots F K g (d + 1)) -
      (MvPolynomial.X 0 : Coeff R) •
        P.surfaceClass R (P.withBlueFacetGenusDots F K g d) := by
  have h := (Submodule.Quotient.mk_eq_zero (P.surfaceRelations R)).mpr
    (P.facetRelations_le_surfaceRelations R
      (Submodule.subset_span (FacetRelation.blueHandle (R := R) F K g d)))
  simp only [blueHandleRelation, ← Submodule.mkQ_apply, map_add, map_sub, map_smul] at h
  exact eq_sub_iff_add_eq.mpr (sub_eq_zero.mp ((sub_add_eq_add_sub _ _ _).symm.trans h))

/-- A red handle changes the sign in the explicit relation quotient
(BHPW l.496–498, 775–779). -/
theorem surfaceClass_redHandle (F : P.CompatiblePrefoam)
    (K : (F.val.surface true).Component) (g : ℕ) :
    P.surfaceClass R (P.withRedFacetGenus F K (g + 1)) =
      -P.surfaceClass R (P.withRedFacetGenus F K g) := by
  have h := (Submodule.Quotient.mk_eq_zero (P.surfaceRelations R)).mpr
    (P.facetRelations_le_surfaceRelations R
      (Submodule.subset_span (FacetRelation.redHandle (R := R) F K g)))
  simpa only [redHandleRelation, ← Submodule.mkQ_apply, map_add,
    surfaceClass, add_eq_zero_iff_eq_neg] using h

open Classical in
/-- The nonnegative weight decreased by every dot or handle reduction.
Blue genus has weight two so that replacing a handle by a dot decreases it
(BHPW l.496–502, 775–779). -/
def reductionWeight (F : P.CompatiblePrefoam) : ℕ :=
  2 * (∑ K, (F.val.surface false).genus K) + (∑ K, F.val.dots K) +
    ∑ K, (F.val.surface true).genus K

/-- Prescribing the original number of dots leaves the prefoam unchanged
(BHPW l.500–502). -/
@[simp] theorem dotAt_self (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) : P.dotAt F K (F.val.dots K) = F := by
  classical
  simp only [dotAt, withBlueDots, Function.update_eq_self]

/-- Prescribing the original blue decorations leaves the prefoam unchanged
(BHPW l.496–502). -/
theorem withBlueFacetGenusDots_self (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) :
    P.withBlueFacetGenusDots F K ((F.val.surface false).genus K) (F.val.dots K) = F := by
  classical
  rcases F with ⟨⟨i, B, c, s, d⟩, h⟩
  dsimp only [withBlueFacetGenusDots]
  simp only [Subtype.mk.injEq, WebPrefoam.mk.injEq, heq_eq_eq, true_and,
    Function.update_eq_self, and_true]
  funext red
  cases red <;> simp only [FacetSurface.genusAt_self]

/-- Prescribing the original red genus leaves the prefoam unchanged
(BHPW l.496–498). -/
@[simp] theorem withRedFacetGenus_self (F : P.CompatiblePrefoam)
    (K : (F.val.surface true).Component) :
    P.withRedFacetGenus F K ((F.val.surface true).genus K) = F := by
  classical
  rcases F with ⟨⟨i, B, c, s, d⟩, h⟩
  dsimp only [withRedFacetGenus]
  simp only [Subtype.mk.injEq, WebPrefoam.mk.injEq, heq_eq_eq, true_and, and_true]
  funext red
  cases red <;> simp only [FacetSurface.genusAt_self]

open Classical in
/-- Lowering the dot number on one facet decreases the reduction weight
by exactly that change (BHPW l.500–502). -/
theorem reductionWeight_dotAt (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (d : ℕ) :
    P.reductionWeight (P.dotAt F K d) + F.val.dots K = P.reductionWeight F + d := by
  have h := Finset.sum_erase_add Finset.univ F.val.dots (Finset.mem_univ K)
  simp only [reductionWeight, dotAt, withBlueDots, Finset.sum_update_of_mem
    (Finset.mem_univ K), Finset.sdiff_singleton_eq_erase]
  omega

open Classical in
/-- The exact change of weight under blue genus and dot replacement
(BHPW l.496–502, 775–779). -/
theorem reductionWeight_blueFacet (F : P.CompatiblePrefoam)
    (K : (F.val.surface false).Component) (g d : ℕ) :
    P.reductionWeight (P.withBlueFacetGenusDots F K g d) +
      2 * (F.val.surface false).genus K + F.val.dots K =
        P.reductionWeight F + 2 * g + d := by
  have h := And.intro
    (Finset.sum_erase_add Finset.univ (F.val.surface false).genus (Finset.mem_univ K))
    (Finset.sum_erase_add Finset.univ F.val.dots (Finset.mem_univ K))
  simp only [reductionWeight, withBlueFacetGenusDots, FacetSurface.genusAt,
    Finset.sum_update_of_mem (Finset.mem_univ K), Finset.sdiff_singleton_eq_erase]
  omega

open Classical in
/-- The exact change of weight under red genus replacement
(BHPW l.496–498, 775–779). -/
theorem reductionWeight_redFacet (F : P.CompatiblePrefoam)
    (K : (F.val.surface true).Component) (g : ℕ) :
    P.reductionWeight (P.withRedFacetGenus F K g) + (F.val.surface true).genus K =
      P.reductionWeight F + g := by
  have h := Finset.sum_erase_add Finset.univ (F.val.surface true).genus (Finset.mem_univ K)
  simp only [reductionWeight, withRedFacetGenus, FacetSurface.genusAt,
    Finset.sum_update_of_mem (Finset.mem_univ K), Finset.sdiff_singleton_eq_erase]
  omega

/-- Every prefoam class belongs to any submodule containing the classes
with reduced facets. This is reduction modulo the specified dot and neck
relations, not reduction modulo an evaluation radical
(BHPW l.496–502, 775–779). -/
theorem surfaceClass_mem_of_reduced (M : Submodule (Coeff R) (P.SurfaceQuotient R))
    (hM : ∀ F, P.ReducedFacets F → P.surfaceClass R F ∈ M)
    (F : P.CompatiblePrefoam) : P.surfaceClass R F ∈ M := by
  classical
  induction F using (measure P.reductionWeight).wf.induction with
  | h F ih =>
    by_cases hF : P.ReducedFacets F
    · exact hM F hF
    · simp only [ReducedFacets, not_and_or, not_forall, not_le] at hF
      rcases hF with ⟨K, hK⟩ | ⟨K, hK⟩ | ⟨K, hK⟩
      · obtain ⟨g, hg⟩ := Nat.exists_eq_succ_of_ne_zero hK
        have hrel := P.surfaceClass_blueHandle R F K g (F.val.dots K)
        change (F.val.surface false).genus K = g + 1 at hg
        rw [← hg, P.withBlueFacetGenusDots_self] at hrel
        have hw := And.intro (P.reductionWeight_blueFacet F K g (F.val.dots K + 1))
          (P.reductionWeight_blueFacet F K g (F.val.dots K))
        rw [hrel]
        exact M.sub_mem
          (M.smul_mem _ (ih _ (show P.reductionWeight _ < P.reductionWeight F by omega)))
          (M.smul_mem _ (ih _ (show P.reductionWeight _ < P.reductionWeight F by omega)))
      · obtain ⟨d, hd⟩ : ∃ d, F.val.dots K = d + 2 :=
          ⟨F.val.dots K - 2, by omega⟩
        have hrel := P.surfaceClass_dotAt R F K d
        rw [← hd, P.dotAt_self] at hrel
        have hw := And.intro (P.reductionWeight_dotAt F K (d + 1))
          (P.reductionWeight_dotAt F K d)
        rw [hrel]
        exact M.sub_mem
          (M.smul_mem _ (ih _ (show P.reductionWeight _ < P.reductionWeight F by omega)))
          (M.smul_mem _ (ih _ (show P.reductionWeight _ < P.reductionWeight F by omega)))
      · obtain ⟨g, hg⟩ := Nat.exists_eq_succ_of_ne_zero hK
        have hrel := P.surfaceClass_redHandle R F K g
        change (F.val.surface true).genus K = g + 1 at hg
        rw [← hg, P.withRedFacetGenus_self] at hrel
        have hw := P.reductionWeight_redFacet F K g
        rw [hrel]
        exact M.neg_mem (ih _ (show P.reductionWeight _ < P.reductionWeight F by omega))

/-- Classes with genus-zero facets and at most one dot on each blue facet
span the entire specified surface-relation quotient, over every commutative
base ring (BHPW l.496–502, 775–779). This is preliminary to the cup basis:
boundary counts and internal bindings have not been reduced. -/
theorem span_reducedFacets :
    Submodule.span (Coeff R) (Set.range (fun F : {F : P.CompatiblePrefoam //
      P.ReducedFacets F} => P.surfaceClass R F.val)) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  obtain ⟨x, rfl⟩ := (P.surfaceRelations R).mkQ_surjective y
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | single F a =>
    rw [← Finsupp.smul_single_one F a, map_smul]
    exact Submodule.smul_mem _ a
      (P.surfaceClass_mem_of_reduced R _
        (fun G hG => Submodule.subset_span
          (s := Set.range (fun H : {H : P.CompatiblePrefoam // P.ReducedFacets H} =>
            P.surfaceClass R H.val)) ⟨⟨G, hG⟩, rfl⟩) F)

/-- Every class admits a finite expansion with reduced facets. Coefficients
are in the original equivariant ring; no field or characteristic assumption
is needed (BHPW l.496–502, 775–779). -/
theorem exists_reducedFacets_expansion (x : P.SurfaceQuotient R) :
    ∃ c : {F : P.CompatiblePrefoam // P.ReducedFacets F} →₀ Coeff R,
      c.sum (fun F a => a • P.surfaceClass R F.val) = x := by
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp
    (show x ∈ Submodule.span (Coeff R) (Set.range (fun F :
      {F : P.CompatiblePrefoam // P.ReducedFacets F} => P.surfaceClass R F.val))
      from P.span_reducedFacets R ▸ Submodule.mem_top)

/-- The difference from a finite reduced expansion lies in the explicitly
generated surface relations. This states reduction in the original free
prefoam module, without invoking an evaluation radical
(BHPW l.496–502, 775–779). -/
theorem exists_reducedFacets_relation (x : P.WebCombinations R) :
    ∃ c : {F : P.CompatiblePrefoam // P.ReducedFacets F} →₀ Coeff R,
      x - c.sum (fun F a => Finsupp.single F.val a) ∈ P.surfaceRelations R := by
  obtain ⟨c, hc⟩ := P.exists_reducedFacets_expansion R ((P.surfaceRelations R).mkQ x)
  refine ⟨c, (Submodule.Quotient.eq _).mp ?_⟩
  simpa only [← Submodule.mkQ_apply, Finsupp.sum, map_sum,
    surfaceClass, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] using hc.symm

/-- Actual whole-boundary closure descends through the specified surface
relations in both arguments, using their previously proved vanishing
against arbitrary compatible closures (BHPW l.730–747, 757–779). -/
def surfaceClosurePairing :
    P.SurfaceQuotient R →ₗ[Coeff R] P.SurfaceQuotient R →ₗ[Coeff R] Coeff R :=
  (P.webClosurePairing R).liftQ₂ (P.surfaceRelations R) (P.surfaceRelations R)
    (fun _ hx => (P.surfaceRelations_le_radicals R hx).1)
    (fun _ hx => (P.surfaceRelations_le_radicals R hx).2)

/-- Closing two surface-relation classes evaluates the original two
prefoams, with their original genera, dots and ordered bindings
(BHPW l.730–747, 757–779). -/
@[simp] theorem surfaceClosurePairing_surfaceClass (F G : P.CompatiblePrefoam) :
    P.surfaceClosurePairing R (P.surfaceClass R F) (P.surfaceClass R G) =
      P.webClosurePairing R (Finsupp.single F 1) (Finsupp.single G 1) := rfl

/-- The same finite reduced expansion preserves every original closing
test in both arguments. The closing prefoams retain arbitrary genera,
dots, boundary counts and bindings (BHPW l.730–747, 757–779). -/
theorem exists_reducedFacets_closure_expansion (x : P.WebCombinations R) :
    ∃ c : {F : P.CompatiblePrefoam // P.ReducedFacets F} →₀ Coeff R,
      x - c.sum (fun F a => Finsupp.single F.val a) ∈ P.surfaceRelations R ∧
      ∀ y : P.WebCombinations R,
        P.webClosurePairing R x y =
          P.webClosurePairing R (c.sum (fun F a => Finsupp.single F.val a)) y ∧
        P.webClosurePairing R y x =
          P.webClosurePairing R y (c.sum (fun F a => Finsupp.single F.val a)) := by
  obtain ⟨c, hc⟩ := P.exists_reducedFacets_relation R x
  refine ⟨c, hc, fun y => ?_⟩
  simpa only [map_sub, LinearMap.sub_apply, sub_eq_zero] using
    P.webClosurePairing_surfaceRelations R _ y hc

end WebPrefoam

end ExoticS4.Gl2.Blanchet
