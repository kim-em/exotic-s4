module

public import ExoticS4.Lib.Homological.DGCat.CohomologyBarFaces
public import ExoticS4.Lib.Homological.DGCat.ScalarLift

/-!
# A common lift for first-page and graded-pairing support

The scalar comparison on the graded pairing can be made on face cycles
before quotienting by the face boundaries (F l.3017–3022, 3039–3048).
-/

public section

namespace ExoticS4.DGCat

variable {k : Type} [Field k] {C : DGCat k} (M : C.RightModule) (L : C.LeftModule)
  {R : Type} [CommRing R] [Module R (barTensor M L).H] [∀ n, Module R (barLayer M L n).H]
  [Module R (barTensor M.cohomology L.cohomology).H]

/-- On face cycles the exterior scalar descends through the second-page
quotient and its inclusion into the graded pairing. -/
def GradedCycleScalar (r : R) : Prop :=
  ∀ n (z w : barPageOneCycles M L n), w.val = r • z.val →
    barPageTwoToGradedPairing M L n (barPageTwoClass M L n w) =
      r • barPageTwoToGradedPairing M L n (barPageTwoClass M L n z)

/-- Every exterior support prime of the strict bar supports a first length
page and the graded cap pairing. The graded comparison only needs to carry
the scalar on a face cycle to its class in the graded pairing. -/
theorem firstPage_and_gradedPairing_of_liftableScalars
    (lifts : ∀ r : R, r ∈ liftableScalars M L R)
    (graded : ∀ r : R, GradedCycleScalar M L r)
    (p : PrimeSpectrum R) (hp : p ∈ Module.support R (barTensor M L).H) :
    (∃ n, p ∈ Module.support R (barLayer M L n).H) ∧
      p ∈ Module.support R (barTensor M.cohomology L.cohomology).H := by
  choose f hlen hc ht hpage using fun r => (mem_liftableScalars_iff M L R r).mp (lifts r)
  refine ⟨exists_firstPage_of_mem_bar_support M L p hp f hlen hc ht hpage, ?_⟩
  by_contra h
  apply bar_notMem_support_of_gradedPairing M L p f hlen hc ht ?_ h hp
  intro r n ξ
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ ξ
  exact graded r n z (barPageOneCycleMap M L (f r) (hlen r) (hc r) n z) (hpage r n z.val)

/-- With compatible first-page lifts, the graded comparison also only needs
to be checked on the exterior algebra generators. -/
theorem gradedCycleScalar_of_adjoin [Algebra k R]
    [∀ n, IsScalarTower k R (barLayer M L n).H]
    [IsScalarTower k R (barTensor M.cohomology L.cohomology).H]
    (s : Set R) (generate : Algebra.adjoin k s = ⊤)
    (lifts : ∀ r : R, r ∈ liftableScalars M L R)
    (hs : ∀ r ∈ s, GradedCycleScalar M L r) (r : R) : GradedCycleScalar M L r := by
  have cycle (c : R) (n) (z : barPageOneCycles M L n) :
      ∃ w : barPageOneCycles M L n, w.val = c • z.val := by
    obtain ⟨f, hf, hc, _, hp⟩ := (mem_liftableScalars_iff M L R c).mp (lifts c)
    exact ⟨barPageOneCycleMap M L f hf hc n z, hp n z.val⟩
  have hr : r ∈ Algebra.adjoin k s := by rw [generate]; trivial
  induction hr using Algebra.adjoin_induction with
  | mem c hc => exact hs c hc
  | algebraMap c =>
    intro n z w hw
    rw [algebraMap_smul] at hw ⊢
    have eq : w = c • z := Subtype.ext hw
    rw [eq, map_smul, map_smul]
  | add c d _ _ hc hd =>
    intro n z w hw
    obtain ⟨u, hu⟩ := cycle c n z
    obtain ⟨v, hv⟩ := cycle d n z
    have eq : w = u + v := Subtype.ext (hw.trans ((add_smul c d z.val).trans
      (congrArg₂ (· + ·) hu.symm hv.symm)))
    rw [eq, map_add, map_add, hc n z u hu, hd n z v hv, add_smul]
  | mul c d _ _ hc hd =>
    intro n z w hw
    obtain ⟨u, hu⟩ := cycle d n z
    have hw' : w.val = c • u.val := by rw [hw, mul_smul, hu]
    rw [hc n u w hw', hd n z u hu, mul_smul]

end ExoticS4.DGCat
