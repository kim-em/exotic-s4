import ExoticS4.Lib.Homological.DGCat.BarStringCohomology
import ExoticS4.Paper.Sewing.ExternalLaurentPoint

/-!
# Factor insertions in a marked bar string

The length layer uses the ordered positive cap, suspended arrows, and negative cap
of F l.3017–3019. Its fixed-string subspace is the image of the tensor product of
these cohomologies under the bar Künneth map.
-/

namespace ExoticS4.MarkedInitialSewing

open DGCat
open scoped DirectSum TensorProduct

deriving instance DecidableEq for StringFactor

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {T : ThomModel}
  {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
  {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T}
  (S : MarkedInitialSewing Y P) {m : ℕ} (a : Fin (m + 1) → S.localized.Obj)

private noncomputable def capWithTail :
    (S.pos.obj (a 0)).H →ₗ[k] (barT S.neg.cohomology m (a 0)).V →ₗ[k]
      (barLayer S.pos S.neg m).H :=
  LinearMap.compr₂ (layerGen S.pos.cohomology (barT S.neg.cohomology m) (a 0))
    (barLayerCohomology S.pos S.neg m).toLinearMap

private noncomputable def pureWord (x : ∀ j, (S.stringFactorComplex a j).H) :
    (barLayer S.pos S.neg m).H :=
  S.capWithTail a (x .positive) (stringTail S.neg a (fun j => x (.arrow j)) (x .negative))

private theorem exists_pureWord_slot (x : ∀ j, (S.stringFactorComplex a j).H) (j : StringFactor m) :
    ∃ ℓ : (S.stringFactorComplex a j).H →ₗ[k] (barLayer S.pos S.neg m).H,
      ∀ y, ℓ y = S.pureWord a (Function.update x j y) := by
  cases j with
  | positive =>
    refine ⟨(S.capWithTail a).flip (stringTail S.neg a (fun t => x (.arrow t)) (x .negative)),
      fun y => ?_⟩
    simp [pureWord, Function.update]
    rfl
  | negative =>
    refine ⟨(S.capWithTail a (x .positive)).comp (stringTail S.neg a (fun t => x (.arrow t))),
      fun y => ?_⟩
    simp [pureWord, Function.update]
    rfl
  | arrow j =>
    obtain ⟨ℓ, hℓ⟩ := exists_stringTail_slot S.neg a (fun t => x (.arrow t)) (x .negative) j
    refine ⟨(S.capWithTail a (x .positive)).comp ℓ, fun y => ?_⟩
    have h : (fun t => Function.update x (.arrow j) y (.arrow t)) =
        Function.update (fun t => x (.arrow t)) j y := by
      funext t
      by_cases ht : t = j
      · subst t
        simp
      · rw [Function.update_of_ne ht, Function.update_of_ne (by simpa using ht)]
    simp only [pureWord, h, Function.update_of_ne (by simp :
      StringFactor.positive ≠ .arrow j), Function.update_of_ne (by simp :
      StringFactor.negative ≠ .arrow j)]
    exact congrArg (S.capWithTail a (x .positive)) (hℓ y)

/-- The Künneth class of an ordered pure word on a fixed marked tuple of objects,
multilinear in the cohomology class of every cap and every adjacent Hom. -/
noncomputable def stringWord :
    (Π j, (S.stringFactorComplex a j).H) →ₘₗ[k] (barLayer S.pos S.neg m).H :=
  MultilinearMap.mk' (S.pureWord a) (fun x j u v => by
    obtain ⟨ℓ, h⟩ := S.exists_pureWord_slot a x j
    rw [← h, ← h, ← h, map_add]) (fun x j c u => by
    obtain ⟨ℓ, h⟩ := S.exists_pureWord_slot a x j
    rw [← h, ← h, map_smul]
    rfl)

/-- The image of the specified string in the cohomology of the actual length layer. -/
noncomputable abbrev stringTerm : Submodule k (barLayer S.pos S.neg m).H :=
  (PiTensorProduct.lift (S.stringWord a)).range

/-- The pure Künneth class with codomain restricted to its own string. -/
noncomputable def placedWord (x : ∀ j, (S.stringFactorComplex a j).H) : S.stringTerm a :=
  (PiTensorProduct.lift (S.stringWord a)).rangeRestrict (PiTensorProduct.tprod k x)

/-- On a pure tensor, the comparison applies the bar Künneth map to the
positive cap followed by its actual ordered arrow and negative-cap word. -/
theorem placedWord_val (x : ∀ j, (S.stringFactorComplex a j).H) :
    (S.placedWord a x).val = barLayerCohomology S.pos S.neg m
      (layerGen S.pos.cohomology (barT S.neg.cohomology m) (a 0) (x .positive)
        (stringTail S.neg a (fun j => x (.arrow j)) (x .negative))) :=
  PiTensorProduct.lift.tprod (φ := S.stringWord a) x

variable (j : StringFactor m) (R : Type) [CommRing R] [Module R (S.stringFactorComplex a j).H]
  [Module R (S.stringTerm a)]

/-- Insertion in slot `j` intertwines the prescribed action on this factor
with the action on the fixed-string term. This is an equation on pure words. -/
def SlotAction : Prop :=
  ∀ (x : ∀ i, (S.stringFactorComplex a i).H) (r : R) (y : (S.stringFactorComplex a j).H),
    S.placedWord a (Function.update x j (r • y)) = r • S.placedWord a (Function.update x j y)

/-- The ground-field action satisfies the slot equation by multilinearity. -/
theorem slotAction_ground : S.SlotAction a j k := by
  intro x c y
  apply Subtype.ext
  exact (congrArg (PiTensorProduct.lift (S.stringWord a))
    ((PiTensorProduct.tprod k).map_update_smul x j c y)).trans (map_smul _ c _)

variable (h : S.SlotAction a j R)

open Classical in
/-- Insert one factor class while fixing all other entries, then sum over the
finite support of a family. -/
noncomputable def factorInsertion :
    (⨁ _ : (∀ i, (S.stringFactorComplex a i).H), (S.stringFactorComplex a j).H) →ₗ[R]
      S.stringTerm a :=
  DirectSum.toModule R _ _ fun x =>
    { toFun := fun y => S.placedWord a (Function.update x j y)
      map_add' := fun u v => by
        apply Subtype.ext
        exact (congrArg (PiTensorProduct.lift (S.stringWord a))
          ((PiTensorProduct.tprod k).map_update_add x j u v)).trans (map_add _ _ _)
      map_smul' := h x }

/-- Every fixed-string class is a finite sum of insertions from any specified
factor. The field scalar of a pure tensor is absorbed in that very factor. -/
theorem factorInsertion_surjective : Function.Surjective (S.factorInsertion a j R h) := by
  classical
  intro z
  obtain ⟨t, ht⟩ := z.property
  suffices hh : ∀ t, (PiTensorProduct.lift (S.stringWord a)).rangeRestrict t ∈
      (S.factorInsertion a j R h).range by
    apply LinearMap.mem_range.mp
    simpa only [show (PiTensorProduct.lift (S.stringWord a)).rangeRestrict t = z from
      Subtype.ext ht] using hh t
  intro t
  induction t using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    refine ⟨DirectSum.lof R _ _ x (c • x j), ?_⟩
    rw [factorInsertion, DirectSum.toModule_lof]
    apply Subtype.ext
    exact congrArg (PiTensorProduct.lift (S.stringWord a))
      (((PiTensorProduct.tprod k).map_update_smul x j c (x j)).trans
        (by rw [Function.update_eq_self]; rfl))
  | add s t hs ht =>
    rw [map_add]
    exact (S.factorInsertion a j R h).range.add_mem hs ht

/-- A prime supporting the exterior action on the actual fixed string gives one
prime supporting all its factor cohomologies. The only slot comparison is the
geometric symbol action on pure Künneth words (F l.3001–3008, 3027–3034). -/
theorem exists_commonPrime_of_stringTerm
    (rings : StringFactor m → Type) [∀ i, CommRing (rings i)]
    [∀ i, Module (rings i) (S.stringFactorComplex a i).H]
    {A V : Type} [CommRing A] [CommRing V] [Algebra A V]
    [Module A (S.stringTerm a)] [Module V (S.stringTerm a)] [IsScalarTower A V (S.stringTerm a)]
    [∀ i, Algebra (rings i) V] [∀ i, Module (rings i) (S.stringTerm a)]
    [∀ i, IsScalarTower (rings i) V (S.stringTerm a)]
    (actions : ∀ i, S.SlotAction a i (rings i)) (p : PrimeSpectrum A)
    (hp : p ∈ Module.support A (S.stringTerm a)) :
    ∃ q ∈ Module.support V (S.stringTerm a), (q.comap (algebraMap A V)).asIdeal ≤ p.asIdeal ∧
      ∀ i, q.comap (algebraMap (rings i) V) ∈ Module.support (rings i)
        (S.stringFactorComplex a i).H :=
  S.exists_commonPrime_of_factor_surjections a rings (fun _ => ∀ i, (S.stringFactorComplex a i).H)
    (fun i => S.factorInsertion a i (rings i) (actions i))
    (fun i => S.factorInsertion_surjective a i (rings i) (actions i)) p hp

end ExoticS4.MarkedInitialSewing
