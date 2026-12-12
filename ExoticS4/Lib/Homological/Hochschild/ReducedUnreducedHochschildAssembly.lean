module

public import ExoticS4.Lib.Homological.Hochschild.Words
public import ExoticS4.Lib.Homological.Hochschild.Chains
public import ExoticS4.Lib.Homological.Hochschild.Boundary
public import ExoticS4.Lib.Homological.Hochschild.Differential
public import ExoticS4.Lib.Homological.Hochschild.Complex
public import ExoticS4.Lib.Homological.Hochschild.Grading
public import ExoticS4.Lib.Homological.Hochschild.TensorCoordinates
public import ExoticS4.Lib.Homological.Hochschild.Unreduced
public import ExoticS4.Lib.Homological.Hochschild.UnreducedBoundary
public import ExoticS4.Lib.Homological.Hochschild.UnreducedDifferential
public import ExoticS4.Lib.Homological.Hochschild.UnreducedGrading
public import ExoticS4.Lib.Homological.Hochschild.UnreducedInclusion
public import ExoticS4.Lib.Homological.Hochschild.UnreducedUnits

/-!
# Reduced and unreduced cyclic Hochschild bar assembly

This pure-library assembly unifies the thirteen core cyclic Hochschild leaf modules
(`Words`, `Chains`, `Boundary`, `Differential`, `Complex`, `Grading`, `TensorCoordinates`,
`Unreduced`, `UnreducedBoundary`, `UnreducedDifferential`, `UnreducedGrading`,
`UnreducedInclusion`, and `UnreducedUnits`) corresponding to Paper X, lines 3980–3984 and
4001–4007:

1. **`PositiveCyclicBarComplexPackage`** (`Words`, `Chains`, `Boundary`, `Differential`,
   `Complex`): arrow and path weight/length invariants (`length_le_weight`, `h_nonpos`,
   `delta_nonneg`), multilinear tensor relations (zero/negation/finite-sum laws and universal
   property), all-length cyclic face cancellation (`totalTail_sq`, `first_identity`,
   `rawBoundary_sq`, anti-commutators with `firstMap` and `totalTail`), explicit low-length
   boundaries and `HH₀` positive-weight trace relations, and the bigraded `GComplex`
   structure with chain-level and cohomology-level support bounds (`CohHLE 0`, `CohGE 0`).
2. **`BigradedProjectorCoordinatePackage`** (`Grading`, `TensorCoordinates`) and
   **`FieldCoordinateNonvanishingPackage`**: internal bigrading decomposition (`chainDecomp`,
   `project`, `parity`), projector idempotence/orthogonality and shift-intertwining with
   `boundary`, ordered slot refinement (`projectSlots`, `slotComponent`), `SlotReader`
   coordinate functionals (`readTensor`), and over a field, nonvanishing, arbitrary-family
   linear independence on distinct ordered slots in homogeneous summands, and first internal
   face detection.
3. **`UnreducedCyclicBarPackage`** (`Unreduced`, `UnreducedBoundary`, `UnreducedDifferential`,
   `UnreducedGrading`): unreduced path positivity/degeneracy characterization, all-length
   unreduced face cancellation (`Unreduced.rawBoundary_sq`), unreduced bidegree projectors,
   parity, and `GComplex` support bounds, degenerate-normalization vanishing
   (`normalizedTensor_degenerate`), bidegree-preserving projections (`project_mem_degree`),
   and the bidegree-compatible direct-sum splitting `Unreduced.Chains C = range insert ⊕ deg`.
4. **`NormalizedSubcomplexUnitContractionPackage`** (`UnreducedInclusion`, `UnreducedUnits`):
   injective degree-preserving chain embedding `insertHom` (`boundaryEval_forget`,
   `boundary_insert`), differential compression `project ∘ boundary ∘ insert = boundary`,
   unit-insertion open-bar contraction (`Arrow.unit`, `unitInsertion_contraction`), strict
   acyclicity (`ker = range`) of the open unreduced bar complex, and the exact cyclic
   chain-map identity `rawBoundary ∘ closeMap ∘ unitInsertion = closeMap ∘ unitInsertion ∘ tailMap`.
5. **`ReducedUnreducedHochschildMasterPackage`** and top-level unifying master theorems
   connecting all four packages over commutative rings and fields.
-/

@[expose] public noncomputable section

namespace ExoticS4.Hochschild.ReducedUnreducedHochschildAssembly

open DirectSum
open ExoticS4
open ExoticS4.Hochschild

/-! ## Section 1: Bigraded cohomology support helpers and arrow/path invariants -/

section BigradedSupportHelpers

variable {k : Type} [CommRing k]

/-- If a bigraded complex vanishes in chain bidegree `(h, q)`, its cohomology in bidegree
`(h, q)` vanishes. -/
theorem hdeg_eq_bot_of_deg_eq_bot (A : GComplex k) {h q : ℤ} (hdeg : A.deg h q = ⊥) :
    A.Hdeg h q = ⊥ := by
  unfold GComplex.Hdeg
  rw [hdeg, Submodule.comap_bot, Submodule.ker_subtype, Submodule.map_bot]

/-- If `H^{h, n - h}(A) = 0` for all `h`, then the diagonal cohomology `H_δ^n(A)` vanishes. -/
theorem hδ_eq_bot_of_hdeg_eq_bot (A : GComplex k) {n : ℤ}
    (h : ∀ a : ℤ, A.Hdeg a (n - a) = ⊥) : A.Hδ n = ⊥ := by
  unfold GComplex.Hδ
  simp [h]

/-- A homogeneous cocycle of bidegree `(h, q)` represents a class in `H^{h, q}`. -/
theorem cls_mem_Hdeg (A : GComplex k) {h q : ℤ} {x : A.V} (hx : A.d x = 0)
    (hdeg : x ∈ A.deg h q) : A.cls x hx ∈ A.Hdeg h q :=
  Submodule.mem_map_of_mem (show (⟨x, hx⟩ : A.cocycles) ∈ (A.deg h q).comap A.cocycles.subtype
    from hdeg)

/-- A cocycle represents the zero cohomology class iff it is a coboundary. -/
theorem cls_eq_zero_iff (A : GComplex k) {x : A.V} (hx : A.d x = 0) :
    A.cls x hx = 0 ↔ x ∈ A.coboundaries := by
  unfold GComplex.cls
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

/-- Two cocycles whose difference is a coboundary represent the same cohomology class. -/
theorem cls_eq_of_sub_mem_coboundaries (A : GComplex k) {x y : A.V}
    (hx : A.d x = 0) (hy : A.d y = 0) (hxy : x - y ∈ A.coboundaries) :
    A.cls x hx = A.cls y hy := by
  unfold GComplex.cls
  rw [Submodule.Quotient.eq]
  exact hxy

/-- Evaluating `φ.mapH` on a cocycle class applies `φ.f` to the representative. -/
theorem mapH_cls {A B : GComplex k} (φ : GComplex.Hom A B) {x : A.V} (hx : A.d x = 0) :
    φ.mapH (A.cls x hx) =
      B.cls (φ.f x) (by rw [← φ.comm_apply, hx, map_zero]) :=
  rfl

/-- A chain map of bidegree `(0, 0)` preserves each cohomology bidegree `H^{h, q}`. -/
theorem mapH_mem_Hdeg {A B : GComplex k} (φ : GComplex.Hom A B) {h q : ℤ}
    {ξ : A.H} (hξ : ξ ∈ A.Hdeg h q) : φ.mapH ξ ∈ B.Hdeg h q := by
  rcases hξ with ⟨⟨x, hx⟩, hdeg, rfl⟩
  have hdx : B.d (φ.f x) = 0 := by
    rw [← φ.comm_apply, hx, map_zero]
  exact cls_mem_Hdeg B hdx (φ.deg_le h q hdeg)

end BigradedSupportHelpers

section ArrowAndPathAlgebra

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Precomposing with a zero arrow gives a zero arrow of summed weight. -/
theorem arrow_zero_comp {a b c : C.Obj} (q : ℕ) (g : Arrow C b c) :
    (Arrow.zero a b q).comp g = Arrow.zero a c (q + g.weight) := by
  exact Arrow.ext rfl (by simp [Arrow.comp, Arrow.zero])

/-- Postcomposing with a zero arrow gives a zero arrow of summed weight. -/
theorem arrow_comp_zero {a b c : C.Obj} (f : Arrow C a b) (q : ℕ) :
    f.comp (Arrow.zero b c q) = Arrow.zero a c (f.weight + q) := by
  exact Arrow.ext rfl (by simp [Arrow.comp, Arrow.zero])

/-- Scaling a zero arrow yields the same zero arrow. -/
theorem arrow_smul_zero {a b : C.Obj} (r : k) (q : ℕ) :
    (Arrow.zero a b q).smul r = Arrow.zero (C := C) a b q := by
  exact Arrow.ext rfl (by simp [Arrow.smul, Arrow.zero])

/-- Scaling any arrow by `0` yields the zero arrow of the same weight. -/
theorem arrow_zero_smul {a b : C.Obj} (f : Arrow C a b) :
    f.smul (0 : k) = Arrow.zero a b f.weight := by
  exact Arrow.ext rfl (by simp [Arrow.smul, Arrow.zero])

/-- Scaling any arrow by `1` leaves it unchanged. -/
theorem arrow_one_smul {a b : C.Obj} (f : Arrow C a b) : f.smul (1 : k) = f := by
  exact Arrow.ext rfl (by simp [Arrow.smul])

/-- Iterated scalar multiplication on homogeneous arrows is associative. -/
theorem arrow_smul_smul {a b : C.Obj} (r s : k) (f : Arrow C a b) :
    (f.smul s).smul r = f.smul (r * s) := by
  exact Arrow.ext rfl (by simp [Arrow.smul, smul_smul])

/-- Addition of equal-weight arrows is commutative. -/
theorem arrow_add_comm {a b : C.Obj} (f g : Arrow C a b) (hq : f.weight = g.weight) :
    f.add g hq = g.add f hq.symm := by
  exact Arrow.ext hq (add_comm f.val g.val)

/-- Adding a zero arrow on the right leaves an arrow unchanged. -/
theorem arrow_add_zero {a b : C.Obj} (f : Arrow C a b) :
    f.add (Arrow.zero a b f.weight) rfl = f := by
  exact Arrow.ext rfl (by simp [Arrow.add, Arrow.zero])

/-- Adding a zero arrow on the left leaves an arrow unchanged. -/
theorem arrow_zero_add {a b : C.Obj} (f : Arrow C a b) :
    (Arrow.zero a b f.weight).add f rfl = f := by
  exact Arrow.ext rfl (by simp [Arrow.add, Arrow.zero])

/-- Scalar multiplication distributes over addition of equal-weight arrows. -/
theorem arrow_smul_add {a b : C.Obj} (r : k) (f g : Arrow C a b) (hq : f.weight = g.weight) :
    (f.add g hq).smul r = (f.smul r).add (g.smul r) hq := by
  exact Arrow.ext rfl (by simp [Arrow.smul, Arrow.add, smul_add])

/-- Addition of scalars distributes over arrow scalar multiplication. -/
theorem arrow_add_smul {a b : C.Obj} (r s : k) (f : Arrow C a b) :
    f.smul (r + s) = (f.smul r).add (f.smul s) rfl := by
  exact Arrow.ext rfl (by simp [Arrow.smul, Arrow.add, add_smul])

/-- Adding an arrow and its negative produces the zero arrow of the same weight. -/
theorem arrow_add_neg_smul {a b : C.Obj} (f : Arrow C a b) :
    f.add (f.smul (-1 : k)) rfl = Arrow.zero a b f.weight := by
  exact Arrow.ext rfl (by simp [Arrow.add, Arrow.smul, Arrow.zero])

/-- A positive bar path of positive length has strictly positive weight. -/
theorem path_weight_pos_of_length_pos {a b : C.Obj} (p : Path C a b) (h : 0 < p.length) :
    0 < p.weight :=
  lt_of_lt_of_le h p.length_le_weight

/-- A positive bar path has length zero iff it has weight zero. -/
theorem path_length_eq_zero_iff_weight_eq_zero {a b : C.Obj} (p : Path C a b) :
    p.length = 0 ↔ p.weight = 0 := by
  constructor
  · intro hl
    cases p with
    | nil => rfl
    | cons _ _ _ => simp [Path.length] at hl
  · intro hw
    have hle := p.length_le_weight
    omega

/-- Concatenating two positive paths bounds total weight below by the sum of lengths. -/
theorem path_append_length_le_weight {a b c : C.Obj} (p : Path C a b) (s : Path C b c) :
    p.length + s.length ≤ (p.append s).weight := by
  simpa only [Path.length_append] using (p.append s).length_le_weight

/-- Prepending a positive letter shifts homological degree by `-1` and increases diagonal
degree `δ = h + q` by `f.weight - 1 ≥ 0`. -/
theorem openWord_delta_prepend {a b c : C.Obj} (f : Arrow C b c) (hf : 0 < f.weight)
    (w : OpenWord C a c) :
    (w.prepend f hf).hdeg + ((w.prepend f hf).weight : ℤ) =
      (w.hdeg + (w.weight : ℤ)) + ((f.weight : ℤ) - 1) := by
  simp only [OpenWord.prepend, OpenWord.hdeg, OpenWord.weight, Path.length, Path.weight]
  push_cast
  ring

/-- The diagonal degree `δ = h + q` of a positive cyclic word equals the coefficient weight
plus the excess `path.weight - path.length`. -/
theorem word_delta_eq_nat (w : Word C) :
    w.degree.1 + w.degree.2 =
      ((w.2.coeff.weight + (w.2.path.weight - w.2.path.length) : ℕ) : ℤ) := by
  have hle := w.2.path.length_le_weight
  simp only [Word.degree, OpenWord.hdeg, OpenWord.weight]
  omega

/-- A positive cyclic word lies on the diagonal `δ = 0` iff its coefficient has weight `0`
and every bar letter has weight `1` (equivalently `path.weight = path.length`). -/
theorem word_delta_eq_zero_iff (w : Word C) :
    w.degree.1 + w.degree.2 = 0 ↔
      w.2.coeff.weight = 0 ∧ w.2.path.weight = w.2.path.length := by
  have hle := w.2.path.length_le_weight
  simp only [Word.degree, OpenWord.hdeg, OpenWord.weight]
  omega

/-- A positive cyclic word has homological degree `0` iff its bar path has length `0`. -/
theorem word_hdeg_eq_zero_iff (w : Word C) :
    w.degree.1 = 0 ↔ w.2.path.length = 0 := by
  simp only [Word.degree, OpenWord.hdeg]
  omega

/-- Every positive cyclic word has nonnegative quantum degree. -/
theorem word_q_nonneg (w : Word C) : 0 ≤ w.degree.2 := by
  simp only [Word.degree]
  exact Nat.cast_nonneg _

end ArrowAndPathAlgebra

/-! ## Section 2: Positive Cyclic Bar Complex Package (`Words`, `Chains`, `Boundary`,
`Differential`, `Complex`) -/

section PositiveCyclicBar

variable {k : Type} [CommRing k] {C : DGCat k}

/-- A cyclic tensor with a zero coefficient arrow vanishes. -/
theorem tensor_coeff_zero {a b : C.Obj} (q : ℕ) (p : Path C a b) :
    tensor C (cyclic C (Arrow.zero b a q) p) = 0 := by
  have h := tensor_coeff_smul C (0 : k) (Arrow.zero b a q) p
  rw [arrow_zero_smul, zero_smul] at h
  exact h

/-- Equal bar arrows with positive weights define the same `barSlot` word. -/
private theorem barSlot_eq_of_eq {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    {f₁ f₂ : Arrow C b c} (heq : f₁ = f₂) (hf₁ : 0 < f₁.weight) (hf₂ : 0 < f₂.weight)
    (s : Path C c e) :
    barSlot C g p f₁ hf₁ s = barSlot C g p f₂ hf₂ s := by
  subst heq
  rfl

/-- A cyclic tensor with a zero arrow in any positive bar slot vanishes. -/
theorem tensor_bar_zero {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (q : ℕ) (hq : 0 < q) (s : Path C c e) :
    tensor C (barSlot C g p (Arrow.zero b c q) hq s) = 0 := by
  have hbar :=
    barSlot_eq_of_eq g p (arrow_smul_zero (C := C) (a := b) (b := c) (0 : k) q) hq hq s
  rw [← hbar]
  exact (tensor_bar_smul C (0 : k) g p (Arrow.zero b c q) hq s).trans (zero_smul k _)

/-- Negation in the cyclic coefficient negates the cyclic tensor. -/
theorem tensor_coeff_neg {a b : C.Obj} (f : Arrow C b a) (p : Path C a b) :
    tensor C (cyclic C (f.smul (-1 : k)) p) = -tensor C (cyclic C f p) := by
  rw [tensor_coeff_smul, neg_one_smul]

/-- Negation in any bar slot negates the cyclic tensor. -/
theorem tensor_bar_neg {a b c e : C.Obj} (g : Arrow C e a) (p : Path C a b)
    (f : Arrow C b c) (hf : 0 < f.weight) (s : Path C c e) :
    tensor C (barSlot C g p (f.smul (-1 : k)) hf s) =
      -tensor C (barSlot C g p f hf s) := by
  rw [tensor_bar_smul, neg_one_smul]

/-- Adding a coefficient arrow and its negative yields the zero tensor. -/
theorem tensor_coeff_add_neg {a b : C.Obj} (f : Arrow C b a) (p : Path C a b) :
    tensor C (cyclic C f p) + tensor C (cyclic C (f.smul (-1 : k)) p) = 0 := by
  rw [← tensor_coeff_add C f (f.smul (-1 : k)) rfl p, arrow_add_neg_smul, tensor_coeff_zero]

/-- Evaluating a lifted map on a pure cyclic tensor recovers the underlying raw map. -/
@[simp] theorem lift_tensor {M : Type} [AddCommGroup M] [Module k M]
    (f : Raw C →ₗ[k] M) (hf : ∀ x, Relation C x → f x = 0) (w : Word C) :
    lift C f hf (tensor C w) = f (Finsupp.single w 1) :=
  rfl

/-- Two linear maps out of `Chains C` are equal iff they agree on all pure cyclic tensors. -/
theorem chains_hom_ext {M : Type} [AddCommGroup M] [Module k M]
    {f g : Chains C →ₗ[k] M} (h : ∀ w : Word C, f (tensor C w) = g (tensor C w)) :
    f = g := by
  exact LinearMap.ext fun x =>
    mem_of_tensors (LinearMap.eqLocus f g) (fun w => h w) x

/-- Finite sum of homogeneous arrows of fixed weight `q`. -/
def arrowFinsetSum {ι : Type*} {a b : C.Obj} (s : Finset ι) (q : ℕ)
    (f : ι → Arrow C a b) (hw : ∀ i ∈ s, (f i).weight = q) : Arrow C a b where
  weight := q
  val := ∑ i ∈ s, (f i).val
  homogeneous := Submodule.sum_mem _ fun i hi => by
    have hq := hw i hi
    simpa only [hq] using (f i).homogeneous

/-- Finite linearity of cyclic tensors in the cyclic coefficient. -/
theorem tensor_coeff_finset_sum {ι : Type*} {a b : C.Obj}
    (s : Finset ι) (q : ℕ) (f : ι → Arrow C b a) (hw : ∀ i ∈ s, (f i).weight = q)
    (p : Path C a b) :
    tensor C (cyclic C (arrowFinsetSum s q f hw) p) =
      ∑ i ∈ s, tensor C (cyclic C (f i) p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : arrowFinsetSum ∅ q f hw = Arrow.zero b a q := by
      exact Arrow.ext rfl (by simp [arrowFinsetSum, Arrow.zero])
    rw [heq, tensor_coeff_zero, Finset.sum_empty]
  | insert i s hi ih =>
    have hw_i : (f i).weight = q := hw i (Finset.mem_insert_self i s)
    have hw_s : ∀ j ∈ s, (f j).weight = q := fun j hj => hw j (Finset.mem_insert_of_mem hj)
    have hsum : arrowFinsetSum (insert i s) q f hw =
        (f i).add (arrowFinsetSum s q f hw_s) hw_i := by
      exact Arrow.ext hw_i.symm (by simp [arrowFinsetSum, Arrow.add, Finset.sum_insert hi])
    rw [hsum, tensor_coeff_add C (f i) (arrowFinsetSum s q f hw_s) hw_i p, ih hw_s,
      Finset.sum_insert hi]

/-- Finite linearity of cyclic tensors in any positive bar slot. -/
theorem tensor_bar_finset_sum {ι : Type*} {a b c e : C.Obj}
    (g : Arrow C e a) (p : Path C a b) (s : Finset ι) (q : ℕ) (hq : 0 < q)
    (f : ι → Arrow C b c) (hf : ∀ i, 0 < (f i).weight) (hw : ∀ i ∈ s, (f i).weight = q)
    (t : Path C c e) :
    tensor C (barSlot C g p (arrowFinsetSum s q f hw) hq t) =
      ∑ i ∈ s, tensor C (barSlot C g p (f i) (hf i) t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : arrowFinsetSum ∅ q f hw = Arrow.zero b c q := by
      exact Arrow.ext rfl (by simp [arrowFinsetSum, Arrow.zero])
    have hbar : barSlot C g p (arrowFinsetSum ∅ q f hw) hq t =
        barSlot C g p (Arrow.zero b c q) hq t := by
      simp [barSlot, heq]
    rw [hbar, tensor_bar_zero, Finset.sum_empty]
  | insert i s hi ih =>
    have hw_i : (f i).weight = q := hw i (Finset.mem_insert_self i s)
    have hw_s : ∀ j ∈ s, (f j).weight = q := fun j hj => hw j (Finset.mem_insert_of_mem hj)
    have hsum : arrowFinsetSum (insert i s) q f hw =
        (f i).add (arrowFinsetSum s q f hw_s) hw_i := by
      exact Arrow.ext hw_i.symm (by simp [arrowFinsetSum, Arrow.add, Finset.sum_insert hi])
    have hbar : barSlot C g p (arrowFinsetSum (insert i s) q f hw) hq t =
        barSlot C g p ((f i).add (arrowFinsetSum s q f hw_s) hw_i) (hf i) t := by
      simp only [barSlot, hsum]
    rw [hbar, tensor_bar_add C g p (f i) (arrowFinsetSum s q f hw_s) hw_i (hf i) hq t,
      ih hw_s, Finset.sum_insert hi]

/-- The open-word internal boundary operator squares to zero as a linear map. -/
theorem openWord_tailMap_sq (a b : C.Obj) :
    OpenWord.tailMap (C := C) a b ∘ₗ OpenWord.tailMap a b = 0 := by
  refine Finsupp.lhom_ext fun w r => ?_
  simp only [LinearMap.comp_apply, OpenWord.tailMap_single, map_smul, OpenWord.tail_sq,
    smul_zero, LinearMap.zero_apply]

/-- Contraction commutes with the open-word internal boundary as linear maps. -/
theorem openWord_tailMap_comp_contractMap {a b c : C.Obj} (f : Arrow C b c) (hf : 0 < f.weight) :
    OpenWord.tailMap (C := C) a b ∘ₗ OpenWord.contractMap f hf =
      OpenWord.contractMap f hf ∘ₗ OpenWord.tailMap a c := by
  refine Finsupp.lhom_ext fun w r => ?_
  simp only [LinearMap.comp_apply, OpenWord.contractMap_single, OpenWord.tailMap_single,
    map_smul, OpenWord.tail_contract]

/-- Postcomposition on the cyclic coefficient commutes with the open-word internal boundary. -/
theorem openWord_tailMap_comp_postMap {a b c : C.Obj} (f : Arrow C a b) :
    OpenWord.tailMap (C := C) b c ∘ₗ OpenWord.postMap f =
      OpenWord.postMap f ∘ₗ OpenWord.tailMap a c := by
  refine Finsupp.lhom_ext fun w r => ?_
  simp only [LinearMap.comp_apply, OpenWord.postMap_single, OpenWord.tailMap_single,
    map_smul, OpenWord.postCoeff, OpenWord.tail_post]

/-- Intertwining identity `F ∘ d = T ∘ F` between the cyclic first face and the full raw
boundary. -/
theorem firstMap_comp_rawBoundary (C : DGCat k) :
    firstMap C ∘ₗ rawBoundary C = totalTail C ∘ₗ firstMap C := by
  rw [rawBoundary_eq, LinearMap.comp_sub, first_identity, add_sub_cancel_left]

/-- Intertwining identity `d ∘ F = F ∘ T` between the full raw boundary and the first face. -/
theorem rawBoundary_comp_firstMap (C : DGCat k) :
    rawBoundary C ∘ₗ firstMap C = firstMap C ∘ₗ totalTail C := by
  rw [rawBoundary_eq, LinearMap.sub_comp, first_identity, add_sub_cancel_right]

/-- Composition `d ∘ T = F ∘ T` follows from `T² = 0`. -/
theorem rawBoundary_comp_totalTail (C : DGCat k) :
    rawBoundary C ∘ₗ totalTail C = firstMap C ∘ₗ totalTail C := by
  rw [rawBoundary_eq, LinearMap.sub_comp, totalTail_sq, sub_zero]

/-- Composition `T ∘ d = T ∘ F` follows from `T² = 0`. -/
theorem totalTail_comp_rawBoundary (C : DGCat k) :
    totalTail C ∘ₗ rawBoundary C = totalTail C ∘ₗ firstMap C := by
  rw [rawBoundary_eq, LinearMap.comp_sub, totalTail_sq, sub_zero]

/-- Anti-commutator identity `F ∘ d + d ∘ F = F²` for the cyclic first face and raw boundary. -/
theorem firstMap_anticomm_rawBoundary (C : DGCat k) :
    firstMap C ∘ₗ rawBoundary C + rawBoundary C ∘ₗ firstMap C = firstMap C ∘ₗ firstMap C := by
  rw [firstMap_comp_rawBoundary, rawBoundary_comp_firstMap, first_identity, add_comm]

/-- Anti-commutator identity `d ∘ T + T ∘ d = F²` for the noncyclic faces and raw boundary. -/
theorem rawBoundary_anticomm_totalTail (C : DGCat k) :
    rawBoundary C ∘ₗ totalTail C + totalTail C ∘ₗ rawBoundary C = firstMap C ∘ₗ firstMap C := by
  rw [rawBoundary_comp_totalTail, totalTail_comp_rawBoundary, first_identity]

/-- Every length-zero positive cyclic tensor is a cocycle. -/
theorem boundary_tensor_nil {a : C.Obj} (g : Arrow C a a) :
    boundary C (tensor C (cyclic C g (.nil a))) = 0 := by
  simp [boundary_tensor, boundaryEval, cyclic, boundary_nil]

/-- Length-one positive cyclic boundary formula `d(g [f]) = (g ∘ f)[] - (f ∘ g)[]`. -/
theorem boundary_tensor_one {a b : C.Obj} (g : Arrow C b a) (f : Arrow C a b)
    (hf : 0 < f.weight) :
    boundary C (tensor C (cyclic C g (.cons f hf (.nil b)))) =
      tensor C (cyclic C (g.comp f) (.nil b)) - tensor C (cyclic C (f.comp g) (.nil a)) := by
  rw [boundary_tensor, boundaryEval]
  change (relations C).mkQ (Word.boundary (⟨a, ⟨b, g, .cons f hf (.nil b)⟩⟩ : Word C)) = _
  rw [boundary_one, map_sub]
  rfl

/-- Length-two positive cyclic boundary formula
`d(g [f₁ | f₂]) = (g ∘ f₁)[f₂] - g[f₁ ∘ f₂] + (f₂ ∘ g)[f₁]`. -/
theorem boundary_tensor_two {a b c : C.Obj} (g : Arrow C c a) (f₁ : Arrow C a b)
    (hf₁ : 0 < f₁.weight) (f₂ : Arrow C b c) (hf₂ : 0 < f₂.weight) :
    boundary C (tensor C (cyclic C g (.cons f₁ hf₁ (.cons f₂ hf₂ (.nil c))))) =
      tensor C (cyclic C (g.comp f₁) (.cons f₂ hf₂ (.nil c))) -
        tensor C (cyclic C g (.cons (f₁.comp f₂) (Nat.add_pos_left hf₁ _) (.nil c))) +
        tensor C (cyclic C (f₂.comp g) (.cons f₁ hf₁ (.nil b))) := by
  rw [boundary_tensor, boundaryEval_eq, tailEval_cons, tailEval_cons, tailEval_nil, sub_zero]
  simp only [firstEval, firstFace, headTensor, OpenWord.contract, evalPrefix_single, cyclic,
    Path.append, tensor]
  abel

/-- Every length-zero cyclic tensor lies in the cocycles of `complex C`. -/
theorem nil_tensor_mem_cocycles {a : C.Obj} (g : Arrow C a a) :
    tensor C (cyclic C g (.nil a)) ∈ (complex C).cocycles := by
  change boundary C (tensor C (cyclic C g (.nil a))) = 0
  exact boundary_tensor_nil g

/-- The cohomology class of a length-zero cyclic tensor `g[]` lies in `H^{0, weight(g)}`. -/
theorem nil_tensor_cls_mem_Hdeg {a : C.Obj} (g : Arrow C a a) :
    (complex C).cls (tensor C (cyclic C g (.nil a))) (boundary_tensor_nil g) ∈
      (complex C).Hdeg 0 (g.weight : ℤ) := by
  refine cls_mem_Hdeg (complex C) (boundary_tensor_nil g) ?_
  change tensor C (cyclic C g (.nil a)) ∈ degree C 0 (g.weight : ℤ)
  have hmem := tensor_mem_degree (cyclic C g (.nil a))
  simpa only [cyclic, Word.degree, OpenWord.hdeg, OpenWord.weight, Path.length, Path.weight,
    Nat.cast_zero, neg_zero, add_zero] using hmem

/-- For any positive-weight arrow `f : a → b` and `g : b → a`, the commutator
`(g ∘ f)[] - (f ∘ g)[]` is a coboundary in `complex C`. -/
theorem commutator_mem_coboundaries {a b : C.Obj} (g : Arrow C b a) (f : Arrow C a b)
    (hf : 0 < f.weight) :
    tensor C (cyclic C (g.comp f) (.nil b)) - tensor C (cyclic C (f.comp g) (.nil a)) ∈
      (complex C).coboundaries :=
  ⟨tensor C (cyclic C g (.cons f hf (.nil b))), (boundary_tensor_one g f hf)⟩

/-- Positive-weight cyclic trace relation in `H⁰`: `[g ∘ f] = [f ∘ g]` whenever `0 < f.weight`. -/
theorem cohomology_trace_eq {a b : C.Obj} (g : Arrow C b a) (f : Arrow C a b)
    (hf : 0 < f.weight) :
    (complex C).cls (tensor C (cyclic C (g.comp f) (.nil b))) (boundary_tensor_nil _) =
      (complex C).cls (tensor C (cyclic C (f.comp g) (.nil a))) (boundary_tensor_nil _) :=
  cls_eq_of_sub_mem_coboundaries (complex C) _ _ (commutator_mem_coboundaries g f hf)

/-- Negative quantum degrees vanish in the positive cyclic complex for every homological
degree `h`. -/
theorem positive_degree_q_neg (C : DGCat k) {h q : ℤ} (hq : q < 0) :
    (complex C).deg h q = ⊥ := by
  by_cases hh : 0 < h
  · exact complex_degree_h hh
  · exact complex_degree_delta (by omega)

/-- Cohomology of `complex C` vanishes in all strictly positive homological degrees. -/
theorem positive_Hdeg_h (C : DGCat k) {h q : ℤ} (hh : 0 < h) :
    (complex C).Hdeg h q = ⊥ :=
  hdeg_eq_bot_of_deg_eq_bot (complex C) (complex_degree_h hh)

/-- Cohomology of `complex C` vanishes in all strictly negative diagonal degrees `h + q < 0`. -/
theorem positive_Hdeg_delta (C : DGCat k) {h q : ℤ} (hq : h + q < 0) :
    (complex C).Hdeg h q = ⊥ :=
  hdeg_eq_bot_of_deg_eq_bot (complex C) (complex_degree_delta hq)

/-- Cohomology of `complex C` vanishes in all strictly negative quantum degrees `q < 0`. -/
theorem positive_Hdeg_q_neg (C : DGCat k) {h q : ℤ} (hq : q < 0) :
    (complex C).Hdeg h q = ⊥ :=
  hdeg_eq_bot_of_deg_eq_bot (complex C) (positive_degree_q_neg C hq)

/-- Cohomology of `complex C` is supported in nonpositive homological degrees (`CohHLE 0`). -/
theorem positive_cohHLE_zero (C : DGCat k) : (complex C).CohHLE 0 :=
  fun _ _ hh => positive_Hdeg_h C hh

/-- Cohomology of `complex C` is supported in nonnegative diagonal degrees (`CohGE 0`). -/
theorem positive_cohGE_zero (C : DGCat k) : (complex C).CohGE 0 := by
  intro m hm
  refine hδ_eq_bot_of_hdeg_eq_bot (complex C) fun a => ?_
  exact positive_Hdeg_delta C (by omega)

/-- Unified algebraic package for the positive cyclic bar complex of a dg category `C`
(`Words`, `Chains`, `Boundary`, `Differential`, `Complex`; Paper X l.3980–3984). -/
structure PositiveCyclicBarComplexPackage (C : DGCat k) where
  /-- The bigraded `GComplex` of positive cyclic tensors. -/
  gcomplex : GComplex k
  /-- The raw cyclic bar boundary on formal sums of positive words. -/
  rawDiff : Raw C →ₗ[k] Raw C
  /-- The cyclic first face operator on formal sums of positive words. -/
  firstFaceMap : Raw C →ₗ[k] Raw C
  /-- The noncyclic (internal and last) face operator on formal sums of positive words. -/
  tailFaceMap : Raw C →ₗ[k] Raw C
  /-- The descended cyclic bar differential on positive cyclic tensors. -/
  descendedDiff : Chains C →ₗ[k] Chains C
  /-- Identification of `gcomplex` with `Hochschild.complex C`. -/
  gcomplex_eq : gcomplex = Hochschild.complex C
  /-- Every positive bar path satisfies `length ≤ weight`. -/
  path_length_le_weight : ∀ {a b : C.Obj} (p : Path C a b), p.length ≤ p.weight
  /-- Every positive cyclic word has nonpositive homological degree. -/
  word_h_nonpos : ∀ w : Word C, w.degree.1 ≤ 0
  /-- Every positive cyclic word has nonnegative diagonal degree `h + q ≥ 0`. -/
  word_delta_nonneg : ∀ w : Word C, 0 ≤ w.degree.1 + w.degree.2
  /-- Decomposition of the raw boundary into cyclic and noncyclic faces. -/
  raw_decomp : rawDiff = firstFaceMap - tailFaceMap
  /-- Noncyclic face map squares to zero on formal cyclic chains. -/
  tail_sq : tailFaceMap ∘ₗ tailFaceMap = 0
  /-- Cyclic face cancellation identity `F² = F T + T F` in all bar lengths. -/
  face_identity : firstFaceMap ∘ₗ firstFaceMap =
    firstFaceMap ∘ₗ tailFaceMap + tailFaceMap ∘ₗ firstFaceMap
  /-- Raw cyclic boundary squares to zero in all bar lengths. -/
  raw_sq : rawDiff ∘ₗ rawDiff = 0
  /-- Descended cyclic boundary squares to zero on `Chains C`. -/
  descended_sq : descendedDiff ∘ₗ descendedDiff = 0
  /-- The descended differential has bidegree `(1, 0)`. -/
  diff_bideg : ∀ {h q : ℤ} {x : Chains C},
    x ∈ degree C h q → descendedDiff x ∈ degree C (h + 1) q
  /-- Chain-level vanishing for `h > 0`. -/
  chain_vanish_h : ∀ {h q : ℤ}, 0 < h → gcomplex.deg h q = ⊥
  /-- Chain-level vanishing for `h + q < 0`. -/
  chain_vanish_delta : ∀ {h q : ℤ}, h + q < 0 → gcomplex.deg h q = ⊥
  /-- Chain-level vanishing for `q < 0`. -/
  chain_vanish_q_neg : ∀ {h q : ℤ}, q < 0 → gcomplex.deg h q = ⊥
  /-- Cohomology support bound `H^{h, *} = 0` for `h > 0`. -/
  coh_h_le_zero : gcomplex.CohHLE 0
  /-- Cohomology support bound `H_δ^{< 0} = 0`. -/
  coh_delta_ge_zero : gcomplex.CohGE 0

/-- Canonical construction of `PositiveCyclicBarComplexPackage` for any `DGCat k`. -/
def PositiveCyclicBarComplexPackage.canonical (C : DGCat k) :
    PositiveCyclicBarComplexPackage C where
  gcomplex := Hochschild.complex C
  rawDiff := rawBoundary C
  firstFaceMap := firstMap C
  tailFaceMap := totalTail C
  descendedDiff := boundary C
  gcomplex_eq := rfl
  path_length_le_weight := fun p => p.length_le_weight
  word_h_nonpos := Word.h_nonpos
  word_delta_nonneg := Word.delta_nonneg
  raw_decomp := rawBoundary_eq
  tail_sq := totalTail_sq
  face_identity := first_identity
  raw_sq := rawBoundary_sq
  descended_sq := boundary_sq C
  diff_bideg := boundary_mem
  chain_vanish_h := fun hh => complex_degree_h hh
  chain_vanish_delta := fun hq => complex_degree_delta hq
  chain_vanish_q_neg := fun hq => positive_degree_q_neg C hq
  coh_h_le_zero := positive_cohHLE_zero C
  coh_delta_ge_zero := positive_cohGE_zero C

end PositiveCyclicBar

/-! ## Section 3: Bigraded Projector & Tensor Coordinate Package (`Grading`,
`TensorCoordinates`) -/

section BigradedProjectorsAndCoordinates

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Every homogeneous bidegree projector lands inside its target bidegree submodule. -/
theorem project_mem_degree (d : ℤ × ℤ) (x : Chains C) :
    project d x ∈ degree C d.1 d.2 := by
  refine mem_of_tensors ((degree C d.1 d.2).comap (project d)) (fun w => ?_) x
  simp only [Submodule.mem_comap, project_tensor]
  split_ifs with h
  · rw [← h]; exact tensor_mem_degree w
  · exact zero_mem _

/-- A cyclic tensor belongs to bidegree `(h, q)` iff `project (h, q)` fixes it. -/
theorem mem_degree_iff_project_eq (d : ℤ × ℤ) (x : Chains C) :
    x ∈ degree C d.1 d.2 ↔ project d x = x := by
  constructor
  · intro hx
    simpa only [ite_true] using project_of_mem d d hx
  · intro hx
    rw [← hx]
    exact project_mem_degree d x

/-- Each bidegree projector is idempotent. -/
theorem project_idempotent (d : ℤ × ℤ) :
    project (C := C) d ∘ₗ project d = project d := by
  refine chains_hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, project_tensor]
  split_ifs with h <;> simp [h]

/-- Transport `tensor_mem_degree` along an explicit bidegree equality. -/
theorem tensor_mem_degree_of_eq {h q : ℤ} {w : Word C} (hw : w.degree = (h, q)) :
    tensor C w ∈ degree C h q := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  exact tensor_mem_degree w

/-- Distinct bidegree projectors are orthogonal. -/
theorem project_orthogonal {d e : ℤ × ℤ} (hne : d ≠ e) :
    project (C := C) d ∘ₗ project e = 0 := by
  refine chains_hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, project_tensor]
  by_cases h : w.degree = e
  · rw [ite_eq_left h, project_tensor, ite_eq_right (fun hd => hne (hd.symm.trans h))]
  · simp [h]

/-- The explicit quotient projector `Hochschild.project d` agrees with the abstract direct-sum
projector `(complex C).proj d`. -/
theorem project_eq_complex_proj (d : ℤ × ℤ) :
    project (C := C) d = (complex C).proj d := by
  refine chains_hom_ext fun w => ?_
  rw [project_tensor]
  by_cases hde : w.degree = d
  · rw [ite_eq_left hde, ← hde]
    exact ((complex C).proj_of_mem w.degree (tensor_mem_degree w)).symm
  · rw [ite_eq_right hde]
    exact ((complex C).proj_of_mem_ne hde (tensor_mem_degree w)).symm

/-- The bidegree projectors intertwine with `boundary C` by shifting homological degree by `1`. -/
theorem project_boundary_comm (h q : ℤ) :
    project (C := C) (h + 1, q) ∘ₗ boundary C = boundary C ∘ₗ project (h, q) := by
  refine chains_hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, project_tensor]
  by_cases hw : w.degree = (h, q)
  · rw [ite_eq_left hw]
    have hmem : boundary C (tensor C w) ∈ degree C (h + 1) q :=
      boundary_mem (tensor_mem_degree_of_eq hw)
    simpa only [ite_true] using project_of_mem (h + 1, q) (h + 1, q) hmem
  · rw [ite_eq_right hw, map_zero]
    have hmem : boundary C (tensor C w) ∈ degree C (w.degree.1 + 1) w.degree.2 :=
      boundary_mem (tensor_mem_degree w)
    have hne : (w.degree.1 + 1, w.degree.2) ≠ (h + 1, q) := by
      intro heq
      apply hw
      have h1 : w.degree.1 + 1 = h + 1 := congrArg Prod.fst heq
      have h2 : w.degree.2 = q := congrArg Prod.snd heq
      exact Prod.ext (by omega) h2
    simpa only [ite_eq_right hne] using project_of_mem (w.degree.1 + 1, w.degree.2) (h + 1, q) hmem

/-- The homological parity operator is an involution. -/
theorem parity_sq (C : DGCat k) : parity (C := C) ∘ₗ parity = LinearMap.id :=
  (complex C).sgn_comp_sgn

/-- The parity operator anticommutes with the cyclic boundary. -/
theorem parity_anticomm_boundary (C : DGCat k) :
    parity (C := C) ∘ₗ boundary C = -(boundary C ∘ₗ parity) :=
  (complex C).sgn_comp_d

/-- The parity operator acts as `(-1)^h` on the image of `project (h, q)`. -/
theorem parity_comp_project (h q : ℤ) :
    parity (C := C) ∘ₗ project (h, q) = (Int.negOnePow h : ℤ) • project (h, q) := by
  refine LinearMap.ext fun x => ?_
  exact parity_of_mem (project_mem_degree (h, q) x)

/-- Every bidegree projector commutes with the parity operator. -/
theorem project_comp_parity (d : ℤ × ℤ) :
    project (C := C) d ∘ₗ parity = parity ∘ₗ project d := by
  refine chains_hom_ext fun w => ?_
  simp only [LinearMap.comp_apply]
  rw [parity_of_mem (tensor_mem_degree w), map_zsmul, project_tensor]
  by_cases hde : w.degree = d
  · rw [ite_eq_left hde, parity_of_mem (tensor_mem_degree w)]
  · rw [ite_eq_right hde, smul_zero, map_zero]

/-- Applying `chainDecomp` to a single direct-sum summand recovers the underlying chain. -/
theorem chainDecomp_lof_apply (d : ℤ × ℤ) {x : Chains C} (hx : x ∈ degree C d.1 d.2) :
    chainDecomp (DirectSum.lof k (ℤ × ℤ) (fun p => degree C p.1 p.2) d ⟨x, hx⟩) = x :=
  DirectSum.coeLinearMap_of _ d ⟨x, hx⟩

/-- The `d`-component of `chainDecomp.symm x` has underlying value `project d x`. -/
theorem chainDecomp_symm_component_val (d : ℤ × ℤ) (x : Chains C) :
    ((chainDecomp.symm x d : degree C d.1 d.2) : Chains C) = project d x := by
  rw [project_eq_complex_proj d]
  rfl

/-- The number of ordered slots of a positive path equals its length. -/
theorem path_slots_length {a b : C.Obj} (p : Path C a b) : p.slots.length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ p ih => simp [Path.slots, Path.length, ih]

/-- The sum of slot weights of a positive path equals its weight. -/
theorem path_slots_weight_sum {a b : C.Obj} (p : Path C a b) :
    (p.slots.map Prod.snd).sum = p.weight := by
  induction p with
  | nil => rfl
  | cons _ _ p ih => simp [Path.slots, Path.weight, ih]

/-- Two positive cyclic words with the same ordered slots have the same bidegree. -/
theorem word_degree_eq_of_slots_eq {w v : Word C} (h : w.slots = v.slots) :
    w.degree = v.degree := by
  have hlen : w.2.path.length = v.2.path.length := by
    have h1 := congrArg List.length h
    simp only [Word.slots, List.length_cons, path_slots_length] at h1
    omega
  have hwt : w.2.coeff.weight + w.2.path.weight = v.2.coeff.weight + v.2.path.weight := by
    have h2 := congrArg (fun l => (l.map Prod.snd).sum) h
    simp only [Word.slots, List.map_cons, List.sum_cons, path_slots_weight_sum] at h2
    exact h2
  simp only [Word.degree, OpenWord.hdeg, OpenWord.weight, hlen, hwt]

/-- Every ordered slot component lies inside the homogeneous bidegree determined by its slot
length and weight sum. -/
theorem slotComponent_le_degree (slots : List (C.Obj × ℕ)) :
    slotComponent (C := C) slots ≤
      degree C (-((slots.length - 1 : ℕ) : ℤ)) ((slots.map Prod.snd).sum : ℤ) := by
  classical
  let h : ℤ := -((slots.length - 1 : ℕ) : ℤ)
  let q : ℤ := ((slots.map Prod.snd).sum : ℤ)
  have hproj : project (C := C) (h, q) ∘ₗ projectSlots (· = slots) = projectSlots (· = slots) := by
    refine chains_hom_ext fun w => ?_
    simp only [LinearMap.comp_apply, projectSlots_tensor]
    by_cases hw : w.slots = slots
    · have hdeg : w.degree = (h, q) := by
        have hlen : w.2.path.length = slots.length - 1 := by
          have h1 := congrArg List.length hw
          simp only [Word.slots, List.length_cons, path_slots_length] at h1
          omega
        have hwt : w.2.coeff.weight + w.2.path.weight = (slots.map Prod.snd).sum := by
          have h2 := congrArg (fun l => (l.map Prod.snd).sum) hw
          simp only [Word.slots, List.map_cons, List.sum_cons, path_slots_weight_sum] at h2
          exact h2
        simp only [Word.degree, OpenWord.hdeg, OpenWord.weight, hlen, hwt, h, q]
      rw [ite_eq_left hw, project_tensor, ite_eq_left hdeg]
    · rw [ite_eq_right hw, map_zero]
  intro x hx
  have hfix : projectSlots (· = slots) x = x := by
    simpa only [ite_true] using projectSlots_of_mem (· = slots) hx
  rw [mem_degree_iff_project_eq (h, q) x]
  have happly := LinearMap.congr_fun hproj x
  simpa only [LinearMap.comp_apply, hfix] using happly

/-- Every ordered slot projector is idempotent. -/
theorem projectSlots_idempotent (keep : List (C.Obj × ℕ) → Prop) [DecidablePred keep] :
    projectSlots (C := C) keep ∘ₗ projectSlots keep = projectSlots keep := by
  refine chains_hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, projectSlots_tensor]
  split_ifs with h <;> simp [h]

/-- Slot projectors with disjoint predicates are orthogonal. -/
theorem projectSlots_orthogonal (keep₁ keep₂ : List (C.Obj × ℕ) → Prop)
    [DecidablePred keep₁] [DecidablePred keep₂]
    (hdisj : ∀ s, ¬(keep₁ s ∧ keep₂ s)) :
    projectSlots (C := C) keep₁ ∘ₗ projectSlots keep₂ = 0 := by
  refine chains_hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, projectSlots_tensor]
  by_cases h2 : keep₂ w.slots
  · have h1 : ¬ keep₁ w.slots := fun h1 => hdisj w.slots ⟨h1, h2⟩
    rw [ite_eq_left h2, projectSlots_tensor, ite_eq_right h1]
  · simp [h2]

/-- Complementary slot projectors sum to the identity on `Chains C`. -/
theorem projectSlots_compl_add (keep : List (C.Obj × ℕ) → Prop) [DecidablePred keep] :
    projectSlots (C := C) keep + projectSlots (fun s => ¬ keep s) = LinearMap.id := by
  refine chains_hom_ext fun w => ?_
  simp only [LinearMap.add_apply, LinearMap.id_apply, projectSlots_tensor]
  by_cases h : keep w.slots <;> simp [h]

/-- Bidegree projectors and ordered slot projectors commute. -/
theorem project_comp_projectSlots_comm (d : ℤ × ℤ) (keep : List (C.Obj × ℕ) → Prop)
    [DecidablePred keep] :
    project (C := C) d ∘ₗ projectSlots keep = projectSlots keep ∘ₗ project d := by
  refine chains_hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, project_tensor, projectSlots_tensor]
  by_cases hd : w.degree = d <;> by_cases hk : keep w.slots <;> simp [hd, hk]

/-- Concatenation of paths preserves the `Path.Nonzero` predicate. -/
theorem path_nonzero_append_iff {a b c : C.Obj} (p : Path C a b) (s : Path C b c) :
    (p.append s).Nonzero ↔ p.Nonzero ∧ s.Nonzero := by
  induction p with
  | nil => simp [Path.append, Path.Nonzero]
  | cons f hf p ih => simp [Path.append, Path.Nonzero, ih, and_assoc]

/-- Evaluating a slot reader after bidegree projection filters pure tensors by bidegree. -/
theorem readTensor_project_tensor (f : SlotReader C) (d : ℤ × ℤ) (w : Word C) :
    readTensor f (project d (tensor C w)) = if w.degree = d then w.read f else 0 := by
  simp only [project_tensor]
  split_ifs with h <;> simp

/-- Evaluating a slot reader after slot projection filters pure tensors by slot predicate. -/
theorem readTensor_projectSlots_tensor (f : SlotReader C)
    (keep : List (C.Obj × ℕ) → Prop) [DecidablePred keep] (w : Word C) :
    readTensor f (projectSlots keep (tensor C w)) = if keep w.slots then w.read f else 0 := by
  simp only [projectSlots_tensor]
  split_ifs with h <;> simp

/-- Reading the boundary of a length-zero tensor always yields zero. -/
theorem readTensor_boundary_nil (f : SlotReader C) {a : C.Obj} (g : Arrow C a a) :
    readTensor f (boundary C (tensor C (cyclic C g (.nil a)))) = 0 := by
  rw [boundary_tensor_nil, map_zero]

/-- Unified package for the internal bigrading projectors, parity, ordered slot projections,
and linear coordinate readers on positive cyclic chains (`Grading`, `TensorCoordinates`). -/
structure BigradedProjectorCoordinatePackage (C : DGCat k) where
  /-- Internal direct-sum decomposition into homogeneous bidegrees. -/
  decomp : (⨁ d : ℤ × ℤ, degree C d.1 d.2) ≃ₗ[k] Chains C
  /-- Bidegree projection operators. -/
  bidegProj : ℤ × ℤ → Chains C →ₗ[k] Chains C
  /-- Homological parity involution. -/
  parityOp : Chains C →ₗ[k] Chains C
  /-- Linear coordinate functional induced by any `SlotReader`. -/
  coordEval : SlotReader C → Chains C →ₗ[k] k
  /-- `bidegProj d` acts as identity on `degree C d.1 d.2` and zero on all other bidegrees. -/
  bidegProj_of_mem : ∀ d e {x : Chains C}, x ∈ degree C d.1 d.2 →
    bidegProj e x = if d = e then x else 0
  /-- `bidegProj d` is idempotent. -/
  bidegProj_idem : ∀ d, bidegProj d ∘ₗ bidegProj d = bidegProj d
  /-- Distinct `bidegProj` operators are orthogonal. -/
  bidegProj_orth : ∀ {d e}, d ≠ e → bidegProj d ∘ₗ bidegProj e = 0
  /-- `bidegProj` intertwines with `boundary C` via the `(1, 0)` shift. -/
  bidegProj_boundary : ∀ h q,
    bidegProj (h + 1, q) ∘ₗ boundary C = boundary C ∘ₗ bidegProj (h, q)
  /-- Parity acts as `(-1)^h` on bidegree `(h, q)`. -/
  parity_mem : ∀ {h q : ℤ} {x : Chains C}, x ∈ degree C h q →
    parityOp x = (Int.negOnePow h : ℤ) • x
  /-- Parity squares to the identity. -/
  parity_involution : parityOp ∘ₗ parityOp = LinearMap.id
  /-- Parity anticommutes with `boundary C`. -/
  parity_boundary : parityOp ∘ₗ boundary C = -(boundary C ∘ₗ parityOp)
  /-- Bidegree projectors commute with every ordered slot projector. -/
  bideg_slot_comm : ∀ (d : ℤ × ℤ) (keep : List (C.Obj × ℕ) → Prop) [DecidablePred keep],
    bidegProj d ∘ₗ projectSlots keep = projectSlots keep ∘ₗ bidegProj d
  /-- Coordinate evaluation on a pure tensor recovers `Word.read`. -/
  coordEval_tensor : ∀ (f : SlotReader C) (w : Word C), coordEval f (tensor C w) = w.read f

/-- Canonical construction of `BigradedProjectorCoordinatePackage` for any `DGCat k`. -/
def BigradedProjectorCoordinatePackage.canonical (C : DGCat k) :
    BigradedProjectorCoordinatePackage C where
  decomp := chainDecomp
  bidegProj := project
  parityOp := parity
  coordEval := readTensor
  bidegProj_of_mem := project_of_mem
  bidegProj_idem := project_idempotent
  bidegProj_orth := project_orthogonal
  bidegProj_boundary := project_boundary_comm
  parity_mem := parity_of_mem
  parity_involution := parity_sq C
  parity_boundary := parity_anticomm_boundary C
  bideg_slot_comm := fun d keep _ => project_comp_projectSlots_comm d keep
  coordEval_tensor := readTensor_tensor

end BigradedProjectorsAndCoordinates

section FieldCoordinateCriteria

variable {k : Type} [Field k] {C : DGCat k}

/-- Over a field, a pure cyclic tensor with nonzero coefficient and nonzero bar letters
remains nonzero in its homogeneous bidegree summand `degree C w.degree.1 w.degree.2`. -/
theorem tensor_mem_degree_ne_zero (w : Word C) (hc : w.2.coeff.val ≠ 0) (hp : w.2.path.Nonzero) :
    (⟨tensor C w, tensor_mem_degree w⟩ : degree C w.degree.1 w.degree.2) ≠ 0 := by
  intro h
  exact tensor_ne_zero w hc hp (congrArg Subtype.val h)

/-- Over a field, projecting a nonzero pure tensor to its own bidegree yields a nonzero
element. -/
theorem project_tensor_ne_zero (w : Word C) (hc : w.2.coeff.val ≠ 0) (hp : w.2.path.Nonzero) :
    project w.degree (tensor C w) ≠ 0 := by
  simpa only [project_tensor, ite_true] using tensor_ne_zero w hc hp

/-- Over a field, any indexed family of pure cyclic tensors with nonzero coefficients,
nonzero bar letters, and pairwise distinct ordered slots is linearly independent in
`Chains C` (generalizing `smul_tensor_add_eq_zero` to arbitrary families). -/
theorem linearIndependent_distinct_slots {ι : Type*} (w : ι → Word C)
    (hinj : Function.Injective (fun i => (w i).slots))
    (hc : ∀ i, (w i).2.coeff.val ≠ 0)
    (hp : ∀ i, (w i).2.path.Nonzero) :
    LinearIndependent k (fun i => tensor C (w i)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum j hj
  have hproj := congrArg (projectSlots (· = (w j).slots)) hsum
  simp only [map_sum, map_smul, projectSlots_tensor, map_zero] at hproj
  have hsingle : (∑ i ∈ s, c i • if (w i).slots = (w j).slots then tensor C (w i) else 0) =
      c j • tensor C (w j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      have hslot : (w i).slots ≠ (w j).slots := fun heq => hne (hinj heq)
      simp [hslot]
    · intro hnot
      exact (hnot hj).elim
  rw [hsingle] at hproj
  exact (smul_eq_zero.1 hproj).resolve_right (tensor_ne_zero (w j) (hc j) (hp j))

/-- Over a field, any family of nonzero pure cyclic tensors sharing bidegree `(h, q)` with
pairwise distinct ordered slots is linearly independent inside the homogeneous summand
`degree C h q`. -/
theorem linearIndependent_distinct_slots_in_degree {ι : Type*} {h q : ℤ} (w : ι → Word C)
    (hdeg : ∀ i, (w i).degree = (h, q))
    (hinj : Function.Injective (fun i => (w i).slots))
    (hc : ∀ i, (w i).2.coeff.val ≠ 0)
    (hp : ∀ i, (w i).2.path.Nonzero) :
    LinearIndependent k
      (fun i => (⟨tensor C (w i), tensor_mem_degree_of_eq (hdeg i)⟩ : degree C h q)) := by
  have hli := linearIndependent_distinct_slots w hinj hc hp
  exact hli.of_comp (degree C h q).subtype

/-- Over a field, if `g` (weight `0`) and `f, f'` (weight `1`) satisfy `g ≠ 0`, `f ∘ f' ≠ 0`,
and `s.Nonzero`, then the projected first internal face is nonzero (Paper X l.4001–4007). -/
theorem first_internal_face_ne_zero {a b c e : C.Obj} (g : Arrow C e a) (hg : g.weight = 0)
    (f : Arrow C a b) (hf : f.weight = 1) (f' : Arrow C b c) (hf' : f'.weight = 1)
    (s : Path C c e) (hg0 : g.val ≠ 0) (hff'0 : (f.comp f').val ≠ 0) (hs0 : s.Nonzero) :
    projectSlots (fun slots => (slots.take 2).map Prod.snd = [0, 2])
      (boundary C (tensor C (cyclic C g (.cons f (by omega) (.cons f' (by omega) s))))) ≠ 0 := by
  rw [first_internal_face g hg f hf f' hf' s, neg_ne_zero]
  exact tensor_ne_zero (cyclic C g (.cons (f.comp f') (by simp [hf, hf']) s)) hg0
    (by simpa only [cyclic, Path.Nonzero] using And.intro hff'0 hs0)

/-- In particular, under the same nonvanishing hypotheses, the cyclic boundary itself is
nonzero (Paper X l.4001–4007). -/
theorem first_internal_face_boundary_ne_zero {a b c e : C.Obj} (g : Arrow C e a)
    (hg : g.weight = 0) (f : Arrow C a b) (hf : f.weight = 1) (f' : Arrow C b c)
    (hf' : f'.weight = 1) (s : Path C c e) (hg0 : g.val ≠ 0) (hff'0 : (f.comp f').val ≠ 0)
    (hs0 : s.Nonzero) :
    boundary C (tensor C (cyclic C g (.cons f (by omega) (.cons f' (by omega) s)))) ≠ 0 := by
  intro h
  have hne := first_internal_face_ne_zero g hg f hf f' hf' s hg0 hff'0 hs0
  rw [h, map_zero] at hne
  exact hne rfl

/-- Field-level coordinate nonvanishing and linear-independence package on homogeneous
summands (`Grading`, `TensorCoordinates`; Paper X l.4001–4007). -/
structure FieldCoordinateNonvanishingPackage (C : DGCat k) where
  /-- Base projector and coordinate package. -/
  base : BigradedProjectorCoordinatePackage C
  /-- Pure tensor nonvanishing from nonzero arrows. -/
  pure_ne_zero : ∀ w : Word C, w.2.coeff.val ≠ 0 → w.2.path.Nonzero → tensor C w ≠ 0
  /-- Two-term linear independence across distinct ordered slots. -/
  pair_indep : ∀ {w v : Word C}, w.slots ≠ v.slots → tensor C w ≠ 0 → tensor C v ≠ 0 →
    ∀ {r s : k}, r • tensor C w + s • tensor C v = 0 → r = 0 ∧ s = 0
  /-- Arbitrary-family linear independence inside a fixed homogeneous summand `degree C h q`. -/
  family_indep_in_degree : ∀ {ι : Type} {h q : ℤ} (w : ι → Word C)
    (hdeg : ∀ i, (w i).degree = (h, q)),
    Function.Injective (fun i => (w i).slots) →
    (∀ i, (w i).2.coeff.val ≠ 0) →
    (∀ i, (w i).2.path.Nonzero) →
    LinearIndependent k
      (fun i => (⟨tensor C (w i), tensor_mem_degree_of_eq (hdeg i)⟩ : degree C h q))

/-- Canonical construction of `FieldCoordinateNonvanishingPackage` over any field `k`. -/
def FieldCoordinateNonvanishingPackage.canonical (C : DGCat k) :
    FieldCoordinateNonvanishingPackage C where
  base := BigradedProjectorCoordinatePackage.canonical C
  pure_ne_zero := tensor_ne_zero
  pair_indep := fun hne hw hv => smul_tensor_add_eq_zero hne hw hv
  family_indep_in_degree := fun w hdeg hinj hc hp =>
    linearIndependent_distinct_slots_in_degree w hdeg hinj hc hp

end FieldCoordinateCriteria

/-! ## Section 4: Unreduced Cyclic Bar Package (`Unreduced`, `UnreducedBoundary`,
`UnreducedDifferential`, `UnreducedGrading`) -/

section UnreducedCyclicBar

variable {k : Type} [CommRing k] {C : DGCat k}

/-- Every length-zero unreduced path is positive. -/
theorem unreduced_path_positive_of_length_zero {a b : C.Obj} (p : Unreduced.Path C a b)
    (hl : p.length = 0) : p.Positive := by
  cases p with
  | nil => trivial
  | cons _ _ => simp [Unreduced.Path.length] at hl

/-- An unreduced path fails positivity iff it decomposes with a weight-zero arrow in some bar
slot. -/
theorem unreduced_path_not_positive_iff_exists_zero_weight {a b : C.Obj}
    (p : Unreduced.Path C a b) :
    ¬ p.Positive ↔
      ∃ (c e : C.Obj) (p₁ : Unreduced.Path C a c) (f : Arrow C c e) (p₂ : Unreduced.Path C e b),
        f.weight = 0 ∧ p = p₁.append (.cons f p₂) := by
  induction p with
  | nil a =>
    constructor
    · intro h; exact (h trivial).elim
    · rintro ⟨c, e, p₁, f, p₂, _, heq⟩
      cases p₁ <;> simp [Unreduced.Path.append] at heq
  | cons g s ih =>
    constructor
    · intro h
      by_cases hg : 0 < g.weight
      · have hs : ¬ s.Positive := fun hs => h ⟨hg, hs⟩
        obtain ⟨c, e, p₁, f, p₂, hf, rfl⟩ := ih.1 hs
        exact ⟨c, e, .cons g p₁, f, p₂, hf, rfl⟩
      · exact ⟨_, _, .nil _, g, s, Nat.eq_zero_of_not_pos hg, rfl⟩
    · rintro ⟨c, e, p₁, f, p₂, hf, heq⟩ hpos
      rw [heq, Unreduced.Path.positive_append] at hpos
      exact (Nat.not_lt_zero 0) (hf ▸ hpos.2.1)

/-- Positive unreduced paths satisfy `length ≤ weight`. -/
theorem unreduced_path_length_le_weight_of_positive {a b : C.Obj} (p : Unreduced.Path C a b)
    (hp : p.Positive) : p.length ≤ p.weight := by
  rw [← Unreduced.Path.length_reduce p hp, ← Unreduced.Path.weight_reduce p hp]
  exact (p.reduce hp).length_le_weight

/-- Every unreduced word has nonpositive homological degree. -/
theorem unreduced_word_h_nonpos (w : Unreduced.Word C) : w.degree.1 ≤ 0 := by
  simp [Unreduced.Word.degree]

/-- Every unreduced word has nonnegative quantum degree. -/
theorem unreduced_word_q_nonneg (w : Unreduced.Word C) : 0 ≤ w.degree.2 := by
  simp only [Unreduced.Word.degree]
  exact Nat.cast_nonneg _

/-- Positive unreduced words satisfy the diagonal support inequality `h + q ≥ 0`. -/
theorem unreduced_word_delta_nonneg_of_positive (w : Unreduced.Word C) (hp : w.path.Positive) :
    0 ≤ w.degree.1 + w.degree.2 := by
  have hle := unreduced_path_length_le_weight_of_positive w.path hp
  simp only [Unreduced.Word.degree]
  omega

/-- An unreduced cyclic tensor with a zero coefficient arrow vanishes. -/
theorem unreduced_tensor_coeff_zero {a b : C.Obj} (q : ℕ) (p : Unreduced.Path C a b) :
    Unreduced.tensor C (Unreduced.cyclic C (Arrow.zero b a q) p) = 0 := by
  have h := Unreduced.tensor_coeff_smul C (0 : k) (Arrow.zero b a q) p
  rw [arrow_zero_smul, zero_smul] at h
  exact h

/-- An unreduced cyclic tensor with a zero bar arrow in any slot vanishes. -/
theorem unreduced_tensor_bar_zero {a b c e : C.Obj} (g : Arrow C e a)
    (p : Unreduced.Path C a b) (q : ℕ) (s : Unreduced.Path C c e) :
    Unreduced.tensor C (Unreduced.barSlot C g p (Arrow.zero b c q) s) = 0 := by
  have h := Unreduced.tensor_bar_smul C (0 : k) g p (Arrow.zero b c q) s
  rw [arrow_zero_smul, zero_smul] at h
  exact h

/-- Evaluating a lifted linear map on an unreduced pure tensor recovers the raw map. -/
@[simp] theorem unreduced_lift_tensor {M : Type} [AddCommGroup M] [Module k M]
    (f : Unreduced.Raw C →ₗ[k] M) (hf : ∀ x, Unreduced.Relation C x → f x = 0)
    (w : Unreduced.Word C) :
    Unreduced.lift C f hf (Unreduced.tensor C w) = f (Finsupp.single w 1) :=
  rfl

/-- Two linear maps out of `Unreduced.Chains C` agree iff they agree on all pure unreduced
tensors. -/
theorem unreduced_chains_hom_ext {M : Type} [AddCommGroup M] [Module k M]
    {f g : Unreduced.Chains C →ₗ[k] M}
    (h : ∀ w : Unreduced.Word C, f (Unreduced.tensor C w) = g (Unreduced.tensor C w)) :
    f = g := by
  exact LinearMap.ext fun x =>
    Unreduced.mem_of_tensors (LinearMap.eqLocus f g) (fun w => h w) x

/-- The unreduced open-word internal boundary squares to zero as a linear map. -/
theorem unreduced_open_tailMap_sq (a b : C.Obj) :
    Unreduced.OpenWord.tailMap (C := C) a b ∘ₗ Unreduced.OpenWord.tailMap a b = 0 := by
  refine Finsupp.lhom_ext fun w r => ?_
  simp only [LinearMap.comp_apply, Unreduced.OpenWord.tailMap_single, map_smul,
    Unreduced.OpenWord.tail_sq, smul_zero, LinearMap.zero_apply]

/-- Unreduced contraction commutes with the open-word internal boundary as linear maps. -/
theorem unreduced_open_tailMap_comp_contractMap {a b c : C.Obj} (f : Arrow C b c) :
    Unreduced.OpenWord.tailMap (C := C) a b ∘ₗ Unreduced.OpenWord.contractMap f =
      Unreduced.OpenWord.contractMap f ∘ₗ Unreduced.OpenWord.tailMap a c := by
  refine Finsupp.lhom_ext fun w r => ?_
  simp only [LinearMap.comp_apply, Unreduced.OpenWord.contractMap_single,
    Unreduced.OpenWord.tailMap_single, map_smul, Unreduced.OpenWord.tail_contract]

/-- Postcomposition on the cyclic coefficient commutes with the unreduced open-word boundary. -/
theorem unreduced_open_tailMap_comp_postMap {a b c : C.Obj} (f : Arrow C a b) :
    Unreduced.OpenWord.tailMap (C := C) b c ∘ₗ Unreduced.OpenWord.postMap f =
      Unreduced.OpenWord.postMap f ∘ₗ Unreduced.OpenWord.tailMap a c := by
  refine Finsupp.lhom_ext fun w r => ?_
  simp only [LinearMap.comp_apply, Unreduced.OpenWord.postMap_single,
    Unreduced.OpenWord.tailMap_single, map_smul, Unreduced.OpenWord.postCoeff,
    Unreduced.OpenWord.tail_post]

/-- Intertwining identity `F ∘ d = T ∘ F` for the unreduced raw boundary. -/
theorem unreduced_firstMap_comp_rawBoundary (C : DGCat k) :
    Unreduced.firstMap C ∘ₗ Unreduced.rawBoundary C =
      Unreduced.totalTail C ∘ₗ Unreduced.firstMap C := by
  rw [Unreduced.rawBoundary_eq, LinearMap.comp_sub, Unreduced.first_identity, add_sub_cancel_left]

/-- Intertwining identity `d ∘ F = F ∘ T` for the unreduced raw boundary. -/
theorem unreduced_rawBoundary_comp_firstMap (C : DGCat k) :
    Unreduced.rawBoundary C ∘ₗ Unreduced.firstMap C =
      Unreduced.firstMap C ∘ₗ Unreduced.totalTail C := by
  rw [Unreduced.rawBoundary_eq, LinearMap.sub_comp, Unreduced.first_identity, add_sub_cancel_right]

/-- Composition `d ∘ T = F ∘ T` for the unreduced raw boundary. -/
theorem unreduced_rawBoundary_comp_totalTail (C : DGCat k) :
    Unreduced.rawBoundary C ∘ₗ Unreduced.totalTail C =
      Unreduced.firstMap C ∘ₗ Unreduced.totalTail C := by
  rw [Unreduced.rawBoundary_eq, LinearMap.sub_comp, Unreduced.totalTail_sq, sub_zero]

/-- Composition `T ∘ d = T ∘ F` for the unreduced raw boundary. -/
theorem unreduced_totalTail_comp_rawBoundary (C : DGCat k) :
    Unreduced.totalTail C ∘ₗ Unreduced.rawBoundary C =
      Unreduced.totalTail C ∘ₗ Unreduced.firstMap C := by
  rw [Unreduced.rawBoundary_eq, LinearMap.comp_sub, Unreduced.totalTail_sq, sub_zero]

/-- Anti-commutator identity `F ∘ d + d ∘ F = F²` for the unreduced raw boundary. -/
theorem unreduced_firstMap_anticomm_rawBoundary (C : DGCat k) :
    Unreduced.firstMap C ∘ₗ Unreduced.rawBoundary C +
      Unreduced.rawBoundary C ∘ₗ Unreduced.firstMap C =
        Unreduced.firstMap C ∘ₗ Unreduced.firstMap C := by
  rw [unreduced_firstMap_comp_rawBoundary, unreduced_rawBoundary_comp_firstMap,
    Unreduced.first_identity, add_comm]

/-- Every length-zero unreduced cyclic tensor is a cocycle. -/
theorem unreduced_boundary_tensor_nil {a : C.Obj} (g : Arrow C a a) :
    Unreduced.boundary C (Unreduced.tensor C (Unreduced.cyclic C g (.nil a))) = 0 := by
  simp [Unreduced.boundary_tensor, Unreduced.boundaryEval, Unreduced.cyclic, Unreduced.boundary_nil]

/-- Length-one unreduced cyclic boundary formula `d(g [f]) = (g ∘ f)[] - (f ∘ g)[]`, valid
for all nonnegative weights including weight zero. -/
theorem unreduced_boundary_tensor_one {a b : C.Obj} (g : Arrow C b a) (f : Arrow C a b) :
    Unreduced.boundary C (Unreduced.tensor C (Unreduced.cyclic C g (.cons f (.nil b)))) =
      Unreduced.tensor C (Unreduced.cyclic C (g.comp f) (.nil b)) -
        Unreduced.tensor C (Unreduced.cyclic C (f.comp g) (.nil a)) := by
  rw [Unreduced.boundary_tensor, Unreduced.boundaryEval]
  change (Unreduced.relations C).mkQ
    (Unreduced.Word.boundary (⟨a, b, g, .cons f (.nil b)⟩ : Unreduced.Word C)) = _
  rw [Unreduced.boundary_one, map_sub]
  rfl

/-- Length-two unreduced cyclic boundary formula. -/
theorem unreduced_boundary_tensor_two {a b c : C.Obj} (g : Arrow C c a) (f₁ : Arrow C a b)
    (f₂ : Arrow C b c) :
    Unreduced.boundary C
        (Unreduced.tensor C (Unreduced.cyclic C g (.cons f₁ (.cons f₂ (.nil c))))) =
      Unreduced.tensor C (Unreduced.cyclic C (g.comp f₁) (.cons f₂ (.nil c))) -
        Unreduced.tensor C (Unreduced.cyclic C g (.cons (f₁.comp f₂) (.nil c))) +
        Unreduced.tensor C (Unreduced.cyclic C (f₂.comp g) (.cons f₁ (.nil b))) := by
  rw [Unreduced.boundary_tensor, Unreduced.boundaryEval_eq, Unreduced.tailEval_cons,
    Unreduced.tailEval_cons, Unreduced.tailEval_nil, sub_zero]
  simp only [Unreduced.firstEval, Unreduced.firstFace, Unreduced.headTensor,
    Unreduced.OpenWord.contract, Unreduced.evalPrefix_single, Unreduced.cyclic,
    Unreduced.Path.append, Unreduced.tensor]
  abel

/-- Every unreduced bidegree projector lands in its homogeneous summand. -/
theorem unreduced_bidegProject_mem_degree (d : ℤ × ℤ) (x : Unreduced.Chains C) :
    Unreduced.bidegProject d x ∈ Unreduced.degree C d.1 d.2 := by
  refine Unreduced.mem_of_tensors ((Unreduced.degree C d.1 d.2).comap (Unreduced.bidegProject d))
    (fun w => ?_) x
  simp only [Submodule.mem_comap, Unreduced.bidegProject_tensor]
  split_ifs with h
  · rw [← h]; exact Unreduced.tensor_mem_degree w
  · exact zero_mem _

/-- An unreduced tensor belongs to bidegree `(h, q)` iff `bidegProject (h, q)` fixes it. -/
theorem unreduced_mem_degree_iff_bidegProject_eq (d : ℤ × ℤ) (x : Unreduced.Chains C) :
    x ∈ Unreduced.degree C d.1 d.2 ↔ Unreduced.bidegProject d x = x := by
  constructor
  · intro hx
    simpa only [ite_true] using Unreduced.bidegProject_of_mem d d hx
  · intro hx
    rw [← hx]
    exact unreduced_bidegProject_mem_degree d x

/-- Each unreduced bidegree projector is idempotent. -/
theorem unreduced_bidegProject_idempotent (d : ℤ × ℤ) :
    Unreduced.bidegProject (C := C) d ∘ₗ Unreduced.bidegProject d = Unreduced.bidegProject d := by
  refine unreduced_chains_hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, Unreduced.bidegProject_tensor]
  split_ifs with h <;> simp [h]

/-- Transport `Unreduced.tensor_mem_degree` along an explicit bidegree equality. -/
theorem unreduced_tensor_mem_degree_of_eq {h q : ℤ} {w : Unreduced.Word C}
    (hw : w.degree = (h, q)) : Unreduced.tensor C w ∈ Unreduced.degree C h q := by
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hw
  exact Unreduced.tensor_mem_degree w

/-- Distinct unreduced bidegree projectors are orthogonal. -/
theorem unreduced_bidegProject_orthogonal {d e : ℤ × ℤ} (hne : d ≠ e) :
    Unreduced.bidegProject (C := C) d ∘ₗ Unreduced.bidegProject e = 0 := by
  refine unreduced_chains_hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Unreduced.bidegProject_tensor]
  by_cases h : w.degree = e
  · rw [ite_eq_left h, Unreduced.bidegProject_tensor,
      ite_eq_right (fun hd => hne (hd.symm.trans h))]
  · simp [h]

/-- `Unreduced.bidegProject d` agrees with the abstract `GComplex.proj d` of
`Unreduced.complex C`. -/
theorem unreduced_bidegProject_eq_complex_proj (d : ℤ × ℤ) :
    Unreduced.bidegProject (C := C) d = (Unreduced.complex C).proj d := by
  refine unreduced_chains_hom_ext fun w => ?_
  rw [Unreduced.bidegProject_tensor]
  by_cases hde : w.degree = d
  · rw [ite_eq_left hde, ← hde]
    exact ((Unreduced.complex C).proj_of_mem w.degree (Unreduced.tensor_mem_degree w)).symm
  · rw [ite_eq_right hde]
    exact ((Unreduced.complex C).proj_of_mem_ne hde (Unreduced.tensor_mem_degree w)).symm

/-- Unreduced bidegree projectors intertwine with `Unreduced.boundary C` with shift `(1, 0)`. -/
theorem unreduced_bidegProject_boundary_comm (h q : ℤ) :
    Unreduced.bidegProject (C := C) (h + 1, q) ∘ₗ Unreduced.boundary C =
      Unreduced.boundary C ∘ₗ Unreduced.bidegProject (h, q) := by
  refine unreduced_chains_hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, Unreduced.bidegProject_tensor]
  by_cases hw : w.degree = (h, q)
  · rw [ite_eq_left hw]
    have hmem : Unreduced.boundary C (Unreduced.tensor C w) ∈ Unreduced.degree C (h + 1) q :=
      Unreduced.boundary_mem (unreduced_tensor_mem_degree_of_eq hw)
    simpa only [ite_true] using Unreduced.bidegProject_of_mem (h + 1, q) (h + 1, q) hmem
  · rw [ite_eq_right hw, map_zero]
    have hmem : Unreduced.boundary C (Unreduced.tensor C w) ∈
        Unreduced.degree C (w.degree.1 + 1) w.degree.2 :=
      Unreduced.boundary_mem (Unreduced.tensor_mem_degree w)
    have hne : (w.degree.1 + 1, w.degree.2) ≠ (h + 1, q) := by
      intro heq
      apply hw
      have h1 : w.degree.1 + 1 = h + 1 := congrArg Prod.fst heq
      have h2 : w.degree.2 = q := congrArg Prod.snd heq
      exact Prod.ext (by omega) h2
    simpa only [ite_eq_right hne] using
      Unreduced.bidegProject_of_mem (w.degree.1 + 1, w.degree.2) (h + 1, q) hmem

/-- The unreduced parity operator is an involution. -/
theorem unreduced_parity_sq (C : DGCat k) :
    Unreduced.parity (C := C) ∘ₗ Unreduced.parity = LinearMap.id :=
  (Unreduced.complex C).sgn_comp_sgn

/-- The unreduced parity operator anticommutes with `Unreduced.boundary C`. -/
theorem unreduced_parity_anticomm_boundary (C : DGCat k) :
    Unreduced.parity (C := C) ∘ₗ Unreduced.boundary C =
      -(Unreduced.boundary C ∘ₗ Unreduced.parity) :=
  (Unreduced.complex C).sgn_comp_d

/-- Cohomology of `Unreduced.complex C` vanishes in strictly positive homological degrees. -/
theorem unreduced_Hdeg_h (C : DGCat k) {h q : ℤ} (hh : 0 < h) :
    (Unreduced.complex C).Hdeg h q = ⊥ :=
  hdeg_eq_bot_of_deg_eq_bot (Unreduced.complex C) (Unreduced.degree_h hh)

/-- Cohomology of `Unreduced.complex C` vanishes in strictly negative quantum degrees. -/
theorem unreduced_Hdeg_q_neg (C : DGCat k) {h q : ℤ} (hq : q < 0) :
    (Unreduced.complex C).Hdeg h q = ⊥ :=
  hdeg_eq_bot_of_deg_eq_bot (Unreduced.complex C) (Unreduced.degree_q_neg hq)

/-- Cohomology of `Unreduced.complex C` is supported in nonpositive homological degrees. -/
theorem unreduced_cohHLE_zero (C : DGCat k) : (Unreduced.complex C).CohHLE 0 :=
  fun _ _ hh => unreduced_Hdeg_h C hh

/-- Every unreduced bidegree projector preserves the degenerate submodule `degenerates C`. -/
theorem unreduced_degenerates_bidegProject_mem (d : ℤ × ℤ) {x : Unreduced.Chains C}
    (hx : x ∈ Unreduced.degenerates C) :
    Unreduced.bidegProject d x ∈ Unreduced.degenerates C := by
  refine (Submodule.span_le.2 ?_ : Unreduced.degenerates C ≤
    (Unreduced.degenerates C).comap (Unreduced.bidegProject d)) hx
  rintro y ⟨w, hp, rfl⟩
  change Unreduced.bidegProject d (Unreduced.tensor C w) ∈ Unreduced.degenerates C
  rw [Unreduced.bidegProject_tensor]
  split_ifs
  · exact Submodule.subset_span ⟨w, hp, rfl⟩
  · exact zero_mem _

/-- Relative normalization projection `Unreduced.project C` intertwines unreduced and positive
bidegree projectors. -/
theorem unreduced_project_bidegProject_comm (d : ℤ × ℤ) :
    project (C := C) d ∘ₗ Unreduced.project C =
      Unreduced.project C ∘ₗ Unreduced.bidegProject d := by
  refine unreduced_chains_hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, Unreduced.project_tensor, Unreduced.bidegProject_tensor]
  by_cases hp : w.path.Positive
  · have hdeg : (Hochschild.cyclic C w.coeff (w.path.reduce hp)).degree = w.degree := by
      simp [Hochschild.cyclic, Hochschild.Word.degree, Hochschild.OpenWord.hdeg,
        Hochschild.OpenWord.weight, Unreduced.Word.degree]
    by_cases hd : w.degree = d
    · simp [hp, hd, hdeg]
    · simp [hp, hd, hdeg]
  · by_cases hd : w.degree = d <;> simp [hp, hd]

/-- The normalization idempotent `Unreduced.normalize C` commutes with every unreduced
bidegree projector. -/
theorem unreduced_normalize_bidegProject_comm (d : ℤ × ℤ) :
    Unreduced.normalize C ∘ₗ Unreduced.bidegProject d =
      Unreduced.bidegProject d ∘ₗ Unreduced.normalize C := by
  refine unreduced_chains_hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, Unreduced.normalize_tensor, Unreduced.bidegProject_tensor]
  by_cases hp : w.path.Positive <;> by_cases hd : w.degree = d <;> simp [hp, hd]

/-- The normalization idempotent preserves every homogeneous bidegree summand. -/
theorem unreduced_normalize_mem_degree {h q : ℤ} {x : Unreduced.Chains C}
    (hx : x ∈ Unreduced.degree C h q) :
    Unreduced.normalize C x ∈ Unreduced.degree C h q :=
  Unreduced.insert_mem_degree (Unreduced.project_mem_degree hx)

/-- Any unreduced word with a weight-zero arrow in any bar slot vanishes in `Normalized C`. -/
theorem unreduced_normalizedTensor_zero_weight_bar {a b c e : C.Obj} (g : Arrow C e a)
    (p : Unreduced.Path C a b) (f : Arrow C b c) (hf : f.weight = 0)
    (s : Unreduced.Path C c e) :
    Unreduced.normalizedTensor C (Unreduced.barSlot C g p f s) = 0 := by
  refine Unreduced.normalizedTensor_degenerate C _ ?_
  intro hpos
  have h1 : (p.append (.cons f s)).Positive := hpos
  rw [Unreduced.Path.positive_append] at h1
  exact (Nat.not_lt_zero 0) (hf ▸ h1.2.1)

/-- The image of positive cyclic chains and the degenerate submodule are disjoint inside
`Unreduced.Chains C`. -/
theorem unreduced_range_insert_disjoint_degenerates (C : DGCat k) :
    Disjoint (LinearMap.range (Unreduced.insert C)) (Unreduced.degenerates C) := by
  rw [Submodule.disjoint_def]
  rintro x ⟨y, rfl⟩ hxdeg
  have hproj : Unreduced.project C (Unreduced.insert C y) = 0 :=
    Unreduced.degenerates_le_ker_project C hxdeg
  have hy : y = 0 := by
    have hid := LinearMap.congr_fun (Unreduced.project_insert C) y
    simpa only [LinearMap.comp_apply, LinearMap.id_apply, hproj] using hid.symm
  rw [hy, map_zero]

/-- `Unreduced.Chains C` is the sum of `range (Unreduced.insert C)` and `degenerates C`. -/
theorem unreduced_range_insert_sup_degenerates (C : DGCat k) :
    LinearMap.range (Unreduced.insert C) ⊔ Unreduced.degenerates C = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hdiff : x - Unreduced.normalize C x ∈ Unreduced.degenerates C := by
    rw [← Unreduced.ker_normalize C, LinearMap.mem_ker, map_sub]
    have hidem := LinearMap.congr_fun (Unreduced.normalize_idempotent C) x
    simpa only [LinearMap.comp_apply, sub_eq_zero] using hidem.symm
  have hmem : Unreduced.normalize C x ∈ LinearMap.range (Unreduced.insert C) :=
    ⟨Unreduced.project C x, rfl⟩
  have hsum := Submodule.add_mem_sup hmem hdiff
  simpa only [add_sub_cancel] using hsum

/-- Every unreduced chain decomposes canonically into its normalized (positive) part and its
degenerate part, both staying within the same bidegree whenever `x` is homogeneous. -/
theorem unreduced_chains_split_eq (x : Unreduced.Chains C) :
    x = Unreduced.normalize C x + (x - Unreduced.normalize C x) ∧
      Unreduced.normalize C x ∈ LinearMap.range (Unreduced.insert C) ∧
      x - Unreduced.normalize C x ∈ Unreduced.degenerates C := by
  refine ⟨by abel, ⟨Unreduced.project C x, rfl⟩, ?_⟩
  rw [← Unreduced.ker_normalize C, LinearMap.mem_ker, map_sub]
  have hidem := LinearMap.congr_fun (Unreduced.normalize_idempotent C) x
  simpa only [LinearMap.comp_apply, sub_eq_zero] using hidem.symm

/-- Unified package for the unreduced cyclic bar complex, its bigrading, its degenerate
submodule, and its relative normalization (`Unreduced`, `UnreducedBoundary`,
`UnreducedDifferential`, `UnreducedGrading`; Paper X l.3980–3984). -/
structure UnreducedCyclicBarPackage (C : DGCat k) where
  /-- The bigraded `GComplex` of unreduced cyclic tensors. -/
  gcomplex : GComplex k
  /-- Identification with `Unreduced.complex C`. -/
  gcomplex_eq : gcomplex = Unreduced.complex C
  /-- Raw unreduced boundary decomposition `d = F - T`. -/
  raw_decomp : Unreduced.rawBoundary C = Unreduced.firstMap C - Unreduced.totalTail C
  /-- Raw unreduced noncyclic faces square to zero. -/
  tail_sq : Unreduced.totalTail C ∘ₗ Unreduced.totalTail C = 0
  /-- Raw unreduced cyclic face identity `F² = F T + T F`. -/
  face_identity : Unreduced.firstMap C ∘ₗ Unreduced.firstMap C =
    Unreduced.firstMap C ∘ₗ Unreduced.totalTail C +
      Unreduced.totalTail C ∘ₗ Unreduced.firstMap C
  /-- Raw unreduced boundary squares to zero in every bar length. -/
  raw_sq : Unreduced.rawBoundary C ∘ₗ Unreduced.rawBoundary C = 0
  /-- Descended unreduced boundary squares to zero. -/
  descended_sq : Unreduced.boundary C ∘ₗ Unreduced.boundary C = 0
  /-- Unreduced differential has bidegree `(1, 0)`. -/
  diff_bideg : ∀ {h q : ℤ} {x : Unreduced.Chains C},
    x ∈ Unreduced.degree C h q → Unreduced.boundary C x ∈ Unreduced.degree C (h + 1) q
  /-- Degenerate words vanish in the relative normalization quotient. -/
  degenerate_vanish : ∀ (w : Unreduced.Word C), ¬ w.path.Positive →
    Unreduced.normalizedTensor C w = 0
  /-- Relative normalization projection preserves every bidegree `(h, q)`. -/
  project_bideg : ∀ {h q : ℤ} {x : Unreduced.Chains C},
    x ∈ Unreduced.degree C h q → Unreduced.project C x ∈ degree C h q
  /-- Direct-sum splitting `range insert ∩ degenerates = ⊥`. -/
  split_disjoint : Disjoint (LinearMap.range (Unreduced.insert C)) (Unreduced.degenerates C)
  /-- Direct-sum splitting `range insert ⊔ degenerates = ⊤`. -/
  split_sup : LinearMap.range (Unreduced.insert C) ⊔ Unreduced.degenerates C = ⊤
  /-- Linear equivalence between relative normalized chains and positive cyclic chains. -/
  normEquiv : Unreduced.Normalized C ≃ₗ[k] Chains C
  /-- Unreduced cohomology vanishes for `h > 0`. -/
  coh_h_le_zero : gcomplex.CohHLE 0
  /-- Unreduced cohomology vanishes for `q < 0`. -/
  coh_q_neg : ∀ {h q : ℤ}, q < 0 → gcomplex.Hdeg h q = ⊥

/-- Canonical construction of `UnreducedCyclicBarPackage` for any `DGCat k`. -/
def UnreducedCyclicBarPackage.canonical (C : DGCat k) : UnreducedCyclicBarPackage C where
  gcomplex := Unreduced.complex C
  gcomplex_eq := rfl
  raw_decomp := Unreduced.rawBoundary_eq
  tail_sq := Unreduced.totalTail_sq
  face_identity := Unreduced.first_identity
  raw_sq := Unreduced.rawBoundary_sq
  descended_sq := Unreduced.boundary_sq C
  diff_bideg := Unreduced.boundary_mem
  degenerate_vanish := Unreduced.normalizedTensor_degenerate C
  project_bideg := Unreduced.project_mem_degree
  split_disjoint := unreduced_range_insert_disjoint_degenerates C
  split_sup := unreduced_range_insert_sup_degenerates C
  normEquiv := Unreduced.normalizationEquiv C
  coh_h_le_zero := unreduced_cohHLE_zero C
  coh_q_neg := fun hq => unreduced_Hdeg_q_neg C hq

end UnreducedCyclicBar

/-! ## Section 5: Normalized Subcomplex & Unit-Insertion Contraction Package
(`UnreducedInclusion`, `UnreducedUnits`) -/

section NormalizedSubcomplexAndUnitContraction

variable {k : Type} [CommRing k] {C : DGCat k}

/-- The positive-to-unreduced chain inclusion `Unreduced.insert C` is injective. -/
theorem insert_injective (C : DGCat k) : Function.Injective (Unreduced.insert C) := by
  intro x y h
  have hp := congrArg (Unreduced.project C) h
  have hx := LinearMap.congr_fun (Unreduced.project_insert C) x
  have hy := LinearMap.congr_fun (Unreduced.project_insert C) y
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  rw [← hx, ← hy, hp]

/-- Positive inclusion intertwines positive and unreduced bidegree projectors. -/
theorem insert_bidegProject_comm (d : ℤ × ℤ) :
    Unreduced.bidegProject d ∘ₗ Unreduced.insert C = Unreduced.insert C ∘ₗ project d := by
  refine chains_hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, Unreduced.insert_tensor, Unreduced.bidegProject_tensor,
    Unreduced.degree_forget, project_tensor]
  split_ifs <;> simp

/-- Positive inclusion intertwines the homological parity operators. -/
theorem insert_parity_comm (C : DGCat k) :
    Unreduced.parity (C := C) ∘ₗ Unreduced.insert C = Unreduced.insert C ∘ₗ parity :=
  ((Unreduced.insertHom C).comp_sgn).symm

/-- Compression identity: the positive cyclic boundary equals
`project ∘ Unreduced.boundary ∘ insert`. -/
theorem project_comp_boundary_comp_insert (C : DGCat k) :
    Unreduced.project C ∘ₗ Unreduced.boundary C ∘ₗ Unreduced.insert C = boundary C := by
  rw [Unreduced.boundary_insert, ← LinearMap.comp_assoc, Unreduced.project_insert,
    LinearMap.id_comp]

/-- Compressing `Unreduced.boundary` on the positive subcomplex by `Unreduced.normalize`
recovers `insert ∘ boundary`. -/
theorem normalize_comp_boundary_comp_insert (C : DGCat k) :
    Unreduced.normalize C ∘ₗ Unreduced.boundary C ∘ₗ Unreduced.insert C =
      Unreduced.insert C ∘ₗ boundary C := by
  change (Unreduced.insert C ∘ₗ Unreduced.project C) ∘ₗ
    (Unreduced.boundary C ∘ₗ Unreduced.insert C) = _
  rw [LinearMap.comp_assoc, project_comp_boundary_comp_insert]

/-- A positive cyclic chain `x` is a cocycle in `complex C` iff `insert C x` is a cocycle in
`Unreduced.complex C`. -/
theorem insert_mem_cocycles_iff (x : Chains C) :
    Unreduced.insert C x ∈ (Unreduced.complex C).cocycles ↔ x ∈ (complex C).cocycles := by
  change Unreduced.boundary C (Unreduced.insert C x) = 0 ↔ boundary C x = 0
  have hcomm := LinearMap.congr_fun (Unreduced.boundary_insert (C := C)) x
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm]
  constructor
  · intro h
    exact insert_injective C (h.trans (map_zero _).symm)
  · intro h
    rw [h, map_zero]

/-- Positive inclusion sends coboundaries of `complex C` into coboundaries of
`Unreduced.complex C`. -/
theorem insert_maps_coboundaries {x : Chains C} (hx : x ∈ (complex C).coboundaries) :
    Unreduced.insert C x ∈ (Unreduced.complex C).coboundaries := by
  rcases hx with ⟨y, rfl⟩
  refine ⟨Unreduced.insert C y, ?_⟩
  have hcomm := LinearMap.congr_fun (Unreduced.boundary_insert (C := C)) y
  exact hcomm

/-- Evaluating the induced cohomology map `(Unreduced.insertHom C).mapH` on a positive
cocycle class applies `Unreduced.insert C` to its representative. -/
theorem insertHom_mapH_cls {x : Chains C} (hx : boundary C x = 0) :
    (Unreduced.insertHom C).mapH ((complex C).cls x hx) =
      (Unreduced.complex C).cls (Unreduced.insert C x)
        (by
          change Unreduced.boundary C (Unreduced.insert C x) = 0
          rw [← LinearMap.comp_apply, Unreduced.boundary_insert, LinearMap.comp_apply, hx,
            map_zero]) :=
  rfl

/-- The induced cohomology map `(Unreduced.insertHom C).mapH` preserves every bidegree
`H^{h, q}`. -/
theorem insertHom_mapH_mem_Hdeg {h q : ℤ} {ξ : (complex C).H} (hξ : ξ ∈ (complex C).Hdeg h q) :
    (Unreduced.insertHom C).mapH ξ ∈ (Unreduced.complex C).Hdeg h q :=
  mapH_mem_Hdeg (Unreduced.insertHom C) hξ

/-- Embed a positive open word into unreduced open words by forgetting positivity proofs. -/
def forgetOpenWord {a b : C.Obj} (w : OpenWord C a b) : Unreduced.OpenWord (C := C) a b :=
  ⟨w.endObj, w.coeff, Unreduced.Path.forget w.path⟩

/-- Raw internal/last faces commute with forgetting positivity on open words. -/
theorem raw_tailBoundary_forget {a b c : C.Obj} (g : Arrow C c a) (p : Path C b c) :
    Unreduced.OpenWord.tailBoundary g (Unreduced.Path.forget p) =
      Finsupp.lmapDomain k k (forgetOpenWord (C := C)) (OpenWord.tailBoundary g p) := by
  induction p with
  | nil => simp [OpenWord.tailBoundary, Unreduced.OpenWord.tailBoundary, Unreduced.Path.forget]
  | cons f hf p ih =>
    cases p with
    | nil =>
      simp [OpenWord.tailBoundary, Unreduced.OpenWord.tailBoundary, Unreduced.Path.forget,
        forgetOpenWord]
    | cons f' hf' p =>
      simp only [OpenWord.tailBoundary, Unreduced.OpenWord.tailBoundary, Unreduced.Path.forget,
        map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at ih ⊢
      rw [ih]
      congr 1
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl

/-- Raw cyclic first face commutes with `Unreduced.forget`. -/
theorem raw_firstFace_forget (w : Word C) :
    Unreduced.firstFace (Unreduced.forget w) =
      Finsupp.lmapDomain k k (Unreduced.forget (C := C)) (firstFace w) := by
  rcases w with ⟨a, e, g, p⟩
  cases p <;> simp [firstFace, Unreduced.firstFace, Unreduced.forget, Unreduced.Path.forget]

/-- Raw cyclic boundary commutes with `Unreduced.forget` on every positive cyclic word. -/
theorem raw_boundary_forget (w : Word C) :
    (Unreduced.forget w).boundary =
      Finsupp.lmapDomain k k (Unreduced.forget (C := C)) w.boundary := by
  rcases w with ⟨a, e, g, p⟩
  cases p with
  | nil =>
    simp [Word.boundary, Unreduced.Word.boundary, Unreduced.forget, Unreduced.Path.forget]
  | cons f hf p =>
    simp only [Word.boundary, Unreduced.Word.boundary, Unreduced.forget, Unreduced.Path.forget,
      map_sub, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    rw [show Unreduced.Path.cons f (Unreduced.Path.forget p) =
        Unreduced.Path.forget (.cons f hf p) from rfl, raw_tailBoundary_forget]
    simp only [Finsupp.lmapDomain_apply]
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl

/-- The unit arrow `Arrow.unit C a` has weight zero. -/
@[simp] theorem arrow_unit_weight (a : C.Obj) : (Arrow.unit C a).weight = 0 := rfl

/-- The unit arrow is idempotent under homogeneous arrow composition. -/
theorem arrow_unit_comp_unit (a : C.Obj) :
    (Arrow.unit C a).comp (Arrow.unit C a) = Arrow.unit C a :=
  Arrow.unit_comp (Arrow.unit C a)

/-- Postcomposing an open word's coefficient with the unit arrow is the identity. -/
@[simp] theorem openWord_postCoeff_unit {a b : C.Obj} (w : Unreduced.OpenWord (C := C) a b) :
    Unreduced.OpenWord.postCoeff (Arrow.unit C a) w = w := by
  cases w
  simp [Unreduced.OpenWord.postCoeff]

/-- Linear postcomposition by the unit arrow is the identity on open formal chains. -/
@[simp] theorem openWord_postMap_unit (a b : C.Obj) :
    Unreduced.OpenWord.postMap (C := C) (c := b) (Arrow.unit C a) = LinearMap.id := by
  refine Finsupp.lhom_ext fun w r => ?_
  simp [Unreduced.OpenWord.postMap]

/-- Linear contraction by the unit arrow is the identity on open formal chains. -/
@[simp] theorem openWord_contractMap_unit (a b : C.Obj) :
    Unreduced.OpenWord.contractMap (C := C) (a := a) (Arrow.unit C b) = LinearMap.id := by
  refine Finsupp.lhom_ext fun w r => ?_
  simp [Unreduced.OpenWord.contractMap]

/-- Strict acyclicity of the open unreduced bar complex: every `tailMap`-cocycle is a
`tailMap`-coboundary via `unitInsertion` (Paper X l.3980–3984). -/
theorem openBar_exact_of_tailMap_eq_zero {a b : C.Obj}
    {x : Unreduced.OpenWord (C := C) a b →₀ k}
    (hx : Unreduced.OpenWord.tailMap a b x = 0) :
    x = Unreduced.OpenWord.tailMap a b (Unreduced.OpenWord.unitInsertion a b x) := by
  have h := LinearMap.congr_fun (Unreduced.OpenWord.unitInsertion_contraction (C := C) a b) x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hx, map_zero,
    add_zero] at h
  exact h.symm

/-- The open unreduced bar complex `(OpenWord a b →₀ k, tailMap a b)` is strictly acyclic:
`ker (tailMap a b) = range (tailMap a b)` in all bar lengths. -/
theorem openBar_ker_eq_range (a b : C.Obj) :
    LinearMap.ker (Unreduced.OpenWord.tailMap (C := C) a b) =
      LinearMap.range (Unreduced.OpenWord.tailMap (C := C) a b) := by
  apply le_antisymm
  · intro x hx
    exact ⟨Unreduced.OpenWord.unitInsertion a b x,
      (openBar_exact_of_tailMap_eq_zero hx).symm⟩
  · rintro _ ⟨y, rfl⟩
    exact LinearMap.congr_fun (unreduced_open_tailMap_sq a b) y

/-- Unit insertion increases path length by `1` and preserves total quantum weight, so it
acts with bidegree `(-1, 0)` on closed words. -/
theorem unitInsertion_close_degree {a : C.Obj} (w : Unreduced.OpenWord (C := C) a a) :
    (Unreduced.OpenWord.prepend (Arrow.unit C a) w).close.degree =
      (w.close.degree.1 - 1, w.close.degree.2) := by
  rcases w with ⟨e, g, p⟩
  simp only [Unreduced.OpenWord.prepend, Unreduced.OpenWord.close, Unreduced.Word.degree,
    Unreduced.Path.length, Unreduced.Path.weight, arrow_unit_weight, zero_add]
  ext <;> push_cast <;> ring

/-- Every unit-inserted closed word fails positivity, because its leading bar letter has
weight zero. -/
theorem close_unitInsertion_not_positive {a : C.Obj} (w : Unreduced.OpenWord (C := C) a a) :
    ¬ (Unreduced.OpenWord.prepend (Arrow.unit C a) w).close.path.Positive := by
  intro hpos
  have h0 : 0 < (Arrow.unit C a).weight := hpos.1
  simp [arrow_unit_weight] at h0

/-- Any cyclic word containing a unit arrow in any bar slot vanishes in `Unreduced.Normalized C`. -/
theorem normalizedTensor_unit_bar_eq_zero {a b e : C.Obj} (g : Arrow C e a)
    (p : Unreduced.Path C a b) (s : Unreduced.Path C b e) :
    Unreduced.normalizedTensor C (Unreduced.barSlot C g p (Arrow.unit C b) s) = 0 :=
  unreduced_normalizedTensor_zero_weight_bar g p (Arrow.unit C b) rfl s

/-- Closing a unit-inserted formal open chain lands in the degenerate submodule
`Unreduced.degenerates C`. -/
theorem close_unitInsertion_mem_degenerates (a : C.Obj)
    (x : Unreduced.OpenWord (C := C) a a →₀ k) :
    (Unreduced.relations C).mkQ
      (Unreduced.closeMap a (Unreduced.OpenWord.unitInsertion a a x)) ∈
        Unreduced.degenerates C := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simpa only [map_add] using Submodule.add_mem _ hx hy
  | single w r =>
    rw [Unreduced.OpenWord.unitInsertion, Unreduced.OpenWord.prependMap_single,
      Unreduced.closeMap_single, ← Finsupp.smul_single_one, map_smul]
    exact Submodule.smul_mem _ r
      (Submodule.subset_span ⟨_, close_unitInsertion_not_positive w, rfl⟩)

/-- Projecting a closed unit-inserted open chain to positive cyclic chains yields zero. -/
theorem project_close_unitInsertion_eq_zero (a : C.Obj)
    (x : Unreduced.OpenWord (C := C) a a →₀ k) :
    Unreduced.project C
      ((Unreduced.relations C).mkQ
        (Unreduced.closeMap a (Unreduced.OpenWord.unitInsertion a a x))) = 0 :=
  Unreduced.degenerates_le_ker_project C (close_unitInsertion_mem_degenerates a x)

/-- Exact cyclic chain-map identity for unit insertion:
`Unreduced.rawBoundary ∘ closeMap a ∘ unitInsertion = closeMap a ∘ unitInsertion ∘ tailMap`.
Here the cyclic first face `firstMap` cancels the leading contraction `contractMap (unit a) = id`
produced by `tailMap ∘ unitInsertion = id - unitInsertion ∘ tailMap` (Paper X l.3980–3984). -/
theorem rawBoundary_comp_close_unitInsertion (a : C.Obj) :
    Unreduced.rawBoundary C ∘ₗ Unreduced.closeMap a ∘ₗ Unreduced.OpenWord.unitInsertion a a =
      Unreduced.closeMap a ∘ₗ Unreduced.OpenWord.unitInsertion a a ∘ₗ
        Unreduced.OpenWord.tailMap a a := by
  have hbc := congrArg (· ∘ₗ Unreduced.OpenWord.unitInsertion (C := C) a a)
    (Unreduced.boundary_close (C := C) a)
  simp only [LinearMap.sub_comp, LinearMap.comp_assoc] at hbc
  have hfp : Unreduced.firstMap C ∘ₗ Unreduced.closeMap a ∘ₗ
      Unreduced.OpenWord.unitInsertion a a = Unreduced.closeMap a := by
    rw [Unreduced.OpenWord.unitInsertion, Unreduced.first_prepend, openWord_postMap_unit,
      LinearMap.comp_id]
  have htp : Unreduced.OpenWord.tailMap (C := C) a a ∘ₗ Unreduced.OpenWord.unitInsertion a a =
      LinearMap.id - Unreduced.OpenWord.unitInsertion a a ∘ₗ
        Unreduced.OpenWord.tailMap a a := by
    rw [Unreduced.OpenWord.unitInsertion, Unreduced.OpenWord.tailMap_prepend,
      openWord_contractMap_unit]
  rw [hbc, hfp, htp, LinearMap.comp_sub, LinearMap.comp_id, sub_sub_cancel]

/-- Tensor-level boundary of a unit-leading cyclic tensor:
`d(g [1_a | p])` equals the closed unit-insertion of `tailBoundary g p`, and therefore
remains inside `Unreduced.degenerates C`. -/
theorem boundary_tensor_unit_cons {a b : C.Obj} (g : Arrow C b a) (p : Unreduced.Path C a b) :
    Unreduced.boundary C
        (Unreduced.tensor C (Unreduced.cyclic C g (.cons (Arrow.unit C a) p))) =
      (Unreduced.relations C).mkQ
        (Unreduced.closeMap a
          (Unreduced.OpenWord.unitInsertion a a (Unreduced.OpenWord.tailBoundary g p))) := by
  have h := LinearMap.congr_fun (rawBoundary_comp_close_unitInsertion (C := C) a)
    (Finsupp.single (⟨b, g, p⟩ : Unreduced.OpenWord (C := C) a a) (1 : k))
  simp only [LinearMap.comp_apply, Unreduced.OpenWord.unitInsertion,
    Unreduced.OpenWord.prependMap_single, Unreduced.closeMap_single,
    Unreduced.OpenWord.tailMap_single, one_smul] at h
  change (Unreduced.relations C).mkQ
    (Unreduced.rawBoundary C
      (Finsupp.single (Unreduced.OpenWord.prepend (Arrow.unit C a) ⟨b, g, p⟩).close 1)) = _
  rw [h]
  rfl

/-- Applying `Unreduced.boundary C` to any unit-leading cyclic tensor stays inside the
degenerate submodule `Unreduced.degenerates C`. -/
theorem boundary_tensor_unit_cons_mem_degenerates {a b : C.Obj} (g : Arrow C b a)
    (p : Unreduced.Path C a b) :
    Unreduced.boundary C
        (Unreduced.tensor C (Unreduced.cyclic C g (.cons (Arrow.unit C a) p))) ∈
      Unreduced.degenerates C := by
  rw [boundary_tensor_unit_cons]
  exact close_unitInsertion_mem_degenerates a _

/-- For every length-zero coefficient `g : a → a`, the degenerate length-one tensor `g [1_a]`
is a cyclic cocycle in `Unreduced.complex C`. -/
theorem unit_cons_nil_is_cocycle {a : C.Obj} (g : Arrow C a a) :
    Unreduced.boundary C
      (Unreduced.tensor C (Unreduced.cyclic C g (.cons (Arrow.unit C a) (.nil a)))) = 0 := by
  rw [unreduced_boundary_tensor_one, Arrow.comp_unit, Arrow.unit_comp, sub_self]

/-- More generally, for any `tailMap`-cocycle `x` of open words at `a`, closing
`unitInsertion a a x` produces a degenerate cyclic cocycle in `Unreduced.complex C`. -/
theorem close_unitInsertion_is_cocycle_of_tail_zero {a : C.Obj}
    {x : Unreduced.OpenWord (C := C) a a →₀ k}
    (hx : Unreduced.OpenWord.tailMap a a x = 0) :
    Unreduced.boundary C
      ((Unreduced.relations C).mkQ
        (Unreduced.closeMap a (Unreduced.OpenWord.unitInsertion a a x))) = 0 := by
  rw [Unreduced.boundary_mkQ]
  have h := LinearMap.congr_fun (rawBoundary_comp_close_unitInsertion (C := C) a) x
  simp only [LinearMap.comp_apply, hx, map_zero] at h
  rw [h, map_zero]

/-- Unified package for the positive-to-unreduced chain embedding and the unit-insertion
open-bar contraction (`UnreducedInclusion`, `UnreducedUnits`; Paper X l.3980–3984). -/
structure NormalizedSubcomplexUnitContractionPackage (C : DGCat k) where
  /-- Degree-preserving chain map `Hochschild.complex C → Unreduced.complex C`. -/
  emb : GComplex.Hom (Hochschild.complex C) (Unreduced.complex C)
  /-- Underlying linear map is `Unreduced.insert C`. -/
  emb_eq : emb.f = Unreduced.insert C
  /-- `Unreduced.insert C` is injective. -/
  emb_injective : Function.Injective emb.f
  /-- Word-level boundary compatibility `boundaryEval (forget w) = insert (boundaryEval w)`. -/
  eval_forget : ∀ w : Word C,
    Unreduced.boundaryEval (Unreduced.forget w) =
      Unreduced.insert C (Hochschild.boundaryEval w)
  /-- Chain-map commutation `Unreduced.boundary ∘ insert = insert ∘ boundary`. -/
  chain_comm : Unreduced.boundary C ∘ₗ Unreduced.insert C = Unreduced.insert C ∘ₗ boundary C
  /-- Retraction `project ∘ insert = id`. -/
  retract : Unreduced.project C ∘ₗ Unreduced.insert C = LinearMap.id
  /-- Differential compression `project ∘ Unreduced.boundary ∘ insert = boundary`. -/
  diff_compress : Unreduced.project C ∘ₗ Unreduced.boundary C ∘ₗ Unreduced.insert C = boundary C
  /-- Left unit law for `Arrow.unit C a`. -/
  unit_left : ∀ {a b : C.Obj} (f : Arrow C a b), (Arrow.unit C a).comp f = f
  /-- Right unit law for `Arrow.unit C b`. -/
  unit_right : ∀ {a b : C.Obj} (f : Arrow C a b), f.comp (Arrow.unit C b) = f
  /-- Open-bar homotopy contraction `T ∘ s + s ∘ T = id` for `s = unitInsertion`. -/
  open_contraction : ∀ a b : C.Obj,
    Unreduced.OpenWord.tailMap (C := C) a b ∘ₗ Unreduced.OpenWord.unitInsertion a b +
      Unreduced.OpenWord.unitInsertion a b ∘ₗ Unreduced.OpenWord.tailMap a b = LinearMap.id
  /-- Strict acyclicity `ker (tailMap a b) = range (tailMap a b)` of the open bar. -/
  open_acyclic : ∀ a b : C.Obj,
    LinearMap.ker (Unreduced.OpenWord.tailMap (C := C) a b) =
      LinearMap.range (Unreduced.OpenWord.tailMap (C := C) a b)
  /-- Cyclic chain-map identity for closed unit insertion. -/
  cyclic_unit_chain : ∀ a : C.Obj,
    Unreduced.rawBoundary C ∘ₗ Unreduced.closeMap a ∘ₗ Unreduced.OpenWord.unitInsertion a a =
      Unreduced.closeMap a ∘ₗ Unreduced.OpenWord.unitInsertion a a ∘ₗ
        Unreduced.OpenWord.tailMap a a
  /-- Closed unit insertions always land inside `Unreduced.degenerates C`. -/
  unit_degenerate : ∀ (a : C.Obj) (x : Unreduced.OpenWord (C := C) a a →₀ k),
    (Unreduced.relations C).mkQ
      (Unreduced.closeMap a (Unreduced.OpenWord.unitInsertion a a x)) ∈
        Unreduced.degenerates C

/-- Canonical construction of `NormalizedSubcomplexUnitContractionPackage` for any `DGCat k`. -/
def NormalizedSubcomplexUnitContractionPackage.canonical (C : DGCat k) :
    NormalizedSubcomplexUnitContractionPackage C where
  emb := Unreduced.insertHom C
  emb_eq := rfl
  emb_injective := insert_injective C
  eval_forget := Unreduced.boundaryEval_forget
  chain_comm := Unreduced.boundary_insert
  retract := Unreduced.project_insert C
  diff_compress := project_comp_boundary_comp_insert C
  unit_left := fun f => Arrow.unit_comp f
  unit_right := fun f => Arrow.comp_unit f
  open_contraction := fun a b => Unreduced.OpenWord.unitInsertion_contraction a b
  open_acyclic := openBar_ker_eq_range
  cyclic_unit_chain := rawBoundary_comp_close_unitInsertion
  unit_degenerate := close_unitInsertion_mem_degenerates

end NormalizedSubcomplexAndUnitContraction

/-! ## Section 6: Unifying Master Package & Top-Level Master Theorems -/

section MasterAssembly

variable {k : Type} [CommRing k]

/-- Top-level master package unifying all four reduced/unreduced cyclic Hochschild packages
across the thirteen pure-library leaf modules (Paper X l.3980–3984, l.4001–4007). -/
structure ReducedUnreducedHochschildMasterPackage (C : DGCat k) where
  /-- Package 1: Positive cyclic bar complex (`Words`, `Chains`, `Boundary`, `Differential`,
  `Complex`). -/
  pos : PositiveCyclicBarComplexPackage C
  /-- Package 2: Bigraded projectors & linear slot coordinates (`Grading`,
  `TensorCoordinates`). -/
  coords : BigradedProjectorCoordinatePackage C
  /-- Package 3: Unreduced cyclic bar complex & relative normalization (`Unreduced`,
  `UnreducedBoundary`, `UnreducedDifferential`, `UnreducedGrading`). -/
  unred : UnreducedCyclicBarPackage C
  /-- Package 4: Positive chain embedding & unit-insertion open-bar contraction
  (`UnreducedInclusion`, `UnreducedUnits`). -/
  incUnit : NormalizedSubcomplexUnitContractionPackage C
  /-- Cross-package coherence: `coords.bidegProj` agrees with `pos.gcomplex.proj`. -/
  proj_coherence : ∀ d : ℤ × ℤ, coords.bidegProj d = (Hochschild.complex C).proj d
  /-- Cross-package coherence: positive inclusion intertwines positive and unreduced
  bidegree projectors. -/
  emb_proj_intertwine : ∀ d : ℤ × ℤ,
    Unreduced.bidegProject d ∘ₗ incUnit.emb.f = incUnit.emb.f ∘ₗ coords.bidegProj d
  /-- Cross-package coherence: relative normalization projection intertwines unreduced and
  positive bidegree projectors. -/
  norm_proj_intertwine : ∀ d : ℤ × ℤ,
    coords.bidegProj d ∘ₗ Unreduced.project C =
      Unreduced.project C ∘ₗ Unreduced.bidegProject d
  /-- Cross-package coherence: positive inclusion intertwines parity operators. -/
  emb_parity_intertwine :
    Unreduced.parity (C := C) ∘ₗ incUnit.emb.f = incUnit.emb.f ∘ₗ coords.parityOp

/-- Canonical end-to-end assembly of `ReducedUnreducedHochschildMasterPackage` for any
`DGCat k` over any commutative ring `k`. -/
def ReducedUnreducedHochschildMasterPackage.canonical (C : DGCat k) :
    ReducedUnreducedHochschildMasterPackage C where
  pos := PositiveCyclicBarComplexPackage.canonical C
  coords := BigradedProjectorCoordinatePackage.canonical C
  unred := UnreducedCyclicBarPackage.canonical C
  incUnit := NormalizedSubcomplexUnitContractionPackage.canonical C
  proj_coherence := project_eq_complex_proj
  emb_proj_intertwine := insert_bidegProject_comm
  norm_proj_intertwine := unreduced_project_bidegProject_comm
  emb_parity_intertwine := insert_parity_comm C

/-- **Master Theorem 1 (Reduced/Unreduced Structure, Support, Splitting & Contraction)**:
For any bigraded dg category `C` over any commutative ring `k`:
1. The positive cyclic complex satisfies `CohHLE 0`, `CohGE 0`, and `H^{h, q} = 0` for `q < 0`.
2. The unreduced cyclic complex satisfies `CohHLE 0` and `H^{h, q} = 0` for `q < 0`.
3. `Unreduced.insertHom C` is an injective degree-preserving chain embedding with retraction
   `Unreduced.project C`, compressing `Unreduced.boundary C` to `Hochschild.boundary C`.
4. `Unreduced.Chains C` splits as `range (insert C) ⊕ degenerates C` compatibly with every
   bidegree projector, with `Normalized C ≃ₗ[k] Chains C`.
5. The open unreduced bar complex is strictly acyclic (`ker = range`) via
   `unitInsertion_contraction`, and closed unit insertion gives a chain map landing inside
   `degenerates C`. -/
theorem master_reduced_unreduced_structure_theorem (C : DGCat k) :
    (Hochschild.complex C).CohHLE 0 ∧
    (Hochschild.complex C).CohGE 0 ∧
    (Unreduced.complex C).CohHLE 0 ∧
    (∀ h q : ℤ, q < 0 →
      (Hochschild.complex C).Hdeg h q = ⊥ ∧ (Unreduced.complex C).Hdeg h q = ⊥) ∧
    Function.Injective (Unreduced.insert C) ∧
    (Unreduced.project C ∘ₗ Unreduced.boundary C ∘ₗ Unreduced.insert C = boundary C) ∧
    Disjoint (LinearMap.range (Unreduced.insert C)) (Unreduced.degenerates C) ∧
    (LinearMap.range (Unreduced.insert C) ⊔ Unreduced.degenerates C = ⊤) ∧
    (∀ a b : C.Obj,
      LinearMap.ker (Unreduced.OpenWord.tailMap (C := C) a b) =
        LinearMap.range (Unreduced.OpenWord.tailMap (C := C) a b)) ∧
    (∀ a : C.Obj,
      Unreduced.rawBoundary C ∘ₗ Unreduced.closeMap a ∘ₗ Unreduced.OpenWord.unitInsertion a a =
        Unreduced.closeMap a ∘ₗ Unreduced.OpenWord.unitInsertion a a ∘ₗ
          Unreduced.OpenWord.tailMap a a) := by
  let M := ReducedUnreducedHochschildMasterPackage.canonical C
  exact ⟨M.pos.coh_h_le_zero, M.pos.coh_delta_ge_zero, M.unred.coh_h_le_zero,
    fun _ _ hq => ⟨positive_Hdeg_q_neg C hq, M.unred.coh_q_neg hq⟩,
    M.incUnit.emb_injective, M.incUnit.diff_compress, M.unred.split_disjoint, M.unred.split_sup,
    M.incUnit.open_acyclic, M.incUnit.cyclic_unit_chain⟩

end MasterAssembly

section FieldMasterTheorems

variable {k : Type} [Field k] {C : DGCat k}

/-- **Master Theorem 2 (Field Coordinate Detection & Simultaneous Linear Independence)**:
Over a field `k`, for any indexed family `w : ι → Word C` of positive cyclic words in a fixed
bidegree `(h, q)` having pairwise distinct ordered slots, nonzero coefficients, and nonzero
bar letters:
1. The family is linearly independent in `Hochschild.degree C h q` (and `Hochschild.Chains C`).
2. Its embedded image under `Unreduced.insert C` is linearly independent in
   `Unreduced.degree C h q` (and `Unreduced.Chains C`).
3. Its normalized image under `Unreduced.normalizedInsert C` is linearly independent in
   `Unreduced.Normalized C`.
4. Every member projects nontrivially under both `Hochschild.project (h, q)` and
   `Unreduced.bidegProject (h, q)`. -/
theorem master_field_coordinate_and_embedding_theorem {ι : Type*} {h q : ℤ} (w : ι → Word C)
    (hdeg : ∀ i, (w i).degree = (h, q))
    (hinj : Function.Injective (fun i => (w i).slots))
    (hc : ∀ i, (w i).2.coeff.val ≠ 0)
    (hp : ∀ i, (w i).2.path.Nonzero) :
    LinearIndependent k
      (fun i => (⟨tensor C (w i), tensor_mem_degree_of_eq (hdeg i)⟩ : degree C h q)) ∧
    LinearIndependent k
      (fun i => (⟨Unreduced.tensor C (Unreduced.forget (w i)),
        unreduced_tensor_mem_degree_of_eq
          ((Unreduced.degree_forget (w i)).trans (hdeg i))⟩ :
        Unreduced.degree C h q)) ∧
    LinearIndependent k
      (fun i => Unreduced.normalizedInsert C (tensor C (w i))) ∧
    (∀ i, project (h, q) (tensor C (w i)) ≠ 0 ∧
      Unreduced.bidegProject (h, q) (Unreduced.tensor C (Unreduced.forget (w i))) ≠ 0) := by
  have hli_chains : LinearIndependent k (fun i => tensor C (w i)) :=
    linearIndependent_distinct_slots w hinj hc hp
  have hli_deg : LinearIndependent k
      (fun i => (⟨tensor C (w i), tensor_mem_degree_of_eq (hdeg i)⟩ : degree C h q)) :=
    hli_chains.of_comp (degree C h q).subtype
  have hli_unred_chains : LinearIndependent k
      (fun i => Unreduced.tensor C (Unreduced.forget (w i))) := by
    have hcomp : (fun i => Unreduced.tensor C (Unreduced.forget (w i))) =
        Unreduced.insert C ∘ (fun i => tensor C (w i)) := by
      funext i; simp [Unreduced.insert_tensor]
    rw [hcomp]
    exact hli_chains.map' (Unreduced.insert C) (LinearMap.ker_eq_bot.2 (insert_injective C))
  have hli_unred_deg : LinearIndependent k
      (fun i => (⟨Unreduced.tensor C (Unreduced.forget (w i)),
        unreduced_tensor_mem_degree_of_eq
          ((Unreduced.degree_forget (w i)).trans (hdeg i))⟩ :
        Unreduced.degree C h q)) :=
    hli_unred_chains.of_comp (Unreduced.degree C h q).subtype
  have hli_norm : LinearIndependent k
      (fun i => Unreduced.normalizedInsert C (tensor C (w i))) := by
    have hinj_norm : Function.Injective (Unreduced.normalizedInsert C) := by
      intro x y hxy
      have hp' := congrArg (Unreduced.normalizedProject C) hxy
      have hx := LinearMap.congr_fun (Unreduced.normalizedProject_insert C) x
      have hy := LinearMap.congr_fun (Unreduced.normalizedProject_insert C) y
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
      rw [← hx, ← hy, hp']
    exact hli_chains.map' (Unreduced.normalizedInsert C) (LinearMap.ker_eq_bot.2 hinj_norm)
  refine ⟨hli_deg, hli_unred_deg, hli_norm, fun i => ?_⟩
  have hne : tensor C (w i) ≠ 0 := tensor_ne_zero (w i) (hc i) (hp i)
  refine ⟨?_, ?_⟩
  · rw [← hdeg i]
    exact project_tensor_ne_zero (w i) (hc i) (hp i)
  · have hfd : (Unreduced.forget (w i)).degree = (h, q) :=
      (Unreduced.degree_forget (w i)).trans (hdeg i)
    rw [Unreduced.bidegProject_tensor, ite_eq_left hfd, ← Unreduced.insert_tensor]
    intro h0
    exact hne (insert_injective C (h0.trans (map_zero _).symm))

/-- **Master Theorem 3 (Unreduced First Internal Face Coordinate Detection)**:
Combining `UnreducedInclusion`, `SlotProjection`, and `TensorCoordinates`, for a weight-0
coefficient `g` and weight-1 arrows `f, f'` with `g.val ≠ 0`, `(f.comp f').val ≠ 0`, and
`s.Nonzero`, the unreduced boundary of the embedded cyclic tensor is nonzero and survives
projection back to positive chains and onto the `[0, 2]` leading-weight slot component
(Paper X l.3980–3984, l.4001–4007). -/
theorem master_first_internal_face_unreduced_detection {a b c e : C.Obj}
    (g : Arrow C e a) (hg : g.weight = 0)
    (f : Arrow C a b) (hf : f.weight = 1)
    (f' : Arrow C b c) (hf' : f'.weight = 1)
    (s : Path C c e) (hg0 : g.val ≠ 0) (hff'0 : (f.comp f').val ≠ 0) (hs0 : s.Nonzero) :
    projectSlots (fun slots => (slots.take 2).map Prod.snd = [0, 2])
      (Unreduced.project C
        (Unreduced.boundary C
          (Unreduced.tensor C
            (Unreduced.forget (cyclic C g (.cons f (by omega) (.cons f' (by omega) s))))))) ≠ 0 ∧
    Unreduced.boundary C
      (Unreduced.tensor C
        (Unreduced.forget (cyclic C g (.cons f (by omega) (.cons f' (by omega) s))))) ≠ 0 := by
  let w : Word C := cyclic C g (.cons f (by omega) (.cons f' (by omega) s))
  have hcomp :
      Unreduced.project C (Unreduced.boundary C (Unreduced.tensor C (Unreduced.forget w))) =
        boundary C (tensor C w) := by
    rw [← Unreduced.insert_tensor]
    exact LinearMap.congr_fun (project_comp_boundary_comp_insert C) (tensor C w)
  have hproj_ne :
      projectSlots (fun slots => (slots.take 2).map Prod.snd = [0, 2])
        (Unreduced.project C
          (Unreduced.boundary C (Unreduced.tensor C (Unreduced.forget w)))) ≠ 0 := by
    rw [hcomp]
    exact first_internal_face_ne_zero g hg f hf f' hf' s hg0 hff'0 hs0
  refine ⟨hproj_ne, ?_⟩
  intro h0
  rw [h0, map_zero, map_zero] at hproj_ne
  exact hproj_ne rfl

end FieldMasterTheorems

end ExoticS4.Hochschild.ReducedUnreducedHochschildAssembly
