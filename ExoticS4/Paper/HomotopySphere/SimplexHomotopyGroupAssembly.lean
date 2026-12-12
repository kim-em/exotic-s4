/-
Assembly of the simplex homotopy group and acyclic null-homotopy theory bridging all fourteen
module-system leaves of `ExoticS4/Lib/HomotopySphere/SimplexGeometry/Coordinates.lean` and
`ExoticS4/Lib/HomotopySphere/SimplexHomotopy/`.
-/
module

public import ExoticS4.Lib.HomotopySphere.SimplexGeometry.Coordinates
public import ExoticS4.Lib.HomotopySphere.SimplexHomotopy.FaceRelations
public import ExoticS4.Lib.HomotopySphere.SimplexHomotopy.Group
public import ExoticS4.Lib.HomotopySphere.SimplexHomotopy.Commutativity
public import ExoticS4.Lib.HomotopySphere.SimplexHomotopy.AlternatingSum
public import ExoticS4.Lib.HomotopySphere.SimplexHomotopy.Boundary
public import ExoticS4.Lib.HomotopySphere.SimplexHomotopy.Retracts
public import ExoticS4.Lib.HomotopySphere.SimplexHomotopy.RadialDeformation
public import ExoticS4.Lib.HomotopySphere.SimplexHomotopy.Horns
public import ExoticS4.Lib.HomotopySphere.SimplexHomotopy.Classes
public import ExoticS4.Lib.HomotopySphere.SimplexHomotopy.ShellRelations
public import ExoticS4.Lib.HomotopySphere.SimplexHomotopy.HomotopyExtension
public import ExoticS4.Lib.HomotopySphere.SimplexHomotopy.Skeleton
public import ExoticS4.Lib.HomotopySphere.SimplexHomotopy.AcyclicSpaces

/-!
# Simplex Homotopy Group and Acyclic Null-Homotopy Assembly

This module unifies all fourteen leaf modules in `SimplexGeometry/Coordinates` and
`SimplexHomotopy/*` into five coherent mathematical packages:

1. **Abstract Face-Relation Group & Abelian Shell-Sum Law** (`FaceRelations`, `Group`,
   `Commutativity`, `AlternatingSum`): packages `ShellGroupPackage` (`3 ≤ k`) and
   `AbelianShellGroupPackage` (`4 ≤ k`), proves the **exact bidirectional characterization**
   `shellRelation_iff_alternating_sum_zero` (`p.R f ↔ ∑ i ∈ range k, (-1)^i • f i = 0`),
   deduces subgroup closure, an explicit closed-form filler formula, and functoriality of
   `ShellRelationHom` into `AddMonoidHom`.
2. **Simplex Coordinate Geometry, Radial Expansion & Horn Retraction** (`Coordinates`, `Boundary`,
   `Retracts`, `RadialDeformation`, `Horns`): connects `simplexSet`, `barycenter`,
   `simplexSetHomeomorphUnitInterval`, closed/compact boundary unions, `CylinderHEPPackage`
   (including idempotent retraction, time-reversed HEP, products, and homeomorphism pullbacks),
   and explicit strong deformation retraction of `DomainSimplex (n + 1)` onto every horn
   `Faces.horn i`, bundled in `SimplexGeometryHornPackage`.
3. **Singular Sphere-Block Classes, Functoriality & Shell-Relation Filling Theorem** (`Classes`,
   `ShellRelations`): instantiates `AddGroup (HomotopyClass x 1)` and
   `AddCommGroup (HomotopyClass x n)` (`2 ≤ n`), upgrades `alternating_sum_classes` to the
   **full bidirectional filling criterion** `fillableClasses_iff_alternating_sum_zero` and
   `extendsToSimplex_iff_alternating_sum_zero`, constructs pointed-map functoriality and homotopy
   invariance on `HomotopyClass`, identifies degree-0 classes with path-components and degree-1
   classes with `Path.Homotopic.Quotient x x`, and bundles everything into
   `SimplexHomotopyClassPackage`.
4. **Inductive Skeleton Homotopy Extension & Acyclic Null-Homotopy Theorem** (`HomotopyExtension`,
   `Skeleton`, `AcyclicSpaces`): proves `nullHomotopicRelBoundary_iff_subsingleton`, builds the
   explicit `ℤ`-linear **Hurewicz-dual surjection**
   `homologyToHomotopyClass : Homology ℤ X (n + 1) →ₗ[ℤ] HomotopyClass x (n + 1)` from any
   `ContractionSystem`, deduces bounded-degree Hurewicz vanishing (`nullHomotopic_le_of_acyclic_le`)
   and the full equivalence between `ContractionSystem` existence and vanishing of all based
   homotopy classes, bundled in `SkeletalContractionPackage` and `AcyclicSimplexHomotopyPackage`.
5. **Master Unifying Assembly**: combines all four packages into `SimplexHomotopyMasterAssembly`,
   `bounded_hurewicz_master`, `acyclic_simplex_homotopy_master`, and
   `nullHomotopic_all_dimensions_tfae`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Paper.HomotopySphere.SimplexHomotopyGroupAssembly

open Set Function Filter Topology TopologicalSpace Metric Finset
open scoped unitInterval
open OAI OAI.AlgebraicTopology OAI.AlgebraicTopology.SimplexGeometry
open OAI.AlgebraicTopology.SingularChains OAI.AlgebraicTopology.SingularChains.Chains
open OAI.AlgebraicTopology.SimplexHomotopy

/-!
## Section 1: Abstract Face-Relation Group & Abelian Shell-Sum Law

We assemble `FaceRelations`, `Group`, `Commutativity`, and `AlternatingSum`, proving the converse
to `ShellRelation.alternating_sum_zero`, explicit filler formulas, subgroup closure of the filling
relation, and functoriality of shell-relation morphisms into group homomorphisms.
-/

section AbstractShellGroups

variable {Y Z W : Type} {k : ℕ}

/-- A morphism of `ShellRelation` structures preserves the distinguished zero element and the
filling relation `R`. -/
structure ShellRelationHom (p : ShellRelation Y k) (q : ShellRelation Z k) where
  /-- Underlying function on face labels. -/
  toFun : Y → Z
  /-- Preservation of the zero face label. -/
  map_zero' : toFun p.z = q.z
  /-- Preservation of valid filling tuples. -/
  map_rel' : ∀ f : ℕ → Y, p.R f → q.R (toFun ∘ f)

namespace ShellRelationHom

instance (p : ShellRelation Y k) (q : ShellRelation Z k) :
    CoeFun (ShellRelationHom p q) (fun _ => Y → Z) :=
  ⟨ShellRelationHom.toFun⟩

/-- Identity morphism on a `ShellRelation`. -/
def id (p : ShellRelation Y k) : ShellRelationHom p p where
  toFun := _root_.id
  map_zero' := rfl
  map_rel' _ hf := hf

/-- Composition of `ShellRelationHom` morphisms. -/
def comp {p : ShellRelation Y k} {q : ShellRelation Z k} {r : ShellRelation W k}
    (g : ShellRelationHom q r) (f : ShellRelationHom p q) : ShellRelationHom p r where
  toFun := g.toFun ∘ f.toFun
  map_zero' := by simp [f.map_zero', g.map_zero']
  map_rel' u hu := g.map_rel' (f.toFun ∘ u) (f.map_rel' u hu)

/-- Applying a `ShellRelationHom` commutes with `insertBlock`. -/
lemma comp_insertBlock {p : ShellRelation Y k} {q : ShellRelation Z k}
    (φ : ShellRelationHom p q) (v : ℕ → Y) (o m : ℕ) (r : ℕ → Y) :
    φ.toFun ∘ insertBlock v o m r = insertBlock (φ.toFun ∘ v) o m (φ.toFun ∘ r) := by
  funext i
  dsimp only [Function.comp, insertBlock]
  split_ifs <;> rfl

/-- Applying a `ShellRelationHom` commutes with `tripleValues`. -/
lemma comp_tripleValues {p : ShellRelation Y k} {q : ShellRelation Z k}
    (φ : ShellRelationHom p q) (a b c : Y) :
    φ.toFun ∘ ShellRelation.tripleValues a b c =
      ShellRelation.tripleValues (φ a) (φ b) (φ c) := by
  funext i
  dsimp only [Function.comp, ShellRelation.tripleValues]
  split_ifs <;> rfl

/-- Applying a `ShellRelationHom` maps `p.tripleBlock o a b c` to
`q.tripleBlock o (φ a) (φ b) (φ c)`. -/
lemma comp_tripleBlock {p : ShellRelation Y k} {q : ShellRelation Z k}
    (φ : ShellRelationHom p q) (o : ℕ) (a b c : Y) :
    φ.toFun ∘ p.tripleBlock o a b c = q.tripleBlock o (φ a) (φ b) (φ c) := by
  have hzero : φ.toFun ∘ p.zero = q.zero := funext fun _ => φ.map_zero'
  rw [ShellRelation.tripleBlock, comp_insertBlock, hzero, comp_tripleValues]

/-- A `ShellRelationHom` preserves `TripleRelation` at every offset `o`. -/
lemma map_tripleRelation {p : ShellRelation Y k} {q : ShellRelation Z k}
    (φ : ShellRelationHom p q) (o : ℕ) {a b c : Y} (h : p.TripleRelation o a b c) :
    q.TripleRelation o (φ a) (φ b) (φ c) := by
  unfold ShellRelation.TripleRelation at h ⊢
  rw [← comp_tripleBlock]
  exact φ.map_rel' _ h

/-- A `ShellRelationHom` preserves the group operation `ShellRelation.sum` at every legal offset. -/
lemma map_sum {p : ShellRelation Y k} {q : ShellRelation Z k}
    (φ : ShellRelationHom p q) (o : ℕ) (ho : o + 3 ≤ k) (a b : Y) :
    φ (p.sum o ho a b) = q.sum o ho (φ a) (φ b) := by
  symm
  exact (q.triple_iff_sum_eq o ho (φ a) (φ (p.sum o ho a b)) (φ b)).mp
    (φ.map_tripleRelation o (p.sum_s o ho a b))

/-- Every `ShellRelationHom` induces an `AddMonoidHom` between the offset-`o` `AddGroup`s. -/
def toAddMonoidHom {p : ShellRelation Y k} {q : ShellRelation Z k}
    (φ : ShellRelationHom p q) (o : ℕ) (ho : o + 3 ≤ k) :
    letI := p.addGroup o ho
    letI := q.addGroup o ho
    Y →+ Z :=
  letI := p.addGroup o ho
  letI := q.addGroup o ho
  { toFun := φ.toFun
    map_zero' := φ.map_zero'
    map_add' := φ.map_sum o ho }

/-- Every `ShellRelationHom` for `4 ≤ k` induces an `AddMonoidHom` between the canonical
`AddCommGroup`s. -/
def toCommAddMonoidHom {p : ShellRelation Y k} {q : ShellRelation Z k}
    (φ : ShellRelationHom p q) (hk : 4 ≤ k) :
    letI := p.addCommGroup hk
    letI := q.addCommGroup hk
    Y →+ Z :=
  letI := p.addCommGroup hk
  letI := q.addCommGroup hk
  { toFun := φ.toFun
    map_zero' := φ.map_zero'
    map_add' := φ.map_sum 0 (by omega) }

/-- `toCommAddMonoidHom` sends `id` to `AddMonoidHom.id`. -/
lemma toCommAddMonoidHom_id (p : ShellRelation Y k) (hk : 4 ≤ k) :
    letI := p.addCommGroup hk
    (ShellRelationHom.id p).toCommAddMonoidHom hk = AddMonoidHom.id Y :=
  rfl

/-- `toCommAddMonoidHom` respects composition. -/
lemma toCommAddMonoidHom_comp {p : ShellRelation Y k} {q : ShellRelation Z k}
    {r : ShellRelation W k} (g : ShellRelationHom q r) (f : ShellRelationHom p q) (hk : 4 ≤ k) :
    letI := p.addCommGroup hk
    letI := q.addCommGroup hk
    letI := r.addCommGroup hk
    (g.comp f).toCommAddMonoidHom hk =
      (g.toCommAddMonoidHom hk).comp (f.toCommAddMonoidHom hk) :=
  rfl

end ShellRelationHom

/-- Extend a finite tuple `Fin k → Y` to `ℕ → Y` by padding with `z` outside `0 .. k - 1`. -/
def padWithZero (z : Y) (g : Fin k → Y) (i : ℕ) : Y :=
  if h : i < k then g ⟨i, h⟩ else z

/-- Reading `padWithZero` on an index `< k` recovers the original tuple entry. -/
lemma padWithZero_apply_lt (z : Y) (g : Fin k → Y) {i : ℕ} (hi : i < k) :
    padWithZero z g i = g ⟨i, hi⟩ :=
  dite_eq_left hi

/-- Reading `padWithZero` on `Fin.val` recovers `g`. -/
lemma padWithZero_comp_val (z : Y) (g : Fin k → Y) :
    padWithZero z g ∘ Fin.val = g := by
  funext i
  exact dite_eq_left i.isLt

/-- Restricting a `ShellRelation` to `padWithZero` depends only on entries `< k`. -/
lemma shellRelation_padWithZero_iff (p : ShellRelation Y k) (f : ℕ → Y) :
    p.R (padWithZero p.z (fun i : Fin k => f i.val)) ↔ p.R f :=
  p.congr fun _ hi => padWithZero_apply_lt p.z (fun j : Fin k => f j.val) hi

/-- Updating `padWithZero` at index `i : Fin k` agrees with `padWithZero` of `Function.update`. -/
lemma update_padWithZero (z : Y) (g : Fin k → Y) (i : Fin k) (y : Y) :
    Function.update (padWithZero z g) i.val y = padWithZero z (Function.update g i y) := by
  funext j
  by_cases hj : j = i.val
  · subst hj
    simp [padWithZero, i.isLt]
  · rw [Function.update_of_ne hj]
    unfold padWithZero
    split_ifs with hlt
    · have hne : (⟨j, hlt⟩ : Fin k) ≠ i := fun h => hj (congrArg Fin.val h)
      rw [Function.update_of_ne hne]
    · rfl

/-- Even-shift invariance of `ShellRelation.sum` holds directly from double reversal without
invoking commutativity: shifting by two slots returns the same binary operation. -/
lemma sum_eq_add_two_offset (p : ShellRelation Y k) (o : ℕ) (h₂ : o + 2 + 3 ≤ k) (x y : Y) :
    p.sum o (by omega) x y = p.sum (o + 2) h₂ x y := by
  rw [p.sum_eq_next_reversed o (by omega) (by omega) x y,
    p.sum_eq_next_reversed (o + 1) (by omega) h₂ y x]

/-- Characterization of `TripleRelation` at any offset `o` in the abelian group `p.addCommGroup`. -/
lemma tripleRelation_iff_eq_add (p : ShellRelation Y k) (hk : 4 ≤ k) (o : ℕ) (ho : o + 3 ≤ k)
    (x y z : Y) :
    letI := p.addCommGroup hk
    p.TripleRelation o x y z ↔ y = x + z := by
  let := p.addCommGroup hk
  rw [p.triple_iff_sum_eq o ho, p.sum_eq_add hk o ho, eq_comm]

/-- Characterization of inverses via `TripleRelation` with middle entry `p.z`. -/
lemma tripleRelation_middle_zero_iff (p : ShellRelation Y k) (o : ℕ) (ho : o + 3 ≤ k) (x y : Y) :
    letI := p.addGroup o ho
    p.TripleRelation o x p.z y ↔ x = -y := by
  let := p.addGroup o ho
  rw [p.triple_iff_sum_eq o ho]
  exact eq_neg_iff_add_eq_zero.symm

/-- Clean alternating-sum characterization of `fourBlock` in the abelian shell group. -/
lemma fourBlock_iff_alternating (p : ShellRelation Y k) (hk : 4 ≤ k) (x y z w : Y) :
    letI := p.addCommGroup hk
    p.R (p.fourBlock x y z w) ↔ x - y + z - w = 0 := by
  let := p.addCommGroup hk
  rw [p.fourBlock_iff (by omega) hk]
  constructor
  · intro h
    rw [h]
    abel
  · intro h
    have h' : y = x + (-w) + z := by
      have h1 : x + z - w = y := sub_eq_zero.mp (by rw [← h]; abel)
      rw [← h1]
      abel
    exact h'

/-- Converse to `ShellRelation.alternating_sum_zero`: for `4 ≤ k`, any sequence `f : ℕ → Y` whose
alternating sum over `0 .. k - 1` vanishes satisfies `p.R f`. -/
theorem shellRelation_of_alternating_sum_zero (p : ShellRelation Y k) (hk : 4 ≤ k) (f : ℕ → Y)
    (hsum : letI := p.addCommGroup hk; ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i • f i = 0) :
    p.R f := by
  let := p.addCommGroup hk
  have h0k : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  obtain ⟨y, hy⟩ := (p.fill f 0 (by omega)).exists
  have hysum : ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i • Function.update f 0 y i = 0 :=
    p.alternating_sum_zero hk (Function.update f 0 y) hy
  have split_sum : ∀ g : ℕ → Y,
      ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i • g i =
        g 0 + ∑ i ∈ (Finset.range k).erase 0, (-1 : ℤ) ^ i • g i := by
    intro g
    rw [← Finset.add_sum_erase _ _ h0k]
    simp
  have hrest :
      ∑ i ∈ (Finset.range k).erase 0, (-1 : ℤ) ^ i • Function.update f 0 y i =
        ∑ i ∈ (Finset.range k).erase 0, (-1 : ℤ) ^ i • f i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [split_sum, Function.update_self, hrest] at hysum
  rw [split_sum] at hsum
  have hyf : y = f 0 := add_right_cancel (hysum.trans hsum.symm)
  rwa [hyf, Function.update_eq_self] at hy

/-- Exact bidirectional characterization of `ShellRelation.R` for `4 ≤ k`: a tuple satisfies `p.R`
if and only if its alternating sum over `Finset.range k` vanishes in `p.addCommGroup hk`. -/
theorem shellRelation_iff_alternating_sum_zero (p : ShellRelation Y k) (hk : 4 ≤ k) (f : ℕ → Y) :
    p.R f ↔ (letI := p.addCommGroup hk; ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i • f i = 0) :=
  ⟨p.alternating_sum_zero hk f, shellRelation_of_alternating_sum_zero p hk f⟩

/-- `Fin k`-indexed version of `shellRelation_iff_alternating_sum_zero`. -/
theorem shellRelation_fin_iff_alternating_sum_zero (p : ShellRelation Y k) (hk : 4 ≤ k)
    (g : Fin k → Y) :
    p.R (padWithZero p.z g) ↔
      (letI := p.addCommGroup hk; ∑ i : Fin k, (-1 : ℤ) ^ i.val • g i = 0) := by
  let := p.addCommGroup hk
  rw [shellRelation_iff_alternating_sum_zero p hk, ← Fin.sum_univ_eq_sum_range]
  refine iff_of_eq (congrArg (· = 0) (Finset.sum_congr rfl fun i _ => ?_))
  rw [padWithZero_apply_lt p.z g i.isLt]

/-- Closed-form formula for the unique horn filler at slot `v < k` in `p.addCommGroup hk`. -/
def uniqueFiller (p : ShellRelation Y k) (hk : 4 ≤ k) (f : ℕ → Y) (v : ℕ) : Y :=
  letI := p.addCommGroup hk
  (-1 : ℤ) ^ (v + 1) • ∑ i ∈ (Finset.range k).erase v, (-1 : ℤ) ^ i • f i

/-- `uniqueFiller` satisfies the filling relation `p.R (Function.update f v _)`. -/
lemma uniqueFiller_spec (p : ShellRelation Y k) (hk : 4 ≤ k) (f : ℕ → Y) {v : ℕ} (hv : v < k) :
    p.R (Function.update f v (uniqueFiller p hk f v)) := by
  let := p.addCommGroup hk
  rw [shellRelation_iff_alternating_sum_zero p hk]
  have hvk : v ∈ Finset.range k := Finset.mem_range.mpr hv
  rw [← Finset.add_sum_erase _ _ hvk, Function.update_self]
  have hrest :
      ∑ i ∈ (Finset.range k).erase v, (-1 : ℤ) ^ i • Function.update f v (uniqueFiller p hk f v) i =
        ∑ i ∈ (Finset.range k).erase v, (-1 : ℤ) ^ i • f i :=
    Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  unfold uniqueFiller
  rw [smul_smul, ← pow_add]
  have hsign : (-1 : ℤ) ^ (v + (v + 1)) = -1 := by
    rw [show v + (v + 1) = 2 * v + 1 by omega, pow_add, pow_mul]
    norm_num
  rw [hsign, neg_one_zsmul, neg_add_cancel]

/-- Any filler at slot `v < k` equals `uniqueFiller p hk f v`. -/
lemma eq_uniqueFiller (p : ShellRelation Y k) (hk : 4 ≤ k) (f : ℕ → Y) {v : ℕ} (hv : v < k)
    {y : Y} (hy : p.R (Function.update f v y)) :
    y = uniqueFiller p hk f v :=
  (p.fill f v hv).unique hy (uniqueFiller_spec p hk f hv)

/-- Pointwise addition preserves the filling relation `p.R` for `4 ≤ k`. -/
lemma shellRelation_add (p : ShellRelation Y k) (hk : 4 ≤ k) {f g : ℕ → Y}
    (hf : p.R f) (hg : p.R g) :
    letI := p.addCommGroup hk
    p.R (fun i => f i + g i) := by
  let := p.addCommGroup hk
  rw [shellRelation_iff_alternating_sum_zero p hk]
  simp_rw [smul_add, Finset.sum_add_distrib]
  rw [p.alternating_sum_zero hk f hf, p.alternating_sum_zero hk g hg, add_zero]

/-- Pointwise negation preserves the filling relation `p.R` for `4 ≤ k`. -/
lemma shellRelation_neg (p : ShellRelation Y k) (hk : 4 ≤ k) {f : ℕ → Y} (hf : p.R f) :
    letI := p.addCommGroup hk
    p.R (fun i => -f i) := by
  let := p.addCommGroup hk
  rw [shellRelation_iff_alternating_sum_zero p hk]
  simp_rw [smul_neg, Finset.sum_neg_distrib]
  rw [p.alternating_sum_zero hk f hf, neg_zero]

/-- Pointwise subtraction preserves the filling relation `p.R` for `4 ≤ k`. -/
lemma shellRelation_sub (p : ShellRelation Y k) (hk : 4 ≤ k) {f g : ℕ → Y}
    (hf : p.R f) (hg : p.R g) :
    letI := p.addCommGroup hk
    p.R (fun i => f i - g i) := by
  let := p.addCommGroup hk
  simpa [sub_eq_add_neg] using shellRelation_add p hk hf (shellRelation_neg p hk hg)

/-- Pointwise `ℤ`-scalar multiplication preserves the filling relation `p.R` for `4 ≤ k`. -/
lemma shellRelation_zsmul (p : ShellRelation Y k) (hk : 4 ≤ k) (m : ℤ) {f : ℕ → Y} (hf : p.R f) :
    letI := p.addCommGroup hk
    p.R (fun i => m • f i) := by
  let := p.addCommGroup hk
  rw [shellRelation_iff_alternating_sum_zero p hk]
  have h1 :
      ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i • (m • f i) =
        m • ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i • f i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  rw [h1, p.alternating_sum_zero hk f hf, smul_zero]

/-- The alternating-sum homomorphism `(Fin k → Y) →+ Y` associated to a `ShellRelation Y k` with
`4 ≤ k`. -/
def alternatingSumHom (p : ShellRelation Y k) (hk : 4 ≤ k) :
    letI := p.addCommGroup hk
    (Fin k → Y) →+ Y :=
  letI := p.addCommGroup hk
  { toFun := fun g => ∑ i : Fin k, (-1 : ℤ) ^ i.val • g i
    map_zero' := by simp
    map_add' := fun f g => by simp [smul_add, Finset.sum_add_distrib] }

/-- The set of `Fin k`-tuples satisfying `p.R` is an `AddSubgroup` of `Fin k → Y`, equal to the
kernel of `alternatingSumHom p hk`. -/
def shellRelationSubgroup (p : ShellRelation Y k) (hk : 4 ≤ k) :
    letI := p.addCommGroup hk
    AddSubgroup (Fin k → Y) :=
  letI := p.addCommGroup hk
  (alternatingSumHom p hk).ker

/-- Membership in `shellRelationSubgroup` is equivalent to `p.R (padWithZero p.z g)`. -/
lemma mem_shellRelationSubgroup_iff (p : ShellRelation Y k) (hk : 4 ≤ k) (g : Fin k → Y) :
    letI := p.addCommGroup hk
    g ∈ shellRelationSubgroup p hk ↔ p.R (padWithZero p.z g) := by
  let := p.addCommGroup hk
  exact (shellRelation_fin_iff_alternating_sum_zero p hk g).symm

/-- Bundled non-abelian shell-group package for `3 ≤ k` (`FaceRelations` + `Group`). -/
structure ShellGroupPackage (Y : Type) (k : ℕ) where
  /-- Underlying shell relation. -/
  rel : ShellRelation Y k
  /-- Lower bound ensuring at least one triple-block operation exists. -/
  hk : 3 ≤ k
  /-- Group structure on `Y` induced by the triple-block operation at offset `0`. -/
  groupInst : AddGroup Y
  /-- Agreement of the group zero with `rel.z`. -/
  zero_eq : @Zero.zero Y groupInst.toZero = rel.z
  /-- Agreement of the group addition with `rel.sum 0`. -/
  add_eq : ∀ x y : Y, @HAdd.hAdd Y Y Y _ x y = rel.sum 0 (by omega) x y
  /-- Characterization of `TripleRelation` at offset `0` in terms of group addition. -/
  triple_iff : ∀ x y z : Y, rel.TripleRelation 0 x y z ↔ @HAdd.hAdd Y Y Y _ x z = y

/-- Construct `ShellGroupPackage` from any `ShellRelation Y k` with `3 ≤ k`. -/
def ShellGroupPackage.ofShellRelation (p : ShellRelation Y k) (hk : 3 ≤ k) :
    ShellGroupPackage Y k where
  rel := p
  hk := hk
  groupInst := p.addGroup 0 (by omega)
  zero_eq := rfl
  add_eq _ _ := rfl
  triple_iff x y z := p.triple_iff_sum_eq 0 (by omega) x y z

/-- Bundled abelian shell-group and alternating-sum package for `4 ≤ k` (`FaceRelations`, `Group`,
`Commutativity`, and `AlternatingSum`). -/
structure AbelianShellGroupPackage (Y : Type) (k : ℕ) where
  /-- Underlying shell relation. -/
  rel : ShellRelation Y k
  /-- Lower bound `4 ≤ k` guaranteeing commutativity and the alternating shell law. -/
  hk : 4 ≤ k
  /-- Canonical abelian group structure on `Y`. -/
  commGroupInst : AddCommGroup Y
  /-- Agreement of `commGroupInst` with `rel.addCommGroup hk`. -/
  commGroup_eq : commGroupInst = rel.addCommGroup hk
  /-- Every legal offset-`o` sum equals the canonical addition. -/
  sum_eq_add : ∀ (o : ℕ) (ho : o + 3 ≤ k) (x y : Y),
    letI := commGroupInst
    rel.sum o ho x y = x + y
  /-- Exact bidirectional alternating-sum law on `ℕ → Y`. -/
  rel_iff_alternating : ∀ f : ℕ → Y,
    rel.R f ↔ (letI := commGroupInst; ∑ i ∈ Finset.range k, (-1 : ℤ) ^ i • f i = 0)
  /-- Exact bidirectional alternating-sum law on `Fin k → Y`. -/
  fin_rel_iff_alternating : ∀ g : Fin k → Y,
    rel.R (padWithZero rel.z g) ↔
      (letI := commGroupInst; ∑ i : Fin k, (-1 : ℤ) ^ i.val • g i = 0)
  /-- Closed-form unique filler characterization. -/
  filler_unique : ∀ (f : ℕ → Y) (v : ℕ), v < k → ∀ (y : Y),
    rel.R (Function.update f v y) ↔ y = uniqueFiller rel hk f v

/-- Canonical constructor of `AbelianShellGroupPackage` from any `ShellRelation Y k` with
`4 ≤ k`. -/
def AbelianShellGroupPackage.ofShellRelation (p : ShellRelation Y k) (hk : 4 ≤ k) :
    AbelianShellGroupPackage Y k where
  rel := p
  hk := hk
  commGroupInst := p.addCommGroup hk
  commGroup_eq := rfl
  sum_eq_add o ho x y := p.sum_eq_add hk o ho x y
  rel_iff_alternating f := shellRelation_iff_alternating_sum_zero p hk f
  fin_rel_iff_alternating g := shellRelation_fin_iff_alternating_sum_zero p hk g
  filler_unique f _ hv _ :=
    ⟨eq_uniqueFiller p hk f hv, fun hy => hy ▸ uniqueFiller_spec p hk f hv⟩

/-- Forget commutativity to view an `AbelianShellGroupPackage` as a `ShellGroupPackage`. -/
def AbelianShellGroupPackage.toShellGroupPackage (P : AbelianShellGroupPackage Y k) :
    ShellGroupPackage Y k :=
  ShellGroupPackage.ofShellRelation P.rel (Nat.le_trans (by decide : 3 ≤ 4) P.hk)

end AbstractShellGroups

/-!
## Section 2: Simplex Coordinate Geometry, Radial Expansion & Horn Retraction

We combine `Coordinates`, `Boundary`, `Retracts`, `RadialDeformation`, and `Horns` into a
geometric simplex/horn package, proving exact characterizations of the barycenter and radial gauge,
compactness and facet unions of boundaries/horns, time-reversed and product cylinder HEP, and an
explicit strong deformation retraction of `DomainSimplex (n + 1)` onto every horn `Faces.horn i`.
-/

section SimplexGeometryAndHorns

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Every coordinate of `simplexSet.barycenter` on `Fin (n + 1)` is `((n : ℝ) + 1)⁻¹`. -/
lemma barycenter_apply (n : ℕ) (i : Fin (n + 1)) :
    (simplexSet.barycenter : DomainSimplex n) i = ((n : ℝ) + 1)⁻¹ := by
  change (Fintype.card (Fin (n + 1)) : ℝ)⁻¹ = ((n : ℝ) + 1)⁻¹
  simp

/-- The barycenter of `DomainSimplex n` never lies on `Faces.boundary n`. -/
lemma barycenter_notMem_boundary (n : ℕ) :
    (simplexSet.barycenter : DomainSimplex n) ∉ Faces.boundary n := by
  rintro ⟨i, hi⟩
  rw [barycenter_apply] at hi
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  exact (inv_pos.mpr hpos).ne' hi

/-- The minimum coordinate of `simplexSet.barycenter` is `((n : ℝ) + 1)⁻¹`. -/
lemma minCoordinate_barycenter (n : ℕ) :
    RadialExpansion.Simplex.minCoordinate (simplexSet.barycenter : DomainSimplex n) =
      ((n : ℝ) + 1)⁻¹ := by
  apply le_antisymm
  · exact (RadialExpansion.Simplex.minCoordinate_le _ 0).trans_eq (barycenter_apply n 0)
  · exact Finset.le_inf' _ _ fun i _ => (barycenter_apply n i).ge

/-- The radial gauge `scaledRadius n` vanishes at `simplexSet.barycenter`. -/
lemma scaledRadius_barycenter (n : ℕ) :
    RadialExpansion.Simplex.scaledRadius n (simplexSet.barycenter : DomainSimplex n) = 0 := by
  change 1 - ((n : ℝ) + 1) * RadialExpansion.Simplex.minCoordinate _ = 0
  rw [minCoordinate_barycenter, RadialExpansion.Simplex.mul_reciprocal_card, sub_self]

/-- The radial gauge `scaledRadius n x` vanishes if and only if `x` is the barycenter. -/
theorem scaledRadius_eq_zero_iff (n : ℕ) (x : DomainSimplex n) :
    RadialExpansion.Simplex.scaledRadius n x = 0 ↔ x = simplexSet.barycenter := by
  constructor
  · intro h
    have hmul : ((n : ℝ) + 1) * RadialExpansion.Simplex.minCoordinate x = 1 :=
      (sub_eq_zero.mp h).symm
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmin : RadialExpansion.Simplex.minCoordinate x = ((n : ℝ) + 1)⁻¹ := by
      have h1 := congrArg (fun r : ℝ => ((n : ℝ) + 1)⁻¹ * r) hmul
      simpa [inv_mul_cancel_left₀ hpos.ne'] using h1
    have hle : ∀ i : Fin (n + 1), ((n : ℝ) + 1)⁻¹ ≤ x i := fun i =>
      hmin ▸ RadialExpansion.Simplex.minCoordinate_le x i
    have hsum :
        ∑ i : Fin (n + 1), (x i - ((n : ℝ) + 1)⁻¹) = 0 := by
      rw [Finset.sum_sub_distrib, simplexSet.sum_eq_one, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        RadialExpansion.Simplex.mul_reciprocal_card, sub_self]
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), x i - ((n : ℝ) + 1)⁻¹ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (hle i)).mp hsum
    apply DFunLike.ext
    intro i
    rw [barycenter_apply]
    exact sub_eq_zero.mp (hzero i (Finset.mem_univ i))
  · rintro rfl
    exact scaledRadius_barycenter n

/-- The radial gauge `scaledRadius n x` equals `1` if and only if `x ∈ Faces.boundary n`. -/
lemma scaledRadius_eq_one_iff (n : ℕ) (x : DomainSimplex n) :
    RadialExpansion.Simplex.scaledRadius n x = 1 ↔ x ∈ Faces.boundary n :=
  ((RadialExpansion.Simplex.radialExpansion n).mem_iff_gauge_eq_one x).symm

/-- Every vertex of `DomainSimplex (n + 1)` lies on `Faces.boundary (n + 1)`. -/
lemma vertex_mem_boundary (n : ℕ) (i : Fin (n + 2)) :
    (vertex i : DomainSimplex (n + 1)) ∈ Faces.boundary (n + 1) := by
  let j : Fin (n + 2) := if i = 0 then 1 else 0
  have hji : j ≠ i := by
    dsimp [j]
    split_ifs with h
    · subst h
      intro h10
      have hval := congrArg Fin.val h10
      simp at hval
    · exact Ne.symm h
  refine ⟨j, ?_⟩
  change (Pi.single i (1 : ℝ) : Fin (n + 2) → ℝ) j = 0
  exact Pi.single_eq_of_ne hji _

/-- Every `faceUnion U` in `DomainSimplex (n + 1)` is the union of ranges of facets in `U`. -/
lemma faceUnion_eq_biUnion_range_facet (n : ℕ) (U : Set (Fin (n + 2))) :
    Faces.faceUnion U = ⋃ i ∈ U, Set.range (facet i) := by
  ext x
  simp only [Set.mem_iUnion, Faces.mem_range_facet, exists_prop]
  rfl

/-- `Faces.boundary (n + 1)` is the union of ranges of all `n + 2` facets. -/
lemma boundary_eq_iUnion_range_facet (n : ℕ) :
    Faces.boundary (n + 1) = ⋃ i : Fin (n + 2), Set.range (facet i) := by
  rw [← Faces.faceUnion_univ, faceUnion_eq_biUnion_range_facet]
  simp

/-- Every horn `Faces.horn i` is a closed subset of `Faces.boundary (n + 1)`. -/
lemma horn_subset_boundary {n : ℕ} (i : Fin (n + 2)) :
    Faces.horn i ⊆ Faces.boundary (n + 1) := by
  rintro x ⟨j, _, hj⟩
  exact ⟨j, hj⟩

/-- `Faces.horn i` is closed in `DomainSimplex (n + 1)`. -/
lemma isClosed_horn {n : ℕ} (i : Fin (n + 2)) : IsClosed (Faces.horn i) :=
  Faces.isClosed_faceUnion {i}ᶜ

/-- Every `Faces.faceUnion U` is compact. -/
lemma isCompact_faceUnion {n : ℕ} (U : Set (Fin (n + 1))) : IsCompact (Faces.faceUnion U) :=
  (Faces.isClosed_faceUnion U).isCompact

/-- `Faces.boundary n` is compact. -/
lemma isCompact_boundary (n : ℕ) : IsCompact (Faces.boundary n) :=
  Faces.isClosed_boundary.isCompact

/-- `Faces.horn i` is compact. -/
lemma isCompact_horn {n : ℕ} (i : Fin (n + 2)) : IsCompact (Faces.horn i) :=
  (isClosed_horn i).isCompact

/-- The boundary of `DomainSimplex (n + 1)` decomposes into the `i`-th horn and the `i`-th facet. -/
lemma horn_union_range_facet {n : ℕ} (i : Fin (n + 2)) :
    Faces.horn i ∪ Set.range (facet i) = Faces.boundary (n + 1) := by
  ext x
  simp only [Set.mem_union, Faces.horn, Faces.faceUnion, Set.mem_compl_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, Faces.mem_range_facet, Faces.boundary]
  constructor
  · rintro (⟨j, _, hj⟩ | hi)
    · exact ⟨j, hj⟩
    · exact ⟨i, hi⟩
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · exact Or.inr (h ▸ hj)
    · exact Or.inl ⟨j, h, hj⟩

/-- The preimage of the `i`-th horn under the `i`-th facet is precisely `Faces.boundary n`. -/
lemma preimage_horn_facet {n : ℕ} (i : Fin (n + 2)) :
    (facet i) ⁻¹' Faces.horn i = Faces.boundary n := by
  ext x
  constructor
  · rintro ⟨j, hji, hj⟩
    obtain ⟨y, hy⟩ := (Faces.mem_range_facet (facet i x) j).mpr hj
    exact Faces.mem_boundary_of_face_intersection (Ne.symm hji) hy.symm
  · intro hx
    exact Faces.facet_mem_horn i x hx

/-- `simplexSetHomeomorphUnitInterval` maps `Faces.boundary 1` bijectively onto `{0, 1}`. -/
lemma simplexSetHomeomorphUnitInterval_image_boundary :
    simplexSetHomeomorphUnitInterval '' Faces.boundary 1 = RadialExpansion.endpoints := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases (SkeletalHomotopy.Base.boundary_one x).mp hx with rfl | rfl
    · exact Or.inl line_zero
    · exact Or.inr line_one
  · rintro (rfl | rfl)
    · exact ⟨vertex 0, (SkeletalHomotopy.Base.boundary_one _).mpr (Or.inl rfl), line_zero⟩
    · exact ⟨vertex 1, (SkeletalHomotopy.Base.boundary_one _).mpr (Or.inr rfl), line_one⟩

/-- `RadialExpansion.retraction` is a genuine left inverse to the subspace inclusion of
`relativeCylinder U`. -/
lemma retraction_comp_incl {U : Set X} (p : RadialExpansion U) :
    p.retraction.comp (Chains.incl (RadialExpansion.relativeCylinder U)) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  rintro ⟨x, hx⟩
  exact p.retreat_rim hx

/-- `RadialExpansion.retraction` is idempotent on `I × X`. -/
lemma retraction_idempotent {U : Set X} (p : RadialExpansion U) (x : I × X) :
    p.retraction (p.retraction x).val = p.retraction x :=
  p.retreat_rim (p.retraction x).prop

/-- Time-reversal homeomorphism `t ↦ 1 - t` on `unitInterval`. -/
def unitIntervalSymmMap : C(I, I) :=
  ⟨unitInterval.symm, Continuous.subtype_mk (continuous_const.sub continuous_subtypeVal) _⟩

/-- Time-reversed homotopy extension property: extending a map prescribed at `t = 1` along
`I × U` to the full cylinder `I × X`. -/
theorem extend_homotopy_from_one {U : Set X} (p : RadialExpansion U) (f : C(X, Y))
    (g : C(I × U, Y)) (hmatch : ∀ x : U, f x.val = g (1, x)) :
    ∃ H : C(I × X, Y), (∀ x : X, H (1, x) = f x) ∧ ∀ x : I × U, H (x.1, x.2.val) = g x := by
  let revU : C(I × U, I × U) :=
    ContinuousMap.prodMk (unitIntervalSymmMap.comp .fst) .snd
  let revX : C(I × X, I × X) :=
    ContinuousMap.prodMk (unitIntervalSymmMap.comp .fst) .snd
  obtain ⟨H₀, h0, hU⟩ :=
    p.extend_homotopy f (g.comp revU) fun x => by
      change f x.val = g (unitInterval.symm 0, x)
      rw [unitInterval.symm_zero]
      exact hmatch x
  refine ⟨H₀.comp revX, fun x => ?_, fun ⟨t, u⟩ => ?_⟩
  · change H₀ (unitInterval.symm 1, x) = f x
    rw [unitInterval.symm_one]
    exact h0 x
  · have hstep := hU (unitInterval.symm t, u)
    change H₀ (unitInterval.symm t, u.val) = g (unitInterval.symm (unitInterval.symm t), u) at hstep
    rw [unitInterval.symm_symm] at hstep
    exact hstep

/-- Bundled cylinder homotopy-extension package associated to a `RadialExpansion U`. -/
structure CylinderHEPPackage (X : Type*) [TopologicalSpace X] (U : Set X) where
  /-- Underlying radial expansion data. -/
  expansion : RadialExpansion U
  /-- Closedness of the rim `U`. -/
  isClosed_rim : IsClosed U
  /-- Cylinder retraction onto `{0} × X ∪ I × U`. -/
  retract : C(I × X, RadialExpansion.relativeCylinder U)
  /-- Retraction fixes every point of `{0} × X ∪ I × U`. -/
  retract_fix : ∀ {x : I × X} (hx : x ∈ RadialExpansion.relativeCylinder U), retract x = ⟨x, hx⟩
  /-- Homotopy extension from `{0} × X ∪ I × U`. -/
  hep_zero : ∀ {W : Type} [TopologicalSpace W] (f : C(X, W)) (g : C(I × U, W)),
    (∀ x : U, f x.val = g (0, x)) →
    ∃ H : C(I × X, W), (∀ x : X, H (0, x) = f x) ∧ ∀ x : I × U, H (x.1, x.2.val) = g x
  /-- Time-reversed homotopy extension from `{1} × X ∪ I × U`. -/
  hep_one : ∀ {W : Type} [TopologicalSpace W] (f : C(X, W)) (g : C(I × U, W)),
    (∀ x : U, f x.val = g (1, x)) →
    ∃ H : C(I × X, W), (∀ x : X, H (1, x) = f x) ∧ ∀ x : I × U, H (x.1, x.2.val) = g x
  /-- Endpoint-replacement extension preserving `t = 0` and `I × U`. -/
  hep_endpoint : ∀ {W : Type} [TopologicalSpace W] (f : C(I × X, W)) (g : C(X, W))
    (u : C(I × X, W)),
    (∀ x : X, u (0, x) = f (1, x)) →
    (∀ x : X, u (1, x) = g x) →
    (∀ t : I, ∀ x ∈ U, u (t, x) = f (1, x)) →
    ∃ H : C(I × X, W),
      (∀ x : X, H (0, x) = f (0, x)) ∧
      (∀ t : I, ∀ x ∈ U, H (t, x) = f (t, x)) ∧
      (∀ x : X, H (1, x) = g x)

/-- Canonical constructor of `CylinderHEPPackage` from a `RadialExpansion`. -/
def CylinderHEPPackage.ofRadialExpansion {U : Set X} (p : RadialExpansion U) :
    CylinderHEPPackage X U where
  expansion := p
  isClosed_rim := p.closed
  retract := p.retraction
  retract_fix hx := p.retreat_rim hx
  hep_zero f g h := p.extend_homotopy f g h
  hep_one f g h := extend_homotopy_from_one p f g h
  hep_endpoint f g u h0 h1 hU := by
    obtain ⟨H, hH0, hHU, hH1⟩ := p.extend_at_endpoint f g u h0 h1 hU
    exact ⟨H, fun x => hH0 0 rfl x, hHU, hH1⟩

/-- Product of two `CylinderHEPPackage`s using `RadialExpansion.product`. -/
def CylinderHEPPackage.prod {U : Set X} {V : Set Y}
    (P : CylinderHEPPackage X U) (Q : CylinderHEPPackage Y V) :
    CylinderHEPPackage (X × Y) (U ×ˢ (univ : Set Y) ∪ univ ×ˢ V) :=
  CylinderHEPPackage.ofRadialExpansion (P.expansion.product Q.expansion)

/-- Pullback of a `CylinderHEPPackage` along a homeomorphism `X ≃ₜ Y`. -/
def CylinderHEPPackage.pull {U : Set X} {V : Set Y} (H : X ≃ₜ Y)
    (Q : CylinderHEPPackage Y V) (hUV : U = H ⁻¹' V) :
    CylinderHEPPackage X U :=
  CylinderHEPPackage.ofRadialExpansion (RadialExpansion.pull H Q.expansion hUV)

/-- Concrete `CylinderHEPPackage` for `(DomainSimplex n, Faces.boundary n)`. -/
def simplexCylinderHEP (n : ℕ) : CylinderHEPPackage (DomainSimplex n) (Faces.boundary n) :=
  CylinderHEPPackage.ofRadialExpansion (RadialExpansion.Simplex.radialExpansion n)

/-- Concrete `CylinderHEPPackage` for `(I, {0, 1})`. -/
def intervalCylinderHEP : CylinderHEPPackage I RadialExpansion.endpoints :=
  CylinderHEPPackage.ofRadialExpansion RadialExpansion.interval

/-- Concrete product `CylinderHEPPackage` for `I × DomainSimplex n` relative to its full boundary
`({0, 1} × Δⁿ) ∪ (I × ∂Δⁿ)`. -/
def simplexCylinderProductHEP (n : ℕ) :
    CylinderHEPPackage (I × DomainSimplex n)
      (RadialExpansion.endpoints ×ˢ (univ : Set (DomainSimplex n)) ∪
        univ ×ˢ Faces.boundary n) :=
  intervalCylinderHEP.prod (simplexCylinderHEP n)

/-- Every point `retractHorn i x` lies in `Faces.horn i`. -/
lemma retractHorn_mem_horn {n : ℕ} (i : Fin (n + 2)) (x : DomainSimplex (n + 1)) :
    Faces.retractHorn i x ∈ Faces.horn i := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty fun j : Fin (n + 1) => x (i.succAbove j)
  refine ⟨i.succAbove j, Fin.succAbove_ne i j, ?_⟩
  change Faces.hornCoordinate i x (i.succAbove j) = 0
  rw [Faces.hornCoordinate, ite_eq_right (Fin.succAbove_ne i j),
    show Faces.minOtherCoordinate i x = x (i.succAbove j) from hj, sub_self]

/-- Continuity of `Faces.retractHorn i`. -/
lemma continuous_retractHorn {n : ℕ} (i : Fin (n + 2)) :
    Continuous (Faces.retractHorn i) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  change Continuous (fun x : DomainSimplex (n + 1) => Faces.hornCoordinate i x j)
  unfold Faces.hornCoordinate
  split_ifs
  · exact ((continuous_apply j).comp continuous_subtypeVal).add
      (continuous_const.mul (Faces.continuous_minOther i))
  · exact ((continuous_apply j).comp continuous_subtypeVal).sub (Faces.continuous_minOther i)

/-- `Faces.retractHorn i` fixes every point of `Faces.horn i`. -/
lemma retractHorn_of_mem_horn {n : ℕ} (i : Fin (n + 2)) {x : DomainSimplex (n + 1)}
    (hx : x ∈ Faces.horn i) : Faces.retractHorn i x = x := by
  apply DFunLike.ext
  intro j
  change Faces.hornCoordinate i x j = x j
  unfold Faces.hornCoordinate
  rw [Faces.minOther_eq_zero i x hx, mul_zero, add_zero, sub_zero, ite_self]

/-- Explicit continuous horn retraction `DomainSimplex (n + 1) → Faces.horn i`. -/
def hornRetractionMap {n : ℕ} (i : Fin (n + 2)) :
    C(DomainSimplex (n + 1), Faces.horn i) :=
  ⟨fun x => ⟨Faces.retractHorn i x, retractHorn_mem_horn i x⟩,
    (continuous_retractHorn i).subtype_mk (retractHorn_mem_horn i)⟩

/-- `hornRetractionMap i` is a left inverse to the subspace inclusion `Faces.horn i ↪ Δ^{n+1}`. -/
lemma hornRetractionMap_comp_incl {n : ℕ} (i : Fin (n + 2)) :
    (hornRetractionMap i).comp (Chains.incl (Faces.horn i)) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  rintro ⟨x, hx⟩
  exact Subtype.ext (retractHorn_of_mem_horn i hx)

/-- Linear strong deformation retraction of `DomainSimplex (n + 1)` onto `Faces.horn i`:
`(t, x) ↦ (1 - t) • x + t • retractHorn i x`. -/
def hornDeformationRetraction {n : ℕ} (i : Fin (n + 2)) :
    (ContinuousMap.id (DomainSimplex (n + 1))).HomotopyRel
      ((Chains.incl (Faces.horn i)).comp (hornRetractionMap i)) (Faces.horn i) where
  toContinuousMap :=
    ⟨fun p : I × DomainSimplex (n + 1) =>
        ⟨(1 - (p.1 : ℝ)) • p.2.val + (p.1 : ℝ) • (Faces.retractHorn i p.2).val,
          convex_simplexSet (Fin (n + 2)) p.2.prop (Faces.retractHorn i p.2).prop
            (unitInterval.one_sub_nonneg p.1) p.1.prop.1 (by ring)⟩,
      by
        apply Continuous.subtype_mk
        have h1 : Continuous (fun p : I × DomainSimplex (n + 1) => (p.1 : ℝ)) :=
          continuous_subtypeVal.comp continuous_fst
        have h2 : Continuous (fun p : I × DomainSimplex (n + 1) => p.2.val) :=
          continuous_subtypeVal.comp continuous_snd
        have h3 : Continuous (fun p : I × DomainSimplex (n + 1) =>
            (Faces.retractHorn i p.2).val) :=
          continuous_subtypeVal.comp ((continuous_retractHorn i).comp continuous_snd)
        exact ((continuous_const.sub h1).smul h2).add (h1.smul h3)⟩
  map_zero_left x := by
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    simp [hornRetractionMap, Chains.incl]
  prop' t x hx := by
    apply Subtype.ext
    change (1 - (t : ℝ)) • x.val + (t : ℝ) • (Faces.retractHorn i x).val = x.val
    rw [retractHorn_of_mem_horn i hx, ← add_smul, sub_add_cancel, one_smul]

/-- The inclusion `Faces.horn i ↪ DomainSimplex (n + 1)` is a homotopy equivalence witnessed by
`hornRetractionMap i`. -/
def hornHomotopyEquiv {n : ℕ} (i : Fin (n + 2)) :
    ContinuousMap.HomotopyEquiv (Faces.horn i) (DomainSimplex (n + 1)) where
  toFun := Chains.incl (Faces.horn i)
  invFun := hornRetractionMap i
  left_inv := hornRetractionMap_comp_incl i ▸ ContinuousMap.Homotopic.refl _
  right_inv :=
    ContinuousMap.Homotopic.symm ⟨(hornDeformationRetraction i).toHomotopy⟩

/-- Bundled geometric simplex, boundary, radial-expansion HEP, and horn-retraction package for
dimension `n`. -/
structure SimplexGeometryHornPackage (n : ℕ) where
  /-- Convexity of the coordinate simplex. -/
  convex_domain : Convex ℝ (simplexSet (Fin (n + 1)))
  /-- Diameter bound `diam ≤ 1` of the coordinate simplex. -/
  diam_le_one : Metric.diam (simplexSet (Fin (n + 1))) ≤ 1
  /-- Compactness of `DomainSimplex n`. -/
  compact_domain : CompactSpace (DomainSimplex n)
  /-- Barycenter lies strictly inside the simplex (not on its boundary). -/
  barycenter_interior : (simplexSet.barycenter : DomainSimplex n) ∉ Faces.boundary n
  /-- Exact characterization of the zero locus of the radial gauge. -/
  gauge_zero_iff : ∀ x : DomainSimplex n,
    RadialExpansion.Simplex.scaledRadius n x = 0 ↔ x = simplexSet.barycenter
  /-- Closedness and compactness of `Faces.boundary n`. -/
  closed_boundary : IsClosed (Faces.boundary n)
  /-- Cylinder HEP package for `(DomainSimplex n, Faces.boundary n)`. -/
  cylinderHEP : CylinderHEPPackage (DomainSimplex n) (Faces.boundary n)
  /-- Cylinder HEP package for `I × DomainSimplex n`. -/
  productHEP : CylinderHEPPackage (I × DomainSimplex n)
    (RadialExpansion.endpoints ×ˢ (univ : Set (DomainSimplex n)) ∪
      univ ×ˢ Faces.boundary n)
  /-- Explicit horn retraction for every horn of `DomainSimplex (n + 1)`. -/
  hornRetract : ∀ i : Fin (n + 2), C(DomainSimplex (n + 1), Faces.horn i)
  /-- Strong deformation retraction of `DomainSimplex (n + 1)` onto every horn. -/
  hornSDR : ∀ i : Fin (n + 2),
    (ContinuousMap.id (DomainSimplex (n + 1))).HomotopyRel
      ((Chains.incl (Faces.horn i)).comp (hornRetract i)) (Faces.horn i)
  /-- Existence of horn fillers for any compatible family of `n + 1` faces. -/
  hornFiller : ∀ {W : Type} [TopologicalSpace W] (i : Fin (n + 2))
    (f : Fin (n + 2) → C(DomainSimplex n, W)),
    (∀ j w, j ≠ i → w ≠ i → ∀ x y : DomainSimplex n, facet j x = facet w y → f j x = f w y) →
    ∃ g : C(DomainSimplex (n + 1), W), ∀ j ≠ i, g.comp (facet j) = f j
  /-- Uniqueness up to homotopy rel boundary of the missing face of any two horn fillers. -/
  missingFaceHomotopic : ∀ {W : Type} [TopologicalSpace W] (i : Fin (n + 2))
    (f g : C(DomainSimplex (n + 1), W)),
    (∀ j ≠ i, f.comp (facet j) = g.comp (facet j)) →
    (f.comp (facet i)).HomotopicRel (g.comp (facet i)) (Faces.boundary n)

/-- Canonical `SimplexGeometryHornPackage n` for every dimension `n : ℕ`. -/
def simplexGeometryHornPackage (n : ℕ) : SimplexGeometryHornPackage n where
  convex_domain := convex_simplexSet (Fin (n + 1))
  diam_le_one := diam_simplexSet_le
  compact_domain := inferInstance
  barycenter_interior := barycenter_notMem_boundary n
  gauge_zero_iff := scaledRadius_eq_zero_iff n
  closed_boundary := Faces.isClosed_boundary
  cylinderHEP := simplexCylinderHEP n
  productHEP := simplexCylinderProductHEP n
  hornRetract := hornRetractionMap
  hornSDR := hornDeformationRetraction
  hornFiller i f hf := Faces.exists_horn_filler i f hf
  missingFaceHomotopic i f g hfg := Faces.homotopic_missing_face i f g hfg

end SimplexGeometryAndHorns

/-!
## Section 3: Singular Sphere-Block Classes, Functoriality & Shell-Relation Filling Theorem

We bridge `Classes` and `ShellRelations` with Sections 1 and 2:
- equipping `BasedSimplex.HomotopyClass x 1` with `AddGroup` and `BasedSimplex.HomotopyClass x n`
  (`2 ≤ n`) with `AddCommGroup`,
- upgrading `alternating_sum_classes` to exact bidirectional characterizations of
  `FillableClasses` and `ExtendsToSimplex`,
- constructing functoriality (`HomotopyClass.mapHom`) and pointed homotopy invariance,
- identifying degree-0 classes with path components and degree-1 classes with
  `Path.Homotopic.Quotient x x`.
-/

section SingularSphereBlockClasses

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Group structure on `BasedSimplex.HomotopyClass x n` for every `1 ≤ n` (including the
fundamental-group degree `n = 1` where `k = n + 2 = 3`). -/
abbrev homotopyClassAddGroup (x : X) (n : ℕ) (hn : 1 ≤ n) :
    AddGroup (BasedSimplex.HomotopyClass x n) :=
  (BasedSimplex.shellRelation x n).addGroup 0 (by omega)

/-- Abelian group structure on `BasedSimplex.HomotopyClass x n` for every `2 ≤ n` (where
`k = n + 2 ≥ 4`). -/
abbrev homotopyClassAddCommGroup (x : X) (n : ℕ) (hn : 2 ≤ n) :
    AddCommGroup (BasedSimplex.HomotopyClass x n) :=
  (BasedSimplex.shellRelation x n).addCommGroup (by omega)

/-- The canonical `AbelianShellGroupPackage` realized on genuine based simplex homotopy classes
`BasedSimplex.HomotopyClass x n` for `2 ≤ n`. -/
def basedSimplexAbelianShellPackage (x : X) (n : ℕ) (hn : 2 ≤ n) :
    AbelianShellGroupPackage (BasedSimplex.HomotopyClass x n) (n + 2) :=
  AbelianShellGroupPackage.ofShellRelation (BasedSimplex.shellRelation x n) (by omega)

/-- Exact bidirectional characterization of `FillableClasses` for `2 ≤ n`: a tuple of `n + 2`
based homotopy classes is fillable if and only if its alternating sum vanishes. -/
theorem fillableClasses_iff_alternating_sum_zero (x : X) (n : ℕ) (hn : 2 ≤ n)
    (f : Fin (n + 2) → BasedSimplex.HomotopyClass x n) :
    BasedSimplex.FillableClasses x f ↔
      (letI := homotopyClassAddCommGroup x n hn
       ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • f i = 0) := by
  let := homotopyClassAddCommGroup x n hn
  have hiff :=
    shellRelation_fin_iff_alternating_sum_zero (BasedSimplex.shellRelation x n) (by omega) f
  simpa only [BasedSimplex.shellRelation, padWithZero_comp_val] using hiff

/-- Exact bidirectional characterization of `ExtendsToSimplex` for `2 ≤ n`: a family of `n + 2`
based `n`-simplices extends to an `(n + 1)`-simplex if and only if the alternating sum of their
homotopy classes vanishes. -/
theorem extendsToSimplex_iff_alternating_sum_zero (x : X) (n : ℕ) (hn : 2 ≤ n)
    (v : Fin (n + 2) → BasedSimplex x n) :
    BasedSimplex.ExtendsToSimplex v ↔
      (letI := homotopyClassAddCommGroup x n hn
       ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (v i).toClass = 0) := by
  rw [← BasedSimplex.fillable_iff_extends v (fun _ => rfl)]
  exact fillableClasses_iff_alternating_sum_zero x n hn (fun i => (v i).toClass)

/-- Exact characterization of the zero element in `homotopyClassAddCommGroup x n hn`: a class
equals `0` if and only if its representative is homotopic rel boundary to the constant simplex. -/
lemma toClass_eq_zero_iff (x : X) (n : ℕ) (hn : 2 ≤ n) (u : BasedSimplex x n) :
    (letI := homotopyClassAddCommGroup x n hn; u.toClass = 0) ↔
      u.act.HomotopicRel (BasedSimplex.constant x n).act (Faces.boundary n) :=
  BasedSimplex.class_eq_iff

/-- Geometric realization of addition of two based simplices in degree `n ≥ 2`: a based simplex `w`
represents `[u] + [v]` if and only if `(u, w, v, const, ..., const)` extends to an
`(n + 1)`-simplex. -/
theorem extends_triple_iff_toClass_eq_add (x : X) (n : ℕ) (hn : 2 ≤ n)
    (u w v : BasedSimplex x n) :
    BasedSimplex.ExtendsToSimplex
        (fun i : Fin (n + 2) =>
          if i.val = 0 then u else if i.val = 1 then w else if i.val = 2 then v
          else BasedSimplex.constant x n) ↔
      (letI := homotopyClassAddCommGroup x n hn; w.toClass = u.toClass + v.toClass) := by
  let := homotopyClassAddCommGroup x n hn
  let p := BasedSimplex.shellRelation x n
  have htrip :
      p.TripleRelation 0 u.toClass w.toClass v.toClass ↔ w.toClass = u.toClass + v.toClass :=
    tripleRelation_iff_eq_add p (by omega) 0 (by omega) u.toClass w.toClass v.toClass
  rw [← htrip]
  symm
  apply BasedSimplex.fillable_iff_extends
  intro i
  change _ = p.tripleBlock 0 u.toClass w.toClass v.toClass i.val
  unfold ShellRelation.tripleBlock insertBlock InBlock ShellRelation.tripleValues
  by_cases h0 : i.val = 0
  · simp [h0]
  · by_cases h1 : i.val = 1
    · simp [h1]
    · by_cases h2 : i.val = 2
      · simp [h2]
      · have hge : ¬ i.val < 3 := by omega
        simp [h0, h1, h2, hge, ShellRelation.zero, p, BasedSimplex.shellRelation]

/-- Geometric realization of additive inverses: `(u, const, v, const, ..., const)` extends to an
`(n + 1)`-simplex if and only if `[u] = -[v]`. -/
lemma extends_inverse_iff (x : X) (n : ℕ) (hn : 2 ≤ n) (u v : BasedSimplex x n) :
    BasedSimplex.ExtendsToSimplex
        (fun i : Fin (n + 2) =>
          if i.val = 0 then u else if i.val = 2 then v else BasedSimplex.constant x n) ↔
      (letI := homotopyClassAddCommGroup x n hn; u.toClass = -v.toClass) := by
  let := homotopyClassAddCommGroup x n hn
  have hfun :
      (fun i : Fin (n + 2) =>
        if i.val = 0 then u else if i.val = 2 then v else BasedSimplex.constant x n) =
      (fun i : Fin (n + 2) =>
        if i.val = 0 then u else if i.val = 1 then BasedSimplex.constant x n
        else if i.val = 2 then v else BasedSimplex.constant x n) := by
    funext i
    split_ifs <;> first | rfl | omega
  rw [hfun, extends_triple_iff_toClass_eq_add x n hn]
  change (0 : BasedSimplex.HomotopyClass x n) = u.toClass + v.toClass ↔ _
  rw [eq_comm, add_eq_zero_iff_eq_neg]

/-- Pushforward of a `BasedSimplex` along a pointed continuous map `φ : C(X, Y)` with `φ x = y`. -/
def basedSimplexMap {x : X} {y : Y} (φ : C(X, Y)) (hxy : φ x = y) {n : ℕ}
    (u : BasedSimplex x n) : BasedSimplex y n where
  act := φ.comp u.act
  front s hs := by
    change φ (u.act s) = y
    rw [u.front s hs, hxy]

/-- Pushforward of `BasedSimplex.constant` is `BasedSimplex.constant`. -/
lemma basedSimplexMap_constant {x : X} {y : Y} (φ : C(X, Y)) (hxy : φ x = y) (n : ℕ) :
    basedSimplexMap φ hxy (BasedSimplex.constant x n) = BasedSimplex.constant y n := by
  ext s
  exact hxy

/-- Pushforward of `BasedSimplex` respects `HomotopicRel _ _ (Faces.boundary n)`. -/
lemma basedSimplexMap_homotopicRel {x : X} {y : Y} (φ : C(X, Y)) (hxy : φ x = y) {n : ℕ}
    {u v : BasedSimplex x n} (h : u.act.HomotopicRel v.act (Faces.boundary n)) :
    (basedSimplexMap φ hxy u).act.HomotopicRel (basedSimplexMap φ hxy v).act
      (Faces.boundary n) := by
  obtain ⟨H⟩ := h
  refine ⟨{
    toContinuousMap := φ.comp H.toHomotopy.toContinuousMap
    map_zero_left := fun s => congrArg φ (H.map_zero_left s)
    map_one_left := fun s => congrArg φ (H.map_one_left s)
    prop' := fun t s hs => congrArg φ (H.prop' t s hs) }⟩

/-- Induced map on `BasedSimplex.HomotopyClass` along a pointed continuous map `φ : C(X, Y)`. -/
def homotopyClassMap {x : X} {y : Y} (φ : C(X, Y)) (hxy : φ x = y) (n : ℕ) :
    BasedSimplex.HomotopyClass x n → BasedSimplex.HomotopyClass y n :=
  Quotient.map' (basedSimplexMap φ hxy) fun _ _ h => basedSimplexMap_homotopicRel φ hxy h

/-- `homotopyClassMap` sends `u.toClass` to `(basedSimplexMap φ hxy u).toClass`. -/
lemma homotopyClassMap_toClass {x : X} {y : Y} (φ : C(X, Y)) (hxy : φ x = y) {n : ℕ}
    (u : BasedSimplex x n) :
    homotopyClassMap φ hxy n u.toClass = (basedSimplexMap φ hxy u).toClass :=
  rfl

/-- `homotopyClassMap` preserves `ExtendsToSimplex`. -/
lemma basedSimplexMap_extends {x : X} {y : Y} (φ : C(X, Y)) (hxy : φ x = y) {n : ℕ}
    {v : Fin (n + 2) → BasedSimplex x n} (hv : BasedSimplex.ExtendsToSimplex v) :
    BasedSimplex.ExtendsToSimplex (fun i => basedSimplexMap φ hxy (v i)) := by
  obtain ⟨a, ha⟩ := hv
  refine ⟨φ.comp a, fun i => ?_⟩
  rw [ContinuousMap.comp_assoc, ha i]
  rfl

/-- `homotopyClassMap` is a `ShellRelationHom` between the simplex shell relations! -/
def homotopyClassShellHom {x : X} {y : Y} (φ : C(X, Y)) (hxy : φ x = y) (n : ℕ) :
    ShellRelationHom (BasedSimplex.shellRelation x n) (BasedSimplex.shellRelation y n) where
  toFun := homotopyClassMap φ hxy n
  map_zero' := by
    change (basedSimplexMap φ hxy (BasedSimplex.constant x n)).toClass =
      (BasedSimplex.constant y n).toClass
    rw [basedSimplexMap_constant]
  map_rel' f hf := by
    obtain ⟨v, hv, hex⟩ := hf
    refine ⟨fun i => basedSimplexMap φ hxy (v i), fun i => ?_, basedSimplexMap_extends φ hxy hex⟩
    change homotopyClassMap φ hxy n (v i).toClass = homotopyClassMap φ hxy n (f i.val)
    rw [hv i]
    rfl

/-- Induced group homomorphism on `BasedSimplex.HomotopyClass` for any `1 ≤ n`. -/
def homotopyClassMapGroupHom {x : X} {y : Y} (φ : C(X, Y)) (hxy : φ x = y) (n : ℕ) (hn : 1 ≤ n) :
    letI := homotopyClassAddGroup x n hn
    letI := homotopyClassAddGroup y n hn
    BasedSimplex.HomotopyClass x n →+ BasedSimplex.HomotopyClass y n :=
  (homotopyClassShellHom φ hxy n).toAddMonoidHom 0 (by omega)

/-- Induced abelian group homomorphism on `BasedSimplex.HomotopyClass` for any `2 ≤ n`. -/
def homotopyClassMapHom {x : X} {y : Y} (φ : C(X, Y)) (hxy : φ x = y) (n : ℕ) (hn : 2 ≤ n) :
    letI := homotopyClassAddCommGroup x n hn
    letI := homotopyClassAddCommGroup y n hn
    BasedSimplex.HomotopyClass x n →+ BasedSimplex.HomotopyClass y n :=
  (homotopyClassShellHom φ hxy n).toCommAddMonoidHom (by omega)

/-- Functoriality (identity) for `homotopyClassMap`. -/
lemma homotopyClassMap_id (x : X) (n : ℕ) :
    homotopyClassMap (x := x) (y := x) (ContinuousMap.id X) rfl n = id := by
  funext c
  obtain ⟨u, rfl⟩ := Quotient.exists_rep c
  exact congrArg BasedSimplex.toClass (by ext s; rfl)

/-- Functoriality (composition) for `homotopyClassMap`. -/
lemma homotopyClassMap_comp {x : X} {y : Y} {z : Z}
    (ψ : C(Y, Z)) (hyz : ψ y = z) (φ : C(X, Y)) (hxy : φ x = y) (n : ℕ) :
    homotopyClassMap (ψ.comp φ) (by simp [hxy, hyz]) n =
      homotopyClassMap ψ hyz n ∘ homotopyClassMap φ hxy n := by
  funext c
  obtain ⟨u, rfl⟩ := Quotient.exists_rep c
  exact congrArg BasedSimplex.toClass (by ext s; rfl)

/-- Functoriality (identity) for `homotopyClassMapHom`. -/
lemma homotopyClassMapHom_id (x : X) (n : ℕ) (hn : 2 ≤ n) :
    letI := homotopyClassAddCommGroup x n hn
    homotopyClassMapHom (x := x) (y := x) (ContinuousMap.id X) rfl n hn = AddMonoidHom.id _ := by
  let := homotopyClassAddCommGroup x n hn
  ext c
  exact congrFun (homotopyClassMap_id x n) c

/-- Functoriality (composition) for `homotopyClassMapHom`. -/
lemma homotopyClassMapHom_comp {x : X} {y : Y} {z : Z}
    (ψ : C(Y, Z)) (hyz : ψ y = z) (φ : C(X, Y)) (hxy : φ x = y) (n : ℕ) (hn : 2 ≤ n) :
    letI := homotopyClassAddCommGroup x n hn
    letI := homotopyClassAddCommGroup y n hn
    letI := homotopyClassAddCommGroup z n hn
    homotopyClassMapHom (ψ.comp φ) (by simp [hxy, hyz]) n hn =
      (homotopyClassMapHom ψ hyz n hn).comp (homotopyClassMapHom φ hxy n hn) := by
  let := homotopyClassAddCommGroup x n hn
  let := homotopyClassAddCommGroup y n hn
  let := homotopyClassAddCommGroup z n hn
  ext c
  exact congrFun (homotopyClassMap_comp ψ hyz φ hxy n) c

/-- Pointed homotopy invariance: if `φ, ψ : C(X, Y)` are homotopic relative to `{x}` with
`φ x = y` and `ψ x = y`, they induce the exact same map on `BasedSimplex.HomotopyClass x n`. -/
theorem homotopyClassMap_congr_homotopicRel {x : X} {y : Y} {φ ψ : C(X, Y)}
    (hφ : φ x = y) (hψ : ψ x = y) (hH : φ.HomotopicRel ψ {x}) (n : ℕ) :
    homotopyClassMap φ hφ n = homotopyClassMap ψ hψ n := by
  obtain ⟨H⟩ := hH
  funext c
  obtain ⟨u, rfl⟩ := Quotient.exists_rep c
  refine BasedSimplex.class_eq_iff.mpr ⟨{
    toContinuousMap := H.toHomotopy.toContinuousMap.comp
      (ContinuousMap.prodMk .fst (u.act.comp .snd))
    map_zero_left := fun s => H.map_zero_left (u.act s)
    map_one_left := fun s => H.map_one_left (u.act s)
    prop' := fun t s hs => by
      change H (t, u.act s) = φ (u.act s)
      rw [u.front s hs]
      exact H.prop' t x (Set.mem_singleton x) }⟩

/-- Pointed homotopy invariance for the induced `AddMonoidHom` in degrees `2 ≤ n`. -/
theorem homotopyClassMapHom_congr_homotopicRel {x : X} {y : Y} {φ ψ : C(X, Y)}
    (hφ : φ x = y) (hψ : ψ x = y) (hH : φ.HomotopicRel ψ {x}) (n : ℕ) (hn : 2 ≤ n) :
    letI := homotopyClassAddCommGroup x n hn
    letI := homotopyClassAddCommGroup y n hn
    homotopyClassMapHom φ hφ n hn = homotopyClassMapHom ψ hψ n hn := by
  let := homotopyClassAddCommGroup x n hn
  let := homotopyClassAddCommGroup y n hn
  ext c
  exact congrFun (homotopyClassMap_congr_homotopicRel hφ hψ hH n) c

/-- A pointed homeomorphism `e : X ≃ₜ Y` induces an `AddEquiv` on `HomotopyClass` in all degrees
`2 ≤ n`. -/
def homotopyClassAddEquivOfHomeomorph {x : X} {y : Y} (e : X ≃ₜ Y) (he : e x = y)
    (n : ℕ) (hn : 2 ≤ n) :
    letI := homotopyClassAddCommGroup x n hn
    letI := homotopyClassAddCommGroup y n hn
    BasedSimplex.HomotopyClass x n ≃+ BasedSimplex.HomotopyClass y n :=
  letI := homotopyClassAddCommGroup x n hn
  letI := homotopyClassAddCommGroup y n hn
  let he' : e.symm y = x := by rw [← he, e.symm_apply_apply]
  { toFun := homotopyClassMapHom ⟨e, e.continuous⟩ he n hn
    invFun := homotopyClassMapHom ⟨e.symm, e.symm.continuous⟩ he' n hn
    left_inv := fun c => by
      obtain ⟨u, rfl⟩ := Quotient.exists_rep c
      exact congrArg BasedSimplex.toClass (by ext s; exact e.symm_apply_apply _)
    right_inv := fun c => by
      obtain ⟨u, rfl⟩ := Quotient.exists_rep c
      exact congrArg BasedSimplex.toClass (by ext s; exact e.apply_symm_apply _)
    map_add' := (homotopyClassMapHom ⟨e, e.continuous⟩ he n hn).map_add }

/-- Degree-0 evaluation bijection `BasedSimplex x 0 ≃ X` sending `u` to `u.act (vertex 0)`. -/
def basedSimplexZeroEquiv (x : X) : BasedSimplex x 0 ≃ X where
  toFun u := u.act (vertex 0)
  invFun y := ⟨ContinuousMap.const _ y, fun _ hs => (SkeletalHomotopy.boundary_zero ▸ hs).elim⟩
  left_inv u := by
    ext s
    have : Subsingleton (DomainSimplex 0) := inferInstanceAs (Subsingleton (simplexSet (Fin 1)))
    exact congrArg u.act (Subsingleton.elim (vertex 0) s)
  right_inv _ := rfl

/-- Two based `0`-simplices represent the same homotopy class if and only if their image points are
joined by a path in `X`. -/
theorem homotopyClassZero_eq_iff_joined (x : X) (u v : BasedSimplex x 0) :
    u.toClass = v.toClass ↔ Joined (u.act (vertex 0)) (v.act (vertex 0)) := by
  rw [BasedSimplex.class_eq_iff]
  have : Subsingleton (DomainSimplex 0) := inferInstanceAs (Subsingleton (simplexSet (Fin 1)))
  constructor
  · rintro ⟨H⟩
    refine ⟨{
      toContinuousMap := H.toHomotopy.toContinuousMap.comp
        (ContinuousMap.prodMk (.id _) (.const _ (vertex 0)))
      source' := H.map_zero_left (vertex 0)
      target' := H.map_one_left (vertex 0) }⟩
  · rintro ⟨γ⟩
    refine ⟨{
      toContinuousMap := γ.toContinuousMap.comp .fst
      map_zero_left := fun s => by
        rw [Subsingleton.elim s (vertex 0)]
        exact γ.source
      map_one_left := fun s => by
        rw [Subsingleton.elim s (vertex 0)]
        exact γ.target
      prop' := fun _ _ hs => (SkeletalHomotopy.boundary_zero ▸ hs).elim }⟩

/-- Degree-1 bijection `BasedSimplex x 1 ≃ Path x x` mediated by
`simplexSetHomeomorphUnitInterval`. -/
def basedSimplexOneEquivLoop (x : X) : BasedSimplex x 1 ≃ Path x x where
  toFun u :=
    { toContinuousMap := u.act.comp ⟨simplexSetHomeomorphUnitInterval.symm,
        simplexSetHomeomorphUnitInterval.symm.continuous⟩
      source' := by
        change u.act (simplexSetHomeomorphUnitInterval.symm 0) = x
        have h0 : simplexSetHomeomorphUnitInterval.symm 0 = vertex 0 :=
          simplexSetHomeomorphUnitInterval.symm_apply_eq.mpr line_zero.symm
        rw [h0]
        exact u.front _ ((SkeletalHomotopy.Base.boundary_one _).mpr (Or.inl rfl))
      target' := by
        change u.act (simplexSetHomeomorphUnitInterval.symm 1) = x
        have h1 : simplexSetHomeomorphUnitInterval.symm 1 = vertex 1 :=
          simplexSetHomeomorphUnitInterval.symm_apply_eq.mpr line_one.symm
        rw [h1]
        exact u.front _ ((SkeletalHomotopy.Base.boundary_one _).mpr (Or.inr rfl)) }
  invFun γ :=
    { act := γ.toContinuousMap.comp ⟨simplexSetHomeomorphUnitInterval,
        simplexSetHomeomorphUnitInterval.continuous⟩
      front := fun s hs => by
        rcases (SkeletalHomotopy.Base.boundary_one s).mp hs with rfl | rfl
        · change γ (simplexSetHomeomorphUnitInterval (vertex 0)) = x
          rw [line_zero]
          exact γ.source
        · change γ (simplexSetHomeomorphUnitInterval (vertex 1)) = x
          rw [line_one]
          exact γ.target }
  left_inv u := by
    ext s
    change u.act (simplexSetHomeomorphUnitInterval.symm (simplexSetHomeomorphUnitInterval s)) =
      u.act s
    rw [simplexSetHomeomorphUnitInterval.symm_apply_apply]
  right_inv γ := by
    ext t
    change γ (simplexSetHomeomorphUnitInterval (simplexSetHomeomorphUnitInterval.symm t)) = γ t
    rw [simplexSetHomeomorphUnitInterval.apply_symm_apply]

/-- Two based `1`-simplices are homotopic rel `boundary 1` if and only if their corresponding loops
at `x` are path-homotopic. -/
theorem basedSimplexOne_homotopicRel_iff (x : X) (u v : BasedSimplex x 1) :
    u.act.HomotopicRel v.act (Faces.boundary 1) ↔
      (basedSimplexOneEquivLoop x u).Homotopic (basedSimplexOneEquivLoop x v) := by
  let e := simplexSetHomeomorphUnitInterval
  let eInvMap : C(I, DomainSimplex 1) := ⟨e.symm, e.symm.continuous⟩
  let eMap : C(DomainSimplex 1, I) := ⟨e, e.continuous⟩
  constructor
  · rintro ⟨H⟩
    refine ⟨{
      toContinuousMap := H.toHomotopy.toContinuousMap.comp
        (ContinuousMap.prodMk .fst (eInvMap.comp .snd))
      map_zero_left := fun t => H.map_zero_left (e.symm t)
      map_one_left := fun t => H.map_one_left (e.symm t)
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · have h0 : e.symm 0 = vertex 0 := e.symm_apply_eq.mpr line_zero.symm
          change H (s, e.symm 0) = u.act (e.symm 0)
          rw [h0]
          exact H.prop' s (vertex 0) ((SkeletalHomotopy.Base.boundary_one _).mpr (Or.inl rfl))
        · have h1 : e.symm 1 = vertex 1 := e.symm_apply_eq.mpr line_one.symm
          change H (s, e.symm 1) = u.act (e.symm 1)
          rw [h1]
          exact H.prop' s (vertex 1) ((SkeletalHomotopy.Base.boundary_one _).mpr (Or.inr rfl)) }⟩
  · rintro ⟨H⟩
    refine ⟨{
      toContinuousMap := H.toHomotopy.toContinuousMap.comp
        (ContinuousMap.prodMk .fst (eMap.comp .snd))
      map_zero_left := fun s =>
        (H.map_zero_left (e s)).trans (by
          change u.act (e.symm (e s)) = u.act s
          rw [e.symm_apply_apply])
      map_one_left := fun s =>
        (H.map_one_left (e s)).trans (by
          change v.act (e.symm (e s)) = v.act s
          rw [e.symm_apply_apply])
      prop' := fun t s hs => by
        change H (t, e s) = u.act s
        rw [u.front s hs]
        rcases (SkeletalHomotopy.Base.boundary_one s).mp hs with rfl | rfl
        · rw [line_zero]
          exact H.source t
        · rw [line_one]
          exact H.target t }⟩

/-- Canonical bijection `BasedSimplex.HomotopyClass x 1 ≃ Path.Homotopic.Quotient x x` identifying
degree-1 simplex homotopy classes with loop homotopy classes at `x`. -/
def homotopyClassOneEquivLoopQuotient (x : X) :
    BasedSimplex.HomotopyClass x 1 ≃ Path.Homotopic.Quotient x x where
  toFun := Quotient.map' (basedSimplexOneEquivLoop x) fun u v h =>
    (basedSimplexOne_homotopicRel_iff x u v).mp h
  invFun := Quotient.map' (basedSimplexOneEquivLoop x).symm fun γ δ (h : γ.Homotopic δ) => by
    have h1 : (basedSimplexOneEquivLoop x ((basedSimplexOneEquivLoop x).symm γ)).Homotopic
        (basedSimplexOneEquivLoop x ((basedSimplexOneEquivLoop x).symm δ)) := by
      simpa only [Equiv.apply_symm_apply] using h
    exact (basedSimplexOne_homotopicRel_iff x _ _).mpr h1
  left_inv c := by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c
    exact congrArg BasedSimplex.toClass ((basedSimplexOneEquivLoop x).symm_apply_apply u)
  right_inv q := by
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep q
    exact congrArg Path.Homotopic.Quotient.mk ((basedSimplexOneEquivLoop x).apply_symm_apply γ)

/-- Bundled singular sphere-block homotopy-class package for `X`, basepoint `x`, and `2 ≤ n`. -/
structure SimplexHomotopyClassPackage (X : Type) [TopologicalSpace X] (x : X) (n : ℕ) where
  /-- Degree lower bound ensuring commutativity and the alternating shell law. -/
  hn : 2 ≤ n
  /-- Abelian shell-group package on `BasedSimplex.HomotopyClass x n`. -/
  shellPackage : AbelianShellGroupPackage (BasedSimplex.HomotopyClass x n) (n + 2)
  /-- Exact bidirectional fillability criterion for `n + 2` classes. -/
  fillable_iff : ∀ f : Fin (n + 2) → BasedSimplex.HomotopyClass x n,
    BasedSimplex.FillableClasses x f ↔
      (letI := shellPackage.commGroupInst
       ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • f i = 0)
  /-- Exact bidirectional extension criterion for `n + 2` based simplices. -/
  extends_iff : ∀ v : Fin (n + 2) → BasedSimplex x n,
    BasedSimplex.ExtendsToSimplex v ↔
      (letI := shellPackage.commGroupInst
       ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (v i).toClass = 0)
  /-- Degeneracy folding extension for any adjacent equal pair of faces. -/
  degenerate_pair_extends : ∀ (i : Fin (n + 1)) (f : BasedSimplex x n),
    BasedSimplex.ExtendsToSimplex
      (fun j : Fin (n + 2) =>
        if j = i.castSucc ∨ j = i.succ then f else BasedSimplex.constant x n)
  /-- Geometric realization of group addition via triple-block extension. -/
  triple_add_iff : ∀ u w v : BasedSimplex x n,
    BasedSimplex.ExtendsToSimplex
        (fun i : Fin (n + 2) =>
          if i.val = 0 then u else if i.val = 1 then w else if i.val = 2 then v
          else BasedSimplex.constant x n) ↔
      (letI := shellPackage.commGroupInst; w.toClass = u.toClass + v.toClass)
  /-- Geometric realization of group inverses via triple-block extension. -/
  inverse_iff : ∀ u v : BasedSimplex x n,
    BasedSimplex.ExtendsToSimplex
        (fun i : Fin (n + 2) =>
          if i.val = 0 then u else if i.val = 2 then v else BasedSimplex.constant x n) ↔
      (letI := shellPackage.commGroupInst; u.toClass = -v.toClass)

/-- Canonical `SimplexHomotopyClassPackage` for any space `X`, basepoint `x`, and `2 ≤ n`. -/
def simplexHomotopyClassPackage (x : X) (n : ℕ) (hn : 2 ≤ n) :
    SimplexHomotopyClassPackage X x n where
  hn := hn
  shellPackage := basedSimplexAbelianShellPackage x n hn
  fillable_iff := fillableClasses_iff_alternating_sum_zero x n hn
  extends_iff := extendsToSimplex_iff_alternating_sum_zero x n hn
  degenerate_pair_extends i f := BasedSimplex.Degeneracy.extends_adjacent_pair i f
  triple_add_iff u w v := extends_triple_iff_toClass_eq_add x n hn u w v
  inverse_iff u v := extends_inverse_iff x n hn u v

end SingularSphereBlockClasses

/-!
## Section 4: Inductive Skeleton Homotopy Extension & Acyclic Null-Homotopy Theorem

We assemble `HomotopyExtension`, `Skeleton`, and `AcyclicSpaces`, proving:
- exact equivalence between `NullHomotopicRelBoundary x n`, `Subsingleton (HomotopyClass x n)`,
  and existence of `ContractionSystem`s through degree `n`,
- degree-0 characterization via `PathConnectedSpace` and degree-1 characterization via
  `SimplyConnectedSpace`,
- the explicit `ℤ`-linear **Hurewicz-dual surjection**
  `homologyToHomotopyClass : Homology ℤ X (n + 1) →ₗ[ℤ] HomotopyClass x (n + 1)`
  associated to any `ContractionSystem`,
- bounded-degree Hurewicz vanishing (`nullHomotopic_le_of_acyclic_le`) and the complete
  `AcyclicSimplexHomotopyPackage`.
-/

section SkeletalExtensionAndAcyclicSpaces

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- `NullHomotopicRelBoundary x n` holds if and only if every `BasedSimplex x n` has the same
homotopy class as `BasedSimplex.constant x n`. -/
lemma nullHomotopicRelBoundary_iff_toClass_eq_const (x : X) (n : ℕ) :
    SkeletalHomotopy.NullHomotopicRelBoundary x n ↔
      ∀ f : BasedSimplex x n, f.toClass = (BasedSimplex.constant x n).toClass := by
  constructor
  · intro h f
    exact BasedSimplex.class_eq_iff.mpr (h f)
  · intro h f
    exact BasedSimplex.class_eq_iff.mp (h f)

/-- `NullHomotopicRelBoundary x n` is equivalent to
`Subsingleton (BasedSimplex.HomotopyClass x n)`. -/
theorem nullHomotopicRelBoundary_iff_subsingleton (x : X) (n : ℕ) :
    SkeletalHomotopy.NullHomotopicRelBoundary x n ↔
      Subsingleton (BasedSimplex.HomotopyClass x n) := by
  rw [nullHomotopicRelBoundary_iff_toClass_eq_const]
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    obtain ⟨u, rfl⟩ := Quotient.exists_rep a
    obtain ⟨v, rfl⟩ := Quotient.exists_rep b
    exact (h u).trans (h v).symm
  · intro h f
    exact @Subsingleton.elim _ h f.toClass (BasedSimplex.constant x n).toClass

/-- Degree-0 null-homotopy rel boundary is equivalent to `PathConnectedSpace X`. -/
theorem nullHomotopic_zero_iff_pathConnected (x : X) :
    SkeletalHomotopy.NullHomotopicRelBoundary x 0 ↔ PathConnectedSpace X := by
  rw [nullHomotopicRelBoundary_iff_toClass_eq_const]
  constructor
  · intro h
    refine ⟨⟨x⟩, fun a b => ?_⟩
    have ha : Joined a x := by
      let ua : BasedSimplex x 0 := (basedSimplexZeroEquiv x).symm a
      exact (homotopyClassZero_eq_iff_joined x ua (BasedSimplex.constant x 0)).mp (h ua)
    have hb : Joined b x := by
      let ub : BasedSimplex x 0 := (basedSimplexZeroEquiv x).symm b
      exact (homotopyClassZero_eq_iff_joined x ub (BasedSimplex.constant x 0)).mp (h ub)
    exact ha.trans hb.symm
  · intro _ f
    exact (homotopyClassZero_eq_iff_joined x f (BasedSimplex.constant x 0)).mpr
      (PathConnectedSpace.joined _ _)

/-- Degree-1 null-homotopy rel boundary is equivalent to
`Subsingleton (Path.Homotopic.Quotient x x)`. -/
theorem nullHomotopic_one_iff_subsingleton_loops (x : X) :
    SkeletalHomotopy.NullHomotopicRelBoundary x 1 ↔
      Subsingleton (Path.Homotopic.Quotient x x) := by
  rw [nullHomotopicRelBoundary_iff_subsingleton]
  exact (homotopyClassOneEquivLoopQuotient x).subsingleton_congr

/-- Combined degrees `0` and `1` null-homotopy rel boundary is equivalent to
`SimplyConnectedSpace X`! -/
theorem nullHomotopic_zero_one_iff_simplyConnected (x : X) :
    (SkeletalHomotopy.NullHomotopicRelBoundary x 0 ∧
      SkeletalHomotopy.NullHomotopicRelBoundary x 1) ↔
      SimplyConnectedSpace X := by
  constructor
  · rintro ⟨h0, h1⟩
    have : PathConnectedSpace X := (nullHomotopic_zero_iff_pathConnected x).mp h0
    have hloops : Subsingleton (Path.Homotopic.Quotient x x) :=
      (nullHomotopic_one_iff_subsingleton_loops x).mp h1
    refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun y γ => ?_⟩
    obtain ⟨p⟩ := PathConnectedSpace.joined x y
    rw [← Path.Homotopic.Quotient.eq]
    have hconj :
        (Path.Homotopic.Quotient.mk p).trans
          ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk p).symm) =
          Path.Homotopic.Quotient.refl x :=
      @Subsingleton.elim _ hloops _ _
    calc Path.Homotopic.Quotient.mk γ
      _ = (Path.Homotopic.Quotient.mk p).symm.trans
            (((Path.Homotopic.Quotient.mk p).trans
              ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk p).symm)).trans
              (Path.Homotopic.Quotient.mk p)) := by
          simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl]
          rw [← Path.Homotopic.Quotient.trans_assoc]
          simp
      _ = (Path.Homotopic.Quotient.mk p).symm.trans
            ((Path.Homotopic.Quotient.refl x).trans (Path.Homotopic.Quotient.mk p)) := by
          rw [hconj]
      _ = Path.Homotopic.Quotient.mk (Path.refl y) := by simp
  · intro _
    exact ⟨SkeletalHomotopy.Base.nullHomotopic_zero, SkeletalHomotopy.Base.nullHomotopic_one⟩

/-- Pointed retract invariance of `NullHomotopicRelBoundary`: if `r ∘ i = id` as pointed maps, then
null-homotopy in `Y` descends to `X`. -/
theorem nullHomotopicRelBoundary_of_pointed_retract {x : X} {y : Y}
    (i : C(X, Y)) (hi : i x = y) (r : C(Y, X)) (hr : r y = x)
    (hri : r.comp i = ContinuousMap.id X) (n : ℕ)
    (hY : SkeletalHomotopy.NullHomotopicRelBoundary y n) :
    SkeletalHomotopy.NullHomotopicRelBoundary x n := by
  rw [nullHomotopicRelBoundary_iff_subsingleton] at hY ⊢
  refine ⟨fun a b => ?_⟩
  have hcomp : ∀ c : BasedSimplex.HomotopyClass x n,
      homotopyClassMap r hr n (homotopyClassMap i hi n c) = c := by
    intro c
    obtain ⟨u, rfl⟩ := Quotient.exists_rep c
    refine congrArg BasedSimplex.toClass ?_
    ext s
    exact DFunLike.congr_fun hri (u.act s)
  rw [← hcomp a, ← hcomp b]
  exact congrArg (homotopyClassMap r hr n) (@Subsingleton.elim _ hY _ _)

/-- Every `ContractionSystem x p m` directly proves `NullHomotopicRelBoundary x k` for every
`k ≤ m` with `p k`! -/
theorem contractionSystem_nullHomotopic {x : X} {p : ℕ → Prop} {m : ℕ}
    (t : SkeletalHomotopy.ContractionSystem x p m) {k : ℕ} (hk : k ≤ m) (hpk : p k) :
    SkeletalHomotopy.NullHomotopicRelBoundary x k := by
  intro f
  refine ⟨{
    toContinuousMap := t.homotopy k f.act
    map_zero_left := t.at_zero k hk f.act
    map_one_left := t.at_one k hk hpk f.act
    prop' := fun s y hy => ?_ }⟩
  cases k with
  | zero =>
    exact (SkeletalHomotopy.boundary_zero ▸ hy).elim
  | succ k =>
    obtain ⟨i, hi⟩ := hy
    obtain ⟨z, rfl⟩ := (Faces.mem_range_facet y i).mpr hi
    have hface : f.act.comp (facet i) = ContinuousMap.const _ x :=
      ContinuousMap.ext fun w => f.front (facet i w) (Faces.facet_mem_boundary i w)
    change t.homotopy (k + 1) f.act (s, facet i z) = f.act (facet i z)
    rw [t.face_compat k hk f.act s z i, hface, t.const k (by omega),
      f.front (facet i z) (Faces.facet_mem_boundary i z)]

/-- Exact equivalence between existence of a total `ContractionSystem x (fun _ => True) m` and
vanishing of `NullHomotopicRelBoundary x k` for all `k ≤ m`. -/
theorem exists_contractionSystem_iff_nullHomotopic_le (x : X) (m : ℕ) :
    Nonempty (SkeletalHomotopy.ContractionSystem x (fun _ => True) m) ↔
      ∀ k ≤ m, SkeletalHomotopy.NullHomotopicRelBoundary x k := by
  constructor
  · rintro ⟨t⟩ k hk
    exact contractionSystem_nullHomotopic t hk trivial
  · intro h
    exact SkeletalHomotopy.ContractionSystem.exists_through_dimension
      (fun i hi _ => h i hi) (fun _ _ _ => trivial)

/-- The `ℤ`-linear evaluation map on singular `(n + 1)`-chains induced by a `ContractionSystem`
`t`, sending each generator `s` to the homotopy class of its based endpoint
`basedEndpoint t h v s`. -/
def hurewiczDualChainMap {x : X} {p : ℕ → Prop} {m n : ℕ}
    (t : SkeletalHomotopy.ContractionSystem x p m) (h : n + 1 ≤ m) (hn : 1 ≤ n) (v : p n) :
    letI := homotopyClassAddCommGroup x (n + 1) (by omega)
    Chains ℤ X (n + 1) →ₗ[ℤ] BasedSimplex.HomotopyClass x (n + 1) :=
  letI := homotopyClassAddCommGroup x (n + 1) (by omega)
  linearExtend fun s => (t.basedEndpoint h v s).toClass

/-- Action of `hurewiczDualChainMap` on a single singular simplex generator. -/
lemma hurewiczDualChainMap_generator {x : X} {p : ℕ → Prop} {m n : ℕ}
    (t : SkeletalHomotopy.ContractionSystem x p m) (h : n + 1 ≤ m) (hn : 1 ≤ n) (v : p n)
    (s : SingularSimplex X (n + 1)) :
    hurewiczDualChainMap t h hn v (generator (R := ℤ) s) = (t.basedEndpoint h v s).toClass := by
  let := homotopyClassAddCommGroup x (n + 1) (by omega)
  exact linearExtend_generator (fun τ => (t.basedEndpoint h v τ).toClass) s

/-- When `n + 2 ≤ m`, `hurewiczDualChainMap` vanishes identically on singular `(n + 1)`-
boundaries. -/
theorem hurewiczDualChainMap_comp_boundary {x : X} {p : ℕ → Prop} {m n : ℕ}
    (t : SkeletalHomotopy.ContractionSystem x p m) (h : n + 2 ≤ m) (hn : 1 ≤ n) (v : p n) :
    letI := homotopyClassAddCommGroup x (n + 1) (by omega)
    (hurewiczDualChainMap t (by omega) hn v).comp (Chains.boundary ℤ (n + 1)) = 0 := by
  let := homotopyClassAddCommGroup x (n + 1) (by omega)
  apply Chains.ext
  intro s
  let F : Fin (n + 3) → BasedSimplex x (n + 1) :=
    fun i => t.basedEndpoint (by omega) v (s.comp (facet i))
  have hfill : BasedSimplex.ExtendsToSimplex F :=
    ⟨t.endpoint s, fun i => ContinuousMap.ext fun y => t.face_compat (n + 1) h s 1 y i⟩
  have halt := BasedSimplex.alternating_sum_classes x (n + 1) (by omega) F hfill
  rw [LinearMap.comp_apply, boundary_generator, map_sum]
  simp_rw [map_smul, hurewiczDualChainMap_generator]
  exact halt

/-- For any based `(n + 1)`-simplex `f`, the difference `generator f.act - generator const` is a
singular `(n + 1)`-cycle. -/
lemma basedSimplex_diff_mem_cycles {x : X} {n : ℕ} (f : BasedSimplex x (n + 1)) :
    generator (R := ℤ) f.act - generator (R := ℤ) (BasedSimplex.constant x (n + 1)).act ∈
      (singularComplex ℤ X).Z (n + 1) := by
  change Chains.boundary ℤ n
      (generator (R := ℤ) f.act - generator (R := ℤ) (BasedSimplex.constant x (n + 1)).act) = 0
  rw [map_sub, sub_eq_zero, boundary_generator, boundary_generator]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hface : f.act.comp (facet i) = (BasedSimplex.constant x (n + 1)).act.comp (facet i) :=
    ContinuousMap.ext fun s => f.front (facet i s) (Faces.facet_mem_boundary i s)
  rw [hface]

/-- Explicit `ℤ`-linear **Hurewicz-dual homomorphism** from singular homology to based simplex
homotopy classes, `Homology ℤ X (n + 1) →ₗ[ℤ] BasedSimplex.HomotopyClass x (n + 1)`, induced by
any `ContractionSystem x p m` with `n + 2 ≤ m`, `1 ≤ n`, and `p n`. -/
def homologyToHomotopyClass {x : X} {p : ℕ → Prop} {m n : ℕ}
    (t : SkeletalHomotopy.ContractionSystem x p m) (h : n + 2 ≤ m) (hn : 1 ≤ n) (v : p n) :
    letI := homotopyClassAddCommGroup x (n + 1) (by omega)
    Homology ℤ X (n + 1) →ₗ[ℤ] BasedSimplex.HomotopyClass x (n + 1) :=
  letI := homotopyClassAddCommGroup x (n + 1) (by omega)
  let Z : (singularComplex ℤ X).M (n + 1) →ₗ[ℤ] BasedSimplex.HomotopyClass x (n + 1) :=
    hurewiczDualChainMap t (by omega) hn v
  let Zcyc : (singularComplex ℤ X).Z (n + 1) →ₗ[ℤ] BasedSimplex.HomotopyClass x (n + 1) :=
    Z.comp ((singularComplex ℤ X).Z (n + 1)).subtype
  ((singularComplex ℤ X).boundariesInCycles (n + 1)).liftQ Zcyc (by
    rintro ⟨c, hc⟩ ⟨w, hw⟩
    have hcw : Chains.boundary ℤ (n + 1) w = c := hw
    change hurewiczDualChainMap t (by omega) hn v c = 0
    rw [← hcw]
    exact LinearMap.congr_fun (hurewiczDualChainMap_comp_boundary t h hn v) w)

/-- Evaluating `homologyToHomotopyClass` on the fundamental homology class of a based `(n + 1)`-
simplex `f` recovers `f.toClass` identically! -/
theorem homologyToHomotopyClass_basedSimplex {x : X} {p : ℕ → Prop} {m n : ℕ}
    (t : SkeletalHomotopy.ContractionSystem x p m) (h : n + 2 ≤ m) (hn : 1 ≤ n) (v : p n)
    (f : BasedSimplex x (n + 1)) :
    homologyToHomotopyClass t h hn v
        ((singularComplex ℤ X).cl
          (generator (R := ℤ) f.act - generator (R := ℤ) (BasedSimplex.constant x (n + 1)).act)
          (basedSimplex_diff_mem_cycles f)) = f.toClass := by
  let := homotopyClassAddCommGroup x (n + 1) (by omega)
  let V : BasedSimplex x (n + 1) := BasedSimplex.constant x (n + 1)
  change hurewiczDualChainMap t (by omega) hn v (generator f.act - generator V.act) = f.toClass
  rw [map_sub, hurewiczDualChainMap_generator, hurewiczDualChainMap_generator,
    ← t.class_eq_endpoint (by omega) v f, ← t.class_eq_endpoint (by omega) v V]
  change f.toClass - (0 : BasedSimplex.HomotopyClass x (n + 1)) = f.toClass
  exact sub_zero f.toClass

/-- **Hurewicz-Dual Surjection Theorem**: for any `ContractionSystem` reaching `n + 2` with `p n`
and `1 ≤ n`, the induced `ℤ`-linear map `Homology ℤ X (n + 1) →ₗ[ℤ] HomotopyClass x (n + 1)` is
surjective. -/
theorem homologyToHomotopyClass_surjective {x : X} {p : ℕ → Prop} {m n : ℕ}
    (t : SkeletalHomotopy.ContractionSystem x p m) (h : n + 2 ≤ m) (hn : 1 ≤ n) (v : p n) :
    Function.Surjective (homologyToHomotopyClass t h hn v) := by
  intro c
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  exact ⟨(singularComplex ℤ X).cl _ (basedSimplex_diff_mem_cycles f),
    homologyToHomotopyClass_basedSimplex t h hn v f⟩

/-- **Bounded-Degree Hurewicz Vanishing Theorem**: in a simply connected space `X`, if
`Homology ℤ X (i + 1)` vanishes for all `i + 1 ≤ N`, then `NullHomotopicRelBoundary x k` holds for
all `k ≤ N`! -/
theorem nullHomotopic_le_of_acyclic_le [SimplyConnectedSpace X] (x : X) (N : ℕ)
    (hH : ∀ i : ℕ, i + 1 ≤ N → Subsingleton (Homology ℤ X (i + 1))) :
    ∀ k ≤ N, SkeletalHomotopy.NullHomotopicRelBoundary x k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact SkeletalHomotopy.Base.nullHomotopic_zero
    | succ k =>
      cases k with
      | zero => exact SkeletalHomotopy.Base.nullHomotopic_one
      | succ k =>
        have hcs :
            Nonempty (SkeletalHomotopy.ContractionSystem x (fun i => i ≤ k + 1) (k + 3)) :=
          SkeletalHomotopy.ContractionSystem.exists_through_dimension
            (fun i _ hi => ih i (by omega) (by omega))
            (fun _ _ hi => Nat.le_trans (Nat.le_succ _) hi)
        exact SkeletalHomotopy.ContractionSystem.nullHomotopic_succ hcs.some le_rfl (by omega)
          le_rfl (hH (k + 1) hk)

/-- Existence of a surjective Hurewicz-dual `ℤ`-linear homomorphism at the first potentially
non-vanishing degree `N + 1` (`1 ≤ N`) of a simply connected space whose integral homology vanishes
in degrees `1 .. N`. -/
theorem exists_hurewicz_dual_surjection_at_cutoff [SimplyConnectedSpace X] (x : X) (N : ℕ)
    (hN : 1 ≤ N) (hH : ∀ i : ℕ, i + 1 ≤ N → Subsingleton (Homology ℤ X (i + 1))) :
    letI := homotopyClassAddCommGroup x (N + 1) (by omega)
    ∃ Φ : Homology ℤ X (N + 1) →ₗ[ℤ] BasedSimplex.HomotopyClass x (N + 1),
      Function.Surjective Φ ∧
      ∀ f : BasedSimplex x (N + 1),
        Φ ((singularComplex ℤ X).cl
          (generator (R := ℤ) f.act - generator (R := ℤ) (BasedSimplex.constant x (N + 1)).act)
          (basedSimplex_diff_mem_cycles f)) = f.toClass := by
  let := homotopyClassAddCommGroup x (N + 1) (by omega)
  have hnull := nullHomotopic_le_of_acyclic_le x N hH
  have hcs : Nonempty (SkeletalHomotopy.ContractionSystem x (fun i => i ≤ N) (N + 2)) :=
    SkeletalHomotopy.ContractionSystem.exists_through_dimension
      (fun i _ hi => hnull i hi)
      (fun _ _ hi => Nat.le_trans (Nat.le_succ _) hi)
  refine ⟨homologyToHomotopyClass hcs.some le_rfl hN le_rfl,
    homologyToHomotopyClass_surjective hcs.some le_rfl hN le_rfl,
    homologyToHomotopyClass_basedSimplex hcs.some le_rfl hN le_rfl⟩

/-- Bundled skeletal contraction package for a `ContractionSystem x p m`. -/
structure SkeletalContractionPackage (X : Type) [TopologicalSpace X] (x : X)
    (p : ℕ → Prop) (m : ℕ) where
  /-- Underlying compatible contraction system through dimension `m`. -/
  system : SkeletalHomotopy.ContractionSystem x p m
  /-- Every degree `k ≤ m` satisfying `p k` is null-homotopic rel boundary. -/
  nullHomotopic_of_pred : ∀ {k : ℕ}, k ≤ m → p k → SkeletalHomotopy.NullHomotopicRelBoundary x k
  /-- Compatibility of glued boundary homotopies with face homotopies. -/
  boundaryHomotopy_face : ∀ (f : SingularSimplex X (m + 1)) (s : DomainSimplex m) (t : I)
    (i : Fin (m + 2)),
    SkeletalHomotopy.ContractionSystem.boundaryHomotopy system f
      (t, ⟨facet i s, Faces.facet_mem_boundary i s⟩) =
      SkeletalHomotopy.ContractionSystem.faceHomotopy system f i (t, s)
  /-- Every based `(n + 1)`-simplex (`n + 1 ≤ m`, `p n`) shares the class of its based
  endpoint. -/
  class_eq_basedEndpoint : ∀ {n : ℕ} (hn : n + 1 ≤ m) (vn : p n) (f : BasedSimplex x (n + 1)),
    f.toClass = (system.basedEndpoint hn vn f.act).toClass
  /-- Surjective `ℤ`-linear Hurewicz-dual homomorphism for every `1 ≤ n` with `n + 2 ≤ m` and
  `p n`. -/
  hurewiczSurjection : ∀ {n : ℕ} (h : n + 2 ≤ m) (hn : 1 ≤ n) (vn : p n),
    letI := homotopyClassAddCommGroup x (n + 1) (by omega)
    Function.Surjective (homologyToHomotopyClass system h hn vn)

/-- Construct `SkeletalContractionPackage` from any `ContractionSystem x p m`. -/
def SkeletalContractionPackage.ofSystem {x : X} {p : ℕ → Prop} {m : ℕ}
    (t : SkeletalHomotopy.ContractionSystem x p m) :
    SkeletalContractionPackage X x p m where
  system := t
  nullHomotopic_of_pred hk hpk := contractionSystem_nullHomotopic t hk hpk
  boundaryHomotopy_face f s r i :=
    SkeletalHomotopy.ContractionSystem.boundaryHomotopy_apply t f s r i
  class_eq_basedEndpoint hn vn f := t.class_eq_endpoint hn vn f
  hurewiczSurjection h hn vn := homologyToHomotopyClass_surjective t h hn vn

/-- In a simply connected acyclic space, EVERY tuple of `n + 2` based `n`-simplices extends to an
`(n + 1)`-simplex! -/
theorem extendsToSimplex_of_acyclic [SimplyConnectedSpace X] (x : X)
    (hH : ∀ i : ℕ, Subsingleton (Homology ℤ X (i + 1))) (n : ℕ)
    (v : Fin (n + 2) → BasedSimplex x n) :
    BasedSimplex.ExtendsToSimplex v := by
  have hnull := SkeletalHomotopy.nullHomotopic_all_dimensions x hH n
  have hcls : ∀ i : Fin (n + 2), (BasedSimplex.constant x n).toClass = (v i).toClass :=
    fun i => (BasedSimplex.class_eq_iff.mpr (hnull (v i))).symm
  have hconst : BasedSimplex.ExtendsToSimplex (fun _ : Fin (n + 2) => BasedSimplex.constant x n) :=
    ⟨ContinuousMap.const _ x, fun _ => rfl⟩
  exact BasedSimplex.panel_motion hconst hcls

/-- In a simply connected acyclic space, EVERY tuple of `n + 2` homotopy classes is fillable. -/
theorem fillableClasses_of_acyclic [SimplyConnectedSpace X] (x : X)
    (hH : ∀ i : ℕ, Subsingleton (Homology ℤ X (i + 1))) (n : ℕ)
    (f : Fin (n + 2) → BasedSimplex.HomotopyClass x n) :
    BasedSimplex.FillableClasses x f := by
  obtain ⟨v, hv⟩ := BasedSimplex.exists_representatives f
  exact (BasedSimplex.fillable_iff_extends v hv).mpr (extendsToSimplex_of_acyclic x hH n v)

/-- Complete acyclic-space null-homotopy package unifying `HomotopyExtension`, `Skeleton`, and
`AcyclicSpaces`. -/
structure AcyclicSimplexHomotopyPackage (X : Type) [TopologicalSpace X] (x : X) where
  /-- Simple connectivity of `X`. -/
  simplyConnected : SimplyConnectedSpace X
  /-- Integral acyclicity in all positive degrees. -/
  acyclic : ∀ i : ℕ, Subsingleton (Homology ℤ X (i + 1))
  /-- Every based simplex in every dimension is null-homotopic rel boundary. -/
  nullHomotopic_all : ∀ n : ℕ, SkeletalHomotopy.NullHomotopicRelBoundary x n
  /-- Every based simplex homotopy class type is a subsingleton. -/
  subsingleton_classes : ∀ n : ℕ, Subsingleton (BasedSimplex.HomotopyClass x n)
  /-- Existence of compatible skeletal contraction systems through every dimension `m`. -/
  contractionSystems : ∀ m : ℕ, SkeletalContractionPackage X x (fun _ => True) m
  /-- Every based simplex boundary extends to a filled simplex in every dimension. -/
  all_extend : ∀ (n : ℕ) (v : Fin (n + 2) → BasedSimplex x n), BasedSimplex.ExtendsToSimplex v
  /-- Every tuple of based homotopy classes is fillable in every dimension. -/
  all_fillable : ∀ (n : ℕ) (f : Fin (n + 2) → BasedSimplex.HomotopyClass x n),
    BasedSimplex.FillableClasses x f

/-- Canonical constructor of `AcyclicSimplexHomotopyPackage` for any simply connected acyclic
space `X` and basepoint `x : X`. -/
def acyclicSimplexHomotopyPackage [SimplyConnectedSpace X] (x : X)
    (hH : ∀ i : ℕ, Subsingleton (Homology ℤ X (i + 1))) :
    AcyclicSimplexHomotopyPackage X x where
  simplyConnected := inferInstance
  acyclic := hH
  nullHomotopic_all := SkeletalHomotopy.nullHomotopic_all_dimensions x hH
  subsingleton_classes n :=
    (nullHomotopicRelBoundary_iff_subsingleton x n).mp
      (SkeletalHomotopy.nullHomotopic_all_dimensions x hH n)
  contractionSystems m :=
    SkeletalContractionPackage.ofSystem
      (SkeletalHomotopy.exists_contractionSystem x hH m).some
  all_extend := extendsToSimplex_of_acyclic x hH
  all_fillable := fillableClasses_of_acyclic x hH

end SkeletalExtensionAndAcyclicSpaces

/-!
## Section 5: Master Unifying Assembly Theorems

We unite all four packages into top-level master structures and theorems:
- `SimplexHomotopyMasterAssembly`: combines the coordinate/horn geometry package, the abelian
  shell-group and sphere-block class package, and low-degree (`n = 0, 1`) identifications for any
  pointed space `(X, x)`.
- `bounded_hurewicz_master`: bounded-degree Hurewicz vanishing + explicit surjective Hurewicz-dual
  homomorphism at the cutoff degree `N + 1`.
- `acyclic_simplex_homotopy_master`: complete assembly for simply connected acyclic spaces.
- `nullHomotopic_all_dimensions_tfae`: five-way equivalence characterizing all-degree based
  null-homotopy in terms of homotopy classes, contraction systems, and universal fillability.
-/

section MasterAssembly

variable {X : Type} [TopologicalSpace X]

/-- Master unifying assembly for an arbitrary pointed topological space `(X, x)`, combining
simplex/horn geometry (Section 2), abelian shell-group and sphere-block homotopy classes for all
`2 ≤ n` (Sections 1 & 3), and low-degree identifications in degrees `0` and `1`. -/
structure SimplexHomotopyMasterAssembly (X : Type) [TopologicalSpace X] (x : X) where
  /-- Geometric simplex, radial-expansion HEP, and horn-retraction package in every dimension. -/
  geometry : ∀ n : ℕ, SimplexGeometryHornPackage n
  /-- Degree-0 evaluation bijection `BasedSimplex x 0 ≃ X`. -/
  degreeZeroEquiv : BasedSimplex x 0 ≃ X
  /-- Degree-1 loop-class bijection `HomotopyClass x 1 ≃ Path.Homotopic.Quotient x x`. -/
  degreeOneEquiv : BasedSimplex.HomotopyClass x 1 ≃ Path.Homotopic.Quotient x x
  /-- Degree-1 shell group package (`AddGroup (HomotopyClass x 1)`). -/
  degreeOneGroup : ShellGroupPackage (BasedSimplex.HomotopyClass x 1) 3
  /-- Higher-degree (`2 ≤ n`) abelian shell-group and sphere-block class packages. -/
  higherClasses : ∀ (n : ℕ), 2 ≤ n → SimplexHomotopyClassPackage X x n

/-- Canonical constructor of `SimplexHomotopyMasterAssembly` for any pointed space `(X, x)`. -/
def simplexHomotopyMasterAssembly (x : X) : SimplexHomotopyMasterAssembly X x where
  geometry := simplexGeometryHornPackage
  degreeZeroEquiv := basedSimplexZeroEquiv x
  degreeOneEquiv := homotopyClassOneEquivLoopQuotient x
  degreeOneGroup := ShellGroupPackage.ofShellRelation (BasedSimplex.shellRelation x 1) le_rfl
  higherClasses n hn := simplexHomotopyClassPackage x n hn

/-- **Master Bounded-Degree Hurewicz Theorem**: for any simply connected space `X`, basepoint `x`,
and cutoff `N ≥ 1` with `Subsingleton (Homology ℤ X (i + 1))` for all `i + 1 ≤ N`, we obtain:
1. `NullHomotopicRelBoundary x k` and `Subsingleton (HomotopyClass x k)` for all `k ≤ N`,
2. a `ContractionSystem` through dimension `N + 2` contracting all simplices of dimension `≤ N`,
3. a surjective `ℤ`-linear Hurewicz-dual homomorphism
   `Homology ℤ X (N + 1) →ₗ[ℤ] BasedSimplex.HomotopyClass x (N + 1)` inverting the fundamental
   cycle map on every based `(N + 1)`-simplex. -/
theorem bounded_hurewicz_master [SimplyConnectedSpace X] (x : X) (N : ℕ) (hN : 1 ≤ N)
    (hH : ∀ i : ℕ, i + 1 ≤ N → Subsingleton (Homology ℤ X (i + 1))) :
    (∀ k ≤ N, SkeletalHomotopy.NullHomotopicRelBoundary x k) ∧
    (∀ k ≤ N, Subsingleton (BasedSimplex.HomotopyClass x k)) ∧
    Nonempty (SkeletalHomotopy.ContractionSystem x (fun i => i ≤ N) (N + 2)) ∧
    (letI := homotopyClassAddCommGroup x (N + 1) (by omega)
     ∃ Φ : Homology ℤ X (N + 1) →ₗ[ℤ] BasedSimplex.HomotopyClass x (N + 1),
       Function.Surjective Φ ∧
       ∀ f : BasedSimplex x (N + 1),
         Φ ((singularComplex ℤ X).cl
           (generator (R := ℤ) f.act - generator (R := ℤ) (BasedSimplex.constant x (N + 1)).act)
           (basedSimplex_diff_mem_cycles f)) = f.toClass) := by
  have hnull := nullHomotopic_le_of_acyclic_le x N hH
  refine ⟨hnull, fun k hk => (nullHomotopicRelBoundary_iff_subsingleton x k).mp (hnull k hk), ?_,
    exists_hurewicz_dual_surjection_at_cutoff x N hN hH⟩
  exact SkeletalHomotopy.ContractionSystem.exists_through_dimension
    (fun i _ hi => hnull i hi)
    (fun _ _ hi => Nat.le_trans (Nat.le_succ _) hi)

/-- **Master Acyclic Simplex-Homotopy Theorem**: combines `SimplexHomotopyMasterAssembly` and
`AcyclicSimplexHomotopyPackage` for any simply connected acyclic space `X` with basepoint `x`. -/
theorem acyclic_simplex_homotopy_master [SimplyConnectedSpace X] (x : X)
    (hH : ∀ i : ℕ, Subsingleton (Homology ℤ X (i + 1))) :
    Nonempty (SimplexHomotopyMasterAssembly X x × AcyclicSimplexHomotopyPackage X x) :=
  ⟨(simplexHomotopyMasterAssembly x, acyclicSimplexHomotopyPackage x hH)⟩

/-- **Five-Way Equivalence (`TFAE`)** characterizing all-degree vanishing of based simplex homotopy
classes at a basepoint `x : X`:
1. `∀ n, NullHomotopicRelBoundary x n`,
2. `∀ n, Subsingleton (BasedSimplex.HomotopyClass x n)`,
3. `∀ n (f : BasedSimplex x n), f.toClass = (BasedSimplex.constant x n).toClass`,
4. `∀ m, Nonempty (ContractionSystem x (fun _ => True) m)`,
5. `∀ n (f : Fin (n + 2) → BasedSimplex.HomotopyClass x n), FillableClasses x f`. -/
theorem nullHomotopic_all_dimensions_tfae (x : X) :
    List.TFAE
      [ ∀ n : ℕ, SkeletalHomotopy.NullHomotopicRelBoundary x n
      , ∀ n : ℕ, Subsingleton (BasedSimplex.HomotopyClass x n)
      , ∀ (n : ℕ) (f : BasedSimplex x n), f.toClass = (BasedSimplex.constant x n).toClass
      , ∀ m : ℕ, Nonempty (SkeletalHomotopy.ContractionSystem x (fun _ => True) m)
      , ∀ (n : ℕ) (f : Fin (n + 2) → BasedSimplex.HomotopyClass x n),
          BasedSimplex.FillableClasses x f ] := by
  tfae_have 1 ↔ 2 :=
    forall_congr' fun n => nullHomotopicRelBoundary_iff_subsingleton x n
  tfae_have 1 ↔ 3 :=
    forall_congr' fun n => nullHomotopicRelBoundary_iff_toClass_eq_const x n
  tfae_have 4 → 1 := fun h n =>
    (exists_contractionSystem_iff_nullHomotopic_le x n).mp (h n) n le_rfl
  tfae_have 1 → 4 := fun h m =>
    (exists_contractionSystem_iff_nullHomotopic_le x m).mpr fun k _ => h k
  tfae_have 2 → 5 := fun hsub n f => by
    have := hsub n
    have hconst : BasedSimplex.FillableClasses x
        (fun _ : Fin (n + 2) => (BasedSimplex.constant x n).toClass) :=
      ⟨fun _ => BasedSimplex.constant x n, fun _ => rfl, ⟨ContinuousMap.const _ x, fun _ => rfl⟩⟩
    have heq : f = fun _ => (BasedSimplex.constant x n).toClass :=
      funext fun i => Subsingleton.elim _ _
    rwa [heq]
  tfae_have 5 → 3 := fun hfill n f => by
    -- Uniqueness of the filler at slot `0` in `(y, const, ..., const)` forces every `y` to equal
    -- `const` when ALL tuples are fillable!
    let k0 : Fin (n + 2) → BasedSimplex.HomotopyClass x n :=
      fun _ => (BasedSimplex.constant x n).toClass
    have huniq := BasedSimplex.exists_unique_filler x k0 0
    have h1 : BasedSimplex.FillableClasses x (Function.update k0 0 f.toClass) :=
      hfill n (Function.update k0 0 f.toClass)
    have h2 : BasedSimplex.FillableClasses x
        (Function.update k0 0 (BasedSimplex.constant x n).toClass) :=
      hfill n (Function.update k0 0 (BasedSimplex.constant x n).toClass)
    exact huniq.unique h1 h2
  tfae_finish

/-- As a corollary of `nullHomotopic_all_dimensions_tfae`, in any space where every tuple of
homotopy classes is fillable in every degree, `X` is automatically simply connected! -/
theorem simplyConnected_of_all_fillable (x : X)
    (hfill : ∀ (n : ℕ) (f : Fin (n + 2) → BasedSimplex.HomotopyClass x n),
      BasedSimplex.FillableClasses x f) :
    SimplyConnectedSpace X := by
  have hall : ∀ n : ℕ, SkeletalHomotopy.NullHomotopicRelBoundary x n :=
    ((nullHomotopic_all_dimensions_tfae x).out 5 1).mp hfill
  exact (nullHomotopic_zero_one_iff_simplyConnected x).mp ⟨hall 0, hall 1⟩

end MasterAssembly

end ExoticS4.Paper.HomotopySphere.SimplexHomotopyGroupAssembly
