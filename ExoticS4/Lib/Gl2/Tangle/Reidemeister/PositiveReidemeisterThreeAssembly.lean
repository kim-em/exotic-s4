/-
Unified pure-library assembly for the positive Reidemeister III chain-homotopy equivalence
(paper F, l.1272–1283), bridging all 15 pure leaf modules of the positive three-strand braid
formalization in `ExoticS4/Lib/Gl2/Tangle/Reidemeister/`.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeBasic
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeResolution
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeDelooping
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNormal
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNormalCoefficients
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePivots
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSecondPivot
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeCancellation
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeChainComparison
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveEdges
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveOrdinary
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSchurCoefficients
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveSchurCorner
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveComparison
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveMaps

/-!
# Unified Positive Reidemeister III Assembly

This pure-library assembly unifies all 15 leaf modules of the positive Reidemeister III braid
calculation (`σ₁σ₂σ₁ ≃ σ₂σ₁σ₂` in `Cx (FoamCat P k (Fin 3))`, paper F l.1272–1283) into four
interlocking packages and a top-level master theorem:

1. **`PositiveCubeDeloopingPackage`** (`ThreeBasic`, `ThreeResolution`, `ThreeDelooping`,
   `ThreeNormal`, `ThreeNormalCoefficients`):
   Establishes the complete combinatorial and homological-degree stratification of the 8-vertex
   positive braid cubes (`1 + 3 + 3 + 1 = 8` in degrees `-3, -2, -1, 0`), the exact 3+5 partition
   into eliminated and surviving vertices, the 9-summand delooping at the unique circle vertex
   `010` (`1 + 4 + 3 + 1 = 9`, splitting quantum shift `-2` into `-3` and `-1`), left/right
   involution symmetry of the common 5-term order (`normalBitSwap`), state-encoding properties of
   the sixfold subdivision cylinders `normalCylinder`, diagonal multiplication of common-matching
   foams, and exact matrix transport of `normalVertexComparison`.
2. **`PositiveTwoStepReductionPackage`** (`ThreePivots`, `ThreeSecondPivot`, `ThreeCancellation`):
   Assembles both signed Gaussian pivot isomorphisms (`000 ≅ 010[true]` at quantum shift `-3` and
   `010[false] ≅ 011` at quantum shift `-1`), proves pairwise disjointness of the 4 eliminated
   summands and the exact `9 = 4 + 5` partition of the delooped cube, establishes the strict
   deformation-retract theorem `(positiveReductionEquiv w).inv ≫ (positiveReductionEquiv w).hom =
   𝟙 (positiveReducedComplex w)` and idempotency of the homotopic projector on the 8-vertex cube,
   tracks the cardinality and degree-multiplicity descent `8 → 9 → 7 → 5`
   (`(1,3,3,1) → (1,4,3,1) → (0,3,3,1) → (0,2,2,1)`), and isolates the exact decoupling of the two
   Schur corrections.
3. **`PositiveDifferentialComparisonPackage`** (`ThreeChainComparison`, `ThreePositiveEdges`,
   `ThreePositiveOrdinary`, `ThreeSchurCoefficients`, `ThreePositiveSchurCorner`,
   `ThreePositiveComparison`):
   Proves the unified closed-form boundary-colour coefficient formula `commonReducedCoeff P i j σ`
   for all 25 entries and all 8×8 colourings `(σ, τ)` on both braid words, exhibits the exact
   antipodal/parallel symmetries and left/right Schur-ordinary duality across the 6 supported
   entries (`(0,2), (0,3), (1,2), (1,3), (2,4), (3,4)`), verifies the explicit 2-term `d² = 0`
   square cancellations at `(0,4)` and `(1,4)`, and constructs the word-independent canonical
   5-term matching complex `canonicalPositiveReducedComplex` together with explicit chain
   isomorphisms `positiveReducedToCanonicalIso w` from both reductions.
4. **`PositiveR3HomotopyEquivPackage`** (`ThreePositiveMaps` + retraction/canonical bridges):
   Factors `positiveReducedIso` strictly through `canonicalPositiveReducedComplex`, establishes
   strict deformation retracts `positiveToCanonicalEquiv w` from both 8-vertex braid cubes onto
   the canonical 5-term matching complex, proves exact intertwining squares for `positiveHom` and
   `positiveInv`, deduces exact round-trip identities
   `positiveHom ≫ positiveInv = (positiveReductionEquiv true).hom ≫`
   `(positiveReductionEquiv true).inv`, strict idempotency, strict von Neumann regularity
   (`positiveHom ≫ positiveInv ≫ positiveHom = positiveHom`), lifted delooped equivalence, and
   functorial invariance under arbitrary additive functors `F : FoamCat P k (Fin 3) ⥤ B`.
5. **`PositiveReidemeisterThreeMaster`**:
   Unifies all four packages with cross-package coherence theorems and top-level master statements.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Reidemeister.PositiveReidemeisterThreeAssembly

open CategoryTheory Equiv
open ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Gl2.Tangle.ReidemeisterThree
open scoped Web

set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Three-Strand Braid Cube & Nine-Summand Delooping Package -/

section CubeAndDelooping

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The `leftWord = true` branch of `word` is the left braid diagram `σ₁σ₂σ₁`. -/
theorem word_true_eq_left (positive : Bool) :
    word (P := P) (k := k) true positive = left positive := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The `leftWord = false` branch of `word` is the right braid diagram `σ₂σ₁σ₂`. -/
theorem word_false_eq_right (positive : Bool) :
    word (P := P) (k := k) false positive = right positive := rfl

/-- Both positive three-strand braid cubes have exactly eight vertices. -/
theorem positive_cube_card (w : Bool) :
    Fintype.card (word (P := P) (k := k) w true).complex.X.ι = 8 := by
  cases w
  · exact congrArg Prod.snd (cube_sizes (P := P) (k := k) true)
  · exact congrArg Prod.fst (cube_sizes (P := P) (k := k) true)

/-- Each positive crossing contributes homological degree `-1` (turnback) or `0` (straight). -/
theorem crossingDegree_positive_bounds (b : Bool) :
    -1 ≤ crossingDegree true b ∧ crossingDegree true b ≤ 0 := by
  cases b <;> decide

/-- A positive crossing contributes `0` iff its cube bit is `true` (oriented smoothing). -/
theorem crossingDegree_positive_eq_zero_iff (b : Bool) :
    crossingDegree true b = 0 ↔ b = true := by
  cases b <;> decide

/-- A positive crossing contributes `-1` iff its cube bit is `false` (turnback smoothing). -/
theorem crossingDegree_positive_eq_negOne_iff (b : Bool) :
    crossingDegree true b = -1 ↔ b = false := by
  cases b <;> decide

/-- Every vertex of either positive R3 cube lies in homological degree `[-3, 0]`. -/
theorem positive_resolution_deg_bounds (w i j l : Bool) :
    -3 ≤ (word (P := P) (k := k) w true).complex.deg (vertex w true i j l) ∧
      (word (P := P) (k := k) w true).complex.deg (vertex w true i j l) ≤ 0 := by
  rw [resolution_deg]
  cases i <;> cases j <;> cases l <;> decide

/-- The unique degree-`-3` vertex of either positive cube is `000`. -/
theorem positive_deg_eq_neg3_iff (w i j l : Bool) :
    (word (P := P) (k := k) w true).complex.deg (vertex w true i j l) = -3 ↔
      i = false ∧ j = false ∧ l = false := by
  rw [resolution_deg]
  cases i <;> cases j <;> cases l <;> decide

/-- The unique degree-`0` vertex of either positive cube is the all-oriented vertex `111`. -/
theorem positive_deg_eq_zero_iff (w i j l : Bool) :
    (word (P := P) (k := k) w true).complex.deg (vertex w true i j l) = 0 ↔
      i = true ∧ j = true ∧ l = true := by
  rw [resolution_deg]
  cases i <;> cases j <;> cases l <;> decide

/-- The three degree-`-2` vertices of either positive cube are `001`, `010`, and `100`. -/
theorem positive_deg_eq_neg2_iff (w i j l : Bool) :
    (word (P := P) (k := k) w true).complex.deg (vertex w true i j l) = -2 ↔
      ((i, j), l) = ((false, false), true) ∨
        ((i, j), l) = ((false, true), false) ∨
        ((i, j), l) = ((true, false), false) := by
  rw [resolution_deg]
  cases i <;> cases j <;> cases l <;> decide

/-- The three degree-`-1` vertices of either positive cube are `011`, `101`, and `110`. -/
theorem positive_deg_eq_neg1_iff (w i j l : Bool) :
    (word (P := P) (k := k) w true).complex.deg (vertex w true i j l) = -1 ↔
      ((i, j), l) = ((false, true), true) ∨
        ((i, j), l) = ((true, false), true) ∨
        ((i, j), l) = ((true, true), false) := by
  rw [resolution_deg]
  cases i <;> cases j <;> cases l <;> decide

/-- The homological degree of a positive cube vertex equals its quantum shift. -/
theorem positive_vertex_shift_eq_deg (w i j l : Bool) :
    ((word (P := P) (k := k) w true).complex.X.X (vertex w true i j l)).shift =
      (word (P := P) (k := k) w true).complex.deg (vertex w true i j l) := by
  rw [resolution_obj, resolution_deg]

/-- Exact binomial degree counts `(1, 3, 3, 1)` on the 8-vertex positive cube. -/
theorem positive_cube_degree_counts (w : Bool) :
    (Finset.univ.filter (fun v => (word (P := P) (k := k) w true).complex.deg v = -3)).card = 1 ∧
    (Finset.univ.filter (fun v => (word (P := P) (k := k) w true).complex.deg v = -2)).card = 3 ∧
    (Finset.univ.filter (fun v => (word (P := P) (k := k) w true).complex.deg v = -1)).card = 3 ∧
    (Finset.univ.filter (fun v => (word (P := P) (k := k) w true).complex.deg v = 0)).card = 1 := by
  cases w <;>
    (change
      (Finset.univ.filter (fun v : (Bool × Bool) × Bool =>
        (crossingDegree true v.1.1 + crossingDegree true v.1.2) +
          crossingDegree true v.2 = -3)).card = 1 ∧
      (Finset.univ.filter (fun v : (Bool × Bool) × Bool =>
        (crossingDegree true v.1.1 + crossingDegree true v.1.2) +
          crossingDegree true v.2 = -2)).card = 3 ∧
      (Finset.univ.filter (fun v : (Bool × Bool) × Bool =>
        (crossingDegree true v.1.1 + crossingDegree true v.1.2) +
          crossingDegree true v.2 = -1)).card = 3 ∧
      (Finset.univ.filter (fun v : (Bool × Bool) × Bool =>
        (crossingDegree true v.1.1 + crossingDegree true v.1.2) +
          crossingDegree true v.2 = 0)).card = 1;
      decide)

/-- The circle vertex `010` of either positive cube lies in homological degree `-2`. -/
theorem positive_circle_vertex_deg (w : Bool) :
    (word (P := P) (k := k) w true).complex.deg (circleVertex w true) = -2 :=
  resolution_deg w true false true false

/-- Both split circle summands in the positive delooped cube retain homological degree `-2`. -/
theorem positive_circle_summands_deg (w b : Bool) :
    (deloopedComplex (P := P) (k := k) w true).deg (splitCircleIndex w true b) = -2 :=
  positive_circle_vertex_deg w

/-- Every summand of the 9-term positive delooped cube lies in homological degree `[-3, 0]`. -/
theorem positive_delooped_deg_bounds (w : Bool)
    (p : (deloopedComplex (P := P) (k := k) w true).X.ι) :
    -3 ≤ (deloopedComplex w true).deg p ∧ (deloopedComplex w true).deg p ≤ 0 := by
  rw [delooped_deg]
  cases w
  · rcases p with ⟨⟨⟨i, j⟩, l⟩, _⟩
    exact positive_resolution_deg_bounds false i j l
  · rcases p with ⟨⟨⟨i, j⟩, l⟩, _⟩
    exact positive_resolution_deg_bounds true i j l

/-- The two split circle summands have quantum shifts `-3` (undotted cap, `b = true`)
and `-1` (undotted cup, `b = false`). -/
theorem positive_circle_summand_shifts (w : Bool) :
    ((deloopedComplex (P := P) (k := k) w true).X.X (splitCircleIndex w true true)).shift = -3 ∧
      ((deloopedComplex (P := P) (k := k) w true).X.X (splitCircleIndex w true false)).shift = -1 :=
  ⟨by rw [show splitCircleIndex w true true = positiveFirstTarget w from rfl,
          positiveFirstTarget_obj]; rfl,
   by rw [show splitCircleIndex w true false = positiveSecondSource w from rfl,
          positiveSecondSource_obj]; rfl⟩

/-- The involution on `Fin 5` swapping the two degree-`-2` and two degree-`-1` normal labels
while fixing the top degree-`0` straight-strand label `4`. -/
def normalBitSwap : Fin 5 → Fin 5 := ![1, 0, 3, 2, 4]

/-- `normalBitSwap` is an involution on `Fin 5`. -/
theorem normalBitSwap_involutive (i : Fin 5) :
    normalBitSwap (normalBitSwap i) = i := by
  fin_cases i <;> decide

/-- Switching between `σ₁σ₂σ₁` and `σ₂σ₁σ₂` acts on `normalBits` by `normalBitSwap`. -/
theorem normalBits_swap (w : Bool) (i : Fin 5) :
    normalBits (!w) i = normalBits w (normalBitSwap i) := by
  cases w <;> fin_cases i <;> decide

/-- `normalBitSwap` preserves the common homological degree on `Fin 5`. -/
theorem normalDegree_swap (i : Fin 5) :
    normalDegree (normalBitSwap i) = normalDegree i := by
  fin_cases i <;> decide

/-- The five common normal matchings have exact homological degrees `-2, -2, -1, -1, 0`. -/
theorem normalDegree_values :
    (normalDegree 0, normalDegree 1, normalDegree 2, normalDegree 3, normalDegree 4) =
      (-2, -2, -1, -1, 0) := rfl

/-- Exact 3 + 5 partition of the 8-vertex positive cube: every vertex is either one of the
three eliminated vertices (`000`, `010`, `011`) or a unique surviving normal vertex. -/
theorem positive_cube_partition (w : Bool)
    (v : (word (P := P) (k := k) w true).complex.X.ι) :
    v = vertex w true false false false ∨
      v = vertex w true false true false ∨
      v = vertex w true false true true ∨
      ∃! i : Fin 5, v = normalVertex w i := by
  cases w
  · rcases v with ⟨⟨i, j⟩, l⟩
    cases i <;> cases j <;> cases l
    · exact Or.inl rfl
    · refine Or.inr (Or.inr (Or.inr ⟨1, rfl, fun k hk => ?_⟩))
      exact normalBits_injective false hk.symm
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · refine Or.inr (Or.inr (Or.inr ⟨0, rfl, fun k hk => ?_⟩))
      exact normalBits_injective false hk.symm
    · refine Or.inr (Or.inr (Or.inr ⟨3, rfl, fun k hk => ?_⟩))
      exact normalBits_injective false hk.symm
    · refine Or.inr (Or.inr (Or.inr ⟨2, rfl, fun k hk => ?_⟩))
      exact normalBits_injective false hk.symm
    · refine Or.inr (Or.inr (Or.inr ⟨4, rfl, fun k hk => ?_⟩))
      exact normalBits_injective false hk.symm
  · rcases v with ⟨⟨i, j⟩, l⟩
    cases i <;> cases j <;> cases l
    · exact Or.inl rfl
    · refine Or.inr (Or.inr (Or.inr ⟨0, rfl, fun k hk => ?_⟩))
      exact normalBits_injective true hk.symm
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · refine Or.inr (Or.inr (Or.inr ⟨1, rfl, fun k hk => ?_⟩))
      exact normalBits_injective true hk.symm
    · refine Or.inr (Or.inr (Or.inr ⟨2, rfl, fun k hk => ?_⟩))
      exact normalBits_injective true hk.symm
    · refine Or.inr (Or.inr (Or.inr ⟨3, rfl, fun k hk => ?_⟩))
      exact normalBits_injective true hk.symm
    · refine Or.inr (Or.inr (Or.inr ⟨4, rfl, fun k hk => ?_⟩))
      exact normalBits_injective true hk.symm

/-- Every `normalWeb` has full boundary admission and the exact displayed matching permutation. -/
theorem normalWeb_next_values :
    ((normalWeb 0).next, (normalWeb 1).next, (normalWeb 2).next,
      (normalWeb 3).next, (normalWeb 4).next) =
    (swap (0 : Fin 3) 1 * swap 1 2, swap (1 : Fin 3) 2 * swap 0 1,
      swap (1 : Fin 3) 2, swap (0 : Fin 3) 2, 1) := rfl

/-- The two three-cycle matchings `normalWeb 0` and `normalWeb 1` are mutual inverses. -/
theorem normalWeb_zero_one_inv :
    (normalWeb 0).next * (normalWeb 1).next = 1 ∧
      (normalWeb 1).next * (normalWeb 0).next = 1 := by
  decide

/-- The two turnback matchings `normalWeb 2` and `normalWeb 3` are involutions. -/
theorem normalWeb_two_three_involutions :
    (normalWeb 2).next * (normalWeb 2).next = 1 ∧
      (normalWeb 3).next * (normalWeb 3).next = 1 := by
  decide

/-- The forward-backward matrix product of `normalCylinder` is the identity on `Fin 3 → Bool`. -/
theorem normalCylinder_hom_mul_inv (w : Bool) (i : Fin 5) (n : ℤ) :
    (normalCylinder (P := P) (k := k) w i n).hom.val ⬝
      (normalCylinder (P := P) (k := k) w i n).inv.val = 1 := by
  ext σ τ
  rw [normalCylinder_hom_mul_apply, normalCylinder_inv_apply,
    (normalExpand_injective w i).eq_iff]
  by_cases h : σ = τ <;> simp [Web.chi, Matrix.one_apply, h]

/-- The backward-forward matrix product of `normalCylinder` is the admissibility projector
on `normalResolution w i`. -/
theorem normalCylinder_inv_mul_hom (w : Bool) (i : Fin 5) (n : ℤ) :
    (normalCylinder (P := P) (k := k) w i n).inv.val ⬝
      (normalCylinder (P := P) (k := k) w i n).hom.val =
      (normalResolution w i).proj :=
  congrArg Subtype.val (normalCylinder (P := P) (k := k) w i n).inv_hom_id

/-- Composition of two foams between common three-arc matchings multiplies their diagonal
boundary-colour coefficients pointwise. -/
theorem normalHom_comp_diag {i j l : Fin 5} {n m r : ℤ}
    (f : (⟨Fin 3, normalWeb i, n⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Fin 3, normalWeb j, m⟩ : FoamCat P k (Fin 3)))
    (g : (⟨Fin 3, normalWeb j, m⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Fin 3, normalWeb l, r⟩ : FoamCat P k (Fin 3)))
    (σ : Fin 3 → Bool) :
    (f ≫ g).val σ σ = f.val σ σ * g.val σ σ := by
  rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single σ]
  · intro τ _ hτ
    rw [normalHom_offDiagonal f σ τ (Ne.symm hτ), zero_mul]
  · simp

/-- Composition of two common-matching foams is commutative on diagonal coefficients. -/
theorem normalHom_comp_val {i j l : Fin 5} {n m r : ℤ}
    (f : (⟨Fin 3, normalWeb i, n⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Fin 3, normalWeb j, m⟩ : FoamCat P k (Fin 3)))
    (g : (⟨Fin 3, normalWeb j, m⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Fin 3, normalWeb l, r⟩ : FoamCat P k (Fin 3)))
    (σ τ : Fin 3 → Bool) :
    (f ≫ g).val σ τ = Web.chi (σ = τ) * (f.val σ σ * g.val σ σ) := by
  by_cases h : σ = τ
  · subst h
    simp [Web.chi, normalHom_comp_diag]
  · rw [normalHom_offDiagonal (f ≫ g) σ τ h]
    simp [Web.chi, h]

/-- Conjugating a foam by `normalVertexComparison i` transports boundary states from the
left braid word to the right braid word without extra pigment or sign factors. -/
theorem normalVertexComparison_hom_trans (i : Fin 5) :
    (normalVertexCylinder (P := P) (k := k) true i).hom ≫
      (normalVertexComparison i).hom =
      (normalVertexCylinder false i).hom := by
  simp [normalVertexComparison]

/-- The inverse of `normalVertexComparison i` transports right-word states back to the left. -/
theorem normalVertexComparison_inv_trans (i : Fin 5) :
    (normalVertexCylinder (P := P) (k := k) false i).hom ≫
      (normalVertexComparison i).inv =
      (normalVertexCylinder true i).hom := by
  simp [normalVertexComparison]

/-- Explicit matrix formula for the common-matching cylinder comparison between the two
positive braid words at each surviving index `i : Fin 5`. -/
theorem normalCylinder_cross_apply (i : Fin 5) (n : ℤ) (σ τ : Arcs → Bool) :
    ((normalCylinder (P := P) (k := k) true i n).inv ≫
      (normalCylinder false i n).hom).val σ τ =
      Web.chi (∃ c : Fin 3 → Bool, σ = normalExpand true i c ∧ τ = normalExpand false i c) := by
  rw [FoamCat.comp_val, Matrix.mul_apply]
  by_cases h : ∃ c : Fin 3 → Bool, σ = normalExpand true i c ∧ τ = normalExpand false i c
  · obtain ⟨c, rfl, rfl⟩ := h
    rw [Finset.sum_eq_single c]
    · simp only [normalCylinder_inv_apply, normalCylinder_hom_apply,
        Web.chi_pos trivial, one_mul]
      exact (Web.chi_pos ⟨c, rfl, rfl⟩).symm
    · intro b _ hb
      have hne : normalExpand true i c ≠ normalExpand true i b :=
        fun he => hb ((normalExpand_injective true i he).symm)
      simp [normalCylinder_inv_apply, Web.chi, hne]
    · simp
  · rw [Web.chi_neg h]
    apply Finset.sum_eq_zero
    intro b _
    rw [normalCylinder_inv_apply, normalCylinder_hom_apply]
    by_cases h1 : σ = normalExpand true i b
    · have h2 : τ ≠ normalExpand false i b := fun ht => h ⟨b, h1, ht⟩
      simp [Web.chi, h1, h2]
    · simp [Web.chi, h1]

/-- Exact 9-summand degree distribution `(1, 4, 3, 1)` on the positive delooped cube:
delooping splits the unique degree-`-2` circle vertex `010` into two summands, increasing the
degree-`-2` multiplicity from `3` to `4` while keeping degrees `-3`, `-1`, and `0` unchanged. -/
theorem positive_delooped_degree_counts (w : Bool) :
    (Finset.univ.filter (fun p => (deloopedComplex (P := P) (k := k) w true).deg p = -3)).card =
        1 ∧
      (Finset.univ.filter (fun p => (deloopedComplex (P := P) (k := k) w true).deg p = -2)).card =
        4 ∧
      (Finset.univ.filter (fun p => (deloopedComplex (P := P) (k := k) w true).deg p = -1)).card =
        3 ∧
      (Finset.univ.filter (fun p => (deloopedComplex (P := P) (k := k) w true).deg p = 0)).card =
        1 := by
  classical
  have count_eq : ∀ d : ℤ,
      (Finset.univ.filter (fun p =>
          (deloopedComplex (P := P) (k := k) w true).deg p = d)).card =
        (Finset.univ.filter (fun v =>
          (word (P := P) (k := k) w true).complex.deg v = d)).card +
          if d = -2 then 1 else 0 := by
    intro d
    let S : Finset ((word (P := P) (k := k) w true).complex.X.ι) :=
      Finset.univ.filter (fun v => (word (P := P) (k := k) w true).complex.deg v = d)
    have hcard :
        (Finset.univ.filter (fun p =>
          (deloopedComplex (P := P) (k := k) w true).deg p = d)).card =
          ∑ v ∈ S, Fintype.card (deloopedVertex (P := P) (k := k) w true v).ι := by
      have hset :
          Finset.univ.filter (fun p : (deloopedComplex (P := P) (k := k) w true).X.ι =>
            (deloopedComplex (P := P) (k := k) w true).deg p = d) =
            S.sigma (fun v => (Finset.univ : Finset (deloopedVertex w true v).ι)) := by
        ext p
        rcases p with ⟨v, a⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, delooped_deg]
        change (word (P := P) (k := k) w true).complex.deg v = d ↔
          (⟨v, a⟩ : Σ u, (deloopedVertex (P := P) (k := k) w true u).ι) ∈
            S.sigma (fun u => (Finset.univ : Finset (deloopedVertex w true u).ι))
        rw [Finset.mem_sigma]
        simp [S]
      rw [hset, Finset.card_sigma]
      rfl
    rw [hcard]
    simp_rw [deloopedVertex_card]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
    by_cases hc : circleVertex (P := P) (k := k) w true ∈ S
    · have hd : d = -2 := by
        have hmem := (Finset.mem_filter.mp hc).2
        rw [positive_circle_vertex_deg] at hmem
        exact hmem.symm
      rw [Finset.filter_eq' S _, Finset.filter_ne' S _]
      simp only [hc, ite_true, Finset.card_singleton, Finset.card_erase_of_mem hc]
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨_, hc⟩
      change 1 * 2 + (S.card - 1) = S.card + if d = -2 then 1 else 0
      rw [ite_eq_left hd]
      omega
    · have hd : d ≠ -2 := by
        intro heq
        apply hc
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [positive_circle_vertex_deg, heq]⟩
      have h1 : S.filter (fun x => x = circleVertex (P := P) (k := k) w true) = ∅ := by
        ext x
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hx hxeq
        exact hc (hxeq ▸ hx)
      have h2 : S.filter (fun x => ¬x = circleVertex (P := P) (k := k) w true) = S := by
        ext x
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hx hxeq
        exact hc (hxeq ▸ hx)
      rw [h1, h2]
      change 0 * 2 + S.card = S.card + if d = -2 then 1 else 0
      simp [hd]
  obtain ⟨h3, h2, h1, h0⟩ := positive_cube_degree_counts (P := P) (k := k) w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [count_eq (-3), h3]; decide
  · rw [count_eq (-2), h2]; decide
  · rw [count_eq (-1), h1]; decide
  · rw [count_eq 0, h0]; decide

/-- Bundled combinatorial, homological, and matrix specification of the 8-vertex positive
Reidemeister III cubes, their 9-summand delooping at the unique circle vertex `010`, and
their 5-term normal subdivision presentations (`ThreeBasic` through `ThreeNormalCoefficients`). -/
structure PositiveCubeDeloopingPackage (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Both positive cubes have 8 vertices. -/
  cubeCard : ∀ w : Bool, Fintype.card (word (P := P) (k := k) w true).complex.X.ι = 8
  /-- The all-oriented vertex `111` sits in homological degree `0` on both sides. -/
  orientedDeg :
    ((left (P := P) (k := k) true).complex.deg ((true, true), true),
      (right (P := P) (k := k) true).complex.deg ((true, true), true)) = (0, 0)
  /-- Exact `(1, 3, 3, 1)` homological degree distribution on both 8-vertex cubes. -/
  cubeDegCounts : ∀ w : Bool,
    (Finset.univ.filter (fun v => (word (P := P) (k := k) w true).complex.deg v = -3)).card = 1 ∧
    (Finset.univ.filter (fun v => (word (P := P) (k := k) w true).complex.deg v = -2)).card = 3 ∧
    (Finset.univ.filter (fun v => (word (P := P) (k := k) w true).complex.deg v = -1)).card = 3 ∧
    (Finset.univ.filter (fun v => (word (P := P) (k := k) w true).complex.deg v = 0)).card = 1
  /-- The unique circle vertex `010` sits in degree `-2` with the circle-subdivided web. -/
  circleVertexObj : ∀ w : Bool,
    (word (P := P) (k := k) w true).complex.X.X (circleVertex w true) =
      ⟨Arcs, resolution w true false true, -2⟩
  /-- Explicit chain isomorphism from each 8-vertex cube to its 9-summand delooped cube. -/
  deloopIso : ∀ w : Bool,
    (word (P := P) (k := k) w true).complex ≅ deloopedComplex w true
  /-- Delooping yields 9 summands on both sides. -/
  deloopedCard : ∀ w : Bool,
    Fintype.card (deloopedComplex (P := P) (k := k) w true).X.ι = 9
  /-- Exact `(1, 4, 3, 1)` homological degree distribution after delooping `010`. -/
  deloopedDegCounts : ∀ w : Bool,
    (Finset.univ.filter (fun p => (deloopedComplex (P := P) (k := k) w true).deg p = -3)).card =
        1 ∧
      (Finset.univ.filter (fun p => (deloopedComplex (P := P) (k := k) w true).deg p = -2)).card =
        4 ∧
      (Finset.univ.filter (fun p => (deloopedComplex (P := P) (k := k) w true).deg p = -1)).card =
        3 ∧
      (Finset.univ.filter (fun p => (deloopedComplex (P := P) (k := k) w true).deg p = 0)).card =
        1
  /-- Quantum shifts of the two split circle summands are `-3` and `-1`. -/
  circleShifts : ∀ w : Bool,
    ((deloopedComplex (P := P) (k := k) w true).X.X (splitCircleIndex w true true)).shift = -3 ∧
      ((deloopedComplex (P := P) (k := k) w true).X.X (splitCircleIndex w true false)).shift = -1
  /-- Entrywise transport formula for the delooped differential. -/
  deloopedDiffApply : ∀ (w : Bool) (p q : (deloopedComplex (P := P) (k := k) w true).X.ι),
    (deloopedComplex w true).d p q =
      (deloopVertexIso w true p.1).inv p.2 PUnit.unit ≫
        (word w true).complex.d p.1 q.1 ≫
          (deloopVertexIso w true q.1).hom PUnit.unit q.2
  /-- Explicit sixfold subdivision cylinder for each of the 5 surviving resolutions. -/
  normalCyl : ∀ (w : Bool) (i : Fin 5),
    (⟨Fin 3, normalWeb i, normalDegree i⟩ : FoamCat P k (Fin 3)) ≅
      (word w true).complex.X.X (normalVertex w i)
  /-- Termwise cylinder comparison between the 5 surviving objects of the two braid words. -/
  normalComp : ∀ i : Fin 5,
    (word (P := P) (k := k) true true).complex.X.X (normalVertex true i) ≅
      (word false true).complex.X.X (normalVertex false i)
  /-- Conjugation by `normalCylinder` evaluates any foam matrix at its encoded boundary states. -/
  normalTransport : ∀ (w : Bool) (i j : Fin 5) (n m : ℤ)
    (f : (⟨Arcs, normalResolution w i, n⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Arcs, normalResolution w j, m⟩ : FoamCat P k (Fin 3)))
    (σ τ : Fin 3 → Bool),
    ((normalCylinder w i n).hom ≫ f ≫ (normalCylinder w j m).inv).val σ τ =
      f.val (normalExpand w i σ) (normalExpand w j τ)
  /-- Boundary-state encoding is injective and preserves outgoing boundary colourings. -/
  normalExpandProps : ∀ (w : Bool) (i : Fin 5),
    Function.Injective (normalExpand w i) ∧
      ∀ σ : Fin 3 → Bool, (normalResolution w i).bdOut (normalExpand w i σ) = σ

/-- Canonical instance of the positive cube and nine-summand delooping package. -/
def positiveCubeDeloopingPackage : PositiveCubeDeloopingPackage P k where
  cubeCard := positive_cube_card
  orientedDeg := positive_oriented_degrees
  cubeDegCounts := positive_cube_degree_counts
  circleVertexObj w := circle_vertex_obj w true
  deloopIso w := deloopIso w true
  deloopedCard w := delooped_card w true
  deloopedDegCounts := positive_delooped_degree_counts
  circleShifts := positive_circle_summand_shifts
  deloopedDiffApply w := delooped_d_apply w true
  normalCyl := normalVertexCylinder
  normalComp := normalVertexComparison
  normalTransport := normalCylinder_transport_apply
  normalExpandProps w i := ⟨normalExpand_injective w i, normalExpand_boundary w i⟩

end CubeAndDelooping

/-! ## Section 2: Two-Step Signed Gaussian Pivot & Five-Summand Reduction Theorem -/

section TwoStepGaussianReduction

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The first positive pivot connects quantum shift `-3` to quantum shift `-3`. -/
theorem positiveFirstPivot_shifts (w : Bool) :
    ((word (P := P) (k := k) w true).complex.X.X
      (vertex w true false false false)).shift = -3 ∧
      ((⟨Fin 3, smoothing w true, -2⟩ : FoamCat P k (Fin 3)).shiftBy (-1)).shift = -3 :=
  ⟨by rw [resolution_obj]; rfl, rfl⟩

/-- The second positive pivot connects quantum shift `-1` to quantum shift `-1`. -/
theorem positiveSecondPivot_shifts (w : Bool) :
    ((⟨Fin 3, smoothing w true, -2⟩ : FoamCat P k (Fin 3)).shiftBy 1).shift = -1 ∧
      ((word (P := P) (k := k) w true).complex.X.X
        (vertex w true false true true)).shift = -1 :=
  ⟨rfl, by rw [resolution_obj]; rfl⟩

/-- The first positive pivot matrix is `-1` precisely along the injective state graph
`σ = firstExpand w τ` and `0` elsewhere. -/
theorem positiveFirstMatrix_eq_neg_chi (w : Bool) (σ : Arcs → Bool) (τ : Fin 3 → Bool) :
    positiveFirstMatrix (P := P) (k := k) w σ τ = -Web.chi (σ = firstExpand w τ) := by
  rw [positiveFirstMatrix_apply, ← eq_firstExpand_iff]

/-- The second positive pivot matrix is `-1` precisely along the injective state graph
`τ = secondExpand w σ` and `0` elsewhere. -/
theorem positiveSecondMatrix_eq_neg_chi (w : Bool) (σ : Fin 3 → Bool) (τ : Arcs → Bool) :
    positiveSecondMatrix (P := P) (k := k) w σ τ = -Web.chi (τ = secondExpand w σ) := by
  rw [positiveSecondMatrix_apply, ← eq_secondExpand_iff]

/-- On the encoded state `firstExpand w τ`, the first positive pivot evaluates to `-1`. -/
theorem positiveFirstMatrix_apply_expand (w : Bool) (τ : Fin 3 → Bool) :
    positiveFirstMatrix (P := P) (k := k) w (firstExpand w τ) τ = -1 := by
  simp [positiveFirstMatrix_eq_neg_chi, Web.chi]

/-- On the encoded state `secondExpand w σ`, the second positive pivot evaluates to `-1`. -/
theorem positiveSecondMatrix_apply_expand (w : Bool) (σ : Fin 3 → Bool) :
    positiveSecondMatrix (P := P) (k := k) w σ (secondExpand w σ) = -1 := by
  simp [positiveSecondMatrix_eq_neg_chi, Web.chi]

/-- The reflected inverse of `positiveFirstPivotIso` has matrix `-Web.chi (τ = firstExpand w σ)`. -/
theorem positiveFirstPivotIso_inv_apply (w : Bool) (σ : Fin 3 → Bool) (τ : Arcs → Bool) :
    (positiveFirstPivotIso (P := P) (k := k) w).inv.val σ
      (τ ∘ cast (congrArg FoamCat.E (resolution_obj w true false false false))) =
      -Web.chi (τ = firstExpand w σ) := by
  cases w
  · change (positiveFirstMatrix (P := P) (k := k) false).transpose σ τ = _
    rw [Matrix.transpose_apply, positiveFirstMatrix_eq_neg_chi]
  · change (positiveFirstMatrix (P := P) (k := k) true).transpose σ τ = _
    rw [Matrix.transpose_apply, positiveFirstMatrix_eq_neg_chi]

/-- The reflected inverse of `positiveSecondPivotIso` has matrix
`-Web.chi (σ = secondExpand w τ)`. -/
theorem positiveSecondPivotIso_inv_apply (w : Bool) (σ : Arcs → Bool) (τ : Fin 3 → Bool) :
    (positiveSecondPivotIso (P := P) (k := k) w).inv.val
      (σ ∘ cast (congrArg FoamCat.E (resolution_obj w true false true true))) τ =
      -Web.chi (σ = secondExpand w τ) := by
  cases w
  · change (positiveSecondMatrix (P := P) (k := k) false).transpose σ τ = _
    rw [Matrix.transpose_apply, positiveSecondMatrix_eq_neg_chi]
  · change (positiveSecondMatrix (P := P) (k := k) true).transpose σ τ = _
    rw [Matrix.transpose_apply, positiveSecondMatrix_eq_neg_chi]

/-- The four cancelled indices of the 9-summand delooped cube are pairwise distinct. -/
theorem positive_four_pivots_pairwise_ne (w : Bool) :
    positiveFirstSource (P := P) (k := k) w ≠ positiveFirstTarget w ∧
    positiveFirstSource (P := P) (k := k) w ≠ positiveSecondSource w ∧
    positiveFirstSource (P := P) (k := k) w ≠ positiveSecondTarget w ∧
    positiveFirstTarget (P := P) (k := k) w ≠ positiveSecondSource w ∧
    positiveFirstTarget (P := P) (k := k) w ≠ positiveSecondTarget w ∧
    positiveSecondSource (P := P) (k := k) w ≠ positiveSecondTarget w := by
  refine ⟨positiveFirstSource_ne_target w,
    (positiveSecondSource_survives w).1.symm,
    (positiveSecondTarget_survives w).1.symm,
    (positiveSecondSource_survives w).2.symm,
    (positiveSecondTarget_survives w).2.symm, ?_⟩
  intro h
  exact positiveReducedSource_ne_target w (Subtype.ext h)

/-- Exact 4 + 5 partition of the 9-summand positive delooped cube into the four cancelled
pivot indices and the five surviving normal indices. -/
theorem positive_delooped_partition (w : Bool)
    (p : (deloopedComplex (P := P) (k := k) w true).X.ι) :
    p = positiveFirstSource w ∨
      p = positiveFirstTarget w ∨
      p = positiveSecondSource w ∨
      p = positiveSecondTarget w ∨
      ∃! i : Fin 5, p = normalExpandedIndex w i := by
  rcases p with ⟨v, a⟩
  have hpart := positive_cube_partition (P := P) (k := k) w v
  have hplain : ∀ (u : (word (P := P) (k := k) w true).complex.X.ι)
      (hu : u ≠ circleVertex w true)
      (b : (deloopedVertex (P := P) (k := k) w true u).ι),
      (⟨u, b⟩ : (deloopedComplex (P := P) (k := k) w true).X.ι) = plainIndex w true u hu := by
    intro u hu b
    have hcard : Fintype.card (deloopedVertex (P := P) (k := k) w true u).ι = 1 := by
      rw [deloopedVertex_card, ite_eq_right hu]
    have : Subsingleton (deloopedVertex (P := P) (k := k) w true u).ι :=
      Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
    exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim b _))
  rcases hpart with rfl | rfl | rfl | ⟨i, rfl, huniq⟩
  · exact Or.inl (hplain _ (firstSource_ne_circle w) a)
  · have hcast : ∃ b : Bool,
        a = cast (congrArg Mat_.ι (deloopedVertex_circle (P := P) (k := k) w true)).symm b :=
      ⟨cast (congrArg Mat_.ι (deloopedVertex_circle (P := P) (k := k) w true)) a, by
        simp [cast_cast]⟩
    obtain ⟨b, rfl⟩ := hcast
    cases b
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl (hplain _ (secondTarget_ne_circle w) a))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hplain _ (normalVertex_ne_circle w i) a, ?_⟩)))
    intro j hj
    exact huniq j (congrArg Sigma.fst hj)

/-- Any `Cx.SplitPivot` induces a strict deformation retract: inclusion followed by projection
is strictly the identity chain map on the reduced complex. -/
theorem splitPivot_inv_hom_id {A : Type*} [Category A] [Preadditive A]
    {K : Cx A} (D : Cx.SplitPivot K) :
    D.homotopyEquiv.inv ≫ D.homotopyEquiv.hom = 𝟙 D.complex :=
  Cx.hom_ext D.toGaussianData.inclusion_projection

/-- The first positive Gaussian cancellation is a strict deformation retract from the
9-summand delooped cube onto the 7-summand once-reduced complex. -/
theorem positiveFirstCancellation_retract (w : Bool) :
    (positiveFirstCancellation (P := P) (k := k) w).homotopyEquiv.inv ≫
      (positiveFirstCancellation w).homotopyEquiv.hom = 𝟙 (positiveOnceReduced w) :=
  splitPivot_inv_hom_id (positiveFirstCancellation w)

/-- The second positive Gaussian cancellation is a strict deformation retract from the
7-summand once-reduced complex onto the 5-summand reduced complex. -/
theorem positiveSecondCancellation_retract (w : Bool) :
    (positiveSecondCancellation (P := P) (k := k) w).homotopyEquiv.inv ≫
      (positiveSecondCancellation w).homotopyEquiv.hom = 𝟙 (positiveReducedComplex w) :=
  splitPivot_inv_hom_id (positiveSecondCancellation w)

/-- Delooping followed by the first cancellation is a strict deformation retract onto
the 7-summand complex. -/
theorem positiveFirstEquiv_retract (w : Bool) :
    (positiveFirstEquiv (P := P) (k := k) w).inv ≫ (positiveFirstEquiv w).hom =
      𝟙 (positiveOnceReduced w) := by
  change ((positiveFirstCancellation w).homotopyEquiv.inv ≫ (deloopIso w true).inv) ≫
      ((deloopIso w true).hom ≫ (positiveFirstCancellation w).homotopyEquiv.hom) = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, positiveFirstCancellation_retract]

/-- **Two-Step Strict Deformation Retract Theorem:** the full positive Gaussian reduction
`positiveReductionEquiv w` from the 8-vertex braid cube to the 5-summand reduced complex is a
strict deformation retract (`inv ≫ hom = 𝟙` on the nose, not merely up to homotopy). -/
theorem positiveReductionEquiv_retract (w : Bool) :
    (positiveReductionEquiv (P := P) (k := k) w).inv ≫ (positiveReductionEquiv w).hom =
      𝟙 (positiveReducedComplex w) := by
  change ((positiveSecondCancellation w).homotopyEquiv.inv ≫ (positiveFirstEquiv w).inv) ≫
      ((positiveFirstEquiv w).hom ≫ (positiveSecondCancellation w).homotopyEquiv.hom) = _
  rw [Category.assoc, ← Category.assoc (positiveFirstEquiv w).inv,
    positiveFirstEquiv_retract, Category.id_comp, positiveSecondCancellation_retract]

/-- The projection-inclusion endomorphism `π_w = hom ≫ inv` on each 8-vertex positive braid
cube is strictly idempotent. -/
theorem positiveReduction_projector_idempotent (w : Bool) :
    ((positiveReductionEquiv (P := P) (k := k) w).hom ≫ (positiveReductionEquiv w).inv) ≫
      ((positiveReductionEquiv w).hom ≫ (positiveReductionEquiv w).inv) =
      (positiveReductionEquiv w).hom ≫ (positiveReductionEquiv w).inv := by
  rw [Category.assoc, ← Category.assoc (positiveReductionEquiv w).inv,
    positiveReductionEquiv_retract, Category.id_comp]

/-- The idempotent projector `π_w = hom ≫ inv` is chain-homotopic to the identity on the
8-vertex positive braid cube. -/
theorem positiveReduction_projector_homotopic_id (w : Bool) :
    Cx.Homotopic
      ((positiveReductionEquiv (P := P) (k := k) w).hom ≫ (positiveReductionEquiv w).inv)
      (𝟙 (word w true).complex) :=
  (positiveReductionEquiv w).hom_inv

/-- Every summand of the 7-term once-reduced complex has homological degree in `[-2, 0]`:
cancelling the first pivot completely eliminates homological degree `-3`. -/
theorem positiveOnceReduced_deg_bounds (w : Bool)
    (p : (positiveOnceReduced (P := P) (k := k) w).X.ι) :
    -2 ≤ (positiveOnceReduced w).deg p ∧ (positiveOnceReduced w).deg p ≤ 0 := by
  have hb := positive_delooped_deg_bounds (P := P) (k := k) w p.val
  refine ⟨?_, hb.2⟩
  by_contra hlt
  have hneg3 : (deloopedComplex (P := P) (k := k) w true).deg p.val = -3 := by
    have hlo : -3 ≤ (deloopedComplex (P := P) (k := k) w true).deg p.val := hb.1
    change ¬(-2 ≤ (deloopedComplex (P := P) (k := k) w true).deg p.val) at hlt
    omega
  have hpart := positive_delooped_partition (P := P) (k := k) w p.val
  rcases hpart with h1 | h2 | h3 | h4 | ⟨i, hi, _⟩
  · exact p.property.1 h1
  · exact p.property.2 h2
  · rw [h3, positiveSecondSource_deg] at hneg3; omega
  · rw [h4, positiveSecondTarget_deg] at hneg3; omega
  · have hd : (deloopedComplex (P := P) (k := k) w true).deg (normalExpandedIndex w i) =
        normalDegree i := normalReducedIndex_deg w i
    rw [hi, hd] at hneg3
    have hr := normalDegree_range i
    omega

/-- Every summand of the 5-term reduced complex has homological degree in `[-2, 0]`. -/
theorem positiveReducedComplex_deg_bounds (w : Bool)
    (p : (positiveReducedComplex (P := P) (k := k) w).X.ι) :
    -2 ≤ (positiveReducedComplex w).deg p ∧ (positiveReducedComplex w).deg p ≤ 0 := by
  obtain ⟨i, rfl⟩ := (normalReducedIndex_bijective (P := P) (k := k) w).2 p
  rw [normalReducedIndex_deg]
  exact normalDegree_range i

/-- Exact degree multiplicities `(0, 2, 2, 1)` on the 5-term positive reduced complex. -/
theorem positiveReducedComplex_degree_counts (w : Bool) :
    (Finset.univ.filter (fun p => (positiveReducedComplex (P := P) (k := k) w).deg p = -3)).card =
        0 ∧
      (Finset.univ.filter (fun p => (positiveReducedComplex (P := P) (k := k) w).deg p = -2)).card =
        2 ∧
      (Finset.univ.filter (fun p => (positiveReducedComplex (P := P) (k := k) w).deg p = -1)).card =
        2 ∧
      (Finset.univ.filter (fun p => (positiveReducedComplex (P := P) (k := k) w).deg p = 0)).card =
        1 := by
  classical
  let e : Fin 5 ≃ (positiveReducedComplex (P := P) (k := k) w).X.ι :=
    positiveReducedCoordinates w
  have count_eq : ∀ d : ℤ,
      (Finset.univ.filter (fun p => (positiveReducedComplex (P := P) (k := k) w).deg p = d)).card =
        (Finset.univ.filter (fun i : Fin 5 => normalDegree i = d)).card := by
    intro d
    refine Finset.card_bij (fun p _ => e.symm p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hdeg : (positiveReducedComplex (P := P) (k := k) w).deg (e (e.symm p)) =
          normalDegree (e.symm p) := normalReducedIndex_deg w (e.symm p)
      rw [Equiv.apply_symm_apply] at hdeg
      exact hdeg.symm.trans hp
    · intro p₁ _ p₂ _ h
      exact e.symm.injective h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply i⟩
      exact (normalReducedIndex_deg w i).trans hi
  rw [count_eq (-3), count_eq (-2), count_eq (-1), count_eq 0]
  decide

/-- Exact degree multiplicities `(0, 3, 3, 1)` on the 7-term once-reduced complex. -/
theorem positiveOnceReduced_degree_counts (w : Bool) :
    (Finset.univ.filter (fun p => (positiveOnceReduced (P := P) (k := k) w).deg p = -3)).card =
        0 ∧
      (Finset.univ.filter (fun p => (positiveOnceReduced (P := P) (k := k) w).deg p = -2)).card =
        3 ∧
      (Finset.univ.filter (fun p => (positiveOnceReduced (P := P) (k := k) w).deg p = -1)).card =
        3 ∧
      (Finset.univ.filter (fun p => (positiveOnceReduced (P := P) (k := k) w).deg p = 0)).card =
        1 := by
  classical
  have count_eq : ∀ d : ℤ,
      (Finset.univ.filter (fun p => (positiveOnceReduced (P := P) (k := k) w).deg p = d)).card =
        (Finset.univ.filter (fun p =>
          (positiveReducedComplex (P := P) (k := k) w).deg p = d)).card +
          (if d = -2 then 1 else 0) + (if d = -1 then 1 else 0) := by
    intro d
    let s := positiveReducedSource (P := P) (k := k) w
    let t := positiveReducedTarget (P := P) (k := k) w
    have hst : s ≠ t := positiveReducedSource_ne_target w
    let F := Finset.univ.filter (fun p => (positiveOnceReduced (P := P) (k := k) w).deg p = d)
    let F' := F.filter (fun p => p ≠ s ∧ p ≠ t)
    have hsub :
        (Finset.univ.filter (fun p =>
          (positiveReducedComplex (P := P) (k := k) w).deg p = d)).card = F'.card := by
      refine Finset.card_bij (fun p _ => p.val) ?_ ?_ ?_
      · intro p hp
        simp only [F', F, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp, p.property⟩
      · intro p₁ _ p₂ _ h
        exact Subtype.ext h
      · intro p hp
        simp only [F', F, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨p, hp.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.1⟩, rfl⟩
    rw [hsub]
    have hsplit : F.card = F'.card + (F.filter (fun p => p = s ∨ p = t)).card := by
      have hu : F = F' ∪ F.filter (fun p => p = s ∨ p = t) := by
        ext p
        simp only [F', Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint F' (F.filter (fun p => p = s ∨ p = t)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [F', Finset.mem_filter] at hp1 hp2
        tauto
      conv_lhs => rw [hu]
      exact Finset.card_union_of_disjoint hdisj
    have hor : (F.filter (fun p => p = s ∨ p = t)).card =
        (if d = -2 then 1 else 0) + (if d = -1 then 1 else 0) := by
      have hds : (positiveOnceReduced (P := P) (k := k) w).deg s = -2 :=
        positiveReducedSource_deg w
      have hdt : (positiveOnceReduced (P := P) (k := k) w).deg t = -1 :=
        positiveReducedTarget_deg w
      have hu : F.filter (fun p => p = s ∨ p = t) =
          F.filter (fun p => p = s) ∪ F.filter (fun p => p = t) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter]
        tauto
      have hdisj : Disjoint (F.filter (fun p => p = s)) (F.filter (fun p => p = t)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_filter] at hp1 hp2
        exact hst (hp1.2.symm.trans hp2.2)
      rw [hu, Finset.card_union_of_disjoint hdisj]
      have hs_card : (F.filter (fun p => p = s)).card = if d = -2 then 1 else 0 := by
        rw [Finset.filter_eq' F s]
        by_cases hd : d = -2
        · have hmem : s ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hds.trans hd.symm⟩
          simp [hd, hmem]
        · have hmem : s ∉ F := fun h => hd ((Finset.mem_filter.mp h).2.symm.trans hds)
          simp [hd, hmem]
      have ht_card : (F.filter (fun p => p = t)).card = if d = -1 then 1 else 0 := by
        rw [Finset.filter_eq' F t]
        by_cases hd : d = -1
        · have hmem : t ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdt.trans hd.symm⟩
          simp [hd, hmem]
        · have hmem : t ∉ F := fun h => hd ((Finset.mem_filter.mp h).2.symm.trans hdt)
          simp [hd, hmem]
      rw [hs_card, ht_card]
    change F.card = _
    omega
  obtain ⟨h3, h2, h1, h0⟩ := positiveReducedComplex_degree_counts (P := P) (k := k) w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [count_eq (-3), h3]; decide
  · rw [count_eq (-2), h2]; decide
  · rw [count_eq (-1), h1]; decide
  · rw [count_eq 0, h0]; decide

/-- Exact cardinality descent `8 → 9 → 7 → 5` across delooping and the two Gaussian pivots. -/
theorem positive_cardinality_descent (w : Bool) :
    Fintype.card (word (P := P) (k := k) w true).complex.X.ι = 8 ∧
    Fintype.card (deloopedComplex (P := P) (k := k) w true).X.ι = 9 ∧
    Fintype.card (positiveOnceReduced (P := P) (k := k) w).X.ι = 7 ∧
    Fintype.card (positiveReducedComplex (P := P) (k := k) w).X.ι = 5 :=
  ⟨positive_cube_card w, delooped_card w true,
    positiveOnceReduced_card w, positiveReducedComplex_card w⟩

/-- Bundled two-step signed Gaussian pivot and five-summand reduction theorem
(`ThreePivots`, `ThreeSecondPivot`, `ThreeCancellation`). -/
structure PositiveTwoStepReductionPackage (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- First signed Gaussian pivot isomorphism (`000 ≅ 010[true]`). -/
  firstPivotIso : ∀ w : Bool,
    (word (P := P) (k := k) w true).complex.X.X (vertex w true false false false) ≅
      (⟨Fin 3, smoothing w true, -2⟩ : FoamCat P k (Fin 3)).shiftBy (-1)
  /-- Second signed Gaussian pivot isomorphism (`010[false] ≅ 011`). -/
  secondPivotIso : ∀ w : Bool,
    (⟨Fin 3, smoothing w true, -2⟩ : FoamCat P k (Fin 3)).shiftBy 1 ≅
      (word (P := P) (k := k) w true).complex.X.X (vertex w true false true true)
  /-- First pivot matrix entry formula. -/
  firstPivotMatrix : ∀ (w : Bool) (σ : Arcs → Bool) (τ : Fin 3 → Bool),
    positiveFirstMatrix (P := P) (k := k) w σ τ = -Web.chi (σ = firstExpand w τ)
  /-- Second pivot matrix entry formula. -/
  secondPivotMatrix : ∀ (w : Bool) (σ : Fin 3 → Bool) (τ : Arcs → Bool),
    positiveSecondMatrix (P := P) (k := k) w σ τ = -Web.chi (τ = secondExpand w σ)
  /-- The second pivot entry is unaffected by the first Schur correction. -/
  secondPivotUnchanged : ∀ w : Bool,
    (positiveOnceReduced (P := P) (k := k) w).d
      (positiveReducedSource w) (positiveReducedTarget w) =
      (positiveSecondExpandedIso w).hom
  /-- Exact cardinality descent `8 → 9 → 7 → 5`. -/
  cardinalityDescent : ∀ w : Bool,
    Fintype.card (word (P := P) (k := k) w true).complex.X.ι = 8 ∧
    Fintype.card (deloopedComplex (P := P) (k := k) w true).X.ι = 9 ∧
    Fintype.card (positiveOnceReduced (P := P) (k := k) w).X.ι = 7 ∧
    Fintype.card (positiveReducedComplex (P := P) (k := k) w).X.ι = 5
  /-- Exact `(0, 3, 3, 1)` degree multiplicities after the first pivot. -/
  onceReducedDegCounts : ∀ w : Bool,
    (Finset.univ.filter (fun p => (positiveOnceReduced (P := P) (k := k) w).deg p = -3)).card =
        0 ∧
      (Finset.univ.filter (fun p => (positiveOnceReduced (P := P) (k := k) w).deg p = -2)).card =
        3 ∧
      (Finset.univ.filter (fun p => (positiveOnceReduced (P := P) (k := k) w).deg p = -1)).card =
        3 ∧
      (Finset.univ.filter (fun p => (positiveOnceReduced (P := P) (k := k) w).deg p = 0)).card = 1
  /-- Exact `(0, 2, 2, 1)` degree multiplicities after both pivots. -/
  reducedDegCounts : ∀ w : Bool,
    (Finset.univ.filter (fun p => (positiveReducedComplex (P := P) (k := k) w).deg p = -3)).card =
        0 ∧
      (Finset.univ.filter (fun p => (positiveReducedComplex (P := P) (k := k) w).deg p = -2)).card =
        2 ∧
      (Finset.univ.filter (fun p => (positiveReducedComplex (P := P) (k := k) w).deg p = -1)).card =
        2 ∧
      (Finset.univ.filter (fun p => (positiveReducedComplex (P := P) (k := k) w).deg p = 0)).card =
        1
  /-- Full two-step homotopy equivalence from each 8-vertex cube to its 5-term reduction. -/
  reductionEquiv : ∀ w : Bool,
    Cx.HEquiv (word (P := P) (k := k) w true).complex (positiveReducedComplex w)
  /-- Strict deformation-retract identity `inv ≫ hom = 𝟙` on the 5-term reduced complex. -/
  strictRetract : ∀ w : Bool,
    (positiveReductionEquiv (P := P) (k := k) w).inv ≫ (positiveReductionEquiv w).hom =
      𝟙 (positiveReducedComplex w)
  /-- Strict idempotency of the induced projector on each 8-vertex braid cube. -/
  projectorIdempotent : ∀ w : Bool,
    ((positiveReductionEquiv (P := P) (k := k) w).hom ≫ (positiveReductionEquiv w).inv) ≫
      ((positiveReductionEquiv w).hom ≫ (positiveReductionEquiv w).inv) =
      (positiveReductionEquiv w).hom ≫ (positiveReductionEquiv w).inv
  /-- Entrywise twice-corrected Schur differential formula. -/
  reducedDiff : ∀ (w : Bool) (i j : (positiveReducedComplex (P := P) (k := k) w).X.ι),
    (positiveReducedComplex w).d i j =
      (positiveOnceReduced w).d i.val j.val -
        (positiveOnceReduced w).d i.val (positiveReducedTarget w) ≫
          (positiveSecondExpandedIso w).inv ≫
            (positiveOnceReduced w).d (positiveReducedSource w) j.val

/-- Canonical instance of the two-step signed Gaussian reduction package. -/
def positiveTwoStepReductionPackage : PositiveTwoStepReductionPackage P k where
  firstPivotIso := positiveFirstPivotIso
  secondPivotIso := positiveSecondPivotIso
  firstPivotMatrix := positiveFirstMatrix_eq_neg_chi
  secondPivotMatrix := positiveSecondMatrix_eq_neg_chi
  secondPivotUnchanged := positiveReduced_entry
  cardinalityDescent := positive_cardinality_descent
  onceReducedDegCounts := positiveOnceReduced_degree_counts
  reducedDegCounts := positiveReducedComplex_degree_counts
  reductionEquiv := positiveReductionEquiv
  strictRetract := positiveReductionEquiv_retract
  projectorIdempotent := positiveReduction_projector_idempotent
  reducedDiff := positiveReducedComplex_d

end TwoStepGaussianReduction

/-! ## Section 3: Ordinary & Schur-Complement Entry Identification -/

section DifferentialComparison

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The closed-form diagonal boundary-colour coefficient table for all 25 entries of the
common 5-term positive reduced differential (independent of the braid word `σ₁σ₂σ₁` vs `σ₂σ₁σ₂`).
The six nonzero entries are `(0,2)`, `(0,3)`, `(1,2)`, `(1,3)`, `(2,4)`, and `(3,4)`. -/
def commonReducedCoeff (P : Pigments R) (i j : Fin 5) (σ : Fin 3 → Bool) : R :=
  match i.val, j.val with
  | 0, 2 => Web.chi (σ 0 = σ 1) * (P.r (σ 0) : R)
  | 0, 3 => -(Web.chi (σ 1 = σ 2) * (P.r (σ 1) : R))
  | 1, 2 => -(Web.chi (σ 0 = σ 2) * (P.r (σ 0) : R))
  | 1, 3 => Web.chi (σ 0 = σ 1) * (P.r (σ 0) : R)
  | 2, 4 => Web.chi (σ 1 = σ 2) * (P.r (σ 1) : R)
  | 3, 4 => Web.chi (σ 0 = σ 2) * (P.r (σ 0) : R)
  | _, _ => 0

/-- The `0 → 3` entry on the left word comes purely from the negative Schur corner zigzag. -/
theorem normalReduced_03_left_coeff (σ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) true 0 3).val σ σ =
      -(Web.chi (σ 1 = σ 2) * (P.r (σ 1) : R)) := by
  rw [normalReducedDifferential_unfold]
  have hz : (word (P := P) (k := k) true true).complex.d (normalVertex true 0)
      (normalVertex true 3) = 0 := positiveCube_zero_001110 true
  simp only [hz, zero_sub, Preadditive.comp_neg, Preadditive.neg_comp,
    FoamCat.neg_val, Matrix.neg_apply]
  exact congrArg (fun x : R => -x) (positiveLeftSchurCorner_coefficient (P := P) (k := k) σ)

/-- The `0 → 3` entry has the exact `-(1,2)`-saddle coefficient on both positive braid words. -/
theorem normalReduced_03_coeff (w : Bool) (σ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) w 0 3).val σ σ =
      -(Web.chi (σ 1 = σ 2) * (P.r (σ 1) : R)) := by
  cases w
  · rw [← normalReduced_compare03 (P := P) (k := k)]
    exact normalReduced_03_left_coeff σ
  · exact normalReduced_03_left_coeff σ

/-- The `1 → 2` entry on the right word comes purely from the negative Schur corner zigzag. -/
theorem normalReduced_12_right_coeff (σ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) false 1 2).val σ σ =
      -(Web.chi (σ 0 = σ 2) * (P.r (σ 0) : R)) := by
  rw [normalReducedDifferential_unfold]
  have hz : (word (P := P) (k := k) false true).complex.d (normalVertex false 1)
      (normalVertex false 2) = 0 := positiveCube_zero_001110 false
  simp only [hz, zero_sub, Preadditive.comp_neg, Preadditive.neg_comp,
    FoamCat.neg_val, Matrix.neg_apply]
  exact congrArg (fun x : R => -x) (positiveRightSchurCorner_coefficient (P := P) (k := k) σ)

/-- The `1 → 2` entry has the exact `-(0,2)`-saddle coefficient on both positive braid words. -/
theorem normalReduced_12_coeff (w : Bool) (σ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) w 1 2).val σ σ =
      -(Web.chi (σ 0 = σ 2) * (P.r (σ 0) : R)) := by
  cases w
  · exact normalReduced_12_right_coeff σ
  · rw [normalReduced_compare12 (P := P) (k := k)]
    exact normalReduced_12_right_coeff σ

/-- On the diagonal `σ 0 = σ 1`, `P.r (σ 1)` equals `P.r (σ 0)`, aligning `1 → 3` with `0 → 2`. -/
theorem normalReduced_13_coeff_aligned (w : Bool) (σ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) w 1 3).val σ σ =
      Web.chi (σ 0 = σ 1) * (P.r (σ 0) : R) := by
  rw [normalReduced_13_coefficient w σ]
  by_cases h : σ 0 = σ 1 <;> simp [Web.chi, h]

/-- Exact characterization of the six supported edge positions in `Fin 5 × Fin 5`. -/
theorem normalEdge_iff (i j : Fin 5) :
    normalEdge i j ↔
      (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
      (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Exactly 6 of the 25 matrix positions satisfy `normalEdge`. -/
theorem normalEdge_card :
    (Finset.univ.filter (fun p : Fin 5 × Fin 5 => normalEdge p.1 p.2)).card = 6 := by
  decide

omit [Invertible (2 : R)] in
/-- The closed-form coefficient table vanishes outside `normalEdge`. -/
theorem commonReducedCoeff_of_not_edge (i j : Fin 5) (h : ¬normalEdge i j) (σ : Fin 3 → Bool) :
    commonReducedCoeff P i j σ = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact (h (by decide)).elim | rfl

/-- **Master Entrywise Formula:** every matrix entry `(σ, τ)` of `normalReducedDifferential w i j`
for all `w : Bool`, `i j : Fin 5`, and `σ τ : Fin 3 → Bool` is strictly diagonal in boundary
colourings and equals the word-independent closed-form table `commonReducedCoeff P i j σ`. -/
theorem normalReducedDifferential_val_eq (w : Bool) (i j : Fin 5) (σ τ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) w i j).val σ τ =
      Web.chi (σ = τ) * commonReducedCoeff P i j σ := by
  by_cases hστ : σ = τ
  · subst hστ
    rw [Web.chi_pos rfl, one_mul]
    by_cases he : normalEdge i j
    · rcases (normalEdge_iff i j).mp he with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact normalReduced_02_coefficient w σ
      · exact normalReduced_03_coeff w σ
      · exact normalReduced_12_coeff w σ
      · exact normalReduced_13_coeff_aligned w σ
      · exact normalReduced_24_coefficient w σ
      · exact normalReduced_34_coefficient w σ
    · rw [normalReducedDifferential_zero w i j he, commonReducedCoeff_of_not_edge i j he σ]
      rfl
  · rw [normalHom_offDiagonal _ σ τ hστ, Web.chi_neg hστ, zero_mul]

omit [Invertible (2 : R)] in
/-- Exact antipodal and parallel symmetries among the six closed-form differential entries. -/
theorem commonReducedCoeff_symmetries (σ : Fin 3 → Bool) :
    commonReducedCoeff P 0 2 σ = commonReducedCoeff P 1 3 σ ∧
    commonReducedCoeff P 0 3 σ = -commonReducedCoeff P 2 4 σ ∧
    commonReducedCoeff P 1 2 σ = -commonReducedCoeff P 3 4 σ := by
  refine ⟨rfl, rfl, rfl⟩

/-- **Left/Right Schur-Ordinary Duality:** on the left word `σ₁σ₂σ₁`, `(0,3)` is purely a
Schur correction (zero direct cube edge) whereas `(1,2)` is purely an ordinary cube edge; on the
right word `σ₂σ₁σ₂`, the roles of `(0,3)` and `(1,2)` are reversed, while the remaining four
supported entries `(0,2)`, `(1,3)`, `(2,4)`, `(3,4)` are Schur-free on both words. -/
theorem positive_schur_ordinary_duality :
    ((word (P := P) (k := k) true true).complex.d (normalVertex true 0) (normalVertex true 3) =
        0) ∧
      ((word (P := P) (k := k) false true).complex.d (normalVertex false 1) (normalVertex false 2) =
        0) ∧
      ((word (P := P) (k := k) true true).complex.d (normalVertex true 1)
          (vertex true true false true true) = 0) ∧
      ((word (P := P) (k := k) false true).complex.d (normalVertex false 0)
          (vertex false true false true true) = 0) ∧
      (∀ w : Bool,
        normalReducedDifferential (P := P) (k := k) w 0 2 =
          (normalVertexCylinder w 0).hom ≫
            (word w true).complex.d (normalVertex w 0) (normalVertex w 2) ≫
            (normalVertexCylinder w 2).inv) ∧
      (∀ w : Bool,
        normalReducedDifferential (P := P) (k := k) w 1 3 =
          (normalVertexCylinder w 1).hom ≫
            (word w true).complex.d (normalVertex w 1) (normalVertex w 3) ≫
            (normalVertexCylinder w 3).inv) ∧
      (∀ w : Bool,
        normalReducedDifferential (P := P) (k := k) w 2 4 =
          (normalVertexCylinder w 2).hom ≫
            (word w true).complex.d (normalVertex w 2) (normalVertex w 4) ≫
            (normalVertexCylinder w 4).inv) ∧
      (∀ w : Bool,
        normalReducedDifferential (P := P) (k := k) w 3 4 =
          (normalVertexCylinder w 3).hom ≫
            (word w true).complex.d (normalVertex w 3) (normalVertex w 4) ≫
            (normalVertexCylinder w 4).inv) :=
  ⟨positiveCube_zero_001110 true,
   positiveCube_zero_001110 false,
   positiveCube_zero_100011 true,
   positiveCube_zero_100011 false,
   normalReduced_02_plain,
   normalReduced_13_plain,
   fun w => normalReducedDifferential_tail w 2 4 (by decide),
   fun w => normalReducedDifferential_tail w 3 4 (by decide)⟩

omit [Invertible (2 : R)] in
/-- Direct algebraic verification of the `d² = 0` coefficient cancellation at `(0, 4)`:
the paths `0 → 2 → 4` and `0 → 3 → 4` contribute opposite `σ 0 = σ 1 = σ 2` saddle squares. -/
theorem commonReducedCoeff_square_04 (σ : Fin 3 → Bool) :
    commonReducedCoeff P 0 2 σ * commonReducedCoeff P 2 4 σ +
      commonReducedCoeff P 0 3 σ * commonReducedCoeff P 3 4 σ = 0 := by
  simp only [commonReducedCoeff]
  by_cases h01 : σ 0 = σ 1 <;> by_cases h12 : σ 1 = σ 2
  · simp [Web.chi, h01, h12, mul_comm]
  · simp [Web.chi, h01, h12]
  · have h02 : σ 0 ≠ σ 2 := fun h => h01 (h.trans h12.symm)
    simp [Web.chi, h12, h02]
  · simp [Web.chi, h01, h12]

omit [Invertible (2 : R)] in
/-- Direct algebraic verification of the `d² = 0` coefficient cancellation at `(1, 4)`:
the paths `1 → 2 → 4` and `1 → 3 → 4` contribute opposite `σ 0 = σ 1 = σ 2` saddle squares. -/
theorem commonReducedCoeff_square_14 (σ : Fin 3 → Bool) :
    commonReducedCoeff P 1 2 σ * commonReducedCoeff P 2 4 σ +
      commonReducedCoeff P 1 3 σ * commonReducedCoeff P 3 4 σ = 0 := by
  simp only [commonReducedCoeff]
  by_cases h01 : σ 0 = σ 1 <;> by_cases h12 : σ 1 = σ 2
  · simp [Web.chi, h01, h12, mul_comm]
  · simp [Web.chi, h01, h12]
  · have h02 : σ 0 ≠ σ 2 := fun h => h01 (h.trans h12.symm)
    simp [Web.chi, h12, h02]
  · simp [Web.chi, h01, h12]

/-- Explicit 2-term foam square cancellation `d_{02} ≫ d_{24} + d_{03} ≫ d_{34} = 0`
in the common matching coordinates on either positive braid word. -/
theorem normalReducedDifferential_square_04 (w : Bool) :
    normalReducedDifferential (P := P) (k := k) w 0 2 ≫
        normalReducedDifferential w 2 4 +
      normalReducedDifferential w 0 3 ≫
        normalReducedDifferential w 3 4 = 0 := by
  apply normalHom_ext
  intro σ
  simp only [FoamCat.add_val, Matrix.add_apply, FoamCat.zero_val, Matrix.zero_apply,
    normalHom_comp_diag, normalReducedDifferential_val_eq, eq_self, Web.chi_pos trivial, one_mul]
  exact commonReducedCoeff_square_04 (P := P) σ

/-- Explicit 2-term foam square cancellation `d_{12} ≫ d_{24} + d_{13} ≫ d_{34} = 0`
in the common matching coordinates on either positive braid word. -/
theorem normalReducedDifferential_square_14 (w : Bool) :
    normalReducedDifferential (P := P) (k := k) w 1 2 ≫
        normalReducedDifferential w 2 4 +
      normalReducedDifferential w 1 3 ≫
        normalReducedDifferential w 3 4 = 0 := by
  apply normalHom_ext
  intro σ
  simp only [FoamCat.add_val, Matrix.add_apply, FoamCat.zero_val, Matrix.zero_apply,
    normalHom_comp_diag, normalReducedDifferential_val_eq, eq_self, Web.chi_pos trivial, one_mul]
  exact commonReducedCoeff_square_14 (P := P) σ

/-- Complete square-zero identity `∑_j d_{ij} ≫ d_{jl} = 0` in common matching coordinates. -/
theorem normalReducedDifferential_comp_sum_zero (w : Bool) (i l : Fin 5) :
    (∑ j : Fin 5,
      normalReducedDifferential (P := P) (k := k) w i j ≫
        normalReducedDifferential w j l) = 0 := by
  let d : ∀ a b : Fin 5,
      (positiveReducedComplex (P := P) (k := k) w).X.X (normalReducedIndex w a) ⟶
        (positiveReducedComplex w).X.X (normalReducedIndex w b) :=
    fun a b => (positiveReducedComplex w).d (normalReducedIndex w a) (normalReducedIndex w b)
  have hcomp :
      (∑ j : Fin 5,
        normalReducedDifferential (P := P) (k := k) w i j ≫
          normalReducedDifferential w j l) =
        (normalReducedCylinder w i).hom ≫
          ((∑ j : Fin 5, d i j ≫ d j l) ≫ (normalReducedCylinder w l).inv) := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [d, normalReducedDifferential, Category.assoc]
  rw [hcomp]
  have hz : (∑ j : Fin 5, d i j ≫ d j l) = 0 :=
    Cx.reindex_square_zero (positiveReducedComplex w) (Fin 5) (positiveReducedCoordinates w) i l
  rw [hz, Limits.zero_comp, Limits.comp_zero]

/-- Degree-`+1` support property of `normalReducedDifferential`: every nonzero entry raises
`normalDegree` by exactly `+1`. -/
theorem normalReducedDifferential_deg (w : Bool) (i j : Fin 5)
    (h : normalReducedDifferential (P := P) (k := k) w i j ≠ 0) :
    normalDegree j = normalDegree i + 1 := by
  refine (normalDegree_edge i j).mpr ?_
  by_contra hne
  exact h (normalReducedDifferential_zero w i j hne)

/-- **Canonical Word-Independent Five-Term Positive Matching Complex:**
the five bare three-arc crossingless matchings `normalWeb i` in degrees `[-2, -2, -1, -1, 0]`
equipped with the common reduced differential `normalReducedDifferential true` (which agrees
entrywise with `normalReducedDifferential false` and with `commonReducedCoeff`). -/
def canonicalPositiveReducedComplex : Cx (FoamCat P k (Fin 3)) where
  X := ⟨Fin 5, fun i => ⟨Fin 3, normalWeb i, normalDegree i⟩⟩
  deg := normalDegree
  d := normalReducedDifferential (P := P) (k := k) true
  d_deg := normalReducedDifferential_deg true
  d_comp_d := Mat_.hom_ext _ _ (fun i l => normalReducedDifferential_comp_sum_zero true i l)

/-- The canonical 5-term matching complex has exactly five summands. -/
theorem canonicalPositiveReducedComplex_card :
    Fintype.card (canonicalPositiveReducedComplex (P := P) (k := k)).X.ι = 5 :=
  Fintype.card_fin 5

/-- The differential of `canonicalPositiveReducedComplex` equals `normalReducedDifferential w`
for BOTH positive braid words `w = true` and `w = false`. -/
theorem canonicalPositiveReducedComplex_d_eq (w : Bool) (i j : Fin 5) :
    (canonicalPositiveReducedComplex (P := P) (k := k)).d i j =
      normalReducedDifferential w i j := by
  cases w
  · exact normalReducedDifferential_eq i j
  · rfl

/-- The differential of `canonicalPositiveReducedComplex` has the closed-form matrix entries
`Web.chi (σ = τ) * commonReducedCoeff P i j σ`. -/
theorem canonicalPositiveReducedComplex_d_val (i j : Fin 5) (σ τ : Fin 3 → Bool) :
    ((canonicalPositiveReducedComplex (P := P) (k := k)).d i j).val σ τ =
      Web.chi (σ = τ) * commonReducedCoeff P i j σ :=
  normalReducedDifferential_val_eq true i j σ τ

/-- Explicit chain isomorphism from the reindexed 5-term reduction `positiveCoordinatesComplex w`
to the canonical word-independent matching complex `canonicalPositiveReducedComplex`. -/
def positiveCoordinatesToCanonicalIso (w : Bool) :
    positiveCoordinatesComplex (P := P) (k := k) w ≅ canonicalPositiveReducedComplex :=
  Cx.coordinateIso _ _ (Equiv.refl (Fin 5))
    (fun i => (normalReducedCylinder w i).symm)
    (fun i => (normalReducedIndex_deg w i).symm)
    (fun i j => by
      change (positiveReducedComplex w).d (normalReducedIndex w i) (normalReducedIndex w j) ≫
          (normalReducedCylinder w j).inv =
        (normalReducedCylinder w i).inv ≫
          (canonicalPositiveReducedComplex (P := P) (k := k)).d i j
      rw [canonicalPositiveReducedComplex_d_eq w i j]
      simp [normalReducedDifferential])

/-- Explicit chain isomorphism from each actual 5-term Gaussian reduction
`positiveReducedComplex w` to the canonical word-independent matching complex
`canonicalPositiveReducedComplex`. -/
def positiveReducedToCanonicalIso (w : Bool) :
    positiveReducedComplex (P := P) (k := k) w ≅ canonicalPositiveReducedComplex :=
  (Cx.reindexIso (positiveReducedComplex w) (Fin 5) (positiveReducedCoordinates w)).symm ≪≫
    positiveCoordinatesToCanonicalIso w

private theorem coordinateIso_eq_trans_symm {A : Type*} [Category A] [Preadditive A]
    {K L N : Cx A}
    (e : K.X.ι ≃ L.X.ι) (e₁ : K.X.ι ≃ N.X.ι) (e₂ : L.X.ι ≃ N.X.ι)
    (he : ∀ i, e₂ (e i) = e₁ i)
    (c : ∀ i, K.X.X i ≅ L.X.X (e i))
    (c₁ : ∀ i, K.X.X i ≅ N.X.X (e₁ i))
    (c₂ : ∀ j, L.X.X j ≅ N.X.X (e₂ j))
    (hc_iso : ∀ i, (c i).hom =
      (c₁ i).hom ≫ eqToHom (congrArg N.X.X (he i)).symm ≫ (c₂ (e i)).inv)
    (hd : ∀ i, L.deg (e i) = K.deg i)
    (hd₁ : ∀ i, N.deg (e₁ i) = K.deg i)
    (hd₂ : ∀ j, N.deg (e₂ j) = L.deg j)
    (hc : ∀ i j, K.d i j ≫ (c j).hom = (c i).hom ≫ L.d (e i) (e j))
    (hc₁ : ∀ i j, K.d i j ≫ (c₁ j).hom = (c₁ i).hom ≫ N.d (e₁ i) (e₁ j))
    (hc₂ : ∀ i j, L.d i j ≫ (c₂ j).hom = (c₂ i).hom ≫ N.d (e₂ i) (e₂ j)) :
    Cx.coordinateIso K L e c hd hc =
      Cx.coordinateIso K N e₁ c₁ hd₁ hc₁ ≪≫ (Cx.coordinateIso L N e₂ c₂ hd₂ hc₂).symm := by
  classical
  apply Iso.ext
  apply Cx.hom_ext
  apply Mat_.hom_ext
  intro i j
  change MatIndex.coordinateHom e c i j =
    (MatIndex.coordinateHom e₁ c₁ ≫ MatIndex.coordinateInv e₂ c₂) i j
  rw [MatIndex.coordinateHom_comp]
  unfold MatIndex.coordinateHom MatIndex.coordinateInv
  by_cases hij : e i = j
  · subst hij
    have h2 : e₂ (e i) = e₁ i := he i
    simp only [dite_true, h2, eqToHom_refl, Category.comp_id, hc_iso i]
  · have h2 : e₂ j ≠ e₁ i := fun h => hij (e₂.injective ((he i).trans h.symm))
    simp only [dite_eq_right hij, dite_eq_right h2, Limits.comp_zero]

/-- **Exact Canonical Factorization of `positiveCoordinatesIso`:** the cross-word coordinate
isomorphism factors strictly as left-to-canonical followed by canonical-to-right. -/
theorem positiveCoordinatesIso_eq_via_canonical :
    positiveCoordinatesIso (P := P) (k := k) =
      positiveCoordinatesToCanonicalIso true ≪≫ (positiveCoordinatesToCanonicalIso false).symm := by
  unfold positiveCoordinatesIso positiveCoordinatesToCanonicalIso
  refine coordinateIso_eq_trans_symm _ _ _ (fun _ => rfl) _ _ _ ?_ _ _ _ _ _ _
  intro i
  simp only [positiveCoordinatesCylinder, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    eqToHom_refl, Category.id_comp]
  rfl

/-- **Exact Canonical Factorization of `positiveReducedIso`:** the cross-word chain isomorphism
between `positiveReducedComplex true` and `positiveReducedComplex false` factors strictly through
`canonicalPositiveReducedComplex`. -/
theorem positiveReducedIso_eq_via_canonical :
    positiveReducedIso (P := P) (k := k) =
      positiveReducedToCanonicalIso true ≪≫ (positiveReducedToCanonicalIso false).symm := by
  apply Iso.ext
  apply Cx.hom_ext
  simp [positiveReducedIso, positiveReducedToCanonicalIso,
    positiveCoordinatesIso_eq_via_canonical]

/-- Bundled ordinary and Schur-complement entry identification package
(`ThreeChainComparison` through `ThreePositiveComparison`). -/
structure PositiveDifferentialComparisonPackage (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Single-Schur-complement expansion of every positive reduced entry. -/
  schurExpansion : ∀ (w : Bool) (i j : Fin 5),
    (positiveReducedComplex (P := P) (k := k) w).d
      (normalReducedIndex w i) (normalReducedIndex w j) =
      (deloopedComplex w true).d (normalExpandedIndex w i) (normalExpandedIndex w j) -
        (deloopedComplex w true).d (normalExpandedIndex w i) (positiveSecondTarget w) ≫
          (positiveSecondExpandedIso w).inv ≫
            (deloopedComplex w true).d (positiveSecondSource w) (normalExpandedIndex w j)
  /-- All 19 off-support entries vanish identically on both words. -/
  offSupportZero : ∀ (w : Bool) (i j : Fin 5), ¬normalEdge i j →
    normalReducedDifferential (P := P) (k := k) w i j = 0
  /-- Closed-form matrix entry identification across all 25 positions and all 8×8 colourings. -/
  entryFormula : ∀ (w : Bool) (i j : Fin 5) (σ τ : Fin 3 → Bool),
    (normalReducedDifferential (P := P) (k := k) w i j).val σ τ =
      Web.chi (σ = τ) * commonReducedCoeff P i j σ
  /-- Full entrywise equality of the positive reduced differentials across both braid words. -/
  crossWordEq : ∀ i j : Fin 5,
    normalReducedDifferential (P := P) (k := k) true i j =
      normalReducedDifferential false i j
  /-- Exact antipodal and parallel symmetries of the six supported entries. -/
  entrySymmetries : ∀ σ : Fin 3 → Bool,
    commonReducedCoeff P 0 2 σ = commonReducedCoeff P 1 3 σ ∧
    commonReducedCoeff P 0 3 σ = -commonReducedCoeff P 2 4 σ ∧
    commonReducedCoeff P 1 2 σ = -commonReducedCoeff P 3 4 σ
  /-- Left Schur corner zigzag coefficient (`0 → 3` on `σ₁σ₂σ₁`). -/
  leftSchurCorner : ∀ σ : Fin 3 → Bool,
    ((normalVertexCylinder (P := P) (k := k) true 0).hom ≫
      ((word true true).complex.d (vertex true true false false true)
        (vertex true true false true true) ≫
      (positiveSecondPivotIso true).inv ≫
      (circleVertexDelooping true true).inv false PUnit.unit ≫
      (word true true).complex.d (vertex true true false true false)
        (vertex true true true true false)) ≫
      (normalVertexCylinder true 3).inv).val σ σ =
      Web.chi (σ 1 = σ 2) * (P.r (σ 1) : R)
  /-- Right Schur corner zigzag coefficient (`1 → 2` on `σ₂σ₁σ₂`). -/
  rightSchurCorner : ∀ σ : Fin 3 → Bool,
    ((normalVertexCylinder (P := P) (k := k) false 1).hom ≫
      ((word false true).complex.d (vertex false true false false true)
        (vertex false true false true true) ≫
      (positiveSecondPivotIso false).inv ≫
      (circleVertexDelooping false true).inv false PUnit.unit ≫
      (word false true).complex.d (vertex false true false true false)
        (vertex false true true true false)) ≫
      (normalVertexCylinder false 2).inv).val σ σ =
      Web.chi (σ 0 = σ 2) * (P.r (σ 0) : R)
  /-- Explicit 2-term `d² = 0` square cancellations at `(0,4)` and `(1,4)`. -/
  squareCancellations : ∀ w : Bool,
    (normalReducedDifferential (P := P) (k := k) w 0 2 ≫
        normalReducedDifferential w 2 4 +
      normalReducedDifferential w 0 3 ≫
        normalReducedDifferential w 3 4 = 0) ∧
    (normalReducedDifferential (P := P) (k := k) w 1 2 ≫
        normalReducedDifferential w 2 4 +
      normalReducedDifferential w 1 3 ≫
        normalReducedDifferential w 3 4 = 0)
  /-- Canonical word-independent 5-term matching complex. -/
  canonicalComplex : Cx (FoamCat P k (Fin 3))
  /-- Explicit chain isomorphism from each 5-term reduction to the canonical complex. -/
  toCanonicalIso : ∀ w : Bool, positiveReducedComplex (P := P) (k := k) w ≅ canonicalComplex
  /-- Exact factorization `positiveReducedIso = toCanonical true ≪≫ (toCanonical false).symm`. -/
  reducedIsoFactorization :
    positiveReducedIso (P := P) (k := k) = toCanonicalIso true ≪≫ (toCanonicalIso false).symm

/-- Canonical instance of the positive differential comparison package. -/
def positiveDifferentialComparisonPackage : PositiveDifferentialComparisonPackage P k where
  schurExpansion := normalReduced_d_schur
  offSupportZero := normalReducedDifferential_zero
  entryFormula := normalReducedDifferential_val_eq
  crossWordEq := normalReducedDifferential_eq
  entrySymmetries := commonReducedCoeff_symmetries
  leftSchurCorner := positiveLeftSchurCorner_coefficient
  rightSchurCorner := positiveRightSchurCorner_coefficient
  squareCancellations w :=
    ⟨normalReducedDifferential_square_04 w, normalReducedDifferential_square_14 w⟩
  canonicalComplex := canonicalPositiveReducedComplex
  toCanonicalIso := positiveReducedToCanonicalIso
  reducedIsoFactorization := positiveReducedIso_eq_via_canonical

end DifferentialComparison

/-! ## Section 4: Explicit Positive R3 Homotopy Equivalence Package -/

section HomotopyEquivalencePackage

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Direct homotopy equivalence from each 8-vertex positive braid cube onto the canonical
word-independent 5-term matching complex `canonicalPositiveReducedComplex`. -/
def positiveToCanonicalEquiv (w : Bool) :
    Cx.HEquiv (word (P := P) (k := k) w true).complex canonicalPositiveReducedComplex :=
  (positiveReductionEquiv w).trans (Cx.HEquiv.ofIso (positiveReducedToCanonicalIso w))

/-- Each positive braid cube strictly deformation-retracts onto
`canonicalPositiveReducedComplex`. -/
theorem positiveToCanonicalEquiv_retract (w : Bool) :
    (positiveToCanonicalEquiv (P := P) (k := k) w).inv ≫ (positiveToCanonicalEquiv w).hom =
      𝟙 canonicalPositiveReducedComplex := by
  change ((positiveReducedToCanonicalIso w).inv ≫ (positiveReductionEquiv w).inv) ≫
      ((positiveReductionEquiv w).hom ≫ (positiveReducedToCanonicalIso w).hom) = _
  rw [Category.assoc, ← Category.assoc (positiveReductionEquiv w).inv,
    positiveReductionEquiv_retract, Category.id_comp, Iso.inv_hom_id]

/-- Exact factorization of `positiveHom` through `positiveReducedIso`. -/
theorem positiveHom_factorization :
    positiveHom (P := P) (k := k) =
      (positiveReductionEquiv true).hom ≫
        positiveReducedIso.hom ≫ (positiveReductionEquiv false).inv := rfl

/-- Exact factorization of `positiveInv` through `positiveReducedIso.inv`. -/
theorem positiveInv_factorization :
    positiveInv (P := P) (k := k) =
      (positiveReductionEquiv false).hom ≫
        positiveReducedIso.inv ≫ (positiveReductionEquiv true).inv := by
  simp [positiveInv, positiveEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Cx.HEquiv.symm,
    Category.assoc]

/-- Exact factorization of `positiveHom` through the canonical 5-term matching complex. -/
theorem positiveHom_eq_via_canonical :
    positiveHom (P := P) (k := k) =
      (positiveToCanonicalEquiv true).hom ≫ (positiveToCanonicalEquiv false).inv := by
  simp only [positiveHom_factorization, positiveReducedIso_eq_via_canonical, Iso.trans_hom,
    Iso.symm_hom, positiveToCanonicalEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Category.assoc]

/-- Exact factorization of `positiveInv` through the canonical 5-term matching complex. -/
theorem positiveInv_eq_via_canonical :
    positiveInv (P := P) (k := k) =
      (positiveToCanonicalEquiv false).hom ≫ (positiveToCanonicalEquiv true).inv := by
  simp only [positiveInv_factorization, positiveReducedIso_eq_via_canonical, Iso.trans_inv,
    Iso.symm_inv, positiveToCanonicalEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Category.assoc]

/-- Exact intertwining square on projections: `positiveHom` followed by the right reduction
projection equals the left reduction projection followed by `positiveReducedIso.hom`. -/
theorem positiveHom_comp_reduction_hom :
    positiveHom (P := P) (k := k) ≫ (positiveReductionEquiv false).hom =
      (positiveReductionEquiv true).hom ≫ positiveReducedIso.hom := by
  rw [positiveHom_factorization, Category.assoc, Category.assoc,
    positiveReductionEquiv_retract false, Category.comp_id]

/-- Exact intertwining square on projections for `positiveInv`. -/
theorem positiveInv_comp_reduction_hom :
    positiveInv (P := P) (k := k) ≫ (positiveReductionEquiv true).hom =
      (positiveReductionEquiv false).hom ≫ positiveReducedIso.inv := by
  rw [positiveInv_factorization, Category.assoc, Category.assoc,
    positiveReductionEquiv_retract true, Category.comp_id]

/-- Exact intertwining square on inclusions for `positiveHom`. -/
theorem reduction_inv_comp_positiveHom :
    (positiveReductionEquiv (P := P) (k := k) true).inv ≫ positiveHom =
      positiveReducedIso.hom ≫ (positiveReductionEquiv false).inv := by
  rw [positiveHom_factorization, ← Category.assoc,
    positiveReductionEquiv_retract true, Category.id_comp]

/-- Exact intertwining square on inclusions for `positiveInv`. -/
theorem reduction_inv_comp_positiveInv :
    (positiveReductionEquiv (P := P) (k := k) false).inv ≫ positiveInv =
      positiveReducedIso.inv ≫ (positiveReductionEquiv true).inv := by
  rw [positiveInv_factorization, ← Category.assoc,
    positiveReductionEquiv_retract false, Category.id_comp]

/-- Compressing `positiveHom` to the five-term reductions recovers `positiveReducedIso.hom`
on the nose. -/
theorem positiveHom_compressed_eq_reducedIso :
    (positiveReductionEquiv (P := P) (k := k) true).inv ≫
      positiveHom ≫ (positiveReductionEquiv false).hom =
      positiveReducedIso.hom := by
  rw [positiveHom_comp_reduction_hom, ← Category.assoc,
    positiveReductionEquiv_retract true, Category.id_comp]

/-- Compressing `positiveInv` to the five-term reductions recovers `positiveReducedIso.inv`
on the nose. -/
theorem positiveInv_compressed_eq_reducedIso_inv :
    (positiveReductionEquiv (P := P) (k := k) false).inv ≫
      positiveInv ≫ (positiveReductionEquiv true).hom =
      positiveReducedIso.inv := by
  rw [positiveInv_comp_reduction_hom, ← Category.assoc,
    positiveReductionEquiv_retract false, Category.id_comp]

/-- `positiveHom` intertwines the two canonical projections on the nose. -/
theorem positiveHom_canonical_intertwine :
    positiveHom (P := P) (k := k) ≫ (positiveToCanonicalEquiv false).hom =
      (positiveToCanonicalEquiv true).hom := by
  rw [positiveHom_eq_via_canonical, Category.assoc,
    positiveToCanonicalEquiv_retract false, Category.comp_id]

/-- `positiveInv` intertwines the two canonical projections on the nose. -/
theorem positiveInv_canonical_intertwine :
    positiveInv (P := P) (k := k) ≫ (positiveToCanonicalEquiv true).hom =
      (positiveToCanonicalEquiv false).hom := by
  rw [positiveInv_eq_via_canonical, Category.assoc,
    positiveToCanonicalEquiv_retract true, Category.comp_id]

/-- `positiveHom` intertwines the two canonical inclusions on the nose. -/
theorem canonical_inv_comp_positiveHom :
    (positiveToCanonicalEquiv (P := P) (k := k) true).inv ≫ positiveHom =
      (positiveToCanonicalEquiv false).inv := by
  rw [positiveHom_eq_via_canonical, ← Category.assoc,
    positiveToCanonicalEquiv_retract true, Category.id_comp]

/-- `positiveInv` intertwines the two canonical inclusions on the nose. -/
theorem canonical_inv_comp_positiveInv :
    (positiveToCanonicalEquiv (P := P) (k := k) false).inv ≫ positiveInv =
      (positiveToCanonicalEquiv true).inv := by
  rw [positiveInv_eq_via_canonical, ← Category.assoc,
    positiveToCanonicalEquiv_retract false, Category.id_comp]

/-- **Exact Round-Trip Identity (Left):** the round-trip chain map `positiveHom ≫ positiveInv`
on `(left true).complex` equals the Gaussian retraction projector `(positiveReductionEquiv true).hom
≫ (positiveReductionEquiv true).inv` on the nose. -/
theorem positiveHom_comp_inv_eq_projector :
    positiveHom (P := P) (k := k) ≫ positiveInv =
      (positiveReductionEquiv true).hom ≫ (positiveReductionEquiv true).inv := by
  rw [positiveHom_factorization, positiveInv_factorization]
  simp only [Category.assoc]
  rw [← Category.assoc (positiveReductionEquiv false).inv,
    positiveReductionEquiv_retract false, Category.id_comp,
    ← Category.assoc positiveReducedIso.hom, Iso.hom_inv_id, Category.id_comp]

/-- **Exact Round-Trip Identity (Right):** the round-trip chain map `positiveInv ≫ positiveHom`
on `(right true).complex` equals the Gaussian retraction projector
`(positiveReductionEquiv false).hom ≫ (positiveReductionEquiv false).inv` on the nose. -/
theorem positiveInv_comp_hom_eq_projector :
    positiveInv (P := P) (k := k) ≫ positiveHom =
      (positiveReductionEquiv false).hom ≫ (positiveReductionEquiv false).inv := by
  rw [positiveInv_factorization, positiveHom_factorization]
  simp only [Category.assoc]
  rw [← Category.assoc (positiveReductionEquiv true).inv,
    positiveReductionEquiv_retract true, Category.id_comp,
    ← Category.assoc positiveReducedIso.inv, Iso.inv_hom_id, Category.id_comp]

/-- Both round-trip chain maps `positiveHom ≫ positiveInv` and `positiveInv ≫ positiveHom` are
strictly idempotent endomorphisms of their respective 8-vertex braid cubes. -/
theorem positive_roundtrip_idempotent :
    (positiveHom (P := P) (k := k) ≫ positiveInv) ≫ (positiveHom ≫ positiveInv) =
        positiveHom ≫ positiveInv ∧
      (positiveInv (P := P) (k := k) ≫ positiveHom) ≫ (positiveInv ≫ positiveHom) =
        positiveInv ≫ positiveHom := by
  rw [positiveHom_comp_inv_eq_projector, positiveInv_comp_hom_eq_projector]
  exact ⟨positiveReduction_projector_idempotent true, positiveReduction_projector_idempotent false⟩

/-- **Strict von Neumann Regularity (Generalized Mutual Inverse Law):**
`positiveHom ≫ positiveInv ≫ positiveHom = positiveHom` and
`positiveInv ≫ positiveHom ≫ positiveInv = positiveInv` hold strictly as chain maps. -/
theorem positive_vonNeumann_regular :
    positiveHom (P := P) (k := k) ≫ positiveInv ≫ positiveHom = positiveHom ∧
      positiveInv (P := P) (k := k) ≫ positiveHom ≫ positiveInv = positiveInv := by
  constructor
  · rw [← Category.assoc, positiveHom_comp_inv_eq_projector, Category.assoc,
      reduction_inv_comp_positiveHom, ← positiveHom_factorization]
  · rw [← Category.assoc, positiveInv_comp_hom_eq_projector, Category.assoc,
      reduction_inv_comp_positiveInv, ← positiveInv_factorization]

/-- Lifted chain-homotopy equivalence directly between the two 9-summand delooped cubes. -/
def deloopedPositiveEquiv :
    Cx.HEquiv (deloopedComplex (P := P) (k := k) true true) (deloopedComplex false true) :=
  (Cx.HEquiv.ofIso (deloopIso true true).symm).trans
    (positiveEquiv.trans (Cx.HEquiv.ofIso (deloopIso false true)))

/-- Conjugating `deloopedPositiveEquiv` back by the delooping isomorphisms recovers
`positiveHom` and `positiveInv` on the nose. -/
theorem deloopedPositiveEquiv_conj :
    (deloopIso (P := P) (k := k) true true).hom ≫ deloopedPositiveEquiv.hom ≫
        (deloopIso false true).inv = positiveHom ∧
      (deloopIso (P := P) (k := k) false true).hom ≫ deloopedPositiveEquiv.inv ≫
        (deloopIso true true).inv = positiveInv := by
  constructor
  · change (deloopIso true true).hom ≫
        ((deloopIso true true).inv ≫ positiveHom ≫ (deloopIso false true).hom) ≫
        (deloopIso false true).inv = positiveHom
    simp [Category.assoc]
  · change (deloopIso false true).hom ≫
        (((deloopIso false true).inv ≫ positiveInv) ≫ (deloopIso true true).hom) ≫
        (deloopIso true true).inv = positiveInv
    simp [Category.assoc]

/-- Any additive functor `F : FoamCat P k (Fin 3) ⥤ B` maps `positiveEquiv` to a
chain-homotopy equivalence in `Cx B`. -/
def positiveEquivMap {B : Type*} [Category B] [Preadditive B]
    (F : FoamCat P k (Fin 3) ⥤ B) [F.Additive] :
    Cx.HEquiv ((Cx.map F).obj (left (P := P) (k := k) true).complex)
      ((Cx.map F).obj (right true).complex) :=
  positiveEquiv.map F

/-- Any additive functor `F` preserves the strict deformation retract onto the canonical
5-term matching complex, the canonical factorization, and strict von Neumann regularity. -/
theorem positiveEquivMap_coherence {B : Type*} [Category B] [Preadditive B]
    (F : FoamCat P k (Fin 3) ⥤ B) [F.Additive] :
    (∀ w : Bool,
      ((positiveToCanonicalEquiv (P := P) (k := k) w).map F).inv ≫
        ((positiveToCanonicalEquiv w).map F).hom =
        𝟙 ((Cx.map F).obj canonicalPositiveReducedComplex)) ∧
      ((positiveEquivMap (P := P) (k := k) F).hom =
        ((positiveToCanonicalEquiv true).map F).hom ≫
          ((positiveToCanonicalEquiv false).map F).inv) ∧
      ((positiveEquivMap (P := P) (k := k) F).hom ≫
          (positiveEquivMap F).inv ≫ (positiveEquivMap F).hom =
        (positiveEquivMap F).hom) := by
  refine ⟨fun w => ?_, ?_, ?_⟩
  · change (Cx.map F).map (positiveToCanonicalEquiv w).inv ≫
        (Cx.map F).map (positiveToCanonicalEquiv w).hom = _
    rw [← CategoryTheory.Functor.map_comp, positiveToCanonicalEquiv_retract w,
      CategoryTheory.Functor.map_id]
  · change (Cx.map F).map positiveHom =
        (Cx.map F).map (positiveToCanonicalEquiv true).hom ≫
          (Cx.map F).map (positiveToCanonicalEquiv false).inv
    rw [← CategoryTheory.Functor.map_comp, positiveHom_eq_via_canonical]
  · change (Cx.map F).map positiveHom ≫
        (Cx.map F).map positiveInv ≫ (Cx.map F).map positiveHom =
        (Cx.map F).map positiveHom
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      positive_vonNeumann_regular.1]

/-- The canonical retraction projector equals the five-term Gaussian retraction projector. -/
theorem positiveToCanonical_projector_eq (w : Bool) :
    (positiveToCanonicalEquiv (P := P) (k := k) w).hom ≫
      (positiveToCanonicalEquiv w).inv =
      (positiveReductionEquiv w).hom ≫ (positiveReductionEquiv w).inv := by
  change ((positiveReductionEquiv w).hom ≫ (positiveReducedToCanonicalIso w).hom) ≫
      ((positiveReducedToCanonicalIso w).inv ≫ (positiveReductionEquiv w).inv) = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Bundled explicit positive Reidemeister III chain-homotopy equivalence package
(`ThreePositiveMaps` unified with the delooping, retraction, and canonical-complex layers). -/
structure PositiveR3HomotopyEquivPackage (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Explicit chain-homotopy equivalence `(left true).complex ≃ (right true).complex`. -/
  equiv :
    Cx.HEquiv (left (P := P) (k := k) true).complex (right (P := P) (k := k) true).complex
  /-- Explicit chain isomorphism from each 5-term Gaussian reduction to the canonical complex. -/
  reducedToCanonical : ∀ w : Bool,
    positiveReducedComplex (P := P) (k := k) w ≅
      canonicalPositiveReducedComplex (P := P) (k := k)
  /-- Explicit chain isomorphism from each reindexed 5-term reduction to the canonical complex. -/
  coordinatesToCanonical : ∀ w : Bool,
    positiveCoordinatesComplex (P := P) (k := k) w ≅
      canonicalPositiveReducedComplex (P := P) (k := k)
  /-- Strict deformation retract from `(left true).complex` onto the canonical 5-term complex. -/
  leftToCanonical :
    Cx.HEquiv (left (P := P) (k := k) true).complex
      (canonicalPositiveReducedComplex (P := P) (k := k))
  /-- Strict deformation retract from `(right true).complex` onto the canonical 5-term complex. -/
  rightToCanonical :
    Cx.HEquiv (right (P := P) (k := k) true).complex
      (canonicalPositiveReducedComplex (P := P) (k := k))
  /-- Left inverse homotopy `equiv.hom ≫ equiv.inv ~ 𝟙`. -/
  homInvHomotopy :
    Cx.Homotopic (equiv.hom ≫ equiv.inv) (𝟙 (left (P := P) (k := k) true).complex)
  /-- Right inverse homotopy `equiv.inv ≫ equiv.hom ~ 𝟙`. -/
  invHomHomotopy :
    Cx.Homotopic (equiv.inv ≫ equiv.hom) (𝟙 (right (P := P) (k := k) true).complex)
  /-- Strict retraction identities onto `canonicalPositiveReducedComplex`. -/
  canonicalRetract :
    leftToCanonical.inv ≫ leftToCanonical.hom =
        𝟙 (canonicalPositiveReducedComplex (P := P) (k := k)) ∧
      rightToCanonical.inv ≫ rightToCanonical.hom =
        𝟙 (canonicalPositiveReducedComplex (P := P) (k := k))
  /-- Exact canonical factorization of `equiv.hom` and `equiv.inv`. -/
  canonicalFactorization :
    equiv.hom = leftToCanonical.hom ≫ rightToCanonical.inv ∧
      equiv.inv = rightToCanonical.hom ≫ leftToCanonical.inv
  /-- Exact round-trip identification with the canonical retraction projectors. -/
  roundtripProjectors :
    equiv.hom ≫ equiv.inv = leftToCanonical.hom ≫ leftToCanonical.inv ∧
      equiv.inv ≫ equiv.hom = rightToCanonical.hom ≫ rightToCanonical.inv
  /-- Strict idempotency of both round-trip maps. -/
  roundtripIdempotent :
    (equiv.hom ≫ equiv.inv) ≫ (equiv.hom ≫ equiv.inv) = equiv.hom ≫ equiv.inv ∧
      (equiv.inv ≫ equiv.hom) ≫ (equiv.inv ≫ equiv.hom) = equiv.inv ≫ equiv.hom
  /-- Strict von Neumann regularity of `(equiv.hom, equiv.inv)`. -/
  vonNeumannRegular :
    equiv.hom ≫ equiv.inv ≫ equiv.hom = equiv.hom ∧
      equiv.inv ≫ equiv.hom ≫ equiv.inv = equiv.inv
  /-- Lifted homotopy equivalence on the 9-summand delooped cubes. -/
  deloopedEquiv :
    Cx.HEquiv (deloopedComplex (P := P) (k := k) true true)
      (deloopedComplex (P := P) (k := k) false true)

/-- Canonical instance of the explicit positive Reidemeister III homotopy equivalence package. -/
def positiveR3HomotopyEquivPackage : PositiveR3HomotopyEquivPackage P k where
  equiv := positiveEquiv
  reducedToCanonical := positiveReducedToCanonicalIso
  coordinatesToCanonical := positiveCoordinatesToCanonicalIso
  leftToCanonical := positiveToCanonicalEquiv true
  rightToCanonical := positiveToCanonicalEquiv false
  homInvHomotopy := positive_hom_inv
  invHomHomotopy := positive_inv_hom
  canonicalRetract :=
    ⟨positiveToCanonicalEquiv_retract true, positiveToCanonicalEquiv_retract false⟩
  canonicalFactorization := ⟨positiveHom_eq_via_canonical, positiveInv_eq_via_canonical⟩
  roundtripProjectors :=
    ⟨positiveHom_comp_inv_eq_projector.trans (positiveToCanonical_projector_eq true).symm,
     positiveInv_comp_hom_eq_projector.trans (positiveToCanonical_projector_eq false).symm⟩
  roundtripIdempotent := positive_roundtrip_idempotent
  vonNeumannRegular := positive_vonNeumann_regular
  deloopedEquiv := deloopedPositiveEquiv

/-- The packaged `reducedToCanonical` isomorphisms recover `positiveReducedIso` on the nose. -/
theorem positiveR3HomotopyEquivPackage_reducedIso :
    (positiveR3HomotopyEquivPackage (P := P) (k := k)).reducedToCanonical true ≪≫
        ((positiveR3HomotopyEquivPackage (P := P) (k := k)).reducedToCanonical false).symm =
      positiveReducedIso :=
  positiveReducedIso_eq_via_canonical.symm

/-- The packaged `coordinatesToCanonical` chain isomorphisms recover `positiveCoordinatesIso`
on the nose. -/
theorem positiveR3HomotopyEquivPackage_coordinatesIso :
    (positiveR3HomotopyEquivPackage (P := P) (k := k)).coordinatesToCanonical true ≪≫
        ((positiveR3HomotopyEquivPackage (P := P) (k := k)).coordinatesToCanonical false).symm =
      positiveCoordinatesIso :=
  positiveCoordinatesIso_eq_via_canonical.symm

end HomotopyEquivalencePackage

/-! ## Section 5: Master Unifying Assembly Theorem -/

section MasterAssembly

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Top-level unified master assembly bridging all 15 pure leaf modules of the positive
Reidemeister III formalization (`ThreeBasic` through `ThreePositiveMaps`) together with
cross-package coherence laws. -/
structure PositiveReidemeisterThreeMaster (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Package 1: 8-vertex braid cubes, 9-summand delooping, and 5-term normal presentations. -/
  delooping : PositiveCubeDeloopingPackage P k
  /-- Package 2: Two-step signed Gaussian pivots and strict 5-summand deformation retracts. -/
  reduction : PositiveTwoStepReductionPackage P k
  /-- Package 3: Closed-form 5×5 differential identification and canonical 5-term complex. -/
  comparison : PositiveDifferentialComparisonPackage P k
  /-- Package 4: Explicit positive R3 chain-homotopy equivalence and algebraic coherence. -/
  homotopyEquiv : PositiveR3HomotopyEquivPackage P k
  /-- Cross-package coherence: `equiv.hom` and `equiv.inv` intertwine the canonical
  5-term projections and inclusions on the nose. -/
  canonicalIntertwine :
    homotopyEquiv.equiv.hom ≫ homotopyEquiv.rightToCanonical.hom =
        homotopyEquiv.leftToCanonical.hom ∧
      homotopyEquiv.equiv.inv ≫ homotopyEquiv.leftToCanonical.hom =
        homotopyEquiv.rightToCanonical.hom ∧
      homotopyEquiv.leftToCanonical.inv ≫ homotopyEquiv.equiv.hom =
        homotopyEquiv.rightToCanonical.inv ∧
      homotopyEquiv.rightToCanonical.inv ≫ homotopyEquiv.equiv.inv =
        homotopyEquiv.leftToCanonical.inv

/-- Canonical instance of the unified positive Reidemeister III master assembly. -/
def positiveReidemeisterThreeMaster : PositiveReidemeisterThreeMaster P k where
  delooping := positiveCubeDeloopingPackage
  reduction := positiveTwoStepReductionPackage
  comparison := positiveDifferentialComparisonPackage
  homotopyEquiv := positiveR3HomotopyEquivPackage
  canonicalIntertwine :=
    ⟨positiveHom_canonical_intertwine, positiveInv_canonical_intertwine,
      canonical_inv_comp_positiveHom, canonical_inv_comp_positiveInv⟩

/-- Cross-package compression coherence for `positiveReidemeisterThreeMaster`:
compressing `positiveHom` and `positiveInv` along the two-step Gaussian retractions recovers
`positiveReducedIso.hom` and `positiveReducedIso.inv` on the nose. -/
theorem positiveReidemeisterThreeMaster_compressionCoherence :
    (positiveReductionEquiv (P := P) (k := k) true).inv ≫
        (positiveReidemeisterThreeMaster (P := P) (k := k)).homotopyEquiv.equiv.hom ≫
        (positiveReductionEquiv false).hom = positiveReducedIso.hom ∧
      (positiveReductionEquiv (P := P) (k := k) false).inv ≫
        (positiveReidemeisterThreeMaster (P := P) (k := k)).homotopyEquiv.equiv.inv ≫
        (positiveReductionEquiv true).hom = positiveReducedIso.inv :=
  ⟨positiveHom_compressed_eq_reducedIso, positiveInv_compressed_eq_reducedIso_inv⟩

/-- **Positive Reidemeister III Master Theorem (Paper F, l.1272–1283):**
over any equivariant pigment ring `(R, P)` with `2` invertible and any base ring `k → R`:
1. Both positive braid cubes (`σ₁σ₂σ₁` and `σ₂σ₁σ₂`) undergo the exact cardinality descent
   `8 → 9 → 7 → 5` under circle delooping at `010` and two signed Gaussian pivots;
2. Both 8-vertex cubes strictly deformation-retract onto the canonical word-independent 5-term
   matching complex `canonicalPositiveReducedComplex`;
3. Every matrix entry `(σ, τ)` of all 25 reduced differential blocks on both braid words equals
   the closed-form diagonal boundary-colour formula `Web.chi (σ = τ) * commonReducedCoeff P i j σ`,
   hence the two 5-term reductions are strictly chain isomorphic;
4. The resulting explicit chain maps `positiveHom : (left true).complex ⟶ (right true).complex`
   and `positiveInv : (right true).complex ⟶ (left true).complex` factor strictly through
   `canonicalPositiveReducedComplex`, satisfy strict idempotency and von Neumann regularity,
   and form a chain-homotopy equivalence `(left true).complex ≃ (right true).complex`. -/
theorem positive_reidemeister_three_master_theorem :
    (∀ w : Bool,
      Fintype.card (word (P := P) (k := k) w true).complex.X.ι = 8 ∧
      Fintype.card (deloopedComplex (P := P) (k := k) w true).X.ι = 9 ∧
      Fintype.card (positiveOnceReduced (P := P) (k := k) w).X.ι = 7 ∧
      Fintype.card (positiveReducedComplex (P := P) (k := k) w).X.ι = 5) ∧
    (∀ w : Bool,
      (positiveToCanonicalEquiv (P := P) (k := k) w).inv ≫ (positiveToCanonicalEquiv w).hom =
        𝟙 canonicalPositiveReducedComplex) ∧
    (∀ (w : Bool) (i j : Fin 5) (σ τ : Fin 3 → Bool),
      (normalReducedDifferential (P := P) (k := k) w i j).val σ τ =
        Web.chi (σ = τ) * commonReducedCoeff P i j σ) ∧
    (∀ i j : Fin 5,
      normalReducedDifferential (P := P) (k := k) true i j =
        normalReducedDifferential false i j) ∧
    (positiveHom (P := P) (k := k) =
        (positiveToCanonicalEquiv true).hom ≫ (positiveToCanonicalEquiv false).inv ∧
      positiveInv (P := P) (k := k) =
        (positiveToCanonicalEquiv false).hom ≫ (positiveToCanonicalEquiv true).inv) ∧
    (positiveHom (P := P) (k := k) ≫ positiveInv ≫ positiveHom = positiveHom ∧
      positiveInv (P := P) (k := k) ≫ positiveHom ≫ positiveInv = positiveInv) ∧
    (Cx.Homotopic (positiveHom (P := P) (k := k) ≫ positiveInv) (𝟙 (left true).complex) ∧
      Cx.Homotopic (positiveInv (P := P) (k := k) ≫ positiveHom) (𝟙 (right true).complex)) :=
  ⟨positive_cardinality_descent,
   positiveToCanonicalEquiv_retract,
   normalReducedDifferential_val_eq,
   normalReducedDifferential_eq,
   ⟨positiveHom_eq_via_canonical, positiveInv_eq_via_canonical⟩,
   positive_vonNeumann_regular,
   ⟨positive_hom_inv, positive_inv_hom⟩⟩

/-- **Functorial Positive Reidemeister III Invariance:**
for every additive functor `F : FoamCat P k (Fin 3) ⥤ B` into any preadditive category `B`,
the induced chain maps `(Cx.map F).map positiveHom` and `(Cx.map F).map positiveInv` yield a
chain-homotopy equivalence between `(Cx.map F).obj (left true).complex` and
`(Cx.map F).obj (right true).complex`, strictly factoring through the canonical 5-term complex
`(Cx.map F).obj canonicalPositiveReducedComplex` and satisfying strict von Neumann regularity. -/
theorem positive_reidemeister_three_functorial_invariance {B : Type*} [Category B] [Preadditive B]
    (F : FoamCat P k (Fin 3) ⥤ B) [F.Additive] :
    Cx.Homotopic
        ((positiveEquivMap (P := P) (k := k) F).hom ≫ (positiveEquivMap F).inv)
        (𝟙 ((Cx.map F).obj (left true).complex)) ∧
      Cx.Homotopic
        ((positiveEquivMap (P := P) (k := k) F).inv ≫ (positiveEquivMap F).hom)
        (𝟙 ((Cx.map F).obj (right true).complex)) ∧
      ((positiveEquivMap (P := P) (k := k) F).hom =
        ((positiveToCanonicalEquiv true).map F).hom ≫
          ((positiveToCanonicalEquiv false).map F).inv) ∧
      ((positiveEquivMap (P := P) (k := k) F).hom ≫
          (positiveEquivMap F).inv ≫ (positiveEquivMap F).hom =
        (positiveEquivMap F).hom) :=
  ⟨(positiveEquivMap F).hom_inv,
   (positiveEquivMap F).inv_hom,
   (positiveEquivMap_coherence F).2.1,
   (positiveEquivMap_coherence F).2.2⟩

end MasterAssembly

end ExoticS4.Gl2.Tangle.Reidemeister.PositiveReidemeisterThreeAssembly
