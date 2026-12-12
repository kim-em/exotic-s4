/-
Unified Carter–Saito MM15 homotopy-foam, recut-cube, front-saddle comparison,
and dual reduced-cone assembly (Bar-Natan l.922–978, 1940–1945; Paper F l.1324–1354).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Cone
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15ConeDual
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Coordinates
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15CubeIso
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Differential
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15PlacedEntries
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Placement
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Recut
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15RecutEntries
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15SaddleComparison

/-!
# Unified MM15 Homotopy-Cone & Recut Assembly

Pure-library assembly unifying all eleven `Movie.MM15*` modules of the shaded `gl(2)`
tangle/movie layer into one complete Carter–Saito MM15 homotopy-foam, recut-cube,
front-saddle comparison, and dual reduced-cone interface
(Bar-Natan l.922–978, 1940–1945; Paper F l.1324–1354):

1. **Section 1 — MM15 Core Model, Lattice Coordinates & Strip Differential Package
   (`CoreCoordinateDifferentialPackage`)**:
   Bridges `MM15`, `MM15Coordinates`, and `MM15Differential`: identifies the two nonzero
   local homotopy foams (`first_block`, `lastBlock`, `lastBlock_cup`, `lastBlock_dotCup`)
   with the exact two-block support of `saddleHomotopyBlocks` (via `circleWeight`),
   establishes strong deformation retract (SDR) side conditions for both R2 contractions
   `beforeR2` and `afterR2`, proves homotopy annihilation under `afterProjectionBlocks`,
   builds the explicit reverse-direction MM15 homotopy, and equates `readPlacedBraidDifferential`
   and `readPlacedTurnbackDifferential` with `read` of the lattice differentials.
2. **Section 2 — MM15 Placement, Placed Entries, Recut & Recut Entries Package
   (`PlacementRecutEntriesPackage`)**:
   Bridges `MM15Placement`, `MM15PlacedEntries`, `MM15Recut`, and `MM15RecutEntries`:
   proves the complete circle census and pairwise commutativity/involutivity of all three
   strip surgeries, classifies all admissible colourings via `stripColour` and `stripInitial`
   (injectivity, boundary preservation, and surjectivity), proves unitarity and matrix-entry
   formulas for `stripStageCylinder`, `stripMatchingCylinder`, and `stripCircleCylinder`,
   and evaluates `placedSaddleEntry` and `placedDifferentialEntry` directly on encoded
   strip colourings.
3. **Section 3 — MM15 Cube Isomorphism & Front-Saddle Comparison Package
   (`CubeIsoSaddleComparisonPackage`)**:
   Bridges `MM15CubeIso` and `MM15SaddleComparison`: establishes off-boundary vanishing and
   the full 4-vertex evaluation table for `recutSaddleEntry`, constructs the placed
   through-swap isomorphism `placedThroughSwapIso` and actual placed R2 strong deformation
   retracts `placedBeforeR2` / `placedAfterR2`, and lifts `normalizedHomotopy` and
   `reducedConeMap_eq` directly onto the placed diagram complexes `throughDiagram` and
   `turnbackDiagram`.
4. **Section 4 — MM15 Reduced Cone & Cone Dual Package (`ReducedConeDualPackage`)**:
   Bridges `MM15Cone` and `MM15ConeDual` (with `MM15Coordinates`, `MM15CubeIso`, and
   `SignedEvaluator`): proves the exact duality and entrywise transposition dictionary
   between projection-side `reducedConeBefore`/`reducedConeAfter` and inclusion-side
   `figure7Before`/`figure7After`, establishes endpoint vanishing and crossing-order sign
   laws, dualizes the R2 contractions and MM15 homotopy, lifts Figure 7 directly to placed
   diagrams, and supplies canonical `SignedEvaluatorComparison` witnesses on both sides.
5. **Section 5 — Master MM15 Homotopy-Cone & Recut Unifying Assembly
   (`MM15HomotopyConeRecutSystem`, `MM15CompleteAssembly`)**:
   Unifies all eleven `Movie.MM15*` leaves under a two-sided polymorphic interface
   `MM15Side`, crossing-order comparison laws, bundled single-order and complete-order
   systems, and top-level master coherence theorems.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Movie.MM15HomotopyConeRecutAssembly

open CategoryTheory Equiv Web ReidemeisterThree
open ExoticS4.Spikes
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.Movie
open ExoticS4.Gl2.Tangle.MovieMove.MM15

/-! ### Section 1: MM15 Core Model, Lattice Coordinates & Strip Differential Package -/

section CoreCoordinateDifferential

variable {R : Type} [CommRing R]

/-! #### 1.1 Crossing-order signs, index bijections, and matching permutations -/

/-- The Koszul sign `epsilon` squares to `1` in either crossing order. -/
@[simp] theorem epsilon_sq_eq_one (negativeFirst : Bool) :
    (epsilon (R := R) negativeFirst) ^ 2 = 1 := by
  cases negativeFirst <;> simp [epsilon]

/-- Multiplying `epsilon` by itself yields `1`. -/
@[simp] theorem epsilon_mul_self (negativeFirst : Bool) :
    epsilon (R := R) negativeFirst * epsilon negativeFirst = 1 := by
  simpa [pow_two] using epsilon_sq_eq_one (R := R) negativeFirst

/-- Reversing the crossing order negates `epsilon`. -/
@[simp] theorem epsilon_not (negativeFirst : Bool) :
    epsilon (R := R) (!negativeFirst) = -epsilon negativeFirst := by
  cases negativeFirst <;> simp [epsilon]

/-- Double negation of `epsilon` via crossing-order reversal. -/
theorem epsilon_add_not (negativeFirst : Bool) :
    epsilon (R := R) negativeFirst + epsilon (!negativeFirst) = 0 := by
  rw [epsilon_not, add_neg_cancel]

/-- Over a nontrivial coefficient ring, `epsilon` is nonzero. -/
theorem epsilon_ne_zero [Nontrivial R] (negativeFirst : Bool) :
    epsilon (R := R) negativeFirst ≠ 0 := by
  intro h
  have h1 := epsilon_mul_self (R := R) negativeFirst
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- The first crossing edge always carries Koszul sign `+1`. -/
@[simp] theorem crossingSign_first (negativeFirst other : Bool) :
    crossingSign (R := R) negativeFirst false other = 1 := rfl

/-- The second crossing edge at `other = false` carries Koszul sign `epsilon negativeFirst`. -/
@[simp] theorem crossingSign_second_false (negativeFirst : Bool) :
    crossingSign (R := R) negativeFirst true false = epsilon negativeFirst := by
  cases negativeFirst <;> simp [crossingSign, epsilon]

/-- The second crossing edge at `other = true` carries Koszul sign `-epsilon negativeFirst`. -/
@[simp] theorem crossingSign_second_true (negativeFirst : Bool) :
    crossingSign (R := R) negativeFirst true true = -epsilon negativeFirst := by
  cases negativeFirst <;> simp [crossingSign, epsilon]

/-- Every crossing Koszul sign squares to `1`. -/
@[simp] theorem crossingSign_sq (negativeFirst second other : Bool) :
    (crossingSign (R := R) negativeFirst second other) ^ 2 = 1 := by
  cases negativeFirst <;> cases second <;> cases other <;> simp [crossingSign]

/-- Reversing the crossing order leaves the first crossing sign fixed and negates the second. -/
theorem crossingSign_not_negativeFirst (negativeFirst second other : Bool) :
    crossingSign (R := R) (!negativeFirst) second other =
      if second then -crossingSign negativeFirst second other
      else crossingSign negativeFirst second other := by
  cases negativeFirst <;> cases second <;> cases other <;> simp [crossingSign]

/-- `stripIndex` is left inverse to `throughStates`. -/
@[simp] theorem stripIndex_throughStates (i : Fin 4) :
    stripIndex (throughStates i).1 (throughStates i).2 = i := by
  fin_cases i <;> rfl

/-- `throughStates` is left inverse to `stripIndex`. -/
@[simp] theorem throughStates_stripIndex (i j : Bool) :
    throughStates (stripIndex i j) = (i, j) := by
  cases i <;> cases j <;> rfl

/-- Explicit equivalence between T2's `Fin 4` through ordering and `Bool × Bool`. -/
def throughStateEquiv : Fin 4 ≃ Bool × Bool where
  toFun := throughStates
  invFun p := stripIndex p.1 p.2
  left_inv := stripIndex_throughStates
  right_inv p := throughStates_stripIndex p.1 p.2

/-- `turnbackIndex` recovers the T2 `Fin 5` index from every `turnbackStates` entry. -/
@[simp] theorem turnbackIndex_turnbackStates (after : Bool) (i : Fin 5) :
    turnbackIndex after (turnbackStates after i).1 (turnbackStates after i).2 = i := by
  cases after <;> fin_cases i <;> rfl

/-- On every valid `(p, dotted)` pair (dotted only at the circle vertex), `turnbackStates`
recovers `(p, dotted)` from `turnbackIndex`. -/
theorem turnbackStates_turnbackIndex (after : Bool) (p : Bool × Bool) (dotted : Bool)
    (h : dotted = false ∨ hasCircle after true p.1 p.2 = true) :
    turnbackStates after (turnbackIndex after p dotted) = (p, dotted) := by
  rcases p with ⟨i, j⟩
  cases after <;> cases i <;> cases j <;> cases dotted <;>
    simp_all [turnbackStates, turnbackIndex, hasCircle]

/-- The adjacent turnback `e₁` is an involution. -/
theorem e₁_mul_self : e₁ * e₁ = 1 :=
  Equiv.ext fun c => by fin_cases c <;> rfl

/-- The adjacent turnback `e₂` is an involution. -/
theorem e₂_mul_self : e₂ * e₂ = 1 :=
  Equiv.ext fun c => by fin_cases c <;> rfl

/-- `lastMatching` and `survivorMatching` are inverse 3-cycles in `Perm (Fin 3)`. -/
@[simp] theorem lastMatching_mul_survivorMatching : lastMatching * survivorMatching = 1 :=
  Equiv.ext fun c => by fin_cases c <;> rfl

/-- `survivorMatching` and `lastMatching` are inverse 3-cycles in `Perm (Fin 3)`. -/
@[simp] theorem survivorMatching_mul_lastMatching : survivorMatching * lastMatching = 1 :=
  Equiv.ext fun c => by fin_cases c <;> rfl

/-- `lastMatching` has order `3`. -/
theorem lastMatching_pow_three : lastMatching ^ 3 = 1 :=
  Equiv.ext fun c => by fin_cases c <;> decide

/-- `survivorMatching` has order `3`. -/
theorem survivorMatching_pow_three : survivorMatching ^ 3 = 1 :=
  Equiv.ext fun c => by fin_cases c <;> decide

/-- In `braidCube`, every summand's stored quantum shift coincides with its homological degree. -/
theorem braidMatchings_shift_eq_deg (i : Fin 4) :
    (braidMatchings i).2 = braidDegrees i := by
  fin_cases i <;> rfl

/-- Stored quantum shifts of `beforeMatchings` relative to `turnbackDegrees`:
the circle summands sit at `deg + 2` (undotted cup) and `deg` (dotted cup), while all
non-circle summands sit at `deg + 1`. -/
theorem beforeMatchings_shift_eq (i : Fin 5) :
    (beforeMatchings i).2 = turnbackDegrees i + ![(1 : ℤ), 1, 2, 0, 1] i := by
  fin_cases i <;> rfl

/-- Stored quantum shifts of `afterMatchings` relative to `turnbackDegrees`:
the circle summands sit at `deg + 2` (undotted cup) and `deg` (dotted cup), while all
non-circle summands sit at `deg + 1`. -/
theorem afterMatchings_shift_eq (i : Fin 5) :
    (afterMatchings i).2 = turnbackDegrees i + ![(1 : ℤ), 2, 0, 1, 1] i := by
  fin_cases i <;> rfl

variable {P : Pigments R} {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 1.2 Lattice coordinate `read` algebra and explicit block evaluations -/

/-- `read` commutes with negation of lattice foam matrices. -/
@[simp] theorem read_neg {I J : Type} [Fintype I] [Fintype J] {u : I → Matching}
    {v : J → Matching} (F : family (P := P) (k := k) u ⟶ family (P := P) (k := k) v)
    (σ : Fin 3 → Bool) : read (-F) σ = -read F σ := rfl

/-- `read` commutes with subtraction of lattice foam matrices. -/
@[simp] theorem read_sub {I J : Type} [Fintype I] [Fintype J] {u : I → Matching}
    {v : J → Matching} (F G : family (P := P) (k := k) u ⟶ family (P := P) (k := k) v)
    (σ : Fin 3 → Bool) : read (F - G) σ = read F σ - read G σ := rfl

/-- Two foam matrices in matching coordinates are equal iff their boundary readings agree
at all eight outgoing boundary colourings `σ : Fin 3 → Bool`. -/
theorem read_eq_iff {I J : Type} [Fintype I] [Fintype J] {u : I → Matching}
    {v : J → Matching} (F G : family (P := P) (k := k) u ⟶ family (P := P) (k := k) v) :
    F = G ↔ ∀ σ, read F σ = read G σ :=
  ⟨fun h _ => h ▸ rfl, read_injective⟩

/-- Boundary reading of `braidDifferential`. -/
@[simp] theorem read_braidDifferential (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    read (braidDifferential (P := P) (k := k) negativeFirst) σ =
      T2.braidD P (σ 0) (σ 1) (σ 2) (epsilon negativeFirst) :=
  read_lift _ _ σ

/-- Boundary reading of `beforeDifferential`. -/
@[simp] theorem read_beforeDifferential (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    read (beforeDifferential (P := P) (k := k) negativeFirst) σ =
      T2.beforeD P (σ 1) (σ 2) (epsilon negativeFirst) :=
  read_lift _ _ σ

/-- Boundary reading of `afterDifferential`. -/
@[simp] theorem read_afterDifferential (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    read (afterDifferential (P := P) (k := k) negativeFirst) σ =
      T2.afterD P (σ 0) (σ 2) (epsilon negativeFirst) :=
  read_lift _ _ σ

/-- Boundary reading of `beforeSaddleBlocks`. -/
@[simp] theorem read_beforeSaddleBlocks (σ : Fin 3 → Bool) :
    read (beforeSaddleBlocks (P := P) (k := k)) σ =
      T2.beforeSaddle P (σ 0) (σ 1) (σ 2) :=
  read_lift _ _ σ

/-- Boundary reading of `afterSaddleBlocks`. -/
@[simp] theorem read_afterSaddleBlocks (σ : Fin 3 → Bool) :
    read (afterSaddleBlocks (P := P) (k := k)) σ =
      T2.afterSaddle P (σ 0) (σ 1) (σ 2) :=
  read_lift _ _ σ

/-- Boundary reading of `beforeProjectionBlocks`. -/
@[simp] theorem read_beforeProjectionBlocks (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    read (beforeProjectionBlocks (P := P) (k := k) negativeFirst) σ =
      T2.projectBefore P (σ 1) (σ 2) (epsilon negativeFirst) :=
  read_lift _ _ σ

/-- Boundary reading of `afterInclusionBlocks`. -/
@[simp] theorem read_afterInclusionBlocks (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    read (afterInclusionBlocks (P := P) (k := k) negativeFirst) σ =
      T2.includeAfter P (σ 0) (σ 2) (epsilon negativeFirst) :=
  read_lift _ _ σ

/-- Boundary reading of `afterProjectionBlocks`. -/
@[simp] theorem read_afterProjectionBlocks (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    read (afterProjectionBlocks (P := P) (k := k) negativeFirst) σ =
      projectAfter P (σ 0) (σ 2) (epsilon negativeFirst) :=
  read_lift _ _ σ

/-- Boundary reading of `beforeInclusionBlocks`. -/
@[simp] theorem read_beforeInclusionBlocks (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    read (beforeInclusionBlocks (P := P) (k := k) negativeFirst) σ =
      includeBefore P (σ 1) (σ 2) (epsilon negativeFirst) :=
  read_lift _ _ σ

/-- Boundary reading of `saddleHomotopyBlocks`. -/
@[simp] theorem read_saddleHomotopyBlocks (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    read (saddleHomotopyBlocks (P := P) (k := k) negativeFirst) σ =
      T2.saddleH P (σ 1) (σ 2) (epsilon negativeFirst) :=
  read_lift _ _ σ

/-- Boundary reading of `beforeContractionBlocks`. -/
@[simp] theorem read_beforeContractionBlocks (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    read (beforeContractionBlocks (P := P) (k := k) negativeFirst) σ =
      beforeContractionMatrix (epsilon negativeFirst) :=
  read_lift _ _ σ

/-- Boundary reading of `afterContractionBlocks`. -/
@[simp] theorem read_afterContractionBlocks (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    read (afterContractionBlocks (P := P) (k := k) negativeFirst) σ =
      afterContractionMatrix (epsilon negativeFirst) :=
  read_lift _ _ σ

/-! #### 1.3 Local-to-global homotopy block bridge (`MM15` ↔ `MM15Coordinates`) -/

/-- The first local MM15 homotopy foam (`first_block`) coincides with the `(1, 0)` block of
`saddleHomotopyBlocks` at every outgoing boundary colouring `σ`. -/
theorem first_block_eq_homotopy_entry (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    let X : FoamCat P k (Fin 3) := ⟨Fin 3, T2.turnback, 0⟩
    (𝟙 X : X ⟶ X).val σ σ =
      (saddleHomotopyBlocks (P := P) (k := k) negativeFirst (1 : Fin 4) (0 : Fin 5)).val σ σ := by
  dsimp only
  rw [first_block (P := P) (k := k) negativeFirst σ]
  simp [saddleHomotopyBlocks, lift, T2.saddleH, epsilon]

/-- The `(1, 0)` entry of `saddleHomotopyBlocks` is identically the turnback identity foam. -/
theorem saddleHomotopyBlocks_one_zero (negativeFirst : Bool) :
    saddleHomotopyBlocks (P := P) (k := k) negativeFirst (1 : Fin 4) (0 : Fin 5) =
      𝟙 (matching (e₁, 0)) := by
  apply FoamCat.hom_ext
  ext σ τ
  by_cases h : σ = τ
  · subst h
    exact (first_block_eq_homotopy_entry (P := P) (k := k) negativeFirst σ).symm
  · change Matrix.diagonal (fun s => T2.saddleH P (s 1) (s 2) (epsilon negativeFirst) 0 1) σ τ = _
    rw [Matrix.diagonal_apply_ne _ h, FoamCat.id_val, Web.proj_apply_ne _ h]

/-- The undotted-cup coordinate (`lastBlock_cup`) of the second local MM15 homotopy foam
agrees with the `(3, 1)` block of `saddleHomotopyBlocks` at every boundary colouring. -/
theorem lastBlock_cup_eq_homotopy_entry (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    let X := ((T2.lastResolution P k).surgery 1 2).shiftBy (-1)
    (lastBlock (P := P) (k := k) negativeFirst ≫ X.circleDotCap).val σ σ =
      (saddleHomotopyBlocks (P := P) (k := k) negativeFirst (3 : Fin 4) (1 : Fin 5)).val σ σ := by
  dsimp only
  rw [lastBlock_cup (P := P) (k := k) negativeFirst, T2.primitiveFoam_val]
  change (Matrix.diagonal fun t : Fin 3 → Bool =>
      T2.primitive P (t 1) (t 2) (if negativeFirst then 1 else -1) 0 3) σ σ =
    (Matrix.diagonal fun t : Fin 3 → Bool =>
      T2.saddleH P (t 1) (t 2) (epsilon negativeFirst) 1 3) σ σ
  simp [T2.primitive, T2.saddleH, epsilon]

/-- The dotted-cup coordinate (`lastBlock_dotCup`) of the second local MM15 homotopy foam
vanishes, matching the `(3, 2)` block of `saddleHomotopyBlocks`. -/
theorem lastBlock_dotCup_eq_homotopy_entry (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    let X := ((T2.lastResolution P k).surgery 1 2).shiftBy (-1)
    (lastBlock (P := P) (k := k) negativeFirst ≫ X.circleCap).val σ σ =
      (saddleHomotopyBlocks (P := P) (k := k) negativeFirst (3 : Fin 4) (2 : Fin 5)).val σ σ := by
  dsimp only
  rw [lastBlock_dotCup (P := P) (k := k) negativeFirst]
  simp [saddleHomotopyBlocks, lift, T2.saddleH]

/-- Full 2×2 orthogonality matrix of `circleWeight`: pairing cup coordinate `a` with dual
cap coordinate `!b` summed over the circle colour `t` gives the Kronecker delta `δ_{a, b}`. -/
theorem circleWeight_orthogonality (a b : Bool) :
    (∑ t : Bool, circleWeight (P := P) t a * circleWeight (P := P) t (!b)) =
      if a = b then 1 else 0 := by
  let Y : FoamCat P R (Fin 3) := matching (e₁, 1)
  let σ : Fin 3 → Bool := fun _ => false
  have haux : ∀ (qa qb : ℤ) (f : Y.shiftBy qa ⟶ Y.circleObject)
      (g : Y.circleObject ⟶ Y.shiftBy qb),
      (∀ ω : Option (Fin 3) → Bool, ω ∘ some ≠ σ → f.val σ ω = 0) →
      (∀ t : Bool, f.val σ (Web.extend t σ) = circleWeight (P := P) t a) →
      (∀ t : Bool, g.val (Web.extend t σ) σ = circleWeight (P := P) t (!b)) →
      (f ≫ g).val σ σ =
        ∑ t : Bool, circleWeight (P := P) t a * circleWeight (P := P) t (!b) := by
    intro qa qb f g hzero hf hg
    change (∑ ω : Option (Fin 3) → Bool, f.val σ ω * g.val ω σ) = _
    classical
    let S : Finset (Option (Fin 3) → Bool) := Finset.univ.image (fun t : Bool => Web.extend t σ)
    have hsub : (∑ ω : Option (Fin 3) → Bool, f.val σ ω * g.val ω σ) =
        ∑ ω ∈ S, f.val σ ω * g.val ω σ := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun ω _ hω => ?_).symm
      rw [hzero ω (fun hcomp => hω (Finset.mem_image.mpr ⟨ω none, Finset.mem_univ _,
        ((Web.eq_extend_iff ω (ω none) σ).mpr ⟨rfl, hcomp⟩).symm⟩)), zero_mul]
    rw [hsub, Finset.sum_image (fun s₁ _ s₂ _ hs => congrFun hs none)]
    exact Finset.sum_congr rfl fun t _ => congrArg₂ (· * ·) (hf t) (hg t)
  cases a <;> cases b
  · have h := haux 1 1 Y.circleCup Y.circleDotCap
      (fun ω hω => by change Y.web.birthMat P σ ω = 0; simp [Web.birthMat, Web.chi, hω])
      (fun t => by simpa [Y] using circleCup_weight (P := P) (k := R) (e₁, 1) σ t false)
      (fun t => by simpa [Y] using circleCap_weight (P := P) (k := R) (e₁, 1) σ t false)
    rw [← h, FoamCat.circleCup_dotCap, FoamCat.id_val, Web.proj_apply_self]
    exact Web.chi_pos (fun c hc => (hc ⟨c, rfl⟩).elim)
  · have h := haux 1 (-1) Y.circleCup Y.circleCap
      (fun ω hω => by change Y.web.birthMat P σ ω = 0; simp [Web.birthMat, Web.chi, hω])
      (fun t => by simpa [Y] using circleCup_weight (P := P) (k := R) (e₁, 1) σ t false)
      (fun t => by simpa [Y] using circleCap_weight (P := P) (k := R) (e₁, 1) σ t true)
    rw [← h, FoamCat.circleCup_cap, FoamCat.zero_val, Matrix.zero_apply]
    rfl
  · have h := haux (-1) 1 Y.circleDotCup Y.circleDotCap
      (fun ω hω => by
        change (Y.web.birthMat P ⬝ Y.web.addCircle.dotMat P none) σ ω = 0
        simp [Web.dotMat, Matrix.mul_diagonal, Web.birthMat, Web.chi, hω])
      (fun t => by simpa [Y] using circleCup_weight (P := P) (k := R) (e₁, 1) σ t true)
      (fun t => by simpa [Y] using circleCap_weight (P := P) (k := R) (e₁, 1) σ t false)
    rw [← h, FoamCat.circleDotCup_dotCap, FoamCat.zero_val, Matrix.zero_apply]
    rfl
  · have h := haux (-1) (-1) Y.circleDotCup Y.circleCap
      (fun ω hω => by
        change (Y.web.birthMat P ⬝ Y.web.addCircle.dotMat P none) σ ω = 0
        simp [Web.dotMat, Matrix.mul_diagonal, Web.birthMat, Web.chi, hω])
      (fun t => by simpa [Y] using circleCup_weight (P := P) (k := R) (e₁, 1) σ t true)
      (fun t => by simpa [Y] using circleCap_weight (P := P) (k := R) (e₁, 1) σ t true)
    rw [← h, FoamCat.circleDotCup_cap, FoamCat.id_val, Web.proj_apply_self]
    exact Web.chi_pos (fun c hc => (hc ⟨c, rfl⟩).elim)

/-- Integrating `lastBlock_val` against the dual circle cap weight `circleWeight` reproduces
both circle summand coordinates `(3, 1)` (undotted cup, `b = false`) and `(3, 2)`
(dotted cup, `b = true`) of `saddleHomotopyBlocks`. This bridges `MM15`, `MM15Coordinates`,
and `MM15Differential` directly. -/
theorem lastBlock_circleWeight_sum (negativeFirst b : Bool) (σ : Fin 3 → Bool) :
    (∑ t : Bool, (lastBlock (P := P) (k := k) negativeFirst).val σ (Web.extend t σ) *
        circleWeight (P := P) t (!b)) =
      (saddleHomotopyBlocks (P := P) (k := k) negativeFirst (3 : Fin 4)
        (if b then (2 : Fin 5) else 1)).val σ σ := by
  have hcup : ∀ t : Bool,
      (T2.turnback.birthMat P σ (Web.extend t σ)) = circleWeight (P := P) t false := by
    intro t
    have h := circleCup_weight (P := P) (k := k) (e₁, 1) σ t false
    simpa [matching, FoamCat.circleCup, T2.turnback, e₁] using h
  have hcalc : (∑ t : Bool, (lastBlock (P := P) (k := k) negativeFirst).val σ (Web.extend t σ) *
      circleWeight (P := P) t (!b)) =
      T2.saddleH P (σ 1) (σ 2) (if negativeFirst then 1 else -1) 1 3 *
        (∑ t : Bool, circleWeight (P := P) t false * circleWeight (P := P) t (!b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [lastBlock_val, hcup t, mul_assoc]
  rw [hcalc, circleWeight_orthogonality (P := P) false b]
  cases b <;> simp [saddleHomotopyBlocks, lift, T2.saddleH, epsilon]

/-- Exact two-block support theorem for `saddleHomotopyBlocks`: every entry outside
`{(1, 0), (3, 1)}` is the zero morphism in `FoamCat`. -/
theorem saddleHomotopyBlocks_eq_zero_of_ne (negativeFirst : Bool) (i : Fin 4) (j : Fin 5)
    (h1 : ¬(i = 1 ∧ j = 0)) (h2 : ¬(i = 3 ∧ j = 1)) :
    saddleHomotopyBlocks (P := P) (k := k) negativeFirst i j = 0 := by
  apply FoamCat.hom_ext
  ext σ τ
  change Matrix.diagonal (fun s => T2.saddleH P (s 1) (s 2) (epsilon negativeFirst) j i) σ τ = 0
  by_cases hst : σ = τ
  · subst hst
    rw [Matrix.diagonal_apply_eq]
    fin_cases i <;> fin_cases j <;>
      first | exact (h1 ⟨rfl, rfl⟩).elim | exact (h2 ⟨rfl, rfl⟩).elim | rfl
  · exact Matrix.diagonal_apply_ne _ hst

/-- The MM15 homotopy matrix is strictly annihilated by the after-side R2 projection. -/
theorem saddleHomotopyBlocks_comp_afterProjectionBlocks (negativeFirst : Bool) :
    saddleHomotopyBlocks (P := P) (k := k) negativeFirst ≫
      afterProjectionBlocks negativeFirst = 0 := by
  apply read_injective
  intro σ
  rw [read_comp, read_saddleHomotopyBlocks, read_afterProjectionBlocks, read_zero]
  ext i j
  fin_cases i
  fin_cases j <;> simp [projectAfter, T2.saddleH, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Structural derivation of `reducedConeMap_eq` directly from `normalizedHomotopy`,
`after_roundTrip`, and `saddleHomotopyBlocks_comp_afterProjectionBlocks`. -/
theorem reducedConeMap_eq_via_homotopy (negativeFirst : Bool) :
    afterSaddleMap (P := P) (k := k) negativeFirst ≫ afterProjection negativeFirst =
      beforeSaddleMap negativeFirst ≫ beforeProjection negativeFirst := by
  apply Cx.hom_ext
  have hhom := (normalizedHomotopy (P := P) (k := k) negativeFirst).eq
  have hp := (afterProjection (P := P) (k := k) negativeFirst).comm
  have hsur : (survivorCube (P := P) (k := k)).d = 0 := rfl
  have hdp : afterDifferential (P := P) (k := k) negativeFirst ≫
      afterProjectionBlocks negativeFirst = 0 := by
    simpa [afterCube, survivorCube, afterProjection, hsur, Limits.comp_zero] using hp
  have htrip : afterInclusionBlocks (P := P) (k := k) negativeFirst ≫
      afterProjectionBlocks negativeFirst = 𝟙 (family reducedMatching) :=
    congrArg Cx.Hom.f (after_roundTrip (P := P) (k := k) negativeFirst)
  have hkill := saddleHomotopyBlocks_comp_afterProjectionBlocks (P := P) (k := k) negativeFirst
  change afterSaddleBlocks ≫ afterProjectionBlocks negativeFirst =
    beforeSaddleBlocks ≫ beforeProjectionBlocks negativeFirst
  calc
    afterSaddleBlocks ≫ afterProjectionBlocks negativeFirst
        = ((braidDifferential negativeFirst ≫ saddleHomotopyBlocks negativeFirst) +
            (saddleHomotopyBlocks negativeFirst ≫ afterDifferential negativeFirst) +
            (beforeSaddleBlocks ≫ beforeProjectionBlocks negativeFirst ≫
              afterInclusionBlocks negativeFirst)) ≫ afterProjectionBlocks negativeFirst := by
          exact congrArg (· ≫ afterProjectionBlocks negativeFirst) hhom
    _ = (braidDifferential negativeFirst ≫
            (saddleHomotopyBlocks negativeFirst ≫ afterProjectionBlocks negativeFirst)) +
          (saddleHomotopyBlocks negativeFirst ≫
            (afterDifferential negativeFirst ≫ afterProjectionBlocks negativeFirst)) +
          (beforeSaddleBlocks ≫ beforeProjectionBlocks negativeFirst ≫
            (afterInclusionBlocks negativeFirst ≫ afterProjectionBlocks negativeFirst)) := by
          simp only [Preadditive.add_comp, Category.assoc]
    _ = beforeSaddleBlocks ≫ beforeProjectionBlocks negativeFirst := by
          rw [hkill, hdp, htrip, Limits.comp_zero, Limits.comp_zero, Category.comp_id,
            zero_add, zero_add]

/-! #### 1.4 Strong deformation retract equations for `beforeR2` and `afterR2` -/

/-- First SDR side condition on the before side: `h_before ≫ p_before = 0`. -/
theorem beforeContraction_comp_proj (negativeFirst : Bool) :
    beforeContractionBlocks (P := P) (k := k) negativeFirst ≫
      beforeProjectionBlocks negativeFirst = 0 := by
  apply read_injective
  intro σ
  rw [read_comp, read_beforeContractionBlocks, read_beforeProjectionBlocks, read_zero]
  ext i j
  fin_cases i
  fin_cases j <;>
    simp [T2.projectBefore, beforeContractionMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Second SDR side condition on the before side: `i_before ≫ h_before = 0`. -/
theorem beforeInclusion_comp_contraction (negativeFirst : Bool) :
    beforeInclusionBlocks (P := P) (k := k) negativeFirst ≫
      beforeContractionBlocks negativeFirst = 0 := by
  apply read_injective
  intro σ
  rw [read_comp, read_beforeInclusionBlocks, read_beforeContractionBlocks, read_zero]
  ext i j
  fin_cases j
  fin_cases i <;>
    simp [includeBefore, beforeContractionMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Third SDR side condition on the before side: `h_before ≫ h_before = 0`. -/
theorem beforeContraction_sq (negativeFirst : Bool) :
    beforeContractionBlocks (P := P) (k := k) negativeFirst ≫
      beforeContractionBlocks negativeFirst = 0 := by
  apply read_injective
  intro σ
  rw [read_comp, read_beforeContractionBlocks, read_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [beforeContractionMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

/-- First SDR side condition on the after side: `h_after ≫ p_after = 0`. -/
theorem afterContraction_comp_proj (negativeFirst : Bool) :
    afterContractionBlocks (P := P) (k := k) negativeFirst ≫
      afterProjectionBlocks negativeFirst = 0 := by
  apply read_injective
  intro σ
  rw [read_comp, read_afterContractionBlocks, read_afterProjectionBlocks, read_zero]
  ext i j
  fin_cases i
  fin_cases j <;>
    simp [projectAfter, afterContractionMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Second SDR side condition on the after side: `i_after ≫ h_after = 0`. -/
theorem afterInclusion_comp_contraction (negativeFirst : Bool) :
    afterInclusionBlocks (P := P) (k := k) negativeFirst ≫
      afterContractionBlocks negativeFirst = 0 := by
  apply read_injective
  intro σ
  rw [read_comp, read_afterInclusionBlocks, read_afterContractionBlocks, read_zero]
  ext i j
  fin_cases j
  fin_cases i <;>
    simp [T2.includeAfter, afterContractionMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Third SDR side condition on the after side: `h_after ≫ h_after = 0`. -/
theorem afterContraction_sq (negativeFirst : Bool) :
    afterContractionBlocks (P := P) (k := k) negativeFirst ≫
      afterContractionBlocks negativeFirst = 0 := by
  apply read_injective
  intro σ
  rw [read_comp, read_afterContractionBlocks, read_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [afterContractionMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The before-side R2 projection-inclusion composite is an idempotent chain endomorphism. -/
theorem beforeProj_comp_incl_idempotent (negativeFirst : Bool) :
    (beforeProjection (P := P) (k := k) negativeFirst ≫ beforeInclusion negativeFirst) ≫
      (beforeProjection negativeFirst ≫ beforeInclusion negativeFirst) =
      beforeProjection negativeFirst ≫ beforeInclusion negativeFirst := by
  rw [Category.assoc, ← Category.assoc (beforeInclusion negativeFirst),
    before_roundTrip negativeFirst, Category.id_comp]

/-- The after-side R2 projection-inclusion composite is an idempotent chain endomorphism. -/
theorem afterProj_comp_incl_idempotent (negativeFirst : Bool) :
    (afterProjection (P := P) (k := k) negativeFirst ≫ afterInclusion negativeFirst) ≫
      (afterProjection negativeFirst ≫ afterInclusion negativeFirst) =
      afterProjection negativeFirst ≫ afterInclusion negativeFirst := by
  rw [Category.assoc, ← Category.assoc (afterInclusion negativeFirst),
    after_roundTrip negativeFirst, Category.id_comp]

/-- Direct homotopy equivalence between `beforeCube` and `afterCube` factoring through
`survivorCube`. -/
def beforeToAfterEquiv (negativeFirst : Bool) :
    Cx.HEquiv (beforeCube (P := P) (k := k) negativeFirst) (afterCube negativeFirst) :=
  (beforeR2 negativeFirst).trans (afterR2 negativeFirst).symm

/-- `beforeSaddleMap` composed with `beforeToAfterEquiv.hom` is definitionally `viaR2`. -/
theorem beforeSaddle_comp_beforeToAfter_eq_viaR2 (negativeFirst : Bool) :
    beforeSaddleMap (P := P) (k := k) negativeFirst ≫ (beforeToAfterEquiv negativeFirst).hom =
      viaR2 negativeFirst := rfl

/-- Forward MM15 homotopy equivalence statement: `afterSaddleMap` is homotopic to
`beforeSaddleMap ≫ beforeToAfterEquiv.hom`. -/
theorem afterSaddle_homotopic_beforeToAfter (negativeFirst : Bool) :
    Cx.Homotopic (afterSaddleMap (P := P) (k := k) negativeFirst)
      (beforeSaddleMap negativeFirst ≫ (beforeToAfterEquiv negativeFirst).hom) :=
  ⟨normalizedHomotopy negativeFirst⟩

/-- Explicit reverse-direction MM15 homotopy on the before-turnback cube:
`afterSaddleMap ≫ beforeToAfterEquiv.inv` is homotopic to `beforeSaddleMap` via
`beforeSaddleBlocks ≫ beforeContractionBlocks`. -/
def reverseSaddleHomotopy (negativeFirst : Bool) :
    Cx.Homotopy
      (afterSaddleMap (P := P) (k := k) negativeFirst ≫ (beforeToAfterEquiv negativeFirst).inv)
      (beforeSaddleMap negativeFirst) where
  h := (beforeSaddleMap negativeFirst).f ≫ (beforeContraction negativeFirst).h
  deg := ((beforeSaddleMap (P := P) (k := k) negativeFirst).deg.comp
    (beforeContraction negativeFirst).deg).of_eq (zero_add (-1))
  eq := by
    have hred : afterSaddleMap (P := P) (k := k) negativeFirst ≫
        (beforeToAfterEquiv negativeFirst).inv =
        beforeSaddleMap negativeFirst ≫ beforeProjection negativeFirst ≫
          beforeInclusion negativeFirst := by
      change afterSaddleMap negativeFirst ≫ afterProjection negativeFirst ≫
          beforeInclusion negativeFirst = _
      rw [← Category.assoc, reducedConeMap_eq negativeFirst, Category.assoc]
    rw [hred, Cx.comp_f, (beforeContraction negativeFirst).eq]
    simp only [Preadditive.comp_add, Cx.id_f, Category.comp_id, ← Category.assoc]
    rw [(beforeSaddleMap negativeFirst).comm]

/-! #### 1.5 Strip differential ↔ lattice differential bridge (`MM15Differential`) -/

/-- The read placed braid differential agrees identically with `read (braidDifferential ...)`
for both placements `after = false` and `after = true`. -/
theorem readPlacedBraidDifferential_eq_read (negativeFirst after : Bool) (σ : Fin 3 → Bool) :
    readPlacedBraidDifferential (P := P) (k := k) negativeFirst after σ =
      read (braidDifferential (P := P) (k := k) negativeFirst) σ :=
  (readPlacedBraidDifferential_eq (P := P) (k := k) negativeFirst after σ).trans
    (read_braidDifferential (P := P) (k := k) negativeFirst σ).symm

/-- The read placed braid differential is independent of whether the front disk sits
before or after the braid. -/
theorem readPlacedBraidDifferential_after_indep (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    readPlacedBraidDifferential (P := P) (k := k) negativeFirst false σ =
      readPlacedBraidDifferential (P := P) (k := k) negativeFirst true σ :=
  (readPlacedBraidDifferential_eq_read (P := P) (k := k) negativeFirst false σ).trans
    (readPlacedBraidDifferential_eq_read (P := P) (k := k) negativeFirst true σ).symm

/-- The read placed before-turnback differential agrees identically with
`read (beforeDifferential ...)`. -/
theorem readPlacedTurnbackDifferential_before_eq_read (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    readPlacedTurnbackDifferential (P := P) (k := k) negativeFirst false σ =
      read (beforeDifferential (P := P) (k := k) negativeFirst) σ := by
  simpa only [Bool.false_eq_true, ↓reduceIte, read_beforeDifferential] using
    readPlacedTurnbackDifferential_eq (P := P) (k := k) negativeFirst false σ

/-- The read placed after-turnback differential agrees identically with
`read (afterDifferential ...)`. -/
theorem readPlacedTurnbackDifferential_after_eq_read (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    readPlacedTurnbackDifferential (P := P) (k := k) negativeFirst true σ =
      read (afterDifferential (P := P) (k := k) negativeFirst) σ := by
  simpa only [↓reduceIte, read_afterDifferential] using
    readPlacedTurnbackDifferential_eq (P := P) (k := k) negativeFirst true σ

/-- The read placed braid differential squares to zero at every boundary colouring. -/
theorem readPlacedBraidDifferential_sq (negativeFirst after : Bool) (σ : Fin 3 → Bool) :
    readPlacedBraidDifferential (P := P) (k := k) negativeFirst after σ *
      readPlacedBraidDifferential (P := P) (k := k) negativeFirst after σ = 0 := by
  rw [readPlacedBraidDifferential_eq_read (P := P) (k := k), ← read_comp]
  have hd : braidDifferential (P := P) (k := k) negativeFirst ≫
      braidDifferential negativeFirst = 0 := (braidCube negativeFirst).d_comp_d
  rw [hd, read_zero]

/-- Both read placed turnback differentials square to zero at every boundary colouring. -/
theorem readPlacedTurnbackDifferential_sq (negativeFirst after : Bool) (σ : Fin 3 → Bool) :
    readPlacedTurnbackDifferential (P := P) (k := k) negativeFirst after σ *
      readPlacedTurnbackDifferential (P := P) (k := k) negativeFirst after σ = 0 := by
  cases after
  · rw [readPlacedTurnbackDifferential_before_eq_read (P := P) (k := k), ← read_comp]
    have hd : beforeDifferential (P := P) (k := k) negativeFirst ≫
        beforeDifferential negativeFirst = 0 := (beforeCube negativeFirst).d_comp_d
    rw [hd, read_zero]
  · rw [readPlacedTurnbackDifferential_after_eq_read (P := P) (k := k), ← read_comp]
    have hd : afterDifferential (P := P) (k := k) negativeFirst ≫
        afterDifferential negativeFirst = 0 := (afterCube negativeFirst).d_comp_d
    rw [hd, read_zero]

/-- Chain-map compatibility of `T2.beforeSaddle` directly against the read placed
braid and before-turnback differentials. -/
theorem readPlacedTurnbackDifferential_before_chain (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    readPlacedTurnbackDifferential (P := P) (k := k) negativeFirst false σ *
        T2.beforeSaddle P (σ 0) (σ 1) (σ 2) =
      T2.beforeSaddle P (σ 0) (σ 1) (σ 2) *
        readPlacedBraidDifferential (P := P) (k := k) negativeFirst false σ := by
  rw [readPlacedTurnbackDifferential_before_eq_read (P := P) (k := k),
    readPlacedBraidDifferential_eq_read (P := P) (k := k),
    ← read_beforeSaddleBlocks (P := P) (k := k), ← read_comp, ← read_comp]
  exact congrArg (fun φ => read φ σ) (beforeSaddleMap (P := P) (k := k) negativeFirst).comm.symm

/-- Chain-map compatibility of `T2.afterSaddle` directly against the read placed
braid and after-turnback differentials. -/
theorem readPlacedTurnbackDifferential_after_chain (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    readPlacedTurnbackDifferential (P := P) (k := k) negativeFirst true σ *
        T2.afterSaddle P (σ 0) (σ 1) (σ 2) =
      T2.afterSaddle P (σ 0) (σ 1) (σ 2) *
        readPlacedBraidDifferential (P := P) (k := k) negativeFirst true σ := by
  rw [readPlacedTurnbackDifferential_after_eq_read (P := P) (k := k),
    readPlacedBraidDifferential_eq_read (P := P) (k := k),
    ← read_afterSaddleBlocks (P := P) (k := k), ← read_comp, ← read_comp]
  exact congrArg (fun φ => read φ σ) (afterSaddleMap (P := P) (k := k) negativeFirst).comm.symm

/-- Full MM15 matrix homotopy relation written directly in terms of the read placed
braid and after-turnback differentials. -/
theorem readPlaced_mm15_homotopy_eq (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    readPlacedTurnbackDifferential (P := P) (k := k) negativeFirst true σ *
        T2.saddleH P (σ 1) (σ 2) (epsilon negativeFirst) +
      T2.saddleH P (σ 1) (σ 2) (epsilon negativeFirst) *
        readPlacedBraidDifferential (P := P) (k := k) negativeFirst true σ =
      T2.afterSaddle P (σ 0) (σ 1) (σ 2) -
        T2.includeAfter P (σ 0) (σ 2) (epsilon negativeFirst) *
          T2.projectBefore P (σ 1) (σ 2) (epsilon negativeFirst) *
          T2.beforeSaddle P (σ 0) (σ 1) (σ 2) := by
  rw [readPlacedTurnbackDifferential_after_eq_read (P := P) (k := k),
    readPlacedBraidDifferential_eq_read (P := P) (k := k),
    read_afterDifferential, read_braidDifferential]
  exact T2.mm15 P (σ 0) (σ 1) (σ 2) (epsilon negativeFirst) (epsilon_sq_eq_one negativeFirst)

/-! #### 1.6 Bundled Section 1 package -/

/-- Section 1 bundled package unifying `MM15`, `MM15Coordinates`, and `MM15Differential`
for a fixed pigment system `P`, base ring `k`, and crossing order `negativeFirst`. -/
structure CoreCoordinateDifferentialPackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] (negativeFirst : Bool) where
  /-- Explicit forward MM15 homotopy in lattice coordinates. -/
  forwardHomotopy :
    Cx.Homotopy (afterSaddleMap (P := P) (k := k) negativeFirst) (viaR2 negativeFirst)
  /-- Explicit reverse-direction MM15 homotopy on the before-turnback side. -/
  reverseHomotopy :
    Cx.Homotopy
      (afterSaddleMap (P := P) (k := k) negativeFirst ≫
        (beforeToAfterEquiv negativeFirst).inv)
      (beforeSaddleMap negativeFirst)
  /-- Before-side R2 homotopy equivalence. -/
  r2Before : Cx.HEquiv (beforeCube (P := P) (k := k) negativeFirst) survivorCube
  /-- After-side R2 homotopy equivalence. -/
  r2After : Cx.HEquiv (afterCube (P := P) (k := k) negativeFirst) survivorCube
  /-- Composite R2 homotopy equivalence from `beforeCube` to `afterCube`. -/
  r2Bridge :
    Cx.HEquiv (beforeCube (P := P) (k := k) negativeFirst) (afterCube negativeFirst)
  /-- Identification of the `(1, 0)` homotopy block with the turnback identity. -/
  firstBlock_eq :
    saddleHomotopyBlocks (P := P) (k := k) negativeFirst (1 : Fin 4) (0 : Fin 5) =
      𝟙 (matching (e₁, 0))
  /-- Identification of `lastBlock` integrated against `circleWeight` with `(3, 1)/(3, 2)`. -/
  lastBlock_weighted : ∀ (b : Bool) (σ : Fin 3 → Bool),
    (∑ t : Bool, (lastBlock (P := P) (k := k) negativeFirst).val σ (Web.extend t σ) *
        circleWeight (P := P) t (!b)) =
      (saddleHomotopyBlocks (P := P) (k := k) negativeFirst (3 : Fin 4)
        (if b then (2 : Fin 5) else 1)).val σ σ
  /-- Exact two-block support of `saddleHomotopyBlocks`. -/
  homotopy_support : ∀ (i : Fin 4) (j : Fin 5), ¬(i = 1 ∧ j = 0) → ¬(i = 3 ∧ j = 1) →
    saddleHomotopyBlocks (P := P) (k := k) negativeFirst i j = 0
  /-- Annihilation of the MM15 homotopy by `afterProjectionBlocks`. -/
  homotopy_annihilated :
    saddleHomotopyBlocks (P := P) (k := k) negativeFirst ≫
      afterProjectionBlocks negativeFirst = 0
  /-- SDR side conditions on the before side (`h p = 0`, `i h = 0`, `h h = 0`). -/
  before_sdr :
    beforeContractionBlocks (P := P) (k := k) negativeFirst ≫
        beforeProjectionBlocks negativeFirst = 0 ∧
      beforeInclusionBlocks (P := P) (k := k) negativeFirst ≫
        beforeContractionBlocks negativeFirst = 0 ∧
      beforeContractionBlocks (P := P) (k := k) negativeFirst ≫
        beforeContractionBlocks negativeFirst = 0
  /-- SDR side conditions on the after side (`h p = 0`, `i h = 0`, `h h = 0`). -/
  after_sdr :
    afterContractionBlocks (P := P) (k := k) negativeFirst ≫
        afterProjectionBlocks negativeFirst = 0 ∧
      afterInclusionBlocks (P := P) (k := k) negativeFirst ≫
        afterContractionBlocks negativeFirst = 0 ∧
      afterContractionBlocks (P := P) (k := k) negativeFirst ≫
        afterContractionBlocks negativeFirst = 0
  /-- Exact identification of the read placed braid differential with `braidDifferential`. -/
  braid_diff_read : ∀ (after : Bool) (σ : Fin 3 → Bool),
    readPlacedBraidDifferential (P := P) (k := k) negativeFirst after σ =
      read (braidDifferential (P := P) (k := k) negativeFirst) σ
  /-- Exact identification of both read placed turnback differentials. -/
  turnback_diff_read : ∀ (after : Bool) (σ : Fin 3 → Bool),
    readPlacedTurnbackDifferential (P := P) (k := k) negativeFirst after σ =
      if after then read (afterDifferential (P := P) (k := k) negativeFirst) σ
      else read (beforeDifferential (P := P) (k := k) negativeFirst) σ

/-- Canonical constructor for Section 1's `CoreCoordinateDifferentialPackage`. -/
def coreCoordinateDifferentialPackage (negativeFirst : Bool) :
    CoreCoordinateDifferentialPackage P k negativeFirst where
  forwardHomotopy := normalizedHomotopy negativeFirst
  reverseHomotopy := reverseSaddleHomotopy negativeFirst
  r2Before := beforeR2 negativeFirst
  r2After := afterR2 negativeFirst
  r2Bridge := beforeToAfterEquiv negativeFirst
  firstBlock_eq := saddleHomotopyBlocks_one_zero negativeFirst
  lastBlock_weighted := lastBlock_circleWeight_sum negativeFirst
  homotopy_support := saddleHomotopyBlocks_eq_zero_of_ne negativeFirst
  homotopy_annihilated := saddleHomotopyBlocks_comp_afterProjectionBlocks negativeFirst
  before_sdr :=
    ⟨beforeContraction_comp_proj negativeFirst,
      beforeInclusion_comp_contraction negativeFirst,
      beforeContraction_sq negativeFirst⟩
  after_sdr :=
    ⟨afterContraction_comp_proj negativeFirst,
      afterInclusion_comp_contraction negativeFirst,
      afterContraction_sq negativeFirst⟩
  braid_diff_read := readPlacedBraidDifferential_eq_read negativeFirst
  turnback_diff_read after σ := by
    cases after
    · exact readPlacedTurnbackDifferential_before_eq_read negativeFirst σ
    · exact readPlacedTurnbackDifferential_after_eq_read negativeFirst σ

end CoreCoordinateDifferential

/-! ### Section 2: MM15 Placement, Placed Entries, Recut & Recut Entries Package -/

section PlacementRecutEntries

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 2.1 Circle census, strip surgery algebra, and recut cube cardinality -/

/-- No through-cube resolution contains a bare circle. -/
@[simp] theorem hasCircle_through (after i j : Bool) :
    hasCircle after false i j = false := rfl

/-- On the before-turnback side, the unique bare circle occurs at vertex `(false, true)`. -/
theorem hasCircle_before_iff (i j : Bool) :
    hasCircle false true i j = true ↔ i = false ∧ j = true := by
  cases i <;> cases j <;> simp [hasCircle]

/-- On the after-turnback side, the unique bare circle occurs at vertex `(true, false)`. -/
theorem hasCircle_after_iff (i j : Bool) :
    hasCircle true true i j = true ↔ i = true ∧ j = false := by
  cases i <;> cases j <;> simp [hasCircle]

/-- Unified characterization of the unique circle vertex on either turnback side:
`i = after` and `j = !after`. -/
theorem hasCircle_turnback_iff (after i j : Bool) :
    hasCircle after true i j = true ↔ i = after ∧ j = !after := by
  cases after <;> cases i <;> cases j <;> simp [hasCircle]

/-- Exact circle vertex count among the four smoothing states of a strip cube:
`0` for through cubes and `1` for turnback cubes. -/
theorem hasCircle_count (after turned : Bool) :
    (Finset.univ.filter fun p : Bool × Bool => hasCircle after turned p.1 p.2 = true).card =
      if turned then 1 else 0 := by
  cases after <;> cases turned <;> decide

/-- Performing the first crossing surgery twice restores the placed web. -/
theorem placedWeb_first_surgery_invol (after turned i j : Bool) :
    ((placedWeb after turned i j).surgery (crossingArcs after false 0)
        (crossingArcs after false 1)).surgery (crossingArcs after false 0)
        (crossingArcs after false 1) = placedWeb after turned i j :=
  Web.surgery_surgery _ _ _

/-- Performing the second crossing surgery twice restores the placed web. -/
theorem placedWeb_second_surgery_invol (after turned i j : Bool) :
    ((placedWeb after turned i j).surgery (crossingArcs after true 0)
        (crossingArcs after true 2)).surgery (crossingArcs after true 0)
        (crossingArcs after true 2) = placedWeb after turned i j :=
  Web.surgery_surgery _ _ _

/-- Performing the front saddle surgery twice restores the placed web. -/
theorem placedWeb_front_surgery_invol (after turned i j : Bool) :
    ((placedWeb after turned i j).surgery (frontArcs after 0)
        (frontArcs after (siteArc (!after)))).surgery (frontArcs after 0)
        (frontArcs after (siteArc (!after))) = placedWeb after turned i j :=
  Web.surgery_surgery _ _ _

/-- The first and second crossing surgeries commute on `placedWeb`. -/
theorem placedWeb_surgery_comm_crossings (after turned : Bool) :
    ((placedWeb after turned false false).surgery (crossingArcs after false 0)
        (crossingArcs after false 1)).surgery (crossingArcs after true 0)
        (crossingArcs after true 2) =
    ((placedWeb after turned false false).surgery (crossingArcs after true 0)
        (crossingArcs after true 2)).surgery (crossingArcs after false 0)
        (crossingArcs after false 1) := by
  rw [placedWeb_first_surgery, placedWeb_second_surgery,
    placedWeb_second_surgery, placedWeb_first_surgery]

/-- The front saddle surgery commutes with the first crossing surgery on `placedWeb`. -/
theorem placedWeb_surgery_comm_first_front (after j : Bool) :
    ((placedWeb after false false j).surgery (crossingArcs after false 0)
        (crossingArcs after false 1)).surgery (frontArcs after 0)
        (frontArcs after (siteArc (!after))) =
    ((placedWeb after false false j).surgery (frontArcs after 0)
        (frontArcs after (siteArc (!after)))).surgery (crossingArcs after false 0)
        (crossingArcs after false 1) := by
  rw [placedWeb_first_surgery, placedWeb_front_surgery,
    placedWeb_front_surgery, placedWeb_first_surgery]

/-- The front saddle surgery commutes with the second crossing surgery on `placedWeb`. -/
theorem placedWeb_surgery_comm_second_front (after i : Bool) :
    ((placedWeb after false i false).surgery (crossingArcs after true 0)
        (crossingArcs after true 2)).surgery (frontArcs after 0)
        (frontArcs after (siteArc (!after))) =
    ((placedWeb after false i false).surgery (frontArcs after 0)
        (frontArcs after (siteArc (!after)))).surgery (crossingArcs after true 0)
        (crossingArcs after true 2) := by
  rw [placedWeb_second_surgery, placedWeb_front_surgery,
    placedWeb_front_surgery, placedWeb_second_surgery]

/-- The front saddle raises the stored vertex shift by `+1` at every smoothing state. -/
theorem vertexShift_front_diff (p : Bool × Bool) :
    vertexShift true p - vertexShift false p = 1 := by
  simp [vertexShift]

/-- The recut through cube has exactly `4` summands. -/
theorem recutCube_through_card (negativeFirst after : Bool) :
    Fintype.card (recutCube (P := P) (k := k) negativeFirst after false).X.ι = 4 := by
  rw [Fintype.card_congr (throughRecutEquiv (P := P) (k := k) negativeFirst after)]
  exact Fintype.card_fin 4

/-- Both recut turnback cubes have exactly `5` summands after delooping the unique circle. -/
theorem recutCube_turnback_card (negativeFirst after : Bool) :
    Fintype.card (recutCube (P := P) (k := k) negativeFirst after true).X.ι = 5 := by
  cases after
  · rw [Fintype.card_congr (beforeRecutEquiv (P := P) (k := k) negativeFirst)]
    exact Fintype.card_fin 5
  · rw [Fintype.card_congr (afterRecutEquiv (P := P) (k := k) negativeFirst)]
    exact Fintype.card_fin 5

/-! #### 2.2 Complete admissible-state classification via `stripColour` and `stripInitial` -/

/-- `stripColour` evaluates to `σ c` on each outgoing boundary arc `stripOut c`. -/
@[simp] theorem stripColour_stripOut (after turned i j : Bool) (σ : Fin 3 → Bool)
    (t : Bool) (c : Fin 3) :
    stripColour after turned i j σ t (stripOut c) = σ c := by
  decide +revert

/-- The outgoing boundary restriction of `stripColour` is identically `σ`. -/
@[simp] theorem placedWeb_bdOut_stripColour (after turned i j : Bool) (σ : Fin 3 → Bool)
    (t : Bool) :
    (placedWeb after turned i j).bdOut (stripColour after turned i j σ t) = σ := by
  ext c
  change stripColour after turned i j σ t ((placedWeb after turned i j).out c) = σ c
  rw [placedWeb_out, stripColour_stripOut]

/-- At circle-free resolutions, `stripColour` is independent of the auxiliary circle pigment `t`. -/
theorem stripColour_indep_of_noCircle (after turned i j : Bool) (σ : Fin 3 → Bool)
    (s t : Bool) (h : hasCircle after turned i j = false) :
    stripColour after turned i j σ s = stripColour after turned i j σ t := by
  decide +revert

/-- At circle-free resolutions, `stripColour` is injective in the boundary colouring `σ`. -/
theorem stripColour_injective_of_noCircle (after turned i j : Bool) (σ τ : Fin 3 → Bool)
    (s t : Bool) (heq : stripColour after turned i j σ s = stripColour after turned i j τ t) :
    σ = τ := by
  ext c
  have h := congrFun heq (stripOut c)
  simpa only [stripColour_stripOut] using h

/-- At circle-bearing resolutions, `stripColour` is jointly injective in `(σ, t)`. -/
theorem stripColour_injective_of_circle (after turned i j : Bool) (σ τ : Fin 3 → Bool)
    (s t : Bool) (hc : hasCircle after turned i j = true)
    (heq : stripColour after turned i j σ s = stripColour after turned i j τ t) :
    σ = τ ∧ s = t := by
  refine ⟨stripColour_injective_of_noCircle after turned i j σ τ s t heq, ?_⟩
  cases after <;> cases turned <;> cases i <;> cases j
  all_goals first
    | exact absurd hc (by decide)
    | (have h := congrFun heq (.inl (.inl 2))
       have hl : stripColourLabels false true false true (.inl (.inl 2)) = 3 := by decide
       simpa [stripColour, hl] using h)
    | (have h := congrFun heq (.inl (.inl 1))
       have hl : stripColourLabels true true true false (.inl (.inl 1)) = 3 := by decide
       simpa [stripColour, hl] using h)

/-- Completeness of `stripInitial`: every admissible state of stage 1 is realized as
`stripInitial after turned i j (ω ∘ some) t`. -/
theorem stripInitial_surjective_adm (after turned i j : Bool) (ω : NormalArcs 1 → Bool)
    (h : (stripStage after turned i j 1).Adm ω) :
    ∃ t : Bool, ω = stripInitial after turned i j (ω ∘ some) t := by
  cases hc : hasCircle after turned i j
  · refine ⟨false, ?_⟩
    have hsub : (stripStage after turned i j 0).Adm (ω ∘ some) ∧
        ω none = ω (some (retainedSite (insertionSites after turned i j 0) 0)) := by
      have h' := h
      simp only [stripStage, hc] at h'
      exact (Web.subdivide_adm _ _ ω).mp h'
    ext a
    rcases a with _ | c
    · simp [stripInitial, hc, Web.extend, hsub.2]
    · rfl
  · refine ⟨ω none, ?_⟩
    ext a
    rcases a with _ | c
    · simp [stripInitial, hc, Web.extend]
    · rfl

private theorem stripExtend_surjective_adm (after turned i j : Bool) :
    ∀ (m : ℕ) (η : NormalArcs (m + 1) → Bool),
      (stripStage after turned i j (m + 1)).Adm η →
      ∃ ω : NormalArcs 1 → Bool,
        (stripStage after turned i j 1).Adm ω ∧ η = stripExtend after turned i j m ω
  | 0, η, h => ⟨η, h, rfl⟩
  | m + 1, η, h => by
    have hsub := (Web.subdivide_adm (stripStage after turned i j (m + 1))
      (retainedSite (insertionSites after turned i j (Fin.ofNat 6 (m + 1))) (m + 1)) η).mp h
    obtain ⟨ω, hω, hη⟩ := stripExtend_surjective_adm after turned i j m (η ∘ some) hsub.1
    refine ⟨ω, hω, ?_⟩
    ext a
    rcases a with _ | b
    · change η none = stripExtend after turned i j m ω _
      rw [← hη]
      exact hsub.2
    · exact congrFun hη b

/-- Completeness of the colour routing table: every admissible colouring `ω` of
`placedWeb after turned i j` is realized as `stripColour after turned i j (ω ∘ stripOut) t`
for some circle colour `t` (unique when a circle is present). -/
theorem stripColour_surjective_adm (after turned i j : Bool) (ω : StripArcs → Bool)
    (h : (placedWeb after turned i j).Adm ω) :
    ∃ t : Bool, ω = stripColour after turned i j (ω ∘ stripOut) t := by
  have h6 : (stripStage after turned i j 6).Adm (ω ∘ stripArcEquiv after turned i j) := by
    rw [strip_relabel after turned i j, Web.relabel_adm] at h
    exact h
  obtain ⟨η, hη, heq⟩ := stripExtend_surjective_adm after turned i j 5 _ h6
  obtain ⟨t, ht⟩ := stripInitial_surjective_adm after turned i j η hη
  have hω : ω = stripColour after turned i j (η ∘ some) t := by
    have h1 : ω = stripEncode after turned i j (stripInitial after turned i j (η ∘ some) t) := by
      rw [stripEncode, ← ht, ← heq]
      ext p
      simp
    exact h1.trans (stripEncode_initial after turned i j (η ∘ some) t)
  have hbd : ω ∘ stripOut = η ∘ some := by
    ext c
    rw [Function.comp_apply, hω, stripColour_stripOut]
  exact ⟨t, hbd.symm ▸ hω⟩

/-- `stripInitial` restricts to `σ` on the three retained boundary arcs `some c`. -/
@[simp] theorem stripInitial_some (after turned i j : Bool) (σ : Fin 3 → Bool)
    (t : Bool) (c : Fin 3) :
    stripInitial after turned i j σ t (some c) = σ c := rfl

/-- At circle-free resolutions, `stripInitial` is independent of `t`. -/
theorem stripInitial_indep_of_noCircle (after turned i j : Bool) (σ : Fin 3 → Bool)
    (s t : Bool) (h : hasCircle after turned i j = false) :
    stripInitial after turned i j σ s = stripInitial after turned i j σ t := by
  simp [stripInitial, h]

/-- At circle-bearing resolutions, `stripInitial` is jointly injective in `(σ, t)`. -/
theorem stripInitial_injective_of_circle (after turned i j : Bool) (σ τ : Fin 3 → Bool)
    (s t : Bool) (hc : hasCircle after turned i j = true)
    (heq : stripInitial after turned i j σ s = stripInitial after turned i j τ t) :
    σ = τ ∧ s = t := by
  constructor
  · ext c
    exact congrFun heq (some c)
  · have h := congrFun heq none
    simpa [stripInitial, hc, Web.extend] using h

/-! #### 2.3 Recut cylinder unitarity, composition, and full matching/circle formulas -/

private theorem eqToHom_comp_val_same {C E : Type} [Fintype E] [DecidableEq E]
    {W V : Web C E} {q r : ℤ} {Z : FoamCat P k C}
    (h : (⟨E, W, q⟩ : FoamCat P k C) = ⟨E, V, r⟩)
    (f : (⟨E, V, r⟩ : FoamCat P k C) ⟶ Z) :
    (eqToHom h ≫ f).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.id_comp f)

private theorem transpose_eqToIso_same {C E : Type} [Fintype E] [DecidableEq E]
    {W V : Web C E} {q r : ℤ}
    (h : (⟨E, W, q⟩ : FoamCat P k C) = ⟨E, V, r⟩) :
    (eqToIso h).inv.val = (eqToIso h).hom.val.transpose := by
  cases h
  exact (Matrix.diagonal_transpose _).symm

/-- Forward-then-backward stage cylinder matrix product equals the stage-1 projection. -/
theorem stripStageCylinder_hom_mul_inv (after turned i j : Bool) (q : ℤ) :
    (stripStageCylinder (P := P) (k := k) after turned i j q).hom.val ⬝
      (stripStageCylinder (P := P) (k := k) after turned i j q).inv.val =
      (stripStage after turned i j 1).proj := by
  have h := congrArg Subtype.val
    (stripStageCylinder (P := P) (k := k) after turned i j q).hom_inv_id
  exact h

/-- Backward-then-forward stage cylinder matrix product equals the placed-web projection. -/
theorem stripStageCylinder_inv_mul_hom (after turned i j : Bool) (q : ℤ) :
    (stripStageCylinder (P := P) (k := k) after turned i j q).inv.val ⬝
      (stripStageCylinder (P := P) (k := k) after turned i j q).hom.val =
      (placedWeb after turned i j).proj := by
  have h := congrArg Subtype.val
    (stripStageCylinder (P := P) (k := k) after turned i j q).inv_hom_id
  exact h

/-- Transporting the identity foam across `stripStageCylinder` evaluates to the
Kronecker delta on admissible stage-1 states. -/
theorem stripStageCylinder_transport_id (after turned i j : Bool) (q : ℤ)
    (σ τ : NormalArcs 1 → Bool) (hσ : (stripStage after turned i j 1).Adm σ) :
    ((stripStageCylinder (P := P) (k := k) after turned i j q).hom ≫
      𝟙 (⟨StripArcs, placedWeb after turned i j, q⟩ : FoamCat P k (Fin 3)) ≫
      (stripStageCylinder after turned i j q).inv).val σ τ = Web.chi (σ = τ) := by
  rw [Category.id_comp, Iso.hom_inv_id, FoamCat.id_val, Web.proj]
  by_cases h : σ = τ
  · subst h
    rw [Matrix.diagonal_apply_eq, Web.chi_pos hσ, Web.chi_pos rfl]
  · rw [Matrix.diagonal_apply_ne _ h, Web.chi_neg h]

/-- Functoriality of `stripStageCylinder` transport under composition of placed foams. -/
theorem stripStageCylinder_transport_comp
    (a₁ t₁ i₁ j₁ a₂ t₂ i₂ j₂ a₃ t₃ i₃ j₃ : Bool) (q₁ q₂ q₃ : ℤ)
    (f : (⟨StripArcs, placedWeb a₁ t₁ i₁ j₁, q₁⟩ : FoamCat P k (Fin 3)) ⟶
      ⟨StripArcs, placedWeb a₂ t₂ i₂ j₂, q₂⟩)
    (g : (⟨StripArcs, placedWeb a₂ t₂ i₂ j₂, q₂⟩ : FoamCat P k (Fin 3)) ⟶
      ⟨StripArcs, placedWeb a₃ t₃ i₃ j₃, q₃⟩) :
    ((stripStageCylinder (P := P) (k := k) a₁ t₁ i₁ j₁ q₁).hom ≫ f ≫
        (stripStageCylinder a₂ t₂ i₂ j₂ q₂).inv) ≫
      ((stripStageCylinder a₂ t₂ i₂ j₂ q₂).hom ≫ g ≫
        (stripStageCylinder a₃ t₃ i₃ j₃ q₃).inv) =
    (stripStageCylinder a₁ t₁ i₁ j₁ q₁).hom ≫ (f ≫ g) ≫
      (stripStageCylinder a₃ t₃ i₃ j₃ q₃).inv := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Explicit matrix entry of the full forward `stripMatchingCylinder` at every `(σ, τ)`:
it equals `Web.chi (τ = stripColour after turned i j σ false)`. -/
theorem stripMatchingCylinder_hom_apply (after turned i j : Bool) (q : ℤ)
    (hf : hasCircle after turned i j = false) (σ : Fin 3 → Bool) (τ : StripArcs → Bool) :
    (stripMatchingCylinder (P := P) (k := k) after turned i j q hf).hom.val σ τ =
      Web.chi (τ = stripColour after turned i j σ false) := by
  rw [stripMatchingCylinder, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, FoamCat.comp_val,
    eqToHom_comp_val_same (P := P) (k := k)]
  change ((stripStage after turned i j 0).insertMat
      (retainedSite (insertionSites after turned i j 0) 0) ⬝
      (stripStageCylinder (P := P) (k := k) after turned i j q).hom.val) σ τ = _
  rw [Web.insertMat_mul_apply]
  have hadm : (stripStage after turned i j 0).Adm σ := fun a ha => (ha ⟨a, rfl⟩).elim
  rw [Web.chi_pos hadm, one_mul]
  have hinit : Web.extend (σ (retainedSite (insertionSites after turned i j 0) 0)) σ =
      stripInitial after turned i j σ false := by
    simp [stripInitial, hf]
  rw [hinit, stripStageCylinder_hom_apply after turned i j q _
    (stripInitial_adm after turned i j σ false) τ, stripEncode_initial]

/-- Explicit matrix entry of the full inverse `stripMatchingCylinder` at every `(τ, σ)`. -/
theorem stripMatchingCylinder_inv_apply (after turned i j : Bool) (q : ℤ)
    (hf : hasCircle after turned i j = false) (σ : Fin 3 → Bool) (τ : StripArcs → Bool) :
    (stripMatchingCylinder (P := P) (k := k) after turned i j q hf).inv.val τ σ =
      Web.chi (τ = stripColour after turned i j σ false) := by
  have htr : (stripMatchingCylinder (P := P) (k := k) after turned i j q hf).inv.val =
      (stripMatchingCylinder after turned i j q hf).hom.val.transpose := by
    simp only [stripMatchingCylinder, Iso.trans_inv, Iso.trans_hom, FoamCat.comp_val,
      Matrix.transpose_mul, stripStageCylinder_inv_val, transpose_eqToIso_same]
    rfl
  rw [htr, Matrix.transpose_apply, stripMatchingCylinder_hom_apply]

/-- Explicit matrix entry of the full forward `stripCircleCylinder` at every
`(Web.extend t σ, τ)`: it equals `Web.chi (τ = stripColour after turned i j σ t)`. -/
theorem stripCircleCylinder_hom_apply (after turned i j : Bool) (q : ℤ)
    (ht : hasCircle after turned i j = true) (σ : Fin 3 → Bool) (t : Bool)
    (τ : StripArcs → Bool) :
    (stripCircleCylinder (P := P) (k := k) after turned i j q ht).hom.val
        (Web.extend t σ) τ =
      Web.chi (τ = stripColour after turned i j σ t) := by
  simp only [stripCircleCylinder, Iso.trans_hom, eqToIso.hom]
  rw [eqToHom_comp_val_same (P := P) (k := k)]
  have hinit : Web.extend t σ = stripInitial after turned i j σ t := by
    simp [stripInitial, ht]
  rw [hinit, stripStageCylinder_hom_apply after turned i j q _
    (stripInitial_adm after turned i j σ t) τ, stripEncode_initial]

/-- Explicit matrix entry of the full inverse `stripCircleCylinder` at every
`(τ, Web.extend t σ)`. -/
theorem stripCircleCylinder_inv_apply (after turned i j : Bool) (q : ℤ)
    (ht : hasCircle after turned i j = true) (σ : Fin 3 → Bool) (t : Bool)
    (τ : StripArcs → Bool) :
    (stripCircleCylinder (P := P) (k := k) after turned i j q ht).inv.val
        τ (Web.extend t σ) =
      Web.chi (τ = stripColour after turned i j σ t) := by
  have htr : (stripCircleCylinder (P := P) (k := k) after turned i j q ht).inv.val =
      (stripCircleCylinder after turned i j q ht).hom.val.transpose := by
    simp only [stripCircleCylinder, Iso.trans_inv, Iso.trans_hom, FoamCat.comp_val,
      Matrix.transpose_mul, stripStageCylinder_inv_val]
    rw [transpose_eqToIso_same (P := P) (k := k)]
  rw [htr, Matrix.transpose_apply, stripCircleCylinder_hom_apply]

/-! #### 2.4 Direct evaluation bridge between `MM15PlacedEntries` and `MM15RecutEntries` -/

/-- Direct evaluation of the placed front saddle entry on encoded strip colourings,
combining `placedSaddleEntry_diagonal` with `frontSaddle_coefficient`. -/
theorem placedSaddleEntry_diagonal_stripColour (negativeFirst after i j : Bool)
    (σ : Fin 3 → Bool) (t : Bool) :
    let p := frontPigments after i j
    placedSaddleEntry (P := P) (k := k) negativeFirst after i j i j
        (stripColour after false i j σ false) (stripColour after true i j σ t) =
      Web.chi (if hasCircle after true i j then t = σ p.1 else σ p.1 = σ p.2) *
        T2.saddle P (σ p.1) (σ p.2) := by
  rw [placedSaddleEntry_diagonal]
  exact frontSaddle_coefficient after i j σ t

/-- Diagonal `placedSaddleEntry` vanishes between distinct outgoing boundary colourings. -/
theorem placedSaddleEntry_diagonal_off_boundary (negativeFirst after i j : Bool)
    (σ τ : Fin 3 → Bool) (t : Bool) (h : σ ≠ τ) :
    placedSaddleEntry (P := P) (k := k) negativeFirst after i j i j
        (stripColour after false i j σ false) (stripColour after true i j τ t) = 0 := by
  rw [placedSaddleEntry_diagonal]
  have hne : stripColour after false i j σ false ≠ stripColour after true i j τ t := fun heq =>
    h (by
      ext c
      have hc := congrFun heq (stripOut c)
      simpa only [stripColour_stripOut] using hc)
  simp [Web.saddleMat, Matrix.diagonal_apply_ne _ hne]

/-- Direct evaluation of the first crossing placed differential entry on encoded strip
colourings, combining `placedDifferential_first` with `crossingSaddle_coefficient`. -/
theorem placedDifferentialEntry_first_stripColour (negativeFirst after turned j : Bool)
    (σ : Fin 3 → Bool) (s t : Bool) :
    let p := crossingPigments after turned false j
    placedDifferentialEntry (P := P) (k := k) negativeFirst after turned false j true j
        (stripColour after turned false j σ s) (stripColour after turned true j σ t) =
      Web.chi (edgeColourCondition after turned false j σ s t) * (P.r (σ p.1) : R) := by
  rw [placedDifferential_first]
  simpa only [edgeSource, edgeTarget, siteArc, Bool.false_eq_true, ↓reduceIte] using
    crossingSaddle_coefficient (P := P) after turned false j σ s t

/-- Direct evaluation of the second crossing placed differential entry on encoded strip
colourings, combining `placedDifferential_second` with `crossingSaddle_coefficient`
and `crossingSign`. -/
theorem placedDifferentialEntry_second_stripColour (negativeFirst after turned i : Bool)
    (σ : Fin 3 → Bool) (s t : Bool) :
    let p := crossingPigments after turned true i
    placedDifferentialEntry (P := P) (k := k) negativeFirst after turned i false i true
        (stripColour after turned i false σ s) (stripColour after turned i true σ t) =
      crossingSign negativeFirst true i *
        (Web.chi (edgeColourCondition after turned true i σ s t) * (P.r (σ p.1) : R)) := by
  rw [placedDifferential_second]
  have hc := crossingSaddle_coefficient (P := P) after turned true i σ s t
  simp only [edgeSource, edgeTarget, siteArc, ↓reduceIte] at hc
  by_cases h : (negativeFirst == i) = true
  · simp only [h, ↓reduceIte, Matrix.neg_apply, crossingSign, Bool.true_and, neg_one_mul, hc]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, crossingSign, Bool.true_and, one_mul, hc]

/-- The first crossing placed differential vanishes between distinct boundary colourings. -/
theorem placedDifferentialEntry_first_off_boundary (negativeFirst after turned j : Bool)
    (σ τ : Fin 3 → Bool) (s t : Bool) (h : σ ≠ τ) :
    placedDifferentialEntry (P := P) (k := k) negativeFirst after turned false j true j
        (stripColour after turned false j σ s) (stripColour after turned true j τ t) = 0 := by
  rw [placedDifferential_first]
  have hne : stripColour after turned false j σ s ≠ stripColour after turned true j τ t :=
    fun heq => h (by
      ext c
      have hc := congrFun heq (stripOut c)
      simpa only [stripColour_stripOut] using hc)
  simp [Web.saddleMat, Matrix.diagonal_apply_ne _ hne]

/-- The second crossing placed differential vanishes between distinct boundary colourings. -/
theorem placedDifferentialEntry_second_off_boundary (negativeFirst after turned i : Bool)
    (σ τ : Fin 3 → Bool) (s t : Bool) (h : σ ≠ τ) :
    placedDifferentialEntry (P := P) (k := k) negativeFirst after turned i false i true
        (stripColour after turned i false σ s) (stripColour after turned i true τ t) = 0 := by
  rw [placedDifferential_second]
  have hne : stripColour after turned i false σ s ≠ stripColour after turned i true τ t :=
    fun heq => h (by
      ext c
      have hc := congrFun heq (stripOut c)
      simpa only [stripColour_stripOut] using hc)
  by_cases hb : (negativeFirst == i) = true
  · simp [hb, Web.saddleMat, Matrix.diagonal_apply_ne _ hne]
  · simp [hb, Web.saddleMat, Matrix.diagonal_apply_ne _ hne]

/-- The recut cube preserves the homological degree `stripDegree` at every summand. -/
theorem recutCube_deg_eq (negativeFirst after turned : Bool)
    (p : (recutCube (P := P) (k := k) negativeFirst after turned).X.ι) :
    (recutCube (P := P) (k := k) negativeFirst after turned).deg p =
      stripDegree p.1.1 p.1.2 := by
  have hv : placedIndexEquiv (P := P) (k := k) negativeFirst after turned p.1 =
      stripVertex negativeFirst after turned p.1.1 p.1.2 := by
    cases negativeFirst <;> cases after <;> rfl
  change ((saddleContext (P := P) (k := k) negativeFirst after).plug
    (.flat (if turned then front after else strip))).complex.deg
    (placedIndexEquiv negativeFirst after turned p.1) = stripDegree p.1.1 p.1.2
  rw [hv]
  exact placed_degree negativeFirst after turned p.1.1 p.1.2

/-! #### 2.5 Bundled Section 2 package -/

/-- Section 2 bundled package unifying `MM15Placement`, `MM15PlacedEntries`, `MM15Recut`,
and `MM15RecutEntries` for a fixed pigment system `P`, base ring `k`, and crossing order
`negativeFirst`. -/
structure PlacementRecutEntriesPackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] (negativeFirst : Bool) where
  /-- Both through and turnback placed diagrams retain exactly 2 crossings. -/
  crossings_count : ∀ after : Bool,
    ((throughDiagram (P := P) (k := k) negativeFirst after).crossings,
      (turnbackDiagram (P := P) (k := k) negativeFirst after).crossings) = (2, 2)
  /-- Explicit chain isomorphisms from all 4 placed diagram cubes to their recut presentations. -/
  recutIso : ∀ (after turned : Bool),
    ((saddleContext (P := P) (k := k) negativeFirst after).plug
      (.flat (if turned then front after else strip))).complex ≅
      recutCube (P := P) (k := k) negativeFirst after turned
  /-- Exact circle census: through cubes have 0 circles, turnback cubes have 1 unique circle. -/
  circle_census : ∀ (after turned : Bool),
    (Finset.univ.filter fun p : Bool × Bool => hasCircle after turned p.1 p.2 = true).card =
      if turned then 1 else 0
  /-- Surjectivity of `stripColour` onto all admissible colourings of `placedWeb`. -/
  adm_complete : ∀ (after turned i j : Bool) (ω : StripArcs → Bool),
    (placedWeb after turned i j).Adm ω →
      ∃ t : Bool, ω = stripColour after turned i j (ω ∘ stripOut) t
  /-- Matrix evaluation of the full circle-free matching recut cylinder. -/
  matchingCylinder_eval : ∀ (after turned i j : Bool) (q : ℤ)
    (hf : hasCircle after turned i j = false) (σ : Fin 3 → Bool) (τ : StripArcs → Bool),
    (stripMatchingCylinder (P := P) (k := k) after turned i j q hf).hom.val σ τ =
      Web.chi (τ = stripColour after turned i j σ false)
  /-- Matrix evaluation of the full circle-bearing recut cylinder. -/
  circleCylinder_eval : ∀ (after turned i j : Bool) (q : ℤ)
    (ht : hasCircle after turned i j = true) (σ : Fin 3 → Bool) (t : Bool)
    (τ : StripArcs → Bool),
    (stripCircleCylinder (P := P) (k := k) after turned i j q ht).hom.val
        (Web.extend t σ) τ =
      Web.chi (τ = stripColour after turned i j σ t)
  /-- Direct evaluation of the diagonal placed front saddle entry on encoded strip colourings. -/
  placedSaddle_eval : ∀ (after i j : Bool) (σ : Fin 3 → Bool) (t : Bool),
    let p := frontPigments after i j
    placedSaddleEntry (P := P) (k := k) negativeFirst after i j i j
        (stripColour after false i j σ false) (stripColour after true i j σ t) =
      Web.chi (if hasCircle after true i j then t = σ p.1 else σ p.1 = σ p.2) *
        T2.saddle P (σ p.1) (σ p.2)
  /-- Direct evaluation of the first crossing placed differential on encoded strip colourings. -/
  placedDiff_first_eval : ∀ (after turned j : Bool) (σ : Fin 3 → Bool) (s t : Bool),
    let p := crossingPigments after turned false j
    placedDifferentialEntry (P := P) (k := k) negativeFirst after turned false j true j
        (stripColour after turned false j σ s) (stripColour after turned true j σ t) =
      Web.chi (edgeColourCondition after turned false j σ s t) * (P.r (σ p.1) : R)
  /-- Direct evaluation of the second crossing placed differential on encoded strip colourings. -/
  placedDiff_second_eval : ∀ (after turned i : Bool) (σ : Fin 3 → Bool) (s t : Bool),
    let p := crossingPigments after turned true i
    placedDifferentialEntry (P := P) (k := k) negativeFirst after turned i false i true
        (stripColour after turned i false σ s) (stripColour after turned i true σ t) =
      crossingSign negativeFirst true i *
        (Web.chi (edgeColourCondition after turned true i σ s t) * (P.r (σ p.1) : R))

/-- Canonical constructor for Section 2's `PlacementRecutEntriesPackage`. -/
def placementRecutEntriesPackage (negativeFirst : Bool) :
    PlacementRecutEntriesPackage P k negativeFirst where
  crossings_count := placed_crossings negativeFirst
  recutIso := recutCubeIso negativeFirst
  circle_census := hasCircle_count
  adm_complete := stripColour_surjective_adm
  matchingCylinder_eval := stripMatchingCylinder_hom_apply
  circleCylinder_eval := stripCircleCylinder_hom_apply
  placedSaddle_eval := placedSaddleEntry_diagonal_stripColour negativeFirst
  placedDiff_first_eval := placedDifferentialEntry_first_stripColour negativeFirst
  placedDiff_second_eval := placedDifferentialEntry_second_stripColour negativeFirst

end PlacementRecutEntries

/-! ### Section 3: MM15 Cube Isomorphism & Front-Saddle Comparison Package -/

section CubeIsoSaddleComparison

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 3.1 Complete `recutSaddleEntry` boundary and split analysis (`MM15SaddleComparison`) -/

private theorem stripInitial_bdOut_aux (after turned i j : Bool) (σ : Fin 3 → Bool) (s : Bool) :
    (stripStage after turned i j 1).bdOut (stripInitial after turned i j σ s) = σ := by
  cases h : hasCircle after turned i j <;>
    simp [stripStage, stripInitial, h, Web.subdivide, Web.addCircle, Web.extend] <;> rfl

/-- The recut front saddle vanishes between distinct outgoing boundary colourings,
including at the circle-bearing vertices. -/
theorem recutSaddleEntry_off_boundary (negativeFirst after i j : Bool)
    (σ τ : Fin 3 → Bool) (t : Bool) (h : σ ≠ τ) :
    (recutSaddleEntry (P := P) (k := k) negativeFirst after i j).val
        (stripInitial after false i j σ false) (stripInitial after true i j τ t) = 0 :=
  Classical.byContradiction fun hn => h (by
    let f := recutSaddleEntry (P := P) (k := k) negativeFirst after i j
    have hc := f.property.supported
      (stripInitial after false i j σ false) (stripInitial after true i j τ t) hn
    simpa only [stripStageObj, stripInitial_bdOut_aux] using hc.2.2.1)

/-- On every circle-free smoothing vertex, `recutSaddleEntry` evaluates directly to
`T2.saddle P (σ p.1) (σ p.2)` where `p = frontPigments after i j`. -/
theorem recutSaddleEntry_noCircle_eval (negativeFirst after i j : Bool)
    (h : hasCircle after true i j = false) (σ : Fin 3 → Bool) (t : Bool) :
    let p := frontPigments after i j
    (recutSaddleEntry (P := P) (k := k) negativeFirst after i j).val
        (stripInitial after false i j σ false) (stripInitial after true i j σ t) =
      T2.saddle P (σ p.1) (σ p.2) := by
  dsimp only
  rw [recutSaddleEntry_coefficient, h]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases he : σ (frontPigments after i j).1 = σ (frontPigments after i j).2 <;>
    simp [Web.chi, T2.saddle, he]

/-- Restates `recutSaddleEntry_split` directly in terms of `MM15Differential.circleWeight`,
bridging `MM15SaddleComparison` and `MM15Differential`. -/
theorem recutSaddleEntry_split_circleWeight (negativeFirst after i j b : Bool)
    (σ : Fin 3 → Bool) (h : hasCircle after true i j = true) :
    let p := σ (frontPigments after i j).1
    (∑ t : Bool, (recutSaddleEntry (P := P) (k := k) negativeFirst after i j).val
        (stripInitial after false i j σ false) (stripInitial after true i j σ t) *
        circleWeight (P := P) t (!b)) =
      if b then 1 else T2.dot P p := by
  simpa only [circleWeight, mul_assoc, Bool.not_eq_true',
    show ∀ t : Bool, (if b = false then T2.dot P t else 1) =
      (if b = true then 1 else T2.dot P t) by intro t; cases b <;> rfl] using
    recutSaddleEntry_split (P := P) (k := k) negativeFirst after i j b σ h

/-- Before-side circle split at `(false, true)`: the cap-weighted sum evaluates to
`T2.dot P (σ 0)` (undotted cup, `b = false`) or `1` (dotted cup, `b = true`). -/
theorem recutSaddleEntry_before_circle_split (negativeFirst b : Bool) (σ : Fin 3 → Bool) :
    (∑ t : Bool, (recutSaddleEntry (P := P) (k := k) negativeFirst false false true).val
        (stripInitial false false false true σ false)
        (stripInitial false true false true σ t) * circleWeight (P := P) t (!b)) =
      if b then 1 else T2.dot P (σ 0) :=
  recutSaddleEntry_split_circleWeight negativeFirst false false true b σ rfl

/-- After-side circle split at `(true, false)`: the cap-weighted sum evaluates to
`T2.dot P (σ 1)` (undotted cup, `b = false`) or `1` (dotted cup, `b = true`). -/
theorem recutSaddleEntry_after_circle_split (negativeFirst b : Bool) (σ : Fin 3 → Bool) :
    (∑ t : Bool, (recutSaddleEntry (P := P) (k := k) negativeFirst true true false).val
        (stripInitial true false true false σ false)
        (stripInitial true true true false σ t) * circleWeight (P := P) t (!b)) =
      if b then 1 else T2.dot P (σ 1) :=
  recutSaddleEntry_split_circleWeight negativeFirst true true false b σ rfl

/-! #### 3.2 Placed cube isomorphism conjugation and through-placement swap (`MM15CubeIso`) -/

/-- Explicit chain isomorphism comparing the two placements of the flat front disk on the
through cube, factored through `braidCube`. -/
def placedThroughSwapIso (negativeFirst : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst false).complex ≅
      (throughDiagram negativeFirst true).complex :=
  placedThroughIso negativeFirst false ≪≫ (placedThroughIso negativeFirst true).symm

/-- `placedThroughSwapIso.hom` intertwines `placedThroughIso` on the two placements. -/
theorem placedThroughSwapIso_hom_comp (negativeFirst : Bool) :
    (placedThroughSwapIso (P := P) (k := k) negativeFirst).hom ≫
      (placedThroughIso negativeFirst true).hom =
      (placedThroughIso negativeFirst false).hom := by
  simp [placedThroughSwapIso]

/-- `placedThroughSwapIso.inv` intertwines `placedThroughIso` in the reverse direction. -/
theorem placedThroughSwapIso_inv_comp (negativeFirst : Bool) :
    (placedThroughSwapIso (P := P) (k := k) negativeFirst).inv ≫
      (placedThroughIso negativeFirst false).hom =
      (placedThroughIso negativeFirst true).hom := by
  simp [placedThroughSwapIso]

/-- Commutative-square form of `placedSaddle_before_eq`. -/
theorem placedSaddle_before_hom_comm (negativeFirst : Bool) :
    placedSaddle (P := P) (k := k) negativeFirst false ≫ (placedBeforeIso negativeFirst).hom =
      (placedThroughIso negativeFirst false).hom ≫ beforeSaddleMap negativeFirst := by
  rw [← placedSaddle_before_eq negativeFirst, ← Category.assoc, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- Reconstructed form of `placedSaddle negativeFirst false` from `beforeSaddleMap`. -/
theorem placedSaddle_before_eq_conj (negativeFirst : Bool) :
    placedSaddle (P := P) (k := k) negativeFirst false =
      (placedThroughIso negativeFirst false).hom ≫ beforeSaddleMap negativeFirst ≫
        (placedBeforeIso negativeFirst).inv := by
  rw [← Category.assoc, ← placedSaddle_before_hom_comm negativeFirst, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Commutative-square form of `placedSaddle_after_eq`. -/
theorem placedSaddle_after_hom_comm (negativeFirst : Bool) :
    placedSaddle (P := P) (k := k) negativeFirst true ≫ (placedAfterIso negativeFirst).hom =
      (placedThroughIso negativeFirst true).hom ≫ afterSaddleMap negativeFirst := by
  rw [← placedSaddle_after_eq negativeFirst, ← Category.assoc, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-- Reconstructed form of `placedSaddle negativeFirst true` from `afterSaddleMap`. -/
theorem placedSaddle_after_eq_conj (negativeFirst : Bool) :
    placedSaddle (P := P) (k := k) negativeFirst true =
      (placedThroughIso negativeFirst true).hom ≫ afterSaddleMap negativeFirst ≫
        (placedAfterIso negativeFirst).inv := by
  rw [← Category.assoc, ← placedSaddle_after_hom_comm negativeFirst, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-! #### 3.3 Explicit homotopy conjugation and actual placed R2 contractions -/

/-- Explicit conjugation of a `Cx.Homotopy` along chain isomorphisms on source and target. -/
def homotopyConjugate {A : Type*} [Category A] [Preadditive A] {K L U V : Cx A}
    {φ ψ : U ⟶ V} (H : Cx.Homotopy φ ψ) (eL : K ≅ U) (eR : L ≅ V) :
    Cx.Homotopy (eL.hom ≫ φ ≫ eR.inv) (eL.hom ≫ ψ ≫ eR.inv) where
  h := eL.hom.f ≫ H.h ≫ eR.inv.f
  deg := ((eL.hom.deg.comp (H.deg.comp eR.inv.deg)).of_eq (by omega))
  eq := by
    have hL : K.d ≫ eL.hom.f = eL.hom.f ≫ U.d := eL.hom.comm
    have hR : V.d ≫ eR.inv.f = eR.inv.f ≫ L.d := eR.inv.comm
    rw [Cx.comp_f, Cx.comp_f, Cx.comp_f, Cx.comp_f, H.eq]
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [← Category.assoc K.d eL.hom.f, hL, Category.assoc, hR]

/-- Transport a `Cx.Homotopy` along equalities of its two endpoint chain maps. -/
def homotopyCast {A : Type*} [Category A] [Preadditive A] {K L : Cx A}
    {φ φ' ψ ψ' : K ⟶ L} (H : Cx.Homotopy φ ψ) (hφ : φ = φ') (hψ : ψ = ψ') :
    Cx.Homotopy φ' ψ' where
  h := H.h
  deg := H.deg
  eq := by subst hφ; subst hψ; exact H.eq

/-- Actual before-side R2 projection directly on `(turnbackDiagram negativeFirst false).complex`. -/
def placedBeforeProj (negativeFirst : Bool) :
    (turnbackDiagram (P := P) (k := k) negativeFirst false).complex ⟶ survivorCube :=
  (placedBeforeIso negativeFirst).hom ≫ beforeProjection negativeFirst

/-- Actual before-side R2 inclusion into `(turnbackDiagram negativeFirst false).complex`. -/
def placedBeforeIncl (negativeFirst : Bool) :
    survivorCube ⟶ (turnbackDiagram (P := P) (k := k) negativeFirst false).complex :=
  beforeInclusion negativeFirst ≫ (placedBeforeIso negativeFirst).inv

/-- Actual after-side R2 projection directly on `(turnbackDiagram negativeFirst true).complex`. -/
def placedAfterProj (negativeFirst : Bool) :
    (turnbackDiagram (P := P) (k := k) negativeFirst true).complex ⟶ survivorCube :=
  (placedAfterIso negativeFirst).hom ≫ afterProjection negativeFirst

/-- Actual after-side R2 inclusion directly into `(turnbackDiagram negativeFirst true).complex`. -/
def placedAfterIncl (negativeFirst : Bool) :
    survivorCube ⟶ (turnbackDiagram (P := P) (k := k) negativeFirst true).complex :=
  afterInclusion negativeFirst ≫ (placedAfterIso negativeFirst).inv

/-- Strict round-trip identity for the placed before-side R2 contraction. -/
theorem placedBeforeR2_roundTrip (negativeFirst : Bool) :
    placedBeforeIncl (P := P) (k := k) negativeFirst ≫ placedBeforeProj negativeFirst =
      𝟙 survivorCube := by
  simp only [placedBeforeIncl, placedBeforeProj, Category.assoc, Iso.inv_hom_id_assoc,
    before_roundTrip]

/-- Strict round-trip identity for the placed after-side R2 contraction. -/
theorem placedAfterR2_roundTrip (negativeFirst : Bool) :
    placedAfterIncl (P := P) (k := k) negativeFirst ≫ placedAfterProj negativeFirst =
      𝟙 survivorCube := by
  simp only [placedAfterIncl, placedAfterProj, Category.assoc, Iso.inv_hom_id_assoc,
    after_roundTrip]

/-- Explicit contracting homotopy directly on `(turnbackDiagram negativeFirst false).complex`. -/
def placedBeforeContraction (negativeFirst : Bool) :
    Cx.Homotopy
      (placedBeforeProj (P := P) (k := k) negativeFirst ≫ placedBeforeIncl negativeFirst)
      (𝟙 (turnbackDiagram negativeFirst false).complex) :=
  homotopyCast
    (homotopyConjugate (beforeContraction negativeFirst)
      (placedBeforeIso negativeFirst) (placedBeforeIso negativeFirst))
    (by simp [placedBeforeProj, placedBeforeIncl, Category.assoc])
    (by simp)

/-- Explicit contracting homotopy directly on `(turnbackDiagram negativeFirst true).complex`. -/
def placedAfterContraction (negativeFirst : Bool) :
    Cx.Homotopy
      (placedAfterProj (P := P) (k := k) negativeFirst ≫ placedAfterIncl negativeFirst)
      (𝟙 (turnbackDiagram negativeFirst true).complex) :=
  homotopyCast
    (homotopyConjugate (afterContraction negativeFirst)
      (placedAfterIso negativeFirst) (placedAfterIso negativeFirst))
    (by simp [placedAfterProj, placedAfterIncl, Category.assoc])
    (by simp)

/-- All three SDR side conditions (`h p = 0`, `i h = 0`, `h h = 0`) lifted directly to
`(turnbackDiagram negativeFirst false).complex`. -/
theorem placedBeforeR2_sdr (negativeFirst : Bool) :
    (placedBeforeContraction (P := P) (k := k) negativeFirst).h ≫
        (placedBeforeProj (P := P) (k := k) negativeFirst).f = 0 ∧
      (placedBeforeIncl (P := P) (k := k) negativeFirst).f ≫
        (placedBeforeContraction (P := P) (k := k) negativeFirst).h = 0 ∧
      (placedBeforeContraction (P := P) (k := k) negativeFirst).h ≫
        (placedBeforeContraction (P := P) (k := k) negativeFirst).h = 0 := by
  have hinv_hom : (placedBeforeIso (P := P) (k := k) negativeFirst).inv.f ≫
      (placedBeforeIso negativeFirst).hom.f = 𝟙 (beforeCube negativeFirst).X :=
    congrArg Cx.Hom.f (placedBeforeIso negativeFirst).inv_hom_id
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [placedBeforeContraction, homotopyCast, homotopyConjugate, placedBeforeProj,
      Cx.comp_f]
    rw [Category.assoc, Category.assoc, ← Category.assoc (placedBeforeIso negativeFirst).inv.f,
      hinv_hom, Category.id_comp,
      show (beforeContraction (P := P) (k := k) negativeFirst).h ≫
        (beforeProjection negativeFirst).f = 0 from beforeContraction_comp_proj negativeFirst,
      Limits.comp_zero]
  · dsimp only [placedBeforeContraction, homotopyCast, homotopyConjugate, placedBeforeIncl,
      Cx.comp_f]
    rw [Category.assoc, ← Category.assoc (placedBeforeIso negativeFirst).inv.f, hinv_hom,
      Category.id_comp, ← Category.assoc (beforeInclusion negativeFirst).f,
      show (beforeInclusion (P := P) (k := k) negativeFirst).f ≫
        (beforeContraction negativeFirst).h = 0 from beforeInclusion_comp_contraction negativeFirst,
      Limits.zero_comp]
  · dsimp only [placedBeforeContraction, homotopyCast, homotopyConjugate]
    rw [Category.assoc, Category.assoc, ← Category.assoc (placedBeforeIso negativeFirst).inv.f,
      hinv_hom, Category.id_comp, ← Category.assoc (beforeContraction negativeFirst).h,
      show (beforeContraction (P := P) (k := k) negativeFirst).h ≫
        (beforeContraction negativeFirst).h = 0 from beforeContraction_sq negativeFirst,
      Limits.zero_comp, Limits.comp_zero]

/-- All three SDR side conditions (`h p = 0`, `i h = 0`, `h h = 0`) lifted directly to
`(turnbackDiagram negativeFirst true).complex`. -/
theorem placedAfterR2_sdr (negativeFirst : Bool) :
    (placedAfterContraction (P := P) (k := k) negativeFirst).h ≫
        (placedAfterProj (P := P) (k := k) negativeFirst).f = 0 ∧
      (placedAfterIncl (P := P) (k := k) negativeFirst).f ≫
        (placedAfterContraction (P := P) (k := k) negativeFirst).h = 0 ∧
      (placedAfterContraction (P := P) (k := k) negativeFirst).h ≫
        (placedAfterContraction (P := P) (k := k) negativeFirst).h = 0 := by
  have hinv_hom : (placedAfterIso (P := P) (k := k) negativeFirst).inv.f ≫
      (placedAfterIso negativeFirst).hom.f = 𝟙 (afterCube negativeFirst).X :=
    congrArg Cx.Hom.f (placedAfterIso negativeFirst).inv_hom_id
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [placedAfterContraction, homotopyCast, homotopyConjugate, placedAfterProj,
      Cx.comp_f]
    rw [Category.assoc, Category.assoc, ← Category.assoc (placedAfterIso negativeFirst).inv.f,
      hinv_hom, Category.id_comp,
      show (afterContraction (P := P) (k := k) negativeFirst).h ≫
        (afterProjection negativeFirst).f = 0 from afterContraction_comp_proj negativeFirst,
      Limits.comp_zero]
  · dsimp only [placedAfterContraction, homotopyCast, homotopyConjugate, placedAfterIncl,
      Cx.comp_f]
    rw [Category.assoc, ← Category.assoc (placedAfterIso negativeFirst).inv.f, hinv_hom,
      Category.id_comp, ← Category.assoc (afterInclusion negativeFirst).f,
      show (afterInclusion (P := P) (k := k) negativeFirst).f ≫
        (afterContraction negativeFirst).h = 0 from afterInclusion_comp_contraction negativeFirst,
      Limits.zero_comp]
  · dsimp only [placedAfterContraction, homotopyCast, homotopyConjugate]
    rw [Category.assoc, Category.assoc, ← Category.assoc (placedAfterIso negativeFirst).inv.f,
      hinv_hom, Category.id_comp, ← Category.assoc (afterContraction negativeFirst).h,
      show (afterContraction (P := P) (k := k) negativeFirst).h ≫
        (afterContraction negativeFirst).h = 0 from afterContraction_sq negativeFirst,
      Limits.zero_comp, Limits.comp_zero]

/-- Actual R2 homotopy equivalence directly on `(turnbackDiagram negativeFirst false).complex`. -/
def placedBeforeR2 (negativeFirst : Bool) :
    Cx.HEquiv (turnbackDiagram (P := P) (k := k) negativeFirst false).complex survivorCube where
  hom := placedBeforeProj negativeFirst
  inv := placedBeforeIncl negativeFirst
  hom_inv := ⟨placedBeforeContraction negativeFirst⟩
  inv_hom := .of_eq (placedBeforeR2_roundTrip negativeFirst)

/-- Actual R2 homotopy equivalence directly on `(turnbackDiagram negativeFirst true).complex`. -/
def placedAfterR2 (negativeFirst : Bool) :
    Cx.HEquiv (turnbackDiagram (P := P) (k := k) negativeFirst true).complex survivorCube where
  hom := placedAfterProj negativeFirst
  inv := placedAfterIncl negativeFirst
  hom_inv := ⟨placedAfterContraction negativeFirst⟩
  inv_hom := .of_eq (placedAfterR2_roundTrip negativeFirst)

/-- Direct homotopy equivalence between the two placed turnback diagram complexes,
factoring through `survivorCube`. -/
def placedTurnbackEquiv (negativeFirst : Bool) :
    Cx.HEquiv (turnbackDiagram (P := P) (k := k) negativeFirst false).complex
      (turnbackDiagram negativeFirst true).complex :=
  (placedBeforeR2 negativeFirst).trans (placedAfterR2 negativeFirst).symm

/-! #### 3.4 Actual placed MM15 homotopy and exact placed reduced comparison -/

/-- The placed via-R2 path from `(throughDiagram negativeFirst true).complex` to
`(turnbackDiagram negativeFirst true).complex`: swap through placement, apply the
before-braid saddle, contract the before bigon, and reinsert the after bigon. -/
def placedViaR2Path (negativeFirst : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst true).complex ⟶
      (turnbackDiagram negativeFirst true).complex :=
  (placedThroughSwapIso negativeFirst).inv ≫ placedSaddle negativeFirst false ≫
    (placedBeforeR2 negativeFirst).hom ≫ (placedAfterR2 negativeFirst).inv

/-- Under `placedThroughIso` and `placedAfterIso`, `placedViaR2Path` coincides with `viaR2`. -/
theorem placedViaR2Path_coord (negativeFirst : Bool) :
    (placedThroughIso (P := P) (k := k) negativeFirst true).inv ≫
      placedViaR2Path negativeFirst ≫ (placedAfterIso negativeFirst).hom =
      viaR2 negativeFirst := by
  simp only [placedViaR2Path, placedBeforeR2, placedAfterR2, placedBeforeProj, placedAfterIncl,
    placedThroughSwapIso, Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]
  have hb := placedSaddle_before_eq (P := P) (k := k) negativeFirst
  rw [← Category.assoc (placedSaddle negativeFirst false) (placedBeforeIso negativeFirst).hom,
    ← Category.assoc (placedThroughIso negativeFirst false).inv, hb]
  rfl

/-- Reconstructed form of `placedViaR2Path` from `viaR2`. -/
theorem placedViaR2Path_eq_conj (negativeFirst : Bool) :
    placedViaR2Path (P := P) (k := k) negativeFirst =
      (placedThroughIso negativeFirst true).hom ≫ viaR2 negativeFirst ≫
        (placedAfterIso negativeFirst).inv := by
  rw [← placedViaR2Path_coord negativeFirst, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- Flagship placed MM15 homotopy: an explicit `Cx.Homotopy` directly between the actual
placed saddle `placedSaddle negativeFirst true` and `placedViaR2Path negativeFirst` on the
placed diagram complexes. -/
def placedMM15Homotopy (negativeFirst : Bool) :
    Cx.Homotopy (placedSaddle (P := P) (k := k) negativeFirst true)
      (placedViaR2Path negativeFirst) :=
  homotopyCast
    (homotopyConjugate (normalizedHomotopy negativeFirst)
      (placedThroughIso negativeFirst true) (placedAfterIso negativeFirst))
    (placedSaddle_after_eq_conj negativeFirst).symm
    (placedViaR2Path_eq_conj negativeFirst).symm

/-- The placed MM15 homotopy matrix is strictly annihilated by the placed after-side
R2 projection. -/
theorem placedMM15Homotopy_annihilated (negativeFirst : Bool) :
    (placedMM15Homotopy (P := P) (k := k) negativeFirst).h ≫
      (placedAfterR2 negativeFirst).hom.f = 0 := by
  have hinv_hom : (placedAfterIso (P := P) (k := k) negativeFirst).inv.f ≫
      (placedAfterIso negativeFirst).hom.f = 𝟙 (afterCube negativeFirst).X :=
    congrArg Cx.Hom.f (placedAfterIso negativeFirst).inv_hom_id
  dsimp only [placedMM15Homotopy, homotopyCast, homotopyConjugate, placedAfterR2,
    placedAfterProj, Cx.comp_f]
  simp only [Category.assoc, ← Category.assoc (placedAfterIso negativeFirst).inv.f,
    hinv_hom, Category.id_comp]
  rw [show (normalizedHomotopy (P := P) (k := k) negativeFirst).h ≫
      (afterProjection negativeFirst).f = 0 from
      saddleHomotopyBlocks_comp_afterProjectionBlocks negativeFirst,
    Limits.comp_zero]

/-- Identification of the conjugated reverse MM15 path with the placed diagram composite. -/
theorem placedMM15Reverse_lhs (negativeFirst : Bool) :
    (placedThroughIso (P := P) (k := k) negativeFirst false).hom ≫
        (afterSaddleMap negativeFirst ≫ (beforeToAfterEquiv negativeFirst).inv) ≫
        (placedBeforeIso negativeFirst).inv =
      (placedThroughSwapIso negativeFirst).hom ≫
        placedSaddle negativeFirst true ≫ (placedTurnbackEquiv negativeFirst).inv := by
  have h1 : (placedTurnbackEquiv (P := P) (k := k) negativeFirst).inv =
      placedAfterProj negativeFirst ≫ placedBeforeIncl negativeFirst := rfl
  have h2 : (beforeToAfterEquiv (P := P) (k := k) negativeFirst).inv =
      afterProjection negativeFirst ≫ beforeInclusion negativeFirst := rfl
  rw [h1, h2]
  simp only [placedAfterProj, placedBeforeIncl, placedThroughSwapIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc]
  rw [← Category.assoc (placedSaddle negativeFirst true) (placedAfterIso negativeFirst).hom,
    placedSaddle_after_hom_comm negativeFirst, Category.assoc, Iso.inv_hom_id_assoc]

/-- Reverse-direction placed MM15 homotopy directly on the before-turnback diagram complex. -/
def placedMM15ReverseHomotopy (negativeFirst : Bool) :
    Cx.Homotopy
      ((placedThroughSwapIso (P := P) (k := k) negativeFirst).hom ≫
        placedSaddle negativeFirst true ≫ (placedTurnbackEquiv negativeFirst).inv)
      (placedSaddle negativeFirst false) :=
  homotopyCast
    (homotopyConjugate (reverseSaddleHomotopy negativeFirst)
      (placedThroughIso negativeFirst false) (placedBeforeIso negativeFirst))
    (placedMM15Reverse_lhs negativeFirst)
    (placedSaddle_before_eq_conj negativeFirst).symm

/-- Exact placed reduced cone comparison on `(throughDiagram negativeFirst true).complex`:
both placed saddles agree identically after R2 contraction onto `survivorCube`. -/
theorem placedReducedCone_eq (negativeFirst : Bool) :
    (placedThroughSwapIso (P := P) (k := k) negativeFirst).inv ≫
      placedSaddle negativeFirst false ≫ (placedBeforeR2 negativeFirst).hom =
      placedSaddle negativeFirst true ≫ (placedAfterR2 negativeFirst).hom := by
  simp only [placedThroughSwapIso, Iso.trans_inv, Iso.symm_inv, placedBeforeR2, placedAfterR2,
    placedBeforeProj, placedAfterProj, Category.assoc]
  rw [← Category.assoc (placedSaddle negativeFirst false), placedSaddle_before_hom_comm,
    ← Category.assoc (placedSaddle negativeFirst true), placedSaddle_after_hom_comm,
    Category.assoc, Iso.inv_hom_id_assoc, Category.assoc, reducedConeMap_eq negativeFirst]

/-- Symmetric form of the exact placed reduced cone comparison on
`(throughDiagram negativeFirst false).complex`. -/
theorem placedReducedCone_eq_before (negativeFirst : Bool) :
    placedSaddle (P := P) (k := k) negativeFirst false ≫ (placedBeforeR2 negativeFirst).hom =
      (placedThroughSwapIso negativeFirst).hom ≫
        placedSaddle negativeFirst true ≫ (placedAfterR2 negativeFirst).hom := by
  rw [← placedReducedCone_eq negativeFirst, ← Category.assoc, ← Category.assoc,
    Iso.hom_inv_id, Category.id_comp]

/-! #### 3.5 Bundled Section 3 package -/

/-- Section 3 bundled package unifying `MM15CubeIso` and `MM15SaddleComparison` for a fixed
pigment system `P`, base ring `k`, and crossing order `negativeFirst`. -/
structure CubeIsoSaddleComparisonPackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] (negativeFirst : Bool) where
  /-- Placed through cube isomorphisms for both placements. -/
  throughIso : ∀ after : Bool,
    (throughDiagram (P := P) (k := k) negativeFirst after).complex ≅ braidCube negativeFirst
  /-- Placed before-turnback cube isomorphism. -/
  beforeIso :
    (turnbackDiagram (P := P) (k := k) negativeFirst false).complex ≅ beforeCube negativeFirst
  /-- Placed after-turnback cube isomorphism. -/
  afterIso :
    (turnbackDiagram (P := P) (k := k) negativeFirst true).complex ≅ afterCube negativeFirst
  /-- Through-placement swap isomorphism. -/
  throughSwap :
    (throughDiagram (P := P) (k := k) negativeFirst false).complex ≅
      (throughDiagram negativeFirst true).complex
  /-- Placed before-side R2 homotopy equivalence. -/
  r2BeforePlaced :
    Cx.HEquiv (turnbackDiagram (P := P) (k := k) negativeFirst false).complex survivorCube
  /-- Placed after-side R2 homotopy equivalence. -/
  r2AfterPlaced :
    Cx.HEquiv (turnbackDiagram (P := P) (k := k) negativeFirst true).complex survivorCube
  /-- Explicit forward MM15 homotopy directly on the placed diagram complexes. -/
  placedHomotopy :
    Cx.Homotopy (placedSaddle (P := P) (k := k) negativeFirst true)
      (placedViaR2Path negativeFirst)
  /-- Explicit reverse MM15 homotopy directly on the placed diagram complexes. -/
  placedReverseHomotopy :
    Cx.Homotopy
      ((placedThroughSwapIso (P := P) (k := k) negativeFirst).hom ≫
        placedSaddle negativeFirst true ≫ (placedTurnbackEquiv negativeFirst).inv)
      (placedSaddle negativeFirst false)
  /-- Identification of placed before-braid saddle with `beforeSaddleMap`. -/
  saddle_before_eq :
    (placedThroughIso (P := P) (k := k) negativeFirst false).inv ≫
      placedSaddle negativeFirst false ≫ (placedBeforeIso negativeFirst).hom =
      beforeSaddleMap negativeFirst
  /-- Identification of placed after-braid saddle with `afterSaddleMap`. -/
  saddle_after_eq :
    (placedThroughIso (P := P) (k := k) negativeFirst true).inv ≫
      placedSaddle negativeFirst true ≫ (placedAfterIso negativeFirst).hom =
      afterSaddleMap negativeFirst
  /-- Exact placed reduced cone comparison on the actual diagram complexes. -/
  placed_reduced_eq :
    (placedThroughSwapIso (P := P) (k := k) negativeFirst).inv ≫
      placedSaddle negativeFirst false ≫ (placedBeforeR2 negativeFirst).hom =
      placedSaddle negativeFirst true ≫ (placedAfterR2 negativeFirst).hom
  /-- Off-boundary vanishing of `recutSaddleEntry`. -/
  recutSaddle_off_bd : ∀ (after i j : Bool) (σ τ : Fin 3 → Bool) (t : Bool), σ ≠ τ →
    (recutSaddleEntry (P := P) (k := k) negativeFirst after i j).val
        (stripInitial after false i j σ false) (stripInitial after true i j τ t) = 0
  /-- Circle-split evaluation of `recutSaddleEntry` via `circleWeight`. -/
  recutSaddle_split : ∀ (after i j b : Bool) (σ : Fin 3 → Bool),
    hasCircle after true i j = true →
    (∑ t : Bool, (recutSaddleEntry (P := P) (k := k) negativeFirst after i j).val
        (stripInitial after false i j σ false) (stripInitial after true i j σ t) *
        circleWeight (P := P) t (!b)) =
      if b then 1 else T2.dot P (σ (frontPigments after i j).1)

/-- Canonical constructor for Section 3's `CubeIsoSaddleComparisonPackage`. -/
def cubeIsoSaddleComparisonPackage (negativeFirst : Bool) :
    CubeIsoSaddleComparisonPackage P k negativeFirst where
  throughIso := placedThroughIso negativeFirst
  beforeIso := placedBeforeIso negativeFirst
  afterIso := placedAfterIso negativeFirst
  throughSwap := placedThroughSwapIso negativeFirst
  r2BeforePlaced := placedBeforeR2 negativeFirst
  r2AfterPlaced := placedAfterR2 negativeFirst
  placedHomotopy := placedMM15Homotopy negativeFirst
  placedReverseHomotopy := placedMM15ReverseHomotopy negativeFirst
  saddle_before_eq := placedSaddle_before_eq negativeFirst
  saddle_after_eq := placedSaddle_after_eq negativeFirst
  placed_reduced_eq := placedReducedCone_eq negativeFirst
  recutSaddle_off_bd := recutSaddleEntry_off_boundary negativeFirst
  recutSaddle_split := recutSaddleEntry_split_circleWeight negativeFirst

end CubeIsoSaddleComparison

/-! ### Section 4: MM15 Reduced Cone & Cone Dual Package -/

section ReducedConeDual

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! #### 4.1 Projection-side reduced cone maps and exact entry table (`MM15Cone`) -/

/-- The projection-side reduced cone map using the before-braid saddle and R2 projection. -/
def reducedConeBefore (negativeFirst : Bool) :
    braidCube (P := P) (k := k) negativeFirst ⟶ survivorCube :=
  beforeSaddleMap negativeFirst ≫ beforeProjection negativeFirst

/-- The projection-side reduced cone map using the after-braid saddle and R2 projection. -/
def reducedConeAfter (negativeFirst : Bool) :
    braidCube (P := P) (k := k) negativeFirst ⟶ survivorCube :=
  afterSaddleMap negativeFirst ≫ afterProjection negativeFirst

/-- Both projection-side reduced cone maps coincide identically as chain maps. -/
theorem reducedCone_eq (negativeFirst : Bool) :
    reducedConeAfter (P := P) (k := k) negativeFirst = reducedConeBefore negativeFirst :=
  reducedConeMap_eq negativeFirst

/-- Explicit 1×4 matrix of the before-braid projection-side reduced cone map. -/
theorem projectBefore_mul_beforeSaddle_entries (x y z : Bool) (e : R) :
    T2.projectBefore P y z e * T2.beforeSaddle P x y z =
      !![0, -e * T2.saddle P x z, T2.saddle P y z, 0] := by
  ext i j
  fin_cases i
  fin_cases j <;>
    simp [T2.projectBefore, T2.beforeSaddle, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Explicit 1×4 matrix of the after-braid projection-side reduced cone map. -/
theorem projectAfter_mul_afterSaddle_entries (x y z : Bool) (e : R) :
    projectAfter P x z e * T2.afterSaddle P x y z =
      !![0, -e * T2.saddle P x z, T2.saddle P y z, 0] :=
  (reduced_saddle_eq P x y z e).trans (projectBefore_mul_beforeSaddle_entries (P := P) x y z e)

/-- Entrywise diagonal evaluation of `reducedConeBefore` at every `i : Fin 4`. -/
theorem reducedConeBefore_apply (negativeFirst : Bool) (σ : Fin 3 → Bool) (i : Fin 4) :
    ((reducedConeBefore (P := P) (k := k) negativeFirst).f i (0 : Fin 1)).val σ σ =
      (!![0, -epsilon negativeFirst * T2.saddle P (σ 0) (σ 2),
        T2.saddle P (σ 1) (σ 2), 0] : Matrix (Fin 1) (Fin 4) R) 0 i := by
  change read (beforeSaddleBlocks (P := P) (k := k) ≫
    beforeProjectionBlocks negativeFirst) σ 0 i = _
  rw [read_comp, read_beforeSaddleBlocks, read_beforeProjectionBlocks]
  exact congrFun (congrFun (projectBefore_mul_beforeSaddle_entries (P := P)
    (σ 0) (σ 1) (σ 2) (epsilon negativeFirst)) 0) i

/-- Entrywise diagonal evaluation of `reducedConeAfter` at every `i : Fin 4`. -/
theorem reducedConeAfter_apply (negativeFirst : Bool) (σ : Fin 3 → Bool) (i : Fin 4) :
    ((reducedConeAfter (P := P) (k := k) negativeFirst).f i (0 : Fin 1)).val σ σ =
      (!![0, -epsilon negativeFirst * T2.saddle P (σ 0) (σ 2),
        T2.saddle P (σ 1) (σ 2), 0] : Matrix (Fin 1) (Fin 4) R) 0 i := by
  rw [reducedCone_eq negativeFirst]
  exact reducedConeBefore_apply negativeFirst σ i

/-- The degree `-1` component of `reducedConeBefore` vanishes identically as a foam. -/
theorem reducedConeBefore_f_zero (negativeFirst : Bool) :
    (reducedConeBefore (P := P) (k := k) negativeFirst).f (0 : Fin 4) (0 : Fin 1) = 0 := by
  by_contra h
  have hd := (reducedConeBefore (P := P) (k := k) negativeFirst).deg (0 : Fin 4) (0 : Fin 1) h
  exact (by decide : (0 : ℤ) ≠ -1 + 0) hd

/-- The degree `+1` component of `reducedConeBefore` vanishes identically as a foam. -/
theorem reducedConeBefore_f_three (negativeFirst : Bool) :
    (reducedConeBefore (P := P) (k := k) negativeFirst).f (3 : Fin 4) (0 : Fin 1) = 0 := by
  by_contra h
  have hd := (reducedConeBefore (P := P) (k := k) negativeFirst).deg (3 : Fin 4) (0 : Fin 1) h
  exact (by decide : (0 : ℤ) ≠ 1 + 0) hd

/-- The degree `-1` component of `reducedConeAfter` vanishes identically as a foam. -/
theorem reducedConeAfter_f_zero (negativeFirst : Bool) :
    (reducedConeAfter (P := P) (k := k) negativeFirst).f (0 : Fin 4) (0 : Fin 1) = 0 := by
  rw [reducedCone_eq negativeFirst]
  exact reducedConeBefore_f_zero negativeFirst

/-- The degree `+1` component of `reducedConeAfter` vanishes identically as a foam. -/
theorem reducedConeAfter_f_three (negativeFirst : Bool) :
    (reducedConeAfter (P := P) (k := k) negativeFirst).f (3 : Fin 4) (0 : Fin 1) = 0 := by
  rw [reducedCone_eq negativeFirst]
  exact reducedConeBefore_f_three negativeFirst

/-! #### 4.2 Projection-side vs Figure 7 inclusion-side duality (`MM15Cone` ↔ `MM15ConeDual`) -/

/-- Dualizing `reducedConeBefore` recovers `figure7Before` identically. -/
theorem dual_reducedConeBefore_eq_figure7Before (negativeFirst : Bool) :
    Cx.dualHom FoamCat.dualFunctor (reducedConeBefore (P := P) (k := k) negativeFirst) =
      figure7Before negativeFirst := by
  rw [reducedConeBefore, Cx.dualHom_comp, figure7Before]

/-- Dualizing `reducedConeAfter` recovers `figure7After` identically. -/
theorem dual_reducedConeAfter_eq_figure7After (negativeFirst : Bool) :
    Cx.dualHom FoamCat.dualFunctor (reducedConeAfter (P := P) (k := k) negativeFirst) =
      figure7After negativeFirst := by
  rw [reducedConeAfter, Cx.dualHom_comp, figure7After]

/-- Entrywise transposition dictionary on the before side: `figure7Before` and
`reducedConeBefore` carry identical diagonal entries at all four braid vertices. -/
theorem figure7Before_eq_reducedConeBefore_apply (negativeFirst : Bool)
    (σ : Fin 3 → Bool) (i : Fin 4) :
    ((figure7Before (P := P) (k := k) negativeFirst).f (0 : Fin 1) i).val σ σ =
      ((reducedConeBefore (P := P) (k := k) negativeFirst).f i (0 : Fin 1)).val σ σ := by
  rw [figure7Before_apply, reducedConeBefore_apply]
  fin_cases i <;> rfl

/-- Entrywise transposition dictionary on the after side: `figure7After` and
`reducedConeAfter` carry identical diagonal entries at all four braid vertices. -/
theorem figure7After_eq_reducedConeAfter_apply (negativeFirst : Bool)
    (σ : Fin 3 → Bool) (i : Fin 4) :
    ((figure7After (P := P) (k := k) negativeFirst).f (0 : Fin 1) i).val σ σ =
      ((reducedConeAfter (P := P) (k := k) negativeFirst).f i (0 : Fin 1)).val σ σ := by
  rw [figure7After_apply, reducedConeAfter_apply]
  fin_cases i <;> rfl

/-- Endpoint vanishing of `figure7Before` at index `0` (dual homological degree `+1`). -/
theorem figure7Before_f_zero (negativeFirst : Bool) :
    (figure7Before (P := P) (k := k) negativeFirst).f (0 : Fin 1) (0 : Fin 4) = 0 := by
  rw [← dual_reducedConeBefore_eq_figure7Before]
  change FoamCat.dualFunctor.map
    ((reducedConeBefore (P := P) (k := k) negativeFirst).f (0 : Fin 4) (0 : Fin 1)).op = 0
  rw [reducedConeBefore_f_zero]
  exact FoamCat.dualFunctor.map_zero _ _

/-- Endpoint vanishing of `figure7Before` at index `3` (dual homological degree `-1`). -/
theorem figure7Before_f_three (negativeFirst : Bool) :
    (figure7Before (P := P) (k := k) negativeFirst).f (0 : Fin 1) (3 : Fin 4) = 0 := by
  rw [← dual_reducedConeBefore_eq_figure7Before]
  change FoamCat.dualFunctor.map
    ((reducedConeBefore (P := P) (k := k) negativeFirst).f (3 : Fin 4) (0 : Fin 1)).op = 0
  rw [reducedConeBefore_f_three]
  exact FoamCat.dualFunctor.map_zero _ _

/-- Endpoint vanishing of `figure7After` at index `0`. -/
theorem figure7After_f_zero (negativeFirst : Bool) :
    (figure7After (P := P) (k := k) negativeFirst).f (0 : Fin 1) (0 : Fin 4) = 0 := by
  rw [← figure7_eq negativeFirst]
  exact figure7Before_f_zero negativeFirst

/-- Endpoint vanishing of `figure7After` at index `3`. -/
theorem figure7After_f_three (negativeFirst : Bool) :
    (figure7After (P := P) (k := k) negativeFirst).f (0 : Fin 1) (3 : Fin 4) = 0 := by
  rw [← figure7_eq negativeFirst]
  exact figure7Before_f_three negativeFirst

/-- Explicit first middle coefficient of `figure7Before`: vanishes whenever `σ 0 ≠ σ 2`. -/
theorem figure7Before_f_one_val (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    ((figure7Before (P := P) (k := k) negativeFirst).f (0 : Fin 1) (1 : Fin 4)).val σ σ =
      -epsilon negativeFirst * T2.saddle P (σ 0) (σ 2) :=
  figure7Before_apply negativeFirst σ 1

/-- Explicit second middle coefficient of `figure7Before`: vanishes whenever `σ 1 ≠ σ 2`. -/
theorem figure7Before_f_two_val (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    ((figure7Before (P := P) (k := k) negativeFirst).f (0 : Fin 1) (2 : Fin 4)).val σ σ =
      T2.saddle P (σ 1) (σ 2) :=
  figure7Before_apply negativeFirst σ 2

/-- Colour-mismatch vanishing at index `1` of `figure7Before` and `figure7After`. -/
theorem figure7_one_vanish_of_ne (negativeFirst : Bool) (σ : Fin 3 → Bool) (h : σ 0 ≠ σ 2) :
    ((figure7Before (P := P) (k := k) negativeFirst).f (0 : Fin 1) (1 : Fin 4)).val σ σ = 0 ∧
    ((figure7After (P := P) (k := k) negativeFirst).f (0 : Fin 1) (1 : Fin 4)).val σ σ = 0 := by
  rw [← figure7_eq negativeFirst, figure7Before_f_one_val]
  simp [T2.saddle, h]

/-- Colour-mismatch vanishing at index `2` of `figure7Before` and `figure7After`. -/
theorem figure7_two_vanish_of_ne (negativeFirst : Bool) (σ : Fin 3 → Bool) (h : σ 1 ≠ σ 2) :
    ((figure7Before (P := P) (k := k) negativeFirst).f (0 : Fin 1) (2 : Fin 4)).val σ σ = 0 ∧
    ((figure7After (P := P) (k := k) negativeFirst).f (0 : Fin 1) (2 : Fin 4)).val σ σ = 0 := by
  rw [← figure7_eq negativeFirst, figure7Before_f_two_val]
  simp [T2.saddle, h]

/-! #### 4.3 Dualized isomorphisms, R2 equivalences, and dual MM15 homotopy -/

/-- Contravariant action of `Cx.dual F` on chain isomorphisms. -/
def dualIso {A B : Type*} [Category A] [Preadditive A] [Category B] [Preadditive B]
    (F : Aᵒᵖ ⥤ B) [F.Additive] {K L : Cx A} (e : K ≅ L) :
    Cx.dual F L ≅ Cx.dual F K where
  hom := Cx.dualHom F e.hom
  inv := Cx.dualHom F e.inv
  hom_inv_id := by rw [← Cx.dualHom_comp, e.inv_hom_id, Cx.dualHom_id]
  inv_hom_id := by rw [← Cx.dualHom_comp, e.hom_inv_id, Cx.dualHom_id]

/-- Dualized before-side R2 homotopy equivalence. -/
def dualBeforeR2 (negativeFirst : Bool) :
    Cx.HEquiv (Cx.dual FoamCat.dualFunctor (survivorCube (P := P) (k := k)))
      (Cx.dual FoamCat.dualFunctor (beforeCube negativeFirst)) :=
  (beforeR2 negativeFirst).dual FoamCat.dualFunctor

/-- Dualized after-side R2 homotopy equivalence. -/
def dualAfterR2 (negativeFirst : Bool) :
    Cx.HEquiv (Cx.dual FoamCat.dualFunctor (survivorCube (P := P) (k := k)))
      (Cx.dual FoamCat.dualFunctor (afterCube negativeFirst)) :=
  (afterR2 negativeFirst).dual FoamCat.dualFunctor

/-- Explicit dualized MM15 chain homotopy reversing `normalizedHomotopy`. -/
def dualMM15Homotopy (negativeFirst : Bool) :
    Cx.Homotopy
      (Cx.dualHom FoamCat.dualFunctor (afterSaddleMap (P := P) (k := k) negativeFirst))
      (Cx.dualHom FoamCat.dualFunctor (viaR2 negativeFirst)) :=
  (normalizedHomotopy negativeFirst).dual FoamCat.dualFunctor

/-- Precomposing `dualMM15Homotopy.h` with the dualized after-side projection vanishes
identically, reflecting `saddleHomotopyBlocks_comp_afterProjectionBlocks`. -/
theorem dualAfterProj_comp_dualMM15Homotopy_zero (negativeFirst : Bool) :
    (Cx.dualHom FoamCat.dualFunctor (afterProjection (P := P) (k := k) negativeFirst)).f ≫
      (dualMM15Homotopy negativeFirst).h = 0 := by
  change Cx.dualMatrix FoamCat.dualFunctor (afterProjectionBlocks negativeFirst) ≫
    Cx.dualMatrix FoamCat.dualFunctor (saddleHomotopyBlocks negativeFirst) = 0
  rw [← Cx.dualMatrix_comp, saddleHomotopyBlocks_comp_afterProjectionBlocks, Cx.dualMatrix_zero]

/-- Structural proof of `figure7_eq` directly from `dualMM15Homotopy` and
`dualAfterProj_comp_dualMM15Homotopy_zero`. -/
theorem figure7_eq_via_dualHomotopy (negativeFirst : Bool) :
    figure7Before (P := P) (k := k) negativeFirst = figure7After negativeFirst := by
  rw [← dual_reducedConeBefore_eq_figure7Before, ← dual_reducedConeAfter_eq_figure7After]
  exact congrArg (Cx.dualHom FoamCat.dualFunctor)
    (reducedConeMap_eq_via_homotopy negativeFirst).symm

/-! #### 4.4 Placed dual Figure 7 maps and `SignedEvaluatorComparison` integration -/

/-- Placed projection-side reduced cone map on `(throughDiagram negativeFirst false).complex`. -/
def placedReducedConeBefore (negativeFirst : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst false).complex ⟶ survivorCube :=
  placedSaddle negativeFirst false ≫ (placedBeforeR2 negativeFirst).hom

/-- Placed projection-side reduced cone map on `(throughDiagram negativeFirst true).complex`. -/
def placedReducedConeAfter (negativeFirst : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst true).complex ⟶ survivorCube :=
  placedSaddle negativeFirst true ≫ (placedAfterR2 negativeFirst).hom

/-- Placed dual Figure 7 inclusion-side cone map landing in the dual before-placed through cube. -/
def placedDualFigure7Before (negativeFirst : Bool) :
    Cx.dual FoamCat.dualFunctor (survivorCube (P := P) (k := k)) ⟶
      Cx.dual FoamCat.dualFunctor (throughDiagram negativeFirst false).complex :=
  Cx.dualHom FoamCat.dualFunctor (placedReducedConeBefore negativeFirst)

/-- Placed dual Figure 7 inclusion-side cone map landing in the dual after-placed through cube. -/
def placedDualFigure7After (negativeFirst : Bool) :
    Cx.dual FoamCat.dualFunctor (survivorCube (P := P) (k := k)) ⟶
      Cx.dual FoamCat.dualFunctor (throughDiagram negativeFirst true).complex :=
  Cx.dualHom FoamCat.dualFunctor (placedReducedConeAfter negativeFirst)

/-- Under the dual `placedThroughIso` chart, `placedDualFigure7Before` equals `figure7Before`. -/
theorem placedDualFigure7Before_coord (negativeFirst : Bool) :
    placedDualFigure7Before (P := P) (k := k) negativeFirst ≫
      (dualIso FoamCat.dualFunctor (placedThroughIso negativeFirst false)).inv =
      figure7Before negativeFirst := by
  rw [placedDualFigure7Before, placedReducedConeBefore, dualIso, ← Cx.dualHom_comp,
    ← dual_reducedConeBefore_eq_figure7Before, reducedConeBefore]
  apply congrArg (Cx.dualHom FoamCat.dualFunctor)
  simpa only [placedBeforeR2, placedBeforeProj, Category.assoc] using
    congrArg (· ≫ beforeProjection negativeFirst)
      (placedSaddle_before_eq (P := P) (k := k) negativeFirst)

/-- Under the dual `placedThroughIso` chart, `placedDualFigure7After` equals `figure7After`. -/
theorem placedDualFigure7After_coord (negativeFirst : Bool) :
    placedDualFigure7After (P := P) (k := k) negativeFirst ≫
      (dualIso FoamCat.dualFunctor (placedThroughIso negativeFirst true)).inv =
      figure7After negativeFirst := by
  rw [placedDualFigure7After, placedReducedConeAfter, dualIso, ← Cx.dualHom_comp,
    ← dual_reducedConeAfter_eq_figure7After, reducedConeAfter]
  apply congrArg (Cx.dualHom FoamCat.dualFunctor)
  simpa only [placedAfterR2, placedAfterProj, Category.assoc] using
    congrArg (· ≫ afterProjection negativeFirst)
      (placedSaddle_after_eq (P := P) (k := k) negativeFirst)

/-- Exact agreement of the two placed dual Figure 7 maps under the dual through-swap chart. -/
theorem placedDualFigure7_eq (negativeFirst : Bool) :
    placedDualFigure7Before (P := P) (k := k) negativeFirst ≫
      (dualIso FoamCat.dualFunctor (placedThroughSwapIso negativeFirst)).inv =
      placedDualFigure7After negativeFirst := by
  rw [placedDualFigure7Before, placedDualFigure7After, dualIso, ← Cx.dualHom_comp]
  exact congrArg (Cx.dualHom FoamCat.dualFunctor) (placedReducedCone_eq negativeFirst)

/-- Canonical `SignedEvaluatorComparison` witness for the placed projection-side reduced
cone maps against `(reducedConeBefore, reducedConeAfter)`. -/
theorem placedReducedCone_signedEval (negativeFirst : Bool) :
    SignedEvaluatorComparison (placedThroughIso (P := P) (k := k) negativeFirst true)
      (Iso.refl survivorCube)
      ((placedThroughSwapIso negativeFirst).inv ≫ placedReducedConeBefore negativeFirst)
      (placedReducedConeAfter negativeFirst)
      (reducedConeBefore negativeFirst) (reducedConeAfter negativeFirst) Eq where
  left := by
    simp only [placedReducedConeBefore, placedThroughSwapIso, Iso.trans_inv, Iso.symm_inv,
      Iso.refl_hom, Category.comp_id, Category.assoc, Iso.inv_hom_id_assoc]
    simpa only [placedBeforeR2, placedBeforeProj, reducedConeBefore, Category.assoc] using
      congrArg (· ≫ beforeProjection negativeFirst) (placedSaddle_before_eq negativeFirst)
  right := by
    simp only [placedReducedConeAfter, Iso.refl_hom, Category.comp_id]
    simpa only [placedAfterR2, placedAfterProj, reducedConeAfter, Category.assoc] using
      congrArg (· ≫ afterProjection negativeFirst) (placedSaddle_after_eq negativeFirst)

/-- Canonical `SignedEvaluatorComparison` witness for the placed dual Figure 7 maps
against `(figure7Before, figure7After)`. -/
theorem placedDualFigure7_signedEval (negativeFirst : Bool) :
    SignedEvaluatorComparison
      (Iso.refl (Cx.dual FoamCat.dualFunctor (survivorCube (P := P) (k := k))))
      (dualIso FoamCat.dualFunctor (placedThroughIso negativeFirst true)).symm
      (placedDualFigure7Before negativeFirst ≫
        (dualIso FoamCat.dualFunctor (placedThroughSwapIso negativeFirst)).inv)
      (placedDualFigure7After negativeFirst)
      (figure7Before negativeFirst) (figure7After negativeFirst) Eq where
  left := by
    simp only [Iso.refl_inv, Category.id_comp, Iso.symm_hom, Category.assoc]
    have hswap : (dualIso FoamCat.dualFunctor
        (placedThroughSwapIso (P := P) (k := k) negativeFirst)).inv ≫
        (dualIso FoamCat.dualFunctor (placedThroughIso negativeFirst true)).inv =
        (dualIso FoamCat.dualFunctor (placedThroughIso negativeFirst false)).inv := by
      simp only [dualIso, ← Cx.dualHom_comp, placedThroughSwapIso, Iso.trans_inv, Iso.symm_inv,
        Iso.inv_hom_id_assoc]
    rw [hswap]
    exact placedDualFigure7Before_coord negativeFirst
  right := by
    simp only [Iso.refl_inv, Category.id_comp, Iso.symm_hom]
    exact placedDualFigure7After_coord negativeFirst

/-- Projection-side mirror of `figure7_eval_eq`: any oriented evaluator comparing two
readings to `reducedConeBefore` and `reducedConeAfter` in shared charts identifies them. -/
theorem reducedCone_eval_eq (negativeFirst : Bool) {K L : Cx (FoamCat P k (Fin 3))}
    (source : K ≅ braidCube negativeFirst) (target : L ≅ survivorCube)
    (left right : K ⟶ L)
    (h : SignedEvaluatorComparison source target left right
      (reducedConeBefore negativeFirst) (reducedConeAfter negativeFirst) Eq) :
    left = right :=
  h.eq_of_eq (reducedCone_eq negativeFirst).symm

/-- Full homotopy-level signed evaluator comparison against `(afterSaddleMap, viaR2)`. -/
theorem mm15_eval_homotopic (negativeFirst : Bool) {K L : Cx (FoamCat P k (Fin 3))}
    (source : K ≅ braidCube negativeFirst) (target : L ≅ afterCube negativeFirst)
    (left right : K ⟶ L)
    (h : SignedEvaluatorComparison source target left right
      (afterSaddleMap negativeFirst) (viaR2 negativeFirst) Cx.Homotopic) :
    Cx.Homotopic left right :=
  h.homotopic ⟨normalizedHomotopy negativeFirst⟩

/-! #### 4.5 Bundled Section 4 package -/

/-- Section 4 bundled package unifying `MM15Cone` and `MM15ConeDual` (with `MM15Coordinates`,
`MM15CubeIso`, and `SignedEvaluator`) for a fixed pigment system `P`, base ring `k`, and
crossing order `negativeFirst`. -/
structure ReducedConeDualPackage (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] (negativeFirst : Bool) where
  /-- Exact equality of the projection-side reduced cone maps. -/
  projection_eq :
    reducedConeAfter (P := P) (k := k) negativeFirst = reducedConeBefore negativeFirst
  /-- Exact equality of the Figure 7 inclusion-side dual cone maps. -/
  inclusion_eq :
    figure7Before (P := P) (k := k) negativeFirst = figure7After negativeFirst
  /-- Duality identifying `Cx.dualHom` of `reducedConeBefore` with `figure7Before`. -/
  dual_before :
    Cx.dualHom FoamCat.dualFunctor (reducedConeBefore (P := P) (k := k) negativeFirst) =
      figure7Before negativeFirst
  /-- Duality identifying `Cx.dualHom` of `reducedConeAfter` with `figure7After`. -/
  dual_after :
    Cx.dualHom FoamCat.dualFunctor (reducedConeAfter (P := P) (k := k) negativeFirst) =
      figure7After negativeFirst
  /-- Entrywise transposition identity between projection-side and inclusion-side entries. -/
  entry_transpose : ∀ (σ : Fin 3 → Bool) (i : Fin 4),
    ((figure7Before (P := P) (k := k) negativeFirst).f (0 : Fin 1) i).val σ σ =
      ((reducedConeBefore (P := P) (k := k) negativeFirst).f i (0 : Fin 1)).val σ σ
  /-- Endpoint vanishing of both Figure 7 maps at degrees `+1` (index `0`) and `-1` (index `3`). -/
  endpoint_zero :
    (figure7Before (P := P) (k := k) negativeFirst).f (0 : Fin 1) (0 : Fin 4) = 0 ∧
      (figure7Before (P := P) (k := k) negativeFirst).f (0 : Fin 1) (3 : Fin 4) = 0
  /-- Explicit dualized MM15 homotopy. -/
  dualHomotopy :
    Cx.Homotopy
      (Cx.dualHom FoamCat.dualFunctor (afterSaddleMap (P := P) (k := k) negativeFirst))
      (Cx.dualHom FoamCat.dualFunctor (viaR2 negativeFirst))
  /-- Exact agreement of the placed dual Figure 7 maps across `placedThroughSwapIso`. -/
  placed_dual_eq :
    placedDualFigure7Before (P := P) (k := k) negativeFirst ≫
      (dualIso FoamCat.dualFunctor (placedThroughSwapIso negativeFirst)).inv =
      placedDualFigure7After negativeFirst
  /-- Canonical `SignedEvaluatorComparison` witness on the projection side. -/
  proj_signedEval :
    SignedEvaluatorComparison (placedThroughIso (P := P) (k := k) negativeFirst true)
      (Iso.refl survivorCube)
      ((placedThroughSwapIso negativeFirst).inv ≫ placedReducedConeBefore negativeFirst)
      (placedReducedConeAfter negativeFirst)
      (reducedConeBefore negativeFirst) (reducedConeAfter negativeFirst) Eq
  /-- Canonical `SignedEvaluatorComparison` witness on the Figure 7 inclusion side. -/
  dual_signedEval :
    SignedEvaluatorComparison
      (Iso.refl (Cx.dual FoamCat.dualFunctor (survivorCube (P := P) (k := k))))
      (dualIso FoamCat.dualFunctor (placedThroughIso negativeFirst true)).symm
      (placedDualFigure7Before negativeFirst ≫
        (dualIso FoamCat.dualFunctor (placedThroughSwapIso negativeFirst)).inv)
      (placedDualFigure7After negativeFirst)
      (figure7Before negativeFirst) (figure7After negativeFirst) Eq

/-- Canonical constructor for Section 4's `ReducedConeDualPackage`. -/
def reducedConeDualPackage (negativeFirst : Bool) :
    ReducedConeDualPackage P k negativeFirst where
  projection_eq := reducedCone_eq negativeFirst
  inclusion_eq := figure7_eq negativeFirst
  dual_before := dual_reducedConeBefore_eq_figure7Before negativeFirst
  dual_after := dual_reducedConeAfter_eq_figure7After negativeFirst
  entry_transpose := figure7Before_eq_reducedConeBefore_apply negativeFirst
  endpoint_zero := ⟨figure7Before_f_zero negativeFirst, figure7Before_f_three negativeFirst⟩
  dualHomotopy := dualMM15Homotopy negativeFirst
  placed_dual_eq := placedDualFigure7_eq negativeFirst
  proj_signedEval := placedReducedCone_signedEval negativeFirst
  dual_signedEval := placedDualFigure7_signedEval negativeFirst

end ReducedConeDual

/-! ### Section 5: Master MM15 Homotopy-Cone & Recut Unifying Assembly -/

section MasterAssembly

variable {R : Type} [CommRing R]

/-! #### 5.1 Unified two-sided polymorphic interface (`MM15Side`) -/

/-- The two placements of the front saddle disk relative to the point braid. -/
inductive MM15Side : Type
  /-- Front saddle placed above (before) the braid (`after = false`). -/
  | before
  /-- Front saddle placed below (after) the braid (`after = true`). -/
  | after
  deriving DecidableEq, Repr

namespace MM15Side

/-- Convert `MM15Side` to the `after : Bool` flag used by the leaf modules. -/
def toBool : MM15Side → Bool
  | .before => false
  | .after => true

/-- Swap between the before-braid and after-braid placements. -/
def other : MM15Side → MM15Side
  | .before => .after
  | .after => .before

/-- `other` is an involution on `MM15Side`. -/
@[simp] theorem other_other (s : MM15Side) : s.other.other = s := by
  cases s <;> rfl

/-- `toBool` of `other` negates `toBool`. -/
@[simp] theorem toBool_other (s : MM15Side) : s.other.toBool = !s.toBool := by
  cases s <;> rfl

/-- The unique smoothing vertex carrying a bare circle on side `s`. -/
def circleVertex : MM15Side → Bool × Bool
  | .before => (false, true)
  | .after => (true, false)

/-- The outgoing boundary pigment index carried by the circle split on side `s`. -/
def circlePigmentIdx : MM15Side → Fin 3
  | .before => 0
  | .after => 1

/-- Every side's `circleVertex` is indeed the unique circle-bearing turnback vertex. -/
theorem hasCircle_circleVertex (s : MM15Side) :
    hasCircle s.toBool true s.circleVertex.1 s.circleVertex.2 = true := by
  cases s <;> rfl

/-- `frontPigments` at `s.circleVertex` equals `(s.circlePigmentIdx, s.circlePigmentIdx)`. -/
theorem frontPigments_circleVertex (s : MM15Side) :
    frontPigments s.toBool s.circleVertex.1 s.circleVertex.2 =
      (s.circlePigmentIdx, s.circlePigmentIdx) := by
  cases s <;> rfl

end MM15Side

variable {P : Pigments R} {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Side-indexed coordinate turnback cube (`beforeCube` or `afterCube`). -/
def sideCube (negativeFirst : Bool) : MM15Side → Cx (FoamCat P k (Fin 3))
  | .before => beforeCube negativeFirst
  | .after => afterCube negativeFirst

/-- Side-indexed placed turnback diagram. -/
def sideTurnbackDiagram (negativeFirst : Bool) (s : MM15Side) : Diagram P k (Fin 3) :=
  turnbackDiagram negativeFirst s.toBool

/-- Side-indexed placed turnback cube isomorphism. -/
def sidePlacedIso (negativeFirst : Bool) :
    (s : MM15Side) → (sideTurnbackDiagram (P := P) (k := k) negativeFirst s).complex ≅
      sideCube negativeFirst s
  | .before => placedBeforeIso negativeFirst
  | .after => placedAfterIso negativeFirst

/-- Side-indexed coordinate saddle map (`beforeSaddleMap` or `afterSaddleMap`). -/
def sideSaddleMap (negativeFirst : Bool) :
    (s : MM15Side) → braidCube (P := P) (k := k) negativeFirst ⟶ sideCube negativeFirst s
  | .before => beforeSaddleMap negativeFirst
  | .after => afterSaddleMap negativeFirst

/-- Side-indexed coordinate R2 homotopy equivalence (`beforeR2` or `afterR2`). -/
def sideR2 (negativeFirst : Bool) :
    (s : MM15Side) → Cx.HEquiv (sideCube (P := P) (k := k) negativeFirst s) survivorCube
  | .before => beforeR2 negativeFirst
  | .after => afterR2 negativeFirst

/-- Side-indexed placed R2 homotopy equivalence (`placedBeforeR2` or `placedAfterR2`). -/
def sidePlacedR2 (negativeFirst : Bool) :
    (s : MM15Side) →
      Cx.HEquiv (sideTurnbackDiagram (P := P) (k := k) negativeFirst s).complex survivorCube
  | .before => placedBeforeR2 negativeFirst
  | .after => placedAfterR2 negativeFirst

/-- Side-indexed projection-side reduced cone map. -/
def sideReducedCone (negativeFirst : Bool) :
    MM15Side → (braidCube (P := P) (k := k) negativeFirst ⟶ survivorCube)
  | .before => reducedConeBefore negativeFirst
  | .after => reducedConeAfter negativeFirst

/-- Side-indexed Figure 7 inclusion-side dual cone map. -/
def sideFigure7 (negativeFirst : Bool) :
    MM15Side → (Cx.dual FoamCat.dualFunctor (survivorCube (P := P) (k := k)) ⟶
      Cx.dual FoamCat.dualFunctor (braidCube negativeFirst))
  | .before => figure7Before negativeFirst
  | .after => figure7After negativeFirst

/-- Side-polymorphic identification of `placedSaddle` with `sideSaddleMap`. -/
theorem sidePlacedSaddle_coord_eq (negativeFirst : Bool) (s : MM15Side) :
    (placedThroughIso (P := P) (k := k) negativeFirst s.toBool).inv ≫
      placedSaddle negativeFirst s.toBool ≫ (sidePlacedIso negativeFirst s).hom =
      sideSaddleMap negativeFirst s := by
  cases s
  · exact placedSaddle_before_eq negativeFirst
  · exact placedSaddle_after_eq negativeFirst

/-- Side-polymorphic strict round-trip identity for both placed R2 contractions. -/
theorem sidePlacedR2_roundTrip (negativeFirst : Bool) (s : MM15Side) :
    (sidePlacedR2 (P := P) (k := k) negativeFirst s).inv ≫
      (sidePlacedR2 negativeFirst s).hom = 𝟙 survivorCube := by
  cases s
  · exact placedBeforeR2_roundTrip negativeFirst
  · exact placedAfterR2_roundTrip negativeFirst

/-- Side-invariance of the projection-side reduced cone map across all pairs of sides. -/
theorem sideReducedCone_eq (negativeFirst : Bool) (s₁ s₂ : MM15Side) :
    sideReducedCone (P := P) (k := k) negativeFirst s₁ =
      sideReducedCone negativeFirst s₂ := by
  cases s₁ <;> cases s₂
  · rfl
  · exact (reducedCone_eq negativeFirst).symm
  · exact reducedCone_eq negativeFirst
  · rfl

/-- Side-invariance of the Figure 7 inclusion-side dual cone map across all pairs of sides. -/
theorem sideFigure7_eq (negativeFirst : Bool) (s₁ s₂ : MM15Side) :
    sideFigure7 (P := P) (k := k) negativeFirst s₁ = sideFigure7 negativeFirst s₂ := by
  cases s₁ <;> cases s₂
  · rfl
  · exact figure7_eq negativeFirst
  · exact (figure7_eq negativeFirst).symm
  · rfl

/-- Side-polymorphic duality between `sideReducedCone` and `sideFigure7`. -/
theorem sideDual_reducedCone_eq_figure7 (negativeFirst : Bool) (s : MM15Side) :
    Cx.dualHom FoamCat.dualFunctor (sideReducedCone (P := P) (k := k) negativeFirst s) =
      sideFigure7 negativeFirst s := by
  cases s
  · exact dual_reducedConeBefore_eq_figure7Before negativeFirst
  · exact dual_reducedConeAfter_eq_figure7After negativeFirst

/-- Side-polymorphic circle split formula at each side's unique circle vertex. -/
theorem sideSaddleEntry_split_circle (negativeFirst b : Bool) (s : MM15Side)
    (σ : Fin 3 → Bool) :
    let v := s.circleVertex
    (∑ t : Bool, (recutSaddleEntry (P := P) (k := k) negativeFirst s.toBool v.1 v.2).val
        (stripInitial s.toBool false v.1 v.2 σ false)
        (stripInitial s.toBool true v.1 v.2 σ t) * circleWeight (P := P) t (!b)) =
      if b then 1 else T2.dot P (σ s.circlePigmentIdx) := by
  cases s
  · exact recutSaddleEntry_before_circle_split negativeFirst b σ
  · exact recutSaddleEntry_after_circle_split negativeFirst b σ

/-! #### 5.2 Crossing-order comparison laws (`negativeFirst` vs `!negativeFirst`) -/

/-- Reversing the crossing order preserves the `(1, 0)` turnback-identity block of
`saddleHomotopyBlocks` and negates the `(3, 1)` signed-saddle block. -/
theorem saddleHomotopyBlocks_crossingOrder (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    (saddleHomotopyBlocks (P := P) (k := k) (!negativeFirst) (1 : Fin 4) (0 : Fin 5)).val σ σ =
        (saddleHomotopyBlocks (P := P) (k := k) negativeFirst (1 : Fin 4) (0 : Fin 5)).val σ σ ∧
      (saddleHomotopyBlocks (P := P) (k := k) (!negativeFirst) (3 : Fin 4) (1 : Fin 5)).val σ σ =
        -(saddleHomotopyBlocks (P := P) (k := k) negativeFirst (3 : Fin 4) (1 : Fin 5)).val σ σ :=
  by
  constructor
  · simp [saddleHomotopyBlocks, lift, T2.saddleH]
  · simp [saddleHomotopyBlocks, lift, T2.saddleH, epsilon_not]

/-- Reversing the crossing order negates the index-`1` entry of both reduced cone maps
and preserves the index-`2` entry. -/
theorem reducedCone_crossingOrder (negativeFirst : Bool) (σ : Fin 3 → Bool) (s : MM15Side) :
    ((sideReducedCone (P := P) (k := k) (!negativeFirst) s).f (1 : Fin 4) (0 : Fin 1)).val σ σ =
        -((sideReducedCone (P := P) (k := k) negativeFirst s).f (1 : Fin 4) (0 : Fin 1)).val σ σ ∧
      ((sideReducedCone (P := P) (k := k) (!negativeFirst) s).f (2 : Fin 4) (0 : Fin 1)).val σ σ =
        ((sideReducedCone (P := P) (k := k) negativeFirst s).f (2 : Fin 4) (0 : Fin 1)).val σ σ :=
  by
  cases s <;>
    simp [sideReducedCone, reducedConeBefore_apply, reducedConeAfter_apply, epsilon_not]

/-- Reversing the crossing order negates the index-`1` entry of both Figure 7 dual cone maps
and preserves the index-`2` entry. -/
theorem figure7_crossingOrder (negativeFirst : Bool) (σ : Fin 3 → Bool) (s : MM15Side) :
    ((sideFigure7 (P := P) (k := k) (!negativeFirst) s).f (0 : Fin 1) (1 : Fin 4)).val σ σ =
        -((sideFigure7 (P := P) (k := k) negativeFirst s).f (0 : Fin 1) (1 : Fin 4)).val σ σ ∧
      ((sideFigure7 (P := P) (k := k) (!negativeFirst) s).f (0 : Fin 1) (2 : Fin 4)).val σ σ =
        ((sideFigure7 (P := P) (k := k) negativeFirst s).f (0 : Fin 1) (2 : Fin 4)).val σ σ := by
  cases s <;>
    simp [sideFigure7, figure7Before_apply, figure7After_apply, epsilon_not]

/-! #### 5.3 Master bundled systems and flagship coherence theorems -/

/-- Master bundled MM15 system integrating all four section packages and all eleven
`Movie.MM15*` leaf modules for a fixed crossing order `negativeFirst`. -/
structure MM15HomotopyConeRecutSystem (P : Pigments R) (k : Type)
    [CommRing k] [Algebra k R] (negativeFirst : Bool) where
  /-- Section 1 package (`MM15`, `MM15Coordinates`, `MM15Differential`). -/
  core : CoreCoordinateDifferentialPackage P k negativeFirst
  /-- Section 2 package (`MM15Placement`, `MM15PlacedEntries`, `MM15Recut`, `MM15RecutEntries`). -/
  recut : PlacementRecutEntriesPackage P k negativeFirst
  /-- Section 3 package (`MM15CubeIso`, `MM15SaddleComparison`). -/
  cubeIso : CubeIsoSaddleComparisonPackage P k negativeFirst
  /-- Section 4 package (`MM15Cone`, `MM15ConeDual`). -/
  coneDual : ReducedConeDualPackage P k negativeFirst
  /-- Cross-section coherence: side-polymorphic placed saddle identification. -/
  side_saddle_coord : ∀ s : MM15Side,
    (placedThroughIso (P := P) (k := k) negativeFirst s.toBool).inv ≫
      placedSaddle negativeFirst s.toBool ≫ (sidePlacedIso negativeFirst s).hom =
      sideSaddleMap negativeFirst s
  /-- Cross-section coherence: side-polymorphic placed R2 strict round-trip. -/
  side_r2_roundTrip : ∀ s : MM15Side,
    (sidePlacedR2 (P := P) (k := k) negativeFirst s).inv ≫
      (sidePlacedR2 negativeFirst s).hom = 𝟙 survivorCube
  /-- Cross-section coherence: side-polymorphic reduced cone & Figure 7 duality. -/
  side_cone_dual : ∀ s : MM15Side,
    Cx.dualHom FoamCat.dualFunctor (sideReducedCone (P := P) (k := k) negativeFirst s) =
      sideFigure7 negativeFirst s
  /-- Cross-section coherence: placed homotopy annihilation by the placed after R2 projection. -/
  placed_homotopy_annihilated :
    (placedMM15Homotopy (P := P) (k := k) negativeFirst).h ≫
      (placedAfterR2 negativeFirst).hom.f = 0

/-- Canonical constructor for `MM15HomotopyConeRecutSystem` at any crossing order. -/
def canonicalMM15System (negativeFirst : Bool) :
    MM15HomotopyConeRecutSystem P k negativeFirst where
  core := coreCoordinateDifferentialPackage negativeFirst
  recut := placementRecutEntriesPackage negativeFirst
  cubeIso := cubeIsoSaddleComparisonPackage negativeFirst
  coneDual := reducedConeDualPackage negativeFirst
  side_saddle_coord := sidePlacedSaddle_coord_eq negativeFirst
  side_r2_roundTrip := sidePlacedR2_roundTrip negativeFirst
  side_cone_dual := sideDual_reducedCone_eq_figure7 negativeFirst
  placed_homotopy_annihilated := placedMM15Homotopy_annihilated negativeFirst

/-- Complete crossing-order-universal MM15 assembly unifying BOTH crossing orders
(`negativeFirst = true` and `negativeFirst = false`), all eleven `Movie.MM15*` leaves,
and their crossing-order comparison laws. -/
structure MM15CompleteAssembly (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] where
  /-- Full MM15 system for negative-crossing-first braids (`epsilon = +1`). -/
  negFirst : MM15HomotopyConeRecutSystem P k true
  /-- Full MM15 system for positive-crossing-first braids (`epsilon = -1`). -/
  posFirst : MM15HomotopyConeRecutSystem P k false
  /-- Uniform lookup by crossing order `negativeFirst : Bool`. -/
  system : (negativeFirst : Bool) → MM15HomotopyConeRecutSystem P k negativeFirst
  /-- Crossing-order transformation law for the two nonzero homotopy blocks. -/
  homotopy_crossingOrder : ∀ (negativeFirst : Bool) (σ : Fin 3 → Bool),
    (saddleHomotopyBlocks (P := P) (k := k) (!negativeFirst) (1 : Fin 4) (0 : Fin 5)).val σ σ =
        (saddleHomotopyBlocks (P := P) (k := k) negativeFirst (1 : Fin 4) (0 : Fin 5)).val σ σ ∧
      (saddleHomotopyBlocks (P := P) (k := k) (!negativeFirst) (3 : Fin 4) (1 : Fin 5)).val σ σ =
        -(saddleHomotopyBlocks (P := P) (k := k) negativeFirst (3 : Fin 4) (1 : Fin 5)).val σ σ
  /-- Crossing-order transformation law for the Figure 7 dual cone maps. -/
  figure7_crossingOrder_law : ∀ (negativeFirst : Bool) (σ : Fin 3 → Bool) (s : MM15Side),
    ((sideFigure7 (P := P) (k := k) (!negativeFirst) s).f (0 : Fin 1) (1 : Fin 4)).val σ σ =
        -((sideFigure7 (P := P) (k := k) negativeFirst s).f (0 : Fin 1) (1 : Fin 4)).val σ σ ∧
      ((sideFigure7 (P := P) (k := k) (!negativeFirst) s).f (0 : Fin 1) (2 : Fin 4)).val σ σ =
        ((sideFigure7 (P := P) (k := k) negativeFirst s).f (0 : Fin 1) (2 : Fin 4)).val σ σ

/-- Canonical flagship constructor assembling the complete Carter–Saito MM15 theory
for arbitrary pigments `P` and base ring `k` with zero additional hypotheses. -/
def canonicalMM15CompleteAssembly : MM15CompleteAssembly P k where
  negFirst := canonicalMM15System true
  posFirst := canonicalMM15System false
  system := canonicalMM15System
  homotopy_crossingOrder := saddleHomotopyBlocks_crossingOrder
  figure7_crossingOrder_law := figure7_crossingOrder

/-- Master theorem 1 (Homotopy, Recut-Cube & Dual-Cone Unification):
for every crossing order, the actual placed MM15 saddle maps are chain-homotopic in both
directions via the placed R2 strong deformation retracts, agree strictly after R2
projection onto `survivorCube`, and yield identical dual Figure 7 inclusion maps. -/
theorem master_mm15_homotopy_cone_recut_theorem (negativeFirst : Bool) :
    Cx.Homotopic (placedSaddle (P := P) (k := k) negativeFirst true)
        (placedViaR2Path negativeFirst) ∧
      Cx.Homotopic
        ((placedThroughSwapIso (P := P) (k := k) negativeFirst).hom ≫
          placedSaddle negativeFirst true ≫ (placedTurnbackEquiv negativeFirst).inv)
        (placedSaddle negativeFirst false) ∧
      ((placedThroughSwapIso (P := P) (k := k) negativeFirst).inv ≫
        placedSaddle negativeFirst false ≫ (placedBeforeR2 negativeFirst).hom =
          placedSaddle negativeFirst true ≫ (placedAfterR2 negativeFirst).hom) ∧
      (placedDualFigure7Before (P := P) (k := k) negativeFirst ≫
        (dualIso FoamCat.dualFunctor (placedThroughSwapIso negativeFirst)).inv =
          placedDualFigure7After negativeFirst) :=
  ⟨⟨placedMM15Homotopy negativeFirst⟩,
    ⟨placedMM15ReverseHomotopy negativeFirst⟩,
    placedReducedCone_eq negativeFirst,
    placedDualFigure7_eq negativeFirst⟩

/-- Master theorem 2 (Signed Evaluator Unification):
any oriented evaluator comparing two readings in shared endpoint charts against
(a) `(afterSaddleMap, viaR2)` yields chain homotopy,
(b) `(reducedConeBefore, reducedConeAfter)` yields strict equality, and
(c) `(figure7Before, figure7After)` yields strict equality;
moreover, the placed projection-side and dual Figure 7 maps canonically satisfy (b) and (c). -/
theorem master_mm15_signed_evaluator_theorem (negativeFirst : Bool) :
    (∀ {K L : Cx (FoamCat P k (Fin 3))} (source : K ≅ braidCube negativeFirst)
      (target : L ≅ afterCube negativeFirst) (left right : K ⟶ L),
      SignedEvaluatorComparison source target left right
        (afterSaddleMap negativeFirst) (viaR2 negativeFirst) Cx.Homotopic →
      Cx.Homotopic left right) ∧
    (∀ {K L : Cx (FoamCat P k (Fin 3))} (source : K ≅ braidCube negativeFirst)
      (target : L ≅ survivorCube) (left right : K ⟶ L),
      SignedEvaluatorComparison source target left right
        (reducedConeBefore negativeFirst) (reducedConeAfter negativeFirst) Eq →
      left = right) ∧
    (∀ {K L : Cx (FoamCat P k (Fin 3))}
      (source : K ≅ Cx.dual FoamCat.dualFunctor survivorCube)
      (target : L ≅ Cx.dual FoamCat.dualFunctor (braidCube negativeFirst))
      (left right : K ⟶ L),
      SignedEvaluatorComparison source target left right
        (figure7Before negativeFirst) (figure7After negativeFirst) Eq →
      left = right) :=
  ⟨fun source target left right h => mm15_eval_homotopic negativeFirst source target left right h,
    fun source target left right h => reducedCone_eval_eq negativeFirst source target left right h,
    fun source target left right h => figure7_eval_eq negativeFirst source target left right h⟩

/-- Master theorem 3 (Local Homotopy Blocks, Circle-Weight Orthogonality & Placed SDRs):
unifies the two local homotopy foams (`first_block`, `lastBlock`), `circleWeight`
orthogonality, and all SDR side conditions on both placed turnback complexes. -/
theorem master_mm15_sdr_and_homotopy_block_theorem (negativeFirst : Bool) :
    (saddleHomotopyBlocks (P := P) (k := k) negativeFirst (1 : Fin 4) (0 : Fin 5) =
        𝟙 (matching (e₁, 0))) ∧
      (∀ b σ,
        (∑ t : Bool, (lastBlock (P := P) (k := k) negativeFirst).val σ (Web.extend t σ) *
          circleWeight (P := P) t (!b)) =
        (saddleHomotopyBlocks negativeFirst (3 : Fin 4)
          (if b then (2 : Fin 5) else 1)).val σ σ) ∧
      (∀ a b : Bool,
        (∑ t : Bool, circleWeight (P := P) t a * circleWeight (P := P) t (!b)) =
          if a = b then 1 else 0) ∧
      ((placedBeforeContraction (P := P) (k := k) negativeFirst).h ≫
          (placedBeforeProj (P := P) (k := k) negativeFirst).f = 0 ∧
        (placedBeforeIncl (P := P) (k := k) negativeFirst).f ≫
          (placedBeforeContraction (P := P) (k := k) negativeFirst).h = 0 ∧
        (placedBeforeContraction (P := P) (k := k) negativeFirst).h ≫
          (placedBeforeContraction (P := P) (k := k) negativeFirst).h = 0) ∧
      ((placedAfterContraction (P := P) (k := k) negativeFirst).h ≫
          (placedAfterProj (P := P) (k := k) negativeFirst).f = 0 ∧
        (placedAfterIncl (P := P) (k := k) negativeFirst).f ≫
          (placedAfterContraction (P := P) (k := k) negativeFirst).h = 0 ∧
        (placedAfterContraction (P := P) (k := k) negativeFirst).h ≫
          (placedAfterContraction (P := P) (k := k) negativeFirst).h = 0) :=
  ⟨saddleHomotopyBlocks_one_zero negativeFirst,
    lastBlock_circleWeight_sum negativeFirst,
    circleWeight_orthogonality (P := P),
    placedBeforeR2_sdr negativeFirst,
    placedAfterR2_sdr negativeFirst⟩

/-- Master theorem 4 (Recut Admissible-State Completeness & Differential Identification):
unifies `stripColour` completeness, full recut cylinder evaluations, `d² = 0` on read placed
differentials, and the side-polymorphic circle split formula. -/
theorem master_mm15_recut_and_differential_theorem (negativeFirst : Bool) :
    (∀ after turned i j ω, (placedWeb after turned i j).Adm ω →
      ∃ t : Bool, ω = stripColour after turned i j (ω ∘ stripOut) t) ∧
    (∀ after σ,
      readPlacedBraidDifferential (P := P) (k := k) negativeFirst after σ =
        read (braidDifferential (P := P) (k := k) negativeFirst) σ) ∧
    (∀ after σ,
      readPlacedTurnbackDifferential (P := P) (k := k) negativeFirst after σ *
        readPlacedTurnbackDifferential (P := P) (k := k) negativeFirst after σ = 0) ∧
    (∀ (b : Bool) (s : MM15Side) (σ : Fin 3 → Bool),
      let v := s.circleVertex
      (∑ t : Bool, (recutSaddleEntry (P := P) (k := k) negativeFirst s.toBool v.1 v.2).val
          (stripInitial s.toBool false v.1 v.2 σ false)
          (stripInitial s.toBool true v.1 v.2 σ t) * circleWeight (P := P) t (!b)) =
        if b then 1 else T2.dot P (σ s.circlePigmentIdx)) :=
  ⟨stripColour_surjective_adm,
    readPlacedBraidDifferential_eq_read negativeFirst,
    readPlacedTurnbackDifferential_sq negativeFirst,
    sideSaddleEntry_split_circle negativeFirst⟩

end MasterAssembly

end ExoticS4.Gl2.Tangle.Movie.MM15HomotopyConeRecutAssembly
