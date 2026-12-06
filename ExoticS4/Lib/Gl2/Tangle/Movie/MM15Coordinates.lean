/- Lattice coordinates for MM15 (Bar-Natan l.1940–1945; F l.1346–1354). -/
module

public import ExoticS4.Lib.Gl2.Tangle.CxDual
public import ExoticS4.Lib.Gl2.Tangle.Dual
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Cone

/-!
# The deloop coordinates of the three T2 cubes

After erasing subdivisions and splitting the one circle, each vertex is a
matching on three arcs. Every foam between these matching summands has a
diagonal colouring matrix because all its arcs are outgoing boundary arcs.
The scalar equations of T2 can therefore be used in the foam lattice.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM15
open CategoryTheory Equiv Web
open ExoticS4.Spikes

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- A matching of three outgoing to three incoming ends with its stored shift. -/
abbrev Matching := Equiv.Perm (Fin 3) × ℤ

/-- The crossingless web represented by a matching and a shift. -/
abbrev matching (p : Matching) : FoamCat P k (Fin 3) :=
  ⟨Fin 3, ⟨p.1, Function.Embedding.refl _⟩, p.2⟩

/-- A finite family of fully cut webs, viewed in the matrix category. -/
abbrev family {I : Type} [Fintype I] (u : I → Matching) : Mat_ (FoamCat P k (Fin 3)) :=
  ⟨I, fun i => matching (u i)⟩

/-- A scalar block in a fixed boundary colouring extends to a homogeneous
foam in the original lattice when its diagonal lies in the indicated Hom. -/
def LatticeBlock (p q : Matching) (f : (Fin 3 → Bool) → R) : Prop :=
  IsFoam P k (matching (P := P) (k := k) p).web (matching (P := P) (k := k) q).web
    (q.2 - p.2) (Matrix.diagonal f)

private theorem lattice_zero (p q : Matching) :
    LatticeBlock (P := P) (k := k) p q 0 := by
  change IsFoam P k _ _ (q.2 - p.2) (Matrix.diagonal (fun _ : Fin 3 → Bool => (0 : R)))
  rw [Matrix.diagonal_zero]
  exact
    (IsFoam.zero (P := P) (k := k) (matching (P := P) (k := k) p).web
      (matching (P := P) (k := k) q).web (q.2 - p.2))

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem adm_matching (p : Matching) (σ : Fin 3 → Bool) :
    (matching (P := P) (k := k) p).web.Adm σ := fun c hc => (hc ⟨c, rfl⟩).elim

private theorem lattice_one (p : Matching) :
    LatticeBlock (P := P) (k := k) p p 1 := by
  have h : ((matching (P := P) (k := k) p).web.proj : Matrix _ _ R) =
      Matrix.diagonal (fun _ => 1) := congrArg Matrix.diagonal
        (funext fun σ => chi_pos (adm_matching (P := P) (k := k) p σ))
  change IsFoam P k _ _ (p.2 - p.2) (Matrix.diagonal (fun _ => 1))
  rw [← h, sub_self]
  exact IsFoam.id (matching p).web

private theorem lattice_dot (p : Equiv.Perm (Fin 3)) (n : ℤ) (i : Fin 3) :
    LatticeBlock (P := P) (k := k) (p, n) (p, n + 2)
      (fun σ => T2.dot P (σ i)) := by
  have h : (matching (P := P) (k := k) (p, n)).web.dotMat P i =
      Matrix.diagonal (fun σ => T2.dot P (σ i)) := congrArg Matrix.diagonal
        (funext fun σ => by rw [chi_pos (adm_matching (P := P) (k := k) (p, n) σ), one_mul]; rfl)
  change IsFoam P k _ _ (n + 2 - n) (Matrix.diagonal (fun σ => T2.dot P (σ i)))
  rw [← h, add_sub_cancel_left]
  exact IsFoam.dot (matching (p, n)).web i

private theorem lattice_saddle (p : Equiv.Perm (Fin 3)) (n : ℤ) (i j : Fin 3)
    (h : i ≠ j) :
    LatticeBlock (P := P) (k := k) (p, n) (swap i j * p, n + 1)
      (fun σ => T2.saddle P (σ i) (σ j)) := by
  have hval : (matching (P := P) (k := k) (p, n)).web.saddleMat P i j =
      Matrix.diagonal (fun σ => T2.saddle P (σ i) (σ j)) := congrArg Matrix.diagonal
        (funext fun σ => by
          simp [chi, adm_matching (P := P) (k := k) (p, n) σ, T2.saddle, ite_mul])
  change IsFoam P k _ _ (n + 1 - n) (Matrix.diagonal (fun σ => T2.saddle P (σ i) (σ j)))
  rw [← hval, add_sub_cancel_left]
  exact IsFoam.saddle (matching (p, n)).web i j h

private theorem lattice_neg {p q : Matching} {f : (Fin 3 → Bool) → R}
    (h : LatticeBlock (P := P) (k := k) p q f) :
    LatticeBlock (P := P) (k := k) p q (-f) := by
  unfold LatticeBlock
  exact ((Matrix.diagonal_neg f) ▸ (-(FoamCat.homMk _ h : matching p ⟶ matching q)).property)

/-- Scalar matrices are read with target rows and source columns. This is
opposite to the order of arguments in `Mat_`. -/
def lift {I J : Type} [Fintype I] [Fintype J] {u : I → Matching} {v : J → Matching}
    (F : (Fin 3 → Bool) → Matrix J I R)
    (h : ∀ i j, LatticeBlock (P := P) (k := k) (u i) (v j) (fun σ => F σ j i)) :
    family (P := P) (k := k) u ⟶ family (P := P) (k := k) v :=
  fun i j => FoamCat.homMk (Matrix.diagonal (fun σ => F σ j i)) (h i j)


/-- Read a foam matrix at a fixed outgoing boundary colouring. -/
def read {I J : Type} [Fintype I] [Fintype J] {u : I → Matching} {v : J → Matching}
    (F : family (P := P) (k := k) u ⟶ family (P := P) (k := k) v)
    (σ : Fin 3 → Bool) : Matrix J I R := fun j i => (F i j).val σ σ

@[simp] theorem read_lift {I J : Type} [Fintype I] [Fintype J] {u : I → Matching}
    {v : J → Matching} (F : (Fin 3 → Bool) → Matrix J I R) (h) (σ : Fin 3 → Bool) :
    read (lift (P := P) (k := k) (u := u) (v := v) F h) σ = F σ :=
  funext fun _ => funext fun _ => Matrix.diagonal_apply_eq _ _

private theorem matching_off_diagonal {p q : Matching}
    (f : matching (P := P) (k := k) p ⟶ matching (P := P) (k := k) q)
    {σ τ : Fin 3 → Bool} (h : σ ≠ τ) : f.val σ τ = 0 :=
  not_not.mp (fun hn => h (f.property.supported σ τ hn).2.2.1)

/-- The boundary entries detect equality in the generated foam lattice. -/
theorem read_injective {I J : Type} [Fintype I] [Fintype J] {u : I → Matching}
    {v : J → Matching} {F G : family (P := P) (k := k) u ⟶ family (P := P) (k := k) v}
    (h : ∀ σ, read F σ = read G σ) : F = G := by
  classical
  refine Mat_.hom_ext _ _ fun i j => FoamCat.hom_ext (Matrix.ext fun σ τ => ?_)
  exact if hs : σ = τ then hs ▸ congrFun (congrFun (h σ) j) i
    else (matching_off_diagonal (F i j) hs).trans (matching_off_diagonal (G i j) hs).symm

private def readEntry (p q : Matching) (σ : Fin 3 → Bool) :
    (matching (P := P) (k := k) p ⟶ matching (P := P) (k := k) q) →+ R where
  toFun f := f.val σ σ
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem read_comp {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {u : I → Matching} {v : J → Matching} {w : L → Matching}
    (F : family (P := P) (k := k) u ⟶ family (P := P) (k := k) v)
    (G : family (P := P) (k := k) v ⟶ family (P := P) (k := k) w)
    (σ : Fin 3 → Bool) : read (F ≫ G) σ = read G σ * read F σ := by
  classical
  ext l i
  rw [read, Mat_.comp_apply]
  change readEntry (u i) (w l) σ (∑ j, F i j ≫ G j l) = _
  rw [map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ((F i j).val ⬝ (G j l).val) σ σ = (G j l).val σ σ * (F i j).val σ σ
  rw [Matrix.mul_apply, Finset.sum_eq_single σ, mul_comm]
  · exact fun τ _ h => by rw [matching_off_diagonal (F i j) h.symm, zero_mul]
  · exact fun h => (h (Finset.mem_univ σ)).elim

@[simp] theorem read_add {I J : Type} [Fintype I] [Fintype J] {u : I → Matching}
    {v : J → Matching} (F G : family (P := P) (k := k) u ⟶ family (P := P) (k := k) v)
    (σ : Fin 3 → Bool) : read (F + G) σ = read F σ + read G σ := rfl

@[simp] theorem read_zero {I J : Type} [Fintype I] [Fintype J] {u : I → Matching}
    {v : J → Matching} (σ : Fin 3 → Bool) :
    read (0 : family (P := P) (k := k) u ⟶ family (P := P) (k := k) v) σ = 0 := rfl


/-- The first adjacent turnback, in the outgoing labels of T2. -/
abbrev e₁ : Equiv.Perm (Fin 3) := swap 0 1

/-- The second adjacent turnback, in the outgoing labels of T2. -/
abbrev e₂ : Equiv.Perm (Fin 3) := swap 0 2

/-- The final resolution of the point braid. -/
abbrev lastMatching : Equiv.Perm (Fin 3) := swap 1 2 * e₁

/-- The matching that survives both R2 contractions. -/
abbrev survivorMatching : Equiv.Perm (Fin 3) := swap 1 2 * e₂

/-- Ordering `00,10,01,11`, before changing the front disk. -/
def braidMatchings : Fin 4 → Matching := ![(1, -1), (e₁, 0), (e₂, 0), (lastMatching, 1)]

/-- The circle at `01` is split into its cup and dotted cup. -/
def beforeMatchings : Fin 5 → Matching :=
  ![(e₂, 0), (survivorMatching, 1), (e₂, 2), (e₂, 0), (e₂, 2)]

/-- The circle at `10` is split into its cup and dotted cup. -/
def afterMatchings : Fin 5 → Matching :=
  ![(e₁, 0), (e₁, 2), (e₁, 0), (survivorMatching, 1), (e₁, 2)]

/-- The common flat matching in the R2 clips. -/
def reducedMatching : Fin 1 → Matching := fun _ => (survivorMatching, 1)

/-- The Koszul sign of the second differential on the initial vertex. -/
def epsilon (negativeFirst : Bool) : R := if negativeFirst then 1 else -1

omit [Invertible (2 : R)] in
private theorem epsilon_sq (negativeFirst : Bool) : (epsilon (R := R) negativeFirst) ^ 2 = 1 := by
  cases negativeFirst <;> simp [epsilon]

private theorem saddle_block (p q : Matching) (i j : Fin 3) (hij : i ≠ j)
    (hp : q.1 = swap i j * p.1) (hn : q.2 = p.2 + 1) :
    LatticeBlock (P := P) (k := k) p q (fun σ => T2.saddle P (σ i) (σ j)) :=
  (Prod.ext hp hn : q = (swap i j * p.1, p.2 + 1)).symm ▸ lattice_saddle p.1 p.2 i j hij

private theorem dot_block (p q : Matching) (i : Fin 3) (hp : q.1 = p.1)
    (hn : q.2 = p.2 + 2) : LatticeBlock (P := P) (k := k) p q (fun σ => T2.dot P (σ i)) :=
  (Prod.ext hp hn : q = (p.1, p.2 + 2)).symm ▸ lattice_dot p.1 p.2 i

private theorem identity_block (p q : Matching) (h : q = p) :
    LatticeBlock (P := P) (k := k) p q (fun _ => 1) :=
  h.symm ▸ lattice_one p

local macro "unsigned_block" : tactic => `(tactic|
  first
  | exact lattice_zero _ _
  | exact identity_block _ _ rfl
  | exact dot_block _ _ _ rfl rfl
  | exact saddle_block _ _ _ _ (by decide) (Equiv.ext fun c => by decide +revert) rfl)

local macro "signed_block" : tactic => `(tactic|
  first
  | unsigned_block
  | apply lattice_neg
    unsigned_block)

/-- Differential blocks of the actual matching coordinates of the point braid. -/
def braidDifferential (negativeFirst : Bool) :
    family (P := P) (k := k) braidMatchings ⟶ family (P := P) (k := k) braidMatchings :=
  lift (fun σ => T2.braidD P (σ 0) (σ 1) (σ 2) (epsilon negativeFirst)) (by
    intro i j
    cases negativeFirst <;> fin_cases i <;> fin_cases j <;>
      simp only [T2.braidD, epsilon, Bool.false_eq_true, ↓reduceIte,
        one_mul, neg_one_mul, neg_neg,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> signed_block)

/-- The before-braid differential, with the first circle coordinates. -/
def beforeDifferential (negativeFirst : Bool) :
    family (P := P) (k := k) beforeMatchings ⟶ family (P := P) (k := k) beforeMatchings :=
  lift (fun σ => T2.beforeD P (σ 1) (σ 2) (epsilon negativeFirst)) (by
    intro i j
    cases negativeFirst <;> fin_cases i <;> fin_cases j <;>
      simp only [T2.beforeD, epsilon, Bool.false_eq_true, ↓reduceIte,
        one_mul, neg_one_mul, neg_neg,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> signed_block)

/-- The after-braid differential, with the second circle coordinates. -/
def afterDifferential (negativeFirst : Bool) :
    family (P := P) (k := k) afterMatchings ⟶ family (P := P) (k := k) afterMatchings :=
  lift (fun σ => T2.afterD P (σ 0) (σ 2) (epsilon negativeFirst)) (by
    intro i j
    cases negativeFirst <;> fin_cases i <;> fin_cases j <;>
      simp only [T2.afterD, epsilon, Bool.false_eq_true, ↓reduceIte,
        one_mul, neg_one_mul, neg_neg,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> signed_block)

/-- The four foams of the saddle bundle before the braid, in circle coordinates. -/
def beforeSaddleBlocks :
    family (P := P) (k := k) braidMatchings ⟶ family (P := P) (k := k) beforeMatchings :=
  lift (fun σ => T2.beforeSaddle P (σ 0) (σ 1) (σ 2)) (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [T2.beforeSaddle,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> unsigned_block)

/-- The four foams of the saddle bundle after the braid, in circle coordinates. -/
def afterSaddleBlocks :
    family (P := P) (k := k) braidMatchings ⟶ family (P := P) (k := k) afterMatchings :=
  lift (fun σ => T2.afterSaddle P (σ 0) (σ 1) (σ 2)) (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [T2.afterSaddle,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> unsigned_block)

/-- The cap correction and survivor of the before-braid projection. -/
def beforeProjectionBlocks (negativeFirst : Bool) :
    family (P := P) (k := k) beforeMatchings ⟶ family (P := P) (k := k) reducedMatching :=
  lift (fun σ => T2.projectBefore P (σ 1) (σ 2) (epsilon negativeFirst)) (by
    intro i j
    cases negativeFirst <;> fin_cases i <;> fin_cases j <;>
      simp only [T2.projectBefore, epsilon, Bool.false_eq_true, ↓reduceIte, neg_neg,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> signed_block)

/-- The cup correction and survivor of the after-braid inclusion. -/
def afterInclusionBlocks (negativeFirst : Bool) :
    family (P := P) (k := k) reducedMatching ⟶ family (P := P) (k := k) afterMatchings :=
  lift (fun σ => T2.includeAfter P (σ 0) (σ 2) (epsilon negativeFirst)) (by
    intro i j
    cases negativeFirst <;> fin_cases i <;> fin_cases j <;>
      simp only [T2.includeAfter, epsilon, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> signed_block)

/-- The cap correction and survivor of the after-braid projection. -/
def afterProjectionBlocks (negativeFirst : Bool) :
    family (P := P) (k := k) afterMatchings ⟶ family (P := P) (k := k) reducedMatching :=
  lift (fun σ => projectAfter P (σ 0) (σ 2) (epsilon negativeFirst)) (by
    intro i j
    cases negativeFirst <;> fin_cases i <;> fin_cases j <;>
      simp only [projectAfter, epsilon, Bool.false_eq_true, ↓reduceIte,
        one_mul, neg_one_mul, neg_neg,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> signed_block)

/-- The complete two-block foam homotopy in the split circle coordinates. -/
def saddleHomotopyBlocks (negativeFirst : Bool) :
    family (P := P) (k := k) braidMatchings ⟶ family (P := P) (k := k) afterMatchings :=
  lift (fun σ => T2.saddleH P (σ 1) (σ 2) (epsilon negativeFirst)) (by
    intro i j
    cases negativeFirst <;> fin_cases i <;> fin_cases j <;>
      simp only [T2.saddleH, epsilon, Bool.false_eq_true, ↓reduceIte,
        one_mul, neg_one_mul, neg_neg,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> signed_block)

/-- The full MM15 matrix relation holds in the generated foam lattice. It
includes every off-diagonal cube block and holds for both crossing orders. -/
theorem saddle_homotopy_blocks (negativeFirst : Bool) :
    (braidDifferential (P := P) (k := k) negativeFirst ≫ saddleHomotopyBlocks negativeFirst) +
        saddleHomotopyBlocks negativeFirst ≫ afterDifferential negativeFirst +
        beforeSaddleBlocks ≫ beforeProjectionBlocks negativeFirst ≫
          afterInclusionBlocks negativeFirst = afterSaddleBlocks := by
  apply read_injective
  intro σ
  simp only [read_add, read_comp, braidDifferential, afterDifferential, saddleHomotopyBlocks,
    beforeSaddleBlocks, beforeProjectionBlocks, afterInclusionBlocks, afterSaddleBlocks, read_lift]
  have h := eq_sub_iff_add_eq.mp (T2.mm15 P (σ 0) (σ 1) (σ 2) _ (epsilon_sq negativeFirst))
  rw [add_comm (T2.afterD P (σ 0) (σ 2) (epsilon negativeFirst) *
    T2.saddleH P (σ 1) (σ 2) (epsilon negativeFirst))] at h
  exact h

/-- After cancelling both bigons, both saddle maps agree exactly in the foam
lattice. This is the projection-side reduced cone comparison. -/
theorem reduced_saddle_blocks (negativeFirst : Bool) :
    afterSaddleBlocks (P := P) (k := k) ≫ afterProjectionBlocks negativeFirst =
      beforeSaddleBlocks ≫ beforeProjectionBlocks negativeFirst := by
  apply read_injective
  intro σ
  simpa only [read_comp, afterSaddleBlocks, afterProjectionBlocks, beforeSaddleBlocks,
    beforeProjectionBlocks, read_lift] using reduced_saddle_eq P (σ 0) (σ 1) (σ 2)
      (epsilon negativeFirst)


/-- Homological degrees in the through cube. -/
def braidDegrees : Fin 4 → ℤ := ![-1, 0, 0, 1]

/-- Homological degrees in either turnback cube after delooping. -/
def turnbackDegrees : Fin 5 → ℤ := ![-1, 0, 0, 0, 1]

private theorem homogeneous_lift {I J : Type} [Fintype I] [Fintype J]
    {u : I → Matching} {v : J → Matching} {d : I → ℤ} {e : J → ℤ} {r : ℤ}
    (F : (Fin 3 → Bool) → Matrix J I R) (h)
    (hs : ∀ i j, e j ≠ d i + r → ∀ σ, F σ j i = 0) :
    IsHomog d e r (lift (P := P) (k := k) (u := u) (v := v) F h) := by
  intro i j hn
  by_contra hn'
  apply hn
  exact FoamCat.hom_ext (by
    change Matrix.diagonal (fun σ => F σ j i) = 0
    simp only [hs i j hn', Matrix.diagonal_zero])

omit [Invertible (2 : R)] in
private theorem braid_square (x y z : Bool) (e : R) :
    T2.braidD P x y z e * T2.braidD P x y z e = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T2.braidD, Matrix.mul_apply, Fin.sum_univ_succ, T2.saddle]
  split_ifs <;> simp_all [mul_assoc]
  ring

private theorem before_square (y z : Bool) (e : R) :
    T2.beforeD P y z e * T2.beforeD P y z e = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T2.beforeD, Matrix.mul_apply, Fin.sum_univ_succ]
  have h := T2.saddle_sq P y z
  linear_combination -e * h

private theorem after_square (x z : Bool) (e : R) :
    T2.afterD P x z e * T2.afterD P x z e = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [T2.afterD, Matrix.mul_apply, Fin.sum_univ_succ]
  have h := T2.saddle_sq P x z
  linear_combination e * h

/-- The four-term complex in the normalized through coordinates. -/
def braidCube (negativeFirst : Bool) : Cx (FoamCat P k (Fin 3)) where
  X := family braidMatchings
  deg := braidDegrees
  d := braidDifferential negativeFirst
  d_deg := by
    apply homogeneous_lift
    intro i j h σ
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  d_comp_d := read_injective fun σ => by
    simpa only [read_comp, braidDifferential, read_lift, read_zero] using
      braid_square (P := P) (σ 0) (σ 1) (σ 2) (epsilon negativeFirst)

/-- The before-braid turnback complex in integral circle coordinates. -/
def beforeCube (negativeFirst : Bool) : Cx (FoamCat P k (Fin 3)) where
  X := family beforeMatchings
  deg := turnbackDegrees
  d := beforeDifferential negativeFirst
  d_deg := by
    apply homogeneous_lift
    intro i j h σ
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  d_comp_d := read_injective fun σ => by
    simpa only [read_comp, beforeDifferential, read_lift, read_zero] using
      before_square (P := P) (σ 1) (σ 2) (epsilon negativeFirst)

/-- The after-braid turnback complex in integral circle coordinates. -/
def afterCube (negativeFirst : Bool) : Cx (FoamCat P k (Fin 3)) where
  X := family afterMatchings
  deg := turnbackDegrees
  d := afterDifferential negativeFirst
  d_deg := by
    apply homogeneous_lift
    intro i j h σ
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  d_comp_d := read_injective fun σ => by
    simpa only [read_comp, afterDifferential, read_lift, read_zero] using
      after_square (P := P) (σ 0) (σ 2) (epsilon negativeFirst)

/-- Both contraction maps factor through this one-term complex. -/
def survivorCube : Cx (FoamCat P k (Fin 3)) where
  X := family reducedMatching
  deg := fun _ => 0
  d := 0
  d_deg := IsHomog.zero
  d_comp_d := Limits.zero_comp

/-- The normalized saddle with the front disk above the braid. -/
def beforeSaddleMap (negativeFirst : Bool) : braidCube (P := P) (k := k) negativeFirst ⟶
    beforeCube negativeFirst where
  f := beforeSaddleBlocks
  deg := by
    apply homogeneous_lift
    intro i j h σ
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  comm := read_injective fun σ => by
    simpa only [braidCube, beforeCube, read_comp, beforeSaddleBlocks, beforeDifferential,
      braidDifferential, read_lift] using
      (T2.before_saddle_chain P (σ 0) (σ 1) (σ 2) (epsilon negativeFirst)).symm

/-- The normalized cap correction and surviving cylinder for the first R2. -/
def beforeProjection (negativeFirst : Bool) : beforeCube (P := P) (k := k) negativeFirst ⟶
    survivorCube where
  f := beforeProjectionBlocks negativeFirst
  deg := by
    apply homogeneous_lift
    intro i j h σ
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  comm := read_injective fun σ => by
    simpa only [beforeCube, survivorCube, Limits.comp_zero, read_zero, read_comp,
      beforeProjectionBlocks, beforeDifferential, read_lift] using
      (T2.flat_faces P (σ 0) (σ 1) (σ 2) _ (epsilon_sq negativeFirst)).1

/-- The normalized surviving cylinder and cup correction for the second R2. -/
def afterInclusion (negativeFirst : Bool) : survivorCube (P := P) (k := k) ⟶
    afterCube negativeFirst where
  f := afterInclusionBlocks negativeFirst
  deg := by
    apply homogeneous_lift
    intro i j h σ
    fin_cases i
    fin_cases j <;> first | rfl | exact (h rfl).elim
  comm := read_injective fun σ => by
    simpa only [afterCube, survivorCube, Limits.zero_comp, read_zero, read_comp,
      afterInclusionBlocks, afterDifferential, read_lift] using
      (T2.flat_faces P (σ 0) (σ 1) (σ 2) _ (epsilon_sq negativeFirst)).2.symm

/-- The normalized path which applies the saddle before the braid and then
removes and reinserts the turnback bigon. -/
def viaR2 (negativeFirst : Bool) : braidCube (P := P) (k := k) negativeFirst ⟶
    afterCube negativeFirst :=
  beforeSaddleMap negativeFirst ≫ beforeProjection negativeFirst ≫ afterInclusion negativeFirst

private theorem h_blocks_degree (negativeFirst : Bool) :
    IsHomog braidDegrees turnbackDegrees (-1)
      (saddleHomotopyBlocks (P := P) (k := k) negativeFirst) :=
  homogeneous_lift _ _ (by
    intro i j h σ
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim)

/-- The two-block homotopy gives the actual chain-map equation for the
saddle after the braid. -/
def afterSaddleMap (negativeFirst : Bool) : braidCube (P := P) (k := k) negativeFirst ⟶
    afterCube negativeFirst where
  f := afterSaddleBlocks
  deg := by
    apply homogeneous_lift
    intro i j h σ
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  comm := by
    let K := braidCube (P := P) (k := k) negativeFirst
    let L := afterCube (P := P) (k := k) negativeFirst
    let h : K.X ⟶ L.X := saddleHomotopyBlocks negativeFirst
    let f : K ⟶ L := viaR2 negativeFirst
    change K.d ≫ afterSaddleBlocks = afterSaddleBlocks ≫ L.d
    rw [← saddle_homotopy_blocks (P := P) (k := k) negativeFirst]
    change K.d ≫ (K.d ≫ h + h ≫ L.d + f.f) = (K.d ≫ h + h ≫ L.d + f.f) ≫ L.d
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, f.comm,
      ← Category.assoc K.d K.d h, K.d_comp_d, Limits.zero_comp,
      L.d_comp_d, Limits.comp_zero, zero_add, add_zero]

/-- The MM15 clips are homotopic in the normalized generated-foam complexes,
with the same sign for either crossing order. The two nonzero homotopy blocks
are the matching cylinder and the signed saddle into the undotted cup. -/
def normalizedHomotopy (negativeFirst : Bool) :
    Cx.Homotopy (afterSaddleMap (P := P) (k := k) negativeFirst) (viaR2 negativeFirst) where
  h := saddleHomotopyBlocks negativeFirst
  deg := by exact h_blocks_degree negativeFirst
  eq := (saddle_homotopy_blocks negativeFirst).symm


private theorem after_projection_chain (x z : Bool) (e : R) :
    projectAfter P x z e * T2.afterD P x z e = 0 := by
  ext i j
  fin_cases i
  fin_cases j <;> simp [projectAfter, T2.afterD, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The normalized cap correction and surviving cylinder for the second R2. -/
def afterProjection (negativeFirst : Bool) : afterCube (P := P) (k := k) negativeFirst ⟶
    survivorCube where
  f := afterProjectionBlocks negativeFirst
  deg := by
    apply homogeneous_lift
    intro i j h σ
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  comm := read_injective fun σ => by
    simpa only [afterCube, survivorCube, Limits.comp_zero, read_zero, read_comp,
      afterProjectionBlocks, afterDifferential, read_lift] using
      after_projection_chain (P := P) (σ 0) (σ 2) (epsilon negativeFirst)

/-- Both cone maps for the projection variant of Bar-Natan Lemma 4.5 agree
as chain maps in the integral foam coordinates (BN l.1942–1945). -/
theorem reducedConeMap_eq (negativeFirst : Bool) :
    afterSaddleMap (P := P) (k := k) negativeFirst ≫ afterProjection negativeFirst =
      beforeSaddleMap negativeFirst ≫ beforeProjection negativeFirst :=
  Cx.hom_ext (reduced_saddle_blocks negativeFirst)


/-- Reversing the reduced comparison exchanges projections with inclusions.
This is the algebraic dual of the projection reading (BN l.938–951). -/
theorem reducedDualConeMap_eq (negativeFirst : Bool) :
    Cx.dualHom FoamCat.dualFunctor (afterProjection (P := P) (k := k) negativeFirst) ≫
        Cx.dualHom FoamCat.dualFunctor (afterSaddleMap negativeFirst) =
      Cx.dualHom FoamCat.dualFunctor (beforeProjection negativeFirst) ≫
        Cx.dualHom FoamCat.dualFunctor (beforeSaddleMap negativeFirst) := by
  simpa only [Cx.dualHom_comp] using
    congrArg (Cx.dualHom FoamCat.dualFunctor) (reducedConeMap_eq negativeFirst)

/-- The complementary cup correction in the first R2 contraction. A chosen
crossing swap takes the surviving coefficient to `-epsilon`. -/
def includeBefore (P : Pigments R) (y z : Bool) (e : R) : Matrix (Fin 5) (Fin 1) R :=
  !![0; -e; -T2.saddle P y z; 0; 0]

/-- The cap and cup contracting homotopy in the before-side coordinates. -/
def beforeContractionMatrix (e : R) : Matrix (Fin 5) (Fin 5) R :=
  !![0, 0, 0, -e, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, -1; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]

/-- The cap and cup contracting homotopy in the after-side coordinates. -/
def afterContractionMatrix (e : R) : Matrix (Fin 5) (Fin 5) R :=
  !![0, 0, -1, 0, 0; 0, 0, 0, 0, e; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0]

private theorem before_inclusion_chain (y z : Bool) (e : R) (he : e ^ 2 = 1) :
    T2.beforeD P y z e * includeBefore P y z e = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T2.beforeD, includeBefore, Matrix.mul_apply, Fin.sum_univ_succ]
  linear_combination T2.saddle P y z * he

/-- The cup correction and surviving cylinder for the first R2. -/
def beforeInclusionBlocks (negativeFirst : Bool) :
    family (P := P) (k := k) reducedMatching ⟶ family (P := P) (k := k) beforeMatchings :=
  lift (fun σ => includeBefore P (σ 1) (σ 2) (epsilon negativeFirst)) (by
    intro i j
    cases negativeFirst <;> fin_cases i <;> fin_cases j <;>
      simp only [includeBefore, epsilon, Bool.false_eq_true, ↓reduceIte, neg_neg,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> signed_block)
/-- The first R2 inclusion as a chain map. -/
def beforeInclusion (negativeFirst : Bool) : survivorCube (P := P) (k := k) ⟶
    beforeCube negativeFirst where
  f := beforeInclusionBlocks negativeFirst
  deg := by
    apply homogeneous_lift
    intro i j h σ
    fin_cases i
    fin_cases j <;> first | rfl | exact (h rfl).elim
  comm := read_injective fun σ => by
    simpa only [beforeCube, survivorCube, Limits.zero_comp, read_zero, read_comp,
      beforeDifferential, beforeInclusionBlocks, read_lift] using
      (before_inclusion_chain (P := P) (σ 1) (σ 2) _ (epsilon_sq negativeFirst)).symm

@[simp] theorem read_id {I : Type} [Fintype I] [DecidableEq I] {u : I → Matching}
    (σ : Fin 3 → Bool) :
    read (𝟙 (family (P := P) (k := k) u)) σ = 1 := by
  classical
  ext j i
  by_cases hij : i = j
  · subst j
    simp only [read, Mat_.id_apply_self, FoamCat.id_val, proj_apply_self,
      chi_pos (adm_matching (P := P) (k := k) (u i) σ), Matrix.one_apply_eq]
  · simp only [read, Mat_.id_apply_of_ne (family u) i j hij, FoamCat.zero_val, Matrix.zero_apply,
      Matrix.one_apply_ne (Ne.symm hij)]

/-- The first R2 inclusion followed by projection is the identity of the
surviving matching, in either crossing order. -/
theorem before_roundTrip (negativeFirst : Bool) :
    beforeInclusion (P := P) (k := k) negativeFirst ≫ beforeProjection negativeFirst =
      𝟙 survivorCube := by
  apply Cx.hom_ext
  change beforeInclusionBlocks negativeFirst ≫ beforeProjectionBlocks negativeFirst =
    𝟙 (family reducedMatching)
  apply read_injective
  intro σ
  simp only [read_comp, beforeInclusionBlocks, beforeProjectionBlocks, read_lift, read_id]
  ext i j
  fin_cases i
  fin_cases j
  simpa [includeBefore, T2.projectBefore, Matrix.mul_apply, Fin.sum_univ_succ, pow_two] using
    (epsilon_sq (R := R) negativeFirst)

/-- The second R2 inclusion and projection cancel exactly on the survivor. -/
theorem after_roundTrip (negativeFirst : Bool) :
    afterInclusion (P := P) (k := k) negativeFirst ≫ afterProjection negativeFirst =
      𝟙 survivorCube := by
  apply Cx.hom_ext
  change afterInclusionBlocks negativeFirst ≫ afterProjectionBlocks negativeFirst =
    𝟙 (family reducedMatching)
  apply read_injective
  intro σ
  simp only [read_comp, afterInclusionBlocks, afterProjectionBlocks, read_lift, read_id]
  ext i j
  fin_cases i
  fin_cases j
  simp [projectAfter, T2.includeAfter, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The two contracting homotopy blocks on the before side. -/
def beforeContractionBlocks (negativeFirst : Bool) :
    family (P := P) (k := k) beforeMatchings ⟶ family (P := P) (k := k) beforeMatchings :=
  lift (fun _ => beforeContractionMatrix (epsilon negativeFirst)) (by
    intro i j
    cases negativeFirst <;> fin_cases i <;> fin_cases j <;>
      simp only [beforeContractionMatrix, epsilon, Bool.false_eq_true, ↓reduceIte, neg_neg,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> signed_block)

/-- Cap and cup homotopies cancelling the two pairs of summands on the before side. -/
def beforeContraction (negativeFirst : Bool) :
    Cx.Homotopy (beforeProjection (P := P) (k := k) negativeFirst ≫ beforeInclusion negativeFirst)
      (𝟙 (beforeCube negativeFirst)) where
  h := beforeContractionBlocks negativeFirst
  deg := by
    apply homogeneous_lift
    intro i j h σ
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  eq := by
    change beforeProjectionBlocks (P := P) (k := k) negativeFirst ≫
        beforeInclusionBlocks negativeFirst =
      (beforeDifferential (P := P) (k := k) negativeFirst ≫ beforeContractionBlocks negativeFirst) +
        (beforeContractionBlocks (P := P) (k := k) negativeFirst ≫
          beforeDifferential negativeFirst) +
        𝟙 (family (P := P) (k := k) beforeMatchings)
    apply read_injective
    intro σ
    simp only [read_comp, read_add, beforeProjectionBlocks, beforeInclusionBlocks,
      beforeDifferential, beforeContractionBlocks, read_lift, read_id]
    cases negativeFirst <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [includeBefore, T2.projectBefore, T2.beforeD, beforeContractionMatrix,
        epsilon, Matrix.mul_apply, T2.saddle_sq, ← pow_two]
    all_goals ring

/-- The two contracting homotopy blocks on the after side. -/
def afterContractionBlocks (negativeFirst : Bool) :
    family (P := P) (k := k) afterMatchings ⟶ family (P := P) (k := k) afterMatchings :=
  lift (fun _ => afterContractionMatrix (epsilon negativeFirst)) (by
    intro i j
    cases negativeFirst <;> fin_cases i <;> fin_cases j <;>
      simp only [afterContractionMatrix, epsilon, Bool.false_eq_true, ↓reduceIte,
        Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk] <;> signed_block)

/-- Cap and cup homotopies cancelling the two pairs of summands on the after side. -/
def afterContraction (negativeFirst : Bool) :
    Cx.Homotopy (afterProjection (P := P) (k := k) negativeFirst ≫ afterInclusion negativeFirst)
      (𝟙 (afterCube negativeFirst)) where
  h := afterContractionBlocks negativeFirst
  deg := by
    apply homogeneous_lift
    intro i j h σ
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  eq := by
    change afterProjectionBlocks (P := P) (k := k) negativeFirst ≫
        afterInclusionBlocks negativeFirst =
      (afterDifferential (P := P) (k := k) negativeFirst ≫ afterContractionBlocks negativeFirst) +
        (afterContractionBlocks (P := P) (k := k) negativeFirst ≫
          afterDifferential negativeFirst) +
        𝟙 (family (P := P) (k := k) afterMatchings)
    apply read_injective
    intro σ
    simp only [read_comp, read_add, afterProjectionBlocks, afterInclusionBlocks,
      afterDifferential, afterContractionBlocks, read_lift, read_id]
    cases negativeFirst <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [T2.includeAfter, projectAfter, T2.afterD, afterContractionMatrix,
        epsilon, Matrix.mul_apply, T2.saddle_sq, ← pow_two]

/-- The before-side R2 contraction on the concrete foam coordinates. -/
def beforeR2 (negativeFirst : Bool) :
    Cx.HEquiv (beforeCube (P := P) (k := k) negativeFirst) survivorCube where
  hom := beforeProjection negativeFirst
  inv := beforeInclusion negativeFirst
  hom_inv := ⟨beforeContraction negativeFirst⟩
  inv_hom := .of_eq (before_roundTrip negativeFirst)

/-- The after-side R2 contraction on the concrete foam coordinates. -/
def afterR2 (negativeFirst : Bool) :
    Cx.HEquiv (afterCube (P := P) (k := k) negativeFirst) survivorCube where
  hom := afterProjection negativeFirst
  inv := afterInclusion negativeFirst
  hom_inv := ⟨afterContraction negativeFirst⟩
  inv_hom := .of_eq (after_roundTrip negativeFirst)

end ExoticS4.Gl2.Tangle.MovieMove.MM15
