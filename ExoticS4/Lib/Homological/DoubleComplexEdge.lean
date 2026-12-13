/-
First-quadrant double complexes of modules, total cohomology, E₁/E₂ pages, shifted 5-term exact
sequence (Paper X Lemma 8.2), single-row collapse, naturality, and concrete instantiations.
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Shifted 5-Term Edge Sequence of a First-Quadrant Double Complex

This module develops a self-contained pure-Mathlib theory of first-quadrant cohomological double
complexes of `R`-modules (over any `[CommRing R]`), their total complexes, their vertical `E₁` and
horizontal `E₂` spectral-sequence pages, and the **shifted 5-term exact sequence** at an arbitrary
vertical vanishing threshold `q₀` (Paper X, Lemma 8.2).

## Main definitions and results

* `FirstQuadDoubleComplex`: a first-quadrant anticommuting double complex `(K^{p,q}, dH, dV)` of
  `R`-modules (`p, q : ℕ`), together with `CommFirstQuadDoubleComplex.toAnticomm` converting a
  commuting double complex via the `(-1)^p` vertical sign twist.
* `Tot`, `dTot`, `dTot_comp_dTot`, `ZTot`, `BTot`, `HTot`, `totEquivFin`: the total cochain complex
  and its cohomology `HTot n`.
* `E1`, `d1`, `d1_comp_d1`, `E2`, `E1ZeroEquiv`, `E2ZeroEquiv`: the `E₁` and `E₂` pages of the
  first (vertical-then-horizontal) spectral sequence.
* `VerticalVanishBelow`, `tot_vanish_below_of_vertical_vanish`: if `E1 p q = 0` for all `p` and
  `q < q₀`, then `HTot n = 0` for all `n < q₀`.
* `edgeFromE2`, `edgeToE2Zero`, `edgeIsoBottom`: the general bottom-edge map
  `E2 p q₀ →ₗ[R] HTot (q₀ + p)`, the top-edge projection `HTot n →ₗ[R] E2 0 n`, and the bottom
  edge isomorphism `E2 0 q₀ ≃ₗ[R] HTot q₀`.
* `edgeMap1`, `edgeMap2`, `d2Differential`, `edgeMap3`, and `shifted_fiveTerm_exact`: the
  explicit shifted 5-term exact sequence
  `0 → E2 1 q₀ → HTot (q₀ + 1) → E2 0 (q₀ + 1) → E2 2 q₀ → HTot (q₀ + 2)`.
* `fiveTerm_classical`: specialization at `q₀ = 0` with zero vanishing hypotheses.
* `lemma_8_2_injection`, `edgeIsoOneOfE2ZeroSuccSubsingleton`,
  `d2_injective_of_HTot_succ_subsingleton`, `edgeMap3_injective_of_E2_zero_succ_subsingleton`,
  `edgeMap2_surjective_of_E2_two_subsingleton`: Paper X Lemma 8.2 and exactness corollaries.
* `VerticalConcentratedAt`, `edgeIsoOfVerticalConcentratedAt`,
  `htotEquivE2OfVerticalConcentratedAt`: single-row collapse `HTot n ≃ₗ[R] E2 (n - q₀) q₀` when
  `E1 p q = 0` for all `q ≠ q₀`.
* `Hom`, `Hom.mapTot`, `Hom.mapHTot`, `Hom.mapE1`, `Hom.mapE2`: functoriality and full naturality
  of `edgeIsoBottom`, `edgeMap1`, `edgeMap2`, `d2Differential`, and `edgeMap3`.
* `staircaseComplex`, `commSquareComplex`: concrete instantiations verifying a nontrivial
  transgression `d2Differential` at arbitrary shift `q₀` and the `toAnticomm` sign twist.
-/

@[expose] public noncomputable section

namespace ExoticS4.DoubleComplexEdge

universe u v w

/-! ### 1. First-Quadrant Double Complexes and Total Complex -/

section DoubleComplex

variable (R : Type v) [CommRing R]

/-- A first-quadrant cohomological double complex of `R`-modules with anticommuting horizontal
differential `dH : obj p q →ₗ[R] obj (p + 1) q` and vertical differential
`dV : obj p q →ₗ[R] obj p (q + 1)`. -/
structure FirstQuadDoubleComplex where
  /-- The underlying `R`-module in bidegree `(p, q)`. -/
  obj : ℕ → ℕ → Type u
  /-- Additive commutative group structure in each bidegree. -/
  [addCommGroup : ∀ p q, AddCommGroup (obj p q)]
  /-- `R`-module structure in each bidegree. -/
  [module : ∀ p q, Module R (obj p q)]
  /-- Horizontal differential `(p, q) → (p + 1, q)`. -/
  dH : ∀ p q, obj p q →ₗ[R] obj (p + 1) q
  /-- Vertical differential `(p, q) → (p, q + 1)`. -/
  dV : ∀ p q, obj p q →ₗ[R] obj p (q + 1)
  /-- Horizontal differential squares to zero. -/
  dH_comp_dH : ∀ p q (x : obj p q), dH (p + 1) q (dH p q x) = 0
  /-- Vertical differential squares to zero. -/
  dV_comp_dV : ∀ p q (x : obj p q), dV p (q + 1) (dV p q x) = 0
  /-- Anticommutativity `dH ∘ dV + dV ∘ dH = 0`. -/
  dH_dV_anticomm : ∀ p q (x : obj p q),
    dH p (q + 1) (dV p q x) + dV (p + 1) q (dH p q x) = 0

attribute [instance] FirstQuadDoubleComplex.addCommGroup FirstQuadDoubleComplex.module

/-- A first-quadrant cohomological double complex of `R`-modules whose horizontal and vertical
differentials commute (`dH ∘ dV = dV ∘ dH`). -/
structure CommFirstQuadDoubleComplex where
  /-- The underlying `R`-module in bidegree `(p, q)`. -/
  obj : ℕ → ℕ → Type u
  /-- Additive commutative group structure in each bidegree. -/
  [addCommGroup : ∀ p q, AddCommGroup (obj p q)]
  /-- `R`-module structure in each bidegree. -/
  [module : ∀ p q, Module R (obj p q)]
  /-- Horizontal differential `(p, q) → (p + 1, q)`. -/
  dH : ∀ p q, obj p q →ₗ[R] obj (p + 1) q
  /-- Vertical differential `(p, q) → (p, q + 1)`. -/
  dV : ∀ p q, obj p q →ₗ[R] obj p (q + 1)
  /-- Horizontal differential squares to zero. -/
  dH_comp_dH : ∀ p q (x : obj p q), dH (p + 1) q (dH p q x) = 0
  /-- Vertical differential squares to zero. -/
  dV_comp_dV : ∀ p q (x : obj p q), dV p (q + 1) (dV p q x) = 0
  /-- Commutativity `dH ∘ dV = dV ∘ dH`. -/
  dH_dV_comm : ∀ p q (x : obj p q),
    dH p (q + 1) (dV p q x) = dV (p + 1) q (dH p q x)

attribute [instance] CommFirstQuadDoubleComplex.addCommGroup CommFirstQuadDoubleComplex.module

/-- Convert a commuting first-quadrant double complex into an anticommuting one by twisting the
vertical differential in column `p` by `(-1 : R) ^ p`. -/
def CommFirstQuadDoubleComplex.toAnticomm
    (K : CommFirstQuadDoubleComplex.{u} R) : FirstQuadDoubleComplex.{u} R where
  obj := K.obj
  dH := K.dH
  dV p q := ((-1 : R) ^ p) • K.dV p q
  dH_comp_dH := K.dH_comp_dH
  dV_comp_dV p q x := by
    simp only [LinearMap.smul_apply, map_smul, K.dV_comp_dV, smul_zero]
  dH_dV_anticomm p q x := by
    change K.dH p (q + 1) (((-1 : R) ^ p) • K.dV p q x) +
      ((-1 : R) ^ (p + 1)) • K.dV (p + 1) q (K.dH p q x) = 0
    rw [map_smul, K.dH_dV_comm p q x, pow_succ, mul_smul, neg_one_smul, smul_neg, add_neg_cancel]

variable {R}

namespace FirstQuadDoubleComplex

variable (K : FirstQuadDoubleComplex.{u} R)

/-- Anticommutativity in the form `dV (dH x) = - dH (dV x)`. -/
theorem dV_dH_eq_neg (p q : ℕ) (x : K.obj p q) :
    K.dV (p + 1) q (K.dH p q x) = -K.dH p (q + 1) (K.dV p q x) :=
  eq_neg_of_add_eq_zero_right (K.dH_dV_anticomm p q x)

/-- Anticommutativity in the form `dH (dV x) = - dV (dH x)`. -/
theorem dH_dV_eq_neg (p q : ℕ) (x : K.obj p q) :
    K.dH p (q + 1) (K.dV p q x) = -K.dV (p + 1) q (K.dH p q x) :=
  eq_neg_of_add_eq_zero_left (K.dH_dV_anticomm p q x)

/-- Degree-`n` module of the total complex `Tot n = ∏_{p + q = n} K.obj p q`. -/
def Tot (n : ℕ) : Type u :=
  ∀ (p q : ℕ), p + q = n → K.obj p q

instance instAddCommGroupTot (n : ℕ) : AddCommGroup (K.Tot n) where
  add f g p q h := f p q h + g p q h
  zero _ _ _ := 0
  neg f p q h := -f p q h
  sub f g p q h := f p q h - g p q h
  nsmul k f p q h := k • f p q h
  zsmul k f p q h := k • f p q h
  add_assoc _ _ _ := by funext p q h; exact add_assoc _ _ _
  zero_add _ := by funext p q h; exact zero_add _
  add_zero _ := by funext p q h; exact add_zero _
  nsmul_zero _ := by funext p q h; exact zero_nsmul _
  nsmul_succ _ _ := by funext p q h; exact succ_nsmul _ _
  zsmul_zero' _ := by funext p q h; exact zero_zsmul _
  zsmul_succ' n f := by funext p q h; exact SubNegMonoid.zsmul_succ' n (f p q h)
  zsmul_neg' n f := by funext p q h; exact SubNegMonoid.zsmul_neg' n (f p q h)
  neg_add_cancel _ := by funext p q h; exact neg_add_cancel _
  add_comm _ _ := by funext p q h; exact add_comm _ _
  sub_eq_add_neg _ _ := by funext p q h; exact sub_eq_add_neg _ _

instance instModuleTot (n : ℕ) : Module R (K.Tot n) where
  smul r f p q h := r • f p q h
  one_smul _ := by funext p q h; exact one_smul R _
  mul_smul _ _ _ := by funext p q h; exact mul_smul _ _ _
  smul_zero _ := by funext p q h; exact smul_zero _
  smul_add _ _ _ := by funext p q h; exact smul_add _ _ _
  add_smul _ _ _ := by funext p q h; exact add_smul _ _ _
  zero_smul _ := by funext p q h; exact zero_smul R _

/-- Extensionality for elements of the total complex. -/
theorem tot_ext {n : ℕ} {x y : K.Tot n} (h : ∀ p q hpq, x p q hpq = y p q hpq) : x = y := by
  funext p q hpq
  exact h p q hpq

@[simp]
theorem tot_zero_apply {n p q : ℕ} (h : p + q = n) : (0 : K.Tot n) p q h = 0 :=
  rfl

@[simp]
theorem tot_add_apply {n p q : ℕ} (h : p + q = n) (x y : K.Tot n) :
    (x + y) p q h = x p q h + y p q h :=
  rfl

@[simp]
theorem tot_sub_apply {n p q : ℕ} (h : p + q = n) (x y : K.Tot n) :
    (x - y) p q h = x p q h - y p q h :=
  rfl

@[simp]
theorem tot_neg_apply {n p q : ℕ} (h : p + q = n) (x : K.Tot n) :
    (-x) p q h = -(x p q h) :=
  rfl

@[simp]
theorem tot_smul_apply {n p q : ℕ} (h : p + q = n) (r : R) (x : K.Tot n) :
    (r • x) p q h = r • x p q h :=
  rfl

/-- Canonical linear equivalence between `K.Tot n` and `∀ i : Fin (n + 1), K.obj i (n - i)`. -/
def totEquivFin (n : ℕ) :
    K.Tot n ≃ₗ[R] (∀ i : Fin (n + 1), K.obj i.val (n - i.val)) where
  toFun x i := x i.val (n - i.val) (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y p q hpq := by
    have hq : q = n - p := by omega
    subst hq
    exact y ⟨p, by omega⟩
  left_inv x := by
    apply K.tot_ext
    intro p q hpq
    have hq : q = n - p := by omega
    subst hq
    rfl
  right_inv y := by
    funext i
    rfl

/-- Single-bidegree injection into `K.Tot n` placing `x` at `(p, q)` and `0` elsewhere. -/
def single (n p q : ℕ) (_hpq : p + q = n) (x : K.obj p q) : K.Tot n :=
  fun p' q' _ =>
    if h1 : p' = p then
      if h2 : q' = q then h1 ▸ h2 ▸ x else 0
    else 0

@[simp]
theorem single_self {n p q : ℕ} (hpq : p + q = n) (x : K.obj p q) :
    K.single n p q hpq x p q hpq = x := by
  simp [single]

theorem single_ne_left {n p q p' q' : ℕ} (hpq : p + q = n) (hpq' : p' + q' = n)
    (x : K.obj p q) (hne : p' ≠ p) :
    K.single n p q hpq x p' q' hpq' = 0 := by
  simp [single, hne]

theorem single_ne_right {n p q p' q' : ℕ} (hpq : p + q = n) (hpq' : p' + q' = n)
    (x : K.obj p q) (hne : q' ≠ q) :
    K.single n p q hpq x p' q' hpq' = 0 := by
  simp [single, hne]

/-- Underlying function of the total differential `dTot n : K.Tot n → K.Tot (n + 1)`. -/
def dTotFun (n : ℕ) (x : K.Tot n) : K.Tot (n + 1)
  | 0, 0, h => absurd h (Nat.succ_ne_zero n).symm
  | 0, q + 1, h => K.dV 0 q (x 0 q (by omega))
  | p + 1, 0, h => K.dH p 0 (x p 0 (by omega))
  | p + 1, q + 1, h =>
      K.dH p (q + 1) (x p (q + 1) (by omega)) + K.dV (p + 1) q (x (p + 1) q (by omega))

/-- The total differential `dTot n : K.Tot n →ₗ[R] K.Tot (n + 1)`. -/
def dTot (n : ℕ) : K.Tot n →ₗ[R] K.Tot (n + 1) where
  toFun := K.dTotFun n
  map_add' x y := by
    apply K.tot_ext
    intro p q h
    match p, q with
    | 0, 0 => exact absurd h (Nat.succ_ne_zero n).symm
    | 0, q + 1 => exact map_add (K.dV 0 q) _ _
    | p + 1, 0 => exact map_add (K.dH p 0) _ _
    | p + 1, q + 1 =>
      change K.dH p (q + 1) (x p (q + 1) _ + y p (q + 1) _) +
          K.dV (p + 1) q (x (p + 1) q _ + y (p + 1) q _) =
        (K.dH p (q + 1) (x p (q + 1) _) + K.dV (p + 1) q (x (p + 1) q _)) +
          (K.dH p (q + 1) (y p (q + 1) _) + K.dV (p + 1) q (y (p + 1) q _))
      rw [map_add, map_add]
      abel
  map_smul' r x := by
    apply K.tot_ext
    intro p q h
    match p, q with
    | 0, 0 => exact absurd h (Nat.succ_ne_zero n).symm
    | 0, q + 1 => exact map_smul (K.dV 0 q) r _
    | p + 1, 0 => exact map_smul (K.dH p 0) r _
    | p + 1, q + 1 =>
      change K.dH p (q + 1) (r • x p (q + 1) _) + K.dV (p + 1) q (r • x (p + 1) q _) =
        r • (K.dH p (q + 1) (x p (q + 1) _) + K.dV (p + 1) q (x (p + 1) q _))
      rw [map_smul, map_smul, smul_add]

@[simp]
theorem dTot_zero_succ (n q : ℕ) (x : K.Tot n) (h : 0 + (q + 1) = n + 1) :
    K.dTot n x 0 (q + 1) h = K.dV 0 q (x 0 q (by omega)) :=
  rfl

@[simp]
theorem dTot_succ_zero (n p : ℕ) (x : K.Tot n) (h : (p + 1) + 0 = n + 1) :
    K.dTot n x (p + 1) 0 h = K.dH p 0 (x p 0 (by omega)) :=
  rfl

@[simp]
theorem dTot_succ_succ (n p q : ℕ) (x : K.Tot n) (h : (p + 1) + (q + 1) = n + 1) :
    K.dTot n x (p + 1) (q + 1) h =
      K.dH p (q + 1) (x p (q + 1) (by omega)) + K.dV (p + 1) q (x (p + 1) q (by omega)) :=
  rfl

/-- The total differential squares to zero: `dTot (n + 1) ∘ dTot n = 0`. -/
theorem dTot_comp_dTot (n : ℕ) (x : K.Tot n) : K.dTot (n + 1) (K.dTot n x) = 0 := by
  apply K.tot_ext
  intro p q h
  change K.dTot (n + 1) (K.dTot n x) p q h = 0
  match p, q with
  | 0, 0 => omega
  | 0, 1 => omega
  | 0, q + 2 =>
    simp only [dTot_zero_succ, K.dV_comp_dV]
  | 1, 0 => omega
  | 1, 1 =>
    simp only [dTot_succ_succ, dTot_zero_succ, dTot_succ_zero, K.dH_dV_anticomm]
  | 1, q + 2 =>
    simp only [dTot_succ_succ, dTot_zero_succ, map_add, K.dV_comp_dV, add_zero,
      K.dH_dV_anticomm]
  | p + 2, 0 =>
    simp only [dTot_succ_zero, K.dH_comp_dH]
  | p + 2, 1 =>
    simp only [dTot_succ_succ, dTot_succ_zero, map_add, K.dH_comp_dH, zero_add,
      K.dH_dV_anticomm]
  | p + 2, q + 2 =>
    simp only [dTot_succ_succ, map_add, K.dH_comp_dH, zero_add, K.dV_comp_dV, add_zero,
      K.dH_dV_anticomm]

theorem dTot_single_horiz {n p q : ℕ} (hpq : p + q = n) (x : K.obj p q)
    (h : (p + 1) + q = n + 1) :
    K.dTot n (K.single n p q hpq x) (p + 1) q h = K.dH p q x := by
  cases q with
  | zero =>
    simp only [dTot_succ_zero, single_self]
  | succ q' =>
    simp only [dTot_succ_succ, single_self]
    rw [K.single_ne_left hpq (by omega) x (Nat.succ_ne_self p), map_zero, add_zero]

theorem dTot_single_vert {n p q : ℕ} (hpq : p + q = n) (x : K.obj p q)
    (h : p + (q + 1) = n + 1) :
    K.dTot n (K.single n p q hpq x) p (q + 1) h = K.dV p q x := by
  cases p with
  | zero =>
    simp only [dTot_zero_succ, single_self]
  | succ p' =>
    simp only [dTot_succ_succ, single_self]
    rw [K.single_ne_left hpq (by omega) x (Nat.ne_of_lt (Nat.lt_succ_self p')), map_zero, zero_add]

theorem dTot_single_of_ne {n p q p' q' : ℕ} (hpq : p + q = n) (hpq' : p' + q' = n + 1)
    (x : K.obj p q) (h1 : p' ≠ p) (h2 : p' ≠ p + 1) :
    K.dTot n (K.single n p q hpq x) p' q' hpq' = 0 := by
  match p', q' with
  | 0, 0 => omega
  | 0, q₁ + 1 =>
    simp only [dTot_zero_succ]
    rw [K.single_ne_left hpq (by omega) x h1, map_zero]
  | p₁ + 1, 0 =>
    simp only [dTot_succ_zero]
    rw [K.single_ne_left hpq (by omega) x (by omega), map_zero]
  | p₁ + 1, q₁ + 1 =>
    simp only [dTot_succ_succ]
    rw [K.single_ne_left hpq (by omega) x (by omega),
      K.single_ne_left hpq (by omega) x h1, map_zero, map_zero, add_zero]

theorem dTot_single_lt {n p q p' q' : ℕ} (hpq : p + q = n) (hpq' : p' + q' = n + 1)
    (x : K.obj p q) (hlt : p' < p) :
    K.dTot n (K.single n p q hpq x) p' q' hpq' = 0 :=
  K.dTot_single_of_ne hpq hpq' x (by omega) (by omega)

theorem dTot_single_gt {n p q p' q' : ℕ} (hpq : p + q = n) (hpq' : p' + q' = n + 1)
    (x : K.obj p q) (hgt : p + 1 < p') :
    K.dTot n (K.single n p q hpq x) p' q' hpq' = 0 :=
  K.dTot_single_of_ne hpq hpq' x (by omega) (by omega)

/-- Total cocycles in degree `n`: `ZTot n = ker (dTot n)`. -/
def ZTot (n : ℕ) : Submodule R (K.Tot n) :=
  LinearMap.ker (K.dTot n)

/-- Total coboundaries in degree `n`: `BTot 0 = ⊥` and `BTot (n + 1) = range (dTot n)`. -/
def BTot : (n : ℕ) → Submodule R (K.Tot n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (K.dTot n)

/-- Every total coboundary is a total cocycle. -/
theorem BTot_le_ZTot (n : ℕ) : K.BTot n ≤ K.ZTot n := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    rintro _ ⟨x, rfl⟩
    exact K.dTot_comp_dTot m x

/-- Coboundaries regarded as a submodule of cocycles. -/
def BTotSub (n : ℕ) : Submodule R (K.ZTot n) :=
  (K.BTot n).comap (K.ZTot n).subtype

/-- Degree-`n` cohomology of the total complex: `HTot n = ZTot n ⧸ BTot n`. -/
def HTot (n : ℕ) : Type u :=
  K.ZTot n ⧸ K.BTotSub n

instance instAddCommGroupHTot (n : ℕ) : AddCommGroup (K.HTot n) :=
  Submodule.Quotient.addCommGroup _

instance instModuleHTot (n : ℕ) : Module R (K.HTot n) :=
  Submodule.Quotient.module _

/-- Form the cohomology class in `HTot n` of a total cocycle `z`. -/
def HTotMk (n : ℕ) (z : K.Tot n) (hz : K.dTot n z = 0) : K.HTot n :=
  Submodule.Quotient.mk ⟨z, hz⟩

theorem HTot_exists_rep {n : ℕ} (ξ : K.HTot n) :
    ∃ (z : K.Tot n) (hz : K.dTot n z = 0), K.HTotMk n z hz = ξ := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  exact ⟨z, hz, rfl⟩

theorem HTotMk_add {n : ℕ} (z₁ z₂ : K.Tot n) (h₁ : K.dTot n z₁ = 0) (h₂ : K.dTot n z₂ = 0) :
    K.HTotMk n (z₁ + z₂) (by rw [map_add, h₁, h₂, add_zero]) =
      K.HTotMk n z₁ h₁ + K.HTotMk n z₂ h₂ :=
  rfl

theorem HTotMk_smul {n : ℕ} (r : R) (z : K.Tot n) (hz : K.dTot n z = 0) :
    K.HTotMk n (r • z) (by rw [map_smul, hz, smul_zero]) = r • K.HTotMk n z hz :=
  rfl

theorem HTotMk_zero (n : ℕ) : K.HTotMk n 0 (map_zero _) = 0 :=
  rfl

theorem HTotMk_eq_zero_iff {n : ℕ} (z : K.Tot n) (hz : K.dTot n z = 0) :
    K.HTotMk n z hz = 0 ↔ z ∈ K.BTot n :=
  Submodule.Quotient.mk_eq_zero _

theorem HTotMk_eq_zero_zero_iff (z : K.Tot 0) (hz : K.dTot 0 z = 0) :
    K.HTotMk 0 z hz = 0 ↔ z = 0 := by
  rw [HTotMk_eq_zero_iff]
  exact Submodule.mem_bot R

theorem HTotMk_eq_zero_succ_iff {m : ℕ} (z : K.Tot (m + 1)) (hz : K.dTot (m + 1) z = 0) :
    K.HTotMk (m + 1) z hz = 0 ↔ ∃ w : K.Tot m, K.dTot m w = z := by
  rw [HTotMk_eq_zero_iff]
  rfl

theorem HTotMk_eq_iff {n : ℕ} (z₁ z₂ : K.Tot n) (h₁ : K.dTot n z₁ = 0) (h₂ : K.dTot n z₂ = 0) :
    K.HTotMk n z₁ h₁ = K.HTotMk n z₂ h₂ ↔ z₁ - z₂ ∈ K.BTot n := by
  rw [← sub_eq_zero]
  exact Submodule.Quotient.mk_eq_zero _

/-! ### 2. Vertical (`E₁`) and Horizontal (`E₂`) Pages -/

/-- Vertical cocycles in bidegree `(p, q)`: `Z1 p q = ker (dV p q)`. -/
def Z1 (p q : ℕ) : Submodule R (K.obj p q) :=
  LinearMap.ker (K.dV p q)

/-- Vertical coboundaries in bidegree `(p, q)`: `B1 p 0 = ⊥` and
`B1 p (q + 1) = range (dV p q)`. -/
def B1 (p : ℕ) : (q : ℕ) → Submodule R (K.obj p q)
  | 0 => ⊥
  | q + 1 => LinearMap.range (K.dV p q)

/-- Every vertical coboundary is a vertical cocycle. -/
theorem B1_le_Z1 (p q : ℕ) : K.B1 p q ≤ K.Z1 p q := by
  cases q with
  | zero => exact bot_le
  | succ q' =>
    rintro _ ⟨x, rfl⟩
    exact K.dV_comp_dV p q' x

/-- Vertical coboundaries regarded as a submodule of vertical cocycles. -/
def B1Sub (p q : ℕ) : Submodule R (K.Z1 p q) :=
  (K.B1 p q).comap (K.Z1 p q).subtype

/-- The `E₁`-page module in bidegree `(p, q)`: vertical cohomology `ker (dV p q) ⧸ B1 p q`. -/
def E1 (p q : ℕ) : Type u :=
  K.Z1 p q ⧸ K.B1Sub p q

instance instAddCommGroupE1 (p q : ℕ) : AddCommGroup (K.E1 p q) :=
  Submodule.Quotient.addCommGroup _

instance instModuleE1 (p q : ℕ) : Module R (K.E1 p q) :=
  Submodule.Quotient.module _

/-- Form the `E₁`-page cohomology class of a vertical cocycle. -/
def E1Mk (p q : ℕ) (x : K.obj p q) (hx : K.dV p q x = 0) : K.E1 p q :=
  Submodule.Quotient.mk ⟨x, hx⟩

theorem E1_exists_rep {p q : ℕ} (ξ : K.E1 p q) :
    ∃ (x : K.obj p q) (hx : K.dV p q x = 0), K.E1Mk p q x hx = ξ := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  exact ⟨x, hx, rfl⟩

theorem E1Mk_add {p q : ℕ} (x y : K.obj p q) (hx : K.dV p q x = 0) (hy : K.dV p q y = 0) :
    K.E1Mk p q (x + y) (by rw [map_add, hx, hy, add_zero]) = K.E1Mk p q x hx + K.E1Mk p q y hy :=
  rfl

theorem E1Mk_sub {p q : ℕ} (x y : K.obj p q) (hx : K.dV p q x = 0) (hy : K.dV p q y = 0) :
    K.E1Mk p q (x - y) (by rw [map_sub, hx, hy, sub_zero]) = K.E1Mk p q x hx - K.E1Mk p q y hy :=
  rfl

theorem E1Mk_smul {p q : ℕ} (r : R) (x : K.obj p q) (hx : K.dV p q x = 0) :
    K.E1Mk p q (r • x) (by rw [map_smul, hx, smul_zero]) = r • K.E1Mk p q x hx :=
  rfl

theorem E1Mk_zero (p q : ℕ) : K.E1Mk p q 0 (map_zero _) = 0 :=
  rfl

theorem E1Mk_eq_zero_iff {p q : ℕ} (x : K.obj p q) (hx : K.dV p q x = 0) :
    K.E1Mk p q x hx = 0 ↔ x ∈ K.B1 p q :=
  Submodule.Quotient.mk_eq_zero _

theorem E1Mk_eq_iff {p q : ℕ} (x y : K.obj p q) (hx : K.dV p q x = 0) (hy : K.dV p q y = 0) :
    K.E1Mk p q x hx = K.E1Mk p q y hy ↔ x - y ∈ K.B1 p q := by
  rw [← sub_eq_zero]
  exact Submodule.Quotient.mk_eq_zero _

theorem E1Mk_congr {p q : ℕ} {x y : K.obj p q} (hx : K.dV p q x = 0) (hy : K.dV p q y = 0)
    (h : x = y) : K.E1Mk p q x hx = K.E1Mk p q y hy := by
  subst h
  rfl

/-- Identification `E1 p 0 ≃ₗ[R] ker (dV p 0)` at vertical degree `q = 0`. -/
def E1ZeroEquiv (p : ℕ) : K.E1 p 0 ≃ₗ[R] K.Z1 p 0 :=
  Submodule.quotEquivOfEqBot (K.B1Sub p 0) (by
    ext ⟨x, hx⟩
    simp [B1Sub, B1])

/-- `dH` sends vertical cocycles to vertical cocycles. -/
theorem dV_dH_eq_zero {p q : ℕ} {x : K.obj p q} (hx : K.dV p q x = 0) :
    K.dV (p + 1) q (K.dH p q x) = 0 := by
  rw [K.dV_dH_eq_neg, hx, map_zero, neg_zero]

/-- `dH` sends vertical coboundaries to vertical coboundaries. -/
theorem dH_mem_B1 {p q : ℕ} {x : K.obj p q} (hx : x ∈ K.B1 p q) :
    K.dH p q x ∈ K.B1 (p + 1) q := by
  cases q with
  | zero =>
    rw [B1, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  | succ q' =>
    rcases hx with ⟨y, rfl⟩
    refine ⟨-K.dH p q' y, ?_⟩
    rw [map_neg, K.dV_dH_eq_neg, neg_neg]

/-- The induced horizontal differential `d1 p q : K.E1 p q →ₗ[R] K.E1 (p + 1) q`. -/
def d1 (p q : ℕ) : K.E1 p q →ₗ[R] K.E1 (p + 1) q :=
  Submodule.mapQ (K.B1Sub p q) (K.B1Sub (p + 1) q)
    { toFun := fun x => ⟨K.dH p q x.val, K.dV_dH_eq_zero x.property⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    (fun _ hx => K.dH_mem_B1 hx)

@[simp]
theorem d1_E1Mk (p q : ℕ) (x : K.obj p q) (hx : K.dV p q x = 0) :
    K.d1 p q (K.E1Mk p q x hx) = K.E1Mk (p + 1) q (K.dH p q x) (K.dV_dH_eq_zero hx) :=
  rfl

theorem d1_E1Mk_eq_zero_iff {p q : ℕ} (x : K.obj p q) (hx : K.dV p q x = 0) :
    K.d1 p q (K.E1Mk p q x hx) = 0 ↔ K.dH p q x ∈ K.B1 (p + 1) q :=
  K.E1Mk_eq_zero_iff (K.dH p q x) (K.dV_dH_eq_zero hx)

/-- The `E₁`-page differential squares to zero: `d1 (p + 1) q ∘ d1 p q = 0`. -/
theorem d1_comp_d1 (p q : ℕ) (ξ : K.E1 p q) : K.d1 (p + 1) q (K.d1 p q ξ) = 0 := by
  obtain ⟨x, hx, rfl⟩ := K.E1_exists_rep ξ
  simp only [d1_E1Mk]
  rw [E1Mk_eq_zero_iff, K.dH_comp_dH]
  exact Submodule.zero_mem _

/-- Horizontal cocycles on the `E₁` page: `Z2 p q = ker (d1 p q)`. -/
def Z2 (p q : ℕ) : Submodule R (K.E1 p q) :=
  LinearMap.ker (K.d1 p q)

/-- Horizontal coboundaries on the `E₁` page: `B2 0 q = ⊥` and
`B2 (p + 1) q = range (d1 p q)`. -/
def B2 : (p : ℕ) → (q : ℕ) → Submodule R (K.E1 p q)
  | 0, _ => ⊥
  | p + 1, q => LinearMap.range (K.d1 p q)

/-- Every horizontal coboundary on `E₁` is a horizontal cocycle. -/
theorem B2_le_Z2 (p q : ℕ) : K.B2 p q ≤ K.Z2 p q := by
  cases p with
  | zero => exact bot_le
  | succ p' =>
    rintro _ ⟨ξ, rfl⟩
    exact K.d1_comp_d1 p' q ξ

/-- Horizontal coboundaries regarded as a submodule of horizontal cocycles on `E₁`. -/
def B2Sub (p q : ℕ) : Submodule R (K.Z2 p q) :=
  (K.B2 p q).comap (K.Z2 p q).subtype

/-- The `E₂`-page module in bidegree `(p, q)`: horizontal cohomology of `(E₁, d₁)`. -/
def E2 (p q : ℕ) : Type u :=
  K.Z2 p q ⧸ K.B2Sub p q

instance instAddCommGroupE2 (p q : ℕ) : AddCommGroup (K.E2 p q) :=
  Submodule.Quotient.addCommGroup _

instance instModuleE2 (p q : ℕ) : Module R (K.E2 p q) :=
  Submodule.Quotient.module _

/-- Form the `E₂`-page class of a `d₁`-cocycle. -/
def E2Mk (p q : ℕ) (η : K.E1 p q) (hη : K.d1 p q η = 0) : K.E2 p q :=
  Submodule.Quotient.mk ⟨η, hη⟩

theorem E2_exists_rep {p q : ℕ} (ξ : K.E2 p q) :
    ∃ (x : K.obj p q) (hx : K.dV p q x = 0) (hdH : K.dH p q x ∈ K.B1 (p + 1) q),
      K.E2Mk p q (K.E1Mk p q x hx) ((K.d1_E1Mk_eq_zero_iff x hx).mpr hdH) = ξ := by
  obtain ⟨⟨η, hη⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨x, hx, rfl⟩ := K.E1_exists_rep η
  have hdH : K.dH p q x ∈ K.B1 (p + 1) q := (K.d1_E1Mk_eq_zero_iff x hx).mp hη
  exact ⟨x, hx, hdH, rfl⟩

theorem E2Mk_add {p q : ℕ} (η₁ η₂ : K.E1 p q) (h₁ : K.d1 p q η₁ = 0) (h₂ : K.d1 p q η₂ = 0) :
    K.E2Mk p q (η₁ + η₂) (by rw [map_add, h₁, h₂, add_zero]) =
      K.E2Mk p q η₁ h₁ + K.E2Mk p q η₂ h₂ :=
  rfl

theorem E2Mk_smul {p q : ℕ} (r : R) (η : K.E1 p q) (hη : K.d1 p q η = 0) :
    K.E2Mk p q (r • η) (by rw [map_smul, hη, smul_zero]) = r • K.E2Mk p q η hη :=
  rfl

theorem E2Mk_zero (p q : ℕ) : K.E2Mk p q 0 (map_zero _) = 0 :=
  rfl

theorem E2Mk_eq_zero_iff {p q : ℕ} (η : K.E1 p q) (hη : K.d1 p q η = 0) :
    K.E2Mk p q η hη = 0 ↔ η ∈ K.B2 p q :=
  Submodule.Quotient.mk_eq_zero _

theorem E2Mk_eq_zero_zero_iff {q : ℕ} (η : K.E1 0 q) (hη : K.d1 0 q η = 0) :
    K.E2Mk 0 q η hη = 0 ↔ η = 0 := by
  rw [E2Mk_eq_zero_iff]
  exact Submodule.mem_bot R

theorem E2Mk_eq_iff {p q : ℕ} (η₁ η₂ : K.E1 p q)
    (h₁ : K.d1 p q η₁ = 0) (h₂ : K.d1 p q η₂ = 0) :
    K.E2Mk p q η₁ h₁ = K.E2Mk p q η₂ h₂ ↔ η₁ - η₂ ∈ K.B2 p q := by
  rw [← sub_eq_zero]
  exact Submodule.Quotient.mk_eq_zero _

theorem E2Mk_congr {p q : ℕ} {η₁ η₂ : K.E1 p q} (h₁ : K.d1 p q η₁ = 0) (h₂ : K.d1 p q η₂ = 0)
    (h : η₁ = η₂) : K.E2Mk p q η₁ h₁ = K.E2Mk p q η₂ h₂ := by
  subst h
  rfl

theorem E2Mk_E1Mk_add {p q : ℕ} (x y : K.obj p q) (hx : K.dV p q x = 0) (hy : K.dV p q y = 0)
    (h₁ : K.d1 p q (K.E1Mk p q x hx) = 0) (h₂ : K.d1 p q (K.E1Mk p q y hy) = 0) :
    K.E2Mk p q (K.E1Mk p q x hx) h₁ + K.E2Mk p q (K.E1Mk p q y hy) h₂ =
      K.E2Mk p q (K.E1Mk p q (x + y) (by rw [map_add, hx, hy, add_zero]))
        (by rw [K.E1Mk_add x y hx hy, map_add, h₁, h₂, add_zero]) :=
  rfl

theorem E2Mk_E1Mk_smul {p q : ℕ} (r : R) (x : K.obj p q) (hx : K.dV p q x = 0)
    (h : K.d1 p q (K.E1Mk p q x hx) = 0) :
    r • K.E2Mk p q (K.E1Mk p q x hx) h =
      K.E2Mk p q (K.E1Mk p q (r • x) (by rw [map_smul, hx, smul_zero]))
        (by rw [K.E1Mk_smul r x hx, map_smul, h, smul_zero]) :=
  rfl

/-- Identification `E2 0 q ≃ₗ[R] ker (d1 0 q)` at horizontal degree `p = 0`. -/
def E2ZeroEquiv (q : ℕ) : K.E2 0 q ≃ₗ[R] K.Z2 0 q :=
  Submodule.quotEquivOfEqBot (K.B2Sub 0 q) (by
    ext ⟨η, hη⟩
    simp [B2Sub, B2])

/-! ### 3. Vertical Vanishing Below `q₀`, Zigzag Lemmas, and Bottom Edge Isomorphism -/

/-- Vertical cohomology vanishes strictly below row `q₀`: `E1 p q = 0` for all `p` and `q < q₀`. -/
def VerticalVanishBelow (q₀ : ℕ) : Prop :=
  ∀ p q, q < q₀ → Subsingleton (K.E1 p q)

/-- Vertical cohomology vanishes below `0` vacuously for every double complex. -/
theorem verticalVanishBelow_zero : K.VerticalVanishBelow 0 :=
  fun _ _ h => absurd h (Nat.not_lt_zero _)

/-- If `E1 p q` is subsingleton, every vertical cocycle in bidegree `(p, q)` is a vertical
coboundary. -/
theorem mem_B1_of_subsingleton {p q : ℕ} (h : Subsingleton (K.E1 p q))
    {x : K.obj p q} (hx : K.dV p q x = 0) : x ∈ K.B1 p q :=
  (K.E1Mk_eq_zero_iff x hx).mp (Subsingleton.elim _ _)

/-- A total cocycle supported only in bidegrees with `q < q₀` (i.e. `p ≥ p₀` where
`m + 1 < p₀ + q₀`) is a coboundary of a cochain also supported in `p ≥ p₀`. -/
private theorem exists_coboundary_of_vanish_lt_aux {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) :
    ∀ (d : ℕ) {m p₀ : ℕ} (z : K.Tot (m + 1)),
      K.dTot (m + 1) z = 0 →
      m + 1 < p₀ + q₀ →
      m + 1 < p₀ + d →
      (∀ p q h, p < p₀ → z p q h = 0) →
      ∃ w : K.Tot m, K.dTot m w = z ∧ (∀ p q h, p < p₀ → w p q h = 0)
  | 0, m, p₀, z, _, _, hlt, hvan => by
    refine ⟨0, ?_, fun _ _ _ _ => rfl⟩
    rw [map_zero]
    symm
    apply K.tot_ext
    intro p q h
    exact hvan p q h (by omega)
  | d + 1, m, p₀, z, hz, hq, hlt, hvan => by
    by_cases hlt' : m + 1 < p₀ + d
    · exact exists_coboundary_of_vanish_lt_aux hv d z hz hq hlt' hvan
    · have heq : m + 1 = p₀ + d := by omega
      have hdq : d < q₀ := by omega
      have hdV : K.dV p₀ d (z p₀ d (by omega)) = 0 := by
        have h0 := congrFun (congrFun (congrFun hz p₀) (d + 1)) (by omega)
        cases p₀ with
        | zero =>
          simpa only [dTot_zero_succ, tot_zero_apply] using h0
        | succ p₁ =>
          simp only [dTot_succ_succ, tot_zero_apply] at h0
          rw [hvan p₁ (d + 1) (by omega) (Nat.lt_succ_self p₁), map_zero, zero_add] at h0
          exact h0
      cases d with
      | zero =>
        have hz0 : z p₀ 0 (by omega) = 0 := by
          have hm := K.mem_B1_of_subsingleton (hv p₀ 0 hdq) hdV
          exact (Submodule.mem_bot R).mp hm
        refine ⟨0, ?_, fun _ _ _ _ => rfl⟩
        rw [map_zero]
        symm
        apply K.tot_ext
        intro p q h
        by_cases hp : p < p₀
        · exact hvan p q h hp
        · have hp' : p = p₀ := by omega
          have hq' : q = 0 := by omega
          subst hp' hq'
          exact hz0
      | succ r =>
        obtain ⟨u, hu⟩ := K.mem_B1_of_subsingleton (hv p₀ (r + 1) hdq) hdV
        let w₀ : K.Tot m := K.single m p₀ r (by omega) u
        let z' : K.Tot (m + 1) := z - K.dTot m w₀
        have hz' : K.dTot (m + 1) z' = 0 := by
          simp only [z', map_sub, hz, K.dTot_comp_dTot, sub_zero]
        have hvan' : ∀ p q h, p < p₀ + 1 → z' p q h = 0 := by
          intro p q h hp
          change z p q h - K.dTot m w₀ p q h = 0
          by_cases hltp : p < p₀
          · rw [hvan p q h hltp, K.dTot_single_lt (by omega) h u hltp, sub_self]
          · have hp' : p = p₀ := by omega
            have hq' : q = r + 1 := by omega
            subst hp' hq'
            rw [K.dTot_single_vert (by omega) u h, hu, sub_self]
        obtain ⟨w₁, hw₁, hw₁van⟩ :=
          exists_coboundary_of_vanish_lt_aux hv (r + 1) (p₀ := p₀ + 1) z' hz'
            (by omega) (by omega) hvan'
        refine ⟨w₀ + w₁, ?_, ?_⟩
        · rw [map_add, hw₁]
          simp [z']
        · intro p q h hp
          change w₀ p q h + w₁ p q h = 0
          simp only [w₀]
          rw [K.single_ne_left (by omega) h u (by omega),
            hw₁van p q h (by omega), add_zero]

/-- If `E1 p q = 0` for all `p` and `q < q₀`, then any total cocycle in degree `n` vanishing for
all `p < p₀` with `n < p₀ + q₀` is a total coboundary. -/
theorem cocycle_mem_BTot_of_vanish_lt {q₀ n p₀ : ℕ} (hv : K.VerticalVanishBelow q₀)
    (z : K.Tot n) (hz : K.dTot n z = 0) (hn : n < p₀ + q₀)
    (hvan : ∀ p q h, p < p₀ → z p q h = 0) : z ∈ K.BTot n := by
  cases n with
  | zero =>
    rw [BTot, Submodule.mem_bot]
    apply K.tot_ext
    intro p q h
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp hq
    by_cases hp₀ : 0 < p₀
    · exact hvan 0 0 h hp₀
    · have hq₀ : 0 < q₀ := by omega
      have hdV : K.dV 0 0 (z 0 0 h) = 0 := by
        simpa only [dTot_zero_succ, tot_zero_apply] using congrFun (congrFun (congrFun hz 0) 1) rfl
      exact (Submodule.mem_bot R).mp (K.mem_B1_of_subsingleton (hv 0 0 hq₀) hdV)
  | succ m =>
    obtain ⟨w, hw, _⟩ :=
      exists_coboundary_of_vanish_lt_aux K hv (m + 2) z hz hn (by omega) hvan
    exact ⟨w, hw⟩

/-- **Vanishing below threshold `q₀`**: if `E1 p q = 0` for all `p` and `q < q₀`, then
`HTot n = 0` (i.e. `Subsingleton (K.HTot n)`) for all `n < q₀`. -/
theorem tot_vanish_below_of_vertical_vanish {q₀ n : ℕ} (hv : K.VerticalVanishBelow q₀)
    (hn : n < q₀) : Subsingleton (K.HTot n) := by
  refine subsingleton_iff_forall_eq 0 |>.mpr fun ξ => ?_
  obtain ⟨z, hz, rfl⟩ := K.HTot_exists_rep ξ
  rw [HTotMk_eq_zero_iff]
  exact K.cocycle_mem_BTot_of_vanish_lt hv z hz (by omega)
    (fun _ _ _ hp => absurd hp (Nat.not_lt_zero _))

/-- Downward zigzag extension below `q₀`: given `x : K.obj p q` with `q ≤ q₀` and
`dH p q x ∈ B1 (p + 1) q`, extend `x` to a total cochain `y : K.Tot n` (`p + q = n`) vanishing
for `p' < p`, equal to `x` at `(p, q)`, and with `dTot n y` vanishing in all columns `p' > p`. -/
private theorem exists_tail_extension_aux {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) :
    ∀ (q : ℕ), q ≤ q₀ → ∀ {n : ℕ} (p : ℕ) (hpq : p + q = n) (x : K.obj p q),
      K.dH p q x ∈ K.B1 (p + 1) q →
      ∃ y : K.Tot n,
        (∀ p' q' h, p' < p → y p' q' h = 0) ∧
        y p q hpq = x ∧
        (∀ p' q' h, p < p' → K.dTot n y p' q' h = 0)
  | 0, _, n, p, hpq, x, hdH => by
    have hdH0 : K.dH p 0 x = 0 := (Submodule.mem_bot R).mp hdH
    refine ⟨K.single n p 0 hpq x, ?_, K.single_self hpq x, ?_⟩
    · intro p' q' h hp'
      exact K.single_ne_left hpq h x (by omega)
    · intro p' q' h hp'
      have hp1 : p' = p + 1 := by omega
      have hq1 : q' = 0 := by omega
      subst hp1 hq1
      rw [K.dTot_single_horiz hpq x h, hdH0]
  | q + 1, hq, n, p, hpq, x, hdH => by
    obtain ⟨x₁, hx₁⟩ := hdH
    have hx₁_neg : K.dV (p + 1) q (-x₁) = -K.dH p (q + 1) x := by
      rw [map_neg, hx₁]
    have hdH₁_dV : K.dV (p + 2) q (K.dH (p + 1) q (-x₁)) = 0 := by
      rw [K.dV_dH_eq_neg, hx₁_neg, map_neg, K.dH_comp_dH, neg_zero, neg_zero]
    have hdH₁ : K.dH (p + 1) q (-x₁) ∈ K.B1 (p + 2) q :=
      K.mem_B1_of_subsingleton (hv (p + 2) q (by omega)) hdH₁_dV
    obtain ⟨y₁, hy₁_van, hy₁_at, hy₁_dTot⟩ :=
      exists_tail_extension_aux hv q (by omega) (n := n) (p + 1) (by omega) (-x₁) hdH₁
    refine ⟨K.single n p (q + 1) hpq x + y₁, ?_, ?_, ?_⟩
    · intro p' q' h hp'
      change K.single n p (q + 1) hpq x p' q' h + y₁ p' q' h = 0
      rw [K.single_ne_left hpq h x (by omega), hy₁_van p' q' h (by omega), add_zero]
    · change K.single n p (q + 1) hpq x p (q + 1) hpq + y₁ p (q + 1) hpq = x
      rw [K.single_self, hy₁_van p (q + 1) hpq (Nat.lt_succ_self p), add_zero]
    · intro p' q' h hp'
      rw [map_add]
      change K.dTot n (K.single n p (q + 1) hpq x) p' q' h + K.dTot n y₁ p' q' h = 0
      by_cases hp1 : p' = p + 1
      · have hq1 : q' = q + 1 := by omega
        subst hp1 hq1
        rw [K.dTot_single_horiz hpq x h]
        simp only [dTot_succ_succ]
        rw [hy₁_van p (q + 1) (by omega) (Nat.lt_succ_self p), map_zero, zero_add,
          hy₁_at, hx₁_neg, add_neg_cancel]
      · rw [K.dTot_single_gt hpq h x (by omega), hy₁_dTot p' q' h (by omega), add_zero]

/-- Downward cocycle extension at row `q₀`: every `E₂`-representative `(p, q₀)` lifts to a total
cocycle `z : K.Tot (q₀ + p)` vanishing in columns `p' < p` and equal to `x` at `(p, q₀)`. -/
theorem exists_cocycle_lift {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) (p : ℕ)
    (x : K.obj p q₀) (hx : K.dV p q₀ x = 0) (hdH : K.dH p q₀ x ∈ K.B1 (p + 1) q₀) :
    ∃ z : K.Tot (q₀ + p),
      K.dTot (q₀ + p) z = 0 ∧
      (∀ p' q' h, p' < p → z p' q' h = 0) ∧
      z p q₀ (by omega) = x := by
  obtain ⟨z, hz_van, hz_at, hz_dTot⟩ :=
    exists_tail_extension_aux K hv q₀ (le_refl q₀) (n := q₀ + p) p (by omega) x hdH
  refine ⟨z, ?_, hz_van, hz_at⟩
  apply K.tot_ext
  intro p' q' h
  change K.dTot (q₀ + p) z p' q' h = 0
  by_cases hgt : p < p'
  · exact hz_dTot p' q' h hgt
  · by_cases heq : p' = p
    · have hq' : q' = q₀ + 1 := by omega
      subst p' q'
      cases p with
      | zero =>
        simp only [dTot_zero_succ, hz_at, hx]
      | succ p₁ =>
        simp only [dTot_succ_succ, hz_at, hx, hz_van p₁ (q₀ + 1) (by omega) (Nat.lt_succ_self p₁),
          map_zero, add_zero]
    · have hlt : p' < p := by omega
      match p', q' with
      | 0, 0 => omega
      | 0, q₁ + 1 =>
        simp only [dTot_zero_succ, hz_van 0 q₁ (by omega) hlt, map_zero]
      | p₁ + 1, 0 =>
        simp only [dTot_succ_zero, hz_van p₁ 0 (by omega) (by omega), map_zero]
      | p₁ + 1, q₁ + 1 =>
        simp only [dTot_succ_succ, hz_van p₁ (q₁ + 1) (by omega) (by omega),
          hz_van (p₁ + 1) q₁ (by omega) hlt, map_zero, add_zero]

/-- If a total cocycle `z : K.Tot (q₀ + p)` vanishes in columns `p' < p`, then its `(p, q₀)`
component is a vertical cocycle. -/
theorem cocycle_at_corner_dV {q₀ p : ℕ} (z : K.Tot (q₀ + p)) (hz : K.dTot (q₀ + p) z = 0)
    (hvan : ∀ p' q' h, p' < p → z p' q' h = 0) :
    K.dV p q₀ (z p q₀ (by omega)) = 0 := by
  have h0 := congrFun (congrFun (congrFun hz p) (q₀ + 1)) (by omega)
  cases p with
  | zero => simpa only [dTot_zero_succ, tot_zero_apply] using h0
  | succ p₁ =>
    simp only [dTot_succ_succ, tot_zero_apply] at h0
    rw [hvan p₁ (q₀ + 1) (by omega) (Nat.lt_succ_self p₁), map_zero, zero_add] at h0
    exact h0

/-- The `(p, q₀)` component of a total cocycle `z : K.Tot (q₀ + p)` satisfies
`dH p q₀ (z p q₀) ∈ B1 (p + 1) q₀`. -/
theorem cocycle_at_corner_dH_mem_B1 {q₀ p : ℕ} (z : K.Tot (q₀ + p)) (hz : K.dTot (q₀ + p) z = 0) :
    K.dH p q₀ (z p q₀ (by omega)) ∈ K.B1 (p + 1) q₀ := by
  have h0 := congrFun (congrFun (congrFun hz (p + 1)) q₀) (by omega)
  cases q₀ with
  | zero =>
    rw [B1, Submodule.mem_bot]
    simpa only [dTot_succ_zero, tot_zero_apply] using h0
  | succ r =>
    simp only [dTot_succ_succ, tot_zero_apply] at h0
    refine ⟨-z (p + 1) r (by omega), ?_⟩
    rw [map_neg]
    exact (add_eq_zero_iff_eq_neg.mp h0).symm

/-- Uniqueness of the total cohomology class of a cocycle lift: if `z : K.Tot (q₀ + p)` is a
total cocycle vanishing for `p' < p` whose `(p, q₀)` component vanishes in `E2 p q₀`, then
`z ∈ BTot (q₀ + p)`. -/
theorem cocycle_lift_mem_BTot_of_E2_zero {q₀ p : ℕ} (hv : K.VerticalVanishBelow q₀)
    (z : K.Tot (q₀ + p)) (hz : K.dTot (q₀ + p) z = 0)
    (hvan : ∀ p' q' h, p' < p → z p' q' h = 0)
    (hE2 : K.E1Mk p q₀ (z p q₀ (by omega)) (K.cocycle_at_corner_dV z hz hvan) ∈ K.B2 p q₀) :
    z ∈ K.BTot (q₀ + p) := by
  have kill_B1 : ∀ (z₁ : K.Tot (q₀ + p)) (hz₁ : K.dTot (q₀ + p) z₁ = 0),
      (∀ p' q' h, p' < p → z₁ p' q' h = 0) →
      z₁ p q₀ (by omega) ∈ K.B1 p q₀ →
      z₁ ∈ K.BTot (q₀ + p) := by
    intro z₁ hz₁ hvan₁ hB1
    cases q₀ with
    | zero =>
      have hz₁_at : z₁ p 0 (by omega) = 0 := (Submodule.mem_bot R).mp hB1
      have hvan_all : ∀ p' q' h, p' < p + 1 → z₁ p' q' h = 0 := by
        intro p' q' h hp'
        by_cases hlt : p' < p
        · exact hvan₁ p' q' h hlt
        · have hp1 : p' = p := by omega
          have hq1 : q' = 0 := by omega
          subst hp1 hq1
          exact hz₁_at
      exact K.cocycle_mem_BTot_of_vanish_lt hv z₁ hz₁ (by omega) hvan_all
    | succ r =>
      obtain ⟨y, hy⟩ := hB1
      let w₀ : K.Tot (r + p) := K.single (r + p) p r (by omega) y
      let dz : K.Tot (r + 1 + p) := fun p' q' h => K.dTot (r + p) w₀ p' q' (by omega)
      have hdz_mem : dz ∈ K.BTot (r + 1 + p) := by
        have hdeg : r + 1 + p = (r + p) + 1 := by omega
        have hmem : ∀ {m : ℕ} (hm : m = (r + p) + 1),
            (fun p' q' (h : p' + q' = m) => K.dTot (r + p) w₀ p' q' (by omega)) ∈ K.BTot m := by
          rintro _ rfl
          exact ⟨w₀, rfl⟩
        exact hmem hdeg
      have hdz_dTot : K.dTot (r + 1 + p) dz = 0 := K.BTot_le_ZTot _ hdz_mem
      have hz₂_dTot : K.dTot (r + 1 + p) (z₁ - dz) = 0 := by
        rw [map_sub, hz₁, hdz_dTot, sub_zero]
      have hz₂_van : ∀ p' q' h, p' < p + 1 → (z₁ - dz) p' q' h = 0 := by
        intro p' q' h hp'
        change z₁ p' q' h - K.dTot (r + p) w₀ p' q' (by omega) = 0
        by_cases hlt : p' < p
        · rw [hvan₁ p' q' h hlt, K.dTot_single_lt (by omega) (by omega) y hlt, sub_self]
        · have hp1 : p' = p := by omega
          have hq1 : q' = r + 1 := by omega
          subst hp1 hq1
          rw [K.dTot_single_vert (by omega) y (by omega), hy, sub_self]
      have hz₂_mem := K.cocycle_mem_BTot_of_vanish_lt hv (z₁ - dz) hz₂_dTot (by omega) hz₂_van
      simpa only [sub_add_cancel] using Submodule.add_mem _ hz₂_mem hdz_mem
  cases p with
  | zero =>
    have hE10 : K.E1Mk 0 q₀ (z 0 q₀ (by omega)) (K.cocycle_at_corner_dV z hz hvan) = 0 :=
      (Submodule.mem_bot R).mp hE2
    exact kill_B1 z hz hvan ((K.E1Mk_eq_zero_iff _ _).mp hE10)
  | succ p₁ =>
    rcases hE2 with ⟨η, hη⟩
    obtain ⟨u, hu, rfl⟩ := K.E1_exists_rep η
    let w₀ : K.Tot (q₀ + p₁) := K.single (q₀ + p₁) p₁ q₀ (by omega) u
    let z₁ : K.Tot (q₀ + (p₁ + 1)) := z - K.dTot (q₀ + p₁) w₀
    have hz₁ : K.dTot (q₀ + (p₁ + 1)) z₁ = 0 := by
      have hz' : K.dTot (q₀ + p₁ + 1) z = 0 := hz
      change K.dTot (q₀ + p₁ + 1) (z - K.dTot (q₀ + p₁) w₀) = 0
      rw [map_sub, hz', K.dTot_comp_dTot (q₀ + p₁) w₀, sub_zero]
    have hvan₁ : ∀ p' q' h, p' < p₁ + 1 → z₁ p' q' h = 0 := by
      intro p' q' h hp'
      have h' : p' + q' = (q₀ + p₁) + 1 := by omega
      change z p' q' h -
        K.dTot (q₀ + p₁) (K.single (q₀ + p₁) p₁ q₀ (by omega) u) p' q' h' = 0
      by_cases hlt : p' < p₁
      · rw [hvan p' q' h (by omega),
          K.dTot_single_lt (n := q₀ + p₁) (by omega) h' u hlt, sub_self]
      · have hp1 : p' = p₁ := by omega
        have hq1 : q' = q₀ + 1 := by omega
        subst p' q'
        rw [hvan p₁ (q₀ + 1) h (Nat.lt_succ_self p₁),
          K.dTot_single_vert (n := q₀ + p₁) (by omega) u h', hu, sub_self]
    have hB1 : z₁ (p₁ + 1) q₀ (by omega) ∈ K.B1 (p₁ + 1) q₀ := by
      change z (p₁ + 1) q₀ (by omega) -
        K.dTot (q₀ + p₁) (K.single (q₀ + p₁) p₁ q₀ (by omega) u) (p₁ + 1) q₀ (by omega) ∈
        K.B1 (p₁ + 1) q₀
      rw [K.dTot_single_horiz (by omega) u (by omega)]
      exact (K.E1Mk_eq_iff _ _ _ _).mp hη.symm
    have hz₁_mem : z₁ ∈ K.BTot (q₀ + (p₁ + 1)) := kill_B1 z₁ hz₁ hvan₁ hB1
    have hw₀_mem : K.dTot (q₀ + p₁) w₀ ∈ K.BTot (q₀ + (p₁ + 1)) := ⟨w₀, rfl⟩
    simpa only [z₁, sub_add_cancel] using Submodule.add_mem _ hz₁_mem hw₀_mem

/-- Helper: if `z : K.Tot (q₀ + p)` is a cocycle vanishing for `p' < p` whose `(p, q₀)` component
equals `x`, then the `E₂`-class of `z p q₀` equals that of `x`. -/
private theorem E2Mk_corner_eq {q₀ p : ℕ} (z : K.Tot (q₀ + p)) (hz : K.dTot (q₀ + p) z = 0)
    (hvan : ∀ p' q' h, p' < p → z p' q' h = 0)
    (x : K.obj p q₀) (hx : K.dV p q₀ x = 0) (hdH : K.dH p q₀ x ∈ K.B1 (p + 1) q₀)
    (hat : z p q₀ (by omega) = x) :
    K.E2Mk p q₀ (K.E1Mk p q₀ (z p q₀ (by omega)) (K.cocycle_at_corner_dV z hz hvan))
      ((K.d1_E1Mk_eq_zero_iff _ _).mpr (K.cocycle_at_corner_dH_mem_B1 z hz)) =
    K.E2Mk p q₀ (K.E1Mk p q₀ x hx) ((K.d1_E1Mk_eq_zero_iff _ _).mpr hdH) := by
  subst hat
  rfl

/-- Underlying choice-based function for `edgeFromE2`. -/
def edgeFromE2Fun {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) (p : ℕ)
    (ξ : K.E2 p q₀) : K.HTot (q₀ + p) :=
  let hrep := K.E2_exists_rep ξ
  let hlift := K.exists_cocycle_lift hv p hrep.choose hrep.choose_spec.choose
    hrep.choose_spec.choose_spec.choose
  K.HTotMk (q₀ + p) hlift.choose hlift.choose_spec.1

private theorem edgeFromE2Fun_eq {q₀ p : ℕ} (hv : K.VerticalVanishBelow q₀)
    (ξ : K.E2 p q₀) (z : K.Tot (q₀ + p)) (hz : K.dTot (q₀ + p) z = 0)
    (hvan : ∀ p' q' h, p' < p → z p' q' h = 0)
    (hξ : K.E2Mk p q₀ (K.E1Mk p q₀ (z p q₀ (by omega)) (K.cocycle_at_corner_dV z hz hvan))
      ((K.d1_E1Mk_eq_zero_iff _ _).mpr (K.cocycle_at_corner_dH_mem_B1 z hz)) = ξ) :
    K.edgeFromE2Fun hv p ξ = K.HTotMk (q₀ + p) z hz := by
  unfold edgeFromE2Fun
  set hrep := K.E2_exists_rep ξ
  set hlift := K.exists_cocycle_lift hv p hrep.choose hrep.choose_spec.choose
    hrep.choose_spec.choose_spec.choose
  have hz₀_dTot := hlift.choose_spec.1
  have hz₀_van := hlift.choose_spec.2.1
  have hz₀_at := hlift.choose_spec.2.2
  rw [HTotMk_eq_iff]
  refine K.cocycle_lift_mem_BTot_of_E2_zero hv (hlift.choose - z)
    (by rw [map_sub, hz₀_dTot, hz, sub_zero])
    (fun p' q' h hp' => by
      change hlift.choose p' q' h - z p' q' h = 0
      rw [hz₀_van p' q' h hp', hvan p' q' h hp', sub_self])
    ?_
  have hξ₀ : K.E2Mk p q₀
      (K.E1Mk p q₀ (hlift.choose p q₀ (by omega))
        (K.cocycle_at_corner_dV hlift.choose hz₀_dTot hz₀_van))
      ((K.d1_E1Mk_eq_zero_iff _ _).mpr (K.cocycle_at_corner_dH_mem_B1 hlift.choose hz₀_dTot)) = ξ :=
    (K.E2Mk_corner_eq hlift.choose hz₀_dTot hz₀_van hrep.choose hrep.choose_spec.choose
      hrep.choose_spec.choose_spec.choose hz₀_at).trans
      hrep.choose_spec.choose_spec.choose_spec
  exact (K.E2Mk_eq_iff _ _ _ _).mp (hξ₀.trans hξ.symm)

/-- The canonical bottom-edge map `edgeFromE2 hv p : K.E2 p q₀ →ₗ[R] K.HTot (q₀ + p)` for any
horizontal degree `p : ℕ` under `VerticalVanishBelow q₀`. -/
def edgeFromE2 {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) (p : ℕ) :
    K.E2 p q₀ →ₗ[R] K.HTot (q₀ + p) where
  toFun := K.edgeFromE2Fun hv p
  map_add' ξ₁ ξ₂ := by
    obtain ⟨x₁, hx₁, hdH₁, rfl⟩ := K.E2_exists_rep ξ₁
    obtain ⟨x₂, hx₂, hdH₂, rfl⟩ := K.E2_exists_rep ξ₂
    obtain ⟨z₁, hz₁, hvan₁, hat₁⟩ := K.exists_cocycle_lift hv p x₁ hx₁ hdH₁
    obtain ⟨z₂, hz₂, hvan₂, hat₂⟩ := K.exists_cocycle_lift hv p x₂ hx₂ hdH₂
    have h1 := K.edgeFromE2Fun_eq hv _ z₁ hz₁ hvan₁
      (K.E2Mk_corner_eq z₁ hz₁ hvan₁ x₁ hx₁ hdH₁ hat₁)
    have h2 := K.edgeFromE2Fun_eq hv _ z₂ hz₂ hvan₂
      (K.E2Mk_corner_eq z₂ hz₂ hvan₂ x₂ hx₂ hdH₂ hat₂)
    rw [h1, h2, ← HTotMk_add]
    refine K.edgeFromE2Fun_eq hv _ (z₁ + z₂) (by rw [map_add, hz₁, hz₂, add_zero])
      (fun p' q' h hp' => by
        change z₁ p' q' h + z₂ p' q' h = 0
        rw [hvan₁ p' q' h hp', hvan₂ p' q' h hp', add_zero])
      ?_
    rw [K.E2Mk_E1Mk_add]
    exact K.E2Mk_congr _ _ (K.E1Mk_congr _ _
      (by change z₁ p q₀ _ + z₂ p q₀ _ = x₁ + x₂; rw [hat₁, hat₂]))
  map_smul' r ξ := by
    obtain ⟨x, hx, hdH, rfl⟩ := K.E2_exists_rep ξ
    obtain ⟨z, hz, hvan, hat⟩ := K.exists_cocycle_lift hv p x hx hdH
    have h1 := K.edgeFromE2Fun_eq hv _ z hz hvan
      (K.E2Mk_corner_eq z hz hvan x hx hdH hat)
    simp only [RingHom.id_apply]
    rw [h1, ← HTotMk_smul]
    refine K.edgeFromE2Fun_eq hv _ (r • z) (by rw [map_smul, hz, smul_zero])
      (fun p' q' h hp' => by
        change r • z p' q' h = 0
        rw [hvan p' q' h hp', smul_zero])
      ?_
    rw [K.E2Mk_E1Mk_smul]
    exact K.E2Mk_congr _ _ (K.E1Mk_congr _ _
      (by change r • z p q₀ _ = r • x; rw [hat]))

/-- Characteristic evaluation of `edgeFromE2`: any total cocycle `z : K.Tot (q₀ + p)` vanishing in
columns `p' < p` represents `edgeFromE2 hv p` applied to its `(p, q₀)` class in `E2 p q₀`. -/
theorem edgeFromE2_eq_HTotMk {q₀ p : ℕ} (hv : K.VerticalVanishBelow q₀)
    (z : K.Tot (q₀ + p)) (hz : K.dTot (q₀ + p) z = 0)
    (hvan : ∀ p' q' h, p' < p → z p' q' h = 0) :
    K.edgeFromE2 hv p
        (K.E2Mk p q₀ (K.E1Mk p q₀ (z p q₀ (by omega)) (K.cocycle_at_corner_dV z hz hvan))
          ((K.d1_E1Mk_eq_zero_iff _ _).mpr (K.cocycle_at_corner_dH_mem_B1 z hz))) =
      K.HTotMk (q₀ + p) z hz :=
  K.edgeFromE2Fun_eq hv _ z hz hvan rfl

/-- The top-edge projection `edgeToE2Zero n : K.HTot n →ₗ[R] K.E2 0 n` for any first-quadrant
double complex `K`, sending a total cocycle `z` to the `E₂`-class of its `(0, n)` component. -/
def edgeToE2Zero (n : ℕ) : K.HTot n →ₗ[R] K.E2 0 n :=
  Submodule.liftQ (K.BTotSub n)
    { toFun := fun z =>
        K.E2Mk 0 n (K.E1Mk 0 n (z.val 0 n (Nat.zero_add n))
          (K.cocycle_at_corner_dV (q₀ := n) (p := 0) z.val z.property
            (fun _ _ _ h => absurd h (Nat.not_lt_zero _))))
          ((K.d1_E1Mk_eq_zero_iff _ _).mpr
            (K.cocycle_at_corner_dH_mem_B1 (q₀ := n) (p := 0) z.val z.property))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (by
      intro ⟨z, hz⟩ hB
      change K.E2Mk 0 n _ _ = 0
      rw [E2Mk_eq_zero_zero_iff, E1Mk_eq_zero_iff]
      cases n with
      | zero =>
        have hz0 : z = 0 := (Submodule.mem_bot R).mp hB
        subst hz0
        exact Submodule.zero_mem _
      | succ m =>
        rcases hB with ⟨w, hw⟩
        refine ⟨w 0 m (Nat.zero_add m), ?_⟩
        simpa only [dTot_zero_succ, Submodule.coe_subtype] using
          congrFun (congrFun (congrFun hw 0) (m + 1)) (Nat.zero_add _))

@[simp]
theorem edgeToE2Zero_HTotMk (n : ℕ) (z : K.Tot n) (hz : K.dTot n z = 0) :
    K.edgeToE2Zero n (K.HTotMk n z hz) =
      K.E2Mk 0 n (K.E1Mk 0 n (z 0 n (Nat.zero_add n))
        (K.cocycle_at_corner_dV (q₀ := n) (p := 0) z hz
          (fun _ _ _ h => absurd h (Nat.not_lt_zero _))))
        ((K.d1_E1Mk_eq_zero_iff _ _).mpr (K.cocycle_at_corner_dH_mem_B1 (q₀ := n) (p := 0) z hz)) :=
  rfl

/-- **Bottom edge isomorphism**: under `VerticalVanishBelow q₀`, `E2 0 q₀ ≃ₗ[R] HTot q₀` with
explicit linear inverses `edgeFromE2 hv 0` and `edgeToE2Zero q₀`. -/
def edgeIsoBottom {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) :
    K.E2 0 q₀ ≃ₗ[R] K.HTot q₀ where
  toFun := K.edgeFromE2 hv 0
  map_add' := map_add (K.edgeFromE2 hv 0)
  map_smul' := map_smul (K.edgeFromE2 hv 0)
  invFun := K.edgeToE2Zero q₀
  left_inv ξ := by
    obtain ⟨x, hx, hdH, rfl⟩ := K.E2_exists_rep ξ
    obtain ⟨z, hz, hvan, hat⟩ := K.exists_cocycle_lift hv 0 x hx hdH
    have h1 := K.edgeFromE2_eq_HTotMk hv (p := 0) z hz hvan
    have hξ := K.E2Mk_corner_eq z hz hvan x hx hdH hat
    rw [← hξ, h1]
    rfl
  right_inv ξ := by
    obtain ⟨z, hz, rfl⟩ := K.HTot_exists_rep ξ
    exact K.edgeFromE2_eq_HTotMk hv (p := 0) z hz
      (fun _ _ _ h => absurd h (Nat.not_lt_zero _))

/-! ### 4. Shifted 5-Term Exact Sequence at Degree `q₀` -/

/-- First map of the shifted 5-term sequence: `edgeMap1 : E2 1 q₀ →ₗ[R] HTot (q₀ + 1)`. -/
def edgeMap1 {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) :
    K.E2 1 q₀ →ₗ[R] K.HTot (q₀ + 1) :=
  K.edgeFromE2 hv 1

/-- Second map of the shifted 5-term sequence: `edgeMap2 : HTot (q₀ + 1) →ₗ[R] E2 0 (q₀ + 1)`. -/
def edgeMap2 (q₀ : ℕ) : K.HTot (q₀ + 1) →ₗ[R] K.E2 0 (q₀ + 1) :=
  K.edgeToE2Zero (q₀ + 1)

/-- Fourth map of the shifted 5-term sequence: `edgeMap3 : E2 2 q₀ →ₗ[R] HTot (q₀ + 2)`. -/
def edgeMap3 {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) :
    K.E2 2 q₀ →ₗ[R] K.HTot (q₀ + 2) :=
  K.edgeFromE2 hv 2

/-- For any `ξ : K.E2 0 (q₀ + 1)`, there exist `a : K.obj 0 (q₀ + 1)` and `b : K.obj 1 q₀` such
that `dV 0 (q₀ + 1) a = 0`, `dH 0 (q₀ + 1) a + dV 1 q₀ b = 0`, and `a` represents `ξ`. -/
theorem exists_d2_pair (q₀ : ℕ) (ξ : K.E2 0 (q₀ + 1)) :
    ∃ (a : K.obj 0 (q₀ + 1)) (ha : K.dV 0 (q₀ + 1) a = 0) (b : K.obj 1 q₀)
      (hab : K.dH 0 (q₀ + 1) a + K.dV 1 q₀ b = 0),
      K.E2Mk 0 (q₀ + 1) (K.E1Mk 0 (q₀ + 1) a ha)
        ((K.d1_E1Mk_eq_zero_iff a ha).mpr
          ⟨-b, by rw [map_neg]; exact (add_eq_zero_iff_eq_neg.mp hab).symm⟩) = ξ := by
  obtain ⟨a, ha, hdH, rfl⟩ := K.E2_exists_rep ξ
  obtain ⟨b, hb⟩ := hdH
  refine ⟨a, ha, -b, ?_, rfl⟩
  rw [map_neg, hb, add_neg_cancel]

/-- If `dH 0 (q₀ + 1) a + dV 1 q₀ b = 0`, then `dH 1 q₀ b` is a vertical cocycle. -/
theorem dV_dH_of_d2_pair {q₀ : ℕ} {a : K.obj 0 (q₀ + 1)} {b : K.obj 1 q₀}
    (hab : K.dH 0 (q₀ + 1) a + K.dV 1 q₀ b = 0) :
    K.dV 2 q₀ (K.dH 1 q₀ b) = 0 := by
  have hb : K.dV 1 q₀ b = -K.dH 0 (q₀ + 1) a := eq_neg_of_add_eq_zero_right hab
  rw [K.dV_dH_eq_neg, hb, map_neg, K.dH_comp_dH, neg_zero, neg_zero]

/-- If `dH 0 (q₀ + 1) a + dV 1 q₀ b = 0`, then `E1Mk 2 q₀ (dH 1 q₀ b)` is a `d₁`-cocycle. -/
theorem d1_dH_of_d2_pair {q₀ : ℕ} {a : K.obj 0 (q₀ + 1)} {b : K.obj 1 q₀}
    (hab : K.dH 0 (q₀ + 1) a + K.dV 1 q₀ b = 0) :
    K.d1 2 q₀ (K.E1Mk 2 q₀ (K.dH 1 q₀ b) (K.dV_dH_of_d2_pair hab)) = 0 := by
  simp only [d1_E1Mk]
  rw [E1Mk_eq_zero_iff, K.dH_comp_dH]
  exact Submodule.zero_mem _

/-- Well-definedness of the transgression `d₂`: if `a ∈ B1 0 (q₀ + 1)` and
`dH 0 (q₀ + 1) a + dV 1 q₀ b = 0`, then `E1Mk 2 q₀ (dH 1 q₀ b) ∈ B2 2 q₀`. -/
theorem d2_pair_mem_B2_of_mem_B1 {q₀ : ℕ} {a : K.obj 0 (q₀ + 1)} {b : K.obj 1 q₀}
    (haB : a ∈ K.B1 0 (q₀ + 1)) (hab : K.dH 0 (q₀ + 1) a + K.dV 1 q₀ b = 0) :
    K.E1Mk 2 q₀ (K.dH 1 q₀ b) (K.dV_dH_of_d2_pair hab) ∈ K.B2 2 q₀ := by
  obtain ⟨u, rfl⟩ := haB
  have hv : K.dV 1 q₀ (b - K.dH 0 q₀ u) = 0 := by
    rw [map_sub, K.dV_dH_eq_neg]
    have hb : K.dV 1 q₀ b = -K.dH 0 (q₀ + 1) (K.dV 0 q₀ u) := eq_neg_of_add_eq_zero_right hab
    rw [hb, sub_self]
  refine ⟨K.E1Mk 1 q₀ (b - K.dH 0 q₀ u) hv, ?_⟩
  simp only [d1_E1Mk, map_sub, K.dH_comp_dH, sub_zero]

/-- Underlying choice-based function for `d2Differential`. -/
def d2Fun (q₀ : ℕ) (ξ : K.E2 0 (q₀ + 1)) : K.E2 2 q₀ :=
  let h := K.exists_d2_pair q₀ ξ
  let b := h.choose_spec.choose_spec.choose
  let hab := h.choose_spec.choose_spec.choose_spec.choose
  K.E2Mk 2 q₀ (K.E1Mk 2 q₀ (K.dH 1 q₀ b) (K.dV_dH_of_d2_pair hab)) (K.d1_dH_of_d2_pair hab)

private theorem d2Fun_eq {q₀ : ℕ} (a : K.obj 0 (q₀ + 1)) (ha : K.dV 0 (q₀ + 1) a = 0)
    (b : K.obj 1 q₀) (hab : K.dH 0 (q₀ + 1) a + K.dV 1 q₀ b = 0)
    (hdH : K.d1 0 (q₀ + 1) (K.E1Mk 0 (q₀ + 1) a ha) = 0) :
    K.d2Fun q₀ (K.E2Mk 0 (q₀ + 1) (K.E1Mk 0 (q₀ + 1) a ha) hdH) =
      K.E2Mk 2 q₀ (K.E1Mk 2 q₀ (K.dH 1 q₀ b) (K.dV_dH_of_d2_pair hab))
        (K.d1_dH_of_d2_pair hab) := by
  unfold d2Fun
  set ξ := K.E2Mk 0 (q₀ + 1) (K.E1Mk 0 (q₀ + 1) a ha) hdH
  set h := K.exists_d2_pair q₀ ξ
  set a₀ := h.choose
  set b₀ := h.choose_spec.choose_spec.choose
  set hab₀ := h.choose_spec.choose_spec.choose_spec.choose
  rw [E2Mk_eq_iff]
  have hab_diff : K.dH 0 (q₀ + 1) (a₀ - a) + K.dV 1 q₀ (b₀ - b) = 0 := by
    simp only [map_sub]
    calc K.dH 0 (q₀ + 1) a₀ - K.dH 0 (q₀ + 1) a + (K.dV 1 q₀ b₀ - K.dV 1 q₀ b)
        = (K.dH 0 (q₀ + 1) a₀ + K.dV 1 q₀ b₀) - (K.dH 0 (q₀ + 1) a + K.dV 1 q₀ b) := by abel
      _ = 0 := by rw [hab₀, hab, sub_zero]
  have haB : a₀ - a ∈ K.B1 0 (q₀ + 1) := by
    have hE1 := (K.E2Mk_eq_iff _ _ _ _).mp h.choose_spec.choose_spec.choose_spec.choose_spec
    rw [B2, Submodule.mem_bot, sub_eq_zero] at hE1
    exact (K.E1Mk_eq_iff _ _ _ _).mp hE1
  have hmem := K.d2_pair_mem_B2_of_mem_B1 haB hab_diff
  have heq_E1 : K.E1Mk 2 q₀ (K.dH 1 q₀ b₀) (K.dV_dH_of_d2_pair hab₀) -
      K.E1Mk 2 q₀ (K.dH 1 q₀ b) (K.dV_dH_of_d2_pair hab) =
      K.E1Mk 2 q₀ (K.dH 1 q₀ (b₀ - b)) (K.dV_dH_of_d2_pair hab_diff) := by
    rw [← E1Mk_sub]
    exact K.E1Mk_congr _ _ (map_sub (K.dH 1 q₀) b₀ b).symm
  rw [heq_E1]
  exact hmem

/-- The spectral-sequence transgression `d2Differential q₀ : K.E2 0 (q₀ + 1) →ₗ[R] K.E2 2 q₀`
for any first-quadrant double complex `K` and any `q₀ : ℕ`. -/
def d2Differential (q₀ : ℕ) : K.E2 0 (q₀ + 1) →ₗ[R] K.E2 2 q₀ where
  toFun := K.d2Fun q₀
  map_add' ξ₁ ξ₂ := by
    obtain ⟨a₁, ha₁, b₁, hab₁, rfl⟩ := K.exists_d2_pair q₀ ξ₁
    obtain ⟨a₂, ha₂, b₂, hab₂, rfl⟩ := K.exists_d2_pair q₀ ξ₂
    have hab12 : K.dH 0 (q₀ + 1) (a₁ + a₂) + K.dV 1 q₀ (b₁ + b₂) = 0 := by
      simp only [map_add]
      calc K.dH 0 (q₀ + 1) a₁ + K.dH 0 (q₀ + 1) a₂ + (K.dV 1 q₀ b₁ + K.dV 1 q₀ b₂)
          = (K.dH 0 (q₀ + 1) a₁ + K.dV 1 q₀ b₁) + (K.dH 0 (q₀ + 1) a₂ + K.dV 1 q₀ b₂) := by abel
        _ = 0 := by rw [hab₁, hab₂, add_zero]
    rw [K.d2Fun_eq a₁ ha₁ b₁ hab₁, K.d2Fun_eq a₂ ha₂ b₂ hab₂, K.E2Mk_E1Mk_add, K.E2Mk_E1Mk_add]
    rw [K.d2Fun_eq (a₁ + a₂) (by rw [map_add, ha₁, ha₂, add_zero]) (b₁ + b₂) hab12]
    exact K.E2Mk_congr _ _ (K.E1Mk_congr _ _ (map_add _ _ _))
  map_smul' r ξ := by
    obtain ⟨a, ha, b, hab, rfl⟩ := K.exists_d2_pair q₀ ξ
    have hab_r : K.dH 0 (q₀ + 1) (r • a) + K.dV 1 q₀ (r • b) = 0 := by
      simp only [map_smul, ← smul_add, hab, smul_zero]
    simp only [RingHom.id_apply]
    rw [K.d2Fun_eq a ha b hab, K.E2Mk_E1Mk_smul, K.E2Mk_E1Mk_smul]
    rw [K.d2Fun_eq (r • a) (by rw [map_smul, ha, smul_zero]) (r • b) hab_r]
    exact K.E2Mk_congr _ _ (K.E1Mk_congr _ _ (map_smul _ _ _))

/-- Characteristic evaluation formula for `d2Differential`: given any representative `(a, b)`
with `dV 0 (q₀ + 1) a = 0` and `dH 0 (q₀ + 1) a + dV 1 q₀ b = 0`, `d2Differential q₀` sends
the class of `a` to the class of `dH 1 q₀ b`. -/
theorem d2Differential_eq {q₀ : ℕ} (a : K.obj 0 (q₀ + 1)) (ha : K.dV 0 (q₀ + 1) a = 0)
    (b : K.obj 1 q₀) (hab : K.dH 0 (q₀ + 1) a + K.dV 1 q₀ b = 0)
    (hdH : K.d1 0 (q₀ + 1) (K.E1Mk 0 (q₀ + 1) a ha) = 0) :
    K.d2Differential q₀ (K.E2Mk 0 (q₀ + 1) (K.E1Mk 0 (q₀ + 1) a ha) hdH) =
      K.E2Mk 2 q₀ (K.E1Mk 2 q₀ (K.dH 1 q₀ b) (K.dV_dH_of_d2_pair hab))
        (K.d1_dH_of_d2_pair hab) :=
  K.d2Fun_eq a ha b hab hdH

/-- Exactness spot 1: `edgeMap1 : E2 1 q₀ →ₗ[R] HTot (q₀ + 1)` is injective. -/
theorem edgeMap1_injective {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) :
    Function.Injective (K.edgeMap1 hv) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  obtain ⟨a, ha, hdH, rfl⟩ := K.E2_exists_rep ξ
  obtain ⟨z, hz, hvan, hat⟩ := K.exists_cocycle_lift hv 1 a ha hdH
  have h1 := K.edgeFromE2_eq_HTotMk hv (p := 1) z hz hvan
  have heq := K.E2Mk_corner_eq z hz hvan a ha hdH hat
  rw [← heq, edgeMap1, h1] at hξ
  obtain ⟨w, hw⟩ := (K.HTotMk_eq_zero_succ_iff z hz).mp hξ
  have hw0 : K.dV 0 q₀ (w 0 q₀ (by omega)) = 0 := by
    have h0 := congrFun (congrFun (congrFun hw 0) (q₀ + 1)) (by omega)
    rw [dTot_zero_succ, hvan 0 (q₀ + 1) (by omega) Nat.zero_lt_one] at h0
    exact h0
  rw [E2Mk_eq_zero_iff]
  refine ⟨K.E1Mk 0 q₀ (w 0 q₀ (by omega)) hw0, ?_⟩
  rw [d1_E1Mk, E1Mk_eq_iff]
  have h10 := congrFun (congrFun (congrFun hw 1) q₀) (by omega)
  cases q₀ with
  | zero =>
    rw [dTot_succ_zero, hat] at h10
    rw [h10, sub_self]
    exact Submodule.zero_mem _
  | succ r =>
    rw [dTot_succ_succ, hat] at h10
    refine ⟨-w 1 r (by omega), ?_⟩
    rw [map_neg]
    have hsub : K.dH 0 (r + 1) (w 0 (r + 1) (by omega)) - a = -K.dV 1 r (w 1 r (by omega)) := by
      rw [← h10]
      abel
    exact hsub.symm

/-- Exactness spot 2: `ker (edgeMap2 q₀) = range (edgeMap1 hv)`. -/
theorem ker_edgeMap2_eq_range_edgeMap1 {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) :
    LinearMap.ker (K.edgeMap2 q₀) = LinearMap.range (K.edgeMap1 hv) := by
  ext ξ
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hker
    obtain ⟨z, hz, rfl⟩ := K.HTot_exists_rep ξ
    rw [edgeMap2, edgeToE2Zero_HTotMk, E2Mk_eq_zero_zero_iff, E1Mk_eq_zero_iff] at hker
    obtain ⟨u, hu⟩ := hker
    let w₀ : K.Tot q₀ := K.single q₀ 0 q₀ (Nat.zero_add q₀) u
    let z' : K.Tot (q₀ + 1) := z - K.dTot q₀ w₀
    have hz' : K.dTot (q₀ + 1) z' = 0 := by
      simp only [z', map_sub, hz, K.dTot_comp_dTot, sub_zero]
    have hvan' : ∀ p' q' h, p' < 1 → z' p' q' h = 0 := by
      intro p' q' h hp'
      have hp0 : p' = 0 := by omega
      have hq0 : q' = q₀ + 1 := by omega
      subst hp0 hq0
      change z 0 (q₀ + 1) h - K.dTot q₀ w₀ 0 (q₀ + 1) h = 0
      rw [K.dTot_single_vert (Nat.zero_add q₀) u h, hu, sub_self]
    refine ⟨K.E2Mk 1 q₀
        (K.E1Mk 1 q₀ (z' 1 q₀ (by omega)) (K.cocycle_at_corner_dV z' hz' hvan'))
        ((K.d1_E1Mk_eq_zero_iff _ _).mpr (K.cocycle_at_corner_dH_mem_B1 z' hz')), ?_⟩
    rw [edgeMap1, K.edgeFromE2_eq_HTotMk hv (p := 1) z' hz' hvan', HTotMk_eq_iff]
    refine ⟨-w₀, ?_⟩
    rw [map_neg]
    simp [z']
  · rintro ⟨η, rfl⟩
    obtain ⟨a, ha, hdH, rfl⟩ := K.E2_exists_rep η
    obtain ⟨z, hz, hvan, hat⟩ := K.exists_cocycle_lift hv 1 a ha hdH
    have h1 := K.edgeFromE2_eq_HTotMk hv (p := 1) z hz hvan
    have heq := K.E2Mk_corner_eq z hz hvan a ha hdH hat
    rw [edgeMap1, ← heq, h1, edgeMap2, edgeToE2Zero_HTotMk, E2Mk_eq_zero_zero_iff,
      E1Mk_eq_zero_iff]
    rw [hvan 0 (q₀ + 1) (Nat.zero_add _) Nat.zero_lt_one]
    exact Submodule.zero_mem _

/-- Exactness spot 3: `ker (d2Differential q₀) = range (edgeMap2 q₀)`. -/
theorem ker_d2_eq_range_edgeMap2 {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) :
    LinearMap.ker (K.d2Differential q₀) = LinearMap.range (K.edgeMap2 q₀) := by
  ext ξ
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hker
    obtain ⟨a, ha, b, hab, rfl⟩ := K.exists_d2_pair q₀ ξ
    rw [K.d2Differential_eq a ha b hab, E2Mk_eq_zero_iff] at hker
    rcases hker with ⟨η, hη⟩
    obtain ⟨v, hv_dV, rfl⟩ := K.E1_exists_rep η
    rw [d1_E1Mk, E1Mk_eq_iff] at hη
    let b' : K.obj 1 q₀ := b - v
    have hab' : K.dH 0 (q₀ + 1) a + K.dV 1 q₀ b' = 0 := by
      simp only [b', map_sub, hv_dV, sub_zero, hab]
    have hdH_b' : K.dH 1 q₀ b' ∈ K.B1 2 q₀ := by
      have hneg : -(K.dH 1 q₀ v - K.dH 1 q₀ b) ∈ K.B1 2 q₀ := Submodule.neg_mem _ hη
      simpa only [b', map_sub, neg_sub] using hneg
    obtain ⟨y, hy_van, hy_at, hy_dTot⟩ :=
      exists_tail_extension_aux K hv q₀ (le_refl q₀) (n := q₀ + 1) 1 (by omega) b' hdH_b'
    let z : K.Tot (q₀ + 1) := K.single (q₀ + 1) 0 (q₀ + 1) (Nat.zero_add _) a + y
    have hz : K.dTot (q₀ + 1) z = 0 := by
      apply K.tot_ext
      intro p' q' h
      change K.dTot (q₀ + 1) z p' q' h = 0
      rw [map_add]
      change K.dTot (q₀ + 1) (K.single (q₀ + 1) 0 (q₀ + 1) (Nat.zero_add _) a) p' q' h +
        K.dTot (q₀ + 1) y p' q' h = 0
      by_cases hgt : 1 < p'
      · rw [K.dTot_single_gt (Nat.zero_add _) h a hgt, hy_dTot p' q' h hgt, add_zero]
      · match p' with
        | 0 =>
          have hq' : q' = q₀ + 2 := by omega
          subst hq'
          rw [K.dTot_single_vert (Nat.zero_add _) a h, ha, dTot_zero_succ,
            hy_van 0 (q₀ + 1) (by omega) Nat.zero_lt_one, map_zero, add_zero]
        | 1 =>
          have hq' : q' = q₀ + 1 := by omega
          subst hq'
          rw [K.dTot_single_horiz (Nat.zero_add _) a h, dTot_succ_succ,
            hy_van 0 (q₀ + 1) (by omega) Nat.zero_lt_one, map_zero,
            zero_add (K.dV 1 q₀ _), hy_at, hab']
        | p₁ + 2 => omega
    refine ⟨K.HTotMk (q₀ + 1) z hz, ?_⟩
    rw [edgeMap2, edgeToE2Zero_HTotMk]
    have hz0 : z 0 (q₀ + 1) (Nat.zero_add _) = a := by
      change K.single (q₀ + 1) 0 (q₀ + 1) (Nat.zero_add _) a 0 (q₀ + 1) (Nat.zero_add _) +
        y 0 (q₀ + 1) (Nat.zero_add _) = a
      rw [K.single_self, hy_van 0 (q₀ + 1) (Nat.zero_add _) Nat.zero_lt_one, add_zero]
    exact K.E2Mk_congr _ _ (K.E1Mk_congr _ _ hz0)
  · rintro ⟨ζ, rfl⟩
    obtain ⟨z, hz, rfl⟩ := K.HTot_exists_rep ζ
    rw [edgeMap2, edgeToE2Zero_HTotMk]
    have hab : K.dH 0 (q₀ + 1) (z 0 (q₀ + 1) (Nat.zero_add _)) +
        K.dV 1 q₀ (z 1 q₀ (by omega)) = 0 :=
      congrFun (congrFun (congrFun hz 1) (q₀ + 1)) (by omega)
    rw [K.d2Differential_eq (z 0 (q₀ + 1) (Nat.zero_add _)) _ (z 1 q₀ (by omega)) hab]
    rw [E2Mk_eq_zero_iff]
    have hdH_mem : K.dH 1 q₀ (z 1 q₀ (by omega)) ∈ K.B1 2 q₀ :=
      K.cocycle_at_corner_dH_mem_B1 (q₀ := q₀) (p := 1) z hz
    rw [(K.E1Mk_eq_zero_iff _ _).mpr hdH_mem]
    exact Submodule.zero_mem _

/-- Exactness spot 4: `ker (edgeMap3 hv) = range (d2Differential q₀)`. -/
theorem ker_edgeMap3_eq_range_d2 {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) :
    LinearMap.ker (K.edgeMap3 hv) = LinearMap.range (K.d2Differential q₀) := by
  ext η
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hker
    obtain ⟨c, hc, hdH, rfl⟩ := K.E2_exists_rep η
    obtain ⟨z, hz, hvan, hat⟩ := K.exists_cocycle_lift hv 2 c hc hdH
    have h2 := K.edgeFromE2_eq_HTotMk hv (p := 2) z hz hvan
    have heq := K.E2Mk_corner_eq z hz hvan c hc hdH hat
    rw [edgeMap3, ← heq, h2] at hker
    obtain ⟨w, hw⟩ := (K.HTotMk_eq_zero_succ_iff z hz).mp hker
    let a : K.obj 0 (q₀ + 1) := w 0 (q₀ + 1) (Nat.zero_add _)
    let b : K.obj 1 q₀ := w 1 q₀ (by omega)
    have ha : K.dV 0 (q₀ + 1) a = 0 := by
      have h0 := congrFun (congrFun (congrFun hw 0) (q₀ + 2)) (by omega)
      rw [dTot_zero_succ, hvan 0 (q₀ + 2) (by omega) (by omega)] at h0
      exact h0
    have hab : K.dH 0 (q₀ + 1) a + K.dV 1 q₀ b = 0 := by
      have h1 := congrFun (congrFun (congrFun hw 1) (q₀ + 1)) (by omega)
      rw [dTot_succ_succ, hvan 1 (q₀ + 1) (by omega) (by omega)] at h1
      exact h1
    have hd1a : K.d1 0 (q₀ + 1) (K.E1Mk 0 (q₀ + 1) a ha) = 0 := by
      rw [d1_E1Mk, E1Mk_eq_zero_iff]
      refine ⟨-b, ?_⟩
      rw [map_neg]
      exact (add_eq_zero_iff_eq_neg.mp hab).symm
    refine ⟨K.E2Mk 0 (q₀ + 1) (K.E1Mk 0 (q₀ + 1) a ha) hd1a, ?_⟩
    rw [K.d2Differential_eq a ha b hab hd1a]
    apply K.E2Mk_congr
    rw [E1Mk_eq_iff]
    have h20 := congrFun (congrFun (congrFun hw 2) q₀) (by omega)
    cases q₀ with
    | zero =>
      rw [dTot_succ_zero, hat] at h20
      rw [h20, sub_self]
      exact Submodule.zero_mem _
    | succ r =>
      rw [dTot_succ_succ, hat] at h20
      refine ⟨-w 2 r (by omega), ?_⟩
      rw [map_neg]
      have hsub : K.dH 1 (r + 1) b - c = -K.dV 2 r (w 2 r (by omega)) := by
        rw [← h20]
        abel
      exact hsub.symm
  · rintro ⟨ξ, rfl⟩
    obtain ⟨a, ha, b, hab, rfl⟩ := K.exists_d2_pair q₀ ξ
    rw [K.d2Differential_eq a ha b hab]
    let w : K.Tot (q₀ + 1) :=
      K.single (q₀ + 1) 0 (q₀ + 1) (Nat.zero_add _) a + K.single (q₀ + 1) 1 q₀ (by omega) b
    let z : K.Tot (q₀ + 2) := K.dTot (q₀ + 1) w
    have hz : K.dTot (q₀ + 2) z = 0 := K.dTot_comp_dTot (q₀ + 1) w
    have hvan : ∀ p' q' h, p' < 2 → z p' q' h = 0 := by
      intro p' q' h hp'
      change K.dTot (q₀ + 1) (K.single (q₀ + 1) 0 (q₀ + 1) (Nat.zero_add _) a +
        K.single (q₀ + 1) 1 q₀ (by omega) b) p' q' h = 0
      rw [map_add]
      change K.dTot (q₀ + 1) (K.single (q₀ + 1) 0 (q₀ + 1) (Nat.zero_add _) a) p' q' h +
        K.dTot (q₀ + 1) (K.single (q₀ + 1) 1 q₀ (by omega) b) p' q' h = 0
      match p' with
      | 0 =>
        have hq' : q' = q₀ + 2 := by omega
        subst hq'
        rw [K.dTot_single_vert (Nat.zero_add _) a h, ha,
          K.dTot_single_lt (by omega) h b Nat.zero_lt_one, add_zero]
      | 1 =>
        have hq' : q' = q₀ + 1 := by omega
        subst hq'
        rw [K.dTot_single_horiz (Nat.zero_add _) a h,
          K.dTot_single_vert (by omega) b h, hab]
      | p₁ + 2 => omega
    have hat : z 2 q₀ (by omega) = K.dH 1 q₀ b := by
      change K.dTot (q₀ + 1) (K.single (q₀ + 1) 0 (q₀ + 1) (Nat.zero_add _) a +
        K.single (q₀ + 1) 1 q₀ (by omega) b) 2 q₀ (by omega) = K.dH 1 q₀ b
      rw [map_add]
      change K.dTot (q₀ + 1) (K.single (q₀ + 1) 0 (q₀ + 1) (Nat.zero_add _) a) 2 q₀ (by omega) +
        K.dTot (q₀ + 1) (K.single (q₀ + 1) 1 q₀ (by omega) b) 2 q₀ (by omega) = K.dH 1 q₀ b
      rw [K.dTot_single_gt (Nat.zero_add _) (by omega) a (by omega),
        K.dTot_single_horiz (by omega) b (by omega), zero_add]
    have h2 := K.edgeFromE2_eq_HTotMk hv (p := 2) z hz hvan
    have heq : K.E2Mk 2 q₀ (K.E1Mk 2 q₀ (z 2 q₀ (by omega)) (K.cocycle_at_corner_dV z hz hvan))
        ((K.d1_E1Mk_eq_zero_iff _ _).mpr (K.cocycle_at_corner_dH_mem_B1 z hz)) =
      K.E2Mk 2 q₀ (K.E1Mk 2 q₀ (K.dH 1 q₀ b) (K.dV_dH_of_d2_pair hab))
        (K.d1_dH_of_d2_pair hab) :=
      K.E2Mk_congr _ _ (K.E1Mk_congr _ _ hat)
    rw [edgeMap3, ← heq, h2, HTotMk_eq_zero_succ_iff]
    exact ⟨w, rfl⟩

/-- **Bundled shifted 5-term exact sequence** at vertical vanishing threshold `q₀`:
`0 → E2 1 q₀ → HTot (q₀ + 1) → E2 0 (q₀ + 1) → E2 2 q₀ → HTot (q₀ + 2)`. -/
theorem shifted_fiveTerm_exact {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) :
    Function.Injective (K.edgeMap1 hv) ∧
    LinearMap.ker (K.edgeMap2 q₀) = LinearMap.range (K.edgeMap1 hv) ∧
    LinearMap.ker (K.d2Differential q₀) = LinearMap.range (K.edgeMap2 q₀) ∧
    LinearMap.ker (K.edgeMap3 hv) = LinearMap.range (K.d2Differential q₀) :=
  ⟨K.edgeMap1_injective hv,
   K.ker_edgeMap2_eq_range_edgeMap1 hv,
   K.ker_d2_eq_range_edgeMap2 hv,
   K.ker_edgeMap3_eq_range_d2 hv⟩

/-! ### 5. Classical 5-Term Sequence, Paper X Lemma 8.2, and Single-Row Collapse -/

/-- Bottom edge isomorphism at `q₀ = 0` with zero vanishing hypotheses: `E2 0 0 ≃ₗ[R] HTot 0`. -/
def edgeIsoBottomZero : K.E2 0 0 ≃ₗ[R] K.HTot 0 :=
  K.edgeIsoBottom K.verticalVanishBelow_zero

/-- **Classical 5-term exact sequence** (`q₀ = 0`, zero vanishing hypotheses):
`0 → E2 1 0 → HTot 1 → E2 0 1 → E2 2 0 → HTot 2`. -/
theorem fiveTerm_classical :
    Function.Injective (K.edgeMap1 K.verticalVanishBelow_zero) ∧
    LinearMap.ker (K.edgeMap2 0) =
      LinearMap.range (K.edgeMap1 K.verticalVanishBelow_zero) ∧
    LinearMap.ker (K.d2Differential 0) = LinearMap.range (K.edgeMap2 0) ∧
    LinearMap.ker (K.edgeMap3 K.verticalVanishBelow_zero) =
      LinearMap.range (K.d2Differential 0) :=
  K.shifted_fiveTerm_exact K.verticalVanishBelow_zero

/-- **Paper X, Lemma 8.2 (edge injection)**: when vertical cohomology vanishes below `q₀`, the
bottom-row edge map `edgeMap1 : E2 1 q₀ →ₗ[R] HTot (q₀ + 1)` is injective and identifies
`E2 1 q₀` with `ker (edgeMap2 q₀)`. -/
theorem lemma_8_2_injection {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀) :
    Function.Injective (K.edgeMap1 hv) ∧
    LinearMap.ker (K.edgeMap2 q₀) = LinearMap.range (K.edgeMap1 hv) :=
  ⟨K.edgeMap1_injective hv, K.ker_edgeMap2_eq_range_edgeMap1 hv⟩

/-- When `E1 p q = 0` for `q < q₀` and `E2 0 (q₀ + 1) = 0`, `edgeMap1` is an isomorphism
`E2 1 q₀ ≃ₗ[R] HTot (q₀ + 1)`. -/
def edgeIsoOneOfE2ZeroSuccSubsingleton {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀)
    [Subsingleton (K.E2 0 (q₀ + 1))] :
    K.E2 1 q₀ ≃ₗ[R] K.HTot (q₀ + 1) :=
  LinearEquiv.ofBijective (K.edgeMap1 hv)
    ⟨K.edgeMap1_injective hv, fun y => by
      have hker : y ∈ LinearMap.ker (K.edgeMap2 q₀) := by
        rw [LinearMap.mem_ker]
        exact Subsingleton.elim _ _
      rw [K.ker_edgeMap2_eq_range_edgeMap1 hv] at hker
      exact hker⟩

/-- When `E1 p q = 0` for `q < q₀` and `HTot (q₀ + 1) = 0`, the transgression `d2Differential q₀`
is injective. -/
theorem d2_injective_of_HTot_succ_subsingleton {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀)
    [Subsingleton (K.HTot (q₀ + 1))] :
    Function.Injective (K.d2Differential q₀) := by
  rw [← LinearMap.ker_eq_bot, K.ker_d2_eq_range_edgeMap2 hv]
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨y, rfl⟩
  rw [Subsingleton.elim y 0, map_zero]

/-- When `E1 p q = 0` for `q < q₀` and `E2 0 (q₀ + 1) = 0`, `edgeMap3` is injective. -/
theorem edgeMap3_injective_of_E2_zero_succ_subsingleton {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀)
    [Subsingleton (K.E2 0 (q₀ + 1))] :
    Function.Injective (K.edgeMap3 hv) := by
  rw [← LinearMap.ker_eq_bot, K.ker_edgeMap3_eq_range_d2 hv]
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨ξ, rfl⟩
  rw [Subsingleton.elim ξ 0, map_zero]

/-- When `E1 p q = 0` for `q < q₀` and `E2 2 q₀ = 0`, `edgeMap2 q₀` is surjective. -/
theorem edgeMap2_surjective_of_E2_two_subsingleton {q₀ : ℕ} (hv : K.VerticalVanishBelow q₀)
    [Subsingleton (K.E2 2 q₀)] :
    Function.Surjective (K.edgeMap2 q₀) := by
  intro ξ
  have hker : ξ ∈ LinearMap.ker (K.d2Differential q₀) := by
    rw [LinearMap.mem_ker]
    exact Subsingleton.elim _ _
  rw [K.ker_d2_eq_range_edgeMap2 hv] at hker
  exact hker

/-- Vertical cohomology is concentrated in a single row `q₀`: `E1 p q = 0` for all `q ≠ q₀`. -/
def VerticalConcentratedAt (q₀ : ℕ) : Prop :=
  ∀ p q, q ≠ q₀ → Subsingleton (K.E1 p q)

theorem VerticalConcentratedAt.vanishBelow {q₀ : ℕ} (hc : K.VerticalConcentratedAt q₀) :
    K.VerticalVanishBelow q₀ :=
  fun p q hq => hc p q (Nat.ne_of_lt hq)

/-- Unified upper clearing: if `E1 p q = 0` for all `q > q₀` and `dTot m w` vanishes in columns
`p' < k` (where `q₀ + k ≤ m`), then `w` can be adjusted by a total coboundary so that `w'` itself
vanishes in columns `p' < k`. -/
private theorem exists_clear_above {q₀ : ℕ}
    (habove : ∀ p q, q₀ < q → Subsingleton (K.E1 p q)) :
    ∀ (k : ℕ) {m : ℕ} (w : K.Tot m),
      q₀ + k ≤ m →
      (∀ p' q' h, p' < k → K.dTot m w p' q' h = 0) →
      ∃ w' : K.Tot m, w - w' ∈ K.BTot m ∧ (∀ p' q' h, p' < k → w' p' q' h = 0)
  | 0, _, w, _, _ =>
    ⟨w, by rw [sub_self]; exact Submodule.zero_mem _, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, m, w, hle, hd => by
    obtain ⟨w₁, hw₁_sub, hw₁_van⟩ :=
      exists_clear_above habove k w (by omega) (fun p' q' h hp' => hd p' q' h (by omega))
    have hdTot_eq : K.dTot m w₁ = K.dTot m w := by
      have h0 : K.dTot m (w - w₁) = 0 := K.BTot_le_ZTot m hw₁_sub
      rw [map_sub] at h0
      exact (sub_eq_zero.mp h0).symm
    cases m with
    | zero => omega
    | succ m₀ =>
      let r : ℕ := m₀ - k
      have hr : k + (r + 1) = m₀ + 1 := by omega
      have hr_gt : q₀ < r + 1 := by omega
      have hdV : K.dV k (r + 1) (w₁ k (r + 1) hr) = 0 := by
        have h0 : K.dTot (m₀ + 1) w₁ k (r + 2) (by omega) = 0 := by
          rw [hdTot_eq]
          exact hd k (r + 2) (by omega) (Nat.lt_succ_self k)
        cases k with
        | zero => simpa only [dTot_zero_succ] using h0
        | succ k₁ =>
          simp only [dTot_succ_succ] at h0
          rw [hw₁_van k₁ (r + 2) (by omega) (Nat.lt_succ_self k₁), map_zero, zero_add] at h0
          exact h0
      obtain ⟨u, hu⟩ := K.mem_B1_of_subsingleton (habove k (r + 1) hr_gt) hdV
      let s : K.Tot m₀ := K.single m₀ k r (by omega) u
      let w' : K.Tot (m₀ + 1) := w₁ - K.dTot m₀ s
      refine ⟨w', ?_, ?_⟩
      · have hdiff : w - w' = (w - w₁) + K.dTot m₀ s := by
          simp only [w']
          abel
        rw [hdiff]
        exact Submodule.add_mem _ hw₁_sub ⟨s, rfl⟩
      · intro p' q' h hp'
        change w₁ p' q' h - K.dTot m₀ s p' q' h = 0
        by_cases hlt : p' < k
        · rw [hw₁_van p' q' h hlt, K.dTot_single_lt (by omega) h u hlt, sub_self]
        · have hp1 : p' = k := by omega
          have hq1 : q' = r + 1 := by omega
          subst hp1 hq1
          rw [K.dTot_single_vert (by omega) u h, hu, sub_self]

/-- **Single-row collapse**: if `E1 p q = 0` for all `q ≠ q₀`, then `edgeFromE2` is a linear
equivalence `E2 p q₀ ≃ₗ[R] HTot (q₀ + p)` for every `p : ℕ`. -/
def edgeIsoOfVerticalConcentratedAt {q₀ : ℕ} (hc : K.VerticalConcentratedAt q₀) (p : ℕ) :
    K.E2 p q₀ ≃ₗ[R] K.HTot (q₀ + p) :=
  LinearEquiv.ofBijective (K.edgeFromE2 hc.vanishBelow p) ⟨by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    cases p with
    | zero =>
      exact (K.edgeIsoBottom hc.vanishBelow).injective (by rw [map_zero]; exact hξ)
    | succ p₁ =>
      obtain ⟨a, ha, hdH, rfl⟩ := K.E2_exists_rep ξ
      obtain ⟨z, hz, hvan, hat⟩ := K.exists_cocycle_lift hc.vanishBelow (p₁ + 1) a ha hdH
      have h1 := K.edgeFromE2_eq_HTotMk hc.vanishBelow (p := p₁ + 1) z hz hvan
      have heq := K.E2Mk_corner_eq z hz hvan a ha hdH hat
      rw [← heq, h1] at hξ
      obtain ⟨w, hw⟩ := (K.HTotMk_eq_zero_succ_iff (m := q₀ + p₁) z hz).mp hξ
      have habove : ∀ p' q', q₀ < q' → Subsingleton (K.E1 p' q') :=
        fun p' q' hq => hc p' q' (Nat.ne_of_gt hq)
      obtain ⟨w', hw'_sub, hw'_van⟩ :=
        exists_clear_above K habove p₁ w (by omega) (fun p' q' h hp' => by
          rw [hw]
          exact hvan p' q' h (by omega))
      have hw' : K.dTot (q₀ + p₁) w' = z := by
        have h0 : K.dTot (q₀ + p₁) (w - w') = 0 := K.BTot_le_ZTot _ hw'_sub
        rw [map_sub, hw] at h0
        exact (sub_eq_zero.mp h0).symm
      have hw'_dV : K.dV p₁ q₀ (w' p₁ q₀ (by omega)) = 0 := by
        have h0 := congrFun (congrFun (congrFun hw' p₁) (q₀ + 1)) (by omega)
        rw [hvan p₁ (q₀ + 1) (by omega) (Nat.lt_succ_self p₁)] at h0
        cases p₁ with
        | zero => simpa only [dTot_zero_succ] using h0
        | succ p₂ =>
          simp only [dTot_succ_succ] at h0
          rw [hw'_van p₂ (q₀ + 1) (by omega) (Nat.lt_succ_self p₂), map_zero, zero_add] at h0
          exact h0
      rw [E2Mk_eq_zero_iff]
      refine ⟨K.E1Mk p₁ q₀ (w' p₁ q₀ (by omega)) hw'_dV, ?_⟩
      rw [d1_E1Mk, E1Mk_eq_iff]
      have htop := congrFun (congrFun (congrFun hw' (p₁ + 1)) q₀) (by omega)
      cases q₀ with
      | zero =>
        rw [dTot_succ_zero, hat] at htop
        rw [htop, sub_self]
        exact Submodule.zero_mem _
      | succ r =>
        rw [dTot_succ_succ, hat] at htop
        refine ⟨-w' (p₁ + 1) r (by omega), ?_⟩
        rw [map_neg]
        have hsub : K.dH p₁ (r + 1) (w' p₁ (r + 1) (by omega)) - a =
            -K.dV (p₁ + 1) r (w' (p₁ + 1) r (by omega)) := by
          rw [← htop]
          abel
        exact hsub.symm,
    by
    intro ζ
    obtain ⟨z, hz, rfl⟩ := K.HTot_exists_rep ζ
    have habove : ∀ p' q', q₀ < q' → Subsingleton (K.E1 p' q') :=
      fun p' q' hq => hc p' q' (Nat.ne_of_gt hq)
    obtain ⟨z', hz'_sub, hz'_van⟩ :=
      exists_clear_above K habove p z (le_refl _) (fun p' q' h _ => by rw [hz]; rfl)
    have hz' : K.dTot (q₀ + p) z' = 0 := by
      have h0 : K.dTot (q₀ + p) (z - z') = 0 := K.BTot_le_ZTot _ hz'_sub
      rw [map_sub, hz, zero_sub, neg_eq_zero] at h0
      exact h0
    refine ⟨K.E2Mk p q₀
        (K.E1Mk p q₀ (z' p q₀ (by omega)) (K.cocycle_at_corner_dV z' hz' hz'_van))
        ((K.d1_E1Mk_eq_zero_iff _ _).mpr (K.cocycle_at_corner_dH_mem_B1 z' hz')), ?_⟩
    rw [K.edgeFromE2_eq_HTotMk hc.vanishBelow (p := p) z' hz' hz'_van, HTotMk_eq_iff]
    simpa only [neg_sub] using Submodule.neg_mem _ hz'_sub⟩

/-- Linear equivalence transporting `HTot` along equal total degrees. -/
def htotCongr {m n : ℕ} (h : m = n) : K.HTot m ≃ₗ[R] K.HTot n :=
  h ▸ LinearEquiv.refl R (K.HTot m)

/-- **Single-row collapse in degree `n ≥ q₀`**: if `E1 p q = 0` for all `q ≠ q₀`, then
`HTot n ≃ₗ[R] E2 (n - q₀) q₀` for all `n ≥ q₀`. -/
def htotEquivE2OfVerticalConcentratedAt {q₀ n : ℕ} (hc : K.VerticalConcentratedAt q₀)
    (hn : q₀ ≤ n) :
    K.HTot n ≃ₗ[R] K.E2 (n - q₀) q₀ :=
  (K.htotCongr (Nat.add_sub_of_le hn).symm).trans
    (K.edgeIsoOfVerticalConcentratedAt hc (n - q₀)).symm

end FirstQuadDoubleComplex

/-! ### 6. Morphisms and Naturality -/

/-- A morphism of first-quadrant double complexes of `R`-modules commuting with both `dH` and
`dV`. -/
structure Hom (K : FirstQuadDoubleComplex.{u} R) (L : FirstQuadDoubleComplex.{w} R) where
  /-- Component `R`-linear map in bidegree `(p, q)`. -/
  f : ∀ p q, K.obj p q →ₗ[R] L.obj p q
  /-- Commutativity with the horizontal differential. -/
  comm_dH : ∀ p q (x : K.obj p q), f (p + 1) q (K.dH p q x) = L.dH p q (f p q x)
  /-- Commutativity with the vertical differential. -/
  comm_dV : ∀ p q (x : K.obj p q), f p (q + 1) (K.dV p q x) = L.dV p q (f p q x)

namespace Hom

variable {K : FirstQuadDoubleComplex.{u} R} {L : FirstQuadDoubleComplex.{w} R}

/-- Identity morphism of a first-quadrant double complex. -/
def id (K : FirstQuadDoubleComplex.{u} R) : Hom K K where
  f _ _ := LinearMap.id
  comm_dH _ _ _ := rfl
  comm_dV _ _ _ := rfl

/-- Composition of morphisms of first-quadrant double complexes. -/
def comp {K₁ K₂ K₃ : FirstQuadDoubleComplex.{u} R} (ψ : Hom K₂ K₃) (φ : Hom K₁ K₂) :
    Hom K₁ K₃ where
  f p q := (ψ.f p q).comp (φ.f p q)
  comm_dH p q x := by simp only [LinearMap.comp_apply, φ.comm_dH, ψ.comm_dH]
  comm_dV p q x := by simp only [LinearMap.comp_apply, φ.comm_dV, ψ.comm_dV]

/-- Induced map on degree-`n` total cochains. -/
def mapTot (φ : Hom K L) (n : ℕ) : K.Tot n →ₗ[R] L.Tot n where
  toFun x p q h := φ.f p q (x p q h)
  map_add' _ _ := by
    apply L.tot_ext
    intro p q h
    exact map_add (φ.f p q) _ _
  map_smul' r _ := by
    apply L.tot_ext
    intro p q h
    exact map_smul (φ.f p q) r _

@[simp]
theorem mapTot_apply (φ : Hom K L) (n p q : ℕ) (h : p + q = n) (x : K.Tot n) :
    φ.mapTot n x p q h = φ.f p q (x p q h) :=
  rfl

/-- `mapTot` commutes with the total differential `dTot`. -/
theorem mapTot_comm_dTot (φ : Hom K L) (n : ℕ) (x : K.Tot n) :
    φ.mapTot (n + 1) (K.dTot n x) = L.dTot n (φ.mapTot n x) := by
  apply L.tot_ext
  intro p q h
  match p, q with
  | 0, 0 => omega
  | 0, q + 1 =>
    simp only [mapTot_apply, FirstQuadDoubleComplex.dTot_zero_succ, φ.comm_dV]
  | p + 1, 0 =>
    simp only [mapTot_apply, FirstQuadDoubleComplex.dTot_succ_zero, φ.comm_dH]
  | p + 1, q + 1 =>
    simp only [mapTot_apply, FirstQuadDoubleComplex.dTot_succ_succ, map_add, φ.comm_dH, φ.comm_dV]

/-- `mapTot` sends total cocycles to total cocycles. -/
theorem mapTot_dTot_eq_zero (φ : Hom K L) {n : ℕ} {z : K.Tot n} (hz : K.dTot n z = 0) :
    L.dTot n (φ.mapTot n z) = 0 := by
  rw [← φ.mapTot_comm_dTot, hz, map_zero]

/-- Induced map on total cohomology `mapHTot : K.HTot n →ₗ[R] L.HTot n`. -/
def mapHTot (φ : Hom K L) (n : ℕ) : K.HTot n →ₗ[R] L.HTot n :=
  Submodule.mapQ (K.BTotSub n) (L.BTotSub n)
    { toFun := fun z => ⟨φ.mapTot n z.val, φ.mapTot_dTot_eq_zero z.property⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    (by
      intro ⟨z, hz⟩ hB
      cases n with
      | zero =>
        have hz0 : z = 0 := (Submodule.mem_bot R).mp hB
        change φ.mapTot 0 z ∈ L.BTot 0
        rw [hz0, map_zero]
        exact Submodule.zero_mem _
      | succ m =>
        rcases hB with ⟨w, rfl⟩
        exact ⟨φ.mapTot m w, (φ.mapTot_comm_dTot m w).symm⟩)

@[simp]
theorem mapHTot_HTotMk (φ : Hom K L) (n : ℕ) (z : K.Tot n) (hz : K.dTot n z = 0) :
    φ.mapHTot n (K.HTotMk n z hz) = L.HTotMk n (φ.mapTot n z) (φ.mapTot_dTot_eq_zero hz) :=
  rfl

/-- `mapHTot` preserves the identity morphism. -/
theorem mapHTot_id (K : FirstQuadDoubleComplex.{u} R) (n : ℕ) (ξ : K.HTot n) :
    (Hom.id K).mapHTot n ξ = ξ := by
  obtain ⟨z, hz, rfl⟩ := K.HTot_exists_rep ξ
  rfl

/-- `mapHTot` preserves composition of morphisms. -/
theorem mapHTot_comp {K₁ K₂ K₃ : FirstQuadDoubleComplex.{u} R}
    (ψ : Hom K₂ K₃) (φ : Hom K₁ K₂) (n : ℕ) (ξ : K₁.HTot n) :
    (ψ.comp φ).mapHTot n ξ = ψ.mapHTot n (φ.mapHTot n ξ) := by
  obtain ⟨z, hz, rfl⟩ := K₁.HTot_exists_rep ξ
  rfl

/-- `φ.f` sends vertical cocycles to vertical cocycles. -/
theorem map_dV_eq_zero (φ : Hom K L) {p q : ℕ} {x : K.obj p q} (hx : K.dV p q x = 0) :
    L.dV p q (φ.f p q x) = 0 := by
  rw [← φ.comm_dV, hx, map_zero]

/-- `φ.f` sends vertical coboundaries to vertical coboundaries. -/
theorem map_mem_B1 (φ : Hom K L) {p q : ℕ} {x : K.obj p q} (hx : x ∈ K.B1 p q) :
    φ.f p q x ∈ L.B1 p q := by
  cases q with
  | zero =>
    rw [FirstQuadDoubleComplex.B1, Submodule.mem_bot] at hx
    rw [hx, map_zero]
    exact Submodule.zero_mem _
  | succ q' =>
    rcases hx with ⟨y, rfl⟩
    exact ⟨φ.f p q' y, (φ.comm_dV p q' y).symm⟩

/-- Induced map on the `E₁` page: `mapE1 : K.E1 p q →ₗ[R] L.E1 p q`. -/
def mapE1 (φ : Hom K L) (p q : ℕ) : K.E1 p q →ₗ[R] L.E1 p q :=
  Submodule.mapQ (K.B1Sub p q) (L.B1Sub p q)
    { toFun := fun x => ⟨φ.f p q x.val, φ.map_dV_eq_zero x.property⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    (fun _ hx => φ.map_mem_B1 hx)

@[simp]
theorem mapE1_E1Mk (φ : Hom K L) (p q : ℕ) (x : K.obj p q) (hx : K.dV p q x = 0) :
    φ.mapE1 p q (K.E1Mk p q x hx) = L.E1Mk p q (φ.f p q x) (φ.map_dV_eq_zero hx) :=
  rfl

/-- `mapE1` commutes with the horizontal differential `d1`. -/
theorem mapE1_comm_d1 (φ : Hom K L) (p q : ℕ) (ξ : K.E1 p q) :
    φ.mapE1 (p + 1) q (K.d1 p q ξ) = L.d1 p q (φ.mapE1 p q ξ) := by
  obtain ⟨x, hx, rfl⟩ := K.E1_exists_rep ξ
  simp only [FirstQuadDoubleComplex.d1_E1Mk, mapE1_E1Mk]
  exact L.E1Mk_congr _ _ (φ.comm_dH p q x)

/-- `mapE1` preserves the identity morphism. -/
theorem mapE1_id (K : FirstQuadDoubleComplex.{u} R) (p q : ℕ) (ξ : K.E1 p q) :
    (Hom.id K).mapE1 p q ξ = ξ := by
  obtain ⟨x, hx, rfl⟩ := K.E1_exists_rep ξ
  rfl

/-- `mapE1` preserves composition of morphisms. -/
theorem mapE1_comp {K₁ K₂ K₃ : FirstQuadDoubleComplex.{u} R}
    (ψ : Hom K₂ K₃) (φ : Hom K₁ K₂) (p q : ℕ) (ξ : K₁.E1 p q) :
    (ψ.comp φ).mapE1 p q ξ = ψ.mapE1 p q (φ.mapE1 p q ξ) := by
  obtain ⟨x, hx, rfl⟩ := K₁.E1_exists_rep ξ
  rfl

/-- `mapE1` sends `d₁`-cocycles to `d₁`-cocycles. -/
theorem mapE1_d1_eq_zero (φ : Hom K L) {p q : ℕ} {η : K.E1 p q} (hη : K.d1 p q η = 0) :
    L.d1 p q (φ.mapE1 p q η) = 0 := by
  rw [← φ.mapE1_comm_d1, hη, map_zero]

/-- Induced map on the `E₂` page: `mapE2 : K.E2 p q →ₗ[R] L.E2 p q`. -/
def mapE2 (φ : Hom K L) (p q : ℕ) : K.E2 p q →ₗ[R] L.E2 p q :=
  Submodule.mapQ (K.B2Sub p q) (L.B2Sub p q)
    { toFun := fun η => ⟨φ.mapE1 p q η.val, φ.mapE1_d1_eq_zero η.property⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    (by
      intro ⟨η, hη⟩ hB
      cases p with
      | zero =>
        have h0 : η = 0 := (Submodule.mem_bot R).mp hB
        change φ.mapE1 0 q η ∈ L.B2 0 q
        rw [h0, map_zero]
        exact Submodule.zero_mem _
      | succ p' =>
        rcases hB with ⟨ζ, rfl⟩
        exact ⟨φ.mapE1 p' q ζ, (φ.mapE1_comm_d1 p' q ζ).symm⟩)

@[simp]
theorem mapE2_E2Mk (φ : Hom K L) (p q : ℕ) (η : K.E1 p q) (hη : K.d1 p q η = 0) :
    φ.mapE2 p q (K.E2Mk p q η hη) = L.E2Mk p q (φ.mapE1 p q η) (φ.mapE1_d1_eq_zero hη) :=
  rfl

/-- `mapE2` preserves the identity morphism. -/
theorem mapE2_id (K : FirstQuadDoubleComplex.{u} R) (p q : ℕ) (ξ : K.E2 p q) :
    (Hom.id K).mapE2 p q ξ = ξ := by
  obtain ⟨x, hx, hdH, rfl⟩ := K.E2_exists_rep ξ
  rfl

/-- `mapE2` preserves composition of morphisms. -/
theorem mapE2_comp {K₁ K₂ K₃ : FirstQuadDoubleComplex.{u} R}
    (ψ : Hom K₂ K₃) (φ : Hom K₁ K₂) (p q : ℕ) (ξ : K₁.E2 p q) :
    (ψ.comp φ).mapE2 p q ξ = ψ.mapE2 p q (φ.mapE2 p q ξ) := by
  obtain ⟨x, hx, hdH, rfl⟩ := K₁.E2_exists_rep ξ
  rfl

/-- Naturality of `edgeFromE2` for every horizontal degree `p : ℕ`. -/
theorem mapHTot_comp_edgeFromE2 (φ : Hom K L) {q₀ : ℕ}
    (hvK : K.VerticalVanishBelow q₀) (hvL : L.VerticalVanishBelow q₀) (p : ℕ)
    (ξ : K.E2 p q₀) :
    φ.mapHTot (q₀ + p) (K.edgeFromE2 hvK p ξ) = L.edgeFromE2 hvL p (φ.mapE2 p q₀ ξ) := by
  obtain ⟨a, ha, hdH, rfl⟩ := K.E2_exists_rep ξ
  obtain ⟨z, hz, hvan, hat⟩ := K.exists_cocycle_lift hvK p a ha hdH
  have hK := K.edgeFromE2_eq_HTotMk hvK (p := p) z hz hvan
  have heqK := K.E2Mk_corner_eq z hz hvan a ha hdH hat
  rw [← heqK, hK, mapHTot_HTotMk]
  have hzL : L.dTot (q₀ + p) (φ.mapTot (q₀ + p) z) = 0 := φ.mapTot_dTot_eq_zero hz
  have hvanL : ∀ p' q' h, p' < p → φ.mapTot (q₀ + p) z p' q' h = 0 := by
    intro p' q' h hp'
    simp only [mapTot_apply, hvan p' q' h hp', map_zero]
  have hL := L.edgeFromE2_eq_HTotMk hvL (p := p) (φ.mapTot (q₀ + p) z) hzL hvanL
  rw [← hL]
  congr 1

/-- Naturality of the top-edge projection `edgeToE2Zero n`. -/
theorem mapE2_comp_edgeToE2Zero (φ : Hom K L) (n : ℕ) (ξ : K.HTot n) :
    φ.mapE2 0 n (K.edgeToE2Zero n ξ) = L.edgeToE2Zero n (φ.mapHTot n ξ) := by
  obtain ⟨z, hz, rfl⟩ := K.HTot_exists_rep ξ
  rfl

/-- Naturality of the bottom edge isomorphism `edgeIsoBottom`. -/
theorem natural_edgeIsoBottom (φ : Hom K L) {q₀ : ℕ}
    (hvK : K.VerticalVanishBelow q₀) (hvL : L.VerticalVanishBelow q₀) (ξ : K.E2 0 q₀) :
    φ.mapHTot q₀ (K.edgeIsoBottom hvK ξ) = L.edgeIsoBottom hvL (φ.mapE2 0 q₀ ξ) :=
  φ.mapHTot_comp_edgeFromE2 hvK hvL 0 ξ

/-- Naturality of `edgeMap1`. -/
theorem natural_edgeMap1 (φ : Hom K L) {q₀ : ℕ}
    (hvK : K.VerticalVanishBelow q₀) (hvL : L.VerticalVanishBelow q₀) (ξ : K.E2 1 q₀) :
    φ.mapHTot (q₀ + 1) (K.edgeMap1 hvK ξ) = L.edgeMap1 hvL (φ.mapE2 1 q₀ ξ) :=
  φ.mapHTot_comp_edgeFromE2 hvK hvL 1 ξ

/-- Naturality of `edgeMap2`. -/
theorem natural_edgeMap2 (φ : Hom K L) (q₀ : ℕ) (ξ : K.HTot (q₀ + 1)) :
    φ.mapE2 0 (q₀ + 1) (K.edgeMap2 q₀ ξ) = L.edgeMap2 q₀ (φ.mapHTot (q₀ + 1) ξ) :=
  φ.mapE2_comp_edgeToE2Zero (q₀ + 1) ξ

/-- Naturality of the transgression `d2Differential`. -/
theorem natural_d2Differential (φ : Hom K L) (q₀ : ℕ) (ξ : K.E2 0 (q₀ + 1)) :
    φ.mapE2 2 q₀ (K.d2Differential q₀ ξ) = L.d2Differential q₀ (φ.mapE2 0 (q₀ + 1) ξ) := by
  obtain ⟨a, ha, b, hab, rfl⟩ := K.exists_d2_pair q₀ ξ
  have hd1K : K.d1 0 (q₀ + 1) (K.E1Mk 0 (q₀ + 1) a ha) = 0 :=
    (K.d1_E1Mk_eq_zero_iff a ha).mpr
      ⟨-b, by rw [map_neg]; exact (add_eq_zero_iff_eq_neg.mp hab).symm⟩
  rw [K.d2Differential_eq a ha b hab hd1K]
  have habL : L.dH 0 (q₀ + 1) (φ.f 0 (q₀ + 1) a) + L.dV 1 q₀ (φ.f 1 q₀ b) = 0 := by
    rw [← φ.comm_dH, ← φ.comm_dV, ← map_add, hab, map_zero]
  have hd1L : L.d1 0 (q₀ + 1) (L.E1Mk 0 (q₀ + 1) (φ.f 0 (q₀ + 1) a) (φ.map_dV_eq_zero ha)) = 0 :=
    (L.d1_E1Mk_eq_zero_iff _ _).mpr
      ⟨-φ.f 1 q₀ b, by rw [map_neg]; exact (add_eq_zero_iff_eq_neg.mp habL).symm⟩
  have hL : φ.mapE2 0 (q₀ + 1) (K.E2Mk 0 (q₀ + 1) (K.E1Mk 0 (q₀ + 1) a ha) hd1K) =
      L.E2Mk 0 (q₀ + 1) (L.E1Mk 0 (q₀ + 1) (φ.f 0 (q₀ + 1) a) (φ.map_dV_eq_zero ha)) hd1L := rfl
  rw [hL, L.d2Differential_eq (φ.f 0 (q₀ + 1) a) (φ.map_dV_eq_zero ha) (φ.f 1 q₀ b) habL hd1L]
  exact L.E2Mk_congr _ _ (L.E1Mk_congr _ _ (φ.comm_dH 1 q₀ b))

/-- Naturality of `edgeMap3`. -/
theorem natural_edgeMap3 (φ : Hom K L) {q₀ : ℕ}
    (hvK : K.VerticalVanishBelow q₀) (hvL : L.VerticalVanishBelow q₀) (ξ : K.E2 2 q₀) :
    φ.mapHTot (q₀ + 2) (K.edgeMap3 hvK ξ) = L.edgeMap3 hvL (φ.mapE2 2 q₀ ξ) :=
  φ.mapHTot_comp_edgeFromE2 hvK hvL 2 ξ

end Hom

/-! ### 7. Concrete Instantiations and Sanity Checks -/

section ConcreteExamples

variable (R : Type u) [CommRing R]

/-- Support predicate for the staircase double complex at vertical shift `q₀`: nonzero precisely
at `(0, q₀ + 1)`, `(1, q₀ + 1)`, `(1, q₀)`, and `(2, q₀)`. -/
def staircaseSupport (q₀ p q : ℕ) : Prop :=
  (p = 0 ∧ q = q₀ + 1) ∨ (p = 1 ∧ q = q₀ + 1) ∨ (p = 1 ∧ q = q₀) ∨ (p = 2 ∧ q = q₀)

instance instDecidableStaircaseSupport (q₀ p q : ℕ) : Decidable (staircaseSupport q₀ p q) := by
  unfold staircaseSupport
  infer_instance

/-- Underlying `R`-submodule of `R` at bidegree `(p, q)` in the staircase double complex. -/
def staircaseSub (q₀ p q : ℕ) : Submodule R R :=
  if staircaseSupport q₀ p q then ⊤ else ⊥

/-- Helper linear map between two submodules of `R` (either `⊤` or `⊥`) multiplying by `c : R`
when the target is `⊤` and `0` otherwise. -/
def staircaseMap (q₀ p q p' q' : ℕ) (c : R) :
    staircaseSub R q₀ p q →ₗ[R] staircaseSub R q₀ p' q' where
  toFun x :=
    if h : staircaseSupport q₀ p' q' then
      ⟨c * x.val, by simp [staircaseSub, h]⟩
    else 0
  map_add' x y := by
    by_cases h : staircaseSupport q₀ p' q'
    · simp [h, mul_add]
    · simp [h]
  map_smul' r x := by
    by_cases h : staircaseSupport q₀ p' q'
    · ext
      simp [h]
      ring
    · simp [h]

@[simp]
theorem staircaseMap_val (q₀ p q p' q' : ℕ) (c : R) (x : staircaseSub R q₀ p q)
    (h : staircaseSupport q₀ p' q') :
    (staircaseMap R q₀ p q p' q' c x).val = c * x.val := by
  simp only [staircaseMap, LinearMap.coe_mk, AddHom.coe_mk, h, ↓reduceDIte]

/-- The **staircase double complex** at shift `q₀`:
`R —(1)→ R` in row `q₀ + 1` (columns `0 → 1`), `R —(-1)→ R` vertically in column `1`
(rows `q₀ → q₀ + 1`), and `R —(1)→ R` in row `q₀` (columns `1 → 2`).
This witnesses a nontrivial transgression `d2Differential q₀ : E2 0 (q₀ + 1) →ₗ[R] E2 2 q₀`
at every shift `q₀ : ℕ`. -/
def staircaseComplex (q₀ : ℕ) : FirstQuadDoubleComplex.{u} R where
  obj p q := staircaseSub R q₀ p q
  dH p q :=
    if (p = 0 ∧ q = q₀ + 1) ∨ (p = 1 ∧ q = q₀) then
      staircaseMap R q₀ p q (p + 1) q 1
    else 0
  dV p q :=
    if p = 1 ∧ q = q₀ then
      staircaseMap R q₀ p q p (q + 1) (-1)
    else 0
  dH_comp_dH p q x := by
    by_cases h1 : (p = 0 ∧ q = q₀ + 1) ∨ (p = 1 ∧ q = q₀)
    · have h2 : ¬((p + 1 = 0 ∧ q = q₀ + 1) ∨ (p + 1 = 1 ∧ q = q₀)) := by omega
      simp only [h2, ↓reduceIte, LinearMap.zero_apply]
    · simp only [h1, ↓reduceIte, LinearMap.zero_apply, map_zero]
  dV_comp_dV p q x := by
    by_cases h1 : p = 1 ∧ q = q₀
    · have h2 : ¬(p = 1 ∧ q + 1 = q₀) := by omega
      simp only [h2, ↓reduceIte, LinearMap.zero_apply]
    · simp only [h1, ↓reduceIte, LinearMap.zero_apply, map_zero]
  dH_dV_anticomm p q x := by
    split_ifs <;> first | omega | simp only [LinearMap.zero_apply, map_zero, add_zero]

/-- The staircase complex satisfies `VerticalVanishBelow q₀`. -/
theorem staircaseComplex_verticalVanishBelow (q₀ : ℕ) :
    (staircaseComplex R q₀).VerticalVanishBelow q₀ := by
  intro p q hq
  refine subsingleton_iff_forall_eq 0 |>.mpr fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := (staircaseComplex R q₀).E1_exists_rep ξ
  have hns : ¬staircaseSupport q₀ p q := by
    unfold staircaseSupport
    omega
  have hx0 : x = 0 := by
    have hmem := x.property
    simp only [staircaseSub, hns, ↓reduceIte, Submodule.mem_bot] at hmem
    exact Subtype.ext hmem
  subst hx0
  rfl

/-- In `staircaseComplex R q₀`, the transgression `d2Differential q₀` sends the generator `[1]`
of `E2 0 (q₀ + 1)` to the generator `[1]` of `E2 2 q₀`; in particular, whenever `Nontrivial R`,
`d2Differential q₀ ≠ 0`. -/
theorem staircaseComplex_d2_nontrivial [Nontrivial R] (q₀ : ℕ) :
    (staircaseComplex R q₀).d2Differential q₀ ≠ 0 := by
  let a : (staircaseComplex R q₀).obj 0 (q₀ + 1) :=
    ⟨1, by simp [staircaseSub, staircaseSupport]⟩
  let b : (staircaseComplex R q₀).obj 1 q₀ :=
    ⟨1, by simp [staircaseSub, staircaseSupport]⟩
  have ha : (staircaseComplex R q₀).dV 0 (q₀ + 1) a = 0 := by
    have h : ¬(0 = 1 ∧ q₀ + 1 = q₀) := by omega
    change (if 0 = 1 ∧ q₀ + 1 = q₀ then staircaseMap R q₀ 0 (q₀ + 1) 0 (q₀ + 2) (-1) else 0) a = 0
    simp only [h, ↓reduceIte]
    rfl
  have hab : (staircaseComplex R q₀).dH 0 (q₀ + 1) a +
      (staircaseComplex R q₀).dV 1 q₀ b = 0 := by
    apply Subtype.ext
    have hsup : staircaseSupport q₀ 1 (q₀ + 1) := Or.inr (Or.inl ⟨rfl, rfl⟩)
    change ((staircaseComplex R q₀).dH 0 (q₀ + 1) a).val +
      ((staircaseComplex R q₀).dV 1 q₀ b).val = 0
    have hH : ((staircaseComplex R q₀).dH 0 (q₀ + 1) a).val = 1 * a.val := by
      change ((if (0 = 0 ∧ q₀ + 1 = q₀ + 1) ∨ (0 = 1 ∧ q₀ + 1 = q₀) then
        staircaseMap R q₀ 0 (q₀ + 1) 1 (q₀ + 1) 1 else 0) a).val = 1 * a.val
      simp only [true_and, true_or, ↓reduceIte]
      exact staircaseMap_val R q₀ 0 (q₀ + 1) 1 (q₀ + 1) 1 a hsup
    have hV : ((staircaseComplex R q₀).dV 1 q₀ b).val = (-1) * b.val := by
      change ((if 1 = 1 ∧ q₀ = q₀ then
        staircaseMap R q₀ 1 q₀ 1 (q₀ + 1) (-1) else 0) b).val = (-1) * b.val
      simp only [and_self, ↓reduceIte]
      exact staircaseMap_val R q₀ 1 q₀ 1 (q₀ + 1) (-1) b hsup
    rw [hH, hV]
    change (1 : R) * 1 + (-1 : R) * 1 = 0
    ring
  have hd1a : (staircaseComplex R q₀).d1 0 (q₀ + 1)
      ((staircaseComplex R q₀).E1Mk 0 (q₀ + 1) a ha) = 0 := by
    rw [FirstQuadDoubleComplex.d1_E1Mk, FirstQuadDoubleComplex.E1Mk_eq_zero_iff]
    refine ⟨-b, ?_⟩
    rw [map_neg]
    exact (add_eq_zero_iff_eq_neg.mp hab).symm
  intro hzero
  have heval : (staircaseComplex R q₀).d2Differential q₀
      ((staircaseComplex R q₀).E2Mk 0 (q₀ + 1)
        ((staircaseComplex R q₀).E1Mk 0 (q₀ + 1) a ha) hd1a) = 0 := by
    rw [hzero, LinearMap.zero_apply]
  rw [FirstQuadDoubleComplex.d2Differential_eq _ a ha b hab hd1a,
    FirstQuadDoubleComplex.E2Mk_eq_zero_iff] at heval
  rcases heval with ⟨η, hη⟩
  obtain ⟨v, hv_dV, rfl⟩ := (staircaseComplex R q₀).E1_exists_rep η
  have hv0 : v = 0 := by
    have h1 : ((staircaseComplex R q₀).dV 1 q₀ v).val = 0 := congrArg Subtype.val hv_dV
    have hsup : staircaseSupport q₀ 1 (q₀ + 1) := Or.inr (Or.inl ⟨rfl, rfl⟩)
    have hV : ((staircaseComplex R q₀).dV 1 q₀ v).val = (-1) * v.val := by
      change ((if 1 = 1 ∧ q₀ = q₀ then
        staircaseMap R q₀ 1 q₀ 1 (q₀ + 1) (-1) else 0) v).val = (-1) * v.val
      simp only [and_self, ↓reduceIte]
      exact staircaseMap_val R q₀ 1 q₀ 1 (q₀ + 1) (-1) v hsup
    rw [hV, neg_one_mul, neg_eq_zero] at h1
    exact Subtype.ext h1
  subst hv0
  rw [FirstQuadDoubleComplex.d1_E1Mk, map_zero] at hη
  have hmem := (FirstQuadDoubleComplex.E1Mk_eq_zero_iff _ _ _).mp hη.symm
  have hc1 : ((staircaseComplex R q₀).dH 1 q₀ b).val = 1 := by
    have hsup : staircaseSupport q₀ 2 q₀ := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hH : ((staircaseComplex R q₀).dH 1 q₀ b).val = 1 * b.val := by
      change ((if (1 = 0 ∧ q₀ = q₀ + 1) ∨ (1 = 1 ∧ q₀ = q₀) then
        staircaseMap R q₀ 1 q₀ 2 q₀ 1 else 0) b).val = 1 * b.val
      simp only [and_self, or_true, ↓reduceIte]
      exact staircaseMap_val R q₀ 1 q₀ 2 q₀ 1 b hsup
    rw [hH]
    exact mul_one 1
  cases q₀ with
  | zero =>
    rw [FirstQuadDoubleComplex.B1, Submodule.mem_bot] at hmem
    have h10 : (1 : R) = 0 := by rw [← hc1, hmem]; rfl
    exact one_ne_zero h10
  | succ r =>
    rcases hmem with ⟨y, hy⟩
    have hy0 : (staircaseComplex R (r + 1)).dV 2 r y = 0 := by
      have h : ¬(2 = 1 ∧ r = r + 1) := by omega
      change (if 2 = 1 ∧ r = r + 1 then staircaseMap R (r + 1) 2 r 2 (r + 1) (-1) else 0) y = 0
      simp only [h, ↓reduceIte]
      rfl
    rw [hy0] at hy
    have h10 : (1 : R) = 0 := by rw [← hc1, ← hy]; rfl
    exact one_ne_zero h10

/-- A commuting `2 × 2` square double complex supported on `{0, 1} × {0, 1}` with identity
horizontal and vertical maps, converted to an anticommuting double complex via
`CommFirstQuadDoubleComplex.toAnticomm`. -/
def commSquareSub (p q : ℕ) : Submodule R R :=
  if p ≤ 1 ∧ q ≤ 1 then ⊤ else ⊥

/-- Helper identity map between submodules of `R` in the commuting `2 × 2` square. -/
def commSquareId (p q p' q' : ℕ) : commSquareSub R p q →ₗ[R] commSquareSub R p' q' where
  toFun x :=
    if h : p' ≤ 1 ∧ q' ≤ 1 then ⟨x.val, by simp [commSquareSub, h]⟩ else 0
  map_add' x y := by
    by_cases h : p' ≤ 1 ∧ q' ≤ 1 <;> simp [h]
  map_smul' r x := by
    by_cases h : p' ≤ 1 ∧ q' ≤ 1 <;> simp [h]

@[simp]
theorem commSquareId_val (p q p' q' : ℕ) (x : commSquareSub R p q) (h : p' ≤ 1 ∧ q' ≤ 1) :
    (commSquareId R p q p' q' x).val = x.val := by
  simp [commSquareId, h]

/-- A commuting first-quadrant `2 × 2` square double complex over `R`. -/
def commSquareComplex : CommFirstQuadDoubleComplex.{u} R where
  obj p q := commSquareSub R p q
  dH p q := if p = 0 ∧ q ≤ 1 then commSquareId R p q (p + 1) q else 0
  dV p q := if p ≤ 1 ∧ q = 0 then commSquareId R p q p (q + 1) else 0
  dH_comp_dH p q x := by
    have h : ¬(p + 1 = 0 ∧ q ≤ 1) := by omega
    simp only [h, ↓reduceIte, LinearMap.zero_apply]
  dV_comp_dV p q x := by
    have h : ¬(p ≤ 1 ∧ q + 1 = 0) := by omega
    simp only [h, ↓reduceIte, LinearMap.zero_apply]
  dH_dV_comm p q x := by
    split_ifs
    · apply Subtype.ext
      rw [commSquareId_val R p (q + 1) (p + 1) (q + 1) _ (by omega),
        commSquareId_val R p q p (q + 1) _ (by omega),
        commSquareId_val R (p + 1) q (p + 1) (q + 1) _ (by omega),
        commSquareId_val R p q (p + 1) q _ (by omega)]
    all_goals first | omega | rfl

/-- Sanity check: the anticommuting double complex `(commSquareComplex R).toAnticomm` has
completely acyclic vertical columns (`E1 p q = 0` for all `p, q`), hence `HTot n = 0` for every
`n : ℕ`. -/
theorem commSquareComplex_toAnticomm_htot_subsingleton (n : ℕ) :
    Subsingleton ((commSquareComplex R).toAnticomm.HTot n) := by
  have hv : (commSquareComplex R).toAnticomm.VerticalVanishBelow (n + 1) := by
    intro p q _
    refine subsingleton_iff_forall_eq 0 |>.mpr fun ξ => ?_
    obtain ⟨x, hx, rfl⟩ := (commSquareComplex R).toAnticomm.E1_exists_rep ξ
    rw [FirstQuadDoubleComplex.E1Mk_eq_zero_iff]
    by_cases hp : p ≤ 1
    · cases q with
      | zero =>
        rw [FirstQuadDoubleComplex.B1, Submodule.mem_bot]
        have h1 : ((commSquareComplex R).toAnticomm.dV p 0 x).val = 0 := congrArg Subtype.val hx
        have h1' : ((-1 : R) ^ p) * x.val = 0 := by
          have hV : ((commSquareComplex R).toAnticomm.dV p 0 x).val = ((-1 : R) ^ p) * x.val := by
            change (((-1 : R) ^ p) • (if p ≤ 1 ∧ 0 = 0 then
              commSquareId R p 0 p 1 else 0) x).val = ((-1 : R) ^ p) * x.val
            simp only [hp, and_self, ↓reduceIte]
            change ((-1 : R) ^ p) * (commSquareId R p 0 p 1 x).val = ((-1 : R) ^ p) * x.val
            rw [commSquareId_val R p 0 p 1 x ⟨hp, le_refl 1⟩]
          rw [← hV]
          exact h1
        have hunit : IsUnit ((-1 : R) ^ p) := isUnit_neg_one.pow p
        exact Subtype.ext (hunit.mul_right_eq_zero.mp h1')
      | succ q' =>
        cases q' with
        | zero =>
          let y : commSquareSub R p 0 := ((-1 : R) ^ p) • ⟨x.val, by simp [commSquareSub, hp]⟩
          refine ⟨y, ?_⟩
          apply Subtype.ext
          have hV : ((commSquareComplex R).toAnticomm.dV p 0 y).val = ((-1 : R) ^ p) * y.val := by
            change (((-1 : R) ^ p) • (if p ≤ 1 ∧ 0 = 0 then
              commSquareId R p 0 p 1 else 0) y).val = ((-1 : R) ^ p) * y.val
            simp only [hp, and_self, ↓reduceIte]
            change ((-1 : R) ^ p) * (commSquareId R p 0 p 1 y).val = ((-1 : R) ^ p) * y.val
            rw [commSquareId_val R p 0 p 1 y ⟨hp, le_refl 1⟩]
          rw [hV]
          change ((-1 : R) ^ p) * (((-1 : R) ^ p) * x.val) = x.val
          rw [← mul_assoc, ← sq, ← pow_mul, mul_comm p 2, pow_mul, neg_one_sq, one_pow, one_mul]
        | succ q'' =>
          have hns : ¬(p ≤ 1 ∧ q'' + 2 ≤ 1) := by omega
          have hx0 : x = 0 := by
            have hmem := x.property
            simp only [commSquareSub, hns, ↓reduceIte, Submodule.mem_bot] at hmem
            exact Subtype.ext hmem
          rw [hx0]
          exact Submodule.zero_mem _
    · have hns : ¬(p ≤ 1 ∧ q ≤ 1) := by omega
      have hx0 : x = 0 := by
        have hmem := x.property
        simp only [commSquareSub, hns, ↓reduceIte, Submodule.mem_bot] at hmem
        exact Subtype.ext hmem
      rw [hx0]
      exact Submodule.zero_mem _
  exact (commSquareComplex R).toAnticomm.tot_vanish_below_of_vertical_vanish hv (Nat.lt_succ_self n)

end ConcreteExamples

end DoubleComplex

end ExoticS4.DoubleComplexEdge
