module

public import ExoticS4.Lib.Annular.CurvedBeadMatrix
public import ExoticS4.Lib.Annular.WirePoint
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Curved bead matrix homotopy and all-order one-port non-lifting obstruction

This file formalizes components 4 and 5 of `blueprint/spikes/T-annular-defect.md`
(paper X, Lemma 7.4, lines 4399–4470, and the C9 first-jet / arbitrary-Artin-order
defect detection):

- **Curved bead matrix homotopy**: on curved cyclic bar chains of arbitrary bar length over any
  commutative `k`-algebra `A` with `[Invertible (2 : A)]`, we prove `portCocycle_dTot`
  (`T_{e,p} ∘ d_tot = 0`) and `homotopyH_dTot` (`H_e ∘ d_tot = ∑ p, w_p • T_{e,p}`).
- **One-port non-lifting obstruction**: for any augmented `k`-algebra `A` with nilpotent
  augmentation ideal (including `ArtinTrunc k N = k[X]/(X^N)` for every `N ≥ 2` and every jet
  order `s < N`, as well as `wireDual k = DualNumber k` with `wireResidue k`), no curved cycle
  at nonzero one-port displacement `η` lifts a residue cycle with unit `T_{e,p₀}`-pairing
  (such as `[1_a[]]` or the explicit residue bead cycle `E_{00}[] - E_{10}[X_{p₀} E_{00}]`).
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace ExoticS4.Gl2.Annular

open CategoryTheory Equiv

/-! ### Part 4d: Curved cyclic bar complex and all-order trace homotopy -/

section CurvedHomotopy

variable {R k A : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  [CommRing A] [Algebra k A] {P : Pigments R}
  {m : ℕ} {r : Matching m} {w : Fin (2 * m) → A}
  {ι : Type} [Fintype ι] [DecidableEq ι] {hT : Transcendental k P.teeVal}
  (F : CurvedBeadFamily hT r w ι)

/-- A homogeneous matrix arrow in the curved bead category. -/
structure HomogMat (a b : Matching m) where
  /-- Parity (`false` = even, `true` = odd). -/
  parity : Bool
  /-- Underlying matrix of scalar-extended `Arc₀` morphisms. -/
  val : BeadMat A ι (Matching.toArc P k r a) (Matching.toArc P k r b)
  /-- Homogeneity proof. -/
  homog : IsHomog F.par parity val

namespace HomogMat

variable {F}

/-- Composition of homogeneous matrices. -/
def comp {a b c : Matching m} (g : HomogMat F b c) (f : HomogMat F a b) : HomogMat F a c where
  parity := xor f.parity g.parity
  val := matComp g.val f.val
  homog := isHomog_matComp g.homog f.homog

/-- Internal curved differential `[B, f] = B_b ∘ f - (-1)^{|f|} f ∘ B_a`. -/
def dInt {a b : Matching m} (f : HomogMat F a b) : HomogMat F a b where
  parity := !f.parity
  val := matComp (F.diff b) f.val - paritySign f.parity (matComp f.val (F.diff a))
  homog := by
    have h1 : IsHomog F.par (!f.parity) (matComp (F.diff b) f.val) := by
      simpa [Bool.xor_true] using isHomog_matComp (F.diff_odd b) f.homog
    have h2 : IsHomog F.par (!f.parity) (paritySign f.parity (matComp f.val (F.diff a))) := by
      have h2' := isHomog_matComp f.homog (F.diff_odd a)
      simpa [Bool.true_xor] using isHomog_paritySign (q := f.parity) h2'
    exact isHomog_sub h1 h2

/-- The internal curved differential squares to zero on every homogeneous matrix. -/
theorem dInt_dInt_val {a b : Matching m} (f : HomogMat F a b) :
    (dInt (dInt f)).val = 0 := by
  have h1 : matComp (F.diff b) (matComp (F.diff b) f.val) =
      matComp (matDiag (portPotential (P := P) (k := k) r w b)) f.val := by
    rw [← matComp_assoc, F.diff_sq b]
  have h2 : matComp (matComp f.val (F.diff a)) (F.diff a) =
      matComp f.val (matDiag (portPotential (P := P) (k := k) r w a)) := by
    rw [matComp_assoc, F.diff_sq a]
  have hnat : matComp (matDiag (portPotential (P := P) (k := k) r w b)) f.val =
      matComp f.val (matDiag (portPotential (P := P) (k := k) r w a)) := by
    ext i j
    rw [matComp_matDiag_left, matComp_matDiag_right]
    exact (portPotential_natural r w a b (f.val i j)).symm
  cases hp : f.parity
  · simp only [dInt, hp, Bool.not_false, paritySign_false, paritySign_true, sub_neg_eq_add,
      matComp_sub_right, matComp_sub_left, matComp_assoc]
    rw [← matComp_assoc (F.diff b) (F.diff b), F.diff_sq b, F.diff_sq a, hnat]
    abel
  · simp only [dInt, hp, Bool.not_true, paritySign_false, paritySign_true, sub_neg_eq_add,
      matComp_add_right, matComp_add_left, matComp_assoc]
    rw [← matComp_assoc (F.diff b) (F.diff b), F.diff_sq b, F.diff_sq a, hnat]
    abel

/-- Graded supertrace kills every internal commutator `[B, f]`. -/
theorem supertrace_dInt (e : Matching.Evens m) {a : Matching m} (f : HomogMat F a a) :
    supertrace hT F.par e (Matching.toArc P k r a) (dInt f).val = 0 := by
  simp only [dInt, supertrace_sub, supertrace_paritySign]
  rw [supertrace_cyclic hT F.par e (F.diff_odd a) f.homog]
  cases f.parity <;> simp [koszulSign, paritySign]

end HomogMat

/-- A composable bar path of homogeneous curved bead matrices (of any length `n : ℕ`). -/
inductive CurvedPath : Matching m → Matching m → Type
  | nil (a : Matching m) : CurvedPath a a
  | cons {a b c : Matching m} (g : HomogMat F b c) (p : CurvedPath a b) : CurvedPath a c

namespace CurvedPath

variable {F}

/-- Bar length of a curved path. -/
def length : {a b : Matching m} → CurvedPath F a b → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ p => p.length + 1

/-- Total parity of the arrows in a curved path. -/
def parity : {a b : Matching m} → CurvedPath F a b → Bool
  | _, _, .nil _ => false
  | _, _, .cons g p => xor g.parity p.parity

end CurvedPath

/-- A cyclic bar word `f[g₁ | … | gₙ]` of arbitrary bar length `n : ℕ` in the curved bead bar. -/
structure CurvedWord where
  /-- Base matching. -/
  src : Matching m
  /-- End matching of the bar path. -/
  tgt : Matching m
  /-- Cyclic coefficient `f : tgt → src`. -/
  coeff : HomogMat F tgt src
  /-- Bar path `src → tgt`. -/
  path : CurvedPath F src tgt

/-- Free `A`-module of curved cyclic bar chains of all lengths. -/
abbrev CurvedChains := CurvedWord F →₀ A

/-- Prepend a bar letter `g` to an open path chain. -/
def prependPath {a b c : Matching m} (g : HomogMat F b c) :
    (CurvedPath F a b →₀ A) →ₗ[A] (CurvedPath F a c →₀ A) :=
  Finsupp.lmapDomain A A (CurvedPath.cons g)

/-- Internal differential on a curved bar path (with Koszul signs). -/
def dIntPath : {a b : Matching m} → CurvedPath F a b → (CurvedPath F a b →₀ A)
  | _, _, .nil _ => 0
  | _, _, .cons g p =>
      Finsupp.single (.cons g.dInt p) 1 +
        paritySign g.parity (prependPath F g (dIntPath p))

/-- Close an open path chain with a fixed cyclic coefficient `f`. -/
def closePath {a b : Matching m} (f : HomogMat F b a) :
    (CurvedPath F a b →₀ A) →ₗ[A] CurvedChains F :=
  Finsupp.lmapDomain A A (fun p => ⟨a, b, f, p⟩)

/-- Internal differential on a single curved cyclic word `f[p]`, with bar-length sign `(-1)^n`. -/
def dIntWord (w₀ : CurvedWord F) : CurvedChains F :=
  let raw := Finsupp.single ⟨w₀.src, w₀.tgt, w₀.coeff.dInt, w₀.path⟩ (1 : A) +
    paritySign w₀.coeff.parity (closePath F w₀.coeff (dIntPath F w₀.path))
  paritySign (decide (Odd w₀.path.length)) raw

/-- Adjacent internal bar faces on a path of length `≥ 2`. -/
def innerFaces : {a b : Matching m} → CurvedPath F a b → (CurvedPath F a b →₀ A)
  | _, _, .nil _ => 0
  | _, _, .cons _ (.nil _) => 0
  | _, _, .cons g₁ (.cons g₂ p) =>
      Finsupp.single (.cons (g₁.comp g₂) p) 1 - prependPath F g₁ (innerFaces (.cons g₂ p))

/-- Extract the last bar letter and the remaining prefix of a nonempty path `g :: p`. -/
def splitLastCons {a b : Matching m} (p : CurvedPath F a b) :
    ∀ {c : Matching m}, HomogMat F b c →
      Σ d : Matching m, CurvedPath F d c × HomogMat F a d :=
  CurvedPath.rec
    (motive := fun b _ => ∀ {c : Matching m}, HomogMat F b c →
      Σ d : Matching m, CurvedPath F d c × HomogMat F a d)
    (fun {c} g => ⟨c, .nil c, g⟩)
    (fun _ _ g₂ _ ih {_} g₁ =>
      let res := ih g₂
      ⟨res.1, .cons g₁ res.2.1, res.2.2⟩)
    p

/-- Hochschild cyclic bar boundary on a single curved cyclic word `f[p]`. -/
def bWord : CurvedWord F → CurvedChains F
  | ⟨_, _, _, .nil _⟩ => 0
  | ⟨a, b, f, .cons g (.nil _)⟩ =>
      Finsupp.single ⟨a, a, f.comp g, .nil a⟩ 1 -
        koszulSign f.parity g.parity (Finsupp.single ⟨b, b, g.comp f, .nil b⟩ 1)
  | ⟨a, b, f, .cons g₁ (.cons g₂ p)⟩ =>
      let first := Finsupp.single ⟨a, _, f.comp g₁, .cons g₂ p⟩ (1 : A)
      let middle := closePath F f (innerFaces F (.cons g₁ (.cons g₂ p)))
      let lastSplit := splitLastCons F (.cons g₂ p) g₁
      let lastSign := paritySign (decide (Odd ((CurvedPath.cons g₁ (.cons g₂ p)).length)))
        (koszulSign lastSplit.2.2.parity (xor f.parity lastSplit.2.1.parity)
          (Finsupp.single ⟨lastSplit.1, b, lastSplit.2.2.comp f, lastSplit.2.1⟩ (1 : A)))
      first - middle + lastSign

/-- Total differential `d_tot = d_int + b` on curved cyclic bar chains of all lengths. -/
def dTot : CurvedChains F →ₗ[A] CurvedChains F :=
  Finsupp.lsum A fun w₀ => LinearMap.toSpanSingleton A (CurvedChains F) (dIntWord F w₀ + bWord F w₀)

@[simp] theorem dTot_single (w₀ : CurvedWord F) (c : A) :
    dTot F (Finsupp.single w₀ c) = c • (dIntWord F w₀ + bWord F w₀) :=
  Finsupp.lsum_single A _ w₀ c

/-- Length-zero and length-one homotopy functional `H_e` of `T-annular-defect.md`:
`H_0(f) = str_e(E(B) f)`, `H_1(f[g]) = -str_e(f E(g))`, `H_{≥ 2} = 0`. -/
def homotopyWordVal [Invertible (2 : A)] (e : Matching.Evens m) : CurvedWord F → A
  | ⟨a, _, f, .nil _⟩ =>
      supertrace hT F.par e (Matching.toArc P k r a) (matComp (eulerMat hT (F.diff a)) f.val)
  | ⟨a, _, f, .cons g (.nil _)⟩ =>
      -supertrace hT F.par e (Matching.toArc P k r a) (matComp f.val (eulerMat hT g.val))
  | _ => 0

/-- Linear extension of `homotopyWordVal` to all curved cyclic bar chains. -/
def homotopyH [Invertible (2 : A)] (e : Matching.Evens m) : CurvedChains F →ₗ[A] A :=
  Finsupp.linearCombination A (homotopyWordVal F e)

@[simp] theorem homotopyH_single [Invertible (2 : A)] (e : Matching.Evens m)
    (w₀ : CurvedWord F) (c : A) :
    homotopyH F e (Finsupp.single w₀ c) = c * homotopyWordVal F e w₀ := by
  simp [homotopyH]

/-- The port cocycle `T_{e,p}(f[]) = str_e(ε_p X_p f)` in length `0`, and `0` in length `≥ 1`. -/
def portCocycleWordVal (e : Matching.Evens m) (p : Fin (2 * m)) : CurvedWord F → A
  | ⟨a, _, f, .nil _⟩ =>
      supertrace hT F.par e (Matching.toArc P k r a)
        (matComp (matDiag ((portSign p • (1 : A)) ⊗ₜ[k] portDot (P := P) (k := k) r a p)) f.val)
  | _ => 0

/-- Linear extension of `portCocycleWordVal` to all curved cyclic bar chains. -/
def portCocycle (e : Matching.Evens m) (p : Fin (2 * m)) : CurvedChains F →ₗ[A] A :=
  Finsupp.linearCombination A (portCocycleWordVal F e p)

@[simp] theorem portCocycle_single (e : Matching.Evens m) (p : Fin (2 * m))
    (w₀ : CurvedWord F) (c : A) :
    portCocycle F e p (Finsupp.single w₀ c) = c * portCocycleWordVal F e p w₀ := by
  simp [portCocycle]

private theorem homotopyH_paritySign [Invertible (2 : A)] (e : Matching.Evens m)
    (p : Bool) (z : CurvedChains F) :
    homotopyH F e (paritySign p z) = paritySign p (homotopyH F e z) := by
  cases p <;> simp [paritySign]

private theorem homotopyH_koszulSign [Invertible (2 : A)] (e : Matching.Evens m)
    (p q : Bool) (z : CurvedChains F) :
    homotopyH F e (koszulSign p q z) = koszulSign p q (homotopyH F e z) := by
  cases p <;> cases q <;> simp [koszulSign]

private theorem portCocycle_paritySign (e : Matching.Evens m) (p : Fin (2 * m))
    (c : Bool) (z : CurvedChains F) :
    portCocycle F e p (paritySign c z) = paritySign c (portCocycle F e p z) := by
  cases c <;> simp [paritySign]

private theorem portCocycle_koszulSign (e : Matching.Evens m) (p : Fin (2 * m))
    (c d : Bool) (z : CurvedChains F) :
    portCocycle F e p (koszulSign c d z) = koszulSign c d (portCocycle F e p z) := by
  cases c <;> cases d <;> simp [koszulSign]

private theorem linearCombination_dIntPath_eq_zero {a b : Matching m}
    (p : CurvedPath F a b) (φ : CurvedPath F a b → A)
    (hφ : ∀ q : CurvedPath F a b, q.length = p.length → φ q = 0) :
    Finsupp.linearCombination A φ (dIntPath F p) = 0 := by
  induction p with
  | nil => simp [dIntPath]
  | cons g p ih =>
    simp only [dIntPath, map_add, Finsupp.linearCombination_single, one_smul]
    have h1 : φ (.cons g.dInt p) = 0 := hφ _ (by simp [CurvedPath.length])
    have h2 : Finsupp.linearCombination A φ (paritySign g.parity (prependPath F g (dIntPath F p))) =
        paritySign g.parity
          (Finsupp.linearCombination A (φ ∘ CurvedPath.cons g) (dIntPath F p)) := by
      cases g.parity
      · simp only [paritySign_false, prependPath, ← LinearMap.comp_apply,
          Finsupp.linearCombination_comp_lmapDomain]
      · simp only [paritySign_true, map_neg, prependPath, ← LinearMap.comp_apply,
          Finsupp.linearCombination_comp_lmapDomain]
    rw [h1, zero_add, h2,
      ih (φ ∘ CurvedPath.cons g) fun q hq => hφ _ (by simp [CurvedPath.length, hq]),
      paritySign_zero]

private theorem linearCombination_innerFaces_eq_zero {a b : Matching m}
    (p : CurvedPath F a b) (φ : CurvedPath F a b → A)
    (hφ : ∀ q : CurvedPath F a b, q.length = p.length - 1 → φ q = 0) :
    Finsupp.linearCombination A φ (innerFaces F p) = 0 := by
  induction p with
  | nil => simp [innerFaces]
  | cons g p ih =>
    cases p with
    | nil => simp [innerFaces]
    | cons g₂ p₂ =>
      simp only [innerFaces, map_sub, Finsupp.linearCombination_single, one_smul]
      have h1 : φ (.cons (g.comp g₂) p₂) = 0 := hφ _ (by simp [CurvedPath.length])
      have h2 : Finsupp.linearCombination A φ (prependPath F g (innerFaces F (.cons g₂ p₂))) =
          Finsupp.linearCombination A (φ ∘ CurvedPath.cons g) (innerFaces F (.cons g₂ p₂)) := by
        rw [← LinearMap.comp_apply, prependPath, Finsupp.linearCombination_comp_lmapDomain]
      rw [h1, zero_sub, neg_eq_zero, h2]
      exact ih (φ ∘ CurvedPath.cons g) fun q hq => hφ _ (by
        simp only [CurvedPath.length] at hq ⊢; omega)

private theorem splitLastCons_length {a b c : Matching m} (p : CurvedPath F a b)
    (g : HomogMat F b c) :
    (splitLastCons F p g).2.1.length = p.length := by
  induction p generalizing c with
  | nil =>
    change (CurvedPath.nil c).length = (CurvedPath.nil a).length
    simp [CurvedPath.length]
  | cons g₂ p₂ ih =>
    change (CurvedPath.cons g (splitLastCons F p₂ g₂).2.1).length =
      (CurvedPath.cons g₂ p₂).length
    simp [CurvedPath.length, ih g₂]

private theorem portCocycle_dTot_word (e : Matching.Evens m) (p : Fin (2 * m))
    (w₀ : CurvedWord F) :
    portCocycle F e p (dIntWord F w₀ + bWord F w₀) = 0 := by
  rcases w₀ with ⟨a, b, f, path⟩
  cases path with
  | nil =>
    simp only [dIntWord, dIntPath, bWord, CurvedPath.length, Nat.not_odd_zero, decide_false,
      paritySign_false, map_zero, paritySign_zero, add_zero, portCocycle_single, one_mul,
      portCocycleWordVal]
    let x := (portSign p • (1 : A)) ⊗ₜ[k] portDot (P := P) (k := k) r a p
    let fx : HomogMat F a a :=
      ⟨f.parity, matComp (matDiag x) f.val, by
        simpa [Bool.xor_false] using isHomog_matComp (isHomog_matDiag F.par x) f.homog⟩
    have hcomm : matComp (matDiag x) (f.dInt.val) = (fx.dInt).val := by
      have hcommB : matComp (matDiag x) (F.diff a) = matComp (F.diff a) (matDiag x) := by
        ext i j
        rw [matComp_matDiag_left, matComp_matDiag_right]
        have hx : x = (portSign p • (1 : A)) • portDotExt (P := P) (k := k) (A := A) r a p := by
          simp [x, portDotExt, TensorProduct.smul_tmul']
        simp only [hx, map_smul, LinearMap.smul_apply, portDotExt_natural]
      simp only [HomogMat.dInt, fx, matComp_sub_right]
      have hps : matComp (matDiag x) (paritySign f.parity (matComp f.val (F.diff a))) =
          paritySign f.parity (matComp (matDiag x) (matComp f.val (F.diff a))) := by
        cases f.parity <;> simp [paritySign, matComp_neg_right]
      rw [hps, ← matComp_assoc (matDiag x), hcommB, matComp_assoc (F.diff a),
        ← matComp_assoc (matDiag x)]
    change supertrace hT F.par e (Matching.toArc P k r a) (matComp (matDiag x) f.dInt.val) = 0
    rw [hcomm]
    exact HomogMat.supertrace_dInt e fx
  | cons g path' =>
    cases path' with
    | nil =>
      have hd : portCocycle F e p (dIntWord F ⟨a, b, f, .cons g (.nil a)⟩) = 0 := by
        simp only [dIntWord, dIntPath, CurvedPath.length, show Odd (1 : ℕ) by decide, decide_true,
          paritySign_true, map_zero, paritySign_zero, add_zero, closePath,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_neg, map_add,
          portCocycle_paritySign, portCocycle_single, one_mul, portCocycleWordVal, neg_zero]
      rw [map_add, hd, zero_add]
      simp only [bWord, map_sub, portCocycle_koszulSign, portCocycle_single, one_mul,
        portCocycleWordVal, HomogMat.comp]
      let xa := (portSign p • (1 : A)) ⊗ₜ[k] portDot (P := P) (k := k) r a p
      let xb := (portSign p • (1 : A)) ⊗ₜ[k] portDot (P := P) (k := k) r b p
      have hnat : matComp (matDiag xb) g.val = matComp g.val (matDiag xa) := by
        ext i j
        rw [matComp_matDiag_left, matComp_matDiag_right]
        have hxa : xa = (portSign p • (1 : A)) • portDotExt (P := P) (k := k) (A := A) r a p := by
          simp [xa, portDotExt, TensorProduct.smul_tmul']
        have hxb : xb = (portSign p • (1 : A)) • portDotExt (P := P) (k := k) (A := A) r b p := by
          simp [xb, portDotExt, TensorProduct.smul_tmul']
        simp only [hxa, hxb, map_smul, LinearMap.smul_apply, portDotExt_natural]
      have hhom : IsHomog F.par f.parity (matComp (matDiag xa) f.val) := by
        simpa [Bool.xor_false] using isHomog_matComp (isHomog_matDiag F.par xa) f.homog
      change supertrace hT F.par e (Matching.toArc P k r a)
          (matComp (matDiag xa) (matComp f.val g.val)) -
        koszulSign f.parity g.parity
          (supertrace hT F.par e (Matching.toArc P k r b)
            (matComp (matDiag xb) (matComp g.val f.val))) = 0
      rw [← matComp_assoc (matDiag xa), supertrace_cyclic hT F.par e hhom g.homog,
        ← matComp_assoc g.val, ← hnat, matComp_assoc (matDiag xb)]
      cases f.parity <;> cases g.parity <;> simp [koszulSign]
    | cons g₂ path'' =>
      have hd : portCocycle F e p (dIntWord F ⟨a, b, f, .cons g (.cons g₂ path'')⟩) = 0 := by
        rw [dIntWord, portCocycle_paritySign, map_add, portCocycle_single, one_mul]
        have h0 : portCocycleWordVal F e p ⟨a, b, f.dInt, .cons g (.cons g₂ path'')⟩ = 0 := rfl
        rw [h0, zero_add, portCocycle_paritySign]
        have h1 :
            portCocycle F e p (closePath F f (dIntPath F (.cons g (.cons g₂ path'')))) = 0 := by
          change Finsupp.linearCombination A (portCocycleWordVal F e p)
            (closePath F f (dIntPath F (.cons g (.cons g₂ path'')))) = 0
          rw [closePath, ← LinearMap.comp_apply, Finsupp.linearCombination_comp_lmapDomain]
          exact linearCombination_dIntPath_eq_zero F (.cons g (.cons g₂ path'')) _ fun q hq => by
            cases q with
            | nil => simp [CurvedPath.length] at hq
            | cons _ _ => rfl
        rw [h1, paritySign_zero, paritySign_zero]
      have hb : portCocycle F e p (bWord F ⟨a, b, f, .cons g (.cons g₂ path'')⟩) = 0 := by
        simp only [bWord, map_add, map_sub, portCocycle_single, one_mul]
        have hfirst : portCocycleWordVal F e p ⟨a, _, f.comp g, .cons g₂ path''⟩ = 0 := rfl
        have hmid : portCocycle F e p (closePath F f (innerFaces F (.cons g (.cons g₂ path'')))) =
            0 := by
          change Finsupp.linearCombination A (portCocycleWordVal F e p)
            (closePath F f (innerFaces F (.cons g (.cons g₂ path'')))) = 0
          rw [closePath, ← LinearMap.comp_apply, Finsupp.linearCombination_comp_lmapDomain]
          exact linearCombination_innerFaces_eq_zero F (.cons g (.cons g₂ path'')) _ fun q hq => by
            cases q with
            | nil => simp [CurvedPath.length] at hq
            | cons _ _ => rfl
        let sl := splitLastCons F (.cons g₂ path'') g
        have hlast : portCocycle F e p
            (paritySign (decide (Odd (CurvedPath.cons g (.cons g₂ path'')).length))
              (koszulSign sl.2.2.parity (xor f.parity sl.2.1.parity)
                (Finsupp.single ⟨sl.1, b, sl.2.2.comp f, sl.2.1⟩ 1))) = 0 := by
          have hlen : sl.2.1.length = (CurvedPath.cons g₂ path'').length :=
            splitLastCons_length F (.cons g₂ path'') g
          have hval : portCocycleWordVal F e p ⟨sl.1, b, sl.2.2.comp f, sl.2.1⟩ = 0 := by
            rcases sl with ⟨c', q, last⟩
            cases q with
            | nil => simp [CurvedPath.length] at hlen
            | cons _ _ => rfl
          rw [portCocycle_paritySign, portCocycle_koszulSign, portCocycle_single, one_mul, hval,
            koszulSign_zero, paritySign_zero]
        rw [hfirst, hmid, hlast]
        ring
      rw [map_add, hd, hb, add_zero]

/-- **Port cocycle theorem**: every `T_{e,p}` is a cocycle for the total curved differential
`d_tot` on curved cyclic bar chains of all lengths. -/
theorem portCocycle_dTot (e : Matching.Evens m) (p : Fin (2 * m)) (z : CurvedChains F) :
    portCocycle F e p (dTot F z) = 0 := by
  refine Finsupp.induction_linear z (by simp) (fun z₁ z₂ h₁ h₂ => by simp [h₁, h₂]) ?_
  intro w₀ c
  rw [dTot_single, map_smul, portCocycle_dTot_word F e p w₀, smul_zero]

private theorem homotopyH_dTot_zero [Invertible (2 : A)] (e : Matching.Evens m)
    (a : Matching m) (f : HomogMat F a a) :
    homotopyH F e (dIntWord F ⟨a, a, f, .nil a⟩ + bWord F ⟨a, a, f, .nil a⟩) =
      ∑ p : Fin (2 * m), w p * portCocycle F e p (Finsupp.single ⟨a, a, f, .nil a⟩ 1) := by
  simp only [dIntWord, dIntPath, bWord, CurvedPath.length, Nat.not_odd_zero, decide_false,
    paritySign_false, map_zero, paritySign_zero, add_zero, homotopyH_single, portCocycle_single,
    one_mul, homotopyWordVal, portCocycleWordVal]
  have hEB_odd : IsHomog F.par true (eulerMat hT (F.diff a)) :=
    isHomog_eulerMat hT (F.diff_odd a)
  have hEBf_hom : IsHomog F.par (!f.parity) (matComp (eulerMat hT (F.diff a)) f.val) := by
    simpa [Bool.xor_true] using isHomog_matComp hEB_odd f.homog
  have hB2 : matComp (eulerMat hT (F.diff a)) (F.diff a) +
      matComp (F.diff a) (eulerMat hT (F.diff a)) =
      matDiag (portPotential (P := P) (k := k) r w a) := by
    rw [← eulerMat_matComp, F.diff_sq a, eulerMat_matDiag, eulerExt_portPotential]
  have hlhs : supertrace hT F.par e (Matching.toArc P k r a)
      (matComp (eulerMat hT (F.diff a)) f.dInt.val) =
      supertrace hT F.par e (Matching.toArc P k r a)
        (matComp (matDiag (portPotential (P := P) (k := k) r w a)) f.val) := by
    simp only [HomogMat.dInt, matComp_sub_right]
    have hps : matComp (eulerMat hT (F.diff a)) (paritySign f.parity (matComp f.val (F.diff a))) =
        paritySign f.parity (matComp (eulerMat hT (F.diff a)) (matComp f.val (F.diff a))) := by
      cases f.parity <;> simp [paritySign, matComp_neg_right]
    rw [hps, supertrace_sub, supertrace_paritySign,
      ← matComp_assoc (eulerMat hT (F.diff a)) f.val (F.diff a),
      supertrace_cyclic hT F.par e hEBf_hom (F.diff_odd a),
      ← matComp_assoc (F.diff a) (eulerMat hT (F.diff a)) f.val,
      ← matComp_assoc (eulerMat hT (F.diff a)) (F.diff a) f.val]
    have hsign : -paritySign f.parity (koszulSign true (!f.parity)
        (supertrace hT F.par e (Matching.toArc P k r a)
          (matComp (matComp (F.diff a) (eulerMat hT (F.diff a))) f.val))) =
        supertrace hT F.par e (Matching.toArc P k r a)
          (matComp (matComp (F.diff a) (eulerMat hT (F.diff a))) f.val) := by
      cases f.parity <;> simp [paritySign, koszulSign]
    rw [sub_eq_add_neg, hsign, ← supertrace_add, ← matComp_add_left, hB2]
  rw [hlhs]
  have hrhs : matComp (matDiag (portPotential (P := P) (k := k) r w a)) f.val =
      ∑ p : Fin (2 * m), w p •
        matComp (matDiag ((portSign p • (1 : A)) ⊗ₜ[k] portDot (P := P) (k := k) r a p)) f.val := by
    ext i j
    simp only [Matrix.sum_apply, matComp_matDiag_left, portPotential, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsm : (portSign p • w p) ⊗ₜ[k] portDot (P := P) (k := k) r a p =
        w p • ((portSign p • (1 : A)) ⊗ₜ[k] portDot (P := P) (k := k) r a p) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul]
      congr 1
      simp [zsmul_eq_mul]
      ring
    rw [hsm, map_smul]
    rfl
  rw [hrhs]
  have hsum_str : ∀ (s : Finset (Fin (2 * m)))
      (g : Fin (2 * m) → BeadMat A ι
        (Matching.toArc P k r a) (Matching.toArc P k r a)),
      supertrace hT F.par e (Matching.toArc P k r a) (∑ p ∈ s, g p) =
        ∑ p ∈ s, supertrace hT F.par e (Matching.toArc P k r a) (g p) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp [supertrace, paritySign_zero]
    | insert p s hp ih =>
      rw [Finset.sum_insert hp, supertrace_add, ih, Finset.sum_insert hp]
  rw [hsum_str]
  refine Finset.sum_congr rfl fun p _ => supertrace_smul hT F.par e _ (w p) _

private theorem homotopyH_dTot_one [Invertible (2 : A)] (e : Matching.Evens m)
    (a b : Matching m) (f : HomogMat F b a) (g : HomogMat F a b) :
    homotopyH F e (dIntWord F ⟨a, b, f, .cons g (.nil a)⟩ + bWord F ⟨a, b, f, .cons g (.nil a)⟩) =
      0 := by
  have h1 : homotopyH F e (bWord F ⟨a, b, f, .cons g (.nil a)⟩) =
      supertrace hT F.par e (Matching.toArc P k r a)
        (matComp (eulerMat hT (F.diff a)) (matComp f.val g.val)) -
      koszulSign f.parity g.parity
        (supertrace hT F.par e (Matching.toArc P k r b)
          (matComp (eulerMat hT (F.diff b)) (matComp g.val f.val))) := by
    simp only [bWord, map_sub, homotopyH_koszulSign, homotopyH_single, one_mul,
      homotopyWordVal, HomogMat.comp]
  have h2 : homotopyH F e (dIntWord F ⟨a, b, f, .cons g (.nil a)⟩) =
      supertrace hT F.par e (Matching.toArc P k r a) (matComp f.dInt.val (eulerMat hT g.val)) +
      paritySign f.parity
        (supertrace hT F.par e (Matching.toArc P k r a)
          (matComp f.val (eulerMat hT g.dInt.val))) := by
    simp only [dIntWord, dIntPath, CurvedPath.length, show Odd (1 : ℕ) by decide, decide_true,
      paritySign_true, map_zero, paritySign_zero, add_zero, closePath, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, map_neg, map_add, homotopyH_paritySign, homotopyH_single,
      one_mul, homotopyWordVal, paritySign_neg]
    ring
  rw [map_add, h2, h1]
  have hEBa : IsHomog F.par true (eulerMat hT (F.diff a)) := isHomog_eulerMat hT (F.diff_odd a)
  have hEBb : IsHomog F.par true (eulerMat hT (F.diff b)) := isHomog_eulerMat hT (F.diff_odd b)
  have hEg : IsHomog F.par g.parity (eulerMat hT g.val) := isHomog_eulerMat hT g.homog
  have hfEg : IsHomog F.par (xor g.parity f.parity) (matComp f.val (eulerMat hT g.val)) :=
    isHomog_matComp f.homog hEg
  have hfg : IsHomog F.par (xor g.parity f.parity) (matComp f.val g.val) :=
    isHomog_matComp f.homog g.homog
  have hEBbg : IsHomog F.par (!g.parity) (matComp (eulerMat hT (F.diff b)) g.val) := by
    simpa [Bool.xor_true] using isHomog_matComp hEBb g.homog
  have hexp1 : supertrace hT F.par e (Matching.toArc P k r a)
      (matComp f.dInt.val (eulerMat hT g.val)) =
      supertrace hT F.par e (Matching.toArc P k r a)
        (matComp (F.diff a) (matComp f.val (eulerMat hT g.val))) -
      paritySign f.parity
        (supertrace hT F.par e (Matching.toArc P k r a)
          (matComp f.val (matComp (F.diff b) (eulerMat hT g.val)))) := by
    simp only [HomogMat.dInt, matComp_sub_left]
    have hps : matComp (paritySign f.parity (matComp f.val (F.diff b))) (eulerMat hT g.val) =
        paritySign f.parity (matComp (matComp f.val (F.diff b)) (eulerMat hT g.val)) := by
      cases f.parity <;> simp [paritySign, matComp_neg_left]
    rw [hps, supertrace_sub, supertrace_paritySign, matComp_assoc, matComp_assoc]
  have hexp2 : eulerMat hT g.dInt.val =
      (matComp (eulerMat hT (F.diff b)) g.val + matComp (F.diff b) (eulerMat hT g.val)) -
        paritySign g.parity
          (matComp (eulerMat hT g.val) (F.diff a) + matComp g.val (eulerMat hT (F.diff a))) := by
    simp only [HomogMat.dInt, eulerMat_sub, eulerMat_paritySign, eulerMat_matComp]
  have hexp2' : supertrace hT F.par e (Matching.toArc P k r a)
      (matComp f.val (eulerMat hT g.dInt.val)) =
      supertrace hT F.par e (Matching.toArc P k r a)
        (matComp f.val (matComp (eulerMat hT (F.diff b)) g.val)) +
      supertrace hT F.par e (Matching.toArc P k r a)
        (matComp f.val (matComp (F.diff b) (eulerMat hT g.val))) -
      paritySign g.parity
        (supertrace hT F.par e (Matching.toArc P k r a)
          (matComp (matComp f.val (eulerMat hT g.val)) (F.diff a))) -
      paritySign g.parity
        (supertrace hT F.par e (Matching.toArc P k r a)
          (matComp (matComp f.val g.val) (eulerMat hT (F.diff a)))) := by
    rw [hexp2, matComp_sub_right, matComp_add_right]
    have hps : matComp f.val (paritySign g.parity
        (matComp (eulerMat hT g.val) (F.diff a) + matComp g.val (eulerMat hT (F.diff a)))) =
        paritySign g.parity
          (matComp f.val (matComp (eulerMat hT g.val) (F.diff a)) +
            matComp f.val (matComp g.val (eulerMat hT (F.diff a)))) := by
      cases g.parity <;> simp [paritySign, matComp_neg_right, matComp_add_right]
    rw [hps, supertrace_sub, supertrace_add, supertrace_paritySign, supertrace_add,
      paritySign_add, matComp_assoc, matComp_assoc]
    ring
  have hcyc1 : supertrace hT F.par e (Matching.toArc P k r a)
      (matComp (matComp f.val (eulerMat hT g.val)) (F.diff a)) =
      koszulSign true (xor g.parity f.parity)
        (supertrace hT F.par e (Matching.toArc P k r a)
          (matComp (F.diff a) (matComp f.val (eulerMat hT g.val)))) :=
    supertrace_cyclic hT F.par e hfEg (F.diff_odd a)
  have hcyc2 : supertrace hT F.par e (Matching.toArc P k r a)
      (matComp (matComp f.val g.val) (eulerMat hT (F.diff a))) =
      koszulSign true (xor g.parity f.parity)
        (supertrace hT F.par e (Matching.toArc P k r a)
          (matComp (eulerMat hT (F.diff a)) (matComp f.val g.val))) :=
    supertrace_cyclic hT F.par e hfg hEBa
  have hcyc3 : supertrace hT F.par e (Matching.toArc P k r a)
      (matComp f.val (matComp (eulerMat hT (F.diff b)) g.val)) =
      koszulSign (!g.parity) f.parity
        (supertrace hT F.par e (Matching.toArc P k r b)
          (matComp (eulerMat hT (F.diff b)) (matComp g.val f.val))) := by
    rw [supertrace_cyclic hT F.par e f.homog hEBbg, matComp_assoc]
  rw [hexp1, hexp2', hcyc1, hcyc2, hcyc3]
  cases f.parity <;> cases g.parity <;> simp [paritySign, koszulSign] <;> ring

private theorem homotopyH_dTot_two [Invertible (2 : A)] (e : Matching.Evens m)
    (a b c : Matching m) (f : HomogMat F c a) (g : HomogMat F b c) (h : HomogMat F a b) :
    homotopyH F e (dIntWord F ⟨a, c, f, .cons g (.cons h (.nil a))⟩ +
      bWord F ⟨a, c, f, .cons g (.cons h (.nil a))⟩) = 0 := by
  have hd : homotopyH F e (dIntWord F ⟨a, c, f, .cons g (.cons h (.nil a))⟩) = 0 := by
    rw [dIntWord, homotopyH_paritySign, map_add, homotopyH_single, one_mul]
    have h0 : homotopyWordVal F e ⟨a, c, f.dInt, .cons g (.cons h (.nil a))⟩ = 0 := rfl
    rw [h0, zero_add, homotopyH_paritySign]
    have h1 : homotopyH F e (closePath F f (dIntPath F (.cons g (.cons h (.nil a))))) = 0 := by
      change Finsupp.linearCombination A (homotopyWordVal F e)
        (closePath F f (dIntPath F (.cons g (.cons h (.nil a))))) = 0
      rw [closePath, ← LinearMap.comp_apply, Finsupp.linearCombination_comp_lmapDomain]
      exact linearCombination_dIntPath_eq_zero F (.cons g (.cons h (.nil a))) _ fun q hq => by
        cases q with
        | nil => simp [CurvedPath.length] at hq
        | cons _ q' =>
          cases q' with
          | nil => simp [CurvedPath.length] at hq
          | cons _ _ => rfl
    rw [h1, paritySign_zero, paritySign_zero]
  rw [map_add, hd, zero_add]
  have hb : homotopyH F e (bWord F ⟨a, c, f, .cons g (.cons h (.nil a))⟩) =
      -supertrace hT F.par e (Matching.toArc P k r a)
        (matComp (matComp f.val g.val) (eulerMat hT h.val)) +
      supertrace hT F.par e (Matching.toArc P k r a)
        (matComp f.val (eulerMat hT (matComp g.val h.val))) -
      koszulSign h.parity (xor f.parity g.parity)
        (supertrace hT F.par e (Matching.toArc P k r b)
          (matComp (matComp h.val f.val) (eulerMat hT g.val))) := by
    have hb_eq : bWord F ⟨a, c, f, .cons g (.cons h (.nil a))⟩ =
        Finsupp.single ⟨a, b, f.comp g, .cons h (.nil a)⟩ (1 : A) -
          Finsupp.single ⟨a, c, f, .cons (g.comp h) (.nil a)⟩ 1 +
          koszulSign h.parity (xor f.parity g.parity)
            (Finsupp.single ⟨b, c, h.comp f, .cons g (.nil b)⟩ 1) := by
      have hlen : (CurvedPath.cons g (CurvedPath.cons h (CurvedPath.nil a))).length = 2 := by
        simp [CurvedPath.length]
      have hpar : (CurvedPath.cons g (CurvedPath.nil b)).parity = g.parity := by
        simp [CurvedPath.parity]
      have hodd : ¬ Odd (2 : ℕ) := by decide
      rw [bWord]
      dsimp only [splitLastCons]
      rw [hlen, hpar]
      simp [innerFaces, closePath, hodd]
    rw [hb_eq, map_add, map_sub, homotopyH_koszulSign, homotopyH_single, homotopyH_single,
      homotopyH_single, one_mul, one_mul, one_mul]
    simp only [homotopyWordVal, HomogMat.comp, koszulSign_neg]
    ring
  rw [hb, eulerMat_matComp, matComp_add_right, supertrace_add,
    matComp_assoc f.val g.val (eulerMat hT h.val)]
  have hEg : IsHomog F.par g.parity (eulerMat hT g.val) := isHomog_eulerMat hT g.homog
  have hfEg : IsHomog F.par (xor g.parity f.parity) (matComp f.val (eulerMat hT g.val)) :=
    isHomog_matComp f.homog hEg
  have hcyc : supertrace hT F.par e (Matching.toArc P k r a)
      (matComp f.val (matComp (eulerMat hT g.val) h.val)) =
      koszulSign h.parity (xor f.parity g.parity)
        (supertrace hT F.par e (Matching.toArc P k r b)
          (matComp (matComp h.val f.val) (eulerMat hT g.val))) := by
    rw [← matComp_assoc f.val (eulerMat hT g.val) h.val,
      supertrace_cyclic hT F.par e hfEg h.homog, ← matComp_assoc h.val f.val, Bool.xor_comm]
  rw [hcyc]
  ring

private theorem homotopyH_dTot_higher [Invertible (2 : A)] (e : Matching.Evens m)
    {x b c d : Matching m} (f' : HomogMat F d x) (g₁ : HomogMat F c d)
    (g₂ : HomogMat F b c) (p' : CurvedPath F x b) (hp' : 1 ≤ p'.length) :
    homotopyH F e (dIntWord F ⟨x, d, f', .cons g₁ (.cons g₂ p')⟩ +
      bWord F ⟨x, d, f', .cons g₁ (.cons g₂ p')⟩) = 0 := by
  have hval_ge2 : ∀ w₀ : CurvedWord F, 2 ≤ w₀.path.length → homotopyWordVal F e w₀ = 0 := by
    rintro ⟨u, v, M, path⟩ hlen
    cases path with
    | nil => simp [CurvedPath.length] at hlen
    | cons _ path' =>
      cases path' with
      | nil => simp [CurvedPath.length] at hlen
      | cons _ _ => rfl
  have hd : homotopyH F e (dIntWord F ⟨x, d, f', .cons g₁ (.cons g₂ p')⟩) = 0 := by
    rw [dIntWord, homotopyH_paritySign, map_add, homotopyH_single, one_mul,
      hval_ge2 _ (by simp [CurvedPath.length]), zero_add, homotopyH_paritySign]
    have h1 : homotopyH F e (closePath F f' (dIntPath F (.cons g₁ (.cons g₂ p')))) = 0 := by
      change Finsupp.linearCombination A (homotopyWordVal F e)
        (closePath F f' (dIntPath F (.cons g₁ (.cons g₂ p')))) = 0
      rw [closePath, ← LinearMap.comp_apply, Finsupp.linearCombination_comp_lmapDomain]
      exact linearCombination_dIntPath_eq_zero F (.cons g₁ (.cons g₂ p')) _ fun q hq =>
        hval_ge2 _ (by change 2 ≤ q.length; simp only [CurvedPath.length] at hq; omega)
    rw [h1, paritySign_zero, paritySign_zero]
  have hb : homotopyH F e (bWord F ⟨x, d, f', .cons g₁ (.cons g₂ p')⟩) = 0 := by
    simp only [bWord, map_add, map_sub, homotopyH_single, one_mul]
    have hfirst : homotopyWordVal F e ⟨x, _, f'.comp g₁, .cons g₂ p'⟩ = 0 :=
      hval_ge2 _ (by change 2 ≤ (CurvedPath.cons g₂ p').length; simp [CurvedPath.length]; omega)
    have hmid : homotopyH F e (closePath F f' (innerFaces F (.cons g₁ (.cons g₂ p')))) = 0 := by
      change Finsupp.linearCombination A (homotopyWordVal F e)
        (closePath F f' (innerFaces F (.cons g₁ (.cons g₂ p')))) = 0
      rw [closePath, ← LinearMap.comp_apply, Finsupp.linearCombination_comp_lmapDomain]
      exact linearCombination_innerFaces_eq_zero F (.cons g₁ (.cons g₂ p')) _ fun q hq =>
        hval_ge2 _ (by change 2 ≤ q.length; simp only [CurvedPath.length] at hq; omega)
    let sl := splitLastCons F (.cons g₂ p') g₁
    have hlen : sl.2.1.length = (CurvedPath.cons g₂ p').length :=
      splitLastCons_length F (.cons g₂ p') g₁
    have hlast0 : homotopyWordVal F e ⟨sl.1, d, sl.2.2.comp f', sl.2.1⟩ = 0 :=
      hval_ge2 _ (by change 2 ≤ sl.2.1.length; simp only [CurvedPath.length] at hlen; omega)
    have hlast : homotopyH F e
        (paritySign (decide (Odd (CurvedPath.cons g₁ (.cons g₂ p')).length))
          (koszulSign sl.2.2.parity (xor f'.parity sl.2.1.parity)
            (Finsupp.single ⟨sl.1, d, sl.2.2.comp f', sl.2.1⟩ 1))) = 0 := by
      rw [homotopyH_paritySign, homotopyH_koszulSign, homotopyH_single, one_mul, hlast0,
        koszulSign_zero, paritySign_zero]
    rw [hfirst, hmid, hlast]
    ring
  rw [map_add, hd, hb, add_zero]

/-- **Curved bead matrix homotopy** (`T-annular-defect.md`, all-order identity):
`H_e ∘ d_tot = ∑ p, w_p • T_{e,p}` over any commutative `k`-algebra `A` with `[Invertible (2 : A)]`
and for every curved bead family `F` (including both `onePortBeadFamily` and `fullBeadFamily`). -/
theorem homotopyH_dTot [Invertible (2 : A)] (e : Matching.Evens m) (z : CurvedChains F) :
    homotopyH F e (dTot F z) = ∑ p : Fin (2 * m), w p * portCocycle F e p z := by
  refine Finsupp.induction_linear z (by simp)
    (fun z₁ z₂ h₁ h₂ => by simp [h₁, h₂, mul_add, Finset.sum_add_distrib]) ?_
  intro w₀ c
  rw [dTot_single, map_smul, smul_eq_mul]
  have hrhs : ∑ p : Fin (2 * m), w p * portCocycle F e p (Finsupp.single w₀ c) =
      c * ∑ p : Fin (2 * m), w p * portCocycle F e p (Finsupp.single w₀ 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [portCocycle_single, one_mul]
    ring
  rw [hrhs]
  congr 1
  rcases w₀ with ⟨a, b, f, path⟩
  cases path with
  | nil => exact homotopyH_dTot_zero F e a f
  | cons g₁ path₁ =>
    have hzero_rhs : ∑ p : Fin (2 * m), w p *
        portCocycle F e p (Finsupp.single ⟨a, b, f, .cons g₁ path₁⟩ 1) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      simp [portCocycleWordVal]
    rw [hzero_rhs]
    cases path₁ with
    | nil => exact homotopyH_dTot_one F e a b f g₁
    | cons g₂ path₂ =>
      cases path₂ with
      | nil => exact homotopyH_dTot_two F e a _ b f g₁ g₂
      | cons g₃ path₃ =>
        exact homotopyH_dTot_higher F e f g₁ g₂ (.cons g₃ path₃) (by simp [CurvedPath.length])

/-- Specialization of `homotopyH_dTot` to a one-port displacement `η` at port `p₀`. -/
theorem homotopyH_dTot_onePort [Invertible (2 : A)] {p₀ : Fin (2 * m)} {η : A}
    (F₁ : CurvedBeadFamily hT r (onePortWeight p₀ η) ι)
    (e : Matching.Evens m) (z : CurvedChains F₁) :
    homotopyH F₁ e (dTot F₁ z) = η * portCocycle F₁ e p₀ z := by
  rw [homotopyH_dTot, Finset.sum_eq_single p₀]
  · simp [onePortWeight]
  · intro p _ hp
    simp [onePortWeight, Function.update, hp]
  · simp

/-- If all port weights are equal, the right-hand side of `homotopyH_dTot` vanishes identically. -/
theorem homotopyH_dTot_of_const_weights [Invertible (2 : A)] {c : A}
    (Fc : CurvedBeadFamily hT r (fun _ => c) ι)
    (e : Matching.Evens m) (z : CurvedChains Fc) :
    homotopyH Fc e (dTot Fc z) = 0 := by
  refine Finsupp.induction_linear z (by simp) (fun z₁ z₂ h₁ h₂ => by simp [h₁, h₂]) ?_
  intro w₀ r₀
  rw [dTot_single, map_smul, smul_eq_mul]
  suffices h : homotopyH Fc e (dIntWord Fc w₀ + bWord Fc w₀) = 0 by rw [h, mul_zero]
  have hmain := homotopyH_dTot Fc e (Finsupp.single w₀ 1)
  rw [dTot_single, one_smul] at hmain
  rw [hmain]
  rcases w₀ with ⟨a, b, f, path⟩
  cases path with
  | nil =>
    have h0 := homotopyH_dTot_zero Fc e a f
    rw [dIntWord, dIntPath, bWord] at h0
    have hpot : portPotential (P := P) (k := k) r (fun _ => c) a = 0 :=
      portPotential_eq_zero_of_const r c a
    have hrhs : ∑ p : Fin (2 * m), c * portCocycle Fc e p (Finsupp.single ⟨a, a, f, .nil a⟩ 1) =
        supertrace hT Fc.par e (Matching.toArc P k r a)
          (matComp (matDiag (portPotential (P := P) (k := k) r (fun _ => c) a)) f.val) := by
      have hmat : matComp (matDiag (portPotential (P := P) (k := k) r (fun _ => c) a)) f.val =
          ∑ p : Fin (2 * m), c • matComp
            (matDiag ((portSign p • (1 : A)) ⊗ₜ[k] portDot (P := P) (k := k) r a p)) f.val := by
        ext i j
        simp only [Matrix.sum_apply, matComp_matDiag_left, portPotential, map_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hsm : (portSign p • c) ⊗ₜ[k] portDot (P := P) (k := k) r a p =
            c • ((portSign p • (1 : A)) ⊗ₜ[k] portDot (P := P) (k := k) r a p) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          congr 1; simp [zsmul_eq_mul]; ring
        rw [hsm, map_smul]
        rfl
      rw [hmat]
      have hsum_str : ∀ (s : Finset (Fin (2 * m)))
          (g : Fin (2 * m) → BeadMat A ι
            (Matching.toArc P k r a) (Matching.toArc P k r a)),
          supertrace hT Fc.par e (Matching.toArc P k r a) (∑ p ∈ s, g p) =
            ∑ p ∈ s, supertrace hT Fc.par e (Matching.toArc P k r a) (g p) := by
        intro s g
        classical
        induction s using Finset.induction_on with
        | empty => simp [supertrace, paritySign_zero]
        | insert p s hp ih =>
          rw [Finset.sum_insert hp, supertrace_add, ih, Finset.sum_insert hp]
      rw [hsum_str]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [supertrace_smul, portCocycle_single, one_mul, portCocycleWordVal]
    rw [hrhs, hpot]
    simp [matDiag, supertrace, paritySign_zero]
  | cons g path' =>
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [portCocycleWordVal]

end CurvedHomotopy

/-! ### Part 5: Explicit residue bead cycle and arbitrary-order Artin non-lifting obstruction -/

section NonLifting

variable {R k A : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  [CommRing A] [Algebra k A] {P : Pigments R} {hT : Transcendental k P.teeVal}

/-- Tensor multilinearity relations on curved cyclic bar chains (additivity and `A`-scalar
linearity in the cyclic coefficient and in every bar position). -/
inductive CurvedRelation {m : ℕ} {r : Matching m} {w : Fin (2 * m) → A}
    {ι : Type} [Fintype ι] [DecidableEq ι] {hT : Transcendental k P.teeVal}
    (F : CurvedBeadFamily hT r w ι) : CurvedChains F → Prop
  | coeff_add {a b : Matching m} (f₁ f₂ : HomogMat F b a) (hp : f₁.parity = f₂.parity)
      (path : CurvedPath F a b) :
      CurvedRelation F
        (Finsupp.single ⟨a, b, ⟨f₁.parity, f₁.val + f₂.val,
            isHomog_add f₁.homog (hp ▸ f₂.homog)⟩, path⟩ 1 -
          (Finsupp.single ⟨a, b, f₁, path⟩ 1 + Finsupp.single ⟨a, b, f₂, path⟩ 1))
  | coeff_smul {a b : Matching m} (c : A) (f : HomogMat F b a) (path : CurvedPath F a b) :
      CurvedRelation F
        (Finsupp.single ⟨a, b, ⟨f.parity, c • f.val, fun i j h => by simp [f.homog i j h]⟩,
            path⟩ 1 -
          c • Finsupp.single ⟨a, b, f, path⟩ 1)
  | bar_zero_one {a b : Matching m} (f : HomogMat F b a) (g : HomogMat F a b)
      (hg : g.val = 0) :
      CurvedRelation F (Finsupp.single ⟨a, b, f, .cons g (.nil a)⟩ 1)
  | bar_smul_one {a b : Matching m} (c : A) (f : HomogMat F b a) (g : HomogMat F a b) :
      CurvedRelation F
        (Finsupp.single ⟨a, b, f,
            .cons ⟨g.parity, c • g.val, fun i j h => by simp [g.homog i j h]⟩ (.nil a)⟩ 1 -
          c • Finsupp.single ⟨a, b, f, .cons g (.nil a)⟩ 1)
  | bar_add_one {a b : Matching m} (f : HomogMat F b a) (g₁ g₂ : HomogMat F a b)
      (hp : g₁.parity = g₂.parity) :
      CurvedRelation F
        (Finsupp.single ⟨a, b, f,
            .cons ⟨g₁.parity, g₁.val + g₂.val, isHomog_add g₁.homog (hp ▸ g₂.homog)⟩
              (.nil a)⟩ 1 -
          (Finsupp.single ⟨a, b, f, .cons g₁ (.nil a)⟩ 1 +
            Finsupp.single ⟨a, b, f, .cons g₂ (.nil a)⟩ 1))

/-- The submodule of tensor multilinearity relations on `CurvedChains F`. -/
def curvedRelations {m : ℕ} {r : Matching m} {w : Fin (2 * m) → A}
    {ι : Type} [Fintype ι] [DecidableEq ι] {hT : Transcendental k P.teeVal}
    (F : CurvedBeadFamily hT r w ι) : Submodule A (CurvedChains F) :=
  Submodule.span A {x | CurvedRelation F x}

theorem single_coeff_zero_mem_curvedRelations {m : ℕ} {r : Matching m} {w : Fin (2 * m) → A}
    {ι : Type} [Fintype ι] [DecidableEq ι] {hT : Transcendental k P.teeVal}
    (F : CurvedBeadFamily hT r w ι) {a b : Matching m} (f : HomogMat F b a)
    (hf : f.val = 0) (path : CurvedPath F a b) :
    Finsupp.single ⟨a, b, f, path⟩ (1 : A) ∈ curvedRelations F := by
  have hrel : Finsupp.single ⟨a, b, ⟨f.parity, (0 : A) • f.val,
        fun i j h => by simp [f.homog i j h]⟩, path⟩ (1 : A) -
      (0 : A) • Finsupp.single ⟨a, b, f, path⟩ 1 ∈ curvedRelations F :=
    Submodule.subset_span (CurvedRelation.coeff_smul (0 : A) f path)
  simp only [zero_smul, sub_zero] at hrel
  cases f with
  | mk pf vf hf' =>
    dsimp only at hf hrel
    subst hf
    exact hrel

theorem homotopyH_eq_zero_of_mem_curvedRelations [Invertible (2 : A)]
    {m : ℕ} {r : Matching m} {w : Fin (2 * m) → A}
    {ι : Type} [Fintype ι] [DecidableEq ι] {hT : Transcendental k P.teeVal}
    (F : CurvedBeadFamily hT r w ι) (e : Matching.Evens m)
    {z : CurvedChains F} (hz : z ∈ curvedRelations F) :
    homotopyH F e z = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hz
  intro x hx
  cases hx with
  | coeff_add f₁ f₂ hp path =>
    cases path with
    | nil =>
      simp [homotopyWordVal, matComp_add_right, supertrace_add]
    | cons g path' =>
      cases path' with
      | nil =>
        simp [homotopyWordVal, matComp_add_left, supertrace_add]
        ring
      | cons _ _ => simp [homotopyWordVal]
  | coeff_smul c f path =>
    cases path with
    | nil =>
      simp [homotopyWordVal, matComp_smul_right, supertrace_smul]
    | cons g path' =>
      cases path' with
      | nil =>
        simp [homotopyWordVal, matComp_smul_left, supertrace_smul]
      | cons _ _ => simp [homotopyWordVal]
  | bar_zero_one f g hg =>
    have heu : eulerMat hT g.val = 0 := by ext i j; simp [eulerMat, hg]
    simp [homotopyWordVal, heu, supertrace, paritySign_zero]
  | bar_smul_one c f g =>
    have heu : eulerMat hT (c • g.val) = c • eulerMat hT g.val := by
      ext i j; simp [eulerMat]
    simp [homotopyWordVal, heu, matComp_smul_right, supertrace_smul]
  | bar_add_one f g₁ g₂ hp =>
    simp [homotopyWordVal, eulerMat_add, matComp_add_right, supertrace_add]
    ring

theorem portCocycle_eq_zero_of_mem_curvedRelations
    {m : ℕ} {r : Matching m} {w : Fin (2 * m) → A}
    {ι : Type} [Fintype ι] [DecidableEq ι] {hT : Transcendental k P.teeVal}
    (F : CurvedBeadFamily hT r w ι) (e : Matching.Evens m) (p : Fin (2 * m))
    {z : CurvedChains F} (hz : z ∈ curvedRelations F) :
    portCocycle F e p z = 0 := by
  refine Submodule.span_induction ?_ (map_zero _)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun c x _ hx => by rw [map_smul, hx, smul_zero]) hz
  intro x hx
  cases hx with
  | coeff_add f₁ f₂ hp path =>
    cases path with
    | nil => simp [portCocycleWordVal, matComp_add_right, supertrace_add]
    | cons _ _ => simp [portCocycleWordVal]
  | coeff_smul c f path =>
    cases path with
    | nil => simp [portCocycleWordVal, matComp_smul_right, supertrace_smul]
    | cons _ _ => simp [portCocycleWordVal]
  | bar_zero_one _ _ _ => simp [portCocycleWordVal]
  | bar_smul_one _ _ _ => simp [portCocycleWordVal]
  | bar_add_one _ _ _ _ => simp [portCocycleWordVal]

/-- In an augmented `k`-algebra with nilpotent augmentation ideal, an element whose augmentation
is a unit in `k` is itself a unit in `A`. -/
theorem isUnit_of_aug_isUnit (aug : A →ₐ[k] k)
    (hI : ∀ x : A, aug x = 0 → IsNilpotent x) {u : A} (hu : IsUnit (aug u)) :
    IsUnit u := by
  obtain ⟨v, hv⟩ := hu
  let vA : A := algebraMap k A (v⁻¹ : kˣ)
  have hdiff : aug (vA * u - 1) = 0 := by
    simp [vA, map_sub, map_mul, ← hv]
  have hnil : IsNilpotent (vA * u - 1) := hI _ hdiff
  have hvu : IsUnit (vA * u) := by
    have h1 : IsUnit (1 + (vA * u - 1)) :=
      hnil.isUnit_add_left_of_commute isUnit_one (Commute.one_right _)
    simpa [add_sub_cancel] using h1
  exact isUnit_of_mul_isUnit_right hvu

/-- **Abstract augmented-Artin one-port non-lifting obstruction (modulo tensor relations)**:
for any augmented `k`-algebra `A` with `[Invertible (2 : A)]` and nilpotent augmentation ideal,
any nonzero one-port displacement `η ≠ 0` at port `p₀`, and any curved bead family `F` for
`onePortWeight p₀ η`, no cycle `z` in the curved tensor bar (`dTot F z ∈ curvedRelations F`,
in particular `dTot F z = 0`) can have `aug (T_{e,p₀}(z))` a unit. -/
theorem onePort_no_cycle_of_aug_unit [Invertible (2 : A)] {m : ℕ} {r : Matching m}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (aug : A →ₐ[k] k) (hI : ∀ x : A, aug x = 0 → IsNilpotent x)
    (p₀ : Fin (2 * m)) {η : A} (hη : η ≠ 0)
    (F : CurvedBeadFamily hT r (onePortWeight p₀ η) ι)
    (e : Matching.Evens m) (z : CurvedChains F)
    (hz : dTot F z ∈ curvedRelations F) (hu : IsUnit (aug (portCocycle F e p₀ z))) : False := by
  have h0 : η * portCocycle F e p₀ z = 0 := by
    rw [← homotopyH_dTot_onePort F e z]
    exact homotopyH_eq_zero_of_mem_curvedRelations F e hz
  have hunit : IsUnit (portCocycle F e p₀ z) := isUnit_of_aug_isUnit aug hI hu
  exact hη (hunit.mul_left_eq_zero.1 h0)

/-! #### Explicit all-arity residue bead cycle (generalizing `AnnularResidueIdentity.lean`) -/

section ResidueBeadCycle

variable {m : ℕ} (r a : Matching m) (p₀ : Fin (2 * m))

/-- Even projector `E_{00}` on the `2 × 2` one-port bead of matching `a`. -/
def beadEvenProj :
    HomogMat (onePortBeadFamily hT r p₀ (0 : A)) a a where
  parity := false
  val
    | false, false => idExt (Matching.toArc P k r a)
    | _, _ => 0
  homog i j hij := by cases i <;> cases j <;> simp_all

/-- Odd lower-left matrix unit `E_{10}` on the `2 × 2` one-port bead of matching `a`. -/
def beadLowerUnit :
    HomogMat (onePortBeadFamily hT r p₀ (0 : A)) a a where
  parity := true
  val
    | true, false => idExt (Matching.toArc P k r a)
    | _, _ => 0
  homog i j hij := by cases i <;> cases j <;> simp_all [onePortBeadFamily]

/-- Even upper-left dotted matrix `X_{p₀} E_{00}` on the `2 × 2` one-port bead of matching `a`. -/
def beadEvenDot :
    HomogMat (onePortBeadFamily hT r p₀ (0 : A)) a a where
  parity := false
  val
    | false, false => portDotExt (P := P) (k := k) (A := A) r a p₀
    | _, _ => 0
  homog i j hij := by cases i <;> cases j <;> simp_all

/-- The explicit residue bead cycle `E_{00}[] - E_{10}[X_{p₀} E_{00}]` at `η = 0`, for
arbitrary arity `m`, matching `a`, and port `p₀`. -/
def residueBeadCycle : CurvedChains (onePortBeadFamily hT r p₀ (0 : A)) :=
  Finsupp.single ⟨a, a, beadEvenProj (hT := hT) r a p₀, .nil a⟩ 1 -
    Finsupp.single ⟨a, a, beadLowerUnit (hT := hT) r a p₀,
      .cons (beadEvenDot (hT := hT) r a p₀) (.nil a)⟩ 1

/-- At `η = 0`, `E_{00}[] - E_{10}[X_{p₀} E_{00}]` is a total cycle in the curved tensor bar
(its differential lies in `curvedRelations`) in every arity `m`. -/
theorem residueBeadCycle_dTot_mem_curvedRelations :
    dTot (onePortBeadFamily hT r p₀ (0 : A)) (residueBeadCycle (hT := hT) r a p₀) ∈
      curvedRelations (onePortBeadFamily hT r p₀ (0 : A)) := by
  have h1 : (beadEvenProj (hT := hT) (A := A) r a p₀).dInt =
      (beadLowerUnit (hT := hT) (A := A) r a p₀).comp
        (beadEvenDot (hT := hT) (A := A) r a p₀) := by
    have hval : (beadEvenProj (hT := hT) (A := A) r a p₀).dInt.val =
        ((beadLowerUnit (hT := hT) (A := A) r a p₀).comp
          (beadEvenDot (hT := hT) (A := A) r a p₀)).val := by
      ext i j
      cases i <;> cases j <;>
        simp [HomogMat.dInt, HomogMat.comp, beadEvenProj, beadLowerUnit, beadEvenDot,
          onePortBeadFamily, onePortBeadDiff, matComp, paritySign]
    cases hd : (beadEvenProj (hT := hT) (A := A) r a p₀).dInt with
    | mk pd vd hd_hom =>
      cases hc : (beadLowerUnit (hT := hT) (A := A) r a p₀).comp
          (beadEvenDot (hT := hT) (A := A) r a p₀) with
      | mk pc vc hc_hom =>
        have hpar : pd = pc := by
          have hpd : pd = true := congrArg HomogMat.parity hd.symm
          have hpc : pc = true := congrArg HomogMat.parity hc.symm
          exact hpd.trans hpc.symm
        rw [hd, hc] at hval
        subst hpar; subst hval; rfl
  have h2 : ((beadEvenDot (hT := hT) (A := A) r a p₀).comp
      (beadLowerUnit (hT := hT) (A := A) r a p₀)).val = 0 := by
    ext i j
    cases i <;> cases j <;>
      simp [HomogMat.comp, beadEvenDot, beadLowerUnit, matComp]
  have h3 : (beadLowerUnit (hT := hT) (A := A) r a p₀).dInt.val = 0 := by
    ext i j
    cases i <;> cases j <;>
      simp [HomogMat.dInt, beadLowerUnit, onePortBeadFamily, onePortBeadDiff, matComp, paritySign]
  have h4 : (beadEvenDot (hT := hT) (A := A) r a p₀).dInt.val = 0 := by
    ext i j
    cases i <;> cases j <;>
      simp [HomogMat.dInt, beadEvenDot, onePortBeadFamily, onePortBeadDiff, matComp,
        portDotExt, portDot, Arc₀.dot₀_comp_dot₀ hT]
  have hparL : (beadLowerUnit (hT := hT) (A := A) r a p₀).parity = true := rfl
  have hparD : (beadEvenDot (hT := hT) (A := A) r a p₀).parity = false := rfl
  simp only [residueBeadCycle, map_sub, dTot_single, one_smul, dIntWord, dIntPath, bWord,
    CurvedPath.length, show ¬ Odd (0 : ℕ) by decide, show Odd (1 : ℕ) by decide,
    decide_false, decide_true, paritySign_false, paritySign_true, map_zero, paritySign_zero,
    add_zero, closePath, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, koszulSign,
    hparL, hparD, Bool.and_false, Bool.false_eq_true, ite_false]
  rw [h1]
  let F0 := onePortBeadFamily hT r p₀ (0 : A)
  let w1 : CurvedWord F0 :=
    ⟨a, a, (beadLowerUnit (hT := hT) r a p₀).comp (beadEvenDot (hT := hT) r a p₀), .nil a⟩
  let w2 : CurvedWord F0 :=
    ⟨a, a, (beadLowerUnit (hT := hT) r a p₀).dInt, .cons (beadEvenDot (hT := hT) r a p₀) (.nil a)⟩
  let w3 : CurvedWord F0 :=
    ⟨a, a, beadLowerUnit (hT := hT) r a p₀, .cons (beadEvenDot (hT := hT) r a p₀).dInt (.nil a)⟩
  let w4 : CurvedWord F0 :=
    ⟨a, a, (beadEvenDot (hT := hT) r a p₀).comp (beadLowerUnit (hT := hT) r a p₀), .nil a⟩
  have hcancel :
      Finsupp.single w1 (1 : A) -
        (-(Finsupp.single w2 1 + -Finsupp.single w3 1) +
          (Finsupp.single w1 1 - Finsupp.single w4 1)) =
      Finsupp.single w2 1 - Finsupp.single w3 1 + Finsupp.single w4 1 := by
    abel
  change Finsupp.single w1 (1 : A) -
      (-(Finsupp.single w2 1 + -Finsupp.single w3 1) +
        (Finsupp.single w1 1 - Finsupp.single w4 1)) ∈ curvedRelations F0
  rw [hcancel]
  refine add_mem (sub_mem ?_ ?_) ?_
  · exact single_coeff_zero_mem_curvedRelations F0 _ h3 _
  · exact Submodule.subset_span (CurvedRelation.bar_zero_one _ _ h4)
  · exact single_coeff_zero_mem_curvedRelations F0 _ h2 _

/-- The residue bead cycle `E_{00}[] - E_{10}[X_{p₀} E_{00}]` pairs under `T_{e,p₀}` (with
`e = a.evenFoot p₀`) to `portSign p₀ = ±1`, a unit in `A`. -/
theorem portCocycle_residueBeadCycle :
    portCocycle (onePortBeadFamily hT r p₀ (0 : A)) (a.evenFoot p₀) p₀
        (residueBeadCycle (hT := hT) r a p₀) =
      (portSign p₀ : A) := by
  rw [residueBeadCycle, map_sub, portCocycle_single, portCocycle_single, one_mul, one_mul]
  change supertrace hT (onePortBeadFamily hT r p₀ (0 : A)).par (a.evenFoot p₀)
      (Matching.toArc P k r a)
      (matComp (matDiag ((portSign p₀ • (1 : A)) ⊗ₜ[k] portDot (P := P) (k := k) r a p₀))
        (beadEvenProj (hT := hT) (A := A) r a p₀).val) - 0 = (portSign p₀ : A)
  rw [sub_zero, matComp_matDiag_left]
  simp [supertrace, onePortBeadFamily, beadEvenProj, portDot, zsmul_eq_mul]

theorem isUnit_portCocycle_residueBeadCycle :
    IsUnit (portCocycle (onePortBeadFamily hT r p₀ (0 : A)) (a.evenFoot p₀) p₀
      (residueBeadCycle (hT := hT) r a p₀)) := by
  rw [portCocycle_residueBeadCycle]
  exact portSign_isUnit p₀

end ResidueBeadCycle

/-! #### Concrete Artin truncations `k[X]/(X^N)` at arbitrary finite order `N ≥ 2` -/

section ArtinTrunc

/-- The finite-order Artin truncation `k[X] / (X^N)` for arbitrary `N : ℕ`. -/
abbrev ArtinTrunc (k : Type) [CommRing k] (N : ℕ) : Type :=
  Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ N}

/-- The nilpotent generator `u = X mod X^N` of `ArtinTrunc k N`. -/
def artinGen (k : Type) [CommRing k] (N : ℕ) : ArtinTrunc k N :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ N}) Polynomial.X

/-- The canonical augmentation `k[X] / (X^N) → k` sending `X ↦ 0` (for `N ≥ 1`). -/
def artinAug (k : Type) [CommRing k] (N : ℕ) (hN : 1 ≤ N) : ArtinTrunc k N →ₐ[k] k :=
  Ideal.Quotient.liftₐ (Ideal.span {(Polynomial.X : Polynomial k) ^ N})
    (Polynomial.aeval (0 : k)) fun p hp => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
      have hN0 : N ≠ 0 := by omega
      simp [map_mul, map_pow, zero_pow hN0]

/-- Every element in the augmentation ideal of `k[X] / (X^N)` is nilpotent (`x^N = 0`). -/
theorem artinAug_ker_isNilpotent {N : ℕ} (hN : 1 ≤ N) {x : ArtinTrunc k N}
    (hx : artinAug k N hN x = 0) : IsNilpotent x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hp0 : p.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hx
  have hdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.2 hp0
  refine ⟨N, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact pow_dvd_pow_of_dvd hdvd N

/-- For any `N : ℕ` and any `s < N`, the power `u^s` is nonzero in `k[X] / (X^N)`
(over any nontrivial ring `k`). -/
theorem artinGen_pow_ne_zero [Nontrivial k] {N s : ℕ} (hs : s < N) :
    (artinGen k N) ^ s ≠ 0 := by
  intro h
  rw [artinGen, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  obtain ⟨q, hq⟩ := h
  have hc := congrArg (fun p : Polynomial k => p.coeff s) hq
  rw [Polynomial.coeff_X_pow_self, Polynomial.coeff_X_pow_mul'] at hc
  have hnot : ¬ N ≤ s := not_le_of_gt hs
  rw [ite_eq_right hnot] at hc
  exact one_ne_zero hc

/-- `2` is invertible in `ArtinTrunc k N` whenever `2` is invertible in `k`. -/
@[instance_reducible]
def artinInvertibleTwo [Invertible (2 : k)] (N : ℕ) : Invertible (2 : ArtinTrunc k N) :=
  (Invertible.map (algebraMap k (ArtinTrunc k N)) 2).copy _
    (map_ofNat (algebraMap k (ArtinTrunc k N)) 2).symm

/-- **One-port non-lifting obstruction at arbitrary finite Artin order `N ≥ 2` and arity `m`**
(`T-annular-defect.md`, Lemma X:7.4): for every `N ≥ 2`, every jet order `s < N`, every arity `m`,
every matching `a`, every port `p₀ : Fin (2 * m)`, and every curved bead family `F` over
`k[X]/(X^N)` for the one-port displacement `η = u^s`, no cycle `z` (`dTot F z ∈ curvedRelations F`)
can lift a residue cycle whose `T_{e,p₀}`-pairing is a unit (such as `[1_a[]]` or the residue
bead cycle `E_{00}[] - E_{10}[X_{p₀} E_{00}]`). -/
theorem onePort_nonlifting_artin [Nontrivial k] [Invertible (2 : k)]
    {m N s : ℕ} (hN : 2 ≤ N) (hs : s < N)
    {r : Matching m} {ι : Type} [Fintype ι] [DecidableEq ι]
    (p₀ : Fin (2 * m))
    (F : CurvedBeadFamily (A := ArtinTrunc k N) hT r
      (onePortWeight p₀ ((artinGen k N) ^ s)) ι)
    (e : Matching.Evens m) (z : CurvedChains F)
    (hz : dTot F z ∈ curvedRelations F)
    (hu : IsUnit (artinAug k N (by omega) (portCocycle F e p₀ z))) : False := by
  let _ : Invertible (2 : ArtinTrunc k N) := artinInvertibleTwo N
  exact onePort_no_cycle_of_aug_unit (hT := hT) (artinAug k N (by omega))
    (fun _ hx => artinAug_ker_isNilpotent (by omega) hx) p₀
    (artinGen_pow_ne_zero hs) F e z hz hu

end ArtinTrunc

/-! #### Connection to `DualNumber k` and the C9 moving-wire test ring `wireDual k` -/

section DualNumberAndWireJet

/-- `2` is invertible in `DualNumber k` whenever `2` is invertible in `k`. -/
@[instance_reducible]
def dualNumberInvertibleTwo [Invertible (2 : k)] : Invertible (2 : DualNumber k) :=
  (Invertible.map (algebraMap k (DualNumber k)) 2).copy _
    (map_ofNat (algebraMap k (DualNumber k)) 2).symm

/-- Every element in the kernel of `TrivSqZeroExt.fstHom : DualNumber k → k` has square zero,
hence is nilpotent. -/
theorem dualNumber_ker_isNilpotent {x : DualNumber k}
    (hx : TrivSqZeroExt.fstHom k k k x = 0) : IsNilpotent x := by
  have hx' : TrivSqZeroExt.fst x = 0 := hx
  refine ⟨2, ?_⟩
  ext
  · simp [pow_two, hx']
  · simp [pow_two, hx']

/-- **First-jet one-port non-lifting obstruction over `DualNumber k`** (the exact `N = 2`
colour algebra `k[η]/(η^2)` of Lemma 7.4 and `T-annular-defect.md`). -/
theorem onePort_nonlifting_dualNumber [Nontrivial k] [Invertible (2 : k)]
    {m : ℕ} {r : Matching m} {ι : Type} [Fintype ι] [DecidableEq ι]
    (p₀ : Fin (2 * m))
    (F : CurvedBeadFamily (A := DualNumber k) hT r
      (onePortWeight p₀ (TrivSqZeroExt.inr (1 : k))) ι)
    (e : Matching.Evens m) (z : CurvedChains F)
    (hz : dTot F z ∈ curvedRelations F)
    (hu : IsUnit (TrivSqZeroExt.fstHom k k k (portCocycle F e p₀ z))) : False := by
  let _ : Invertible (2 : DualNumber k) := dualNumberInvertibleTwo
  have hη : (TrivSqZeroExt.inr (1 : k) : DualNumber k) ≠ 0 := by
    intro h
    have := congrArg TrivSqZeroExt.snd h
    simp at this
  exact onePort_no_cycle_of_aug_unit (hT := hT) (TrivSqZeroExt.fstHom k k k)
    (fun _ hx => dualNumber_ker_isNilpotent hx) p₀ hη F e z hz hu

/-- **C9 moving-wire test ring formulation**: over the field coefficient algebra
`Annular.wireDual k` with reduction `Annular.wireResidue k` (used in
`HeartReconstruction.detectsWireJet`), no one-port curved cycle lifts a residue cycle with
unit `T_{e,p₀}`-pairing. -/
theorem onePort_nonlifting_wireDual {K : Type} [Field K] [Invertible (2 : K)] [Algebra K R]
    {hTK : Transcendental K P.teeVal} {m : ℕ} {r : Matching m}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (p₀ : Fin (2 * m))
    (F : CurvedBeadFamily (A := (ExoticS4.Annular.wireDual K : Type)) hTK r
      (onePortWeight p₀ (TrivSqZeroExt.inr (1 : K))) ι)
    (e : Matching.Evens m) (z : CurvedChains F)
    (hz : dTot F z ∈ curvedRelations F)
    (hu : IsUnit ((ExoticS4.Annular.wireResidue K).hom (portCocycle F e p₀ z))) : False :=
  onePort_nonlifting_dualNumber (hT := hTK) p₀ F e z hz hu

end DualNumberAndWireJet

end NonLifting

end ExoticS4.Gl2.Annular

