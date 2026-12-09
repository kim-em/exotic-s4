module

public import ExoticS4.Lib.Annular.ArcTrace
public import Mathlib.LinearAlgebra.TensorProduct.Lift

/-!
# Curved bead matrix homotopy and all-order one-port non-lifting obstruction

This file formalizes components 4 and 5 of `blueprint/spikes/T-annular-defect.md`
(paper X, Lemma 7.4, lines 4399–4470, and the C9 first-jet / arbitrary-Artin-order
defect detection):

4. **Curved bead matrix homotopy**: extending `Arc₀`, `arcTrace`, and `Arc₀.euler` to any
   commutative `k`-algebra `A` with `[Invertible (2 : A)]`, we construct both the `2 × 2`
   one-port bead family and the `2^m × 2^m` all-arity multi-port full bead family for any
   port weight vector `w : Fin (2 * m) → A`, prove `B_a² = W_a · I` with
   `W_a = ∑ p, ε_p w_p X_p`, and prove the all-length curved cyclic bar homotopy
   `H_e ∘ d_tot = ∑ p, w_p • T_{e,p}` together with `T_{e,p} ∘ d_tot = 0`.
5. **One-port non-lifting obstruction**: for any augmented `k`-algebra `A` with nilpotent
   augmentation ideal `I` (including `ArtinTrunc k N = k[X]/(X^N)` for every `N ≥ 2` and
   every jet order `s < N`, as well as `wireDual k = DualNumber k` with `wireResidue k`),
   no total curved cycle at nonzero one-port displacement `η` can lift a residue cycle with
   unit `T_{e,p₀}`-pairing (such as `[1_a[]]` or the explicit all-arity residue bead cycle
   `E_{00}[] - E_{10}[X_{p₀} E_{00}]`).
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace ExoticS4.Gl2.Annular

open CategoryTheory Equiv

/-! ### Part 4a: Scalar extension of `Arc₀`, `arcTrace`, and `Arc₀.euler` -/

/-- Scalar extension of `Arc₀` morphisms to a commutative `k`-algebra `A`. -/
abbrev HomExt {R k O : Type} [Fintype O] [CommRing R] [Invertible (2 : R)]
    [CommRing k] [Algebra k R] {P : Pigments R} (A : Type) [CommRing A] [Algebra k A]
    (a b : Arc P k O) : Type :=
  A ⊗[k] ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b)

/-- Graded matrices with entries in scalar-extended `Arc₀` morphisms. -/
abbrev BeadMat {R k O : Type} [Fintype O] [CommRing R] [Invertible (2 : R)]
    [CommRing k] [Algebra k R] {P : Pigments R} (A ι : Type) [CommRing A] [Algebra k A]
    (a b : Arc P k O) : Type :=
  Matrix ι ι (HomExt A a b)

section ScalarExtension

variable {R k A O : Type} [Fintype O] [CommRing R] [Invertible (2 : R)]
  [CommRing k] [Algebra k R] [CommRing A] [Algebra k A] {P : Pigments R}

/-- `A`-bilinear categorical composition on scalar-extended `Arc₀` morphisms. -/
def compExt (a b c : Arc P k O) :
    HomExt A a b →ₗ[A] HomExt A b c →ₗ[A] HomExt A a c :=
  ((LinearMap.baseChangeHom k A _ _).comp
    (Linear.comp ((Arc₀.reduce P k O).obj a) ((Arc₀.reduce P k O).obj b)
      ((Arc₀.reduce P k O).obj c))).liftBaseChange A

@[simp] theorem compExt_tmul {a b c : Arc P k O} (r₁ r₂ : A)
    (f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b)
    (g : (Arc₀.reduce P k O).obj b ⟶ (Arc₀.reduce P k O).obj c) :
    compExt a b c (r₁ ⊗ₜ[k] f) (r₂ ⊗ₜ[k] g) = (r₁ * r₂) ⊗ₜ[k] (f ≫ g) := by
  change (r₁ • (Linear.comp _ _ _ f).baseChange A) (r₂ ⊗ₜ[k] g) = _
  simp [TensorProduct.smul_tmul']

/-- Scalar-extended object identity. -/
def idExt (a : Arc P k O) : HomExt A a a :=
  (1 : A) ⊗ₜ[k] 𝟙 ((Arc₀.reduce P k O).obj a)

/-- Scalar-extended point dot. -/
def dotExt (a : Arc P k O) (p : O) : HomExt A a a :=
  (1 : A) ⊗ₜ[k] Arc₀.dot₀ a p

theorem compExt_assoc {a b c d : Arc P k O}
    (f : HomExt A a b) (g : HomExt A b c) (h : HomExt A c d) :
    compExt a c d (compExt a b c f g) h = compExt a b d f (compExt b c d g h) := by
  induction f using TensorProduct.inductionOn with
  | tmul r₁ f₀ =>
    induction g using TensorProduct.inductionOn with
    | tmul r₂ g₀ =>
      induction h using TensorProduct.inductionOn with
      | tmul r₃ h₀ => simp [mul_assoc, Category.assoc]
      | add h₁ h₂ ih₁ ih₂ => simp only [map_add]; rw [ih₁, ih₂]
    | add g₁ g₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply]; rw [ih₁, ih₂]
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply]; rw [ih₁, ih₂]

@[simp] theorem idExt_compExt {a b : Arc P k O} (f : HomExt A a b) :
    compExt a a b (idExt a) f = f := by
  induction f using TensorProduct.inductionOn with
  | tmul r f₀ => simp [idExt]
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂]

@[simp] theorem compExt_idExt {a b : Arc P k O} (f : HomExt A a b) :
    compExt a b b f (idExt b) = f := by
  induction f using TensorProduct.inductionOn with
  | tmul r f₀ => simp [idExt]
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, LinearMap.add_apply, ih₁, ih₂]

theorem dotExt_natural {a b : Arc P k O} (p : O) (f : HomExt A a b) :
    compExt a a b (dotExt a p) f = compExt a b b f (dotExt b p) := by
  induction f using TensorProduct.inductionOn with
  | tmul r f₀ => simp [dotExt, Arc₀.dot₀_natural]
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, LinearMap.add_apply, ih₁, ih₂]

variable (hT : Transcendental k P.teeVal)

/-- `A`-linear extension of the cyclic disk trace `Arc₀.arcTrace e`. -/
def arcTraceExt (e : O) (a : Arc P k O) : HomExt A a a →ₗ[A] A :=
  ((Algebra.linearMap k A).comp (Arc₀.arcTrace hT e a)).liftBaseChange A

@[simp] theorem arcTraceExt_tmul (e : O) (a : Arc P k O) (r : A)
    (f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj a) :
    arcTraceExt hT e a (r ⊗ₜ[k] f) = r * algebraMap k A (Arc₀.arcTrace hT e a f) :=
  rfl

theorem arcTraceExt_dotExt [DecidableEq O] (e : O) (a : Arc P k O) (p : O) :
    arcTraceExt (A := A) hT e a (dotExt a p) = if p = e then 1 else 0 := by
  rw [dotExt, arcTraceExt_tmul, one_mul, Arc₀.arcTrace_dot₀]
  split_ifs <;> simp

@[simp] theorem arcTraceExt_dotExt_self (e : O) (a : Arc P k O) :
    arcTraceExt (A := A) hT e a (dotExt a e) = 1 := by
  classical
  simp [arcTraceExt_dotExt]

/-- Cyclicity of the scalar-extended disk trace `arcTraceExt e`. -/
theorem arcTraceExt_cyclic (e : O) (a b : Arc P k O)
    (f : HomExt A a b) (g : HomExt A b a) :
    arcTraceExt hT e a (compExt a b a f g) = arcTraceExt hT e b (compExt b a b g f) := by
  induction f using TensorProduct.inductionOn with
  | tmul r₁ f₀ =>
    induction g using TensorProduct.inductionOn with
    | tmul r₂ g₀ =>
      simp only [compExt_tmul, arcTraceExt_tmul]
      rw [mul_comm r₁ r₂, Arc₀.arcTrace_cyclic hT e a b f₀ g₀]
    | add g₁ g₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, LinearMap.add_apply, map_add, ih₁, ih₂]
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, ih₁, ih₂]

/-- `A`-linear Euler derivation on `HomExt`, requiring only `[Invertible (2 : A)]`. -/
def eulerExt [Invertible (2 : A)] (a b : Arc P k O) :
    HomExt A a b →ₗ[A] HomExt A a b :=
  ((Arc₀.dotted₀Basis hT a b).constr k fun S =>
    ((Arc₀.degree a b S : A) * ⅟(2 : A)) • ((1 : A) ⊗ₜ[k] Arc₀.dotted₀ hT a b S)).liftBaseChange A

theorem eulerExt_tmul_dotted₀ [Invertible (2 : A)] (a b : Arc P k O) (r : A)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    eulerExt hT a b (r ⊗ₜ[k] Arc₀.dotted₀ hT a b S) =
      ((Arc₀.degree a b S : A) * ⅟(2 : A)) • (r ⊗ₜ[k] Arc₀.dotted₀ hT a b S) := by
  have hS : Arc₀.dotted₀ hT a b S = Arc₀.dotted₀Basis hT a b S :=
    (Module.Basis.mk_apply _ _ S).symm
  rw [eulerExt, LinearMap.liftBaseChange_tmul, hS, Module.Basis.constr_basis, ← hS,
    TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

theorem eulerExt_tmul_of_mem_homDeg [Invertible (2 : A)] (a b : Arc P k O) {q : ℤ} (r : A)
    {f : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b}
    (hf : f ∈ Arc₀.homDeg hT a b q) :
    eulerExt hT a b (r ⊗ₜ[k] f) = ((q : A) * ⅟(2 : A)) • (r ⊗ₜ[k] f) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨S, hS⟩, rfl⟩ := hx
    rw [eulerExt_tmul_dotted₀, hS]
  | zero => simp
  | add x y _ _ hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, smul_add]
  | smul c x _ hx =>
    have hsm : r ⊗ₜ[k] (c • x) = algebraMap k A c • (r ⊗ₜ[k] x) := by
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, TensorProduct.smul_tmul', smul_eq_mul]
    rw [hsm, map_smul, hx, smul_comm]

@[simp] theorem eulerExt_idExt [Invertible (2 : A)] (a : Arc P k O) :
    eulerExt (A := A) hT a a (idExt a) = 0 := by
  rw [idExt, eulerExt_tmul_of_mem_homDeg hT a a 1 (Arc₀.id_mem_homDeg hT a)]
  simp

@[simp] theorem eulerExt_dotExt [Invertible (2 : A)] (a : Arc P k O) (p : O) :
    eulerExt (A := A) hT a a (dotExt a p) = dotExt a p := by
  rw [dotExt, eulerExt_tmul_of_mem_homDeg hT a a 1 (Arc₀.dot₀_mem_homDeg hT a p)]
  simp

/-- **Leibniz rule** for the `A`-linear Euler derivation `eulerExt`. -/
theorem eulerExt_compExt [Invertible (2 : A)] (a b c : Arc P k O)
    (f : HomExt A a b) (g : HomExt A b c) :
    eulerExt hT a c (compExt a b c f g) =
      compExt a b c (eulerExt hT a b f) g + compExt a b c f (eulerExt hT b c g) := by
  induction f using TensorProduct.inductionOn with
  | tmul r₁ f₀ =>
    induction g using TensorProduct.inductionOn with
    | tmul r₂ g₀ =>
      have hbasis : ∀ (x : (Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b)
          (y : (Arc₀.reduce P k O).obj b ⟶ (Arc₀.reduce P k O).obj c),
          eulerExt hT a c (compExt a b c (r₁ ⊗ₜ[k] x) (r₂ ⊗ₜ[k] y)) =
            compExt a b c (eulerExt hT a b (r₁ ⊗ₜ[k] x)) (r₂ ⊗ₜ[k] y) +
              compExt a b c (r₁ ⊗ₜ[k] x) (eulerExt hT b c (r₂ ⊗ₜ[k] y)) := by
        let L : ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) →ₗ[k]
            ((Arc₀.reduce P k O).obj b ⟶ (Arc₀.reduce P k O).obj c) →ₗ[k]
              HomExt A a c :=
          LinearMap.mk₂ k (fun x y => eulerExt hT a c (compExt a b c (r₁ ⊗ₜ[k] x) (r₂ ⊗ₜ[k] y)))
            (fun x₁ x₂ y => by simp [TensorProduct.tmul_add])
            (fun c₀ x y => by simp [TensorProduct.tmul_smul])
            (fun x y₁ y₂ => by simp [TensorProduct.tmul_add])
            (fun c₀ x y => by simp [TensorProduct.tmul_smul])
        let Rmap : ((Arc₀.reduce P k O).obj a ⟶ (Arc₀.reduce P k O).obj b) →ₗ[k]
            ((Arc₀.reduce P k O).obj b ⟶ (Arc₀.reduce P k O).obj c) →ₗ[k]
              HomExt A a c :=
          LinearMap.mk₂ k (fun x y =>
              compExt a b c (eulerExt hT a b (r₁ ⊗ₜ[k] x)) (r₂ ⊗ₜ[k] y) +
                compExt a b c (r₁ ⊗ₜ[k] x) (eulerExt hT b c (r₂ ⊗ₜ[k] y)))
            (fun x₁ x₂ y => by
              simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply]; abel)
            (fun c₀ x y => by simp [TensorProduct.tmul_smul, smul_add])
            (fun x y₁ y₂ => by simp only [TensorProduct.tmul_add, map_add]; abel)
            (fun c₀ x y => by simp [TensorProduct.tmul_smul, smul_add])
        have heq : L = Rmap := by
          refine (Arc₀.dotted₀Basis hT a b).ext fun S =>
            (Arc₀.dotted₀Basis hT b c).ext fun S' => ?_
          simp only [Arc₀.dotted₀Basis, Module.Basis.mk_apply]
          change eulerExt hT a c (compExt a b c (r₁ ⊗ₜ[k] Arc₀.dotted₀ hT a b S)
              (r₂ ⊗ₜ[k] Arc₀.dotted₀ hT b c S')) =
            compExt a b c (eulerExt hT a b (r₁ ⊗ₜ[k] Arc₀.dotted₀ hT a b S))
              (r₂ ⊗ₜ[k] Arc₀.dotted₀ hT b c S') +
            compExt a b c (r₁ ⊗ₜ[k] Arc₀.dotted₀ hT a b S)
              (eulerExt hT b c (r₂ ⊗ₜ[k] Arc₀.dotted₀ hT b c S'))
          rw [compExt_tmul,
            eulerExt_tmul_of_mem_homDeg hT a c _ (Arc₀.dotted₀_comp_mem hT a b c S S'),
            eulerExt_tmul_dotted₀, eulerExt_tmul_dotted₀,
            map_smul, LinearMap.smul_apply, map_smul, compExt_tmul, ← add_smul,
            Int.cast_add, add_mul]
        exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun heq x) y
      exact hbasis f₀ g₀
    | add g₁ g₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]; abel

end ScalarExtension

/-! ### Part 4b: Graded matrix algebra and supertrace -/

section GradedMatrix

variable {R k A O ι : Type} [Fintype O] [Fintype ι]
  [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  [CommRing A] [Algebra k A] {P : Pigments R}

/-- Matrix composition `(g ∘ f)_{ij} = ∑_l f_{lj} ≫ g_{il}` for `f : a → b`, `g : b → c`. -/
def matComp {a b c : Arc P k O} (g : BeadMat A ι b c) (f : BeadMat A ι a b) :
    BeadMat A ι a c :=
  fun i j => ∑ l : ι, compExt a b c (f l j) (g i l)

/-- Identity matrix on object `a`. -/
def matId [DecidableEq ι] (a : Arc P k O) : BeadMat A ι a a :=
  Matrix.diagonal fun _ => idExt a

/-- Diagonal matrix with constant entry `x : HomExt a a`. -/
def matDiag [DecidableEq ι] {a : Arc P k O} (x : HomExt A a a) : BeadMat A ι a a :=
  Matrix.diagonal fun _ => x

theorem matComp_assoc {a b c d : Arc P k O}
    (h : BeadMat A ι c d) (g : BeadMat A ι b c) (f : BeadMat A ι a b) :
    matComp (matComp h g) f = matComp h (matComp g f) := by
  ext i j
  simp only [matComp, map_sum, LinearMap.sum_apply, compExt_assoc]
  rw [Finset.sum_comm]

theorem matComp_add_left {a b c : Arc P k O}
    (g₁ g₂ : BeadMat A ι b c) (f : BeadMat A ι a b) :
    matComp (g₁ + g₂) f = matComp g₁ f + matComp g₂ f := by
  ext i j
  simp [matComp, Finset.sum_add_distrib]

theorem matComp_add_right {a b c : Arc P k O}
    (g : BeadMat A ι b c) (f₁ f₂ : BeadMat A ι a b) :
    matComp g (f₁ + f₂) = matComp g f₁ + matComp g f₂ := by
  ext i j
  simp [matComp, Finset.sum_add_distrib]

theorem matComp_sub_left {a b c : Arc P k O}
    (g₁ g₂ : BeadMat A ι b c) (f : BeadMat A ι a b) :
    matComp (g₁ - g₂) f = matComp g₁ f - matComp g₂ f := by
  ext i j
  simp [matComp, Finset.sum_sub_distrib]

theorem matComp_sub_right {a b c : Arc P k O}
    (g : BeadMat A ι b c) (f₁ f₂ : BeadMat A ι a b) :
    matComp g (f₁ - f₂) = matComp g f₁ - matComp g f₂ := by
  ext i j
  simp [matComp, Finset.sum_sub_distrib]

theorem matComp_neg_left {a b c : Arc P k O}
    (g : BeadMat A ι b c) (f : BeadMat A ι a b) :
    matComp (-g) f = -matComp g f := by
  ext i j
  simp [matComp]

theorem matComp_neg_right {a b c : Arc P k O}
    (g : BeadMat A ι b c) (f : BeadMat A ι a b) :
    matComp g (-f) = -matComp g f := by
  ext i j
  simp [matComp]

theorem matComp_smul_left {a b c : Arc P k O} (r : A)
    (g : BeadMat A ι b c) (f : BeadMat A ι a b) :
    matComp (r • g) f = r • matComp g f := by
  ext i j
  simp [matComp, Finset.smul_sum]

theorem matComp_smul_right {a b c : Arc P k O} (r : A)
    (g : BeadMat A ι b c) (f : BeadMat A ι a b) :
    matComp g (r • f) = r • matComp g f := by
  ext i j
  simp [matComp, Finset.smul_sum]

@[simp] theorem matComp_zero_left {a b c : Arc P k O} (f : BeadMat A ι a b) :
    matComp (0 : BeadMat A ι b c) f = 0 := by
  ext i j; simp [matComp]

@[simp] theorem matComp_zero_right {a b c : Arc P k O} (g : BeadMat A ι b c) :
    matComp g (0 : BeadMat A ι a b) = 0 := by
  ext i j; simp [matComp]

theorem matComp_matDiag_right [DecidableEq ι] {a b : Arc P k O} (f : BeadMat A ι a b)
    (x : HomExt A a a) :
    matComp f (matDiag x) = fun i j => compExt a a b x (f i j) := by
  ext i j
  simp only [matComp, matDiag]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

theorem matComp_matDiag_left [DecidableEq ι] {a b : Arc P k O} (x : HomExt A b b)
    (f : BeadMat A ι a b) :
    matComp (matDiag x) f = fun i j => compExt a b b (f i j) x := by
  ext i j
  simp only [matComp, matDiag]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    simp [Ne.symm hl]
  · simp

/-- Multiplication by `(-1)^p` for a boolean parity `p`. -/
def paritySign {M : Type*} [Neg M] (p : Bool) (x : M) : M :=
  if p then -x else x

/-- Koszul sign `(-1)^{pq}` for two boolean parities `p, q`. -/
def koszulSign {M : Type*} [Neg M] (p q : Bool) (x : M) : M :=
  if p && q then -x else x

@[simp] theorem paritySign_false {M : Type*} [Neg M] (x : M) : paritySign false x = x := rfl
@[simp] theorem paritySign_true {M : Type*} [Neg M] (x : M) : paritySign true x = -x := rfl

theorem paritySign_add {M : Type*} [AddCommGroup M] (p : Bool) (x y : M) :
    paritySign p (x + y) = paritySign p x + paritySign p y := by
  cases p <;> simp [paritySign]; abel

theorem paritySign_sub {M : Type*} [AddCommGroup M] (p : Bool) (x y : M) :
    paritySign p (x - y) = paritySign p x - paritySign p y := by
  cases p <;> simp [paritySign]; abel

theorem paritySign_neg {M : Type*} [AddCommGroup M] (p : Bool) (x : M) :
    paritySign p (-x) = -paritySign p x := by
  cases p <;> simp [paritySign]

theorem paritySign_smul {M : Type*} [AddCommGroup M] [Module A M] (p : Bool) (r : A) (x : M) :
    paritySign p (r • x) = r • paritySign p x := by
  cases p <;> simp [paritySign]

theorem paritySign_zero {M : Type*} [AddCommGroup M] (p : Bool) :
    paritySign p (0 : M) = 0 := by
  cases p <;> simp [paritySign]

theorem koszulSign_add {M : Type*} [AddCommGroup M] (p q : Bool) (x y : M) :
    koszulSign p q (x + y) = koszulSign p q x + koszulSign p q y := by
  cases p <;> cases q <;> simp [koszulSign]; abel

theorem koszulSign_sub {M : Type*} [AddCommGroup M] (p q : Bool) (x y : M) :
    koszulSign p q (x - y) = koszulSign p q x - koszulSign p q y := by
  cases p <;> cases q <;> simp [koszulSign]; abel

theorem koszulSign_neg {M : Type*} [AddCommGroup M] (p q : Bool) (x : M) :
    koszulSign p q (-x) = -koszulSign p q x := by
  cases p <;> cases q <;> simp [koszulSign]

theorem koszulSign_zero {M : Type*} [AddCommGroup M] (p q : Bool) :
    koszulSign p q (0 : M) = 0 := by
  cases p <;> cases q <;> simp [koszulSign]

/-- Homogeneity of parity `p` for a matrix on a parity-graded index set `(ι, par)`. -/
def IsHomog (par : ι → Bool) (p : Bool) {a b : Arc P k O} (f : BeadMat A ι a b) : Prop :=
  ∀ i j : ι, (par i != par j) ≠ p → f i j = 0

theorem isHomog_matComp {par : ι → Bool} {p q : Bool} {a b c : Arc P k O}
    {g : BeadMat A ι b c} {f : BeadMat A ι a b}
    (hg : IsHomog par q g) (hf : IsHomog par p f) :
    IsHomog par (xor p q) (matComp g f) := by
  intro i j hij
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : (par l != par j) = p
  · have h2 : (par i != par l) ≠ q := by
      intro h2
      apply hij
      cases hpi : par i <;> cases hpj : par j <;> cases hpl : par l <;>
        cases p <;> cases q <;> simp_all
    rw [hg i l h2, map_zero]
  · rw [hf l j h1, map_zero, LinearMap.zero_apply]

omit [Fintype ι] in
theorem isHomog_matDiag [DecidableEq ι] (par : ι → Bool) {a : Arc P k O} (x : HomExt A a a) :
    IsHomog par false (matDiag x) := by
  intro i j hij
  have hne : i ≠ j := by
    intro h
    subst h
    exact hij (by simp)
  simp [matDiag, hne]

omit [Fintype ι] in
theorem isHomog_add {par : ι → Bool} {p : Bool} {a b : Arc P k O}
    {f g : BeadMat A ι a b} (hf : IsHomog par p f) (hg : IsHomog par p g) :
    IsHomog par p (f + g) := fun i j h => by
  simp [hf i j h, hg i j h]

omit [Fintype ι] in
theorem isHomog_sub {par : ι → Bool} {p : Bool} {a b : Arc P k O}
    {f g : BeadMat A ι a b} (hf : IsHomog par p f) (hg : IsHomog par p g) :
    IsHomog par p (f - g) := fun i j h => by
  simp [hf i j h, hg i j h]

omit [Fintype ι] in
theorem isHomog_paritySign {par : ι → Bool} {p q : Bool} {a b : Arc P k O}
    {f : BeadMat A ι a b} (hf : IsHomog par p f) :
    IsHomog par p (paritySign q f) := by
  cases q with
  | false => exact hf
  | true => intro i j h; simp [paritySign, hf i j h]

/-- Entrywise `A`-linear Euler derivation on matrices. -/
def eulerMat (hT : Transcendental k P.teeVal) [Invertible (2 : A)] {a b : Arc P k O}
    (f : BeadMat A ι a b) : BeadMat A ι a b :=
  fun i j => eulerExt hT a b (f i j)

omit [Fintype ι] in
theorem eulerMat_add (hT : Transcendental k P.teeVal) [Invertible (2 : A)] {a b : Arc P k O}
    (f g : BeadMat A ι a b) :
    eulerMat hT (f + g) = eulerMat hT f + eulerMat hT g := by
  ext i j; simp [eulerMat]

omit [Fintype ι] in
theorem eulerMat_sub (hT : Transcendental k P.teeVal) [Invertible (2 : A)] {a b : Arc P k O}
    (f g : BeadMat A ι a b) :
    eulerMat hT (f - g) = eulerMat hT f - eulerMat hT g := by
  ext i j; simp [eulerMat]

omit [Fintype ι] in
theorem eulerMat_paritySign (hT : Transcendental k P.teeVal) [Invertible (2 : A)]
    {a b : Arc P k O} (p : Bool) (f : BeadMat A ι a b) :
    eulerMat hT (paritySign p f) = paritySign p (eulerMat hT f) := by
  cases p <;> ext i j <;> simp [eulerMat, paritySign]

theorem eulerMat_matComp (hT : Transcendental k P.teeVal) [Invertible (2 : A)]
    {a b c : Arc P k O} (g : BeadMat A ι b c) (f : BeadMat A ι a b) :
    eulerMat hT (matComp g f) = matComp (eulerMat hT g) f + matComp g (eulerMat hT f) := by
  ext i j
  simp only [eulerMat, matComp, map_sum, eulerExt_compExt, Matrix.add_apply,
    Finset.sum_add_distrib]
  rw [add_comm]

omit [Fintype ι] in
theorem eulerMat_matDiag [DecidableEq ι] (hT : Transcendental k P.teeVal) [Invertible (2 : A)]
    {a : Arc P k O} (x : HomExt A a a) :
    eulerMat hT (matDiag (ι := ι) x) = matDiag (ι := ι) (eulerExt hT a a x) := by
  ext i j
  by_cases h : i = j <;> simp [eulerMat, matDiag, h]

omit [Fintype ι] in
theorem isHomog_eulerMat (hT : Transcendental k P.teeVal) [Invertible (2 : A)]
    {par : ι → Bool} {p : Bool} {a b : Arc P k O} {f : BeadMat A ι a b}
    (hf : IsHomog par p f) : IsHomog par p (eulerMat hT f) := fun i j h => by
  simp [eulerMat, hf i j h]

/-- Graded matrix supertrace `str_{λ_e}` formed from `arcTraceExt hT e`. -/
def supertrace (hT : Transcendental k P.teeVal) (par : ι → Bool) (e : O) (a : Arc P k O)
    (f : BeadMat A ι a a) : A :=
  ∑ i : ι, paritySign (par i) (arcTraceExt hT e a (f i i))

theorem supertrace_add (hT : Transcendental k P.teeVal) (par : ι → Bool) (e : O)
    (a : Arc P k O) (f g : BeadMat A ι a a) :
    supertrace hT par e a (f + g) = supertrace hT par e a f + supertrace hT par e a g := by
  simp [supertrace, paritySign_add, Finset.sum_add_distrib]

theorem supertrace_sub (hT : Transcendental k P.teeVal) (par : ι → Bool) (e : O)
    (a : Arc P k O) (f g : BeadMat A ι a a) :
    supertrace hT par e a (f - g) = supertrace hT par e a f - supertrace hT par e a g := by
  simp [supertrace, paritySign_sub, Finset.sum_sub_distrib]

theorem supertrace_neg (hT : Transcendental k P.teeVal) (par : ι → Bool) (e : O)
    (a : Arc P k O) (f : BeadMat A ι a a) :
    supertrace hT par e a (-f) = -supertrace hT par e a f := by
  simp [supertrace, paritySign_neg]

theorem supertrace_paritySign (hT : Transcendental k P.teeVal) (par : ι → Bool) (e : O)
    (a : Arc P k O) (p : Bool) (f : BeadMat A ι a a) :
    supertrace hT par e a (paritySign p f) = paritySign p (supertrace hT par e a f) := by
  cases p <;> simp [paritySign, supertrace_neg]

theorem supertrace_smul (hT : Transcendental k P.teeVal) (par : ι → Bool) (e : O)
    (a : Arc P k O) (r : A) (f : BeadMat A ι a a) :
    supertrace hT par e a (r • f) = r * supertrace hT par e a f := by
  simp only [supertrace, Matrix.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases par i <;> simp [paritySign]

/-- **Graded cyclicity of `supertrace`**: for homogeneous matrices `f : a → b` of parity `p`
and `g : b → a` of parity `q`, `str_e(g ∘ f) = (-1)^{pq} str_e(f ∘ g)`. -/
theorem supertrace_cyclic (hT : Transcendental k P.teeVal) (par : ι → Bool) (e : O)
    {a b : Arc P k O} {p q : Bool} {g : BeadMat A ι b a} {f : BeadMat A ι a b}
    (hg : IsHomog par q g) (hf : IsHomog par p f) :
    supertrace hT par e a (matComp g f) = koszulSign p q (supertrace hT par e b (matComp f g)) := by
  have hterm : ∀ i j : ι,
      paritySign (par i) (arcTraceExt hT e a (compExt a b a (f j i) (g i j))) =
        koszulSign p q
          (paritySign (par j) (arcTraceExt hT e b (compExt b a b (g i j) (f j i)))) := by
    intro i j
    by_cases h1 : (par j != par i) = p
    · by_cases h2 : (par i != par j) = q
      · rw [arcTraceExt_cyclic hT e a b (f j i) (g i j)]
        cases hpi : par i <;> cases hpj : par j <;> cases p <;> cases q <;>
          simp_all [paritySign, koszulSign]
      · rw [hg i j h2, map_zero, map_zero, map_zero, LinearMap.zero_apply, map_zero,
          paritySign_zero, paritySign_zero, koszulSign_zero]
    · rw [hf j i h1, map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero,
        paritySign_zero, paritySign_zero, koszulSign_zero]
  simp only [supertrace, matComp, map_sum]
  have hsum_par : ∀ (s : Finset ι) (x : ι → A) (c : Bool),
      paritySign c (∑ j ∈ s, x j) = ∑ j ∈ s, paritySign c (x j) := by
    intro s x c
    cases c <;> simp [paritySign]
  have hsum_kos : ∀ (s : Finset ι) (x : ι → A),
      koszulSign p q (∑ j ∈ s, x j) = ∑ j ∈ s, koszulSign p q (x j) := by
    intro s x
    cases p <;> cases q <;> simp [koszulSign]
  simp_rw [hsum_par, hsum_kos]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hterm i j

end GradedMatrix

/-! ### Part 4c: Port potential and curved bead families (one-port and all-arity full) -/

section CurvedBeads

variable {R k A : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  [CommRing A] [Algebra k A] {P : Pigments R}

/-- Alternating port sign: `-1` on even (incoming) feet and `+1` on odd (outgoing) feet,
so the potential on an arc from even foot `u` to odd foot `a.σ u` has coefficient
`w (a.σ u) - w u`. -/
def portSign {m : ℕ} (i : Fin (2 * m)) : ℤ :=
  if Even i.val then -1 else 1

@[simp] theorem portSign_even {m : ℕ} (i : Fin (2 * m)) (hi : Even i.val) :
    portSign i = -1 := by
  simp [portSign, hi]

@[simp] theorem portSign_odd {m : ℕ} (i : Fin (2 * m)) (hi : ¬ Even i.val) :
    portSign i = 1 := by
  simp [portSign, hi]

theorem portSign_isUnit {m : ℕ} (i : Fin (2 * m)) : IsUnit ((portSign i : ℤ) : A) := by
  unfold portSign
  split_ifs
  · simp
  · simp

/-- Scalar-extended dot at port `i : Fin (2 * m)` on matching `a`. -/
def portDotExt {m : ℕ} (r a : Matching m) (i : Fin (2 * m)) :
    HomExt A (Matching.toArc P k r a) (Matching.toArc P k r a) :=
  (1 : A) ⊗ₜ[k] portDot (P := P) (k := k) r a i

/-- Naturality of scalar-extended port dots on all matching morphisms. -/
theorem portDotExt_natural {m : ℕ} (r a b : Matching m) (i : Fin (2 * m))
    (f : HomExt A (Matching.toArc P k r a) (Matching.toArc P k r b)) :
    compExt _ _ _ (portDotExt (P := P) (k := k) (A := A) r a i) f =
      compExt _ _ _ f (portDotExt (P := P) (k := k) (A := A) r b i) := by
  induction f using TensorProduct.inductionOn with
  | tmul c f₀ => simp [portDotExt, portDot_natural]
  | add f₁ f₂ ih₁ ih₂ => rw [map_add, map_add, LinearMap.add_apply, ih₁, ih₂]

/-- The port potential `W_a = ∑ p, ε_p w_p X_p` on matching `a` for port weights `w`. -/
def portPotential {m : ℕ} (r : Matching m) (w : Fin (2 * m) → A) (a : Matching m) :
    HomExt A (Matching.toArc P k r a) (Matching.toArc P k r a) :=
  ∑ i : Fin (2 * m), (portSign i • w i) ⊗ₜ[k] portDot (P := P) (k := k) r a i

/-- Dot migration identifies the port potential with the sum over arcs `∑_u (w(σ u) - w(u)) x_u`. -/
theorem portPotential_eq_sum_arcs {m : ℕ} (r : Matching m) (w : Fin (2 * m) → A) (a : Matching m) :
    portPotential (P := P) (k := k) r w a =
      ∑ u : Matching.Evens m,
        (w (a.σ u.val) - w u.val) ⊗ₜ[k] Arc₀.dot₀ (Matching.toArc P k r a) u := by
  classical
  have hsplit : ∑ i : Fin (2 * m), (portSign i • w i) ⊗ₜ[k] portDot (P := P) (k := k) r a i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => Even i.val),
        (portSign i • w i) ⊗ₜ[k] portDot (P := P) (k := k) r a i) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ Even i.val),
        (portSign i • w i) ⊗ₜ[k] portDot (P := P) (k := k) r a i) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * m) => Even i.val) _).symm
  rw [portPotential, hsplit]
  have heven : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => Even i.val),
        (portSign i • w i) ⊗ₜ[k] portDot (P := P) (k := k) r a i) =
      ∑ u : Matching.Evens m, (-w u.val) ⊗ₜ[k] Arc₀.dot₀ (Matching.toArc P k r a) u := by
    refine Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_filter.1 hi).2⟩ : Matching.Evens m))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun u _ => ⟨u.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, u.property⟩, rfl⟩) ?_
    intro i hi
    have hei : Even i.val := (Finset.mem_filter.1 hi).2
    simp [portSign_even i hei, portDot, Matching.evenFoot, dite_eq_left hei]
  have hodd : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ Even i.val),
        (portSign i • w i) ⊗ₜ[k] portDot (P := P) (k := k) r a i) =
      ∑ u : Matching.Evens m, (w (a.σ u.val)) ⊗ₜ[k] Arc₀.dot₀ (Matching.toArc P k r a) u := by
    refine Finset.sum_bij
      (fun i hi => (⟨a.σ i, (a.even_apply_iff i).2 (Finset.mem_filter.1 hi).2⟩ : Matching.Evens m))
      (fun _ _ => Finset.mem_univ _)
      (fun i₁ _ i₂ _ h => a.σ.injective (congrArg Subtype.val h))
      (fun u _ => ⟨a.σ u.val,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => (a.even_apply_iff u.val).1 h u.property⟩,
        Subtype.ext (a.σ_σ u.val)⟩) ?_
    intro i hi
    have hoi : ¬ Even i.val := (Finset.mem_filter.1 hi).2
    simp [portSign_odd i hoi, portDot, Matching.evenFoot, dite_eq_right hoi, a.σ_σ]
  rw [heven, hodd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← TensorProduct.add_tmul, neg_add_eq_sub]

theorem portPotential_natural {m : ℕ} (r : Matching m) (w : Fin (2 * m) → A) (a b : Matching m)
    (f : HomExt A (Matching.toArc P k r a) (Matching.toArc P k r b)) :
    compExt _ _ _ (portPotential (P := P) (k := k) r w a) f =
      compExt _ _ _ f (portPotential (P := P) (k := k) r w b) := by
  simp only [portPotential, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (portSign i • w i) ⊗ₜ[k] portDot (P := P) (k := k) r a i =
      (portSign i • w i) • portDotExt (P := P) (k := k) (A := A) r a i := by
    simp [portDotExt, TensorProduct.smul_tmul']
  have h2 : (portSign i • w i) ⊗ₜ[k] portDot (P := P) (k := k) r b i =
      (portSign i • w i) • portDotExt (P := P) (k := k) (A := A) r b i := by
    simp [portDotExt, TensorProduct.smul_tmul']
  rw [h1, h2, map_smul, LinearMap.smul_apply, map_smul, portDotExt_natural]

theorem eulerExt_portPotential (hT : Transcendental k P.teeVal) [Invertible (2 : A)]
    {m : ℕ} (r : Matching m) (w : Fin (2 * m) → A) (a : Matching m) :
    eulerExt hT _ _ (portPotential (P := P) (k := k) r w a) =
      portPotential (P := P) (k := k) r w a := by
  simp only [portPotential, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmem : portDot (P := P) (k := k) r a i ∈
      Arc₀.homDeg hT (Matching.toArc P k r a) (Matching.toArc P k r a) 2 :=
    Arc₀.dot₀_mem_homDeg hT _ _
  rw [eulerExt_tmul_of_mem_homDeg hT _ _ _ hmem]
  simp

/-- If all port weights are equal, the port potential cancels identically. -/
theorem portPotential_eq_zero_of_const {m : ℕ} (r : Matching m) (c : A) (a : Matching m) :
    portPotential (P := P) (k := k) r (fun _ => c) a = 0 := by
  rw [portPotential_eq_sum_arcs]
  simp

/-- A curved matrix family on `matchingDisk hT r` with curvature `B_a² = W_a · I`. -/
structure CurvedBeadFamily (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m)
    (w : Fin (2 * m) → A) (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- Parity grading of the matrix basis `ι`. -/
  par : ι → Bool
  /-- Odd curved differential matrix `B_a` on each matching `a`. -/
  diff : ∀ a : Matching m,
    BeadMat A ι (Matching.toArc P k r a) (Matching.toArc P k r a)
  /-- `B_a` is purely odd. -/
  diff_odd : ∀ a, IsHomog par true (diff a)
  /-- Curvature identity `B_a² = W_a · I`. -/
  diff_sq : ∀ a, matComp (diff a) (diff a) = matDiag (portPotential (P := P) (k := k) r w a)

/-- One-port displacement weights: `η` at port `p₀` and `0` elsewhere. -/
def onePortWeight {m : ℕ} (p₀ : Fin (2 * m)) (η : A) : Fin (2 * m) → A :=
  Function.update 0 p₀ η

theorem portPotential_onePort {m : ℕ} (r : Matching m) (p₀ : Fin (2 * m)) (η : A)
    (a : Matching m) :
    portPotential (P := P) (k := k) r (onePortWeight p₀ η) a =
      (portSign p₀ • η) ⊗ₜ[k] portDot (P := P) (k := k) r a p₀ := by
  unfold portPotential onePortWeight
  rw [Finset.sum_eq_single p₀]
  · simp
  · intro i _ hi
    simp [Function.update, hi]
  · simp

/-- The `2 × 2` curved bead matrix for a one-port displacement `η` at port `p₀`:
`B_a = [[0, ε_{p₀} η · 1_a], [X_{p₀}, 0]]`. -/
def onePortBeadDiff {m : ℕ} (r : Matching m) (p₀ : Fin (2 * m)) (η : A) (a : Matching m) :
    BeadMat A Bool (Matching.toArc P k r a) (Matching.toArc P k r a)
  | false, true => (portSign p₀ • η) ⊗ₜ[k] 𝟙 ((Arc₀.reduce P k _).obj (Matching.toArc P k r a))
  | true, false => portDotExt (P := P) (k := k) (A := A) r a p₀
  | false, false => 0
  | true, true => 0

/-- The `2 × 2` one-port curved bead family at arbitrary arity `m`. -/
def onePortBeadFamily (hT : Transcendental k P.teeVal) {m : ℕ} (r : Matching m)
    (p₀ : Fin (2 * m)) (η : A) :
    CurvedBeadFamily hT r (onePortWeight p₀ η) Bool where
  par := id
  diff := onePortBeadDiff r p₀ η
  diff_odd a i j hij := by
    cases i <;> cases j <;> simp_all [onePortBeadDiff]
  diff_sq a := by
    ext i j
    rw [portPotential_onePort]
    cases i <;> cases j <;>
      simp [matComp, matDiag, Matrix.diagonal, onePortBeadDiff, portDotExt]

/-! #### Explicit `2^m × 2^m` all-arity multi-port full bead family -/

section FullBeadFamily

variable {m : ℕ}

/-- Parity of a multi-arc bead state `s : Matching.Evens m → Bool`. -/
def stateParity (s : Matching.Evens m → Bool) : Bool :=
  decide (Odd (Finset.univ.filter fun u : Matching.Evens m => s u = true).card)

/-- Number of active (`true`) arcs strictly before `u` in state `s`. -/
def beforeCount (u : Matching.Evens m) (s : Matching.Evens m → Bool) : ℕ :=
  (Finset.univ.filter fun v : Matching.Evens m => v < u ∧ s v = true).card

/-- Koszul sign `(-1)^{beforeCount u s}` for tensoring odd arc beads. -/
def koszulBefore (u : Matching.Evens m) (s : Matching.Evens m → Bool) : ℤ :=
  (-1 : ℤ) ^ beforeCount u s

private theorem stateParity_update (s : Matching.Evens m → Bool) (u : Matching.Evens m) :
    stateParity (Function.update s u (!s u)) = !stateParity s := by
  unfold stateParity
  cases hsu : s u
  · have hset : (Finset.univ.filter fun v => Function.update s u (!false) v = true) =
        insert u (Finset.univ.filter fun v => s v = true) := by
      ext v
      by_cases hvu : v = u
      · subst hvu; simp [hsu]
      · simp [Function.update, hvu]
    have hnot : u ∉ Finset.univ.filter fun v => s v = true := by simp [hsu]
    rw [hset, Finset.card_insert_of_notMem hnot]
    by_cases hodd : Odd (Finset.univ.filter fun v => s v = true).card
    · have hev : ¬ Odd ((Finset.univ.filter fun v => s v = true).card + 1) := by
        rintro ⟨t', ht'⟩
        rcases hodd with ⟨t, ht⟩
        omega
      simp [hodd, hev]
    · have hodd' : Odd ((Finset.univ.filter fun v => s v = true).card + 1) := by
        rw [Nat.not_odd_iff_even] at hodd
        rcases hodd with ⟨t, ht⟩
        exact ⟨t, by omega⟩
      simp [hodd, hodd']
  · have hset : insert u (Finset.univ.filter fun v => Function.update s u false v = true) =
        Finset.univ.filter fun v => s v = true := by
      ext v
      by_cases hvu : v = u
      · subst hvu; simp [hsu]
      · simp [Function.update, hvu]
    have hnot : u ∉ Finset.univ.filter fun v => Function.update s u false v = true := by
      simp
    have hcard : (Finset.univ.filter fun v => Function.update s u false v = true).card + 1 =
        (Finset.univ.filter fun v => s v = true).card := by
      rw [← hset, Finset.card_insert_of_notMem hnot]
    by_cases hodd : Odd (Finset.univ.filter fun v => s v = true).card
    · have hev : ¬ Odd (Finset.univ.filter fun v => Function.update s u false v = true).card := by
        rintro ⟨t', ht'⟩
        rcases hodd with ⟨t, ht⟩
        omega
      rw [Bool.not_true, decide_eq_false hev, decide_eq_true hodd]
      rfl
    · have hodd' : Odd (Finset.univ.filter fun v => Function.update s u false v = true).card := by
        rw [Nat.not_odd_iff_even] at hodd
        rcases hodd with ⟨t, ht⟩
        have ht1 : 1 ≤ t := by omega
        exact ⟨t - 1, by omega⟩
      rw [Bool.not_true, decide_eq_true hodd', decide_eq_false hodd]
      rfl

private theorem beforeCount_update_of_le {u v : Matching.Evens m} (huv : u ≤ v)
    (s : Matching.Evens m → Bool) :
    beforeCount u (Function.update s v (!s v)) = beforeCount u s := by
  unfold beforeCount
  congr 1
  ext x
  by_cases hxv : x = v
  · subst hxv
    have hlt : ¬ x < u := not_lt_of_ge huv
    simp [hlt]
  · simp [Function.update, hxv]

private theorem koszulBefore_update_of_lt {u v : Matching.Evens m} (hvu : v < u)
    (s : Matching.Evens m → Bool) :
    koszulBefore u (Function.update s v (!s v)) = -koszulBefore u s := by
  unfold koszulBefore beforeCount
  cases hsv : s v
  · have hset : (Finset.univ.filter fun x => x < u ∧ Function.update s v (!false) x = true) =
        insert v (Finset.univ.filter fun x => x < u ∧ s x = true) := by
      ext x
      by_cases hxv : x = v
      · subst hxv; simp [hvu, hsv]
      · simp [Function.update, hxv]
    have hnot : v ∉ Finset.univ.filter fun x => x < u ∧ s x = true := by simp [hsv]
    rw [hset, Finset.card_insert_of_notMem hnot, pow_succ]
    ring
  · have hset :
        insert v (Finset.univ.filter fun x => x < u ∧ Function.update s v (!true) x = true) =
        Finset.univ.filter fun x => x < u ∧ s x = true := by
      ext x
      by_cases hxv : x = v
      · subst hxv; simp [hvu, hsv]
      · simp [Function.update, hxv]
    have hnot :
        v ∉ Finset.univ.filter fun x => x < u ∧ Function.update s v (!true) x = true := by
      simp
    have hcard :
        (Finset.univ.filter fun x => x < u ∧ Function.update s v (!true) x = true).card + 1 =
        (Finset.univ.filter fun x => x < u ∧ s x = true).card := by
      rw [← hset, Finset.card_insert_of_notMem hnot]
    rw [← hcard, pow_succ]
    ring

/-- The entry of the `u`-th arc bead at state `s`. -/
def arcBeadEntry (r : Matching m) (w : Fin (2 * m) → A) (a : Matching m)
    (u : Matching.Evens m) (s : Matching.Evens m → Bool) :
    HomExt A (Matching.toArc P k r a) (Matching.toArc P k r a) :=
  if s u = false then
    (w (a.σ u.val) - w u.val) ⊗ₜ[k] 𝟙 ((Arc₀.reduce P k _).obj (Matching.toArc P k r a))
  else
    dotExt (P := P) (k := k) (A := A) (Matching.toArc P k r a) u

/-- The `u`-th arc bead summand in the `2^m × 2^m` full bead matrix. -/
def arcBeadTerm (r : Matching m) (w : Fin (2 * m) → A) (a : Matching m)
    (u : Matching.Evens m) :
    BeadMat A (Matching.Evens m → Bool)
      (Matching.toArc P k r a) (Matching.toArc P k r a) :=
  fun s t =>
    if t = Function.update s u (!s u) then
      koszulBefore u s • arcBeadEntry (P := P) (k := k) r w a u s
    else 0

private theorem arcBeadEntry_comm (r : Matching m) (w : Fin (2 * m) → A) (a : Matching m)
    (u v : Matching.Evens m) (s₁ s₂ : Matching.Evens m → Bool) :
    compExt _ _ _ (arcBeadEntry (P := P) (k := k) r w a v s₂)
        (arcBeadEntry (P := P) (k := k) r w a u s₁) =
      compExt _ _ _ (arcBeadEntry (P := P) (k := k) r w a u s₁)
        (arcBeadEntry (P := P) (k := k) r w a v s₂) := by
  unfold arcBeadEntry
  split_ifs
  · simp [mul_comm]
  · simp [dotExt]
  · simp [dotExt]
  · exact dotExt_natural v (dotExt (Matching.toArc P k r a) u)

private theorem arcBeadTerm_sq (r : Matching m) (w : Fin (2 * m) → A) (a : Matching m)
    (u : Matching.Evens m) :
    matComp (arcBeadTerm (P := P) (k := k) r w a u) (arcBeadTerm (P := P) (k := k) r w a u) =
      matDiag ((w (a.σ u.val) - w u.val) ⊗ₜ[k] Arc₀.dot₀ (Matching.toArc P k r a) u) := by
  ext s t
  simp only [matComp, arcBeadTerm, matDiag, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single (Function.update s u (!s u))]
  · have hupd : Function.update (Function.update s u (!s u)) u (!(Function.update s u (!s u) u)) =
        s := by
      ext x
      by_cases hxu : x = u
      · subst hxu; simp
      · simp [Function.update, hxu]
    rw [ite_eq_left rfl, hupd]
    by_cases hst : s = t
    · subst hst
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have hkb : koszulBefore u (Function.update s u (!s u)) = koszulBefore u s := by
        unfold koszulBefore
        rw [beforeCount_update_of_le le_rfl]
      simp only [hkb, map_zsmul, LinearMap.smul_apply, smul_smul]
      have hsq : koszulBefore u s * koszulBefore u s = 1 := by
        unfold koszulBefore
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [hsq, one_zsmul]
      unfold arcBeadEntry
      cases s u <;> simp [dotExt]
    · simp [ite_eq_right (Ne.symm hst), ite_eq_right hst]
  · intro l _ hl
    rw [ite_eq_right hl, map_zero]
  · simp

private theorem arcBeadTerm_anticomm (r : Matching m) (w : Fin (2 * m) → A) (a : Matching m)
    {u v : Matching.Evens m} (huv : u < v) :
    matComp (arcBeadTerm (P := P) (k := k) r w a u) (arcBeadTerm (P := P) (k := k) r w a v) +
      matComp (arcBeadTerm (P := P) (k := k) r w a v) (arcBeadTerm (P := P) (k := k) r w a u) =
      0 := by
  have hne : u ≠ v := ne_of_lt huv
  ext s t
  simp only [Matrix.add_apply, Matrix.zero_apply, matComp, arcBeadTerm]
  rw [Finset.sum_eq_single (Function.update s u (!s u)),
    Finset.sum_eq_single (Function.update s v (!s v))]
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    have hcomm : Function.update (Function.update s u (!s u)) v
        (!(Function.update s u (!s u) v)) =
        Function.update (Function.update s v (!s v)) u
        (!(Function.update s v (!s v) u)) := by
      ext x
      by_cases hxu : x = u
      · subst hxu; simp [Function.update, hne]
      · by_cases hxv : x = v
        · subst hxv; simp [Function.update, hne.symm]
        · simp [Function.update, hxu, hxv]
    rw [hcomm]
    by_cases ht : t = Function.update (Function.update s v (!s v)) u
        (!(Function.update s v (!s v) u))
    · simp only [ite_eq_left ht]
      have h1 : koszulBefore v (Function.update s u (!s u)) = -koszulBefore v s :=
        koszulBefore_update_of_lt huv s
      have h2 : koszulBefore u (Function.update s v (!s v)) = koszulBefore u s := by
        unfold koszulBefore; rw [beforeCount_update_of_le (le_of_lt huv)]
      have he1 : arcBeadEntry (P := P) (k := k) r w a v (Function.update s u (!s u)) =
          arcBeadEntry (P := P) (k := k) r w a v s := by
        simp [arcBeadEntry, Function.update, hne.symm]
      have he2 : arcBeadEntry (P := P) (k := k) r w a u (Function.update s v (!s v)) =
          arcBeadEntry (P := P) (k := k) r w a u s := by
        simp [arcBeadEntry, Function.update, hne]
      simp only [h1, h2, he1, he2, neg_zsmul, map_neg, LinearMap.neg_apply, map_zsmul,
        LinearMap.smul_apply, smul_neg, smul_smul]
      rw [mul_comm (koszulBefore v s), arcBeadEntry_comm r w a u v s s, neg_add_cancel]
    · simp [ite_eq_right ht]
  · intro l _ hl; rw [ite_eq_right hl, map_zero]
  · simp
  · intro l _ hl; rw [ite_eq_right hl, map_zero]
  · simp

/-- The `2^m × 2^m` all-arity multi-port curved bead family of `T-annular-defect.md`
for arbitrary port weights `w : Fin (2 * m) → A`. -/
def fullBeadFamily (hT : Transcendental k P.teeVal) (r : Matching m) (w : Fin (2 * m) → A) :
    CurvedBeadFamily hT r w (Matching.Evens m → Bool) where
  par := stateParity
  diff a := ∑ u : Matching.Evens m, arcBeadTerm (P := P) (k := k) r w a u
  diff_odd a s t hst := by
    simp only [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    simp only [arcBeadTerm]
    split_ifs with ht
    · exfalso
      apply hst
      rw [ht, stateParity_update]
      cases stateParity s <;> decide
    · rfl
  diff_sq a := by
    have hsum_left : ∀ (S : Finset (Matching.Evens m))
        (g : BeadMat A (Matching.Evens m → Bool)
          (Matching.toArc P k r a) (Matching.toArc P k r a)),
        matComp (∑ u ∈ S, arcBeadTerm (P := P) (k := k) r w a u) g =
          ∑ u ∈ S, matComp (arcBeadTerm (P := P) (k := k) r w a u) g := by
      intro S g
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert u S hu ih => rw [Finset.sum_insert hu, matComp_add_left, ih, Finset.sum_insert hu]
    have hsum_right : ∀
        (f : BeadMat A (Matching.Evens m → Bool)
          (Matching.toArc P k r a) (Matching.toArc P k r a))
        (S : Finset (Matching.Evens m)),
        matComp f (∑ v ∈ S, arcBeadTerm (P := P) (k := k) r w a v) =
          ∑ v ∈ S, matComp f (arcBeadTerm (P := P) (k := k) r w a v) := by
      intro f S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert v S hv ih => rw [Finset.sum_insert hv, matComp_add_right, ih, Finset.sum_insert hv]
    let M (u v : Matching.Evens m) :=
      matComp (arcBeadTerm (P := P) (k := k) r w a u) (arcBeadTerm (P := P) (k := k) r w a v)
    rw [hsum_left]
    simp_rw [hsum_right]
    change ∑ u : Matching.Evens m, ∑ v : Matching.Evens m, M u v = _
    have hsplit : ∀ u : Matching.Evens m,
        ∑ v : Matching.Evens m, M u v =
          M u u + (∑ v ∈ Finset.univ.filter (fun v => u < v), M u v) +
            (∑ v ∈ Finset.univ.filter (fun v => v < u), M u v) := by
      intro u
      have h1 : ∑ v : Matching.Evens m, M u v =
          M u u + ∑ v ∈ Finset.univ.erase u, M u v := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      rw [h1, add_assoc]
      congr 1
      have h2 := (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase u)
        (fun v => u < v) (M u)).symm
      rw [h2]
      congr 1
      · congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
      · congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, not_lt]
        exact ⟨fun h => lt_of_le_of_ne h.2 h.1, fun h => ⟨ne_of_lt h, le_of_lt h⟩⟩
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hoff : (∑ u : Matching.Evens m, ∑ v ∈ Finset.univ.filter (fun v => u < v), M u v) +
        (∑ u : Matching.Evens m, ∑ v ∈ Finset.univ.filter (fun v => v < u), M u v) = 0 := by
      have hswap : (∑ u : Matching.Evens m, ∑ v ∈ Finset.univ.filter (fun v => v < u), M u v) =
          ∑ u : Matching.Evens m, ∑ v ∈ Finset.univ.filter (fun v => u < v), M v u := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun v hv => ?_
      exact arcBeadTerm_anticomm r w a (Finset.mem_filter.1 hv).2
    rw [add_assoc, hoff, add_zero, portPotential_eq_sum_arcs]
    have hdiag : ∑ u : Matching.Evens m, M u u =
        ∑ u : Matching.Evens m,
          matDiag ((w (a.σ u.val) - w u.val) ⊗ₜ[k] Arc₀.dot₀ (Matching.toArc P k r a) u) :=
      Finset.sum_congr rfl fun u _ => arcBeadTerm_sq r w a u
    rw [hdiag]
    ext s t
    by_cases hst : s = t <;> simp [matDiag, Matrix.diagonal, hst]

end FullBeadFamily

end CurvedBeads

end ExoticS4.Gl2.Annular
