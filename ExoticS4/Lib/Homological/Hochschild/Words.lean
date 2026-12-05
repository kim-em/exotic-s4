module

public import ExoticS4.Lib.Homological.DGCat.Basic

/-!
# Positive cyclic bar words

The normalized Hochschild chains relative to the object idempotents of a nonnegatively
quantum graded category have one unrestricted cyclic coefficient and positive-degree bar
letters. This file constructs their generators from actual homogeneous morphisms, rather
than postulating a complex with the desired support (paper X, lines 3980-3984).

Only homological-degree-zero morphisms are used. This applies to the arc category; it is
not a Hochschild construction for an arbitrary dg category with nonzero differential.
-/

@[expose] public section

namespace ExoticS4.Hochschild

open TensorProduct

variable {k : Type} [CommRing k] (C : DGCat k)

/-- An actual homogeneous arrow of nonnegative quantum degree. -/
structure Arrow (a b : C.Obj) where
  /-- Quantum degree. -/
  weight : ℕ
  /-- The morphism, before passing to any bar quotient. -/
  val : (C.Hom a b).V
  homogeneous : val ∈ (C.Hom a b).deg 0 weight

namespace Arrow

variable {C} {a b c e : C.Obj}

@[ext]
theorem ext {f g : Arrow C a b} (hw : f.weight = g.weight) (hv : f.val = g.val) : f = g := by
  cases f; cases g; aesop

/-- Composition uses the actual composition of the input category. -/
def comp (f : Arrow C a b) (g : Arrow C b c) : Arrow C a c where
  weight := f.weight + g.weight
  val := C.compL a b c g.val f.val
  homogeneous := C.compL_mem a b c g.homogeneous f.homogeneous (by omega) (by push_cast; ring)

@[simp]
theorem comp_weight (f : Arrow C a b) (g : Arrow C b c) :
    (f.comp g).weight = f.weight + g.weight := rfl

@[simp]
theorem comp_val (f : Arrow C a b) (g : Arrow C b c) :
    (f.comp g).val = C.compL a b c g.val f.val := rfl

/-- Associativity includes the quantum-degree bookkeeping. -/
theorem comp_assoc (f : Arrow C a b) (g : Arrow C b c) (h : Arrow C c e) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  exact Arrow.ext (Nat.add_assoc _ _ _) (C.compL_assoc a b c e f.val g.val h.val).symm

/-- A zero arrow in a specified degree. -/
def zero (a b : C.Obj) (q : ℕ) : Arrow C a b := ⟨q, 0, zero_mem _⟩

/-- Scalar multiplication preserves the specified degree, including for a zero scalar. -/
def smul (r : k) (f : Arrow C a b) : Arrow C a b :=
  ⟨f.weight, r • f.val, Submodule.smul_mem _ _ f.homogeneous⟩

/-- Addition of arrows of the same specified degree. -/
def add (f g : Arrow C a b) (hq : f.weight = g.weight) : Arrow C a b where
  weight := f.weight
  val := f.val + g.val
  homogeneous := add_mem f.homogeneous (hq ▸ g.homogeneous)

end Arrow

/-- A composable path of strictly positive homogeneous bar letters. -/
inductive Path : C.Obj → C.Obj → Type
  | nil (a : C.Obj) : Path a a
  | cons {a b c : C.Obj} (f : Arrow C a b) (positive : 0 < f.weight)
      (tail : Path b c) : Path a c

namespace Path

variable {C}

/-- Number of suspended bar letters. -/
def length {a b : C.Obj} : Path C a b → ℕ
  | .nil _ => 0
  | .cons _ _ p => p.length + 1

/-- Sum of the quantum degrees of the bar letters. -/
def weight {a b : C.Obj} : Path C a b → ℕ
  | .nil _ => 0
  | .cons f _ p => f.weight + p.weight

/-- Concatenation is used to impose linearity at any bar position. -/
def append {a b c : C.Obj} : Path C a b → Path C b c → Path C a c
  | .nil _, p => p
  | .cons f hf p, s => .cons f hf (p.append s)

@[simp]
theorem length_append {a b c : C.Obj} (p : Path C a b) (s : Path C b c) :
    (p.append s).length = p.length + s.length := by
  induction p <;> simp_all [append, length, Nat.add_assoc, Nat.add_comm]

@[simp]
theorem weight_append {a b c : C.Obj} (p : Path C a b) (s : Path C b c) :
    (p.append s).weight = p.weight + s.weight := by
  induction p <;> simp_all [append, weight, Nat.add_assoc]

/-- Every reduced bar letter contributes at least one quantum degree. -/
theorem length_le_weight {a b : C.Obj} (p : Path C a b) : p.length ≤ p.weight := by
  induction p with
  | nil => exact le_rfl
  | cons f hf p ih => simpa only [length, weight, Nat.add_comm] using
      (Nat.add_le_add (Nat.succ_le_of_lt hf) ih)

end Path

/-- An open word: the coefficient closes a path only when `a = b`. Keeping two endpoints
allows the internal bar differential to be defined by structural recursion. -/
structure OpenWord (a b : C.Obj) where
  /-- The final object of the bar path. -/
  endObj : C.Obj
  /-- The unrestricted cyclic coefficient, of nonnegative quantum degree. -/
  coeff : Arrow C endObj a
  /-- The sequence of reduced letters. -/
  path : Path C b endObj

/-- A cyclic bar word, based at one of the object idempotents. -/
abbrev Word := Σ a : C.Obj, OpenWord C a a

namespace OpenWord

variable {C}

/-- Prepend a bar letter without changing the cyclic coefficient. -/
def prepend {a b c : C.Obj} (f : Arrow C b c) (hf : 0 < f.weight)
    (w : OpenWord C a c) : OpenWord C a b :=
  ⟨w.endObj, w.coeff, .cons f hf w.path⟩

/-- Total quantum weight, including the cyclic coefficient. -/
def weight {a b : C.Obj} (w : OpenWord C a b) : ℕ := w.coeff.weight + w.path.weight

/-- Homological degree is minus the bar length. -/
def hdeg {a b : C.Obj} (w : OpenWord C a b) : ℤ := -(w.path.length : ℤ)

/-- The chain support inequality is a fact about actual normalized words. -/
theorem delta_nonneg {a b : C.Obj} (w : OpenWord C a b) :
    0 ≤ w.hdeg + (w.weight : ℤ) := by
  have := w.path.length_le_weight
  dsimp [hdeg, weight]
  omega

end OpenWord

namespace Word

variable {C}

/-- Bidegree of a normalized cyclic word. -/
def degree (w : Word C) : ℤ × ℤ := (w.2.hdeg, w.2.weight)

theorem h_nonpos (w : Word C) : w.degree.1 ≤ 0 := by
  simp [degree, OpenWord.hdeg]

theorem delta_nonneg (w : Word C) : 0 ≤ w.degree.1 + w.degree.2 :=
  w.2.delta_nonneg

end Word

end ExoticS4.Hochschild
