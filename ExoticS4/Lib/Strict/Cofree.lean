/-
Cochains on strings of composable arrows of a linear category, in curried form: the columns of
the transformation complex of `blueprint/blueprint-F.md`, Section 3.2 (paper F, l.1330-1336).
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Tactic.Abel

/-!
# Families of modules over the objects of a category, and cochains on strings

For a `k`-linear category `C` (`LinCat`: modules of arrows and an associative composition) and a
family
`W` of `k`-modules indexed by the objects of `C`, the family `W.cofree` has
`W.cofree a = ∏_{a'} Hom_k(C(a, a'), W a')`. Iterating `cofree` `s` times on a family `W` gives
the cochains on strings `a → a₁ → ⋯ → a_s` with values in `W a_s`, curried from the first arrow:
"the totalization of mapping complexes over strings of generators" (F l.1331-1332).

The currying makes every construction a recursion over one step:

* `Fam.cofreeMap`: a map of families induces a map of cochains (the internal differential, the
  right action on coefficients);
* `Fam.pre`: precomposition of the first arrow with an arrow of `C`;
* `Fam.next`: from the part `D` of the Hochschild differential made of the inner cofaces and the
  last coface on `s`-cochains, the same part on `(s + 1)`-cochains,
  `(next D φ)(f) = -(φ(- ∘ f) + D (φ f))`;
* `Fam.next_next`: if `next D ∘ D = 0` then `next (next D) ∘ next D = 0`.
-/

@[expose] public section

namespace ExoticS4.Strict

variable {k : Type} [CommRing k]

/-- A `k`-linear category: the part of a dg category that the cochain constructions use.
Units are not needed. -/
structure LinCat (k : Type) [CommRing k] where
  /-- Objects. -/
  Obj : Type
  /-- Morphism modules. -/
  Hom : Obj → Obj → Type
  [acg : ∀ a b, AddCommGroup (Hom a b)]
  [mod : ∀ a b, Module k (Hom a b)]
  /-- Composition `g ↦ f ↦ g ∘ f`. -/
  comp : ∀ a b c, Hom b c →ₗ[k] Hom a b →ₗ[k] Hom a c
  assoc : ∀ {a b c e} (f : Hom a b) (g : Hom b c) (h : Hom c e),
    comp a b e (comp b c e h g) f = comp a c e h (comp a b c g f)

attribute [instance] LinCat.acg LinCat.mod

/-- Composition as a bilinear map, `g ↦ f ↦ g ∘ f`. -/
abbrev comp₂ (C : LinCat k) (a b c : C.Obj) : C.Hom b c →ₗ[k] C.Hom a b →ₗ[k] C.Hom a c :=
  C.comp a b c

theorem comp₂_assoc (C : LinCat k) {a b c e : C.Obj} (f : C.Hom a b) (g : C.Hom b c)
    (h : C.Hom c e) :
    comp₂ C a b e (comp₂ C b c e h g) f = comp₂ C a c e h (comp₂ C a b c g f) :=
  C.assoc f g h

/-- A family of `k`-modules indexed by the objects of `C`. -/
structure Fam (C : LinCat k) where
  /-- The modules. -/
  X : C.Obj → Type
  [acg : ∀ a, AddCommGroup (X a)]
  [mod : ∀ a, Module k (X a)]

attribute [instance] Fam.acg Fam.mod

namespace Fam

variable {C : LinCat k}

/-- A map of families. -/
abbrev Hom (W W' : Fam C) : Type := ∀ a, W.X a →ₗ[k] W'.X a

/-- One-step cochains: `W.cofree a = ∏_{a'} Hom_k(C(a, a'), W a')`. -/
def cofree (W : Fam C) : Fam C where
  X a := ∀ a', C.Hom a a' →ₗ[k] W.X a'

@[simp] theorem cofree_add_apply {W : Fam C} {a : C.Obj} (φ ψ : W.cofree.X a) (a' : C.Obj) :
    (φ + ψ) a' = φ a' + ψ a' := rfl

@[simp] theorem cofree_smul_apply {W : Fam C} {a : C.Obj} (c : k) (φ : W.cofree.X a)
    (a' : C.Obj) : (c • φ) a' = c • φ a' := rfl

@[simp] theorem cofree_neg_apply {W : Fam C} {a : C.Obj} (φ : W.cofree.X a) (a' : C.Obj) :
    (-φ) a' = -φ a' := rfl

@[simp] theorem cofree_zero_apply {W : Fam C} {a : C.Obj} (a' : C.Obj) :
    (0 : W.cofree.X a) a' = 0 := rfl

/-- The induced map on one-step cochains, composing with the values. -/
def cofreeMap {W W' : Fam C} (r : Hom W W') : Hom W.cofree W'.cofree := fun _ =>
  { toFun := fun φ a' => (r a').comp (φ a')
    map_add' := fun φ ψ => by funext a'; ext f; exact map_add (r a') _ _
    map_smul' := fun c φ => by funext a'; ext f; exact map_smul (r a') c _ }

@[simp] theorem cofreeMap_apply {W W' : Fam C} (r : Hom W W') {a : C.Obj} (φ : W.cofree.X a)
    (a' : C.Obj) (f : C.Hom a a') : cofreeMap r a φ a' f = r a' (φ a' f) := rfl

/-- A submodule of each `W a` induces the submodule of cochains with values in it. -/
def cofreeSub {W : Fam C} (S : ∀ a, Submodule k (W.X a)) (a : C.Obj) :
    Submodule k (W.cofree.X a) where
  carrier := {φ | ∀ a' (f : C.Hom a a'), φ a' f ∈ S a'}
  add_mem' ha hb a' f := add_mem (ha a' f) (hb a' f)
  zero_mem' _ _ := zero_mem _
  smul_mem' c _ ha a' f := Submodule.smul_mem _ c (ha a' f)

theorem mem_cofreeSub {W : Fam C} {S : ∀ a, Submodule k (W.X a)} {a : C.Obj}
    {φ : W.cofree.X a} : φ ∈ cofreeSub S a ↔ ∀ a' (f : C.Hom a a'), φ a' f ∈ S a' :=
  Iff.rfl

/-- Precomposition of the first arrow: `pre f φ = φ(- ∘ f)`. -/
def pre (W : Fam C) {a a' : C.Obj} (f : C.Hom a a') : W.cofree.X a →ₗ[k] W.cofree.X a' where
  toFun φ a'' := (φ a'').comp ((comp₂ C a a' a'').flip f)
  map_add' φ ψ := by funext a''; ext g; rfl
  map_smul' c φ := by funext a''; ext g; rfl

@[simp] theorem pre_apply (W : Fam C) {a a' a'' : C.Obj} (f : C.Hom a a')
    (φ : W.cofree.X a) (g : C.Hom a' a'') :
    W.pre f φ a'' g = φ a'' (comp₂ C a a' a'' g f) := rfl

theorem pre_add (W : Fam C) {a a' : C.Obj} (f f' : C.Hom a a') (φ : W.cofree.X a) :
    W.pre (f + f') φ = W.pre f φ + W.pre f' φ := by
  funext a''; ext g; simp

theorem pre_smul (W : Fam C) {a a' : C.Obj} (c : k) (f : C.Hom a a') (φ : W.cofree.X a) :
    W.pre (c • f) φ = c • W.pre f φ := by
  funext a''; ext g; simp

theorem pre_pre (W : Fam C) {a a' a'' : C.Obj} (f : C.Hom a a') (g : C.Hom a' a'')
    (φ : W.cofree.X a) : W.pre g (W.pre f φ) = W.pre (comp₂ C a a' a'' g f) φ := by
  funext b; ext h
  simp only [pre_apply]
  rw [comp₂_assoc]

theorem cofreeMap_pre {W W' : Fam C} (r : Hom W W') {a a' : C.Obj} (f : C.Hom a a')
    (φ : W.cofree.X a) : cofreeMap r a' (W.pre f φ) = W'.pre f (cofreeMap r a φ) := rfl

/-- The recursion step for the Hochschild differential without its zeroth coface:
`(next D φ)(f) = -(φ(- ∘ f) + D (φ f))`. -/
def next {W : Fam C} (D : Hom W W.cofree) : Hom W.cofree W.cofree.cofree := fun a =>
  { toFun := fun φ a' =>
      { toFun := fun f => -(W.pre f φ + D a' (φ a' f))
        map_add' := fun f f' => by rw [pre_add, map_add, map_add]; abel
        map_smul' := fun c f => by
          rw [pre_smul, map_smul, map_smul, RingHom.id_apply, smul_neg, smul_add] }
    map_add' := fun φ ψ => by
      funext a'; ext f : 1
      change -(W.pre f (φ + ψ) + D a' (φ a' f + ψ a' f)) =
        -(W.pre f φ + D a' (φ a' f)) + -(W.pre f ψ + D a' (ψ a' f))
      rw [map_add, map_add]; abel
    map_smul' := fun c φ => by
      funext a'; ext f : 1
      change -(W.pre f (c • φ) + D a' (c • φ a' f)) = c • -(W.pre f φ + D a' (φ a' f))
      rw [map_smul, map_smul, smul_neg, smul_add] }

@[simp] theorem next_apply {W : Fam C} (D : Hom W W.cofree) {a a' : C.Obj} (φ : W.cofree.X a)
    (f : C.Hom a a') : next D a φ a' f = -(W.pre f φ + D a' (φ a' f)) := rfl

/-- If `next D ∘ D = 0` then `next (next D) ∘ next D = 0`: the inductive step of `∂ ∘ ∂ = 0`.
It uses associativity of composition in `C`. -/
theorem next_next {W : Fam C} (D : Hom W W.cofree)
    (h : ∀ a (x : W.X a), next D a (D a x) = 0) (a : C.Obj) (φ : W.cofree.X a) :
    next (next D) a (next D a φ) = 0 := by
  funext a'; ext f : 1
  rw [next_apply, next_apply, map_neg, map_add, h, add_zero]
  have key : W.cofree.pre f (next D a φ) = next D a' (W.pre f φ) := by
    funext a''; ext g : 1
    rw [pre_apply, next_apply, next_apply, pre_pre, pre_apply]
  rw [key, add_neg_cancel, neg_zero]
  rfl

/-- A map of families commuting with `D` commutes with `next D`. -/
theorem next_cofreeMap {W W' : Fam C} (D : Hom W W.cofree) (D' : Hom W' W'.cofree)
    (r : Hom W W') (h : ∀ a (x : W.X a), D' a (r a x) = cofreeMap r a (D a x)) (a : C.Obj)
    (φ : W.cofree.X a) :
    next D' a (cofreeMap r a φ) = cofreeMap (cofreeMap r) a (next D a φ) := by
  funext a'; ext f : 1
  rw [next_apply, cofreeMap_apply r φ, h, cofreeMap_apply (cofreeMap r), next_apply, map_neg,
    map_add, cofreeMap_pre]

end Fam

end ExoticS4.Strict
