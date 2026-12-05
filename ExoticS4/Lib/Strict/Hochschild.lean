/-
The Hochschild cochain tower of a bimodule over a linear category, and the rigidity lemma
(node K.2 of `blueprint/blueprint-F.md`, Section 3.2; paper F, l.1330-1340).
-/
module

public import ExoticS4.Lib.Strict.Cofree
public import ExoticS4.Lib.Strict.Totalization
public import Mathlib.Algebra.Module.Projective

/-!
# Hochschild cochains with coefficients, and rigidity

A `Coeff C` is a complex of `C`-`C`-bimodules `B a b`, covariant in `b` (left action `l`) and
contravariant in `a` (right action `r`), with a differential `d` and a grading by homological
degree. Only the composition of `C` is used: the arrows of `C` are treated as closed of degree
zero, which is the case of a `k`-linear category ("the inputs are free in homological degree
zero", F l.1333-1334). The example is `B a b = C'(U a, V b)` for two dg functors `U, V` out of
such a `C`, where the tower below computes the transformations `U → V`.

`Coeff.tower M` is the tower with columns `E s = ∏_a (s-cochains on strings a → a₁ → ⋯ → a_s
with values in B a a_s)` and horizontal differential the Hochschild differential
`(δ φ)(f₁, …, f_{s+1}) = φ(f₂, …) · f₁ - φ(f₂ ∘ f₁, …) + ⋯ ± f_{s+1} · φ(f₁, …, f_s)`.
Its product totalization is "the totalization of mapping complexes over strings of generators"
(F l.1331-1332).

## Main results (the rigidity lemma)

Assume the arrow modules of `C` are projective over `k` and `B a b` has no cohomology in
negative degrees (`Coeff.NegExact`). Then:

* `Coeff.exists_primitive_of_neg`: the totalization has no cohomology in negative degrees;
* `Coeff.exists_primitive_of_zeroth`: a degree-zero cocycle whose components `x a ∈ B a a` are
  coboundaries is a coboundary;
* `Coeff.exists_cocycle_of_natural`: a family of degree-zero cocycles `x a ∈ B a a` that is
  natural up to coboundaries (`f · x a - x a' · f` is a coboundary for every arrow `f`) is the
  zeroth component of a degree-zero cocycle; `Coeff.natural_of_cocycle` is the converse.

So `H^0` of the totalization is the group of families of classes in `H^0 B a a` that are natural
on cohomology. No hypothesis is made on positive degrees: "Positive-degree groups ... are
obstruction groups for deforming functors, not homotopy groups of the transformation space"
(`blueprint-F.md`, Section 3.2).

The grading here is the homological one only. The quantum grading is an additional grading
preserved by all maps and is handled by restricting to its degree-zero part.
-/

@[expose] public section

namespace ExoticS4.Strict

variable {k : Type} [CommRing k] {C : DGCat k}

namespace Fam

/-! ### Iterated cochains -/

/-- `s`-step cochains: `W.iter s a = ∏ Hom_k(C(a, a₁) ⊗ ⋯ ⊗ C(a_{s-1}, a_s), W a_s)`, curried. -/
def iter (W : Fam C) : ℕ → Fam C
  | 0 => W
  | s + 1 => (iter W s).cofree

/-- The induced map on `s`-step cochains. -/
def iterMap {W W' : Fam C} (r : Hom W W') : ∀ s, Hom (W.iter s) (W'.iter s)
  | 0 => r
  | s + 1 => cofreeMap (iterMap r s)

/-- The `s`-step cochains with values in a family of submodules. -/
def iterSub {W : Fam C} (S : ∀ a, Submodule k (W.X a)) : ∀ s a, Submodule k ((W.iter s).X a)
  | 0 => S
  | s + 1 => cofreeSub (iterSub S s)

theorem cofreeMap_comp {W W' W'' : Fam C} (r : Hom W' W'') (r' : Hom W W') :
    cofreeMap (fun a => r a ∘ₗ r' a) = fun a => cofreeMap r a ∘ₗ cofreeMap r' a := rfl

theorem iterMap_comp {W W' W'' : Fam C} (r : Hom W' W'') (r' : Hom W W') (s : ℕ) :
    iterMap (fun a => r a ∘ₗ r' a) s = fun a => iterMap r s a ∘ₗ iterMap r' s a := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [iterMap, ih]; rfl

theorem iterMap_comp_apply {W W' W'' : Fam C} (r : Hom W' W'') (r' : Hom W W') (s : ℕ)
    (a : C.Obj) (x : (W.iter s).X a) :
    iterMap r s a (iterMap r' s a x) = iterMap (fun a => r a ∘ₗ r' a) s a x := by
  rw [iterMap_comp]; rfl

theorem cofreeMap_add {W W' : Fam C} (r r' : Hom W W') :
    cofreeMap (r + r') = cofreeMap r + cofreeMap r' := rfl

theorem cofreeMap_smul {W W' : Fam C} (c : k) (r : Hom W W') :
    cofreeMap (c • r) = c • cofreeMap r := rfl

theorem cofreeMap_zero {W W' : Fam C} : cofreeMap (0 : Hom W W') = 0 := rfl

theorem iterMap_add {W W' : Fam C} (r r' : Hom W W') (s : ℕ) :
    iterMap (r + r') s = iterMap r s + iterMap r' s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [iterMap, ih, cofreeMap_add]; rfl

theorem iterMap_smul {W W' : Fam C} (c : k) (r : Hom W W') (s : ℕ) :
    iterMap (c • r) s = c • iterMap r s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [iterMap, ih, cofreeMap_smul]; rfl

theorem iterMap_zero {W W' : Fam C} (s : ℕ) : iterMap (0 : Hom W W') s = 0 := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [iterMap, ih, cofreeMap_zero]; rfl

theorem iterMap_mem {W W' : Fam C} (r : Hom W W') {S : ∀ a, Submodule k (W.X a)}
    {S' : ∀ a, Submodule k (W'.X a)} (h : ∀ a, ∀ x ∈ S a, r a x ∈ S' a) (s : ℕ) :
    ∀ a, ∀ x ∈ iterSub S s a, iterMap r s a x ∈ iterSub S' s a := by
  induction s with
  | zero => exact h
  | succ s ih => exact fun a x hx a' f => ih a' _ (hx a' f)

theorem pre_mem (W : Fam C) {S : ∀ a, Submodule k (W.X a)} {a a' : C.Obj} (f : (C.Hom a a').V)
    {φ : W.cofree.X a} (hφ : φ ∈ cofreeSub S a) : W.pre f φ ∈ cofreeSub S a' :=
  fun a'' _ => hφ a'' _

theorem next_mem {W : Fam C} (D : Hom W W.cofree) {S : ∀ a, Submodule k (W.X a)}
    (h : ∀ a, ∀ x ∈ S a, D a x ∈ cofreeSub S a) (a : C.Obj) {φ : W.cofree.X a}
    (hφ : φ ∈ cofreeSub S a) : next D a φ ∈ cofreeSub (cofreeSub S) a := by
  intro a' f
  rw [next_apply]
  exact neg_mem (add_mem (W.pre_mem f hφ) (h a' _ (hφ a' f)))

/-! ### Lifting through a differential -/

/-- A one-step cochain all of whose values are of the form `d y` with `y ∈ S` is `d` of a
cochain with values in `S`. This uses projectivity of the arrow modules. -/
theorem exists_cofree_lift [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V] {W : Fam C}
    (d : Hom W W) (S : ∀ a, Submodule k (W.X a)) {a : C.Obj} (φ : W.cofree.X a)
    (h : ∀ a' (f : (C.Hom a a').V), ∃ y ∈ S a', d a' y = φ a' f) :
    ∃ ψ ∈ cofreeSub S a, cofreeMap d a ψ = φ := by
  have key : ∀ a', ∃ ψ : (C.Hom a a').V →ₗ[k] W.X a',
      (∀ f, ψ f ∈ S a') ∧ (d a').comp ψ = φ a' := by
    intro a'
    let p : S a' →ₗ[k] W.X a' := (d a').comp (S a').subtype
    have hφ : ∀ f, φ a' f ∈ LinearMap.range p := by
      intro f
      obtain ⟨y, hy, e⟩ := h a' f
      exact ⟨⟨y, hy⟩, e⟩
    obtain ⟨g, hg⟩ := Module.projective_lifting_property p.rangeRestrict
      ((φ a').codRestrict (LinearMap.range p) hφ) p.surjective_rangeRestrict
    refine ⟨(S a').subtype.comp g, fun f => (g f).property, ?_⟩
    ext f
    have := congrArg Subtype.val (LinearMap.congr_fun hg f)
    exact this
  choose ψ h1 h2 using key
  exact ⟨ψ, fun a' f => h1 a' f, funext h2⟩

/-- Exactness passes to one-step cochains. -/
theorem cofree_exact [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V] {W : Fam C}
    (d : Hom W W) (S S' : ∀ a, Submodule k (W.X a))
    (h : ∀ a, ∀ x ∈ S a, d a x = 0 → ∃ y ∈ S' a, d a y = x) (a : C.Obj) (φ : W.cofree.X a)
    (hφ : φ ∈ cofreeSub S a) (hd : cofreeMap d a φ = 0) :
    ∃ ψ ∈ cofreeSub S' a, cofreeMap d a ψ = φ :=
  exists_cofree_lift d S' φ fun a' f =>
    h a' _ (hφ a' f) (LinearMap.congr_fun (congrFun hd a') f)

/-- Exactness passes to `s`-step cochains. -/
theorem iter_exact [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V] {W : Fam C}
    (d : Hom W W) (S S' : ∀ a, Submodule k (W.X a))
    (h : ∀ a, ∀ x ∈ S a, d a x = 0 → ∃ y ∈ S' a, d a y = x) (s : ℕ) :
    ∀ a, ∀ φ ∈ iterSub S s a, iterMap d s a φ = 0 → ∃ ψ ∈ iterSub S' s a, iterMap d s a ψ = φ := by
  induction s with
  | zero => exact h
  | succ s ih => exact fun a φ hφ hd => cofree_exact (iterMap d s) _ _ ih a φ hφ hd

end Fam

/-- A complex of bimodules over (the underlying linear category of) `C`: `B a b` is covariant
in `b` through `l` and contravariant in `a` through `r`. -/
structure Coeff (C : DGCat k) where
  /-- The values, as a family in the covariant variable for each contravariant one. -/
  B : C.Obj → Fam C
  /-- The left action `g · x`. -/
  l : ∀ (a : C.Obj) {b b' : C.Obj}, (C.Hom b b').V →ₗ[k] (B a).X b →ₗ[k] (B a).X b'
  /-- The right action `x · f`. -/
  r : ∀ {a a' : C.Obj} (b : C.Obj), (C.Hom a a').V →ₗ[k] (B a').X b →ₗ[k] (B a).X b
  /-- The differential. -/
  d : ∀ a, Fam.Hom (B a) (B a)
  /-- The part of homological degree `t`. -/
  deg : ∀ a b, ℤ → Submodule k ((B a).X b)
  l_l : ∀ a {b b' b''} (g : (C.Hom b b').V) (g' : (C.Hom b' b'').V) (x : (B a).X b),
    l a g' (l a g x) = l a (comp₂ C b b' b'' g' g) x
  r_r : ∀ {a a' a''} b (f : (C.Hom a a').V) (f' : (C.Hom a' a'').V) (x : (B a'').X b),
    r b f (r b f' x) = r b (comp₂ C a a' a'' f' f) x
  l_r : ∀ {a a' b b'} (f : (C.Hom a a').V) (g : (C.Hom b b').V) (x : (B a').X b),
    l a g (r b f x) = r b' f (l a' g x)
  d_d : ∀ a b (x : (B a).X b), d a b (d a b x) = 0
  d_l : ∀ a {b b'} (g : (C.Hom b b').V) (x : (B a).X b), d a b' (l a g x) = l a g (d a b x)
  d_r : ∀ {a a'} b (f : (C.Hom a a').V) (x : (B a').X b), d a b (r b f x) = r b f (d a' b x)
  d_deg : ∀ a b t, ∀ x ∈ deg a b t, d a b x ∈ deg a b (t + 1)
  l_deg : ∀ a {b b'} (g : (C.Hom b b').V) t, ∀ x ∈ deg a b t, l a g x ∈ deg a b' t
  r_deg : ∀ {a a'} b (f : (C.Hom a a').V) t, ∀ x ∈ deg a' b t, r b f x ∈ deg a b t

namespace Coeff

open Fam

variable (M : Coeff C)

/-- The right action by `f : a → a'` as a map of families `B a' → B a`. -/
def rho {a a' : C.Obj} (f : (C.Hom a a').V) : Fam.Hom (M.B a') (M.B a) := fun b => M.r b f

theorem rho_add {a a' : C.Obj} (f f' : (C.Hom a a').V) :
    M.rho (f + f') = M.rho f + M.rho f' := by
  funext b; exact map_add (M.r b) f f'

theorem rho_smul {a a' : C.Obj} (c : k) (f : (C.Hom a a').V) : M.rho (c • f) = c • M.rho f := by
  funext b; exact map_smul (M.r b) c f

theorem rho_rho {a a' a'' : C.Obj} (f : (C.Hom a a').V) (f' : (C.Hom a' a'').V) :
    (fun b => M.rho f b ∘ₗ M.rho f' b) = M.rho (comp₂ C a a' a'' f' f) := by
  funext b; ext x; exact M.r_r b f f' x

/-- The last coface on `0`-cochains, with its sign: `x ↦ (g ↦ -(g · x))`. -/
def D0 (a : C.Obj) : Fam.Hom (M.B a) (M.B a).cofree := fun _ =>
  { toFun := fun x _ => -(M.l a).flip x
    map_add' := fun x y => by
      funext b'; ext g
      change -M.l a g (x + y) = -M.l a g x + -M.l a g y
      rw [map_add, neg_add]
    map_smul' := fun c x => by
      funext b'; ext g
      change -M.l a g (c • x) = c • -M.l a g x
      rw [map_smul, smul_neg] }

@[simp] theorem D0_apply (a : C.Obj) {b b' : C.Obj} (x : (M.B a).X b) (g : (C.Hom b b').V) :
    M.D0 a b x b' g = -M.l a g x := rfl

/-- The inner cofaces and the last coface on `s`-cochains starting at `a`. -/
def Ds (a : C.Obj) : ∀ s, Fam.Hom ((M.B a).iter s) ((M.B a).iter (s + 1))
  | 0 => M.D0 a
  | s + 1 => next (Ds a s)

theorem D0_D0 (a : C.Obj) (b : C.Obj) (x : (M.B a).X b) : next (M.D0 a) b (M.D0 a b x) = 0 := by
  funext b'; ext g : 1
  rw [next_apply]
  funext b''; ext g' : 1
  change -(-M.l a (comp₂ C b b' b'' g' g) x + -M.l a g' (-M.l a g x)) = 0
  rw [map_neg, M.l_l]
  abel

theorem Ds_Ds (a : C.Obj) (s : ℕ) (b : C.Obj) (x : ((M.B a).iter s).X b) :
    M.Ds a (s + 1) b (M.Ds a s b x) = 0 := by
  induction s generalizing b with
  | zero => exact M.D0_D0 a b x
  | succ s ih => exact next_next (M.Ds a s) ih b x

/-- A map of families commuting with the last coface commutes with all `Ds`. -/
theorem Ds_iterMap {a a' : C.Obj} (ρ : Fam.Hom (M.B a') (M.B a))
    (h : ∀ b (x : (M.B a').X b), M.D0 a b (ρ b x) = cofreeMap ρ b (M.D0 a' b x)) (s : ℕ) :
    ∀ b (x : ((M.B a').iter s).X b),
      M.Ds a s b (iterMap ρ s b x) = iterMap ρ (s + 1) b (M.Ds a' s b x) := by
  induction s with
  | zero => exact h
  | succ s ih => exact fun b x => next_cofreeMap (M.Ds a' s) (M.Ds a s) (iterMap ρ s) ih b x

theorem D0_rho {a a' : C.Obj} (f : (C.Hom a a').V) (b : C.Obj) (x : (M.B a').X b) :
    M.D0 a b (M.rho f b x) = cofreeMap (M.rho f) b (M.D0 a' b x) := by
  funext b'; ext g : 1
  change -M.l a g (M.r b f x) = M.r b' f (-M.l a' g x)
  rw [M.l_r, map_neg]

theorem D0_d (a : C.Obj) (b : C.Obj) (x : (M.B a).X b) :
    M.D0 a b (M.d a b x) = cofreeMap (M.d a) b (M.D0 a b x) := by
  funext b'; ext g : 1
  change -M.l a g (M.d a b x) = M.d a b' (-M.l a g x)
  rw [map_neg, M.d_l]

theorem Ds_mem (a : C.Obj) (t : ℤ) (s : ℕ) :
    ∀ b, ∀ x ∈ iterSub (fun b => M.deg a b t) s b,
      M.Ds a s b x ∈ iterSub (fun b => M.deg a b t) (s + 1) b := by
  induction s with
  | zero => exact fun b x hx b' g => neg_mem (M.l_deg a g t x hx)
  | succ s ih => exact fun b φ hφ => next_mem (M.Ds a s) ih b hφ

/-! ### The tower -/

/-- Column `s`: families over `a` of `s`-cochains on strings starting at `a`. -/
abbrev Col (s : ℕ) : Type := ∀ a, ((M.B a).iter s).X a

/-- The zeroth coface: `(δ₀ φ)(f₁, f₂, …) = φ(f₂, …) · f₁`. -/
def δ0 (s : ℕ) : M.Col s →ₗ[k] M.Col (s + 1) where
  toFun φ a a' :=
    { toFun := fun f => iterMap (M.rho f) s a' (φ a')
      map_add' := fun f f' => by rw [rho_add, iterMap_add]; rfl
      map_smul' := fun c f => by rw [rho_smul, iterMap_smul]; rfl }
  map_add' φ ψ := by
    funext a a'; ext f
    exact map_add (iterMap (M.rho f) s a') _ _
  map_smul' c φ := by
    funext a a'; ext f
    exact map_smul (iterMap (M.rho f) s a') c _

@[simp] theorem δ0_apply (s : ℕ) (φ : M.Col s) (a a' : C.Obj) (f : (C.Hom a a').V) :
    M.δ0 s φ a a' f = iterMap (M.rho f) s a' (φ a') := rfl

/-- The remaining cofaces. -/
def δ1 (s : ℕ) : M.Col s →ₗ[k] M.Col (s + 1) where
  toFun φ a := M.Ds a s a (φ a)
  map_add' φ ψ := by funext a; exact map_add (M.Ds a s a) _ _
  map_smul' c φ := by funext a; exact map_smul (M.Ds a s a) c _

@[simp] theorem δ1_apply (s : ℕ) (φ : M.Col s) (a : C.Obj) : M.δ1 s φ a = M.Ds a s a (φ a) :=
  rfl

/-- The Hochschild differential. -/
def δ (s : ℕ) : M.Col s →ₗ[k] M.Col (s + 1) := M.δ0 s + M.δ1 s

/-- The internal differential on column `s`. -/
def dv (s : ℕ) : M.Col s →ₗ[k] M.Col s where
  toFun φ a := iterMap (M.d a) s a (φ a)
  map_add' φ ψ := by funext a; exact map_add (iterMap (M.d a) s a) _ _
  map_smul' c φ := by funext a; exact map_smul (iterMap (M.d a) s a) c _

theorem δ_δ (s : ℕ) (φ : M.Col s) : M.δ (s + 1) (M.δ s φ) = 0 := by
  have h1 : M.δ1 (s + 1) (M.δ1 s φ) = 0 := by
    funext a; exact M.Ds_Ds a s a (φ a)
  have h2 : M.δ0 (s + 1) (M.δ0 s φ) + M.δ1 (s + 1) (M.δ0 s φ) + M.δ0 (s + 1) (M.δ1 s φ) = 0 := by
    funext a a'; ext f : 1
    let P : ((M.B a).iter (s + 1)).X a' := ((M.B a).iter s).pre f (M.δ0 s φ a)
    let Q : ((M.B a).iter (s + 1)).X a' := M.Ds a s a' (iterMap (M.rho f) s a' (φ a'))
    have e1 : M.δ0 (s + 1) (M.δ0 s φ) a a' f = P := by
      funext a''; ext g : 1
      change iterMap (M.rho f) s a'' (iterMap (M.rho g) s a'' (φ a'')) =
        iterMap (M.rho (comp₂ C a a' a'' g f)) s a'' (φ a'')
      rw [iterMap_comp_apply, rho_rho]
    have e2 : M.δ1 (s + 1) (M.δ0 s φ) a a' f = -(P + Q) := rfl
    have e3 : M.δ0 (s + 1) (M.δ1 s φ) a a' f = Q := by
      change iterMap (M.rho f) (s + 1) a' (M.Ds a' s a' (φ a')) = _
      rw [← M.Ds_iterMap (M.rho f) (M.D0_rho f)]
    change M.δ0 (s + 1) (M.δ0 s φ) a a' f + M.δ1 (s + 1) (M.δ0 s φ) a a' f +
      M.δ0 (s + 1) (M.δ1 s φ) a a' f = 0
    rw [e1, e2, e3]
    abel
  simp only [δ, LinearMap.add_apply, map_add]
  rw [h1, add_zero]
  exact h2

theorem dv_dv (s : ℕ) (φ : M.Col s) : M.dv s (M.dv s φ) = 0 := by
  funext a
  change iterMap (M.d a) s a (iterMap (M.d a) s a (φ a)) = 0
  have : (fun b => M.d a b ∘ₗ M.d a b) = (0 : Fam.Hom (M.B a) (M.B a)) := by
    funext b; ext x; exact M.d_d a b x
  rw [iterMap_comp_apply, this, iterMap_zero]; rfl

theorem dv_δ (s : ℕ) (φ : M.Col s) : M.dv (s + 1) (M.δ s φ) = M.δ s (M.dv s φ) := by
  have h0 : M.dv (s + 1) (M.δ0 s φ) = M.δ0 s (M.dv s φ) := by
    funext a a'; ext f : 1
    change iterMap (M.d a) s a' (iterMap (M.rho f) s a' (φ a')) =
      iterMap (M.rho f) s a' (iterMap (M.d a') s a' (φ a'))
    rw [iterMap_comp_apply, iterMap_comp_apply]
    congr 2
    funext b; ext x; exact M.d_r b f x
  have h1 : M.dv (s + 1) (M.δ1 s φ) = M.δ1 s (M.dv s φ) := by
    funext a
    exact (M.Ds_iterMap (M.d a) (M.D0_d a) s a (φ a)).symm
  simp only [δ, LinearMap.add_apply, map_add, h0, h1]

/-- The part of column `s` of degree `t`. -/
def colDeg (s : ℕ) (t : ℤ) : Submodule k (M.Col s) where
  carrier := {φ | ∀ a, φ a ∈ iterSub (fun b => M.deg a b t) s a}
  add_mem' ha hb a := add_mem (ha a) (hb a)
  zero_mem' _ := zero_mem _
  smul_mem' c _ ha a := Submodule.smul_mem _ c (ha a)

/-- **The Hochschild cochain tower** of a complex of bimodules. Its product totalization
computes derived natural transformations (F l.1331-1332). -/
def tower : Tower k where
  E := M.Col
  deg := M.colDeg
  d := M.dv
  δ := M.δ
  d_sq := M.dv_dv
  δ_sq := M.δ_δ
  d_δ := M.dv_δ
  d_deg s t _ hφ a := iterMap_mem (M.d a) (fun b x hx => M.d_deg a b t x hx) s a _ (hφ a)
  δ_deg s t φ hφ a := by
    have h0 : M.δ0 s φ a ∈ iterSub (fun b => M.deg a b t) (s + 1) a := fun a' f =>
      iterMap_mem (M.rho f) (fun b x hx => M.r_deg b f t x hx) s a' _ (hφ a')
    have h1 : M.δ1 s φ a ∈ iterSub (fun b => M.deg a b t) (s + 1) a :=
      M.Ds_mem a t s a _ (hφ a)
    exact add_mem h0 h1

/-! ### Rigidity -/

/-- `B a b` is exact in degree `t` for all `a, b`. -/
def Exact (t : ℤ) : Prop :=
  ∀ a b, ∀ x ∈ M.deg a b t, M.d a b x = 0 → ∃ y ∈ M.deg a b (t - 1), M.d a b y = x

/-- `B a b` has no cohomology in negative degrees. -/
def NegExact : Prop := ∀ t : ℤ, t < 0 → M.Exact t

/-- The zeroth component of a degree-zero cocycle is a family of cocycles, natural up to the
coboundary of its first component. -/
theorem natural_of_cocycle {φ : M.tower.Tot} (hD : M.tower.D φ = 0) (a a' : C.Obj)
    (f : (C.Hom a a').V) :
    M.d a a (φ 0 a) = 0 ∧
      M.d a a' (φ 1 a a' f) = M.r a' f (φ 0 a') - M.l a f (φ 0 a) := by
  obtain ⟨h0, h1⟩ := M.tower.zeroth_of_cocycle hD
  refine ⟨congrFun h0 a, ?_⟩
  have := LinearMap.congr_fun (congrFun (congrFun h1 a) a') f
  exact this.symm.trans (sub_eq_add_neg _ _).symm

variable [∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]

theorem tower_colExact {t : ℤ} (h : M.Exact t) (s : ℕ) : M.tower.ColExact s t := by
  intro φ hφ hd
  have key : ∀ a, ∃ ψ ∈ iterSub (fun b => M.deg a b (t - 1)) s a, iterMap (M.d a) s a ψ = φ a :=
    fun a => iter_exact (M.d a) _ _ (h a) s a (φ a) (hφ a) (congrFun hd a)
  choose ψ h1 h2 using key
  exact ⟨ψ, h1, funext h2⟩

theorem tower_negExact (h : M.NegExact) : M.tower.NegExact :=
  fun s t ht => M.tower_colExact (h t ht) s

/-- **Rigidity, vanishing** (`blueprint-F.md` K.2; F l.1337-1340). If the coefficients have no
cohomology in negative degrees, the totalization of the Hochschild tower has none. -/
theorem exists_primitive_of_neg (h : M.NegExact) {n : ℤ} (hn : n < 0) {φ : M.tower.Tot}
    (hφ : φ ∈ M.tower.totDeg n) (hD : M.tower.D φ = 0) :
    ∃ ψ ∈ M.tower.totDeg (n - 1), M.tower.D ψ = φ :=
  M.tower.exists_primitive_of_neg (M.tower_negExact h) hn hφ hD

/-- **Rigidity, injectivity.** A degree-zero cocycle of the totalization whose components
`φ 0 a ∈ B a a` are coboundaries is a coboundary. -/
theorem exists_primitive_of_zeroth (h : M.NegExact) {φ : M.tower.Tot}
    (hφ : φ ∈ M.tower.totDeg 0) (hD : M.tower.D φ = 0)
    (h0 : ∀ a, ∃ y ∈ M.deg a a (-1), M.d a a y = φ 0 a) :
    ∃ ψ ∈ M.tower.totDeg (-1), M.tower.D ψ = φ := by
  choose y hy hyφ using h0
  obtain ⟨ψ, hψ, e, -⟩ := M.tower.exists_primitive_of_zeroth hφ hD
    (fun s hs => M.tower_colExact (h _ (by omega)) s) (y := y) hy (funext hyφ)
  exact ⟨ψ, hψ, e⟩

/-- **Rigidity, surjectivity.** A family of degree-zero cocycles `x a ∈ B a a` which is natural
up to coboundaries is the zeroth component of a degree-zero cocycle of the totalization. -/
theorem exists_cocycle_of_natural (h : M.NegExact) (x : ∀ a, (M.B a).X a)
    (hx : ∀ a, x a ∈ M.deg a a 0) (hdx : ∀ a, M.d a a (x a) = 0)
    (hnat : ∀ a a' (f : (C.Hom a a').V),
      ∃ y ∈ M.deg a a' (-1), M.d a a' y = M.r a' f (x a') - M.l a f (x a)) :
    ∃ φ ∈ M.tower.totDeg 0, M.tower.D φ = 0 ∧ φ 0 = x := by
  have key : ∀ a, ∃ ψ ∈ cofreeSub (fun b => M.deg a b (-1)) a,
      cofreeMap (M.d a) a ψ = M.δ 0 x a := by
    intro a
    refine exists_cofree_lift (M.d a) _ _ fun a' f => ?_
    obtain ⟨y, hy, e⟩ := hnat a a' f
    exact ⟨y, hy, e.trans (sub_eq_add_neg _ _)⟩
  choose ψ h1 h2 using key
  exact M.tower.exists_cocycle_extending (fun s hs => M.tower_colExact (h _ (by omega)) s)
    (x := x) hx (funext hdx) (y := ψ) h1 (funext h2).symm

end Coeff

end ExoticS4.Strict
