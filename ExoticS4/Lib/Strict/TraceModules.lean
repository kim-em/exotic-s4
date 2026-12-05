/-
Normalized Hochschild tensor modules with dg bimodule coefficients, Route S K.9.
F l.214-217, 254-266; X l.1752-1756, 5860-5861.
-/
module

public import ExoticS4.Lib.Strict.BimoduleTwist
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Normalized Hochschild tensor modules

These are genuine direct sums of tensor products, with arbitrary dg bimodule
coefficients. Every bar slot is quotiented by the scalar object identity.
No positivity or homological-degree-zero assumption is imposed. The coefficient
is unrestricted. The ordinary coefficient is `P`; the twisted one is `P(-, T -)`.

This file constructs the underlying modules and their functorial maps, **not**
the Hochschild differential, its total bigrading, or a glued dg category.
In particular this is not a replacement for the positive cyclic complex in
`Lib/Homological/Hochschild/Complex.lean` until that comparison is constructed.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Strict.Trace

open TensorProduct DirectSum DGCat

variable {k : Type} [CommRing k] (C : DGCat k)

/-- The scalar object identities in `C(a,b)`; zero when the objects differ.
The equality witness transports the identity into the correct Hom module. -/
def identities (a b : C.Obj) : Submodule k (C.Hom a b).V :=
  Submodule.span k {f | ∃ h : a = b, f = h ▸ C.id a}

/-- One reduced bar slot. The coefficient slot is never reduced. -/
abbrev Reduced (a b : C.Obj) := (C.Hom a b).V ⧸ identities C a b

/-- The projection from an actual dg arrow to its reduced bar letter. -/
def reduce (a b : C.Obj) : (C.Hom a b).V →ₗ[k] Reduced C a b :=
  (identities C a b).mkQ

/-- Normalization kills the actual identity, in every characteristic. -/
@[simp] theorem reduce_id (a : C.Obj) : reduce C a a (C.id a) = 0 := by
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨rfl, rfl⟩)

/-- Off the diagonal no normalization relation is imposed. -/
theorem identities_eq_bot {a b : C.Obj} (h : a ≠ b) : identities C a b = ⊥ := by
  exact le_antisymm (Submodule.span_le.2 fun _ ⟨e, _⟩ => (h e).elim) bot_le

variable {C} (P : Bimodule C C)

/-- The normalized bar tail ending at `c`, with coefficient `P(a,-)`.
The recursion retains all intermediate object labels. Bundling its module structure
lets arbitrary bar lengths be defined without a positivity assumption. -/
def tailModule (a : C.Obj) : ℕ → C.Obj → ModuleCat k
  | 0, c => ModuleCat.of k (P.obj a c).V
  | n + 1, c => ModuleCat.of k (⨁ b : C.Obj, Reduced C b c ⊗[k] tailModule a n b)

/-- The underlying module of a normalized bar tail. -/
abbrev Tail (a : C.Obj) (n : ℕ) (c : C.Obj) := tailModule P a n c

/-- Length `n` normalized Hochschild tensors, with one cyclic coefficient. -/
abbrev Layer (n : ℕ) := ⨁ a : C.Obj, Tail P a n a

/-- The direct-sum realization of normalized Hochschild tensor modules.
This is a module, not yet a complex; the bar-length shift belongs to its future grading. -/
abbrev Chains := ⨁ n : ℕ, Layer P n

/-- Twisted normalized tensors, with coefficient `P(a,T b)`.
For the diagonal this is the transported target coefficient `C(a,T b)`. -/
abbrev TwistedChains (T : DGFunctor C C) := Chains (P.twist T)

open Classical in
/-- Insert an actual arrow into a reduced bar slot. -/
def prepend (a : C.Obj) (n : ℕ) (b c : C.Obj) (f : (C.Hom b c).V)
    (x : Tail P a n b) : Tail P a (n + 1) c :=
  DirectSum.lof k C.Obj (fun b => Reduced C b c ⊗[k] Tail P a n b) b
    (reduce C b c f ⊗ₜ x)

/-- An identity in a bar slot gives zero, without reducing the coefficient. -/
@[simp] theorem prepend_id (a : C.Obj) (n : ℕ) (b : C.Obj) (x : Tail P a n b) :
    prepend P a n b b (C.id b) x = 0 := by
  simp only [prepend, reduce_id, zero_tmul, map_zero]
  rfl

/-- A coefficient map on normalized tails; all reduced arrows are unchanged. -/
def tailMap {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (a : C.Obj) :
    (n : ℕ) → (c : C.Obj) → Tail P a n c →ₗ[k] Tail Q a n c
  | 0, c => (φ.app a c).f
  | n + 1, _ => DirectSum.lmap fun b => TensorProduct.map LinearMap.id (tailMap φ a n b)

/-- Functoriality on length `n` normalized cyclic tensors. -/
def layerMap {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) (n : ℕ) :
    Layer P n →ₗ[k] Layer Q n := DirectSum.lmap fun a => tailMap φ a n a

/-- Functoriality on the direct-sum realization. -/
def map {P Q : Bimodule C C} (φ : Bimodule.Hom P Q) : Chains P →ₗ[k] Chains Q :=
  DirectSum.lmap fun n => layerMap φ n

/-- Coefficient identities induce identities in every normalized tail. -/
theorem tailMap_id (a : C.Obj) (n : ℕ) (c : C.Obj) :
    tailMap (Bimodule.Hom.id P) a n c = LinearMap.id := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [tailMap, ih, TensorProduct.map_id, DirectSum.lmap_id]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Coefficient composition induces composition on every normalized tail. -/
theorem tailMap_comp {P Q R : Bimodule C C} (ψ : Bimodule.Hom Q R)
    (φ : Bimodule.Hom P Q) (a : C.Obj) (n : ℕ) (c : C.Obj) :
    tailMap (ψ.comp φ) a n c = (tailMap ψ a n c).comp (tailMap φ a n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simpa only [Tail, tailModule, tailMap, ih, ← TensorProduct.map_comp, LinearMap.id_comp] using
      (DirectSum.lmap_comp
        (fun b => TensorProduct.map (LinearMap.id : Reduced C b c →ₗ[k] Reduced C b c)
          (tailMap φ a n b))
        (fun b => TensorProduct.map (LinearMap.id : Reduced C b c →ₗ[k] Reduced C b c)
          (tailMap ψ a n b)))

set_option backward.isDefEq.respectTransparency false in
/-- Normalized tensor functoriality preserves the identity. -/
theorem map_id : map (Bimodule.Hom.id P) = LinearMap.id := by
  simp only [map, layerMap, tailMap_id, DirectSum.lmap_id]

set_option backward.isDefEq.respectTransparency false in
/-- Normalized tensor functoriality preserves composition. -/
theorem map_comp {P Q R : Bimodule C C} (ψ : Bimodule.Hom Q R) (φ : Bimodule.Hom P Q) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  simp only [map, layerMap, tailMap_comp, DirectSum.lmap_comp]

open Classical in
/-- The unrestricted coefficient enters at bar length zero. -/
def insertZero (a : C.Obj) : (P.obj a a).V →ₗ[k] Chains P :=
  (DirectSum.lof k ℕ (Layer P) 0).comp (DirectSum.lof k C.Obj (fun b => Tail P b 0 b) a)

open Classical in
/-- Extract a specified coefficient from the length-zero summand. -/
def projectZero (a : C.Obj) : Chains P →ₗ[k] (P.obj a a).V :=
  (DirectSum.component k C.Obj (fun b => Tail P b 0 b) a).comp
    (DirectSum.component k ℕ (Layer P) 0)

set_option backward.isDefEq.respectTransparency false in
/-- Normalization imposes no relation on the coefficient slot. -/
theorem projectZero_insertZero (a : C.Obj) (x : (P.obj a a).V) :
    projectZero P a (insertZero P a x) = x := by
  classical
  change DirectSum.component k C.Obj (fun b => Tail P b 0 b) a
    (DirectSum.component k ℕ (Layer P) 0
      (DirectSum.lof k ℕ (Layer P) 0
        (DirectSum.lof k C.Obj (fun b => Tail P b 0 b) a x))) = x
  rw [DirectSum.component.lof_self, DirectSum.component.lof_self]

/-- Length-zero coefficients inject into the tensor module, before adding the cyclic boundary.
They need not inject into Hochschild homology. -/
theorem insertZero_injective (a : C.Obj) : Function.Injective (insertZero P a) :=
  (show Function.LeftInverse (projectZero P a) (insertZero P a) from
    projectZero_insertZero P a).injective

end ExoticS4.Strict.Trace
