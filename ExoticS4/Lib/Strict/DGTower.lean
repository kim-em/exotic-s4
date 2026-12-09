/-
The transformation tower over a dg source (node K.3d of `PLAN.md`, needed for node K.3m of
`blueprint/blueprint-F.md`; paper F, l.1328-1340).
-/
module

public import ExoticS4.Lib.Strict.GeneratorsCohomology

/-!
# The Hochschild tower of a bimodule over a dg source

`Lib/Strict/Hochschild.lean` builds the Hochschild tower `Coeff.tower` of a complex of bimodules
over a *linear* category: its arrows are closed of degree `0`. Cones of arrows, and so perfect
hulls (node K.3m), need arrows that carry a degree and a differential. This file builds the tower
for such a source.

A `DGLinCat` is a linear category with, on each arrow module, a grading `degH`, a differential
`dH` of degree `1` and the projection `odd` onto the part of odd degree, subject to the Leibniz
rule `d (g ∘ f) = d g ∘ f + ε g ∘ d f` with `ε = 1 - 2 odd`. The parity is part of the data so
that Koszul signs `(-1)^{|f| |x|}` between two elements of unknown degree are linear maps:
`(-1)^{|f| |x|} x · f = x · even f + ε x · odd f`.

A `DGCoeff C` is a complex of `C`-`C`-bimodules with a sign involution `ε`, satisfying the Leibniz
rules `d (g · x) = d g · x + ε g · d x` and `d (x · f) = d x · f + ε x · d f`.

The columns are the same curried cochains as for `Coeff` (`Fam.iter`). On them:

* the vertical differential is the differential of the Hom complex, in the convention where
  arrows act from the right: `(d φ)(f) = d (φ (ε f)) + φ (ε (d f))` (`DGLinCat.cofreeD`);
* the horizontal differential is the Hochschild differential with the Koszul sign on the zeroth
  coface only: `(δ φ)(f₁, …) = (-1)^{|f₁| |φ|} φ(f₂, …) · f₁ - φ(f₂ ∘ f₁, …) + ⋯`; the inner and
  last cofaces are those of `Coeff` (`Fam.next`).

## Main results

* `DGCoeff.tower`: the tower, with `d ∘ d = 0`, `δ ∘ δ = 0` and `d δ = δ d`; so its product
  totalization has `D ∘ D = 0` (`DGCoeff.D_D`).
* `DGCoeff.toCoeff`, `DGCoeff.towerEquiv`: if the arrows are closed (`dH = 0`) and concentrated
  in degree `0` (so `odd = 0`), the tower is the tower `Coeff.tower` of the underlying complex of
  bimodules, with the same columns and differentials; `DGCoeff.cohomologyEquiv` identifies the
  cohomology.

Comparison with the bimodules of `Lib/Strict/Bimodule.lean` (a dg functor gives a `DGCoeff`) and
the extension of `Lib/Strict/GeneratorsMorita.lean` to this tower are not done here.
-/

@[expose] public section

namespace ExoticS4.Strict

open Fam

variable {k : Type} [CommRing k]

/-- A dg linear category: a linear category with graded arrow modules, a differential of
degree `1` and the projection onto the odd part, with the Leibniz rule. -/
structure DGLinCat (k : Type) [CommRing k] extends LinCat k where
  /-- The differential of the arrow modules. -/
  dH : ∀ a b, Hom a b →ₗ[k] Hom a b
  /-- The projection onto the arrows of odd degree. -/
  odd : ∀ a b, Hom a b →ₗ[k] Hom a b
  /-- The arrows of degree `p`. -/
  degH : ∀ a b, ℤ → Submodule k (Hom a b)
  dH_dH : ∀ a b (f : Hom a b), dH a b (dH a b f) = 0
  odd_odd : ∀ a b (f : Hom a b), odd a b (odd a b f) = odd a b f
  odd_dH : ∀ a b (f : Hom a b), odd a b (dH a b f) = dH a b (f - odd a b f)
  odd_comp : ∀ a b c (g : Hom b c) (f : Hom a b), odd a c (comp a b c g f) =
    comp a b c (odd b c g) (f - odd a b f) + comp a b c (g - odd b c g) (odd a b f)
  dH_comp : ∀ a b c (g : Hom b c) (f : Hom a b), dH a c (comp a b c g f) =
    comp a b c (dH b c g) f + comp a b c (g - (2 : k) • odd b c g) (dH a b f)
  dH_deg : ∀ a b p, ∀ f ∈ degH a b p, dH a b f ∈ degH a b (p + 1)
  odd_deg : ∀ a b p, ∀ f ∈ degH a b p, odd a b f ∈ degH a b p
  comp_deg : ∀ a b c p q, ∀ g ∈ degH b c q, ∀ f ∈ degH a b p, comp a b c g f ∈ degH a c (q + p)

namespace DGLinCat

variable (C : DGLinCat k)

/-- The even part `f - odd f`. -/
def even (a b : C.Obj) : C.Hom a b →ₗ[k] C.Hom a b := LinearMap.id - C.odd a b

/-- The sign involution `ε f = (-1)^{|f|} f = even f - odd f`. -/
def sgn (a b : C.Obj) : C.Hom a b →ₗ[k] C.Hom a b := LinearMap.id - (2 : k) • C.odd a b

variable {C}

theorem even_apply {a b : C.Obj} (f : C.Hom a b) : C.even a b f = f - C.odd a b f := rfl

theorem sgn_apply {a b : C.Obj} (f : C.Hom a b) : C.sgn a b f = f - (2 : k) • C.odd a b f := rfl

theorem odd_sgn {a b : C.Obj} (f : C.Hom a b) : C.odd a b (C.sgn a b f) = -C.odd a b f := by
  rw [sgn_apply, map_sub, map_smul, C.odd_odd]; module

theorem even_sgn {a b : C.Obj} (f : C.Hom a b) : C.even a b (C.sgn a b f) = C.even a b f := by
  rw [even_apply, even_apply, odd_sgn, sgn_apply]; module

theorem sgn_sgn {a b : C.Obj} (f : C.Hom a b) : C.sgn a b (C.sgn a b f) = f := by
  rw [sgn_apply (C.sgn a b f), odd_sgn, sgn_apply]; module

theorem odd_even {a b : C.Obj} (f : C.Hom a b) : C.odd a b (C.even a b f) = 0 := by
  rw [even_apply, map_sub, C.odd_odd, sub_self]

theorem sgn_even {a b : C.Obj} (f : C.Hom a b) : C.sgn a b (C.even a b f) = C.even a b f := by
  rw [sgn_apply, odd_even, smul_zero, sub_zero]

theorem sgn_odd {a b : C.Obj} (f : C.Hom a b) : C.sgn a b (C.odd a b f) = -C.odd a b f := by
  rw [sgn_apply, C.odd_odd]; module

theorem even_comp {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) :
    C.even a c (C.comp a b c g f) = C.comp a b c (C.even b c g) (C.even a b f) +
      C.comp a b c (C.odd b c g) (C.odd a b f) := by
  rw [even_apply, C.odd_comp, even_apply, even_apply]
  simp only [map_sub, LinearMap.sub_apply]
  abel

theorem odd_comp' {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) :
    C.odd a c (C.comp a b c g f) = C.comp a b c (C.odd b c g) (C.even a b f) +
      C.comp a b c (C.even b c g) (C.odd a b f) :=
  C.odd_comp a b c g f

theorem sgn_comp {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) :
    C.sgn a c (C.comp a b c g f) = C.comp a b c (C.sgn b c g) (C.sgn a b f) := by
  rw [sgn_apply, C.odd_comp, sgn_apply, sgn_apply]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_add]
  module

theorem odd_dH' {a b : C.Obj} (f : C.Hom a b) :
    C.odd a b (C.dH a b f) = C.dH a b (C.even a b f) := C.odd_dH a b f

theorem even_dH {a b : C.Obj} (f : C.Hom a b) :
    C.even a b (C.dH a b f) = C.dH a b (C.odd a b f) := by
  rw [even_apply, C.odd_dH, map_sub, sub_sub_cancel]

theorem dH_sgn {a b : C.Obj} (f : C.Hom a b) :
    C.dH a b (C.sgn a b f) = -C.sgn a b (C.dH a b f) := by
  simp only [sgn_apply, C.odd_dH, map_sub, map_smul]; module

theorem sgn_dH_sgn {a b : C.Obj} (f : C.Hom a b) :
    C.sgn a b (C.dH a b (C.sgn a b f)) = -C.dH a b f := by
  rw [dH_sgn, map_neg, sgn_sgn]

theorem dH_comp' {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) :
    C.dH a c (C.comp a b c g f) =
      C.comp a b c (C.dH b c g) f + C.comp a b c (C.sgn b c g) (C.dH a b f) :=
  C.dH_comp a b c g f

theorem sgn_deg {a b : C.Obj} {p : ℤ} {f : C.Hom a b} (hf : f ∈ C.degH a b p) :
    C.sgn a b f ∈ C.degH a b p :=
  sub_mem hf (Submodule.smul_mem _ _ (C.odd_deg a b p f hf))

theorem even_deg {a b : C.Obj} {p : ℤ} {f : C.Hom a b} (hf : f ∈ C.degH a b p) :
    C.even a b f ∈ C.degH a b p :=
  sub_mem hf (C.odd_deg a b p f hf)

/-! ### Signs and the Hom differential on one-step cochains -/

variable {W W' : Fam C.toLinCat}

/-- The sign on one-step cochains: `(ε φ)(f) = ε (φ (ε f))`. -/
def cofreeSgn (e : Fam.Hom W W) : Fam.Hom W.cofree W.cofree := fun a =>
  { toFun := fun φ a' => (e a') ∘ₗ (φ a') ∘ₗ (C.sgn a a')
    map_add' := fun φ ψ => by funext a'; ext f; exact map_add (e a') _ _
    map_smul' := fun c φ => by funext a'; ext f; exact map_smul (e a') c _ }

@[simp] theorem cofreeSgn_apply (e : Fam.Hom W W) {a a' : C.Obj} (φ : W.cofree.X a)
    (f : C.Hom a a') : cofreeSgn e a φ a' f = e a' (φ a' (C.sgn a a' f)) := rfl

/-- The differential of the Hom complex on one-step cochains, with arrows acting from the
right: `(d φ)(f) = d (φ (ε f)) + φ (ε (d f))`. -/
def cofreeD (d : Fam.Hom W W) : Fam.Hom W.cofree W.cofree := fun a =>
  { toFun := fun φ a' => (d a') ∘ₗ (φ a') ∘ₗ (C.sgn a a') + (φ a') ∘ₗ (C.sgn a a' ∘ₗ C.dH a a')
    map_add' := fun φ ψ => by
      funext a'; ext f
      change d a' ((φ a' + ψ a') (C.sgn a a' f)) + (φ a' + ψ a') (C.sgn a a' (C.dH a a' f)) =
        (d a' (φ a' (C.sgn a a' f)) + φ a' (C.sgn a a' (C.dH a a' f))) +
          (d a' (ψ a' (C.sgn a a' f)) + ψ a' (C.sgn a a' (C.dH a a' f)))
      simp only [LinearMap.add_apply, map_add]
      abel
    map_smul' := fun c φ => by
      funext a'; ext f
      change d a' ((c • φ a') (C.sgn a a' f)) + (c • φ a') (C.sgn a a' (C.dH a a' f)) =
        c • (d a' (φ a' (C.sgn a a' f)) + φ a' (C.sgn a a' (C.dH a a' f)))
      simp only [LinearMap.smul_apply, map_smul, smul_add] }

@[simp] theorem cofreeD_apply (d : Fam.Hom W W) {a a' : C.Obj} (φ : W.cofree.X a)
    (f : C.Hom a a') :
    cofreeD d a φ a' f = d a' (φ a' (C.sgn a a' f)) + φ a' (C.sgn a a' (C.dH a a' f)) := rfl

theorem cofreeSgn_cofreeSgn (e : Fam.Hom W W) (he : ∀ a x, e a (e a x) = x) (a : C.Obj)
    (φ : W.cofree.X a) : cofreeSgn e a (cofreeSgn e a φ) = φ := by
  funext a'; ext f
  rw [cofreeSgn_apply, cofreeSgn_apply, sgn_sgn, he]

theorem cofreeD_cofreeD (d : Fam.Hom W W) (hd : ∀ a x, d a (d a x) = 0) (a : C.Obj)
    (φ : W.cofree.X a) : cofreeD d a (cofreeD d a φ) = 0 := by
  funext a'; ext f
  simp only [cofreeD_apply, map_add, hd, sgn_sgn, sgn_dH_sgn, C.dH_dH, map_neg, map_zero,
    cofree_zero_apply, LinearMap.zero_apply]
  abel

theorem cofreeD_cofreeSgn (d e : Fam.Hom W W) (hde : ∀ a x, d a (e a x) = -e a (d a x))
    (a : C.Obj) (φ : W.cofree.X a) :
    cofreeD d a (cofreeSgn e a φ) = -cofreeSgn e a (cofreeD d a φ) := by
  funext a'; ext f
  simp only [cofreeD_apply, cofreeSgn_apply, cofree_neg_apply, LinearMap.neg_apply, hde,
    sgn_sgn, sgn_dH_sgn, map_add, map_neg]
  abel

/-- Postcomposition with a map `R` satisfying a Leibniz rule `d (R x) = R (d x) + R' (ε x)`. -/
theorem cofreeD_cofreeMap (d : Fam.Hom W W) (e : Fam.Hom W W) (d' : Fam.Hom W' W')
    (R R' : Fam.Hom W W') (h : ∀ a x, d' a (R a x) = R a (d a x) + R' a (e a x)) (a : C.Obj)
    (φ : W.cofree.X a) :
    cofreeD d' a (cofreeMap R a φ) =
      cofreeMap R a (cofreeD d a φ) + cofreeMap R' a (cofreeSgn e a φ) := by
  funext a'; ext f
  simp only [cofreeD_apply, cofreeMap_apply, cofree_add_apply, LinearMap.add_apply,
    cofreeSgn_apply, h, map_add]
  abel

theorem cofreeSgn_cofreeMap (e : Fam.Hom W W) (e' : Fam.Hom W' W') (R R' : Fam.Hom W W')
    (h : ∀ a x, e' a (R a x) = R' a (e a x)) (a : C.Obj) (φ : W.cofree.X a) :
    cofreeSgn e' a (cofreeMap R a φ) = cofreeMap R' a (cofreeSgn e a φ) := by
  funext a'; ext f
  simp only [cofreeSgn_apply, cofreeMap_apply, h]

theorem cofreeSgn_pre (e : Fam.Hom W W) {a a' : C.Obj} (f : C.Hom a a') (φ : W.cofree.X a) :
    cofreeSgn e a' (W.pre f φ) = W.pre (C.sgn a a' f) (cofreeSgn e a φ) := by
  funext a''; ext g
  simp only [cofreeSgn_apply, pre_apply, comp₂, C.sgn_comp, sgn_sgn]

theorem cofreeD_pre (d : Fam.Hom W W) {a a' : C.Obj} (f : C.Hom a a') (φ : W.cofree.X a) :
    cofreeD d a' (W.pre (C.sgn a a' f) φ) + W.pre (C.sgn a a' (C.dH a a' f)) φ =
      W.pre f (cofreeD d a φ) := by
  funext a''; ext g
  simp only [cofree_add_apply, LinearMap.add_apply, cofreeD_apply, pre_apply, comp₂,
    C.dH_comp', C.sgn_comp, sgn_sgn, map_add]
  abel

/-- `next D` commutes with the Hom differential if `D` does. -/
theorem next_cofreeD (d : Fam.Hom W W) (D : Fam.Hom W W.cofree)
    (hD : ∀ a x, D a (d a x) = cofreeD d a (D a x)) (a : C.Obj) (φ : W.cofree.X a) :
    next D a (cofreeD d a φ) = cofreeD (cofreeD d) a (next D a φ) := by
  funext a'; ext f : 1
  rw [cofreeD_apply (cofreeD d), next_apply, next_apply, next_apply, map_neg, map_add, ← hD,
    ← cofreeD_pre d f φ, cofreeD_apply d, map_add]
  abel

/-- `next D` commutes with the sign if `D` does. -/
theorem next_cofreeSgn (e : Fam.Hom W W) (D : Fam.Hom W W.cofree)
    (hD : ∀ a x, D a (e a x) = cofreeSgn e a (D a x)) (a : C.Obj) (φ : W.cofree.X a) :
    next D a (cofreeSgn e a φ) = cofreeSgn (cofreeSgn e) a (next D a φ) := by
  funext a'; ext f : 1
  rw [cofreeSgn_apply (cofreeSgn e), next_apply, next_apply, map_neg, map_add, ← hD,
    cofreeSgn_pre, sgn_sgn, cofreeSgn_apply]

/-! ### Iterated cochains -/

/-- The sign on `s`-step cochains. -/
def sgnIter (e : Fam.Hom W W) : ∀ s, Fam.Hom (W.iter s) (W.iter s)
  | 0 => e
  | s + 1 => cofreeSgn (sgnIter e s)

/-- The Hom differential on `s`-step cochains. -/
def dIter (d : Fam.Hom W W) : ∀ s, Fam.Hom (W.iter s) (W.iter s)
  | 0 => d
  | s + 1 => cofreeD (dIter d s)

theorem sgnIter_succ_apply (e : Fam.Hom W W) (s : ℕ) {a a' : C.Obj} (φ : (W.iter (s + 1)).X a)
    (f : C.Hom a a') : sgnIter e (s + 1) a φ a' f = sgnIter e s a' (φ a' (C.sgn a a' f)) := rfl

theorem dIter_succ_apply (d : Fam.Hom W W) (s : ℕ) {a a' : C.Obj} (φ : (W.iter (s + 1)).X a)
    (f : C.Hom a a') :
    dIter d (s + 1) a φ a' f =
      dIter d s a' (φ a' (C.sgn a a' f)) + φ a' (C.sgn a a' (C.dH a a' f)) := rfl

theorem sgnIter_sgnIter (e : Fam.Hom W W) (he : ∀ a x, e a (e a x) = x) :
    ∀ s a x, sgnIter e s a (sgnIter e s a x) = x
  | 0 => he
  | s + 1 => fun a x => cofreeSgn_cofreeSgn (sgnIter e s) (sgnIter_sgnIter e he s) a x

theorem dIter_dIter (d : Fam.Hom W W) (hd : ∀ a x, d a (d a x) = 0) :
    ∀ s a x, dIter d s a (dIter d s a x) = 0
  | 0 => hd
  | s + 1 => fun a x => cofreeD_cofreeD (dIter d s) (dIter_dIter d hd s) a x

theorem dIter_sgnIter (d e : Fam.Hom W W) (hde : ∀ a x, d a (e a x) = -e a (d a x)) :
    ∀ s a x, dIter d s a (sgnIter e s a x) = -sgnIter e s a (dIter d s a x)
  | 0 => hde
  | s + 1 => fun a x =>
    cofreeD_cofreeSgn (dIter d s) (sgnIter e s) (dIter_sgnIter d e hde s) a x

theorem dIter_iterMap (d e : Fam.Hom W W) (d' : Fam.Hom W' W') (R R' : Fam.Hom W W')
    (h : ∀ a x, d' a (R a x) = R a (d a x) + R' a (e a x)) :
    ∀ s a x, dIter d' s a (iterMap R s a x) =
      iterMap R s a (dIter d s a x) + iterMap R' s a (sgnIter e s a x)
  | 0 => h
  | s + 1 => fun a x =>
    cofreeD_cofreeMap (dIter d s) (sgnIter e s) (dIter d' s) (iterMap R s) (iterMap R' s)
      (dIter_iterMap d e d' R R' h s) a x

theorem sgnIter_iterMap (e : Fam.Hom W W) (e' : Fam.Hom W' W') (R R' : Fam.Hom W W')
    (h : ∀ a x, e' a (R a x) = R' a (e a x)) :
    ∀ s a x, sgnIter e' s a (iterMap R s a x) = iterMap R' s a (sgnIter e s a x)
  | 0 => h
  | s + 1 => fun a x =>
    cofreeSgn_cofreeMap (sgnIter e s) (sgnIter e' s) (iterMap R s) (iterMap R' s)
      (sgnIter_iterMap e e' R R' h s) a x

theorem iterMap_neg (R : Fam.Hom W W') : ∀ s, iterMap (-R) s = -iterMap R s
  | 0 => rfl
  | s + 1 => by simp only [iterMap, iterMap_neg R s]; rfl

/-! ### Degrees -/

/-- Graded one-step cochains: `φ` has degree `t` if it maps arrows of degree `p` to values of
degree `p + t`. -/
def cofreeDeg (D : ∀ a, ℤ → Submodule k (W.X a)) (a : C.Obj) (t : ℤ) :
    Submodule k (W.cofree.X a) where
  carrier := {φ | ∀ a' p (f : C.Hom a a'), f ∈ C.degH a a' p → φ a' f ∈ D a' (p + t)}
  add_mem' ha hb a' p f hf := add_mem (ha a' p f hf) (hb a' p f hf)
  zero_mem' _ _ _ _ := zero_mem _
  smul_mem' c _ ha a' p f hf := Submodule.smul_mem _ c (ha a' p f hf)

/-- Graded `s`-step cochains. -/
def iterDeg (D : ∀ a, ℤ → Submodule k (W.X a)) : ∀ s a, ℤ → Submodule k ((W.iter s).X a)
  | 0 => D
  | s + 1 => cofreeDeg (iterDeg D s)

variable {D : ∀ a, ℤ → Submodule k (W.X a)} {D' : ∀ a, ℤ → Submodule k (W'.X a)}

theorem dIter_deg (d : Fam.Hom W W) (hd : ∀ a t, ∀ x ∈ D a t, d a x ∈ D a (t + 1)) :
    ∀ s a t, ∀ x ∈ iterDeg D s a t, dIter d s a x ∈ iterDeg D s a (t + 1)
  | 0 => hd
  | s + 1 => fun a t φ hφ a' p f hf => by
    rw [dIter_succ_apply]
    refine add_mem ?_ ?_
    · have := dIter_deg d hd s a' (p + t) _ (hφ a' p _ (sgn_deg hf))
      rwa [add_assoc] at this
    · have := hφ a' (p + 1) _ (sgn_deg (C.dH_deg _ _ p f hf))
      rwa [add_right_comm, add_assoc] at this

theorem sgnIter_deg (e : Fam.Hom W W) (he : ∀ a t, ∀ x ∈ D a t, e a x ∈ D a t) :
    ∀ s a t, ∀ x ∈ iterDeg D s a t, sgnIter e s a x ∈ iterDeg D s a t
  | 0 => he
  | s + 1 => fun _ _ _ hφ a' p _ hf => sgnIter_deg e he s a' _ _ (hφ a' p _ (sgn_deg hf))

theorem iterMap_deg (R : Fam.Hom W W') (q : ℤ)
    (hR : ∀ a t, ∀ x ∈ D a t, R a x ∈ D' a (q + t)) :
    ∀ s a t, ∀ x ∈ iterDeg D s a t, iterMap R s a x ∈ iterDeg D' s a (q + t)
  | 0 => hR
  | s + 1 => fun _ t _ hφ a' p f hf => by
    have := iterMap_deg R q hR s a' (p + t) _ (hφ a' p f hf)
    rwa [add_left_comm] at this

theorem pre_deg {a a' : C.Obj} {p t : ℤ} {f : C.Hom a a'} (hf : f ∈ C.degH a a' p)
    {φ : W.cofree.X a} (hφ : φ ∈ cofreeDeg D a t) : W.pre f φ ∈ cofreeDeg D a' (p + t) :=
  fun a'' q g hg => by
    have := hφ a'' (q + p) _ (C.comp_deg _ _ _ p q g hg f hf)
    rwa [add_assoc] at this

theorem next_deg (N : Fam.Hom W W.cofree)
    (hN : ∀ a t, ∀ x ∈ D a t, N a x ∈ cofreeDeg D a t) (a : C.Obj) (t : ℤ)
    (φ : W.cofree.X a) (hφ : φ ∈ cofreeDeg D a t) : next N a φ ∈ cofreeDeg (cofreeDeg D) a t :=
  fun a' p f hf => by
    rw [next_apply]
    exact neg_mem (add_mem (pre_deg hf hφ) (hN a' (p + t) _ (hφ a' p f hf)))

end DGLinCat

open DGLinCat

/-- A complex of bimodules over a dg linear category, with its sign involution: `B a b` is
covariant in `b` through `l` and contravariant in `a` through `r`. -/
structure DGCoeff (C : DGLinCat k) where
  /-- The values. -/
  B : C.Obj → Fam C.toLinCat
  /-- The left action `g · x`. -/
  l : ∀ (a : C.Obj) {b b' : C.Obj}, C.Hom b b' →ₗ[k] (B a).X b →ₗ[k] (B a).X b'
  /-- The right action `x · f`. -/
  r : ∀ {a a' : C.Obj} (b : C.Obj), C.Hom a a' →ₗ[k] (B a').X b →ₗ[k] (B a).X b
  /-- The differential. -/
  d : ∀ a, Fam.Hom (B a) (B a)
  /-- The sign involution `x ↦ (-1)^{|x|} x`. -/
  sgn : ∀ a, Fam.Hom (B a) (B a)
  /-- The part of degree `t`. -/
  deg : ∀ a b, ℤ → Submodule k ((B a).X b)
  l_l : ∀ a {b b' b''} (g : C.Hom b b') (g' : C.Hom b' b'') (x : (B a).X b),
    l a g' (l a g x) = l a (comp₂ C.toLinCat b b' b'' g' g) x
  r_r : ∀ {a a' a''} b (f : C.Hom a a') (f' : C.Hom a' a'') (x : (B a'').X b),
    r b f (r b f' x) = r b (comp₂ C.toLinCat a a' a'' f' f) x
  l_r : ∀ {a a' b b'} (f : C.Hom a a') (g : C.Hom b b') (x : (B a').X b),
    l a g (r b f x) = r b' f (l a' g x)
  d_d : ∀ a b (x : (B a).X b), d a b (d a b x) = 0
  sgn_sgn : ∀ a b (x : (B a).X b), sgn a b (sgn a b x) = x
  d_sgn : ∀ a b (x : (B a).X b), d a b (sgn a b x) = -sgn a b (d a b x)
  sgn_l : ∀ a {b b'} (g : C.Hom b b') (x : (B a).X b),
    sgn a b' (l a g x) = l a (C.sgn b b' g) (sgn a b x)
  sgn_r : ∀ {a a'} b (f : C.Hom a a') (x : (B a').X b),
    sgn a b (r b f x) = r b (C.sgn a a' f) (sgn a' b x)
  d_l : ∀ a {b b'} (g : C.Hom b b') (x : (B a).X b),
    d a b' (l a g x) = l a (C.dH b b' g) x + l a (C.sgn b b' g) (d a b x)
  d_r : ∀ {a a'} b (f : C.Hom a a') (x : (B a').X b),
    d a b (r b f x) = r b f (d a' b x) + r b (C.dH a a' f) (sgn a' b x)
  d_deg : ∀ a b t, ∀ x ∈ deg a b t, d a b x ∈ deg a b (t + 1)
  sgn_deg : ∀ a b t, ∀ x ∈ deg a b t, sgn a b x ∈ deg a b t
  l_deg : ∀ a {b b'} (g : C.Hom b b') p t, g ∈ C.degH b b' p →
    ∀ x ∈ deg a b t, l a g x ∈ deg a b' (p + t)
  r_deg : ∀ {a a'} b (f : C.Hom a a') p t, f ∈ C.degH a a' p →
    ∀ x ∈ deg a' b t, r b f x ∈ deg a b (p + t)

namespace DGCoeff

variable {C : DGLinCat k} (M : DGCoeff C)

/-- The right action by `f : a → a'` as a map of families `B a' → B a`. -/
def rho {a a' : C.Obj} (f : C.Hom a a') : Fam.Hom (M.B a') (M.B a) := fun b => M.r b f

theorem rho_add {a a' : C.Obj} (f f' : C.Hom a a') : M.rho (f + f') = M.rho f + M.rho f' := by
  funext b; exact map_add (M.r b) f f'

theorem rho_smul {a a' : C.Obj} (c : k) (f : C.Hom a a') : M.rho (c • f) = c • M.rho f := by
  funext b; exact map_smul (M.r b) c f

theorem rho_neg {a a' : C.Obj} (f : C.Hom a a') : M.rho (-f) = -M.rho f := by
  funext b; exact map_neg (M.r b) f

theorem rho_rho {a a' a'' : C.Obj} (f : C.Hom a a') (f' : C.Hom a' a'') :
    (fun b => M.rho f b ∘ₗ M.rho f' b) = M.rho (comp₂ C.toLinCat a a' a'' f' f) := by
  funext b; ext x; exact M.r_r b f f' x

theorem iterMap_rho_rho {a a' a'' : C.Obj} (f : C.Hom a a') (f' : C.Hom a' a'') (s : ℕ)
    (b : C.Obj) (x : ((M.B a'').iter s).X b) :
    iterMap (M.rho f) s b (iterMap (M.rho f') s b x) =
      iterMap (M.rho (C.comp a a' a'' f' f)) s b x := by
  rw [iterMap_comp_apply, M.rho_rho]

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

@[simp] theorem D0_apply (a : C.Obj) {b b' : C.Obj} (x : (M.B a).X b) (g : C.Hom b b') :
    M.D0 a b x b' g = -M.l a g x := rfl

/-- The inner cofaces and the last coface on `s`-cochains starting at `a`. -/
def Ds (a : C.Obj) : ∀ s, Fam.Hom ((M.B a).iter s) ((M.B a).iter (s + 1))
  | 0 => M.D0 a
  | s + 1 => next (Ds a s)

theorem D0_D0 (a b : C.Obj) (x : (M.B a).X b) : next (M.D0 a) b (M.D0 a b x) = 0 := by
  funext b'; ext g : 1
  rw [next_apply]
  funext b''; ext g' : 1
  change -(-M.l a (comp₂ C.toLinCat b b' b'' g' g) x + -M.l a g' (-M.l a g x)) = 0
  rw [map_neg, M.l_l]
  abel

theorem Ds_Ds (a : C.Obj) : ∀ s b (x : ((M.B a).iter s).X b),
    M.Ds a (s + 1) b (M.Ds a s b x) = 0
  | 0 => M.D0_D0 a
  | s + 1 => fun b x => next_next (M.Ds a s) (Ds_Ds a s) b x

theorem Ds_iterMap {a a' : C.Obj} (ρ : Fam.Hom (M.B a') (M.B a))
    (h : ∀ b (x : (M.B a').X b), M.D0 a b (ρ b x) = cofreeMap ρ b (M.D0 a' b x)) :
    ∀ s b (x : ((M.B a').iter s).X b),
      M.Ds a s b (iterMap ρ s b x) = iterMap ρ (s + 1) b (M.Ds a' s b x)
  | 0 => h
  | s + 1 => fun b x =>
    next_cofreeMap (M.Ds a' s) (M.Ds a s) (iterMap ρ s) (Ds_iterMap ρ h s) b x

theorem D0_rho {a a' : C.Obj} (f : C.Hom a a') (b : C.Obj) (x : (M.B a').X b) :
    M.D0 a b (M.rho f b x) = cofreeMap (M.rho f) b (M.D0 a' b x) := by
  funext b'; ext g : 1
  change -M.l a g (M.r b f x) = M.r b' f (-M.l a' g x)
  rw [M.l_r, map_neg]

theorem D0_sgn (a b : C.Obj) (x : (M.B a).X b) :
    M.D0 a b (M.sgn a b x) = cofreeSgn (M.sgn a) b (M.D0 a b x) := by
  funext b'; ext g : 1
  change -M.l a g (M.sgn a b x) = M.sgn a b' (-M.l a (C.sgn b b' g) x)
  rw [map_neg, M.sgn_l, DGLinCat.sgn_sgn]

theorem Ds_sgnIter (a : C.Obj) : ∀ s b (x : ((M.B a).iter s).X b),
    M.Ds a s b (sgnIter (M.sgn a) s b x) = sgnIter (M.sgn a) (s + 1) b (M.Ds a s b x)
  | 0 => M.D0_sgn a
  | s + 1 => fun b x =>
    next_cofreeSgn (sgnIter (M.sgn a) s) (M.Ds a s) (Ds_sgnIter a s) b x

theorem D0_d (a b : C.Obj) (x : (M.B a).X b) :
    M.D0 a b (M.d a b x) = cofreeD (M.d a) b (M.D0 a b x) := by
  funext b'; ext g : 1
  change -M.l a g (M.d a b x) =
    M.d a b' (-M.l a (C.sgn b b' g) x) + -M.l a (C.sgn b b' (C.dH b b' g)) x
  rw [map_neg, M.d_l, C.dH_sgn, DGLinCat.sgn_sgn, map_neg, LinearMap.neg_apply]
  abel

theorem Ds_dIter (a : C.Obj) : ∀ s b (x : ((M.B a).iter s).X b),
    M.Ds a s b (dIter (M.d a) s b x) = dIter (M.d a) (s + 1) b (M.Ds a s b x)
  | 0 => M.D0_d a
  | s + 1 => fun b x => next_cofreeD (dIter (M.d a) s) (M.Ds a s) (Ds_dIter a s) b x

theorem Ds_deg (a : C.Obj) : ∀ s b t, ∀ x ∈ iterDeg (M.deg a) s b t,
    M.Ds a s b x ∈ iterDeg (M.deg a) (s + 1) b t
  | 0 => fun _ t x hx _ p g hg => neg_mem (M.l_deg a g p t hg x hx)
  | s + 1 => fun b t φ hφ => next_deg (M.Ds a s) (Ds_deg a s) b t φ hφ

/-! ### The zeroth coface with its Koszul sign -/

/-- The right action by `f` on `s`-cochains with the Koszul sign `(-1)^{|f| |φ|}`:
`φ ↦ φ · even f + ε φ · odd f`. -/
def kos {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (b : C.Obj) :
    ((M.B a').iter s).X b →ₗ[k] ((M.B a).iter s).X b :=
  iterMap (M.rho (C.even a a' f)) s b +
    iterMap (M.rho (C.odd a a' f)) s b ∘ₗ sgnIter (M.sgn a') s b

theorem kos_apply {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (b : C.Obj)
    (x : ((M.B a').iter s).X b) :
    M.kos f s b x = iterMap (M.rho (C.even a a' f)) s b x +
      iterMap (M.rho (C.odd a a' f)) s b (sgnIter (M.sgn a') s b x) := rfl

theorem kos_add {a a' : C.Obj} (f f' : C.Hom a a') (s : ℕ) (b : C.Obj)
    (x : ((M.B a').iter s).X b) : M.kos (f + f') s b x = M.kos f s b x + M.kos f' s b x := by
  simp only [kos_apply, map_add, rho_add, iterMap_add, Pi.add_apply, LinearMap.add_apply]
  abel

theorem kos_smul {a a' : C.Obj} (c : k) (f : C.Hom a a') (s : ℕ) (b : C.Obj)
    (x : ((M.B a').iter s).X b) : M.kos (c • f) s b x = c • M.kos f s b x := by
  simp only [kos_apply, map_smul, rho_smul, iterMap_smul, Pi.smul_apply, LinearMap.smul_apply,
    smul_add]

theorem sgnIter_rho {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (b : C.Obj)
    (x : ((M.B a').iter s).X b) :
    sgnIter (M.sgn a) s b (iterMap (M.rho f) s b x) =
      iterMap (M.rho (C.sgn a a' f)) s b (sgnIter (M.sgn a') s b x) :=
  sgnIter_iterMap (M.sgn a') (M.sgn a) (M.rho f) (M.rho (C.sgn a a' f))
    (fun b x => M.sgn_r b f x) s b x

theorem sgnIter_kos {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (b : C.Obj)
    (x : ((M.B a').iter s).X b) :
    sgnIter (M.sgn a) s b (M.kos (C.sgn a a' f) s b x) =
      M.kos f s b (sgnIter (M.sgn a') s b x) := by
  rw [kos_apply, kos_apply, map_add, sgnIter_rho, sgnIter_rho, even_sgn, odd_sgn, sgn_even,
    map_neg, sgn_odd, neg_neg, sgnIter_sgnIter _ (M.sgn_sgn a') s b x]

theorem kos_kos {a a' a'' : C.Obj} (f : C.Hom a a') (g : C.Hom a' a'') (s : ℕ) (b : C.Obj)
    (x : ((M.B a'').iter s).X b) :
    iterMap (M.rho (C.even a a' f)) s b (M.kos g s b x) +
        iterMap (M.rho (C.odd a a' f)) s b (M.kos g s b (sgnIter (M.sgn a'') s b x)) =
      M.kos (C.comp a a' a'' g f) s b x := by
  simp only [kos_apply, map_add, M.iterMap_rho_rho, sgnIter_sgnIter _ (M.sgn_sgn a'') s b x,
    C.even_comp, C.odd_comp', M.rho_add, iterMap_add, Pi.add_apply, LinearMap.add_apply]
  abel

theorem Ds_kos {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (b : C.Obj)
    (x : ((M.B a').iter s).X b) :
    M.Ds a s b (M.kos f s b x) = M.kos f (s + 1) b (M.Ds a' s b x) := by
  rw [kos_apply, kos_apply, map_add, M.Ds_iterMap _ (M.D0_rho _), M.Ds_iterMap _ (M.D0_rho _),
    Ds_sgnIter]

theorem dIter_rho {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (b : C.Obj)
    (x : ((M.B a').iter s).X b) :
    dIter (M.d a) s b (iterMap (M.rho f) s b x) =
      iterMap (M.rho f) s b (dIter (M.d a') s b x) +
        iterMap (M.rho (C.dH a a' f)) s b (sgnIter (M.sgn a') s b x) :=
  dIter_iterMap (M.d a') (M.sgn a') (M.d a) (M.rho f) (M.rho (C.dH a a' f))
    (fun b x => M.d_r b f x) s b x

theorem dIter_kos {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (b : C.Obj)
    (x : ((M.B a').iter s).X b) :
    dIter (M.d a) s b (M.kos (C.sgn a a' f) s b x) + M.kos (C.sgn a a' (C.dH a a' f)) s b x =
      M.kos f s b (dIter (M.d a') s b x) := by
  simp only [kos_apply, map_add, dIter_rho, even_sgn, odd_sgn, C.even_dH, C.odd_dH', map_neg,
    rho_neg, iterMap_neg, Pi.neg_apply, LinearMap.neg_apply,
    dIter_sgnIter _ _ (M.d_sgn a') s b x, sgnIter_sgnIter _ (M.sgn_sgn a') s b x]
  abel

theorem kos_deg {a a' : C.Obj} {f : C.Hom a a'} {p : ℤ} (hf : f ∈ C.degH a a' p) (s : ℕ)
    (b : C.Obj) (t : ℤ) (x : ((M.B a').iter s).X b) (hx : x ∈ iterDeg (M.deg a') s b t) :
    M.kos f s b x ∈ iterDeg (M.deg a) s b (p + t) :=
  add_mem (iterMap_deg _ p (fun b t y hy => M.r_deg b _ p t (even_deg hf) y hy) s b t x hx)
    (iterMap_deg _ p (fun b t y hy => M.r_deg b _ p t (C.odd_deg _ _ p f hf) y hy) s b t _
      (sgnIter_deg _ (M.sgn_deg a') s b t x hx))

/-! ### The tower -/

/-- Column `s`: families over `a` of `s`-cochains on strings starting at `a`. -/
abbrev Col (s : ℕ) : Type := ∀ a, ((M.B a).iter s).X a

/-- The zeroth coface with its Koszul sign: `(δ₀ φ)(f₁, f₂, …) = (-1)^{|f₁| |φ|} φ(f₂, …) · f₁`. -/
def δ0 (s : ℕ) : M.Col s →ₗ[k] M.Col (s + 1) where
  toFun φ a a' :=
    { toFun := fun f => M.kos f s a' (φ a')
      map_add' := fun f f' => M.kos_add f f' s a' _
      map_smul' := fun c f => M.kos_smul c f s a' _ }
  map_add' φ ψ := by
    funext a a'; ext f
    exact map_add (M.kos f s a') _ _
  map_smul' c φ := by
    funext a a'; ext f
    exact map_smul (M.kos f s a') c _

@[simp] theorem δ0_apply (s : ℕ) (φ : M.Col s) (a a' : C.Obj) (f : C.Hom a a') :
    M.δ0 s φ a a' f = M.kos f s a' (φ a') := rfl

/-- The remaining cofaces. -/
def δ1 (s : ℕ) : M.Col s →ₗ[k] M.Col (s + 1) where
  toFun φ a := M.Ds a s a (φ a)
  map_add' φ ψ := by funext a; exact map_add (M.Ds a s a) _ _
  map_smul' c φ := by funext a; exact map_smul (M.Ds a s a) c _

/-- The Hochschild differential. -/
def δ (s : ℕ) : M.Col s →ₗ[k] M.Col (s + 1) := M.δ0 s + M.δ1 s

/-- The vertical differential: the differential of the Hom complex. -/
def dv (s : ℕ) : M.Col s →ₗ[k] M.Col s where
  toFun φ a := dIter (M.d a) s a (φ a)
  map_add' φ ψ := by funext a; exact map_add (dIter (M.d a) s a) _ _
  map_smul' c φ := by funext a; exact map_smul (dIter (M.d a) s a) c _

theorem δ_δ (s : ℕ) (φ : M.Col s) : M.δ (s + 1) (M.δ s φ) = 0 := by
  have h1 : M.δ1 (s + 1) (M.δ1 s φ) = 0 := by
    funext a; exact M.Ds_Ds a s a (φ a)
  have h2 : M.δ0 (s + 1) (M.δ0 s φ) + M.δ1 (s + 1) (M.δ0 s φ) + M.δ0 (s + 1) (M.δ1 s φ) = 0 := by
    funext a a'; ext f : 1
    let P : ((M.B a).iter (s + 1)).X a' := ((M.B a).iter s).pre f (M.δ0 s φ a)
    let Q : ((M.B a).iter (s + 1)).X a' := M.Ds a s a' (M.kos f s a' (φ a'))
    have e1 : M.δ0 (s + 1) (M.δ0 s φ) a a' f = P := by
      funext a''; ext g : 1
      change iterMap (M.rho (C.even a a' f)) s a'' (M.kos g s a'' (φ a'')) +
          iterMap (M.rho (C.odd a a' f)) s a''
            (sgnIter (M.sgn a') s a'' (M.kos (C.sgn a' a'' g) s a'' (φ a''))) =
        M.kos (C.comp a a' a'' g f) s a'' (φ a'')
      rw [sgnIter_kos, kos_kos]
    have e2 : M.δ1 (s + 1) (M.δ0 s φ) a a' f = -(P + Q) := rfl
    have e3 : M.δ0 (s + 1) (M.δ1 s φ) a a' f = Q := (M.Ds_kos f s a' (φ a')).symm
    change M.δ0 (s + 1) (M.δ0 s φ) a a' f + M.δ1 (s + 1) (M.δ0 s φ) a a' f +
      M.δ0 (s + 1) (M.δ1 s φ) a a' f = 0
    rw [e1, e2, e3]
    abel
  simp only [δ, LinearMap.add_apply, map_add]
  rw [h1, add_zero]
  exact h2

theorem dv_δ (s : ℕ) (φ : M.Col s) : M.dv (s + 1) (M.δ s φ) = M.δ s (M.dv s φ) := by
  simp only [δ, LinearMap.add_apply, map_add]
  congr 1
  · funext a a'; ext f : 1
    exact M.dIter_kos f s a' (φ a')
  · funext a; exact (M.Ds_dIter a s a (φ a)).symm

/-- The degree-`t` part of column `s`. -/
def colDeg (s : ℕ) (t : ℤ) : Submodule k (M.Col s) where
  carrier := {φ | ∀ a, φ a ∈ iterDeg (M.deg a) s a t}
  add_mem' ha hb a := add_mem (ha a) (hb a)
  zero_mem' _ := zero_mem _
  smul_mem' c _ ha a := Submodule.smul_mem _ c (ha a)

/-- **The Hochschild tower over a dg source.** -/
def tower : Tower k where
  E := M.Col
  deg := M.colDeg
  d := M.dv
  δ := M.δ
  d_sq s φ := by funext a; exact dIter_dIter (M.d a) (M.d_d a) s a (φ a)
  δ_sq := M.δ_δ
  d_δ := M.dv_δ
  d_deg s t φ hφ a := dIter_deg (M.d a) (M.d_deg a) s a t _ (hφ a)
  δ_deg s t φ hφ a := add_mem (fun a' p f hf => M.kos_deg hf s a' t _ (hφ a'))
    (M.Ds_deg a s a t _ (hφ a))

/-- `D ∘ D = 0` on the product totalization of the tower over a dg source. -/
theorem D_D (φ : M.tower.Tot) : M.tower.D (M.tower.D φ) = 0 := M.tower.D_D φ

end DGCoeff

/-! ### Comparison with the tower over a linear source -/

namespace DGLinCat

/-- The arrows are closed and concentrated in degree `0`: the situation of `Coeff`, where "the
arrows of `C` are treated as closed of degree zero". -/
structure Degree0 (C : DGLinCat k) : Prop where
  dH_eq : ∀ a b (f : C.Hom a b), C.dH a b f = 0
  odd_eq : ∀ a b (f : C.Hom a b), C.odd a b f = 0
  deg_zero : ∀ a b (f : C.Hom a b), f ∈ C.degH a b 0
  eq_zero : ∀ a b p (f : C.Hom a b), p ≠ 0 → f ∈ C.degH a b p → f = 0

variable {C : DGLinCat k} (h : C.Degree0) {W : Fam C.toLinCat}
include h

theorem Degree0.sgn_eq {a b : C.Obj} (f : C.Hom a b) : C.sgn a b f = f := by
  rw [sgn_apply, h.odd_eq, smul_zero, sub_zero]

theorem Degree0.even_eq {a b : C.Obj} (f : C.Hom a b) : C.even a b f = f := by
  rw [even_apply, h.odd_eq, sub_zero]

theorem Degree0.dIter_eq (d : Fam.Hom W W) : ∀ s, dIter d s = iterMap d s
  | 0 => rfl
  | s + 1 => by
    funext a; ext φ : 1; funext a'; ext f : 1
    rw [dIter_succ_apply, h.sgn_eq, h.dH_eq, map_zero, map_zero, add_zero, Degree0.dIter_eq d s]
    rfl

theorem Degree0.mem_iterSub {D : ∀ a, ℤ → Submodule k (W.X a)} :
    ∀ s a t, ∀ x ∈ iterDeg D s a t, x ∈ iterSub (fun b => D b t) s a
  | 0 => fun _ _ _ hx => hx
  | s + 1 => fun _ t _ hφ a' f => by
    have := hφ a' 0 f (h.deg_zero _ _ f)
    rw [zero_add] at this
    exact Degree0.mem_iterSub s a' t _ this

theorem Degree0.mem_iterDeg {D : ∀ a, ℤ → Submodule k (W.X a)} :
    ∀ s a t, ∀ x ∈ iterSub (fun b => D b t) s a, x ∈ iterDeg D s a t
  | 0 => fun _ _ _ hx => hx
  | s + 1 => fun _ t φ hφ a' p f hf => by
    by_cases hp : p = 0
    · subst hp
      rw [zero_add]
      exact Degree0.mem_iterDeg s a' t _ (hφ a' f)
    · rw [h.eq_zero _ _ p f hp hf, map_zero]
      exact zero_mem _

end DGLinCat

namespace DGCoeff

variable {C : DGLinCat k} (M : DGCoeff C) (h : C.Degree0)

/-- Over a source concentrated in degree `0` with zero differential, a `DGCoeff` is a `Coeff`. -/
def toCoeff : Coeff C.toLinCat where
  B := M.B
  l := M.l
  r := M.r
  d := M.d
  deg := M.deg
  l_l := M.l_l
  r_r := M.r_r
  l_r := M.l_r
  d_d := M.d_d
  d_l a _ _ g x := by rw [M.d_l, h.dH_eq, h.sgn_eq, map_zero, LinearMap.zero_apply, zero_add]
  d_r b f x := by rw [M.d_r, h.dH_eq, map_zero, LinearMap.zero_apply, add_zero]
  d_deg := M.d_deg
  l_deg a _ _ g t x hx := by
    have := M.l_deg a g 0 t (h.deg_zero _ _ g) x hx
    rwa [zero_add] at this
  r_deg b f t x hx := by
    have := M.r_deg b f 0 t (h.deg_zero _ _ f) x hx
    rwa [zero_add] at this

include h in
theorem kos_eq {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (b : C.Obj)
    (x : ((M.B a').iter s).X b) : M.kos f s b x = iterMap (M.rho f) s b x := by
  have h0 : M.rho (C.odd a a' f) = 0 := by
    funext b'; rw [h.odd_eq]; exact map_zero (M.r b')
  rw [kos_apply, h.even_eq, h0, iterMap_zero, Pi.zero_apply, LinearMap.zero_apply, add_zero]

theorem Ds_eq (a : C.Obj) : ∀ s, M.Ds a s = (M.toCoeff h).Ds a s
  | 0 => rfl
  | s + 1 => by
    change next (M.Ds a s) = next ((M.toCoeff h).Ds a s)
    rw [Ds_eq a s]
    rfl

theorem dv_eq (s : ℕ) (φ : M.Col s) : M.dv s φ = (M.toCoeff h).dv s φ := by
  funext a
  change dIter (M.d a) s a (φ a) = iterMap (M.d a) s a (φ a)
  rw [h.dIter_eq]

theorem δ_eq (s : ℕ) (φ : M.Col s) : M.δ s φ = (M.toCoeff h).δ s φ := by
  change M.δ0 s φ + M.δ1 s φ = (M.toCoeff h).δ0 s φ + (M.toCoeff h).δ1 s φ
  congr 1
  · funext a a'; ext f : 1
    exact M.kos_eq h f s a' (φ a')
  · funext a
    change M.Ds a s a (φ a) = (M.toCoeff h).Ds a s a (φ a)
    rw [M.Ds_eq h]
    rfl

/-- **Comparison**: over a source concentrated in degree `0` with zero differential, the
identity of columns is a map from the tower over a dg source to `Coeff.tower`. -/
def towerMap : Tower.Map M.tower (M.toCoeff h).tower where
  f _ := LinearMap.id
  f_d s φ := M.dv_eq h s φ
  f_δ s φ := M.δ_eq h s φ
  f_deg s t _ hφ a := h.mem_iterSub s a t _ (hφ a)

/-- The inverse comparison map. -/
def towerMapInv : Tower.Map (M.toCoeff h).tower M.tower where
  f _ := LinearMap.id
  f_d s φ := (M.dv_eq h s φ).symm
  f_δ s φ := (M.δ_eq h s φ).symm
  f_deg s t _ hφ a := h.mem_iterDeg s a t _ (hφ a)

/-- **Comparison on cohomology**: over a source concentrated in degree `0` with zero
differential, the tower over a dg source and `Coeff.tower` have the same cohomology in every
degree. -/
def cohomologyEquiv (n : ℤ) : M.tower.Cohomology n ≃ₗ[k] (M.toCoeff h).tower.Cohomology n where
  __ := (M.towerMap h).cohomology n
  invFun := (M.towerMapInv h).cohomology n
  left_inv c := by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rfl
  right_inv c := by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rfl

end DGCoeff

end ExoticS4.Strict
