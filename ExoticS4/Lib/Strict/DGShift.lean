/-
Shift invariance of generator reduction over a dg source (node K.3m.shift of `PLAN.md`, towards
node K.3m of `blueprint/blueprint-F.md`; paper F, l.1328-1340).
-/
module

public import ExoticS4.Lib.Strict.DGCone

/-!
# Shifts and generator reduction over a dg source

`Lib/Strict/DGGeneratorsMorita.lean` proves that restriction of `DGCoeff.tower` to split
generators is bijective on cohomology when the splitting arrows are closed, even and of
degree `0`. Here the splitting arrows may be odd and of nonzero degree, as for an object
`x ≅ g[1]`.

## Twisting by a shift

A `DGLinCat` has no shift functor. Instead, a shift `n : C.Obj → ℤ` of all objects is applied
to the whole source: `DGLinCat.regrade C n` has the same objects, arrows and composition, the
arrows `a → b` regraded by `n a - n b`, the parity flipped when `n a + n b` is odd and the
differential `(-1)^{n b} d`. A dg bimodule `M` over `C` gives `DGCoeff.regrade M n` over it (same
modules and actions, sign `(-1)^{n a + n b} ε` and differential `(-1)^{n b} d` on `B a b`).
This is the source with every object `a` replaced by `a[n a]`.

The twisted tower is isomorphic to the original one: `DGLinCat.twIter` multiplies a cochain
`φ(f₁, …, f_s)` by Koszul signs, `(Φ φ)(f) = Φ (ε^{n b + n b'} φ (ε^{n b} f))` for `f : b → b'`
and `Φ x = ε^{n b} x` on values in `B a b`. It is an involution commuting with the vertical
differential, the Koszul-signed zeroth coface and the other cofaces (`DGCoeff.regradeMap`,
`DGCoeff.regradeMapInv`), so it is bijective on cohomology in every degree, and it commutes with
restriction to the generators.

A splitting whose arrows `i_j : a → ι (g j)` are closed, of degree `n a - n (ι (g j))` and of the
parity of that degree, with `p_j` of the opposite degree (`DGLinCat.SplitShift`), is closed, even
and of degree `0` in the twisted source, so `DGCoeff.restrictMap_cohomology_bijective` applies
there and transports back.

## Main results

* `DGLinCat.regrade`, `DGCoeff.regrade`: the twisted source and bimodule.
* `DGCoeff.regradeMap`, `DGCoeff.regradeMap_cohomology_bijective`: the regrading isomorphism
  of towers.
* `DGCoeff.restrictMap_cohomology_bijective_regrade`: generator reduction for splittings that are
  closed, even and of degree `0` after twisting; `DGCoeff.restrictMap_cohomology_bijective_shift`
  for closed homogeneous splittings (`DGLinCat.SplitShift`).
* `DGCoeff.restrictMap_cohomology_bijective_oddRetract`: **the shift step**. If `x` is a retract
  of a generator `ι i₀` through closed odd arrows of degrees `d` and `-d` (`d` odd, e.g. a closed
  odd isomorphism `x ≅ ι i₀[±1]`), then adding `x` to the generators does not change the
  cohomology of the tower.
-/

@[expose] public section

namespace ExoticS4.Strict

open Finset Fam Morita

variable {k : Type} [CommRing k] {I : Type}

namespace DGLinCat

/-! ### Signs `(-1)^m` -/

/-- The sign `(-1)^m` in a ring. -/
def sgnZ (R : Type) [CommRing R] (m : ℤ) : R := if Even m then 1 else -1

theorem sgnZ_mul_self (m : ℤ) : sgnZ k m * sgnZ k m = 1 := by
  unfold sgnZ; split_ifs <;> simp

section Pow

variable {V V' : Type} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- The power `e^m` of a sign involution `e`: the identity for even `m`, `e` for odd `m`. -/
def sgnPow (m : ℤ) (e : V →ₗ[k] V) : V →ₗ[k] V := if Even m then LinearMap.id else e

theorem sgnPow_of_even {m : ℤ} (h : Even m) (e : V →ₗ[k] V) (x : V) : sgnPow m e x = x := by
  simp only [sgnPow, h, ↓reduceIte, LinearMap.id_apply]

theorem sgnPow_of_not_even {m : ℤ} (h : ¬Even m) (e : V →ₗ[k] V) (x : V) :
    sgnPow m e x = e x := by
  simp only [sgnPow, h, ↓reduceIte]

theorem sgnPow_comm {e : V →ₗ[k] V} {e' : V' →ₗ[k] V'} (F : V → V')
    (h : ∀ x, F (e x) = e' (F x)) (m : ℤ) (x : V) : F (sgnPow m e x) = sgnPow m e' (F x) := by
  by_cases hm : Even m
  · rw [sgnPow_of_even hm, sgnPow_of_even hm]
  · rw [sgnPow_of_not_even hm, sgnPow_of_not_even hm, h]

theorem sgnPow_self_comm (e : V →ₗ[k] V) (m : ℤ) (x : V) : sgnPow m e (e x) = e (sgnPow m e x) :=
  (sgnPow_comm e (fun _ => rfl) m x).symm

theorem sgnPow_anti {e : V →ₗ[k] V} {e' : V' →ₗ[k] V'} (F : V → V')
    (h : ∀ x, F (e x) = -e' (F x)) (m : ℤ) (x : V) :
    F (sgnPow m e x) = sgnZ k m • sgnPow m e' (F x) := by
  by_cases hm : Even m
  · rw [sgnPow_of_even hm, sgnPow_of_even hm]; simp only [sgnZ, hm, ↓reduceIte, one_smul]
  · rw [sgnPow_of_not_even hm, sgnPow_of_not_even hm, h]
    simp only [sgnZ, hm, ↓reduceIte, neg_one_smul]

theorem sgnPow_sgnPow {e : V →ₗ[k] V} (he : ∀ x, e (e x) = x) (m : ℤ) (x : V) :
    sgnPow m e (sgnPow m e x) = x := by
  by_cases hm : Even m
  · rw [sgnPow_of_even hm, sgnPow_of_even hm]
  · rw [sgnPow_of_not_even hm, sgnPow_of_not_even hm, he]

theorem sgnPow_mem {e : V →ₗ[k] V} {S : Submodule k V} (h : ∀ x ∈ S, e x ∈ S) (m : ℤ) {x : V}
    (hx : x ∈ S) : sgnPow m e x ∈ S := by
  by_cases hm : Even m
  · rwa [sgnPow_of_even hm]
  · rw [sgnPow_of_not_even hm]; exact h x hx

end Pow

/-! ### The twisted source -/

variable (C : DGLinCat k) (n : C.Obj → ℤ)

theorem even_even {a b : C.Obj} (f : C.Hom a b) : C.even a b (C.even a b f) = C.even a b f := by
  rw [even_apply (C.even a b f), odd_even, sub_zero]

/-- The twisted parity projection: `odd` if `n a + n b` is even, `even` otherwise. -/
def twOdd (a b : C.Obj) : C.Hom a b →ₗ[k] C.Hom a b :=
  if Even (n a + n b) then C.odd a b else C.even a b

variable {C n}

theorem twOdd_of_even {a b : C.Obj} (h : Even (n a + n b)) (f : C.Hom a b) :
    C.twOdd n a b f = C.odd a b f := by
  simp only [twOdd, h, ↓reduceIte]

theorem twOdd_of_not_even {a b : C.Obj} (h : ¬Even (n a + n b)) (f : C.Hom a b) :
    C.twOdd n a b f = C.even a b f := by
  simp only [twOdd, h, ↓reduceIte]

theorem twOdd_twOdd {a b : C.Obj} (f : C.Hom a b) :
    C.twOdd n a b (C.twOdd n a b f) = C.twOdd n a b f := by
  by_cases h : Even (n a + n b)
  · rw [twOdd_of_even h, twOdd_of_even h, C.odd_odd]
  · rw [twOdd_of_not_even h, twOdd_of_not_even h, even_even]

theorem twOdd_dH {a b : C.Obj} (f : C.Hom a b) :
    C.twOdd n a b ((sgnZ k (n b) • C.dH a b) f) =
      (sgnZ k (n b) • C.dH a b) (f - C.twOdd n a b f) := by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  by_cases h : Even (n a + n b)
  · rw [twOdd_of_even h, twOdd_of_even h, C.odd_dH]
  · rw [twOdd_of_not_even h, twOdd_of_not_even h, even_dH, even_apply f, sub_sub_cancel]

theorem twOdd_comp {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) :
    C.twOdd n a c (C.comp a b c g f) = C.comp a b c (C.twOdd n b c g) (f - C.twOdd n a b f) +
      C.comp a b c (g - C.twOdd n b c g) (C.twOdd n a b f) := by
  by_cases ha : Even (n a) <;> by_cases hb : Even (n b) <;> by_cases hc : Even (n c) <;>
    simp only [twOdd, Int.even_add, ha, hb, hc, iff_self, iff_true, iff_false,
      not_true_eq_false, ↓reduceIte, even_apply, C.odd_comp, map_sub, LinearMap.sub_apply] <;>
    abel

theorem twOdd_sgn {a b : C.Obj} (f : C.Hom a b) :
    f - (2 : k) • C.twOdd n a b f = (sgnZ k (n a) * sgnZ k (n b)) • C.sgn a b f := by
  by_cases ha : Even (n a) <;> by_cases hb : Even (n b) <;>
    simp only [twOdd, sgnZ, Int.even_add, ha, hb, iff_self, iff_true, iff_false,
      not_true_eq_false, ↓reduceIte, even_apply, sgn_apply] <;>
    module

theorem regrade_dH_comp {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) :
    (sgnZ k (n c) • C.dH a c) (C.comp a b c g f) =
      C.comp a b c ((sgnZ k (n c) • C.dH b c) g) f +
        C.comp a b c (g - (2 : k) • C.twOdd n b c g) ((sgnZ k (n b) • C.dH a b) f) := by
  rw [twOdd_sgn]
  simp only [LinearMap.smul_apply, map_smul, C.dH_comp', smul_add, smul_smul]
  by_cases hb : Even (n b) <;> by_cases hc : Even (n c) <;> simp [sgnZ, hb, hc]

variable (C n)

/-- **The regrade of a dg source along a shift `n` of its objects**: the source with every
object `a` replaced by `a[n a]`. Same arrows and composition; the arrows `a → b` of degree `p`
are those of degree `p + n a - n b` of `C`, their parity is flipped when `n a + n b` is odd,
and the differential is `(-1)^{n b} d`. -/
abbrev regrade : DGLinCat k where
  toLinCat := C.toLinCat
  dH a b := sgnZ k (n b) • C.dH a b
  odd := C.twOdd n
  degH a b p := C.degH a b (p + n a - n b)
  dH_dH a b f := by
    simp only [LinearMap.smul_apply, map_smul, C.dH_dH, smul_zero]
  odd_odd _ _ f := twOdd_twOdd f
  odd_dH _ _ f := twOdd_dH f
  odd_comp _ _ _ g f := twOdd_comp g f
  dH_comp _ _ _ g f := regrade_dH_comp g f
  dH_deg a b p f hf := by
    have := C.dH_deg a b _ f hf
    rw [show p + n a - n b + 1 = p + 1 + n a - n b by ring] at this
    exact Submodule.smul_mem _ _ this
  odd_deg a b p f hf := by
    by_cases h : Even (n a + n b)
    · rw [twOdd_of_even h]; exact C.odd_deg _ _ _ f hf
    · rw [twOdd_of_not_even h]; exact even_deg hf
  comp_deg a b c p q g hg f hf := by
    have := C.comp_deg a b c _ _ g hg f hf
    rwa [show q + n b - n c + (p + n a - n b) = q + p + n a - n c by ring] at this

variable {C n}

theorem regrade_sgn_apply {a b : C.Obj} (f : C.Hom a b) :
    (C.regrade n).sgn a b f = (sgnZ k (n a) * sgnZ k (n b)) • C.sgn a b f :=
  twOdd_sgn f

theorem regrade_dH_apply {a b : C.Obj} (f : C.Hom a b) :
    (C.regrade n).dH a b f = sgnZ k (n b) • C.dH a b f := rfl

theorem regrade_odd_of_even {a b : C.Obj} (h : Even (n a + n b)) (f : C.Hom a b) :
    (C.regrade n).odd a b f = C.odd a b f := twOdd_of_even h f

theorem regrade_odd_of_not_even {a b : C.Obj} (h : ¬Even (n a + n b)) (f : C.Hom a b) :
    (C.regrade n).odd a b f = C.even a b f := twOdd_of_not_even h f

theorem regrade_even_of_even {a b : C.Obj} (h : Even (n a + n b)) (f : C.Hom a b) :
    (C.regrade n).even a b f = C.even a b f := by
  rw [even_apply, regrade_odd_of_even h, even_apply]

theorem regrade_even_of_not_even {a b : C.Obj} (h : ¬Even (n a + n b)) (f : C.Hom a b) :
    (C.regrade n).even a b f = C.odd a b f := by
  rw [even_apply, regrade_odd_of_not_even h, even_apply, sub_sub_cancel]

/-! ### The regrade isomorphism on cochains -/

variable {W : Fam C.toLinCat}

theorem sgnPow_cofreeSgn_apply (e : Fam.Hom W W) (m : ℤ) {b b' : C.Obj} (χ : W.cofree.X b)
    (h : C.Hom b b') :
    sgnPow m (cofreeSgn e b) χ b' h = sgnPow m (e b') (χ b' (sgnPow m (C.sgn b b') h)) := by
  by_cases hm : Even m
  · rw [sgnPow_of_even hm, sgnPow_of_even hm, sgnPow_of_even hm]
  · rw [sgnPow_of_not_even hm, sgnPow_of_not_even hm, sgnPow_of_not_even hm, cofreeSgn_apply]

variable (n)

/-- One step of the regrade isomorphism: `(Φ φ)(f) = T (e^{n b + n b'} (φ (ε^{n b} f)))` for
`f : b → b'`. -/
def cofreeTw (T e : Fam.Hom W W) : Fam.Hom W.cofree W.cofree := fun b =>
  { toFun := fun φ b' => T b' ∘ₗ sgnPow (n b + n b') (e b') ∘ₗ φ b' ∘ₗ sgnPow (n b) (C.sgn b b')
    map_add' := fun φ ψ => by
      funext b'; ext f; exact map_add (T b' ∘ₗ sgnPow (n b + n b') (e b')) _ _
    map_smul' := fun c φ => by
      funext b'; ext f; exact map_smul (T b' ∘ₗ sgnPow (n b + n b') (e b')) c _ }

theorem cofreeTw_apply (T e : Fam.Hom W W) {b b' : C.Obj} (φ : W.cofree.X b) (f : C.Hom b b') :
    cofreeTw n T e b φ b' f =
      T b' (sgnPow (n b + n b') (e b') (φ b' (sgnPow (n b) (C.sgn b b') f))) := rfl

/-- **The regrade isomorphism** on `s`-step cochains: `ε^{n b}` on values in `W b`, and
`(Φ φ)(f) = Φ (ε^{n b + n b'} (φ (ε^{n b} f)))` for `f : b → b'`. -/
def twIter (e : Fam.Hom W W) : ∀ s, Fam.Hom (W.iter s) (W.iter s)
  | 0 => fun b => sgnPow (n b) (e b)
  | s + 1 => cofreeTw n (twIter e s) (sgnIter e s)

theorem twIter_succ_apply (e : Fam.Hom W W) (s : ℕ) {b b' : C.Obj} (φ : (W.iter (s + 1)).X b)
    (f : C.Hom b b') :
    twIter n e (s + 1) b φ b' f = twIter n e s b'
      (sgnPow (n b + n b') (sgnIter e s b') (φ b' (sgnPow (n b) (C.sgn b b') f))) := rfl

theorem twIter_sgnIter (e : Fam.Hom W W) :
    ∀ s b x, twIter n e s b (sgnIter e s b x) = sgnIter e s b (twIter n e s b x)
  | 0 => fun b x => sgnPow_self_comm (e b) (n b) x
  | s + 1 => fun b x => by
    funext b'; ext f : 1
    change twIter n e s b' (sgnPow (n b + n b') (sgnIter e s b')
        (sgnIter e s b' (x b' (C.sgn b b' (sgnPow (n b) (C.sgn b b') f))))) =
      sgnIter e s b' (twIter n e s b' (sgnPow (n b + n b') (sgnIter e s b')
        (x b' (sgnPow (n b) (C.sgn b b') (C.sgn b b' f)))))
    rw [sgnPow_self_comm (C.sgn b b'), sgnPow_self_comm (sgnIter e s b'), twIter_sgnIter e s]

theorem twIter_sgnPow (e : Fam.Hom W W) (s : ℕ) (m : ℤ) (b : C.Obj) (x : (W.iter s).X b) :
    twIter n e s b (sgnPow m (sgnIter e s b) x) = sgnPow m (sgnIter e s b) (twIter n e s b x) :=
  sgnPow_comm (twIter n e s b) (twIter_sgnIter n e s b) m x

theorem twIter_twIter (e : Fam.Hom W W) (he : ∀ b x, e b (e b x) = x) :
    ∀ s b x, twIter n e s b (twIter n e s b x) = x
  | 0 => fun b x => sgnPow_sgnPow (he b) (n b) x
  | s + 1 => fun b x => by
    funext b'; ext f : 1
    change twIter n e s b' (sgnPow (n b + n b') (sgnIter e s b')
        (twIter n e s b' (sgnPow (n b + n b') (sgnIter e s b')
          (x b' (sgnPow (n b) (C.sgn b b') (sgnPow (n b) (C.sgn b b') f)))))) = x b' f
    rw [sgnPow_sgnPow sgn_sgn, ← twIter_sgnPow, twIter_twIter e he s,
      sgnPow_sgnPow (sgnIter_sgnIter e he s b')]

theorem twIter_dIter (d e : Fam.Hom W W) (hde : ∀ b x, d b (e b x) = -e b (d b x)) :
    ∀ s b x, dIter (C := C.regrade n) (fun b => sgnZ k (n b) • d b) s b (twIter n e s b x) =
      twIter n e s b (dIter d s b x)
  | 0 => fun b (x : W.X b) => by
    change sgnZ k (n b) • d b (sgnPow (n b) (e b) x) = sgnPow (n b) (e b) (d b x)
    rw [sgnPow_anti (d b) (hde b), smul_smul, sgnZ_mul_self, one_smul]
  | s + 1 => fun b x => by
    funext b'; ext f : 1
    have ih := twIter_dIter d e hde s
    rw [dIter_succ_apply (C := C.regrade n), regrade_sgn_apply, regrade_sgn_apply, regrade_dH_apply]
    simp only [twIter_succ_apply, dIter_succ_apply, map_smul, map_add, ih]
    rw [← map_smul, ← map_smul, ← map_add, ← map_add]
    have hd := dIter_sgnIter d e hde s b'
    by_cases hb : Even (n b) <;> by_cases hb' : Even (n b') <;>
      simp [sgnPow, sgnZ, Int.even_add, hb, hb', hd, sgn_sgn, dH_sgn]

theorem twIter_deg {D : ∀ b, ℤ → Submodule k (W.X b)} (e : Fam.Hom W W)
    (he : ∀ b t, ∀ x ∈ D b t, e b x ∈ D b t) :
    ∀ s b t, ∀ x ∈ iterDeg D s b t, twIter n e s b x ∈ iterDeg D s b t
  | 0 => fun b t _ hx => sgnPow_mem (he b t) (n b) hx
  | s + 1 => fun _ _ _ hφ b' p _ hf =>
    twIter_deg e he s b' _ _ (sgnPow_mem (sgnIter_deg e he s b' _) _
      (hφ b' p _ (sgnPow_mem (fun _ hg => sgn_deg hg) _ hf)))

theorem mem_iterDeg_regrade (D : ∀ b, ℤ → Submodule k (W.X b)) (m : ℤ) :
    ∀ s b t (x : (W.iter s).X b),
      x ∈ iterDeg (C := C.regrade n) (fun b t => D b (t + m - n b)) s b t ↔
        x ∈ iterDeg D s b (t + m - n b)
  | 0 => fun _ _ _ => Iff.rfl
  | s + 1 => fun b t φ => by
    constructor
    · intro hφ b' q f hf
      have h1 := hφ b' (q - n b + n b') f
        (show f ∈ C.degH b b' (q - n b + n b' + n b - n b') by
          rwa [show q - n b + n b' + n b - n b' = q by ring])
      rw [mem_iterDeg_regrade D m s] at h1
      rwa [show q - n b + n b' + t + m - n b' = q + (t + m - n b) by ring] at h1
    · intro hφ b' p f hf
      rw [mem_iterDeg_regrade D m s]
      have h1 := hφ b' (p + n b - n b') f hf
      rwa [show p + n b - n b' + (t + m - n b) = p + t + m - n b' by ring] at h1

theorem sgnIter_regrade (e : Fam.Hom W W) (m : ℤ) :
    ∀ s b x, sgnIter (C := C.regrade n) (fun b => (sgnZ k m * sgnZ k (n b)) • e b) s b x =
      (sgnZ k m * sgnZ k (n b)) • sgnIter e s b x
  | 0 => fun _ _ => rfl
  | s + 1 => fun b x => by
    funext b'; ext f : 1
    change sgnIter (C := C.regrade n) (fun b => (sgnZ k m * sgnZ k (n b)) • e b) s b'
        (x b' ((C.regrade n).sgn b b' f)) =
      (sgnZ k m * sgnZ k (n b)) • sgnIter e s b' (x b' (C.sgn b b' f))
    rw [regrade_sgn_apply, map_smul, sgnIter_regrade e m s, map_smul, smul_smul]
    congr 1
    by_cases hm : Even m <;> by_cases hb : Even (n b) <;> by_cases hb' : Even (n b') <;>
      simp [sgnZ, hm, hb, hb']

/-! ### Precomposition and the Hochschild cofaces -/

theorem cofreeTw_pre (T e : Fam.Hom W W) (he : ∀ b x, e b (e b x) = x) {b b' : C.Obj}
    (f : C.Hom b b') (φ : W.cofree.X b) :
    cofreeTw n T e b'
        (sgnPow (n b + n b') (cofreeSgn e b') (W.pre (sgnPow (n b) (C.sgn b b') f) φ)) =
      W.pre f (cofreeTw n T e b φ) := by
  funext b''; ext g : 1
  rw [cofreeTw_apply, pre_apply, cofreeTw_apply, sgnPow_cofreeSgn_apply, pre_apply]
  congr 1
  by_cases hb : Even (n b) <;> by_cases hb' : Even (n b') <;> by_cases hb'' : Even (n b'') <;>
    simp [sgnPow, Int.even_add, hb, hb', hb'', he, sgn_sgn, C.sgn_comp, comp₂]

theorem cofreeTw_next (T e : Fam.Hom W W) (he : ∀ b x, e b (e b x) = x)
    (D : Fam.Hom W W.cofree) (hT : ∀ b x, D b (T b x) = cofreeTw n T e b (D b x))
    (hD : ∀ b x, D b (e b x) = cofreeSgn e b (D b x)) (b : C.Obj) (φ : W.cofree.X b) :
    next D b (cofreeTw n T e b φ) =
      cofreeTw n (cofreeTw n T e) (cofreeSgn e) b (next D b φ) := by
  funext b'; ext f : 1
  change -(W.pre f (cofreeTw n T e b φ) +
      D b' (T b' (sgnPow (n b + n b') (e b') (φ b' (sgnPow (n b) (C.sgn b b') f))))) =
    cofreeTw n T e b' (sgnPow (n b + n b') (cofreeSgn e b')
      (-(W.pre (sgnPow (n b) (C.sgn b b') f) φ + D b' (φ b' (sgnPow (n b) (C.sgn b b') f)))))
  rw [hT, sgnPow_comm (D b') (hD b'), map_neg, map_neg, map_add, map_add, cofreeTw_pre n T e he]

theorem resIter_twIter {ι : I → C.Obj} (W : Fam C.toLinCat) (e : Fam.Hom W W) :
    ∀ s (i : I) x, resIter W ι s i (twIter n e s (ι i) x) =
      twIter (C := C.full ι) (n ∘ ι) (resHom e) s i (resIter W ι s i x)
  | 0 => fun _ _ => rfl
  | s + 1 => fun i x => by
    funext i'; ext f : 1
    change resIter W ι s i' (twIter n e s (ι i') (sgnPow (n (ι i) + n (ι i'))
        (sgnIter e s (ι i')) (x (ι i') (sgnPow (n (ι i)) (C.sgn _ _) f)))) =
      twIter (C := C.full ι) (n ∘ ι) (resHom e) s i' (sgnPow (n (ι i) + n (ι i'))
        (sgnIter (C := C.full ι) (resHom e) s i')
          (resIter W ι s i' (x (ι i') (sgnPow (n (ι i)) (C.sgn _ _) f))))
    rw [resIter_twIter W e s, sgnPow_comm (resIter W ι s i') (resIter_sgnIter W e s i')]

/-! ### Identities -/

theorem dH_unit_one (u : C.toLinCat.Units) (a : C.Obj) : C.dH a a (u.one a) = 0 := by
  have h := C.dH_comp' (u.one a) (u.one a)
  simp only [u.one_comp, u.comp_one, sgn_of_odd_eq (odd_one u a)] at h
  exact left_eq_add.mp h

/-! ### Homogeneous splittings -/

variable {u : C.toLinCat.Units} {ι : I → C.Obj}

/-- **Closed homogeneous splittings for a shift `n`**: the splitting arrows are closed,
`i_j : a → ι (g j)` has degree `n a - n (ι (g j))` and `p_j` the opposite degree, and both have
the parity of `n a + n (ι (g j))`. -/
structure SplitShift (S : ∀ a, Split u ι a) : Prop where
  i_dH : ∀ a j, C.dH _ _ ((S a).i j) = 0
  p_dH : ∀ a j, C.dH _ _ ((S a).p j) = 0
  i_odd : ∀ a j, C.odd _ _ ((S a).i j) =
    if Even (n a + n (ι ((S a).g j))) then 0 else (S a).i j
  p_odd : ∀ a j, C.odd _ _ ((S a).p j) =
    if Even (n (ι ((S a).g j)) + n a) then 0 else (S a).p j
  i_deg : ∀ a j, (S a).i j ∈ C.degH _ _ (n a - n (ι ((S a).g j)))
  p_deg : ∀ a j, (S a).p j ∈ C.degH _ _ (n (ι ((S a).g j)) - n a)

variable {n} in
/-- Closed homogeneous splittings are closed, even and of degree `0` in the twisted source. -/
theorem SplitShift.regrade {S : ∀ a, Split u ι a} (hS : SplitShift n S) :
    SplitClosed (C := C.regrade n) S where
  i_dH a j := by rw [regrade_dH_apply, hS.i_dH, smul_zero]
  i_odd a j := by
    have h := hS.i_odd a j
    by_cases hy : Even (n a + n (ι ((S a).g j)))
    · simp only [hy, ↓reduceIte] at h
      rw [regrade_odd_of_even (C := C) hy, h]
    · simp only [hy, ↓reduceIte] at h
      rw [regrade_odd_of_not_even (C := C) hy, even_apply, h, sub_self]
  i_deg a j := by
    change _ ∈ C.degH _ _ (0 + n a - n (ι ((S a).g j)))
    rw [zero_add]; exact hS.i_deg a j
  p_dH a j := by rw [regrade_dH_apply, hS.p_dH, smul_zero]
  p_odd a j := by
    have h := hS.p_odd a j
    by_cases hy : Even (n (ι ((S a).g j)) + n a)
    · simp only [hy, ↓reduceIte] at h
      rw [regrade_odd_of_even (C := C) hy, h]
    · simp only [hy, ↓reduceIte] at h
      rw [regrade_odd_of_not_even (C := C) hy, even_apply, h, sub_self]
  p_deg a j := by
    change _ ∈ C.degH _ _ (0 + n (ι ((S a).g j)) - n a)
    rw [zero_add]; exact hS.p_deg a j

/-! ### An object retracted on a generator through odd arrows -/

/-- The splittings of the full subcategory on the generators `ι` and one more object `x` that is
a retract of the generator `ι i₀` through `α : x → ι i₀` and `β : ι i₀ → x` (`none` is `x`);
the generators split trivially. -/
def oddRetractSplit {x : C.Obj} {i0 : I} (α : C.Hom x (ι i0)) (β : C.Hom (ι i0) x)
    (hβα : C.comp _ _ _ β α = u.one x) : ∀ o, Split (u.full (Cone.obj x ι)) some o
  | none =>
    { J := Unit
      g := fun _ => i0
      i := fun _ => α
      p := fun _ => β
      sum := by rw [Fintype.sum_unique]; exact hβα }
  | some i => Split.refl (u.full (Cone.obj x ι)) some i

/-- The shift putting `x` in degree `d` and the generators in degree `0`. -/
abbrev oddRetractShift (d : ℤ) : Option I → ℤ := fun o => o.elim d fun _ => 0

theorem oddRetractSplit_shift {x : C.Obj} {i0 : I} {d : ℤ} (hd : Odd d) (α : C.Hom x (ι i0))
    (β : C.Hom (ι i0) x) (hβα : C.comp _ _ _ β α = u.one x) (hα : C.dH _ _ α = 0)
    (hβ : C.dH _ _ β = 0) (hαo : C.odd _ _ α = α) (hβo : C.odd _ _ β = β)
    (hαd : α ∈ C.degH _ _ d) (hβd : β ∈ C.degH _ _ (-d))
    (hone : ∀ i, u.one (ι i) ∈ C.degH _ _ 0) :
    SplitShift (C := C.full (Cone.obj x ι)) (oddRetractShift d) (oddRetractSplit α β hβα) where
  i_dH o j := by
    cases o with
    | none => exact hα
    | some i => exact dH_unit_one u (ι i)
  p_dH o j := by
    cases o with
    | none => exact hβ
    | some i => exact dH_unit_one u (ι i)
  i_odd o j := by
    have hd' : ¬Even d := Int.not_even_iff_odd.mpr hd
    cases o with
    | none =>
      change C.odd _ _ α = if Even (d + 0) then 0 else α
      simp only [add_zero, hd', ↓reduceIte]; exact hαo
    | some i =>
      change C.odd _ _ (u.one (ι i)) = if Even ((0 : ℤ) + 0) then 0 else u.one (ι i)
      simp only [add_zero, Even.zero, ↓reduceIte]; exact odd_one u (ι i)
  p_odd o j := by
    have hd' : ¬Even d := Int.not_even_iff_odd.mpr hd
    cases o with
    | none =>
      change C.odd _ _ β = if Even (0 + d) then 0 else β
      simp only [zero_add, hd', ↓reduceIte]; exact hβo
    | some i =>
      change C.odd _ _ (u.one (ι i)) = if Even ((0 : ℤ) + 0) then 0 else u.one (ι i)
      simp only [add_zero, Even.zero, ↓reduceIte]; exact odd_one u (ι i)
  i_deg o j := by
    cases o with
    | none => change α ∈ C.degH _ _ (d - 0); rw [sub_zero]; exact hαd
    | some i => change u.one (ι i) ∈ C.degH _ _ (0 - 0); rw [sub_zero]; exact hone i
  p_deg o j := by
    cases o with
    | none => change β ∈ C.degH _ _ (0 - d); rw [zero_sub]; exact hβd
    | some i => change u.one (ι i) ∈ C.degH _ _ (0 - 0); rw [sub_zero]; exact hone i

end DGLinCat

/-! ### Maps of towers with an inverse -/

namespace Tower

variable {T T' : Tower k}

theorem Map.cohomology_eq (F G : Map T T') (h : ∀ s x, F.f s x = G.f s x) (n : ℤ) :
    F.cohomology n = G.cohomology n := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change T'.classOf (F.cyclesMap n φ) = T'.classOf (G.cyclesMap n φ)
  congr 1
  exact Subtype.ext (funext fun s => h s (φ.val s))

theorem Map.cohomology_leftInverse (F : Map T T') (G : Map T' T)
    (h : ∀ s x, G.f s (F.f s x) = x) (n : ℤ) :
    Function.LeftInverse (G.cohomology n) (F.cohomology n) := by
  intro c
  have e := Map.cohomology_eq (G.comp F) (Map.id T) h n
  rw [Map.cohomology_comp, Map.cohomology_id] at e
  exact LinearMap.congr_fun e c

end Tower

/-! ### The twisted bimodule -/

namespace DGCoeff

open DGLinCat

variable {C : DGLinCat k} (M : DGCoeff C) (n : C.Obj → ℤ)

theorem regrade_d_d (a b : C.Obj) (x : (M.B a).X b) :
    (sgnZ k (n b) • M.d a b) ((sgnZ k (n b) • M.d a b) x) = 0 := by
  simp only [LinearMap.smul_apply, map_smul, M.d_d, smul_zero]

theorem regrade_sgn_sgn (a b : C.Obj) (x : (M.B a).X b) :
    ((sgnZ k (n a) * sgnZ k (n b)) • M.sgn a b)
      (((sgnZ k (n a) * sgnZ k (n b)) • M.sgn a b) x) = x := by
  simp only [LinearMap.smul_apply, map_smul, M.sgn_sgn, smul_smul]
  rw [mul_mul_mul_comm, sgnZ_mul_self, sgnZ_mul_self, one_mul, one_smul]

theorem regrade_d_sgn (a b : C.Obj) (x : (M.B a).X b) :
    (sgnZ k (n b) • M.d a b) (((sgnZ k (n a) * sgnZ k (n b)) • M.sgn a b) x) =
      -((sgnZ k (n a) * sgnZ k (n b)) • M.sgn a b) ((sgnZ k (n b) • M.d a b) x) := by
  simp only [LinearMap.smul_apply, map_smul, M.d_sgn, smul_neg, smul_smul, mul_comm]

theorem regrade_sgn_l (a : C.Obj) {b b' : C.Obj} (g : C.Hom b b') (x : (M.B a).X b) :
    ((sgnZ k (n a) * sgnZ k (n b')) • M.sgn a b') (M.l a g x) =
      M.l a ((C.regrade n).sgn b b' g) (((sgnZ k (n a) * sgnZ k (n b)) • M.sgn a b) x) := by
  rw [regrade_sgn_apply]
  simp only [LinearMap.smul_apply, map_smul, M.sgn_l, smul_smul]
  congr 1
  by_cases ha : Even (n a) <;> by_cases hb : Even (n b) <;> by_cases hb' : Even (n b') <;>
    simp [sgnZ, ha, hb, hb']

theorem regrade_sgn_r {a a' : C.Obj} (b : C.Obj) (f : C.Hom a a') (x : (M.B a').X b) :
    ((sgnZ k (n a) * sgnZ k (n b)) • M.sgn a b) (M.r b f x) =
      M.r b ((C.regrade n).sgn a a' f) (((sgnZ k (n a') * sgnZ k (n b)) • M.sgn a' b) x) := by
  rw [regrade_sgn_apply]
  simp only [LinearMap.smul_apply, map_smul, M.sgn_r, smul_smul]
  congr 1
  by_cases ha : Even (n a) <;> by_cases ha' : Even (n a') <;> by_cases hb : Even (n b) <;>
    simp [sgnZ, ha, ha', hb]

theorem regrade_d_l (a : C.Obj) {b b' : C.Obj} (g : C.Hom b b') (x : (M.B a).X b) :
    (sgnZ k (n b') • M.d a b') (M.l a g x) =
      M.l a ((C.regrade n).dH b b' g) x +
        M.l a ((C.regrade n).sgn b b' g) ((sgnZ k (n b) • M.d a b) x) := by
  rw [regrade_sgn_apply, regrade_dH_apply]
  simp only [LinearMap.smul_apply, map_smul, M.d_l, smul_add, smul_smul]
  by_cases hb : Even (n b) <;> by_cases hb' : Even (n b') <;> simp [sgnZ, hb, hb']

theorem regrade_d_r {a a' : C.Obj} (b : C.Obj) (f : C.Hom a a') (x : (M.B a').X b) :
    (sgnZ k (n b) • M.d a b) (M.r b f x) = M.r b f ((sgnZ k (n b) • M.d a' b) x) +
      M.r b ((C.regrade n).dH a a' f) (((sgnZ k (n a') * sgnZ k (n b)) • M.sgn a' b) x) := by
  rw [regrade_dH_apply]
  simp only [LinearMap.smul_apply, map_smul, M.d_r, smul_add, smul_smul]
  by_cases ha' : Even (n a') <;> by_cases hb : Even (n b) <;> simp [sgnZ, ha', hb]

/-- **The regrade of a dg bimodule along a shift `n`** of the objects of its source: the same
modules and actions over `C.regrade n`, with differential `(-1)^{n b} d` and sign
`(-1)^{n a + n b} ε` on `B a b`, and degrees shifted by `n a - n b`. -/
abbrev regrade : DGCoeff (C.regrade n) where
  B := M.B
  l := M.l
  r := M.r
  d a b := sgnZ k (n b) • M.d a b
  sgn a b := (sgnZ k (n a) * sgnZ k (n b)) • M.sgn a b
  deg a b t := M.deg a b (t + n a - n b)
  l_l := M.l_l
  r_r := M.r_r
  l_r := M.l_r
  d_d := M.regrade_d_d n
  sgn_sgn := M.regrade_sgn_sgn n
  d_sgn := M.regrade_d_sgn n
  sgn_l a _ _ g x := M.regrade_sgn_l n a g x
  sgn_r b f x := M.regrade_sgn_r n b f x
  d_l a _ _ g x := M.regrade_d_l n a g x
  d_r b f x := M.regrade_d_r n b f x
  d_deg a b t x hx := by
    have := M.d_deg a b _ x hx
    rw [show t + n a - n b + 1 = t + 1 + n a - n b by ring] at this
    exact Submodule.smul_mem _ _ this
  sgn_deg a b t x hx := Submodule.smul_mem _ _ (M.sgn_deg a b _ x hx)
  l_deg a _ _ g p t hg x hx := by
    have := M.l_deg a g _ _ hg x hx
    convert this using 2; ring
  r_deg b f p t hf x hx := by
    have := M.r_deg b f _ _ hf x hx
    convert this using 2; ring

variable {M} in
theorem Unital.regrade {u : C.toLinCat.Units} (hu : M.Unital u) : (M.regrade n).Unital u :=
  ⟨hu.l_one, hu.r_one⟩

theorem regrade_rho {a a' : C.Obj} (h : C.Hom a a') : (M.regrade n).rho h = M.rho h := rfl

theorem Ds_regrade (a : C.Obj) : ∀ s, (M.regrade n).Ds a s = M.Ds a s
  | 0 => rfl
  | s + 1 => by
    change next ((M.regrade n).Ds a s) = next (M.Ds a s)
    rw [Ds_regrade a s]

/-! ### The regrade isomorphism and the cofaces -/

theorem sgnPow_sgnIter_rho {a a' : C.Obj} (h : C.Hom a a') (m : ℤ) (s : ℕ) (b : C.Obj)
    (z : ((M.B a').iter s).X b) :
    sgnPow m (sgnIter (M.sgn a) s b) (iterMap (M.rho h) s b z) =
      iterMap (M.rho (sgnPow m (C.sgn a a') h)) s b (sgnPow m (sgnIter (M.sgn a') s b) z) := by
  by_cases hm : Even m
  · simp only [sgnPow_of_even hm]
  · simp only [sgnPow_of_not_even hm, M.sgnIter_rho]

theorem twIter_rho {a a' : C.Obj} : ∀ s (h : C.Hom a a') b (x : ((M.B a').iter s).X b),
    twIter n (M.sgn a) s b (iterMap (M.rho h) s b x) =
      iterMap (M.rho (sgnPow (n b) (C.sgn a a') h)) s b (twIter n (M.sgn a') s b x)
  | 0 => fun h b (x : (M.B a').X b) => by
    change sgnPow (n b) (M.sgn a b) (M.r b h x) =
      M.r b (sgnPow (n b) (C.sgn a a') h) (sgnPow (n b) (M.sgn a' b) x)
    by_cases hb : Even (n b)
    · simp only [sgnPow_of_even hb]
    · simp only [sgnPow_of_not_even hb, M.sgn_r]
  | s + 1 => fun h b x => by
    funext b'; ext f : 1
    change twIter n (M.sgn a) s b' (sgnPow (n b + n b') (sgnIter (M.sgn a) s b')
        (iterMap (M.rho h) s b' (x b' (sgnPow (n b) (C.sgn b b') f)))) =
      iterMap (M.rho (sgnPow (n b) (C.sgn a a') h)) s b' (twIter n (M.sgn a') s b'
        (sgnPow (n b + n b') (sgnIter (M.sgn a') s b') (x b' (sgnPow (n b) (C.sgn b b') f))))
    rw [sgnPow_sgnIter_rho, twIter_rho s]
    have e : sgnPow (n b') (C.sgn a a') (sgnPow (n b + n b') (C.sgn a a') h) =
        sgnPow (n b) (C.sgn a a') h := by
      by_cases hb : Even (n b) <;> by_cases hb' : Even (n b') <;>
        simp [sgnPow, Int.even_add, hb, hb', DGLinCat.sgn_sgn]
    rw [e]

theorem twIter_Ds (a : C.Obj) : ∀ s b (x : ((M.B a).iter s).X b),
    twIter n (M.sgn a) (s + 1) b (M.Ds a s b x) = M.Ds a s b (twIter n (M.sgn a) s b x)
  | 0 => fun b (x : (M.B a).X b) => by
    funext b'; ext g : 1
    change sgnPow (n b') (M.sgn a b') (sgnPow (n b + n b') (M.sgn a b')
        (-M.l a (sgnPow (n b) (C.sgn b b') g) x)) = -M.l a g (sgnPow (n b) (M.sgn a b) x)
    by_cases hb : Even (n b) <;> by_cases hb' : Even (n b') <;>
      simp [sgnPow, Int.even_add, hb, hb', M.sgn_l, DGLinCat.sgn_sgn, M.sgn_sgn]
  | s + 1 => fun b x =>
    (cofreeTw_next n (twIter n (M.sgn a) s) (sgnIter (M.sgn a) s)
      (sgnIter_sgnIter _ (M.sgn_sgn a) s) (M.Ds a s) (fun b x => (twIter_Ds a s b x).symm)
      (M.Ds_sgnIter a s) b x).symm

theorem twIter_kos {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (x : ((M.B a').iter s).X a') :
    twIter n (M.sgn a) s a' (sgnPow (n a + n a') (sgnIter (M.sgn a) s a')
        (M.kos (sgnPow (n a) (C.sgn a a') f) s a' x)) =
      (M.regrade n).kos (C := C.regrade n) f s a' (twIter n (M.sgn a') s a' x) := by
  have hS := sgnIter_regrade n (M.sgn a') (n a') s a' (twIter n (M.sgn a') s a' x)
  rw [sgnZ_mul_self, one_smul] at hS
  rw [kos_apply (M := M.regrade n), hS, regrade_rho, regrade_rho, kos_apply, map_add, map_add,
    sgnPow_sgnIter_rho, sgnPow_sgnIter_rho, M.twIter_rho, M.twIter_rho, twIter_sgnPow,
    twIter_sgnPow, twIter_sgnIter]
  have hss := sgnIter_sgnIter _ (M.sgn_sgn a') s a'
  by_cases ha : Even (n a) <;> by_cases ha' : Even (n a')
  · have hy : Even (n a + n a') := by simp [Int.even_add, ha, ha']
    rw [regrade_even_of_even hy, regrade_odd_of_even hy]
    simp [sgnPow, ha, ha', hy]
  · have hy : ¬Even (n a + n a') := by simp [Int.even_add, ha, ha']
    rw [regrade_even_of_not_even hy, regrade_odd_of_not_even hy]
    simp [sgnPow, ha, ha', hy, hss, DGLinCat.sgn_sgn, add_comm]
  · have hy : ¬Even (n a + n a') := by simp [Int.even_add, ha, ha']
    rw [regrade_even_of_not_even hy, regrade_odd_of_not_even hy]
    simp [sgnPow, ha, ha', hy, hss, even_sgn, odd_sgn, sgn_even, sgn_odd, add_comm]
  · have hy : Even (n a + n a') := by simp [Int.even_add, ha, ha']
    rw [regrade_even_of_even hy, regrade_odd_of_even hy]
    simp [sgnPow, ha, ha', hy, even_sgn, odd_sgn, sgn_even, sgn_odd]

/-! ### The regrade isomorphism of towers -/

/-- **The regrade isomorphism** from the tower of `M` to the tower of its regrade. -/
def regradeMap : Tower.Map M.tower (M.regrade n).tower where
  f s :=
    { toFun := fun φ a => twIter n (M.sgn a) s a (φ a)
      map_add' := fun φ ψ => by funext a; exact map_add (twIter n (M.sgn a) s a) _ _
      map_smul' := fun c φ => by funext a; exact map_smul (twIter n (M.sgn a) s a) c _ }
  f_d s φ := by
    funext a
    exact (twIter_dIter n (M.d a) (M.sgn a) (M.d_sgn a) s a (φ a)).symm
  f_δ s φ := by
    funext a
    change twIter n (M.sgn a) (s + 1) a (M.δ0 s φ a + M.δ1 s φ a) =
      (M.regrade n).δ0 s (fun a => twIter n (M.sgn a) s a (φ a)) a +
        (M.regrade n).δ1 s (fun a => twIter n (M.sgn a) s a (φ a)) a
    rw [map_add]
    congr 1
    · funext a'; ext f : 1
      exact M.twIter_kos n f s (φ a')
    · change twIter n (M.sgn a) (s + 1) a (M.Ds a s a (φ a)) =
        (M.regrade n).Ds a s a (twIter n (M.sgn a) s a (φ a))
      rw [Ds_regrade, twIter_Ds]
  f_deg s t φ hφ a := by
    refine (mem_iterDeg_regrade n (M.deg a) (n a) s a t _).mpr ?_
    rw [add_sub_cancel_right]
    exact twIter_deg n (M.sgn a) (M.sgn_deg a) s a t _ (hφ a)

theorem regradeMap_f_f (s : ℕ) (φ : M.Col s) :
    (M.regradeMap n).f s ((M.regradeMap n).f s φ) = φ :=
  funext fun a => twIter_twIter n (M.sgn a) (M.sgn_sgn a) s a (φ a)

/-- The inverse of the regrade isomorphism (the same involution). -/
def regradeMapInv : Tower.Map (M.regrade n).tower M.tower where
  f := (M.regradeMap n).f
  f_d s ψ := by
    have h := (M.regradeMap n).f_d s ((M.regradeMap n).f s ψ)
    rw [M.regradeMap_f_f n s ψ] at h
    exact (congrArg ((M.regradeMap n).f s) h.symm).trans (M.regradeMap_f_f n s _)
  f_δ s ψ := by
    have h := (M.regradeMap n).f_δ s ((M.regradeMap n).f s ψ)
    rw [M.regradeMap_f_f n s ψ] at h
    exact (congrArg ((M.regradeMap n).f (s + 1)) h.symm).trans (M.regradeMap_f_f n (s + 1) _)
  f_deg s t ψ hψ a := by
    have := (mem_iterDeg_regrade n (M.deg a) (n a) s a t _).mp (hψ a)
    rw [add_sub_cancel_right] at this
    exact twIter_deg n (M.sgn a) (M.sgn_deg a) s a t _ this

/-- **Shift invariance of the tower**: the regrade isomorphism is bijective on cohomology in every
degree. -/
theorem regradeMap_cohomology_bijective (m : ℤ) :
    Function.Bijective ((M.regradeMap n).cohomology m) :=
  Function.bijective_iff_has_inverse.mpr ⟨(M.regradeMapInv n).cohomology m,
    Tower.Map.cohomology_leftInverse _ _ (fun s φ => M.regradeMap_f_f n s φ) m,
    Tower.Map.cohomology_leftInverse _ _ (fun s φ => M.regradeMap_f_f n s φ) m⟩

/-! ### Generator reduction for shifted splittings -/

/-- **Generator reduction over a dg source for twisted splittings**: if the splitting arrows
are closed, even and of degree `0` after twisting by a shift `n`, restriction to the generators
is bijective on cohomology of the tower in every degree. -/
theorem restrictMap_cohomology_bijective_regrade {u : C.toLinCat.Units} {ι : I → C.Obj}
    (S : ∀ a, Split u ι a) (hu : M.Unital u) (hS : SplitClosed (C := C.regrade n) S) (m : ℤ) :
    Function.Bijective ((M.restrictMap ι).cohomology m) := by
  have h1 : Function.Bijective (((M.regrade n).restrictMap ι).cohomology m) :=
    (M.regrade n).restrictMap_cohomology_bijective S (hu.regrade n) hS m
  have h2 := M.regradeMap_cohomology_bijective n m
  have h3 := (M.restrict ι).regradeMap_cohomology_bijective (n ∘ ι) m
  have sq := Tower.Map.cohomology_eq (((M.restrict ι).regradeMap (n ∘ ι)).comp (M.restrictMap ι))
    (((M.regrade n).restrictMap ι).comp (M.regradeMap n))
    (fun s φ => funext fun i => (resIter_twIter n (M.B (ι i)) (M.sgn (ι i)) s i (φ (ι i))).symm) m
  have hb : Function.Bijective
      (((M.restrict ι).regradeMap (n ∘ ι)).cohomology m ∘ (M.restrictMap ι).cohomology m) := by
    have e : ((M.restrict ι).regradeMap (n ∘ ι)).cohomology m ∘ (M.restrictMap ι).cohomology m =
        ((M.regrade n).restrictMap ι).cohomology m ∘ (M.regradeMap n).cohomology m :=
      funext fun c => (LinearMap.congr_fun (Tower.Map.cohomology_comp _ _ m) c).symm.trans
        ((LinearMap.congr_fun sq c).trans
          (LinearMap.congr_fun (Tower.Map.cohomology_comp ((M.regrade n).restrictMap ι) _ m) c))
    rw [e]
    exact h1.comp h2
  exact (h3.of_comp_iff' _).mp hb

/-- **Generator reduction over a dg source for closed homogeneous splittings**
(`DGLinCat.SplitShift`): restriction to the generators is bijective on cohomology of the tower
in every degree. -/
theorem restrictMap_cohomology_bijective_shift {u : C.toLinCat.Units} {ι : I → C.Obj}
    (S : ∀ a, Split u ι a) (hu : M.Unital u) (hS : SplitShift n S) (m : ℤ) :
    Function.Bijective ((M.restrictMap ι).cohomology m) :=
  M.restrictMap_cohomology_bijective_regrade n S hu hS.regrade m

/-- **The shift step.** Let `x` be a retract of a generator `ι i₀` through closed odd arrows
`α : x → ι i₀` of degree `d` and `β : ι i₀ → x` of degree `-d` (`d` odd, for instance a closed
odd isomorphism `x ≅ ι i₀[±1]`), and let the identities of the generators have degree `0`. Then
on the full subcategory on `ι` and `x`, restriction to `ι` is bijective on cohomology of the
tower in every degree: adding `x` does not change the cohomology. -/
theorem restrictMap_cohomology_bijective_oddRetract {u : C.toLinCat.Units} {ι : I → C.Obj}
    (hu : M.Unital u) {x : C.Obj} {i0 : I} {d : ℤ} (hd : Odd d) (α : C.Hom x (ι i0))
    (β : C.Hom (ι i0) x) (hβα : C.comp _ _ _ β α = u.one x) (hα : C.dH _ _ α = 0)
    (hβ : C.dH _ _ β = 0) (hαo : C.odd _ _ α = α) (hβo : C.odd _ _ β = β)
    (hαd : α ∈ C.degH _ _ d) (hβd : β ∈ C.degH _ _ (-d))
    (hone : ∀ i, u.one (ι i) ∈ C.degH _ _ 0) (m : ℤ) :
    Function.Bijective
      (((M.restrict (Cone.obj x ι)).restrictMap (some : I → Option I)).cohomology m) :=
  (M.restrict (Cone.obj x ι)).restrictMap_cohomology_bijective_shift _
    (oddRetractSplit α β hβα) hu.restrict
    (oddRetractSplit_shift hd α β hβα hα hβ hαo hβo hαd hβd hone) m

end DGCoeff

end ExoticS4.Strict
