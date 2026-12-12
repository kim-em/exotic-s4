/-
Generator reduction on the transformation tower over a dg source (node K.3d.split of `PLAN.md`,
towards node K.3m of `blueprint/blueprint-F.md`; paper F, l.1328-1330).
-/
module

public import ExoticS4.Lib.Strict.DGTower
public import ExoticS4.Lib.Strict.GeneratorsCohomology

/-!
# Restriction to split generators over a dg source

`Lib/Strict/GeneratorsMorita.lean` proves that restriction of `Coeff.tower` to a full
subcategory of split generators is bijective on cohomology in every degree. This file proves
the same for `DGCoeff.tower` (`Lib/Strict/DGTower.lean`), the tower over a dg source, when the
splitting arrows `i_j`, `p_j` are closed of degree `0` (`DGLinCat.SplitClosed`).

The cochain maps are those of `GeneratorsMorita`: restriction `resIter`, conjugation `conj`
and the homotopy `mix`. What is new is that they commute with the Hom differential and the
sign of `DGLinCat`, and with the Koszul-signed zeroth coface `DGCoeff.kos`: conjugation by
closed arrows of degree `0` commutes with `ε`, `odd` and `dH`.

## Main results

* `DGCoeff.restrictMap`, `DGCoeff.extendMap`: restriction and extension as maps of towers;
* `DGCoeff.htpy`: the homotopy `δ h + h δ = 1 - E ∘ R`;
* `DGCoeff.exists_primitive_of_restrict`, `DGCoeff.exists_cocycle_of_restrict`;
* `DGCoeff.restrictCohomologyEquiv`: restriction is a linear equivalence on
  `Tower.Cohomology n` for every `n`.
-/

@[expose] public section

namespace ExoticS4.Strict

open Finset Fam Morita

variable {k : Type} [CommRing k] {I : Type}

namespace DGLinCat

variable (C : DGLinCat k)

/-- The full dg subcategory on a family of objects. -/
abbrev full (ι : I → C.Obj) : DGLinCat k where
  toLinCat := C.toLinCat.full ι
  dH i i' := C.dH (ι i) (ι i')
  odd i i' := C.odd (ι i) (ι i')
  degH i i' := C.degH (ι i) (ι i')
  dH_dH _ _ f := C.dH_dH _ _ f
  odd_odd _ _ f := C.odd_odd _ _ f
  odd_dH _ _ f := C.odd_dH _ _ f
  odd_comp _ _ _ g f := C.odd_comp _ _ _ g f
  dH_comp _ _ _ g f := C.dH_comp _ _ _ g f
  dH_deg _ _ p f hf := C.dH_deg _ _ p f hf
  odd_deg _ _ p f hf := C.odd_deg _ _ p f hf
  comp_deg _ _ _ p q g hg f hf := C.comp_deg _ _ _ p q g hg f hf

variable {C}

/-- The splitting arrows are closed of degree `0`. -/
structure SplitClosed {u : C.toLinCat.Units} {ι : I → C.Obj} (S : ∀ a, Split u ι a) : Prop where
  i_dH : ∀ a j, C.dH _ _ ((S a).i j) = 0
  i_odd : ∀ a j, C.odd _ _ ((S a).i j) = 0
  i_deg : ∀ a j, (S a).i j ∈ C.degH _ _ 0
  p_dH : ∀ a j, C.dH _ _ ((S a).p j) = 0
  p_odd : ∀ a j, C.odd _ _ ((S a).p j) = 0
  p_deg : ∀ a j, (S a).p j ∈ C.degH _ _ 0

theorem sgn_of_odd_eq {a b : C.Obj} {f : C.Hom a b} (h : C.odd a b f = 0) : C.sgn a b f = f := by
  rw [sgn_apply, h, smul_zero, sub_zero]

theorem odd_comp_left {a b c : C.Obj} {g : C.Hom b c} (hg : C.odd b c g = 0) (f : C.Hom a b) :
    C.odd a c (C.comp a b c g f) = C.comp a b c g (C.odd a b f) := by
  rw [C.odd_comp, hg, map_zero, LinearMap.zero_apply, zero_add, sub_zero]

theorem odd_comp_right {a b c : C.Obj} (g : C.Hom b c) {f : C.Hom a b} (hf : C.odd a b f = 0) :
    C.odd a c (C.comp a b c g f) = C.comp a b c (C.odd b c g) f := by
  rw [C.odd_comp, hf, map_zero, add_zero, sub_zero]

theorem dH_comp_left {a b c : C.Obj} {g : C.Hom b c} (hd : C.dH b c g = 0)
    (ho : C.odd b c g = 0) (f : C.Hom a b) :
    C.dH a c (C.comp a b c g f) = C.comp a b c g (C.dH a b f) := by
  rw [C.dH_comp', hd, sgn_of_odd_eq ho, map_zero, LinearMap.zero_apply, zero_add]

theorem dH_comp_right {a b c : C.Obj} (g : C.Hom b c) {f : C.Hom a b} (hd : C.dH a b f = 0) :
    C.dH a c (C.comp a b c g f) = C.comp a b c (C.dH b c g) f := by
  rw [C.dH_comp', hd, map_zero, add_zero]

variable {u : C.toLinCat.Units} {ι : I → C.Obj} {S : ∀ a, Split u ι a}

theorem SplitClosed.odd_arr (hS : SplitClosed S) {a a' : C.Obj} (j : (S a).J) (j' : (S a').J)
    (f : C.Hom a a') : C.odd _ _ (arr S j j' f) = arr S j j' (C.odd a a' f) := by
  rw [arr_apply, arr_apply, odd_comp_left (hS.i_odd a' j'), odd_comp_right _ (hS.p_odd a j)]

theorem SplitClosed.even_arr (hS : SplitClosed S) {a a' : C.Obj} (j : (S a).J) (j' : (S a').J)
    (f : C.Hom a a') : C.even _ _ (arr S j j' f) = arr S j j' (C.even a a' f) := by
  rw [even_apply, even_apply, hS.odd_arr, map_sub]

theorem SplitClosed.sgn_arr (hS : SplitClosed S) {a a' : C.Obj} (j : (S a).J) (j' : (S a').J)
    (f : C.Hom a a') : C.sgn _ _ (arr S j j' f) = arr S j j' (C.sgn a a' f) := by
  rw [sgn_apply, sgn_apply, hS.odd_arr, map_sub, map_smul]

theorem SplitClosed.dH_arr (hS : SplitClosed S) {a a' : C.Obj} (j : (S a).J) (j' : (S a').J)
    (f : C.Hom a a') : C.dH _ _ (arr S j j' f) = arr S j j' (C.dH a a' f) := by
  rw [arr_apply, arr_apply, dH_comp_left (hS.i_dH a' j') (hS.i_odd a' j'),
    dH_comp_right _ (hS.p_dH a j)]

theorem SplitClosed.arr_deg (hS : SplitClosed S) {a a' : C.Obj} (j : (S a).J) (j' : (S a').J)
    {p : ℤ} {f : C.Hom a a'} (hf : f ∈ C.degH a a' p) : arr S j j' f ∈ C.degH _ _ p := by
  have h1 := C.comp_deg _ _ _ 0 p f hf _ (hS.p_deg a j)
  have h2 := C.comp_deg _ _ _ _ 0 _ (hS.i_deg a' j') _ h1
  rw [add_zero, zero_add] at h2
  exact h2

/-! ### One step -/

variable (S)

theorem resStep_cofreeSgn {W : Fam C.toLinCat} {V : Fam (C.full ι).toLinCat}
    (R : ∀ i, W.X (ι i) →ₗ[k] V.X i) (e : Fam.Hom W W) (e' : Fam.Hom V V)
    (h : ∀ i x, R i (e (ι i) x) = e' i (R i x)) (i : I) (φ : W.cofree.X (ι i)) :
    resStep R i (cofreeSgn e (ι i) φ) = cofreeSgn (C := C.full ι) e' i (resStep R i φ) := by
  funext i'; ext f
  exact h i' _

theorem resStep_cofreeD {W : Fam C.toLinCat} {V : Fam (C.full ι).toLinCat}
    (R : ∀ i, W.X (ι i) →ₗ[k] V.X i) (d : Fam.Hom W W) (d' : Fam.Hom V V)
    (h : ∀ i x, R i (d (ι i) x) = d' i (R i x)) (i : I) (φ : W.cofree.X (ι i)) :
    resStep R i (cofreeD d (ι i) φ) = cofreeD (C := C.full ι) d' i (resStep R i φ) := by
  funext i'; ext f
  change R i' (d (ι i') (φ (ι i') (C.sgn _ _ f)) + φ (ι i') (C.sgn _ _ (C.dH _ _ f))) =
    d' i' (R i' (φ (ι i') (C.sgn _ _ f))) + R i' (φ (ι i') (C.sgn _ _ (C.dH _ _ f)))
  rw [map_add, h]

variable {S}

theorem conjStep_cofreeSgn (hS : SplitClosed S) {V : Fam (C.full ι).toLinCat}
    {W : Fam C.toLinCat} (m : ∀ a (j : (S a).J), V.X ((S a).g j) →ₗ[k] W.X a)
    (e' : Fam.Hom V V) (e : Fam.Hom W W) (hm : ∀ a j x, m a j (e' _ x) = e a (m a j x))
    (a : C.Obj) (j : (S a).J) (ψ : V.cofree.X ((S a).g j)) :
    conjStep S m a j (cofreeSgn (C := C.full ι) e' _ ψ) = cofreeSgn e a (conjStep S m a j ψ) := by
  funext a'; ext f : 1
  rw [conjStep_apply, cofreeSgn_apply, conjStep_apply, map_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  change m a' j' (e' _ (ψ _ (C.sgn _ _ (arr S j j' f)))) = _
  rw [hm, hS.sgn_arr]

theorem conjStep_cofreeD (hS : SplitClosed S) {V : Fam (C.full ι).toLinCat}
    {W : Fam C.toLinCat} (m : ∀ a (j : (S a).J), V.X ((S a).g j) →ₗ[k] W.X a)
    (d' : Fam.Hom V V) (d : Fam.Hom W W) (hm : ∀ a j x, m a j (d' _ x) = d a (m a j x))
    (a : C.Obj) (j : (S a).J) (ψ : V.cofree.X ((S a).g j)) :
    conjStep S m a j (cofreeD (C := C.full ι) d' _ ψ) = cofreeD d a (conjStep S m a j ψ) := by
  funext a'; ext f : 1
  rw [conjStep_apply, cofreeD_apply, conjStep_apply, conjStep_apply, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j' _ => ?_
  change m a' j' (d' _ (ψ _ (C.sgn _ _ (arr S j j' f))) +
    ψ _ (C.sgn _ _ (C.dH _ _ (arr S j j' f)))) = _
  rw [map_add, hm, hS.sgn_arr, hS.dH_arr, hS.sgn_arr]

theorem ev_cofreeSgn (hS : SplitClosed S) (W : Fam C.toLinCat) (e : Fam.Hom W W) (a : C.Obj)
    (j : (S a).J) (φ : W.cofree.X (ι ((S a).g j))) :
    ev S W a j (cofreeSgn e _ φ) = e a (ev S W a j φ) := by
  rw [ev_apply, cofreeSgn_apply, sgn_of_odd_eq (hS.p_odd a j)]
  rfl

theorem ev_cofreeD (hS : SplitClosed S) (W : Fam C.toLinCat) (d : Fam.Hom W W) (a : C.Obj)
    (j : (S a).J) (φ : W.cofree.X (ι ((S a).g j))) :
    ev S W a j (cofreeD d _ φ) = d a (ev S W a j φ) := by
  rw [ev_apply, cofreeD_apply, hS.p_dH, map_zero, map_zero, add_zero, sgn_of_odd_eq (hS.p_odd a j)]
  rfl

theorem tailStep_cofreeSgn (hS : SplitClosed S) {U U' : Fam C.toLinCat}
    (m : ∀ a (j : (S a).J), U.X (ι ((S a).g j)) →ₗ[k] U'.X a) (e : Fam.Hom U U)
    (e' : Fam.Hom U' U') (hm : ∀ a j x, m a j (e _ x) = e' a (m a j x)) (a : C.Obj)
    (j : (S a).J) (φ : U.cofree.X (ι ((S a).g j))) :
    tailStep S m a j (cofreeSgn e _ φ) = cofreeSgn e' a (tailStep S m a j φ) := by
  funext a'; ext f : 1
  rw [tailStep_apply, cofreeSgn_apply, tailStep_apply, map_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [cofreeSgn_apply, hm, hS.sgn_arr]

theorem tailStep_cofreeD (hS : SplitClosed S) {U U' : Fam C.toLinCat}
    (m : ∀ a (j : (S a).J), U.X (ι ((S a).g j)) →ₗ[k] U'.X a) (d : Fam.Hom U U)
    (d' : Fam.Hom U' U') (hm : ∀ a j x, m a j (d _ x) = d' a (m a j x)) (a : C.Obj)
    (j : (S a).J) (φ : U.cofree.X (ι ((S a).g j))) :
    tailStep S m a j (cofreeD d _ φ) = cofreeD d' a (tailStep S m a j φ) := by
  funext a'; ext f : 1
  rw [tailStep_apply, cofreeD_apply, tailStep_apply, tailStep_apply, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [cofreeD_apply, map_add, hm, hS.sgn_arr, hS.dH_arr, hS.sgn_arr]

theorem mixStep_cofreeSgn (hS : SplitClosed S) {U : Fam C.toLinCat}
    (m : ∀ a (j : (S a).J), U.cofree.X (ι ((S a).g j)) →ₗ[k] U.X a) (e : Fam.Hom U U)
    (hm : ∀ a j x, m a j (cofreeSgn e _ x) = e a (m a j x)) (a : C.Obj) (j : (S a).J)
    (φ : U.cofree.cofree.X (ι ((S a).g j))) :
    mixStep S m a j (cofreeSgn (cofreeSgn e) _ φ) = cofreeSgn e a (mixStep S m a j φ) := by
  rw [mixStep_eq, mixStep_eq, map_sub, tailStep_cofreeSgn hS m _ _ hm]
  congr 1
  exact ev_cofreeSgn hS U.cofree (cofreeSgn e) a j φ

theorem mixStep_cofreeD (hS : SplitClosed S) {U : Fam C.toLinCat}
    (m : ∀ a (j : (S a).J), U.cofree.X (ι ((S a).g j)) →ₗ[k] U.X a) (d : Fam.Hom U U)
    (hm : ∀ a j x, m a j (cofreeD d _ x) = d a (m a j x)) (a : C.Obj) (j : (S a).J)
    (φ : U.cofree.cofree.X (ι ((S a).g j))) :
    mixStep S m a j (cofreeD (cofreeD d) _ φ) = cofreeD d a (mixStep S m a j φ) := by
  rw [mixStep_eq, mixStep_eq, map_sub, tailStep_cofreeD hS m _ _ hm]
  congr 1
  exact ev_cofreeD hS U.cofree (cofreeD d) a j φ

/-! ### All steps -/

theorem resIter_sgnIter (W : Fam C.toLinCat) (e : Fam.Hom W W) : ∀ s (i : I) x,
    resIter W ι s i (sgnIter e s (ι i) x) =
      sgnIter (C := C.full ι) (resHom e) s i (resIter W ι s i x)
  | 0 => fun _ _ => rfl
  | s + 1 => fun i x =>
    resStep_cofreeSgn (resIter W ι s) (sgnIter e s) (sgnIter (C := C.full ι) (resHom e) s)
      (resIter_sgnIter W e s) i x

theorem resIter_dIter (W : Fam C.toLinCat) (d : Fam.Hom W W) : ∀ s (i : I) x,
    resIter W ι s i (dIter d s (ι i) x) =
      dIter (C := C.full ι) (resHom d) s i (resIter W ι s i x)
  | 0 => fun _ _ => rfl
  | s + 1 => fun i x =>
    resStep_cofreeD (resIter W ι s) (dIter d s) (dIter (C := C.full ι) (resHom d) s)
      (resIter_dIter W d s) i x

theorem conj_zero_comm (hS : SplitClosed S) (W : Fam C.toLinCat)
    (l : ∀ {b b' : C.Obj}, C.Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b') (e : Fam.Hom W W)
    (hl : ∀ b b' (g : C.Hom b b') x, e b' (l g x) = l (C.sgn b b' g) (e b x)) (a : C.Obj)
    (j : (S a).J) (x : W.X (ι ((S a).g j))) :
    l ((S a).p j) (e _ x) = e a (l ((S a).p j) x) := by
  rw [hl, sgn_of_odd_eq (hS.p_odd a j)]

theorem conj_zero_d (hS : SplitClosed S) (W : Fam C.toLinCat)
    (l : ∀ {b b' : C.Obj}, C.Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b') (d : Fam.Hom W W)
    (hl : ∀ b b' (g : C.Hom b b') x, d b' (l g x) = l (C.dH b b' g) x + l (C.sgn b b' g) (d b x))
    (a : C.Obj) (j : (S a).J) (x : W.X (ι ((S a).g j))) :
    l ((S a).p j) (d _ x) = d a (l ((S a).p j) x) := by
  rw [hl, hS.p_dH, sgn_of_odd_eq (hS.p_odd a j), map_zero, LinearMap.zero_apply, zero_add]

theorem conj_sgnIter (hS : SplitClosed S) (W : Fam C.toLinCat)
    (l : ∀ {b b' : C.Obj}, C.Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b') (e : Fam.Hom W W)
    (hl : ∀ b b' (g : C.Hom b b') x, e b' (l g x) = l (C.sgn b b' g) (e b x)) :
    ∀ s a j x, conj S W l s a j (sgnIter (C := C.full ι) (resHom e) s _ x) =
      sgnIter e s a (conj S W l s a j x)
  | 0 => fun a j x => conj_zero_comm hS W l e hl a j x
  | s + 1 => fun a j x =>
    conjStep_cofreeSgn hS (conj S W l s) (sgnIter (C := C.full ι) (resHom e) s) (sgnIter e s)
      (conj_sgnIter hS W l e hl s) a j x

theorem conj_dIter (hS : SplitClosed S) (W : Fam C.toLinCat)
    (l : ∀ {b b' : C.Obj}, C.Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b') (d : Fam.Hom W W)
    (hl : ∀ b b' (g : C.Hom b b') x, d b' (l g x) = l (C.dH b b' g) x + l (C.sgn b b' g) (d b x)) :
    ∀ s a j x, conj S W l s a j (dIter (C := C.full ι) (resHom d) s _ x) =
      dIter d s a (conj S W l s a j x)
  | 0 => fun a j x => conj_zero_d hS W l d hl a j x
  | s + 1 => fun a j x =>
    conjStep_cofreeD hS (conj S W l s) (dIter (C := C.full ι) (resHom d) s) (dIter d s)
      (conj_dIter hS W l d hl s) a j x

theorem mix_sgnIter (hS : SplitClosed S) (W : Fam C.toLinCat) (e : Fam.Hom W W) :
    ∀ s a j x, mix S W s a j (sgnIter e (s + 1) _ x) = sgnIter e s a (mix S W s a j x)
  | 0 => fun a j x => ev_cofreeSgn hS W e a j x
  | s + 1 => fun a j x =>
    mixStep_cofreeSgn hS (U := W.iter s) (mix S W s) (sgnIter e s) (mix_sgnIter hS W e s) a j x

theorem mix_dIter (hS : SplitClosed S) (W : Fam C.toLinCat) (d : Fam.Hom W W) :
    ∀ s a j x, mix S W s a j (dIter d (s + 1) _ x) = dIter d s a (mix S W s a j x)
  | 0 => fun a j x => ev_cofreeD hS W d a j x
  | s + 1 => fun a j x =>
    mixStep_cofreeD hS (U := W.iter s) (mix S W s) (dIter d s) (mix_dIter hS W d s) a j x

/-! ### Degrees -/

theorem resIter_deg (W : Fam C.toLinCat) (D : ∀ a, ℤ → Submodule k (W.X a)) :
    ∀ s (i : I) t, ∀ x ∈ iterDeg D s (ι i) t,
      resIter W ι s i x ∈ iterDeg (C := C.full ι) (fun i => D (ι i)) s i t
  | 0 => fun _ _ _ hx => hx
  | s + 1 => fun _ t _ hφ i' p f hf => resIter_deg W D s i' (p + t) _ (hφ (ι i') p f hf)

theorem conj_deg (hS : SplitClosed S) (W : Fam C.toLinCat)
    (l : ∀ {b b' : C.Obj}, C.Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b')
    (D : ∀ a, ℤ → Submodule k (W.X a))
    (hl : ∀ b b' (g : C.Hom b b') p t, g ∈ C.degH b b' p → ∀ x ∈ D b t, l g x ∈ D b' (p + t)) :
    ∀ s a j t, ∀ x ∈ iterDeg (C := C.full ι) (fun i => D (ι i)) s ((S a).g j) t,
      conj S W l s a j x ∈ iterDeg D s a t
  | 0 => fun a j t x hx => by
    have := hl _ _ _ 0 t (hS.p_deg a j) x hx
    rwa [zero_add] at this
  | s + 1 => fun a j t x hx a' p f hf => by
    rw [conj_succ_apply]
    exact sum_mem fun j' _ =>
      conj_deg hS W l D hl s a' j' (p + t) _ (hx _ p _ (hS.arr_deg j j' hf))

theorem mix_deg (hS : SplitClosed S) (W : Fam C.toLinCat) (D : ∀ a, ℤ → Submodule k (W.X a)) :
    ∀ s a j t, ∀ x ∈ iterDeg D (s + 1) (ι ((S a).g j)) t, mix S W s a j x ∈ iterDeg D s a t
  | 0 => fun a j t x hx => by
    have := hx a 0 _ (hS.p_deg a j)
    rwa [zero_add] at this
  | s + 1 => fun a j t x hx a' p f hf => by
    rw [Coeff.mix_succ_apply]
    refine sub_mem ?_ (sum_mem fun j' _ =>
      mix_deg hS W D s a' j' (p + t) _ (hx _ p _ (hS.arr_deg j j' hf)))
    have := hx a 0 _ (hS.p_deg a j)
    rw [zero_add] at this
    exact this a' p f hf

end DGLinCat

/-! ### The dg bimodule over the generators -/

namespace DGCoeff

open DGLinCat

variable {C : DGLinCat k} (M : DGCoeff C)

/-- The bimodule is unital. -/
structure Unital (u : C.toLinCat.Units) : Prop where
  l_one : ∀ a b (x : (M.B a).X b), M.l a (u.one b) x = x
  r_one : ∀ a b (x : (M.B a).X b), M.r b (u.one a) x = x

/-- The restriction of a dg bimodule to the full dg subcategory on a family of objects. -/
abbrev restrict (ι : I → C.Obj) : DGCoeff (C.full ι) where
  B i := (M.B (ι i)).res ι
  l i {b b'} := M.l (ι i) (b := ι b) (b' := ι b')
  r {a a'} b := M.r (a := ι a) (a' := ι a') (ι b)
  d i := fun i' => M.d (ι i) (ι i')
  sgn i := fun i' => M.sgn (ι i) (ι i')
  deg i i' := M.deg (ι i) (ι i')
  l_l i _ _ _ g g' x := M.l_l (ι i) g g' x
  r_r b f f' x := M.r_r (ι b) f f' x
  l_r f g x := M.l_r f g x
  d_d i i' x := M.d_d (ι i) (ι i') x
  sgn_sgn i i' x := M.sgn_sgn (ι i) (ι i') x
  d_sgn i i' x := M.d_sgn (ι i) (ι i') x
  sgn_l i _ _ g x := M.sgn_l (ι i) g x
  sgn_r b f x := M.sgn_r (ι b) f x
  d_l i _ _ g x := M.d_l (ι i) g x
  d_r b f x := M.d_r (ι b) f x
  d_deg i i' t x hx := M.d_deg (ι i) (ι i') t x hx
  sgn_deg i i' t x hx := M.sgn_deg (ι i) (ι i') t x hx
  l_deg i _ _ g p t hg x hx := M.l_deg (ι i) g p t hg x hx
  r_deg b f p t hf x hx := M.r_deg (ι b) f p t hf x hx

variable {M} {u : C.toLinCat.Units} {ι : I → C.Obj}

theorem Unital.restrict (hu : M.Unital u) : (M.restrict ι).Unital (u.full ι) :=
  ⟨fun _ _ x => hu.l_one _ _ x, fun _ _ x => hu.r_one _ _ x⟩

variable (M)

theorem rho_zero {a a' : C.Obj} : M.rho (0 : C.Hom a a') = 0 := by
  funext b; exact map_zero (M.r b)

theorem iterMap_rho_sum {a a' : C.Obj} {J : Type} (t : Finset J) (F : J → C.Hom a a') (s : ℕ)
    (b : C.Obj) (x : ((M.B a').iter s).X b) :
    ∑ j ∈ t, iterMap (M.rho (F j)) s b x = iterMap (M.rho (∑ j ∈ t, F j)) s b x := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, M.rho_zero, iterMap_zero]; rfl
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ih, M.rho_add, iterMap_add]; rfl

variable {M} in
theorem iterMap_rho_one (hu : M.Unital u) (a : C.Obj) (s : ℕ) (b : C.Obj)
    (x : ((M.B a).iter s).X b) : iterMap (M.rho (u.one a)) s b x = x := by
  have : M.rho (u.one a) = fun b => LinearMap.id := by
    funext b; ext x; exact hu.r_one _ _ x
  rw [this, Coeff.iterMap_id]

theorem kos_of_odd {a a' : C.Obj} {f : C.Hom a a'} (hf : C.odd a a' f = 0) (s : ℕ) (b : C.Obj)
    (x : ((M.B a').iter s).X b) : M.kos f s b x = iterMap (M.rho f) s b x := by
  have h0 : M.rho (C.odd a a' f) = 0 := by rw [hf]; exact M.rho_zero
  rw [kos_apply, h0, even_apply, hf, sub_zero, iterMap_zero, Pi.zero_apply,
    LinearMap.zero_apply, add_zero]

theorem dIter_rho_of_dH {a a' : C.Obj} {f : C.Hom a a'} (hf : C.dH a a' f = 0) (s : ℕ)
    (b : C.Obj) (x : ((M.B a').iter s).X b) :
    dIter (M.d a) s b (iterMap (M.rho f) s b x) = iterMap (M.rho f) s b (dIter (M.d a') s b x) := by
  rw [M.dIter_rho, hf, M.rho_zero, iterMap_zero, Pi.zero_apply, LinearMap.zero_apply, add_zero]

/-! ### Restriction -/

theorem resIter_kos {i i' : I} (f : C.Hom (ι i) (ι i')) (s : ℕ) (b : I)
    (x : ((M.B (ι i')).iter s).X (ι b)) :
    resIter (M.B (ι i)) ι s b (M.kos f s (ι b) x) =
      (M.restrict ι).kos (C := C.full ι) (a := i) (a' := i') f s b
        (resIter (M.B (ι i')) ι s b x) := by
  rw [kos_apply, map_add, resIter_iterMap, resIter_iterMap, resIter_sgnIter]
  rfl

theorem resIter_Ds (i : I) (s : ℕ) (i' : I) (x : ((M.B (ι i)).iter s).X (ι i')) :
    resIter (M.B (ι i)) ι (s + 1) i' (M.Ds (ι i) s (ι i') x) =
      (M.restrict ι).Ds i s i' (resIter (M.B (ι i)) ι s i' x) := by
  induction s generalizing i' with
  | zero => rfl
  | succ s ih => exact resStep_next (M.Ds (ι i) s) ((M.restrict ι).Ds i s) ih i' x

/-- **Restriction to the generators**, as a map of towers over a dg source. -/
def restrictMap (ι : I → C.Obj) : Tower.Map M.tower (M.restrict ι).tower where
  f s :=
    { toFun := fun φ i => resIter (M.B (ι i)) ι s i (φ (ι i))
      map_add' := fun φ ψ => by funext i; exact map_add (resIter _ ι s i) _ _
      map_smul' := fun c φ => by funext i; exact map_smul (resIter _ ι s i) c _ }
  f_d s φ := by
    funext i
    exact resIter_dIter (M.B (ι i)) (M.d (ι i)) s i (φ (ι i))
  f_δ s φ := by
    funext i
    change resIter _ ι (s + 1) i (M.δ0 s φ (ι i) + M.δ1 s φ (ι i)) =
      (M.restrict ι).δ0 s _ i + (M.restrict ι).δ1 s _ i
    rw [map_add]
    congr 1
    · funext i'; ext f : 1
      exact M.resIter_kos f s i' (φ (ι i'))
    · exact M.resIter_Ds i s i (φ (ι i))
  f_deg s t φ hφ i := resIter_deg _ (M.deg (ι i)) s i t _ (hφ (ι i))

/-! ### Conjugation through the splittings -/

variable (S : ∀ a, Split u ι a)

theorem sum_rho_arr {a a' : C.Obj} (f : C.Hom a a') (s : ℕ)
    (v : ∀ j' : (S a').J, ((M.B (ι ((S a').g j'))).iter s).X a') :
    ∑ j, iterMap (M.rho ((S a).i j)) s a' (∑ j', iterMap (M.rho (arr S j j' f)) s a' (v j')) =
      iterMap (M.rho f) s a' (∑ j', iterMap (M.rho ((S a').i j')) s a' (v j')) := by
  simp only [map_sum, M.iterMap_rho_rho]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [M.iterMap_rho_sum, sum_arr_i]

theorem sum_kos_arr (hS : SplitClosed S) {a a' : C.Obj} (f : C.Hom a a') (s : ℕ)
    (v : ∀ j' : (S a').J, ((M.B (ι ((S a').g j'))).iter s).X a') :
    ∑ j, iterMap (M.rho ((S a).i j)) s a' (∑ j', M.kos (arr S j j' f) s a' (v j')) =
      M.kos f s a' (∑ j', iterMap (M.rho ((S a').i j')) s a' (v j')) := by
  have h1 : ∀ j, ∑ j', M.kos (arr S j j' f) s a' (v j') =
      ∑ j', iterMap (M.rho (arr S j j' (C.even a a' f))) s a' (v j') +
        ∑ j', iterMap (M.rho (arr S j j' (C.odd a a' f))) s a'
          (sgnIter (M.sgn (ι ((S a').g j'))) s a' (v j')) := fun j => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [kos_apply, hS.even_arr, hS.odd_arr]
  have h2 : sgnIter (M.sgn a') s a' (∑ j', iterMap (M.rho ((S a').i j')) s a' (v j')) =
      ∑ j', iterMap (M.rho ((S a').i j')) s a' (sgnIter (M.sgn _) s a' (v j')) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [M.sgnIter_rho, sgn_of_odd_eq (hS.i_odd a' j')]
  simp only [h1, map_add, Finset.sum_add_distrib]
  rw [M.sum_rho_arr S (C.even a a' f), M.sum_rho_arr S (C.odd a a' f), kos_apply, h2]

theorem kos_p (hS : SplitClosed S) (a : C.Obj) (j : (S a).J) (s : ℕ) (b : C.Obj)
    (x : ((M.B a).iter s).X b) :
    M.kos ((S a).p j) s b x = iterMap (M.rho ((S a).p j)) s b x :=
  M.kos_of_odd (hS.p_odd a j) s b x

theorem conj_rho {i i' : I} (e : C.Hom (ι i) (ι i')) (s : ℕ) (a : C.Obj) (j : (S a).J)
    (ψ : (((M.B (ι i')).res ι).iter s).X ((S a).g j)) :
    conj S (M.B (ι i)) (M.l (ι i)) s a j (iterMap (resHom (M.rho e)) s _ ψ) =
      iterMap (M.rho e) s a (conj S (M.B (ι i')) (M.l (ι i')) s a j ψ) :=
  conj_iterMap S _ _ _ (fun _ _ g x => (M.l_r e g x).symm) s a j ψ

theorem conj_kos (hS : SplitClosed S) {i i' : I} (e : C.Hom (ι i) (ι i')) (s : ℕ) (a : C.Obj)
    (j : (S a).J) (ψ : (((M.B (ι i')).res ι).iter s).X ((S a).g j)) :
    conj S (M.B (ι i)) (M.l (ι i)) s a j
        ((M.restrict ι).kos (C := C.full ι) (a := i) (a' := i') e s _ ψ) =
      M.kos e s a (conj S (M.B (ι i')) (M.l (ι i')) s a j ψ) := by
  rw [kos_apply, kos_apply, map_add]
  congr 1
  · exact M.conj_rho S _ s a j ψ
  · rw [← conj_sgnIter hS (M.B (ι i')) (M.l (ι i')) (M.sgn (ι i'))
      (fun _ _ g x => M.sgn_l _ g x)]
    exact M.conj_rho S _ s a j _

theorem mix_kos (hS : SplitClosed S) {a a' : C.Obj} (e : C.Hom a a') (s : ℕ) (b : C.Obj)
    (j : (S b).J) (x : ((M.B a').iter (s + 1)).X (ι ((S b).g j))) :
    mix S (M.B a) s b j (M.kos e (s + 1) _ x) = M.kos e s b (mix S (M.B a') s b j x) := by
  rw [kos_apply, kos_apply, map_add, mix_iterMap S, mix_iterMap S, mix_sgnIter hS]

theorem conj_Ds (i0 : I) (s : ℕ) : ∀ (a : C.Obj) (j : (S a).J)
    (ψ : (((M.restrict ι).B i0).iter s).X ((S a).g j)),
    M.Ds (ι i0) s a (conj S (M.B (ι i0)) (M.l (ι i0)) s a j ψ) =
      conj S (M.B (ι i0)) (M.l (ι i0)) (s + 1) a j ((M.restrict ι).Ds i0 s _ ψ) := by
  induction s with
  | zero =>
    exact fun a j ψ => conj_zero_next S (M.B (ι i0)) (M.l (ι i0)) (M.D0 (ι i0))
      (fun _ _ _ _ => rfl) ((M.restrict ι).D0 i0) (fun _ _ _ _ => rfl)
      (fun _ _ _ g g' x => M.l_l _ g g' x) a j ψ
  | succ s ih => exact conjStep_next S _ (M.Ds (ι i0) s) ((M.restrict ι).Ds i0 s) ih

/-- Extension after restriction, on one generator: `conj ∘ resIter`. -/
def ext0 (i0 : I) (s : ℕ) (a : C.Obj) (j : (S a).J) :
    ((M.B (ι i0)).iter s).X (ι ((S a).g j)) →ₗ[k] ((M.B (ι i0)).iter s).X a :=
  conj S (M.B (ι i0)) (M.l (ι i0)) s a j ∘ₗ resIter (M.B (ι i0)) ι s ((S a).g j)

theorem ext0_succ (i0 : I) (s : ℕ) (a : C.Obj) (j : (S a).J)
    (φ : ((M.B (ι i0)).iter (s + 1)).X (ι ((S a).g j))) :
    M.ext0 S i0 (s + 1) a j φ = tailStep S (M.ext0 S i0 s) a j φ :=
  conjStep_resStep S (conj S (M.B (ι i0)) (M.l (ι i0)) s) (resIter (M.B (ι i0)) ι s) j φ

theorem mix_Ds (i0 : I) (s : ℕ) : ∀ (a : C.Obj) (j : (S a).J)
    (φ : ((M.B (ι i0)).iter (s + 1)).X (ι ((S a).g j))),
    M.Ds (ι i0) s a (mix S (M.B (ι i0)) s a j φ) +
        mix S (M.B (ι i0)) (s + 1) a j (M.Ds (ι i0) (s + 1) _ φ) =
      -M.ext0 S i0 (s + 1) a j φ := by
  induction s with
  | zero =>
    intro a j φ
    rw [ext0_succ]
    exact mixStep_zero S (M.B (ι i0)) (M.l (ι i0)) (M.D0 (ι i0)) (fun _ _ _ _ => rfl) a j φ
  | succ s ih =>
    intro a j φ
    rw [ext0_succ]
    exact mixStep_next S (M.Ds (ι i0) s) (mix S _ s) (M.ext0 S i0 (s + 1)) ih a j φ

/-! ### The extension map and the homotopy -/

/-- Extension of cochains from strings of generators, one column. -/
def extCol (s : ℕ) : (M.restrict ι).Col s →ₗ[k] M.Col s where
  toFun ψ a := ∑ j, iterMap (M.rho ((S a).i j)) s a
    (conj S (M.B (ι ((S a).g j))) (M.l _) s a j (ψ ((S a).g j)))
  map_add' ψ ψ' := by
    funext a
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_add]
    exact congrArg _ (map_add _ _ _)
  map_smul' c ψ := by
    funext a
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul]
    exact congrArg _ (map_smul _ _ _)

theorem extCol_apply (s : ℕ) (ψ : (M.restrict ι).Col s) (a : C.Obj) :
    M.extCol S s ψ a = ∑ j, iterMap (M.rho ((S a).i j)) s a
      (conj S (M.B (ι ((S a).g j))) (M.l _) s a j (ψ ((S a).g j))) := rfl

theorem extCol_δ1 (s : ℕ) (ψ : (M.restrict ι).Col s) :
    M.extCol S (s + 1) ((M.restrict ι).δ1 s ψ) = M.δ1 s (M.extCol S s ψ) := by
  funext a
  change ∑ j, iterMap (M.rho ((S a).i j)) (s + 1) a (conj S (M.B (ι ((S a).g j))) (M.l _) (s + 1)
      a j ((M.restrict ι).Ds _ s _ (ψ ((S a).g j)))) =
    M.Ds a s a (∑ j, iterMap (M.rho ((S a).i j)) s a
      (conj S (M.B (ι ((S a).g j))) (M.l _) s a j (ψ ((S a).g j))))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← conj_Ds, M.Ds_iterMap _ (M.D0_rho _) s]

theorem extCol_δ0 (hS : SplitClosed S) (s : ℕ) (ψ : (M.restrict ι).Col s) :
    M.extCol S (s + 1) ((M.restrict ι).δ0 s ψ) = M.δ0 s (M.extCol S s ψ) := by
  funext a
  have key : ∀ (a' : C.Obj) (f : C.Hom a a'),
      M.extCol S (s + 1) ((M.restrict ι).δ0 s ψ) a a' f =
        M.kos f s a' (M.extCol S s ψ a') := by
    intro a' f
    rw [extCol_apply, Coeff.iter_succ_sum_apply]
    simp only [Coeff.iterMap_succ_apply]
    erw [Finset.sum_congr rfl fun j _ =>
      congrArg (iterMap _ s a') (conj_succ_apply S _ _ s j _ a' f)]
    simp only [(M.restrict ι).δ0_apply, M.conj_kos S hS]
    rw [extCol_apply]
    exact M.sum_kos_arr S hS f s _
  funext a'; ext f : 1
  exact key a' f

/-- **Extension from the generators**, as a map of towers over a dg source. -/
def extendMap (hS : SplitClosed S) : Tower.Map (M.restrict ι).tower M.tower where
  f := M.extCol S
  f_d s ψ := by
    change (M.restrict ι).Col s at ψ
    funext a
    change ∑ j, iterMap (M.rho ((S a).i j)) s a (conj S (M.B (ι ((S a).g j))) (M.l _) s a j
        (dIter (C := C.full ι) (resHom (M.d (ι ((S a).g j)))) s _ (ψ ((S a).g j)))) =
      dIter (M.d a) s a (∑ j, iterMap (M.rho ((S a).i j)) s a
        (conj S (M.B (ι ((S a).g j))) (M.l _) s a j (ψ ((S a).g j))))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conj_dIter hS _ _ _ (fun _ _ g x => M.d_l _ g x), M.dIter_rho_of_dH (hS.i_dH a j)]
  f_δ s ψ := by
    change (M.restrict ι).Col s at ψ
    change M.extCol S (s + 1) ((M.restrict ι).δ0 s ψ + (M.restrict ι).δ1 s ψ) =
      M.δ0 s (M.extCol S s ψ) + M.δ1 s (M.extCol S s ψ)
    rw [map_add, M.extCol_δ0 S hS, extCol_δ1]
  f_deg s t ψ hψ a := sum_mem fun j _ => by
    have := iterMap_deg (M.rho ((S a).i j)) 0
      (fun b t y hy => M.r_deg b _ 0 t (hS.i_deg a j) y hy) s a t _
      (conj_deg hS _ (M.l _) (M.deg _) (fun _ _ g p t hg x hx => M.l_deg _ g p t hg x hx)
        s a j t _ (hψ _))
    rwa [zero_add] at this

/-- The homotopy, one column. -/
def htpyCol (s : ℕ) : M.Col (s + 1) →ₗ[k] M.Col s where
  toFun φ a := ∑ j, iterMap (M.rho ((S a).i j)) s a
    (mix S (M.B (ι ((S a).g j))) s a j (φ (ι ((S a).g j))))
  map_add' φ ψ := by
    funext a
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_add]
    exact congrArg _ (map_add _ _ _)
  map_smul' c φ := by
    funext a
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul]
    exact congrArg _ (map_smul _ _ _)

theorem htpyCol_apply (s : ℕ) (φ : M.Col (s + 1)) (a : C.Obj) :
    M.htpyCol S s φ a = ∑ j, iterMap (M.rho ((S a).i j)) s a
      (mix S (M.B (ι ((S a).g j))) s a j (φ (ι ((S a).g j)))) := rfl

theorem htpyCol_δ1 (s : ℕ) (φ : M.Col (s + 1)) :
    M.δ1 s (M.htpyCol S s φ) + M.htpyCol S (s + 1) (M.δ1 (s + 1) φ) =
      -M.extCol S (s + 1) ((M.restrictMap ι).f (s + 1) φ) := by
  funext a
  change M.Ds a s a (∑ j, iterMap (M.rho ((S a).i j)) s a
      (mix S (M.B (ι ((S a).g j))) s a j (φ (ι ((S a).g j))))) +
    ∑ j, iterMap (M.rho ((S a).i j)) (s + 1) a (mix S (M.B (ι ((S a).g j))) (s + 1) a j
      (M.Ds _ (s + 1) _ (φ (ι ((S a).g j))))) =
    -∑ j, iterMap (M.rho ((S a).i j)) (s + 1) a (M.ext0 S ((S a).g j) (s + 1) a j
      (φ (ι ((S a).g j))))
  rw [map_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [M.Ds_iterMap _ (M.D0_rho _) s, ← map_add, M.mix_Ds S, map_neg]

variable {M} in
theorem htpyCol_δ0 (hS : SplitClosed S) (hu : M.Unital u) (s : ℕ) (φ : M.Col (s + 1)) :
    M.δ0 s (M.htpyCol S s φ) + M.htpyCol S (s + 1) (M.δ0 (s + 1) φ) = φ := by
  funext a
  rw [Pi.add_apply, htpyCol_apply]
  funext a'; ext f : 1
  rw [Coeff.iter_succ_add_apply, Coeff.iter_succ_sum_apply, δ0_apply]
  simp only [Coeff.iterMap_succ_apply, Coeff.mix_succ_apply, δ0_apply, map_sub,
    Finset.sum_sub_distrib, M.kos_p S hS, M.iterMap_rho_rho, M.mix_kos S hS]
  rw [M.iterMap_rho_sum, (S a).sum, iterMap_rho_one hu, M.sum_kos_arr S hS f s, htpyCol_apply]
  abel

variable {M} in
/-- **The homotopy** `δ h + h δ = 1 - E ∘ R` on the tower over a dg source. -/
def htpy (hS : SplitClosed S) (hu : M.Unital u) :
    Tower.Htpy M.tower (fun s => (M.extendMap S hS).f s ∘ₗ (M.restrictMap ι).f s) where
  h := M.htpyCol S
  h_d s φ := by
    change M.Col (s + 1) at φ
    funext a
    change ∑ j, iterMap (M.rho ((S a).i j)) s a (mix S (M.B (ι ((S a).g j))) s a j
        (dIter (M.d (ι ((S a).g j))) (s + 1) _ (φ (ι ((S a).g j))))) =
      dIter (M.d a) s a (∑ j, iterMap (M.rho ((S a).i j)) s a
        (mix S (M.B (ι ((S a).g j))) s a j (φ (ι ((S a).g j)))))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mix_dIter hS, M.dIter_rho_of_dH (hS.i_dH a j)]
  h_deg s t φ hφ a := sum_mem fun j _ => by
    have := iterMap_deg (M.rho ((S a).i j)) 0
      (fun b t y hy => M.r_deg b _ 0 t (hS.i_deg a j) y hy) s a t _
      (mix_deg hS _ (M.deg _) s a j t _ (hφ _))
    rwa [zero_add] at this
  zero φ := by
    change ∀ a, (M.B a).X a at φ
    funext a
    have hk : ∀ j, M.kos ((S a).p j) 0 a (φ a) = M.r a ((S a).p j) (φ a) :=
      fun j => M.kos_p S hS a j 0 a (φ a)
    change ∑ j, M.r a ((S a).i j)
        ((show (M.B (ι ((S a).g j))).X a from M.kos ((S a).p j) 0 a (φ a)) +
        -M.l (ι ((S a).g j)) ((S a).p j) (φ (ι ((S a).g j)))) =
      φ a - ∑ j, M.r a ((S a).i j) (M.l (ι ((S a).g j)) ((S a).p j) (φ (ι ((S a).g j))))
    simp only [hk, map_add, map_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, M.r_r]
    rw [← LinearMap.sum_apply, ← map_sum, (S a).sum, hu.r_one, sub_eq_add_neg]
  succ s φ := by
    change M.Col (s + 1) at φ
    have h0 := htpyCol_δ0 S hS hu s φ
    have h1 := M.htpyCol_δ1 S s φ
    change M.δ s (M.htpyCol S s φ) + M.htpyCol S (s + 1) (M.δ (s + 1) φ) =
      φ - M.extCol S (s + 1) ((M.restrictMap ι).f (s + 1) φ)
    calc M.δ s (M.htpyCol S s φ) + M.htpyCol S (s + 1) (M.δ (s + 1) φ)
        = (M.δ0 s (M.htpyCol S s φ) + M.htpyCol S (s + 1) (M.δ0 (s + 1) φ)) +
            (M.δ1 s (M.htpyCol S s φ) + M.htpyCol S (s + 1) (M.δ1 (s + 1) φ)) := by
          simp only [δ, LinearMap.add_apply, map_add]; abel
      _ = φ + -M.extCol S (s + 1) ((M.restrictMap ι).f (s + 1) φ) := by rw [h0, h1]
      _ = _ := (sub_eq_add_neg _ _).symm

/-! ### Generator reduction in all degrees -/

/-- Closed splittings restrict to the full dg subcategory on the generators. -/
theorem _root_.ExoticS4.Strict.DGLinCat.SplitClosed.restrict {S : ∀ a, Split u ι a}
    (hS : SplitClosed S) :
    SplitClosed (C := C.full ι) (fun i => (S (ι i)).full) :=
  ⟨fun i j => hS.i_dH (ι i) j, fun i j => hS.i_odd (ι i) j, fun i j => hS.i_deg (ι i) j,
    fun i j => hS.p_dH (ι i) j, fun i j => hS.p_odd (ι i) j, fun i j => hS.p_deg (ι i) j⟩

variable {M} in
/-- **Generator reduction over a dg source, uniqueness, in every degree.** A cocycle whose
restriction to the generators is a coboundary there is a coboundary. -/
theorem exists_primitive_of_restrict (hS : SplitClosed S) (hu : M.Unital u) {n : ℤ}
    {φ : M.tower.Tot} (hφ : φ ∈ M.tower.totDeg n) (hD : M.tower.D φ = 0)
    {ψ : (M.restrict ι).tower.Tot} (hψ : ψ ∈ (M.restrict ι).tower.totDeg (n - 1))
    (hR : (M.restrictMap ι).tot φ = (M.restrict ι).tower.D ψ) :
    ∃ χ ∈ M.tower.totDeg (n - 1), M.tower.D χ = φ := by
  obtain ⟨η, hη, e⟩ := (htpy S hS hu).exists_primitive hφ hD
  refine ⟨η + (M.extendMap S hS).tot ψ, add_mem hη ((M.extendMap S hS).tot_mem hψ), ?_⟩
  rw [map_add, e, ← (M.extendMap S hS).tot_D, ← hR]
  funext s
  simp only [Pi.add_apply, Tower.Map.tot_apply, LinearMap.comp_apply, sub_add_cancel]

theorem restrict_extend (hS : SplitClosed S) (s : ℕ) (ψ : (M.restrict ι).Col s) :
    (M.restrictMap ι).f s ((M.extendMap S hS).f s ψ) =
      ((M.restrict ι).extendMap (fun i => (S (ι i)).full) hS.restrict).f s
        (((M.restrict ι).restrictMap id).f s ψ) := by
  funext i0
  change resIter (M.B (ι i0)) ι s i0 (∑ j, iterMap (M.rho ((S (ι i0)).i j)) s (ι i0)
      (conj S (M.B (ι ((S (ι i0)).g j))) (M.l _) s (ι i0) j (ψ ((S (ι i0)).g j)))) =
    ∑ j, iterMap (resHom (M.rho ((S (ι i0)).i j))) s i0
      (conj (fun i => (S (ι i)).full) ((M.B (ι ((S (ι i0)).g j))).res ι)
        (fun {i i'} => M.l (ι ((S (ι i0)).g j)) (b := ι i) (b' := ι i')) s i0 j
        (resIter ((M.B (ι ((S (ι i0)).g j))).res ι) id s _ (ψ ((S (ι i0)).g j))))
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [resIter_iterMap, resIter_conj]

variable {M} in
/-- **Generator reduction over a dg source, existence, in every degree.** Every cocycle over
the generators is, up to a coboundary, the restriction of a cocycle over `C`. -/
theorem exists_cocycle_of_restrict (hS : SplitClosed S) (hu : M.Unital u) {n : ℤ}
    {ψ : (M.restrict ι).tower.Tot} (hψ : ψ ∈ (M.restrict ι).tower.totDeg n)
    (hD : (M.restrict ι).tower.D ψ = 0) :
    ∃ φ ∈ M.tower.totDeg n, M.tower.D φ = 0 ∧
      ∃ χ ∈ (M.restrict ι).tower.totDeg (n - 1),
        (M.restrictMap ι).tot φ = ψ + (M.restrict ι).tower.D χ := by
  obtain ⟨η, hη, e⟩ :=
    (htpy (fun i => (S (ι i)).full) hS.restrict hu.restrict).exists_primitive hψ hD
  refine ⟨(M.extendMap S hS).tot ψ, (M.extendMap S hS).tot_mem hψ, ?_, -η, neg_mem hη, ?_⟩
  · rw [← Tower.Map.tot_D, hD, map_zero]
  · rw [map_neg, e]
    funext s
    simp only [Tower.Map.tot_apply, Pi.add_apply, Pi.neg_apply, LinearMap.comp_apply, neg_sub,
      add_sub_cancel]
    exact M.restrict_extend S hS s (ψ s)

/-- **Generator reduction over a dg source on cohomology**, in every degree: restriction to
the full dg subcategory on split generators with closed splitting arrows of degree `0` is
bijective on cohomology of the tower. -/
theorem restrictMap_cohomology_bijective (hu : M.Unital u) (hS : SplitClosed S) (n : ℤ) :
    Function.Bijective ((M.restrictMap ι).cohomology n) :=
  ⟨Tower.Map.cohomology_injective _ n fun _ hφ hD _ hψ hR =>
      exists_primitive_of_restrict S hS hu hφ hD hψ hR,
    Tower.Map.cohomology_surjective _ n fun _ hψ hD =>
      exists_cocycle_of_restrict S hS hu hψ hD⟩

/-- **Generator reduction over a dg source**, as a linear equivalence of cohomology in every
degree. -/
noncomputable def restrictCohomologyEquiv (hu : M.Unital u) (hS : SplitClosed S) (n : ℤ) :
    M.tower.Cohomology n ≃ₗ[k] (M.restrict ι).tower.Cohomology n :=
  LinearEquiv.ofBijective _ (M.restrictMap_cohomology_bijective S hu hS n)

@[simp] theorem restrictCohomologyEquiv_apply (hu : M.Unital u) (hS : SplitClosed S) (n : ℤ)
    (c : M.tower.Cohomology n) :
    M.restrictCohomologyEquiv S hu hS n c = (M.restrictMap ι).cohomology n c := rfl

end DGCoeff

end ExoticS4.Strict
