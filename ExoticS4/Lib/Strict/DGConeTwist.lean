/-
Twisting cones over a dg source (node K.3m.twist of `PLAN.md`, towards node K.3m of
`blueprint/blueprint-F.md`; paper F, l.1328-1340).
-/
module

public import ExoticS4.Lib.Strict.DGCone
public import Mathlib.Tactic.LinearCombination

/-!
# Cones over a dg source: twisting and perturbation

Node K.3m asks that restricting the tower `DGCoeff.tower` from the full subcategory on `ι` and
a cone `c` of a closed odd arrow `f : ι i₁ → ι i₂` (`DGLinCat.Cone`) to `ι` is bijective on
cohomology. `Lib/Strict/DGCone.lean` gives the horizontal homotopy for the cone splitting; its
maps fail to commute with the vertical differential because `d ix = iy ∘ f` and
`d py = -(f ∘ px)`. This file removes that failure in two steps.

## Twisting

`e = iy ∘ f ∘ px` on the cone (and `0` on the generators) is an odd closed endomorphism of
degree `1` with `e ∘ e = 0` (`DGLinCat.Cone.isTwist`). Twisting the Hom differential by
`ad e = e ∘ - - ε(-) ∘ e` and the coefficient differential by `λ x = e · x - ε x · e` gives a
dg category `DGLinCat.twist` and coefficients `DGCoeff.twist` with the same columns, degrees
and horizontal differential (`DGCoeff.δ_twist`, `DGCoeff.deg_twist`), in which the cone
splitting is closed of degree `0` (`DGLinCat.Cone.splitClosed`). So `DGCoeff.extendMap` and
`DGCoeff.htpy` of `DGGeneratorsMorita` apply to the twisted tower, and on strings of generators
the twist changes nothing (`DGCoeff.twist_restrict_d`).

## Perturbation

The tower over the cone has vertical differential `d = d_tw + L`, with `L = DGCoeff.coneDefect`.
`Tower.Map.cohomology_bijective_of_perturb` is a perturbation lemma on the product
totalization: from the split data `E`, `h`, `R` for `d_tw` it builds the section
`E∞ = ∑ (-h A)^m E` (with `A` the signed `L`) and the homotopy `∑ (-h A)^m h`, which are finite
in each column as soon as the composites `h L h L ⋯` vanish into each column for large length
(`Tower.pertImage`). It needs no side conditions.

## Main results

* `Tower.Map.cohomology_bijective_of_perturb`, `Tower.psum_fix`, `Tower.psum_unique`,
  `Tower.Htpy.tot_eq`;
* `DGLinCat.IsTwist`, `DGLinCat.twist`, `DGCoeff.twist`;
* `DGLinCat.Cone.twistArrow`, `DGLinCat.Cone.isTwist`, `DGLinCat.Cone.splitClosed`;
* `DGCoeff.cone_cohomology_bijective_of_nil`: cone invariance on cohomology in every degree,
  assuming identities of degree `0` and the nilpotency hypothesis above.

## What remains

The nilpotency hypothesis of `DGCoeff.cone_cohomology_bijective_of_nil` is not proved here:
`Tower.pertImage h L N s = ⊥` for `N = s + 2`, with `h = DGCoeff.htpyCol` through the cone
splitting and `L = DGCoeff.coneDefect`. The expected argument: decompose cochains by the label
`x` or `y` of each occurrence of the cone (through `ix px + iy py = 1`); `L` turns one `x`
label into `y`, `h` keeps or forgets labels, so a composite of length `N` into column `s` needs
`N` distinct `y` labels among the `s + 1` positions.
-/

@[expose] public section

namespace ExoticS4.Strict

open Finset Fam Morita

variable {k : Type} [CommRing k] {I : Type}

/-! ### Perturbation on the product totalization -/

namespace Tower

variable (T : Tower k)

/-- A columnwise perturbation of the vertical differential, on the totalization:
`(pert L φ) s = (-1)^s L (φ s)`. -/
def pert (L : ∀ s, T.E s →ₗ[k] T.E s) : T.Tot →ₗ[k] T.Tot where
  toFun φ s := (sign s : k) • L s (φ s)
  map_add' φ ψ := by funext s; simp only [Pi.add_apply, map_add, smul_add]
  map_smul' c φ := by
    funext s
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    exact smul_comm _ _ _

@[simp] theorem pert_apply (L : ∀ s, T.E s →ₗ[k] T.E s) (φ : T.Tot) (s : ℕ) :
    T.pert L φ s = (sign s : k) • L s (φ s) := rfl

/-- A horizontal homotopy `h : E (s + 1) → E s`, on the totalization. -/
def htot (h : ∀ s, T.E (s + 1) →ₗ[k] T.E s) : T.Tot →ₗ[k] T.Tot where
  toFun φ s := h s (φ (s + 1))
  map_add' φ ψ := by funext s; exact map_add (h s) _ _
  map_smul' c φ := by funext s; exact map_smul (h s) c _

@[simp] theorem htot_apply (h : ∀ s, T.E (s + 1) →ₗ[k] T.E s) (φ : T.Tot) (s : ℕ) :
    T.htot h φ s = h s (φ (s + 1)) := rfl

/-- The images in column `s` of the `m`-fold composites `h ∘ L ∘ h ∘ L ∘ ⋯` starting in
column `s + m`. The perturbation series converges on the product totalization when these
vanish for large `m`. -/
def pertImage (h : ∀ s, T.E (s + 1) →ₗ[k] T.E s) (L : ∀ s, T.E s →ₗ[k] T.E s) :
    ℕ → ∀ s, Submodule k (T.E s)
  | 0, _ => ⊤
  | m + 1, s => (pertImage h L m (s + 1)).map (h s ∘ₗ L (s + 1))

variable {T}

/-- The truncated geometric series `∑_{m < N s} B^m` of an endomorphism of the totalization,
truncated in column `s` at `N s`. -/
def psum (B : Module.End k T.Tot) (N : ℕ → ℕ) : T.Tot →ₗ[k] T.Tot where
  toFun X s := ∑ m ∈ range (N s), (B ^ m) X s
  map_add' X Y := by
    funext s
    simp only [map_add, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c X := by
    funext s
    simp only [map_smul, Pi.smul_apply, Finset.smul_sum, RingHom.id_apply]

section Series

variable {B : Module.End k T.Tot} {N : ℕ → ℕ}

theorem End_mul_apply (f g : Module.End k T.Tot) (x : T.Tot) : (f * g) x = f (g x) := rfl

theorem psum_eq_of_le (hN : ∀ s m φ, N s ≤ m → (B ^ m) φ s = 0) (X : T.Tot) {s K : ℕ}
    (hK : N s ≤ K) : psum B N X s = (∑ m ∈ range K, (B ^ m) X) s := by
  rw [Finset.sum_apply]
  refine Finset.sum_subset (Finset.range_subset_range.2 hK) fun m _ hm => ?_
  exact hN s m X (not_lt.mp (by simpa using hm))

/-- The series is a fixed point: `S X = X + B (S X)`, if `B` lowers the column by one and is
nilpotent into each column. -/
theorem psum_fix (hloc : ∀ φ φ' s, φ (s + 1) = φ' (s + 1) → B φ s = B φ' s)
    (hN : ∀ s m φ, N s ≤ m → (B ^ m) φ s = 0) (X : T.Tot) :
    psum B N X = X + B (psum B N X) := by
  funext s
  have h1 : psum B N X (s + 1) = (∑ m ∈ range (N s + N (s + 1) + 1), (B ^ m) X) (s + 1) :=
    psum_eq_of_le hN X (by omega)
  have h3 : B (∑ m ∈ range (N s + N (s + 1) + 1), (B ^ m) X) =
      ∑ m ∈ range (N s + N (s + 1) + 1), (B ^ (m + 1)) X := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pow_succ', End_mul_apply]
  have h4 : ∑ m ∈ range (N s + N (s + 1) + 1 + 1), (B ^ m) X =
      (∑ m ∈ range (N s + N (s + 1) + 1), (B ^ (m + 1)) X) + X := by
    rw [Finset.sum_range_succ', pow_zero]
    rfl
  rw [Pi.add_apply, hloc _ _ s h1, h3, psum_eq_of_le hN X (K := N s + N (s + 1) + 1 + 1)
    (by omega), h4, Pi.add_apply]
  abel

/-- The fixed point is unique: `W = X + B W` forces `W = S X`. -/
theorem psum_unique (hN : ∀ s m φ, N s ≤ m → (B ^ m) φ s = 0) {W X : T.Tot}
    (hW : W = X + B W) : W = psum B N X := by
  have key : ∀ K, W = (∑ m ∈ range K, (B ^ m) X) + (B ^ K) W := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      calc W = (∑ m ∈ range K, (B ^ m) X) + (B ^ K) W := ih
        _ = (∑ m ∈ range K, (B ^ m) X) + (B ^ K) (X + B W) := by rw [← hW]
        _ = _ := by rw [map_add, Finset.sum_range_succ, pow_succ, End_mul_apply, add_assoc]
  funext s
  have e := congrFun (key (N s)) s
  rw [Pi.add_apply, hN s (N s) W le_rfl, add_zero] at e
  rw [e]
  exact (psum_eq_of_le hN X le_rfl).symm

theorem psum_mem {n : ℤ} (hB : ∀ φ ∈ T.totDeg n, B φ ∈ T.totDeg n) {X : T.Tot}
    (hX : X ∈ T.totDeg n) : psum B N X ∈ T.totDeg n := by
  have hpow : ∀ m, (B ^ m) X ∈ T.totDeg n := by
    intro m
    induction m with
    | zero => exact hX
    | succ m ih => rw [pow_succ', End_mul_apply]; exact hB _ ih
  intro s
  change ∑ m ∈ range (N s), (B ^ m) X s ∈ _
  exact sum_mem fun m _ => hpow m s

end Series

variable {T' : Tower k}

/-- **Bijectivity by perturbation.** Let `R : T → T'` be a map of towers, and suppose that
the vertical differential of `T` is the sum of the vertical differential of a second tower on
the same columns and a perturbation `L`, for which `E : T'.Tot → T.Tot` is a chain map and
`h` a horizontal homotopy `δ h + h δ = 1 - E R` commuting with the second vertical differential.
Written with the differential `D` of `T` and `A = pert L`, this says `D E = E D' + A E` and
`D h + h D = 1 - E R + A h + h A`; that the second differential squares to zero says
`D A + A D = A A`. If `R` kills `L`, `R E = 1`, and the composites `h L h L ⋯` vanish into each
column for large length, then `R` is bijective on cohomology. The section is the perturbation
series `E∞ = ∑ (-h A)^m E`, which is finite in each column. -/
theorem Map.cohomology_bijective_of_perturb (R : Map T T') (n : ℤ)
    (L : ∀ s, T.E s →ₗ[k] T.E s) (h : ∀ s, T.E (s + 1) →ₗ[k] T.E s) (E : T'.Tot →ₗ[k] T.Tot)
    (hE : ∀ ψ, T.D (E ψ) = E (T'.D ψ) + T.pert L (E ψ))
    (hH : ∀ φ, T.D (T.htot h φ) + T.htot h (T.D φ) =
      φ - E (R.tot φ) + T.pert L (T.htot h φ) + T.htot h (T.pert L φ))
    (hDA : ∀ φ, T.D (T.pert L φ) + T.pert L (T.D φ) = T.pert L (T.pert L φ))
    (hRL : ∀ s x, R.f s (L s x) = 0) (hRE : ∀ ψ, R.tot (E ψ) = ψ)
    (hnil : ∀ s, ∃ N, T.pertImage h L N s = ⊥)
    (hEdeg : ∀ m, ∀ ψ ∈ T'.totDeg m, E ψ ∈ T.totDeg m)
    (hLdeg : ∀ s t x, x ∈ T.deg s t → L s x ∈ T.deg s (t + 1))
    (hhdeg : ∀ s t x, x ∈ T.deg (s + 1) t → h s x ∈ T.deg s t) :
    Function.Bijective (R.cohomology n) := by
  choose N hN using hnil
  set A := T.pert L with hAdef
  set H := T.htot h with hHdef
  set B : Module.End k T.Tot := -(H ∘ₗ A) with hBdef
  have eB : ∀ Z, B Z = -H (A Z) := fun _ => rfl
  have eBs : ∀ Z s, B Z s = -((sign (s + 1) : k) • h s (L (s + 1) (Z (s + 1)))) := by
    intro Z s
    change -(h s ((sign (s + 1) : k) • L (s + 1) (Z (s + 1)))) = _
    rw [map_smul]
  have hBmem : ∀ m φ s, (B ^ m) φ s ∈ T.pertImage h L m s := by
    intro m
    induction m with
    | zero => intro φ s; exact Submodule.mem_top
    | succ m ih =>
      intro φ s
      rw [pow_succ', End_mul_apply, eBs]
      refine neg_mem (Submodule.smul_mem _ _ ?_)
      exact Submodule.mem_map_of_mem (f := h s ∘ₗ L (s + 1)) (ih φ (s + 1))
  have hB0 : ∀ s m φ, N s ≤ m → (B ^ m) φ s = 0 := by
    intro s m φ hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [pow_add, End_mul_apply]
    have := hBmem (N s) ((B ^ j) φ) s
    rwa [hN s, Submodule.mem_bot] at this
  have hloc : ∀ φ φ' s, φ (s + 1) = φ' (s + 1) → B φ s = B φ' s := by
    intro φ φ' s e
    rw [eBs, eBs, e]
  have fix : ∀ X, psum B N X = X + B (psum B N X) := psum_fix hloc hB0
  have hRA : ∀ φ, R.tot (A φ) = 0 := by
    intro φ
    funext s
    change R.f s ((sign s : k) • L s (φ s)) = 0
    rw [map_smul, hRL, smul_zero]
  have hDHA : ∀ Y, T.D (H (A Y)) = A Y + A (H (A Y)) + H (A (T.D Y)) := by
    intro Y
    have e := hH (A Y)
    rw [hRA, map_zero, sub_zero] at e
    have e3 : H (T.D (A Y)) = H (A (A Y)) - H (A (T.D Y)) := by
      rw [← hDA Y, map_add]; abel
    rw [e3] at e
    linear_combination (norm := module) e
  have hdeg : ∀ m, ∀ φ ∈ T.totDeg m, B φ ∈ T.totDeg m := by
    intro m φ hφ s
    rw [eBs]
    have := hLdeg (s + 1) _ _ (hφ (s + 1))
    have e : m - ((s + 1 : ℕ) : ℤ) + 1 = m - s := by push_cast; ring
    rw [e] at this
    exact neg_mem (Submodule.smul_mem _ _ (hhdeg s _ _ this))
  have hHdeg : ∀ φ ∈ T.totDeg n, H φ ∈ T.totDeg (n - 1) := by
    intro φ hφ s
    have := hhdeg s _ _ (hφ (s + 1))
    have e : n - ((s + 1 : ℕ) : ℤ) = n - 1 - s := by push_cast; ring
    rwa [e] at this
  -- the section commutes with `D`
  have hSE : ∀ ψ, T.D (psum B N (E ψ)) = psum B N (E (T'.D ψ)) := by
    intro ψ
    have hY := fix (E ψ)
    refine psum_unique hB0 ?_
    have e := congrArg T.D hY
    rw [map_add, hE, eB, map_neg, hDHA] at e
    have e4 : E ψ - psum B N (E ψ) - H (A (psum B N (E ψ))) = 0 := by
      rw [eB] at hY
      linear_combination (norm := module) -hY
    have e5 : A (E ψ) - A (psum B N (E ψ)) - A (H (A (psum B N (E ψ)))) = 0 := by
      rw [← map_sub, ← map_sub, e4, map_zero]
    rw [eB]
    linear_combination (norm := module) e + e5
  refine R.cohomology_bijective_of_section n (psum B N ∘ₗ E) (fun ψ => (hSE ψ).symm)
    (fun m ψ hψ => psum_mem (hdeg m) (hEdeg m ψ hψ)) ?_ ?_
  · intro ψ hψ hD
    have hY := fix (E ψ)
    have hDY : T.D (psum B N (E ψ)) = 0 := by rw [hSE, hD, map_zero, map_zero]
    have e := congrArg R.tot (hH (psum B N (E ψ)))
    simp only [map_add, map_sub, hDY, map_zero, hRE, hRA, R.tot_D] at e
    refine ⟨-R.tot (H (psum B N (E ψ))),
      neg_mem (R.tot_mem (hHdeg _ (psum_mem (hdeg n) (hEdeg n ψ hψ)))), ?_⟩
    change R.tot (psum B N (E ψ)) = _
    conv_lhs => rw [hY]
    rw [map_add, eB, map_neg, hRE, map_neg]
    linear_combination (norm := module) e
  · intro φ hφ hD
    refine ⟨psum B N (H φ), psum_mem (hdeg (n - 1)) (hHdeg φ hφ), ?_⟩
    have hη := fix (H φ)
    have hW : T.D (psum B N (H φ)) =
        (φ - E (R.tot φ) - B φ) + B (T.D (psum B N (H φ))) := by
      have e := congrArg T.D hη
      have e1 := hH φ
      rw [hD, map_zero, add_zero] at e1
      rw [map_add, e1, eB, map_neg, hDHA] at e
      have e4 : H φ - psum B N (H φ) - H (A (psum B N (H φ))) = 0 := by
        rw [eB] at hη
        linear_combination (norm := module) -hη
      have e5 : A (H φ) - A (psum B N (H φ)) - A (H (A (psum B N (H φ)))) = 0 := by
        rw [← map_sub, ← map_sub, e4, map_zero]
      rw [eB, eB]
      linear_combination (norm := module) e + e5
    have hW' : φ - psum B N (E (R.tot φ)) =
        (φ - E (R.tot φ) - B φ) + B (φ - psum B N (E (R.tot φ))) := by
      have e := fix (E (R.tot φ))
      rw [map_sub]
      linear_combination (norm := module) -e
    rw [psum_unique hB0 hW, ← psum_unique hB0 hW']
    rfl

end Tower

/-! ### Twisting by a square-zero odd closed endomorphism -/

namespace DGLinCat

variable {C : DGLinCat k}

/-- Twisting data: on every object an odd closed endomorphism of degree `1` with square zero
(a Maurer-Cartan element with `e ∘ e = 0` and `d e = 0`). -/
structure IsTwist (e : ∀ a, C.Hom a a) : Prop where
  odd : ∀ a, C.odd a a (e a) = e a
  deg : ∀ a, e a ∈ C.degH a a 1
  dH : ∀ a, C.dH a a (e a) = 0
  sq : ∀ a, C.comp a a a (e a) (e a) = 0

/-- The graded commutator with `e`: `ad g = e ∘ g - ε g ∘ e`. -/
def ad (e : ∀ a, C.Hom a a) (a b : C.Obj) : C.Hom a b →ₗ[k] C.Hom a b :=
  C.comp a b b (e b) - (C.comp a a b).flip (e a) ∘ₗ C.sgn a b

theorem ad_apply (e : ∀ a, C.Hom a a) {a b : C.Obj} (g : C.Hom a b) :
    ad e a b g = C.comp a b b (e b) g - C.comp a a b (C.sgn a b g) (e a) := rfl

variable {e : ∀ a, C.Hom a a}

theorem IsTwist.sgn_e (he : IsTwist e) (a : C.Obj) : C.sgn a a (e a) = -e a := by
  rw [sgn_apply, he.odd]; module

theorem IsTwist.even_e (he : IsTwist e) (a : C.Obj) : C.even a a (e a) = 0 := by
  rw [even_apply, he.odd, sub_self]

theorem IsTwist.e_e_comp (he : IsTwist e) {a b : C.Obj} (g : C.Hom a b) :
    C.comp a b b (e b) (C.comp a b b (e b) g) = 0 := by
  rw [← C.assoc, he.sq, map_zero, LinearMap.zero_apply]

/-- The Leibniz rule for `ad`. -/
theorem ad_comp {a b c : C.Obj} (g : C.Hom b c) (f : C.Hom a b) :
    ad e a c (C.comp a b c g f) =
      C.comp a b c (ad e b c g) f + C.comp a b c (C.sgn b c g) (ad e a b f) := by
  simp only [ad_apply, map_sub, LinearMap.sub_apply, C.sgn_comp, C.assoc]
  abel

theorem IsTwist.ad_ad (he : IsTwist e) {a b : C.Obj} (g : C.Hom a b) :
    ad e a b (ad e a b g) = 0 := by
  simp only [ad_apply, map_sub, C.sgn_comp, sgn_sgn, he.sgn_e, map_neg,
    LinearMap.neg_apply, C.assoc, he.e_e_comp, he.sq, map_zero]
  abel

theorem IsTwist.dH_ad (he : IsTwist e) {a b : C.Obj} (g : C.Hom a b) :
    C.dH a b (ad e a b g) = -ad e a b (C.dH a b g) := by
  simp only [ad_apply, map_sub, C.dH_comp', he.dH, he.sgn_e, C.dH_sgn, map_zero,
    LinearMap.zero_apply, map_neg, LinearMap.neg_apply, zero_add, add_zero]
  abel

theorem IsTwist.odd_ad (he : IsTwist e) {a b : C.Obj} (g : C.Hom a b) :
    C.odd a b (ad e a b g) = ad e a b (C.even a b g) := by
  simp only [ad_apply, map_sub, C.odd_comp', he.odd, he.even_e, odd_sgn, even_sgn, sgn_even,
    map_zero, LinearMap.zero_apply, map_neg, add_zero, zero_add]

theorem IsTwist.ad_deg (he : IsTwist e) {a b : C.Obj} {p : ℤ} {g : C.Hom a b}
    (hg : g ∈ C.degH a b p) : ad e a b g ∈ C.degH a b (p + 1) := by
  have h1 := C.comp_deg a b b p 1 (e b) (he.deg b) g hg
  rw [add_comm] at h1
  exact sub_mem h1 (C.comp_deg a a b 1 p _ (sgn_deg hg) (e a) (he.deg a))

variable (C) in
/-- **The twisted dg category**: the same graded category with the differential `d - ad e`. -/
abbrev twist (e : ∀ a, C.Hom a a) (he : IsTwist e) : DGLinCat k where
  toLinCat := C.toLinCat
  dH a b := C.dH a b - ad e a b
  odd := C.odd
  degH := C.degH
  dH_dH a b f := by
    change C.dH a b (C.dH a b f - ad e a b f) - ad e a b (C.dH a b f - ad e a b f) = 0
    rw [map_sub, map_sub, C.dH_dH, he.dH_ad, he.ad_ad]
    abel
  odd_odd := C.odd_odd
  odd_dH a b f := by
    change C.odd a b (C.dH a b f - ad e a b f) =
      C.dH a b (f - C.odd a b f) - ad e a b (f - C.odd a b f)
    rw [map_sub, C.odd_dH, he.odd_ad, even_apply]
  odd_comp := C.odd_comp
  dH_comp a b c g f := by
    change C.dH a c (C.comp a b c g f) - ad e a c (C.comp a b c g f) =
      C.comp a b c (C.dH b c g - ad e b c g) f +
        C.comp a b c (C.sgn b c g) (C.dH a b f - ad e a b f)
    rw [C.dH_comp', ad_comp]
    simp only [map_sub, LinearMap.sub_apply]
    abel
  dH_deg a b p f hf := sub_mem (C.dH_deg a b p f hf) (he.ad_deg hf)
  odd_deg := C.odd_deg
  comp_deg := C.comp_deg

theorem twist_dH_apply (he : IsTwist e) {a b : C.Obj} (g : C.Hom a b) :
    (C.twist e he).dH a b g = C.dH a b g - ad e a b g := rfl

/-- Identities are closed. -/
theorem dH_one (u : C.toLinCat.Units) (a : C.Obj) : C.dH a a (u.one a) = 0 := by
  have h := C.dH_comp' (u.one a) (u.one a)
  rw [u.one_comp, u.comp_one, sgn_of_odd_eq (odd_one u a), u.one_comp] at h
  exact left_eq_add.mp h

end DGLinCat

namespace DGCoeff

open DGLinCat

variable {C : DGLinCat k} (M : DGCoeff C) {e : ∀ a, C.Hom a a}

/-- The action of a twisting element on values: `λ x = e · x - ε x · e`. -/
def lam (e : ∀ a, C.Hom a a) (a : C.Obj) : Fam.Hom (M.B a) (M.B a) := fun b =>
  M.l a (e b) - M.r b (e a) ∘ₗ M.sgn a b

theorem lam_apply (e : ∀ a, C.Hom a a) {a b : C.Obj} (x : (M.B a).X b) :
    M.lam e a b x = M.l a (e b) x - M.r b (e a) (M.sgn a b x) := rfl

variable {M}

theorem lam_l (a : C.Obj) {b b' : C.Obj} (g : C.Hom b b') (x : (M.B a).X b) :
    M.lam e a b' (M.l a g x) = M.l a (ad e b b' g) x + M.l a (C.sgn b b' g) (M.lam e a b x) := by
  simp only [lam_apply, ad_apply, M.l_l, M.sgn_l, map_sub, LinearMap.sub_apply, M.l_r]
  abel

theorem lam_r {a a' : C.Obj} (b : C.Obj) (f : C.Hom a a')
    (x : (M.B a').X b) :
    M.lam e a b (M.r b f x) = M.r b f (M.lam e a' b x) + M.r b (ad e a a' f) (M.sgn a' b x) := by
  simp only [lam_apply, ad_apply, M.r_r, M.sgn_r, map_sub, LinearMap.sub_apply, M.l_r]
  abel

theorem lam_sgn (he : IsTwist e) (a b : C.Obj) (x : (M.B a).X b) :
    M.lam e a b (M.sgn a b x) = -M.sgn a b (M.lam e a b x) := by
  simp only [lam_apply, map_sub, M.sgn_l, M.sgn_r, he.sgn_e, M.sgn_sgn, map_neg,
    LinearMap.neg_apply]
  abel

theorem d_lam (he : IsTwist e) (a b : C.Obj) (x : (M.B a).X b) :
    M.d a b (M.lam e a b x) = -M.lam e a b (M.d a b x) := by
  simp only [lam_apply, map_sub, M.d_l, M.d_r, he.dH, he.sgn_e, M.d_sgn, M.sgn_sgn, map_zero,
    map_neg, LinearMap.zero_apply, LinearMap.neg_apply, zero_add, add_zero]
  abel

theorem lam_lam (he : IsTwist e) (a b : C.Obj) (x : (M.B a).X b) :
    M.lam e a b (M.lam e a b x) = 0 := by
  simp only [lam_apply, map_sub, M.l_l, M.sgn_l, M.sgn_r, he.sgn_e, M.sgn_sgn, map_neg,
    LinearMap.neg_apply, M.r_r, M.l_r, he.sq, map_zero, LinearMap.zero_apply]
  abel

theorem lam_deg (he : IsTwist e) (a b : C.Obj) (t : ℤ) (x : (M.B a).X b)
    (hx : x ∈ M.deg a b t) : M.lam e a b x ∈ M.deg a b (t + 1) := by
  have h1 := M.l_deg a (e b) 1 t (he.deg b) x hx
  have h2 := M.r_deg b (e a) 1 t (he.deg a) _ (M.sgn_deg a b t x hx)
  rw [add_comm] at h1 h2
  exact sub_mem h1 h2

variable (M) in
/-- **The twisted coefficients**: the same bimodule over the twisted category, with the
differential `d - λ`. -/
abbrev twist (e : ∀ a, C.Hom a a) (he : IsTwist e) : DGCoeff (C.twist e he) where
  B := M.B
  l := M.l
  r := M.r
  d a := fun b => M.d a b - M.lam e a b
  sgn := M.sgn
  deg := M.deg
  l_l := M.l_l
  r_r := M.r_r
  l_r := M.l_r
  d_d a b x := by
    change (M.d a b - M.lam e a b) (M.d a b x - M.lam e a b x) = 0
    rw [LinearMap.sub_apply, map_sub, map_sub, M.d_d, d_lam he, lam_lam he]
    abel
  sgn_sgn := M.sgn_sgn
  d_sgn a b x := by
    change M.d a b (M.sgn a b x) - M.lam e a b (M.sgn a b x) =
      -M.sgn a b (M.d a b x - M.lam e a b x)
    rw [M.d_sgn, lam_sgn he, map_sub]
    abel
  sgn_l := M.sgn_l
  sgn_r := M.sgn_r
  d_l a {b b'} g x := by
    change M.d a b' (M.l a g x) - M.lam e a b' (M.l a g x) =
      M.l a (C.dH b b' g - ad e b b' g) x + M.l a (C.sgn b b' g) (M.d a b x - M.lam e a b x)
    rw [M.d_l, lam_l]
    simp only [map_sub, LinearMap.sub_apply]
    abel
  d_r {a a'} b f x := by
    change M.d a b (M.r b f x) - M.lam e a b (M.r b f x) =
      M.r b f (M.d a' b x - M.lam e a' b x) + M.r b (C.dH a a' f - ad e a a' f) (M.sgn a' b x)
    rw [M.d_r, lam_r]
    simp only [map_sub, LinearMap.sub_apply]
    abel
  d_deg a b t x hx := sub_mem (M.d_deg a b t x hx) (lam_deg he a b t x hx)
  sgn_deg := M.sgn_deg
  l_deg := M.l_deg
  r_deg := M.r_deg

theorem Unital.twist {u : C.toLinCat.Units} (hu : M.Unital u) (he : IsTwist e) :
    (M.twist e he).Unital u :=
  ⟨hu.l_one, hu.r_one⟩

end DGCoeff

/-! ### The twisted tower has the columns, degrees and horizontal differential of the tower -/

namespace DGLinCat

variable {C : DGLinCat k} {e : ∀ a, C.Hom a a}

theorem sgnIter_twist (he : IsTwist e) {W : Fam C.toLinCat} (ε : Fam.Hom W W) :
    ∀ s, sgnIter (C := C.twist e he) ε s = sgnIter (C := C) ε s
  | 0 => rfl
  | s + 1 => by
    change cofreeSgn (C := C.twist e he) (sgnIter (C := C.twist e he) ε s) =
      cofreeSgn (C := C) (sgnIter (C := C) ε s)
    rw [sgnIter_twist he ε s]
    rfl

theorem iterDeg_twist (he : IsTwist e) {W : Fam C.toLinCat} (D : ∀ a, ℤ → Submodule k (W.X a)) :
    ∀ s, iterDeg (C := C.twist e he) D s = iterDeg (C := C) D s
  | 0 => rfl
  | s + 1 => by
    change cofreeDeg (C := C.twist e he) (iterDeg (C := C.twist e he) D s) =
      cofreeDeg (C := C) (iterDeg (C := C) D s)
    rw [iterDeg_twist he D s]
    rfl

theorem mem_iterDeg_twist (he : IsTwist e) {W : Fam C.toLinCat}
    (D : ∀ a, ℤ → Submodule k (W.X a)) (s : ℕ) (a : C.Obj) (t : ℤ) (x : (W.iter s).X a) :
    x ∈ iterDeg (C := C.twist e he) D s a t ↔ x ∈ iterDeg (C := C) D s a t := by
  rw [iterDeg_twist]

end DGLinCat

namespace DGCoeff

open DGLinCat

variable {C : DGLinCat k} (M : DGCoeff C) {e : ∀ a, C.Hom a a} (he : IsTwist e)

theorem Ds_twist (a : C.Obj) : ∀ s, (M.twist e he).Ds a s = M.Ds a s
  | 0 => rfl
  | s + 1 => by
    change next ((M.twist e he).Ds a s) = next (M.Ds a s)
    rw [Ds_twist a s]

theorem kos_twist {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (b : C.Obj) :
    (M.twist e he).kos f s b = M.kos f s b := by
  change iterMap (M.rho (C.even a a' f)) s b +
      iterMap (M.rho (C.odd a a' f)) s b ∘ₗ sgnIter (C := C.twist e he) (M.sgn a') s b = _
  rw [sgnIter_twist]
  rfl

/-- The twisted tower has the horizontal differential of the tower. -/
theorem δ_twist (s : ℕ) (φ : M.Col s) : (M.twist e he).δ s φ = M.δ s φ := by
  change (M.twist e he).δ0 s φ + (M.twist e he).δ1 s φ = M.δ0 s φ + M.δ1 s φ
  congr 1
  · funext a a'; ext f : 1
    change (M.twist e he).kos f s a' (φ a') = M.kos f s a' (φ a')
    rw [kos_twist]
  · funext a
    change (M.twist e he).Ds a s a (φ a) = M.Ds a s a (φ a)
    rw [Ds_twist]

/-- The twisted tower has the degrees of the tower. -/
theorem deg_twist (s : ℕ) (t : ℤ) : (M.twist e he).tower.deg s t = M.tower.deg s t := by
  ext φ
  exact forall_congr' fun a => mem_iterDeg_twist he (M.deg a) s a t (φ a)

end DGCoeff

namespace Tower

variable {T : Tower k}

/-- A columnwise homotopy is a homotopy on the totalization:
`D h + h D = 1 - G` for every element, not only for cocycles. -/
theorem Htpy.tot_eq {G : ∀ s, T.E s →ₗ[k] T.E s} (Hh : Htpy T G) (φ : T.Tot) :
    T.D (T.htot Hh.h φ) + T.htot Hh.h (T.D φ) = φ - fun s => G s (φ s) := by
  funext s
  rcases s with _ | s
  · simp only [Pi.add_apply, Pi.sub_apply, D_zero, htot_apply, D_succ, map_add, map_smul,
      Hh.h_d, Hh.zero]
    rw [sign_succ]
    simp only [sign, pow_zero, neg_smul, one_smul]
    abel
  · simp only [Pi.add_apply, Pi.sub_apply, D_succ, htot_apply, map_add, map_smul, Hh.h_d]
    rw [sign_succ (s + 1)]
    linear_combination (norm := module) Hh.succ s (φ (s + 1))

end Tower

/-! ### The cone becomes split after twisting -/

namespace DGLinCat

namespace Cone

variable {C : DGLinCat k} {u : C.toLinCat.Units} {ι : I → C.Obj} {c : C.Obj} {i₁ i₂ : I}
  (H : C.Cone u (ι i₁) (ι i₂) c)

/-- The twisting element of a cone: `iy ∘ f ∘ px` on the cone, `0` on the generators. -/
def twistArrow : ∀ o, (C.full (obj c ι)).Hom o o
  | none => C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px)
  | some _ => 0

theorem twistArrow_none_odd :
    C.odd c c (C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px)) =
      C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px) := by
  rw [odd_comp_left H.iy_odd, odd_comp_right _ H.px_odd, H.f_odd]

theorem twistArrow_none_deg :
    C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px) ∈ C.degH c c 1 := by
  have h1 := C.comp_deg c (ι i₁) (ι i₂) 0 1 H.f H.f_deg H.px H.px_deg
  have h2 := C.comp_deg c (ι i₂) c (1 + 0) 0 H.iy H.iy_deg _ h1
  simpa using h2

theorem twistArrow_none_dH :
    C.dH c c (C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px)) = 0 := by
  rw [C.dH_comp', H.iy_dH, C.dH_comp', H.f_dH, H.px_dH]
  simp

theorem twistArrow_none_sq :
    C.comp c c c (C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px))
      (C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px)) = 0 := by
  simp only [C.assoc]
  rw [← C.assoc _ H.iy H.px, H.px_iy]
  simp

/-- The twisting element of a cone is a square-zero odd closed endomorphism of degree `1`. -/
theorem isTwist : IsTwist (C := C.full (obj c ι)) H.twistArrow where
  odd o := by
    cases o
    · exact H.twistArrow_none_odd
    · exact map_zero _
  deg o := by
    cases o
    · exact H.twistArrow_none_deg
    · exact zero_mem _
  dH o := by
    cases o
    · exact H.twistArrow_none_dH
    · exact map_zero _
  sq o := by
    cases o
    · exact H.twistArrow_none_sq
    · change C.comp _ _ _ 0 0 = 0
      rw [map_zero]

/-- **After twisting, the cone splitting is closed.** Over the full subcategory on `ι` and the
cone, twisted by `iy ∘ f ∘ px`, the splitting arrows of the cone are closed of degree `0`: the
twist cancels `d ix = iy ∘ f` and `d py = -(f ∘ px)`. This needs identities of degree `0`. -/
theorem splitClosed (hone : ∀ a, u.one a ∈ C.degH a a 0) :
    SplitClosed (C := (C.full (obj c ι)).twist H.twistArrow H.isTwist) H.splitOption where
  i_dH o j := by
    cases o with
    | none =>
      cases j
      · change C.dH c (ι i₂) H.py - (C.comp c (ι i₂) (ι i₂) 0 H.py -
          C.comp c c (ι i₂) (C.sgn c (ι i₂) H.py)
            (C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px))) = 0
        rw [H.py_dH, sgn_of_odd_eq H.py_odd, ← C.assoc _ H.iy H.py, H.py_iy, u.one_comp]
        simp
      · change C.dH c (ι i₁) H.px - (C.comp c (ι i₁) (ι i₁) 0 H.px -
          C.comp c c (ι i₁) (C.sgn c (ι i₁) H.px)
            (C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px))) = 0
        rw [H.px_dH, sgn_of_odd_eq H.px_odd, ← C.assoc _ H.iy H.px, H.px_iy]
        simp
    | some i =>
      change C.dH (ι i) (ι i) (u.one (ι i)) - (C.comp (ι i) (ι i) (ι i) 0 (u.one (ι i)) -
        C.comp (ι i) (ι i) (ι i) (C.sgn (ι i) (ι i) (u.one (ι i))) 0) = 0
      rw [dH_one]
      simp
  i_odd := H.splitOption_even.i_odd
  i_deg o j := by
    cases o with
    | none =>
      cases j
      · exact H.py_deg
      · exact H.px_deg
    | some i => exact hone _
  p_dH o j := by
    cases o with
    | none =>
      cases j
      · change C.dH (ι i₂) c H.iy - (C.comp (ι i₂) c c
          (C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px)) H.iy -
          C.comp (ι i₂) (ι i₂) c (C.sgn (ι i₂) c H.iy) 0) = 0
        simp only [C.assoc, H.px_iy, H.iy_dH, map_zero, sub_self]
      · change C.dH (ι i₁) c H.ix - (C.comp (ι i₁) c c
          (C.comp c (ι i₂) c H.iy (C.comp c (ι i₁) (ι i₂) H.f H.px)) H.ix -
          C.comp (ι i₁) (ι i₁) c (C.sgn (ι i₁) c H.ix) 0) = 0
        simp only [C.assoc, H.px_ix, u.comp_one, H.ix_dH, map_zero, sub_zero, sub_self]
    | some i =>
      change C.dH (ι i) (ι i) (u.one (ι i)) - (C.comp (ι i) (ι i) (ι i) 0 (u.one (ι i)) -
        C.comp (ι i) (ι i) (ι i) (C.sgn (ι i) (ι i) (u.one (ι i))) 0) = 0
      rw [dH_one]
      simp
  p_odd := H.splitOption_even.p_odd
  p_deg o j := by
    cases o with
    | none =>
      cases j
      · exact H.iy_deg
      · exact H.ix_deg
    | some i => exact hone _

end Cone

/-- A twist that vanishes everywhere does not change the iterated Hom differential. -/
theorem dIter_twist_of_zero {C : DGLinCat k} {e : ∀ a, C.Hom a a} (he : IsTwist e)
    (he0 : ∀ a, e a = 0) {W : Fam C.toLinCat} (d d' : Fam.Hom W W)
    (hd : ∀ a x, d a x = d' a x) :
    ∀ s a x, dIter (C := C.twist e he) d s a x = dIter d' s a x
  | 0 => hd
  | s + 1 => fun a x => by
    funext a'; ext f : 1
    have e1 : (C.twist e he).dH a a' f = C.dH a a' f := by
      rw [twist_dH_apply, ad_apply, he0, he0]
      simp
    rw [dIter_succ_apply, dIter_succ_apply, dIter_twist_of_zero he he0 d d' hd s, e1]
    rfl

end DGLinCat

/-! ### Cone invariance from the nilpotency of the perturbation -/

namespace DGCoeff

open DGLinCat

variable {C : DGLinCat k} {u : C.toLinCat.Units} {ι : I → C.Obj} {c : C.Obj} {i₁ i₂ : I}

/-- The vertical differential of the tower twisted by `iy ∘ f ∘ px`, on the columns of the
tower over the full subcategory on `ι` and the cone. -/
def coneTwistD (M : DGCoeff C) (H : C.Cone u (ι i₁) (ι i₂) c) (s : ℕ) :
    (M.restrict (Cone.obj c ι)).tower.E s →ₗ[k] (M.restrict (Cone.obj c ι)).tower.E s :=
  ((M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist).tower.d s

/-- The **vertical defect** of a cone: the vertical differential of the tower over the full
subcategory on `ι` and the cone, minus that of the tower twisted by `iy ∘ f ∘ px`. It inserts
the twisting element once, into one argument or into the value. -/
def coneDefect (M : DGCoeff C) (H : C.Cone u (ι i₁) (ι i₂) c) (s : ℕ) :
    (M.restrict (Cone.obj c ι)).tower.E s →ₗ[k] (M.restrict (Cone.obj c ι)).tower.E s :=
  (M.restrict (Cone.obj c ι)).tower.d s - M.coneTwistD H s

/-- The total differential of the twisted tower, on the totalization of the untwisted one. -/
def coneTwistTotD (M : DGCoeff C) (H : C.Cone u (ι i₁) (ι i₂) c) :
    (M.restrict (Cone.obj c ι)).tower.Tot →ₗ[k] (M.restrict (Cone.obj c ι)).tower.Tot :=
  ((M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist).tower.D

theorem coneTwistTotD_apply (M : DGCoeff C) (H : C.Cone u (ι i₁) (ι i₂) c)
    (φ : (M.restrict (Cone.obj c ι)).tower.Tot) (s : ℕ) :
    M.coneTwistTotD H φ s = (Tower.sign s : k) • M.coneTwistD H s (φ s) +
      (M.restrict (Cone.obj c ι)).tower.prev φ s := by
  rcases s with _ | s
  · rfl
  · exact congrArg₂ (· + ·) rfl (δ_twist _ H.isTwist s (φ s))

variable {M : DGCoeff C}

/-- On strings of generators the twist does nothing: the twisted and untwisted towers
restricted to `ι` have the same vertical differential. -/
theorem twist_restrict_d (H : C.Cone u (ι i₁) (ι i₂) c) (s : ℕ)
    (ψ : ((M.restrict (Cone.obj c ι)).restrict some).Col s) :
    (((M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist).restrict some).tower.d s ψ =
      ((M.restrict (Cone.obj c ι)).restrict some).tower.d s ψ := by
  have he' : IsTwist (C := (C.full (Cone.obj c ι)).full some) fun i => H.twistArrow (some i) :=
    ⟨fun i => H.isTwist.odd (some i), fun i => H.isTwist.deg (some i),
      fun i => H.isTwist.dH (some i), fun i => H.isTwist.sq (some i)⟩
  funext i
  exact dIter_twist_of_zero (C := (C.full (Cone.obj c ι)).full some) he' (fun _ => rfl) _ _
    (fun i' x => by
      change (M.restrict (Cone.obj c ι)).d (some i) (some i') x -
          (M.restrict (Cone.obj c ι)).lam H.twistArrow (some i) (some i') x =
        (M.restrict (Cone.obj c ι)).d (some i) (some i') x
      rw [lam_apply]
      change _ - (M.l (ι i) (0 : C.Hom (ι i') (ι i')) x - M.r (ι i') (0 : C.Hom (ι i) (ι i)) _) = _
      simp only [map_zero]
      change _ - ((0 : (M.B (ι i)).X (ι i')) - 0) = _
      rw [sub_self]
      exact sub_zero _) s i (ψ i)

theorem isTwist_restrict (H : C.Cone u (ι i₁) (ι i₂) c) :
    IsTwist (C := (C.full (Cone.obj c ι)).full some) fun i => H.twistArrow (some i) :=
  ⟨fun i => H.isTwist.odd (some i), fun i => H.isTwist.deg (some i),
    fun i => H.isTwist.dH (some i), fun i => H.isTwist.sq (some i)⟩

theorem twist_restrict_deg (H : C.Cone u (ι i₁) (ι i₂) c) (s : ℕ) (t : ℤ) :
    (((M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist).restrict some).tower.deg s t =
      ((M.restrict (Cone.obj c ι)).restrict some).tower.deg s t :=
  deg_twist ((M.restrict (Cone.obj c ι)).restrict some) (isTwist_restrict H) s t

theorem twist_restrict_δ (H : C.Cone u (ι i₁) (ι i₂) c) (s : ℕ)
    (ψ : ((M.restrict (Cone.obj c ι)).restrict some).Col s) :
    (((M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist).restrict some).tower.δ s ψ =
      ((M.restrict (Cone.obj c ι)).restrict some).tower.δ s ψ :=
  δ_twist ((M.restrict (Cone.obj c ι)).restrict some) (isTwist_restrict H) s ψ

end DGCoeff

namespace DGCoeff

open DGLinCat

variable {C : DGLinCat k} {M : DGCoeff C} {u : C.toLinCat.Units} {ι : I → C.Obj} {c : C.Obj}
  {i₁ i₂ : I}

theorem D_eq_coneTwistTotD (H : C.Cone u (ι i₁) (ι i₂) c)
    (φ : (M.restrict (Cone.obj c ι)).tower.Tot) :
    (M.restrict (Cone.obj c ι)).tower.D φ =
      M.coneTwistTotD H φ + (M.restrict (Cone.obj c ι)).tower.pert (M.coneDefect H) φ := by
  funext s
  have e : (M.restrict (Cone.obj c ι)).tower.D φ s =
      (Tower.sign s : k) • (M.restrict (Cone.obj c ι)).tower.d s (φ s) +
        (M.restrict (Cone.obj c ι)).tower.prev φ s := rfl
  rw [Pi.add_apply, e, coneTwistTotD_apply, Tower.pert_apply, coneDefect, LinearMap.sub_apply,
    smul_sub]
  abel

theorem coneTwistTotD_D (H : C.Cone u (ι i₁) (ι i₂) c)
    (φ : (M.restrict (Cone.obj c ι)).tower.Tot) :
    M.coneTwistTotD H (M.coneTwistTotD H φ) = 0 :=
  ((M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist).tower.D_D φ

/-- The extension through the closed (twisted) cone splitting, on totalizations. -/
def coneExt (H : C.Cone u (ι i₁) (ι i₂) c) (hone : ∀ a, u.one a ∈ C.degH a a 0) :
    ((M.restrict (Cone.obj c ι)).restrict some).tower.Tot →ₗ[k]
      (M.restrict (Cone.obj c ι)).tower.Tot :=
  (((M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist).extendMap H.splitOption
    (H.splitClosed hone)).tot

theorem coneExt_D (H : C.Cone u (ι i₁) (ι i₂) c) (hone : ∀ a, u.one a ∈ C.degH a a 0)
    (ψ : ((M.restrict (Cone.obj c ι)).restrict some).tower.Tot) :
    M.coneTwistTotD H (coneExt H hone ψ) =
      coneExt H hone (((M.restrict (Cone.obj c ι)).restrict some).tower.D ψ) := by
  have e := ((((M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist).extendMap
    H.splitOption (H.splitClosed hone)).tot_D ψ).symm
  refine e.trans (congrArg _ ?_)
  funext s
  rcases s with _ | s
  · exact (Tower.D_zero _ _).trans ((twist_restrict_d H 0 (ψ 0)).trans (Tower.D_zero _ _).symm)
  · have e1 := twist_restrict_d H (s + 1) (ψ (s + 1))
    have e2 := twist_restrict_δ H s (ψ s)
    change (Tower.sign (s + 1) : k) • (((M.restrict (Cone.obj c ι)).twist H.twistArrow
        H.isTwist).restrict some).tower.d (s + 1) (ψ (s + 1)) +
        (((M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist).restrict some).tower.δ s
          (ψ s) =
      (Tower.sign (s + 1) : k) • ((M.restrict (Cone.obj c ι)).restrict some).tower.d (s + 1)
        (ψ (s + 1)) + ((M.restrict (Cone.obj c ι)).restrict some).tower.δ s (ψ s)
    rw [e1, e2]
    rfl

theorem coneHtpy_tot (H : C.Cone u (ι i₁) (ι i₂) c) (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0) (φ : (M.restrict (Cone.obj c ι)).tower.Tot) :
    M.coneTwistTotD H ((M.restrict (Cone.obj c ι)).tower.htot
        ((M.restrict (Cone.obj c ι)).htpyCol H.splitOption) φ) +
      (M.restrict (Cone.obj c ι)).tower.htot
        ((M.restrict (Cone.obj c ι)).htpyCol H.splitOption) (M.coneTwistTotD H φ) =
      φ - coneExt H hone (((M.restrict (Cone.obj c ι)).restrictMap some).tot φ) :=
  (htpy (M := (M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist) H.splitOption
    (H.splitClosed hone) ((Unital.restrict hu).twist H.isTwist)).tot_eq φ

/-- **Cone invariance, given nilpotency of the perturbation.** Restriction from the full
subcategory on `ι` and a cone `c` of `f : ι i₁ → ι i₂` to `ι` is bijective on cohomology of the
tower in every degree, provided identities have degree `0` and the composites
`h ∘ L ∘ h ∘ L ∘ ⋯` of the horizontal homotopy `h` through the cone splitting and the vertical
defect `L` (`DGCoeff.coneDefect`) vanish into each column for large length.

The proof twists the tower by `iy ∘ f ∘ px` (`DGCoeff.twist`), where the cone splitting is closed
(`DGLinCat.Cone.splitClosed`), so that `DGCoeff.extendMap` and `DGCoeff.htpy` apply; the
vertical defect is then removed by `Tower.Map.cohomology_bijective_of_perturb`. -/
theorem cone_cohomology_bijective_of_nil (H : C.Cone u (ι i₁) (ι i₂) c) (hu : M.Unital u)
    (hone : ∀ a, u.one a ∈ C.degH a a 0)
    (hnil : ∀ s, ∃ N, (M.restrict (Cone.obj c ι)).tower.pertImage
      ((M.restrict (Cone.obj c ι)).htpyCol H.splitOption) (M.coneDefect H) N s = ⊥)
    (n : ℤ) :
    Function.Bijective (((M.restrict (Cone.obj c ι)).restrictMap some).cohomology n) := by
  refine Tower.Map.cohomology_bijective_of_perturb ((M.restrict (Cone.obj c ι)).restrictMap some)
    n (M.coneDefect H) ((M.restrict (Cone.obj c ι)).htpyCol H.splitOption) (coneExt H hone)
    ?_ ?_ ?_ ?_ ?_ hnil ?_ ?_ ?_
  · intro ψ
    rw [D_eq_coneTwistTotD H, coneExt_D]
  · intro φ
    have key := coneHtpy_tot H hu hone φ
    rw [D_eq_coneTwistTotD H, D_eq_coneTwistTotD H φ, map_add]
    linear_combination (norm := module) key
  · intro φ
    have e1 := coneTwistTotD_D H φ
    have hDs' : ∀ X, M.coneTwistTotD H X = (M.restrict (Cone.obj c ι)).tower.D X -
        (M.restrict (Cone.obj c ι)).tower.pert (M.coneDefect H) X := fun X => by
      rw [D_eq_coneTwistTotD H X]; abel
    rw [hDs', hDs', map_sub, map_sub, Tower.D_D] at e1
    linear_combination (norm := module) -e1
  · intro s x
    rw [coneDefect, LinearMap.sub_apply, map_sub,
      ((M.restrict (Cone.obj c ι)).restrictMap some).f_d]
    have e := (((M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist).restrictMap some).f_d
      s x
    have e' : ((M.restrict (Cone.obj c ι)).restrictMap some).f s (M.coneTwistD H s x) =
        ((M.restrict (Cone.obj c ι)).restrict some).tower.d s
          (((M.restrict (Cone.obj c ι)).restrictMap some).f s x) :=
      e.trans (twist_restrict_d H s _)
    rw [e', sub_self]
  · intro ψ
    funext s
    exact restrict_extCol_cone H hu s (ψ s)
  · intro m ψ hψ s
    have hψ' : ψ ∈ (((M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist).restrict
        some).tower.totDeg m := fun s => by rw [twist_restrict_deg]; exact hψ s
    have := (((M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist).extendMap
      H.splitOption (H.splitClosed hone)).tot_mem hψ' s
    rwa [deg_twist] at this
  · intro s t x hx
    have h2 := ((M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist).tower.d_deg s t x
      (by rwa [deg_twist])
    rw [deg_twist] at h2
    exact sub_mem ((M.restrict (Cone.obj c ι)).tower.d_deg s t x hx) h2
  · intro s t x hx
    have := (htpy (M := (M.restrict (Cone.obj c ι)).twist H.twistArrow H.isTwist)
      H.splitOption (H.splitClosed hone) ((Unital.restrict hu).twist H.isTwist)).h_deg s t x
      (by rwa [deg_twist])
    rwa [deg_twist] at this

end DGCoeff

end ExoticS4.Strict
