/-
Cones over a dg source: cone data and the horizontal part of their Morita invariance (node
K.3m.cone of `PLAN.md`, towards node K.3m of `blueprint/blueprint-F.md`; paper F, l.1328-1340).
-/
module

public import ExoticS4.Lib.Strict.DGGeneratorsMorita

/-!
# Cones of closed arrows over a dg source

Node K.3m asks that restriction of the transformation tower `DGCoeff.tower` to a full
subcategory does not change cohomology when the bigger subcategory only adds cones (and
retracts) of objects of the smaller one. `Lib/Strict/DGGeneratorsMorita.lean` does retracts
whose splitting arrows are closed of degree `0`. This file sets up cones and proves the part of
the cone case that does not see the Hom differential.

## Shift convention

A `DGLinCat` has no shift functor, so a cone is given as a *one-step twisted complex*: the cone
of a closed arrow `f : x → y` of degree `1` (odd) is an object `c` with arrows
`ix : x → c`, `iy : y → c`, `px : c → x`, `py : c → y`, all even of degree `0`, with

* `px ∘ ix = 1`, `py ∘ iy = 1`, `px ∘ iy = 0`, `py ∘ ix = 0`, `ix ∘ px + iy ∘ py = 1`;
* `d iy = 0`, `d px = 0`, `d ix = iy ∘ f`, `d py = -(f ∘ px)`.

So `c = x ⊕ y` as a graded object, with the differential twisted by `f`. The cone of a closed
arrow `g : x' → y` of degree `0` in the usual sense is this with `x = x'[1]` and `f = g ∘ σ`
for the closed odd isomorphism `σ : x'[1] → x'`. With this convention the splitting arrows are
even of degree `0`, so the conjugation operators of `DGGeneratorsMorita` apply to them
unchanged; only their differentials are nonzero (`DGLinCat.Cone`).

## The horizontal homotopy

The extension `DGCoeff.extCol`, the restriction `DGCoeff.restrictMap` and the homotopy
`DGCoeff.htpyCol` of `DGGeneratorsMorita` satisfy `E δ = δ E` and `δ h + h δ = 1 - E R` as soon
as the splitting arrows are even (`DGLinCat.SplitEven`): neither closedness nor degree enters.
This is obtained from `DGCoeff.htpy` itself, applied to `DGLinCat.flat`/`DGCoeff.flat` (the
same data with zero differentials and trivial grading), whose columns and horizontal
differential are those of the original tower by definition.

## Main results

* `DGLinCat.Cone`, `DGLinCat.Cone.split`, `DGLinCat.Cone.splitOption`: cone data, and the
  resulting splitting of every object of the full subcategory on `ι` and the cone over `ι`;
  `DGLinCat.Cone.splitOption_even`: these splittings are even.
* `DGLinCat.odd_one`: identities are even.
* `DGCoeff.extCol_δ_of_even`, `DGCoeff.htpyCol_δ_zero_of_even`, `DGCoeff.htpyCol_δ_of_even`:
  the horizontal homotopy for even splittings; `DGCoeff.coneHtpy_δ` for the cone.
* `DGCoeff.restrict_extCol_cone`: restriction to `ι` after extension through the cone
  splitting is the identity, in every column.
* `Tower.Map.cohomology_bijective_of_section`: a map of towers is bijective on cohomology in
  degree `n` if it has a section on totalizations commuting with `D`, up to a homotopy on
  cocycles. Unlike `Tower.Htpy`, the section and the homotopy need not be columnwise.

## What remains for the cone

Over the full subcategory on `ι` and a cone `c` of objects of `ι`, the maps above commute with
`δ` but not with the vertical differential `d`: the defects `d E - E d` and `d h - h d` replace
one splitting arrow by its differential, i.e. insert `f`. The cone case of K.3m still needs
twisted maps `E∞ = E + E₁ + ⋯` and `h∞ = h + h₁ + ⋯` commuting with the total differential, where
`E_m` and `h_m` insert `f` at `m` of the occurrences of `c` in a string (at most one `f` per
occurrence, since `px ∘ iy = 0`). On column `s` only `m ≤ s + 1` can contribute, so `E∞` and
`h∞` are defined on the product totalization; they map column `s + m` to column `s`, hence are
not maps of towers, and are to be fed to `Tower.Map.cohomology_bijective_of_section` together
with `DGCoeff.restrict_extCol_cone`. None of this is done here.
-/

@[expose] public section

namespace ExoticS4.Strict

open Finset Fam Morita

variable {k : Type} [CommRing k] {I : Type}

/-! ### A criterion for bijectivity on cohomology -/

namespace Tower

variable {T T' : Tower k}

/-- **Bijectivity from a section up to homotopy.** A map of towers `R` is bijective on
cohomology in degree `n` if there is a linear map `E` of totalizations in the other direction,
commuting with `D` and preserving degrees, such that `R ∘ E` is the identity on cocycles of
degree `n` up to a coboundary and `1 - E ∘ R` sends cocycles of degree `n` to coboundaries. -/
theorem Map.cohomology_bijective_of_section (R : Map T T') (n : ℤ) (E : T'.Tot →ₗ[k] T.Tot)
    (hE : ∀ ψ, E (T'.D ψ) = T.D (E ψ)) (hEdeg : ∀ m, ∀ ψ ∈ T'.totDeg m, E ψ ∈ T.totDeg m)
    (hRE : ∀ ψ ∈ T'.totDeg n, T'.D ψ = 0 →
      ∃ χ ∈ T'.totDeg (n - 1), R.tot (E ψ) = ψ + T'.D χ)
    (hH : ∀ φ ∈ T.totDeg n, T.D φ = 0 →
      ∃ η ∈ T.totDeg (n - 1), T.D η = φ - E (R.tot φ)) :
    Function.Bijective (R.cohomology n) := by
  refine ⟨R.cohomology_injective n fun φ hφ hD ψ hψ hR => ?_,
    R.cohomology_surjective n fun ψ hψ hD => ?_⟩
  · obtain ⟨η, hη, e⟩ := hH φ hφ hD
    refine ⟨η + E ψ, add_mem hη (hEdeg _ ψ hψ), ?_⟩
    rw [map_add, e, ← hE, ← hR, sub_add_cancel]
  · obtain ⟨χ, hχ, e⟩ := hRE ψ hψ hD
    exact ⟨E ψ, hEdeg n ψ hψ, by rw [← hE, hD, map_zero], χ, hχ, e⟩

end Tower

/-! ### Even splittings and the flat source -/

namespace DGLinCat

variable (C : DGLinCat k)

/-- The same linear category and parity, with zero differential and with every arrow
counted in every degree. Columns and horizontal differential of the tower only see the
parity. -/
abbrev flat : DGLinCat k where
  toLinCat := C.toLinCat
  dH _ _ := 0
  odd := C.odd
  degH _ _ _ := ⊤
  dH_dH _ _ _ := rfl
  odd_odd := C.odd_odd
  odd_dH _ _ f := by simp
  odd_comp := C.odd_comp
  dH_comp _ _ _ g f := by simp
  dH_deg _ _ _ _ _ := Submodule.mem_top
  odd_deg _ _ _ _ _ := Submodule.mem_top
  comp_deg _ _ _ _ _ _ _ _ _ := Submodule.mem_top

variable {C}

/-- The splitting arrows are even. Unlike `SplitClosed`, neither their differential nor their
degree is constrained. -/
structure SplitEven {u : C.toLinCat.Units} {ι : I → C.Obj} (S : ∀ a, Split u ι a) : Prop where
  i_odd : ∀ a j, C.odd _ _ ((S a).i j) = 0
  p_odd : ∀ a j, C.odd _ _ ((S a).p j) = 0

variable {u : C.toLinCat.Units} {ι : I → C.Obj} {S : ∀ a, Split u ι a}

theorem SplitClosed.even (hS : SplitClosed S) : SplitEven S := ⟨hS.i_odd, hS.p_odd⟩

/-- Even splittings are closed over the flat source. -/
theorem SplitEven.flat (hS : SplitEven S) : SplitClosed (C := C.flat) S :=
  ⟨fun _ _ => rfl, hS.i_odd, fun _ _ => Submodule.mem_top, fun _ _ => rfl, hS.p_odd,
    fun _ _ => Submodule.mem_top⟩

/-- Identities are even. -/
theorem odd_one (u : C.toLinCat.Units) (a : C.Obj) : C.odd a a (u.one a) = 0 := by
  have key : ∀ g : C.Hom a a, C.comp a a a g (C.odd a a (u.one a)) =
      C.comp a a a (C.odd a a g) (C.odd a a (u.one a)) +
        C.comp a a a (C.odd a a g) (C.odd a a (u.one a)) := by
    intro g
    have h := C.odd_comp a a a g (u.one a)
    simp only [u.comp_one, map_sub, LinearMap.sub_apply] at h
    calc C.comp a a a g (C.odd a a (u.one a))
        = (C.odd a a g - C.comp a a a (C.odd a a g) (C.odd a a (u.one a)) +
            (C.comp a a a g (C.odd a a (u.one a)) -
              C.comp a a a (C.odd a a g) (C.odd a a (u.one a)))) - C.odd a a g +
            C.comp a a a (C.odd a a g) (C.odd a a (u.one a)) +
            C.comp a a a (C.odd a a g) (C.odd a a (u.one a)) := by abel
      _ = _ := by rw [← h, sub_self, zero_add]
  have hoo : C.comp a a a (C.odd a a (u.one a)) (C.odd a a (u.one a)) = 0 := by
    have := key (C.odd a a (u.one a))
    rw [C.odd_odd] at this
    exact left_eq_add.mp this
  have h1 := key (u.one a)
  rw [u.one_comp] at h1
  rw [h1, hoo, add_zero]

/-- On the flat source the sign on iterated cochains is the same. -/
theorem sgnIter_flat {W : Fam C.toLinCat} (e : Fam.Hom W W) :
    ∀ s, sgnIter (C := C.flat) e s = sgnIter (C := C) e s
  | 0 => rfl
  | s + 1 => by
    change cofreeSgn (C := C.flat) (sgnIter (C := C.flat) e s) =
      cofreeSgn (C := C) (sgnIter (C := C) e s)
    rw [sgnIter_flat e s]
    rfl

/-- The trivial splitting of a generator. -/
def _root_.ExoticS4.Strict.Split.refl {C : LinCat k} (u : C.Units) (ι : I → C.Obj) (i : I) :
    Split u ι (ι i) where
  J := Unit
  g _ := i
  i _ := u.one _
  p _ := u.one _
  sum := by rw [Fintype.sum_unique, u.one_comp]

/-! ### Cone data -/

/-- **Cone data** for a closed odd arrow `f : x → y` of degree `1`: the object `c` is `x ⊕ y`
as a graded object, through even arrows of degree `0`, with the differential twisted by `f`:
`d ix = iy ∘ f` and `d py = -(f ∘ px)`, while `iy` and `px` are closed. See the module
docstring for the shift convention. -/
structure Cone (u : C.toLinCat.Units) (x y c : C.Obj) where
  /-- The twisting arrow. -/
  f : C.Hom x y
  /-- The inclusion of `x`. -/
  ix : C.Hom x c
  /-- The inclusion of `y`. -/
  iy : C.Hom y c
  /-- The projection onto `x`. -/
  px : C.Hom c x
  /-- The projection onto `y`. -/
  py : C.Hom c y
  f_dH : C.dH x y f = 0
  f_odd : C.odd x y f = f
  f_deg : f ∈ C.degH x y 1
  ix_odd : C.odd x c ix = 0
  iy_odd : C.odd y c iy = 0
  px_odd : C.odd c x px = 0
  py_odd : C.odd c y py = 0
  ix_deg : ix ∈ C.degH x c 0
  iy_deg : iy ∈ C.degH y c 0
  px_deg : px ∈ C.degH c x 0
  py_deg : py ∈ C.degH c y 0
  px_ix : C.comp x c x px ix = u.one x
  py_iy : C.comp y c y py iy = u.one y
  px_iy : C.comp y c x px iy = 0
  py_ix : C.comp x c y py ix = 0
  sum : C.comp c x c ix px + C.comp c y c iy py = u.one c
  ix_dH : C.dH x c ix = C.comp x y c iy f
  iy_dH : C.dH y c iy = 0
  px_dH : C.dH c x px = 0
  py_dH : C.dH c y py = -C.comp c x y f px

namespace Cone

variable {x y c : C.Obj} (H : C.Cone u x y c)

/-- The differential of `py ∘ ix = 0` vanishes, as it must: the two twisting terms cancel. -/
theorem dH_py_ix : C.comp x c y (C.dH c y H.py) H.ix +
    C.comp x c y (C.sgn c y H.py) (C.dH x c H.ix) = 0 := by
  rw [H.py_dH, H.ix_dH, sgn_of_odd_eq H.py_odd, map_neg, LinearMap.neg_apply, C.assoc, H.px_ix,
    ← C.assoc, H.py_iy, u.comp_one, u.one_comp, neg_add_cancel]

/-- The differential of `ix ∘ px + iy ∘ py = 1` vanishes. -/
theorem dH_sum : (C.comp c x c (C.dH x c H.ix) H.px + C.comp c x c (C.sgn x c H.ix)
    (C.dH c x H.px)) + (C.comp c y c (C.dH y c H.iy) H.py +
      C.comp c y c (C.sgn y c H.iy) (C.dH c y H.py)) = 0 := by
  rw [H.ix_dH, H.px_dH, H.iy_dH, H.py_dH, sgn_of_odd_eq H.iy_odd, C.assoc]
  simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add, map_neg, add_neg_cancel]

variable {ι : I → C.Obj} {i₁ i₂ : I}

/-- The cone splits as a graded object over the two generators `ι i₁ = x` and `ι i₂ = y`
(`true` for `x`, `false` for `y`). -/
def split (H : C.Cone u (ι i₁) (ι i₂) c) : Split u ι c where
  J := Bool
  g b := bif b then i₁ else i₂
  i b := Bool.rec (motive := fun b => C.Hom c (ι (bif b then i₁ else i₂))) H.py H.px b
  p b := Bool.rec (motive := fun b => C.Hom (ι (bif b then i₁ else i₂)) c) H.iy H.ix b
  sum := by
    rw [Fintype.sum_bool]
    exact H.sum

theorem split_even (H : C.Cone u (ι i₁) (ι i₂) c) :
    (∀ j, C.odd _ _ (H.split.i j) = 0) ∧ ∀ j, C.odd _ _ (H.split.p j) = 0 :=
  ⟨fun j => by cases j; exacts [H.py_odd, H.px_odd],
    fun j => by cases j; exacts [H.iy_odd, H.ix_odd]⟩

/-- The objects of the full subcategory on `ι` and the cone `c` (`none` is the cone). -/
abbrev obj (c : C.Obj) (ι : I → C.Obj) : Option I → C.Obj := fun o => o.elim c ι

/-- Every object of the full subcategory on `ι` and the cone splits over `ι`: the cone through
its cone data, the generators trivially. -/
def splitOption (H : C.Cone u (ι i₁) (ι i₂) c) :
    ∀ o, Split (u.full (obj c ι)) some o
  | none =>
    { J := Bool
      g := H.split.g
      i := H.split.i
      p := H.split.p
      sum := H.split.sum }
  | some i => Split.refl (u.full (obj c ι)) some i

/-- The splittings of `splitOption` are even. -/
theorem splitOption_even (H : C.Cone u (ι i₁) (ι i₂) c) :
    SplitEven (C := C.full (obj c ι)) H.splitOption where
  i_odd o j := by
    cases o with
    | none => exact H.split_even.1 j
    | some i => exact odd_one (C := C.full (obj c ι)) (u.full (obj c ι)) (some i)
  p_odd o j := by
    cases o with
    | none => exact H.split_even.2 j
    | some i => exact odd_one (C := C.full (obj c ι)) (u.full (obj c ι)) (some i)

end Cone

end DGLinCat

/-! ### The horizontal homotopy for even splittings -/

namespace DGCoeff

open DGLinCat

variable {C : DGLinCat k} (M : DGCoeff C)

/-- The same bimodule over the flat source, with zero differential and every element counted
in every degree. Its tower has the columns and the horizontal differential of `M.tower`. -/
abbrev flat : DGCoeff C.flat where
  B := M.B
  l := M.l
  r := M.r
  d _ := 0
  sgn := M.sgn
  deg _ _ _ := ⊤
  l_l := M.l_l
  r_r := M.r_r
  l_r := M.l_r
  d_d := by intros; rfl
  sgn_sgn := M.sgn_sgn
  d_sgn := by intros; simp
  sgn_l := M.sgn_l
  sgn_r := M.sgn_r
  d_l := by intros; simp
  d_r := by intros; simp
  d_deg := by intros; exact Submodule.mem_top
  sgn_deg := by intros; exact Submodule.mem_top
  l_deg := by intros; exact Submodule.mem_top
  r_deg := by intros; exact Submodule.mem_top

variable {M} {u : C.toLinCat.Units} {ι : I → C.Obj}

theorem Unital.flat (hu : M.Unital u) : M.flat.Unital u := ⟨hu.l_one, hu.r_one⟩

variable (M)

theorem Ds_flat (a : C.Obj) : ∀ s, M.flat.Ds a s = M.Ds a s
  | 0 => rfl
  | s + 1 => by
    change next (M.flat.Ds a s) = next (M.Ds a s)
    rw [Ds_flat a s]

theorem kos_flat {a a' : C.Obj} (f : C.Hom a a') (s : ℕ) (b : C.Obj) :
    M.flat.kos f s b = M.kos f s b := by
  change iterMap (M.rho (C.even a a' f)) s b +
      iterMap (M.rho (C.odd a a' f)) s b ∘ₗ sgnIter (C := C.flat) (M.sgn a') s b = _
  rw [sgnIter_flat]
  rfl

/-- The flat tower has the horizontal differential of the tower. -/
theorem δ_flat (s : ℕ) : M.flat.δ s = M.δ s := by
  refine LinearMap.ext fun φ => ?_
  change M.flat.δ0 s φ + M.flat.δ1 s φ = M.δ0 s φ + M.δ1 s φ
  congr 1
  · funext a a'; ext f : 1
    change M.flat.kos f s a' (φ a') = M.kos f s a' (φ a')
    rw [kos_flat]
  · funext a
    change M.flat.Ds a s a (φ a) = M.Ds a s a (φ a)
    rw [Ds_flat]

variable (S : ∀ a, Split u ι a)

/-- **Extension commutes with the horizontal differential** for even splittings. -/
theorem extCol_δ_of_even (hS : SplitEven S) (s : ℕ) (ψ : (M.restrict ι).Col s) :
    M.extCol S (s + 1) ((M.restrict ι).δ s ψ) = M.δ s (M.extCol S s ψ) := by
  have e := (M.flat.extendMap S hS.flat).f_δ s ψ
  change M.flat.extCol S (s + 1) ((M.restrict ι).flat.δ s ψ) =
    M.flat.δ s (M.flat.extCol S s ψ) at e
  rw [δ_flat, δ_flat] at e
  exact e

variable {M} in
/-- **The horizontal homotopy on column `0`** for even splittings: `h δ = 1 - E R`. -/
theorem htpyCol_δ_zero_of_even (hS : SplitEven S) (hu : M.Unital u) (φ : M.Col 0) :
    M.htpyCol S 0 (M.δ 0 φ) = φ - M.extCol S 0 ((M.restrictMap ι).f 0 φ) := by
  have e := (htpy (M := M.flat) S hS.flat hu.flat).zero φ
  change M.flat.htpyCol S 0 (M.flat.δ 0 φ) =
    φ - M.flat.extCol S 0 ((M.flat.restrictMap ι).f 0 φ) at e
  rw [δ_flat] at e
  exact e

variable {M} in
/-- **The horizontal homotopy** for even splittings: `δ h + h δ = 1 - E R` on column `s + 1`.
Closedness of the splitting arrows is only needed for `h` and `E` to commute with the vertical
differential. -/
theorem htpyCol_δ_of_even (hS : SplitEven S) (hu : M.Unital u) (s : ℕ) (φ : M.Col (s + 1)) :
    M.δ s (M.htpyCol S s φ) + M.htpyCol S (s + 1) (M.δ (s + 1) φ) =
      φ - M.extCol S (s + 1) ((M.restrictMap ι).f (s + 1) φ) := by
  have e := (htpy (M := M.flat) S hS.flat hu.flat).succ s φ
  change M.flat.δ s (M.flat.htpyCol S s φ) + M.flat.htpyCol S (s + 1) (M.flat.δ (s + 1) φ) =
    φ - M.flat.extCol S (s + 1) ((M.flat.restrictMap ι).f (s + 1) φ) at e
  rw [δ_flat, δ_flat] at e
  exact e

variable {M} in
/-- **The horizontal homotopy for a cone.** On the full subcategory on `ι` and a cone `c` of
`f : ι i₁ → ι i₂`, extension from `ι` and restriction to `ι`, through the cone splitting, satisfy
`δ h + h δ = 1 - E R` on the tower of `M`. -/
theorem coneHtpy_δ {c : C.Obj} {i₁ i₂ : I} (H : C.Cone u (ι i₁) (ι i₂) c) (hu : M.Unital u)
    (s : ℕ) (φ : (M.restrict (Cone.obj c ι)).Col (s + 1)) :
    (M.restrict (Cone.obj c ι)).δ s ((M.restrict (Cone.obj c ι)).htpyCol H.splitOption s φ) +
        (M.restrict (Cone.obj c ι)).htpyCol H.splitOption (s + 1)
          ((M.restrict (Cone.obj c ι)).δ (s + 1) φ) =
      φ - (M.restrict (Cone.obj c ι)).extCol H.splitOption (s + 1)
        (((M.restrict (Cone.obj c ι)).restrictMap some).f (s + 1) φ) :=
  htpyCol_δ_of_even (M := M.restrict (Cone.obj c ι)) (ι := some) (u := u.full (Cone.obj c ι))
    H.splitOption H.splitOption_even (Unital.restrict hu) s φ

/-! ### Restriction after extension through the cone splitting -/

variable {c : C.Obj} {i₁ i₂ : I}

theorem resIter_conj_cone (H : C.Cone u (ι i₁) (ι i₂) c)
    (W : Fam (C.full (Cone.obj c ι)).toLinCat)
    (l : ∀ {b b' : Option I}, (C.full (Cone.obj c ι)).Hom b b' →ₗ[k] W.X b →ₗ[k] W.X b')
    (hl : ∀ b (x : W.X b), l (u.one (Cone.obj c ι b)) x = x) :
    ∀ s i (j : (H.splitOption (some i)).J)
      (x : ((W.res some).iter s).X ((H.splitOption (some i)).g j)),
      resIter W some s i (conj H.splitOption W l s (some i) j x) = x
  | 0 => fun i _ x => hl (some i) x
  | s + 1 => fun i j x => by
    funext i'; ext f : 1
    have h := conj_succ_apply H.splitOption W l s j x (some i') f
    rw [resIter_succ_apply, h]
    have : Unique (H.splitOption (some i')).J := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique]
    have e : arr H.splitOption j (default : (H.splitOption (some i')).J) f = f :=
      ((u.full (Cone.obj c ι)).one_comp _).trans ((u.full (Cone.obj c ι)).comp_one f)
    rw [e]
    exact resIter_conj_cone H W l hl s i' default (x i' f)

variable {M} in
/-- **Restriction after extension through the cone splitting is the identity**: on strings of
generators the cone splitting is trivial. -/
theorem restrict_extCol_cone (H : C.Cone u (ι i₁) (ι i₂) c) (hu : M.Unital u) (s : ℕ)
    (ψ : ((M.restrict (Cone.obj c ι)).restrict some).Col s) :
    ((M.restrict (Cone.obj c ι)).restrictMap some).f s
      ((M.restrict (Cone.obj c ι)).extCol H.splitOption s ψ) = ψ := by
  funext i0
  change resIter ((M.restrict (Cone.obj c ι)).B (some i0)) some s i0
    ((M.restrict (Cone.obj c ι)).extCol H.splitOption s ψ (some i0)) = ψ i0
  rw [extCol_apply]
  have : Unique (H.splitOption (some i0)).J := inferInstanceAs (Unique Unit)
  rw [Fintype.sum_unique]
  have e : ∀ y, iterMap ((M.restrict (Cone.obj c ι)).rho
      ((H.splitOption (some i0)).i default)) s (some i0) y = y :=
    iterMap_rho_one (Unital.restrict (ι := Cone.obj c ι) hu) (some i0) s (some i0)
  rw [e]
  exact resIter_conj_cone H _ _ (fun b x => hu.l_one _ _ x) s i0 default (ψ i0)

end DGCoeff

end ExoticS4.Strict
