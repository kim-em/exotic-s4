/-
Morita invariance of the transformation tower of dg functors and of dg functors of several
variables (node K.3m.exact of `PLAN.md`, closing node K.3m of `blueprint/blueprint-F.md`; paper
F, l.299-311, 1328-1340).
-/
module

public import ExoticS4.Lib.Strict.DGHullInf
public import ExoticS4.Lib.Strict.DGBimodule
public import ExoticS4.Lib.Strict.DGBicat

/-!
# Morita invariance for dg functors and multilinear dg functors

`DGCoeff.restrictMap_cohomology_bijective_inHull` (`Lib/Strict/DGHullInf.lean`) is Morita
invariance of the transformation tower over a `DGLinCat`, for a unital bimodule whose identities
have degree `0`, when every object is in the perfect hull `InHull u ι` of the generators. This
file supplies these hypotheses for the bimodules of `Lib/Strict/DGBimodule.lean` and transports
perfect hulls along dg functors, which gives the statement of F l.1328-1330 for dg functors and
for dg functors of several variables (F l.307).

* `DGCat.units`: the identities of a dg category, as units of `C.toDGLin`; they have degree `0`
  (`DGCat.units_one_mem`).
* `Bimodule.toDGCoeff_unital`, `natDGCoeff_unital`: strict dg bimodules, in particular
  `C'(U -, V -)` for dg functors `U V : C → C'`, are unital.
* `DGLinCat.HullFunctor`: a functor of dg linear categories (compatible with composition, units,
  differential, odd projection and grading). `DGLinCat.InHull.map`: it maps the perfect hull of
  `ι` into the perfect hull of its image; this is where exactness enters, and every dg functor is
  exact in this sense (`DGFunctor.toHullFunctor`: cone data, splittings and shifts are
  equational). `DGLinCat.InHull.trans`: the hull of a family inside the hull of `κ` is inside the
  hull of `κ`.
* `DGCat.tensorSliceLeft`, `DGCat.tensorSliceRight`: the dg functors `a ↦ (a, b)` and
  `b ↦ (a, b)` into `C.tensor D`. `DGCat.tensor_inHull`: if every object of `C` is in the hull of
  `ι₁` and every object of `D` in the hull of `ι₂`, every object of `C.tensor D` is in the hull of
  the pairs `(ι₁ i, ι₂ j)` (exactness in each variable separately).

## Main results

* `Bimodule.toDGCoeff_restrictMap_cohomology_bijective`: for a strict dg bimodule over a dg
  category whose objects are all in the perfect hull of `ι`, restriction to `ι` is bijective on
  cohomology of the tower in every degree;
* `natDGCoeff_restrictMap_cohomology_bijective`: **F l.1328-1330 for dg functors**: the derived
  natural transformations `U → V` between dg functors out of a perfect hull are computed on the
  generators, in every degree;
* `natDGCoeff_tensor_restrictMap_cohomology_bijective`: **the multilinear version** (F l.307):
  for dg functors `U V : C₁ ⊗ C₂ → C'` (bilinear dg functors), with every object of `Cᵢ` in the
  hull of `ιᵢ`, restriction to the pairs of generators is bijective on cohomology in every
  degree. For `n` variables iterate `DGCat.tensor_inHull` along `C₁ ⊗ (C₂ ⊗ …)`.

No hypothesis on the target `C'` (pretriangulated, idempotent complete) is needed: the hull
lives in the source and every dg functor preserves it.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

variable {k : Type} [CommRing k]

namespace DGCat

/-! ### Identities of a dg category -/

/-- The identities of a dg category, as units of the dg linear category `C.toDGLin`. -/
def units (C : DGCat k) : C.toDGLin.toLinCat.Units where
  one a := C.id a
  one_comp f := C.id_comp _ _ f
  comp_one f := C.comp_id _ _ f

theorem units_one (C : DGCat k) (a : C.Obj) : C.units.one a = C.id a := rfl

/-- The identities of a dg category have homological degree `0`. -/
theorem units_one_mem (C : DGCat k) (a : C.Obj) : C.units.one a ∈ C.toDGLin.degH a a 0 :=
  show C.id a ∈ (C.Hom a a).hPart 0 from Submodule.mem_iSup_of_mem 0 (C.id_deg a)

end DGCat

namespace Strict

open DGCat GComplex

/-! ### Unitality of strict dg bimodules -/

namespace Bimodule

variable {C : DGCat k}

/-- A strict dg bimodule is unital as coefficients over a dg source. -/
theorem toDGCoeff_unital (P : Bimodule C C) : P.toDGCoeff.Unital C.units :=
  ⟨fun a b x => P.id_act a b x, fun a b x => (P.right b).act_id a x⟩

end Bimodule

theorem natDGCoeff_unital {C C' : DGCat k} (U V : DGFunctor C C') :
    (natDGCoeff U V).Unital C.units :=
  Bimodule.toDGCoeff_unital _

/-! ### Functors of dg linear categories and perfect hulls -/

namespace DGLinCat

variable {I J : Type}

/-- A functor of dg linear categories, compatible with composition, the units, the differential,
the odd projection and the grading. -/
structure HullFunctor (C C' : DGLinCat k) (u : C.toLinCat.Units) (u' : C'.toLinCat.Units) where
  /-- On objects. -/
  obj : C.Obj → C'.Obj
  /-- On arrows. -/
  map : ∀ a b, C.Hom a b →ₗ[k] C'.Hom (obj a) (obj b)
  map_comp : ∀ a b c (g : C.Hom b c) (f : C.Hom a b),
    map a c (C.comp a b c g f) = C'.comp _ _ _ (map b c g) (map a b f)
  map_one : ∀ a, map a a (u.one a) = u'.one (obj a)
  map_dH : ∀ a b (f : C.Hom a b), map a b (C.dH a b f) = C'.dH _ _ (map a b f)
  map_odd : ∀ a b (f : C.Hom a b), map a b (C.odd a b f) = C'.odd _ _ (map a b f)
  map_deg : ∀ a b p (f : C.Hom a b), f ∈ C.degH a b p → map a b f ∈ C'.degH _ _ p

variable {C C' : DGLinCat k} {u : C.toLinCat.Units} {u' : C'.toLinCat.Units}
  (F : HullFunctor C C' u u')

/-- The image of a splitting. -/
def _root_.ExoticS4.Strict.Split.mapHull {ι : I → C.Obj} {a : C.Obj} (S : Split u ι a) :
    Split u' (F.obj ∘ ι) (F.obj a) where
  J := S.J
  g := S.g
  i j := F.map _ _ (S.i j)
  p j := F.map _ _ (S.p j)
  sum := by
    simp only [Function.comp_apply, ← F.map_comp]
    rw [← map_sum, S.sum, F.map_one]

theorem SplitClosedAt.mapHull {ι : I → C.Obj} {a : C.Obj} {S : Split u ι a}
    (hS : SplitClosedAt S) : SplitClosedAt (S.mapHull F) where
  i_dH j := by
    change C'.dH _ _ (F.map _ _ (S.i j)) = 0
    rw [← F.map_dH, hS.i_dH j, map_zero]
  i_odd j := by
    change C'.odd _ _ (F.map _ _ (S.i j)) = 0
    rw [← F.map_odd, hS.i_odd j, map_zero]
  i_deg j := F.map_deg _ _ _ _ (hS.i_deg j)
  p_dH j := by
    change C'.dH _ _ (F.map _ _ (S.p j)) = 0
    rw [← F.map_dH, hS.p_dH j, map_zero]
  p_odd j := by
    change C'.odd _ _ (F.map _ _ (S.p j)) = 0
    rw [← F.map_odd, hS.p_odd j, map_zero]
  p_deg j := F.map_deg _ _ _ _ (hS.p_deg j)

/-- The image of cone data. -/
def Cone.mapHull {x y c : C.Obj} (H : C.Cone u x y c) :
    C'.Cone u' (F.obj x) (F.obj y) (F.obj c) where
  f := F.map _ _ H.f
  ix := F.map _ _ H.ix
  iy := F.map _ _ H.iy
  px := F.map _ _ H.px
  py := F.map _ _ H.py
  f_dH := by rw [← F.map_dH, H.f_dH, map_zero]
  f_odd := by rw [← F.map_odd, H.f_odd]
  f_deg := F.map_deg _ _ _ _ H.f_deg
  ix_odd := by rw [← F.map_odd, H.ix_odd, map_zero]
  iy_odd := by rw [← F.map_odd, H.iy_odd, map_zero]
  px_odd := by rw [← F.map_odd, H.px_odd, map_zero]
  py_odd := by rw [← F.map_odd, H.py_odd, map_zero]
  ix_deg := F.map_deg _ _ _ _ H.ix_deg
  iy_deg := F.map_deg _ _ _ _ H.iy_deg
  px_deg := F.map_deg _ _ _ _ H.px_deg
  py_deg := F.map_deg _ _ _ _ H.py_deg
  px_ix := by rw [← F.map_comp, H.px_ix, F.map_one]
  py_iy := by rw [← F.map_comp, H.py_iy, F.map_one]
  px_iy := by rw [← F.map_comp, H.px_iy, map_zero]
  py_ix := by rw [← F.map_comp, H.py_ix, map_zero]
  sum := by rw [← F.map_comp, ← F.map_comp, ← map_add, H.sum, F.map_one]
  ix_dH := by rw [← F.map_dH, H.ix_dH, F.map_comp]
  iy_dH := by rw [← F.map_dH, H.iy_dH, map_zero]
  px_dH := by rw [← F.map_dH, H.px_dH, map_zero]
  py_dH := by rw [← F.map_dH, H.py_dH, map_neg, F.map_comp]

/-- **Exact functors preserve perfect hulls**: a functor of dg linear categories maps the perfect
hull of `ι` into the perfect hull of the image of `ι`. -/
theorem InHull.map {ι : I → C.Obj} {x : C.Obj} (h : InHull u ι x) :
    InHull u' (F.obj ∘ ι) (F.obj x) := by
  induction h with
  | gen i => exact .gen i
  | split S hS _ ih => exact .split (S.mapHull F) (hS.mapHull F) ih
  | cone H _ _ ihx ihy => exact .cone (H.mapHull F) ihx ihy
  | oddRetract hd α β hβα hα hβ hαo hβo hαd hβd _ ih =>
    refine .oddRetract hd (F.map _ _ α) (F.map _ _ β) ?_ ?_ ?_ ?_ ?_ (F.map_deg _ _ _ _ hαd)
      (F.map_deg _ _ _ _ hβd) ih
    · rw [← F.map_comp, hβα, F.map_one]
    · rw [← F.map_dH, hα, map_zero]
    · rw [← F.map_dH, hβ, map_zero]
    · rw [← F.map_odd, hαo]
    · rw [← F.map_odd, hβo]

/-- **Transitivity of perfect hulls**: if every generator `ι i` is in the hull of `κ`, so is
every object of the hull of `ι`. -/
theorem InHull.trans {ι : I → C.Obj} {κ : J → C.Obj} {x : C.Obj} (h : InHull u ι x)
    (hι : ∀ i, InHull u κ (ι i)) : InHull u κ x := by
  induction h with
  | gen i => exact hι i
  | split S hS _ ih => exact .split S hS ih
  | cone H _ _ ihx ihy => exact .cone H ihx ihy
  | oddRetract hd α β hβα hα hβ hαo hβo hαd hβd _ ih =>
    exact .oddRetract hd α β hβα hα hβ hαo hβo hαd hβd ih

end DGLinCat

/-! ### Dg functors -/

namespace DGFunctor

variable {C C' : DGCat k} (F : DGFunctor C C')

/-- A chain map commutes with the odd projections. -/
theorem _root_.ExoticS4.GComplex.Hom.map_oddProj {A B : GComplex k} (φ : GComplex.Hom A B)
    (x : A.V) : φ.f (A.oddProj x) = B.oddProj (φ.f x) := by
  suffices h : φ.f ∘ₗ A.oddProj = B.oddProj ∘ₗ φ.f from LinearMap.congr_fun h x
  refine A.hom_ext fun h q x hx => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, A.oddProj_of_mem hx,
    B.oddProj_of_mem (φ.deg_le h q hx)]
  split_ifs
  · exact map_zero _
  · rfl

/-- A dg functor as a functor of dg linear categories. -/
noncomputable def _root_.ExoticS4.DGCat.DGFunctor.toHullFunctor :
    DGLinCat.HullFunctor C.toDGLin C'.toDGLin C.units C'.units where
  obj := F.obj
  map a b := (F.map a b).f
  map_comp a b c g f := F.map_comp a b c f g
  map_one a := F.map_id a
  map_dH a b f := LinearMap.congr_fun (F.map a b).comm f
  map_odd a b f := (F.map a b).map_oddProj f
  map_deg a b _ _ hf := (F.map a b).map_mem_hPart hf

end DGFunctor

/-! ### Exactness in each variable -/

end Strict

namespace DGCat

open Strict GComplex

variable (C D : DGCat k)

/-- The dg functor `a ↦ (a, b)`, `f ↦ f ⊗ 1`, into the tensor product. -/
noncomputable def tensorSliceLeft (b : D.Obj) : DGFunctor C (C.tensor D) where
  obj a := (a, b)
  map a a' :=
    { f := (TensorProduct.mk k (C.Hom a a').V (D.Hom b b).V).flip (D.id b)
      comm := LinearMap.ext fun f => by
        change (C.Hom a a').d f ⊗ₜ D.id b =
          (C.Hom a a').d f ⊗ₜ D.id b + (C.Hom a a').sgn f ⊗ₜ (D.Hom b b).d (D.id b)
        rw [D.id_closed, tmul_zero, add_zero]
      deg_le := fun h q f hf =>
        tmul_mem_tensorDeg _ _ hf (D.id_deg b) (add_zero h) (add_zero q) }
  map_id _ := rfl
  map_comp a a' a'' f g := by
    let L : (C.Hom a a').V →ₗ[k] ((C.Hom a a'').tensor (D.Hom b b)).V :=
      (TensorProduct.mk k (C.Hom a a'').V (D.Hom b b).V).flip (D.id b) ∘ₗ
        ((C.comp a a' a'').f ∘ₗ TensorProduct.mk k _ _ g)
    let R : (C.Hom a a').V →ₗ[k] ((C.Hom a a'').tensor (D.Hom b b)).V :=
      ((C.tensor D).comp (a, b) (a', b) (a'', b)).f ∘ₗ
        (TensorProduct.mk k ((C.Hom a' a'').tensor (D.Hom b b)).V
          ((C.Hom a a').tensor (D.Hom b b)).V (g ⊗ₜ D.id b)) ∘ₗ
        (TensorProduct.mk k (C.Hom a a').V (D.Hom b b).V).flip (D.id b)
    have key : L = R := (C.Hom a a').hom_ext fun h q f hf => by
      change (C.comp a a' a'').f (g ⊗ₜ f) ⊗ₜ D.id b =
        ((C.tensor D).comp (a, b) (a', b) (a'', b)).f ((g ⊗ₜ D.id b) ⊗ₜ (f ⊗ₜ D.id b))
      rw [tensor_comp_tmul C D (a, b) (a', b) (a'', b) g (D.id b) (D.id_deg b) hf]
      simp only [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      rw [D.id_comp]
    exact LinearMap.congr_fun key f

/-- The dg functor `b ↦ (a, b)`, `g ↦ 1 ⊗ g`, into the tensor product. -/
noncomputable def tensorSliceRight (a : C.Obj) : DGFunctor D (C.tensor D) where
  obj b := (a, b)
  map b b' :=
    { f := TensorProduct.mk k (C.Hom a a).V (D.Hom b b').V (C.id a)
      comm := LinearMap.ext fun g => by
        change C.id a ⊗ₜ (D.Hom b b').d g =
          (C.Hom a a).d (C.id a) ⊗ₜ g + (C.Hom a a).sgn (C.id a) ⊗ₜ (D.Hom b b').d g
        rw [C.id_closed, zero_tmul, zero_add, (C.Hom a a).sgn_deg 0 0 _ (C.id_deg a),
          Int.negOnePow_zero, Units.val_one, one_smul]
      deg_le := fun h q g hg =>
        tmul_mem_tensorDeg _ _ (C.id_deg a) hg (zero_add h) (zero_add q) }
  map_id _ := rfl
  map_comp b b' b'' f g := by
    let L : (D.Hom b' b'').V →ₗ[k] ((C.Hom a a).tensor (D.Hom b b'')).V :=
      TensorProduct.mk k (C.Hom a a).V (D.Hom b b'').V (C.id a) ∘ₗ
        ((D.comp b b' b'').f ∘ₗ (TensorProduct.mk k _ _).flip f)
    let R : (D.Hom b' b'').V →ₗ[k] ((C.Hom a a).tensor (D.Hom b b'')).V :=
      ((C.tensor D).comp (a, b) (a, b') (a, b'')).f ∘ₗ
        (TensorProduct.mk k ((C.Hom a a).tensor (D.Hom b' b'')).V
          ((C.Hom a a).tensor (D.Hom b b')).V).flip (C.id a ⊗ₜ f) ∘ₗ
        TensorProduct.mk k (C.Hom a a).V (D.Hom b' b'').V (C.id a)
    have key : L = R := (D.Hom b' b'').hom_ext fun h q g hg => by
      change C.id a ⊗ₜ (D.comp b b' b'').f (g ⊗ₜ f) =
        ((C.tensor D).comp (a, b) (a, b') (a, b'')).f ((C.id a ⊗ₜ g) ⊗ₜ (C.id a ⊗ₜ f))
      rw [tensor_comp_tmul C D (a, b) (a, b') (a, b'') (C.id a) f hg (C.id_deg a)]
      simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      rw [C.id_comp]
    exact LinearMap.congr_fun key g

variable {C D} {I J : Type}

/-- **Perfect hulls of a tensor product**: if every object of `C` is in the perfect hull of `ι₁`
and every object of `D` in the perfect hull of `ι₂`, every object of `C.tensor D` is in the
perfect hull of the pairs `(ι₁ i, ι₂ j)`. -/
theorem tensor_inHull {ι₁ : I → C.Obj} {ι₂ : J → D.Obj}
    (h₁ : ∀ a, DGLinCat.InHull C.units ι₁ a) (h₂ : ∀ b, DGLinCat.InHull D.units ι₂ b)
    (p : (C.tensor D).Obj) :
    DGLinCat.InHull (C.tensor D).units (fun ij : I × J => (ι₁ ij.1, ι₂ ij.2)) p := by
  obtain ⟨a, b⟩ := p
  have hA : DGLinCat.InHull (C.tensor D).units (fun i => (ι₁ i, b)) (a, b) :=
    (h₁ a).map (tensorSliceLeft C D b).toHullFunctor
  refine hA.trans fun i => ?_
  have hB : DGLinCat.InHull (C.tensor D).units (fun j => (ι₁ i, ι₂ j)) (ι₁ i, b) :=
    (h₂ b).map (tensorSliceRight C D (ι₁ i)).toHullFunctor
  refine hB.trans fun j => ?_
  have := DGLinCat.InHull.gen (u := (C.tensor D).units)
    (ι := fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C.tensor D).Obj)) (i, j)
  exact this

end DGCat

namespace Strict

open DGCat

variable {I J : Type}

/-! ### Morita invariance -/

/-- **Morita invariance for strict dg bimodules**, in every degree: if every object of the dg
category `C` is in the perfect hull of the generators `ι`, restriction to the full subcategory on
`ι` is bijective on cohomology of the transformation tower of a strict dg bimodule. -/
theorem Bimodule.toDGCoeff_restrictMap_cohomology_bijective {C : DGCat k} (P : Bimodule C C)
    {ι : I → C.Obj} (h : ∀ a, DGLinCat.InHull C.units ι a) (n : ℤ) :
    Function.Bijective ((P.toDGCoeff.restrictMap ι).cohomology n) :=
  DGCoeff.restrictMap_cohomology_bijective_inHull P.toDGCoeff_unital C.units_one_mem h n

/-- **Generator reduction for dg functors** (F l.1328-1330), in every degree: for dg functors
`U V : C → C'` out of a dg category all of whose objects are in the perfect hull of `ι`, the
derived natural transformations `U → V` (the tower of `C'(U -, V -)`) are computed on the full
subcategory on `ι`: restriction is bijective on cohomology. -/
theorem natDGCoeff_restrictMap_cohomology_bijective {C C' : DGCat k} (U V : DGFunctor C C')
    {ι : I → C.Obj} (h : ∀ a, DGLinCat.InHull C.units ι a) (n : ℤ) :
    Function.Bijective (((natDGCoeff U V).restrictMap ι).cohomology n) :=
  Bimodule.toDGCoeff_restrictMap_cohomology_bijective _ h n

/-- **Generator reduction for multilinear dg functors** (F l.307, 1328-1330), in every degree:
for dg functors `U V : C₁ ⊗ C₂ → C'` of two variables, if every object of `Cᵢ` is in the perfect
hull of `ιᵢ`, the derived natural transformations `U → V` are computed on the pairs of
generators `(ι₁ i, ι₂ j)`. -/
theorem natDGCoeff_tensor_restrictMap_cohomology_bijective {C₁ C₂ C' : DGCat k}
    (U V : DGFunctor (C₁.tensor C₂) C') {ι₁ : I → C₁.Obj} {ι₂ : J → C₂.Obj}
    (h₁ : ∀ a, DGLinCat.InHull C₁.units ι₁ a) (h₂ : ∀ b, DGLinCat.InHull C₂.units ι₂ b)
    (n : ℤ) :
    Function.Bijective (((natDGCoeff U V).restrictMap
      (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj))).cohomology n) :=
  natDGCoeff_restrictMap_cohomology_bijective U V (tensor_inHull h₁ h₂) n

end Strict

end ExoticS4
