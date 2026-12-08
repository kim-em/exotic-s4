/-
Strict dg bimodules as coefficients of the transformation tower over a dg source (node K.3d.bim
of `PLAN.md`, needed for node K.3m of `blueprint/blueprint-F.md`; paper F, l.1330-1340).
-/
module

public import ExoticS4.Lib.Strict.DGTower
public import ExoticS4.Lib.Strict.NatTrans
public import ExoticS4.Lib.Strict.BimoduleTwist
public import ExoticS4.Lib.Homological.Acyclic

/-!
# The tower over a dg source of a strict dg bimodule

`Lib/Strict/DGTower.lean` builds the Hochschild tower `DGCoeff.tower` over a `DGLinCat`, a linear
category whose arrow modules carry a differential, a grading and the projection `odd` onto the
part of odd degree. This file feeds it with the strict dg data of `Lib/Strict/Bimodule.lean`.

* `DGCat.toDGLin`: a dg category is a `DGLinCat`. The differential is that of the arrow complexes,
  the grading is the homological one (all quantum degrees together, `GComplex.hPart`) and `odd` is
  the projection onto the odd homological degrees, `GComplex.oddProj = 1 - GComplex.evenPart`. It
  exists because the bigrading of a `GComplex` is an internal direct sum; then the sign `ε` of the
  `DGLinCat` is the parity operator `GComplex.sgn` (`DGCat.toDGLin_sgn`).
* `Bimodule.toDGCoeff`: a strict dg bimodule `P : Bimodule C C` is a `DGCoeff C.toDGLin`, with
  `B a b = P(a, b)`, the two actions of `P`, its differential, its parity operator and its
  homological grading. The Leibniz rules are those of the actions as chain maps out of tensor
  products; no sign enters `g · (x · f) = (g · x) · f`.
* `natDGCoeff U V`: for dg functors `U V : C → C'`, the bimodule `C'(U a, V b)`
  (`(Bimodule.ofFunctor U).restrictTarget V`) as a `DGCoeff`. Its tower is the complex of derived
  natural transformations `U → V` over an arbitrary dg source `C`.

## Comparison with the linear source

If the arrows of `C` are closed of homological degree `0` (`DGCat.IsLinear`), then `C.toDGLin`
satisfies `DGLinCat.Degree0` (`DGCat.IsLinear.degree0`), and the `Coeff` underlying `natDGCoeff U V`
is *by definition* the coefficient `natCoeff hC U V` of the rigidity lemma (`toCoeff_natDGCoeff`,
proved by `rfl`). So `natCohomologyEquiv` identifies the cohomology of the tower over a dg source
with that of `(natCoeff hC U V).tower` in every degree, in particular `Tower.H0`
(`natH0Equiv`).
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

variable {k : Type} [CommRing k]

namespace GComplex

/-! ### The odd projection and the homological grading -/

/-- The projection onto the part of odd homological degree, `1 - evenPart`. -/
noncomputable def oddProj (A : GComplex k) : A.V →ₗ[k] A.V := LinearMap.id - A.evenPart

theorem oddProj_apply (A : GComplex k) (x : A.V) : A.oddProj x = x - A.evenPart x := rfl

theorem oddProj_of_mem (A : GComplex k) {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    A.oddProj x = if Even h then 0 else x := by
  rw [oddProj_apply, A.evenPart_of_mem hx]
  split_ifs <;> simp

theorem oddProj_oddProj (A : GComplex k) (x : A.V) : A.oddProj (A.oddProj x) = A.oddProj x := by
  simp only [oddProj_apply, map_sub, A.evenPart_evenPart, sub_self, sub_zero]

theorem sub_oddProj (A : GComplex k) (x : A.V) : x - A.oddProj x = A.evenPart x := by
  rw [oddProj_apply, sub_sub_cancel]

/-- The parity operator is `1 - 2 oddProj`. -/
theorem sgn_eq_oddProj (A : GComplex k) (x : A.V) : A.sgn x = x - (2 : k) • A.oddProj x := by
  rw [A.sgn_eq_evenPart, oddProj_apply]
  module

theorem oddProj_d (A : GComplex k) (x : A.V) : A.oddProj (A.d x) = A.d (x - A.oddProj x) := by
  rw [sub_oddProj, A.d_evenPart, oddProj_apply]

theorem oddProj_mem_hPart (A : GComplex k) {t : ℤ} {x : A.V} (hx : x ∈ A.hPart t) :
    A.oddProj x ∈ A.hPart t := by
  refine Submodule.iSup_induction _ (motive := fun x => A.oddProj x ∈ A.hPart t) hx
    (fun q x hx => ?_) ?_ ?_
  · rw [A.oddProj_of_mem hx]
    split_ifs
    · exact zero_mem _
    · exact Submodule.mem_iSup_of_mem q hx
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy

theorem sgn_mem_hPart (A : GComplex k) {t : ℤ} {x : A.V} (hx : x ∈ A.hPart t) :
    A.sgn x ∈ A.hPart t := by
  refine Submodule.iSup_induction _ (motive := fun x => A.sgn x ∈ A.hPart t) hx
    (fun q x hx => Submodule.mem_iSup_of_mem q (A.sgn_mem hx)) ?_ ?_
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy

theorem oddProj_of_mem_hPart_zero (A : GComplex k) {x : A.V} (hx : x ∈ A.hPart 0) :
    A.oddProj x = 0 := by
  refine Submodule.iSup_induction _ (motive := fun x => A.oddProj x = 0) hx
    (fun q x hx => by rw [A.oddProj_of_mem hx]; simp) ?_ ?_
  · rw [map_zero]
  · intro x y hx hy; rw [map_add, hx, hy, add_zero]

theorem proj_of_mem_hPart (A : GComplex k) {t : ℤ} {x : A.V} (hx : x ∈ A.hPart t)
    {p : ℤ × ℤ} (hp : p.1 ≠ t) : A.proj p x = 0 := by
  refine Submodule.iSup_induction _ (motive := fun x => A.proj p x = 0) hx
    (fun q x hx => A.proj_of_mem_ne (r := (t, q)) (fun h => hp (by rw [← h])) hx) ?_ ?_
  · rw [map_zero]
  · intro x y hx hy; rw [map_add, hx, hy, add_zero]

/-- The parts of distinct homological degrees meet in `0`. -/
theorem eq_zero_of_mem_hPart (A : GComplex k) {t t' : ℤ} {x : A.V} (hx : x ∈ A.hPart t)
    (hx' : x ∈ A.hPart t') (ht : t ≠ t') : x = 0 :=
  A.eq_zero_of_proj x fun p => by
    by_cases hp : p.1 = t
    · exact A.proj_of_mem_hPart hx' (by rw [hp]; exact ht)
    · exact A.proj_of_mem_hPart hx hp

/-- Bilinear maps out of two complexes that agree on homogeneous elements are equal. -/
theorem bilin_ext (A B : GComplex k) {W : Type} [AddCommGroup W] [Module k W]
    {F G : A.V →ₗ[k] B.V →ₗ[k] W}
    (H : ∀ h q x, x ∈ A.deg h q → ∀ h' q' y, y ∈ B.deg h' q' → F x y = G x y) : F = G :=
  A.hom_ext fun h q x hx => B.hom_ext fun h' q' y hy => H h q x hx h' q' y hy

end GComplex

namespace Strict

open DGCat GComplex

/-! ### A dg category as a `DGLinCat` -/

/-- Composition commutes with the odd projections as a Koszul derivation:
`odd (g ∘ f) = odd g ∘ even f + even g ∘ odd f`. -/
theorem oddProj_comp₂ (C : DGCat k) {a b c : C.Obj} (g : (C.Hom b c).V) (f : (C.Hom a b).V) :
    (C.Hom a c).oddProj (comp₂ C.toLin a b c g f) =
      comp₂ C.toLin a b c ((C.Hom b c).oddProj g) (f - (C.Hom a b).oddProj f) +
        comp₂ C.toLin a b c (g - (C.Hom b c).oddProj g) ((C.Hom a b).oddProj f) := by
  let F : (C.Hom b c).V →ₗ[k] (C.Hom a b).V →ₗ[k] (C.Hom a c).V :=
    (comp₂ C.toLin a b c).compr₂ (C.Hom a c).oddProj
  let G : (C.Hom b c).V →ₗ[k] (C.Hom a b).V →ₗ[k] (C.Hom a c).V :=
    ((comp₂ C.toLin a b c).comp (C.Hom b c).oddProj).compl₂
        (LinearMap.id - (C.Hom a b).oddProj) +
      ((comp₂ C.toLin a b c).comp (LinearMap.id - (C.Hom b c).oddProj)).compl₂
        (C.Hom a b).oddProj
  have key : F = G := by
    refine bilin_ext _ _ fun h q g hg h' q' f hf => ?_
    simp only [F, G, LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.compl₂_apply,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [oddProj_of_mem _ (comp₂_mem_deg C hg hf), oddProj_of_mem _ hg, oddProj_of_mem _ hf]
    by_cases he : Even h <;> by_cases he' : Even h' <;>
      simp [Int.even_add, he, he']
  exact LinearMap.congr_fun (LinearMap.congr_fun key g) f

/-- **A dg category as a dg linear category**: the arrow complexes with their differentials,
graded by homological degree (all quantum degrees together), with the projection onto the odd
homological degrees. -/
noncomputable def _root_.ExoticS4.DGCat.toDGLin (C : DGCat k) : DGLinCat k where
  toLinCat := C.toLin
  dH a b := (C.Hom a b).d
  odd a b := (C.Hom a b).oddProj
  degH a b t := (C.Hom a b).hPart t
  dH_dH a b f := (C.Hom a b).d_d f
  odd_odd a b f := (C.Hom a b).oddProj_oddProj f
  odd_dH a b f := (C.Hom a b).oddProj_d f
  odd_comp a b c g f := oddProj_comp₂ C g f
  dH_comp a b c g f := by
    rw [← sgn_eq_oddProj]
    exact d_comp₂ C g f
  dH_deg a b p f hf := d_mem_hPart _ hf
  odd_deg a b p f hf := oddProj_mem_hPart _ hf
  comp_deg a b c p q g hg f hf := comp₂_mem_hPart C hg hf

/-- The sign `ε` of `C.toDGLin` is the parity operator of the arrow complexes. -/
theorem _root_.ExoticS4.DGCat.toDGLin_sgn (C : DGCat k) {a b : C.Obj} (f : (C.Hom a b).V) :
    C.toDGLin.sgn a b f = (C.Hom a b).sgn f := by
  change f - (2 : k) • (C.Hom a b).oddProj f = _
  rw [sgn_eq_oddProj]

/-- Over a dg category whose arrows are closed of degree `0`, the dg linear category satisfies
the hypothesis of the comparison with `Coeff.tower`. -/
theorem _root_.ExoticS4.DGCat.IsLinear.degree0 {C : DGCat k} (hC : C.IsLinear) :
    C.toDGLin.Degree0 where
  dH_eq := hC.d_eq_zero
  odd_eq a b f := oddProj_of_mem_hPart_zero _ (hC.mem_hPart a b f)
  deg_zero := hC.mem_hPart
  eq_zero a b _ f hp hf := eq_zero_of_mem_hPart _ hf (hC.mem_hPart a b f) hp

/-! ### A strict dg bimodule as a `DGCoeff` -/

namespace Bimodule

variable {C : DGCat k}

/-- **A strict dg bimodule as coefficients over a dg source**: `B a b = P(a, b)` with the left
action `g · x`, the right action `x · f`, the differential, the parity operator and the
homological grading of `P`. -/
noncomputable def toDGCoeff (P : Bimodule C C) : DGCoeff C.toDGLin where
  B a := { X := fun b => (P.obj a b).V }
  l a b b' := TensorProduct.curry (P.act a b b').f
  r {a a'} b := (TensorProduct.curry ((P.right b).act a a').f).flip
  d a b := (P.obj a b).d
  sgn a b := (P.obj a b).sgn
  deg a b t := (P.obj a b).hPart t
  l_l a b b' b'' g g' x := P.act_act a b b' b'' g g' x
  r_r b f f' x := (P.right b).act_act _ _ _ f f' x
  l_r f g x := P.commute _ _ _ _ g x f
  d_d a b x := (P.obj a b).d_d x
  sgn_sgn a b x := (P.obj a b).sgn_sgn x
  d_sgn a b x := (P.obj a b).d_sgn x
  sgn_l a b b' g x :=
    ((P.act a b b').sgn_apply (g ⊗ₜ x)).symm.trans
      (congrArg (fun y => (P.act a b b').f (y ⊗ₜ (P.obj a b).sgn x)) (C.toDGLin_sgn g).symm)
  sgn_r {a a'} b f x :=
    (((P.right b).act a a').sgn_apply (x ⊗ₜ f)).symm.trans
      (congrArg (fun y => ((P.right b).act a a').f ((P.obj a' b).sgn x ⊗ₜ y))
        (C.toDGLin_sgn f).symm)
  d_l a b b' g x :=
    ((P.act a b b').d_tmul g x).trans
      (congrArg (fun y => (P.act a b b').f ((C.Hom b b').d g ⊗ₜ x) +
        (P.act a b b').f (y ⊗ₜ (P.obj a b).d x)) (C.toDGLin_sgn g).symm)
  d_r {a a'} b f x := ((P.right b).act a a').d_tmul x f
  d_deg a b t x hx := d_mem_hPart _ hx
  sgn_deg a b t x hx := sgn_mem_hPart _ hx
  l_deg a b b' g p t hg x hx := (P.act a b b').tmul_mem_hPart hg hx
  r_deg {a a'} b f p t hf x hx := by
    have := ((P.right b).act a a').tmul_mem_hPart hx hf
    rwa [add_comm] at this

theorem toDGCoeff_l (P : Bimodule C C) (a : C.Obj) {b b' : C.Obj} (g : (C.Hom b b').V)
    (x : (P.obj a b).V) : P.toDGCoeff.l a g x = (P.act a b b').f (g ⊗ₜ x) := rfl

theorem toDGCoeff_r (P : Bimodule C C) {a a' : C.Obj} (b : C.Obj) (f : (C.Hom a a').V)
    (x : (P.obj a' b).V) : P.toDGCoeff.r b f x = ((P.right b).act a a').f (x ⊗ₜ f) := rfl

end Bimodule

/-! ### The bimodule of two dg functors -/

variable {C C' : DGCat k}

/-- **The bimodule of two dg functors over a dg source**: `B a b = C'(U a, V b)`, with
`g · x = V g ∘ x` and `x · f = x ∘ U f`. Its tower computes the derived natural transformations
`U → V` (F l.1331-1332), now with no hypothesis on the arrows of `C`. -/
noncomputable def natDGCoeff (U V : DGFunctor C C') : DGCoeff C.toDGLin :=
  ((Bimodule.ofFunctor U).restrictTarget V).toDGCoeff

theorem natDGCoeff_l (U V : DGFunctor C C') (a : C.Obj) {b b' : C.Obj} (g : (C.Hom b b').V)
    (x : (C'.Hom (U.obj a) (V.obj b)).V) :
    (natDGCoeff U V).l a g x = comp₂ C'.toLin _ _ _ ((V.map b b').f g) x := rfl

theorem natDGCoeff_r (U V : DGFunctor C C') {a a' : C.Obj} (b : C.Obj) (f : (C.Hom a a').V)
    (x : (C'.Hom (U.obj a') (V.obj b)).V) :
    (natDGCoeff U V).r b f x = comp₂ C'.toLin _ _ _ x ((U.map a a').f f) := rfl

variable (hC : C.IsLinear) (U V : DGFunctor C C')

/-- Over a source whose arrows are closed of degree `0`, the `Coeff` underlying `natDGCoeff U V`
is the coefficient `natCoeff hC U V` of the rigidity lemma. -/
theorem toCoeff_natDGCoeff : (natDGCoeff U V).toCoeff hC.degree0 = natCoeff hC U V := rfl

/-- **Comparison on cohomology**: over a source whose arrows are closed of degree `0`, the tower
over a dg source of two dg functors has the cohomology of `(natCoeff hC U V).tower`, the
complex of the rigidity lemma, in every degree. -/
noncomputable def natCohomologyEquiv (n : ℤ) :
    (natDGCoeff U V).tower.Cohomology n ≃ₗ[k] (natCoeff hC U V).tower.Cohomology n :=
  (natDGCoeff U V).cohomologyEquiv hC.degree0 n

/-- **Comparison in degree `0`**: the derived natural transformations up to homotopy computed by
the tower over a dg source are those of the rigidity lemma. -/
noncomputable def natH0Equiv :
    (natDGCoeff U V).tower.H0 ≃ₗ[k] (natCoeff hC U V).tower.H0 :=
  natCohomologyEquiv hC U V 0

end Strict

end ExoticS4
