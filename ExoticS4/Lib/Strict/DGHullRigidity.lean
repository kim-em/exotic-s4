/-
Full rigidity of derived natural transformations on perfect hulls, both ungraded and quantum-graded,
for dg functors and bilinear dg functors (nodes K.2, K.2q, K.3m of `PLAN.md`; paper F, l.299-311,
1328-1340).
-/
module

public import ExoticS4.Lib.Strict.DGHullExact
public import ExoticS4.Lib.Strict.DGTowerMap
public import ExoticS4.Lib.Strict.QGraded

/-!
# Rigidity of derived natural transformations on perfect hulls

This file combines Morita invariance for perfect hulls (`Lib/Strict/DGHullExact.lean`), the
comparison with the linear-source tower (`Lib/Strict/DGBimodule.lean`), and the linear-source
rigidity theorems (`Lib/Strict/NatTrans.lean`, `Lib/Strict/QGraded.lean`) to prove full rigidity
for derived natural transformations between dg functors out of perfect hulls of linear generators:

## Ungraded (all quantum degrees together)

* `GComplex.HhPart`: homological-degree-`t` cohomology `⨆ q, H^{t,q}(A)` inside `A.H`.
* `NatH0 hC U V`: natural families of classes in `H^0 C'(U a, V a)` over a linear source `C`.
* `natCoeff_cohomology_eq_zero_of_neg`, `natCoeffH0Equiv`: over a linear source `C` with
  projective arrows and `NoNegHom U V`, `(natCoeff hC U V).tower.Cohomology n` vanishes for
  `n < 0` and `(natCoeff hC U V).tower.H0 ≃ₗ[k] NatH0 hC U V`.
* `natDGCoeff_cohomology_eq_zero_of_neg_inHull`, `natDGCoeffH0EquivInHull`: **F l.1328-1340**:
  for dg functors `U V : C → C'` out of the perfect hull of linear generators `ι`
  (`(C.full ι).IsLinear`) with projective arrows and `NoNegHom` on generators,
  `(natDGCoeff U V).tower.Cohomology n` vanishes for `n < 0` and
  `(natDGCoeff U V).tower.H0 ≃ₗ[k] NatH0 hι (U.restrict ι) (V.restrict ι)`.
* `natDGCoeff_tensor_cohomology_eq_zero_of_neg_inHull`, `natDGCoeffTensorH0EquivInHull`:
  **bilinear version (F l.307, 1328-1340)** for `U V : C₁ ⊗ C₂ → C'` out of the product of
  perfect hulls of linear generators `ι₁, ι₂`.

## Quantum-graded (`F l.1336-1340`)

* `QNatH0 hC U V`: quantum-graded natural families of classes in `H^{0,0} C'(U a, V a)`.
* `qCoeff_cohomology_eq_zero_of_neg`, `qCoeffH0Equiv`: cohomology-level quantum-graded rigidity
  over a linear source (`QGraded.lean`).
* `DGCat.toGrDGLin`, `qDGCoeff`: the quantum-graded Hochschild tower over an arbitrary dg source.
* `qDGCoeff_cohomology_eq_zero_of_neg_inHull`, `qDGCoeffH0EquivInHull`: quantum-graded rigidity
  on perfect hulls in `C.toGrDGLin`.
* `qDGCoeff_tensor_cohomology_eq_zero_of_neg_inHull`, `qDGCoeffTensorH0EquivInHull`: the
  bilinear quantum-graded analogue on products of perfect hulls.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct

variable {k : Type} [CommRing k]

namespace GComplex

/-! ### Homological-degree cohomology and quantum-degree parts -/

/-- Cohomology of homological degree `t`, all quantum degrees together, as a submodule of `A.H`. -/
def HhPart (A : GComplex k) (t : ℤ) : Submodule k A.H :=
  ⨆ q : ℤ, A.Hdeg t q

/-- The part of quantum degree `q`, all homological degrees together. -/
def qPart (A : GComplex k) (q : ℤ) : Submodule k A.V :=
  ⨆ h : ℤ, A.deg h q

theorem cls_add (A : GComplex k) {x y : A.V} (hx : A.d x = 0) (hy : A.d y = 0) :
    A.cls (x + y) (by rw [map_add, hx, hy, add_zero]) = A.cls x hx + A.cls y hy := rfl

theorem cls_smul (A : GComplex k) (c : k) {x : A.V} (hx : A.d x = 0) :
    A.cls (c • x) (by rw [map_smul, hx, smul_zero]) = c • A.cls x hx := rfl

theorem cls_mem_HhPart (A : GComplex k) {t : ℤ} {x : A.V} (hx : A.d x = 0)
    (hdeg : x ∈ A.hPart t) : A.cls x hx ∈ A.HhPart t := by
  classical
  obtain ⟨s, hs⟩ := A.exists_sum_proj x
  have hcoc : (⟨x, hx⟩ : A.cocycles) =
      ∑ p ∈ s, ⟨A.proj p x, by simp [cocycles, A.d_proj_shift, hx]⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hs
  have hcls : A.cls x hx =
      ∑ p ∈ s, A.cls (A.proj p x) (by simp [A.d_proj_shift, hx]) := by
    change Submodule.mkQ _ (⟨x, hx⟩ : A.cocycles) = _
    rw [hcoc, map_sum]
    rfl
  rw [hcls]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : p.1 = t
  · refine Submodule.mem_iSup_of_mem p.2 ?_
    exact A.cls_mem_Hdeg (by simp [A.d_proj_shift, hx]) (hp ▸ A.proj_mem p x)
  · have hz : A.proj p x = 0 := A.proj_of_mem_hPart hdeg hp
    rw [A.cls_congr _ (by simp) hz]
    exact zero_mem _

theorem exists_cls_of_mem_HhPart (A : GComplex k) {t : ℤ} {ξ : A.H} (hξ : ξ ∈ A.HhPart t) :
    ∃ (x : A.V) (hx : A.d x = 0), x ∈ A.hPart t ∧ A.cls x hx = ξ := by
  refine Submodule.iSup_induction _
    (motive := fun ξ => ∃ (x : A.V) (hx : A.d x = 0), x ∈ A.hPart t ∧ A.cls x hx = ξ) hξ
    (fun q ξ hξq => ?_) ?_ ?_
  · obtain ⟨x, hx, hdeg, rfl⟩ := A.exists_cls_of_mem_Hdeg hξq
    exact ⟨x, hx, Submodule.mem_iSup_of_mem q hdeg, rfl⟩
  · exact ⟨0, map_zero _, zero_mem _, map_zero (Submodule.mkQ _)⟩
  · rintro ξ₁ ξ₂ ⟨x₁, hx₁, hd₁, rfl⟩ ⟨x₂, hx₂, hd₂, rfl⟩
    refine ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂, add_zero], add_mem hd₁ hd₂, ?_⟩
    exact (map_add (Submodule.mkQ _) (⟨x₁, hx₁⟩ : A.cocycles) (⟨x₂, hx₂⟩ : A.cocycles)).symm

theorem cls_eq_iff_hPart (A : GComplex k) {t : ℤ} {x y : A.V} (hx : A.d x = 0) (hy : A.d y = 0)
    (hxd : x ∈ A.hPart t) (hyd : y ∈ A.hPart t) :
    A.cls x hx = A.cls y hy ↔ ∃ u ∈ A.hPart (t - 1), A.d u = x - y := by
  constructor
  · intro h
    have h0 : A.cls (x - y) (by rw [map_sub, hx, hy, sub_self]) = 0 := by
      have : A.cls (x - y) (by rw [map_sub, hx, hy, sub_self]) = A.cls x hx - A.cls y hy :=
        map_sub (Submodule.mkQ _) (⟨x, hx⟩ : A.cocycles) (⟨y, hy⟩ : A.cocycles)
      rw [this, h, sub_self]
    obtain ⟨u₀, hu₀⟩ := (A.cls_eq_zero_iff_exists _ _).mp h0
    exact A.exists_primitive_of_mem_hPart (sub_mem hxd hyd) u₀ hu₀
  · rintro ⟨u, -, hu⟩
    exact A.cls_eq_of_sub_eq_d hx hy u hu

theorem cls_eq_iff_deg (A : GComplex k) {t q : ℤ} {x y : A.V} (hx : A.d x = 0) (hy : A.d y = 0)
    (hxd : x ∈ A.deg t q) (hyd : y ∈ A.deg t q) :
    A.cls x hx = A.cls y hy ↔ ∃ u ∈ A.deg (t - 1) q, A.d u = x - y := by
  constructor
  · intro h
    have h0 : A.cls (x - y) (by rw [map_sub, hx, hy, sub_self]) = 0 := by
      have : A.cls (x - y) (by rw [map_sub, hx, hy, sub_self]) = A.cls x hx - A.cls y hy :=
        map_sub (Submodule.mkQ _) (⟨x, hx⟩ : A.cocycles) (⟨y, hy⟩ : A.cocycles)
      rw [this, h, sub_self]
    obtain ⟨u₀, hu₀⟩ := (A.cls_eq_zero_iff_exists _ _).mp h0
    exact A.exists_primitive_of_mem_deg (sub_mem hxd hyd) u₀ hu₀
  · rintro ⟨u, -, hu⟩
    exact A.cls_eq_of_sub_eq_d hx hy u hu

theorem d_mem_qPart (A : GComplex k) {q : ℤ} {x : A.V} (hx : x ∈ A.qPart q) :
    A.d x ∈ A.qPart q := by
  refine Submodule.iSup_induction _ (motive := fun x => A.d x ∈ A.qPart q) hx
    (fun h x hx => Submodule.mem_iSup_of_mem (h + 1) (A.d_deg h q x hx)) ?_ ?_
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy

theorem oddProj_mem_qPart (A : GComplex k) {q : ℤ} {x : A.V} (hx : x ∈ A.qPart q) :
    A.oddProj x ∈ A.qPart q := by
  refine Submodule.iSup_induction _ (motive := fun x => A.oddProj x ∈ A.qPart q) hx
    (fun h x hx => ?_) ?_ ?_
  · rw [A.oddProj_of_mem hx]
    split_ifs
    · exact zero_mem _
    · exact Submodule.mem_iSup_of_mem h hx
  · rw [map_zero]; exact zero_mem _
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy

theorem proj_of_mem_qPart (A : GComplex k) {q : ℤ} {x : A.V} (hx : x ∈ A.qPart q)
    {p : ℤ × ℤ} (hp : p.2 ≠ q) : A.proj p x = 0 := by
  refine Submodule.iSup_induction _ (motive := fun x => A.proj p x = 0) hx
    (fun h x hx => A.proj_of_mem_ne (r := (h, q)) (fun e => hp (by rw [← e])) hx) ?_ ?_
  · rw [map_zero]
  · intro x y hx hy; rw [map_add, hx, hy, add_zero]

theorem mem_deg_of_mem_hPart_qPart (A : GComplex k) {t q : ℤ} {x : A.V}
    (ht : x ∈ A.hPart t) (hq : x ∈ A.qPart q) : x ∈ A.deg t q := by
  have heq : x = A.proj (t, q) x := by
    refine sub_eq_zero.mp (A.eq_zero_of_proj (x - A.proj (t, q) x) fun p => ?_)
    rw [map_sub]
    by_cases hp : p = (t, q)
    · subst hp
      rw [A.proj_of_mem (t, q) (A.proj_mem (t, q) x), sub_self]
    · rw [A.proj_of_mem_ne (Ne.symm hp) (A.proj_mem (t, q) x), sub_zero]
      by_cases h1 : p.1 = t
      · have h2 : p.2 ≠ q := fun h2 => hp (Prod.ext h1 h2)
        exact A.proj_of_mem_qPart hq h2
      · exact A.proj_of_mem_hPart ht h1
  rw [heq]
  exact A.proj_mem (t, q) x

theorem Hom.tmul_mem_qPart {A B E : GComplex k} (φ : Hom (A.tensor B) E) {q q' : ℤ} {x : A.V}
    {y : B.V} (hx : x ∈ A.qPart q) (hy : y ∈ B.qPart q') :
    φ.f (x ⊗ₜ[k] y : A.V ⊗[k] B.V) ∈ E.qPart (q + q') := by
  let g : A.V ⊗[k] B.V →ₗ[k] E.V := φ.f
  change g (x ⊗ₜ y) ∈ E.qPart (q + q')
  refine Submodule.iSup_induction _ (motive := fun x => g (x ⊗ₜ y) ∈ E.qPart (q + q')) hx
    (fun h x hx => ?_) ?_ ?_
  · refine Submodule.iSup_induction _ (motive := fun y => g (x ⊗ₜ y) ∈ E.qPart (q + q')) hy
      (fun h' y hy => ?_) ?_ ?_
    · exact Submodule.mem_iSup_of_mem (h + h') (φ.deg_le (h + h') (q + q') (tmul_mem_deg hx hy))
    · rw [tmul_zero, map_zero]; exact zero_mem _
    · intro y y' hy hy'; rw [tmul_add, map_add]; exact add_mem hy hy'
  · rw [zero_tmul, map_zero]; exact zero_mem _
  · intro x x' hx hx'; rw [add_tmul, map_add]; exact add_mem hx hx'

/-- Every homogeneous part `A.deg h q` is a direct summand of `A.V`, hence projective whenever
`A.V` is projective. -/
theorem projective_deg_of_projective (A : GComplex k) [Module.Projective k A.V] (h q : ℤ) :
    Module.Projective k ↥(A.deg h q) := by
  let f : A.V →ₗ[k] ↥(A.deg h q) := (A.proj (h, q)).codRestrict (A.deg h q) (A.proj_mem (h, q))
  let s : ↥(A.deg h q) →ₗ[k] A.V := (A.deg h q).subtype
  have hfs : f.comp s = LinearMap.id := by
    ext ⟨x, hx⟩
    exact A.proj_of_mem (h, q) hx
  exact Module.Projective.of_split s f hfs

/-- If every homogeneous part of a complex concentrated in homological degree `0` is projective,
then the total module `A.V` is projective. -/
theorem projective_of_hPart_zero (A : GComplex k) (h0 : ∀ x : A.V, x ∈ A.hPart 0)
    [hP : ∀ q : ℤ, Module.Projective k ↥(A.deg 0 q)] : Module.Projective k A.V := by
  have hpi : ∀ p : ℤ × ℤ, Module.Projective k ↥(A.deg p.1 p.2) := fun ⟨h, q⟩ => by
    by_cases hp : h = 0
    · subst hp; exact hP q
    · have hsub : Subsingleton ↥(A.deg h q) := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext (by
        have hx0 : x = 0 := A.eq_zero_of_mem_hPart (Submodule.mem_iSup_of_mem q hx) (h0 x) hp
        have hy0 : y = 0 := A.eq_zero_of_mem_hPart (Submodule.mem_iSup_of_mem q hy) (h0 y) hp
        exact hx0.trans hy0.symm)⟩
      exact Module.Projective.of_equiv (LinearEquiv.ofSubsingleton (PUnit : Type) ↥(A.deg h q))
  exact Module.Projective.of_equiv A.decomp

end GComplex

namespace DGCat

open Strict GComplex

/-- The tensor product of two linear dg categories is linear. -/
theorem IsLinear.tensor {C₁ C₂ : DGCat k} (h₁ : C₁.IsLinear) (h₂ : C₂.IsLinear) :
    (C₁.tensor C₂).IsLinear where
  d_eq_zero p q x := by
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    have hd : ((C₁.Hom p₁ q₁).tensor (C₂.Hom p₂ q₂)).d = 0 :=
      TensorProduct.ext' fun f g => by
        change (C₁.Hom p₁ q₁).d f ⊗ₜ g + (C₁.Hom p₁ q₁).sgn f ⊗ₜ (C₂.Hom p₂ q₂).d g = 0
        rw [h₁.d_eq_zero, h₂.d_eq_zero, zero_tmul, tmul_zero, add_zero]
    exact LinearMap.congr_fun hd x
  mem_hPart p q x := by
    obtain ⟨p₁, p₂⟩ := p
    obtain ⟨q₁, q₂⟩ := q
    refine TensorProduct.inductionOn
      (motive := fun z => z ∈ ((C₁.Hom p₁ q₁).tensor (C₂.Hom p₂ q₂)).hPart 0)
      x (fun f g => ?_) (fun _ _ ha hb => add_mem ha hb)
    have := (GComplex.Hom.id ((C₁.Hom p₁ q₁).tensor (C₂.Hom p₂ q₂))).tmul_mem_hPart
      (h₁.mem_hPart p₁ q₁ f) (h₂.mem_hPart p₂ q₂ g)
    rwa [zero_add] at this

/-- If the full subcategories on `ι₁` and `ι₂` are linear, so is the full subcategory of
`C₁.tensor C₂` on the pairs `(ι₁ i, ι₂ j)`. -/
theorem IsLinear.full_tensor {C₁ C₂ : DGCat k} {I J : Type} {ι₁ : I → C₁.Obj} {ι₂ : J → C₂.Obj}
    (h₁ : (C₁.full ι₁).IsLinear) (h₂ : (C₂.full ι₂).IsLinear) :
    ((C₁.tensor C₂).full (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj))).IsLinear :=
  h₁.tensor h₂

end DGCat

namespace Strict

open DGCat GComplex

/-! ### Cohomology-level actions and natural families over a linear source -/

section LinearSource

variable {C C' : DGCat k}

private theorem d_postComp (hC : C.IsLinear) (U V : DGFunctor C C') {a a' : C.Obj}
    (f : (C.Hom a a').V) (x : (C'.Hom (U.obj a) (V.obj a)).V) :
    (C'.Hom (U.obj a) (V.obj a')).d (comp₂ C'.toLin _ _ _ ((V.map a a').f f) x) =
      comp₂ C'.toLin _ _ _ ((V.map a a').f f) ((C'.Hom (U.obj a) (V.obj a)).d x) := by
  rw [d_comp₂, map_closed hC V, map_zero, LinearMap.zero_apply, zero_add, map_sgn hC V]

private theorem d_preComp (hC : C.IsLinear) (U V : DGFunctor C C') {a a' : C.Obj}
    (f : (C.Hom a a').V) (x : (C'.Hom (U.obj a') (V.obj a')).V) :
    (C'.Hom (U.obj a) (V.obj a')).d (comp₂ C'.toLin _ _ _ x ((U.map a a').f f)) =
      comp₂ C'.toLin _ _ _ ((C'.Hom (U.obj a') (V.obj a')).d x) ((U.map a a').f f) := by
  rw [d_comp₂, map_closed hC U, map_zero, add_zero]

/-- Postcomposition on cohomology by `V f`, for an arrow `f : a → a'` of a linear dg category. -/
def postCompH (hC : C.IsLinear) (U V : DGFunctor C C') {a a' : C.Obj} (f : (C.Hom a a').V) :
    (C'.Hom (U.obj a) (V.obj a)).H →ₗ[k] (C'.Hom (U.obj a) (V.obj a')).H :=
  Submodule.mapQ _ _
    ((comp₂ C'.toLin (U.obj a) (V.obj a) (V.obj a') ((V.map a a').f f)).restrict
      (p := (C'.Hom _ _).cocycles) (q := (C'.Hom _ _).cocycles)
      (fun x hx => by
        change (C'.Hom _ _).d (comp₂ C'.toLin _ _ _ ((V.map a a').f f) x) = 0
        rw [d_postComp hC U V f x, LinearMap.mem_ker.mp hx, map_zero]))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨comp₂ C'.toLin _ _ _ ((V.map a a').f f) y, ?_⟩
      change (C'.Hom _ _).d (comp₂ C'.toLin _ _ _ ((V.map a a').f f) y) =
        comp₂ C'.toLin _ _ _ ((V.map a a').f f) x
      rw [d_postComp hC U V f y]
      exact congrArg (comp₂ C'.toLin _ _ _ ((V.map a a').f f)) hy)

/-- Precomposition on cohomology by `U f`, for an arrow `f : a → a'` of a linear dg category. -/
def preCompH (hC : C.IsLinear) (U V : DGFunctor C C') {a a' : C.Obj} (f : (C.Hom a a').V) :
    (C'.Hom (U.obj a') (V.obj a')).H →ₗ[k] (C'.Hom (U.obj a) (V.obj a')).H :=
  Submodule.mapQ _ _
    (((comp₂ C'.toLin (U.obj a) (U.obj a') (V.obj a')).flip ((U.map a a').f f)).restrict
      (p := (C'.Hom _ _).cocycles) (q := (C'.Hom _ _).cocycles)
      (fun x hx => by
        change (C'.Hom _ _).d (comp₂ C'.toLin _ _ _ x ((U.map a a').f f)) = 0
        rw [d_preComp hC U V f x, LinearMap.mem_ker.mp hx, map_zero, LinearMap.zero_apply]))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨comp₂ C'.toLin _ _ _ y ((U.map a a').f f), ?_⟩
      change (C'.Hom _ _).d (comp₂ C'.toLin _ _ _ y ((U.map a a').f f)) =
        comp₂ C'.toLin _ _ _ x ((U.map a a').f f)
      rw [d_preComp hC U V f y]
      exact congrArg (fun z => comp₂ C'.toLin _ _ _ z ((U.map a a').f f)) hy)

theorem postCompH_cls (hC : C.IsLinear) (U V : DGFunctor C C') {a a' : C.Obj} (f : (C.Hom a a').V)
    (x : (C'.Hom (U.obj a) (V.obj a)).V) (hx : (C'.Hom (U.obj a) (V.obj a)).d x = 0) :
    postCompH hC U V f ((C'.Hom _ _).cls x hx) =
      (C'.Hom _ _).cls (comp₂ C'.toLin _ _ _ ((V.map a a').f f) x)
        (by rw [d_postComp hC U V f x, hx, map_zero]) := rfl

theorem preCompH_cls (hC : C.IsLinear) (U V : DGFunctor C C') {a a' : C.Obj} (f : (C.Hom a a').V)
    (x : (C'.Hom (U.obj a') (V.obj a')).V) (hx : (C'.Hom (U.obj a') (V.obj a')).d x = 0) :
    preCompH hC U V f ((C'.Hom _ _).cls x hx) =
      (C'.Hom _ _).cls (comp₂ C'.toLin _ _ _ x ((U.map a a').f f))
        (by rw [d_preComp hC U V f x, hx, map_zero, LinearMap.zero_apply]) := rfl

/-- **Natural families of degree-`0` cohomology classes** (all quantum degrees together): families
`α a ∈ H^0 C'(U a, V a)` satisfying `[α a'] ∘ U f = V f ∘ [α a]` in `H C'(U a, V a')` for every
arrow `f : a → a'`. -/
def NatH0 (hC : C.IsLinear) (U V : DGFunctor C C') :
    Submodule k (∀ a : C.Obj, ↥((C'.Hom (U.obj a) (V.obj a)).HhPart 0)) where
  carrier := {α | ∀ a a' (f : (C.Hom a a').V),
    preCompH hC U V f (α a').val = postCompH hC U V f (α a).val}
  add_mem' ha hb a a' f := by
    simp only [Pi.add_apply, Submodule.coe_add, map_add]
    rw [ha a a' f, hb a a' f]
  zero_mem' a a' f := by
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero]
  smul_mem' c _ ha a a' f := by
    simp only [Pi.smul_apply, SetLike.val_smul, map_smul]
    rw [ha a a' f]

/-- The map from degree-`0` cycles of `(natCoeff hC U V).tower` to `NatH0 hC U V`. -/
def natCoeffCyclesToNatH0 (hC : C.IsLinear) (U V : DGFunctor C C') :
    (natCoeff hC U V).tower.cycles 0 →ₗ[k] NatH0 hC U V where
  toFun φ :=
    ⟨fun a =>
      let x : (C'.Hom (U.obj a) (V.obj a)).V := φ.val 0 a
      have hx : (C'.Hom (U.obj a) (V.obj a)).d x = 0 :=
        ((natCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp φ.prop.2) a a (C.id a)).1
      have hdeg : x ∈ (C'.Hom (U.obj a) (V.obj a)).hPart 0 := by
        have h0 := φ.prop.1 0 a
        rw [Nat.cast_zero, sub_zero] at h0
        exact h0
      ⟨(C'.Hom (U.obj a) (V.obj a)).cls x hx, GComplex.cls_mem_HhPart _ hx hdeg⟩,
     fun a a' f => by
      have hn := (natCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp φ.prop.2) a a' f
      let xa : (C'.Hom (U.obj a) (V.obj a)).V := φ.val 0 a
      let xa' : (C'.Hom (U.obj a') (V.obj a')).V := φ.val 0 a'
      have hxa : (C'.Hom (U.obj a) (V.obj a)).d xa = 0 :=
        ((natCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp φ.prop.2) a a (C.id a)).1
      have hxa' : (C'.Hom (U.obj a') (V.obj a')).d xa' = 0 :=
        ((natCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp φ.prop.2) a' a' (C.id a')).1
      exact (preCompH_cls hC U V f xa' hxa').trans
        (((C'.Hom (U.obj a) (V.obj a')).cls_eq_of_sub_eq_d _ _ (φ.val 1 a a' f) hn.2).trans
          (postCompH_cls hC U V f xa hxa).symm)⟩
  map_add' φ ψ := Subtype.ext (funext fun a => Subtype.ext (by
    let x : (C'.Hom (U.obj a) (V.obj a)).V := φ.val 0 a
    let y : (C'.Hom (U.obj a) (V.obj a)).V := ψ.val 0 a
    have hx : (C'.Hom (U.obj a) (V.obj a)).d x = 0 :=
      ((natCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp φ.prop.2) a a (C.id a)).1
    have hy : (C'.Hom (U.obj a) (V.obj a)).d y = 0 :=
      ((natCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp ψ.prop.2) a a (C.id a)).1
    exact GComplex.cls_add (C'.Hom (U.obj a) (V.obj a)) hx hy))
  map_smul' c φ := Subtype.ext (funext fun a => Subtype.ext (by
    let x : (C'.Hom (U.obj a) (V.obj a)).V := φ.val 0 a
    have hx : (C'.Hom (U.obj a) (V.obj a)).d x = 0 :=
      ((natCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp φ.prop.2) a a (C.id a)).1
    exact GComplex.cls_smul (C'.Hom (U.obj a) (V.obj a)) c hx))

/-- The canonical linear map from `(natCoeff hC U V).tower.H0` to natural families of classes in
`H^0 C'(U a, V a)`. -/
def natCoeffH0ToNatH0 (hC : C.IsLinear) (U V : DGFunctor C C') :
    (natCoeff hC U V).tower.H0 →ₗ[k] NatH0 hC U V where
  toFun := Quotient.lift (natCoeffCyclesToNatH0 hC U V) fun φ ψ h => by
    have hmem : φ - ψ ∈ (natCoeff hC U V).tower.boundaries 0 :=
      (Submodule.quotientRel_def _).mp h
    obtain ⟨χ, -, hχ⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hmem)
    refine Subtype.ext (funext fun a => Subtype.ext ?_)
    have h0 : (C'.Hom (U.obj a) (V.obj a)).d (χ 0 a) =
        (φ.val 0 a : (C'.Hom (U.obj a) (V.obj a)).V) -
          (ψ.val 0 a : (C'.Hom (U.obj a) (V.obj a)).V) := by
      have := congrFun (congrFun hχ 0) a
      rw [Tower.D_zero] at this
      exact this
    exact (C'.Hom (U.obj a) (V.obj a)).cls_eq_of_sub_eq_d _ _ (χ 0 a) h0
  map_add' a b := Quotient.inductionOn₂ a b fun φ ψ =>
    map_add (natCoeffCyclesToNatH0 hC U V) φ ψ
  map_smul' c a := Quotient.inductionOn a fun φ =>
    map_smul (natCoeffCyclesToNatH0 hC U V) c φ

@[simp] theorem natCoeffH0ToNatH0_classOf (hC : C.IsLinear) (U V : DGFunctor C C')
    (φ : (natCoeff hC U V).tower.cycles 0) (a : C.Obj) :
    ((natCoeffH0ToNatH0 hC U V ((natCoeff hC U V).tower.classOf φ)).val a).val =
      (C'.Hom (U.obj a) (V.obj a)).cls (φ.val 0 a) ((natCoeff hC U V).natural_of_cocycle
        (LinearMap.mem_ker.mp φ.prop.2) a a (C.id a)).1 := rfl

variable (hC : C.IsLinear) {U V : DGFunctor C C'}
  [hP : ∀ a b : C.Obj, Module.Projective k (C.Hom a b).V]

/-- **Rigidity on cohomology, vanishing** (linear source): `(natCoeff hC U V).tower.Cohomology n`
vanishes for `n < 0`. -/
theorem natCoeff_cohomology_eq_zero_of_neg (h : NoNegHom U V) {n : ℤ} (hn : n < 0)
    (c : (natCoeff hC U V).tower.Cohomology n) : c = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ((natCoeff hC U V).tower.classOf_eq_zero_iff φ).mpr
    (rigidity_neg hC h hn φ.prop.1 (LinearMap.mem_ker.mp φ.prop.2))

/-- **Rigidity on `H^0`**, linear source: `(natCoeff hC U V).tower.H0` is bijective to natural
families of classes in `H^0 C'(U a, V a)`. -/
theorem natCoeffH0ToNatH0_bijective (h : NoNegHom U V) :
    Function.Bijective (natCoeffH0ToNatH0 hC U V) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine ((natCoeff hC U V).tower.classOf_eq_zero_iff φ).mpr
      (rigidity_unique hC h φ.prop.1 (LinearMap.mem_ker.mp φ.prop.2) fun a => ?_)
    have ha := congrArg (fun z : NatH0 hC U V => (z.val a).val) hc
    change ((natCoeffH0ToNatH0 hC U V ((natCoeff hC U V).tower.classOf φ)).val a).val = 0 at ha
    rw [natCoeffH0ToNatH0_classOf] at ha
    obtain ⟨y₀, hy₀⟩ := ((C'.Hom (U.obj a) (V.obj a)).cls_eq_zero_iff_exists _ _).mp ha
    have hdeg : (φ.val 0 a : (C'.Hom (U.obj a) (V.obj a)).V) ∈
        (C'.Hom (U.obj a) (V.obj a)).hPart 0 := by
      have h0 := φ.prop.1 0 a
      rw [Nat.cast_zero, sub_zero] at h0
      exact h0
    exact (C'.Hom (U.obj a) (V.obj a)).exists_primitive_of_mem_hPart hdeg y₀ hy₀
  · intro α
    have hrep : ∀ a, ∃ (x : (C'.Hom (U.obj a) (V.obj a)).V) (hx : (C'.Hom _ _).d x = 0),
        x ∈ (C'.Hom _ _).hPart 0 ∧ (C'.Hom _ _).cls x hx = (α.val a).val :=
      fun a => (C'.Hom _ _).exists_cls_of_mem_HhPart (α.val a).prop
    choose x hdx hx hcls using hrep
    have hnat : ∀ a a' (f : (C.Hom a a').V),
        ∃ y ∈ (C'.Hom (U.obj a) (V.obj a')).hPart (-1),
          (C'.Hom (U.obj a) (V.obj a')).d y =
            (C'.comp _ _ _).f (x a' ⊗ₜ (U.map a a').f f) -
              (C'.comp _ _ _).f ((V.map a a').f f ⊗ₜ x a) := by
      intro a a' f
      have heq := α.prop a a' f
      rw [← hcls a', ← hcls a, preCompH_cls, postCompH_cls] at heq
      have h1 : comp₂ C'.toLin _ _ _ (x a') ((U.map a a').f f) ∈ (C'.Hom _ _).hPart 0 := by
        have := comp₂_mem_hPart C' (hx a') ((U.map a a').map_mem_hPart (hC.mem_hPart a a' f))
        rwa [add_zero] at this
      have h2 : comp₂ C'.toLin _ _ _ ((V.map a a').f f) (x a) ∈ (C'.Hom _ _).hPart 0 := by
        have := comp₂_mem_hPart C' ((V.map a a').map_mem_hPart (hC.mem_hPart a a' f)) (hx a)
        rwa [zero_add] at this
      exact ((C'.Hom _ _).cls_eq_iff_hPart _ _ h1 h2).mp heq
    obtain ⟨φ, hφ, hD, hφ0⟩ := rigidity_exists hC h x hx hdx hnat
    refine ⟨(natCoeff hC U V).tower.classOf
        ⟨φ, Submodule.mem_inf.mpr ⟨hφ, LinearMap.mem_ker.mpr hD⟩⟩, ?_⟩
    refine Subtype.ext (funext fun a => Subtype.ext ?_)
    rw [natCoeffH0ToNatH0_classOf]
    exact ((C'.Hom _ _).cls_congr _ (hdx a) (congrFun hφ0 a)).trans (hcls a)

/-- Linear equivalence `(natCoeff hC U V).tower.H0 ≃ₗ[k] NatH0 hC U V` over a linear source. -/
noncomputable def natCoeffH0Equiv (h : NoNegHom U V) :
    (natCoeff hC U V).tower.H0 ≃ₗ[k] NatH0 hC U V :=
  LinearEquiv.ofBijective (natCoeffH0ToNatH0 hC U V) (natCoeffH0ToNatH0_bijective hC h)

end LinearSource

/-! ### Full ungraded rigidity on perfect hulls (`F l.1328-1340`, `F l.307`) -/

section HullUngraded

variable {C C' : DGCat k} {I : Type} {ι : I → C.Obj}

/-- **Full rigidity on perfect hulls, negative-degree vanishing** (`F l.1328-1340`): for dg
functors `U V : C → C'` out of the perfect hull of linear generators `ι` with projective arrows
and `NoNegHom` on generators, `(natDGCoeff U V).tower.Cohomology n` vanishes for all `n < 0`. -/
theorem natDGCoeff_cohomology_eq_zero_of_neg_inHull (U V : DGFunctor C C')
    (h : ∀ a, DGLinCat.InHull C.units ι a) (hι : (C.full ι).IsLinear)
    [∀ i j : I, Module.Projective k (C.Hom (ι i) (ι j)).V]
    (hneg : NoNegHom (U.restrict ι) (V.restrict ι)) {n : ℤ} (hn : n < 0)
    (c : (natDGCoeff U V).tower.Cohomology n) : c = 0 := by
  let e : (natDGCoeff U V).tower.Cohomology n ≃ₗ[k]
      (natCoeff hι (U.restrict ι) (V.restrict ι)).tower.Cohomology n :=
    (LinearEquiv.ofBijective _ (natDGCoeff_restrictMap_cohomology_bijective U V h n)).trans
      (natCohomologyEquiv hι (U.restrict ι) (V.restrict ι) n)
  exact e.injective ((natCoeff_cohomology_eq_zero_of_neg hι hneg hn (e c)).trans (map_zero e).symm)

/-- **Full rigidity on perfect hulls, `H^0` bijection** (`F l.1328-1340`): for dg functors
`U V : C → C'` out of the perfect hull of linear generators `ι` with projective arrows and
`NoNegHom` on generators, `(natDGCoeff U V).tower.H0` is linearly equivalent to natural families
of classes in `H^0 C'(U (ι i), V (ι i))`. -/
noncomputable def natDGCoeffH0EquivInHull (U V : DGFunctor C C')
    (h : ∀ a, DGLinCat.InHull C.units ι a) (hι : (C.full ι).IsLinear)
    [∀ i j : I, Module.Projective k (C.Hom (ι i) (ι j)).V]
    (hneg : NoNegHom (U.restrict ι) (V.restrict ι)) :
    (natDGCoeff U V).tower.H0 ≃ₗ[k] NatH0 hι (U.restrict ι) (V.restrict ι) :=
  (LinearEquiv.ofBijective _ (natDGCoeff_restrictMap_cohomology_bijective U V h 0)).trans
    ((natH0Equiv hι (U.restrict ι) (V.restrict ι)).trans (natCoeffH0Equiv hι hneg))

/-- Under `natDGCoeffH0EquivInHull`, a strict natural transformation `η : StrictNatTrans U V`
maps to the natural family of cohomology classes `[η (ι i)] ∈ H^0 C'(U (ι i), V (ι i))`. -/
theorem natDGCoeffH0EquivInHull_strictNatTrans {U V : DGFunctor C C'}
    (h : ∀ a, DGLinCat.InHull C.units ι a) (hι : (C.full ι).IsLinear)
    [∀ i j : I, Module.Projective k (C.Hom (ι i) (ι j)).V]
    (hneg : NoNegHom (U.restrict ι) (V.restrict ι)) (η : StrictNatTrans U V) (i : I) :
    ((natDGCoeffH0EquivInHull U V h hι hneg (StrictNatTrans.toTowerH0 η)).val i).val =
      (C'.Hom (U.obj (ι i)) (V.obj (ι i))).cls (η.app (ι i)) (η.closed (ι i)) := by
  change ((natCoeffH0ToNatH0 hι (U.restrict ι) (V.restrict ι)
      (natH0Equiv hι (U.restrict ι) (V.restrict ι)
        (((natDGCoeff U V).restrictMap ι).cohomology 0 (StrictNatTrans.toTowerH0 η)))).val i).val =
    _
  rw [StrictNatTrans.restrictMap_toTowerH0]
  rfl

end HullUngraded

section BilinearHullUngraded

variable {C₁ C₂ C' : DGCat k} {I J : Type} {ι₁ : I → C₁.Obj} {ι₂ : J → C₂.Obj}

/-- **Bilinear full rigidity on products of perfect hulls, negative-degree vanishing**
(`F l.307, 1328-1340`). -/
theorem natDGCoeff_tensor_cohomology_eq_zero_of_neg_inHull
    (U V : DGFunctor (C₁.tensor C₂) C')
    (h₁ : ∀ a, DGLinCat.InHull C₁.units ι₁ a) (h₂ : ∀ b, DGLinCat.InHull C₂.units ι₂ b)
    (hι₁ : (C₁.full ι₁).IsLinear) (hι₂ : (C₂.full ι₂).IsLinear)
    [∀ i i' : I, Module.Projective k (C₁.Hom (ι₁ i) (ι₁ i')).V]
    [∀ j j' : J, Module.Projective k (C₂.Hom (ι₂ j) (ι₂ j')).V]
    (hneg : NoNegHom
      (U.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
      (V.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj))))
    {n : ℤ} (hn : n < 0) (c : (natDGCoeff U V).tower.Cohomology n) : c = 0 := by
  let ι₁₂ : I × J → (C₁.tensor C₂).Obj := fun ij => (ι₁ ij.1, ι₂ ij.2)
  have : ∀ p q : I × J, Module.Projective k ((C₁.tensor C₂).Hom (ι₁₂ p) (ι₁₂ q)).V :=
    fun _ _ => Module.Projective.tensorProduct
  exact natDGCoeff_cohomology_eq_zero_of_neg_inHull U V (tensor_inHull h₁ h₂)
    (hι₁.full_tensor hι₂) hneg hn c

/-- **Bilinear full rigidity on products of perfect hulls, `H^0` bijection**
(`F l.307, 1328-1340`): for bilinear dg functors `U V : C₁ ⊗ C₂ → C'` out of the product of
perfect hulls of linear generators `ι₁, ι₂`, `(natDGCoeff U V).tower.H0` is linearly equivalent
to natural families of classes in `H^0 C'(U (ι₁ i, ι₂ j), V (ι₁ i, ι₂ j))`. -/
noncomputable def natDGCoeffTensorH0EquivInHull
    (U V : DGFunctor (C₁.tensor C₂) C')
    (h₁ : ∀ a, DGLinCat.InHull C₁.units ι₁ a) (h₂ : ∀ b, DGLinCat.InHull C₂.units ι₂ b)
    (hι₁ : (C₁.full ι₁).IsLinear) (hι₂ : (C₂.full ι₂).IsLinear)
    [∀ i i' : I, Module.Projective k (C₁.Hom (ι₁ i) (ι₁ i')).V]
    [∀ j j' : J, Module.Projective k (C₂.Hom (ι₂ j) (ι₂ j')).V]
    (hneg : NoNegHom
      (U.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
      (V.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))) :
    (natDGCoeff U V).tower.H0 ≃ₗ[k]
      NatH0 (hι₁.full_tensor hι₂)
        (U.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
        (V.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj))) := by
  let ι₁₂ : I × J → (C₁.tensor C₂).Obj := fun ij => (ι₁ ij.1, ι₂ ij.2)
  have : ∀ p q : I × J, Module.Projective k ((C₁.tensor C₂).Hom (ι₁₂ p) (ι₁₂ q)).V :=
    fun _ _ => Module.Projective.tensorProduct
  exact natDGCoeffH0EquivInHull U V (tensor_inHull h₁ h₂) (hι₁.full_tensor hι₂) hneg

end BilinearHullUngraded

/-! ### Quantum-graded rigidity over a linear source (`QGraded.lean`, `F l.1336-1340`) -/

section QuantumLinear

variable {C C' : DGCat k}

/-- **Quantum-graded natural families of degree-`(0, 0)` cohomology classes**: families
`α (a, i) ∈ H^{0,0} C'(U a, V a)` satisfying `[α (b, j)] ∘ U f = V f ∘ [α (a, i)]` in
`H C'(U a, V b)` for every homogeneous arrow `f : a → b` of bidegree `(0, j - i)`. -/
def QNatH0 (hC : C.IsLinear) (U V : DGFunctor C C') :
    Submodule k (∀ x : C.Obj × ℤ, ↥((C'.Hom (U.obj x.1) (V.obj x.1)).Hdeg 0 0)) where
  carrier := {α | ∀ (x y : C.Obj × ℤ) (f : (C.Hom x.1 y.1).V),
    f ∈ (C.Hom x.1 y.1).deg 0 (y.2 - x.2) →
      preCompH hC U V f (α y).val = postCompH hC U V f (α x).val}
  add_mem' ha hb x y f hf := by
    simp only [Pi.add_apply, Submodule.coe_add, map_add]
    rw [ha x y f hf, hb x y f hf]
  zero_mem' x y f _ := by
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, map_zero]
  smul_mem' c _ ha x y f hf := by
    simp only [Pi.smul_apply, SetLike.val_smul, map_smul]
    rw [ha x y f hf]

/-- The map from degree-`0` cycles of `(qCoeff hC U V).tower` to `QNatH0 hC U V`. -/
def qCoeffCyclesToQNatH0 (hC : C.IsLinear) (U V : DGFunctor C C') :
    (qCoeff hC U V).tower.cycles 0 →ₗ[k] QNatH0 hC U V where
  toFun φ :=
    ⟨fun x =>
      let z : (C'.Hom (U.obj x.1) (V.obj x.1)).V := φ.val 0 x
      have hz : (C'.Hom (U.obj x.1) (V.obj x.1)).d z = 0 :=
        ((qCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp φ.prop.2) x x
          ⟨C.id x.1, by rw [sub_self]; exact C.id_deg x.1⟩).1
      have hdeg : z ∈ (C'.Hom (U.obj x.1) (V.obj x.1)).deg 0 0 := by
        have hx := φ.prop.1 0 x
        rw [Nat.cast_zero, sub_zero] at hx
        have hx' : z ∈ (C'.Hom (U.obj x.1) (V.obj x.1)).deg 0 (x.2 - x.2) := hx
        rwa [sub_self] at hx'
      ⟨(C'.Hom (U.obj x.1) (V.obj x.1)).cls z hz, GComplex.cls_mem_Hdeg _ hz hdeg⟩,
     fun x y f hf => by
      have hn := (qCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp φ.prop.2) x y ⟨f, hf⟩
      let zx : (C'.Hom (U.obj x.1) (V.obj x.1)).V := φ.val 0 x
      let zy : (C'.Hom (U.obj y.1) (V.obj y.1)).V := φ.val 0 y
      have hzx : (C'.Hom (U.obj x.1) (V.obj x.1)).d zx = 0 :=
        ((qCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp φ.prop.2) x x
          ⟨C.id x.1, by rw [sub_self]; exact C.id_deg x.1⟩).1
      have hzy : (C'.Hom (U.obj y.1) (V.obj y.1)).d zy = 0 :=
        ((qCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp φ.prop.2) y y
          ⟨C.id y.1, by rw [sub_self]; exact C.id_deg y.1⟩).1
      exact (preCompH_cls hC U V f zy hzy).trans
        (((C'.Hom (U.obj x.1) (V.obj y.1)).cls_eq_of_sub_eq_d _ _ (φ.val 1 x y ⟨f, hf⟩) hn.2).trans
          (postCompH_cls hC U V f zx hzx).symm)⟩
  map_add' φ ψ := Subtype.ext (funext fun x => Subtype.ext (by
    let z₁ : (C'.Hom (U.obj x.1) (V.obj x.1)).V := φ.val 0 x
    let z₂ : (C'.Hom (U.obj x.1) (V.obj x.1)).V := ψ.val 0 x
    have hz₁ : (C'.Hom (U.obj x.1) (V.obj x.1)).d z₁ = 0 :=
      ((qCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp φ.prop.2) x x
        ⟨C.id x.1, by rw [sub_self]; exact C.id_deg x.1⟩).1
    have hz₂ : (C'.Hom (U.obj x.1) (V.obj x.1)).d z₂ = 0 :=
      ((qCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp ψ.prop.2) x x
        ⟨C.id x.1, by rw [sub_self]; exact C.id_deg x.1⟩).1
    exact GComplex.cls_add (C'.Hom (U.obj x.1) (V.obj x.1)) hz₁ hz₂))
  map_smul' c φ := Subtype.ext (funext fun x => Subtype.ext (by
    let z : (C'.Hom (U.obj x.1) (V.obj x.1)).V := φ.val 0 x
    have hz : (C'.Hom (U.obj x.1) (V.obj x.1)).d z = 0 :=
      ((qCoeff hC U V).natural_of_cocycle (LinearMap.mem_ker.mp φ.prop.2) x x
        ⟨C.id x.1, by rw [sub_self]; exact C.id_deg x.1⟩).1
    exact GComplex.cls_smul (C'.Hom (U.obj x.1) (V.obj x.1)) c hz))

/-- The canonical linear map from `(qCoeff hC U V).tower.H0` to `QNatH0 hC U V`. -/
def qCoeffH0ToQNatH0 (hC : C.IsLinear) (U V : DGFunctor C C') :
    (qCoeff hC U V).tower.H0 →ₗ[k] QNatH0 hC U V where
  toFun := Quotient.lift (qCoeffCyclesToQNatH0 hC U V) fun φ ψ h => by
    have hmem : φ - ψ ∈ (qCoeff hC U V).tower.boundaries 0 :=
      (Submodule.quotientRel_def _).mp h
    obtain ⟨χ, -, hχ⟩ := Submodule.mem_map.mp (Submodule.mem_comap.mp hmem)
    refine Subtype.ext (funext fun x => Subtype.ext ?_)
    let zφ : (C'.Hom (U.obj x.1) (V.obj x.1)).V := φ.val 0 x
    let zψ : (C'.Hom (U.obj x.1) (V.obj x.1)).V := ψ.val 0 x
    have h0 : (C'.Hom (U.obj x.1) (V.obj x.1)).d (χ 0 x) = zφ - zψ := by
      have := congrFun (congrFun hχ 0) x
      rw [Tower.D_zero] at this
      exact this
    exact (C'.Hom (U.obj x.1) (V.obj x.1)).cls_eq_of_sub_eq_d _ _ (χ 0 x) h0
  map_add' a b := Quotient.inductionOn₂ a b fun φ ψ =>
    map_add (qCoeffCyclesToQNatH0 hC U V) φ ψ
  map_smul' c a := Quotient.inductionOn a fun φ =>
    map_smul (qCoeffCyclesToQNatH0 hC U V) c φ

@[simp] theorem qCoeffH0ToQNatH0_classOf (hC : C.IsLinear) (U V : DGFunctor C C')
    (φ : (qCoeff hC U V).tower.cycles 0) (x : C.Obj × ℤ) :
    ((qCoeffH0ToQNatH0 hC U V ((qCoeff hC U V).tower.classOf φ)).val x).val =
      (C'.Hom (U.obj x.1) (V.obj x.1)).cls (φ.val 0 x) ((qCoeff hC U V).natural_of_cocycle
        (LinearMap.mem_ker.mp φ.prop.2) x x
        ⟨C.id x.1, by rw [sub_self]; exact C.id_deg x.1⟩).1 := rfl

variable (hC : C.IsLinear) {U V : DGFunctor C C'}
  [hP : ∀ (a b : C.Obj) (q : ℤ), Module.Projective k ↥((C.Hom a b).deg 0 q)]

/-- **Quantum-graded rigidity on cohomology, vanishing** (`F l.1336-1340`). -/
theorem qCoeff_cohomology_eq_zero_of_neg (h : NoNegHomQ U V) {n : ℤ} (hn : n < 0)
    (c : (qCoeff hC U V).tower.Cohomology n) : c = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact ((qCoeff hC U V).tower.classOf_eq_zero_iff φ).mpr
    (qRigidity_neg hC h hn φ.prop.1 (LinearMap.mem_ker.mp φ.prop.2))

/-- **Quantum-graded rigidity on `H^0`**, linear source: `(qCoeff hC U V).tower.H0` is bijective
to `QNatH0 hC U V`. -/
theorem qCoeffH0ToQNatH0_bijective (h : NoNegHomQ U V) :
    Function.Bijective (qCoeffH0ToQNatH0 hC U V) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    refine ((qCoeff hC U V).tower.classOf_eq_zero_iff φ).mpr
      (qRigidity_unique hC h φ.prop.1 (LinearMap.mem_ker.mp φ.prop.2) fun x => ?_)
    have hx := congrArg (fun z : QNatH0 hC U V => (z.val x).val) hc
    change ((qCoeffH0ToQNatH0 hC U V ((qCoeff hC U V).tower.classOf φ)).val x).val = 0 at hx
    rw [qCoeffH0ToQNatH0_classOf] at hx
    obtain ⟨y₀, hy₀⟩ := ((C'.Hom _ _).cls_eq_zero_iff_exists _ _).mp hx
    have hdeg : φ.val 0 x ∈ (C'.Hom (U.obj x.1) (V.obj x.1)).deg 0 0 := by
      have h0 := φ.prop.1 0 x
      rw [Nat.cast_zero, sub_zero] at h0
      have h0' : (φ.val 0 x : (C'.Hom (U.obj x.1) (V.obj x.1)).V) ∈
          (C'.Hom (U.obj x.1) (V.obj x.1)).deg 0 (x.2 - x.2) := h0
      rwa [sub_self] at h0'
    exact (C'.Hom _ _).exists_primitive_of_mem_deg hdeg y₀ hy₀
  · intro α
    have hrep : ∀ x : C.Obj × ℤ, ∃ (z : (C'.Hom (U.obj x.1) (V.obj x.1)).V)
        (hz : (C'.Hom _ _).d z = 0),
        z ∈ (C'.Hom _ _).deg 0 0 ∧ (C'.Hom _ _).cls z hz = (α.val x).val :=
      fun x => (C'.Hom _ _).exists_cls_of_mem_Hdeg (α.val x).prop
    choose z hdz hz hcls using hrep
    have hnat : ∀ (x y : C.Obj × ℤ) (f : (C.Hom x.1 y.1).V),
        f ∈ (C.Hom x.1 y.1).deg 0 (y.2 - x.2) →
        ∃ w ∈ (C'.Hom (U.obj x.1) (V.obj y.1)).deg (-1) (y.2 - x.2),
          (C'.Hom (U.obj x.1) (V.obj y.1)).d w =
            (C'.comp _ _ _).f (z y ⊗ₜ (U.map x.1 y.1).f f) -
              (C'.comp _ _ _).f ((V.map x.1 y.1).f f ⊗ₜ z x) := by
      intro x y f hf
      have heq := α.prop x y f hf
      rw [← hcls y, ← hcls x, preCompH_cls, postCompH_cls] at heq
      have h1 : comp₂ C'.toLin _ _ _ (z y) ((U.map x.1 y.1).f f) ∈
          (C'.Hom _ _).deg 0 (y.2 - x.2) := by
        have := comp₂_mem_deg C' (hz y) ((U.map x.1 y.1).deg_le 0 _ hf)
        rwa [zero_add, zero_add] at this
      have h2 : comp₂ C'.toLin _ _ _ ((V.map x.1 y.1).f f) (z x) ∈
          (C'.Hom _ _).deg 0 (y.2 - x.2) := by
        have := comp₂_mem_deg C' ((V.map x.1 y.1).deg_le 0 _ hf) (hz x)
        rwa [zero_add, add_zero] at this
      exact ((C'.Hom _ _).cls_eq_iff_deg _ _ h1 h2).mp heq
    obtain ⟨φ, hφ, hD, hφ0⟩ := qRigidity_exists hC h z hz hdz hnat
    refine ⟨(qCoeff hC U V).tower.classOf
        ⟨φ, Submodule.mem_inf.mpr ⟨hφ, LinearMap.mem_ker.mpr hD⟩⟩, ?_⟩
    refine Subtype.ext (funext fun x => Subtype.ext ?_)
    rw [qCoeffH0ToQNatH0_classOf]
    exact ((C'.Hom _ _).cls_congr _ (hdz x) (congrFun hφ0 x)).trans (hcls x)

/-- Linear equivalence `(qCoeff hC U V).tower.H0 ≃ₗ[k] QNatH0 hC U V` over a linear source. -/
noncomputable def qCoeffH0Equiv (h : NoNegHomQ U V) :
    (qCoeff hC U V).tower.H0 ≃ₗ[k] QNatH0 hC U V :=
  LinearEquiv.ofBijective (qCoeffH0ToQNatH0 hC U V) (qCoeffH0ToQNatH0_bijective hC h)

end QuantumLinear

/-! ### Quantum-graded dg tower and perfect-hull rigidity (`F l.1336-1340`) -/

end Strict

namespace DGCat

open Strict GComplex

/-- **Quantum-graded dg linear category** `C.toGrDGLin`: objects `(a, i) : C.Obj × ℤ` (formal
quantum shifts), arrows `(a, i) → (b, j)` the arrows of quantum degree `j - i` (all homological
degrees together), graded by homological degree. -/
noncomputable abbrev toGrDGLin (C : DGCat k) : DGLinCat k where
  Obj := C.Obj × ℤ
  Hom x y := ↥((C.Hom x.1 y.1).qPart (y.2 - x.2))
  comp x y z := LinearMap.mk₂ k
    (fun g f => ⟨comp₂ C.toLin x.1 y.1 z.1 g.val f.val, by
      have := (C.comp x.1 y.1 z.1).tmul_mem_qPart g.property f.property
      rwa [sub_add_sub_cancel] at this⟩)
    (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (by simp))
    (fun _ _ _ => Subtype.ext (by simp))
  assoc f g h := Subtype.ext (C.assoc _ _ _ _ f.val g.val h.val)
  dH x y := (C.Hom x.1 y.1).d.restrict fun _ hf => d_mem_qPart _ hf
  odd x y := (C.Hom x.1 y.1).oddProj.restrict fun _ hf => oddProj_mem_qPart _ hf
  degH x y t := ((C.Hom x.1 y.1).deg t (y.2 - x.2)).comap (Submodule.subtype _)
  dH_dH x y f := Subtype.ext ((C.Hom x.1 y.1).d_d f.val)
  odd_odd x y f := Subtype.ext ((C.Hom x.1 y.1).oddProj_oddProj f.val)
  odd_dH x y f := Subtype.ext ((C.Hom x.1 y.1).oddProj_d f.val)
  odd_comp x y z g f := Subtype.ext (oddProj_comp₂ C g.val f.val)
  dH_comp x y z g f := Subtype.ext (by
    change (C.Hom x.1 z.1).d (comp₂ C.toLin x.1 y.1 z.1 g.val f.val) =
      comp₂ C.toLin x.1 y.1 z.1 ((C.Hom y.1 z.1).d g.val) f.val +
        comp₂ C.toLin x.1 y.1 z.1 (g.val - (2 : k) • (C.Hom y.1 z.1).oddProj g.val)
          ((C.Hom x.1 y.1).d f.val)
    rw [← sgn_eq_oddProj]
    exact d_comp₂ C g.val f.val)
  dH_deg x y p f hf := (C.Hom x.1 y.1).d_deg p _ f.val hf
  odd_deg x y p f hf := by
    have hf' : f.val ∈ (C.Hom x.1 y.1).deg p (y.2 - x.2) := hf
    change (C.Hom x.1 y.1).oddProj f.val ∈ (C.Hom x.1 y.1).deg p (y.2 - x.2)
    rw [(C.Hom x.1 y.1).oddProj_of_mem hf']
    split_ifs
    · exact zero_mem _
    · exact hf'
  comp_deg x y z p q g hg f hf := by
    have := comp₂_mem_deg C hg hf
    rwa [sub_add_sub_cancel] at this

theorem toGrDGLin_sgn (C : DGCat k) {x y : C.Obj × ℤ} (f : C.toGrDGLin.Hom x y) :
    (C.toGrDGLin.sgn x y f).val = (C.Hom x.1 y.1).sgn f.val := by
  change f.val - (2 : k) • (C.Hom x.1 y.1).oddProj f.val = _
  rw [sgn_eq_oddProj]

/-- The identities of `C` as units of `C.toGrDGLin`. -/
noncomputable def grUnits (C : DGCat k) : C.toGrDGLin.toLinCat.Units where
  one x := ⟨C.id x.1, by rw [sub_self]; exact Submodule.mem_iSup_of_mem 0 (C.id_deg x.1)⟩
  one_comp f := Subtype.ext (C.id_comp _ _ f.val)
  comp_one f := Subtype.ext (C.comp_id _ _ f.val)

theorem grUnits_one_mem (C : DGCat k) (x : C.toGrDGLin.Obj) :
    C.grUnits.one x ∈ C.toGrDGLin.degH x x 0 := by
  change C.id x.1 ∈ (C.Hom x.1 x.1).deg 0 (x.2 - x.2)
  rw [sub_self]
  exact C.id_deg x.1

theorem toGrDGLin_full (C : DGCat k) {I : Type} (ι : I → C.Obj) :
    (C.full ι).toGrDGLin = C.toGrDGLin.full (fun iq : I × ℤ => (ι iq.1, iq.2)) := rfl

theorem IsLinear.grDegree0 {C : DGCat k} (hC : C.IsLinear) : C.toGrDGLin.Degree0 where
  dH_eq x y f := Subtype.ext (hC.d_eq_zero x.1 y.1 f.val)
  odd_eq x y f := Subtype.ext (oddProj_of_mem_hPart_zero _ (hC.mem_hPart x.1 y.1 f.val))
  deg_zero x y f := mem_deg_of_mem_hPart_qPart _ (hC.mem_hPart x.1 y.1 f.val) f.property
  eq_zero x y _ f hp hf := Subtype.ext
    (eq_zero_of_mem_hPart _ (Submodule.mem_iSup_of_mem _ hf) (hC.mem_hPart x.1 y.1 f.val) hp)

/-- Left slice functor on quantum-graded dg linear categories: `(a, q) ↦ ((a, b), q)`. -/
noncomputable def tensorSliceLeftGr (C D : DGCat k) (b : D.Obj) :
    DGLinCat.HullFunctor C.toGrDGLin (C.tensor D).toGrDGLin C.grUnits (C.tensor D).grUnits where
  obj x := ((x.1, b), x.2)
  map x y :=
    { toFun := fun f => ⟨((tensorSliceLeft C D b).map x.1 y.1).f f.val, by
        have := (GComplex.Hom.id ((C.Hom x.1 y.1).tensor (D.Hom b b))).tmul_mem_qPart
          f.property (Submodule.mem_iSup_of_mem 0 (D.id_deg b))
        rwa [add_zero] at this⟩
      map_add' := fun f g => Subtype.ext (map_add _ f.val g.val)
      map_smul' := fun c f => Subtype.ext (map_smul _ c f.val) }
  map_comp _ _ _ g f := Subtype.ext ((tensorSliceLeft C D b).map_comp _ _ _ f.val g.val)
  map_one _ := Subtype.ext ((tensorSliceLeft C D b).map_id _)
  map_dH _ _ f := Subtype.ext (LinearMap.congr_fun ((tensorSliceLeft C D b).map _ _).comm f.val)
  map_odd _ _ f := Subtype.ext (((tensorSliceLeft C D b).map _ _).map_oddProj f.val)
  map_deg _ _ _ f hf := ((tensorSliceLeft C D b).map _ _).deg_le _ _ hf

/-- Right slice functor on quantum-graded dg linear categories: `(b, q) ↦ ((a, b), q)`. -/
noncomputable def tensorSliceRightGr (C D : DGCat k) (a : C.Obj) :
    DGLinCat.HullFunctor D.toGrDGLin (C.tensor D).toGrDGLin D.grUnits (C.tensor D).grUnits where
  obj y := ((a, y.1), y.2)
  map x y :=
    { toFun := fun g => ⟨((tensorSliceRight C D a).map x.1 y.1).f g.val, by
        have := (GComplex.Hom.id ((C.Hom a a).tensor (D.Hom x.1 y.1))).tmul_mem_qPart
          (Submodule.mem_iSup_of_mem 0 (C.id_deg a)) g.property
        rwa [zero_add] at this⟩
      map_add' := fun f g => Subtype.ext (map_add _ f.val g.val)
      map_smul' := fun c f => Subtype.ext (map_smul _ c f.val) }
  map_comp _ _ _ g f := Subtype.ext ((tensorSliceRight C D a).map_comp _ _ _ f.val g.val)
  map_one _ := Subtype.ext ((tensorSliceRight C D a).map_id _)
  map_dH _ _ f := Subtype.ext (LinearMap.congr_fun ((tensorSliceRight C D a).map _ _).comm f.val)
  map_odd _ _ f := Subtype.ext (((tensorSliceRight C D a).map _ _).map_oddProj f.val)
  map_deg _ _ _ f hf := ((tensorSliceRight C D a).map _ _).deg_le _ _ hf

/-- **Quantum-graded perfect hulls of a tensor product**: if every `(a, q)` of `C.toGrDGLin` lies
in the hull of `ι₁ × ℤ` and every `(b, q)` of `D.toGrDGLin` lies in the hull of `ι₂ × ℤ`, then
every `((a, b), q)` lies in the hull of `(ι₁ × ι₂) × ℤ`. -/
theorem tensor_inHull_gr {C D : DGCat k} {I J : Type} {ι₁ : I → C.Obj} {ι₂ : J → D.Obj}
    (h₁ : ∀ x : C.Obj × ℤ, DGLinCat.InHull C.grUnits (fun iq : I × ℤ => (ι₁ iq.1, iq.2)) x)
    (h₂ : ∀ y : D.Obj × ℤ, DGLinCat.InHull D.grUnits (fun jq : J × ℤ => (ι₂ jq.1, jq.2)) y)
    (p : (C.tensor D).Obj × ℤ) :
    DGLinCat.InHull (C.tensor D).grUnits
      (fun ijq : (I × J) × ℤ => (((ι₁ ijq.1.1, ι₂ ijq.1.2) : (C.tensor D).Obj), ijq.2)) p := by
  obtain ⟨⟨a, b⟩, q⟩ := p
  have hA := (h₁ (a, q)).map (tensorSliceLeftGr C D b)
  refine hA.trans fun iq => ?_
  have hB := (h₂ (b, iq.2)).map (tensorSliceRightGr C D (ι₁ iq.1))
  refine hB.trans fun jq => ?_
  exact DGLinCat.InHull.gen (u := (C.tensor D).grUnits)
    (ι := fun ijq : (I × J) × ℤ => (((ι₁ ijq.1.1, ι₂ ijq.1.2) : (C.tensor D).Obj), ijq.2))
    ((iq.1, jq.1), jq.2)

end DGCat

namespace Strict

open DGCat GComplex Fam

section QuantumDG

variable {C C' : DGCat k}

/-- **The quantum-graded dg bimodule of two dg functors** over an arbitrary dg source `C`:
`B (a, i) (b, j) = C'(U a, V b)` with `deg (a, i) (b, j) t = C'(U a, V b)^{t, j - i}`. -/
noncomputable def qDGCoeff (U V : DGFunctor C C') : DGCoeff C.toGrDGLin where
  B x := { X := fun y => (C'.Hom (U.obj x.1) (V.obj y.1)).V }
  l x {y y'} := (comp₂ C'.toLin (U.obj x.1) (V.obj y.1) (V.obj y'.1)).comp
    ((V.map y.1 y'.1).f ∘ₗ Submodule.subtype _)
  r {x x'} y := (comp₂ C'.toLin (U.obj x.1) (U.obj x'.1) (V.obj y.1)).flip.comp
    ((U.map x.1 x'.1).f ∘ₗ Submodule.subtype _)
  d x y := (C'.Hom (U.obj x.1) (V.obj y.1)).d
  sgn x y := (C'.Hom (U.obj x.1) (V.obj y.1)).sgn
  deg x y t := (C'.Hom (U.obj x.1) (V.obj y.1)).deg t (y.2 - x.2)
  l_l x _ _ _ g g' z := by
    change comp₂ C'.toLin _ _ _ ((V.map _ _).f g'.val)
        (comp₂ C'.toLin _ _ _ ((V.map _ _).f g.val) z) =
      comp₂ C'.toLin _ _ _ ((V.map _ _).f (comp₂ C.toLin _ _ _ g'.val g.val)) z
    rw [comp₂_apply C, V.map_comp, ← comp₂_apply C', comp₂_assoc]
  r_r _ f f' z := by
    change comp₂ C'.toLin _ _ _
        (comp₂ C'.toLin _ _ _ z ((U.map _ _).f f'.val)) ((U.map _ _).f f.val) =
      comp₂ C'.toLin _ _ _ z ((U.map _ _).f (comp₂ C.toLin _ _ _ f'.val f.val))
    rw [comp₂_apply C, U.map_comp, ← comp₂_apply C', comp₂_assoc]
  l_r _ _ _ := (comp₂_assoc C'.toLin _ _ _).symm
  d_d _ _ z := (C'.Hom _ _).d_d z
  sgn_sgn _ _ z := (C'.Hom _ _).sgn_sgn z
  d_sgn _ _ z := (C'.Hom _ _).d_sgn z
  sgn_l _ _ _ g z := by
    change (C'.Hom _ _).sgn (comp₂ C'.toLin _ _ _ ((V.map _ _).f g.val) z) =
      comp₂ C'.toLin _ _ _ ((V.map _ _).f (C.toGrDGLin.sgn _ _ g).val) ((C'.Hom _ _).sgn z)
    rw [C.toGrDGLin_sgn, (V.map _ _).sgn_apply]
    exact C'.sgn_compL _ _ _ _ _
  sgn_r _ f z := by
    change (C'.Hom _ _).sgn (comp₂ C'.toLin _ _ _ z ((U.map _ _).f f.val)) =
      comp₂ C'.toLin _ _ _ ((C'.Hom _ _).sgn z) ((U.map _ _).f (C.toGrDGLin.sgn _ _ f).val)
    rw [C.toGrDGLin_sgn, (U.map _ _).sgn_apply]
    exact C'.sgn_compL _ _ _ _ _
  d_l _ _ _ g z := by
    change (C'.Hom _ _).d (comp₂ C'.toLin _ _ _ ((V.map _ _).f g.val) z) =
      comp₂ C'.toLin _ _ _ ((V.map _ _).f ((C.Hom _ _).d g.val)) z +
        comp₂ C'.toLin _ _ _ ((V.map _ _).f (C.toGrDGLin.sgn _ _ g).val) ((C'.Hom _ _).d z)
    rw [C.toGrDGLin_sgn, (V.map _ _).sgn_apply, (V.map _ _).comm_apply]
    exact d_comp₂ C' _ _
  d_r _ f z := by
    change (C'.Hom _ _).d (comp₂ C'.toLin _ _ _ z ((U.map _ _).f f.val)) =
      comp₂ C'.toLin _ _ _ ((C'.Hom _ _).d z) ((U.map _ _).f f.val) +
        comp₂ C'.toLin _ _ _ ((C'.Hom _ _).sgn z) ((U.map _ _).f ((C.Hom _ _).d f.val))
    rw [(U.map _ _).comm_apply]
    exact d_comp₂ C' _ _
  d_deg _ _ _ z hz := (C'.Hom _ _).d_deg _ _ z hz
  sgn_deg _ _ _ z hz := (C'.Hom _ _).sgn_mem hz
  l_deg _ _ _ g _ _ hg z hz := by
    have := comp₂_mem_deg C' ((V.map _ _).deg_le _ _ hg) hz
    rwa [sub_add_sub_cancel] at this
  r_deg _ f _ _ hf z hz := by
    have := comp₂_mem_deg C' hz ((U.map _ _).deg_le _ _ hf)
    rw [add_comm, sub_add_sub_cancel] at this
    exact this

theorem qDGCoeff_unital (U V : DGFunctor C C') : (qDGCoeff U V).Unital C.grUnits where
  l_one x y z := by
    let z' : (C'.Hom (U.obj x.1) (V.obj y.1)).V := z
    change (C'.comp (U.obj x.1) (V.obj y.1) (V.obj y.1)).f ((V.map y.1 y.1).f (C.id y.1) ⊗ₜ z') = z'
    rw [V.map_id, C'.id_comp]
  r_one x y z := by
    let z' : (C'.Hom (U.obj x.1) (V.obj y.1)).V := z
    change (C'.comp (U.obj x.1) (U.obj x.1) (V.obj y.1)).f (z' ⊗ₜ (U.map x.1 x.1).f (C.id x.1)) = z'
    rw [U.map_id, C'.comp_id]

theorem qDGCoeff_restrict {I : Type} (U V : DGFunctor C C') (ι : I → C.Obj) :
    (qDGCoeff U V).restrict (fun iq : I × ℤ => (ι iq.1, iq.2)) =
      qDGCoeff (U.restrict ι) (V.restrict ι) := rfl

section QuantumLinearComparison

/-- View an object of `C.toGrDGLin` as an object of `C.grLin`. -/
def asGr (x : C.Obj × ℤ) : C.grLin.Obj := x

/-- View an object of `C.grLin` as an object of `C.toGrDGLin`. -/
def ofGr (x : C.grLin.Obj) : C.Obj × ℤ := x

theorem ofGr_asGr (x : C.Obj × ℤ) : ofGr (asGr x) = x := rfl

theorem asGr_ofGr (x : C.grLin.Obj) : asGr (ofGr x) = x := rfl

/-- Over a linear dg category, `C.toGrDGLin.Hom x y` and `C.grLin.Hom (asGr x) (asGr y)` are the
same submodule of `(C.Hom x.1 y.1).V`. -/
def grHomEquiv (hC : C.IsLinear) (x y : C.Obj × ℤ) :
    C.toGrDGLin.toLinCat.Hom x y ≃ₗ[k] C.grLin.Hom (asGr x) (asGr y) where
  toFun f := ⟨f.val, mem_deg_of_mem_hPart_qPart _ (hC.mem_hPart x.1 y.1 f.val) f.property⟩
  invFun f := ⟨f.val, Submodule.mem_iSup_of_mem 0 f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Transport `s`-step cochains along `grHomEquiv`. -/
noncomputable def grTransport (hC : C.IsLinear) (U V : DGFunctor C C') (x : C.Obj × ℤ) :
    ∀ s (y : C.Obj × ℤ),
      ((((qDGCoeff U V).toCoeff hC.grDegree0).B x).iter s).X y ≃ₗ[k]
        (((qCoeff hC U V).B (asGr x)).iter s).X (asGr y)
  | 0, _ => LinearEquiv.refl k _
  | s + 1, y =>
    { toFun := fun φ y' => (grTransport hC U V x s (ofGr y')).toLinearMap ∘ₗ φ (ofGr y') ∘ₗ
        (grHomEquiv hC y (ofGr y')).symm.toLinearMap
      invFun := fun ψ y' => (grTransport hC U V x s y').symm.toLinearMap ∘ₗ ψ (asGr y') ∘ₗ
        (grHomEquiv hC y y').toLinearMap
      map_add' := fun φ ψ => by
        funext y'; ext f; exact map_add (grTransport hC U V x s (ofGr y')) _ _
      map_smul' := fun c φ => by
        funext y'; ext f; exact map_smul (grTransport hC U V x s (ofGr y')) c _
      left_inv := fun φ => funext fun y' => LinearMap.ext fun f => by
        change (grTransport hC U V x s y').symm
          (grTransport hC U V x s y' (φ y' ((grHomEquiv hC y y').symm (grHomEquiv hC y y' f)))) =
          φ y' f
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      right_inv := fun ψ => funext fun y' => LinearMap.ext fun f => by
        obtain ⟨y₀, rfl⟩ : ∃ y₀, asGr y₀ = y' := ⟨ofGr y', rfl⟩
        change (grTransport hC U V x s y₀)
          ((grTransport hC U V x s y₀).symm
            (ψ (asGr y₀) (grHomEquiv hC y y₀ ((grHomEquiv hC y y₀).symm f)))) = ψ (asGr y₀) f
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] }

theorem grTransport_succ_apply (hC : C.IsLinear) (U V : DGFunctor C C') (x : C.Obj × ℤ)
    (s : ℕ) (y : C.Obj × ℤ)
    (φ : ((((qDGCoeff U V).toCoeff hC.grDegree0).B x).iter (s + 1)).X y)
    (y' : C.grLin.Obj) (f : C.grLin.Hom (asGr y) y') :
    grTransport hC U V x (s + 1) y φ y' f =
      grTransport hC U V x s (ofGr y') (φ (ofGr y') ((grHomEquiv hC y (ofGr y')).symm f)) := rfl

theorem grTransport_iterMap (hC : C.IsLinear) (U V : DGFunctor C C') {x₁ x₂ : C.Obj × ℤ}
    (r : ∀ y : C.Obj × ℤ,
      (C'.Hom (U.obj x₁.1) (V.obj y.1)).V →ₗ[k] (C'.Hom (U.obj x₂.1) (V.obj y.1)).V) :
    ∀ s (y : C.Obj × ℤ) (φ : ((((qDGCoeff U V).toCoeff hC.grDegree0).B x₁).iter s).X y),
      grTransport hC U V x₂ s y (iterMap (C := C.toGrDGLin.toLinCat) r s y φ) =
        iterMap (C := C.grLin) (fun y' => r (ofGr y')) s (asGr y) (grTransport hC U V x₁ s y φ)
  | 0, _, _ => rfl
  | s + 1, y, φ => funext fun y' => LinearMap.ext fun f =>
    grTransport_iterMap hC U V r s (ofGr y') (φ (ofGr y') ((grHomEquiv hC y (ofGr y')).symm f))

theorem grTransport_Ds (hC : C.IsLinear) (U V : DGFunctor C C') (x : C.Obj × ℤ) :
    ∀ s (y : C.Obj × ℤ) (φ : ((((qDGCoeff U V).toCoeff hC.grDegree0).B x).iter s).X y),
      grTransport hC U V x (s + 1) y (((qDGCoeff U V).toCoeff hC.grDegree0).Ds x s y φ) =
        (qCoeff hC U V).Ds (asGr x) s (asGr y) (grTransport hC U V x s y φ)
  | 0, _, _ => funext fun _ => LinearMap.ext fun _ => rfl
  | s + 1, y, φ => funext fun y' => LinearMap.ext fun f => by
    let P1 : ((((qDGCoeff U V).toCoeff hC.grDegree0).B x).iter (s + 1)).X (ofGr y') :=
      ((((qDGCoeff U V).toCoeff hC.grDegree0).B x).iter s).pre
        ((grHomEquiv hC y (ofGr y')).symm f) φ
    let P2 : (((qCoeff hC U V).B (asGr x)).iter (s + 1)).X y' :=
      (((qCoeff hC U V).B (asGr x)).iter s).pre f (grTransport hC U V x (s + 1) y φ)
    change grTransport hC U V x (s + 1) (ofGr y')
        (-(P1 + ((qDGCoeff U V).toCoeff hC.grDegree0).Ds x s (ofGr y')
            (φ (ofGr y') ((grHomEquiv hC y (ofGr y')).symm f)))) =
      -(P2 + (qCoeff hC U V).Ds (asGr x) s y' (grTransport hC U V x (s + 1) y φ y' f))
    rw [map_neg, map_add, grTransport_Ds hC U V x s (ofGr y')]
    rfl

theorem grTransport_mem (hC : C.IsLinear) (U V : DGFunctor C C') (x : C.Obj × ℤ) (t : ℤ) :
    ∀ s (y : C.Obj × ℤ) (φ : ((((qDGCoeff U V).toCoeff hC.grDegree0).B x).iter s).X y),
      φ ∈ iterSub (C := C.toGrDGLin.toLinCat) (fun y' => (qDGCoeff U V).deg x y' t) s y ↔
        grTransport hC U V x s y φ ∈
          iterSub (C := C.grLin) (fun y' => (qCoeff hC U V).deg (asGr x) y' t) s (asGr y)
  | 0, _, _ => Iff.rfl
  | s + 1, y, φ =>
    ⟨fun h y' _ => (grTransport_mem hC U V x t s (ofGr y') _).mp (h (ofGr y') _),
     fun h y' f => (grTransport_mem hC U V x t s y' _).mpr (by
      have h' : grTransport hC U V x s y'
          (φ y' ((grHomEquiv hC y y').symm (grHomEquiv hC y y' f))) ∈
          iterSub (C := C.grLin) (fun y' => (qCoeff hC U V).deg (asGr x) y' t) s (asGr y') :=
        h (asGr y') (grHomEquiv hC y y' f)
      rwa [LinearEquiv.symm_apply_apply] at h')⟩

/-- Forward comparison `Tower.Map` between `((qDGCoeff U V).toCoeff hC.grDegree0).tower` and
`(qCoeff hC U V).tower`. -/
noncomputable def qCoeffTransportMap (hC : C.IsLinear) (U V : DGFunctor C C') :
    Tower.Map ((qDGCoeff U V).toCoeff hC.grDegree0).tower (qCoeff hC U V).tower where
  f s :=
    { toFun := fun φ x => grTransport hC U V (ofGr x) s (ofGr x) (φ (ofGr x))
      map_add' := fun φ ψ => funext fun x => map_add (grTransport hC U V (ofGr x) s (ofGr x)) _ _
      map_smul' := fun c φ => funext fun x =>
        map_smul (grTransport hC U V (ofGr x) s (ofGr x)) c _ }
  f_d s φ := funext fun x =>
    grTransport_iterMap hC U V ((qDGCoeff U V).d (ofGr x)) s (ofGr x) (φ (ofGr x))
  f_δ s φ := funext fun x => by
    change grTransport hC U V (ofGr x) (s + 1) (ofGr x)
        (((qDGCoeff U V).toCoeff hC.grDegree0).δ0 s φ (ofGr x) +
          ((qDGCoeff U V).toCoeff hC.grDegree0).δ1 s φ (ofGr x)) =
      (qCoeff hC U V).δ0 s _ x + (qCoeff hC U V).δ1 s _ x
    rw [map_add]
    congr 1
    · funext x'; ext f
      exact grTransport_iterMap hC U V
        (((qDGCoeff U V).toCoeff hC.grDegree0).rho ((grHomEquiv hC (ofGr x) (ofGr x')).symm f))
        s (ofGr x') (φ (ofGr x'))
    · exact grTransport_Ds hC U V (ofGr x) s (ofGr x) (φ (ofGr x))
  f_deg s t φ hφ x := (grTransport_mem hC U V (ofGr x) t s (ofGr x) (φ (ofGr x))).mp (hφ (ofGr x))

/-- Inverse comparison `Tower.Map` between `(qCoeff hC U V).tower` and
`((qDGCoeff U V).toCoeff hC.grDegree0).tower`. -/
noncomputable def qCoeffTransportMapInv (hC : C.IsLinear) (U V : DGFunctor C C') :
    Tower.Map (qCoeff hC U V).tower ((qDGCoeff U V).toCoeff hC.grDegree0).tower where
  f s :=
    { toFun := fun ψ x => (grTransport hC U V x s x).symm (ψ (asGr x))
      map_add' := fun ψ₁ ψ₂ => funext fun x => map_add (grTransport hC U V x s x).symm _ _
      map_smul' := fun c ψ => funext fun x => map_smul (grTransport hC U V x s x).symm c _ }
  f_d s ψ := funext fun x => (grTransport hC U V x s x).injective (by
    change grTransport hC U V x s x
        ((grTransport hC U V x s x).symm (((qCoeff hC U V).dv s ψ) (asGr x))) =
      grTransport hC U V x s x
        (((qDGCoeff U V).toCoeff hC.grDegree0).dv s
          (fun y => (grTransport hC U V y s y).symm (ψ (asGr y))) x)
    rw [LinearEquiv.apply_symm_apply]
    have hF := congrFun ((qCoeffTransportMap hC U V).f_d s
      (fun y => (grTransport hC U V y s y).symm (ψ (asGr y)))) (asGr x)
    have heq : (fun y : C.grLin.Obj =>
        grTransport hC U V (ofGr y) s (ofGr y)
          ((grTransport hC U V (ofGr y) s (ofGr y)).symm (ψ y))) = ψ :=
      funext fun y => LinearEquiv.apply_symm_apply _ _
    exact (congrFun (congrArg ((qCoeff hC U V).dv s) heq.symm) (asGr x)).trans hF.symm)
  f_δ s ψ := funext fun x => (grTransport hC U V x (s + 1) x).injective (by
    change grTransport hC U V x (s + 1) x
        ((grTransport hC U V x (s + 1) x).symm (((qCoeff hC U V).δ s ψ) (asGr x))) =
      grTransport hC U V x (s + 1) x
        (((qDGCoeff U V).toCoeff hC.grDegree0).δ s
          (fun y => (grTransport hC U V y s y).symm (ψ (asGr y))) x)
    rw [LinearEquiv.apply_symm_apply]
    have hF := congrFun ((qCoeffTransportMap hC U V).f_δ s
      (fun y => (grTransport hC U V y s y).symm (ψ (asGr y)))) (asGr x)
    have heq : (fun y : C.grLin.Obj =>
        grTransport hC U V (ofGr y) s (ofGr y)
          ((grTransport hC U V (ofGr y) s (ofGr y)).symm (ψ y))) = ψ :=
      funext fun y => LinearEquiv.apply_symm_apply _ _
    exact (congrFun (congrArg ((qCoeff hC U V).δ s) heq.symm) (asGr x)).trans hF.symm)
  f_deg s t ψ hψ x := (grTransport_mem hC U V x t s x _).mpr (by
    change grTransport hC U V x s x ((grTransport hC U V x s x).symm (ψ (asGr x))) ∈ _
    rw [LinearEquiv.apply_symm_apply]; exact hψ (asGr x))

/-- **Comparison on cohomology** (quantum-graded): over a linear dg category, the quantum-graded
dg tower `(qDGCoeff U V).tower` has the cohomology of `(qCoeff hC U V).tower` in every degree. -/
noncomputable def qDGCoeffCohomologyEquiv (hC : C.IsLinear) (U V : DGFunctor C C') (n : ℤ) :
    (qDGCoeff U V).tower.Cohomology n ≃ₗ[k] (qCoeff hC U V).tower.Cohomology n :=
  ((qDGCoeff U V).cohomologyEquiv hC.grDegree0 n).trans
    { __ := (qCoeffTransportMap hC U V).cohomology n
      invFun := (qCoeffTransportMapInv hC U V).cohomology n
      left_inv := fun c => by
        obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; apply Subtype.ext; funext s x
        exact (grTransport hC U V x s x).symm_apply_apply (φ.val s x)
      right_inv := fun c => by
        obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        congr 1; apply Subtype.ext; funext s x
        exact (grTransport hC U V (ofGr x) s (ofGr x)).apply_symm_apply (ψ.val s x) }

end QuantumLinearComparison

/-- **Quantum-graded generator reduction** on perfect hulls in `C.toGrDGLin`. -/
theorem qDGCoeff_restrictMap_cohomology_bijective {I : Type} (U V : DGFunctor C C')
    {ι : I → C.Obj}
    (h : ∀ x : C.Obj × ℤ, DGLinCat.InHull C.grUnits (fun iq : I × ℤ => (ι iq.1, iq.2)) x)
    (n : ℤ) :
    Function.Bijective
      (((qDGCoeff U V).restrictMap (fun iq : I × ℤ => (ι iq.1, iq.2))).cohomology n) :=
  DGCoeff.restrictMap_cohomology_bijective_inHull (qDGCoeff_unital U V) C.grUnits_one_mem h n

/-- **Quantum-graded full rigidity on perfect hulls, negative-degree vanishing**
(`F l.1328-1340`). -/
theorem qDGCoeff_cohomology_eq_zero_of_neg_inHull {I : Type} (U V : DGFunctor C C')
    {ι : I → C.Obj}
    (h : ∀ x : C.Obj × ℤ, DGLinCat.InHull C.grUnits (fun iq : I × ℤ => (ι iq.1, iq.2)) x)
    (hι : (C.full ι).IsLinear)
    [∀ (i j : I) (q : ℤ), Module.Projective k ↥((C.Hom (ι i) (ι j)).deg 0 q)]
    (hneg : NoNegHomQ (U.restrict ι) (V.restrict ι)) {n : ℤ} (hn : n < 0)
    (c : (qDGCoeff U V).tower.Cohomology n) : c = 0 := by
  let e : (qDGCoeff U V).tower.Cohomology n ≃ₗ[k]
      (qCoeff hι (U.restrict ι) (V.restrict ι)).tower.Cohomology n :=
    (LinearEquiv.ofBijective _ (qDGCoeff_restrictMap_cohomology_bijective U V h n)).trans
      (qDGCoeffCohomologyEquiv hι (U.restrict ι) (V.restrict ι) n)
  exact e.injective ((qCoeff_cohomology_eq_zero_of_neg hι hneg hn (e c)).trans (map_zero e).symm)

/-- **Quantum-graded full rigidity on perfect hulls, `H^0` bijection** (`F l.1328-1340`). -/
noncomputable def qDGCoeffH0EquivInHull {I : Type} (U V : DGFunctor C C')
    {ι : I → C.Obj}
    (h : ∀ x : C.Obj × ℤ, DGLinCat.InHull C.grUnits (fun iq : I × ℤ => (ι iq.1, iq.2)) x)
    (hι : (C.full ι).IsLinear)
    [∀ (i j : I) (q : ℤ), Module.Projective k ↥((C.Hom (ι i) (ι j)).deg 0 q)]
    (hneg : NoNegHomQ (U.restrict ι) (V.restrict ι)) :
    (qDGCoeff U V).tower.H0 ≃ₗ[k] QNatH0 hι (U.restrict ι) (V.restrict ι) :=
  (LinearEquiv.ofBijective _ (qDGCoeff_restrictMap_cohomology_bijective U V h 0)).trans
    ((qDGCoeffCohomologyEquiv hι (U.restrict ι) (V.restrict ι) 0).trans
      (qCoeffH0Equiv hι hneg))

end QuantumDG

section BilinearHullQuantum

variable {C₁ C₂ C' : DGCat k} {I J : Type} {ι₁ : I → C₁.Obj} {ι₂ : J → C₂.Obj}

theorem tensor_deg_projective (hι₁ : (C₁.full ι₁).IsLinear) (hι₂ : (C₂.full ι₂).IsLinear)
    [∀ (i i' : I) (q : ℤ), Module.Projective k ↥((C₁.Hom (ι₁ i) (ι₁ i')).deg 0 q)]
    [∀ (j j' : J) (q : ℤ), Module.Projective k ↥((C₂.Hom (ι₂ j) (ι₂ j')).deg 0 q)]
    (p q : I × J) (r : ℤ) :
    Module.Projective k ↥(((C₁.tensor C₂).Hom (ι₁ p.1, ι₂ p.2) (ι₁ q.1, ι₂ q.2)).deg 0 r) := by
  have : Module.Projective k (C₁.Hom (ι₁ p.1) (ι₁ q.1)).V :=
    GComplex.projective_of_hPart_zero _ (hι₁.mem_hPart p.1 q.1)
  have : Module.Projective k (C₂.Hom (ι₂ p.2) (ι₂ q.2)).V :=
    GComplex.projective_of_hPart_zero _ (hι₂.mem_hPart p.2 q.2)
  have : Module.Projective k ((C₁.tensor C₂).Hom (ι₁ p.1, ι₂ p.2) (ι₁ q.1, ι₂ q.2)).V :=
    Module.Projective.tensorProduct
  exact GComplex.projective_deg_of_projective _ 0 r

/-- **Bilinear quantum-graded full rigidity on products of perfect hulls, negative-degree
vanishing** (`F l.307, 1328-1340`). -/
theorem qDGCoeff_tensor_cohomology_eq_zero_of_neg_inHull
    (U V : DGFunctor (C₁.tensor C₂) C')
    (h₁ : ∀ x : C₁.Obj × ℤ, DGLinCat.InHull C₁.grUnits (fun iq : I × ℤ => (ι₁ iq.1, iq.2)) x)
    (h₂ : ∀ y : C₂.Obj × ℤ, DGLinCat.InHull C₂.grUnits (fun jq : J × ℤ => (ι₂ jq.1, jq.2)) y)
    (hι₁ : (C₁.full ι₁).IsLinear) (hι₂ : (C₂.full ι₂).IsLinear)
    [∀ (i i' : I) (q : ℤ), Module.Projective k ↥((C₁.Hom (ι₁ i) (ι₁ i')).deg 0 q)]
    [∀ (j j' : J) (q : ℤ), Module.Projective k ↥((C₂.Hom (ι₂ j) (ι₂ j')).deg 0 q)]
    (hneg : NoNegHomQ
      (U.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
      (V.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj))))
    {n : ℤ} (hn : n < 0) (c : (qDGCoeff U V).tower.Cohomology n) : c = 0 := by
  have := tensor_deg_projective hι₁ hι₂
  exact qDGCoeff_cohomology_eq_zero_of_neg_inHull U V (tensor_inHull_gr h₁ h₂)
    (hι₁.full_tensor hι₂) hneg hn c

/-- **Bilinear quantum-graded full rigidity on products of perfect hulls, `H^0` bijection**
(`F l.307, 1328-1340`). -/
noncomputable def qDGCoeffTensorH0EquivInHull
    (U V : DGFunctor (C₁.tensor C₂) C')
    (h₁ : ∀ x : C₁.Obj × ℤ, DGLinCat.InHull C₁.grUnits (fun iq : I × ℤ => (ι₁ iq.1, iq.2)) x)
    (h₂ : ∀ y : C₂.Obj × ℤ, DGLinCat.InHull C₂.grUnits (fun jq : J × ℤ => (ι₂ jq.1, jq.2)) y)
    (hι₁ : (C₁.full ι₁).IsLinear) (hι₂ : (C₂.full ι₂).IsLinear)
    [∀ (i i' : I) (q : ℤ), Module.Projective k ↥((C₁.Hom (ι₁ i) (ι₁ i')).deg 0 q)]
    [∀ (j j' : J) (q : ℤ), Module.Projective k ↥((C₂.Hom (ι₂ j) (ι₂ j')).deg 0 q)]
    (hneg : NoNegHomQ
      (U.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
      (V.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))) :
    (qDGCoeff U V).tower.H0 ≃ₗ[k]
      QNatH0 (hι₁.full_tensor hι₂)
        (U.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj)))
        (V.restrict (fun ij : I × J => ((ι₁ ij.1, ι₂ ij.2) : (C₁.tensor C₂).Obj))) := by
  have := tensor_deg_projective hι₁ hι₂
  exact qDGCoeffH0EquivInHull U V (tensor_inHull_gr h₁ h₂) (hι₁.full_tensor hι₂) hneg

end BilinearHullQuantum

end Strict

end ExoticS4
