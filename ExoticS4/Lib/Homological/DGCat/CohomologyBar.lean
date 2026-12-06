module

public import ExoticS4.Lib.Homological.Kunneth
public import ExoticS4.Lib.Strict.BarPushforward

/-!
# The bar on the bigraded cohomology category

The Hom spaces and cap values of the category in F l.3017–3021 are
bigraded cohomology with zero differential. The multiplication and module
actions are induced by the original maps on closed representatives.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4

open TensorProduct DirectSum

variable {k : Type} [CommRing k]

namespace GComplex

/-- The original parity operator on total cohomology (F l.3017–3019). -/
noncomputable def cohomologySign (A : GComplex k) : A.H →ₗ[k] A.H :=
  Submodule.mapQ _ _
    (A.sgn.restrict (p := A.cocycles) (q := A.cocycles)
      (fun x hx => show A.d (A.sgn x) = 0 by
        simp only [A.d_sgn, show A.d x = 0 from hx, map_zero, neg_zero]))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨-A.sgn y, by
        simp only [map_neg, A.d_sgn, neg_neg]
        exact congrArg A.sgn hy⟩)

@[simp] theorem cohomologySign_cls (A : GComplex k) (x : A.V) (hx : A.d x = 0) :
    A.cohomologySign (A.cls x hx) = A.cls (A.sgn x)
      (by simp only [A.d_sgn, hx, map_zero, neg_zero]) :=
  rfl

/-- Total cohomology is the direct sum of its bidegrees (F l.3017–3019). -/
theorem isInternal_Hdeg (A : GComplex k) :
    DirectSum.IsInternal (fun p : ℤ × ℤ => A.Hdeg p.1 p.2) := by
  classical
  refine isInternal_of_proj (fun p : ℤ × ℤ => A.Hdeg p.1 p.2)
    (fun _ : ℤ × ℤ => A.H) id A.HProj ?_ ?_ ?_
  · rw [eq_top_iff]
    intro ξ _
    obtain ⟨s, hs⟩ := A.exists_sum_HProj ξ
    rw [hs]
    exact Submodule.sum_mem _ fun p _ =>
      (le_iSup (fun p : ℤ × ℤ => A.Hdeg p.1 p.2) p) (A.HProj_mem p ξ)
  · intro i j hij ξ hξ
    exact A.HProj_of_mem_ne (Ne.symm hij) hξ
  · intro ξ hξ
    obtain ⟨s, hs⟩ := A.exists_sum_HProj ξ
    rw [hs]
    exact Finset.sum_eq_zero fun p _ => hξ p

/-- Regard bigraded cohomology as a complex with zero differential
(F l.3017–3019). -/
@[reducible] noncomputable def cohomologyComplex (A : GComplex k) : GComplex k where
  V := A.H
  deg := A.Hdeg
  d := 0
  sgn := A.cohomologySign
  isInternal := A.isInternal_Hdeg
  d_sq := by simp
  d_deg := fun _ _ _ _ => zero_mem _
  sgn_deg := by
    intro h q ξ hξ
    obtain ⟨x, hx, hd, rfl⟩ := A.exists_cls_of_mem_Hdeg hξ
    rw [cohomologySign_cls]
    change (Submodule.mkQ _ : A.cocycles →ₗ[k] A.H) ⟨A.sgn x, _⟩ =
      (Int.negOnePow h : ℤ) • (Submodule.mkQ _ : A.cocycles →ₗ[k] A.H) ⟨x, hx⟩
    rw [← map_zsmul]
    exact congrArg (Submodule.mkQ _) (Subtype.ext (A.sgn_deg h q x hd))

/-- Tensors of zero-differential complexes have zero internal differential
(F l.3017–3019). -/
theorem tensor_d_eq_zero (A B : GComplex k) (hA : A.d = 0) (hB : B.d = 0) :
    (A.tensor B).d = 0 := by
  refine TensorProduct.ext' fun x y => ?_
  change (A.tensor B).d (x ⊗ₜ[k] y) = 0
  simp only [tensor_d_tmul, hA, hB, LinearMap.zero_apply, zero_tmul, tmul_zero, add_zero]

/-- Sums of zero-differential complexes have zero internal differential
(F l.3017–3019). -/
theorem sum_d_eq_zero {ι : Type} (A : ι → GComplex k) (hA : ∀ i, (A i).d = 0) :
    (GComplex.sum ι A).d = 0 := by
  apply sum_ext (A := A)
  intro i x
  simp only [sum_d_incl, hA, LinearMap.zero_apply, map_zero]

/-- A chain operation on two inputs gives the operation on the cohomology
complexes of all three (F l.3017–3019). -/
noncomputable def Hom.cohomologyTensor {A B D : GComplex k} (f : Hom (A.tensor B) D) :
    Hom (A.cohomologyComplex.tensor B.cohomologyComplex) D.cohomologyComplex where
  f := TensorProduct.lift f.mapH₂
  comm := by
    rw [tensor_d_eq_zero _ _ rfl rfl, LinearMap.comp_zero]
    exact (LinearMap.zero_comp _).symm
  deg_le h q := by
    apply tensorDeg_le
    intro a b x y hx hy
    change TensorProduct.lift f.mapH₂ (x ⊗ₜ[k] y) ∈ D.Hdeg h q
    rw [TensorProduct.lift.tmul]
    have hh : a + (h - a) = h := by omega
    have hq : b + (q - b) = q := by omega
    simpa only [hh, hq] using f.mapH₂_mem_Hdeg hx hy

@[simp] theorem Hom.cohomologyTensor_tmul {A B D : GComplex k}
    (f : Hom (A.tensor B) D) (x : A.H) (y : B.H) :
    f.cohomologyTensor.f (x ⊗ₜ[k] y) = f.mapH₂ x y :=
  TensorProduct.lift.tmul x y

/-- An operation on the cohomology complex is represented by the original
operation on closed inputs (F l.3017–3019). -/
theorem Hom.cohomologyTensor_cls {A B D : GComplex k}
    (f : Hom (A.tensor B) D) {x : A.V} {y : B.V} (hx : A.d x = 0) (hy : B.d y = 0) :
    f.cohomologyTensor.f (A.cls x hx ⊗ₜ[k] B.cls y hy) =
      D.cls (f.f (x ⊗ₜ[k] y)) (f.map_closed (tensor_closed hx hy)) :=
  (f.cohomologyTensor_tmul _ _).trans (f.mapH₂_cls hx hy)

open Classical in
/-- Projection to a summand as a chain map. -/
noncomputable def sumProjHom {ι : Type} (A : ι → GComplex k) (i : ι) :
    Hom (GComplex.sum ι A) (A i) where
  f := DirectSum.component k ι (fun j => (A j).V) i
  comm := by
    apply sum_ext (A := A)
    intro j x
    simp only [LinearMap.comp_apply, sum_d_incl]
    rcases eq_or_ne j i with rfl | hji
    · exact (DirectSum.component.lof_self k (M := fun i => (A i).V) j ((A j).d x)).trans
        (congrArg (A j).d (DirectSum.component.lof_self k (M := fun i => (A i).V) j x).symm)
    · have hp (y : (A j).V) :
          DirectSum.component k ι (fun j => (A j).V) i (sumIncl A j y) = 0 :=
        (DirectSum.component.of k (M := fun i => (A i).V) i j y).trans (dite_eq_right hji)
      exact (hp ((A j).d x)).trans ((congrArg (A i).d (hp x)).trans (map_zero _)).symm
  deg_le h q := by
    apply sumDeg_le
    intro j x hx
    change DirectSum.component k ι (fun j => (A j).V) i (sumIncl A j x) ∈ (A i).deg h q
    rcases eq_or_ne j i with rfl | hji
    · exact (DirectSum.component.lof_self k (M := fun i => (A i).V) j x).symm ▸ hx
    · have hp : DirectSum.component k ι (fun j => (A j).V) i (sumIncl A j x) = 0 :=
        (DirectSum.component.of k (M := fun i => (A i).V) i j x).trans (dite_eq_right hji)
      exact hp.symm ▸ zero_mem _

open Classical in
/-- Map a finite sum of classes to the class in the sum of complexes. -/
noncomputable def sumCohomologyMap {ι : Type} (A : ι → GComplex k) :
    (⨁ i, (A i).H) →ₗ[k] (GComplex.sum ι A).H :=
  DirectSum.toModule k ι _ fun i => (sumInclHom A i).mapH

open Classical in
private theorem sumCohomologyMap_proj {ι : Type} (A : ι → GComplex k) (i : ι) :
    (sumProjHom A i).mapH ∘ₗ sumCohomologyMap A =
      DirectSum.component k ι (fun j => (A j).H) i := by
  apply DirectSum.linearMap_ext k
  refine fun j => LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := exists_cls ξ
  simp only [LinearMap.comp_apply, sumCohomologyMap, DirectSum.toModule_lof, Hom.mapH_cls]
  rcases eq_or_ne j i with rfl | hji
  · rw [DirectSum.component.lof_self]
    exact cls_congr _ _ _ (DirectSum.component.lof_self k (M := fun i => (A i).V) j x)
  · have hf : (sumProjHom A i).f ((sumInclHom A j).f x) = 0 :=
      (DirectSum.component.of k (M := fun i => (A i).V) i j x).trans (dite_eq_right hji)
    have hp : DirectSum.component k ι (fun j => (A j).H) i
        (DirectSum.lof k ι (fun j => (A j).H) j ((A j).cls x hx)) = 0 := by
      simp only [DirectSum.component.of, hji, dite_false]
    rw [hp, cls_eq_zero_iff_exists]
    exact ⟨0, (map_zero _).trans hf.symm⟩

open Classical in
/-- Internal cohomology commutes with the direct sum over bar objects
(F l.3017–3019). -/
noncomputable def sumCohomology {ι : Type} (A : ι → GComplex k) :
    (⨁ i, (A i).H) ≃ₗ[k] (GComplex.sum ι A).H :=
  LinearEquiv.ofBijective (sumCohomologyMap A) (by
    constructor
    · intro x y h
      apply DirectSum.ext_component k
      intro i
      exact (LinearMap.congr_fun (sumCohomologyMap_proj A i) x).symm.trans
        ((congrArg (sumProjHom A i).mapH h).trans
          (LinearMap.congr_fun (sumCohomologyMap_proj A i) y))
    · intro ξ
      obtain ⟨x, hx, rfl⟩ := exists_cls ξ
      let z (i : ι) := (sumProjHom A i).f x
      let hz (i : ι) := (sumProjHom A i).map_closed hx
      refine ⟨∑ i ∈ x.support, DirectSum.lof k ι (fun i => (A i).H) i ((A i).cls (z i) (hz i)), ?_⟩
      simp only [map_sum, sumCohomologyMap, DirectSum.toModule_lof, Hom.mapH_cls]
      change (∑ i ∈ x.support, (Submodule.mkQ _ : (GComplex.sum ι A).cocycles →ₗ[k] _)
        ⟨sumIncl A i (z i), _⟩) = _
      rw [← map_sum]
      apply congrArg (Submodule.mkQ _)
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact DirectSum.sum_support_of x)

open Classical in
@[simp] theorem sumCohomology_lof {ι : Type} (A : ι → GComplex k) (i : ι) (ξ : (A i).H) :
    sumCohomology A (DirectSum.lof k ι (fun j => (A j).H) i ξ) = (sumInclHom A i).mapH ξ :=
  DirectSum.toModule_lof _ _ _

/-- Send a cocycle to the same cocycle in the suspended complex. -/
noncomputable def toShiftCohomology (A : GComplex k) : A.H →ₗ[k] A.shift.H :=
  Submodule.mapQ _ _
    ((LinearMap.id : A.V →ₗ[k] A.V).restrict (p := A.cocycles) (q := A.shift.cocycles)
      (fun _ hx => neg_eq_zero.mpr hx))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      exact ⟨-y, by
        change -A.d (-y) = x
        simpa only [map_neg, neg_neg] using (show A.d y = x from hy)⟩)

/-- The suspension of an arrow changes its bar degree and the sign of the
differential. It gives the same underlying classes (F l.3017–3019). -/
noncomputable def shiftCohomology (A : GComplex k) : A.H ≃ₗ[k] A.shift.H :=
  LinearEquiv.ofBijective (toShiftCohomology A) (by
    constructor
    · apply (LinearMap.ker_eq_bot).1
      rw [LinearMap.ker_eq_bot']
      intro ξ hξ
      obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
      change A.shift.cls x (neg_eq_zero.mpr hx) = 0 at hξ
      obtain ⟨y, hy⟩ := (A.shift.cls_eq_zero_iff_exists _ _).mp hξ
      exact (A.cls_eq_zero_iff_exists _ hx).mpr ⟨-y, (map_neg _ _).trans hy⟩
    · intro ξ
      obtain ⟨x, hx, rfl⟩ := A.shift.exists_cls ξ
      exact ⟨A.cls x (neg_eq_zero.mp hx), rfl⟩)

@[simp] theorem shiftCohomology_cls (A : GComplex k) (x : A.V) (hx : A.d x = 0) :
    A.shiftCohomology (A.cls x hx) = A.shift.cls x (neg_eq_zero.mpr hx) :=
  rfl

end GComplex

namespace DGCat

/-- The category on bigraded cohomology, with the original objects and
composition of cohomology classes (F l.3017–3019). -/
@[reducible] noncomputable def cohomologyCategory (C : DGCat k) : DGCat k where
  Obj := C.Obj
  Hom a b := (C.Hom a b).cohomologyComplex
  comp a b c := (C.comp a b c).cohomologyTensor
  id a := (C.Hom a a).cls (C.id a) (C.id_closed a)
  id_deg a := (C.Hom a a).cls_mem_Hdeg (C.id_closed a) (C.id_deg a)
  id_closed _ := rfl
  id_comp a b ξ := by
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
    exact ((C.comp a b b).cohomologyTensor_cls (C.id_closed b) hx).trans
      (GComplex.cls_congr _ _ _ (C.id_comp a b x))
  comp_id a b ξ := by
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
    exact ((C.comp a a b).cohomologyTensor_cls hx (C.id_closed a)).trans
      (GComplex.cls_congr _ _ _ (C.comp_id a b x))
  assoc a b c e ξ η ζ := by
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
    obtain ⟨y, hy, rfl⟩ := GComplex.exists_cls η
    obtain ⟨z, hz, rfl⟩ := GComplex.exists_cls ζ
    erw [GComplex.Hom.cohomologyTensor_cls, GComplex.Hom.cohomologyTensor_cls,
      GComplex.Hom.cohomologyTensor_cls, GComplex.Hom.cohomologyTensor_cls]
    exact GComplex.cls_congr _ _ _ (C.assoc a b c e x y z)

variable {C : DGCat k}

/-- The left cap values and their graded actions on the first page
(F l.3017–3021). -/
noncomputable def LeftModule.cohomology (L : C.LeftModule) : C.cohomologyCategory.LeftModule where
  obj a := (L.obj a).cohomologyComplex
  act a b := (L.act a b).cohomologyTensor
  id_act a ξ := by
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
    exact ((L.act a a).cohomologyTensor_cls (C.id_closed a) hx).trans
      (GComplex.cls_congr _ _ _ (L.id_act a x))
  act_act a b c ξ η ζ := by
    obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls ξ
    obtain ⟨g, hg, rfl⟩ := GComplex.exists_cls η
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ζ
    erw [GComplex.Hom.cohomologyTensor_cls, GComplex.Hom.cohomologyTensor_cls,
      GComplex.Hom.cohomologyTensor_cls, GComplex.Hom.cohomologyTensor_cls]
    exact GComplex.cls_congr _ _ _ (L.act_act a b c f g x)

/-- The right cap values and their graded actions on the first page
(F l.3017–3021). -/
noncomputable def RightModule.cohomology (M : C.RightModule) :
    C.cohomologyCategory.RightModule where
  obj a := (M.obj a).cohomologyComplex
  act a b := (M.act a b).cohomologyTensor
  act_id a ξ := by
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
    exact ((M.act a a).cohomologyTensor_cls hx (C.id_closed a)).trans
      (GComplex.cls_congr _ _ _ (M.act_id a x))
  act_act a b c ξ η ζ := by
    obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls ξ
    obtain ⟨g, hg, rfl⟩ := GComplex.exists_cls η
    obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ζ
    erw [GComplex.Hom.cohomologyTensor_cls, GComplex.Hom.cohomologyTensor_cls,
      GComplex.Hom.cohomologyTensor_cls, GComplex.Hom.cohomologyTensor_cls]
    exact GComplex.cls_congr _ _ _ (M.act_act a b c f g x)

/-- All internal differentials in the bar on graded cohomology vanish.
Its total differential therefore consists of the ordinary signed faces
(F l.3017–3021). -/
theorem barLayer_cohomology_d (M : C.RightModule) (L : C.LeftModule) (n : ℕ) :
    (barLayer M.cohomology L.cohomology n).d = 0 := by
  have hTail : ∀ s c, (barT L.cohomology s c).d = 0 := by
    intro s
    induction s with
    | zero => exact fun _ => rfl
    | succ s ih =>
      intro c
      exact GComplex.sum_d_eq_zero _ fun c' =>
        GComplex.tensor_d_eq_zero _ _ (neg_zero : -(0 : Module.End k _) = 0) (ih c')
  exact GComplex.sum_d_eq_zero _ fun c => GComplex.tensor_d_eq_zero _ _ rfl (hTail n c)

section Field

variable {K : Type} [Field K] {D : DGCat K}

/-- Identify the right-hand part of a string with the corresponding internal
cohomology by the Künneth equivalence at each arrow (F l.3017–3019). -/
noncomputable def barTCohomology (L : D.LeftModule) :
    ∀ (n : ℕ) (a : D.Obj), (barT L.cohomology n a).V ≃ₗ[K] (barT L n a).H
  | 0, _ => LinearEquiv.refl _ _
  | n + 1, a => DirectSum.congrLinearEquiv (fun b =>
        TensorProduct.congr (GComplex.shiftCohomology (D.Hom b a)) (barTCohomology L n b) ≪≫ₗ
          GComplex.kunneth (D.Hom b a).shift (barT L n b)) ≪≫ₗ
      GComplex.sumCohomology (fun b => (D.Hom b a).shift.tensor (barT L n b))

/-- The first page in each length is the space of strings in the bigraded
cohomology category with the two cohomology cap factors (F l.3017–3019). -/
noncomputable def barLayerCohomology (M : D.RightModule) (L : D.LeftModule) (n : ℕ) :
    (barLayer M.cohomology L.cohomology n).V ≃ₗ[K] (barLayer M L n).H :=
  DirectSum.congrLinearEquiv (fun a =>
      TensorProduct.congr (LinearEquiv.refl K (M.obj a).H) (barTCohomology L n a) ≪≫ₗ
        GComplex.kunneth (M.obj a) (barT L n a)) ≪≫ₗ
    GComplex.sumCohomology (fun a => (M.obj a).tensor (barT L n a))

end Field

end DGCat

end ExoticS4
