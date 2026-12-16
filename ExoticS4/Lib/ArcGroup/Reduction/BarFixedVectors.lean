/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.BarTotalization
public import ExoticS4.Lib.ArcGroup.Reduction.Fixed
public import ExoticS4.Lib.ArcGroup.Reduction.Injective
public import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Fixed vectors in the rational Hochschild bicomplex

The fixed vectors of each coefficient object include into its degree-zero Hochschild
cocycles. This yields a comparison with the signed total complex for the rational
cochain comparison of X lines 4345–4353 and 4923–4926.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ TauCeti

namespace ExoticS4.ArcGroup.Reduction.Standard

universe u

variable (k : Type u) [Field k] (H : Type u) [Ring H] [Bialgebra k H]

public noncomputable section

attribute [local instance] barTotalShape

/-- Fixed vectors placed in Hochschild degree zero (X lines 4345–4353). -/
abbrev fixedRowFunctor :=
  fixedFunctor k H ⋙ CochainComplex.single₀ (ModuleCat.{u} k)

/-- The inclusion of fixed vectors into Hochschild cochains in degree zero
(X lines 4345–4353). -/
def fixedι (M : ComoduleCat.{u, u, u} k H) :
    (fixedFunctor k H).obj M ⟶ (Comodule.hochschildComplex k H M).X 0 :=
  ModuleCat.ofHom (SMulMemClass.subtype (Comodule.fixedSubcomodule k H M))

@[simp]
theorem fixedι_apply (M : ComoduleCat.{u, u, u} k H) (x : (fixedFunctor k H).obj M) :
    (fixedι k H M).hom x = x.val := by
  unfold fixedι
  rfl

/-- The horizontal differential vanishes on fixed vectors (X lines 4345–4353). -/
theorem fixedι_d (M : ComoduleCat.{u, u, u} k H) :
    fixedι k H M ≫ (Comodule.hochschildComplex k H M).d 0 1 = 0 := by
  have hd : (Comodule.hochschildComplex k H M).d 0 1 =
      ModuleCat.ofHom (Comodule.hochschildDifferential k H M 0) :=
    Comodule.hochschildComplex_d k H M 0
  rw [hd]
  apply ModuleCat.hom_ext
  ext x
  change Comodule.hochschildDifferential k H M 0 ((fixedι k H M).hom x) = 0
  rw [fixedι_apply]
  exact Comodule.hochschildDifferential_zero_eq_zero_of_mem_fixedSubcomodule x.property

/-- Fixed vectors include injectively into Hochschild cochains in degree zero
(X lines 4345–4353). -/
theorem fixedι_injective (M : ComoduleCat.{u, u, u} k H) :
    Function.Injective (fixedι k H M).hom := by
  intro x y h
  apply Subtype.ext
  rw [fixedι_apply, fixedι_apply] at h
  exact h

/-- Given a degree-zero Hochschild cocycle, it comes from a fixed vector
(X lines 4345–4353). -/
theorem exists_fixedι_eq (M : ComoduleCat.{u, u, u} k H)
    (x : (Comodule.hochschildComplex k H M).X 0)
    (hx : ((Comodule.hochschildComplex k H M).d 0 1).hom x = 0) :
    ∃ y : (fixedFunctor k H).obj M, (fixedι k H M).hom y = x := by
  have hd : (Comodule.hochschildComplex k H M).d 0 1 =
      ModuleCat.ofHom (Comodule.hochschildDifferential k H M 0) :=
    Comodule.hochschildComplex_d k H M 0
  rw [hd] at hx
  change Comodule.hochschildDifferential k H M 0 x = 0 at hx
  have hmem : x ∈ (Comodule.fixedSubcomodule k H M).toSubmodule := by
    rw [← Comodule.ker_hochschildDifferential_zero]
    exact hx
  exact ⟨⟨x, Subcomodule.mem_toSubmodule.mp hmem⟩, fixedι_apply k H M _⟩

set_option backward.isDefEq.respectTransparency false in
private theorem fixedι_naturality {M N : ComoduleCat.{u, u, u} k H} (f : M ⟶ N) :
    (fixedFunctor k H).map f ≫ fixedι k H N =
      fixedι k H M ≫ (Comodule.Cohomology.cochainComplexMap f).f 0 := by
  apply ModuleCat.hom_ext
  ext x
  rw [Comodule.Cohomology.cochainComplexMap_f]
  dsimp only [fixedFunctor]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  erw [Comodule.Cohomology.cochainsMap_zero]
  unfold fixedι
  change (f.fixedMap x).val = f x.val
  exact Comodule.Hom.fixedMap_apply f x

/-- In each coefficient degree, fixed vectors map into degree-zero Hochschild
cocycles (X lines 4345–4353 and 4923–4926). -/
def fixedToBarRow :
    fixedRowFunctor k H ⟶ Comodule.Cohomology.cochainComplexFunctor k H where
  app M := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨fixedι k H M, fixedι_d k H M⟩
  naturality {M N} f := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    simp only [CochainComplex.fromSingle₀Equiv_apply_coe, comp_f, fixedRowFunctor,
      Functor.comp_map, CochainComplex.single₀_map_f_zero]
    change (fixedFunctor k H).map f ≫
        ((CochainComplex.fromSingle₀Equiv _ _).symm
          ⟨fixedι k H N, fixedι_d k H N⟩).f 0 =
      ((CochainComplex.fromSingle₀Equiv _ _).symm
          ⟨fixedι k H M, fixedι_d k H M⟩).f 0 ≫ (Comodule.Cohomology.cochainComplexMap f).f 0
    simpa only [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
      using fixedι_naturality k H f

@[simp]
theorem fixedToBarRow_f_zero (M : ComoduleCat.{u, u, u} k H) :
    ((fixedToBarRow k H).app M).f 0 = fixedι k H M :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

set_option backward.isDefEq.respectTransparency false in
/-- The row comparison induces the inverse of the identification of degree-zero
Hochschild cohomology with fixed vectors (X lines 4345–4353 and 4923–4926). -/
theorem homologyMap_fixedToBarRow_zero (M : ComoduleCat.{u, u, u} k H) :
    homologyMap ((fixedToBarRow k H).app M) 0 ≫ (Comodule.Cohomology.cohomologyZeroIso k H M).hom =
      (singleObjHomologySelfIso (.up ℕ) 0 ((fixedFunctor k H).obj M)).hom := by
  let S := (fixedRowFunctor k H).obj M
  rw [← cancel_epi (S.homologyπ 0), homologyπ_naturality_assoc]
  have hr : S.homologyπ 0 ≫ (singleObjHomologySelfIso (.up ℕ) 0
      ((fixedFunctor k H).obj M)).hom = (singleObjCyclesSelfIso (.up ℕ) 0
      ((fixedFunctor k H).obj M)).hom :=
    homologyπ_singleObjHomologySelfIso_hom _ _ _
  rw [hr]
  apply ModuleCat.hom_ext
  ext x
  have hx := congr(ModuleCat.Hom.hom $(cyclesMap_i ((fixedToBarRow k H).app M) 0) x)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, fixedToBarRow_f_zero] at hx
  change (((Comodule.Cohomology.cohomologyZeroIso k H M).hom.hom
    ((Comodule.hochschildComplex k H M).homologyπ 0
      ((cyclesMap ((fixedToBarRow k H).app M) 0).hom x))) : M) =
    ((S.iCycles 0).hom x).val
  rw [Comodule.Cohomology.coe_cohomologyZeroIso_hom_homologyπ]
  exact hx

set_option backward.isDefEq.respectTransparency false in
/-- Given an injective rational comodule `M`, fixed vectors in degree zero compute the
Hochschild cohomology of `M` (X lines 4345–4353 and 4923–4926). -/
theorem quasiIso_fixedToBarRow (M : ComoduleCat.{u, u, u} k H) [Injective M] :
    QuasiIso ((fixedToBarRow k H).app M) := by
  rw [quasiIso_iff]
  intro p
  rw [quasiIsoAt_iff_isIso_homologyMap]
  cases p with
  | zero =>
    have h := homologyMap_fixedToBarRow_zero k H M
    have hi : IsIso (homologyMap ((fixedToBarRow k H).app M) 0 ≫
        (Comodule.Cohomology.cohomologyZeroIso k H M).hom) := by
      rw [h]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (Comodule.Cohomology.cohomologyZeroIso k H M).hom
  | succ p =>
    let S := (fixedRowFunctor k H).obj M
    have hS : IsZero (S.homology (p + 1)) :=
      isZero_single_obj_homology (.up ℕ) 0 _ _ (Nat.succ_ne_zero p)
    have hB := isZero_cohomology_of_injective k H M p
    exact hS.isIso hB _

/-- Given a coefficient complex `K` with `K.X q` injective, every cocycle in positive bar
degree `p + 1` in row `q` is a horizontal coboundary (X lines 4345–4353 and 4923–4926). -/
theorem exists_barRow_d_eq_of_injective
    (K : CochainComplex (ComoduleCat.{u, u, u} k H) ℤ) (q : ℤ)
    [Injective (K.X q)] (p : ℕ)
    (x : (((barBicomplex k H).obj K).X (p + 1)).X q)
    (hx : ((((barBicomplex k H).obj K).d (p + 1) (p + 2)).f q).hom x = 0) :
    ∃ y : (((barBicomplex k H).obj K).X p).X q,
      ((((barBicomplex k H).obj K).d p (p + 1)).f q).hom y = x := by
  let C := (Comodule.Cohomology.cochainComplexFunctor k H).obj (K.X q)
  have hC : C.ExactAt (p + 1) :=
    (exactAt_iff_isZero_homology _ _).mpr (isZero_cohomology_of_injective k H (K.X q) p)
  have hS : (C.sc' p (p + 1) (p + 2)).Exact :=
    (exactAt_iff' C p (p + 1) (p + 2) (by simp) (by simp)).mp hC
  exact ((C.sc' p (p + 1) (p + 2)).moduleCat_exact_iff.mp hS) x hx

/-- The fixed-vector cochain complex, indexed by integer coefficient degree
(X lines 4345–4353 and 4923–4926). -/
@[expose] def fixedCochainFunctor :
    CochainComplex (ComoduleCat.{u, u, u} k H) ℤ ⥤ CochainComplex (ModuleCat.{u} k) ℤ :=
  (fixedFunctor k H).mapHomologicalComplex (.up ℤ)

/-- The fixed-vector cochain complex as a bicomplex concentrated in bar degree zero
(X lines 4345–4353 and 4923–4926). -/
@[expose] def fixedBarBicomplex :
    CochainComplex (ComoduleCat.{u, u, u} k H) ℤ ⥤
      HomologicalComplex₂ (ModuleCat.{u} k) (.up ℕ) (.up ℤ) :=
  (fixedRowFunctor k H).mapHomologicalComplex (.up ℤ) ⋙ flipFunctor _ _ _

/-- The row inclusions give a natural morphism of rational Hochschild bicomplexes
(X lines 4345–4353 and 4923–4926). -/
@[expose] def fixedToBarBicomplex : fixedBarBicomplex k H ⟶ barBicomplex k H :=
  Functor.whiskerRight ((fixedToBarRow k H).mapHomologicalComplex (.up ℤ)) (flipFunctor _ _ _)

/-- Evaluating the bicomplex comparison in a coefficient degree gives the row
comparison for that coefficient object (X lines 4345–4353 and 4923–4926). -/
theorem fixedToBarBicomplex_flip_f
    (K : CochainComplex (ComoduleCat.{u, u, u} k H) ℤ) (q : ℤ) :
    ((flipFunctor (ModuleCat.{u} k) (.up ℕ) (.up ℤ)).map
      ((fixedToBarBicomplex k H).app K)).f q = (fixedToBarRow k H).app (K.X q) := rfl

/-- Given `p ≠ 0`, the fixed-vector bicomplex vanishes in bar degree `p`
(X lines 4345–4353 and 4923–4926). -/
theorem isZero_fixedBarBicomplex_cell
    (K : CochainComplex (ComoduleCat.{u, u, u} k H) ℤ) (p : ℕ) (q : ℤ) (hp : p ≠ 0) :
    IsZero ((((fixedBarBicomplex k H).obj K).X p).X q) :=
  isZero_single_obj_X (.up ℕ) 0 _ _ hp

set_option backward.isDefEq.respectTransparency false in
private def fixedTotalIsoX
    (K : CochainComplex (ComoduleCat.{u, u, u} k H) ℤ) (n : ℤ) :
    ((fixedCochainFunctor k H).obj K).X n ≅
      (((fixedBarBicomplex k H).obj K).total (.up ℤ)).X n := by
  let B := (fixedBarBicomplex k H).obj K
  let h₀ : ComplexShape.π (.up ℕ) (.up ℤ) (.up ℤ) (0, n) = n := by
    change (0 : ℤ) + n = n
    omega
  let ρ (p : ℕ) (q : ℤ) (h : ComplexShape.π (.up ℕ) (.up ℤ) (.up ℤ) (p, q) = n) :
      (B.X p).X q ⟶ ((fixedCochainFunctor k H).obj K).X n := by
    by_cases hp : p = 0
    · subst p
      change (0 : ℤ) + q = n at h
      obtain rfl : q = n := by omega
      exact 𝟙 _
    · exact 0
  have hρ : ρ 0 n h₀ = 𝟙 _ := by simp [ρ]
  refine ⟨B.ιTotal (.up ℤ) 0 n n h₀, B.totalDesc ρ, ?_, ?_⟩
  · rw [ι_totalDesc, hρ]
    rfl
  · apply total.hom_ext
    intro p q h
    rw [ι_totalDesc_assoc, Category.comp_id]
    by_cases hp : p = 0
    · subst p
      change (0 : ℤ) + q = n at h
      obtain rfl : q = n := by omega
      rw [hρ, Category.id_comp]
    · exact (isZero_fixedBarBicomplex_cell k H K p q hp).eq_of_src _ _

set_option backward.isDefEq.respectTransparency false in
/-- The totalization of the fixed-vector bicomplex is the fixed-vector cochain
complex since the coefficient sign is positive in bar degree zero
(X lines 4345–4353). -/
def fixedBarTotalizationIso :
    fixedCochainFunctor k H ≅ fixedBarBicomplex k H ⋙ totalFunctor _ _ _ (.up ℤ) :=
  NatIso.ofComponents (fun K =>
    Hom.isoOfComponents (fixedTotalIsoX k H K) (by
      intro n m h
      let B := (fixedBarBicomplex k H).obj K
      change n + 1 = m at h
      subst m
      change B.ιTotal (.up ℤ) 0 n n _ ≫ (B.total (.up ℤ)).d n (n + 1) =
        ((fixedCochainFunctor k H).obj K).d n (n + 1) ≫
          B.ιTotal (.up ℤ) 0 (n + 1) (n + 1) _
      simp only [total_d, Preadditive.comp_add, ι_D₁, ι_D₂]
      rw [d₁_eq _ _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl) n _
        (by change (1 : ℤ) + n = n + 1; omega),
        d₂_eq _ _ 0 (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl) _
          (by change (0 : ℤ) + (n + 1) = n + 1; omega)]
      have hd : (B.d 0 1).f n = 0 :=
        (isZero_fixedBarBicomplex_cell k H K 1 n (by decide)).eq_of_tgt _ _
      rw [hd]
      change (1 : ℤˣ) • (0 ≫ _) + (0 : ℤ).negOnePow • (_ ≫ _) = _
      simp only [zero_comp, smul_zero, zero_add, Int.negOnePow_zero, one_smul]
      change (CochainComplex.single₀ _ |>.map ((fixedFunctor k H).map (K.d n (n + 1)))).f 0 ≫ _ =
        (fixedFunctor k H).map (K.d n (n + 1)) ≫ _
      rw [CochainComplex.single₀_map_f_zero])) (by
      intro K L f
      ext n : 1
      let B := (fixedBarBicomplex k H).obj K
      let E := (fixedBarBicomplex k H).obj L
      let g := (fixedBarBicomplex k H).map f
      change (fixedFunctor k H).map (f.f n) ≫ E.ιTotal (.up ℤ) 0 n n _ =
        B.ιTotal (.up ℤ) 0 n n _ ≫ (total.map g (.up ℤ)).f n
      rw [ιTotal_map]
      change _ = ((CochainComplex.single₀ _).map ((fixedFunctor k H).map (f.f n))).f 0 ≫ _
      rw [CochainComplex.single₀_map_f_zero])

/-- The natural inclusion of the fixed-vector cochain complex into the signed
Hochschild totalization (X lines 4345–4353 and 4923–4926). -/
def fixedToBarTotalization : fixedCochainFunctor k H ⟶ barTotalization k H :=
  (fixedBarTotalizationIso k H).hom ≫
    Functor.whiskerRight (fixedToBarBicomplex k H) (totalFunctor _ _ _ (.up ℤ))

set_option backward.isDefEq.respectTransparency false in
/-- The total comparison includes fixed vectors in the bar-degree-zero summand
(X lines 4345–4353 and 4923–4926). -/
theorem fixedToBarTotalization_f
    (K : CochainComplex (ComoduleCat.{u, u, u} k H) ℤ) (n : ℤ)
    (h : ComplexShape.π (.up ℕ) (.up ℤ) (.up ℤ) (0, n) = n) :
    ((fixedToBarTotalization k H).app K).f n =
      fixedι k H (K.X n) ≫ ((barBicomplex k H).obj K).ιTotal (.up ℤ) 0 n n h := by
  unfold fixedToBarTotalization
  change ((fixedBarBicomplex k H).obj K).ιTotal (.up ℤ) 0 n n h ≫
    (total.map ((fixedToBarBicomplex k H).app K) (.up ℤ)).f n = _
  rw [ιTotal_map]
  change ((fixedToBarRow k H).app (K.X n)).f 0 ≫ _ = _
  rw [fixedToBarRow_f_zero]

end

end ExoticS4.ArcGroup.Reduction.Standard
