/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.BarFixedVectors
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The rational bar comparison for bounded-below complexes of injectives

The fixed-vector complex maps quasi-isomorphically to the signed bar totalization
(X lines 4345–4353 and 4923–4926). On a finite diagonal, a cochain whose differential
lies in bar degree zero can be reduced to bar degree zero modulo a coboundary,
using the exactness of the positive Hochschild degrees for injective coefficients.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ TauCeti

namespace ExoticS4.ArcGroup.Reduction.Standard

universe u

attribute [local instance] barTotalShape

noncomputable section

section TotalizationComponents

variable {k : Type u} [Field k]

private abbrev BarBicomplex (k : Type u) [Field k] :=
  HomologicalComplex₂ (ModuleCat.{u} k) (.up ℕ) (.up ℤ)

variable (B : BarBicomplex k)

private abbrev barTerm (n : ℤ) (p : ℕ) := (B.X p).X (n - p)

private def barι (n : ℤ) (p : ℕ) : barTerm B n p ⟶ (B.total (.up ℤ)).X n :=
  B.ιTotal (.up ℤ) p (n - p) n (by change (p : ℤ) + (n - p) = n; omega)

private def barπ (n : ℤ) (p : ℕ) : (B.total (.up ℤ)).X n ⟶ barTerm B n p :=
  B.totalDesc fun a q h => by
    change (a : ℤ) + q = n at h
    obtain rfl : q = n - a := by omega
    exact if e : a = p then eqToHom (congrArg (barTerm B n) e) else 0

@[reassoc (attr := simp), simp]
private theorem barι_barπ_self (n : ℤ) (p : ℕ) :
    barι B n p ≫ barπ B n p = 𝟙 _ := by
  simp [barι, barπ]

@[reassoc (attr := simp), simp]
private theorem barι_barπ_ne (n : ℤ) {p a : ℕ} (h : p ≠ a) :
    barι B n p ≫ barπ B n a = 0 := by
  simp [barι, barπ, h]

private theorem barHom_ext {n : ℤ} {A : ModuleCat.{u} k}
    {f g : (B.total (.up ℤ)).X n ⟶ A}
    (h : ∀ p : ℕ, barι B n p ≫ f = barι B n p ≫ g) : f = g := by
  apply HomologicalComplex₂.total.hom_ext
  intro p q hpq
  change (p : ℤ) + q = n at hpq
  obtain rfl : q = n - p := by omega
  exact h p

private def barHorizontal (n : ℤ) (p : ℕ) : barTerm B n p ⟶ barTerm B (n + 1) (p + 1) :=
  (B.d p (p + 1)).f (n - p) ≫ eqToHom (by
    change (B.X (p + 1)).X (n - p) = (B.X (p + 1)).X (n + 1 - (p + 1 : ℕ))
    congr 1
    omega)

private def barVertical (n : ℤ) (p : ℕ) : barTerm B n p ⟶ barTerm B (n + 1) p :=
  (p : ℤ).negOnePow • (B.X p).d (n - p) (n + 1 - p)

private theorem ιTotal_eqToHom (n : ℤ) (p : ℕ) {q q' : ℤ}
    (e : q = q') (h : (p : ℤ) + q = n) (h' : (p : ℤ) + q' = n) :
    B.ιTotal (.up ℤ) p q n h =
      eqToHom (congrArg (B.X p).X e) ≫ B.ιTotal (.up ℤ) p q' n h' := by
  subst q'
  simp

@[reassoc]
private theorem barι_d (n : ℤ) (p : ℕ) :
    barι B n p ≫ (B.total (.up ℤ)).d n (n + 1) =
      barHorizontal B n p ≫ barι B (n + 1) (p + 1) +
        barVertical B n p ≫ barι B (n + 1) p := by
  have hh : (↑(p + 1 : ℕ) : ℤ) + (n - p) = n + 1 := by omega
  have hv : (p : ℤ) + (n + 1 - p) = n + 1 := by omega
  simp only [barι, total_d, Preadditive.comp_add, ι_D₁, ι_D₂]
  rw [d₁_eq _ _ (show (ComplexShape.up ℕ).Rel p (p + 1) from rfl) _ _
      (show ComplexShape.π (.up ℕ) (.up ℤ) (.up ℤ) (p + 1, n - p) = n + 1 from hh),
    d₂_eq _ _ p (show (ComplexShape.up ℤ).Rel (n - (p : ℤ)) (n + 1 - p) from
      by change n - (p : ℤ) + 1 = n + 1 - p; omega) _
      (show ComplexShape.π (.up ℕ) (.up ℤ) (.up ℤ) (p, n + 1 - p) = n + 1 from hv)]
  simp only [barHorizontal, barVertical, Category.assoc, Linear.units_smul_comp]
  have hs : ComplexShape.ε₁ (.up ℕ) (.up ℤ) (.up ℤ) (p, n - p) = 1 := rfl
  rw [hs, one_smul]
  congr 1
  apply congrArg ((B.d p (p + 1)).f (n - p) ≫ ·)
  exact ιTotal_eqToHom B (n + 1) (p + 1) (q := n - p) (q' := n + 1 - (p + 1 : ℕ))
    (by omega) hh (by omega)

private theorem d_barπ_succ (n : ℤ) (p : ℕ) :
    (B.total (.up ℤ)).d n (n + 1) ≫ barπ B (n + 1) (p + 1) =
      barπ B n p ≫ barHorizontal B n p +
        barπ B n (p + 1) ≫ barVertical B n (p + 1) := by
  apply barHom_ext
  intro a
  rw [barι_d_assoc, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.assoc]
  by_cases h : a = p
  · subst a
    simp
  by_cases h' : a = p + 1
  · subst a
    simp
  simp [h, h']

variable (k) (H : Type u) [Ring H] [Bialgebra k H]
variable (K : CochainComplex (ComoduleCat.{u, u, u} k H) ℤ) (b : ℤ) [K.IsStrictlyGE b]

local notation "Bₖ" => Functor.obj (barBicomplex k H) K

private theorem isZero_barTerm_of_bound (n : ℤ) (p : ℕ) (hp : (n - b + 1).toNat ≤ p) :
    IsZero (barTerm Bₖ n p) :=
  isZero_barBicomplex_below k H K b p (n - p) (by omega)

private theorem barπ_apply_of_bound (n : ℤ) (p : ℕ) (hp : (n - b + 1).toNat ≤ p)
    (x : (total Bₖ (.up ℤ)).X n) : barπ Bₖ n p x = 0 := by
  have h := (isZero_barTerm_of_bound k H K b n p hp).eq_of_tgt
    (barπ Bₖ n p) 0
  exact CategoryTheory.congr_fun h x

include b in
private theorem barDiagonal_hom_ext (n : ℤ) {x y : (total Bₖ (.up ℤ)).X n}
    (h : ∀ p : ℕ, barπ Bₖ n p x = barπ Bₖ n p y) : x = y := by
  classical
  let m := (n - b + 1).toNat
  let A (p : Fin m) := barTerm Bₖ n p
  let e : (total Bₖ (.up ℤ)).X n ≅ ∐ A := barTotalizationDiagonalIso k H K b n
  have hι (p : Fin m) : Sigma.ι A p ≫ e.inv = barι Bₖ n p := by
    change Sigma.ι A p ≫ Sigma.desc (fun q : Fin m => barι Bₖ n q) = _
    exact Sigma.ι_comp_desc _ _
  have hsum : (∑ p : Fin m, barπ Bₖ n p ≫ barι Bₖ n p) = 𝟙 _ := by
    apply (cancel_epi e.inv).1
    apply Sigma.hom_ext
    intro p
    rw [← Category.assoc, hι, Category.comp_id, hι, Preadditive.comp_sum, Finset.sum_eq_single p]
    · exact barι_barπ_self_assoc Bₖ n p _
    · intro j _ hj
      have hne : p.val ≠ j.val := fun he => hj (Fin.ext he.symm)
      simp [hne]
    · exact fun h => (h (Finset.mem_univ _)).elim
  have happ (z : (total Bₖ (.up ℤ)).X n) :
      (∑ p : Fin m, barι Bₖ n p (barπ Bₖ n p z)) = z := by
    simpa [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum]
      using CategoryTheory.congr_fun hsum z
  rw [← happ x, ← happ y]
  exact Finset.sum_congr rfl fun p _ => congrArg (barι Bₖ n p).hom (h p)

end TotalizationComponents

section HorizontalExactness

variable {k : Type u} [Field k]

private theorem component_transport {C D : CochainComplex (ModuleCat.{u} k) ℤ}
    (f : C ⟶ D) {q q' : ℤ} (e : q = q') :
    f.f q ≫ (D.XIsoOfEq e).hom = (C.XIsoOfEq e).hom ≫ f.f q' := by
  subst q'
  simp

private theorem barHorizontal_transport (B : BarBicomplex k) (n q : ℤ) (p : ℕ)
    (e : n - p = q) (e' : n + 1 - (p + 1 : ℕ) = q) :
    barHorizontal B n p ≫ ((B.X (p + 1)).XIsoOfEq e').hom =
      ((B.X p).XIsoOfEq e).hom ≫ (B.d p (p + 1)).f q := by
  simp only [barHorizontal, XIsoOfEq, eqToIso.hom, Category.assoc, eqToHom_trans]
  exact component_transport (B.d p (p + 1)) e

private theorem zero_XIsoOfEq (B : BarBicomplex k) {q q' : ℤ} (e : q = q') :
    ((B.X 0).XIsoOfEq e).hom = (B.XXIsoOfEq _ _ _ (rfl : (0 : ℕ) = 0) e).hom := by
  subst q'
  simp

/-- In bar degree zero the coefficient degree equals the total degree
(X lines 4345–4353). -/
private def barZeroIso (B : BarBicomplex k) (n : ℤ) : barTerm B n 0 ≅ (B.X 0).X n :=
  (B.X 0).XIsoOfEq (show n - ((0 : ℕ) : ℤ) = n by simp)

@[reassoc]
private theorem barZeroIso_hom_ι (B : BarBicomplex k) (n : ℤ)
    (h : ComplexShape.π (.up ℕ) (.up ℤ) (.up ℤ) (0, n) = n) :
    (barZeroIso B n).hom ≫ B.ιTotal (.up ℤ) 0 n n h = barι B n 0 := by
  unfold barZeroIso
  rw [zero_XIsoOfEq]
  exact B.XXIsoOfEq_hom_ιTotal (.up ℤ) rfl (by simp) n h

variable (k) (H : Type u) [Ring H] [Bialgebra k H]
variable (K : CochainComplex (ComoduleCat.{u, u, u} k H) ℤ)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison in diagonal coordinates is the inclusion of fixed vectors
in the bar-degree-zero summand (X lines 4345–4353 and 4923–4926). -/
private theorem fixedToBarTotalization_f_diagonal (n : ℤ) :
    ((fixedToBarTotalization k H).app K).f n =
      fixedι k H (K.X n) ≫ (barZeroIso ((barBicomplex k H).obj K) n).inv ≫
        barι ((barBicomplex k H).obj K) n 0 := by
  have h₀ : ComplexShape.π (.up ℕ) (.up ℤ) (.up ℤ) (0, n) = n := by
    change (0 : ℤ) + n = n
    omega
  rw [fixedToBarTotalization_f k H K n h₀, ← barZeroIso_hom_ι _ n h₀,
    Iso.inv_hom_id_assoc]

/-- In positive bar degree, a horizontal cocycle with injective coefficients is a
horizontal coboundary (X lines 4345–4353 and 4923–4926). -/
private theorem barHorizontal_exact_of_injective (n : ℤ) (p : ℕ) [Injective (K.X (n - p))] :
    Function.Exact (barHorizontal ((barBicomplex k H).obj K) n p)
      (barHorizontal ((barBicomplex k H).obj K) (n + 1) (p + 1)) := by
  let B := (barBicomplex k H).obj K
  let q := n - p
  have e₁ : n + 1 - (p + 1 : ℕ) = q := by dsimp [q]; omega
  have e₂ : n + 1 + 1 - (p + 1 + 1 : ℕ) = q := by dsimp [q]; omega
  let I₁ := (B.X (p + 1)).XIsoOfEq e₁
  let I₂ := (B.X (p + 1 + 1)).XIsoOfEq e₂
  have h₁ : barHorizontal B n p ≫ I₁.hom = (B.d p (p + 1)).f q := by
    rw [barHorizontal_transport B n q p rfl e₁]
    simp
  have h₂ : barHorizontal B (n + 1) (p + 1) ≫ I₂.hom =
      I₁.hom ≫ (B.d (p + 1) (p + 1 + 1)).f q :=
    barHorizontal_transport B (n + 1) q (p + 1) e₁ e₂
  intro x
  constructor
  · intro hx
    have hx' : ((B.d (p + 1) (p + 1 + 1)).f q).hom (I₁.hom x) = 0 := by
      have hh := CategoryTheory.congr_fun h₂ x
      change I₂.hom (barHorizontal B (n + 1) (p + 1) x) =
        ((B.d (p + 1) (p + 1 + 1)).f q).hom (I₁.hom x) at hh
      rw [← hh, hx, map_zero]
    obtain ⟨y, hy⟩ := exists_barRow_d_eq_of_injective k H K q p (I₁.hom x) hx'
    refine ⟨y, ?_⟩
    apply (ModuleCat.mono_iff_injective I₁.hom).mp inferInstance
    exact (CategoryTheory.congr_fun h₁ y).trans hy
  · rintro ⟨y, rfl⟩
    apply (ModuleCat.mono_iff_injective I₂.hom).mp inferInstance
    rw [map_zero]
    calc
      I₂.hom (barHorizontal B (n + 1) (p + 1) (barHorizontal B n p y)) =
          ((B.d (p + 1) (p + 1 + 1)).f q).hom (I₁.hom (barHorizontal B n p y)) :=
        CategoryTheory.congr_fun h₂ _
      _ = ((B.d (p + 1) (p + 1 + 1)).f q).hom (((B.d p (p + 1)).f q).hom y) := by
        rw [show I₁.hom (barHorizontal B n p y) = ((B.d p (p + 1)).f q).hom y from
          CategoryTheory.congr_fun h₁ y]
      _ = 0 := CategoryTheory.congr_fun (B.d_f_comp_d_f p (p + 1) (p + 1 + 1) q) y

/-- A degree-zero diagonal cochain with vanishing horizontal differential is
the image of a fixed vector (X lines 4345–4353 and 4923–4926). -/
private theorem exists_fixedToBarTotalization_eq
    (n : ℤ) (x : barTerm ((barBicomplex k H).obj K) n 0)
    (hx : barHorizontal ((barBicomplex k H).obj K) n 0 x = 0) :
    ∃ y : ((fixedCochainFunctor k H).obj K).X n,
      ((fixedToBarTotalization k H).app K).f n y = barι ((barBicomplex k H).obj K) n 0 x := by
  let B := (barBicomplex k H).obj K
  have e₀ : n - ((0 : ℕ) : ℤ) = n := by simp
  have e₁ : n + 1 - ((0 + 1 : ℕ) : ℤ) = n := by omega
  let I := (B.X 0).XIsoOfEq e₀
  have hd : ((B.d 0 1).f n).hom (I.hom x) = 0 := by
    have hd := CategoryTheory.congr_fun (barHorizontal_transport B n n 0 e₀ e₁) x
    change ((B.X 1).XIsoOfEq e₁).hom (barHorizontal B n 0 x) =
      ((B.d 0 1).f n).hom (I.hom x) at hd
    rw [← hd, hx, map_zero]
  obtain ⟨y, hy⟩ := exists_fixedι_eq k H (K.X n) (I.hom x) hd
  refine ⟨y, ?_⟩
  have h₀ : ComplexShape.π (.up ℕ) (.up ℤ) (.up ℤ) (0, n) = n := by
    change (0 : ℤ) + n = n
    omega
  rw [fixedToBarTotalization_f k H K n h₀]
  change B.ιTotal (.up ℤ) 0 n n h₀ ((fixedι k H (K.X n)).hom y) = barι B n 0 x
  rw [hy]
  exact CategoryTheory.congr_fun (barZeroIso_hom_ι B n h₀) x

end HorizontalExactness

section Cohomology

variable {k : Type*} [Field k]
variable {K L : CochainComplex (ModuleCat k) ℤ}

private theorem cocycle_class_eq_zero_iff (K : CochainComplex (ModuleCat k) ℤ)
    (n : ℤ) (x : K.cycles n) :
    K.homologyπ n x = 0 ↔ ∃ y : K.X (n - 1), K.iCycles n x = K.d (n - 1) n y := by
  have hprev : (ComplexShape.up ℤ).prev n = n - 1 := by simp
  let S := ShortComplex.mk (K.toCycles (n - 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n - 1) n)
  have hS : S.Exact := S.exact_of_g_is_cokernel (K.homologyIsCokernel (n - 1) n hprev)
  have hi := ModuleCat.mono_iff_injective (K.iCycles n) |>.mp inferInstance
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (S.moduleCat_exact_iff.mp hS) x hx
    refine ⟨y, ?_⟩
    rw [← hy]
    exact CategoryTheory.congr_fun (K.toCycles_i (n - 1) n) y
  · rintro ⟨y, hy⟩
    have heq : K.toCycles (n - 1) n y = x := hi
      ((CategoryTheory.congr_fun (K.toCycles_i (n - 1) n) y).trans hy.symm)
    rw [← heq]
    exact S.moduleCat_zero_apply y

/-- A cochain map induces an isomorphism on cohomology if it represents every
cocycle up to a coboundary and reflects coboundaries among cocycles
(for the bar comparison, X lines 4345–4353 and 4923–4926). -/
private theorem quasiIsoAt_of_cocycles (f : K ⟶ L) (n : ℤ)
    (hs : ∀ z : L.X n, L.d n (n + 1) z = 0 →
      ∃ x : K.X n, K.d n (n + 1) x = 0 ∧
        ∃ y : L.X (n - 1), z = f.f n x + L.d (n - 1) n y)
    (hi : ∀ x : K.X n, K.d n (n + 1) x = 0 →
      (∃ y : L.X (n - 1), f.f n x = L.d (n - 1) n y) →
        ∃ y : K.X (n - 1), x = K.d (n - 1) n y) :
    QuasiIsoAt f n := by
  have hcycle (C : CochainComplex (ModuleCat k) ℤ) (z : C.cycles n) :
      C.d n (n + 1) (C.iCycles n z) = 0 :=
    CategoryTheory.congr_fun (C.iCycles_d n (n + 1)) z
  have hcomm (z : K.cycles n) : L.iCycles n (cyclesMap f n z) = f.f n (K.iCycles n z) :=
    CategoryTheory.congr_fun (cyclesMap_i f n) z
  have hπ (z : K.cycles n) :
      homologyMap f n (K.homologyπ n z) = L.homologyπ n (cyclesMap f n z) :=
    CategoryTheory.congr_fun (homologyπ_naturality f n) z
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have hmono : Mono (homologyMap f n) := by
    rw [ModuleCat.mono_iff_injective]
    apply (injective_iff_map_eq_zero (homologyMap f n).hom).2
    intro a ha
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance a
    have hz : L.homologyπ n (cyclesMap f n x) = 0 := (hπ x).symm.trans ha
    obtain ⟨y, hy⟩ := (cocycle_class_eq_zero_iff L n _).mp hz
    rw [hcomm] at hy
    exact (cocycle_class_eq_zero_iff K n x).mpr (hi _ (hcycle K x) ⟨y, hy⟩)
  have hepi : Epi (homologyMap f n) := by
    rw [ModuleCat.epi_iff_surjective]
    intro a
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance a
    obtain ⟨x, hx, y, hy⟩ := hs _ (hcycle L z)
    let c : K.cycles n := K.cyclesMk x (n + 1) (by simp) hx
    have hc : K.iCycles n c = x := K.i_cyclesMk x (n + 1) (by simp) hx
    refine ⟨K.homologyπ n c, ?_⟩
    rw [hπ]
    have hz : L.homologyπ n (z - cyclesMap f n c) = 0 := by
      apply (cocycle_class_eq_zero_iff L n _).mpr
      refine ⟨y, ?_⟩
      rw [map_sub, hcomm, hc, hy, add_sub_cancel_left]
    exact (sub_eq_zero.mp (by simpa only [map_sub] using hz)).symm
  exact isIso_of_mono_of_epi (homologyMap f n)

end Cohomology

section FiniteDiagonal

variable {k : Type*} [Field k]
variable {T : CochainComplex (ModuleCat k) ℤ} {A : ℤ → ℕ → ModuleCat k}

/-- In a totalization with exact positive horizontal degrees, eliminate the
positive components of a cochain with differential supported in degree zero
(X lines 4345–4353 and 4923–4926). -/
private theorem exists_barDegreeZero_add_boundary
    (ι : ∀ n p, A n p ⟶ T.X n) (π : ∀ n p, T.X n ⟶ A n p)
    (h : ∀ n p, A n p ⟶ A (n + 1) (p + 1))
    (v : ∀ n p, A n p ⟶ A (n + 1) p)
    (n : ℤ) (x : T.X (n + 1))
    (hself : ∀ p (a : A (n + 1) p), π (n + 1) p (ι (n + 1) p a) = a)
    (hne : ∀ p q (a : A (n + 1) p), p ≠ q → π (n + 1) q (ι (n + 1) p a) = 0)
    (hext : ∀ {z w : T.X (n + 1)}, (∀ p, π (n + 1) p z = π (n + 1) p w) → z = w)
    (hdι : ∀ p (a : A n p), T.d n (n + 1) (ι n p a) =
      ι (n + 1) (p + 1) (h n p a) + ι (n + 1) p (v n p a))
    (hdπ : ∀ p (z : T.X (n + 1)), π (n + 1 + 1) (p + 1) (T.d (n + 1) (n + 1 + 1) z) =
      h (n + 1) p (π (n + 1) p z) + v (n + 1) (p + 1) (π (n + 1) (p + 1) z))
    (hexact : ∀ p, Function.Exact (h n p) (h (n + 1) (p + 1)))
    (hsupport : ∃ s : ℕ, ∀ p, s < p → π (n + 1) p x = 0)
    (hdx : ∀ p : ℕ, 0 < p → π (n + 1 + 1) p (T.d (n + 1) (n + 1 + 1) x) = 0) :
    ∃ (y : T.X n) (x₀ : A (n + 1) 0),
      x = ι (n + 1) 0 x₀ + T.d n (n + 1) y ∧
      T.d (n + 1) (n + 1 + 1) (ι (n + 1) 0 x₀) = T.d (n + 1) (n + 1 + 1) x := by
  have hdd (y : T.X n) : T.d (n + 1) (n + 1 + 1) (T.d n (n + 1) y) = 0 :=
    CategoryTheory.congr_fun (T.d_comp_d n (n + 1) (n + 1 + 1)) y
  have eliminate (s : ℕ) (z : T.X (n + 1)) (hz : ∀ p, s < p → π (n + 1) p z = 0)
      (hdz : ∀ p : ℕ, 0 < p → π (n + 1 + 1) p (T.d (n + 1) (n + 1 + 1) z) = 0) :
      ∃ (y : T.X n) (z₀ : A (n + 1) 0), z = ι (n + 1) 0 z₀ + T.d n (n + 1) y := by
    induction s generalizing z with
    | zero =>
      refine ⟨0, π (n + 1) 0 z, ?_⟩
      rw [map_zero, add_zero]
      apply hext
      intro p
      cases p with
      | zero => exact (hself 0 _).symm
      | succ p => rw [hz _ (Nat.zero_lt_succ p), hne _ _ _ (by omega)]
    | succ s ih =>
      have hclosed : h (n + 1) (s + 1) (π (n + 1) (s + 1) z) = 0 := by
        have heq := hdz (s + 1 + 1) (by omega)
        rw [hdπ, hz (s + 1 + 1) (by omega), map_zero, add_zero] at heq
        exact heq
      obtain ⟨a, ha⟩ := (hexact s _).mp hclosed
      let w := ι n s a
      let r := z - T.d n (n + 1) w
      have hr (p : ℕ) (hp : s < p) : π (n + 1) p r = 0 := by
        dsimp only [r, w]
        rw [map_sub, hdι, map_add, hne s p _ (by omega), add_zero]
        obtain rfl | hp' : p = s + 1 ∨ s + 1 < p := by omega
        · rw [hself, ha, sub_self]
        · rw [hne _ _ _ (by omega), hz p hp', sub_zero]
      have hdr (p : ℕ) (hp : 0 < p) :
          π (n + 1 + 1) p (T.d (n + 1) (n + 1 + 1) r) = 0 := by
        rw [show T.d (n + 1) (n + 1 + 1) r = T.d (n + 1) (n + 1 + 1) z by
          dsimp only [r]
          rw [map_sub, hdd, sub_zero]]
        exact hdz p hp
      obtain ⟨y, z₀, hy⟩ := ih r hr hdr
      refine ⟨y + w, z₀, ?_⟩
      dsimp only [r] at hy
      rw [map_add, ← add_assoc, ← hy, sub_add_cancel]
  obtain ⟨s, hs⟩ := hsupport
  obtain ⟨y, x₀, hx⟩ := eliminate s x hs hdx
  refine ⟨y, x₀, hx, ?_⟩
  rw [hx, map_add, hdd, add_zero]

end FiniteDiagonal

variable (k : Type u) [Field k] (H : Type u) [Ring H] [Bialgebra k H]
variable (K : CochainComplex (ComoduleCat.{u, u, u} k H) ℤ)

local notation "B" => Functor.obj (barBicomplex k H) K
local notation "T" => total B (ComplexShape.up ℤ)
local notation "D" => Functor.obj (fixedCochainFunctor k H) K

private abbrev comparison : D ⟶ T := (fixedToBarTotalization k H).app K

local notation "F" => comparison k H K

private theorem barι_barπ_self_apply (n : ℤ) (p : ℕ) (x : barTerm B n p) :
    barπ B n p (barι B n p x) = x :=
  CategoryTheory.congr_fun (barι_barπ_self B n p) x

private theorem barι_barπ_ne_apply (n : ℤ) {p q : ℕ} (h : p ≠ q) (x : barTerm B n p) :
    barπ B n q (barι B n p x) = 0 :=
  CategoryTheory.congr_fun (barι_barπ_ne B n h) x

private theorem barι_d_apply (n : ℤ) (p : ℕ) (x : barTerm B n p) :
    (T).d n (n + 1) (barι B n p x) =
      barι B (n + 1) (p + 1) (barHorizontal B n p x) +
        barι B (n + 1) p (barVertical B n p x) :=
  CategoryTheory.congr_fun (barι_d B n p) x

private theorem d_barπ_succ_apply (n : ℤ) (p : ℕ) (x : (T).X n) :
    barπ B (n + 1) (p + 1) ((T).d n (n + 1) x) =
      barHorizontal B n p (barπ B n p x) + barVertical B n (p + 1) (barπ B n (p + 1) x) :=
  CategoryTheory.congr_fun (d_barπ_succ B n p) x

private theorem exists_barDegreeZero_add_boundary_for_bar (b n₀ n : ℤ)
    [K.IsStrictlyGE b] (he : n₀ + 1 = n) (x : (T).X n)
    (hexact : ∀ p : ℕ,
      Function.Exact (barHorizontal B n₀ p) (barHorizontal B (n₀ + 1) (p + 1)))
    (hdx : ∀ p : ℕ, 0 < p → barπ B (n + 1) p ((T).d n (n + 1) x) = 0) :
    ∃ (y : (T).X n₀) (x₀ : barTerm B n 0),
      x = barι B n 0 x₀ + (T).d n₀ n y ∧
      (T).d n (n + 1) (barι B n 0 x₀) = (T).d n (n + 1) x := by
  subst n
  exact exists_barDegreeZero_add_boundary (barι B) (barπ B) (barHorizontal B)
    (barVertical B) n₀ x (barι_barπ_self_apply k H K _) (fun _ _ x h =>
      barι_barπ_ne_apply k H K _ h x) (barDiagonal_hom_ext k H K b _)
    (barι_d_apply k H K _) (d_barπ_succ_apply k H K _) hexact
    ⟨(n₀ + 1 - b + 1).toNat, fun p hp => barπ_apply_of_bound k H K b _ p hp.le x⟩ hdx

private theorem fixedToBarTotalization_f_injective (n : ℤ) :
    Function.Injective ((F).f n) := by
  intro x y he
  rw [fixedToBarTotalization_f_diagonal] at he
  have hp := congrArg (barπ B n 0).hom he
  change barπ B n 0 (barι B n 0 ((barZeroIso B n).inv (fixedι k H (K.X n) x))) =
    barπ B n 0 (barι B n 0 ((barZeroIso B n).inv (fixedι k H (K.X n) y))) at hp
  rw [barι_barπ_self_apply, barι_barπ_self_apply] at hp
  exact fixedι_injective k H (K.X n)
    ((ModuleCat.mono_iff_injective (barZeroIso B n).inv).mp inferInstance hp)

private theorem barπ_fixedToBarTotalization (n : ℤ) (p : ℕ) (hp : 0 < p) (x : (D).X n) :
    barπ B n p ((F).f n x) = 0 := by
  rw [fixedToBarTotalization_f_diagonal]
  exact barι_barπ_ne_apply k H K n (Nat.ne_of_lt hp) _

private theorem fixedToBarTotalization_comm_apply (n m : ℤ) (x : (D).X n) :
    (T).d n m ((F).f n x) = (F).f m ((D).d n m x) :=
  CategoryTheory.congr_fun ((F).comm n m) x

private theorem exists_fixedToBarTotalization_eq_of_d (n : ℤ) (x : barTerm B n 0)
    (hx : barπ B (n + 1) 1 ((T).d n (n + 1) (barι B n 0 x)) = 0) :
    ∃ y : (D).X n, (F).f n y = barι B n 0 x := by
  apply exists_fixedToBarTotalization_eq
  rw [barι_d_apply, map_add, barι_barπ_self_apply,
    barι_barπ_ne_apply k H K _ (by decide : (0 : ℕ) ≠ 1), add_zero] at hx
  exact hx

public section

/-- Given a bounded-below cochain complex `K` of rational comodules (`K.IsStrictlyGE b`) whose
terms are injective, the natural inclusion of the fixed-vector complex into the signed bar
totalization is a quasi-isomorphism (X lines 4345–4353 and 4923–4926). -/
theorem quasiIso_fixedToBarTotalization (b : ℤ) [K.IsStrictlyGE b]
    (hinj : ∀ q : ℤ, Injective (K.X q)) :
    QuasiIso ((fixedToBarTotalization k H).app K) := by
  change QuasiIso (F)
  rw [quasiIso_iff]
  intro n
  have reduce (m : ℤ) (z : (T).X m)
      (hz : ∀ p : ℕ, 0 < p → barπ B (m + 1) p ((T).d m (m + 1) z) = 0) :
      ∃ (y : (T).X (m - 1)) (v : (D).X m),
        z = (F).f m v + (T).d (m - 1) m y ∧
        (T).d m (m + 1) ((F).f m v) = (T).d m (m + 1) z := by
    obtain ⟨y, x₀, hy, hx₀⟩ := exists_barDegreeZero_add_boundary_for_bar k H K b
      (m - 1) m (by omega) z (fun p => by
        let := hinj (m - 1 - p)
        exact barHorizontal_exact_of_injective k H K (m - 1) p) hz
    obtain ⟨v, hv⟩ := exists_fixedToBarTotalization_eq_of_d k H K m x₀
      (by rw [hx₀]; exact hz 1 (by decide))
    exact ⟨y, v, by rw [hv, hy], by rw [hv, hx₀]⟩
  apply quasiIsoAt_of_cocycles (F) n
  · intro z hz
    obtain ⟨y, v, hv, hd⟩ := reduce n z (fun p _ => by rw [hz, map_zero])
    refine ⟨v, ?_, y, hv⟩
    apply fixedToBarTotalization_f_injective k H K (n + 1)
    rw [← fixedToBarTotalization_comm_apply, hd, hz, map_zero]
  · intro v _ hv
    obtain ⟨z, hz⟩ := hv
    have hdz : ∀ p : ℕ, 0 < p →
        barπ B (n - 1 + 1) p ((T).d (n - 1) (n - 1 + 1) z) = 0 := by
      intro p hp
      have he : n - 1 + 1 = n := by omega
      rw [he, ← hz]
      exact barπ_fixedToBarTotalization k H K n p hp v
    obtain ⟨_, w, _, hd⟩ := reduce (n - 1) z hdz
    refine ⟨w, fixedToBarTotalization_f_injective k H K n ?_⟩
    rw [← fixedToBarTotalization_comm_apply, hz]
    rw [show n - 1 + 1 = n by omega] at hd
    exact hd.symm

end

end

end ExoticS4.ArcGroup.Reduction.Standard
