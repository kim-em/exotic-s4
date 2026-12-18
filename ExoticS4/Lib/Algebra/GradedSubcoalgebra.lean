/-
Graded subcoalgebras through an element of a graded coalgebra over a field.
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.Finite

/-!
# Finite graded subcoalgebras of a graded coalgebra (F l.≈3981-3984)

Let `C` be a coalgebra over a field `k` with a direct-sum decomposition `C = ⊕_{i ∈ ι} 𝒜 i`,
indexed by an additive commutative group `ι`, for which the coproduct is homogeneous:
`Δ(𝒜 s) ⊆ ∑_a 𝒜 a ⊗ 𝒜 (s − a)`. Paper F (proof of Lemma 6.5, F l.≈3981-3984) argues that every
element lies in a finite-dimensional subcoalgebra (the fundamental theorem of coalgebras), and
that adjoining the homogeneous components of a basis gives a finite-dimensional graded
subcoalgebra. This file proves the second step.

The fundamental theorem of coalgebras is
`TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem`: every element of a coalgebra over
a field lies in a finite-dimensional subcoalgebra `D`, that is, a submodule with
`Δ(D) ⊆ D ⊗ D`.

## Main results

* `gradedProj 𝒜 i`: the projection `C → 𝒜 i ⊆ C` onto the degree-`i` component.
* `map_comul_gradedPiece_le`: for a subcoalgebra `D`, the homogeneous components
  `D_s = π_s(D) ⊆ 𝒜 s` satisfy `Δ(D_s) ⊆ ∑_a D_a ⊗ D_{s − a}`. The proof uses
  `(π_a ⊗ π_{s−a}) ∘ Δ = (π_a ⊗ π_{s−a}) ∘ Δ ∘ π_s`, a consequence of homogeneity.
* `exists_gradedPiece_eq_bot`: if `D` is finite-dimensional, only finitely many `D_s` are nonzero.
* `exists_graded_subcoalgebra_mem`: every element `x` lies in `∑_{s ∈ S} D_s` for a family
  `D_s ⊆ 𝒜 s` of finite-dimensional subspaces, nonzero only for `s` in a finite set `S`, with
  `Δ(D_s) ⊆ ∑_a D_a ⊗ D_{s − a}`.
-/

@[expose] public section

noncomputable section

namespace ExoticS4

open TensorProduct

variable {k C ι : Type*} [Field k] [AddCommGroup C] [Module k C]

section Homogeneous

variable [AddCommGroup ι] [CoalgebraStruct k C] (𝒜 : ι → Submodule k C)

/-- Homogeneity of the coproduct: `Δ(𝒜 s) ⊆ ∑_a 𝒜 a ⊗ 𝒜 (s − a)`. -/
def IsHomogeneousComul : Prop :=
  ∀ s, (𝒜 s).map (Coalgebra.comul (R := k)) ≤
    ⨆ a, LinearMap.range (TensorProduct.map (𝒜 a).subtype (𝒜 (s - a)).subtype)

end Homogeneous

variable [DecidableEq ι] (𝒜 : ι → Submodule k C) [DirectSum.Decomposition 𝒜]

/-- The projection `π_i : C → C` onto the degree-`i` component `𝒜 i` of a direct-sum
decomposition `C = ⊕_i 𝒜 i`. -/
def gradedProj (i : ι) : C →ₗ[k] C :=
  (𝒜 i).subtype ∘ₗ DirectSum.component k ι (fun j => 𝒜 j) i ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem gradedProj_apply (i : ι) (x : C) :
    gradedProj 𝒜 i x = (DirectSum.decompose 𝒜 x i : C) := by
  simp [gradedProj, DirectSum.decomposeLinearEquiv_apply, ← DirectSum.apply_eq_component]

theorem gradedProj_mem (i : ι) (x : C) : gradedProj 𝒜 i x ∈ 𝒜 i := by
  rw [gradedProj_apply]
  exact Submodule.coe_mem _

theorem gradedProj_of_mem_same {i : ι} {x : C} (hx : x ∈ 𝒜 i) : gradedProj 𝒜 i x = x := by
  rw [gradedProj_apply, DirectSum.decompose_of_mem_same 𝒜 hx]

theorem gradedProj_of_mem_ne {i j : ι} {x : C} (hx : x ∈ 𝒜 j) (hij : j ≠ i) :
    gradedProj 𝒜 i x = 0 := by
  rw [gradedProj_apply, DirectSum.decompose_of_mem_ne 𝒜 hx hij]

/-- `π_a ⊗ π_b` is the identity on the image of `𝒜 c ⊗ 𝒜 e` in `C ⊗ C` if `(a, b) = (c, e)`,
and zero on it otherwise. -/
theorem map_gradedProj_of_mem_range (a b c e : ι) {z : C ⊗[k] C}
    (hz : z ∈ LinearMap.range (TensorProduct.map (𝒜 c).subtype (𝒜 e).subtype)) :
    TensorProduct.map (gradedProj 𝒜 a) (gradedProj 𝒜 b) z = if c = a ∧ e = b then z else 0 := by
  obtain ⟨w, rfl⟩ := hz
  induction w using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply]
    by_cases hca : c = a
    · by_cases heb : e = b
      · subst hca heb
        rw [gradedProj_of_mem_same 𝒜 x.property, gradedProj_of_mem_same 𝒜 y.property,
          ite_eq_left ⟨rfl, rfl⟩]
      · rw [gradedProj_of_mem_ne 𝒜 y.property heb, TensorProduct.tmul_zero,
          ite_eq_right (fun h => heb h.2)]
    · rw [gradedProj_of_mem_ne 𝒜 x.property hca, TensorProduct.zero_tmul,
        ite_eq_right (fun h => hca h.1)]
  | add w₁ w₂ h₁ h₂ =>
    rw [map_add, map_add, h₁, h₂]
    split_ifs <;> simp

/-- The degree-`s` homogeneous component `D_s = π_s(D) ⊆ 𝒜 s` of a submodule `D`. -/
def gradedPiece (D : Submodule k C) (s : ι) : Submodule k C :=
  D.map (gradedProj 𝒜 s)

theorem gradedPiece_le (D : Submodule k C) (s : ι) : gradedPiece (𝒜 := 𝒜) D s ≤ 𝒜 s := by
  rintro _ ⟨x, -, rfl⟩
  exact gradedProj_mem 𝒜 s x

/-- A finite-dimensional submodule has only finitely many nonzero homogeneous components. -/
theorem exists_gradedPiece_eq_bot (D : Submodule k C) [FiniteDimensional k D] :
    ∃ S : Finset ι, ∀ s ∉ S, gradedPiece (𝒜 := 𝒜) D s = ⊥ := by
  classical
  obtain ⟨T, hT⟩ := (Module.Finite.iff_fg (N := D)).mp inferInstance
  refine ⟨T.biUnion fun x => (DirectSum.decompose 𝒜 x).support, fun s hs => ?_⟩
  rw [gradedPiece, ← hT, Submodule.map_span, Submodule.span_eq_bot]
  rintro _ ⟨x, hx, rfl⟩
  rw [gradedProj_apply]
  have : s ∉ (DirectSum.decompose 𝒜 x).support := fun h =>
    hs (Finset.mem_biUnion.mpr ⟨x, hx, h⟩)
  rw [DFinsupp.notMem_support_iff.mp this, Submodule.coe_zero]

/-- An element of a submodule `D` lies in the sum of the homogeneous components of `D` in any
set of degrees outside of which they vanish. -/
theorem mem_iSup_gradedPiece (D : Submodule k C) (S : Finset ι)
    (hS : ∀ s ∉ S, gradedPiece (𝒜 := 𝒜) D s = ⊥) {x : C} (hx : x ∈ D) :
    x ∈ ⨆ s ∈ S, gradedPiece (𝒜 := 𝒜) D s := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hmem : (DirectSum.decompose 𝒜 x s : C) ∈ gradedPiece (𝒜 := 𝒜) D s :=
    ⟨x, hx, gradedProj_apply 𝒜 s x⟩
  by_cases h : s ∈ S
  · exact (le_iSup₂ (f := fun s _ => gradedPiece (𝒜 := 𝒜) D s) s h) hmem
  · rw [hS s h, Submodule.mem_bot] at hmem
    rw [hmem]
    exact Submodule.zero_mem _

section Coalgebra

variable [AddCommGroup ι] [CoalgebraStruct k C] {𝒜}

/-- For homogeneous `y` of degree `t` and `a + b ≠ t`, `(π_a ⊗ π_b)(Δ y) = 0`. -/
theorem map_gradedProj_comul_of_mem_of_add_ne (hΔ : IsHomogeneousComul 𝒜) {t : ι} {y : C}
    (hy : y ∈ 𝒜 t) {a b : ι} (hab : a + b ≠ t) :
    TensorProduct.map (gradedProj 𝒜 a) (gradedProj 𝒜 b) (Coalgebra.comul (R := k) y) = 0 := by
  refine Submodule.iSup_induction _
    (motive := fun z => TensorProduct.map (gradedProj 𝒜 a) (gradedProj 𝒜 b) z = 0)
    (hΔ t (Submodule.mem_map_of_mem hy)) (fun c z hz => ?_) (map_zero _)
    (fun z₁ z₂ h₁ h₂ => by simp only [map_add, h₁, h₂, add_zero])
  rw [map_gradedProj_of_mem_range 𝒜 a b c (t - c) hz,
    ite_eq_right (fun h => hab (by rw [← h.1, ← h.2, add_sub_cancel]))]

/-- Homogeneity of the coproduct gives `(π_a ⊗ π_{s−a}) ∘ Δ = (π_a ⊗ π_{s−a}) ∘ Δ ∘ π_s`. -/
theorem map_gradedProj_comul_gradedProj (hΔ : IsHomogeneousComul 𝒜) (a s : ι) (x : C) :
    TensorProduct.map (gradedProj 𝒜 a) (gradedProj 𝒜 (s - a))
        (Coalgebra.comul (R := k) (gradedProj 𝒜 s x)) =
      TensorProduct.map (gradedProj 𝒜 a) (gradedProj 𝒜 (s - a)) (Coalgebra.comul (R := k) x) := by
  have h := DirectSum.decompose_lhom_ext 𝒜
    (f := TensorProduct.map (gradedProj 𝒜 a) (gradedProj 𝒜 (s - a)) ∘ₗ
      Coalgebra.comul (R := k) ∘ₗ gradedProj 𝒜 s)
    (g := TensorProduct.map (gradedProj 𝒜 a) (gradedProj 𝒜 (s - a)) ∘ₗ
      Coalgebra.comul (R := k)) fun t => by
    ext ⟨y, hy⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    by_cases hts : t = s
    · subst hts
      rw [gradedProj_of_mem_same 𝒜 hy]
    · rw [gradedProj_of_mem_ne 𝒜 hy hts, map_zero, map_zero,
        map_gradedProj_comul_of_mem_of_add_ne hΔ hy (by rw [add_sub_cancel]; exact Ne.symm hts)]
  exact DFunLike.congr_fun h x

/-- **Homogeneous components of a subcoalgebra** (F l.≈3982-3984): if the coproduct is
homogeneous and `D` is a subcoalgebra, `Δ(D_s) ⊆ ∑_a D_a ⊗ D_{s − a}` for the homogeneous
components `D_s = π_s(D)`. -/
theorem map_comul_gradedPiece_le (hΔ : IsHomogeneousComul 𝒜) (D : TauCeti.Subcoalgebra k C)
    (s : ι) :
    (gradedPiece (𝒜 := 𝒜) D.toSubmodule s).map (Coalgebra.comul (R := k)) ≤
      ⨆ a, LinearMap.range (TensorProduct.map (gradedPiece (𝒜 := 𝒜) D.toSubmodule a).subtype
        (gradedPiece (𝒜 := 𝒜) D.toSubmodule (s - a)).subtype) := by
  classical
  rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
  set P : ι → C ⊗[k] C →ₗ[k] C ⊗[k] C :=
    fun a => TensorProduct.map (gradedProj 𝒜 a) (gradedProj 𝒜 (s - a))
  -- `Δ(π_s d) = ∑_c z_c` with `z_c ∈ 𝒜 c ⊗ 𝒜 (s − c)`, and `P c` picks out `z_c`.
  obtain ⟨F, hF⟩ := Submodule.mem_iSup_iff_exists_finset.mp
    (hΔ s (Submodule.mem_map_of_mem (gradedProj_mem 𝒜 s d)))
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hF
  have hP : ∀ a ∈ F, P a (Coalgebra.comul (R := k) (gradedProj 𝒜 s d)) = μ a := by
    intro a ha
    rw [← hμ, map_sum, Finset.sum_eq_single a]
    · rw [map_gradedProj_of_mem_range 𝒜 a (s - a) a (s - a) (μ a).property,
        ite_eq_left ⟨rfl, rfl⟩]
    · intro c _ hca
      rw [map_gradedProj_of_mem_range 𝒜 a (s - a) c (s - c) (μ c).property,
        ite_eq_right (fun h => hca h.1)]
    · exact fun h => absurd ha h
  -- `P a (Δ d)` lies in `D_a ⊗ D_{s − a}`, since `Δ d ∈ D ⊗ D`.
  have hPD : ∀ a, P a (Coalgebra.comul (R := k) d) ∈
      LinearMap.range (TensorProduct.map (gradedPiece (𝒜 := 𝒜) D.toSubmodule a).subtype
        (gradedPiece (𝒜 := 𝒜) D.toSubmodule (s - a)).subtype) := by
    intro a
    obtain ⟨w, hw⟩ := D.comul_mem hd
    refine ⟨TensorProduct.map ((gradedProj 𝒜 a).submoduleMap D.toSubmodule)
      ((gradedProj 𝒜 (s - a)).submoduleMap D.toSubmodule) w, ?_⟩
    rw [← hw]
    have key : TensorProduct.map (gradedPiece (𝒜 := 𝒜) D.toSubmodule a).subtype
          (gradedPiece (𝒜 := 𝒜) D.toSubmodule (s - a)).subtype ∘ₗ
        TensorProduct.map ((gradedProj 𝒜 a).submoduleMap D.toSubmodule)
          ((gradedProj 𝒜 (s - a)).submoduleMap D.toSubmodule) =
        P a ∘ₗ TensorProduct.map D.toSubmodule.subtype D.toSubmodule.subtype :=
      TensorProduct.ext' fun _ _ => rfl
    exact LinearMap.congr_fun key w
  rw [← hμ]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← hP a ha]
  rw [map_gradedProj_comul_gradedProj hΔ a s d]
  exact Submodule.mem_iSup_of_mem a (hPD a)

end Coalgebra

variable [AddCommGroup ι] [Coalgebra k C] {𝒜}

/-- **Finite-dimensional graded subcoalgebras** (Paper F, proof of Lemma 6.5, F l.≈3981-3984):
in a coalgebra over a field with a direct-sum decomposition `C = ⊕_s 𝒜 s` and homogeneous
coproduct, every element `x` lies in `∑_{s ∈ S} D_s` for finite-dimensional subspaces
`D_s ⊆ 𝒜 s`, nonzero only for `s` in a finite set `S`, with `Δ(D_s) ⊆ ∑_a D_a ⊗ D_{s − a}`.

The `D_s` are the homogeneous components of a finite-dimensional subcoalgebra through `x`
(fundamental theorem of coalgebras,
`TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem`). -/
theorem exists_graded_subcoalgebra_mem (hΔ : IsHomogeneousComul 𝒜) (x : C) :
    ∃ (D : ι → Submodule k C) (S : Finset ι),
      (∀ s, FiniteDimensional k (D s)) ∧ (∀ s, D s ≤ 𝒜 s) ∧ (∀ s ∉ S, D s = ⊥) ∧
      (∀ s, (D s).map (Coalgebra.comul (R := k)) ≤
        ⨆ a, LinearMap.range (TensorProduct.map (D a).subtype (D (s - a)).subtype)) ∧
      x ∈ ⨆ s ∈ S, D s := by
  obtain ⟨E, hE, hxE⟩ := TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := k) x
  obtain ⟨S, hS⟩ := exists_gradedPiece_eq_bot (𝒜 := 𝒜) E.toSubmodule
  exact ⟨gradedPiece (𝒜 := 𝒜) E.toSubmodule, S, fun s => inferInstanceAs
      (FiniteDimensional k (E.toSubmodule.map (gradedProj 𝒜 s))),
    gradedPiece_le (𝒜 := 𝒜) E.toSubmodule, hS, map_comul_gradedPiece_le hΔ E,
    mem_iSup_gradedPiece (𝒜 := 𝒜) E.toSubmodule S hS hxE⟩

end ExoticS4
