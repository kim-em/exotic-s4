module

public import ExoticS4.Lib.Algebra.Toolkit
public import ExoticS4.Lib.Homological.DGCat.BarLength
public import ExoticS4.Lib.Homological.Kunneth

/-!
# Locally nilpotent slot actions over a field

The signed Künneth map identifies the cohomology of a tensor of string
factors with the tensor of the cohomologies. This gives the field case of
F l.2773–2782 for endomorphisms of bidegree zero.
-/

@[expose] public section

namespace ExoticS4

open TensorProduct
open scoped DirectSum

section Modules

variable {k M N : Type} [CommRing k] [AddCommGroup M] [AddCommGroup N]
  [Module k M] [Module k N]

/-- Local nilpotence on either tensor factor implies it on the tensor product. -/
theorem tensorMap_locallyNilpotent (f : M →ₗ[k] M) (g : N →ₗ[k] N)
    (h : (∀ x, ∃ n : ℕ, (f ^ n) x = 0) ∨ (∀ y, ∃ n : ℕ, (g ^ n) y = 0)) :
    ∀ z : M ⊗[k] N, ∃ n : ℕ, ((TensorProduct.map f g) ^ n) z = 0 := by
  intro z
  refine TensorProduct.inductionOn z ?_ ?_
  · exact fun x y => h.elim
      (fun hf => let ⟨n, hn⟩ := hf x
        ⟨n, by rw [TensorProduct.map_pow, TensorProduct.map_tmul, hn, zero_tmul]⟩)
      (fun hg => let ⟨n, hn⟩ := hg y
        ⟨n, by rw [TensorProduct.map_pow, TensorProduct.map_tmul, hn, tmul_zero]⟩)
  exact fun x y ⟨m, hm⟩ ⟨n, hn⟩ =>
    ⟨max m n, by
      simp only [map_add, Module.End.pow_map_zero_of_le (le_max_left m n) hm,
        Module.End.pow_map_zero_of_le (le_max_right m n) hn, add_zero]⟩

/-- A surjective intertwiner descends elementwise local nilpotence. -/
theorem locallyNilpotent_of_semiconj (j : M →ₗ[k] N) (hj : Function.Surjective j)
    {f : M →ₗ[k] M} {g : N →ₗ[k] N} (hs : Function.Semiconj j f g)
    (h : ∀ x, ∃ n : ℕ, (f ^ n) x = 0) :
    ∀ y, ∃ n : ℕ, (g ^ n) y = 0 := by
  exact fun y =>
    let ⟨x, hx⟩ := hj y
    let ⟨n, hn⟩ := h x
    have he : j ((f ^ n) x) = (g ^ n) (j x) := by
      simpa only [FunLike.coe_pow_eq_iterate] using hs.iterate_right n x
    ⟨n, hx ▸ he.symm.trans ((congrArg j hn).trans (map_zero j))⟩

end Modules

open Classical in
/-- Finite support lets one choose a single exponent for a sum of string
classes, even when the set of strings is infinite (F l.2781–2782). -/
theorem directSum_lmap_locallyNilpotent {k ι : Type} [CommRing k] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (f : ∀ i, V i →ₗ[k] V i) (hf : ∀ i x, ∃ n : ℕ, (f i ^ n) x = 0) :
    ∀ z : ⨁ i, V i, ∃ n : ℕ, (DirectSum.lmap f ^ n) z = 0 := by
  intro z
  refine DirectSum.induction_on z ⟨0, map_zero _⟩ ?_
    (fun x y ⟨m, hm⟩ ⟨n, hn⟩ => ⟨max m n, by
      simp only [map_add, Module.End.pow_map_zero_of_le (le_max_left m n) hm,
        Module.End.pow_map_zero_of_le (le_max_right m n) hn, add_zero]⟩)
  exact fun i x =>
    let incl := DirectSum.lof k ι V i
    let ⟨n, hn⟩ := hf i x
    have hs : Function.Semiconj incl (f i) (DirectSum.lmap f) :=
      fun y => (DirectSum.lmap_lof f i y).symm
    have he : incl ((f i ^ n) x) = (DirectSum.lmap f ^ n) (incl x) := by
      simpa only [FunLike.coe_pow_eq_iterate] using hs.iterate_right n x
    ⟨n, he.symm.trans ((congrArg incl hn).trans (map_zero incl))⟩

namespace GComplex

variable {k : Type} [Field k] {A B : GComplex k}

/-- A locally nilpotent action on either factor's cohomology remains locally
nilpotent after tensoring over a field (F l.2773–2779). -/
theorem Hom.tensorMap_mapH_locallyNilpotent (f : Hom A A) (g : Hom B B)
    (h : (∀ x, ∃ n : ℕ, (f.mapH ^ n) x = 0) ∨ (∀ y, ∃ n : ℕ, (g.mapH ^ n) y = 0)) :
    ∀ z, ∃ n : ℕ, ((f.tensorMap g).mapH ^ n) z = 0 :=
  locallyNilpotent_of_semiconj (kunnethMap A B) (kunnethMap_bijective A B).2
    (fun x => (LinearMap.congr_fun (kunnethMap_natural f g) x).symm)
    (tensorMap_locallyNilpotent f.mapH g.mapH h)

/-- The sum of independently acting degree-zero end differences on two
factors is locally nilpotent on tensor cohomology (F l.2779–2782). -/
theorem tensorSlotSum_mapH_locallyNilpotent (f : Hom A A) (g : Hom B B)
    (hf : ∀ x, ∃ n : ℕ, (f.mapH ^ n) x = 0) (hg : ∀ y, ∃ n : ℕ, (g.mapH ^ n) y = 0) :
    ∀ z, ∃ n : ℕ, (((f.tensorMap (Hom.id B)).mapH +
      ((Hom.id A).tensorMap g).mapH) ^ n) z = 0 := by
  let left := TensorProduct.map f.mapH (Hom.id B).mapH
  let right := TensorProduct.map (Hom.id A).mapH g.mapH
  have idA : (Hom.id A).mapH = (1 : A.H →ₗ[k] A.H) := LinearMap.ext (Hom.mapH_id A)
  have idB : (Hom.id B).mapH = (1 : B.H →ₗ[k] B.H) := LinearMap.ext (Hom.mapH_id B)
  have hc : Commute left right := by
    show left * right = right * left
    simp only [left, right, idA, idB, ← TensorProduct.map_mul, mul_one, one_mul]
  refine locallyNilpotent_of_semiconj (kunnethMap A B) (kunnethMap_bijective A B).2
    (f := left + right) ?_
    (locallyNilpotent_add left right hc (tensorMap_locallyNilpotent _ _ (.inl hf))
      (tensorMap_locallyNilpotent _ _ (.inr hg)))
  exact fun x => by
    simpa only [left, right, LinearMap.add_apply, map_add, LinearMap.comp_apply] using
      congrArg₂ (· + ·)
        (LinearMap.congr_fun (kunnethMap_natural f (Hom.id B)) x).symm
        (LinearMap.congr_fun (kunnethMap_natural (Hom.id A) g) x).symm

end GComplex

namespace DGCat

variable {k : Type} [CommRing k] {C : DGCat k}

open Classical in
/-- When string classes span the internal layers and intertwine the top
difference, their locally nilpotent actions imply total sewn end nilpotence
(F l.2779–2786). The string identification is supplied by the sewn model. -/
theorem end_difference_locallyNilpotent_of_stringActions
    (M : C.RightModule) (L : C.LeftModule)
    (left right : GComplex.Hom (barTensor M L) (barTensor M L))
    (hl : PreservesLength M L left) (hr : PreservesLength M L right)
    {I : ℕ → Type} {V : ∀ n, I n → Type}
    [∀ n i, AddCommGroup (V n i)] [∀ n i, Module k (V n i)]
    (strings : ∀ n, (⨁ i, V n i) →ₗ[k] (barLayer M L n).H)
    (hstrings : ∀ n, Function.Surjective (strings n))
    (actions : ∀ n (i : I n), V n i →ₗ[k] V n i)
    (hAction : ∀ n, Function.Semiconj (strings n) (DirectSum.lmap (actions n))
      ((barTopMap M L left hl n).mapH - (barTopMap M L right hr n).mapH))
    (hnil : ∀ n i x, ∃ j : ℕ, ((actions n i) ^ j) x = 0) :
    ∀ ξ : (barTensor M L).H, ∃ j, ((left.mapH - right.mapH) ^ j) ξ = 0 :=
  end_difference_locallyNilpotent_of_layers M L left right hl hr fun n =>
    locallyNilpotent_of_semiconj (strings n) (hstrings n) (hAction n)
      (directSum_lmap_locallyNilpotent (actions n) (hnil n))

end DGCat

end ExoticS4
