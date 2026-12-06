/-
Finite supported subdivision of bends and rounded cut profiles (F l.601–605, 709–713).
-/
module

public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
public import Mathlib.Geometry.Manifold.Algebra.Structures

import Mathlib.Tactic.Ring

/-! # Finite localization of a graph comparison

Distribute the displacement between the two graphs by a partition of unity
on the compact disagreement region. At each step the whole interpolated
track stays in the original vertical segment above each point.
-/

@[expose] public noncomputable section

open Set
open scoped Manifold ContDiff BigOperators

namespace ExoticS4.Movie

variable {E B M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [TopologicalSpace M] [ChartedSpace B M] [T2Space M] [IsManifold I ∞ M]

/-- A graph comparison supported in one base patch. Its entire active
track must stay in the allowed open collar (F l.601–605, 709–713). -/
structure GraphProfileStep (I : ModelWithCorners ℝ E B) (U : ι → Set M)
    (W : Set (M × ℝ)) (f g : M → ℝ) : Prop where
  /-- The first profile is smooth. -/
  smoothLeft : ContMDiff I 𝓘(ℝ, ℝ) ∞ f
  /-- The second profile is smooth. -/
  smoothRight : ContMDiff I 𝓘(ℝ, ℝ) ∞ g
  /-- A single patch contains the compactly supported change. -/
  localTrack : ∃ i, ∃ A : Set M, IsCompact A ∧ A ⊆ U i ∧ EqOn f g Aᶜ ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ A, (x, f x + t * (g x - f x)) ∈ W

/-- F l.601–605, 709–713: any smooth graph change with compact disagreement
inside a covered product collar admits finitely many supported graph
comparisons. The partition can use any open cover of the base. In particular
one can take base charts whose ambient collars avoid the protected exterior
and all labelled input balls. -/
theorem exists_graphProfileSubdivision
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {K : Set M} (hK : IsCompact K) (heq : EqOn f g Kᶜ)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x ∈ K, ∃ i, x ∈ U i)
    {W : Set (M × ℝ)}
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, (x, f x + t * (g x - f x)) ∈ W) :
    Relation.ReflTransGen (GraphProfileStep I U W) f g := by
  classical
  obtain ⟨s, ρ, hsub, -, hnonneg, hsum, hone⟩ :=
    hK.exists_finset_contMDiff_sum_eq_one I (n := ∞) le_rfl hU hcover
  let weight (t : Finset ι) (x : M) : ℝ := ∑ j ∈ t, ρ j x
  let profile (t : Finset ι) (x : M) : ℝ := f x + weight t x * (g x - f x)
  have hsmooth (t : Finset ι) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (profile t) :=
    hf.add ((ContMDiff.sum fun i _ => (ρ i).contMDiff).mul (hg.sub hf))
  have hzero : profile ∅ = f := funext fun x => by simp [profile, weight]
  have hfinal : profile s = g := funext fun x => by
    by_cases hx : x ∈ K
    · simp only [profile, weight, hone x hx, one_mul, add_comm (f x), sub_add_cancel]
    · simp [profile, heq hx]
  have hstep {t : Finset ι} {i : ι} (hi : i ∉ t) (ht : insert i t ⊆ s) :
      GraphProfileStep I U W (profile t) (profile (insert i t)) := by
    let A := K ∩ tsupport (ρ i)
    have hinsert (x : M) : weight (insert i t) x = ρ i x + weight t x := Finset.sum_insert hi
    have hdiff (x : M) : profile (insert i t) x - profile t x = ρ i x * (g x - f x) := by
      change f x + weight (insert i t) x * (g x - f x) -
        (f x + weight t x * (g x - f x)) = _
      rw [hinsert]
      ring
    refine ⟨hsmooth t, hsmooth _, i, A, hK.inter_right (isClosed_tsupport (ρ i)),
      inter_subset_right.trans (hsub i), ?_, ?_⟩
    · intro x hx
      apply Eq.symm (sub_eq_zero.mp _)
      rw [hdiff]
      by_cases hxK : x ∈ K
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hx ⟨hxK, h⟩), zero_mul]
      · rw [← heq hxK, sub_self, mul_zero]
    · intro u hu x hx
      have hnon : 0 ≤ weight t x := Finset.sum_nonneg fun j _ => hnonneg j x
      have hsum' : weight (insert i t) x ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg ht fun j hj _ => hnonneg j x).trans (hsum x)
      have hmul : u * ρ i x ≤ ρ i x := mul_le_of_le_one_left (hnonneg i x) hu.2
      have hw : weight t x + u * ρ i x ∈ Icc (0 : ℝ) 1 :=
        ⟨add_nonneg hnon (mul_nonneg hu.1 (hnonneg i x)), by
          rw [hinsert] at hsum'
          linarith⟩
      have he : profile t x + u * (profile (insert i t) x - profile t x) =
          f x + (weight t x + u * ρ i x) * (g x - f x) := by
        rw [hdiff]
        change f x + weight t x * (g x - f x) + u * (ρ i x * (g x - f x)) = _
        ring
      exact he.symm ▸ htrack _ hw x hx.1
  have hchain (t : Finset ι) (ht : t ⊆ s) :
      Relation.ReflTransGen (GraphProfileStep I U W) f (profile t) := by
    induction t using Finset.induction_on with
    | empty => exact hzero.symm ▸ Relation.ReflTransGen.refl
    | insert i t hi ih =>
      exact (ih ((Finset.subset_insert i t).trans ht)).tail (hstep hi ht)
  exact hfinal ▸ hchain s (Finset.Subset.refl s)

end ExoticS4.Movie
