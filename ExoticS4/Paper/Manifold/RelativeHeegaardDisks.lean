import ExoticS4.Paper.Manifold.RelativeHeegaardCollar
import Mathlib.Topology.Order.IntermediateValue

/-! # Surface points outside the negative co-core neighborhoods

For the exterior-first splitting of X l.1445–1451 and 3421–3425, the
two attaching disks must avoid every old closed co-core neighborhood.
The nonseparating-boundary condition prevents one such neighborhood from
containing the whole splitting surface.
-/

open Set Topology Metric
open scoped Manifold unitInterval

noncomputable section

namespace ExoticS4.KnotBar

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {g n : ℕ} {S : RelativeHeegaardSurface M g} {side : Set M}
  (D : RelativeHeegaardDiskSystem S side n)

/-- The full lateral annulus of an old co-core neighborhood lies on the
exterior splitting surface (X l.1445–1451). -/
theorem RelativeHeegaardDiskSystem.lateral_subset_surface (i : Fin n) :
    D.disk i '' (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ⊆ range S.incl := by
  exact fun _ h ↦ ((D.meets_surface i).symm ▸ h).2

private theorem surface_not_subset_one (i : Fin n)
    (h : range S.incl ⊆ D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)) :
    False := by
  have ht : ∀ x, S.incl x ∈ (D.disk i).target := fun x ↦
    (h (mem_range_self x)).choose_spec.2 ▸
      (D.disk i).map_source (D.source_contains i (h (mem_range_self x)).choose_spec.1)
  let f : S.carrier → ℝ := fun x ↦ ((D.disk i).symm (S.incl x)).2
  have hf : Continuous f := continuous_snd.comp
    ((D.disk i).symm.continuousOn.comp_continuous S.incl.continuous ht)
  obtain ⟨a, ha⟩ := D.lateral_subset_surface i
    ⟨((1 : ℂ), (-1 : ℝ)), by norm_num, rfl⟩
  have hfa : f a = -1 := congrArg Prod.snd
    ((congrArg (D.disk i).symm ha).trans
      ((D.disk i).left_inv (D.source_contains i (by norm_num))))
  have hzero : ∀ x, f x = 0 ↔
      S.incl x ∈ D.disk i '' (sphere (0 : ℂ) 1 ×ˢ {0}) := by
    intro x
    obtain ⟨q, hq, he⟩ : S.incl x ∈ D.disk i ''
        (sphere (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
      D.meets_surface i ▸ ⟨h (mem_range_self x), mem_range_self x⟩
    have hqs := D.source_contains i ⟨sphere_subset_closedBall hq.1, hq.2⟩
    have hfx : f x = q.2 := congrArg Prod.snd
      ((congrArg (D.disk i).symm he.symm).trans ((D.disk i).left_inv hqs))
    exact ⟨fun hz ↦ ⟨q, ⟨hq.1, hfx.symm.trans hz⟩, he⟩,
      fun ⟨r, hr, hre⟩ ↦ (congrArg Prod.snd
        ((congrArg (D.disk i).symm hre.symm).trans
          ((D.disk i).left_inv (D.source_contains i
            ⟨sphere_subset_closedBall hr.1,
              mem_singleton_iff.mp hr.2 ▸ (by norm_num)⟩)))).trans hr.2⟩
  obtain ⟨b, hb⟩ := D.lateral_subset_surface i
    ⟨((1 : ℂ), (1 : ℝ)), by norm_num, rfl⟩
  have hfb : f b = 1 := congrArg Prod.snd
    ((congrArg (D.disk i).symm hb).trans
      ((D.disk i).left_inv (D.source_contains i (by norm_num))))
  obtain ⟨x, hx, hfx⟩ := (D.nonseparating i).isPreconnected.intermediate_value
    (show a ∈ (S.incl ⁻¹' (D.disk i '' (sphere (0 : ℂ) 1 ×ˢ {0})))ᶜ from
      fun hz ↦ (by norm_num : (-1 : ℝ) ≠ 0) (hfa.symm.trans ((hzero a).mpr hz)))
    (show b ∈ (S.incl ⁻¹' (D.disk i '' (sphere (0 : ℂ) 1 ×ˢ {0})))ᶜ from
      fun hz ↦ one_ne_zero (hfb.symm.trans ((hzero b).mpr hz)))
    hf.continuousOn (show (0 : ℝ) ∈ Icc (f a) (f b) from
      ⟨hfa.symm ▸ (by norm_num), hfb.symm ▸ zero_le_one⟩)
  exact hx ((hzero x).mp hfx)

/-- There are surface points outside every old closed co-core neighborhood.
Disjoint compact annuli cannot cover the connected surface, since a single
such annulus would have a separating central curve (X l.1445–1451). -/
theorem RelativeHeegaardDiskSystem.surface_compl_neighborhoods_nonempty [T2Space M] :
    (S.incl ⁻¹' D.neighborhoodsᶜ).Nonempty := by
  by_contra hn
  have hcover : range S.incl ⊆ D.neighborhoods := fun x ⟨y, hy⟩ ↦
    hy ▸ Classical.byContradiction (fun hh ↦ hn ⟨y, hh⟩)
  let x : S.carrier := Classical.choice inferInstance
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_range_self x))
  have hc : ∀ j, IsClosed
      (D.disk j '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)) := fun j ↦
    (((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).image_of_continuousOn
      ((D.disk j).continuousOn.mono (D.source_contains j))).isClosed
  have hconn : IsPreconnected (range S.incl) := by
    simpa only [image_univ] using isPreconnected_univ.image S.incl S.incl.continuous.continuousOn
  apply surface_not_subset_one D i
  intro y hy
  by_contra hyi
  let U : Set M := ⋃ j : Fin n, ⋃ _ : j ≠ i,
    D.disk j '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1)
  have hU : IsClosed U := isClosed_iUnion_of_finite fun j ↦
    isClosed_iUnion_of_finite fun _ ↦ hc j
  have hcoverU : range S.incl ⊆
      D.disk i '' (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) ∪ U :=
    fun z hz ↦ (mem_iUnion.mp (hcover hz)).elim fun j hj ↦
      (eq_or_ne j i).elim (fun he ↦ Or.inl (he ▸ hj))
        (fun he ↦ Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨he, hj⟩⟩))
  obtain ⟨z, _, hzi, hzU⟩ := (isPreconnected_closed_iff.mp hconn) _ _ (hc i) hU
    hcoverU ⟨S.incl x, mem_range_self x, hi⟩ ⟨y, hy, (hcoverU hy).resolve_left hyi⟩
  obtain ⟨j, hij, hzj⟩ := mem_iUnion₂.mp hzU
  exact disjoint_left.mp (D.disk_disjoint hij) hzj hzi

end ExoticS4.KnotBar
