import ExoticS4.Paper.Manifold.PlanarNestedDisks
import TauCeti.Topology.ContinuousMap.Glue.ClosedEmbeddings
import TauCeti.Analysis.Normed.Module.Ball.Radial.Extension

/-! # Gluing a disk and its complementary annulus

The two closed pieces of a cross-section can be compared simultaneously,
retaining their common boundary parametrization (X l.1445–1451).
-/

open Set Topology Metric TauCeti
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar

section ClosedCover

variable {D A X Y : Type*} [TopologicalSpace D] [TopologicalSpace A]
  [TopologicalSpace X] [TopologicalSpace Y]
  (d₀ : C(D, X)) (a₀ : C(A, X)) (d₁ : C(D, Y)) (a₁ : C(A, Y))
  (hd₀ : IsClosedEmbedding d₀) (ha₀ : IsClosedEmbedding a₀)
  (hd₁ : IsClosedEmbedding d₁) (ha₁ : IsClosedEmbedding a₁)
  (hc₀ : range d₀ ∪ range a₀ = univ) (hc₁ : range d₁ ∪ range a₁ = univ)
  (hmatch : ∀ z q, d₀ z = a₀ q ↔ d₁ z = a₁ q)

/-- Compare two closed covers whose parametrizations have exactly the
same identifications on their intersection (X l.1445–1451). -/
def closedCoverHomeomorph : X ≃ₜ Y where
  toFun := ContinuousMap.glueClosedEmbeddings d₁ a₁ hd₀ ha₀ hc₀
    (fun z q h ↦ (hmatch z q).mp h)
  invFun := ContinuousMap.glueClosedEmbeddings d₀ a₀ hd₁ ha₁ hc₁
    (fun z q h ↦ (hmatch z q).mpr h)
  left_inv := fun x ↦ match hc₀.symm ▸ mem_univ x with
    | Or.inl ⟨z, hz⟩ => hz ▸ by simp
    | Or.inr ⟨q, hq⟩ => hq ▸ by simp
  right_inv := fun y ↦ match hc₁.symm ▸ mem_univ y with
    | Or.inl ⟨z, hz⟩ => hz ▸ by simp
    | Or.inr ⟨q, hq⟩ => hq ▸ by simp
  continuous_toFun := (ContinuousMap.glueClosedEmbeddings d₁ a₁ hd₀ ha₀ hc₀
    (fun z q h ↦ (hmatch z q).mp h)).continuous
  continuous_invFun := (ContinuousMap.glueClosedEmbeddings d₀ a₀ hd₁ ha₁ hc₁
    (fun z q h ↦ (hmatch z q).mpr h)).continuous

/-- The comparison retains the whole disk parametrization (X l.1445–1451). -/
@[simp] theorem closedCoverHomeomorph_disk (z : D) :
    closedCoverHomeomorph d₀ a₀ d₁ a₁ hd₀ ha₀ hd₁ ha₁ hc₀ hc₁ hmatch (d₀ z) = d₁ z :=
  ContinuousMap.glueClosedEmbeddings_apply_left d₁ a₁ hd₀ ha₀ hc₀
    (fun z q h ↦ (hmatch z q).mp h) z

/-- The comparison retains the whole annulus parametrization (X l.1445–1451). -/
@[simp] theorem closedCoverHomeomorph_annulus (q : A) :
    closedCoverHomeomorph d₀ a₀ d₁ a₁ hd₀ ha₀ hd₁ ha₁ hc₀ hc₁ hmatch (a₀ q) = a₁ q :=
  ContinuousMap.glueClosedEmbeddings_apply_right d₁ a₁ hd₀ ha₀ hc₀
    (fun z q h ↦ (hmatch z q).mp h) q

end ClosedCover

section Planar

variable (f : C(closedBall (0 : ℂ) 1, ℂ)) (hf : IsEmbedding f)
  {A : Set ℂ}
  (Φ : sphere (0 : ℂ) 1 × I ≃ₜ ↥(A \ interior (range f)))
  (hinner : ∀ u, (Φ (u, 1)).val = planarDiskBoundary f u)

include hf hinner in
/-- A disk and its entire complementary annulus overlap exactly at the
specified common boundary circle (X l.1445–1451). -/
theorem planarDiskAnnulus_overlap (z : closedBall (0 : ℂ) 1)
    (q : sphere (0 : ℂ) 1 × I) :
    f z = (Φ q).val ↔ ∃ u : sphere (0 : ℂ) 1,
      z = ⟨u.val, sphere_subset_closedBall u.property⟩ ∧ q = (u, 1) := by
  exact ⟨fun h ↦
    have hz : ‖z.val‖ = 1 := (planarDisk_mem_frontier f hf z).mp
      ⟨subset_closure (mem_range_self z), h.symm ▸ (Φ q).property.2⟩
    let u : sphere (0 : ℂ) 1 := ⟨z.val, mem_sphere_zero_iff_norm.mpr hz⟩
    ⟨u, rfl, (Φ.injective (Subtype.ext ((hinner u).trans h))).symm⟩,
    fun ⟨u, hz, hq⟩ ↦ hz ▸ hq ▸ (hinner u).symm⟩

include hf in
/-- Choose the complementary annulus with its prescribed inner disk
parametrization and with the entire outer frontier retained
(X l.1445–1451). -/
theorem exists_planarDiskAnnulus_boundaryParams (hA : IsCompact A)
    (hAi : (interior A).Nonempty) (hAj : IsJordanCurve (frontier A))
    (hsub : range f ⊆ interior A) :
    ∃ Ψ : sphere (0 : ℂ) 1 × I ≃ₜ ↥(A \ interior (range f)),
      (∀ u, (Ψ (u, 1)).val = planarDiskBoundary f u) ∧
      range (fun u ↦ (Ψ (u, 0)).val) = frontier A :=
  let ⟨Ψ, hΨ₀, hΨ₁⟩ := exists_planarDiskComplementAnnulus f hf hA hAi hAj hsub
  let s : C(sphere (0 : ℂ) 1, ℂ) :=
    ⟨fun u ↦ (Ψ (u, 1)).val,
      continuous_subtypeVal.comp (Ψ.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have hs : IsEmbedding s :=
    (Topology.IsEmbedding.subtypeVal.comp Ψ.isEmbedding).comp (isEmbedding_prodMkLeft (1 : I))
  have hsrange : range s = frontier (range f) := by
    simpa only [prod_singleton, ← image_comp, image_univ, ← range_comp, s,
      ContinuousMap.coe_mk, Function.comp_def] using hΨ₁
  let es := hs.toHomeomorph.trans (Homeomorph.setCongr hsrange)
  let ef := (planarDiskBoundary_closed f hf).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (planarDiskBoundary_range f hf))
  let b := ef.trans es.symm
  have hb (u) : (Ψ (b u, 1)).val = planarDiskBoundary f u :=
    congrArg Subtype.val (es.apply_symm_apply (ef u))
  ⟨(b.prodCongr (Homeomorph.refl I)).trans Ψ, hb,
    (b.surjective.range_comp (fun u ↦ (Ψ (u, 0)).val)).trans (by
      simpa only [prod_singleton, ← image_comp, image_univ, ← range_comp,
        Function.comp_def] using hΨ₀)⟩

end Planar

end ExoticS4.KnotBar
