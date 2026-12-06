module

public import ExoticS4.Lib.Movie.SlabPasting
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.PathClass

/-!
# Relative schedules for collared slide stacking

F l.1355–1370. On two placed slab motions, the simultaneous and successive
schedules are ambiently homotopic with the two time endpoints fixed.
Every intermediate slice preserves height and fixes the same exterior and
open collar of the common cut.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set TauCeti

open scoped ContDiff Manifold

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def slabControl (U : Set (SlabSpace V)) :
    Subgroup (SlabSpace V ≃ₘ^∞⟮slabModel V, slabModel V⟯ SlabSpace V) where
  carrier := {f | (∀ p ∈ U, f p = p) ∧ ∀ p, (f p).1 = p.1}
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' {f g} hf hg :=
    ⟨fun p hp => (congrArg f (hg.1 p hp)).trans (hf.1 p hp),
      fun p => (hf.2 (g p)).trans (hg.2 p)⟩
  inv_mem' {f} hf :=
    ⟨fun p hp => f.injective ((f.apply_symm_apply p).trans (hf.1 p hp).symm),
      fun p => (hf.2 (f.symm p)).symm.trans (congrArg Prod.fst (f.apply_symm_apply p))⟩

namespace CollaredSlabRealization

variable {S Sₗ Sᵣ T Tₗ Tᵣ : SurfaceData (SlabSpace V)} {C : Set (SlabSpace V)}
  {a m b : ℝ}

/-- Compare the simultaneous motion of both slabs with the successive
motion on the same stack (F l.1355–1370). The support, protected set and
one open middle collar work for every slice of the homotopy. -/
theorem paste_schedule_homotopy (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) (ham : a ≤ m) (hmb : m ≤ b)
    (hs : SurfaceData.Pastes S Sₗ Sᵣ) (ht : SurfaceData.Pastes T Tₗ Tᵣ) :
    ∃ δ > (0 : ℝ), ∃ H K,
      Diffeotopy.IsHomotopy (l.val.motion.concat r.val.motion le_rfl)
        (l.paste r ham hmb hs ht).val.motion H K ∧
      ∀ (t s : unitInterval) p,
        (H ((p, t), s)).1 = p.1 ∧
        (p ∈ C ∨ p ∉ l.val.support ∪ r.val.support ∨ p.1 ∈ Metric.ball m δ →
          H ((p, t), s) = p) := by
  obtain ⟨δ, hδ, hseam⟩ := l.paste_fixed_collar r ham hmb hs ht
  let U := C ∪ (l.val.support ∪ r.val.support)ᶜ ∪ Prod.fst ⁻¹' Metric.ball m δ
  have hl : l.val.motion ∈ Diffeotopy.sliceSubgroup (slabControl U) :=
    Diffeotopy.mem_sliceSubgroup.mpr fun t => by
      refine ⟨fun p hp => ?_, fun p => ?_⟩
      · rw [Diffeotopy.timeSlice_apply]
        rcases hp with (hp | hp) | hp
        · exact l.val.fixed t p hp
        · exact l.val.outside t p (fun h => hp (Or.inl h))
        · exact (hseam t p hp).1
      · exact (congrArg Prod.fst (Diffeotopy.timeSlice_apply _ _ _)).trans (l.val.height t p)
  have hr : r.val.motion ∈ Diffeotopy.sliceSubgroup (slabControl U) :=
    Diffeotopy.mem_sliceSubgroup.mpr fun t => by
      refine ⟨fun p hp => ?_, fun p => ?_⟩
      · rw [Diffeotopy.timeSlice_apply]
        rcases hp with (hp | hp) | hp
        · exact r.val.fixed t p hp
        · exact r.val.outside t p (fun h => hp (Or.inr h))
        · exact (hseam t p hp).2.1
      · exact (congrArg Prod.fst (Diffeotopy.timeSlice_apply _ _ _)).trans (r.val.height t p)
  obtain ⟨H, K, hHK, hkeep⟩ := Diffeotopy.homotopicWith_iff.mp
    (Diffeotopy.concat_homotopicWith_trans hl hr le_rfl)
  refine ⟨δ, hδ, H, K, hHK, fun t s p => ?_⟩
  obtain ⟨f, hf, hfun⟩ := hkeep t s
  have hpoint := congrFun hfun p
  refine ⟨(congrArg Prod.fst hpoint).symm.trans (hf.2 p), fun hp => ?_⟩
  exact hpoint.symm.trans (hf.1 p (by
    rcases hp with hp | hp | hp
    · exact Or.inl (Or.inl hp)
    · exact Or.inl (Or.inr hp)
    · exact Or.inr hp))

/-- The successive schedule realizes the same full framed germ of the stack
as the simultaneous schedule (F l.1355–1370). -/
theorem paste_successive_germ (l : CollaredSlabRealization Sₗ Tₗ C a m)
    (r : CollaredSlabRealization Sᵣ Tᵣ C m b) (ham : a ≤ m) (hmb : m ≤ b)
    (hs : SurfaceData.Pastes S Sₗ Sᵣ) (ht : SurfaceData.Pastes T Tₗ Tᵣ) :
    T.SameGerm (S.map (l.val.motion.concat r.val.motion le_rfl).final.toEquiv) := by
  rw [Diffeotopy.final_concat, ← Diffeotopy.final_trans]
  exact (l.paste r ham hmb hs ht).val.germ

end CollaredSlabRealization

end ExoticS4.Movie
