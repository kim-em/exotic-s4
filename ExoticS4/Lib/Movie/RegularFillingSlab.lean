/-
Regular product bands of the actual continued filling (F l.587–598, 698–713).
-/
module

public import ExoticS4.Lib.Movie.Continuation
public import ExoticS4.Lib.Movie.RegularSlabExistence

/-! Read a compact band clear of the labelled holes in chosen product coordinates. -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.RegularContinuation

open Set TauCeti Topology
open scoped ContDiff Manifold

variable {S : SurfaceData E4} {hole : Set E4}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Use the original filling continuation and original full defining function.
A compact hole-free band in fixed product coordinates gives a regular slab
product with the actual in-chart carrier. The labels outside the band are
retained in the filling that supplied the continuation.

This is the regular-leaf adapter. A band containing a coupon or meeting an
incompatible protected collar needs a different local model. -/
theorem exists_regularFillingSlab (K : RegularContinuation S hole)
    (A : E4 ≃ₘ^∞⟮𝓡 4, slabModel V⟯ SlabSpace V) (hdim : Module.finrank ℝ V = 3)
    {a b : ℝ} {C : Set V} (hab : a ≤ b)
    (hc : IsCompact (S.carrier ∩ (fun p => (A p).1) ⁻¹' Icc a b))
    (hclear : Disjoint ((fun p => (A p).1) ⁻¹' Icc a b) hole)
    (hC : IsClosed C)
    (hmiss : ∀ p ∈ S.carrier, (A p).1 ∈ Icc a b → (A p).2 ∉ C)
    (hreg : letI := K.chartedSpace
      ∀ s ∈ Icc a b, IsRegularValue 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, ℝ)
        (fun x : K.sheet.carrier => (A x.val).1) s) :
    letI := K.chartedSpace
    let e := fun x : K.sheet.carrier => A x.val
    let f := Prod.fst ∘ e
    let N := S.f ∘ A.symm
    ∃ D : RegularSlabFlow 𝓘(ℝ, Fin 2 → ℝ) f a b,
      Nonempty (RegularSlabProduct e N D C) ∧
        (embeddedSlab e N f a b).carrier =
          A '' (S.carrier ∩ (fun p => (A p).1) ⁻¹' Icc a b) := by
  let := K.chartedSpace
  let := K.isManifold
  intro e f N
  have he : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (slabModel V) ∞ e :=
    A.isSmoothEmbedding_comp (by simp) K.isSmoothEmbedding
  have hK (x : K.sheet.carrier) (hx : f x ∈ Icc a b) : x.val ∈ S.carrier :=
    (K.carrier_iff x.val).2
      ⟨x.property.1, x.property.2, fun hk => Set.disjoint_left.mp hclear hx hk⟩
  have hband : f ⁻¹' Icc a b =
      Subtype.val ⁻¹' (S.carrier ∩ (fun p => (A p).1) ⁻¹' Icc a b) :=
    Set.ext fun x => ⟨fun hx => ⟨hK x hx, hx⟩, And.right⟩
  have hcompact : IsCompact (f ⁻¹' Icc a b) :=
    hband.symm ▸ IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hc
      (fun p hp => ⟨⟨p, (K.carrier_iff p).mp hp.1 |>.1,
        (K.carrier_iff p).mp hp.1 |>.2.1⟩, rfl⟩)
  let O : Set (SlabSpace V) := A.symm ⁻¹' K.domain
  have hO : IsOpen O := K.domain.isOpen.preimage A.symm.continuous
  have heO (x : K.sheet.carrier) : e x ∈ O := by
    simpa [e, O] using x.property.1
  have hN : ContMDiffOn (slabModel V) 𝓘(ℝ, E2) ∞ N O :=
    fun p hp => ((K.smooth ⟨A.symm p, hp⟩).comp p A.symm.contMDiff.contMDiffAt).contMDiffWithinAt
  have hzero (x : K.sheet.carrier) : N (e x) = 0 := by
    simpa [e, N] using x.property.2
  have hregular (x : K.sheet.carrier) :
      IsRegularPoint (slabModel V) 𝓘(ℝ, E2) N (e x) := by
    apply (A.symm.isRegularPoint_comp_iff (by simp)).2
    simpa [e] using K.regular ⟨x.val, x.property.1⟩
  obtain ⟨D, hD⟩ := exists_regularSlabProduct he
    (contMDiff_fst.comp he.contMDiff) (fun _ => rfl) hab hcompact hreg hO heO hN hzero hregular
    (by simp [hdim]) hC (fun x hx => hmiss x.val (hK x hx) hx)
  exact ⟨D, hD, Set.ext fun p =>
    ⟨fun ⟨x, hx, heq⟩ => ⟨x.val, ⟨hK x hx, hx⟩, heq⟩,
    fun ⟨y, hy, heq⟩ => ⟨⟨y, (K.carrier_iff y).mp hy.1 |>.1,
      (K.carrier_iff y).mp hy.1 |>.2.1⟩, hy.2, heq⟩⟩⟩

end ExoticS4.Movie.RegularContinuation
