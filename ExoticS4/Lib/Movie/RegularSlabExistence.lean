/-
Existence of relative framed regular-slab products (F l.587–598).
-/
module

public import ExoticS4.Lib.Movie.SlabProductConstruction
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter TauCeti
open scoped Manifold ContDiff Topology

variable {V : Type} {E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  {e : M → SlabSpace V} {N : SlabSpace V → E2} {f : M → ℝ} {a b : ℝ} {C : Set V}

/-- F l.587–598: a compact saturated regular band of an embedded sheet with its
original regular normal defining map constructs compatible stored flow data AND
an actual relative framed ambient product. Normal smoothness is required only
on a neighbourhood of the sheet. Protected points are disjoint from the original
closed band; no compactness of a larger saturated band is assumed. -/
theorem exists_regularSlabProduct
    (he : Manifold.IsSmoothEmbedding I (slabModel V) ∞ e)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hheight : ∀ x, (e x).1 = f x)
    (hab : a ≤ b) (hc : IsCompact (f ⁻¹' Icc a b))
    (hr : ∀ s ∈ Icc a b, IsRegularValue I 𝓘(ℝ) f s)
    {O₀ : Set (SlabSpace V)} (hO₀ : IsOpen O₀) (heO : ∀ x, e x ∈ O₀)
    (hN : ContMDiffOn (slabModel V) 𝓘(ℝ, E2) ∞ N O₀)
    (hzero : ∀ x, N (e x) = 0)
    (hreg : ∀ x, IsRegularPoint (slabModel V) 𝓘(ℝ, E2) N (e x))
    (hdim : Module.finrank ℝ E - 1 + 2 = Module.finrank ℝ V)
    (hC : IsClosed C) (hdisjoint : ∀ x, f x ∈ Icc a b → (e x).2 ∉ C) :
    ∃ D : RegularSlabFlow I f a b, Nonempty (RegularSlabProduct e N D C) := by
  obtain ⟨D, U, hU, hKU, hspeed⟩ := exists_regularSlabFlow_unitSpeedOn hf hc hr
  let A : Set M := U ∩ (fun x => (e x).2) ⁻¹' Cᶜ
  have hA : IsOpen A := hU.inter
    (hC.isOpen_compl.preimage (continuous_snd.comp he.contMDiff.continuous))
  have hKA : f ⁻¹' Icc a b ⊆ A := fun x hx => ⟨hKU hx, hdisjoint x hx⟩
  obtain ⟨δ, hδ, hpad⟩ := D.exists_height_padding hf hab hc hA hKA
    (fun x r t hrt htrack => hspeed x r t hrt (fun s hs => (htrack s hs).1))
  let S : TopologicalSpace.Opens ℝ := ⟨Ioo (a - δ) (b + δ), isOpen_Ioo⟩
  have hpathS (t : S) (x : M) (hx : f x = a) :
      f (D.flow (a - t) x) = t ∧ D.flow (a - t) x ∈ A :=
    hpad x hx t ⟨t.property.1.le, t.property.2.le⟩
  have hg : Manifold.IsSmoothEmbedding (slabModel V) (slabModel V) ∞
      (fun p : S × V => ((p.1 : ℝ), p.2)) :=
    ((Manifold.IsSmoothEmbedding.id (I := 𝓘(ℝ, ℝ)) (M := ℝ)).comp_subtypeVal S).prodMap
      (Manifold.IsSmoothEmbedding.id (I := 𝓘(ℝ, V)) (M := V))
  have hgreg (p : S × V) : IsRegularPoint (slabModel V) (slabModel V)
      (fun z : S × V => ((z.1 : ℝ), z.2)) p :=
    ((hg.isImmersion.isLocalDiffeomorph rfl (by simp)) p).isRegularPoint (by simp)
  let O : Set (S × V) := {p | ((p.1 : ℝ), p.2) ∈ O₀ ∧ p.2 ∉ C}
  have hO : IsOpen O := (hO₀.preimage hg.contMDiff.continuous).inter
    (hC.isOpen_compl.preimage continuous_snd)
  have hNO : ContMDiffOn (slabModel V) 𝓘(ℝ, E2) ∞
      (fun p : S × V => N (p.1, p.2)) O :=
    hN.comp hg.contMDiff.contMDiffOn (fun p hp => hp.1)
  have heq (p : S × {x : M // f x = a}) :
      ((p.1 : ℝ), D.spatialLevelPath e (p.1, p.2)) = e (D.flow (a - p.1) p.2) :=
    Prod.ext ((hheight _).trans (hpathS p.1 p.2 p.2.property).1).symm rfl
  have hqO (p : S × {x : M // f x = a}) :
      (p.1, D.spatialLevelPath e (p.1, p.2)) ∈ O :=
    ⟨(heq p).symm ▸ heO (D.flow (a - p.1) p.2), (hpathS p.1 p.2 p.2.property).2.2⟩
  have hzeroS (p : S × {x : M // f x = a}) :
      N (p.1, D.spatialLevelPath e (p.1, p.2)) = 0 :=
    (congrArg N (heq p)).trans (hzero _)
  have hregS (p : S × {x : M // f x = a}) :
      IsRegularPoint (slabModel V) 𝓘(ℝ, E2) (fun z : S × V => N (z.1, z.2))
        (p.1, D.spatialLevelPath e (p.1, p.2)) :=
    (show IsRegularPoint (slabModel V) 𝓘(ℝ, E2) N
        ((p.1 : ℝ), D.spatialLevelPath e (p.1, p.2)) from
      (heq p).symm ▸ hreg (D.flow (a - p.1) p.2)).comp
        (g := fun z : S × V => ((z.1 : ℝ), z.2))
        (hgreg (p.1, D.spatialLevelPath e (p.1, p.2)))
  exact ⟨D, nonempty_regularSlabProduct_of_exactWindow D he hf (hr a ⟨le_rfl, hab⟩)
    (n := Module.finrank ℝ E - 1) (by rw [Module.finrank_self]) hc hab hheight
    (l := a - δ / 2) (r := b + δ / 2) (by linarith) (by linarith)
    (fun s hs => (show s ∈ Ioo (a - δ) (b + δ) from
      ⟨by linarith [hs.1], by linarith [hs.2]⟩))
    (fun t x hx => (hpathS t x hx).1) hO hqO hNO hzeroS hregS hdim hC (fun _ hp => hp.2)⟩

end ExoticS4.Movie
