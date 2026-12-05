/-
The germ equivalence used by the geometric movie dictionary (F l.582-601).
-/
module

public import ExoticS4.Lib.Lasagna.Filling

/-!
# The existing framed germ, without extra identifications

A movie must retain the defining germ, including its normal framing. `SameGerm`
is equality near the carrier, rather than equality of zero sets or tangent kernels.
This is precisely the stationary surface comparison in `Filling.Isotopic`.
The labels remain dependent pairs `Filling.tag`; equality of links alone is insufficient.

This file does not identify homotopic framings or claim a movie presentation theorem.
-/

@[expose] public section

namespace ExoticS4

open Set Filter
open scoped Manifold ContDiff Topology

namespace SurfaceData

variable {W : Type} [TopologicalSpace W]

/-- F l.596-598: keep the complete normal defining germ. This is the surface part
of the existing stationary filling isotopy, not a quotient by arbitrary reframing. -/
def SameGerm (S T : SurfaceData W) : Prop :=
  S.carrier = T.carrier ∧ S.f =ᶠ[𝓝ˢ S.carrier] T.f

@[refl] theorem SameGerm.refl (S : SurfaceData W) : S.SameGerm S :=
  ⟨rfl, Filter.EventuallyEq.rfl⟩

@[symm] theorem SameGerm.symm {S T : SurfaceData W} (h : S.SameGerm T) :
    T.SameGerm S := by
  exact ⟨h.1.symm, h.1 ▸ h.2.symm⟩

@[trans] theorem SameGerm.trans {S T R : SurfaceData W}
    (h : S.SameGerm T) (k : T.SameGerm R) : S.SameGerm R := by
  exact ⟨h.1.trans k.1, h.2.trans (h.1.symm ▸ k.2)⟩

/-- Equality of complete germs implies equality of differentials at every carrier point,
so it retains the normal trivialization, not just the tangent plane. -/
theorem SameGerm.mfderiv_eq [ChartedSpace E4 W] {S T : SurfaceData W}
    (h : S.SameGerm T) {x : W} (hx : x ∈ S.carrier) :
    mfderiv (𝓡 4) 𝓘(ℝ, E2) S.f x = mfderiv (𝓡 4) 𝓘(ℝ, E2) T.f x := by
  exact (h.2.filter_mono (nhds_le_nhdsSet hx)).mfderiv_eq

end SurfaceData

namespace IsFramedSurface

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W]
  {S : SurfaceData W} {hole : Set W}

/-- Smoothness is available at every surface point, including a collar boundary. -/
theorem contMDiffAt (hS : IsFramedSurface S hole) {x : W} (hx : x ∈ S.carrier) :
    ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ S.f x := by
  exact (subset_of_mem_nhdsSet hS.smooth) hx

/-- The zero-set description holds on a genuine open neighbourhood of the carrier.
Inside holes the germ can continue the surface; that continuation is deliberate. -/
theorem exists_open_germ (hS : IsFramedSurface S hole) :
    ∃ U : Set W, IsOpen U ∧ S.carrier ⊆ U ∧
      ∀ x ∈ U, ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ S.f x ∧
        (S.f x = 0 → x ∈ S.carrier ∨ x ∈ hole) := by
  exact eventually_nhdsSet_iff_exists.mp (hS.smooth.and hS.zeros)

/-- Changing only the defining germ away from the carrier preserves all framed-surface
conditions, with the same holes. No normal homotopy is silently introduced. -/
theorem congr {T : SurfaceData W} (hS : IsFramedSurface S hole)
    (h : S.SameGerm T) : IsFramedSurface T hole where
  isClosed := h.1 ▸ hS.isClosed
  disjoint := h.1 ▸ hS.disjoint
  f_eq_zero x hx := (h.2.self_of_nhdsSet (h.1.symm ▸ hx)).symm.trans
    (hS.f_eq_zero x (h.1.symm ▸ hx))
  smooth := by
    simpa only [← h.1] using ((hS.smooth.and h.2.eventually_nhdsSet).mono fun _ hx =>
      hx.1.congr_of_eventuallyEq (Filter.EventuallyEq.symm hx.2))
  zeros := by
    simpa only [← h.1] using ((hS.zeros.and h.2).mono fun _ hx hz => hx.1 (hx.2.trans hz))
  submersion x hx := h.mfderiv_eq (h.1.symm ▸ hx) ▸
    hS.submersion x (h.1.symm ▸ hx)

end IsFramedSurface

namespace Filling

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {H : FramedLink → Type} {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)}
  {c : SurfaceData W}

/-- A stationary germ change, with exactly the existing dependent label and ball-chart
comparisons, is an allowed filling isotopy (F l.596-601). -/
theorem isotopic_of_sameGerm (F G : Filling H W o c) (e : Fin F.n ≃ Fin G.n)
    (htag : ∀ i, G.tag (e i) = F.tag i)
    (hchart : ∀ i, G.chart (e i) =ᶠ[𝓝ˢ (Metric.closedBall (0 : E4) 1)] F.chart i)
    (hS : F.surface.SameGerm G.surface) : F.Isotopic G := by
  exact ⟨TauCeti.Diffeotopy.refl (𝓡 4) ∞ W, e,
    ⟨∅, isCompact_empty, fun t x _ => TauCeti.Diffeotopy.refl_apply (t, x)⟩, htag,
    by simpa [Filter.EventuallyEq] using hchart,
    by simpa using hS.1.symm,
    by simpa [Filter.EventuallyEq] using hS.2.symm⟩

end Filling

end ExoticS4
