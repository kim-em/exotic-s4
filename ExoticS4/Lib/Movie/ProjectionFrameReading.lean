module

public import ExoticS4.Lib.Movie.ProjectionCrossingReading
public import ExoticS4.Lib.Movie.CollaredPasting
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Exact framing on a local sheet of a projected reading

F l.587–598 and 698–713. The two reading coordinates are obtained from a
linear readout on the original ambient coordinates. At an immersed still
one uses a planar axis and movie height. At a branch one can use depth
and movie height. The other two chart coordinates are the original
ordered defining values, including at points away from the carrier.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti Function
open scoped ContDiff Topology

/-- A local projection reading in the original defining map of a sheet
(F l.587–598). -/
structure FramedProjectionChart (S : SurfaceData FlagAmbientSpace)
    (read : FlagAmbientSpace →L[ℝ] FlagSourcePlane) (x : FlagAmbientSpace) where
  /-- The two physical coordinates and the two original defining values. -/
  chart : OpenPartialHomeomorph FlagAmbientSpace (FlagSourcePlane × E2)
  mem_source : x ∈ chart.source
  smooth : ContDiffOn ℝ ∞ chart chart.source
  smooth_inv : ContDiffOn ℝ ∞ chart.symm chart.target
  reads : ∀ y ∈ chart.source,
    chart y = (read y, S.f y) ∧ (y ∈ S.carrier ↔ S.f y = 0)

namespace FramedProjectionChart

variable {S : SurfaceData FlagAmbientSpace} {read : FlagAmbientSpace →L[ℝ] FlagSourcePlane}
  {x : FlagAmbientSpace} (C : FramedProjectionChart S read x)

/-- Place the zero section of the framed projection chart back in its
physical ambient window (F l.587–598). -/
def placed : SurfaceData FlagAmbientSpace :=
  ⟨C.chart.source ∩ (fun y => (C.chart y).2) ⁻¹' {0}, fun y => (C.chart y).2⟩

/-- The placed chart recovers the original carrier and both original normal
values on the entire open chart (F l.587–598, 698–713). -/
theorem placed_agrees : AgreeOn C.placed S C.chart.source :=
  fun y hy => by
    have h := C.reads y hy
    have hn : (C.chart y).2 = S.f y := congrArg Prod.snd h.1
    exact ⟨⟨fun hz => h.2.mpr (hn.symm.trans hz.2),
      fun hz => ⟨hy, hn.trans (h.2.mp hz)⟩⟩, hn⟩

/-- The realized wing of the chart over zero uses the prescribed planar
axis or depth and exact movie height (F l.587–598). -/
theorem inverse_zeroSection {u : FlagSourcePlane} (hu : (u, (0 : E2)) ∈ C.chart.target) :
    read (C.chart.symm (u, 0)) = u ∧ C.chart.symm (u, 0) ∈ S.carrier := by
  have h := C.reads _ (C.chart.map_target hu)
  have hr := (C.chart.right_inv hu).symm.trans h.1
  exact ⟨(congrArg Prod.fst hr).symm, h.2.mpr (congrArg Prod.snd hr).symm⟩

end FramedProjectionChart

/-- Derive the full normal chart from the actual regular normal values and
an invertible pair of reading coordinates on the local source sheet. The
open window can be prescribed in advance (F l.587–598, 698–713). -/
theorem exists_framedProjectionChart {S : SurfaceData FlagAmbientSpace}
    {read : FlagAmbientSpace →L[ℝ] FlagSourcePlane} {x : FlagAmbientSpace}
    {W : Set FlagAmbientSpace} (hW : IsOpen W) (hx : x ∈ W)
    (hn : ContDiffOn ℝ ∞ S.f W) (hr : Surjective (fderiv ℝ S.f x))
    (hzero : ∀ y ∈ W, y ∈ S.carrier ↔ S.f y = 0)
    {e : FlagSourcePlane → FlagAmbientSpace} {a : FlagSourcePlane}
    (he : e a = x) (hs : ContDiffAt ℝ ∞ e a) (hcarrier : S.f ∘ e =ᶠ[𝓝 a] 0)
    (hread : Surjective (fderiv ℝ (read ∘ e) a)) :
    ∃ C : FramedProjectionChart S read x, C.chart.source ⊆ W := by
  let D := fderiv ℝ e a
  let N := fderiv ℝ S.f x
  let g : FlagAmbientSpace → FlagSourcePlane × E2 := fun y => (read y, S.f y)
  have hnAt : DifferentiableAt ℝ S.f x :=
    (hn.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hc : HasFDerivAt e D a := (hs.differentiableAt (by simp)).hasFDerivAt
  have hN : HasFDerivAt S.f N (e a) := he.symm ▸ hnAt.hasFDerivAt
  have hDzero : N ∘L D = 0 :=
    ((hN.comp a hc).fderiv.symm.trans hcarrier.fderiv_eq).trans
      (congrFun (fderiv_const (𝕜 := ℝ) (E := FlagSourcePlane) (0 : E2)) a)
  have hDr : Surjective (read ∘L D) := (read.hasFDerivAt.comp a hc).fderiv ▸ hread
  have hg : ContDiffOn ℝ ∞ g W := read.contDiff.contDiffOn.prodMk hn
  have hG : fderiv ℝ g x = read.prod N := (read.hasFDerivAt.prodMk hnAt.hasFDerivAt).fderiv
  have hsurj : Surjective (read.prod N) := by
    intro w
    obtain ⟨y, hy⟩ := hr w.2
    obtain ⟨v, hv⟩ := hDr (w.1 - read y)
    have hNv : N (D v) = 0 := congrArg (fun F : FlagSourcePlane →L[ℝ] E2 => F v) hDzero
    refine ⟨D v + y, Prod.ext ?_ ?_⟩
    · change read (D v + y) = w.1
      rw [map_add, (show read (D v) = w.1 - read y from hv), sub_add_cancel]
    · change N (D v + y) = w.2
      rw [map_add, hNv, zero_add, hy]
  have hi : (fderiv ℝ g x).IsInvertible :=
    hG ▸ (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
      (by simp [FlagAmbientSpace, FlagProjectionSpace, FlagSourcePlane, Module.finrank_prod])).mpr
      hsurj
  obtain ⟨L, hL⟩ := hi
  obtain ⟨C, hCg, hCx, hCW, hCi⟩ := hg.exists_openPartialHomeomorph hW hx (by simp) hL
  exact ⟨⟨C, hCx, hCg.symm ▸ hg.mono hCW, hCi,
    fun y hy => ⟨congrFun hCg y, hzero y (hCW hy)⟩⟩, hCW⟩

end ExoticS4.Movie
