/-
Exact real-time spatial isotopy extension (F l.587–598).
-/
module

public import ExoticS4.Lib.Movie.SpatialSlabs
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Velocity.Basic
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete

/-!
# Integrating a thickened spatial motion in actual time

Apply the ambient velocity theorem to the thickening, not just to its zero
section. Uniqueness of real-time flows carries every point of the compact
thickening along its prescribed path. Hence a normal-coordinate equation on
that thickening gives equality of the complete defining maps there.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter TauCeti
open scoped Manifold ContDiff Topology

variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- F l.587–598: construct spatial transport in exact real time from a smooth
motion of a compact thickening. No time change is inserted by velocity extension
or integration. The source may be noncompact, such as a level times an open disc. -/
theorem exists_exactSpatialTransport {G : ℝ × M → V}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ G)
    (hslice : ∀ t, Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ fun x => G (t, x))
    {A : Set M} (hA : IsCompact A) {c d : ℝ}
    (hc : ∀ t ≤ c, ∀ x ∈ A, G (t, x) = G (c, x))
    (hd : ∀ t, d ≤ t → ∀ x ∈ A, G (t, x) = G (d, x)) (hcd : c ≤ d)
    {C : Set V} (hC : IsClosed C) (havoid : ∀ t, ∀ x ∈ A, G (t, x) ∉ C) (a : ℝ) :
    ∃ P : SpatialTransport V a C, ∀ t, ∀ x ∈ A, P.motion t (G (a, x)) = G (t, x) := by
  obtain ⟨Y, K, hK, hYout, hY, hvel⟩ :=
    exists_ambientVelocityField (m := ⊤) hG hslice hA hc hd (by simp)
  have hT : IsCompact (G '' (Icc c d ×ˢ A)) :=
    (isCompact_Icc.prod hA).image hG.continuous
  have htrack (t : ℝ) (x : M) (hx : x ∈ A) : G (t, x) ∈ G '' (Icc c d ×ˢ A) :=
    (le_total t c).elim
      (fun ht => ⟨(c, x), ⟨⟨le_rfl, hcd⟩, hx⟩, (hc t ht x hx).symm⟩)
      (fun ht => (le_total d t).elim
        (fun ht' => ⟨(d, x), ⟨⟨hcd, le_rfl⟩, hx⟩, (hd t ht' x hx).symm⟩)
        (fun ht' => ⟨(t, x), ⟨⟨ht, ht'⟩, hx⟩, rfl⟩))
  obtain ⟨ρ, hρC, hρT, -⟩ := exists_contMDiffMap_zero_one_of_isClosed
    𝓘(ℝ, V) (n := ⊤) hC hT.isClosed
    (disjoint_right.mpr fun y ⟨⟨t, x⟩, ⟨_, hx⟩, h⟩ => h ▸ havoid t x hx)
  let X : ℝ → (y : V) → TangentSpace 𝓘(ℝ, V) y := fun t y => ρ y • Y t y
  have hout : ∀ t, ∀ y ∉ K, X t y = 0 := fun t y hy => by
    simp only [X, hYout t y hy, smul_zero]
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent ∞
      (fun p : ℝ × V => (⟨p.2, X p.1 p.2⟩ : TangentBundle 𝓘(ℝ, V) V)) :=
    (ρ.contMDiff.comp contMDiff_snd).smul_totalSpace hY
  have hpath (t : ℝ) (x : M) (hx : x ∈ A) :
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun s => G (s, x)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (G (t, x)))) := by
    simpa only [X, hρT (htrack t x hx), Pi.one_apply, one_smul] using hvel t x hx
  have hX₁ := hX.of_le (m := 1) (by simp)
  have hcomplete := isCompleteVectorField_timeDependentSuspensionField hX₁ hK hout
  let P : SpatialTransport V a C :=
    { motion := timeDependentFlowDiffeomorph hcomplete (by simp) hX a
      smooth := by
        simpa only [timeDependentFlowDiffeomorph_apply, comp_def] using
          (contMDiff_timeDependentFlowOf hcomplete (by simp) hX).comp
            ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
      smooth_symm := by
        simpa only [timeDependentFlowDiffeomorph_symm_apply, comp_def] using
          (contMDiff_timeDependentFlowOf hcomplete (by simp) hX).comp
            ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)
      at_base := fun y => by
        simp only [timeDependentFlowDiffeomorph_apply, timeDependentFlowOf_self]
      support := K
      compact := hK
      outside := fun t y hy => by
        simpa only [timeDependentFlowDiffeomorph_apply] using
          timeDependentFlowOf_eq_self_of_forall_eq_zero hX₁ (fun s => hout s y hy) a t
      fixed := fun t y hy => by
        simpa only [timeDependentFlowDiffeomorph_apply] using
          timeDependentFlowOf_eq_self_of_forall_eq_zero hX₁
            (fun s => by simp only [X, hρC hy, Pi.zero_apply, zero_smul]) a t }
  exact ⟨P, fun t x hx => by
    simpa only [P, timeDependentFlowDiffeomorph_apply] using
      timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX₁ (fun s => hpath s x hx) a t⟩

/-- F l.596–598: extending a codimension-zero thickening preserves its full
normal equation on a neighbourhood of the CLOSED band, including both ends.
The coordinate value `v x` is the original defining map's transverse coordinate.
This constructs the spatial transport; it is not supplied as a hypothesis. -/
theorem exists_exactFramedSpatialTransport
    {G : ℝ × M → V}
    (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ G)
    (hslice : ∀ t, Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ fun x => G (t, x))
    {A : Set M} (hA : IsCompact A) {c d : ℝ}
    (hc : ∀ t ≤ c, ∀ x ∈ A, G (t, x) = G (c, x))
    (hd : ∀ t, d ≤ t → ∀ x ∈ A, G (t, x) = G (d, x)) (hcd : c ≤ d)
    {C : Set V} (hC : IsClosed C) (havoid : ∀ t, ∀ x ∈ A, G (t, x) ∉ C)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ V)
    {F : Type*} {N : ℝ × V → F} {v : M → F} {J : Set ℝ}
    (hJ : IsOpen J) {a b : ℝ} (hab : a ≤ b) (hband : Icc a b ⊆ J)
    (hnormal : ∀ s ∈ J, ∀ x ∈ A, N (s, G (s, x)) = v x)
    {Z : Set M} (hZ : Z ⊆ interior A) :
    ∃ P : SpatialTransport V a C,
      (∀ t, ∀ x ∈ A, P.motion t (G (a, x)) = G (t, x)) ∧
      ∀ᶠ p in 𝓝ˢ (Icc a b ×ˢ ((fun x => G (a, x)) '' Z)),
        N (p.1, P.motion p.1 p.2) = N (a, p.2) := by
  obtain ⟨P, hP⟩ := exists_exactSpatialTransport hG hslice hA hc hd hcd hC havoid a
  have hopen : IsOpen ((fun x => G (a, x)) '' interior A) :=
    ((hslice a).isImmersion.isLocalDiffeomorph hdim (by simp)).isOpenMap _ isOpen_interior
  have hnb : J ×ˢ ((fun x => G (a, x)) '' interior A) ∈
      𝓝ˢ (Icc a b ×ˢ ((fun x => G (a, x)) '' Z)) :=
    (hJ.prod hopen).mem_nhdsSet.mpr (Set.prod_mono hband (image_mono hZ))
  refine ⟨P, hP, Filter.mem_of_superset hnb ?_⟩
  rintro ⟨s, y⟩ ⟨hs, x, hx, rfl⟩
  simpa only [mem_ofPred_eq, hP s x (interior_subset hx)] using
    (hnormal s hs x (interior_subset hx)).trans
      (hnormal a (hband ⟨le_rfl, hab⟩) x (interior_subset hx)).symm

namespace SlabClock

/-- A suspension clock equal to actual height on an OPEN neighbourhood of the
closed band. This strengthens the existence result without changing the clock
interface or any existing consumer (F l.587–598). -/
theorem exists_near_band (a b : ℝ) :
    ∃ κ : SlabClock a b, ∀ᶠ s in 𝓝ˢ (Icc a b), κ.clock s = s := by
  obtain ⟨ρ, hnear, hout, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, ℝ) (n := ⊤) (s := Icc a b) (t := Icc (a - 1) (b + 1)) isClosed_Icc
    (by
      simpa only [interior_Icc] using
        (show Icc a b ⊆ Ioo (a - 1) (b + 1) from fun s hs =>
          ⟨by linarith [hs.1], by linarith [hs.2]⟩))
  refine ⟨ofCutoff ρ.contMDiff.contDiff (HasCompactSupport.intro isCompact_Icc hout)
    (fun s hs => hnear.self_of_nhdsSet s hs), ?_⟩
  exact hnear.mono fun s hs => by simp [ofCutoff, hs]

end SlabClock

end ExoticS4.Movie
