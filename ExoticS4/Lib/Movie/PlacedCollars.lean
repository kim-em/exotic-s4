/-
Transport of the actual labelled input collar along a specified placement (F l.585–598).
-/
module

public import ExoticS4.Lib.Movie.BallContracts
public import ExoticS4.Lib.Movie.RadialCollars

/-!
# Label collars in moving charts

Each time slice of a specified ambient placement carries the same labelled input
sphere and full radial collar. The product coordinates use the same neighbourhood
in the source at every time. A placement supported in a reading chart with
protected collars induces the relative comparison required by Design B.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Filter TauCeti
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- The actual filling at time `t` of a specified placement, retaining the
parametrization of each input ball and its dependent label (F l.585–598). -/
def placedFilling (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (t : unitInterval) : Filling H X o c :=
  F.map (Φ.timeSlice t) (Φ.isOrientationPreservingAt_timeSlice (by simp) o t)
    (SurfaceData.isMapOf_of_compact c (Φ.timeSlice t).toEquiv c)

@[simp]
theorem placedFilling_tag (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (t : unitInterval) (i : Fin F.n) : (placedFilling F Φ t).tag i = F.tag i :=
  rfl

@[simp]
theorem placedFilling_final (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X) :
    placedFilling F Φ 1 = move F Φ := by
  simp only [placedFilling, move, Diffeotopy.final_def]

/-- The whole moving product chart is obtained by composing its original
coordinates with the given ambient motion (F l.589–598). -/
theorem placedFilling_productChart (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (t : unitInterval) (i : Fin F.n) (p : RadialCollar.Sphere × ℝ) :
    RadialCollar.chart ((placedFilling F Φ t).chart i) p =
      Φ (t, RadialCollar.chart (F.chart i) p) :=
  Φ.timeSlice_apply t _

/-- F l.590–598. Transporting the filling and chart together preserves the
actual surface carrier and the full ordered normal equation in product
coordinates. One open source collar works for every placement time. -/
theorem exists_uniform_placed_productCollar (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) (i : Fin F.n) :
    ∃ U : Set (RadialCollar.Sphere × ℝ), IsOpen U ∧
      (univ ×ˢ {(1 : ℝ)}) ⊆ U ∧
      ∀ t : unitInterval, ∀ p ∈ U,
        RadialCollar.ProductCondition (placedFilling F Φ t).surface
          ((placedFilling F Φ t).chart i) (F.link i) p := by
  obtain ⟨U, hU, hSphere, hRadial⟩ := eventually_nhdsSet_iff_exists.mp (F.collar i)
  refine ⟨polar ⁻¹' U, hU.preimage (isOpenEmbedding_polar (V := E4)).continuous, ?_, ?_⟩
  · rintro ⟨u, s⟩ ⟨_, hs⟩
    have ht : s = 1 := hs
    subst s
    exact hSphere (by simpa only [polar_apply, sub_self, Real.exp_zero, one_smul] using u.property)
  · intro t p hp
    apply (RadialCollar.condition_polar_iff _ _ _ p).mp
    have h := hRadial (polar p) hp
    change RadialCollar.RadialCondition (F.surface.map (Φ.timeSlice t).toEquiv)
      (Φ.timeSlice t ∘ F.chart i) (F.link i) (polar p)
    have hcancel : (Φ.timeSlice t).toEquiv.symm (Φ.timeSlice t (F.chart i (polar p))) =
        F.chart i (polar p) := (Φ.timeSlice t).toEquiv.symm_apply_apply _
    simpa only [RadialCollar.RadialCondition, Function.comp_apply, SurfaceData.map_f,
      SurfaceData.mem_map_carrier, hcancel] using h

/-- F l.589–598. If the original input sphere lies in the larger reading
region and the placement fixes its exterior, one whole product collar stays in
that region at every time. Its radial interval contains points on both sides
of the input sphere, with the carrier condition on the exterior half. -/
theorem exists_placed_productCollar_in (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) (i : Fin F.n) {V : Set X} (hV : IsOpen V)
    (hSphere : ∀ u : RadialCollar.Sphere, RadialCollar.chart (F.chart i) (u, 1) ∈ V)
    (hFix : ∀ t, ∀ x ∉ V, Φ (t, x) = x) :
    ∃ J : Set ℝ, IsOpen J ∧ 1 ∈ J ∧
      ∀ (t : unitInterval) (u : RadialCollar.Sphere) (s : ℝ), s ∈ J →
        RadialCollar.chart ((placedFilling F Φ t).chart i) (u, s) ∈ V ∧
        RadialCollar.ProductCondition (placedFilling F Φ t).surface
          ((placedFilling F Φ t).chart i) (F.link i) (u, s) := by
  obtain ⟨U, hU, hSub, hProduct⟩ := exists_uniform_placed_productCollar F Φ i
  have hVnear : ∀ᶠ p in 𝓝ˢ (univ ×ˢ {(1 : ℝ)}), RadialCollar.chart (F.chart i) p ∈ V := by
    apply eventually_nhdsSet_iff_forall.mpr
    rintro ⟨u, s⟩ ⟨_, hs⟩
    have ht : s = 1 := hs
    subst s
    exact ((RadialCollar.isLocalDiffeomorphAt_chart (F.isBallChart i) u).contMDiffAt.continuousAt
      (hV.mem_nhds (hSphere u)))
  obtain ⟨W, hW, hWS, hWchart⟩ := eventually_nhdsSet_iff_exists.mp hVnear
  obtain ⟨A, J, _, hJ, hA, hJ₁, hAJ⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set RadialCollar.Sphere)) isCompact_singleton
      (hU.inter hW) (subset_inter hSub hWS)
  refine ⟨J, hJ, hJ₁ (mem_singleton 1), fun t u s hs => ?_⟩
  have hp : (u, s) ∈ U ∩ W := hAJ (show (u, s) ∈ A ×ˢ J from ⟨hA (mem_univ u), hs⟩)
  refine ⟨?_, hProduct t (u, s) hp.1⟩
  rw [placedFilling_productChart]
  by_contra hnot
  let x := RadialCollar.chart (F.chart i) (u, s)
  have hreturn : Φ.timeSlice t (Φ (t, x)) = Φ.timeSlice t x := by
    simpa only [Diffeotopy.timeSlice_apply] using hFix t _ hnot
  have heq := (Φ.timeSlice t).injective hreturn
  exact hnot (heq.symm ▸ hWchart (u, s) hp.2)

/-- F l.587–598. A specified placement fixing the reading exterior and the
protected collar set supplies the relative comparison used in Design B. -/
theorem relativeBallIsotopic_placedFilling (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) {β : E4 → X} {collars : Set X}
    (hExterior : ∀ t, ∀ x ∉ β '' ball 0 1, Φ (t, x) = x)
    (hCollars : ∀ t, ∀ x ∈ collars, Φ (t, x) = x) :
    RelativeBallIsotopic β collars F (placedFilling F Φ 1) := by
  rw [placedFilling_final]
  exact ⟨Φ, Equiv.refl _, realizesMotion_move F Φ, hExterior, hCollars⟩

end ExoticS4.Movie
