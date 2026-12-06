/-
A regular local movie collar for an actual labelled input sphere (F l.590–598).
-/
module

public import ExoticS4.Lib.Movie.PlacedCollars
public import ExoticS4.Lib.Movie.LinkPole

/-!
# Reading the moving radial product collar in Euclidean coordinates

A chosen pole turns the spherical input collar into a product with a
Euclidean spatial factor. The radial coordinate is the local time. The
reading agrees with the full defining germ and is uniform in placement time.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Filter TauCeti
open scoped Manifold ContDiff Topology

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X}

/-- The chosen punctured sphere chart times the original radial time. -/
def poleProductChart {L : FramedLink} (p : LinkPole L) (β : E4 → X)
    (z : E3 × ℝ) : X :=
  RadialCollar.chart β ((stereographic' 3 p.point).symm z.1, z.2)

private theorem isLocalDiffeomorphAt_poleProductChart_of {L : FramedLink} (p : LinkPole L)
    {β : E4 → X} (x : E3) (s : ℝ)
    (hβ : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ β
      (polar ((stereographic' 3 p.point).symm x, s))) :
    IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
      (poleProductChart p β) (x, s) := by
  let D := stereographicDiffeomorph (n := 3) p.point
  let u := (stereographic' 3 p.point).symm x
  have hStereo : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      ((stereographic' 3 p.point).symm : E3 → RadialCollar.Sphere) x := by
    have h := (D.symm.isLocalDiffeomorph x).comp (hg := isLocalDiffeomorph_subtype_val (D.symm x))
    simpa only [Function.comp_def, coe_stereographicDiffeomorph_symm_apply, D] using h
  exact (hStereo.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s)).comp
    (hg := (isLocalDiffeomorph_polar (n := 3) (u, s)).comp (hg := hβ))

/-- The label reader gives local smooth four-dimensional coordinates at
each point of the time-one slice in its spatial chart. -/
theorem isLocalDiffeomorphAt_poleProductChart {L : FramedLink} (p : LinkPole L)
    {β : E4 → X} (hβ : IsBallChart o β) (x : E3) :
    IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ (poleProductChart p β) (x, 1) := by
  obtain ⟨W, _, hW, _, hLocal⟩ := hβ
  apply isLocalDiffeomorphAt_poleProductChart_of p x 1
  apply (hLocal _ (hW (sphere_subset_closedBall ?_))).1
  simpa only [polar_apply, sub_self, Real.exp_zero, one_smul] using
    ((stereographic' 3 p.point).symm x).property

/-- A supported placement leaves one regular radial time interval for reading
the actual labelled sphere in the larger chart. The exterior sheet is the
product of the projected link with the exterior part of the interval, with
the original normal equation on both sides (F l.590–598). -/
theorem exists_placed_poleProduct_in (F : Filling H X o c) (i : Fin F.n)
    (p : LinkPole (F.link i)) (Φ : Diffeotopy (𝓡 4) ∞ X) {V : Set X} (hV : IsOpen V)
    (hSphere : ∀ u : RadialCollar.Sphere, RadialCollar.chart (F.chart i) (u, 1) ∈ V)
    (hFix : ∀ t, ∀ x ∉ V, Φ (t, x) = x) :
    ∃ J : Set ℝ, IsOpen J ∧ 1 ∈ J ∧
      ∀ (t : unitInterval) (x : E3) (s : ℝ), s ∈ J →
        let G := placedFilling F Φ t
        let y := poleProductChart p (G.chart i) (x, s)
        y ∈ V ∧ G.surface.f y = p.equation x ∧
          (1 ≤ s → (y ∈ G.surface.carrier ↔ x ∈ p.support)) ∧
          IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞
            (poleProductChart p (G.chart i)) (x, s) := by
  obtain ⟨J, hJ, hOne, hProduct⟩ := exists_placed_productCollar_in F Φ i hV hSphere hFix
  obtain ⟨W, hW, hWClosed, _, hLocal⟩ := F.isBallChart i
  have hPolar (u : RadialCollar.Sphere) : polar (u, (1 : ℝ)) ∈ W :=
    hWClosed (sphere_subset_closedBall (by
      simpa only [polar_apply, sub_self, Real.exp_zero, one_smul] using u.property))
  obtain ⟨A, I, _, hI, hA, hI₁, hAI⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set RadialCollar.Sphere)) isCompact_singleton
      (hW.preimage (isOpenEmbedding_polar (V := E4)).continuous)
      (fun z hz => by
        have ht : z.2 = 1 := hz.2
        change polar (z.1, z.2) ∈ W
        rw [ht]
        exact hPolar z.1)
  refine ⟨J ∩ I, hJ.inter hI, ⟨hOne, hI₁ (mem_singleton 1)⟩, fun t x s hs => ?_⟩
  let u := (stereographic' 3 p.point).symm x
  have h := hProduct t u s hs.1
  refine ⟨h.1, h.2.1, fun hOut => (h.2.2 hOut).trans
    ⟨fun hu => ⟨hu, u.property⟩, And.left⟩, ?_⟩
  apply isLocalDiffeomorphAt_poleProductChart_of p x s
  exact (hLocal _ (hAI (show (u, s) ∈ A ×ˢ I from ⟨hA (mem_univ u), hs.2⟩))).1.comp
    (hg := (Φ.timeSlice t).isLocalDiffeomorph _)

/-- A relative comparison in Design B may specify the target filling only up
to its chart germs. Its actual target chart and full collar in the chosen
pole coordinates still agree with the transported input on a whole strip.
The tag is kept as a dependent pair (F l.587–598). -/
theorem RealizesMotion.exists_endpoint_poleCollar {F G : Filling H X o c}
    {Φ : Diffeotopy (𝓡 4) ∞ X} {e : Fin F.n ≃ Fin G.n}
    (h : RealizesMotion F G Φ e) (i : Fin F.n) (p : LinkPole (F.link i)) :
    G.tag (e i) = F.tag i ∧
      ∃ J : Set ℝ, IsOpen J ∧ 1 ∈ J ∧
        ∀ (x : E3) (s : ℝ), s ∈ J →
          let y := poleProductChart p (G.chart (e i)) (x, s)
          y = Φ.final (poleProductChart p (F.chart i) (x, s)) ∧
            G.surface.f y = p.equation x ∧
            (1 ≤ s → (y ∈ G.surface.carrier ↔ x ∈ p.support)) := by
  have hTag := h.2.1 i
  have hLink : G.link (e i) = F.link i := congrArg Sigma.fst hTag
  have hRadial : RadialCollar.IsRadialGerm G.surface (G.chart (e i)) (F.link i) :=
    hLink ▸ G.collar (e i)
  have hChart := (h.2.2.1 i).filter_mono (nhdsSet_mono Metric.sphere_subset_closedBall)
  obtain ⟨W, hW, hWS, hBoth⟩ := eventually_nhdsSet_iff_exists.mp (hChart.and hRadial)
  have hPolar (u : RadialCollar.Sphere) : polar (u, (1 : ℝ)) ∈ W :=
    hWS (by simpa only [polar_apply, sub_self, Real.exp_zero, one_smul] using u.property)
  obtain ⟨A, J, _, hJ, hA, hJ₁, hAJ⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set RadialCollar.Sphere)) isCompact_singleton
      (hW.preimage (isOpenEmbedding_polar (V := E4)).continuous)
      (fun z hz => by
        have ht : z.2 = 1 := hz.2
        change polar (z.1, z.2) ∈ W
        rw [ht]
        exact hPolar z.1)
  refine ⟨hTag, J, hJ, hJ₁ (mem_singleton 1), fun x s hs => ?_⟩
  let u := (stereographic' 3 p.point).symm x
  have ht := hBoth (polar (u, s)) (hAJ (show (u, s) ∈ A ×ˢ J from ⟨hA (mem_univ u), hs⟩))
  have hProduct := (RadialCollar.condition_polar_iff
    G.surface (G.chart (e i)) (F.link i) (u, s)).mp ht.2
  exact ⟨ht.1, hProduct.1, fun hs => (hProduct.2 hs).trans
    ⟨fun hu => ⟨hu, u.property⟩, And.left⟩⟩

end ExoticS4.Movie
