/-
Defining germs from framed tubular coordinates (F l.590-598).
-/
module

public import ExoticS4.Lib.Movie.Continuation
public import ExoticS4.Lib.Movie.RadialCollars

/-!
# The converse dictionary in tubular coordinates

A smooth product tube has normal coordinate `E2`. Reading that coordinate on the
ambient open neighbourhood and assigning arbitrary values outside constructs an
actual global defining map. Cutting its zero sheet by the original holes gives
`IsFramedSurface`, provided the resulting carrier is closed. All the input collar
conditions concern this constructed map, not merely its unframed zero set.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Manifold ContDiff Topology

variable {W M : Type} [TopologicalSpace W] [ChartedSpace E4 W]
  [TopologicalSpace M] [ChartedSpace (Fin 2 → ℝ) M]

/-- Framed tubular coordinates for a surface embedding. The ordered normal
coordinate is part of the input; a bare unframed tubular neighbourhood is insufficient. -/
structure FramedTube (ι : M → W) where
  /-- The ambient open tubular neighbourhood. -/
  domain : TopologicalSpace.Opens W
  /-- Smooth coordinates retaining the ordered two-dimensional normal factor. -/
  coordinates : (M × E2) ≃ₘ^∞⟮(𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2), 𝓡 4⟯ domain
  zero : ∀ x, (coordinates (x, 0) : W) = ι x

namespace FramedTube

variable {ι : M → W} (T : FramedTube ι)

open Classical in
/-- The normal defining map is the second inverse tube coordinate on the tube.
Values outside the open tube are irrelevant to the germ. -/
def definingMap (y : W) : E2 :=
  if hy : y ∈ T.domain then (T.coordinates.symm ⟨y, hy⟩).2 else 0

/-- The normal map restricted to its open domain. -/
@[simp] theorem definingMap_on (y : T.domain) :
    T.definingMap y = (T.coordinates.symm y).2 := by
  simp only [definingMap, y.property, ↓reduceDIte]

/-- On the tube the full normal coordinate is retained. -/
theorem definingMap_coordinates (p : M × E2) :
    T.definingMap (T.coordinates p) = p.2 := by
  simp [definingMap]

/-- The original embedding lies in the tube. -/
theorem mem_domain (x : M) : ι x ∈ T.domain :=
  T.zero x ▸ (T.coordinates (x, 0)).property

/-- The constructed map vanishes on the original embedded surface. -/
@[simp] theorem definingMap_zero (x : M) : T.definingMap (ι x) = 0 := by
  simpa only [T.zero] using T.definingMap_coordinates (x, 0)

/-- On the open tube, the zero set is exactly the original embedded surface. -/
theorem zero_iff (y : T.domain) : T.definingMap y = 0 ↔ (y : W) ∈ range ι := by
  refine ⟨fun h => ⟨(T.coordinates.symm y).1, ?_⟩, ?_⟩
  · exact (T.zero _).symm.trans
      ((congrArg (fun p : M × E2 => (T.coordinates p : W))
        (show ((T.coordinates.symm y).1, (0 : E2)) = T.coordinates.symm y from
          Prod.ext rfl ((T.definingMap_on y).symm.trans h).symm)).trans
          (congrArg Subtype.val (T.coordinates.apply_symm_apply y)))
  · exact fun ⟨x, hx⟩ => hx ▸ T.definingMap_zero x

/-- The constructed defining map is smooth on its entire open tube. -/
theorem smooth (y : T.domain) : ContMDiffAt (𝓡 4) 𝓘(ℝ, E2) ∞ T.definingMap (y : W) := by
  apply contMDiffAt_subtype_iff.mp
  simpa only [definingMap_on, Function.comp_def] using
    ((contMDiff_snd.comp T.coordinates.symm.contMDiff) y)

/-- The normal coordinate is a submersion everywhere on the tube. -/
theorem regular (y : T.domain) : IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) T.definingMap (y : W) := by
  have hr : IsRegularPoint (𝓡 4) 𝓘(ℝ, E2)
      (fun z : T.domain => T.definingMap z) y := by
    simpa only [definingMap_on, Function.comp_def] using
      (isRegularPoint_snd (T.coordinates.symm y)).comp
        ((T.coordinates.symm.isLocalDiffeomorph y).isRegularPoint (by simp))
  exact hr.of_comp ((T.smooth y).mdifferentiableAt (by simp))
    ((contMDiff_subtypeVal (I := 𝓡 4) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp))

/-- The embedded sheet cut by the original open holes, with the constructed
normal defining map (F l.590-598). -/
def cutSurface (hole : Set W) : SurfaceData W := ⟨range ι \ hole, T.definingMap⟩

/-- Points on the given embedding lie in the tube, even if they are removed by a hole. -/
theorem range_subset_domain : range ι ⊆ T.domain :=
  Set.range_subset_iff.mpr T.mem_domain

/-- Tubular coordinates construct a regular continuation of the punctured sheet,
rather than assuming a global defining map as part of the input. -/
def cutContinuation (hole : Set W) : RegularContinuation (T.cutSurface hole) hole where
  domain := T.domain
  cover := fun _ hx => T.range_subset_domain hx.1
  smooth := T.smooth
  regular := T.regular
  carrier_iff x := ⟨fun hx => ⟨T.range_subset_domain hx.1,
      (T.zero_iff ⟨x, T.range_subset_domain hx.1⟩).mpr hx.1, hx.2⟩,
    fun hx => ⟨(T.zero_iff ⟨x, hx.1⟩).mp hx.2.1, hx.2.2⟩⟩

/-- F l.590-598: a closed punctured framed tubular embedding gives an actual framed
surface germ with the same holes and the full ordered tubular normal coordinates. -/
theorem isFramedSurface_cut (hole : Set W) (hclosed : IsClosed (range ι \ hole)) :
    IsFramedSurface (T.cutSurface hole) hole :=
  (T.cutContinuation hole).isFramedSurface hclosed

variable [IsManifold (𝓡 4) ∞ W]

/-- F l.590-598: construct a filling from a closed punctured tube respecting the
specified full product germs. The charts, spherical links and dependent labels are
kept verbatim. The product condition is on the constructed normal map, so it does
not replace framed collars by equality of unframed supports. -/
def toFilling {H : FramedLink → Type}
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (c : SurfaceData W)
    (n : ℕ) (chart : Fin n → E4 → W) (link : Fin n → FramedLink)
    (label : ∀ i, H (link i)) (hchart : ∀ i, IsBallChart o (chart i))
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i => chart i '' Metric.closedBall 0 1))
    (hclosed : IsClosed (range ι \ ⋃ i, chart i '' Metric.ball 0 1))
    (hcollar : ∀ i, RadialCollar.IsProductGerm
      (T.cutSurface (⋃ i, chart i '' Metric.ball 0 1)) (chart i) (link i))
    (hend : ∀ᶠ x in cocompact W, T.definingMap x = c.f x ∧
      (x ∈ range ι \ ⋃ i, chart i '' Metric.ball 0 1 ↔ x ∈ c.carrier)) :
    Filling H W o c where
  n := n
  chart := chart
  link := link
  label := label
  surface := T.cutSurface (⋃ i, chart i '' Metric.ball 0 1)
  isBallChart := hchart
  disjoint := hdisjoint
  isFramedSurface := T.isFramedSurface_cut _ hclosed
  collar i := RadialCollar.radialGerm_of_productGerm _ _ _ (hcollar i)
  end_eq := hend

end FramedTube

end ExoticS4.Movie
