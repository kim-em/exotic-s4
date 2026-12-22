module

public import ExoticS4.Lib.Gl2.Blanchet.RadialEndpointCollar

/-!
# Radial side collars in a thickened disk

The fixed side boundary for a disk foam is a product on its prescribed
endpoints (BHPW l.597–620; F l.1213–1219). The statements here concern
entire subsets and their collars. They do not define decorated fillings
or a geometric local-relation quotient.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open Set Function Topology
open scoped Manifold ContDiff

namespace DiskPlacement

/-- Height changes preserve intersection with every spatial cylinder,
including its entire height axis (BHPW l.603–620). -/
theorem changeHeight_image_inter_spatial (f : ℝ → ℝ) (S : Set (DiskPlane × ℝ))
    (K : Set DiskPlane) :
    (changeHeight f '' S) ∩ (K ×ˢ univ) = changeHeight f '' (S ∩ (K ×ˢ univ)) := by
  exact (image_inter_preimage (f := changeHeight f) (s := S) (t := K ×ˢ univ)).symm

/-- Vertical reflection preserves every product cylinder of unit height
(BHPW (2.20), l.621–627). -/
theorem reflect_cylinder (K : Set DiskPlane) :
    reflect '' cylinder K 0 1 = cylinder K 0 1 := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy.1, by dsimp [reflect, changeHeight]; constructor <;> linarith [hy.2.1, hy.2.2]⟩
  · intro hz
    exact ⟨reflect z, ⟨hz.1,
      by dsimp [reflect, changeHeight]; constructor <;> linarith [hz.2.1, hz.2.2]⟩,
      by simp only [reflect, changeHeight, sub_sub_cancel]⟩

/-- Stacking preserves intersections with every full spatial cylinder,
so it retains the whole side collar (BHPW l.603–620). -/
theorem stack_inter_spatial (S T : Set (DiskPlane × ℝ)) (K : Set DiskPlane) :
    stack S T ∩ (K ×ˢ univ) = stack (S ∩ (K ×ˢ univ)) (T ∩ (K ×ˢ univ)) := by
  simp only [stack, union_inter_distrib_right, changeHeight_image_inter_spatial]

/-- Stacking the unit product cylinder with itself gives the same
entire cylinder, including the middle section (BHPW l.603–606). -/
theorem stack_cylinder_self (K : Set DiskPlane) :
    stack (cylinder K 0 1) (cylinder K 0 1) = cylinder K 0 1 := by
  apply Set.Subset.antisymm
  · rintro z (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    all_goals exact ⟨hy.1, by dsimp [changeHeight]; constructor <;> linarith [hy.2.1, hy.2.2]⟩
  · intro z hz
    by_cases ht : z.2 ≤ 1 / 2
    · exact Or.inl ⟨(z.1, 2 * z.2),
        ⟨hz.1, by constructor <;> linarith [hz.2.1]⟩,
        by exact Prod.ext rfl (by dsimp [changeHeight]; ring)⟩
    · exact Or.inr ⟨(z.1, 2 * z.2 - 1),
        ⟨hz.1, by constructor <;> linarith [hz.2.2]⟩,
        by exact Prod.ext rfl (by dsimp [changeHeight]; ring)⟩

end DiskPlacement

namespace EmbeddedBlueTangle

variable {m n : ℕ} (W : EmbeddedBlueTangle m n)

/-- The actual side rectangles, parametrized by endpoint, radial depth
and height (BHPW l.597–620; F l.1213–1219). -/
def radialProductParametrization (ε : ℝ) (z : RadialSource m ε × unitInterval) :
    DiskPlane × ℝ := (W.radialParametrization ε z.1, z.2)

/-- The side rectangles are jointly embedded, including all their edges
and corners (BHPW l.597–620). -/
theorem isClosedEmbedding_radialProductParametrization {ε : ℝ} (hε : ε < 1) :
    IsClosedEmbedding (W.radialProductParametrization ε) := by
  exact (W.isClosedEmbedding_radialParametrization hε).prodMap
    (IsClosedEmbedding.subtypeVal isClosed_Icc)

/-- The side rectangles occupy exactly the radial intervals times the
height interval (BHPW l.597–620). -/
theorem range_radialProductParametrization (ε : ℝ) :
    range (W.radialProductParametrization ε) =
      DiskPlacement.cylinder (range (W.radialParametrization ε)) 0 1 := by
  ext z
  simp [radialProductParametrization, DiskPlacement.cylinder, Prod.ext_iff, Set.mem_range]

/-- A positive radial side collar requires the entire filling in that
annulus to be precisely the fixed radial rectangles. Intersecting with
all heights excludes additional side portions outside the product ends
(BHPW l.597–620; F l.1213–1219). -/
def HasRadialSide (S : Set (DiskPlane × ℝ)) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ S ∩ (radialBand ε ×ˢ univ) =
    DiskPlacement.cylinder (range (W.radialParametrization ε)) 0 1

/-- Radial endpoint collars give actual radial side collars on the
whole product filling (BHPW l.597–620). -/
theorem HasRadialEnds.productTrace {ε : ℝ} (h : W.HasRadialEnds ε) :
    W.HasRadialSide (range W.productParametrization) ε := by
  exact ⟨h.1, h.2.1, by simp only [range_productParametrization,
    DiskPlacement.cylinder, prod_inter_prod, inter_univ, h.2.2]⟩

/-- Reflection preserves the entire specified radial side collar
(BHPW (2.20), l.621–627). -/
theorem HasRadialSide.reflect {S : Set (DiskPlane × ℝ)} {ε : ℝ}
    (h : W.HasRadialSide S ε) : W.HasRadialSide (DiskPlacement.reflect '' S) ε := by
  exact ⟨h.1, h.2.1,
    (DiskPlacement.changeHeight_image_inter_spatial (1 - ·) S (radialBand ε)).trans
      ((congrArg (Set.image DiskPlacement.reflect) h.2.2).trans
        (DiskPlacement.reflect_cylinder _))⟩

/-- Stacking two fillings with the same radial side collar retains that
collar, including the middle section and all interval seams
(BHPW l.603–620). -/
theorem HasRadialSide.stack {S T : Set (DiskPlane × ℝ)} {ε : ℝ}
    (hS : W.HasRadialSide S ε) (hT : W.HasRadialSide T ε) :
    W.HasRadialSide (DiskPlacement.stack S T) ε := by
  exact ⟨hS.1, hS.2.1,
    by rw [DiskPlacement.stack_inter_spatial, hS.2.2, hT.2.2];
       exact DiskPlacement.stack_cylinder_self _⟩

/-- Planar placement preserves the actual radial rectangles relative
to the placed input annulus. The placed collar is not identified with
a radial collar about the output disk (BHPW l.597–620). -/
theorem HasRadialSide.place {S : Set (DiskPlane × ℝ)} {ε : ℝ}
    (h : W.HasRadialSide S ε) (p : DiskPlacement) :
    p.place S ∩ p.place (radialBand ε ×ˢ univ) =
      DiskPlacement.cylinder (p '' range (W.radialParametrization ε)) 0 1 := by
  rw [DiskPlacement.place, DiskPlacement.place,
    ← Set.image_inter p.product.isEmbedding.injective, h.2.2]
  exact p.place_cylinder _ _ _

/-- Every smaller positive width gives the same side boundary condition
with shorter radial rectangles (BHPW l.597–620). -/
theorem HasRadialSide.mono {S : Set (DiskPlane × ℝ)} {ε δ : ℝ}
    (h : W.HasRadialSide S ε) (hδ : 0 < δ) (hδε : δ ≤ ε) :
    W.HasRadialSide S δ := by
  refine ⟨hδ, hδε.trans_lt h.2.1, ?_⟩
  have hb : (radialBand δ ×ˢ (univ : Set ℝ)) ⊆ radialBand ε ×ˢ univ :=
    fun _ hz => ⟨⟨(sub_le_sub_left hδε 1).trans hz.1.1, hz.1.2⟩, hz.2⟩
  calc
    _ = (S ∩ (radialBand ε ×ˢ univ)) ∩ (radialBand δ ×ˢ univ) := by
      rw [inter_assoc, inter_eq_right.mpr hb]
    _ = _ := by
      simp only [h.2.2, DiskPlacement.cylinder, prod_inter_prod, inter_univ,
        W.radialRange_inter_band h.2.1 hδε]

/-- Two side-collared fillings admit a common positive width. This is
needed before stacking along the actual endpoint intervals
(BHPW l.603–620). -/
theorem exists_commonRadialSide {S T : Set (DiskPlane × ℝ)}
    (hS : ∃ ε, W.HasRadialSide S ε) (hT : ∃ ε, W.HasRadialSide T ε) :
    ∃ ε, W.HasRadialSide S ε ∧ W.HasRadialSide T ε := by
  obtain ⟨ε, hε⟩ := hS
  obtain ⟨δ, hδ⟩ := hT
  exact ⟨min ε δ, hε.mono W (lt_min hε.1 hδ.1) (min_le_left _ _),
    hδ.mono W (lt_min hε.1 hδ.1) (min_le_right _ _)⟩

/-- The side collar depends only on the fixed endpoint set, rather
than on a particular boundary matching or labelling (BHPW l.597–620). -/
theorem HasRadialSide.congr_endpoints {S : Set (DiskPlane × ℝ)} {ε : ℝ}
    (h : W.HasRadialSide S ε) {k l : ℕ} (V : EmbeddedBlueTangle k l)
    (hE : range W.endpoint = range V.endpoint) : V.HasRadialSide S ε := by
  exact ⟨h.1, h.2.1, h.2.2.trans
    (congrArg (fun A => DiskPlacement.cylinder A 0 1)
      (W.radialRange_eq_of_endpoints V hE ε))⟩

/-- Fillings whose boundary matchings share the fixed endpoints retain
the same radial side collar after stacking (BHPW l.603–620). -/
theorem HasRadialSide.stack_of_endpoints {S T : Set (DiskPlane × ℝ)} {ε : ℝ}
    (hS : W.HasRadialSide S ε) {k l : ℕ} (V : EmbeddedBlueTangle k l)
    (hT : V.HasRadialSide T ε) (hE : range W.endpoint = range V.endpoint) :
    W.HasRadialSide (DiskPlacement.stack S T) ε :=
  hS.stack W (hT.congr_endpoints V W hE.symm)

/-- Restricting the filling to any spatial subset of its radial band
restricts precisely its fixed side rectangles (BHPW l.597–620). -/
theorem HasRadialSide.inter_spatial {S : Set (DiskPlane × ℝ)} {ε : ℝ}
    (h : W.HasRadialSide S ε) {K : Set DiskPlane} (hK : K ⊆ radialBand ε) :
    S ∩ (K ×ˢ univ) =
      DiskPlacement.cylinder (range (W.radialParametrization ε) ∩ K) 0 1 := by
  calc
    _ = (S ∩ (radialBand ε ×ˢ univ)) ∩ (K ×ˢ univ) := by
      rw [inter_assoc, inter_eq_right.mpr (Set.prod_mono hK Subset.rfl)]
    _ = _ := by simp only [h.2.2, DiskPlacement.cylinder, prod_inter_prod, inter_univ]

/-- The entire side boundary of a radially collared filling is exactly
the product on the fixed endpoints, with no additional components or
heights (BHPW l.597–600). -/
theorem HasRadialSide.sideBoundary {S : Set (DiskPlane × ℝ)} {ε : ℝ}
    (h : W.HasRadialSide S ε) :
    S ∩ (Metric.sphere 0 1 ×ˢ univ) =
      DiskPlacement.cylinder (range W.endpoint) 0 1 := by
  have hK : Metric.sphere (0 : DiskPlane) 1 ⊆ radialBand ε := by
    intro x hx
    have hn : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
    exact ⟨by linarith [h.1], hn.le⟩
  simpa only [W.radialRange_inter_sphere h.1.le h.2.1] using h.inter_spatial W hK

/-- Each radial side rectangle extends to a smooth embedded plane in
the ambient thickened plane (BHPW l.597–620; F l.1213–1219). -/
def radialPlaneEmbedding (i : Fin m) (b : Bool) :
    TauCeti.SmoothEmbedding (𝓘(ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, DiskPlane).prod 𝓘(ℝ)) ∞
      (ℝ × ℝ) (DiskPlane × ℝ) :=
  (W.radialLineEmbedding i b).prodMap TauCeti.SmoothEmbedding.id

/-- The smooth extension has exactly the prescribed radial and height
coordinates (BHPW l.597–620). -/
@[simp] theorem radialPlaneEmbedding_apply (i : Fin m) (b : Bool) (r t : ℝ) :
    W.radialPlaneEmbedding i b (r, t) = (radialPoint (W.endpoint (i, b)) r, t) := by
  simp only [radialPlaneEmbedding, TauCeti.SmoothEmbedding.prodMap_apply,
    radialLineEmbedding_apply, TauCeti.SmoothEmbedding.id_apply]

/-- The jointly embedded compact rectangles are restrictions of their
actual smooth embedded-plane extensions (BHPW l.597–620). -/
theorem radialProductParametrization_eq_extension (ε : ℝ)
    (z : RadialSource m ε × unitInterval) :
    W.radialProductParametrization ε z =
      W.radialPlaneEmbedding z.1.1.1 z.1.1.2 (z.1.2, z.2) := by
  simp only [radialPlaneEmbedding_apply, radialProductParametrization, radialParametrization]

end EmbeddedBlueTangle
end ExoticS4.Gl2.Blanchet
