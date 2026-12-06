module

public import ExoticS4.Lib.Movie.BallMovieAtlas
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend

/-! # Realizing ordinary endpoints in the chosen ball

F l.587–601. A normalizing motion in reading coordinates must act on the
actual filling and retain the entire protected defining equation.
-/

@[expose] public section

namespace ExoticS4.Movie

open Set Metric TauCeti
open scoped Manifold ContDiff Topology

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

/-- A transported filling has the same carrier membership and ordered normal
value at every point fixed by the endpoint (F l.587–598). -/
theorem move_agrees_at_fixed_point (F : Filling H X o c) (Φ : Diffeotopy (𝓡 4) ∞ X)
    {x : X} (hx : Φ.final x = x) :
    (x ∈ (move F Φ).surface.carrier ↔ x ∈ F.surface.carrier) ∧
      (move F Φ).surface.f x = F.surface.f x := by
  change (x ∈ Φ.final '' F.surface.carrier ↔ x ∈ F.surface.carrier) ∧
    F.surface.f (Φ.final.symm x) = F.surface.f x
  exact ⟨(Set.mem_image_equiv (f := Φ.final.toEquiv)).trans
    (iff_of_eq (congrArg (· ∈ F.surface.carrier) (Φ.final.symm_apply_eq.mpr hx.symm))),
    congrArg F.surface.f (Φ.final.symm_apply_eq.mpr hx.symm)⟩

private theorem diffeotopy_mem_iff_of_fixed_compl (Λ : Diffeotopy (𝓡 4) ∞ E4)
    {D : Set E4} (hfix : ∀ t z, z ∉ D → Λ (t, z) = z)
    (t : unitInterval) (z : E4) : z ∈ D ↔ Λ (t, z) ∈ D :=
  ⟨fun hz => Classical.byContradiction fun h =>
    have hs : Λ.timeSlice t (Λ (t, z)) = Λ.timeSlice t z := by
      simpa only [Diffeotopy.timeSlice_apply] using hfix t _ h
    have heq : Λ (t, z) = z := (Λ.timeSlice t).injective hs
    h (heq.symm ▸ hz),
    fun hz => Classical.byContradiction fun h => h (hfix t z h ▸ hz)⟩

/-- Extend a compactly supported motion from the actual reading coordinates,
using only the chart's domain near the closed ball (F l.587–601). -/
theorem exists_readingChart_motion {β : E4 → X} (hβ : IsBallChart o β)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) {K : Set E4} (hK : IsCompact K)
    (hKB : K ⊆ ball 0 1) (hΛ : ∀ t z, z ∉ K → Λ (t, z) = z) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t z, z ∈ closedBall 0 1 → Φ (t, β z) = β (Λ (t, z))) ∧
      (∀ t x, x ∉ β '' K → Φ (t, x) = x) := by
  obtain ⟨D, hD, hBD, hinj, hloc⟩ := hβ
  let U : TopologicalSpace.Opens E4 := ⟨D, hD⟩
  have hstay (t : unitInterval) (z : E4) : z ∈ U ↔ Λ.timeSlice t z ∈ U := by
    change z ∈ D ↔ Λ.timeSlice t z ∈ D
    simpa only [Diffeotopy.timeSlice_apply] using
      diffeotopy_mem_iff_of_fixed_compl Λ
        (fun s w hw => hΛ s w (fun h => hw (hBD (ball_subset_closedBall (hKB h))))) t z
  let slice (t : unitInterval) : U ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ U := (Λ.timeSlice t).subtype (hstay t)
  have hslice : ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞
      (fun p : unitInterval × U => slice p.1 p.2) :=
    (ContMDiff.subtypeVal_comp_iff U _).mp
      ((Λ.contMDiff.comp (contMDiff_fst.prodMk
        ((contMDiff_subtypeVal (U := U)).comp contMDiff_snd))).congr fun p => by
          simp only [Function.comp_def, slice, Diffeomorph.subtype_apply_coe,
            Diffeotopy.timeSlice_apply])
  have hsliceInv : ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞
      (fun p : unitInterval × U => (slice p.1).symm p.2) :=
    (ContMDiff.subtypeVal_comp_iff U _).mp
      ((Λ.symm.contMDiff.comp (contMDiff_fst.prodMk
        ((contMDiff_subtypeVal (U := U)).comp contMDiff_snd))).congr fun p => by
          simp only [Function.comp_def, slice, Diffeomorph.subtype_symm_apply_coe,
            ← Diffeotopy.timeSlice_symm, Diffeotopy.timeSlice_apply])
  let restricted : Diffeotopy (𝓡 4) ∞ U :=
    ⟨⟨Equiv.prodCongrRight (fun t => (slice t).toEquiv),
      contMDiff_fst.prodMk hslice, contMDiff_fst.prodMk hsliceInv⟩, fun _ => rfl,
      fun z => Subtype.ext ((Diffeomorph.subtype_apply_coe _ _ _).trans
        ((Λ.timeSlice_apply 0 _).trans (Λ.apply_zero _)))⟩
  have hχ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (fun z : U => β z.val) :=
    fun z => (isLocalDiffeomorph_subtype_val z).comp (hg := (hloc _ z.property).1)
  have hKU : K ⊆ U := fun z hz => hBD (ball_subset_closedBall (hKB hz))
  have hKsub : IsCompact ((Subtype.val : U → E4) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (fun z hz => ⟨⟨z, hKU hz⟩, rfl⟩)
  have hrestricted (t : unitInterval) (z : U) :
      (restricted (t, z)).val = Λ (t, z.val) :=
    (Diffeomorph.subtype_apply_coe _ _ _).trans (Λ.timeSlice_apply _ _)
  obtain ⟨Φ, hmatch, hfix⟩ := restricted.exists_extend_of_isCompact hχ
    (hχ.isLocalHomeomorph.isOpenEmbedding_of_injective
      (fun z w h => Subtype.ext (hinj z.property w.property h))) hKsub
    (fun t z hz => Subtype.ext ((hrestricted t z).trans (hΛ t _ hz)))
  exact ⟨Φ, fun t z hz =>
    let w : U := ⟨z, hBD hz⟩
    (hmatch t w).trans (congrArg β (hrestricted t w)),
    fun t x hx => hfix t x (fun ⟨z, hz, heq⟩ => hx ⟨z.val, hz, heq⟩)⟩

/-- In the original chart, the moved compact core is exactly the image of the
old core. The ambient motion transports the filling, including along the closed
reading boundary (F l.587–601). -/
theorem readingChart_move_carrier {β : E4 → X} (F : Filling H X o c)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) (Φ : Diffeotopy (𝓡 4) ∞ X)
    (hΛ : ∀ t z, z ∉ closedBall 0 1 → Λ (t, z) = z)
    (hmatch : ∀ z ∈ closedBall 0 1, Φ.final (β z) = β (Λ.final z)) :
    Λ.final '' (closedBall 0 1 ∩ β ⁻¹' F.surface.carrier) =
      closedBall 0 1 ∩ β ⁻¹' (move F Φ).surface.carrier := by
  ext z
  obtain ⟨y, rfl⟩ := Λ.final.surjective z
  change Λ.final.toEquiv y ∈ Λ.final.toEquiv ''
    (closedBall 0 1 ∩ β ⁻¹' F.surface.carrier) ↔ _
  rw [Λ.final.toEquiv.injective.mem_set_image]
  have hb : y ∈ closedBall 0 1 ↔ Λ.final y ∈ closedBall 0 1 := by
    simpa only [Diffeotopy.final_apply] using diffeotopy_mem_iff_of_fixed_compl Λ hΛ 1 y
  have hcarrier (hy : y ∈ closedBall 0 1) :
      β y ∈ F.surface.carrier ↔ β (Λ.final y) ∈ (move F Φ).surface.carrier := by
    change β y ∈ F.surface.carrier ↔ β (Λ.final y) ∈ Φ.final.toEquiv '' F.surface.carrier
    exact (Φ.final.toEquiv.injective.mem_set_image (s := F.surface.carrier) (a := β y)).symm.trans
      (iff_of_eq (congrArg (· ∈ Φ.final.toEquiv '' F.surface.carrier) (hmatch y hy)))
  exact ⟨fun ⟨hy, hF⟩ => ⟨hb.mp hy, (hcarrier hy).mp hF⟩,
    fun ⟨hy, hF⟩ => ⟨hb.mpr hy, (hcarrier (hb.mpr hy)).mpr hF⟩⟩

namespace BallReadingContext

/-- Realize the spatial end straightening on the filling, preserving every
protected product equation and identifying the moved carrier before any
choice of an endpoint reading (F l.587–598). -/
theorem exists_coordinate_representative (b : BallReadingContext S)
    {F : Filling H X o c} (hprod : b.HasProductCollars F)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) {K : Set E4} (hK : IsCompact K)
    (hKB : K ⊆ ball 0 1) (hΛ : ∀ t z, z ∉ K → Λ (t, z) = z)
    (hprotect : Disjoint (closure (b.collars : Set X)) (b.chart.val '' K))
    (htubes : ∀ P ∈ b.productPatches, Disjoint (b.chart.val '' P.tube) (b.chart.val '' K))
    : ∃ G, RelativeBallIsotopic b.chart.val b.collars F G ∧ b.HasProductCollars G ∧
      Λ.final '' (closedBall 0 1 ∩ b.chart.val ⁻¹' F.surface.carrier) =
        closedBall 0 1 ∩ b.chart.val ⁻¹' G.surface.carrier := by
  obtain ⟨Φ, hmatch, hfix⟩ := exists_readingChart_motion b.chart.property Λ hK hKB hΛ
  have hprotected {x : X} (hx : x ∈ closure (b.collars : Set X)) :
      x ∉ b.chart.val '' K := fun h => Set.disjoint_left.mp hprotect hx h
  have hfixed {x : X} (hx : x ∉ b.chart.val '' K) := (Φ.final_apply x).trans (hfix 1 x hx)
  have hprod' : b.HasProductCollars (move F Φ) :=
    ⟨fun z hz hC hF => hprod.1 z hz hC
      ((move_agrees_at_fixed_point F Φ (hfixed (hprotected hC))).1.mp hF),
      fun P hP z hz =>
        let ⟨hc, hf⟩ := move_agrees_at_fixed_point F Φ
          (hfixed (fun h => Set.disjoint_left.mp (htubes P hP) ⟨z, hz, rfl⟩ h))
        ⟨hc.trans (hprod.2 P hP z hz).1, hf.trans (hprod.2 P hP z hz).2⟩⟩
  have hcore := readingChart_move_carrier F Λ Φ
    (fun t z hz => hΛ t z (fun h => hz (ball_subset_closedBall (hKB h))))
    (fun z hz => by simpa only [Diffeotopy.final_apply] using hmatch 1 z hz)
  exact ⟨move F Φ,
    ⟨Φ, Equiv.refl _, realizesMotion_move F Φ,
      fun t x hx => hfix t x (fun h => hx (image_mono hKB h)),
      fun t x hx => hfix t x (hprotected (subset_closure hx))⟩,
    hprod', hcore⟩

/-- A coordinate normalization with an ordinary terminal slice gives an
admission of the original endpoint. The perturbation is supported away from
all padded product tubes and the closed protected collar. The representative
is the actual image filling, with the same dependent tags (F l.587–601). -/
theorem admissible_of_coordinate_normalization (b : BallReadingContext S)
    {F : Filling H X o c} (hcompat : b.compatible F) (hprod : b.HasProductCollars F)
    (Λ : Diffeotopy (𝓡 4) ∞ E4) {K : Set E4} (hK : IsCompact K)
    (hKB : K ⊆ ball 0 1) (hΛ : ∀ t z, z ∉ K → Λ (t, z) = z)
    (hprotect : Disjoint (closure (b.collars : Set X)) (b.chart.val '' K))
    (htubes : ∀ P ∈ b.productPatches, Disjoint (b.chart.val '' P.tube) (b.chart.val '' K))
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] (A : FlagFamily M)
    (hcarrier : A.embed 0 '' A.core = ballFlagCoordinates ''
      (Λ.final '' (closedBall 0 1 ∩ b.chart.val ⁻¹' F.surface.carrier)))
    (hregular : RegularFlagSlice A 0) : b.admissible F := by
  obtain ⟨G, motion, prod, hcore⟩ :=
    b.exists_coordinate_representative hprod Λ hK hKB hΛ hprotect htubes
  let g : OrdinaryBallSlice b.chart.val G :=
    { Source := M
      family := A
      time := 0
      time_mem := ⟨le_rfl, zero_le_one⟩
      carrier := hcarrier.trans (congrArg (ballFlagCoordinates '' ·) hcore)
      regular := hregular
      nonexceptional := fun q heq => (ne_of_gt q.active.1) heq }
  exact ⟨hcompat, hprod, G, motion, prod, ⟨g⟩⟩

end BallReadingContext

end ExoticS4.Movie
