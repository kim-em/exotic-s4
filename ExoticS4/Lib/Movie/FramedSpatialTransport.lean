/-
Thickening-first framed spatial isotopy extension (F l.587–598).
-/
module

public import ExoticS4.Lib.Movie.ParameterizedFramedTube
public import ExoticS4.Lib.Movie.TubeClock
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Immersion.Differential

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter TauCeti
open scoped Manifold ContDiff Topology

variable {E H B F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [TopologicalSpace.PseudoMetrizableSpace B] [CompactSpace B] [Nonempty B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- F l.587–598: extend an actual-height embedded family by thickening with its
ORIGINAL defining map first. The constructed spatial motion retains the complete
normal germ near the CLOSED band. No spatial transport or thickening is an input. -/
theorem exists_framedSpatialTransport {q : ℝ × B → V} {N : ℝ × V → F}
    {S : TopologicalSpace.Opens ℝ} {l a b r : ℝ}
    (hla : l < a) (hab : a ≤ b) (hbr : b < r) (hS : Icc l r ⊆ S)
    (hq : Manifold.IsSmoothEmbedding (𝓘(ℝ, ℝ).prod I)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
      (fun p : S × B => (p.1, q (p.1, p.2))))
    {O : Set (S × V)} (hO : IsOpen O)
    (hqO : ∀ p : S × B, (p.1, q (p.1, p.2)) ∈ O)
    (hN : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞
      (fun p : S × V => N (p.1, p.2)) O)
    (hzero : ∀ p : S × B, N (p.1, q (p.1, p.2)) = 0)
    (hreg : ∀ p : S × B, IsRegularPoint (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, F)
      (fun z : S × V => N (z.1, z.2)) (p.1, q (p.1, p.2)))
    (hdim : Module.finrank ℝ E + Module.finrank ℝ F = Module.finrank ℝ V)
    {C : Set V} (hC : IsClosed C) (hOC : ∀ p ∈ O, p.2 ∉ C) :
    ∃ P : SpatialTransport V a C,
      (∀ s ∈ Icc a b, ∀ x, P.motion s (q (a, x)) = q (s, x)) ∧
      ∀ᶠ p in 𝓝ˢ (Icc a b ×ˢ range (fun x => q (a, x))),
        N (p.1, P.motion p.1 p.2) = N (a, p.2) := by
  have : Nonempty S := ⟨⟨a, hS ⟨hla.le, hab.trans hbr.le⟩⟩⟩
  obtain ⟨W, hWO, Φ, htarget, hnormal, hcore⟩ :=
    exists_parameterFramedTubeOn hq hO hqO hN hzero hreg hdim
  obtain ⟨κ, hκwindow, hκrange, hκnear⟩ := SlabClock.exists_near_band_with_range hla hab hbr
  have hT : IsCompact (range (fun t : Icc l r => (⟨(t : ℝ), hS t.property⟩ : S))) :=
    isCompact_range (continuous_subtypeVal.subtype_mk _)
  obtain ⟨ε, hε, hdisc⟩ := exists_uniformNormalDisc
    (hT.prod (isCompact_univ : IsCompact (univ : Set B)))
    Φ.open_target (fun p _ => htarget p)
  let ρ : ℝ → S := fun t => ⟨κ.clock t, hS (hκrange t)⟩
  have hρ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ρ :=
    (TauCeti.ContMDiff.subtypeVal_comp_iff S ρ).mp κ.smooth.contMDiff
  let D : TopologicalSpace.Opens (B × F) :=
    ⟨{z | ‖z.2‖ < ε}, isOpen_lt continuous_snd.norm continuous_const⟩
  have hmem (t : ℝ) (z : D) : ((ρ t, z.val.1), z.val.2) ∈ Φ.target :=
    hdisc ⟨⟨⟨⟨κ.clock t, hκrange t⟩, rfl⟩, mem_univ _⟩,
      by simpa only [Metric.mem_closedBall, dist_zero_right] using z.property.le⟩
  let G : ℝ × D → V := fun p =>
    (Φ.symm ((ρ p.1, p.2.val.1), p.2.val.2) : S × V).2
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, F))) 𝓘(ℝ, V) ∞ G :=
    contMDiff_snd.comp (contMDiff_subtypeVal.comp
      (Φ.symm.contMDiffOn.comp_contMDiff
        (((hρ.comp contMDiff_fst).prodMk
          (contMDiff_fst.comp (contMDiff_subtypeVal.comp contMDiff_snd))).prodMk
            (contMDiff_snd.comp (contMDiff_subtypeVal.comp contMDiff_snd)))
        (fun p => hmem p.1 p.2)))
  have hslice (t : ℝ) : Manifold.IsSmoothEmbedding (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞
      (fun z : D => G (t, z)) := by
    have hι : Manifold.IsSmoothEmbedding (I.prod 𝓘(ℝ, F))
        ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, F)) ∞
        (fun z : B × F => ((ρ t, z.1), z.2)) :=
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
        |>.isSmoothEmbedding_of_leftInverse (by simp)
          ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd) (fun _ => rfl)
    have hιD := (hι.comp_subtypeVal D).codRestrict
      (⟨Φ.target, Φ.open_target⟩ : TopologicalSpace.Opens ((S × B) × F)) (hmem t)
    have hinv := Φ.toDiffeomorphSourceTarget.symm.isSmoothEmbedding_comp (by simp) hιD
    have hinvW := (isSmoothEmbedding_subtypeVal_comp_iff
      (U := (⟨Φ.source, Φ.open_source⟩ : TopologicalSpace.Opens W))).mpr hinv
    have hfull : Manifold.IsSmoothEmbedding (I.prod 𝓘(ℝ, F))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
        (fun z : D => (Φ.symm ((ρ t, z.val.1), z.val.2) : S × V)) := by
      simpa only [comp_def, PartialDiffeomorph.toDiffeomorphSourceTarget_symm_apply_coe] using
        (isSmoothEmbedding_subtypeVal_comp_iff (U := W)).mpr hinvW
    have heq : (fun z : D => (ρ t, G (t, z))) =
        (fun z : D => (Φ.symm ((ρ t, z.val.1), z.val.2) : S × V)) :=
      funext fun z => Prod.ext (hnormal _ (hmem t z)).1.symm rfl
    have hgraph : Manifold.IsSmoothEmbedding (I.prod 𝓘(ℝ, F))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞ (fun z : D => (ρ t, G (t, z))) := heq.symm ▸ hfull
    have hconst : Manifold.IsSmoothEmbedding 𝓘(ℝ, V) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) ∞
        (fun y : V => (ρ t, y)) :=
      (contMDiff_const.prodMk contMDiff_id).isSmoothEmbedding_of_leftInverse
        (by simp) contMDiff_snd (fun _ => rfl)
    exact ⟨hconst.isImmersion_of_isImmersion_comp (by simp) hgraph.isImmersion,
      hconst.isEmbedding.of_comp_iff.mp hgraph.isEmbedding⟩
  let A : Set D := {z | ‖z.val.2‖ ≤ ε / 2}
  have hsub : (univ : Set B) ×ˢ Metric.closedBall (0 : F) (ε / 2) ⊆
      range (Subtype.val : D → B × F) := fun z hz =>
    ⟨⟨z, (show ‖z.2‖ ≤ ε / 2 from by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hz.2).trans_lt
        (half_lt_self hε)⟩, rfl⟩
  have hA : IsCompact A := by
    convert (Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding (Subtype.val : D → B × F)).isInducing.isCompact_preimage'
        (isCompact_univ.prod (isCompact_closedBall (0 : F) (ε / 2))) hsub using 1
    ext z
    simp only [A, mem_ofPred_eq, mem_preimage, mem_prod, mem_univ, true_and,
      Metric.mem_closedBall, dist_zero_right]
  have hρout (t : ℝ) (ht : t ∉ Icc l r) : ρ t = ρ a :=
    Subtype.ext ((κ.outside t (fun h => ht (hκwindow h))).trans
      (κ.on_band a ⟨le_rfl, hab⟩).symm)
  have hGout (t : ℝ) (ht : t ∉ Icc l r) (z : D) : G (t, z) = G (a, z) :=
    congrArg (fun s : S => (Φ.symm ((s, z.val.1), z.val.2) : S × V).2) (hρout t ht)
  have havoid (t : ℝ) (z : D) : G (t, z) ∉ C :=
    hOC _ (hWO (Φ.symm ((ρ t, z.val.1), z.val.2)).property)
  have hNG (t : ℝ) (z : D) : N (κ.clock t, G (t, z)) = z.val.2 := by
    simpa only [(hnormal _ (hmem t z)).1] using (hnormal _ (hmem t z)).2
  obtain ⟨J, hJ, hband, hJκ⟩ := eventually_nhdsSet_iff_exists.mp hκnear
  let Z : Set D := {z | ‖z.val.2‖ < ε / 2}
  have hZ : Z ⊆ interior A :=
    (show IsOpen Z from isOpen_lt (continuous_snd.comp continuous_subtypeVal).norm
      continuous_const).subset_interior_iff.mpr (fun z hz =>
        (show ‖z.val.2‖ < ε / 2 from hz).le)
  obtain ⟨P, hP, hgerm⟩ := exists_exactFramedSpatialTransport hG hslice hA
    (c := l - 1) (d := r + 1)
    (fun t ht z _ => (hGout t (fun h => by linarith [h.1]) z).trans
      (hGout (l - 1) (fun h => by linarith [h.1]) z).symm)
    (fun t ht z _ => (hGout t (fun h => by linarith [h.2]) z).trans
      (hGout (r + 1) (fun h => by linarith [h.2]) z).symm)
    (by linarith) hC (fun t z _ => havoid t z)
    (by simpa only [Module.finrank_prod] using hdim) hJ hab hband
    (fun s hs z _ => by simpa only [hJκ s hs] using hNG s z) hZ
  let z₀ : B → D := fun x => ⟨(x, 0), (show ‖(0 : F)‖ < ε from by simpa only [norm_zero] using hε)⟩
  have hGzero (t : ℝ) (x : B) : G (t, z₀ x) = q (κ.clock t, x) :=
    congrArg Prod.snd (hcore (ρ t, x))
  have hz₀ (x : B) : z₀ x ∈ Z :=
    (show ‖(0 : F)‖ < ε / 2 from by simpa only [norm_zero] using half_pos hε)
  have hpaths (s : ℝ) (hs : s ∈ Icc a b) (x : B) :
      P.motion s (q (a, x)) = q (s, x) := by
    simpa only [hGzero, κ.on_band a ⟨le_rfl, hab⟩, κ.on_band s hs] using
      hP s (z₀ x) (interior_subset (hZ (hz₀ x)))
  have hsubCore : range (fun x => q (a, x)) ⊆ (fun z => G (a, z)) '' Z :=
    fun _ ⟨x, hx⟩ => ⟨z₀ x, hz₀ x, by
      simpa only [hGzero, κ.on_band a ⟨le_rfl, hab⟩] using hx⟩
  exact ⟨P, hpaths, hgerm.filter_mono (nhdsSet_mono (Set.prod_mono Subset.rfl hsubCore))⟩

end ExoticS4.Movie
