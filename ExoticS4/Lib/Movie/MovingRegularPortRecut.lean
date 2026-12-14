module

public import ExoticS4.Lib.Movie.SmoothExteriorRecutDescent
public import ExoticS4.Lib.Movie.MovingTraceRecut
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Recuts of a framed band translated in the projection depth

The original pole, projected strands, and vertex squares remain fixed. The ambient
motion translates a neighbourhood of the spatial link in depth, with product
collars at the two ends. See F l.596–605, 692–700, 1272–1283.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings

open CategoryTheory Set Filter Gl2.Tangle TauCeti
open scoped ContDiff Manifold Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace DepthTranslation

/-- A smooth time cutoff with collars at heights zero and one (F l.587–598). -/
def bump : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Translate in the third pole coordinate during the middle of the band
(F l.587–598). -/
def displacement (t : ℝ) : E3 := bump t • EuclideanSpace.single 2 1

private theorem bump_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) : bump t = 0 :=
  bump.zero_of_le_dist (by rcases h with h | h <;> dsimp [bump] <;> rw [Real.dist_eq] <;>
    (first | rw [abs_of_nonpos (by linarith)] | rw [abs_of_nonneg (by linarith)]) <;> linarith)

private theorem displacement_zero {t : ℝ} (h : t ≤ 1 / 4 ∨ 3 / 4 ≤ t) :
    displacement t = 0 := by simp only [displacement, bump_zero h, zero_smul]

/-- The transported defining map is obtained by translating the original full
normal equation, including its values off the link (F l.596–598, 1276–1279). -/
def trace (L : FramedLink) (p : LinkPole L) : SurfaceData (SlabSpace E3) :=
  ⟨{z | z.2 - displacement z.1 ∈ range (point L p)},
    fun z => normalEquation L p (z.2 - displacement z.1)⟩

/-- Each physical sheet projects to its original labelled point, at every
height of the movie (F l.582–586, 1272–1283). -/
theorem projectedPoint_add (L : FramedLink) (p : LinkPole L) (t : ℝ) (x : Parameter L) :
    plane (point L p x + displacement t) = projectedPoint L p x := by
  simp [projectedPoint, plane, displacement, EuclideanSpace.proj, EuclideanSpace.single]

/-- A common depth translation preserves the physical over and under order
at every double point (F l.1272–1283). -/
theorem depth_lt_add (L : FramedLink) (p : LinkPole L) (t : ℝ) (x y : Parameter L) :
    height (point L p x + displacement t) < height (point L p y + displacement t) ↔
      height (point L p x) < height (point L p y) := by
  simp only [map_add, add_lt_add_iff_right]

/-- At every moving point the two ordered normal covectors, as linear maps in
the same pole coordinates, agree with the original ones (F l.1276–1279). -/
theorem normal_fderiv (L : FramedLink) (p : LinkPole L) (t : ℝ) (z : E3) :
    fderiv ℝ (sectionAt (trace L p) t).f (z + displacement t) =
      fderiv ℝ (normalEquation L p) z := by
  simpa [sectionAt, trace, sub_eq_add_neg] using
    (fderiv_comp_add_right (f := normalEquation L p) (x := z + displacement t) (-displacement t))

/-- The actual labelled spatial section moves in depth at the middle level
(F l.587–598). -/
theorem point_add_ne (L : FramedLink) (p : LinkPole L) (x : Parameter L) :
    point L p x + displacement (1 / 2) ≠ point L p x := by
  intro h
  have hb : bump (1 / 2) = 1 := bump.one_of_mem_closedBall (by norm_num [bump])
  have he := congrArg height h
  have hd : height (displacement (1 / 2)) = 1 := by
    simp only [displacement, hb, one_smul]
    simp [height, EuclideanSpace.proj, EuclideanSpace.single]
  rw [map_add, hd] at he
  linarith

private def addDiffeomorph (v : E3) : E3 ≃ₘ^∞⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3 where
  toEquiv := Equiv.addRight v
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff

private theorem compact_range_point (L : FramedLink) (p : LinkPole L) :
    IsCompact (range (point L p)) := by
  rw [show range (point L p) =
      ⋃ i : Fin (SphericalLinkCircles.count L), range (fun z => point L p ⟨i, z⟩) by
    ext y
    simp only [mem_range, mem_iUnion]
    exact ⟨fun ⟨⟨i, z⟩, h⟩ => ⟨i, z, h⟩, fun ⟨i, z, h⟩ => ⟨⟨i, z⟩, h⟩⟩]
  exact isCompact_iUnion fun i =>
    isCompact_range (isSmoothEmbedding_component L p i).contMDiff.continuous

/-- A compactly supported spatial transport agrees with the depth translation on
an open neighbourhood of the entire link at every time. This comparison includes
the two fixed ends (F l.587–598, 692–700). -/
theorem exists_spatialTransport (L : FramedLink) (p : LinkPole L) :
    ∃ P : SpatialTransport E3 0 (∅ : Set E3),
      ∃ U : Set E3, IsOpen U ∧ range (point L p) ⊆ U ∧
        ∀ t, ∀ z ∈ U, P.motion t z = z + displacement t := by
  obtain ⟨r, hr⟩ := (compact_range_point L p).isBounded.subset_closedBall 0
  let G : ℝ × E3 → E3 := fun z => z.2 + displacement z.1
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E3)) 𝓘(ℝ, E3) ∞ G :=
    contMDiff_snd.add (by
      unfold displacement
      exact (bump.contDiff.contMDiff.comp contMDiff_fst).smul contMDiff_const)
  have hs (t : ℝ) : Manifold.IsSmoothEmbedding 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞
      (fun x => G (t, x)) :=
    ⟨(addDiffeomorph (displacement t)).isImmersion,
      (Homeomorph.addRight (displacement t)).isEmbedding⟩
  obtain ⟨P, hP⟩ := exists_exactSpatialTransport hG hs
    (isCompact_closedBall (0 : E3) (r + 1))
    (c := 1 / 4) (d := 3 / 4)
    (fun t ht z _ => by simp only [G, displacement_zero (Or.inl ht), displacement_zero (Or.inl le_rfl), add_zero])
    (fun t ht z _ => by simp only [G, displacement_zero (Or.inr ht), displacement_zero (Or.inr le_rfl), add_zero])
    (by norm_num) (C := ∅) isClosed_empty (by simp) 0
  refine ⟨P, Metric.ball 0 (r + 1), Metric.isOpen_ball, ?_, ?_⟩
  · exact hr.trans (Metric.closedBall_subset_ball (by linarith))
  · intro t z hz
    simpa [G, displacement_zero (Or.inl (show (0 : ℝ) ≤ 1 / 4 by norm_num))] using
      hP t z (Metric.ball_subset_closedBall hz)

/-- The compactly supported motion and the explicit depth translation give
the same full ordered defining germ. The agreement holds at every closed
subband, including its end levels (F l.596–598, 692–700). -/
theorem exists_movingTrace (L : FramedLink) (p : LinkPole L) :
    ∃ P : SpatialTransport E3 0 (∅ : Set E3),
      (trace L p).SameGerm (P.movingTrace ⟨range (point L p), normalEquation L p⟩) := by
  obtain ⟨P, U, hU, hlink, hP⟩ := exists_spatialTransport L p
  have hinv (t : ℝ) (z : E3) (hz : z - displacement t ∈ U) :
      (P.motion t).symm z = z - displacement t :=
    (P.motion t).symm_apply_eq.mpr (((hP t _ hz).trans (sub_add_cancel _ _)).symm)
  refine ⟨P, ⟨?_, ?_⟩⟩
  · ext z
    change z.2 - displacement z.1 ∈ range (point L p) ↔
      (P.motion z.1).symm z.2 ∈ range (point L p)
    refine ⟨fun hz => (hinv z.1 z.2 (hlink hz)).symm ▸ hz, fun hz => ?_⟩
    have h := ((P.motion z.1).apply_symm_apply z.2).symm.trans (hP z.1 _ (hlink hz))
    exact (sub_eq_iff_eq_add.mpr h).symm ▸ hz
  · have hcont : Continuous (fun z : SlabSpace E3 => z.2 - displacement z.1) :=
      continuous_snd.sub (((bump.contDiff (n := ⊤)).continuous.comp continuous_fst).smul continuous_const)
    have hnear : ∀ᶠ z in 𝓝ˢ (trace L p).carrier, z.2 - displacement z.1 ∈ U :=
      (hU.preimage hcont).mem_nhdsSet.mpr
      (show (trace L p).carrier ⊆ (fun z => z.2 - displacement z.1) ⁻¹' U from
        fun _ hz => hlink hz)
    exact hnear.mono fun z hz => congrArg (normalEquation L p) (hinv z.1 z.2 hz).symm

end DepthTranslation

end ExoticS4.Movie.SmoothSphericalCrossings
