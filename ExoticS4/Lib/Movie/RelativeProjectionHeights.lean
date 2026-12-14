module

public import ExoticS4.Lib.Movie.DistinctHeightRealization
public import ExoticS4.Lib.Movie.FlagAdaptedSource
import TauCeti.Geometry.Manifold.Immersion.Family

/-! # Relative separation of branch heights -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti
open scoped ContDiff Manifold Topology NNReal

local notation "E" => FlagSourcePlane
local notation "V" => FlagAmbientSpace
local notation "W" => FlagProjectionSpace
local notation "I" => 𝓘(ℝ, FlagSourcePlane)
local notation "J" => 𝓘(ℝ, FlagAmbientSpace)
local notation "Q" => 𝓘(ℝ, FlagProjectionSpace)

private def height : V →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ W ℝ))

private def vertical : V := ((0, (0, 1)), 0)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold I ∞ M]

/-- Translate the finite projection branches independently in movie height.
The deformation is constant near each branch, fixes the protected exterior,
and preserves both the branch locus on the compact projection band and the
critical locus on the compact surface. Branch heights avoid any prescribed
finite set, in particular the original Morse heights (F l.587–605). -/
theorem exists_relativeDistinctBranchHeights {e : M → V}
    (he : Manifold.IsSmoothEmbedding I J ∞ e) {A C : Set M}
    (hA : IsCompact A) (hC : IsCompact C) {U : Set V} (hU : IsOpen U)
    (hProtect : ∀ x ∈ criticalPoints I (fun y => (e y).1.2.2) ∩ A, e x ∉ U)
    (hFinite : {x ∈ C | ¬ Injective (mfderiv I Q (fun y => (e y).1) x)}.Finite)
    (hBranch : ∀ x ∈ C, ¬ Injective (mfderiv I Q (fun y => (e y).1) x) → e x ∈ U)
    {cuts : Set ℝ} (hcuts : cuts.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : Diffeotopy J ∞ V) (K : Set V), IsCompact K ∧ K ⊆ U ∧
      (∀ t z, z ∉ K → Φ (t, z) = z) ∧
      (∀ z, |(Φ.final z).1.2.2 - z.1.2.2| < ε) ∧
      let g := Φ.final ∘ e
      let B := {x ∈ C | ¬ Injective (mfderiv I Q (fun y => (e y).1) x)}
      let H := fun x => (g x).1.2.2
      criticalPoints I H ∩ A = criticalPoints I (fun x => (e x).1.2.2) ∩ A ∧
      {x ∈ C | ¬ Injective (mfderiv I Q (fun y => (g y).1) x)} = B ∧
      InjOn H B ∧ (∀ x ∈ B, H x ∉ cuts) ∧
      ∀ x ∈ B, ∃ v : ℝ, g =ᶠ[𝓝 x] fun y => e y + (((0, (0, v)), 0) : V) := by
  classical
  let B := {x ∈ C | ¬ Injective (mfderiv I Q (fun y => (e y).1) x)}
  let T := e '' B
  let H := height ∘ e
  let π := ContinuousLinearMap.fst ℝ W ℝ
  have hT : T.Finite := hFinite.image e
  let := hFinite.fintype
  let := hT.fintype
  let := hcuts.fintype
  let := he.isEmbedding.t2Space
  obtain ⟨n, hn⟩ := Countable.exists_injective_nat T
  let w (z : T) := (n z : ℝ) + 1
  have hw : Injective w := fun p q h => hn (Nat.cast_inj.mp (add_right_cancel h))
  have hw₀ (p : T) : w p ≠ 0 := ne_of_gt (by positivity)
  let j (p : B) : T := ⟨e p.val, mem_image_of_mem e p.property⟩
  have hj : Injective j := fun p q hpq =>
    Subtype.ext (he.isEmbedding.injective (congrArg Subtype.val hpq))
  obtain ⟨β, hβ, hβc, hβU, hβgerm⟩ :=
    exists_supportedFiniteGerms hT hU (image_subset_iff.mpr fun x hx => hBranch x hx.1 hx.2) w
  let b := β ∘ e
  have hb : ContMDiff I 𝓘(ℝ) ∞ b := hβ.contMDiff.comp he.contMDiff
  have hconst (x : M) (hx : x ∈ criticalPoints I H ∩ A) : b =ᶠ[𝓝 x] (fun _ => 0) :=
    (notMem_tsupport_iff_eventuallyEq.mp (fun h => hProtect x hx (hβU h))).comp_tendsto
      (he.isEmbedding.continuous.tendsto x)
  have hCrit := eventually_criticalPoints_inter_eq_add_smul
    (height.contDiff.contMDiff.comp he.contMDiff) hb hA fun x hx => ⟨0, hconst x hx⟩
  let O : Set M := ⋃ c : ℝ, {x | b =ᶠ[𝓝 x] (fun _ => c)}
  have hO : IsOpen O := isOpen_iUnion fun _ => isOpen_setOfPred_eventually_nhds
  have hBgerm (p : B) : b =ᶠ[𝓝 p.val] (fun _ => w (j p)) :=
    (hβgerm (j p)).comp_tendsto (he.isEmbedding.continuous.tendsto p.val)
  have hBO : B ⊆ O := fun x hx => mem_iUnion.mpr ⟨w (j ⟨x, hx⟩), hBgerm ⟨x, hx⟩⟩
  let F (t : ℝ) (x : M) := e x + (t * b x) • vertical
  have hF : ContMDiff ((𝓘(ℝ)).prod I) J ∞ (uncurry F) :=
    (he.contMDiff.comp contMDiff_snd).add
      ((contMDiff_fst.mul (hb.comp contMDiff_snd)).smul contMDiff_const)
  have hF₀ : F 0 = e := by
    funext x
    simp [F]
  have hReg : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ C \ O,
      Injective (mfderiv I Q (π ∘ F t) x) :=
    eventually_forall_injective_mfderiv_of_isCompact
      (fun _ _ => (π.contDiff.contMDiff.comp hF).contMDiffAt)
      (by simp : 1 ≤ (∞ : ℕ∞ω)) (hC.diff hO) (fun x hx => by
        rw [hF₀]
        by_contra h
        exact hx.2 (hBO ⟨hx.1, h⟩))
  have hRank (t : ℝ) (x : M) (hx : x ∈ O) :
      mfderiv I Q (π ∘ F t) x = mfderiv I Q (π ∘ e) x := by
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx
    have hGerm : π ∘ F t =ᶠ[𝓝 x] fun y => π (e y) + π ((t * c) • vertical) :=
      hc.mono fun y hy => by simp only [comp_apply, F, map_add, hy]
    ext u
    exact (mvfderiv_apply_eq_mfderiv_apply (π ∘ F t) x u).symm.trans
      ((DFunLike.congr_fun (hGerm.mvfderiv_eq.trans
        (mvfderiv_add_const (π ∘ e) (π ((t * c) • vertical)) x)) u).trans
        (mvfderiv_apply_eq_mfderiv_apply (π ∘ e) x u))
  let L : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight vertical
  obtain ⟨k, hk⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hβc hβ (by simp)
  obtain ⟨R, hR⟩ := (hβc.isCompact_range hβ.continuous).isBounded.exists_norm_le
  have hSmall : ∀ᶠ t : ℝ in 𝓝 0, ‖L‖₊ * (‖t‖₊ * k) < 1 :=
    (((continuous_nnNorm.mul_const k).const_mul ‖L‖₊).continuousAt.eventually
      (gt_mem_nhds (by simp)))
  have hSize : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖ * R < ε :=
    (continuous_norm.mul_const R).continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨t, ⟨htCrit, htReg, htSmall, htSize⟩, htInj, htCuts⟩ :=
    exists_near_separated_affine (fun p : B => H p.val) (fun p => w (j p)) (hw.comp hj)
      (fun p => hw₀ (j p)) (fun c : cuts => c.val) (hCrit.and (hReg.and (hSmall.and hSize)))
  let u (z : V) := (t * β z) • vertical
  have hu : ContDiff ℝ ∞ u := (contDiff_const.mul hβ).smul contDiff_const
  have hLip : LipschitzWith (‖L‖₊ * (‖t‖₊ * k)) u := by
    simpa only [u, L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      comp_def, smul_eq_mul] using L.lipschitzWith.comp ((lipschitzWith_smul t).comp hk)
  obtain ⟨Φ, hΦ⟩ := exists_displacementDiffeotopy hu hLip htSmall
  have hFinal (z : V) : Φ.final z = z + u z := by
    rw [Diffeotopy.final_apply, hΦ, Set.Icc.coe_one, Real.smoothTransition.one, one_smul]
  have hg : Φ.final ∘ e = F t := funext fun x => hFinal (e x)
  have hHeight (z : V) : (Φ.final z).1.2.2 = z.1.2.2 + t * β z := by
    rw [hFinal]
    change _ + (t * β z) * 1 = _
    rw [mul_one]
  have hH : (fun x => (Φ.final (e x)).1.2.2) = H + t • b := funext fun x => hHeight (e x)
  have hValue (p : B) : (Φ.final (e p.val)).1.2.2 = H p.val + t * w (j p) :=
    (hHeight (e p.val)).trans (congrArg (fun r => H p.val + t * r) (hBgerm p).eq_of_nhds)
  refine ⟨Φ, tsupport β, hβc.isCompact, hβU, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s z hz
    simp only [hΦ, u, image_eq_zero_of_notMem_tsupport hz, mul_zero, zero_smul, smul_zero,
      add_zero]
  · intro z
    rw [hHeight, add_sub_cancel_left, ← Real.norm_eq_abs, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hR (β z) (mem_range_self z)) (norm_nonneg t)).trans_lt htSize
  · exact hH.symm ▸ htCrit
  · rw [hg]
    apply Set.ext
    intro x
    by_cases hx : x ∈ C
    · by_cases ho : x ∈ O
      · exact and_congr_right fun _ =>
          not_congr (Iff.of_eq (congrArg (fun D : E →L[ℝ] W => Injective D) (hRank t x ho)))
      · exact iff_of_false (fun h => h.2 (htReg x ⟨hx, ho⟩)) (fun h => ho (hBO h))
    · simp only [mem_ofPred_eq, hx, false_and]
  · intro x hx y hy hxy
    exact congrArg Subtype.val (htInj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
      ((hValue ⟨x, hx⟩).symm.trans (hxy.trans (hValue ⟨y, hy⟩))))
  · intro x hx hxc
    exact htCuts ⟨x, hx⟩ ⟨_, hxc⟩ (hValue ⟨x, hx⟩).symm
  · intro x hx
    refine ⟨t * w (j ⟨x, hx⟩), (hBgerm ⟨x, hx⟩).mono fun y hy => ?_⟩
    change Φ.final (e y) = _
    rw [hFinal]
    change e y + (t * b y) • vertical = _
    rw [hy]
    simp [vertical]

end ExoticS4.Movie
