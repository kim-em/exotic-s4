module

public import ExoticS4.Lib.Movie.EndpointWhitney
public import ExoticS4.Lib.Movie.RelativeOrdinaryNormalization
public import ExoticS4.Lib.Movie.FlagAtlasTransversality
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Straightening and freezing both Whitney ends

F l.587–601. One spatial diffeotopy can normalize both endpoint projections,
fixing the prescribed exterior at every intermediate time. The cutoff is
flat at its zero set, so protected jets survive even at the frontier.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Function Filter Set MeasureTheory TauCeti ContinuousLinearMap
open scoped Manifold ContDiff Topology NNReal

local notation "V" => FlagSourcePlane
local notation "A" => FlagAmbientSpace
local notation "C" => (V × V)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]

/-- Fixed-time raw Whitney condition to impose on the chosen representative
before freezing a slice (F l.587–601). -/
def FlagFamily.WhitneyEnd (F : FlagFamily M) (s : ℝ) : Prop :=
  ∀ p ∈ F.core, F.IsBranch s p → ¬ F.IsHeightCritical s p → F.IsTransverseHeightBranch s p

/-- Freezing the normalized slice preserves its raw Whitney test in every
subsequent continuation (F l.587–601). -/
theorem FlagFamily.WhitneyEnd.of_frozen {F G : FlagFamily M} {s t : ℝ} (h : F.WhitneyEnd s)
    (eqn : G.embed t = F.embed s) (core : G.core ⊆ F.core) : G.WhitneyEnd t := by
  have pr : G.projection t = F.projection s := congrArg (fun f p => (f p).1) eqn
  have ht : G.height t = F.height s := congrArg (fun f p => (f p).2.2) pr
  have minors (p : M) : G.heightProjectionMinors t p = F.heightProjectionMinors s p := by
    funext w
    simp only [FlagFamily.heightProjectionMinors, pr]
  intro p hp branch height
  have br := congrArg (fun f : M → FlagProjectionSpace =>
    ¬Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, FlagProjectionSpace) f p)) pr
  have cr := congrArg (fun f : M → ℝ => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f p = 0) ht
  simpa only [FlagFamily.IsTransverseHeightBranch, minors] using
    h p (core hp) (br.mp branch) (fun hc => height (cr.mpr hc))

namespace EndpointWhitney

private def planeInclusion : V →L[ℝ] A :=
  ((fst ℝ ℝ ℝ).prod ((snd ℝ ℝ ℝ).prod 0)).prod 0

private def displacement (b : E4 → ℝ) (y : E4) : C →L[ℝ] E4 :=
  let plane := ballFlagEquiv.symm.toContinuousLinearMap.comp planeInclusion
  b y • plane.comp (fst ℝ V V) + (b y * (ballFlagEquiv y).2) • plane.comp (snd ℝ V V)

private theorem smooth_displacement {b : E4 → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (displacement b) :=
  (hb.smul contDiff_const).add ((hb.mul ballFlagEquiv.contDiff.snd).smul contDiff_const)

private theorem straighten_eq (b : E4 → ℝ) (c : C) (y : E4) :
    ballFlagEquiv (y + displacement b y c) =
      straighten (b ∘ ballFlagEquiv.symm) c (ballFlagEquiv y) := by
  simp [displacement, straighten, planeInclusion, map_add, map_smul,
    -ballFlagEquiv_apply, Prod.ext_iff]

private theorem jet_straighten {b : A → ℝ} (hb : ContDiff ℝ ∞ b) {n : ℕ} {y : A}
    (flat : SameJetAt ℝ n y b (fun _ => 0)) (c : C) :
    SameJetAt ℝ n y (straighten b c) id :=
  let f (z : A × ℝ) := straighten (fun _ => z.2) c z.1
  have smooth : ContDiff ℝ n f := by dsimp only [f, straighten]; fun_prop
  have jet := flat.coordChange (h := id) (a := f) (hb.of_le (by simp)).contDiffAt contDiffAt_const
    contDiffAt_id smooth.contDiffAt
  jet.congr (.refl _ _) (.of_forall fun z => straighten_of_zero (b := fun _ => 0) (y := z) rfl c)

private def raw (D : V →L[ℝ] FlagProjectionSpace) : V :=
  let a := D (1, 0)
  let b := D (0, 1)
  (a.2.2 * b.1 - b.2.2 * a.1, a.2.2 * b.2.1 - b.2.2 * a.2.1)

private theorem smooth_raw : ContDiff ℝ ∞ raw := by fun_prop [raw]

private theorem frozen_projection {F B : FlagFamily M} {s t : ℝ} {p : M} {b : A → ℝ}
    (hb : ContDiff ℝ ∞ b) (c : C) (agree : B.embed t = straighten b c ∘ F.embed s)
    (flat : SameJetAt ℝ 2 (F.embed s p) b (fun _ => 0)) :
    (B.IsBranch t p ↔ F.IsBranch s p) ∧
    (B.IsTransverseHeightBranch t p ↔ F.IsTransverseHeightBranch s p) := by
  let chart := chartAt V p
  let x := chart p
  let f := F.embed s ∘ chart.symm
  let g := B.embed t ∘ chart.symm
  have hx : f x = F.embed s p := congrArg (F.embed s) (chart.left_inv (mem_chart_source _ _))
  have smooth (D : FlagFamily M) (r : ℝ) : ContDiffAt ℝ ∞ (D.embed r ∘ chart.symm) x :=
    (D.smooth.contMDiffAt.comp p
      (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt_comp_chartAt_symm
  have sf := (smooth F s).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have sg := (smooth B t).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have sb : ContDiff ℝ 2 b := hb.of_le (by simp)
  have sm : ContDiff ℝ 2 (straighten b c) := by unfold straighten; fun_prop
  have jet : SameJetAt ℝ 2 x g f :=
    have e : g = straighten b c ∘ f := congrArg (· ∘ chart.symm) agree
    e.symm ▸ ((SameJetAt.refl f x).comp (hx.symm ▸ jet_straighten hb flat c) sf sf
      sm.contDiffAt contDiffAt_id : SameJetAt ℝ 2 x (straighten b c ∘ f) f)
  have jp := jet.fst sg sf
  have jd := jp.fderiv
  have same := jd.comp (SameJetAt.refl raw _) (sg.fst.fderiv_right (by norm_num))
    (sf.fst.fderiv_right (by norm_num)) (smooth_raw.of_le (by simp)).contDiffAt
      (smooth_raw.of_le (by simp)).contDiffAt
  have physical : fderiv ℝ (B.heightProjectionMinors t p) x =
      fderiv ℝ (F.heightProjectionMinors s p) x := same.fderiv_eq le_rfl
  have first : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, FlagProjectionSpace) (B.projection t) p : V →L[ℝ] _) =
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, FlagProjectionSpace) (F.projection s) p : V →L[ℝ] _) :=
    (fderiv_comp_chartAt_symm (𝕜 := ℝ) (E := V) (g := B.projection t) (z := p)).symm.trans
      ((jp.fderiv_eq (by decide)).trans (fderiv_comp_chartAt_symm (g := F.projection s)))
  exact ⟨iff_of_eq (congrArg (fun D : V →L[ℝ] FlagProjectionSpace => ¬Injective D) first),
    iff_of_eq (congrArg (fun D : V →L[ℝ] V => Surjective D) physical)⟩

variable [IsManifold 𝓘(ℝ, V) ∞ M]

/-- One arbitrarily small, smooth, ambient motion in the reading coordinates
makes both physical endpoint projections pass the fixed-time Whitney test.
Outside the active open set only the existing endpoint jets can be used.
The whole motion fixes that exterior, including the frontier (F l.587–601). -/
theorem exists_relative_whitney_ends (F : FlagFamily M) {W : Set E4} (ho : IsOpen W)
    (hc : IsCompact (closure W)) {ε : ℝ} (hε : 0 < ε)
    (frozen : ∀ s ∈ ({0, 1} : Set ℝ), ∀ p ∈ F.core, ballFlagEquiv.symm (F.embed s p) ∉ W →
      F.IsBranch s p → ¬F.IsHeightCritical s p → F.IsTransverseHeightBranch s p) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ E4,
      (∀ t, ∀ y ∉ W, Φ (t, y) = y) ∧
      (∀ i ≤ 5, ∀ y, ‖iteratedFDeriv ℝ i (fun z => Φ.final z - z) y‖ < ε) ∧
      ∀ s ∈ ({0, 1} : Set ℝ), (F.transportReading Φ.final).WhitneyEnd s := by
  obtain ⟨b, support, smooth, flat⟩ := exists_flat_flag_cutoff ho
  let e := ballFlagEquiv
  let cut := b ∘ e.symm
  have sc : ContDiff ℝ ∞ cut := smooth.comp e.symm.contDiff
  have vanish (y : E4) (hz : b y = 0) : displacement b y = 0 :=
    ContinuousLinearMap.ext fun c => by simp [displacement, hz]
  have hs : tsupport (displacement b) ⊆ closure W :=
    closure_mono (support ▸ fun y hy hz => hy (vanish y hz))
  have small := eventually_small_spatial_displacement 5 (smooth_displacement smooth)
    (hc.of_isClosed_subset isClosed_closure hs) hε
  let tests := fun c : C => ∀ s ∈ ({0, 1} : Set ℝ), ∀ (B : FlagFamily M) (t : ℝ),
    B.embed t = straighten cut c ∘ F.embed s → ∀ p ∈ F.core, cut (F.embed s p) ≠ 0 →
      B.IsBranch t p → ¬B.IsHeightCritical t p → B.IsTransverseHeightBranch t p
  have ae : ∀ᵐ c : C ∂Measure.addHaar, tests c :=
    ((ae_transverse_endpoint F 0 sc).and (ae_transverse_endpoint F 1 sc)).mono
      fun _ ⟨h₀, h₁⟩ s hs => (Set.mem_insert_iff.mp hs).elim (fun h => h ▸ h₀)
        (fun h => (Set.mem_singleton_iff.mp h) ▸ h₁)
  have dense : Dense {c | tests c} := Measure.dense_of_ae ae
  obtain ⟨c, ⟨bound, L, lip, hL⟩, good⟩ :=
    (small.and_frequently (mem_closure_iff_frequently.mp (dense 0))).exists
  let u := fun y => displacement b y c
  have su : ContDiff ℝ ∞ u := (smooth_displacement smooth).clm_apply contDiff_const
  let Φ := smallDisplacementMotion su lip hL
  let B := F.transportReading Φ.final
  have eqn (s : ℝ) : B.embed s = straighten cut c ∘ F.embed s := funext fun p => by
    change e (Φ.final (e.symm (F.embed s p))) = straighten cut c (F.embed s p)
    rw [smallDisplacementMotion_final]
    exact (straighten_eq b c _).trans (congrArg (straighten cut c) (e.apply_symm_apply _))
  refine ⟨Φ, fun t y hy => smallDisplacementMotion_fix su lip hL
    (show u y = 0 from by simp [u, vanish y (notMem_support.mp (support.symm ▸ hy))]) t, ?_, ?_⟩
  · have eq : (fun z => Φ.final z - z) = u := funext fun z => by
      simp [Φ]
    exact eq.symm ▸ bound
  · intro s htime p hp branch height
    by_cases active : e.symm (F.embed s p) ∈ W
    · exact good s htime B s (eqn s) p hp
        (show b (e.symm (F.embed s p)) ≠ 0 from mem_support.mp (support.symm ▸ active))
        branch height
    · have hj : SameJetAt ℝ 2 (F.embed s p) cut (fun _ => 0) :=
        (SameJetAt.refl e.symm _).comp (flat _ active 2) e.symm.contDiff.contDiffAt
          e.symm.contDiff.contDiffAt (smooth.of_le (by simp)).contDiffAt contDiffAt_const
      have ⟨br, rank⟩ := frozen_projection sc c (eqn s) hj
      have he : B.height s = F.height s := funext fun q =>
        (congrArg (fun y : A => y.1.2.2) (congrFun (eqn s) q)).trans rfl
      have crit := congrArg (fun f : M → ℝ => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) f p = 0) he
      exact rank.mpr (frozen s htime p hp active (br.mp branch) (fun h => height (crit.mpr h)))

end EndpointWhitney
end ExoticS4.Movie
