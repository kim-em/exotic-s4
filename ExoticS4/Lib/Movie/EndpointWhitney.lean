module

public import ExoticS4.Lib.Movie.RelativeFlagFamily
import ExoticS4.Lib.Movie.FlagAdaptedSource
public import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Relative Whitney tests before freezing an endpoint

F l.587–601. The two still coordinates can move independently while physical
height and omitted depth stay fixed. Use a cutoff times a constant and a cutoff
times depth. The constant term compensates for the derivative of the cutoff
on the transition region. All source charts use the same ambient coefficients.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.EndpointWhitney

open Function Filter Set MeasureTheory TauCeti ContinuousLinearMap
open scoped ContDiff Manifold Topology

local notation "V" => FlagSourcePlane
local notation "A" => FlagAmbientSpace
local notation "C" => (V × V)

/-- Ambient endpoint straightening in the two planar coordinates, leaving
height and depth fixed (F l.587–589). -/
def straighten (b : A → ℝ) (c : C) (y : A) : A :=
  let d := b y • c.1 + (b y * y.2) • c.2
  ((y.1.1 + d.1, y.1.2.1 + d.2, y.1.2.2), y.2)

/-- The entire straightening fixes the zero set of its cutoff (F l.589–598). -/
theorem straighten_of_zero {b : A → ℝ} {y : A} (h : b y = 0) (c : C) :
    straighten b c y = y := by simp [straighten, h]

private def wedge (h f : V → ℝ) (x : V) : ℝ :=
  fderiv ℝ h x (1, 0) * fderiv ℝ f x (0, 1) -
    fderiv ℝ h x (0, 1) * fderiv ℝ f x (1, 0)

private def rows (f : V → A) (x : V) : V :=
  let h := fun v => (f v).1.2.2
  (wedge h (fun v => (f v).1.1) x, wedge h (fun v => (f v).1.2.1) x)

private theorem smooth_wedge {h f : V → ℝ} {x : V}
    (hh : ContDiffAt ℝ ∞ h x) (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (wedge h f) x :=
  let ev {g : V → ℝ} (hg : ContDiffAt ℝ ∞ g x) (v : V) :=
    (hg.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := v))
  ((ev hh (1, 0)).mul (ev hf (0, 1))).sub ((ev hh (0, 1)).mul (ev hf (1, 0)))

private theorem smooth_rows {f : V → A} {x : V} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (rows f) x :=
  (smooth_wedge hf.fst.snd.snd hf.fst.fst).prodMk (smooth_wedge hf.fst.snd.snd hf.fst.snd.fst)

private theorem wedge_add_tilts {f b d : V → ℝ} {x : V} (h : V → ℝ) (a c : ℝ)
    (hf : DifferentiableAt ℝ f x) (hb : DifferentiableAt ℝ b x)
    (hd : DifferentiableAt ℝ d x) :
    wedge h (fun z => f z + (b z * a + d z * c)) x =
      wedge h f x + (wedge h b x * a + wedge h d x * c) := by
  unfold wedge
  rw [show fderiv ℝ (fun z => f z + (b z * a + d z * c)) x = _ from
    (hf.hasFDerivAt.add ((hb.hasFDerivAt.mul_const a).add (hd.hasFDerivAt.mul_const c))).fderiv]
  simp; ring

private def affineRows (f : V → A) (b : A → ℝ) (p : V × C) : V :=
  let h := fun z => (f z).1.2.2
  let cut := b ∘ f
  rows f p.1 + (wedge h cut p.1 • p.2.1 +
    wedge h (fun z => cut z * (f z).2) p.1 • p.2.2)

private theorem rows_straighten {f : V → A} {b : A → ℝ} (hb : ContDiff ℝ ∞ b)
    {x : V} (hf : DifferentiableAt ℝ f x) (c : C) :
    rows (straighten b c ∘ f) x = affineRows f b (x, c) :=
  let cut := b ∘ f
  let h := fun z => (f z).1.2.2
  have d := hf
  have db := (hb.differentiable (by simp) _).comp x hf
  Prod.ext (wedge_add_tilts h c.1.1 c.2.1 d.fst.fst db (db.mul d.snd))
    (wedge_add_tilts h c.1.2 c.2.2 d.fst.snd.fst db (db.mul d.snd))

private theorem smooth_affineRows {f : V → A} {b : A → ℝ} (hb : ContDiff ℝ ∞ b)
    {p : V × C} (hf : ContDiffAt ℝ ∞ f p.1) : ContDiffAt ℝ ∞ (affineRows f b) p :=
  let cut := hb.contDiffAt.comp p.1 hf
  let h := hf.fst.snd.snd
  ((smooth_rows hf).comp p contDiffAt_fst).add
    ((((smooth_wedge h cut).comp p contDiffAt_fst).smul contDiffAt_snd.fst).add
      (((smooth_wedge h (cut.mul hf.snd)).comp p contDiffAt_fst).smul contDiffAt_snd.snd))

private theorem full_affineRows {f : V → A} {b : A → ℝ} (hb : ContDiff ℝ ∞ b)
    {p : V × C} (hf : ContDiffAt ℝ ∞ f p.1) (act : b (f p.1) ≠ 0)
    (hd : wedge (fun z => (f z).1.2.2) (fun z => (f z).2) p.1 ≠ 0) :
    Surjective (fderiv ℝ (affineRows f b) p) :=
  let h := fun z => (f z).1.2.2
  let cut := b ∘ f
  let x := p.1
  let w := wedge h cut x
  let u := wedge h (fun z => cut z * (f z).2) x
  have dc := (hb.contDiffAt.comp x hf).differentiableAt (by simp)
  have dd := hf.snd.differentiableAt (by simp)
  have eqn : u = cut x * wedge h (fun z => (f z).2) x + (f x).2 * w := by
    dsimp only [u, w, wedge]
    rw [show fderiv ℝ (fun z => cut z * (f z).2) x = _ from
      (dc.hasFDerivAt.mul dd.hasFDerivAt).fderiv]
    simp [cut, x]; ring
  let L : C →L[ℝ] V := w • fst ℝ V V + u • snd ℝ V V
  have onto : Surjective L := fun y => by
    by_cases hw : w = 0
    · have hu : u ≠ 0 := by simpa [eqn, hw, h, cut, x] using mul_ne_zero act hd
      exact ⟨(0, u⁻¹ • y), by simp [L, hw, smul_smul, hu]⟩
    · exact ⟨(w⁻¹ • y, 0), by simp [L, smul_smul, hw]⟩
  have slice : fderiv ℝ (fun c => affineRows f b (p.1, c)) p.2 = L :=
    (L.hasFDerivAt.const_add (rows f x)).fderiv
  have total := fderiv_slice_right ((smooth_affineRows hb hf (p := p)).differentiableAt (by simp))
  Surjective.of_comp (g := inr ℝ V C) (show Surjective
    ((fderiv ℝ (affineRows f b) p).comp (inr ℝ V C)) from total ▸ slice.symm ▸ onto)

private theorem ae_rows {f : V → A} {b : A → ℝ} (hb : ContDiff ℝ ∞ b) :
    ∀ᵐ c : C ∂Measure.addHaar, ∀ x, ContDiffAt ℝ ∞ f x → b (f x) ≠ 0 →
      wedge (fun z => (f z).1.2.2) (fun z => (f z).2) x ≠ 0 →
      rows (straighten b c ∘ f) x = 0 →
      Surjective (fderiv ℝ (rows (straighten b c ∘ f)) x) :=
  let U := {x | ContDiffAt ℝ ∞ f x ∧ b (f x) ≠ 0 ∧
    wedge (fun z => (f z).1.2.2) (fun z => (f z).2) x ≠ 0}
  have reg := ae_isRegularParameterOn Measure.addHaar (f := affineRows f b) (U := U ×ˢ univ)
    (c := 0) (n := ∞) (fun p hp _ => smooth_affineRows hb hp.1.1)
    (fun p hp _ => full_affineRows hb hp.1.1 hp.1.2.1 hp.1.2.2) (by simp)
  reg.mono fun c hc x hf act hd hz =>
    have eqn : rows (straighten b c ∘ f) =ᶠ[𝓝 x] fun z => affineRows f b (z, c) :=
      ((hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun _ h =>
        rows_straighten hb (h.differentiableAt (by simp)) c
    have hs := fderiv_slice_left
      ((smooth_affineRows (p := (x, c)) hb hf).differentiableAt (by simp))
    (eqn.fderiv_eq (𝕜 := ℝ)).symm ▸ hs.symm ▸
      (isRegularParameterOn_iff.mp hc) x ⟨⟨hf, act, hd⟩, trivial⟩ (eqn.self_of_nhds.symm.trans hz)

private theorem expand {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : V →L[ℝ] W) (v : V) :
    D v = v.1 • D (1, 0) + v.2 • D (0, 1) :=
  have eq : v = v.1 • ((1, 0) : V) + v.2 • ((0, 1) : V) := by simp
  (congrArg D eq).trans (by simp only [map_add, map_smul])

private def area (D : V →L[ℝ] V) : ℝ :=
  (D (1, 0)).1 * (D (0, 1)).2 - (D (0, 1)).1 * (D (1, 0)).2

private theorem wedge_comp {h g : V → ℝ} {k : V → V} {x : V}
    (hh : DifferentiableAt ℝ h (k x)) (hg : DifferentiableAt ℝ g (k x))
    (hk : DifferentiableAt ℝ k x) :
    wedge (h ∘ k) (g ∘ k) x = area (fderiv ℝ k x) * wedge h g (k x) := by
  simp only [wedge, area, fderiv_comp x hh hk, fderiv_comp x hg hk, coe_comp, Function.comp_apply]
  rw [expand (fderiv ℝ h (k x)) (fderiv ℝ k x (1, 0)),
    expand (fderiv ℝ h (k x)) (fderiv ℝ k x (0, 1)),
    expand (fderiv ℝ g (k x)) (fderiv ℝ k x (1, 0)),
    expand (fderiv ℝ g (k x)) (fderiv ℝ k x (0, 1))]
  simp only [smul_eq_mul]; ring

private theorem rows_comp {f : V → A} {k : V → V} {x : V}
    (hf : DifferentiableAt ℝ f (k x)) (hk : DifferentiableAt ℝ k x) :
    rows (f ∘ k) x = area (fderiv ℝ k x) • rows f (k x) :=
  Prod.ext (wedge_comp hf.fst.snd.snd hf.fst.fst hk)
    (wedge_comp hf.fst.snd.snd hf.fst.snd.fst hk)

private theorem rows_congr {f g : V → A} {x : V} (eqn : f =ᶠ[𝓝 x] g) :
    rows f =ᶠ[𝓝 x] rows g :=
  eqn.eventuallyEq_nhds.mono fun _ e =>
    have H := (e.fun_comp (fun y : A => y.1.2.2)).fderiv_eq (𝕜 := ℝ)
    have X := (e.fun_comp (fun y : A => y.1.1)).fderiv_eq (𝕜 := ℝ)
    have Y := (e.fun_comp (fun y : A => y.1.2.1)).fderiv_eq (𝕜 := ℝ)
    by
      dsimp only [Function.comp_def] at H X Y
      simp only [rows, wedge, H, X, Y]

private theorem rank_of_pullback {f g : V → A} {k : V → V} {x : V}
    (hk : ContDiffAt ℝ 2 k x) (hf : ContDiffAt ℝ ∞ f (k x))
    (hg : g =ᶠ[𝓝 x] f ∘ k) (zero : rows f (k x) = 0)
    (rank : Surjective (fderiv ℝ (rows g) x)) :
    Surjective (fderiv ℝ (rows f) (k x)) :=
  let J (z : V) := area (fderiv ℝ k z)
  have hK : ContDiffAt ℝ 1 (fderiv ℝ k) x := hk.fderiv_right (by norm_num)
  have ev (v : V) := hK.clm_apply (g := fun _ => v) contDiffAt_const
  have hJ : DifferentiableAt ℝ J x :=
    (((ev (1, 0)).fst.mul (ev (0, 1)).snd).sub
      ((ev (0, 1)).fst.mul (ev (1, 0)).snd)).differentiableAt (by simp)
  have hnear := (hf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have eqn : rows g =ᶠ[𝓝 x] fun z => J z • rows f (k z) :=
    (rows_congr hg).trans (((hk.eventually (by norm_num)).and
      (hk.continuousAt.eventually hnear)).mono fun _ ⟨dk, df⟩ =>
        rows_comp (df.differentiableAt (by simp)) (dk.differentiableAt (by norm_num)))
  have D := hJ.hasFDerivAt.smul
    (((smooth_rows hf).differentiableAt (by simp)).hasFDerivAt.comp x
      (hk.differentiableAt (by norm_num)).hasFDerivAt)
  fun y =>
    let ⟨w, hw⟩ := rank y
    ⟨J x • fderiv ℝ k x w, by
      rw [(eqn.fderiv_eq (𝕜 := ℝ)).trans D.fderiv] at hw
      simpa [map_smul, zero, Function.comp_def] using hw⟩

private theorem rows_eq_physical {f : V → A} {x : V} (hf : DifferentiableAt ℝ f x) :
    rows f x = (let L := fderiv ℝ (fun z => (f z).1) x
      let a := L (1, 0)
      let b := L (0, 1)
      (a.2.2 * b.1 - b.2.2 * a.1, a.2.2 * b.2.1 - b.2.2 * a.2.1)) := by
  simp only [rows, wedge, hf.hasFDerivAt.fst.fst.fderiv, hf.hasFDerivAt.fst.snd.fst.fderiv,
    hf.hasFDerivAt.fst.snd.snd.fderiv, hf.hasFDerivAt.fst.fderiv]; rfl

private theorem area_eq_zero_of_kernel (D : V →L[ℝ] V) {v : V} (hv : v ≠ 0) (hz : D v = 0) :
    area D = 0 := by
  have h := (expand D v).symm.trans hz
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at x y
  by_cases h₁ : v.1 = 0
  · have h₂ : v.2 ≠ 0 := fun h₂ => hv (Prod.ext h₁ h₂)
    apply (mul_eq_zero.mp (show v.2 * area D = 0 by
      unfold area; linear_combination (D (1, 0)).1 * y - (D (1, 0)).2 * x)).resolve_left h₂
  · exact (mul_eq_zero.mp (show v.1 * area D = 0 by
      unfold area; linear_combination (D (0, 1)).2 * x - (D (0, 1)).1 * y)).resolve_left h₁

private theorem area_ne_zero_of_injective (D : V →L[ℝ] V) (inj : Injective D) :
    area D ≠ 0 :=
  let E := (D.toLinearMap.linearEquivOfInjective inj rfl).toContinuousLinearEquiv
  let h := fun z : V => (E.symm z).1
  let g := fun z : V => (E.symm z).2
  have e := wedge_comp (x := (0 : V)) (h := h) (g := g) (k := D)
    E.symm.differentiableAt.fst E.symm.differentiableAt.snd D.differentiableAt
  have one : wedge (h ∘ D) (g ∘ D) 0 = 1 := by
    rw [show h ∘ D = Prod.fst from funext fun z => congrArg Prod.fst (E.symm_apply_apply z),
      show g ∘ D = Prod.snd from funext fun z => congrArg Prod.snd (E.symm_apply_apply z)]
    simp [wedge, fderiv_fst, fderiv_snd]
  fun hz => one_ne_zero (one.symm.trans (e.trans (by simp [D.fderiv, hz])))

private theorem branch_rows {f : V → A} {x : V} (hf : DifferentiableAt ℝ f x)
    (imm : Injective (fderiv ℝ f x))
    (branch : ¬Injective (fderiv ℝ (fun z => (f z).1) x))
    (height : fderiv ℝ (fun z => (f z).1.2.2) x ≠ 0) :
    rows f x = 0 ∧ wedge (fun z => (f z).1.2.2) (fun z => (f z).2) x ≠ 0 :=
  let L := fderiv ℝ f x
  let P := (fst ℝ FlagProjectionSpace ℝ).comp L
  let read := (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
  let H := read.comp P
  have hb : ¬Injective P := fun hi =>
    branch ((show fderiv ℝ (fun z => (f z).1) x = P from hf.hasFDerivAt.fst.fderiv).symm ▸ hi)
  have hh : H ≠ 0 := fun eq => height (hf.hasFDerivAt.fst.snd.snd.fderiv.trans eq)
  let ⟨v, hv, ne⟩ := (not_forall.mp (mt (injective_iff_map_eq_zero P).mpr hb)).imp
    (fun _ => Classical.not_imp.mp)
  have z₁ := area_eq_zero_of_kernel (H.prod ((fst ℝ ℝ (ℝ × ℝ)).comp P)) ne
    (show (H v, (P v).1) = 0 from by simp [H, hv])
  have z₂ := area_eq_zero_of_kernel (H.prod (((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))).comp P)) ne
    (show (H v, (P v).2.1) = 0 from by simp [H, hv])
  have full := area_ne_zero_of_injective _ (injective_branchSourceCoordinates L read imm hb hh)
  ⟨by rw [rows_eq_physical hf, hf.hasFDerivAt.fst.fderiv]; exact Prod.ext z₁ z₂,
    by unfold wedge; rw [hf.hasFDerivAt.fst.snd.snd.fderiv, hf.hasFDerivAt.snd.fderiv]; exact full⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

private abbrev chart (j : M) := chartAt V j

private theorem smooth_in_chart (F : FlagFamily M) (s : ℝ) {j p : M} (hp : p ∈ (chart j).source) :
    ContDiffAt ℝ ∞ (F.embed s ∘ (chart j).symm) (chart j p) :=
  ((contDiffOn_family_chart F.smooth j).contDiffAt
    ((isOpen_univ.prod (chart j).open_target).mem_nhds
      (show (s, chart j p) ∈ univ ×ˢ (chart j).target from
        ⟨trivial, (chart j).map_source hp⟩))).comp
    (chart j p) (contDiffAt_const.prodMk contDiffAt_id)

/-- A spatial chart change on an overlap is smooth (F l.587–601). -/
theorem smooth_reading_transition {j k p : M} (hj : p ∈ (chartAt V j).source)
    (hk : p ∈ (chartAt V k).source) :
    ContDiffAt ℝ ∞ (chartAt V k ∘ (chartAt V j).symm) (chartAt V j p) :=
  have hs : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V j).symm (chartAt V j p) :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt V j).open_target.mem_nhds ((chartAt V j).map_source hj))
  have ht : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartAt V k) ((chartAt V j).symm (chartAt V j p)) :=
    ((chartAt V j).left_inv hj).symm ▸ contMDiffOn_chart.contMDiffAt ((chartAt V k).open_source.mem_nhds hk)
  (ht.comp _ hs).contDiffAt

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
/-- Chart expressions of a reading agree under the actual transition near the source (F l.587–601). -/
theorem reading_chart_germ {W : Type*} (f : M → W) {j k p : M} (hj : p ∈ (chartAt V j).source)
    (hk : p ∈ (chartAt V k).source) :
    f ∘ (chartAt V j).symm =ᶠ[𝓝 (chartAt V j p)] (f ∘ (chartAt V k).symm) ∘ (chartAt V k ∘ (chartAt V j).symm) :=
  have near := ((chartAt V j).continuousAt_symm ((chartAt V j).map_source hj)).eventually
    ((chartAt V k).open_source.mem_nhds (show (chartAt V j).symm (chartAt V j p) ∈ (chartAt V k).source from
      ((chartAt V j).left_inv hj).symm ▸ hk))
  near.mono fun _ h => (congrArg f ((chartAt V k).left_inv h)).symm

private def heightDepthMinor (f : V → A) := wedge (fun z => (f z).1.2.2) (fun z => (f z).2)

private theorem depth_recenter {f g : V → A} {k : V → V} {x : V}
    (hf : DifferentiableAt ℝ f (k x)) (hk : DifferentiableAt ℝ k x) (hg : g =ᶠ[𝓝 x] f ∘ k) :
    heightDepthMinor g x = area (fderiv ℝ k x) * heightDepthMinor f (k x) :=
  have H := (hg.fun_comp (fun y : A => y.1.2.2)).fderiv_eq (𝕜 := ℝ)
  have D := (hg.fun_comp (fun y : A => y.2)).fderiv_eq (𝕜 := ℝ)
  have eqn : heightDepthMinor g x = heightDepthMinor (f ∘ k) x := by
    dsimp only [Function.comp_def] at H D
    simp only [heightDepthMinor, wedge, Function.comp_def, H, D]
  eqn.trans (wedge_comp hf.fst.snd.snd hf.snd hk)

/-- Almost every ambient coefficient straightens every height-regular branch
on the active compact endpoint, in the original source charts of the raw
Whitney test. A later family can use any continuation of this same slice.
The two ends can share a coefficient by intersecting the full-measure sets
(F l.587–601). -/
theorem ae_transverse_endpoint (F : FlagFamily M) (s : ℝ) {b : A → ℝ} (hb : ContDiff ℝ ∞ b) :
    ∀ᵐ c : C ∂Measure.addHaar, ∀ (B : FlagFamily M) (t : ℝ),
      B.embed t = straighten b c ∘ F.embed s → ∀ p ∈ F.core, b (F.embed s p) ≠ 0 →
      B.IsBranch t p → ¬ B.IsHeightCritical t p → B.IsTransverseHeightBranch t p := by
  classical
  obtain ⟨J, _, cover⟩ := F.compact_core.elim_nhds_subcover (fun j => (chart j).source)
    (fun j _ => (chart j).open_source.mem_nhds (mem_chart_source _ _))
  have allCharts := ae_all_iff.mpr fun j : J => ae_rows (f := F.embed s ∘ (chart j.val).symm) hb
  exact allCharts.mono fun c hc B t endEq p hp ha hbr hh => by
    obtain ⟨j, hj, mem⟩ := mem_iUnion₂.mp (cover hp)
    let x := chart j p
    let y := chart p p
    let f := B.embed t ∘ (chart p).symm
    let g := B.embed t ∘ (chart j).symm
    let k := chart p ∘ (chart j).symm
    let l := chart j ∘ (chart p).symm
    have self := mem_chart_source V p
    have kx : k x = y := congrArg (chart p) ((chart j).left_inv mem)
    have ly : l y = x := congrArg (chart j) ((chart p).left_inv self)
    have sf : ContDiffAt ℝ ∞ f y := smooth_in_chart B t self
    have sg : ContDiffAt ℝ ∞ g x := smooth_in_chart B t mem
    have sk : ContDiffAt ℝ ∞ k x := smooth_reading_transition mem self
    have sl : ContDiffAt ℝ ∞ l y := smooth_reading_transition self mem
    have df := sf.differentiableAt (by simp)
    have br := branch_rows df
      (show Injective (fderiv ℝ f y) from
        (fderiv_comp_chartAt_symm (𝕜 := ℝ) (E := V) (z := p) (g := B.embed t)).symm ▸
          B.immersion t p)
      (show ¬Injective (fderiv ℝ (fun z => (f z).1) y) from
        (fderiv_comp_chartAt_symm (𝕜 := ℝ) (E := V) (z := p) (g := B.projection t)).symm ▸ hbr)
      (show fderiv ℝ (fun z => (f z).1.2.2) y ≠ 0 from
        (fderiv_comp_chartAt_symm (𝕜 := ℝ) (E := V) (z := p) (g := B.height t)).symm ▸ hh)
    have germ : g =ᶠ[𝓝 x] f ∘ k := reading_chart_germ _ mem self
    have z : rows g x = 0 := (rows_congr germ).self_of_nhds.trans
      ((rows_comp (kx.symm ▸ df) (sk.differentiableAt (by simp))).trans
        (by rw [kx, br.1, smul_zero]))
    have depth := depth_recenter (ly.symm ▸ sg.differentiableAt (by simp))
      (sl.differentiableAt (by simp)) (reading_chart_germ (B.embed t) self mem)
    have nonzero : heightDepthMinor g x ≠ 0 :=
      fun hz => br.2 (depth.trans (by rw [ly, hz, mul_zero]))
    let old := F.embed s ∘ (chart j).symm
    have agree : straighten b c ∘ old = g := congrArg (· ∘ (chart j).symm) endEq.symm
    have oldDepth : heightDepthMinor old x = heightDepthMinor g x :=
      agree ▸ rfl
    have active : b (old x) ≠ 0 := by simpa [old, x, (chart j).left_inv mem] using ha
    have rank := hc ⟨j, hj⟩ x (smooth_in_chart F s mem) active
      (fun hz => nonzero (oldDepth.symm.trans hz)) (agree.symm ▸ z)
    have phys : rows f =ᶠ[𝓝 y] B.heightProjectionMinors t p :=
      ((sf.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
        fun _ hz => rows_eq_physical (hz.differentiableAt (by simp))
    change Surjective (fderiv ℝ (B.heightProjectionMinors t p) y)
    exact (phys.fderiv_eq (𝕜 := ℝ)) ▸ (kx ▸ rank_of_pullback (sk.of_le (by simp))
      (kx.symm ▸ sf) germ (kx.symm ▸ br.1) (agree ▸ rank))
end ExoticS4.Movie.EndpointWhitney
