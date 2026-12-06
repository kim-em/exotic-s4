module

public import ExoticS4.Lib.Movie.DistantProjectionSites
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Distant critical heights on the physical relative family

F l.587–601. The source variables of a critical height are part of the
measured equation. First jets at distinct active ambient centres prescribe
the spatial gradients and height values simultaneously. This gives tests on
the same coefficients as the projection positions and the remaining jet atlas.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Function Filter Set MeasureTheory TauCeti ContinuousLinearMap
open scoped ContDiff Manifold Topology

variable {ι : Type*} [Fintype ι] {k d : ℕ}
local notation "E" => EuclideanSpace ℝ ι
local notation "J" => Fin (k + 1)
local notation "P" => Fin 3 → FlagPolynomialCoefficients ι d
local notation "V" => FlagSourcePlane
local notation "X" => ℝ × (J → V)
local notation "G" => J → V →L[ℝ] ℝ

variable {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

private def addedHeight (b : E → ℝ) (z : J → ℝ × V → E) (h : J → ℝ × V → ℝ)
    (i : J) (s : ℝ) (a : P) (v : V) :=
  h i (s, v) + flagPolynomialEval d b (z i (s, v)) (a 2)

private def criticalRows (b : E → ℝ) (z : J → ℝ × V → E) (h : J → ℝ × V → ℝ)
    (L : (J → ℝ) →L[ℝ] R) (p : X × P) : G × R :=
  (fun i => fderiv ℝ (addedHeight b z h i p.1.1 p.2) (p.1.2 i),
    L (fun i => addedHeight b z h i p.1.1 p.2 (p.1.2 i)))

omit [FiniteDimensional ℝ R] in
private theorem smooth_criticalRows {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    {z : J → ℝ × V → E} {h : J → ℝ × V → ℝ} (L : (J → ℝ) →L[ℝ] R) (p : X × P)
    (hz : ∀ i, ContDiffAt ℝ ∞ (z i) (p.1.1, p.1.2 i))
    (hh : ∀ i, ContDiffAt ℝ ∞ (h i) (p.1.1, p.1.2 i)) :
    ContDiffAt ℝ ∞ (criticalRows b z h L) p := by
  let v (i : J) (p : X × P) := p.1.2 i
  have hv (i : J) : ContDiff ℝ ∞ (v i) :=
    (contDiff_apply ℝ _ i).comp (contDiff_snd.comp contDiff_fst)
  let f (i : J) (p : X × P) := addedHeight b z h i p.1.1 p.2
  have smooth (i : J) : ContDiffAt ℝ ∞ (uncurry (f i)) (p, v i p) :=
    let g (u : (X × P) × V) := (u.1.1.1, u.2)
    have hg : ContDiff ℝ ∞ g := contDiff_fst.fst.fst.prodMk contDiff_snd
    ((hh i).comp (f := g) (p, v i p) hg.contDiffAt).add
      (((contDiff_flagPolynomialEval d hb).contDiffAt.comp _
      ((hz i).comp (f := g) (p, v i p) hg.contDiffAt)).clm_apply
        ((contDiff_apply ℝ _ (2 : Fin 3)).comp (contDiff_snd.comp contDiff_fst)).contDiffAt)
  have val (i : J) : ContDiffAt ℝ ∞ (fun u => f i u (v i u)) p :=
    (smooth i).comp (g := uncurry (f i)) (f := fun u => (u, v i u)) p
      (contDiffAt_id.prodMk (hv i).contDiffAt)
  exact (contDiffAt_pi.mpr (fun i => (smooth i).fderiv (hv i).contDiffAt (by simp))).prodMk
    (L.contDiff.contDiffAt.comp p (contDiffAt_pi.mpr val))

omit [FiniteDimensional ℝ R] in
private theorem full_criticalRows {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    {z : J → ℝ × V → E} {h : J → ℝ × V → ℝ} (L : (J → ℝ) →L[ℝ] R) (onto : Surjective L)
    (budget : 1 + 2 * k ≤ d) (p : X × P)
    (hz : ∀ i, ContDiffAt ℝ ∞ (z i) (p.1.1, p.1.2 i))
    (hh : ∀ i, ContDiffAt ℝ ∞ (h i) (p.1.1, p.1.2 i))
    (imm : ∀ i, Injective (fderiv ℝ (fun u => z i (p.1.1, u)) (p.1.2 i)))
    (inj : Injective (fun i => z i (p.1.1, p.1.2 i)))
    (active : ∀ i, b (z i (p.1.1, p.1.2 i)) ≠ 0) :
    Surjective (fderiv ℝ (criticalRows b z h L) p) := by
  let x := p.1.2
  let t (i : J) (v : V) := z i (p.1.1, v)
  let H (i : J) (v : V) := h i (p.1.1, v)
  let A := FlagPolynomialCoefficients ι d
  let F (i : J) (v : V) := flagPolynomialEval d b (t i v)
  let D (i : J) := (fderiv ℝ (F i) (x i)).flip
  let pr : P →L[ℝ] A := proj 2
  let C : P →L[ℝ] G × R := (pi (fun i => (D i).comp pr)).prod
    (L.comp (pi fun i => (F i (x i)).comp pr))
  have ht (i : J) : ContDiffAt ℝ ∞ (t i) (x i) :=
    (hz i).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hH (i : J) : ContDiffAt ℝ ∞ (H i) (x i) :=
    (hh i).comp _ (contDiffAt_const.prodMk contDiffAt_id)
  have hF (i : J) : DifferentiableAt ℝ (F i) (x i) :=
    ((contDiff_flagPolynomialEval d hb).contDiffAt.comp _ (ht i)).differentiableAt (by simp)
  have eval (i : J) (c : A) : HasFDerivAt (fun v => F i v c) (D i c) (x i) :=
    (ContinuousLinearMap.apply ℝ ℝ c).hasFDerivAt.comp _ (hF i).hasFDerivAt
  let base : G × R := (fun i => fderiv ℝ (H i) (x i), L (fun i => H i (x i)))
  have eqn : (fun c => criticalRows b z h L (p.1, c)) = fun c => base + C c := by
    funext c
    exact Prod.ext (funext fun i =>
      ((hH i).differentiableAt (by simp)).hasFDerivAt.add (eval i (c 2)) |>.fderiv)
      (L.map_add (fun i => H i (x i)) (fun i => F i (x i) (c 2)))
  have hC : Surjective C := by
    rintro ⟨grad, rhs⟩
    obtain ⟨value, hv⟩ := onto rhs
    let inv (i : J) := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (imm i)
    let n (i : J) := (grad i).comp (inv i).leftInverse
    let center (i : J) := t i (x i)
    let germ (i : J) (w : E) := value i + n i (w - center i)
    have dg (i : J) : HasFDerivAt (germ i) (n i) (center i) :=
      ((n i).hasFDerivAt.comp _ (hasFDerivAt_id _ |>.sub_const (center i))).const_add _
    obtain ⟨c, jet⟩ := exists_flagPolynomialEval_sameJets (r := 1) budget center inj
      (hb.of_le (by simp)) active germ (fun i =>
        (contDiff_const.add ((n i).contDiff.comp (contDiff_id.sub contDiff_const))).contDiffAt)
    have first (i : J) : D i c = grad i := by
      have hc : HasFDerivAt (fun w => flagPolynomialEval d b w c) (n i) (center i) :=
        ((jet i).fderiv_eq le_rfl |>.trans (dg i).fderiv) ▸
          (((contDiff_flagPolynomialEval d hb).clm_apply contDiff_const).differentiable
            (by simp) (center i)).hasFDerivAt
      have eq := (eval i c).unique
        (hc.comp (f := t i) (x i) ((ht i).differentiableAt (by simp)).hasFDerivAt)
      exact eq.trans (ContinuousLinearMap.ext fun u =>
        congrArg (grad i) ((inv i).leftInverse_leftInverse u))
    refine ⟨fun _ => c, Prod.ext (funext first) ?_⟩
    exact (congrArg L (funext fun i => (jet i).apply_eq.trans
      (by simp [germ, center] : germ i (center i) = value i))).trans hv
  have slice := fderiv_slice_right ((smooth_criticalRows hb L p hz hh).differentiableAt (by simp))
  have eqD := (congrArg (fun f : P → G × R => fderiv ℝ f p.2) eqn).trans
    (C.hasFDerivAt.const_add base).fderiv
  exact Surjective.of_comp (g := inr ℝ X P) (show Surjective
    ((fderiv ℝ (criticalRows b z h L) p).comp (inr ℝ X P)) from slice ▸ eqD.symm ▸ hC)

omit [FiniteDimensional ℝ R] in
private theorem time_surjective {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    {z : J → ℝ × V → E} {h : J → ℝ × V → ℝ} (L : (J → ℝ) →L[ℝ] R) (q : X) (a : P)
    (hz : ∀ i, ContDiffAt ℝ ∞ (z i) (q.1, q.2 i))
    (hh : ∀ i, ContDiffAt ℝ ∞ (h i) (q.1, q.2 i))
    (hs : DifferentiableAt ℝ (fun u => criticalRows b z h L (u, a)) q)
    (onto : Surjective (fderiv ℝ (fun u => criticalRows b z h L (u, a)) q))
    (zero : criticalRows b z h L (q, a) = 0) :
    Surjective (fderiv ℝ (fun t => L (fun i => addedHeight b z h i t a (q.2 i))) q.1) := by
  let val (u : X) := (criticalRows b z h L (u, a)).2
  let f (i : J) := addedHeight b z h i q.1 a
  have df (i : J) : HasFDerivAt (f i) (0 : V →L[ℝ] ℝ) (q.2 i) := by
    have pair : ContDiffAt ℝ ∞ (fun v : V => (q.1, v)) (q.2 i) :=
      contDiffAt_const.prodMk contDiffAt_id
    have smooth : ContDiffAt ℝ ∞ (f i) (q.2 i) :=
      ((hh i).comp _ pair).add (((contDiff_flagPolynomialEval d hb).contDiffAt.comp _
        ((hz i).comp _ pair)).clm_apply contDiffAt_const)
    have first : fderiv ℝ (f i) (q.2 i) = 0 := congrFun (congrArg Prod.fst zero) i
    exact first ▸ (smooth.differentiableAt (by simp)).hasFDerivAt
  have ds : HasFDerivAt (fun u : J → V => fun i => f i (u i)) (0 : (J → V) →L[ℝ] (J → ℝ)) q.2 :=
    hasFDerivAt_pi'' fun i => by
      let pr : (J → V) →L[ℝ] V := proj (R := ℝ) (φ := fun _ : J => V) i
      simpa only [comp_zero, zero_comp, pr, Function.comp_def, proj_apply] using
        (df i).comp (f := pr) q.2 pr.hasFDerivAt
  have spatial : HasFDerivAt (fun v => val (q.1, v)) (0 : (J → V) →L[ℝ] R) q.2 := by
    simpa only [comp_zero, Function.comp_def, val, criticalRows, f] using L.hasFDerivAt.comp q.2 ds
  intro y
  obtain ⟨w, hw⟩ := onto (0, y)
  have eqY : fderiv ℝ val q w = y :=
    (DFunLike.congr_fun (((snd ℝ G R).hasFDerivAt.comp q hs.hasFDerivAt).fderiv) w).trans
      (congrArg Prod.snd hw)
  rw [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hs.snd w, spatial.fderiv] at eqY
  exact ⟨w.1, by simpa only [zero_apply, add_zero, criticalRows, val] using eqY⟩

private theorem ae_criticalRows {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    {z : J → ℝ × V → E} {h : J → ℝ × V → ℝ} (L : (J → ℝ) →L[ℝ] R) (onto : Surjective L)
    (budget : 1 + 2 * k ≤ d) (U : Set X)
    (hz : ∀ q ∈ U, ∀ i, ContDiffAt ℝ ∞ (z i) (q.1, q.2 i))
    (hh : ∀ q ∈ U, ∀ i, ContDiffAt ℝ ∞ (h i) (q.1, q.2 i))
    (imm : ∀ q ∈ U, ∀ i, Injective (fderiv ℝ (fun u => z i (q.1, u)) (q.2 i)))
    (inj : ∀ q ∈ U, Injective (fun i => z i (q.1, q.2 i)))
    (active : ∀ q ∈ U, ∀ i, b (z i (q.1, q.2 i)) ≠ 0) :
    ∀ᵐ a : P ∂Measure.addHaar, ∀ q ∈ U, criticalRows b z h L (q, a) = 0 →
      Surjective (fderiv ℝ (fun t => L (fun i => addedHeight b z h i t a (q.2 i))) q.1) ∧
      ProjectionFiberRegular
      (fun u => criticalRows b z h L (u, a)) Prod.fst q (Module.finrank ℝ X) := by
  let F := criticalRows (d := d) b z h L
  have smooth (p : X × P) (hp : p.1 ∈ U) : ContDiffAt ℝ ∞ F p :=
    smooth_criticalRows hb L p (hz _ hp) (hh _ hp)
  have full (p : X × P) (hp : p.1 ∈ U) := full_criticalRows hb L onto budget p
    (hz _ hp) (hh _ hp) (imm _ hp) (inj _ hp) (active _ hp)
  have reg := ae_isRegularParameterOn Measure.addHaar (f := F) (U := U ×ˢ univ) (c := 0) (n := ∞)
    (fun p hp _ => smooth p hp.1) (fun p hp _ => full p hp.1) (by simp)
  exact reg.mono fun a ha q hq zero =>
    let hs := (smooth (q, a) hq).comp q (contDiffAt_id.prodMk (contDiffAt_const (c := a)))
    have onto : Surjective (fderiv ℝ (fun u => F (u, a)) q) :=
      (fderiv_slice_left ((smooth _ hq).differentiableAt (by simp))).symm ▸
        (isRegularParameterOn_iff.mp ha) q ⟨hq, trivial⟩ zero
    ⟨time_surjective hb L q a (hz q hq) (hh q hq) (hs.differentiableAt (by simp)) onto zero,
    fun _ => ⟨LinearMap.finrank_le_finrank_of_surjective
      (f := (fderiv ℝ (fun u => F (u, a)) q).toLinearMap)
      onto, fun dim =>
      let ⟨T, eq⟩ := (isInvertible_iff_surjective_of_finrank_eq dim).mpr onto
      have hd : HasStrictFDerivAt (fun u => F (u, a)) (T : X →L[ℝ] G × R) q :=
        hs.hasStrictFDerivAt (eq.symm ▸ (hs.differentiableAt (by simp)).hasFDerivAt) (by simp)
      let clock := Prod.fst ∘ hd.localInverse _ _ _
      ⟨hd.eventually_left_inverse.mono fun u hu hz => hu.symm.trans
        ((congrArg _ (hz.trans zero.symm)).trans hd.localInverse_apply_image),
        clock, zero ▸ differentiableAt_fst.comp _ hd.to_localInverse.differentiableAt,
        hd.eventually_left_inverse.mono fun _ hi => congrArg Prod.fst hi⟩⟩⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M]

/-- On the actual locus of simultaneous height critical points, at most one
independent comparison can vanish. For one row, the tuple is isolated and
outer time is a differentiable function of the measured gap (F l.599–601). -/
def CriticalHeightTies (height : ℝ → M → ℝ) (core : Set M) (active : ℝ → M → Prop)
    (L : (J → ℝ) →L[ℝ] R) : Prop :=
  let critical (t : ℝ) (x : J → M) := ∀ i, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (height t) (x i) = 0
  let gap (q : ℝ × (J → M)) := L (fun i => height q.1 (q.2 i))
  ∀ (s : ℝ) (x : J → M), Injective x → (∀ i, x i ∈ core) → (∀ i, active s (x i)) →
    critical s x → gap (s, x) = 0 → Module.finrank ℝ R ≤ 1 ∧
      Surjective (fderiv ℝ (fun t => gap (t, x)) s) ∧
      (Module.finrank ℝ R = 1 →
        (∀ᶠ u in 𝓝 (s, x), critical u.1 u.2 → gap u = 0 → u = (s, x)) ∧
        ∃ clock : R → ℝ, DifferentiableAt ℝ clock 0 ∧
          ∀ᶠ u in 𝓝 (s, x), critical u.1 u.2 → clock (gap u) = u.1)

/-- In any source chart containing the point, the spatial derivative has
the intrinsic image (F l.587–601). -/
theorem readingChart_derivative_range {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : M → W) (j p : M) (hp : p ∈ (chartAt V j).source) :
    (mvfderiv 𝓘(ℝ, V) f p).range =
      (fderiv ℝ (f ∘ (chartAt V j).symm) (chartAt V j p)).range := by
  simpa only [extChartAt_model_symm_eq_chartAt_symm, extChartAt_model_apply_eq_chartAt_apply]
    using range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm_of_mem_source (f := f)
      (I := 𝓘(ℝ, V)) (a := j) (x := p) (by simpa only [extChartAt_source] using hp)

/-- The continued embedding has injective spatial derivative throughout
the target of any of its source charts (F l.587–601). -/
theorem FlagFamily.injective_embed_in_readingChart (A : FlagFamily M) (s : ℝ) (j : M)
    (v : V) (hv : v ∈ (chartAt V j).target) :
    Injective (fderiv ℝ (A.embed s ∘ (chartAt V j).symm) v) := by
  let c := chartAt V j
  let D := fderiv ℝ (A.embed s ∘ c.symm) v
  have rangeEq := readingChart_derivative_range (A.embed s) j (c.symm v) (c.map_target hv)
  rw [show chartAt V j (c.symm v) = v from c.right_inv hv] at rangeEq
  have rank : Module.finrank ℝ D.range = Module.finrank ℝ V :=
    rangeEq ▸ LinearMap.finrank_range_of_inj
      (f := (mvfderiv 𝓘(ℝ, V) (A.embed s) (c.symm v)).toLinearMap)
      (injective_mvfderiv_iff.mpr (A.immersion _ _))
  have dim := D.toLinearMap.finrank_range_add_finrank_ker
  rw [rank] at dim
  have zero : Module.finrank ℝ D.ker = 0 := by omega
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)

set_option maxHeartbeats 800000 in
-- Elaborating the dependent chart choices and transporting the physical gradients is expensive.
/-- The critical gradients and the height differences are measured on the
one physical polynomial family, on the entire active compact core (F l.587–601). -/
theorem FlagFamily.ae_criticalHeightTies (A : FlagFamily M)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (budget : 1 + 2 * k ≤ d) (L : (J → ℝ) →L[ℝ] R) (onto : Surjective L) :
    ∀ᵐ a : P ∂Measure.addHaar, CriticalHeightTies (fun s p =>
      A.height s p + flagPolynomialEval d b (e (s, A.embed s p)) (a 2)) A.core
      (fun s p => b (e (s, A.embed s p)) ≠ 0) L := by
  classical
  let c := chartAt V (M := M)
  obtain ⟨t, _, cover⟩ := A.compact_core.elim_nhds_subcover (fun p => (c p).source)
    (fun p _ => (c p).open_source.mem_nhds (mem_chart_source _ _))
  let src (j : J → t) (q : X) (i : J) := (c (j i)).symm (q.2 i)
  let film (j : J → t) (i : J) (v : ℝ × V) := A.embed v.1 ((c (j i)).symm v.2)
  let z (j : J → t) (i : J) (v : ℝ × V) := e (v.1, film j i v)
  let h (j : J → t) (i : J) (v : ℝ × V) := (film j i v).1.2.2
  let U (j : J → t) := {q : X | (∀ i, q.2 i ∈ (c (j i)).target) ∧ Injective (src j q) ∧
    ∀ i, b (z j i (q.1, q.2 i)) ≠ 0}
  have smooth (j : J → t) (q : X) (hq : q ∈ U j) (i : J) :
      ContDiffAt ℝ ∞ (film j i) (q.1, q.2 i) :=
    (contDiffOn_family_chart A.smooth (j i : M)).contDiffAt
      ((isOpen_univ.prod (c (j i)).open_target).mem_nhds ⟨trivial, hq.1 i⟩)
  have allCharts := ae_all_iff.mpr fun j : J → t => ae_criticalRows hb L onto budget (U j)
    (fun q hq i => e.contDiff.contDiffAt.comp _ (contDiffAt_fst.prodMk (smooth j q hq i)))
    (fun q hq i => (smooth j q hq i).fst.snd.snd)
    (fun q hq i => by
      have H := ((smooth j q hq i).comp (q.2 i)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
      have D := e.hasFDerivAt.comp (q.2 i) ((hasFDerivAt_const q.1 _).prodMk H.hasFDerivAt)
      refine D.fderiv.symm ▸ fun v w eq => ?_
      exact (A.injective_embed_in_readingChart q.1 (j i) (q.2 i) (hq.1 i))
        (congrArg Prod.snd (e.injective eq)))
    (fun q hq _ _ eq => hq.2.1 ((A.embedding q.1).injective (congrArg Prod.snd (e.injective eq))))
    (fun _ hq => hq.2.2)
  have dims : Module.finrank ℝ G = Module.finrank ℝ (J → V) := by
    simp [Module.finrank_pi_fintype, ContinuousLinearMap.dual_finrank_eq]
  exact allCharts.mono fun a ha s x inj core act crit tie => by
    let pick i := mem_iUnion₂.mp (cover (core i))
    let j : J → t := fun i => ⟨(pick i).choose, (pick i).choose_spec.choose⟩
    have mem (i) : x i ∈ (c (j i)).source := (pick i).choose_spec.choose_spec
    let localize (u : ℝ × (J → M)) : X := (u.1, fun i => c (j i) (u.2 i))
    let q := localize (s, x)
    have inverse (u : ℝ × (J → M)) (hu : ∀ i, u.2 i ∈ (c (j i)).source) :
        src j (localize u) = u.2 := funext fun i => (c (j i)).left_inv (hu i)
    have back := inverse (s, x) mem
    have hq : q ∈ U j := ⟨fun i => (c (j i)).map_source (mem i), back.symm ▸ inj,
      fun i => by simpa only [z, film, localize, q, (c (j i)).left_inv (mem i)] using act i⟩
    have coordinate (i : J) (u : ℝ × (J → M)) (hu : u.2 i ∈ (c (j i)).source)
        (critical : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fun v =>
          A.height u.1 v + flagPolynomialEval d b (e (u.1, A.embed u.1 v)) (a 2)) (u.2 i) = 0) :
        fderiv ℝ (addedHeight b (z j) (h j) i u.1 a) (c (j i) (u.2 i)) = 0 := by
      have eq := readingChart_derivative_range (fun v => A.height u.1 v +
        flagPolynomialEval d b (e (u.1, A.embed u.1 v)) (a 2)) (j i : M) (u.2 i) hu
      rw [mvfderiv_eq_zero_iff.mpr critical, ContinuousLinearMap.toLinearMap_zero,
        LinearMap.range_zero] at eq
      exact ContinuousLinearMap.coe_injective (LinearMap.range_eq_bot.mp eq.symm)
    let gap (u : ℝ × (J → M)) := L (fun i =>
      A.height u.1 (u.2 i) + flagPolynomialEval d b (e (u.1, A.embed u.1 (u.2 i))) (a 2))
    have eval (u : ℝ × (J → M)) (hu : ∀ i, u.2 i ∈ (c (j i)).source)
        (zero : ∀ i, mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) (fun v =>
          A.height u.1 v + flagPolynomialEval d b (e (u.1, A.embed u.1 v)) (a 2)) (u.2 i) = 0) :
        criticalRows b (z j) (h j) L (localize u, a) = (0, gap u) :=
      Prod.ext (funext fun i => coordinate i u (hu i) (zero i))
        (congrArg L (funext fun i => by
          simp only [addedHeight, h, z, film, localize, (c (j i)).left_inv (hu i)]; rfl))
    have zero : criticalRows b (z j) (h j) L (q, a) = 0 :=
      (eval (s, x) mem crit).trans (Prod.ext rfl tie)
    obtain ⟨time, reg⟩ := ha j q hq zero
    have atZero := reg zero
    have bound := atZero.1
    rw [Module.finrank_prod, Module.finrank_prod, dims, Module.finrank_self] at bound
    have fixed (t : ℝ) :
        L (fun i => addedHeight b (z j) (h j) i t a (q.2 i)) = gap (t, x) :=
      congrArg L (funext fun i => by
        simp only [addedHeight, h, z, film, localize, q, (c (j i)).left_inv (mem i)]; rfl)
    refine ⟨by omega, (congrArg (fun g => fderiv ℝ g s) (funext fixed)) ▸ time, fun sq => ?_⟩
    obtain ⟨iso, clock, diff, read⟩ := atZero.2 (by
      rw [Module.finrank_prod, Module.finrank_prod, dims, sq, Module.finrank_self, add_comm])
    have ev (i : J) : ContinuousAt (fun u : ℝ × (J → M) => u.2 i) (s, x) :=
      (continuous_apply i).continuousAt.comp continuousAt_snd
    have cont : ContinuousAt localize (s, x) := continuousAt_fst.prodMk (continuousAt_pi.mpr
      fun i => ((c (j i)).continuousAt (mem i)).comp (f := fun u : ℝ × (J → M) => u.2 i) (ev i))
    have near := Filter.eventually_all.mpr fun i => (ev i).eventually
      ((c (j i)).open_source.mem_nhds (mem i))
    refine ⟨((cont.eventually iso).and near).mono fun u ⟨hi, hu⟩ critical zero =>
      have same := hi ((eval u hu critical).trans (Prod.ext rfl zero))
      Prod.ext (congrArg (Prod.fst : X → ℝ) same)
        ((inverse u hu).symm.trans ((congrArg (src j) same).trans back)),
      fun r => clock (0, r), diff.comp 0 (differentiableAt_const 0 |>.prodMk differentiableAt_id),
      ((cont.eventually read).and near).mono fun u ⟨rd, hu⟩ critical =>
        (congrArg clock (eval u hu critical)).symm.trans rd⟩

/-- Read one scalar from the ordered tuple of source heights. -/
abbrev heightCoord {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

/-- The difference of two measured source heights. -/
def criticalGap : (Fin 2 → ℝ) →L[ℝ] ℝ := heightCoord 1 - heightCoord 0

/-- Three critical sources at one height share the zeroth source. -/
def threeCriticalGaps : (Fin 3 → ℝ) →L[ℝ] ℝ × ℝ :=
  (heightCoord (n := 3) 1 - heightCoord 0).prod (heightCoord 2 - heightCoord 0)

/-- Two disjoint exchanges at one outer time can lie at different heights. -/
def disjointCriticalGaps : (Fin 4 → ℝ) →L[ℝ] ℝ × ℝ :=
  (heightCoord (n := 4) 1 - heightCoord 0).prod (heightCoord 3 - heightCoord 2)

/-- The three ordinary critical-height comparison tests on one measured family. -/
def CriticalHeightComparisons (height : ℝ → M → ℝ) (core : Set M) (active : ℝ → M → Prop) : Prop :=
  CriticalHeightTies height core active criticalGap ∧
    CriticalHeightTies height core active threeCriticalGaps ∧
    CriticalHeightTies height core active disjointCriticalGaps

/-- All three physical critical-height tests hold at almost every common
coefficient. Their largest configuration uses four distinct active centres. -/
theorem FlagFamily.ae_criticalHeightComparisons (A : FlagFamily M)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (budget : 7 ≤ d) : ∀ᵐ a : P ∂Measure.addHaar, CriticalHeightComparisons (fun s p =>
      A.height s p + flagPolynomialEval d b (e (s, A.embed s p)) (a 2)) A.core
      (fun s p => b (e (s, A.embed s p)) ≠ 0) :=
  (A.ae_criticalHeightTies e hb (by omega) criticalGap
    (fun y => ⟨![0, y], by simp [criticalGap, heightCoord]⟩)).and
    ((A.ae_criticalHeightTies e hb (by omega) threeCriticalGaps (fun y =>
      ⟨![0, y.1, y.2], by simp [threeCriticalGaps, heightCoord]⟩)).and
      (A.ae_criticalHeightTies e hb (by omega) disjointCriticalGaps (fun y =>
        ⟨![0, y.1, 0, y.2], by simp [disjointCriticalGaps, heightCoord]⟩)))

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
/-- At a tie of two actual critical points the two physical time velocities
already differ with the sources held fixed. No critical tracks need be supplied (F l.599–601). -/
theorem CriticalHeightComparisons.fixed_source_velocity {A : FlagFamily M} {active : ℝ → M → Prop}
    (regular : CriticalHeightComparisons A.height A.core active) {s : ℝ} (x : Fin 2 → M)
    (inj : Injective x) (core : ∀ i, x i ∈ A.core) (act : ∀ i, active s (x i))
    (crit : ∀ i, A.IsHeightCritical s (x i)) (tie : A.height s (x 1) = A.height s (x 0)) :
    deriv (fun t => A.height t (x 1) - A.height t (x 0)) s ≠ 0 := by
  have onto := (regular.1 s x inj core act crit (sub_eq_zero.mpr tie)).2.1
  intro zero
  obtain ⟨v, hv⟩ := onto 1
  change fderiv ℝ (fun t => A.height t (x 1) - A.height t (x 0)) s v = 1 at hv
  rw [← toSpanSingleton_deriv, zero] at hv
  simp at hv

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
/-- Even if other sites are present, two actual critical tracks crossing
at equal height have different height derivatives (F l.599–601). -/
theorem CriticalHeightComparisons.transverse_pair {A : FlagFamily M} {active : ℝ → M → Prop}
    (regular : CriticalHeightComparisons A.height A.core active) {s : ℝ} (x : ℝ → Fin 2 → M)
    (cont : ContinuousAt x s) (inj : Injective (x s)) (core : ∀ i, x s i ∈ A.core)
    (act : ∀ i, active s (x s i)) (crit : ∀ᶠ t in 𝓝 s, ∀ i, A.IsHeightCritical t (x t i)) :
    let gap t := A.height t (x t 1) - A.height t (x t 0)
    gap s = 0 → DifferentiableAt ℝ gap s → deriv gap s ≠ 0 := by
  intro gap zero smooth
  obtain ⟨clock, diff, read⟩ := ((regular.1 s (x s) inj core act crit.self_of_nhds zero).2.2
    (Module.finrank_self ℝ)).2
  have inv : clock ∘ gap =ᶠ[𝓝 s] id :=
    (((continuousAt_id.prodMk cont).eventually read).and crit).mono fun _ ⟨h, hc⟩ => h hc
  exact fun hz => one_ne_zero ((deriv_id s).symm.trans (inv.deriv_eq.symm.trans
    ((deriv_comp s (zero.symm ▸ diff) smooth).trans (by rw [hz, mul_zero]))))

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
/-- Three distinct critical sources cannot have one height on the active
core. This also excludes two simultaneous exchanges sharing a source. -/
theorem CriticalHeightComparisons.no_three_tied {A : FlagFamily M} {active : ℝ → M → Prop}
    (regular : CriticalHeightComparisons A.height A.core active) {s : ℝ} (x : Fin 3 → M)
    (inj : Injective x) (core : ∀ i, x i ∈ A.core) (act : ∀ i, active s (x i))
    (crit : ∀ i, A.IsHeightCritical s (x i)) (tie : ∀ i, A.height s (x i) = A.height s (x 0)) :
    False := by
  have bound := (regular.2.1 s x inj core act crit
    (by simp [threeCriticalGaps, heightCoord, tie 1, tie 2])).1
  simp [Module.finrank_prod] at bound

omit [IsManifold 𝓘(ℝ, V) ∞ M] in
/-- Two disjoint pairs of critical sources cannot exchange simultaneously
on the active core, even at different heights. -/
theorem CriticalHeightComparisons.no_two_exchanges {A : FlagFamily M} {active : ℝ → M → Prop}
    (regular : CriticalHeightComparisons A.height A.core active) {s : ℝ} (x : Fin 4 → M)
    (inj : Injective x) (core : ∀ i, x i ∈ A.core) (act : ∀ i, active s (x i))
    (crit : ∀ i, A.IsHeightCritical s (x i))
    (h₁ : A.height s (x 1) = A.height s (x 0)) (h₂ : A.height s (x 3) = A.height s (x 2)) :
    False := by
  have bound := (regular.2.2 s x inj core act crit
    (by simp [disjointCriticalGaps, heightCoord, h₁, h₂])).1
  simp [Module.finrank_prod] at bound

/-- One compactly supported relative perturbation meets the physical critical-height,
frozen-sheet projection and independently supplied atlas tests together (F l.587–601). -/
theorem FlagFamily.exists_relative_family_criticalHeightComparisons
    {I : Type*} [Countable I] (A : FlagFamily M) {r : ℕ} (C : I → FlagJetChart ι r d 3)
    (budget : 7 ≤ d) (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : E → ℝ) (a : P) (A' : FlagFamily M),
      CriticalHeightComparisons A'.height A'.core (fun s p => (s, A.embed s p) ∈ W) ∧
      (∀ i, IsRegularParameterOn ((C i).family b) ((C i).familyDomain b) 0 a) ∧
      RegularProjectionTiesWithTangents A'.projection A'.core (fun s p => (s, A.embed s p) ∈ W) d ∧
      (∀ s p, (s, A.embed s p) ∉ W →
        mvfderiv 𝓘(ℝ, FlagSourcePlane) (A'.projection s) p =
          mvfderiv 𝓘(ℝ, FlagSourcePlane) (A.projection s) p) ∧
      (∀ k ≤ 5, ∀ z, ‖iteratedFDeriv ℝ k (projectedPolynomialMotion e b a) z‖ < ε) ∧
      A'.core = A.core ∧
      (∀ s p, A'.embed s p = A.embed s p + projectedPolynomialMotion e b a (s, A.embed s p)) ∧
      (∀ s p, (s, A.embed s p) ∉ W → A'.embed s p = A.embed s p) ∧
      ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧ ∀ s ∈ T, A'.embed s = A.embed s := by
  let extra b (a : P) := CriticalHeightComparisons (fun s p =>
    A.height s p + flagPolynomialEval d b (e (s, A.embed s p)) (a 2)) A.core
    (fun s p => (s, A.embed s p) ∈ W)
  obtain ⟨b, a, A', crit, atlas, proj, frozen, geom⟩ :=
    A.exists_relative_family_regularProjectionTiesWithTangents_and C e ho hc hend hW hR extra
      (fun b hb hs => by
        simpa only [extra, ← hs, mem_support, comp_apply] using
          A.ae_criticalHeightComparisons e hb budget) hε
  have heq : A'.height = fun s p => A.height s p +
      flagPolynomialEval d b (e (s, A.embed s p)) (a 2) := by
    funext s p
    simp [FlagFamily.height, FlagFamily.projection, geom.2.2.1, projectedPolynomialMotion,
      Fin.sum_univ_three]
  exact ⟨b, a, A', heq.symm ▸ geom.2.1.symm ▸ crit, atlas, proj, frozen, geom⟩

end ExoticS4.Movie
