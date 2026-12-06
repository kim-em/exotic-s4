module

public import ExoticS4.Lib.Movie.FlagPolynomialTransversality
public import ExoticS4.Lib.Movie.FlagJetPullback
public import TauCeti.Analysis.Calculus.Morse.Basic
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-! # Transversality of the actual source multijets

F l.587–601. On arbitrary immersed active tracks the same supported polynomial
coefficient space gives independent source jets. Parametric Sard can therefore
test equations written in source coordinates throughout a chart.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Topology

variable {ι S X Y : Type*} [Fintype ι]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

local notation "E" => EuclideanSpace ℝ ι
local notation "Jet" => SymmetricJet ℝ
local notation "IdL" => ContinuousLinearMap.id ℝ ℝ

/-- Pullback along an immersed track is onto on scalar symmetric jets of
every finite order (F l.587–601). A local left inverse at the centre
provides a right inverse on jets. -/
theorem surjective_immersedFlagJetPullback [FiniteDimensional ℝ S] (r : ℕ) {e : S → E} {p : S}
    (he : ContDiffAt ℝ ∞ e p) (hinj : Injective (fderiv ℝ e p)) :
    Surjective (symmetricJetCoordChange r e (fun _ => IdL) p) := by
  obtain ⟨ρ, hρ, hret⟩ := exists_smooth_local_leftInverse he hinj
  intro j
  refine ⟨symmetricJetCoordChange r ρ (fun _ => IdL) (e p) j, ?_⟩
  rw [symmetricJetCoordChange_comp hρ (contDiffAt_const (c := IdL)) (he.of_le (by simp))
    (contDiffAt_const (c := IdL)) (by simp)]
  simp only [ContinuousLinearMap.id_comp,
    symmetricJetCoordChange_congr hret (EventuallyEq.refl _ _), symmetricJetCoordChange_id,
    ContinuousLinearMap.id_apply]

/-- Simultaneous pullback to all active tracks and displacement components (F l.587–601). -/
def flagSourcePullback {k m : ℕ} (r : ℕ) (e : Fin k → S → E) (p : Fin k → S) :
    (Fin k → Fin m → Jet E ℝ r) →L[ℝ] (Fin k → Fin m → Jet S ℝ r) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (symmetricJetCoordChange r (e i) (fun _ => IdL) (p i)).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Jet E ℝ r) j).comp
        (ContinuousLinearMap.proj i))

/-- The spatial polynomial on a track has precisely the pulled-back jet,
including all derivatives through `r` (F l.587–601). -/
theorem flagSourcePullback_derivatives {k m r d : ℕ} (e : Fin k → S → E) (p : Fin k → S)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (a : Fin m → FlagPolynomialCoefficients ι d)
    (i : Fin k) (j : Fin m) (he : ContDiffAt ℝ ∞ (e i) (p i)) :
    SymmetricJet.toJets ℝ S ℝ r (flagSourcePullback r e p
      (flagConfigurationJets r d b (fun i => e i (p i)) a) i j) =
      fun n : Fin (r+1) => iteratedFDeriv ℝ n.val
        (fun u => flagPolynomialEval d b (e i u) (a j)) (p i) := by
  let f (z : E) := flagPolynomialEval d b z (a j)
  have hf : ContDiff ℝ ∞ f := (contDiff_flagPolynomialEval d hb).clm_apply contDiff_const
  let w := e i (p i)
  let J := SymmetricJet.mk (fun n : Fin (r+1) => iteratedFDeriv ℝ n.val f w)
    (iteratedFDeriv_mem_symmetricJets hf.contDiffAt (by simp))
  have heq : flagPolynomialJet r d b w (a j) = J := SymmetricJet.toJets_injective
    (by simpa only [J, SymmetricJet.toJets_mk] using flagPolynomialJet_derivatives r d hb w (a j))
  change SymmetricJet.toJets ℝ S ℝ r (symmetricJetCoordChange r (e i) (fun _ => IdL)
    (p i) (flagPolynomialJet r d b w (a j))) = _
  rw [heq]
  exact toJets_symmetricJetCoordChange_iteratedFDeriv hf.contDiffAt (by simp) he
    (contDiffAt_const (c := IdL))

/-- Almost-everywhere transversality for a normal equation in actual source
jets on a configuration chart. Frozen data may enter through its base variable.
Interpolation and pointwise immersion give the ambient coefficient rank
(F l.587–601). -/
theorem ae_regular_flagSourceEquation [FiniteDimensional ℝ S] {k m r d : ℕ}
    (hd : r + (r + 1) * k ≤ d)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (e : Fin (k + 1) → S → E) (p : X → Fin (k + 1) → S)
    (R : X × (Fin (k + 1) → Fin m → Jet S ℝ r) → Y)
    (U : Set (X × (Fin m → FlagPolynomialCoefficients ι d)))
    (hp : ∀ z ∈ U, ∀ i, ContDiffAt ℝ ∞ (p · i) z.1)
    (he : ∀ z ∈ U, ∀ i, ContDiffAt ℝ ∞ (e i) (p z.1 i))
    (hi : ∀ z ∈ U, ∀ i, Injective (fderiv ℝ (e i) (p z.1 i)))
    (hsep : ∀ z ∈ U, Injective (fun i => e i (p z.1 i)))
    (hactive : ∀ z ∈ U, ∀ i, b (e i (p z.1 i)) ≠ 0)
    (hR : ∀ z ∈ U, let w := (z.1, flagSourcePullback r e (p z.1)
      (flagConfigurationJets r d b (fun i => e i (p z.1 i)) z.2))
      R w = 0 → ContDiffAt ℝ ∞ R w ∧ Surjective (fderiv ℝ R w)) :
    ∀ᵐ a ∂Measure.addHaar, IsRegularParameterOn (fun z => R (z.1, flagSourcePullback r e (p z.1)
      (flagConfigurationJets r d b (fun i => e i (p z.1 i)) z.2))) U 0 a := by
  let J := Fin (k + 1) → Fin m → Jet E ℝ r
  let G (w : X × J) := flagSourcePullback r e (p w.1) w.2
  let Φ (w : X × J) := (w.1, G w)
  apply ae_regular_flagJetEquation hd hb (fun x i => e i (p x i)) (R ∘ Φ) U
    (fun z hz i => (he z hz i).comp z.1 (hp z hz i)) hsep hactive
  intro z hz
  let w := (z.1, flagConfigurationJets r d b (fun i => e i (p z.1 i)) z.2)
  have hG : ContDiffAt ℝ ∞ G w := contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (((he z hz i).symmetricJetCoordChange (r := r) (contDiffAt_const (c := IdL)) (by simp)).comp
      w ((hp z hz i).comp w contDiffAt_fst)).clm_apply
      ((contDiffAt_apply ℝ _ j _).comp w ((contDiffAt_apply ℝ _ i _).comp w contDiffAt_snd))
  have hL : Surjective (flagSourcePullback (m := m) r e (p z.1)) := fun t =>
    let lift (i) (j) := surjective_immersedFlagJetPullback r (he z hz i) (hi z hz i) (t i j)
    ⟨fun i j => (lift i j).choose, funext fun i => funext fun j => (lift i j).choose_spec⟩
  have hΦ : ContDiffAt ℝ ∞ Φ w := contDiffAt_fst.prodMk hG
  have hsub : Surjective (fderiv ℝ Φ w) :=
    surjective_fderiv_configuration_jet_graph (hG.differentiableAt (by simp)) _ hL rfl
  intro _ hzero
  obtain ⟨hr, hs⟩ := hR z hz hzero
  exact ⟨hr.comp w hΦ, (fderiv_comp w (hr.differentiableAt (by simp))
    (hΦ.differentiableAt (by simp))) ▸ hs.comp hsub⟩

private def sourceSlope : Jet S ℝ 1 →L[ℝ] (S →L[ℝ] ℝ) :=
  (continuousMultilinearCurryFin1 ℝ S ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun n : Fin 2 => S [×n.val]→L[ℝ] ℝ) 1).comp
      (SymmetricJet.toJets ℝ S ℝ 1))

private theorem surjective_sourceSlope : Surjective (sourceSlope (S := S)) := by
  intro L
  let j := SymmetricJet.mk (fun n : Fin 2 => iteratedFDeriv ℝ n.val L 0)
    (iteratedFDeriv_mem_symmetricJets (n := ∞) L.contDiff.contDiffAt (by simp))
  refine ⟨j, ContinuousLinearMap.ext fun v => ?_⟩
  simp [sourceSlope, j, SymmetricJet.toJets_mk, continuousMultilinearCurryFin1_apply,
    iteratedFDeriv_one_apply, L.hasFDerivAt.fderiv]

/-- For almost every coefficient, the actual displaced height has only
nondegenerate critical points on an active immersed source chart. The same
array of coefficients may be used for other components, charts and multijet
tests. With a two-dimensional chart this supplies the Morse-height part
of initial admission (F l.587–598). -/
theorem ae_morse_flagPolynomial_on_immersedSource [FiniteDimensional ℝ S]
    {m d : ℕ} (hd : 1 ≤ d) (j : Fin m)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) {e : S → E} (he : ContDiff ℝ ∞ e)
    {H : S → ℝ} (hH : ContDiff ℝ ∞ H) (U : Set S)
    (hi : ∀ x ∈ U, Injective (fderiv ℝ e x)) (ha : ∀ x ∈ U, b (e x) ≠ 0) :
    ∀ᵐ a : Fin m → FlagPolynomialCoefficients ι d ∂Measure.addHaar,
      HasNondegenerateCriticalPointsOn (fun x => H x + flagPolynomialEval d b (e x) (a j)) U := by
  let J := Fin 1 → Fin m → Jet S ℝ 1
  let read : J →L[ℝ] (S →L[ℝ] ℝ) := sourceSlope.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Jet S ℝ 1) j).comp
      (ContinuousLinearMap.proj (0 : Fin 1)))
  have hread : Surjective read := fun L =>
    let ⟨w, hw⟩ := surjective_sourceSlope L
    ⟨fun _ _ => w, hw⟩
  let R (p : S × J) := fderiv ℝ H p.1 + read p.2
  have hR : ContDiff ℝ ∞ R := ((hH.fderiv_right (by simp)).comp contDiff_fst).add
    (read.contDiff.comp contDiff_snd)
  have hRs (p : S × J) : Surjective (fderiv ℝ R p) := by
    have hd : HasFDerivAt (fun z => R (p.1, z)) read p.2 :=
      read.hasFDerivAt.const_add (fderiv ℝ H p.1)
    have hslice := fderiv_slice_right (hR.differentiable (by simp) p)
    exact Function.Surjective.of_comp (f := ⇑(fderiv ℝ R p)) (g := ⇑(ContinuousLinearMap.inr ℝ _ _))
      (show Surjective ((fderiv ℝ R p).comp (ContinuousLinearMap.inr ℝ _ _)) from
        (hd.fderiv.symm.trans hslice) ▸ hread)
  let track (_ : Fin 1) := e
  let nodes (x : S) (_ : Fin 1) := x
  let Q (z : S × (Fin m → FlagPolynomialCoefficients ι d)) := R (z.1,
    flagSourcePullback 1 track (nodes z.1)
      (flagConfigurationJets 1 d b (fun _ => e z.1) z.2))
  have hreg := ae_regular_flagSourceEquation (k := 0) (r := 1) (by simpa using hd) hb track nodes R
    (U ×ˢ univ) (fun _ _ _ => contDiffAt_id) (fun _ _ _ => he.contDiffAt)
    (fun z hz _ => hi z.1 hz.1) (fun _ _ i j _ => (Fin.eq_zero i).trans (Fin.eq_zero j).symm)
    (fun z hz _ => ha z.1 hz.1) (fun _ _ _ => ⟨hR.contDiffAt, hRs _⟩)
  let A := Fin m → FlagPolynomialCoefficients ι d
  let g (a : A) (x : S) := H x + flagPolynomialEval d b (e x) (a j)
  have hg : ContDiff ℝ ∞ (fun z : S × A => g z.2 z.1) :=
    (hH.comp contDiff_fst).add
      (((contDiff_flagPolynomialEval d hb).comp (he.comp contDiff_fst)).clm_apply
        ((contDiff_apply ℝ _ j).comp contDiff_snd))
  have hga (a : A) : ContDiff ℝ ∞ (g a) := hg.comp (contDiff_id.prodMk contDiff_const)
  have heq (x : S) (a : A) : Q (x, a) = fderiv ℝ (g a) x := by
    have hs := flagSourcePullback_derivatives (r := 1) track (nodes x) hb a (0 : Fin 1) j
      he.contDiffAt
    have hmove : ContDiff ℝ ∞ (fun x => flagPolynomialEval d b (e x) (a j)) :=
      ((contDiff_flagPolynomialEval d hb).comp he).clm_apply contDiff_const
    change fderiv ℝ H x + _ = _
    rw [show fderiv ℝ (g a) x = _ from ((hH.differentiable (by simp) x).hasFDerivAt.add
      (hmove.differentiable (by simp) x).hasFDerivAt).fderiv]
    apply congrArg (fderiv ℝ H x + ·)
    ext v
    exact (congrArg (fun t : S [×1]→L[ℝ] ℝ => t (fun _ => v)) (congrFun hs 1)).trans
      (iteratedFDeriv_one_apply _)
  have hQ : ContDiff ℝ ∞ Q := by
    have hgrad : ContDiff ℝ ∞ (fun z : S × A => fderiv ℝ (g z.2) z.1) :=
      ContDiff.fderiv (f := fun z : S × A => g z.2)
        (hg.comp (contDiff_snd.prodMk contDiff_fst.snd)) contDiff_fst (by simp)
    exact (show Q = (fun z : S × A => fderiv ℝ (g z.2) z.1) from
      funext fun ⟨x, a⟩ => heq x a).symm ▸ hgrad
  filter_upwards [hreg] with a hreg
  apply hasNondegenerateCriticalPointsOn_iff.mpr
  intro x hx hzero
  have hs := isRegularParameterOn_iff.mp hreg x
    (show (x, a) ∈ U ×ˢ univ from ⟨hx, mem_univ _⟩) ((heq x a).trans hzero)
  have hslice := fderiv_slice_left (hQ.differentiable (by simp) (x, a))
  have hactual : Surjective (fderiv ℝ (fderiv ℝ (g a)) x) :=
    (funext fun y => heq y a) ▸ hslice.symm ▸ hs
  exact ⟨(hga a).contDiffAt.of_le (by simp), hzero,
    (ContinuousLinearMap.isInvertible_iff_surjective_of_finrank_eq
      ContinuousLinearMap.dual_finrank_eq.symm).mpr hactual⟩

end ExoticS4.Movie
