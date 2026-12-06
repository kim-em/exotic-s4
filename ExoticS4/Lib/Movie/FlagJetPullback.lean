/-
Projection jets on immersed space-time source charts (F l.587–601; S8 §5).
-/
module

public import ExoticS4.Lib.Movie.FlagMultijetPerturbation
public import ExoticS4.Lib.Movie.ProjectionAtlasAdapters
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import TauCeti.Analysis.Calculus.Jet.Symmetric
public import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Prescribing projected source jets by an ambient displacement

A split source immersion has a smooth local retraction. Compose prescribed
local Taylor polynomials with those retractions and lift through the spatial
projection. The preceding simultaneous ambient interpolation then realizes
all their source jets.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Function Filter Set TauCeti
open scoped ContDiff Topology

variable {X E V W ι : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [Fintype ι]

/-- A smooth immersed map from a finite-dimensional track has a smooth left
inverse as a germ at each point with injective differential. -/
theorem exists_smooth_local_leftInverse [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    {e : X → E} {p : X} (he : ContDiffAt ℝ ∞ e p)
    (hinj : Injective (fderiv ℝ e p)) :
    ∃ ρ : E → X, ContDiffAt ℝ ∞ ρ (e p) ∧ (ρ ∘ e) =ᶠ[𝓝 p] id := by
  let : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  let D := fderiv ℝ e p
  let hD := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
  let L := hD.leftInverse
  let g := L ∘ e
  let one : X ≃L[ℝ] X := ContinuousLinearEquiv.refl ℝ X
  have hg : ContDiffAt ℝ ∞ g p := L.contDiff.contDiffAt.comp p he
  have heq : L ∘L D = (one : X →L[ℝ] X) :=
    ContinuousLinearMap.ext hD.leftInverse_leftInverse
  have hgD : HasFDerivAt g (one : X →L[ℝ] X) p :=
    heq ▸ L.hasFDerivAt.comp p (he.differentiableAt (by simp)).hasFDerivAt
  let ρ := hg.localInverse hgD (by simp) ∘ L
  exact ⟨ρ, (hg.to_localInverse hgD (by simp)).comp (e p) L.contDiff.contDiffAt,
    (hg.hasStrictFDerivAt hgD (by simp)).eventually_left_inverse⟩

private theorem pullback_sameJet {e : X → E} {f g : E → V} {p : X} {r : ℕ}
    (he : ContDiffAt ℝ ∞ e p) (hf : ContDiffAt ℝ ∞ f (e p)) (hg : ContDiffAt ℝ ∞ g (e p))
    (h : SameJetAt ℝ r (e p) f g) : SameJetAt ℝ r p (f ∘ e) (g ∘ e) :=
  sameJetAt_iff.mpr fun k hk =>
    (iteratedFDeriv_comp hf he (i := k) (by simp)).trans
      ((FormalMultilinearSeries.taylorComp_congr
        (fun i hi => h.iteratedFDeriv_eq (hi.trans hk)) (fun _ _ _ => rfl)).trans
        (iteratedFDeriv_comp hg he (i := k) (by simp)).symm)

/-- Independent finite jets of the projected displacement on finitely many
immersed tracks can be prescribed by one common ambient coefficient vector.
The tracks and the differentials are geometric inputs. The retractions,
projection splitting and interpolating coefficient vector are constructed. -/
theorem SupportedFlagJets.prescribes_projected_sourceJets
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {r : ℕ} {e : ι → X → E} {p : ι → X} {U : Set E}
    (F : SupportedFlagJets (V := V) r (fun i => e i (p i)) U)
    (he : ∀ i, ContDiffAt ℝ ∞ (e i) (p i))
    (hinj : ∀ i, Injective (fderiv ℝ (e i) (p i)))
    (π : V →L[ℝ] W) (hπ : Surjective π)
    (j : FlagJetCoefficients X W ι r) :
    ∃ a : FlagJetCoefficients E V ι r, ∀ i (k : Fin (r + 1)),
      iteratedFDeriv ℝ k.val (fun x => π (F.family (e i x) a)) (p i) = (j i).val k := by
  choose ρ hρ hret using fun i => exists_smooth_local_leftInverse (he i) (hinj i)
  let L := projectionLift π hπ
  let Q (i : ι) := finiteJetPolynomial r (j i).val (p i)
  let g (i : ι) := L ∘ Q i ∘ ρ i
  have hg (i : ι) : ContDiffAt ℝ ∞ (g i) (e i (p i)) :=
    L.contDiff.contDiffAt.comp _ ((contDiff_finiteJetPolynomial r _ _).contDiffAt.comp _ (hρ i))
  let a : FlagJetCoefficients E V ι r := fun i =>
    ⟨fun k => iteratedFDeriv ℝ k.val (g i) (e i (p i)),
      iteratedFDeriv_mem_symmetricJets (hg i) (by simp)⟩
  have hA (i : ι) : SameJetAt ℝ r (e i (p i)) (fun x => F.family x a) (g i) :=
    sameJetAt_iff.mpr fun n hn => F.interpolate a i ⟨n, Nat.lt_succ_of_le hn⟩
  refine ⟨a, fun i k => ?_⟩
  have hpull := pullback_sameJet (he i) (F.smooth_displacement a).contDiffAt (hg i) (hA i)
  have heq : (fun x => π (g i (e i x))) =ᶠ[𝓝 (p i)] Q i :=
    (hret i).mono fun x hx =>
      (projectionLift_rightInverse π hπ _).trans (congrArg (Q i) hx)
  have hπ₁ := π.iteratedFDeriv_comp_left ((F.smooth_displacement a).contDiffAt.comp _ (he i))
    (i := k.val) (by simp : (k.val : ℕ∞ω) ≤ ∞)
  have hπ₂ := π.iteratedFDeriv_comp_left ((hg i).comp _ (he i))
    (i := k.val) (by simp : (k.val : ℕ∞ω) ≤ ∞)
  exact hπ₁.trans ((congrArg _ (hpull.iteratedFDeriv_eq (Nat.le_of_lt_succ k.isLt))).trans
    (hπ₂.symm.trans ((heq.iteratedFDeriv ℝ k.val).eq_of_nhds.trans
      (iteratedFDeriv_finiteJetPolynomial_self r _ _ k ((mem_symmetricJets.mp (j i).property) k)))))

/-- The coefficient-to-projected-source-jet map is continuous linear and
has surjective derivative. Thus the supported family supplies actual jet
directions for a subsequent transversality argument (F l.587–601, S8 §5.2). -/
theorem SupportedFlagJets.exists_projectedSourceJetSubmersion
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {r : ℕ} {e : ι → X → E} {p : ι → X} {U : Set E}
    (F : SupportedFlagJets (V := V) r (fun i => e i (p i)) U)
    (he : ∀ i, ContDiffAt ℝ ∞ (e i) (p i))
    (hinj : ∀ i, Injective (fderiv ℝ (e i) (p i)))
    (π : V →L[ℝ] W) (hπ : Surjective π) :
    ∃ J : FlagJetCoefficients E V ι r →L[ℝ] FlagJetCoefficients X W ι r,
      (∀ a, Surjective (fderiv ℝ J a)) ∧
      ∀ a i (k : Fin (r + 1)), (J a i).val k =
        iteratedFDeriv ℝ k.val (fun x => π (F.family (e i x) a)) (p i) := by
  let A := FlagJetCoefficients E V ι r
  let g (i : ι) (x : X) : A →L[ℝ] W := π ∘L F.family (e i x)
  have hg (i : ι) : ContDiffAt ℝ ∞ (g i) (p i) :=
    contDiffAt_const.clm_comp (F.smooth.contDiffAt.comp _ (he i))
  let R (i : ι) : A →L[ℝ] ((k : Fin (r + 1)) → X [×k.val]→L[ℝ] W) :=
    ContinuousLinearMap.pi fun k => (iteratedFDeriv ℝ k.val (g i) (p i)).flipLinear
  have hR (a : A) (i : ι) (k : Fin (r + 1)) :
      R i a k = iteratedFDeriv ℝ k.val (fun x => π (F.family (e i x) a)) (p i) := by
    let read : (A →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W a
    have hcomp := read.iteratedFDeriv_comp_left (hg i) (i := k.val) (by simp)
    calc
      R i a k = read.compContinuousMultilinearMap (iteratedFDeriv ℝ k.val (g i) (p i)) := by
        ext v
        rfl
      _ = iteratedFDeriv ℝ k.val (fun x => π (F.family (e i x) a)) (p i) := hcomp.symm
  have hsym (i : ι) (a : A) : R i a ∈ symmetricJets ℝ X W r :=
    (funext (hR a i)).symm ▸ iteratedFDeriv_mem_symmetricJets
      ((hg i).clm_apply contDiffAt_const) (by simp)
  let J : A →L[ℝ] FlagJetCoefficients X W ι r :=
    ContinuousLinearMap.pi fun i => (R i).codRestrict _ (hsym i)
  have hJ : Surjective J := fun j =>
    let ⟨a, ha⟩ := F.prescribes_projected_sourceJets he hinj π hπ j
    ⟨a, funext fun i => Subtype.ext (funext fun k => (hR a i k).trans (ha i k))⟩
  exact ⟨J, fun a => J.hasFDerivAt.fderiv.symm ▸ hJ, hR⟩

end ExoticS4.Movie
