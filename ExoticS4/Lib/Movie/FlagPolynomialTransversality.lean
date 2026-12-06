module

public import ExoticS4.Lib.Movie.FlagPolynomialJets
public import ExoticS4.Lib.Movie.FlagMultijetPerturbation
public import TauCeti.Analysis.Fredholm.LevelSet.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Parametric transversality for supported flag perturbations

On a configuration chart the full active jets are independent coordinates.
The remaining normal equation can depend on the configuration, including
frozen sheets. Its total derivative in these variables is the geometric rank
test. F lines 587–601 require one choice for all charts and all tests.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open TauCeti Function Set MeasureTheory
open scoped ContDiff Topology

variable {ι X Y : Type*} [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "E" => EuclideanSpace ℝ ι

/-- Full active jets of the displacement components at the chosen centres,
linear in one array of polynomial coefficients (F lines 587–601). -/
def flagConfigurationJets {k m : ℕ} (r d : ℕ) (b : E → ℝ) (z : Fin k → E) :
    (Fin m → FlagPolynomialCoefficients ι d) →L[ℝ] (Fin k → Fin m → SymmetricJet ℝ E ℝ r) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun j =>
    (flagPolynomialJet r d b (z i)).comp (ContinuousLinearMap.proj j)

/-- The parameter supplies all components independently at every active tuple. -/
theorem surjective_flagConfigurationJets {k r d m : ℕ} (hd : r + (r + 1) * k ≤ d)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (z : Fin (k + 1) → E) (hz : Injective z)
    (hbz : ∀ i, b (z i) ≠ 0) : Surjective (flagConfigurationJets (m := m) r d b z) :=
  fun J =>
    let h (j : Fin m) := surjective_flagPolynomialJet hd z hz hb hbz (fun i => J i j)
    ⟨fun j => (h j).choose, funext fun i => funext fun j => congrFun (h j).choose_spec i⟩

private theorem contDiffAt_configurationJets {k r d m : ℕ} {b : E → ℝ}
    (hb : ContDiff ℝ ∞ b) {z : X → Fin k → E} {x : X} (hz : ∀ i, ContDiffAt ℝ ∞ (z · i) x)
    (a : Fin m → FlagPolynomialCoefficients ι d) :
    ContDiffAt ℝ ∞ (fun q : X × (Fin m → FlagPolynomialCoefficients ι d) =>
      flagConfigurationJets r d b (z q.1) q.2) (x, a) :=
  show ContDiffAt ℝ ∞ (fun q : X × (Fin m → FlagPolynomialCoefficients ι d) =>
    fun i j => flagPolynomialJet r d b (z q.1 i) (q.2 j)) (x, a) from
  by
    apply contDiffAt_pi.mpr
    refine fun i => contDiffAt_pi.mpr fun j => ?_
    apply (contDiff_flagPolynomialJet_apply r d hb).contDiffAt.comp (x, a)
      (f := fun q : X × (Fin m → FlagPolynomialCoefficients ι d) => (z q.1 i, q.2 j))
    exact ((hz i).comp (x, a) contDiffAt_fst).prodMk
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin m => FlagPolynomialCoefficients ι d) j).contDiff.contDiffAt.comp _
          contDiffAt_snd)

/-- Keeping the base coordinate makes a smooth coefficient-linear family a submersion
where its coefficient map is onto (F l.587–601). -/
theorem surjective_fderiv_configuration_jet_graph
    {A J : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup J] [NormedSpace ℝ J] {F : X × A → J} {x : X} {a : A}
    (hF : DifferentiableAt ℝ F (x, a)) (L : A →L[ℝ] J) (hL : Surjective L)
    (he : (fun c => F (x, c)) = L) :
    Surjective (fderiv ℝ (fun q : X × A => (q.1, F q)) (x, a)) :=
  have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, a))).prodMk hF.hasFDerivAt
  fun ⟨v, w⟩ =>
    let ⟨c, hc⟩ := hL (w - fderiv ℝ (fun y => F (y, a)) x v)
    ⟨(v, c), hd.fderiv.symm ▸ Prod.ext rfl
      ((fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hF (v, c)).trans
        (by simp [he, L.hasFDerivAt.fderiv, hc]))⟩

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- Supported multijet transversality on a configuration chart (F lines 587–601).
The normal equation `R` only needs smoothness and full rank at its zeros in
configuration and independent active-jet variables. Frozen rows can depend on
the configuration. The conclusion concerns derivatives with the perturbation
held fixed. The domain may impose open rank conditions on the displaced jets. -/
theorem ae_regular_flagJetEquation {k r d m : ℕ} (hd : r + (r + 1) * k ≤ d)
    {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (z : X → Fin (k + 1) → E)
    (R : X × (Fin (k + 1) → Fin m → SymmetricJet ℝ E ℝ r) → Y)
    (U : Set (X × (Fin m → FlagPolynomialCoefficients ι d)))
    (hz : ∀ p ∈ U, ∀ i, ContDiffAt ℝ ∞ (z · i) p.1)
    (hsep : ∀ p ∈ U, Injective (z p.1)) (hbz : ∀ p ∈ U, ∀ i, b (z p.1 i) ≠ 0)
    (hR : ∀ p ∈ U, let w := (p.1, flagConfigurationJets r d b (z p.1) p.2)
      R w = 0 → ContDiffAt ℝ ∞ R w ∧ Surjective (fderiv ℝ R w)) :
    ∀ᵐ a ∂Measure.addHaar, IsRegularParameterOn
      (fun p => R (p.1, flagConfigurationJets r d b (z p.1) p.2)) U 0 a :=
  let F := fun p : X × (Fin m → FlagPolynomialCoefficients ι d) =>
    flagConfigurationJets r d b (z p.1) p.2
  let G := fun p : X × (Fin m → FlagPolynomialCoefficients ι d) => (p.1, F p)
  have hF (p) (hp : p ∈ U) : ContDiffAt ℝ ∞ F p :=
    contDiffAt_configurationJets hb (hz p hp) p.2
  have hG (p) (hp : p ∈ U) : ContDiffAt ℝ ∞ G p := contDiffAt_fst.prodMk (hF p hp)
  have hsub (p) (hp : p ∈ U) : Surjective (fderiv ℝ G p) :=
    surjective_fderiv_configuration_jet_graph ((hF p hp).differentiableAt (by simp)) _
      (surjective_flagConfigurationJets hd hb _ (hsep p hp) (hbz p hp)) rfl
  ae_isRegularParameterOn Measure.addHaar (f := R ∘ G) (U := U) (c := 0) (n := ∞)
    (fun p hp h => ((hR p hp h).1.comp p (hG p hp) : ContDiffAt ℝ ∞ (R ∘ G) p))
    (fun p hp h => (fderiv_comp p ((hR p hp h).1.differentiableAt (by simp))
      ((hG p hp).differentiableAt (by simp))).symm ▸ (hR p hp h).2.comp (hsub p hp))
    (by simp)

section Motion

open scoped Manifold
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A single ambient motion for countably many almost-everywhere jet tests
(F lines 587–601). The core chart identifies space-time with Euclidean
coordinates; the vectors specify the lifted displacement of each component.
Both the joint derivative budget and all tests use the same coefficient. -/
theorem exists_small_relative_flagPolynomial {d m : ℕ} {I : Type*} [Countable I]
    (e : (ℝ × V) ≃L[ℝ] E) (v : Fin m → V) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport (b ∘ e)) {U : Set V}
    (hU : tsupport (b ∘ e) ⊆ Ioo (0 : ℝ) 1 ×ˢ U)
    (tests : I → Set (Fin m → FlagPolynomialCoefficients ι d))
    (h : ∀ i, ∀ᵐ a ∂Measure.addHaar, a ∈ tests i) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Fin m → FlagPolynomialCoefficients ι d, (∀ i, a ∈ tests i) ∧
      let u := fun q : ℝ × V => ∑ j, flagPolynomialEval d b (e q) (a j) • v j
      tsupport u ⊆ tsupport (b ∘ e) ∧ (∀ k ≤ 5, ∀ q, ‖iteratedFDeriv ℝ k u q‖ < ε) ∧
      ∃ Φ : ℝ → V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, (∀ s y, Φ s y = y + u (s, y)) ∧
        (∀ s y, s ∉ Ioo (0 : ℝ) 1 ∨ y ∉ U → Φ s y = y) ∧
        ContDiff ℝ ∞ (fun q : ℝ × V => Φ q.1 q.2) := by
  let A := Fin m → FlagPolynomialCoefficients ι d
  let g (q : ℝ × V) : A →L[ℝ] V := ∑ j, (ContinuousLinearMap.toSpanSingleton ℝ (v j)).comp
    ((flagPolynomialEval d b (e q)).comp (ContinuousLinearMap.proj j))
  have hg : ContDiff ℝ ∞ g := ContDiff.sum fun j _ =>
    contDiff_const.clm_comp (((contDiff_flagPolynomialEval d hb).comp e.contDiff).clm_comp
      (contDiff_const (c := ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin m => FlagPolynomialCoefficients ι d) j)))
  have hzero (q : ℝ × V) (hq : (b ∘ e) q = 0) : g q = 0 := by
    simp [g, flagPolynomialEval, show b (e q) = 0 from hq]
  have hs : tsupport g ⊆ tsupport (b ∘ e) :=
    closure_mono fun q hq hbq => hq (hzero q hbq)
  have hev := eventually_relative_diffeomorphisms_of_linearFamily 5 hg
    (hc.isCompact.of_isClosed_subset isClosed_closure hs) (hs.trans hU) hε
  have hdense : Dense {a : A | ∀ i, a ∈ tests i} :=
    Measure.dense_of_ae (μ := Measure.addHaar) (ae_all_iff.mpr h)
  obtain ⟨a, ha, hat⟩ := (hev.and_frequently (mem_closure_iff_frequently.mp (hdense 0))).exists
  have heval (q : ℝ × V) : g q a = ∑ j, flagPolynomialEval d b (e q) (a j) • v j := by
    simp [g, A]
  have has : tsupport (fun q => g q a) ⊆ tsupport (b ∘ e) :=
    closure_mono fun q hq hbq => hq (by simp [hzero q hbq])
  exact ⟨a, hat, funext heval ▸ has, funext heval ▸ ha⟩

end Motion

end ExoticS4.Movie
