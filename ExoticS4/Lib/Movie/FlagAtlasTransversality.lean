module

public import ExoticS4.Lib.Movie.FlagPolynomialTransversality
public import ExoticS4.Lib.Movie.RelativeFlagFamily
public import TauCeti.Analysis.Calculus.Jet.Equivalence

/-!
# One relative motion on overlapping configuration charts

For the relative genericity step of F l.587–601, the active open set can be
the union of overlapping space-time boxes. A common cutoff is nonzero on
that entire open set. The arity, source dimension, normal codimension and
equation can all vary with the chart. The result applies to smooth normal
equations of full joint rank, including equations involving frozen rows.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Function Set MeasureTheory TauCeti
open scoped ContDiff Manifold Topology

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A chart of an ordered configuration equation in independent active jets.
The extra source variables can include the positions of protected sheets. -/
structure FlagJetChart (ι : Type*) [Fintype ι] (r d m : ℕ) where
  /-- One less than the number of distinct active points. -/
  k : ℕ
  /-- Degree bound for independent Hermite interpolation. -/
  degree : r + (r + 1) * k ≤ d
  /-- Dimension of the configuration chart, including outer time. -/
  dim : ℕ
  /-- Number of normal equations. -/
  codim : ℕ
  /-- Ambient space-time centers for the active sources. -/
  centers : (Fin dim → ℝ) → Fin (k + 1) → EuclideanSpace ℝ ι
  /-- Configuration and coefficient pairs on which to test the equation. -/
  domain : Set ((Fin dim → ℝ) × (Fin m → FlagPolynomialCoefficients ι d))
  /-- Each center depends smoothly on the configuration. -/
  smooth : ∀ p ∈ domain, ∀ i, ContDiffAt ℝ ∞ (centers · i) p.1
  /-- The active source centers are pairwise distinct. -/
  distinct : ∀ p ∈ domain, Injective (centers p.1)
  /-- Open minor conditions can be imposed in the independent-jet coordinates. -/
  jetDomain : Set ((Fin dim → ℝ) × (Fin (k + 1) → Fin m → SymmetricJet ℝ (EuclideanSpace ℝ ι) ℝ r))
  /-- Local normal equations in configuration and independent jet coordinates. -/
  equation : (Fin dim → ℝ) × (Fin (k + 1) → Fin m → SymmetricJet ℝ (EuclideanSpace ℝ ι) ℝ r) →
    (Fin codim → ℝ)

namespace FlagJetChart

variable {r d m : ℕ}

/-- The actual equation with the common polynomial jet substituted. -/
def family (C : FlagJetChart ι r d m) (b : E → ℝ)
    (p : (Fin C.dim → ℝ) × (Fin m → FlagPolynomialCoefficients ι d)) : Fin C.codim → ℝ :=
  C.equation (p.1, flagConfigurationJets r d b (C.centers p.1) p.2)

/-- Restrict the actual domain to the chosen jet stratum chart. -/
def familyDomain (C : FlagJetChart ι r d m) (b : E → ℝ) :=
  {p ∈ C.domain | (p.1, flagConfigurationJets r d b (C.centers p.1) p.2) ∈ C.jetDomain}

/-- The rank hypothesis is on the independent jets and the configuration.
This avoids requiring regularity in the unknown chosen coefficient. -/
def RegularEquation (C : FlagJetChart ι r d m) : Prop :=
  ∀ p ∈ C.jetDomain, C.equation p = 0 →
    ContDiffAt ℝ ∞ C.equation p ∧ Surjective (fderiv ℝ C.equation p)

end FlagJetChart

private theorem flat_transition (n : ℕ) : SameJetAt ℝ n 0 expNegInvGlue (fun _ => 0) :=
  sameJetAt_iff.mpr fun k _ => Set.EqOn.closure (s := Iio (0 : ℝ))
    (fun {x} hx => (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) (n := k)
      (show expNegInvGlue =ᶠ[𝓝 x] (fun _ => 0) from
        (gt_mem_nhds hx).mono fun _ h => expNegInvGlue.zero_of_nonpos h.le)).eq_of_nhds)
    ((expNegInvGlue.contDiff (n := ⊤)).continuous_iteratedFDeriv (by simp))
    ((contDiff_const (𝕜 := ℝ) (c := (0 : ℝ)) (n := ∞)).continuous_iteratedFDeriv (by simp))
    (by simp [closure_Iio])

/-- A smooth spatial or space-time cutoff with prescribed open support and
vanishing jets of every order on its complement (F l.587–601). -/
theorem exists_flat_flag_cutoff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {W : Set X} (hW : IsOpen W) :
    ∃ f : X → ℝ, support f = W ∧ ContDiff ℝ ∞ f ∧
      ∀ x ∉ W, ∀ n : ℕ, SameJetAt ℝ n x f (fun _ => 0) :=
  let ⟨g, hsg, hg, hnonneg⟩ := hW.exists_contDiff_support_eq (n := ⊤)
  have hs : support (expNegInvGlue ∘ g) = W :=
    Set.ext fun x => show expNegInvGlue (g x) ≠ 0 ↔ x ∈ W by
      rw [← hsg, mem_support, ne_eq, expNegInvGlue.zero_iff_nonpos]
      exact ⟨fun h he => h he.le, fun h =>
        (lt_of_le_of_ne (hnonneg (mem_range_self x)).1 h.symm).not_ge⟩
  ⟨_, hs, expNegInvGlue.contDiff.comp hg, fun x hx n =>
    have hzero : g x = 0 := notMem_support.mp (hsg.symm ▸ hx)
    have hg' := (hg.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).contDiffAt (x := x)
    (SameJetAt.refl g x).comp (hzero.symm ▸ flat_transition n) hg' hg'
      expNegInvGlue.contDiff.contDiffAt contDiffAt_const⟩

/-- F l.587–601. A countable collection of overlapping charts with full-rank
normal equations admits one jointly small perturbation, fixing the complement
of the prescribed active open set exactly. In particular it keeps any specified
end collars disjoint from that set. Centres from one tuple can lie in different
boxes, and no choice of coefficients on an overlap has to be glued. -/
theorem exists_relative_motion_on_flagJetCharts
    {I V : Type*} [Countable I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] {r d m : ℕ}
    (C : I → FlagJetChart ι r d m) (e : (ℝ × V) ≃L[ℝ] E) (v : Fin m → V)
    {W : Set (ℝ × V)} (ho : IsOpen W) (hc : IsCompact (closure W))
    (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set V))
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : E → ℝ) (a : Fin m → FlagPolynomialCoefficients ι d),
      ContDiff ℝ ∞ b ∧ support (b ∘ e) = W ∧
      (∀ q ∉ W, ∀ n : ℕ, SameJetAt ℝ n q (b ∘ e) (fun _ => 0)) ∧
      (∀ i, IsRegularParameterOn ((C i).family b) ((C i).familyDomain b) 0 a) ∧
      let u := fun q : ℝ × V => ∑ j, flagPolynomialEval d b (e q) (a j) • v j
      (∀ k ≤ 5, ∀ q, ‖iteratedFDeriv ℝ k u q‖ < ε) ∧
      ∃ Φ : ℝ → V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V, (∀ s y, Φ s y = y + u (s, y)) ∧
        (∀ s y, (s, y) ∉ W → Φ s y = y) ∧ ContDiff ℝ ∞ (fun q : ℝ × V => Φ q.1 q.2) := by
  obtain ⟨f, hsupport, hf, hflat⟩ := exists_flat_flag_cutoff ho
  let b := f ∘ e.symm
  have hb : ContDiff ℝ ∞ b := hf.comp e.symm.contDiff
  have hbcomp : b ∘ e = f := funext fun p => congrArg f (e.symm_apply_apply p)
  have hs : tsupport (b ∘ e) = closure W := by rw [hbcomp, tsupport, hsupport]
  let tests (i : I) := {a | IsRegularParameterOn ((C i).family b) ((C i).familyDomain b) 0 a}
  have htest (i : I) : ∀ᵐ a ∂Measure.addHaar, a ∈ tests i :=
    ae_regular_flagJetEquation (C i).degree hb (C i).centers (C i).equation ((C i).familyDomain b)
      (fun p hp => (C i).smooth p hp.1) (fun p hp => (C i).distinct p hp.1)
      (fun p hp j => (show e.symm ((C i).centers p.1 j) ∈ support f from
        hsupport.symm ▸ hW i p hp.1 j)) (fun _ hp => hR i _ hp.2)
  obtain ⟨a, ha, -, hsmall, Φ, hΦ, -, hsm⟩ := exists_small_relative_flagPolynomial e v hb
    (show IsCompact (tsupport (b ∘ e)) from hs.symm ▸ hc) (hs.symm ▸ hend) tests htest hε
  refine ⟨b, a, hb, hbcomp.symm ▸ hsupport, hbcomp.symm ▸ hflat, ha, hsmall, Φ, hΦ,
    fun s y hy => ?_, hsm⟩
  have hz : b (e (s, y)) = 0 := notMem_support.mp (fun h => hy (hsupport ▸ (hbcomp ▸ h)))
  exact (hΦ s y).trans (by simp [flagPolynomialEval, hz])

/-- The polynomial displacement in the three physical projection coordinates,
leaving omitted depth fixed. -/
def projectedPolynomialMotion {d : ℕ} (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E)
    (b : E → ℝ) (a : Fin 3 → FlagPolynomialCoefficients ι d)
    (q : ℝ × FlagAmbientSpace) : FlagAmbientSpace :=
  ∑ j, flagPolynomialEval d b (e q) (a j) • ![((1, 0, 0), 0), ((0, 1, 0), 0), ((0, 0, 1), 0)] j

/-- F l.587–601. Select one small relative embedded family subject to any joint
full-measure test on the physical polynomial coefficients. Tests may use the
actual cutoff, which is flat even on the boundary of the active set. -/
theorem FlagFamily.exists_relative_polynomial_family
    {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    (A : FlagFamily M) {d : ℕ} (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E)
    {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (test : (E → ℝ) → Set (Fin 3 → FlagPolynomialCoefficients ι d))
    (htest : ∀ b, ContDiff ℝ ∞ b → support (b ∘ e) = W →
      (∀ q ∉ W, ∀ n : ℕ, SameJetAt ℝ n q (b ∘ e) (fun _ => 0)) →
      ∀ᵐ a ∂Measure.addHaar, a ∈ test b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : E → ℝ) (a : Fin 3 → FlagPolynomialCoefficients ι d) (A' : FlagFamily M),
      a ∈ test b ∧
      (∀ k ≤ 5, ∀ z, ‖iteratedFDeriv ℝ k (projectedPolynomialMotion e b a) z‖ < ε) ∧
      A'.core = A.core ∧
      (∀ s p, A'.embed s p = A.embed s p + projectedPolynomialMotion e b a (s, A.embed s p)) ∧
      (∀ s p, (s, A.embed s p) ∉ W → A'.embed s p = A.embed s p) ∧
      ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧ ∀ s ∈ T, A'.embed s = A.embed s := by
  obtain ⟨f, hf, smooth, flat⟩ := exists_flat_flag_cutoff ho
  let b := f ∘ e.symm
  have heq : b ∘ e = f := funext fun q => congrArg f (e.symm_apply_apply q)
  have hs : support (b ∘ e) = W := heq ▸ hf
  have hb : ContDiff ℝ ∞ b := smooth.comp e.symm.contDiff
  have htsup : tsupport (b ∘ e) = closure W := congrArg closure hs
  let v : Fin 3 → FlagAmbientSpace := ![((1, 0, 0), 0), ((0, 1, 0), 0), ((0, 0, 1), 0)]
  obtain ⟨a, good, _, hsmall, Φ, hΦ, _, hsm⟩ := exists_small_relative_flagPolynomial e v hb
    (show IsCompact (tsupport (b ∘ e)) from htsup.symm ▸ hc) (htsup.symm ▸ hend)
    (fun _ : Unit => test b)
    (fun _ => htest b hb hs (heq ▸ flat)) hε
  let u := projectedPolynomialMotion e b a
  have huEq : (fun q : ℝ × FlagAmbientSpace => Φ q.1 q.2 - q.2) = u :=
    funext fun q => (congrArg (· - q.2) (hΦ q.1 q.2)).trans (add_sub_cancel_left _ _)
  have hu : ContDiff ℝ ∞ u := huEq ▸ hsm.sub contDiff_snd
  have hφ (s : ℝ) : ∃ φ : FlagAmbientSpace ≃ₘ^∞⟮𝓘(ℝ, FlagAmbientSpace),
      𝓘(ℝ, FlagAmbientSpace)⟯ FlagAmbientSpace, ⇑φ = fun y => y + u (s, y) :=
    ⟨Φ s, funext (hΦ s)⟩
  have hsup : support u ⊆ W := fun q hq => by_contra fun h => hq (by
    have hz : b (e q) = 0 := notMem_support.mp (show q ∉ support (b ∘ e) from hs.symm ▸ h)
    simp [u, projectedPolynomialMotion, flagPolynomialEval, hz])
  have hts := closure_mono hsup
  exact ⟨b, a, A.displace u hu hφ, good (), hsmall, rfl, fun _ _ => rfl,
    fun s p hp => (congrArg (A.embed s p + ·) (show u (s, A.embed s p) = 0 from
      notMem_support.mp fun hm => hp (hsup hm))).trans (add_zero _),
    A.displace_exists_end_bands hu hφ (hc.of_isClosed_subset isClosed_closure hts) (hts.trans hend)⟩

/-- Full measure of simultaneous normal-equation tests, before choosing the
coefficient. Other geometric tests can be intersected here (F l.587–601). -/
theorem FlagJetChart.ae_regular_atlas {I V : Type*} [Countable I] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {r d m : ℕ} (C : I → FlagJetChart ι r d m)
    (e : (ℝ × V) ≃L[ℝ] E) {W : Set (ℝ × V)} {b : E → ℝ}
    (hb : ContDiff ℝ ∞ b) (hs : support (b ∘ e) = W)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) :
    ∀ᵐ a ∂Measure.addHaar, ∀ i, IsRegularParameterOn ((C i).family b) ((C i).familyDomain b) 0 a :=
  ae_all_iff.mpr fun i =>
    ae_regular_flagJetEquation (C i).degree hb (C i).centers (C i).equation ((C i).familyDomain b)
      (fun p hp => (C i).smooth p hp.1) (fun p hp => (C i).distinct p hp.1)
      (fun p hp j => by simpa only [mem_support, comp_apply, e.apply_symm_apply] using
        (show e.symm ((C i).centers p.1 j) ∈ support (b ∘ e) from hs.symm ▸ hW i p hp.1 j))
      (fun _ hp => hR i _ hp.2)

/-- Apply the single chosen motion to the embedded family. Its coefficient,
all chart tests and the physical displacement agree throughout the fragment.
The specified active set controls the full fixed end bands (F l.587–601). -/
theorem FlagFamily.exists_relative_jetChart_family
    {I M : Type*} [Countable I] [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    (A : FlagFamily M) {r d : ℕ} (C : I → FlagJetChart ι r d 3)
    (e : (ℝ × FlagAmbientSpace) ≃L[ℝ] E) {W : Set (ℝ × FlagAmbientSpace)}
    (ho : IsOpen W) (hc : IsCompact (closure W)) (hend : closure W ⊆ Ioo 0 1 ×ˢ univ)
    (hW : ∀ i, ∀ p ∈ (C i).domain, ∀ j, e.symm ((C i).centers p.1 j) ∈ W)
    (hR : ∀ i, (C i).RegularEquation) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : E → ℝ) (a : Fin 3 → FlagPolynomialCoefficients ι d) (A' : FlagFamily M),
      (∀ i, IsRegularParameterOn ((C i).family b) ((C i).familyDomain b) 0 a) ∧
      (∀ k ≤ 5, ∀ z, ‖iteratedFDeriv ℝ k (projectedPolynomialMotion e b a) z‖ < ε) ∧
      A'.core = A.core ∧
      (∀ s p, A'.embed s p = A.embed s p + projectedPolynomialMotion e b a (s, A.embed s p)) ∧
      (∀ s p, (s, A.embed s p) ∉ W → A'.embed s p = A.embed s p) ∧
      ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧ ∀ s ∈ T, A'.embed s = A.embed s :=
  A.exists_relative_polynomial_family e ho hc hend
    (fun b => {a | ∀ i, IsRegularParameterOn ((C i).family b) ((C i).familyDomain b) 0 a})
    (fun _ hb hs _ => FlagJetChart.ae_regular_atlas C e hb hs hW hR) hε

end ExoticS4.Movie
