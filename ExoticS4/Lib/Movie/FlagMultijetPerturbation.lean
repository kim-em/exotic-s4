/-
Simultaneous supported finite jets for projection–height flags
(F l.587–601; S8 §§5.1–5.2).
-/
module

public import TauCeti.Analysis.Calculus.Jet.Realization
public import TauCeti.Analysis.Calculus.ContDiff.Bounds
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
public import TauCeti.Geometry.Manifold.Diffeomorph.Perturbation
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Simultaneous compactly supported jet interpolation

The coefficients are independent symmetric jets at finitely many specified
space-time points. A linear family of ambient displacements reads those jets
exactly and satisfies a uniform bound through the prescribed jet order.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter TauCeti
open scoped ContDiff Topology NNReal

variable {E V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

/-- The direct product of the independent symmetric jet coefficients. -/
abbrev FlagJetCoefficients (E V ι : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (r : ℕ) := ι → symmetricJets ℝ E V r

/-- One linear family of displacements supported in the permitted region,
with exact interpolation of the independent jet coefficients at its centers. -/
structure SupportedFlagJets (r : ℕ) (z : ι → E) (U : Set E) where
  /-- The displacement at a space-time point, linear in the coefficients. -/
  family : E → FlagJetCoefficients E V ι r →L[ℝ] V
  smooth : ContDiff ℝ ∞ family
  compact : HasCompactSupport family
  support : tsupport family ⊆ U
  interpolate : ∀ a i (k : Fin (r + 1)),
    iteratedFDeriv ℝ k.val (fun x => family x a) (z i) = (a i).val k

/-- Each coefficient choice gives a jointly smooth ambient displacement. -/
theorem SupportedFlagJets.smooth_displacement {r : ℕ} {z : ι → E} {U : Set E}
    (F : SupportedFlagJets (V := V) r z U) (a : FlagJetCoefficients E V ι r) :
    ContDiff ℝ ∞ (fun x => F.family x a) :=
  F.smooth.clm_apply contDiff_const

/-- Every displacement lies in the same permitted region, independently of
the coefficient choice. -/
theorem SupportedFlagJets.support_displacement {r : ℕ} {z : ι → E} {U : Set E}
    (F : SupportedFlagJets (V := V) r z U) (a : FlagJetCoefficients E V ι r) :
    tsupport (fun x => F.family x a) ⊆ U :=
  have hsupp : Function.support (fun x => F.family x a) ⊆ Function.support F.family :=
    fun x h => Function.mem_support.mpr fun hz =>
      (Function.mem_support.mp h) (by simp [hz])
  (closure_mono hsupp).trans F.support

private theorem apply_iteratedFDeriv_bound {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : E → A →L[ℝ] V} (hg : ContDiff ℝ ∞ g) (a : A) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (fun y => g y a) x‖ ≤ ‖iteratedFDeriv ℝ k g x‖ * ‖a‖ := by
  let read : (A →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V a
  have hread : ‖read‖ ≤ ‖a‖ :=
    read.opNorm_le_bound (norm_nonneg a) fun l => (l.le_opNorm a).trans_eq (mul_comm _ _)
  have heq := read.iteratedFDeriv_comp_left (hg.contDiffAt (x := x))
    (show (k : ℕ∞ω) ≤ ∞ by simp)
  calc
    ‖iteratedFDeriv ℝ k (fun y => g y a) x‖ =
        ‖read.compContinuousMultilinearMap (iteratedFDeriv ℝ k g x)‖ := congrArg norm heq
    _ ≤ ‖read‖ * ‖iteratedFDeriv ℝ k g x‖ := read.norm_compContinuousMultilinearMap_le _
    _ ≤ ‖a‖ * ‖iteratedFDeriv ℝ k g x‖ := mul_le_mul_of_nonneg_right hread (norm_nonneg _)
    _ = _ := mul_comm _ _

private theorem exists_apply_Cr_bound {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : E → A →L[ℝ] V} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : A) (k : ℕ), k ≤ r → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => g y a) x‖ ≤ C * ‖a‖ :=
  let h₀ : ContDiff ℝ (r : ℕ∞ω) g := hg.of_le (by simp)
  let ⟨C, hC, hbound⟩ := HasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff hc h₀
  ⟨C, hC, fun a k hk x => (apply_iteratedFDeriv_bound hg a k x).trans
    (mul_le_mul_of_nonneg_right (hbound k hk x) (norm_nonneg a))⟩

/-- A uniform coefficient-to-`C^r` norm bound (S8 §5.2). In particular,
arbitrarily small coefficient balls fit any positive `C^5` margin at `r=5`. -/
theorem SupportedFlagJets.exists_Cr_bound {r : ℕ} {z : ι → E} {U : Set E}
    (F : SupportedFlagJets (V := V) r z U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : FlagJetCoefficients E V ι r) (k : ℕ), k ≤ r → ∀ x,
      ‖iteratedFDeriv ℝ k (fun y => F.family y a) x‖ ≤ C * ‖a‖ :=
  exists_apply_Cr_bound (A := FlagJetCoefficients E V ι r) F.smooth F.compact r

omit [NormedSpace ℝ E] in
private theorem apply_lipschitz_bound {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : E → A →L[ℝ] V} {C : ℝ≥0} (hC : LipschitzWith C g) (a : A) :
    LipschitzWith (‖a‖₊ * C) (fun x => g x a) := by
  let read : (A →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V a
  have hread : ‖read‖ ≤ ‖a‖ :=
    read.opNorm_le_bound (norm_nonneg a) fun l => (l.le_opNorm a).trans_eq (mul_comm _ _)
  exact (read.lipschitzWith.comp hC).weaken
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hread) (by positivity))

private theorem exists_apply_lipschitz_bound {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {g : E → A →L[ℝ] V} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ C : ℝ≥0, ∀ a : A, LipschitzWith (‖a‖₊ * C) (fun x => g x a) :=
  let ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hg (by simp)
  ⟨C, fun a => apply_lipschitz_bound hC a⟩

/-- Small spatial coefficients give a Lipschitz-small displacement and
uniform control of the requested derivatives before endpoint freezing
(F l.587–589). -/
theorem eventually_small_spatial_displacement {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] (r : ℕ) {g : E → P →L[ℝ] V} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : P in 𝓝 0, (∀ j ≤ r, ∀ y, ‖iteratedFDeriv ℝ j (fun z => g z a) y‖ < ε) ∧
      ∃ L : ℝ≥0, LipschitzWith L (fun z => g z a) ∧ L < 1 :=
  let ⟨D, _, bound⟩ := exists_apply_Cr_bound hg hc r
  let ⟨K, lip⟩ := exists_apply_lipschitz_bound hg hc
  have small : ∀ᶠ a : P in 𝓝 0, D * ‖a‖ < ε :=
    (continuous_const.mul continuous_norm).continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  have smallLip : ∀ᶠ a : P in 𝓝 0, ‖a‖₊ * K < 1 :=
    (continuous_nnNorm.mul_const K).continuousAt.eventually (gt_mem_nhds (by simp))
  (small.and smallLip).mono fun a ⟨ha, hL⟩ =>
    ⟨fun j hj y => (bound a j hj y).trans_lt ha, _, lip a, hL⟩

/-- A fixed common Lipschitz budget tends to zero with the size of the jet
coefficients. The same bound applies to every fixed time slice. -/
theorem SupportedFlagJets.exists_lipschitz_bound {r : ℕ} {z : ι → E} {U : Set E}
    (F : SupportedFlagJets (V := V) r z U) :
    ∃ C : ℝ≥0, ∀ a : FlagJetCoefficients E V ι r,
      LipschitzWith (‖a‖₊ * C) (fun x => F.family x a) :=
  exists_apply_lipschitz_bound (A := FlagJetCoefficients E V ι r) F.smooth F.compact

/-- A compactly supported cutoff polynomial family realizes every independent
symmetric jet on finitely many separated ambient neighborhoods (F l.587–601).
Neither a parameter derivative nor a supply of interpolating displacements is
assumed. -/
theorem exists_supportedFlagJets [FiniteDimensional ℝ E] (r : ℕ) (z : ι → E)
    {boxes : ι → Set E} (hopen : ∀ i, IsOpen (boxes i))
    (hmem : ∀ i, z i ∈ boxes i) (hsep : Pairwise (Disjoint on boxes))
    {U : Set E} (hsub : ∀ i, boxes i ⊆ U) :
    Nonempty (SupportedFlagJets (V := V) r z U) := by
  classical
  choose b hb _ hbone hbc hbs using fun i =>
    (isCompact_singleton (x := z i)).exists_contDiff_cutoff_eventuallyEq_one
      (hopen i) (singleton_subset_iff.mpr (hmem i))
  let read (i : ι) : FlagJetCoefficients E V ι r →L[ℝ]
      ((k : Fin (r + 1)) → E [×k.val]→L[ℝ] V) :=
    (symmetricJets ℝ E V r).subtypeL ∘L ContinuousLinearMap.proj i
  let piece (i : ι) (x : E) :=
    b i x • (finiteJetPolynomialCLM (𝕜 := ℝ) (E := E) (F := V) r (z i) x ∘L read i)
  let F (x : E) := ∑ i, piece i x
  let K := ⋃ i, tsupport (b i)
  have hK : IsCompact K := isCompact_iUnion hbc
  have hs : support F ⊆ K := by
    intro x hx
    by_contra h
    exact hx (Finset.sum_eq_zero fun i _ => by
      have hi : x ∉ tsupport (b i) := fun hx => h (mem_iUnion.mpr ⟨i, hx⟩)
      simp only [piece, image_eq_zero_of_notMem_tsupport hi, zero_smul])
  have hts : tsupport F ⊆ K := closure_minimal hs hK.isClosed
  have hsmooth : ContDiff ℝ ∞ F := ContDiff.sum fun i _ =>
    let harg : ContDiff ℝ ∞ fun y : E => (z i, y) := contDiff_const.prodMk contDiff_id
    let hpol := (contDiff_finiteJetPolynomialCLM (𝕜 := ℝ) (E := E) (F := V) r).comp harg
    (hb i).smul (hpol.clm_comp contDiff_const)
  refine ⟨⟨F, hsmooth, hK.of_isClosed_subset isClosed_closure hts,
    hts.trans (iUnion_subset fun i => (hbs i).trans (hsub i)), fun a i k => ?_⟩⟩
  have hrest : ∀ᶠ x in 𝓝 (z i), ∀ j, j ≠ i → b j x = 0 :=
    eventually_all.mpr fun j =>
      if h : j = i then Eventually.of_forall fun _ hne => (hne h).elim
      else
        (show ∀ᶠ x in 𝓝 (z i), x ∈ boxes i from (hopen i).mem_nhds (hmem i)).mono
          fun x hx _ =>
          image_eq_zero_of_notMem_tsupport fun hj => disjoint_left.mp (hsep h) (hbs j hj) hx
  have heq : (fun x => F x a) =ᶠ[𝓝 (z i)] finiteJetPolynomial r (a i).val (z i) :=
    ((hbone i (z i) (mem_singleton _)).and hrest).mono fun x ⟨h₁, hzero⟩ => by
      simp only [F, sum_apply]
      rw [Finset.sum_eq_single i (fun j _ hne => by simp [piece, hzero j hne])
        (fun h => (h (Finset.mem_univ i)).elim)]
      simp [piece, read, h₁]
  exact ((heq.iteratedFDeriv ℝ k.val).eq_of_nhds).trans
    (iteratedFDeriv_finiteJetPolynomial_self r (a i).val (z i) k
      ((mem_symmetricJets.mp (a i).property) k))

/-- Distinct centers in the allowed open region supply their own disjoint
neighborhoods, so separated patches need not be assumed for interpolation. -/
theorem exists_supportedFlagJets_of_injective [FiniteDimensional ℝ E] (r : ℕ) (z : ι → E)
    (hz : Injective z) {U : Set E} (ho : IsOpen U) (hU : ∀ i, z i ∈ U) :
    Nonempty (SupportedFlagJets (V := V) r z U) :=
  let ⟨B, hB, hsep⟩ := (finite_range z).t2_separation
  exists_supportedFlagJets r z (boxes := fun i => B (z i) ∩ U)
    (fun i => (hB (z i)).2.inter ho) (fun i => ⟨(hB (z i)).1, hU i⟩)
    (fun i j hij => (hsep (mem_range_self i) (mem_range_self j) (hz.ne hij)).mono
      inter_subset_left inter_subset_left)
    (fun _ => inter_subset_right)

/-- The jet of the actual displacement as a function of the coefficients. -/
def SupportedFlagJets.jetMap {r : ℕ} {z : ι → E} {U : Set E}
    (F : SupportedFlagJets (V := V) r z U)
    (a : FlagJetCoefficients E V ι r) : FlagJetCoefficients E V ι r :=
  fun i => ⟨fun k => iteratedFDeriv ℝ k.val (fun x => F.family x a) (z i), by
    simpa only [F.interpolate a i] using (a i).property⟩

/-- The coefficient derivative is surjective because the constructed
coefficient-to-jet map is literally the identity. -/
theorem SupportedFlagJets.surjective_fderiv_jetMap {r : ℕ} {z : ι → E} {U : Set E}
    (F : SupportedFlagJets (V := V) r z U) (a : FlagJetCoefficients E V ι r) :
    Surjective (fderiv ℝ F.jetMap a) := by
  have heq : F.jetMap = id := funext fun b => funext fun i =>
    Subtype.ext (funext fun k => F.interpolate b i k)
  rw [heq, (hasFDerivAt_id a).fderiv]
  exact fun b => ⟨b, rfl⟩

section RelativeMotion

open scoped Manifold

/-- Compact space-time support provides common open end collars for all jet
coefficients, not only stationarity at the endpoint times. -/
theorem SupportedFlagJets.exists_parameter_end_collars
    {r : ℕ} {z : ι → ℝ × V} {U : Set V}
    (F : SupportedFlagJets (V := V) r z (Ioo (0 : ℝ) 1 ×ˢ U)) :
    ∃ T : Set ℝ, IsOpen T ∧ 0 ∈ T ∧ 1 ∈ T ∧
      ∀ s ∈ T, ∀ y a, F.family (s, y) a = 0 :=
  ⟨(Prod.fst '' tsupport F.family)ᶜ,
    (F.compact.isCompact.image continuous_fst).isClosed.isOpen_compl,
    fun ⟨_, hz, he⟩ => (ne_of_gt (F.support hz).1.1) he,
    fun ⟨_, hz, he⟩ => (ne_of_lt (F.support hz).1.2) he,
    fun s hs y a => congrArg (fun l : FlagJetCoefficients (ℝ × V) V ι r →L[ℝ] V => l a)
      (image_eq_zero_of_notMem_tsupport (fun h => hs ⟨(s, y), h, rfl⟩))⟩

variable [CompleteSpace V]

/-- Small coefficients in any smooth compactly supported linear space-time family
give slice diffeomorphisms with uniform derivative bounds (F lines 587–601). -/
theorem eventually_relative_diffeomorphisms_of_linearFamily {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] (r : ℕ) {U : Set V}
    {g : ℝ × V → A →L[ℝ] V} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hU : tsupport g ⊆ Ioo (0 : ℝ) 1 ×ˢ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : A in 𝓝 0,
      (∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k (fun y => g y a) x‖ < ε) ∧
      ∃ Φ : ℝ → V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V,
        (∀ s y, Φ s y = y + g (s, y) a) ∧
        (∀ s y, s ∉ Ioo (0 : ℝ) 1 ∨ y ∉ U → Φ s y = y) ∧
        ContDiff ℝ ∞ (fun q : ℝ × V => Φ q.1 q.2) := by
  obtain ⟨C, _, hC⟩ := exists_apply_Cr_bound hg hc r
  obtain ⟨L, hL⟩ := exists_apply_lipschitz_bound hg hc
  have hSmallC : ∀ᶠ a : A in 𝓝 0, C * ‖a‖ < ε :=
    (continuous_const.mul continuous_norm).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  have hSmallL : ∀ᶠ a : A in 𝓝 0, ‖a‖₊ * L < 1 :=
    (continuous_nnNorm.mul_const L).continuousAt.eventually (gt_mem_nhds (by simp))
  refine (hSmallC.and hSmallL).mono fun a ⟨hc, hl⟩ => ⟨fun k hk x => (hC a k hk x).trans_lt hc, ?_⟩
  have hSlice (s : ℝ) : LipschitzWith (‖a‖₊ * L) (fun y => g (s, y) a) :=
    lipschitzWith_iff_dist_le_mul.mpr fun x y => by
      simpa [Prod.dist_eq] using (hL a).dist_le_mul (s, x) (s, y)
  let Φ (s : ℝ) : V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V :=
    (hSlice s).idAddDiffeomorph hl ((hg.clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)) (by simp)
  have hΦ (s : ℝ) (y : V) : Φ s y = y + g (s, y) a :=
    congrFun (LipschitzWith.coe_idAddDiffeomorph _ _ _ _) y
  refine ⟨Φ, hΦ, fun s y hy => ?_, ?_⟩
  · have hnot : (s, y) ∉ tsupport g := fun h =>
      hy.elim (fun hs => hs (hU h).1) (fun hx => hx (hU h).2)
    exact (hΦ s y).trans (by simp [image_eq_zero_of_notMem_tsupport hnot])
  · simpa only [hΦ] using contDiff_snd.add (hg.clm_apply contDiff_const)

/-- Arbitrarily small coefficients give an actual ambient diffeomorphism at
each time, fixing the specified exterior and the ends. The forward map is
jointly smooth and satisfies any prescribed positive uniform (C^r) bound. -/
theorem SupportedFlagJets.eventually_relative_diffeomorphisms
    {r : ℕ} {z : ι → ℝ × V} {U : Set V}
    (F : SupportedFlagJets (V := V) r z (Ioo (0 : ℝ) 1 ×ˢ U))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : FlagJetCoefficients (ℝ × V) V ι r in 𝓝 0,
      (∀ k ≤ r, ∀ x, ‖iteratedFDeriv ℝ k (fun y => F.family y a) x‖ < ε) ∧
      ∃ Φ : ℝ → V ≃ₘ^∞⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V,
        (∀ s y, Φ s y = y + F.family (s, y) a) ∧
        (∀ s y, s ∉ Ioo (0 : ℝ) 1 ∨ y ∉ U → Φ s y = y) ∧
        ContDiff ℝ ∞ (fun q : ℝ × V => Φ q.1 q.2) :=
  eventually_relative_diffeomorphisms_of_linearFamily r F.smooth F.compact F.support hε

end RelativeMotion

end ExoticS4.Movie
