/-
Implicit charts of actual normalized projections at a singular source diagonal
(F l.599–601; S8 §3.1(2)).
-/
module

public import ExoticS4.Lib.Movie.ProjectionDividedDifference
public import ExoticS4.Lib.Movie.ProjectionAtlasAdapters
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# Implicit branch charts

A regular differential of the diagonal equation gives smooth signed
coordinates. Reflection in the half-separation is forced by uniqueness of
the implicit function; it is not prescribed independently of the incidence.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ProjectionDividedDifference

open Function Set Filter TauCeti
open scoped ContDiff Topology

section EvenImplicitFunction

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- The smooth implicit graph of a locally even equation is locally even in
its free signed coordinate. The base of the graph has signed coordinate zero. -/
theorem exists_even_implicitFunction {F : (E × ℝ) × W → W}
    (hF : ContDiffAt ℝ ∞ F 0) (hzero : F 0 = 0)
    (hinv : (fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ (E × ℝ) W).IsInvertible)
    (heven : ∀ z, F ((z.1.1, -z.1.2), z.2) = F z) :
    ∃ ψ : E × ℝ → W, ψ 0 = 0 ∧ ContDiffAt ℝ ∞ ψ 0 ∧
      (∀ᶠ z in 𝓝 0, F z = 0 ↔ ψ z.1 = z.2) ∧
      (∀ᶠ z in 𝓝 0, ψ (z.1, -z.2) = ψ z) := by
  let base : (E × ℝ) × W := 0
  let ψ := hF.implicitFunction (by simp) hinv
  have hψ : ψ 0 = 0 := hF.implicitFunction_apply_self (by simp) hinv
  have hs : ContDiffAt ℝ ∞ ψ 0 := hF.contDiffAt_implicitFunction (by simp) hinv
  have hgraph : ∀ᶠ z in 𝓝 base, F z = 0 ↔ ψ z.1 = z.2 :=
    hzero ▸ hF.eventually_apply_eq_iff_implicitFunction (by simp) hinv
  have hc : ContinuousAt (fun z : E × ℝ => ((z.1, -z.2), ψ z)) 0 :=
    (continuous_fst.continuousAt.prodMk continuous_snd.continuousAt.neg).prodMk hs.continuousAt
  have hflip : Tendsto (fun z : E × ℝ => ((z.1, -z.2), ψ z)) (𝓝 0) (𝓝 base) := by
    simpa [hψ, base, Prod.mk_zero_zero] using hc.tendsto
  have hsol : ∀ᶠ z in 𝓝 (0 : E × ℝ), F (z, ψ z) = 0 :=
    hzero ▸ hF.eventually_apply_implicitFunction (by simp) hinv
  exact ⟨ψ, hψ, hs, hgraph, ((hflip.eventually hgraph).and hsol).mono fun z ⟨hh, hz⟩ =>
    hh.mp ((heven (z, ψ z)).trans hz)⟩

end EvenImplicitFunction

section Resolution

variable {B W : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Split the derivative by its kernel and a constructed right inverse. -/
def regularBranchCoordinates (L : B →L[ℝ] W) (hL : Surjective L) : (L.ker × W) ≃L[ℝ] B := by
  letI : CompleteSpace B := FiniteDimensional.completeSpace ℝ B
  letI : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  letI : CompleteSpace L.ker := FiniteDimensional.completeSpace ℝ L.ker
  let R := projectionLift L hL
  let hR := projectionLift_rightInverse L hL
  let S : L.ker × W →L[ℝ] B := L.ker.subtypeL.coprod R
  have hS : ∀ k w, S (k, w) = (k : B) + R w := fun _ _ => rfl
  have hLS : ∀ k w, L (S (k, w)) = w := fun k w => by
    rw [hS, map_add, show L (k : B) = 0 from k.property, hR w, zero_add]
  have hinj : Injective S := fun ⟨k, u⟩ ⟨l, v⟩ h =>
    have he : u = v := (hLS k u).symm.trans ((congrArg L h).trans (hLS l v))
    have hk : k = l := Subtype.ext (add_right_cancel (he ▸ (hS k u).symm.trans (h.trans (hS l v))))
    Prod.ext hk he
  have hsurj : Surjective S := fun b =>
    let k : L.ker := ⟨b - R (L b), (map_sub L _ _).trans (sub_eq_zero.mpr (hR (L b)).symm)⟩
    ⟨(k, L b), (hS k (L b)).trans (sub_add_cancel b _)⟩
  exact ContinuousLinearEquiv.ofBijective S (S.ker_eq_bot_of_injective hinj)
    (LinearMap.range_eq_top.mpr hsurj)

/-- The constructed chart sends the transverse graph coordinates to the
chosen right inverse directions. -/
theorem regularBranchCoordinates_apply (L : B →L[ℝ] W) (hL : Surjective L)
    (z : L.ker × W) :
    regularBranchCoordinates L hL z = (z.1 : B) + projectionLift L hL z.2 :=
  rfl

/-- Smooth signed chart for a regular even zero-set germ. The equivalence in
the last field reads the actual solutions in a full neighborhood of the
singular diagonal, not just one chosen branch. -/
structure SignedZeroChart (G : B × ℝ → W) (a : B) (L : B →L[ℝ] W) where
  /-- Complementary coordinates for the diagonal derivative. -/
  splitting : (L.ker × W) ≃L[ℝ] B
  /-- The dependent graph coordinate over the kernel and signed separation. -/
  graph : L.ker × ℝ → W
  graph_zero : graph 0 = 0
  smooth : ContDiffAt ℝ ∞ graph 0
  even : ∀ᶠ z in 𝓝 0, graph (z.1, -z.2) = graph z
  zero_iff : ∀ᶠ z : B × ℝ in 𝓝 (a, 0), G z = 0 ↔
    graph ((splitting.symm (z.1 - a)).1, z.2) = (splitting.symm (z.1 - a)).2

/-- Convert transversality of the diagonal equation into an actual implicit
graph in full signed coordinates (S8 §3.1(2)). -/
theorem exists_signedZeroChart {G : B × ℝ → W} {a : B}
    (hG : ContDiffAt ℝ ∞ G (a, 0)) (hzero : G (a, 0) = 0)
    (heven : ∀ b u, G (b, -u) = G (b, u))
    (hreg : Surjective (fderiv ℝ (fun b => G (b, 0)) a)) :
    Nonempty (SignedZeroChart G a (fderiv ℝ (fun b => G (b, 0)) a)) := by
  let L := fderiv ℝ (fun b => G (b, 0)) a
  let S := regularBranchCoordinates L hreg
  let R := projectionLift L hreg
  let bwd := fun z : (L.ker × ℝ) × W => (a + S (z.1.1, z.2), z.1.2)
  let fwd := fun z : B × ℝ => (((S.symm (z.1 - a)).1, z.2), (S.symm (z.1 - a)).2)
  let F := G ∘ bwd
  let : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let : CompleteSpace L.ker := FiniteDimensional.completeSpace ℝ L.ker
  have hbwd : bwd 0 = (a, 0) := by simp [bwd]
  have hs : ContDiffAt ℝ ∞ F 0 := by
    have hb : ContDiff ℝ ∞ bwd := by fun_prop
    exact (hbwd.symm ▸ hG).comp 0 hb.contDiffAt
  have hslice : HasFDerivAt (fun w : W => F (0, w)) (ContinuousLinearMap.id ℝ W) 0 := by
    have hdiag : HasFDerivAt (fun b : B => G (b, 0)) L a :=
      ((hG.comp (f := fun b : B => (b, (0 : ℝ))) a
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasFDerivAt
    have hshift : HasFDerivAt (fun w : W => a + R w) R 0 := R.hasFDerivAt.const_add a
    have hdiag' : HasFDerivAt (fun b : B => G (b, 0)) L (a + R 0) := by
      simpa using hdiag
    have hcomp := hdiag'.comp 0 hshift
    have hLR : L ∘L R = ContinuousLinearMap.id ℝ W :=
      ContinuousLinearMap.ext (projectionLift_rightInverse L hreg)
    simpa [F, bwd, S, R, Function.comp_def, regularBranchCoordinates_apply, hLR] using hcomp
  have hinv : (fderiv ℝ F 0 ∘L ContinuousLinearMap.inr ℝ (L.ker × ℝ) W).IsInvertible := by
    have hd : DifferentiableAt ℝ F ((0 : L.ker × ℝ), (0 : W)) :=
      hs.differentiableAt (by simp)
    have heq := (fderiv_slice_right hd).symm.trans hslice.fderiv
    exact heq.symm ▸ ContinuousLinearMap.isInvertible_id
  obtain ⟨ψ, hψ, hψs, hgraph, hψe⟩ := exists_even_implicitFunction hs
    (by simpa only [F, comp_apply, hbwd] using hzero) hinv
    (fun z => heven (a + S (z.1.1, z.2)) z.1.2)
  have hfwd : Tendsto fwd (𝓝 (a, 0)) (𝓝 0) := by
    have hc : Continuous fwd := by fun_prop
    simpa [fwd, Prod.mk_zero_zero] using (hc.continuousAt (x := (a, (0 : ℝ)))).tendsto
  refine ⟨⟨S, ψ, hψ, hψs, hψe, (hfwd.eventually hgraph).mono fun z hz => ?_⟩⟩
  have hcomp : bwd (fwd z) = z := by
    simpa only [bwd, fwd, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply] using
      (show (a + (z.1 - a), z.2) = z from
        Prod.ext ((add_comm a _).trans (sub_add_cancel z.1 a)) rfl)
  simpa only [F, comp_apply, hcomp] using hz

end Resolution

section SignedCharts

variable {B W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace SignedZeroChart

variable {G : B × ℝ → W} {a : B} {L : B →L[ℝ] W}

/-- The actual signed resolution map in midpoint and half-separation coordinates. -/
def resolve (c : SignedZeroChart G a L) (v : L.ker × ℝ) : B × ℝ :=
  (a + c.splitting (v.1, c.graph v), v.2)

/-- Read the two free coordinates from an ambient configuration. -/
def coordinates (c : SignedZeroChart G a L) (z : B × ℝ) : L.ker × ℝ :=
  ((c.splitting.symm (z.1 - a)).1, z.2)

/-- The implicit chart is centered over the base singularity. -/
@[simp] theorem resolve_zero (c : SignedZeroChart G a L) : c.resolve 0 = (a, 0) := by
  simp [resolve, c.graph_zero, Prod.mk_zero_zero]

/-- The implicit chart has a continuous left inverse given by the free coordinates. -/
theorem coordinates_resolve (c : SignedZeroChart G a L) : LeftInverse c.coordinates c.resolve :=
  fun v => by simp [coordinates, resolve]

/-- The chart map is smooth at its center. -/
theorem smooth_resolve (c : SignedZeroChart G a L) : ContDiffAt ℝ ∞ c.resolve 0 :=
  (contDiffAt_const.add (c.splitting.contDiff.contDiffAt.comp
    (f := fun v : L.ker × ℝ => (v.1, c.graph v)) 0
    (contDiffAt_fst.prodMk c.smooth))).prodMk contDiffAt_snd

/-- The free coordinates are continuous on the ambient configuration space. -/
theorem continuous_coordinates (c : SignedZeroChart G a L) : Continuous c.coordinates :=
  ((c.splitting.symm.continuous.comp (continuous_fst.sub continuous_const)).fst).prodMk
    continuous_snd

/-- Every near-diagonal solution is on the chart image and its preimage is
read off by the free coordinates. -/
theorem eventually_zero_iff_resolve (c : SignedZeroChart G a L) :
    ∀ᶠ z : B × ℝ in 𝓝 (a, 0), G z = 0 ↔ c.resolve (c.coordinates z) = z :=
  c.zero_iff.mono fun z hz => hz.trans
    ⟨fun h => by
      simp only [resolve, coordinates, h, Prod.mk.eta, ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext ((add_comm a _).trans (sub_add_cancel z.1 a)) rfl,
    fun h => by
      have he := congrArg (fun q : B × ℝ => (c.splitting.symm (q.1 - a)).2) h
      simpa [coordinates, resolve] using he⟩

/-- Every sufficiently small free parameter gives a solution of the actual
divided-difference equation. -/
theorem eventually_zero_resolve (c : SignedZeroChart G a L) :
    ∀ᶠ v in 𝓝 0, G (c.resolve v) = 0 :=
  let ht : Tendsto c.resolve (𝓝 0) (𝓝 (a, 0)) :=
    c.resolve_zero ▸ c.smooth_resolve.continuousAt
  (ht.eventually c.eventually_zero_iff_resolve).mono fun v hv =>
    hv.mpr (congrArg c.resolve (c.coordinates_resolve v))

/-- The resolved equation gives the closure of the distinct-pair zeros locally.
In particular the boundary points are actual limits of distinct configurations
(S8 §3.1(2)). -/
theorem eventually_mem_closure_iff_zero (c : SignedZeroChart G a L)
    (hG : ContDiffAt ℝ ∞ G (a, 0)) :
    ∀ᶠ z : B × ℝ in 𝓝 (a, 0), z ∈ closure {q : B × ℝ | G q = 0 ∧ q.2 ≠ 0} ↔ G z = 0 := by
  let apart : Set (B × ℝ) := {q | G q = 0 ∧ q.2 ≠ 0}
  have hc : ∀ᶠ v in 𝓝 0, ContinuousAt c.resolve v :=
    ((c.smooth_resolve.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ hv => hv.continuousAt
  have hclose : ∀ᶠ v in 𝓝 0, c.resolve v ∈ closure apart :=
    (hc.and c.eventually_zero_resolve.eventually_nhds).mono fun v ⟨hv, hzero⟩ =>
      let hline : Tendsto (fun u : ℝ => (v.1, u)) (𝓝 v.2) (𝓝 v) :=
        tendsto_const_nhds.prodMk_nhds tendsto_id
      let hfreq : ∃ᶠ u : ℝ in 𝓝 v.2, u ≠ 0 :=
        mem_closure_iff_frequently.mp (dense_compl_singleton (0 : ℝ) v.2)
      let hm : ∃ᶠ u in 𝓝 v.2, c.resolve (v.1, u) ∈ apart :=
        (hfreq.and_eventually (hline.eventually hzero)).mono fun _ ⟨hu, h⟩ => ⟨h, hu⟩
      ((frequently_map.mpr hm).filter_mono (hv.tendsto.comp hline)).mem_closure
  have hcoord : Tendsto c.coordinates (𝓝 (a, 0)) (𝓝 0) := by
    simpa [coordinates, Prod.mk_zero_zero] using
      (c.continuous_coordinates.continuousAt (x := (a, (0 : ℝ)))).tendsto
  have hcont : ∀ᶠ z in 𝓝 (a, 0), ContinuousAt G z :=
    ((hG.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono
      fun _ hz => hz.continuousAt
  exact ((hcont.and c.eventually_zero_iff_resolve).and (hcoord.eventually hclose)).mono
    fun z ⟨⟨hGc, hz⟩, hcz⟩ =>
      ⟨fun h => by
        by_contra hn
        exact ((mem_closure_iff_frequently.mp h).and_eventually (hGc.eventually_ne hn))
          (Eventually.of_forall fun _ ⟨hp, hne⟩ => hne hp.1),
       fun h => hz.mp h ▸ hcz⟩

end SignedZeroChart

end SignedCharts

/-- Application to the divided-difference equation of an actual normalized
projection. In dimension three, the kernel parameter is one-dimensional and
the remaining free parameter is the signed half-separation (S8 §3.1(2)). -/
theorem exists_normalizedBranchChart {f : ((ℝ × ℝ) × ℝ) → ℝ × ℝ}
    (hf : ContDiff ℝ ∞ f) {a : (ℝ × ℝ) × ℝ}
    (hzero : fderiv ℝ f a (0, 1) = 0)
    (hreg : Surjective (fderiv ℝ (fun b => fderiv ℝ f b (0, 1)) a)) :
    Nonempty (SignedZeroChart (dividedDifference f) a
      (fderiv ℝ (fun b => fderiv ℝ f b (0, 1)) a)) := by
  have heq : (fun b => dividedDifference f (b, 0)) =
      (fun b => fderiv ℝ f b (0, 1)) :=
    funext fun ⟨p, m⟩ => dividedDifference_diagonal f p m
  simpa only [heq] using
    (exists_signedZeroChart (smooth_dividedDifference hf).contDiffAt
      (show dividedDifference f (a, 0) = 0 from congrFun heq a ▸ hzero)
      (fun ⟨p, m⟩ u => dividedDifference_even hf p m u)
      (show Surjective (fderiv ℝ (fun b => dividedDifference f (b, 0)) a) from heq ▸ hreg))

/-- Away from the signed boundary, the graph precisely parametrizes actual
distinct projected coincidences of the normalized branch. -/
theorem SignedZeroChart.eventually_projection_eq_resolve
    {f : ((ℝ × ℝ) × ℝ) → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    {a : (ℝ × ℝ) × ℝ} {L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ}
    (c : SignedZeroChart (dividedDifference f) a L) :
    ∀ᶠ z : (((ℝ × ℝ) × ℝ) × ℝ) in 𝓝 (a, 0), z.2 ≠ 0 →
      (normalizedProjection f z.1.1.1 (z.1.1.2, z.1.2 + z.2) =
        normalizedProjection f z.1.1.1 (z.1.1.2, z.1.2 - z.2) ↔
        c.resolve (c.coordinates z) = z) :=
  c.eventually_zero_iff_resolve.mono fun z hz hu =>
    (normalizedProjection_eq_iff hf z.1.1.1 z.1.1.2 z.1.2 z.2 hu).trans hz

/-- Diagonal regularity also persists throughout an ambient neighborhood of
the signed chart (S8 §3.1(2)). -/
theorem eventually_regular_dividedDifference {P W : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [CompleteSpace W] {f : P × ℝ → W}
    (hf : ContDiff ℝ ∞ f) {a : P × ℝ}
    (hreg : Surjective (fderiv ℝ (fun b => fderiv ℝ f b (0, 1)) a)) :
    ∀ᶠ z : (P × ℝ) × ℝ in 𝓝 (a, 0), Surjective (fderiv ℝ (dividedDifference f) z) := by
  have hs : ContDiffAt ℝ ∞ (dividedDifference f) (a, 0) :=
    (smooth_dividedDifference hf).contDiffAt
  have heq : (fun b => dividedDifference f (b, 0)) = fun b => fderiv ℝ f b (0, 1) :=
    funext fun ⟨p, m⟩ => dividedDifference_diagonal f p m
  have hslice := fderiv_slice_left (hs.differentiableAt (by simp))
  have hbase : Surjective (fderiv ℝ (dividedDifference f) (a, 0)) :=
    fun w =>
      let ⟨v, hv⟩ := hreg w
      ⟨(v, 0), (congrFun (congrArg DFunLike.coe (hslice.symm.trans
        (congrArg (fun g => fderiv ℝ g a) heq))) v).trans hv⟩
  exact (hs.fderiv_right (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)).continuousAt.eventually
    (isOpen_setOf_surjective.mem_nhds hbase)

/-- The actual difference restricted to the equal-first-coordinate slice
has full transverse rank at every sufficiently close distinct incidence. -/
theorem eventually_regular_centeredDifference {P W : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [CompleteSpace W] {f : P × ℝ → W}
    (hf : ContDiff ℝ ∞ f) {a : P × ℝ}
    (hreg : Surjective (fderiv ℝ (fun b => fderiv ℝ f b (0, 1)) a)) :
    ∀ᶠ z : (P × ℝ) × ℝ in 𝓝 (a, 0), z.2 ≠ 0 → centeredDifference f z = 0 →
      Surjective (fderiv ℝ (centeredDifference f) z) :=
  (eventually_regular_dividedDifference hf hreg).mono fun z hsurj hu hz => by
    have hG := (centeredDifference_eq_zero_iff hf z.1.1 z.1.2 z.2 hu).mp hz
    rw [fderiv_centeredDifference_of_divisor_eq_zero hf z hG]
    exact fun w =>
      let ⟨v, hv⟩ := hsurj ((2 * z.2)⁻¹ • w)
      ⟨v, by simp only [ContinuousLinearMap.smul_apply, hv, smul_smul,
        mul_inv_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hu), one_smul]⟩

end ExoticS4.Movie.ProjectionDividedDifference
