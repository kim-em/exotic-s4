/-
Bends and corner roundings in local framed charts (F l.601–605, 709–713).
-/
module

public import ExoticS4.Lib.Movie.BallMovieAtlas
public import ExoticS4.Lib.Movie.GraphRounding
public import ExoticS4.Lib.Movie.Germs
public import ExoticS4.Lib.Movie.Motion
public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.Diffeomorph.Family
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Topology.Algebra.Module.FiniteDimension

import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# From a transverse boundary germ to a supported graph comparison

The ambient chart only has to contain the compact track of the comparison.
A transverse defining equation can be read as a graph over the retained
coordinates without changing the chart used to read the framed sheet.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric TauCeti Topology Function
open scoped Manifold ContDiff Topology

/-- The vector-valued derivative of a real function agrees with its manifold derivative. -/
private theorem mvfderiv_apply_eq_mfderiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (g : M → ℝ) (x : M)
    (v : TangentSpace I x) : mvfderiv I g x v = mfderiv I 𝓘(ℝ, ℝ) g x v := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply]


/-- F l.601–605, 709–713: a vertically transverse defining equation is a
smooth graph locally. The inverse-function construction keeps all the base
coordinates, including the framing coordinates, fixed. -/
theorem exists_local_graph_of_vertical_transverse
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {h : E × ℝ → ℝ} {U : Set (E × ℝ)} (hU : IsOpen U)
    (hh : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h U)
    {p : E × ℝ} (hp : p ∈ U) (hzero : h p = 0)
    (hreg : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => h (p.1, t)) p.2).IsInvertible) :
    ∃ V : Set E, ∃ W : Set (E × ℝ), ∃ f : E → ℝ,
      IsOpen V ∧ IsOpen W ∧ p.1 ∈ V ∧ p ∈ W ∧ W ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f V ∧
      (∀ x ∈ V, (x, f x) ∈ W ∧ h (x, f x) = 0) ∧
      ∀ z ∈ W, h z = 0 ↔ z.2 = f z.1 := by
  obtain ⟨Φ₀, hpΦ, hΦ₀⟩ := isLocalDiffeomorphAt_fst_prodMk hh hU hp
    BoundarylessManifold.isInteriorPoint (by simp) hreg
  let Φ := Φ₀.restrOpen U hU
  have hsource : Φ.source = Φ₀.source ∩ U := PartialDiffeomorph.restrOpen_source _ hU
  have hp' : p ∈ Φ.source := hsource.symm ▸ ⟨hpΦ, hp⟩
  have hΦ z (hz : z ∈ Φ.source) : Φ z = (z.1, h z) := by
    simpa only [Φ, PartialDiffeomorph.coe_restrOpen] using (hΦ₀ (hsource ▸ hz).1).symm
  let e := fun x : E => (x, (0 : ℝ))
  let V := e ⁻¹' Φ.target
  let W := Φ.source ∩ Prod.fst ⁻¹' V
  let f := fun x => (Φ.symm (e x)).2
  have hV : IsOpen V := Φ.open_target.preimage (continuous_id.prodMk continuous_const)
  have hpV : p.1 ∈ V := by
    change (p.1, 0) ∈ Φ.target
    simpa only [hΦ p hp', hzero] using Φ.map_source hp'
  have he (x : E) (hx : x ∈ V) : (Φ.symm (e x)).1 = x ∧ h (Φ.symm (e x)) = 0 :=
    Prod.mk.inj ((hΦ _ (Φ.map_target hx)).symm.trans (Φ.right_inv hx))
  have hread (x : E) (hx : x ∈ V) : Φ.symm (e x) = (x, f x) := Prod.ext (he x hx).1 rfl
  refine ⟨V, W, f, hV, Φ.open_source.inter (hV.preimage continuous_fst), hpV,
    ⟨hp', hpV⟩, (inter_subset_left.trans (hsource ▸ inter_subset_right)), ?_, ?_, ?_⟩
  · exact contMDiff_snd.comp_contMDiffOn
      (Φ.contMDiffOn_invFun.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun _ hx => hx))
  · intro x hx
    exact ⟨⟨hread x hx ▸ Φ.map_target hx, hx⟩, hread x hx ▸ (he x hx).2⟩
  · intro z hz
    constructor
    · intro h
      have hΦz : Φ z = e z.1 := (hΦ z hz.1).trans (Prod.ext rfl h)
      exact (congrArg Prod.snd ((Φ.left_inv hz.1).symm.trans (congrArg Φ.symm hΦz)))
    · intro h
      have hz' : Φ.symm (e z.1) = z := (hread z.1 hz.2).trans (Prod.ext rfl h.symm)
      exact hz' ▸ (he z.1 hz.2).2

/-- F l.601–605, 709–713: two independently given boundary equations
through one point, transverse in a common vertical direction, admit graph
readings in the same product neighborhood. -/
theorem exists_two_local_graphs_of_vertical_transverse
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : Bool → E × ℝ → ℝ) {U : Set (E × ℝ)} (hU : IsOpen U)
    (hs : ∀ i, ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (h i) U)
    {p : E × ℝ} (hp : p ∈ U) (hzero : ∀ i, h i p = 0)
    (hreg : ∀ i,
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => h i (p.1, t)) p.2).IsInvertible) :
    ∃ V : Set E, ∃ W : Set (E × ℝ), ∃ f : Bool → E → ℝ,
      IsOpen V ∧ IsOpen W ∧ p.1 ∈ V ∧ p ∈ W ∧ W ⊆ U ∧ ∀ i,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f i) V ∧
      (∀ x ∈ V, (x, f i x) ∈ W ∧ h i (x, f i x) = 0) ∧
      ∀ z ∈ W, h i z = 0 ↔ z.2 = f i z.1 := by
  choose V W f hV hW hpV hpW hWU hfs hgraph hread using fun i =>
    exists_local_graph_of_vertical_transverse hU (hs i) hp (hzero i) (hreg i)
  let W' := W false ∩ W true
  let graph i (x : E) := (x, f i x)
  let V' := (V false ∩ graph false ⁻¹' W') ∩ (V true ∩ graph true ⁻¹' W')
  have hW' : IsOpen W' := (hW false).inter (hW true)
  have hpW' : p ∈ W' := ⟨hpW false, hpW true⟩
  have hgraphC i : ContinuousOn (graph i) (V i) :=
    continuous_id.continuousOn.prodMk (hfs i).continuousOn
  have hpgraph i : graph i p.1 = p :=
    Prod.ext rfl (((hread i p (hpW i)).mp (hzero i)).symm)
  have hV' : IsOpen V' :=
    ((hgraphC false).isOpen_inter_preimage (hV false) hW').inter
      ((hgraphC true).isOpen_inter_preimage (hV true) hW')
  have hpV' : p.1 ∈ V' := ⟨⟨hpV false, hpgraph false ▸ hpW'⟩,
    ⟨hpV true, hpgraph true ▸ hpW'⟩⟩
  have hVsub i : V' ⊆ V i ∩ graph i ⁻¹' W' := by
    cases i
    · exact inter_subset_left
    · exact inter_subset_right
  have hWsub i : W' ⊆ W i := by
    cases i
    · exact inter_subset_left
    · exact inter_subset_right
  exact ⟨V', W', f, hV', hW', hpV', hpW', (hWsub false).trans (hWU false),
    fun i => ⟨(hfs i).mono ((hVsub i).trans inter_subset_left),
      fun x hx => ⟨(hVsub i hx).2, (hgraph i x (hVsub i hx).1).2⟩,
      fun z hz => hread i z (hWsub i hz)⟩⟩

/-- F l.601–605, 709–713: multiply two local profiles by the same cutoff
before extending to the whole base of the Euclidean model. Their compact
region of disagreement and their original profiles on it are retained. -/
theorem exists_global_graph_profiles
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A V : Set E} (hA : IsCompact A) (hV : IsOpen V) (hAV : A ⊆ V)
    {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V)
    (heq : EqOn f g (V \ A)) :
    ∃ f' g' : E → ℝ, ContDiff ℝ ∞ f' ∧ ContDiff ℝ ∞ g' ∧
      EqOn f' f A ∧ EqOn g' g A ∧ EqOn f' g' Aᶜ := by
  obtain ⟨β, hβ, hone, -, hβV, -⟩ :=
    hA.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E) hV hAV
  let extend (p : E → ℝ) (x : E) := β x * p x
  have hsupp (p : E → ℝ) : tsupport (extend p) ⊆ V := by
    have hsub : Function.support (extend p) ⊆ Function.support β := fun x hx hz =>
      hx (show β x * p x = 0 from (congrArg (· * p x) hz).trans (zero_mul _))
    exact (closure_mono hsub).trans hβV
  have hsmooth (p : E → ℝ) (hp : ContDiffOn ℝ ∞ p V) : ContDiff ℝ ∞ (extend p) :=
    (hβ.contDiff.contDiffOn.mul hp).contDiff_of_tsupport_subset hV (hsupp p)
  have hread (p : E → ℝ) : EqOn (extend p) p A := fun x hx =>
    let hβx : β x = 1 := subset_of_mem_nhdsSet hone hx
    (congrArg (· * p x) hβx).trans (one_mul _)
  refine ⟨extend f, extend g, hsmooth f hf, hsmooth g hg, hread f, hread g, ?_⟩
  intro x hx
  by_cases hxV : x ∈ V
  · exact congrArg (β x * ·) (heq ⟨hxV, hx⟩)
  · have hβx := image_eq_zero_of_notMem_tsupport (fun h => hxV (hβV h))
    simp only [extend, hβx, zero_mul]

section Pasting

local notation "D" => ((E2 × ℝ) × ℝ)
local notation "J" => (𝓘(ℝ, D))

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- Choose a direction tangent to the framed sheet on which both cut
differentials are nonzero, and make it the vertical axis of the joint chart. -/
private theorem exists_common_framedBendDerivative
    (frame : E4 →L[ℝ] E2) (d₀ d₁ : E4 →L[ℝ] ℝ)
    (h₀ : Surjective (frame.prod d₀)) (h₁ : Surjective (frame.prod d₁)) :
    ∃ a : E4 →L[ℝ] ℝ, ∃ v : E4, ((frame.prod a).prod d₀).IsInvertible ∧
      ((frame.prod a).prod d₀) v = ((0, 0), 1) ∧ d₁ v ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := h₀ (0, 1)
  obtain ⟨v₁, hv₁⟩ := h₁ (0, 1)
  have hf₀ : frame v₀ = 0 := congrArg Prod.fst hv₀
  have hf₁ : frame v₁ = 0 := congrArg Prod.fst hv₁
  have hd₀ : d₀ v₀ = 1 := congrArg Prod.snd hv₀
  have hd₁ : d₁ v₁ = 1 := congrArg Prod.snd hv₁
  have hdir : ∃ v : E4, frame v = 0 ∧ d₀ v = 1 ∧ d₁ v ≠ 0 := by
    by_cases h₀₁ : d₁ v₀ = 0
    · by_cases h₁₀ : d₀ v₁ = 0
      · exact ⟨v₀ + v₁, by simp only [map_add, hf₀, hf₁, add_zero],
          by simp only [map_add, hd₀, h₁₀, add_zero],
          by simpa only [map_add, h₀₁, hd₁, zero_add] using (one_ne_zero : (1 : ℝ) ≠ 0)⟩
      · exact ⟨(d₀ v₁)⁻¹ • v₁, by simp only [map_smul, hf₁, smul_zero],
          by simp only [map_smul, smul_eq_mul, inv_mul_cancel₀ h₁₀],
          by simpa only [map_smul, smul_eq_mul, hd₁, mul_one] using inv_ne_zero h₁₀⟩
    · exact ⟨v₀, hf₀, hd₀, h₀₁⟩
  obtain ⟨v, hvf, hv₀, hv₁⟩ := hdir
  obtain ⟨b, hb⟩ := ContinuousLinearMap.exists_isInvertible_prod_of_surjective (F := ℝ) h₀
    (by simp : Module.finrank ℝ ℝ + Module.finrank ℝ (E2 × ℝ) = Module.finrank ℝ E4)
  let a := b - b v • d₀
  have hdim : Module.finrank ℝ E4 = Module.finrank ℝ D := by simp
  refine ⟨a, v, (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hdim).2 ?_,
    by simp [a, hvf, hv₀], hv₁⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hfz : frame z = 0 := congrArg (fun w : D => w.1.1) hz
  have hdz : d₀ z = 0 := congrArg Prod.snd hz
  have haz : a z = 0 := congrArg (fun w : D => w.1.2) hz
  have hbz : b z = 0 := by
    simpa [a, hdz] using haz
  apply hb.injective
  exact Prod.ext (hbz.trans (map_zero b).symm)
    (Prod.ext (hfz.trans (map_zero frame).symm) (hdz.trans (map_zero d₀).symm))

/-- F l.601–605, 709–713: at a point transverse to both prescribed cuts,
choose the free normal coordinate so that the vertical axis of its framed
chart is transverse to both. The first cut itself is the last coordinate. -/
theorem exists_common_framedBendCoordinates (F : Filling H X o c)
    {cut₀ cut₁ : X → ℝ} (hc₀ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ cut₀)
    {x : X} (hx : x ∈ F.surface.carrier)
    (ht₀ : Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut₀ x)))
    (ht₁ : Surjective ((mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x).prod
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut₁ x))) :
    ∃ a : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ a ∧
      let L := mfderiv (𝓡 4) J (fun y => ((F.surface.f y, a y), cut₀ y)) x
      L.IsInvertible ∧ ∃ v : E4, L v = ((0, 0), 1) ∧
        mvfderiv (𝓡 4) cut₁ x v ≠ 0 := by
  obtain ⟨A, v, hA, hv, hv₁⟩ := exists_common_framedBendDerivative
    (mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x)
    (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut₀ x) (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut₁ x)
    ht₀ ht₁
  obtain ⟨a, ha, -, -, -, hda⟩ := exists_contMDiff_hasCompactSupport_mvfderiv_eq
    (I := 𝓡 4) x 0 A Filter.univ_mem
  have hmf : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) a x = A :=
    ContinuousLinearMap.ext fun w =>
      (mvfderiv_apply_eq_mfderiv_apply a x w).symm.trans (congrFun (congrArg DFunLike.coe hda) w)
  refine ⟨a, ha, ?_⟩
  have hf := (F.isFramedSurface.contMDiffAt hx).mdifferentiableAt (by simp)
  have ha' := (ha x).mdifferentiableAt (by simp)
  have hc := (hc₀ x).mdifferentiableAt (by simp)
  dsimp only
  rw [show mfderiv (𝓡 4) J (fun y => ((F.surface.f y, a y), cut₀ y)) x =
      ((mfderiv (𝓡 4) 𝓘(ℝ, E2) F.surface.f x).prod A).prod
        (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) cut₀ x) from
    ContinuousLinearMap.ext fun w => by
      change mvfderiv (𝓡 4) (fun y => ((F.surface.f y, a y), cut₀ y)) x w = _
      rw [(hf.prodMk_space ha').mvfderiv_prodMk_apply hc, hf.mvfderiv_prodMk_apply ha']
      simp only [mvfderiv_apply_eq_mfderiv_apply, hmf]
      rfl]
  exact ⟨hA, v, hv, (mvfderiv_apply_eq_mfderiv_apply (I := 𝓡 4) cut₁ x v).symm ▸ hv₁⟩

/-- F l.596–605, 711–713: the original framing and two independent normal
coordinates determine one open chart near a transverse sheet point. The chart
can lie in any prescribed open region off the input balls. -/
theorem exists_local_framedBendChart (F : Filling H X o c)
    (normal₁ normal₂ : X → ℝ)
    (hn₁ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ normal₁)
    (hn₂ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ normal₂)
    {R : Set X} (hR : IsOpen R)
    (hclear : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) R)
    {x : X} (hx : x ∈ F.surface.carrier) (hxR : x ∈ R)
    (ht : (mfderiv (𝓡 4) J (fun y => ((F.surface.f y, normal₁ y), normal₂ y)) x).IsInvertible) :
    ∃ U : TopologicalSpace.Opens D, ∃ χ : U → X,
      IsLocalDiffeomorph J (𝓡 4) ∞ χ ∧ IsOpenEmbedding χ ∧ x ∈ range χ ∧ range χ ⊆ R ∧
      ∀ z : U, (χ z ∈ F.surface.carrier ↔ z.val.1.1 = 0) ∧
        F.surface.f (χ z) = z.val.1.1 ∧ normal₁ (χ z) = z.val.1.2 ∧
        normal₂ (χ z) = z.val.2 := by
  obtain ⟨W, hW, hFW, hlocal⟩ := F.isFramedSurface.exists_open_germ
  let g : X → D := fun y => ((F.surface.f y, normal₁ y), normal₂ y)
  have hf : ContMDiffOn (𝓡 4) 𝓘(ℝ, E2) ∞ F.surface.f (W ∩ R) :=
    fun y hy => ((hlocal y hy.1).1).contMDiffWithinAt
  have hg : ContMDiffOn (𝓡 4) J ∞ g (W ∩ R) :=
    (hf.prodMk_space hn₁.contMDiffOn).prodMk_space hn₂.contMDiffOn
  obtain ⟨L, hL⟩ := ht
  obtain ⟨Φ₀, hxΦ₀, hΦ₀⟩ := isLocalDiffeomorphAt_of_mfderiv_eq hg (hW.inter hR)
    ⟨hFW hx, hxR⟩ BoundarylessManifold.isInteriorPoint (by simp) hL
  let Φ := Φ₀.restrOpen (W ∩ R) (hW.inter hR)
  have hsource : Φ.source = Φ₀.source ∩ (W ∩ R) :=
    PartialDiffeomorph.restrOpen_source _ (hW.inter hR)
  have hrange : Φ.source ⊆ W ∩ R := hsource ▸ inter_subset_right
  have hread y (hy : y ∈ Φ.source) : g y = Φ y := by
    simpa only [Φ, PartialDiffeomorph.coe_restrOpen] using hΦ₀ (hsource ▸ hy).1
  have hxΦ : x ∈ Φ.source := hsource.symm ▸ ⟨hxΦ₀, hFW hx, hxR⟩
  let U : TopologicalSpace.Opens D := ⟨Φ.target, Φ.open_target⟩
  let χ : U → X := fun z => Φ.symm z.val
  have hχ : IsLocalDiffeomorph J (𝓡 4) ∞ χ := fun z =>
    IsLocalDiffeomorphAt.comp
      (hf := isLocalDiffeomorph_subtype_val (I := J) (n := ∞) z)
      (hg := Φ.symm.isLocalDiffeomorphAt J (𝓡 4) ∞ (show z.val ∈ Φ.symm.source from z.property))
  refine ⟨U, χ, hχ,
    Φ.symm.toOpenPartialHomeomorph.isOpenEmbedding_restrict,
    ⟨⟨Φ x, Φ.map_source hxΦ⟩, Φ.left_inv hxΦ⟩,
    fun _ ⟨z, hz⟩ => hz ▸ (hrange (Φ.map_target z.property)).2, ?_⟩
  intro z
  have hy := hrange (Φ.map_target z.property)
  have hcoords : g (χ z) = z.val :=
    (hread _ (Φ.map_target z.property)).trans (Φ.right_inv z.property)
  have hframe : F.surface.f (χ z) = z.val.1.1 := congrArg (fun p : D => p.1.1) hcoords
  have hoff : χ z ∉ ⋃ i, F.chart i '' ball (0 : E4) 1 := fun h =>
    let ⟨i, hi⟩ := mem_iUnion.mp h
    Set.disjoint_left.mp (hclear i) (image_mono ball_subset_closedBall hi) hy.2
  exact ⟨⟨fun h => hframe.symm.trans (F.isFramedSurface.f_eq_zero _ h),
      fun h => ((hlocal _ hy.1).2 (hframe.trans h)).resolve_right hoff⟩,
    hframe, congrArg (fun p : D => p.1.2) hcoords, congrArg Prod.snd hcoords⟩

/-- A diffeotopy supported inside an open chart restricts to that chart. -/
theorem exists_diffeotopy_restrictOpen
    {E B M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace B]
    {I : ModelWithCorners ℝ E B} [TopologicalSpace M] [ChartedSpace B M] (Λ : Diffeotopy I ∞ M)
    (U : TopologicalSpace.Opens M) {K : Set M} (hKU : K ⊆ U)
    (hfix : ∀ t z, z ∉ K → Λ (t, z) = z) :
    ∃ ΛU : Diffeotopy I ∞ U, ∀ t z, (ΛU (t, z) : M) = Λ (t, (z : M)) := by
  have hmap (t : unitInterval) (z : U) : Λ (t, (z : M)) ∈ U := by
    by_contra hn
    have hsame := hfix t (Λ (t, (z : M))) (fun hk => hn (hKU hk))
    have he := congrArg (fun y => Λ.symm (t, y)) hsame
    rw [Λ.symm_apply_mk_apply, Λ.symm_apply_mk_apply] at he
    exact hn (he.symm ▸ z.property)
  have hmapInv (t : unitInterval) (z : U) : Λ.symm (t, (z : M)) ∈ U := by
    by_contra hn
    have hsame := hfix t (Λ.symm (t, (z : M))) (fun hk => hn (hKU hk))
    rw [Λ.apply_mk_symm_apply] at hsame
    exact hn (hsame ▸ z.property)
  let w (p : unitInterval × U) : unitInterval × M := (p.1, p.2.val)
  have hw : ContMDiff ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ w :=
    contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd)
  let φ (p : unitInterval × U) : U := ⟨Λ (w p), hmap p.1 p.2⟩
  let ψ (p : unitInterval × U) : U := ⟨Λ.symm (w p), hmapInv p.1 p.2⟩
  have hφ : ContMDiff ((𝓡∂ 1).prod I) I ∞ φ :=
    (ContMDiff.subtypeVal_comp_iff U _).mp (Λ.contMDiff.comp hw)
  have hψ : ContMDiff ((𝓡∂ 1).prod I) I ∞ ψ :=
    (ContMDiff.subtypeVal_comp_iff U _).mp (Λ.symm.contMDiff.comp hw)
  let d : (unitInterval × U) ≃ₘ^∞⟮(𝓡∂ 1).prod I, (𝓡∂ 1).prod I⟯ (unitInterval × U) :=
    { toEquiv := ⟨fun p => (p.1, φ p), fun p => (p.1, ψ p),
        fun p => Prod.ext rfl (Subtype.ext (Λ.symm_apply_mk_apply p.1 (p.2 : M))),
        fun p => Prod.ext rfl (Subtype.ext (Λ.apply_mk_symm_apply p.1 (p.2 : M)))⟩
      contMDiff_toFun := contMDiff_fst.prodMk hφ
      contMDiff_invFun := contMDiff_fst.prodMk hψ }
  exact ⟨⟨d, fun _ => rfl, fun z => Subtype.ext (Λ.apply_zero (z : M))⟩, fun _ _ => rfl⟩

section ProductGraph

variable {E B : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  [TopologicalSpace M] [ChartedSpace B M] [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]

local notation "Jp" => ModelWithCorners.prod I 𝓘(ℝ, ℝ)

/-- F l.601–605, 709–713: the graph comparison extends along the inverse of
a framed chart on an open subset of the model. The two sides, full framing,
and original labeled input charts are carried by the same motion. -/
theorem exists_productGraphPasting (F : Filling H X o c) (U : TopologicalSpace.Opens (M × ℝ))
    (χ : U → X) (hχ : IsLocalDiffeomorph Jp (𝓡 4) ∞ χ) (hopen : IsOpenEmbedding χ)
    (profile : SurfaceData M)
    (hchart : ∀ z : U, (χ z ∈ F.surface.carrier ↔ z.val.1 ∈ profile.carrier) ∧
      F.surface.f (χ z) = profile.f z.val.1)
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {A : Set M} (hA : IsCompact A) (heq : EqOn f g Aᶜ)
    (htrack : ∀ (t : unitInterval) z, z ∈ A → (z, f z + (t : ℝ) * (g z - f z)) ∈ U)
    (hballs : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (range χ)) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ range χ → Φ (t, y) = y) ∧
      (∀ (t : unitInterval) z (hz : z ∈ A),
        Φ (t, χ ⟨(z, f z), by simpa using htrack 0 z hz⟩) =
          χ ⟨(z, f z + (t : ℝ) * (g z - f z)), htrack t z hz⟩) ∧
      (∀ z : U, ∃ w : U, Φ.final (χ z) = χ w ∧ w.val.1 = z.val.1 ∧
        (g w.val.1 ≤ w.val.2 ↔ f z.val.1 ≤ z.val.2) ∧
        (w.val.2 ≤ g w.val.1 ↔ z.val.2 ≤ f z.val.1)) ∧
      F.Isotopic (move F Φ) ∧ (move F Φ).surface = F.surface ∧
      (∀ i, (move F Φ).tag i = F.tag i) ∧
      ∀ i, (move F Φ).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i := by
  obtain ⟨Λ, K, hK, hKU, hΛ, hbase, hgraphs⟩ :=
    exists_supportedProductGraphInterpolation f g hf hg hA heq U.isOpen
      (fun t ht z hz => htrack ⟨t, ht⟩ z hz)
  obtain ⟨ΛU, hΛU⟩ := exists_diffeotopy_restrictOpen Λ U hKU hΛ
  let KU : Set U := (Subtype.val : U → (M × ℝ)) ⁻¹' K
  have hKUcompact : IsCompact KU := IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    change IsCompact (Subtype.val '' ((Subtype.val : U → (M × ℝ)) ⁻¹' K))
    rw [image_preimage_eq_inter_range, show range (Subtype.val : U → (M × ℝ)) = (U : Set (M × ℝ))
      from Subtype.range_coe, inter_eq_left.mpr hKU]
    exact hK)
  obtain ⟨Φ, hΦ, hfix⟩ := Diffeotopy.exists_extend_of_isCompact hχ hopen ΛU hKUcompact
    (fun t z hz => Subtype.ext ((hΛU t z).trans (hΛ t z hz)))
  have hfixU : ∀ t y, y ∉ range χ → Φ (t, y) = y :=
    fun t y hy => hfix t y fun h => hy (image_subset_range _ _ h)
  have hbaseU (t : unitInterval) (z : U) : (ΛU (t, z) : (M × ℝ)).1 = z.val.1 :=
    (congrArg Prod.fst (hΛU t z)).trans (hbase t z)
  have hkeep y : F.surface.f (Φ.final y) = F.surface.f y ∧
      (Φ.final y ∈ F.surface.carrier ↔ y ∈ F.surface.carrier) := by
    by_cases hy : y ∈ range χ
    · obtain ⟨z, rfl⟩ := hy
      rw [Diffeotopy.final_apply, hΦ]
      have hb := hbaseU 1 z
      exact ⟨(hchart (ΛU (1, z))).2.trans ((congrArg profile.f hb).trans (hchart z).2.symm),
        (hchart (ΛU (1, z))).1.trans ((congrArg (· ∈ profile.carrier) hb).to_iff.trans
          (hchart z).1.symm)⟩
    · simp only [Diffeotopy.final_apply, hfixU _ _ hy, and_self]
  have hcarrier : Φ.final '' F.surface.carrier = F.surface.carrier :=
    Set.ext fun y => ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hkeep x).2.mpr hx,
      fun hy => ⟨Φ.final.symm y, (hkeep _).2.mp ((Φ.final.apply_symm_apply y).symm ▸ hy),
        Φ.final.apply_symm_apply y⟩⟩
  have hnormal : F.surface.f ∘ Φ.final.toEquiv.symm = F.surface.f :=
    funext fun y => ((hkeep (Φ.final.symm y)).1).symm.trans
      (congrArg F.surface.f (Φ.final.apply_symm_apply y))
  have hsurface : (move F Φ).surface = F.surface := congrArg₂ SurfaceData.mk hcarrier hnormal
  have hfinal z : Λ.final (z, f z) = (z, g z) := by
    rw [Diffeotopy.final_apply, hgraphs, Set.Icc.coe_one, one_mul, add_comm (f z), sub_add_cancel]
  refine ⟨Φ, hfixU, fun t z hz => (hΦ t _).trans (congrArg χ (Subtype.ext
      ((hΛU t _).trans (hgraphs t z)))), ?_, isotopic_move F Φ, hsurface,
    move_tag F Φ, fun i => eventually_nhdsSet_iff_forall.mpr (fun y hy => ?_)⟩
  · intro z
    refine ⟨ΛU (1, z), (Diffeotopy.final_apply Φ _).trans (hΦ 1 z), hbaseU 1 z, ?_⟩
    simpa only [Diffeotopy.final_apply, hΛU 1 z] using
      productGraphSides_of_ambientInterpolation Λ f g hbase hfinal (z : (M × ℝ))
  · obtain ⟨V, -, hV, -, hlocal⟩ := F.isBallChart i
    have hclosed := (hKUcompact.image hχ.contMDiff.continuous).isClosed
    have hout : F.chart i y ∉ χ '' KU := fun h =>
      Set.disjoint_left.mp (hballs i) (mem_image_of_mem _ hy) (image_subset_range _ _ h)
    have hnear : ∀ᶠ u in 𝓝 y, F.chart i u ∉ χ '' KU :=
      ((hlocal y (hV hy)).1.contMDiffAt.continuousAt.eventually
        (hclosed.isOpen_compl.mem_nhds hout))
    exact hnear.mono fun u hu => (Diffeotopy.final_apply Φ _).trans (hfix 1 _ hu)

end ProductGraph

/-- F l.601–605, 709–713: the graph comparison extends along the inverse of
a framed chart on an open subset of the model. The two sides, full framing,
and original labeled input charts are carried by the same motion. -/
theorem exists_localGraphPasting (F : Filling H X o c) (U : TopologicalSpace.Opens D)
    (χ : U → X) (hχ : IsLocalDiffeomorph J (𝓡 4) ∞ χ) (hopen : IsOpenEmbedding χ)
    (hchart : ∀ z : U, (χ z ∈ F.surface.carrier ↔ z.val.1.1 = 0) ∧
      F.surface.f (χ z) = z.val.1.1)
    (f g : E2 × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A : Set (E2 × ℝ)} (hA : IsCompact A) (heq : EqOn f g Aᶜ)
    (htrack : ∀ (t : unitInterval) z, z ∈ A → (z, f z + (t : ℝ) * (g z - f z)) ∈ U)
    (hballs : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (range χ)) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ range χ → Φ (t, y) = y) ∧
      (∀ (t : unitInterval) z (hz : z ∈ A),
        Φ (t, χ ⟨(z, f z), by simpa using htrack 0 z hz⟩) =
          χ ⟨(z, f z + (t : ℝ) * (g z - f z)), htrack t z hz⟩) ∧
      (∀ z : U, ∃ w : U, Φ.final (χ z) = χ w ∧ w.val.1 = z.val.1 ∧
        (g w.val.1 ≤ w.val.2 ↔ f z.val.1 ≤ z.val.2) ∧
        (w.val.2 ≤ g w.val.1 ↔ z.val.2 ≤ f z.val.1)) ∧
      F.Isotopic (move F Φ) ∧ (move F Φ).surface = F.surface ∧
      (∀ i, (move F Φ).tag i = F.tag i) ∧
      ∀ i, (move F Φ).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i := by
  revert χ
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  intro χ hχ hopen hchart hballs
  exact exists_productGraphPasting F U χ hχ hopen ⟨{p | p.1 = 0}, Prod.fst⟩
    hchart f g hf.contMDiff hg.contMDiff hA heq htrack hballs

/-- F l.601–605, 709–713: compare two independently supplied local graph
profiles on their compact region of disagreement. The full comparison is
relative to every exterior marking point and to the closed input charts. -/
theorem exists_local_rounding_comparison
    (F : Filling H X o c) (U : TopologicalSpace.Opens D)
    (χ : U → X) (hχ : IsLocalDiffeomorph J (𝓡 4) ∞ χ) (hopen : IsOpenEmbedding χ)
    (hchart : ∀ z : U, (χ z ∈ F.surface.carrier ↔ z.val.1.1 = 0) ∧
      F.surface.f (χ z) = z.val.1.1)
    {A V : Set (E2 × ℝ)} (hA : IsCompact A) (hV : IsOpen V) (hAV : A ⊆ V)
    {f g : E2 × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V)
    (heq : EqOn f g (V \ A))
    (htrack : ∀ (t : unitInterval) z, z ∈ A → (z, f z + (t : ℝ) * (g z - f z)) ∈ U)
    (hballs : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (range χ)) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ range χ → Φ (t, y) = y) ∧
      (∀ (t : unitInterval) z (hz : z ∈ A),
        Φ (t, χ ⟨(z, f z), by simpa using htrack 0 z hz⟩) =
          χ ⟨(z, f z + (t : ℝ) * (g z - f z)), htrack t z hz⟩) ∧
      (∀ z : U, z.val.1 ∈ A → ∃ w : U, Φ.final (χ z) = χ w ∧ w.val.1 = z.val.1 ∧
        (g w.val.1 ≤ w.val.2 ↔ f z.val.1 ≤ z.val.2) ∧
        (w.val.2 ≤ g w.val.1 ↔ z.val.2 ≤ f z.val.1)) ∧
      F.Isotopic (move F Φ) ∧ (move F Φ).surface = F.surface ∧
      (∀ i, (move F Φ).tag i = F.tag i) ∧
      ∀ i, (move F Φ).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i := by
  obtain ⟨f', g', hf', hg', ef, eg, heq'⟩ := exists_global_graph_profiles hA hV hAV hf hg heq
  have htrack' (t : unitInterval) z (hz : z ∈ A) :
      (z, f' z + (t : ℝ) * (g' z - f' z)) ∈ U := by
    simpa only [ef hz, eg hz] using htrack t z hz
  obtain ⟨Φ, hfix, hmotion, hsides, hisotopic, hsurf, htags, hcharts⟩ :=
    exists_localGraphPasting F U χ hχ hopen hchart f' g' hf' hg' hA heq' htrack' hballs
  refine ⟨Φ, hfix, ?_, ?_, hisotopic, hsurf, htags, hcharts⟩
  · intro t z hz
    have h₀ : (⟨(z, f z), by simpa using htrack 0 z hz⟩ : U) =
        ⟨(z, f' z), by simpa using htrack' 0 z hz⟩ :=
      Subtype.ext (Prod.ext rfl (ef hz).symm)
    have h₁ : (⟨(z, f' z + (t : ℝ) * (g' z - f' z)), htrack' t z hz⟩ : U) =
        ⟨(z, f z + (t : ℝ) * (g z - f z)), htrack t z hz⟩ :=
      Subtype.ext (Prod.ext rfl (by
        change f' z + (t : ℝ) * (g' z - f' z) = f z + (t : ℝ) * (g z - f z)
        rw [ef hz, eg hz]))
    exact ((congrArg (fun w : U => Φ (t, χ w)) h₀).trans (hmotion t z hz)).trans
      (congrArg χ h₁)
  · intro z hz
    obtain ⟨w, hw, hb, hs⟩ := hsides z
    exact ⟨w, hw, hb, by simpa only [ef hz, eg (hb.symm ▸ hz)] using hs⟩


universe v w u

/-- F l.596–605, 709–713: the actual relative rounding motion compares all
marked movie readings of its two endpoints by the variable-frame atlas.
An evaluation invariant under the global templates therefore agrees on
these readings, including when they use different chart choices. -/
theorem exists_marked_localRoundingComparison
    {S : Syntax.{0, v} (Filling H X o c)} {ι : Type w} {B : ι → BallReadingContext S}
    (atlas : BallMovieAtlas B) {Y : Type u} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    (F : Filling H X o c) (U : TopologicalSpace.Opens D)
    (χ : U → X) (hχ : IsLocalDiffeomorph J (𝓡 4) ∞ χ) (hopen : IsOpenEmbedding χ)
    (hchart : ∀ z : U, (χ z ∈ F.surface.carrier ↔ z.val.1.1 = 0) ∧
      F.surface.f (χ z) = z.val.1.1)
    {A V : Set (E2 × ℝ)} (hA : IsCompact A) (hV : IsOpen V) (hAV : A ⊆ V)
    {f g : E2 × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V)
    (heq : EqOn f g (V \ A))
    (htrack : ∀ (t : unitInterval) z, z ∈ A → (z, f z + (t : ℝ) * (g z - f z)) ∈ U)
    (hballs : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (range χ)) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ range χ → Φ (t, y) = y) ∧
      (∀ (t : unitInterval) z (hz : z ∈ A),
        Φ (t, χ ⟨(z, f z), by simpa using htrack 0 z hz⟩) =
          χ ⟨(z, f z + (t : ℝ) * (g z - f z)), htrack t z hz⟩) ∧
      ∀ m n, S.represents m F → S.represents n (move F Φ) →
        Relation.EqvGen S.step m n ∧ eval m = eval n := by
  obtain ⟨Φ, hfix, hmotion, _, hisotopic, _, _, _⟩ :=
    exists_local_rounding_comparison F U χ hχ hopen hchart hA hV hAV hf hg heq htrack hballs
  exact ⟨Φ, hfix, hmotion, fun m n hm hn =>
    let h := atlas.complete m n F (move F Φ) hm hn hisotopic
    ⟨h, S.eval_eq_of_moves eval hstep h⟩⟩


end Pasting

end ExoticS4.Movie
