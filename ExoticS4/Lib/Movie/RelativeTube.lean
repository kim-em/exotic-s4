/-
Relative normal equations for framed ball movies (F l.587–598).
-/
module

public import ExoticS4.Lib.Movie.CollaredPasting
public import ExoticS4.Lib.Movie.FramedTube
public import ExoticS4.Lib.Movie.TubeGerm
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph

/-!
# Tubular coordinates with a prescribed framing and collar

A retraction onto an embedded sheet converts the prescribed normal covectors into
a defining equation. A smooth cutoff gives the prescribed equation on the whole
protected collar germ. The cutoff preserves the specified first derivative
along the sheet. The fibrewise inverse function theorem then gives framed
tubular coordinates.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Function Set Filter TauCeti
open scoped ContDiff Manifold Topology

variable {B : Type} [TopologicalSpace B] [ChartedSpace (Fin 2 → ℝ) B]

/-- Realize a smooth field of normal covectors in Euclidean ambient coordinates.
The field need only annihilate the sheet tangent. The retraction is used to
evaluate it and to subtract the corresponding point of the sheet (F l.596–598). -/
private theorem exists_normalEquation_of_retraction
    {q : B → E4} (hq : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    {r : E4 → B} {U : Set E4} (hU : IsOpen U) (hqU : range q ⊆ U)
    (hr : ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 2 → ℝ) ∞ r U) (hrq : LeftInverse r q)
    {A : B → E4 →L[ℝ] E2}
    (hA : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E4 →L[ℝ] E2) ∞ A)
    (hAtan : ∀ b, (A b).comp (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) q b) = 0) :
    ∃ N : E4 → E2, ContDiffOn ℝ ∞ N U ∧
      (∀ b, N (q b) = 0) ∧ ∀ b, fderiv ℝ N (q b) = A b := by
  let d : E4 → E4 := fun y => y - q (r y)
  let N : E4 → E2 := fun y => A (r y) (d y)
  have hd : ContDiffOn ℝ ∞ d U :=
    contDiffOn_id.sub (contMDiffOn_iff_contDiffOn.mp (hq.comp_contMDiffOn hr))
  have hAr : ContDiffOn ℝ ∞ (A ∘ r) U :=
    contMDiffOn_iff_contDiffOn.mp (hA.comp_contMDiffOn hr)
  have hzero (b : B) : d (q b) = 0 := by simp [d, hrq b]
  refine ⟨N, hAr.clm_apply hd, fun b => by simp [N, hzero b], ?_⟩
  intro b
  have hb := hU.mem_nhds (hqU (mem_range_self b))
  have hrb := (hr.contMDiffAt hb).mdifferentiableAt (by simp)
  have hqb := hq.mdifferentiable (by simp) (r (q b))
  have hd' : mvfderiv (𝓡 4) d (q b) =
      mvfderiv (𝓡 4) id (q b) -
        (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) q (r (q b))).comp
          (mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℝ) r (q b)) := by
    change mvfderiv (𝓡 4) (fun y => id y - (q ∘ r) y) (q b) = _
    rw [mvfderiv_fun_sub mdifferentiableAt_id (hqb.comp (q b) hrb),
      mvfderiv_comp (q b) hqb hrb]
  have hN := (hA.comp_contMDiffOn hr |>.contMDiffAt hb).mdifferentiableAt (by simp)
  have hD := ((contMDiffOn_iff_contDiffOn.mpr hd).contMDiffAt hb).mdifferentiableAt (by simp)
  have hdid : mvfderiv (𝓡 4) (id : E4 → E4) (q b) =
      (show TangentSpace (𝓡 4) (q b) →L[ℝ] E4 from ContinuousLinearMap.id ℝ E4) := by
    ext1 v
    simp [mvfderiv, mfderiv_id]
    rfl
  have htan (v : TangentSpace (𝓡 4) (q b)) :=
    DFunLike.congr_fun (hAtan (r (q b)))
      (mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℝ) r (q b) v)
  have hder : mvfderiv (𝓡 4) N (q b) =
      (show TangentSpace (𝓡 4) (q b) →L[ℝ] E2 from A b) := by
    ext1 v
    change mvfderiv (𝓡 4) (fun y => (A ∘ r) y (d y)) (q b) v = _
    rw [mvfderiv_clm_apply hN hD, hd', hdid]
    have hv := htan v
    change A (r (q b)) (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) q (r (q b))
      (mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℝ) r (q b) v)) = 0 at hv
    simp only [hzero, map_zero, zero_add, Function.comp_apply]
    change A (r (q b)) ((show E4 from v) - mvfderiv 𝓘(ℝ, Fin 2 → ℝ) q (r (q b))
      (mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℝ) r (q b) v)) = A b v
    rw [map_sub, hv, sub_zero, hrq b]
  rw [mvfderiv_eq_fderiv] at hder
  exact hder

omit [TopologicalSpace B] [ChartedSpace (Fin 2 → ℝ) B] in
/-- A smooth cutoff realizes a prescribed full germ on a closed protected set.
Where the two normal equations meet on the sheet their values and first derivatives
agree, so interpolation preserves the framing (F l.587–598). -/
private theorem exists_relativeNormalEquation {q : B → E4} {A : B → E4 →L[ℝ] E2}
    {U V K : Set E4} (hU : IsOpen U) (hqU : range q ⊆ U) (hV : IsOpen V)
    (hK : IsClosed K) (hKV : K ⊆ V) {G P : E4 → E2}
    (hG : ContDiffOn ℝ ∞ G U) (hGzero : ∀ b, G (q b) = 0)
    (hGA : ∀ b, fderiv ℝ G (q b) = A b)
    (hP : ContDiffOn ℝ ∞ P (U ∩ V))
    (hPA : ∀ b, q b ∈ V → P (q b) = 0 ∧ fderiv ℝ P (q b) = A b) :
    ∃ N : E4 → E2, ContDiffOn ℝ ∞ N U ∧ (∀ b, N (q b) = 0) ∧
      (∀ b, fderiv ℝ N (q b) = A b) ∧ N =ᶠ[𝓝ˢ K] P := by
  obtain ⟨χ, hχ₀, hχ₁, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡 4) (n := ⊤) hV.isClosed_compl hK (Set.disjoint_left.mpr fun x hx hk => hx (hKV hk))
  let N : E4 → E2 := fun y => G y + χ y • (P y - G y)
  have hχ : ContDiff ℝ ∞ (χ : E4 → ℝ) := contMDiff_iff_contDiff.mp χ.contMDiff
  have hout (x : E4) (hx : x ∉ V) : N =ᶠ[𝓝 x] G :=
    (hχ₀.filter_mono (nhds_le_nhdsSet hx)).mono fun y hy => by simp [N, hy]
  have hin : N =ᶠ[𝓝ˢ K] P := hχ₁.mono fun y hy => by simp [N, hy]
  have hs : ContDiffOn ℝ ∞ N U := by
    intro x hx
    by_cases hxV : x ∈ V
    · exact ((hG.contDiffAt (hU.mem_nhds hx)).add
        (hχ.contDiffAt.smul ((hP.contDiffAt ((hU.inter hV).mem_nhds ⟨hx, hxV⟩)).sub
          (hG.contDiffAt (hU.mem_nhds hx))))).contDiffWithinAt
    · exact ((hG.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq
        (hout x hxV)).contDiffWithinAt
  refine ⟨N, hs, ?_, ?_, hin⟩
  · intro b
    by_cases hb : q b ∈ V
    · simp [N, hGzero, (hPA b hb).1]
    · exact (hout (q b) hb).eq_of_nhds.trans (hGzero b)
  · intro b
    by_cases hb : q b ∈ V
    · have hq : q b ∈ U := hqU (mem_range_self b)
      have hG' := ((hG.contDiffAt (hU.mem_nhds hq)).differentiableAt
        (by simp)).hasFDerivAt
      have hP' := ((hP.contDiffAt ((hU.inter hV).mem_nhds ⟨hq, hb⟩)).differentiableAt
        (by simp)).hasFDerivAt
      have hχ' := (hχ.differentiable (by simp) (q b)).hasFDerivAt
      rw [hGA b] at hG'
      rw [(hPA b hb).2] at hP'
      change fderiv ℝ (G + (χ : E4 → ℝ) • (P - G)) (q b) = A b
      simpa [hGzero b, (hPA b hb).1] using
        (hG'.add (hχ'.smul (hP'.sub hG'))).fderiv
    · exact (hout (q b) hb).fderiv_eq.trans (hGA b)

/-- A tube on an open neighbourhood of the zero section. The normal equation
also has values outside the tube so that an entire protected ambient germ can
be retained, including points away from the sheet (F l.587–598). -/
structure RelativeFramedTube (q : B → E4) (A : B → E4 →L[ℝ] E2)
    (P : E4 → E2) (K : Set E4) where
  /-- The ambient open set where the entire normal equation is smooth. -/
  domain : TopologicalSpace.Opens E4
  cover : range q ⊆ domain
  /-- A map on the original ambient space, retaining the full prescribed collar. -/
  normal : E4 → E2
  smooth : ContDiffOn ℝ ∞ normal domain
  framing : ∀ b, fderiv ℝ normal (q b) = A b
  collar : normal =ᶠ[𝓝ˢ K] P
  /-- Coordinates on an open tube within the smooth domain. -/
  coordinates : PartialDiffeomorph (𝓡 4) ((𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2))
    domain (B × E2) ∞
  source_zero : ∀ b, (⟨q b, cover (mem_range_self b)⟩ : domain) ∈ coordinates.source
  target_zero : ∀ b, (b, (0 : E2)) ∈ coordinates.target
  core : ∀ b, (coordinates.symm (b, 0) : E4) = q b
  normal_coordinate : ∀ y : domain, (coordinates y).2 = normal y

variable [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ B] [Nonempty B] in
/-- The normal construction with a specified retraction, for matching the base
coordinate of a collar as well as its normal equation (F l.587–598). -/
private theorem exists_relativeFramedTube_of_retraction {q : B → E4}
    (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    {r : E4 → B} {U : Set E4} (hU : IsOpen U) (hqU : range q ⊆ U)
    (hr : ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 2 → ℝ) ∞ r U) (hrq : LeftInverse r q)
    {A : B → E4 →L[ℝ] E2}
    (hA : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E4 →L[ℝ] E2) ∞ A)
    (hAtan : ∀ b, (A b).comp (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) q b) = 0)
    (hAsurj : ∀ b, Surjective (A b))
    {V K : Set E4} (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V) {P : E4 → E2}
    (hP : ContDiffOn ℝ ∞ P (U ∩ V))
    (hPA : ∀ b, q b ∈ V → P (q b) = 0 ∧ fderiv ℝ P (q b) = A b) :
    ∃ T : RelativeFramedTube q A P K, ∀ y : T.domain, (T.coordinates y).1 = r y := by
  obtain ⟨G, hG, hGzero, hGA⟩ :=
    exists_normalEquation_of_retraction hq.contMDiff hU hqU hr hrq hA hAtan
  obtain ⟨N, hN, hNzero, hNA, hNcollar⟩ := exists_relativeNormalEquation hU hqU hV hK hKV
    hG hGzero hGA hP hPA
  let W : TopologicalSpace.Opens E4 := ⟨U, hU⟩
  let qW (b : B) : W := ⟨q b, hqU (mem_range_self b)⟩
  have hqW : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ qW :=
    hq.codRestrict W (fun _ => hqU (mem_range_self _))
  have hNW : ContMDiff (𝓡 4) 𝓘(ℝ, E2) ∞ (N ∘ (Subtype.val : W → E4)) :=
    (contMDiffOn_iff_contDiffOn.mpr hN).comp_contMDiff contMDiff_subtypeVal
      (fun x => x.property)
  have hreg (b : B) : IsRegularPoint (𝓡 4) 𝓘(ℝ, E2) N (q b) :=
    isRegularPoint_iff_surjective_fderiv.mpr ((hNA b).symm ▸ hAsurj b)
  let := hq.isEmbedding.isInducing.pseudoMetrizableSpace
  obtain ⟨Φ, hsource, htarget, hΦ, -, hcore⟩ :=
    exists_framedTube_of_retraction hqW
      (hr.comp_contMDiff contMDiff_subtypeVal (fun x : W => x.property))
      (fun b => hrq b) hNW hNzero
      (fun b => IsRegularPoint.comp (f := N) (g := Subtype.val)
        (hreg b) (isRegularPoint_subtype_val (qW b)))
      (by simp)
  refine ⟨⟨W, hqU, N, hN, hNA, hNcollar, Φ, hsource, htarget,
    fun b => congrArg Subtype.val (hcore b), fun y => congrArg Prod.snd (hΦ y)⟩, ?_⟩
  exact fun y => congrArg Prod.fst (hΦ y)

variable [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ B] [Nonempty B] in
/-- Construct a tube with the exact prescribed normal framing and collar equation
in Euclidean ambient coordinates (F l.587–598). The hypotheses specify the
embedded sheet and its normal covectors. On a neighbourhood of the protected set,
the collar equation must induce those covectors and vanish along the sheet. The
collar equation only needs to be smooth where it is used near the sheet. -/
theorem exists_relativeFramedTube {q : B → E4}
    (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    {A : B → E4 →L[ℝ] E2}
    (hA : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E4 →L[ℝ] E2) ∞ A)
    (hAtan : ∀ b, (A b).comp (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) q b) = 0)
    (hAsurj : ∀ b, Surjective (A b))
    {O V K : Set E4} (hO : IsOpen O) (hqO : range q ⊆ O)
    (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V) {P : E4 → E2}
    (hP : ContDiffOn ℝ ∞ P (O ∩ V))
    (hPA : ∀ b, q b ∈ V → P (q b) = 0 ∧ fderiv ℝ P (q b) = A b) :
    Nonempty (RelativeFramedTube q A P K) := by
  have he := (SmoothEmbedding.ofIsSmoothEmbedding q hq).exists_contMDiffOn_retraction
    (O := O) hO
  simp only [SmoothEmbedding.coe_ofIsSmoothEmbedding] at he
  obtain ⟨U, hU, hqU, hUO, r, hr, hrq⟩ := he hqO
  obtain ⟨T, -⟩ := exists_relativeFramedTube_of_retraction hq hU hqU hr hrq
    hA hAtan hAsurj hV hK hKV (hP.mono (inter_subset_inter hUO subset_rfl)) hPA
  exact ⟨T⟩

variable [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ B] [Nonempty B] in
/-- Construct a smooth retraction matching a prescribed collar projection.
The interpolation takes place in the ambient vector space and is then retracted
to the source. Its domain can be shrunk around the entire sheet (F l.587–598). -/
private theorem exists_relativeRetraction {q : B → E4}
    (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    {O V K : Set E4} (hO : IsOpen O) (hqO : range q ⊆ O)
    (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V)
    {R : E4 → B} (hR : ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 2 → ℝ) ∞ R (O ∩ V))
    (hRq : ∀ b, q b ∈ V → R (q b) = b) :
    ∃ U : Set E4, IsOpen U ∧ range q ⊆ U ∧ U ⊆ O ∧
      ∃ r : E4 → B, ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 2 → ℝ) ∞ r U ∧
        LeftInverse r q ∧ r =ᶠ[𝓝ˢ K] R := by
  have he := (SmoothEmbedding.ofIsSmoothEmbedding q hq).exists_contMDiffOn_retraction
    (O := O) hO
  simp only [SmoothEmbedding.coe_ofIsSmoothEmbedding] at he
  obtain ⟨W, hW, hqW, hWO, r, hr, hrq⟩ := he hqO
  obtain ⟨χ, hχ₀, hχ₁, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓡 4) (n := ⊤) hV.isClosed_compl hK (Set.disjoint_left.mpr fun x hx hk => hx (hKV hk))
  let g : E4 → E4 := fun y => q (r y) + χ y • (q (R y) - q (r y))
  have hqr := hq.contMDiff.comp_contMDiffOn hr
  have hqR := hq.contMDiff.comp_contMDiffOn hR
  have hs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ g W := by
    intro x hx
    by_cases hxV : x ∈ V
    · have ha := hqr.contMDiffAt (hW.mem_nhds hx)
      have hb := hqR.contMDiffAt ((hO.inter hV).mem_nhds ⟨hWO hx, hxV⟩)
      exact (ha.add (χ.contMDiff.contMDiffAt.smul (hb.sub ha))).contMDiffWithinAt
    · have hEq : g =ᶠ[𝓝 x] q ∘ r :=
        (hχ₀.filter_mono (nhds_le_nhdsSet hxV)).mono fun y hy => by simp [g, hy]
      exact ((hqr.contMDiffAt (hW.mem_nhds hx)).congr_of_eventuallyEq hEq).contMDiffWithinAt
  have hg (b : B) : g (q b) = q b := by
    by_cases hb : q b ∈ V
    · simp [g, hrq b, hRq b hb]
    · simp [g, hrq b, hχ₀.self_of_nhdsSet (q b) hb]
  let U := W ∩ g ⁻¹' W
  have hU : IsOpen U := hs.continuousOn.isOpen_inter_preimage hW hW
  have hqU : range q ⊆ U := by
    rintro _ ⟨b, rfl⟩
    refine ⟨hqW (mem_range_self b), ?_⟩
    change g (q b) ∈ W
    rw [hg]
    exact hqW (mem_range_self b)
  refine ⟨U, hU, hqU, inter_subset_left.trans hWO, r ∘ g,
    hr.comp (hs.mono inter_subset_left) (fun _ hx => hx.2),
    fun b => by simpa only [comp_apply, hg] using hrq b, ?_⟩
  exact hχ₁.mono fun y hy => by simpa [g, hy] using hrq (R y)

variable [IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ B] [Nonempty B] in
/-- If a collar prescribes base coordinates as well as a normal equation, a
single constructed tube agrees with both components on an ambient neighbourhood
of the protected set, wherever its coordinates are defined (F l.587–598). -/
theorem exists_relativeFramedTube_with_projection {q : B → E4}
    (hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q)
    {A : B → E4 →L[ℝ] E2}
    (hA : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, E4 →L[ℝ] E2) ∞ A)
    (hAtan : ∀ b, (A b).comp (mvfderiv 𝓘(ℝ, Fin 2 → ℝ) q b) = 0)
    (hAsurj : ∀ b, Surjective (A b))
    {O V K : Set E4} (hO : IsOpen O) (hqO : range q ⊆ O)
    (hV : IsOpen V) (hK : IsClosed K) (hKV : K ⊆ V)
    {R : E4 → B} (hR : ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 2 → ℝ) ∞ R (O ∩ V))
    (hRq : ∀ b, q b ∈ V → R (q b) = b) {P : E4 → E2}
    (hP : ContDiffOn ℝ ∞ P (O ∩ V))
    (hPA : ∀ b, q b ∈ V → P (q b) = 0 ∧ fderiv ℝ P (q b) = A b) :
    ∃ T : RelativeFramedTube q A P K, ∀ᶠ y in 𝓝ˢ K, ∀ hy : y ∈ T.domain,
      T.coordinates ⟨y, hy⟩ = (R y, P y) := by
  obtain ⟨U, hU, hqU, hUO, r, hr, hrq, hR_eq⟩ :=
    exists_relativeRetraction hq hO hqO hV hK hKV hR hRq
  obtain ⟨T, hT⟩ := exists_relativeFramedTube_of_retraction hq hU hqU hr hrq hA
    hAtan hAsurj hV hK hKV (hP.mono (inter_subset_inter hUO subset_rfl)) hPA
  exact ⟨T, (hR_eq.and T.collar).mono fun y hy hyU =>
    Prod.ext ((hT ⟨y, hyU⟩).trans hy.1) ((T.normal_coordinate ⟨y, hyU⟩).trans hy.2)⟩

namespace RelativeFramedTube

variable {q : B → E4} {A : B → E4 →L[ℝ] E2} {P : E4 → E2} {K : Set E4}
  (T : RelativeFramedTube q A P K)

/-- The normal equation vanishes at the original embedded points (F l.596–598). -/
theorem normal_zero (b : B) : T.normal (q b) = 0 := by
  rw [← T.core b, ← T.normal_coordinate]
  simpa only [PartialDiffeomorph.coe_toPartialEquiv_symm] using
    congrArg Prod.snd (T.coordinates.right_inv (T.target_zero b))

/-- In the open tube the only zeros are on the original embedded sheet
(F l.596–598). -/
theorem normal_eq_zero_iff (y : T.domain) (hy : y ∈ T.coordinates.source) :
    T.normal y = 0 ↔ (y : E4) ∈ range q := by
  refine ⟨fun hz => ?_, fun ⟨b, hb⟩ => hb ▸ T.normal_zero b⟩
  have hp : T.coordinates y = ((T.coordinates y).1, (0 : E2)) :=
    Prod.ext rfl ((T.normal_coordinate y).trans hz)
  refine ⟨(T.coordinates y).1, ?_⟩
  rw [← T.core (T.coordinates y).1, ← hp]
  simpa only [PartialDiffeomorph.coe_toPartialEquiv_symm] using
    congrArg Subtype.val (T.coordinates.left_inv hy)

/-- Put the constructed normal equation on a closed carrier covered by the
embedded interior and the prescribed collars. Each collar is checked only
locally at the points it contributes (F l.590–598). -/
theorem isFramedSurface_of_interior {carrier hole : Set E4}
    (hclosed : IsClosed carrier) (hdisj : Disjoint carrier hole)
    (hinner : range q \ hole ⊆ carrier) (hA : ∀ b, Surjective (A b))
    (hprotected : ∀ x ∈ carrier \ range q,
      x ∈ K ∧ FramedAt (⟨carrier, P⟩ : SurfaceData E4) hole x) :
    IsFramedSurface (⟨carrier, T.normal⟩ : SurfaceData E4) hole := by
  let S : Set E4 := Subtype.val '' T.coordinates.source
  have hS : IsOpen S := T.domain.isOpen.isOpenMap_subtypeVal _ T.coordinates.open_source
  have hcover : range q ⊆ S := by
    rintro _ ⟨b, rfl⟩
    exact ⟨⟨q b, T.cover (mem_range_self b)⟩, T.source_zero b, rfl⟩
  refine isFramedSurface_of_framedAt fun x => ⟨hclosed.isOpen_compl.mem_nhds, ?_⟩
  intro hx
  by_cases hq : x ∈ range q
  · obtain ⟨b, rfl⟩ := hq
    refine ⟨Set.disjoint_left.mp hdisj hx, T.normal_zero b,
      isRegularPoint_iff.mp (isRegularPoint_iff_surjective_fderiv.mpr
        ((T.framing b).symm ▸ hA b)), ?_⟩
    have hnear : ∀ᶠ y in 𝓝 (q b), y ∈ S := hS.mem_nhds (hcover (mem_range_self b))
    refine hnear.mono fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨(T.smooth.contDiffAt (T.domain.isOpen.mem_nhds z.property)).contMDiffAt,
      fun he => or_iff_not_imp_right.mpr fun hh =>
        hinner ⟨(T.normal_eq_zero_iff z hz).mp he, hh⟩⟩
  · obtain ⟨hxK, hP⟩ := hprotected x ⟨hx, hq⟩
    have he := T.collar.filter_mono (nhds_le_nhdsSet hxK)
    have hEq : ∀ᶠ y in 𝓝 x,
        (y ∈ carrier ↔ y ∈ carrier) ∧ P y = T.normal y :=
      he.mono fun _ h => ⟨Iff.rfl, h.symm⟩
    exact (FramedAt.congr (T := ⟨carrier, T.normal⟩) hP hEq).valid hx

/-- Read the constructed normal equation as a labelled filling in the Euclidean
ball model (F l.582–598). The underlying radial carrier and prescribed exterior
are given geometrically. The supplied normal equation on the protected set
determines the input and end germs. -/
def toBallFilling {H : FramedLink → Type} {L : FramedLink}
    (n : ℕ) (chart : Fin n → E4 → E4) (link : Fin n → FramedLink) (label : ∀ i, H (link i))
    (hchart : ∀ i, IsBallChart stdOrientation (chart i))
    (hdisjoint : Pairwise (Function.onFun Disjoint fun i =>
      chart i '' Metric.closedBall 0 1))
    {carrier : Set E4} (hclosed : IsClosed carrier)
    (hmiss : Disjoint carrier (⋃ i, chart i '' Metric.ball 0 1))
    (hinner : range q \ ⋃ i, chart i '' Metric.ball 0 1 ⊆ carrier)
    (hA : ∀ b, Surjective (A b))
    (hprotected : ∀ x ∈ carrier \ range q, x ∈ K ∧
      FramedAt (⟨carrier, P⟩ : SurfaceData E4) (⋃ i, chart i '' Metric.ball 0 1) x)
    (hKchart : ∀ i, chart i '' Metric.sphere 0 1 ⊆ K)
    (hcollar : ∀ i, RadialCollar.IsRadialGerm
      (⟨carrier, P⟩ : SurfaceData E4) (chart i) (link i))
    (hend : ∀ᶠ x in cocompact E4, x ∈ K ∧ P x = L.f x ∧
      (x ∈ carrier ↔ x ∈ L.cone)) :
    BallFilling H L where
  n := n
  chart := chart
  link := link
  label := label
  surface := ⟨carrier, T.normal⟩
  isBallChart := hchart
  disjoint := hdisjoint
  isFramedSurface := T.isFramedSurface_of_interior hclosed hmiss hinner hA hprotected
  collar i := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro y hy
    have hp : T.normal =ᶠ[𝓝 (chart i y)] P :=
      T.collar.filter_mono (nhds_le_nhdsSet (hKchart i ⟨y, hy, rfl⟩))
    obtain ⟨V, _, hV, _, hv⟩ := hchart i
    have hc := (hv y (hV (Metric.sphere_subset_closedBall hy))).1.contMDiffAt.continuousAt
    exact ((hc.tendsto.eventually hp).and
      (eventually_nhdsSet_iff_forall.mp (hcollar i) y hy)).mono fun z hz =>
        ⟨hz.1.trans hz.2.1, hz.2.2⟩
  end_eq := hend.mono fun x hx => ⟨(T.collar.self_of_nhdsSet hx.1).trans hx.2.1, hx.2.2⟩

end RelativeFramedTube

/-- Tubular coordinates through the entire continued sheet, including the cut
boundary. Their normal coordinate is exactly the original defining equation,
so the prescribed collar germ survives this second application of the tubular
construction (F l.587–598). -/
theorem RegularContinuation.exists_framedCoordinates
    {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    [T2Space W] [SecondCountableTopology W] [TopologicalSpace.PseudoMetrizableSpace W]
    {S : SurfaceData W} {hole : Set W} (C : RegularContinuation S hole)
    [Nonempty C.sheet.carrier] :
    letI := C.chartedSpace
    ∃ U : TopologicalSpace.Opens C.domain,
      ∃ Φ : PartialDiffeomorph (𝓡 4) ((𝓘(ℝ, Fin 2 → ℝ)).prod 𝓘(ℝ, E2))
        U (C.sheet.carrier × E2) ∞,
      (∀ x, (x, (0 : E2)) ∈ Φ.target) ∧
      (∀ p ∈ Φ.target, S.f ((Φ.symm p : C.domain) : W) = p.2) ∧
      ∀ x, ((Φ.symm (x, 0) : C.domain) : W) = (x : W) := by
  let := C.chartedSpace
  let := C.isManifold
  let q (x : C.sheet.carrier) : C.domain := ⟨x, x.property.1⟩
  have hq : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) (𝓡 4) ∞ q :=
    C.isSmoothEmbedding.codRestrict C.domain (fun x => x.property.1)
  have hN : ContMDiff (𝓡 4) 𝓘(ℝ, E2) ∞ (S.f ∘ (Subtype.val : C.domain → W)) :=
    fun x => contMDiffAt_subtype_iff.mpr (C.smooth x)
  obtain ⟨U, -, Φ, -, hTarget, hNormal, hCore⟩ := exists_framedTube hq hN
    (fun x => x.property.2) (fun x => IsRegularPoint.comp (f := S.f) (g := Subtype.val)
      (C.regular (q x)) (isRegularPoint_subtype_val (q x))) (by simp)
  exact ⟨U, Φ, hTarget, hNormal, fun x => congrArg Subtype.val (hCore x)⟩

end ExoticS4.Movie
