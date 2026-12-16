/-
Supported parametrized extension for the genuine inputs of F l.385–398.
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ManifoldFamily
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Parametric
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
public import TauCeti.Geometry.Manifold.SmoothIsotopy.Velocity.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete

/-!
# Supported extension of jointly smooth input motions

The ambient velocity extension is applied to the parameter-preserving track.
Projecting its velocity to the spatial tangent bundle before integrating
makes the resulting diffeomorphisms preserve the parameter. A cutoff in the
spatial manifold keeps the outer boundary and the retained cut collars fixed.
-/

@[expose] public noncomputable section

open Set Filter Function Manifold TauCeti
open scoped ContDiff Manifold Topology TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular

variable {E F G H J K P M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [CompleteSpace G]
  [TopologicalSpace H] [TopologicalSpace J] [TopologicalSpace K]
  {IP : ModelWithCorners ℝ E H} {IM : ModelWithCorners ℝ F J} {IN : ModelWithCorners ℝ G K}
  [TopologicalSpace P] [ChartedSpace H P] [T2Space P] [SigmaCompactSpace P]
  [TopologicalSpace M] [ChartedSpace J M]
  [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [SigmaCompactSpace N]
  [IP.Boundaryless] [IM.Boundaryless] [IN.Boundaryless]
  [IsManifold IP ∞ P] [IsManifold IM ∞ M] [IsManifold IN ∞ N]

omit [T2Space P] [SigmaCompactSpace P] [T2Space N] [SigmaCompactSpace N] in
/-- F l.391–398. A smooth family of equal-dimensional input charts gives a smooth
embedding of the parameter-preserving track. The inverse function theorem supplies
the embedding topology across parameters. -/
theorem isSmoothEmbedding_inputTrack [FiniteDimensional ℝ F]
    {g : P × M → N} (hg : ContMDiff (IP.prod IM) IN ∞ g)
    (hslice : ∀ p, IsSmoothEmbedding IM IN ∞ (fun x => g (p, x)))
    (hdim : Module.finrank ℝ F = Module.finrank ℝ G) :
    IsSmoothEmbedding (IP.prod IM) (IP.prod IN) ∞ (fun z => (z.1, g z)) := by
  let T : P × M → P × N := fun z => (z.1, g z)
  have hi : IsImmersion (IP.prod IM) (IP.prod IN) ∞ T :=
    isImmersion_iff_forall_isImmersionAt.mpr fun z => hg.isImmersionAt_fst_prod (by simp)
      (((hslice z.1).isImmersion.isImmersionAt z.2).isDiffImmersionAt (by simp))
  have hT : IsLocalDiffeomorph (IP.prod IM) (IP.prod IN) ∞ T :=
    hi.isLocalDiffeomorph (by simp [Module.finrank_prod, hdim]) (by simp)
  have hinjective : Injective T := by
    rintro ⟨p, x⟩ ⟨q, y⟩ h
    obtain rfl : p = q := congrArg Prod.fst h
    exact Prod.ext rfl ((hslice p).isEmbedding.injective (congrArg Prod.snd h))
  exact ⟨hi, (Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hi.contMDiff.continuous, hinjective, hT.isOpenMap⟩).isEmbedding⟩

/-- F l.391–398. Extend a jointly smooth motion on compact parameters and a compact part of
a boundaryless source. Apply this to closed balls enlarged into their specified open input
charts. The diffeomorphisms and their inverses vary jointly smoothly, agree in actual time on
the enlarged balls, and fix the complement of a single compact subset of the allowed open
region. The input track keeps the parameter as its first coordinate. -/
theorem exists_supportedParametrizedInputMotion [FiniteDimensional ℝ F]
    {g : ℝ → P → M → N}
    (hg : ContMDiff (𝓘(ℝ).prod (IP.prod IM)) IN ∞ fun z : ℝ × (P × M) =>
      g z.1 z.2.1 z.2.2)
    (hslice : ∀ t p, IsSmoothEmbedding IM IN ∞ (g t p))
    (hdim : Module.finrank ℝ F = Module.finrank ℝ G)
    {Q : Set P} {A : Set M} (hQ : IsCompact Q) (hA : IsCompact A)
    {a b : ℝ} (hab : a ≤ b)
    (ha : ∀ t ≤ a, ∀ p ∈ Q, ∀ x ∈ A, g t p x = g a p x)
    (hb : ∀ t, b ≤ t → ∀ p ∈ Q, ∀ x ∈ A, g t p x = g b p x)
    {U : Set N} (hU : IsOpen U) (hclear : ∀ t, ∀ p ∈ Q, ∀ x ∈ A, g t p x ∈ U) :
    ∃ (Φ : P → ℝ → N ≃ₘ⟮IN, IN⟯ N) (L : Set N), IsCompact L ∧ L ⊆ U ∧
      (ContMDiff (IP.prod (𝓘(ℝ).prod IN)) IN ∞
        fun z : P × ℝ × N => Φ z.1 z.2.1 z.2.2) ∧
      (ContMDiff (IP.prod (𝓘(ℝ).prod IN)) IN ∞
        fun z : P × ℝ × N => (Φ z.1 z.2.1).symm z.2.2) ∧
      (Continuous fun z : P × ℝ => (Φ z.1 z.2).toContMDiffMap) ∧
      (Continuous fun z : P × ℝ => (Φ z.1 z.2).symm.toContMDiffMap) ∧
      (∀ p y, Φ p a y = y) ∧
      (∀ p t, ∀ y ∉ L, Φ p t y = y) ∧
      ∀ p ∈ Q, ∀ t, ∀ x ∈ A, Φ p t (g a p x) = g t p x := by
  let track : ℝ × (P × M) → P × N := fun z => (z.2.1, g z.1 z.2.1 z.2.2)
  have htrack : ContMDiff (𝓘(ℝ).prod (IP.prod IM)) (IP.prod IN) ∞ track :=
    (contMDiff_fst.comp contMDiff_snd).prodMk hg
  have hemb (t : ℝ) : IsSmoothEmbedding (IP.prod IM) (IP.prod IN) ∞
      (fun z : P × M => track (t, z)) :=
    isSmoothEmbedding_inputTrack
      (hg.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)) (hslice t) hdim
  obtain ⟨Y, -, -, -, hY, hvel⟩ :=
    exists_ambientVelocityField (m := ⊤) htrack hemb (hQ.prod hA)
      (fun t ht z hz => Prod.ext rfl (ha t ht z.1 hz.1 z.2 hz.2))
      (fun t ht z hz => Prod.ext rfl (hb t ht z.1 hz.1 z.2 hz.2)) (by simp)
  let T : Set N := (fun z : ℝ × (P × M) => g z.1 z.2.1 z.2.2) ''
    (Icc a b ×ˢ (Q ×ˢ A))
  have hT : IsCompact T := (isCompact_Icc.prod (hQ.prod hA)).image hg.continuous
  have hTU : T ⊆ U := by
    rintro _ ⟨⟨t, p, x⟩, ⟨_, hp, hx⟩, rfl⟩
    exact hclear t p hp x hx
  obtain ⟨ρ, hρ, hρone, hρcompact, hρU, -⟩ :=
    hT.exists_contMDiff_one_nhds_tsupport_subset IN hU hTU
  let X : P → ℝ → (y : N) → TangentSpace IN y :=
    fun p t y => ρ y • (Y t (p, y)).2
  have hYsp : ContMDiff (IP.prod (𝓘(ℝ).prod IN)) IN.tangent ∞
      (fun z : P × ℝ × N =>
        (⟨z.2.2, (Y z.2.1 (z.1, z.2.2)).2⟩ : TangentBundle IN N)) :=
    contMDiff_snd.comp
      (contMDiff_equivTangentBundleProd.comp (hY.comp
        ((contMDiff_fst.comp contMDiff_snd).prodMk
          (contMDiff_fst.prodMk (contMDiff_snd.comp contMDiff_snd)))))
  have hX : ContMDiff (IP.prod (𝓘(ℝ).prod IN)) IN.tangent ∞
      (fun z : P × ℝ × N => (⟨z.2.2, X z.1 z.2.1 z.2.2⟩ : TangentBundle IN N)) :=
    (hρ.comp (contMDiff_snd.comp contMDiff_snd)).smul_totalSpace hYsp
  have hout (p : P) (t : ℝ) (y : N) (hy : y ∉ tsupport ρ) : X p t y = 0 := by
    change ρ y • ((Y t (p, y)).2 : TangentSpace IN y) = 0
    simp [image_eq_zero_of_notMem_tsupport hy]
  have hpath (p : P) (hp : p ∈ Q) (t : ℝ) (x : M) (hx : x ∈ A) :
      HasMFDerivAt 𝓘(ℝ) IN (fun s => g s p x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X p t (g t p x))) := by
    have hmem : g t p x ∈ T := by
      rcases le_total t a with ht | ht
      · exact ⟨(a, p, x), ⟨⟨le_rfl, hab⟩, hp, hx⟩, (ha t ht p hp x hx).symm⟩
      rcases le_total b t with ht' | ht'
      · exact ⟨(b, p, x), ⟨⟨hab, le_rfl⟩, hp, hx⟩, (hb t ht' p hp x hx).symm⟩
      · exact ⟨(t, p, x), ⟨⟨ht, ht'⟩, hp, hx⟩, rfl⟩
    have hv := hvel t (p, x) ⟨hp, hx⟩
    have hs := (hasMFDerivAt_snd (track (t, (p, x)))).comp t hv
    rw [show X p t (g t p x) = (Y t (p, g t p x)).2 by
      change ρ (g t p x) • ((Y t (p, g t p x)).2 : TangentSpace IN (g t p x)) = _
      rw [hρone.self_of_nhdsSet _ hmem, one_smul]]
    refine hs.congr_mfderiv ?_
    exact ContinuousLinearMap.ext fun _ => rfl
  have hXp (p : P) : ContMDiff (𝓘(ℝ).prod IN) IN.tangent ∞
      (fun z : ℝ × N => (⟨z.2, X p z.1 z.2⟩ : TangentBundle IN N)) :=
    hX.comp (contMDiff_const.prodMk contMDiff_id)
  have hXone (p : P) := (hXp p).of_le (m := 1) (by simp)
  have hcomplete (p : P) :=
    isCompleteVectorField_timeDependentSuspensionField (hXone p) hρcompact.isCompact (hout p)
  have hflow : ContMDiff (IP.prod ((𝓘(ℝ).prod 𝓘(ℝ)).prod IN)) IN ∞
      (fun z : P × (ℝ × ℝ) × N =>
        timeDependentFlowOf (X z.1) z.2.1.1 z.2.1.2 z.2.2) := by
    rintro ⟨p, ⟨s, t⟩, y⟩
    exact contMDiffAt_timeDependentFlowOf_param (by simp) hX
      (mem_timeDependentFlowDomain.mpr ((hcomplete p).mem_flowDomain _ _))
  let Φ (p : P) (t : ℝ) := timeDependentFlowDiffeomorph (hcomplete p) (by simp) (hXp p) a t
  have hforward : ContMDiff (IP.prod (𝓘(ℝ).prod IN)) IN ∞
      (fun z : P × ℝ × N => Φ z.1 z.2.1 z.2.2) := by
    simpa only [Φ, timeDependentFlowDiffeomorph_apply, comp_def] using
      hflow.comp (contMDiff_fst.prodMk
        (((contMDiff_const (c := a)).prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
          (contMDiff_snd.comp contMDiff_snd)))
  have hinverse : ContMDiff (IP.prod (𝓘(ℝ).prod IN)) IN ∞
      (fun z : P × ℝ × N => (Φ z.1 z.2.1).symm z.2.2) := by
    simpa only [Φ, timeDependentFlowDiffeomorph_symm_apply, comp_def] using
      hflow.comp (contMDiff_fst.prodMk
        (((contMDiff_fst.comp contMDiff_snd).prodMk (contMDiff_const (c := a))).prodMk
          (contMDiff_snd.comp contMDiff_snd)))
  have hassoc : ContMDiff ((IP.prod 𝓘(ℝ)).prod IN) (IP.prod (𝓘(ℝ).prod IN)) ∞
      (fun z : (P × ℝ) × N => (z.1.1, z.1.2, z.2)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨Φ, tsupport ρ, hρcompact.isCompact, hρU, hforward, hinverse, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hforward.comp hassoc).continuous_manifoldWeakWhitney
  · exact (hinverse.comp hassoc).continuous_manifoldWeakWhitney
  · exact fun p y => (timeDependentFlowDiffeomorph_apply _ _ _ _ _ _).trans
      (timeDependentFlowOf_self (X p) a y)
  · intro p t y hy
    simpa only [Φ, timeDependentFlowDiffeomorph_apply] using
      timeDependentFlowOf_eq_self_of_forall_eq_zero (hXone p) (fun s => hout p s y hy) a t
  · intro p hp t x hx
    simpa only [Φ, timeDependentFlowDiffeomorph_apply] using
      timeDependentFlowOf_eq_of_forall_hasMFDerivAt (hXone p) (fun s => hpath p hp s x hx) a t

end ExoticS4.Annular
