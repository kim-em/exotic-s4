module

public import ExoticS4.Lib.Movie.RelativeReidemeisterOne
import ExoticS4.Lib.Movie.RelativeProjectionHeights

/-! # Distinct branch and Morse heights on a spherical cobordism -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function TauCeti
open scoped ContDiff Manifold Topology

local notation "E" => FlagSourcePlane
local notation "V" => FlagAmbientSpace
local notation "W" => FlagProjectionSpace
local notation "I" => 𝓘(ℝ, FlagSourcePlane)
local notation "J" => 𝓘(ℝ, FlagAmbientSpace)
local notation "Q" => 𝓘(ℝ, FlagProjectionSpace)
local notation "AllRadii" => (⊤ : TopologicalSpace.Opens ℝ)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem mem_bufferedBand {a b l r h h₀ : ℝ}
    (hx : h ∈ Icc a b) (hSmall : |h - h₀| < min (a - l) (r - b)) : h₀ ∈ Icc l r := by
  have ⟨hlo, hhi⟩ := abs_lt.mp hSmall
  exact ⟨by linarith [hx.1, hhi.trans_le (min_le_left (a - l) (r - b))],
    by linarith [hx.2, min_le_right (a - l) (r - b)]⟩

private theorem isMorseOn_of_same_critical_germs
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {f g : M → ℝ} {A : Set M} (hf : IsMorseOn I f A) (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (heq : criticalPoints I g ∩ A = criticalPoints I f ∩ A)
    (hGerm : ∀ x ∈ criticalPoints I f ∩ A, g =ᶠ[𝓝 x] f) : IsMorseOn I g A := by
  refine isMorseOn_iff_criticalPoints.mpr ⟨hg.contMDiffOn, ?_⟩
  intro x hx hcrit
  have hp : x ∈ criticalPoints I f ∩ A := heq ▸ ⟨hcrit, hx⟩
  exact (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints hx hp.1)
    |>.congr_of_eventuallyEq (hGerm x hp).symm

namespace SphericalCobordism

open SmoothSphericalCrossings

/-- A supported perturbation of the actual spherical cobordism separates
all projection branch heights on any prescribed closed interior band from
one another and from the Morse heights. Both ordered collar equations and the
isolated Morse fibers are preserved. The continued source contains the full
preimage of the shell (F l.587–605, 1272–1283). -/
theorem exists_projectedShell_with_distinct_branch_heights {source target : FramedLink}
    (S : SphericalCobordism source target) (p : LinkPole source) (q : LinkPole target) :
    ∃ (c₀ c₁ : ℝ) (A : PolePlacement AllRadii)
      (C₀ C₁ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3)
      (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E M)
      (_ : IsManifold I ∞ M) (F : FlagFamily M),
      1 / 2 < c₀ ∧ c₀ < c₁ ∧ c₁ < 1 ∧
      ∀ a b : ℝ, c₀ < a → a ≤ b → b < c₁ →
        ∃ (Φ : Diffeotopy J ∞ V) (K : Set V), IsCompact K ∧
          (∀ z ∈ K, z.1.2.2 ∈ Ioo c₀ c₁) ∧ (∀ t z, z ∉ K → Φ (t, z) = z) ∧
          let T := (S.projectedFlagShell A p.point).map Φ.final.toEquiv
          let g := Φ.final ∘ F.embed 0
          let H := fun x => (g x).1.2.2
          let P := criticalPoints I H ∩ F.core
          let B := {x ∈ F.core ∩ H ⁻¹' Icc a b | ¬ Injective (mfderiv I Q (fun y => (g y).1) x)}
          g '' F.core = T.carrier ∧ H ⁻¹' Icc (1 / 2 : ℝ) 1 ⊆ F.core ∧
          IsMorseOn I H F.core ∧ P.Finite ∧ B.Finite ∧ InjOn H P ∧ InjOn H B ∧
          Disjoint (H '' P) (H '' B) ∧
          (∀ x ∈ P, IsLocalDiffeomorphAt I I ∞ (fun y => ((g y).1.1, (g y).1.2.1)) x) ∧
          (∀ x ∈ P, ∀ y ∈ F.core, (g y).1 = (g x).1 → y = x) ∧
          (∀ (r : AllRadii), (r : ℝ) ∈ Icc (1 / 2 : ℝ) c₀ → ∀ y,
            let z := sphericalFlagCoordinates (r, C₀ y)
            (z ∈ T.carrier ↔ y ∈ range (point source p)) ∧ T.f z = normalEquation source p y) ∧
          (∀ (r : AllRadii), (r : ℝ) ∈ Icc c₁ 1 → ∀ y,
            let z := sphericalFlagCoordinates (r, C₁ y)
            (z ∈ T.carrier ↔ y ∈ range (point target q)) ∧ T.f z = normalEquation target q y) ∧
          (∀ x ∈ F.core ∩ H ⁻¹' Icc a b,
            (x, x) ∈ closure {z : M × M | z.1 ≠ z.2 ∧ (g z.1).1 = (g z.2).1} ↔ x ∈ B) ∧
          ∀ x ∈ B,
            IsLocalDiffeomorphAt I I ∞ (fun y => ((g y).1.2.2, (g y).2)) x ∧
            projectionDepthDerivative g x = 0 ∧
            IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative g) x := by
  obtain ⟨c₀, c₁, A, C₀, C₁, M, tM, cM, iM, F, hlo, hmid, hhi, hBand⟩ :=
    S.exists_projectedShell_with_transverse_branches p q
  let := tM
  let := cM
  let := iM
  refine ⟨c₀, c₁, A, C₀, C₁, M, tM, cM, iM, F, hlo, hmid, hhi, ?_⟩
  intro a b ha hab hb
  obtain ⟨l, hlc, hla⟩ := exists_between ha
  obtain ⟨r, hbr, hrc⟩ := exists_between hb
  obtain ⟨Φ₀, K₀, hK₀, hK₀U, hFix₀, hImage, hMorse, hP, hPInj, hPlanar,
    hFiber, hLeft, hRight, _, hSat, hB, hBranch⟩ := hBand l r hlc hrc
  let e := Φ₀.final ∘ F.embed 0
  let H₀ := fun x => (e x).1.2.2
  let P := criticalPoints I H₀ ∩ F.core
  let C := F.core ∩ H₀ ⁻¹' Icc l r
  let π := ContinuousLinearMap.fst ℝ W ℝ
  let B := {x ∈ C | ¬ Injective (mfderiv I Q (π ∘ e) x)}
  let D := (π ∘ e) '' P
  let U : Set V := {z | z.1.2.2 ∈ Ioo c₀ c₁} \ π ⁻¹' D
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_fst.snd.snd).sdiff
    ((hP.image _).isClosed.preimage π.continuous)
  have hs : ContMDiff I J ∞ (F.embed 0) :=
    F.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have he : Manifold.IsSmoothEmbedding I J ∞ e :=
    Φ₀.final.isSmoothEmbedding_comp (by simp)
      ⟨hs.isImmersion_of_injective_mfderiv (by simp) (F.immersion 0), F.embedding 0⟩
  let := he.isEmbedding.t2Space
  have hC : IsCompact C := F.compact_core.inter_right
    (isClosed_Icc.preimage he.isEmbedding.continuous.fst.snd.snd)
  have hPU (x : M) (hx : x ∈ P) : e x ∉ U := fun h => h.2 (mem_image_of_mem (π ∘ e) hx)
  have hImm (x : M) (hx : x ∈ P) : Injective (mfderiv I Q (π ∘ e) x) :=
    injective_projection_mfderiv_of_planar_localDiffeomorph he.contMDiff (hPlanar x hx)
  have hBU (x : M) (hx : x ∈ C) (hrank : ¬ Injective (mfderiv I Q (π ∘ e) x)) :
      e x ∈ U := by
    refine ⟨⟨hlc.trans_le hx.2.1, hx.2.2.trans_lt hrc⟩, ?_⟩
    rintro ⟨y, hy, hey⟩
    exact hrank (hImm x ((hFiber y hy x hx.1 hey.symm).symm ▸ hy))
  let ε := min (a - l) (r - b)
  have hε : 0 < ε := lt_min (sub_pos.mpr hla) (sub_pos.mpr hbr)
  obtain ⟨Ψ, K₁, hK₁, hK₁U, hFix₁, hSmall, hCrit, hBs, hBInj, hCuts, hTranslate⟩ :=
    exists_relativeDistinctBranchHeights he F.compact_core hC hU hPU hB hBU
      (hP.image H₀) hε
  let Φ := Φ₀.trans Ψ
  let g := Φ.final ∘ F.embed 0
  let H := fun x => (g x).1.2.2
  let B' := {x ∈ F.core ∩ H ⁻¹' Icc a b | ¬ Injective (mfderiv I Q (π ∘ g) x)}
  let T₀ := S.projectedFlagShell A p.point
  have hΦ : Φ.final = Φ₀.final.trans Ψ.final := Diffeotopy.final_trans _ _
  have hg : g = Ψ.final ∘ e := by
    change Φ.final ∘ F.embed 0 = _
    rw [hΦ, Diffeomorph.coe_trans]
    rfl
  have hFix (z : V) (hz : z ∉ U) : Ψ.final z = z :=
    (Diffeotopy.final_apply Ψ z).trans (hFix₁ 1 z fun hk => hz (hK₁U hk))
  have hFixInv (z : V) (hz : z ∉ U) : Ψ.final.symm z = z :=
    Ψ.final.symm_apply_eq.mpr (hFix z hz).symm
  have hFixedGerm (x : M) (hx : x ∈ P) : g =ᶠ[𝓝 x] e := by
    rw [hg]
    exact (hK₁.isClosed.isOpen_compl.preimage he.isEmbedding.continuous).eventually_mem
      (show e x ∉ K₁ from fun hk => hPU x hx (hK₁U hk)) |>.mono fun y hy =>
        (Diffeotopy.final_apply Ψ (e y)).trans (hFix₁ 1 _ hy)
  have hHeightEq : EqOn H H₀ P := fun x hx =>
    congrArg (fun z : V => z.1.2.2) (hFixedGerm x hx).eq_of_nhds
  have hP' : criticalPoints I H ∩ F.core = P := by
    change criticalPoints I (fun x => (g x).1.2.2) ∩ F.core = P
    rw [hg]
    exact hCrit
  have hInC : F.core ∩ H ⁻¹' Icc a b ⊆ C := by
    intro x hx
    refine ⟨hx.1, mem_bufferedBand (show H x ∈ Icc a b from hx.2) ?_⟩
    change |(g x).1.2.2 - (e x).1.2.2| < ε
    rw [hg]
    exact hSmall (e x)
  have hB' : B' ⊆ B := by
    intro x hx
    have hEq : {x ∈ C | ¬ Injective (mfderiv I Q (fun y => ((Ψ.final ∘ e) y).1) x)} = B := hBs
    rw [← hEq]
    have hRank := hx.2
    change ¬ Injective (mfderiv I Q (fun y => (g y).1) x) at hRank
    rw [hg] at hRank
    exact ⟨hInC hx.1, hRank⟩
  have hCut (x : M) (hx : x ∈ B') : H x ∉ H₀ '' P := by
    rw [show H x = (g x).1.2.2 from rfl, hg]
    exact hCuts x (hB' hx)
  have hInjB : InjOn H B' := by
    change InjOn (fun x => (g x).1.2.2) B'
    rw [hg]
    exact hBInj.mono hB'
  have hSep : Disjoint (H '' P) (H '' B') := by
    apply disjoint_left.mpr
    rintro t ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
    exact hCut y hy ⟨x, hx, (hHeightEq hx).symm.trans heq.symm⟩
  have hSat' : H ⁻¹' Icc (1 / 2 : ℝ) 1 ⊆ F.core := by
    intro x hx
    apply hSat
    by_contra hout
    have hz : e x ∉ U := fun hz => hout ⟨hlo.le.trans hz.1.1.le, hz.1.2.le.trans hhi.le⟩
    have hEq : H x = H₀ x := by
      change (g x).1.2.2 = (e x).1.2.2
      rw [hg]
      exact congrArg (fun z : V => z.1.2.2) (hFix _ hz)
    exact hout (show H₀ x ∈ Icc (1 / 2 : ℝ) 1 from hEq ▸ hx)
  have hResolved (x : M) (hx : x ∈ B') :
      IsLocalDiffeomorphAt I I ∞ (fun y => ((g y).1.2.2, (g y).2)) x ∧
      projectionDepthDerivative g x = 0 ∧
      IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative g) x := by
    obtain ⟨v, hv⟩ := hTranslate x (hB' hx)
    obtain ⟨hcoord, hzero, hreg⟩ := hBranch x (hB' hx)
    have hLocal : g =ᶠ[𝓝 x] fun y => e y + (((0, (0, v)), 0) : V) := hg.symm ▸ hv
    exact projectionBranch_translateHeight hLocal hcoord hzero hreg
  have hFinal (z : V) (hz : z ∉ U) : Φ.final.symm z = Φ₀.final.symm z := by
    rw [hΦ, Diffeomorph.symm_trans', Diffeomorph.coe_trans]
    exact congrArg Φ₀.final.symm (hFixInv z hz)
  refine ⟨Φ, K₀ ∪ K₁, hK₀.union hK₁,
    union_subset (fun z hz => hK₀U z hz) (hK₁U.trans sdiff_subset),
    ?_, ?_, hSat', ?_, hP' ▸ hP, hB.subset hB', hP' ▸ hPInj.congr hHeightEq.symm,
    hInjB, hP' ▸ hSep, ?_, ?_, ?_, ?_, ?_, hResolved⟩
  · intro t z hz
    rw [Diffeotopy.trans_apply, hFix₀ t z (fun h => hz (Or.inl h))]
    exact hFix₁ t z (fun h => hz (Or.inr h))
  · change g '' F.core = Φ.final '' T₀.carrier
    rw [hg, image_comp, hImage]
    change Ψ.final '' (Φ₀.final '' T₀.carrier) = Φ.final '' T₀.carrier
    rw [hΦ, Diffeomorph.coe_trans, image_comp]
  · have hHeightSmooth : ContDiff ℝ ∞ (fun z : V => z.1.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_fst)
    exact isMorseOn_of_same_critical_germs hMorse
      (hHeightSmooth.contMDiff.comp (Φ.final.contMDiff.comp hs)) hP' fun x hx =>
        (hFixedGerm x hx).mono fun _ h => congrArg (fun z : V => z.1.2.2) h
  · intro x hx
    have hxP : x ∈ P := hP' ▸ hx
    exact (hPlanar x hxP).congr_of_eventuallyEq
      ((hFixedGerm x hxP).mono fun _ h => congrArg (fun z : V => (z.1.1, z.1.2.1)) h)
  · intro x hx y hy hxy
    have hxP : x ∈ P := hP' ▸ hx
    have hgx := (hFixedGerm x hxP).eq_of_nhds
    change (g y).1 = (g x).1 at hxy
    have hyout : g y ∉ U := fun hyU => hyU.2 (show (g y).1 ∈ D by
      rw [hxy, hgx]
      exact mem_image_of_mem (π ∘ e) hxP)
    have hgy : g y = e y := (hFixInv (g y) hyout).symm.trans
      ((congrArg Ψ.final.symm (congrFun hg y)).trans (Ψ.final.symm_apply_apply _))
    rw [hgx, hgy] at hxy
    exact hFiber x hxP y hy hxy
  · intro s hs y
    let z := sphericalFlagCoordinates (s, C₀ y)
    have hz := hFinal z (fun h => (not_lt_of_ge hs.2) h.1.1)
    have h := hLeft s hs y
    simp only [SurfaceData.mem_map_carrier, SurfaceData.map_f] at h ⊢
    change (Φ.final.symm z ∈ T₀.carrier ↔ _) ∧ T₀.f (Φ.final.symm z) = _
    rwa [hz]
  · intro s hs y
    let z := sphericalFlagCoordinates (s, C₁ y)
    have hz := hFinal z (fun h => (not_lt_of_ge hs.1) h.1.2)
    have h := hRight s hs y
    simp only [SurfaceData.mem_map_carrier, SurfaceData.map_f] at h ⊢
    change (Φ.final.symm z ∈ T₀.carrier ↔ _) ∧ T₀.f (Φ.final.symm z) = _
    rwa [hz]
  · intro x hx
    have hgSmooth : ContMDiff I J ∞ g := Φ.final.contMDiff.comp hs
    change (x, x) ∈ closure {z : M × M | z.1 ≠ z.2 ∧ (g z.1).1 = (g z.2).1} ↔ x ∈ B'
    refine ⟨fun h => ⟨hx, fun hRank => notMem_closure_projectionDouble_points
      (π.contDiff.contMDiff.comp hgSmooth) hRank h⟩, ?_⟩
    intro hxB
    obtain ⟨hcoord, hzero, hreg⟩ := hResolved x hxB
    exact projectionBranch_mem_closure_double_points hgSmooth hcoord hzero hreg

/-- On every prescribed compact middle band, the relative spherical projection
has distinct Morse and branch heights, the original ordered collar equations,
and a regular movie height on each local branch double curve in squared
separation (F l.587–605, 1272–1283). -/
theorem exists_projectedShell_with_reidemeister_one_heights {source target : FramedLink}
    (S : SphericalCobordism source target) (p : LinkPole source) (q : LinkPole target) :
    ∃ (c₀ c₁ : ℝ) (A : PolePlacement AllRadii)
      (C₀ C₁ : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3)
      (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E M)
      (_ : IsManifold I ∞ M) (F : FlagFamily M),
      1 / 2 < c₀ ∧ c₀ < c₁ ∧ c₁ < 1 ∧
      ∀ a b : ℝ, c₀ < a → a ≤ b → b < c₁ →
        ∃ (Φ : Diffeotopy J ∞ V) (K : Set V), IsCompact K ∧
          (∀ z ∈ K, z.1.2.2 ∈ Ioo c₀ c₁) ∧ (∀ t z, z ∉ K → Φ (t, z) = z) ∧
          let T := (S.projectedFlagShell A p.point).map Φ.final.toEquiv
          let g := Φ.final ∘ F.embed 0
          let H := fun x => (g x).1.2.2
          let P := criticalPoints I H ∩ F.core
          let B := {x ∈ F.core ∩ H ⁻¹' Icc a b | ¬ Injective (mfderiv I Q (fun y => (g y).1) x)}
          g '' F.core = T.carrier ∧ H ⁻¹' Icc (1 / 2 : ℝ) 1 ⊆ F.core ∧
          IsMorseOn I H F.core ∧ P.Finite ∧ B.Finite ∧ InjOn H P ∧ InjOn H B ∧
          Disjoint (H '' P) (H '' B) ∧
          (∀ x ∈ P, IsLocalDiffeomorphAt I I ∞ (fun y => ((g y).1.1, (g y).1.2.1)) x) ∧
          (∀ x ∈ P, ∀ y ∈ F.core, (g y).1 = (g x).1 → y = x) ∧
          (∀ (r : AllRadii), (r : ℝ) ∈ Icc (1 / 2 : ℝ) c₀ → ∀ y,
            let z := sphericalFlagCoordinates (r, C₀ y)
            (z ∈ T.carrier ↔ y ∈ range (point source p)) ∧ T.f z = normalEquation source p y) ∧
          (∀ (r : AllRadii), (r : ℝ) ∈ Icc c₁ 1 → ∀ y,
            let z := sphericalFlagCoordinates (r, C₁ y)
            (z ∈ T.carrier ↔ y ∈ range (point target q)) ∧ T.f z = normalEquation target q y) ∧
          (∀ x ∈ F.core ∩ H ⁻¹' Icc a b,
            (x, x) ∈ closure {z : M × M | z.1 ≠ z.2 ∧ (g z.1).1 = (g z.2).1} ↔ x ∈ B) ∧
          ∀ x ∈ B,
            IsLocalDiffeomorphAt I I ∞ (fun y => ((g y).1.2.2, (g y).2)) x ∧
            projectionDepthDerivative g x = 0 ∧
            IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative g) x ∧
            HasReidemeisterOneHeight g x := by
  obtain ⟨c₀, c₁, A, C₀, C₁, M, tM, cM, iM, F, hlo, hmid, hhi, hBand⟩ :=
    S.exists_projectedShell_with_distinct_branch_heights p q
  let := tM
  let := cM
  let := iM
  refine ⟨c₀, c₁, A, C₀, C₁, M, tM, cM, iM, F, hlo, hmid, hhi, ?_⟩
  intro a b ha hab hb
  obtain ⟨Φ₀, K₀, hK₀, hK₀U, hFix₀, hCarrier, hSat, hMorse, hP, hB, hPInj, hBInj, hSep,
    hPlanar, hFiber, hLeft, hRight, _, hBranch⟩ := hBand a b ha hab hb
  let e := Φ₀.final ∘ F.embed 0
  let H₀ := fun x => (e x).1.2.2
  let P := criticalPoints I H₀ ∩ F.core
  let N := F.core ∩ H₀ ⁻¹' Icc a b
  let B := {x ∈ N | ¬ Injective (mfderiv I Q (fun y => (e y).1) x)}
  let π := ContinuousLinearMap.fst ℝ W ℝ
  let D := (π ∘ e) '' P
  let U := {z : V | z.1.2.2 ∈ Ioo c₀ c₁} \ π ⁻¹' D
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_fst.snd.snd).sdiff
    ((hP.image _).isClosed.preimage π.continuous)
  have hs : ContMDiff I J ∞ (F.embed 0) := F.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have he : Manifold.IsSmoothEmbedding I J ∞ e := Φ₀.final.isSmoothEmbedding_comp (by simp)
    ⟨hs.isImmersion_of_injective_mfderiv (by simp) (F.immersion 0), F.embedding 0⟩
  have hN : IsCompact N := F.compact_core.inter_right
    (isClosed_Icc.preimage he.contMDiff.continuous.fst.snd.snd)
  have hPU (x : M) (hx : x ∈ P) : e x ∉ U := fun h => h.2 (mem_image_of_mem (π ∘ e) hx)
  have hBU (x : M) (hx : x ∈ B) : e x ∈ U := by
    refine ⟨⟨ha.trans_le hx.1.2.1, hx.1.2.2.trans_lt hb⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    have hxy : x = y := hFiber y hy x hx.1.1 hyx.symm
    exact hx.2 (injective_projection_mfderiv_of_planar_localDiffeomorph he.contMDiff
      (hPlanar x (hxy.symm ▸ hy)))
  obtain ⟨Ψ, K₁, hK₁, hK₁U, hFix₁, hTime₁, -, hRank, hTrans, hR1⟩ :=
    exists_relativeReidemeisterOneHeights he hN hU hB rfl hBU hBranch
  let Φ := Φ₀.trans Ψ
  let g := Φ.final ∘ F.embed 0
  let H := fun x => (g x).1.2.2
  let B' := {x ∈ F.core ∩ H ⁻¹' Icc a b |
    ¬ Injective (mfderiv I Q (fun y => (g y).1) x)}
  have hΦ : Φ.final = Φ₀.final.trans Ψ.final := Diffeotopy.final_trans _ _
  have hg : g = Ψ.final ∘ e := by
    change Φ.final ∘ F.embed 0 = _
    rw [hΦ, Diffeomorph.coe_trans]
    rfl
  have htime : H = H₀ := by
    funext x
    exact (congrArg (fun z : V => z.1.2.2) (congrFun hg x)).trans
      ((congrArg (fun z : V => z.1.2.2) (Diffeotopy.final_apply Ψ (e x))).trans
        (congrArg Prod.fst (hTime₁ 1 (e x))))
  have hB' : B' = B := by
    ext x
    change (x ∈ F.core ∩ H ⁻¹' Icc a b ∧ _) ↔ _
    rw [htime]
    change (x ∈ N ∧ ¬ Injective (mfderiv I Q (fun y => (g y).1) x)) ↔
      (x ∈ N ∧ ¬ Injective (mfderiv I Q (fun y => (e y).1) x))
    exact and_congr_right fun hx => not_congr (hg.symm ▸ hRank x hx)
  have hFix (z : V) (hz : z ∉ U) : Ψ.final z = z :=
    (Diffeotopy.final_apply Ψ z).trans (hFix₁ 1 z fun hk => hz (hK₁U hk))
  have hFixInv (z : V) (hz : z ∉ U) : Ψ.final.symm z = z :=
    Ψ.final.symm_apply_eq.mpr (hFix z hz).symm
  have hFixedGerm (x : M) (hx : x ∈ P) : g =ᶠ[𝓝 x] e := by
    rw [hg]
    filter_upwards [(hK₁.isClosed.isOpen_compl.preimage he.contMDiff.continuous).mem_nhds
      (show e x ∉ K₁ from fun h => hPU x hx (hK₁U h))] with y hy
    exact (Diffeotopy.final_apply Ψ (e y)).trans (hFix₁ 1 _ hy)
  have hFinal (z : V) (hz : z ∉ U) : Φ.final.symm z = Φ₀.final.symm z := by
    rw [hΦ, Diffeomorph.symm_trans', Diffeomorph.coe_trans]
    exact congrArg Φ₀.final.symm (hFixInv z hz)
  have hBranch' (x : M) (hx : x ∈ B') :
      IsLocalDiffeomorphAt I I ∞ (fun y => ((g y).1.2.2, (g y).2)) x ∧
      projectionDepthDerivative g x = 0 ∧
      IsLocalDiffeomorphAt I I ∞ (projectionDepthDerivative g) x ∧
      HasReidemeisterOneHeight g x := by
    have hxB : x ∈ B := hB' ▸ hx
    have hAxes : (fun y => ((g y).1.2.2, (g y).2)) = fun y => ((e y).1.2.2, (e y).2) := by
      funext y
      rw [congrFun hg y, Function.comp_apply, Diffeotopy.final_apply]
      exact hTime₁ 1 (e y)
    have hC := hAxes.symm ▸ (hBranch x hxB).1
    have hgSmooth := Φ.final.contMDiff.comp hs
    exact ⟨hC, (branch_iff_depthDerivative_zero hgSmooth hC).mp hx.2,
      hg.symm ▸ hTrans x hxB, hg.symm ▸ hR1 x hxB⟩
  refine ⟨Φ, K₀ ∪ K₁, hK₀.union hK₁,
    union_subset (fun z hz => hK₀U z hz) (hK₁U.trans sdiff_subset), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hBranch'⟩
  · intro t z hz
    rw [Diffeotopy.trans_apply, hFix₀ t z (fun h => hz (Or.inl h))]
    exact hFix₁ t z (fun h => hz (Or.inr h))
  · change g '' F.core = Φ.final '' (S.projectedFlagShell A p.point).carrier
    rw [hg, image_comp, hCarrier]
    change Ψ.final '' (Φ₀.final '' (S.projectedFlagShell A p.point).carrier) = _
    rw [hΦ, Diffeomorph.coe_trans, image_comp]
  · change H ⁻¹' Icc (1 / 2 : ℝ) 1 ⊆ F.core
    rwa [htime]
  · change IsMorseOn I H F.core
    rwa [htime]
  · change (criticalPoints I H ∩ F.core).Finite
    rwa [htime]
  · change B'.Finite
    rwa [hB']
  · change InjOn H (criticalPoints I H ∩ F.core)
    rwa [htime]
  · change InjOn H B'
    rwa [htime, hB']
  · change Disjoint (H '' (criticalPoints I H ∩ F.core)) (H '' B')
    rwa [htime, hB']
  · intro x hx
    have hxP : x ∈ P := by
      change x ∈ criticalPoints I H ∩ F.core at hx
      rwa [htime] at hx
    exact (hPlanar x hxP).congr_of_eventuallyEq
      ((hFixedGerm x hxP).mono fun _ h => congrArg (fun z : V => (z.1.1, z.1.2.1)) h)
  · intro x hx y hy hxy
    have hxP : x ∈ P := by
      change x ∈ criticalPoints I H ∩ F.core at hx
      rwa [htime] at hx
    have hgx := (hFixedGerm x hxP).eq_of_nhds
    change (g y).1 = (g x).1 at hxy
    have hyout : g y ∉ U := fun hyU => hyU.2 (show (g y).1 ∈ D by
      rw [hxy, hgx]
      exact mem_image_of_mem (π ∘ e) hxP)
    have hgy : g y = e y := (hFixInv (g y) hyout).symm.trans
      ((congrArg Ψ.final.symm (congrFun hg y)).trans (Ψ.final.symm_apply_apply _))
    rw [hgx, hgy] at hxy
    exact hFiber x hxP y hy hxy
  · intro r hr y
    let z := sphericalFlagCoordinates (r, C₀ y)
    have hz := hFinal z (fun h => (not_lt_of_ge hr.2) h.1.1)
    have h := hLeft r hr y
    simp only [SurfaceData.mem_map_carrier, SurfaceData.map_f] at h ⊢
    change (Φ.final.symm z ∈ (S.projectedFlagShell A p.point).carrier ↔ _) ∧
      (S.projectedFlagShell A p.point).f (Φ.final.symm z) = _
    rwa [hz]
  · intro r hr y
    let z := sphericalFlagCoordinates (r, C₁ y)
    have hz := hFinal z (fun h => (not_lt_of_ge hr.1) h.1.2)
    have h := hRight r hr y
    simp only [SurfaceData.mem_map_carrier, SurfaceData.map_f] at h ⊢
    change (Φ.final.symm z ∈ (S.projectedFlagShell A p.point).carrier ↔ _) ∧
      (S.projectedFlagShell A p.point).f (Φ.final.symm z) = _
    rwa [hz]
  · intro x hx
    have hgSmooth : ContMDiff I J ∞ g := Φ.final.contMDiff.comp hs
    change (x, x) ∈ closure {z : M × M | z.1 ≠ z.2 ∧ (g z.1).1 = (g z.2).1} ↔ x ∈ B'
    refine ⟨fun h => ⟨hx, fun hRank => notMem_closure_projectionDouble_points
      (π.contDiff.contMDiff.comp hgSmooth) hRank h⟩, ?_⟩
    intro hxB
    obtain ⟨hC, hZero, hTrans, _⟩ := hBranch' x hxB
    exact projectionBranch_mem_closure_double_points hgSmooth hC hZero hTrans

end SphericalCobordism

end ExoticS4.Movie
