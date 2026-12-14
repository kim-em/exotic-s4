/- Relative framed transport on a compact spherical band (F l.582–605). -/
module

public import ExoticS4.Lib.Movie.SphericalCobordismMorse
public import ExoticS4.Lib.Movie.MovingTraceRecut
import ExoticS4.Lib.Movie.RegularSlabExistence
import ExoticS4.Lib.Movie.SphericalBranchHeights

/-! # Compact regular bands of the projected spherical cobordism -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Metric TauCeti
open scoped ContDiff Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Src" => 𝓘(ℝ, FlagSourcePlane)
local notation "FlagModel" => 𝓘(ℝ, FlagAmbientSpace)
local notation "AllRadii" => (⊤ : TopologicalSpace.Opens ℝ)

private def slabToFlag : SlabSpace E3 ≃ₘ^∞⟮slabModel E3, FlagModel⟯ FlagAmbientSpace where
  toEquiv := sphericalFlagEquiv.toEquiv
  contMDiff_toFun :=
    sphericalFlagEquiv.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  contMDiff_invFun :=
    let L := sphericalFlagEquiv.symm.toContinuousLinearMap
    (((ContinuousLinearMap.fst ℝ ℝ E3).comp L).contDiff.contMDiff).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ E3).comp L).contDiff.contMDiff)

/-- Read the spherical flag in height and spatial coordinates, retaining the
original order of the three spatial coordinates and both normal equations
(F l.589–598). -/
@[no_expose] def sphericalSlab (T : SurfaceData FlagAmbientSpace) : SurfaceData (SlabSpace E3) :=
  T.map slabToFlag.symm.toEquiv

namespace SphericalCobordism

/-- The actual perturbed spherical shell has supported spatial transport on any
compact interior band avoiding its critical heights. The transport agrees with
both ordered normal equations on a neighbourhood of the closed band, and uses
its actual lower spatial section (F l.582–605). -/
theorem exists_regularBandTransport {source target : FramedLink}
    (S : SphericalCobordism source target) (A : PolePlacement AllRadii)
    (p : sphere (0 : E4) 1) (Φ : FlagAmbientSpace ≃ₘ^∞⟮FlagModel, FlagModel⟯ FlagAmbientSpace)
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M] [IsManifold Src ∞ M]
    (F : FlagFamily M) {a b : ℝ} (ha : 1 / 2 < a) (hab : a ≤ b) (hb : b < 1)
    {C : Set E3} (hC : IsClosed C)
    (hcarrier : (Φ ∘ F.embed 0) '' F.core = ((S.projectedFlagShell A p).map Φ.toEquiv).carrier)
    (hsaturated : (fun x => (Φ (F.embed 0 x)).1.2.2) ⁻¹' Icc (1 / 2 : ℝ) 1 ⊆ F.core)
    (hregular : Disjoint (Icc a b) ((fun x => (Φ (F.embed 0 x)).1.2.2) ''
      (criticalPoints Src (fun x => (Φ (F.embed 0 x)).1.2.2) ∩ F.core)))
    (hclear : ∀ x ∈ (traceOn (sphericalSlab ((S.projectedFlagShell A p).map Φ.toEquiv))
      (Icc a b)).carrier, x.2 ∉ C) :
    let T := (sphericalSlab ((S.projectedFlagShell A p).map Φ.toEquiv))
    ∃ P : SpatialTransport E3 a C,
      (traceOn T (Icc a b)).SameGerm
        (traceOn (P.movingTrace (sectionAt T a)) (Icc a b)) := by
  let T₀ := S.projectedFlagShell A p
  let Ψ := Φ.trans slabToFlag.symm
  let T := T₀.map Ψ.toEquiv
  have hT : sphericalSlab (T₀.map Φ.toEquiv) = T := by
    unfold sphericalSlab T SurfaceData.map
    congr 1
    exact image_image _ _ _
  let e₀ : M → SlabSpace E3 := Ψ ∘ F.embed 0
  have hH (x : M) : (e₀ x).1 = (Φ (F.embed 0 x)).1.2.2 := rfl
  have he₀ : Manifold.IsSmoothEmbedding Src (slabModel E3) ∞ e₀ :=
    Ψ.isSmoothEmbedding_comp (by simp)
      ⟨(F.smooth.comp (contMDiff_const.prodMk contMDiff_id)).isImmersion_of_injective_mfderiv
        (by simp) (F.immersion 0), F.embedding 0⟩
  let : T2Space M := he₀.isEmbedding.t2Space
  let H : M → ℝ := Prod.fst ∘ e₀
  have hH' : H = fun x => (Φ (F.embed 0 x)).1.2.2 := funext hH
  have hHc : Continuous H := continuous_fst.comp he₀.contMDiff.continuous
  have hSat : H ⁻¹' Icc (1 / 2 : ℝ) 1 ⊆ F.core := hH'.symm ▸ hsaturated
  have hBand (x : M) (hx : H x ∈ Icc a b) : x ∈ F.core :=
    hSat ⟨ha.le.trans hx.1, hx.2.trans hb.le⟩
  have hc₀ : IsCompact (H ⁻¹' Icc a b) := by
    rw [← inter_eq_right.mpr (show H ⁻¹' Icc a b ⊆ F.core from fun x hx => hBand x hx)]
    exact F.compact_core.inter_right (isClosed_Icc.preimage hHc)
  have hImage : e₀ '' F.core = T.carrier := by
    change (slabToFlag.symm ∘ (Φ ∘ F.embed 0)) '' F.core = _
    rw [image_comp, hcarrier, ← hT]
    rfl
  let U : TopologicalSpace.Opens M := ⟨H ⁻¹' Ioo (1 / 2) 1, isOpen_Ioo.preimage hHc⟩
  let e : U → SlabSpace E3 := fun x => e₀ x.val
  let f : U → ℝ := Prod.fst ∘ e
  have hu : H ⁻¹' Icc a b ⊆ U := fun _ hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  have he : Manifold.IsSmoothEmbedding Src (slabModel E3) ∞ e := he₀.comp_subtypeVal U
  have hf : ContMDiff Src 𝓘(ℝ, ℝ) ∞ f := contMDiff_fst.comp he.contMDiff
  have hc : IsCompact (f ⁻¹' Icc a b) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hc₀
      (fun x hx => ⟨⟨x, hu hx⟩, rfl⟩)
  have hr : ∀ s ∈ Icc a b, IsRegularValue Src 𝓘(ℝ, ℝ) f s := by
    intro s hs
    apply isRegularValue_iff.mpr
    intro x hx
    have hlocal := isLocalDiffeomorph_subtype_val (I := Src) (n := ∞) (U := U) x
    apply (hlocal.isRegularPoint_comp_iff (f := H) (J := 𝓘(ℝ, ℝ)) (by simp)).mpr
    apply isRegularPoint_iff_notMem_criticalPoints.mpr
    intro hxcrit
    have hxband : f x ∈ Icc a b := hx.symm ▸ hs
    exact disjoint_left.mp hregular hs
      ⟨x.val, ⟨hH' ▸ hxcrit, hBand _ hxband⟩, (hH x.val).symm.trans hx⟩
  have hE (x : U) : e x ∈ T.carrier :=
    hImage ▸ mem_image_of_mem e₀ (hSat ⟨x.property.1.le, x.property.2.le⟩)
  have hSlab : embeddedSlab e T.f f a b = traceOn T (Icc a b) := by
    suffices (embeddedSlab e T.f f a b).carrier = (traceOn T (Icc a b)).carrier by
      exact (SurfaceData.mk.injEq _ _ _ _).mpr ⟨this, rfl⟩
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hE x, hx⟩
    · rintro ⟨hz, hheight⟩
      obtain ⟨x, _, rfl⟩ := hImage.symm ▸ hz
      exact ⟨⟨x, hu hheight⟩, hheight, rfl⟩
  obtain ⟨⟨O, hO, hcover, hnormal⟩, hzero⟩ := S.projectedFlagShell_normal A p
  let O' := Ψ.symm ⁻¹' O
  have hOutside : ∀ x : U, e x ∈ O' := fun x => by
    apply hcover
    exact (T₀.mem_map_carrier Ψ.toEquiv (e x)).mp (hE x)
  have hN : ContMDiffOn (slabModel E3) 𝓘(ℝ, E2) ∞ T.f O' :=
    hnormal.comp Ψ.symm.contMDiff.contMDiffOn (fun _ hx => hx)
  have hN₀ (x : U) := hzero _ (show Ψ.symm (e x) ∈ T₀.carrier from
    (T₀.mem_map_carrier Ψ.toEquiv (e x)).mp (hE x))
  have hClear (x : U) (hx : f x ∈ Icc a b) : (e x).2 ∉ C :=
    hclear (e x) (by
      rw [hT, ← hSlab]
      exact ⟨x, hx, rfl⟩)
  obtain ⟨D, ⟨P⟩⟩ := exists_regularSlabProduct he hf (fun _ => rfl) hab hc hr
    (hO.preimage Ψ.symm.continuous) hOutside hN (fun x => (hN₀ x).1)
    (fun x => (Ψ.symm.isRegularPoint_comp_iff (by simp)).mpr (hN₀ x).2)
    (by simp) hC hClear
  have hSection : RegularSlabProduct.lowerSection e T.f f a = sectionAt T a := by
    have hAt : ∀ y : E3, y ∈ (RegularSlabProduct.lowerSection e T.f f a).carrier ↔
        (a, y) ∈ (embeddedSlab e T.f f a b).carrier := by
      intro y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, show f x ∈ Icc a b from hx.symm ▸ (show a ∈ Icc a b from ⟨le_rfl, hab⟩),
          Prod.ext hx rfl⟩
      · rintro ⟨x, _, eq⟩
        exact ⟨x, congrArg Prod.fst eq, congrArg Prod.snd eq⟩
    have hCarrier : (RegularSlabProduct.lowerSection e T.f f a).carrier = (sectionAt T a).carrier :=
      Set.ext fun y => by rw [hAt y, hSlab]; exact ⟨And.left, fun hy => ⟨hy, le_rfl, hab⟩⟩
    exact (SurfaceData.mk.injEq _ _ _ _).mpr ⟨hCarrier, rfl⟩
  refine ⟨P.spatial.clocked P.clock hab, ?_⟩
  change (traceOn (sphericalSlab (T₀.map Φ.toEquiv)) (Icc a b)).SameGerm _
  rw [hT, ← hSection, ← hSlab]
  exact P.movingTrace_sameGerm hf hab (fun _ => rfl)

/-- The spherical shell admits a compact band of positive length free of
height critical points and projection branches. The supported transport agrees
with the full ordered normal germ on every overlap and pastes along arbitrary
finite subdivisions of the band (F l.582–605 and 692–700). -/
theorem exists_branchFreeRegularBandSubdivision {source target : FramedLink}
    (S : SphericalCobordism source target) (p : LinkPole source) (q : LinkPole target) :
    ∃ (A : PolePlacement AllRadii) (Φ : Diffeotopy FlagModel ∞ FlagAmbientSpace)
      (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace FlagSourcePlane M)
      (_ : IsManifold Src ∞ M) (F : FlagFamily M) (a b : ℝ),
      let T := sphericalSlab ((S.projectedFlagShell A p.point).map Φ.final.toEquiv)
      let g := Φ.final ∘ F.embed 0
      1 / 2 < a ∧ a < b ∧ b < 1 ∧
      (∀ x, (g x).1.2.2 ∈ Icc a b →
        Injective (mfderiv Src 𝓘(ℝ, FlagProjectionSpace) (fun y => (g y).1) x)) ∧
      ∀ (C : Set E3), IsClosed C → (∀ z ∈ (traceOn T (Icc a b)).carrier, z.2 ∉ C) →
        ∃ P : SpatialTransport E3 a C,
          let profile := sectionAt T a
          let U := P.movingTrace profile
          (∀ l r, a ≤ l → r ≤ b →
            Nonempty (RelativeSlabRealization (productTrace (sectionAt U l) (Icc l r))
              (traceOn T (Icc l r)) (univ ×ˢ C))) ∧
          (∀ l r l' r',
            (traceOn (traceOn ((P.rebase l).movingTrace (sectionAt U l)) (Icc l r))
              (Icc l' r')).SameGerm
            (traceOn (traceOn ((P.rebase l').movingTrace (sectionAt U l')) (Icc l' r'))
              (Icc l r))) ∧
          ∀ cuts : FramedMovie.ProductCuts a b,
            (traceOn T (Icc a b)).SameGerm (cuts.movingTrace P profile) := by
  obtain ⟨c₀, c₁, A, _, _, M, top, charts, smooth, F, hlo, hmid, hhi, hShell⟩ :=
    S.exists_projectedShell_with_reidemeister_one_heights p q
  let := top
  let := charts
  let := smooth
  obtain ⟨u, hu, huv₀⟩ := exists_between hmid
  obtain ⟨v, huv, hv⟩ := exists_between huv₀
  obtain ⟨Φ, _, _, _, _, hcarrier, hSat, _, hP, hB, _⟩ := hShell u v hu huv.le hv
  let H (x : M) := (Φ.final (F.embed 0 x)).1.2.2
  let P := criticalPoints Src H ∩ F.core
  let B := {x ∈ F.core ∩ H ⁻¹' Icc u v | ¬ Injective
    (mfderiv Src 𝓘(ℝ, FlagProjectionSpace) (fun y => (Φ.final (F.embed 0 y)).1) x)}
  let K := H '' (P ∪ B)
  have hK : K.Finite := (hP.union hB).image H
  obtain ⟨t, htK, ht⟩ := (hK.countable.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr huv)
  let W := Ioo u v ∩ Kᶜ
  have hW : IsOpen W := isOpen_Ioo.inter hK.isClosed.isOpen_compl
  obtain ⟨l, r, hlr, hsub⟩ := hW.exists_Ioo_subset ⟨t, ht, htK⟩
  obtain ⟨a, ha₀, ha₁⟩ := exists_between hlr
  obtain ⟨b, hab, hb₁⟩ := exists_between ha₁
  have hBand : Icc a b ⊆ W := fun x hx => hsub ⟨ha₀.trans_le hx.1, hx.2.trans_lt hb₁⟩
  have ha : 1 / 2 < a := (hlo.trans hu).trans (hBand ⟨le_rfl, hab.le⟩).1.1
  have hb : b < 1 := (hBand ⟨hab.le, le_rfl⟩).1.2.trans (hv.trans hhi)
  have hreg : Disjoint (Icc a b) (H '' P) := disjoint_left.mpr fun x hx hp =>
    (hBand hx).2 (image_mono subset_union_left hp)
  have hNoBranch (x : M) (hx : H x ∈ Icc a b) :
      Injective (mfderiv Src 𝓘(ℝ, FlagProjectionSpace) (fun y => (Φ.final (F.embed 0 y)).1) x) := by
    by_contra hrank
    have hroom := (hBand hx).1
    have hxB : x ∈ B := ⟨⟨hSat ⟨ha.le.trans hx.1, hx.2.trans hb.le⟩, hroom.1.le, hroom.2.le⟩,
      hrank⟩
    exact (hBand hx).2 (mem_image_of_mem H (Or.inr hxB))
  refine ⟨A, Φ, M, top, charts, smooth, F, a, b, ha, hab, hb, hNoBranch, ?_⟩
  intro C hC hclear
  obtain ⟨P, hP⟩ := S.exists_regularBandTransport A p.point Φ.final F ha hab.le hb
    hC hcarrier hSat hreg hclear
  let T := sphericalSlab ((S.projectedFlagShell A p.point).map Φ.final.toEquiv)
  let U := P.movingTrace (sectionAt T a)
  refine ⟨P, ?_, ?_, ?_⟩
  · intro u v hu hv
    obtain ⟨g⟩ := P.exists_realization_recut (sectionAt T a) u v
    have h := traceOn_sameGerm hP (Icc u v)
    rw [traceOn_traceOn, traceOn_traceOn, inter_eq_right.mpr (Icc_subset_Icc hu hv)] at h
    exact ⟨{ g with germ := h.trans g.germ }⟩
  · intro u v u' v'
    change (traceOn (traceOn ((P.rebase u).movingTrace (sectionAt U u)) (Icc u v))
      (Icc u' v')).SameGerm
      (traceOn (traceOn ((P.rebase u').movingTrace (sectionAt U u')) (Icc u' v')) (Icc u v))
    rw [show U = P.movingTrace (sectionAt T a) from rfl, P.movingTrace_rebase,
      P.movingTrace_rebase, traceOn_traceOn, traceOn_traceOn, inter_comm (Icc u v)]
  · intro cuts
    rw [cuts.movingTrace_eq]
    exact hP

/-- Choose a nondegenerate compact band inside the projected spherical shell's
middle interval. At every overlapping pair of rebased pieces, the closed trace
on the overlap and its full normal germ are shared. Pasting any finite
subdivision gives the actual projected band (F l.582–605 and 692–700). -/
theorem exists_regularBandSubdivision {source target : FramedLink}
    (S : SphericalCobordism source target) (p : LinkPole source) (q : LinkPole target) :
    ∃ (A : PolePlacement AllRadii) (Φ : Diffeotopy FlagModel ∞ FlagAmbientSpace) (a b : ℝ),
      let T := sphericalSlab ((S.projectedFlagShell A p.point).map Φ.final.toEquiv)
      1 / 2 < a ∧ a < b ∧ b < 1 ∧
      ∀ (C : Set E3), IsClosed C → (∀ z ∈ (traceOn T (Icc a b)).carrier, z.2 ∉ C) →
        ∃ P : SpatialTransport E3 a C,
          let profile := sectionAt T a
          let U := P.movingTrace profile
          (∀ l r, a ≤ l → r ≤ b →
            Nonempty (RelativeSlabRealization (productTrace (sectionAt U l) (Icc l r))
              (traceOn T (Icc l r)) (univ ×ˢ C))) ∧
          (∀ l r l' r',
            (traceOn (traceOn ((P.rebase l).movingTrace (sectionAt U l)) (Icc l r))
              (Icc l' r')).SameGerm
            (traceOn (traceOn ((P.rebase l').movingTrace (sectionAt U l')) (Icc l' r'))
              (Icc l r))) ∧
          ∀ cuts : FramedMovie.ProductCuts a b,
            (traceOn T (Icc a b)).SameGerm (cuts.movingTrace P profile) := by
  obtain ⟨A, Φ, _, _, _, _, _, a, b, ha, hab, hb, _, hsub⟩ :=
    S.exists_branchFreeRegularBandSubdivision p q
  exact ⟨A, Φ, a, b, ha, hab, hb, hsub⟩

end SphericalCobordism

end ExoticS4.Movie
