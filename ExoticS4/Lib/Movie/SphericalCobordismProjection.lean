module

public import ExoticS4.Lib.Movie.SphericalCobordismEndpoint
public import ExoticS4.Lib.Movie.ReadingFlagSource
import TauCeti.Geometry.Manifold.Instances.Cylinder
import TauCeti.Geometry.Manifold.Immersion.ModelChange

/-! # One radius and depth on the continued spherical cobordism -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Function TauCeti
open scoped ContDiff Manifold

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
local notation "Sphere" => sphere (0 : E4) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "AllRadii" => (⊤ : TopologicalSpace.Opens ℝ)
local notation "PositiveRadii" => Manifold.Cone.radiusDomain

private def allRadiiEquiv : AllRadii ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
  Diffeomorph.ofTop _ rfl

private def positiveRadiusReading (z : PositiveRadii × Sphere) : AllRadii × Sphere :=
  (allRadiiEquiv.symm z.1.val, z.2)

private theorem positiveRadiusReading_isEmbedding : Topology.IsEmbedding positiveRadiusReading :=
  (allRadiiEquiv.symm.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal).prodMap
    Topology.IsEmbedding.id

private theorem positiveRadiusReading_isLocalDiffeomorph :
    IsLocalDiffeomorph ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ((𝓘(ℝ, ℝ)).prod (𝓡 3)) ∞
      positiveRadiusReading :=
  let h : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (Subtype.val : PositiveRadii → ℝ) := isLocalDiffeomorph_subtype_val
  let h' : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (allRadiiEquiv.symm ∘ (Subtype.val : PositiveRadii → ℝ)) :=
    fun x => IsLocalDiffeomorphAt.comp (hf := h x)
      (hg := allRadiiEquiv.symm.isLocalDiffeomorph x.val)
  h'.prodMap (Diffeomorph.refl (𝓡 3) Sphere ∞).isLocalDiffeomorph

private def polarReading : puncturedSpace E4 → AllRadii × Sphere :=
  positiveRadiusReading ∘ (radialPolarDiffeomorph (n := 3)).symm

private theorem polarReading_radius (x : puncturedSpace E4) :
    ((polarReading x).1 : ℝ) = ‖x.val‖ := by
  simpa only [polarReading, Function.comp_apply, positiveRadiusReading, allRadiiEquiv,
    Diffeomorph.coe_ofTop_symm_apply] using
    coe_radialPolarDiffeomorph_symm_apply_fst (n := 3) x

private theorem polarReading_smul (x : puncturedSpace E4) :
    ((polarReading x).1 : ℝ) • ((polarReading x).2 : E4) = x.val := by
  simpa only [polarReading, Function.comp_apply, positiveRadiusReading, allRadiiEquiv,
    Diffeomorph.coe_ofTop_symm_apply] using
    (coe_radialPolarDiffeomorph_apply ((radialPolarDiffeomorph (n := 3)).symm x)).symm.trans
      (congrArg Subtype.val ((radialPolarDiffeomorph (n := 3)).apply_symm_apply x))

/-- Read two planar coordinates and the radius, followed by the depth. The
planar and depth coordinates agree with the selected link diagrams
(F l.582–598, 1272–1283). -/
def sphericalFlagCoordinates (z : AllRadii × E3) : FlagAmbientSpace :=
  ((z.2 0, z.2 1, z.1.val), z.2 2)

private def sphericalFlagEquiv : (ℝ × E3) ≃L[ℝ] FlagAmbientSpace :=
  (show (ℝ × E3) ≃ₗ[ℝ] FlagAmbientSpace from
    { toFun := fun z => ((z.2 0, z.2 1, z.1), z.2 2)
      invFun := fun z => (z.1.2.2, WithLp.toLp 2 ![z.1.1, z.1.2.1, z.2])
      left_inv := fun z => Prod.ext rfl (PiLp.ext fun i => by fin_cases i <;> rfl)
      right_inv := fun z => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

private def sphericalFlagDiffeomorph :
    (AllRadii × E3) ≃ₘ^∞⟮((𝓘(ℝ, ℝ)).prod (𝓡 3)), 𝓘(ℝ, FlagAmbientSpace)⟯ FlagAmbientSpace where
  toEquiv := (allRadiiEquiv.toEquiv.prodCongr (Equiv.refl E3)).trans sphericalFlagEquiv.toEquiv
  contMDiff_toFun := by
    have h (i : Fin 3) : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        (fun z : AllRadii × E3 => z.2 i) :=
      let e : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
      let he : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ e := (e.contDiff (n := ∞)).contMDiff
      he.comp contMDiff_snd
    exact ((h 0).prodMk_space ((h 1).prodMk_space
      (allRadiiEquiv.contMDiff.comp contMDiff_fst))).prodMk_space (h 2)
  contMDiff_invFun := by
    let e := sphericalFlagEquiv.symm.toContinuousLinearMap
    have ht := ((ContinuousLinearMap.fst ℝ ℝ E3).comp e).contDiff (n := ∞)
    have hy := ((ContinuousLinearMap.snd ℝ ℝ E3).comp e).contDiff (n := ∞)
    exact (allRadiiEquiv.symm.contMDiff.comp ht.contMDiff).prodMk hy.contMDiff

private theorem sphericalFlagDiffeomorph_apply (z : AllRadii × E3) :
    sphericalFlagDiffeomorph z = sphericalFlagCoordinates z := by
  change ((z.2 0, z.2 1, allRadiiEquiv z.1), z.2 2) = sphericalFlagCoordinates z
  rw [allRadiiEquiv, Diffeomorph.coe_ofTop]
  rfl

namespace SphericalCobordism

/-- The spherical shell in the two planar coordinates, radius and depth, with
the ordered normal equation transported by the same coordinates (F l.582–605). -/
@[no_expose] def projectedFlagShell {source target : FramedLink}
    (S : SphericalCobordism source target)
    (A : PolePlacement AllRadii) (p : Sphere) : SurfaceData FlagAmbientSpace :=
  (S.projectedShell A p).map (sphericalFlagDiffeomorph).toEquiv

/-- The coordinate image retains the original ordered normal equation (F l.589–598). -/
theorem projectedFlagShell_at {source target : FramedLink} (S : SphericalCobordism source target)
    (A : PolePlacement AllRadii) (p : Sphere) (z : AllRadii × E3) :
    (sphericalFlagCoordinates z ∈ (S.projectedFlagShell A p).carrier ↔
      z ∈ (S.projectedShell A p).carrier) ∧
      (S.projectedFlagShell A p).f (sphericalFlagCoordinates z) = (S.projectedShell A p).f z := by
  rw [← sphericalFlagDiffeomorph_apply, projectedFlagShell, SurfaceData.mem_map_carrier,
    SurfaceData.map_f]
  simp only [← Diffeomorph.coe_toEquiv, Equiv.symm_apply_apply, iff_self, and_self]

/-- The projected carrier is exactly the coordinate image of the shell (F l.582–605). -/
theorem projectedFlagShell_carrier {source target : FramedLink}
    (S : SphericalCobordism source target)
    (A : PolePlacement AllRadii) (p : Sphere) :
    (S.projectedFlagShell A p).carrier =
      sphericalFlagCoordinates '' (S.projectedShell A p).carrier :=
  Set.image_congr fun z _ => sphericalFlagDiffeomorph_apply z

/-- An actual continued spherical shell gives one embedded compact source in
the projection coordinates. Its height is radius and its depth is the third
spatial coordinate. The compact source may be chosen on the middle band or
on the whole shell, using the same continuation (F l.587–605). -/
theorem exists_stationary_projection {source target : FramedLink}
    (S : SphericalCobordism source target) (A : PolePlacement AllRadii) (p : Sphere)
    {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : b ≤ 1)
    (hAvoid : ∀ (r : AllRadii) (u : Sphere), (r : ℝ) ∈ Icc (1 / 2 : ℝ) 1 →
      (r : ℝ) • (u : E4) ∈ S.filling.surface.carrier → (r, u) ∈ A.poleComplement p) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace FlagSourcePlane M)
      (_ : IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M) (F : FlagFamily M),
      (∀ s, F.embed s = F.embed 0) ∧
      F.embed 0 '' F.core = sphericalFlagCoordinates ''
        {z ∈ (S.projectedShell A p).carrier | (z.1 : ℝ) ∈ Icc a b} := by
  obtain ⟨C⟩ := exists_regularContinuation S.filling.isFramedSurface
  let := C.chartedSpace
  let := C.isManifold
  let U₀ := (puncturedSpace E4).comap (⟨Subtype.val, continuous_subtypeVal⟩ :
    ContinuousMap C.sheet.carrier E4)
  let i₀ : U₀ → puncturedSpace E4 := fun x => ⟨x.val.val, x.property⟩
  let I := 𝓘(ℝ, Fin 2 → ℝ)
  let J := (𝓘(ℝ, ℝ)).prod (𝓡 3)
  have hi₀ : Manifold.IsSmoothEmbedding I (𝓡 4) ∞ i₀ :=
    (isSmoothEmbedding_subtypeVal_comp_iff (g := i₀)).mp
      (C.isSmoothEmbedding.comp_subtypeVal U₀)
  let P := radialPolarDiffeomorph (n := 3) (V := E4)
  have hP := P.symm.isSmoothEmbedding_comp (by simp) hi₀
  let r₀ := polarReading ∘ i₀
  have hr₀ : Manifold.IsSmoothEmbedding I J ∞ r₀ :=
    isSmoothEmbedding_isLocalDiffeomorphAt_comp (k := positiveRadiusReading) (s := univ)
      (fun x => positiveRadiusReading_isLocalDiffeomorph (P.symm (i₀ x))) (subset_univ _)
      (positiveRadiusReading_isEmbedding.comp Topology.IsEmbedding.subtypeVal) hP
  let U := (A.poleComplement p).comap (⟨r₀, hr₀.contMDiff.continuous⟩ :
    ContinuousMap U₀ (AllRadii × Sphere))
  let r₁ : U → A.poleComplement p := fun x => ⟨r₀ x.val, x.property⟩
  have hr₁ : Manifold.IsSmoothEmbedding I J ∞ r₁ :=
    (isSmoothEmbedding_subtypeVal_comp_iff (g := r₁)).mp (hr₀.comp_subtypeVal U)
  let Q := (A.puncturedDiffeomorph p).symm
  let r := Q ∘ r₁
  have hr := Q.isSmoothEmbedding_comp (by simp) hr₁
  let i : U → E4 := fun x => x.val.val.val
  have hi : Topology.IsEmbedding i :=
    Topology.IsEmbedding.subtypeVal.comp
      (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal)
  let K := {x ∈ S.filling.surface.carrier | ‖x‖ ∈ Icc a b}
  have hK : IsCompact K := by
    have hc : IsClosed K := S.filling.isFramedSurface.isClosed.inter
      (isClosed_Icc.preimage continuous_norm)
    exact (isCompact_closedBall (0 : E4) b).of_isClosed_subset hc
      (fun x hx => mem_closedBall_zero_iff.mpr hx.2.2)
  have hcover : K ⊆ range i := by
    intro x hx
    have hn : 0 < ‖x‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha.trans hx.2.1)
    have hz : x ∈ puncturedSpace E4 := mem_puncturedSpace.mpr (norm_pos_iff.mp hn)
    let x₀ : U₀ := ⟨⟨x, C.cover hx.1, S.filling.isFramedSurface.f_eq_zero x hx.1⟩, hz⟩
    have htime : (r₀ x₀).1.val = ‖x‖ := polarReading_radius (i₀ x₀)
    have hs : (r₀ x₀).1.val • ((r₀ x₀).2 : E4) = x := polarReading_smul (i₀ x₀)
    exact ⟨⟨x₀, hAvoid _ _ (htime.symm ▸ ⟨ha.trans hx.2.1, hx.2.2.trans hb⟩) (hs.symm ▸ hx.1)⟩,
      rfl⟩
  let core := i ⁻¹' K
  have hcore := hi.isInducing.isCompact_preimage' hK hcover
  have hRadius (x : U) : ((r x).1 : ℝ) = ‖i x‖ := polarReading_radius (i₀ x.val)
  have hPoint (x : U) : ((r x).1 : ℝ) • (A.lift p (r x) : E4) = i x := by
    change (r₀ x.val).1.val •
      (A.lift p ((r₀ x.val).1, A.project p (r₀ x.val)) : E4) = i x
    rw [A.lift_project p (r₀ x.val) x.property]
    exact polarReading_smul (i₀ x.val)
  let e := (LinearEquiv.finTwoArrow ℝ ℝ).toContinuousLinearEquiv
  let atlas := e.toDiffeomorph.toHomeomorph.chartedSpaceComp U
  have hAtlas : letI := atlas; IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ U :=
    e.toDiffeomorph.isManifold_chartedSpaceComp U
  have hEmb := sphericalFlagDiffeomorph.isSmoothEmbedding_comp (by simp) hr
  have hEmb' : letI := atlas; Manifold.IsSmoothEmbedding 𝓘(ℝ, FlagSourcePlane)
      𝓘(ℝ, FlagAmbientSpace) ∞ (sphericalFlagDiffeomorph ∘ r) :=
    e.toDiffeomorph.isSmoothEmbedding_chartedSpaceComp e.symm (by simp) le_rfl hEmb
  let : ChartedSpace FlagSourcePlane U := atlas
  let F : FlagFamily U :=
    { embed := fun _ => sphericalFlagDiffeomorph ∘ r
      smooth := hEmb'.contMDiff.comp contMDiff_snd
      embedding := fun _ => hEmb'.isEmbedding
      immersion := fun _ => hEmb'.isImmersion.mfderiv_injective (by simp)
      core := core
      compact_core := hcore }
  refine ⟨U, inferInstance, atlas, hAtlas, F, fun _ => rfl, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hband : ((r x).1 : ℝ) ∈ Icc a b := (hRadius x).symm ▸ hx.2
    exact ⟨r x, ⟨⟨⟨ha.trans hband.1, hband.2.trans hb⟩, (hPoint x).symm ▸ hx.1⟩, hband⟩,
      (sphericalFlagDiffeomorph_apply (r x)).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    let w := (z.1 : ℝ) • (A.lift p z : E4)
    have hpos : 0 < (z.1 : ℝ) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha.trans hz.2.1)
    have hn : ‖w‖ = (z.1 : ℝ) := by
      rw [norm_smul, norm_eq_of_mem_sphere (A.lift p z), mul_one, Real.norm_eq_abs, abs_of_pos hpos]
    have hw : w ∈ K := ⟨hz.1.2, hn.symm ▸ hz.2⟩
    obtain ⟨x, hx⟩ := hcover hw
    have ht : (r x).1 = z.1 := Subtype.ext ((hRadius x).trans ((congrArg norm hx).trans hn))
    have hs : (z.1 : ℝ) • (A.lift p (r x) : E4) = w := by
      simpa only [ht] using (hPoint x).trans hx
    have hw' : A.lift p (r x) = A.lift p z := Subtype.ext (smul_right_injective E4 hpos.ne' hs)
    have hpair : ((r x).1, A.lift p (r x)) = (z.1, A.lift p z) := Prod.ext ht hw'
    have he : r x = z := Prod.ext ht ((A.project_lift p (r x)).symm.trans
      ((congrArg (A.project p) hpair).trans (A.project_lift p z)))
    exact ⟨x, show i x ∈ K from hx.symm ▸ hw, (congrArg sphericalFlagDiffeomorph he).trans
      (sphericalFlagDiffeomorph_apply z)⟩

end SphericalCobordism
end ExoticS4.Movie
