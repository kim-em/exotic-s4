module

public import ExoticS4.Lib.Movie.ExceptionalModel
public import ExoticS4.Lib.Movie.FramedBranchModels

/-!
# Relative normal coordinates for exceptional movie models

F l.596–601 and Bar–Natan Figures 11–13. Each individual source chart
is the zero section of two ordered defining coordinates. A small supported
ambient motion transports the full normal map, including off the carrier.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.ExceptionalModel

open Set Function TauCeti
open ExceptionalQuadruple (Plane)
open scoped ContDiff Manifold Topology

/-- A framed model of one actual sheet. The source coordinates in the tube
can be reordered from the coordinates used in the incidence calculation. -/
structure FramedSheet (sheet : ℝ → Plane → FlagAmbientSpace) where
  /-- The ordered normal frame is the second inverse tube coordinate. -/
  tube : ℝ → (Plane × Plane) ≃ₘ[ℝ] FlagAmbientSpace
  /-- Change of the order of the two source coordinates. -/
  source : Plane ≃ Plane
  /-- Exact equality with the original sheet in the model catalogue. -/
  center : ∀ s p, tube s (source p, 0) = sheet s p
  /-- The explicit infinitesimal displacement in the ambient chart. -/
  displacement : FlagAmbientSpace → FlagAmbientSpace
  smooth_displacement : ContDiff ℝ ∞ displacement
  /-- The model displacement transports the entire ordered defining map. -/
  pullback : ∀ s z,
    ((tube s).symm (z + s • displacement z)).2 = ((tube 0).symm z).2

namespace FramedSheet

variable {sheet : ℝ → Plane → FlagAmbientSpace}

/-- The actual defining map, with ordered normal coordinates. -/
def normal (M : FramedSheet sheet) (s : ℝ) (z : FlagAmbientSpace) : Plane :=
  ((M.tube s).symm z).2

/-- The defining map in each ambient chart is smooth. -/
theorem smooth_normal (M : FramedSheet sheet) (s : ℝ) : ContDiff ℝ ∞ (M.normal s) :=
  contDiff_snd.comp (M.tube s).symm.contMDiff.contDiff

/-- Both normal directions remain independent on the entire chart. -/
theorem surjective_fderiv_normal (M : FramedSheet sheet) (s : ℝ) (z : FlagAmbientSpace) :
    Surjective (fderiv ℝ (M.normal s) z) :=
  ProjectionBranch.HeightGraph.surjective_fderiv_tubeNormal (M.tube s) z

/-- The ordered normal equation cuts out exactly the actual sheet. -/
theorem normal_eq_zero_iff (M : FramedSheet sheet) (s : ℝ) (z : FlagAmbientSpace) :
    M.normal s z = 0 ↔ z ∈ range (sheet s) := by
  constructor
  · intro h
    refine ⟨M.source.symm ((M.tube s).symm z).1, ?_⟩
    rw [← M.center, M.source.apply_symm_apply]
    have heq : (((M.tube s).symm z).1, (0 : Plane)) = (M.tube s).symm z :=
      Prod.ext rfl h.symm
    exact (congrArg (M.tube s) heq).trans ((M.tube s).apply_symm_apply z)
  · rintro ⟨p, rfl⟩
    rw [← M.center]
    exact congrArg Prod.snd ((M.tube s).symm_apply_apply (M.source p, 0))

/-- A relative motion is exact on the compact core, supported in the
prescribed open region, and preserves the full defining map there. -/
theorem exists_supportedMotion (M : FramedSheet sheet)
    {A U : Set FlagAmbientSpace} (hA : IsCompact A) (hU : IsOpen U)
    (hAU : A ∩ tsupport M.displacement ⊆ U) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ‖s‖ < ε →
      ∃ Ψ : Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace,
        (∃ K : Set FlagAmbientSpace, IsCompact K ∧ ∀ t z, z ∉ K → Ψ (t, z) = z) ∧
        (∀ t z, z ∉ U → Ψ (t, z) = z) ∧
        ∀ (t : unitInterval) z, z ∈ A →
          M.normal ((unitInterval.smoothTransition t : ℝ) * s) (Ψ (t, z)) = M.normal 0 z := by
  obtain ⟨ε, hε, hmotion⟩ := ProjectionBranch.HeightGraph.exists_supportedDisplacement
    M.smooth_displacement hA hU hAU
  refine ⟨ε, hε, fun s hs => ?_⟩
  obtain ⟨Ψ, K, hK, hout, hfix, hΨ⟩ := hmotion s hs
  exact ⟨Ψ, ⟨K, hK, hout⟩, hfix, fun t z hz => (hΨ t z hz).symm ▸ M.pullback _ z⟩

/-- A finite family of independently supported sheets has a single ambient
motion pulling back every ordered defining map on its compact chart core.
The open support regions separate the actual lifts, even if the projections
coincide. This also works for the two sites of a distant exchange. -/
theorem exists_simultaneousSupportedMotion {I : Type*} [Finite I]
    {sheets : I → ℝ → Plane → FlagAmbientSpace} (M : ∀ i, FramedSheet (sheets i))
    {A U : I → Set FlagAmbientSpace} (hA : ∀ i, IsCompact (A i)) (hU : ∀ i, IsOpen (U i))
    (hAU : ∀ i, A i ⊆ U i) (hsep : Pairwise fun i j => Disjoint (U i) (U j)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : ℝ, ‖s‖ < ε →
      ∃ Ψ : Diffeotopy 𝓘(ℝ, FlagAmbientSpace) ∞ FlagAmbientSpace,
        (∃ K : Set FlagAmbientSpace, IsCompact K ∧ ∀ t z, z ∉ K → Ψ (t, z) = z) ∧
        (∀ t z, z ∉ ⋃ i, U i → Ψ (t, z) = z) ∧
        ∀ (t : unitInterval) i z, z ∈ A i →
          (M i).normal ((unitInterval.smoothTransition t : ℝ) * s) (Ψ (t, z)) =
            (M i).normal 0 z := by
  classical
  let := Fintype.ofFinite I
  choose ρ hρ _ hone _ hsupp using fun i => (hA i).exists_contDiff_cutoff (hU i) (hAU i)
  let v (z : FlagAmbientSpace) : FlagAmbientSpace := ∑ i, ρ i z • (M i).displacement z
  have hv : ContDiff ℝ ∞ v :=
    ContDiff.sum fun i _ => (hρ i).smul (M i).smooth_displacement
  have hvA (i : I) (z : FlagAmbientSpace) (hz : z ∈ A i) : v z = (M i).displacement z := by
    change (∑ j, ρ j z • (M j).displacement z) = _
    rw [Finset.sum_eq_single i]
    · have hz1 : ρ i z = 1 := interior_subset (hone i hz)
      rw [hz1, one_smul]
    · intro j _ hji
      have hzj : z ∉ tsupport (ρ j) :=
        fun h => (Set.disjoint_left.mp (hsep hji)) (hsupp j h) (hAU i hz)
      rw [image_eq_zero_of_notMem_tsupport hzj, zero_smul]
    · simp
  have hsub : (⋃ i, A i) ∩ tsupport v ⊆ ⋃ i, U i :=
    inter_subset_left.trans (iUnion_mono hAU)
  obtain ⟨ε, hε, hmotion⟩ := ProjectionBranch.HeightGraph.exists_supportedDisplacement
    hv (isCompact_iUnion hA) (isOpen_iUnion hU) hsub
  refine ⟨ε, hε, fun s hs => ?_⟩
  obtain ⟨Ψ, K, hK, hout, hfix, hΨ⟩ := hmotion s hs
  refine ⟨Ψ, ⟨K, hK, hout⟩, hfix, fun t i z hz => ?_⟩
  have hmove := hΨ t z (mem_iUnion.mpr ⟨i, hz⟩)
  exact (hmove.trans (congrArg (fun w => z + ((unitInterval.smoothTransition t : ℝ) * s) • w)
    (hvA i z hz))).symm ▸ (M i).pullback _ z

/-- Translate the normal fibers of a graph with its source coordinates fixed. -/
def graphShear (g : Plane → Plane) (hg : ContDiff ℝ ∞ g) :
    (Plane × Plane) ≃ₘ[ℝ] (Plane × Plane) where
  toEquiv :=
    { toFun := fun p => (p.1, p.2 + g p.1)
      invFun := fun p => (p.1, p.2 - g p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  contMDiff_toFun := contMDiff_iff_contDiff.mpr (by
    change ContDiff ℝ ∞ (fun p : Plane × Plane => (p.1, p.2 + g p.1))
    fun_prop)
  contMDiff_invFun := contMDiff_iff_contDiff.mpr (by
    change ContDiff ℝ ∞ (fun p : Plane × Plane => (p.1, p.2 - g p.1))
    fun_prop)

/-- The parameter-dependent tube of an affine family of graphs. -/
def graphTube (e : FlagAmbientSpace ≃L[ℝ] (Plane × Plane))
    (base velocity : Plane → Plane) (hb : ContDiff ℝ ∞ base) (hv : ContDiff ℝ ∞ velocity)
    (s : ℝ) : (Plane × Plane) ≃ₘ[ℝ] FlagAmbientSpace :=
  (graphShear (fun p => base p + s • velocity p) (hb.add (hv.const_smul s))).trans
    e.symm.toDiffeomorph

/-- Construct the actual framed model for a graph that varies affinely in
its two normal coordinates. Both the tube and the displacement are explicit. -/
def ofGraph (e : FlagAmbientSpace ≃L[ℝ] (Plane × Plane)) (source : Plane ≃ Plane)
    (base velocity : Plane → Plane) (hb : ContDiff ℝ ∞ base) (hv : ContDiff ℝ ∞ velocity) :
    FramedSheet (fun s p => e.symm (source p, base (source p) + s • velocity (source p))) where
  tube := graphTube e base velocity hb hv
  source := source
  center := by
    intro s p
    change e.symm (source p, 0 + (base (source p) + s • velocity (source p))) = _
    simp
  displacement := fun z => e.symm (0, velocity (e z).1)
  smooth_displacement := e.symm.contDiff.comp
    (contDiff_const.prodMk (hv.comp (contDiff_fst.comp e.contDiff)))
  pullback := by
    intro s z
    let w := z + s • e.symm (0, velocity (e z).1)
    change (e w).2 - (base (e w).1 + s • velocity (e w).1) =
      (e z).2 - (base (e z).1 + (0 : ℝ) • velocity (e z).1)
    simp [w, map_add, map_smul, add_sub_add_right_eq_sub]

/-- Transport a framed chart along an equality of its exact sheet formula. -/
def cast {sheet' : ℝ → Plane → FlagAmbientSpace} (M : FramedSheet sheet)
    (h : sheet = sheet') : FramedSheet sheet' := h ▸ M

/-- Equip a stationary model with no displacement. -/
def stationary (M : FramedSheet sheet) :
    FramedSheet (fun _ p => sheet 0 p) where
  tube := fun _ => M.tube 0
  source := M.source
  center := fun _ => M.center 0
  displacement := fun _ => 0
  smooth_displacement := contDiff_const
  pullback := by simp

/-- A constant ambient translation is a smooth equivalence. -/
def translation (v : FlagAmbientSpace) : FlagAmbientSpace ≃ₘ[ℝ] FlagAmbientSpace where
  toEquiv :=
    { toFun := fun z => z + v
      invFun := fun z => z - v
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  contMDiff_toFun := contMDiff_iff_contDiff.mpr (contDiff_id.add contDiff_const)
  contMDiff_invFun := contMDiff_iff_contDiff.mpr (contDiff_id.sub contDiff_const)

/-- Translate a stationary model while pulling its ordered normals along the
whole ambient translation. This is used for the distant exchanges. -/
def translate (M : FramedSheet sheet) (base velocity : FlagAmbientSpace) :
    FramedSheet (fun s p => sheet 0 p + (base + s • velocity)) where
  tube s := (M.tube 0).trans (translation (base + s • velocity))
  source := M.source
  center := by
    intro s p
    change M.tube 0 (M.source p, 0) + _ = _
    rw [M.center]
  displacement := fun _ => velocity
  smooth_displacement := contDiff_const
  pullback := by
    intro s z
    change ((M.tube 0).symm ((z + s • velocity) - (base + s • velocity))).2 =
      ((M.tube 0).symm (z - (base + (0 : ℝ) • velocity))).2
    simp [add_sub_add_right_eq_sub]

end FramedSheet

end ExoticS4.Movie.ExceptionalModel
