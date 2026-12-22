module

public import ExoticS4.Lib.Movie.FoamSaddleModel
public import TauCeti.Geometry.Manifold.RegularValue.Level.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Regularity of the collared saddle

The full zero level is an embedded smooth surface. Its tangent space is
the kernel of the defining differential. The restriction of height to
that kernel has exactly one critical point, with local equation
`t = 1/2 + x*y/4` (BHPW l.597–620). The compact saddle is its restriction
to the closed thickened disk, retaining the product collars.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.FoamSaddleModel

open ExoticS4.Gl2.Blanchet Set Function Topology
open scoped ContDiff Manifold

/-- Restricting the full defining differential to planar vectors gives
exactly the differential used to exclude extra critical points
(BHPW l.597–620). -/
theorem fderiv_equation_spatial (p v : DiskPlane) (t : ℝ) :
    fderiv ℝ equation (p, t) (v, 0) = fderiv ℝ (fun q => equation (q, t)) p v := by
  have h := (contDiff_equation.differentiable (by simp) (p, t)).hasFDerivAt.comp p
    (show HasFDerivAt (fun q : DiskPlane => (q, t))
      ((ContinuousLinearMap.id ℝ DiskPlane).prod 0) p from
      (hasFDerivAt_id p).prodMk (hasFDerivAt_const t p))
  have he := congrArg (fun d : DiskPlane →L[ℝ] ℝ => d v) h.fderiv
  simpa [Function.comp_def] using he.symm

/-- The vertical derivative of the defining equation
(BHPW l.597–620). -/
theorem fderiv_equation_vertical (p : DiskPlane) (t : ℝ) :
    fderiv ℝ equation (p, t) (0, 1) =
      -(deriv timeCoefficient t * cutoff (‖p‖ ^ 2)) := by
  have h := (contDiff_equation.differentiable (by simp) (p, t)).hasFDerivAt.comp_hasDerivAt t
    (show HasDerivAt (fun s : ℝ => (p, s)) (0, 1) t from
      HasDerivAt.prodMk (hasDerivAt_const t p) (hasDerivAt_id t))
  have h' := (((contDiff_timeCoefficient.differentiable (by simp) t).hasDerivAt.mul_const
    (cutoff (‖p‖ ^ 2))).const_sub (p 0 * p 1))
  exact h.deriv.symm.trans h'.deriv

/-- The full differential is nonzero at every point of the level,
including the unique height critical point (BHPW l.597–620). -/
theorem fderiv_equation_ne_zero {z : DiskPlane × ℝ} (hz : equation z = 0) :
    fderiv ℝ equation z ≠ 0 := by
  intro hd
  have hs : fderiv ℝ (fun q => equation (q, z.2)) z.1 = 0 := by
    ext v
    rw [← fderiv_equation_spatial, hd]
    rfl
  obtain ⟨hp, ht⟩ := (spatial_critical_on_level_iff hz).mp hs
  have hv := fderiv_equation_vertical z.1 z.2
  rw [hd] at hv
  simp only [hp, ht, norm_zero, zero_pow (by decide : 2 ≠ 0),
    cutoff_inner (by norm_num : (0 : ℝ) ≤ 1 / 4),
    hasDerivAt_timeCoefficient_center.deriv, mul_one, zero_apply] at hv
  norm_num at hv

private theorem surjective_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E →L[ℝ] ℝ) (hf : f ≠ 0) : Surjective f := by
  apply (LinearMap.surjective_iff_ne_zero (f := f.toLinearMap)).mpr
  intro h
  apply hf
  ext x
  exact congrArg (fun g : E →ₗ[ℝ] ℝ => g x) h

/-- Zero is a regular value of the actual defining equation
(BHPW l.597–620). -/
theorem isRegularValue_equation :
    TauCeti.IsRegularValue 𝓘(ℝ, DiskPlane × ℝ) 𝓘(ℝ) equation 0 := by
  apply TauCeti.isRegularValue_iff.mpr
  intro z hz
  rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
  exact surjective_of_ne_zero _ (fderiv_equation_ne_zero hz)

/-- The full smooth surface before restricting to the compact
thickened disk (BHPW l.597–620). -/
abbrev Level := {z : DiskPlane × ℝ // equation z = 0}

/-- The regular-level atlas has dimension two, including at the
saddle point (BHPW l.597–620). -/
noncomputable instance levelChartedSpace : ChartedSpace (Fin 2 → ℝ) Level :=
  TauCeti.regularLevelChartedSpace
    (fun z _ => contDiff_equation.contMDiff.contMDiffAt.of_le (by simp))
    isRegularValue_equation (by simp [Module.finrank_prod])

/-- The full level is a smooth two-dimensional manifold
(BHPW l.597–620). -/
instance levelIsManifold : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ Level :=
  TauCeti.isManifold_regularLevel (by simp)
    (fun z _ => contDiff_equation.contMDiff.contMDiffAt)
    isRegularValue_equation (by simp [Module.finrank_prod])

/-- The surface is actually smoothly embedded in the thickened plane,
rather than just assigned an abstract facet type (BHPW l.597–620). -/
theorem isSmoothEmbedding_level :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, DiskPlane × ℝ) ∞
      (Subtype.val : Level → DiskPlane × ℝ) :=
  TauCeti.isSmoothEmbedding_coe_regularLevel (by simp)
    (fun z _ => contDiff_equation.contMDiff.contMDiffAt)
    isRegularValue_equation (by simp [Module.finrank_prod])

/-- Tangent vectors of the embedded surface are precisely the kernel
of its actual defining differential (BHPW l.597–620). -/
theorem tangent_range (z : Level) :
    (mfderiv 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, DiskPlane × ℝ)
      (Subtype.val : Level → DiskPlane × ℝ) z).range =
        (mfderiv 𝓘(ℝ, DiskPlane × ℝ) 𝓘(ℝ) equation z.val).ker := by
  exact TauCeti.range_mfderiv_coe_regularLevel
    (fun z _ => contDiff_equation.contMDiff.contMDiffAt.of_le (by simp))
    isRegularValue_equation (by simp [Module.finrank_prod]) z

/-- The unique saddle point belongs to the compact surface, in the
interior of the disk and of the chronological interval
(BHPW l.597–620). -/
theorem center_mem_saddle : ((0 : DiskPlane), (1 / 2 : ℝ)) ∈ saddle := by
  have ht := (timeCoefficient_eq_zero_iff (1 / 2)).mpr rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [mem_ofPred_eq, equation, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [ht]
    simp
  · norm_num [webDisk]
  · norm_num

/-- The local equation is the ordinary nondegenerate saddle, with
its original height coordinate (BHPW l.597–620). -/
theorem equation_middle {p : DiskPlane} {t : ℝ}
    (hp : ‖p‖ ^ 2 ≤ 1 / 4) (ht : t ∈ Icc (3 / 8 : ℝ) (5 / 8)) :
    equation (p, t) = 0 ↔ t = 1 / 2 + p 0 * p 1 / 4 := by
  rw [equation, cutoff_inner hp, timeCoefficient_middle ht, mul_one]
  constructor <;> intro h <;> linarith

/-- Height is critical on the actual tangent kernel if and only if
all planar derivatives vanish (BHPW l.597–620). -/
theorem height_critical_iff_spatial {z : DiskPlane × ℝ} (hz : equation z = 0) :
    (∀ v : DiskPlane × ℝ, fderiv ℝ equation z v = 0 → v.2 = 0) ↔
      fderiv ℝ (fun q => equation (q, z.2)) z.1 = 0 := by
  constructor
  · intro h
    by_contra hs
    obtain ⟨v, hv⟩ := surjective_of_ne_zero _ hs
      (-fderiv ℝ equation z (0, 1))
    have hv' : fderiv ℝ equation z (v, 1) = 0 := by
      have he : (v, (1 : ℝ)) = (v, (0 : ℝ)) + (0, 1) := by simp
      rw [he, map_add, fderiv_equation_spatial, hv, neg_add_cancel]
    exact one_ne_zero (h (v, 1) hv')
  · intro hs v hv
    have hvert : fderiv ℝ equation z (0, 1) ≠ 0 := by
      intro hzero
      apply fderiv_equation_ne_zero hz
      apply ContinuousLinearMap.ext
      intro w
      have he : w = (w.1, (0 : ℝ)) + w.2 • (0, 1) := by ext <;> simp
      rw [he, map_add, map_smul, fderiv_equation_spatial, hs, hzero]
      simp
    have he : v = (v.1, (0 : ℝ)) + v.2 • (0, 1) := by ext <;> simp
    rw [he, map_add, map_smul, fderiv_equation_spatial, hs, zero_apply,
      zero_add, smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_right hvert

/-- The only height critical point of the full embedded surface is
its central saddle point (BHPW l.597–620). -/
theorem height_critical_iff {z : DiskPlane × ℝ} (hz : equation z = 0) :
    (∀ v : DiskPlane × ℝ, fderiv ℝ equation z v = 0 → v.2 = 0) ↔
      z = (0, 1 / 2) := by
  rw [height_critical_iff_spatial hz, spatial_critical_on_level_iff hz]
  constructor
  · rintro ⟨hp, ht⟩
    exact Prod.ext hp ht
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end ExoticS4.Movie.FoamSaddleModel
