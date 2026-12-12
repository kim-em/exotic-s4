import ExoticS4.Paper.Manifold.FourPlatComponents
import ExoticS4.Paper.Manifold.SatelliteCompanionExterior
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.ContMDiff.Prod
import TauCeti.Geometry.Manifold.TubularNeighborhood.Euclidean
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Smooth normal frames for the satellite knots

For the curves in X l.947–961, smoothly varying coordinates on the normal discs
are needed away from the core as well as on it. We use the transverse-vector
construction of Tau Ceti's `SolidTorusNeighborhood.Basic` and retain smoothness
of the frame. The velocity is smooth by descent along the angular covering.
-/

open TauCeti Set Topology Manifold Function Metric WithLp
open scoped Manifold ContDiff Matrix RealInnerProductSpace

noncomputable section

namespace ExoticS4.KnotBar.Satellite.NormalFraming

/-- Euclidean coordinates of the stereographic image of a sphere knot. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

private def velocity (f : Circle → Space) (z : Circle) : Space :=
  deriv (fun t ↦ f (z * Circle.exp t)) 0

private theorem velocity_exp (f : Circle → Space) (t : ℝ) :
    velocity f (Circle.exp t) = deriv (f ∘ Circle.exp) t := by
  rw [velocity]
  simp_rw [← Circle.exp_add]
  simpa using deriv_comp_const_add (f ∘ Circle.exp) t 0

private theorem velocity_smooth {f : Circle → Space} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (velocity f) := by
  have he : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) ∞ Circle.exp := isLocalDiffeomorphAt_circleExp
  apply (he.contMDiff_comp_iff Circle.exp_surjective le_rfl).mp
  have h : ContDiff ℝ (∞ + 1) (f ∘ Circle.exp) :=
    contMDiff_iff_contDiff.mp (hf.comp contMDiff_circleExp)
  rw [show velocity f ∘ Circle.exp = deriv (f ∘ Circle.exp) from funext (velocity_exp f)]
  exact h.deriv'.contMDiff

private theorem normalize_smooth {w : Circle → Space}
    (hw : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ w) (hne : ∀ z, w z ≠ 0) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z ↦ ‖w z‖⁻¹ • w z) := by
  have hn : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun z ↦ ‖w z‖) :=
    fun z ↦ (contDiffAt_norm ℝ (hne z)).contMDiffAt.comp z (hw z)
  exact fun z ↦ (((contDiffAt_inv ℝ (norm_ne_zero_iff.mpr (hne z))).contMDiffAt.comp z (hn z)).smul (hw z))

private theorem cross_smooth {f g : Circle → Space}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f) (hg : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ g) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z ↦ toLp 2 (ofLp (f z) ⨯₃ ofLp (g z))) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  have hc : ContDiff ℝ ∞ (fun q : Space × Space ↦ toLp 2 (ofLp q.1 ⨯₃ ofLp q.2)) := by
    apply e.symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    have h₁ (i : Fin 3) : ContDiff ℝ ∞ (fun q : Space × Space ↦ ofLp q.1 i) :=
      (PiLp.proj 2 (𝕜 := ℝ) (β := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp contDiff_fst
    have h₂ (i : Fin 3) : ContDiff ℝ ∞ (fun q : Space × Space ↦ ofLp q.2 i) :=
      (PiLp.proj 2 (𝕜 := ℝ) (β := fun _ : Fin 3 ↦ ℝ) i).contDiff.comp contDiff_snd
    fin_cases i
    · exact ((h₁ 1).mul (h₂ 2)).sub ((h₁ 2).mul (h₂ 1))
    · exact ((h₁ 2).mul (h₂ 0)).sub ((h₁ 0).mul (h₂ 2))
    · exact ((h₁ 0).mul (h₂ 1)).sub ((h₁ 1).mul (h₂ 0))
  exact (contMDiff_prod_modelWithCornersSelf_iff.mpr hc.contMDiff).comp (hf.prodMk hg)

/-- A pair of smooth orthonormal coordinates on the moving Euclidean normal planes.
The last field gives the inverse coordinates by inner products. -/
structure Frame (f : Circle → Space) where
  /-- First orthonormal normal direction. -/
  first : Circle → Space
  /-- Second orthonormal normal direction. -/
  second : Circle → Space
  smooth_first : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ first
  smooth_second : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ second
  norm_first : ∀ z, ‖first z‖ = 1
  norm_second : ∀ z, ‖second z‖ = 1
  orthogonal : ∀ z, ⟪first z,second z⟫ = 0
  normal_iff : ∀ z v, v ∈ normalSubspace (𝓡 1) f z ↔
    v = ⟪first z,v⟫ • first z + ⟪second z,v⟫ • second z

/-- A smooth immersed circle in Euclidean three-space has a smooth orthonormal normal frame. -/
theorem exists_frame {f : Circle → Space} (hf : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ f)
    (hi : ∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, Space) f z)) : Nonempty (Frame f) := by
  have ht (z) : velocity f z ≠ 0 ∧ ∀ v, v ∈ normalSubspace (𝓡 1) f z ↔ ⟪velocity f z,v⟫ = 0 := by
    obtain ⟨t,rfl⟩ := Circle.exp_surjective z
    obtain ⟨hne,hr⟩ := deriv_comp_circleExp_ne_zero_and_range_mfderiv (hi (Circle.exp t))
    rw [velocity_exp]
    exact ⟨hne,fun _ ↦ by rw [normalSubspace,hr,Submodule.mem_orthogonal_singleton_iff_inner_right]⟩
  let F : ℝ × ℝ → Space := fun q ↦ q.1 • velocity f (Circle.exp q.2)
  have hγ : ContDiff ℝ ∞ (velocity f ∘ Circle.exp) :=
    contMDiff_iff_contDiff.mp ((velocity_smooth hf).comp contMDiff_circleExp)
  have hF : Differentiable ℝ F := by
    change Differentiable ℝ (fun q : ℝ × ℝ ↦ q.1 • (velocity f ∘ Circle.exp) q.2)
    have h₁ : Differentiable ℝ (Prod.fst : ℝ × ℝ → ℝ) := differentiable_fst
    have h₂ : Differentiable ℝ (Prod.snd : ℝ × ℝ → ℝ) := differentiable_snd
    exact h₁.smul ((hγ.differentiable (by simp)).comp h₂)
  obtain ⟨a,ha⟩ := (hF.dense_compl_range_of_finrank_lt_finrank (by simp [Space])).nonempty
  have htrans (z) : a ∉ ℝ ∙ velocity f z := by
    obtain ⟨t,rfl⟩ := Circle.exp_surjective z
    rintro h
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp h
    exact ha ⟨(r,t),hr⟩
  let u := fun z ↦ ‖velocity f z‖⁻¹ • velocity f z
  have hu := normalize_smooth (velocity_smooth hf) (fun z ↦ (ht z).1)
  have hunit (z) : ‖u z‖ = 1 := norm_smul_inv_norm (ht z).1
  let v : Circle → Space := fun z ↦ a - ⟪u z,a⟫ • u z
  have hv (z) : v z ≠ 0 := fun h ↦ htrans z <| by
    exact (sub_eq_zero.mp h) ▸ Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _))
  have hvsm : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ v := by
    have hinner : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun z ↦ ⟪u z,a⟫) :=
      (contMDiff_prod_modelWithCornersSelf_iff.mpr (contDiff_inner (𝕜 := ℝ)).contMDiff).comp
        (hu.prodMk contMDiff_const)
    exact contMDiff_const.sub (hinner.smul hu)
  let n₁ := fun z ↦ ‖v z‖⁻¹ • v z
  have hn₁ := normalize_smooth hvsm hv
  have hunit₁ (z) : ‖n₁ z‖ = 1 := norm_smul_inv_norm (hv z)
  have hperp (z) : ⟪u z,n₁ z⟫ = 0 := by
    simp [n₁,v,real_inner_smul_right,inner_sub_right,hunit z]
  let n₂ := fun z ↦ toLp 2 (ofLp (u z) ⨯₃ ofLp (n₁ z))
  have hc (z) := cross_orthonormal (hunit z) (hunit₁ z) (hperp z)
  refine ⟨⟨n₁,n₂,hn₁,cross_smooth hu hn₁,hunit₁,fun z ↦ (hc z).1,fun z ↦ (hc z).2.2.1,?_⟩⟩
  intro z w
  rw [← (hc z).2.2.2 w,(ht z).2]
  simp [u,real_inner_smul_left,(ht z).1]

namespace Frame

variable {f : Circle → Space} (F : Frame f)

/-- Normal disc coordinates for every complex displacement, before choosing a common tube radius. -/
def displacement (q : Circle × ℂ) : Space :=
  q.2.re • F.first q.1 + q.2.im • F.second q.1

theorem smooth_displacement :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Space) ∞ F.displacement :=
  ((Complex.reCLM.contDiff.contMDiff.comp contMDiff_snd).smul (F.smooth_first.comp contMDiff_fst)).add
    ((Complex.imCLM.contDiff.contMDiff.comp contMDiff_snd).smul (F.smooth_second.comp contMDiff_fst))

/-- Inner-product coordinates of an ambient vector in the oriented normal frame. -/
def coordinates (q : Circle × Space) : ℂ :=
  ⟨⟪F.first q.1,q.2⟫,⟪F.second q.1,q.2⟫⟩

theorem smooth_coordinates :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, Space)) 𝓘(ℝ, ℂ) ∞ F.coordinates := by
  have hins (g : Circle → Space) (hg : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ g) :
      ContMDiff ((𝓡 1).prod 𝓘(ℝ, Space)) 𝓘(ℝ) ∞ (fun q : Circle × Space ↦ ⟪g q.1,q.2⟫) :=
    (contMDiff_prod_modelWithCornersSelf_iff.mpr (contDiff_inner (𝕜 := ℝ)).contMDiff).comp
      ((hg.comp contMDiff_fst).prodMk contMDiff_snd)
  exact (contMDiff_prod_modelWithCornersSelf_iff.mpr Complex.equivRealProdCLM.symm.contDiff.contMDiff).comp
    ((hins F.first F.smooth_first).prodMk (hins F.second F.smooth_second))

theorem coordinates_displacement (z : Circle) (w : ℂ) :
    F.coordinates (z,F.displacement (z,w)) = w := by
  have h : ⟪F.second z,F.first z⟫ = 0 := (real_inner_comm _ _).trans (F.orthogonal z)
  apply Complex.ext <;> simp [coordinates,displacement,inner_add_right,real_inner_smul_right,
    F.norm_first,F.norm_second,F.orthogonal,h]

theorem norm_displacement (z : Circle) (w : ℂ) : ‖F.displacement (z,w)‖ = ‖w‖ := by
  have hc := F.coordinates_displacement z w
  have h₁ : ⟪F.first z,F.displacement (z,w)⟫ = w.re := congrArg Complex.re hc
  have h₂ : ⟪F.second z,F.displacement (z,w)⟫ = w.im := congrArg Complex.im hc
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    Complex.sq_norm,Complex.normSq_apply]
  conv_lhs => lhs; rw [displacement]
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,h₁,h₂]

/-- The angular coordinates recover every normal vector. -/
theorem displacement_coordinates (z : Circle) (v : Space) (hv : v ∈ normalSubspace (𝓡 1) f z) :
    F.displacement (z,F.coordinates (z,v)) = v :=
  ((F.normal_iff z v).mp hv).symm

theorem displacement_mem (z : Circle) (w : ℂ) :
    F.displacement (z,w) ∈ normalSubspace (𝓡 1) f z := by
  apply (F.normal_iff z _).mpr
  change F.displacement (z,w) = F.displacement (z,F.coordinates (z,F.displacement (z,w)))
  rw [F.coordinates_displacement]

end Frame

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-- A fixed stereographic chart containing the entire knot admits a smooth orthonormal
frame along its projected parametrization. -/
theorem frame_in_chart (K : SmoothCircleEmbedding (𝓡 3) CompanionSphere)
    (p : CompanionSphere) (hp : p ∉ range K) :
    Nonempty (Frame ((stereographic' 3 p) ∘ K)) := by
  let c := extChartAt (𝓡 3) (-p)
  have hc : c = (stereographic' 3 p).toPartialEquiv := by
    simp only [c, extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, chartAt_sphere, neg_neg]
  have hs (z) : K z ∈ c.source := by
    rw [hc,stereographic'_source]
    exact fun h ↦ hp ⟨z,(mem_singleton_iff.mp h)⟩
  have hd (z) : ContMDiffAt (𝓡 3) 𝓘(ℝ, Space) ∞ c (K z) :=
    contMDiffAt_extChartAt' (by simpa only [c,extChartAt_source] using hs z)
  change Nonempty (Frame ((stereographic' 3 p).toPartialEquiv ∘ K))
  rw [← hc]
  apply exists_frame (fun z ↦ (hd z).comp z (K.contMDiff z))
  intro z
  rw [mfderiv_comp z ((hd z).mdifferentiableAt (by simp)) (K.contMDiff.mdifferentiableAt (by simp))]
  exact (isInvertible_mfderiv_extChartAt (hs z)).injective.comp (K.isImmersion.mfderiv_injective (by simp) z)

/-- Every sphere knot has at least one such full-knot chart. -/
theorem exists_stereographic_frame (K : SmoothCircleEmbedding (𝓡 3) CompanionSphere) :
    ∃ pole : CompanionSphere, pole ∉ range K ∧
      Nonempty (Frame ((stereographic' 3 pole) ∘ K)) := by
  obtain ⟨p,hp⟩ := exists_notMem_range_circle_sphere (by omega) (K.contMDiff.mdifferentiable (by simp))
  exact ⟨p,hp,frame_in_chart K p hp⟩

/-- Both link components have smooth normal frames in their common, specified four-plat
chart. -/
theorem fourPlat_frame (i : Fin 2) :
    Nonempty (Frame ((stereographic' 3 FourPlat.north) ∘ FourPlat.link i)) := by
  apply frame_in_chart
  rintro ⟨z,hz⟩
  have hn : FourPlat.north ∉ range FourPlat.chart := by simp [FourPlat.range_chart]
  apply hn
  fin_cases i
  · exact ⟨FourPlat.strand z,hz⟩
  · exact ⟨FourPlat.crossing z,hz⟩

end ExoticS4.KnotBar.Satellite.NormalFraming
