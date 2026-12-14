/- Stereographic coordinates of the framed equatorial matching closure (F l.1291–1298). -/
module

public import ExoticS4.Lib.Gluing.ArcMovieFunctoriality
public import ExoticS4.Lib.Movie.LinkPole

/-! # The equatorial matching closure in its stereographic chart -/

public noncomputable section

namespace ExoticS4.Movie.RoundedMatching

open Set Metric Function TauCeti
open scoped RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- The fourth coordinate axis gives a pole outside the equatorial circle
(F l.1291–1298). -/
def equatorialPole : LinkPole equatorialUnknot where
  point := ⟨EuclideanSpace.single 3 1, by simp⟩
  avoids := fun h => by
    have h₃ := h.1.2.2
    simp [EuclideanSpace.single] at h₃

private abbrev poleBasis : (ℝ ∙ (equatorialPole.point : E4))ᗮ ≃ₗᵢ[ℝ] E3 :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton 3
    (ne_zero_of_mem_unit_sphere equatorialPole.point)).repr

private def includeInPoleHyperplane (z : E3) : (ℝ ∙ (equatorialPole.point : E4))ᗮ :=
  ⟨!₂[z 0, z 1, z 2, 0], by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    change ⟪EuclideanSpace.single 3 (1 : ℝ), (!₂[z 0, z 1, z 2, 0] : E4)⟫ = 0
    rw [EuclideanSpace.inner_single_left]
    simp⟩

/-- Convert the standard first three coordinate axes in the pole hyperplane
to the orthonormal basis used by the sphere atlas (F l.1291–1298). -/
def equatorialPoleCoordinates (z : E3) : E3 :=
  poleBasis (includeInPoleHyperplane z)

private theorem surjective_equatorialPoleCoordinates : Surjective equatorialPoleCoordinates := by
  intro w
  let v := poleBasis.symm w
  have hv := Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.property
  change ⟪EuclideanSpace.single 3 (1 : ℝ), (v : E4)⟫ = 0 at hv
  rw [EuclideanSpace.inner_single_left] at hv
  have hlast : (v : E4) 3 = 0 := by simpa using hv
  refine ⟨!₂[(v : E4) 0, (v : E4) 1, (v : E4) 2], ?_⟩
  have he : includeInPoleHyperplane !₂[(v : E4) 0, (v : E4) 1, (v : E4) 2] = v := by
    apply Subtype.ext
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [includeInPoleHyperplane, hlast]
  exact (congrArg poleBasis he).trans (poleBasis.apply_symm_apply w)

private theorem norm_includeInPoleHyperplane (z : E3) :
    ‖(includeInPoleHyperplane z : E4)‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [includeInPoleHyperplane, Fin.sum_univ_four, Fin.sum_univ_three]

private theorem lift_equatorialPoleCoordinates (z : E3) :
    equatorialPole.lift (equatorialPoleCoordinates z) =
      (‖z‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (!₂[z 0, z 1, z 2, 0] : E4) +
        (‖z‖ ^ 2 + 4)⁻¹ • (‖z‖ ^ 2 - 4) • (equatorialPole.point : E4) := by
  rw [LinkPole.lift, stereographic'_symm_apply]
  change (‖(poleBasis.symm (poleBasis (includeInPoleHyperplane z)) : E4)‖ ^ 2 + 4)⁻¹ •
      (4 : ℝ) • (poleBasis.symm (poleBasis (includeInPoleHyperplane z)) : E4) +
      (‖(poleBasis.symm (poleBasis (includeInPoleHyperplane z)) : E4)‖ ^ 2 + 4)⁻¹ •
      (‖(poleBasis.symm (poleBasis (includeInPoleHyperplane z)) : E4)‖ ^ 2 - 4) •
      (equatorialPole.point : E4) = _
  rw [LinearIsometryEquiv.symm_apply_apply, norm_includeInPoleHyperplane]
  rfl

/-- The stereographic chart retains both ordered normal coordinates of the
equatorial unknot (F l.1276–1279, 1291–1298). -/
theorem equatorialPole_equation (z : E3) :
    equatorialPole.equation (equatorialPoleCoordinates z) =
      !₂[4 * z 2 / (‖z‖ ^ 2 + 4), (‖z‖ ^ 2 - 4) / (‖z‖ ^ 2 + 4)] := by
  rw [LinkPole.equation, equatorialUnknot_f, equatorialPole.norm_lift, inv_one, one_smul,
    lift_equatorialPoleCoordinates]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [equatorialPole, EuclideanSpace.single, div_eq_mul_inv] <;> ring

/-- In the pole hyperplane the physical round is a circle of radius two
in the plane of the first two axes (F l.1291–1298). -/
theorem equatorialPole_mem_support_iff (z : E3) :
    equatorialPoleCoordinates z ∈ equatorialPole.support ↔
      z 2 = 0 ∧ z 0 ^ 2 + z 1 ^ 2 = 4 := by
  have hzero : equatorialPoleCoordinates z ∈ equatorialPole.support ↔
      equatorialPole.equation (equatorialPoleCoordinates z) = 0 := by
    let x := equatorialPole.lift (equatorialPoleCoordinates z)
    have hn := equatorialPole.norm_lift (equatorialPoleCoordinates z)
    have hx : x ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.mpr hn
    have hn0 : x ≠ 0 := ne_zero_of_mem_unit_sphere ⟨x, hx⟩
    change x ∈ linkSupport equatorialUnknot ↔ equatorialUnknot.f x = 0
    change ((x ≠ 0 ∧ x 2 = 0 ∧ x 3 = 0) ∧ x ∈ sphere (0 : E4) 1) ↔ _
    rw [equatorialUnknot_f, hn, inv_one, one_smul, ← equatorialNormalProj_apply,
      equatorialNormalProj_eq_zero_iff]
    exact ⟨fun ⟨h, _⟩ => h.2, fun h => ⟨⟨hn0, h⟩, hx⟩⟩
  rw [hzero, equatorialPole_equation]
  have hd : ‖z‖ ^ 2 + 4 ≠ 0 := by positivity
  have hnorm : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  constructor
  · intro h
    have h₂ := congrArg (fun w : E2 => w 0) h
    have h₃ := congrArg (fun w : E2 => w 1) h
    simp only [PiLp.zero_apply] at h₂ h₃
    have hz : z 2 = 0 := by simpa [div_eq_zero_iff, hd] using h₂
    have hr : ‖z‖ ^ 2 - 4 = 0 := by simpa [div_eq_zero_iff, hd] using h₃
    rw [hnorm, hz] at hr
    exact ⟨hz, by linarith⟩
  · rintro ⟨hz, hr⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [hz, hnorm, hr]

/-- The entire carrier in the sphere atlas is the image of the plane circle
in the specified orthonormal coordinates (F l.1291–1298). -/
theorem equatorialPole_support :
    equatorialPole.support =
      equatorialPoleCoordinates '' {z : E3 | z 2 = 0 ∧ z 0 ^ 2 + z 1 ^ 2 = 4} := by
  ext w
  obtain ⟨z, rfl⟩ := surjective_equatorialPoleCoordinates w
  exact ⟨fun h => ⟨z, (equatorialPole_mem_support_iff z).mp h, rfl⟩,
    fun ⟨y, hy, he⟩ => he ▸ (equatorialPole_mem_support_iff y).mpr hy⟩

/-- The physical equatorial round contains the lift of the point `(2, 0)`
in the pole plane (F l.1291–1298). -/
theorem equatorialPole_support_nonempty : (linkSupport equatorialUnknot).Nonempty := by
  let z : E3 := !₂[2, 0, 0]
  have hz : equatorialPoleCoordinates z ∈ equatorialPole.support := by
    rw [equatorialPole_support]
    exact ⟨z, by norm_num [z], rfl⟩
  exact ⟨equatorialPole.lift (equatorialPoleCoordinates z), hz⟩

/-- The vertical transverse direction has constant ordered normal derivative on
the physical equatorial round, giving zero winding (F l.1276–1279, 1291–1298). -/
theorem equatorialPole_vertical_derivative {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 4) :
    HasDerivAt (fun t : ℝ => equatorialPole.equation
      (equatorialPoleCoordinates !₂[p.1, p.2, t])) (!₂[(1 / 2 : ℝ), 0] : E2) 0 := by
  have h : (fun t : ℝ => equatorialPole.equation
        (equatorialPoleCoordinates !₂[p.1, p.2, t])) =
      fun t : ℝ => (!₂[4 * t / (t ^ 2 + 8), t ^ 2 / (t ^ 2 + 8)] : E2) := by
    funext t
    rw [equatorialPole_equation, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [hp] <;> ring
  rw [h]
  have hs : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  have hd := hs.add_const 8
  have hn := (hasDerivAt_id (0 : ℝ)).const_mul 4
  have h0 := hn.fun_div hd (by norm_num)
  have h1 := hs.fun_div hd (by norm_num)
  have he : HasDerivAt (fun t : ℝ => ![4 * t / (t ^ 2 + 8), t ^ 2 / (t ^ 2 + 8)])
      ![(1 / 2 : ℝ), 0] 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · change HasDerivAt (fun t : ℝ => 4 * t / (t ^ 2 + 8)) (1 / 2) 0
      convert h0 using 1 <;> norm_num
    · simpa using h1
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt 0 he

end ExoticS4.Movie.RoundedMatching
