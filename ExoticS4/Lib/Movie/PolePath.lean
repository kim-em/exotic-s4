/-
A canonical lift of a specified pole path to oriented sphere charts (F l.590–598).
-/
module

public import ExoticS4.Lib.Movie.PolePlacement
public import TauCeti.Analysis.Quaternion.MulMap

/-!
# Lifting a specified pole path

Unit quaternions give a smooth choice of rotations taking a reference pole to
the specified point. Left multiplication fixes the resulting convention for
the axes. This gives one choice of placement over the pole path, while the
general transport accepts other prescribed choices of axes.
-/

public noncomputable section

namespace ExoticS4.Movie.PolePlacement

open Set Metric TauCeti
open scoped Quaternion Manifold ContDiff

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

local notation "Sphere" => sphere (0 : E4) 1
private abbrev quatCoords := Quaternion.linearIsometryEquivTuple

private def poleQuaternion (p : Sphere) : ℍ := quatCoords.symm (p : E4)

@[simp] private theorem norm_poleQuaternion (p : Sphere) : ‖poleQuaternion p‖ = 1 :=
  (quatCoords.symm.norm_map _).trans (norm_eq_of_mem_sphere p)

@[simp] private theorem poleQuaternion_star_mul_self (p : Sphere) :
    star (poleQuaternion p) * poleQuaternion p = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, norm_poleQuaternion]
  simp

@[simp] private theorem poleQuaternion_mul_star_self (p : Sphere) :
    poleQuaternion p * star (poleQuaternion p) = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_poleQuaternion]
  simp

private def poleMultiplier (p q : Sphere) : ℍ :=
  poleQuaternion q * star (poleQuaternion p)

@[simp] private theorem norm_poleMultiplier (p q : Sphere) : ‖poleMultiplier p q‖ = 1 := by
  simp [poleMultiplier, norm_mul]

private def poleMultiplierUnit (p q : Sphere) : ℍˣ :=
  Units.mk0 (poleMultiplier p q) (norm_ne_zero_iff.mp (by simp))

/-- A concrete orientation-preserving ambient rotation taking the source pole
to the target pole, by quaternionic left multiplication. -/
def quaternionRotation (p q : Sphere) : E4 ≃ₗᵢ[ℝ] E4 where
  toLinearEquiv :=
    quatCoords.symm.toLinearEquiv.trans
      (((poleMultiplierUnit p q).mulLeftLinearEquiv ℝ ℍ).trans quatCoords.toLinearEquiv)
  norm_map' x := by
    change ‖quatCoords (poleMultiplier p q * quatCoords.symm x)‖ = ‖x‖
    rw [quatCoords.norm_map, norm_mul, norm_poleMultiplier, one_mul,
      quatCoords.symm.norm_map]

private theorem quaternionRotation_apply (p q : Sphere) (x : E4) :
    quaternionRotation p q x = quatCoords (poleMultiplier p q * quatCoords.symm x) :=
  rfl

@[simp] theorem quaternionRotation_pole (p q : Sphere) :
    (quaternionRotation p q).unitSphereEquiv p = q := by
  apply Subtype.ext
  rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply, quaternionRotation_apply]
  change quatCoords ((poleQuaternion q * star (poleQuaternion p)) * poleQuaternion p) = (q : E4)
  rw [mul_assoc, poleQuaternion_star_mul_self, mul_one]
  exact quatCoords.apply_symm_apply _

@[simp] theorem quaternionRotation_self (p : Sphere) :
    quaternionRotation p p = LinearIsometryEquiv.refl ℝ E4 := by
  apply LinearIsometryEquiv.ext
  intro x
  rw [quaternionRotation_apply, poleMultiplier, poleQuaternion_mul_star_self, one_mul]
  exact quatCoords.apply_symm_apply x

@[simp] theorem quaternionRotation_symm (p q : Sphere) :
    (quaternionRotation p q).symm = quaternionRotation q p := by
  apply LinearIsometryEquiv.ext
  intro x
  apply (quaternionRotation p q).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have hmul : poleMultiplier p q * poleMultiplier q p = 1 := by
    unfold poleMultiplier
    rw [← mul_assoc, mul_assoc (poleQuaternion q), poleQuaternion_star_mul_self, mul_one,
      poleQuaternion_mul_star_self]
  simp only [quaternionRotation_apply, LinearIsometryEquiv.symm_apply_apply, ← mul_assoc,
    hmul, one_mul, LinearIsometryEquiv.apply_symm_apply]

theorem det_quaternionRotation (p q : Sphere) :
    (quaternionRotation p q).toLinearEquiv.toLinearMap.det = 1 := by
  change ((quatCoords.toLinearEquiv : ℍ →ₗ[ℝ] E4) ∘ₗ
    (ContinuousLinearMap.mul ℝ ℍ (poleMultiplier p q)).toLinearMap ∘ₗ
      (quatCoords.toLinearEquiv.symm : E4 →ₗ[ℝ] ℍ)).det = 1
  rw [LinearMap.det_conj, ← ContinuousLinearMap.det, Quaternion.det_mul_apply,
    norm_poleMultiplier, one_pow]

/-- Quaternionic correction of a moving ambient vector is jointly smooth in
both poles and the vector. This retains the full reading frame when its pole
path is changed (F l.590–598). -/
theorem contMDiff_quaternionRotation_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {p q : M → Sphere} {v : M → E4}
    (hp : ContMDiff I (𝓡 3) ∞ p) (hq : ContMDiff I (𝓡 3) ∞ q)
    (hv : ContMDiff I 𝓘(ℝ, E4) ∞ v) :
    ContMDiff I 𝓘(ℝ, E4) ∞ (fun z => quaternionRotation (p z) (q z) (v z)) :=
  let e := quatCoords.toContinuousLinearEquiv
  have hsrc := e.symm.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp hp)
  have hdst := e.symm.contDiff.contMDiff.comp (contMDiff_coe_sphere.comp hq)
  let conj : ℍ →L[ℝ] ℍ :=
    (show ℍ →ₗ[ℝ] ℍ from {
      toFun := star
      map_add' := star_add
      map_smul' := Quaternion.star_smul }).mkContinuous 1 (by simp)
  have hstar := conj.contDiff.contMDiff.comp hsrc
  have mul {f g : M → ℍ} (hf : ContMDiff I 𝓘(ℝ, ℍ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℍ) ∞ g) :
      ContMDiff I 𝓘(ℝ, ℍ) ∞ (fun z => f z * g z) :=
    ((ContinuousLinearMap.mul ℝ ℍ).contDiff.contMDiff.comp hf).clm_apply hg
  e.contDiff.contMDiff.comp (mul (mul hdst hstar) (e.symm.contDiff.contMDiff.comp hv))

private theorem contMDiff_unitSphere_quaternionRotation {S : TopologicalSpace.Opens ℝ}
    {p q : S × Sphere → Sphere}
    (hp : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ p)
    (hq : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞ q) :
    ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 3)) (𝓡 3) ∞
      (fun z : S × Sphere => (quaternionRotation (p z) (q z)).unitSphereEquiv z.2) := by
  let Q := fun z : S × Sphere => (quaternionRotation (p z) (q z)).unitSphereEquiv z.2
  have hQ : (fun z => (Q z : E4)) = (fun z => quaternionRotation (p z) (q z) z.2) :=
    funext fun z => LinearIsometryEquiv.coe_unitSphereEquiv_apply _ _
  have h : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 3)) 𝓘(ℝ, E4) ∞ (fun z => (Q z : E4)) := by
    rw [hQ]
    exact contMDiff_quaternionRotation_apply hp hq (contMDiff_coe_sphere.comp contMDiff_snd)
  exact h.codRestrict_sphere (fun z => (Q z).property)

/-- Lift a specified smooth pole path by quaternionic left multiplication.
The chart at the reference pole has its original axes whenever the path returns
there. A chart motion specified separately may use different axes. -/
def ofSpherePath {S : TopologicalSpace.Opens ℝ} (p : Sphere) (γ : S → Sphere)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) : PolePlacement S where
  motion :=
    { toFun := fun z => (z.1, (quaternionRotation p (γ z.1)).unitSphereEquiv z.2)
      invFun := fun z => (z.1, (quaternionRotation p (γ z.1)).symm.unitSphereEquiv z.2)
      left_inv := fun z => Prod.ext rfl (Subtype.ext (by
        simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
          LinearIsometryEquiv.symm_apply_apply]))
      right_inv := fun z => Prod.ext rfl (Subtype.ext (by
        simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
          LinearIsometryEquiv.apply_symm_apply]))
      contMDiff_toFun := contMDiff_fst.prodMk
        (contMDiff_unitSphere_quaternionRotation contMDiff_const (hγ.comp contMDiff_fst))
      contMDiff_invFun := contMDiff_fst.prodMk (by
        simp only [quaternionRotation_symm]
        exact contMDiff_unitSphere_quaternionRotation (hγ.comp contMDiff_fst) contMDiff_const) }
  fst_motion _ := rfl

@[simp] theorem ofSpherePath_pole {S : TopologicalSpace.Opens ℝ} (p : Sphere)
    (γ : S → Sphere) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (t : S) :
    (ofSpherePath p γ hγ).pole p t = γ t :=
  quaternionRotation_pole p (γ t)

/-- The full chart motion with the selected quaternionic axes. -/
theorem ofSpherePath_motion {S : TopologicalSpace.Opens ℝ} (p : Sphere)
    (γ : S → Sphere) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (t : S) (x : Sphere) :
    (ofSpherePath p γ hγ).motion (t, x) = (t, (quaternionRotation p (γ t)).unitSphereEquiv x) :=
  Prod.ext ((ofSpherePath p γ hγ).fst_motion (t, x)) rfl

/-- The lift of the supplied pole path preserves the outward sphere orientation. -/
theorem ofSpherePath_preserves_orientation {S : TopologicalSpace.Opens ℝ} (p : Sphere)
    (γ : S → Sphere) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (t : S) (x : Sphere) :
    let o := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.sphereOrientation
    Manifold.Orientation.IsOrientationPreservingAt o o
      (fun y => ((ofSpherePath p γ hγ).motion (t, y)).2) x :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation.isOrientationPreservingAt_unitSphereEquiv
    (e := quaternionRotation p (γ t)) (by rw [det_quaternionRotation]; exact zero_lt_one) x

/-- At a return to the reference pole, this choice of lift returns the entire chart. -/
theorem ofSpherePath_returns {S : TopologicalSpace.Opens ℝ} (p : Sphere)
    (γ : S → Sphere) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (t : S) (ht : γ t = p)
    (x : Sphere) : (ofSpherePath p γ hγ).motion (t, x) = (t, x) := by
  change (t, (quaternionRotation p (γ t)).unitSphereEquiv x) = (t, x)
  rw [ht, quaternionRotation_self]
  exact Prod.ext rfl (Subtype.ext (by simp))


/-- The moving chart and the built-in stereographic chart at the current
pole differ by the explicit linear isometry of spatial axes. -/
theorem ofSpherePath_project_standard {S : TopologicalSpace.Opens ℝ} (p : Sphere)
    (γ : S → Sphere) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (t : S) (x : Sphere) :
    stereographic' 3 (γ t) x =
      (quaternionRotation p (γ t)).toLinearIsometry.stereographicModelMap p
        ((ofSpherePath p γ hγ).project p (t, x)) := by
  let R := quaternionRotation p (γ t)
  have hPole : R.toLinearIsometry.unitSphereMap p = γ t := by
    apply Subtype.ext
    simpa only [LinearIsometry.coe_unitSphereMap_apply,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply, LinearIsometryEquiv.coe_toLinearIsometry, R]
      using congrArg (Subtype.val : Sphere → E4) (quaternionRotation_pole p (γ t))
  have hPoint : R.toLinearIsometry.unitSphereMap (R.symm.unitSphereEquiv x) = x := by
    apply Subtype.ext
    simpa only [LinearIsometry.coe_unitSphereMap_apply,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply, LinearIsometryEquiv.coe_toLinearIsometry]
      using R.apply_symm_apply x.val
  have h := R.toLinearIsometry.stereographic'_unitSphereMap (n := 3) (m := 3)
    p (R.symm.unitSphereEquiv x)
  rw [hPole, hPoint] at h
  exact h

end ExoticS4.Movie.PolePlacement
