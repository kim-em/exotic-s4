/-
Compatible torus frames on the strips of the four polygon circuits.
-/
module

public import ExoticS4.Paper.Manifold.PolygonCircuits
public import ExoticS4.Paper.Manifold.PolygonCap
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coordinate frames for the polygon caps

At a cut with matrices `L ++ R` in product order, apply the product of the
remaining matrices `L`. Across the next strip this gives the same torus
coordinate before and after its monomial match. Both final frames are the
identity, so a stationary point in this coordinate defines the cap
meridian of X l.701–709.
-/

public section

open scoped Matrix Manifold ContDiff

open Set

namespace ExoticS4.KnotBar.PolygonCap

/-- The monomial map on the two unit-circle factors. -/
noncomputable def torusMonomial (A : Matrix (Fin 2) (Fin 2) ℤ) (p : Torus) : Torus :=
  (p.1 ^ A 0 0 * p.2 ^ A 0 1, p.1 ^ A 1 0 * p.2 ^ A 1 1)

/-- The unit-circle formula is the restriction of the complex monomial map. -/
theorem torusMonomial_coe (A : Matrix (Fin 2) (Fin 2) ℤ) (p : Torus) :
    (((torusMonomial A p).1 : ℂ), ((torusMonomial A p).2 : ℂ)) =
      monomial A ((p.1 : ℂ), (p.2 : ℂ)) := by
  simp [torusMonomial, monomial]

/-- Exponent multiplication is strict on the actual unit torus. -/
theorem torusMonomial_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) (p : Torus) :
    torusMonomial (A * B) p = torusMonomial A (torusMonomial B p) := by
  have h := monomial_mul A B (p := ((p.1 : ℂ), (p.2 : ℂ)))
    ⟨p.1.coe_ne_zero, p.2.coe_ne_zero⟩
  rw [← torusMonomial_coe (A * B) p, ← torusMonomial_coe B p,
    ← torusMonomial_coe A (torusMonomial B p)] at h
  exact Prod.ext (Circle.ext (congrArg Prod.fst h)) (Circle.ext (congrArg Prod.snd h))

/-- The identity exponent matrix fixes the unit torus. -/
@[simp] theorem torusMonomial_one (p : Torus) : torusMonomial 1 p = p := by
  simp [torusMonomial]

/-- Every torus monomial is continuous. -/
theorem continuous_torusMonomial (A : Matrix (Fin 2) (Fin 2) ℤ) : Continuous (torusMonomial A) :=
  (((continuous_zpow _).comp continuous_fst).mul ((continuous_zpow _).comp continuous_snd)).prodMk
    (((continuous_zpow _).comp continuous_fst).mul ((continuous_zpow _).comp continuous_snd))

attribute [local instance] finrank_real_complex_fact'

/-- Complex multiplication is smooth in the real chart used by the torus maps. -/
local instance polygonContMDiffMul : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    rw [contMDiff_iff]
    exact ⟨continuous_mul, fun _ _ ↦ contDiff_mul.contDiffOn⟩

private theorem contMDiff_torus_exponents (a b : ℤ) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      (fun p : Torus ↦ (p.1 : ℂ) ^ a * (p.2 : ℂ) ^ b) := by
  have hCircle : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun u : Circle ↦ (u : ℂ)) :=
    contMDiff_coe_sphere (n := 1)
  have hpow (m : ℤ) : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z : ℂ ↦ z ^ m) {z | z ≠ 0} :=
    (contDiffOn_zpow contDiff_id.contDiffOn (fun _ hz ↦ hz) m).contMDiffOn
  exact ((hpow a).comp_contMDiff (hCircle.comp contMDiff_fst) (fun p ↦ p.1.coe_ne_zero)).mul
    ((hpow b).comp_contMDiff (hCircle.comp contMDiff_snd) (fun p ↦ p.2.coe_ne_zero))

/-- Each torus monomial is smooth in the product circle atlas. -/
theorem contMDiff_torusMonomial (A : Matrix (Fin 2) (Fin 2) ℤ) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (torusMonomial A) := by
  have h₁ : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ (fun p : Torus ↦ (torusMonomial A p).1) := by
    apply ContMDiff.codRestrict_sphere
    exact contMDiff_torus_exponents (A 0 0) (A 0 1)
  have h₂ : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ (fun p : Torus ↦ (torusMonomial A p).2) := by
    apply ContMDiff.codRestrict_sphere
    exact contMDiff_torus_exponents (A 1 0) (A 1 1)
  exact h₁.prodMk h₂

/-- A cumulative frame and its inverse at a cut of a polygon circuit. -/
noncomputable def polygonFrame (j : Fin 4) (L R : List (Matrix (Fin 2) (Fin 2) ℤ))
    (h : polygonMatches j = L ++ R) : Torus ≃ₜ Torus where
  toFun := torusMonomial L.prod
  invFun := torusMonomial R.prod
  left_inv p := by
    have hLR : L.prod * R.prod = 1 := by rw [← List.prod_append, ← h, polygonMatches_prod]
    rw [← torusMonomial_mul, mul_eq_one_comm.mp hLR, torusMonomial_one]
  right_inv p := by
    have hLR : L.prod * R.prod = 1 := by rw [← List.prod_append, ← h, polygonMatches_prod]
    rw [← torusMonomial_mul, hLR, torusMonomial_one]
  continuous_toFun := continuous_torusMonomial _
  continuous_invFun := continuous_torusMonomial _

/-- The two cumulative torus coordinates agree along a match strip (X l.701–706). -/
theorem polygonFrame_step (j : Fin 4) (L R : List (Matrix (Fin 2) (Fin 2) ℤ))
    (A : Matrix (Fin 2) (Fin 2) ℤ) (h : polygonMatches j = (L ++ [A]) ++ R) (p : Torus) :
    polygonFrame j (L ++ [A]) R h p =
      polygonFrame j L (A :: R) (h.trans (List.append_assoc L [A] R)) (torusMonomial A p) := by
  change torusMonomial (L ++ [A]).prod p = torusMonomial L.prod (torusMonomial A p)
  rw [List.prod_append, List.prod_singleton, torusMonomial_mul]

/-- The complete circuit frame at the initial cut is the identity. -/
theorem polygonFrame_start (j : Fin 4) (p : Torus) :
    polygonFrame j (polygonMatches j) [] (List.append_nil _).symm p = p := by
  change torusMonomial (polygonMatches j).prod p = p
  rw [polygonMatches_prod, torusMonomial_one]

/-- The empty circuit frame at the terminal cut is the identity. -/
theorem polygonFrame_finish (j : Fin 4) (p : Torus) :
    polygonFrame j [] (polygonMatches j) rfl p = p := torusMonomial_one p

/-- The cap coordinates of a strip after applying its cumulative frame. -/
noncomputable def stripToCap (j : Fin 4) (L R : List (Matrix (Fin 2) (Fin 2) ℤ))
    (h : polygonMatches j = L ++ R) : Cap ≃ₜ Cap :=
  (polygonFrame j L R h).prodCongr (Homeomorph.refl disk)

/-- The cumulative coordinates are smooth in the cap atlas, in both directions. -/
theorem stripToCap_smooth (j : Fin 4) (L R : List (Matrix (Fin 2) (Fin 2) ℤ))
    (h : polygonMatches j = L ++ R) :
    ContMDiff nativeModel nativeModel ∞ (stripToCap j L R h) ∧
      ContMDiff nativeModel nativeModel ∞ (stripToCap j L R h).symm :=
  ⟨((contMDiff_torusMonomial L.prod).comp contMDiff_fst).prodMk contMDiff_snd,
    ((contMDiff_torusMonomial R.prod).comp contMDiff_fst).prodMk contMDiff_snd⟩

/-- Adjacent strip coordinates refer to the same points of the cap collar. -/
theorem stripToCap_step (j : Fin 4) (L R : List (Matrix (Fin 2) (Fin 2) ℤ))
    (A : Matrix (Fin 2) (Fin 2) ℤ) (h : polygonMatches j = (L ++ [A]) ++ R) (p : Cap) :
    stripToCap j (L ++ [A]) R h p =
      stripToCap j L (A :: R) (h.trans (List.append_assoc L [A] R))
        (torusMonomial A p.1, p.2) :=
  Prod.ext (polygonFrame_step j L R A h p.1) rfl

/-- Each strip frame preserves the attaching annulus because it fixes the disk coordinate. -/
theorem stripToCap_mem_annulus (j : Fin 4) (L R : List (Matrix (Fin 2) (Fin 2) ℤ))
    (h : polygonMatches j = L ++ R) (p : Cap) : stripToCap j L R h p ∈ annulus ↔ p ∈ annulus := by
  rfl

/-- The strip coordinate change carries a stationary torus meridian to the
stationary torus meridian at the carried point (X l.705–711). -/
theorem stripToCap_meridian (j : Fin 4) (L R : List (Matrix (Fin 2) (Fin 2) ℤ))
    (h : polygonMatches j = L ++ R) (p : Cap) :
    (meridian p).map (stripToCap j L R h).continuous = meridian (stripToCap j L R h p) := by
  apply Path.ext
  funext t
  rfl

end ExoticS4.KnotBar.PolygonCap
