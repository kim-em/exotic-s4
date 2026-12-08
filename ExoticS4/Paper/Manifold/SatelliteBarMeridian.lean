import ExoticS4.Paper.Manifold.BarFundamentalGroup
import ExoticS4.Paper.Manifold.SatelliteSelfCuffs

/-!
# The common meridian of the actual compact satellite bar

The standard positive loop of the actual attaching annulus maps to the ordered
word `a b` in the pants and to the named geometric meridian in the satellite
exterior. The overlap group's comparison sends this loop to the positive cyclic
generator, using the paper's path-order convention (X l.861–868).
-/

open Set TauCeti
open scoped unitInterval

namespace ExoticS4.KnotBar.Satellite.MarkedSatellite

noncomputable section

private theorem interval_contractible : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

/-- In the actual attaching annulus the positive meridian winds once at fixed longitude. -/
def positiveAnnulusLoop (t : I) : Path ((1,t) : Circle × I) (1,t) :=
  Circle.expLoop.prod (Path.refl t)

/-- The overlap group, in ordinary fundamental-group notation, read in the paper's path order. -/
def annulusOrdinaryGroupEquiv (t : I) :
    FundamentalGroup (Circle × I) (1,t) ≃* Multiplicative ℤ := by
  let _ := interval_contractible
  let _ : Unique (PathGroup I t) := uniqueOfSubsingleton 1
  exact pathGroupEquiv.symm.trans ((circleProductPathGroupEquiv t).trans MulEquiv.prodUnique)

theorem annulusOrdinaryGroupEquiv_positive (t : I) :
    annulusOrdinaryGroupEquiv t
      (pathGroupEquiv (pathClass (positiveAnnulusLoop t))) = Multiplicative.ofAdd (1 : ℤ) := by
  change ((circleProductPathGroupEquiv t)
    (pathGroupEquiv.symm (pathGroupEquiv (pathClass (positiveAnnulusLoop t))))).1 = _
  rw [MulEquiv.symm_apply_apply, positiveAnnulusLoop, circleProductPathGroupEquiv_prod,
    Circle.degree_expLoop]

private def forgetIntervalGroup {X : Type*} [TopologicalSpace X] (x : X) (t : I) :
    FundamentalGroup (X × I) (x,t) ≃* FundamentalGroup X x := by
  let _ := interval_contractible
  let _ : Unique (FundamentalGroup I t) := uniqueOfSubsingleton 1
  exact (FundamentalGroup.prodMulEquiv x t).trans MulEquiv.prodUnique

private theorem forgetIntervalGroup_apply {X : Type*} [TopologicalSpace X] (x : X) (t : I)
    (g : FundamentalGroup (X × I) (x,t)) :
    forgetIntervalGroup x t g = FundamentalGroup.map (ContinuousMap.fst : C(X × I, X)) (x,t) g :=
  rfl

/-- The actual compact pants product has the marked free group, in path order. -/
def pantsProductOrdinaryGroupEquiv (t : I) :
    FundamentalGroup (Pants × I) (outerCuff 1,t) ≃* FreeGroup (Fin 2) :=
  (forgetIntervalGroup (outerCuff 1) t).trans (pathGroupEquiv.symm.trans pantsPresentation)

theorem pantsProductOrdinaryGroupEquiv_pathClass (t : I)
    (γ : Path ((outerCuff 1,t) : Pants × I) (outerCuff 1,t)) :
    pantsProductOrdinaryGroupEquiv t (pathGroupEquiv (pathClass γ)) =
      pantsPresentation (pathClass (γ.map continuous_fst)) := by
  let δ : Path (outerCuff 1) (outerCuff 1) := γ.map continuous_fst
  have h :
      forgetIntervalGroup (outerCuff 1) t (pathGroupEquiv (pathClass γ)) =
        pathGroupEquiv (pathClass δ) := by
    rw [forgetIntervalGroup_apply, pathGroupEquiv_pathClass, TauCeti.FundamentalGroup.map_fromPath,
      pathGroupEquiv_pathClass]
    rfl
  change pantsPresentation (pathGroupEquiv.symm
    (forgetIntervalGroup (outerCuff 1) t (pathGroupEquiv (pathClass γ)))) =
      pantsPresentation (pathClass δ)
  rw [h, MulEquiv.symm_apply_apply]

/-- The positive attaching annulus generator is the ordered word `a b` in the native pants product. -/
theorem pantsProductOrdinaryGroupEquiv_attaching (t : I) :
    pantsProductOrdinaryGroupEquiv t
      (FundamentalGroup.map pantsAnnulus (1,t) (pathGroupEquiv (pathClass (positiveAnnulusLoop t)))) =
        FreeGroup.of 0 * FreeGroup.of 1 := by
  let γ : Path ((outerCuff 1,t) : Pants × I) (outerCuff 1,t) :=
    (positiveAnnulusLoop t).map pantsAnnulus.continuous
  have he : FundamentalGroup.map pantsAnnulus (1,t)
      (pathGroupEquiv (pathClass (positiveAnnulusLoop t))) = pathGroupEquiv (pathClass γ) := by
    rw [pathGroupEquiv_pathClass, TauCeti.FundamentalGroup.map_fromPath,
      pathGroupEquiv_pathClass]
    rfl
  change pantsProductOrdinaryGroupEquiv t (FundamentalGroup.map pantsAnnulus (1,t)
    (pathGroupEquiv (pathClass (positiveAnnulusLoop t)))) = _
  rw [he, pantsProductOrdinaryGroupEquiv_pathClass]
  have h : γ.map continuous_fst = outerCuffLoop := Path.ext (funext fun _ ↦ rfl)
  rw [h, pantsPresentation_outerCuff]

/-- The two native based strand circles at the specified height, ordered as `a` and `b`. -/
def pantsProductSelfLoop (t : I) (i : Fin 2) : Path ((outerCuff 1,t) : Pants × I) (outerCuff 1,t) :=
  (if i = 0 then basedLoop oneCuffAccess oneCuffLoop
    else basedLoop zeroCuffAccess zeroCuffLoop).prod (Path.refl t)

theorem pantsProductOrdinaryGroupEquiv_self (t : I) (i : Fin 2) :
    pantsProductOrdinaryGroupEquiv t (pathGroupEquiv (pathClass (pantsProductSelfLoop t i))) =
      FreeGroup.of i := by
  rw [pantsProductOrdinaryGroupEquiv_pathClass]
  have h : (pantsProductSelfLoop t i).map continuous_fst =
      if i = 0 then basedLoop oneCuffAccess oneCuffLoop
        else basedLoop zeroCuffAccess zeroCuffLoop := Path.ext (funext fun _ ↦ rfl)
  rw [h]
  fin_cases i
  · change pantsPresentation (pathClass
      (if (0 : Fin 2) = 0 then basedLoop oneCuffAccess oneCuffLoop else basedLoop zeroCuffAccess zeroCuffLoop)) =
        FreeGroup.of 0
    rw [ite_eq_left rfl]
    exact congrArg pantsPresentation
      ((PathGroup.conjPath_pathClass oneCuffAccess oneCuffLoop).symm.trans oneCuff_based) |>.trans
      pantsPresentation_innerMeridians.1
  · change pantsPresentation (pathClass
      (if (1 : Fin 2) = 0 then basedLoop oneCuffAccess oneCuffLoop else basedLoop zeroCuffAccess zeroCuffLoop)) =
        FreeGroup.of 1
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    exact congrArg pantsPresentation
      ((PathGroup.conjPath_pathClass zeroCuffAccess zeroCuffLoop).symm.trans zeroCuff_based) |>.trans
      pantsPresentation_innerMeridians.2

/-- The physical meridian on the satellite boundary at the marked annulus longitude. -/
def satelliteAnnulusMeridian (p : ℕ) (hp : Odd p) (t : I) :
    Path (meridionalAnnulus p hp (1,t)) (meridionalAnnulus p hp (1,t)) :=
  (positiveAnnulusLoop t).map (meridionalAnnulus p hp).continuous

@[simp] theorem satelliteAnnulusMeridian_apply (p : ℕ) (hp : Odd p) (t u : I) :
    satelliteAnnulusMeridian p hp t u = knotBoundary p hp (Circle.expLoop u, longitudeArc t) := rfl

/-- The exterior leg sends the same generator to the named geometric meridian. -/
theorem meridionalAnnulus_map_attaching (p : ℕ) (hp : Odd p) (t : I) :
    FundamentalGroup.map (meridionalAnnulus p hp) (1,t)
      (pathGroupEquiv (pathClass (positiveAnnulusLoop t))) =
        pathGroupEquiv (pathClass (satelliteAnnulusMeridian p hp t)) := by
  rw [pathGroupEquiv_pathClass, pathGroupEquiv_pathClass, TauCeti.FundamentalGroup.map_fromPath]
  rfl

end

end ExoticS4.KnotBar.Satellite.MarkedSatellite
