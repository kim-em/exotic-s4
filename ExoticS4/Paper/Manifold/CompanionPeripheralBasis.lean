import ExoticS4.Paper.Manifold.CompanionPeripheralSolidTorus
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.UniversalCover.Torus.FundamentalGroup

/-!
# The preferred group basis of the selected companion tube

The native positive meridian and the preferred longitude form a basis for
the based group of the full punctured selected tube. A loop with positive
degree one in the original core coordinate is the preferred longitude
times a power of that meridian.
-/

open TauCeti Metric Set Topology FundamentalGroup Multiplicative
open scoped unitInterval Real

noncomputable section

namespace ExoticS4.KnotBar.Satellite.CompanionPeripheral

variable (p : ℕ) (hp : Odd p)

private abbrev T := companionTube (companionKnot p hp)

private abbrev Torus := Circle × Circle

private def centralTorus : ContinuousMap.HomotopyEquiv Torus (PuncturedTube p hp) :=
  (ContinuousMap.HomotopyEquiv.prodContractibleAt Torus (0 : ℝ)).trans
    (puncturedTubeChart p hp).toHomotopyEquiv

/-- The tube group's original meridian–longitude basepoint. -/
def tubeBase : PuncturedTube p hp :=
  centralTorus p hp ((1 : Circle), (1 : Circle))

theorem tubeBase_include :
    includePuncturedTube p hp (tubeBase p hp) = (T p hp).torusInComplement (1,1) :=
  puncturedTubeChart_zero p hp (1,1)

private abbrev tubeClass (q : Path (tubeBase p hp) (tubeBase p hp)) :
    FundamentalGroup (PuncturedTube p hp) (tubeBase p hp) :=
  fromPath (Path.Homotopic.Quotient.mk q)

private def inclTorusGroup :
    FundamentalGroup Torus (1,1) ≃* FundamentalGroup (PuncturedTube p hp) (tubeBase p hp) :=
  MulEquiv.ofBijective _ ((centralTorus p hp).fundamentalGroup_map_bijective (1,1))

/-- The two original meridian and product-longitude degree coordinates of the tube group. -/
def tubeDegree :
    FundamentalGroup (PuncturedTube p hp) (tubeBase p hp) ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (inclTorusGroup p hp).symm.trans (torusFundamentalGroupMulEquiv (1,1))

/-- The positive chosen meridian at the original half-radius torus inside the whole tube. -/
def meridianLoop : Path (tubeBase p hp) (tubeBase p hp) :=
  (torusCurve 1 0).map (centralTorus p hp).continuous

/-- The actual preferred longitude at the original half-radius torus. -/
def preferredLoop : Path (tubeBase p hp) (tubeBase p hp) :=
  (torusCurve (-(T p hp).peripheralFramingNumber) 1).map (centralTorus p hp).continuous

theorem meridianLoop_include (t : I) :
    includePuncturedTube p hp (meridianLoop p hp t) = (T p hp).torusInComplement (Circle.expLoop t, 1) := by
  change includePuncturedTube p hp (puncturedTubeChart p hp (((torusCurve 1 0) t), 0)) = _
  rw [puncturedTubeChart_zero]
  congr 1
  apply Prod.ext
  · simp [Circle.expLoop_apply]
  · simp

theorem preferredLoop_include (t : I) :
    includePuncturedTube p hp (preferredLoop p hp t) = torusCompanionLongitudeLoop p hp t :=
  puncturedTubeChart_zero p hp _

private theorem torusCurve_degree (m n : ℤ) :
    torusFundamentalGroupMulEquiv (1,1) (fromPath (Path.Homotopic.Quotient.mk (torusCurve m n))) =
      (ofAdd m, ofAdd n) := by
  rw [torusFundamentalGroupMulEquiv_fromPath]
  apply Prod.ext <;> apply ofAdd.injective
  · change Circle.degree ((torusCurve m n).map continuous_fst) = m
    apply Circle.degree_eq_of_sub_eq _ (θ := fun t ↦ 2 * π * (m * (t : ℝ)))
    · fun_prop
    · intro t
      rfl
    · simp; ring
  · change Circle.degree ((torusCurve m n).map continuous_snd) = n
    apply Circle.degree_eq_of_sub_eq _ (θ := fun t ↦ 2 * π * (n * (t : ℝ)))
    · fun_prop
    · intro t
      rfl
    · simp; ring

private theorem tubeDegree_centralTorus (q : Path ((1 : Circle), (1 : Circle)) (1,1)) :
    tubeDegree p hp (tubeClass p hp (q.map (centralTorus p hp).continuous)) =
      torusFundamentalGroupMulEquiv (1,1) (fromPath (Path.Homotopic.Quotient.mk q)) := by
  have hm := FundamentalGroup.map_fromPath (centralTorus p hp).toFun (1,1) q
  exact (congrArg (tubeDegree p hp) hm).symm.trans
    (congrArg (torusFundamentalGroupMulEquiv (1,1))
      ((inclTorusGroup p hp).symm_apply_apply _))

theorem tubeDegree_meridian :
    tubeDegree p hp (tubeClass p hp (meridianLoop p hp)) = (ofAdd (1 : ℤ), 1) :=
  (tubeDegree_centralTorus p hp (torusCurve 1 0)).trans (torusCurve_degree 1 0)

theorem tubeDegree_preferred :
    tubeDegree p hp (tubeClass p hp (preferredLoop p hp)) = (ofAdd (-(T p hp).peripheralFramingNumber), ofAdd 1) :=
  (tubeDegree_centralTorus p hp (torusCurve (-(T p hp).peripheralFramingNumber) 1)).trans
    (torusCurve_degree (-(T p hp).peripheralFramingNumber) 1)

/-- The core projection on the full punctured tube, as a map on the original tube points. -/
def puncturedCoreCoordinate : C(PuncturedTube p hp, Circle) :=
  (coreCoordinate p hp).comp (ContinuousMap.inclusion sdiff_subset)

theorem puncturedCoreCoordinate_chart (q : (Circle × Circle) × ℝ) :
    puncturedCoreCoordinate p hp (puncturedTubeChart p hp q) = q.1.2 :=
  puncturedTubeChart_coreCoordinate p hp q

private theorem puncturedCoreCoordinate_base : puncturedCoreCoordinate p hp (tubeBase p hp) = 1 :=
  puncturedCoreCoordinate_chart p hp ((1,1),0)

theorem tubeDegree_snd (g : FundamentalGroup (PuncturedTube p hp) (tubeBase p hp)) :
    (tubeDegree p hp g).2 =
      Circle.fundamentalGroupMulEquiv 1 (FundamentalGroup.mapOfEq (puncturedCoreCoordinate p hp)
        (puncturedCoreCoordinate_base p hp) g) := by
  obtain ⟨q, rfl⟩ := (inclTorusGroup p hp).surjective g
  have hmap : (puncturedCoreCoordinate p hp).comp (centralTorus p hp).toFun =
      (ContinuousMap.snd : C(Torus,Circle)) :=
    ContinuousMap.ext fun z ↦ puncturedCoreCoordinate_chart p hp (z,0)
  change (torusFundamentalGroupMulEquiv (1,1)
      ((inclTorusGroup p hp).symm (inclTorusGroup p hp q))).2 = _
  rw [(inclTorusGroup p hp).symm_apply_apply]
  change Circle.fundamentalGroupMulEquiv 1
      (FundamentalGroup.map ContinuousMap.snd ((1 : Circle), (1 : Circle)) q) =
    Circle.fundamentalGroupMulEquiv 1
      (FundamentalGroup.mapOfEq (puncturedCoreCoordinate p hp) (puncturedCoreCoordinate_base p hp)
        (FundamentalGroup.map (centralTorus p hp).toFun (1,1) q))
  apply congrArg (Circle.fundamentalGroupMulEquiv 1)
  rw [← FundamentalGroup.mapOfEq_rfl (x := ((1 : Circle),(1 : Circle))) ContinuousMap.snd,
    ← FundamentalGroup.mapOfEq_rfl (x := ((1 : Circle),(1 : Circle))) (centralTorus p hp).toFun]
  exact (FundamentalGroup.mapOfEq_mapOfEq_eq_mapOfEq hmap rfl
    (puncturedCoreCoordinate_base p hp) rfl q).symm

/-- Every loop of degree one in the physical core coordinate differs from the preferred
longitude by an integral power of the positive selected meridian. -/
theorem eq_preferred_mul_meridian_zpow (g : FundamentalGroup (PuncturedTube p hp) (tubeBase p hp))
    (h : (tubeDegree p hp g).2 = ofAdd (1 : ℤ)) :
    ∃ n : ℤ, g = tubeClass p hp (preferredLoop p hp) * (tubeClass p hp (meridianLoop p hp)) ^ n := by
  refine ⟨(tubeDegree p hp g).1.toAdd + (T p hp).peripheralFramingNumber, ?_⟩
  apply (tubeDegree p hp).injective
  rw [map_mul, map_zpow, tubeDegree_preferred, tubeDegree_meridian]
  apply Prod.ext
  · apply toAdd.injective
    change (tubeDegree p hp g).1.toAdd =
      (ofAdd (-(T p hp).peripheralFramingNumber) *
        (ofAdd (1 : ℤ)) ^ ((tubeDegree p hp g).1.toAdd + (T p hp).peripheralFramingNumber)).toAdd
    simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one]
    change (tubeDegree p hp g).1.toAdd = -(T p hp).peripheralFramingNumber +
      ((tubeDegree p hp g).1.toAdd + (T p hp).peripheralFramingNumber)
    omega
  · have hs : (((ofAdd (1 : ℤ), 1) : Multiplicative ℤ × Multiplicative ℤ) ^
        ((tubeDegree p hp g).1.toAdd + (T p hp).peripheralFramingNumber)).2 = 1 := by
      exact (map_zpow (MonoidHom.snd (Multiplicative ℤ) (Multiplicative ℤ)) _ _).trans (one_zpow _)
    rw [Prod.snd_mul, hs, mul_one]
    exact h

end ExoticS4.KnotBar.Satellite.CompanionPeripheral
