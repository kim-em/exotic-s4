import ExoticS4.Paper.Manifold.FourPlatCrossingSlope
import ExoticS4.Paper.Manifold.SatelliteCompactBoundaryMeridian
import ExoticS4.Paper.Manifold.SatelliteKnotBarAssembly
import ExoticS4.Paper.Manifold.DrilledBarBoundary

/-!
# Both compact-bar slopes on the surviving boundary torus

The positive attaching meridian and the preferred longitude have one basing
path in the original torus of the surviving component. The longitude has
raw coordinates `(longitudeWinding, 1)` (X, lines 857–898 and 953–961).
-/

open TauCeti Topology
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite

namespace MarkedSatellite

open DrilledTube (closingLoop closingLoop_degrees longitudeWinding torusStart)

private abbrev lowTorusBase : Circle × Circle := (1, longitudeArc 0)

private theorem lowTorusBase_eq : lowTorusBase = torusStart :=
  Prod.ext Circle.exp_zero.symm (by simp [longitudeArc])

/-- The fixed-meridian path from the low annulus to the raw torus basepoint
(X, lines 857–870 and 953–961). -/
def compactBarBoundaryTorusPath : Path lowTorusBase (1, 1) where
  toFun t := (1, Circle.exp ((t.val - 1) / 2))
  continuous_toFun := by fun_prop
  source' := by
    apply Prod.ext
    · rfl
    · apply congrArg Circle.exp
      change (0 - (1 : ℝ)) / 2 = 0 - 1 / 2
      norm_num
  target' := by simp

/-- The same path on the compact surviving-component boundary and then in the satellite
exterior, through its actual link inclusion (X, lines 857–870 and 953–961). -/
def compactBarBoundaryBasePath (p : ℕ) (hp : Odd p) :
    Path (meridionalAnnulus p hp (1, 0)) (fromLink p hp (FourPlat.boundaryMap 0 (1, 1))) :=
  (compactBarBoundaryTorusPath.map (FourPlat.boundaryMap 0).continuous).map
    (fromLink p hp).hom.continuous

/-- The raw torus slope of the original surviving component, based at `(1,1)`
(X, lines 953–961). -/
def knotBoundarySlope (m n : ℤ) :
    Path (FourPlat.boundaryMap 0 (1, 1)) (FourPlat.boundaryMap 0 (1, 1)) :=
  (torusCurve m n).map (FourPlat.boundaryMap 0).continuous

private theorem torusSlope_of_degrees {x : Circle × Circle} (δ : Path x (1, 1))
    (γ : Path x x) {m n : ℤ} (hm : Circle.degree (γ.map continuous_fst) = m)
    (hn : Circle.degree (γ.map continuous_snd) = n) :
    pathClass γ = PathGroup.conjPath δ (pathClass (torusCurve m n)) := by
  apply Eq.symm
  apply conjPath_eq_of_homotopic
  simpa only [hm, hn] using FourPlat.crossing_torusCurve_transport γ δ

variable (p : ℕ) (hp : Odd p)

private theorem compactBarSlope_of_degrees (γ : Path lowTorusBase lowTorusBase) {m n : ℤ}
    (hm : Circle.degree (γ.map continuous_fst) = m)
    (hn : Circle.degree (γ.map continuous_snd) = n) :
    PathGroup.map (knotBoundary p hp) lowTorusBase (pathClass γ) =
      PathGroup.conjPath (compactBarBoundaryBasePath p hp)
        (PathGroup.map (fromLink p hp).hom (FourPlat.boundaryMap 0 (1, 1))
          (pathClass (knotBoundarySlope m n))) := by
  rw [torusSlope_of_degrees compactBarBoundaryTorusPath γ hm hn, PathGroup.map_conjPath]
  have ha : compactBarBoundaryTorusPath.map (knotBoundary p hp).continuous =
      compactBarBoundaryBasePath p hp := Path.ext rfl
  have hb : PathGroup.map (knotBoundary p hp) (1, 1) (pathClass (torusCurve m n)) =
      PathGroup.map (fromLink p hp).hom (FourPlat.boundaryMap 0 (1, 1))
        (pathClass (knotBoundarySlope m n)) := by
    change PathGroup.map ((fromLink p hp).hom.comp (FourPlat.boundaryMap 0)) (1, 1)
      (pathClass (torusCurve m n)) = _
    rw [PathGroup.map_comp, MonoidHom.comp_apply, PathGroup.map_pathClass]
    rfl
  erw [ha, hb]
  rfl

private def lowTorusMeridian : Path lowTorusBase lowTorusBase :=
  Circle.expLoop.map (show Continuous (fun z : Circle ↦ (z, longitudeArc 0)) by fun_prop)

private theorem lowTorusMeridian_degrees :
    Circle.degree (lowTorusMeridian.map continuous_fst) = 1 ∧
      Circle.degree (lowTorusMeridian.map continuous_snd) = 0 := by
  refine ⟨?_, ?_⟩
  · calc
      _ = Circle.degree Circle.expLoop := Circle.degree_congr _ _ fun _ ↦ rfl
      _ = 1 := Circle.degree_expLoop
  · calc
      _ = Circle.degree (Path.refl (longitudeArc 0)) := Circle.degree_congr _ _ fun _ ↦ rfl
      _ = 0 := Circle.degree_refl _

private def lowTorusLongitude : Path lowTorusBase lowTorusBase :=
  (closingLoop longitudeWinding).cast lowTorusBase_eq lowTorusBase_eq

private theorem degree_map_cast {X : Type*} [TopologicalSpace X] {x y : X}
    (h : x = y) (a : Path y y) (f : C(X, Circle)) :
    Circle.degree ((a.cast h h).map f.continuous) = Circle.degree (a.map f.continuous) := by
  subst x
  rw [Path.cast_rfl_rfl]

private theorem lowTorusLongitude_degrees :
    Circle.degree (lowTorusLongitude.map continuous_fst) = longitudeWinding ∧
      Circle.degree (lowTorusLongitude.map continuous_snd) = 1 := by
  let L := closingLoop longitudeWinding
  exact ⟨(degree_map_cast lowTorusBase_eq L ⟨Prod.fst, continuous_fst⟩).trans
      (closingLoop_degrees longitudeWinding).1,
    (degree_map_cast lowTorusBase_eq L ⟨Prod.snd, continuous_snd⟩).trans
      (closingLoop_degrees longitudeWinding).2⟩

/-- Given an odd `p`, the low compact-bar meridian is the image of the raw `(1,0)` slope, based by the
common boundary path in the satellite exterior (X, lines 857–898 and 953–961). -/
theorem compactBarMeridian_eq_boundarySlope :
    compactBarMeridian p hp 0 =
      PathGroup.conjPath (compactBarBoundaryBasePath p hp)
        (PathGroup.map (fromLink p hp).hom (FourPlat.boundaryMap 0 (1, 1))
          (pathClass (knotBoundarySlope 1 0))) := by
  let μ : PathGroup (Exterior p hp) (meridionalAnnulus p hp (1, 0)) :=
    PathGroup.map (knotBoundary p hp) lowTorusBase (pathClass lowTorusMeridian)
  have hm : compactBarMeridian p hp 0 = μ := by
    change compactBarMeridian p hp 0 =
      PathGroup.map (knotBoundary p hp) lowTorusBase (pathClass lowTorusMeridian)
    rw [compactBarMeridian_eq_fromLink]
    simp only [PathGroup.map_pathClass]
    exact congrArg pathClass (Path.ext rfl)
  have h := compactBarSlope_of_degrees p hp lowTorusMeridian
    lowTorusMeridian_degrees.1 lowTorusMeridian_degrees.2
  exact hm.trans h

/-- Given an odd `p`, the low compact-bar preferred longitude is the image of the raw
`(longitudeWinding,1)` slope, based by the same boundary path as the meridian
(X, lines 857–898 and 953–961). -/
theorem compactBarLongitude_eq_boundarySlope :
    compactBarLongitude p hp =
      PathGroup.conjPath (compactBarBoundaryBasePath p hp)
        (PathGroup.map (fromLink p hp).hom (FourPlat.boundaryMap 0 (1, 1))
          (pathClass (knotBoundarySlope longitudeWinding 1))) := by
  let lam : PathGroup (Exterior p hp) (meridionalAnnulus p hp (1, 0)) :=
    PathGroup.map (knotBoundary p hp) lowTorusBase (pathClass lowTorusLongitude)
  have hl : compactBarLongitude p hp = lam := by
    change compactBarLongitude p hp =
      PathGroup.map (knotBoundary p hp) lowTorusBase (pathClass lowTorusLongitude)
    rw [PathGroup.map_pathClass]
    exact congrArg pathClass (Path.ext rfl)
  have h := compactBarSlope_of_degrees p hp lowTorusLongitude
    lowTorusLongitude_degrees.1 lowTorusLongitude_degrees.2
  exact hl.trans h

end MarkedSatellite

end ExoticS4.KnotBar.Satellite
