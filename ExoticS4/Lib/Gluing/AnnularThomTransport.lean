module

public import ExoticS4.Lib.Gluing.CutGeometry
public import ExoticS4.Lib.Gluing.RelativeLift
public import TauCeti.Topology.Circle.Degree
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Sphere
public import TauCeti.Geometry.Sphere.LinearIsometry

/-!
# Thom transport of the core torus in a product annulus

The page is the product of the sweep circle and an annulus. A transverse
arc to the core is an interval with fixed boundary cocycle. Its product
with the cobordism interval gives the normal square. The cocycle on that
square is the normal-sphere generator (F l.928–934, 964–983, 2704–2710).
-/

public noncomputable section

open Metric Set Topology TauCeti
open scoped unitInterval Topology.Homotopy

namespace ExoticS4.AnnularThomTransport

/-- The product of the sweep circle and a closed annulus. -/
abbrev Page := (Circle × Circle) × I

/-- The two boundary tori of the product page. -/
def boundary : Set Page := {p | p.2 = 0 ∨ p.2 = 1}

/-- The vacuum cocycle relative to both boundary tori. -/
def vacuum (T : ThomModel) : RelativeLift.Cocycle (ContinuousMap.const boundary T.zero) :=
  ⟨ContinuousMap.const Page T.zero, fun _ => rfl⟩

/-- The time and radial coordinates of the normal square. -/
def normalCoordinates : C(I × Page, I^(Fin 2)) :=
  ⟨fun p => ![p.1, p.2.2], by fun_prop⟩

/-- A based normal square defines a transport on the product page by
pullback along the time and transverse coordinates (F l.974–977, 2704–2705). -/
def transport (T : ThomModel) (a : Ω^ (Fin 2) T.K T.zero) :
    Path (vacuum T) (vacuum T) :=
  { toContinuousMap := ⟨fun t =>
      ⟨(a.val.comp normalCoordinates).curry t, fun p => a.property _ ⟨1, p.property⟩⟩,
      (a.val.comp normalCoordinates).curry.continuous.subtype_mk _⟩
    source' := Subtype.ext (ContinuousMap.ext fun _ => a.property _ ⟨0, Or.inl rfl⟩)
    target' := Subtype.ext (ContinuousMap.ext fun _ => a.property _ ⟨0, Or.inr rfl⟩) }

/-- Restriction of the product transport to a dual arc, at fixed points
of the two circle factors, recovers the original normal square
(F l.974–977, 2704–2705). -/
theorem transport_transverseSquare (T : ThomModel) (a : Ω^ (Fin 2) T.K T.zero)
    (q : I^(Fin 2)) :
    (transport T a (q 0)).val ((1, 1), q 1) = a q := by
  change a ![q 0, q 1] = a q
  congr 1
  funext i
  fin_cases i <;> rfl

private def restrictSquare (T : ThomModel) (p : Path (vacuum T) (vacuum T)) :
    Ω^ (Fin 2) T.K T.zero where
  val :=
    (⟨fun t => (p t).val, continuous_subtypeVal.comp p.continuous⟩ :
      C(I, C(Page, T.K))).uncurry.comp ⟨fun z => (z 0, ((1, 1), z 1)), by fun_prop⟩
  property z hz := by
    change (p (z 0)).val ((1, 1), z 1) = T.zero
    obtain ⟨i, hi⟩ := hz
    fin_cases i
    · change z 0 = 0 ∨ z 0 = 1 at hi
      rcases hi with hi | hi
      · rw [hi, p.source]
        rfl
      · rw [hi, p.target]
        rfl
    · exact (p (z 0)).property ⟨((1, 1), z 1), hi⟩

private theorem restrictSquare_apply (T : ThomModel) (p : Path (vacuum T) (vacuum T))
    (z : I^(Fin 2)) : restrictSquare T p z = (p (z 0)).val ((1, 1), z 1) :=
  rfl

private theorem restrictSquare_homotopic (T : ThomModel) {p q : Path (vacuum T) (vacuum T)}
    (h : p.Homotopic q) : GenLoop.Homotopic (restrictSquare T p) (restrictSquare T q) := by
  obtain ⟨H⟩ := h
  let F : C((I × I) × Page, T.K) :=
    (⟨fun z => (H z).val, continuous_subtypeVal.comp H.continuous⟩ :
      C(I × I, C(Page, T.K))).uncurry
  let e : C(I × I^(Fin 2), (I × I) × Page) :=
    ⟨fun z => ((z.1, z.2 0), ((1, 1), z.2 1)), by fun_prop⟩
  refine ⟨⟨⟨F.comp e, ?_, ?_⟩, ?_⟩⟩
  · intro z
    simp [F, e, H.apply_zero, restrictSquare_apply]
  · intro z
    simp [F, e, H.apply_one, restrictSquare_apply]
  · intro t z hz
    change (H (t, z 0)).val ((1, 1), z 1) = restrictSquare T p z
    exact ((restrictSquare T (H.eval t)).property z hz).trans
      ((restrictSquare T p).property z hz).symm

/-- Evaluate a relative deck displacement on the transverse arc by
restricting the Thom transport to the normal square. Homotopies keep
the square boundary fixed (F l.964–977, 2704–2710). -/
def transverseDisplacement (T : ThomModel) (p : RelativeLift.Deck (vacuum T)) :
    HomotopyGroup (Fin 2) T.K T.zero :=
  Quotient.lift (fun p => ⟦restrictSquare T p⟧)
    (fun _ _ h => Quotient.sound (restrictSquare_homotopic T h)) p

@[simp] theorem transverseDisplacement_transport (T : ThomModel) (a : Ω^ (Fin 2) T.K T.zero) :
    transverseDisplacement T (Path.Homotopic.Quotient.mk (transport T a)) = ⟦a⟧ := by
  change ⟦restrictSquare T (transport T a)⟧ = ⟦a⟧
  exact congrArg Quotient.mk'' (GenLoop.ext _ _ (transport_transverseSquare T a))

private theorem restrictSquare_trans (T : ThomModel) (p q : Path (vacuum T) (vacuum T)) :
    restrictSquare T (p.trans q) = GenLoop.transAt 0 (restrictSquare T p) (restrictSquare T q) := by
  apply GenLoop.ext
  intro z
  rw [restrictSquare_apply, Path.trans_apply]
  simp only [GenLoop.transAt, GenLoop.coe_copy, restrictSquare_apply]
  split_ifs with h
  · simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    congr 3
    exact (Set.projIcc_of_mem _ _).symm
  · simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    congr 3
    exact (Set.projIcc_of_mem _ _).symm

/-- Consecutive slab transports add their displacements on the dual arc
(F l.974–983, 2704–2710). -/
theorem transverseDisplacement_trans (T : ThomModel) (p q : RelativeLift.Deck (vacuum T)) :
    transverseDisplacement T (p.trans q) =
      transverseDisplacement T p * transverseDisplacement T q := by
  induction p using Quotient.inductionOn
  induction q using Quotient.inductionOn
  rename_i p q
  change ⟦restrictSquare T (p.trans q)⟧ =
    transverseDisplacement T (Path.Homotopic.Quotient.mk p) *
      transverseDisplacement T (Path.Homotopic.Quotient.mk q)
  rw [restrictSquare_trans, mul_comm]
  exact HomotopyGroup.mul_spec.symm

/-- The cylinder with the original vacuum lift has zero displacement
on the dual arc (F l.974–983, 2704–2710). -/
@[simp] theorem transverseDisplacement_refl (T : ThomModel) :
    transverseDisplacement T (Path.Homotopic.Quotient.refl (vacuum T)) = 1 := by
  rw [← Path.Homotopic.Quotient.mk_refl, ← HomotopyGroup.mk_const_eq_one]
  rfl

/-- A reversed transport has the opposite displacement on the same
dual arc (F l.974–983, 2704–2710). -/
theorem transverseDisplacement_symm (T : ThomModel) (p : RelativeLift.Deck (vacuum T)) :
    transverseDisplacement T p.symm = (transverseDisplacement T p)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← transverseDisplacement_trans, Path.Homotopic.Quotient.symm_trans,
    transverseDisplacement_refl]

/-- The normal sphere presented as the one-point compactification of the
normal plane, with the north pole at the point at infinity (F l.928–934). -/
def normalSphere : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ OnePoint E2 :=
  let e : OnePoint E2 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [E2])
  let a := (Sphere.exists_homeomorph_apply_eq (sphereNorthPole 2) (e OnePoint.infty)).choose
  a.trans e.symm

@[simp] theorem normalSphere_northPole : normalSphere (sphereNorthPole 2) = OnePoint.infty := by
  unfold normalSphere
  dsimp only [Homeomorph.trans_apply]
  rw [(Sphere.exists_homeomorph_apply_eq _ _).choose_spec, Homeomorph.symm_apply_apply]

private theorem normalSphere_based :
    normalSphere.toContinuousMap (sphereNorthPole 2) = OnePoint.infty :=
  normalSphere_northPole

/-- The transverse normal square has exactly one point over the origin
of the normal plane. In the product slab its inverse image is the core
torus at that normal coordinate (F l.928–934, 2704–2705). -/
theorem normalSquare_single_intersection :
    ∃! q : I^(Fin 2), normalSphere (cubeToSphere 2 q) = (↑(0 : E2) : OnePoint E2) := by
  obtain ⟨q, hq⟩ := cubeToSphere_surjective (n := 2) (normalSphere.symm (↑(0 : E2)))
  have hf : normalSphere (cubeToSphere 2 q) = (↑(0 : E2) : OnePoint E2) := by simp [hq]
  refine ⟨q, hf, fun q' hq' => ?_⟩
  rcases cubeToSphere_eq_cubeToSphere_iff.mp (normalSphere.injective (hq'.trans hf.symm))
    with he | ⟨_, hb⟩
  · exact he
  · rw [cubeToSphere_eq_sphereNorthPole_iff.mpr hb, normalSphere_northPole] at hf
    exact (OnePoint.infty_ne_coe _ hf).elim

/-- The normal collapse of the product core torus in the slab
(F l.928–934, 2704–2705). -/
def coreCollapse : C(I × Page, OnePoint E2) :=
  normalSphere.toContinuousMap.comp ((cubeToSphere 2).comp normalCoordinates)

/-- The core of the collapse has a single time and a single transverse
coordinate. The two circle factors are retained in full
(F l.928–934, 2704–2705). -/
theorem coreCollapse_zero_fiber :
    ∃ q : I^(Fin 2), coreCollapse ⁻¹' {(↑(0 : E2) : OnePoint E2)} =
      {p | p.1 = q 0 ∧ p.2.2 = q 1} := by
  obtain ⟨q, hq, hu⟩ := normalSquare_single_intersection
  refine ⟨q, Set.ext fun p => ?_⟩
  change normalSphere (cubeToSphere 2 ![p.1, p.2.2]) = (↑(0 : E2) : OnePoint E2) ↔
    p.1 = q 0 ∧ p.2.2 = q 1
  constructor
  · intro h
    have he := hu _ h
    exact ⟨congrFun he 0, congrFun he 1⟩
  · rintro ⟨h₁, h₂⟩
    have he : ![p.1, p.2.2] = q := by funext i; fin_cases i; exacts [h₁, h₂]
    rw [he, hq]

/-- The Thom cocycle on the transverse square for the core torus
(F l.928–934, 2704–2705). -/
def coreSquare (T : ThomModel) : Ω^ (Fin 2) T.K T.zero :=
  GenLoop.map (T.sphere.comp normalSphere.toContinuousMap) (by simp [T.sphere_infty])
    (sphereGenLoop 2)

/-- In the product slab the Thom transport is exactly the classifying
map applied to its normal collapse (F l.928–934, 974–977). -/
theorem transport_coreSquare_apply (T : ThomModel) (t : I) (p : Page) :
    (transport T (coreSquare T) t).val p = T.sphere (coreCollapse (t, p)) := by
  change coreSquare T (normalCoordinates (t, p)) = T.sphere (coreCollapse (t, p))
  simp [coreSquare, coreCollapse]

/-- The displacement evaluated on the transverse arc (F l.974–983, 2704–2705). -/
def coreDisplacement (T : ThomModel) : HomotopyGroup (Fin 2) T.K T.zero := ⟦coreSquare T⟧

private theorem coreDisplacement_eq (T : ThomModel) :
    coreDisplacement T =
      HomotopyGroup.mapHom T.sphere T.sphere_infty
        (HomotopyGroup.mapHom normalSphere.toContinuousMap normalSphere_based
          (sphereGenLoopClass 2)) := by
  rw [HomotopyGroup.mapHom_apply, HomotopyGroup.mapHom_apply, HomotopyGroup.map_comp_apply]
  rw [coreDisplacement, sphereGenLoopClass_def, HomotopyGroup.map_mk]; rfl

private theorem normalSphere_map_injective :
    Function.Injective (HomotopyGroup.mapHom (N := Fin 2)
      normalSphere.toContinuousMap normalSphere_based) := by
  have hbase : normalSphere.symm.toContinuousMap OnePoint.infty = sphereNorthPole 2 :=
    normalSphere.symm_apply_eq.mpr normalSphere_northPole.symm
  have hleft : normalSphere.symm.toContinuousMap.comp normalSphere.toContinuousMap =
      ContinuousMap.id _ := ContinuousMap.ext normalSphere.symm_apply_apply
  exact (fun x y h => by
    have h' := congrArg (HomotopyGroup.map normalSphere.symm.toContinuousMap hbase) h
    simpa only [HomotopyGroup.mapHom_apply,
      HomotopyGroup.map_map_of_comp_eq_id _ _ _ _ hleft] using h')

/-- With the normal-sphere class as positive generator, different winding
numbers give distinct transverse Thom classes. In particular one sweep,
its inverse, and a double sweep have different displacements
(F l.974–983, 2704–2710). -/
theorem coreSquare_zpow_injective (T : ThomModel) :
    Function.Injective (fun n : ℤ => coreDisplacement T ^ n) := by
  have horder : orderOf (sphereGenLoopClass 2) = 0 := orderOf_sphereGenLoopClass 1
  have hz := injective_zpow_iff_not_isOfFinOrder.mpr (orderOf_eq_zero_iff.mp horder)
  intro n m h
  change coreDisplacement T ^ n = coreDisplacement T ^ m at h
  rw [coreDisplacement_eq, ← map_zpow, ← map_zpow, ← map_zpow, ← map_zpow] at h
  exact hz (normalSphere_map_injective (T.sphere_generator.1 h))

/-- The relative path of the core torus is induced by its normal collapse.
Reading it on the prescribed transverse arc gives the positive normal
class, which determines the orientation convention (F l.974–977, 2704–2705). -/
theorem coreTransport_displacement (T : ThomModel) :
    transverseDisplacement T (Path.Homotopic.Quotient.mk (transport T (coreSquare T))) =
      coreDisplacement T :=
  transverseDisplacement_transport T (coreSquare T)

/-- On the dual arc the reversed sweep has displacement minus one, two
positive traversals give two, and a sweep followed by its reverse gives
zero, in units of the positive normal class (F l.2612–2618, 2704–2710). -/
theorem coreTransport_displacements (T : ThomModel) :
    let p := Path.Homotopic.Quotient.mk (transport T (coreSquare T))
    transverseDisplacement T p.symm = (coreDisplacement T)⁻¹ ∧
      transverseDisplacement T (p.trans p) = coreDisplacement T ^ (2 : ℕ) ∧
      transverseDisplacement T (p.trans p.symm) = 1 := by
  simp only [transverseDisplacement_symm, transverseDisplacement_trans,
    coreTransport_displacement, pow_two, mul_inv_cancel, and_self]

end ExoticS4.AnnularThomTransport
