module

public import ExoticS4.Spikes.MeridionalThroughBraid
public import ExoticS4.Lib.Gluing.CollarPathCategory
public import ExoticS4.Lib.Gluing.MarkedExcisionReading
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.Topology.Circle.Normalize
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Comparing the marked longitude at two banks

For two ordered feet in a meridional disk, normalize their difference.
The whole configuration space retracts, up to homotopy, to the circle of
directions. This compares based longitude loops, including a specified
change of basepoint between banks. F 1317–1325 and 1346–1350 retain the
through braid in the disk calculation.
-/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.MeridionalThroughBraid

open Annular.MeridionalCut CategoryTheory DGCat DGCat.ReturningCollar
open scoped unitInterval TensorProduct

/-- Positions in the disk with the positive and negative feet ordered by their
transverse signs (X 1748–1756). -/
abbrev Feet := {p : Disk × Disk // p.1 ≠ p.2}

/-- The longitude of the physical ordered sections of F 1317–1325 takes
values in the configuration space of distinct feet. -/
def TwoStrands.positions (B : TwoStrands) : C(Circle, Feet) :=
  ⟨fun z => ⟨(B.positive z, B.negative z), B.disjoint z⟩, by fun_prop⟩

/-- Signed separation vector of the two meridional feet (F 1317–1325). -/
def difference : C(Feet, ℂ) :=
  ⟨fun p => (p.val.1 : ℂ) - (p.val.2 : ℂ), by fun_prop⟩

private theorem difference_ne (p : Feet) : difference p ≠ 0 :=
  sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr p.property)

/-- The direction remembered by the ordered through braid (F 1346–1350). -/
def direction : C(Feet, Circle) := difference.normalizeToCircle (by exact difference_ne)

/-- Radius-one-half section of the direction map (F 1346–1350). -/
def radial : C(Circle, Feet) :=
  (phaseBraid (ContinuousMap.id _)).positions

@[simp] theorem direction_radial (z : Circle) : direction (radial z) = z := by
  apply Circle.ext
  simp [direction, difference, radial, TwoStrands.positions, phaseBraid]

private def interpolate (s t : Disk) (u : unitInterval) : Disk :=
  ⟨AffineMap.lineMap (s : ℂ) (t : ℂ) (u : ℝ),
    (convex_closedBall (0 : ℂ) 1).lineMap_mem s.property t.property u.property⟩

private theorem interpolate_disjoint (p : Feet) (u : unitInterval) :
    interpolate p.val.1 (radial (direction p)).val.1 u ≠
      interpolate p.val.2 (radial (direction p)).val.2 u := by
  let r := ‖difference p‖
  have hr : 0 < r := norm_pos_iff.mpr (difference_ne p)
  have hs : 0 < (1 - (u : ℝ)) * r + (u : ℝ) / 2 := by
    by_cases h : (u : ℝ) = 0 <;> nlinarith [u.property.1, u.property.2,
      mul_nonneg (sub_nonneg.mpr u.property.2) hr.le]
  have hdir : (r : ℂ) * (direction p : ℂ) = (p.val.1 : ℂ) - (p.val.2 : ℂ) :=
    difference.norm_mul_normalizeToCircle_apply difference_ne p
  intro eq
  have he := congrArg Subtype.val eq
  change AffineMap.lineMap (p.val.1 : ℂ) ((direction p : ℂ) / 2) (u : ℝ) =
    AffineMap.lineMap (p.val.2 : ℂ) 0 (u : ℝ) at he
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at he
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one, mul_zero, add_zero] at he
  apply (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') (Circle.coe_ne_zero (direction p)))
  push_cast
  linear_combination he + (1 - (u : ℝ)) * hdir

/-- Straighten both ordered feet simultaneously. Their interpolated
separation is a strictly positive multiple of their common direction,
including at the two endpoints (F 1317–1325, 1346–1350). -/
def directionEquiv : ContinuousMap.HomotopyEquiv Feet Circle where
  toFun := direction
  invFun := radial
  left_inv := by exact Nonempty.intro (ContinuousMap.Homotopy.symm
    { toFun := fun w => ⟨(interpolate w.2.val.1 (radial (direction w.2)).val.1 w.1,
          interpolate w.2.val.2 (radial (direction w.2)).val.2 w.1), interpolate_disjoint w.2 w.1⟩
      continuous_toFun := by dsimp [interpolate, AffineMap.lineMap_apply_module]; fun_prop
      map_zero_left := fun p => Subtype.ext (Prod.ext (Subtype.ext (by simp [interpolate]))
        (Subtype.ext (by simp [interpolate])))
      map_one_left := fun p => Subtype.ext (Prod.ext (Subtype.ext (by simp [interpolate]))
        (Subtype.ext (by simp [interpolate]))) })
  right_inv := by
    suffices h : direction.comp radial = ContinuousMap.id _ by rw [h]
    exact ContinuousMap.ext direction_radial

/-- Winding of the marked, ordered pair around the longitude
(F 1317–1325, 1346–1350). -/
def winding {p : Feet} (γ : Path p p) : ℤ := Circle.degree (γ.map direction.continuous)

/-- For possibly different base configurations, equal separation winding
identifies the through loops after the specified change of basepoint.
The homotopy fixes the marked ends (F 1346–1350). -/
theorem based_recut {p q : Feet} (γ : Path p p) (δ : Path q q) (join : Path p q)
    (h : winding γ = winding δ) : γ.Homotopic (join.trans (δ.trans join.symm)) :=
  Circle.homotopic_trans_of_degree_map_eq (d := direction)
    (fun _ _ he => congrArg End.of
      ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv directionEquiv).functor.map_injective
        (congrArg End.asHom he))) h join

/-- A chosen change of marking to the fixed horizontal pair. The first
leg straightens the actual two feet and the second rotates the radius
(F 1317–1325, 1346–1350). -/
def toHorizontal (p : Feet) : Path p (radial 1) :=
  ((directionEquiv.left_inv.some.evalAt p).symm).trans
    ((PathConnectedSpace.somePath (direction p) 1).map radial.continuous)

/-- The model common longitude with a specified signed number of full
turns (F 1346–1350). -/
def turns (n : ℤ) : Path (radial 1) (radial 1) :=
  (((Circle.expLoop.map (continuous_zpow n)).map radial.continuous).cast
    (congrArg radial (one_zpow n).symm) (congrArg radial (one_zpow n).symm))

theorem winding_turns (n : ℤ) : winding (turns n) = n := by
  refine (Circle.degree_congr _ (Circle.expLoop.map (continuous_zpow n)) (fun t => ?_)).trans
    ((Circle.degree_map_zpow _ n).trans (by rw [Circle.degree_expLoop, mul_one]))
  exact direction_radial _

/-- Both signed banks can reduce to this same based model, with a separate
change of marking for each bank (F 1346–1350). -/
theorem reduce_to_turns {p : Feet} (γ : Path p p) :
    γ.Homotopic ((toHorizontal p).trans ((turns (winding γ)).trans (toHorizontal p).symm)) :=
  based_recut γ _ _ (winding_turns _).symm

/-- A chosen planar frame at each signed foot contributes an additional
circle factor in the ribbon chart (F 1317–1324). -/
abbrev FramedFeet := Feet × Circle × Circle

/-- The three winding numbers of the ordered, framed two-strand chart
(F 1317–1324). -/
def ribbonWinding {p : FramedFeet} (γ : Path p p) : ℤ × ℤ × ℤ :=
  (winding (γ.map continuous_fst), Circle.degree ((γ.map continuous_snd).map continuous_fst),
    Circle.degree ((γ.map continuous_snd).map continuous_snd))

private theorem circle_recut {p q : Circle} (γ : Path p p) (δ : Path q q) (join : Path p q)
    (h : Circle.degree γ = Circle.degree δ) :
    γ.Homotopic (join.trans (δ.trans join.symm)) :=
  Circle.homotopic_trans_of_degree_map_eq (d := ContinuousMap.id Circle)
    (fun _ _ he => congrArg End.of ((FundamentalGroupoidFunctor.equivOfHomotopyEquiv
      (ContinuousMap.HomotopyEquiv.refl Circle)).functor.map_injective (congrArg End.asHom he)))
    ((Circle.degree_congr _ γ (fun _ => rfl)).trans
      (h.trans (Circle.degree_congr _ δ (fun _ => rfl)).symm)) join

private theorem prod_homotopic {V W : Type} [TopologicalSpace V] [TopologicalSpace W]
    {p q : V × W} {f g : Path p q} (h : (f.map continuous_fst).Homotopic (g.map continuous_fst))
    (j : (f.map continuous_snd).Homotopic (g.map continuous_snd)) : f.Homotopic g :=
  ⟨Path.Homotopic.prodHomotopy h.some j.some⟩

/-- The specified connecting path also transports both individual frames.
All three winding numbers suffice for an endpoint-relative recut in the
framed parameter groupoid (F 1317–1324, 1346–1350). -/
theorem ribbon_recut {p q : FramedFeet} (γ : Path p p) (δ : Path q q) (join : Path p q)
    (h : ribbonWinding γ = ribbonWinding δ) : γ.Homotopic (join.trans (δ.trans join.symm)) := by
  apply prod_homotopic
  · simpa only [Path.map_trans, ← Path.map_symm] using
      based_recut (γ.map continuous_fst) (δ.map continuous_fst) (join.map continuous_fst)
        (congrArg Prod.fst h)
  · apply prod_homotopic <;> simp only [Path.map_trans, ← Path.map_symm]
    · exact circle_recut _ _ _ (congrArg (fun v => v.2.1) h)
    · exact circle_recut _ _ _ (congrArg (fun v => v.2.2) h)

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam} {C : S.ProductCollar}
  {B : MarkedBanks k T C} {F : FaceTheory k o cut T} (r : B.Reading F)
  {K : DGCat k} (J : DGFunctor ((pathCategory k FramedFeet).tensor K)
    (B.bands.relTensor B.negative B.positive))

/-- The two banks read the same marked rotation on each disk object after
comparison in the independent Hom (F 563–581, 1346–1350). -/
theorem rotation_recut {p q : FramedFeet} (γ : Path p p) (δ : Path q q) (join : Path p q)
    (h : ribbonWinding γ = ribbonWinding δ) (a : K.Obj) :
    (linearRotation r.functor J γ).η a =
      (linearRotation r.functor J (join.trans (δ.trans join.symm))).η a := by
  let cyl := fun f : FundamentalGroupoid.mk p ⟶ FundamentalGroupoid.mk p =>
    ((J.comp r.functor).map (⟨p⟩, a) (⟨p⟩, a)).f
      ((basisCycle k f).val ⊗ₜ[k] K.id a)
  rw [linearRotation_component, linearRotation_component]
  exact congrArg cyl (Quotient.sound (ribbon_recut γ δ join h))

/-- Source and target may use different longitude presentations on the
same coupon. The three windings and the marked path identify them in
the common placement, including for nonclosed coupons (F 1346–1350,
2564–2574). -/
theorem bank_actions {p q : FramedFeet} (γ : Path p p) (δ : Path q q) (join : Path p q)
    (h : ribbonWinding γ = ribbonWinding δ) (a b : K.Obj) (f : (K.Hom a b).V) :
    let bank := atMark (J.comp r.functor) ⟨p⟩
    F.C.compL _ _ _ ((linearRotation r.functor J γ).η b) ((bank.map a b).f f) =
      F.C.compL _ _ _ ((bank.map a b).f f)
        ((linearRotation r.functor J (join.trans (δ.trans join.symm))).η a) :=
  ((linearRotation r.functor J γ).natural a b f).trans
    (congrArg (F.C.compL _ _ _ _) (rotation_recut r J γ δ join h a))

end ExoticS4.Spikes.MeridionalThroughBraid
