module

public import ExoticS4.Lib.Movie.BallMovieAtlas
public import ExoticS4.Lib.Movie.ProjectionRelativeMultisheet

/-!
# Protected product profiles in source coordinates

F l.589–598. A source chart reads a genuine spatial profile, including omitted
depth and the ordered normal germ. Its projected row is the one used by the
relative multisheet transversality theorem of GM.3 (S8 l.140–144).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Function
open scoped ContDiff Topology

/-- A regular parametrization of the branch through an actual protected
contact, in product source coordinates at a fixed outer time (F l.589–598).
It supplies one spatial tangent. Planar immersion, transverse crossings and
absence of triples follow from the common admission certificate. -/
structure ProtectedStrandReading (C : Set ProtectedProfilePoint)
    (f : FlagSourcePlane → FlagAmbientSpace) (x : FlagSourcePlane) where
  /-- The spatial equation and physical point of this branch. -/
  contact : ProtectedProfilePoint
  admitted : contact ∈ C
  /-- Spatial parametrization of the strand, retaining its omitted depth. -/
  strand : ℝ → ℝ × ℝ × ℝ
  /-- Spatial velocity in these source coordinates. -/
  velocity : ℝ × ℝ × ℝ
  derivative : HasDerivAt strand velocity x.1
  regular : velocity ≠ 0
  centered : strand x.1 = ballSpatialCoordinates contact.point
  height : x.2 = contact.point 2
  normal_zero : ∀ᶠ t in 𝓝 x.1, contact.profile.f (strand t) = 0
  product : f =ᶠ[𝓝 x] fun y =>
    (((strand y.1).1, (strand y.1).2.1, y.2), (strand y.1).2.2)

namespace ProtectedStrandReading

variable {C : Set ProtectedProfilePoint} {f : FlagSourcePlane → FlagAmbientSpace}
  {x : FlagSourcePlane} (a : ProtectedStrandReading C f x)

/-- The physical chart value retains depth, so distinct sheets stay distinct
even at a projected crossing. -/
theorem at_center : f x = ballFlagCoordinates a.contact.point := by
  calc
    f x = (((a.strand x.1).1, (a.strand x.1).2.1, x.2), (a.strand x.1).2.2) :=
      a.product.self_of_nhds
    _ = _ := by rw [a.centered, a.height]; rfl

/-- The velocity of the actual branch lies in its spatial normal kernel. -/
theorem normal_velocity (hC : OrdinaryProtectedProfiles C) : a.contact.normal a.velocity = 0 := by
  have hn := ((hC.regular a.contact a.admitted).1.differentiableAt (by simp)).hasFDerivAt
  have hd := hn.comp_hasDerivAt_of_eq x.1 a.derivative a.centered.symm
  exact hd.unique ((hasDerivAt_const x.1 (0 : E2)).congr_of_eventuallyEq a.normal_zero)

/-- The planar source profile is immersive at each protected contact. -/
theorem planar_velocity_ne (hC : OrdinaryProtectedProfiles C) :
    (a.velocity.1, a.velocity.2.1) ≠ ((0, 0) : FlagSourcePlane) := fun he =>
  a.regular (hC.immersed _ a.admitted _ (a.normal_velocity hC)
    (congrArg Prod.fst he) (congrArg Prod.snd he))

end ProtectedStrandReading

/-- For distinct physical sheets over one projected position and height,
the Design B certificate supplies the protected rank rows of GM.3. Both
source charts may use different protected product patches (F l.589–601). -/
theorem protectedRows_of_ordinaryProfiles
    {C : Set ProtectedProfilePoint} (hC : OrdinaryProtectedProfiles C) {k : ℕ}
    {e : Fin (k + 1) → ℝ × FlagSourcePlane → FlagAmbientSpace}
    (he : ∀ j, ContDiff ℝ ∞ (e j)) (q : ℝ × (Fin (k + 1) → FlagSourcePlane))
    (hdistinct : Injective (fun j => e j (q.1, q.2 j)))
    (hzero : multisheetDifference (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ) e 0 q = 0)
    {isProtected : Fin k → Prop}
    (anchor : ProtectedStrandReading C (fun x => e 0 (q.1, x)) (q.2 0))
    (others : ∀ i, isProtected i →
      ProtectedStrandReading C (fun x => e i.succ (q.1, x)) (q.2 i.succ))
    (w : Fin k → FlagProjectionSpace) :
    ∃ v : ℝ × (Fin (k + 1) → FlagSourcePlane), ∀ i, isProtected i →
      fderiv ℝ (multisheetDifference (ContinuousLinearMap.fst ℝ FlagProjectionSpace ℝ) e 0)
        q v i = w i := by
  have different (i : Fin k) (hi : isProtected i) :
      anchor.contact.point ≠ (others i hi).contact.point := fun h =>
    Fin.succ_ne_zero i (hdistinct ((others i hi).at_center.trans
      ((congrArg ballFlagCoordinates h.symm).trans anchor.at_center.symm)))
  have same (i : Fin k) (hi : isProtected i) :
      anchor.contact.projected = (others i hi).contact.projected := by
    have hz := congrFun hzero i
    have h : (e i.succ (q.1, q.2 i.succ)).1 = (e 0 (q.1, q.2 0)).1 := by
      apply sub_eq_zero.mp
      simpa [multisheetDifference] using hz
    exact (congrArg Prod.fst anchor.at_center.symm).trans
      (h.symm.trans (congrArg Prod.fst (others i hi).at_center))
  apply protectedRows_surjective_of_productCrossings he q (isProtected := isProtected) _ _ w
  · intro i j hi hj
    have h := hC.noTriple _ anchor.admitted _ (others i hi).admitted _ (others j hj).admitted
      (same i hi) (same j hj) (different i hi) (different j hj)
    exact Fin.succ_injective _ (hdistinct ((others i hi).at_center.trans
      ((congrArg ballFlagCoordinates h).trans (others j hj).at_center.symm)))
  · intro i hi
    let b := others i hi
    let planar := fun (s : ℝ × ℝ × ℝ) => (s.1, s.2.1)
    exact ⟨planar ∘ anchor.strand, planar ∘ b.strand, planar anchor.velocity, planar b.velocity,
      anchor.product.mono (fun _ h => congrArg Prod.fst h),
      b.product.mono (fun _ h => congrArg Prod.fst h),
      anchor.derivative.fst, anchor.derivative.snd.fst, b.derivative.fst, b.derivative.snd.fst,
      hC.crossing _ anchor.admitted _ b.admitted (different i hi) (same i hi) _ _
        (anchor.normal_velocity hC) (b.normal_velocity hC) anchor.regular b.regular⟩

end ExoticS4.Movie
