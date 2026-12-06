/- The supported lift at the marked polygon cap (X l.8162–8169). -/
module

public import ExoticS4.Paper.DetectionComparison
public import ExoticS4.Lib.Gluing.TorusPairsLift
import ExoticS4.Lib.Gluing.PositiveBank

/-!
# The marked lift at polygon cap 0

The supported lift of the actual torus filling restricts to the constant
vacuum lift on the designated cut.
-/

public noncomputable section

namespace ExoticS4

open Set

variable {k : Type} [Field k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {L : LasagnaTheory k}

/-- The actual cap-0 filling has a relative integral lift at the marked cut
for every multiplicity. The cut misses the cap and hence reads the empty
tube and constant path, including at intermediate times
(X l.231–237, 8164–8169, F l.220–228). -/
def CapLift.ofPolygonPairs (E : ClosedEvaluation k L K.X K.o K.cutY) (j : ℕ) :
    CapLift E j := by
  let F := K.polygonPairs L j
  let supported := TorusPairsLift.placedLift (K.cap 0) E.thom j
  let lift := supported.val.pullback
    (⟨Subtype.val, continuous_subtypeVal⟩ : C(F.Exterior, K.X))
  let positive : F.IsPositive K.cutY :=
    Filling.torusPairs_isPositive L.algebra.H K.o K.cutY (K.cap 0) (K.cap_pos 0) j
  let transverse := positive.transverseAt
  have off (x : K.cutY.Face) : x.val ∉ range (K.cap 0).ι := by
    rintro ⟨p, hp⟩
    exact (K.cap_pos 0 p).ne' ((congrArg K.cutY.f hp).trans x.property)
  let tangle := CutTangle.ofFilling transverse lift
  have emptySurface : tangle.surface = (CutTangle.empty (cut := K.cutY) E.thom).surface := by
    change (torusSurface (K.cap 0).ι j).pullback (Subtype.val : K.cutY.Face → K.X) =
      (SurfaceData.empty K.X).pullback Subtype.val
    unfold SurfaceData.pullback SurfaceData.empty
    congr 1
    · rw [preimage_empty]
      exact eq_empty_iff_forall_notMem.mpr fun x hx => off x (image_subset_range _ _ hx)
    · exact funext fun x => torusSurface_f_off (off x)
  have emptyTube : tangle.lift.tube = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    off x (supported.property.1 hx)
  have constantPath (z : unitInterval × K.cutY.Face) : tangle.lift.path z = E.thom.zero :=
    supported.property.2 z.1 z.2.val (off z.2)
  exact {
    lift := lift
    tube_cap := fun _ hx => supported.property.1 hx
    path_cap := fun t x hx => supported.property.2 t x.val hx
    transverse := transverse
    vacuum := congrArg E.face.obj
      (tangle.eq_empty_of_constant emptySurface emptyTube constantPath) }

/-- The current integer sequence of polygon parallels cannot be supported in
the image of the closed radius-one disk used by `capExterior`. At (j=1)
the second torus sits at `(2,0)` (X l.815–856, 8164–8169). -/
theorem TorusCap.onePair_carrier_not_subset_unitDisk {X : ClosedSmooth4} (cap : TorusCap X) :
    ¬ (torusSurface cap.ι 1).carrier ⊆ cap.ι '' {q | ‖q.2‖ ≤ 1} := by
  let p : (Circle × Circle) × E2 := ((1, 1), !₂[2, 0])
  have hp : cap.ι p ∈ (torusSurface cap.ι 1).carrier := by
    refine ⟨p, ⟨mem_univ _, ?_⟩, rfl⟩
    exact ⟨rfl, 2, by decide, by decide, rfl⟩
  intro h
  obtain ⟨q, hq, he⟩ := h hp
  have hq' : ‖p.2‖ ≤ 1 := cap.injective he ▸ hq
  have hn : |p.2 0| ≤ ‖p.2‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p.2 (0 : Fin 2)
  have he' : p.2 0 = 2 := rfl
  rw [he', abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hn
  linarith

end ExoticS4
