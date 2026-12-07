module

public import ExoticS4.Lib.Annular.LiftedBandCorner

/-!
# Straightening a corner in moving exterior coordinates

In F 817–825 the continued wires move with the ends. In an ambient chart the
two band motions can be performed in different coordinates. Their ordered
product on the parameter square transports a whole marked exterior. Along its
two boundary routes the same point in material coordinates generally has two
different physical positions. The quotient of the two chart changes identifies
these positions, including every value of the integral lift.

This calculation concerns continuous chart motions. A smooth framed movie with
independent diagram readings on its two boundaries is further data.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.TransportedBandCorner

open scoped unitInterval
open LiftedBandCorner

variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]

/-- Two band motions in the order prescribed by the moving chart. The second
coordinate acts in the material frame of the first (F 819–824). -/
def frame (A B : C(I, G)) : C(I × I, G) :=
  ⟨fun u => A u.1 * B u.2, (A.continuous.comp continuous_fst).mul
    (B.continuous.comp continuous_snd)⟩

variable {P : Type} [TopologicalSpace P]

/-- Change between physical positions with the same material point, at each
parameter. The inverse uses the charts in the opposite order (F 820–824). -/
def carry (p q : C(P, G)) : P × W ≃ₜ P × W where
  toFun z := (z.1, (q z.1 * (p z.1)⁻¹) • z.2)
  invFun z := (z.1, (p z.1 * (q z.1)⁻¹) • z.2)
  left_inv z := Prod.ext rfl (by simp [smul_smul, mul_assoc])
  right_inv z := Prod.ext rfl (by simp [smul_smul, mul_assoc])
  continuous_toFun := continuous_fst.prodMk (((q.continuous.comp continuous_fst).mul
    (p.continuous.comp continuous_fst).inv).smul continuous_snd)
  continuous_invFun := continuous_fst.prodMk (((p.continuous.comp continuous_fst).mul
    (q.continuous.comp continuous_fst).inv).smul continuous_snd)

/-- Changing charts fixes the full fibre wherever the two frames agree,
including any entire prescribed end collar (F 822–824). -/
theorem carry_fixed (p q : C(P, G)) {s : P} (hs : p s = q s) (w : W) :
    carry p q (s,w) = (s,w) := Prod.ext rfl (by simp [carry, hs])

/-- Collapsing any intermediate level composes the actual physical chart
changes, also for noncommuting motions (F 827–839). -/
theorem carry_trans (p q r : C(P, G)) :
    (carry (W := W) p q).trans (carry q r) = carry p r :=
  Homeomorph.ext fun _ => Prod.ext rfl (by simp [carry, smul_smul, mul_assoc])

variable {T : ThomModel}

/-- Draw the moving ribbon in its physical frame. The original exterior can
depend on the parameter, including its surface, collapse and Thom path
(F 223–228, 820–825). -/
def draw (p : C(P, G)) (L : LiftedGerm T (P × W)) : LiftedGerm T (P × W) :=
  L.pullback ⟨fun z => (z.1, (p z.1)⁻¹ • z.2), continuous_fst.prodMk
    ((p.continuous.comp continuous_fst).inv.smul continuous_snd)⟩

/-- The straightening carries the actual lifted ribbon relative to transported
ends. This is equality of defining equations and full lifts (F 820–825). -/
theorem carry_draw (p q : C(P, G)) (L : LiftedGerm T (P × W)) :
    (draw q L).pullback (carry p q).toContinuousMap = draw p L :=
  LiftedGerm.ext_reading fun z => congrArg L.readingAt
    (Prod.ext rfl (by simp [carry, smul_smul, ← mul_assoc]))

/-- Reparameterization of any dimension, including face and degeneracy maps
of a refinement simplex, commutes with the full lift (F 827–855). -/
theorem draw_restrict {Q : Type} [TopologicalSpace Q] (f : C(Q, P))
    (p : C(P, G)) (L : LiftedGerm T (P × W)) :
    (draw p L).pullback (f.prodMap (ContinuousMap.id W)) =
      draw (p.comp f) (L.pullback (f.prodMap (ContinuousMap.id W))) :=
  LiftedGerm.ext_reading fun _ => rfl

variable (A B : C(I, G))

/-- The frame on the straightening from horizontal-first to vertical-first.
Both motions retain their original order even at opposite sides of the square
(F 817–825). -/
def movingFrame : C(I × I, G) :=
  (frame A B).comp (slide (boundaryRoute false) (boundaryRoute true)).toContinuousMap

/-- The physical straightening is an ambient isotopy of the time cylinder:
at each deformation time it is the time-preserving homeomorphism from the
original route to the interpolated route (F 817–825). -/
def straighten (s : I) : I × W ≃ₜ I × W :=
  carry ((frame A B).comp (boundaryRoute false).toContinuousMap)
    ((movingFrame A B).comp (ContinuousMap.coev I I s))

/-- The whole isotopy is jointly continuous (F 820–824). -/
theorem continuous_straighten : Continuous (fun z : I × (I × W) => straighten A B z.1 z.2) :=
  continuous_snd.fst.prodMk ((((movingFrame A B).continuous.comp
    (continuous_fst.prodMk continuous_snd.fst)).mul
    (((frame A B).continuous.comp ((boundaryRoute false).continuous.comp
      continuous_snd.fst)).inv)).smul continuous_snd.snd)

/-- At the starting route the straightening is the identity on the physical
cylinder (F 820–824). -/
theorem straighten_zero (z : I × W) : straighten A B 0 z = z :=
  carry_fixed ((frame A B).comp (boundaryRoute false).toContinuousMap)
    ((movingFrame A B).comp (ContinuousMap.coev I I 0)) (s := z.1)
    (congrArg (frame A B) ((slide _ _).apply_zero _).symm) z.2

/-- At the end the two transported physical readings agree on the original
marked exterior, including the wires (F 820–825, 1541–1543). -/
theorem straighten_one_draw (L : LiftedGerm T (I × W)) :
    (draw ((frame A B).comp (boundaryRoute true).toContinuousMap) L).pullback
        (straighten A B 1).toContinuousMap =
      draw ((frame A B).comp (boundaryRoute false).toContinuousMap) L := by
  simpa only [straighten, show (movingFrame A B).comp (ContinuousMap.coev I I 1) =
      (frame A B).comp (boundaryRoute true).toContinuousMap from
    ContinuousMap.ext fun t => congrArg (frame A B) ((slide _ _).apply_one t)] using
    carry_draw ((frame A B).comp (boundaryRoute false).toContinuousMap)
      ((movingFrame A B).comp (ContinuousMap.coev I I 1)) L

/-- Both endpoint fibres are fixed throughout the straightening (F 822–824). -/
theorem straighten_ends (s : I) (t : I) (ht : t ∈ ({0, 1} : Set I)) (w : W) :
    straighten A B s (t,w) = (t,w) :=
  carry_fixed ((frame A B).comp (boundaryRoute false).toContinuousMap)
    ((movingFrame A B).comp (ContinuousMap.coev I I s)) (s := t)
    (congrArg (frame A B) (((slide _ _).prop' s t ht).symm)) w

end ExoticS4.Annular.TransportedBandCorner
