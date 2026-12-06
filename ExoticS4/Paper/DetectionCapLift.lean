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

private theorem off_closedDisk {x : K.X} (hx : K.cutY.f x ≤ 0) :
    x ∉ (K.cap 0).closedDisk := by
  rintro ⟨p, _, rfl⟩
  exact (not_lt_of_ge hx) (K.cap_pos 0 p)

private theorem polygonPairs_surface_pullback_of_nonpos {Y : Type} (j : ℕ)
    (f : Y → K.X) (hf : ∀ x, K.cutY.f (f x) ≤ 0) :
    ((K.polygonPairs L j).surface).pullback f = SurfaceData.empty Y := by
  have off (x : Y) : f x ∉ range (K.cap 0).pairsChart.ι :=
    fun h => off_closedDisk (hf x) ((K.cap 0).pairsChart_range_subset_closedDisk h)
  unfold SurfaceData.pullback SurfaceData.empty
  congr 1
  · exact eq_empty_iff_forall_notMem.mpr fun x hx => off x (image_subset_range _ _ hx)
  · exact funext fun x => torusSurface_f_off (off x)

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
  have offDisk (x : K.cutY.Face) : x.val ∉ (K.cap 0).closedDisk :=
    off_closedDisk x.property.le
  let tangle := CutTangle.ofFilling transverse lift
  have emptySurface : tangle.surface = (CutTangle.empty (cut := K.cutY) E.thom).surface :=
    polygonPairs_surface_pullback_of_nonpos j Subtype.val fun x => x.property.le
  have emptyTube : tangle.lift.tube = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    offDisk x (supported.property.1 hx)
  have constantPath (z : unitInterval × K.cutY.Face) : tangle.lift.path z = E.thom.zero :=
    supported.property.2 z.1 z.2.val (offDisk z.2)
  exact {
    lift := lift
    tube_cap := fun _ hx => supported.property.1 hx
    path_cap := fun t x hx => supported.property.2 t x.val hx
    transverse := transverse
    tangle_vacuum := tangle.eq_empty_of_constant emptySurface emptyTube constantPath }

/-- The actual polygon filling lies in the same closed cap removed to form
the group-theoretic exterior (X l.429–434, 701–712, 8164–8169). -/
theorem KnotBarSphere.polygonPairs_carrier_subset_closedDisk (K : KnotBarSphere p₁ p₂)
    (L : LasagnaTheory k) (j : ℕ) : (K.polygonPairs L j).surface.carrier ⊆ (K.cap 0).closedDisk :=
  (image_subset_range _ _).trans (K.cap 0).pairsChart_range_subset_closedDisk

/-- On the group-theoretic cap exterior the collapse tube is absent and the
entire lifted path is constant (X l.429–434, 8164–8169). -/
theorem CapLift.off_on_capExterior {E : ClosedEvaluation k L K.X K.o K.cutY} {j : ℕ}
    (D : CapLift E j) (x : (K.polygonPairs L j).Exterior)
    (hx : x.val ∈ (⋃ i, (K.cap i).closedDisk)ᶜ) :
    x ∉ D.lift.tube ∧ ∀ t, D.lift.path (t, x) = E.thom.zero :=
  have off : x.val ∉ (K.cap 0).closedDisk := fun h => hx (mem_iUnion.mpr ⟨0, h⟩)
  ⟨fun h => off (D.tube_cap x h), fun t => D.path_cap t x off⟩

/-- The actual negative bank is the empty filling, with empty sheet, zero defining
map and no input balls (X l.8164–8169, F l.275–280). -/
theorem KnotBarSphere.polygonPairs_negativeBank_eq_empty (K : KnotBarSphere p₁ p₂)
    (L : LasagnaTheory k) (j : ℕ) (h : (K.polygonPairs L j).TransverseAt K.cutY) :
    (K.polygonPairs L j).restrictBank h .neg = Filling.BankRestriction.empty K.cutY .neg := by
  simp only [Filling.restrictBank, Filling.BankRestriction.empty]
  congr 1
  · exact polygonPairs_surface_pullback_of_nonpos j Subtype.val Subtype.property
  · change Subtype.val ⁻¹' (⋃ i : Fin 0, (K.polygonPairs L j).chart i '' Metric.ball 0 1)ᶜ = univ
    simp

/-- The actual negative-bank restriction of the cap-supported lift reads the
specified exterior vacuum cycle (X l.8164–8169, F l.275–280). -/
theorem CapLift.markNeg_eq_emptyNeg {E : ClosedEvaluation k L K.X K.o K.cutY} {j : ℕ}
    (D : CapLift E j) :
    HEq (E.caps.markNeg (CutTangle.ofFilling D.transverse D.lift)
      ((K.polygonPairs L j).restrictBank D.transverse .neg)
      ((K.polygonPairs L j).restrictBankLift D.transverse E.thom D.lift .neg)
      (Filling.BankRestriction.restrict_matches D.transverse D.lift .neg))
      ((E.capNeg.obj E.face.vacObj).cls E.emptyNeg E.emptyNeg_closed) :=
  (E.caps.markNeg_eq_vacuum (Filling.BankRestriction.restrict_matches D.transverse D.lift .neg)
    D.tangle_vacuum (K.polygonPairs_negativeBank_eq_empty L j D.transverse)
    (eq_empty_iff_forall_notMem.mpr fun x hx =>
      off_closedDisk x.val.property (D.tube_cap ⟨x.val.val, x.property⟩ hx))
    (fun z => D.path_cap z.1 ⟨z.2.val.val, z.2.property⟩ (off_closedDisk z.2.val.property))).trans
      (heq_of_eq E.emptyNeg_mark.symm)

/-- The positive-bank restriction uses the actual lifted parallels and
reads the prescribed positive torus cycle (X l.8164–8170, F l.275–280). -/
theorem CapLift.markPos_eq_torusPos {E : ClosedEvaluation k L K.X K.o K.cutY} {j : ℕ}
    (D : CapLift E j) :
    HEq (E.caps.markPos (CutTangle.ofFilling D.transverse D.lift)
      ((K.polygonPairs L j).restrictBank D.transverse .pos)
      ((K.polygonPairs L j).restrictBankLift D.transverse E.thom D.lift .pos)
      (Filling.BankRestriction.restrict_matches D.transverse D.lift .pos))
      ((E.capPos.obj E.face.vacObj).cls (E.torusPos (K.cap 0) (K.cap_pos 0) j)
        (E.torusPos_closed (K.cap 0) (K.cap_pos 0) j)) := by
  let B := (K.polygonPairs L j).restrictBank D.transverse .pos
  let lift := (K.polygonPairs L j).restrictBankLift D.transverse E.thom D.lift .pos
  have mark (t : E.face.Link) (hm : B.Matches lift t) (ht : t = E.face.vac) :
      HEq (E.caps.markPos t B lift hm)
        ((E.capPos.obj E.face.vacObj).cls (E.torusPos (K.cap 0) (K.cap_pos 0) j)
          (E.torusPos_closed (K.cap 0) (K.cap_pos 0) j)) := by
    subst t
    exact heq_of_eq (E.pos_mark _ _ D.transverse lift hm).symm
  exact mark _ (Filling.BankRestriction.restrict_matches D.transverse D.lift .pos) D.tangle_vacuum

/-- The ordinary filling map on the cap-supported reading gives the length-zero
pairing between the marked parallel pairs and the exterior vacuum
(X l.8164–8170, F l.275–280). -/
theorem CapLift.pair_eq_barClass (E : ClosedEvaluation k L K.X K.o K.cutY) (j : ℕ)
    (D : CapLift E j) :
    E.caps.pair (K.polygonPairs L j) D.transverse D.lift =
      DGCat.barClass E.capPos E.capNeg E.face.vacObj
        (E.torusPos (K.cap 0) (K.cap_pos 0) j) E.emptyNeg
        (E.torusPos_closed (K.cap 0) (K.cap_pos 0) j) E.emptyNeg_closed E.emptyNeg_deg :=
  D.pair_eq.trans (E.fromLasagna_torus (K.cap 0) (K.cap_pos 0) j)

/-- The uncompressed auxiliary placement has its second torus at `(2,0)`.
The radius-one exterior comparison uses the compressed filling above
(X l.429–434, 8164–8169). -/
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
