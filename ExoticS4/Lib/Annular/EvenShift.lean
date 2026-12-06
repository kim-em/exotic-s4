module

public import ExoticS4.Lib.Annular.DerivedModules

/-!
# The independent even internal shift

The grading character `j` translates quantum weight by `2 * j` at fixed perverse
degree. Both the differential sign and the parity operator are unchanged
(X 3865–3871, 4202–4204).
-/

@[expose] public section

namespace ExoticS4

variable {k : Type} [CommRing k]

/-- Internal translation by quantum weight `2 * j`, at fixed `δ = h + q`. -/
@[reducible] def GComplex.evenShift (A : GComplex k) (j : ℤ) : GComplex k where
  V := A.V
  deg h q := A.deg (h + 2 * j) (q - 2 * j)
  d := A.d
  sgn := A.sgn
  isInternal := A.isInternal_reindex
    ⟨fun p => (p.1 + 2 * j, p.2 - 2 * j), fun p => (p.1 - 2 * j, p.2 + 2 * j),
      fun _ => by simp, fun _ => by simp⟩
  d_sq := A.d_sq
  d_deg h q x hx := by simpa only [add_right_comm h 1 (2 * j)] using A.d_deg _ _ x hx
  sgn_deg h q x hx := by
    simpa only [Int.negOnePow_add, Int.negOnePow_two_mul, mul_one] using A.sgn_deg _ _ x hx

/-- Regrading translates the homogeneous pieces of cohomology. -/
theorem GComplex.Hdeg_evenShift (A : GComplex k) (j h q : ℤ) :
    (A.evenShift j).Hdeg h q = A.Hdeg (h + 2 * j) (q - 2 * j) := rfl

/-- Forgetting internal degree makes every even internal shift invisible in `Hδ`. -/
theorem GComplex.Hδ_evenShift (A : GComplex k) (j n : ℤ) :
    (A.evenShift j).Hδ n = A.Hδ n :=
  le_antisymm (iSup_le fun h => A.Hdeg_le_Hδ (h := h + 2 * j) (q := n - h - 2 * j) (by omega))
    (iSup_le fun h => (by simpa [Hdeg_evenShift] using
      ((A.evenShift j).Hdeg_le_Hδ (h := h - 2 * j) (q := n - h + 2 * j) (n := n) (by omega))))

/-- Even internal shift of a right dg module, with its original action (X 3868–3871). -/
@[reducible] def DGCat.RightModule.evenShift {C : DGCat k} (M : C.RightModule) (j : ℤ) :
    C.RightModule where
  obj c := (M.obj c).evenShift j
  act a b :=
    { f := (M.act a b).f
      comm := (M.act a b).comm
      deg_le h q := GComplex.tensorDeg_le _ _ fun h₁ q₁ m f hm hf =>
        M.actR_mem a b (h₁ := h₁ + 2 * j) (q₁ := q₁ - 2 * j) hm hf (by omega) (by omega) }
  act_id := M.act_id
  act_act := M.act_act

/-- The specified shift of a Yoneda module in the localization used by C9. -/
noncomputable def DGCat.shiftedRepresentable (C : DGCat k) (a : C.Obj) (j : ℤ) :
    C.DerivedRightModules :=
  C.rightModuleQuasiIso.Q.obj ((C.coyoneda a).evenShift j)

end ExoticS4
