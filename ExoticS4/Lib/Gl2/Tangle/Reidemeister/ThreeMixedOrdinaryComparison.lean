/- Ordinary differential coefficients of the mixed R3 reductions (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedSchurSupport
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedCubeEdges

/-!
# Ordinary mixed R3 differential entries

The signed cube-edge formulas reduce the ordinary entries to finite checks of
boundary colours. The two Schur positions are handled separately.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false

/-- The ordinary boundary encoding written with its explicit arc labels. -/
def mixedFiniteEncoding (w p q : Bool) (i : Fin 5) (σ : Fin 3 → Bool) : Arcs → Bool :=
  if mixedCommonMask w p q i =
      ((!(normalBits w i).1.1, !(normalBits w i).1.2), !(normalBits w i).2)
  then fun x => σ (normalColourLabels w i x) else secondExpand w σ

/-- The finite encoding recovers the actual cylinder's chosen state. -/
theorem mixedFiniteEncoding_eq (w p q : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    mixedFiniteEncoding w p q i σ = mixedCommonExpand w p q i σ := by
  simp [mixedFiniteEncoding, mixedCommonExpand, normalExpand_eq]

/-- One ordinary edge is recorded as its two active arcs and its negative sign. -/
def mixedEdgeSpec (w p q : Bool) (a b : (Bool × Bool) × Bool) :
    Option (Arcs × Arcs × Bool) :=
  if a.1.1 = false ∧ b.1.1 = true ∧ a.1.2 = b.1.2 ∧ a.2 = b.2 then
    some (topActiveArc w, .inl (.inl 2), false)
  else if a.1.1 = b.1.1 ∧ a.1.2 = false ∧ b.1.2 = true ∧ a.2 = b.2 then
    some (middleArc w, middleTwo, smoothingIndex p a.1.1)
  else if a.1.1 = b.1.1 ∧ a.1.2 = b.1.2 ∧ a.2 = false ∧ b.2 = true then
    some (lastArc w, .inr 2, smoothingIndex p a.1.1 != smoothingIndex q a.1.2)
  else none

/-- Preserve only the sign and pigment of the ordinary state coefficient. -/
def mixedOrdinaryCode (w p q : Bool) (i j : Fin 5) (σ : Fin 3 → Bool) : Option (Bool × Bool) :=
  match mixedEdgeSpec w p q (mixedCommonBits w p q i) (mixedCommonBits w p q j) with
  | none => none
  | some (u, v, neg) =>
    let s := mixedFiniteEncoding w p q i σ
    let t := mixedFiniteEncoding w p q j σ
    if s = t ∧ s u = s v then some (neg, s u) else none

/-- Either word can acquire a Schur correction at these common positions. -/
def MixedEitherCorner (p q : Bool) (i j : Fin 5) : Prop :=
  if q then (i = 2 ∨ i = 3) ∧ j = mixedDegreeZeroTurnbacks p q
  else i = mixedDegreeZeroTurnbacks p q ∧ (j = 2 ∨ j = 3)

instance (p q : Bool) (i j : Fin 5) : Decidable (MixedEitherCorner p q i j) := by
  cases q <;> unfold MixedEitherCorner <;> dsimp <;> infer_instance

/-- Across both words the ordinary coefficient codes agree whenever neither has a Schur term. -/
theorem mixedOrdinaryCode_compare (p q : Bool) (i j : Fin 5) (σ : Fin 3 → Bool)
    (h : ¬ MixedEitherCorner p q i j) :
    mixedOrdinaryCode true p q i j σ = mixedOrdinaryCode false (!p) q i j σ := by
  decide +revert

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The ordinary expanded edge is the original edge with its object transports. -/
theorem mixedExpandedEntry_eq_signedCubeArrow (w p q : Bool) (i j : Fin 5) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).d
        (mixedCommonExpandedIndex w p q i) (mixedCommonExpandedIndex w p q j) =
      eqToHom (mixedCommonIndex_obj w p q i) ≫
        signedCubeArrow w p q (!p) (mixedCommonBits w p q i) (mixedCommonBits w p q j) ≫
          eqToHom (mixedCommonIndex_obj w p q j).symm := by
  rw [signedDelooped_d_apply]
  let u (t : Fin 5) := signedIndex (P := P) (k := k) w p q (!p) (mixedCommonBits w p q t)
  let v (t : Fin 5) := signedPlainIndex w p q (!p) (u t) (mixedCommon_ne_circle w p q t)
  change (signedDeloopVertexIso w p q (!p) (u i)).inv (v i).2 PUnit.unit ≫
      (signedWord w p q (!p)).complex.d (u i) (u j) ≫
        (signedDeloopVertexIso w p q (!p) (u j)).hom PUnit.unit (v j).2 = _
  dsimp only [u, v]
  rw [signedPlainIndex_inv, signedPlainIndex_hom]
  simp [signedCubeArrow, Category.assoc]

/-- The ordinary expanded edge in the common boundary coordinates. -/
theorem mixedExpandedEntry_common_coeff (w p q : Bool) (i j : Fin 5) (σ τ : Fin 3 → Bool) :
    ((mixedReducedCylinder (P := P) (k := k) w p q i).hom ≫
      (signedDeloopedComplex w p q (!p)).d
        (mixedCommonExpandedIndex w p q i) (mixedCommonExpandedIndex w p q j) ≫
          (mixedReducedCylinder w p q j).inv).val σ τ =
      signedCubeMatrix (P := P) (k := k) w p q (!p)
        (mixedCommonBits w p q i) (mixedCommonBits w p q j)
        (mixedCommonExpand w p q i σ) (mixedCommonExpand w p q j τ) := by
  rw [mixedExpandedEntry_eq_signedCubeArrow]
  simp only [mixedReducedCylinder, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rw [mixedCommonCylinder_transport_apply, signedCubeArrow_val]

/-- The actual mixed reduced differential in the common boundary charts. -/
def mixedReducedDiff (w p q : Bool) (i j : Fin 5) :
    (⟨Fin 3, normalWeb i, mixedCommonDegree w p q i⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Fin 3, normalWeb j, mixedCommonDegree w p q j⟩ : FoamCat P k (Fin 3)) :=
  (mixedReducedCylinder w p q i).hom ≫
    (mixedReducedComplex w p q).d (mixedCommonIndex w p q i) (mixedCommonIndex w p q j) ≫
      (mixedReducedCylinder w p q j).inv

/-- The actual off-corner entry evaluates the signed cube matrix. -/
theorem mixedReducedDiff_off_corner (w p q : Bool) (i j : Fin 5)
    (h : if q then ¬ (i = (if w then 3 else 2) ∧
      j = mixedDegreeZeroTurnbacks (if w then p else !p) true)
    else ¬ (i = mixedDegreeZeroTurnbacks (if w then p else !p) false ∧
      j = (if w then 3 else 2))) (σ τ : Fin 3 → Bool) :
    (mixedReducedDiff (P := P) (k := k) w p q i j).val σ τ =
      signedCubeMatrix (P := P) (k := k) w p q (!p)
        (mixedCommonBits w p q i) (mixedCommonBits w p q j)
        (mixedCommonExpand w p q i σ) (mixedCommonExpand w p q j τ) := by
  cases q
  · rw [mixedReducedDiff, mixedReduced_negativeMiddle_offCorner w p i j h]
    exact mixedExpandedEntry_common_coeff w p false i j σ τ
  · rw [mixedReducedDiff, mixedReduced_positiveMiddle_offCorner w p i j h]
    exact mixedExpandedEntry_common_coeff w p true i j σ τ

/-- A supported edge has the signed diagonal matrix specified by its active arcs. -/
def mixedEdgeMatrix (w p q : Bool) (a b : (Bool × Bool) × Bool) :
    Matrix (Arcs → Bool) (Arcs → Bool) R :=
  match mixedEdgeSpec w p q a b with
  | none => 0
  | some (u, v, neg) =>
      (bif neg then Neg.neg else id) (Matrix.diagonal (fun σ : Arcs → Bool =>
        Web.chi ((resolution w (smoothingIndex p a.1.1) (smoothingIndex q a.1.2)
          (smoothingIndex (!p) a.2)).Adm σ ∧ σ u = σ v) * (P.r (σ u) : R)))

/-- The three axis formulas and the vanishing test evaluate every mixed cube entry. -/
theorem mixedCubeMatrix_eq_edgeMatrix (w p q : Bool) (a b : (Bool × Bool) × Bool) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) a b =
      mixedEdgeMatrix (P := P) w p q a b := by
  rcases a with ⟨⟨a₁, a₂⟩, a₃⟩
  rcases b with ⟨⟨b₁, b₂⟩, b₃⟩
  by_cases h₁ : a₁ = false ∧ b₁ = true ∧ a₂ = b₂ ∧ a₃ = b₃
  · rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩
    rw [mixedCube_first]
    simp [mixedEdgeMatrix, mixedEdgeSpec, smoothingIndex]
  by_cases h₂ : a₁ = b₁ ∧ a₂ = false ∧ b₂ = true ∧ a₃ = b₃
  · rcases h₂ with ⟨rfl, rfl, rfl, rfl⟩
    rw [mixedCube_middle]
    simp [mixedEdgeMatrix, mixedEdgeSpec, smoothingIndex]
  by_cases h₃ : a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = false ∧ b₃ = true
  · rcases h₃ with ⟨rfl, rfl, rfl, rfl⟩
    rw [mixedCube_last]
    simp [mixedEdgeMatrix, mixedEdgeSpec, smoothingIndex]
  · have h : ¬ SignedCubeStep ((a₁, a₂), a₃) ((b₁, b₂), b₃) := by
      simp [SignedCubeStep, h₁, h₂, h₃]
    rw [mixedCube_zero_of_no_step _ _ _ _ _ h]
    simp [mixedEdgeMatrix, mixedEdgeSpec, h₁, h₂, h₃]

/-- Read the signed pigment carried by a coefficient code. -/
def mixedCodeScalar (P : Pigments R) : Option (Bool × Bool) → R
  | none => 0
  | some (neg, pigment) => bif neg then -(P.r pigment : R) else P.r pigment

/-- Evaluating the ordinary cube on the encoded states reads its finite coefficient code. -/
theorem mixedCubeMatrix_common_diag_code (w p q : Bool) (i j : Fin 5)
    (σ : Fin 3 → Bool) :
    signedCubeMatrix (P := P) (k := k) w p q (!p)
      (mixedCommonBits w p q i) (mixedCommonBits w p q j)
      (mixedCommonExpand w p q i σ) (mixedCommonExpand w p q j σ) =
      mixedCodeScalar P (mixedOrdinaryCode w p q i j σ) := by
  rw [mixedCubeMatrix_eq_edgeMatrix]
  have ha : (resolution w (smoothingIndex p (mixedCommonBits w p q i).1.1)
      (smoothingIndex q (mixedCommonBits w p q i).1.2)
      (smoothingIndex (!p) (mixedCommonBits w p q i).2)).Adm (mixedCommonExpand w p q i σ) :=
    mixedCommonExpand_adm w p q i σ
  unfold mixedEdgeMatrix mixedOrdinaryCode
  simp only [mixedFiniteEncoding_eq]
  split
  next he => simp [he, mixedCodeScalar]
  next u v neg he =>
    rw [he]
    by_cases h : mixedCommonExpand w p q i σ = mixedCommonExpand w p q j σ
    · rw [← h]
      by_cases hc : mixedCommonExpand w p q i σ u = mixedCommonExpand w p q i σ v
      all_goals cases neg <;>
        simp [hc, mixedCodeScalar, Web.chi, ha]
    · cases neg <;> simp [h, mixedCodeScalar]

/-- Outside the two Schur positions the actual mixed reduced differentials agree. -/
theorem mixedReducedDiff_compare_off_corners (p q : Bool) (i j : Fin 5)
    (h : ¬ MixedEitherCorner p q i j) :
    (mixedReducedDiff (P := P) (k := k) true p q i j).val =
      (mixedReducedDiff (P := P) (k := k) false (!p) q i j).val := by
  ext σ τ
  by_cases he : σ = τ
  · subst τ
    have hl : if q then ¬ (i = (if true then 3 else 2) ∧
      j = mixedDegreeZeroTurnbacks (if true then p else !p) true)
      else ¬ (i = mixedDegreeZeroTurnbacks (if true then p else !p) false ∧
        j = (if true then 3 else 2)) := by
      cases q <;> simp [MixedEitherCorner] at h ⊢ <;> tauto
    have hr : if q then ¬ (i = (if false then 3 else 2) ∧
      j = mixedDegreeZeroTurnbacks (if false then !p else !!p) true)
      else ¬ (i = mixedDegreeZeroTurnbacks (if false then !p else !!p) false ∧
        j = (if false then 3 else 2)) := by
      cases q <;> simp [MixedEitherCorner] at h ⊢ <;> tauto
    rw [mixedReducedDiff_off_corner _ _ _ _ _ hl, mixedReducedDiff_off_corner _ _ _ _ _ hr,
      mixedCubeMatrix_common_diag_code, mixedCubeMatrix_common_diag_code,
      mixedOrdinaryCode_compare p q i j σ h]
  · exact (normalHom_offDiagonal (mixedReducedDiff true p q i j) σ τ he).trans
      (normalHom_offDiagonal (mixedReducedDiff false (!p) q i j) σ τ he).symm

end ExoticS4.Gl2.Tangle.ReidemeisterThree
