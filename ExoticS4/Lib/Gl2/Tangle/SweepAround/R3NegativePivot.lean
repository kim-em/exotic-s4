/- The other incoming pivot for the all-negative sweep passage. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeCoefficients

/-! # The source pivot for the all-negative sweep passage

In the all-negative clip of MWW (3.4) (lines 649–667), the moving strand
leaves the last crossing internal on the source side. The Gaussian pivot
from `001` to the cap summand of `101` respects this choice of internal
crossing. It uses the first tensor saddle.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree

open CategoryTheory
open scoped Web

set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private def sweepExpand (σ : Fin 3 → Bool) : Arcs → Bool :=
  circleExpand false (Web.extend (σ 1) σ)

private theorem sweep_adm (σ : Arcs → Bool) :
    (resolution false false false true).Adm σ ↔ σ = sweepExpand (boundary σ) := by
  simp [Web.Adm, resolution_next, resolution_out, Set.mem_range, funext_iff,
    Sum.forall, Fin.forall_fin_succ, Fin.exists_fin_succ, sweepExpand, circleExpand,
    Web.extend, boundary, successor, smoothing, Equiv.swap_apply_def]
  grind

private theorem sweep_boundary (σ : Fin 3 → Bool) : boundary (sweepExpand σ) = σ := by
  funext c
  fin_cases c <;> rfl

private theorem sweepExpand_injective : Function.Injective sweepExpand :=
  fun σ τ h => (sweep_boundary σ).symm.trans
    ((congrArg boundary h).trans (sweep_boundary τ))

private theorem sweep_adm_colours (σ : Arcs → Bool) (τ : Fin 3 → Bool) :
    ((resolution false false false true).Adm σ ∧ boundary σ = τ) ↔ σ = sweepExpand τ :=
  ⟨fun h => (sweep_adm σ).mp h.1 |>.trans (congrArg sweepExpand h.2),
    fun h => ⟨(sweep_adm σ).mpr (h.trans (congrArg sweepExpand
      ((congrArg boundary h).trans (sweep_boundary τ))).symm),
      (congrArg boundary h).trans (sweep_boundary τ)⟩⟩

/-- The first-factor saddle of `212` followed by the cap of its circle. -/
def negativeSweepPivot :
    (right (P := P) (k := k) false).complex.X.X ((false, false), true) ⟶
      (⟨Fin 3, smoothing false true, 2⟩ : FoamCat P k (Fin 3)).shiftBy (-1) :=
  (right (P := P) (k := k) false).complex.d ((false, false), true) ((true, false), true) ≫
    (circleVertexDelooping false false).hom PUnit.unit true

private theorem capTransport_val {C : Type} {X : FoamCat P k C}
    {W : Web C X.E} (h : X = (⟨X.E, W, X.shift⟩ : FoamCat P k C)) :
    (eqToHom h).val = W.proj := by
  cases X
  cases h
  rfl

private theorem negativeSweepPivot_matrix :
    (negativeSweepPivot (P := P) (k := k)).val =
      negativeCubeMatrix (P := P) (k := k) false false false true true false true ⬝
        (circleProjection (P := P) (k := k) false 2).val := by
  simp only [negativeSweepPivot, circleVertexDelooping_cap,
    FoamCat.comp_val, capTransport_val, ← Matrix.mul_assoc, negativeCubeMatrix]
  exact congrArg (fun M => M ⬝ (circleProjection (P := P) (k := k) false 2).val)
    ((right (P := P) (k := k) false).complex.d
      (vertex false false false false true)
      (vertex false false true false true)).property.supported.mul_proj

private theorem sweep_state (σ : Arcs → Bool) :
    (resolution false false false true).Adm σ ↔
      (resolution false true false true).Adm σ ∧
        σ (.inl (.inl 1)) = σ (.inl (.inl 2)) := by
  simp [Web.Adm, resolution_next, resolution_out, Set.mem_range, Sum.forall,
    Fin.forall_fin_succ, Fin.exists_fin_succ, successor, smoothing, Equiv.swap_apply_def]
  grind

private theorem negativeSweepPivot_val (σ : Arcs → Bool) (τ : Fin 3 → Bool) :
    (negativeSweepPivot (P := P) (k := k)).val σ τ = Web.chi (σ = sweepExpand τ) := by
  rw [negativeSweepPivot_matrix, negativeTop_edge_val, Matrix.diagonal_mul,
    circleProjection_apply, ← sweep_adm_colours]
  change Web.chi ((resolution false false false true).Adm σ ∧
      σ (.inl (.inl 1)) = σ (.inl (.inl 2))) * (P.r (σ (.inl (.inl 1))) : R) *
      (Web.chi ((resolution false true false true).Adm σ ∧ boundary σ = τ) *
        ↑((P.r (σ (.inl (.inl 2))))⁻¹)) = _
  by_cases h : (resolution false false false true).Adm σ
  · obtain ⟨hc, hs⟩ := (sweep_state σ).mp h
    simp [Web.chi, h, hc, hs]
  · simp [Web.chi, h]

private def sweepPivotMatrix : Matrix (Arcs → Bool) (Fin 3 → Bool) R :=
  fun σ τ => Web.chi (σ = sweepExpand τ)

omit [Invertible (2 : R)] in
private theorem sweepPivot_mul_transpose (σ τ : Arcs → Bool) :
    ((sweepPivotMatrix (R := R)) ⬝ sweepPivotMatrix.transpose) σ τ =
        (resolution false false false true).proj σ τ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sweepPivotMatrix]
  rw [Finset.sum_eq_single (boundary σ)]
  · by_cases h : (resolution false false false true).Adm σ
    · have hs := (sweep_adm σ).mp h
      by_cases he : σ = τ
      · subst τ
        simp [Web.chi, hs.symm, Web.proj, h]
      · simp [Web.chi, hs.symm, Web.proj, he, Ne.symm he]
    · have hn : σ ≠ sweepExpand (boundary σ) := fun hn => h ((sweep_adm σ).mpr hn)
      by_cases he : σ = τ
      · subst τ
        simp [Web.chi, hn, Web.proj, h]
      · simp [Web.chi, hn, Web.proj, he]
  · intro b _ hb
    simp [← sweep_adm_colours, Web.chi, Ne.symm hb]
  · simp

omit [Invertible (2 : R)] in
private theorem sweepPivot_transpose_mul (σ τ : Fin 3 → Bool) :
    ((sweepPivotMatrix (R := R)).transpose ⬝ sweepPivotMatrix) σ τ =
        (smoothing false true).proj σ τ := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sweepPivotMatrix]
  rw [Finset.sum_eq_single (sweepExpand σ)]
  · by_cases h : σ = τ <;> simp [Web.chi, sweepExpand_injective.eq_iff,
      Web.proj, smoothing_adm, h]
  · intro b _ hb
    simp [Web.chi, hb]
  · simp

/-- The `001` saddle followed by the cap is an isomorphism. Its inverse is the
reflected foam, since the saddle cancels the inverse circle coefficient. -/
def negativeSweepPivotIso :
    (right (P := P) (k := k) false).complex.X.X ((false, false), true) ≅
      (⟨Fin 3, smoothing false true, 2⟩ : FoamCat P k (Fin 3)).shiftBy (-1) where
  hom := negativeSweepPivot
  inv := FoamCat.reverseCylinder rfl negativeSweepPivot
  hom_inv_id := by
    apply FoamCat.hom_ext
    have h : (negativeSweepPivot (P := P) (k := k)).val = sweepPivotMatrix :=
      funext₂ negativeSweepPivot_val
    change (_ ⬝ (negativeSweepPivot (P := P) (k := k)).val.transpose) = _
    erw [h]
    exact funext₂ sweepPivot_mul_transpose
  inv_hom_id := by
    apply FoamCat.hom_ext
    have h : (negativeSweepPivot (P := P) (k := k)).val = sweepPivotMatrix :=
      funext₂ negativeSweepPivot_val
    change ((negativeSweepPivot (P := P) (k := k)).val.transpose ⬝ _) = _
    erw [h]
    exact funext₂ sweepPivot_transpose_mul

/-- The `001` source is distinct from the circle vertex `101`. -/
theorem negativeSweepSource_ne_circle :
    vertex (P := P) (k := k) false false false false true ≠ circleVertex false false :=
  show ((false, false), true) ≠ ((true, false), true) from by decide

/-- The first index of the adapted source pivot in the delooped right word. -/
def negativeSweepSource : (deloopedComplex (P := P) (k := k) false false).X.ι :=
  plainIndex false false (vertex false false false false true)
    negativeSweepSource_ne_circle

/-- The adapted source has the original `001` foam object. -/
theorem negativeSweepSource_obj :
    (deloopedComplex (P := P) (k := k) false false).X.X negativeSweepSource =
      (right (P := P) (k := k) false).complex.X.X ((false, false), true) :=
  object_cast (deloopedVertex_plain false false _ negativeSweepSource_ne_circle) PUnit.unit

/-- The same pivot on the actual summands of the delooped negative cube. -/
def negativeSweepExpandedIso :
    (deloopedComplex (P := P) (k := k) false false).X.X negativeSweepSource ≅
      (deloopedComplex false false).X.X (negativeFirstTarget false) :=
  eqToIso negativeSweepSource_obj ≪≫ negativeSweepPivotIso ≪≫
    (eqToIso (negativeFirstTarget_obj false)).symm

set_option maxHeartbeats 600000 in
-- Unfold the vertexwise transports only on the specified edge.
/-- The adapted pivot computes the actual differential entry just as the
original incoming pivot does (MWW (3.4), lines 649–667). -/
theorem negativeSweepExpanded_entry :
    (deloopedComplex (P := P) (k := k) false false).d
      negativeSweepSource (negativeFirstTarget false) = negativeSweepExpandedIso.hom := by
  rw [delooped_d_apply]
  change (deloopVertexIso false false (vertex false false false false true)).inv
      (plainIndex false false _ negativeSweepSource_ne_circle).2 PUnit.unit ≫
      (right false).complex.d (vertex false false false false true)
        (circleVertex false false) ≫
      (deloopVertexIso false false (circleVertex false false)).hom PUnit.unit
        (splitCircleIndex false false true).2 = _
  rw [plainIndex_inv false false _ negativeSweepSource_ne_circle,
    splitCircleIndex_hom false false true]
  simp only [negativeSweepExpandedIso, Iso.trans_hom, eqToIso.hom, Iso.symm_hom,
    eqToIso.inv, negativeSweepPivotIso, negativeSweepPivot, Category.assoc]
  rfl

/-- Cancel the incoming first-factor saddle of the all-negative sweep source. -/
def negativeSweepCancellation : Cx.SplitPivot (deloopedComplex (P := P) (k := k) false false) :=
  Cx.entryPivot _ negativeSweepSource (negativeFirstTarget false)
    (fun h => (show ((false, false), true) ≠ ((true, false), true) from by decide)
      (congrArg Sigma.fst h))
    (show (2 : ℤ) = 1 + 1 from by decide) negativeSweepExpandedIso negativeSweepExpanded_entry

end ExoticS4.Gl2.Tangle.ReidemeisterThree
