module

public import ExoticS4.Lib.Gl2.Tangle.Movie.BentMorse
public import ExoticS4.Lib.Gl2.Tangle.LeeStates

/-!
# The signed split saddle in orientation coordinates

For a crossingless circle the orientation vectors are the idempotents
`(1 + X) / 2` and `(1 - X) / 2`, multiplied by the undotted cup.
The two-circle output has the corresponding product coordinates.
See Ren–Willis Proposition 2.8(2,5) and Appendix B, and F l.1294–1306.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MovieTool.BentMorse

open Equiv CategoryTheory
open scoped Web

variable {R : Type} [CommRing R] [Algebra ℚ R] [Invertible (2 : R)] (P : Pigments R)

/-- Put the rational orientation coefficients of the incoming circle in the
undotted-cup normalization (Ren–Willis l.1843–1850, 1871–1872). -/
def splitInputState (x : Bool → ℚ) : ColFun Bool R :=
  P.lam (swap false true) * fun σ => algebraMap ℚ R (x (σ false))

/-- The two-circle orientation coordinates of the split, in the order of the
two closed arc labels (Ren–Willis l.1855–1859). -/
def splitCoordinates (x : Bool → ℚ) (σ : Bool → Bool) : ℚ :=
  if σ false = σ true then (if σ false then -2 else 2) * x (σ false) else 0

/-- Read an outgoing orientation coefficient relative to the product cup
(Ren–Willis l.1843–1859). -/
def splitOutputState (x : (Bool → Bool) → ℚ) : ColFun Bool R :=
  P.lam (1 : Perm Bool) * fun σ => algebraMap ℚ R (x σ)

private theorem split_dotSum (h : (P.r false : R) ^ 2 = 2) (σ : Bool → Bool) :
    P.dot false σ + P.dot true σ =
      algebraMap ℚ R (if σ false = σ true then if σ false then -2 else 2 else 0) := by
  by_cases hc : σ false = σ true
  · rw [P.dot_add_dot_apply_of_eq hc, ite_eq_left hc]
    have ht : (P.r true : R) ^ 2 = -2 := by
      linear_combination P.sq_add_sq - h
    rw [← hc]
    cases hb : σ false <;>
      norm_num [h, ht, hb, map_ofNat (algebraMap ℚ R) 2]
  · rw [P.dot_add_dot_apply_of_ne hc, ite_eq_right hc, map_zero]

/-- Every incoming orientation label gives an actual generated state over
`ℚ`. The dot polynomial interpolates on the two pigments using the
Ren–Willis idempotents (l.1843–1850, 1871–1872). -/
theorem splitInputState_mem (h : (P.r false : R) ^ 2 = 2) (x : Bool → ℚ) :
    splitInputState P x ∈ P.homSub ℚ (swap false true) := by
  let a : ℚ := (x false + x true) / 2
  let d : ℚ := (x false - x true) / 2
  refine P.mem_homSub.mpr ⟨a • 1 + d • P.dot false,
    add_mem (Submodule.smul_mem (P.dotAlg ℚ Bool).toSubmodule a (one_mem (P.dotAlg ℚ Bool)))
      (Submodule.smul_mem (P.dotAlg ℚ Bool).toSubmodule d (P.dot_mem false)), ?_⟩
  have ht : (P.r true : R) ^ 2 = -2 := by
    linear_combination P.sq_add_sq - h
  have hd (σ : Bool → Bool) : P.dot false σ = algebraMap ℚ R (if σ false then -1 else 1) := by
    cases hb : σ false <;> simp [Pigments.dot, hb, h, ht, mul_comm]
  funext σ
  simp only [splitInputState, Pi.mul_apply, Pi.add_apply, Pi.one_apply, hd,
    Algebra.smul_def]
  congr 1
  change algebraMap ℚ R a * 1 + algebraMap ℚ R d *
    algebraMap ℚ R (if σ false then -1 else 1) = algebraMap ℚ R (x (σ false))
  rw [mul_one, ← map_mul, ← map_add]
  congr 1
  cases σ false <;> simp only [Bool.false_eq_true, ite_false, ite_true, a, d] <;> ring

/-- Dividing out the outgoing cup recovers the rational orientation
coefficients, even in a proper pigment extension (F l.1196–1200, 1303). -/
theorem splitOutputState_injective (inj : Function.Injective (algebraMap ℚ R)) :
    Function.Injective (splitOutputState P) := by
  intro v w he
  have hn (x : (Bool → Bool) → ℚ) :
      splitOutputState P x * P.theta = fun σ => algebraMap ℚ R (x σ) := by
    rw [splitOutputState, mul_right_comm, P.lam_one_mul_theta, one_mul]
  funext σ
  exact inj (congrFun ((hn v).symm.trans ((congrArg (· * P.theta) he).trans (hn w))) σ)

/-- For either retained port the closed foam is the actual transposition
saddle. In the rational cup coordinates its two diagonal coefficients are
`2` and `-2`, and its mixed output coordinates vanish (F l.1272–1283,
1294–1306, Ren–Willis l.428–438). -/
theorem stateAction_closedSplit (h : (P.r false : R) ^ 2 = 2) (b : Bool)
    (x : Bool → ℚ) :
    stateAction (k := ℚ) ((closedSaddle (P := P) (k := ℚ) true b).val)
      (splitInputState P x) = splitOutputState P (splitCoordinates x) := by
  let W : Web Empty Bool := ⟨swap false true, Function.Embedding.ofIsEmpty⟩
  let f : ColFun Bool R := fun σ => algebraMap ℚ R (x (σ false))
  let V : Web Bool Bool := (FoamCat.swapArcs (P := P) (k := ℚ)).web
  let cut := Bent.cut b
  let close := noCuts Unit
  have hW : (V.reindex cut).reindex close = W :=
    Web.ext rfl (Function.Embedding.ext (fun x => nomatch x))
  have hmat : (closedSaddle (P := P) (k := ℚ) true b).val = W.saddleMat P false true :=
    calc
      _ = ((V.reindex cut).reindex close).proj ⬝
          ((V.reindex cut).proj ⬝ V.saddleMat P false true) := rfl
      _ = W.saddleMat P false true := by rw [Web.reindex_saddleMat, Web.reindex_saddleMat, hW]
  rw [hmat]
  change stateAction (k := ℚ) (W.saddleMat P false true) (P.lam W.next * f) = _
  rw [stateAction_saddle (k := ℚ) P W false true Bool.false_ne_true]
  have hcycle : (swap false true).SameCycle false true :=
    ⟨1, by simp⟩
  have hsplit := P.lam_mul_lam_swap_mul_theta_of_sameCycle (swap false true)
    Bool.false_ne_true hcycle
  funext σ
  have hm := congrFun hsplit σ
  simp only [Pi.mul_apply, mul_assoc, swap_mul_self, Pi.add_apply] at hm
  change (P.lam (swap false true) σ * f σ) * P.lam (swap false true) σ * P.theta σ =
    P.lam (1 : Perm Bool) σ * algebraMap ℚ R (splitCoordinates x σ)
  calc
    _ = (P.lam (swap false true) σ *
        (P.lam (swap false true) σ * P.theta σ)) * f σ := by ring
    _ = _ := by
      rw [hm, split_dotSum P h, splitCoordinates]
      by_cases hc : σ false = σ true
      · simp only [ite_eq_left hc, f, map_mul, mul_assoc]
      · simp only [ite_eq_right hc, map_zero, mul_zero, zero_mul]

end ExoticS4.Gl2.Tangle.MovieTool.BentMorse
