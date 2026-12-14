module

public import ExoticS4.Lib.Gl2.Tangle.FourEndBraid
public import ExoticS4.Lib.Gl2.Tangle.Movie.BentMorse
public import ExoticS4.Lib.Gl2.Tangle.Movie.Placement
public import ExoticS4.Lib.Gl2.Blanchet.ClosedTheta
public import ExoticS4.Lib.Movie.FoamUnzipFourEnds

/-!
# The middle crossing on the red-edge generator

For the word `++--`, insert the middle crossing at slots 1 and 2.
On the red-edge generator the smoothing that continues through the braid
without exchanging slots pairs `(01)(23)`. The oriented smoothing joins
the two old middle slots and the two new middle slots. This pairs
`(03)(12)`, with no internal circle. We use the actual crossing cone, with
its saddle and framing shifts (F l.1213–1219, 1257–1262, 1272–1283).
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.FourEndBraid

open CategoryTheory Equiv FoamCat
open scoped Web

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- The braid on the red-edge generator, in the alternating boundary
coordinates `false ↦ (0,1)` and `true ↦ (2,3)` for the incoming and
outgoing cuts (F l.1257–1262, 1281–1283). -/
def braidedRedEdge : Diagram P k Bool :=
  .positive twoArcs false true Bool.false_ne_true

/-- The positive cone contains the adjacent matching in homological degree
`-1`, with quantum shift `q` (F l.1281–1282). -/
theorem braidedRedEdge_first :
    (braidedRedEdge (P := P) (k := k)).complex.X.X false = twoArcs.shiftBy (-1) := rfl

/-- Joining the two old middle ends connects 0 to 3, leaving the new
middle ends paired. This is the nested matching in degree zero
(F l.1257–1262, 1281–1282). -/
theorem braidedRedEdge_last :
    (braidedRedEdge (P := P) (k := k)).complex.X.X true = swapArcs := by
  change (⟨Bool, ⟨swap false true * 1, Function.Embedding.refl Bool⟩, (-1 : ℤ) + 1⟩ :
    FoamCat P k Bool) = _
  rw [mul_one]
  rfl

/-- Identify both resolvents with the prescribed matchings of the four
marked slots. The incoming cuts are 0 and 2, and the outgoing cuts are
1 and 3 (F l.1203–1208, 1257–1262, 1281–1282). -/
theorem braidedRedEdge_resolution_ports (b : Bool) :
    adjacent.σ (if b then 2 else 0) = (if b then 3 else 1) ∧
    nested.σ (if b then 2 else 0) = (if swap false true b then 3 else 1) := by
  cases b <;> exact ⟨rfl, rfl⟩

local notation "K" => Diagram.complex (braidedRedEdge (P := P) (k := k))

private def mixed (i : Bool) : ((K).X.X i).E → Bool := by
  cases i <;> exact id

private theorem differential_mixed_row (i j : Bool) (τ : ((K).X.X j).E → Bool) :
    ((K).d i j).val (mixed (P := P) (k := k) i) τ = (0 : R) := by
  cases i <;> cases j <;> try rfl
  change (twoArcs (P := P) (k := k)).web.saddleMat P false true id τ = 0
  simp only [Web.saddleMat, Matrix.diagonal_apply, id_eq, Bool.false_eq_true,
    and_false, Web.chi, ite_false, zero_mul, ite_self]

private theorem differential_mixed_column (i j : Bool) (σ : ((K).X.X i).E → Bool) :
    ((K).d i j).val σ (mixed (P := P) (k := k) j) = (0 : R) := by
  cases i <;> cases j <;> try rfl
  change (twoArcs (P := P) (k := k)).web.saddleMat P false true σ id = 0
  by_cases h : σ = id
  · subst σ
    exact differential_mixed_row (P := P) (k := k) false true id
  · exact Matrix.diagonal_apply_ne _ h

private theorem mixed_admissible (i : Bool) : ((K).X.X i).web.Adm (mixed (P := P) (k := k) i) := by
  cases i <;> exact fun e he => (he ⟨e, rfl⟩).elim

/-- Neither degree of the braided red-edge web can be discarded. The
saddle has zero row and column at a mixed-pigment state of each
resolution, and the identity acts there by one. In particular the cone
cannot represent a single shifted alternating cup generator up to
homotopy (F l.1257–1262, 1281–1283). -/
theorem braidedRedEdge_not_single [Nontrivial R] (X : FoamCat P k Bool) (n : ℤ) :
    ¬ Nonempty (Cx.HEquiv K (Cx.single X n)) := by
  rintro ⟨e⟩
  have sameDegree (i : Bool) : n = (K).deg i := by
    by_contra h
    have hz : e.hom.f i () = 0 := by
      by_contra hn
      exact h (by simpa [Cx.single] using e.hom.deg i () hn)
    obtain ⟨H⟩ := e.hom_inv
    have he : (e.hom.f ≫ e.inv.f) i i =
        ((K).d ≫ H.h + H.h ≫ (K).d + 𝟙 (K).X) i i := congrFun (congrFun H.eq i) i
    rw [Mat_.add_apply, Mat_.add_apply, Mat_.comp_apply, Mat_.comp_apply, Mat_.comp_apply,
      Mat_.id_apply_self] at he
    change (∑ j : Unit, e.hom.f i j ≫ e.inv.f j i) =
      (∑ j : Bool, (K).d i j ≫ H.h j i) + (∑ j : Bool, H.h i j ≫ (K).d j i) +
        𝟙 ((K).X.X i) at he
    rw [Fintype.sum_unique, hz, Limits.zero_comp, Fintype.sum_bool, Fintype.sum_bool] at he
    let σ := mixed (P := P) (k := k) i
    have hm := congrArg (fun f : (K).X.X i ⟶ (K).X.X i => f.val σ σ) he
    have ho : (𝟙 ((K).X.X i) : (K).X.X i ⟶ (K).X.X i).val σ σ = (1 : R) := by
      exact (Web.proj_apply_self _ _).trans (Web.chi_pos (mixed_admissible (P := P) (k := k) i))
    simp only [zero_val, Matrix.zero_apply, add_val, Matrix.add_apply,
      comp_val, Matrix.mul_apply, differential_mixed_row, differential_mixed_column,
      σ, zero_mul, mul_zero, Finset.sum_const_zero, zero_add, ho] at hm
    exact zero_ne_one hm
  have h := (sameDegree false).symm.trans (sameDegree true)
  exact (by decide : (-1 : ℤ) ≠ 0) h

/-- The outer arc of the straight completion, with the cut order of the
alternating word (F l.1257–1262). -/
def straightExterior : DiagramContext P k Unit Bool :=
  .reglue (swap false true)
    (.close Equiv.boolEquivPUnitSumPUnit.toEmbedding (.right (.flat curlCore) .hole))

/-- The middle crossing on the already paired inner ends
(F l.1257–1262, 1281–1282). -/
def middleCurl : Diagram P k Unit :=
  .close curlEmb (.positive swapArcs false true Bool.false_ne_true)

/-- On the straight completion the middle ends are already paired, so the
crossing is a positive curl on the inner arc. The outer arc is stationary.
The final permutation puts the two cuts back into the alternating boundary
coordinates (F l.1257–1262, 1281–1282). -/
def braidedStraight : Diagram P k Bool :=
  straightExterior.plug middleCurl

/-- The nested matching after removal of its inner curl, retaining the
framing shift `q⁻¹` (F l.1282). -/
def straightAfterCurl : Diagram P k Bool :=
  straightExterior.plug (.flat (curlStrand.shiftBy 1))

/-- The explicit signed Reidemeister I contraction applies on the straight
completion with the outer strand present (F l.1257–1262, 1281–1283). -/
def braidedStraightEquiv :
    Cx.HEquiv (braidedStraight (P := P) (k := k)).complex straightAfterCurl.complex :=
  (straightExterior (P := P) (k := k)).mapHEquiv
    (X := middleCurl) (Y := .flat (curlStrand.shiftBy 1)) reidemeisterOnePos

/-- Close the braided red-edge web with the adjacent matching for the
identity permutation and the nested matching for the transposition
(F l.1205–1208, 1217–1229, 1257–1262). -/
def closeBraidedRedEdge (θ : Perm Bool) : Diagram P k Empty :=
  .close (MovieTool.BentMorse.noCuts Bool) (.reglue θ braidedRedEdge)

/-- The first closed resolution has one arc per marked segment. Its
permutation is the pairing of the closing cap (F l.1205–1208, 1281–1283). -/
def closureFirstWeb (θ : Perm Bool) : Web Empty Bool :=
  ⟨θ, Function.Embedding.ofIsEmpty⟩

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem close_other_web (θ : Perm Bool) :
    ((⟨1, Function.Embedding.refl Bool⟩ : Web Bool Bool).reglue θ).reindex
        (MovieTool.BentMorse.noCuts Bool) = closureFirstWeb θ := by
  apply Web.ext
  · exact Equiv.ext fun b => Web.reglue_next_out _ θ b
  · exact Subsingleton.elim _ _

/-- After either matching closure, the differential is the actual closed
saddle on the two marked arcs. The first smoothing has two circles for
the adjacent closure and one for the nested closure
(F l.1217–1229, 1281–1283). -/
theorem closeBraidedRedEdge_d (θ : Perm Bool) :
    ((closeBraidedRedEdge (P := P) (k := k) θ).complex.d false true).val =
      (closureFirstWeb θ).saddleMat P false true := by
  let W := (twoArcs (P := P) (k := k)).web
  let f := MovieTool.BentMorse.noCuts Bool
  change ((W.reglue θ).reindex f).proj ⬝ W.saddleMat P false true = _
  rw [← Web.reglue_saddleMat W θ, Web.reindex_saddleMat]
  exact congrArg (fun V : Web Empty Bool => V.saddleMat P false true) (close_other_web θ)

/-- In the adjacent closure the differential is multiplication in the
circle cup coordinates, with coefficient `+1`
(F l.1217–1229, 1281–1283). -/
theorem adjacentClosure_saddle (f : ColFun Bool R) :
    stateAction (k := k)
      ((closeBraidedRedEdge (P := P) (k := k) 1).complex.d false true).val
      (P.lam (1 : Perm Bool) * f) = P.lam (swap false true) * f := by
  rw [closeBraidedRedEdge_d]
  change stateAction (k := k) ((closureFirstWeb 1).saddleMat P false true)
    (P.lam (closureFirstWeb 1).next * f) = _
  rw [stateAction_saddle P _ _ _ Bool.false_ne_true, closureFirstWeb]
  calc
    _ = (P.lam (1 : Perm Bool) * P.lam (swap false true) * P.theta) * f := by ring
    _ = _ := by rw [P.lam_mul_lam_swap_mul_theta_of_not_sameCycle
      (1 : Perm Bool) Bool.false_ne_true (by simp), mul_one]

/-- In the nested closure the differential is comultiplication in the
circle cup coordinates. The two dotted outputs have coefficient `+1`
(F l.1217–1229, 1281–1283). -/
theorem nestedClosure_saddle (f : ColFun Bool R) :
    stateAction (k := k)
      ((closeBraidedRedEdge (P := P) (k := k) (swap false true)).complex.d false true).val
      (P.lam (swap false true) * f) =
        P.lam (1 : Perm Bool) * ((P.dot false + P.dot true) * f) := by
  rw [closeBraidedRedEdge_d]
  change stateAction (k := k) ((closureFirstWeb (swap false true)).saddleMat P false true)
    (P.lam (closureFirstWeb (swap false true)).next * f) = _
  rw [stateAction_saddle P _ _ _ Bool.false_ne_true, closureFirstWeb]
  calc
    _ = (P.lam (swap false true) * P.lam (swap false true) * P.theta) * f := by ring
    _ = _ := by
      have hc : (swap false true).SameCycle false true := ⟨1, by simp⟩
      rw [P.lam_mul_lam_swap_mul_theta_of_sameCycle _ Bool.false_ne_true hc,
        swap_mul_self, mul_assoc]

section Caps

variable (P)

/-- Close a coefficient state with the transpose of the cup with dot
polynomial `g`. The undotted cup is the product of the inverse pigments
of the circles (F l.1217–1227). -/
def resolutionCap (π : Perm Bool) (g v : ColFun Bool R) : R :=
  ∑ σ, P.lam π σ * g σ * v σ

private def inversePigment (b : Bool) : R := ((P.r b)⁻¹ : Rˣ)

private def pigmentDot (b : Bool) : R := ⅟2 * (P.r b : R) ^ 2

private theorem lam_two (σ : Bool → Bool) :
    P.lam 1 σ = inversePigment P (σ false) * inversePigment P (σ true) := by
  have h := congrFun (P.lam_one_mul_theta (O := Bool)) σ
  simp only [Pi.mul_apply, Pi.one_apply] at h
  have hinv : P.theta σ * (inversePigment P (σ false) * inversePigment P (σ true)) = 1 := by
    simp only [Pigments.theta, Fintype.prod_bool, inversePigment]
    calc
      _ = ((P.r (σ false) : R) * ((P.r (σ false))⁻¹ : Rˣ)) *
          ((P.r (σ true) : R) * ((P.r (σ true))⁻¹ : Rˣ)) := by ring
      _ = 1 := by simp
  calc
    _ = P.lam 1 σ * (P.theta σ * (inversePigment P (σ false) * inversePigment P (σ true))) := by
      rw [hinv, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]

private theorem lam_single (σ : Bool → Bool) :
    P.lam (swap false true) σ =
      if σ false = σ true then inversePigment P (σ false) else 0 := by
  have h := P.lam_swap_mul_theta_apply Bool.false_ne_true σ
  have he : P.lam (swap false true) σ =
      (P.lam (swap false true) σ * P.theta σ) * P.lam 1 σ := by
    have hc := congrFun (P.lam_one_mul_theta (O := Bool)) σ
    rw [mul_assoc, mul_comm (P.theta σ), ← Pi.mul_apply, hc, Pi.one_apply, mul_one]
  rw [he, h, lam_two]
  split_ifs with hs
  · rw [← mul_assoc]
    simp [inversePigment, hs]
  · exact zero_mul _

private theorem sum_colourings {M : Type} [AddCommMonoid M] (f : (Bool → Bool) → M) :
    (∑ σ, f σ) = ∑ s : Bool, ∑ t : Bool, f (fun b => bif b then t else s) :=
  ((Equiv.boolArrowEquivProd Bool).symm.sum_comp f).symm.trans <| by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ =>
      congrArg f (funext fun b => by cases b <;> rfl)

private theorem resolutionCap_single (f g : ColFun Bool R) :
    resolutionCap P (swap false true) g (P.lam (swap false true) * f) =
      ∑ b : Bool, inversePigment P b ^ 2 * (g (fun _ => b) * f (fun _ => b)) := by
  rw [resolutionCap, sum_colourings]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single s]
  · simp only [lam_single, Pi.mul_apply, Bool.cond_false, Bool.cond_true, ite_true]
    have h : (fun b : Bool => bif b then s else s) = fun _ => s :=
      funext fun b => by cases b <;> rfl
    rw [h]
    ring
  · intro t _ ht
    simp [lam_single, ht.symm]
  · simp

private theorem resolutionCap_two (f g : ColFun Bool R) :
    resolutionCap P 1 g (P.lam 1 * f) =
      ∑ s : Bool, ∑ t : Bool, (inversePigment P s ^ 2 * inversePigment P t ^ 2) *
        (g (fun b => bif b then t else s) * f (fun b => bif b then t else s)) := by
  rw [resolutionCap, sum_colourings]
  simp only [lam_two, Pi.mul_apply, Bool.cond_false, Bool.cond_true]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring

/-- The undotted cap trace with `n` dots on one circle
(F l.1219–1227; BHPW l.716–718). -/
def circleMoment (n : ℕ) : R :=
  ∑ b : Bool, (((P.r b)⁻¹ : Rˣ) : R) ^ 2 * (⅟2 * (P.r b : R) ^ 2) ^ n

/-- An undotted sphere evaluates to zero in the coefficient normalization
(F l.1220–1222). -/
@[simp] theorem circleMoment_zero : circleMoment P 0 = 0 := by
  simpa [circleMoment, Fintype.sum_bool, add_comm] using P.inv_sq_add_inv_sq

/-- A once-dotted sphere evaluates to one in the coefficient normalization
(F l.1221–1225). -/
@[simp] theorem circleMoment_one : circleMoment P 1 = 1 := by
  have hd (b : Bool) : inversePigment P b ^ 2 * pigmentDot P b = (⅟2 : R) := by
    simpa [inversePigment, pigmentDot, Pigments.dot] using
      P.inv_sq_mul_dot b (fun _ : Unit => false)
  change (∑ b : Bool, inversePigment P b ^ 2 * pigmentDot P b ^ 1) = 1
  simp only [pow_one, hd, Fintype.sum_bool, invOf_two_add_invOf_two]

/-- Two additional dots multiply the cap trace by the equivariant
parameter (F l.1196–1198). -/
theorem circleMoment_add_two (n : ℕ) :
    circleMoment P (n + 2) = P.teeVal * circleMoment P n := by
  rw [circleMoment, circleMoment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : pigmentDot P b ^ 2 = P.teeVal := by
    simpa only [pow_two, pigmentDot, Pigments.dot, Pi.mul_apply, Pigments.teeVal, Pigments.tee]
      using congrFun (P.dot_mul_dot (false : Bool)) (fun _ => b)
  change inversePigment P b ^ 2 * pigmentDot P b ^ (n + 2) =
    P.teeVal * (inversePigment P b ^ 2 * pigmentDot P b ^ n)
  rw [pow_add, h]
  ring

/-- The two-circle dot polynomial, ordered by the arcs marked `false`
and `true`. Exponents zero and one give the four cups and their dual
caps (F l.1217–1227). -/
def twoCircleDots (a b : ℕ) : ColFun Bool R := P.dot false ^ a * P.dot true ^ b

/-- For the one-circle cup basis, use the circle trace to pair a dot on
either side with the undotted disk on the other (F l.1217–1227). -/
theorem oneCircle_cap (a c : ℕ) :
    resolutionCap P (swap false true) (P.dot false ^ c)
      (P.lam (swap false true) * P.dot false ^ a) = circleMoment P (a + c) := by
  rw [resolutionCap_single, circleMoment]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Pi.pow_apply, Pigments.dot, pow_add, inversePigment]
  ring

/-- The complementary cap matrix on the two-circle cup basis is the
product of the two one-circle pairings (F l.1217–1227). -/
theorem twoCircle_cap (a b c d : ℕ) :
    resolutionCap P 1 (twoCircleDots P c d) (P.lam 1 * twoCircleDots P a b) =
      circleMoment P (a + c) * circleMoment P (b + d) := by
  rw [resolutionCap_two, circleMoment, circleMoment, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [twoCircleDots, Pi.mul_apply, Pi.pow_apply, Pigments.dot, pow_add,
    Bool.cond_false, Bool.cond_true, inversePigment]
  ring

/-- The adjacent closure of the actual braid differential has the
merging saddle matrix against all complementary caps. Taking the three
exponents in `{0,1}` tests both cup bases (F l.1217–1227, 1281–1283). -/
theorem adjacentClosure_saddle_cap (a b c : ℕ) :
    resolutionCap P (swap false true) (P.dot false ^ c)
      (stateAction (k := k)
        ((closeBraidedRedEdge (P := P) (k := k) 1).complex.d false true).val
        (P.lam 1 * twoCircleDots P a b)) = circleMoment P (a + b + c) := by
  rw [adjacentClosure_saddle]
  rw [resolutionCap_single, circleMoment]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [twoCircleDots, Pi.mul_apply, Pi.pow_apply, Pigments.dot, pow_add,
    inversePigment]
  ring

omit [Invertible (2 : R)] in
private theorem resolutionCap_add (π : Perm Bool) (g v w : ColFun Bool R) :
    resolutionCap P π g (v + w) = resolutionCap P π g v + resolutionCap P π g w := by
  simp only [resolutionCap, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The nested closure of the actual braid differential has the splitting
saddle matrix against all complementary caps. Its two terms carry the
same sign (F l.1217–1227, 1281–1283). -/
theorem nestedClosure_saddle_cap (a c d : ℕ) :
    resolutionCap P 1 (twoCircleDots P c d)
      (stateAction (k := k)
        ((closeBraidedRedEdge (P := P) (k := k) (swap false true)).complex.d false true).val
        (P.lam (swap false true) * P.dot false ^ a)) =
      circleMoment P (a + 1 + c) * circleMoment P d +
        circleMoment P (a + c) * circleMoment P (1 + d) := by
  rw [nestedClosure_saddle]
  have h : (P.dot false + P.dot true) * P.dot false ^ a =
      twoCircleDots P (a + 1) 0 + twoCircleDots P a 1 := by
    simp only [twoCircleDots, pow_succ, pow_zero, mul_one]
    ring
  rw [h, mul_add, resolutionCap_add, twoCircle_cap, twoCircle_cap, zero_add]

/-- The dotted cap of the adjacent closure evaluates to `+1` on the
boundary of the undotted two-circle cup. Thus this complementary
resolution cap cannot descend to the braid homology
(F l.1219–1227, 1257–1262, 1281–1283). -/
theorem adjacentClosure_dottedCap_boundary :
    resolutionCap P (swap false true) (P.dot false)
      (stateAction (k := k)
        ((closeBraidedRedEdge (P := P) (k := k) 1).complex.d false true).val
        (P.lam 1)) = 1 := by
  simpa [twoCircleDots] using adjacentClosure_saddle_cap (k := k) P 0 0 1

/-- In the nested closure, either cap with a single dot evaluates to
`+1` on the boundary of the undotted one-circle cup. These complementary
resolution caps also cannot descend to braid homology
(F l.1219–1227, 1257–1262, 1281–1283). -/
theorem nestedClosure_singleDotCaps_boundary :
    ∀ b : Bool, resolutionCap P 1 (P.dot b)
      (stateAction (k := k)
        ((closeBraidedRedEdge (P := P) (k := k) (swap false true)).complex.d false true).val
        (P.lam (swap false true))) = 1 := by
  intro b
  cases b
  · simpa [twoCircleDots, show (0 + 1 + 1 : ℕ) = 0 + 2 by decide,
      circleMoment_add_two] using nestedClosure_saddle_cap (k := k) P 0 1 0
  · simpa [twoCircleDots, show (1 + 1 : ℕ) = 0 + 2 by decide,
      circleMoment_add_two] using nestedClosure_saddle_cap (k := k) P 0 0 1

/-- The inner pair of the straight matching lies on the positive blue
facet of the marked unzip. The outer pair lies on the negative blue facet.
The ordered binding determinant identifies `x > y` as the positive side
(BHPW l.478–487, 621–627, 1578–1581). -/
theorem unzipPort_positive_facet (i : Fin 4) :
    let p := ExoticS4.Movie.FoamZipModel.blueEndEdge
      (ExoticS4.Movie.FoamZipModel.unzipPort i).1 (ExoticS4.Movie.FoamZipModel.unzipPort i).2 1
    p 1 < p 0 ↔ i = 1 ∨ i = 2 := by
  dsimp only
  rw [ExoticS4.Movie.FoamZipModel.unzipPort_coordinates]
  fin_cases i <;> norm_num

open TauCeti.CircleAlgebra
open scoped QuadraticAlgebra

set_option synthInstance.maxHeartbeats 200000 in
-- Computing the two-dot theta states in quadratic coordinates requires
-- synthesizing the circle algebra over the equivariant polynomial ring.
/-- On both input cups of the split, the four nested-closure cap tests
agree with the closed theta evaluations. The input dot and the cap on
the inner arc contribute to the positive disk. The cap on the outer arc
carries the dual dot. Under `e₁ = 0, e₂ = -T` this dot contributes
`(-1)^n` (BHPW l.499–501, 532–536, 749–767; F l.1196–1198,
1217–1227). -/
theorem nestedClosure_theta_cap (a p n : Bool) :
    resolutionCap P 1 (twoCircleDots P p.toNat n.toNat)
      (stateAction (k := k)
        ((closeBraidedRedEdge (P := P) (k := k) (swap false true)).complex.d false true).val
        (P.lam (swap false true) * P.dot false ^ a.toNat)) =
      (if n then -1 else 1) *
        MvPolynomial.eval (![0, -P.teeVal] : Fin 2 → R)
          ((Blanchet.ClosedPrefoam.theta (a.toNat + p.toNat) n.toNat).eval R) := by
  rw [nestedClosure_saddle_cap]
  let e : Blanchet.Coeff R →+* R := MvPolynomial.eval ![0, -P.teeVal]
  change _ = (if n then -1 else 1) *
    e ((Blanchet.ClosedPrefoam.theta (a.toNat + p.toNat) n.toNat).eval R)
  have he0 : e 0 = 0 := e.map_zero
  have he1 : e 1 = 1 := e.map_one
  have hen : e (-1) = -1 := (e.map_neg 1).trans (congrArg Neg.neg he1)
  have he20 : e ((Blanchet.ClosedPrefoam.theta 2 0).eval R) = 0 := by
    have h : (Blanchet.ClosedPrefoam.theta 2 0).eval R = MvPolynomial.X (0 : Fin 2) := by
      rw [Blanchet.ClosedPrefoam.eval_theta, RankTwo.x_sq]
      simp only [Fin.isValue, e_def, pow_zero, Blanchet.seam_coordinates, map_sub, map_mul,
        AlgEquiv.commutes, RankTwo.quadraticEquiv_x, QuadraticAlgebra.im_sub,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.im_omega,
        mul_one, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_omega, mul_zero, add_zero,
        sub_zero, map_one, QuadraticAlgebra.re_one, QuadraticAlgebra.re_sub,
        QuadraticAlgebra.re_mul, zero_sub, QuadraticAlgebra.im_one, one_mul]
    exact (congrArg e h).trans (MvPolynomial.eval_X _)
  have he21 : e ((Blanchet.ClosedPrefoam.theta 2 1).eval R) = -P.teeVal := by
    have h : (Blanchet.ClosedPrefoam.theta 2 1).eval R = MvPolynomial.X (1 : Fin 2) := by
      rw [Blanchet.ClosedPrefoam.eval_theta, RankTwo.x_sq]
      simp only [Fin.isValue, e_def, pow_one, Blanchet.seam_coordinates, map_sub, map_mul,
        AlgEquiv.commutes, RankTwo.quadraticEquiv_x, QuadraticAlgebra.im_sub,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.im_omega,
        mul_one, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_omega, mul_zero, add_zero,
        sub_zero, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul, zero_sub,
        sub_neg_eq_add, zero_add, one_mul]
    exact (congrArg e h).trans (MvPolynomial.eval_X _)
  cases a <;> cases p <;> cases n <;>
    simp only [Bool.toNat_false, Bool.toNat_true,
      show (1 + 1 : ℕ) = 0 + 2 by decide, show (1 + 1 + 1 : ℕ) = 1 + 2 by decide,
      circleMoment_add_two,
      circleMoment_zero, circleMoment_one, mul_zero, mul_one, one_mul,
      zero_add, add_zero, Bool.false_eq_true, ite_false, ite_true,
      Blanchet.ClosedPrefoam.eval_theta_self, Blanchet.ClosedPrefoam.eval_theta_positive,
      Blanchet.ClosedPrefoam.eval_theta_negative, he0, he1, hen, he20, he21, neg_mul_neg]

/-- The merging and splitting closures give transposed matrices when
written in the complementary cup and cap bases. This compares the two
closures with all three dot marks retained (F l.1217–1227, 1281–1283). -/
theorem saddle_complementaryCaps_transpose (a p n : Bool) :
    resolutionCap P (swap false true) (P.dot false ^ a.toNat)
      (stateAction (k := k)
        ((closeBraidedRedEdge (P := P) (k := k) 1).complex.d false true).val
        (P.lam 1 * twoCircleDots P p.toNat n.toNat)) =
    resolutionCap P 1 (twoCircleDots P p.toNat n.toNat)
      (stateAction (k := k)
        ((closeBraidedRedEdge (P := P) (k := k) (swap false true)).complex.d false true).val
        (P.lam (swap false true) * P.dot false ^ a.toNat)) := by
  rw [adjacentClosure_saddle_cap, nestedClosure_saddle_cap]
  cases n
  · simp only [Bool.toNat_false, Nat.add_zero, circleMoment_zero, mul_zero,
      circleMoment_one, mul_one, zero_add, Nat.add_comm]
  · simp only [Bool.toNat_true, circleMoment_one, mul_one,
      show (1 + 1 : ℕ) = 0 + 2 by decide, circleMoment_add_two, circleMoment_zero,
      mul_zero, add_zero]
    congr 1
    omega

/-- The same signed theta test computes the merging closure on the
two-circle cup basis and both complementary one-circle caps
(BHPW l.499–501, 532–536, 749–767; F l.1217–1227, 1281–1283). -/
theorem adjacentClosure_theta_cap (a p n : Bool) :
    resolutionCap P (swap false true) (P.dot false ^ a.toNat)
      (stateAction (k := k)
        ((closeBraidedRedEdge (P := P) (k := k) 1).complex.d false true).val
        (P.lam 1 * twoCircleDots P p.toNat n.toNat)) =
      (if n then -1 else 1) *
        MvPolynomial.eval (![0, -P.teeVal] : Fin 2 → R)
          ((Blanchet.ClosedPrefoam.theta (a.toNat + p.toNat) n.toNat).eval R) :=
  (saddle_complementaryCaps_transpose (k := k) P a p n).trans
    (nestedClosure_theta_cap (k := k) P a p n)

end Caps

end ExoticS4.Gl2.Tangle.FourEndBraid
