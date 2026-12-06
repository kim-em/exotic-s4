import ExoticS4.Spikes.AnnularExchangeCut
import ExoticS4.Spikes.MM13Overpass
import ExoticS4.Spikes.PantsCuts
import ExoticS4.Paper.MeridionalBendCalibration
import ExoticS4.Spikes.AnnularFiberSign
import ExoticS4.Paper.Manifold.CableFramedReturn

/-!
# A closed coefficient test at two cuts

F 203–217, 1272–1302 and X 1770–1778, 3934–3938, 5844–5849, 5866–5871.
Close a marked curl on a strand of the two-core exchange, pair the two suspended
one-letter cycles against their ordered exterior form, and retain the frame's
integer degree. The two readings use different presentations of each factor.
-/

noncomputable section

namespace ExoticS4.Spikes.ClosedSignCuts

open Gl2 Gl2.Tangle Gl2.Tangle.FoamCat Gl2.Tangle.MovieMove AnnularExchangeCut KnotBar.CableBar
open scoped unitInterval TensorProduct

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  (P : Pigments R)

private def scale : ℝ := 1 / 4

/-- Close the geometrically selected insertion at scale r = 1/4 against the
undotted cap on the same circle. The two cap phases come from their own
bordered disks (F 1272–1283, 1294–1302). -/
def curl (right b : Bool) : R :=
  let s : ℝ := if right then -5 * scale else 5 * scale
  let capPhase := if right then R1Bordered.RightCollar.morseSign .parallel (-3)
    else R1Bordered.LeftCollar.morseSign .parallel true false (-3)
  ∑ c : Bool, MM13Overpass.insertionEntry (P := P) (k := k) s (2 * scale) b c *
    ((capPhase : R) * (RI.negativeRemoval (P := P) (k := k)).val
      (RI.circleState b c) (RI.strandState b))

private theorem curl_eq (right b : Bool) : curl (k := k) P right b = 1 := by
  have entries := MM13Overpass.insertion_entries (P := P) (k := k) scale
    (by norm_num [scale]) (by norm_num [scale])
  have left (s t : Bool) := (entries s t).1
  have rightEntry (s t : Bool) := (entries s t).2
  have entry (s t : Bool) :
      (RI.negativeInsertion (P := P) (k := k)).val (RI.strandState s) (RI.circleState s t) =
        if s = t then 0 else (P.r t : R) := by
    exact match s, t with
      | false, false => RI.negativeInsertion_equal_zero (P := P) (k := k) false
      | false, true => RI.negativeInsertion_entry (P := P) (k := k) false
      | true, false => RI.negativeInsertion_entry (P := P) (k := k) true
      | true, true => RI.negativeInsertion_equal_zero (P := P) (k := k) true
  cases right <;> cases b <;>
    simp only [curl, Bool.false_eq_true, ite_false, ite_true, Fintype.sum_bool, left, rightEntry,
      RI.negativeRemoval_entry, entry, (R1Bordered.LeftCollar.event_signs .parallel).2.2.2.1,
      (R1Bordered.RightCollar.event_signs .parallel).2.2.1] <;> simp

/-- The midpoint is the other exchanged cuff, at one of the two angular
periods of the ambient frame (X 5844–5849). -/
private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

private abbrev loop := exchangedFrameLoop

/-- Rebase along the actual first half of the track. This works for a
nonstationary framing even though its endpoint derivative is the identity. -/
private def firstPassage : Path ((1 : Circle) ^ (-1 : ℤ)) (loop half) where
  toFun t := loop (t * half)
  continuous_toFun := loop.continuous.comp (continuous_id.mul continuous_const)
  source' := by simp
  target' := by simp

private def fromOtherBank := firstPassage.symm.trans (loop.trans firstPassage)

private theorem other_degree : Circle.degree fromOtherBank = -1 :=
  (Circle.degree_symm_trans_trans loop firstPassage).trans degree_exchangedFrameLoop

/-- On the reduced cyclic bar of the arc dot algebra the only normalized
letter is X. In length one the coefficient of 1 detects 1[X]. The outgoing
face is zero and this functional kills the incoming two-letter face
(F 214–217, X 3982–3996, 4030–4055). -/
theorem oneLetter_faces (x : DualNumber ℂ) :
    let u : DualNumber ℂ := TrivSqZeroExt.inr 1
    PantsCuts.rowAugment u (PantsCuts.rowFace u (-1) (x, 0)) = 0 ∧
      (PantsCuts.rowAugment u (PantsCuts.rowFace u 1 (x, 0))).fst = 0 := by
  simp [PantsCuts.rowAugment, PantsCuts.rowFace]

/-- The two named copies of the undotted residual 1[X] class in degree
(-1,2), detected by the preceding augmentation. -/
private abbrev letters := ((GComplex.ofModule (k := ℂ) (Fin 2 → ℂ)).shift).qshift 2

/-- Record the constant coefficient on each seam after the transverse
augmentation. On length one this kills the incoming face by `oneLetter_faces`. -/
private def markedLetters (a f : DualNumber ℂ) : letters.V :=
  let u : DualNumber ℂ := TrivSqZeroExt.inr 1
  ![(PantsCuts.rowAugment u (a, 0)).fst, (PantsCuts.rowAugment u (f, 0)).fst]

private def alpha : letters.V := markedLetters 1 0
private def front : letters.V := markedLetters 0 1

private theorem letter_deg (x : letters.V) : x ∈ letters.deg (-1) 2 := by
  exact GComplex.mem_ofModule_deg_zero _ x

/-- The closing exterior is the ordered area form on the two named
one-letter classes. It gives a linear functional on arbitrary tensors. -/
private def orientation : letters.V ⊗[ℂ] letters.V →ₗ[ℂ] ℂ :=
  let coord (i : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
  let entry (i j : Fin 2) := (LinearMap.mul ℂ ℂ).compl₁₂ (coord i) (coord j)
  TensorProduct.lift (entry 0 1 - entry 1 0)

private def barCap (x y : letters.V) := orientation (x ⊗ₜ[ℂ] y)

/-- Reverse the order in the actual dg tensor product before applying the
same closing functional (F 205–217, 562–576). -/
private def exchangedCap : ℂ :=
  orientation (GComplex.koszul letters letters (alpha ⊗ₜ[ℂ] front))

private theorem barCap_apply (x y : letters.V) :
    barCap x y = x 0 * y 1 - x 1 * y 0 := by
  unfold barCap orientation
  erw [TensorProduct.lift.tmul]
  rfl

private theorem caps : barCap alpha front = 1 ∧ exchangedCap = 1 := by
  have cap (x y : letters.V) : orientation (x ⊗ₜ[ℂ] y) = x 0 * y 1 - x 1 * y 0 :=
    barCap_apply x y
  have swapped := GComplex.koszul_tmul letters letters (letter_deg alpha) (letter_deg front)
  rw [exchangedCap, swapped, map_zsmul, cap, barCap_apply]
  norm_num [alpha, front, markedLetters, PantsCuts.rowAugment]

private theorem empty_closed {C : DGCat ℂ} {a : C.Obj} (g : Hochschild.Arrow C a a) :
    (Hochschild.complex C).d (Hochschild.tensor C (Hochschild.cyclic C g (.nil a))) = 0 :=
  (Hochschild.boundary_tensor _).trans (map_zero _)

/-- On the bare positive cyclic bar, the length-zero reading at a transverse
cut has zero projection onto the bidegree of the one-letter class, for any
homogeneous disk coefficient. This tests the marking of F 263–266, 275–279
against the bare matching model of X 1758–1765. -/
theorem empty_cut_oneLetter_projection {C : DGCat ℂ} {a : C.Obj} (g : Hochschild.Arrow C a a) :
    (Hochschild.complex C).HProj (-1, 2) ((Hochschild.complex C).cls
      (Hochschild.tensor C (Hochschild.cyclic C g (.nil a))) (empty_closed g)) = 0 :=
  (Hochschild.complex C).HProj_of_mem_ne (r := (0, (g.weight : ℤ)))
    (fun e => (show (0 : ℤ) ≠ -1 by decide) (congrArg Prod.fst e))
    ((Hochschild.complex C).cls_mem_Hdeg (empty_closed g) (by
      change _ ∈ Hochschild.degree C 0 (g.weight : ℤ)
      simpa [Hochschild.cyclic, Hochschild.Word.degree, Hochschild.OpenWord.hdeg,
        Hochschild.OpenWord.weight, Hochschild.Path.weight, Hochschild.Path.length] using
          Hochschild.tensor_mem_degree (Hochschild.cyclic C g (.nil a))))

/-- A degree-preserving scalar closure kills every pair of the two one-letter
coordinates, even allowing any quantum shift from sheets or dots. Each
suspended class has degree (−1,2) (F 203–217, X 1758–1765, 4030–4055). -/
theorem graded_barCap_zero (j : ℤ)
    (F : GComplex.Hom (letters.tensor letters) ((GComplex.ofModule (k := ℂ) ℂ).qshift j))
    (x y : letters.V) : F.f (x ⊗ₜ[ℂ] y) = 0 :=
  have h : x ⊗ₜ[ℂ] y ∈ (letters.tensor letters).deg (-2) 4 :=
    GComplex.tmul_mem_tensorDeg letters letters (letter_deg x) (letter_deg y) rfl rfl
  have image := F.map_mem_deg h
  by
    simp only [GComplex.qshift, GComplex.ofModule, show ¬(-2 : ℤ) = 0 by decide,
      false_and, ite_false] at image
    exact (Submodule.mem_bot ℂ).mp image

/-- The round-one area form does not underlie a bidegree-zero map to the
scalar unit in any quantum shift (X 251–258, 8164–8169). -/
theorem no_graded_orientation (j : ℤ) :
    ¬ ∃ F : GComplex.Hom (letters.tensor letters) ((GComplex.ofModule (k := ℂ) ℂ).qshift j),
      F.f = orientation :=
  fun ⟨F, h⟩ => (one_ne_zero : (1 : ℂ) ≠ 0)
    (caps.1.symm.trans ((DFunLike.congr_fun h.symm _).trans (graded_barCap_zero j F alpha front)))

private instance : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero

private abbrev Coeff := LaurentPolynomial ℂ

private instance : Invertible (2 : Coeff) :=
  (Invertible.map (LaurentPolynomial.C (R := ℂ)) 2).copy _
    (map_ofNat (LaurentPolynomial.C (R := ℂ)) 2).symm

private abbrev pigments := Pigments.laurent Complex.I Complex.I_sq

private theorem pigmentParameter : Transcendental ℂ pigments.teeVal :=
  Pigments.laurent_transcendental Complex.I Complex.I_sq (algebraMap ℂ ℂ).injective

/-- Independent two-foot test for the bend. The named one-arc class is
evaluated on positive blue followed by its marked bracket dual
(F 1294–1302, X 1758–1765, 1796–1806). -/
private def bentUnit : ℂ :=
  Gl2.Annular.cutIntertwiner pigmentParameter Matching.oneArc
    (Gl2.Annular.matchingClasses pigmentParameter Matching.oneArc
      (Finsupp.single Matching.oneArc 1))
    (PiTensorProduct.tprod ℂ ![![1, 0], ![0, 1]])

private theorem bentUnit_eq : bentUnit = 1 := by
  rw [bentUnit, Gl2.Annular.cutIntertwiner_single, Matching.bracketIntertwiner_tprod,
    show Finset.univ.filter (fun i => i < Matching.oneArc.σ i) = {0} by decide,
    Finset.prod_singleton, show Matching.oneArc.σ 0 = 1 by decide]
  simp

private abbrev fourFeet := AnnularSaddles.nested

/-- Read the bend and both smoothing classes around the four-foot disk.
Close the curl on the first tensor factor before summing the diagonal.
The output records the degree of the same two-bank track (X 1770–1778,
3934–3938, 5844–5849). -/
def diskCut : ℤ × LaurentPolynomial ℂ :=
  (Circle.degree loop, ∑ i : Fin 2 × Fin 2,
    algebraMap ℂ Coeff (bentUnit * coreMatrix pigmentParameter fourFeet
      (exchangeClass pigmentParameter fourFeet) i i * barCap alpha front) *
    curl (k := ℂ) pigments false (decide (i.1 = 1)))

private def fiberScalar (orientation : ℂ) (c : Bool → Coeff) : Coeff :=
  (algebraMap ℂ Coeff orientation) * ∑ i : Fin 4,
    c (decide (2 ≤ i.val)) * algebraMap ℚ Coeff (ExoticS4.Annular.FiberSign.flip i i)

/-- At the other bank the core square is read in the ordinary ordered
fiber basis 00,01,10,11. The strand has been straightened and the
two suspended seam letters occur in reverse order (F 812–826,
X 4294–4302, 5878–5899). -/
def fiberCut : ℤ × LaurentPolynomial ℂ :=
  (Circle.degree fromOtherBank, fiberScalar exchangedCap (curl (k := ℂ) pigments true))

private theorem diskValue : diskCut = (-1, 2) := by
  have h : ∑ i, coreMatrix pigmentParameter fourFeet (exchangeClass pigmentParameter fourFeet) i i =
      2 := trace_exchange _ _
  simp only [diskCut, bentUnit_eq, caps.1, one_mul, mul_one, curl_eq, degree_exchangedFrameLoop,
    ← map_sum, h, map_ofNat]

private theorem fiberValue : fiberCut = (-1, 2) := by
  norm_num [fiberCut, fiberScalar, other_degree, caps.2, curl_eq, ExoticS4.Annular.FiberSign.flip,
    Fin.sum_univ_succ]

/-- A closed two-core coefficient diagram with a bent matching unit, a
depth-selected capped MM13 insertion, one letter at each seam and a framed
cuff return. Both cuts have scalar two in frame degree minus one.
This computes in the normalized disk/fiber models (X 1752–1778, 3934–3938,
5844–5849, 5865–5899 and F 203–217, 812–826, 1272–1302). -/
theorem two_cuts : diskCut = fiberCut ∧ diskCut = (-1, 2) :=
  ⟨diskValue.trans fiberValue.symm, diskValue⟩

/-- Feed the literal T1 depth into the same right cap. This compares bare
entries: the positive and negative cups even have different graded sources
(F 1272–1283 and ETW Fig. 12, lines 1821–1823). -/
private def literalCurl (b : Bool) : Coeff :=
  ∑ c : Bool, R10CrossingSign.placedCupEntry (P := pigments) (k := ℂ)
      ⟨scale, by norm_num [scale]⟩ b c *
    (RI.negativeRemoval (P := pigments) (k := ℂ)).val (RI.circleState b c) (RI.strandState b)

private theorem literalCurl_eq (b : Bool) : literalCurl b = 0 := by
  simpa only [literalCurl, R10CrossingSign.placedCupEntry,
    (R10CrossingSign.mirrored_sign scale (by norm_num [scale])).1, ite_true,
    RI.positiveInsertion_entry, RI.negativeRemoval_entry, Fintype.sum_bool, sq, add_comm]
    using pigments.inv_sq_add_inv_sq

/-- Single errors with the other slots held fixed. Literal depth kills the
closed coefficient. Omitting the bar exchange or twisting the core exchange
by winding parity changes its sign (F 1272–1283, X 3934–3938 and 5878–5899). -/
theorem incompatible_readings :
    fiberScalar exchangedCap literalCurl = 0 ∧
    fiberScalar (barCap front alpha) (curl (k := ℂ) pigments true) = -2 ∧
    (ExoticS4.Annular.FiberSign.windingSign 1 1 : ℤ) • fiberCut.2 = -2 := by
  have reversed : barCap front alpha = -1 := by
    rw [barCap_apply]
    norm_num [front, alpha, markedLetters, PantsCuts.rowAugment]
  norm_num [fiberScalar, literalCurl_eq, caps.2, curl_eq, reversed, fiberValue,
    ExoticS4.Annular.FiberSign.windingSign, ExoticS4.Annular.FiberSign.flip, Fin.sum_univ_succ]

section Rounded

open MarkedMeridionalCut

variable {G : DerivedGluingTheory ℂ} {K : GeometricBendMarking G} (S : StationaryCore K)

local notation "arc" => Matching.oneArc
local notation "diskId" => DGCat.id (DGCat.cohomologyCategory (G.gl2.disk 1)) (G.gl2.web arc)

/-- Insert the computed coefficient in either hole of the same specified
stationary exterior. This tests signed ordinary ball sewing once a rounded
stationary movie is available (F 1294–1302, X 1758–1765). -/
theorem stationary_sewing (specialize : LaurentPolynomial ℂ →+* ℂ) :
    let u := Skein.mk S.ball
    let left := S.sew ((specialize diskCut.2) • u) u
    let right := S.sew u ((specialize fiberCut.2) • u)
    left = right ∧ unbend G arc arc left = (2 : ℂ) • diskId ∧
      unbend (negateMarkedBends G) arc arc right = -((2 : ℂ) • diskId) := by
  simp only [diskValue, fiberValue, map_ofNat, map_smul, LinearMap.smul_apply, S.sew_unit,
    unbend_negate, S.disk_unit, true_and]
  rfl

end Rounded

end ExoticS4.Spikes.ClosedSignCuts
