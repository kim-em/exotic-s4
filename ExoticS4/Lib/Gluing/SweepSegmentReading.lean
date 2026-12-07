module

public import ExoticS4.Lib.Annular.MeridionalBankFaces
public import ExoticS4.Lib.Gluing.SweepWidth
public import ExoticS4.Lib.Strict.TraceMap
public import Mathlib.Data.Finset.NatAntidiagonal

/-!
# A centred sweep reading from two cut segments

F 2505–2523, 2544–2546 and 2564–2574. At two cuts one segment has its
value in the disk Hom, and the returning segment in the exterior bimodule.
After clearing their respective poles, each has an ordinary sequence of
closed homogeneous coefficients. Multiply the two expansions before sewing
their old ends. The coefficient at any Laurent order is a finite sum even
when the two regularized series have infinitely many terms.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.SignedSweepReading

open Strict Strict.Trace DGCat

variable {k : Type} [Field k]

/-- Coefficients of a marked segment after clearing to the indicated lowest
order in the variable of bidegree (2, −2), as in F 2515–2546. -/
structure Segment (A : GComplex k) where
  /-- The first permitted Laurent order. -/
  lower : ℤ
  /-- Regularized coefficient number zero has Laurent order `lower`. -/
  term : ℕ → A.cocycles
  homogeneous : ∀ j : ℕ, (term j).val ∈ A.deg (-2 * (lower + j)) (2 * (lower + j))

/-- Compose two regularized segment readings in any bigraded disk. This
operation can be iterated over the finitely many passages in F 2516–2522.
Each output coefficient involves only finitely many input coefficients. -/
def Segment.compose {C : DGCat k} {a b c : C.Obj} (g : Segment (C.Hom b c))
    (f : Segment (C.Hom a b)) : Segment (C.Hom a c) where
  lower := g.lower + f.lower
  term n := ∑ u ∈ Finset.HasAntidiagonal.antidiagonal n,
    (⟨C.compL a b c (g.term u.1).val (f.term u.2).val,
      (C.comp a b c).map_closed (GComplex.tensor_closed (g.term u.1).property
        (f.term u.2).property)⟩ : (C.Hom a c).cocycles)
  homogeneous n := by
    rw [Submodule.coe_sum]
    apply Submodule.sum_mem
    intro u hu
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
    exact C.compL_mem a b c (g.homogeneous u.1) (f.homogeneous u.2) (by omega) (by omega)

/-- Evaluation of a regularized composite at the centre preserves the
order of its two matrix factors (F 2516–2522, 2920–2927). -/
theorem Segment.compose_first {C : DGCat k} {a b c : C.Obj} (g : Segment (C.Hom b c))
    (f : Segment (C.Hom a b)) : ((g.compose f).term 0).val =
      C.compL a b c (g.term 0).val (f.term 0).val := by
  simp [Segment.compose]

variable {C : DGCat k} (P : Bimodule C C) {a b : C.Obj}
  (f : Segment (C.Hom b a)) (x : Segment (P.obj a b))

/-- Close the specified pair at either end, using the two actions of the
same exterior (F 2564–2572). -/
def closeTerm (first : Bool) (j l : ℕ) : (complex P).cocycles :=
  if first then
    ⟨insertZero P a ((P.left a).actL b a (f.term j).val (x.term l).val),
      d_actL_closed P a b (f.term j).property (x.term l).property⟩
  else
    ⟨insertZero P b ((P.right b).actR b a (x.term l).val (f.term j).val),
      d_actR_closed P a b (f.term j).property (x.term l).property⟩

/-- The two marked segments determine their signed cycle at every order,
including orders below either regularization (F 2515–2523, 2564–2572). -/
def closeSegments (first : Bool) (n : ℤ) : (complex P).cocycles :=
  if f.lower + x.lower ≤ n then
    ∑ u ∈ Finset.HasAntidiagonal.antidiagonal (n - (f.lower + x.lower)).toNat,
      closeTerm P f x first u.1 u.2
  else 0

private theorem closeTerm_deg (first : Bool) (j l : ℕ) (n : ℤ)
    (hn : n = f.lower + x.lower + j + l) :
    (closeTerm P f x first j l).val ∈ (complex P).deg (-2 * n) (2 * n) := by
  cases first
  · exact insertZero_mem P b ((P.right b).actR_mem b a (x.homogeneous l) (f.homogeneous j)
      (by omega) (by omega))
  · exact insertZero_mem P a ((P.left a).actL_mem b a (f.homogeneous j) (x.homogeneous l)
      (by omega) (by omega))

/-- Sew two regularized segments at either bank of the same marked cut,
then evaluate at the specified old ends (F 2524–2546, 2564–2572). -/
def reading {E : GComplex k} (place : GComplex.Hom (complex P) E) (first : Bool) :
    SignedSweepReading E where
  cutCategory := C
  exterior := P
  place := place
  cycle := closeSegments P f x first
  cycle_deg n := by
    unfold closeSegments
    split_ifs with hn
    · rw [Submodule.coe_sum]
      apply Submodule.sum_mem
      intro u hu
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
      exact closeTerm_deg P f x first _ _ n (by omega)
    · exact Submodule.zero_mem _

/-- The Laurent expansion vanishes before the sum of the two pole orders
(F 2516–2522, 2544–2546). -/
theorem coeff_below {E : GComplex k} (place : GComplex.Hom (complex P) E) (first : Bool)
    {n : ℤ} (hn : n < f.lower + x.lower) : (reading P f x place first).coeff n = 0 := by
  change place.mapH ((complex P).cls (closeSegments P f x first n).val _) = 0
  simp only [closeSegments, ite_eq_right (not_le.mpr hn)]
  exact (map_zero place.mapH).trans rfl

/-- The leading possible coefficient uses the two regularized constant
terms (F 2515–2523). -/
theorem closeSegments_first (first : Bool) :
    closeSegments P f x first (f.lower + x.lower) = closeTerm P f x first 0 0 := by
  simp [closeSegments]

/-- The cyclic commutator of each coefficient has a length-one primitive.
Both segment degrees are even (F 254–266, 2564–2572). -/
theorem term_boundary (j l : ℕ) :
    (complex P).d (insertOne P a b (f.term j).val (x.term l).val) =
      (closeTerm P f x true j l).val - (closeTerm P f x false j l).val := by
  rw [complex_d_insertOne_of_closed P a b (f.homogeneous j) (x.homogeneous l)
    (f.term j).property (x.term l).property]
  have he : Even ((-2 * (f.lower + j)) * (-2 * (x.lower + l))) :=
    ⟨(f.lower + j) * (2 * (x.lower + l)), by ring⟩
  rw [Int.negOnePow_even _ he]
  simp [closeTerm]

/-- The finite length-one chain connecting the two cuts in Laurent order
`n`. Below the common lower bound it is zero (F 2564–2574, 2744–2747). -/
def recutChain (n : ℤ) : (complex P).V :=
  if f.lower + x.lower ≤ n then
    ∑ u ∈ Finset.HasAntidiagonal.antidiagonal (n - (f.lower + x.lower)).toNat,
      insertOne P a b (f.term u.1).val (x.term u.2).val
  else 0

theorem recutChain_boundary (n : ℤ) :
    (complex P).d (recutChain P f x n) =
      (closeSegments P f x true n).val - (closeSegments P f x false n).val := by
  by_cases hn : f.lower + x.lower ≤ n <;>
    simp [recutChain, closeSegments, hn, term_boundary, Finset.sum_sub_distrib]

/-- Summing the length-one primitives exchanges the two cuts of the
whole regularized expansion, after the old-end evaluation (F 2564–2574). -/
theorem coeff_change_cut {E : GComplex k} (place : GComplex.Hom (complex P) E) (n : ℤ) :
    (reading P f x place true).coeff n = (reading P f x place false).coeff n :=
  congrArg place.mapH ((complex P).cls_eq_of_sub_eq_d _ _ _ (recutChain_boundary P f x n))

section Matching

open Gl2 Gl2.Annular Gl2.Annular.MeridionalBank Gl2.Tangle.MatchingModel CategoryTheory

variable {R : Type} [CommRing R] [Invertible (2 : R)] [Algebra k R] (col : Pigments R)
  (hT : Transcendental k col.teeVal) {m : ℕ} (r : Matching m)

local notation "D" => matchingDisk hT r
local notation "Δ" => Bimodule.diagonal D

/-- A physical reduced foam on a fixed pair of unshifted meridional banks
gives a regular segment with only its constant coefficient (F 1193–1200,
X 3982–3996). -/
def foamSegment {a b : Matching m} (p : bank (k := k) col r a 0 ⟶ bank col r b 0) :
    Segment ((D).Hom a b) where
  lower := 0
  term j := if j = 0 then ⟨read col hT r p, rfl⟩ else 0
  homogeneous j := by
    cases j with
    | zero =>
      exact (reducedHomEquiv col hT _ _ 0 0 p).property
    | succ j => simp

/-- The regularized constant term is the actual cyclic stack of both
meridional foams. The collar contraction computes it from the two open
banks (F 569–576, 2564–2574). -/
theorem foamSegment_stack {a b : Matching m} (p : bank (k := k) col r b 0 ⟶ bank col r a 0)
    (q : bank (k := k) col r a 0 ⟶ bank col r b 0) :
    (closeSegments Δ (foamSegment col hT r p) (foamSegment col hT r q) true 0).val =
      insertZero Δ a (((Bimodule.rightUnitHom Δ).app a a).f (pair col hT r q p)) := by
  rw [contract_pair]
  change (closeSegments Δ _ _ true ((0 : ℤ) + 0)).val = _
  rw [show closeSegments Δ (foamSegment col hT r p) (foamSegment col hT r q) true (0 + 0) =
    closeTerm Δ _ _ true 0 0 from closeSegments_first ..]
  exact congrArg (insertZero Δ a) (reducedDecode_comp col hT _ _ _ 0 0 0 q p).symm

/-- Every homogeneous segment with values in the bare matching Hom is
supported at order zero. Nonzero leading poles at positive width require
the shifted crossing complexes of F 1641–1645, 2920–2927. -/
theorem matchingTerm_eq_zero {a b : Matching m} (s : Segment ((D).Hom a b))
    (j : ℕ) (hj : s.lower + j ≠ 0) : (s.term j).val = 0 := by
  have h := s.homogeneous j
  change (s.term j).val ∈ (if -2 * (s.lower + j) = 0 then _ else ⊥) at h
  simpa only [ite_eq_right (show -2 * (s.lower + j) ≠ 0 by omega), Submodule.mem_bot] using h

/-- The diagonal exterior on the bare matching disk has no nonconstant
Laurent coefficient in this two-segment reading, on either bank. This
tests the limitation of the stationary model before old-end placement
(F 1193–1200, 2515–2523, 2920–2927). -/
theorem matching_close_eq_zero {a b : Matching m} (f : Segment ((D).Hom b a))
    (x : Segment ((D).Hom a b)) (first : Bool) {n : ℤ} (hn : n ≠ 0) :
    closeSegments Δ f x first n = 0 := by
  unfold closeSegments
  split_ifs with h
  · apply Finset.sum_eq_zero
    intro u hu
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
    apply Subtype.ext
    by_cases hf : f.lower + u.1 = 0
    · have hx := matchingTerm_eq_zero col hT r x u.2 (by omega)
      cases first <;> simp [closeTerm, hx]
    · have hf' := matchingTerm_eq_zero col hT r f u.1 hf
      cases first <;> simp [closeTerm, hf']
  · rfl

end Matching

end ExoticS4.SignedSweepReading

namespace ExoticS4.SweepPerfectPage

open CategoryTheory SignedSweepReading Strict

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  {T : ThomModel} {F : FaceTheory k o cut T} (page : SweepPerfectPage (F := F))
  (G : SweepFaceGeometry F) (p : G.geometry.AdaptedPresentation)
  (t : Fin G.geometry.numCuts) (i : Fin G.geometry.numColors)
  {C : DGCat k} (P : Bimodule C C) {a b : C.Obj}
  (f : Segment (C.Hom b a)) (x : Segment (P.obj a b))
  (place : GComplex.Hom (Trace.complex P) (G.endComplex p))

/-- Recutting both regularized segments preserves the actual shifted
leading arrow on the specified page and lift (F 2564–2574, 2971–2976). -/
theorem leadingArrow_change_cut :
    page.leadingArrow G p t i (reading P f x place true) =
      page.leadingArrow G p t i (reading P f x place false) :=
  congrArg (page.shiftedHom _ _ _ _) (Subtype.ext (coeff_change_cut P f x place _))

end ExoticS4.SweepPerfectPage
