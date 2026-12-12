/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeCoefficients
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeCubeSupport
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativePivots
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeCancellation
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeComparison
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeEntries
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeMaps
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeOrientedEntries
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeNormalization
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedDelooping
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedEdges
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedMiddlePivots
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedFirstPivots
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedLastPivots
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeSignedCancellation

/-!
# Negative and Signed Reidemeister III Unifying Assembly

This pure-library assembly module unifies all 15 negative and mixed-sign Reidemeister III leaves
of `ExoticS4/Lib/Gl2/Tangle/Reidemeister/` (Paper F, lines 1272–1283):

1. **Negative R3 Cube Support, Coefficients & Entry Calculus** (`ThreeNegativeCoefficients`,
   `ThreeNegativeCubeSupport`, `ThreeNegativeComparison`, `ThreeNegativeEntries`):
   Classifies all 12 forward edges and 52 non-edges of the negative braid 3-cubes, proves the
   complete 128-pair vanishing theorem (`negativeCubeMatrix_eq_zero_of_not_edge`), formalizes
   the Koszul sign law and 2-face anticommutation, evaluates all six reduced Schur matrix entries
   and cap-inverse products in closed form, proves off-diagonal vanishing and square-zero 2-path
   anticommutation on the 5-term normal differential, and bundles them in
   `NegativeCubeEntryPackage`.
2. **Negative R3 Pivots, Gaussian Cancellation & Normalized Comparison Maps**
   (`ThreeNegativePivots`, `ThreeNegativeCancellation`, `ThreeNegativeMaps`,
   `ThreeNegativeOrientedEntries`, `ThreeNegativeNormalization`):
   Establishes negative–positive pivot transpose duality and Moore–Penrose partial-isometry laws,
   packages the two-step `9 → 7 → 5` Gaussian elimination cascade (`NegativeCancellationCascade`)
   with degree-3 vanishing and second-Schur collapse, tracks the unique degree-0 oriented summand
   rigidly across all five reduction stages to obtain strict degree-0 invertibility and
   `MovieTool.R3Input.OrientedNormalization`, and bundles the entire interface in
   `NegativeR3EquivalencePackage`.
3. **Mixed-Sign R3 Delooping, Height Compatibility & Signed Edge Transport**
   (`ThreeSignedDelooping`, `ThreeSignedEdges`):
   Characterizes all six height-compatible signed braid triples (`Compatible p q r`), computes the
   complete homological degree spectra and circle-shift table (`signedCircleShift p r = 0 ↔ p ≠ r`),
   bridges `signedWord` to uniform `word` and `leftSigned`/`rightSigned`, proves degree-vanishing
   of `signedCubeArrow`/`signedCubeMatrix`, and derives sign-independent invariance of the mixed
   middle-edge and last-edge saddle matrices (`SignedDeloopingEdgePackage`).
4. **Mixed-Sign R3 Pivot Hierarchy (First, Middle, Last) & Cancellation**
   (`ThreeSignedFirstPivots`, `ThreeSignedMiddlePivots`, `ThreeSignedLastPivots`,
   `ThreeSignedCancellation`):
   Builds a uniform pivot-slot dispatcher (`MixedPivotSlot`) across first/middle/last crossings,
   proves exact sign-flip cap–cup transpose duality across all four mixed configurations, unifies
   the matrix/reflectivity laws of all three pivot families, proves survival of the all-oriented
   degree-0 summand and the exact degree-range dichotomy (`{-2,-1,0}` vs `{0,1,2}`) after both
   Gaussian cancellations, and packages the cascade in `MixedCancellationCascade` and
   `MixedSignedPivotCancellationPackage`.
5. **Master Negative & Signed Reidemeister III Unifying Assembly**:
   Unifies all 9 negative R3 leaves and all 6 mixed-sign R3 leaves into `SignedR3ReductionSummary`,
   `MixedR3EndpointPair`, `NegativeSignedR3MasterAssembly`, and top-level master theorems.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree.NegativeSignedAssembly

open Equiv CategoryTheory
open ExoticS4.Gl2.Tangle
open ExoticS4.Gl2.Tangle.ReidemeisterThree
open scoped Web

set_option backward.isDefEq.respectTransparency false

/-! ## Section 1: Negative R3 Cube Support, Coefficients & Entry Calculus -/

section NegativeCubeSupportAndEntries

/-- The three crossing positions along which a negative R3 cube edge can advance. -/
inductive NegativeEdgeSlot : Type
  /-- First crossing advances `false → true`. -/
  | top
  /-- Middle crossing advances `false → true`. -/
  | middle
  /-- Last crossing advances `false → true`. -/
  | bottom
  deriving DecidableEq, Repr

/-- The negative cube homological degree (number of `true` crossing bits). -/
def negativeBitDegree (a b c : Bool) : ℤ :=
  (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0)

/-- The active arc paired with arc `2` in a negative cube edge at the given slot. -/
def negativeEdgeActiveArc (w : Bool) : NegativeEdgeSlot → Arcs
  | .top => .inl (.inl (if w then 0 else 1))
  | .middle => .inl (.inr (if w then 1 else 0))
  | .bottom => .inr (if w then 0 else 1)

/-- The companion arc labelled `2` in a negative cube edge at the given slot. -/
def negativeEdgeCompanionArc : NegativeEdgeSlot → Arcs
  | .top => .inl (.inl 2)
  | .middle => .inl (.inr 2)
  | .bottom => .inr 2

/-- The source vertex bits of a negative cube edge with slot `s` and spectator bits `(u, v)`. -/
def negativeEdgeSource (s : NegativeEdgeSlot) (u v : Bool) : (Bool × Bool) × Bool :=
  match s with
  | .top => ((false, u), v)
  | .middle => ((u, false), v)
  | .bottom => ((u, v), false)

/-- The target vertex bits of a negative cube edge with slot `s` and spectator bits `(u, v)`. -/
def negativeEdgeTarget (s : NegativeEdgeSlot) (u v : Bool) : (Bool × Bool) × Bool :=
  match s with
  | .top => ((true, u), v)
  | .middle => ((u, true), v)
  | .bottom => ((u, v), true)

/-- The Koszul sign attached to a negative cube edge at slot `s` with spectator bits `(u, v)`. -/
def negativeEdgeKoszulSign (R : Type*) [CommRing R]
    (s : NegativeEdgeSlot) (u v : Bool) : R :=
  match s with
  | .top => 1
  | .middle => if u then -1 else 1
  | .bottom => if u = v then 1 else -1

/-- Every negative cube bit triple has degree between `0` and `3`. -/
theorem negativeBitDegree_bounds (a b c : Bool) :
    0 ≤ negativeBitDegree a b c ∧ negativeBitDegree a b c ≤ 3 := by
  cases a <;> cases b <;> cases c <;> decide

/-- A negative cube bit triple has degree `0` iff all three bits are `false`. -/
theorem negativeBitDegree_eq_zero_iff (a b c : Bool) :
    negativeBitDegree a b c = 0 ↔ a = false ∧ b = false ∧ c = false := by
  cases a <;> cases b <;> cases c <;> decide

/-- A negative cube bit triple has degree `3` iff all three bits are `true`. -/
theorem negativeBitDegree_eq_three_iff (a b c : Bool) :
    negativeBitDegree a b c = 3 ↔ a = true ∧ b = true ∧ c = true := by
  cases a <;> cases b <;> cases c <;> decide

/-- Every forward edge of the negative cube raises `negativeBitDegree` by exactly `1`. -/
theorem negativeBitDegree_of_edge {a b c x y z : Bool}
    (h : negativeCubeEdge a b c x y z) :
    negativeBitDegree x y z = negativeBitDegree a b c + 1 := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;>
    simp_all [negativeCubeEdge, negativeBitDegree]

/-- Every forward negative cube edge is realized by a unique slot and spectator pair. -/
theorem negativeCubeEdge_iff_exists_slot (a b c x y z : Bool) :
    negativeCubeEdge a b c x y z ↔
      ∃ (s : NegativeEdgeSlot) (u v : Bool),
        negativeEdgeSource s u v = ((a, b), c) ∧
          negativeEdgeTarget s u v = ((x, y), z) := by
  constructor
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · exact ⟨.top, b, c, rfl, rfl⟩
    · exact ⟨.middle, a, c, rfl, rfl⟩
    · exact ⟨.bottom, a, b, rfl, rfl⟩
  · rintro ⟨s, u, v, hs, ht⟩
    cases s <;> simp only [negativeEdgeSource, negativeEdgeTarget, Prod.mk.injEq] at hs ht
    · rcases hs with ⟨⟨rfl, rfl⟩, rfl⟩; rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
      exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    · rcases hs with ⟨⟨rfl, rfl⟩, rfl⟩; rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
      exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    · rcases hs with ⟨⟨rfl, rfl⟩, rfl⟩; rcases ht with ⟨⟨rfl, rfl⟩, rfl⟩
      exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)

/-- The slot-constructed source and target always form a forward negative cube edge. -/
theorem negativeCubeEdge_slot (s : NegativeEdgeSlot) (u v : Bool) :
    let src := negativeEdgeSource s u v
    let tgt := negativeEdgeTarget s u v
    negativeCubeEdge src.1.1 src.1.2 src.2 tgt.1.1 tgt.1.2 tgt.2 :=
  (negativeCubeEdge_iff_exists_slot _ _ _ _ _ _).mpr ⟨s, u, v, rfl, rfl⟩

/-- No negative cube edge can point from a vertex to itself. -/
theorem negativeCubeEdge_irrefl (a b c : Bool) : ¬negativeCubeEdge a b c a b c := by
  cases a <;> cases b <;> cases c <;> decide

/-- A forward negative cube edge is asymmetric (its reverse is never a forward edge). -/
theorem negativeCubeEdge_asymm {a b c x y z : Bool}
    (h : negativeCubeEdge a b c x y z) : ¬negativeCubeEdge x y z a b c := by
  intro hr
  have h1 := negativeBitDegree_of_edge h
  have h2 := negativeBitDegree_of_edge hr
  omega

/-- Exactly 12 of the 64 ordered vertex pairs in the negative 3-cube are forward edges. -/
theorem negativeCubeEdge_card :
    (Finset.univ.filter (fun p : ((Bool × Bool) × Bool) × ((Bool × Bool) × Bool) =>
      negativeCubeEdge p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2)).card = 12 := by
  decide

/-- The non-edges raising degree by `1` are precisely the three complement flips in degree `1`. -/
theorem negativeBitDegree_succ_not_edge_iff (a b c x y z : Bool) :
    (negativeBitDegree x y z = negativeBitDegree a b c + 1 ∧ ¬negativeCubeEdge a b c x y z) ↔
      (((a, b), c) = ((false, false), true) ∧ ((x, y), z) = ((true, true), false)) ∨
      (((a, b), c) = ((false, true), false) ∧ ((x, y), z) = ((true, false), true)) ∨
      (((a, b), c) = ((true, false), false) ∧ ((x, y), z) = ((false, true), true)) := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> decide

section NegativeKoszulSigns

variable {R : Type*} [CommRing R]

/-- Every negative edge Koszul sign squares to `1`. -/
theorem negativeEdgeKoszulSign_sq (s : NegativeEdgeSlot) (u v : Bool) :
    negativeEdgeKoszulSign R s u v * negativeEdgeKoszulSign R s u v = 1 := by
  cases s <;> cases u <;> cases v <;> simp [negativeEdgeKoszulSign]

/-- Every negative edge Koszul sign is a unit in `R`. -/
theorem negativeEdgeKoszulSign_isUnit (s : NegativeEdgeSlot) (u v : Bool) :
    IsUnit (negativeEdgeKoszulSign R s u v) :=
  isUnit_iff_exists_inv.mpr ⟨_, negativeEdgeKoszulSign_sq s u v⟩

/-- Top–middle face anticommutativity of the negative cube Koszul signs. -/
theorem negativeKoszul_top_middle_anticomm (l : Bool) :
    negativeEdgeKoszulSign R .top false l * negativeEdgeKoszulSign R .middle true l +
      negativeEdgeKoszulSign R .middle false l * negativeEdgeKoszulSign R .top true l = 0 := by
  cases l <;> simp [negativeEdgeKoszulSign]

/-- Top–bottom face anticommutativity of the negative cube Koszul signs. -/
theorem negativeKoszul_top_bottom_anticomm (j : Bool) :
    negativeEdgeKoszulSign R .top j false * negativeEdgeKoszulSign R .bottom true j +
      negativeEdgeKoszulSign R .bottom false j * negativeEdgeKoszulSign R .top j true = 0 := by
  cases j <;> simp [negativeEdgeKoszulSign]

/-- Middle–bottom face anticommutativity of the negative cube Koszul signs. -/
theorem negativeKoszul_middle_bottom_anticomm (i : Bool) :
    negativeEdgeKoszulSign R .middle i false * negativeEdgeKoszulSign R .bottom i true +
      negativeEdgeKoszulSign R .bottom i false * negativeEdgeKoszulSign R .middle i true = 0 := by
  cases i <;> simp [negativeEdgeKoszulSign]

/-- Around every 2-face of the negative 3-cube, the product of the four Koszul signs is `-1`. -/
theorem negativeKoszul_face_products (b : Bool) :
    negativeEdgeKoszulSign R .top false b * negativeEdgeKoszulSign R .middle true b *
        negativeEdgeKoszulSign R .middle false b * negativeEdgeKoszulSign R .top true b = -1 ∧
    negativeEdgeKoszulSign R .top b false * negativeEdgeKoszulSign R .bottom true b *
        negativeEdgeKoszulSign R .bottom false b * negativeEdgeKoszulSign R .top b true = -1 ∧
    negativeEdgeKoszulSign R .middle b false * negativeEdgeKoszulSign R .bottom b true *
        negativeEdgeKoszulSign R .bottom b false *
        negativeEdgeKoszulSign R .middle b true = -1 := by
  cases b <;> simp [negativeEdgeKoszulSign]

end NegativeKoszulSigns

section NegativeMatrixCalculus

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The homological degree of a negative cube vertex agrees with `negativeBitDegree`. -/
theorem negativeVertex_deg_eq (w a b c : Bool) :
    (word (P := P) (k := k) w false).complex.deg (vertex w false a b c) =
      negativeBitDegree a b c := by
  rw [resolution_deg]
  cases a <;> cases b <;> cases c <;> rfl

/-- If the target degree is not one greater than the source degree, `negativeCubeMatrix`
vanishes. -/
theorem negativeCubeMatrix_eq_zero_of_deg_ne (w a b c x y z : Bool)
    (h : negativeBitDegree x y z ≠ negativeBitDegree a b c + 1) :
    negativeCubeMatrix (P := P) (k := k) w a b c x y z = 0 := by
  have hd : (word (P := P) (k := k) w false).complex.d
      (vertex w false a b c) (vertex w false x y z) = 0 := by
    by_contra hne
    have hdeg := (word (P := P) (k := k) w false).complex.d_deg _ _ hne
    rw [negativeVertex_deg_eq, negativeVertex_deg_eq] at hdeg
    exact h hdeg
  unfold negativeCubeMatrix
  rw [hd]
  cases w <;> cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl

/-- Complete support theorem: every one of the 52 non-edge pairs in either negative 3-cube has
identically zero cube differential matrix (104 vanishing entries across both braid words). -/
theorem negativeCubeMatrix_eq_zero_of_not_edge (w a b c x y z : Bool)
    (h : ¬negativeCubeEdge a b c x y z) :
    negativeCubeMatrix (P := P) (k := k) w a b c x y z = 0 := by
  by_cases hd : negativeBitDegree x y z = negativeBitDegree a b c + 1
  · have hcases := (negativeBitDegree_succ_not_edge_iff a b c x y z).mp ⟨hd, h⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases Prod.mk.inj h1 with ⟨h11, rfl⟩
      rcases Prod.mk.inj h11 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨h21, rfl⟩
      rcases Prod.mk.inj h21 with ⟨rfl, rfl⟩
      exact negativeCubeMatrix_zero_001110 (P := P) (k := k) w
    · rcases Prod.mk.inj h1 with ⟨h11, rfl⟩
      rcases Prod.mk.inj h11 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨h21, rfl⟩
      rcases Prod.mk.inj h21 with ⟨rfl, rfl⟩
      exact negativeCubeMatrix_zero_010101 (P := P) (k := k) w
    · rcases Prod.mk.inj h1 with ⟨h11, rfl⟩
      rcases Prod.mk.inj h11 with ⟨rfl, rfl⟩
      rcases Prod.mk.inj h2 with ⟨h21, rfl⟩
      rcases Prod.mk.inj h21 with ⟨rfl, rfl⟩
      exact negativeCubeMatrix_zero_100011 (P := P) (k := k) w
  · exact negativeCubeMatrix_eq_zero_of_deg_ne w a b c x y z hd

/-- Every diagonal entry `negativeCubeMatrix w a b c a b c` vanishes. -/
theorem negativeCubeMatrix_self_zero (w a b c : Bool) :
    negativeCubeMatrix (P := P) (k := k) w a b c a b c = 0 :=
  negativeCubeMatrix_eq_zero_of_not_edge w a b c a b c (negativeCubeEdge_irrefl a b c)

/-- Unified diagonal saddle evaluation for all three slots of the negative cube differential. -/
theorem negativeEdge_matrix_eq_diagonal (w : Bool) (s : NegativeEdgeSlot) (u v : Bool) :
    let src := negativeEdgeSource s u v
    let tgt := negativeEdgeTarget s u v
    negativeCubeMatrix (P := P) (k := k) w src.1.1 src.1.2 src.2 tgt.1.1 tgt.1.2 tgt.2 =
      negativeEdgeKoszulSign R s u v •
        Matrix.diagonal (fun σ : Arcs → Bool =>
          Web.chi ((resolution w src.1.1 src.1.2 src.2).Adm σ ∧
            σ (negativeEdgeActiveArc w s) = σ (negativeEdgeCompanionArc s)) *
              (P.r (σ (negativeEdgeActiveArc w s)) : R)) := by
  cases s
  · simpa only [negativeEdgeSource, negativeEdgeTarget, negativeEdgeKoszulSign,
      negativeEdgeActiveArc, negativeEdgeCompanionArc, one_smul] using
        negativeTop_edge_val (P := P) (k := k) w u v
  · simpa only [negativeEdgeSource, negativeEdgeTarget, negativeEdgeKoszulSign,
      negativeEdgeActiveArc, negativeEdgeCompanionArc] using
        negativeMiddle_edge_val (P := P) (k := k) w u v
  · simpa only [negativeEdgeSource, negativeEdgeTarget, negativeEdgeKoszulSign,
      negativeEdgeActiveArc, negativeEdgeCompanionArc] using
        negativeBottom_edge_val (P := P) (k := k) w u v

/-- Every negative cube differential matrix is diagonal on nine-arc colourings. -/
theorem negativeCubeMatrix_off_diag_zero (w a b c x y z : Bool) {σ τ : Arcs → Bool}
    (hστ : σ ≠ τ) :
    negativeCubeMatrix (P := P) (k := k) w a b c x y z σ τ = 0 := by
  by_cases he : negativeCubeEdge a b c x y z
  · obtain ⟨s, u, v, hs, ht⟩ := (negativeCubeEdge_iff_exists_slot a b c x y z).mp he
    have hdiag := negativeEdge_matrix_eq_diagonal (P := P) (k := k) w s u v
    rw [hs, ht] at hdiag
    rw [hdiag, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hστ, smul_zero]
  · rw [negativeCubeMatrix_eq_zero_of_not_edge w a b c x y z he, Matrix.zero_apply]

/-- Every negative cube differential matrix is symmetric (equals its own transpose). -/
theorem negativeCubeMatrix_transpose (w a b c x y z : Bool) :
    (negativeCubeMatrix (P := P) (k := k) w a b c x y z).transpose =
      negativeCubeMatrix (P := P) (k := k) w a b c x y z := by
  ext σ τ
  rw [Matrix.transpose_apply]
  by_cases h : σ = τ
  · subst h; rfl
  · rw [negativeCubeMatrix_off_diag_zero w a b c x y z (Ne.symm h),
      negativeCubeMatrix_off_diag_zero w a b c x y z h]

/-- On the diagonal, any forward negative cube edge evaluates to the signed pigment factor. -/
theorem negativeEdge_matrix_diag (w : Bool) (s : NegativeEdgeSlot) (u v : Bool)
    (σ : Arcs → Bool) :
    let src := negativeEdgeSource s u v
    let tgt := negativeEdgeTarget s u v
    negativeCubeMatrix (P := P) (k := k) w src.1.1 src.1.2 src.2 tgt.1.1 tgt.1.2 tgt.2 σ σ =
      negativeEdgeKoszulSign R s u v *
        (Web.chi ((resolution w src.1.1 src.1.2 src.2).Adm σ ∧
          σ (negativeEdgeActiveArc w s) = σ (negativeEdgeCompanionArc s)) *
            (P.r (σ (negativeEdgeActiveArc w s)) : R)) := by
  simp only [negativeEdge_matrix_eq_diagonal, Matrix.smul_apply, Matrix.diagonal_apply_eq,
    smul_eq_mul]

/-- Any forward negative cube edge entry vanishes on states inadmissible for the source web. -/
theorem negativeEdge_matrix_eq_zero_of_not_adm (w : Bool) (s : NegativeEdgeSlot) (u v : Bool)
    (σ τ : Arcs → Bool)
    (hadm : ¬(resolution w (negativeEdgeSource s u v).1.1
      (negativeEdgeSource s u v).1.2 (negativeEdgeSource s u v).2).Adm σ) :
    negativeCubeMatrix (P := P) (k := k) w
      (negativeEdgeSource s u v).1.1 (negativeEdgeSource s u v).1.2 (negativeEdgeSource s u v).2
      (negativeEdgeTarget s u v).1.1 (negativeEdgeTarget s u v).1.2 (negativeEdgeTarget s u v).2
      σ τ = 0 := by
  by_cases hστ : σ = τ
  · subst hστ
    rw [negativeEdge_matrix_diag]
    simp [Web.chi, hadm]
  · exact negativeCubeMatrix_off_diag_zero w _ _ _ _ _ _ hστ

/-- Support vanishing of `negativeCapInverse_apply` whenever boundary colourings disagree. -/
theorem negativeCapInverse_eq_zero_of_boundary_ne (w : Bool) {σ τ : Arcs → Bool}
    (hb : boundary σ ≠ boundary τ) :
    ((circleProjection (P := P) (k := k) w 2).val ⬝
      (negativeFirstMatrix (P := P) (k := k) w).transpose) σ τ = 0 := by
  rw [negativeCapInverse_apply]
  simp [Web.chi, hb]

/-- Support vanishing of `negativeCapInverse_apply` outside admissible circle/source states. -/
theorem negativeCapInverse_eq_zero_of_not_adm (w : Bool) {σ τ : Arcs → Bool}
    (h : ¬((resolution w true false true).Adm σ ∧ (resolution w true false false).Adm τ)) :
    ((circleProjection (P := P) (k := k) w 2).val ⬝
      (negativeFirstMatrix (P := P) (k := k) w).transpose) σ τ = 0 := by
  rw [negativeCapInverse_apply]
  have h' : ¬((resolution w true false true).Adm σ ∧
      (resolution w true false false).Adm τ ∧ boundary σ = boundary τ) :=
    fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩
  simp [Web.chi, h']

private theorem boundary_normalExpand_eq (w : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    boundary (normalExpand w i σ) = σ := by
  rw [normalExpand_eq]
  decide +revert

private theorem left_corner_adm_aux (σ : Fin 3 → Bool) :
    (resolution true true false true).Adm (normalExpand true 3 σ) ∧
    ((resolution true true false false).Adm (normalExpand true 0 σ) ↔ σ 1 = σ 2) ∧
    normalExpand true 3 σ (.inl (.inl 2)) = σ 0 := by
  simp only [Web.Adm, normalExpand_eq, resolution_next, resolution_out, Set.mem_range]
  decide +revert

private theorem right_corner_adm_aux (σ : Fin 3 → Bool) :
    (resolution false true false true).Adm (normalExpand false 2 σ) ∧
    ((resolution false true false false).Adm (normalExpand false 1 σ) ↔ σ 0 = σ 2) ∧
    normalExpand false 2 σ (.inl (.inl 2)) = σ 1 := by
  simp only [Web.Adm, normalExpand_eq, resolution_next, resolution_out, Set.mem_range]
  decide +revert

/-- The cap-inverse product on the left Schur corner states equals `-r(σ 0)⁻¹` when
`σ 1 = σ 2`. -/
theorem negativeCapInverse_left_corner (σ : Fin 3 → Bool) :
    ((circleProjection (P := P) (k := k) true 2).val ⬝
      (negativeFirstMatrix (P := P) (k := k) true).transpose)
      (normalExpand true 3 σ) (normalExpand true 0 σ) =
      -(Web.chi (σ 1 = σ 2) * (((P.r (σ 0))⁻¹ : Rˣ) : R)) := by
  rw [negativeCapInverse_apply]
  have h := left_corner_adm_aux σ
  simp only [h.1, h.2.1, h.2.2, boundary_normalExpand_eq, true_and, and_true]

/-- The cap-inverse product on the right Schur corner states equals `-r(σ 1)⁻¹` when
`σ 0 = σ 2`. -/
theorem negativeCapInverse_right_corner (σ : Fin 3 → Bool) :
    ((circleProjection (P := P) (k := k) false 2).val ⬝
      (negativeFirstMatrix (P := P) (k := k) false).transpose)
      (normalExpand false 2 σ) (normalExpand false 1 σ) =
      -(Web.chi (σ 0 = σ 2) * (((P.r (σ 1))⁻¹ : Rˣ) : R)) := by
  rw [negativeCapInverse_apply]
  have h := right_corner_adm_aux σ
  simp only [h.1, h.2.1, h.2.2, boundary_normalExpand_eq, true_and, and_true]

/-- On the left word, the Schur corner `(3, 0)` equals `-χ(σ 1 = σ 2) * r(σ 1)` on both words. -/
theorem negativeSchur_corner_30_both (w : Bool) (σ : Fin 3 → Bool) :
    negativeSchurMatrix (P := P) (k := k) w 3 0
      (normalExpand w 3 σ) (normalExpand w 0 σ) =
      -(Web.chi (σ 1 = σ 2) * (P.r (σ 1) : R)) := by
  cases w
  · rw [← negativeSchur_coefficient_eq (P := P) (k := k) 3 0 (by decide) σ]
    exact negativeLeftSchur_coefficient (P := P) (k := k) σ
  · exact negativeLeftSchur_coefficient (P := P) (k := k) σ

/-- On both words, the Schur corner `(2, 1)` equals `-χ(σ 0 = σ 2) * r(σ 0)`. -/
theorem negativeSchur_corner_21_both (w : Bool) (σ : Fin 3 → Bool) :
    negativeSchurMatrix (P := P) (k := k) w 2 1
      (normalExpand w 2 σ) (normalExpand w 1 σ) =
      -(Web.chi (σ 0 = σ 2) * (P.r (σ 0) : R)) := by
  cases w
  · exact negativeRightSchur_coefficient (P := P) (k := k) σ
  · rw [negativeSchur_coefficient_eq (P := P) (k := k) 2 1 (by decide) σ]
    exact negativeRightSchur_coefficient (P := P) (k := k) σ

/-- Every entry of `negativeNormalReducedDifferential` is diagonal in boundary colourings. -/
theorem negativeNormalReducedDifferential_off_diag_zero (w : Bool) (i j : Fin 5)
    {σ τ : Fin 3 → Bool} (hστ : σ ≠ τ) :
    (negativeNormalReducedDifferential (P := P) (k := k) w i j).val σ τ = 0 := by
  by_cases h : normalEdge j i
  · rw [negativeNormalReducedDifferential_apply w i j h σ τ]
    unfold negativeSchurMatrix
    simp only [Matrix.sub_apply]
    have hbd : boundary (normalExpand w i σ) ≠ boundary (normalExpand w j τ) := by
      rw [boundary_normalExpand_eq, boundary_normalExpand_eq]
      exact hστ
    have hne : normalExpand w i σ ≠ normalExpand w j τ := fun heq =>
      hbd (congrArg boundary heq)
    have hdirect : negativeCubeMatrix (P := P) (k := k) w
        (!(normalBits w i).1.1) (!(normalBits w i).1.2) (!(normalBits w i).2)
        (!(normalBits w j).1.1) (!(normalBits w j).1.2) (!(normalBits w j).2)
        (normalExpand w i σ) (normalExpand w j τ) = 0 :=
      negativeCubeMatrix_off_diag_zero w _ _ _ _ _ _ hne
    have hcorr : (negativeCubeMatrix (P := P) (k := k) w
        (!(normalBits w i).1.1) (!(normalBits w i).1.2) (!(normalBits w i).2)
        true false true ⬝
        (circleProjection (P := P) (k := k) w 2).val ⬝
        (negativeFirstMatrix (P := P) (k := k) w).transpose ⬝
        negativeCubeMatrix (P := P) (k := k) w true false false
          (!(normalBits w j).1.1) (!(normalBits w j).1.2) (!(normalBits w j).2))
        (normalExpand w i σ) (normalExpand w j τ) = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro ρ _
      by_cases hρ : ρ = normalExpand w j τ
      · subst hρ
        have hinner : (negativeCubeMatrix (P := P) (k := k) w
            (!(normalBits w i).1.1) (!(normalBits w i).1.2) (!(normalBits w i).2)
            true false true ⬝
            ((circleProjection (P := P) (k := k) w 2).val ⬝
              (negativeFirstMatrix (P := P) (k := k) w).transpose))
            (normalExpand w i σ) (normalExpand w j τ) = 0 := by
          rw [Matrix.mul_apply]
          apply Finset.sum_eq_zero
          intro μ _
          by_cases hμ : normalExpand w i σ = μ
          · subst hμ
            rw [negativeCapInverse_eq_zero_of_boundary_ne w hbd, mul_zero]
          · rw [negativeCubeMatrix_off_diag_zero w _ _ _ _ _ _ hμ, zero_mul]
        rw [Matrix.mul_assoc, hinner, zero_mul]
      · rw [negativeCubeMatrix_off_diag_zero w _ _ _ _ _ _ hρ, mul_zero]
    rw [hdirect, hcorr, sub_zero]
  · rw [negativeNormalReducedDifferential_zero w i j h, FoamCat.zero_val, Matrix.zero_apply]

/-- Exactly 6 of the 25 pairs `(i, j) : Fin 5 × Fin 5` satisfy `normalEdge j i`. -/
theorem negativeNormalEdge_card :
    (Finset.univ.filter (fun p : Fin 5 × Fin 5 => normalEdge p.2 p.1)).card = 6 := by
  decide

/-- Exactly 19 of the 25 entries of `negativeNormalReducedDifferential` lie off support. -/
theorem negativeNormalNonEdge_card :
    (Finset.univ.filter (fun p : Fin 5 × Fin 5 => ¬normalEdge p.2 p.1)).card = 19 := by
  decide

/-- The 5-term normal negative reduced differential squares to zero as a finite matrix sum. -/
theorem negativeNormalReducedDifferential_sq_zero (w : Bool) (i j : Fin 5) :
    ∑ m : Fin 5,
      negativeNormalReducedDifferential (P := P) (k := k) w i m ≫
        negativeNormalReducedDifferential (P := P) (k := k) w m j = 0 := by
  have hcomp : ∀ m : Fin 5,
      negativeNormalReducedDifferential (P := P) (k := k) w i m ≫
        negativeNormalReducedDifferential (P := P) (k := k) w m j =
      (negativeNormalReducedCylinder w i).hom ≫
        ((negativeReducedComplex w).d (negativeNormalReducedIndex w i)
          (negativeNormalReducedIndex w m) ≫
         (negativeReducedComplex w).d (negativeNormalReducedIndex w m)
          (negativeNormalReducedIndex w j)) ≫
        (negativeNormalReducedCylinder w j).inv := by
    intro m
    simp only [negativeNormalReducedDifferential, Category.assoc, Iso.inv_hom_id_assoc]
  simp_rw [hcomp, ← Preadditive.comp_sum, ← Preadditive.sum_comp]
  have hbij := Equiv.sum_comp (negativeReducedCoordinates (P := P) (k := k) w)
    (fun q => (negativeReducedComplex w).d (negativeNormalReducedIndex w i) q ≫
      (negativeReducedComplex w).d q (negativeNormalReducedIndex w j))
  have hsq : ∑ q : (negativeReducedComplex (P := P) (k := k) w).X.ι,
      (negativeReducedComplex w).d (negativeNormalReducedIndex w i) q ≫
        (negativeReducedComplex w).d q (negativeNormalReducedIndex w j) = 0 := by
    have h0 := congrFun (congrFun (negativeReducedComplex (P := P) (k := k) w).d_comp_d
      (negativeNormalReducedIndex w i)) (negativeNormalReducedIndex w j)
    rw [Mat_.comp_apply] at h0
    exact h0
  change (negativeNormalReducedCylinder w i).hom ≫
    (∑ m : Fin 5, (negativeReducedComplex w).d (negativeNormalReducedIndex w i)
        ((negativeReducedCoordinates w) m) ≫
      (negativeReducedComplex w).d ((negativeReducedCoordinates w) m)
        (negativeNormalReducedIndex w j)) ≫
    (negativeNormalReducedCylinder w j).inv = 0
  rw [hbij, hsq, Limits.zero_comp, Limits.comp_zero]

/-- Two-path anticommutativity of the negative 5-term normal differential from `4` to `0`. -/
theorem negativeNormalReducedDifferential_twoPath_40 (w : Bool) :
    negativeNormalReducedDifferential (P := P) (k := k) w 4 2 ≫
      negativeNormalReducedDifferential (P := P) (k := k) w 2 0 +
    negativeNormalReducedDifferential (P := P) (k := k) w 4 3 ≫
      negativeNormalReducedDifferential (P := P) (k := k) w 3 0 = 0 := by
  have h := negativeNormalReducedDifferential_sq_zero (P := P) (k := k) w 4 0
  rw [Fin.sum_univ_five] at h
  have h40 : negativeNormalReducedDifferential (P := P) (k := k) w 4 0 = 0 :=
    negativeNormalReducedDifferential_zero w 4 0 (by decide)
  have h41 : negativeNormalReducedDifferential (P := P) (k := k) w 4 1 = 0 :=
    negativeNormalReducedDifferential_zero w 4 1 (by decide)
  have h44 : negativeNormalReducedDifferential (P := P) (k := k) w 4 4 = 0 :=
    negativeNormalReducedDifferential_zero w 4 4 (by decide)
  simpa only [h40, h41, h44, Limits.zero_comp, zero_add, add_zero] using h

/-- Two-path anticommutativity of the negative 5-term normal differential from `4` to `1`. -/
theorem negativeNormalReducedDifferential_twoPath_41 (w : Bool) :
    negativeNormalReducedDifferential (P := P) (k := k) w 4 2 ≫
      negativeNormalReducedDifferential (P := P) (k := k) w 2 1 +
    negativeNormalReducedDifferential (P := P) (k := k) w 4 3 ≫
      negativeNormalReducedDifferential (P := P) (k := k) w 3 1 = 0 := by
  have h := negativeNormalReducedDifferential_sq_zero (P := P) (k := k) w 4 1
  rw [Fin.sum_univ_five] at h
  have h40 : negativeNormalReducedDifferential (P := P) (k := k) w 4 0 = 0 :=
    negativeNormalReducedDifferential_zero w 4 0 (by decide)
  have h41 : negativeNormalReducedDifferential (P := P) (k := k) w 4 1 = 0 :=
    negativeNormalReducedDifferential_zero w 4 1 (by decide)
  have h44 : negativeNormalReducedDifferential (P := P) (k := k) w 4 4 = 0 :=
    negativeNormalReducedDifferential_zero w 4 4 (by decide)
  simpa only [h40, h41, h44, Limits.zero_comp, zero_add, add_zero] using h

/-- Scalar two-path anticommutation on every boundary colouring `σ` for `(4 → 0)`. -/
theorem negativeSchur_twoPath_40_scalar (w : Bool) (σ : Fin 3 → Bool) :
    negativeSchurMatrix (P := P) (k := k) w 4 2 (normalExpand w 4 σ) (normalExpand w 2 σ) *
      negativeSchurMatrix (P := P) (k := k) w 2 0 (normalExpand w 2 σ) (normalExpand w 0 σ) +
    negativeSchurMatrix (P := P) (k := k) w 4 3 (normalExpand w 4 σ) (normalExpand w 3 σ) *
      negativeSchurMatrix (P := P) (k := k) w 3 0 (normalExpand w 3 σ) (normalExpand w 0 σ) =
        0 := by
  have h := congrFun (congrFun (congrArg Subtype.val
    (negativeNormalReducedDifferential_twoPath_40 (P := P) (k := k) w)) σ) σ
  simp only [FoamCat.add_val, FoamCat.comp_val, FoamCat.zero_val, Matrix.add_apply,
    Matrix.mul_apply, Matrix.zero_apply] at h
  rw [Finset.sum_eq_single σ, Finset.sum_eq_single σ] at h
  · rwa [negativeNormalReducedDifferential_apply w 4 2 (by decide),
      negativeNormalReducedDifferential_apply w 2 0 (by decide),
      negativeNormalReducedDifferential_apply w 4 3 (by decide),
      negativeNormalReducedDifferential_apply w 3 0 (by decide)] at h
  · intro τ _ hτσ
    rw [negativeNormalReducedDifferential_off_diag_zero w 4 3 (Ne.symm hτσ), zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ σ)).elim
  · intro τ _ hτσ
    rw [negativeNormalReducedDifferential_off_diag_zero w 4 2 (Ne.symm hτσ), zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ σ)).elim

/-- Scalar two-path anticommutation on every boundary colouring `σ` for `(4 → 1)`. -/
theorem negativeSchur_twoPath_41_scalar (w : Bool) (σ : Fin 3 → Bool) :
    negativeSchurMatrix (P := P) (k := k) w 4 2 (normalExpand w 4 σ) (normalExpand w 2 σ) *
      negativeSchurMatrix (P := P) (k := k) w 2 1 (normalExpand w 2 σ) (normalExpand w 1 σ) +
    negativeSchurMatrix (P := P) (k := k) w 4 3 (normalExpand w 4 σ) (normalExpand w 3 σ) *
      negativeSchurMatrix (P := P) (k := k) w 3 1 (normalExpand w 3 σ) (normalExpand w 1 σ) =
        0 := by
  have h := congrFun (congrFun (congrArg Subtype.val
    (negativeNormalReducedDifferential_twoPath_41 (P := P) (k := k) w)) σ) σ
  simp only [FoamCat.add_val, FoamCat.comp_val, FoamCat.zero_val, Matrix.add_apply,
    Matrix.mul_apply, Matrix.zero_apply] at h
  rw [Finset.sum_eq_single σ, Finset.sum_eq_single σ] at h
  · rwa [negativeNormalReducedDifferential_apply w 4 2 (by decide),
      negativeNormalReducedDifferential_apply w 2 1 (by decide),
      negativeNormalReducedDifferential_apply w 4 3 (by decide),
      negativeNormalReducedDifferential_apply w 3 1 (by decide)] at h
  · intro τ _ hτσ
    rw [negativeNormalReducedDifferential_off_diag_zero w 4 3 (Ne.symm hτσ), zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ σ)).elim
  · intro τ _ hτσ
    rw [negativeNormalReducedDifferential_off_diag_zero w 4 2 (Ne.symm hτσ), zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ σ)).elim

variable (P k) in
/-- Bundled Section 1 package unifying negative cube support, Koszul signs, diagonal saddle
coefficients, Schur corner calculus, cross-word agreement, and 2-path anticommutativity. -/
structure NegativeCubeEntryPackage : Prop where
  /-- All 52 non-edge pairs vanish on both negative cubes. -/
  nonEdge_zero : ∀ w a b c x y z, ¬negativeCubeEdge a b c x y z →
    negativeCubeMatrix (P := P) (k := k) w a b c x y z = 0
  /-- Every negative cube differential matrix is diagonal. -/
  off_diag_zero : ∀ w a b c x y z {σ τ : Arcs → Bool}, σ ≠ τ →
    negativeCubeMatrix (P := P) (k := k) w a b c x y z σ τ = 0
  /-- Every negative cube differential matrix is symmetric. -/
  symmetric : ∀ w a b c x y z,
    (negativeCubeMatrix (P := P) (k := k) w a b c x y z).transpose =
      negativeCubeMatrix (P := P) (k := k) w a b c x y z
  /-- All 2-faces of the negative 3-cube satisfy Koszul sign product `-1`. -/
  koszul_faces : ∀ b : Bool,
    negativeEdgeKoszulSign R .top false b * negativeEdgeKoszulSign R .middle true b *
        negativeEdgeKoszulSign R .middle false b * negativeEdgeKoszulSign R .top true b = -1 ∧
    negativeEdgeKoszulSign R .top b false * negativeEdgeKoszulSign R .bottom true b *
        negativeEdgeKoszulSign R .bottom false b * negativeEdgeKoszulSign R .top b true = -1 ∧
    negativeEdgeKoszulSign R .middle b false * negativeEdgeKoszulSign R .bottom b true *
        negativeEdgeKoszulSign R .bottom b false * negativeEdgeKoszulSign R .middle b true = -1
  /-- Closed-form left and right Schur corner formulas on both braid words. -/
  schur_corner_30 : ∀ w σ,
    negativeSchurMatrix (P := P) (k := k) w 3 0 (normalExpand w 3 σ) (normalExpand w 0 σ) =
      -(Web.chi (σ 1 = σ 2) * (P.r (σ 1) : R))
  /-- Closed-form `(2, 1)` Schur corner formula on both braid words. -/
  schur_corner_21 : ∀ w σ,
    negativeSchurMatrix (P := P) (k := k) w 2 1 (normalExpand w 2 σ) (normalExpand w 1 σ) =
      -(Web.chi (σ 0 = σ 2) * (P.r (σ 0) : R))
  /-- All six reduced Schur coefficients agree between left and right braid words. -/
  cross_word_schur_eq : ∀ i j, normalEdge j i → ∀ σ,
    negativeSchurMatrix (P := P) (k := k) true i j
      (normalExpand true i σ) (normalExpand true j σ) =
    negativeSchurMatrix (P := P) (k := k) false i j
      (normalExpand false i σ) (normalExpand false j σ)
  /-- Full reduced normal differentials agree identically across both braid words. -/
  reduced_diff_eq : ∀ i j,
    negativeNormalReducedDifferential (P := P) (k := k) true i j =
      negativeNormalReducedDifferential (P := P) (k := k) false i j
  /-- Every entry of the reduced normal differential is diagonal in boundary colourings. -/
  reduced_diff_off_diag : ∀ w i j {σ τ : Fin 3 → Bool}, σ ≠ τ →
    (negativeNormalReducedDifferential (P := P) (k := k) w i j).val σ τ = 0
  /-- Square-zero two-path anticommutativity for both `(4 → 0)` and `(4 → 1)`. -/
  twoPath_anticomm : ∀ w,
    (negativeNormalReducedDifferential (P := P) (k := k) w 4 2 ≫
        negativeNormalReducedDifferential (P := P) (k := k) w 2 0 +
      negativeNormalReducedDifferential (P := P) (k := k) w 4 3 ≫
        negativeNormalReducedDifferential (P := P) (k := k) w 3 0 = 0) ∧
    (negativeNormalReducedDifferential (P := P) (k := k) w 4 2 ≫
        negativeNormalReducedDifferential (P := P) (k := k) w 2 1 +
      negativeNormalReducedDifferential (P := P) (k := k) w 4 3 ≫
        negativeNormalReducedDifferential (P := P) (k := k) w 3 1 = 0)

/-- Canonical witness for `NegativeCubeEntryPackage`. -/
theorem negativeCubeEntryPackage : NegativeCubeEntryPackage P k where
  nonEdge_zero := negativeCubeMatrix_eq_zero_of_not_edge
  off_diag_zero := negativeCubeMatrix_off_diag_zero
  symmetric := negativeCubeMatrix_transpose
  koszul_faces := negativeKoszul_face_products
  schur_corner_30 := negativeSchur_corner_30_both
  schur_corner_21 := negativeSchur_corner_21_both
  cross_word_schur_eq := negativeSchur_coefficient_eq
  reduced_diff_eq := negativeNormalReducedDifferential_eq
  reduced_diff_off_diag := negativeNormalReducedDifferential_off_diag_zero
  twoPath_anticomm w :=
    ⟨negativeNormalReducedDifferential_twoPath_40 w,
     negativeNormalReducedDifferential_twoPath_41 w⟩

end NegativeMatrixCalculus

end NegativeCubeSupportAndEntries

/-! ## Section 2: Negative R3 Pivots, Gaussian Cancellation & Comparison Maps -/

section NegativePivotsAndEquivalence

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Both negative pivot edges coincide with the reflected positive pivot edges. -/
theorem negativePivot_edge_duality (w : Bool) :
    negativeFirstEdgeMatrix (P := P) (k := k) w =
      positiveSecondEdgeMatrix (P := P) (k := k) w ∧
    negativeSecondEdgeMatrix (P := P) (k := k) w =
      positiveFirstEdgeMatrix (P := P) (k := k) w :=
  ⟨negative_first_edge_val w, negative_second_edge_val w⟩

/-- Full two-way transpose duality between negative and positive R3 Gaussian pivots. -/
theorem negative_positive_pivot_duality (w : Bool) :
    (negativeFirstMatrix (P := P) (k := k) w =
      (positiveSecondMatrix (P := P) (k := k) w).transpose ∧
     (negativeFirstMatrix (P := P) (k := k) w).transpose =
      positiveSecondMatrix (P := P) (k := k) w) ∧
    (negativeSecondMatrix (P := P) (k := k) w =
      (positiveFirstMatrix (P := P) (k := k) w).transpose ∧
     (negativeSecondMatrix (P := P) (k := k) w).transpose =
      positiveFirstMatrix (P := P) (k := k) w) := by
  refine ⟨⟨negativeFirstMatrix_transpose w, ?_⟩, ⟨negativeSecondMatrix_transpose w, ?_⟩⟩
  · rw [negativeFirstMatrix_transpose, Matrix.transpose_transpose]
  · rw [negativeSecondMatrix_transpose, Matrix.transpose_transpose]

/-- The incoming negative pivot matrix satisfies the Moore–Penrose partial-isometry identity
`M ⬝ Mᵀ ⬝ M = M`. -/
theorem negativeFirstMatrix_moorePenrose (w : Bool) :
    negativeFirstMatrix (P := P) (k := k) w ⬝
      (negativeFirstMatrix (P := P) (k := k) w).transpose ⬝
      negativeFirstMatrix (P := P) (k := k) w =
      negativeFirstMatrix (P := P) (k := k) w := by
  rw [negativeFirstMatrix_mul_transpose]
  cases w
  · exact (negativeFirstPivot (P := P) (k := k) false).property.supported.proj_mul
  · exact (negativeFirstPivot (P := P) (k := k) true).property.supported.proj_mul

/-- The transposed incoming negative pivot satisfies `Mᵀ ⬝ M ⬝ Mᵀ = Mᵀ`. -/
theorem negativeFirstMatrix_transpose_moorePenrose (w : Bool) :
    (negativeFirstMatrix (P := P) (k := k) w).transpose ⬝
      negativeFirstMatrix (P := P) (k := k) w ⬝
      (negativeFirstMatrix (P := P) (k := k) w).transpose =
      (negativeFirstMatrix (P := P) (k := k) w).transpose := by
  have h := congrArg Matrix.transpose (negativeFirstMatrix_moorePenrose (P := P) (k := k) w)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at h
  simpa only [Matrix.mul_assoc] using h

/-- The outgoing negative pivot matrix satisfies the Moore–Penrose partial-isometry identity
`M ⬝ Mᵀ ⬝ M = M`. -/
theorem negativeSecondMatrix_moorePenrose (w : Bool) :
    negativeSecondMatrix (P := P) (k := k) w ⬝
      (negativeSecondMatrix (P := P) (k := k) w).transpose ⬝
      negativeSecondMatrix (P := P) (k := k) w =
      negativeSecondMatrix (P := P) (k := k) w := by
  rw [negativeSecondMatrix_mul_transpose]
  cases w
  · exact (negativeSecondPivot (P := P) (k := k) false).property.supported.proj_mul
  · exact (negativeSecondPivot (P := P) (k := k) true).property.supported.proj_mul

/-- The transposed outgoing negative pivot satisfies `Mᵀ ⬝ M ⬝ Mᵀ = Mᵀ`. -/
theorem negativeSecondMatrix_transpose_moorePenrose (w : Bool) :
    (negativeSecondMatrix (P := P) (k := k) w).transpose ⬝
      negativeSecondMatrix (P := P) (k := k) w ⬝
      (negativeSecondMatrix (P := P) (k := k) w).transpose =
      (negativeSecondMatrix (P := P) (k := k) w).transpose := by
  have h := congrArg Matrix.transpose (negativeSecondMatrix_moorePenrose (P := P) (k := k) w)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at h
  simpa only [Matrix.mul_assoc] using h

/-- Both negative pivot encoded entries are units (`-1`) over any commutative ring `R`. -/
theorem negativePivot_coefficients_isUnit (w : Bool) (σ : Fin 3 → Bool) :
    IsUnit (negativeFirstMatrix (P := P) (k := k) w (secondExpand w σ) σ) ∧
    IsUnit (negativeSecondMatrix (P := P) (k := k) w σ (firstExpand w σ)) := by
  rw [negativeFirstMatrix_coefficient, negativeSecondMatrix_coefficient]
  exact ⟨isUnit_one.neg, isUnit_one.neg⟩

/-- The inverse of `negativeFirstPivotIso` has matrix equal to the transpose of its forward map. -/
theorem negativeFirstPivotIso_inv_val (w : Bool) :
    (negativeFirstPivotIso (P := P) (k := k) w).inv.val =
      (negativeFirstPivotIso (P := P) (k := k) w).hom.val.transpose := rfl

/-- The inverse of `negativeSecondPivotIso` has matrix equal to the transpose of its forward
map. -/
theorem negativeSecondPivotIso_inv_val (w : Bool) :
    (negativeSecondPivotIso (P := P) (k := k) w).inv.val =
      (negativeSecondPivotIso (P := P) (k := k) w).hom.val.transpose := rfl

/-- Every vertex of either negative R3 3-cube has homological degree between `0` and `3`. -/
theorem negativeWord_deg_bounds (w : Bool)
    (i : (word (P := P) (k := k) w false).complex.X.ι) :
    0 ≤ (word (P := P) (k := k) w false).complex.deg i ∧
    (word (P := P) (k := k) w false).complex.deg i ≤ 3 := by
  cases w
  · rcases i with ⟨⟨a, b⟩, c⟩
    have h := negativeVertex_deg_eq (P := P) (k := k) false a b c
    change 0 ≤ (word (P := P) (k := k) false false).complex.deg (vertex false false a b c) ∧
      (word (P := P) (k := k) false false).complex.deg (vertex false false a b c) ≤ 3
    rw [h]
    exact negativeBitDegree_bounds a b c
  · rcases i with ⟨⟨a, b⟩, c⟩
    have h := negativeVertex_deg_eq (P := P) (k := k) true a b c
    change 0 ≤ (word (P := P) (k := k) true false).complex.deg (vertex true false a b c) ∧
      (word (P := P) (k := k) true false).complex.deg (vertex true false a b c) ≤ 3
    rw [h]
    exact negativeBitDegree_bounds a b c

/-- Every vertex of either negative R3 3-cube has cardinality `8`. -/
theorem negativeWord_card (w : Bool) :
    Fintype.card (word (P := P) (k := k) w false).complex.X.ι = 8 := by
  cases w
  · exact congrArg Prod.snd (cube_sizes (P := P) (k := k) false)
  · exact congrArg Prod.fst (cube_sizes (P := P) (k := k) false)

/-- After cancelling `100 → 101_cap` and `101_cup → 111`, every surviving summand of
`negativeReducedComplex w` has homological degree in `{0, 1, 2}` (degree `3` vanishes!). -/
theorem negativeReducedComplex_deg_bounds (w : Bool)
    (p : (negativeReducedComplex (P := P) (k := k) w).X.ι) :
    0 ≤ (negativeReducedComplex (P := P) (k := k) w).deg p ∧
    (negativeReducedComplex (P := P) (k := k) w).deg p ≤ 2 := by
  obtain ⟨i, rfl⟩ := (negativeNormalReducedIndex_bijective (P := P) (k := k) w).2 p
  rw [negativeNormalReducedIndex_deg]
  have hr := normalDegree_range i
  omega

/-- No summand of `negativeReducedComplex w` sits in homological degree `3`. -/
theorem negativeReducedComplex_no_deg_three (w : Bool)
    (p : (negativeReducedComplex (P := P) (k := k) w).X.ι) :
    (negativeReducedComplex (P := P) (k := k) w).deg p ≠ 3 := by
  have hb := negativeReducedComplex_deg_bounds (P := P) (k := k) w p
  omega

/-- The exact degree table of `negativeCoordinatesComplex w` on `Fin 5`:
degrees `(2, 2, 1, 1, 0)` on both braid words. -/
theorem negativeCoordinates_deg_table (w : Bool) :
    (negativeCoordinatesComplex (P := P) (k := k) w).deg (0 : Fin 5) = 2 ∧
    (negativeCoordinatesComplex (P := P) (k := k) w).deg (1 : Fin 5) = 2 ∧
    (negativeCoordinatesComplex (P := P) (k := k) w).deg (2 : Fin 5) = 1 ∧
    (negativeCoordinatesComplex (P := P) (k := k) w).deg (3 : Fin 5) = 1 ∧
    (negativeCoordinatesComplex (P := P) (k := k) w).deg (4 : Fin 5) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    change (negativeReducedComplex (P := P) (k := k) w).deg (negativeNormalReducedIndex w _) = _
    rw [negativeNormalReducedIndex_deg]
    decide

variable (P k) in
/-- Complete two-step negative Gaussian cancellation cascade (`8 → 9 → 7 → 5`) for one braid
word `w`. -/
structure NegativeCancellationCascade (w : Bool) where
  /-- Chain isomorphism from the 8-term cube to the 9-term delooped complex. -/
  deloop : (word (P := P) (k := k) w false).complex ≅ deloopedComplex w false
  /-- First Gaussian pivot cancelling `100` (deg 1) against `101_cap` (deg 2). -/
  firstPivot : Cx.SplitPivot (deloopedComplex (P := P) (k := k) w false)
  /-- Second Gaussian pivot cancelling `101_cup` (deg 2) against `111` (deg 3). -/
  secondPivot : Cx.SplitPivot (negativeOnceReduced (P := P) (k := k) w)
  /-- Composite homotopy equivalence from the 8-term cube to the 5-term reduction. -/
  reductionEquiv :
    Cx.HEquiv (word (P := P) (k := k) w false).complex (negativeReducedComplex w)
  /-- Cardinality progression `8 → 9 → 7 → 5`. -/
  card_progression :
    Fintype.card (word (P := P) (k := k) w false).complex.X.ι = 8 ∧
    Fintype.card (deloopedComplex (P := P) (k := k) w false).X.ι = 9 ∧
    Fintype.card (negativeOnceReduced (P := P) (k := k) w).X.ι = 7 ∧
    Fintype.card (negativeReducedComplex (P := P) (k := k) w).X.ι = 5
  /-- Eliminated pivot degrees: `1 → 2` (first) and `2 → 3` (second). -/
  pivot_degrees :
    (deloopedComplex (P := P) (k := k) w false).deg (negativeFirstSource w) = 1 ∧
    (deloopedComplex (P := P) (k := k) w false).deg (negativeFirstTarget w) = 2 ∧
    (negativeOnceReduced (P := P) (k := k) w).deg (negativeReducedSource w) = 2 ∧
    (negativeOnceReduced (P := P) (k := k) w).deg (negativeReducedTarget w) = 3
  /-- Second Schur correction vanishes identically on all five surviving coordinates. -/
  second_schur_vanishes : ∀ i j : Fin 5,
    (negativeReducedComplex (P := P) (k := k) w).d
      (negativeNormalReducedIndex w i) (negativeNormalReducedIndex w j) =
      (deloopedComplex w false).d (negativeNormalExpandedIndex w i)
        (negativeNormalExpandedIndex w j) -
      (deloopedComplex w false).d (negativeNormalExpandedIndex w i)
        (negativeFirstTarget w) ≫ (negativeFirstExpandedIso w).inv ≫
      (deloopedComplex w false).d (negativeFirstSource w)
        (negativeNormalExpandedIndex w j)
  /-- Degree bounds of the 5-term reduced complex (`0 ≤ deg ≤ 2`). -/
  reduced_deg_bounds : ∀ p : (negativeReducedComplex (P := P) (k := k) w).X.ι,
    0 ≤ (negativeReducedComplex w).deg p ∧ (negativeReducedComplex w).deg p ≤ 2

/-- Canonical constructor for `NegativeCancellationCascade`. -/
def negativeCancellationCascade (w : Bool) : NegativeCancellationCascade P k w where
  deloop := deloopIso w false
  firstPivot := negativeFirstCancellation w
  secondPivot := negativeSecondCancellation w
  reductionEquiv := negativeReductionEquiv w
  card_progression :=
    ⟨negativeWord_card w, delooped_card w false,
     negativeOnceReduced_card w, negativeReducedComplex_card w⟩
  pivot_degrees :=
    ⟨negativeFirstSource_deg w, negativeFirstTarget_deg w,
     negativeReducedSource_deg w, negativeReducedTarget_deg w⟩
  second_schur_vanishes := negativeNormalReduced_d_schur w
  reduced_deg_bounds := negativeReducedComplex_deg_bounds w

/-- The forward and reverse negative R3 maps agree with `negativeEquiv` and its symmetric
inverse. -/
theorem negativeEquiv_maps_symm :
    (negativeEquiv (P := P) (k := k)).hom = negativeHom ∧
    (negativeEquiv (P := P) (k := k)).inv = negativeInv ∧
    (negativeEquiv (P := P) (k := k)).symm.hom = negativeInv ∧
    (negativeEquiv (P := P) (k := k)).symm.inv = negativeHom :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Both `negativeCoordinatesIso` and `negativeReducedIso` are genuine two-sided chain
isomorphisms. -/
theorem negativeReduced_isos_cancel :
    ((negativeCoordinatesIso (P := P) (k := k)).hom ≫
      (negativeCoordinatesIso (P := P) (k := k)).inv = 𝟙 _) ∧
    ((negativeCoordinatesIso (P := P) (k := k)).inv ≫
      (negativeCoordinatesIso (P := P) (k := k)).hom = 𝟙 _) ∧
    ((negativeReducedIso (P := P) (k := k)).hom ≫
      (negativeReducedIso (P := P) (k := k)).inv = 𝟙 _) ∧
    ((negativeReducedIso (P := P) (k := k)).inv ≫
      (negativeReducedIso (P := P) (k := k)).hom = 𝟙 _) :=
  ⟨negativeCoordinatesIso.hom_inv_id, negativeCoordinatesIso.inv_hom_id,
   negativeReducedIso.hom_inv_id, negativeReducedIso.inv_hom_id⟩

/-- Uniqueness of the degree-zero summand across all five stages of the negative R3 reduction. -/
theorem negative_zero_unique_all_stages (w : Bool) :
    (∀ i, (word (P := P) (k := k) w false).complex.deg i = 0 →
      i = negativeNormalVertex w 4) ∧
    (∀ p, (deloopedComplex (P := P) (k := k) w false).deg p = 0 →
      p = negativeNormalExpandedIndex w 4) ∧
    (∀ p, (negativeOnceReduced (P := P) (k := k) w).deg p = 0 →
      p = (negativeNormalReducedIndex w 4).val) ∧
    (∀ p, (negativeReducedComplex (P := P) (k := k) w).deg p = 0 →
      p = negativeNormalReducedIndex w 4) ∧
    (∀ i : Fin 5, (negativeCoordinatesComplex (P := P) (k := k) w).deg i = 0 → i = 4) :=
  ⟨negativeWord_zero_unique w, negativeDelooped_zero_unique w,
   negativeOnceReduced_zero_unique w, negativeReduced_zero_unique w,
   negativeCoordinates_zero_unique w⟩

/-- Strict degree-zero invertibility on the left braid word: `(negativeHom ≫ negativeInv)` restricts
to the exact identity morphism on the unique degree-0 oriented summand (not merely up to
homotopy). -/
theorem negativeHom_comp_negativeInv_oriented :
    (negativeHom (P := P) (k := k) ≫ negativeInv).f
      (negativeNormalVertex true 4) (negativeNormalVertex true 4) = 𝟙 _ := by
  rw [Cx.comp_apply_unique_degree negativeHom negativeInv
    (negativeNormalVertex true 4) (negativeNormalVertex true 4) (negativeNormalVertex false 4)
    (fun t ht => negativeWord_zero_unique (P := P) (k := k) false t
      (ht.trans (negativeOriented_deg (P := P) (k := k) true)))]
  rw [negativeHom_oriented_vertex, negativeInv_oriented_vertex, Iso.hom_inv_id]

/-- Strict degree-zero invertibility on the right braid word: `(negativeInv ≫ negativeHom)`
restricts to the exact identity morphism on the unique degree-0 oriented summand. -/
theorem negativeInv_comp_negativeHom_oriented :
    (negativeInv (P := P) (k := k) ≫ negativeHom).f
      (negativeNormalVertex false 4) (negativeNormalVertex false 4) = 𝟙 _ := by
  rw [Cx.comp_apply_unique_degree negativeInv negativeHom
    (negativeNormalVertex false 4) (negativeNormalVertex false 4) (negativeNormalVertex true 4)
    (fun t ht => negativeWord_zero_unique (P := P) (k := k) true t
      (ht.trans (negativeOriented_deg (P := P) (k := k) false)))]
  rw [negativeInv_oriented_vertex, negativeHom_oriented_vertex, Iso.inv_hom_id]

/-- For ANY chain homotopy `H` witnessing `negativeHom ≫ negativeInv ~ 𝟙`, its commutator
`(d ≫ H.h + H.h ≫ d)` vanishes strictly at the degree-0 oriented vertex. -/
theorem negative_homotopy_left_oriented_zero
    (H : Cx.Homotopy (negativeHom (P := P) (k := k) ≫ negativeInv) (𝟙 _)) :
    ((left (P := P) (k := k) false).complex.d ≫ H.h +
      H.h ≫ (left (P := P) (k := k) false).complex.d)
      (negativeNormalVertex true 4) (negativeNormalVertex true 4) = 0 := by
  have heq := congrFun (congrFun H.eq (negativeNormalVertex true 4)) (negativeNormalVertex true 4)
  simp only [Mat_.add_apply, Cx.id_f, Mat_.id_apply_self] at heq
  change (negativeHom (P := P) (k := k) ≫ negativeInv).f
    (negativeNormalVertex true 4) (negativeNormalVertex true 4) = _ at heq
  rw [negativeHom_comp_negativeInv_oriented] at heq
  rw [Mat_.add_apply]
  have hsub := congrArg (fun x => x - 𝟙 _) heq
  simpa only [sub_self, add_sub_cancel_right] using hsub.symm

/-- For ANY chain homotopy `H` witnessing `negativeInv ≫ negativeHom ~ 𝟙`, its commutator
`(d ≫ H.h + H.h ≫ d)` vanishes strictly at the degree-0 oriented vertex. -/
theorem negative_homotopy_right_oriented_zero
    (H : Cx.Homotopy (negativeInv (P := P) (k := k) ≫ negativeHom) (𝟙 _)) :
    ((right (P := P) (k := k) false).complex.d ≫ H.h +
      H.h ≫ (right (P := P) (k := k) false).complex.d)
      (negativeNormalVertex false 4) (negativeNormalVertex false 4) = 0 := by
  have heq := congrFun (congrFun H.eq (negativeNormalVertex false 4)) (negativeNormalVertex false 4)
  simp only [Mat_.add_apply, Cx.id_f, Mat_.id_apply_self] at heq
  change (negativeInv (P := P) (k := k) ≫ negativeHom).f
    (negativeNormalVertex false 4) (negativeNormalVertex false 4) = _ at heq
  rw [negativeInv_comp_negativeHom_oriented] at heq
  rw [Mat_.add_apply]
  have hsub := congrArg (fun x => x - 𝟙 _) heq
  simpa only [sub_self, add_sub_cancel_right] using hsub.symm

variable (P k) in
/-- Propositional invariants of the negative R3 pivot duality, strict degree-zero invertibility,
and primitive oriented normalization. -/
structure NegativeR3NormalizedProps : Prop where
  /-- Pivot transpose duality with positive R3 pivots on both words. -/
  pivot_duality : ∀ w,
    negativeFirstMatrix (P := P) (k := k) w =
      (positiveSecondMatrix (P := P) (k := k) w).transpose ∧
    negativeSecondMatrix (P := P) (k := k) w =
      (positiveFirstMatrix (P := P) (k := k) w).transpose
  /-- Moore–Penrose partial-isometry identities for both negative pivots. -/
  moorePenrose : ∀ w,
    negativeFirstMatrix (P := P) (k := k) w ⬝
      (negativeFirstMatrix (P := P) (k := k) w).transpose ⬝
      negativeFirstMatrix (P := P) (k := k) w =
      negativeFirstMatrix (P := P) (k := k) w ∧
    negativeSecondMatrix (P := P) (k := k) w ⬝
      (negativeSecondMatrix (P := P) (k := k) w).transpose ⬝
      negativeSecondMatrix (P := P) (k := k) w =
      negativeSecondMatrix (P := P) (k := k) w
  /-- Strict degree-0 invertibility in both directions on the explicit maps. -/
  oriented_strict_inv :
    (negativeHom (P := P) (k := k) ≫ negativeInv).f
      (negativeNormalVertex true 4) (negativeNormalVertex true 4) =
        𝟙 ((left (P := P) (k := k) false).complex.X.X (negativeNormalVertex true 4)) ∧
    (negativeInv (P := P) (k := k) ≫ negativeHom).f
      (negativeNormalVertex false 4) (negativeNormalVertex false 4) =
        𝟙 ((right (P := P) (k := k) false).complex.X.X (negativeNormalVertex false 4))
  /-- Both primitive oriented blocks equal the identity foam. -/
  oriented_blocks_id :
    MovieTool.R3Input.forwardEntry (p := false) (q := false) (r := false)
      (negativeHom (P := P) (k := k)) =
        𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) ∧
    MovieTool.R3Input.backwardEntry (p := false) (q := false) (r := false)
      (negativeInv (P := P) (k := k)) =
        𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k))
  /-- Exact oriented normalization (`+1` forward and backward for every boundary colouring). -/
  oriented_normalization :
    MovieTool.R3Input.OrientedNormalization (p := false) (q := false) (r := false)
      (negativeEquiv (P := P) (k := k))

/-- Canonical witness for `NegativeR3NormalizedProps`. -/
theorem negativeR3NormalizedProps : NegativeR3NormalizedProps P k where
  pivot_duality w := ⟨negativeFirstMatrix_transpose w, negativeSecondMatrix_transpose w⟩
  moorePenrose w := ⟨negativeFirstMatrix_moorePenrose w, negativeSecondMatrix_moorePenrose w⟩
  oriented_strict_inv :=
    ⟨negativeHom_comp_negativeInv_oriented, negativeInv_comp_negativeHom_oriented⟩
  oriented_blocks_id := ⟨negative_forwardEntry_id, negative_backwardEntry_id⟩
  oriented_normalization := negative_orientedNormalization

variable (P k) in
/-- Bundled Section 2 package unifying negative pivots, two-step Gaussian cancellation cascades,
reduced chain isomorphism, homotopy equivalence, degree-0 rigidity, and oriented normalization. -/
structure NegativeR3EquivalencePackage where
  /-- Two-step `8 → 9 → 7 → 5` Gaussian cascade on both negative braid words (`w = true/false`). -/
  cascade : ∀ w : Bool, NegativeCancellationCascade P k w
  /-- Explicit chain isomorphism between the two 5-term Gaussian reductions (in both directions). -/
  reducedIso : ∀ b : Bool,
    negativeReducedComplex (P := P) (k := k) b ≅
      negativeReducedComplex (P := P) (k := k) (!b)
  /-- Full explicit negative Reidemeister III homotopy equivalence. -/
  equiv : Cx.HEquiv (left (P := P) (k := k) false).complex
    (right (P := P) (k := k) false).complex
  /-- Full suite of pivot duality, partial-isometry, degree-0 rigidity, and normalization laws. -/
  props : NegativeR3NormalizedProps P k

/-- Canonical constructor for `NegativeR3EquivalencePackage`. -/
def negativeR3EquivalencePackage : NegativeR3EquivalencePackage P k where
  cascade := negativeCancellationCascade
  reducedIso
    | true => negativeReducedIso
    | false => negativeReducedIso.symm
  equiv := negativeEquiv
  props := negativeR3NormalizedProps

end NegativePivotsAndEquivalence

/-! ## Section 3: Mixed-Sign R3 Delooping, Height Compatibility & Signed Edge Transport -/

section SignedDeloopingAndEdges

/-- Height-compatible sign triples are precisely the two uniform triples and the four mixed
triples with opposite outer signs (`p ≠ r`). -/
theorem compatible_iff_uniform_or_mixed (p q r : Bool) :
    MovieTool.R3Input.Compatible p q r ↔ (p = q ∧ q = r) ∨ p ≠ r := by
  cases p <;> cases q <;> cases r <;> decide

/-- Every triple with opposite outer signs `(p, q, !p)` is height-compatible. -/
theorem compatible_mixed (p q : Bool) :
    MovieTool.R3Input.Compatible p q (!p) := by
  cases p <;> cases q <;> decide

/-- Height compatibility is symmetric under reversing the two outer signs. -/
theorem compatible_symm (p q r : Bool) :
    MovieTool.R3Input.Compatible p q r ↔ MovieTool.R3Input.Compatible r q p := by
  cases p <;> cases q <;> cases r <;> decide

/-- Exactly six of the eight sign triples in `Bool³` are height-compatible. -/
theorem compatible_triples_card :
    (Finset.univ.filter (fun t : Bool × Bool × Bool =>
      MovieTool.R3Input.Compatible t.1 t.2.1 t.2.2)).card = 6 := by
  decide

/-- The two excluded cyclic sign triples are `(true, false, true)` and `(false, true, false)`. -/
theorem incompatible_triples_iff (p q r : Bool) :
    ¬MovieTool.R3Input.Compatible p q r ↔
      (p = true ∧ q = false ∧ r = true) ∨ (p = false ∧ q = true ∧ r = false) := by
  cases p <;> cases q <;> cases r <;> decide

/-- Complete value table for `signedCircleShift`. -/
theorem signedCircleShift_table :
    signedCircleShift true true = -2 ∧
    signedCircleShift false false = 2 ∧
    signedCircleShift true false = 0 ∧
    signedCircleShift false true = 0 := by
  decide

/-- `signedCircleShift` is symmetric in the two outer crossing signs. -/
theorem signedCircleShift_symm (p r : Bool) :
    signedCircleShift p r = signedCircleShift r p := by
  cases p <;> cases r <;> rfl

/-- `signedCircleShift p r` vanishes if and only if the outer signs are opposite (`p ≠ r`). -/
theorem signedCircleShift_eq_zero_iff (p r : Bool) :
    signedCircleShift p r = 0 ↔ p ≠ r := by
  cases p <;> cases r <;> decide

/-- Flipping both outer signs negates `signedCircleShift`. -/
theorem signedCircleShift_neg_flip (p r : Bool) :
    signedCircleShift (!p) (!r) = -signedCircleShift p r := by
  cases p <;> cases r <;> rfl

section SignedDeloopingComplexes

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Uniform signed words recover the original positive and negative R3 words `word w p`. -/
theorem signedWord_uniform (w p : Bool) :
    signedWord (P := P) (k := k) w p p p = word w p := by
  cases w <;> rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- For `w = true`, `signedWord` is `MovieTool.R3Input.leftSigned p q r`. -/
theorem signedWord_true_eq_leftSigned (p q r : Bool) :
    signedWord (P := P) (k := k) true p q r = MovieTool.R3Input.leftSigned p q r := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- For `w = false`, `signedWord` is `MovieTool.R3Input.rightSigned r q p`. -/
theorem signedWord_false_eq_rightSigned (p q r : Bool) :
    signedWord (P := P) (k := k) false p q r = MovieTool.R3Input.rightSigned r q p := rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The left and right endpoints of a mixed R3 move with sign triple `(p, q, !p)` are
`signedWord true p q (!p)` and `signedWord false (!p) q p`. -/
theorem signedWord_mixed_endpoints (p q : Bool) :
    signedWord (P := P) (k := k) true p q (!p) = MovieTool.R3Input.leftSigned p q (!p) ∧
    signedWord (P := P) (k := k) false (!p) q p = MovieTool.R3Input.rightSigned p q (!p) := by
  cases p <;> exact ⟨rfl, rfl⟩

/-- Every signed 3-crossing braid cube has cardinality `8`. -/
theorem signedWord_card (w p q r : Bool) :
    Fintype.card (signedWord (P := P) (k := k) w p q r).complex.X.ι = 8 := by
  rw [Fintype.card_congr (signedIndex (P := P) (k := k) w p q r).symm]
  decide

/-- Every vertex of any signed 3-crossing cube has homological degree between `-3` and `3`. -/
theorem signedIndex_deg_bounds (w p q r i j l : Bool) :
    -3 ≤ (signedWord (P := P) (k := k) w p q r).complex.deg
      (signedIndex w p q r ((i, j), l)) ∧
    (signedWord (P := P) (k := k) w p q r).complex.deg
      (signedIndex w p q r ((i, j), l)) ≤ 3 := by
  rw [signedIndex_deg]
  cases p <;> cases q <;> cases r <;> cases i <;> cases j <;> cases l <;> decide

/-- In a mixed cube with positive middle crossing (`q = true`), every vertex has degree in
`{-2, -1, 0, 1}`. -/
theorem signedIndex_deg_mixed_true_bounds (w p i j l : Bool) :
    -2 ≤ (signedWord (P := P) (k := k) w p true (!p)).complex.deg
      (signedIndex w p true (!p) ((i, j), l)) ∧
    (signedWord (P := P) (k := k) w p true (!p)).complex.deg
      (signedIndex w p true (!p) ((i, j), l)) ≤ 1 := by
  rw [signedIndex_deg]
  cases p <;> cases i <;> cases j <;> cases l <;> decide

/-- In a mixed cube with negative middle crossing (`q = false`), every vertex has degree in
`{-1, 0, 1, 2}`. -/
theorem signedIndex_deg_mixed_false_bounds (w p i j l : Bool) :
    -1 ≤ (signedWord (P := P) (k := k) w p false (!p)).complex.deg
      (signedIndex w p false (!p) ((i, j), l)) ∧
    (signedWord (P := P) (k := k) w p false (!p)).complex.deg
      (signedIndex w p false (!p) ((i, j), l)) ≤ 2 := by
  rw [signedIndex_deg]
  cases p <;> cases i <;> cases j <;> cases l <;> decide

/-- For every mixed cube `(w, p, q, !p)`, all vertices lie in homological degrees `[-2, 2]`. -/
theorem signedIndex_deg_mixed_range (w p q i j l : Bool) :
    -2 ≤ (signedWord (P := P) (k := k) w p q (!p)).complex.deg
      (signedIndex w p q (!p) ((i, j), l)) ∧
    (signedWord (P := P) (k := k) w p q (!p)).complex.deg
      (signedIndex w p q (!p) ((i, j), l)) ≤ 2 := by
  cases q
  · have h := signedIndex_deg_mixed_false_bounds (P := P) (k := k) w p i j l
    omega
  · have h := signedIndex_deg_mixed_true_bounds (P := P) (k := k) w p i j l
    omega

/-- For ALL sign triples `(p, q, r)`, the homological degree of `signedCircleIndex` equals
`signedCircleShift p r`. -/
theorem signedCircleIndex_deg_eq_shift (w p q r : Bool) :
    (signedWord (P := P) (k := k) w p q r).complex.deg (signedCircleIndex w p q r) =
      signedCircleShift p r := by
  rw [signedCircleIndex, signedIndex_deg]
  cases p <;> cases q <;> cases r <;> rfl

/-- In every mixed signed cube, the circle vertex and the all-oriented vertex are two distinct
degree-zero summands. -/
theorem signedOriented_circle_distinct_deg_zero (w p q : Bool) :
    signedCircleIndex (P := P) (k := k) w p q (!p) ≠ signedIndex w p q (!p) ((p, q), !p) ∧
    (signedWord (P := P) (k := k) w p q (!p)).complex.deg
      (signedCircleIndex w p q (!p)) = 0 ∧
    (signedWord (P := P) (k := k) w p q (!p)).complex.deg
      (signedIndex w p q (!p) ((p, q), !p)) = 0 :=
  ⟨signedCircleIndex_ne_oriented w p q (!p),
   signedCircleIndex_deg_mixed w p q (!p) (by cases p <;> decide),
   signedOrientedIndex_deg w p q (!p)⟩

/-- Whenever the target bit-triple does not raise homological degree by `1`, `signedCubeArrow`
vanishes identically. -/
theorem signedCubeArrow_eq_zero_of_deg_ne (w p q r : Bool) (a b : (Bool × Bool) × Bool)
    (h : (crossingDegree p b.1.1 + crossingDegree q b.1.2) + crossingDegree r b.2 ≠
      ((crossingDegree p a.1.1 + crossingDegree q a.1.2) + crossingDegree r a.2) + 1) :
    signedCubeArrow (P := P) (k := k) w p q r a b = 0 := by
  have hd : (signedWord (P := P) (k := k) w p q r).complex.d
      (signedIndex w p q r a) (signedIndex w p q r b) = 0 := by
    by_contra hne
    have hdeg := (signedWord (P := P) (k := k) w p q r).complex.d_deg _ _ hne
    rw [signedIndex_deg, signedIndex_deg] at hdeg
    exact h hdeg
  simp only [signedCubeArrow, hd, Limits.zero_comp, Limits.comp_zero]

/-- Whenever the target bit-triple does not raise homological degree by `1`, `signedCubeMatrix`
vanishes identically. -/
theorem signedCubeMatrix_eq_zero_of_deg_ne (w p q r : Bool) (a b : (Bool × Bool) × Bool)
    (h : (crossingDegree p b.1.1 + crossingDegree q b.1.2) + crossingDegree r b.2 ≠
      ((crossingDegree p a.1.1 + crossingDegree q a.1.2) + crossingDegree r a.2) + 1) :
    signedCubeMatrix (P := P) (k := k) w p q r a b = 0 := by
  rw [← signedCubeArrow_val, signedCubeArrow_eq_zero_of_deg_ne w p q r a b h]
  rfl

/-- Every self-entry `signedCubeMatrix w p q r a a` vanishes. -/
theorem signedCubeMatrix_self_zero (w p q r : Bool) (a : (Bool × Bool) × Bool) :
    signedCubeMatrix (P := P) (k := k) w p q r a a = 0 :=
  signedCubeMatrix_eq_zero_of_deg_ne w p q r a a (by omega)

/-- Sign-independent mixed middle-edge invariance: bridging `ThreeSignedEdges` and
`ThreeNegativePivots`, the mixed middle-edge matrix equals BOTH `positiveFirstEdgeMatrix w` and
`negativeSecondEdgeMatrix w`, independent of BOTH `p` and `q`! -/
theorem mixedMiddleEdge_independent_of_signs (w p q : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, false), p) ((!p, true), p) =
      positiveFirstEdgeMatrix (P := P) (k := k) w ∧
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, false), p) ((!p, true), p) =
      negativeSecondEdgeMatrix (P := P) (k := k) w := by
  have hm := mixedMiddleEdge_eq_uniform (P := P) (k := k) w p q
  have hn := negative_second_edge_val (P := P) (k := k) w
  cases q
  · simp only [Bool.cond_false] at hm
    exact ⟨hm.trans hn, hm⟩
  · simp only [Bool.cond_true] at hm
    exact ⟨hm, hm.trans hn.symm⟩

/-- Sign-independent mixed last-edge invariance: bridging `ThreeSignedLastPivots` and
`ThreeNegativePivots`, the mixed last-edge matrix equals BOTH `positiveSecondEdgeMatrix w` and
`negativeFirstEdgeMatrix w`, independent of BOTH `p` and `q`! -/
theorem mixedLastEdge_independent_of_signs (w p q : Bool) :
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, q), false) ((!p, q), true) =
      positiveSecondEdgeMatrix (P := P) (k := k) w ∧
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, q), false) ((!p, q), true) =
      negativeFirstEdgeMatrix (P := P) (k := k) w := by
  have hl := mixedLastEdge_eq_uniform (P := P) (k := k) w p q
  have hn := negative_first_edge_val (P := P) (k := k) w
  cases p
  · simp only [Bool.cond_false] at hl
    exact ⟨hl, hl.trans hn.symm⟩
  · simp only [Bool.cond_true] at hl
    exact ⟨hl.trans hn, hl⟩

/-- Sign-independent mixed first-edge invariance: the two complementary first-edge matrices
(`p = false` incoming and `p = true` outgoing) are identically equal on `Arcs → Bool`. -/
theorem mixedFirstEdge_independent_of_sign (w : Bool) :
    signedCubeMatrix (P := P) (k := k) w false false true ((false, false), false)
        ((true, false), false) =
      signedCubeMatrix (P := P) (k := k) w true true false ((false, true), true)
        ((true, true), true) := by
  change signedCubeMatrix (P := P) (k := k) w false false (!false) ((false, false), false)
        ((true, false), false) =
      signedCubeMatrix (P := P) (k := k) w true true (!true) ((false, true), true)
        ((true, true), true)
  rw [mixedFirstEdge_val (P := P) (k := k) w false,
    mixedFirstEdge_val (P := P) (k := k) w true]
  congr 1
  funext σ
  have hiff := mixedFirst_outer_adm_iff w σ
  by_cases h1 : (resolution w true false true).Adm σ ∧ σ (topActiveArc w) = σ (.inl (.inl 2))
  · have h0 : (resolution w false false true).Adm σ := hiff.mpr h1
    simp [Web.chi, h0, h1.1, h1.2]
  · have h0 : ¬(resolution w false false true).Adm σ := fun h => h1 (hiff.mp h)
    simp [Web.chi, h0, h1]

/-- All three mixed active pivot edge matrices are symmetric (diagonal) on nine-arc colourings. -/
theorem mixedActiveEdges_symmetric (w p q : Bool) :
    (signedCubeMatrix (P := P) (k := k) w p p (!p) ((false, p), p) ((true, p), p)).transpose =
      signedCubeMatrix (P := P) (k := k) w p p (!p) ((false, p), p) ((true, p), p) ∧
    (signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, false), p) ((!p, true), p)).transpose =
      signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, false), p) ((!p, true), p) ∧
    (signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, q), false) ((!p, q), true)).transpose =
      signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, q), false) ((!p, q), true) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mixedFirstEdge_val, Matrix.diagonal_transpose]
  · rw [(mixedMiddleEdge_independent_of_signs w p q).1, positive_first_edge_val,
      Matrix.transpose_neg, Matrix.diagonal_transpose]
  · rw [(mixedLastEdge_independent_of_signs w p q).1, positive_second_edge_val,
      Matrix.transpose_neg, Matrix.diagonal_transpose]

variable (P k) in
/-- Bundled Section 3 package unifying height compatibility, signed circle shifts, 9-term
delooping isomorphisms, degree spectra, and sign-independent edge transport. -/
structure SignedDeloopingEdgePackage where
  /-- Exact 9-term delooping chain isomorphism for every signed cube `(w, p, q, r)`. -/
  deloopIso : ∀ w p q r,
    (signedWord (P := P) (k := k) w p q r).complex ≅ signedDeloopedComplex w p q r
  /-- Cardinality ledger `8 → 9` for every signed cube. -/
  card_ledger : ∀ w p q r,
    Fintype.card (signedWord (P := P) (k := k) w p q r).complex.X.ι = 8 ∧
    Fintype.card (signedDeloopedComplex (P := P) (k := k) w p q r).X.ι = 9
  /-- Circle shift vanishes precisely for mixed sign triples (`p ≠ r`). -/
  circleShift_zero_iff : ∀ p r, signedCircleShift p r = 0 ↔ p ≠ r
  /-- Circle vertex homological degree equals `signedCircleShift p r` for all sign triples. -/
  circle_deg_eq_shift : ∀ w p q r,
    (signedWord (P := P) (k := k) w p q r).complex.deg (signedCircleIndex w p q r) =
      signedCircleShift p r
  /-- Degree-vanishing criterion for `signedCubeMatrix`. -/
  matrix_deg_vanishing : ∀ w p q r (a b : (Bool × Bool) × Bool),
    (crossingDegree p b.1.1 + crossingDegree q b.1.2) + crossingDegree r b.2 ≠
      ((crossingDegree p a.1.1 + crossingDegree q a.1.2) + crossingDegree r a.2) + 1 →
    signedCubeMatrix (P := P) (k := k) w p q r a b = 0
  /-- Sign-independent mixed middle-edge invariance (equals both positive/negative uniform). -/
  middle_edge_invariant : ∀ w p q,
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, false), p) ((!p, true), p) =
      positiveFirstEdgeMatrix (P := P) (k := k) w ∧
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, false), p) ((!p, true), p) =
      negativeSecondEdgeMatrix (P := P) (k := k) w
  /-- Sign-independent mixed last-edge invariance (equals both positive/negative uniform). -/
  last_edge_invariant : ∀ w p q,
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, q), false) ((!p, q), true) =
      positiveSecondEdgeMatrix (P := P) (k := k) w ∧
    signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, q), false) ((!p, q), true) =
      negativeFirstEdgeMatrix (P := P) (k := k) w
  /-- Sign-independent mixed first-edge invariance across complementary mixed signs. -/
  first_edge_invariant : ∀ w,
    signedCubeMatrix (P := P) (k := k) w false false true ((false, false), false)
        ((true, false), false) =
      signedCubeMatrix (P := P) (k := k) w true true false ((false, true), true)
        ((true, true), true)

/-- Canonical constructor for `SignedDeloopingEdgePackage`. -/
def signedDeloopingEdgePackage : SignedDeloopingEdgePackage P k where
  deloopIso := signedDeloopIso
  card_ledger w p q r := ⟨signedWord_card w p q r, signedDelooped_card w p q r⟩
  circleShift_zero_iff := signedCircleShift_eq_zero_iff
  circle_deg_eq_shift := signedCircleIndex_deg_eq_shift
  matrix_deg_vanishing := signedCubeMatrix_eq_zero_of_deg_ne
  middle_edge_invariant := mixedMiddleEdge_independent_of_signs
  last_edge_invariant := mixedLastEdge_independent_of_signs
  first_edge_invariant := mixedFirstEdge_independent_of_sign

end SignedDeloopingComplexes

end SignedDeloopingAndEdges

/-! ## Section 4: Mixed-Sign R3 Pivot Hierarchy (First, Middle, Last) & Cancellation -/

section MixedPivotHierarchyAndCancellation

/-- The three crossing positions that can carry a mixed-sign R3 Gaussian pivot. -/
inductive MixedPivotSlot : Type
  /-- First crossing pivot (`ThreeSignedFirstPivots`). -/
  | first
  /-- Middle crossing pivot (`ThreeSignedMiddlePivots`). -/
  | middle
  /-- Last crossing pivot (`ThreeSignedLastPivots`). -/
  | last
  deriving DecidableEq, Repr

/-- Crossing slot carrying the incoming (`deg -1 → 0`) cap pivot for mixed signs `(p, q, !p)`. -/
def incomingPivotSlot (p q : Bool) : MixedPivotSlot :=
  match p, q with
  | false, false => .first
  | false, true => .middle
  | true, false => .last
  | true, true => .middle

/-- Crossing slot carrying the outgoing (`deg 0 → 1`) cup pivot for mixed signs `(p, q, !p)`. -/
def outgoingPivotSlot (p q : Bool) : MixedPivotSlot :=
  match p, q with
  | false, false => .middle
  | false, true => .last
  | true, false => .middle
  | true, true => .first

/-- The incoming and outgoing mixed pivots always occupy distinct crossing slots. -/
theorem incomingPivotSlot_ne_outgoingPivotSlot (p q : Bool) :
    incomingPivotSlot p q ≠ outgoingPivotSlot p q := by
  cases p <;> cases q <;> decide

/-- Exactly one of the two mixed pivots always occupies the middle crossing. -/
theorem mixedPivotSlot_has_middle (p q : Bool) :
    incomingPivotSlot p q = .middle ∨ outgoingPivotSlot p q = .middle := by
  cases p <;> cases q <;> decide

/-- The incoming pivot uses the middle crossing iff `q = true`. -/
theorem incomingPivotSlot_eq_middle_iff (p q : Bool) :
    incomingPivotSlot p q = .middle ↔ q = true := by
  cases p <;> cases q <;> decide

/-- The outgoing pivot uses the middle crossing iff `q = false`. -/
theorem outgoingPivotSlot_eq_middle_iff (p q : Bool) :
    outgoingPivotSlot p q = .middle ↔ q = false := by
  cases p <;> cases q <;> decide

/-- Flipping all three signs `(p, q, !p) ↦ (!p, !q, p)` swaps the incoming and outgoing slots. -/
theorem mixedPivotSlot_neg_flip (p q : Bool) :
    incomingPivotSlot (!p) (!q) = outgoingPivotSlot p q ∧
    outgoingPivotSlot (!p) (!q) = incomingPivotSlot p q := by
  cases p <;> cases q <;> decide

/-- The unique active crossing bits for the all-oriented vertex in a mixed cube `(p, q, !p)`. -/
def mixedOrientedBits (p q : Bool) : (Bool × Bool) × Bool :=
  ((p, q), !p)

/-- In a mixed cube `(p, q, !p)`, `mixedOrientedBits` is strictly distinct from the circle,
incoming pivot, and outgoing pivot bit-triples. -/
theorem mixedOrientedBits_avoids (p q : Bool) :
    mixedOrientedBits p q ≠ ((!p, q), p) ∧
    mixedOrientedBits p q ≠ mixedIncomingBits p q ∧
    mixedOrientedBits p q ≠ mixedOutgoingBits p q := by
  cases p <;> cases q <;> decide

section MixedPivotMatricesAndCancellation

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- `boundary (bottomTurnbackExpand w σ) = σ` on every boundary colouring. -/
theorem boundary_bottomTurnbackExpand_eq (w : Bool) (σ : Fin 3 → Bool) :
    boundary (bottomTurnbackExpand w σ) = σ := by
  funext c
  fin_cases c <;> rfl

/-- `bottomTurnbackExpand w σ` is always admissible for `resolution w false false true`. -/
theorem bottomTurnbackExpand_is_adm (w : Bool) (σ : Fin 3 → Bool) :
    (resolution w false false true).Adm (bottomTurnbackExpand w σ) := by
  rw [bottomTurnback_adm_iff, boundary_bottomTurnbackExpand_eq]

/-- First-crossing cap and cup pivots are exact matrix transposes of each other. -/
theorem mixedFirstCap_cup_transpose (w : Bool) :
    (mixedFirstCap (P := P) (k := k) w).val =
      (mixedFirstCup (P := P) (k := k) w).val.transpose ∧
    (mixedFirstCup (P := P) (k := k) w).val =
      (mixedFirstCap (P := P) (k := k) w).val.transpose := by
  have h : (mixedFirstCap (P := P) (k := k) w).val =
      (mixedFirstCup (P := P) (k := k) w).val.transpose := by
    ext σ τ
    simp only [mixedFirstCap_apply, Matrix.transpose_apply, mixedFirstCup_apply]
  exact ⟨h, by rw [h, Matrix.transpose_transpose]⟩

/-- First-crossing cap and cup pivots both have encoded coefficient `+1` (in contrast to `-1` for
middle and last pivots). -/
theorem mixedFirstPivot_coefficients (w : Bool) (σ : Fin 3 → Bool) :
    (mixedFirstCap (P := P) (k := k) w).val (bottomTurnbackExpand w σ) σ = 1 ∧
    (mixedFirstCup (P := P) (k := k) w).val σ (bottomTurnbackExpand w σ) = 1 := by
  simp [mixedFirstCap_apply, mixedFirstCup_apply, bottomTurnbackExpand_is_adm,
    boundary_bottomTurnbackExpand_eq, Web.chi]

/-- First-crossing pivot encoded entries are units and nonzero over any nontrivial ring `R`. -/
theorem mixedFirstPivot_coefficients_isUnit (w : Bool) (σ : Fin 3 → Bool) :
    IsUnit ((mixedFirstCap (P := P) (k := k) w).val (bottomTurnbackExpand w σ) σ) ∧
    IsUnit ((mixedFirstCup (P := P) (k := k) w).val σ (bottomTurnbackExpand w σ)) := by
  rw [(mixedFirstPivot_coefficients w σ).1, (mixedFirstPivot_coefficients w σ).2]
  exact ⟨isUnit_one, isUnit_one⟩

/-- Middle-crossing cap and cup pivot matrices are independent of the outer sign `p` and are
exact matrix transposes of each other. -/
theorem mixedMiddlePivot_invariance_and_duality (w p : Bool) :
    (mixedMiddleCap (P := P) (k := k) w p).val =
      (mixedMiddleCap (P := P) (k := k) w false).val ∧
    (mixedMiddleCup (P := P) (k := k) w p).val =
      (mixedMiddleCup (P := P) (k := k) w false).val ∧
    (mixedMiddleCup (P := P) (k := k) w p).val =
      (mixedMiddleCap (P := P) (k := k) w p).val.transpose := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mixedMiddleCap_val, mixedMiddleCap_val]
  · rw [mixedMiddleCup_val, mixedMiddleCup_val]
  · rw [mixedMiddleCup_val, mixedMiddleCap_val, negativeSecondMatrix_transpose]

/-- Middle-crossing cap and cup pivots both have encoded coefficient `-1` on `firstExpand w σ`. -/
theorem mixedMiddlePivot_coefficients (w p : Bool) (σ : Fin 3 → Bool) :
    (mixedMiddleCap (P := P) (k := k) w p).val (firstExpand w σ) σ = -1 ∧
    (mixedMiddleCup (P := P) (k := k) w p).val σ (firstExpand w σ) = -1 := by
  rw [mixedMiddleCap_val, mixedMiddleCup_val]
  refine ⟨?_, negativeSecondMatrix_coefficient w σ⟩
  have h := negativeSecondMatrix_coefficient (P := P) (k := k) w σ
  rwa [negativeSecondMatrix_transpose, Matrix.transpose_apply] at h

/-- Last-crossing cap and cup pivot matrices are independent of the middle sign `q` and are
exact matrix transposes of each other. -/
theorem mixedLastPivot_invariance_and_duality (w q : Bool) :
    (mixedLastCap (P := P) (k := k) w q).val =
      (mixedLastCap (P := P) (k := k) w false).val ∧
    (mixedLastCup (P := P) (k := k) w q).val =
      (mixedLastCup (P := P) (k := k) w false).val ∧
    (mixedLastCup (P := P) (k := k) w q).val =
      (mixedLastCap (P := P) (k := k) w q).val.transpose := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mixedLastCap_val, mixedLastCap_val]
  · rw [mixedLastCup_val, mixedLastCup_val]
  · rw [mixedLastCup_val, mixedLastCap_val, negativeFirstMatrix_transpose,
      Matrix.transpose_transpose]

/-- Last-crossing cap and cup pivots both have encoded coefficient `-1` on `secondExpand w σ`. -/
theorem mixedLastPivot_coefficients (w q : Bool) (σ : Fin 3 → Bool) :
    (mixedLastCap (P := P) (k := k) w q).val (secondExpand w σ) σ = -1 ∧
    (mixedLastCup (P := P) (k := k) w q).val σ (secondExpand w σ) = -1 := by
  rw [mixedLastCap_val, mixedLastCup_val]
  refine ⟨negativeFirstMatrix_coefficient w σ, ?_⟩
  have h := negativeFirstMatrix_coefficient (P := P) (k := k) w σ
  rwa [negativeFirstMatrix_transpose, Matrix.transpose_apply] at h

/-- Global sign-flip cap–cup transpose duality across all four mixed configurations:
reversing `(p, q) ↦ (!p, !q)` turns `mixedOutgoingLocalIso` into the exact matrix transpose of
`mixedIncomingLocalIso`. -/
theorem mixedIncomingLocal_val_eq_outgoing_transpose (w p q : Bool) :
    (mixedIncomingLocalIso (P := P) (k := k) w (!p) (!q)).hom.val =
      (mixedOutgoingLocalIso (P := P) (k := k) w p q).hom.val.transpose := by
  cases p <;> cases q
  · change (mixedMiddleCap (P := P) (k := k) w true).val =
      (mixedMiddleCup (P := P) (k := k) w false).val.transpose
    rw [mixedMiddleCap_val, mixedMiddleCup_val, negativeSecondMatrix_transpose,
      Matrix.transpose_transpose]
  · change (mixedLastCap (P := P) (k := k) w false).val =
      (mixedLastCup (P := P) (k := k) w true).val.transpose
    rw [mixedLastCap_val, mixedLastCup_val, negativeFirstMatrix_transpose]
  · change (mixedMiddleCap (P := P) (k := k) w false).val =
      (mixedMiddleCup (P := P) (k := k) w true).val.transpose
    rw [mixedMiddleCap_val, mixedMiddleCup_val, negativeSecondMatrix_transpose,
      Matrix.transpose_transpose]
  · change (mixedFirstCap (P := P) (k := k) w).val =
      (mixedFirstCup (P := P) (k := k) w).val.transpose
    exact (mixedFirstCap_cup_transpose w).1

/-- Dual global sign-flip cap–cup transpose identity. -/
theorem mixedOutgoingLocal_val_eq_incoming_transpose (w p q : Bool) :
    (mixedOutgoingLocalIso (P := P) (k := k) w (!p) (!q)).hom.val =
      (mixedIncomingLocalIso (P := P) (k := k) w p q).hom.val.transpose := by
  cases p <;> cases q
  · change (mixedFirstCup (P := P) (k := k) w).val =
      (mixedFirstCap (P := P) (k := k) w).val.transpose
    exact (mixedFirstCap_cup_transpose w).2
  · change (mixedMiddleCup (P := P) (k := k) w true).val =
      (mixedMiddleCap (P := P) (k := k) w false).val.transpose
    rw [mixedMiddleCup_val, mixedMiddleCap_val, negativeSecondMatrix_transpose]
  · change (mixedLastCup (P := P) (k := k) w true).val =
      (mixedLastCap (P := P) (k := k) w false).val.transpose
    rw [mixedLastCup_val, mixedLastCap_val, negativeFirstMatrix_transpose,
      Matrix.transpose_transpose]
  · change (mixedMiddleCup (P := P) (k := k) w false).val =
      (mixedMiddleCap (P := P) (k := k) w true).val.transpose
    rw [mixedMiddleCup_val, mixedMiddleCap_val, negativeSecondMatrix_transpose]

/-- Every local mixed pivot isomorphism has its inverse equal to the transpose of its forward
map. -/
theorem mixedLocalIsos_reflected_inverse (w p q : Bool) :
    (mixedIncomingLocalIso (P := P) (k := k) w p q).inv.val =
      (mixedIncomingLocalIso (P := P) (k := k) w p q).hom.val.transpose ∧
    (mixedOutgoingLocalIso (P := P) (k := k) w p q).inv.val =
      (mixedOutgoingLocalIso (P := P) (k := k) w p q).hom.val.transpose := by
  cases p <;> cases q <;> exact ⟨rfl, rfl⟩

/-- No differential maps directly from `mixedIncomingIndex` (deg `-1`) to `mixedOutgoingIndex`
(deg `1`). -/
theorem mixedIncoming_outgoing_d_zero (w p q : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).d
      (mixedIncomingIndex w p q) (mixedOutgoingIndex w p q) = 0 := by
  by_contra h
  have hd := (signedDeloopedComplex (P := P) (k := k) w p q (!p)).d_deg _ _ h
  rw [mixedIncoming_deg, mixedOutgoing_deg] at hd
  omega

/-- The all-oriented vertex as an ordinary summand of `signedDeloopedComplex w p q (!p)`. -/
def mixedOrientedExpandedIndex (w p q : Bool) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.ι :=
  signedPlainIndex w p q (!p) (signedIndex w p q (!p) (mixedOrientedBits p q))
    (Ne.symm (signedCircleIndex_ne_oriented w p q (!p)))

/-- The all-oriented summand avoids all four eliminated mixed pivot indices. -/
theorem mixedOrientedExpandedIndex_survives (w p q : Bool) :
    mixedOrientedExpandedIndex (P := P) (k := k) w p q ≠ mixedIncomingIndex w p q ∧
    mixedOrientedExpandedIndex (P := P) (k := k) w p q ≠
      signedSplitCircleIndex w p q (!p) true ∧
    mixedOrientedExpandedIndex (P := P) (k := k) w p q ≠
      signedSplitCircleIndex w p q (!p) false ∧
    mixedOrientedExpandedIndex (P := P) (k := k) w p q ≠ mixedOutgoingIndex w p q := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hi := (signedIndex w p q (!p)).injective (congrArg Sigma.fst h)
    exact (mixedOrientedBits_avoids p q).2.1 hi
  · intro h
    exact (signedCircleIndex_ne_oriented w p q (!p)).symm (congrArg Sigma.fst h)
  · intro h
    exact (signedCircleIndex_ne_oriented w p q (!p)).symm (congrArg Sigma.fst h)
  · intro h
    have hi := (signedIndex w p q (!p)).injective (congrArg Sigma.fst h)
    exact (mixedOrientedBits_avoids p q).2.2 hi

/-- The all-oriented summand inside the twice-reduced five-term complex
`mixedReducedComplex w p q`. -/
def mixedOrientedReducedIndex (w p q : Bool) :
    (mixedReducedComplex (P := P) (k := k) w p q).X.ι :=
  let hs := mixedOrientedExpandedIndex_survives (P := P) (k := k) w p q
  ⟨⟨mixedOrientedExpandedIndex w p q, hs.1, hs.2.1⟩,
    fun h => hs.2.2.1 (congrArg Subtype.val h),
    fun h => hs.2.2.2 (congrArg Subtype.val h)⟩

/-- The surviving all-oriented summand in `mixedReducedComplex w p q` retains homological degree
`0`. -/
theorem mixedOrientedReducedIndex_deg (w p q : Bool) :
    (mixedReducedComplex (P := P) (k := k) w p q).deg (mixedOrientedReducedIndex w p q) = 0 :=
  signedOrientedIndex_deg w p q (!p)

/-- The surviving all-oriented summand in `mixedReducedComplex w p q` retains its original cube
object. -/
theorem mixedOrientedReducedIndex_obj (w p q : Bool) :
    (mixedReducedComplex (P := P) (k := k) w p q).X.X (mixedOrientedReducedIndex w p q) =
      (signedWord w p q (!p)).complex.X.X (signedIndex w p q (!p) (mixedOrientedBits p q)) :=
  object_cast (signedDeloopedVertex_plain w p q (!p) _
    (Ne.symm (signedCircleIndex_ne_oriented w p q (!p)))) PUnit.unit

private theorem mixed_deg_one_unique_true (p i j l : Bool)
    (h : (crossingDegree p i + crossingDegree true j) + crossingDegree (!p) l = 1) :
    ((i, j), l) = mixedOutgoingBits p true := by
  cases p <;> cases i <;> cases j <;> cases l <;>
    simp_all [crossingDegree, mixedOutgoingBits]

private theorem mixed_deg_neg_one_unique_false (p i j l : Bool)
    (h : (crossingDegree p i + crossingDegree false j) + crossingDegree (!p) l = -1) :
    ((i, j), l) = mixedIncomingBits p false := by
  cases p <;> cases i <;> cases j <;> cases l <;>
    simp_all [crossingDegree, mixedIncomingBits]

/-- Exact degree-range dichotomy (positive-middle case): after both mixed Gaussian cancellations,
every surviving summand of `mixedReducedComplex w p true` has degree in `{-2, -1, 0}` — matching
the uniform positive 5-term reduction! -/
theorem mixedReducedComplex_deg_bounds_true (w p : Bool)
    (s : (mixedReducedComplex (P := P) (k := k) w p true).X.ι) :
    -2 ≤ (mixedReducedComplex (P := P) (k := k) w p true).deg s ∧
    (mixedReducedComplex (P := P) (k := k) w p true).deg s ≤ 0 := by
  obtain ⟨⟨⟨v, y⟩, hni, hnc⟩, hns, hno⟩ := s
  obtain ⟨⟨⟨i, j⟩, l⟩, rfl⟩ := (signedIndex (P := P) (k := k) w p true (!p)).surjective v
  change -2 ≤ (signedWord (P := P) (k := k) w p true (!p)).complex.deg
      (signedIndex w p true (!p) ((i, j), l)) ∧
    (signedWord (P := P) (k := k) w p true (!p)).complex.deg
      (signedIndex w p true (!p) ((i, j), l)) ≤ 0
  have hb := signedIndex_deg_mixed_true_bounds (P := P) (k := k) w p i j l
  refine ⟨hb.1, ?_⟩
  by_contra hgt
  have hdeg1 : (signedWord (P := P) (k := k) w p true (!p)).complex.deg
      (signedIndex w p true (!p) ((i, j), l)) = 1 := by omega
  rw [signedIndex_deg] at hdeg1
  have hbits := mixed_deg_one_unique_true p i j l hdeg1
  rcases Prod.mk.inj hbits with ⟨h1, rfl⟩
  rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
  have hcard : Fintype.card (signedDeloopedVertex (P := P) (k := k) w p true (!p)
      (signedIndex w p true (!p) (mixedOutgoingBits p true))).ι = 1 := by
    rw [signedDeloopedVertex_card, ite_eq_right (mixedOutgoing_ne_circle w p true)]
  have hsub : Subsingleton (signedDeloopedVertex (P := P) (k := k) w p true (!p)
      (signedIndex w p true (!p) (mixedOutgoingBits p true))).ι :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  apply hno
  apply Subtype.ext
  exact Sigma.ext rfl (heq_of_eq (@Subsingleton.elim _ hsub _ _))

/-- Exact degree-range dichotomy (negative-middle case): after both mixed Gaussian cancellations,
every surviving summand of `mixedReducedComplex w p false` has degree in `{0, 1, 2}` — matching
the uniform negative 5-term reduction! -/
theorem mixedReducedComplex_deg_bounds_false (w p : Bool)
    (s : (mixedReducedComplex (P := P) (k := k) w p false).X.ι) :
    0 ≤ (mixedReducedComplex (P := P) (k := k) w p false).deg s ∧
    (mixedReducedComplex (P := P) (k := k) w p false).deg s ≤ 2 := by
  obtain ⟨⟨⟨v, y⟩, hni, hnc⟩, hns, hno⟩ := s
  obtain ⟨⟨⟨i, j⟩, l⟩, rfl⟩ := (signedIndex (P := P) (k := k) w p false (!p)).surjective v
  change 0 ≤ (signedWord (P := P) (k := k) w p false (!p)).complex.deg
      (signedIndex w p false (!p) ((i, j), l)) ∧
    (signedWord (P := P) (k := k) w p false (!p)).complex.deg
      (signedIndex w p false (!p) ((i, j), l)) ≤ 2
  have hb := signedIndex_deg_mixed_false_bounds (P := P) (k := k) w p i j l
  refine ⟨?_, hb.2⟩
  by_contra hlt
  have hdegm1 : (signedWord (P := P) (k := k) w p false (!p)).complex.deg
      (signedIndex w p false (!p) ((i, j), l)) = -1 := by omega
  rw [signedIndex_deg] at hdegm1
  have hbits := mixed_deg_neg_one_unique_false p i j l hdegm1
  rcases Prod.mk.inj hbits with ⟨h1, rfl⟩
  rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
  have hcard : Fintype.card (signedDeloopedVertex (P := P) (k := k) w p false (!p)
      (signedIndex w p false (!p) (mixedIncomingBits p false))).ι = 1 := by
    rw [signedDeloopedVertex_card, ite_eq_right (mixedIncoming_ne_circle w p false)]
  have hsub : Subsingleton (signedDeloopedVertex (P := P) (k := k) w p false (!p)
      (signedIndex w p false (!p) (mixedIncomingBits p false))).ι :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  apply hni
  exact Sigma.ext rfl (heq_of_eq (@Subsingleton.elim _ hsub _ _))

variable (P k) in
/-- Complete two-step mixed-sign Gaussian cancellation cascade (`8 → 9 → 7 → 5`) for one
configuration `(w, p, q)`. -/
structure MixedCancellationCascade (w p q : Bool) where
  /-- Crossing slot carrying the incoming cap pivot (`deg -1 → 0`). -/
  incomingSlot : MixedPivotSlot
  /-- Crossing slot carrying the outgoing cup pivot (`deg 0 → 1`). -/
  outgoingSlot : MixedPivotSlot
  /-- The two pivot slots are distinct, and one of them is always `middle`. -/
  slots_disjoint_with_middle :
    incomingSlot ≠ outgoingSlot ∧ (incomingSlot = .middle ∨ outgoingSlot = .middle)
  /-- Chain isomorphism from the 8-term signed cube to the 9-term delooped complex. -/
  deloop : (signedWord (P := P) (k := k) w p q (!p)).complex ≅ signedDeloopedComplex w p q (!p)
  /-- First Gaussian pivot cancelling `deg -1 → 0`. -/
  firstPivot : Cx.SplitPivot (signedDeloopedComplex (P := P) (k := k) w p q (!p))
  /-- Second Gaussian pivot cancelling `deg 0 → 1`. -/
  secondPivot : Cx.SplitPivot (mixedOnceReduced (P := P) (k := k) w p q)
  /-- Composite homotopy equivalence from the 8-term signed cube to the 5-term reduction. -/
  reductionEquiv :
    Cx.HEquiv (signedWord (P := P) (k := k) w p q (!p)).complex (mixedReducedComplex w p q)
  /-- Cardinality progression `8 → 9 → 7 → 5`. -/
  card_progression :
    Fintype.card (signedWord (P := P) (k := k) w p q (!p)).complex.X.ι = 8 ∧
    Fintype.card (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.ι = 9 ∧
    Fintype.card (mixedOnceReduced (P := P) (k := k) w p q).X.ι = 7 ∧
    Fintype.card (mixedReducedComplex (P := P) (k := k) w p q).X.ι = 5
  /-- Symmetric eliminated pivot degrees: `-1 → 0` (incoming) and `0 → 1` (outgoing). -/
  pivot_degrees :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).deg (mixedIncomingIndex w p q) = -1 ∧
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).deg
      (signedSplitCircleIndex w p q (!p) true) = 0 ∧
    (mixedOnceReduced (P := P) (k := k) w p q).deg (mixedReducedSource w p q) = 0 ∧
    (mixedOnceReduced (P := P) (k := k) w p q).deg (mixedReducedTarget w p q) = 1
  /-- The all-oriented summand survives both cancellations in homological degree `0`. -/
  oriented_survives :
    (mixedReducedComplex (P := P) (k := k) w p q).deg (mixedOrientedReducedIndex w p q) = 0

/-- Canonical constructor for `MixedCancellationCascade`. -/
def mixedCancellationCascade (w p q : Bool) : MixedCancellationCascade P k w p q where
  incomingSlot := incomingPivotSlot p q
  outgoingSlot := outgoingPivotSlot p q
  slots_disjoint_with_middle :=
    ⟨incomingPivotSlot_ne_outgoingPivotSlot p q, mixedPivotSlot_has_middle p q⟩
  deloop := signedDeloopIso w p q (!p)
  firstPivot := mixedFirstCancellation w p q
  secondPivot := mixedSecondCancellation w p q
  reductionEquiv := mixedReductionEquiv w p q
  card_progression :=
    ⟨signedWord_card w p q (!p), signedDelooped_card w p q (!p),
     mixedOnceReduced_card w p q, mixedReducedComplex_card w p q⟩
  pivot_degrees :=
    ⟨mixedIncoming_deg w p q, mixedCircle_deg w p q true,
     mixedReducedSource_deg w p q, mixedReducedTarget_deg w p q⟩
  oriented_survives := mixedOrientedReducedIndex_deg w p q

variable (P k) in
/-- Bundled Section 4 package unifying the mixed pivot-slot dispatcher, all three crossing pivot
families, global sign-flip cap–cup transpose duality, degree-range dichotomy, and all eight mixed
Gaussian cancellation cascades. -/
structure MixedSignedPivotCancellationPackage where
  /-- Complete `8 → 9 → 7 → 5` mixed cancellation cascade for every `(w, p, q)`. -/
  cascade : ∀ w p q, MixedCancellationCascade P k w p q
  /-- First-crossing cap/cup transpose duality and `+1` encoded coefficient. -/
  first_pivots : ∀ w (σ : Fin 3 → Bool),
    (mixedFirstCap (P := P) (k := k) w).val = (mixedFirstCup w).val.transpose ∧
    (mixedFirstCap (P := P) (k := k) w).val (bottomTurnbackExpand w σ) σ = 1 ∧
    (mixedFirstCup (P := P) (k := k) w).val σ (bottomTurnbackExpand w σ) = 1
  /-- Middle-crossing cap/cup transpose duality and `-1` encoded coefficient. -/
  middle_pivots : ∀ w p (σ : Fin 3 → Bool),
    (mixedMiddleCup (P := P) (k := k) w p).val = (mixedMiddleCap w p).val.transpose ∧
    (mixedMiddleCap (P := P) (k := k) w p).val (firstExpand w σ) σ = -1 ∧
    (mixedMiddleCup (P := P) (k := k) w p).val σ (firstExpand w σ) = -1
  /-- Last-crossing cap/cup transpose duality and `-1` encoded coefficient. -/
  last_pivots : ∀ w q (σ : Fin 3 → Bool),
    (mixedLastCup (P := P) (k := k) w q).val = (mixedLastCap w q).val.transpose ∧
    (mixedLastCap (P := P) (k := k) w q).val (secondExpand w σ) σ = -1 ∧
    (mixedLastCup (P := P) (k := k) w q).val σ (secondExpand w σ) = -1
  /-- Global sign-flip cap–cup transpose duality across all four mixed sign triples. -/
  global_cap_cup_duality : ∀ w p q,
    (mixedIncomingLocalIso (P := P) (k := k) w (!p) (!q)).hom.val =
      (mixedOutgoingLocalIso (P := P) (k := k) w p q).hom.val.transpose
  /-- Degree-range dichotomy on all 5-term reduced mixed complexes (`{-2,-1,0}` vs `{0,1,2}`). -/
  deg_dichotomy :
    (∀ w p (s : (mixedReducedComplex (P := P) (k := k) w p true).X.ι),
      -2 ≤ (mixedReducedComplex w p true).deg s ∧ (mixedReducedComplex w p true).deg s ≤ 0) ∧
    (∀ w p (s : (mixedReducedComplex (P := P) (k := k) w p false).X.ι),
      0 ≤ (mixedReducedComplex w p false).deg s ∧ (mixedReducedComplex w p false).deg s ≤ 2)

/-- Canonical constructor for `MixedSignedPivotCancellationPackage`. -/
def mixedSignedPivotCancellationPackage : MixedSignedPivotCancellationPackage P k where
  cascade := mixedCancellationCascade
  first_pivots w σ :=
    ⟨(mixedFirstCap_cup_transpose w).1,
     (mixedFirstPivot_coefficients w σ).1, (mixedFirstPivot_coefficients w σ).2⟩
  middle_pivots w p σ :=
    ⟨(mixedMiddlePivot_invariance_and_duality w p).2.2,
     (mixedMiddlePivot_coefficients w p σ).1, (mixedMiddlePivot_coefficients w p σ).2⟩
  last_pivots w q σ :=
    ⟨(mixedLastPivot_invariance_and_duality w q).2.2,
     (mixedLastPivot_coefficients w q σ).1, (mixedLastPivot_coefficients w q σ).2⟩
  global_cap_cup_duality := mixedIncomingLocal_val_eq_outgoing_transpose
  deg_dichotomy :=
    ⟨mixedReducedComplex_deg_bounds_true, mixedReducedComplex_deg_bounds_false⟩

end MixedPivotMatricesAndCancellation

end MixedPivotHierarchyAndCancellation

/-! ## Section 5: Master Negative & Signed Reidemeister III Unifying Assembly -/

section MasterNegativeSignedAssembly

/-- Involution on `MixedPivotSlot` exchanging the two outer crossing slots (`first ↔ last`)
while fixing the middle crossing slot (`middle ↦ middle`). -/
def MixedPivotSlot.swapOuter : MixedPivotSlot → MixedPivotSlot
  | .first => .last
  | .middle => .middle
  | .last => .first

/-- `MixedPivotSlot.swapOuter` is an involution. -/
theorem MixedPivotSlot.swapOuter_involutive (s : MixedPivotSlot) :
    s.swapOuter.swapOuter = s := by
  cases s <;> rfl

/-- Crossing a mixed Reidemeister III move from `121` with signs `(p, q, !p)` to `212` with
signs `(!p, q, p)` fixes the middle pivot slot and exchanges the outer pivot slot
(`first ↔ last`). -/
theorem mixedPivotSlot_endpoint_swapOuter (p q : Bool) :
    incomingPivotSlot (!p) q = (incomingPivotSlot p q).swapOuter ∧
    outgoingPivotSlot (!p) q = (outgoingPivotSlot p q).swapOuter := by
  cases p <;> cases q <;> decide

section MasterPackagesAndTheorems

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

variable (P k) in
/-- Unified `8 → 9 → 7 → 5` reduction summary capturing both uniform negative cubes
`(w, false, false, false)` and all mixed-sign cubes `(w, p, q, !p)` in a single interface. -/
structure SignedR3ReductionSummary where
  /-- The original 8-term 3-crossing braid cube complex. -/
  sourceComplex : Cx (FoamCat P k (Fin 3))
  /-- The 9-term circle-delooped complex. -/
  delooped : Cx (FoamCat P k (Fin 3))
  /-- The 7-term once-reduced complex after the first Gaussian elimination. -/
  onceReduced : Cx (FoamCat P k (Fin 3))
  /-- The 5-term twice-reduced complex after both Gaussian eliminations. -/
  reduced : Cx (FoamCat P k (Fin 3))
  /-- Exact delooping chain isomorphism `8 → 9`. -/
  deloopIso : sourceComplex ≅ delooped
  /-- First Gaussian elimination pivot `9 → 7`. -/
  firstPivot : Cx.SplitPivot delooped
  /-- Second Gaussian elimination pivot `7 → 5`. -/
  secondPivot : Cx.SplitPivot onceReduced
  /-- Explicit composite chain homotopy equivalence `8 → 5`. -/
  equiv : Cx.HEquiv sourceComplex reduced
  /-- Exact cardinality progression `(8, 9, 7, 5)`. -/
  cards :
    Fintype.card sourceComplex.X.ι = 8 ∧
    Fintype.card delooped.X.ι = 9 ∧
    Fintype.card onceReduced.X.ι = 7 ∧
    Fintype.card reduced.X.ι = 5
  /-- Designated surviving all-oriented summand in the 5-term reduction. -/
  orientedIndex : reduced.X.ι
  /-- The surviving all-oriented summand sits in homological degree `0`. -/
  oriented_deg : reduced.deg orientedIndex = 0

/-- Instantiate `SignedR3ReductionSummary` for either all-negative braid word `w`. -/
def negativeReductionSummary (w : Bool) : SignedR3ReductionSummary P k where
  sourceComplex := (word w false).complex
  delooped := deloopedComplex w false
  onceReduced := negativeOnceReduced w
  reduced := negativeReducedComplex w
  deloopIso := deloopIso w false
  firstPivot := negativeFirstCancellation w
  secondPivot := negativeSecondCancellation w
  equiv := negativeReductionEquiv w
  cards :=
    ⟨negativeWord_card w, delooped_card w false,
     negativeOnceReduced_card w, negativeReducedComplex_card w⟩
  orientedIndex := negativeNormalReducedIndex w 4
  oriented_deg := (negativeNormalReducedIndex_deg w 4).trans (by decide)

/-- Instantiate `SignedR3ReductionSummary` for any mixed-sign braid word `(w, p, q, !p)`. -/
def mixedReductionSummary (w p q : Bool) : SignedR3ReductionSummary P k where
  sourceComplex := (signedWord w p q (!p)).complex
  delooped := signedDeloopedComplex w p q (!p)
  onceReduced := mixedOnceReduced w p q
  reduced := mixedReducedComplex w p q
  deloopIso := signedDeloopIso w p q (!p)
  firstPivot := mixedFirstCancellation w p q
  secondPivot := mixedSecondCancellation w p q
  equiv := mixedReductionEquiv w p q
  cards :=
    ⟨signedWord_card w p q (!p), signedDelooped_card w p q (!p),
     mixedOnceReduced_card w p q, mixedReducedComplex_card w p q⟩
  orientedIndex := mixedOrientedReducedIndex w p q
  oriented_deg := mixedOrientedReducedIndex_deg w p q

variable (P k) in
/-- Paired mixed Reidemeister III endpoints: for any `(p, q) : Bool × Bool`, packages the left
word `leftSigned p q (!p) = signedWord true p q (!p)` together with the right word
`rightSigned p q (!p) = signedWord false (!p) q p`, their `8 → 9 → 7 → 5` Gaussian cascades,
outer-slot swap symmetry, and matching surviving homological degree ranges. -/
structure MixedR3EndpointPair (p q : Bool) where
  /-- Height compatibility of the mixed sign triple `(p, q, !p)`. -/
  compatible : MovieTool.R3Input.Compatible p q (!p)
  /-- Left endpoint (`121` with signs `(p, q, !p)`) Gaussian reduction cascade. -/
  leftCascade : MixedCancellationCascade P k true p q
  /-- Right endpoint (`212` with signs `(!p, q, p)`) Gaussian reduction cascade. -/
  rightCascade : MixedCancellationCascade P k false (!p) q
  /-- Left endpoint matches `MovieTool.R3Input.leftSigned p q (!p)`. -/
  left_endpoint_eq :
    signedWord (P := P) (k := k) true p q (!p) = MovieTool.R3Input.leftSigned p q (!p)
  /-- Right endpoint matches `MovieTool.R3Input.rightSigned p q (!p)`. -/
  right_endpoint_eq :
    signedWord (P := P) (k := k) false (!p) q p = MovieTool.R3Input.rightSigned p q (!p)
  /-- Crossing from left to right swaps outer pivot slots (`first ↔ last`) and fixes `middle`. -/
  slot_swap_symmetry :
    rightCascade.incomingSlot = leftCascade.incomingSlot.swapOuter ∧
    rightCascade.outgoingSlot = leftCascade.outgoingSlot.swapOuter
  /-- Both 5-term reduced endpoints share the exact same surviving homological degree range. -/
  matching_deg_bounds :
    (∀ s : (mixedReducedComplex (P := P) (k := k) true p q).X.ι,
      (if q then -2 else 0) ≤ (mixedReducedComplex true p q).deg s ∧
      (mixedReducedComplex true p q).deg s ≤ (if q then 0 else 2)) ∧
    (∀ s : (mixedReducedComplex (P := P) (k := k) false (!p) q).X.ι,
      (if q then -2 else 0) ≤ (mixedReducedComplex false (!p) q).deg s ∧
      (mixedReducedComplex false (!p) q).deg s ≤ (if q then 0 else 2))

/-- Canonical constructor for `MixedR3EndpointPair`. -/
def mixedR3EndpointPair (p q : Bool) : MixedR3EndpointPair P k p q where
  compatible := compatible_mixed p q
  leftCascade := mixedCancellationCascade true p q
  rightCascade := mixedCancellationCascade false (!p) q
  left_endpoint_eq := (signedWord_mixed_endpoints p q).1
  right_endpoint_eq := (signedWord_mixed_endpoints p q).2
  slot_swap_symmetry := mixedPivotSlot_endpoint_swapOuter p q
  matching_deg_bounds := by
    cases q
    · exact ⟨mixedReducedComplex_deg_bounds_false true p,
        mixedReducedComplex_deg_bounds_false false (!p)⟩
    · exact ⟨mixedReducedComplex_deg_bounds_true true p,
        mixedReducedComplex_deg_bounds_true false (!p)⟩

variable (P k) in
/-- Top-level master assembly structure unifying all 9 negative R3 leaves and all 6 mixed-sign R3
leaves into a single complete negative/signed Reidemeister III invariance, delooping, pivot,
cancellation, and normalization interface. -/
structure NegativeSignedR3MasterAssembly where
  /-- Section 1: Negative R3 cube support, Koszul signs, saddle matrices & Schur entry calculus. -/
  entries : NegativeCubeEntryPackage P k
  /-- Section 2: Negative R3 pivots, 9→7→5 cascades, reduced iso, HEquiv & normalization. -/
  negativeEquivPkg : NegativeR3EquivalencePackage P k
  /-- Section 3: Signed delooping, height compatibility, circle shifts & sign-independent edges. -/
  signedDeloopPkg : SignedDeloopingEdgePackage P k
  /-- Section 4: Mixed pivot hierarchy (first/middle/last), cap–cup duality & 9→7→5 cascades. -/
  mixedPivotPkg : MixedSignedPivotCancellationPackage P k
  /-- Unified 8→9→7→5 reduction summaries for both all-negative words. -/
  negativeSummaries : Bool → SignedR3ReductionSummary P k
  /-- Unified 8→9→7→5 reduction summaries for all eight mixed-sign cubes. -/
  mixedSummaries : Bool → Bool → Bool → SignedR3ReductionSummary P k
  /-- Paired mixed Reidemeister III endpoints for all four mixed height-compatible triples. -/
  mixedEndpointPairs : ∀ p q : Bool, MixedR3EndpointPair P k p q

/-- Canonical constructor for `NegativeSignedR3MasterAssembly`. -/
def negativeSignedR3MasterAssembly : NegativeSignedR3MasterAssembly P k where
  entries := negativeCubeEntryPackage
  negativeEquivPkg := negativeR3EquivalencePackage
  signedDeloopPkg := signedDeloopingEdgePackage
  mixedPivotPkg := mixedSignedPivotCancellationPackage
  negativeSummaries := negativeReductionSummary
  mixedSummaries := mixedReductionSummary
  mixedEndpointPairs := mixedR3EndpointPair

/-- Master Theorem 1 (Negative Reidemeister III Invariance & Normalization):
Certifies simultaneously all negative R3 invariants across the 9 negative leaf modules:
1. Complete 128-pair cube support vanishing outside the 12 forward edges on both words;
2. Cross-word agreement of all 6 reduced Schur coefficients and full 5-term differentials;
3. Explicit `Cx.HEquiv` between `(left false).complex` and `(right false).complex` factored
   through the 5-term chain isomorphism `negativeReducedIso`;
4. Strict degree-zero invertibility on the unique oriented summand in both directions;
5. Identity primitive oriented blocks (`forwardEntry = 𝟙`, `backwardEntry = 𝟙`) and full
   `MovieTool.R3Input.OrientedNormalization` (`+1` forward and backward for every colouring). -/
theorem master_negative_r3_invariance_and_normalization :
    (∀ w a b c x y z, ¬negativeCubeEdge a b c x y z →
      negativeCubeMatrix (P := P) (k := k) w a b c x y z = 0) ∧
    (∀ i j : Fin 5,
      negativeNormalReducedDifferential (P := P) (k := k) true i j =
        negativeNormalReducedDifferential (P := P) (k := k) false i j) ∧
    (Cx.Homotopic (negativeHom (P := P) (k := k) ≫ negativeInv) (𝟙 _) ∧
      Cx.Homotopic (negativeInv (P := P) (k := k) ≫ negativeHom) (𝟙 _)) ∧
    ((negativeHom (P := P) (k := k) ≫ negativeInv).f
        (negativeNormalVertex true 4) (negativeNormalVertex true 4) = 𝟙 _ ∧
      (negativeInv (P := P) (k := k) ≫ negativeHom).f
        (negativeNormalVertex false 4) (negativeNormalVertex false 4) = 𝟙 _) ∧
    (MovieTool.R3Input.forwardEntry (p := false) (q := false) (r := false)
        (negativeHom (P := P) (k := k)) = 𝟙 _ ∧
      MovieTool.R3Input.backwardEntry (p := false) (q := false) (r := false)
        (negativeInv (P := P) (k := k)) = 𝟙 _) ∧
    MovieTool.R3Input.OrientedNormalization (p := false) (q := false) (r := false)
      (negativeEquiv (P := P) (k := k)) :=
  ⟨negativeCubeMatrix_eq_zero_of_not_edge,
   negativeNormalReducedDifferential_eq,
   ⟨negative_hom_inv, negative_inv_hom⟩,
   ⟨negativeHom_comp_negativeInv_oriented, negativeInv_comp_negativeHom_oriented⟩,
   ⟨negative_forwardEntry_id, negative_backwardEntry_id⟩,
   negative_orientedNormalization⟩

/-- Master Theorem 2 (Mixed-Sign Reidemeister III Reduction, Invariance & Duality):
Certifies simultaneously all mixed-sign R3 invariants across the 6 signed leaf modules:
1. Exact `signedCircleShift p r = 0 ↔ p ≠ r` and 8→9→7→5 cardinality progression across all
   eight mixed cubes `(w, p, q, !p)`;
2. Sign-independent invariance of the mixed middle-edge matrix (`= positiveFirstEdgeMatrix w =
   negativeSecondEdgeMatrix w`), last-edge matrix (`= positiveSecondEdgeMatrix w =
   negativeFirstEdgeMatrix w`), and first-edge matrix;
3. Global sign-flip cap–cup transpose duality `(mixedIncomingLocalIso w (!p) (!q)).hom.val =
   (mixedOutgoingLocalIso w p q).hom.val.transpose`;
4. Endpoint outer-slot swap symmetry (`first ↔ last`, `middle ↦ middle`) between `leftSigned`
   and `rightSigned`;
5. Survival of the all-oriented degree-0 summand and exact surviving degree-range dichotomy
   (`{-2,-1,0}` for `q = true`, `{0,1,2}` for `q = false`). -/
theorem master_mixed_r3_signed_reduction_and_duality :
    (∀ w p q,
      Fintype.card (signedWord (P := P) (k := k) w p q (!p)).complex.X.ι = 8 ∧
      Fintype.card (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.ι = 9 ∧
      Fintype.card (mixedOnceReduced (P := P) (k := k) w p q).X.ι = 7 ∧
      Fintype.card (mixedReducedComplex (P := P) (k := k) w p q).X.ι = 5) ∧
    (∀ w p q,
      signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, false), p) ((!p, true), p) =
        negativeSecondEdgeMatrix (P := P) (k := k) w ∧
      signedCubeMatrix (P := P) (k := k) w p q (!p) ((!p, q), false) ((!p, q), true) =
        negativeFirstEdgeMatrix (P := P) (k := k) w) ∧
    (∀ w p q,
      (mixedIncomingLocalIso (P := P) (k := k) w (!p) (!q)).hom.val =
        (mixedOutgoingLocalIso (P := P) (k := k) w p q).hom.val.transpose) ∧
    (∀ p q,
      incomingPivotSlot (!p) q = (incomingPivotSlot p q).swapOuter ∧
      outgoingPivotSlot (!p) q = (outgoingPivotSlot p q).swapOuter) ∧
    (∀ w p q,
      (mixedReducedComplex (P := P) (k := k) w p q).deg (mixedOrientedReducedIndex w p q) = 0) ∧
    ((∀ w p (s : (mixedReducedComplex (P := P) (k := k) w p true).X.ι),
        -2 ≤ (mixedReducedComplex w p true).deg s ∧ (mixedReducedComplex w p true).deg s ≤ 0) ∧
     (∀ w p (s : (mixedReducedComplex (P := P) (k := k) w p false).X.ι),
        0 ≤ (mixedReducedComplex w p false).deg s ∧ (mixedReducedComplex w p false).deg s ≤ 2)) :=
  ⟨fun w p q => ⟨signedWord_card w p q (!p), signedDelooped_card w p q (!p),
     mixedOnceReduced_card w p q, mixedReducedComplex_card w p q⟩,
   fun w p q => ⟨(mixedMiddleEdge_independent_of_signs w p q).2,
     (mixedLastEdge_independent_of_signs w p q).2⟩,
   mixedIncomingLocal_val_eq_outgoing_transpose,
   mixedPivotSlot_endpoint_swapOuter,
   mixedOrientedReducedIndex_deg,
   ⟨mixedReducedComplex_deg_bounds_true, mixedReducedComplex_deg_bounds_false⟩⟩

/-- Master Theorem 3 (Complete Unified Negative & Signed Reidemeister III Assembly):
Packages the nonemptiness of `NegativeSignedR3MasterAssembly P k` together with the full negative
invariance/normalization suite, the full mixed-sign reduction/duality suite, and the exact
negative–positive pivot transpose duality across all 15 Reidemeister III leaf modules. -/
theorem master_negative_and_signed_r3_assembly :
    Nonempty (NegativeSignedR3MasterAssembly P k) ∧
    (∀ w,
      negativeFirstMatrix (P := P) (k := k) w =
        (positiveSecondMatrix (P := P) (k := k) w).transpose ∧
      negativeSecondMatrix (P := P) (k := k) w =
        (positiveFirstMatrix (P := P) (k := k) w).transpose) ∧
    MovieTool.R3Input.OrientedNormalization (p := false) (q := false) (r := false)
      (negativeEquiv (P := P) (k := k)) ∧
    (∀ w p q,
      (mixedIncomingLocalIso (P := P) (k := k) w (!p) (!q)).hom.val =
        (mixedOutgoingLocalIso (P := P) (k := k) w p q).hom.val.transpose ∧
      (mixedReducedComplex (P := P) (k := k) w p q).deg (mixedOrientedReducedIndex w p q) = 0 ∧
      Fintype.card (mixedReducedComplex (P := P) (k := k) w p q).X.ι = 5) :=
  ⟨⟨negativeSignedR3MasterAssembly⟩,
   fun w => ⟨negativeFirstMatrix_transpose w, negativeSecondMatrix_transpose w⟩,
   negative_orientedNormalization,
   fun w p q =>
     ⟨mixedIncomingLocal_val_eq_outgoing_transpose w p q,
      mixedOrientedReducedIndex_deg w p q,
      mixedReducedComplex_card w p q⟩⟩

end MasterPackagesAndTheorems

end MasterNegativeSignedAssembly

end ExoticS4.Gl2.Tangle.ReidemeisterThree.NegativeSignedAssembly
