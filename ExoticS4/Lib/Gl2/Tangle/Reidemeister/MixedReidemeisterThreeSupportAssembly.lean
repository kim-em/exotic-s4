/-
Unified pure-library assembly for positive R3 coefficients/entries/normalization and
mixed-sign R3 nine-arc coordinates, cube edges/support, Schur support/comparison, and
oriented normalization across all six height-compatible signed R3 moves (Paper F, l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedCoordinates
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedCubeEdges
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedCubeSupport
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedNormalization
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedOrdinaryComparison
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedSchurComparison
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedSchurSupport
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveCoefficients
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveEntries
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveNormalization

/-!
# Unified Mixed & Positive Reidemeister III Support and Normalization Assembly

This pure-library assembly unifies all 10 remaining leaf modules of
`ExoticS4/Lib/Gl2/Tangle/Reidemeister/` (Paper F, lines 1272–1283), bridging the positive R3
coefficient/entry/normalization pipeline with the complete mixed-sign R3 coordinate, cube-edge,
cube-support, Schur-support, ordinary-comparison, Schur-comparison, and oriented-normalization
machinery across all six height-compatible signed Reidemeister III braid moves:

1. **Section 1 — Positive R3 Coefficients, Entries & Oriented Normalization Package**
   (`ThreePositiveCoefficients`, `ThreePositiveEntries`, `ThreePositiveNormalization`):
   Decomposes `normalReducedDifferential` explicitly into its transported cube term
   `positiveCubeTransport` minus its inverse-pivot Schur term `positiveSchurCorrection`, proves
   sharp degree-stratified vanishing of the Schur correction outside `{0, 1} × {2, 3}` (and
   complete tail vanishing for `i ≥ 2`), establishes full 8×8 matrix evaluations and strand-swap
   duality for the penultimate entries `2 → 4` and `3 → 4`, proves strict degree-0 invertibility
   (`forwardEntry positiveHom ≫ backwardEntry positiveInv = 𝟙 orientedObject`), characterizes
   the oriented matrix on all `Arcs → Bool` states, and bundles the interface in
   `PositiveR3CoefficientsNormalizationPackage`.
2. **Section 2 — Mixed-Sign R3 Nine-Arc Coordinates, Cube Edges & Cube Support Package**
   (`ThreeMixedCoordinates`, `ThreeMixedCubeEdges`, `ThreeMixedCubeSupport`):
   Classifies `SignedCubeStep` via an explicit 3-axis dispatcher (`SignedEdgeAxis`), proves the
   exact `12 + 52 = 64` edge/non-edge partition, degree-increment laws, diagonal symmetry and
   inadmissible-state vanishing across all 16 signed cubes, and Koszul 2-face anticommutation;
   establishes the complete homological degree spectra of `mixedCommonDegree` (`{-2,-1,0}` with
   multiplicities `(1,2,2)` for `q = true` vs `{0,1,2}` with multiplicities `(2,2,1)` for
   `q = false`), global sign-reversal duality `mixedCommonDegree w (!p) (!q) i = -mixedCommonDegree
   w p q i`, the exact 6-edge degree-step partition, cylinder transpose/functoriality laws, and
   upper-turnback departure classification in `MixedCoordinatesCubePackage`.
3. **Section 3 — Mixed-Sign R3 Schur Support, Ordinary Comparison & Schur Comparison**
   (`ThreeMixedSchurSupport`, `ThreeMixedOrdinaryComparison`, `ThreeMixedSchurComparison`):
   Proves exact disjointness and union of the left and right word Schur corners inside
   `MixedEitherCorner` (`2` corner positions vs `23` off-corner positions), proves the pure
   ordinary-vs-Schur exclusivity theorem (at every word's Schur corner, the raw cube differential
   vanishes identically while the opposite word carries an ordinary cube edge), establishes the
   `ℤ/2`-coboundary characterization `mixedComparisonNeg p q i j = true ↔ MixedEitherCorner p q i j`
   on all 6 supported degree-step pairs, proves exact two-path `d² = 0` cancellations in common
   coordinates, proves strict deformation retracts for `mixedReductionEquiv`, and derives
   projector idempotency, strict von Neumann regularity, compression coherence, and all four
   intertwining squares for `mixedEquiv` in `MixedSchurComparisonPackage`.
4. **Section 4 — Mixed-Sign R3 Oriented Normalization & Cross-Sign Duality**
   (`ThreeMixedNormalization`, `ThreePositiveNormalization`):
   Classifies all 6 height-compatible signed triples `Compatible p q r` (`allPositive`,
   `allNegative`, and the 4 `mixed p q` cases) with global sign-reversal and outer-swap
   symmetries, constructs the uniform explicit equivalence dispatcher `signedR3Equiv` covering all
   6 cases simultaneously, proves exact `orientedObject` admissibility characterization (`8`
   admissible states `orientedState σ`), establishes uniform `+1` forward/backward normalization,
   identity-block equality across positive/negative/mixed signs, trace `= 8`, strict von Neumann
   regularity, and additive-functor invariance in `CrossSignR3NormalizationPackage`.
5. **Section 5 — Master Mixed & Positive R3 Support/Normalization Assembly**:
   Unifies all four packages into `MixedPositiveR3SupportMaster` with cross-package coherence
   fields, top-level master theorems covering all 10 leaf modules, and functorial invariance across
   all six height-compatible signed R3 moves under arbitrary additive functors.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Reidemeister.MixedReidemeisterThreeSupportAssembly

open CategoryTheory Equiv
open ExoticS4.Gl2 ExoticS4.Gl2.Tangle ExoticS4.Gl2.Tangle.ReidemeisterThree
open scoped Web

set_option backward.isDefEq.respectTransparency false

/-! ## General Retraction-Composite Calculus (Internal Reusable Layer) -/

section RetractionComposite

variable {A : Type*} [Category A] [Preadditive A]

/-- Any `Cx.SplitPivot` induces a strict deformation retract (`inv ≫ hom = 𝟙`). -/
theorem splitPivot_retract {K : Cx A} (D : Cx.SplitPivot K) :
    D.homotopyEquiv.inv ≫ D.homotopyEquiv.hom = 𝟙 D.complex :=
  Cx.hom_ext D.toGaussianData.inclusion_projection

/-- Composing a strict deformation retract on the left with a chain isomorphism preserves the
strict retraction identity `inv ≫ hom = 𝟙`. -/
theorem hequiv_iso_trans_retract {K L M : Cx A} (e : K ≅ L) (r : Cx.HEquiv L M)
    (hr : r.inv ≫ r.hom = 𝟙 M) :
    ((Cx.HEquiv.ofIso e).trans r).inv ≫ ((Cx.HEquiv.ofIso e).trans r).hom = 𝟙 M := by
  change (r.inv ≫ e.inv) ≫ (e.hom ≫ r.hom) = 𝟙 M
  rw [Category.assoc, Iso.inv_hom_id_assoc, hr]

/-- Composing two strict deformation retracts yields a strict deformation retract. -/
theorem hequiv_trans_retract {K L M : Cx A} (r₁ : Cx.HEquiv K L) (r₂ : Cx.HEquiv L M)
    (h₁ : r₁.inv ≫ r₁.hom = 𝟙 L) (h₂ : r₂.inv ≫ r₂.hom = 𝟙 M) :
    (r₁.trans r₂).inv ≫ (r₁.trans r₂).hom = 𝟙 M := by
  change (r₂.inv ≫ r₁.inv) ≫ (r₁.hom ≫ r₂.hom) = 𝟙 M
  rw [Category.assoc, ← Category.assoc r₁.inv, h₁, Category.id_comp, h₂]

/-- Left round-trip projector identity for a bridge equivalence `rL ≫ e ≫ rR⁻¹` built from two
strict deformation retracts and a chain isomorphism. -/
theorem bridge_hom_inv_eq_projector {KL KR RL RR : Cx A}
    (rL : Cx.HEquiv KL RL) (rR : Cx.HEquiv KR RR) (e : RL ≅ RR)
    (hR : rR.inv ≫ rR.hom = 𝟙 RR) :
    let Φ := rL.trans ((Cx.HEquiv.ofIso e).trans rR.symm)
    Φ.hom ≫ Φ.inv = rL.hom ≫ rL.inv := by
  change (rL.hom ≫ e.hom ≫ rR.inv) ≫ ((rR.hom ≫ e.inv) ≫ rL.inv) = rL.hom ≫ rL.inv
  simp only [Category.assoc]
  rw [← Category.assoc rR.inv, hR, Category.id_comp, Iso.hom_inv_id_assoc]

/-- Right round-trip projector identity for a bridge equivalence `rL ≫ e ≫ rR⁻¹`. -/
theorem bridge_inv_hom_eq_projector {KL KR RL RR : Cx A}
    (rL : Cx.HEquiv KL RL) (rR : Cx.HEquiv KR RR) (e : RL ≅ RR)
    (hL : rL.inv ≫ rL.hom = 𝟙 RL) :
    let Φ := rL.trans ((Cx.HEquiv.ofIso e).trans rR.symm)
    Φ.inv ≫ Φ.hom = rR.hom ≫ rR.inv := by
  change ((rR.hom ≫ e.inv) ≫ rL.inv) ≫ (rL.hom ≫ e.hom ≫ rR.inv) = rR.hom ≫ rR.inv
  simp only [Category.assoc]
  rw [← Category.assoc rL.inv, hL, Category.id_comp, Iso.inv_hom_id_assoc]

/-- Both round-trip endomorphisms of a retraction-bridge equivalence are strictly idempotent. -/
theorem bridge_projector_idempotent {KL KR RL RR : Cx A}
    (rL : Cx.HEquiv KL RL) (rR : Cx.HEquiv KR RR) (e : RL ≅ RR)
    (hL : rL.inv ≫ rL.hom = 𝟙 RL) (hR : rR.inv ≫ rR.hom = 𝟙 RR) :
    let Φ := rL.trans ((Cx.HEquiv.ofIso e).trans rR.symm)
    (Φ.hom ≫ Φ.inv) ≫ (Φ.hom ≫ Φ.inv) = Φ.hom ≫ Φ.inv ∧
      (Φ.inv ≫ Φ.hom) ≫ (Φ.inv ≫ Φ.hom) = Φ.inv ≫ Φ.hom := by
  intro Φ
  have h1 := bridge_hom_inv_eq_projector rL rR e hR
  have h2 := bridge_inv_hom_eq_projector rL rR e hL
  refine ⟨?_, ?_⟩
  · rw [h1, Category.assoc, ← Category.assoc rL.inv, hL, Category.id_comp]
  · rw [h2, Category.assoc, ← Category.assoc rR.inv, hR, Category.id_comp]

/-- Both directions of a retraction-bridge equivalence are strictly von Neumann regular. -/
theorem bridge_vonNeumann_regular {KL KR RL RR : Cx A}
    (rL : Cx.HEquiv KL RL) (rR : Cx.HEquiv KR RR) (e : RL ≅ RR)
    (hL : rL.inv ≫ rL.hom = 𝟙 RL) (hR : rR.inv ≫ rR.hom = 𝟙 RR) :
    let Φ := rL.trans ((Cx.HEquiv.ofIso e).trans rR.symm)
    Φ.hom ≫ Φ.inv ≫ Φ.hom = Φ.hom ∧ Φ.inv ≫ Φ.hom ≫ Φ.inv = Φ.inv := by
  intro Φ
  have h1 := bridge_hom_inv_eq_projector rL rR e hR
  have h2 := bridge_inv_hom_eq_projector rL rR e hL
  refine ⟨?_, ?_⟩
  · rw [← Category.assoc, h1]
    change (rL.hom ≫ rL.inv) ≫ (rL.hom ≫ e.hom ≫ rR.inv) = rL.hom ≫ e.hom ≫ rR.inv
    simp only [Category.assoc]
    rw [← Category.assoc rL.inv, hL, Category.id_comp]
  · rw [← Category.assoc, h2]
    change (rR.hom ≫ rR.inv) ≫ ((rR.hom ≫ e.inv) ≫ rL.inv) = (rR.hom ≫ e.inv) ≫ rL.inv
    simp only [Category.assoc]
    rw [← Category.assoc rR.inv, hR, Category.id_comp]

/-- Compressing a retraction-bridge equivalence along the two retracts recovers `e.hom` and
`e.inv` on the nose. -/
theorem bridge_compression {KL KR RL RR : Cx A}
    (rL : Cx.HEquiv KL RL) (rR : Cx.HEquiv KR RR) (e : RL ≅ RR)
    (hL : rL.inv ≫ rL.hom = 𝟙 RL) (hR : rR.inv ≫ rR.hom = 𝟙 RR) :
    let Φ := rL.trans ((Cx.HEquiv.ofIso e).trans rR.symm)
    rL.inv ≫ Φ.hom ≫ rR.hom = e.hom ∧ rR.inv ≫ Φ.inv ≫ rL.hom = e.inv := by
  refine ⟨?_, ?_⟩
  · change rL.inv ≫ (rL.hom ≫ e.hom ≫ rR.inv) ≫ rR.hom = e.hom
    simp only [← Category.assoc, hL, Category.id_comp]
    rw [Category.assoc, hR, Category.comp_id]
  · change rR.inv ≫ ((rR.hom ≫ e.inv) ≫ rL.inv) ≫ rL.hom = e.inv
    simp only [← Category.assoc, hR, Category.id_comp]
    rw [Category.assoc, hL, Category.comp_id]

/-- All four intertwining squares between a retraction-bridge equivalence and its two retracts. -/
theorem bridge_intertwine {KL KR RL RR : Cx A}
    (rL : Cx.HEquiv KL RL) (rR : Cx.HEquiv KR RR) (e : RL ≅ RR)
    (hL : rL.inv ≫ rL.hom = 𝟙 RL) (hR : rR.inv ≫ rR.hom = 𝟙 RR) :
    let Φ := rL.trans ((Cx.HEquiv.ofIso e).trans rR.symm)
    (Φ.hom ≫ rR.hom = rL.hom ≫ e.hom) ∧
      (Φ.inv ≫ rL.hom = rR.hom ≫ e.inv) ∧
      (rL.inv ≫ Φ.hom = e.hom ≫ rR.inv) ∧
      (rR.inv ≫ Φ.inv = e.inv ≫ rL.inv) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (rL.hom ≫ e.hom ≫ rR.inv) ≫ rR.hom = rL.hom ≫ e.hom
    simp only [Category.assoc, hR, Category.comp_id]
  · change ((rR.hom ≫ e.inv) ≫ rL.inv) ≫ rL.hom = rR.hom ≫ e.inv
    simp only [Category.assoc, hL, Category.comp_id]
  · change rL.inv ≫ rL.hom ≫ e.hom ≫ rR.inv = e.hom ≫ rR.inv
    rw [← Category.assoc, hL, Category.id_comp]
  · change rR.inv ≫ (rR.hom ≫ e.inv) ≫ rL.inv = e.inv ≫ rL.inv
    simp only [← Category.assoc, hR, Category.id_comp]

end RetractionComposite

/-! ## Section 1: Positive R3 Coefficients, Entries & Oriented Normalization Package -/

section PositiveCoefficientsAndNormalization

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The transported raw positive cube differential in common 5-term boundary coordinates. -/
def positiveCubeTransport (w : Bool) (i j : Fin 5) :
    (⟨Fin 3, normalWeb i, normalDegree i⟩ : FoamCat P k (Fin 3)) ⟶
      ⟨Fin 3, normalWeb j, normalDegree j⟩ :=
  (normalVertexCylinder w i).hom ≫
    (word w true).complex.d (normalVertex w i) (normalVertex w j) ≫
      (normalVertexCylinder w j).inv

/-- The explicit inverse-pivot Schur correction in the positive R3 reduced differential. -/
def positiveSchurCorrection (w : Bool) (i j : Fin 5) :
    (⟨Fin 3, normalWeb i, normalDegree i⟩ : FoamCat P k (Fin 3)) ⟶
      ⟨Fin 3, normalWeb j, normalDegree j⟩ :=
  (normalVertexCylinder w i).hom ≫
    ((word w true).complex.d (normalVertex w i) (vertex w true false true true) ≫
      (positiveSecondPivotIso w).inv ≫
      (circleVertexDelooping w true).inv false PUnit.unit ≫
      (word w true).complex.d (circleVertex w true) (normalVertex w j)) ≫
      (normalVertexCylinder w j).inv

/-- **Positive Unfolded Schur Decomposition:** in common boundary coordinates, every entry of the
actual positive R3 reduced differential equals the transported cube entry minus its explicit
inverse-pivot Schur correction. -/
theorem normalReducedDifferential_eq_cube_sub_schur (w : Bool) (i j : Fin 5) :
    normalReducedDifferential (P := P) (k := k) w i j =
      positiveCubeTransport w i j - positiveSchurCorrection w i j := by
  rw [normalReducedDifferential_unfold, positiveCubeTransport, positiveSchurCorrection]
  simp only [Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc]

/-- The transported positive cube entry evaluates `positiveCubeMatrix` on encoded states. -/
theorem positiveCubeTransport_val (w : Bool) (i j : Fin 5) (σ τ : Fin 3 → Bool) :
    (positiveCubeTransport (P := P) (k := k) w i j).val σ τ =
      positiveCubeMatrix (P := P) (k := k) w (normalBits w i) (normalBits w j)
        (normalExpand w i σ) (normalExpand w j τ) :=
  normalCube_transport_apply w i j σ τ

/-- Both `positiveCubeTransport` and `positiveSchurCorrection` vanish off the boundary diagonal. -/
theorem positiveCubeTransport_offDiagonal (w : Bool) (i j : Fin 5)
    (σ τ : Fin 3 → Bool) (h : σ ≠ τ) :
    (positiveCubeTransport (P := P) (k := k) w i j).val σ τ = 0 ∧
      (positiveSchurCorrection (P := P) (k := k) w i j).val σ τ = 0 :=
  ⟨normalHom_offDiagonal _ σ τ h, normalHom_offDiagonal _ σ τ h⟩

/-- Complete homological degree table for the five surviving positive vertices. -/
theorem normalVertex_deg_values (w : Bool) :
    (word (P := P) (k := k) w true).complex.deg (normalVertex w 0) = -2 ∧
      (word (P := P) (k := k) w true).complex.deg (normalVertex w 1) = -2 ∧
      (word (P := P) (k := k) w true).complex.deg (normalVertex w 2) = -1 ∧
      (word (P := P) (k := k) w true).complex.deg (normalVertex w 3) = -1 ∧
      (word (P := P) (k := k) w true).complex.deg (normalVertex w 4) = 0 := by
  simp only [normalVertex_deg]
  decide

/-- Among the five surviving positive vertices, `4` is the unique degree-zero vertex. -/
theorem normalVertex_deg_eq_zero_iff (w : Bool) (i : Fin 5) :
    (word (P := P) (k := k) w true).complex.deg (normalVertex w i) = 0 ↔ i = 4 := by
  rw [normalVertex_deg]
  decide +revert

/-- Among the five surviving positive vertices, `0` and `1` are the exact degree-`-2` vertices. -/
theorem normalVertex_deg_eq_neg2_iff (w : Bool) (i : Fin 5) :
    (word (P := P) (k := k) w true).complex.deg (normalVertex w i) = -2 ↔ i = 0 ∨ i = 1 := by
  rw [normalVertex_deg]
  decide +revert

/-- Among the five surviving positive vertices, `2` and `3` are the exact degree-`-1` vertices. -/
theorem normalVertex_deg_eq_neg1_iff (w : Bool) (i : Fin 5) :
    (word (P := P) (k := k) w true).complex.deg (normalVertex w i) = -1 ↔ i = 2 ∨ i = 3 := by
  rw [normalVertex_deg]
  decide +revert

/-- Any positive surviving vertex outside `{2, 3}` cannot be reached from the circle vertex `010`
by the cube differential (degree mismatch). -/
theorem positive_from_circle_zero_of_ne_23 (w : Bool) (j : Fin 5) (h : j ≠ 2 ∧ j ≠ 3) :
    (word (P := P) (k := k) w true).complex.d (circleVertex w true) (normalVertex w j) = 0 := by
  by_contra hn
  have hd := (word (P := P) (k := k) w true).complex.d_deg _ _ hn
  unfold circleVertex at hd
  simp only [Bool.not_true] at hd
  rw [normalVertex_deg, resolution_deg w true false true false] at hd
  have hj : normalDegree j = -1 := by
    change normalDegree j = ((0 - 1 + 0) + (0 - 1)) + 1 at hd
    omega
  have hmem : j = 2 ∨ j = 3 := by
    clear h hn hd
    revert j hj
    decide
  rcases hmem with rfl | rfl <;> simp at h

/-- **Sharp Positive Schur Support Theorem:** the positive inverse-pivot Schur correction
`positiveSchurCorrection w i j` vanishes identically unless `i ∈ {0, 1}` and `j ∈ {2, 3}`. -/
theorem positiveSchurCorrection_eq_zero_unless_01_23 (w : Bool) (i j : Fin 5)
    (h : ¬ ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3))) :
    positiveSchurCorrection (P := P) (k := k) w i j = 0 := by
  by_cases hi : i = 0 ∨ i = 1
  · have hj : j ≠ 2 ∧ j ≠ 3 := by
      constructor <;> intro he <;> exact h ⟨hi, by simp [he]⟩
    rw [positiveSchurCorrection, positive_from_circle_zero_of_ne_23 w j hj]
    simp only [Limits.comp_zero, Limits.zero_comp]
  · have h2 : 2 ≤ i := by
      clear h
      revert i hi
      decide
    rw [positiveSchurCorrection, positiveTail_secondTarget_zero w i h2]
    simp only [Limits.zero_comp, Limits.comp_zero]

/-- Outside `{0, 1} × {2, 3}`, the positive reduced differential equals the raw transported cube
differential with zero Schur correction. -/
theorem normalReducedDifferential_eq_cube_outside_01_23 (w : Bool) (i j : Fin 5)
    (h : ¬ ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3))) :
    normalReducedDifferential (P := P) (k := k) w i j =
      positiveCubeTransport w i j := by
  rw [normalReducedDifferential_eq_cube_sub_schur,
    positiveSchurCorrection_eq_zero_unless_01_23 w i j h, sub_zero]

/-- On the entire degree-`≥ -1` tail (`2 ≤ i`), `positiveSchurCorrection` vanishes identically. -/
theorem positiveSchurCorrection_tail_zero (w : Bool) (i j : Fin 5) (h : 2 ≤ i) :
    positiveSchurCorrection (P := P) (k := k) w i j = 0 := by
  rw [positiveSchurCorrection, positiveTail_secondTarget_zero w i h]
  simp only [Limits.zero_comp, Limits.comp_zero]

/-- The raw positive cube differential vanishes whenever `normalDegree j ≠ normalDegree i + 1`. -/
theorem positiveCubeTransport_zero_of_deg_ne (w : Bool) (i j : Fin 5)
    (h : normalDegree j ≠ normalDegree i + 1) :
    positiveCubeTransport (P := P) (k := k) w i j = 0 := by
  have hd :
      (word (P := P) (k := k) w true).complex.d (normalVertex w i) (normalVertex w j) = 0 := by
    by_contra hn
    have hdeg := (word (P := P) (k := k) w true).complex.d_deg _ _ hn
    rw [normalVertex_deg, normalVertex_deg] at hdeg
    exact h hdeg
  rw [positiveCubeTransport, hd, Limits.zero_comp, Limits.comp_zero]

/-- All outgoing reduced positive differentials from the degree-0 oriented vertex `4` vanish. -/
theorem normalReducedDifferential_from_oriented_zero (w : Bool) (j : Fin 5) :
    normalReducedDifferential (P := P) (k := k) w 4 j = 0 := by
  rw [normalReducedDifferential_eq_cube_outside_01_23 w 4 j (by revert j; decide)]
  apply positiveCubeTransport_zero_of_deg_ne
  revert j
  decide

/-- From the degree-`-1` vertices `2` and `3`, all reduced positive differentials to `j ≠ 4`
vanish identically. -/
theorem normalReducedDifferential_from_degNeg1_zero (w : Bool) (i j : Fin 5)
    (hi : i = 2 ∨ i = 3) (hj : j ≠ 4) :
    normalReducedDifferential (P := P) (k := k) w i j = 0 := by
  rw [normalReducedDifferential_eq_cube_outside_01_23 w i j (by
    rcases hi with rfl | rfl <;> revert j <;> decide)]
  apply positiveCubeTransport_zero_of_deg_ne
  revert i j hi hj
  decide

/-- Complete 8×8 matrix evaluation of the positive `2 → 4` reduced differential on both words. -/
theorem normalReduced_24_val (w : Bool) (σ τ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) w 2 4).val σ τ =
      Web.chi (σ = τ ∧ σ 1 = σ 2) * (P.r (σ 1) : R) := by
  by_cases h : σ = τ
  · subst h
    rw [normalReduced_24_coefficient w σ]
    simp [Web.chi]
  · rw [normalHom_offDiagonal _ σ τ h]
    simp [Web.chi, h]

/-- Complete 8×8 matrix evaluation of the positive `3 → 4` reduced differential on both words. -/
theorem normalReduced_34_val (w : Bool) (σ τ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) w 3 4).val σ τ =
      Web.chi (σ = τ ∧ σ 0 = σ 2) * (P.r (σ 0) : R) := by
  by_cases h : σ = τ
  · subst h
    rw [normalReduced_34_coefficient w σ]
    simp [Web.chi]
  · rw [normalHom_offDiagonal _ σ τ h]
    simp [Web.chi, h]

/-- Swap the first two boundary strand colours `(0 ↔ 1)` while fixing strand `2`. -/
def swapFirstTwoColours (σ : Fin 3 → Bool) : Fin 3 → Bool :=
  fun c => match c with
    | ⟨0, _⟩ => σ 1
    | ⟨1, _⟩ => σ 0
    | ⟨2, _⟩ => σ 2

/-- Swapping the first two boundary strand colours is an involution. -/
theorem swapFirstTwoColours_involutive (σ : Fin 3 → Bool) :
    swapFirstTwoColours (swapFirstTwoColours σ) = σ := by
  funext c
  fin_cases c <;> rfl

/-- **Penultimate Strand-Swap Duality:** swapping the colours of strands `0` and `1` exchanges
the `2 → 4` and `3 → 4` positive reduced differential matrices on the nose. -/
theorem normalReduced_24_34_swap_duality (w : Bool) (σ τ : Fin 3 → Bool) :
    (normalReducedDifferential (P := P) (k := k) w 2 4).val
        (swapFirstTwoColours σ) (swapFirstTwoColours τ) =
      (normalReducedDifferential (P := P) (k := k) w 3 4).val σ τ := by
  rw [normalReduced_24_val, normalReduced_34_val]
  have heq : swapFirstTwoColours σ = swapFirstTwoColours τ ↔ σ = τ := by
    constructor
    · intro h
      have h' := congrArg swapFirstTwoColours h
      simpa only [swapFirstTwoColours_involutive] using h'
    · intro h
      rw [h]
  simp only [heq, swapFirstTwoColours]

/-- On monochromatic colourings (`σ 1 = σ 2`), the positive `2 → 4` coefficient is the unit
pigment `P.r (σ 1)`; otherwise it vanishes. -/
theorem normalReduced_24_dichotomy (w : Bool) (σ : Fin 3 → Bool) :
    (σ 1 = σ 2 → (normalReducedDifferential (P := P) (k := k) w 2 4).val σ σ = P.r (σ 1)) ∧
      (σ 1 ≠ σ 2 → (normalReducedDifferential (P := P) (k := k) w 2 4).val σ σ = 0) := by
  rw [normalReduced_24_coefficient]
  constructor <;> intro h <;> simp [Web.chi, h]

/-- On monochromatic colourings (`σ 0 = σ 2`), the positive `3 → 4` coefficient is the unit
pigment `P.r (σ 0)`; otherwise it vanishes. -/
theorem normalReduced_34_dichotomy (w : Bool) (σ : Fin 3 → Bool) :
    (σ 0 = σ 2 → (normalReducedDifferential (P := P) (k := k) w 3 4).val σ σ = P.r (σ 0)) ∧
      (σ 0 ≠ σ 2 → (normalReducedDifferential (P := P) (k := k) w 3 4).val σ σ = 0) := by
  rw [normalReduced_34_coefficient]
  constructor <;> intro h <;> simp [Web.chi, h]

/-- Both penultimate positive reduced foams coincide strictly across the two braid words, and
every encoded state `normalExpand w i σ` is admissible in its ordinary resolution. -/
theorem positive_penultimate_crossword_and_adm :
    (normalReducedDifferential (P := P) (k := k) true 2 4 =
        normalReducedDifferential false 2 4) ∧
      (normalReducedDifferential (P := P) (k := k) true 3 4 =
        normalReducedDifferential false 3 4) ∧
      (∀ (w : Bool) (i : Fin 5) (σ : Fin 3 → Bool),
        (normalResolution w i).Adm (normalExpand w i σ)) :=
  ⟨normalReduced_compare24, normalReduced_compare34, normalExpand_adm⟩

/-- Strict degree-zero invertibility of the positive R3 Gaussian maps on `orientedObject`. -/
theorem positive_oriented_entry_comp_id :
    MovieTool.R3Input.forwardEntry (p := true) (q := true) (r := true)
        (positiveHom (P := P) (k := k)) ≫
      MovieTool.R3Input.backwardEntry (p := true) (q := true) (r := true)
        (positiveInv (P := P) (k := k)) =
      𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) ∧
    MovieTool.R3Input.backwardEntry (p := true) (q := true) (r := true)
        (positiveInv (P := P) (k := k)) ≫
      MovieTool.R3Input.forwardEntry (p := true) (q := true) (r := true)
        (positiveHom (P := P) (k := k)) =
      𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) := by
  rw [positive_forwardEntry_id, positive_backwardEntry_id, Category.id_comp]
  exact ⟨rfl, rfl⟩

/-- The forward and backward positive oriented blocks are equal to each other (both `𝟙`). -/
theorem positive_forwardEntry_eq_backwardEntry :
    MovieTool.R3Input.forwardEntry (p := true) (q := true) (r := true)
        (positiveHom (P := P) (k := k)) =
      MovieTool.R3Input.backwardEntry (p := true) (q := true) (r := true)
        (positiveInv (P := P) (k := k)) :=
  (positive_forwardEntry_id (P := P) (k := k)).trans
    (positive_backwardEntry_id (P := P) (k := k)).symm

/-- Full matrix evaluation of the positive oriented forward and backward blocks on all
`(s, t : Arcs → Bool)`. -/
theorem positive_oriented_entry_val (s t : Arcs → Bool) :
    (MovieTool.R3Input.forwardEntry (p := true) (q := true) (r := true)
        (positiveHom (P := P) (k := k))).val s t =
      Web.chi (s = t ∧ (MovieTool.R3Input.orientedObject (P := P) (k := k)).web.Adm s) ∧
    (MovieTool.R3Input.backwardEntry (p := true) (q := true) (r := true)
        (positiveInv (P := P) (k := k))).val s t =
      Web.chi (s = t ∧ (MovieTool.R3Input.orientedObject (P := P) (k := k)).web.Adm s) := by
  rw [positive_forwardEntry_id, positive_backwardEntry_id]
  have hid : (𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) :
      MovieTool.R3Input.orientedObject ⟶ MovieTool.R3Input.orientedObject).val s t =
      Web.chi (s = t ∧ (MovieTool.R3Input.orientedObject (P := P) (k := k)).web.Adm s) := by
    by_cases h : s = t
    · subst h
      simp [FoamCat.id_val, Web.proj]
    · simp [FoamCat.id_val, Web.proj, Web.chi, h]
  exact ⟨hid, hid⟩

/-- On pairs of oriented boundary states `(orientedState σ, orientedState τ)`, both positive
oriented blocks evaluate to the Kronecker delta `Web.chi (σ = τ)`. -/
theorem positive_oriented_state_matrix (σ τ : Fin 3 → Bool) :
    (MovieTool.R3Input.forwardEntry (p := true) (q := true) (r := true)
        (positiveHom (P := P) (k := k))).val
        (MovieTool.R3Input.orientedState σ) (MovieTool.R3Input.orientedState τ) =
      Web.chi (σ = τ) ∧
    (MovieTool.R3Input.backwardEntry (p := true) (q := true) (r := true)
        (positiveInv (P := P) (k := k))).val
        (MovieTool.R3Input.orientedState σ) (MovieTool.R3Input.orientedState τ) =
      Web.chi (σ = τ) := by
  have hinj : MovieTool.R3Input.orientedState σ = MovieTool.R3Input.orientedState τ ↔ σ = τ := by
    constructor
    · intro h
      funext c
      exact congrFun h (.inr c)
    · intro h
      rw [h]
  have hadm := MovieTool.R3Input.orientedState_adm (P := P) (k := k) σ
  have hv := positive_oriented_entry_val (P := P) (k := k)
    (MovieTool.R3Input.orientedState σ) (MovieTool.R3Input.orientedState τ)
  refine ⟨hv.1.trans ?_, hv.2.trans ?_⟩ <;> simp [hinj, hadm]

/-- Explicit isomorphism on `orientedObject` induced by `positiveHom` and `positiveInv`. -/
def positiveOrientedIso :
    MovieTool.R3Input.orientedObject (P := P) (k := k) ≅
      MovieTool.R3Input.orientedObject (P := P) (k := k) where
  hom := MovieTool.R3Input.forwardEntry (p := true) (q := true) (r := true)
    (positiveHom (P := P) (k := k))
  inv := MovieTool.R3Input.backwardEntry (p := true) (q := true) (r := true)
    (positiveInv (P := P) (k := k))
  hom_inv_id := positive_oriented_entry_comp_id.1
  inv_hom_id := positive_oriented_entry_comp_id.2

/-- The positive oriented isomorphism is strictly the identity isomorphism on `orientedObject`. -/
theorem positiveOrientedIso_eq_refl :
    positiveOrientedIso (P := P) (k := k) = Iso.refl _ :=
  Iso.ext positive_forwardEntry_id

/-- The sum of the forward (and backward) positive oriented coefficients over all 8 boundary
colourings is `8 : R`. -/
theorem positive_oriented_coefficient_sum :
    (∑ σ : Fin 3 → Bool,
      MovieTool.R3Input.forwardCoefficient (p := true) (q := true) (r := true)
        (positiveHom (P := P) (k := k)) σ) = (8 : R) ∧
    (∑ σ : Fin 3 → Bool,
      MovieTool.R3Input.backwardCoefficient (p := true) (q := true) (r := true)
        (positiveInv (P := P) (k := k)) σ) = (8 : R) := by
  have hcard : Fintype.card (Fin 3 → Bool) = 8 := by decide
  constructor
  · simp [positive_forwardCoefficient, hcard]
  · simp [positive_backwardCoefficient, hcard]

/-- Both two-step positive Gaussian reductions are strict deformation retracts. -/
theorem positiveReductionEquiv_strict_retract (w : Bool) :
    (positiveReductionEquiv (P := P) (k := k) w).inv ≫ (positiveReductionEquiv w).hom =
      𝟙 (positiveReducedComplex w) := by
  apply hequiv_trans_retract
  · exact hequiv_iso_trans_retract (deloopIso w true)
      (positiveFirstCancellation w).homotopyEquiv (splitPivot_retract _)
  · exact splitPivot_retract _

/-- Strict von Neumann regularity and projector idempotency of `positiveEquiv`. -/
theorem positiveEquiv_algebraic_laws :
    (positiveHom (P := P) (k := k) ≫ positiveInv ≫ positiveHom = positiveHom ∧
      positiveInv (P := P) (k := k) ≫ positiveHom ≫ positiveInv = positiveInv) ∧
    ((positiveHom (P := P) (k := k) ≫ positiveInv) ≫ (positiveHom ≫ positiveInv) =
        positiveHom ≫ positiveInv ∧
      (positiveInv (P := P) (k := k) ≫ positiveHom) ≫ (positiveInv ≫ positiveHom) =
        positiveInv ≫ positiveHom) :=
  ⟨bridge_vonNeumann_regular (positiveReductionEquiv true) (positiveReductionEquiv false)
      positiveReducedIso (positiveReductionEquiv_strict_retract true)
      (positiveReductionEquiv_strict_retract false),
   bridge_projector_idempotent (positiveReductionEquiv true) (positiveReductionEquiv false)
      positiveReducedIso (positiveReductionEquiv_strict_retract true)
      (positiveReductionEquiv_strict_retract false)⟩

/-- **Section 1 Bundled Package:** unifies `ThreePositiveCoefficients`, `ThreePositiveEntries`,
and `ThreePositiveNormalization`. -/
structure PositiveR3CoefficientsNormalizationPackage (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Explicit positive R3 chain-homotopy equivalence
  `(left true).complex ≃ (right true).complex`. -/
  equiv :
    Cx.HEquiv (left (P := P) (k := k) true).complex (right (P := P) (k := k) true).complex
  /-- Explicit isomorphism on `orientedObject` induced by `positiveHom` and `positiveInv`. -/
  orientedIso :
    MovieTool.R3Input.orientedObject (P := P) (k := k) ≅
      MovieTool.R3Input.orientedObject (P := P) (k := k)
  /-- Unfolded cube-minus-Schur decomposition of every positive reduced differential entry. -/
  unfoldedDecomp : ∀ (w : Bool) (i j : Fin 5),
    normalReducedDifferential (P := P) (k := k) w i j =
      positiveCubeTransport w i j - positiveSchurCorrection w i j
  /-- Sharp Schur support: `positiveSchurCorrection` vanishes outside `{0, 1} × {2, 3}`. -/
  schurSupport : ∀ (w : Bool) (i j : Fin 5),
    ¬ ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) →
      positiveSchurCorrection (P := P) (k := k) w i j = 0
  /-- Transported cube matrix evaluation on encoded boundary colourings. -/
  cubeTransportEval : ∀ (w : Bool) (i j : Fin 5) (σ τ : Fin 3 → Bool),
    (positiveCubeTransport (P := P) (k := k) w i j).val σ τ =
      positiveCubeMatrix (P := P) (k := k) w (normalBits w i) (normalBits w j)
        (normalExpand w i σ) (normalExpand w j τ)
  /-- Full 8×8 matrix evaluations of the penultimate reduced entries `2 → 4` and `3 → 4`. -/
  penultimateEval : ∀ (w : Bool) (σ τ : Fin 3 → Bool),
    (normalReducedDifferential (P := P) (k := k) w 2 4).val σ τ =
        Web.chi (σ = τ ∧ σ 1 = σ 2) * (P.r (σ 1) : R) ∧
      (normalReducedDifferential (P := P) (k := k) w 3 4).val σ τ =
        Web.chi (σ = τ ∧ σ 0 = σ 2) * (P.r (σ 0) : R)
  /-- Cross-word equality of the actual `2 → 4` and `3 → 4` reduced foams. -/
  penultimateCompare :
    normalReducedDifferential (P := P) (k := k) true 2 4 =
        normalReducedDifferential false 2 4 ∧
      normalReducedDifferential (P := P) (k := k) true 3 4 =
        normalReducedDifferential false 3 4
  /-- Admissibility of every encoded boundary state in its ordinary resolution. -/
  expandAdm : ∀ (w : Bool) (i : Fin 5) (σ : Fin 3 → Bool),
    (normalResolution w i).Adm (normalExpand w i σ)
  /-- Explicit identity-block normalization of `positiveHom` and `positiveInv`. -/
  orientedIdentity :
    MovieTool.R3Input.forwardEntry (p := true) (q := true) (r := true)
        (positiveHom (P := P) (k := k)) = 𝟙 _ ∧
      MovieTool.R3Input.backwardEntry (p := true) (q := true) (r := true)
        (positiveInv (P := P) (k := k)) = 𝟙 _
  /-- Oriented normalization certificate for `positiveEquiv`. -/
  orientedNorm :
    MovieTool.R3Input.OrientedNormalization (p := true) (q := true) (r := true)
      (positiveEquiv (P := P) (k := k))
  /-- Strict von Neumann regularity of `positiveEquiv`. -/
  vonNeumann :
    positiveHom (P := P) (k := k) ≫ positiveInv ≫ positiveHom = positiveHom ∧
      positiveInv (P := P) (k := k) ≫ positiveHom ≫ positiveInv = positiveInv

/-- Canonical instance of `PositiveR3CoefficientsNormalizationPackage`. -/
def positiveR3CoefficientsNormalizationPackage :
    PositiveR3CoefficientsNormalizationPackage P k where
  equiv := positiveEquiv
  orientedIso := positiveOrientedIso
  unfoldedDecomp := normalReducedDifferential_eq_cube_sub_schur
  schurSupport := positiveSchurCorrection_eq_zero_unless_01_23
  cubeTransportEval := positiveCubeTransport_val
  penultimateEval w σ τ := ⟨normalReduced_24_val w σ τ, normalReduced_34_val w σ τ⟩
  penultimateCompare := ⟨normalReduced_compare24, normalReduced_compare34⟩
  expandAdm := normalExpand_adm
  orientedIdentity := ⟨positive_forwardEntry_id, positive_backwardEntry_id⟩
  orientedNorm := positive_orientedNormalization
  vonNeumann := positiveEquiv_algebraic_laws.1

end PositiveCoefficientsAndNormalization

/-! ## Section 2: Mixed-Sign R3 Nine-Arc Coordinates, Cube Edges & Cube Support Package -/

section MixedCoordinatesAndCube

/-- The three crossing axes along which a signed 3-cube edge can advance `false → true`. -/
inductive SignedEdgeAxis : Type
  /-- First (top) crossing advances `false → true`. -/
  | first
  /-- Second (middle) crossing advances `false → true`. -/
  | middle
  /-- Third (bottom) crossing advances `false → true`. -/
  | last
  deriving DecidableEq, Repr

/-- The active nine-arc edge associated with a signed cube axis on word `w`. -/
def signedAxisActiveArc (w : Bool) : SignedEdgeAxis → Arcs
  | .first => topActiveArc w
  | .middle => middleArc w
  | .last => lastArc w

/-- The companion arc labelled `2` associated with a signed cube axis. -/
def signedAxisCompanionArc : SignedEdgeAxis → Arcs
  | .first => .inl (.inl 2)
  | .middle => middleTwo
  | .last => .inr 2

/-- Source vertex of a signed cube edge along axis `ax` with spectator bits `(u, v)`. -/
def signedAxisSource (ax : SignedEdgeAxis) (u v : Bool) : (Bool × Bool) × Bool :=
  match ax with
  | .first => ((false, u), v)
  | .middle => ((u, false), v)
  | .last => ((u, v), false)

/-- Target vertex of a signed cube edge along axis `ax` with spectator bits `(u, v)`. -/
def signedAxisTarget (ax : SignedEdgeAxis) (u v : Bool) : (Bool × Bool) × Bool :=
  match ax with
  | .first => ((true, u), v)
  | .middle => ((u, true), v)
  | .last => ((u, v), true)

/-- Boolean Koszul sign (`true` = `-1`, `false` = `+1`) of a signed cube edge along axis `ax`
for crossing signs `(p, q)` and spectator bits `(u, v)`. -/
def signedAxisKoszulNeg (p q : Bool) (ax : SignedEdgeAxis) (u v : Bool) : Bool :=
  match ax with
  | .first => false
  | .middle => smoothingIndex p u
  | .last => smoothingIndex p u != smoothingIndex q v

/-- Every `signedAxisSource` → `signedAxisTarget` pair is a `SignedCubeStep`. -/
theorem signedCubeStep_of_axis (ax : SignedEdgeAxis) (u v : Bool) :
    SignedCubeStep (signedAxisSource ax u v) (signedAxisTarget ax u v) := by
  cases ax <;> simp [SignedCubeStep, signedAxisSource, signedAxisTarget]

/-- `SignedCubeStep a b` holds if and only if `(a, b)` arises from a unique axis and spectator
pair. -/
theorem signedCubeStep_iff_exists_axis (a b : (Bool × Bool) × Bool) :
    SignedCubeStep a b ↔
      ∃ (ax : SignedEdgeAxis) (u v : Bool),
        a = signedAxisSource ax u v ∧ b = signedAxisTarget ax u v := by
  rcases a with ⟨⟨a₁, a₂⟩, a₃⟩
  rcases b with ⟨⟨b₁, b₂⟩, b₃⟩
  constructor
  · intro h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨.first, a₂, a₃, rfl, rfl⟩
    · exact ⟨.middle, a₁, a₃, rfl, rfl⟩
    · exact ⟨.last, a₁, a₂, rfl, rfl⟩
  · rintro ⟨ax, u, v, ha, hb⟩
    rw [ha, hb]
    exact signedCubeStep_of_axis ax u v

/-- `SignedCubeStep` is irreflexive and asymmetric. -/
theorem signedCubeStep_irrefl_asymm (a b : (Bool × Bool) × Bool) :
    ¬ SignedCubeStep a a ∧ (SignedCubeStep a b → ¬ SignedCubeStep b a) := by
  decide +revert

/-- Exact `12 + 52 = 64` edge/non-edge partition of all pairs of 3-cube vertices. -/
theorem signedCubeStep_counts :
    ((Finset.univ : Finset (((Bool × Bool) × Bool) × ((Bool × Bool) × Bool))).filter
        (fun p => SignedCubeStep p.1 p.2)).card = 12 ∧
      ((Finset.univ : Finset (((Bool × Bool) × Bool) × ((Bool × Bool) × Bool))).filter
        (fun p => ¬ SignedCubeStep p.1 p.2)).card = 52 := by
  decide

/-- **Cube 2-Face Koszul Anticommutation:** across every 2-face (first-middle, first-last, or
middle-last) of any signed 3-cube `(p, q, r)`, the two paths have opposite Koszul signs. -/
theorem signedAxisKoszul_twoFace_anticomm (p q u : Bool) :
    ((signedAxisKoszulNeg p q .first false u != signedAxisKoszulNeg p q .middle true u) =
      !(signedAxisKoszulNeg p q .middle false u != signedAxisKoszulNeg p q .first true u)) ∧
    ((signedAxisKoszulNeg p q .first u false != signedAxisKoszulNeg p q .last true u) =
      !(signedAxisKoszulNeg p q .last false u != signedAxisKoszulNeg p q .first u true)) ∧
    ((signedAxisKoszulNeg p q .middle u false != signedAxisKoszulNeg p q .last u true) =
      !(signedAxisKoszulNeg p q .last u false != signedAxisKoszulNeg p q .middle u true)) := by
  decide +revert

/-- **Global Sign-Reversal Degree Duality:** negating all three crossing signs
`(p, q, !p) ↦ (!p, !q, p)` negates every mixed common coordinate degree. -/
theorem mixedCommonDegree_sign_negation (w p q : Bool) (i : Fin 5) :
    mixedCommonDegree w (!p) (!q) i = -mixedCommonDegree w p q i := by
  decide +revert

/-- Left-right word symmetry of `mixedCommonDegree` in both orientations. -/
theorem mixedCommonDegree_word_symmetry (p q : Bool) (i : Fin 5) :
    mixedCommonDegree false (!p) q i = mixedCommonDegree true p q i ∧
      mixedCommonDegree false p q i = mixedCommonDegree true (!p) q i := by
  decide +revert

/-- **Degree-Range Dichotomy:** mixed coordinates lie in `{-2, -1, 0}` for a positive middle
crossing (`q = true`) and in `{0, 1, 2}` for a negative middle crossing (`q = false`). -/
theorem mixedCommonDegree_range_dichotomy (w p q : Bool) (i : Fin 5) :
    (q = true → -2 ≤ mixedCommonDegree w p q i ∧ mixedCommonDegree w p q i ≤ 0) ∧
      (q = false → 0 ≤ mixedCommonDegree w p q i ∧ mixedCommonDegree w p q i ≤ 2) := by
  decide +revert

/-- Complete homological degree multiplicity table `(1, 2, 2)` for `q = true` and `(2, 2, 1)`
for `q = false` on every mixed braid word. -/
theorem mixedCommonDegree_multiplicities (w p : Bool) :
    (((Finset.univ : Finset (Fin 5)).filter
          (fun i => mixedCommonDegree w p true i = -2)).card = 1 ∧
      ((Finset.univ : Finset (Fin 5)).filter
          (fun i => mixedCommonDegree w p true i = -1)).card = 2 ∧
      ((Finset.univ : Finset (Fin 5)).filter
          (fun i => mixedCommonDegree w p true i = 0)).card = 2) ∧
    (((Finset.univ : Finset (Fin 5)).filter
          (fun i => mixedCommonDegree w p false i = 0)).card = 2 ∧
      ((Finset.univ : Finset (Fin 5)).filter
          (fun i => mixedCommonDegree w p false i = 1)).card = 2 ∧
      ((Finset.univ : Finset (Fin 5)).filter
          (fun i => mixedCommonDegree w p false i = 2)).card = 1) := by
  decide +revert

/-- Exact identification of the two degree-zero coordinates on either word `w`. -/
theorem mixedCommonDegree_zero_iff_any_word (w p q : Bool) (i : Fin 5) :
    mixedCommonDegree w p q i = 0 ↔
      i = 4 ∨ i = mixedDegreeZeroTurnbacks (if w then p else !p) q := by
  decide +revert

/-- Exact identification of the unique extremal degree-`±2` coordinate on either word `w`. -/
theorem mixedCommonDegree_extremal_iff (w p q : Bool) (i : Fin 5) :
    (q = true → (mixedCommonDegree w p true i = -2 ↔
        i = if (if w then p else !p) then 0 else 1)) ∧
      (q = false → (mixedCommonDegree w p false i = 2 ↔
        i = if (if w then p else !p) then 1 else 0)) := by
  decide +revert

/-- The two single-turnback coordinates `2` and `3` are always the degree-`(-1)` (for `q = true`)
or degree-`(+1)` (for `q = false`) coordinates. -/
theorem mixedCommonDegree_middle_iff (w p q : Bool) (i : Fin 5) :
    mixedCommonDegree w p q i = (if q then -1 else 1) ↔ i = 2 ∨ i = 3 := by
  decide +revert

/-- Exact `6 + 19 = 25` degree-step partition of `Fin 5 × Fin 5` for every mixed configuration. -/
theorem mixedCommonDegree_step_counts (w p q : Bool) :
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        (fun x => mixedCommonDegree w p q x.2 = mixedCommonDegree w p q x.1 + 1)).card = 6 ∧
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        (fun x => mixedCommonDegree w p q x.2 ≠ mixedCommonDegree w p q x.1 + 1)).card = 19 := by
  decide +revert

/-- At coordinate `4` (all-oriented), the geometric smoothing mask is `((false, false), false)`
and matches the ordinary positive mask. -/
theorem mixedCommonMask_oriented (w p q : Bool) :
    mixedCommonMask w p q 4 = ((false, false), false) ∧
      mixedCommonMask w p q 4 =
        ((!(normalBits w 4).1.1, !(normalBits w 4).1.2), !(normalBits w 4).2) := by
  decide +revert

/-- Exact characterization of when `mixedCommonMask w p q i` departs from the ordinary mask
(forcing the upper-turnback cylinder `mixedUpperTurnbackCylinder`). -/
theorem mixedCommonMask_departure_iff (w p q : Bool) (i : Fin 5) :
    mixedCommonMask w p q i ≠
        ((!(normalBits w i).1.1, !(normalBits w i).1.2), !(normalBits w i).2) ↔
      i = (if w then 3 else 2) ∧ p = q := by
  decide +revert

/-- Boundary-colour preservation makes `mixedCommonExpand w p q i` injective for every
`(w, p, q, i)`. -/
theorem mixedCommonExpand_injective (w p q : Bool) (i : Fin 5) :
    Function.Injective (mixedCommonExpand w p q i) := fun _ _ h =>
  (mixedCommonExpand_boundary w p q i _).symm.trans
    ((congrArg boundary h).trans (mixedCommonExpand_boundary w p q i _))

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Every `SignedCubeStep` raises the homological degree in every signed 3-cube `(w, p, q, r)`
by exactly `+1`. -/
theorem signedCubeStep_deg_succ (w p q r : Bool) (a b : (Bool × Bool) × Bool)
    (h : SignedCubeStep a b) :
    (signedWord (P := P) (k := k) w p q r).complex.deg (signedIndex w p q r b) =
      (signedWord (P := P) (k := k) w p q r).complex.deg (signedIndex w p q r a) + 1 := by
  rcases a with ⟨⟨a₁, a₂⟩, a₃⟩
  rcases b with ⟨⟨b₁, b₂⟩, b₃⟩
  rw [signedIndex_deg, signedIndex_deg]
  revert w p q r a₁ a₂ a₃ b₁ b₂ b₃ h
  decide

/-- Uniform axis formula covering all three signed cube edges (`first`, `middle`, `last`) across
all 16 signed 3-cubes `(w, p, q, r)`. -/
theorem signedCubeMatrix_axis (w p q r : Bool) (ax : SignedEdgeAxis) (u v : Bool) :
    let a := signedAxisSource ax u v
    let b := signedAxisTarget ax u v
    signedCubeMatrix (P := P) (k := k) w p q r a b =
      (bif signedAxisKoszulNeg p q ax u v then Neg.neg else id)
        (Matrix.diagonal (fun σ : Arcs → Bool =>
          Web.chi ((resolution w (smoothingIndex p a.1.1) (smoothingIndex q a.1.2)
            (smoothingIndex r a.2)).Adm σ ∧
            σ (signedAxisActiveArc w ax) = σ (signedAxisCompanionArc ax)) *
            (P.r (σ (signedAxisActiveArc w ax)) : R))) := by
  cases ax
  · simpa [signedAxisSource, signedAxisTarget, signedAxisKoszulNeg,
      signedAxisActiveArc, signedAxisCompanionArc, smoothingIndex] using
      signedCube_first (P := P) (k := k) w p q r u v
  · simpa [signedAxisSource, signedAxisTarget, signedAxisKoszulNeg,
      signedAxisActiveArc, signedAxisCompanionArc, smoothingIndex] using
      signedCube_middle (P := P) (k := k) w p q r u v
  · simpa [signedAxisSource, signedAxisTarget, signedAxisKoszulNeg,
      signedAxisActiveArc, signedAxisCompanionArc, smoothingIndex] using
      signedCube_last (P := P) (k := k) w p q r u v

/-- Every entry of every signed R3 cube matrix (`16 × 64 = 1024` matrices) is diagonal. -/
theorem signedCubeMatrix_offDiagonal_zero (w p q r : Bool) (a b : (Bool × Bool) × Bool)
    (σ τ : Arcs → Bool) (h : σ ≠ τ) :
    signedCubeMatrix (P := P) (k := k) w p q r a b σ τ = 0 := by
  by_cases hs : SignedCubeStep a b
  · obtain ⟨ax, u, v, rfl, rfl⟩ := (signedCubeStep_iff_exists_axis a b).mp hs
    rw [signedCubeMatrix_axis]
    cases signedAxisKoszulNeg p q ax u v <;> simp [Matrix.diagonal_apply_ne _ h]
  · rw [signedCube_zero_of_no_step w p q r a b hs]
    rfl

/-- Every signed R3 cube matrix is symmetric (`M.transpose = M`). -/
theorem signedCubeMatrix_transpose (w p q r : Bool) (a b : (Bool × Bool) × Bool) :
    (signedCubeMatrix (P := P) (k := k) w p q r a b).transpose =
      signedCubeMatrix (P := P) (k := k) w p q r a b := by
  ext σ τ
  by_cases h : σ = τ
  · subst h; rfl
  · simp only [Matrix.transpose_apply]
    rw [signedCubeMatrix_offDiagonal_zero w p q r a b τ σ (Ne.symm h),
      signedCubeMatrix_offDiagonal_zero w p q r a b σ τ h]

/-- Every signed R3 cube matrix vanishes on states inadmissible in its source resolution. -/
theorem signedCubeMatrix_inadmissible_zero (w p q r : Bool) (a b : (Bool × Bool) × Bool)
    (σ τ : Arcs → Bool)
    (h : ¬ (resolution w (smoothingIndex p a.1.1) (smoothingIndex q a.1.2)
      (smoothingIndex r a.2)).Adm σ) :
    signedCubeMatrix (P := P) (k := k) w p q r a b σ τ = 0 := by
  by_cases hs : SignedCubeStep a b
  · obtain ⟨ax, u, v, rfl, rfl⟩ := (signedCubeStep_iff_exists_axis a b).mp hs
    rw [signedCubeMatrix_axis]
    by_cases hst : σ = τ
    · subst hst
      cases signedAxisKoszulNeg p q ax u v <;> simp [Web.chi, h]
    · cases signedAxisKoszulNeg p q ax u v <;> simp [Matrix.diagonal_apply_ne _ hst]
  · rw [signedCube_zero_of_no_step w p q r a b hs]
    rfl

/-- Self-entries and reversed-step entries vanish in every signed R3 cube differential. -/
theorem signedCube_d_self_and_rev_zero (w p q r : Bool) (a b : (Bool × Bool) × Bool) :
    (signedWord (P := P) (k := k) w p q r).complex.d
        (signedIndex w p q r a) (signedIndex w p q r a) = 0 ∧
      (SignedCubeStep b a →
        (signedWord (P := P) (k := k) w p q r).complex.d
          (signedIndex w p q r a) (signedIndex w p q r b) = 0) :=
  ⟨signedCube_d_zero_of_no_step w p q r a a (signedCubeStep_irrefl_asymm a a).1,
   fun h => signedCube_d_zero_of_no_step w p q r a b
     ((signedCubeStep_irrefl_asymm b a).2 h)⟩

/-- The inverse common cylinder matrix is strictly the transpose of the forward cylinder matrix. -/
theorem mixedCommonCylinder_inv_eq_transpose (w p q : Bool) (i : Fin 5) :
    (mixedCommonCylinder (P := P) (k := k) w p q i).inv.val =
      (mixedCommonCylinder (P := P) (k := k) w p q i).hom.val.transpose := by
  ext τ σ
  rw [Matrix.transpose_apply, mixedCommonCylinder_inv_apply, mixedCommonCylinder_hom_apply]

/-- Conjugating the identity foam by `mixedCommonCylinder` yields the identity foam on the
common matching object. -/
theorem mixedCommonCylinder_transport_id (w p q : Bool) (i : Fin 5) :
    (mixedCommonCylinder (P := P) (k := k) w p q i).hom ≫
        𝟙 (signedCubeObject w p q (!p) (mixedCommonBits w p q i)) ≫
        (mixedCommonCylinder w p q i).inv =
      𝟙 (⟨Fin 3, normalWeb i, mixedCommonDegree w p q i⟩ : FoamCat P k (Fin 3)) := by
  rw [Category.id_comp, Iso.hom_inv_id]

/-- Conjugation by `mixedCommonCylinder` is strictly functorial with respect to composition. -/
theorem mixedCommonCylinder_transport_comp (w p q : Bool) (i j l : Fin 5)
    (f : signedCubeObject (P := P) (k := k) w p q (!p) (mixedCommonBits w p q i) ⟶
      signedCubeObject w p q (!p) (mixedCommonBits w p q j))
    (g : signedCubeObject (P := P) (k := k) w p q (!p) (mixedCommonBits w p q j) ⟶
      signedCubeObject w p q (!p) (mixedCommonBits w p q l)) :
    (mixedCommonCylinder w p q i).hom ≫ (f ≫ g) ≫ (mixedCommonCylinder w p q l).inv =
      ((mixedCommonCylinder w p q i).hom ≫ f ≫ (mixedCommonCylinder w p q j).inv) ≫
        ((mixedCommonCylinder w p q j).hom ≫ g ≫ (mixedCommonCylinder w p q l).inv) := by
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The mixed reduced differential vanishes on all 19 non-step pairs `(i, j) : Fin 5 × Fin 5`,
and at the oriented coordinate `4` its outgoing rows (`q = true`) or incoming columns
(`q = false`) vanish identically. -/
theorem mixedReduced_d_oriented_vanishing (w p : Bool) (j : Fin 5) :
    (mixedReducedComplex (P := P) (k := k) w p true).d
        (mixedCommonIndex w p true 4) (mixedCommonIndex w p true j) = 0 ∧
      (mixedReducedComplex (P := P) (k := k) w p false).d
        (mixedCommonIndex w p false j) (mixedCommonIndex w p false 4) = 0 := by
  constructor
  · apply mixedReduced_d_zero
    revert w p j
    decide
  · apply mixedReduced_d_zero
    revert w p j
    decide

/-- **Section 2 Bundled Package:** unifies `ThreeMixedCoordinates`, `ThreeMixedCubeEdges`,
and `ThreeMixedCubeSupport`. -/
structure MixedCoordinatesCubePackage (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Bijective enumeration of each five-term mixed Gaussian reduction by `Fin 5`. -/
  indexBijective : ∀ w p q : Bool,
    Function.Bijective (mixedCommonIndex (P := P) (k := k) w p q)
  /-- Homological degree preservation under `mixedCommonIndex`. -/
  indexDeg : ∀ (w p q : Bool) (i : Fin 5),
    (mixedReducedComplex (P := P) (k := k) w p q).deg (mixedCommonIndex w p q i) =
      mixedCommonDegree w p q i
  /-- Global sign-reversal duality on `mixedCommonDegree`. -/
  degreeSignNegation : ∀ (w p q : Bool) (i : Fin 5),
    mixedCommonDegree w (!p) (!q) i = -mixedCommonDegree w p q i
  /-- Left-right word symmetry of `mixedCommonDegree`. -/
  degreeWordSymmetry : ∀ (p q : Bool) (i : Fin 5),
    mixedCommonDegree false (!p) q i = mixedCommonDegree true p q i
  /-- Uniform axis evaluation of all 12 forward edges across all 16 signed 3-cubes. -/
  axisEdgeFormula : ∀ (w p q r : Bool) (ax : SignedEdgeAxis) (u v : Bool),
    let a := signedAxisSource ax u v
    let b := signedAxisTarget ax u v
    signedCubeMatrix (P := P) (k := k) w p q r a b =
      (bif signedAxisKoszulNeg p q ax u v then Neg.neg else id)
        (Matrix.diagonal (fun σ : Arcs → Bool =>
          Web.chi ((resolution w (smoothingIndex p a.1.1) (smoothingIndex q a.1.2)
            (smoothingIndex r a.2)).Adm σ ∧
            σ (signedAxisActiveArc w ax) = σ (signedAxisCompanionArc ax)) *
            (P.r (σ (signedAxisActiveArc w ax)) : R)))
  /-- Off-edge vanishing on all 52 non-step pairs across all 16 signed 3-cubes. -/
  offEdgeVanishing : ∀ (w p q r : Bool) (a b : (Bool × Bool) × Bool),
    ¬ SignedCubeStep a b →
      signedCubeMatrix (P := P) (k := k) w p q r a b = 0 ∧
        (signedWord (P := P) (k := k) w p q r).complex.d
          (signedIndex w p q r a) (signedIndex w p q r b) = 0
  /-- Common nine-arc cylinder matrix evaluation and transpose duality. -/
  cylinderTransport : ∀ (w p q : Bool) (i j : Fin 5)
    (f : signedCubeObject (P := P) (k := k) w p q (!p) (mixedCommonBits w p q i) ⟶
      signedCubeObject w p q (!p) (mixedCommonBits w p q j)) (σ τ : Fin 3 → Bool),
    ((mixedCommonCylinder w p q i).hom ≫ f ≫ (mixedCommonCylinder w p q j).inv).val σ τ =
      f.val (mixedCommonExpand w p q i σ) (mixedCommonExpand w p q j τ)
  /-- Admissibility and injectivity of `mixedCommonExpand`. -/
  expandAdmInj : ∀ (w p q : Bool) (i : Fin 5),
    Function.Injective (mixedCommonExpand w p q i) ∧
      ∀ σ : Fin 3 → Bool,
        let b := mixedCommonMask w p q i
        (resolution w b.1.1 b.1.2 b.2).Adm (mixedCommonExpand w p q i σ)
  /-- Termwise cylinder comparison isomorphisms between the two mixed reductions. -/
  termwiseComparison : ∀ (p q : Bool) (i : Fin 5),
    (mixedReducedComplex (P := P) (k := k) true p q).X.X (mixedCommonIndex true p q i) ≅
      (mixedReducedComplex false (!p) q).X.X (mixedCommonIndex false (!p) q i)

/-- Canonical instance of `MixedCoordinatesCubePackage`. -/
def mixedCoordinatesCubePackage : MixedCoordinatesCubePackage P k where
  indexBijective := mixedCommonIndex_bijective
  indexDeg := mixedCommonIndex_deg
  degreeSignNegation := mixedCommonDegree_sign_negation
  degreeWordSymmetry := mixedCommonDegree_eq
  axisEdgeFormula := signedCubeMatrix_axis
  offEdgeVanishing w p q r a b h :=
    ⟨signedCube_zero_of_no_step w p q r a b h, signedCube_d_zero_of_no_step w p q r a b h⟩
  cylinderTransport := mixedCommonCylinder_transport_apply
  expandAdmInj w p q i := ⟨mixedCommonExpand_injective w p q i, mixedCommonExpand_adm w p q i⟩
  termwiseComparison := mixedTermwiseComparison

end MixedCoordinatesAndCube

/-! ## Section 3: Mixed-Sign R3 Schur Support, Ordinary Comparison & Schur Comparison -/

section MixedSchurAndComparison

/-- The unique coordinate pair `(i, j)` where word `w` with signs `(p, q, !p)` can acquire a
nonzero Schur correction. -/
def MixedWordCorner (w p q : Bool) (i j : Fin 5) : Prop :=
  if q then
    i = (if w then 3 else 2) ∧ j = mixedDegreeZeroTurnbacks (if w then p else !p) true
  else
    i = mixedDegreeZeroTurnbacks (if w then p else !p) false ∧ j = (if w then 3 else 2)

instance (w p q : Bool) (i j : Fin 5) : Decidable (MixedWordCorner w p q i j) := by
  cases q <;> unfold MixedWordCorner <;> dsimp <;> infer_instance

/-- **Exact Corner Disjointness & Union:** `MixedEitherCorner p q` is the disjoint union of the
left word's single Schur corner and the right word's single Schur corner. -/
theorem mixedEitherCorner_iff_disjoint_union (p q : Bool) (i j : Fin 5) :
    (MixedEitherCorner p q i j ↔
        MixedWordCorner true p q i j ∨ MixedWordCorner false (!p) q i j) ∧
      ¬ (MixedWordCorner true p q i j ∧ MixedWordCorner false (!p) q i j) := by
  decide +revert

/-- Exact corner counts: each word has `1` Schur corner, so `MixedEitherCorner` holds at
precisely `2` of the `25` entries (`23` off-corner entries). -/
theorem mixedCorner_counts (w p q : Bool) :
    ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        (fun x => MixedWordCorner w p q x.1 x.2)).card = 1 ∧
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        (fun x => MixedEitherCorner p q x.1 x.2)).card = 2 ∧
      ((Finset.univ : Finset (Fin 5 × Fin 5)).filter
        (fun x => ¬ MixedEitherCorner p q x.1 x.2)).card = 23 := by
  decide +revert

/-- Every word Schur corner is a supported degree-step pair (`deg j = deg i + 1`). -/
theorem mixedWordCorner_deg_step (w p q : Bool) (i j : Fin 5)
    (h : MixedWordCorner w p q i j) :
    mixedCommonDegree w p q j = mixedCommonDegree w p q i + 1 := by
  revert w p q i j h
  decide

/-- **Pure Ordinary-vs-Schur Exclusivity & Cross-Word Duality:**
1. At word `w`'s own Schur corner, `SignedCubeStep` fails (so the raw cube entry is zero and the
   reduced entry is purely Schur).
2. At the left word's Schur corner, the right word has an ordinary `SignedCubeStep` (and no Schur
   term); symmetrically, at the right word's Schur corner, the left word has an ordinary
   `SignedCubeStep`. -/
theorem mixedCorner_ordinary_schur_exclusivity (p q : Bool) (i j : Fin 5) :
    (∀ w : Bool, MixedWordCorner w p q i j →
        ¬ SignedCubeStep (mixedCommonBits w p q i) (mixedCommonBits w p q j)) ∧
      (MixedWordCorner true p q i j →
        SignedCubeStep (mixedCommonBits false (!p) q i) (mixedCommonBits false (!p) q j)) ∧
      (MixedWordCorner false (!p) q i j →
        SignedCubeStep (mixedCommonBits true p q i) (mixedCommonBits true p q j)) := by
  decide +revert

/-- `mixedEdgeSpec` returns `some _` if and only if `SignedCubeStep a b` holds. -/
theorem mixedEdgeSpec_isSome_iff (w p q : Bool) (a b : (Bool × Bool) × Bool) :
    (mixedEdgeSpec w p q a b).isSome ↔ SignedCubeStep a b := by
  decide +revert

/-- At a word's own Schur corner, both `mixedEdgeSpec` and `mixedOrdinaryCode` are `none`. -/
theorem mixedWordCorner_ordinaryCode_none (w p q : Bool) (i j : Fin 5) (σ : Fin 3 → Bool)
    (h : MixedWordCorner w p q i j) :
    mixedEdgeSpec w p q (mixedCommonBits w p q i) (mixedCommonBits w p q j) = none ∧
      mixedOrdinaryCode w p q i j σ = none := by
  revert w p q i j σ h
  decide

/-- **Coboundary Laws of `mixedComparisonNeg`:** `mixedComparisonNeg p q` is symmetric,
vanishes on the diagonal, and satisfies the `ℤ/2` cocycle identity. -/
theorem mixedComparisonNeg_coboundary (p q : Bool) (i j l : Fin 5) :
    mixedComparisonNeg p q i j = mixedComparisonNeg p q j i ∧
      mixedComparisonNeg p q i i = false ∧
      mixedComparisonNeg p q i l =
        (mixedComparisonNeg p q i j != mixedComparisonNeg p q j l) := by
  decide +revert

/-- **Fundamental Sign-Corner Equivalence:** on every supported degree-step pair
(`mixedCommonDegree true p q j = mixedCommonDegree true p q i + 1`), the comparison sign
`mixedComparisonNeg p q i j` is `true` (sign `-1`) IF AND ONLY IF `(i, j)` is one of the two
`MixedEitherCorner` positions! -/
theorem mixedComparisonNeg_iff_eitherCorner_of_step (p q : Bool) (i j : Fin 5)
    (hstep : mixedCommonDegree true p q j = mixedCommonDegree true p q i + 1) :
    mixedComparisonNeg p q i j = true ↔ MixedEitherCorner p q i j := by
  revert p q i j hstep
  decide

/-- At the all-oriented coordinate `4`, `mixedComparisonNeg p q 4 j` is `true` iff
`j = mixedDegreeZeroTurnbacks p q` (which never shares a degree step with `4` since both have
degree `0`). -/
theorem mixedComparisonNeg_oriented_step_false (p q : Bool) (i j : Fin 5)
    (hstep : mixedCommonDegree true p q j = mixedCommonDegree true p q i + 1)
    (h4 : i = 4 ∨ j = 4) :
    mixedComparisonNeg p q i j = false := by
  revert p q i j hstep h4
  decide

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

omit [Invertible (2 : R)] in
/-- Basic scalar evaluation laws for `mixedCodeScalar`. -/
theorem mixedCodeScalar_laws (neg c : Bool) :
    mixedCodeScalar P none = 0 ∧
      mixedCodeScalar P (some (false, c)) = (P.r c : R) ∧
      mixedCodeScalar P (some (true, c)) = -(P.r c : R) ∧
      mixedCodeScalar P (some (!neg, c)) = -mixedCodeScalar P (some (neg, c)) := by
  cases neg <;> simp [mixedCodeScalar]

omit [Invertible (2 : R)] in
/-- When `R` is nontrivial, `mixedCodeScalar P (some (neg, c))` is always a unit (hence nonzero). -/
theorem mixedCodeScalar_some_ne_zero [Nontrivial R] (neg c : Bool) :
    mixedCodeScalar P (some (neg, c)) ≠ 0 := by
  cases neg
  · simp [mixedCodeScalar]
  · simp [mixedCodeScalar]

/-- The common-coordinate mixed reduced differential vanishes on all 19 non-step pairs `(i, j)`. -/
theorem mixedReducedDiff_zero_of_deg_ne (w p q : Bool) (i j : Fin 5)
    (h : mixedCommonDegree w p q j ≠ mixedCommonDegree w p q i + 1) :
    mixedReducedDiff (P := P) (k := k) w p q i j = 0 := by
  rw [mixedReducedDiff, mixedReduced_d_zero w p q i j h, Limits.zero_comp, Limits.comp_zero]

/-- Unified off-corner reduction formula using `MixedWordCorner`. -/
theorem mixedReduced_d_off_wordCorner (w p q : Bool) (i j : Fin 5)
    (h : ¬ MixedWordCorner w p q i j) :
    (mixedReducedComplex (P := P) (k := k) w p q).d
        (mixedCommonIndex w p q i) (mixedCommonIndex w p q j) =
      (signedDeloopedComplex w p q (!p)).d
        (mixedCommonExpandedIndex w p q i) (mixedCommonExpandedIndex w p q j) := by
  cases q
  · exact mixedReduced_negativeMiddle_offCorner w p i j h
  · exact mixedReduced_positiveMiddle_offCorner w p i j h

/-- Complete 8×8 matrix evaluation of `mixedReducedDiff` at any off-corner position `(i, j)`:
it is strictly diagonal with diagonal entry `mixedCodeScalar P (mixedOrdinaryCode w p q i j σ)`. -/
theorem mixedReducedDiff_off_wordCorner_val (w p q : Bool) (i j : Fin 5)
    (h : ¬ MixedWordCorner w p q i j) (σ τ : Fin 3 → Bool) :
    (mixedReducedDiff (P := P) (k := k) w p q i j).val σ τ =
      if σ = τ then mixedCodeScalar P (mixedOrdinaryCode w p q i j σ) else 0 := by
  by_cases hst : σ = τ
  · subst hst
    simp only [↓reduceIte]
    have hoff : (if q then ¬ (i = (if w then 3 else 2) ∧
        j = mixedDegreeZeroTurnbacks (if w then p else !p) true)
      else ¬ (i = mixedDegreeZeroTurnbacks (if w then p else !p) false ∧
        j = (if w then 3 else 2))) := by
      cases q <;> simpa [MixedWordCorner] using h
    rw [mixedReducedDiff_off_corner w p q i j hoff σ σ, mixedCubeMatrix_common_diag_code]
  · simp only [hst, ↓reduceIte]
    exact normalHom_offDiagonal (mixedReducedDiff w p q i j) σ τ hst

/-- At a word's own Schur corner, the raw expanded differential vanishes identically, so
`mixedReducedDiff` is purely the negated Schur correction. -/
theorem mixedReducedDiff_at_wordCorner_pure_schur (w p q : Bool) (i j : Fin 5)
    (h : MixedWordCorner w p q i j) :
    (signedDeloopedComplex (P := P) (k := k) w p q (!p)).d
        (mixedCommonExpandedIndex w p q i) (mixedCommonExpandedIndex w p q j) = 0 := by
  rw [mixedExpandedEntry_eq_signedCubeArrow]
  have hnostep : ¬ SignedCubeStep (mixedCommonBits w p q i) (mixedCommonBits w p q j) :=
    (mixedCorner_ordinary_schur_exclusivity p q i j).1 w h
  have hz : signedCubeArrow (P := P) (k := k) w p q (!p)
      (mixedCommonBits w p q i) (mixedCommonBits w p q j) = 0 := by
    apply FoamCat.hom_ext
    rw [signedCubeArrow_val]
    exact mixedCube_zero_of_no_step w p q _ _ hnostep
  rw [hz, Limits.zero_comp, Limits.comp_zero]

/-- On all two-step pairs `(i, k)` of the mixed reduced differential in common coordinates,
the sum over all five intermediate vertices `j : Fin 5` vanishes (`d² = 0` in common charts). -/
theorem mixedReducedDiff_d_sq_zero (w p q : Bool) (i l : Fin 5) :
    (∑ j : Fin 5,
      mixedReducedDiff (P := P) (k := k) w p q i j ≫
        mixedReducedDiff (P := P) (k := k) w p q j l) = 0 := by
  have hsum :
      (∑ j : Fin 5,
        mixedReducedDiff (P := P) (k := k) w p q i j ≫
          mixedReducedDiff (P := P) (k := k) w p q j l) =
      (mixedReducedCylinder w p q i).hom ≫
        (∑ j : Fin 5,
          (mixedReducedComplex w p q).d (mixedCommonIndex w p q i) (mixedCommonIndex w p q j) ≫
            (mixedReducedComplex w p q).d (mixedCommonIndex w p q j) (mixedCommonIndex w p q l)) ≫
        (mixedReducedCylinder w p q l).inv := by
    simp only [mixedReducedDiff, Category.assoc, Iso.inv_hom_id_assoc,
      Preadditive.comp_sum, Preadditive.sum_comp]
  rw [hsum]
  have hreidx :
      (∑ j : Fin 5,
        (mixedReducedComplex (P := P) (k := k) w p q).d
            (mixedCommonIndex w p q i) (mixedCommonIndex w p q j) ≫
          (mixedReducedComplex w p q).d
            (mixedCommonIndex w p q j) (mixedCommonIndex w p q l)) =
      ((mixedReducedComplex w p q).d ≫ (mixedReducedComplex w p q).d)
        (mixedCommonIndex w p q i) (mixedCommonIndex w p q l) := by
    rw [Mat_.comp_apply]
    exact Equiv.sum_comp (mixedReducedCoordinates w p q) (fun m =>
      (mixedReducedComplex w p q).d (mixedCommonIndex w p q i) m ≫
        (mixedReducedComplex w p q).d m (mixedCommonIndex w p q l))
  rw [hreidx, (mixedReducedComplex w p q).d_comp_d]
  change (mixedReducedCylinder w p q i).hom ≫ 0 ≫ (mixedReducedCylinder w p q l).inv = 0
  simp only [Limits.zero_comp, Limits.comp_zero]

/-- **Explicit Two-Path Anticommutation (`d² = 0` via vertices `2` and `3`):** between any
extremal degree-`±2` vertex and any degree-`0` vertex, the two paths through the single turnbacks
`2` and `3` sum strictly to zero. -/
theorem mixedReducedDiff_two_path_cancel (w p q : Bool) (i l : Fin 5) :
    mixedReducedDiff (P := P) (k := k) w p q i 2 ≫
        mixedReducedDiff (P := P) (k := k) w p q 2 l +
      mixedReducedDiff (P := P) (k := k) w p q i 3 ≫
        mixedReducedDiff (P := P) (k := k) w p q 3 l = 0 := by
  have hsq := mixedReducedDiff_d_sq_zero (P := P) (k := k) w p q i l
  have h0 : mixedReducedDiff (P := P) (k := k) w p q i 0 ≫
      mixedReducedDiff (P := P) (k := k) w p q 0 l = 0 := by
    by_cases h1 : mixedCommonDegree w p q 0 = mixedCommonDegree w p q i + 1
    · have h2 : mixedCommonDegree w p q l ≠ mixedCommonDegree w p q 0 + 1 := by
        clear hsq; revert w p q i l h1; decide
      rw [mixedReducedDiff_zero_of_deg_ne w p q 0 l h2, Limits.comp_zero]
    · rw [mixedReducedDiff_zero_of_deg_ne w p q i 0 h1, Limits.zero_comp]
  have h1 : mixedReducedDiff (P := P) (k := k) w p q i 1 ≫
      mixedReducedDiff (P := P) (k := k) w p q 1 l = 0 := by
    by_cases ha : mixedCommonDegree w p q 1 = mixedCommonDegree w p q i + 1
    · have hb : mixedCommonDegree w p q l ≠ mixedCommonDegree w p q 1 + 1 := by
        clear hsq h0; revert w p q i l ha; decide
      rw [mixedReducedDiff_zero_of_deg_ne w p q 1 l hb, Limits.comp_zero]
    · rw [mixedReducedDiff_zero_of_deg_ne w p q i 1 ha, Limits.zero_comp]
  have h4 : mixedReducedDiff (P := P) (k := k) w p q i 4 ≫
      mixedReducedDiff (P := P) (k := k) w p q 4 l = 0 := by
    by_cases ha : mixedCommonDegree w p q 4 = mixedCommonDegree w p q i + 1
    · have hb : mixedCommonDegree w p q l ≠ mixedCommonDegree w p q 4 + 1 := by
        clear hsq h0 h1; revert w p q i l ha; decide
      rw [mixedReducedDiff_zero_of_deg_ne w p q 4 l hb, Limits.comp_zero]
    · rw [mixedReducedDiff_zero_of_deg_ne w p q i 4 ha, Limits.zero_comp]
  rw [Fin.sum_univ_five, h0, h1, h4, zero_add, zero_add, add_zero] at hsq
  exact hsq

/-- Explicit evaluation of `mixedSignedTermwiseComparison`: it equals `+mixedTermwiseComparison`
on the 4 coordinates `i ≠ mixedDegreeZeroTurnbacks p q` and `-mixedTermwiseComparison` on the
unique degree-zero length-two matching coordinate. -/
theorem mixedSignedTermwiseComparison_sign_dichotomy (p q : Bool) (i : Fin 5) :
    (i ≠ mixedDegreeZeroTurnbacks p q →
        mixedSignedTermwiseComparison (P := P) (k := k) p q i =
          mixedTermwiseComparison p q i) ∧
      (i = mixedDegreeZeroTurnbacks p q →
        (mixedSignedTermwiseComparison (P := P) (k := k) p q i).hom =
            -(mixedTermwiseComparison p q i).hom ∧
          (mixedSignedTermwiseComparison (P := P) (k := k) p q i).inv =
            -(mixedTermwiseComparison p q i).inv) := by
  constructor
  · intro hne
    have hb : (i == mixedDegreeZeroTurnbacks p q) = false := beq_false_of_ne hne
    simp [mixedSignedTermwiseComparison, mixedTermwiseComparison, hb]
  · intro heq
    have hb : (i == mixedDegreeZeroTurnbacks p q) = true := beq_iff_eq.mpr heq
    simp [mixedSignedTermwiseComparison, mixedTermwiseComparison, hb,
      Preadditive.comp_neg, Preadditive.neg_comp]

/-- Both two-step mixed Gaussian reductions are strict deformation retracts (`inv ≫ hom = 𝟙`). -/
theorem mixedReductionEquiv_strict_retract (w p q : Bool) :
    (mixedReductionEquiv (P := P) (k := k) w p q).inv ≫
        (mixedReductionEquiv w p q).hom =
      𝟙 (mixedReducedComplex w p q) := by
  apply hequiv_iso_trans_retract (signedDeloopIso w p q (!p))
  exact hequiv_trans_retract (mixedFirstCancellation w p q).homotopyEquiv
    (mixedSecondCancellation w p q).homotopyEquiv
    (splitPivot_retract _) (splitPivot_retract _)

/-- **Mixed Round-Trip Projector Identities:** `mixedEquiv.hom ≫ mixedEquiv.inv` and
`mixedEquiv.inv ≫ mixedEquiv.hom` equal the left and right Gaussian retraction projectors on
the nose. -/
theorem mixedEquiv_roundtrip_projectors (p q : Bool) :
    (mixedEquiv (P := P) (k := k) p q).hom ≫ (mixedEquiv p q).inv =
        (mixedReductionEquiv true p q).hom ≫ (mixedReductionEquiv true p q).inv ∧
      (mixedEquiv (P := P) (k := k) p q).inv ≫ (mixedEquiv p q).hom =
        (mixedReductionEquiv false (!p) q).hom ≫ (mixedReductionEquiv false (!p) q).inv :=
  ⟨bridge_hom_inv_eq_projector (mixedReductionEquiv true p q) (mixedReductionEquiv false (!p) q)
      (mixedReducedIso p q) (mixedReductionEquiv_strict_retract false (!p) q),
   bridge_inv_hom_eq_projector (mixedReductionEquiv true p q) (mixedReductionEquiv false (!p) q)
      (mixedReducedIso p q) (mixedReductionEquiv_strict_retract true p q)⟩

/-- Both round-trip endomorphisms of `mixedEquiv p q` are strictly idempotent. -/
theorem mixedEquiv_projector_idempotent (p q : Bool) :
    ((mixedEquiv (P := P) (k := k) p q).hom ≫ (mixedEquiv p q).inv) ≫
        ((mixedEquiv p q).hom ≫ (mixedEquiv p q).inv) =
      (mixedEquiv p q).hom ≫ (mixedEquiv p q).inv ∧
    ((mixedEquiv (P := P) (k := k) p q).inv ≫ (mixedEquiv p q).hom) ≫
        ((mixedEquiv p q).inv ≫ (mixedEquiv p q).hom) =
      (mixedEquiv p q).inv ≫ (mixedEquiv p q).hom :=
  bridge_projector_idempotent (mixedReductionEquiv true p q) (mixedReductionEquiv false (!p) q)
    (mixedReducedIso p q) (mixedReductionEquiv_strict_retract true p q)
    (mixedReductionEquiv_strict_retract false (!p) q)

/-- **Strict von Neumann Regularity of `mixedEquiv`:** both directions are exact generalized
inverses of each other (`hom ≫ inv ≫ hom = hom` and `inv ≫ hom ≫ inv = inv`). -/
theorem mixedEquiv_vonNeumann_regular (p q : Bool) :
    (mixedEquiv (P := P) (k := k) p q).hom ≫ (mixedEquiv p q).inv ≫ (mixedEquiv p q).hom =
        (mixedEquiv p q).hom ∧
      (mixedEquiv (P := P) (k := k) p q).inv ≫ (mixedEquiv p q).hom ≫ (mixedEquiv p q).inv =
        (mixedEquiv p q).inv :=
  bridge_vonNeumann_regular (mixedReductionEquiv true p q) (mixedReductionEquiv false (!p) q)
    (mixedReducedIso p q) (mixedReductionEquiv_strict_retract true p q)
    (mixedReductionEquiv_strict_retract false (!p) q)

/-- **Mixed Compression Coherence:** compressing `mixedEquiv p q` along the two Gaussian
retractions recovers `mixedReducedIso p q` on the nose. -/
theorem mixedEquiv_compression_coherence (p q : Bool) :
    (mixedReductionEquiv (P := P) (k := k) true p q).inv ≫
        (mixedEquiv p q).hom ≫ (mixedReductionEquiv false (!p) q).hom =
      (mixedReducedIso p q).hom ∧
    (mixedReductionEquiv (P := P) (k := k) false (!p) q).inv ≫
        (mixedEquiv p q).inv ≫ (mixedReductionEquiv true p q).hom =
      (mixedReducedIso p q).inv :=
  bridge_compression (mixedReductionEquiv true p q) (mixedReductionEquiv false (!p) q)
    (mixedReducedIso p q) (mixedReductionEquiv_strict_retract true p q)
    (mixedReductionEquiv_strict_retract false (!p) q)

/-- All four intertwining squares between `mixedEquiv p q`, `mixedReductionEquiv`, and
`mixedReducedIso p q`. -/
theorem mixedEquiv_intertwine (p q : Bool) :
    ((mixedEquiv (P := P) (k := k) p q).hom ≫ (mixedReductionEquiv false (!p) q).hom =
        (mixedReductionEquiv true p q).hom ≫ (mixedReducedIso p q).hom) ∧
      ((mixedEquiv (P := P) (k := k) p q).inv ≫ (mixedReductionEquiv true p q).hom =
        (mixedReductionEquiv false (!p) q).hom ≫ (mixedReducedIso p q).inv) ∧
      ((mixedReductionEquiv (P := P) (k := k) true p q).inv ≫ (mixedEquiv p q).hom =
        (mixedReducedIso p q).hom ≫ (mixedReductionEquiv false (!p) q).inv) ∧
      ((mixedReductionEquiv (P := P) (k := k) false (!p) q).inv ≫ (mixedEquiv p q).inv =
        (mixedReducedIso p q).inv ≫ (mixedReductionEquiv true p q).inv) :=
  bridge_intertwine (mixedReductionEquiv true p q) (mixedReductionEquiv false (!p) q)
    (mixedReducedIso p q) (mixedReductionEquiv_strict_retract true p q)
    (mixedReductionEquiv_strict_retract false (!p) q)

/-- **Section 3 Bundled Package:** unifies `ThreeMixedSchurSupport`,
`ThreeMixedOrdinaryComparison`, and `ThreeMixedSchurComparison`. -/
structure MixedSchurComparisonPackage (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Exact incoming Schur support for a positive middle crossing (`q = true`). -/
  positiveSchurSupport : ∀ (w p : Bool) (i j : Fin 5),
    (SignedCubeStep (mixedCommonBits w p true i) ((!p, true), p) ∧
      SignedCubeStep (mixedIncomingBits p true) (mixedCommonBits w p true j)) ↔
      MixedWordCorner w p true i j
  /-- Exact outgoing Schur support for a negative middle crossing (`q = false`). -/
  negativeSchurSupport : ∀ (w p : Bool) (i j : Fin 5),
    (SignedCubeStep (mixedCommonBits w p false i) (mixedOutgoingBits p false) ∧
      SignedCubeStep ((!p, false), p) (mixedCommonBits w p false j)) ↔
      MixedWordCorner w p false i j
  /-- Disjoint union decomposition of `MixedEitherCorner` into the left and right word corners. -/
  cornerDisjointUnion : ∀ (p q : Bool) (i j : Fin 5),
    (MixedEitherCorner p q i j ↔
        MixedWordCorner true p q i j ∨ MixedWordCorner false (!p) q i j) ∧
      ¬ (MixedWordCorner true p q i j ∧ MixedWordCorner false (!p) q i j)
  /-- Off-corner equality of the actual mixed reduced differential matrices. -/
  offCornerCompare : ∀ (p q : Bool) (i j : Fin 5),
    ¬ MixedEitherCorner p q i j →
      (mixedReducedDiff (P := P) (k := k) true p q i j).val =
        (mixedReducedDiff (P := P) (k := k) false (!p) q i j).val
  /-- Full signed comparison across all 25 entries (including both Schur corners). -/
  fullSignedCompare : ∀ (p q : Bool) (i j : Fin 5),
    (mixedReducedDiff (P := P) (k := k) true p q i j).val =
      bif mixedComparisonNeg p q i j then
        -(mixedReducedDiff (P := P) (k := k) false (!p) q i j).val
      else (mixedReducedDiff (P := P) (k := k) false (!p) q i j).val
  /-- On every degree-step pair, `mixedComparisonNeg` is `true` iff `MixedEitherCorner` holds. -/
  negIffCornerOnStep : ∀ (p q : Bool) (i j : Fin 5),
    mixedCommonDegree true p q j = mixedCommonDegree true p q i + 1 →
      (mixedComparisonNeg p q i j = true ↔ MixedEitherCorner p q i j)
  /-- Explicit two-path `d² = 0` anticommutation through vertices `2` and `3`. -/
  twoPathCancel : ∀ (w p q : Bool) (i l : Fin 5),
    mixedReducedDiff (P := P) (k := k) w p q i 2 ≫
        mixedReducedDiff (P := P) (k := k) w p q 2 l +
      mixedReducedDiff (P := P) (k := k) w p q i 3 ≫
        mixedReducedDiff (P := P) (k := k) w p q 3 l = 0
  /-- Explicit chain-homotopy equivalence between the 8-vertex mixed braid cubes. -/
  equiv : ∀ p q : Bool,
    Cx.HEquiv (signedWord (P := P) (k := k) true p q (!p)).complex
      (signedWord (P := P) (k := k) false (!p) q (!!p)).complex
  /-- Strict deformation retract identities for all mixed Gaussian reductions. -/
  strictRetract : ∀ w p q : Bool,
    (mixedReductionEquiv (P := P) (k := k) w p q).inv ≫
        (mixedReductionEquiv (P := P) (k := k) w p q).hom =
      𝟙 (mixedReducedComplex (P := P) (k := k) w p q)
  /-- Compression coherence: compressing `equiv p q` along both strict Gaussian retractions
  recovers `mixedReducedIso p q` on the nose. -/
  compressionCoherence : ∀ p q : Bool,
    (mixedReductionEquiv (P := P) (k := k) true p q).inv ≫
        (equiv p q).hom ≫ (mixedReductionEquiv (P := P) (k := k) false (!p) q).hom =
      (mixedReducedIso (P := P) (k := k) p q).hom ∧
    (mixedReductionEquiv (P := P) (k := k) false (!p) q).inv ≫
        (equiv p q).inv ≫ (mixedReductionEquiv (P := P) (k := k) true p q).hom =
      (mixedReducedIso (P := P) (k := k) p q).inv
  /-- Strict von Neumann regularity of `mixedEquiv p q` for all four mixed sign pairs. -/
  vonNeumann : ∀ p q : Bool,
    (equiv p q).hom ≫ (equiv p q).inv ≫ (equiv p q).hom = (equiv p q).hom ∧
      (equiv p q).inv ≫ (equiv p q).hom ≫ (equiv p q).inv = (equiv p q).inv

/-- Canonical instance of `MixedSchurComparisonPackage`. -/
def mixedSchurComparisonPackage : MixedSchurComparisonPackage P k where
  positiveSchurSupport w p i j := mixedPositiveSchur_support w p i j
  negativeSchurSupport w p i j := mixedNegativeSchur_support w p i j
  cornerDisjointUnion := mixedEitherCorner_iff_disjoint_union
  offCornerCompare := mixedReducedDiff_compare_off_corners
  fullSignedCompare := mixedReducedDiff_signed_compare
  negIffCornerOnStep := mixedComparisonNeg_iff_eitherCorner_of_step
  twoPathCancel := mixedReducedDiff_two_path_cancel
  equiv := mixedEquiv
  strictRetract := mixedReductionEquiv_strict_retract
  compressionCoherence := mixedEquiv_compression_coherence
  vonNeumann := mixedEquiv_vonNeumann_regular

end MixedSchurAndComparison

/-! ## Section 4: Mixed-Sign R3 Oriented Normalization & Cross-Sign Duality -/

section CrossSignNormalization

/-- Explicit six-element classifier for all height-compatible signed R3 crossing triples. -/
inductive CompatibleR3SignClass : Type
  /-- All three crossings positive: `(true, true, true)`. -/
  | allPositive
  /-- All three crossings negative: `(false, false, false)`. -/
  | allNegative
  /-- Mixed outer signs `(p, q, !p)` for any `p, q : Bool` (four configurations). -/
  | mixed (p q : Bool)
  deriving DecidableEq, Repr

/-- The underlying crossing-sign triple `(p, q, r)` of a `CompatibleR3SignClass`. -/
def CompatibleR3SignClass.triple : CompatibleR3SignClass → Bool × Bool × Bool
  | .allPositive => (true, true, true)
  | .allNegative => (false, false, false)
  | .mixed p q => (p, q, !p)

/-- Global sign reversal on `CompatibleR3SignClass` (`(p, q, r) ↦ (!p, !q, !r)`). -/
def CompatibleR3SignClass.negate : CompatibleR3SignClass → CompatibleR3SignClass
  | .allPositive => .allNegative
  | .allNegative => .allPositive
  | .mixed p q => .mixed (!p) (!q)

/-- Outer-crossing swap on `CompatibleR3SignClass` (`(p, q, r) ↦ (r, q, p)`), matching the
transition from `leftSigned p q r` to `rightSigned p q r`. -/
def CompatibleR3SignClass.swapOuter : CompatibleR3SignClass → CompatibleR3SignClass
  | .allPositive => .allPositive
  | .allNegative => .allNegative
  | .mixed p q => .mixed (!p) q

/-- Both `negate` and `swapOuter` are involutions that commute with each other and match
componentwise boolean operations on `triple`. -/
theorem compatibleR3SignClass_symmetries (c : CompatibleR3SignClass) :
    c.negate.negate = c ∧
      c.swapOuter.swapOuter = c ∧
      c.negate.swapOuter = c.swapOuter.negate ∧
      c.negate.triple = (!c.triple.1, !c.triple.2.1, !c.triple.2.2) ∧
      c.swapOuter.triple = (c.triple.2.2, c.triple.2.1, c.triple.1) := by
  cases c with
  | allPositive => simp [CompatibleR3SignClass.negate, CompatibleR3SignClass.swapOuter,
      CompatibleR3SignClass.triple]
  | allNegative => simp [CompatibleR3SignClass.negate, CompatibleR3SignClass.swapOuter,
      CompatibleR3SignClass.triple]
  | mixed p q => cases p <;> cases q <;>
      simp [CompatibleR3SignClass.negate, CompatibleR3SignClass.swapOuter,
        CompatibleR3SignClass.triple]

/-- Every `CompatibleR3SignClass` yields a height-compatible triple. -/
theorem compatibleR3SignClass_compatible (c : CompatibleR3SignClass) :
    MovieTool.R3Input.Compatible c.triple.1 c.triple.2.1 c.triple.2.2 := by
  cases c with
  | allPositive => decide
  | allNegative => decide
  | mixed p q => cases p <;> cases q <;> decide

/-- A crossing triple `(p, q, r)` is height-compatible iff it is uniform positive, uniform
negative, or has complementary outer signs `r = !p`. -/
theorem compatible_iff_uniform_or_mixed (p q r : Bool) :
    MovieTool.R3Input.Compatible p q r ↔
      (p = true ∧ q = true ∧ r = true) ∨
        (p = false ∧ q = false ∧ r = false) ∨
        r = !p := by
  decide +revert

/-- Height compatibility is preserved under both global sign reversal and outer-crossing swap,
and excludes exactly the two alternating triples `(true, false, true)` and
`(false, true, false)`. -/
theorem compatible_symmetry_and_exclusion (p q r : Bool) :
    (MovieTool.R3Input.Compatible (!p) (!q) (!r) ↔ MovieTool.R3Input.Compatible p q r) ∧
      (MovieTool.R3Input.Compatible r q p ↔ MovieTool.R3Input.Compatible p q r) ∧
      (¬ MovieTool.R3Input.Compatible p q r ↔
        (p = true ∧ q = false ∧ r = true) ∨ (p = false ∧ q = true ∧ r = false)) := by
  decide +revert

/-- Exact `6 + 2 = 8` partition of `Bool × Bool × Bool` by `MovieTool.R3Input.Compatible`. -/
theorem compatible_counts :
    ((Finset.univ : Finset (Bool × Bool × Bool)).filter
        (fun t => MovieTool.R3Input.Compatible t.1 t.2.1 t.2.2)).card = 6 ∧
      ((Finset.univ : Finset (Bool × Bool × Bool)).filter
        (fun t => ¬ MovieTool.R3Input.Compatible t.1 t.2.1 t.2.2)).card = 2 := by
  decide

/-- Classify any height-compatible triple `(p, q, r)` into `CompatibleR3SignClass`. -/
def classifyCompatible (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r) :
    CompatibleR3SignClass :=
  match p, q, r, h with
  | true, true, true, _ => .allPositive
  | false, false, false, _ => .allNegative
  | false, false, true, _ => .mixed false false
  | false, true, true, _ => .mixed false true
  | true, false, false, _ => .mixed true false
  | true, true, false, _ => .mixed true true
  | true, false, true, h =>
      ((by decide : ¬ MovieTool.R3Input.Compatible true false true) h).elim
  | false, true, false, h =>
      ((by decide : ¬ MovieTool.R3Input.Compatible false true false) h).elim

/-- `classifyCompatible` and `CompatibleR3SignClass.triple` form an exact bijection between
`CompatibleR3SignClass` and the six height-compatible triples. -/
theorem classifyCompatible_bijection :
    (∀ c : CompatibleR3SignClass,
      classifyCompatible c.triple.1 c.triple.2.1 c.triple.2.2
        (compatibleR3SignClass_compatible c) = c) ∧
    (∀ (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r),
      (classifyCompatible p q r h).triple = (p, q, r)) := by
  constructor
  · intro c
    cases c with
    | allPositive => rfl
    | allNegative => rfl
    | mixed p q => cases p <;> cases q <;> rfl
  · intro p q r h
    cases p <;> cases q <;> cases r
    all_goals first | rfl | exact ((by decide : ¬ MovieTool.R3Input.Compatible _ _ _) h).elim

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- `MovieTool.R3Input.orientedState` is injective and preserves all three boundary colours. -/
theorem orientedState_boundary_and_injective :
    (∀ σ : Fin 3 → Bool, boundary (MovieTool.R3Input.orientedState σ) = σ) ∧
      Function.Injective MovieTool.R3Input.orientedState := by
  constructor
  · intro σ
    funext c
    fin_cases c <;> rfl
  · intro σ τ h
    funext c
    exact congrFun h (.inr c)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- **Complete Admissibility Characterization of `orientedObject`:** a nine-arc colouring
`s : Arcs → Bool` is admissible in `orientedObject.web` IF AND ONLY IF `s = orientedState σ`
for a (necessarily unique) boundary colouring `σ : Fin 3 → Bool` (namely `boundary s`). -/
theorem orientedObject_adm_iff (s : Arcs → Bool) :
    (MovieTool.R3Input.orientedObject (P := P) (k := k)).web.Adm s ↔
      s = MovieTool.R3Input.orientedState (boundary s) := by
  constructor
  · intro hadm
    have h1 : ∀ a : Arcs,
        (∀ i : Fin 3, (if i = 2 then Sum.inr i else .inl (.inl i)) ≠ a) →
          s (successor true false false false a) = s a := by
      simpa [Web.Adm, MovieTool.R3Input.orientedObject, resolution_out, resolution_next,
        Set.mem_range] using hadm
    have h00 := h1 (.inl (.inr 0)) (by decide)
    have h01 := h1 (.inl (.inr 1)) (by decide)
    have h02 := h1 (.inl (.inr 2)) (by decide)
    have h10 := h1 (.inr 0) (by decide)
    have h11 := h1 (.inr 1) (by decide)
    have h22 := h1 (.inl (.inl 2)) (by decide)
    simp only [successor, smoothing] at h00 h01 h02 h10 h11 h22
    funext a
    rcases a with ((i | i) | i) <;> fin_cases i
    all_goals simp [MovieTool.R3Input.orientedState, boundary] at *
    all_goals simp_all
  · intro heq
    rw [heq]
    exact MovieTool.R3Input.orientedState_adm (boundary s)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Explicit bijection between boundary colourings `Fin 3 → Bool` and admissible states of
`orientedObject.web`. -/
def orientedObjectAdmEquiv :
    (Fin 3 → Bool) ≃
      {s : Arcs → Bool // (MovieTool.R3Input.orientedObject (P := P) (k := k)).web.Adm s} where
  toFun σ := ⟨MovieTool.R3Input.orientedState σ, MovieTool.R3Input.orientedState_adm σ⟩
  invFun s := boundary s.val
  left_inv := orientedState_boundary_and_injective.1
  right_inv s := Subtype.ext ((orientedObject_adm_iff (P := P) (k := k) s.val).mp s.property).symm

open Classical in
omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- Exact admissible-state cardinality of `orientedObject.web`: precisely `8` admissible states. -/
theorem orientedObject_adm_card :
    Fintype.card {s : Arcs → Bool //
      (MovieTool.R3Input.orientedObject (P := P) (k := k)).web.Adm s} = 8 := by
  rw [← Fintype.card_congr (orientedObjectAdmEquiv (P := P) (k := k))]
  decide

/-- Both two-step negative Gaussian reductions are strict deformation retracts (`inv ≫ hom = 𝟙`). -/
theorem negativeReductionEquiv_strict_retract (w : Bool) :
    (negativeReductionEquiv (P := P) (k := k) w).inv ≫ (negativeReductionEquiv w).hom =
      𝟙 (negativeReducedComplex w) := by
  apply hequiv_trans_retract
  · exact hequiv_iso_trans_retract (deloopIso w false)
      (negativeFirstCancellation w).homotopyEquiv (splitPivot_retract _)
  · exact splitPivot_retract _

/-- Strict von Neumann regularity and projector idempotency of `negativeEquiv`. -/
theorem negativeEquiv_algebraic_laws :
    (negativeHom (P := P) (k := k) ≫ negativeInv ≫ negativeHom = negativeHom ∧
      negativeInv (P := P) (k := k) ≫ negativeHom ≫ negativeInv = negativeInv) ∧
    ((negativeHom (P := P) (k := k) ≫ negativeInv) ≫ (negativeHom ≫ negativeInv) =
        negativeHom ≫ negativeInv ∧
      (negativeInv (P := P) (k := k) ≫ negativeHom) ≫ (negativeInv ≫ negativeHom) =
        negativeInv ≫ negativeHom) :=
  ⟨bridge_vonNeumann_regular (negativeReductionEquiv true) (negativeReductionEquiv false)
      negativeReducedIso (negativeReductionEquiv_strict_retract true)
      (negativeReductionEquiv_strict_retract false),
   bridge_projector_idempotent (negativeReductionEquiv true) (negativeReductionEquiv false)
      negativeReducedIso (negativeReductionEquiv_strict_retract true)
      (negativeReductionEquiv_strict_retract false)⟩

/-- Strict von Neumann regularity and projector idempotency of `mixedPrimitive p q`. -/
theorem mixedPrimitive_algebraic_laws (p q : Bool) :
    ((mixedPrimitive (P := P) (k := k) p q).hom ≫
        (mixedPrimitive p q).inv ≫ (mixedPrimitive p q).hom = (mixedPrimitive p q).hom ∧
      (mixedPrimitive (P := P) (k := k) p q).inv ≫
        (mixedPrimitive p q).hom ≫ (mixedPrimitive p q).inv = (mixedPrimitive p q).inv) ∧
    (((mixedPrimitive (P := P) (k := k) p q).hom ≫ (mixedPrimitive p q).inv) ≫
        ((mixedPrimitive p q).hom ≫ (mixedPrimitive p q).inv) =
        (mixedPrimitive p q).hom ≫ (mixedPrimitive p q).inv ∧
      ((mixedPrimitive (P := P) (k := k) p q).inv ≫ (mixedPrimitive p q).hom) ≫
        ((mixedPrimitive p q).inv ≫ (mixedPrimitive p q).hom) =
        (mixedPrimitive p q).inv ≫ (mixedPrimitive p q).hom) := by
  cases p
  · exact ⟨mixedEquiv_vonNeumann_regular false q, mixedEquiv_projector_idempotent false q⟩
  · exact ⟨mixedEquiv_vonNeumann_regular true q, mixedEquiv_projector_idempotent true q⟩

/-- **Uniform Explicit Signed R3 Equivalence Dispatcher:** assigns an explicit chain-homotopy
equivalence `(leftSigned p q r).complex ≃ (rightSigned p q r).complex` to EVERY height-compatible
triple `(p, q, r)` (covering positive, negative, and all four mixed configurations). -/
def signedR3Equiv (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r) :
    Cx.HEquiv (MovieTool.R3Input.leftSigned (P := P) (k := k) p q r).complex
      (MovieTool.R3Input.rightSigned p q r).complex :=
  match p, q, r, h with
  | false, false, false, _ => negativeEquiv
  | false, false, true, _ => mixedPrimitive false false
  | false, true, false, h => ((by decide : ¬ MovieTool.R3Input.Compatible false true false) h).elim
  | false, true, true, _ => mixedPrimitive false true
  | true, false, false, _ => mixedPrimitive true false
  | true, false, true, h => ((by decide : ¬ MovieTool.R3Input.Compatible true false true) h).elim
  | true, true, false, _ => mixedPrimitive true true
  | true, true, true, _ => positiveEquiv

/-- On all six height-compatible triples, BOTH `forwardEntry` and `backwardEntry` of
`signedR3Equiv p q r h` are strictly `𝟙 orientedObject`. -/
theorem signedR3Equiv_entries_id (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r) :
    MovieTool.R3Input.forwardEntry (signedR3Equiv (P := P) (k := k) p q r h).hom =
        𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) ∧
      MovieTool.R3Input.backwardEntry (signedR3Equiv (P := P) (k := k) p q r h).inv =
        𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) := by
  cases p <;> cases q <;> cases r
  · exact ⟨negative_forwardEntry_id, negative_backwardEntry_id⟩
  · exact ⟨mixedForward_entry_id false false, mixedBackward_entry_id false false⟩
  · exact ((by decide : ¬ MovieTool.R3Input.Compatible false true false) h).elim
  · exact ⟨mixedForward_entry_id false true, mixedBackward_entry_id false true⟩
  · exact ⟨mixedForward_entry_id true false, mixedBackward_entry_id true false⟩
  · exact ((by decide : ¬ MovieTool.R3Input.Compatible true false true) h).elim
  · exact ⟨mixedForward_entry_id true true, mixedBackward_entry_id true true⟩
  · exact ⟨positive_forwardEntry_id, positive_backwardEntry_id⟩

/-- **Cross-Sign Oriented Block Identity:** the forward and backward oriented blocks of every
mixed-sign R3 equivalence coincide strictly with those of `positiveEquiv` and `negativeEquiv`
(all equal to `𝟙 orientedObject`). -/
theorem crossSign_oriented_blocks_agree (p q : Bool) :
    MovieTool.R3Input.forwardEntry (mixedPrimitive (P := P) (k := k) p q).hom =
        MovieTool.R3Input.forwardEntry (p := true) (q := true) (r := true)
          (positiveHom (P := P) (k := k)) ∧
      MovieTool.R3Input.backwardEntry (mixedPrimitive (P := P) (k := k) p q).inv =
        MovieTool.R3Input.backwardEntry (p := true) (q := true) (r := true)
          (positiveInv (P := P) (k := k)) ∧
      MovieTool.R3Input.forwardEntry (mixedPrimitive (P := P) (k := k) p q).hom =
        MovieTool.R3Input.forwardEntry (p := false) (q := false) (r := false)
          (negativeHom (P := P) (k := k)) ∧
      MovieTool.R3Input.backwardEntry (mixedPrimitive (P := P) (k := k) p q).inv =
        MovieTool.R3Input.backwardEntry (p := false) (q := false) (r := false)
          (negativeInv (P := P) (k := k)) := by
  rw [mixedForward_entry_id, mixedBackward_entry_id,
    positive_forwardEntry_id, positive_backwardEntry_id,
    negative_forwardEntry_id, negative_backwardEntry_id]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Uniform `+1` forward and backward oriented coefficients for ALL six height-compatible signed
R3 equivalences. -/
theorem signedR3Equiv_coefficients (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r)
    (σ : Fin 3 → Bool) :
    MovieTool.R3Input.forwardCoefficient (signedR3Equiv (P := P) (k := k) p q r h).hom σ = 1 ∧
      MovieTool.R3Input.backwardCoefficient
        (signedR3Equiv (P := P) (k := k) p q r h).inv σ = 1 := by
  have hid := signedR3Equiv_entries_id (P := P) (k := k) p q r h
  constructor
  · rw [MovieTool.R3Input.forwardCoefficient, hid.1]
    exact MovieTool.R3Input.oriented_identity_coefficient σ
  · rw [MovieTool.R3Input.backwardCoefficient, hid.2]
    exact MovieTool.R3Input.oriented_identity_coefficient σ

/-- Every `signedR3Equiv p q r h` satisfies `MovieTool.R3Input.OrientedNormalization`. -/
theorem signedR3Equiv_orientedNormalization (p q r : Bool)
    (h : MovieTool.R3Input.Compatible p q r) :
    MovieTool.R3Input.OrientedNormalization (signedR3Equiv (P := P) (k := k) p q r h) :=
  ⟨fun σ => (signedR3Equiv_coefficients p q r h σ).1,
   fun σ => (signedR3Equiv_coefficients p q r h σ).2⟩

/-- Explicit Kronecker-delta evaluation on `(orientedState σ, orientedState τ)` for all six
height-compatible signed R3 equivalences. -/
theorem signedR3Equiv_oriented_matrix (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r)
    (σ τ : Fin 3 → Bool) :
    (MovieTool.R3Input.forwardEntry (signedR3Equiv (P := P) (k := k) p q r h).hom).val
        (MovieTool.R3Input.orientedState σ) (MovieTool.R3Input.orientedState τ) =
        Web.chi (σ = τ) ∧
      (MovieTool.R3Input.backwardEntry (signedR3Equiv (P := P) (k := k) p q r h).inv).val
        (MovieTool.R3Input.orientedState σ) (MovieTool.R3Input.orientedState τ) =
        Web.chi (σ = τ) := by
  have hid := signedR3Equiv_entries_id (P := P) (k := k) p q r h
  rw [hid.1, hid.2]
  have hp := positive_oriented_state_matrix (P := P) (k := k) σ τ
  rw [positive_forwardEntry_id, positive_backwardEntry_id] at hp
  exact hp

/-- Strict degree-zero mutual invertibility on `orientedObject` for all six compatible triples. -/
theorem signedR3Equiv_oriented_comp_id (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r) :
    MovieTool.R3Input.forwardEntry (signedR3Equiv (P := P) (k := k) p q r h).hom ≫
        MovieTool.R3Input.backwardEntry (signedR3Equiv p q r h).inv =
      𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) ∧
    MovieTool.R3Input.backwardEntry (signedR3Equiv (P := P) (k := k) p q r h).inv ≫
        MovieTool.R3Input.forwardEntry (signedR3Equiv p q r h).hom =
      𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) := by
  have hid := signedR3Equiv_entries_id (P := P) (k := k) p q r h
  rw [hid.1, hid.2, Category.id_comp]
  exact ⟨rfl, rfl⟩

/-- Uniform oriented-trace audit (`= 8 : R`) across all six height-compatible R3 moves. -/
theorem signedR3Equiv_oriented_trace (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r) :
    (∑ σ : Fin 3 → Bool,
      MovieTool.R3Input.forwardCoefficient (signedR3Equiv (P := P) (k := k) p q r h).hom σ) =
      (8 : R) ∧
    (∑ σ : Fin 3 → Bool,
      MovieTool.R3Input.backwardCoefficient (signedR3Equiv (P := P) (k := k) p q r h).inv σ) =
      (8 : R) := by
  have hcard : Fintype.card (Fin 3 → Bool) = 8 := by decide
  constructor
  · simp [fun σ => (signedR3Equiv_coefficients (P := P) (k := k) p q r h σ).1, hcard]
  · simp [fun σ => (signedR3Equiv_coefficients (P := P) (k := k) p q r h σ).2, hcard]

/-- **Uniform Algebraic Laws across All Six Compatible Triples:** strict von Neumann regularity
and strict round-trip projector idempotency hold simultaneously for positive, negative, and all
four mixed R3 equivalences. -/
theorem signedR3Equiv_algebraic_laws (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r) :
    ((signedR3Equiv (P := P) (k := k) p q r h).hom ≫
        (signedR3Equiv p q r h).inv ≫ (signedR3Equiv p q r h).hom =
        (signedR3Equiv p q r h).hom ∧
      (signedR3Equiv (P := P) (k := k) p q r h).inv ≫
        (signedR3Equiv p q r h).hom ≫ (signedR3Equiv p q r h).inv =
        (signedR3Equiv p q r h).inv) ∧
    (((signedR3Equiv (P := P) (k := k) p q r h).hom ≫ (signedR3Equiv p q r h).inv) ≫
        ((signedR3Equiv p q r h).hom ≫ (signedR3Equiv p q r h).inv) =
        (signedR3Equiv p q r h).hom ≫ (signedR3Equiv p q r h).inv ∧
      ((signedR3Equiv (P := P) (k := k) p q r h).inv ≫ (signedR3Equiv p q r h).hom) ≫
        ((signedR3Equiv p q r h).inv ≫ (signedR3Equiv p q r h).hom) =
        (signedR3Equiv p q r h).inv ≫ (signedR3Equiv p q r h).hom) := by
  cases p <;> cases q <;> cases r
  · exact negativeEquiv_algebraic_laws
  · exact mixedPrimitive_algebraic_laws false false
  · exact ((by decide : ¬ MovieTool.R3Input.Compatible false true false) h).elim
  · exact mixedPrimitive_algebraic_laws false true
  · exact mixedPrimitive_algebraic_laws true false
  · exact ((by decide : ¬ MovieTool.R3Input.Compatible true false true) h).elim
  · exact mixedPrimitive_algebraic_laws true true
  · exact positiveEquiv_algebraic_laws

/-- **Additive-Functor Invariance for All Six Signed R3 Equivalences:** any additive functor
`F : FoamCat P k (Fin 3) ⥤ B` preserves the chain-homotopy equivalence, strict von Neumann
regularity, round-trip projector idempotency, and the identity oriented block. -/
theorem signedR3Equiv_functorial {B : Type*} [Category B] [Preadditive B]
    (F : FoamCat P k (Fin 3) ⥤ B) [F.Additive]
    (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r) :
    let Φ := (signedR3Equiv (P := P) (k := k) p q r h).map F
    Cx.Homotopic (Φ.hom ≫ Φ.inv)
        (𝟙 ((Cx.map F).obj (MovieTool.R3Input.leftSigned p q r).complex)) ∧
      Cx.Homotopic (Φ.inv ≫ Φ.hom)
        (𝟙 ((Cx.map F).obj (MovieTool.R3Input.rightSigned p q r).complex)) ∧
      (Φ.hom ≫ Φ.inv ≫ Φ.hom = Φ.hom ∧ Φ.inv ≫ Φ.hom ≫ Φ.inv = Φ.inv) ∧
      (F.map (MovieTool.R3Input.forwardEntry (signedR3Equiv p q r h).hom) =
          𝟙 (F.obj MovieTool.R3Input.orientedObject) ∧
        F.map (MovieTool.R3Input.backwardEntry (signedR3Equiv p q r h).inv) =
          𝟙 (F.obj MovieTool.R3Input.orientedObject)) := by
  intro Φ
  have halg := signedR3Equiv_algebraic_laws (P := P) (k := k) p q r h
  have hid := signedR3Equiv_entries_id (P := P) (k := k) p q r h
  refine ⟨Φ.hom_inv, Φ.inv_hom, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change (Cx.map F).map (signedR3Equiv p q r h).hom ≫
      (Cx.map F).map (signedR3Equiv p q r h).inv ≫
        (Cx.map F).map (signedR3Equiv p q r h).hom =
      (Cx.map F).map (signedR3Equiv p q r h).hom
    rw [← Functor.map_comp, ← Functor.map_comp, halg.1.1]
  · change (Cx.map F).map (signedR3Equiv p q r h).inv ≫
      (Cx.map F).map (signedR3Equiv p q r h).hom ≫
        (Cx.map F).map (signedR3Equiv p q r h).inv =
      (Cx.map F).map (signedR3Equiv p q r h).inv
    rw [← Functor.map_comp, ← Functor.map_comp, halg.1.2]
  · rw [hid.1, F.map_id]
  · rw [hid.2, F.map_id]

/-- **Section 4 Bundled Package:** unifies `ThreeMixedNormalization` and
`ThreePositiveNormalization` across all six height-compatible signed R3 moves. -/
structure CrossSignR3NormalizationPackage (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Explicit chain-homotopy equivalence for every height-compatible crossing triple. -/
  equiv : ∀ (p q r : Bool), MovieTool.R3Input.Compatible p q r →
    Cx.HEquiv (MovieTool.R3Input.leftSigned (P := P) (k := k) p q r).complex
      (MovieTool.R3Input.rightSigned p q r).complex
  /-- Both primitive oriented blocks are strictly `𝟙 orientedObject` for all 6 triples. -/
  entriesId : ∀ (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r),
    MovieTool.R3Input.forwardEntry (equiv p q r h).hom =
        𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) ∧
      MovieTool.R3Input.backwardEntry (equiv p q r h).inv =
        𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k))
  /-- Two-sided `+1` oriented normalization for every height-compatible triple. -/
  normalization : ∀ (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r),
    MovieTool.R3Input.OrientedNormalization (equiv p q r h)
  /-- Full `MovieTool.R3Input.Target` witness across all six compatible triples. -/
  inputTarget : MovieTool.R3Input.Target (P := P) (k := k)
  /-- Cross-sign identity agreement between mixed, positive, and negative oriented blocks. -/
  crossSignAgreement : ∀ p q : Bool,
    MovieTool.R3Input.forwardEntry (mixedPrimitive (P := P) (k := k) p q).hom =
        MovieTool.R3Input.forwardEntry (p := true) (q := true) (r := true) positiveHom ∧
      MovieTool.R3Input.backwardEntry (mixedPrimitive (P := P) (k := k) p q).inv =
        MovieTool.R3Input.backwardEntry (p := true) (q := true) (r := true) positiveInv
  /-- Complete admissibility characterization of `orientedObject.web` (`8` oriented states). -/
  orientedAdm : (∀ s : Arcs → Bool,
    (MovieTool.R3Input.orientedObject (P := P) (k := k)).web.Adm s ↔
      s = MovieTool.R3Input.orientedState (boundary s)) ∧
    Nonempty ((Fin 3 → Bool) ≃
      {s : Arcs → Bool // (MovieTool.R3Input.orientedObject (P := P) (k := k)).web.Adm s})
  /-- Strict von Neumann regularity for all six height-compatible equivalences. -/
  vonNeumann : ∀ (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r),
    (equiv p q r h).hom ≫ (equiv p q r h).inv ≫ (equiv p q r h).hom = (equiv p q r h).hom ∧
      (equiv p q r h).inv ≫ (equiv p q r h).hom ≫ (equiv p q r h).inv = (equiv p q r h).inv

/-- Canonical instance of `CrossSignR3NormalizationPackage`. -/
def crossSignR3NormalizationPackage : CrossSignR3NormalizationPackage P k where
  equiv := signedR3Equiv
  entriesId := signedR3Equiv_entries_id
  normalization := signedR3Equiv_orientedNormalization
  inputTarget := signedR3Input_target
  crossSignAgreement p q :=
    ⟨(crossSign_oriented_blocks_agree p q).1, (crossSign_oriented_blocks_agree p q).2.1⟩
  orientedAdm := ⟨orientedObject_adm_iff, ⟨orientedObjectAdmEquiv⟩⟩
  vonNeumann p q r h := (signedR3Equiv_algebraic_laws p q r h).1

end CrossSignNormalization

/-! ## Section 5: Master Mixed & Positive R3 Support/Normalization Assembly -/

section MasterAssembly

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- **Master Mixed & Positive Reidemeister III Support/Normalization Assembly:**
unifies all 10 leaf modules (`ThreePositiveCoefficients`, `ThreePositiveEntries`,
`ThreePositiveNormalization`, `ThreeMixedCoordinates`, `ThreeMixedCubeEdges`,
`ThreeMixedCubeSupport`, `ThreeMixedSchurSupport`, `ThreeMixedOrdinaryComparison`,
`ThreeMixedSchurComparison`, `ThreeMixedNormalization`) into one complete positive and
mixed-sign R3 support, Schur-comparison, and oriented-normalization interface. -/
structure MixedPositiveR3SupportMaster (P : Pigments R) (k : Type*) [CommRing k]
    [Algebra k R] [Invertible (2 : R)] where
  /-- Section 1 package: positive R3 unfolded Schur formula, penultimate entries & normalization. -/
  positive : PositiveR3CoefficientsNormalizationPackage P k
  /-- Section 2 package: mixed nine-arc coordinates, 16-cube axis edges & support vanishing. -/
  mixedCoords : MixedCoordinatesCubePackage P k
  /-- Section 3 package: mixed Schur support, ordinary-vs-Schur comparison & strict retracts. -/
  mixedSchur : MixedSchurComparisonPackage P k
  /-- Section 4 package: all-six compatible R3 oriented normalization & cross-sign duality. -/
  crossSign : CrossSignR3NormalizationPackage P k
  /-- Cross-package coherence 1: the positive case of `crossSign.equiv` agrees on the nose with
  `positiveEquiv` and its oriented blocks agree with all four `mixedPrimitive p q`. -/
  positiveCrossSignCoherence :
    crossSign.equiv true true true (by decide) = positiveEquiv (P := P) (k := k) ∧
      ∀ p q : Bool,
        MovieTool.R3Input.forwardEntry (mixedPrimitive (P := P) (k := k) p q).hom =
          MovieTool.R3Input.forwardEntry (p := true) (q := true) (r := true) positiveHom
  /-- Cross-package coherence 2: every mixed Schur corner has zero raw cube differential while
  the opposite word carries an ordinary signed cube edge. -/
  mixedSchurCubeCoherence : ∀ (p q : Bool) (i j : Fin 5),
    (∀ w : Bool, MixedWordCorner w p q i j →
      (signedDeloopedComplex (P := P) (k := k) w p q (!p)).d
        (mixedCommonExpandedIndex w p q i) (mixedCommonExpandedIndex w p q j) = 0) ∧
    (MixedWordCorner true p q i j →
      SignedCubeStep (mixedCommonBits false (!p) q i) (mixedCommonBits false (!p) q j)) ∧
    (MixedWordCorner false (!p) q i j →
      SignedCubeStep (mixedCommonBits true p q i) (mixedCommonBits true p q j))
  /-- Cross-package coherence 3: compressing `mixedEquiv p q` along both strict Gaussian
  retractions recovers `mixedReducedIso p q` on the nose. -/
  mixedCompressionCoherence : ∀ p q : Bool,
    (mixedReductionEquiv (P := P) (k := k) true p q).inv ≫
        (mixedSchur.equiv p q).hom ≫ (mixedReductionEquiv (P := P) (k := k) false (!p) q).hom =
      (mixedReducedIso (P := P) (k := k) p q).hom ∧
    (mixedReductionEquiv (P := P) (k := k) false (!p) q).inv ≫
        (mixedSchur.equiv p q).inv ≫ (mixedReductionEquiv (P := P) (k := k) true p q).hom =
      (mixedReducedIso (P := P) (k := k) p q).inv

/-- Canonical instance of `MixedPositiveR3SupportMaster`. -/
def mixedPositiveR3SupportMaster : MixedPositiveR3SupportMaster P k where
  positive := positiveR3CoefficientsNormalizationPackage
  mixedCoords := mixedCoordinatesCubePackage
  mixedSchur := mixedSchurComparisonPackage
  crossSign := crossSignR3NormalizationPackage
  positiveCrossSignCoherence :=
    ⟨rfl, fun p q => (crossSign_oriented_blocks_agree p q).1⟩
  mixedSchurCubeCoherence p q i j :=
    ⟨fun w h => mixedReducedDiff_at_wordCorner_pure_schur w p q i j h,
     (mixedCorner_ordinary_schur_exclusivity p q i j).2.1,
     (mixedCorner_ordinary_schur_exclusivity p q i j).2.2⟩
  mixedCompressionCoherence := mixedEquiv_compression_coherence

/-- **Flagship Master Theorem (Mixed & Positive R3 Support, Schur Comparison & Oriented
Normalization, Paper F l.1272–1283):**
over any equivariant pigment ring `(R, P)` with `2` invertible and any base ring `k → R`:
1. Every positive reduced differential decomposes as `positiveCubeTransport -
   positiveSchurCorrection`, with the Schur correction supported strictly inside `{0, 1} × {2, 3}`
   and the penultimate entries `2 → 4`, `3 → 4` matching across both braid words with exact 8×8
   saddle matrices;
2. Across all 16 signed 3-cubes, all 12 forward edges follow the uniform signed axis formula and
   all 52 non-edges vanish identically, while the 5-term mixed common coordinates satisfy
   global sign-reversal duality and exact `6 + 19 = 25` degree-step support;
3. Across all four mixed-sign configurations, `MixedEitherCorner` splits disjointly into one left
   and one right Schur corner, the raw cube entry vanishes at each word's own corner, off-corner
   entries match with sign `+1`, all 25 entries match up to the `ℤ/2`-coboundary
   `mixedComparisonNeg`, and two-path `d² = 0` cancellations hold identically;
4. Every height-compatible signed R3 triple `(p, q, r)` (all 6 configurations: positive, negative,
   and all 4 mixed) admits an explicit chain-homotopy equivalence `signedR3Equiv p q r h`
   satisfying strict von Neumann regularity, strict `𝟙 orientedObject` forward and backward
   oriented blocks, and two-sided `+1` `OrientedNormalization` (proving
   `MovieTool.R3Input.Target`). -/
theorem mixed_positive_r3_support_master_theorem :
    (∀ (w : Bool) (i j : Fin 5),
      normalReducedDifferential (P := P) (k := k) w i j =
        positiveCubeTransport w i j - positiveSchurCorrection w i j) ∧
    (∀ (w : Bool) (i j : Fin 5),
      ¬ ((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) →
        positiveSchurCorrection (P := P) (k := k) w i j = 0) ∧
    (normalReducedDifferential (P := P) (k := k) true 2 4 =
        normalReducedDifferential false 2 4 ∧
      normalReducedDifferential (P := P) (k := k) true 3 4 =
        normalReducedDifferential false 3 4) ∧
    (∀ (w p q r : Bool) (a b : (Bool × Bool) × Bool),
      ¬ SignedCubeStep a b → signedCubeMatrix (P := P) (k := k) w p q r a b = 0) ∧
    (∀ (w p q : Bool) (i : Fin 5),
      mixedCommonDegree w (!p) (!q) i = -mixedCommonDegree w p q i) ∧
    (∀ (p q : Bool) (i j : Fin 5),
      (mixedReducedDiff (P := P) (k := k) true p q i j).val =
        bif mixedComparisonNeg p q i j then
          -(mixedReducedDiff (P := P) (k := k) false (!p) q i j).val
        else (mixedReducedDiff (P := P) (k := k) false (!p) q i j).val) ∧
    (∀ (p q : Bool) (i j : Fin 5),
      mixedCommonDegree true p q j = mixedCommonDegree true p q i + 1 →
        (mixedComparisonNeg p q i j = true ↔ MixedEitherCorner p q i j)) ∧
    (∀ (w p q : Bool) (i l : Fin 5),
      mixedReducedDiff (P := P) (k := k) w p q i 2 ≫ mixedReducedDiff w p q 2 l +
        mixedReducedDiff w p q i 3 ≫ mixedReducedDiff w p q 3 l = 0) ∧
    (∀ (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r),
      MovieTool.R3Input.forwardEntry (signedR3Equiv (P := P) (k := k) p q r h).hom =
          𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) ∧
        MovieTool.R3Input.backwardEntry (signedR3Equiv (P := P) (k := k) p q r h).inv =
          𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) ∧
        MovieTool.R3Input.OrientedNormalization (signedR3Equiv (P := P) (k := k) p q r h) ∧
        (signedR3Equiv (P := P) (k := k) p q r h).hom ≫
          (signedR3Equiv (P := P) (k := k) p q r h).inv ≫
          (signedR3Equiv (P := P) (k := k) p q r h).hom =
          (signedR3Equiv (P := P) (k := k) p q r h).hom ∧
        (signedR3Equiv (P := P) (k := k) p q r h).inv ≫
          (signedR3Equiv (P := P) (k := k) p q r h).hom ≫
          (signedR3Equiv (P := P) (k := k) p q r h).inv =
          (signedR3Equiv (P := P) (k := k) p q r h).inv) ∧
    MovieTool.R3Input.Target (P := P) (k := k) :=
  ⟨normalReducedDifferential_eq_cube_sub_schur,
   positiveSchurCorrection_eq_zero_unless_01_23,
   ⟨normalReduced_compare24, normalReduced_compare34⟩,
   signedCube_zero_of_no_step,
   mixedCommonDegree_sign_negation,
   mixedReducedDiff_signed_compare,
   mixedComparisonNeg_iff_eitherCorner_of_step,
   mixedReducedDiff_two_path_cancel,
   fun p q r h =>
     ⟨(signedR3Equiv_entries_id p q r h).1,
      (signedR3Equiv_entries_id p q r h).2,
      signedR3Equiv_orientedNormalization p q r h,
      (signedR3Equiv_algebraic_laws p q r h).1.1,
      (signedR3Equiv_algebraic_laws p q r h).1.2⟩,
   signedR3Input_target⟩

/-- **Functorial All-Six Signed R3 Invariance:** for every additive functor
`F : FoamCat P k (Fin 3) ⥤ B` into any preadditive category `B`, all six height-compatible
signed R3 moves induce chain-homotopy equivalences `(signedR3Equiv p q r h).map F` that are
strictly von Neumann regular and act as `𝟙 (F.obj orientedObject)` on both oriented blocks. -/
theorem mixed_positive_r3_functorial_invariance {B : Type*} [Category B] [Preadditive B]
    (F : FoamCat P k (Fin 3) ⥤ B) [F.Additive]
    (p q r : Bool) (h : MovieTool.R3Input.Compatible p q r) :
    let Φ := (signedR3Equiv (P := P) (k := k) p q r h).map F
    Cx.Homotopic (Φ.hom ≫ Φ.inv)
        (𝟙 ((Cx.map F).obj (MovieTool.R3Input.leftSigned p q r).complex)) ∧
      Cx.Homotopic (Φ.inv ≫ Φ.hom)
        (𝟙 ((Cx.map F).obj (MovieTool.R3Input.rightSigned p q r).complex)) ∧
      (Φ.hom ≫ Φ.inv ≫ Φ.hom = Φ.hom ∧ Φ.inv ≫ Φ.hom ≫ Φ.inv = Φ.inv) ∧
      (F.map (MovieTool.R3Input.forwardEntry (signedR3Equiv p q r h).hom) =
          𝟙 (F.obj MovieTool.R3Input.orientedObject) ∧
        F.map (MovieTool.R3Input.backwardEntry (signedR3Equiv p q r h).inv) =
          𝟙 (F.obj MovieTool.R3Input.orientedObject)) :=
  signedR3Equiv_functorial F p q r h

end MasterAssembly

end ExoticS4.Gl2.Tangle.Reidemeister.MixedReidemeisterThreeSupportAssembly
