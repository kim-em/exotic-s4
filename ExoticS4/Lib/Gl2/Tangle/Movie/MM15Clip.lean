/- Full placed MM15 movie-cube chain homotopy (Bar-Natan l.1940–1945; F l.1346–1354). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.LinkHomology
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15ConeDual
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15CubeIso

/-!
# The placed MM15 movie-cube chain homotopy

This module finishes the identification of the full placed MM15 movie cubes with
the `T2.mm15` homotopy equation (Bar-Natan l.1940–1945; F l.1346–1354):

1. Using the recut and delooping chain isomorphisms `placedThroughIso`,
   `placedBeforeIso`, and `placedAfterIso` from `MM15CubeIso`, we assemble the
   through-cube recut isomorphism `throughRecutIso`, the placed R2 equivalences
   `placedBeforeR2`, `placedAfterR2`, and `placedTurnbackTransition`, and the
   two placed MM15 clips `beforeClip` and `afterClip`.
2. We lift the degree `-1` homotopy matrix `saddleHomotopyBlocks` (whose two
   nonzero blocks are `MM15.first_block` and `MM15.lastBlock`) to an explicit
   chain homotopy `mm15Homotopy` on the full placed movie-cube complexes and
   prove `d ≫ h + h ≫ d = beforeClip.f - afterClip.f` across every vertex pair
   for both crossing orders (`negativeFirst = false` and `negativeFirst = true`).
3. We also establish the exact reduced cone equality `placedReduced_eq`, its
   dual Figure 7 comparison `placedFigure7_eq`, extension into an arbitrary
   external `DiagramContext`, invariance on reduced homology (`mapFrom` /
   `chainClass`), and `Movie.SignedEvaluatorComparison` corollaries.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM15

open CategoryTheory
open ExoticS4.Spikes

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-! ### Placed movie cube assembly and recut comparison -/

/-- Explicit chain isomorphism between the two placements of the through braid
cube, obtained by composing their recut identifications with `braidCube`. -/
def throughRecutIso (negativeFirst : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst false).complex ≅
      (throughDiagram negativeFirst true).complex :=
  placedThroughIso negativeFirst false ≪≫ (placedThroughIso negativeFirst true).symm

/-- Placed R2 homotopy equivalence contracting the before-braid turnback cube
to `survivorCube`. -/
def placedBeforeR2 (negativeFirst : Bool) :
    Cx.HEquiv (turnbackDiagram (P := P) (k := k) negativeFirst false).complex survivorCube :=
  (Cx.HEquiv.ofIso (placedBeforeIso negativeFirst)).trans (beforeR2 negativeFirst)

/-- Placed R2 homotopy equivalence contracting the after-braid turnback cube
to `survivorCube`. -/
def placedAfterR2 (negativeFirst : Bool) :
    Cx.HEquiv (turnbackDiagram (P := P) (k := k) negativeFirst true).complex survivorCube :=
  (Cx.HEquiv.ofIso (placedAfterIso negativeFirst)).trans (afterR2 negativeFirst)

/-- Placed R2 transition removing the before-braid turnback bigon and reinserting
the after-braid turnback bigon. -/
def placedTurnbackTransition (negativeFirst : Bool) :
    Cx.HEquiv (turnbackDiagram (P := P) (k := k) negativeFirst false).complex
      (turnbackDiagram negativeFirst true).complex :=
  (placedBeforeR2 negativeFirst).trans (placedAfterR2 negativeFirst).symm

/-- First placed MM15 movie clip: apply the placed front saddle before the
braid, then remove and reinsert the turnback bigon via `placedTurnbackTransition`. -/
def beforeClip (negativeFirst : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst false).complex ⟶
      (turnbackDiagram negativeFirst true).complex :=
  placedSaddle negativeFirst false ≫ (placedTurnbackTransition negativeFirst).hom

/-- Second placed MM15 movie clip: recut the through cube across the braid via
`throughRecutIso`, then apply the placed front saddle after the braid. -/
def afterClip (negativeFirst : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst false).complex ⟶
      (turnbackDiagram negativeFirst true).complex :=
  (throughRecutIso negativeFirst).hom ≫ placedSaddle negativeFirst true

/-- Variant of `beforeClip` starting at `(throughDiagram negativeFirst true).complex`,
directly comparable to `placedSaddle negativeFirst true`. -/
def beforeClipFromAfter (negativeFirst : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst true).complex ⟶
      (turnbackDiagram negativeFirst true).complex :=
  (throughRecutIso negativeFirst).inv ≫ beforeClip negativeFirst

/-- In the T2 coordinate charts, `beforeClip` equals `viaR2`. -/
theorem beforeClip_in_coords (negativeFirst : Bool) :
    (placedThroughIso (P := P) (k := k) negativeFirst false).inv ≫
      beforeClip negativeFirst ≫ (placedAfterIso negativeFirst).hom =
      viaR2 negativeFirst := by
  have hL : (placedThroughIso (P := P) (k := k) negativeFirst false).inv ≫
      placedSaddle negativeFirst false ≫ (placedBeforeIso negativeFirst).hom =
      beforeSaddleMap negativeFirst := placedSaddle_before_eq negativeFirst
  calc
    (placedThroughIso negativeFirst false).inv ≫
        beforeClip negativeFirst ≫ (placedAfterIso negativeFirst).hom
      = ((placedThroughIso negativeFirst false).inv ≫
          placedSaddle negativeFirst false ≫ (placedBeforeIso negativeFirst).hom) ≫
        beforeProjection negativeFirst ≫ afterInclusion negativeFirst ≫
        ((placedAfterIso negativeFirst).inv ≫ (placedAfterIso negativeFirst).hom) := by
          simp [beforeClip, placedTurnbackTransition, placedBeforeR2, placedAfterR2,
            beforeR2, afterR2, Cx.HEquiv.trans, Cx.HEquiv.symm, Cx.HEquiv.ofIso,
            Category.assoc]
    _ = viaR2 negativeFirst := by
          rw [hL, Iso.inv_hom_id, Category.comp_id]
          rfl

/-- In the T2 coordinate charts, `afterClip` equals `afterSaddleMap`. -/
theorem afterClip_in_coords (negativeFirst : Bool) :
    (placedThroughIso (P := P) (k := k) negativeFirst false).inv ≫
      afterClip negativeFirst ≫ (placedAfterIso negativeFirst).hom =
      afterSaddleMap negativeFirst := by
  calc
    (placedThroughIso negativeFirst false).inv ≫
        afterClip negativeFirst ≫ (placedAfterIso negativeFirst).hom
      = ((placedThroughIso negativeFirst false).inv ≫
          (placedThroughIso negativeFirst false).hom) ≫
        ((placedThroughIso negativeFirst true).inv ≫
          placedSaddle negativeFirst true ≫ (placedAfterIso negativeFirst).hom) := by
          simp [afterClip, throughRecutIso, Category.assoc]
    _ = afterSaddleMap negativeFirst := by
          rw [Iso.inv_hom_id, Category.id_comp, placedSaddle_after_eq negativeFirst]

/-! ### Explicit placed MM15 chain homotopy -/

/-- Explicit degree `-1` homotopy matrix on the full placed MM15 movie cubes,
lifted from `saddleHomotopyBlocks` (`T2.saddleH`) via `placedThroughIso` and
`placedAfterIso` (Bar-Natan l.1940–1945; F l.1346–1354). -/
def mm15HomotopyMatrix (negativeFirst : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst false).complex.X ⟶
      (turnbackDiagram negativeFirst true).complex.X :=
  (placedThroughIso negativeFirst false).hom.f ≫
    (normalizedHomotopy negativeFirst).h ≫
    (placedAfterIso negativeFirst).inv.f

/-- The lifted MM15 homotopy matrix has homological degree `-1`. -/
theorem mm15HomotopyMatrix_deg (negativeFirst : Bool) :
    IsHomog (throughDiagram (P := P) (k := k) negativeFirst false).complex.deg
      (turnbackDiagram negativeFirst true).complex.deg (-1)
      (mm15HomotopyMatrix negativeFirst) := by
  have h1 := ((normalizedHomotopy (P := P) (k := k) negativeFirst).deg.comp
    (placedAfterIso negativeFirst).inv.deg).of_eq (add_zero (-1))
  exact ((placedThroughIso negativeFirst false).hom.deg.comp h1).of_eq (zero_add (-1))

/-- Transporting `mm15HomotopyMatrix` back to the `braidCube` / `afterCube`
coordinates recovers `saddleHomotopyBlocks`. -/
theorem mm15HomotopyMatrix_in_coords (negativeFirst : Bool) :
    (placedThroughIso (P := P) (k := k) negativeFirst false).inv.f ≫
      mm15HomotopyMatrix negativeFirst ≫
      (placedAfterIso negativeFirst).hom.f =
      (normalizedHomotopy negativeFirst).h := by
  have hL : (placedThroughIso (P := P) (k := k) negativeFirst false).inv.f ≫
      (placedThroughIso negativeFirst false).hom.f = 𝟙 (braidCube negativeFirst).X :=
    congrArg Cx.Hom.f (placedThroughIso negativeFirst false).inv_hom_id
  have hR : (placedAfterIso (P := P) (k := k) negativeFirst).inv.f ≫
      (placedAfterIso negativeFirst).hom.f = 𝟙 (afterCube negativeFirst).X :=
    congrArg Cx.Hom.f (placedAfterIso negativeFirst).inv_hom_id
  calc
    (placedThroughIso negativeFirst false).inv.f ≫
        mm15HomotopyMatrix negativeFirst ≫ (placedAfterIso negativeFirst).hom.f
      = ((placedThroughIso negativeFirst false).inv.f ≫
          (placedThroughIso negativeFirst false).hom.f) ≫
        (normalizedHomotopy negativeFirst).h ≫
        ((placedAfterIso negativeFirst).inv.f ≫ (placedAfterIso negativeFirst).hom.f) := by
          simp [mm15HomotopyMatrix, Category.assoc]
    _ = (normalizedHomotopy negativeFirst).h := by
          rw [hL, hR, Category.id_comp, Category.comp_id]

/-- Exact entrywise identification of `mm15HomotopyMatrix` with `T2.saddleH`
across all 20 coordinate pairs and all outgoing colourings `σ : Fin 3 → Bool`. -/
theorem mm15HomotopyMatrix_read (negativeFirst : Bool) (i : Fin 4) (j : Fin 5)
    (σ : Fin 3 → Bool) :
    (((placedThroughIso (P := P) (k := k) negativeFirst false).inv.f ≫
        mm15HomotopyMatrix negativeFirst ≫
        (placedAfterIso negativeFirst).hom.f) i j).val σ σ =
      T2.saddleH P (σ 1) (σ 2) (epsilon negativeFirst) j i := by
  rw [mm15HomotopyMatrix_in_coords]
  exact congrFun (congrFun
    (read_lift (P := P) (k := k) (u := braidMatchings) (v := afterMatchings)
      (fun τ => T2.saddleH P (τ 1) (τ 2) (epsilon negativeFirst)) _ σ) j) i

/-- The `(0, 1)` block of `mm15HomotopyMatrix` matches `MM15.first_block`
(the identity cylinder on the common turnback). -/
theorem mm15HomotopyMatrix_first_block (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    let X : FoamCat P k (Fin 3) := ⟨Fin 3, T2.turnback, 0⟩
    (((placedThroughIso (P := P) (k := k) negativeFirst false).inv.f ≫
        mm15HomotopyMatrix negativeFirst ≫
        (placedAfterIso negativeFirst).hom.f) (1 : Fin 4) (0 : Fin 5)).val σ σ =
      (𝟙 X : X ⟶ X).val σ σ := by
  intro X
  rw [mm15HomotopyMatrix_read, first_block (P := P) (k := k) negativeFirst σ]
  rfl

/-- The `(1, 3)` block of `mm15HomotopyMatrix` (into the undotted-cup summand)
matches the undotted-cup coordinate `MM15.lastBlock_cup` of `MM15.lastBlock`. -/
theorem mm15HomotopyMatrix_last_block_cup (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    let X := ((T2.lastResolution P k).surgery 1 2).shiftBy (-1)
    (((placedThroughIso (P := P) (k := k) negativeFirst false).inv.f ≫
        mm15HomotopyMatrix negativeFirst ≫
        (placedAfterIso negativeFirst).hom.f) (3 : Fin 4) (1 : Fin 5)).val σ σ =
      (lastBlock (P := P) (k := k) negativeFirst ≫ X.circleDotCap).val σ σ := by
  intro X
  rw [mm15HomotopyMatrix_read, lastBlock_cup (P := P) (k := k) negativeFirst,
    T2.primitiveFoam_val, Matrix.diagonal_apply_eq]
  cases negativeFirst <;> simp [T2.saddleH, T2.primitive, epsilon]

/-- The `(2, 3)` block of `mm15HomotopyMatrix` (into the dotted-cup summand)
vanishes, matching `MM15.lastBlock_dotCup`. -/
theorem mm15HomotopyMatrix_last_block_dotCup (negativeFirst : Bool) (σ : Fin 3 → Bool) :
    let X := ((T2.lastResolution P k).surgery 1 2).shiftBy (-1)
    (((placedThroughIso (P := P) (k := k) negativeFirst false).inv.f ≫
        mm15HomotopyMatrix negativeFirst ≫
        (placedAfterIso negativeFirst).hom.f) (3 : Fin 4) (2 : Fin 5)).val σ σ =
      (lastBlock (P := P) (k := k) negativeFirst ≫ X.circleCap).val σ σ := by
  intro X
  rw [mm15HomotopyMatrix_read, lastBlock_dotCup (P := P) (k := k) negativeFirst]
  change T2.saddleH P (σ 1) (σ 2) (epsilon negativeFirst) 2 3 = 0
  simp [T2.saddleH]

/-- Explicit chain homotopy from `afterClip` to `beforeClip` on the full placed
MM15 movie cubes, directly lifting `normalizedHomotopy` (`T2.mm15`). -/
def mm15HomotopyAfterBefore (negativeFirst : Bool) :
    Cx.Homotopy (afterClip (P := P) (k := k) negativeFirst) (beforeClip negativeFirst) where
  h := mm15HomotopyMatrix negativeFirst
  deg := mm15HomotopyMatrix_deg negativeFirst
  eq := by
    let isoS := placedThroughIso (P := P) (k := k) negativeFirst false
    let isoT := placedAfterIso (P := P) (k := k) negativeFirst
    let H := (normalizedHomotopy (P := P) (k := k) negativeFirst).h
    have hA : (afterClip (P := P) (k := k) negativeFirst).f =
        isoS.hom.f ≫ (afterSaddleMap negativeFirst).f ≫ isoT.inv.f := by
      have hc := congrArg Cx.Hom.f (afterClip_in_coords (P := P) (k := k) negativeFirst)
      have hS : isoS.hom.f ≫ isoS.inv.f = 𝟙 _ := congrArg Cx.Hom.f isoS.hom_inv_id
      have hT : isoT.hom.f ≫ isoT.inv.f = 𝟙 _ := congrArg Cx.Hom.f isoT.hom_inv_id
      calc
        (afterClip negativeFirst).f
          = (isoS.hom.f ≫ isoS.inv.f) ≫ (afterClip negativeFirst).f ≫
              (isoT.hom.f ≫ isoT.inv.f) := by rw [hS, hT, Category.id_comp, Category.comp_id]
        _ = isoS.hom.f ≫ (isoS.inv.f ≫ (afterClip negativeFirst).f ≫ isoT.hom.f) ≫
              isoT.inv.f := by simp only [Category.assoc]
        _ = isoS.hom.f ≫ (afterSaddleMap negativeFirst).f ≫ isoT.inv.f := by rw [← hc]; rfl
    have hB : (beforeClip (P := P) (k := k) negativeFirst).f =
        isoS.hom.f ≫ (viaR2 negativeFirst).f ≫ isoT.inv.f := by
      have hc := congrArg Cx.Hom.f (beforeClip_in_coords (P := P) (k := k) negativeFirst)
      have hS : isoS.hom.f ≫ isoS.inv.f = 𝟙 _ := congrArg Cx.Hom.f isoS.hom_inv_id
      have hT : isoT.hom.f ≫ isoT.inv.f = 𝟙 _ := congrArg Cx.Hom.f isoT.hom_inv_id
      calc
        (beforeClip negativeFirst).f
          = (isoS.hom.f ≫ isoS.inv.f) ≫ (beforeClip negativeFirst).f ≫
              (isoT.hom.f ≫ isoT.inv.f) := by rw [hS, hT, Category.id_comp, Category.comp_id]
        _ = isoS.hom.f ≫ (isoS.inv.f ≫ (beforeClip negativeFirst).f ≫ isoT.hom.f) ≫
              isoT.inv.f := by simp only [Category.assoc]
        _ = isoS.hom.f ≫ (viaR2 negativeFirst).f ≫ isoT.inv.f := by rw [← hc]; rfl
    rw [hA, hB, (normalizedHomotopy negativeFirst).eq]
    have hdS : (throughDiagram negativeFirst false).complex.d ≫ isoS.hom.f =
        isoS.hom.f ≫ (braidCube negativeFirst).d := isoS.hom.comm
    have hdT : (afterCube negativeFirst).d ≫ isoT.inv.f =
        isoT.inv.f ≫ (turnbackDiagram negativeFirst true).complex.d := isoT.inv.comm
    change isoS.hom.f ≫
        ((braidCube negativeFirst).d ≫ H + H ≫ (afterCube negativeFirst).d +
          (viaR2 negativeFirst).f) ≫ isoT.inv.f =
      (throughDiagram negativeFirst false).complex.d ≫ (isoS.hom.f ≫ H ≫ isoT.inv.f) +
      (isoS.hom.f ≫ H ≫ isoT.inv.f) ≫ (turnbackDiagram negativeFirst true).complex.d +
      isoS.hom.f ≫ (viaR2 negativeFirst).f ≫ isoT.inv.f
    simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [← Category.assoc (throughDiagram negativeFirst false).complex.d isoS.hom.f, hdS,
      Category.assoc, hdT]

/-- Explicit degree `-1` chain homotopy from `beforeClip` to `afterClip` on
the full placed MM15 movie cubes, satisfying
`d ≫ h + h ≫ d = beforeClip.f - afterClip.f` (Bar-Natan l.1940–1945;
F l.1346–1354). -/
def mm15Homotopy (negativeFirst : Bool) :
    Cx.Homotopy (beforeClip (P := P) (k := k) negativeFirst) (afterClip negativeFirst) where
  h := -mm15HomotopyMatrix negativeFirst
  deg := (mm15HomotopyMatrix_deg negativeFirst).neg
  eq := by
    have hAB := (mm15HomotopyAfterBefore (P := P) (k := k) negativeFirst).eq
    change (beforeClip negativeFirst).f =
      (throughDiagram negativeFirst false).complex.d ≫ (-mm15HomotopyMatrix negativeFirst) +
      (-mm15HomotopyMatrix negativeFirst) ≫ (turnbackDiagram negativeFirst true).complex.d +
      (afterClip negativeFirst).f
    rw [Preadditive.comp_neg, Preadditive.neg_comp, hAB]
    dsimp only [mm15HomotopyAfterBefore]
    abel

/-- Exact chain-homotopy identity `d ≫ h + h ≫ d = beforeClip.f - afterClip.f`
on the full placed MM15 movie-cube complexes. -/
theorem mm15_homotopy_eq (negativeFirst : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst false).complex.d ≫
        (mm15Homotopy negativeFirst).h +
      (mm15Homotopy negativeFirst).h ≫
        (turnbackDiagram negativeFirst true).complex.d =
      (beforeClip negativeFirst).f - (afterClip negativeFirst).f := by
  have heq := (mm15Homotopy (P := P) (k := k) negativeFirst).eq
  exact eq_sub_of_add_eq heq.symm

/-- Exact vertex-by-vertex chain homotopy identity across every vertex pair
`(u, v)` of the placed MM15 movie cubes. -/
theorem mm15_homotopy_vertex (negativeFirst : Bool)
    (u : (throughDiagram (P := P) (k := k) negativeFirst false).complex.X.ι)
    (v : (turnbackDiagram (P := P) (k := k) negativeFirst true).complex.X.ι) :
    ((throughDiagram (P := P) (k := k) negativeFirst false).complex.d ≫
        (mm15Homotopy negativeFirst).h) u v +
      ((mm15Homotopy negativeFirst).h ≫
        (turnbackDiagram negativeFirst true).complex.d) u v =
      (beforeClip negativeFirst).f u v - (afterClip negativeFirst).f u v := by
  exact congrFun (congrFun (mm15_homotopy_eq (P := P) (k := k) negativeFirst) u) v

/-- The two full placed MM15 movie clips are chain homotopic in
`Cx (FoamCat P k (Fin 3))`, for both crossing orders. -/
theorem mm15_homotopic (negativeFirst : Bool) :
    Cx.Homotopic (beforeClip (P := P) (k := k) negativeFirst) (afterClip negativeFirst) :=
  ⟨mm15Homotopy negativeFirst⟩

/-- Starting from the after-braid through cube, `beforeClipFromAfter` is chain
homotopic to the actual placed saddle `placedSaddle negativeFirst true`. -/
theorem mm15_placedSaddle_homotopic (negativeFirst : Bool) :
    Cx.Homotopic (beforeClipFromAfter (P := P) (k := k) negativeFirst)
      (placedSaddle negativeFirst true) := by
  have h := (mm15_homotopic (P := P) (k := k) negativeFirst).comp_right
    (throughRecutIso negativeFirst).inv
  simpa only [beforeClipFromAfter, afterClip, ← Category.assoc, Iso.inv_hom_id,
    Category.id_comp] using h

/-- Extending both placed MM15 movie clips into any external `DiagramContext`
yields chain-homotopic maps. -/
theorem mm15_context_homotopic {C : Type} (H : DiagramContext P k (Fin 3) C)
    (negativeFirst : Bool) :
    Cx.Homotopic (H.map (beforeClip negativeFirst)) (H.map (afterClip negativeFirst)) :=
  H.map_homotopic (mm15_homotopic negativeFirst)

/-! ### Reduced and dual placed MM15 cone comparisons -/

/-- Placed before-braid saddle followed by its R2 projection onto `survivorCube`. -/
def placedReducedBefore (negativeFirst : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst false).complex ⟶ survivorCube :=
  placedSaddle negativeFirst false ≫ (placedBeforeR2 negativeFirst).hom

/-- Placed after-braid saddle (precomposed with `throughRecutIso`) followed by
its R2 projection onto `survivorCube`. -/
def placedReducedAfter (negativeFirst : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst false).complex ⟶ survivorCube :=
  (throughRecutIso negativeFirst).hom ≫ placedSaddle negativeFirst true ≫
    (placedAfterR2 negativeFirst).hom

/-- After R2 contraction onto `survivorCube`, both placed MM15 saddle clips
agree identically as chain maps (Bar-Natan Lemma 4.5, l.1942–1945). -/
theorem placedReduced_eq (negativeFirst : Bool) :
    placedReducedAfter (P := P) (k := k) negativeFirst = placedReducedBefore negativeFirst := by
  apply (cancel_epi (placedThroughIso (P := P) (k := k) negativeFirst false).inv).mp
  have hA : (placedThroughIso (P := P) (k := k) negativeFirst false).inv ≫
      placedReducedAfter negativeFirst =
      afterSaddleMap negativeFirst ≫ afterProjection negativeFirst := by
    calc
      (placedThroughIso negativeFirst false).inv ≫ placedReducedAfter negativeFirst
        = ((placedThroughIso negativeFirst false).inv ≫
            afterClip negativeFirst ≫ (placedAfterIso negativeFirst).hom) ≫
          afterProjection negativeFirst := by
            simp [placedReducedAfter, afterClip, placedAfterR2, afterR2, Cx.HEquiv.trans,
              Cx.HEquiv.ofIso, Category.assoc]
      _ = afterSaddleMap negativeFirst ≫ afterProjection negativeFirst := by
            rw [afterClip_in_coords]
  have hB : (placedThroughIso (P := P) (k := k) negativeFirst false).inv ≫
      placedReducedBefore negativeFirst =
      beforeSaddleMap negativeFirst ≫ beforeProjection negativeFirst := by
    calc
      (placedThroughIso negativeFirst false).inv ≫ placedReducedBefore negativeFirst
        = ((placedThroughIso negativeFirst false).inv ≫
            placedSaddle negativeFirst false ≫ (placedBeforeIso negativeFirst).hom) ≫
          beforeProjection negativeFirst := by
            simp [placedReducedBefore, placedBeforeR2, beforeR2, Cx.HEquiv.trans,
              Cx.HEquiv.ofIso, Category.assoc]
      _ = beforeSaddleMap negativeFirst ≫ beforeProjection negativeFirst := by
            rw [placedSaddle_before_eq]
  rw [hA, hB]
  exact reducedConeMap_eq negativeFirst

/-- Placed dual (inclusion-side) Figure 7 before-braid map (BN l.969–973). -/
def placedFigure7Before (negativeFirst : Bool) :
    Cx.dual FoamCat.dualFunctor (survivorCube (P := P) (k := k)) ⟶
      Cx.dual FoamCat.dualFunctor (throughDiagram negativeFirst false).complex :=
  Cx.dualHom FoamCat.dualFunctor (placedReducedBefore negativeFirst)

/-- Placed dual (inclusion-side) Figure 7 after-braid map (BN l.973–975). -/
def placedFigure7After (negativeFirst : Bool) :
    Cx.dual FoamCat.dualFunctor (survivorCube (P := P) (k := k)) ⟶
      Cx.dual FoamCat.dualFunctor (throughDiagram negativeFirst false).complex :=
  Cx.dualHom FoamCat.dualFunctor (placedReducedAfter negativeFirst)

/-- Both placed inclusion-side Figure 7 maps agree identically as chain maps
in the dual complex (Bar-Natan l.1940–1942). -/
theorem placedFigure7_eq (negativeFirst : Bool) :
    placedFigure7Before (P := P) (k := k) negativeFirst = placedFigure7After negativeFirst :=
  congrArg (Cx.dualHom FoamCat.dualFunctor) (placedReduced_eq negativeFirst).symm

/-- Transporting `placedFigure7Before` to the dual `braidCube` recovers
`MM15ConeDual.figure7Before`. -/
theorem placedFigure7Before_in_coords (negativeFirst : Bool) :
    placedFigure7Before (P := P) (k := k) negativeFirst ≫
      Cx.dualHom FoamCat.dualFunctor (placedThroughIso negativeFirst false).inv =
      figure7Before negativeFirst := by
  rw [placedFigure7Before, ← Cx.dualHom_comp]
  have hB : (placedThroughIso (P := P) (k := k) negativeFirst false).inv ≫
      placedReducedBefore negativeFirst =
      beforeSaddleMap negativeFirst ≫ beforeProjection negativeFirst := by
    calc
      (placedThroughIso negativeFirst false).inv ≫ placedReducedBefore negativeFirst
        = ((placedThroughIso negativeFirst false).inv ≫
            placedSaddle negativeFirst false ≫ (placedBeforeIso negativeFirst).hom) ≫
          beforeProjection negativeFirst := by
            simp [placedReducedBefore, placedBeforeR2, beforeR2, Cx.HEquiv.trans,
              Cx.HEquiv.ofIso, Category.assoc]
      _ = beforeSaddleMap negativeFirst ≫ beforeProjection negativeFirst := by
            rw [placedSaddle_before_eq]
  rw [hB, Cx.dualHom_comp]
  rfl

/-- Transporting `placedFigure7After` to the dual `braidCube` recovers
`MM15ConeDual.figure7After`. -/
theorem placedFigure7After_in_coords (negativeFirst : Bool) :
    placedFigure7After (P := P) (k := k) negativeFirst ≫
      Cx.dualHom FoamCat.dualFunctor (placedThroughIso negativeFirst false).inv =
      figure7After negativeFirst := by
  rw [← placedFigure7_eq, placedFigure7Before_in_coords, figure7_eq]

/-! ### Homology invariance and signed evaluator comparison corollaries -/

/-- Both placed MM15 clips define the same class in the reduced Hom homology. -/
theorem mm15_chainClass_eq (negativeFirst : Bool) :
    FoamCat.Reduced.chainClass (beforeClip (P := P) (k := k) negativeFirst) =
      FoamCat.Reduced.chainClass (afterClip negativeFirst) :=
  FoamCat.Reduced.chainClass_eq_of_homotopic (mm15_homotopic negativeFirst)

/-- Both placed MM15 clips induce the exact same linear map on reduced Hom
homology (`mapFrom` / `mapH₂`) out of any vacuum complex. -/
theorem mm15_mapFrom_eq (vacuum : Cx (FoamCat P k (Fin 3))) (negativeFirst : Bool) :
    FoamCat.Reduced.mapFrom vacuum (beforeClip (P := P) (k := k) negativeFirst) =
      FoamCat.Reduced.mapFrom vacuum (afterClip negativeFirst) :=
  FoamCat.Reduced.mapFrom_homotopic vacuum (mm15_homotopic negativeFirst)

/-- Plugging the placed MM15 clips into any external tangle context induces the
exact same map on reduced Hom homology out of any vacuum complex (including
closed link homology when `C = Empty`). -/
theorem mm15_context_mapFrom_eq {C : Type} (H : DiagramContext P k (Fin 3) C)
    (vacuum : Cx (FoamCat P k C)) (negativeFirst : Bool) :
    FoamCat.Reduced.mapFrom vacuum (H.map (beforeClip negativeFirst)) =
      FoamCat.Reduced.mapFrom vacuum (H.map (afterClip negativeFirst)) :=
  FoamCat.Reduced.mapFrom_homotopic vacuum (mm15_context_homotopic H negativeFirst)

/-- Any pair of signed movie evaluator readings compared in the full placed
MM15 endpoint charts are chain homotopic, for both crossing orders. -/
theorem mm15_signed_eval_homotopic (negativeFirst : Bool) {K L : Cx (FoamCat P k (Fin 3))}
    (source : K ≅ (throughDiagram negativeFirst false).complex)
    (target : L ≅ (turnbackDiagram negativeFirst true).complex)
    (left right : K ⟶ L)
    (h : Movie.SignedEvaluatorComparison source target left right
      (beforeClip negativeFirst) (afterClip negativeFirst) Cx.Homotopic) :
    Cx.Homotopic left right :=
  h.homotopic (mm15_homotopic negativeFirst)

/-- Homology invariance corollary for `mm15_signed_eval_homotopic`. -/
theorem mm15_signed_eval_mapFrom_eq (vacuum : Cx (FoamCat P k (Fin 3)))
    (negativeFirst : Bool) {K L : Cx (FoamCat P k (Fin 3))}
    (source : K ≅ (throughDiagram negativeFirst false).complex)
    (target : L ≅ (turnbackDiagram negativeFirst true).complex)
    (left right : K ⟶ L)
    (h : Movie.SignedEvaluatorComparison source target left right
      (beforeClip negativeFirst) (afterClip negativeFirst) Cx.Homotopic) :
    FoamCat.Reduced.mapFrom vacuum left = FoamCat.Reduced.mapFrom vacuum right :=
  FoamCat.Reduced.mapFrom_homotopic vacuum
    (mm15_signed_eval_homotopic negativeFirst source target left right h)

/-- Signed evaluator comparison for the reduced placed MM15 clips yields exact
chain-map equality, for both crossing orders. -/
theorem mm15_reduced_signed_eval_eq (negativeFirst : Bool) {K L : Cx (FoamCat P k (Fin 3))}
    (source : K ≅ (throughDiagram negativeFirst false).complex)
    (target : L ≅ survivorCube)
    (left right : K ⟶ L)
    (h : Movie.SignedEvaluatorComparison source target left right
      (placedReducedBefore negativeFirst) (placedReducedAfter negativeFirst) Eq) :
    left = right :=
  h.eq_of_eq (placedReduced_eq negativeFirst).symm

/-- Signed evaluator comparison for the dual placed Figure 7 inclusion-side
maps yields exact chain-map equality, for both crossing orders. -/
theorem mm15_figure7_signed_eval_eq (negativeFirst : Bool) {K L : Cx (FoamCat P k (Fin 3))}
    (source : K ≅ Cx.dual FoamCat.dualFunctor survivorCube)
    (target : L ≅ Cx.dual FoamCat.dualFunctor (throughDiagram negativeFirst false).complex)
    (left right : K ⟶ L)
    (h : Movie.SignedEvaluatorComparison source target left right
      (placedFigure7Before negativeFirst) (placedFigure7After negativeFirst) Eq) :
    left = right :=
  h.eq_of_eq (placedFigure7_eq negativeFirst)

end ExoticS4.Gl2.Tangle.MovieMove.MM15
