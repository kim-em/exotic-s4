/- Comparing the actual MM14 differential to the signed saddle matrix (BN l.1930–1938). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM14Endpoint

/-!
# Matrices of the actual closed MM14 crossing complexes

The closing functor projects onto the admissible state space at the chosen
cut. The two crossing orders use the raw signed Reidemeister II entries.
-/

public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM14

open CategoryTheory Equiv
open scoped Web
open MovieTool
set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private abbrev openDiagram (parallel : Bool) : Diagram P k Bool :=
  if parallel then ReidemeisterDiagram.parallelBigon else ReidemeisterDiagram.antiparallelBigon

private def openIndex (parallel : Bool) :
    Bool × Bool ≃ (openDiagram (P := P) (k := k) parallel).complex.X.ι := by
  cases parallel <;> exact Equiv.refl _

private abbrev openCube (parallel : Bool) : Cx (FoamCat P k Bool) :=
  Cx.reindex (openDiagram (P := P) (k := k) parallel).complex (Bool × Bool) (openIndex parallel)

/-- The resolved bigon term before the two closing operations. -/
abbrev openTerm (parallel : Bool) (p : Bool × Bool) : FoamCat P k Bool :=
  ⟨Bool ⊕ Bool, Web.bigonResolution (cutSmoothing parallel p.1) (cutSmoothing parallel p.2),
    cutDegree p⟩

private theorem openVertex_eq (parallel : Bool) (p : Bool × Bool) :
    (openCube (P := P) (k := k) parallel).X.X p = openTerm parallel p := by
  cases parallel
  · exact FoamCat.antiparallel_resolution_obj p.1 p.2
  · exact FoamCat.parallel_resolution_obj p.1 p.2

private abbrev closingFunctor (b : Bool) : FoamCat P k Bool ⥤ FoamCat P k Unit :=
  (FoamCat.reglue (swap false true)).comp (FoamCat.reindex (Bent.cut b))

private theorem chart_map {X Y X' Y' : FoamCat P k Bool} (b : Bool)
    (hX : X = X') (hY : Y = Y') (f : X ⟶ Y) :
    (eqToIso (congrArg (closingFunctor b).obj hX)).inv ≫ (closingFunctor b).map f ≫
      (eqToIso (congrArg (closingFunctor b).obj hY)).hom =
    (closingFunctor b).map ((eqToIso hX).inv ≫ f ≫ (eqToIso hY).hom) := by
  cases hX
  cases hY
  simp

/-- The actual open Reidemeister II differential between its resolved webs. -/
def openDifferential (parallel : Bool) (p q : Bool × Bool) :
    openTerm (P := P) (k := k) parallel p ⟶ openTerm parallel q :=
  (eqToIso (openVertex_eq parallel p)).inv ≫ (openCube parallel).d p q ≫
    (eqToIso (openVertex_eq parallel q)).hom

/-- Closing either cut multiplies the open Reidemeister II matrix by the
source state projector. This statement uses the actual diagram complexes. -/
theorem cutDifferential_apply (parallel b : Bool) (p q : Bool × Bool) :
    (cutDifferential (P := P) (k := k) parallel b p q).val =
      (closedResolution b (cutSmoothing parallel p.1) (cutSmoothing parallel p.2)).proj ⬝
        (openDifferential (P := P) (k := k) parallel p q).val := by
  cases parallel
  · exact congrArg Subtype.val (chart_map b (openVertex_eq false p)
          (openVertex_eq false q)
      ((openCube false).d p q))
  · exact congrArg Subtype.val (chart_map b (openVertex_eq true p)
          (openVertex_eq true q)
      ((openCube true).d p q))

private theorem openCube_deg (parallel : Bool) (p : Bool × Bool) :
    (openCube (P := P) (k := k) parallel).deg p = cutDegree p := by
  cases parallel <;> rfl

private theorem openDifferential_zero (parallel : Bool) (p q : Bool × Bool)
    (h : cutDegree q ≠ cutDegree p + 1) :
    openDifferential (P := P) (k := k) parallel p q = 0 := by
  have hz : (openCube (P := P) (k := k) parallel).d p q = 0 :=
    Classical.byContradiction fun hn => h ((openCube_deg parallel q).symm.trans
      (((openCube parallel).d_deg p q hn).trans (congrArg (· + 1) (openCube_deg parallel p))))
  rw [openDifferential, hz, Limits.zero_comp, Limits.comp_zero]

/-- Away from the four smoothing edges the actual cut differential vanishes,
including the two off-diagonal entries between the middle terms. -/
theorem cutDifferential_zero (parallel b : Bool) (p q : Bool × Bool)
    (h : cutDegree q ≠ cutDegree p + 1) :
    cutDifferential (P := P) (k := k) parallel b p q = 0 := by
  apply FoamCat.hom_ext
  rw [cutDifferential_apply, openDifferential_zero _ _ _ h, FoamCat.zero_val, Matrix.mul_zero,
    FoamCat.zero_val]

omit [Invertible (2 : R)] in
private theorem project_saddle (b s t : Bool) (a a' : Bool ⊕ Bool) :
    (closedResolution b s t).proj ⬝ (Web.bigonResolution s t).saddleMat P a a' =
      (closedResolution b s t).saddleMat P a a' :=
  (congrArg ((closedResolution b s t).proj ⬝ ·)
    (Web.reglue_saddleMat (P := P) (Web.bigonResolution s t) (swap false true) a a').symm).trans
      (Web.reindex_saddleMat _ _ _ _)

/-- The actual closed differential reduces to the corresponding open signed
saddle equation. Closure introduces no new sign. -/
theorem cutDifferential_of_open (parallel b : Bool) (p q : Bool × Bool)
    (h : (openDifferential (P := P) (k := k) parallel p q).val =
      signedDifferentialMatrix (P := P)
        (Web.bigonResolution (cutSmoothing parallel p.1) (cutSmoothing parallel p.2)) p q) :
    (cutDifferential (P := P) (k := k) parallel b p q).val =
      cutDifferentialMatrix (P := P) parallel b p q := by
  rw [cutDifferential_apply, h]
  simp only [cutDifferentialMatrix, signedDifferentialMatrix]
  split_ifs <;> simp only [Matrix.mul_zero, Matrix.mul_neg, project_saddle]

private theorem transport_val {C : Type} {X Y U V : FoamCat P k C}
    (hX : X = U) (hY : Y = V) (f : X ⟶ Y) (σ : U.E → Bool) (τ : V.E → Bool) :
    ((eqToIso hX).inv ≫ f ≫ (eqToIso hY).hom).val σ τ =
      f.val (σ ∘ cast (congrArg FoamCat.E hX)) (τ ∘ cast (congrArg FoamCat.E hY)) := by
  cases hX
  cases hY
  simp
  rfl

private theorem antiparallel_first_initial (σ : Bool ⊕ Bool → Bool) :
    ((Web.bigonResolution false false).Adm σ ∧ σ (.inl false) = σ (.inl true)) ↔
      (Web.bigonResolution false false).Adm σ := by
  simp only [Web.bigonResolution_adm, Bool.not_false]
  decide +revert

private theorem antiparallel_second_final (σ : Bool ⊕ Bool → Bool) :
    ((Web.bigonResolution true false).Adm σ ∧ σ (.inr false) = σ (.inr true)) ↔
      (Web.bigonResolution true true).Adm σ := by
  simp only [Web.bigonResolution_adm, Bool.not_true]
  decide +revert

set_option maxHeartbeats 800000 in
-- Compare the dependent arc types of the two fixed antiparallel edges.
private theorem openFirstAnti (j : Bool) :
    (openDifferential (P := P) (k := k) false (false, j) (true, j)).val =
      (Web.bigonResolution false j).saddleMat P (.inl false) (.inl true) := by
  cases j with
  | false =>
    calc
      _ = (FoamCat.RII.edgeA (P := P) (k := k)).val := by
        ext σ τ
        exact transport_val (openVertex_eq (P := P) (k := k) false (false, false))
          (openVertex_eq false (true, false))
          FoamCat.RII.edgeA σ τ
      _ = _ := by
        rw [FoamCat.RII.edgeA_val, Web.saddleMat]
        exact congrArg Matrix.diagonal (funext fun σ =>
          congrArg (· * (P.r (σ (.inl false)) : R))
            (Web.chi_congr (antiparallel_first_initial σ).symm))
  | true =>
    calc
      _ = (FoamCat.RII.edgeD (P := P) (k := k)).val := by
        ext σ τ
        exact transport_val (openVertex_eq (P := P) (k := k) false (false, true))
          (openVertex_eq false (true, true))
          FoamCat.RII.edgeD σ τ
      _ = _ := FoamCat.RII.edgeD_val

set_option maxHeartbeats 800000 in
-- Compare the dependent arc types of the two fixed antiparallel edges.
private theorem openSecondAnti (i : Bool) :
    (openDifferential (P := P) (k := k) false (i, false) (i, true)).val =
      if i then (Web.bigonResolution i false).saddleMat P (.inr false) (.inr true)
      else -(Web.bigonResolution i false).saddleMat P (.inr false) (.inr true) := by
  cases i with
  | false =>
    calc
      _ = (FoamCat.RII.edgeB (P := P) (k := k)).val := by
        ext σ τ
        exact transport_val (openVertex_eq (P := P) (k := k) false (false, false))
          (openVertex_eq false (false, true))
          FoamCat.RII.edgeB σ τ
      _ = _ := FoamCat.RII.edgeB_val
  | true =>
    calc
      _ = (FoamCat.RII.edgeC (P := P) (k := k)).val := by
        ext σ τ
        exact transport_val (openVertex_eq (P := P) (k := k) false (true, false))
          (openVertex_eq false (true, true))
          FoamCat.RII.edgeC σ τ
      _ = _ := by
        rw [FoamCat.RII.edgeC_val]
        change _ = (Web.bigonResolution true false).saddleMat P (.inr false) (.inr true)
        rw [Web.saddleMat]
        exact congrArg Matrix.diagonal (funext fun σ =>
          congrArg (· * (P.r (σ (.inr false)) : R))
            (Web.chi_congr (antiparallel_second_final σ).symm))

omit [Invertible (2 : R)] in
private theorem saddleMat_reverse (second s t : Bool) :
    let p := changedState second s t
    ((Web.bigonResolution s t).saddleMat P (activeArc second false)
        (activeArc second true)).transpose =
      (Web.bigonResolution p.1 p.2).saddleMat P (activeArc second false)
        (activeArc second true) := by
  dsimp only
  simp only [Web.saddleMat, Matrix.diagonal_transpose]
  apply congrArg Matrix.diagonal
  funext σ
  apply congrArg (· * (P.r (σ (activeArc second false)) : R))
  apply Web.chi_congr
  simp only [Web.bigonResolution_adm]
  decide +revert

set_option maxHeartbeats 1200000 in
-- Resolve the two pairs of dependent parallel and antiparallel web types.
private theorem openFirstParallel (j : Bool) :
    (openDifferential (P := P) (k := k) true (false, j) (true, j)).val =
      (Web.bigonResolution true (!j)).saddleMat P (.inl false) (.inl true) := by
  cases j with
  | false =>
    calc
      _ = (FoamCat.RII.edgePB (P := P) (k := k)).val := by
        ext σ τ
        exact transport_val (openVertex_eq (P := P) (k := k) true (false, false))
          (openVertex_eq true (true, false))
          FoamCat.RII.edgePB σ τ
      _ = _ := by
        rw [FoamCat.RII.edgePB_val, FoamCat.RII.edgeD_val]
        exact saddleMat_reverse (P := P) false false true
  | true =>
    calc
      _ = (FoamCat.RII.edgePC (P := P) (k := k)).val := by
        ext σ τ
        exact transport_val (openVertex_eq (P := P) (k := k) true (false, true))
          (openVertex_eq true (true, true))
          FoamCat.RII.edgePC σ τ
      _ = _ := by
        have h : (FoamCat.RII.edgeA (P := P) (k := k)).val =
            (openDifferential (P := P) (k := k) false (false, false) (true, false)).val := by
          ext σ τ
          exact (transport_val (openVertex_eq (P := P) (k := k) false (false, false))
          (openVertex_eq false (true, false))
            FoamCat.RII.edgeA σ τ).symm
        rw [FoamCat.RII.edgePC_val, h, openFirstAnti]
        exact saddleMat_reverse (P := P) false false false

set_option maxHeartbeats 1200000 in
-- Resolve the two pairs of dependent parallel and antiparallel web types.
private theorem openSecondParallel (i : Bool) :
    (openDifferential (P := P) (k := k) true (i, false) (i, true)).val =
      if i then (Web.bigonResolution (!i) true).saddleMat P (.inr false) (.inr true)
      else -(Web.bigonResolution (!i) true).saddleMat P (.inr false) (.inr true) := by
  cases i with
  | false =>
    calc
      _ = (FoamCat.RII.edgePA (P := P) (k := k)).val := by
        ext σ τ
        exact transport_val (openVertex_eq (P := P) (k := k) true (false, false))
          (openVertex_eq true (false, true))
          FoamCat.RII.edgePA σ τ
      _ = _ := by
        have h : (FoamCat.RII.edgeC (P := P) (k := k)).val =
            (openDifferential (P := P) (k := k) false (true, false) (true, true)).val := by
          ext σ τ
          exact (transport_val (openVertex_eq (P := P) (k := k) false (true, false))
          (openVertex_eq false (true, true))
            FoamCat.RII.edgeC σ τ).symm
        rw [FoamCat.RII.edgePA_val, h, openSecondAnti]
        exact congrArg Neg.neg (saddleMat_reverse (P := P) true true false)
  | true =>
    calc
      _ = (FoamCat.RII.edgePD (P := P) (k := k)).val := by
        ext σ τ
        exact transport_val (openVertex_eq (P := P) (k := k) true (true, false))
          (openVertex_eq true (true, true))
          FoamCat.RII.edgePD σ τ
      _ = _ := by
        have h : (FoamCat.RII.edgeB (P := P) (k := k)).val =
            (openDifferential (P := P) (k := k) false (false, false) (false, true)).val := by
          ext σ τ
          exact (transport_val (openVertex_eq (P := P) (k := k) false (false, false))
          (openVertex_eq false (false, true))
            FoamCat.RII.edgeB σ τ).symm
        rw [FoamCat.RII.edgePD_val, h, openSecondAnti]
        change
          -(-(Web.bigonResolution false false).saddleMat P (.inr false) (.inr true)).transpose =
            (Web.bigonResolution false true).saddleMat P (.inr false) (.inr true)
        rw [Matrix.transpose_neg, neg_neg]
        exact saddleMat_reverse (P := P) true false false

private theorem cubeSupport (i j u v : Bool) :
    cutDegree (u, v) = cutDegree (i, j) + 1 ↔
      (i = false ∧ u = true ∧ j = v) ∨ (j = false ∧ v = true ∧ i = u) := by
  decide +revert

private theorem openDifferential_signed (parallel : Bool) (p q : Bool × Bool) :
    (openDifferential (P := P) (k := k) parallel p q).val =
      signedDifferentialMatrix (P := P)
        (Web.bigonResolution (cutSmoothing parallel p.1) (cutSmoothing parallel p.2)) p q := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨u, v⟩
  simp only [signedDifferentialMatrix]
  by_cases hfirst : i = false ∧ u = true ∧ j = v
  · rw [ite_eq_left hfirst]
    obtain ⟨rfl, rfl, rfl⟩ := hfirst
    cases parallel
    · exact openFirstAnti j
    · exact openFirstParallel j
  · rw [ite_eq_right hfirst]
    by_cases hsecond : j = false ∧ v = true ∧ i = u
    · rw [ite_eq_left hsecond]
      obtain ⟨rfl, rfl, rfl⟩ := hsecond
      cases parallel
      · exact openSecondAnti i
      · exact openSecondParallel i
    · rw [ite_eq_right hsecond, openDifferential_zero _ _ _ (fun h =>
        ((cubeSupport i j u v).mp h).elim hfirst hsecond), FoamCat.zero_val]

/-- The saddle table is the differential of the actual placed crossing
complex, with the sign of the second crossing inherited from the tensor. -/
theorem cutDifferential_eq (parallel b : Bool) (p q : Bool × Bool) :
    (cutDifferential (P := P) (k := k) parallel b p q).val =
      cutDifferentialMatrix (P := P) parallel b p q :=
  cutDifferential_of_open parallel b p q (openDifferential_signed parallel p q)

/-- The cut exchange is an isomorphism of the actual MM14 endpoint complexes. -/
@[expose] def planarCutIso (parallel : Bool) :
    (bigon (P := P) (k := k) parallel false).complex ≅ (bigon parallel true).complex :=
  cutEndpointIso parallel (cutDifferential_eq parallel)

end ExoticS4.Gl2.Tangle.MovieMove.MM14
