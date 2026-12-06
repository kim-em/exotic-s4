/- The MM14 comparison of the full R2 endpoint contractions (BN l.1930–1938). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM14Differential

/-!
# Compression of the MM14 cut comparison

The open R2 inclusion and projection contribute the surviving cylinder and
the cup–cap correction. Both contributions are evaluated across the actual
cut isomorphism.
-/

public noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle.MovieMove.MM14
open CategoryTheory Equiv MovieTool
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private def charts (b : Bool) :
    survivor (P := P) (k := k) b ≅
      ⟨Bool ⊕ Bool, closedResolution b false true, 0⟩ :=
  (FoamCat.reindex (Bent.cut b)).mapIso ((FoamCat.reglue (swap false true)).mapIso FoamCat.RII.isoC)

private theorem adm_core (b : Bool) (σ : Bool → Bool) :
    (survivor (P := P) (k := k) b).web.Adm σ := by
  change (((FoamCat.swapArcs (P := P) (k := k)).web.reglue (swap false true)).reindex
    (Bent.cut b)).Adm σ
  rw [reglued_swap_web]
  exact fun a _ => rfl

private theorem adm_middle (b : Bool) (σ : Bool → Bool) :
    (closedResolution b false true).Adm (FoamCat.RII.expandC σ) := by
  rw [closedState_iff]
  intro a ha
  rcases a with ((_ | _) | (_ | _)) <;> rfl

private theorem chart_hom (b : Bool) (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (charts (P := P) (k := k) b).hom.val σ τ = Web.chi (τ = FoamCat.RII.expandC σ) := by
  change ((survivor (P := P) (k := k) b).web.proj ⬝ (FoamCat.RII.isoC (P := P) (k := k)).hom.val)
    σ τ = _
  rw [Web.proj, Matrix.diagonal_mul, Web.chi_pos (adm_core b σ), one_mul]
  exact FoamCat.RII.isoC_hom_apply σ τ

private theorem chart_inv (b : Bool) (σ : Bool ⊕ Bool → Bool) (τ : Bool → Bool) :
    (charts (P := P) (k := k) b).inv.val σ τ = Web.chi (σ = FoamCat.RII.expandC τ) := by
  change ((closedResolution b false true).proj ⬝ (FoamCat.RII.isoC (P := P) (k := k)).inv.val)
    σ τ = _
  rw [Web.proj, Matrix.diagonal_mul, FoamCat.RII.isoC_inv_apply]
  by_cases h : σ = FoamCat.RII.expandC τ
  · subst σ
    simp only [Web.chi_pos (adm_middle b τ), one_mul]
  · simp only [Web.chi_neg h, mul_zero]

private theorem expandC_injective : Function.Injective FoamCat.RII.expandC :=
  fun _ _ h => funext fun
    | false => congrFun h (.inl true)
    | true => congrFun h (.inr true)

private theorem survivorCompression_val (σ τ : Bool → Bool) :
    ((charts (P := P) (k := k) false).hom ≫ (termCylinder false true 0).hom ≫
      (charts true).inv).val σ τ = Web.chi (τ = σ ∘ swap false true) := by
  simp only [FoamCat.comp_val, Matrix.mul_apply, chart_hom, Web.chi, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [survivorCylinder_apply, chart_inv, Web.chi, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Web.chi_congr (expandC_injective.eq_iff.trans eq_comm)

private theorem preTransport {X Y Z : FoamCat P k Unit} (h : X = Y) (f : Y ⟶ Z)
    (σ : X.E → Bool) (τ : Z.E → Bool) :
    ((eqToIso h).hom ≫ f).val σ τ = f.val (σ ∘ cast (congrArg FoamCat.E h.symm)) τ := by
  cases h
  simp
  rfl

private theorem postTransport {X Y Z : FoamCat P k Unit} (h : Y = Z) (f : X ⟶ Z)
    (σ : X.E → Bool) (τ : Y.E → Bool) :
    (f ≫ (eqToIso h).inv).val σ τ = f.val σ (τ ∘ cast (congrArg FoamCat.E h.symm)) := by
  cases h
  simp
  rfl

private theorem preInverseTransport {X Y Z : FoamCat P k Unit} (h : Y = X) (f : Y ⟶ Z)
    (σ : X.E → Bool) (τ : Z.E → Bool) :
    ((eqToIso h).inv ≫ f).val σ τ = f.val (σ ∘ cast (congrArg FoamCat.E h)) τ := by
  cases h
  simp
  rfl

private theorem circleChange_val (σ τ : Bool → Bool) :
    ((circleIso (P := P) (k := k) false).inv ≫ (circleIso true).hom).val σ τ =
      Web.chi (τ = σ ∘ swap false true) := by
  simp only [circleIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Iso.inv_hom_id_assoc, Category.assoc]
  simp only [BentMorse.saddleSourceIso, Iso.refl_hom, Category.id_comp,
    Iso.trans_inv, Category.assoc]
  rw [preTransport, preInverseTransport, postTransport]
  change (((BentMorse.saddleSource (P := P) (k := k) false true).web.relabelMat
    (swap false true)).transpose) σ τ = _
  rw [Matrix.transpose_apply, Web.relabelMat]
  have ha : (BentMorse.saddleSource (P := P) (k := k) false true).web.Adm τ := by
    exact fun _ _ => rfl
  exact Web.chi_congr ((and_iff_right ha).trans eq_comm)

private theorem survivorCompression_eq :
    (charts (P := P) (k := k) false).hom ≫ (termCylinder false true 0).hom ≫
      (charts true).inv = (circleIso false).inv ≫ (circleIso true).hom := by
  apply FoamCat.hom_ext
  ext σ τ
  exact (survivorCompression_val σ τ).trans (circleChange_val σ τ).symm

private theorem survivorCompression_id :
    (circleIso (P := P) (k := k) false).hom ≫ (charts false).hom ≫
      (termCylinder false true 0).hom ≫ (charts true).inv ≫ (circleIso true).inv =
      𝟙 _ := by
  calc
    _ = (circleIso false).hom ≫ ((charts false).hom ≫ (termCylinder false true 0).hom ≫
        (charts true).inv) ≫ (circleIso true).inv := by simp only [Category.assoc]
    _ = _ := by rw [survivorCompression_eq]; simp only [Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id]

private instance decClosed (b s t : Bool) (σ : Bool ⊕ Bool → Bool) :
    Decidable (ClosedState b s t σ) := inferInstanceAs (Decidable
      (∀ a : Bool ⊕ Bool, a ≠ retainedArc b → σ (closedNext s t a) = σ a))

private theorem middleState (σ : Bool ⊕ Bool → Bool) :
    (ClosedState false true false σ ↔ ClosedState true true false σ) ∧
      (ClosedState false true false σ → exchangedColour true false σ = σ) := by
  decide +revert

omit [Invertible (2 : R)] in
private theorem middleProjs :
    ((closedResolution false true false).proj : Matrix _ _ R) =
      (closedResolution true true false).proj := by
  simp only [Web.proj, closedState_iff]
  exact congrArg Matrix.diagonal (funext fun σ => Web.chi_congr (middleState σ).1)

private theorem correctionCylinder_val :
    (termCylinder (P := P) (k := k) true false 0).hom.val =
      (closedResolution false true false).proj := by
  rw [termCylinder_val]
  ext σ τ
  simp only [Web.relabelMat, Web.proj_apply_chi, closedState_iff]
  exact Web.chi_congr
    ⟨fun ⟨h, e⟩ => ⟨h, (((exchangeArcs true false).eq_comp_symm _ _).mpr e).trans
      ((middleState σ).2 h) |>.symm⟩,
    fun ⟨h, e⟩ => ⟨h, ((exchangeArcs true false).eq_comp_symm _ _).mp
      (e.symm.trans ((middleState σ).2 h).symm)⟩⟩

private abbrev F (b : Bool) : FoamCat P k Bool ⥤ FoamCat P k Unit :=
  (FoamCat.reglue (swap false true)).comp (FoamCat.reindex (Bent.cut b))

/-- An open cup/cap correction which vanishes still vanishes after changing cuts
at the circle term. Here the cut exchange acts as identity on its colour states. -/
private theorem closedCorrection_zero {X Y : FoamCat P k Bool}
    (f : X ⟶ FoamCat.RII.resolution true false 0)
    (g : FoamCat.RII.resolution true false 0 ⟶ Y) (h : f ≫ g = 0) :
    ((F false).map f ≫ (termCylinder true false 0).hom ≫ (F true).map g).val = 0 := by
  rw [FoamCat.comp_val, FoamCat.comp_val, correctionCylinder_val]
  change ((F false).map f).val ⬝ ((closedResolution false true false).proj ⬝
    ((closedResolution true true false).proj ⬝ g.val)) = _
  have hp := ((F false).map f).property.supported.mul_proj
  change ((F false).map f).val ⬝ (closedResolution false true false).proj =
    ((F false).map f).val at hp
  rw [← middleProjs, ← Matrix.mul_assoc, hp, ← Matrix.mul_assoc, hp]
  change (((F false).obj X).web.proj ⬝ f.val) ⬝ g.val = _
  rw [Matrix.mul_assoc, ← FoamCat.comp_val, h, FoamCat.zero_val, Matrix.mul_zero]

private abbrev openDiagram (parallel : Bool) : Diagram P k Bool :=
  if parallel then ReidemeisterDiagram.parallelBigon else ReidemeisterDiagram.antiparallelBigon

private def openIndex (parallel : Bool) :
    Bool × Bool ≃ (openDiagram (P := P) (k := k) parallel).complex.X.ι := by
  cases parallel <;> exact Equiv.refl _

private theorem openIndex_anti (p : Bool × Bool) :
    openIndex (P := P) (k := k) false p = p := rfl

private theorem openIndex_parallel (p : Bool × Bool) :
    openIndex (P := P) (k := k) true p = p := rfl

private def openChart (parallel : Bool) (p : Bool × Bool) :
    (openDiagram (P := P) (k := k) parallel).complex.X.X (openIndex parallel p) ≅
      openTerm parallel p := by
  cases parallel
  · exact eqToIso (FoamCat.antiparallel_resolution_obj p.1 p.2)
  · exact eqToIso (FoamCat.parallel_resolution_obj p.1 p.2)

private def openIn (parallel : Bool) (p : Bool × Bool) :
    FoamCat.swapArcs (P := P) (k := k) ⟶ openTerm parallel p :=
  (Bent.localEquiv parallel).inv.f () (openIndex parallel p) ≫ (openChart parallel p).hom

private def openOut (parallel : Bool) (p : Bool × Bool) :
    openTerm (P := P) (k := k) parallel p ⟶ FoamCat.swapArcs :=
  (openChart parallel p).inv ≫ (Bent.localEquiv parallel).hom.f (openIndex parallel p) ()

open FoamCat.RII in
private def correctionIn (parallel : Bool) :
    FoamCat.swapArcs (P := P) (k := k) ⟶ resolution true false 0 :=
  if parallel then isoC.hom ≫ normV.inv ≫ (-(edgePD ≫ gammaActual)) ≫ normB.hom
  else isoC.hom ≫ (-(edgeD ≫ gamma))

open FoamCat.RII in
private def correctionOut (parallel : Bool) :
    resolution (P := P) (k := k) true false 0 ⟶ FoamCat.swapArcs :=
  if parallel then normB.inv ≫ (-(betaActual ≫ edgePB)) ≫ normV.hom ≫ isoC.inv
  else (-(beta ≫ edgeB)) ≫ isoC.inv

open FoamCat.RII in
private theorem correction_zero (parallel : Bool) :
    correctionIn (P := P) (k := k) parallel ≫ correctionOut parallel = 0 := by
  cases parallel <;>
    simp only [correctionIn, correctionOut, Bool.false_eq_true, ↓reduceIte, Category.assoc,
      Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, Iso.hom_inv_id_assoc]
  · rw [← Category.assoc (gamma (P := P) (k := k)) beta, gamma_beta,
      Limits.zero_comp, Limits.comp_zero,
      Limits.comp_zero]
  · rw [← Category.assoc (gammaActual (P := P) (k := k)) betaActual,
      gammaActual_betaActual, Limits.zero_comp,
      Limits.comp_zero, Limits.comp_zero, Limits.comp_zero]

private theorem openChart_survivor_parallel :
    openChart (P := P) (k := k) true (true, false) = FoamCat.RII.normV := rfl

private theorem openChart_circle_parallel :
    openChart (P := P) (k := k) true (false, true) = FoamCat.RII.normB := rfl

private theorem openChart_survivor_anti :
    openChart (P := P) (k := k) false (false, true) = Iso.refl _ := rfl

private theorem openChart_circle_anti :
    openChart (P := P) (k := k) false (true, false) = Iso.refl _ := rfl

local macro "reduce_open_r2" : tactic => `(tactic| (
  simp only [openIn, openOut, openIndex_anti, openIndex_parallel]
  simp only [correctionIn, correctionOut, Bent.localEquiv,
    FoamCat.antiparallelEquiv, FoamCat.parallelEquiv, FoamCat.RII.parallelEquiv,
    Cx.HEquiv.trans, Cx.HEquiv.ofIso, Cx.singleIso, Cx.singleMap, Cx.single,
    Cx.RIIDiamond.singleObj, Cx.RIIDiamond.obj, Cx.FourCube.obj, Cx.FourCube.normal,
    Cx.FourCubeSwap.obj, Cx.FourCubeSwap.normal, Equiv.refl_apply,
    Cx.RIIDiamond.equiv, Cx.RIIDiamond.inclusion, Cx.RIIDiamond.projection,
    Cx.RIIDiamond.inclusionMatrix, Cx.RIIDiamond.projectionMatrix,
    Cx.FourCube.extractIso, Cx.FourCube.toHom, Cx.FourCube.fromHom,
    Cx.FourCube.toMatrix, Cx.FourCube.fromMatrix,
    Cx.FourCubeSwap.extractIso, Cx.FourCubeSwap.toHom, Cx.FourCubeSwap.fromHom,
    Cx.FourCubeSwap.toMatrix, Cx.FourCubeSwap.fromMatrix,
    openChart_survivor_parallel, openChart_circle_parallel,
    openChart_survivor_anti, openChart_circle_anti,
    Iso.trans_hom, Iso.trans_inv, Iso.refl_hom, Iso.refl_inv, Iso.symm_hom, Iso.symm_inv,
    Cx.comp_f, Mat_.comp_apply, Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool,
    Bool.false_eq_true, ↓reduceIte, Limits.zero_comp, Limits.comp_zero, zero_add, add_zero,
    Category.assoc, Category.id_comp, Category.comp_id, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc,
    Iso.inv_hom_id, Iso.hom_inv_id]
  erw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Limits.zero_comp, Limits.comp_zero, zero_add,
    add_zero, Category.assoc, Category.id_comp, Category.comp_id, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id_assoc, Iso.inv_hom_id, Iso.hom_inv_id] <;>
    repeat' first
      | erw [Category.id_comp]
      | erw [Category.comp_id]
      | erw [Category.assoc]
      | erw [Iso.inv_hom_id_assoc]
      | erw [Iso.hom_inv_id_assoc]))


set_option maxHeartbeats 850000 in
-- Expand the original R2 equivalence through its finite matrices.
private theorem openIn_survivor_anti :
    openIn (P := P) (k := k) false (false, true) = FoamCat.RII.isoC.hom := by
  reduce_open_r2

set_option maxHeartbeats 850000 in
-- Expand the original R2 equivalence through its finite matrices.
private theorem openOut_survivor_anti :
    openOut (P := P) (k := k) false (false, true) = FoamCat.RII.isoC.inv := by
  reduce_open_r2

set_option maxHeartbeats 850000 in
-- Expand the original R2 equivalence through its finite matrices.
private theorem openIn_survivor_parallel :
    openIn (P := P) (k := k) true (true, false) = FoamCat.RII.isoC.hom := by
  reduce_open_r2

set_option maxHeartbeats 850000 in
-- Expand the original R2 equivalence through its finite matrices.
private theorem openOut_survivor_parallel :
    openOut (P := P) (k := k) true (true, false) = FoamCat.RII.isoC.inv := by
  reduce_open_r2

set_option maxHeartbeats 850000 in
-- Expand the original R2 equivalence through its finite matrices.
private theorem openIn_correction_anti :
    openIn (P := P) (k := k) false (true, false) = correctionIn false := by
  reduce_open_r2

set_option maxHeartbeats 850000 in
-- Expand the original R2 equivalence through its finite matrices.
private theorem openOut_correction_anti :
    openOut (P := P) (k := k) false (true, false) = correctionOut false := by
  reduce_open_r2

set_option maxHeartbeats 850000 in
-- Expand the original R2 equivalence through its finite matrices.
private theorem openIn_correction_parallel :
    openIn (P := P) (k := k) true (false, true) = correctionIn true := by
  reduce_open_r2

set_option maxHeartbeats 850000 in
-- Expand the original R2 equivalence through its finite matrices.
private theorem openOut_correction_parallel :
    openOut (P := P) (k := k) true (false, true) = correctionOut true := by
  reduce_open_r2

private theorem openDegree (parallel : Bool) (p : Bool × Bool) :
    (openDiagram (P := P) (k := k) parallel).complex.deg (openIndex parallel p) =
      cutDegree p := by
  cases parallel <;> rfl

private theorem openIn_zero (parallel : Bool) (p : Bool × Bool) (h : cutDegree p ≠ 0) :
    openIn (P := P) (k := k) parallel p = 0 := by
  have hf : (Bent.localEquiv (P := P) (k := k) parallel).inv.f () (openIndex parallel p) = 0 :=
    Classical.byContradiction fun hf => h (by
      simpa only [openDegree, Cx.single, zero_add] using (Bent.localEquiv parallel).inv.deg () _ hf)
  rw [openIn, hf, Limits.zero_comp]

private theorem eqToHom_f {C : Type} {K L : Cx (FoamCat P k C)} (h : K = L) :
    (eqToHom h).f = eqToHom (congrArg Cx.X h) := by
  cases h
  rfl

local macro "reduce_survivor_iso" : tactic => `(tactic|
  simp only [survivorComplexIso, survivor, Iso.trans_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, eqToIso.hom, eqToIso.inv, eqToHom_map,
    Cx.singleIso, Cx.singleMap, Iso.symm_hom, Iso.symm_inv, Cx.comp_f, Mat_.comp_apply,
    Cx.single, Cx.map, Functor.mapMat_, Fintype.sum_unique, eqToHom_f, eqToHom_refl,
    Cx.id_f, PUnit.default_eq_unit, Mat_.id_apply_self, Functor.map_id, Category.assoc,
    Category.id_comp, Category.comp_id])

private theorem survivorComplexIso_hom_f (b : Bool) :
    (survivorComplexIso (P := P) (k := k) b).hom.f () () = (circleIso b).inv := by
  reduce_survivor_iso
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

private theorem survivorComplexIso_inv_f (b : Bool) :
    (survivorComplexIso (P := P) (k := k) b).inv.f () () = (circleIso b).hom := by
  reduce_survivor_iso
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

private theorem closedChart_eq (parallel b : Bool) (p : Bool × Bool) :
    vertexChart (P := P) (k := k) parallel b p = (F b).mapIso (openChart parallel p) := by
  cases parallel <;> apply Iso.ext <;>
    simp only [vertexChart, openChart, Functor.mapIso_hom, eqToIso.hom, eqToHom_map,
      F]

private theorem includedTerm (parallel b : Bool) (p : Bool × Bool) :
    (toCircle (P := P) (k := k) parallel b).inv.f () (cutIndex parallel b p) ≫
      (vertexChart parallel b p).hom = (circleIso b).hom ≫ (F b).map (openIn parallel p) := by
  have hi := survivorComplexIso_inv_f (P := P) (k := k) b
  rw [closedChart_eq]
  cases parallel <;>
    simp only [toCircle, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Cx.comp_f, Mat_.comp_apply,
      Cx.HEquiv.map, Cx.single, Cx.map, Functor.mapMat_, Functor.comp_map,
      cutIndex, openIndex, F,
      Fintype.sum_unique, hi, Functor.mapIso_hom, openIn, Functor.map_comp, Category.assoc] <;> rfl

private theorem projectedTerm (parallel b : Bool) (p : Bool × Bool) :
    (vertexChart (P := P) (k := k) parallel b p).inv ≫
      (toCircle parallel b).hom.f (cutIndex parallel b p) () =
      (F b).map (openOut parallel p) ≫ (circleIso b).inv := by
  have hi := survivorComplexIso_hom_f (P := P) (k := k) b
  rw [closedChart_eq]
  cases parallel <;>
    simp only [toCircle, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Cx.comp_f, Mat_.comp_apply,
      Cx.HEquiv.map, Cx.single, Cx.map, Functor.mapMat_, Functor.comp_map,
      cutIndex, openIndex, F,
      Fintype.sum_unique, hi, Functor.mapIso_inv, openOut, Functor.map_comp, Category.assoc] <;> rfl

private theorem reindex_refl_hom_f {C : Type} (K : Cx (FoamCat P k C)) :
    (Cx.reindexIso K K.X.ι (Equiv.refl _)).hom.f = 𝟙 K.X := by
  classical
  refine Mat_.hom_ext _ _ fun i j => ?_
  change MatIndex.coordinateHom (Equiv.refl K.X.ι) (fun _ => Iso.refl _) i j = _
  unfold MatIndex.coordinateHom
  dsimp only [Equiv.refl, Equiv.coe_fn_mk, id_eq, Cx.reindex]
  by_cases h : i = j
  · subst j
    simp only [dite_true, eqToHom_refl, Iso.refl_hom, Category.comp_id, Mat_.id_apply_self]
  · erw [dite_eq_right h, Mat_.id_apply_of_ne K.X i j h]

private theorem reindex_refl_inv_f {C : Type} (K : Cx (FoamCat P k C)) :
    (Cx.reindexIso K K.X.ι (Equiv.refl _)).inv.f = 𝟙 K.X := by
  classical
  refine Mat_.hom_ext _ _ fun i j => ?_
  change MatIndex.coordinateInv (Equiv.refl K.X.ι) (fun _ => Iso.refl _) i j = _
  unfold MatIndex.coordinateInv
  dsimp only [Equiv.refl, Equiv.coe_fn_mk, id_eq, Cx.reindex]
  by_cases h : i = j
  · subst j
    simp only [dite_true, eqToHom_refl, Iso.refl_inv, Category.id_comp, Mat_.id_apply_self]
  · erw [dite_eq_right (fun e => h e.symm), Mat_.id_apply_of_ne K.X i j h]

private theorem cutRow (parallel : Bool) (p : Bool × Bool) :
    ((planarCutIso (P := P) (k := k) parallel).hom.f ≫ (toCircle parallel true).hom.f)
        (cutIndex parallel false p) () =
      (endpointTermCylinder parallel p).hom ≫
        (toCircle parallel true).hom.f (cutIndex parallel true p) () := by
  cases parallel <;>
    simp only [planarCutIso, cutEndpointIso, Iso.trans_hom, Iso.symm_hom, Cx.comp_f,
      cutIndex, cutCubeIso, Cx.coordinateIso]
  all_goals
    erw [reindex_refl_inv_f, reindex_refl_hom_f]
    simp only [Category.id_comp]
    erw [Category.comp_id, MatIndex.coordinateHom_comp]
    rfl

private theorem compressedSum (parallel : Bool) :
    (compressEndpoint (P := P) (k := k) parallel (planarCutIso parallel).hom).f () () =
      ∑ p : Bool × Bool,
        (circleIso false).hom ≫ (F false).map (openIn parallel p) ≫
          (termCylinder (cutSmoothing parallel p.1) (cutSmoothing parallel p.2)
            (cutDegree p)).hom ≫ (F true).map (openOut parallel p) ≫ (circleIso true).inv := by
  have h (p : Bool × Bool) :
      (toCircle (P := P) (k := k) parallel false).inv.f () (cutIndex parallel false p) ≫
        (endpointTermCylinder parallel p).hom ≫
          (toCircle parallel true).hom.f (cutIndex parallel true p) () =
        (circleIso false).hom ≫ (F false).map (openIn parallel p) ≫
          (termCylinder (cutSmoothing parallel p.1) (cutSmoothing parallel p.2)
            (cutDegree p)).hom ≫ (F true).map (openOut parallel p) ≫ (circleIso true).inv := by
    let c := (termCylinder (P := P) (k := k)
      (cutSmoothing parallel p.1) (cutSmoothing parallel p.2) (cutDegree p)).hom
    simpa only [endpointTermCylinder, Iso.trans_hom, Iso.symm_hom, Category.assoc, c] using
      congrArg₂ (fun f g => f ≫ c ≫ g) (includedTerm parallel false p)
        (projectedTerm parallel true p)
  change ((toCircle parallel false).inv.f ≫
    ((planarCutIso parallel).hom.f ≫ (toCircle parallel true).hom.f)) () () = _
  rw [Mat_.comp_apply]
  cases parallel
  · exact Finset.sum_congr rfl fun p _ =>
      (congrArg ((toCircle (P := P) (k := k) false false).inv.f () p ≫ ·)
        (cutRow false p)).trans (h p)
  · exact Finset.sum_congr rfl fun p _ =>
      (congrArg ((toCircle (P := P) (k := k) true false).inv.f () p ≫ ·)
        (cutRow true p)).trans (h p)

private theorem correctionBlock_zero (parallel : Bool) :
    (circleIso (P := P) (k := k) false).hom ≫ (F false).map (correctionIn parallel) ≫
      (termCylinder true false 0).hom ≫ (F true).map (correctionOut parallel) ≫
      (circleIso true).inv = 0 := by
  have h : (F false).map (correctionIn (P := P) (k := k) parallel) ≫
      (termCylinder true false 0).hom ≫ (F true).map (correctionOut parallel) = 0 :=
    FoamCat.hom_ext (closedCorrection_zero _ _ (correction_zero parallel))
  calc
    _ = (circleIso false).hom ≫ ((F false).map (correctionIn parallel) ≫
          (termCylinder true false 0).hom ≫ (F true).map (correctionOut parallel)) ≫
          (circleIso true).inv := by simp only [Category.assoc]
    _ = _ := by rw [h, Limits.zero_comp, Limits.comp_zero]

/-- Compressing the full MM14 cut isomorphism gives the identity on the
interval and circle, including both correction terms from R2. -/
theorem compressPlanarCut_eq (parallel : Bool) :
    compressEndpoint (P := P) (k := k) parallel (planarCutIso parallel).hom = 𝟙 _ := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun (a b : Unit) => ?_
  cases a
  cases b
  rw [Cx.id_f, Mat_.id_apply_self, compressedSum]
  cases parallel <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, openIn_survivor_anti,
      openIn_survivor_parallel, openOut_survivor_anti, openOut_survivor_parallel,
      openIn_correction_anti, openIn_correction_parallel, openOut_correction_anti,
      openOut_correction_parallel, openIn_zero _ (false, false) (by decide),
      openIn_zero _ (true, true) (by decide), Functor.map_zero, Limits.zero_comp,
      Limits.comp_zero, zero_add, add_zero, cutSmoothing, cutDegree]
  · exact (congrArg₂ (· + ·) (correctionBlock_zero (P := P) (k := k) false)
      (survivorCompression_id (P := P) (k := k))).trans (zero_add _)
  · exact (congrArg₂ (· + ·) (survivorCompression_id (P := P) (k := k))
      (correctionBlock_zero (P := P) (k := k) true)).trans (add_zero _)

/-- The cut cylinder realizes the homotopy class of the R2 endpoint map. -/
theorem planarCut_homotopic_endpointComparison (parallel : Bool) :
    Cx.Homotopic (planarCutIso (P := P) (k := k) parallel).hom
      (endpointComparison parallel).hom :=
  endpointComparison_of_compress parallel _ (compressPlanarCut_eq parallel)

/-- Both presented birth and death readings compare through the actual planar cut. -/
theorem planarCut_eventComparison (parallel : Bool) :
    Cx.Homotopic ((down (P := P) (k := k) parallel false).map Event.map ≫
        (planarCutIso parallel).hom) ((down parallel true).map Event.map) ∧
      Cx.Homotopic ((planarCutIso (P := P) (k := k) parallel).hom ≫
        (up parallel true).map Event.map)
        ((up (P := P) (k := k) parallel false).map Event.map) :=
  eventComparison_of_compress parallel _ (compressPlanarCut_eq parallel)

/-- The two downward readings compare across the actual cut after their
individual integral cup coefficients have been checked (ETW l.2322–2351). -/
theorem down_eval_comparison [CharZero R] (parallel : Bool)
    (left : (Diagram.flat (birthSource (P := P) (k := ℤ))).complex ⟶
      (bigon parallel false).complex)
    (right : (Diagram.flat (birthSource (P := P) (k := ℤ))).complex ⟶
      (bigon parallel true).complex)
    (hl : (Cx.singleSimpleLocalHom 0 downIntegralCoordinate).coefficient
      ((downReduction parallel false).bend left) = 1)
    (hr : (Cx.singleSimpleLocalHom 0 downIntegralCoordinate).coefficient
      ((downReduction parallel true).bend right) = 1) :
    Cx.Homotopic (left ≫ (planarCutIso parallel).hom) right := by
  have hL := (downReduction parallel false).compare_one
    (Cx.singleSimpleLocalHom 0 downIntegralCoordinate) hl (down_integral_one parallel false)
  have hR := (downReduction parallel true).compare_one
    (Cx.singleSimpleLocalHom 0 downIntegralCoordinate) hr (down_integral_one parallel true)
  exact (hL.comp_left (planarCutIso parallel).hom).trans
    ((planarCut_eventComparison parallel).1.trans hR.symm)

/-- The two upward readings compare across the actual cut after their
individual integral cap coefficients have been checked (BN l.1937–1938). -/
theorem up_eval_comparison [CharZero R] (parallel : Bool)
    (left : (bigon (P := P) (k := ℤ) parallel false).complex ⟶
      (Diagram.flat deathTarget).complex)
    (right : (bigon (P := P) (k := ℤ) parallel true).complex ⟶
      (Diagram.flat deathTarget).complex)
    (hl : (Cx.singleSimpleLocalHom 0 upIntegralCoordinate).coefficient
      ((upReduction parallel false).bend left) = 1)
    (hr : (Cx.singleSimpleLocalHom 0 upIntegralCoordinate).coefficient
      ((upReduction parallel true).bend right) = 1) :
    Cx.Homotopic ((planarCutIso parallel).hom ≫ right) left := by
  have hL := (upReduction parallel false).compare_one
    (Cx.singleSimpleLocalHom 0 upIntegralCoordinate) hl (up_integral_one parallel false)
  have hR := (upReduction parallel true).compare_one
    (Cx.singleSimpleLocalHom 0 upIntegralCoordinate) hr (up_integral_one parallel true)
  exact (hR.comp_right (planarCutIso parallel).hom).trans
    ((planarCut_eventComparison parallel).2.trans hL.symm)

end ExoticS4.Gl2.Tangle.MovieMove.MM14
