/- Exact oriented entries of the mixed R3 Gaussian maps (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.CxCancelEntries
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeMixedSchurComparison
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeNormalization
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveNormalization

/-!
# Mixed signed R3 primitive normalization

The two Gaussian cancellations preserve the oriented row and column.
The two matching cylinders read the same original nine-arc state.
This computes both actual mixed entries and supplies all six compatible
inputs of the signed R3 normalization target.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false

private theorem comp_entry_of_row {A : Type*} [Category A] [Preadditive A]
    {K L M : Cx A} (f : K ⟶ L) (g : L ⟶ M) (i : K.X.ι) (j : M.X.ι)
    (t : L.X.ι) (off : ∀ b, b ≠ t → f.f i b = 0) :
    (f ≫ g).f i j = f.f i t ≫ g.f t j := by
  classical
  rw [Cx.comp_f, Mat_.comp_apply, Finset.sum_eq_single t]
  · intro b _ hb
    simp only [off b hb, Limits.zero_comp]
  · simp

private theorem comp_entry_of_column {A : Type*} [Category A] [Preadditive A]
    {K L M : Cx A} (f : K ⟶ L) (g : L ⟶ M) (i : K.X.ι) (j : M.X.ι)
    (t : L.X.ι) (off : ∀ b, b ≠ t → g.f b j = 0) :
    (f ≫ g).f i j = f.f i t ≫ g.f t j := by
  classical
  rw [Cx.comp_f, Mat_.comp_apply, Finset.sum_eq_single t]
  · intro b _ hb
    simp only [off b hb, Limits.comp_zero]
  · simp

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private def mixedOrientedVertex (w p q : Bool) :
    (signedWord (P := P) (k := k) w p q (!p)).complex.X.ι :=
  (mixedCommonExpandedIndex w p q 4).1

private theorem mixedOriented_fiber (w p q : Bool)
    (j : (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.ι)
    (h : j.1 = mixedOrientedVertex w p q) : j = mixedCommonExpandedIndex w p q 4 := by
  have hcard : Fintype.card (signedDeloopedVertex (P := P) (k := k) w p q (!p)
      (mixedOrientedVertex w p q)).ι = 1 := by
    have hne : mixedOrientedVertex (P := P) (k := k) w p q ≠ signedCircleIndex w p q (!p) :=
      mixedCommon_ne_circle w p q 4
    rw [signedDeloopedVertex_card, ite_eq_right hne]
  let : Subsingleton (signedDeloopedVertex (P := P) (k := k) w p q (!p)
      (mixedOrientedVertex w p q)).ι :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  rcases j with ⟨v, t⟩
  change v = mixedOrientedVertex w p q at h
  subst v
  exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))

private theorem mixedDeloop_oriented_row (w p q : Bool)
    (j : (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.ι)
    (hj : j ≠ mixedCommonExpandedIndex w p q 4) :
    (signedDeloopIso w p q (!p)).hom.f (mixedOrientedVertex w p q) j = 0 := by
  have he : mixedOrientedVertex (P := P) (k := k) w p q ≠ j.1 :=
    fun h => hj (mixedOriented_fiber w p q j h.symm)
  simp only [signedDeloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionHom, dite_eq_right he]

private theorem mixedDeloop_oriented_column (w p q : Bool)
    (j : (signedDeloopedComplex (P := P) (k := k) w p q (!p)).X.ι)
    (hj : j ≠ mixedCommonExpandedIndex w p q 4) :
    (signedDeloopIso w p q (!p)).inv.f j (mixedOrientedVertex w p q) = 0 := by
  have he : j.1 ≠ mixedOrientedVertex (P := P) (k := k) w p q :=
    fun h => hj (mixedOriented_fiber w p q j h)
  simp only [signedDeloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionInv, dite_eq_right he]

private theorem mixedOriented_deloop (w p q : Bool) :
    (signedDeloopIso (P := P) (k := k) w p q (!p)).hom.f (mixedOrientedVertex w p q)
        (mixedCommonExpandedIndex w p q 4) =
      eqToHom (object_cast (signedDeloopedVertex_plain w p q (!p) _
        (mixedCommon_ne_circle w p q 4)) PUnit.unit).symm ∧
    (signedDeloopIso (P := P) (k := k) w p q (!p)).inv.f
        (mixedCommonExpandedIndex w p q 4) (mixedOrientedVertex w p q) =
      eqToHom (object_cast (signedDeloopedVertex_plain w p q (!p) _
        (mixedCommon_ne_circle w p q 4)) PUnit.unit) := by
  constructor
  · simp only [signedDeloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionHom,
      mixedOrientedVertex, dite_true, eqToHom_refl, Category.id_comp]
    exact signedPlainIndex_hom w p q (!p) _ (mixedCommon_ne_circle w p q 4)
  · simp only [signedDeloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionInv,
      mixedOrientedVertex, dite_true, eqToHom_refl, Category.comp_id]
    exact signedPlainIndex_inv w p q (!p) _ (mixedCommon_ne_circle w p q 4)

private theorem mixedFirst_oriented_row (w p q : Bool)
    (j : (mixedOnceReduced (P := P) (k := k) w p q).X.ι)
    (h : j ≠ (mixedCommonIndex w p q 4).val) :
    (mixedFirstCancellation w p q).homotopyEquiv.hom.f (mixedCommonExpandedIndex w p q 4) j =
      0 := by
  have he := Cx.entryPivot_hom_survivor (signedDeloopedComplex (P := P) (k := k) w p q (!p))
      (mixedIncomingIndex w p q)
    (signedSplitCircleIndex w p q (!p) true) (mixedIncoming_ne_target w p q)
    (by rw [mixedCircle_deg, mixedIncoming_deg]; omega) (mixedIncomingIso w p q)
      (mixedIncoming_entry w p q)
    (mixedCommonIndex (P := P) (k := k) w p q 4).val j
  exact he.trans (Mat_.id_apply_of_ne _ _ _ h.symm)

private theorem mixedFirst_oriented_column (w p q : Bool)
    (j : (mixedOnceReduced (P := P) (k := k) w p q).X.ι)
    (h : j ≠ (mixedCommonIndex w p q 4).val) :
    (mixedFirstCancellation w p q).homotopyEquiv.inv.f j (mixedCommonExpandedIndex w p q 4) =
      0 := by
  have he := Cx.entryPivot_inv_survivor (signedDeloopedComplex (P := P) (k := k) w p q (!p))
      (mixedIncomingIndex w p q)
    (signedSplitCircleIndex w p q (!p) true) (mixedIncoming_ne_target w p q)
    (by rw [mixedCircle_deg, mixedIncoming_deg]; omega) (mixedIncomingIso w p q)
      (mixedIncoming_entry w p q) j
    (mixedCommonIndex (P := P) (k := k) w p q 4).val
  exact he.trans (Mat_.id_apply_of_ne _ _ _ h)

private theorem mixedSecond_oriented_row (w p q : Bool)
    (j : (mixedReducedComplex (P := P) (k := k) w p q).X.ι)
    (h : j ≠ mixedCommonIndex w p q 4) :
    (mixedSecondCancellation w p q).homotopyEquiv.hom.f (mixedCommonIndex w p q 4).val j =
      0 := by
  have he := Cx.entryPivot_hom_survivor (mixedOnceReduced (P := P) (k := k) w p q)
      (mixedReducedSource w p q)
    (mixedReducedTarget w p q) (mixedReducedSource_ne_target w p q)
    (by rw [mixedReducedSource_deg, mixedReducedTarget_deg]; omega) (mixedOutgoingIso w p q)
      (mixedReduced_entry w p q)
    (mixedCommonIndex (P := P) (k := k) w p q 4) j
  exact he.trans (Mat_.id_apply_of_ne _ _ _ h.symm)

private theorem mixedSecond_oriented_column (w p q : Bool)
    (j : (mixedReducedComplex (P := P) (k := k) w p q).X.ι)
    (h : j ≠ mixedCommonIndex w p q 4) :
    (mixedSecondCancellation w p q).homotopyEquiv.inv.f j (mixedCommonIndex w p q 4).val =
      0 := by
  have he := Cx.entryPivot_inv_survivor (mixedOnceReduced (P := P) (k := k) w p q)
      (mixedReducedSource w p q)
    (mixedReducedTarget w p q) (mixedReducedSource_ne_target w p q)
    (by rw [mixedReducedSource_deg, mixedReducedTarget_deg]; omega) (mixedOutgoingIso w p q)
      (mixedReduced_entry w p q) j
    (mixedCommonIndex (P := P) (k := k) w p q 4)
  exact he.trans (Mat_.id_apply_of_ne _ _ _ h)

private theorem mixedFirst_oriented_diagonal (w p q : Bool) :
    (mixedFirstCancellation (P := P) (k := k) w p q).homotopyEquiv.hom.f
      (mixedCommonExpandedIndex w p q 4) (mixedCommonIndex w p q 4).val = 𝟙 _ ∧
    (mixedFirstCancellation (P := P) (k := k) w p q).homotopyEquiv.inv.f
      (mixedCommonIndex w p q 4).val (mixedCommonExpandedIndex w p q 4) = 𝟙 _ :=
  Cx.entryPivot_diagonal _ _ _ _ _ _ _ (mixedCommonIndex w p q 4).val

private theorem mixedSecond_oriented_diagonal (w p q : Bool) :
    (mixedSecondCancellation (P := P) (k := k) w p q).homotopyEquiv.hom.f
      (mixedCommonIndex w p q 4).val (mixedCommonIndex w p q 4) = 𝟙 _ ∧
    (mixedSecondCancellation (P := P) (k := k) w p q).homotopyEquiv.inv.f
      (mixedCommonIndex w p q 4) (mixedCommonIndex w p q 4).val = 𝟙 _ :=
  Cx.entryPivot_diagonal _ _ _ _ _ _ _ (mixedCommonIndex w p q 4)

private theorem mixedOrientedDeloop_obj (w p q : Bool) :
    (mixedReducedComplex (P := P) (k := k) w p q).X.X (mixedCommonIndex w p q 4) =
      (signedWord w p q (!p)).complex.X.X (mixedOrientedVertex w p q) :=
  object_cast (signedDeloopedVertex_plain w p q (!p) _ (mixedCommon_ne_circle w p q 4)) PUnit.unit

set_option maxHeartbeats 650000 in
-- The three finite matrix compositions use the dependent surviving indices.
private theorem mixedReduction_hom_at (w p q : Bool) {L : Cx (FoamCat P k (Fin 3))}
    (f : mixedReducedComplex w p q ⟶ L) (j : L.X.ι) :
    ((mixedReductionEquiv w p q).hom ≫ f).f (mixedOrientedVertex w p q) j =
      eqToHom (mixedOrientedDeloop_obj w p q).symm ≫ f.f (mixedCommonIndex w p q 4) j := by
  simp only [mixedReductionEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Category.assoc]
  rw [comp_entry_of_row _ _ _ _ _ (mixedDeloop_oriented_row w p q),
    comp_entry_of_row _ _ _ _ _ (mixedFirst_oriented_row w p q),
    comp_entry_of_row _ _ _ _ _ (mixedSecond_oriented_row w p q),
    (mixedOriented_deloop w p q).1, (mixedFirst_oriented_diagonal w p q).1,
    (mixedSecond_oriented_diagonal w p q).1, Category.id_comp, Category.id_comp]

set_option maxHeartbeats 650000 in
-- The three finite matrix compositions use the dependent surviving indices.
private theorem mixedReduction_inv_at (w p q : Bool) {L : Cx (FoamCat P k (Fin 3))}
    (f : L ⟶ mixedReducedComplex w p q) (j : L.X.ι) :
    (f ≫ (mixedReductionEquiv w p q).inv).f j (mixedOrientedVertex w p q) =
      f.f j (mixedCommonIndex w p q 4) ≫ eqToHom (mixedOrientedDeloop_obj w p q) := by
  simp only [mixedReductionEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso, ← Category.assoc]
  rw [comp_entry_of_column _ _ _ _ _ (mixedDeloop_oriented_column w p q),
    comp_entry_of_column _ _ _ _ _ (mixedFirst_oriented_column w p q),
    comp_entry_of_column _ _ _ _ _ (mixedSecond_oriented_column w p q),
    (mixedOriented_deloop w p q).2, (mixedFirst_oriented_diagonal w p q).2,
    (mixedSecond_oriented_diagonal w p q).2]
  erw [Category.comp_id, Category.comp_id]

private theorem mixedForward_oriented (p q : Bool) :
    (mixedEquiv (P := P) (k := k) p q).hom.f
      (mixedOrientedVertex true p q) (mixedOrientedVertex false (!p) q) =
      eqToHom (mixedOrientedDeloop_obj true p q).symm ≫
        (mixedReducedIso p q).hom.f (mixedCommonIndex true p q 4) (mixedCommonIndex false
      (!p) q 4) ≫
          eqToHom (mixedOrientedDeloop_obj false (!p) q) := by
  simp only [mixedEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Cx.HEquiv.symm]
  rw [mixedReduction_hom_at, mixedReduction_inv_at]

private theorem mixedBackward_oriented (p q : Bool) :
    (mixedEquiv (P := P) (k := k) p q).inv.f
      (mixedOrientedVertex false (!p) q) (mixedOrientedVertex true p q) =
      eqToHom (mixedOrientedDeloop_obj false (!p) q).symm ≫
        (mixedReducedIso p q).inv.f (mixedCommonIndex false (!p) q 4) (mixedCommonIndex true
      p q 4) ≫
          eqToHom (mixedOrientedDeloop_obj true p q) := by
  simp only [mixedEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Cx.HEquiv.symm, Category.assoc]
  rw [mixedReduction_hom_at, mixedReduction_inv_at]

private theorem coordinateInv_comp_at {A : Type*} [Category A] [Preadditive A] {M N Q : Mat_ A}
    (e : M.ι ≃ N.ι) (c : ∀ i, M.X i ≅ N.X (e i))
    (f : M ⟶ Q) (i : M.ι) (j : Q.ι) :
    (MatIndex.coordinateInv e c ≫ f) (e i) j = (c i).inv ≫ f i j := by
  classical
  rw [Mat_.comp_apply, Finset.sum_eq_single i]
  · simp [MatIndex.coordinateInv]
  · intro z _ hz
    simp [MatIndex.coordinateInv, e.injective.eq_iff, hz]
  · simp

private theorem reindex_hom_entry {A : Type*} [Category A] [Preadditive A]
    {K L : Cx A} {I : Type} [Fintype I] (e : I ≃ K.X.ι) (e' : I ≃ L.X.ι)
    (f : Cx.reindex K I e ≅ Cx.reindex L I e') (i : I) :
    (((Cx.reindexIso K I e).symm ≪≫ f ≪≫ Cx.reindexIso L I e').hom).f (e i) (e' i) =
      f.hom.f i i := by
  let c (j : I) : (Cx.reindex K I e).X.X j ≅ K.X.X (e j) := Iso.refl _
  let c' (j : I) : (Cx.reindex L I e').X.X j ≅ L.X.X (e' j) := Iso.refl _
  change (MatIndex.coordinateInv e c ≫ f.hom.f ≫ MatIndex.coordinateHom e' c') (e i) (e' i) =
    f.hom.f i i
  calc
    _ = (c i).inv ≫ (f.hom.f ≫ MatIndex.coordinateHom e' c') i (e' i) :=
      coordinateInv_comp_at (M := (Cx.reindex K I e).X) (N := K.X) (Q := L.X) e c
        (f.hom.f ≫ MatIndex.coordinateHom e' c') i (e' i)
    _ = (c i).inv ≫ f.hom.f i i ≫ (c' i).hom :=
      congrArg (fun φ => (c i).inv ≫ φ) (MatIndex.comp_coordinateHom e' c' f.hom.f i i)
    _ = _ := by
      simp only [c, c', Iso.refl_inv, Iso.refl_hom, Category.comp_id]
      exact Category.id_comp (f.hom.f i i)

private theorem reindex_inv_entry {A : Type*} [Category A] [Preadditive A]
    {K L : Cx A} {I : Type} [Fintype I] (e : I ≃ K.X.ι) (e' : I ≃ L.X.ι)
    (f : Cx.reindex K I e ≅ Cx.reindex L I e') (i : I) :
    (((Cx.reindexIso K I e).symm ≪≫ f ≪≫ Cx.reindexIso L I e').inv).f (e' i) (e i) =
      f.inv.f i i := by
  simpa only [Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom, Category.assoc] using
    reindex_hom_entry e' e f.symm i

private theorem mixedReducedIso_hom_entry (p q : Bool) (i : Fin 5) :
    (mixedReducedIso (P := P) (k := k) p q).hom.f
      (mixedCommonIndex true p q i) (mixedCommonIndex false (!p) q i) =
      (mixedSignedTermwiseComparison p q i).hom := by
  calc
    _ = (mixedCoordinatesIso p q).hom.f i i :=
      reindex_hom_entry (mixedReducedCoordinates true p q)
        (mixedReducedCoordinates false (!p) q) (mixedCoordinatesIso p q) i
    _ = _ := by
      simp only [mixedCoordinatesIso, Cx.coordinateIso, MatIndex.coordinateHom, eqToHom_refl,
        Category.comp_id]
      exact dite_eq_left rfl

private theorem mixedReducedIso_inv_entry (p q : Bool) (i : Fin 5) :
    (mixedReducedIso (P := P) (k := k) p q).inv.f
      (mixedCommonIndex false (!p) q i) (mixedCommonIndex true p q i) =
      (mixedSignedTermwiseComparison p q i).inv := by
  calc
    _ = (mixedCoordinatesIso p q).inv.f i i :=
      reindex_inv_entry (mixedReducedCoordinates true p q)
        (mixedReducedCoordinates false (!p) q) (mixedCoordinatesIso p q) i
    _ = _ := by
      simp only [mixedCoordinatesIso, Cx.coordinateIso, MatIndex.coordinateInv, eqToHom_refl,
        Category.id_comp]
      exact dite_eq_left rfl

private theorem mixedOriented_expand (w p q : Bool) (σ : Fin 3 → Bool) :
    mixedCommonExpand w p q 4 σ = MovieTool.R3Input.orientedState σ := by
  rw [← mixedFiniteEncoding_eq]
  decide +revert

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem mixedOrientedCube_obj (w p q : Bool) :
    signedCubeObject (P := P) (k := k) w p q (!p) (mixedCommonBits w p q 4) =
      MovieTool.R3Input.orientedObject := by
  rw [mixedCommonBits_oriented]
  cases w <;> cases p <;> cases q <;> rfl

private theorem mixedOrientedVertex_obj (w p q : Bool) :
    (signedWord (P := P) (k := k) w p q (!p)).complex.X.X (mixedOrientedVertex w p q) =
      MovieTool.R3Input.orientedObject :=
  (mixedOrientedDeloop_obj w p q).symm.trans
    ((mixedCommonIndex_obj w p q 4).trans (mixedOrientedCube_obj w p q))

private def mixedOrientedChart (w p q : Bool) :
    (⟨Fin 3, normalWeb 4, mixedCommonDegree w p q 4⟩ : FoamCat P k (Fin 3)) ≅
      MovieTool.R3Input.orientedObject :=
  mixedCommonCylinder w p q 4 ≪≫ eqToIso (mixedOrientedCube_obj w p q)

private theorem eqToHom_left_vals {A A' B : FoamCat P k (Fin 3)}
    (h : A = A') (f : A' ⟶ B) (s : A.E → Bool) (t : B.E → Bool) :
    (eqToHom h ≫ f).val s t = f.val (s ∘ cast (congrArg FoamCat.E h).symm) t := by
  cases h
  simp only [eqToHom_refl, Category.id_comp]
  rfl

private theorem eqToHom_right_vals {A B B' : FoamCat P k (Fin 3)}
    (h : B = B') (f : A ⟶ B) (s : A.E → Bool) (t : B'.E → Bool) :
    (f ≫ eqToHom h).val s t = f.val s (t ∘ cast (congrArg FoamCat.E h)) := by
  cases h
  simp only [eqToHom_refl, Category.comp_id]
  rfl

private theorem mixedOrientedChart_apply (w p q : Bool) (s : Fin 3 → Bool) (t : Arcs → Bool) :
    (mixedOrientedChart (P := P) (k := k) w p q).hom.val s t =
      Web.chi (t = MovieTool.R3Input.orientedState s) := by
  simp only [mixedOrientedChart, Iso.trans_hom, eqToIso.hom, eqToHom_right_vals,
    mixedCommonCylinder_hom_apply, mixedOriented_expand]
  rfl

private def mixedOrientedShiftIso (p q : Bool) :
    (⟨Fin 3, normalWeb 4, mixedCommonDegree true p q 4⟩ : FoamCat P k (Fin 3)) ≅
      ⟨Fin 3, normalWeb 4, mixedCommonDegree false (!p) q 4⟩ :=
  eqToIso (congrArg (fun n => (⟨Fin 3, normalWeb 4, n⟩ : FoamCat P k (Fin 3)))
    (mixedCommonDegree_eq p q 4).symm)

private theorem mixedOrientedChart_eq (p q : Bool) :
    mixedOrientedChart (P := P) (k := k) true p q =
      mixedOrientedShiftIso p q ≪≫ mixedOrientedChart false (!p) q := by
  apply Iso.ext
  apply FoamCat.hom_ext
  ext s t
  simp only [Iso.trans_hom, mixedOrientedShiftIso, eqToIso.hom, eqToHom_left_vals,
    mixedOrientedChart_apply]
  rfl

private theorem mixedOrientedChart_transport (w p q : Bool) :
    mixedOrientedChart (P := P) (k := k) w p q =
      mixedReducedCylinder w p q 4 ≪≫
        eqToIso ((mixedOrientedDeloop_obj w p q).trans (mixedOrientedVertex_obj w p q)) := by
  apply Iso.ext
  simp only [mixedOrientedChart, mixedReducedCylinder, Iso.trans_hom, Iso.symm_hom,
    eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans]

set_option maxHeartbeats 800000 in
-- The common charts are formed from dependent equalities at the actual endpoints.
private theorem mixedForward_entry_chart (p q : Bool) :
    eqToHom (mixedOrientedVertex_obj (P := P) (k := k) true p q).symm ≫
      (mixedEquiv p q).hom.f (mixedOrientedVertex true p q)
        (mixedOrientedVertex false (!p) q) ≫
      eqToHom (mixedOrientedVertex_obj false (!p) q) =
      𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) := by
  rw [mixedForward_oriented, mixedReducedIso_hom_entry, mixedSignedTermwiseComparison_oriented]
  have h : (mixedOrientedChart (P := P) (k := k) true p q).inv ≫
      (mixedOrientedShiftIso p q).hom ≫ (mixedOrientedChart false (!p) q).hom = 𝟙 _ := by
    rw [← Iso.trans_hom, ← mixedOrientedChart_eq]
    exact Iso.inv_hom_id _
  rw [mixedOrientedChart_transport true p q, mixedOrientedChart_transport false (!p) q] at h
  simpa only [mixedTermwiseComparison, mixedOrientedShiftIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans] using h

set_option maxHeartbeats 800000 in
-- The inverse chart calculation uses the same original square with reversed arrows.
private theorem mixedBackward_entry_chart (p q : Bool) :
    eqToHom (mixedOrientedVertex_obj (P := P) (k := k) false (!p) q).symm ≫
      (mixedEquiv p q).inv.f (mixedOrientedVertex false (!p) q)
        (mixedOrientedVertex true p q) ≫
      eqToHom (mixedOrientedVertex_obj true p q) =
      𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) := by
  rw [mixedBackward_oriented, mixedReducedIso_inv_entry, mixedSignedTermwiseComparison_oriented]
  have h : (mixedOrientedChart (P := P) (k := k) false (!p) q).inv ≫
      (mixedOrientedShiftIso p q).inv ≫ (mixedOrientedChart true p q).hom = 𝟙 _ := by
    rw [mixedOrientedChart_eq (P := P) (k := k) p q]
    simp only [Iso.trans_hom, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  rw [mixedOrientedChart_transport false (!p) q, mixedOrientedChart_transport true p q] at h
  simpa only [mixedTermwiseComparison, mixedOrientedShiftIso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_inv, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans] using h

/-- The exact mixed-sign braid map pair in the endpoints of the normalization input. -/
def mixedPrimitive (p q : Bool) :
    Cx.HEquiv (MovieTool.R3Input.leftSigned (P := P) (k := k) p q (!p)).complex
      (MovieTool.R3Input.rightSigned p q (!p)).complex := by
  cases p
  · exact mixedEquiv false q
  · exact mixedEquiv true q

private theorem mixedOrientedVertex_bits (w p q : Bool) :
    mixedOrientedVertex (P := P) (k := k) w p q = signedIndex w p q (!p) ((p, q), !p) :=
  congrArg (signedIndex w p q (!p)) (mixedCommonBits_oriented w p q)

private theorem mixedInput_left_vertex (p q : Bool) :
    MovieTool.R3Input.leftOriented (P := P) (k := k) p q (!p) =
      mixedOrientedVertex true p q := by
  rw [mixedOrientedVertex_bits]
  cases p <;> cases q <;> rfl

private theorem mixedInput_right_vertex (p q : Bool) :
    MovieTool.R3Input.rightOriented (P := P) (k := k) p q (!p) =
      signedIndex false (!p) q p ((!p, q), p) := by
  cases p <;> cases q <;> rfl

private theorem transported_entry_eq {A : Type*} [Category A] [Preadditive A]
    {K L : Cx A} (f : K ⟶ L) {i i' : K.X.ι} {j j' : L.X.ι} {Z : A}
    (hi : i = i') (hj : j = j') (e : K.X.X i = Z) (g : L.X.X j = Z)
    (e' : K.X.X i' = Z) (g' : L.X.X j' = Z) :
    eqToHom e.symm ≫ f.f i j ≫ eqToHom g = eqToHom e'.symm ≫ f.f i' j' ≫ eqToHom g' := by
  subst i'
  subst j'
  rfl

set_option maxHeartbeats 800000 in
-- Compare the typed input vertices before evaluating the actual map.
/-- The exact mixed forward primitive block is the identity foam. -/
theorem mixedForward_entry_id (p q : Bool) :
    MovieTool.R3Input.forwardEntry (mixedPrimitive (P := P) (k := k) p q).hom =
      𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) := by
  cases p
  · exact (transported_entry_eq (mixedEquiv false q).hom (mixedInput_left_vertex false q)
      ((mixedInput_right_vertex false q).trans (mixedOrientedVertex_bits false true q).symm)
      (MovieTool.R3Input.left_oriented_obj false q true)
      (MovieTool.R3Input.right_oriented_obj false q true)
      (mixedOrientedVertex_obj true false q) (mixedOrientedVertex_obj false true q)).trans
      (mixedForward_entry_chart false q)
  · exact (transported_entry_eq (mixedEquiv true q).hom (mixedInput_left_vertex true q)
      ((mixedInput_right_vertex true q).trans (mixedOrientedVertex_bits false false q).symm)
      (MovieTool.R3Input.left_oriented_obj true q false)
      (MovieTool.R3Input.right_oriented_obj true q false)
      (mixedOrientedVertex_obj true true q) (mixedOrientedVertex_obj false false q)).trans
      (mixedForward_entry_chart true q)

set_option maxHeartbeats 800000 in
-- Compare the typed input vertices before evaluating the actual inverse map.
/-- The exact mixed backward primitive block is the identity foam. -/
theorem mixedBackward_entry_id (p q : Bool) :
    MovieTool.R3Input.backwardEntry (mixedPrimitive (P := P) (k := k) p q).inv =
      𝟙 (MovieTool.R3Input.orientedObject (P := P) (k := k)) := by
  cases p
  · exact (transported_entry_eq (mixedEquiv false q).inv
      ((mixedInput_right_vertex false q).trans (mixedOrientedVertex_bits false true q).symm)
      (mixedInput_left_vertex false q)
      (MovieTool.R3Input.right_oriented_obj false q true)
      (MovieTool.R3Input.left_oriented_obj false q true)
      (mixedOrientedVertex_obj false true q) (mixedOrientedVertex_obj true false q)).trans
      (mixedBackward_entry_chart false q)
  · exact (transported_entry_eq (mixedEquiv true q).inv
      ((mixedInput_right_vertex true q).trans (mixedOrientedVertex_bits false false q).symm)
      (mixedInput_left_vertex true q)
      (MovieTool.R3Input.right_oriented_obj true q false)
      (MovieTool.R3Input.left_oriented_obj true q false)
      (mixedOrientedVertex_obj false false q) (mixedOrientedVertex_obj true true q)).trans
      (mixedBackward_entry_chart true q)

/-- Both original signed mixed maps have coefficient one at every oriented colouring. -/
theorem mixedPrimitive_normalization (p q : Bool) :
    MovieTool.R3Input.OrientedNormalization (mixedPrimitive (P := P) (k := k) p q) := by
  constructor <;> intro σ
  · rw [MovieTool.R3Input.forwardCoefficient, mixedForward_entry_id]
    exact MovieTool.R3Input.oriented_identity_coefficient σ
  · rw [MovieTool.R3Input.backwardCoefficient, mixedBackward_entry_id]
    exact MovieTool.R3Input.oriented_identity_coefficient σ

/-- Every height-compatible signed braid input has the exact two-sided normalization. -/
theorem signedR3Input_target : MovieTool.R3Input.Target (P := P) (k := k) := by
  intro p q r h
  cases p <;> cases q <;> cases r
  · exact ⟨negativeEquiv, negative_orientedNormalization⟩
  · exact ⟨mixedPrimitive false false, mixedPrimitive_normalization false false⟩
  · exact ((by decide : ¬ MovieTool.R3Input.Compatible false true false) h).elim
  · exact ⟨mixedPrimitive false true, mixedPrimitive_normalization false true⟩
  · exact ⟨mixedPrimitive true false, mixedPrimitive_normalization true false⟩
  · exact ((by decide : ¬ MovieTool.R3Input.Compatible true false true) h).elim
  · exact ⟨mixedPrimitive true true, mixedPrimitive_normalization true true⟩
  · exact ⟨positiveEquiv, positive_orientedNormalization⟩

end ExoticS4.Gl2.Tangle.ReidemeisterThree
