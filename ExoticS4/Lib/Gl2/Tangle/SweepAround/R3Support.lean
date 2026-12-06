/- External support of the explicit positive R3 map in MWW §3.5. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveMaps
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Filtration

/-!
# External filtration of the explicit Gaussian R3 representative

MWW arXiv:1907.12194 (3.3) and Lemma 3.12
(`k7-mww.txt`, lines 604–643 and 672–683) use a particular representative.
We check the corresponding external support for the existing Gaussian map.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle

open CategoryTheory
set_option backward.isDefEq.respectTransparency false

section Pivot

variable {A : Type*} [Category A] [Preadditive A]

private theorem pivot_project_survivor (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom)
    (i : (MatIndex.complement K.X s t).ι) :
    MatIndex.pointIn K.X i.val ≫ (K.entryPivot s t hst ht e he).homotopyEquiv.hom.f =
      MatIndex.pointIn (MatIndex.complement K.X s t) i := by
  have hz := MatIndex.pointIn_pointOut K.X i.val t i.property.2
  have hq : MatIndex.pointIn K.X i.val ≫ MatIndex.keepOut K.X s t =
      MatIndex.pointIn (MatIndex.complement K.X s t) i :=
    Mat_.hom_ext _ _ fun a b => (MatIndex.pointIn_comp i.val _ a b).trans
      ((MatIndex.keepIn_comp s t (MatIndex.keepOut K.X s t) i b).symm.trans
        (congrArg (fun f => f i b) (MatIndex.keepIn_out K.X s t)))
  simpa only [Cx.SplitPivot.hom_f, Cx.entryPivot, Preadditive.comp_sub,
    ← Category.assoc, hz, Limits.zero_comp, sub_zero] using hq

private theorem pivot_include_survivor (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom)
    (i : (MatIndex.complement K.X s t).ι) :
    (K.entryPivot s t hst ht e he).homotopyEquiv.inv.f ≫ MatIndex.pointOut K.X i.val =
      MatIndex.pointOut (MatIndex.complement K.X s t) i := by
  have hz := MatIndex.pointIn_pointOut K.X s i.val i.property.1.symm
  have hj : MatIndex.keepIn K.X s t ≫ MatIndex.pointOut K.X i.val =
      MatIndex.pointOut (MatIndex.complement K.X s t) i :=
    Mat_.hom_ext _ _ fun a b => (MatIndex.comp_pointOut _ i.val a b).trans
      ((MatIndex.comp_keepOut (MatIndex.keepIn K.X s t) s t a i).symm.trans
        (congrArg (fun f => f a i) (MatIndex.keepIn_out K.X s t)))
  simpa only [Cx.SplitPivot.inv_f, Cx.entryPivot, Preadditive.sub_comp,
    Category.assoc, hz, Limits.comp_zero, sub_zero] using hj

private theorem point_entry_transport {M N : Mat_ A} {X Y : A} (f : M ⟶ N)
    (i : M.ι) (j : N.ι) (u : X ⟶ M.X i) (v : N.X j ⟶ Y) :
    (((Mat_.embedding A).map u ≫ MatIndex.pointIn M i) ≫ f ≫ MatIndex.pointOut N j ≫
      (Mat_.embedding A).map v) PUnit.unit PUnit.unit = u ≫ f i j ≫ v := by
  let mid := (MatIndex.pointIn M i ≫ f) ≫ MatIndex.pointOut N j
  calc
    _ = ((Mat_.embedding A).map u ≫ mid ≫ (Mat_.embedding A).map v)
        PUnit.unit PUnit.unit := by simp only [mid, Category.assoc]
    _ = u ≫ mid PUnit.unit PUnit.unit ≫ v := by
      simp only [Mat_.comp_apply, MatIndex.point, Mat_.embedding, Fintype.sum_unique]
    _ = _ := by rw [show mid PUnit.unit PUnit.unit = f i j from
      (MatIndex.comp_pointOut (MatIndex.pointIn M i ≫ f) j PUnit.unit PUnit.unit).trans
        (MatIndex.pointIn_comp i f PUnit.unit j)]

private theorem coordinateInv_comp_at {M N Q : Mat_ A} (e : M.ι ≃ N.ι)
    (c : ∀ i, M.X i ≅ N.X (e i)) (f : M ⟶ Q) (i : M.ι) (j : Q.ι) :
    (MatIndex.coordinateInv e c ≫ f) (e i) j = (c i).inv ≫ f i j := by
  classical
  rw [Mat_.comp_apply, Finset.sum_eq_single i]
  all_goals simp only [MatIndex.coordinateInv, e.injective.eq_iff, dite_true,
    eqToHom_refl, Category.id_comp, Finset.mem_univ, forall_const, not_true_eq_false,
    false_implies]
  exact fun b hn => by simp only [dite_eq_right hn, Limits.zero_comp]

private theorem coordinateInv_self {M N : Mat_ A} (e : M.ι ≃ N.ι)
    (c : ∀ i, M.X i ≅ N.X (e i)) (i : M.ι) :
    MatIndex.coordinateInv e c (e i) i = (c i).inv := by
  simp only [MatIndex.coordinateInv, dite_true, eqToHom_refl, Category.id_comp]

private theorem coordinateInv_zero {M N : Mat_ A} (e : M.ι ≃ N.ι)
    (c : ∀ i, M.X i ≅ N.X (e i)) (i : M.ι) (j : N.ι) (h : e i ≠ j) :
    MatIndex.coordinateInv e c j i = 0 := by
  simp only [MatIndex.coordinateInv, dite_eq_right h]

end Pivot

namespace ReidemeisterThree

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem normalExpandedIndex_unique (w : Bool) (i : Fin 5)
    (q : (deloopedComplex (P := P) (k := k) w true).X.ι)
    (h : q.1 = normalVertex w i) : q = normalExpandedIndex w i := by
  obtain ⟨a, b⟩ := q
  refine Sigma.ext h ?_
  change a = normalVertex w i at h
  subst a
  exact heq_of_eq ((cast_inj (congrArg Mat_.ι
    (deloopedVertex_plain w true _ (normalVertex_ne_circle w i)))).mp
      (PUnit.ext _ _))

private def vertexTransport (w : Bool) (i : Fin 5) :
    (word (P := P) (k := k) w true).complex.X.X (normalVertex w i) ≅
      (deloopedComplex w true).X.X (normalExpandedIndex w i) :=
  (eqToIso (normalReducedIndex_obj w i)).symm

private theorem deloop_normal_row (w : Bool) (i : Fin 5) :
    MatIndex.pointIn (word (P := P) (k := k) w true).complex.X (normalVertex w i) ≫
        (deloopIso w true).hom.f =
      (Mat_.embedding _).map (vertexTransport w i).hom ≫
        MatIndex.pointIn (deloopedComplex w true).X (normalExpandedIndex w i) := by
  refine Mat_.hom_ext _ _ (fun a q => ?_)
  rw [MatIndex.pointIn_comp]
  simp only [deloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionHom,
    Mat_.comp_apply, Fintype.sum_unique, Mat_.embedding, MatIndex.pointIn]
  by_cases h : q = normalExpandedIndex w i
  · subst q
    simpa only [normalExpandedIndex, plainIndex, dite_eq_left rfl, dite_true, eqToHom_refl,
      Category.id_comp, Mat_.id_apply_self, Category.comp_id, vertexTransport,
      Iso.symm_hom, eqToIso.inv] using
        (plainIndex_hom (P := P) (k := k) w true _ (normalVertex_ne_circle w i))
  · rw [dite_eq_right (fun e => h (normalExpandedIndex_unique w i q e.symm)),
      Mat_.id_apply_of_ne _ _ _ (Ne.symm h), Limits.comp_zero]

private theorem deloop_normal_col (w : Bool) (i : Fin 5) :
    (deloopIso w true).inv.f ≫
        MatIndex.pointOut (word (P := P) (k := k) w true).complex.X (normalVertex w i) =
      MatIndex.pointOut (deloopedComplex w true).X (normalExpandedIndex w i) ≫
        (Mat_.embedding _).map (vertexTransport w i).inv := by
  refine Mat_.hom_ext _ _ (fun q a => ?_)
  rw [MatIndex.comp_pointOut]
  simp only [deloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionInv,
    Mat_.comp_apply, MatIndex.point, Fintype.sum_unique, Mat_.embedding, MatIndex.pointOut]
  by_cases h : q = normalExpandedIndex w i
  · subst q
    simpa only [normalExpandedIndex, plainIndex, dite_eq_left rfl, dite_true,
      eqToHom_refl, Category.comp_id, Mat_.id_apply_self, Category.id_comp,
      vertexTransport, Iso.symm_inv, eqToIso.hom] using
        (plainIndex_inv (P := P) (k := k) w true _ (normalVertex_ne_circle w i))
  · rw [dite_eq_right (fun e => h (normalExpandedIndex_unique w i q e)),
      Mat_.id_apply_of_ne _ _ _ h, Limits.zero_comp]

private theorem positive_reduction_row (w : Bool) (i : Fin 5) :
    MatIndex.pointIn (word (P := P) (k := k) w true).complex.X (normalVertex w i) ≫
        (positiveReductionEquiv w).hom.f =
      (Mat_.embedding _).map (vertexTransport w i).hom ≫
        MatIndex.pointIn (positiveReducedComplex w).X (normalReducedIndex w i) := by
  change _ ≫ (((deloopIso w true).hom.f ≫ (positiveFirstCancellation w).homotopyEquiv.hom.f) ≫
    (positiveSecondCancellation w).homotopyEquiv.hom.f) = _
  rw [← Category.assoc _ _ (positiveSecondCancellation w).homotopyEquiv.hom.f,
    ← Category.assoc _ _ (positiveFirstCancellation w).homotopyEquiv.hom.f,
    deloop_normal_row]
  simp only [Category.assoc]
  congr 1
  rw [← Category.assoc]
  have h₁ : MatIndex.pointIn (deloopedComplex (P := P) (k := k) w true).X
      (normalExpandedIndex w i) ≫
      (positiveFirstCancellation w).homotopyEquiv.hom.f =
        MatIndex.pointIn (positiveOnceReduced w).X (normalReducedIndex w i).val :=
    pivot_project_survivor _ _ _ _ _ _ _ (normalReducedIndex w i).val
  exact (congrArg (fun f => f ≫ (positiveSecondCancellation w).homotopyEquiv.hom.f) h₁).trans
    (pivot_project_survivor _ _ _ _ _ _ _ (normalReducedIndex w i))

private theorem positive_reduction_col (w : Bool) (i : Fin 5) :
    (positiveReductionEquiv w).inv.f ≫
        MatIndex.pointOut (word (P := P) (k := k) w true).complex.X (normalVertex w i) =
      MatIndex.pointOut (positiveReducedComplex w).X (normalReducedIndex w i) ≫
        (Mat_.embedding _).map (vertexTransport w i).inv := by
  change (_ ≫ ((positiveFirstCancellation w).homotopyEquiv.inv.f ≫
    (deloopIso w true).inv.f)) ≫ _ = _
  rw [Category.assoc, Category.assoc, deloop_normal_col]
  have h₁ : (positiveFirstCancellation w).homotopyEquiv.inv.f ≫
      MatIndex.pointOut (deloopedComplex (P := P) (k := k) w true).X (normalExpandedIndex w i) =
        MatIndex.pointOut (positiveOnceReduced w).X (normalReducedIndex w i).val :=
    pivot_include_survivor _ _ _ _ _ _ _ (normalReducedIndex w i).val
  rw [← Category.assoc (positiveFirstCancellation w).homotopyEquiv.inv.f, h₁,
    ← Category.assoc]
  exact congrArg (fun f => f ≫ (Mat_.embedding _).map (vertexTransport w i).inv)
    (pivot_include_survivor _ _ _ _ _ _ _ (normalReducedIndex w i))

set_option maxHeartbeats 700000 in
-- Expose the two Gaussian reductions and evaluate the retained summands.
private theorem positiveInv_retained_entry (i j : Fin 5) :
    (positiveInv (P := P) (k := k)).f (normalVertex false i) (normalVertex true j) =
      (vertexTransport false i).hom ≫ positiveReducedIso.inv.f
        (normalReducedIndex false i) (normalReducedIndex true j) ≫
        (vertexTransport true j).inv := by
  let row := MatIndex.pointIn (word (P := P) (k := k) false true).complex.X
    (normalVertex false i)
  let col := MatIndex.pointOut (word (P := P) (k := k) true true).complex.X
    (normalVertex true j)
  let f := (positiveReductionEquiv (P := P) (k := k) false).hom.f
  let g := (positiveReducedIso (P := P) (k := k)).inv.f
  let h := (positiveReductionEquiv (P := P) (k := k) true).inv.f
  calc
    _ = ((row ≫ ((f ≫ g) ≫ h)) ≫ col) PUnit.unit PUnit.unit :=
      (MatIndex.pointIn_comp (normalVertex false i) ((f ≫ g) ≫ h) PUnit.unit
        (normalVertex true j)).symm.trans
          (MatIndex.comp_pointOut (row ≫ ((f ≫ g) ≫ h)) (normalVertex true j)
            PUnit.unit PUnit.unit).symm
    _ = ((row ≫ f) ≫ g ≫ (h ≫ col)) PUnit.unit PUnit.unit := by
      simp only [Category.assoc]
    _ = _ := by
      dsimp only [row, col, f, h]
      rw [positive_reduction_row, positive_reduction_col]
      exact point_entry_transport g _ _ _ _

private theorem positiveReduced_inv_entry (i j : Fin 5) :
    (positiveReducedIso (P := P) (k := k)).inv.f
      (normalReducedIndex false i) (normalReducedIndex true j) =
        positiveCoordinatesIso.inv.f i j := by
  simp only [positiveReducedIso, Iso.trans_inv, Iso.symm_inv, Cx.comp_f, Category.assoc]
  change (MatIndex.coordinateInv (positiveReducedCoordinates false) (fun _ => Iso.refl _) ≫
    (positiveCoordinatesIso (P := P) (k := k)).inv.f ≫
    MatIndex.coordinateHom (positiveReducedCoordinates true) (fun _ => Iso.refl _))
      (positiveReducedCoordinates false i) (positiveReducedCoordinates true j) = _
  refine (coordinateInv_comp_at (M := (positiveCoordinatesComplex (P := P) (k := k) false).X)
    (positiveReducedCoordinates false) (fun _ => Iso.refl _)
    (positiveCoordinatesIso.inv.f ≫
      MatIndex.coordinateHom (positiveReducedCoordinates true) (fun _ => Iso.refl _))
    i (positiveReducedCoordinates true j)).trans ?_
  exact (Category.id_comp _).trans
    ((MatIndex.comp_coordinateHom (positiveReducedCoordinates true) (fun _ => Iso.refl _)
      (positiveCoordinatesIso (P := P) (k := k)).inv.f i j).trans (Category.comp_id _))

private theorem positiveInv_retained_diag (i : Fin 5) :
    (positiveInv (P := P) (k := k)).f (normalVertex false i) (normalVertex true i) =
      (vertexTransport false i).hom ≫ (positiveCoordinatesCylinder i).inv ≫
        (vertexTransport true i).inv := by
  rw [positiveInv_retained_entry, positiveReduced_inv_entry]
  exact congrArg (fun f => (vertexTransport false i).hom ≫ f ≫ (vertexTransport true i).inv)
    (coordinateInv_self (M := (positiveCoordinatesComplex (P := P) (k := k) true).X)
      (N := (positiveCoordinatesComplex (P := P) (k := k) false).X)
      (Equiv.refl (Fin 5)) positiveCoordinatesCylinder i)

/-- On each corresponding retained vertex the Gaussian map has an invertible
component. In particular this applies to `110 → 101` in the positive sweep clip. -/
def positiveInvRetainedIso (i : Fin 5) :
    (word (P := P) (k := k) false true).complex.X.X (normalVertex false i) ≅
      (word true true).complex.X.X (normalVertex true i) :=
  (eqToIso (normalReducedIndex_obj false i)).symm ≪≫
    ((positiveCoordinatesCylinder i).symm ≪≫ eqToIso (normalReducedIndex_obj true i))

/-- The retained cylinder is the actual component of the original Gaussian map. -/
theorem positiveInv_retained_iso_hom (i : Fin 5) :
    (positiveInv (P := P) (k := k)).f (normalVertex false i) (normalVertex true i) =
      (positiveInvRetainedIso i).hom := positiveInv_retained_diag i

private theorem positiveInv_retained_off (i j : Fin 5) (h : i ≠ j) :
    (positiveInv (P := P) (k := k)).f (normalVertex false i) (normalVertex true j) = 0 := by
  rw [positiveInv_retained_entry, positiveReduced_inv_entry]
  have hz : (positiveCoordinatesIso (P := P) (k := k)).inv.f i j = 0 :=
    coordinateInv_zero (M := (positiveCoordinatesComplex (P := P) (k := k) true).X)
      (N := (positiveCoordinatesComplex (P := P) (k := k) false).X)
      (Equiv.refl (Fin 5)) positiveCoordinatesCylinder j i (Ne.symm h)
  rw [hz, Limits.zero_comp, Limits.comp_zero]

private theorem positive_bottom_edge_ne [Nontrivial R] :
    (word (P := P) (k := k) false true).complex.d (vertex false true false false false)
      (vertex false true false false true) ≠ 0 := by
  intro hz
  have hm : positiveCubeMatrix (P := P) (k := k) false ((false, false), false)
      ((false, false), true) = 0 := by
    funext σ τ
    unfold positiveCubeMatrix
    rw [hz]
    rfl
  have hc := congrArg (fun M : Matrix (Arcs → Bool) (Arcs → Bool) R =>
    M (fun _ => false) (fun _ => false)) hm
  exact (P.r false).ne_zero (by simpa only [positiveCube_last, ite_true, id_eq,
    Matrix.diagonal_apply_eq, Web.Adm, implies_true, and_self, Web.chi_pos trivial,
    one_mul, Matrix.zero_apply] using hc)

private theorem positive_reduction_lowest_zero
    (j : (positiveReducedComplex (P := P) (k := k) false).X.ι) :
    (positiveReductionEquiv false).hom.f (vertex false true false false false) j = 0 := by
  obtain ⟨i, rfl⟩ := (normalReducedIndex_bijective false).surjective j
  by_contra hn
  have h := (positiveReductionEquiv (P := P) (k := k) false).hom.deg _ _ hn
  rw [normalReducedIndex_deg, resolution_deg] at h
  exact (show ∀ t : Fin 5, normalDegree t ≠
    crossingDegree true false + crossingDegree true false + crossingDegree true false + 0
      from by decide) i h

private theorem positiveInv_lowest_zero
    (j : (left (P := P) (k := k) true).complex.X.ι) :
    positiveInv.f (vertex false true false false false) j = 0 := by
  let f := (positiveReductionEquiv (P := P) (k := k) false).hom.f
  let g := (positiveReducedIso (P := P) (k := k)).inv.f
  let h := (positiveReductionEquiv (P := P) (k := k) true).inv.f
  change ((f ≫ g) ≫ h) (vertex false true false false false) j = 0
  simp only [Mat_.comp_apply, f, positive_reduction_lowest_zero,
    Limits.zero_comp, Finset.sum_const_zero]

private theorem positive_edge_then_retained_ne [Nontrivial R] :
    (word (P := P) (k := k) false true).complex.d (vertex false true false false false)
      (normalVertex false 1) ≫ positiveInv.f (normalVertex false 1) (normalVertex true 1) ≠ 0 := by
  rw [positiveInv_retained_diag]
  intro hz
  exact positive_bottom_edge_ne ((cancel_mono (_ ≫ _ ≫ _)).mp
    (hz.trans Limits.zero_comp.symm))

private theorem positive_right_d000_zero (a b c : Bool)
    (hn : crossingDegree true a + crossingDegree true b + crossingDegree true c ≠ -2) :
    (word (P := P) (k := k) false true).complex.d (vertex false true false false false)
      (vertex false true a b c) = 0 := by
  by_contra hz
  exact hn ((resolution_deg false true a b c).symm.trans
    (((word false true).complex.d_deg _ _ hz).trans (by rfl)))

/-- The Gaussian `212 → 121` positive RIII map has a nonzero `010 → 100`
entry. Here the bits are the actual top-to-bottom positive cube indices. -/
theorem positiveInv_sweep_entry_ne_zero [Nontrivial R] :
    (positiveInv (P := P) (k := k)).f (vertex false true false true false)
      (vertex true true true false false) ≠ 0 := by
  intro hz
  have hc := congrArg (fun f : (word (P := P) (k := k) false true).complex.X ⟶
      (word true true).complex.X => f (vertex false true false false false)
        (vertex true true true false false)) (positiveInv (P := P) (k := k)).comm
  simp only [Mat_.comp_apply, positiveInv_lowest_zero, Limits.zero_comp,
    Finset.sum_const_zero] at hc
  change (∑ j : (Bool × Bool) × Bool,
    (word false true).complex.d (vertex false true false false false)
        (vertex false true j.1.1 j.1.2 j.2) ≫
      positiveInv.f (vertex false true j.1.1 j.1.2 j.2)
        (vertex true true true false false)) = 0 at hc
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hc
  have hOff : (positiveInv (P := P) (k := k)).f (vertex false true true false false)
      (vertex true true true false false) = 0 := positiveInv_retained_off 0 1 (by decide)
  have hEdge : (word (P := P) (k := k) false true).complex.d
      (vertex false true false false false) (vertex false true false false true) ≫
        positiveInv.f (vertex false true false false true)
          (vertex true true true false false) ≠ 0 :=
    positive_edge_then_retained_ne
  exact hEdge (by simpa only [hOff, hz,
    (positive_right_d000_zero true true true (by decide)),
    (positive_right_d000_zero true true false (by decide)),
    (positive_right_d000_zero true false true (by decide)),
    (positive_right_d000_zero false true true (by decide)),
    (positive_right_d000_zero false false false (by decide)),
    Limits.zero_comp, Limits.comp_zero, zero_add, add_zero] using hc)

/-- The external degree for the positive front passage in MWW (3.3), lines 604–643.
The moving strand meets crossings 1 and 2 of `212`, and crossings 2 and 3 of `121`.
The two diagrams use the existing top-to-bottom tensor order. -/
def positiveSweepExternalDegree (leftWord : Bool) :
    (word (P := P) (k := k) leftWord true).complex.X.ι → ℤ :=
  match leftWord with
  | false => fun (p : (Bool × Bool) × Bool) =>
      crossingDegree true p.1.1 + crossingDegree true p.1.2
  | true => fun (p : (Bool × Bool) × Bool) =>
      crossingDegree true p.1.2 + crossingDegree true p.2

/-- The stated Gaussian representative decreases external degree from `-1` to `-2`
on the explicit `010 → 100` component. Lemma 3.12 (lines 672–683) requires a different
representative of this clip. -/
theorem positiveInv_sweep_not_filtered [Nontrivial R] :
    ¬ SweepAround.Filtered (positiveSweepExternalDegree false)
      (positiveSweepExternalDegree true) (positiveInv (P := P) (k := k)).f :=
  fun h => (show ¬((-1 : ℤ) ≤ -2) from by decide)
    (h (vertex false true false true false) (vertex true true true false false)
      positiveInv_sweep_entry_ne_zero)

end ReidemeisterThree

end ExoticS4.Gl2.Tangle
