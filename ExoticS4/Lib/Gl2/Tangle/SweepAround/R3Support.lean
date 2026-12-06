/- External support of the explicit positive R3 map in MWW §3.5. -/
module

public import ExoticS4.Lib.Gl2.Tangle.CxCancelEntries
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveMaps
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Filtration

/-!
# External filtration of the explicit Gaussian R3 representative

MWW arXiv:1907.12194 (3.3) and Lemma 3.12
(`k7-mww.txt`, lines 604–643 and 672–683) use a particular representative.
We check the external support of the existing Gaussian map in both grading
conventions. It is filtered after negating the external cohomological degree.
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
on the explicit `010 → 100` component in the external cohomological convention. -/
theorem positiveInv_sweep_not_filtered [Nontrivial R] :
    ¬ SweepAround.Filtered (positiveSweepExternalDegree false)
      (positiveSweepExternalDegree true) (positiveInv (P := P) (k := k)).f :=
  fun h => (show ¬((-1 : ℤ) ≤ -2) from by decide)
    (h (vertex false true false true false) (vertex true true true false false)
      positiveInv_sweep_entry_ne_zero)

private theorem pivot_include_unchanged_row {A : Type*} [Category A] [Preadditive A]
    (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom)
    (i : (MatIndex.complement K.X s t).ι) (hi : K.d i.val t = 0) :
    MatIndex.pointIn (MatIndex.complement K.X s t) i ≫
      (K.entryPivot s t hst ht e he).homotopyEquiv.inv.f =
        MatIndex.pointIn K.X i.val := by
  refine Mat_.hom_ext _ _ fun a j => ?_
  rw [MatIndex.pointIn_comp, Cx.entryPivot_inv_apply]
  simp only [MatIndex.pointIn, hi, Limits.zero_comp, sub_zero]

private theorem pivot_include_canceled_target {A : Type*} [Category A] [Preadditive A]
    (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t) (he : K.d s t = e.hom) :
    (K.entryPivot s t hst ht e he).homotopyEquiv.inv.f ≫
      MatIndex.pointOut K.X t = 0 := by
  refine Mat_.hom_ext _ _ fun i b => ?_
  rw [MatIndex.comp_pointOut, Cx.entryPivot_inv_apply]
  simp only [Mat_.id_apply_of_ne K.X i.val t i.property.2,
    Mat_.id_apply_of_ne K.X s t hst, Limits.comp_zero, sub_zero]
  rfl

private theorem deloop_second_target_col (w : Bool) :
    (deloopIso (P := P) (k := k) w true).inv.f ≫
        MatIndex.pointOut (word (P := P) (k := k) w true).complex.X
          (vertex w true false true true) =
      MatIndex.pointOut (deloopedComplex w true).X (positiveSecondTarget w) ≫
        (Mat_.embedding _).map (eqToHom (positiveSecondTarget_obj w)) := by
  refine Mat_.hom_ext _ _ (fun q a => ?_)
  rw [MatIndex.comp_pointOut]
  simp only [deloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionInv,
    Mat_.comp_apply, MatIndex.point, Fintype.sum_unique, Mat_.embedding, MatIndex.pointOut]
  by_cases h : q = positiveSecondTarget w
  · subst q
    simpa only [positiveSecondTarget, plainIndex, dite_eq_left rfl, dite_true, eqToHom_refl,
      Category.comp_id, Mat_.id_apply_self, Category.id_comp] using
        (plainIndex_inv (P := P) (k := k) w true _ (secondTarget_ne_circle w))
  · rw [dite_eq_right (fun e => h (by
      obtain ⟨a, b⟩ := q
      change a = vertex w true false true true at e
      subst a
      exact Sigma.ext rfl (heq_of_eq ((cast_inj (congrArg Mat_.ι
        (deloopedVertex_plain w true _ (secondTarget_ne_circle w)))).mp
        (PUnit.ext _ _))))),
      Mat_.id_apply_of_ne _ _ _ h, Limits.zero_comp]

set_option maxHeartbeats 600000 in
-- Follow the original target column through the two indexed cancellations.
private theorem positive_reduction_second_target_col (w : Bool) :
    (positiveReductionEquiv (P := P) (k := k) w).inv.f ≫
      MatIndex.pointOut (word (P := P) (k := k) w true).complex.X
        (vertex w true false true true) = 0 := by
  change (_ ≫ ((positiveFirstCancellation w).homotopyEquiv.inv.f ≫
    (deloopIso w true).inv.f)) ≫ _ = _
  rw [Category.assoc, Category.assoc, deloop_second_target_col,
    ← Category.assoc (positiveFirstCancellation w).homotopyEquiv.inv.f]
  have h₁ : (positiveFirstCancellation (P := P) (k := k) w).homotopyEquiv.inv.f ≫
      MatIndex.pointOut (deloopedComplex w true).X (positiveSecondTarget w) =
        MatIndex.pointOut (positiveOnceReduced w).X (positiveReducedTarget w) :=
    pivot_include_survivor _ _ _ _ _ _ _ (positiveReducedTarget w)
  rw [h₁, ← Category.assoc]
  have h₂ : (positiveSecondCancellation (P := P) (k := k) w).homotopyEquiv.inv.f ≫
      MatIndex.pointOut (positiveOnceReduced w).X (positiveReducedTarget w) = 0 :=
    pivot_include_canceled_target _ _ _ _ _ _ _
  rw [h₂, Limits.zero_comp]

private theorem positiveInv_second_target_zero
    (i : (word (P := P) (k := k) false true).complex.X.ι) :
    (positiveInv (P := P) (k := k)).f i (vertex true true false true true) = 0 := by
  let f := (positiveReductionEquiv (P := P) (k := k) false).hom.f ≫
    (positiveReducedIso (P := P) (k := k)).inv.f
  let g := (positiveReductionEquiv (P := P) (k := k) true).inv.f
  let j := vertex (P := P) (k := k) true true false true true
  have h := congrArg (fun m => m i PUnit.unit)
    ((Category.assoc f g (MatIndex.pointOut _ j)).trans
      ((congrArg (fun m => f ≫ m) (positive_reduction_second_target_col true)).trans
        Limits.comp_zero))
  exact (MatIndex.comp_pointOut (f ≫ g) j i PUnit.unit).symm.trans h


private theorem positiveReduced_inv_row (i : Fin 5) :
    MatIndex.pointIn (positiveReducedComplex (P := P) (k := k) false).X
        (normalReducedIndex false i) ≫ (positiveReducedIso (P := P) (k := k)).inv.f =
      (Mat_.embedding _).map (positiveCoordinatesCylinder i).inv ≫
        MatIndex.pointIn (positiveReducedComplex true).X (normalReducedIndex true i) := by
  refine Mat_.hom_ext _ _ fun a q => ?_
  obtain ⟨j, rfl⟩ := (normalReducedIndex_bijective true).surjective q
  rw [MatIndex.pointIn_comp, positiveReduced_inv_entry]
  simp only [Mat_.comp_apply, Fintype.sum_unique, Mat_.embedding, MatIndex.point, MatIndex.pointIn]
  by_cases h : i = j
  · subst j
    rw [Mat_.id_apply_self]
    exact (coordinateInv_self (M := (positiveCoordinatesComplex (P := P) (k := k) true).X)
      (N := (positiveCoordinatesComplex (P := P) (k := k) false).X)
      (Equiv.refl (Fin 5)) positiveCoordinatesCylinder i).trans (Category.comp_id _).symm
  · rw [Mat_.id_apply_of_ne _ _ _ (fun e =>
      h ((normalReducedIndex_bijective true).injective e))]
    exact (coordinateInv_zero (M := (positiveCoordinatesComplex (P := P) (k := k) true).X)
      (N := (positiveCoordinatesComplex (P := P) (k := k) false).X)
      (Equiv.refl (Fin 5)) positiveCoordinatesCylinder j i (Ne.symm h)).trans
        Limits.comp_zero.symm

set_option maxHeartbeats 600000 in
-- Unfold the nested two-factor differential only at this nonedge.
private theorem positive_d100_011_zero :
    (word (P := P) (k := k) true true).complex.d (normalVertex true 1)
      (vertex true true false true true) = 0 := by
  let X := (first (P := P) (k := k) true).complex.X
  let Z := (stack (first (P := P) (k := k) true) (second true)).complex.X
  let i : Z.ι := ((true, false) : Bool × Bool)
  let j : Z.ι := ((false, true) : Bool × Bool)
  have hx := Mat_.id_apply_of_ne X false true (show (false : Bool) ≠ true from by decide)
  have hz := Mat_.id_apply_of_ne Z i j
    (show ((true, false) : Bool × Bool) ≠ (false, true) from by decide)
  dsimp only [X, Z, i, j] at hx hz
  change (word true true).complex.d (vertex true true true false false)
    (vertex true true false true true) = 0
  simp only [word, vertex, cond, left, stack_d_apply, tensor_d_apply, Cx.sgn,
    hx, hz, smul_zero, Pairing.map_zero_left, Pairing.map_zero_right, add_zero, Functor.map_zero]

set_option maxHeartbeats 800000 in
-- Keep the subscripts of the successive Gaussian maps explicit.
private theorem positive_reduction_row_one (w : Bool)
    (h : (word (P := P) (k := k) w true).complex.d (normalVertex w 1)
      (vertex w true false true true) = 0) :
    MatIndex.pointIn (positiveReducedComplex (P := P) (k := k) w).X (normalReducedIndex w 1) ≫
        (positiveReductionEquiv w).inv.f =
      MatIndex.pointIn (deloopedComplex w true).X (normalExpandedIndex w 1) ≫
        (deloopIso w true).inv.f := by
  change _ ≫ ((positiveSecondCancellation w).homotopyEquiv.inv.f ≫
    (positiveFirstCancellation w).homotopyEquiv.inv.f ≫ (deloopIso w true).inv.f) = _
  have hd : (positiveOnceReduced (P := P) (k := k) w).d (normalReducedIndex w 1).val
      (positiveReducedTarget w) = 0 := by
    rw [normalOnceReduced_d, delooped_d_apply]
    change _ ≫ ((word (P := P) (k := k) w true).complex.d
      (normalVertex w 1) (vertex w true false true true)) ≫ _ = 0
    simp only [h, Limits.zero_comp, Limits.comp_zero]
  have hi : MatIndex.pointIn (positiveReducedComplex (P := P) (k := k) w).X
      (normalReducedIndex w 1) ≫ (positiveSecondCancellation w).homotopyEquiv.inv.f =
        MatIndex.pointIn (positiveOnceReduced w).X (normalReducedIndex w 1).val :=
    pivot_include_unchanged_row _ _ _ _ _ _ _ _ hd
  have hj : MatIndex.pointIn (positiveOnceReduced (P := P) (k := k) w).X
      (normalReducedIndex w 1).val ≫
      (positiveFirstCancellation w).homotopyEquiv.inv.f =
        MatIndex.pointIn (deloopedComplex w true).X (normalExpandedIndex w 1) :=
    pivot_include_unchanged_row _ _ _ _ _ _ _ _ (normalExpanded_firstTarget_zero w 1)
  rw [← Category.assoc, ← Category.assoc, hi, hj]

private theorem deloop_row_one_circle_zero :
    (MatIndex.pointIn (deloopedComplex (P := P) (k := k) true true).X
        (normalExpandedIndex true 1) ≫ (deloopIso true true).inv.f) ≫
      MatIndex.pointOut (word true true).complex.X (vertex true true false true false) = 0 := by
  refine Mat_.hom_ext _ _ fun a b => ?_
  rw [MatIndex.comp_pointOut, MatIndex.pointIn_comp]
  simp only [deloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionInv,
    dite_eq_right (show (normalExpandedIndex (P := P) (k := k) true 1).1 ≠
      vertex true true false true false from
        (show ((true, false), false) ≠ ((false, true), false) from by decide))]
  rfl

set_option maxHeartbeats 800000 in
-- Compose the unchanged retained row and extract its zero circle component.
private theorem positiveInv_parallel_low_to_circle_zero :
    (positiveInv (P := P) (k := k)).f (normalVertex false 1)
      (vertex true true false true false) = 0 := by
  let j := vertex (P := P) (k := k) true true false true false
  let f := (positiveReductionEquiv (P := P) (k := k) false).hom.f
  let g := (positiveReducedIso (P := P) (k := k)).inv.f
  let u := (positiveReductionEquiv (P := P) (k := k) true).inv.f
  let a := MatIndex.pointIn (word (P := P) (k := k) false true).complex.X (normalVertex false 1)
  let b := MatIndex.pointOut (word (P := P) (k := k) true true).complex.X j
  have hz : (a ≫ (((f ≫ g) ≫ u) ≫ b)) = 0 := by
    let Q := MatIndex.pointIn (positiveReducedComplex (P := P) (k := k) false).X
      (normalReducedIndex false 1)
    let T := MatIndex.pointIn (positiveReducedComplex (P := P) (k := k) true).X
      (normalReducedIndex true 1)
    let U := MatIndex.pointIn (deloopedComplex (P := P) (k := k) true true).X
      (normalExpandedIndex true 1)
    let v := (deloopIso (P := P) (k := k) true true).inv.f
    let e := (Mat_.embedding _).map (vertexTransport (P := P) (k := k) false 1).hom
    let e' := (Mat_.embedding _).map (positiveCoordinatesCylinder (P := P) (k := k) 1).inv
    calc
      _ = (a ≫ f) ≫ g ≫ u ≫ b := by simp only [Category.assoc]
      _ = e ≫ (Q ≫ g) ≫ u ≫ b :=
        (congrArg (fun m => m ≫ g ≫ u ≫ b) (positive_reduction_row false 1)).trans
          (by simp only [Category.assoc, e, Q])
      _ = e ≫ e' ≫ (T ≫ u) ≫ b :=
        (congrArg (fun m => e ≫ m ≫ u ≫ b) (positiveReduced_inv_row 1)).trans
          (by simp only [Category.assoc, e', T])
      _ = e ≫ e' ≫ ((U ≫ v) ≫ b) := by
        rw [show T ≫ u = U ≫ v from
          positive_reduction_row_one true positive_d100_011_zero]
      _ = 0 := by
        rw [show (U ≫ v) ≫ b = 0 from deloop_row_one_circle_zero,
          Limits.comp_zero, Limits.comp_zero]
  have h := congrArg (fun m => m PUnit.unit PUnit.unit) hz
  rw [MatIndex.pointIn_comp, MatIndex.comp_pointOut] at h
  exact h

/-- MWW external homological degree for a three-crossing sweep passage.
The internal crossing is the last at the source `212` and first at the target
`121`, as in (3.3)–(3.4), lines 604–667. -/
def sweepExternalDegree (leftWord a b c : Bool) (i : (Bool × Bool) × Bool) : ℤ :=
  if leftWord then -(crossingDegree b i.1.2 + crossingDegree c i.2)
  else -(crossingDegree a i.1.1 + crossingDegree b i.1.2)

/-- The all-positive Gaussian clip is filtered in MWW external homological degree
(Lemma 3.12, lines 672–683). -/
theorem positiveInv_sweep_filtered :
    SweepAround.Filtered (sweepExternalDegree false true true true)
      (sweepExternalDegree true true true true) (positiveInv (P := P) (k := k)).f := by
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨d,e⟩,g⟩ h
  by_contra hf
  have hd := (positiveInv (P := P) (k := k)).deg _ _ h
  have hs := (show ∀ a b c d e g : Bool,
      crossingDegree true d + crossingDegree true e + crossingDegree true g =
        crossingDegree true a + crossingDegree true b + crossingDegree true c + 0 →
      ¬ -(crossingDegree true a + crossingDegree true b) ≤
        -(crossingDegree true e + crossingDegree true g) →
      (((a,b),c) = ((false,false),true) ∧
        (((d,e),g) = ((false,false),true) ∨ ((d,e),g) = ((false,true),false))) ∨
      ((d,e),g) = ((false,true),true) from by decide) a b c d e g hd hf
  obtain ⟨hs, ht⟩ | ht := hs
  · apply h
    rcases ht with ht | ht
    · rw [hs, ht]
      exact positiveInv_retained_off 1 0 (by decide)
    · rw [hs, ht]
      exact positiveInv_parallel_low_to_circle_zero
  · apply h
    rw [ht]
    exact positiveInv_second_target_zero _

/-- The MWW filtration expressed directly in Lean's cohomological coordinates. -/
theorem positiveInv_sweep_filtered_neg :
    SweepAround.Filtered (fun i => -positiveSweepExternalDegree false i)
      (fun j => -positiveSweepExternalDegree true j) (positiveInv (P := P) (k := k)).f :=
  positiveInv_sweep_filtered

end ReidemeisterThree
end ExoticS4.Gl2.Tangle
