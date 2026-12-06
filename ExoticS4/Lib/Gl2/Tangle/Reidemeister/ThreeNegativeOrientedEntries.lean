/- Oriented entries of the actual negative R3 Gaussian maps (F l.1272–1283). -/
module
public import ExoticS4.Lib.Gl2.Tangle.CxCancelEntries
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeMaps
public import ExoticS4.Lib.Gl2.Tangle.Movie.R3Inputs

/-! # Oriented entries of the negative R3 maps
The all-oriented blocks are computed from the actual Gaussian maps and subdivision cylinders.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The negative all-oriented resolution is the only vertex in homological degree zero. -/
theorem negativeWord_zero_unique (w : Bool)
    (i : (word (P := P) (k := k) w false).complex.X.ι)
    (h : (word w false).complex.deg i = 0) : i = negativeNormalVertex w 4 := by
  cases w <;> rcases i with ⟨⟨a, b⟩, c⟩
  all_goals change ((bif a then (1 : ℤ) else 0) + (bif b then 1 else 0)) +
    (bif c then 1 else 0) = 0 at h
  all_goals cases a <;> cases b <;> cases c <;> norm_num at h; rfl

/-- Delooping does not create a second degree-zero summand. -/
theorem negativeDelooped_zero_unique (w : Bool)
    (p : (deloopedComplex (P := P) (k := k) w false).X.ι)
    (h : (deloopedComplex w false).deg p = 0) : p = negativeNormalExpandedIndex w 4 := by
  rcases p with ⟨v, q⟩
  have hv := negativeWord_zero_unique (P := P) (k := k) w v h
  have hn : v ≠ circleVertex (P := P) (k := k) w false := fun he =>
    (negativeNormalVertex_avoids (P := P) (k := k) w 4).2.1 (hv.symm.trans he)
  have hc : Fintype.card (deloopedVertex (P := P) (k := k) w false v).ι = 1 := by
    simpa only [ite_eq_right hn] using deloopedVertex_card (P := P) (k := k) w false v
  let : Subsingleton (deloopedVertex (P := P) (k := k) w false v).ι :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hc)
  cases hv
  exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))

/-- The first Gaussian reduction retains the unique degree-zero term. -/
theorem negativeOnceReduced_zero_unique (w : Bool)
    (p : (negativeOnceReduced (P := P) (k := k) w).X.ι)
    (h : (negativeOnceReduced w).deg p = 0) : p = (negativeNormalReducedIndex w 4).val :=
  Subtype.ext (negativeDelooped_zero_unique (P := P) (k := k) w p.val h)

/-- The final negative reduction has the same unique degree-zero term. -/
theorem negativeReduced_zero_unique (w : Bool)
    (p : (negativeReducedComplex (P := P) (k := k) w).X.ι)
    (h : (negativeReducedComplex w).deg p = 0) : p = negativeNormalReducedIndex w 4 :=
  Subtype.ext (negativeOnceReduced_zero_unique (P := P) (k := k) w p.val h)

/-- The retained all-oriented term has homological degree zero before cancellation. -/
theorem negativeOriented_deg (w : Bool) :
    (word (P := P) (k := k) w false).complex.deg (negativeNormalVertex w 4) = 0 :=
  (negativeNormalReducedIndex_deg (P := P) (k := k) w 4).trans (by rfl)

/-- Neither direction of the first negative cancellation changes the oriented diagonal. -/
theorem negativeFirst_oriented_diagonal (w : Bool) :
    (negativeFirstCancellation (P := P) (k := k) w).homotopyEquiv.hom.f
        (negativeNormalExpandedIndex w 4) (negativeNormalReducedIndex w 4).val = 𝟙 _ ∧
      (negativeFirstCancellation (P := P) (k := k) w).homotopyEquiv.inv.f
        (negativeNormalReducedIndex w 4).val (negativeNormalExpandedIndex w 4) = 𝟙 _ := by
  exact Cx.entryPivot_diagonal _ _ _ _ _ _ _ (negativeNormalReducedIndex w 4).val

/-- The second negative cancellation also fixes the retained oriented diagonal. -/
theorem negativeSecond_oriented_diagonal (w : Bool) :
    (negativeSecondCancellation (P := P) (k := k) w).homotopyEquiv.hom.f
        (negativeNormalReducedIndex w 4).val (negativeNormalReducedIndex w 4) = 𝟙 _ ∧
      (negativeSecondCancellation (P := P) (k := k) w).homotopyEquiv.inv.f
        (negativeNormalReducedIndex w 4) (negativeNormalReducedIndex w 4).val = 𝟙 _ := by
  exact Cx.entryPivot_diagonal _ _ _ _ _ _ _ (negativeNormalReducedIndex w 4)

private theorem plainIndex_fst (w p : Bool)
    (i : (word (P := P) (k := k) w p).complex.X.ι) (h : i ≠ circleVertex w p) :
    (plainIndex w p i h).1 = i := rfl

/-- The forward delooping entry at the ordinary oriented vertex is its equality cylinder. -/
theorem negativeDeloop_hom_oriented (w : Bool) :
    (deloopIso (P := P) (k := k) w false).hom.f (negativeNormalVertex w 4)
        (negativeNormalExpandedIndex w 4) =
      eqToHom (negativeNormalReducedIndex_obj w 4).symm := by
  simp only [deloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionHom,
    negativeNormalExpandedIndex, plainIndex_fst, dite_true, eqToHom_refl, Category.id_comp,
    plainIndex_hom]

/-- The reverse ordinary delooping entry is the inverse equality cylinder. -/
theorem negativeDeloop_inv_oriented (w : Bool) :
    (deloopIso (P := P) (k := k) w false).inv.f (negativeNormalExpandedIndex w 4)
        (negativeNormalVertex w 4) =
      eqToHom (negativeNormalReducedIndex_obj w 4) := by
  simp only [deloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionInv,
    negativeNormalExpandedIndex, plainIndex_fst, dite_true, eqToHom_refl, Category.comp_id,
    plainIndex_inv]

/-- The first negative contraction has the ordinary equality-cylinder block at degree zero. -/
theorem negativeFirstEquiv_hom_oriented (w : Bool) :
    (negativeFirstEquiv (P := P) (k := k) w).hom.f (negativeNormalVertex w 4)
        (negativeNormalReducedIndex w 4).val =
      eqToHom (negativeNormalReducedIndex_obj w 4).symm := by
  change ((deloopIso w false).hom ≫ (negativeFirstCancellation w).homotopyEquiv.hom).f
    (negativeNormalVertex w 4) (negativeNormalReducedIndex w 4).val = _
  rw [Cx.comp_apply_unique_degree (deloopIso w false).hom
    (negativeFirstCancellation w).homotopyEquiv.hom (negativeNormalVertex w 4)
    (negativeNormalReducedIndex w 4).val (negativeNormalExpandedIndex w 4)
    (fun t ht => negativeDelooped_zero_unique (P := P) (k := k) w t
      (ht.trans (negativeOriented_deg (P := P) (k := k) w)))]
  rw [(negativeFirst_oriented_diagonal (P := P) (k := k) w).1,
    Category.comp_id, negativeDeloop_hom_oriented]

/-- The first inverse contraction has the inverse ordinary equality-cylinder block. -/
theorem negativeFirstEquiv_inv_oriented (w : Bool) :
    (negativeFirstEquiv (P := P) (k := k) w).inv.f
        (negativeNormalReducedIndex w 4).val (negativeNormalVertex w 4) =
      eqToHom (negativeNormalReducedIndex_obj w 4) := by
  change ((negativeFirstCancellation w).homotopyEquiv.inv ≫ (deloopIso w false).inv).f
    (negativeNormalReducedIndex w 4).val (negativeNormalVertex w 4) = _
  rw [Cx.comp_apply_unique_degree (negativeFirstCancellation w).homotopyEquiv.inv
    (deloopIso w false).inv (negativeNormalReducedIndex w 4).val (negativeNormalVertex w 4)
    (negativeNormalExpandedIndex w 4)
    (fun t ht => negativeDelooped_zero_unique (P := P) (k := k) w t
      (ht.trans (negativeOriented_deg (P := P) (k := k) w))),
    (negativeFirst_oriented_diagonal (P := P) (k := k) w).2,
    Category.id_comp, negativeDeloop_inv_oriented]

/-- Both forward Gaussian cancellations preserve the ordinary oriented block. -/
theorem negativeReduction_hom_oriented (w : Bool) :
    (negativeReductionEquiv (P := P) (k := k) w).hom.f (negativeNormalVertex w 4)
        (negativeNormalReducedIndex w 4) =
      eqToHom (negativeNormalReducedIndex_obj w 4).symm := by
  change ((negativeFirstEquiv w).hom ≫ (negativeSecondCancellation w).homotopyEquiv.hom).f
    (negativeNormalVertex w 4) (negativeNormalReducedIndex w 4) = _
  rw [Cx.comp_apply_unique_degree (negativeFirstEquiv w).hom
    (negativeSecondCancellation w).homotopyEquiv.hom (negativeNormalVertex w 4)
    (negativeNormalReducedIndex w 4) (negativeNormalReducedIndex w 4).val
    (fun t ht => negativeOnceReduced_zero_unique (P := P) (k := k) w t
      (ht.trans (negativeOriented_deg (P := P) (k := k) w))),
    (negativeSecond_oriented_diagonal (P := P) (k := k) w).1,
    Category.comp_id, negativeFirstEquiv_hom_oriented]

/-- Both inverse Gaussian cancellations preserve the inverse ordinary oriented block. -/
theorem negativeReduction_inv_oriented (w : Bool) :
    (negativeReductionEquiv (P := P) (k := k) w).inv.f
        (negativeNormalReducedIndex w 4) (negativeNormalVertex w 4) =
      eqToHom (negativeNormalReducedIndex_obj w 4) := by
  change ((negativeSecondCancellation w).homotopyEquiv.inv ≫ (negativeFirstEquiv w).inv).f
    (negativeNormalReducedIndex w 4) (negativeNormalVertex w 4) = _
  rw [Cx.comp_apply_unique_degree (negativeSecondCancellation w).homotopyEquiv.inv
    (negativeFirstEquiv w).inv (negativeNormalReducedIndex w 4) (negativeNormalVertex w 4)
    (negativeNormalReducedIndex w 4).val
    (fun t ht => negativeOnceReduced_zero_unique (P := P) (k := k) w t
      (ht.trans (negativeOriented_deg (P := P) (k := k) w))),
    (negativeSecond_oriented_diagonal (P := P) (k := k) w).2,
    Category.id_comp, negativeFirstEquiv_inv_oriented]

/-- The common five-element presentation also has a unique degree-zero coordinate. -/
theorem negativeCoordinates_zero_unique (w : Bool) (i : Fin 5)
    (h : (negativeCoordinatesComplex (P := P) (k := k) w).deg i = 0) : i = 4 :=
  (negativeReducedCoordinates (P := P) (k := k) w).injective
    (negativeReduced_zero_unique (P := P) (k := k) w ((negativeReducedCoordinates w) i) h)

/-- The two explicit reindexing maps have identity entries at the oriented coordinate. -/
theorem negativeReindex_oriented_diagonal (w : Bool) :
    (Cx.reindexIso (negativeReducedComplex (P := P) (k := k) w) (Fin 5)
      (negativeReducedCoordinates w)).hom.f (4 : Fin 5) (negativeNormalReducedIndex w 4) = 𝟙 _ ∧
    (Cx.reindexIso (negativeReducedComplex (P := P) (k := k) w) (Fin 5)
      (negativeReducedCoordinates w)).inv.f (negativeNormalReducedIndex w 4) (4 : Fin 5) = 𝟙 _ := by
  constructor <;> simp only [Cx.reindexIso, Cx.coordinateIso, MatIndex.coordinateHom,
    MatIndex.coordinateInv, negativeReducedCoordinates, Equiv.ofBijective, Equiv.coe_fn_mk,
    Iso.refl_hom, Iso.refl_inv, dite_true, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The common-index chain isomorphism uses exactly its retained cylinder at coordinate four. -/
theorem negativeCoordinatesIso_oriented_diagonal :
    (negativeCoordinatesIso (P := P) (k := k)).hom.f (4 : Fin 5) (4 : Fin 5) =
        (negativeCoordinatesCylinder (P := P) (k := k) 4).hom ∧
      (negativeCoordinatesIso (P := P) (k := k)).inv.f (4 : Fin 5) (4 : Fin 5) =
        (negativeCoordinatesCylinder (P := P) (k := k) 4).inv := by
  constructor <;> simp only [negativeCoordinatesIso, Cx.coordinateIso, MatIndex.coordinateHom,
    MatIndex.coordinateInv, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  all_goals exact dite_eq_left rfl

/-- The reduced forward comparison has its specified cylinder as oriented entry. -/
theorem negativeReducedIso_hom_oriented :
    (negativeReducedIso (P := P) (k := k)).hom.f
      (negativeNormalReducedIndex true 4) (negativeNormalReducedIndex false 4) =
        (negativeCoordinatesCylinder (P := P) (k := k) 4).hom := by
  simp only [negativeReducedIso, Iso.trans_hom, Iso.symm_hom]
  erw [Cx.comp_apply_unique_degree
    (Cx.reindexIso (negativeReducedComplex true) (Fin 5) (negativeReducedCoordinates true)).inv
    (negativeCoordinatesIso.hom ≫
      (Cx.reindexIso (negativeReducedComplex false) (Fin 5) (negativeReducedCoordinates false)).hom)
    (negativeNormalReducedIndex true 4) (negativeNormalReducedIndex false 4) (4 : Fin 5)
    (fun t ht => negativeCoordinates_zero_unique (P := P) (k := k) true t
      (ht.trans (negativeOriented_deg (P := P) (k := k) true)))]
  erw [Cx.comp_apply_unique_degree negativeCoordinatesIso.hom
    (Cx.reindexIso (negativeReducedComplex false) (Fin 5) (negativeReducedCoordinates false)).hom
    (4 : Fin 5) (negativeNormalReducedIndex false 4) (4 : Fin 5)
    (fun t ht => negativeCoordinates_zero_unique (P := P) (k := k) false t
      (ht.trans (negativeOriented_deg (P := P) (k := k) true)))]
  erw [(negativeReindex_oriented_diagonal (P := P) (k := k) true).2,
    (negativeReindex_oriented_diagonal (P := P) (k := k) false).1,
    (negativeCoordinatesIso_oriented_diagonal (P := P) (k := k)).1,
    Category.comp_id, Category.id_comp]

/-- The reduced inverse comparison has its specified cylinder as oriented entry. -/
theorem negativeReducedIso_inv_oriented :
    (negativeReducedIso (P := P) (k := k)).inv.f
      (negativeNormalReducedIndex false 4) (negativeNormalReducedIndex true 4) =
        (negativeCoordinatesCylinder (P := P) (k := k) 4).inv := by
  simp only [negativeReducedIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  erw [Cx.comp_apply_unique_degree
    (Cx.reindexIso (negativeReducedComplex false) (Fin 5) (negativeReducedCoordinates false)).inv
    (negativeCoordinatesIso.inv ≫
      (Cx.reindexIso (negativeReducedComplex true) (Fin 5) (negativeReducedCoordinates true)).hom)
    (negativeNormalReducedIndex false 4) (negativeNormalReducedIndex true 4) (4 : Fin 5)
    (fun t ht => negativeCoordinates_zero_unique (P := P) (k := k) false t
      (ht.trans (negativeOriented_deg (P := P) (k := k) false)))]
  erw [Cx.comp_apply_unique_degree negativeCoordinatesIso.inv
    (Cx.reindexIso (negativeReducedComplex true) (Fin 5) (negativeReducedCoordinates true)).hom
    (4 : Fin 5) (negativeNormalReducedIndex true 4) (4 : Fin 5)
    (fun t ht => negativeCoordinates_zero_unique (P := P) (k := k) true t
      (ht.trans (negativeOriented_deg (P := P) (k := k) false)))]
  erw [(negativeReindex_oriented_diagonal (P := P) (k := k) false).2,
    (negativeReindex_oriented_diagonal (P := P) (k := k) true).1,
    (negativeCoordinatesIso_oriented_diagonal (P := P) (k := k)).2,
    Category.comp_id, Category.id_comp]

/-- The actual full forward map has exactly the transported reduced oriented block. -/
theorem negativeHom_oriented :
    (negativeHom (P := P) (k := k)).f (negativeNormalVertex true 4)
      (negativeNormalVertex false 4) =
        eqToHom (negativeNormalReducedIndex_obj true 4).symm ≫
          (negativeCoordinatesCylinder 4).hom ≫
            eqToHom (negativeNormalReducedIndex_obj false 4) := by
  simp only [negativeHom, negativeEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Cx.HEquiv.symm]
  rw [Cx.comp_apply_unique_degree (negativeReductionEquiv true).hom
    (negativeReducedIso.hom ≫ (negativeReductionEquiv false).inv)
    (negativeNormalVertex true 4) (negativeNormalVertex false 4)
    (negativeNormalReducedIndex true 4)
    (fun t ht => negativeReduced_zero_unique (P := P) (k := k) true t
      (ht.trans (negativeOriented_deg (P := P) (k := k) true)))]
  rw [Cx.comp_apply_unique_degree negativeReducedIso.hom (negativeReductionEquiv false).inv
    (negativeNormalReducedIndex true 4) (negativeNormalVertex false 4)
    (negativeNormalReducedIndex false 4)
    (fun t ht => negativeReduced_zero_unique (P := P) (k := k) false t
      (ht.trans (negativeOriented_deg (P := P) (k := k) true)))]
  rw [negativeReduction_hom_oriented, negativeReduction_inv_oriented,
    negativeReducedIso_hom_oriented]

/-- The actual full inverse map has exactly the transported reduced oriented block. -/
theorem negativeInv_oriented :
    (negativeInv (P := P) (k := k)).f (negativeNormalVertex false 4)
      (negativeNormalVertex true 4) =
        eqToHom (negativeNormalReducedIndex_obj false 4).symm ≫
          (negativeCoordinatesCylinder 4).inv ≫
            eqToHom (negativeNormalReducedIndex_obj true 4) := by
  simp only [negativeInv, negativeEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso,
    Cx.HEquiv.symm, Category.assoc]
  rw [Cx.comp_apply_unique_degree (negativeReductionEquiv false).hom
    (negativeReducedIso.inv ≫ (negativeReductionEquiv true).inv)
    (negativeNormalVertex false 4) (negativeNormalVertex true 4)
    (negativeNormalReducedIndex false 4)
    (fun t ht => negativeReduced_zero_unique (P := P) (k := k) false t
      (ht.trans (negativeOriented_deg (P := P) (k := k) false)))]
  rw [Cx.comp_apply_unique_degree negativeReducedIso.inv (negativeReductionEquiv true).inv
    (negativeNormalReducedIndex false 4) (negativeNormalVertex true 4)
    (negativeNormalReducedIndex true 4)
    (fun t ht => negativeReduced_zero_unique (P := P) (k := k) true t
      (ht.trans (negativeOriented_deg (P := P) (k := k) false)))]
  rw [negativeReduction_hom_oriented, negativeReduction_inv_oriented,
    negativeReducedIso_inv_oriented]

/-- Both oriented cylinders encode the exact nine-arc state requested by `R3Inputs`. -/
theorem normalExpand_oriented (w : Bool) (σ : Fin 3 → Bool) :
    normalExpand w 4 σ = MovieTool.R3Input.orientedState σ := by
  rw [normalExpand_eq]
  decide +revert

/-- The full oriented block is the actual comparison of the original vertex cylinders. -/
theorem negativeHom_oriented_vertex :
    (negativeHom (P := P) (k := k)).f (negativeNormalVertex true 4)
      (negativeNormalVertex false 4) =
        (negativeNormalVertexComparison (P := P) (k := k) 4).hom := by
  rw [negativeHom_oriented]
  simp only [negativeCoordinatesCylinder, negativeNormalReducedCylinder,
    negativeNormalVertexComparison, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, eqToIso.hom, eqToIso.inv, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The full oriented block is the actual comparison of the original vertex cylinders. -/
theorem negativeInv_oriented_vertex :
    (negativeInv (P := P) (k := k)).f (negativeNormalVertex false 4)
      (negativeNormalVertex true 4) =
        (negativeNormalVertexComparison (P := P) (k := k) 4).inv := by
  rw [negativeInv_oriented]
  simp only [negativeCoordinatesCylinder, negativeNormalReducedCylinder,
    negativeNormalVertexComparison, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, eqToIso.hom, eqToIso.inv, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The exact primitive forward entry, before evaluating its coefficients. -/
theorem negativeForwardEntry_cylinder :
    MovieTool.R3Input.forwardEntry (p := false) (q := false) (r := false)
        (negativeHom (P := P) (k := k)) =
      (normalCylinder (P := P) (k := k) true 4 0).inv ≫
        (normalCylinder false 4 0).hom := by
  unfold MovieTool.R3Input.forwardEntry
  erw [negativeHom_oriented_vertex]
  simp only [negativeNormalVertexComparison, negativeNormalVertexCylinder,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, eqToIso.hom, eqToIso.inv,
    eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

/-- The exact primitive backward entry, before evaluating its coefficients. -/
theorem negativeBackwardEntry_cylinder :
    MovieTool.R3Input.backwardEntry (p := false) (q := false) (r := false)
        (negativeInv (P := P) (k := k)) =
      (normalCylinder (P := P) (k := k) false 4 0).inv ≫
        (normalCylinder true 4 0).hom := by
  unfold MovieTool.R3Input.backwardEntry
  erw [negativeInv_oriented_vertex]
  simp only [negativeNormalVertexComparison, negativeNormalVertexCylinder,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, eqToIso.hom, eqToIso.inv,
    eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rfl

end ExoticS4.Gl2.Tangle.ReidemeisterThree
