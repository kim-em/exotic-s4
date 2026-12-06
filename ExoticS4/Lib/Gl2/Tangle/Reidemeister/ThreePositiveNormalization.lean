/- Oriented entries of the actual positive R3 Gaussian maps (F l.1272–1283). -/
module
public import ExoticS4.Lib.Gl2.Tangle.CxCancelEntries
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveMaps
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeOrientedEntries

/-! # Oriented entries of the positive R3 maps
The all-oriented blocks are computed from the actual Gaussian maps and subdivision cylinders.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The positive all-oriented resolution is the only vertex in homological degree zero. -/
private theorem positiveWord_zero_unique (w : Bool)
    (i : (word (P := P) (k := k) w true).complex.X.ι)
    (h : (word w true).complex.deg i = 0) : i = normalVertex w 4 := by
  cases w <;> rcases i with ⟨⟨a, b⟩, c⟩
  all_goals change ((bif a then (0 : ℤ) else -1) + (bif b then 0 else -1)) +
    (bif c then 0 else -1) = 0 at h
  all_goals cases a <;> cases b <;> cases c <;> norm_num at h; rfl

/-- Delooping does not create a second degree-zero summand. -/
private theorem positiveDelooped_zero_unique (w : Bool)
    (p : (deloopedComplex (P := P) (k := k) w true).X.ι)
    (h : (deloopedComplex w true).deg p = 0) : p = normalExpandedIndex w 4 := by
  rcases p with ⟨v, q⟩
  have hv := positiveWord_zero_unique (P := P) (k := k) w v h
  have hn : v ≠ circleVertex (P := P) (k := k) w true := fun he =>
    (normalVertex_ne_circle (P := P) (k := k) w 4) (hv.symm.trans he)
  have hc : Fintype.card (deloopedVertex (P := P) (k := k) w true v).ι = 1 := by
    simpa only [ite_eq_right hn] using deloopedVertex_card (P := P) (k := k) w true v
  let : Subsingleton (deloopedVertex (P := P) (k := k) w true v).ι :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hc)
  cases hv
  exact Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))

/-- The first Gaussian reduction retains the unique degree-zero term. -/
private theorem positiveOnceReduced_zero_unique (w : Bool)
    (p : (positiveOnceReduced (P := P) (k := k) w).X.ι)
    (h : (positiveOnceReduced w).deg p = 0) : p = (normalReducedIndex w 4).val :=
  Subtype.ext (positiveDelooped_zero_unique (P := P) (k := k) w p.val h)

/-- The final positive reduction has the same unique degree-zero term. -/
private theorem positiveReduced_zero_unique (w : Bool)
    (p : (positiveReducedComplex (P := P) (k := k) w).X.ι)
    (h : (positiveReducedComplex w).deg p = 0) : p = normalReducedIndex w 4 :=
  Subtype.ext (positiveOnceReduced_zero_unique (P := P) (k := k) w p.val h)

/-- The retained all-oriented term has homological degree zero before cancellation. -/
private theorem positiveOriented_deg (w : Bool) :
    (word (P := P) (k := k) w true).complex.deg (normalVertex w 4) = 0 :=
  (normalReducedIndex_deg (P := P) (k := k) w 4).trans (by rfl)

/-- Neither direction of the first positive cancellation changes the oriented diagonal. -/
private theorem positiveFirst_oriented_diagonal (w : Bool) :
    (positiveFirstCancellation (P := P) (k := k) w).homotopyEquiv.hom.f
        (normalExpandedIndex w 4) (normalReducedIndex w 4).val = 𝟙 _ ∧
      (positiveFirstCancellation (P := P) (k := k) w).homotopyEquiv.inv.f
        (normalReducedIndex w 4).val (normalExpandedIndex w 4) = 𝟙 _ := by
  exact Cx.entryPivot_diagonal _ _ _ _ _ _ _ (normalReducedIndex w 4).val

/-- The second positive cancellation also fixes the retained oriented diagonal. -/
private theorem positiveSecond_oriented_diagonal (w : Bool) :
    (positiveSecondCancellation (P := P) (k := k) w).homotopyEquiv.hom.f
        (normalReducedIndex w 4).val (normalReducedIndex w 4) = 𝟙 _ ∧
      (positiveSecondCancellation (P := P) (k := k) w).homotopyEquiv.inv.f
        (normalReducedIndex w 4) (normalReducedIndex w 4).val = 𝟙 _ := by
  exact Cx.entryPivot_diagonal _ _ _ _ _ _ _ (normalReducedIndex w 4)

private theorem plainIndex_fst (w p : Bool)
    (i : (word (P := P) (k := k) w p).complex.X.ι) (h : i ≠ circleVertex w p) :
    (plainIndex w p i h).1 = i := rfl

/-- The forward delooping entry at the ordinary oriented vertex is its equality cylinder. -/
private theorem positiveDeloop_hom_oriented (w : Bool) :
    (deloopIso (P := P) (k := k) w true).hom.f (normalVertex w 4)
        (normalExpandedIndex w 4) =
      eqToHom (normalReducedIndex_obj w 4).symm := by
  simp only [deloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionHom,
    normalExpandedIndex, plainIndex_fst, dite_true, eqToHom_refl, Category.id_comp,
    plainIndex_hom]

/-- The reverse ordinary delooping entry is the inverse equality cylinder. -/
private theorem positiveDeloop_inv_oriented (w : Bool) :
    (deloopIso (P := P) (k := k) w true).inv.f (normalExpandedIndex w 4)
        (normalVertex w 4) =
      eqToHom (normalReducedIndex_obj w 4) := by
  simp only [deloopIso, Cx.expandIso, Cx.expansionIso, Cx.expansionInv,
    normalExpandedIndex, plainIndex_fst, dite_true, eqToHom_refl, Category.comp_id,
    plainIndex_inv]

/-- The first positive contraction has the equality-cylinder block at degree zero. -/
private theorem positiveFirstEquiv_hom_oriented (w : Bool) :
    (positiveFirstEquiv (P := P) (k := k) w).hom.f (normalVertex w 4)
        (normalReducedIndex w 4).val =
      eqToHom (normalReducedIndex_obj w 4).symm := by
  change ((deloopIso w true).hom ≫ (positiveFirstCancellation w).homotopyEquiv.hom).f
    (normalVertex w 4) (normalReducedIndex w 4).val = _
  rw [Cx.comp_apply_unique_degree (deloopIso w true).hom
    (positiveFirstCancellation w).homotopyEquiv.hom (normalVertex w 4)
    (normalReducedIndex w 4).val (normalExpandedIndex w 4)
    (fun t ht => positiveDelooped_zero_unique (P := P) (k := k) w t
      (ht.trans (positiveOriented_deg (P := P) (k := k) w)))]
  rw [(positiveFirst_oriented_diagonal (P := P) (k := k) w).1,
    Category.comp_id, positiveDeloop_hom_oriented]

/-- The first inverse contraction has the inverse equality-cylinder block. -/
private theorem positiveFirstEquiv_inv_oriented (w : Bool) :
    (positiveFirstEquiv (P := P) (k := k) w).inv.f
        (normalReducedIndex w 4).val (normalVertex w 4) =
      eqToHom (normalReducedIndex_obj w 4) := by
  change ((positiveFirstCancellation w).homotopyEquiv.inv ≫ (deloopIso w true).inv).f
    (normalReducedIndex w 4).val (normalVertex w 4) = _
  rw [Cx.comp_apply_unique_degree (positiveFirstCancellation w).homotopyEquiv.inv
    (deloopIso w true).inv (normalReducedIndex w 4).val (normalVertex w 4)
    (normalExpandedIndex w 4)
    (fun t ht => positiveDelooped_zero_unique (P := P) (k := k) w t
      (ht.trans (positiveOriented_deg (P := P) (k := k) w))),
    (positiveFirst_oriented_diagonal (P := P) (k := k) w).2,
    Category.id_comp, positiveDeloop_inv_oriented]

/-- Both forward Gaussian cancellations preserve the ordinary oriented block. -/
private theorem positiveReduction_hom_oriented (w : Bool) :
    (positiveReductionEquiv (P := P) (k := k) w).hom.f (normalVertex w 4)
        (normalReducedIndex w 4) =
      eqToHom (normalReducedIndex_obj w 4).symm := by
  change ((positiveFirstEquiv w).hom ≫ (positiveSecondCancellation w).homotopyEquiv.hom).f
    (normalVertex w 4) (normalReducedIndex w 4) = _
  rw [Cx.comp_apply_unique_degree (positiveFirstEquiv w).hom
    (positiveSecondCancellation w).homotopyEquiv.hom (normalVertex w 4)
    (normalReducedIndex w 4) (normalReducedIndex w 4).val
    (fun t ht => positiveOnceReduced_zero_unique (P := P) (k := k) w t
      (ht.trans (positiveOriented_deg (P := P) (k := k) w))),
    (positiveSecond_oriented_diagonal (P := P) (k := k) w).1,
    Category.comp_id, positiveFirstEquiv_hom_oriented]

/-- Both inverse Gaussian cancellations preserve the inverse ordinary oriented block. -/
private theorem positiveReduction_inv_oriented (w : Bool) :
    (positiveReductionEquiv (P := P) (k := k) w).inv.f
        (normalReducedIndex w 4) (normalVertex w 4) =
      eqToHom (normalReducedIndex_obj w 4) := by
  change ((positiveSecondCancellation w).homotopyEquiv.inv ≫ (positiveFirstEquiv w).inv).f
    (normalReducedIndex w 4) (normalVertex w 4) = _
  rw [Cx.comp_apply_unique_degree (positiveSecondCancellation w).homotopyEquiv.inv
    (positiveFirstEquiv w).inv (normalReducedIndex w 4) (normalVertex w 4)
    (normalReducedIndex w 4).val
    (fun t ht => positiveOnceReduced_zero_unique (P := P) (k := k) w t
      (ht.trans (positiveOriented_deg (P := P) (k := k) w))),
    (positiveSecond_oriented_diagonal (P := P) (k := k) w).2,
    Category.id_comp, positiveFirstEquiv_inv_oriented]

/-- The common five-element presentation also has a unique degree-zero coordinate. -/
private theorem positiveCoordinates_zero_unique (w : Bool) (i : Fin 5)
    (h : (positiveCoordinatesComplex (P := P) (k := k) w).deg i = 0) : i = 4 :=
  (positiveReducedCoordinates (P := P) (k := k) w).injective
    (positiveReduced_zero_unique (P := P) (k := k) w ((positiveReducedCoordinates w) i) h)

/-- The two explicit reindexing maps have identity entries at the oriented coordinate. -/
private theorem positiveReindex_oriented_diagonal (w : Bool) :
    (Cx.reindexIso (positiveReducedComplex (P := P) (k := k) w) (Fin 5)
      (positiveReducedCoordinates w)).hom.f (4 : Fin 5) (normalReducedIndex w 4) = 𝟙 _ ∧
    (Cx.reindexIso (positiveReducedComplex (P := P) (k := k) w) (Fin 5)
      (positiveReducedCoordinates w)).inv.f (normalReducedIndex w 4) (4 : Fin 5) = 𝟙 _ := by
  constructor <;> simp only [Cx.reindexIso, Cx.coordinateIso, MatIndex.coordinateHom,
    MatIndex.coordinateInv, positiveReducedCoordinates, Equiv.ofBijective, Equiv.coe_fn_mk,
    Iso.refl_hom, Iso.refl_inv, dite_true, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The common-index chain isomorphism uses exactly its retained cylinder at coordinate four. -/
private theorem positiveCoordinatesIso_oriented_diagonal :
    (positiveCoordinatesIso (P := P) (k := k)).hom.f (4 : Fin 5) (4 : Fin 5) =
        (positiveCoordinatesCylinder (P := P) (k := k) 4).hom ∧
      (positiveCoordinatesIso (P := P) (k := k)).inv.f (4 : Fin 5) (4 : Fin 5) =
        (positiveCoordinatesCylinder (P := P) (k := k) 4).inv := by
  constructor <;> simp only [positiveCoordinatesIso, Cx.coordinateIso, MatIndex.coordinateHom,
    MatIndex.coordinateInv, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  all_goals exact dite_eq_left rfl

set_option maxHeartbeats 800000 in
-- Rewriting compares dependent indices of the actual Gaussian and reindexed complexes.
/-- The reduced forward comparison has its specified cylinder as oriented entry. -/
private theorem positiveReducedIso_hom_oriented :
    (positiveReducedIso (P := P) (k := k)).hom.f
      (normalReducedIndex true 4) (normalReducedIndex false 4) =
        (positiveCoordinatesCylinder (P := P) (k := k) 4).hom := by
  simp only [positiveReducedIso, Iso.trans_hom, Iso.symm_hom]
  erw [Cx.comp_apply_unique_degree
    (Cx.reindexIso (positiveReducedComplex true) (Fin 5) (positiveReducedCoordinates true)).inv
    (positiveCoordinatesIso.hom ≫
      (Cx.reindexIso (positiveReducedComplex false) (Fin 5) (positiveReducedCoordinates false)).hom)
    (normalReducedIndex true 4) (normalReducedIndex false 4) (4 : Fin 5)
    (fun t ht => positiveCoordinates_zero_unique (P := P) (k := k) true t
      (ht.trans (positiveOriented_deg (P := P) (k := k) true)))]
  erw [Cx.comp_apply_unique_degree positiveCoordinatesIso.hom
    (Cx.reindexIso (positiveReducedComplex false) (Fin 5) (positiveReducedCoordinates false)).hom
    (4 : Fin 5) (normalReducedIndex false 4) (4 : Fin 5)
    (fun t ht => positiveCoordinates_zero_unique (P := P) (k := k) false t
      (ht.trans (positiveOriented_deg (P := P) (k := k) true)))]
  simp only [(positiveReindex_oriented_diagonal (P := P) (k := k) true).2,
    (positiveReindex_oriented_diagonal (P := P) (k := k) false).1,
    (positiveCoordinatesIso_oriented_diagonal (P := P) (k := k)).1,
    Category.id_comp]
  exact Category.comp_id (positiveCoordinatesCylinder (P := P) (k := k) 4).hom

set_option maxHeartbeats 800000 in
-- Rewriting compares dependent indices of the actual Gaussian and reindexed complexes.
/-- The reduced inverse comparison has its specified cylinder as oriented entry. -/
private theorem positiveReducedIso_inv_oriented :
    (positiveReducedIso (P := P) (k := k)).inv.f
      (normalReducedIndex false 4) (normalReducedIndex true 4) =
        (positiveCoordinatesCylinder (P := P) (k := k) 4).inv := by
  simp only [positiveReducedIso, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  erw [Cx.comp_apply_unique_degree
    (Cx.reindexIso (positiveReducedComplex false) (Fin 5) (positiveReducedCoordinates false)).inv
    (positiveCoordinatesIso.inv ≫
      (Cx.reindexIso (positiveReducedComplex true) (Fin 5) (positiveReducedCoordinates true)).hom)
    (normalReducedIndex false 4) (normalReducedIndex true 4) (4 : Fin 5)
    (fun t ht => positiveCoordinates_zero_unique (P := P) (k := k) false t
      (ht.trans (positiveOriented_deg (P := P) (k := k) false)))]
  erw [Cx.comp_apply_unique_degree positiveCoordinatesIso.inv
    (Cx.reindexIso (positiveReducedComplex true) (Fin 5) (positiveReducedCoordinates true)).hom
    (4 : Fin 5) (normalReducedIndex true 4) (4 : Fin 5)
    (fun t ht => positiveCoordinates_zero_unique (P := P) (k := k) true t
      (ht.trans (positiveOriented_deg (P := P) (k := k) false)))]
  simp only [(positiveReindex_oriented_diagonal (P := P) (k := k) false).2,
    (positiveReindex_oriented_diagonal (P := P) (k := k) true).1,
    (positiveCoordinatesIso_oriented_diagonal (P := P) (k := k)).2,
    Category.id_comp]
  exact Category.comp_id (positiveCoordinatesCylinder (P := P) (k := k) 4).inv

/-- The actual full forward map has exactly the transported reduced oriented block. -/
private theorem positiveHom_oriented :
    (positiveHom (P := P) (k := k)).f (normalVertex true 4)
      (normalVertex false 4) =
        eqToHom (normalReducedIndex_obj true 4).symm ≫
          (positiveCoordinatesCylinder 4).hom ≫
            eqToHom (normalReducedIndex_obj false 4) := by
  simp only [positiveHom, positiveEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso, Cx.HEquiv.symm]
  rw [Cx.comp_apply_unique_degree (positiveReductionEquiv true).hom
    (positiveReducedIso.hom ≫ (positiveReductionEquiv false).inv)
    (normalVertex true 4) (normalVertex false 4)
    (normalReducedIndex true 4)
    (fun t ht => positiveReduced_zero_unique (P := P) (k := k) true t
      (ht.trans (positiveOriented_deg (P := P) (k := k) true)))]
  rw [Cx.comp_apply_unique_degree positiveReducedIso.hom (positiveReductionEquiv false).inv
    (normalReducedIndex true 4) (normalVertex false 4)
    (normalReducedIndex false 4)
    (fun t ht => positiveReduced_zero_unique (P := P) (k := k) false t
      (ht.trans (positiveOriented_deg (P := P) (k := k) true)))]
  rw [positiveReduction_hom_oriented, positiveReduction_inv_oriented,
    positiveReducedIso_hom_oriented]

/-- The actual full inverse map has exactly the transported reduced oriented block. -/
private theorem positiveInv_oriented :
    (positiveInv (P := P) (k := k)).f (normalVertex false 4)
      (normalVertex true 4) =
        eqToHom (normalReducedIndex_obj false 4).symm ≫
          (positiveCoordinatesCylinder 4).inv ≫
            eqToHom (normalReducedIndex_obj true 4) := by
  simp only [positiveInv, positiveEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso,
    Cx.HEquiv.symm, Category.assoc]
  rw [Cx.comp_apply_unique_degree (positiveReductionEquiv false).hom
    (positiveReducedIso.inv ≫ (positiveReductionEquiv true).inv)
    (normalVertex false 4) (normalVertex true 4)
    (normalReducedIndex false 4)
    (fun t ht => positiveReduced_zero_unique (P := P) (k := k) false t
      (ht.trans (positiveOriented_deg (P := P) (k := k) false)))]
  rw [Cx.comp_apply_unique_degree positiveReducedIso.inv (positiveReductionEquiv true).inv
    (normalReducedIndex false 4) (normalVertex true 4)
    (normalReducedIndex true 4)
    (fun t ht => positiveReduced_zero_unique (P := P) (k := k) true t
      (ht.trans (positiveOriented_deg (P := P) (k := k) false)))]
  rw [positiveReduction_hom_oriented, positiveReduction_inv_oriented,
    positiveReducedIso_inv_oriented]

/-- The full oriented block is the actual comparison of the original vertex cylinders. -/
private theorem positiveHom_oriented_vertex :
    (positiveHom (P := P) (k := k)).f (normalVertex true 4)
      (normalVertex false 4) =
        (normalVertexComparison (P := P) (k := k) 4).hom := by
  rw [positiveHom_oriented]
  simp only [positiveCoordinatesCylinder, normalReducedCylinder,
    normalVertexComparison, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, eqToIso.hom, eqToIso.inv, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The full oriented block is the actual comparison of the original vertex cylinders. -/
private theorem positiveInv_oriented_vertex :
    (positiveInv (P := P) (k := k)).f (normalVertex false 4)
      (normalVertex true 4) =
        (normalVertexComparison (P := P) (k := k) 4).inv := by
  rw [positiveInv_oriented]
  simp only [positiveCoordinatesCylinder, normalReducedCylinder,
    normalVertexComparison, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, eqToIso.hom, eqToIso.inv, Category.assoc,
    eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]

set_option maxHeartbeats 800000 in
-- The signed endpoint and reduced vertex types require dependent equality transport.
/-- The exact primitive forward entry, before evaluating its coefficients. -/
private theorem positiveForwardEntry_cylinder :
    MovieTool.R3Input.forwardEntry (p := true) (q := true) (r := true)
        (positiveHom (P := P) (k := k)) =
      (normalCylinder (P := P) (k := k) true 4 (normalDegree 4)).inv ≫
        (normalCylinder false 4 (normalDegree 4)).hom := by
  unfold MovieTool.R3Input.forwardEntry
  erw [positiveHom_oriented_vertex]
  simp only [normalVertexComparison, normalVertexCylinder,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

set_option maxHeartbeats 800000 in
-- The signed endpoint and reduced vertex types require dependent equality transport.
/-- The exact primitive backward entry, before evaluating its coefficients. -/
private theorem positiveBackwardEntry_cylinder :
    MovieTool.R3Input.backwardEntry (p := true) (q := true) (r := true)
        (positiveInv (P := P) (k := k)) =
      (normalCylinder (P := P) (k := k) false 4 (normalDegree 4)).inv ≫
        (normalCylinder true 4 (normalDegree 4)).hom := by
  unfold MovieTool.R3Input.backwardEntry
  erw [positiveInv_oriented_vertex]
  simp only [normalVertexComparison, normalVertexCylinder,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, eqToIso.hom, eqToIso.inv,
    Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- On the positive oriented resolution both subdivision cylinders encode the same state. -/
private theorem orientedCylinder_positive_hom_eq :
    (normalCylinder (P := P) (k := k) true 4 (normalDegree 4)).hom =
      (normalCylinder false 4 (normalDegree 4)).hom := by
  ext σ τ
  simp only [normalCylinder_hom_apply, normalExpand_oriented]

/-- The tested forward primitive block is exactly the identity foam. -/
theorem positive_forwardEntry_id :
    MovieTool.R3Input.forwardEntry (p := true) (q := true) (r := true)
      (positiveHom (P := P) (k := k)) = 𝟙 _ := by
  rw [positiveForwardEntry_cylinder, ← orientedCylinder_positive_hom_eq, Iso.inv_hom_id]
  rfl

/-- The reverse primitive block is independently the identity foam. -/
theorem positive_backwardEntry_id :
    MovieTool.R3Input.backwardEntry (p := true) (q := true) (r := true)
      (positiveInv (P := P) (k := k)) = 𝟙 _ := by
  rw [positiveBackwardEntry_cylinder, orientedCylinder_positive_hom_eq, Iso.inv_hom_id]
  rfl

/-- Direct +1 forward audit for every boundary colouring, at mmB's exact signed input. -/
theorem positive_forwardCoefficient (σ : Fin 3 → Bool) :
    MovieTool.R3Input.forwardCoefficient (p := true) (q := true) (r := true)
      (positiveHom (P := P) (k := k)) σ = 1 := by
  simpa only [MovieTool.R3Input.forwardCoefficient, positive_forwardEntry_id] using
    MovieTool.R3Input.oriented_identity_coefficient (P := P) (k := k) σ

/-- Direct +1 backward audit on the independently computed inverse entry. -/
theorem positive_backwardCoefficient (σ : Fin 3 → Bool) :
    MovieTool.R3Input.backwardCoefficient (p := true) (q := true) (r := true)
      (positiveInv (P := P) (k := k)) σ = 1 := by
  simpa only [MovieTool.R3Input.backwardCoefficient, positive_backwardEntry_id] using
    MovieTool.R3Input.oriented_identity_coefficient (P := P) (k := k) σ

/-- The positive explicit R3 equivalence meets both primitive normalization targets of #269. -/
theorem positive_orientedNormalization :
    MovieTool.R3Input.OrientedNormalization (p := true) (q := true) (r := true)
      (positiveEquiv (P := P) (k := k)) :=
  ⟨positive_forwardCoefficient, positive_backwardCoefficient⟩

end ExoticS4.Gl2.Tangle.ReidemeisterThree
