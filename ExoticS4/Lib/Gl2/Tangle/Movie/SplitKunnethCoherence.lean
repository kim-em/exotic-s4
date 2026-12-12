/-
Symmetric monoidal coherence of the split Künneth isomorphism on closed foam complexes:
unitors, associator, block append, full `S_n` Koszul permutation compatibility with
`Lasagna.SignedInputs.signOfPositions`, and ball-substitution / grafting compatibility
(MWW Theorem 5.2, Proposition 4.15; F l.199–210, 1272–1302).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.SplitKunneth
public import ExoticS4.Lib.Lasagna.SignedInputs

/-!
# Symmetric monoidal coherence for closed split Künneth

This module equips the disjoint-union pairing `closedTensor` on `Cx (FoamCat P k Empty)` with
strict chain isomorphisms for the left and right unitors (`closedTensorLeftUnitor`,
`closedTensorRightUnitor`), the associator (`closedTensorAssoc`), block append
(`disjointUnionAppendIso`), arbitrary reindexing (`disjointUnionPermIso`), and slot
substitution / grafting (`disjointUnionSubstIso`, `disjointUnionSubstReindexIso`), and proves
their exact compatibility on homology with `closedSplitKunneth` and `closedSplitKunnethN`:

* **Unitors and associator**: `closedSplitKunneth_leftUnitor`, `closedSplitKunneth_rightUnitor`,
  `closedSplitKunneth_assoc`, and `closedSplitKunnethN_one` hold strictly without sign.
* **Block append**: `closedSplitKunnethN_append` identifies the binary Künneth product of two
  `n`-ary split Künneth images with the `(m + n)`-ary split Künneth image of the appended tuple
  without sign.
* **Full `S_n` Koszul symmetry**: `closedSplitKunnethN_perm` (and `closedSplitKunnethN_perm_comp`,
  `closedSplitKunnethN_transport`) proves that `disjointUnionPermIso K e` intertwines
  `closedSplitKunnethN` with the exact `Lasagna.SignedInputs.signOfPositions` Koszul sign of
  F l.203–209 and `LasagnaAlgebra.ev_reindex`.
* **Substitution / grafting**: `closedSplitKunnethN_subst_ordered` (unsigned in graft order) and
  `closedSplitKunnethN_subst` (arbitrary target enumeration with the exact block-order Koszul sign
  of F l.207–210, 1294–1302 and `LasagnaAlgebra.ev_subst_reindex`).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle

open CategoryTheory Equiv DirectSum TensorProduct
open scoped Web TensorProduct

/-! ### Part 1: Object-level and chain-level unitors, associator, and swap isomorphism -/

/-- Every colouring of the empty web is admissible. -/
theorem emptyObj_adm {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    (σ : (emptyObj P k).E → Bool) : (emptyObj P k).web.Adm σ :=
  fun p => nomatch p

section MonoidalIsos

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Canonical left unitor isomorphism `∅ ⊔ Y ≅ Y` in `FoamCat P k Empty`. -/
def leftUnitorObjIso (Y : FoamCat P k Empty) :
    closedTensor.obj (emptyObj P k) Y ≅ Y :=
  relabelIsoEq (Equiv.emptySum Empty Y.E)
    (by
      ext p
      · rfl
      · exact p.elim)
    (zero_add _)

/-- Canonical right unitor isomorphism `X ⊔ ∅ ≅ X` in `FoamCat P k Empty`. -/
def rightUnitorObjIso (X : FoamCat P k Empty) :
    closedTensor.obj X (emptyObj P k) ≅ X :=
  relabelIsoEq (Equiv.sumEmpty X.E Empty)
    (by
      ext p
      · rfl
      · exact p.elim)
    (add_zero _)

/-- Canonical associator isomorphism `(X ⊔ Y) ⊔ Z ≅ X ⊔ (Y ⊔ Z)` in `FoamCat P k Empty`. -/
def assocObjIso (X Y Z : FoamCat P k Empty) :
    closedTensor.obj (closedTensor.obj X Y) Z ≅
      closedTensor.obj X (closedTensor.obj Y Z) :=
  relabelIsoEq (Equiv.sumAssoc X.E Y.E Z.E)
    (by
      ext p
      · rcases p with x | y | z <;> rfl
      · exact p.elim)
    (add_assoc _ _ _)

/-- Every entry of the identity matrix of `emptyObj` equals `1`. -/
theorem emptyObj_id_val (σ τ : (emptyObj P k).E → Bool) :
    Subtype.val (𝟙 (emptyObj P k)) σ τ = 1 := by
  have hστ : σ = τ := funext fun e => nomatch e
  subst hστ
  rw [FoamCat.id_val, Web.proj_apply_self]
  exact Web.chi_pos (emptyObj_adm σ)

/-- Naturality of `leftUnitorObjIso`. -/
theorem leftUnitorObjIso_natural {Y Y' : FoamCat P k Empty} (g : Y ⟶ Y') :
    closedTensor.map (𝟙 (emptyObj P k)) g ≫ (leftUnitorObjIso Y').hom =
      (leftUnitorObjIso Y).hom ≫ g := by
  apply FoamCat.hom_ext
  rw [FoamCat.comp_val, FoamCat.comp_val, closedTensor_map_val]
  refine Matrix.ext fun σ τ => ?_
  change (Web.tmul (Subtype.val (𝟙 (emptyObj P k))) g.val ⬝
      (((emptyObj P k).web.tensor Y'.web).reindex emptyEmbed).relabelMat
        (Equiv.emptySum Empty Y'.E)) σ τ =
    ((((emptyObj P k).web.tensor Y.web).reindex emptyEmbed).relabelMat
        (Equiv.emptySum Empty Y.E) ⬝ g.val) σ τ
  rw [Web.mul_relabelMat_apply, Matrix.mul_apply,
    Finset.sum_eq_single (σ ∘ (Equiv.emptySum Empty Y.E).symm)]
  · rw [Web.relabelMat, Web.tmul_apply, emptyObj_id_val, one_mul]
    change g.val (σ ∘ Sum.inr) τ * Web.chi _ = Web.chi _ * g.val (σ ∘ Sum.inr) τ
    by_cases hg : g.val (σ ∘ Sum.inr) τ = 0
    · rw [hg, zero_mul, mul_zero]
    · have hA : (((emptyObj P k).web.tensor Y.web).reindex emptyEmbed).Adm σ := by
        rw [closedTensorWeb_adm, Web.tensor_adm]
        exact ⟨emptyObj_adm _, (g.property.supported _ _ hg).1⟩
      have hB : (((emptyObj P k).web.tensor Y'.web).reindex emptyEmbed).Adm
          (τ ∘ Equiv.emptySum Empty Y'.E) := by
        rw [closedTensorWeb_adm, Web.tensor_adm]
        exact ⟨emptyObj_adm _, (g.property.supported _ _ hg).2.1⟩
      have hA' : (((emptyObj P k).web.tensor Y.web).reindex emptyEmbed).Adm σ ∧
          (σ ∘ (Equiv.emptySum Empty Y.E).symm) ∘ Equiv.emptySum Empty Y.E = σ :=
        ⟨hA, funext fun | .inl e => e.elim | .inr _ => rfl⟩
      calc g.val (σ ∘ Sum.inr) τ * Web.chi _
          = g.val (σ ∘ Sum.inr) τ * 1 := congrArg (g.val (σ ∘ Sum.inr) τ * ·) (Web.chi_pos hB)
        _ = 1 * g.val (σ ∘ Sum.inr) τ := by rw [mul_one, one_mul]
        _ = Web.chi _ * g.val (σ ∘ Sum.inr) τ :=
            congrArg (· * g.val (σ ∘ Sum.inr) τ) (Web.chi_pos hA').symm
  · intro μ _ hμ
    have hne : μ ∘ Equiv.emptySum Empty Y.E ≠ σ := fun h => hμ (by
      funext x
      have := congrFun h ((Equiv.emptySum Empty Y.E).symm x)
      simpa using this)
    rw [Web.relabelMat, Web.chi_neg (fun h => hne h.2), zero_mul]
  · simp

/-- Naturality of `rightUnitorObjIso`. -/
theorem rightUnitorObjIso_natural {X X' : FoamCat P k Empty} (f : X ⟶ X') :
    closedTensor.map f (𝟙 (emptyObj P k)) ≫ (rightUnitorObjIso X').hom =
      (rightUnitorObjIso X).hom ≫ f := by
  apply FoamCat.hom_ext
  rw [FoamCat.comp_val, FoamCat.comp_val, closedTensor_map_val]
  refine Matrix.ext fun σ τ => ?_
  change (Web.tmul f.val (Subtype.val (𝟙 (emptyObj P k))) ⬝
      ((X'.web.tensor (emptyObj P k).web).reindex emptyEmbed).relabelMat
        (Equiv.sumEmpty X'.E Empty)) σ τ =
    (((X.web.tensor (emptyObj P k).web).reindex emptyEmbed).relabelMat
        (Equiv.sumEmpty X.E Empty) ⬝ f.val) σ τ
  rw [Web.mul_relabelMat_apply, Matrix.mul_apply,
    Finset.sum_eq_single (σ ∘ (Equiv.sumEmpty X.E Empty).symm)]
  · rw [Web.relabelMat, Web.tmul_apply, emptyObj_id_val, mul_one]
    change f.val (σ ∘ Sum.inl) τ * Web.chi _ = Web.chi _ * f.val (σ ∘ Sum.inl) τ
    by_cases hf : f.val (σ ∘ Sum.inl) τ = 0
    · rw [hf, zero_mul, mul_zero]
    · have hA : ((X.web.tensor (emptyObj P k).web).reindex emptyEmbed).Adm σ := by
        rw [closedTensorWeb_adm, Web.tensor_adm]
        exact ⟨(f.property.supported _ _ hf).1, emptyObj_adm _⟩
      have hB : ((X'.web.tensor (emptyObj P k).web).reindex emptyEmbed).Adm
          (τ ∘ Equiv.sumEmpty X'.E Empty) := by
        rw [closedTensorWeb_adm, Web.tensor_adm]
        exact ⟨(f.property.supported _ _ hf).2.1, emptyObj_adm _⟩
      have hA' : ((X.web.tensor (emptyObj P k).web).reindex emptyEmbed).Adm σ ∧
          (σ ∘ (Equiv.sumEmpty X.E Empty).symm) ∘ Equiv.sumEmpty X.E Empty = σ :=
        ⟨hA, funext fun | .inl _ => rfl | .inr e => e.elim⟩
      calc f.val (σ ∘ Sum.inl) τ * Web.chi _
          = f.val (σ ∘ Sum.inl) τ * 1 := congrArg (f.val (σ ∘ Sum.inl) τ * ·) (Web.chi_pos hB)
        _ = 1 * f.val (σ ∘ Sum.inl) τ := by rw [mul_one, one_mul]
        _ = Web.chi _ * f.val (σ ∘ Sum.inl) τ :=
            congrArg (· * f.val (σ ∘ Sum.inl) τ) (Web.chi_pos hA').symm
  · intro μ _ hμ
    have hne : μ ∘ Equiv.sumEmpty X.E Empty ≠ σ := fun h => hμ (by
      funext x
      have := congrFun h ((Equiv.sumEmpty X.E Empty).symm x)
      simpa using this)
    rw [Web.relabelMat, Web.chi_neg (fun h => hne h.2), zero_mul]
  · simp

/-- Naturality of `assocObjIso`. -/
theorem assocObjIso_natural {X X' Y Y' Z Z' : FoamCat P k Empty}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    closedTensor.map (closedTensor.map f g) h ≫ (assocObjIso X' Y' Z').hom =
      (assocObjIso X Y Z).hom ≫ closedTensor.map f (closedTensor.map g h) := by
  apply FoamCat.hom_ext
  rw [FoamCat.comp_val, FoamCat.comp_val, closedTensor_map_val, closedTensor_map_val,
    closedTensor_map_val, closedTensor_map_val]
  refine Matrix.ext fun σ τ => ?_
  change (Web.tmul (Web.tmul f.val g.val) h.val ⬝
      (((closedTensor.obj X' Y').web.tensor Z'.web).reindex emptyEmbed).relabelMat
        (Equiv.sumAssoc X'.E Y'.E Z'.E)) σ τ =
    ((((closedTensor.obj X Y).web.tensor Z.web).reindex emptyEmbed).relabelMat
        (Equiv.sumAssoc X.E Y.E Z.E) ⬝ Web.tmul f.val (Web.tmul g.val h.val)) σ τ
  rw [Web.mul_relabelMat_apply, Matrix.mul_apply,
    Finset.sum_eq_single (σ ∘ (Equiv.sumAssoc X.E Y.E Z.E).symm)]
  · rw [Web.relabelMat, Web.tmul_apply, Web.tmul_apply, Web.tmul_apply, Web.tmul_apply]
    change f.val ((σ ∘ Sum.inl) ∘ Sum.inl) (τ ∘ Sum.inl) *
        g.val ((σ ∘ Sum.inl) ∘ Sum.inr) ((τ ∘ Sum.inr) ∘ Sum.inl) *
        h.val (σ ∘ Sum.inr) ((τ ∘ Sum.inr) ∘ Sum.inr) *
        Web.chi _ =
      Web.chi _ *
        (f.val ((σ ∘ Sum.inl) ∘ Sum.inl) (τ ∘ Sum.inl) *
          (g.val ((σ ∘ Sum.inl) ∘ Sum.inr) ((τ ∘ Sum.inr) ∘ Sum.inl) *
            h.val (σ ∘ Sum.inr) ((τ ∘ Sum.inr) ∘ Sum.inr)))
    by_cases h0 :
        f.val ((σ ∘ Sum.inl) ∘ Sum.inl) (τ ∘ Sum.inl) *
          g.val ((σ ∘ Sum.inl) ∘ Sum.inr) ((τ ∘ Sum.inr) ∘ Sum.inl) *
          h.val (σ ∘ Sum.inr) ((τ ∘ Sum.inr) ∘ Sum.inr) = 0
    · rw [← mul_assoc (f.val _ _), h0, zero_mul, mul_zero]
    · have hfg0 : f.val ((σ ∘ Sum.inl) ∘ Sum.inl) (τ ∘ Sum.inl) *
          g.val ((σ ∘ Sum.inl) ∘ Sum.inr) ((τ ∘ Sum.inr) ∘ Sum.inl) ≠ 0 :=
        left_ne_zero_of_mul h0
      have hf0 := left_ne_zero_of_mul hfg0
      have hg0 := right_ne_zero_of_mul hfg0
      have hh0 := right_ne_zero_of_mul h0
      have hA : (((closedTensor.obj X Y).web.tensor Z.web).reindex emptyEmbed).Adm σ := by
        rw [closedTensorWeb_adm, Web.tensor_adm]
        refine ⟨?_, (h.property.supported _ _ hh0).1⟩
        change ((X.web.tensor Y.web).reindex emptyEmbed).Adm (σ ∘ Sum.inl)
        rw [closedTensorWeb_adm, Web.tensor_adm]
        exact ⟨(f.property.supported _ _ hf0).1, (g.property.supported _ _ hg0).1⟩
      have hA' : (((closedTensor.obj X Y).web.tensor Z.web).reindex emptyEmbed).Adm σ ∧
          (σ ∘ (Equiv.sumAssoc X.E Y.E Z.E).symm) ∘ Equiv.sumAssoc X.E Y.E Z.E = σ :=
        ⟨hA, funext fun | .inl (.inl _) => rfl | .inl (.inr _) => rfl | .inr _ => rfl⟩
      have hB : (((closedTensor.obj X' Y').web.tensor Z'.web).reindex emptyEmbed).Adm
          (τ ∘ Equiv.sumAssoc X'.E Y'.E Z'.E) := by
        rw [closedTensorWeb_adm, Web.tensor_adm]
        refine ⟨?_, (h.property.supported _ _ hh0).2.1⟩
        change ((X'.web.tensor Y'.web).reindex emptyEmbed).Adm
          ((τ ∘ Equiv.sumAssoc X'.E Y'.E Z'.E) ∘ Sum.inl)
        rw [closedTensorWeb_adm, Web.tensor_adm]
        exact ⟨(f.property.supported _ _ hf0).2.1, (g.property.supported _ _ hg0).2.1⟩
      let fval := f.val ((σ ∘ Sum.inl) ∘ Sum.inl) (τ ∘ Sum.inl)
      let gval := g.val ((σ ∘ Sum.inl) ∘ Sum.inr) ((τ ∘ Sum.inr) ∘ Sum.inl)
      let hval := h.val (σ ∘ Sum.inr) ((τ ∘ Sum.inr) ∘ Sum.inr)
      calc fval * gval * hval * Web.chi _
          = fval * gval * hval * 1 := congrArg (fval * gval * hval * ·) (Web.chi_pos hB)
        _ = 1 * (fval * (gval * hval)) := by rw [mul_one, one_mul, mul_assoc]
        _ = Web.chi _ * (fval * (gval * hval)) :=
            congrArg (· * (fval * (gval * hval))) (Web.chi_pos hA').symm
  · intro μ _ hμ
    have hne : μ ∘ Equiv.sumAssoc X.E Y.E Z.E ≠ σ := fun h => hμ (by
      funext x
      have := congrFun h ((Equiv.sumAssoc X.E Y.E Z.E).symm x)
      simpa using this)
    rw [Web.relabelMat, Web.chi_neg (fun h => hne h.2), zero_mul]
  · simp

/-- `closedTensor.tensorMap` preserves chain isomorphisms. -/
def closedTensorIso {K K' L L' : Cx (FoamCat P k Empty)} (e₁ : K ≅ K') (e₂ : L ≅ L') :
    closedTensor.tensor K L ≅ closedTensor.tensor K' L' where
  hom := closedTensor.tensorMap e₁.hom e₂.hom
  inv := closedTensor.tensorMap e₁.inv e₂.inv
  hom_inv_id := by
    rw [← closedTensor.tensorMap_comp, e₁.hom_inv_id, e₂.hom_inv_id, closedTensor.tensorMap_id]
  inv_hom_id := by
    rw [← closedTensor.tensorMap_comp, e₁.inv_hom_id, e₂.inv_hom_id, closedTensor.tensorMap_id]

/-- Strict chain isomorphism `K ⊔ L ≅ L ⊔ K` given by the Koszul swap `closedTensorSwap`. -/
def closedTensorSwapIso (K L : Cx (FoamCat P k Empty)) :
    closedTensor.tensor K L ≅ closedTensor.tensor L K where
  hom := closedTensorSwap K L
  inv := closedTensorSwap L K
  hom_inv_id := closedTensorSwap_comp_swap K L
  inv_hom_id := closedTensorSwap_comp_swap L K

private theorem vacuum_d_eq_zero :
    (Diagram.vacuum (P := P) (k := k)).d () () = 0 := rfl

private theorem vacuum_id_eq_id :
    Cx.Hom.f (𝟙 (Diagram.vacuum (P := P) (k := k))) () () = 𝟙 (emptyObj P k) :=
  Mat_.id_apply_self (Diagram.vacuum (P := P) (k := k)).X ()

private theorem vacuum_sgn_eq_id :
    (Diagram.vacuum (P := P) (k := k)).sgn () () = 𝟙 (emptyObj P k) := by
  rw [Cx.sgn, Mat_.id_apply_self]
  change (0 : ℤ).negOnePow • 𝟙 (emptyObj P k) = 𝟙 (emptyObj P k)
  rw [Int.negOnePow_zero, one_smul]

/-- Strict left unitor chain isomorphism `Diagram.vacuum ⊔ K ≅ K` in `Cx (FoamCat P k Empty)`. -/
def closedTensorLeftUnitor (K : Cx (FoamCat P k Empty)) :
    closedTensor.tensor Diagram.vacuum K ≅ K where
  hom :=
    { f := fun p i' => by
        classical
        exact if h : p.2 = i' then
          (leftUnitorObjIso (K.X.X p.2)).hom ≫ eqToHom (by rw [h])
        else 0
      deg := by
        classical
        intro p i' h
        by_cases hp : p.2 = i'
        · change K.deg i' = (0 + K.deg p.2) + 0
          rw [← hp]; omega
        · exact (h (dite_eq_right_iff.mpr fun h' => (hp h').elim)).elim
      comm := by
        classical
        refine Mat_.hom_ext _ _ fun p i' => ?_
        rcases p with ⟨⟨⟩, i⟩
        change (∑ t : Unit × K.X.ι, (closedTensor.tensor Diagram.vacuum K).d ((), i) t ≫
            (if h : t.2 = i' then (leftUnitorObjIso (K.X.X t.2)).hom ≫ eqToHom (by rw [h])
              else 0)) =
          ∑ t : K.X.ι,
            (if h : i = t then (leftUnitorObjIso (K.X.X i)).hom ≫ eqToHom (by rw [h]) else 0) ≫
              K.d t i'
        rw [Finset.sum_eq_single ((), i'), Finset.sum_eq_single i]
        · simp only [dite_true, eqToHom_refl, Category.comp_id]
          change (closedTensor.map (Diagram.vacuum.d () ()) ((𝟙 K.X : K.X ⟶ K.X) i i') +
              closedTensor.map (Diagram.vacuum.sgn () ()) (K.d i i')) ≫
              (leftUnitorObjIso (K.X.X i')).hom =
            (leftUnitorObjIso (K.X.X i)).hom ≫ K.d i i'
          rw [vacuum_d_eq_zero, closedTensor.map_zero_left, zero_add, vacuum_sgn_eq_id]
          exact leftUnitorObjIso_natural (K.d i i')
        · intro t _ ht; simp [ht.symm]
        · simp
        · intro t _ ht
          rcases t with ⟨⟨⟩, j⟩
          have hne : j ≠ i' := fun h => ht (Prod.ext rfl h)
          simp [hne]
        · simp }
  inv :=
    { f := fun i q => by
        classical
        exact if h : i = q.2 then
          (leftUnitorObjIso (K.X.X i)).inv ≫
            eqToHom (show closedTensor.obj (emptyObj P k) (K.X.X i) =
              closedTensor.obj (emptyObj P k) (K.X.X q.2) by rw [h])
        else 0
      deg := by
        classical
        intro i q h
        by_cases hq : i = q.2
        · change 0 + K.deg q.2 = K.deg i + 0
          rw [← hq]; omega
        · exact (h (dite_eq_right_iff.mpr fun h' => (hq h').elim)).elim
      comm := by
        classical
        refine Mat_.hom_ext _ _ fun i q => ?_
        rcases q with ⟨⟨⟩, i'⟩
        change (∑ t : K.X.ι, K.d i t ≫
            (if h : t = i' then
              (leftUnitorObjIso (K.X.X t)).inv ≫
                eqToHom (show closedTensor.obj (emptyObj P k) (K.X.X t) =
                  closedTensor.obj (emptyObj P k) (K.X.X i') by rw [h])
            else 0)) =
          ∑ t : Unit × K.X.ι,
            (if h : i = t.2 then
              (leftUnitorObjIso (K.X.X i)).inv ≫
                eqToHom (show closedTensor.obj (emptyObj P k) (K.X.X i) =
                  closedTensor.obj (emptyObj P k) (K.X.X t.2) by rw [h])
            else 0) ≫ (closedTensor.tensor Diagram.vacuum K).d t ((), i')
        rw [Finset.sum_eq_single i', Finset.sum_eq_single ((), i)]
        · simp only [dite_true, eqToHom_refl, Category.comp_id]
          change K.d i i' ≫ (leftUnitorObjIso (K.X.X i')).inv =
            (leftUnitorObjIso (K.X.X i)).inv ≫
              (closedTensor.map (Diagram.vacuum.d () ()) ((𝟙 K.X : K.X ⟶ K.X) i i') +
                closedTensor.map (Diagram.vacuum.sgn () ()) (K.d i i'))
          rw [vacuum_d_eq_zero, closedTensor.map_zero_left, zero_add, vacuum_sgn_eq_id]
          have hd := leftUnitorObjIso_natural (K.d i i')
          have hstep := congrArg (fun u => (leftUnitorObjIso (K.X.X i)).inv ≫ u ≫
            (leftUnitorObjIso (K.X.X i')).inv) hd
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hstep
          rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hstep
          exact hstep.symm
        · intro t _ ht
          rcases t with ⟨⟨⟩, j⟩
          have hne : i ≠ j := fun h => ht (Prod.ext rfl h.symm)
          simp [hne]
        · simp
        · intro t _ ht; simp [ht]
        · simp }
  hom_inv_id := by
    classical
    refine Cx.hom_ext (Mat_.hom_ext _ _ fun p q => ?_)
    rcases p with ⟨⟨⟩, i⟩
    rcases q with ⟨⟨⟩, i'⟩
    change (∑ t : K.X.ι,
        (if h : i = t then (leftUnitorObjIso (K.X.X i)).hom ≫ eqToHom (by rw [h]) else 0) ≫
        (if h : t = i' then
          (leftUnitorObjIso (K.X.X t)).inv ≫
            eqToHom (show closedTensor.obj (emptyObj P k) (K.X.X t) =
              closedTensor.obj (emptyObj P k) (K.X.X i') by rw [h])
        else 0)) =
      Cx.Hom.f (𝟙 (closedTensor.tensor Diagram.vacuum K)) ((), i) ((), i')
    rw [Finset.sum_eq_single i]
    · by_cases hi : i = i'
      · subst hi
        simp only [dite_true, eqToHom_refl, Category.comp_id, Cx.id_f, Mat_.id_apply_self]
        exact (leftUnitorObjIso (K.X.X i)).hom_inv_id
      · rw [Cx.id_f, Mat_.id_apply_of_ne _ _ _ (fun h => hi (congrArg Prod.snd h))]
        simp [hi]
    · intro t _ ht; simp [ht.symm]
    · simp
  inv_hom_id := by
    classical
    refine Cx.hom_ext (Mat_.hom_ext _ _ fun i i' => ?_)
    change (∑ t : Unit × K.X.ι,
        (if h : i = t.2 then
          (leftUnitorObjIso (K.X.X i)).inv ≫
            eqToHom (show closedTensor.obj (emptyObj P k) (K.X.X i) =
              closedTensor.obj (emptyObj P k) (K.X.X t.2) by rw [h])
        else 0) ≫
        (if h : t.2 = i' then
          (leftUnitorObjIso (K.X.X t.2)).hom ≫ eqToHom (by rw [h])
        else 0)) =
      Cx.Hom.f (𝟙 K) i i'
    rw [Finset.sum_eq_single ((), i)]
    · by_cases hi : i = i'
      · subst hi
        simp only [dite_true, eqToHom_refl, Category.comp_id, Cx.id_f, Mat_.id_apply_self]
        exact (leftUnitorObjIso (K.X.X i)).inv_hom_id
      · rw [Cx.id_f, Mat_.id_apply_of_ne _ _ _ hi]
        simp [hi]
    · intro t _ ht
      rcases t with ⟨⟨⟩, j⟩
      have hne : i ≠ j := fun h => ht (Prod.ext rfl h.symm)
      simp [hne]
    · simp

/-- Strict right unitor chain isomorphism `K ⊔ Diagram.vacuum ≅ K` in `Cx (FoamCat P k Empty)`. -/
def closedTensorRightUnitor (K : Cx (FoamCat P k Empty)) :
    closedTensor.tensor K Diagram.vacuum ≅ K where
  hom :=
    { f := fun p i' => by
        classical
        exact if h : p.1 = i' then
          (rightUnitorObjIso (K.X.X p.1)).hom ≫ eqToHom (by rw [h])
        else 0
      deg := by
        classical
        intro p i' h
        by_cases hp : p.1 = i'
        · change K.deg i' = (K.deg p.1 + 0) + 0
          rw [← hp]; omega
        · exact (h (dite_eq_right_iff.mpr fun h' => (hp h').elim)).elim
      comm := by
        classical
        refine Mat_.hom_ext _ _ fun p i' => ?_
        rcases p with ⟨i, ⟨⟩⟩
        change (∑ t : K.X.ι × Unit, (closedTensor.tensor K Diagram.vacuum).d (i, ()) t ≫
            (if h : t.1 = i' then (rightUnitorObjIso (K.X.X t.1)).hom ≫ eqToHom (by rw [h])
              else 0)) =
          ∑ t : K.X.ι,
            (if h : i = t then (rightUnitorObjIso (K.X.X i)).hom ≫ eqToHom (by rw [h]) else 0) ≫
              K.d t i'
        rw [Finset.sum_eq_single (i', ()), Finset.sum_eq_single i]
        · simp only [dite_true, eqToHom_refl, Category.comp_id]
          change (closedTensor.map (K.d i i')
                (Cx.Hom.f (𝟙 (Diagram.vacuum (P := P) (k := k))) () ()) +
              closedTensor.map (K.sgn i i') (Diagram.vacuum.d () ())) ≫
              (rightUnitorObjIso (K.X.X i')).hom =
            (rightUnitorObjIso (K.X.X i)).hom ≫ K.d i i'
          rw [vacuum_id_eq_id, vacuum_d_eq_zero, closedTensor.map_zero_right, add_zero]
          exact rightUnitorObjIso_natural (K.d i i')
        · intro t _ ht; simp [ht.symm]
        · simp
        · intro t _ ht
          rcases t with ⟨j, ⟨⟩⟩
          have hne : j ≠ i' := fun h => ht (Prod.ext h rfl)
          simp [hne]
        · simp }
  inv :=
    { f := fun i q => by
        classical
        exact if h : i = q.1 then
          (rightUnitorObjIso (K.X.X i)).inv ≫
            eqToHom (show closedTensor.obj (K.X.X i) (emptyObj P k) =
              closedTensor.obj (K.X.X q.1) (emptyObj P k) by rw [h])
        else 0
      deg := by
        classical
        intro i q h
        by_cases hq : i = q.1
        · change K.deg q.1 + 0 = K.deg i + 0
          rw [← hq]
        · exact (h (dite_eq_right_iff.mpr fun h' => (hq h').elim)).elim
      comm := by
        classical
        refine Mat_.hom_ext _ _ fun i q => ?_
        rcases q with ⟨i', ⟨⟩⟩
        change (∑ t : K.X.ι, K.d i t ≫
            (if h : t = i' then
              (rightUnitorObjIso (K.X.X t)).inv ≫
                eqToHom (show closedTensor.obj (K.X.X t) (emptyObj P k) =
                  closedTensor.obj (K.X.X i') (emptyObj P k) by rw [h])
            else 0)) =
          ∑ t : K.X.ι × Unit,
            (if h : i = t.1 then
              (rightUnitorObjIso (K.X.X i)).inv ≫
                eqToHom (show closedTensor.obj (K.X.X i) (emptyObj P k) =
                  closedTensor.obj (K.X.X t.1) (emptyObj P k) by rw [h])
            else 0) ≫ (closedTensor.tensor K Diagram.vacuum).d t (i', ())
        rw [Finset.sum_eq_single i', Finset.sum_eq_single (i, ())]
        · simp only [dite_true, eqToHom_refl, Category.comp_id]
          change K.d i i' ≫ (rightUnitorObjIso (K.X.X i')).inv =
            (rightUnitorObjIso (K.X.X i)).inv ≫
              (closedTensor.map (K.d i i')
                  (Cx.Hom.f (𝟙 (Diagram.vacuum (P := P) (k := k))) () ()) +
                closedTensor.map (K.sgn i i') (Diagram.vacuum.d () ()))
          rw [vacuum_id_eq_id, vacuum_d_eq_zero, closedTensor.map_zero_right, add_zero]
          have hd := rightUnitorObjIso_natural (K.d i i')
          have hstep := congrArg (fun u => (rightUnitorObjIso (K.X.X i)).inv ≫ u ≫
            (rightUnitorObjIso (K.X.X i')).inv) hd
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hstep
          rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hstep
          exact hstep.symm
        · intro t _ ht
          rcases t with ⟨j, ⟨⟩⟩
          have hne : i ≠ j := fun h => ht (Prod.ext h.symm rfl)
          simp [hne]
        · simp
        · intro t _ ht; simp [ht]
        · simp }
  hom_inv_id := by
    classical
    refine Cx.hom_ext (Mat_.hom_ext _ _ fun p q => ?_)
    rcases p with ⟨i, ⟨⟩⟩
    rcases q with ⟨i', ⟨⟩⟩
    change (∑ t : K.X.ι,
        (if h : i = t then (rightUnitorObjIso (K.X.X i)).hom ≫ eqToHom (by rw [h]) else 0) ≫
        (if h : t = i' then
          (rightUnitorObjIso (K.X.X t)).inv ≫
            eqToHom (show closedTensor.obj (K.X.X t) (emptyObj P k) =
              closedTensor.obj (K.X.X i') (emptyObj P k) by rw [h])
        else 0)) =
      Cx.Hom.f (𝟙 (closedTensor.tensor K Diagram.vacuum)) (i, ()) (i', ())
    rw [Finset.sum_eq_single i]
    · by_cases hi : i = i'
      · subst hi
        simp only [dite_true, eqToHom_refl, Category.comp_id, Cx.id_f, Mat_.id_apply_self]
        exact (rightUnitorObjIso (K.X.X i)).hom_inv_id
      · rw [Cx.id_f, Mat_.id_apply_of_ne _ _ _ (fun h => hi (congrArg Prod.fst h))]
        simp [hi]
    · intro t _ ht; simp [ht.symm]
    · simp
  inv_hom_id := by
    classical
    refine Cx.hom_ext (Mat_.hom_ext _ _ fun i i' => ?_)
    change (∑ t : K.X.ι × Unit,
        (if h : i = t.1 then
          (rightUnitorObjIso (K.X.X i)).inv ≫
            eqToHom (show closedTensor.obj (K.X.X i) (emptyObj P k) =
              closedTensor.obj (K.X.X t.1) (emptyObj P k) by rw [h])
        else 0) ≫
        (if h : t.1 = i' then
          (rightUnitorObjIso (K.X.X t.1)).hom ≫ eqToHom (by rw [h])
        else 0)) =
      Cx.Hom.f (𝟙 K) i i'
    rw [Finset.sum_eq_single (i, ())]
    · by_cases hi : i = i'
      · subst hi
        simp only [dite_true, eqToHom_refl, Category.comp_id, Cx.id_f, Mat_.id_apply_self]
        exact (rightUnitorObjIso (K.X.X i)).inv_hom_id
      · rw [Cx.id_f, Mat_.id_apply_of_ne _ _ _ hi]
        simp [hi]
    · intro t _ ht
      rcases t with ⟨j, ⟨⟩⟩
      have hne : i ≠ j := fun h => ht (Prod.ext h.symm rfl)
      simp [hne]
    · simp

private theorem closedTensor_zsmul_left {A A' B B' : FoamCat P k Empty} (z : ℤ)
    (u : A ⟶ A') (v : B ⟶ B') :
    closedTensor.map (z • u) v = z • closedTensor.map u v := by
  apply FoamCat.hom_ext
  have hcoe : ∀ {C D : FoamCat P k Empty} (m : C ⟶ D), (z • m).val = z • m.val := fun _ => rfl
  rw [hcoe, closedTensor_map_val, closedTensor_map_val, hcoe]
  ext σ τ
  simp only [Matrix.smul_apply, Web.tmul_apply, zsmul_eq_mul, mul_assoc]

private theorem closedTensor_zsmul_right {A A' B B' : FoamCat P k Empty} (z : ℤ)
    (u : A ⟶ A') (v : B ⟶ B') :
    closedTensor.map u (z • v) = z • closedTensor.map u v := by
  apply FoamCat.hom_ext
  have hcoe : ∀ {C D : FoamCat P k Empty} (m : C ⟶ D), (z • m).val = z • m.val := fun _ => rfl
  rw [hcoe, closedTensor_map_val, closedTensor_map_val, hcoe]
  ext σ τ
  simp only [Matrix.smul_apply, Web.tmul_apply, zsmul_eq_mul]
  ring

private theorem closedTensorAssoc_d_comm (K L M : Cx (FoamCat P k Empty))
    (i i' : K.X.ι) (j j' : L.X.ι) (l l' : M.X.ι) :
    (closedTensor.tensor (closedTensor.tensor K L) M).d ((i, j), l) ((i', j'), l') ≫
        (assocObjIso (K.X.X i') (L.X.X j') (M.X.X l')).hom =
      (assocObjIso (K.X.X i) (L.X.X j) (M.X.X l)).hom ≫
        (closedTensor.tensor K (closedTensor.tensor L M)).d (i, (j, l)) (i', (j', l')) := by
  let sKL : closedTensor.obj (K.X.X i) (L.X.X j) ⟶ closedTensor.obj (K.X.X i') (L.X.X j') :=
    (closedTensor.tensor K L).sgn (i, j) (i', j')
  let idLM : closedTensor.obj (L.X.X j) (M.X.X l) ⟶ closedTensor.obj (L.X.X j') (M.X.X l') :=
    (𝟙 (closedTensor.tensor L M).X : _ ⟶ _) (j, l) (j', l')
  change (closedTensor.map
      (closedTensor.map (K.d i i') ((𝟙 L.X : L.X ⟶ L.X) j j') +
        closedTensor.map (K.sgn i i') (L.d j j'))
      ((𝟙 M.X : M.X ⟶ M.X) l l') +
      closedTensor.map sKL (M.d l l')) ≫
      (assocObjIso (K.X.X i') (L.X.X j') (M.X.X l')).hom =
    (assocObjIso (K.X.X i) (L.X.X j) (M.X.X l)).hom ≫
      (closedTensor.map (K.d i i') idLM +
        closedTensor.map (K.sgn i i')
          (closedTensor.map (L.d j j') ((𝟙 M.X : M.X ⟶ M.X) l l') +
            closedTensor.map (L.sgn j j') (M.d l l')))
  rw [closedTensor.map_add_left, closedTensor.map_add_right,
    Preadditive.add_comp, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
    add_assoc]
  congr 1
  · have h1 : idLM =
        closedTensor.map ((𝟙 L.X : L.X ⟶ L.X) j j') ((𝟙 M.X : M.X ⟶ M.X) l l') :=
      (congrFun₂ (closedTensor.matMap_id L.X M.X) (j, l) (j', l')).symm
    rw [h1]
    exact assocObjIso_natural _ _ _
  · congr 1
    · exact assocObjIso_natural _ _ _
    · by_cases hij : i = i' ∧ j = j'
      · rcases hij with ⟨rfl, rfl⟩
        have hsgnKL : sKL =
            (K.deg i + L.deg j).negOnePow •
              closedTensor.map (𝟙 (K.X.X i)) (𝟙 (L.X.X j)) := by
          dsimp only [sKL]
          rw [Cx.sgn, Mat_.id_apply_self, closedTensor.map_id]
          rfl
        have hsgnK : K.sgn i i = (K.deg i).negOnePow • 𝟙 (K.X.X i) := by
          rw [Cx.sgn, Mat_.id_apply_self]
        have hsgnL : L.sgn j j = (L.deg j).negOnePow • 𝟙 (L.X.X j) := by
          rw [Cx.sgn, Mat_.id_apply_self]
        rw [hsgnKL, hsgnK, hsgnL, Units.smul_def, Units.smul_def, Units.smul_def,
          closedTensor_zsmul_left, closedTensor_zsmul_left, closedTensor_zsmul_left,
          closedTensor_zsmul_right, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
          Preadditive.comp_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
          assocObjIso_natural]
      · have hne : (i, j) ≠ (i', j') := fun h =>
          hij ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        have hL0 : sKL = 0 := by
          dsimp only [sKL]
          rw [Cx.sgn, Mat_.id_apply_of_ne _ _ _ hne, smul_zero]
        have hR0 : closedTensor.map (K.sgn i i')
            (closedTensor.map (L.sgn j j') (M.d l l')) = 0 := by
          by_cases hi : i = i'
          · have hj : j ≠ j' := fun hj => hij ⟨hi, hj⟩
            have hLsgn : L.sgn j j' = 0 := by
              rw [Cx.sgn, Mat_.id_apply_of_ne L.X j j' hj, smul_zero]
            rw [hLsgn, closedTensor.map_zero_left, closedTensor.map_zero_right]
          · have hKsgn : K.sgn i i' = 0 := by
              rw [Cx.sgn, Mat_.id_apply_of_ne K.X i i' hi, smul_zero]
            rw [hKsgn, closedTensor.map_zero_left]
        rw [hL0, closedTensor.map_zero_left, Limits.zero_comp, hR0, Limits.comp_zero]

/-- Strict associator chain isomorphism `(K ⊔ L) ⊔ M ≅ K ⊔ (L ⊔ M)` in
`Cx (FoamCat P k Empty)`. -/
def closedTensorAssoc (K L M : Cx (FoamCat P k Empty)) :
    closedTensor.tensor (closedTensor.tensor K L) M ≅
      closedTensor.tensor K (closedTensor.tensor L M) where
  hom :=
    { f := fun p q => by
        classical
        exact if h : p.1.1 = q.1 ∧ p.1.2 = q.2.1 ∧ p.2 = q.2.2 then
          (assocObjIso (K.X.X p.1.1) (L.X.X p.1.2) (M.X.X p.2)).hom ≫
            eqToHom (show closedTensor.obj (K.X.X p.1.1)
                (closedTensor.obj (L.X.X p.1.2) (M.X.X p.2)) =
              closedTensor.obj (K.X.X q.1)
                (closedTensor.obj (L.X.X q.2.1) (M.X.X q.2.2)) by
              rw [h.1, h.2.1, h.2.2])
        else 0
      deg := by
        classical
        intro p q h
        by_cases hpq : p.1.1 = q.1 ∧ p.1.2 = q.2.1 ∧ p.2 = q.2.2
        · change K.deg q.1 + (L.deg q.2.1 + M.deg q.2.2) =
            ((K.deg p.1.1 + L.deg p.1.2) + M.deg p.2) + 0
          rw [← hpq.1, ← hpq.2.1, ← hpq.2.2]; omega
        · exact (h (dite_eq_right_iff.mpr fun h' => (hpq h').elim)).elim
      comm := by
        classical
        refine Mat_.hom_ext _ _ fun p q => ?_
        rcases p with ⟨⟨i, j⟩, l⟩
        rcases q with ⟨i', ⟨j', l'⟩⟩
        change (∑ t : (K.X.ι × L.X.ι) × M.X.ι,
            (closedTensor.tensor (closedTensor.tensor K L) M).d ((i, j), l) t ≫
              (if h : t.1.1 = i' ∧ t.1.2 = j' ∧ t.2 = l' then
                (assocObjIso (K.X.X t.1.1) (L.X.X t.1.2) (M.X.X t.2)).hom ≫
                  eqToHom (show closedTensor.obj (K.X.X t.1.1)
                      (closedTensor.obj (L.X.X t.1.2) (M.X.X t.2)) =
                    closedTensor.obj (K.X.X i')
                      (closedTensor.obj (L.X.X j') (M.X.X l')) by rw [h.1, h.2.1, h.2.2])
              else 0)) =
          ∑ t : K.X.ι × (L.X.ι × M.X.ι),
            (if h : i = t.1 ∧ j = t.2.1 ∧ l = t.2.2 then
              (assocObjIso (K.X.X i) (L.X.X j) (M.X.X l)).hom ≫
                eqToHom (show closedTensor.obj (K.X.X i)
                    (closedTensor.obj (L.X.X j) (M.X.X l)) =
                  closedTensor.obj (K.X.X t.1)
                    (closedTensor.obj (L.X.X t.2.1) (M.X.X t.2.2)) by rw [h.1, h.2.1, h.2.2])
            else 0) ≫
              (closedTensor.tensor K (closedTensor.tensor L M)).d t (i', (j', l'))
        rw [Finset.sum_eq_single ((i', j'), l'), Finset.sum_eq_single (i, (j, l))]
        · simp only [and_self, dite_true, eqToHom_refl, Category.comp_id]
          exact closedTensorAssoc_d_comm K L M i i' j j' l l'
        · intro t _ ht
          have hne : ¬(i = t.1 ∧ j = t.2.1 ∧ l = t.2.2) := fun ⟨h1, h2, h3⟩ =>
            ht (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))
          simp [hne]
        · simp
        · intro t _ ht
          have hne : ¬(t.1.1 = i' ∧ t.1.2 = j' ∧ t.2 = l') := fun ⟨h1, h2, h3⟩ =>
            ht (Prod.ext (Prod.ext h1 h2) h3)
          simp [hne]
        · simp }
  inv :=
    { f := fun p q => by
        classical
        exact if h : p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2 then
          (assocObjIso (K.X.X p.1) (L.X.X p.2.1) (M.X.X p.2.2)).inv ≫
            eqToHom (show closedTensor.obj (closedTensor.obj (K.X.X p.1) (L.X.X p.2.1))
                (M.X.X p.2.2) =
              closedTensor.obj (closedTensor.obj (K.X.X q.1.1) (L.X.X q.1.2))
                (M.X.X q.2) by rw [h.1, h.2.1, h.2.2])
        else 0
      deg := by
        classical
        intro p q h
        by_cases hpq : p.1 = q.1.1 ∧ p.2.1 = q.1.2 ∧ p.2.2 = q.2
        · change (K.deg q.1.1 + L.deg q.1.2) + M.deg q.2 =
            (K.deg p.1 + (L.deg p.2.1 + M.deg p.2.2)) + 0
          rw [← hpq.1, ← hpq.2.1, ← hpq.2.2]; omega
        · exact (h (dite_eq_right_iff.mpr fun h' => (hpq h').elim)).elim
      comm := by
        classical
        refine Mat_.hom_ext _ _ fun p q => ?_
        rcases p with ⟨i, ⟨j, l⟩⟩
        rcases q with ⟨⟨i', j'⟩, l'⟩
        change (∑ t : K.X.ι × (L.X.ι × M.X.ι),
            (closedTensor.tensor K (closedTensor.tensor L M)).d (i, (j, l)) t ≫
              (if h : t.1 = i' ∧ t.2.1 = j' ∧ t.2.2 = l' then
                (assocObjIso (K.X.X t.1) (L.X.X t.2.1) (M.X.X t.2.2)).inv ≫
                  eqToHom (show closedTensor.obj (closedTensor.obj (K.X.X t.1) (L.X.X t.2.1))
                      (M.X.X t.2.2) =
                    closedTensor.obj (closedTensor.obj (K.X.X i') (L.X.X j'))
                      (M.X.X l') by rw [h.1, h.2.1, h.2.2])
              else 0)) =
          ∑ t : (K.X.ι × L.X.ι) × M.X.ι,
            (if h : i = t.1.1 ∧ j = t.1.2 ∧ l = t.2 then
              (assocObjIso (K.X.X i) (L.X.X j) (M.X.X l)).inv ≫
                eqToHom (show closedTensor.obj (closedTensor.obj (K.X.X i) (L.X.X j))
                    (M.X.X l) =
                  closedTensor.obj (closedTensor.obj (K.X.X t.1.1) (L.X.X t.1.2))
                    (M.X.X t.2) by rw [h.1, h.2.1, h.2.2])
            else 0) ≫
              (closedTensor.tensor (closedTensor.tensor K L) M).d t ((i', j'), l')
        rw [Finset.sum_eq_single (i', (j', l')), Finset.sum_eq_single ((i, j), l)]
        · simp only [and_self, dite_true, eqToHom_refl, Category.comp_id]
          have hd := closedTensorAssoc_d_comm K L M i i' j j' l l'
          have hstep := congrArg (fun u => (assocObjIso (K.X.X i) (L.X.X j) (M.X.X l)).inv ≫
              u ≫ (assocObjIso (K.X.X i') (L.X.X j') (M.X.X l')).inv) hd
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hstep
          have hstep' :
              (assocObjIso (K.X.X i) (L.X.X j) (M.X.X l)).inv ≫
                (closedTensor.tensor (closedTensor.tensor K L) M).d ((i, j), l) ((i', j'), l') =
              (closedTensor.tensor K (closedTensor.tensor L M)).d (i, (j, l)) (i', (j', l')) ≫
                (assocObjIso (K.X.X i') (L.X.X j') (M.X.X l')).inv := by
            rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hstep
            exact hstep
          exact hstep'.symm
        · intro t _ ht
          have hne : ¬(i = t.1.1 ∧ j = t.1.2 ∧ l = t.2) := fun ⟨h1, h2, h3⟩ =>
            ht (Prod.ext (Prod.ext h1.symm h2.symm) h3.symm)
          simp [hne]
        · simp
        · intro t _ ht
          have hne : ¬(t.1 = i' ∧ t.2.1 = j' ∧ t.2.2 = l') := fun ⟨h1, h2, h3⟩ =>
            ht (Prod.ext h1 (Prod.ext h2 h3))
          simp [hne]
        · simp }
  hom_inv_id := by
    classical
    refine Cx.hom_ext (Mat_.hom_ext _ _ fun p q => ?_)
    rcases p with ⟨⟨i, j⟩, l⟩
    rcases q with ⟨⟨i', j'⟩, l'⟩
    change (∑ t : K.X.ι × (L.X.ι × M.X.ι),
        (if h : i = t.1 ∧ j = t.2.1 ∧ l = t.2.2 then
          (assocObjIso (K.X.X i) (L.X.X j) (M.X.X l)).hom ≫
            eqToHom (show closedTensor.obj (K.X.X i) (closedTensor.obj (L.X.X j) (M.X.X l)) =
              closedTensor.obj (K.X.X t.1) (closedTensor.obj (L.X.X t.2.1) (M.X.X t.2.2)) by
              rw [h.1, h.2.1, h.2.2])
        else 0) ≫
        (if h : t.1 = i' ∧ t.2.1 = j' ∧ t.2.2 = l' then
          (assocObjIso (K.X.X t.1) (L.X.X t.2.1) (M.X.X t.2.2)).inv ≫
            eqToHom (show closedTensor.obj (closedTensor.obj (K.X.X t.1) (L.X.X t.2.1))
                (M.X.X t.2.2) =
              closedTensor.obj (closedTensor.obj (K.X.X i') (L.X.X j')) (M.X.X l') by
              rw [h.1, h.2.1, h.2.2])
        else 0)) =
      Cx.Hom.f (𝟙 (closedTensor.tensor (closedTensor.tensor K L) M)) ((i, j), l) ((i', j'), l')
    rw [Finset.sum_eq_single (i, (j, l))]
    · by_cases h : i = i' ∧ j = j' ∧ l = l'
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp only [and_self, dite_true, eqToHom_refl, Category.comp_id, Cx.id_f, Mat_.id_apply_self]
        exact (assocObjIso (K.X.X i) (L.X.X j) (M.X.X l)).hom_inv_id
      · have hpq : ((i, j), l) ≠ ((i', j'), l') := fun he =>
          h ⟨congrArg (fun x => x.1.1) he, congrArg (fun x => x.1.2) he, congrArg Prod.snd he⟩
        rw [Cx.id_f, Mat_.id_apply_of_ne _ _ _ hpq]
        simp [h]
    · intro t _ ht
      have hne : ¬(i = t.1 ∧ j = t.2.1 ∧ l = t.2.2) := fun ⟨h1, h2, h3⟩ =>
        ht (Prod.ext h1.symm (Prod.ext h2.symm h3.symm))
      simp [hne]
    · simp
  inv_hom_id := by
    classical
    refine Cx.hom_ext (Mat_.hom_ext _ _ fun p q => ?_)
    rcases p with ⟨i, ⟨j, l⟩⟩
    rcases q with ⟨i', ⟨j', l'⟩⟩
    change (∑ t : (K.X.ι × L.X.ι) × M.X.ι,
        (if h : i = t.1.1 ∧ j = t.1.2 ∧ l = t.2 then
          (assocObjIso (K.X.X i) (L.X.X j) (M.X.X l)).inv ≫
            eqToHom (show closedTensor.obj (closedTensor.obj (K.X.X i) (L.X.X j)) (M.X.X l) =
              closedTensor.obj (closedTensor.obj (K.X.X t.1.1) (L.X.X t.1.2)) (M.X.X t.2) by
              rw [h.1, h.2.1, h.2.2])
        else 0) ≫
        (if h : t.1.1 = i' ∧ t.1.2 = j' ∧ t.2 = l' then
          (assocObjIso (K.X.X t.1.1) (L.X.X t.1.2) (M.X.X t.2)).hom ≫
            eqToHom (show closedTensor.obj (K.X.X t.1.1)
                (closedTensor.obj (L.X.X t.1.2) (M.X.X t.2)) =
              closedTensor.obj (K.X.X i') (closedTensor.obj (L.X.X j') (M.X.X l')) by
              rw [h.1, h.2.1, h.2.2])
        else 0)) =
      Cx.Hom.f (𝟙 (closedTensor.tensor K (closedTensor.tensor L M))) (i, (j, l)) (i', (j', l'))
    rw [Finset.sum_eq_single ((i, j), l)]
    · by_cases h : i = i' ∧ j = j' ∧ l = l'
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp only [and_self, dite_true, eqToHom_refl, Category.comp_id, Cx.id_f, Mat_.id_apply_self]
        exact (assocObjIso (K.X.X i) (L.X.X j) (M.X.X l)).inv_hom_id
      · have hpq : (i, (j, l)) ≠ (i', (j', l')) := fun he =>
          h ⟨congrArg Prod.fst he, congrArg (fun x => x.2.1) he, congrArg (fun x => x.2.2) he⟩
        rw [Cx.id_f, Mat_.id_apply_of_ne _ _ _ hpq]
        simp [h]
    · intro t _ ht
      have hne : ¬(i = t.1.1 ∧ j = t.1.2 ∧ l = t.2) := fun ⟨h1, h2, h3⟩ =>
        ht (Prod.ext (Prod.ext h1.symm h2.symm) h3.symm)
      simp [hne]
    · simp

end MonoidalIsos

/-! ### Part 2: Chain-level and homology-level coherence for unitors, associator, and Koszul swap -/

section ChainCoherence

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

private theorem vacuum_matrixAtZero_id_val (σ τ : (emptyObj P k).E → Bool) :
    (FoamCat.matrixAtZero (Diagram.vacuum (P := P) (k := k)) Diagram.vacuum
      (Cx.Hom.f (𝟙 Diagram.vacuum)) () ()).val σ τ = 1 := by
  have h1 : (FoamCat.matrixAtZero (Diagram.vacuum (P := P) (k := k)) Diagram.vacuum
      (Cx.Hom.f (𝟙 Diagram.vacuum)) () ()).val = Subtype.val (𝟙 (emptyObj P k)) :=
    congrArg Subtype.val vacuum_id_eq_id
  rw [h1]
  exact emptyObj_id_val σ τ

/-- Chain-level left unitor compatibility for `closedSplitChain`. -/
theorem closedSplitChain_leftUnitor (K : Cx (FoamCat P k Empty))
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum K).V) :
    FoamCat.Reduced.homCompL Diagram.vacuum (closedTensor.tensor Diagram.vacuum K) K
        (FoamCat.Reduced.reducedMatrix (closedTensor.tensor Diagram.vacuum K) K
          (closedTensorLeftUnitor K).hom.f)
        ((closedSplitChain Diagram.vacuum K).f
          (FoamCat.Reduced.reducedMatrix Diagram.vacuum Diagram.vacuum
            (Cx.Hom.f (𝟙 Diagram.vacuum)) ⊗ₜ[k] x)) = x := by
  have H :
      (FoamCat.Reduced.homCompL Diagram.vacuum (closedTensor.tensor Diagram.vacuum K) K
          (FoamCat.Reduced.reducedMatrix (closedTensor.tensor Diagram.vacuum K) K
            (closedTensorLeftUnitor K).hom.f)).comp
        (closedSplitBilinear Diagram.vacuum K
          (FoamCat.Reduced.reducedMatrix Diagram.vacuum Diagram.vacuum
            (Cx.Hom.f (𝟙 Diagram.vacuum)))) =
        LinearMap.id := by
    refine GComplex.sum_ext fun q g => ?_
    change FoamCat.Reduced.homCompL Diagram.vacuum (closedTensor.tensor Diagram.vacuum K) K
        ((FoamCat.Reduced.reduceHom _ _).f
          (FoamCat.homIncl _ _ 0 (FoamCat.matrixAtZero _ _ (closedTensorLeftUnitor K).hom.f)))
        (closedSplitBilinear Diagram.vacuum K
          ((FoamCat.Reduced.reduceHom _ _).f
            (FoamCat.homIncl _ _ 0 (FoamCat.matrixAtZero _ _ (Cx.Hom.f (𝟙 Diagram.vacuum)))))
          (FoamCat.Reduced.homIncl Diagram.vacuum K q g)) =
      FoamCat.Reduced.homIncl Diagram.vacuum K q g
    rw [FoamCat.Reduced.reduceHom_incl, FoamCat.Reduced.reduceHom_incl,
      closedSplitBilinear_incl, FoamCat.Reduced.homCompL_incl]
    refine reducedHomIncl_congr (by omega) _ _ fun u (i : K.X.ι) => ?_
    rcases u with ⟨⟩
    classical
    change HEq
      (∑ p : Unit × K.X.ι,
        FoamCat₀.compQ (0 + q) 0
          (closedSplitQ Diagram.vacuum K 0 q
            ((FoamCat.Reduced.reduceQ Diagram.vacuum Diagram.vacuum 0).f
              (FoamCat.matrixAtZero Diagram.vacuum Diagram.vacuum (Cx.Hom.f (𝟙 Diagram.vacuum))))
            g () p)
          ((FoamCat₀.reduce P k Empty).map
            (FoamCat.matrixAtZero _ _ (closedTensorLeftUnitor K).hom.f p i)))
      (g () i)
    rw [Finset.sum_eq_single ((), i)]
    · obtain ⟨gi, hgi⟩ := FoamCat₀.map_surjective (g () i)
      let id0 : emptyObj P k ⟶ FoamCat.shiftObj (emptyObj P k) 0 :=
        FoamCat.matrixAtZero Diagram.vacuum Diagram.vacuum (Cx.Hom.f (𝟙 Diagram.vacuum)) () ()
      have h1 :
          closedSplitQ Diagram.vacuum K 0 q
              ((FoamCat.Reduced.reduceQ Diagram.vacuum Diagram.vacuum 0).f
                (FoamCat.matrixAtZero Diagram.vacuum Diagram.vacuum (Cx.Hom.f (𝟙 Diagram.vacuum))))
              g () ((), i) =
            (FoamCat₀.reduce P k Empty).map
              (vacuumTensorIso.hom ≫ closedTensorQ 0 q id0 gi) := by
        change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
          closedTensor₀Q (emptyObj P k) (emptyObj P k) (emptyObj P k) (K.X.X i) 0 q
            ((FoamCat₀.reduce P k Empty).map id0) (g () i) = _
        rw [← hgi, closedTensor₀Q_reduce, ← CategoryTheory.Functor.map_comp]
      rw [h1, ← hgi, FoamCat₀.compQ_reduce]
      refine reduce_hom_heq (by omega) _ _ (Matrix.ext fun σ τ => ?_)
      change ((vacuumTensorIso.hom ≫ closedTensorQ 0 q id0 gi).val ⬝
        ((closedTensorLeftUnitor K).hom.f ((), i) i).val) σ τ = gi.val σ τ
      simp only [closedTensorLeftUnitor, dite_true, eqToHom_refl, Category.comp_id]
      change ((vacuumTensorIso.hom ≫ closedTensorQ 0 q id0 gi).val ⬝
        (((emptyObj P k).web.tensor (K.X.X i).web).reindex emptyEmbed).relabelMat
          (Equiv.emptySum Empty (K.X.X i).E)) σ τ = gi.val σ τ
      rw [Web.mul_relabelMat_apply, vacuumTensor_closedTensorQ_val]
      have hid : ∀ σ' τ', id0.val σ' τ' = 1 := vacuum_matrixAtZero_id_val
      rw [hid, one_mul]
      change gi.val σ τ * Web.chi _ = gi.val σ τ
      by_cases h0 : gi.val σ τ = 0
      · rw [h0, zero_mul]
      · have hA : (((emptyObj P k).web.tensor (K.X.X i).web).reindex emptyEmbed).Adm
            (τ ∘ Equiv.emptySum Empty (K.X.X i).E) := by
          rw [closedTensorWeb_adm, Web.tensor_adm]
          exact ⟨emptyObj_adm _, (gi.property.supported _ _ h0).2.1⟩
        exact (congrArg (gi.val σ τ * ·) (Web.chi_pos hA)).trans (mul_one _)
    · intro p _ hp
      rcases p with ⟨⟨⟩, j⟩
      have hne : j ≠ i := fun h => hp (Prod.ext rfl h)
      have hz : FoamCat.matrixAtZero _ _ (closedTensorLeftUnitor K).hom.f ((), j) i = 0 := by
        apply FoamCat.hom_ext
        change ((closedTensorLeftUnitor K).hom.f ((), j) i).val = 0
        simp [closedTensorLeftUnitor, hne]
      rw [hz, (FoamCat₀.reduce P k Empty).map_zero]
      exact (FoamCat₀.compQL _ _ _ (0 + q) 0 _).map_zero
    · simp
  exact LinearMap.congr_fun H x

/-- Chain-level right unitor compatibility for `closedSplitChain`. -/
theorem closedSplitChain_rightUnitor (K : Cx (FoamCat P k Empty))
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum K).V) :
    FoamCat.Reduced.homCompL Diagram.vacuum (closedTensor.tensor K Diagram.vacuum) K
        (FoamCat.Reduced.reducedMatrix (closedTensor.tensor K Diagram.vacuum) K
          (closedTensorRightUnitor K).hom.f)
        ((closedSplitChain K Diagram.vacuum).f
          (x ⊗ₜ[k]
            FoamCat.Reduced.reducedMatrix Diagram.vacuum Diagram.vacuum
              (Cx.Hom.f (𝟙 Diagram.vacuum)))) = x := by
  have H :
      (FoamCat.Reduced.homCompL Diagram.vacuum (closedTensor.tensor K Diagram.vacuum) K
          (FoamCat.Reduced.reducedMatrix (closedTensor.tensor K Diagram.vacuum) K
            (closedTensorRightUnitor K).hom.f)).comp
        ((closedSplitBilinear K Diagram.vacuum).flip
          (FoamCat.Reduced.reducedMatrix Diagram.vacuum Diagram.vacuum
            (Cx.Hom.f (𝟙 Diagram.vacuum)))) =
        LinearMap.id := by
    refine GComplex.sum_ext fun q f => ?_
    change FoamCat.Reduced.homCompL Diagram.vacuum (closedTensor.tensor K Diagram.vacuum) K
        ((FoamCat.Reduced.reduceHom _ _).f
          (FoamCat.homIncl _ _ 0 (FoamCat.matrixAtZero _ _ (closedTensorRightUnitor K).hom.f)))
        (closedSplitBilinear K Diagram.vacuum
          (FoamCat.Reduced.homIncl Diagram.vacuum K q f)
          ((FoamCat.Reduced.reduceHom _ _).f
            (FoamCat.homIncl _ _ 0 (FoamCat.matrixAtZero _ _ (Cx.Hom.f (𝟙 Diagram.vacuum)))))) =
      FoamCat.Reduced.homIncl Diagram.vacuum K q f
    rw [FoamCat.Reduced.reduceHom_incl, FoamCat.Reduced.reduceHom_incl,
      closedSplitBilinear_incl, FoamCat.Reduced.homCompL_incl]
    refine reducedHomIncl_congr (by omega) _ _ fun u (i : K.X.ι) => ?_
    rcases u with ⟨⟩
    classical
    change HEq
      (∑ p : K.X.ι × Unit,
        FoamCat₀.compQ (q + 0) 0
          (closedSplitQ K Diagram.vacuum q 0 f
            ((FoamCat.Reduced.reduceQ Diagram.vacuum Diagram.vacuum 0).f
              (FoamCat.matrixAtZero Diagram.vacuum Diagram.vacuum (Cx.Hom.f (𝟙 Diagram.vacuum))))
            () p)
          ((FoamCat₀.reduce P k Empty).map
            (FoamCat.matrixAtZero _ _ (closedTensorRightUnitor K).hom.f p i)))
      (f () i)
    rw [Finset.sum_eq_single (i, ())]
    · obtain ⟨fi, hfi⟩ := FoamCat₀.map_surjective (f () i)
      let id0 : emptyObj P k ⟶ FoamCat.shiftObj (emptyObj P k) 0 :=
        FoamCat.matrixAtZero Diagram.vacuum Diagram.vacuum (Cx.Hom.f (𝟙 Diagram.vacuum)) () ()
      have h1 :
          closedSplitQ K Diagram.vacuum q 0 f
              ((FoamCat.Reduced.reduceQ Diagram.vacuum Diagram.vacuum 0).f
                (FoamCat.matrixAtZero Diagram.vacuum Diagram.vacuum (Cx.Hom.f (𝟙 Diagram.vacuum))))
              () (i, ()) =
            (FoamCat₀.reduce P k Empty).map
              (vacuumTensorIso.hom ≫ closedTensorQ q 0 fi id0) := by
        change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
          closedTensor₀Q (emptyObj P k) (K.X.X i) (emptyObj P k) (emptyObj P k) q 0
            (f () i) ((FoamCat₀.reduce P k Empty).map id0) = _
        rw [← hfi, closedTensor₀Q_reduce, ← CategoryTheory.Functor.map_comp]
      rw [h1, ← hfi, FoamCat₀.compQ_reduce]
      refine reduce_hom_heq (by omega) _ _ (Matrix.ext fun σ τ => ?_)
      change ((vacuumTensorIso.hom ≫ closedTensorQ q 0 fi id0).val ⬝
        ((closedTensorRightUnitor K).hom.f (i, ()) i).val) σ τ = fi.val σ τ
      simp only [closedTensorRightUnitor, dite_true, eqToHom_refl, Category.comp_id]
      change ((vacuumTensorIso.hom ≫ closedTensorQ q 0 fi id0).val ⬝
        (((K.X.X i).web.tensor (emptyObj P k).web).reindex emptyEmbed).relabelMat
          (Equiv.sumEmpty (K.X.X i).E Empty)) σ τ = fi.val σ τ
      rw [Web.mul_relabelMat_apply, vacuumTensor_closedTensorQ_val]
      have hid : ∀ σ' τ', id0.val σ' τ' = 1 := vacuum_matrixAtZero_id_val
      rw [hid, mul_one]
      change fi.val σ τ * Web.chi _ = fi.val σ τ
      by_cases h0 : fi.val σ τ = 0
      · rw [h0, zero_mul]
      · have hA : (((K.X.X i).web.tensor (emptyObj P k).web).reindex emptyEmbed).Adm
            (τ ∘ Equiv.sumEmpty (K.X.X i).E Empty) := by
          rw [closedTensorWeb_adm, Web.tensor_adm]
          exact ⟨(fi.property.supported _ _ h0).2.1, emptyObj_adm _⟩
        exact (congrArg (fi.val σ τ * ·) (Web.chi_pos hA)).trans (mul_one _)
    · intro p _ hp
      rcases p with ⟨j, ⟨⟩⟩
      have hne : j ≠ i := fun h => hp (Prod.ext h rfl)
      have hz : FoamCat.matrixAtZero _ _ (closedTensorRightUnitor K).hom.f (j, ()) i = 0 := by
        apply FoamCat.hom_ext
        change ((closedTensorRightUnitor K).hom.f (j, ()) i).val = 0
        simp [closedTensorRightUnitor, hne]
      rw [hz, (FoamCat₀.reduce P k Empty).map_zero]
      exact (FoamCat₀.compQL _ _ _ (q + 0) 0 _).map_zero
    · simp
  exact LinearMap.congr_fun H x

private theorem closedSplitChain_assoc_incl (K L M : Cx (FoamCat P k Empty))
    (q₁ q₂ q₃ : ℤ)
    (f : (FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).V)
    (g : (FoamCat.Reduced.homComplexQ Diagram.vacuum L q₂).V)
    (h : (FoamCat.Reduced.homComplexQ Diagram.vacuum M q₃).V) :
    FoamCat.Reduced.homCompL Diagram.vacuum
        (closedTensor.tensor (closedTensor.tensor K L) M)
        (closedTensor.tensor K (closedTensor.tensor L M))
        (FoamCat.Reduced.reducedMatrix _ _ (closedTensorAssoc K L M).hom.f)
        (closedSplitBilinear (closedTensor.tensor K L) M
          (closedSplitBilinear K L
            (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f)
            (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g))
          (FoamCat.Reduced.homIncl Diagram.vacuum M q₃ h)) =
      closedSplitBilinear K (closedTensor.tensor L M)
        (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f)
        (closedSplitBilinear L M
          (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g)
          (FoamCat.Reduced.homIncl Diagram.vacuum M q₃ h)) := by
  change FoamCat.Reduced.homCompL Diagram.vacuum
      (closedTensor.tensor (closedTensor.tensor K L) M)
      (closedTensor.tensor K (closedTensor.tensor L M))
      ((FoamCat.Reduced.reduceHom _ _).f
        (FoamCat.homIncl _ _ 0 (FoamCat.matrixAtZero _ _ (closedTensorAssoc K L M).hom.f)))
      (closedSplitBilinear (closedTensor.tensor K L) M
        (closedSplitBilinear K L
          (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f)
          (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g))
        (FoamCat.Reduced.homIncl Diagram.vacuum M q₃ h)) = _
  rw [closedSplitBilinear_incl, closedSplitBilinear_incl, closedSplitBilinear_incl,
    closedSplitBilinear_incl, FoamCat.Reduced.reduceHom_incl, FoamCat.Reduced.homCompL_incl]
  refine reducedHomIncl_congr (by omega) _ _ fun u q' => ?_
  rcases u with ⟨⟩
  rcases q' with ⟨i, ⟨j, l⟩⟩
  classical
  change HEq
    (∑ p : (K.X.ι × L.X.ι) × M.X.ι,
      FoamCat₀.compQ ((q₁ + q₂) + q₃) 0
        (closedSplitQ (closedTensor.tensor K L) M (q₁ + q₂) q₃
          (closedSplitQ K L q₁ q₂ f g) h () p)
        ((FoamCat₀.reduce P k Empty).map
          (FoamCat.matrixAtZero _ _ (closedTensorAssoc K L M).hom.f p (i, (j, l)))))
    (closedSplitQ K (closedTensor.tensor L M) q₁ (q₂ + q₃) f
      (closedSplitQ L M q₂ q₃ g h) () (i, (j, l)))
  rw [Finset.sum_eq_single ((i, j), l)]
  · obtain ⟨fi, hfi⟩ := FoamCat₀.map_surjective (f () i)
    obtain ⟨gj, hgj⟩ := FoamCat₀.map_surjective (g () j)
    obtain ⟨hl, hhl⟩ := FoamCat₀.map_surjective (h () l)
    have hL :
        closedSplitQ (closedTensor.tensor K L) M (q₁ + q₂) q₃
            (closedSplitQ K L q₁ q₂ f g) h () ((i, j), l) =
          (FoamCat₀.reduce P k Empty).map
            (vacuumTensorIso.hom ≫
              closedTensorQ (q₁ + q₂) q₃
                (vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ fi gj) hl) := by
      change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
        closedTensor₀Q _ _ _ _ (q₁ + q₂) q₃
          ((FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
            closedTensor₀Q _ _ _ _ q₁ q₂ (f () i) (g () j))
          (h () l) = _
      rw [← hfi, ← hgj, ← hhl, closedTensor₀Q_reduce, ← CategoryTheory.Functor.map_comp,
        closedTensor₀Q_reduce, ← CategoryTheory.Functor.map_comp]
    have hR :
        closedSplitQ K (closedTensor.tensor L M) q₁ (q₂ + q₃) f
            (closedSplitQ L M q₂ q₃ g h) () (i, (j, l)) =
          (FoamCat₀.reduce P k Empty).map
            (vacuumTensorIso.hom ≫
              closedTensorQ q₁ (q₂ + q₃) fi
                (vacuumTensorIso.hom ≫ closedTensorQ q₂ q₃ gj hl)) := by
      change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
        closedTensor₀Q _ _ _ _ q₁ (q₂ + q₃) (f () i)
          ((FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
            closedTensor₀Q _ _ _ _ q₂ q₃ (g () j) (h () l)) = _
      rw [← hfi, ← hgj, ← hhl, closedTensor₀Q_reduce, ← CategoryTheory.Functor.map_comp,
        closedTensor₀Q_reduce, ← CategoryTheory.Functor.map_comp]
    rw [hL, hR, FoamCat₀.compQ_reduce]
    refine reduce_hom_heq (by omega) _ _ (Matrix.ext fun σ τ => ?_)
    change ((vacuumTensorIso.hom ≫
        closedTensorQ (q₁ + q₂) q₃
          (vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ fi gj) hl).val ⬝
        ((closedTensorAssoc K L M).hom.f ((i, j), l) (i, (j, l))).val) σ τ =
      (vacuumTensorIso.hom ≫
        closedTensorQ q₁ (q₂ + q₃) fi
          (vacuumTensorIso.hom ≫ closedTensorQ q₂ q₃ gj hl)).val σ τ
    simp only [closedTensorAssoc, and_self, dite_true, eqToHom_refl, Category.comp_id]
    change ((vacuumTensorIso.hom ≫
        closedTensorQ (q₁ + q₂) q₃
          (vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ fi gj) hl).val ⬝
        (((closedTensor.obj (K.X.X i) (L.X.X j)).web.tensor (M.X.X l).web).reindex
          emptyEmbed).relabelMat (Equiv.sumAssoc (K.X.X i).E (L.X.X j).E (M.X.X l).E)) σ τ = _
    rw [Web.mul_relabelMat_apply, vacuumTensor_closedTensorQ_val, vacuumTensor_closedTensorQ_val,
      vacuumTensor_closedTensorQ_val, vacuumTensor_closedTensorQ_val]
    change fi.val σ (τ ∘ Sum.inl) * gj.val σ ((τ ∘ Sum.inr) ∘ Sum.inl) *
        hl.val σ ((τ ∘ Sum.inr) ∘ Sum.inr) *
        Web.chi ((((closedTensor.obj (K.X.X i) (L.X.X j)).web.tensor (M.X.X l).web).reindex
          emptyEmbed).Adm (τ ∘ Equiv.sumAssoc (K.X.X i).E (L.X.X j).E (M.X.X l).E)) =
      fi.val σ (τ ∘ Sum.inl) *
        (gj.val σ ((τ ∘ Sum.inr) ∘ Sum.inl) * hl.val σ ((τ ∘ Sum.inr) ∘ Sum.inr))
    by_cases h0 : fi.val σ (τ ∘ Sum.inl) * gj.val σ ((τ ∘ Sum.inr) ∘ Sum.inl) *
        hl.val σ ((τ ∘ Sum.inr) ∘ Sum.inr) = 0
    · rw [h0, zero_mul, ← mul_assoc, h0]
    · have hfg0 := left_ne_zero_of_mul h0
      have hf0 := left_ne_zero_of_mul hfg0
      have hg0 := right_ne_zero_of_mul hfg0
      have hh0 := right_ne_zero_of_mul h0
      have hA : (((closedTensor.obj (K.X.X i) (L.X.X j)).web.tensor (M.X.X l).web).reindex
          emptyEmbed).Adm (τ ∘ Equiv.sumAssoc (K.X.X i).E (L.X.X j).E (M.X.X l).E) := by
        rw [closedTensorWeb_adm, Web.tensor_adm]
        refine ⟨?_, (hl.property.supported _ _ hh0).2.1⟩
        change (((K.X.X i).web.tensor (L.X.X j).web).reindex emptyEmbed).Adm
          ((τ ∘ Equiv.sumAssoc (K.X.X i).E (L.X.X j).E (M.X.X l).E) ∘ Sum.inl)
        rw [closedTensorWeb_adm, Web.tensor_adm]
        exact ⟨(fi.property.supported _ _ hf0).2.1, (gj.property.supported _ _ hg0).2.1⟩
      rw [Web.chi_pos hA, mul_one, mul_assoc]
  · intro p _ hp
    have hne : ¬(p.1.1 = i ∧ p.1.2 = j ∧ p.2 = l) := fun ⟨h1, h2, h3⟩ =>
      hp (Prod.ext (Prod.ext h1 h2) h3)
    have hz : FoamCat.matrixAtZero _ _ (closedTensorAssoc K L M).hom.f p (i, (j, l)) = 0 := by
      apply FoamCat.hom_ext
      change ((closedTensorAssoc K L M).hom.f p (i, (j, l))).val = 0
      simp [closedTensorAssoc, hne]
    rw [hz, (FoamCat₀.reduce P k Empty).map_zero]
    exact (FoamCat₀.compQL _ _ _ ((q₁ + q₂) + q₃) 0 _).map_zero
  · simp

/-- Chain-level associator compatibility for `closedSplitChain`. -/
theorem closedSplitChain_assoc (K L M : Cx (FoamCat P k Empty))
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum K).V)
    (y : (FoamCat.Reduced.homComplex Diagram.vacuum L).V)
    (z : (FoamCat.Reduced.homComplex Diagram.vacuum M).V) :
    FoamCat.Reduced.homCompL Diagram.vacuum
        (closedTensor.tensor (closedTensor.tensor K L) M)
        (closedTensor.tensor K (closedTensor.tensor L M))
        (FoamCat.Reduced.reducedMatrix _ _ (closedTensorAssoc K L M).hom.f)
        ((closedSplitChain (closedTensor.tensor K L) M).f
          ((closedSplitChain K L).f (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      (closedSplitChain K (closedTensor.tensor L M)).f
        (x ⊗ₜ[k] (closedSplitChain L M).f (y ⊗ₜ[k] z)) := by
  let act := FoamCat.Reduced.homCompL Diagram.vacuum
    (closedTensor.tensor (closedTensor.tensor K L) M)
    (closedTensor.tensor K (closedTensor.tensor L M))
    (FoamCat.Reduced.reducedMatrix _ _ (closedTensorAssoc K L M).hom.f)
  have h1 : ∀ (q₁ q₂ : ℤ)
      (f : (FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).V)
      (g : (FoamCat.Reduced.homComplexQ Diagram.vacuum L q₂).V),
      act.comp (closedSplitBilinear (closedTensor.tensor K L) M
          (closedSplitBilinear K L
            (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f)
            (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g))) =
        (closedSplitBilinear K (closedTensor.tensor L M)
          (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f)).comp
          (closedSplitBilinear L M (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g)) :=
    fun q₁ q₂ f g => GComplex.sum_ext fun q₃ h =>
      closedSplitChain_assoc_incl K L M q₁ q₂ q₃ f g h
  have h2 : ∀ (q₁ : ℤ) (f : (FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).V)
      (w : (FoamCat.Reduced.homComplex Diagram.vacuum M).V),
      (act.comp ((closedSplitBilinear (closedTensor.tensor K L) M).flip w)).comp
          (closedSplitBilinear K L (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f)) =
        (closedSplitBilinear K (closedTensor.tensor L M)
          (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f)).comp
          ((closedSplitBilinear L M).flip w) :=
    fun q₁ f w => GComplex.sum_ext fun q₂ g => LinearMap.congr_fun (h1 q₁ q₂ f g) w
  have h3 : ∀ (u : (FoamCat.Reduced.homComplex Diagram.vacuum L).V)
      (w : (FoamCat.Reduced.homComplex Diagram.vacuum M).V),
      (act.comp ((closedSplitBilinear (closedTensor.tensor K L) M).flip w)).comp
          ((closedSplitBilinear K L).flip u) =
        (closedSplitBilinear K (closedTensor.tensor L M)).flip
          (closedSplitBilinear L M u w) :=
    fun u w => GComplex.sum_ext fun q₁ f => LinearMap.congr_fun (h2 q₁ f w) u
  exact LinearMap.congr_fun (h3 y z) x

end ChainCoherence

section HomologyCoherenceField

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [Field k] [Algebra k R] {P : Pigments R}

/-- Left unitor compatibility for `closedSplitKunneth` (no sign). -/
theorem closedSplitKunneth_leftUnitor (hT : Transcendental k P.teeVal)
    (K : Cx (FoamCat P k Empty))
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorLeftUnitor K).hom
        (closedSplitKunneth hT Diagram.vacuum K
          (FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum) ⊗ₜ[k] x)) = x := by
  obtain ⟨a, ha, rfl⟩ := (FoamCat.Reduced.homComplex Diagram.vacuum K).exists_cls x
  rw [closedSplitKunneth, GComplex.Hom.splitKunneth_tmul, FoamCat.Reduced.chainClass,
    GComplex.Hom.mapH₂_cls, FoamCat.Reduced.mapFrom, FoamCat.Reduced.chainClass,
    GComplex.Hom.mapH₂_cls]
  exact GComplex.cls_congr _ _ _ (by
    change TensorProduct.lift (FoamCat.Reduced.homCompL _ _ _) (_ ⊗ₜ[k] _) = a
    rw [TensorProduct.lift.tmul]
    exact closedSplitChain_leftUnitor K a)

/-- Left unitor compatibility with `vacuumUnitEquiv`: `c ⊗ₜ x ↦ c • x`. -/
theorem closedSplitKunneth_leftUnitor_unit (hT : Transcendental k P.teeVal)
    (K : Cx (FoamCat P k Empty)) (c : k)
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorLeftUnitor K).hom
        (closedSplitKunneth hT Diagram.vacuum K (vacuumUnitEquiv hT c ⊗ₜ[k] x)) = c • x := by
  have hc : vacuumUnitEquiv hT c = c • FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum) := by
    rw [← vacuumUnitEquiv_one hT, ← map_smul, smul_eq_mul, mul_one]
  rw [hc, TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, map_smul,
    closedSplitKunneth_leftUnitor]

/-- Right unitor compatibility for `closedSplitKunneth` (no sign). -/
theorem closedSplitKunneth_rightUnitor (hT : Transcendental k P.teeVal)
    (K : Cx (FoamCat P k Empty))
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorRightUnitor K).hom
        (closedSplitKunneth hT K Diagram.vacuum
          (x ⊗ₜ[k] FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum))) = x := by
  obtain ⟨a, ha, rfl⟩ := (FoamCat.Reduced.homComplex Diagram.vacuum K).exists_cls x
  rw [closedSplitKunneth, GComplex.Hom.splitKunneth_tmul, FoamCat.Reduced.chainClass,
    GComplex.Hom.mapH₂_cls, FoamCat.Reduced.mapFrom, FoamCat.Reduced.chainClass,
    GComplex.Hom.mapH₂_cls]
  exact GComplex.cls_congr _ _ _ (by
    change TensorProduct.lift (FoamCat.Reduced.homCompL _ _ _) (_ ⊗ₜ[k] _) = a
    rw [TensorProduct.lift.tmul]
    exact closedSplitChain_rightUnitor K a)

/-- Right unitor compatibility with `vacuumUnitEquiv`: `x ⊗ₜ c ↦ c • x`. -/
theorem closedSplitKunneth_rightUnitor_unit (hT : Transcendental k P.teeVal)
    (K : Cx (FoamCat P k Empty)) (c : k)
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorRightUnitor K).hom
        (closedSplitKunneth hT K Diagram.vacuum (x ⊗ₜ[k] vacuumUnitEquiv hT c)) = c • x := by
  have hc : vacuumUnitEquiv hT c = c • FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum) := by
    rw [← vacuumUnitEquiv_one hT, ← map_smul, smul_eq_mul, mul_one]
  rw [hc, TensorProduct.tmul_smul, map_smul, map_smul, closedSplitKunneth_rightUnitor]

/-- Strict associativity compatibility for `closedSplitKunneth` (no sign). -/
theorem closedSplitKunneth_assoc (hT : Transcendental k P.teeVal)
    (K L M : Cx (FoamCat P k Empty))
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H)
    (y : (FoamCat.Reduced.homComplex Diagram.vacuum L).H)
    (z : (FoamCat.Reduced.homComplex Diagram.vacuum M).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorAssoc K L M).hom
        (closedSplitKunneth hT (closedTensor.tensor K L) M
          (closedSplitKunneth hT K L (x ⊗ₜ[k] y) ⊗ₜ[k] z)) =
      closedSplitKunneth hT K (closedTensor.tensor L M)
        (x ⊗ₜ[k] closedSplitKunneth hT L M (y ⊗ₜ[k] z)) := by
  obtain ⟨a, ha, rfl⟩ := (FoamCat.Reduced.homComplex Diagram.vacuum K).exists_cls x
  obtain ⟨b, hb, rfl⟩ := (FoamCat.Reduced.homComplex Diagram.vacuum L).exists_cls y
  obtain ⟨c, hc, rfl⟩ := (FoamCat.Reduced.homComplex Diagram.vacuum M).exists_cls z
  rw [closedSplitKunneth, closedSplitKunneth, closedSplitKunneth, closedSplitKunneth,
    GComplex.Hom.splitKunneth_tmul, GComplex.Hom.splitKunneth_tmul,
    GComplex.Hom.splitKunneth_tmul, GComplex.Hom.splitKunneth_tmul,
    GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH₂_cls,
    GComplex.Hom.mapH₂_cls, FoamCat.Reduced.mapFrom, FoamCat.Reduced.chainClass,
    GComplex.Hom.mapH₂_cls]
  exact GComplex.cls_congr _ _ _ (by
    change TensorProduct.lift (FoamCat.Reduced.homCompL _ _ _) (_ ⊗ₜ[k] _) = _
    rw [TensorProduct.lift.tmul]
    exact closedSplitChain_assoc K L M a b c)

/-- Inverse associator compatibility for `closedSplitKunneth` (no sign). -/
theorem closedSplitKunneth_assoc_inv (hT : Transcendental k P.teeVal)
    (K L M : Cx (FoamCat P k Empty))
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H)
    (y : (FoamCat.Reduced.homComplex Diagram.vacuum L).H)
    (z : (FoamCat.Reduced.homComplex Diagram.vacuum M).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorAssoc K L M).inv
        (closedSplitKunneth hT K (closedTensor.tensor L M)
          (x ⊗ₜ[k] closedSplitKunneth hT L M (y ⊗ₜ[k] z))) =
      closedSplitKunneth hT (closedTensor.tensor K L) M
        (closedSplitKunneth hT K L (x ⊗ₜ[k] y) ⊗ₜ[k] z) := by
  rw [← closedSplitKunneth_assoc hT K L M x y z, ← LinearMap.comp_apply,
    ← FoamCat.Reduced.mapFrom_comp, (closedTensorAssoc K L M).hom_inv_id,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]

/-- For `Fin 1`, `closedSplitKunnethN` intertwines `closedTensorRightUnitor (K 0)` with
`PiTensorProduct.subsingletonEquiv 0` (MWW Definition 5.1 radial compatibility). -/
theorem closedSplitKunnethN_one (hT : Transcendental k P.teeVal)
    (K : Fin 1 → Cx (FoamCat P k Empty)) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorRightUnitor (K 0)).hom ∘ₗ
        (closedSplitKunnethN hT K).toLinearMap =
      (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  change FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorRightUnitor (K 0)).hom
      (closedSplitKunnethN hT K (PiTensorProduct.tprod k x)) =
    PiTensorProduct.subsingletonEquiv (0 : Fin 1) (PiTensorProduct.tprod k x)
  rw [closedSplitKunnethN_succ_tprod, closedSplitKunnethN_zero_tprod,
    PiTensorProduct.subsingletonEquiv_apply_tprod]
  exact closedSplitKunneth_rightUnitor hT (K 0) (x 0)

/-- Koszul swap sign on `homologicalPiece` (extending `closedSplitKunneth_koszul` from single
bidegrees `Hdeg h q` to full homological pieces `⨆ q, Hdeg h q`, F l.203–207, 1283). -/
theorem closedSplitKunneth_koszul_homologicalPiece (hT : Transcendental k P.teeVal)
    (K L : Cx (FoamCat P k Empty)) {h₁ h₂ : ℤ}
    {x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H}
    {y : (FoamCat.Reduced.homComplex Diagram.vacuum L).H}
    (hx : x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum K).homologicalPiece h₁)
    (hy : y ∈ (FoamCat.Reduced.homComplex Diagram.vacuum L).homologicalPiece h₂) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorSwap K L)
        (closedSplitKunneth hT K L (x ⊗ₜ[k] y)) =
      ((Int.negOnePow (h₁ * h₂) : ℤ) : k) • closedSplitKunneth hT L K (y ⊗ₜ[k] x) := by
  let lhs (v : (FoamCat.Reduced.homComplex Diagram.vacuum L).H) :
      (FoamCat.Reduced.homComplex Diagram.vacuum K).H →ₗ[k]
        (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor L K)).H :=
    (FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorSwap K L)).comp
      ((closedSplitKunneth hT K L).toLinearMap.comp ((TensorProduct.mk k _ _).flip v))
  let rhs (v : (FoamCat.Reduced.homComplex Diagram.vacuum L).H) :
      (FoamCat.Reduced.homComplex Diagram.vacuum K).H →ₗ[k]
        (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor L K)).H :=
    ((Int.negOnePow (h₁ * h₂) : ℤ) : k) •
      ((closedSplitKunneth hT L K).toLinearMap.comp (TensorProduct.mk k _ _ v))
  change lhs y x = rhs y x
  refine (iSup_le fun q₁ _ ha => ?_ :
    (FoamCat.Reduced.homComplex Diagram.vacuum K).homologicalPiece h₁ ≤
      LinearMap.eqLocus (lhs y) (rhs y)) hx
  let lhs₂ (a : (FoamCat.Reduced.homComplex Diagram.vacuum K).H) :
      (FoamCat.Reduced.homComplex Diagram.vacuum L).H →ₗ[k]
        (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor L K)).H :=
    (FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorSwap K L)).comp
      ((closedSplitKunneth hT K L).toLinearMap.comp (TensorProduct.mk k _ _ a))
  let rhs₂ (a : (FoamCat.Reduced.homComplex Diagram.vacuum K).H) :
      (FoamCat.Reduced.homComplex Diagram.vacuum L).H →ₗ[k]
        (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor L K)).H :=
    ((Int.negOnePow (h₁ * h₂) : ℤ) : k) •
      ((closedSplitKunneth hT L K).toLinearMap.comp ((TensorProduct.mk k _ _).flip a))
  change lhs₂ _ y = rhs₂ _ y
  refine (iSup_le fun q₂ _ hb => ?_ :
    (FoamCat.Reduced.homComplex Diagram.vacuum L).homologicalPiece h₂ ≤
      LinearMap.eqLocus (lhs₂ _) (rhs₂ _)) hy
  change FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorSwap K L)
      (closedSplitKunneth hT K L (_ ⊗ₜ[k] _)) =
    ((Int.negOnePow (h₁ * h₂) : ℤ) : k) • closedSplitKunneth hT L K (_ ⊗ₜ[k] _)
  rw [closedSplitKunneth_koszul hT K L ha hb, Int.cast_smul_eq_zsmul]

end HomologyCoherenceField

/-! ### Part 3: Block append and full `S_n` Koszul permutation coherence -/

section AppendAndPerm

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Casting the arity of a tuple of complexes preserves `disjointUnion` strictly. -/
theorem disjointUnion_cast {a b : ℕ} (h : a = b)
    (K : Fin a → Cx (FoamCat P k Empty)) (L : Fin b → Cx (FoamCat P k Empty))
    (hKL : ∀ i : Fin a, K i = L (Fin.cast h i)) :
    disjointUnion K = disjointUnion L := by
  subst h
  congr 1
  funext i
  exact hKL i

/-- Dependent `Fin` cons reducing definitionally on `0` and `j.succ`. -/
def finConsDep {n : ℕ} {α : Fin (n + 1) → Type*} (x : α 0) (f : ∀ i : Fin n, α i.succ) :
    ∀ i : Fin (n + 1), α i
  | ⟨0, _⟩ => x
  | ⟨r + 1, hr⟩ => f ⟨r, Nat.lt_of_succ_lt_succ hr⟩

/-- Evaluation of `finConsDep` on a successor index. -/
theorem finConsDep_succ {n : ℕ} {α : Fin (n + 1) → Type*} (x : α 0) (f : ∀ i : Fin n, α i.succ)
    (q : Fin n) : finConsDep x f q.succ = f q := by
  rcases q with ⟨r, hr⟩
  rfl

theorem finConsDep_succ_heq {n : ℕ} {α : Type*} (M : α → Type*)
    {a0 : α} {f : Fin n → α} (x0 : M a0) (xf : ∀ i : Fin n, M (f i)) (j : Fin n) :
    HEq (finConsDep (α := fun p => M (Fin.cons (α := fun _ => α) a0 f p)) x0 xf j.succ) (xf j) :=
  heq_of_eq (finConsDep_succ (α := fun p => M (Fin.cons (α := fun _ => α) a0 f p)) x0 xf j)

/-- Dependent append of pure-tensor tuples along `Fin.append`. -/
def finAppendDep {m n : ℕ} {α : Type*} (M : α → Type*)
    {K : Fin m → α} {L : Fin n → α}
    (x : ∀ i : Fin m, M (K i)) (y : ∀ j : Fin n, M (L j)) :
    ∀ p : Fin (m + n), M (Fin.append K L p) :=
  Fin.addCases (m := m) (n := n)
    (motive := fun p => M (Fin.append K L p))
    (fun i => cast (by rw [Fin.append_left]) (x i))
    (fun j => cast (by rw [Fin.append_right]) (y j))

theorem finAppendDep_left_heq {m n : ℕ} {α : Type*} (M : α → Type*)
    {K : Fin m → α} {L : Fin n → α}
    (x : ∀ i : Fin m, M (K i)) (y : ∀ j : Fin n, M (L j)) (i : Fin m) :
    HEq (finAppendDep M x y (Fin.castAdd n i)) (x i) := by
  unfold finAppendDep
  rw [Fin.addCases_left]
  exact cast_heq _ _

theorem finAppendDep_right_heq {m n : ℕ} {α : Type*} (M : α → Type*)
    {K : Fin m → α} {L : Fin n → α}
    (x : ∀ i : Fin m, M (K i)) (y : ∀ j : Fin n, M (L j)) (j : Fin n) :
    HEq (finAppendDep M x y (Fin.natAdd m j)) (y j) := by
  unfold finAppendDep
  rw [Fin.addCases_right]
  exact cast_heq _ _

/-- Object equality for the left-hand side of appending an empty tuple on the left. -/
theorem disjointUnionAppend_lhs_zero_eq {n : ℕ}
    (K : Fin 0 → Cx (FoamCat P k Empty)) (L : Fin n → Cx (FoamCat P k Empty)) :
    closedTensor.tensor (disjointUnion K) (disjointUnion L) =
      closedTensor.tensor Diagram.vacuum (disjointUnion L) := rfl

/-- Object equality for appending an empty tuple on the left. -/
theorem disjointUnionAppend_zero_eq {n : ℕ}
    (K : Fin 0 → Cx (FoamCat P k Empty)) (L : Fin n → Cx (FoamCat P k Empty)) :
    disjointUnion L = disjointUnion (Fin.append K L) :=
  disjointUnion_cast (zero_add n).symm L (Fin.append K L) fun j => by
    have h : Fin.cast (zero_add n).symm j = Fin.natAdd 0 j := Fin.ext (by simp)
    rw [h, Fin.append_right]

/-- Object equality for the left-hand side of the successor step of `disjointUnionAppendIso`. -/
theorem disjointUnionAppend_lhs_succ_eq {m n : ℕ}
    (K : Fin (m + 1) → Cx (FoamCat P k Empty)) (L : Fin n → Cx (FoamCat P k Empty)) :
    closedTensor.tensor (disjointUnion K) (disjointUnion L) =
      closedTensor.tensor
        (closedTensor.tensor (K 0) (disjointUnion (fun i => K i.succ))) (disjointUnion L) := rfl

/-- Object equality for the successor step of `disjointUnionAppendIso`. -/
theorem disjointUnionAppend_succ_eq {m n : ℕ}
    (K : Fin (m + 1) → Cx (FoamCat P k Empty)) (L : Fin n → Cx (FoamCat P k Empty)) :
    closedTensor.tensor (K 0) (disjointUnion (Fin.append (fun i => K i.succ) L)) =
      disjointUnion (Fin.append K L) := by
  change disjointUnion (Fin.cons (K 0) (Fin.append (fun i => K i.succ) L)) =
    disjointUnion (Fin.append K L)
  exact disjointUnion_cast (Nat.succ_add m n).symm
    (Fin.cons (K 0) (Fin.append (fun i => K i.succ) L))
    (Fin.append K L) fun i => by
      cases i using Fin.cases with
      | zero =>
        have h : Fin.cast (Nat.succ_add m n).symm (0 : Fin ((m + n) + 1)) =
            Fin.castAdd n (0 : Fin (m + 1)) := Fin.ext rfl
        rw [Fin.cons_zero, h, Fin.append_left]
      | succ j =>
        rw [Fin.cons_succ]
        refine Fin.addCases (m := m) (n := n) (fun a => ?_) (fun b => ?_) j
        · have h : Fin.cast (Nat.succ_add m n).symm (Fin.castAdd n a).succ =
              Fin.castAdd n a.succ := Fin.ext rfl
          rw [Fin.append_left, h, Fin.append_left]
        · have h : Fin.cast (Nat.succ_add m n).symm (Fin.natAdd m b).succ =
              Fin.natAdd (m + 1) b := Fin.ext (by simp; omega)
          rw [Fin.append_right, h, Fin.append_right]

/-- Canonical chain isomorphism `disjointUnion K ⊔ disjointUnion L ≅ disjointUnion (Fin.append K L)`
defined by recursion on `m`. -/
def disjointUnionAppendIso : ∀ {m n : ℕ}
    (K : Fin m → Cx (FoamCat P k Empty)) (L : Fin n → Cx (FoamCat P k Empty)),
    closedTensor.tensor (disjointUnion K) (disjointUnion L) ≅ disjointUnion (Fin.append K L)
  | 0, _, K, L =>
    (eqToIso (disjointUnionAppend_lhs_zero_eq K L)).trans
      ((closedTensorLeftUnitor (disjointUnion L)).trans
        (eqToIso (disjointUnionAppend_zero_eq K L)))
  | _ + 1, _, K, L =>
    (eqToIso (disjointUnionAppend_lhs_succ_eq K L)).trans
      ((closedTensorAssoc (K 0) (disjointUnion (fun i => K i.succ)) (disjointUnion L)).trans
        ((closedTensorIso (Iso.refl (K 0))
            (disjointUnionAppendIso (fun i => K i.succ) L)).trans
          (eqToIso (disjointUnionAppend_succ_eq K L))))

/-- Predecessor above `p : Fin (n + 1)` on any `y ≠ p`. -/
def finSkipInv {n : ℕ} (p y : Fin (n + 1)) (hy : y ≠ p) : Fin n :=
  if h : y < p then
    ⟨y.val, by have := p.isLt; have : y.val < p.val := h; omega⟩
  else
    ⟨y.val - 1, by
      have hy' := y.isLt
      have hgt : p.val < y.val := by
        have hne : y.val ≠ p.val := fun he => hy (Fin.ext he)
        have hle : p.val ≤ y.val := Nat.not_lt.mp h
        omega
      omega⟩

theorem succAbove_finSkipInv {n : ℕ} (p y : Fin (n + 1)) (hy : y ≠ p) :
    p.succAbove (finSkipInv p y hy) = y := by
  unfold finSkipInv Fin.succAbove
  by_cases h : y < p
  · rw [dite_eq_left h]
    have hy' : y.val < n := by have := p.isLt; have : y.val < p.val := h; omega
    have hlt : (⟨y.val, hy'⟩ : Fin n).castSucc < p := h
    rw [ite_eq_left hlt]
    exact Fin.ext rfl
  · rw [dite_eq_right h]
    have hne : y.val ≠ p.val := fun he => hy (Fin.ext he)
    have hle : p.val ≤ y.val := Nat.not_lt.mp h
    have hgt : p.val < y.val := by omega
    have hy' : y.val - 1 < n := by have := y.isLt; omega
    have hnlt : ¬((⟨y.val - 1, hy'⟩ : Fin n).castSucc < p) := by
      change ¬(y.val - 1 < p.val)
      omega
    rw [ite_eq_right hnlt]
    exact Fin.ext (by simp; omega)

/-- Extract the residual permutation `e' : Perm (Fin n)` of `e : Perm (Fin (n + 1))`
fixing `e 0` via `Fin.succAbove`. -/
def permTail {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective
    (fun j : Fin n => finSkipInv (e 0) (e j.succ) (e.injective.ne (Fin.succ_ne_zero j)))
    (by
      have hsucc : ∀ j : Fin n,
          (e 0).succAbove (finSkipInv (e 0) (e j.succ) (e.injective.ne (Fin.succ_ne_zero j))) =
            e j.succ := fun j => succAbove_finSkipInv _ _ _
      refine ⟨fun a b hab => ?_, fun y => ?_⟩
      · dsimp only at hab
        have h1 : e a.succ = e b.succ := by rw [← hsucc a, ← hsucc b, hab]
        exact Fin.succ_injective _ (e.injective h1)
      · have hne : e.symm ((e 0).succAbove y) ≠ 0 := fun h0 => by
          have := congrArg e h0
          rw [e.apply_symm_apply] at this
          exact Fin.succAbove_ne (e 0) y this
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr hne
        refine ⟨j, ?_⟩
        apply Fin.succAbove_right_injective (p := e 0)
        rw [hsucc j, hj, e.apply_symm_apply])

theorem succAbove_permTail {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    (e 0).succAbove (permTail e j) = e j.succ :=
  succAbove_finSkipInv (e 0) (e j.succ) (e.injective.ne (Fin.succ_ne_zero j))

private theorem fin_succAbove_succ_zero {n : ℕ} (i : Fin (n + 1)) :
    i.succ.succAbove 0 = 0 := by
  unfold Fin.succAbove
  have h : (0 : Fin (n + 1)).castSucc < i.succ := Fin.succ_pos i
  rw [ite_eq_left h]
  rfl

private theorem fin_succAbove_succ_succ {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    i.succ.succAbove j.succ = (i.succAbove j).succ := by
  unfold Fin.succAbove
  by_cases h : j.castSucc < i
  · have h' : j.succ.castSucc < i.succ := by
      change j.val + 1 < i.val + 1
      have : j.val < i.val := h
      omega
    rw [ite_eq_left h, ite_eq_left h']
    exact Fin.ext rfl
  · have h' : ¬(j.succ.castSucc < i.succ) := by
      change ¬(j.val + 1 < i.val + 1)
      have : ¬(j.val < i.val) := h
      omega
    rw [ite_eq_right h, ite_eq_right h']

/-- Object equality for the singleton case of `disjointUnionPullIso`. -/
theorem disjointUnionPull_base_eq (K : Fin 1 → Cx (FoamCat P k Empty)) (i : Fin 1) :
    closedTensor.tensor (K i) (disjointUnion (fun j : Fin 0 => K (i.succAbove j))) =
      disjointUnion K := by
  have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  subst hi
  rfl

/-- Object equality for pulling slot `0` in `disjointUnionPullIso`. -/
theorem disjointUnionPull_zero_eq {n : ℕ} (K : Fin (n + 2) → Cx (FoamCat P k Empty)) :
    closedTensor.tensor (K 0)
        (disjointUnion (fun j : Fin (n + 1) => K ((0 : Fin (n + 2)).succAbove j))) =
      disjointUnion K :=
  congrArg (closedTensor.tensor (K 0))
    (congrArg disjointUnion (funext fun j => congrArg K (congrFun Fin.succAbove_zero j)))

/-- Object equality for the tail of a successor pull in `disjointUnionPullIso`. -/
theorem disjointUnionPull_tail_eq {n : ℕ} (K : Fin (n + 2) → Cx (FoamCat P k Empty))
    (i' : Fin (n + 1)) :
    disjointUnion (fun j : Fin (n + 1) => K (i'.succ.succAbove j)) =
      closedTensor.tensor (K 0) (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ)) := by
  change closedTensor.tensor (K (i'.succ.succAbove 0))
      (disjointUnion (fun j => K (i'.succ.succAbove j.succ))) =
    closedTensor.tensor (K 0) (disjointUnion (fun j => K (i'.succAbove j).succ))
  simp only [fin_succAbove_succ_zero, fin_succAbove_succ_succ]

/-- Pull slot `i : Fin (n + 1)` from the front into its proper position in `disjointUnion K`,
using only adjacent Koszul swaps and associators. -/
def disjointUnionPullIso : ∀ {n : ℕ} (K : Fin (n + 1) → Cx (FoamCat P k Empty))
    (i : Fin (n + 1)),
    closedTensor.tensor (K i) (disjointUnion (fun j : Fin n => K (i.succAbove j))) ≅
      disjointUnion K
  | 0, K, i => eqToIso (disjointUnionPull_base_eq K i)
  | _ + 1, K, ⟨0, _⟩ => eqToIso (disjointUnionPull_zero_eq K)
  | n + 1, K, ⟨m + 1, hm⟩ =>
    let i' : Fin (n + 1) := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
    (closedTensorIso (Iso.refl (K i'.succ)) (eqToIso (disjointUnionPull_tail_eq K i'))).trans
      ((closedTensorAssoc (K i'.succ) (K 0) _).symm.trans
        ((closedTensorIso (closedTensorSwapIso (K i'.succ) (K 0)) (Iso.refl _)).trans
          ((closedTensorAssoc (K 0) (K i'.succ) _).trans
            (closedTensorIso (Iso.refl (K 0))
              (disjointUnionPullIso (fun j => K j.succ) i')))))

/-- Equation lemma for `disjointUnionPullIso` at a successor index. -/
theorem disjointUnionPullIso_succ {n : ℕ} (K : Fin (n + 2) → Cx (FoamCat P k Empty))
    (i' : Fin (n + 1)) :
    disjointUnionPullIso K i'.succ =
      (closedTensorIso (Iso.refl (K i'.succ)) (eqToIso (disjointUnionPull_tail_eq K i'))).trans
        ((closedTensorAssoc (K i'.succ) (K 0) _).symm.trans
          ((closedTensorIso (closedTensorSwapIso (K i'.succ) (K 0)) (Iso.refl _)).trans
            ((closedTensorAssoc (K 0) (K i'.succ) _).trans
              (closedTensorIso (Iso.refl (K 0))
                (disjointUnionPullIso (fun j => K j.succ) i'))))) := rfl

/-- Permutation chain isomorphism `disjointUnion (K ∘ e) ≅ disjointUnion K` for
`e : Equiv.Perm (Fin n)`. -/
def disjointUnionEquivPermIso : ∀ {n : ℕ} (K : Fin n → Cx (FoamCat P k Empty))
    (e : Equiv.Perm (Fin n)),
    disjointUnion (K ∘ e) ≅ disjointUnion K
  | 0, _, _ => Iso.refl Diagram.vacuum
  | _ + 1, K, e =>
    have htail : (fun j => (K ∘ e) j.succ) = (fun j => K ((e 0).succAbove j)) ∘ permTail e :=
      funext fun j => congrArg K (succAbove_permTail e j).symm
    (closedTensorIso (Iso.refl (K (e 0)))
        ((eqToIso (congrArg disjointUnion htail)).trans
          (disjointUnionEquivPermIso (fun j => K ((e 0).succAbove j)) (permTail e)))).trans
      (disjointUnionPullIso K (e 0))

/-- Permutation chain isomorphism `disjointUnion (K ∘ e) ≅ disjointUnion K` for any
reindexing equivalence `e : Fin m ≃ Fin n`. -/
def disjointUnionPermIso {m n : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (e : Fin m ≃ Fin n) :
    disjointUnion (K ∘ e) ≅ disjointUnion K :=
  let hm : m = n := by simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
  let e' : Equiv.Perm (Fin n) := (finCongr hm).symm.trans e
  (eqToIso (disjointUnion_cast hm (K ∘ e) (K ∘ e') fun i => by
    simp [e', finCongr])).trans (disjointUnionEquivPermIso K e')

end AppendAndPerm

/-! ### Helper lemmas for `Lasagna.SignedInputs.signOfPositions` -/

section SignHelpers

open Lasagna.SignedInputs

/-- Product of `negOnePow` matches `if a % 2 = 1 ∧ b % 2 = 1 then -1 else 1`. -/
theorem negOnePow_mul_eq_ite (a b : ℤ) :
    Int.negOnePow (a * b) = if a % 2 = 1 ∧ b % 2 = 1 then -1 else 1 := by
  by_cases ha : a % 2 = 1
  · by_cases hb : b % 2 = 1
    · have ho : Odd (a * b) := (Int.odd_iff.mpr ha).mul (Int.odd_iff.mpr hb)
      simp [ha, hb, Int.negOnePow_odd _ ho]
    · have hbe : b % 2 = 0 := by omega
      have he : Even (a * b) := Int.even_mul.mpr (Or.inr (Int.even_iff.mpr hbe))
      simp [ha, hb, Int.negOnePow_even _ he]
  · have hae : a % 2 = 0 := by omega
    have he : Even (a * b) := Int.even_mul.mpr (Or.inl (Int.even_iff.mpr hae))
    simp [ha, Int.negOnePow_even _ he]

/-- `signOfPositions` is symmetric in its two position keys. -/
theorem signOfPositions_symm {B : Type*} [Fintype B] (h : B → ℤ) (a b : B → ℕ) :
    signOfPositions h a b = signOfPositions h b a := by
  refine Finset.prod_congr rfl fun p _ => p.ind fun x y => ?_
  simp only [pairSignOfPositions, Sym2.lift_mk]
  split_ifs <;> grind

/-- `signOfPositions` depends only on the strict orders induced by the two position keys. -/
theorem signOfPositions_congr_order {B : Type*} [Fintype B] (h : B → ℤ)
    {a a' b b' : B → ℕ}
    (ha : ∀ x y, a x < a y ↔ a' x < a' y)
    (hb : ∀ x y, b x < b y ↔ b' x < b' y) :
    signOfPositions h a b = signOfPositions h a' b' := by
  refine Finset.prod_congr rfl fun p _ => p.ind fun x y => ?_
  simp only [pairSignOfPositions, Sym2.lift_mk, ha, hb]

/-- Reindexing the underlying set preserves `signOfPositions`. -/
theorem signOfPositions_equiv {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (e : B₁ ≃ B₂) (h : B₂ → ℤ) (a b : B₂ → ℕ) :
    signOfPositions (h ∘ e) (a ∘ e) (b ∘ e) = signOfPositions h a b := by
  let eSym : Sym2 B₁ ≃ Sym2 B₂ :=
    { toFun := Sym2.map e
      invFun := Sym2.map e.symm
      left_inv := fun p => p.ind fun x y => by
        change s(e.symm (e x), e.symm (e y)) = s(x, y)
        simp
      right_inv := fun p => p.ind fun x y => by
        change s(e (e.symm x), e (e.symm y)) = s(x, y)
        simp }
  unfold signOfPositions
  refine Fintype.prod_equiv eSym _ _ fun p => p.ind fun x y => ?_
  change pairSignOfPositions (h ∘ e) (a ∘ e) (b ∘ e) s(x, y) =
    pairSignOfPositions h a b s(e x, e y)
  simp [pairSignOfPositions]

/-- Inductive factorization of `signOfPositions` for a permutation of `Fin (n + 1)`:
split off inversions involving `0` from inversions in the tail `permTail e`. -/
theorem signOfPositions_fin_succ {n : ℕ} (degree : Fin (n + 1) → ℤ)
    (e : Equiv.Perm (Fin (n + 1))) :
    signOfPositions degree Fin.val (Fin.val ∘ e) =
      (∏ j : Fin n, if e j.succ < e 0 then Int.negOnePow (degree 0 * degree j.succ) else 1) *
        signOfPositions (fun j => degree j.succ) Fin.val (Fin.val ∘ permTail e) := by
  classical
  unfold signOfPositions
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun p : Sym2 (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ p)]
  congr 1
  · have hdiag : pairSignOfPositions degree Fin.val (Fin.val ∘ e) s(0, 0) = 1 := by
      simp [pairSignOfPositions]
    have hmem0 : s((0 : Fin (n + 1)), 0) ∈
        Finset.univ.filter (fun p : Sym2 (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ p) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left 0 0⟩
    have hsplit :
        (∏ p ∈ Finset.univ.filter (fun p : Sym2 (Fin (n + 1)) => (0 : Fin (n + 1)) ∈ p),
            pairSignOfPositions degree Fin.val (Fin.val ∘ e) p) =
          ∏ p ∈ (Finset.univ.filter (fun p : Sym2 (Fin (n + 1)) =>
            (0 : Fin (n + 1)) ∈ p)).erase s(0, 0),
            pairSignOfPositions degree Fin.val (Fin.val ∘ e) p := by
      rw [← Finset.mul_prod_erase _ _ hmem0, hdiag, one_mul]
    rw [hsplit]
    refine (Finset.prod_bij (fun j : Fin n => fun _ => s((0 : Fin (n + 1)), j.succ))
      ?_ ?_ ?_ ?_).symm
    · intro j _
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, Sym2.mem_iff,
        true_or, and_true]
      intro heq
      have hmem : j.succ ∈ s((0 : Fin (n + 1)), 0) := heq ▸ (by simp)
      simp only [Sym2.mem_iff, or_self] at hmem
      exact Fin.succ_ne_zero j hmem
    · intro a _ b _ hab
      have hmem : a.succ ∈ s((0 : Fin (n + 1)), b.succ) := hab ▸ (by simp)
      simp only [Sym2.mem_iff] at hmem
      rcases hmem with h0 | hEq
      · exact (Fin.succ_ne_zero a h0).elim
      · exact Fin.succ_injective _ hEq
    · intro p hp
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨hne, h0p⟩
      obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp h0p
      have hy0 : y ≠ 0 := fun h => hne (by rw [h])
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hy0
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · intro j _
      simp only [pairSignOfPositions, Sym2.lift_mk, Function.comp_apply, Fin.val_zero,
        Fin.val_succ, Nat.zero_lt_succ, true_and, Nat.not_lt_zero, false_and, or_false]
      by_cases hlt : e j.succ < e 0
      · have hlt' : (e j.succ).val < (e 0).val := hlt
        rw [ite_eq_left hlt, negOnePow_mul_eq_ite]
        by_cases hd : degree 0 % 2 = 1 ∧ degree j.succ % 2 = 1
        · simp only [hd, hlt', and_true, ite_true]
        · have hne : ¬(degree 0 % 2 = 1 ∧ degree j.succ % 2 = 1 ∧
              (e j.succ).val < (e 0).val) := fun h => hd ⟨h.1, h.2.1⟩
          simp only [ite_eq_right hne, ite_eq_right hd]
      · have hlt' : ¬((e j.succ).val < (e 0).val) := hlt
        simp only [hlt, hlt', ite_false, and_false]
  · refine (Finset.prod_bij (fun q : Sym2 (Fin n) => fun _ => Sym2.map Fin.succ q)
      ?_ ?_ ?_ ?_).symm
    · intro q _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine q.ind fun a b => ?_
      change (0 : Fin (n + 1)) ∉ s(a.succ, b.succ)
      simp only [Sym2.mem_iff, not_or]
      exact ⟨(Fin.succ_ne_zero a).symm, (Fin.succ_ne_zero b).symm⟩
    · intro q₁ _ q₂ _ hq
      exact Sym2.map.injective (Fin.succ_injective n) hq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine p.ind (fun x y hxy => ?_) hp
      have hx : x ≠ 0 := fun h => hxy (by simp [h])
      have hy : y ≠ 0 := fun h => hxy (by simp [h])
      obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr hx
      obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr hy
      exact ⟨s(a, b), Finset.mem_univ _, rfl⟩
    · intro q _
      refine q.ind fun a b => ?_
      change pairSignOfPositions (fun j => degree j.succ) Fin.val (Fin.val ∘ permTail e) s(a, b) =
        pairSignOfPositions degree Fin.val (Fin.val ∘ e) s(a.succ, b.succ)
      simp only [pairSignOfPositions, Sym2.lift_mk, Function.comp_apply, Fin.val_succ,
        Nat.succ_lt_succ_iff]
      have hord : ∀ u v : Fin n, (e u.succ).val < (e v.succ).val ↔
          (permTail e u).val < (permTail e v).val := fun u v => by
        rw [← succAbove_permTail e u, ← succAbove_permTail e v]
        exact (Fin.strictMono_succAbove (e 0)).lt_iff_lt
      simp only [hord]

/-- Factorwise map on a `PiTensorProduct` using the exact `AddCommGroup` / `CommRing` instances
expected by `Lasagna.SignedInputs.transport`. -/
def piTensorMapHom {k B : Type} [CommRing k] {n : ℕ}
    (M N : B → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]
    (f : ∀ i, M i →ₗ[k] N i) (c : Fin n ≃ B) :
    (⨂[k] j : Fin n, M (c j)) →ₗ[k] (⨂[k] j : Fin n, N (c j)) :=
  PiTensorProduct.map fun j => f (c j)

end SignHelpers

/-! ### Homology theorems for block append and `S_n` Koszul permutations -/

section AppendAndPermField

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [Field k] [Algebra k R] {P : Pigments R}

/-- `closedSplitKunnethN` is compatible with arity casts (`eqToIso (disjointUnion_cast ...)`). -/
theorem closedSplitKunnethN_eqToIso (hT : Transcendental k P.teeVal)
    {a b : ℕ} (h : a = b)
    (K : Fin a → Cx (FoamCat P k Empty)) (L : Fin b → Cx (FoamCat P k Empty))
    (hKL : ∀ i : Fin a, K i = L (Fin.cast h i))
    (x : ∀ i : Fin a, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H)
    (y : ∀ j : Fin b, (FoamCat.Reduced.homComplex Diagram.vacuum (L j)).H)
    (hxy : ∀ i : Fin a, HEq (x i) (y (Fin.cast h i))) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso (disjointUnion_cast h K L hKL)).hom
        (closedSplitKunnethN hT K (PiTensorProduct.tprod k x)) =
      closedSplitKunnethN hT L (PiTensorProduct.tprod k y) := by
  subst h
  have hK : K = L := funext hKL
  subst hK
  have hx : x = y := funext fun i => eq_of_heq (hxy i)
  subst hx
  simp [FoamCat.Reduced.mapFrom_id]

/-- `FoamCat.Reduced.mapFrom` along an `eqToIso` acts by `HEq` transport. -/
theorem mapFrom_eqToIso_refl (A B : Cx (FoamCat P k Empty)) (h : A = B)
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum A).H)
    (y : (FoamCat.Reduced.homComplex Diagram.vacuum B).H) (hxy : HEq x y) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso h).hom x = y := by
  subst h
  have hxy' : x = y := eq_of_heq hxy
  subst hxy'
  simp [FoamCat.Reduced.mapFrom_id]

/-- `closedSplitKunnethN` is compatible with any object equality `disjointUnion K = disjointUnion L`
coming from an arity cast `h : a = b` and pointwise equalities `hKL`. -/
theorem closedSplitKunnethN_eqToIso_of_eq (hT : Transcendental k P.teeVal)
    {a b : ℕ} (h : a = b)
    (K : Fin a → Cx (FoamCat P k Empty)) (L : Fin b → Cx (FoamCat P k Empty))
    (hKL : ∀ i : Fin a, K i = L (Fin.cast h i))
    (heq : disjointUnion K = disjointUnion L)
    (x : ∀ i : Fin a, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H)
    (y : ∀ j : Fin b, (FoamCat.Reduced.homComplex Diagram.vacuum (L j)).H)
    (hxy : ∀ i : Fin a, HEq (x i) (y (Fin.cast h i))) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso heq).hom
        (closedSplitKunnethN hT K (PiTensorProduct.tprod k x)) =
      closedSplitKunnethN hT L (PiTensorProduct.tprod k y) := by
  subst h
  have hK : K = L := funext hKL
  subst hK
  have hx : x = y := funext fun i => eq_of_heq (hxy i)
  subst hx
  simp [FoamCat.Reduced.mapFrom_id]

private theorem mapFrom_iso_trans_apply {A B C : Cx (FoamCat P k Empty)}
    (e₁ : A ≅ B) (e₂ : B ≅ C) (v : (FoamCat.Reduced.homComplex Diagram.vacuum A).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (e₁.trans e₂).hom v =
      FoamCat.Reduced.mapFrom Diagram.vacuum e₂.hom
        (FoamCat.Reduced.mapFrom Diagram.vacuum e₁.hom v) := by
  simp only [Iso.trans_hom, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]

private theorem mapFrom_iso_trans3_apply {A B C D : Cx (FoamCat P k Empty)}
    (e₁ : A ≅ B) (e₂ : B ≅ C) (e₃ : C ≅ D)
    (v : (FoamCat.Reduced.homComplex Diagram.vacuum A).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (e₁.trans (e₂.trans e₃)).hom v =
      FoamCat.Reduced.mapFrom Diagram.vacuum e₃.hom
        (FoamCat.Reduced.mapFrom Diagram.vacuum e₂.hom
          (FoamCat.Reduced.mapFrom Diagram.vacuum e₁.hom v)) := by
  simp only [Iso.trans_hom, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]

private theorem mapFrom_iso_trans4_apply {A B C D E : Cx (FoamCat P k Empty)}
    (e₁ : A ≅ B) (e₂ : B ≅ C) (e₃ : C ≅ D) (e₄ : D ≅ E)
    (v : (FoamCat.Reduced.homComplex Diagram.vacuum A).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (e₁.trans (e₂.trans (e₃.trans e₄))).hom v =
      FoamCat.Reduced.mapFrom Diagram.vacuum e₄.hom
        (FoamCat.Reduced.mapFrom Diagram.vacuum e₃.hom
          (FoamCat.Reduced.mapFrom Diagram.vacuum e₂.hom
            (FoamCat.Reduced.mapFrom Diagram.vacuum e₁.hom v))) := by
  simp only [Iso.trans_hom, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]

private theorem mapFrom_iso_trans5_apply {A B C D E F : Cx (FoamCat P k Empty)}
    (e₁ : A ≅ B) (e₂ : B ≅ C) (e₃ : C ≅ D) (e₄ : D ≅ E) (e₅ : E ≅ F)
    (v : (FoamCat.Reduced.homComplex Diagram.vacuum A).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum
        (e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))).hom v =
      FoamCat.Reduced.mapFrom Diagram.vacuum e₅.hom
        (FoamCat.Reduced.mapFrom Diagram.vacuum e₄.hom
          (FoamCat.Reduced.mapFrom Diagram.vacuum e₃.hom
            (FoamCat.Reduced.mapFrom Diagram.vacuum e₂.hom
              (FoamCat.Reduced.mapFrom Diagram.vacuum e₁.hom v)))) := by
  simp only [Iso.trans_hom, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]

private theorem mapFrom_iso_symm_apply {A B : Cx (FoamCat P k Empty)} (e : A ≅ B)
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum A).H)
    (y : (FoamCat.Reduced.homComplex Diagram.vacuum B).H)
    (h : FoamCat.Reduced.mapFrom Diagram.vacuum e.hom x = y) :
    FoamCat.Reduced.mapFrom Diagram.vacuum e.symm.hom y = x := by
  rw [← h]
  have hcomp := LinearMap.congr_fun (FoamCat.Reduced.mapFrom_comp Diagram.vacuum e.hom e.inv) x
  rw [e.hom_inv_id, FoamCat.Reduced.mapFrom_id, LinearMap.id_apply, LinearMap.comp_apply] at hcomp
  exact hcomp.symm

/-- `closedSplitKunnethN` along the definitional unfolding
`closedTensor.tensor (C 0) (disjointUnion tail) = disjointUnion C`. -/
private theorem closedSplitKunnethN_eqToIso_cons_rfl (hT : Transcendental k P.teeVal)
    {n : ℕ} (C : Fin (n + 1) → Cx (FoamCat P k Empty))
    (c : ∀ j : Fin (n + 1), (FoamCat.Reduced.homComplex Diagram.vacuum (C j)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum
        (eqToIso (rfl : closedTensor.tensor (C 0) (disjointUnion (fun j => C j.succ)) =
          disjointUnion C)).hom
        (closedSplitKunneth hT (C 0) (disjointUnion (fun j => C j.succ))
          (c 0 ⊗ₜ[k] closedSplitKunnethN hT (fun j => C j.succ)
            (PiTensorProduct.tprod k (fun j => c j.succ)))) =
      closedSplitKunnethN hT C (PiTensorProduct.tprod k c) := by
  have h1 : FoamCat.Reduced.mapFrom Diagram.vacuum
      (eqToIso (rfl : closedTensor.tensor (C 0) (disjointUnion (fun j => C j.succ)) =
        disjointUnion C)).hom =
      LinearMap.id := FoamCat.Reduced.mapFrom_id _ _
  rw [h1, LinearMap.id_apply, closedSplitKunnethN_succ_tprod]

/-- Reverse of `closedSplitKunnethN_eqToIso_cons_rfl`. -/
private theorem closedSplitKunnethN_eqToIso_uncons_rfl (hT : Transcendental k P.teeVal)
    {n : ℕ} (C : Fin (n + 1) → Cx (FoamCat P k Empty))
    (huncons : disjointUnion C =
      closedTensor.tensor (C 0) (disjointUnion (fun j => C j.succ)))
    (c : ∀ j : Fin (n + 1), (FoamCat.Reduced.homComplex Diagram.vacuum (C j)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso huncons).hom
        (closedSplitKunnethN hT C (PiTensorProduct.tprod k c)) =
      closedSplitKunneth hT (C 0) (disjointUnion (fun j => C j.succ))
        (c 0 ⊗ₜ[k] closedSplitKunnethN hT (fun j => C j.succ)
          (PiTensorProduct.tprod k (fun j => c j.succ))) := by
  have hcons := closedSplitKunnethN_eqToIso_cons_rfl hT C c
  rw [← hcons]
  have hid : (eqToIso (rfl : closedTensor.tensor (C 0) (disjointUnion (fun j => C j.succ)) =
      disjointUnion C)).hom ≫ (eqToIso huncons).hom = 𝟙 _ := by simp; rfl
  have hcomp := LinearMap.congr_fun
    (FoamCat.Reduced.mapFrom_comp Diagram.vacuum
      (eqToIso (rfl : closedTensor.tensor (C 0) (disjointUnion (fun j => C j.succ)) =
        disjointUnion C)).hom (eqToIso huncons).hom)
    (closedSplitKunneth hT (C 0) (disjointUnion (fun j => C j.succ))
      (c 0 ⊗ₜ[k] closedSplitKunnethN hT (fun j => C j.succ)
        (PiTensorProduct.tprod k (fun j => c j.succ))))
  rw [hid, FoamCat.Reduced.mapFrom_id, LinearMap.id_apply, LinearMap.comp_apply] at hcomp
  exact hcomp.symm

/-- Compatibility of `closedSplitKunnethN` with an `eqToIso` whose domain is written directly as
`closedTensor.tensor A (disjointUnion B)`. -/
theorem closedSplitKunnethN_eqToIso_of_cons (hT : Transcendental k P.teeVal)
    {n : ℕ} (A : Cx (FoamCat P k Empty))
    (B : Fin n → Cx (FoamCat P k Empty)) (C : Fin (n + 1) → Cx (FoamCat P k Empty))
    (h0 : A = C 0) (ht : ∀ j : Fin n, B j = C j.succ)
    (heq : closedTensor.tensor A (disjointUnion B) = disjointUnion C)
    (a : (FoamCat.Reduced.homComplex Diagram.vacuum A).H)
    (b : ∀ j : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (B j)).H)
    (c : ∀ j : Fin (n + 1), (FoamCat.Reduced.homComplex Diagram.vacuum (C j)).H)
    (ha : HEq a (c 0)) (hb : ∀ j : Fin n, HEq (b j) (c j.succ)) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso heq).hom
        (closedSplitKunneth hT A (disjointUnion B)
          (a ⊗ₜ[k] closedSplitKunnethN hT B (PiTensorProduct.tprod k b))) =
      closedSplitKunnethN hT C (PiTensorProduct.tprod k c) := by
  have hB : B = fun j => C j.succ := funext ht
  have hBdu : disjointUnion B = disjointUnion (fun j => C j.succ) :=
    disjointUnion_cast rfl B (fun j => C j.succ) ht
  have hcomp : (eqToIso heq).hom =
      closedTensor.tensorMap (eqToIso h0).hom (eqToIso hBdu).hom ≫
        (eqToIso (rfl : closedTensor.tensor (C 0) (disjointUnion (fun j => C j.succ)) =
          disjointUnion C)).hom := by
    subst h0; subst hB; simp [closedTensor.tensorMap_id]
  rw [hcomp, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]
  have hnat := LinearMap.congr_fun
    (closedSplitKunneth_natural hT (eqToIso h0).hom (eqToIso hBdu).hom)
    (a ⊗ₜ[k] closedSplitKunnethN hT B (PiTensorProduct.tprod k b))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul] at hnat
  rw [hnat, mapFrom_eqToIso_refl A (C 0) h0 a (c 0) ha,
    closedSplitKunnethN_eqToIso hT rfl B (fun j => C j.succ) ht b (fun j => c j.succ) hb]
  exact closedSplitKunnethN_eqToIso_cons_rfl hT C c

/-- Reverse of `closedSplitKunnethN_eqToIso_of_cons`: splitting `disjointUnion C` into
`closedTensor.tensor A (disjointUnion B)` along an `eqToIso`. -/
theorem closedSplitKunnethN_eqToIso_to_cons (hT : Transcendental k P.teeVal)
    {n : ℕ} (C : Fin (n + 1) → Cx (FoamCat P k Empty))
    (A : Cx (FoamCat P k Empty)) (B : Fin n → Cx (FoamCat P k Empty))
    (h0 : C 0 = A) (ht : ∀ j : Fin n, C j.succ = B j)
    (heq : disjointUnion C = closedTensor.tensor A (disjointUnion B))
    (c : ∀ j : Fin (n + 1), (FoamCat.Reduced.homComplex Diagram.vacuum (C j)).H)
    (a : (FoamCat.Reduced.homComplex Diagram.vacuum A).H)
    (b : ∀ j : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (B j)).H)
    (ha : HEq (c 0) a) (hb : ∀ j : Fin n, HEq (c j.succ) (b j)) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso heq).hom
        (closedSplitKunnethN hT C (PiTensorProduct.tprod k c)) =
      closedSplitKunneth hT A (disjointUnion B)
        (a ⊗ₜ[k] closedSplitKunnethN hT B (PiTensorProduct.tprod k b)) := by
  have hB : (fun j => C j.succ) = B := funext ht
  have hBdu : disjointUnion (fun j => C j.succ) = disjointUnion B :=
    disjointUnion_cast rfl (fun j => C j.succ) B ht
  have huncons : disjointUnion C =
      closedTensor.tensor (C 0) (disjointUnion (fun j => C j.succ)) := rfl
  have hcomp : (eqToIso heq).hom =
      (eqToIso huncons).hom ≫
        closedTensor.tensorMap (eqToIso h0).hom (eqToIso hBdu).hom := by
    subst h0; subst hB; simp [closedTensor.tensorMap_id]
  rw [hcomp, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply,
    closedSplitKunnethN_eqToIso_uncons_rfl hT C huncons c]
  have hnat := LinearMap.congr_fun
    (closedSplitKunneth_natural hT (eqToIso h0).hom (eqToIso hBdu).hom)
    (c 0 ⊗ₜ[k] closedSplitKunnethN hT (fun j => C j.succ)
      (PiTensorProduct.tprod k (fun j => c j.succ)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul] at hnat
  rw [hnat, mapFrom_eqToIso_refl (C 0) A h0 (c 0) a ha,
    closedSplitKunnethN_eqToIso hT rfl (fun j => C j.succ) B ht (fun j => c j.succ) b hb]

/-- Left unitor compatibility for `closedSplitKunneth` with `disjointUnion` of an empty tuple. -/
private theorem closedSplitKunneth_leftUnitor_zero (hT : Transcendental k P.teeVal)
    (K : Fin 0 → Cx (FoamCat P k Empty)) (L : Cx (FoamCat P k Empty))
    (hlhs : closedTensor.tensor (disjointUnion K) L = closedTensor.tensor Diagram.vacuum L)
    (x : ∀ i : Fin 0, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H)
    (y : (FoamCat.Reduced.homComplex Diagram.vacuum L).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorLeftUnitor L).hom
        (FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso hlhs).hom
          (closedSplitKunneth hT (disjointUnion K) L
            (closedSplitKunnethN hT K (PiTensorProduct.tprod k x) ⊗ₜ[k] y))) = y := by
  have hK : disjointUnion K = Diagram.vacuum := rfl
  have hcomp : (eqToIso hlhs).hom =
      closedTensor.tensorMap (eqToIso hK).hom (𝟙 L) := by
    simp [closedTensor.tensorMap_id]
  rw [hcomp]
  have hnat := LinearMap.congr_fun
    (closedSplitKunneth_natural hT (eqToIso hK).hom (𝟙 L))
    (closedSplitKunnethN hT K (PiTensorProduct.tprod k x) ⊗ₜ[k] y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply] at hnat
  rw [hnat]
  have hz : FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso hK).hom
      (closedSplitKunnethN hT K (PiTensorProduct.tprod k x)) =
      FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum) := by
    rw [closedSplitKunnethN_zero_tprod]
    exact LinearMap.congr_fun (FoamCat.Reduced.mapFrom_id Diagram.vacuum Diagram.vacuum) _
  rw [hz]
  exact closedSplitKunneth_leftUnitor hT L y

private theorem closedSplitKunnethN_append_zero (hT : Transcendental k P.teeVal)
    {n : ℕ} (K : Fin 0 → Cx (FoamCat P k Empty)) (L : Fin n → Cx (FoamCat P k Empty))
    (x : ∀ i : Fin 0, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H)
    (y : ∀ j : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (L j)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionAppendIso K L).hom
        (closedSplitKunneth hT (disjointUnion K) (disjointUnion L)
          (closedSplitKunnethN hT K (PiTensorProduct.tprod k x) ⊗ₜ[k]
            closedSplitKunnethN hT L (PiTensorProduct.tprod k y))) =
      closedSplitKunnethN hT (Fin.append K L)
        (PiTensorProduct.tprod k
          (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y)) := by
  have hiso : disjointUnionAppendIso K L =
      (eqToIso (disjointUnionAppend_lhs_zero_eq K L)).trans
        ((closedTensorLeftUnitor (disjointUnion L)).trans
          (eqToIso (disjointUnionAppend_zero_eq K L))) := rfl
  rw [hiso, mapFrom_iso_trans3_apply,
    closedSplitKunneth_leftUnitor_zero hT K (disjointUnion L)
      (disjointUnionAppend_lhs_zero_eq K L) x]
  have haux :
      ∀ (L' : Fin (0 + n) → Cx (FoamCat P k Empty))
        (hL' : ∀ j : Fin n, L j = L' (Fin.cast (zero_add n).symm j))
        (heq : disjointUnion L = disjointUnion L')
        (z : ∀ j : Fin (0 + n), (FoamCat.Reduced.homComplex Diagram.vacuum (L' j)).H)
        (hz : ∀ j : Fin n, HEq (y j) (z (Fin.cast (zero_add n).symm j))),
        FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso heq).hom
            (closedSplitKunnethN hT L (PiTensorProduct.tprod k y)) =
          closedSplitKunnethN hT L' (PiTensorProduct.tprod k z) :=
    fun L' hL' heq z hz =>
      closedSplitKunnethN_eqToIso_of_eq hT (zero_add n).symm L L' hL' heq y z hz
  refine haux (Fin.append K L) ?_ (disjointUnionAppend_zero_eq K L)
    (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y) ?_
  · intro j
    have h : Fin.cast (zero_add n).symm j = Fin.natAdd 0 j := Fin.ext (by simp)
    rw [h, Fin.append_right]
  · intro j
    have h : Fin.cast (zero_add n).symm j = Fin.natAdd 0 j := Fin.ext (by simp)
    have hcongr : ∀ {a b : Fin (0 + n)}, a = b →
        HEq (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y a)
          (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y b) :=
      fun hab => by subst hab; exact HEq.rfl
    exact (finAppendDep_right_heq
      (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y j).symm.trans
      (hcongr h.symm)

private theorem closedSplitKunnethN_append_succ_tail (hT : Transcendental k P.teeVal)
    {m n : ℕ} (K : Fin (m + 1) → Cx (FoamCat P k Empty)) (L : Fin n → Cx (FoamCat P k Empty))
    (x : ∀ i : Fin (m + 1), (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H)
    (y : ∀ j : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (L j)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso (disjointUnionAppend_succ_eq K L)).hom
        (closedSplitKunneth hT (K 0) (disjointUnion (Fin.append (fun i => K i.succ) L))
          (x 0 ⊗ₜ[k] closedSplitKunnethN hT (Fin.append (fun i => K i.succ) L)
            (PiTensorProduct.tprod k
              (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
                (fun i => x i.succ) y)))) =
      closedSplitKunnethN hT (Fin.append K L)
        (PiTensorProduct.tprod k
          (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y)) := by
  let Kcons : Fin ((m + n) + 1) → Cx (FoamCat P k Empty) :=
    Fin.cons (K 0) (Fin.append (fun j => K j.succ) L)
  let z : ∀ i : Fin ((m + n) + 1),
      (FoamCat.Reduced.homComplex Diagram.vacuum (Kcons i)).H :=
    finConsDep (x 0)
      (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
        (fun i => x i.succ) y)
  have hcons_eq : closedTensor.tensor (K 0) (disjointUnion (Fin.append (fun i => K i.succ) L)) =
      disjointUnion Kcons := rfl
  have hcast_eq : disjointUnion Kcons = disjointUnion (Fin.append K L) :=
    disjointUnionAppend_succ_eq K L
  have hcomp4 : (eqToIso (disjointUnionAppend_succ_eq K L)).hom =
      (eqToIso hcons_eq).hom ≫ (eqToIso hcast_eq).hom := by simp
  rw [hcomp4, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]
  have hcons_act :
      FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso hcons_eq).hom
          (closedSplitKunneth hT (K 0) (disjointUnion (Fin.append (fun i => K i.succ) L))
            (x 0 ⊗ₜ[k] closedSplitKunnethN hT (Fin.append (fun i => K i.succ) L)
              (PiTensorProduct.tprod k
                (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
                  (fun i => x i.succ) y)))) =
        closedSplitKunnethN hT Kcons (PiTensorProduct.tprod k z) := by
    refine closedSplitKunnethN_eqToIso_of_cons hT (K 0) (Fin.append (fun i => K i.succ) L) Kcons
      rfl (fun _ => rfl) hcons_eq (x 0)
      (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
        (fun i => x i.succ) y) z HEq.rfl ?_
    intro j
    rcases j with ⟨q, hq⟩
    exact HEq.rfl
  refine (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso hcast_eq).hom)
    hcons_act).trans ?_
  have haux :
      ∀ (L' : Fin ((m + 1) + n) → Cx (FoamCat P k Empty))
        (hL' : ∀ i : Fin ((m + n) + 1), Kcons i = L' (Fin.cast (Nat.succ_add m n).symm i))
        (heq : disjointUnion Kcons = disjointUnion L')
        (w : ∀ i : Fin ((m + 1) + n), (FoamCat.Reduced.homComplex Diagram.vacuum (L' i)).H)
        (hw : ∀ i : Fin ((m + n) + 1), HEq (z i) (w (Fin.cast (Nat.succ_add m n).symm i))),
        FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso heq).hom
            (closedSplitKunnethN hT Kcons (PiTensorProduct.tprod k z)) =
          closedSplitKunnethN hT L' (PiTensorProduct.tprod k w) :=
    fun L' hL' heq w hw =>
      closedSplitKunnethN_eqToIso_of_eq hT (Nat.succ_add m n).symm Kcons L' hL' heq z w hw
  refine haux (Fin.append K L) ?_ hcast_eq
    (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y) ?_
  · intro i
    cases i using Fin.cases with
    | zero =>
      have h : Fin.cast (Nat.succ_add m n).symm (0 : Fin ((m + n) + 1)) =
          Fin.castAdd n (0 : Fin (m + 1)) := Fin.ext rfl
      rw [h, Fin.append_left]; rfl
    | succ j =>
      refine Fin.addCases (m := m) (n := n) (fun a => ?_) (fun b => ?_) j
      · have h : Fin.cast (Nat.succ_add m n).symm (Fin.castAdd n a).succ =
            Fin.castAdd n a.succ := Fin.ext rfl
        change Fin.append (fun i => K i.succ) L (Fin.castAdd n a) = _
        rw [Fin.append_left, h, Fin.append_left]
      · have h : Fin.cast (Nat.succ_add m n).symm (Fin.natAdd m b).succ =
            Fin.natAdd (m + 1) b := Fin.ext (by simp; omega)
        change Fin.append (fun i => K i.succ) L (Fin.natAdd m b) = _
        rw [Fin.append_right, h, Fin.append_right]
  · intro i
    have hcongr : ∀ {a b : Fin ((m + 1) + n)}, a = b →
        HEq (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y a)
          (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y b) :=
      fun hab => by subst hab; exact HEq.rfl
    cases i using Fin.cases with
    | zero =>
      have h : Fin.cast (Nat.succ_add m n).symm (0 : Fin ((m + n) + 1)) =
          Fin.castAdd n (0 : Fin (m + 1)) := Fin.ext rfl
      exact (finAppendDep_left_heq
        (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y 0).symm.trans
        (hcongr h.symm)
    | succ j =>
      refine (finConsDep_succ_heq
        (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) (x 0)
        (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
          (fun i => x i.succ) y) j).trans ?_
      refine Fin.addCases (m := m) (n := n) (fun a => ?_) (fun b => ?_) j
      · have h : Fin.cast (Nat.succ_add m n).symm (Fin.castAdd n a).succ =
            Fin.castAdd n a.succ := Fin.ext rfl
        exact ((finAppendDep_left_heq
          (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) (fun i => x i.succ) y a).trans
          (finAppendDep_left_heq
            (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y a.succ).symm).trans
          (hcongr h.symm)
      · have h : Fin.cast (Nat.succ_add m n).symm (Fin.natAdd m b).succ =
            Fin.natAdd (m + 1) b := Fin.ext (by simp; omega)
        exact ((finAppendDep_right_heq
          (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) (fun i => x i.succ) y b).trans
          (finAppendDep_right_heq
            (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y b).symm).trans
          (hcongr h.symm)

private theorem closedSplitKunnethN_append_succ (hT : Transcendental k P.teeVal)
    {m n : ℕ} (K : Fin (m + 1) → Cx (FoamCat P k Empty)) (L : Fin n → Cx (FoamCat P k Empty))
    (x : ∀ i : Fin (m + 1), (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H)
    (y : ∀ j : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (L j)).H)
    (ih :
      FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionAppendIso (fun i => K i.succ) L).hom
          (closedSplitKunneth hT (disjointUnion (fun i => K i.succ)) (disjointUnion L)
            (closedSplitKunnethN hT (fun i => K i.succ)
                (PiTensorProduct.tprod k (fun i => x i.succ))
              ⊗ₜ[k] closedSplitKunnethN hT L (PiTensorProduct.tprod k y))) =
        closedSplitKunnethN hT (Fin.append (fun i => K i.succ) L)
          (PiTensorProduct.tprod k
            (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
              (fun i => x i.succ) y))) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionAppendIso K L).hom
        (closedSplitKunneth hT (disjointUnion K) (disjointUnion L)
          (closedSplitKunnethN hT K (PiTensorProduct.tprod k x) ⊗ₜ[k]
            closedSplitKunnethN hT L (PiTensorProduct.tprod k y))) =
      closedSplitKunnethN hT (Fin.append K L)
        (PiTensorProduct.tprod k
          (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y)) := by
  have hiso : disjointUnionAppendIso K L =
      (eqToIso (disjointUnionAppend_lhs_succ_eq K L)).trans
        ((closedTensorAssoc (K 0) (disjointUnion (fun i => K i.succ)) (disjointUnion L)).trans
          ((closedTensorIso (Iso.refl (K 0))
              (disjointUnionAppendIso (fun i => K i.succ) L)).trans
            (eqToIso (disjointUnionAppend_succ_eq K L)))) := rfl
  rw [hiso, mapFrom_iso_trans4_apply]
  have huncons : disjointUnion K =
      closedTensor.tensor (K 0) (disjointUnion (fun i => K i.succ)) := rfl
  have hlhs_comp : (eqToIso (disjointUnionAppend_lhs_succ_eq K L)).hom =
      closedTensor.tensorMap (eqToIso huncons).hom (𝟙 (disjointUnion L)) := by
    simp [closedTensor.tensorMap_id]
  have hstep0 :
      FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso (disjointUnionAppend_lhs_succ_eq K L)).hom
          (closedSplitKunneth hT (disjointUnion K) (disjointUnion L)
            (closedSplitKunnethN hT K (PiTensorProduct.tprod k x) ⊗ₜ[k]
              closedSplitKunnethN hT L (PiTensorProduct.tprod k y))) =
        closedSplitKunneth hT
          (closedTensor.tensor (K 0) (disjointUnion (fun i => K i.succ))) (disjointUnion L)
          (closedSplitKunneth hT (K 0) (disjointUnion (fun i => K i.succ))
              (x 0 ⊗ₜ[k] closedSplitKunnethN hT (fun i => K i.succ)
                (PiTensorProduct.tprod k (fun i => x i.succ))) ⊗ₜ[k]
            closedSplitKunnethN hT L (PiTensorProduct.tprod k y)) := by
    rw [hlhs_comp]
    have hnat0 := LinearMap.congr_fun
      (closedSplitKunneth_natural hT (eqToIso huncons).hom (𝟙 (disjointUnion L)))
      (closedSplitKunnethN hT K (PiTensorProduct.tprod k x) ⊗ₜ[k]
        closedSplitKunnethN hT L (PiTensorProduct.tprod k y))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
      FoamCat.Reduced.mapFrom_id, LinearMap.id_apply] at hnat0
    rw [hnat0, closedSplitKunnethN_eqToIso_uncons_rfl hT K huncons x]
  have hassoc :=
    closedSplitKunneth_assoc hT (K 0) (disjointUnion (fun i => K i.succ)) (disjointUnion L)
      (x 0) (closedSplitKunnethN hT (fun i => K i.succ)
        (PiTensorProduct.tprod k (fun i => x i.succ)))
      (closedSplitKunnethN hT L (PiTensorProduct.tprod k y))
  have hnat := LinearMap.congr_fun
    (closedSplitKunneth_natural hT (𝟙 (K 0))
      (disjointUnionAppendIso (fun i => K i.succ) L).hom)
    (x 0 ⊗ₜ[k] closedSplitKunneth hT (disjointUnion (fun i => K i.succ)) (disjointUnion L)
      (closedSplitKunnethN hT (fun i => K i.succ) (PiTensorProduct.tprod k (fun i => x i.succ))
        ⊗ₜ[k] closedSplitKunnethN hT L (PiTensorProduct.tprod k y)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply] at hnat
  have hstep1 :
      FoamCat.Reduced.mapFrom Diagram.vacuum
          (closedTensorIso (Iso.refl (K 0))
            (disjointUnionAppendIso (fun i => K i.succ) L)).hom
          (FoamCat.Reduced.mapFrom Diagram.vacuum
            (closedTensorAssoc (K 0) (disjointUnion (fun i => K i.succ)) (disjointUnion L)).hom
            (FoamCat.Reduced.mapFrom Diagram.vacuum
              (eqToIso (disjointUnionAppend_lhs_succ_eq K L)).hom
              (closedSplitKunneth hT (disjointUnion K) (disjointUnion L)
                (closedSplitKunnethN hT K (PiTensorProduct.tprod k x) ⊗ₜ[k]
                  closedSplitKunnethN hT L (PiTensorProduct.tprod k y))))) =
        closedSplitKunneth hT (K 0) (disjointUnion (Fin.append (fun i => K i.succ) L))
          (x 0 ⊗ₜ[k] closedSplitKunnethN hT (Fin.append (fun i => K i.succ) L)
            (PiTensorProduct.tprod k
              (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
                (fun i => x i.succ) y))) := by
    have h01 := (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
      (closedTensorAssoc (K 0) (disjointUnion (fun i => K i.succ)) (disjointUnion L)).hom)
      hstep0).trans hassoc
    refine (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
      (closedTensorIso (Iso.refl (K 0))
        (disjointUnionAppendIso (fun i => K i.succ) L)).hom) h01).trans ?_
    refine hnat.trans ?_
    exact congrArg (fun v => closedSplitKunneth hT (K 0)
      (disjointUnion (Fin.append (fun i => K i.succ) L)) (x 0 ⊗ₜ[k] v)) ih
  refine (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
    (eqToIso (disjointUnionAppend_succ_eq K L)).hom) hstep1).trans ?_
  exact closedSplitKunnethN_append_succ_tail hT K L x y

/-- Block append compatibility for `closedSplitKunnethN` (no sign). -/
theorem closedSplitKunnethN_append (hT : Transcendental k P.teeVal) :
    ∀ {m n : ℕ} (K : Fin m → Cx (FoamCat P k Empty)) (L : Fin n → Cx (FoamCat P k Empty))
      (x : ∀ i : Fin m, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H)
      (y : ∀ j : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (L j)).H),
      FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionAppendIso K L).hom
          (closedSplitKunneth hT (disjointUnion K) (disjointUnion L)
            (closedSplitKunnethN hT K (PiTensorProduct.tprod k x) ⊗ₜ[k]
              closedSplitKunnethN hT L (PiTensorProduct.tprod k y))) =
        closedSplitKunnethN hT (Fin.append K L)
          (PiTensorProduct.tprod k
            (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) x y))
  | 0, _, K, L, x, y => closedSplitKunnethN_append_zero hT K L x y
  | _ + 1, _, K, L, x, y =>
    closedSplitKunnethN_append_succ hT K L x y
      (closedSplitKunnethN_append hT (fun i => K i.succ) L (fun i => x i.succ) y)

private theorem closedSplitKunnethN_pull_base (hT : Transcendental k P.teeVal)
    (K : Fin 1 → Cx (FoamCat P k Empty)) (i : Fin 1) (h : Fin 1 → ℤ)
    (x : ∀ j : Fin 1, (FoamCat.Reduced.homComplex Diagram.vacuum (K j)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPullIso K i).hom
        (closedSplitKunneth hT (K i) (disjointUnion (fun j : Fin 0 => K (i.succAbove j)))
          (x i ⊗ₜ[k]
            closedSplitKunnethN hT (fun j : Fin 0 => K (i.succAbove j))
              (PiTensorProduct.tprod k (fun j => x (i.succAbove j))))) =
      (((∏ j : Fin 0, if i.succAbove j < i then
          Int.negOnePow (h i * h (i.succAbove j)) else 1 : ℤˣ) : ℤ) : k) •
        closedSplitKunnethN hT K (PiTensorProduct.tprod k x) := by
  have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  subst hi
  rw [Finset.univ_eq_empty, Finset.prod_empty, Units.val_one, Int.cast_one, one_smul]
  exact closedSplitKunnethN_eqToIso_of_cons hT (K 0)
    (fun j : Fin 0 => K ((0 : Fin 1).succAbove j)) K rfl
    (fun j => Fin.elim0 j) (disjointUnionPull_base_eq K 0)
    (x 0) (fun j => Fin.elim0 j) x HEq.rfl (fun j => Fin.elim0 j)

private theorem closedSplitKunnethN_pull_zero (hT : Transcendental k P.teeVal)
    {n : ℕ} (K : Fin (n + 2) → Cx (FoamCat P k Empty)) (h : Fin (n + 2) → ℤ)
    (x : ∀ j : Fin (n + 2), (FoamCat.Reduced.homComplex Diagram.vacuum (K j)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPullIso K 0).hom
        (closedSplitKunneth hT (K 0)
          (disjointUnion (fun j : Fin (n + 1) => K ((0 : Fin (n + 2)).succAbove j)))
          (x 0 ⊗ₜ[k]
            closedSplitKunnethN hT (fun j : Fin (n + 1) => K ((0 : Fin (n + 2)).succAbove j))
              (PiTensorProduct.tprod k (fun j => x ((0 : Fin (n + 2)).succAbove j))))) =
      (((∏ j : Fin (n + 1), if (0 : Fin (n + 2)).succAbove j < 0 then
          Int.negOnePow (h 0 * h ((0 : Fin (n + 2)).succAbove j)) else 1 : ℤˣ) : ℤ) : k) •
        closedSplitKunnethN hT K (PiTensorProduct.tprod k x) := by
  have hprod : (∏ j : Fin (n + 1), if (0 : Fin (n + 2)).succAbove j < 0 then
      Int.negOnePow (h 0 * h ((0 : Fin (n + 2)).succAbove j)) else 1) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    exact ite_eq_right (Fin.not_lt_zero _)
  rw [hprod, Units.val_one, Int.cast_one, one_smul]
  exact closedSplitKunnethN_eqToIso_of_cons hT (K 0)
    (fun j : Fin (n + 1) => K ((0 : Fin (n + 2)).succAbove j)) K rfl
    (fun j => congrArg K (congrFun Fin.succAbove_zero j))
    (disjointUnionPull_zero_eq K) (x 0)
    (fun j => x ((0 : Fin (n + 2)).succAbove j)) x HEq.rfl
    (fun j => by
      have h1 : ∀ {u v : Fin (n + 2)}, u = v → HEq (x u) (x v) :=
        fun huv => by subst huv; exact HEq.rfl
      exact h1 (congrFun Fin.succAbove_zero j))

private theorem closedSplitKunnethN_pull_succ_tail (hT : Transcendental k P.teeVal)
    {n : ℕ} (K : Fin (n + 2) → Cx (FoamCat P k Empty)) (i' : Fin (n + 1))
    (x : ∀ j : Fin (n + 2), (FoamCat.Reduced.homComplex Diagram.vacuum (K j)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum
        (closedTensorIso (Iso.refl (K i'.succ))
          (eqToIso (disjointUnionPull_tail_eq K i'))).hom
        (closedSplitKunneth hT (K i'.succ)
          (disjointUnion (fun j : Fin (n + 1) => K (i'.succ.succAbove j)))
          (x i'.succ ⊗ₜ[k]
            closedSplitKunnethN hT (fun j : Fin (n + 1) => K (i'.succ.succAbove j))
              (PiTensorProduct.tprod k (fun j => x (i'.succ.succAbove j))))) =
      closedSplitKunneth hT (K i'.succ)
        (closedTensor.tensor (K 0)
          (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ)))
        (x i'.succ ⊗ₜ[k]
          closedSplitKunneth hT (K 0)
            (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ))
            (x 0 ⊗ₜ[k]
              closedSplitKunnethN hT (fun j : Fin n => K (i'.succAbove j).succ)
                (PiTensorProduct.tprod k (fun j => x (i'.succAbove j).succ)))) := by
  have h0 : i'.succ.succAbove 0 = 0 := fin_succAbove_succ_zero i'
  have hs : ∀ j : Fin n, i'.succ.succAbove j.succ = (i'.succAbove j).succ :=
    fun j => fin_succAbove_succ_succ i' j
  have hnat := LinearMap.congr_fun
    (closedSplitKunneth_natural hT (𝟙 (K i'.succ))
      (eqToIso (disjointUnionPull_tail_eq K i')).hom)
    (x i'.succ ⊗ₜ[k]
      closedSplitKunnethN hT (fun j : Fin (n + 1) => K (i'.succ.succAbove j))
        (PiTensorProduct.tprod k (fun j => x (i'.succ.succAbove j))))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply] at hnat
  refine hnat.trans ?_
  refine congrArg (fun v => closedSplitKunneth hT (K i'.succ)
    (closedTensor.tensor (K 0) (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ)))
    (x i'.succ ⊗ₜ[k] v)) ?_
  have hxtr : ∀ {u v : Fin (n + 2)}, u = v → HEq (x u) (x v) :=
    fun huv => by subst huv; exact HEq.rfl
  exact closedSplitKunnethN_eqToIso_to_cons hT
    (fun j : Fin (n + 1) => K (i'.succ.succAbove j)) (K 0)
    (fun j : Fin n => K (i'.succAbove j).succ)
    (congrArg K h0) (fun j => congrArg K (hs j))
    (disjointUnionPull_tail_eq K i')
    (fun j => x (i'.succ.succAbove j)) (x 0) (fun j => x (i'.succAbove j).succ)
    (hxtr h0) (fun j => hxtr (hs j))

private theorem closedSplitKunnethN_pull_succ (hT : Transcendental k P.teeVal)
    {n : ℕ} (K : Fin (n + 2) → Cx (FoamCat P k Empty)) (i' : Fin (n + 1))
    (h : Fin (n + 2) → ℤ)
    (x : ∀ j : Fin (n + 2), (FoamCat.Reduced.homComplex Diagram.vacuum (K j)).H)
    (hx : ∀ j, x j ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (K j)).homologicalPiece (h j))
    (ih :
      FoamCat.Reduced.mapFrom Diagram.vacuum
          (disjointUnionPullIso (fun j => K j.succ) i').hom
          (closedSplitKunneth hT (K i'.succ)
            (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ))
            (x i'.succ ⊗ₜ[k]
              closedSplitKunnethN hT (fun j : Fin n => K (i'.succAbove j).succ)
                (PiTensorProduct.tprod k (fun j => x (i'.succAbove j).succ)))) =
        (((∏ j : Fin n, if i'.succAbove j < i' then
            Int.negOnePow (h i'.succ * h (i'.succAbove j).succ) else 1 : ℤˣ) : ℤ) : k) •
          closedSplitKunnethN hT (fun j => K j.succ)
            (PiTensorProduct.tprod k (fun j => x j.succ))) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPullIso K i'.succ).hom
        (closedSplitKunneth hT (K i'.succ)
          (disjointUnion (fun j : Fin (n + 1) => K (i'.succ.succAbove j)))
          (x i'.succ ⊗ₜ[k]
            closedSplitKunnethN hT (fun j : Fin (n + 1) => K (i'.succ.succAbove j))
              (PiTensorProduct.tprod k (fun j => x (i'.succ.succAbove j))))) =
      (((∏ j : Fin (n + 1), if i'.succ.succAbove j < i'.succ then
          Int.negOnePow (h i'.succ * h (i'.succ.succAbove j)) else 1 : ℤˣ) : ℤ) : k) •
        closedSplitKunnethN hT K (PiTensorProduct.tprod k x) := by
  have h0 : i'.succ.succAbove 0 = 0 := fin_succAbove_succ_zero i'
  have hs : ∀ j : Fin n, i'.succ.succAbove j.succ = (i'.succAbove j).succ :=
    fun j => fin_succAbove_succ_succ i' j
  rw [disjointUnionPullIso_succ K i', mapFrom_iso_trans5_apply]
  have hstep1 := closedSplitKunnethN_pull_succ_tail hT K i' x
  have hstep2 :
      FoamCat.Reduced.mapFrom Diagram.vacuum
          (closedTensorAssoc (K i'.succ) (K 0)
            (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ))).symm.hom
          (FoamCat.Reduced.mapFrom Diagram.vacuum
            (closedTensorIso (Iso.refl (K i'.succ))
              (eqToIso (disjointUnionPull_tail_eq K i'))).hom
            (closedSplitKunneth hT (K i'.succ)
              (disjointUnion (fun j : Fin (n + 1) => K (i'.succ.succAbove j)))
              (x i'.succ ⊗ₜ[k]
                closedSplitKunnethN hT (fun j : Fin (n + 1) => K (i'.succ.succAbove j))
                  (PiTensorProduct.tprod k (fun j => x (i'.succ.succAbove j)))))) =
        closedSplitKunneth hT (closedTensor.tensor (K i'.succ) (K 0))
          (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ))
          (closedSplitKunneth hT (K i'.succ) (K 0) (x i'.succ ⊗ₜ[k] x 0) ⊗ₜ[k]
            closedSplitKunnethN hT (fun j : Fin n => K (i'.succAbove j).succ)
              (PiTensorProduct.tprod k (fun j => x (i'.succAbove j).succ))) :=
    (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
      (closedTensorAssoc (K i'.succ) (K 0) _).symm.hom) hstep1).trans
      (closedSplitKunneth_assoc_inv hT (K i'.succ) (K 0) _ (x i'.succ) (x 0) _)
  have hswap_nat := LinearMap.congr_fun
    (closedSplitKunneth_natural hT (closedTensorSwap (K i'.succ) (K 0))
      (𝟙 (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ))))
    (closedSplitKunneth hT (K i'.succ) (K 0) (x i'.succ ⊗ₜ[k] x 0) ⊗ₜ[k]
      closedSplitKunnethN hT (fun j : Fin n => K (i'.succAbove j).succ)
        (PiTensorProduct.tprod k (fun j => x (i'.succAbove j).succ)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply] at hswap_nat
  have hstep3 :
      FoamCat.Reduced.mapFrom Diagram.vacuum
          (closedTensorIso (closedTensorSwapIso (K i'.succ) (K 0))
            (Iso.refl (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ)))).hom
          (FoamCat.Reduced.mapFrom Diagram.vacuum
            (closedTensorAssoc (K i'.succ) (K 0) _).symm.hom
            (FoamCat.Reduced.mapFrom Diagram.vacuum
              (closedTensorIso (Iso.refl (K i'.succ))
                (eqToIso (disjointUnionPull_tail_eq K i'))).hom
              (closedSplitKunneth hT (K i'.succ)
                (disjointUnion (fun j : Fin (n + 1) => K (i'.succ.succAbove j)))
                (x i'.succ ⊗ₜ[k]
                  closedSplitKunnethN hT (fun j : Fin (n + 1) => K (i'.succ.succAbove j))
                    (PiTensorProduct.tprod k (fun j => x (i'.succ.succAbove j))))))) =
        ((Int.negOnePow (h i'.succ * h 0) : ℤ) : k) •
          closedSplitKunneth hT (closedTensor.tensor (K 0) (K i'.succ))
            (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ))
            (closedSplitKunneth hT (K 0) (K i'.succ) (x 0 ⊗ₜ[k] x i'.succ) ⊗ₜ[k]
              closedSplitKunnethN hT (fun j : Fin n => K (i'.succAbove j).succ)
                (PiTensorProduct.tprod k (fun j => x (i'.succAbove j).succ))) := by
    refine (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
      (closedTensorIso (closedTensorSwapIso (K i'.succ) (K 0)) (Iso.refl _)).hom)
      hstep2).trans ?_
    refine hswap_nat.trans ?_
    rw [closedSplitKunneth_koszul_homologicalPiece hT (K i'.succ) (K 0) (hx i'.succ) (hx 0),
      TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]
  have hstep4 :
      FoamCat.Reduced.mapFrom Diagram.vacuum
          (closedTensorAssoc (K 0) (K i'.succ)
            (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ))).hom
          (FoamCat.Reduced.mapFrom Diagram.vacuum
            (closedTensorIso (closedTensorSwapIso (K i'.succ) (K 0)) (Iso.refl _)).hom
            (FoamCat.Reduced.mapFrom Diagram.vacuum
              (closedTensorAssoc (K i'.succ) (K 0) _).symm.hom
              (FoamCat.Reduced.mapFrom Diagram.vacuum
                (closedTensorIso (Iso.refl (K i'.succ))
                  (eqToIso (disjointUnionPull_tail_eq K i'))).hom
                (closedSplitKunneth hT (K i'.succ)
                  (disjointUnion (fun j : Fin (n + 1) => K (i'.succ.succAbove j)))
                  (x i'.succ ⊗ₜ[k]
                    closedSplitKunnethN hT (fun j : Fin (n + 1) => K (i'.succ.succAbove j))
                      (PiTensorProduct.tprod k (fun j => x (i'.succ.succAbove j)))))))) =
        ((Int.negOnePow (h i'.succ * h 0) : ℤ) : k) •
          closedSplitKunneth hT (K 0)
            (closedTensor.tensor (K i'.succ)
              (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ)))
            (x 0 ⊗ₜ[k]
              closedSplitKunneth hT (K i'.succ)
                (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ))
                (x i'.succ ⊗ₜ[k]
                  closedSplitKunnethN hT (fun j : Fin n => K (i'.succAbove j).succ)
                    (PiTensorProduct.tprod k (fun j => x (i'.succAbove j).succ)))) := by
    refine (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
      (closedTensorAssoc (K 0) (K i'.succ) _).hom) hstep3).trans ?_
    rw [map_smul, closedSplitKunneth_assoc]
  refine (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
    (closedTensorIso (Iso.refl (K 0)) (disjointUnionPullIso (fun j => K j.succ) i')).hom)
    hstep4).trans ?_
  rw [map_smul]
  have hih_nat := LinearMap.congr_fun
    (closedSplitKunneth_natural hT (𝟙 (K 0))
      (disjointUnionPullIso (fun j => K j.succ) i').hom)
    (x 0 ⊗ₜ[k]
      closedSplitKunneth hT (K i'.succ)
        (disjointUnion (fun j : Fin n => K (i'.succAbove j).succ))
        (x i'.succ ⊗ₜ[k]
          closedSplitKunnethN hT (fun j : Fin n => K (i'.succAbove j).succ)
            (PiTensorProduct.tprod k (fun j => x (i'.succAbove j).succ))))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply] at hih_nat
  refine (congrArg (((Int.negOnePow (h i'.succ * h 0) : ℤ) : k) • ·) hih_nat).trans ?_
  rw [ih, TensorProduct.tmul_smul, map_smul, smul_smul]
  conv_rhs => rw [closedSplitKunnethN_succ_tprod]
  congr 1
  rw [Fin.prod_univ_succ]
  simp only [h0, Fin.succ_pos, ite_true, hs, Fin.succ_lt_succ_iff, Units.val_mul, Int.cast_mul]

/-- Homology action of `disjointUnionPullIso K i`: moving slot `i` past all slots `j < i`
multiplies by `∏_{j < i} (-1)^{h i · h j}`. -/
theorem closedSplitKunnethN_pull (hT : Transcendental k P.teeVal) :
    ∀ {n : ℕ} (K : Fin (n + 1) → Cx (FoamCat P k Empty)) (i : Fin (n + 1))
      (h : Fin (n + 1) → ℤ)
      (x : ∀ j : Fin (n + 1), (FoamCat.Reduced.homComplex Diagram.vacuum (K j)).H),
      (∀ j, x j ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (K j)).homologicalPiece (h j)) →
      FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPullIso K i).hom
          (closedSplitKunneth hT (K i) (disjointUnion (fun j : Fin n => K (i.succAbove j)))
            (x i ⊗ₜ[k]
              closedSplitKunnethN hT (fun j : Fin n => K (i.succAbove j))
                (PiTensorProduct.tprod k (fun j => x (i.succAbove j))))) =
        (((∏ j : Fin n, if i.succAbove j < i then
            Int.negOnePow (h i * h (i.succAbove j)) else 1 : ℤˣ) : ℤ) : k) •
          closedSplitKunnethN hT K (PiTensorProduct.tprod k x)
  | 0, K, i, h, x, _ => closedSplitKunnethN_pull_base hT K i h x
  | _ + 1, K, ⟨0, _⟩, h, x, _ => closedSplitKunnethN_pull_zero hT K h x
  | n + 1, K, ⟨m + 1, hm⟩, h, x, hx =>
    let i' : Fin (n + 1) := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
    closedSplitKunnethN_pull_succ hT K i' h x hx
      (closedSplitKunnethN_pull hT (fun j => K j.succ) i' (fun j => h j.succ)
        (fun j => x j.succ) (fun j => hx j.succ))

/-- Homology action of `disjointUnionEquivPermIso`: exact `Lasagna.SignedInputs.signOfPositions`
Koszul sign for any permutation `e : Equiv.Perm (Fin n)` (F l.203–209). -/
theorem closedSplitKunnethN_equivPerm (hT : Transcendental k P.teeVal) :
    ∀ {n : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (e : Equiv.Perm (Fin n))
      (degree : Fin n → ℤ)
      (x : ∀ i : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H),
      (∀ j : Fin n, x (e j) ∈
        (FoamCat.Reduced.homComplex Diagram.vacuum (K (e j))).homologicalPiece (degree j)) →
      FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionEquivPermIso K e).hom
          (closedSplitKunnethN hT (K ∘ e) (PiTensorProduct.tprod k (fun j => x (e j)))) =
        ((Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e) : ℤ) : k) •
          closedSplitKunnethN hT K (PiTensorProduct.tprod k x)
  | 0, K, e, degree, x, _ => by
    have hsign : Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e) = 1 := by
      unfold Lasagna.SignedInputs.signOfPositions
      refine Finset.prod_eq_one fun p _ => p.ind fun a _ => Fin.elim0 a
    change FoamCat.Reduced.mapFrom Diagram.vacuum (𝟙 Diagram.vacuum)
        (closedSplitKunnethN hT (K ∘ e) (PiTensorProduct.tprod k (fun j => x (e j)))) = _
    rw [FoamCat.Reduced.mapFrom_id, LinearMap.id_apply, hsign, Units.val_one, Int.cast_one,
      one_smul, closedSplitKunnethN_zero_tprod, closedSplitKunnethN_zero_tprod]
  | n + 1, K, e, degree, x, hx => by
    simp only [disjointUnionEquivPermIso, Iso.trans_hom, FoamCat.Reduced.mapFrom_comp,
      LinearMap.comp_apply, closedSplitKunnethN_succ_tprod]
    let K' : Fin n → Cx (FoamCat P k Empty) := fun j => K ((e 0).succAbove j)
    let x' : ∀ j : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (K' j)).H :=
      fun j => x ((e 0).succAbove j)
    have htail : (fun j => (K ∘ e) j.succ) = (fun j => K ((e 0).succAbove j)) ∘ permTail e :=
      funext fun j => congrArg K (succAbove_permTail e j).symm
    have hnat := LinearMap.congr_fun
      (closedSplitKunneth_natural hT (𝟙 (K (e 0)))
        ((eqToIso (congrArg disjointUnion htail)).trans
          (disjointUnionEquivPermIso (fun j => K ((e 0).succAbove j)) (permTail e))).hom)
      (x (e 0) ⊗ₜ[k]
        closedSplitKunnethN hT (fun j => (K ∘ e) j.succ)
          (PiTensorProduct.tprod k (fun j => x (e j.succ))))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
      FoamCat.Reduced.mapFrom_id, LinearMap.id_apply] at hnat
    have hhead :
        FoamCat.Reduced.mapFrom Diagram.vacuum
            (closedTensorIso (Iso.refl (K (e 0)))
              ((eqToIso (congrArg disjointUnion htail)).trans
                (disjointUnionEquivPermIso (fun j => K ((e 0).succAbove j)) (permTail e)))).hom
            (closedSplitKunneth hT ((K ∘ e) 0) (disjointUnion (fun j => (K ∘ e) j.succ))
              (x (e 0) ⊗ₜ[k]
                closedSplitKunnethN hT (fun j => (K ∘ e) j.succ)
                  (PiTensorProduct.tprod k (fun j => x (e j.succ))))) =
          closedSplitKunneth hT (K (e 0)) (disjointUnion (fun j => K ((e 0).succAbove j)))
            (x (e 0) ⊗ₜ[k]
              FoamCat.Reduced.mapFrom Diagram.vacuum
                ((eqToIso (congrArg disjointUnion htail)).trans
                  (disjointUnionEquivPermIso (fun j => K ((e 0).succAbove j)) (permTail e))).hom
                (closedSplitKunnethN hT (fun j => (K ∘ e) j.succ)
                  (PiTensorProduct.tprod k (fun j => x (e j.succ))))) := hnat
    refine (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPullIso K (e 0)).hom)
      hhead).trans ?_
    have hstep1 :
        FoamCat.Reduced.mapFrom Diagram.vacuum
            (eqToIso (congrArg disjointUnion htail)).hom
            (closedSplitKunnethN hT (fun j => (K ∘ e) j.succ)
              (PiTensorProduct.tprod k (fun j => x (e j.succ)))) =
          closedSplitKunnethN hT (K' ∘ permTail e)
            (PiTensorProduct.tprod k (fun j => x' (permTail e j))) :=
      closedSplitKunnethN_eqToIso hT rfl (fun j => (K ∘ e) j.succ) (K' ∘ permTail e)
        (fun j => congrArg K (succAbove_permTail e j).symm)
        (fun j => x (e j.succ)) (fun j => x' (permTail e j))
        (fun j => by
          have h := succAbove_permTail e j
          change HEq (x (e j.succ)) (x ((e 0).succAbove (permTail e j)))
          rw [h])
    have hx' : ∀ j : Fin n, x' (permTail e j) ∈
        (FoamCat.Reduced.homComplex Diagram.vacuum ((K' ∘ permTail e) j)).homologicalPiece
          (degree j.succ) := fun j => by
      have hmem : ∀ {a b : Fin (n + 1)}, a = b →
          x b ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (K b)).homologicalPiece
            (degree j.succ) →
          x a ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (K a)).homologicalPiece
            (degree j.succ) := fun hab hxb => by subst hab; exact hxb
      exact hmem (succAbove_permTail e j) (hx j.succ)
    rw [Iso.trans_hom, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply, hstep1,
      closedSplitKunnethN_equivPerm hT K' (permTail e) (fun j => degree j.succ) x' hx',
      TensorProduct.tmul_smul, map_smul, map_smul]
    have hdeg : ∀ i : Fin (n + 1), x i ∈
        (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).homologicalPiece
          (degree (e.symm i)) := fun i => by
      have hmem : ∀ {a b : Fin (n + 1)}, a = b →
          x a ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (K a)).homologicalPiece
            (degree (e.symm i)) →
          x b ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (K b)).homologicalPiece
            (degree (e.symm i)) := fun hab hxa => by subst hab; exact hxa
      exact hmem (e.apply_symm_apply i) (hx (e.symm i))
    rw [closedSplitKunnethN_pull hT K (e 0) (fun i => degree (e.symm i)) x hdeg, smul_smul,
      closedSplitKunnethN_succ_tprod]
    congr 1
    rw [signOfPositions_fin_succ degree e, Units.val_mul, Int.cast_mul, mul_comm]
    congr 1
    have hprod :
        (∏ j : Fin n, if (e 0).succAbove j < e 0 then
            Int.negOnePow (degree (e.symm (e 0)) * degree (e.symm ((e 0).succAbove j))) else 1) =
          ∏ j : Fin n, if e j.succ < e 0 then
            Int.negOnePow (degree 0 * degree j.succ) else 1 := by
      refine (Fintype.prod_equiv (permTail e) _ _ fun j => ?_).symm
      rw [succAbove_permTail e j, e.symm_apply_apply, e.symm_apply_apply]
    rw [hprod]

private theorem disjointUnionPermIso_same {m : ℕ} (K : Fin m → Cx (FoamCat P k Empty))
    (e : Equiv.Perm (Fin m)) :
    disjointUnionPermIso K e = disjointUnionEquivPermIso K e := by
  unfold disjointUnionPermIso
  have haux : ∀ (e' : Equiv.Perm (Fin m)) (he' : e' = e)
      (hK : disjointUnion (K ∘ e) = disjointUnion (K ∘ e')),
      (eqToIso hK).trans (disjointUnionEquivPermIso K e') = disjointUnionEquivPermIso K e := by
    intro e' he' hK; subst he'; simp
  exact haux _ (by ext i; rfl) _

/-- **Full `S_n` Koszul permutation coherence (un-cast form)** for `closedSplitKunnethN`
(F l.203–209, matching `LasagnaAlgebra.ev_reindex`). -/
theorem closedSplitKunnethN_perm_comp (hT : Transcendental k P.teeVal)
    {m n : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (e : Fin m ≃ Fin n)
    (degree : Fin m → ℤ)
    (x : ∀ i : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H)
    (hx : ∀ j : Fin m, x (e j) ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum (K (e j))).homologicalPiece (degree j)) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPermIso K e).hom
        (closedSplitKunnethN hT (K ∘ e) (PiTensorProduct.tprod k (fun j => x (e j)))) =
      ((Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e) : ℤ) : k) •
        closedSplitKunnethN hT K (PiTensorProduct.tprod k x) := by
  have hm : m = n := by simpa only [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e⟩
  subst hm
  rw [disjointUnionPermIso_same K e]
  exact closedSplitKunnethN_equivPerm hT K e degree x hx

/-- **Flagship `S_n` Koszul permutation coherence** for `closedSplitKunnethN` (F l.203–209):
for any equivalence `e : Fin m ≃ Fin n` and homogeneous classes `x j ∈ homologicalPiece (degree j)`,
`disjointUnionPermIso K e` multiplies by
`Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e)`. -/
theorem closedSplitKunnethN_perm (hT : Transcendental k P.teeVal)
    {m n : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (e : Fin m ≃ Fin n)
    (degree : Fin m → ℤ)
    (x : ∀ j : Fin m, (FoamCat.Reduced.homComplex Diagram.vacuum (K (e j))).H)
    (hx : ∀ j : Fin m, x j ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum (K (e j))).homologicalPiece (degree j)) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionPermIso K e).hom
        (closedSplitKunnethN hT (K ∘ e) (PiTensorProduct.tprod k x)) =
      ((Lasagna.SignedInputs.signOfPositions degree Fin.val (Fin.val ∘ e) : ℤ) : k) •
        closedSplitKunnethN hT K
          (PiTensorProduct.tprod k (fun i : Fin n =>
            cast (congrArg (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
              (congrArg K (e.apply_symm_apply i))) (x (e.symm i)))) := by
  let x' : ∀ i : Fin n, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H :=
    fun i => cast (congrArg (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
      (congrArg K (e.apply_symm_apply i))) (x (e.symm i))
  have hx'_eq : (fun j : Fin m => x' (e j)) = x := funext fun j => by
    dsimp only [x']
    refine eq_of_heq ((cast_heq _ _).trans ?_)
    rw [e.symm_apply_apply]
  have hx' : ∀ j : Fin m, x' (e j) ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum (K (e j))).homologicalPiece (degree j) := by
    intro j
    have h := congrFun hx'_eq j
    simpa only [h] using hx j
  have htprod :
      (PiTensorProduct.tprod k (s := fun j : Fin m =>
          (FoamCat.Reduced.homComplex Diagram.vacuum ((K ∘ e) j)).H) x) =
        PiTensorProduct.tprod k (fun j : Fin m => x' (e j)) :=
    congrArg (PiTensorProduct.tprod k) hx'_eq.symm
  rw [htprod]
  exact closedSplitKunnethN_perm_comp hT K e degree x' hx'

/-- Compatibility of `closedSplitKunnethN` with `Lasagna.SignedInputs.transport` between any two
enumerations `a b : Fin n ≃ B` of a finite family of closed foam complexes (F l.199–209,
1294–1302). -/
theorem closedSplitKunnethN_transport (hT : Transcendental k P.teeVal)
    {B : Type} [Fintype B] {n : ℕ}
    (K : B → Cx (FoamCat P k Empty)) (h : B → ℤ) (a b : Fin n ≃ B) :
    let Psub : ∀ i : B, Submodule k (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H := fun i =>
      (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).homologicalPiece (h i)
    let incl (c : Fin n ≃ B) :=
      piTensorMapHom (k := k) (fun i => Psub i)
        (fun i => (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H)
        (fun i => (Psub i).subtype) c
    let iso : disjointUnion (K ∘ a) ≅ disjointUnion (K ∘ b) :=
      (eqToIso (disjointUnion_cast rfl (K ∘ a) ((K ∘ b) ∘ (a.trans b.symm))
        fun j => by simp)).trans (disjointUnionPermIso (K ∘ b) (a.trans b.symm))
    FoamCat.Reduced.mapFrom Diagram.vacuum iso.hom ∘ₗ
        ((closedSplitKunnethN hT (K ∘ a)).toLinearMap ∘ₗ incl a) =
      (closedSplitKunnethN hT (K ∘ b)).toLinearMap ∘ₗ
        (incl b ∘ₗ Lasagna.SignedInputs.transport h k (fun i => Psub i) a b) := by
  intro Psub incl iso
  refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
  let y : ∀ i : B, Psub i := fun i =>
    cast (congrArg (fun i => (Psub i : Type)) (a.apply_symm_apply i)) (x (a.symm i))
  have hy : x = fun j => y (a j) := funext fun j => by
    dsimp only [y]
    have h1 : ∀ {u v : Fin n}, u = v → HEq (x u) (x v) := fun h => by subst h; exact HEq.rfl
    exact eq_of_heq ((h1 (a.symm_apply_apply j).symm).trans (cast_heq _ _).symm)
  change FoamCat.Reduced.mapFrom Diagram.vacuum iso.hom
      (closedSplitKunnethN hT (K ∘ a) (incl a (PiTensorProduct.tprod k x))) =
    closedSplitKunnethN hT (K ∘ b)
      (incl b (Lasagna.SignedInputs.transport h k (fun i => Psub i) a b
        (PiTensorProduct.tprod k x)))
  rw [hy, Lasagna.SignedInputs.transport_tprod, map_smul, map_smul]
  simp only [incl, piTensorMapHom, PiTensorProduct.map_tprod, Submodule.coe_subtype, iso,
    Iso.trans_hom, FoamCat.Reduced.mapFrom_comp, LinearMap.comp_apply]
  have hcast :
      FoamCat.Reduced.mapFrom Diagram.vacuum
          (eqToIso (disjointUnion_cast rfl (K ∘ a) ((K ∘ b) ∘ (a.trans b.symm))
            fun j => by simp)).hom
          (closedSplitKunnethN hT (K ∘ a)
            (PiTensorProduct.tprod k (fun j => (y (a j)).val))) =
        closedSplitKunnethN hT ((K ∘ b) ∘ (a.trans b.symm))
          (PiTensorProduct.tprod k (fun j => (y (b ((a.trans b.symm) j))).val)) :=
    closedSplitKunnethN_eqToIso hT rfl (K ∘ a) ((K ∘ b) ∘ (a.trans b.symm))
      (fun j => by simp)
      (fun j => (y (a j)).val) (fun j => (y (b ((a.trans b.symm) j))).val) fun j => by
      have h1 : ∀ {u v : B}, u = v → HEq (y u).val (y v).val := fun h => by subst h; exact HEq.rfl
      exact h1 (by simp)
  refine (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
    (disjointUnionPermIso (K ∘ b) (a.trans b.symm)).hom) hcast).trans ?_
  have hmem : ∀ j : Fin n, (y (b ((a.trans b.symm) j))).val ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum ((K ∘ b) ((a.trans b.symm) j))).homologicalPiece
        ((h ∘ a) j) := fun j => by
    have htr : ∀ {u v : B}, u = v →
        (y u).val ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (K u)).homologicalPiece (h u) →
        (y v).val ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (K v)).homologicalPiece (h u) :=
      fun hab hu => by subst hab; exact hu
    exact htr (b.apply_symm_apply (a j)).symm (y (a j)).property
  have hperm := closedSplitKunnethN_perm_comp hT (K ∘ b) (a.trans b.symm) (h ∘ a)
    (fun j => (y (b j)).val) hmem
  have hsign :
      Lasagna.SignedInputs.signOfPositions (h ∘ a) Fin.val (Fin.val ∘ (a.trans b.symm)) =
        Lasagna.SignedInputs.sign h a b := by
    have hstep := signOfPositions_equiv a h (Fin.val ∘ a.symm) (Fin.val ∘ b.symm)
    have h1 : (Fin.val ∘ a.symm) ∘ a = Fin.val := funext fun j => by simp
    have h2 : (Fin.val ∘ b.symm) ∘ a = Fin.val ∘ (a.trans b.symm) := funext fun j => by simp
    rw [h1, h2] at hstep
    exact hstep
  rw [hsign] at hperm
  exact hperm

end AppendAndPermField

/-! ### Part 4: Substitution / grafting compatibility -/

section Substitution

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Dependent eliminator for a sum type. -/
def sumDep {α β : Type*} {γ : α ⊕ β → Type*}
    (f : ∀ a : α, γ (Sum.inl a)) (g : ∀ b : β, γ (Sum.inr b)) : ∀ s : α ⊕ β, γ s
  | .inl a => f a
  | .inr b => g b

/-- Graft-ordered tuple obtained by replacing slot `i : Fin (n + 1)` of `K` with `G : Fin m → α`.
Uses `Fin (m + n)` so that `m + (n' + 1) = (m + n') + 1` holds definitionally. -/
def graftTuple {α : Type*} : ∀ {n m : ℕ},
    (Fin (n + 1) → α) → Fin (n + 1) → (Fin m → α) → (Fin (m + n) → α)
  | 0, _, K, _, G => Fin.append G (fun j : Fin 0 => K j.succ)
  | _ + 1, _, K, ⟨0, _⟩, G => Fin.append G (fun j => K j.succ)
  | _ + 1, _, K, ⟨r + 1, hr⟩, G =>
    Fin.cons (K 0) (graftTuple (fun j => K j.succ) ⟨r, Nat.lt_of_succ_lt_succ hr⟩ G)

/-- Dependent graft-ordered tuple of homology classes (or arbitrary dependent sections). -/
def graftTupleDep {α : Type*} (M : α → Type*) : ∀ {n m : ℕ}
    {K : Fin (n + 1) → α} (i : Fin (n + 1)) {G : Fin m → α},
    (∀ j : {j : Fin (n + 1) // j ≠ i}, M (K j.val)) →
    (∀ a : Fin m, M (G a)) →
    (∀ p : Fin (m + n), M (graftTuple K i G p))
  | 0, _, K, _, G, _, y =>
    finAppendDep M (K := G) (L := fun j : Fin 0 => K j.succ) y (fun j => Fin.elim0 j)
  | _ + 1, _, K, ⟨0, _⟩, G, x, y =>
    finAppendDep M (K := G) (L := fun j => K j.succ) y
      (fun j => x ⟨j.succ, Fin.succ_ne_zero j⟩)
  | n' + 1, m, K, ⟨r + 1, hr⟩, G, x, y =>
    let i' : Fin (n' + 1) := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
    finConsDep (n := m + n')
      (α := fun p => M (graftTuple K ⟨r + 1, hr⟩ G p))
      (x ⟨0, (Fin.succ_ne_zero i').symm⟩)
      (graftTupleDep M i'
        (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩) y)

private theorem graftTuple_succ_zero {α : Type*} {n' m : ℕ}
    (K : Fin ((n' + 1) + 1) → α) (i' : Fin (n' + 1)) (G : Fin m → α) :
    graftTuple K i'.succ G 0 = K 0 := by
  rcases i' with ⟨r, hr⟩
  rfl

private theorem graftTuple_succ_succ {α : Type*} {n' m : ℕ}
    (K : Fin ((n' + 1) + 1) → α) (i' : Fin (n' + 1)) (G : Fin m → α) (j : Fin (m + n')) :
    graftTuple K i'.succ G j.succ = graftTuple (fun q => K q.succ) i' G j := by
  rcases i' with ⟨r, hr⟩
  rfl

private theorem graftTupleDep_succ_zero {α : Type*} (M : α → Type*) {n' m : ℕ}
    {K : Fin ((n' + 1) + 1) → α} (i' : Fin (n' + 1)) {G : Fin m → α}
    (x : ∀ j : {j : Fin ((n' + 1) + 1) // j ≠ i'.succ}, M (K j.val))
    (y : ∀ a : Fin m, M (G a)) :
    HEq (graftTupleDep M i'.succ x y 0) (x ⟨0, (Fin.succ_ne_zero i').symm⟩) := by
  rcases i' with ⟨r, hr⟩
  exact HEq.rfl

private theorem graftTupleDep_succ_succ {α : Type*} (M : α → Type*) {n' m : ℕ}
    {K : Fin ((n' + 1) + 1) → α} (i' : Fin (n' + 1)) {G : Fin m → α}
    (x : ∀ j : {j : Fin ((n' + 1) + 1) // j ≠ i'.succ}, M (K j.val))
    (y : ∀ a : Fin m, M (G a)) (j : Fin (m + n')) :
    HEq (graftTupleDep M i'.succ x y j.succ)
      (graftTupleDep M (K := fun q => K q.succ) i'
        (fun q => x ⟨q.val.succ, fun h => q.property (Fin.succ_injective _ h)⟩) y j) := by
  rcases i' with ⟨r, hr⟩
  exact heq_of_eq (finConsDep_succ (n := m + n')
    (α := fun p => M (graftTuple (n := n' + 1) (m := m) K
      ⟨r + 1, Nat.succ_lt_succ hr⟩ G p))
    (x ⟨0, (Fin.succ_ne_zero (⟨r, hr⟩ : Fin (n' + 1))).symm⟩)
    (graftTupleDep M (K := fun q => K q.succ) (⟨r, hr⟩ : Fin (n' + 1))
      (fun q => x ⟨q.val.succ, fun h => q.property (Fin.succ_injective _ h)⟩) y) j)

/-- Graft-order bijection `Fin (m + n) ≃ {j : Fin (n + 1) // j ≠ i} ⊕ Fin m`. -/
def graftEquiv : ∀ {n m : ℕ} (i : Fin (n + 1)),
    Fin (m + n) ≃ {j : Fin (n + 1) // j ≠ i} ⊕ Fin m
  | 0, m, i =>
    { toFun := fun a => Sum.inr a
      invFun := fun
        | .inl j => (j.property (Fin.ext (by have := j.val.isLt; have := i.isLt; omega))).elim
        | .inr a => a
      left_inv := fun _ => rfl
      right_inv := fun
        | .inl j => (j.property (Fin.ext (by have := j.val.isLt; have := i.isLt; omega))).elim
        | .inr _ => rfl }
  | n' + 1, m, ⟨0, _⟩ =>
    { toFun := Fin.addCases (m := m) (n := n' + 1)
        (fun a => Sum.inr a)
        (fun b => Sum.inl ⟨b.succ, Fin.succ_ne_zero b⟩)
      invFun := fun
        | .inl j => Fin.natAdd m (j.val.pred j.property)
        | .inr a => Fin.castAdd (n' + 1) a
      left_inv := fun p => by
        refine Fin.addCases (m := m) (n := n' + 1) (fun a => ?_) (fun b => ?_) p
        · simp [Fin.addCases_left]
        · simp [Fin.addCases_right]
      right_inv := fun
        | .inl ⟨j, hj⟩ => by
          obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr hj
          simp [Fin.addCases_right]
        | .inr a => by simp [Fin.addCases_left] }
  | n' + 1, m, ⟨r + 1, hr⟩ =>
    let i' : Fin (n' + 1) := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
    let e' := graftEquiv (n := n') (m := m) i'
    { toFun := Fin.cons
        (Sum.inl ⟨0, (Fin.succ_ne_zero i').symm⟩)
        (fun p => match e' p with
          | .inl j => Sum.inl ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩
          | .inr a => Sum.inr a)
      invFun := fun
        | .inl ⟨j, hj⟩ =>
          Fin.cases (motive := fun j => j ≠ i'.succ → Fin ((m + n') + 1))
            (fun _ => 0)
            (fun j' hj' =>
              (e'.symm (Sum.inl ⟨j', fun h => hj' (congrArg Fin.succ h)⟩)).succ)
            j hj
        | .inr a => (e'.symm (Sum.inr a)).succ
      left_inv := fun p => by
        cases p using Fin.cases with
        | zero => simp
        | succ q =>
          simp only [Fin.cons_succ]
          cases hq : e' q with
          | inl j =>
            simp only [Fin.cases_succ]
            congr 1
            have h : (⟨j.val, fun h => j.property (Fin.succ_injective _ (congrArg Fin.succ h))⟩ :
                {x : Fin (n' + 1) // x ≠ i'}) = j := Subtype.ext rfl
            rw [h, ← hq, e'.symm_apply_apply]
          | inr a =>
            simp only
            congr 1
            rw [← hq, e'.symm_apply_apply]
      right_inv := fun
        | .inl ⟨j, hj⟩ => by
          cases j using Fin.cases with
          | zero => simp
          | succ j' =>
            simp only [Fin.cases_succ, Fin.cons_succ, e'.apply_symm_apply]
        | .inr a => by
          simp only [Fin.cons_succ, e'.apply_symm_apply] }

private theorem graftEquiv_zero_castAdd {n' m : ℕ} (a : Fin m) :
    graftEquiv (n := n' + 1) (m := m) 0 (Fin.castAdd (n' + 1) a) = Sum.inr a := by
  change graftEquiv (n := n' + 1) (m := m) ⟨0, Nat.zero_lt_succ _⟩ (Fin.castAdd (n' + 1) a) = _
  simp only [graftEquiv, Equiv.coe_fn_mk, Fin.addCases_left]

private theorem graftEquiv_zero_natAdd {n' m : ℕ} (b : Fin (n' + 1)) :
    graftEquiv (n := n' + 1) (m := m) 0 (Fin.natAdd m b) =
      Sum.inl ⟨b.succ, Fin.succ_ne_zero b⟩ := by
  change graftEquiv (n := n' + 1) (m := m) ⟨0, Nat.zero_lt_succ _⟩ (Fin.natAdd m b) = _
  simp only [graftEquiv, Equiv.coe_fn_mk, Fin.addCases_right]

/-- `graftTuple K i G` equals `Sum.elim (fun j => K j.val) G ∘ graftEquiv i`. -/
theorem graftTuple_eq_elim_comp_graftEquiv {α : Type*} :
    ∀ {n m : ℕ} (K : Fin (n + 1) → α) (i : Fin (n + 1)) (G : Fin m → α) (p : Fin (m + n)),
      graftTuple K i G p = Sum.elim (fun j : {j : Fin (n + 1) // j ≠ i} => K j.val) G
        (graftEquiv i p)
  | 0, m, K, _, G, p => by
    change Fin.append G (fun j : Fin 0 => K j.succ) p = G p
    have hp : p = Fin.castAdd 0 p := Fin.ext rfl
    conv_lhs => rw [hp, Fin.append_left]
  | n' + 1, m, K, ⟨0, _⟩, G, p => by
    simp only [graftTuple, graftEquiv, Equiv.coe_fn_mk]
    refine Fin.addCases (m := m) (n := n' + 1) (fun a => ?_) (fun b => ?_) p
    · simp [Fin.append_left, Fin.addCases_left]
    · simp [Fin.append_right, Fin.addCases_right]
  | n' + 1, m, K, ⟨r + 1, hr⟩, G, p => by
    let i' : Fin (n' + 1) := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
    simp only [graftTuple, graftEquiv, Equiv.coe_fn_mk]
    cases p using Fin.cases with
    | zero => simp
    | succ q =>
      simp only [Fin.cons_succ]
      rw [graftTuple_eq_elim_comp_graftEquiv (fun j => K j.succ) i' G q]
      cases graftEquiv (n := n') (m := m) i' q <;> rfl

/-- Dependent-section version of `graftTuple_eq_elim_comp_graftEquiv`. -/
theorem graftTupleDep_heq {α : Type*} (M : α → Type*) :
    ∀ {n m : ℕ} {K : Fin (n + 1) → α} (i : Fin (n + 1)) {G : Fin m → α}
      (x : ∀ j : {j : Fin (n + 1) // j ≠ i}, M (K j.val))
      (y : ∀ a : Fin m, M (G a)) (p : Fin (m + n)),
      HEq (graftTupleDep M i x y p)
        (sumDep (γ := fun s => M (Sum.elim (fun j : {j : Fin (n + 1) // j ≠ i} => K j.val) G s))
          x y (graftEquiv i p))
  | 0, m, K, i, G, x, y, p => by
    have hp : p = Fin.castAdd 0 p := Fin.ext rfl
    dsimp only [graftTupleDep, graftEquiv, Equiv.coe_fn_mk, sumDep]
    have hcongr : ∀ {a b : Fin (m + 0)}, a = b →
        HEq (finAppendDep M (K := G) (L := fun j : Fin 0 => K j.succ) y (fun j => Fin.elim0 j) a)
          (finAppendDep M (K := G) (L := fun j : Fin 0 => K j.succ) y (fun j => Fin.elim0 j) b) :=
      fun h => by subst h; exact HEq.rfl
    exact (hcongr hp).trans (finAppendDep_left_heq M y (fun j => Fin.elim0 j) p)
  | n' + 1, m, K, ⟨0, _⟩, G, x, y, p => by
    simp only [graftTupleDep, graftEquiv, Equiv.coe_fn_mk]
    refine Fin.addCases (m := m) (n := n' + 1) (fun a => ?_) (fun b => ?_) p
    · rw [Fin.addCases_left]
      exact finAppendDep_left_heq M y (fun j => x ⟨j.succ, Fin.succ_ne_zero j⟩) a
    · rw [Fin.addCases_right]
      exact finAppendDep_right_heq M y (fun j => x ⟨j.succ, Fin.succ_ne_zero j⟩) b
  | n' + 1, m, K, ⟨r + 1, hr⟩, G, x, y, p => by
    let i' : Fin (n' + 1) := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
    cases p using Fin.cases with
    | zero =>
      dsimp only [graftTupleDep, finConsDep, graftEquiv, Equiv.coe_fn_mk, Fin.cons_zero, sumDep]
      exact HEq.rfl
    | succ q =>
      have hih := graftTupleDep_heq M (K := fun j => K j.succ) i'
        (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩) y q
      change HEq
        (finConsDep (n := m + n')
          (α := fun p => M (graftTuple K ⟨r + 1, hr⟩ G p))
          (x ⟨0, (Fin.succ_ne_zero i').symm⟩)
          (graftTupleDep M i'
            (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩) y) q.succ)
        (sumDep (γ := fun s => M (Sum.elim
            (fun j : {j : Fin (n' + 2) // j ≠ ⟨r + 1, hr⟩} => K j.val) G s))
          x y (Fin.cons (α := fun _ => {j : Fin (n' + 2) // j ≠ ⟨r + 1, hr⟩} ⊕ Fin m)
            (Sum.inl ⟨0, (Fin.succ_ne_zero i').symm⟩)
            (fun p : Fin (m + n') =>
              match graftEquiv (n := n') (m := m) i' p with
                | .inl j => Sum.inl ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩
                | .inr a => Sum.inr a) q.succ))
      rw [finConsDep_succ, Fin.cons_succ]
      cases hq : graftEquiv (n := n') (m := m) i' q with
      | inl j => rw [hq] at hih; exact hih
      | inr a => rw [hq] at hih; exact hih

/-- Block-order position key on `{j : Fin n // j ≠ i} ⊕ Fin m` (definitionally identical to
`Filling.graftPosition i`, F l.207–210). -/
def graftKey {n m : ℕ} (i : Fin n) : {j : Fin n // j ≠ i} ⊕ Fin m → ℕ
  | .inl j => j.val.val * (m + 1)
  | .inr j => i.val * (m + 1) + j.val

/-- `graftKey i ∘ graftEquiv i` is strictly monotone. -/
theorem strictMono_graftKey_comp_graftEquiv : ∀ {n m : ℕ} (i : Fin (n + 1)),
    StrictMono (graftKey (m := m) i ∘ graftEquiv i)
  | 0, m, i => by
    intro a b hab
    change i.val * (m + 1) + a.val < i.val * (m + 1) + b.val
    omega
  | n' + 1, m, ⟨0, _⟩ => by
    intro a b hab
    refine Fin.addCases (m := m) (n := n' + 1)
      (motive := fun a => ∀ b : Fin (m + (n' + 1)), a < b →
        graftKey (m := m) 0 (graftEquiv 0 a) < graftKey (m := m) 0 (graftEquiv 0 b))
      (fun a₁ b hab => by
        refine Fin.addCases (m := m) (n := n' + 1)
          (motive := fun b => Fin.castAdd (n' + 1) a₁ < b →
            graftKey (m := m) 0 (graftEquiv 0 (Fin.castAdd (n' + 1) a₁)) <
              graftKey (m := m) 0 (graftEquiv 0 b))
          (fun b₁ hlt => by
            rw [graftEquiv_zero_castAdd, graftEquiv_zero_castAdd]
            simp only [graftKey, Fin.val_zero, zero_mul, zero_add]
            exact hlt)
          (fun b₂ _ => by
            rw [graftEquiv_zero_castAdd, graftEquiv_zero_natAdd]
            simp only [graftKey, Fin.val_zero, zero_mul, zero_add, Fin.val_succ]
            have ha1 : a₁.val < m := a₁.isLt
            have : (b₂.val + 1) * (m + 1) ≥ m + 1 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
            omega)
          b hab)
      (fun a₂ b hab => by
        refine Fin.addCases (m := m) (n := n' + 1)
          (motive := fun b => Fin.natAdd m a₂ < b →
            graftKey (m := m) 0 (graftEquiv 0 (Fin.natAdd m a₂)) <
              graftKey (m := m) 0 (graftEquiv 0 b))
          (fun b₁ hlt => by
            exfalso
            have hb1 : b₁.val < m := b₁.isLt
            have hlt' : m + a₂.val < b₁.val := hlt
            omega)
          (fun b₂ hlt => by
            rw [graftEquiv_zero_natAdd, graftEquiv_zero_natAdd]
            simp only [graftKey, Fin.val_succ]
            have hlt' : a₂.val < b₂.val := by
              have h1 : m + a₂.val < m + b₂.val := hlt
              omega
            exact Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hlt') (Nat.succ_pos m))
          b hab)
      a b hab
  | n' + 1, m, ⟨r + 1, hr⟩ => by
    let i' : Fin (n' + 1) := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
    intro a b hab
    simp only [Function.comp_apply, graftEquiv, Equiv.coe_fn_mk]
    have hshift : ∀ q : Fin (m + n'),
        graftKey (m := m) ⟨r + 1, hr⟩
            (match graftEquiv (n := n') (m := m) i' q with
              | .inl j => Sum.inl ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩
              | .inr c => Sum.inr c) =
          graftKey (m := m) i' (graftEquiv (n := n') (m := m) i' q) + (m + 1) := fun q => by
      cases graftEquiv (n := n') (m := m) i' q with
      | inl j =>
        simp only [graftKey, Fin.val_succ]
        ring
      | inr c =>
        change (r + 1) * (m + 1) + c.val = r * (m + 1) + c.val + (m + 1)
        ring
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact (lt_irrefl _ hab).elim
      | succ b' =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [hshift b']
        change 0 * (m + 1) < _
        omega
    | succ a' =>
      cases b using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hab).elim
      | succ b' =>
        simp only [Fin.cons_succ]
        rw [hshift a', hshift b']
        have hlt : a' < b' := Fin.succ_lt_succ_iff.mp hab
        have hih := strictMono_graftKey_comp_graftEquiv (n := n') (m := m) i' hlt
        exact Nat.add_lt_add_right hih (m + 1)

/-- Object equality for the singleton case of `disjointUnionSubstIso`. -/
theorem disjointUnionSubst_base_eq {m : ℕ}
    (K : Fin 1 → Cx (FoamCat P k Empty)) (i : Fin 1) (G : Fin m → Cx (FoamCat P k Empty)) :
    closedTensor.tensor (disjointUnion G) (disjointUnion (fun j : Fin 0 => K j.succ)) =
      disjointUnion (Function.update K i (disjointUnion G)) := by
  have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  subst hi
  change closedTensor.tensor (disjointUnion G) Diagram.vacuum =
    closedTensor.tensor (Function.update K 0 (disjointUnion G) 0) Diagram.vacuum
  simp

/-- Object equality for substituting at slot `0` in `disjointUnionSubstIso`. -/
theorem disjointUnionSubst_zero_eq {n' m : ℕ}
    (K : Fin ((n' + 1) + 1) → Cx (FoamCat P k Empty)) (G : Fin m → Cx (FoamCat P k Empty)) :
    closedTensor.tensor (disjointUnion G) (disjointUnion (fun j => K j.succ)) =
      disjointUnion (Function.update K 0 (disjointUnion G)) := by
  change closedTensor.tensor (disjointUnion G) (disjointUnion (fun j => K j.succ)) =
    closedTensor.tensor (Function.update K 0 (disjointUnion G) 0)
      (disjointUnion (fun j => Function.update K 0 (disjointUnion G) j.succ))
  simp

/-- Object equality for substituting at a successor slot in `disjointUnionSubstIso`. -/
theorem disjointUnionSubst_succ_eq {n' m : ℕ}
    (K : Fin ((n' + 1) + 1) → Cx (FoamCat P k Empty)) (i' : Fin (n' + 1))
    (G : Fin m → Cx (FoamCat P k Empty)) :
    closedTensor.tensor (K 0)
        (disjointUnion (Function.update (fun j => K j.succ) i' (disjointUnion G))) =
      disjointUnion (Function.update K i'.succ (disjointUnion G)) := by
  change closedTensor.tensor (K 0)
      (disjointUnion (Function.update (fun j => K j.succ) i' (disjointUnion G))) =
    closedTensor.tensor (Function.update K i'.succ (disjointUnion G) 0)
      (disjointUnion (fun j => Function.update K i'.succ (disjointUnion G) j.succ))
  have h0 : Function.update K i'.succ (disjointUnion G) 0 = K 0 :=
    Function.update_of_ne (Fin.succ_ne_zero i').symm _ _
  have htail : (fun j : Fin (n' + 1) =>
      Function.update K i'.succ (disjointUnion G) j.succ) =
      Function.update (fun j => K j.succ) i' (disjointUnion G) := funext fun j => by
    by_cases hj : j = i'
    · subst hj; simp
    · simp [hj, (Fin.succ_injective _).ne hj]
  rw [h0, htail]

/-- Object equality for the left-hand side of the singleton substitution. -/
theorem disjointUnion_graftTuple_base {m : ℕ}
    (K : Fin 1 → Cx (FoamCat P k Empty)) (i : Fin 1) (G : Fin m → Cx (FoamCat P k Empty)) :
    disjointUnion (graftTuple K i G) = disjointUnion (Fin.append G (fun j : Fin 0 => K j.succ)) :=
  rfl

/-- Object equality for the left-hand side of a slot-`0` substitution. -/
theorem disjointUnion_graftTuple_zero {n' m : ℕ}
    (K : Fin ((n' + 1) + 1) → Cx (FoamCat P k Empty)) (G : Fin m → Cx (FoamCat P k Empty)) :
    disjointUnion (graftTuple K 0 G) = disjointUnion (Fin.append G (fun j => K j.succ)) :=
  rfl

/-- Object equality for the left-hand side of a successor substitution. -/
theorem disjointUnion_graftTuple_succ {n' m : ℕ}
    (K : Fin ((n' + 1) + 1) → Cx (FoamCat P k Empty)) (i' : Fin (n' + 1))
    (G : Fin m → Cx (FoamCat P k Empty)) :
    disjointUnion (graftTuple K i'.succ G) =
      closedTensor.tensor (K 0) (disjointUnion (graftTuple (fun j => K j.succ) i' G)) := by
  rcases i' with ⟨r, hr⟩
  change closedTensor.tensor (graftTuple K ⟨r + 1, Nat.succ_lt_succ hr⟩ G 0)
      (disjointUnion (fun j => graftTuple K ⟨r + 1, Nat.succ_lt_succ hr⟩ G j.succ)) =
    closedTensor.tensor (K 0)
      (disjointUnion (graftTuple (fun j => K j.succ) ⟨r, hr⟩ G))
  simp only [graftTuple, Fin.cons_zero, Fin.cons_succ]
  rfl

/-- Canonical graft-order substitution chain isomorphism
`disjointUnion (graftTuple K i G) ≅ disjointUnion (Function.update K i (disjointUnion G))`. -/
def disjointUnionSubstIso : ∀ {n m : ℕ}
    (K : Fin (n + 1) → Cx (FoamCat P k Empty)) (i : Fin (n + 1))
    (G : Fin m → Cx (FoamCat P k Empty)),
    disjointUnion (graftTuple K i G) ≅
      disjointUnion (Function.update K i (disjointUnion G))
  | 0, _, K, i, G =>
    (eqToIso (disjointUnion_graftTuple_base K i G)).trans
      ((disjointUnionAppendIso G (fun j : Fin 0 => K j.succ)).symm.trans
        (eqToIso (disjointUnionSubst_base_eq K i G)))
  | _ + 1, _, K, ⟨0, _⟩, G =>
    (eqToIso (disjointUnion_graftTuple_zero K G)).trans
      ((disjointUnionAppendIso G (fun j => K j.succ)).symm.trans
        (eqToIso (disjointUnionSubst_zero_eq K G)))
  | n' + 1, _, K, ⟨r + 1, hr⟩, G =>
    let i' : Fin (n' + 1) := ⟨r, Nat.lt_of_succ_lt_succ hr⟩
    (eqToIso (disjointUnion_graftTuple_succ K i' G)).trans
      ((closedTensorIso (Iso.refl (K 0))
          (disjointUnionSubstIso (fun j => K j.succ) i' G)).trans
        (eqToIso (disjointUnionSubst_succ_eq K i' G)))

/-- Equation lemma for `disjointUnionSubstIso` at slot `0`. -/
theorem disjointUnionSubstIso_zero {n' m : ℕ}
    (K : Fin ((n' + 1) + 1) → Cx (FoamCat P k Empty)) (G : Fin m → Cx (FoamCat P k Empty)) :
    disjointUnionSubstIso K 0 G =
      (eqToIso (disjointUnion_graftTuple_zero K G)).trans
        ((disjointUnionAppendIso G (fun j => K j.succ)).symm.trans
          (eqToIso (disjointUnionSubst_zero_eq K G))) := rfl

/-- Equation lemma for `disjointUnionSubstIso` at a successor slot. -/
theorem disjointUnionSubstIso_succ {n' m : ℕ}
    (K : Fin ((n' + 1) + 1) → Cx (FoamCat P k Empty)) (i' : Fin (n' + 1))
    (G : Fin m → Cx (FoamCat P k Empty)) :
    disjointUnionSubstIso K i'.succ G =
      (eqToIso (disjointUnion_graftTuple_succ K i' G)).trans
        ((closedTensorIso (Iso.refl (K 0))
            (disjointUnionSubstIso (fun j => K j.succ) i' G)).trans
          (eqToIso (disjointUnionSubst_succ_eq K i' G))) := by
  rcases i' with ⟨r, hr⟩
  rfl

/-- Dependent update of a tuple of sections at slot `i`. -/
def updateDep {n : ℕ} {α : Type*} (M : α → Type*) {K : Fin n → α} (i : Fin n) {c : α}
    (x : ∀ j : {j : Fin n // j ≠ i}, M (K j.val)) (v : M c) :
    ∀ j : Fin n, M (Function.update K i c j) := fun j =>
  if h : j = i then
    cast (by rw [h, Function.update_self]) v
  else
    cast (by rw [Function.update_of_ne h]) (x ⟨j, h⟩)

theorem updateDep_self_heq {n : ℕ} {α : Type*} (M : α → Type*) {K : Fin n → α}
    (i : Fin n) {c : α} (x : ∀ j : {j : Fin n // j ≠ i}, M (K j.val)) (v : M c) :
    HEq (updateDep M i x v i) v := by
  simp only [updateDep, dite_true]
  exact cast_heq _ _

theorem updateDep_of_ne_heq {n : ℕ} {α : Type*} (M : α → Type*) {K : Fin n → α}
    (i : Fin n) {c : α} (x : ∀ j : {j : Fin n // j ≠ i}, M (K j.val)) (v : M c)
    {j : Fin n} (hj : j ≠ i) :
    HEq (updateDep M i x v j) (x ⟨j, hj⟩) := by
  simp only [updateDep, dite_eq_right hj]
  exact cast_heq _ _

private theorem updateDep_succ_heq {n : ℕ} {α : Type*} (M : α → Type*)
    {K : Fin (n + 1) → α} (i' : Fin n) {c : α}
    (x : ∀ j : {j : Fin (n + 1) // j ≠ i'.succ}, M (K j.val)) (v : M c) (a : Fin n) :
    HEq (updateDep M (K := fun j => K j.succ) i'
          (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩) v a)
        (updateDep M i'.succ x v a.succ) := by
  by_cases ha : a = i'
  · subst a
    exact (updateDep_self_heq M (K := fun j => K j.succ) i'
        (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩) v).trans
      (updateDep_self_heq M i'.succ x v).symm
  · exact (updateDep_of_ne_heq M (K := fun j => K j.succ) i'
        (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩) v ha).trans
      (updateDep_of_ne_heq M i'.succ x v ((Fin.succ_injective _).ne ha)).symm

/-- General reindexed substitution chain isomorphism for any arity `n`, slot `i : Fin n`,
inner tuple `G : Fin m → Cx (FoamCat P k Empty)`, and target enumeration
`p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m` (F l.207–210, 1294–1302). -/
def disjointUnionSubstReindexIso {n m m' : ℕ}
    (K : Fin n → Cx (FoamCat P k Empty)) (i : Fin n)
    (G : Fin m → Cx (FoamCat P k Empty))
    (p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m) :
    disjointUnion (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p) ≅
      disjointUnion (Function.update K i (disjointUnion G)) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n' =>
    let e : Fin m' ≃ Fin (m + n') := p.trans (graftEquiv i).symm
    have hK : (Sum.elim (fun j : {j : Fin (n' + 1) // j ≠ i} => K j.val) G ∘ p) =
        graftTuple K i G ∘ e := funext fun q => by
      simp only [Function.comp_apply, e, Equiv.trans_apply,
        graftTuple_eq_elim_comp_graftEquiv, Equiv.apply_symm_apply]
    exact (eqToIso (congrArg disjointUnion hK)).trans
      ((disjointUnionPermIso (graftTuple K i G) e).trans
        (disjointUnionSubstIso K i G))

end Substitution

section SubstitutionField

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [Field k] [Algebra k R] {P : Pigments R}

private theorem closedSplitKunnethN_subst_base (hT : Transcendental k P.teeVal)
    {m : ℕ} (K : Fin 1 → Cx (FoamCat P k Empty)) (i : Fin 1)
    (G : Fin m → Cx (FoamCat P k Empty))
    (x : ∀ j : {j : Fin 1 // j ≠ i}, (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
    (y : ∀ a : Fin m, (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionSubstIso K i G).hom
        (closedSplitKunnethN hT (graftTuple K i G)
          (PiTensorProduct.tprod k
            (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x y))) =
      closedSplitKunnethN hT (Function.update K i (disjointUnion G))
        (PiTensorProduct.tprod k
          (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x
            (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)))) := by
  have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  subst hi
  have hiso : disjointUnionSubstIso K 0 G =
      (eqToIso (disjointUnion_graftTuple_base K 0 G)).trans
        ((disjointUnionAppendIso G (fun j : Fin 0 => K j.succ)).symm.trans
          (eqToIso (disjointUnionSubst_base_eq K 0 G))) := rfl
  rw [hiso, mapFrom_iso_trans3_apply]
  have h0_eq :
      FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso (disjointUnion_graftTuple_base K 0 G)).hom
          (closedSplitKunnethN hT (graftTuple K 0 G)
            (PiTensorProduct.tprod k
              (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) 0 x y))) =
        closedSplitKunnethN hT (Fin.append G (fun j : Fin 0 => K j.succ))
          (PiTensorProduct.tprod k
            (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) y
              (fun j => Fin.elim0 j))) := by
    have haux :
        ∀ (A B : Fin (m + 0) → Cx (FoamCat P k Empty))
          (hAB : ∀ p, A p = B p) (heq : disjointUnion A = disjointUnion B)
          (u : ∀ p, (FoamCat.Reduced.homComplex Diagram.vacuum (A p)).H)
          (v : ∀ p, (FoamCat.Reduced.homComplex Diagram.vacuum (B p)).H)
          (huv : ∀ p, HEq (u p) (v p)),
          FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso heq).hom
              (closedSplitKunnethN hT A (PiTensorProduct.tprod k u)) =
            closedSplitKunnethN hT B (PiTensorProduct.tprod k v) :=
      fun A B hAB heq u v huv => closedSplitKunnethN_eqToIso_of_eq hT rfl A B hAB heq u v huv
    exact haux (graftTuple K 0 G) (Fin.append G (fun j : Fin 0 => K j.succ)) (fun _ => rfl)
      (disjointUnion_graftTuple_base K 0 G)
      (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) 0 x y)
      (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) y
        (fun j => Fin.elim0 j))
      (fun _ => HEq.rfl)
  have happ :=
    closedSplitKunnethN_append hT G (fun j : Fin 0 => K j.succ) y (fun j => Fin.elim0 j)
  have hinv :=
    mapFrom_iso_symm_apply (disjointUnionAppendIso G (fun j : Fin 0 => K j.succ)) _ _ happ
  have hstep1 :
      FoamCat.Reduced.mapFrom Diagram.vacuum
          (disjointUnionAppendIso G (fun j : Fin 0 => K j.succ)).symm.hom
          (FoamCat.Reduced.mapFrom Diagram.vacuum
            (eqToIso (disjointUnion_graftTuple_base K 0 G)).hom
            (closedSplitKunnethN hT (graftTuple K 0 G)
              (PiTensorProduct.tprod k
                (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
                  0 x y)))) =
        closedSplitKunneth hT (disjointUnion G) (disjointUnion (fun j : Fin 0 => K j.succ))
          (closedSplitKunnethN hT G (PiTensorProduct.tprod k y) ⊗ₜ[k]
            closedSplitKunnethN hT (fun j : Fin 0 => K j.succ)
              (PiTensorProduct.tprod k (fun j => Fin.elim0 j))) :=
    (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
      (disjointUnionAppendIso G (fun j : Fin 0 => K j.succ)).symm.hom) h0_eq).trans hinv
  refine (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
    (eqToIso (disjointUnionSubst_base_eq K 0 G)).hom) hstep1).trans ?_
  have haux :
      ∀ (C : Fin 1 → Cx (FoamCat P k Empty))
        (h0 : disjointUnion G = C 0) (ht : ∀ j : Fin 0, K j.succ = C j.succ)
        (heq : closedTensor.tensor (disjointUnion G) (disjointUnion (fun j : Fin 0 => K j.succ)) =
          disjointUnion C)
        (c : ∀ j : Fin 1, (FoamCat.Reduced.homComplex Diagram.vacuum (C j)).H)
        (ha : HEq (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)) (c 0))
        (hb : ∀ j : Fin 0, HEq (Fin.elim0 j) (c j.succ)),
        FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso heq).hom
            (closedSplitKunneth hT (disjointUnion G) (disjointUnion (fun j : Fin 0 => K j.succ))
              (closedSplitKunnethN hT G (PiTensorProduct.tprod k y) ⊗ₜ[k]
                closedSplitKunnethN hT (fun j : Fin 0 => K j.succ)
                  (PiTensorProduct.tprod k (fun j => Fin.elim0 j)))) =
          closedSplitKunnethN hT C (PiTensorProduct.tprod k c) :=
    fun C h0 ht heq c ha hb =>
      closedSplitKunnethN_eqToIso_of_cons hT (disjointUnion G) (fun j : Fin 0 => K j.succ) C
        h0 ht heq (closedSplitKunnethN hT G (PiTensorProduct.tprod k y))
        (fun j => Fin.elim0 j) c ha hb
  exact haux (Function.update K 0 (disjointUnion G)) (by simp) (fun j => Fin.elim0 j)
    (disjointUnionSubst_base_eq K 0 G)
    (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) 0 x
      (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)))
    (updateDep_self_heq (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) 0 x
      (closedSplitKunnethN hT G (PiTensorProduct.tprod k y))).symm
    (fun j => Fin.elim0 j)

private theorem closedSplitKunnethN_subst_zero (hT : Transcendental k P.teeVal)
    {n' m : ℕ} (K : Fin ((n' + 1) + 1) → Cx (FoamCat P k Empty))
    (G : Fin m → Cx (FoamCat P k Empty))
    (x : ∀ j : {j : Fin ((n' + 1) + 1) // j ≠ 0},
      (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
    (y : ∀ a : Fin m, (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionSubstIso K 0 G).hom
        (closedSplitKunnethN hT (graftTuple K 0 G)
          (PiTensorProduct.tprod k
            (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) 0 x y))) =
      closedSplitKunnethN hT (Function.update K 0 (disjointUnion G))
        (PiTensorProduct.tprod k
          (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) 0 x
            (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)))) := by
  rw [disjointUnionSubstIso_zero K G, mapFrom_iso_trans3_apply]
  have h0_eq :
      FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso (disjointUnion_graftTuple_zero K G)).hom
          (closedSplitKunnethN hT (graftTuple K 0 G)
            (PiTensorProduct.tprod k
              (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) 0 x y))) =
        closedSplitKunnethN hT (Fin.append G (fun j => K j.succ))
          (PiTensorProduct.tprod k
            (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) y
              (fun j => x ⟨j.succ, Fin.succ_ne_zero j⟩))) := by
    have haux :
        ∀ (A B : Fin (m + (n' + 1)) → Cx (FoamCat P k Empty))
          (hAB : ∀ p, A p = B p) (heq : disjointUnion A = disjointUnion B)
          (u : ∀ p, (FoamCat.Reduced.homComplex Diagram.vacuum (A p)).H)
          (v : ∀ p, (FoamCat.Reduced.homComplex Diagram.vacuum (B p)).H)
          (huv : ∀ p, HEq (u p) (v p)),
          FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso heq).hom
              (closedSplitKunnethN hT A (PiTensorProduct.tprod k u)) =
            closedSplitKunnethN hT B (PiTensorProduct.tprod k v) :=
      fun A B hAB heq u v huv => closedSplitKunnethN_eqToIso_of_eq hT rfl A B hAB heq u v huv
    exact haux (graftTuple K 0 G) (Fin.append G (fun j => K j.succ)) (fun _ => rfl)
      (disjointUnion_graftTuple_zero K G)
      (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) 0 x y)
      (finAppendDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) y
        (fun j => x ⟨j.succ, Fin.succ_ne_zero j⟩))
      (fun _ => HEq.rfl)
  have happ := closedSplitKunnethN_append hT G (fun j => K j.succ) y
    (fun j => x ⟨j.succ, Fin.succ_ne_zero j⟩)
  have hinv := mapFrom_iso_symm_apply (disjointUnionAppendIso G (fun j => K j.succ)) _ _ happ
  have hstep1 :
      FoamCat.Reduced.mapFrom Diagram.vacuum
          (disjointUnionAppendIso G (fun j => K j.succ)).symm.hom
          (FoamCat.Reduced.mapFrom Diagram.vacuum
            (eqToIso (disjointUnion_graftTuple_zero K G)).hom
            (closedSplitKunnethN hT (graftTuple K 0 G)
              (PiTensorProduct.tprod k
                (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
                  0 x y)))) =
        closedSplitKunneth hT (disjointUnion G) (disjointUnion (fun j => K j.succ))
          (closedSplitKunnethN hT G (PiTensorProduct.tprod k y) ⊗ₜ[k]
            closedSplitKunnethN hT (fun j => K j.succ)
              (PiTensorProduct.tprod k (fun j => x ⟨j.succ, Fin.succ_ne_zero j⟩))) :=
    (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
      (disjointUnionAppendIso G (fun j => K j.succ)).symm.hom) h0_eq).trans hinv
  refine (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
    (eqToIso (disjointUnionSubst_zero_eq K G)).hom) hstep1).trans ?_
  have haux :
      ∀ (C : Fin ((n' + 1) + 1) → Cx (FoamCat P k Empty))
        (h0 : disjointUnion G = C 0) (ht : ∀ j : Fin (n' + 1), K j.succ = C j.succ)
        (heq : closedTensor.tensor (disjointUnion G) (disjointUnion (fun j => K j.succ)) =
          disjointUnion C)
        (c : ∀ j : Fin ((n' + 1) + 1), (FoamCat.Reduced.homComplex Diagram.vacuum (C j)).H)
        (ha : HEq (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)) (c 0))
        (hb : ∀ j : Fin (n' + 1), HEq (x ⟨j.succ, Fin.succ_ne_zero j⟩) (c j.succ)),
        FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso heq).hom
            (closedSplitKunneth hT (disjointUnion G) (disjointUnion (fun j => K j.succ))
              (closedSplitKunnethN hT G (PiTensorProduct.tprod k y) ⊗ₜ[k]
                closedSplitKunnethN hT (fun j => K j.succ)
                  (PiTensorProduct.tprod k (fun j => x ⟨j.succ, Fin.succ_ne_zero j⟩)))) =
          closedSplitKunnethN hT C (PiTensorProduct.tprod k c) :=
    fun C h0 ht heq c ha hb =>
      closedSplitKunnethN_eqToIso_of_cons hT (disjointUnion G) (fun j => K j.succ) C
        h0 ht heq (closedSplitKunnethN hT G (PiTensorProduct.tprod k y))
        (fun j => x ⟨j.succ, Fin.succ_ne_zero j⟩) c ha hb
  exact haux (Function.update K 0 (disjointUnion G))
    (by simp) (fun j => by simp [Fin.succ_ne_zero])
    (disjointUnionSubst_zero_eq K G)
    (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) 0 x
      (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)))
    (updateDep_self_heq (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) 0 x
      (closedSplitKunnethN hT G (PiTensorProduct.tprod k y))).symm
    (fun j => (updateDep_of_ne_heq (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) 0 x
      (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)) (Fin.succ_ne_zero j)).symm)

private theorem closedSplitKunnethN_subst_succ_lhs (hT : Transcendental k P.teeVal)
    {n' m : ℕ} (K : Fin ((n' + 1) + 1) → Cx (FoamCat P k Empty)) (i' : Fin (n' + 1))
    (G : Fin m → Cx (FoamCat P k Empty))
    (x : ∀ j : {j : Fin ((n' + 1) + 1) // j ≠ i'.succ},
      (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
    (y : ∀ a : Fin m, (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).H) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso (disjointUnion_graftTuple_succ K i' G)).hom
        (closedSplitKunnethN hT (graftTuple K i'.succ G)
          (PiTensorProduct.tprod k
            (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
              i'.succ x y))) =
      closedSplitKunneth hT (K 0) (disjointUnion (graftTuple (fun j => K j.succ) i' G))
        (x ⟨0, (Fin.succ_ne_zero i').symm⟩ ⊗ₜ[k]
          closedSplitKunnethN hT (graftTuple (fun j => K j.succ) i' G)
            (PiTensorProduct.tprod k
              (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i'
                (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩) y))) := by
  have haux :
      ∀ (C : Fin (m + (n' + 1)) → Cx (FoamCat P k Empty))
        (A : Cx (FoamCat P k Empty)) (B : Fin (m + n') → Cx (FoamCat P k Empty))
        (h0 : C 0 = A) (ht : ∀ j : Fin (m + n'), C j.succ = B j)
        (heq : disjointUnion C = closedTensor.tensor A (disjointUnion B))
        (c : ∀ j : Fin (m + (n' + 1)), (FoamCat.Reduced.homComplex Diagram.vacuum (C j)).H)
        (a : (FoamCat.Reduced.homComplex Diagram.vacuum A).H)
        (b : ∀ j : Fin (m + n'), (FoamCat.Reduced.homComplex Diagram.vacuum (B j)).H)
        (ha : HEq (c 0) a) (hb : ∀ j : Fin (m + n'), HEq (c j.succ) (b j)),
        FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso heq).hom
            (closedSplitKunnethN hT C (PiTensorProduct.tprod k c)) =
          closedSplitKunneth hT A (disjointUnion B)
            (a ⊗ₜ[k] closedSplitKunnethN hT B (PiTensorProduct.tprod k b)) :=
    fun C A B h0 ht heq c a b ha hb =>
      closedSplitKunnethN_eqToIso_to_cons (n := m + n') hT C A B h0 ht heq c a b ha hb
  exact haux (graftTuple (n := n' + 1) (m := m) K i'.succ G) (K 0)
    (graftTuple (n := n') (m := m) (fun j => K j.succ) i' G)
    (graftTuple_succ_zero K i' G) (graftTuple_succ_succ K i' G)
    (disjointUnion_graftTuple_succ K i' G)
    (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i'.succ x y)
    (x ⟨0, (Fin.succ_ne_zero i').symm⟩)
    (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i'
      (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩) y)
    (graftTupleDep_succ_zero (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i' x y)
    (graftTupleDep_succ_succ (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i' x y)

private theorem closedSplitKunnethN_subst_succ (hT : Transcendental k P.teeVal)
    {n' m : ℕ} (K : Fin ((n' + 1) + 1) → Cx (FoamCat P k Empty)) (i' : Fin (n' + 1))
    (G : Fin m → Cx (FoamCat P k Empty))
    (x : ∀ j : {j : Fin ((n' + 1) + 1) // j ≠ i'.succ},
      (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
    (y : ∀ a : Fin m, (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).H)
    (ih :
      FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionSubstIso (fun j => K j.succ) i' G).hom
          (closedSplitKunnethN hT (graftTuple (fun j => K j.succ) i' G)
            (PiTensorProduct.tprod k
              (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i'
                (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩) y))) =
        closedSplitKunnethN hT (Function.update (fun j => K j.succ) i' (disjointUnion G))
          (PiTensorProduct.tprod k
            (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i'
              (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩)
              (closedSplitKunnethN hT G (PiTensorProduct.tprod k y))))) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionSubstIso K i'.succ G).hom
        (closedSplitKunnethN hT (graftTuple K i'.succ G)
          (PiTensorProduct.tprod k
            (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
              i'.succ x y))) =
      closedSplitKunnethN hT (Function.update K i'.succ (disjointUnion G))
        (PiTensorProduct.tprod k
          (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i'.succ x
            (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)))) := by
  rw [disjointUnionSubstIso_succ K i' G, mapFrom_iso_trans3_apply]
  have hsucc_lhs := closedSplitKunnethN_subst_succ_lhs hT K i' G x y
  have hnat := LinearMap.congr_fun
    (closedSplitKunneth_natural hT (𝟙 (K 0))
      (disjointUnionSubstIso (fun j => K j.succ) i' G).hom)
    (x ⟨0, (Fin.succ_ne_zero i').symm⟩ ⊗ₜ[k]
      closedSplitKunnethN hT (graftTuple (fun j => K j.succ) i' G)
        (PiTensorProduct.tprod k
          (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i'
            (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩) y)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
    FoamCat.Reduced.mapFrom_id, LinearMap.id_apply] at hnat
  have hstep1 :
      FoamCat.Reduced.mapFrom Diagram.vacuum
          (closedTensorIso (Iso.refl (K 0))
            (disjointUnionSubstIso (fun j => K j.succ) i' G)).hom
          (FoamCat.Reduced.mapFrom Diagram.vacuum
            (eqToIso (disjointUnion_graftTuple_succ K i' G)).hom
            (closedSplitKunnethN hT (graftTuple K i'.succ G)
              (PiTensorProduct.tprod k
                (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H)
                  i'.succ x y)))) =
        closedSplitKunneth hT (K 0)
          (disjointUnion (Function.update (fun j => K j.succ) i' (disjointUnion G)))
          (x ⟨0, (Fin.succ_ne_zero i').symm⟩ ⊗ₜ[k]
            closedSplitKunnethN hT (Function.update (fun j => K j.succ) i' (disjointUnion G))
              (PiTensorProduct.tprod k
                (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i'
                  (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩)
                  (closedSplitKunnethN hT G (PiTensorProduct.tprod k y))))) := by
    refine (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
      (closedTensorIso (Iso.refl (K 0))
        (disjointUnionSubstIso (fun j => K j.succ) i' G)).hom) hsucc_lhs).trans ?_
    refine hnat.trans ?_
    exact congrArg (fun v => closedSplitKunneth hT (K 0)
      (disjointUnion (Function.update (fun j => K j.succ) i' (disjointUnion G)))
      (x ⟨0, (Fin.succ_ne_zero i').symm⟩ ⊗ₜ[k] v)) ih
  refine (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum
    (eqToIso (disjointUnionSubst_succ_eq K i' G)).hom) hstep1).trans ?_
  have haux :
      ∀ (B : Fin (n' + 1) → Cx (FoamCat P k Empty))
        (C : Fin ((n' + 1) + 1) → Cx (FoamCat P k Empty))
        (h0 : K 0 = C 0) (ht : ∀ j : Fin (n' + 1), B j = C j.succ)
        (heq : closedTensor.tensor (K 0) (disjointUnion B) = disjointUnion C)
        (b : ∀ j : Fin (n' + 1), (FoamCat.Reduced.homComplex Diagram.vacuum (B j)).H)
        (c : ∀ j : Fin ((n' + 1) + 1), (FoamCat.Reduced.homComplex Diagram.vacuum (C j)).H)
        (ha : HEq (x ⟨0, (Fin.succ_ne_zero i').symm⟩) (c 0))
        (hb : ∀ j : Fin (n' + 1), HEq (b j) (c j.succ)),
        FoamCat.Reduced.mapFrom Diagram.vacuum (eqToIso heq).hom
            (closedSplitKunneth hT (K 0) (disjointUnion B)
              (x ⟨0, (Fin.succ_ne_zero i').symm⟩ ⊗ₜ[k]
                closedSplitKunnethN hT B (PiTensorProduct.tprod k b))) =
          closedSplitKunnethN hT C (PiTensorProduct.tprod k c) :=
    fun B C h0 ht heq b c ha hb =>
      closedSplitKunnethN_eqToIso_of_cons hT (K 0) B C h0 ht heq
        (x ⟨0, (Fin.succ_ne_zero i').symm⟩) b c ha hb
  exact haux (Function.update (fun j => K j.succ) i' (disjointUnion G))
    (Function.update K i'.succ (disjointUnion G))
    (Function.update_of_ne (Fin.succ_ne_zero i').symm _ _).symm
    (fun j => by
      by_cases hj : j = i'
      · subst hj; simp
      · simp [hj, (Fin.succ_injective _).ne hj])
    (disjointUnionSubst_succ_eq K i' G)
    (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i'
      (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩)
      (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)))
    (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i'.succ x
      (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)))
    (updateDep_of_ne_heq (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i'.succ x
      (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)) (Fin.succ_ne_zero i').symm).symm
    (updateDep_succ_heq (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i' x
      (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)))

/-- **Ordered substitution / grafting compatibility** for `closedSplitKunnethN` (no sign,
arbitrary classes, F l.207–210). -/
theorem closedSplitKunnethN_subst_ordered (hT : Transcendental k P.teeVal) :
    ∀ {n m : ℕ} (K : Fin (n + 1) → Cx (FoamCat P k Empty)) (i : Fin (n + 1))
      (G : Fin m → Cx (FoamCat P k Empty))
      (x : ∀ j : {j : Fin (n + 1) // j ≠ i},
        (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
      (y : ∀ a : Fin m, (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).H),
      FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionSubstIso K i G).hom
          (closedSplitKunnethN hT (graftTuple K i G)
            (PiTensorProduct.tprod k
              (graftTupleDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x y))) =
        closedSplitKunnethN hT (Function.update K i (disjointUnion G))
          (PiTensorProduct.tprod k
            (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x
              (closedSplitKunnethN hT G (PiTensorProduct.tprod k y))))
  | 0, _, K, i, G, x, y => closedSplitKunnethN_subst_base hT K i G x y
  | _ + 1, _, K, i, G, x, y => by
    by_cases hi : i = 0
    · subst hi
      exact closedSplitKunnethN_subst_zero hT K G x y
    · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
      exact closedSplitKunnethN_subst_succ hT K i' G x y
        (closedSplitKunnethN_subst_ordered hT (fun j => K j.succ) i' G
          (fun j => x ⟨j.val.succ, fun h => j.property (Fin.succ_injective _ h)⟩) y)

/-- **General reindexed substitution / grafting compatibility** for `closedSplitKunnethN` with any
position key `pos` strictly monotone in graft order (in particular `Filling.graftPosition i`,
F l.207–210, 1294–1302; `LasagnaAlgebra.ev_subst_reindex`). -/
theorem closedSplitKunnethN_subst_of_strictMono (hT : Transcendental k P.teeVal)
    {n m m' : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (i : Fin n)
    (G : Fin m → Cx (FoamCat P k Empty))
    (p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m)
    (outer : Fin n → ℤ) (inner : Fin m → ℤ)
    (x : ∀ j : {j : Fin n // j ≠ i},
      (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
    (y : ∀ a : Fin m, (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).H)
    (hx : ∀ j : {j : Fin n // j ≠ i},
      x j ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).homologicalPiece (outer j.val))
    (hy : ∀ a : Fin m,
      y a ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).homologicalPiece (inner a))
    (pos : {j : Fin n // j ≠ i} ⊕ Fin m → ℕ)
    (hpos : ∀ u v, pos u < pos v ↔ graftKey i u < graftKey i v) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionSubstReindexIso K i G p).hom
        (closedSplitKunnethN hT (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p)
          (PiTensorProduct.tprod k (fun q : Fin m' =>
            sumDep (γ := fun s =>
              (FoamCat.Reduced.homComplex Diagram.vacuum
                (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G s)).H) x y (p q)))) =
      ((Lasagna.SignedInputs.signOfPositions
          (Sum.elim (fun j : {j : Fin n // j ≠ i} => outer j.val) inner)
          pos (Fin.val ∘ p.symm) : ℤ) : k) •
        closedSplitKunnethN hT (Function.update K i (disjointUnion G))
          (PiTensorProduct.tprod k
            (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x
              (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)))) := by
  let Hfam : Cx (FoamCat P k Empty) → Type :=
    fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H
  cases n with
  | zero => exact Fin.elim0 i
  | succ n' =>
    let e : Fin m' ≃ Fin (m + n') := p.trans (graftEquiv i).symm
    let Ksum : {j : Fin (n' + 1) // j ≠ i} ⊕ Fin m → Cx (FoamCat P k Empty) :=
      Sum.elim (fun j => K j.val) G
    let degSum : {j : Fin (n' + 1) // j ≠ i} ⊕ Fin m → ℤ :=
      Sum.elim (fun j => outer j.val) inner
    let xy : ∀ s, Hfam (Ksum s) := sumDep (γ := fun s => Hfam (Ksum s)) x y
    simp only [disjointUnionSubstReindexIso, Iso.trans_hom, FoamCat.Reduced.mapFrom_comp,
      LinearMap.comp_apply]
    have hstep1 :
        FoamCat.Reduced.mapFrom Diagram.vacuum
            (eqToIso (congrArg disjointUnion (funext fun q => by
              simp only [Function.comp_apply, e, Equiv.trans_apply,
                graftTuple_eq_elim_comp_graftEquiv, Equiv.apply_symm_apply, Ksum]))).hom
            (closedSplitKunnethN hT (Ksum ∘ p) (PiTensorProduct.tprod k (fun q => xy (p q)))) =
          closedSplitKunnethN hT (graftTuple K i G ∘ e)
            (PiTensorProduct.tprod k (fun q => graftTupleDep Hfam i x y (e q))) :=
      closedSplitKunnethN_eqToIso hT rfl (Ksum ∘ p) (graftTuple K i G ∘ e)
        (fun q => by
          change Ksum (p q) = graftTuple K i G (e q)
          simp only [e, Equiv.trans_apply, graftTuple_eq_elim_comp_graftEquiv,
            Equiv.apply_symm_apply, Ksum])
        (fun q => xy (p q)) (fun q => graftTupleDep Hfam i x y (e q))
        (fun q => by
          have h := graftTupleDep_heq Hfam i x y (e q)
          have hp : graftEquiv i (e q) = p q := by simp [e]
          rw [hp] at h
          exact h.symm)
    rw [hstep1]
    have hdeg : ∀ q : Fin m',
        graftTupleDep Hfam i x y (e q) ∈
          (FoamCat.Reduced.homComplex Diagram.vacuum ((graftTuple K i G ∘ e) q)).homologicalPiece
            (degSum (p q)) := fun q => by
      have hKeq : (graftTuple K i G ∘ e) q = Ksum (p q) := by
        simp only [Function.comp_apply, e, Equiv.trans_apply,
          graftTuple_eq_elim_comp_graftEquiv, Equiv.apply_symm_apply, Ksum]
      have hheq : HEq (graftTupleDep Hfam i x y (e q)) (xy (p q)) := by
        have h := graftTupleDep_heq Hfam i x y (e q)
        have hp : graftEquiv i (e q) = p q := by simp [e]
        rw [hp] at h
        exact h
      have hmem : xy (p q) ∈
          (FoamCat.Reduced.homComplex Diagram.vacuum (Ksum (p q))).homologicalPiece
            (degSum (p q)) := by
        cases p q with
        | inl j => exact hx j
        | inr a => exact hy a
      have htrans : ∀ {C₁ C₂ : Cx (FoamCat P k Empty)} (hC : C₁ = C₂)
          {v₁ : (FoamCat.Reduced.homComplex Diagram.vacuum C₁).H}
          {v₂ : (FoamCat.Reduced.homComplex Diagram.vacuum C₂).H}
          (_ : HEq v₁ v₂) {d : ℤ},
          v₂ ∈ (FoamCat.Reduced.homComplex Diagram.vacuum C₂).homologicalPiece d →
          v₁ ∈ (FoamCat.Reduced.homComplex Diagram.vacuum C₁).homologicalPiece d := by
        intro C₁ C₂ hC v₁ v₂ hv d hm
        subst hC
        cases eq_of_heq hv
        exact hm
      exact htrans hKeq hheq hmem
    rw [closedSplitKunnethN_perm_comp hT (graftTuple K i G) e (degSum ∘ p)
        (graftTupleDep Hfam i x y) hdeg, map_smul,
      closedSplitKunnethN_subst_ordered hT K i G x y]
    congr 1
    have hsign :
        Lasagna.SignedInputs.signOfPositions (degSum ∘ p) Fin.val (Fin.val ∘ e) =
          Lasagna.SignedInputs.signOfPositions degSum pos (Fin.val ∘ p.symm) := by
      have h1 : (Fin.val : Fin m' → ℕ) = (Fin.val ∘ p.symm) ∘ p := funext fun q => by simp
      have h2 : Fin.val ∘ e = (Fin.val ∘ (graftEquiv i).symm) ∘ p := funext fun q => rfl
      have hstep :
          Lasagna.SignedInputs.signOfPositions (degSum ∘ p) Fin.val (Fin.val ∘ e) =
            Lasagna.SignedInputs.signOfPositions (degSum ∘ p)
              ((Fin.val ∘ p.symm) ∘ p) ((Fin.val ∘ (graftEquiv i).symm) ∘ p) := by
        congr 1
      rw [hstep, signOfPositions_equiv p degSum (Fin.val ∘ p.symm) (Fin.val ∘ (graftEquiv i).symm),
        signOfPositions_symm]
      refine signOfPositions_congr_order degSum (fun u v => ?_) (fun _ _ => Iff.rfl)
      have hmono := strictMono_graftKey_comp_graftEquiv (n := n') (m := m) i
      have hlt : (Fin.val ∘ (graftEquiv i).symm) u < (Fin.val ∘ (graftEquiv i).symm) v ↔
          graftKey i u < graftKey i v := by
        have h' : (graftEquiv i).symm u < (graftEquiv i).symm v ↔
            graftKey i (graftEquiv i ((graftEquiv i).symm u)) <
              graftKey i (graftEquiv i ((graftEquiv i).symm v)) :=
          hmono.lt_iff_lt.symm
        simp only [Equiv.apply_symm_apply] at h'
        exact Fin.lt_def.symm.trans h'
      exact hlt.trans (hpos u v).symm
    rw [hsign]

/-- **Flagship substitution / grafting compatibility** for `closedSplitKunnethN` with
`graftKey i` (definitionally equal to `Filling.graftPosition i`, F l.207–210, 1294–1302). -/
theorem closedSplitKunnethN_subst (hT : Transcendental k P.teeVal)
    {n m m' : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (i : Fin n)
    (G : Fin m → Cx (FoamCat P k Empty))
    (p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m)
    (outer : Fin n → ℤ) (inner : Fin m → ℤ)
    (x : ∀ j : {j : Fin n // j ≠ i},
      (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
    (y : ∀ a : Fin m, (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).H)
    (hx : ∀ j : {j : Fin n // j ≠ i},
      x j ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).homologicalPiece (outer j.val))
    (hy : ∀ a : Fin m,
      y a ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).homologicalPiece (inner a)) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionSubstReindexIso K i G p).hom
        (closedSplitKunnethN hT (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p)
          (PiTensorProduct.tprod k (fun q : Fin m' =>
            sumDep (γ := fun s =>
              (FoamCat.Reduced.homComplex Diagram.vacuum
                (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G s)).H) x y (p q)))) =
      ((Lasagna.SignedInputs.signOfPositions
          (Sum.elim (fun j : {j : Fin n // j ≠ i} => outer j.val) inner)
          (graftKey i) (Fin.val ∘ p.symm) : ℤ) : k) •
        closedSplitKunnethN hT (Function.update K i (disjointUnion G))
          (PiTensorProduct.tprod k
            (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x
              (closedSplitKunnethN hT G (PiTensorProduct.tprod k y)))) :=
  closedSplitKunnethN_subst_of_strictMono hT K i G p outer inner x y hx hy
    (graftKey i) (fun _ _ => Iff.rfl)

/-- Inverse-direction substitution / grafting compatibility matching `A.ev F = ε • A.ev F'`
(F l.207–210, 1294–1302; `LasagnaAlgebra.ev_subst_reindex`). -/
theorem closedSplitKunnethN_subst_inv (hT : Transcendental k P.teeVal)
    {n m m' : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (i : Fin n)
    (G : Fin m → Cx (FoamCat P k Empty))
    (p : Fin m' ≃ {j : Fin n // j ≠ i} ⊕ Fin m)
    (outer : Fin n → ℤ) (inner : Fin m → ℤ)
    (x : ∀ j : {j : Fin n // j ≠ i},
      (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).H)
    (y : ∀ a : Fin m, (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).H)
    (hx : ∀ j : {j : Fin n // j ≠ i},
      x j ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (K j.val)).homologicalPiece (outer j.val))
    (hy : ∀ a : Fin m,
      y a ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (G a)).homologicalPiece (inner a)) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionSubstReindexIso K i G p).inv
        (closedSplitKunnethN hT (Function.update K i (disjointUnion G))
          (PiTensorProduct.tprod k
            (updateDep (fun C => (FoamCat.Reduced.homComplex Diagram.vacuum C).H) i x
              (closedSplitKunnethN hT G (PiTensorProduct.tprod k y))))) =
      ((Lasagna.SignedInputs.signOfPositions
          (Sum.elim (fun j : {j : Fin n // j ≠ i} => outer j.val) inner)
          (graftKey i) (Fin.val ∘ p.symm) : ℤ) : k) •
        closedSplitKunnethN hT (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G ∘ p)
          (PiTensorProduct.tprod k (fun q : Fin m' =>
            sumDep (γ := fun s =>
              (FoamCat.Reduced.homComplex Diagram.vacuum
                (Sum.elim (fun j : {j : Fin n // j ≠ i} => K j.val) G s)).H) x y (p q))) := by
  let ε : ℤˣ := Lasagna.SignedInputs.signOfPositions
    (Sum.elim (fun j : {j : Fin n // j ≠ i} => outer j.val) inner)
    (graftKey i) (Fin.val ∘ p.symm)
  have hsq : ((ε : ℤ) : k) * ((ε : ℤ) : k) = 1 := by
    rcases Int.units_eq_one_or ε with hε | hε <;> rw [hε] <;> simp
  have hfwd := congrArg
    (FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionSubstReindexIso K i G p).inv)
    (closedSplitKunnethN_subst hT K i G p outer inner x y hx hy)
  rw [← LinearMap.comp_apply, ← FoamCat.Reduced.mapFrom_comp,
    (disjointUnionSubstReindexIso K i G p).hom_inv_id, FoamCat.Reduced.mapFrom_id,
    LinearMap.id_apply, map_smul] at hfwd
  have hmul := congrArg (((ε : ℤ) : k) • ·) hfwd
  rw [smul_smul, hsq, one_smul] at hmul
  exact hmul.symm

end SubstitutionField

end ExoticS4.Gl2.Tangle
