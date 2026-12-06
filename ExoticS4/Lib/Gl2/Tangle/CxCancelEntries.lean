/- Actual Gaussian map entries (F l.1272–1283). -/
module
public import ExoticS4.Lib.Gl2.Tangle.CxCancel

/-! # Actual entries of Gaussian chain maps
Compute projection and inclusion entries and their restrictions to surviving terms.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Cx
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable {A : Type*} [Category A] [Preadditive A]

/-- The actual indexed Gaussian projection, including its inverse-pivot correction. -/
theorem entryPivot_hom_apply (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t)
    (he : K.d s t = e.hom) (i : K.X.ι) (j : (MatIndex.complement K.X s t).ι) :
    (entryPivot K s t hst ht e he).homotopyEquiv.hom.f i j =
      (𝟙 K.X : K.X ⟶ K.X) i j.val -
        (𝟙 K.X : K.X ⟶ K.X) i t ≫ e.inv ≫ K.d s j.val := by
  rw [SplitPivot.hom_f]
  change (MatIndex.keepOut K.X s t) i j -
      (MatIndex.pointOut K.X t ≫ (Mat_.embedding A).map e.inv ≫ MatIndex.pointIn K.X s ≫
        K.d ≫ MatIndex.keepOut K.X s t) i j = _
  refine congrArg₂ (fun a b => a - b) rfl ?_
  exact (MatIndex.throughPoint_apply s t e.inv (MatIndex.pointOut K.X t)
    (MatIndex.pointIn K.X s ≫ K.d ≫ MatIndex.keepOut K.X s t) i j).trans
      (congrArg (fun f => (𝟙 K.X : K.X ⟶ K.X) i t ≫ e.inv ≫ f)
        (MatIndex.pointIn_comp_keepOut K.X s t K.d PUnit.unit j))

/-- The actual indexed Gaussian inclusion has the dual correction formula. -/
theorem entryPivot_inv_apply (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t)
    (he : K.d s t = e.hom) (i : (MatIndex.complement K.X s t).ι) (j : K.X.ι) :
    (entryPivot K s t hst ht e he).homotopyEquiv.inv.f i j =
      (𝟙 K.X : K.X ⟶ K.X) i.val j -
        K.d i.val t ≫ e.inv ≫ (𝟙 K.X : K.X ⟶ K.X) s j := by
  rw [SplitPivot.inv_f]
  change (MatIndex.keepIn K.X s t) i j -
      (MatIndex.keepIn K.X s t ≫ K.d ≫ MatIndex.pointOut K.X t ≫
        (Mat_.embedding A).map e.inv ≫ MatIndex.pointIn K.X s) i j = _
  refine congrArg₂ (fun a b => a - b) rfl ?_
  simpa only [Category.assoc] using
    (MatIndex.throughPoint_apply s t e.inv
      (MatIndex.keepIn K.X s t ≫ K.d ≫ MatIndex.pointOut K.X t)
      (MatIndex.pointIn K.X s) i j).trans
        (congrArg (fun f => f ≫ e.inv ≫ (𝟙 K.X : K.X ⟶ K.X) s j)
          (MatIndex.keepIn_comp_pointOut K.X s t K.d i PUnit.unit))

/-- A retained source row of the Gaussian projection is the raw identity row. -/
theorem entryPivot_hom_survivor (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t)
    (he : K.d s t = e.hom) (i j : (MatIndex.complement K.X s t).ι) :
    (entryPivot K s t hst ht e he).homotopyEquiv.hom.f i.val j =
      (𝟙 (MatIndex.complement K.X s t) : _ ⟶ _) i j := by
  rw [entryPivot_hom_apply, Mat_.id_apply_of_ne K.X i.val t i.property.2,
    Limits.zero_comp, sub_zero]
  exact (MatIndex.keepIn_comp s t (MatIndex.keepOut K.X s t) i j).symm.trans
    (congrArg (fun f : MatIndex.complement K.X s t ⟶ MatIndex.complement K.X s t => f i j)
      (MatIndex.keepIn_out K.X s t))

/-- A retained target column of the Gaussian inclusion is the raw identity column. -/
theorem entryPivot_inv_survivor (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t)
    (he : K.d s t = e.hom) (i j : (MatIndex.complement K.X s t).ι) :
    (entryPivot K s t hst ht e he).homotopyEquiv.inv.f i j.val =
      (𝟙 (MatIndex.complement K.X s t) : _ ⟶ _) i j := by
  simp only [entryPivot_inv_apply, Mat_.id_apply_of_ne K.X s j.val j.property.1.symm,
    Limits.comp_zero, sub_zero]
  exact (MatIndex.keepIn_comp s t (MatIndex.keepOut K.X s t) i j).symm.trans
    (congrArg (fun f : MatIndex.complement K.X s t ⟶ MatIndex.complement K.X s t => f i j)
      (MatIndex.keepIn_out K.X s t))

/-- A degree-zero composite has one summand when its intermediate degree is unique. -/
theorem comp_apply_unique_degree {K L N : Cx A} (f : K ⟶ L) (g : L ⟶ N)
    (i : K.X.ι) (j : N.X.ι) (s : L.X.ι)
    (hs : ∀ t, L.deg t = K.deg i → t = s) :
    (f ≫ g).f i j = f.f i s ≫ g.f s j := by
  classical
  rw [comp_f, Mat_.comp_apply, Finset.sum_eq_single s]
  · exact fun b _ hb => if hf : f.f i b = 0 then by
      simp only [hf, Limits.zero_comp]
    else (hb (hs b ((f.deg i b hf).trans (add_zero _)))).elim
  · simp

/-- Both Gaussian maps have identity diagonal on every retained summand. -/
theorem entryPivot_diagonal (K : Cx A) (s t : K.X.ι) (hst : s ≠ t)
    (ht : K.deg t = K.deg s + 1) (e : K.X.X s ≅ K.X.X t)
    (he : K.d s t = e.hom) (i : (MatIndex.complement K.X s t).ι) :
    (entryPivot K s t hst ht e he).homotopyEquiv.hom.f i.val i =
        𝟙 ((MatIndex.complement K.X s t).X i) ∧
      (entryPivot K s t hst ht e he).homotopyEquiv.inv.f i i.val =
        𝟙 ((MatIndex.complement K.X s t).X i) :=
  ⟨(entryPivot_hom_survivor K s t hst ht e he i i).trans
      (Mat_.id_apply_self (MatIndex.complement K.X s t) i),
    (entryPivot_inv_survivor K s t hst ht e he i i).trans
      (Mat_.id_apply_self (MatIndex.complement K.X s t) i)⟩

end ExoticS4.Gl2.Tangle.Cx
