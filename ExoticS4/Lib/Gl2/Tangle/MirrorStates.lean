/- States of the mirror image (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramMirror
public import ExoticS4.Lib.Gl2.Tangle.CanonicalPaths

/-!
# States of the mirror image

The mirror image has the same arcs and crossings, with the other smoothing at each crossing. The
isomorphism from the dual complex sends each state to the same colouring, with coefficient one.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open CategoryTheory Equiv FoamCat MovieTool
open scoped Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C C' : Type}

namespace Diagram

/-- The arcs of the first smoothing of the mirror image. -/
def mirrorArc {C : Type} : (D : Diagram P k C) → D.smoothing.E ≃ D.mirror.smoothing.E
  | .flat _ => Equiv.refl _
  | .positive _ _ _ _ => Equiv.refl _
  | .negative _ _ _ _ => Equiv.refl _
  | .tensor D E => D.mirrorArc.sumCongr E.mirrorArc
  | .reglue _ D => D.mirrorArc
  | .close _ D => D.mirrorArc

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The resolution of the mirror image with the same web. -/
def mirrorVertex {C : Type} : (D : Diagram P k C) → D.complex.X.ι ≃ D.mirror.complex.X.ι
  | .flat _ => Equiv.refl _
  | .positive _ _ _ _ => Equiv.boolNot
  | .negative _ _ _ _ => Equiv.boolNot
  | .tensor D E => D.mirrorVertex.prodCongr E.mirrorVertex
  | .reglue _ D => D.mirrorVertex
  | .close _ D => D.mirrorVertex

end Diagram

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

private theorem eqToHom_val {E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {W V : Web C E} {W' : Web C E'} {n m n' : ℤ}
    (h : (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, V, m⟩)
    (g : (⟨E, V, m⟩ : FoamCat P k C) ⟶ ⟨E', W', n'⟩) : (eqToHom h ≫ g).val = g.val := by
  cases h
  rw [eqToHom_refl, Category.id_comp]

private theorem identify_val {E : Type} [Fintype E] [DecidableEq E] {W V : Web C E} {n m : ℤ}
    (h : (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, V, m⟩) (σ τ : E → Bool) :
    (eqToHom h).val σ τ = Web.chi (W.Adm σ ∧ τ = σ) := by
  cases h
  change (Web.proj W : Matrix _ _ R) σ τ = _
  rw [Web.proj, Matrix.diagonal_apply]
  by_cases hs : σ = τ
  · subst hs
    rw [ite_eq_left rfl]
    exact Web.chi_congr (and_iff_left rfl).symm
  · rw [ite_eq_right hs, Web.chi_neg fun g => hs g.2.symm]

/-- The matrix of the isomorphism from the dual complex to the mirror image. -/
theorem Diagram.mirrorIso_val {C : Type} : (D : Diagram P k C) → (i : D.complex.X.ι) →
    (j : D.mirror.complex.X.ι) → (σ : D.smoothing.E → Bool) → (τ : D.mirror.smoothing.E → Bool) →
    (D.mirrorIso.hom.f i j).val (σ ∘ D.arcs i) (τ ∘ D.mirror.arcs j) =
      Web.chi (D.IsState i σ ∧ j = D.mirrorVertex i ∧ τ ∘ D.mirrorArc = σ)
  | .flat X, i, j, σ, τ => by
    have h := (dualFlat (P := P) (k := k) X).matrix_vertex i
    refine (congrFun₂ (congrArg Subtype.val h) σ τ).trans
      ((identify_val (W := X.web) (V := X.web) rfl σ τ).trans (Web.chi_congr ?_))
    exact ⟨fun g => ⟨g.1, rfl, g.2⟩, fun g => ⟨g.1, g.2.2⟩⟩
  | .positive X a b h, i, j, σ, τ => by
    by_cases hj : j = (dualPositive (P := P) (k := k) X h).vertex i
    · subst hj
      have hm := (dualPositive (P := P) (k := k) X h).matrix_vertex i
      refine (congrFun₂ (congrArg Subtype.val hm) _ _).trans ?_
      cases i
      · refine (identify_val (dualPositive_obj X h false) σ τ).trans (Web.chi_congr ?_)
        exact ⟨fun g => ⟨g.1, rfl, g.2⟩, fun g => ⟨g.1, g.2.2⟩⟩
      · refine (identify_val (dualPositive_obj X h true) σ τ).trans (Web.chi_congr ?_)
        exact ⟨fun g => ⟨g.1, rfl, g.2⟩, fun g => ⟨g.1, g.2.2⟩⟩
    · have hz : (dualPositive (P := P) (k := k) X h).matrix i j = 0 :=
        dite_eq_right fun g => hj g.symm
      exact (congrFun₂ (congrArg Subtype.val hz) _ _).trans (Web.chi_neg fun g => hj g.2.1).symm
  | .negative X a b h, i, j, σ, τ => by
    by_cases hj : j = (dualNegative (P := P) (k := k) X h).vertex i
    · subst hj
      have hm := (dualNegative (P := P) (k := k) X h).matrix_vertex i
      refine (congrFun₂ (congrArg Subtype.val hm) _ _).trans ?_
      cases i
      · refine (identify_val (dualNegative_obj X h false) σ τ).trans (Web.chi_congr ?_)
        exact ⟨fun g => ⟨g.1, rfl, g.2⟩, fun g => ⟨g.1, g.2.2⟩⟩
      · refine (identify_val (dualNegative_obj X h true) σ τ).trans (Web.chi_congr ?_)
        exact ⟨fun g => ⟨g.1, rfl, g.2⟩, fun g => ⟨g.1, g.2.2⟩⟩
    · have hz : (dualNegative (P := P) (k := k) X h).matrix i j = 0 :=
        dite_eq_right fun g => hj g.symm
      exact (congrFun₂ (congrArg Subtype.val hz) _ _).trans (Web.chi_neg fun g => hj g.2.1).symm
  | .tensor D E, i, j, σ, τ => by
    have h := (dualTensor D.complex E.complex).matrix_comp
      (FoamCat.tensor.tensorMap D.mirrorIso.hom E.mirrorIso.hom).f i j
    refine (congrFun₂ (congrArg Subtype.val h) _ _).trans ?_
    refine (congrFun₂ (eqToHom_val (dualObj_tensorObj (D.complex.X.X i.1) (E.complex.X.X i.2))
      ((FoamCat.tensor.tensorMap D.mirrorIso.hom E.mirrorIso.hom).f i j)) _ _).trans ?_
    refine (congrArg₂ (· * ·) (D.mirrorIso_val i.1 j.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl))
      (E.mirrorIso_val i.2 j.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr))).trans ?_
    rw [Web.chi_mul_chi]
    refine Web.chi_congr ⟨fun g => ⟨Web.tensor_adm.mpr ⟨g.1.1, g.2.1⟩,
      Prod.ext g.1.2.1 g.2.2.1, funext fun x => ?_⟩, fun g => ?_⟩
    · rcases x with x | x
      · exact congrFun g.1.2.2 x
      · exact congrFun g.2.2.2 x
    · have ha := Web.tensor_adm.mp g.1
      exact ⟨⟨ha.1, congrArg Prod.fst g.2.1, funext fun x => congrFun g.2.2 (.inl x)⟩,
        ha.2, congrArg Prod.snd g.2.1, funext fun x => congrFun g.2.2 (.inr x)⟩
  | .reglue θ D, i, j, σ, τ => (D.mirrorIso_val i j σ τ).trans
      (Web.chi_congr (and_congr_left fun _ => (Web.reglue_adm _).symm))
  | .close f D, i, j, σ, τ => by
    have h := (dualClose f D.complex).matrix_comp
      ((Cx.map (FoamCat.reindex f)).map D.mirrorIso.hom).f i j
    refine (congrFun₂ (congrArg Subtype.val (h.trans (Category.id_comp _))) _ _).trans ?_
    change (((D.complex.X.X i).web.reindex f).proj ⬝ (D.mirrorIso.hom.f i j).val) _ _ = _
    rw [Web.proj, Matrix.diagonal_mul]
    refine (congrArg (_ * ·) (D.mirrorIso_val i j σ τ)).trans ((Web.chi_mul_chi _ _).trans
      (Web.chi_congr ⟨fun g => ⟨g.1, g.2.2⟩, fun g => ⟨g.1, ((Web.reindex_adm _).mp g.1).1, g.2⟩⟩))

namespace Diagram

private theorem sum_val {X Y : FoamCat P k C} {A : Type} (s : Finset A) (φ : A → (X ⟶ Y))
    (σ : X.E → Bool) (τ : Y.E → Bool) : (∑ a ∈ s, φ a).val σ τ = ∑ a ∈ s, (φ a).val σ τ := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- The matrix of a composite, if the entries of `f` in one row are an indicator. -/
private theorem comp_row {E : Diagram P k C} {M N : Mat_ (FoamCat P k C)} (f : M ⟶ E.complex.X)
    (g : E.complex.X ⟶ N) (i : M.ι) (σ : (M.X i).E → Bool) (j : E.complex.X.ι)
    (τ : E.smoothing.E → Bool) (hf : ∀ j' τ', (f i j').val σ (τ' ∘ E.arcs j') =
      Web.chi (j' = j ∧ τ' = τ)) (l : N.ι) (υ : (N.X l).E → Bool) :
    ((f ≫ g) i l).val σ υ = (g j l).val (τ ∘ E.arcs j) υ := by
  classical
  rw [Mat_.comp_apply, sum_val, Finset.sum_eq_single j]
  · rw [FoamCat.comp_val, Matrix.mul_apply, Finset.sum_eq_single (τ ∘ E.arcs j)]
    · rw [hf, Web.chi_pos ⟨rfl, rfl⟩, one_mul]
    · intro ρ _ hρ
      obtain ⟨ρ, rfl⟩ := (E.arcs j).injective.surjective_comp_right ρ
      change (f i j).val σ (ρ ∘ E.arcs j) * _ = 0
      rw [hf, Web.chi_neg fun h => hρ (congrArg (· ∘ E.arcs j) h.2), zero_mul]
    · simp
  · intro j' _ hj
    rw [FoamCat.comp_val, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun ρ _ => ?_
    obtain ⟨ρ, rfl⟩ := (E.arcs j').injective.surjective_comp_right ρ
    change (f i j').val σ (ρ ∘ E.arcs j') * _ = 0
    rw [hf, Web.chi_neg fun h => hj h.1, zero_mul]
  · simp

/-- The matrix of a composite through a dual complex, if the entries of `g` in one column are the
indicator of a state. -/
private theorem comp_column {E : Diagram P k C} {M N : Mat_ (FoamCat P k C)}
    (f : M ⟶ (dualCx E.complex).X) (g : (dualCx E.complex).X ⟶ N) (l : N.ι) (υ : (N.X l).E → Bool)
    (j : E.complex.X.ι) (τ : E.smoothing.E → Bool) (hg : ∀ j' τ', (g j' l).val (τ' ∘ E.arcs j') υ =
      Web.chi (E.IsState j' τ' ∧ j' = j ∧ τ' = τ)) (i : M.ι) (σ : (M.X i).E → Bool) :
    ((f ≫ g) i l).val σ υ = (f i j).val σ (τ ∘ E.arcs j) := by
  classical
  have hρ (j' : E.complex.X.ι) (ρ : (E.complex.X.X j').E → Bool) :
      ρ = (ρ ∘ (E.arcs j').symm) ∘ E.arcs j' := by
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  have hg' (j' : E.complex.X.ι) (ρ : (E.complex.X.X j').E → Bool) : (g j' l).val ρ υ =
      Web.chi (E.IsState j' (ρ ∘ (E.arcs j').symm) ∧ j' = j ∧ ρ ∘ (E.arcs j').symm = τ) :=
    (congrArg (fun ρ => (g j' l).val ρ υ) (hρ j' ρ)).trans (hg j' _)
  have hs : ((f ≫ g) i l).val σ υ = ∑ j' : E.complex.X.ι, (f i j' ≫ g j' l).val σ υ :=
    (congrArg (fun φ => φ.val σ υ) (Mat_.comp_apply f g i l)).trans (sum_val _ _ σ υ)
  refine hs.trans ((Finset.sum_eq_single j (fun j' _ hj => ?_) (by simp)).trans ?_)
  · refine Finset.sum_eq_zero fun ρ _ => ?_
    exact (congrArg (_ * ·) ((hg' j' ρ).trans (Web.chi_neg fun h => hj h.2.1))).trans (mul_zero _)
  · refine (Finset.sum_eq_single (τ ∘ E.arcs j) (fun ρ _ hne => ?_) (by simp)).trans ?_
    · refine (congrArg (_ * ·) ((hg' j ρ).trans (Web.chi_neg fun h => hne ?_))).trans (mul_zero _)
      exact (hρ j ρ).trans (congrArg (· ∘ E.arcs j) h.2.2)
    · by_cases hs : E.IsState j τ
      · exact (congrArg (_ * ·) ((hg j τ).trans (Web.chi_pos ⟨hs, rfl, rfl⟩))).trans (mul_one _)
      · have hz : (f i j).val σ (τ ∘ E.arcs j) = 0 :=
          by_contra fun h => hs ((f i j).property.supported _ _ h).2.1
        exact (congrArg (· * _) hz).trans ((zero_mul _).trans hz.symm)

/-- The entries of the mirror image of a chain map are its entries, transposed. -/
theorem mirrorMap_entry {D E : Diagram P k C} (φ : E.complex ⟶ D.complex)
    {i : D.complex.X.ι} {σ : D.smoothing.E → Bool} (hσ : D.IsState i σ) (j : E.complex.X.ι)
    (τ : E.smoothing.E → Bool) :
    entry (mirrorMap φ).f (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) (E.mirrorVertex j)
      (τ ∘ E.mirrorArc.symm) = entry φ.f j τ i σ := by
  have hc : D.mirrorIso.hom ≫ mirrorMap φ = dualChain φ ≫ E.mirrorIso.hom :=
    D.mirrorIso.hom_inv_id_assoc _
  have h := congrFun₂ (congrArg Subtype.val (congrFun₂ (congrArg Cx.Hom.f hc) i
    (E.mirrorVertex j))) (σ ∘ D.arcs i) ((τ ∘ E.mirrorArc.symm) ∘ E.mirror.arcs _)
  have hl := comp_row D.mirrorIso.hom.f (mirrorMap φ).f i (σ ∘ D.arcs i) (D.mirrorVertex i)
    (σ ∘ D.mirrorArc.symm) (fun j' τ' => by
      rw [D.mirrorIso_val]
      refine Web.chi_congr ⟨fun g => ⟨g.2.1, ?_⟩, fun g => ⟨hσ, g.1, ?_⟩⟩
      · rw [← g.2.2, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
      · rw [g.2, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id])
    (E.mirrorVertex j) ((τ ∘ E.mirrorArc.symm) ∘ E.mirror.arcs _)
  have hr := comp_column (dualChain φ).f E.mirrorIso.hom.f (E.mirrorVertex j)
    ((τ ∘ E.mirrorArc.symm) ∘ E.mirror.arcs _) j τ (fun j' τ' => by
      rw [E.mirrorIso_val, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
      refine Web.chi_congr (and_congr_right fun _ => ⟨fun g => ⟨?_, g.2.symm⟩,
        fun g => ⟨congrArg _ g.1.symm, g.2.symm⟩⟩)
      exact (E.mirrorVertex.injective g.1).symm)
    i (σ ∘ D.arcs i)
  exact hl.symm.trans (h.trans hr)

/-- The entries of the mirror image of an equivalence are those of its inverse, transposed. -/
theorem mirrorEquiv_entry {D E : Diagram P k C} (e : Cx.HEquiv D.complex E.complex)
    {i : D.complex.X.ι} {σ : D.smoothing.E → Bool} (hσ : D.IsState i σ) (j : E.complex.X.ι)
    (τ : E.smoothing.E → Bool) :
    entry (mirrorEquiv e).hom.f (D.mirrorVertex i) (σ ∘ D.mirrorArc.symm) (E.mirrorVertex j)
      (τ ∘ E.mirrorArc.symm) = entry e.inv.f j τ i σ :=
  mirrorMap_entry e.inv hσ j τ

end Diagram
end ExoticS4.Gl2.Tangle
