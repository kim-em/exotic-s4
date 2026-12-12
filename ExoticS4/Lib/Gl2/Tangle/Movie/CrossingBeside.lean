/- A crossing beside a flat web (F l.1195–1196, 1280–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MorseGeneration
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalReindex

/-!
# A crossing beside a flat web

A saddle in one of two side-by-side webs is a saddle in their union. A crossing beside a flat web
is therefore a single crossing on all the cuts, after a relabelling of arcs and a renumbering of
cuts.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle
open CategoryTheory MovieTool Equiv
open scoped Web

namespace Web
variable {C₁ C₂ E₁ E₂ C E E' : Type} [DecidableEq E₁] [DecidableEq E₂] [DecidableEq E]
  [DecidableEq E']

/-- A saddle in the right summand is a saddle on the union. -/
theorem tensor_surgery_right (W : Web C₁ E₁) (V : Web C₂ E₂) (a b : E₂) :
    (W.tensor V).surgery (.inr a) (.inr b) = W.tensor (V.surgery a b) := by
  refine Web.ext (Equiv.ext fun x => ?_) rfl
  rcases x with x | x
  · exact swap_apply_of_ne_of_ne (a := (Sum.inr a : E₁ ⊕ E₂)) (b := .inr b) Sum.inl_ne_inr
      Sum.inl_ne_inr
  · exact (Sum.inr_injective (α := E₁)).swap_apply a b (V.next x)

/-- Relabelling the arcs commutes with surgery. -/
theorem surgery_relabel (W : Web C E) (e : E ≃ E') (a b : E) :
    (W.surgery a b).relabel e = (W.relabel e).surgery (e a) (e b) := by
  refine Web.ext (Equiv.ext fun x => ?_) rfl
  exact (e.injective.swap_apply a b (W.next (e.symm x))).symm

variable {R : Type} [CommRing R] (P : Pigments R) [Fintype E] [Fintype E'] {B : Type}

omit [DecidableEq E] in
/-- The entries of a saddle after relabelling the arcs and renumbering the cuts. -/
theorem saddleMat_renumber (W : Web C E) (U : Web B E') (f : C ≃ B) (e : E ≃ E')
    (h : W.relabel e = U.reindex f.toEmbedding) {a b : E} {c d : E'} (ha : e a = c) (hb : e b = d)
    {σ τ : E → Bool} (hσ : W.Adm σ) : W.saddleMat P a b σ τ =
      ((U.reindex f.toEmbedding).proj ⬝ U.saddleMat P c d) (σ ∘ e.symm) (τ ∘ e.symm) := by
  subst ha hb
  have h₁ : (U.reindex f.toEmbedding).Adm (σ ∘ e.symm) := by
    rw [← h, relabel_adm, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact hσ
  have h₂ : U.Adm (σ ∘ e.symm) := ((reindex_adm _).mp h₁).1
  rw [proj, Matrix.diagonal_mul, chi_pos h₁, one_mul, saddleMat, saddleMat, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  have he : σ ∘ e.symm = τ ∘ e.symm ↔ σ = τ := e.symm.surjective.injective_comp_right.eq_iff
  by_cases hst : σ = τ
  · rw [ite_eq_left hst, ite_eq_left (he.mpr hst)]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    congr 1
    exact chi_congr (and_congr_left fun _ => iff_of_true hσ h₂)
  · rw [ite_eq_right hst, ite_eq_right fun h => hst (he.mp h)]

omit [DecidableEq E] [DecidableEq E'] [Fintype E] [Fintype E'] [DecidableEq E₁]
  [DecidableEq E₂] in
/-- Disjoint union of a cylinder with a saddle is a saddle. -/
theorem proj_tmul_saddleMat [Fintype E₁] [Fintype E₂] (W : Web C₁ E₁) (V : Web C₂ E₂) (a b : E₂) :
    tmul W.proj (V.saddleMat P a b) = (W.tensor V).saddleMat P (.inr a) (.inr b) := by
  simp only [saddleMat, proj, tmul_diagonal]
  exact congrArg Matrix.diagonal (funext fun σ => by
    simp [tensor_adm, ← chi_mul_chi, mul_assoc])

end Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} {C C₁ C₂ : Type}

namespace FoamCat

/-- The data identifying a web on all the cuts with two side-by-side webs. -/
structure Beside (X : FoamCat P k C) (Y : FoamCat P k C₁) (Z : FoamCat P k C₂)
    (f : C ≃ C₁ ⊕ C₂) where
  /-- The relabelling of the arcs. -/
  arcs : X.E ≃ Y.E ⊕ Z.E
  web : X.web.relabel arcs = (Y.web.tensor Z.web).reindex f.toEmbedding
  shift : X.shift = Y.shift + Z.shift

variable {X : FoamCat P k C} {Y : FoamCat P k C₁} {Z : FoamCat P k C₂} {f : C ≃ C₁ ⊕ C₂}

theorem Beside.object (h : Beside X Y Z f) :
    X.relabel h.arcs = Vertical.renumber f (tensorObj Y Z) := by
  simp only [FoamCat.relabel, Vertical.renumber, tensorObj, h.web, h.shift]

/-- Surgery in the left web. -/
def Beside.surgeryLeft (h : Beside X Y Z f) {a b : X.E} {c d : Y.E} (ha : h.arcs a = .inl c)
    (hb : h.arcs b = .inl d) : Beside (X.surgery a b) (Y.surgery c d) Z f where
  arcs := h.arcs
  web := by
    change (X.web.surgery a b).relabel h.arcs = ((Y.web.surgery c d).tensor Z.web).reindex _
    rw [Web.surgery_relabel, ha, hb, h.web, ← Web.tensor_surgery_left]
    rfl
  shift := by
    change X.shift + 1 = Y.shift + 1 + Z.shift
    rw [h.shift]
    ring

/-- Surgery in the right web. -/
def Beside.surgeryRight (h : Beside X Y Z f) {a b : X.E} {c d : Z.E} (ha : h.arcs a = .inr c)
    (hb : h.arcs b = .inr d) : Beside (X.surgery a b) Y (Z.surgery c d) f where
  arcs := h.arcs
  web := by
    change (X.web.surgery a b).relabel h.arcs = (Y.web.tensor (Z.web.surgery c d)).reindex _
    rw [Web.surgery_relabel, ha, hb, h.web, ← Web.tensor_surgery_right]
    rfl
  shift := by
    change X.shift + 1 = Y.shift + (Z.shift + 1)
    rw [h.shift]
    ring

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The recut given by the relabelling. -/
def Beside.recut (h : Beside X Y Z f) : WebRecut X (Vertical.renumber f (tensorObj Y Z)) :=
  (WebRecut.relabel X h.arcs).then (.identify h.object)

theorem Beside.recut_val (h : Beside X Y Z f) (σ : X.E → Bool) (τ : Y.E ⊕ Z.E → Bool) :
    h.recut.iso.hom.val σ τ = Web.chi (X.web.Adm σ ∧ τ ∘ h.arcs = σ) :=
  Vertical.relabel_val h.arcs h.object σ τ

/-- A saddle in the left web is a saddle on all the cuts. -/
theorem Beside.saddle_left (h : Beside X Y Z f) {a b : X.E} {c d : Y.E} (ha : h.arcs a = .inl c)
    (hb : h.arcs b = .inl d) (hab : a ≠ b) (hcd : c ≠ d) :
    X.saddle hab ≫ (h.surgeryLeft ha hb).recut.iso.hom =
      h.recut.iso.hom ≫ (reindex f.toEmbedding).map (tensor.map (Y.saddle hcd) (𝟙 Z)) :=
  Vertical.relabel_comm (X' := X.surgery a b) (Y := Vertical.renumber f (tensorObj Y Z))
    (Y' := Vertical.renumber f (tensorObj (Y.surgery c d) Z)) h.arcs h.arcs _ _ _ _ h.recut_val
    (h.surgeryLeft ha hb).recut_val fun σ τ hσ =>
      (Web.saddleMat_renumber P X.web (Y.web.tensor Z.web) f h.arcs h.web ha hb hσ).trans
        (congrArg (fun M => (((Y.web.tensor Z.web).reindex f.toEmbedding).proj ⬝ M)
          (σ ∘ h.arcs.symm) (τ ∘ h.arcs.symm)) (Web.saddleMat_tmul_proj Y.web Z.web c d).symm)

/-- A saddle in the right web is a saddle on all the cuts. -/
theorem Beside.saddle_right (h : Beside X Y Z f) {a b : X.E} {c d : Z.E}
    (ha : h.arcs a = .inr c) (hb : h.arcs b = .inr d) (hab : a ≠ b) (hcd : c ≠ d) :
    X.saddle hab ≫ (h.surgeryRight ha hb).recut.iso.hom =
      h.recut.iso.hom ≫ (reindex f.toEmbedding).map (tensor.map (𝟙 Y) (Z.saddle hcd)) :=
  Vertical.relabel_comm (X' := X.surgery a b) (Y := Vertical.renumber f (tensorObj Y Z))
    (Y' := Vertical.renumber f (tensorObj Y (Z.surgery c d))) h.arcs h.arcs _ _ _ _ h.recut_val
    (h.surgeryRight ha hb).recut_val fun σ τ hσ =>
      (Web.saddleMat_renumber P X.web (Y.web.tensor Z.web) f h.arcs h.web ha hb hσ).trans
        (congrArg (fun M => (((Y.web.tensor Z.web).reindex f.toEmbedding).proj ⬝ M)
          (σ ∘ h.arcs.symm) (τ ∘ h.arcs.symm)) (Web.proj_tmul_saddleMat P Y.web Z.web c d).symm)

private theorem left_d {A B : FoamCat P k C₁} (φ : A ⟶ B) (n : ℤ) (Z : FoamCat P k C₂)
    (i j : Bool) : (tensor.tensor (Cx.twoTerm φ n) (Cx.single Z 0)).d (i, ()) (j, ()) =
      tensor.map ((Cx.twoTerm φ n).d i j) (𝟙 Z) := by
  change tensor.map ((Cx.twoTerm φ n).d i j) ((𝟙 (Cx.single Z 0).X : (Cx.single Z 0).X ⟶ _) () ()) +
    tensor.map ((Cx.twoTerm φ n).sgn i j) 0 = _
  rw [Pairing.map_zero_right, add_zero]
  exact congrArg (tensor.map _) (Mat_.id_apply_self _ _)

private theorem right_d {A B : FoamCat P k C₂} (φ : A ⟶ B) (n : ℤ) (Y : FoamCat P k C₁)
    (i j : Bool) : (tensor.tensor (Cx.single Y 0) (Cx.twoTerm φ n)).d ((), i) ((), j) =
      tensor.map (𝟙 Y) ((Cx.twoTerm φ n).d i j) := by
  have hs : (Cx.single Y 0).sgn () () = 𝟙 Y := by
    have hd : (Cx.single Y 0).deg () = 0 := rfl
    simp only [Cx.sgn, hd, Int.negOnePow_zero, one_smul]
    exact Mat_.id_apply_self _ _
  change tensor.map 0 ((𝟙 (Cx.twoTerm φ n).X : (Cx.twoTerm φ n).X ⟶ _) i j) +
    tensor.map ((Cx.single Y 0).sgn () ()) ((Cx.twoTerm φ n).d i j) = _
  rw [Pairing.map_zero_left, zero_add, hs]

/-- The recuts of the two resolutions commute with the saddle in the left web. -/
theorem Beside.left_edge (h : Beside X Y Z f) {a b : X.E} {c d : Y.E} (ha : h.arcs a = .inl c)
    (hb : h.arcs b = .inl d) (hab : a ≠ b) (hcd : c ≠ d) (n : ℤ) :
    (Cx.twoTerm (X.saddle hab) n).d false true ≫ (h.surgeryLeft ha hb).recut.iso.hom =
      h.recut.iso.hom ≫ ((Cx.map (reindex f.toEmbedding)).obj
        (tensor.tensor (Cx.twoTerm (Y.saddle hcd) n) (Cx.single Z 0))).d (false, ()) (true, ()) :=
  (h.saddle_left ha hb hab hcd).trans (congrArg (fun φ => h.recut.iso.hom ≫
    (reindex f.toEmbedding).map φ) (left_d (Y.saddle hcd) n Z false true).symm)

/-- The recuts of the two resolutions commute with the saddle in the right web. -/
theorem Beside.right_edge (h : Beside X Y Z f) {a b : X.E} {c d : Z.E} (ha : h.arcs a = .inr c)
    (hb : h.arcs b = .inr d) (hab : a ≠ b) (hcd : c ≠ d) (n : ℤ) :
    (Cx.twoTerm (X.saddle hab) n).d false true ≫ (h.surgeryRight ha hb).recut.iso.hom =
      h.recut.iso.hom ≫ ((Cx.map (reindex f.toEmbedding)).obj
        (tensor.tensor (Cx.single Y 0) (Cx.twoTerm (Z.saddle hcd) n))).d ((), false) ((), true) :=
  (h.saddle_right ha hb hab hcd).trans (congrArg (fun φ => h.recut.iso.hom ≫
    (reindex f.toEmbedding).map φ) (right_d (Z.saddle hcd) n Y false true).symm)

/-- The other entries of the differential vanish. -/
theorem left_d_zero {A B : FoamCat P k C₁} (φ : A ⟶ B) (n : ℤ) (Z : FoamCat P k C₂)
    (f : C ≃ C₁ ⊕ C₂) (i j : Bool) (h : (Cx.twoTerm φ n).d i j = 0) :
    ((Cx.map (reindex f.toEmbedding)).obj
      (tensor.tensor (Cx.twoTerm φ n) (Cx.single Z 0))).d (i, ()) (j, ()) = 0 := by
  change (reindex f.toEmbedding).map ((tensor.tensor (Cx.twoTerm φ n) (Cx.single Z 0)).d _ _) = 0
  rw [left_d, h, Pairing.map_zero_left, Functor.map_zero]

/-- The other entries of the differential vanish. -/
theorem right_d_zero {A B : FoamCat P k C₂} (φ : A ⟶ B) (n : ℤ) (Y : FoamCat P k C₁)
    (f : C ≃ C₁ ⊕ C₂) (i j : Bool) (h : (Cx.twoTerm φ n).d i j = 0) :
    ((Cx.map (reindex f.toEmbedding)).obj
      (tensor.tensor (Cx.single Y 0) (Cx.twoTerm φ n))).d ((), i) ((), j) = 0 := by
  change (reindex f.toEmbedding).map ((tensor.tensor (Cx.single Y 0) (Cx.twoTerm φ n)).d _ _) = 0
  rw [right_d, h, Pairing.map_zero_right, Functor.map_zero]

/-- A crossing beside a flat web on its right is a crossing on all the cuts. -/
def Beside.crossingLeft (h : Beside X Y Z f) {a b : X.E} {c d : Y.E} (ha : h.arcs a = .inl c)
    (hb : h.arcs b = .inl d) (hab : a ≠ b) (hcd : c ≠ d) (n : ℤ) :
    CubeRecut (Cx.twoTerm (X.saddle hab) n) ((Cx.map (reindex f.toEmbedding)).obj
      (tensor.tensor (Cx.twoTerm (Y.saddle hcd) n) (Cx.single Z 0))) where
  vertex := (Equiv.prodPUnit Bool).symm
  term i := match i with
    | false => h.recut
    | true => (h.surgeryLeft ha hb).recut
  degree i := add_zero _
  edge i j := by
    cases i <;> cases j
    · exact Limits.zero_comp.trans ((congrArg (_ ≫ ·)
        (left_d_zero (Y.saddle hcd) n Z f false false rfl)).trans Limits.comp_zero).symm
    · exact h.left_edge ha hb hab hcd n
    · exact Limits.zero_comp.trans ((congrArg (_ ≫ ·)
        (left_d_zero (Y.saddle hcd) n Z f true false rfl)).trans Limits.comp_zero).symm
    · exact Limits.zero_comp.trans ((congrArg (_ ≫ ·)
        (left_d_zero (Y.saddle hcd) n Z f true true rfl)).trans Limits.comp_zero).symm

/-- A crossing beside a flat web on its left is a crossing on all the cuts. -/
def Beside.crossingRight (h : Beside X Y Z f) {a b : X.E} {c d : Z.E} (ha : h.arcs a = .inr c)
    (hb : h.arcs b = .inr d) (hab : a ≠ b) (hcd : c ≠ d) (n : ℤ) :
    CubeRecut (Cx.twoTerm (X.saddle hab) n) ((Cx.map (reindex f.toEmbedding)).obj
      (tensor.tensor (Cx.single Y 0) (Cx.twoTerm (Z.saddle hcd) n))) where
  vertex := (Equiv.punitProd Bool).symm
  term i := match i with
    | false => h.recut
    | true => (h.surgeryRight ha hb).recut
  degree i := zero_add _
  edge i j := by
    cases i <;> cases j
    · exact Limits.zero_comp.trans ((congrArg (_ ≫ ·)
        (right_d_zero (Z.saddle hcd) n Y f false false rfl)).trans Limits.comp_zero).symm
    · exact h.right_edge ha hb hab hcd n
    · exact Limits.zero_comp.trans ((congrArg (_ ≫ ·)
        (right_d_zero (Z.saddle hcd) n Y f true false rfl)).trans Limits.comp_zero).symm
    · exact Limits.zero_comp.trans ((congrArg (_ ≫ ·)
        (right_d_zero (Z.saddle hcd) n Y f true true rfl)).trans Limits.comp_zero).symm

end FoamCat
end ExoticS4.Gl2.Tangle
