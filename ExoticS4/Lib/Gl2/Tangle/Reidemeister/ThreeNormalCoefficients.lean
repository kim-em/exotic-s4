/-
Coefficient-one matrices for the common R3 subdivision cylinders (F l.1272–1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNormal

/-!
# Matrices of the common R3 cylinders

Compute the actual birth-saddle cylinders as unique state encodings. These formulas
are inputs to comparing the reduced Schur differentials; no chain equation is assumed.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open Equiv CategoryTheory
open scoped Web
set_option backward.isDefEq.respectTransparency false

/-- Extend boundary colours along the specified successive subdivisions. -/
def normalExtended (leftWord : Bool) (i : Fin 5) :
    (m : ℕ) → (Fin 3 → Bool) → NormalArcs m → Bool
  | 0, σ => σ
  | m + 1, σ => Web.extend (σ (normalSites leftWord i (Fin.ofNat 6 m)))
      (normalExtended leftWord i m σ)

/-- Original boundary arcs keep their colours during every subdivision. -/
theorem normalExtended_old (leftWord : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    (m : ℕ) → (c : Fin 3) → normalExtended leftWord i m σ (normalOld m c) = σ c
  | 0, _ => rfl
  | m + 1, c => normalExtended_old leftWord i σ m c

/-- Every boundary colouring is a state of a three-arc common matching. -/
theorem normalWeb_adm (i : Fin 5) (σ : Fin 3 → Bool) : (normalWeb i).Adm σ :=
  fun p h => (h ⟨p, rfl⟩).elim

/-- The specified colour extension is a state of every subdivision stage. -/
theorem normalExtended_adm (leftWord : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    (m : ℕ) → (normalStage leftWord i m).Adm (normalExtended leftWord i m σ)
  | 0 => normalWeb_adm i σ
  | m + 1 => (Web.subdivide_adm (normalStage leftWord i m)
      (normalOld m (normalSites leftWord i (Fin.ofNat 6 m)))
      (normalExtended leftWord i (m + 1) σ)).mpr
    ⟨normalExtended_adm leftWord i σ m,
      (normalExtended_old leftWord i σ m (normalSites leftWord i (Fin.ofNat 6 m))).symm⟩

/-- A boundary colouring encoded in the actual nine-arc resolution. -/
def normalExpand (leftWord : Bool) (i : Fin 5) (σ : Fin 3 → Bool) : Arcs → Bool :=
  normalExtended leftWord i 6 σ ∘ (normalArcEquiv leftWord i).symm

/-- The encoded colouring pulls back to the specified inserted colours. -/
theorem normalExtended_eq (leftWord : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    normalExtended leftWord i 6 σ = normalExpand leftWord i σ ∘ normalArcEquiv leftWord i :=
  funext fun p => congrArg (normalExtended leftWord i 6 σ)
    ((normalArcEquiv leftWord i).symm_apply_apply p).symm

/-- Number the concrete nine arcs by layer. -/
def normalArcNumber : Arcs → Fin 9
  | .inl (.inl c) => Fin.ofNat 9 c.val
  | .inl (.inr c) => Fin.ofNat 9 (3 + c.val)
  | .inr c => Fin.ofNat 9 (6 + c.val)

/-- The outgoing boundary colour propagated to each concrete arc. -/
def normalColourLabels (leftWord : Bool) (i : Fin 5) (p : Arcs) : Fin 3 :=
  (if leftWord then
    ![![0, 1, 1, 1, 1, 2, 1, 2, 2], ![0, 1, 1, 0, 1, 0, 0, 0, 2],
      ![0, 1, 1, 0, 1, 2, 0, 2, 2], ![0, 1, 0, 0, 1, 0, 0, 1, 2], ![0, 1, 2, 0, 1, 2, 0, 1, 2]]
   else
    ![![0, 1, 0, 0, 1, 1, 1, 1, 2], ![0, 1, 0, 0, 0, 2, 2, 0, 2],
      ![0, 1, 1, 0, 1, 1, 0, 1, 2], ![0, 1, 0, 0, 1, 2, 2, 1, 2], ![0, 1, 2, 0, 1, 2, 0, 1, 2]])
    i (normalArcNumber p)

/-- The finite colour table agrees with every insertion and the verified arc map. -/
theorem normalExtended_labels (leftWord : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    normalExtended leftWord i 6 σ =
      (fun p => σ (normalColourLabels leftWord i p)) ∘ normalArcEquiv leftWord i := by
  decide +revert

/-- The actual cylinder's encoded state has the explicit outgoing-colour formula. -/
theorem normalExpand_eq (leftWord : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    normalExpand leftWord i σ = fun p => σ (normalColourLabels leftWord i p) :=
  (normalArcEquiv leftWord i).surjective.injective_comp_right
    ((normalExtended_eq leftWord i σ).symm.trans (normalExtended_labels leftWord i σ))

/-- The explicit labels retain each of the three outgoing boundary labels. -/
theorem normalColourLabels_out (leftWord : Bool) (i : Fin 5) (c : Fin 3) :
    normalColourLabels leftWord i ((normalResolution leftWord i).out c) = c := by
  decide +revert

/-- Encoding a state preserves its outgoing boundary colouring. -/
theorem normalExpand_boundary (leftWord : Bool) (i : Fin 5) (σ : Fin 3 → Bool) :
    (normalResolution leftWord i).bdOut (normalExpand leftWord i σ) = σ :=
  funext fun c => (congrFun (normalExpand_eq leftWord i σ)
    ((normalResolution leftWord i).out c)).trans
      (congrArg σ (normalColourLabels_out leftWord i c))

/-- Different boundary colourings encode different nine-arc states. -/
theorem normalExpand_injective (leftWord : Bool) (i : Fin 5) :
    Function.Injective (normalExpand leftWord i) :=
  fun σ τ h => (normalExpand_boundary leftWord i σ).symm.trans
    ((congrArg (normalResolution leftWord i).bdOut h).trans
      (normalExpand_boundary leftWord i τ))

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem comp_webEqHom_val {C E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W V : Web C E} (n : ℤ)
    (h : (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, V, n⟩)
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)) : (f ≫ eqToHom h).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

/-- The forward common cylinder has coefficient one precisely on its encoded state. -/
theorem normalCylinder_hom_apply (leftWord : Bool) (i : Fin 5) (n : ℤ)
    (σ : Fin 3 → Bool) (τ : Arcs → Bool) :
    (normalCylinder (P := P) (k := k) leftWord i n).hom.val σ τ =
      Web.chi (τ = normalExpand leftWord i σ) := by
  simp only [normalCylinder, normalStageIso, Iso.trans_hom, Iso.refl_hom,
    Category.id_comp, eqToIso.hom, ← Category.assoc, comp_webEqHom_val]
  simp only [FoamCat.comp_val, FoamCat.subdivisionIso, FoamCat.relabelIso,
    FoamCat.homMk_val, Matrix.mul_assoc, Web.insertMat_mul_apply]
  change Web.chi ((normalStage leftWord i 0).Adm (normalExtended leftWord i 0 σ)) *
      (Web.chi ((normalStage leftWord i 1).Adm (normalExtended leftWord i 1 σ)) *
      (Web.chi ((normalStage leftWord i 2).Adm (normalExtended leftWord i 2 σ)) *
      (Web.chi ((normalStage leftWord i 3).Adm (normalExtended leftWord i 3 σ)) *
      (Web.chi ((normalStage leftWord i 4).Adm (normalExtended leftWord i 4 σ)) *
      (Web.chi ((normalStage leftWord i 5).Adm (normalExtended leftWord i 5 σ)) *
      ((normalStage leftWord i 6).relabelMat (normalArcEquiv leftWord i)
        (normalExtended leftWord i 6 σ) τ)))))) = _
  simp only [Web.relabelMat, normalExtended_adm, Web.chi_pos trivial,
    one_mul, true_and]
  rw [normalExtended_eq]
  exact Web.chi_congr (normalArcEquiv leftWord i).surjective.injective_comp_right.eq_iff

private theorem transpose_trans {C : Type} {X Y Z : FoamCat P k C}
    {e : X ≅ Y} {f : Y ≅ Z}
    (he : e.inv.val = e.hom.val.transpose) (hf : f.inv.val = f.hom.val.transpose) :
    (e ≪≫ f).inv.val = (e ≪≫ f).hom.val.transpose := by
  simp only [Iso.trans_inv, Iso.trans_hom, FoamCat.comp_val, Matrix.transpose_mul, he, hf]

private theorem transpose_webEqIso {C E : Type} [Fintype E] [DecidableEq E]
    {W V : Web C E} (n : ℤ)
    (h : (⟨E, W, n⟩ : FoamCat P k C) = ⟨E, V, n⟩) :
    (eqToIso h).inv.val = (eqToIso h).hom.val.transpose := by
  cases h
  exact (Matrix.diagonal_transpose _).symm

/-- Reversing any initial sequence of subdivisions transposes the cylinder matrix. -/
theorem normalStageIso_inv_val (leftWord : Bool) (i : Fin 5) (n : ℤ) :
    (m : ℕ) → (normalStageIso (P := P) (k := k) leftWord i n m).inv.val =
      (normalStageIso leftWord i n m).hom.val.transpose
  | 0 => (Matrix.diagonal_transpose _).symm
  | m + 1 => transpose_trans (normalStageIso_inv_val leftWord i n m) rfl

/-- The inverse common cylinder is the transpose of its forward matrix. -/
theorem normalCylinder_inv_val (leftWord : Bool) (i : Fin 5) (n : ℤ) :
    (normalCylinder (P := P) (k := k) leftWord i n).inv.val =
      (normalCylinder leftWord i n).hom.val.transpose :=
  transpose_trans (normalStageIso_inv_val leftWord i n 6)
    (transpose_trans rfl (transpose_webEqIso n _))

/-- The inverse cylinder extracts the same encoded state with coefficient one. -/
theorem normalCylinder_inv_apply (leftWord : Bool) (i : Fin 5) (n : ℤ)
    (τ : Arcs → Bool) (σ : Fin 3 → Bool) :
    (normalCylinder (P := P) (k := k) leftWord i n).inv.val τ σ =
      Web.chi (τ = normalExpand leftWord i σ) :=
  (congrArg (fun M => M τ σ) (normalCylinder_inv_val leftWord i n)).trans
    (normalCylinder_hom_apply leftWord i n σ τ)

/-- Left multiplication by the common cylinder evaluates a matrix at its encoded state. -/
theorem normalCylinder_hom_mul_apply {I : Type*} (leftWord : Bool) (i : Fin 5) (n : ℤ)
    (M : Matrix (Arcs → Bool) I R) (σ : Fin 3 → Bool) (τ : I) :
    ((normalCylinder (P := P) (k := k) leftWord i n).hom.val ⬝ M) σ τ =
      M (normalExpand leftWord i σ) τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (normalExpand leftWord i σ)]
  all_goals simp [normalCylinder_hom_apply, Web.chi]

/-- Right multiplication by the inverse cylinder evaluates the other state index. -/
theorem normalCylinder_mul_inv_apply {I : Type*} (leftWord : Bool) (i : Fin 5) (n : ℤ)
    (M : Matrix I (Arcs → Bool) R) (σ : I) (τ : Fin 3 → Bool) :
    (M ⬝ (normalCylinder (P := P) (k := k) leftWord i n).inv.val) σ τ =
      M σ (normalExpand leftWord i τ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (normalExpand leftWord i τ)]
  all_goals simp [normalCylinder_inv_apply, Web.chi]

/-- Conjugating any actual foam by two common cylinders evaluates its matrix at the
encoded source and target states, with no additional pigment factor or sign. -/
theorem normalCylinder_transport_apply (leftWord : Bool) (i j : Fin 5) (n m : ℤ)
    (f : (⟨Arcs, normalResolution leftWord i, n⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Arcs, normalResolution leftWord j, m⟩ : FoamCat P k (Fin 3)))
    (σ τ : Fin 3 → Bool) :
    ((normalCylinder leftWord i n).hom ≫ f ≫ (normalCylinder leftWord j m).inv).val σ τ =
      f.val (normalExpand leftWord i σ) (normalExpand leftWord j τ) :=
  (normalCylinder_hom_mul_apply leftWord i n
    (f.val ⬝ (normalCylinder leftWord j m).inv.val) σ τ).trans
    (normalCylinder_mul_inv_apply leftWord j m f.val (normalExpand leftWord i σ) τ)

/-- Every foam between common three-arc matchings vanishes off the boundary diagonal. -/
theorem normalHom_offDiagonal {i j : Fin 5} {n m : ℤ}
    (f : (⟨Fin 3, normalWeb i, n⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Fin 3, normalWeb j, m⟩ : FoamCat P k (Fin 3)))
    (σ τ : Fin 3 → Bool) (h : σ ≠ τ) : f.val σ τ = 0 :=
  Classical.byContradiction fun hn => h (f.property.supported σ τ hn).2.2.1

open Classical in
/-- Equality of common-matching foams reduces to their eight boundary-colour coefficients. -/
theorem normalHom_ext {i j : Fin 5} {n m : ℤ}
    {f g : (⟨Fin 3, normalWeb i, n⟩ : FoamCat P k (Fin 3)) ⟶
      (⟨Fin 3, normalWeb j, m⟩ : FoamCat P k (Fin 3))}
    (h : ∀ σ : Fin 3 → Bool, f.val σ σ = g.val σ σ) : f = g :=
  FoamCat.hom_ext (funext fun σ => funext fun τ =>
    if he : σ = τ then he ▸ h σ
    else (normalHom_offDiagonal f σ τ he).trans (normalHom_offDiagonal g σ τ he).symm)

end ExoticS4.Gl2.Tangle.ReidemeisterThree
