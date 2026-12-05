/-
Concrete Reidemeister-II cap and cup foams (paper F l.1272-1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Contraction
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Resolution
public import ExoticS4.Lib.Gl2.Tangle.Local

/-!
# Concrete RII foams

The bigon vertices are identified with subdivided matching webs by explicit foam cylinders.
The cap and cup reuse `circleCap` and `circleCup` from the local calculus. Their complete
colouring matrices, their zero composite, and both cancellations with the actual tensor
saddle differential are proved here, over the equivariant lattice.

The remaining middle-vertex identity and the equivalences in `Two.lean` are separate
obligations. This module introduces no assumed Reidemeister map.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.FoamCat.RII
open Equiv CategoryTheory
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The unexchanged matching with quantum shift `n`. -/
abbrev base (n : ℤ) : FoamCat P k Bool := ⟨Bool, Web.smoothing false, n⟩
/-- The exchanged matching with quantum shift `n`. -/
abbrev exchanged (n : ℤ) : FoamCat P k Bool := ⟨Bool, Web.smoothing true, n⟩
/-- The unexchanged matching and one bare circle, with shift `n`. -/
abbrev circle (n : ℤ) : FoamCat P k Bool :=
  ⟨Option Bool, (Web.smoothing false).addCircle, n⟩
/-- A four-arc bigon resolution with its quantum shift (F l.1272-1283). -/
abbrev resolution (s t : Bool) (n : ℤ) : FoamCat P k Bool :=
  ⟨Bool ⊕ Bool, Web.bigonResolution s t, n⟩

open scoped Web

private theorem comp_webEqHom_val {C E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k C} {W W' : Web C E} (n : ℤ) (h : W = W')
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k C)) :
    (f ≫ eqToHom (congrArg (fun V : Web C E => (⟨E, V, n⟩ : FoamCat P k C)) h)).val =
      f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

private theorem two_subdivision_relabel_val {C E' : Type} [Fintype E'] [DecidableEq E']
    (X : FoamCat P k C) (a : X.E) (b : Option X.E) (e : Option (Option X.E) ≃ E')
    (σ : X.E → Bool) (τ : E' → Bool) :
    ((X.subdivisionIso a).hom ≫ ((X.subdivide a).subdivisionIso b).hom ≫
      (((X.subdivide a).subdivide b).relabelIso e).hom).val σ τ =
      Web.chi (X.web.Adm σ ∧ τ ∘ e =
        Web.extend ((Web.extend (σ a) σ) b) (Web.extend (σ a) σ)) := by
  change (X.web.insertMat a ⬝ ((X.web.subdivide a).insertMat b ⬝
    ((X.web.subdivide a).subdivide b).relabelMat e)) σ τ = _
  rw [Web.insertMat_mul_apply, Web.insertMat_mul_apply]
  by_cases hA : X.web.Adm σ
  · have h1 : (X.web.subdivide a).Adm (Web.extend (σ a) σ) :=
      (Web.subdivide_adm _ _ _).mpr ⟨hA, rfl⟩
    have h2 : ((X.web.subdivide a).subdivide b).Adm
        (Web.extend ((Web.extend (σ a) σ) b) (Web.extend (σ a) σ)) :=
      (Web.subdivide_adm _ _ _).mpr ⟨h1, rfl⟩
    simp [Web.relabelMat, Web.chi, hA, h1, h2]
  · simp [Web.chi, hA]

private theorem subdivision_relabel_val {C E' : Type} [Fintype E'] [DecidableEq E']
    (X : FoamCat P k C) (a : X.E) (e : Option X.E ≃ E')
    (σ : X.E → Bool) (τ : E' → Bool) :
    ((X.subdivisionIso a).hom ≫ ((X.subdivide a).relabelIso e).hom).val σ τ =
      Web.chi (X.web.Adm σ ∧ τ ∘ e = Web.extend (σ a) σ) := by
  change (X.web.insertMat a ⬝ (X.web.subdivide a).relabelMat e) σ τ = _
  rw [Web.insertMat_mul_apply]
  by_cases hA : X.web.Adm σ
  · have h1 : (X.web.subdivide a).Adm (Web.extend (σ a) σ) :=
      (Web.subdivide_adm _ _ _).mpr ⟨hA, rfl⟩
    simp [Web.relabelMat, Web.chi, hA, h1]
  · simp [Web.chi, hA]

private theorem transpose_trans {C : Type} {X Y Z : FoamCat P k C}
    {e : X ≅ Y} {f : Y ≅ Z}
    (he : e.inv.val = e.hom.val.transpose) (hf : f.inv.val = f.hom.val.transpose) :
    (e ≪≫ f).inv.val = (e ≪≫ f).hom.val.transpose := by
  simp only [Iso.trans_inv, Iso.trans_hom, comp_val, Matrix.transpose_mul, he, hf]

private theorem transpose_webEqIso {C E : Type} [Fintype E] [DecidableEq E]
    {W W' : Web C E} (n : ℤ) (h : W = W') :
    (eqToIso (congrArg (fun V : Web C E => (⟨E, V, n⟩ : FoamCat P k C)) h)).inv.val =
      (eqToIso (congrArg (fun V : Web C E => (⟨E, V, n⟩ : FoamCat P k C))
        h)).hom.val.transpose := by
  cases h
  change W.proj = (W.proj : Matrix _ _ R).transpose
  exact (Matrix.diagonal_transpose _).symm

/-- The first bigon vertex is the matching with two subdivisions (F l.1272-1283). -/
def isoA : base (P := P) (k := k) (-1) ≅ resolution false false (-1) :=
  (base (-1)).subdivisionIso false ≪≫ ((base (-1)).subdivide false).subdivisionIso none ≪≫
    (((base (-1)).subdivide false).subdivide none).relabelIso Web.bigonArcEquiv ≪≫
    eqToIso (congrArg (fun W : Web Bool (Bool ⊕ Bool) =>
      (⟨Bool ⊕ Bool, W, -1⟩ : FoamCat P k Bool)) Web.bigonResolution_false_false.symm)

/-- The circle vertex is the matching and circle with one subdivision (F l.1272-1283). -/
def isoB : circle (P := P) (k := k) 0 ≅ resolution true false 0 :=
  (circle 0).subdivisionIso none ≪≫ ((circle 0).subdivide none).relabelIso Web.bigonArcEquiv ≪≫
    eqToIso (congrArg (fun W : Web Bool (Bool ⊕ Bool) =>
      (⟨Bool ⊕ Bool, W, 0⟩ : FoamCat P k Bool)) Web.bigonResolution_true_false.symm)

/-- The surviving bigon vertex is the exchanged matching (F l.1272-1283). -/
def isoC : exchanged (P := P) (k := k) 0 ≅ resolution false true 0 :=
  (exchanged 0).subdivisionIso false ≪≫
    ((exchanged 0).subdivide false).subdivisionIso (some true) ≪≫
    (((exchanged 0).subdivide false).subdivide (some true)).relabelIso Web.bigonArcEquiv ≪≫
    eqToIso (congrArg (fun W : Web Bool (Bool ⊕ Bool) =>
      (⟨Bool ⊕ Bool, W, 0⟩ : FoamCat P k Bool)) Web.bigonResolution_false_true.symm)

/-- The final bigon vertex is the matching with two subdivisions (F l.1272-1283). -/
def isoD : base (P := P) (k := k) 1 ≅ resolution true true 1 :=
  (base 1).subdivisionIso true ≪≫ ((base 1).subdivide true).subdivisionIso (some true) ≪≫
    (((base 1).subdivide true).subdivide (some true)).relabelIso Web.bigonArcEquiv ≪≫
    eqToIso (congrArg (fun W : Web Bool (Bool ⊕ Bool) =>
      (⟨Bool ⊕ Bool, W, 1⟩ : FoamCat P k Bool)) Web.bigonResolution_true_true.symm)

/-- Extend a matching colouring over the first subdivided vertex. -/
def expandA (σ : Bool → Bool) : Bool ⊕ Bool → Bool
  | .inr true => σ true
  | _ => σ false

/-- Extend the matching and circle colouring over the circle vertex. -/
def expandB (σ : Option Bool → Bool) : Bool ⊕ Bool → Bool
  | .inl true => σ (some false)
  | .inr true => σ (some true)
  | _ => σ none

/-- Extend an exchanged matching colouring over the surviving vertex. -/
def expandC (σ : Bool → Bool) : Bool ⊕ Bool → Bool
  | .inl true => σ false
  | .inr false => σ false
  | _ => σ true

/-- Extend a matching colouring over the last subdivided vertex. -/
def expandD (σ : Bool → Bool) : Bool ⊕ Bool → Bool
  | .inl true => σ false
  | _ => σ true

/-- The forward cylinder is the indicator of the extended state. -/
theorem isoA_hom_apply (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (isoA (P := P) (k := k)).hom.val σ τ = Web.chi (τ = expandA σ) := by
  change (((base (-1)).subdivisionIso false).hom ≫
    (((base (-1)).subdivide false).subdivisionIso none).hom ≫
    ((((base (-1)).subdivide false).subdivide none).relabelIso Web.bigonArcEquiv).hom ≫
    eqToHom (congrArg (fun W : Web Bool (Bool ⊕ Bool) =>
      (⟨Bool ⊕ Bool, W, -1⟩ : FoamCat P k Bool))
      Web.bigonResolution_false_false.symm)).val σ τ = _
  erw [← Category.assoc, ← Category.assoc, comp_webEqHom_val, Category.assoc,
    two_subdivision_relabel_val]
  · apply Web.chi_congr
    simp [base, Web.Adm, Web.smoothing, funext_iff, Web.bigonArcEquiv, Web.extend,
      expandA, Sum.forall, Option.forall, and_left_comm, and_assoc]
  · exact Web.bigonResolution_false_false.symm

/-- The forward cylinder is the indicator of the extended state. -/
theorem isoC_hom_apply (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (isoC (P := P) (k := k)).hom.val σ τ = Web.chi (τ = expandC σ) := by
  change (((exchanged 0).subdivisionIso false).hom ≫
    (((exchanged 0).subdivide false).subdivisionIso (some true)).hom ≫
    ((((exchanged 0).subdivide false).subdivide (some true)).relabelIso Web.bigonArcEquiv).hom ≫
    eqToHom (congrArg (fun W : Web Bool (Bool ⊕ Bool) =>
      (⟨Bool ⊕ Bool, W, 0⟩ : FoamCat P k Bool))
      Web.bigonResolution_false_true.symm)).val σ τ = _
  erw [← Category.assoc, ← Category.assoc, comp_webEqHom_val, Category.assoc,
    two_subdivision_relabel_val]
  · apply Web.chi_congr
    simp [exchanged, Web.Adm, Web.smoothing, funext_iff, Web.bigonArcEquiv, Web.extend,
      expandC, Sum.forall, Option.forall, and_left_comm, and_assoc]
  · exact Web.bigonResolution_false_true.symm

/-- The forward cylinder is the indicator of the extended state. -/
theorem isoD_hom_apply (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (isoD (P := P) (k := k)).hom.val σ τ = Web.chi (τ = expandD σ) := by
  change (((base 1).subdivisionIso true).hom ≫
    (((base 1).subdivide true).subdivisionIso (some true)).hom ≫
    ((((base 1).subdivide true).subdivide (some true)).relabelIso Web.bigonArcEquiv).hom ≫
    eqToHom (congrArg (fun W : Web Bool (Bool ⊕ Bool) =>
      (⟨Bool ⊕ Bool, W, 1⟩ : FoamCat P k Bool))
      Web.bigonResolution_true_true.symm)).val σ τ = _
  erw [← Category.assoc, ← Category.assoc, comp_webEqHom_val, Category.assoc,
    two_subdivision_relabel_val]
  · apply Web.chi_congr
    simp [base, Web.Adm, Web.smoothing, funext_iff, Web.bigonArcEquiv, Web.extend,
      expandD, Sum.forall, Option.forall, and_left_comm, and_assoc]
  · exact Web.bigonResolution_true_true.symm

/-- The forward cylinder is the indicator of the extended state. -/
theorem isoB_hom_apply (σ : Option Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (isoB (P := P) (k := k)).hom.val σ τ = Web.chi (τ = expandB σ) := by
  change (((circle 0).subdivisionIso none).hom ≫
    (((circle 0).subdivide none).relabelIso Web.bigonArcEquiv).hom ≫
    eqToHom (congrArg (fun W : Web Bool (Bool ⊕ Bool) =>
      (⟨Bool ⊕ Bool, W, 0⟩ : FoamCat P k Bool))
      Web.bigonResolution_true_false.symm)).val σ τ = _
  erw [← Category.assoc, comp_webEqHom_val, subdivision_relabel_val]
  · apply Web.chi_congr
    simp [circle, Web.Adm, Web.smoothing, funext_iff, Web.bigonArcEquiv,
      Web.extend, expandB, Sum.forall, Option.forall, and_left_comm, and_assoc]
  · exact Web.bigonResolution_true_false.symm

/-- The inverse cylinder is represented by the transpose matrix. -/
theorem isoA_inv_val :
    (isoA (P := P) (k := k)).inv.val = isoA.hom.val.transpose := by
  unfold isoA
  apply transpose_trans
  · rfl
  · apply transpose_trans
    · rfl
    · apply transpose_trans
      · rfl
      · exact transpose_webEqIso (-1) Web.bigonResolution_false_false.symm

/-- The inverse cylinder recovers the unique old state. -/
theorem isoA_inv_apply (σ : Bool ⊕ Bool → Bool) (τ : Bool → Bool) :
    (isoA (P := P) (k := k)).inv.val σ τ = Web.chi (σ = expandA τ) := by
  rw [isoA_inv_val, Matrix.transpose_apply, isoA_hom_apply]

/-- The inverse cylinder is represented by the transpose matrix. -/
theorem isoB_inv_val :
    (isoB (P := P) (k := k)).inv.val = isoB.hom.val.transpose := by
  unfold isoB
  apply transpose_trans
  · rfl
  · apply transpose_trans
    · rfl
    · exact transpose_webEqIso (0) Web.bigonResolution_true_false.symm

/-- The inverse cylinder recovers the unique old state. -/
theorem isoB_inv_apply (σ : Bool ⊕ Bool → Bool) (τ : Option Bool → Bool) :
    (isoB (P := P) (k := k)).inv.val σ τ = Web.chi (σ = expandB τ) := by
  rw [isoB_inv_val, Matrix.transpose_apply, isoB_hom_apply]

/-- The inverse cylinder is represented by the transpose matrix. -/
theorem isoC_inv_val :
    (isoC (P := P) (k := k)).inv.val = isoC.hom.val.transpose := by
  unfold isoC
  apply transpose_trans
  · rfl
  · apply transpose_trans
    · rfl
    · apply transpose_trans
      · rfl
      · exact transpose_webEqIso (0) Web.bigonResolution_false_true.symm

/-- The inverse cylinder recovers the unique old state. -/
theorem isoC_inv_apply (σ : Bool ⊕ Bool → Bool) (τ : Bool → Bool) :
    (isoC (P := P) (k := k)).inv.val σ τ = Web.chi (σ = expandC τ) := by
  rw [isoC_inv_val, Matrix.transpose_apply, isoC_hom_apply]

/-- The inverse cylinder is represented by the transpose matrix. -/
theorem isoD_inv_val :
    (isoD (P := P) (k := k)).inv.val = isoD.hom.val.transpose := by
  unfold isoD
  apply transpose_trans
  · rfl
  · apply transpose_trans
    · rfl
    · apply transpose_trans
      · rfl
      · exact transpose_webEqIso (1) Web.bigonResolution_true_true.symm

/-- The inverse cylinder recovers the unique old state. -/
theorem isoD_inv_apply (σ : Bool ⊕ Bool → Bool) (τ : Bool → Bool) :
    (isoD (P := P) (k := k)).inv.val σ τ = Web.chi (σ = expandD τ) := by
  rw [isoD_inv_val, Matrix.transpose_apply, isoD_hom_apply]

/-- The colours at the two external outgoing cuts. -/
def boundary (σ : Bool ⊕ Bool → Bool) : Bool → Bool
  | false => σ (.inl true)
  | true => σ (.inr true)

/-- Recover the circle colour and boundary colours from the circle vertex. -/
def decodeB (σ : Bool ⊕ Bool → Bool) : Option Bool → Bool
  | none => σ (.inl false)
  | some b => boundary σ b

/-- Decoding an extended circle colouring recovers the original colouring. -/
theorem decodeB_expandB (σ : Option Bool → Bool) : decodeB (expandB σ) = σ := by
  funext p
  rcases p with (_ | (_ | _)) <;> rfl

/-- The first subdivision cylinder preserves the boundary colours. -/
theorem boundary_expandA (σ : Bool → Bool) : boundary (expandA σ) = σ := by
  funext b
  cases b <;> rfl

/-- The last subdivision cylinder preserves the boundary colours. -/
theorem boundary_expandD (σ : Bool → Bool) : boundary (expandD σ) = σ := by
  funext b
  cases b <;> rfl

/-- The admissible circle-vertex colourings are exactly the extended colourings. -/
theorem eq_expandB_decodeB (σ : Bool ⊕ Bool → Bool) :
    σ = expandB (decodeB σ) ↔ (Web.bigonResolution true false).Adm σ := by
  simp [funext_iff, expandB, decodeB, boundary, Web.bigonResolution_adm, Sum.forall,
    eq_comm]

omit [Invertible (2 : R)] in
private theorem death_mul_apply {C E ι : Type} [Fintype E] [DecidableEq E]
    (W : Web C E) (M : Matrix (E → Bool) ι R) (σ : Option E → Bool) (τ : ι) :
    (W.deathMat P ⬝ M) σ τ =
      Web.chi (W.Adm (σ ∘ some)) * (((P.r (σ none))⁻¹ : Rˣ) : R) * M (σ ∘ some) τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ some)]
  · by_cases hA : W.Adm (σ ∘ some) <;> simp_all [Web.deathMat, Web.chi]
  · intro b _ hb
    simp [Web.deathMat, Web.chi, Ne.symm hb]
  · simp

/-- The circle death, reused from the local foam calculus (F l.1279-1280). -/
def cap : circle (P := P) (k := k) 0 ⟶ base (-1) :=
  (base 0).circleCap

/-- The circle birth, reused from the local foam calculus (F l.1279-1280). -/
def cup : base (P := P) (k := k) 1 ⟶ circle 0 :=
  (base 0).circleCup

/-- The concrete RII cap from the circle vertex to the first vertex (F l.1272-1283). -/
def beta : resolution (P := P) (k := k) true false 0 ⟶ resolution false false (-1) :=
  isoB.inv ≫ cap ≫ isoA.hom

/-- The concrete RII cup from the last vertex to the circle vertex (F l.1272-1283). -/
def gamma : resolution (P := P) (k := k) true true 1 ⟶ resolution true false 0 :=
  isoD.inv ≫ cup ≫ isoB.hom

private theorem cap_isoA_apply (σ : Option Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (cap ≫ isoA.hom : circle (P := P) (k := k) 0 ⟶ resolution false false (-1)).val σ τ =
      (((P.r (σ none))⁻¹ : Rˣ) : R) * Web.chi (τ = expandA (σ ∘ some)) := by
  change ((Web.smoothing false).deathMat P ⬝ isoA.hom.val) σ τ = _
  rw [death_mul_apply, isoA_hom_apply]
  simp [Web.Adm, Web.smoothing, Web.chi]

/-- The complete colouring matrix of the RII cap. -/
theorem beta_apply (σ τ : Bool ⊕ Bool → Bool) :
    (beta (P := P) (k := k)).val σ τ =
      Web.chi ((Web.bigonResolution true false).Adm σ) *
        (((P.r (σ (.inl false)))⁻¹ : Rˣ) : R) * Web.chi (τ = expandA (boundary σ)) := by
  change (isoB.inv.val ⬝ (cap ≫ isoA.hom).val) σ τ = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (decodeB σ)]
  · rw [isoB_inv_apply, cap_isoA_apply]
    rw [Web.chi_congr (eq_expandB_decodeB σ)]
    exact (mul_assoc _ _ _).symm
  · intro b _ hb
    have he : σ ≠ expandB b := fun h => hb
      ((congrArg decodeB h).trans (decodeB_expandB b)).symm
    rw [isoB_inv_apply, Web.chi_neg he, zero_mul]
  · simp

private theorem birth_isoB_apply (σ : Bool → Bool) (τ : Bool ⊕ Bool → Bool) :
    (cup ≫ isoB.hom : base (P := P) (k := k) 1 ⟶ resolution true false 0).val σ τ =
      Web.chi ((Web.bigonResolution true false).Adm τ) *
        (((P.r (τ (.inl false)))⁻¹ : Rˣ) : R) * Web.chi (boundary τ = σ) := by
  change ((Web.smoothing false).birthMat P ⬝ isoB.hom.val) σ τ = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (decodeB τ)]
  · rw [isoB_hom_apply, Web.chi_congr (eq_expandB_decodeB τ)]
    change (Web.chi ((Web.smoothing false).Adm σ ∧ boundary τ = σ) *
      (((P.r (τ (.inl false)))⁻¹ : Rˣ) : R)) *
      Web.chi ((Web.bigonResolution true false).Adm τ) = _
    have hA : (Web.smoothing false).Adm σ := by simp [Web.Adm, Web.smoothing]
    by_cases hB : (Web.bigonResolution true false).Adm τ
    · by_cases hr : boundary τ = σ <;> simp [Web.chi, hA, hB, hr]
    · simp [Web.chi, hB]
  · intro b _ hb
    have he : τ ≠ expandB b := fun h => hb
      ((congrArg decodeB h).trans (decodeB_expandB b)).symm
    rw [isoB_hom_apply, Web.chi_neg he, mul_zero]
  · simp

/-- An admissible last-vertex colouring is determined by its boundary colours. -/
theorem eq_expandD_boundary (σ : Bool ⊕ Bool → Bool) :
    σ = expandD (boundary σ) ↔ (Web.bigonResolution true true).Adm σ := by
  simp only [funext_iff, Sum.forall, Bool.forall_bool, expandD, boundary,
    Web.bigonResolution_adm, Bool.not_true]
  aesop

/-- The complete colouring matrix of the RII cup. -/
theorem gamma_apply (σ τ : Bool ⊕ Bool → Bool) :
    (gamma (P := P) (k := k)).val σ τ =
      Web.chi ((Web.bigonResolution true true).Adm σ) *
        Web.chi ((Web.bigonResolution true false).Adm τ) *
        (((P.r (τ (.inl false)))⁻¹ : Rˣ) : R) * Web.chi (boundary τ = boundary σ) := by
  change (isoD.inv.val ⬝ (cup ≫ isoB.hom).val) σ τ = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (boundary σ)]
  · rw [isoD_inv_apply, birth_isoB_apply, Web.chi_congr (eq_expandD_boundary σ)]
    simp only [mul_assoc]
  · intro b _ hb
    have he : σ ≠ expandD b := fun h => hb
      ((congrArg boundary h).trans (boundary_expandD b)).symm
    rw [isoD_inv_apply, Web.chi_neg he, zero_mul]
  · simp

/-- The actual antiparallel crossing complex from the RII skeleton. -/
abbrev antiCx : Cx (FoamCat P k Bool) := bigon posCrossing₀ negCrossing₀

/-- The first split differential of the actual antiparallel complex. -/
def edgeA : resolution (P := P) (k := k) false false (-1) ⟶ resolution true false 0 :=
  (antiCx (P := P) (k := k)).d (false, false) (true, false)

/-- The signed edge from the first vertex to the surviving matching. -/
def edgeB : resolution (P := P) (k := k) false false (-1) ⟶ resolution false true 0 :=
  (antiCx (P := P) (k := k)).d (false, false) (false, true)

/-- The last merge differential of the actual antiparallel complex. -/
def edgeC : resolution (P := P) (k := k) true false 0 ⟶ resolution true true 1 :=
  (antiCx (P := P) (k := k)).d (true, false) (true, true)

/-- The edge from the surviving matching to the last vertex. -/
def edgeD : resolution (P := P) (k := k) false true 0 ⟶ resolution true true 1 :=
  (antiCx (P := P) (k := k)).d (false, true) (true, true)

/-- Compute one differential entry before expanding the planar functors. -/
theorem bigon_d_apply (K L : Cx (FoamCat P k Bool))
    (p q : K.X.ι × L.X.ι) :
    (bigon K L).d p q = (reindex bigonEmb).map
      ((reglue bigonPerm).map ((tensor.tensor K L).d p q)) := rfl

/-- The signed tensor differential at one pair of vertices. -/
theorem tensor_d_apply (K L : Cx (FoamCat P k Bool))
    (p q : K.X.ι × L.X.ι) :
    (tensor.tensor K L).d p q =
      tensor.map (K.d p.1 q.1) ((𝟙 L.X : L.X ⟶ L.X) p.2 q.2) +
      tensor.map (K.sgn p.1 q.1) (L.d p.2 q.2) := rfl

omit [Invertible (2 : R)] in
/-- Disjoint union of diagonal matrices is diagonal on the sum of arc labels. -/
theorem tmul_diagonal {E F : Type} [Fintype E]
    [Fintype F] (f : (E → Bool) → R) (g : (F → Bool) → R) :
    Web.tmul (Matrix.diagonal f) (Matrix.diagonal g) =
      Matrix.diagonal (fun σ : E ⊕ F → Bool => f (σ ∘ Sum.inl) * g (σ ∘ Sum.inr)) := by
  ext σ τ
  have hh : σ = τ ↔ σ ∘ Sum.inl = τ ∘ Sum.inl ∧ σ ∘ Sum.inr = τ ∘ Sum.inr :=
    ⟨fun h => ⟨congrArg (· ∘ Sum.inl) h, congrArg (· ∘ Sum.inr) h⟩,
      fun h => funext fun | .inl x => congrFun h.1 x | .inr x => congrFun h.2 x⟩
  by_cases hl : σ ∘ Sum.inl = τ ∘ Sum.inl <;>
    by_cases hr : σ ∘ Sum.inr = τ ∘ Sum.inr <;>
    simp [Web.tmul, Matrix.diagonal_apply, hh, hl, hr]

/-- The first split has the stated diagonal colouring matrix. -/
theorem edgeA_val :
    (edgeA (P := P) (k := k)).val = Matrix.diagonal (fun σ : Bool ⊕ Bool → Bool =>
      Web.chi ((Web.bigonResolution false false).Adm σ) * (P.r (σ (.inl false)) : R)) := by
  unfold edgeA antiCx
  rw [bigon_d_apply, tensor_d_apply]
  have hL : (negCrossing₀ (P := P) (k := k)).d false false = 0 := rfl
  rw [hL, Pairing.map_zero_right, add_zero, Mat_.id_apply_self]
  change ((Web.bigonResolution false false).proj ⬝
    Web.tmul ((Web.smoothing false).saddleMat P false true) (Web.smoothing false).proj) = _
  simp only [Web.saddleMat, Web.proj, tmul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext σ
  have hW : ∀ ξ : Bool → Bool, (Web.smoothing false).Adm ξ := by
    intro ξ
    simp [Web.Adm, Web.smoothing]
  by_cases hA : (Web.bigonResolution false false).Adm σ
  · have hh := (Web.bigonResolution_adm false false σ).mp hA
    have hc : σ (.inl false) = σ (.inl true) := hh.1.symm.trans hh.2.symm
    simp [Web.chi, hA, hc, hW]
  · simp [Web.chi, hA]

/-- An admissible first-vertex colouring is determined by its boundary colours. -/
theorem eq_expandA_boundary (σ : Bool ⊕ Bool → Bool) :
    σ = expandA (boundary σ) ↔ (Web.bigonResolution false false).Adm σ := by
  simp only [funext_iff, Sum.forall, Bool.forall_bool, expandA, boundary,
    Web.bigonResolution_adm, Bool.not_false]
  aesop

/-- The first saddle followed by the concrete cap is the identity (F l.1272-1283). -/
theorem edgeA_beta : (edgeA ≫ beta : resolution (P := P) (k := k) false false (-1) ⟶
    resolution false false (-1)) = 𝟙 _ := by
  apply hom_ext
  rw [comp_val, edgeA_val, id_val]
  ext σ τ
  rw [Matrix.diagonal_mul, beta_apply]
  by_cases hA : (Web.bigonResolution false false).Adm σ
  · have hh := (Web.bigonResolution_adm false false σ).mp hA
    have hB : (Web.bigonResolution true false).Adm σ :=
      (Web.bigonResolution_adm true false σ).mpr ⟨hh.1, hh.1.symm⟩
    have hs : σ = expandA (boundary σ) := (eq_expandA_boundary σ).mpr hA
    by_cases hστ : σ = τ
    · subst τ
      simp [Web.chi, hA, hB, ← hs, Web.proj_apply_self]
    · simp [Web.chi, hA, hB, ← hs, Ne.symm hστ, Web.proj_apply_ne _ hστ]
  · simp [Web.chi, hA, Web.proj, Matrix.diagonal_apply]

/-- The last merge has the stated diagonal colouring matrix. -/
theorem edgeC_val :
    (edgeC (P := P) (k := k)).val = Matrix.diagonal (fun σ : Bool ⊕ Bool → Bool =>
      Web.chi ((Web.bigonResolution true true).Adm σ) * (P.r (σ (.inr false)) : R)) := by
  unfold edgeC antiCx
  rw [bigon_d_apply, tensor_d_apply]
  have hK : (posCrossing₀ (P := P) (k := k)).d true true = 0 := rfl
  rw [hK, Pairing.map_zero_left, zero_add]
  have hs : (posCrossing₀ (P := P) (k := k)).sgn true true =
      𝟙 ((posCrossing₀ (P := P) (k := k)).X.X true) := by
    change (0 : ℤ).negOnePow • ((𝟙 (posCrossing₀ (P := P) (k := k)).X) true true) = _
    erw [Mat_.id_apply_self]
    simp
  rw [hs]
  change ((Web.bigonResolution true false).proj ⬝
    Web.tmul (Web.smoothing true).proj ((Web.smoothing false).saddleMat P false true)) = _
  simp only [Web.saddleMat, Web.proj, tmul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext σ
  have hW : ∀ (s : Bool) (ξ : Bool → Bool), (Web.smoothing s).Adm ξ := by
    intro s ξ
    simp [Web.Adm, Web.smoothing]
  have he : ((Web.bigonResolution true false).Adm σ ∧ σ (.inr false) = σ (.inr true)) ↔
      (Web.bigonResolution true true).Adm σ := by
    exact ⟨fun h =>
      let hh := (Web.bigonResolution_adm true false σ).mp h.1
      (Web.bigonResolution_adm true true σ).mpr ⟨h.2.symm.trans hh.1, hh.2⟩,
      fun h =>
      let hh := (Web.bigonResolution_adm true true σ).mp h
      ⟨(Web.bigonResolution_adm true false σ).mpr ⟨hh.2.symm, hh.2⟩,
        hh.2.symm.trans hh.1.symm⟩⟩
  have hcchi : (Web.chi ((Web.smoothing false).Adm (σ ∘ Sum.inr) ∧
      (σ ∘ Sum.inr) false = (σ ∘ Sum.inr) true) : R) =
      Web.chi (σ (.inr false) = σ (.inr true)) :=
    Web.chi_congr ⟨fun h => h.2, fun h => ⟨hW false (σ ∘ Sum.inr), h⟩⟩
  rw [Web.chi_pos (hW true (σ ∘ Sum.inl)), hcchi, one_mul]
  change Web.chi ((Web.bigonResolution true false).Adm σ) *
    (Web.chi (σ (.inr false) = σ (.inr true)) * (P.r (σ (.inr false)) : R)) = _
  rw [← mul_assoc, Web.chi_mul_chi, Web.chi_congr he]

/-- The concrete cup followed by the last saddle is the identity (F l.1272-1283). -/
theorem gamma_edgeC : (gamma ≫ edgeC : resolution (P := P) (k := k) true true 1 ⟶
    resolution true true 1) = 𝟙 _ := by
  apply hom_ext
  rw [comp_val, edgeC_val, id_val]
  ext σ τ
  rw [Matrix.mul_diagonal, gamma_apply]
  by_cases hστ : σ = τ
  · subst τ
    by_cases hD : (Web.bigonResolution true true).Adm σ
    · have hh := (Web.bigonResolution_adm true true σ).mp hD
      have hB : (Web.bigonResolution true false).Adm σ :=
        (Web.bigonResolution_adm true false σ).mpr ⟨hh.2.symm, hh.2⟩
      have hc : σ (.inr false) = σ (.inl false) := hh.2.symm
      simp [Web.chi, hD, hB, hc, Web.proj_apply_self]
    · simp [Web.chi, hD, Web.proj_apply_self]
  · by_cases hDs : (Web.bigonResolution true true).Adm σ
    · by_cases hDt : (Web.bigonResolution true true).Adm τ
      · have ho : boundary τ ≠ boundary σ := fun h => hστ
          (((eq_expandD_boundary σ).mpr hDs).trans
            ((congrArg expandD h.symm).trans ((eq_expandD_boundary τ).mpr hDt).symm))
        simp [Web.chi, ho, Web.proj_apply_ne _ hστ]
      · simp [Web.chi, hDt, Web.proj_apply_ne _ hστ]
    · simp [Web.chi, hDs, Web.proj_apply_ne _ hστ]

/-- The sphere relation for the reused circle maps. -/
theorem cup_cap : (cup ≫ cap : base (P := P) (k := k) 1 ⟶ base (-1)) = 0 :=
  (base 0).circleCup_cap

/-- The bigon cup followed by the bigon cap is zero, by the sphere relation. -/
theorem gamma_beta : (gamma ≫ beta : resolution (P := P) (k := k) true true 1 ⟶
    resolution false false (-1)) = 0 := by
  simp only [gamma, beta, ← Category.assoc]
  rw [Category.assoc (isoD.inv ≫ cup) isoB.hom isoB.inv, Iso.hom_inv_id, Category.comp_id,
    Category.assoc isoD.inv cup cap, cup_cap, Limits.comp_zero, Limits.zero_comp]

end ExoticS4.Gl2.Tangle.FoamCat.RII
