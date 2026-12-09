/- Chain isomorphisms identifying the placed MM15 cubes (BN l.1940–1945; F l.1346–1354). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM15Differential

/-!
# Identification of the placed MM15 cubes with the T2 coordinate complexes

The recut and delooping expansion `recutCube` of each placed MM15 diagram complex
has the exact same summands, homological degrees, and differential matrices as
`braidCube`, `beforeCube`, and `afterCube`. Under these chain isomorphisms, the
actual placed front saddle maps `placedSaddle negativeFirst false` and
`placedSaddle negativeFirst true` coincide with `beforeSaddleMap` and
`afterSaddleMap`.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM15

open CategoryTheory ReidemeisterThree
open scoped Web
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

private theorem matching_hom_ext {p q : Matching}
    {f g : matching (P := P) (k := k) p ⟶ matching q}
    (h : ∀ σ : Fin 3 → Bool, f.val σ σ = g.val σ σ) : f = g := by
  apply FoamCat.hom_ext
  ext σ τ
  by_cases hst : σ = τ
  · subst hst; exact h σ
  · exact (not_not.mp fun hn => hst (f.property.supported σ τ hn).2.2.1).trans
      (not_not.mp fun hn => hst (g.property.supported σ τ hn).2.2.1).symm

private theorem mat_X_eq {A : Type*} {M N : Mat_ A}
    (h : M = N) (a : M.ι) : M.X a = N.X (cast (congrArg Mat_.ι h) a) := by
  cases h
  rfl

private theorem comp_matEqToHom {A : Type*} [Category A] [Preadditive A]
    {X M N : Mat_ A} (h : M = N) (f : X ⟶ M) (x : X.ι) (y : N.ι) :
    (f ≫ eqToHom h) x y =
      f x (cast (congrArg Mat_.ι h).symm y) ≫ eqToHom (by cases h; rfl) := by
  cases h
  exact (congrArg (fun φ : X ⟶ M => φ x y) (Category.comp_id f)).trans
    (Category.comp_id (f x y)).symm

private theorem matEqToHom_comp {A : Type*} [Category A] [Preadditive A]
    {M N Y : Mat_ A} (h : M = N) (g : N ⟶ Y) (x : M.ι) (y : Y.ι) :
    (eqToHom h ≫ g) x y =
      eqToHom (by cases h; rfl) ≫ g (cast (congrArg Mat_.ι h) x) y := by
  cases h
  exact (congrArg (fun φ : M ⟶ Y => φ x y) (Category.id_comp g)).trans
    (Category.id_comp (g x y)).symm

private theorem eqToHom_comp_val_same {C E : Type} [Fintype E] [DecidableEq E]
    {W V : Web C E} {q r : ℤ} {Z : FoamCat P k C}
    (h : (⟨E, W, q⟩ : FoamCat P k C) = ⟨E, V, r⟩)
    (f : (⟨E, V, r⟩ : FoamCat P k C) ⟶ Z) :
    (eqToHom h ≫ f).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.id_comp f)

private theorem comp_eqToHom_val_same {C E : Type} [Fintype E] [DecidableEq E]
    {W V : Web C E} {q r : ℤ} {X : FoamCat P k C}
    (f : X ⟶ (⟨E, W, q⟩ : FoamCat P k C))
    (h : (⟨E, W, q⟩ : FoamCat P k C) = ⟨E, V, r⟩) :
    (f ≫ eqToHom h).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

private theorem pairedCube_vertex (negativeFirst after turned : Bool) (p : Bool × Bool) :
    (pairedCube (P := P) (k := k) negativeFirst after turned).X.X p =
      ⟨StripArcs, placedWeb after turned p.1 p.2, vertexShift turned p⟩ := by
  have hv : placedIndexEquiv (P := P) (k := k) negativeFirst after turned p =
      stripVertex negativeFirst after turned p.1 p.2 := by
    cases negativeFirst <;> cases after <;> rfl
  change ((saddleContext (P := P) (k := k) negativeFirst after).plug
    (.flat (if turned then front after else strip))).complex.X.X
    (placedIndexEquiv negativeFirst after turned p) = _
  rw [hv]
  exact placed_vertex negativeFirst after turned p.1 p.2

private theorem pairedCube_deg (negativeFirst after turned : Bool) (p : Bool × Bool) :
    (pairedCube (P := P) (k := k) negativeFirst after turned).deg p = stripDegree p.1 p.2 := by
  have hv : placedIndexEquiv (P := P) (k := k) negativeFirst after turned p =
      stripVertex negativeFirst after turned p.1 p.2 := by
    cases negativeFirst <;> cases after <;> rfl
  change ((saddleContext (P := P) (k := k) negativeFirst after).plug
    (.flat (if turned then front after else strip))).complex.deg
    (placedIndexEquiv negativeFirst after turned p) = _
  rw [hv]
  exact placed_degree negativeFirst after turned p.1 p.2

private theorem pairedCube_d_eq (negativeFirst after turned : Bool) (u v : Bool × Bool) :
    (stripStageCylinder (P := P) (k := k) after turned u.1 u.2 (vertexShift turned u)).hom ≫
      (eqToIso (pairedCube_vertex negativeFirst after turned u)).inv ≫
      (pairedCube negativeFirst after turned).d u v ≫
      (eqToIso (pairedCube_vertex negativeFirst after turned v)).hom ≫
      (stripStageCylinder after turned v.1 v.2 (vertexShift turned v)).inv =
      recutCrossingEntry negativeFirst after turned u v := by
  cases negativeFirst <;> cases after <;> rfl

private theorem stripMatching_hom_mul {I : Type} (after turned : Bool) (p : Bool × Bool)
    (hf : hasCircle after turned p.1 p.2 = false)
    (M : Matrix (Option (Fin 3) → Bool) I R) (σ : Fin 3 → Bool) (τ : I) :
    (((stripBase (P := P) (k := k) after turned p).subdivisionIso
        (retainedSite (insertionSites after turned p.1 p.2 0) 0) ≪≫
      eqToIso (congrArg (fun W => (⟨NormalArcs 1, W, vertexShift turned p⟩ : FoamCat P k (Fin 3)))
        (show _ = stripStage after turned p.1 p.2 1 by simp [stripStage, hf]))).hom.val ⬝ M)
      σ τ = M (stripInitial after turned p.1 p.2 σ false) τ := by
  simp only [Iso.trans_hom, eqToIso.hom, comp_eqToHom_val_same]
  change ((stripStage after turned p.1 p.2 0).insertMat
      (retainedSite (insertionSites after turned p.1 p.2 0) 0) ⬝ M) σ τ = _
  rw [Web.insertMat_mul_apply]
  have hadm : (stripStage after turned p.1 p.2 0).Adm σ := fun a ha => (ha ⟨a, rfl⟩).elim
  rw [Web.chi_pos hadm, one_mul]
  simp [stripInitial, hf]

private theorem mul_stripMatching_inv {I : Type} (after turned : Bool) (p : Bool × Bool)
    (hf : hasCircle after turned p.1 p.2 = false)
    (M : Matrix I (Option (Fin 3) → Bool) R) (υ : I) (σ : Fin 3 → Bool) :
    (M ⬝ ((stripBase (P := P) (k := k) after turned p).subdivisionIso
        (retainedSite (insertionSites after turned p.1 p.2 0) 0) ≪≫
      eqToIso (congrArg (fun W => (⟨NormalArcs 1, W, vertexShift turned p⟩ : FoamCat P k (Fin 3)))
        (show _ = stripStage after turned p.1 p.2 1 by simp [stripStage, hf]))).inv.val)
      υ σ = M υ (stripInitial after turned p.1 p.2 σ false) := by
  simp only [Iso.trans_inv, eqToIso.inv, eqToHom_comp_val_same]
  let a₀ : Fin 3 := retainedSite (insertionSites after turned p.1 p.2 0) 0
  let W : Web (Fin 3) (Fin 3) := stripStage after turned p.1 p.2 0
  change (∑ ω : Option (Fin 3) → Bool, M υ ω * (W.insertMat a₀).transpose ω σ) = _
  rw [Finset.sum_eq_single (Web.extend (σ a₀) σ)]
  · have hadm : W.Adm σ := fun a ha => (ha ⟨a, rfl⟩).elim
    rw [Matrix.transpose_apply, Web.insertMat, Web.chi_pos ⟨hadm, rfl⟩, mul_one]
    simp [stripInitial, hf, a₀]
  · intro ω _ hω
    simp [Matrix.transpose_apply, Web.insertMat, Web.chi, hω]
  · simp

omit [Invertible (2 : R)] in
private theorem option_sum_extend (σ : Fin 3 → Bool)
    (g : (Option (Fin 3) → Bool) → R)
    (hg : ∀ ω : Option (Fin 3) → Bool, ω ∘ some ≠ σ → g ω = 0) :
    (∑ ω : Option (Fin 3) → Bool, g ω) = ∑ s : Bool, g (Web.extend s σ) := by
  classical
  let S : Finset (Option (Fin 3) → Bool) := Finset.univ.image (fun s : Bool => Web.extend s σ)
  have hsub : (∑ ω : Option (Fin 3) → Bool, g ω) = ∑ ω ∈ S, g ω := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun ω _ hω => ?_).symm
    apply hg ω
    intro hcomp
    apply hω
    refine Finset.mem_image.mpr ⟨ω none, Finset.mem_univ _, ?_⟩
    exact ((Web.eq_extend_iff ω (ω none) σ).mpr ⟨rfl, hcomp⟩).symm
  rw [hsub, Finset.sum_image]
  intro s₁ _ s₂ _ hs
  exact congrFun hs none

private theorem circleCup_mul {I : Type} (after turned : Bool) (p : Bool × Bool)
    (ht : hasCircle after turned p.1 p.2 = true)
    (M : Matrix (Option (Fin 3) → Bool) I R) (σ : Fin 3 → Bool) (τ : I) :
    (((stripBase (P := P) (k := k) after turned p).circleCup ≫
      eqToHom (congrArg (fun W => (⟨NormalArcs 1, W, vertexShift turned p⟩ : FoamCat P k (Fin 3)))
        (show _ = stripStage after turned p.1 p.2 1 by simp [stripStage, ht]))).val ⬝ M)
      σ τ = ∑ s : Bool, circleWeight (P := P) s false *
        M (stripInitial after turned p.1 p.2 σ s) τ := by
  rw [comp_eqToHom_val_same, Matrix.mul_apply]
  have hzero : ∀ ω : Option (Fin 3) → Bool, ω ∘ some ≠ σ →
      (stripBase (P := P) (k := k) after turned p).circleCup.val σ ω * M ω τ = 0 := by
    intro ω hω
    have h0 : (stripBase (P := P) (k := k) after turned p).circleCup.val σ ω = 0 := by
      change ((stripBase (P := P) (k := k) after turned p).web.birthMat P) σ ω = 0
      simp [Web.birthMat, Web.chi, hω]
    rw [h0, zero_mul]
  rw [option_sum_extend σ _ hzero]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hw := circleCup_weight (P := P) (k := k)
    (stripPerm after turned p.1 p.2, vertexShift turned p) σ s false
  simpa [stripInitial, ht, vertexShift] using congrArg (· * M _ τ) hw

private theorem circleDotCup_mul {I : Type} (after turned : Bool) (p : Bool × Bool)
    (ht : hasCircle after turned p.1 p.2 = true)
    (M : Matrix (Option (Fin 3) → Bool) I R) (σ : Fin 3 → Bool) (τ : I) :
    (((stripBase (P := P) (k := k) after turned p).circleDotCup ≫
      eqToHom (congrArg (fun W => (⟨NormalArcs 1, W, vertexShift turned p⟩ : FoamCat P k (Fin 3)))
        (show _ = stripStage after turned p.1 p.2 1 by simp [stripStage, ht]))).val ⬝ M)
      σ τ = ∑ s : Bool, circleWeight (P := P) s true *
        M (stripInitial after turned p.1 p.2 σ s) τ := by
  rw [comp_eqToHom_val_same, Matrix.mul_apply]
  have hzero : ∀ ω : Option (Fin 3) → Bool, ω ∘ some ≠ σ →
      (stripBase (P := P) (k := k) after turned p).circleDotCup.val σ ω * M ω τ = 0 := by
    intro ω hω
    have h0 : (stripBase (P := P) (k := k) after turned p).circleDotCup.val σ ω = 0 := by
      change ((stripBase (P := P) (k := k) after turned p).web.birthMat P ⬝
        (stripBase (P := P) (k := k) after turned p).web.addCircle.dotMat P none) σ ω = 0
      simp [Web.dotMat, Matrix.mul_diagonal, Web.birthMat, Web.chi, hω]
    rw [h0, zero_mul]
  rw [option_sum_extend σ _ hzero]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hw := circleCup_weight (P := P) (k := k)
    (stripPerm after turned p.1 p.2, vertexShift turned p) σ s true
  simpa [stripInitial, ht, vertexShift] using congrArg (· * M _ τ) hw

private theorem mul_circleDotCap {I : Type} (after turned : Bool) (p : Bool × Bool)
    (ht : hasCircle after turned p.1 p.2 = true)
    (M : Matrix I (Option (Fin 3) → Bool) R) (υ : I) (σ : Fin 3 → Bool) :
    (M ⬝ (eqToHom (congrArg
        (fun W => (⟨NormalArcs 1, W, vertexShift turned p⟩ : FoamCat P k (Fin 3)))
        (show _ = stripStage after turned p.1 p.2 1 by simp [stripStage, ht])).symm ≫
      (stripBase (P := P) (k := k) after turned p).circleDotCap).val)
      υ σ = ∑ t : Bool, M υ (stripInitial after turned p.1 p.2 σ t) *
        circleWeight (P := P) t true := by
  rw [eqToHom_comp_val_same]
  change (∑ ω : Option (Fin 3) → Bool,
    M υ ω * (stripBase (P := P) (k := k) after turned p).circleDotCap.val ω σ) = _
  have hzero : ∀ ω : Option (Fin 3) → Bool, ω ∘ some ≠ σ →
      M υ ω * (stripBase (P := P) (k := k) after turned p).circleDotCap.val ω σ = 0 := by
    intro ω hω
    have h0 : (stripBase (P := P) (k := k) after turned p).circleDotCap.val ω σ = 0 := by
      change ((stripBase (P := P) (k := k) after turned p).web.addCircle.dotMat P none ⬝
        (stripBase (P := P) (k := k) after turned p).web.deathMat P) ω σ = 0
      simp [Web.dotMat, Matrix.diagonal_mul, Web.deathMat, Web.chi, hω]
    rw [h0, mul_zero]
  rw [option_sum_extend σ _ hzero]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hw := circleCap_weight (P := P) (k := k)
    (stripPerm after turned p.1 p.2, vertexShift turned p) σ t false
  simpa [stripInitial, ht, vertexShift] using congrArg (M υ _ * ·) hw

private theorem mul_circleCap {I : Type} (after turned : Bool) (p : Bool × Bool)
    (ht : hasCircle after turned p.1 p.2 = true)
    (M : Matrix I (Option (Fin 3) → Bool) R) (υ : I) (σ : Fin 3 → Bool) :
    (M ⬝ (eqToHom (congrArg
        (fun W => (⟨NormalArcs 1, W, vertexShift turned p⟩ : FoamCat P k (Fin 3)))
        (show _ = stripStage after turned p.1 p.2 1 by simp [stripStage, ht])).symm ≫
      (stripBase (P := P) (k := k) after turned p).circleCap).val)
      υ σ = ∑ t : Bool, M υ (stripInitial after turned p.1 p.2 σ t) *
        circleWeight (P := P) t false := by
  rw [eqToHom_comp_val_same]
  change (∑ ω : Option (Fin 3) → Bool,
    M υ ω * (stripBase (P := P) (k := k) after turned p).circleCap.val ω σ) = _
  have hzero : ∀ ω : Option (Fin 3) → Bool, ω ∘ some ≠ σ →
      M υ ω * (stripBase (P := P) (k := k) after turned p).circleCap.val ω σ = 0 := by
    intro ω hω
    have h0 : (stripBase (P := P) (k := k) after turned p).circleCap.val ω σ = 0 := by
      change ((stripBase (P := P) (k := k) after turned p).web.deathMat P) ω σ = 0
      simp [Web.deathMat, Web.chi, hω]
    rw [h0, mul_zero]
  rw [option_sum_extend σ _ hzero]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hw := circleCap_weight (P := P) (k := k)
    (stripPerm after turned p.1 p.2, vertexShift turned p) σ t true
  simpa [stripInitial, ht, vertexShift] using congrArg (M υ _ * ·) hw

private theorem stripFamily_eq_noCircle (after turned : Bool) (p : Bool × Bool)
    (hf : hasCircle after turned p.1 p.2 = false) :
    stripFamily (P := P) (k := k) after turned p =
      (Mat_.embedding (FoamCat P k (Fin 3))).obj (stripBase after turned p) := by
  simp [stripFamily, hf]

private theorem stripFamily_eq_circle (after turned : Bool) (p : Bool × Bool)
    (ht : hasCircle after turned p.1 p.2 = true) :
    stripFamily (P := P) (k := k) after turned p = (stripBase after turned p).circlePair := by
  simp [stripFamily, ht]

private theorem stripFamily_X_noCircle (after turned : Bool) (p : Bool × Bool)
    (hf : hasCircle after turned p.1 p.2 = false)
    (a : (stripFamily (P := P) (k := k) after turned p).ι) :
    (stripFamily (P := P) (k := k) after turned p).X a = stripBase after turned p :=
  mat_X_eq (stripFamily_eq_noCircle after turned p hf) a

private theorem stripFamily_X_circle (after turned : Bool) (p : Bool × Bool)
    (ht : hasCircle after turned p.1 p.2 = true)
    (a : (stripFamily (P := P) (k := k) after turned p).ι) :
    (stripFamily (P := P) (k := k) after turned p).X a =
      (stripBase after turned p).circlePair.X
        (cast (congrArg Mat_.ι (stripFamily_eq_circle after turned p ht)) a) :=
  mat_X_eq (stripFamily_eq_circle after turned p ht) a

private theorem stripFamilyIso_inv_noCircle (negativeFirst after turned : Bool) (p : Bool × Bool)
    (hf : hasCircle after turned p.1 p.2 = false)
    (a : (stripFamily (P := P) (k := k) after turned p).ι) :
    (stripFamilyIso (P := P) (k := k) negativeFirst after turned p).inv a PUnit.unit =
      eqToHom (stripFamily_X_noCircle after turned p hf a) ≫
        (stripMatchingCylinder after turned p.1 p.2 (vertexShift turned p) hf).hom ≫
        (eqToIso (pairedCube_vertex negativeFirst after turned p)).inv := by
  have hne : ¬hasCircle after turned p.1 p.2 = true := by simp [hf]
  unfold stripFamilyIso
  rw [dite_eq_right hne]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc]
  rw [matEqToHom_comp]
  simp only [Mat_.comp_apply, Fintype.sum_unique, Mat_.embedding]
  rfl

private theorem stripFamilyIso_hom_noCircle (negativeFirst after turned : Bool) (p : Bool × Bool)
    (hf : hasCircle after turned p.1 p.2 = false)
    (a : (stripFamily (P := P) (k := k) after turned p).ι) :
    (stripFamilyIso (P := P) (k := k) negativeFirst after turned p).hom PUnit.unit a =
      (eqToIso (pairedCube_vertex negativeFirst after turned p)).hom ≫
        (stripMatchingCylinder after turned p.1 p.2 (vertexShift turned p) hf).inv ≫
        eqToHom (stripFamily_X_noCircle after turned p hf a).symm := by
  have hne : ¬hasCircle after turned p.1 p.2 = true := by simp [hf]
  unfold stripFamilyIso
  rw [dite_eq_right hne]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom]
  rw [← Category.assoc, comp_matEqToHom]
  simp only [Mat_.comp_apply, Fintype.sum_unique, Mat_.embedding, Category.assoc]
  rfl

private theorem stripFamilyIso_inv_circle (negativeFirst after turned : Bool) (p : Bool × Bool)
    (ht : hasCircle after turned p.1 p.2 = true)
    (a : (stripFamily (P := P) (k := k) after turned p).ι) :
    let b : Bool := cast (congrArg Mat_.ι (stripFamily_eq_circle after turned p ht)) a
    (stripFamilyIso (P := P) (k := k) negativeFirst after turned p).inv a PUnit.unit =
      eqToHom (stripFamily_X_circle after turned p ht a) ≫
        (stripBase after turned p).delooping.inv b PUnit.unit ≫
        (stripCircleCylinder after turned p.1 p.2 (vertexShift turned p) ht).hom ≫
        (eqToIso (pairedCube_vertex negativeFirst after turned p)).inv := by
  intro b
  unfold stripFamilyIso
  rw [dite_eq_left ht]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, eqToIso.inv, Category.assoc]
  rw [matEqToHom_comp]
  simp only [Mat_.comp_apply, Fintype.sum_unique, Mat_.embedding]
  rfl

private theorem stripFamilyIso_hom_circle (negativeFirst after turned : Bool) (p : Bool × Bool)
    (ht : hasCircle after turned p.1 p.2 = true)
    (a : (stripFamily (P := P) (k := k) after turned p).ι) :
    let b : Bool := cast (congrArg Mat_.ι (stripFamily_eq_circle after turned p ht)) a
    (stripFamilyIso (P := P) (k := k) negativeFirst after turned p).hom PUnit.unit a =
      (eqToIso (pairedCube_vertex negativeFirst after turned p)).hom ≫
        (stripCircleCylinder after turned p.1 p.2 (vertexShift turned p) ht).inv ≫
        (stripBase after turned p).delooping.hom PUnit.unit b ≫
        eqToHom (stripFamily_X_circle after turned p ht a).symm := by
  intro b
  unfold stripFamilyIso
  rw [dite_eq_left ht]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, eqToIso.hom]
  rw [← Category.assoc, ← Category.assoc, comp_matEqToHom]
  simp only [Mat_.comp_apply, Fintype.sum_unique, Mat_.embedding, Category.assoc]
  rfl

private theorem transport_entry_noCircle_noCircle
    (negativeFirst after turned after' turned' : Bool) (u v : Bool × Bool)
    (hu : hasCircle after turned u.1 u.2 = false)
    (hv : hasCircle after' turned' v.1 v.2 = false)
    (a : (stripFamily (P := P) (k := k) after turned u).ι)
    (b : (stripFamily (P := P) (k := k) after' turned' v).ι)
    {M₁ M₂ : Matching}
    (h₁ : (stripFamily (P := P) (k := k) after turned u).X a = matching M₁)
    (h₂ : (stripFamily (P := P) (k := k) after' turned' v).X b = matching M₂)
    (f : (pairedCube (P := P) (k := k) negativeFirst after turned).X.X u ⟶
      (pairedCube negativeFirst after' turned').X.X v)
    (σ : Fin 3 → Bool) :
    let F :=
      (stripStageCylinder (P := P) (k := k) after turned u.1 u.2 (vertexShift turned u)).hom ≫
      (eqToIso (pairedCube_vertex negativeFirst after turned u)).inv ≫ f ≫
      (eqToIso (pairedCube_vertex negativeFirst after' turned' v)).hom ≫
      (stripStageCylinder after' turned' v.1 v.2 (vertexShift turned' v)).inv
    ((eqToIso h₁).inv ≫
      ((stripFamilyIso negativeFirst after turned u).inv a PUnit.unit ≫ f ≫
        (stripFamilyIso negativeFirst after' turned' v).hom PUnit.unit b) ≫
      (eqToIso h₂).hom).val σ σ =
      F.val (stripInitial after turned u.1 u.2 σ false)
        (stripInitial after' turned' v.1 v.2 σ false) := by
  intro F
  rw [stripFamilyIso_inv_noCircle negativeFirst after turned u hu a,
    stripFamilyIso_hom_noCircle negativeFirst after' turned' v hv b]
  let lhs := ((stripBase (P := P) (k := k) after turned u).subdivisionIso
      (retainedSite (insertionSites after turned u.1 u.2 0) 0) ≪≫
    eqToIso (congrArg (fun W => (⟨NormalArcs 1, W, vertexShift turned u⟩ : FoamCat P k (Fin 3)))
      (show _ = stripStage after turned u.1 u.2 1 by simp [stripStage, hu]))).hom
  let rhs := ((stripBase (P := P) (k := k) after' turned' v).subdivisionIso
      (retainedSite (insertionSites after' turned' v.1 v.2 0) 0) ≪≫
    eqToIso (congrArg (fun W => (⟨NormalArcs 1, W, vertexShift turned' v⟩ : FoamCat P k (Fin 3)))
      (show _ = stripStage after' turned' v.1 v.2 1 by simp [stripStage, hv]))).inv
  have heL : matching (P := P) (k := k) M₁ = stripBase after turned u :=
    h₁.symm.trans (stripFamily_X_noCircle after turned u hu a)
  have heR : stripBase (P := P) (k := k) after' turned' v = matching M₂ :=
    (stripFamily_X_noCircle after' turned' v hv b).symm.trans h₂
  have hrew : (eqToIso h₁).inv ≫
      ((eqToHom (stripFamily_X_noCircle after turned u hu a) ≫
        (stripMatchingCylinder after turned u.1 u.2 (vertexShift turned u) hu).hom ≫
        (eqToIso (pairedCube_vertex negativeFirst after turned u)).inv) ≫ f ≫
        ((eqToIso (pairedCube_vertex negativeFirst after' turned' v)).hom ≫
          (stripMatchingCylinder after' turned' v.1 v.2 (vertexShift turned' v) hv).inv ≫
          eqToHom (stripFamily_X_noCircle after' turned' v hv b).symm)) ≫
      (eqToIso h₂).hom =
      eqToHom heL ≫ ((lhs ≫ F ≫ rhs) ≫ eqToHom heR) := by
    simp only [lhs, rhs, F, stripMatchingCylinder, Iso.trans_hom, Iso.trans_inv,
      eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      vertexShift]
  rw [hrew, eqToHom_comp_val_same heL, comp_eqToHom_val_same _ heR,
    FoamCat.comp_val, stripMatching_hom_mul after turned u hu,
    FoamCat.comp_val, mul_stripMatching_inv after' turned' v hv]

private theorem circle_noCircle_step (after turned after' turned' : Bool) (u v : Bool × Bool)
    (hu : hasCircle after turned u.1 u.2 = true)
    (hv : hasCircle after' turned' v.1 v.2 = false)
    (aB : Bool) {M₁ M₂ : Matching}
    (heL : matching (P := P) (k := k) M₁ = (stripBase after turned u).circlePair.X aB)
    (heR : stripBase (P := P) (k := k) after' turned' v = matching M₂)
    (F : stripStageObj (P := P) (k := k) after turned u.1 u.2 (vertexShift turned u) 1 ⟶
      stripStageObj after' turned' v.1 v.2 (vertexShift turned' v) 1)
    (σ : Fin 3 → Bool) :
    let lhs := (stripBase (P := P) (k := k) after turned u).delooping.inv aB PUnit.unit ≫
      eqToHom (congrArg (fun W => (⟨NormalArcs 1, W, vertexShift turned u⟩ : FoamCat P k (Fin 3)))
        (show _ = stripStage after turned u.1 u.2 1 by simp [stripStage, hu]))
    let rhs := ((stripBase (P := P) (k := k) after' turned' v).subdivisionIso
        (retainedSite (insertionSites after' turned' v.1 v.2 0) 0) ≪≫
      eqToIso (congrArg (fun W => (⟨NormalArcs 1, W, vertexShift turned' v⟩ : FoamCat P k (Fin 3)))
        (show _ = stripStage after' turned' v.1 v.2 1 by simp [stripStage, hv]))).inv
    (eqToHom heL ≫ ((lhs ≫ F ≫ rhs) ≫ eqToHom heR)).val σ σ =
      ∑ s : Bool, circleWeight (P := P) s aB *
        F.val (stripInitial after turned u.1 u.2 σ s)
          (stripInitial after' turned' v.1 v.2 σ false) := by
  intro lhs rhs
  cases aB with
  | false =>
    rw [eqToHom_comp_val_same heL, comp_eqToHom_val_same _ heR, FoamCat.comp_val]
    change (((stripBase (P := P) (k := k) after turned u).circleCup ≫ eqToHom _).val ⬝
      (F ≫ rhs).val) σ σ = _
    rw [circleCup_mul after turned u hu]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [FoamCat.comp_val, mul_stripMatching_inv after' turned' v hv]
  | true =>
    rw [eqToHom_comp_val_same heL, comp_eqToHom_val_same _ heR, FoamCat.comp_val]
    change (((stripBase (P := P) (k := k) after turned u).circleDotCup ≫ eqToHom _).val ⬝
      (F ≫ rhs).val) σ σ = _
    rw [circleDotCup_mul after turned u hu]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [FoamCat.comp_val, mul_stripMatching_inv after' turned' v hv]

private theorem transport_entry_circle_noCircle
    (negativeFirst after turned after' turned' : Bool) (u v : Bool × Bool)
    (hu : hasCircle after turned u.1 u.2 = true)
    (hv : hasCircle after' turned' v.1 v.2 = false)
    (a : (stripFamily (P := P) (k := k) after turned u).ι)
    (b : (stripFamily (P := P) (k := k) after' turned' v).ι)
    {M₁ M₂ : Matching}
    (h₁ : (stripFamily (P := P) (k := k) after turned u).X a = matching M₁)
    (h₂ : (stripFamily (P := P) (k := k) after' turned' v).X b = matching M₂)
    (f : (pairedCube (P := P) (k := k) negativeFirst after turned).X.X u ⟶
      (pairedCube negativeFirst after' turned').X.X v)
    (σ : Fin 3 → Bool) :
    let F :=
      (stripStageCylinder (P := P) (k := k) after turned u.1 u.2 (vertexShift turned u)).hom ≫
      (eqToIso (pairedCube_vertex negativeFirst after turned u)).inv ≫ f ≫
      (eqToIso (pairedCube_vertex negativeFirst after' turned' v)).hom ≫
      (stripStageCylinder after' turned' v.1 v.2 (vertexShift turned' v)).inv
    let aB : Bool := cast (congrArg Mat_.ι (stripFamily_eq_circle after turned u hu)) a
    ((eqToIso h₁).inv ≫
      ((stripFamilyIso negativeFirst after turned u).inv a PUnit.unit ≫ f ≫
        (stripFamilyIso negativeFirst after' turned' v).hom PUnit.unit b) ≫
      (eqToIso h₂).hom).val σ σ =
      ∑ s : Bool, circleWeight (P := P) s aB *
        F.val (stripInitial after turned u.1 u.2 σ s)
          (stripInitial after' turned' v.1 v.2 σ false) := by
  intro F aB
  rw [stripFamilyIso_inv_circle negativeFirst after turned u hu a,
    stripFamilyIso_hom_noCircle negativeFirst after' turned' v hv b]
  let lhs := (stripBase (P := P) (k := k) after turned u).delooping.inv aB PUnit.unit ≫
    eqToHom (congrArg (fun W => (⟨NormalArcs 1, W, vertexShift turned u⟩ : FoamCat P k (Fin 3)))
      (show _ = stripStage after turned u.1 u.2 1 by simp [stripStage, hu]))
  let rhs := ((stripBase (P := P) (k := k) after' turned' v).subdivisionIso
      (retainedSite (insertionSites after' turned' v.1 v.2 0) 0) ≪≫
    eqToIso (congrArg (fun W => (⟨NormalArcs 1, W, vertexShift turned' v⟩ : FoamCat P k (Fin 3)))
      (show _ = stripStage after' turned' v.1 v.2 1 by simp [stripStage, hv]))).inv
  have heL : matching (P := P) (k := k) M₁ = (stripBase after turned u).circlePair.X aB :=
    h₁.symm.trans (stripFamily_X_circle after turned u hu a)
  have heR : stripBase (P := P) (k := k) after' turned' v = matching M₂ :=
    (stripFamily_X_noCircle after' turned' v hv b).symm.trans h₂
  have hrew : (eqToIso h₁).inv ≫
      ((eqToHom (stripFamily_X_circle after turned u hu a) ≫
        (stripBase after turned u).delooping.inv aB PUnit.unit ≫
        (stripCircleCylinder after turned u.1 u.2 (vertexShift turned u) hu).hom ≫
        (eqToIso (pairedCube_vertex negativeFirst after turned u)).inv) ≫ f ≫
        ((eqToIso (pairedCube_vertex negativeFirst after' turned' v)).hom ≫
          (stripMatchingCylinder after' turned' v.1 v.2 (vertexShift turned' v) hv).inv ≫
          eqToHom (stripFamily_X_noCircle after' turned' v hv b).symm)) ≫
      (eqToIso h₂).hom =
      eqToHom heL ≫ ((lhs ≫ F ≫ rhs) ≫ eqToHom heR) := by
    simp only [lhs, rhs, F, stripCircleCylinder, stripMatchingCylinder, Iso.trans_hom,
      Iso.trans_inv, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans, vertexShift]
  rw [hrew]
  exact circle_noCircle_step after turned after' turned' u v hu hv aB heL heR F σ

private theorem noCircle_circle_step (after turned after' turned' : Bool) (u v : Bool × Bool)
    (hu : hasCircle after turned u.1 u.2 = false)
    (hv : hasCircle after' turned' v.1 v.2 = true)
    (bB : Bool) {M₁ M₂ : Matching}
    (heL : matching (P := P) (k := k) M₁ = stripBase after turned u)
    (heR : (stripBase (P := P) (k := k) after' turned' v).circlePair.X bB = matching M₂)
    (F : stripStageObj (P := P) (k := k) after turned u.1 u.2 (vertexShift turned u) 1 ⟶
      stripStageObj after' turned' v.1 v.2 (vertexShift turned' v) 1)
    (σ : Fin 3 → Bool) :
    let lhs := ((stripBase (P := P) (k := k) after turned u).subdivisionIso
        (retainedSite (insertionSites after turned u.1 u.2 0) 0) ≪≫
      eqToIso (congrArg (fun W => (⟨NormalArcs 1, W, vertexShift turned u⟩ : FoamCat P k (Fin 3)))
        (show _ = stripStage after turned u.1 u.2 1 by simp [stripStage, hu]))).hom
    let rhs := eqToHom (congrArg
        (fun W => (⟨NormalArcs 1, W, vertexShift turned' v⟩ : FoamCat P k (Fin 3)))
        (show _ = stripStage after' turned' v.1 v.2 1 by simp [stripStage, hv])).symm ≫
      (stripBase (P := P) (k := k) after' turned' v).delooping.hom PUnit.unit bB
    (eqToHom heL ≫ ((lhs ≫ F ≫ rhs) ≫ eqToHom heR)).val σ σ =
      ∑ t : Bool,
        F.val (stripInitial after turned u.1 u.2 σ false)
          (stripInitial after' turned' v.1 v.2 σ t) *
        circleWeight (P := P) t (!bB) := by
  intro lhs rhs
  cases bB with
  | false =>
    rw [eqToHom_comp_val_same heL, comp_eqToHom_val_same _ heR,
      FoamCat.comp_val, stripMatching_hom_mul after turned u hu, FoamCat.comp_val]
    exact mul_circleDotCap after' turned' v hv F.val _ σ
  | true =>
    rw [eqToHom_comp_val_same heL, comp_eqToHom_val_same _ heR,
      FoamCat.comp_val, stripMatching_hom_mul after turned u hu, FoamCat.comp_val]
    exact mul_circleCap after' turned' v hv F.val _ σ

private theorem transport_entry_noCircle_circle
    (negativeFirst after turned after' turned' : Bool) (u v : Bool × Bool)
    (hu : hasCircle after turned u.1 u.2 = false)
    (hv : hasCircle after' turned' v.1 v.2 = true)
    (a : (stripFamily (P := P) (k := k) after turned u).ι)
    (b : (stripFamily (P := P) (k := k) after' turned' v).ι)
    {M₁ M₂ : Matching}
    (h₁ : (stripFamily (P := P) (k := k) after turned u).X a = matching M₁)
    (h₂ : (stripFamily (P := P) (k := k) after' turned' v).X b = matching M₂)
    (f : (pairedCube (P := P) (k := k) negativeFirst after turned).X.X u ⟶
      (pairedCube negativeFirst after' turned').X.X v)
    (σ : Fin 3 → Bool) :
    let F :=
      (stripStageCylinder (P := P) (k := k) after turned u.1 u.2 (vertexShift turned u)).hom ≫
      (eqToIso (pairedCube_vertex negativeFirst after turned u)).inv ≫ f ≫
      (eqToIso (pairedCube_vertex negativeFirst after' turned' v)).hom ≫
      (stripStageCylinder after' turned' v.1 v.2 (vertexShift turned' v)).inv
    let bB : Bool := cast (congrArg Mat_.ι (stripFamily_eq_circle after' turned' v hv)) b
    ((eqToIso h₁).inv ≫
      ((stripFamilyIso negativeFirst after turned u).inv a PUnit.unit ≫ f ≫
        (stripFamilyIso negativeFirst after' turned' v).hom PUnit.unit b) ≫
      (eqToIso h₂).hom).val σ σ =
      ∑ t : Bool,
        F.val (stripInitial after turned u.1 u.2 σ false)
          (stripInitial after' turned' v.1 v.2 σ t) *
        circleWeight (P := P) t (!bB) := by
  intro F bB
  rw [stripFamilyIso_inv_noCircle negativeFirst after turned u hu a,
    stripFamilyIso_hom_circle negativeFirst after' turned' v hv b]
  let lhs := ((stripBase (P := P) (k := k) after turned u).subdivisionIso
      (retainedSite (insertionSites after turned u.1 u.2 0) 0) ≪≫
    eqToIso (congrArg (fun W => (⟨NormalArcs 1, W, vertexShift turned u⟩ : FoamCat P k (Fin 3)))
      (show _ = stripStage after turned u.1 u.2 1 by simp [stripStage, hu]))).hom
  let rhs := eqToHom (congrArg
      (fun W => (⟨NormalArcs 1, W, vertexShift turned' v⟩ : FoamCat P k (Fin 3)))
      (show _ = stripStage after' turned' v.1 v.2 1 by simp [stripStage, hv])).symm ≫
    (stripBase (P := P) (k := k) after' turned' v).delooping.hom PUnit.unit bB
  have heL : matching (P := P) (k := k) M₁ = stripBase after turned u :=
    h₁.symm.trans (stripFamily_X_noCircle after turned u hu a)
  have heR : (stripBase (P := P) (k := k) after' turned' v).circlePair.X bB = matching M₂ :=
    (stripFamily_X_circle after' turned' v hv b).symm.trans h₂
  have hrew : (eqToIso h₁).inv ≫
      ((eqToHom (stripFamily_X_noCircle after turned u hu a) ≫
        (stripMatchingCylinder after turned u.1 u.2 (vertexShift turned u) hu).hom ≫
        (eqToIso (pairedCube_vertex negativeFirst after turned u)).inv) ≫ f ≫
        ((eqToIso (pairedCube_vertex negativeFirst after' turned' v)).hom ≫
          (stripCircleCylinder after' turned' v.1 v.2 (vertexShift turned' v) hv).inv ≫
          (stripBase after' turned' v).delooping.hom PUnit.unit bB ≫
          eqToHom (stripFamily_X_circle after' turned' v hv b).symm)) ≫
      (eqToIso h₂).hom =
      eqToHom heL ≫ ((lhs ≫ F ≫ rhs) ≫ eqToHom heR) := by
    simp only [lhs, rhs, F, stripCircleCylinder, stripMatchingCylinder, Iso.trans_hom,
      Iso.trans_inv, eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans_assoc,
      eqToHom_trans, vertexShift]
  rw [hrew]
  exact noCircle_circle_step after turned after' turned' u v hu hv bB heL heR F σ

/-! ### Index bijections between `recutCube` and the T2 coordinate cubes -/

/-- Bijection between the four recut through vertices and `Fin 4`. -/
def throughRecutEquiv (negativeFirst after : Bool) :
    (recutCube (P := P) (k := k) negativeFirst after false).X.ι ≃ Fin 4 where
  toFun p := stripIndex p.1.1 p.1.2
  invFun i := ⟨throughStates i, PUnit.unit⟩
  left_inv := fun ⟨⟨i, j⟩, a⟩ => by
    cases i <;> cases j <;> cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Bijection between the five recut before-turnback summands and `Fin 5`. -/
def beforeRecutEquiv (negativeFirst : Bool) :
    (recutCube (P := P) (k := k) negativeFirst false true).X.ι ≃ Fin 5 where
  toFun
    | ⟨(false, false), _⟩ => 0
    | ⟨(true, false), _⟩ => 1
    | ⟨(false, true), b⟩ => bif (b : Bool) then 3 else 2
    | ⟨(true, true), _⟩ => 4
  invFun
    | 0 => ⟨(false, false), PUnit.unit⟩
    | 1 => ⟨(true, false), PUnit.unit⟩
    | 2 => ⟨(false, true), false⟩
    | 3 => ⟨(false, true), true⟩
    | 4 => ⟨(true, true), PUnit.unit⟩
  left_inv := fun ⟨⟨i, j⟩, a⟩ => by
    cases i <;> cases j <;> cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Bijection between the five recut after-turnback summands and `Fin 5`. -/
def afterRecutEquiv (negativeFirst : Bool) :
    (recutCube (P := P) (k := k) negativeFirst true true).X.ι ≃ Fin 5 where
  toFun
    | ⟨(false, false), _⟩ => 0
    | ⟨(true, false), b⟩ => bif (b : Bool) then 2 else 1
    | ⟨(false, true), _⟩ => 3
    | ⟨(true, true), _⟩ => 4
  invFun
    | 0 => ⟨(false, false), PUnit.unit⟩
    | 1 => ⟨(true, false), false⟩
    | 2 => ⟨(true, false), true⟩
    | 3 => ⟨(false, true), PUnit.unit⟩
    | 4 => ⟨(true, true), PUnit.unit⟩
  left_inv := fun ⟨⟨i, j⟩, a⟩ => by
    cases i <;> cases j <;> cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Termwise object identification for the recut through cube. -/
theorem throughRecut_obj (negativeFirst after : Bool)
    (p : (recutCube (P := P) (k := k) negativeFirst after false).X.ι) :
    (recutCube (P := P) (k := k) negativeFirst after false).X.X p =
      (braidCube negativeFirst).X.X (throughRecutEquiv negativeFirst after p) := by
  rcases p with ⟨⟨i, j⟩, a⟩
  cases after <;> cases i <;> cases j <;> cases a <;> rfl

/-- Termwise object identification for the recut before-turnback cube. -/
theorem beforeRecut_obj (negativeFirst : Bool)
    (p : (recutCube (P := P) (k := k) negativeFirst false true).X.ι) :
    (recutCube (P := P) (k := k) negativeFirst false true).X.X p =
      (beforeCube negativeFirst).X.X (beforeRecutEquiv negativeFirst p) := by
  rcases p with ⟨⟨i, j⟩, a⟩
  cases i <;> cases j <;> cases a <;>
    simp [recutCube, Cx.expand, Cx.expandedX, stripFamily, hasCircle, FoamCat.circlePair,
      FoamCat.shiftBy, stripBase, stripPerm, stripIndex, stripDegree,
      beforeCube, beforeMatchings, beforeRecutEquiv]

/-- Termwise object identification for the recut after-turnback cube. -/
theorem afterRecut_obj (negativeFirst : Bool)
    (p : (recutCube (P := P) (k := k) negativeFirst true true).X.ι) :
    (recutCube (P := P) (k := k) negativeFirst true true).X.X p =
      (afterCube negativeFirst).X.X (afterRecutEquiv negativeFirst p) := by
  rcases p with ⟨⟨i, j⟩, a⟩
  cases i <;> cases j <;> cases a <;>
    simp [recutCube, Cx.expand, Cx.expandedX, stripFamily, hasCircle, FoamCat.circlePair,
      FoamCat.shiftBy, stripBase, stripPerm, stripIndex, stripDegree,
      afterCube, afterMatchings, afterRecutEquiv]

/-- Degree compatibility for the recut through cube. -/
theorem throughRecut_deg (negativeFirst after : Bool)
    (p : (recutCube (P := P) (k := k) negativeFirst after false).X.ι) :
    (braidCube (P := P) (k := k) negativeFirst).deg (throughRecutEquiv negativeFirst after p) =
      (recutCube negativeFirst after false).deg p := by
  rcases p with ⟨⟨i, j⟩, a⟩
  change braidDegrees (stripIndex i j) =
    (pairedCube (P := P) (k := k) negativeFirst after false).deg (i, j)
  rw [pairedCube_deg]
  cases i <;> cases j <;> rfl

/-- Degree compatibility for the recut before-turnback cube. -/
theorem beforeRecut_deg (negativeFirst : Bool)
    (p : (recutCube (P := P) (k := k) negativeFirst false true).X.ι) :
    (beforeCube (P := P) (k := k) negativeFirst).deg (beforeRecutEquiv negativeFirst p) =
      (recutCube negativeFirst false true).deg p := by
  rcases p with ⟨⟨i, j⟩, a⟩
  change turnbackDegrees (beforeRecutEquiv (P := P) (k := k) negativeFirst ⟨(i, j), a⟩) =
    (pairedCube (P := P) (k := k) negativeFirst false true).deg (i, j)
  rw [pairedCube_deg]
  cases i <;> cases j <;> cases a <;> rfl

/-- Degree compatibility for the recut after-turnback cube. -/
theorem afterRecut_deg (negativeFirst : Bool)
    (p : (recutCube (P := P) (k := k) negativeFirst true true).X.ι) :
    (afterCube (P := P) (k := k) negativeFirst).deg (afterRecutEquiv negativeFirst p) =
      (recutCube negativeFirst true true).deg p := by
  rcases p with ⟨⟨i, j⟩, a⟩
  change turnbackDegrees (afterRecutEquiv (P := P) (k := k) negativeFirst ⟨(i, j), a⟩) =
    (pairedCube (P := P) (k := k) negativeFirst true true).deg (i, j)
  rw [pairedCube_deg]
  cases i <;> cases j <;> cases a <;> rfl

/-- Differential compatibility for the recut through cube. -/
theorem throughRecut_d_comm (negativeFirst after : Bool)
    (p q : (recutCube (P := P) (k := k) negativeFirst after false).X.ι) :
    (recutCube (P := P) (k := k) negativeFirst after false).d p q ≫
        (eqToIso (throughRecut_obj negativeFirst after q)).hom =
      (eqToIso (throughRecut_obj negativeFirst after p)).hom ≫
        (braidCube negativeFirst).d (throughRecutEquiv negativeFirst after p)
          (throughRecutEquiv negativeFirst after q) := by
  rw [← Iso.inv_comp_eq]
  apply matching_hom_ext
  intro σ
  have hd : (recutCube (P := P) (k := k) negativeFirst after false).d p q =
      (stripFamilyIso negativeFirst after false p.1).inv p.2 PUnit.unit ≫
        (pairedCube negativeFirst after false).d p.1 q.1 ≫
        (stripFamilyIso negativeFirst after false q.1).hom PUnit.unit q.2 :=
    Cx.expand_d_apply _ _ _ p q
  rw [hd, transport_entry_noCircle_noCircle negativeFirst after false after false p.1 q.1
    (by simp [hasCircle]) (by simp [hasCircle]) p.2 q.2
    (throughRecut_obj negativeFirst after p) (throughRecut_obj negativeFirst after q),
    pairedCube_d_eq]
  have hread := congrFun (congrFun
    (readPlacedBraidDifferential_eq (P := P) (k := k) negativeFirst after σ)
    (throughRecutEquiv negativeFirst after q)) (throughRecutEquiv negativeFirst after p)
  rcases p with ⟨⟨i₁, j₁⟩, a₁⟩
  rcases q with ⟨⟨i₂, j₂⟩, a₂⟩
  cases i₁ <;> cases j₁ <;> cases i₂ <;> cases j₂ <;> cases a₁ <;> cases a₂ <;>
    simpa [readPlacedBraidDifferential, readCrossingBlock, weightCrossing, edgeHasCircle,
      hasCircle, throughRecutEquiv, throughStates, stripIndex, braidCube, braidDifferential,
      lift, FoamCat.homMk_val] using hread

private theorem recutCube_d_self_zero (negativeFirst after turned : Bool)
    (p q : (recutCube (P := P) (k := k) negativeFirst after turned).X.ι)
    (h : p.1 = q.1) :
    (recutCube (P := P) (k := k) negativeFirst after turned).d p q = 0 := by
  apply Cx.expand_d_eq_zero
  rw [h]
  by_contra hn
  have hdeg := (pairedCube (P := P) (k := k) negativeFirst after turned).d_deg q.1 q.1 hn
  omega

set_option maxHeartbeats 800000 in
-- Check all 25 indexed differential pairs of the recut before-turnback cube.
/-- Differential compatibility for the recut before-turnback cube. -/
theorem beforeRecut_d_comm (negativeFirst : Bool)
    (p q : (recutCube (P := P) (k := k) negativeFirst false true).X.ι) :
    (recutCube (P := P) (k := k) negativeFirst false true).d p q ≫
        (eqToIso (beforeRecut_obj negativeFirst q)).hom =
      (eqToIso (beforeRecut_obj negativeFirst p)).hom ≫
        (beforeCube negativeFirst).d (beforeRecutEquiv negativeFirst p)
          (beforeRecutEquiv negativeFirst q) := by
  rw [← Iso.inv_comp_eq]
  apply matching_hom_ext
  intro σ
  have hread := congrFun (congrFun
    (readPlacedTurnbackDifferential_eq (P := P) (k := k) negativeFirst false σ)
    (beforeRecutEquiv negativeFirst q)) (beforeRecutEquiv negativeFirst p)
  by_cases hpq : p.1 = q.1
  · rw [recutCube_d_self_zero negativeFirst false true p q hpq, Limits.zero_comp, Limits.comp_zero,
      FoamCat.zero_val, Matrix.zero_apply]
    rcases p with ⟨⟨i₁, j₁⟩, a₁⟩
    rcases q with ⟨⟨i₂, j₂⟩, a₂⟩
    have hpq' : (i₁, j₁) = (i₂, j₂) := hpq
    cases i₁ <;> cases j₁ <;> cases i₂ <;> cases j₂ <;>
      first | exact absurd hpq' (by decide) | cases a₁ <;> cases a₂ <;>
        simp [beforeCube, beforeDifferential, beforeRecutEquiv, lift, Spikes.T2.beforeD,
          FoamCat.homMk_val]
  · have hd : (recutCube (P := P) (k := k) negativeFirst false true).d p q =
        (stripFamilyIso negativeFirst false true p.1).inv p.2 PUnit.unit ≫
          (pairedCube negativeFirst false true).d p.1 q.1 ≫
          (stripFamilyIso negativeFirst false true q.1).hom PUnit.unit q.2 :=
      Cx.expand_d_apply _ _ _ p q
    rcases p with ⟨⟨i₁, j₁⟩, a₁⟩
    rcases q with ⟨⟨i₂, j₂⟩, a₂⟩
    cases i₁ <;> cases j₁ <;> cases i₂ <;> cases j₂ <;>
      first | exact (hpq rfl).elim | cases a₁ <;> cases a₂
    all_goals rw [hd]
    all_goals first
      | refine (transport_entry_noCircle_noCircle negativeFirst false true false true _ _
          rfl rfl _ _ (beforeRecut_obj negativeFirst ⟨_, _⟩)
          (beforeRecut_obj negativeFirst ⟨_, _⟩) _ σ).trans ?_
      | refine (transport_entry_circle_noCircle negativeFirst false true false true _ _
          rfl rfl _ _ (beforeRecut_obj negativeFirst ⟨_, _⟩)
          (beforeRecut_obj negativeFirst ⟨_, _⟩) _ σ).trans ?_
      | refine (transport_entry_noCircle_circle negativeFirst false true false true _ _
          rfl rfl _ _ (beforeRecut_obj negativeFirst ⟨_, _⟩)
          (beforeRecut_obj negativeFirst ⟨_, _⟩) _ σ).trans ?_
    all_goals
      rw [pairedCube_d_eq]
      simpa [readPlacedTurnbackDifferential, readCrossingBlock, weightCrossing,
        edgeHasCircle, hasCircle, beforeRecutEquiv, turnbackStates, beforeCube, beforeDifferential,
        lift, FoamCat.homMk_val, Bool.cond_false, Bool.cond_true] using hread

set_option maxHeartbeats 800000 in
-- Check all 25 indexed differential pairs of the recut after-turnback cube.
/-- Differential compatibility for the recut after-turnback cube. -/
theorem afterRecut_d_comm (negativeFirst : Bool)
    (p q : (recutCube (P := P) (k := k) negativeFirst true true).X.ι) :
    (recutCube (P := P) (k := k) negativeFirst true true).d p q ≫
        (eqToIso (afterRecut_obj negativeFirst q)).hom =
      (eqToIso (afterRecut_obj negativeFirst p)).hom ≫
        (afterCube negativeFirst).d (afterRecutEquiv negativeFirst p)
          (afterRecutEquiv negativeFirst q) := by
  rw [← Iso.inv_comp_eq]
  apply matching_hom_ext
  intro σ
  have hread := congrFun (congrFun
    (readPlacedTurnbackDifferential_eq (P := P) (k := k) negativeFirst true σ)
    (afterRecutEquiv negativeFirst q)) (afterRecutEquiv negativeFirst p)
  by_cases hpq : p.1 = q.1
  · rw [recutCube_d_self_zero negativeFirst true true p q hpq, Limits.zero_comp, Limits.comp_zero,
      FoamCat.zero_val, Matrix.zero_apply]
    rcases p with ⟨⟨i₁, j₁⟩, a₁⟩
    rcases q with ⟨⟨i₂, j₂⟩, a₂⟩
    have hpq' : (i₁, j₁) = (i₂, j₂) := hpq
    cases i₁ <;> cases j₁ <;> cases i₂ <;> cases j₂ <;>
      first | exact absurd hpq' (by decide) | cases a₁ <;> cases a₂ <;>
        simp [afterCube, afterDifferential, afterRecutEquiv, lift, Spikes.T2.afterD,
          FoamCat.homMk_val]
  · have hd : (recutCube (P := P) (k := k) negativeFirst true true).d p q =
        (stripFamilyIso negativeFirst true true p.1).inv p.2 PUnit.unit ≫
          (pairedCube negativeFirst true true).d p.1 q.1 ≫
          (stripFamilyIso negativeFirst true true q.1).hom PUnit.unit q.2 :=
      Cx.expand_d_apply _ _ _ p q
    rcases p with ⟨⟨i₁, j₁⟩, a₁⟩
    rcases q with ⟨⟨i₂, j₂⟩, a₂⟩
    cases i₁ <;> cases j₁ <;> cases i₂ <;> cases j₂ <;>
      first | exact (hpq rfl).elim | cases a₁ <;> cases a₂
    all_goals rw [hd]
    all_goals first
      | refine (transport_entry_noCircle_noCircle negativeFirst true true true true _ _
          rfl rfl _ _ (afterRecut_obj negativeFirst ⟨_, _⟩)
          (afterRecut_obj negativeFirst ⟨_, _⟩) _ σ).trans ?_
      | refine (transport_entry_circle_noCircle negativeFirst true true true true _ _
          rfl rfl _ _ (afterRecut_obj negativeFirst ⟨_, _⟩)
          (afterRecut_obj negativeFirst ⟨_, _⟩) _ σ).trans ?_
      | refine (transport_entry_noCircle_circle negativeFirst true true true true _ _
          rfl rfl _ _ (afterRecut_obj negativeFirst ⟨_, _⟩)
          (afterRecut_obj negativeFirst ⟨_, _⟩) _ σ).trans ?_
    all_goals
      rw [pairedCube_d_eq]
      simpa [readPlacedTurnbackDifferential, readCrossingBlock, weightCrossing,
        edgeHasCircle, hasCircle, afterRecutEquiv, turnbackStates, afterCube, afterDifferential,
        lift, FoamCat.homMk_val, Bool.cond_false, Bool.cond_true] using hread

/-! ### Full chain isomorphisms for the placed MM15 cubes -/

/-- Chain isomorphism from the recut through cube to `braidCube`. -/
def recutThroughIso (negativeFirst after : Bool) :
    recutCube (P := P) (k := k) negativeFirst after false ≅ braidCube negativeFirst :=
  Cx.coordinateIso _ _ (throughRecutEquiv negativeFirst after)
    (fun p => eqToIso (throughRecut_obj negativeFirst after p))
    (throughRecut_deg negativeFirst after)
    (throughRecut_d_comm negativeFirst after)

/-- Chain isomorphism from the recut before-turnback cube to `beforeCube`. -/
def recutBeforeIso (negativeFirst : Bool) :
    recutCube (P := P) (k := k) negativeFirst false true ≅ beforeCube negativeFirst :=
  Cx.coordinateIso _ _ (beforeRecutEquiv negativeFirst)
    (fun p => eqToIso (beforeRecut_obj negativeFirst p))
    (beforeRecut_deg negativeFirst)
    (beforeRecut_d_comm negativeFirst)

/-- Chain isomorphism from the recut after-turnback cube to `afterCube`. -/
def recutAfterIso (negativeFirst : Bool) :
    recutCube (P := P) (k := k) negativeFirst true true ≅ afterCube negativeFirst :=
  Cx.coordinateIso _ _ (afterRecutEquiv negativeFirst)
    (fun p => eqToIso (afterRecut_obj negativeFirst p))
    (afterRecut_deg negativeFirst)
    (afterRecut_d_comm negativeFirst)

/-- Explicit chain isomorphism identifying the placed through diagram complex
with `braidCube`, for either placement and either crossing order. -/
def placedThroughIso (negativeFirst after : Bool) :
    (throughDiagram (P := P) (k := k) negativeFirst after).complex ≅ braidCube negativeFirst :=
  recutCubeIso negativeFirst after false ≪≫ recutThroughIso negativeFirst after

/-- Explicit chain isomorphism identifying the placed before-turnback diagram
complex with `beforeCube`. -/
def placedBeforeIso (negativeFirst : Bool) :
    (turnbackDiagram (P := P) (k := k) negativeFirst false).complex ≅ beforeCube negativeFirst :=
  recutCubeIso negativeFirst false true ≪≫ recutBeforeIso negativeFirst

/-- Explicit chain isomorphism identifying the placed after-turnback diagram
complex with `afterCube`. -/
def placedAfterIso (negativeFirst : Bool) :
    (turnbackDiagram (P := P) (k := k) negativeFirst true).complex ≅ afterCube negativeFirst :=
  recutCubeIso negativeFirst true true ≪≫ recutAfterIso negativeFirst

/-! ### Identification of the placed saddle chain maps -/

private theorem map_close_zero {C D E : Type} (f : E ↪ D) (H : DiagramContext P k C D)
    {X Y : Diagram P k C} (φ : X.complex ⟶ Y.complex)
    (p : (H.plug X).complex.X.ι) (q : (H.plug Y).complex.X.ι)
    (h : (H.map φ).f p q = 0) : ((DiagramContext.close f H).map φ).f p q = 0 := by
  change (FoamCat.reindex f).map ((H.map φ).f p q) = 0
  rw [h, Functor.map_zero]

private theorem map_reglue_zero {C D : Type} (θ : Equiv.Perm D) (H : DiagramContext P k C D)
    {X Y : Diagram P k C} (φ : X.complex ⟶ Y.complex)
    (p : (H.plug X).complex.X.ι) (q : (H.plug Y).complex.X.ι)
    (h : (H.map φ).f p q = 0) : ((DiagramContext.reglue θ H).map φ).f p q = 0 := by
  change (FoamCat.reglue θ).map ((H.map φ).f p q) = 0
  rw [h, Functor.map_zero]

private theorem map_left_zero_right {C D E : Type} (H : DiagramContext P k C D) (F : Diagram P k E)
    {X Y : Diagram P k C} (φ : X.complex ⟶ Y.complex)
    (i : (H.plug X).complex.X.ι) (i' : (H.plug Y).complex.X.ι)
    {j j' : F.complex.X.ι} (h : j ≠ j') :
    ((DiagramContext.left H F).map φ).f (i, j) (i', j') = 0 := by
  change FoamCat.tensor.map ((H.map φ).f i i')
    ((𝟙 F.complex.X : F.complex.X ⟶ F.complex.X) j j') = 0
  rw [Mat_.id_apply_of_ne F.complex.X j j' h, Pairing.map_zero_right]

private theorem map_left_zero_left {C D E : Type} (H : DiagramContext P k C D) (F : Diagram P k E)
    {X Y : Diagram P k C} (φ : X.complex ⟶ Y.complex)
    (i : (H.plug X).complex.X.ι) (i' : (H.plug Y).complex.X.ι)
    (j j' : F.complex.X.ι) (h : (H.map φ).f i i' = 0) :
    ((DiagramContext.left H F).map φ).f (i, j) (i', j') = 0 := by
  change FoamCat.tensor.map ((H.map φ).f i i')
    ((𝟙 F.complex.X : F.complex.X ⟶ F.complex.X) j j') = 0
  rw [h, Pairing.map_zero_left]

private theorem map_right_zero_left {C D E : Type} (F : Diagram P k D) (H : DiagramContext P k C E)
    {X Y : Diagram P k C} (φ : X.complex ⟶ Y.complex)
    {i i' : F.complex.X.ι} (j : (H.plug X).complex.X.ι) (j' : (H.plug Y).complex.X.ι)
    (h : i ≠ i') :
    ((DiagramContext.right F H).map φ).f (i, j) (i', j') = 0 := by
  change FoamCat.tensor.map ((𝟙 F.complex.X : F.complex.X ⟶ F.complex.X) i i')
    ((H.map φ).f j j') = 0
  rw [Mat_.id_apply_of_ne F.complex.X i i' h, Pairing.map_zero_left]

set_option maxHeartbeats 800000 in
-- Unfold the nested two-crossing strip contexts for both placements and crossing orders.
private theorem placedSaddle_off_diag (negativeFirst after : Bool) (u v : Bool × Bool)
    (h : u ≠ v) :
    (placedSaddle (P := P) (k := k) negativeFirst after).f
      (placedIndexEquiv negativeFirst after false u)
      (placedIndexEquiv negativeFirst after true v) = 0 := by
  cases after with
  | false =>
    cases negativeFirst
    all_goals
      dsimp only [placedSaddle, saddleContext, stripContext, placedIndexEquiv, Bool.false_eq_true,
        ite_false, Equiv.coe_fn_mk]
      refine map_close_zero _ _ _ _ _ (map_reglue_zero _ _ _ _ _ ?_)
      by_cases h2 : u.2 = v.2
      · have h1 : u.1 ≠ v.1 := fun h1 => h (Prod.ext h1 h2)
        refine map_left_zero_left _ _ _ _ _ _ _
          (map_close_zero _ _ _ _ _ (map_reglue_zero _ _ _ _ _ ?_))
        apply map_left_zero_right
        exact h1
      · apply map_left_zero_right
        exact h2
  | true =>
    cases negativeFirst
    all_goals
      dsimp only [placedSaddle, saddleContext, stripContext, placedIndexEquiv, ite_true,
        Equiv.coe_fn_mk]
      refine map_close_zero _ _ _ _ _ (map_reglue_zero _ _ _ _ _ ?_)
      apply map_right_zero_left
      exact h

private theorem reindexIso_conjugate_f {A : Type*} [Category A] [Preadditive A]
    {K L : Cx A} {I J : Type} [Fintype I] [Fintype J]
    (eL : I ≃ K.X.ι) (eR : J ≃ L.X.ι) (f : K ⟶ L) (u : I) (v : J) :
    ((Cx.reindexIso K I eL).hom ≫ f ≫ (Cx.reindexIso L J eR).inv).f u v =
      f.f (eL u) (eR v) := by
  classical
  change (MatIndex.coordinateHom (M := (Cx.reindex K I eL).X) (N := K.X) eL (fun _ => Iso.refl _) ≫
    (f.f ≫ MatIndex.coordinateInv (M := (Cx.reindex L J eR).X) (N := L.X) eR
      (fun _ => Iso.refl _))) u v = _
  rw [MatIndex.coordinateHom_comp, Iso.refl_hom, Category.id_comp,
    Mat_.comp_apply, Finset.sum_eq_single (eR v)]
  · unfold MatIndex.coordinateInv
    erw [dite_eq_left rfl]
    simp only [eqToHom_refl, Iso.refl_inv, Category.id_comp]
    exact Category.comp_id _
  · intro w _ hw
    unfold MatIndex.coordinateInv
    erw [dite_eq_right (Ne.symm hw)]
    exact Limits.comp_zero
  · simp

private def pairedSaddle (negativeFirst after : Bool) :
    pairedCube (P := P) (k := k) negativeFirst after false ⟶
      pairedCube negativeFirst after true :=
  (Cx.reindexIso _ _ (placedIndexEquiv negativeFirst after false)).hom ≫
    placedSaddle negativeFirst after ≫
    (Cx.reindexIso _ _ (placedIndexEquiv negativeFirst after true)).inv

private theorem pairedSaddle_entry (negativeFirst after : Bool) (u v : Bool × Bool) :
    (pairedSaddle (P := P) (k := k) negativeFirst after).f u v =
      (placedSaddle (P := P) (k := k) negativeFirst after).f
        (placedIndexEquiv negativeFirst after false u)
        (placedIndexEquiv negativeFirst after true v) :=
  reindexIso_conjugate_f (placedIndexEquiv negativeFirst after false)
    (placedIndexEquiv negativeFirst after true) (placedSaddle negativeFirst after) u v

private theorem pairedSaddle_off_diag (negativeFirst after : Bool) (u v : Bool × Bool)
    (h : u ≠ v) : (pairedSaddle (P := P) (k := k) negativeFirst after).f u v = 0 :=
  (pairedSaddle_entry negativeFirst after u v).trans
    (placedSaddle_off_diag negativeFirst after u v h)

private theorem recutSaddle_entry (negativeFirst after : Bool)
    (p : (recutCube (P := P) (k := k) negativeFirst after false).X.ι)
    (q : (recutCube (P := P) (k := k) negativeFirst after true).X.ι) :
    ((recutCubeIso (P := P) (k := k) negativeFirst after false).inv ≫
      placedSaddle negativeFirst after ≫
      (recutCubeIso negativeFirst after true).hom).f p q =
      (stripFamilyIso negativeFirst after false p.1).inv p.2 PUnit.unit ≫
        (pairedSaddle negativeFirst after).f p.1 q.1 ≫
        (stripFamilyIso negativeFirst after true q.1).hom PUnit.unit q.2 := by
  classical
  have h1 :
      (recutCubeIso (P := P) (k := k) negativeFirst after false).inv ≫
        placedSaddle negativeFirst after ≫
        (recutCubeIso negativeFirst after true).hom =
      (Cx.expandIso (pairedCube negativeFirst after false) (stripFamily after false)
        (stripFamilyIso negativeFirst after false)).inv ≫
      pairedSaddle negativeFirst after ≫
      (Cx.expandIso (pairedCube negativeFirst after true) (stripFamily after true)
        (stripFamilyIso negativeFirst after true)).hom := by
    simp [recutCubeIso, pairedSaddle, Category.assoc]
  rw [h1, Cx.comp_f, Cx.comp_f]
  change (Cx.expansionInv _ _ (stripFamilyIso negativeFirst after false) ≫
    ((pairedSaddle negativeFirst after).f ≫
      Cx.expansionHom _ _ (stripFamilyIso negativeFirst after true))) p q = _
  simp only [Mat_.comp_apply, Cx.expansionInv, Cx.expansionHom, dite_comp, comp_dite,
    Limits.zero_comp, Limits.comp_zero, Finset.sum_dite_eq', Finset.sum_dite_eq,
    Finset.mem_univ, ite_true, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem pairedSaddle_stage1_eq (negativeFirst after : Bool) (u : Bool × Bool) :
    (stripStageCylinder (P := P) (k := k) after false u.1 u.2 (vertexShift false u)).hom ≫
      (eqToIso (pairedCube_vertex negativeFirst after false u)).inv ≫
      (pairedSaddle negativeFirst after).f u u ≫
      (eqToIso (pairedCube_vertex negativeFirst after true u)).hom ≫
      (stripStageCylinder after true u.1 u.2 (vertexShift true u)).inv =
      recutSaddleEntry negativeFirst after u.1 u.2 := by
  rw [pairedSaddle_entry]
  cases negativeFirst <;> cases after <;> rfl

private theorem placedSaddle_coord_entry {T : Cx (FoamCat P k (Fin 3))}
    (negativeFirst after : Bool)
    (eT : (recutCube (P := P) (k := k) negativeFirst after true).X.ι ≃ T.X.ι)
    (hT : ∀ q, (recutCube (P := P) (k := k) negativeFirst after true).X.X q = T.X.X (eT q))
    (hdT : ∀ q, T.deg (eT q) = (recutCube negativeFirst after true).deg q)
    (hcT : ∀ p q, (recutCube negativeFirst after true).d p q ≫ (eqToIso (hT q)).hom =
      (eqToIso (hT p)).hom ≫ T.d (eT p) (eT q))
    (p : (recutCube (P := P) (k := k) negativeFirst after false).X.ι)
    (q : (recutCube (P := P) (k := k) negativeFirst after true).X.ι) :
    let eS := throughRecutEquiv (P := P) (k := k) negativeFirst after
    let isoS := recutCubeIso (P := P) (k := k) negativeFirst after false ≪≫
      recutThroughIso negativeFirst after
    let isoT := recutCubeIso (P := P) (k := k) negativeFirst after true ≪≫
      Cx.coordinateIso _ T eT (fun q => eqToIso (hT q)) hdT hcT
    (isoS.inv ≫ placedSaddle negativeFirst after ≫ isoT.hom).f (eS p) (eT q) =
      (eqToIso (throughRecut_obj negativeFirst after p)).inv ≫
      ((stripFamilyIso negativeFirst after false p.1).inv p.2 PUnit.unit ≫
        (pairedSaddle negativeFirst after).f p.1 q.1 ≫
        (stripFamilyIso negativeFirst after true q.1).hom PUnit.unit q.2) ≫
      (eqToIso (hT q)).hom := by
  classical
  intro eS isoS isoT
  let mid : recutCube (P := P) (k := k) negativeFirst after false ⟶
      recutCube negativeFirst after true :=
    (recutCubeIso negativeFirst after false).inv ≫
      placedSaddle negativeFirst after ≫
      (recutCubeIso negativeFirst after true).hom
  have hre : isoS.inv ≫ placedSaddle negativeFirst after ≫ isoT.hom =
      (recutThroughIso negativeFirst after).inv ≫ mid ≫
      (Cx.coordinateIso _ T eT (fun q => eqToIso (hT q)) hdT hcT).hom := by
    simp [isoS, isoT, mid, Category.assoc]
  rw [hre]
  change (MatIndex.coordinateInv (M := (recutCube negativeFirst after false).X)
      (N := (braidCube negativeFirst).X) eS
      (fun a => eqToIso (throughRecut_obj negativeFirst after a)) ≫
    (mid.f ≫ MatIndex.coordinateHom (M := (recutCube negativeFirst after true).X) (N := T.X)
      eT (fun b => eqToIso (hT b)))) (eS p) (eT q) = _
  rw [Mat_.comp_apply, Finset.sum_eq_single p]
  · unfold MatIndex.coordinateInv
    erw [dite_eq_left rfl]
    simp only [eqToHom_refl, Category.id_comp]
    rw [MatIndex.comp_coordinateHom, recutSaddle_entry]
  · intro a _ ha
    have hne : ¬eS a = eS p := fun h => ha (eS.injective h)
    unfold MatIndex.coordinateInv
    erw [dite_eq_right hne]
    exact Limits.zero_comp
  · simp

omit [Invertible (2 : R)] in
private theorem chi_mul_saddle (x y : Bool) :
    Web.chi (x = y) * Spikes.T2.saddle P x y = Spikes.T2.saddle P x y := by
  by_cases h : x = y <;> simp [Web.chi, Spikes.T2.saddle, h]

omit [Invertible (2 : R)] in
private theorem chi_mul_saddle_symm (x y : Bool) :
    Web.chi (x = y) * Spikes.T2.saddle P x y = Spikes.T2.saddle P y x := by
  by_cases h : x = y <;> simp [Web.chi, Spikes.T2.saddle, h, eq_comm]

private theorem placedSaddle_before_coord (negativeFirst : Bool)
    (p : (recutCube (P := P) (k := k) negativeFirst false false).X.ι)
    (q : (recutCube (P := P) (k := k) negativeFirst false true).X.ι) :
    ((placedThroughIso (P := P) (k := k) negativeFirst false).inv ≫
      placedSaddle negativeFirst false ≫ (placedBeforeIso negativeFirst).hom).f
        (throughRecutEquiv negativeFirst false p) (beforeRecutEquiv negativeFirst q) =
      (eqToIso (throughRecut_obj negativeFirst false p)).inv ≫
      ((stripFamilyIso negativeFirst false false p.1).inv p.2 PUnit.unit ≫
        (pairedSaddle negativeFirst false).f p.1 q.1 ≫
        (stripFamilyIso negativeFirst false true q.1).hom PUnit.unit q.2) ≫
      (eqToIso (beforeRecut_obj negativeFirst q)).hom :=
  placedSaddle_coord_entry (P := P) (k := k) (T := beforeCube negativeFirst)
    negativeFirst false (beforeRecutEquiv negativeFirst) (beforeRecut_obj negativeFirst)
    (beforeRecut_deg negativeFirst) (beforeRecut_d_comm negativeFirst) p q

private theorem placedSaddle_after_coord (negativeFirst : Bool)
    (p : (recutCube (P := P) (k := k) negativeFirst true false).X.ι)
    (q : (recutCube (P := P) (k := k) negativeFirst true true).X.ι) :
    ((placedThroughIso (P := P) (k := k) negativeFirst true).inv ≫
      placedSaddle negativeFirst true ≫ (placedAfterIso negativeFirst).hom).f
        (throughRecutEquiv negativeFirst true p) (afterRecutEquiv negativeFirst q) =
      (eqToIso (throughRecut_obj negativeFirst true p)).inv ≫
      ((stripFamilyIso negativeFirst true false p.1).inv p.2 PUnit.unit ≫
        (pairedSaddle negativeFirst true).f p.1 q.1 ≫
        (stripFamilyIso negativeFirst true true q.1).hom PUnit.unit q.2) ≫
      (eqToIso (afterRecut_obj negativeFirst q)).hom :=
  placedSaddle_coord_entry (P := P) (k := k) (T := afterCube negativeFirst)
    negativeFirst true (afterRecutEquiv negativeFirst) (afterRecut_obj negativeFirst)
    (afterRecut_deg negativeFirst) (afterRecut_d_comm negativeFirst) p q

private theorem placedSaddle_before_entry_val (negativeFirst : Bool)
    (p : (recutCube (P := P) (k := k) negativeFirst false false).X.ι)
    (q : (recutCube (P := P) (k := k) negativeFirst false true).X.ι)
    (σ : Fin 3 → Bool) :
    ((eqToIso (throughRecut_obj (P := P) (k := k) negativeFirst false p)).inv ≫
      ((stripFamilyIso negativeFirst false false p.1).inv p.2 PUnit.unit ≫
        (pairedSaddle negativeFirst false).f p.1 q.1 ≫
        (stripFamilyIso negativeFirst false true q.1).hom PUnit.unit q.2) ≫
      (eqToIso (beforeRecut_obj negativeFirst q)).hom).val σ σ =
      ((beforeSaddleMap (P := P) (k := k) negativeFirst).f
        (throughRecutEquiv negativeFirst false p)
        (beforeRecutEquiv negativeFirst q)).val σ σ := by
  rcases p with ⟨⟨i₁, j₁⟩, a₁⟩
  rcases q with ⟨⟨i₂, j₂⟩, a₂⟩
  by_cases hpq : (i₁, j₁) = (i₂, j₂)
  · cases i₁ <;> cases j₁ <;> cases i₂ <;> cases j₂ <;>
      first | exact absurd hpq (by decide) | (cases a₁; cases a₂)
    all_goals first
      | (refine (transport_entry_noCircle_noCircle negativeFirst false false false true _ _
            rfl rfl _ _ (throughRecut_obj negativeFirst false ⟨_, _⟩)
            (beforeRecut_obj negativeFirst ⟨_, _⟩) _ σ).trans ?_
         rw [pairedSaddle_stage1_eq, recutSaddleEntry_coefficient]
         simp [beforeSaddleMap, beforeSaddleBlocks, lift, Spikes.T2.beforeSaddle,
           frontPigments, hasCircle, beforeRecutEquiv, throughRecutEquiv,
           stripIndex, FoamCat.homMk_val, chi_mul_saddle])
      | (refine (transport_entry_noCircle_circle negativeFirst false false false true _ _
            rfl rfl _ _ (throughRecut_obj negativeFirst false ⟨_, _⟩)
            (beforeRecut_obj negativeFirst ⟨_, _⟩) _ σ).trans ?_
         rw [pairedSaddle_stage1_eq]
         first
           | simpa [beforeSaddleMap, beforeSaddleBlocks, lift, Spikes.T2.beforeSaddle,
               frontPigments, circleWeight, mul_assoc, beforeRecutEquiv, throughRecutEquiv,
               stripIndex, FoamCat.homMk_val] using
               recutSaddleEntry_split (P := P) (k := k) negativeFirst false false true false σ rfl
           | simpa [beforeSaddleMap, beforeSaddleBlocks, lift, Spikes.T2.beforeSaddle,
               frontPigments, circleWeight, mul_assoc, beforeRecutEquiv, throughRecutEquiv,
               stripIndex, FoamCat.homMk_val] using
               recutSaddleEntry_split (P := P) (k := k) negativeFirst false false true true σ rfl)
  · rw [pairedSaddle_off_diag negativeFirst false (i₁, j₁) (i₂, j₂) hpq,
      Limits.zero_comp, Limits.comp_zero, Limits.zero_comp, Limits.comp_zero,
      FoamCat.zero_val, Matrix.zero_apply]
    cases i₁ <;> cases j₁ <;> cases i₂ <;> cases j₂ <;>
      first | exact absurd rfl hpq | (cases a₁; cases a₂) <;>
        simp [beforeSaddleMap, beforeSaddleBlocks, lift, Spikes.T2.beforeSaddle,
          beforeRecutEquiv, throughRecutEquiv, stripIndex, FoamCat.homMk_val]

private theorem placedSaddle_after_entry_val (negativeFirst : Bool)
    (p : (recutCube (P := P) (k := k) negativeFirst true false).X.ι)
    (q : (recutCube (P := P) (k := k) negativeFirst true true).X.ι)
    (σ : Fin 3 → Bool) :
    ((eqToIso (throughRecut_obj (P := P) (k := k) negativeFirst true p)).inv ≫
      ((stripFamilyIso negativeFirst true false p.1).inv p.2 PUnit.unit ≫
        (pairedSaddle negativeFirst true).f p.1 q.1 ≫
        (stripFamilyIso negativeFirst true true q.1).hom PUnit.unit q.2) ≫
      (eqToIso (afterRecut_obj negativeFirst q)).hom).val σ σ =
      ((afterSaddleMap (P := P) (k := k) negativeFirst).f
        (throughRecutEquiv negativeFirst true p)
        (afterRecutEquiv negativeFirst q)).val σ σ := by
  rcases p with ⟨⟨i₁, j₁⟩, a₁⟩
  rcases q with ⟨⟨i₂, j₂⟩, a₂⟩
  by_cases hpq : (i₁, j₁) = (i₂, j₂)
  · cases i₁ <;> cases j₁ <;> cases i₂ <;> cases j₂ <;>
      first | exact absurd hpq (by decide) | (cases a₁; cases a₂)
    all_goals first
      | (refine (transport_entry_noCircle_noCircle negativeFirst true false true true _ _
            rfl rfl _ _ (throughRecut_obj negativeFirst true ⟨_, _⟩)
            (afterRecut_obj negativeFirst ⟨_, _⟩) _ σ).trans ?_
         rw [pairedSaddle_stage1_eq, recutSaddleEntry_coefficient]
         first
           | simpa [afterSaddleMap, afterSaddleBlocks, lift, Spikes.T2.afterSaddle,
               frontPigments, hasCircle, afterRecutEquiv, throughRecutEquiv,
               stripIndex, FoamCat.homMk_val] using chi_mul_saddle (P := P) (σ 0) (σ 1)
           | simpa [afterSaddleMap, afterSaddleBlocks, lift, Spikes.T2.afterSaddle,
               frontPigments, hasCircle, afterRecutEquiv, throughRecutEquiv,
               stripIndex, FoamCat.homMk_val] using chi_mul_saddle_symm (P := P) (σ 2) (σ 1))
      | (refine (transport_entry_noCircle_circle negativeFirst true false true true _ _
            rfl rfl _ _ (throughRecut_obj negativeFirst true ⟨_, _⟩)
            (afterRecut_obj negativeFirst ⟨_, _⟩) _ σ).trans ?_
         rw [pairedSaddle_stage1_eq]
         first
           | simpa [afterSaddleMap, afterSaddleBlocks, lift, Spikes.T2.afterSaddle,
               frontPigments, circleWeight, mul_assoc, afterRecutEquiv, throughRecutEquiv,
               stripIndex, FoamCat.homMk_val] using
               recutSaddleEntry_split (P := P) (k := k) negativeFirst true true false false σ rfl
           | simpa [afterSaddleMap, afterSaddleBlocks, lift, Spikes.T2.afterSaddle,
               frontPigments, circleWeight, mul_assoc, afterRecutEquiv, throughRecutEquiv,
               stripIndex, FoamCat.homMk_val] using
               recutSaddleEntry_split (P := P) (k := k) negativeFirst true true false true σ rfl)
  · rw [pairedSaddle_off_diag negativeFirst true (i₁, j₁) (i₂, j₂) hpq,
      Limits.zero_comp, Limits.comp_zero, Limits.zero_comp, Limits.comp_zero,
      FoamCat.zero_val, Matrix.zero_apply]
    cases i₁ <;> cases j₁ <;> cases i₂ <;> cases j₂ <;>
      first | exact absurd rfl hpq | (cases a₁; cases a₂) <;>
        simp [afterSaddleMap, afterSaddleBlocks, lift, Spikes.T2.afterSaddle,
          afterRecutEquiv, throughRecutEquiv, stripIndex, FoamCat.homMk_val]

/-- Under `placedThroughIso` and `placedBeforeIso`, the actual placed front
saddle before the braid equals `beforeSaddleMap` across all 20 vertex pairs. -/
theorem placedSaddle_before_eq (negativeFirst : Bool) :
    (placedThroughIso (P := P) (k := k) negativeFirst false).inv ≫
      placedSaddle negativeFirst false ≫ (placedBeforeIso negativeFirst).hom =
      beforeSaddleMap negativeFirst := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun i j => ?_
  obtain ⟨p, rfl⟩ := (throughRecutEquiv (P := P) (k := k) negativeFirst false).surjective i
  obtain ⟨q, rfl⟩ := (beforeRecutEquiv (P := P) (k := k) negativeFirst).surjective j
  apply matching_hom_ext
  intro σ
  exact (congrArg (fun φ => φ.val σ σ) (placedSaddle_before_coord negativeFirst p q)).trans
    (placedSaddle_before_entry_val negativeFirst p q σ)

/-- Under `placedThroughIso` and `placedAfterIso`, the actual placed front
saddle after the braid equals `afterSaddleMap` across all 20 vertex pairs. -/
theorem placedSaddle_after_eq (negativeFirst : Bool) :
    (placedThroughIso (P := P) (k := k) negativeFirst true).inv ≫
      placedSaddle negativeFirst true ≫ (placedAfterIso negativeFirst).hom =
      afterSaddleMap negativeFirst := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun i j => ?_
  obtain ⟨p, rfl⟩ := (throughRecutEquiv (P := P) (k := k) negativeFirst true).surjective i
  obtain ⟨q, rfl⟩ := (afterRecutEquiv (P := P) (k := k) negativeFirst).surjective j
  apply matching_hom_ext
  intro σ
  exact (congrArg (fun φ => φ.val σ σ) (placedSaddle_after_coord negativeFirst p q)).trans
    (placedSaddle_after_entry_val negativeFirst p q σ)

end ExoticS4.Gl2.Tangle.MovieMove.MM15
