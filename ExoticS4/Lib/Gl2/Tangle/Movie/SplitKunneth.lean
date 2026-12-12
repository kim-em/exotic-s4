/-
Exact split Künneth chain isomorphism and multi-factor link homology Künneth equivalence for
closed foam complexes (MWW Proposition 4.15, F l.203–207, 1287–1302).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.CircleFactor
public import ExoticS4.Lib.Gl2.Tangle.CxTensor
public import ExoticS4.Lib.Gl2.Tangle.Movie.LinkHomology
public import ExoticS4.Lib.Gl2.Tangle.Movie.VacuumComparison
public import ExoticS4.Lib.Gl2.Tangle.Planar
public import ExoticS4.Lib.Gl2.Tangle.QuantumFibre
public import ExoticS4.Lib.Gl2.Tangle.Subdivision
public import ExoticS4.Lib.Homological.GComplexInverse
public import ExoticS4.Lib.Homological.HomologicalGrading
public import ExoticS4.Lib.Homological.Kunneth
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Split Künneth equivalence for closed foam complexes

Disjoint union of closed webs gives a biadditive pairing `closedTensor` on `FoamCat P k Empty`
that descends modulo `T` (`FoamCat₀`) with additive quantum shifts. By strong induction on the
number of arcs of a closed web—using vacuum spanning (`VacuumComparison`), delooping
(`CircleFactor`), and subdivision cylinders (`Subdivision`)—the reduced Hom out of the vacuum
factors across disjoint union as an exact `k`-linear isomorphism.

Assembling over finite complexes yields a bijective bigraded chain map `closedSplitChain`
compatible with the Koszul differential of `Pairing.tensor`. Composing with
`GComplex.Hom.splitKunneth` gives the binary Künneth equivalence `closedSplitKunneth` (natural
under `mapFrom` and `mapFromShift`, with the Koszul swap sign) and its `n`-ary `PiTensorProduct`
iteration `closedSplitKunnethN` (with summed homological grading and the `n = 0` vacuum unit).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle

open CategoryTheory Equiv DirectSum TensorProduct
open scoped Web TensorProduct

/-! ### Part 1: Closed disjoint-union pairing and `T = 0` descent -/

/-- The unique embedding of `Empty` into `Empty ⊕ Empty`. -/
def emptyEmbed : Empty ↪ Empty ⊕ Empty := Function.Embedding.ofIsEmpty

/-- Reindexing a disjoint union of closed webs by `emptyEmbed` does not change admissibility. -/
theorem closedTensorWeb_adm {E₁ E₂ : Type} (W₁ : Web Empty E₁) (W₂ : Web Empty E₂)
    (σ : E₁ ⊕ E₂ → Bool) :
    ((W₁.tensor W₂).reindex emptyEmbed).Adm σ ↔ (W₁.tensor W₂).Adm σ := by
  rw [Web.reindex_adm]
  exact ⟨fun h => h.1, fun h => ⟨h, fun c => nomatch c⟩⟩

/-- Reindexing a disjoint union of closed webs preserves the state projector. -/
theorem closedTensorWeb_proj {R : Type} [CommRing R] {E₁ E₂ : Type}
    [Fintype E₁] [Fintype E₂] (W₁ : Web Empty E₁) (W₂ : Web Empty E₂) :
    (((W₁.tensor W₂).reindex emptyEmbed).proj : Matrix _ _ R) = (W₁.tensor W₂).proj := by
  classical
  rw [Web.proj, Web.proj]
  congr 1
  funext σ
  exact Web.chi_congr (closedTensorWeb_adm W₁ W₂ σ)

section ClosedTensor

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Disjoint union of closed foam objects and morphisms as a biadditive pairing. -/
def closedTensor :
    Pairing (FoamCat P k Empty) (FoamCat P k Empty) (FoamCat P k Empty) where
  obj X Y := (FoamCat.reindex emptyEmbed).obj (FoamCat.tensor.obj X Y)
  map f g := (FoamCat.reindex emptyEmbed).map (FoamCat.tensor.map f g)
  map_id X Y := by
    rw [FoamCat.tensor.map_id, (FoamCat.reindex emptyEmbed).map_id]
  map_comp f f' g g' := by
    rw [FoamCat.tensor.map_comp, (FoamCat.reindex emptyEmbed).map_comp]
  map_add_left f f' g := by
    rw [FoamCat.tensor.map_add_left, (FoamCat.reindex emptyEmbed).map_add]
  map_add_right f g g' := by
    rw [FoamCat.tensor.map_add_right, (FoamCat.reindex emptyEmbed).map_add]

/-- The matrix of a closed disjoint union of morphisms is the plain matrix tensor product. -/
theorem closedTensor_map_val {X X' Y Y' : FoamCat P k Empty} (f : X ⟶ X') (g : Y ⟶ Y') :
    (closedTensor.map f g).val = Web.tmul f.val g.val := by
  change ((X.web.tensor Y.web).reindex emptyEmbed).proj ⬝ Web.tmul f.val g.val =
    Web.tmul f.val g.val
  rw [closedTensorWeb_proj]
  exact (f.property.supported.tmul g.property.supported).proj_mul

theorem closedTensor_map_smul_left {X X' Y Y' : FoamCat P k Empty} (a : k)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    closedTensor.map (a • f) g = a • closedTensor.map f g := by
  apply FoamCat.hom_ext
  ext σ τ
  simp only [closedTensor_map_val, FoamCat.smul_val, Web.tmul_apply, Matrix.smul_apply,
    Algebra.smul_def]
  ring

theorem closedTensor_map_smul_right {X X' Y Y' : FoamCat P k Empty} (a : k)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    closedTensor.map f (a • g) = a • closedTensor.map f g := by
  apply FoamCat.hom_ext
  ext σ τ
  simp only [closedTensor_map_val, FoamCat.smul_val, Web.tmul_apply, Matrix.smul_apply,
    Algebra.smul_def]
  ring

/-- Disjoint union of quantum-shifted closed foam arrows, adding the quantum shifts. -/
def closedTensorQ {X X' Y Y' : FoamCat P k Empty} (q₁ q₂ : ℤ)
    (f : X ⟶ FoamCat.shiftObj X' q₁) (g : Y ⟶ FoamCat.shiftObj Y' q₂) :
    closedTensor.obj X Y ⟶ FoamCat.shiftObj (closedTensor.obj X' Y') (q₁ + q₂) :=
  ⟨Web.tmul f.val g.val, by
    have h := (f.property.tmul g.property).reindex emptyEmbed
    rw [closedTensorWeb_proj, (f.property.supported.tmul g.property.supported).proj_mul] at h
    exact h.of_eq (by
      change (X'.shift + q₁ - X.shift) + (Y'.shift + q₂ - Y.shift) =
        (X'.shift + Y'.shift) + (q₁ + q₂) - (X.shift + Y.shift)
      ring)⟩

@[simp] theorem closedTensorQ_val {X X' Y Y' : FoamCat P k Empty} (q₁ q₂ : ℤ)
    (f : X ⟶ FoamCat.shiftObj X' q₁) (g : Y ⟶ FoamCat.shiftObj Y' q₂) :
    (closedTensorQ q₁ q₂ f g).val = Web.tmul f.val g.val := rfl

/-- The `T = 0` relation is preserved by closed disjoint union in the left quantum argument. -/
theorem closedTensorQ_teeRel_left {X X' Y Y' : FoamCat P k Empty} (q₁ q₂ : ℤ)
    {f f' : X ⟶ FoamCat.shiftObj X' q₁} (hf : FoamCat.teeRel f f')
    (g : Y ⟶ FoamCat.shiftObj Y' q₂) :
    FoamCat.teeRel (closedTensorQ q₁ q₂ f g) (closedTensorQ q₁ q₂ f' g) := by
  obtain ⟨N, hN, heq⟩ := mem_teeFoamSub.1 hf
  have hfoam : IsFoam P k (closedTensor.obj X Y).web (closedTensor.obj X' Y').web
      ((closedTensor.obj X' Y').shift + (q₁ + q₂) - (closedTensor.obj X Y).shift - 4)
      (Web.tmul N g.val) := by
    have h := (hN.tmul g.property).reindex emptyEmbed
    rw [closedTensorWeb_proj, (hN.supported.tmul g.property.supported).proj_mul] at h
    exact h.of_eq (by
      change (X'.shift + q₁ - X.shift - 4) + (Y'.shift + q₂ - Y.shift) =
        (X'.shift + Y'.shift) + (q₁ + q₂) - (X.shift + Y.shift) - 4
      ring)
  refine mem_teeFoamSub.2 ⟨Web.tmul N g.val, hfoam, ?_⟩
  ext σ τ
  simp only [Matrix.smul_apply, smul_eq_mul, Web.tmul_apply, Matrix.sub_apply, closedTensorQ_val]
  have h := congrFun₂ heq (σ ∘ Sum.inl) (τ ∘ Sum.inl)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at h
  linear_combination g.val (σ ∘ Sum.inr) (τ ∘ Sum.inr) * h

/-- The `T = 0` relation is preserved by closed disjoint union in the right quantum argument. -/
theorem closedTensorQ_teeRel_right {X X' Y Y' : FoamCat P k Empty} (q₁ q₂ : ℤ)
    (f : X ⟶ FoamCat.shiftObj X' q₁) {g g' : Y ⟶ FoamCat.shiftObj Y' q₂}
    (hg : FoamCat.teeRel g g') :
    FoamCat.teeRel (closedTensorQ q₁ q₂ f g) (closedTensorQ q₁ q₂ f g') := by
  obtain ⟨N, hN, heq⟩ := mem_teeFoamSub.1 hg
  have hfoam : IsFoam P k (closedTensor.obj X Y).web (closedTensor.obj X' Y').web
      ((closedTensor.obj X' Y').shift + (q₁ + q₂) - (closedTensor.obj X Y).shift - 4)
      (Web.tmul f.val N) := by
    have h := (f.property.tmul hN).reindex emptyEmbed
    rw [closedTensorWeb_proj, (f.property.supported.tmul hN.supported).proj_mul] at h
    exact h.of_eq (by
      change (X'.shift + q₁ - X.shift) + (Y'.shift + q₂ - Y.shift - 4) =
        (X'.shift + Y'.shift) + (q₁ + q₂) - (X.shift + Y.shift) - 4
      ring)
  refine mem_teeFoamSub.2 ⟨Web.tmul f.val N, hfoam, ?_⟩
  ext σ τ
  simp only [Matrix.smul_apply, smul_eq_mul, Web.tmul_apply, Matrix.sub_apply, closedTensorQ_val]
  have h := congrFun₂ heq (σ ∘ Sum.inr) (τ ∘ Sum.inr)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at h
  linear_combination f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) * h

/-- The `T = 0` relation is preserved by `closedTensor.map` in the left argument. -/
theorem closedTensor_teeRel_left {X X' Y Y' : FoamCat P k Empty}
    {f f' : X ⟶ X'} (hf : FoamCat.teeRel f f') (g : Y ⟶ Y') :
    FoamCat.teeRel (closedTensor.map f g) (closedTensor.map f' g) := by
  obtain ⟨N, hN, heq⟩ := mem_teeFoamSub.1 hf
  have hfoam : IsFoam P k (closedTensor.obj X Y).web (closedTensor.obj X' Y').web
      ((closedTensor.obj X' Y').shift - (closedTensor.obj X Y).shift - 4)
      (Web.tmul N g.val) := by
    have h := (hN.tmul g.property).reindex emptyEmbed
    rw [closedTensorWeb_proj, (hN.supported.tmul g.property.supported).proj_mul] at h
    exact h.of_eq (by
      change (X'.shift - X.shift - 4) + (Y'.shift - Y.shift) =
        (X'.shift + Y'.shift) - (X.shift + Y.shift) - 4
      ring)
  refine mem_teeFoamSub.2 ⟨Web.tmul N g.val, hfoam, ?_⟩
  ext σ τ
  simp only [Matrix.smul_apply, smul_eq_mul, Web.tmul_apply, Matrix.sub_apply, closedTensor_map_val]
  have h := congrFun₂ heq (σ ∘ Sum.inl) (τ ∘ Sum.inl)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at h
  linear_combination g.val (σ ∘ Sum.inr) (τ ∘ Sum.inr) * h

/-- The `T = 0` relation is preserved by `closedTensor.map` in the right argument. -/
theorem closedTensor_teeRel_right {X X' Y Y' : FoamCat P k Empty}
    (f : X ⟶ X') {g g' : Y ⟶ Y'} (hg : FoamCat.teeRel g g') :
    FoamCat.teeRel (closedTensor.map f g) (closedTensor.map f g') := by
  obtain ⟨N, hN, heq⟩ := mem_teeFoamSub.1 hg
  have hfoam : IsFoam P k (closedTensor.obj X Y).web (closedTensor.obj X' Y').web
      ((closedTensor.obj X' Y').shift - (closedTensor.obj X Y).shift - 4)
      (Web.tmul f.val N) := by
    have h := (f.property.tmul hN).reindex emptyEmbed
    rw [closedTensorWeb_proj, (f.property.supported.tmul hN.supported).proj_mul] at h
    exact h.of_eq (by
      change (X'.shift - X.shift) + (Y'.shift - Y.shift - 4) =
        (X'.shift + Y'.shift) - (X.shift + Y.shift) - 4
      ring)
  refine mem_teeFoamSub.2 ⟨Web.tmul f.val N, hfoam, ?_⟩
  ext σ τ
  simp only [Matrix.smul_apply, smul_eq_mul, Web.tmul_apply, Matrix.sub_apply, closedTensor_map_val]
  have h := congrFun₂ heq (σ ∘ Sum.inr) (τ ∘ Sum.inr)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at h
  linear_combination f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl) * h

/-- Disjoint union of reduced closed foam objects. -/
abbrev closedTensor₀Obj (X Y : FoamCat₀ P k Empty) : FoamCat₀ P k Empty :=
  (FoamCat₀.reduce P k Empty).obj (closedTensor.obj X.as Y.as)

/-- Disjoint union of reduced closed foam arrows. -/
def closedTensor₀Map {X X' Y Y' : FoamCat₀ P k Empty} (f : X ⟶ X') (g : Y ⟶ Y') :
    closedTensor₀Obj X Y ⟶ closedTensor₀Obj X' Y' :=
  Quot.liftOn f
    (fun a => Quot.liftOn g (fun b => (FoamCat₀.reduce P k Empty).map (closedTensor.map a b))
      (fun _ _ h => CategoryTheory.Quotient.sound _
        (closedTensor_teeRel_right a ((HomRel.compClosure_iff_self _ _ _).1 h))))
    (by
      intro _ _ h
      induction g using Quot.ind
      exact CategoryTheory.Quotient.sound _
        (closedTensor_teeRel_left ((HomRel.compClosure_iff_self _ _ _).1 h) _))

@[simp] theorem closedTensor₀Map_reduce {X X' Y Y' : FoamCat P k Empty}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    closedTensor₀Map ((FoamCat₀.reduce P k Empty).map f) ((FoamCat₀.reduce P k Empty).map g) =
      (FoamCat₀.reduce P k Empty).map (closedTensor.map f g) := rfl

/-- Disjoint union descends to a biadditive pairing on `FoamCat₀ P k Empty`. -/
def closedTensor₀ :
    Pairing (FoamCat₀ P k Empty) (FoamCat₀ P k Empty) (FoamCat₀ P k Empty) where
  obj := closedTensor₀Obj
  map := closedTensor₀Map
  map_id X Y := by
    change (FoamCat₀.reduce P k Empty).map (closedTensor.map (𝟙 X.as) (𝟙 Y.as)) = _
    rw [closedTensor.map_id]
    exact (FoamCat₀.reduce P k Empty).map_id _
  map_comp {X X' X'' Y Y' Y''} f f' g g' := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f
    obtain ⟨f', rfl⟩ := FoamCat₀.map_surjective (X := X'.as) (Y := X''.as) f'
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := Y.as) (Y := Y'.as) g
    obtain ⟨g', rfl⟩ := FoamCat₀.map_surjective (X := Y'.as) (Y := Y''.as) g'
    simp only [← CategoryTheory.Functor.map_comp, closedTensor₀Map_reduce, closedTensor.map_comp]
  map_add_left {X X' Y Y'} f f' g := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f
    obtain ⟨f', rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f'
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := Y.as) (Y := Y'.as) g
    rw [← (FoamCat₀.reduce P k Empty).map_add (f := f) (g := f'), closedTensor₀Map_reduce,
      closedTensor₀Map_reduce, closedTensor₀Map_reduce, ← (FoamCat₀.reduce P k Empty).map_add]
    exact congrArg (FoamCat₀.reduce P k Empty).map (closedTensor.map_add_left f f' g)
  map_add_right {X X' Y Y'} f g g' := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := Y.as) (Y := Y'.as) g
    obtain ⟨g', rfl⟩ := FoamCat₀.map_surjective (X := Y.as) (Y := Y'.as) g'
    rw [← (FoamCat₀.reduce P k Empty).map_add (f := g) (g := g'), closedTensor₀Map_reduce,
      closedTensor₀Map_reduce, closedTensor₀Map_reduce, ← (FoamCat₀.reduce P k Empty).map_add]
    exact congrArg (FoamCat₀.reduce P k Empty).map (closedTensor.map_add_right f g g')

/-- Disjoint union of reduced quantum-shifted closed arrows. -/
def closedTensor₀QRaw {X X' Y Y' : FoamCat P k Empty} (q₁ q₂ : ℤ)
    (f : (FoamCat₀.reduce P k Empty).obj X ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj X' q₁))
    (g : (FoamCat₀.reduce P k Empty).obj Y ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj Y' q₂)) :
    (FoamCat₀.reduce P k Empty).obj (closedTensor.obj X Y) ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj (closedTensor.obj X' Y') (q₁ + q₂)) :=
  Quot.map₂ (closedTensorQ q₁ q₂)
    (fun f _ _ hg => HomRel.CompClosure.of
      (closedTensorQ_teeRel_right q₁ q₂ f ((HomRel.compClosure_iff_self _ _ _).1 hg)))
    (fun _ _ g hf => HomRel.CompClosure.of
      (closedTensorQ_teeRel_left q₁ q₂ ((HomRel.compClosure_iff_self _ _ _).1 hf) g)) f g

/-- Bilinear disjoint union on reduced quantum-shifted closed Hom modules. -/
def closedTensor₀Q (X X' Y Y' : FoamCat P k Empty) (q₁ q₂ : ℤ) :
    ((FoamCat₀.reduce P k Empty).obj X ⟶
        (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj X' q₁)) →ₗ[k]
      ((FoamCat₀.reduce P k Empty).obj Y ⟶
          (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj Y' q₂)) →ₗ[k]
        ((FoamCat₀.reduce P k Empty).obj (closedTensor.obj X Y) ⟶
          (FoamCat₀.reduce P k Empty).obj
            (FoamCat.shiftObj (closedTensor.obj X' Y') (q₁ + q₂))) :=
  LinearMap.mk₂ k (closedTensor₀QRaw q₁ q₂)
    (fun f f' g => by
      obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective f
      obtain ⟨f', rfl⟩ := FoamCat₀.map_surjective f'
      obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective g
      rw [← (FoamCat₀.reduce P k Empty).map_add (f := f) (g := f')]
      have hadd : closedTensorQ q₁ q₂ (f + f') g =
          closedTensorQ q₁ q₂ f g + closedTensorQ q₁ q₂ f' g :=
        FoamCat.hom_ext (Web.add_tmul f.val f'.val g.val)
      exact (congrArg (FoamCat₀.reduce P k Empty).map hadd).trans
        ((FoamCat₀.reduce P k Empty).map_add))
    (fun a f g => by
      obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective f
      obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective g
      rw [← (FoamCat₀.reduce P k Empty).map_smul a f]
      have hsm : closedTensorQ q₁ q₂ (a • f) g = a • closedTensorQ q₁ q₂ f g := by
        apply FoamCat.hom_ext
        ext σ τ
        simp only [closedTensorQ_val, FoamCat.smul_val, Web.tmul_apply, Matrix.smul_apply,
          Algebra.smul_def]
        ring
      exact (congrArg (FoamCat₀.reduce P k Empty).map hsm).trans
        ((FoamCat₀.reduce P k Empty).map_smul a _))
    (fun f g g' => by
      obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective f
      obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective g
      obtain ⟨g', rfl⟩ := FoamCat₀.map_surjective g'
      rw [← (FoamCat₀.reduce P k Empty).map_add (f := g) (g := g')]
      have hadd : closedTensorQ q₁ q₂ f (g + g') =
          closedTensorQ q₁ q₂ f g + closedTensorQ q₁ q₂ f g' :=
        FoamCat.hom_ext (Web.tmul_add f.val g.val g'.val)
      exact (congrArg (FoamCat₀.reduce P k Empty).map hadd).trans
        ((FoamCat₀.reduce P k Empty).map_add))
    (fun a f g => by
      obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective f
      obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective g
      rw [← (FoamCat₀.reduce P k Empty).map_smul a g]
      have hsm : closedTensorQ q₁ q₂ f (a • g) = a • closedTensorQ q₁ q₂ f g := by
        apply FoamCat.hom_ext
        ext σ τ
        simp only [closedTensorQ_val, FoamCat.smul_val, Web.tmul_apply, Matrix.smul_apply,
          Algebra.smul_def]
        ring
      exact (congrArg (FoamCat₀.reduce P k Empty).map hsm).trans
        ((FoamCat₀.reduce P k Empty).map_smul a _))

@[simp] theorem closedTensor₀Q_reduce {X X' Y Y' : FoamCat P k Empty} (q₁ q₂ : ℤ)
    (f : X ⟶ FoamCat.shiftObj X' q₁) (g : Y ⟶ FoamCat.shiftObj Y' q₂) :
    closedTensor₀Q X X' Y Y' q₁ q₂ ((FoamCat₀.reduce P k Empty).map f)
        ((FoamCat₀.reduce P k Empty).map g) =
      (FoamCat₀.reduce P k Empty).map (closedTensorQ q₁ q₂ f g) := rfl

/-- Interchange law for quantum-shifted closed disjoint union with degree-zero postcomposition. -/
theorem closedTensorQ_comp_right {X X' X'' Y Y' Y'' : FoamCat P k Empty} (q₁ q₂ : ℤ)
    (f : X ⟶ FoamCat.shiftObj X' q₁) (g : Y ⟶ FoamCat.shiftObj Y' q₂)
    (α : X' ⟶ X'') (β : Y' ⟶ Y'') :
    closedTensorQ q₁ q₂ (f ≫ FoamCat.shiftMap q₁ α) (g ≫ FoamCat.shiftMap q₂ β) =
      closedTensorQ q₁ q₂ f g ≫ FoamCat.shiftMap (q₁ + q₂) (closedTensor.map α β) := by
  apply FoamCat.hom_ext
  change Web.tmul (f.val ⬝ α.val) (g.val ⬝ β.val) =
    Web.tmul f.val g.val ⬝ (closedTensor.map α β).val
  rw [closedTensor_map_val, Web.tmul_mul_tmul]

/-- Reduced interchange law for quantum-shifted closed disjoint union. -/
theorem closedTensor₀Q_comp_right {X X' X'' Y Y' Y'' : FoamCat P k Empty} (q₁ q₂ : ℤ)
    (f : (FoamCat₀.reduce P k Empty).obj X ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj X' q₁))
    (g : (FoamCat₀.reduce P k Empty).obj Y ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj Y' q₂))
    (α : X' ⟶ X'') (β : Y' ⟶ Y'') :
    closedTensor₀Q X X'' Y Y'' q₁ q₂
        (f ≫ (FoamCat₀.reduce P k Empty).map (FoamCat.shiftMap q₁ α))
        (g ≫ (FoamCat₀.reduce P k Empty).map (FoamCat.shiftMap q₂ β)) =
      closedTensor₀Q X X' Y Y' q₁ q₂ f g ≫
        (FoamCat₀.reduce P k Empty).map (FoamCat.shiftMap (q₁ + q₂) (closedTensor.map α β)) := by
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective f
  obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective g
  simp only [← CategoryTheory.Functor.map_comp, closedTensor₀Q_reduce, closedTensorQ_comp_right]

/-- Summing foam arrows sums their underlying matrices. -/
theorem foam_sum_val {A B : FoamCat P k Empty} {ι : Type} [Fintype ι] (u : ι → (A ⟶ B)) :
    (∑ i, u i).val = ∑ i, (u i).val :=
  map_sum (foamSub P k A.web B.web (B.shift - A.shift)).subtype u Finset.univ

/-- `FoamCat₀.reduce` preserves finite sums of foam arrows. -/
theorem reduce_map_sum {A B : FoamCat P k Empty} {ι : Type} (s : Finset ι) (u : ι → (A ⟶ B)) :
    (FoamCat₀.reduce P k Empty).map (∑ i ∈ s, u i) =
      ∑ i ∈ s, (FoamCat₀.reduce P k Empty).map (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (FoamCat₀.reduce P k Empty).map_zero A B
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, (FoamCat₀.reduce P k Empty).map_add, ih]

end ClosedTensor

/-! ### Part 2: Object-level Hom tensor isomorphism by strong induction on `Fintype.card X.E` -/

open Classical in
/-- Polymorphic direct-sum inclusion matching `QuantumSum.bilinear` and `GComplex.sumIncl`. -/
def objSumIncl {k ι : Type} [CommRing k] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (i : ι) :
    M i →ₗ[k] (⨁ j, M j) :=
  DirectSum.lof k ι M i

open Classical in
theorem toModule_objSumIncl {k ι : Type} [CommRing k] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    {N : Type} [AddCommGroup N] [Module k N]
    (φ : ∀ i, M i →ₗ[k] N) (i : ι) (x : M i) :
    DirectSum.toModule k ι N φ (objSumIncl (k := k) M i x) = φ i x := by
  unfold objSumIncl
  simp only [DirectSum.toModule_lof]

open Classical in
theorem toModule_sumIncl {k ι : Type} [CommRing k] (A : ι → GComplex k)
    {N : Type} [AddCommGroup N] [Module k N]
    (φ : ∀ i, (A i).V →ₗ[k] N) (i : ι) (x : (A i).V) :
    DirectSum.toModule k ι N φ (GComplex.sumIncl A i x) = φ i x :=
  toModule_objSumIncl (fun j => (A j).V) φ i x

open Classical in
theorem toModule_homIncl {R : Type} [CommRing R] [Invertible (2 : R)]
    {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}
    {K L : Cx (FoamCat P k Empty)} {N : Type} [AddCommGroup N] [Module k N]
    (φ : ∀ q : ℤ, (FoamCat.Reduced.homComplexQ K L q).V →ₗ[k] N) (q : ℤ)
    (x : (FoamCat.Reduced.homComplexQ K L q).V) :
    DirectSum.toModule k ℤ N φ (FoamCat.Reduced.homIncl K L q x) = φ q x :=
  toModule_sumIncl
    (FoamCat₀.homComplexQ (FoamCat₀.reduceCx.obj K) (FoamCat₀.reduceCx.obj L)) φ q x

open Classical in
theorem objSum_ext {k ι : Type} [CommRing k] (M : ι → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    {N : Type} [AddCommGroup N] [Module k N]
    {f g : (⨁ j, M j) →ₗ[k] N}
    (h : ∀ i x, f (objSumIncl (k := k) M i x) = g (objSumIncl (k := k) M i x)) :
    f = g := by
  unfold objSumIncl at h
  exact DirectSum.linearMap_ext k fun i => LinearMap.ext fun x => h i x

/-- Shifting `X` by `s` then `q` equals shifting by `s + q`. -/
theorem shiftObj_shiftObj {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    (X : FoamCat P k Empty) (s q : ℤ) :
    FoamCat.shiftObj (FoamCat.shiftObj X s) q = FoamCat.shiftObj X (s + q) := by
  change (⟨X.E, X.web, (X.shift + s) + q⟩ : FoamCat P k Empty) = ⟨X.E, X.web, X.shift + (s + q)⟩
  rw [add_assoc]

/-- Shifting `X.shiftObj q` by `1` equals `X.shiftObj (q + 1)`. -/
theorem shiftBy_one_eq {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    (X : FoamCat P k Empty) (q : ℤ) :
    (FoamCat.shiftObj X q).shiftBy 1 = FoamCat.shiftObj X (q + 1) := by
  change (⟨X.E, X.web, (X.shift + q) + 1⟩ : FoamCat P k Empty) = ⟨X.E, X.web, X.shift + (q + 1)⟩
  rw [add_assoc]

/-- Shifting `X.shiftObj q` by `-1` equals `X.shiftObj (q - 1)`. -/
theorem shiftBy_neg_one_eq {R : Type} [CommRing R] {P : Pigments R} {k : Type}
    (X : FoamCat P k Empty) (q : ℤ) :
    (FoamCat.shiftObj X q).shiftBy (-1) = FoamCat.shiftObj X (q - 1) := by
  change (⟨X.E, X.web, (X.shift + q) + (-1)⟩ : FoamCat P k Empty) =
    ⟨X.E, X.web, X.shift + (q - 1)⟩
  rw [add_assoc, ← sub_eq_add_neg]

section ObjectLevel

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Relabelling isomorphism directly between two objects whose webs and shifts match. -/
def relabelIsoEq {X Y : FoamCat P k Empty} (e : X.E ≃ Y.E)
    (hweb : X.web.relabel e = Y.web) (hshift : X.shift = Y.shift) : X ≅ Y where
  hom := FoamCat.homMk (X.web.relabelMat e) (by
    rw [← hweb, ← hshift, sub_self]
    exact IsFoam.relabel X.web e)
  inv := FoamCat.homMk (X.web.relabelMat e).transpose (by
    rw [← hweb, ← hshift, sub_self, Web.transpose_relabelMat]
    simpa only [Web.relabel_relabel_symm] using IsFoam.relabel (P := P) (k := k) (X.web.relabel e)
      e.symm)
  hom_inv_id := FoamCat.hom_ext (X.web.relabelMat_mul_transpose e)
  inv_hom_id := FoamCat.hom_ext
    (show (X.web.relabelMat e).transpose ⬝ X.web.relabelMat e = Y.web.proj from
      hweb ▸ X.web.transpose_mul_relabelMat e)

/-- Helper: two shifted morphisms with equal matrices have `HEq` reductions. -/
theorem reduce_hom_heq {X Y : FoamCat P k Empty} {q₁ q₂ : ℤ} (hq : q₁ = q₂)
    (f : X ⟶ FoamCat.shiftObj Y q₁) (g : X ⟶ FoamCat.shiftObj Y q₂)
    (h : f.val = g.val) :
    HEq ((FoamCat₀.reduce P k Empty).map f) ((FoamCat₀.reduce P k Empty).map g) := by
  subst hq
  exact heq_of_eq (congrArg (FoamCat₀.reduce P k Empty).map (FoamCat.hom_ext h))

/-- The canonical empty closed foam object (shift zero). -/
abbrev emptyObj (P : Pigments R) (k : Type) : FoamCat P k Empty :=
  MovieTool.BentMorse.empty 0

/-- The equivalence `Empty ≃ Empty ⊕ Empty`. -/
def emptySumEmptyEquiv : Empty ≃ Empty ⊕ Empty where
  toFun := Empty.elim
  invFun := fun | .inl e => e | .inr e => e
  left_inv e := nomatch e
  right_inv := fun | .inl e => nomatch e | .inr e => nomatch e

/-- Canonical isomorphism `∅ ≅ ∅ ⊔ ∅` in `FoamCat P k Empty`. -/
def vacuumTensorIso :
    emptyObj P k ≅ closedTensor.obj (emptyObj P k) (emptyObj P k) :=
  relabelIsoEq emptySumEmptyEquiv
    (Web.ext (Equiv.ext fun p => (emptySumEmptyEquiv.symm p).elim)
      (Function.Embedding.ext fun p => p.elim))
    rfl

/-- The matrix of `vacuumTensorIso.hom` has every entry equal to `1`. -/
theorem vacuumTensorIso_hom_val (σ : Empty → Bool) (τ : Empty ⊕ Empty → Bool) :
    (vacuumTensorIso (P := P) (k := k)).hom.val σ τ = 1 := by
  change ((emptyObj P k).web.relabelMat emptySumEmptyEquiv : Matrix _ _ R) σ τ = 1
  rw [Web.relabelMat]
  exact Web.chi_pos ⟨(fun p _ => nomatch p), funext fun e => nomatch e⟩

/-- The matrix of `vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ f g`. -/
theorem vacuumTensor_closedTensorQ_val {X Y : FoamCat P k Empty} (q₁ q₂ : ℤ)
    (f : emptyObj P k ⟶ FoamCat.shiftObj X q₁) (g : emptyObj P k ⟶ FoamCat.shiftObj Y q₂)
    (σ : Empty → Bool) (τ : X.E ⊕ Y.E → Bool) :
    (vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ f g).val σ τ =
      f.val σ (τ ∘ Sum.inl) * g.val σ (τ ∘ Sum.inr) := by
  change (∑ μ : Empty ⊕ Empty → Bool,
    vacuumTensorIso.hom.val σ μ * Web.tmul f.val g.val μ τ) = _
  let μ₀ : Empty ⊕ Empty → Bool := fun x => (emptySumEmptyEquiv.symm x).elim
  rw [Finset.sum_eq_single μ₀]
  · rw [vacuumTensorIso_hom_val, one_mul, Web.tmul_apply]
    have h1 : μ₀ ∘ Sum.inl = σ := funext fun e => nomatch e
    have h2 : μ₀ ∘ Sum.inr = σ := funext fun e => nomatch e
    rw [h1, h2]
  · intro μ _ hμ
    exact (hμ (funext fun x => (emptySumEmptyEquiv.symm x).elim)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Canonical isomorphism `Y ≅ ∅ ⊔ Y` in `FoamCat P k Empty`. -/
def vacuumLeftIso (Y : FoamCat P k Empty) : Y ≅ closedTensor.obj (emptyObj P k) Y :=
  relabelIsoEq (Equiv.emptySum Empty Y.E).symm
    (by
      ext p
      · cases p with
        | inl e => exact e.elim
        | inr y => rfl
      · exact p.elim)
    (zero_add _).symm

/-- The full quantum-graded reduced Hom space `⨁ q, (∅ ⟶₀ X[q])`. -/
abbrev objHom (X : FoamCat P k Empty) : Type :=
  ⨁ q : ℤ, ((FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
    (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj X q))

/-- Include a quantum-degree-`q` reduced arrow into `objHom X`. -/
def objIncl (X : FoamCat P k Empty) (q : ℤ) :
    ((FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj X q)) →ₗ[k] objHom X :=
  objSumIncl
    (fun q => (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj X q)) q

theorem objHom_ext {X : FoamCat P k Empty} {W : Type} [AddCommGroup W] [Module k W]
    {f g : objHom X →ₗ[k] W} (h : ∀ q x, f (objIncl X q x) = g (objIncl X q x)) : f = g :=
  objSum_ext _ h

open Classical in
theorem toModule_objIncl {X : FoamCat P k Empty} {N : Type} [AddCommGroup N] [Module k N]
    (φ : ∀ q : ℤ, ((FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj X q)) →ₗ[k] N) (q : ℤ)
    (f : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj X q)) :
    DirectSum.toModule k ℤ N φ (objIncl X q f) = φ q f :=
  toModule_objSumIncl
    (fun r : ℤ => (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj X r))
    φ q f

theorem objIncl_congr {X : FoamCat P k Empty} {q₁ q₂ : ℤ} (hq : q₁ = q₂)
    (f : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj X q₁))
    (g : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj X q₂))
    (hfg : HEq f g) : objIncl X q₁ f = objIncl X q₂ g := by
  subst hq
  exact congrArg (objIncl X q₁) (eq_of_heq hfg)

theorem reduce_comp_eqToHom_heq {A B C : FoamCat P k Empty} (hBC : B = C)
    (f : (FoamCat₀.reduce P k Empty).obj A ⟶ (FoamCat₀.reduce P k Empty).obj B) :
    HEq (f ≫ (FoamCat₀.reduce P k Empty).map (eqToHom hBC)) f := by
  subst hBC
  simp

theorem circleObj_dotCap_cup_heq {W : FoamCat P k Empty} {q q' : ℤ} (hq : q' = q)
    {A : FoamCat P k Empty} (h1 : (FoamCat.shiftObj W q).shiftBy 1 = A)
    (h2 : A = (FoamCat.shiftObj W q').shiftBy 1)
    (f : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj W.circleObject q)) :
    HEq (f ≫ (FoamCat₀.reduce P k Empty).map
          (((FoamCat.shiftObj W q).circleDotCap ≫ eqToHom h1) ≫
            eqToHom h2 ≫ (FoamCat.shiftObj W q').circleCup))
      (f ≫ (FoamCat₀.reduce P k Empty).map
        ((FoamCat.shiftObj W q).circleDotCap ≫ (FoamCat.shiftObj W q).circleCup)) := by
  subst hq; subst h1; simp

theorem circleObj_cap_dotCup_heq {W : FoamCat P k Empty} {q q' : ℤ} (hq : q' = q)
    {A : FoamCat P k Empty} (h1 : (FoamCat.shiftObj W q).shiftBy (-1) = A)
    (h2 : A = (FoamCat.shiftObj W q').shiftBy (-1))
    (f : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj W.circleObject q)) :
    HEq (f ≫ (FoamCat₀.reduce P k Empty).map
          (((FoamCat.shiftObj W q).circleCap ≫ eqToHom h1) ≫
            eqToHom h2 ≫ (FoamCat.shiftObj W q').circleDotCup))
      (f ≫ (FoamCat₀.reduce P k Empty).map
        ((FoamCat.shiftObj W q).circleCap ≫ (FoamCat.shiftObj W q).circleDotCup)) := by
  subst hq; subst h1; simp

/-- Postcomposition on `objHom` by a degree-zero foam arrow. -/
def objPostcomp {X Y : FoamCat P k Empty} (α : X ⟶ Y) : objHom X →ₗ[k] objHom Y :=
  DirectSum.toModule k ℤ (objHom Y) fun q =>
    (objIncl Y q).comp
      ((Linear.comp (S := k) _ _ _).flip
        ((FoamCat₀.reduce P k Empty).map (FoamCat.shiftMap q α)))

@[simp] theorem objPostcomp_incl {X Y : FoamCat P k Empty} (α : X ⟶ Y) (q : ℤ)
    (f : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj X q)) :
    objPostcomp α (objIncl X q f) =
      objIncl Y q (f ≫ (FoamCat₀.reduce P k Empty).map (FoamCat.shiftMap q α)) :=
  toModule_objIncl _ q f

theorem objPostcomp_id (X : FoamCat P k Empty) : objPostcomp (𝟙 X) = LinearMap.id := by
  refine objHom_ext fun q f => ?_
  rw [objPostcomp_incl, LinearMap.id_apply]
  have h : FoamCat.shiftMap q (𝟙 X) = 𝟙 (FoamCat.shiftObj X q) := Subtype.ext rfl
  rw [h, (FoamCat₀.reduce P k Empty).map_id, Category.comp_id]

theorem objPostcomp_comp {X Y Z : FoamCat P k Empty} (α : X ⟶ Y) (β : Y ⟶ Z) :
    objPostcomp (α ≫ β) = (objPostcomp β).comp (objPostcomp α) := by
  refine objHom_ext fun q f => ?_
  rw [objPostcomp_incl, LinearMap.comp_apply, objPostcomp_incl, objPostcomp_incl]
  have h : FoamCat.shiftMap q (α ≫ β) = FoamCat.shiftMap q α ≫ FoamCat.shiftMap q β :=
    Subtype.ext rfl
  rw [h, (FoamCat₀.reduce P k Empty).map_comp, Category.assoc]

/-- An isomorphism in `FoamCat P k Empty` induces a linear equivalence on `objHom`. -/
def objPostcompIso {X Y : FoamCat P k Empty} (e : X ≅ Y) : objHom X ≃ₗ[k] objHom Y :=
  LinearEquiv.ofLinearMap (objPostcomp e.hom) (objPostcomp e.inv)
    (by rw [← objPostcomp_comp, e.inv_hom_id, objPostcomp_id])
    (by rw [← objPostcomp_comp, e.hom_inv_id, objPostcomp_id])

/-- Reindexing `objHom (shiftObj X s)` onto `objHom X`. -/
def objShiftEquiv (X : FoamCat P k Empty) (s : ℤ) :
    objHom (FoamCat.shiftObj X s) ≃ₗ[k] objHom X :=
  LinearEquiv.ofLinearMap
    (DirectSum.toModule k ℤ (objHom X) fun q =>
      (objIncl X (s + q)).comp
        ((Linear.comp (S := k) _ _ _).flip
          ((FoamCat₀.reduce P k Empty).map (eqToHom (shiftObj_shiftObj X s q)))))
    (DirectSum.toModule k ℤ (objHom (FoamCat.shiftObj X s)) fun q =>
      (objIncl (FoamCat.shiftObj X s) (q - s)).comp
        ((Linear.comp (S := k) _ _ _).flip
          ((FoamCat₀.reduce P k Empty).map
            (eqToHom (by rw [shiftObj_shiftObj, add_sub_cancel])))))
    (objHom_ext fun q f => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [toModule_objIncl]
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, Linear.comp_apply,
        Linear.leftComp_apply]
      rw [toModule_objIncl]
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, Linear.comp_apply,
        Linear.leftComp_apply]
      apply objIncl_congr (add_sub_cancel s q)
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans]
      exact reduce_comp_eqToHom_heq _ f)
    (objHom_ext fun q f => by
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [toModule_objIncl]
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, Linear.comp_apply,
        Linear.leftComp_apply]
      rw [toModule_objIncl]
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, Linear.comp_apply,
        Linear.leftComp_apply]
      apply objIncl_congr (add_sub_cancel_left s q)
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans]
      exact reduce_comp_eqToHom_heq _ f)

/-- The bilinear map `objHom X → objHom Y → objHom (X ⊔ Y)`. -/
def objSplitBilinear (X Y : FoamCat P k Empty) :
    objHom X →ₗ[k] objHom Y →ₗ[k] objHom (closedTensor.obj X Y) :=
  QuantumSum.bilinear _ _ fun q₁ q₂ =>
    ((closedTensor₀Q (emptyObj P k) X (emptyObj P k) Y q₁ q₂).compr₂
      ((Linear.comp (S := k) _ _ _)
        ((FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom))).compr₂
      (objIncl (closedTensor.obj X Y) (q₁ + q₂))

/-- The object-level Hom tensor comparison `objHom X ⊗ objHom Y → objHom (X ⊔ Y)`. -/
def objSplitMap (X Y : FoamCat P k Empty) :
    objHom X ⊗[k] objHom Y →ₗ[k] objHom (closedTensor.obj X Y) :=
  TensorProduct.lift (objSplitBilinear X Y)

theorem objSplitMap_tmul (X Y : FoamCat P k Empty) (q₁ q₂ : ℤ)
    (f : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj X q₁))
    (g : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
      (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj Y q₂)) :
    objSplitMap X Y (objIncl X q₁ f ⊗ₜ[k] objIncl Y q₂ g) =
      objIncl (closedTensor.obj X Y) (q₁ + q₂)
        ((FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
          closedTensor₀Q (emptyObj P k) X (emptyObj P k) Y q₁ q₂ f g) := by
  change objSplitBilinear X Y (objIncl X q₁ f) (objIncl Y q₂ g) = _
  unfold objSplitBilinear objIncl objSumIncl
  rw [QuantumSum.bilinear_lof]
  rfl

/-- Naturality of `objSplitMap` in both variables under degree-zero foam arrows. -/
theorem objSplitMap_natural {X X' Y Y' : FoamCat P k Empty} (α : X ⟶ X') (β : Y ⟶ Y') :
    objPostcomp (closedTensor.map α β) ∘ₗ objSplitMap X Y =
      objSplitMap X' Y' ∘ₗ TensorProduct.map (objPostcomp α) (objPostcomp β) := by
  refine TensorProduct.ext (QuantumSum.bilinear_ext _ _ fun q₁ q₂ f g => ?_)
  change objPostcomp (closedTensor.map α β)
      (objSplitMap X Y (objIncl X q₁ f ⊗ₜ[k] objIncl Y q₂ g)) =
    objSplitMap X' Y' (objPostcomp α (objIncl X q₁ f) ⊗ₜ[k] objPostcomp β (objIncl Y q₂ g))
  rw [objSplitMap_tmul, objPostcomp_incl, objPostcomp_incl, objPostcomp_incl, objSplitMap_tmul,
    Category.assoc, closedTensor₀Q_comp_right]

/-- Bijectivity of `objSplitMap` is invariant under isomorphisms in the first variable. -/
theorem objSplitMap_bijective_of_iso {X X' Y : FoamCat P k Empty} (e : X ≅ X')
    (h : Function.Bijective (objSplitMap X' Y)) :
    Function.Bijective (objSplitMap X Y) := by
  let eL : objHom X ⊗[k] objHom Y ≃ₗ[k] objHom X' ⊗[k] objHom Y :=
    TensorProduct.congr (objPostcompIso e) (LinearEquiv.refl k _)
  let eR : objHom (closedTensor.obj X Y) ≃ₗ[k] objHom (closedTensor.obj X' Y) :=
    objPostcompIso
      ⟨closedTensor.map e.hom (𝟙 Y), closedTensor.map e.inv (𝟙 Y),
        by rw [← closedTensor.map_comp, e.hom_inv_id, Category.id_comp, closedTensor.map_id],
        by rw [← closedTensor.map_comp, e.inv_hom_id, Category.id_comp, closedTensor.map_id]⟩
  have hcomm : eR.toLinearMap ∘ₗ objSplitMap X Y = objSplitMap X' Y ∘ₗ eL.toLinearMap := by
    have hnat := objSplitMap_natural e.hom (𝟙 Y)
    rw [objPostcomp_id] at hnat
    exact hnat
  have hbij : Function.Bijective (eR.toLinearMap ∘ₗ objSplitMap X Y) := by
    rw [hcomm]
    exact h.comp eL.bijective
  exact (Function.Bijective.of_comp_iff' eR.bijective _).mp hbij

/-- Helper: postcomposing by `eqToHom` on objects with the same `E` preserves the matrix. -/
theorem comp_eqToHom_val {A B : FoamCat P k Empty} (he : A = B)
    (u : emptyObj P k ⟶ A) : (u ≫ eqToHom he).val = cast (by rw [he]) u.val := by
  cases he; simp

/-- Bijectivity of `objSplitMap` is invariant under shifting the first variable. -/
theorem objSplitMap_bijective_shift (X Y : FoamCat P k Empty) (s : ℤ)
    (h : Function.Bijective (objSplitMap X Y)) :
    Function.Bijective (objSplitMap (FoamCat.shiftObj X s) Y) := by
  have hobj : closedTensor.obj (FoamCat.shiftObj X s) Y =
      FoamCat.shiftObj (closedTensor.obj X Y) s := by
    change (⟨X.E ⊕ Y.E, _, (X.shift + s) + Y.shift⟩ : FoamCat P k Empty) =
      ⟨X.E ⊕ Y.E, _, (X.shift + Y.shift) + s⟩
    congr 1
    ring
  let eR : objHom (closedTensor.obj (FoamCat.shiftObj X s) Y) ≃ₗ[k]
      objHom (closedTensor.obj X Y) :=
    (objPostcompIso (eqToIso hobj)).trans (objShiftEquiv (closedTensor.obj X Y) s)
  let eL : objHom (FoamCat.shiftObj X s) ⊗[k] objHom Y ≃ₗ[k] objHom X ⊗[k] objHom Y :=
    TensorProduct.congr (objShiftEquiv X s) (LinearEquiv.refl k _)
  have hcomm : eR.toLinearMap ∘ₗ objSplitMap (FoamCat.shiftObj X s) Y =
      objSplitMap X Y ∘ₗ eL.toLinearMap := by
    refine TensorProduct.ext (QuantumSum.bilinear_ext _ _ fun q₁ q₂ f g => ?_)
    change eR (objSplitMap (FoamCat.shiftObj X s) Y
      (objIncl (FoamCat.shiftObj X s) q₁ f ⊗ₜ[k] objIncl Y q₂ g)) =
      objSplitMap X Y (objShiftEquiv X s (objIncl (FoamCat.shiftObj X s) q₁ f) ⊗ₜ[k]
        objIncl Y q₂ g)
    rw [objSplitMap_tmul]
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective f
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective g
    simp only [eR, objShiftEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofLinearMap,
      objPostcompIso, closedTensor₀Q_reduce, ← CategoryTheory.Functor.map_comp]
    rw [objPostcomp_incl, toModule_objIncl, toModule_objIncl]
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, Linear.comp_apply,
      Linear.leftComp_apply, ← CategoryTheory.Functor.map_comp, objSplitMap_tmul,
      closedTensor₀Q_reduce]
    apply objIncl_congr (add_assoc s q₁ q₂).symm
    have hsm : FoamCat.shiftMap (q₁ + q₂) (eqToHom hobj) =
        eqToHom (congrArg (fun Z => FoamCat.shiftObj Z (q₁ + q₂)) hobj) := by
      have : ∀ {A B : FoamCat P k Empty} (he : A = B),
          FoamCat.shiftMap (q₁ + q₂) (eqToHom he) =
            eqToHom (congrArg (fun Z => FoamCat.shiftObj Z (q₁ + q₂)) he) := by
        intro A B he; subst he; exact Subtype.ext rfl
      exact this hobj
    have hmat :
        (((vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ f g) ≫
            FoamCat.shiftMap (q₁ + q₂) (eqToHom hobj)) ≫
            eqToHom (shiftObj_shiftObj (closedTensor.obj X Y) s (q₁ + q₂))).val =
        (vacuumTensorIso.hom ≫
            closedTensorQ (s + q₁) q₂ (f ≫ eqToHom (shiftObj_shiftObj X s q₁)) g).val := by
      rw [hsm, comp_eqToHom_val, comp_eqToHom_val, cast_eq, cast_eq]
      have h3 : (f ≫ eqToHom (shiftObj_shiftObj X s q₁)).val = f.val := by
        rw [comp_eqToHom_val, cast_eq]
      refine Matrix.ext fun σ τ => ?_
      rw [vacuumTensor_closedTensorQ_val, vacuumTensor_closedTensorQ_val, h3]
    exact reduce_hom_heq (add_assoc s q₁ q₂).symm _ _ hmat
  have hbij : Function.Bijective (eR.toLinearMap ∘ₗ objSplitMap (FoamCat.shiftObj X s) Y) := by
    rw [hcomm]
    exact h.comp eL.bijective
  exact (Function.Bijective.of_comp_iff' eR.bijective _).mp hbij

/-! #### Circle delooping step for `objSplitMap` -/

/-- The equivalence `Option α ⊕ β ≃ Option (α ⊕ β)` moving `inl none` to `none`. -/
def optionSumEquiv (α β : Type) : Option α ⊕ β ≃ Option (α ⊕ β) where
  toFun
    | .inl none => none
    | .inl (some a) => some (.inl a)
    | .inr b => some (.inr b)
  invFun
    | none => .inl none
    | some (.inl a) => .inl (some a)
    | some (.inr b) => .inr b
  left_inv x := by rcases x with (_ | a) | b <;> rfl
  right_inv x := by rcases x with _ | (a | b) <;> rfl

/-- Canonical isomorphism `W.circleObject ⊔ Y ≅ (W ⊔ Y).circleObject`. -/
def circleTensorIso (W Y : FoamCat P k Empty) :
    closedTensor.obj W.circleObject Y ≅ (closedTensor.obj W Y).circleObject :=
  relabelIsoEq (optionSumEquiv W.E Y.E)
    (by
      ext p
      · rcases p with _ | (a | b) <;> rfl
      · exact p.elim)
    rfl

theorem circleTensorIso_cap_val (W Y : FoamCat P k Empty) :
    ((circleTensorIso W Y).hom ≫ (closedTensor.obj W Y).circleCap).val =
      Web.tmul (W.web.deathMat P) Y.web.proj := by
  refine Matrix.ext fun (σ : Option W.E ⊕ Y.E → Bool) (τ : W.E ⊕ Y.E → Bool) => ?_
  change (((W.web.addCircle.tensor Y.web).reindex emptyEmbed).relabelMat (optionSumEquiv W.E Y.E) ⬝
    ((W.web.tensor Y.web).reindex emptyEmbed).deathMat P) σ τ = _
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ (optionSumEquiv W.E Y.E).symm)]
  · rw [Web.relabelMat, Web.deathMat, Web.tmul_apply, Web.deathMat, Web.proj]
    have hcomp : (σ ∘ (optionSumEquiv W.E Y.E).symm) ∘ optionSumEquiv W.E Y.E = σ := by
      funext x; simp
    have hnone : (σ ∘ (optionSumEquiv W.E Y.E).symm) none = σ (Sum.inl none) := rfl
    have hsome : (σ ∘ (optionSumEquiv W.E Y.E).symm) ∘ some = τ ↔
        (σ ∘ Sum.inl) ∘ some = τ ∘ Sum.inl ∧ σ ∘ Sum.inr = τ ∘ Sum.inr := by
      constructor
      · intro h
        exact ⟨funext fun a => congrFun h (Sum.inl a), funext fun b => congrFun h (Sum.inr b)⟩
      · rintro ⟨h1, h2⟩
        funext x
        rcases x with a | b
        · exact congrFun h1 a
        · exact congrFun h2 b
    rw [hcomp, hnone, eq_self_iff_true, and_true, ← mul_assoc, Web.chi_mul_chi]
    by_cases hτ : σ ∘ Sum.inr = τ ∘ Sum.inr
    · rw [hτ, Matrix.diagonal_apply_eq, mul_right_comm, Web.chi_mul_chi]
      congr 1
      apply Web.chi_congr
      rw [closedTensorWeb_adm, Web.tensor_adm, closedTensorWeb_adm, Web.tensor_adm,
        Web.addCircle_adm, hsome]
      constructor
      · rintro ⟨⟨_, _⟩, ⟨hW, hY⟩, h1, _⟩
        exact ⟨⟨hW, h1⟩, hY⟩
      · rintro ⟨⟨hW, h1⟩, hY⟩
        exact ⟨⟨h1.symm ▸ hW, hτ.symm ▸ hY⟩, ⟨hW, hY⟩, h1, hτ⟩
    · rw [Matrix.diagonal_apply_ne _ hτ, mul_zero]
      have hne : ¬(((W.web.tensor Y.web).reindex emptyEmbed).Adm τ ∧
          (σ ∘ (optionSumEquiv W.E Y.E).symm) ∘ some = τ) := by
        rintro ⟨_, h⟩; exact hτ (hsome.mp h).2
      rw [Web.chi_neg (fun h => hne h.2), zero_mul]
  · intro μ _ hμ
    have hne : μ ∘ optionSumEquiv W.E Y.E ≠ σ := fun h => hμ (by
      funext x
      have := congrFun h ((optionSumEquiv W.E Y.E).symm x)
      simpa using this)
    rw [Web.relabelMat, Web.chi_neg (fun h => hne h.2), zero_mul]
  · simp

theorem circleTensorIso_dotCap_val (W Y : FoamCat P k Empty) :
    ((circleTensorIso W Y).hom ≫ (closedTensor.obj W Y).circleDotCap).val =
      Web.tmul (W.web.addCircle.dotMat P none ⬝ W.web.deathMat P) Y.web.proj := by
  refine Matrix.ext fun (σ : Option W.E ⊕ Y.E → Bool) (τ : W.E ⊕ Y.E → Bool) => ?_
  have h1 : ((circleTensorIso W Y).hom ≫ (closedTensor.obj W Y).circleDotCap).val =
      ((circleTensorIso W Y).hom.val ⬝
        (closedTensor.obj W Y).web.addCircle.dotMat P none) ⬝
        (closedTensor.obj W Y).web.deathMat P := by
    change (circleTensorIso W Y).hom.val ⬝
      ((closedTensor.obj W Y).web.addCircle.dotMat P none ⬝
        (closedTensor.obj W Y).web.deathMat P) = _
    exact (Matrix.mul_assoc _ _ _).symm
  have hdot : (circleTensorIso W Y).hom.val ⬝
      (closedTensor.obj W Y).web.addCircle.dotMat P none =
      Web.tmul (W.web.addCircle.dotMat P none) Y.web.proj ⬝ (circleTensorIso W Y).hom.val := by
    refine Matrix.ext fun (α : Option W.E ⊕ Y.E → Bool) (β : Option (W.E ⊕ Y.E) → Bool) => ?_
    change ((closedTensor.obj W.circleObject Y).web.relabelMat (optionSumEquiv W.E Y.E) ⬝
      (closedTensor.obj W Y).web.addCircle.dotMat P none) α β =
      (Web.tmul (W.web.addCircle.dotMat P none) Y.web.proj ⬝
        (closedTensor.obj W.circleObject Y).web.relabelMat (optionSumEquiv W.E Y.E)) α β
    rw [Web.dotMat, Matrix.mul_diagonal]
    have htmul_diag : Web.tmul (W.web.addCircle.dotMat P none) Y.web.proj =
        Matrix.diagonal (fun γ : Option W.E ⊕ Y.E → Bool =>
          Web.chi ((closedTensor.obj W.circleObject Y).web.Adm γ) * P.dot none (γ ∘ Sum.inl)) := by
      refine Matrix.ext fun (γ : Option W.E ⊕ Y.E → Bool) (δ : Option W.E ⊕ Y.E → Bool) => ?_
      rw [Web.tmul_apply, Web.dotMat, Web.proj]
      by_cases h : γ = δ
      · subst h
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
          mul_right_comm, Web.chi_mul_chi]
        congr 1
        apply Web.chi_congr
        change (W.web.addCircle.Adm (γ ∘ Sum.inl) ∧ Y.web.Adm (γ ∘ Sum.inr)) ↔
          ((W.web.addCircle.tensor Y.web).reindex emptyEmbed).Adm γ
        rw [closedTensorWeb_adm, Web.tensor_adm]
      · rw [Matrix.diagonal_apply_ne _ h]
        by_cases h1 : γ ∘ Sum.inl = δ ∘ Sum.inl
        · have h2 : γ ∘ Sum.inr ≠ δ ∘ Sum.inr := fun h2 => h (funext fun
            | .inl a => congrFun h1 a | .inr b => congrFun h2 b)
          rw [Matrix.diagonal_apply_ne _ h2, mul_zero]
        · rw [Matrix.diagonal_apply_ne _ h1, zero_mul]
    rw [htmul_diag, Matrix.diagonal_mul, Web.relabelMat]
    by_cases hβ : β ∘ optionSumEquiv W.E Y.E = α
    · by_cases hA : (closedTensor.obj W.circleObject Y).web.Adm α
      · have hB : (closedTensor.obj W Y).web.addCircle.Adm β := by
          rw [Web.addCircle_adm]
          change ((W.web.tensor Y.web).reindex emptyEmbed).Adm (β ∘ some)
          rw [closedTensorWeb_adm, Web.tensor_adm]
          have hA' : W.web.addCircle.Adm (α ∘ Sum.inl) ∧ Y.web.Adm (α ∘ Sum.inr) := by
            have hA0 : ((W.web.addCircle.tensor Y.web).reindex emptyEmbed).Adm α := hA
            rwa [closedTensorWeb_adm, Web.tensor_adm] at hA0
          rw [Web.addCircle_adm] at hA'
          refine ⟨?_, ?_⟩
          · convert hA'.1 using 1
            funext a; exact congrFun hβ (Sum.inl (some a))
          · convert hA'.2 using 1
            funext b; exact congrFun hβ (Sum.inr b)
        have hdot_eq : P.dot none β = P.dot none (α ∘ Sum.inl) := by
          unfold Pigments.dot
          have : β none = α (Sum.inl none) := congrFun hβ (Sum.inl none)
          simp [this]
        rw [Web.chi_pos ⟨hA, hβ⟩, Web.chi_pos hB, Web.chi_pos hA, hdot_eq]
        ring
      · rw [Web.chi_neg (fun h => hA h.1), Web.chi_neg hA, zero_mul, zero_mul, zero_mul]
    · rw [Web.chi_neg (fun h => hβ h.2), zero_mul, mul_zero]
  rw [h1, hdot, Matrix.mul_assoc]
  change (Web.tmul (W.web.addCircle.dotMat P none) Y.web.proj ⬝
    ((circleTensorIso W Y).hom ≫ (closedTensor.obj W Y).circleCap).val) σ τ = _
  rw [circleTensorIso_cap_val, Web.tmul_mul_tmul, (Web.supported_proj Y.web).mul_proj]

/-- Delooping `objHom W.circleObject ≃ objHom W × objHom W` via `circleTargetHomEquiv`. -/
def circleObjDecomp (W : FoamCat P k Empty) :
    objHom W.circleObject ≃ₗ[k] objHom W × objHom W := by
  let F := FoamCat₀.reduce P k Empty
  let fwd : objHom W.circleObject →ₗ[k] objHom W × objHom W :=
    DirectSum.toModule k ℤ (objHom W × objHom W) fun q =>
      LinearMap.prod
        ((objIncl W (q + 1)).comp
          ((Linear.comp (S := k) _ _ _).flip
            (F.map ((FoamCat.shiftObj W q).circleDotCap ≫ eqToHom (shiftBy_one_eq W q)))))
        ((objIncl W (q - 1)).comp
          ((Linear.comp (S := k) _ _ _).flip
            (F.map ((FoamCat.shiftObj W q).circleCap ≫ eqToHom (shiftBy_neg_one_eq W q)))))
  let inv1 : objHom W →ₗ[k] objHom W.circleObject :=
    DirectSum.toModule k ℤ (objHom W.circleObject) fun q =>
      (objIncl W.circleObject (q - 1)).comp
        ((Linear.comp (S := k) _ _ _).flip
          (F.map (eqToHom (by rw [shiftBy_one_eq W (q - 1), sub_add_cancel]) ≫
            (FoamCat.shiftObj W (q - 1)).circleCup)))
  let inv2 : objHom W →ₗ[k] objHom W.circleObject :=
    DirectSum.toModule k ℤ (objHom W.circleObject) fun q =>
      (objIncl W.circleObject (q + 1)).comp
        ((Linear.comp (S := k) _ _ _).flip
          (F.map (eqToHom (by rw [shiftBy_neg_one_eq W (q + 1), add_sub_cancel_right]) ≫
            (FoamCat.shiftObj W (q + 1)).circleDotCup)))
  refine LinearEquiv.ofLinearMap fwd (inv1.coprod inv2) ?_ ?_
  · refine LinearMap.ext fun v => ?_
    rcases v with ⟨u, w⟩
    have h1 : fwd.comp inv1 = LinearMap.inl k (objHom W) (objHom W) :=
      objHom_ext fun q x => by
        simp only [LinearMap.comp_apply, LinearMap.inl_apply]
        dsimp only [inv1, fwd]
        rw [toModule_objIncl]
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, Linear.comp_apply,
          Linear.leftComp_apply]
        rw [toModule_objIncl]
        simp only [LinearMap.prod_apply, Function.prod_apply, LinearMap.comp_apply,
          LinearMap.flip_apply, Linear.comp_apply, Linear.leftComp_apply, Prod.mk.injEq]
        constructor
        · apply objIncl_congr (sub_add_cancel q 1)
          rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Category.assoc,
            ← Category.assoc (FoamCat.shiftObj W (q - 1)).circleCup, FoamCat.circleCup_dotCap,
            Category.id_comp, eqToHom_trans]
          exact reduce_comp_eqToHom_heq _ x
        · rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Category.assoc,
            ← Category.assoc (FoamCat.shiftObj W (q - 1)).circleCup, FoamCat.circleCup_cap,
            Limits.zero_comp, Limits.comp_zero, F.map_zero, Limits.comp_zero, map_zero]
    have h2 : fwd.comp inv2 = LinearMap.inr k (objHom W) (objHom W) :=
      objHom_ext fun q x => by
        simp only [LinearMap.comp_apply, LinearMap.inr_apply]
        dsimp only [inv2, fwd]
        rw [toModule_objIncl]
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, Linear.comp_apply,
          Linear.leftComp_apply]
        rw [toModule_objIncl]
        simp only [LinearMap.prod_apply, Function.prod_apply, LinearMap.comp_apply,
          LinearMap.flip_apply, Linear.comp_apply, Linear.leftComp_apply, Prod.mk.injEq]
        constructor
        · rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Category.assoc,
            ← Category.assoc (FoamCat.shiftObj W (q + 1)).circleDotCup,
            FoamCat.circleDotCup_dotCap, Limits.zero_comp, Limits.comp_zero, F.map_zero,
            Limits.comp_zero, map_zero]
        · apply objIncl_congr (add_sub_cancel_right q 1)
          rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Category.assoc,
            ← Category.assoc (FoamCat.shiftObj W (q + 1)).circleDotCup,
            FoamCat.circleDotCup_cap, Category.id_comp, eqToHom_trans]
          exact reduce_comp_eqToHom_heq _ x
    change fwd (inv1 u + inv2 w) = (u, w)
    rw [map_add, show fwd (inv1 u) = (fwd.comp inv1) u from rfl,
      show fwd (inv2 w) = (fwd.comp inv2) w from rfl, h1, h2]
    simp
  · refine objHom_ext fun q f => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coprod_apply]
    dsimp only [fwd, inv1, inv2]
    rw [toModule_objIncl]
    simp only [LinearMap.prod_apply, Function.prod_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, Linear.comp_apply, Linear.leftComp_apply]
    rw [toModule_objIncl, toModule_objIncl]
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, Linear.comp_apply,
      Linear.leftComp_apply]
    have ha : objIncl W.circleObject (q + 1 - 1)
        ((f ≫ F.map ((FoamCat.shiftObj W q).circleDotCap ≫ eqToHom (shiftBy_one_eq W q))) ≫
          F.map (eqToHom (by rw [shiftBy_one_eq W (q + 1 - 1), sub_add_cancel]) ≫
            (FoamCat.shiftObj W (q + 1 - 1)).circleCup)) =
        objIncl W.circleObject q
          (f ≫ F.map ((FoamCat.shiftObj W q).circleDotCap ≫ (FoamCat.shiftObj W q).circleCup)) := by
      apply objIncl_congr (add_sub_cancel_right q 1)
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
      exact circleObj_dotCap_cup_heq (add_sub_cancel_right q 1) _ _ f
    have hb : objIncl W.circleObject (q - 1 + 1)
        ((f ≫ F.map ((FoamCat.shiftObj W q).circleCap ≫ eqToHom (shiftBy_neg_one_eq W q))) ≫
          F.map (eqToHom (by rw [shiftBy_neg_one_eq W (q - 1 + 1), add_sub_cancel_right]) ≫
            (FoamCat.shiftObj W (q - 1 + 1)).circleDotCup)) =
        objIncl W.circleObject q
          (f ≫ F.map ((FoamCat.shiftObj W q).circleCap ≫ (FoamCat.shiftObj W q).circleDotCup)) := by
      apply objIncl_congr (sub_add_cancel q 1)
      rw [Category.assoc, ← CategoryTheory.Functor.map_comp]
      exact circleObj_cap_dotCup_heq (sub_add_cancel q 1) _ _ f
    rw [ha, hb, ← map_add, ← Preadditive.comp_add, ← F.map_add, FoamCat.circle_resolution]
    have hid : F.map (𝟙 (FoamCat.shiftObj W q).circleObject) =
        𝟙 (F.obj (FoamCat.shiftObj W.circleObject q)) :=
      F.map_id (FoamCat.shiftObj W q).circleObject
    exact congrArg (objIncl W.circleObject q)
      ((congrArg (f ≫ ·) hid).trans (Category.comp_id f))

/-- Matrix compatibility of `circleTensorIso` with `circleDotCap` on shifted arrows. -/
theorem circleTensorIso_dotCap_comm (W Y : FoamCat P k Empty) (q₁ q₂ : ℤ)
    (f : emptyObj P k ⟶ FoamCat.shiftObj W.circleObject q₁)
    (g : emptyObj P k ⟶ FoamCat.shiftObj Y q₂) :
    ((vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ f g) ≫
        FoamCat.shiftMap (q₁ + q₂) (circleTensorIso W Y).hom ≫
        (FoamCat.shiftObj (closedTensor.obj W Y) (q₁ + q₂)).circleDotCap ≫
        eqToHom (shiftBy_one_eq (closedTensor.obj W Y) (q₁ + q₂))).val =
      (vacuumTensorIso.hom ≫ closedTensorQ (q₁ + 1) q₂
        (f ≫ (FoamCat.shiftObj W q₁).circleDotCap ≫ eqToHom (shiftBy_one_eq W q₁)) g).val := by
  have hL :
      ((vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ f g) ≫
          FoamCat.shiftMap (q₁ + q₂) (circleTensorIso W Y).hom ≫
          (FoamCat.shiftObj (closedTensor.obj W Y) (q₁ + q₂)).circleDotCap ≫
          eqToHom (shiftBy_one_eq (closedTensor.obj W Y) (q₁ + q₂))).val =
        vacuumTensorIso.hom.val ⬝ Web.tmul f.val g.val ⬝
          Web.tmul (W.web.addCircle.dotMat P none ⬝ W.web.deathMat P) Y.web.proj := by
    have hs := comp_eqToHom_val (shiftBy_one_eq (closedTensor.obj W Y) (q₁ + q₂))
      (((vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ f g) ≫
        FoamCat.shiftMap (q₁ + q₂) (circleTensorIso W Y).hom) ≫
        (FoamCat.shiftObj (closedTensor.obj W Y) (q₁ + q₂)).circleDotCap)
    simp only [Category.assoc] at hs ⊢
    rw [hs]
    change vacuumTensorIso.hom.val ⬝ (Web.tmul f.val g.val ⬝
      ((circleTensorIso W Y).hom.val ⬝
        ((closedTensor.obj W Y).web.addCircle.dotMat P none ⬝
          (closedTensor.obj W Y).web.deathMat P))) = _
    rw [show (circleTensorIso W Y).hom.val ⬝
        ((closedTensor.obj W Y).web.addCircle.dotMat P none ⬝
          (closedTensor.obj W Y).web.deathMat P) =
        ((circleTensorIso W Y).hom ≫ (closedTensor.obj W Y).circleDotCap).val from rfl,
      circleTensorIso_dotCap_val, Matrix.mul_assoc]
  have hR :
      (vacuumTensorIso.hom ≫ closedTensorQ (q₁ + 1) q₂
          (f ≫ (FoamCat.shiftObj W q₁).circleDotCap ≫ eqToHom (shiftBy_one_eq W q₁)) g).val =
        vacuumTensorIso.hom.val ⬝ Web.tmul f.val g.val ⬝
          Web.tmul (W.web.addCircle.dotMat P none ⬝ W.web.deathMat P) Y.web.proj := by
    have hf : (f ≫ (FoamCat.shiftObj W q₁).circleDotCap ≫
        eqToHom (shiftBy_one_eq W q₁)).val =
        f.val ⬝ (W.web.addCircle.dotMat P none ⬝ W.web.deathMat P) := by
      have hs := comp_eqToHom_val (shiftBy_one_eq W q₁) (f ≫ (FoamCat.shiftObj W q₁).circleDotCap)
      rw [← Category.assoc]
      exact hs
    change vacuumTensorIso.hom.val ⬝
      Web.tmul (f ≫ (FoamCat.shiftObj W q₁).circleDotCap ≫ eqToHom (shiftBy_one_eq W q₁)).val g.val
      = _
    rw [hf]
    conv_lhs => rw [← g.property.supported.mul_proj]
    rw [← Web.tmul_mul_tmul, Matrix.mul_assoc]
    rfl
  exact hL.trans hR.symm

/-- Matrix compatibility of `circleTensorIso` with `circleCap` on shifted arrows. -/
theorem circleTensorIso_cap_comm (W Y : FoamCat P k Empty) (q₁ q₂ : ℤ)
    (f : emptyObj P k ⟶ FoamCat.shiftObj W.circleObject q₁)
    (g : emptyObj P k ⟶ FoamCat.shiftObj Y q₂) :
    ((vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ f g) ≫
        FoamCat.shiftMap (q₁ + q₂) (circleTensorIso W Y).hom ≫
        (FoamCat.shiftObj (closedTensor.obj W Y) (q₁ + q₂)).circleCap ≫
        eqToHom (shiftBy_neg_one_eq (closedTensor.obj W Y) (q₁ + q₂))).val =
      (vacuumTensorIso.hom ≫ closedTensorQ (q₁ - 1) q₂
        (f ≫ (FoamCat.shiftObj W q₁).circleCap ≫ eqToHom (shiftBy_neg_one_eq W q₁)) g).val := by
  have hL :
      ((vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ f g) ≫
          FoamCat.shiftMap (q₁ + q₂) (circleTensorIso W Y).hom ≫
          (FoamCat.shiftObj (closedTensor.obj W Y) (q₁ + q₂)).circleCap ≫
          eqToHom (shiftBy_neg_one_eq (closedTensor.obj W Y) (q₁ + q₂))).val =
        vacuumTensorIso.hom.val ⬝ Web.tmul f.val g.val ⬝
          Web.tmul (W.web.deathMat P) Y.web.proj := by
    have hs := comp_eqToHom_val (shiftBy_neg_one_eq (closedTensor.obj W Y) (q₁ + q₂))
      (((vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ f g) ≫
        FoamCat.shiftMap (q₁ + q₂) (circleTensorIso W Y).hom) ≫
        (FoamCat.shiftObj (closedTensor.obj W Y) (q₁ + q₂)).circleCap)
    simp only [Category.assoc] at hs ⊢
    rw [hs]
    change vacuumTensorIso.hom.val ⬝ (Web.tmul f.val g.val ⬝
      ((circleTensorIso W Y).hom.val ⬝ (closedTensor.obj W Y).web.deathMat P)) = _
    rw [show (circleTensorIso W Y).hom.val ⬝ (closedTensor.obj W Y).web.deathMat P =
        ((circleTensorIso W Y).hom ≫ (closedTensor.obj W Y).circleCap).val from rfl,
      circleTensorIso_cap_val, Matrix.mul_assoc]
  have hR :
      (vacuumTensorIso.hom ≫ closedTensorQ (q₁ - 1) q₂
          (f ≫ (FoamCat.shiftObj W q₁).circleCap ≫ eqToHom (shiftBy_neg_one_eq W q₁)) g).val =
        vacuumTensorIso.hom.val ⬝ Web.tmul f.val g.val ⬝
          Web.tmul (W.web.deathMat P) Y.web.proj := by
    have hf : (f ≫ (FoamCat.shiftObj W q₁).circleCap ≫
        eqToHom (shiftBy_neg_one_eq W q₁)).val = f.val ⬝ W.web.deathMat P := by
      have hs := comp_eqToHom_val (shiftBy_neg_one_eq W q₁) (f ≫ (FoamCat.shiftObj W q₁).circleCap)
      rw [← Category.assoc]
      exact hs
    change vacuumTensorIso.hom.val ⬝
      Web.tmul (f ≫ (FoamCat.shiftObj W q₁).circleCap ≫ eqToHom (shiftBy_neg_one_eq W q₁)).val g.val
      = _
    rw [hf]
    conv_lhs => rw [← g.property.supported.mul_proj]
    rw [← Web.tmul_mul_tmul, Matrix.mul_assoc]
    rfl
  exact hL.trans hR.symm

/-- Bijectivity of `objSplitMap` passes from `W` to `W.circleObject`. -/
theorem objSplitMap_circle_bijective (W Y : FoamCat P k Empty)
    (h : Function.Bijective (objSplitMap W Y)) :
    Function.Bijective (objSplitMap W.circleObject Y) := by
  let eL : objHom W.circleObject ⊗[k] objHom Y ≃ₗ[k]
      (objHom W ⊗[k] objHom Y) × (objHom W ⊗[k] objHom Y) :=
    (TensorProduct.congr (circleObjDecomp W) (LinearEquiv.refl k _)).trans
      (TensorProduct.prodLeft k k (objHom W) (objHom W) (objHom Y))
  let eR : objHom (closedTensor.obj W.circleObject Y) ≃ₗ[k]
      objHom (closedTensor.obj W Y) × objHom (closedTensor.obj W Y) :=
    (objPostcompIso (circleTensorIso W Y)).trans (circleObjDecomp (closedTensor.obj W Y))
  let prodMap : (objHom W ⊗[k] objHom Y) × (objHom W ⊗[k] objHom Y) →ₗ[k]
      objHom (closedTensor.obj W Y) × objHom (closedTensor.obj W Y) :=
    LinearMap.prodMap (objSplitMap W Y) (objSplitMap W Y)
  have hcomm : eR.toLinearMap ∘ₗ objSplitMap W.circleObject Y = prodMap ∘ₗ eL.toLinearMap := by
    refine TensorProduct.ext (QuantumSum.bilinear_ext _ _ fun q₁ q₂ f g => ?_)
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective f
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective g
    change eR (objSplitMap W.circleObject Y
      (objIncl W.circleObject q₁ ((FoamCat₀.reduce P k Empty).map f) ⊗ₜ[k]
        objIncl Y q₂ ((FoamCat₀.reduce P k Empty).map g))) =
      prodMap (eL (objIncl W.circleObject q₁ ((FoamCat₀.reduce P k Empty).map f) ⊗ₜ[k]
        objIncl Y q₂ ((FoamCat₀.reduce P k Empty).map g)))
    rw [objSplitMap_tmul]
    simp only [eR, eL, prodMap, circleObjDecomp, objPostcompIso, LinearEquiv.trans_apply,
      LinearEquiv.coe_ofLinearMap, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
    rw [objPostcomp_incl, toModule_objIncl, toModule_objIncl]
    simp only [LinearMap.prod_apply, Function.prod_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, Linear.comp_apply, Linear.leftComp_apply, TensorProduct.prodLeft_tmul,
      LinearMap.prodMap_apply, closedTensor₀Q_reduce, ← CategoryTheory.Functor.map_comp,
      objSplitMap_tmul]
    apply Prod.ext
    · apply objIncl_congr (by ring)
      exact reduce_hom_heq (by ring) _ _ (by
        simpa only [Category.assoc] using circleTensorIso_dotCap_comm W Y q₁ q₂ f g)
    · apply objIncl_congr (by ring)
      exact reduce_hom_heq (by ring) _ _ (by
        simpa only [Category.assoc] using circleTensorIso_cap_comm W Y q₁ q₂ f g)
  have hprod : Function.Bijective prodMap := h.prodMap h
  have hbij : Function.Bijective (eR.toLinearMap ∘ₗ objSplitMap W.circleObject Y) := by
    rw [hcomm]
    exact hprod.comp eL.bijective
  exact (Function.Bijective.of_comp_iff' eR.bijective _).mp hbij

end ObjectLevel

section ObjectLevelField

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [Field k] [Algebra k R] {P : Pigments R}

/-- Evaluation at `() ()` identifies the vacuum endomorphism complex with `objHom`. -/
def vacuumComplexEquivObjHom :
    (FoamCat.Reduced.homComplex (P := P) (k := k) Diagram.vacuum Diagram.vacuum).V ≃ₗ[k]
      objHom (P := P) (k := k) (emptyObj P k) :=
  let fwdF : ∀ q : ℤ,
      (FoamCat.Reduced.homComplexQ (P := P) (k := k) Diagram.vacuum Diagram.vacuum q).V →ₗ[k]
        objHom (P := P) (k := k) (emptyObj P k) := fun q =>
    (objIncl (emptyObj P k) q).comp
      ({ toFun := fun f => f () ()
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        (FoamCat.Reduced.homComplexQ Diagram.vacuum Diagram.vacuum q).V →ₗ[k] _)
  let bwdF : ∀ q : ℤ,
      ((FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
        (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj (emptyObj P k) q)) →ₗ[k]
        (FoamCat.Reduced.homComplex (P := P) (k := k) Diagram.vacuum Diagram.vacuum).V := fun q =>
    (FoamCat.Reduced.homIncl Diagram.vacuum Diagram.vacuum q).comp
      ({ toFun := fun x =>
           (fun _ _ => x : (FoamCat.Reduced.homComplexQ Diagram.vacuum Diagram.vacuum q).V)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        ((FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
          (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj (emptyObj P k) q)) →ₗ[k] _)
  let fwd := DirectSum.toModule k ℤ (objHom (emptyObj P k)) fwdF
  let bwd := DirectSum.toModule k ℤ
    (FoamCat.Reduced.homComplex (P := P) (k := k) Diagram.vacuum Diagram.vacuum).V bwdF
  LinearEquiv.ofLinearMap fwd bwd
    (objHom_ext fun q x => by
      have hb : bwd (objIncl (emptyObj P k) q x) =
          FoamCat.Reduced.homIncl Diagram.vacuum Diagram.vacuum q (fun _ _ => x) :=
        toModule_objIncl bwdF q x
      have hf : fwd (FoamCat.Reduced.homIncl Diagram.vacuum Diagram.vacuum q (fun _ _ => x)) =
          objIncl (emptyObj P k) q x :=
        toModule_homIncl fwdF q (fun _ _ => x)
      change fwd (bwd (objIncl (emptyObj P k) q x)) = objIncl (emptyObj P k) q x
      rw [hb, hf])
    (GComplex.sum_ext fun q f => by
      have hf : fwd (FoamCat.Reduced.homIncl Diagram.vacuum Diagram.vacuum q f) =
          objIncl (emptyObj P k) q (f () ()) :=
        toModule_homIncl fwdF q f
      have hb : bwd (objIncl (emptyObj P k) q (f () ())) =
          FoamCat.Reduced.homIncl Diagram.vacuum Diagram.vacuum q (fun _ _ => f () ()) :=
        toModule_objIncl bwdF q (f () ())
      change bwd (fwd (FoamCat.Reduced.homIncl Diagram.vacuum Diagram.vacuum q f)) =
        FoamCat.Reduced.homIncl Diagram.vacuum Diagram.vacuum q f
      rw [hf, hb]
      rfl)

theorem vacuumComplexEquivObjHom_incl (q : ℤ)
    (f : (FoamCat.Reduced.homComplexQ (P := P) (k := k) Diagram.vacuum Diagram.vacuum q).V) :
    vacuumComplexEquivObjHom (FoamCat.Reduced.homIncl Diagram.vacuum Diagram.vacuum q f) =
      objIncl (emptyObj P k) q (f () ()) :=
  toModule_homIncl _ q f

/-- Over a field with transcendental `T`, `objHom (emptyObj P k)` is 1-dimensional, spanned by
the identity of the empty foam. -/
def vacuumObjHomEquiv (hT : Transcendental k P.teeVal) :
    k ≃ₗ[k] objHom (P := P) (k := k) (emptyObj P k) := by
  let u : objHom (P := P) (k := k) (emptyObj P k) :=
    objIncl (emptyObj P k) 0 (𝟙 ((FoamCat₀.reduce P k Empty).obj (emptyObj P k)))
  have hu_eq :
      vacuumComplexEquivObjHom (P := P) (k := k) (FoamCat.Reduced.homId Diagram.vacuum) = u := by
    rw [FoamCat.Reduced.homId, FoamCat.homId, FoamCat.Reduced.reduceHom_incl,
      vacuumComplexEquivObjHom_incl]
    have hid : (FoamCat.Reduced.reduceQ (Diagram.vacuum (P := P) (k := k)) Diagram.vacuum 0).f
        (FoamCat.homIdQ Diagram.vacuum) () () =
        𝟙 ((FoamCat₀.reduce P k Empty).obj (emptyObj P k)) := by
      change (FoamCat₀.reduce P k Empty).map
        (FoamCat.matrixAtZero Diagram.vacuum Diagram.vacuum (𝟙 Diagram.vacuum.X) () ()) = _
      have h1 : FoamCat.matrixAtZero (Diagram.vacuum (P := P) (k := k)) Diagram.vacuum
          (𝟙 Diagram.vacuum.X) () () = 𝟙 (emptyObj P k) :=
        FoamCat.hom_ext
          (congrArg Subtype.val (Mat_.id_apply_self (Diagram.vacuum (P := P) (k := k)).X ()))
      rw [h1]
      exact (FoamCat₀.reduce P k Empty).map_id (emptyObj P k)
    exact congrArg (objIncl (emptyObj P k) 0) hid
  have hu_ne : u ≠ 0 := fun h0 =>
    vacuum_id_ne_zero hT (vacuumComplexEquivObjHom.injective
      (hu_eq.trans (h0.trans (map_zero _).symm)))
  have hu_span : ∀ v : objHom (P := P) (k := k) (emptyObj P k), ∃ c : k, c • u = v := fun v => by
    obtain ⟨c, hc⟩ := vacuum_span hT (vacuumComplexEquivObjHom.symm v)
    refine ⟨c, ?_⟩
    calc
      c • u = c • vacuumComplexEquivObjHom (FoamCat.Reduced.homId Diagram.vacuum) :=
        congrArg (c • ·) hu_eq.symm
      _ = vacuumComplexEquivObjHom (c • FoamCat.Reduced.homId Diagram.vacuum) :=
        (vacuumComplexEquivObjHom.map_smul c _).symm
      _ = vacuumComplexEquivObjHom (vacuumComplexEquivObjHom.symm v) :=
        congrArg vacuumComplexEquivObjHom hc.symm
      _ = v := vacuumComplexEquivObjHom.apply_symm_apply v
  exact LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ u)
    ⟨smul_left_injective k hu_ne, hu_span⟩

/-- Base case (`X = emptyObj`): `objSplitMap` reduces to postcomposition by `vacuumLeftIso Y`. -/
theorem objSplitMap_empty_bijective (hT : Transcendental k P.teeVal) (Y : FoamCat P k Empty) :
    Function.Bijective (objSplitMap (emptyObj P k) Y) := by
  let eL : objHom Y ≃ₗ[k] objHom (emptyObj P k) ⊗[k] objHom Y :=
    (TensorProduct.lid k (objHom Y)).symm.trans
      (TensorProduct.congr (vacuumObjHomEquiv hT) (LinearEquiv.refl k _))
  have hcomp : objSplitMap (emptyObj P k) Y ∘ₗ eL.toLinearMap =
      (objPostcompIso (vacuumLeftIso Y)).toLinearMap := by
    refine objHom_ext fun q g => ?_
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective g
    change objSplitMap (emptyObj P k) Y
      (vacuumObjHomEquiv hT 1 ⊗ₜ[k] objIncl Y q ((FoamCat₀.reduce P k Empty).map g)) =
      objPostcomp (vacuumLeftIso Y).hom (objIncl Y q ((FoamCat₀.reduce P k Empty).map g))
    have h1 : vacuumObjHomEquiv hT 1 =
        objIncl (emptyObj P k) 0 (𝟙 ((FoamCat₀.reduce P k Empty).obj (emptyObj P k))) :=
      one_smul k _
    rw [h1, objSplitMap_tmul, objPostcomp_incl, ← (FoamCat₀.reduce P k Empty).map_id,
      closedTensor₀Q_reduce, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    apply objIncl_congr (zero_add q)
    have hmat :
        (vacuumTensorIso.hom ≫
            closedTensorQ (X' := emptyObj P k) 0 q (𝟙 (emptyObj P k)) g).val =
          (g ≫ FoamCat.shiftMap q (vacuumLeftIso Y).hom).val := by
      ext σ τ
      rw [vacuumTensor_closedTensorQ_val]
      change ((𝟙 (emptyObj P k) : emptyObj P k ⟶ emptyObj P k).val) σ (τ ∘ Sum.inl) *
          g.val σ (τ ∘ Sum.inr) =
        (g.val ⬝ Y.web.relabelMat (Equiv.emptySum Empty Y.E).symm) σ τ
      rw [FoamCat.id_val]
      have hp : ((emptyObj P k).web.proj : Matrix _ _ R) σ (τ ∘ Sum.inl) = 1 := by
        have hst : σ = τ ∘ Sum.inl := funext fun e => nomatch e
        rw [← hst, Web.proj_apply_self]
        exact Web.chi_pos fun p => nomatch p
      rw [hp, one_mul, Web.mul_relabelMat_apply]
      change g.val σ (τ ∘ Sum.inr) = g.val σ (τ ∘ Sum.inr) * Web.chi (Y.web.Adm (τ ∘ Sum.inr))
      by_cases h0 : g.val σ (τ ∘ Sum.inr) = 0
      · rw [h0, zero_mul]
      · have hchi : Web.chi (Y.web.Adm (τ ∘ Sum.inr)) = (1 : R) :=
          Web.chi_pos (g.property.supported σ (τ ∘ Sum.inr) h0).2.1
        exact (mul_one _).symm.trans (congrArg (g.val σ (τ ∘ Sum.inr) * ·) hchi.symm)
    exact reduce_hom_heq (zero_add q) _ _ hmat
  have hbij : Function.Bijective (objSplitMap (emptyObj P k) Y ∘ₗ eL.toLinearMap) := by
    rw [hcomp]
    exact (objPostcompIso (vacuumLeftIso Y)).bijective
  exact (Function.Bijective.of_comp_iff _ eL.bijective).mp hbij

/-- Extract a chosen element `a : α` to build `α ≃ Option {x : α // x ≠ a}`. -/
def extractPointEquiv {α : Type} [DecidableEq α] (a : α) :
    α ≃ Option {x : α // x ≠ a} where
  toFun x := if hx : x = a then none else some ⟨x, hx⟩
  invFun
    | none => a
    | some x => x.val
  left_inv x := by
    by_cases hx : x = a
    · simp [hx]
    · simp [hx]
  right_inv x := by
    rcases x with _ | ⟨x, hx⟩
    · simp
    · simp [hx]

theorem extractPointEquiv_self {α : Type} [DecidableEq α] (a : α) :
    extractPointEquiv a a = none := by
  simp [extractPointEquiv]

theorem extractPointEquiv_ne {α : Type} [DecidableEq α] {a x : α} (h : x ≠ a) :
    extractPointEquiv a x = some ⟨x, h⟩ := by
  simp [extractPointEquiv, h]

/-- **Object-level Hom tensor isomorphism** by strong induction on `Fintype.card X.E`:
every closed foam object splits `objHom (X ⊔ Y) ≃ objHom X ⊗ objHom Y`. -/
theorem objSplitMap_bijective (hT : Transcendental k P.teeVal)
    (X Y : FoamCat P k Empty) : Function.Bijective (objSplitMap X Y) := by
  suffices ∀ n : ℕ, ∀ (X : FoamCat P k Empty), Fintype.card X.E = n →
      Function.Bijective (objSplitMap X Y) from this _ X rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X hn
    by_cases h0 : n = 0
    · subst h0
      have : IsEmpty X.E := Fintype.card_eq_zero_iff.mp hn
      let e : X.E ≃ Empty := Equiv.equivOfIsEmpty X.E Empty
      have hiso : X ≅ FoamCat.shiftObj (emptyObj P k) X.shift :=
        relabelIsoEq e
          (Web.ext (Equiv.ext fun p => p.elim) (Function.Embedding.ext fun p => p.elim))
          (zero_add _).symm
      exact objSplitMap_bijective_of_iso hiso
        (objSplitMap_bijective_shift (emptyObj P k) Y X.shift
          (objSplitMap_empty_bijective hT Y))
    · have hpos : 0 < Fintype.card X.E := by omega
      obtain ⟨a⟩ : Nonempty X.E := Fintype.card_pos_iff.mp hpos
      let E' : Type := {x : X.E // x ≠ a}
      let e : X.E ≃ Option E' := extractPointEquiv a
      have hcard : Fintype.card E' < n := by
        have hc : Fintype.card X.E = Fintype.card E' + 1 := by
          rw [Fintype.card_congr e, Fintype.card_option]
        omega
      by_cases hfix : X.web.next a = a
      · let π' : Perm E' :=
          { toFun := fun x => ⟨X.web.next x.val, fun h => x.property
              (X.web.next.injective (h.trans hfix.symm))⟩
            invFun := fun x => ⟨X.web.next.symm x.val, fun h => x.property
              (by simpa [hfix] using congrArg X.web.next h)⟩
            left_inv := fun x => Subtype.ext (X.web.next.symm_apply_apply x.val)
            right_inv := fun x => Subtype.ext (X.web.next.apply_symm_apply x.val) }
        let W : FoamCat P k Empty := ⟨E', ⟨π', Function.Embedding.ofIsEmpty⟩, X.shift⟩
        have hiso : X ≅ W.circleObject :=
          relabelIsoEq e
            (Web.ext (Equiv.ext fun u => by
              rcases u with _ | ⟨x, hx⟩
              · change e (X.web.next a) = none
                rw [hfix]
                exact extractPointEquiv_self a
              · change e (X.web.next x) = some (π' ⟨x, hx⟩)
                have hne : X.web.next x ≠ a := fun h => hx
                  (X.web.next.injective (h.trans hfix.symm))
                exact extractPointEquiv_ne hne)
              (Function.Embedding.ext fun c => c.elim))
            rfl
        exact objSplitMap_bijective_of_iso hiso
          (objSplitMap_circle_bijective W Y (ih (Fintype.card E') hcard W rfl))
      · let b : X.E := X.web.next a
        have hba : b ≠ a := hfix
        let b' : E' := ⟨b, hba⟩
        let ρ : Perm X.E := Equiv.swap b a * X.web.next
        have hρa : ρ a = a := by
          change Equiv.swap b a (X.web.next a) = a
          exact Equiv.swap_apply_left b a
        let π' : Perm E' :=
          { toFun := fun x => ⟨ρ x.val, fun h => x.property (ρ.injective (h.trans hρa.symm))⟩
            invFun := fun x => ⟨ρ.symm x.val, fun h => x.property
              (by simpa [hρa] using congrArg ρ h)⟩
            left_inv := fun x => Subtype.ext (ρ.symm_apply_apply x.val)
            right_inv := fun x => Subtype.ext (ρ.apply_symm_apply x.val) }
        let W : FoamCat P k Empty := ⟨E', ⟨π', Function.Embedding.ofIsEmpty⟩, X.shift⟩
        have hiso1 : X ≅ W.subdivide b' :=
          relabelIsoEq e
            (Web.ext (Equiv.ext fun u => by
              have hswap_e : ∀ y : X.E,
                  Equiv.swap (some b') none (e y) = e (Equiv.swap b a y) := by
                intro y
                dsimp only [e]
                by_cases hyb : y = b
                · rw [hyb, extractPointEquiv_ne hba, Equiv.swap_apply_left,
                    Equiv.swap_apply_left, extractPointEquiv_self]
                · by_cases hya : y = a
                  · rw [hya, extractPointEquiv_self, Equiv.swap_apply_right,
                      Equiv.swap_apply_right, extractPointEquiv_ne hba]
                  · have h1 : extractPointEquiv a y ≠ some b' := by
                      rw [extractPointEquiv_ne hya]
                      intro h; exact hyb (congrArg Subtype.val (Option.some.inj h))
                    have h2 : extractPointEquiv a y ≠ none := by
                      rw [extractPointEquiv_ne hya]; exact Option.some_ne_none _
                    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hyb hya]
              have hopt_e : ∀ y : X.E, Equiv.optionCongr π' (e y) = e (ρ y) := by
                intro y
                dsimp only [e]
                by_cases hya : y = a
                · rw [hya, extractPointEquiv_self, hρa, extractPointEquiv_self]
                  rfl
                · have hρy : ρ y ≠ a := fun h => hya (ρ.injective (h.trans hρa.symm))
                  rw [extractPointEquiv_ne hya, extractPointEquiv_ne hρy]
                  rfl
              change e (X.web.next (e.symm u)) =
                Equiv.swap (some b') none (Equiv.optionCongr π' u)
              have hu : u = e (e.symm u) := (e.apply_symm_apply u).symm
              conv_rhs => rw [hu, hopt_e, hswap_e]
              congr 1
              change X.web.next (e.symm u) =
                Equiv.swap b a (Equiv.swap b a (X.web.next (e.symm u)))
              rw [Equiv.swap_apply_self])
              (Function.Embedding.ext fun c => c.elim))
            rfl
        exact objSplitMap_bijective_of_iso (hiso1.trans (FoamCat.subdivisionIso W b').symm)
          (ih (Fintype.card E') hcard W rfl)

end ObjectLevelField

/-! ### Part 3: Bigraded chain isomorphism on finite closed complexes -/

section ChainLevel

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Matrix-level closed disjoint union in quantum degrees `q₁` and `q₂`. -/
def closedSplitQ (K L : Cx (FoamCat P k Empty)) (q₁ q₂ : ℤ) :
    (FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).V →ₗ[k]
      (FoamCat.Reduced.homComplexQ Diagram.vacuum L q₂).V →ₗ[k]
        (FoamCat.Reduced.homComplexQ Diagram.vacuum (closedTensor.tensor K L) (q₁ + q₂)).V :=
  LinearMap.mk₂ k
    (fun f g _ p =>
      (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
        closedTensor₀Q (emptyObj P k) (K.X.X p.1) (emptyObj P k) (L.X.X p.2) q₁ q₂
          (f () p.1) (g () p.2))
    (fun f f' g => funext fun _ => funext fun p => by
      change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
          closedTensor₀Q _ _ _ _ q₁ q₂ (f () p.1 + f' () p.1) (g () p.2) =
        ((FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
          closedTensor₀Q _ _ _ _ q₁ q₂ (f () p.1) (g () p.2)) +
        ((FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
          closedTensor₀Q _ _ _ _ q₁ q₂ (f' () p.1) (g () p.2))
      rw [map_add, LinearMap.add_apply, Preadditive.comp_add])
    (fun a f g => funext fun _ => funext fun p => by
      change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
          closedTensor₀Q _ _ _ _ q₁ q₂ (a • f () p.1) (g () p.2) =
        a • ((FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
          closedTensor₀Q _ _ _ _ q₁ q₂ (f () p.1) (g () p.2))
      rw [map_smul, LinearMap.smul_apply, Linear.comp_smul])
    (fun f g g' => funext fun _ => funext fun p => by
      change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
          closedTensor₀Q _ _ _ _ q₁ q₂ (f () p.1) (g () p.2 + g' () p.2) =
        ((FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
          closedTensor₀Q _ _ _ _ q₁ q₂ (f () p.1) (g () p.2)) +
        ((FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
          closedTensor₀Q _ _ _ _ q₁ q₂ (f () p.1) (g' () p.2))
      rw [map_add, Preadditive.comp_add])
    (fun a f g => funext fun _ => funext fun p => by
      change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
          closedTensor₀Q _ _ _ _ q₁ q₂ (f () p.1) (a • g () p.2) =
        a • ((FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
          closedTensor₀Q _ _ _ _ q₁ q₂ (f () p.1) (g () p.2))
      rw [map_smul, Linear.comp_smul])

/-- Bilinear extension of `closedSplitQ` across all quantum degrees. -/
def closedSplitBilinear (K L : Cx (FoamCat P k Empty)) :
    (FoamCat.Reduced.homComplex Diagram.vacuum K).V →ₗ[k]
      (FoamCat.Reduced.homComplex Diagram.vacuum L).V →ₗ[k]
        (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor K L)).V :=
  QuantumSum.bilinear _ _ fun q₁ q₂ =>
    (closedSplitQ K L q₁ q₂).compr₂
      (FoamCat.Reduced.homIncl Diagram.vacuum (closedTensor.tensor K L) (q₁ + q₂))

theorem closedSplitBilinear_incl (K L : Cx (FoamCat P k Empty)) (q₁ q₂ : ℤ)
    (f : (FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).V)
    (g : (FoamCat.Reduced.homComplexQ Diagram.vacuum L q₂).V) :
    closedSplitBilinear K L
        (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f)
        (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g) =
      FoamCat.Reduced.homIncl Diagram.vacuum (closedTensor.tensor K L) (q₁ + q₂)
        (closedSplitQ K L q₁ q₂ f g) := by
  let F : ∀ q₁ q₂ : ℤ, (FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).V →ₗ[k]
      (FoamCat.Reduced.homComplexQ Diagram.vacuum L q₂).V →ₗ[k]
      (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor K L)).V :=
    fun q₁ q₂ => (closedSplitQ K L q₁ q₂).compr₂
      (FoamCat.Reduced.homIncl Diagram.vacuum (closedTensor.tensor K L) (q₁ + q₂))
  exact QuantumSum.bilinear_lof
    (fun q => (FoamCat.Reduced.homComplexQ Diagram.vacuum K q).V)
    (fun q => (FoamCat.Reduced.homComplexQ Diagram.vacuum L q).V) F q₁ q₂ f g

/-- On a single quantum summand, `closedSplitQ` satisfies the Koszul Leibniz rule matching
`Pairing.tensor`'s differential. -/
theorem closedSplitQ_d (K L : Cx (FoamCat P k Empty)) (q₁ q₂ : ℤ)
    (f : (FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).V)
    (g : (FoamCat.Reduced.homComplexQ Diagram.vacuum L q₂).V) :
    (FoamCat.Reduced.homComplexQ Diagram.vacuum (closedTensor.tensor K L) (q₁ + q₂)).d
        (closedSplitQ K L q₁ q₂ f g) =
      closedSplitQ K L q₁ q₂ ((FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).d f) g +
        closedSplitQ K L q₁ q₂ ((FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).sgn f)
          ((FoamCat.Reduced.homComplexQ Diagram.vacuum L q₂).d g) := by
  funext u p
  rcases u with ⟨⟩
  rcases p with ⟨i, j⟩
  have hvac_d : (FoamCat₀.reduceCx.obj (Diagram.vacuum (P := P) (k := k))).d = 0 := by
    funext _ _; exact (FoamCat₀.reduce P k Empty).map_zero _ _
  have hd_apply : ∀ (M : Cx (FoamCat P k Empty)) (q : ℤ)
      (h : (FoamCat.Reduced.homComplexQ Diagram.vacuum M q).V) (m : M.X.ι),
      ((FoamCat.Reduced.homComplexQ Diagram.vacuum M q).d h) () m =
        ∑ t : M.X.ι, h () t ≫
          (FoamCat₀.reduce P k Empty).map (FoamCat.shiftMap q (M.d t m)) := by
    intro M q h m
    change (h ≫ ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj M)).d) () m -
      ((FoamCat₀.reduceCx.obj Diagram.vacuum).d ≫
        Cx.matrixSign (k := k) (FoamCat₀.reduceCx.obj Diagram.vacuum)
          ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj M)) h) () m = _
    rw [hvac_d, Limits.zero_comp]
    exact sub_zero _
  rw [hd_apply (closedTensor.tensor K L) (q₁ + q₂) (closedSplitQ K L q₁ q₂ f g) (i, j)]
  change _ =
    closedSplitQ K L q₁ q₂ ((FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).d f) g () (i, j) +
    closedSplitQ K L q₁ q₂ ((FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).sgn f)
      ((FoamCat.Reduced.homComplexQ Diagram.vacuum L q₂).d g) () (i, j)
  have hfirst :
      closedSplitQ K L q₁ q₂ ((FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).d f) g () (i, j) =
        ∑ a : K.X.ι, (closedSplitQ K L q₁ q₂ f g () (a, j)) ≫
          (FoamCat₀.reduce P k Empty).map
            (FoamCat.shiftMap (q₁ + q₂) (closedTensor.map (K.d a i) (𝟙 (L.X.X j)))) := by
    change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
      closedTensor₀Q (emptyObj P k) (K.X.X i) (emptyObj P k) (L.X.X j) q₁ q₂
        (((FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).d f) () i) (g () j) = _
    rw [hd_apply K q₁ f i, map_sum, LinearMap.sum_apply, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    let fa : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
        (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj (K.X.X a) q₁) := f () a
    let gj : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
        (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj (L.X.X j) q₂) := g () j
    change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
        closedTensor₀Q (emptyObj P k) (K.X.X i) (emptyObj P k) (L.X.X j) q₁ q₂
          (fa ≫ (FoamCat₀.reduce P k Empty).map (FoamCat.shiftMap q₁ (K.d a i))) gj =
      ((FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
        closedTensor₀Q (emptyObj P k) (K.X.X a) (emptyObj P k) (L.X.X j) q₁ q₂ fa gj) ≫
        (FoamCat₀.reduce P k Empty).map
          (FoamCat.shiftMap (q₁ + q₂) (closedTensor.map (K.d a i) (𝟙 (L.X.X j))))
    have h1 : gj = gj ≫
        (FoamCat₀.reduce P k Empty).map (FoamCat.shiftMap q₂ (𝟙 (L.X.X j))) := by
      have hid : FoamCat.shiftMap q₂ (𝟙 (L.X.X j)) = 𝟙 (FoamCat.shiftObj (L.X.X j) q₂) :=
        Subtype.ext rfl
      rw [hid, (FoamCat₀.reduce P k Empty).map_id]
      exact (Category.comp_id _).symm
    conv_lhs => rw [h1]
    rw [closedTensor₀Q_comp_right q₁ q₂ fa gj (K.d a i) (𝟙 (L.X.X j)), Category.assoc]
  have hsecond :
      closedSplitQ K L q₁ q₂ ((FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).sgn f)
          ((FoamCat.Reduced.homComplexQ Diagram.vacuum L q₂).d g) () (i, j) =
        ∑ b : L.X.ι, (closedSplitQ K L q₁ q₂ f g () (i, b)) ≫
          (FoamCat₀.reduce P k Empty).map
            (FoamCat.shiftMap (q₁ + q₂)
              (closedTensor.map ((K.deg i).negOnePow • 𝟙 (K.X.X i)) (L.d b j))) := by
    change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
      closedTensor₀Q (emptyObj P k) (K.X.X i) (emptyObj P k) (L.X.X j) q₁ q₂
        ((Int.negOnePow (K.deg i - 0) : ℤ) • f () i)
        (((FoamCat.Reduced.homComplexQ Diagram.vacuum L q₂).d g) () j) = _
    rw [sub_zero, hd_apply L q₂ g j, map_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    let fi : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
        (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj (K.X.X i) q₁) := f () i
    let gb : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
        (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj (L.X.X b) q₂) := g () b
    change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
        closedTensor₀Q (emptyObj P k) (K.X.X i) (emptyObj P k) (L.X.X j) q₁ q₂
          ((Int.negOnePow (K.deg i) : ℤ) • fi)
          (gb ≫ (FoamCat₀.reduce P k Empty).map (FoamCat.shiftMap q₂ (L.d b j))) =
      ((FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
        closedTensor₀Q (emptyObj P k) (K.X.X i) (emptyObj P k) (L.X.X b) q₁ q₂ fi gb) ≫
        (FoamCat₀.reduce P k Empty).map
          (FoamCat.shiftMap (q₁ + q₂)
            (closedTensor.map ((K.deg i).negOnePow • 𝟙 (K.X.X i)) (L.d b j)))
    have h1 : (Int.negOnePow (K.deg i) : ℤ) • fi =
        fi ≫ (FoamCat₀.reduce P k Empty).map
          (FoamCat.shiftMap q₁ ((K.deg i).negOnePow • 𝟙 (K.X.X i))) := by
      have hsm : FoamCat.shiftMap q₁ ((K.deg i).negOnePow • 𝟙 (K.X.X i)) =
          (Int.negOnePow (K.deg i) : ℤ) • 𝟙 (FoamCat.shiftObj (K.X.X i) q₁) := by
        apply FoamCat.hom_ext
        simp only [FoamCat.shiftMap, Units.smul_def, FoamCat.shiftObj]
        rfl
      rw [hsm, (FoamCat₀.reduce P k Empty).map_zsmul, Preadditive.comp_zsmul]
      exact (congrArg ((Int.negOnePow (K.deg i) : ℤ) • ·) (Category.comp_id _)).symm
    rw [h1, closedTensor₀Q_comp_right q₁ q₂ fi gb ((K.deg i).negOnePow • 𝟙 (K.X.X i)) (L.d b j),
      Category.assoc]
  rw [hfirst, hsecond]
  change (∑ t : K.X.ι × L.X.ι, closedSplitQ K L q₁ q₂ f g () t ≫
      (FoamCat₀.reduce P k Empty).map
        (FoamCat.shiftMap (q₁ + q₂) ((closedTensor.tensor K L).d t (i, j)))) = _
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ a : K.X.ι, ∀ b : L.X.ι,
      (closedTensor.tensor K L).d (a, b) (i, j) =
        closedTensor.map (K.d a i) ((𝟙 L.X : L.X ⟶ L.X) b j) +
          closedTensor.map (K.sgn a i) (L.d b j) := fun _ _ => rfl
  simp_rw [hsplit]
  have hadd : ∀ a : K.X.ι, ∀ b : L.X.ι,
      (FoamCat₀.reduce P k Empty).map
          (FoamCat.shiftMap (q₁ + q₂)
            (closedTensor.map (K.d a i) ((𝟙 L.X : L.X ⟶ L.X) b j) +
              closedTensor.map (K.sgn a i) (L.d b j))) =
        (FoamCat₀.reduce P k Empty).map
          (FoamCat.shiftMap (q₁ + q₂) (closedTensor.map (K.d a i) ((𝟙 L.X : L.X ⟶ L.X) b j))) +
        (FoamCat₀.reduce P k Empty).map
          (FoamCat.shiftMap (q₁ + q₂) (closedTensor.map (K.sgn a i) (L.d b j))) := fun a b => by
    rw [← (FoamCat₀.reduce P k Empty).map_add]
    exact congrArg (FoamCat₀.reduce P k Empty).map (Subtype.ext rfl)
  simp_rw [hadd, Preadditive.comp_add, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Mat_.id_apply_self]
    · intro b _ hbj
      rw [Mat_.id_apply_of_ne L.X b j hbj, closedTensor.map_zero_right]
      have hz : FoamCat.shiftMap (q₁ + q₂) (0 : closedTensor.obj (K.X.X a) (L.X.X b) ⟶
          closedTensor.obj (K.X.X i) (L.X.X j)) = 0 := Subtype.ext rfl
      rw [hz, (FoamCat₀.reduce P k Empty).map_zero, Limits.comp_zero]
    · simp
  · rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Cx.sgn, Mat_.id_apply_self]
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Cx.sgn, Mat_.id_apply_of_ne K.X a i hai, smul_zero, closedTensor.map_zero_left]
      have hz : FoamCat.shiftMap (q₁ + q₂) (0 : closedTensor.obj (K.X.X a) (L.X.X b) ⟶
          closedTensor.obj (K.X.X i) (L.X.X j)) = 0 := Subtype.ext rfl
      rw [hz, (FoamCat₀.reduce P k Empty).map_zero, Limits.comp_zero]
    · simp

/-- `closedSplitQ` adds homological degrees. -/
theorem closedSplitQ_homog (K L : Cx (FoamCat P k Empty)) (q₁ q₂ h₁ h₂ : ℤ)
    (f : (FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).V)
    (g : (FoamCat.Reduced.homComplexQ Diagram.vacuum L q₂).V)
    (hf : IsHomog (FoamCat₀.reduceCx.obj Diagram.vacuum).deg
      ((FoamCat₀.shiftCx q₁).obj (FoamCat₀.reduceCx.obj K)).deg h₁ f)
    (hg : IsHomog (FoamCat₀.reduceCx.obj Diagram.vacuum).deg
      ((FoamCat₀.shiftCx q₂).obj (FoamCat₀.reduceCx.obj L)).deg h₂ g) :
    IsHomog (FoamCat₀.reduceCx.obj Diagram.vacuum).deg
      ((FoamCat₀.shiftCx (q₁ + q₂)).obj (FoamCat₀.reduceCx.obj (closedTensor.tensor K L))).deg
      (h₁ + h₂) (closedSplitQ K L q₁ q₂ f g) := by
  intro u p hp
  rcases u with ⟨⟩
  rcases p with ⟨i, j⟩
  have hfi : f () i ≠ 0 := fun h0 => hp (by
    change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
      closedTensor₀Q _ _ _ _ q₁ q₂ (f () i) (g () j) = 0
    rw [h0, map_zero, LinearMap.zero_apply, Limits.comp_zero])
  have hgj : g () j ≠ 0 := fun h0 => hp (by
    change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
      closedTensor₀Q _ _ _ _ q₁ q₂ (f () i) (g () j) = 0
    rw [h0, map_zero, Limits.comp_zero])
  have h1 := hf () i hfi
  have h2 := hg () j hgj
  change K.deg i + L.deg j = 0 + (h₁ + h₂)
  change K.deg i = 0 + h₁ at h1
  change L.deg j = 0 + h₂ at h2
  omega

/-- The bigraded chain map
`homComplex vacuum K ⊗ homComplex vacuum L → homComplex vacuum (K ⊔ L)`. -/
def closedSplitChain (K L : Cx (FoamCat P k Empty)) :
    GComplex.Hom
      ((FoamCat.Reduced.homComplex Diagram.vacuum K).tensor
        (FoamCat.Reduced.homComplex Diagram.vacuum L))
      (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor K L)) where
  f := TensorProduct.lift (closedSplitBilinear K L)
  comm := by
    refine TensorProduct.ext (QuantumSum.bilinear_ext _ _ fun q₁ q₂ f g => ?_)
    change TensorProduct.lift (closedSplitBilinear K L)
        ((FoamCat.Reduced.homComplex Diagram.vacuum K).d
            (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f) ⊗ₜ[k]
            FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g +
          (FoamCat.Reduced.homComplex Diagram.vacuum K).sgn
            (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f) ⊗ₜ[k]
            (FoamCat.Reduced.homComplex Diagram.vacuum L).d
              (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g)) =
      (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor K L)).d
        (closedSplitBilinear K L
          (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f)
          (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g))
    have hd : ∀ (M : Cx (FoamCat P k Empty)) (q : ℤ)
        (h : (FoamCat.Reduced.homComplexQ Diagram.vacuum M q).V),
        (FoamCat.Reduced.homComplex Diagram.vacuum M).d
            (FoamCat.Reduced.homIncl Diagram.vacuum M q h) =
          FoamCat.Reduced.homIncl Diagram.vacuum M q
            ((FoamCat.Reduced.homComplexQ Diagram.vacuum M q).d h) :=
      fun _ _ _ => GComplex.sum_d_incl _ _ _
    have hsgn : ∀ (M : Cx (FoamCat P k Empty)) (q : ℤ)
        (h : (FoamCat.Reduced.homComplexQ Diagram.vacuum M q).V),
        (FoamCat.Reduced.homComplex Diagram.vacuum M).sgn
            (FoamCat.Reduced.homIncl Diagram.vacuum M q h) =
          FoamCat.Reduced.homIncl Diagram.vacuum M q
            ((FoamCat.Reduced.homComplexQ Diagram.vacuum M q).sgn h) :=
      fun _ _ _ => GComplex.sum_sgn_incl _ _ _
    rw [map_add, TensorProduct.lift.tmul, TensorProduct.lift.tmul, hd, hsgn, hd,
      closedSplitBilinear_incl, closedSplitBilinear_incl, closedSplitBilinear_incl, hd,
      ← map_add, closedSplitQ_d]
  deg_le h q := GComplex.tensorDeg_le _ _ fun a b x y hx hy => by
    change closedSplitBilinear K L x y ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor K L)).deg h q
    refine GComplex.sum_deg_le
      (S := ((FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor K L)).deg h q).comap
        ((closedSplitBilinear K L).flip y)) (fun q₁ f hf => ?_) hx
    by_cases hq₁ : b = q₁
    · subst hq₁
      refine GComplex.sum_deg_le
        (S := ((FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor K L)).deg h q).comap
          (closedSplitBilinear K L (FoamCat.Reduced.homIncl Diagram.vacuum K b f)))
        (fun q₂ g hg => ?_) hy
      rw [Submodule.mem_comap]
      by_cases hq₂ : q - b = q₂
      · have hzero : q - (b + q₂) = 0 := by omega
        change closedSplitBilinear K L
            (FoamCat.Reduced.homIncl Diagram.vacuum K b f)
            (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g) ∈ _
        rw [closedSplitBilinear_incl]
        refine GComplex.sumIncl_mem (FoamCat₀.homComplexQ _ _) (b + q₂) ?_
        let x0 : (FoamCat₀.reduceCx.obj Diagram.vacuum).X ⟶
            ((FoamCat₀.shiftCx (b + q₂)).obj
              (FoamCat₀.reduceCx.obj (closedTensor.tensor K L))).X :=
          closedSplitQ K L b q₂ f g
        change x0 ∈ Cx.homBideg (k := k) _ _ h (q - (b + q₂))
        rw [hzero, Cx.homBideg, ite_eq_left rfl]
        have hf' : IsHomog (FoamCat₀.reduceCx.obj Diagram.vacuum).deg
            ((FoamCat₀.shiftCx b).obj (FoamCat₀.reduceCx.obj K)).deg a f := by
          simpa [FoamCat₀.homComplexQ, GComplex.qshift, Cx.homComplex₀, Cx.homBideg,
            Cx.homPart] using hf
        have hg' : IsHomog (FoamCat₀.reduceCx.obj Diagram.vacuum).deg
            ((FoamCat₀.shiftCx q₂).obj (FoamCat₀.reduceCx.obj L)).deg (h - a) g := by
          simpa [FoamCat₀.homComplexQ, GComplex.qshift, Cx.homComplex₀, Cx.homBideg,
            Cx.homPart, sub_eq_zero.mpr hq₂] using hg
        exact (closedSplitQ_homog K L b q₂ a (h - a) f g hf' hg').of_eq (add_sub_cancel a h)
      · have hg0 : g = 0 := by
          have : q - b - q₂ ≠ 0 := by omega
          simpa [FoamCat₀.homComplexQ, GComplex.qshift, Cx.homComplex₀, Cx.homBideg, this] using hg
        rw [hg0, map_zero, map_zero]
        exact zero_mem _
    · have hf0 : f = 0 := by
        have : b - q₁ ≠ 0 := by omega
        simpa [FoamCat₀.homComplexQ, GComplex.qshift, Cx.homComplex₀, Cx.homBideg, this] using hf
      have h0 : GComplex.sumIncl
          (FoamCat₀.homComplexQ (FoamCat₀.reduceCx.obj Diagram.vacuum) (FoamCat₀.reduceCx.obj K))
          q₁ f = 0 := by rw [hf0, map_zero]
      rw [h0]
      exact zero_mem _

@[simp] theorem closedSplitChain_tmul_incl (K L : Cx (FoamCat P k Empty)) (q₁ q₂ : ℤ)
    (f : (FoamCat.Reduced.homComplexQ Diagram.vacuum K q₁).V)
    (g : (FoamCat.Reduced.homComplexQ Diagram.vacuum L q₂).V) :
    (closedSplitChain K L).f
        (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f ⊗ₜ[k]
          FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g) =
      FoamCat.Reduced.homIncl Diagram.vacuum (closedTensor.tensor K L) (q₁ + q₂)
        (closedSplitQ K L q₁ q₂ f g) :=
  (TensorProduct.lift.tmul _ _).trans (closedSplitBilinear_incl K L q₁ q₂ f g)

/-- Identify `(homComplex vacuum K).V` with the finite product `∀ i : K.X.ι, objHom (K.X.X i)`. -/
def homComplexEquivPi (K : Cx (FoamCat P k Empty)) :
    (FoamCat.Reduced.homComplex Diagram.vacuum K).V ≃ₗ[k]
      (∀ i : K.X.ι, objHom (K.X.X i)) :=
  let fwdF : ∀ q : ℤ, (FoamCat.Reduced.homComplexQ Diagram.vacuum K q).V →ₗ[k]
      (∀ i : K.X.ι, objHom (K.X.X i)) := fun q =>
    LinearMap.pi fun i =>
      (objIncl (K.X.X i) q).comp
        ({ toFun := fun f => f () i
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          (FoamCat.Reduced.homComplexQ Diagram.vacuum K q).V →ₗ[k] _)
  let bwdIF (i : K.X.ι) : ∀ q : ℤ,
      ((FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
        (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj (K.X.X i) q)) →ₗ[k]
        (FoamCat.Reduced.homComplex Diagram.vacuum K).V := fun q =>
    (FoamCat.Reduced.homIncl Diagram.vacuum K q).comp
      ({ toFun := fun x =>
           (Cx.matrixUnit (FoamCat₀.reduceCx.obj Diagram.vacuum)
             ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K)) () i x :
               (FoamCat.Reduced.homComplexQ Diagram.vacuum K q).V)
         map_add' := fun x y => by
           classical
           funext u j
           rcases u with ⟨⟩
           by_cases hj : j = i
           · subst hj; simp [Cx.matrixUnit]
           · simp [Cx.matrixUnit, hj]
         map_smul' := fun a x => by
           classical
           funext u j
           rcases u with ⟨⟩
           change Cx.matrixUnit (FoamCat₀.reduceCx.obj Diagram.vacuum)
               ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K)) () i (a • x) () j =
             a • Cx.matrixUnit (FoamCat₀.reduceCx.obj Diagram.vacuum)
               ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K)) () i x () j
           by_cases hj : j = i
           · subst hj; simp [Cx.matrixUnit]
           · simp [Cx.matrixUnit, hj] } :
        ((FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
          (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj (K.X.X i) q)) →ₗ[k] _)
  let fwd : (FoamCat.Reduced.homComplex Diagram.vacuum K).V →ₗ[k]
      (∀ i : K.X.ι, objHom (K.X.X i)) :=
    DirectSum.toModule k ℤ (∀ i : K.X.ι, objHom (K.X.X i)) fwdF
  let bwdI (i : K.X.ι) : objHom (K.X.X i) →ₗ[k]
      (FoamCat.Reduced.homComplex Diagram.vacuum K).V :=
    DirectSum.toModule k ℤ (FoamCat.Reduced.homComplex Diagram.vacuum K).V (bwdIF i)
  let bwd : (∀ i : K.X.ι, objHom (K.X.X i)) →ₗ[k]
      (FoamCat.Reduced.homComplex Diagram.vacuum K).V :=
    ∑ i : K.X.ι, (bwdI i).comp (LinearMap.proj i)
  LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun v => funext fun j => by
      have hfwd : ∀ (q : ℤ) (f : (FoamCat.Reduced.homComplexQ Diagram.vacuum K q).V) (i : K.X.ι),
          fwd (FoamCat.Reduced.homIncl Diagram.vacuum K q f) i = objIncl (K.X.X i) q (f () i) :=
        fun q f i => congrFun (toModule_homIncl fwdF q f) i
      have hbwdI : ∀ (i : K.X.ι) (q : ℤ)
          (x : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
            (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj (K.X.X i) q)),
          bwdI i (objIncl (K.X.X i) q x) =
            FoamCat.Reduced.homIncl Diagram.vacuum K q
              (Cx.matrixUnit (FoamCat₀.reduceCx.obj Diagram.vacuum)
                ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K)) () i x) :=
        fun i q x => toModule_objIncl (bwdIF i) q x
      simp only [bwd, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, map_sum,
        Finset.sum_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single j]
      · have hjj : ((LinearMap.proj j).comp (fwd.comp (bwdI j))) = LinearMap.id :=
          objHom_ext fun q x => by
            change fwd (bwdI j (objIncl (K.X.X j) q x)) j = objIncl (K.X.X j) q x
            rw [hbwdI, hfwd]
            simp [Cx.matrixUnit]
        exact LinearMap.congr_fun hjj (v j)
      · intro i _ hij
        have hij' : ((LinearMap.proj j).comp (fwd.comp (bwdI i))) = 0 :=
          objHom_ext fun q x => by
            change fwd (bwdI i (objIncl (K.X.X i) q x)) j = 0
            rw [hbwdI, hfwd]
            simp [Cx.matrixUnit, hij.symm]
        exact LinearMap.congr_fun hij' (v i)
      · simp)
    (GComplex.sum_ext fun q f => by
      have hfwd : ∀ (q : ℤ) (f : (FoamCat.Reduced.homComplexQ Diagram.vacuum K q).V) (i : K.X.ι),
          fwd (FoamCat.Reduced.homIncl Diagram.vacuum K q f) i = objIncl (K.X.X i) q (f () i) :=
        fun q f i => congrFun (toModule_homIncl fwdF q f) i
      have hbwdI : ∀ (i : K.X.ι) (q : ℤ)
          (x : (FoamCat₀.reduce P k Empty).obj (emptyObj P k) ⟶
            (FoamCat₀.reduce P k Empty).obj (FoamCat.shiftObj (K.X.X i) q)),
          bwdI i (objIncl (K.X.X i) q x) =
            FoamCat.Reduced.homIncl Diagram.vacuum K q
              (Cx.matrixUnit (FoamCat₀.reduceCx.obj Diagram.vacuum)
                ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K)) () i x) :=
        fun i q x => toModule_objIncl (bwdIF i) q x
      change bwd (fwd (FoamCat.Reduced.homIncl Diagram.vacuum K q f)) =
        FoamCat.Reduced.homIncl Diagram.vacuum K q f
      simp only [bwd, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      have hterm : ∀ i : K.X.ι,
          bwdI i (fwd (FoamCat.Reduced.homIncl Diagram.vacuum K q f) i) =
            FoamCat.Reduced.homIncl Diagram.vacuum K q
              (Cx.matrixUnit (FoamCat₀.reduceCx.obj Diagram.vacuum)
                ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K)) () i (f () i)) := fun i => by
        rw [hfwd, hbwdI]
      simp_rw [hterm, ← map_sum]
      congr 1
      have hsum := Cx.sum_matrixUnit (FoamCat₀.reduceCx.obj Diagram.vacuum)
        ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K)) f
      change (∑ u : Unit, ∑ x : K.X.ι,
        Cx.matrixUnit (FoamCat₀.reduceCx.obj Diagram.vacuum)
          ((FoamCat₀.shiftCx q).obj (FoamCat₀.reduceCx.obj K)) u x (f u x)) = f at hsum
      simpa only [Fintype.sum_unique] using hsum)

theorem homComplexEquivPi_incl (K : Cx (FoamCat P k Empty)) (q : ℤ)
    (f : (FoamCat.Reduced.homComplexQ Diagram.vacuum K q).V) (i : K.X.ι) :
    homComplexEquivPi K (FoamCat.Reduced.homIncl Diagram.vacuum K q f) i =
      objIncl (K.X.X i) q (f () i) :=
  congrFun (toModule_homIncl _ q f) i

/-- Finite products commute with tensor products over any commutative ring. -/
def piTensorPiEquiv {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : ι → Type) (N : κ → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module k (N j)] :
    (∀ i, M i) ⊗[k] (∀ j, N j) ≃ₗ[k] (∀ p : ι × κ, M p.1 ⊗[k] N p.2) := by
  classical
  let fwd : (∀ i, M i) ⊗[k] (∀ j, N j) →ₗ[k] (∀ p : ι × κ, M p.1 ⊗[k] N p.2) :=
    TensorProduct.lift (LinearMap.mk₂ k (fun f g p => f p.1 ⊗ₜ[k] g p.2)
      (fun _ _ _ => funext fun _ => add_tmul _ _ _)
      (fun _ _ _ => funext fun _ => smul_tmul' _ _ _)
      (fun _ _ _ => funext fun _ => tmul_add _ _ _)
      (fun _ _ _ => funext fun _ => tmul_smul _ _ _))
  let bwd : (∀ p : ι × κ, M p.1 ⊗[k] N p.2) →ₗ[k] (∀ i, M i) ⊗[k] (∀ j, N j) :=
    ∑ p : ι × κ,
      (TensorProduct.map (LinearMap.single k M p.1) (LinearMap.single k N p.2)).comp
        (LinearMap.proj p)
  refine LinearEquiv.ofLinearMap fwd bwd ?_ ?_
  · refine LinearMap.ext fun h => funext fun ⟨i, j⟩ => ?_
    simp only [bwd, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    rw [Finset.sum_eq_single (i, j)]
    · have h1 : ∀ z : M i ⊗[k] N j,
          fwd (TensorProduct.map (LinearMap.single k M i) (LinearMap.single k N j) z) (i, j) =
            z := fun z => by
        refine TensorProduct.inductionOn z (fun x y => ?_) (fun x y hx hy => by
          rw [map_add, map_add, Pi.add_apply, hx, hy])
        simp [fwd, LinearMap.single_apply]
      exact h1 (h (i, j))
    · intro p _ hp
      have h0 : ∀ z : M p.1 ⊗[k] N p.2,
          fwd (TensorProduct.map (LinearMap.single k M p.1) (LinearMap.single k N p.2) z) (i, j) =
            0 := fun z => by
        refine TensorProduct.inductionOn z (fun x y => ?_) (fun x y hx hy => by
          rw [map_add, map_add, Pi.add_apply, hx, hy, add_zero])
        simp only [fwd, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
        by_cases h1 : p.1 = i
        · have h2 : p.2 ≠ j := fun h2 => hp (Prod.ext h1 h2)
          simp [LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm h2)]
        · simp [LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm h1)]
      exact h0 (h p)
    · simp
  · refine TensorProduct.ext' fun f g => ?_
    simp only [fwd, bwd, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.sum_apply,
      LinearMap.proj_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
      TensorProduct.map_tmul]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : ι,
        (∑ j : κ, LinearMap.single k M i (f i) ⊗ₜ[k] LinearMap.single k N j (g j)) =
          LinearMap.single k M i (f i) ⊗ₜ[k] (∑ j : κ, LinearMap.single k N j (g j)) :=
      fun i => (map_sum (TensorProduct.mk k _ _ (LinearMap.single k M i (f i))) _ _).symm
    simp_rw [hinner]
    have houter : (∑ x : ι, LinearMap.single k M x (f x) ⊗ₜ[k]
        (∑ j : κ, LinearMap.single k N j (g j))) =
        (∑ x : ι, LinearMap.single k M x (f x)) ⊗ₜ[k]
        (∑ j : κ, LinearMap.single k N j (g j)) :=
      (map_sum ((TensorProduct.mk k _ _).flip (∑ j : κ, LinearMap.single k N j (g j)))
        (fun x => LinearMap.single k M x (f x)) Finset.univ).symm
    rw [houter]
    have hf : (∑ i : ι, LinearMap.single k M i (f i)) = f := by
      funext a
      rw [Finset.sum_apply, Finset.sum_eq_single a]
      · simp [LinearMap.single_apply]
      · intro b _ hb; simp [LinearMap.single_apply, hb]
      · simp
    have hg : (∑ j : κ, LinearMap.single k N j (g j)) = g := by
      funext b
      rw [Finset.sum_apply, Finset.sum_eq_single b]
      · simp [LinearMap.single_apply]
      · intro a _ ha; simp [LinearMap.single_apply, ha]
      · simp
    rw [hf, hg]

end ChainLevel

section ChainLevelField

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [Field k] [Algebra k R] {P : Pigments R}

/-- Over a field with transcendental `T`, `closedSplitChain K L` is a bijective chain map. -/
theorem closedSplitChain_bijective (hT : Transcendental k P.teeVal)
    (K L : Cx (FoamCat P k Empty)) : Function.Bijective (closedSplitChain K L).f := by
  let eL : ((FoamCat.Reduced.homComplex Diagram.vacuum K).V ⊗[k]
      (FoamCat.Reduced.homComplex Diagram.vacuum L).V) ≃ₗ[k]
      (∀ p : K.X.ι × L.X.ι, objHom (K.X.X p.1) ⊗[k] objHom (L.X.X p.2)) :=
    (TensorProduct.congr (homComplexEquivPi K) (homComplexEquivPi L)).trans
      (piTensorPiEquiv (fun i => objHom (K.X.X i)) (fun j => objHom (L.X.X j)))
  let eR : (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor K L)).V ≃ₗ[k]
      (∀ p : K.X.ι × L.X.ι, objHom (closedTensor.obj (K.X.X p.1) (L.X.X p.2))) :=
    homComplexEquivPi (closedTensor.tensor K L)
  let fam : (∀ p : K.X.ι × L.X.ι, objHom (K.X.X p.1) ⊗[k] objHom (L.X.X p.2)) →ₗ[k]
      (∀ p : K.X.ι × L.X.ι, objHom (closedTensor.obj (K.X.X p.1) (L.X.X p.2))) :=
    LinearMap.pi fun p => (objSplitMap (K.X.X p.1) (L.X.X p.2)).comp (LinearMap.proj p)
  have hcomm : eR.toLinearMap ∘ₗ (closedSplitChain K L).f = fam ∘ₗ eL.toLinearMap := by
    refine TensorProduct.ext (QuantumSum.bilinear_ext _ _ fun q₁ q₂ f g => funext fun p => ?_)
    change (homComplexEquivPi (closedTensor.tensor K L))
        ((closedSplitChain K L).f
          (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f ⊗ₜ[k]
            FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g)) p =
      objSplitMap (K.X.X p.1) (L.X.X p.2)
        ((homComplexEquivPi K (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f) p.1) ⊗ₜ[k]
          (homComplexEquivPi L (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g) p.2))
    rw [closedSplitChain_tmul_incl, homComplexEquivPi_incl, homComplexEquivPi_incl,
      homComplexEquivPi_incl, objSplitMap_tmul]
    rfl
  have hfam : Function.Bijective fam := by
    refine ⟨fun x y hxy => funext fun p =>
        (objSplitMap_bijective hT (K.X.X p.1) (L.X.X p.2)).injective (congrFun hxy p),
      fun y => ⟨fun p => Classical.choose
          ((objSplitMap_bijective hT (K.X.X p.1) (L.X.X p.2)).surjective (y p)),
        funext fun p => Classical.choose_spec
          ((objSplitMap_bijective hT (K.X.X p.1) (L.X.X p.2)).surjective (y p))⟩⟩
  have hbij : Function.Bijective (eR.toLinearMap ∘ₗ (closedSplitChain K L).f) := by
    rw [hcomm]
    exact hfam.comp eL.bijective
  exact (Function.Bijective.of_comp_iff' eR.bijective _).mp hbij

/-- `closedSplitChain K L` is a quasi-isomorphism over any field with transcendental `T`. -/
theorem closedSplitChain_quasiIso (hT : Transcendental k P.teeVal)
    (K L : Cx (FoamCat P k Empty)) : (closedSplitChain K L).QuasiIso :=
  (closedSplitChain K L).quasiIso_of_bijective (closedSplitChain_bijective hT K L)

end ChainLevelField

/-! ### Part 4: Binary link-homology Künneth, naturality, and Koszul swap -/

section BinaryKunneth

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Quantum-shifted tensor product of chain maps on closed foam complexes. -/
def closedTensorMapShift {K K' L L' : Cx (FoamCat P k Empty)} (r₁ r₂ : ℤ)
    (φ : K ⟶ (FoamCat.shiftCx r₁).obj K') (ψ : L ⟶ (FoamCat.shiftCx r₂).obj L') :
    closedTensor.tensor K L ⟶
      (FoamCat.shiftCx (r₁ + r₂)).obj (closedTensor.tensor K' L') where
  f p q := closedTensorQ r₁ r₂ (φ.f p.1 q.1) (ψ.f p.2 q.2)
  deg := by
    intro p q h
    have h1 : φ.f p.1 q.1 ≠ 0 := fun h0 => h (by
      apply FoamCat.hom_ext
      simp only [closedTensorQ_val, FoamCat.zero_val]
      ext σ τ
      have h0' : (φ.f p.1 q.1).val = 0 := congrArg Subtype.val h0
      simp [Web.tmul_apply, h0'])
    have h2 : ψ.f p.2 q.2 ≠ 0 := fun h0 => h (by
      apply FoamCat.hom_ext
      simp only [closedTensorQ_val, FoamCat.zero_val]
      ext σ τ
      have h0' : (ψ.f p.2 q.2).val = 0 := congrArg Subtype.val h0
      simp [Web.tmul_apply, h0'])
    change K'.deg q.1 + L'.deg q.2 = (K.deg p.1 + L.deg p.2) + 0
    have hd1 := φ.deg p.1 q.1 h1
    have hd2 := ψ.deg p.2 q.2 h2
    change K'.deg q.1 = K.deg p.1 + 0 at hd1
    change L'.deg q.2 = L.deg p.2 + 0 at hd2
    omega
  comm := by
    refine Mat_.hom_ext _ _ fun (p : K.X.ι × L.X.ι) (q : K'.X.ι × L'.X.ι) => FoamCat.hom_ext ?_
    change (∑ t : K.X.ι × L.X.ι, (closedTensor.tensor K L).d p t ≫
        closedTensorQ r₁ r₂ (φ.f t.1 q.1) (ψ.f t.2 q.2)).val =
      (∑ t : K'.X.ι × L'.X.ι, closedTensorQ r₁ r₂ (φ.f p.1 t.1) (ψ.f p.2 t.2) ≫
        FoamCat.shiftMap (r₁ + r₂) ((closedTensor.tensor K' L').d t q)).val
    rw [foam_sum_val, foam_sum_val]
    have hφc := congrArg Subtype.val (congrFun₂ φ.comm p.1 q.1)
    have hψc := congrArg Subtype.val (congrFun₂ ψ.comm p.2 q.2)
    have hL : (∑ t : K.X.ι × L.X.ι,
        ((closedTensor.tensor K L).d p t ≫
          closedTensorQ r₁ r₂ (φ.f t.1 q.1) (ψ.f t.2 q.2)).val) =
        Web.tmul ((K.d ≫ φ.f) p.1 q.1).val (ψ.f p.2 q.2).val +
          Web.tmul ((K.sgn ≫ φ.f) p.1 q.1).val ((L.d ≫ ψ.f) p.2 q.2).val := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ a b,
          ((closedTensor.tensor K L).d p (a, b) ≫
            closedTensorQ r₁ r₂ (φ.f a q.1) (ψ.f b q.2)).val =
          Web.tmul ((K.d p.1 a).val ⬝ (φ.f a q.1).val)
            (((𝟙 L.X : L.X ⟶ L.X) p.2 b).val ⬝ (ψ.f b q.2).val) +
          Web.tmul ((K.sgn p.1 a).val ⬝ (φ.f a q.1).val)
            ((L.d p.2 b).val ⬝ (ψ.f b q.2).val) := fun a b => by
        change ((closedTensor.map (K.d p.1 a) ((𝟙 L.X : L.X ⟶ L.X) p.2 b)).val +
            (closedTensor.map (K.sgn p.1 a) (L.d p.2 b)).val) ⬝
            Web.tmul (φ.f a q.1).val (ψ.f b q.2).val = _
        rw [closedTensor_map_val, closedTensor_map_val, Matrix.add_mul,
          Web.tmul_mul_tmul, Web.tmul_mul_tmul]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · refine Matrix.ext fun (σ : (K.X.X p.1).E ⊕ (L.X.X p.2).E → Bool)
            (τ : (K'.X.X q.1).E ⊕ (L'.X.X q.2).E → Bool) => ?_
        simp only [Matrix.sum_apply, Web.tmul_apply, Mat_.comp_apply, foam_sum_val,
          ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_eq_single p.2]
        · rw [Mat_.id_apply_self, FoamCat.id_val, (ψ.f p.2 q.2).property.supported.proj_mul]
        · intro b _ hb
          rw [Mat_.id_apply_of_ne L.X p.2 b hb.symm, FoamCat.zero_val, Matrix.zero_mul]
          rfl
        · simp
      · refine Matrix.ext fun (σ : (K.X.X p.1).E ⊕ (L.X.X p.2).E → Bool)
            (τ : (K'.X.X q.1).E ⊕ (L'.X.X q.2).E → Bool) => ?_
        simp only [Matrix.sum_apply, Web.tmul_apply, Mat_.comp_apply, foam_sum_val,
          ← Finset.mul_sum, ← Finset.sum_mul]
        rfl
    have hR : (∑ t : K'.X.ι × L'.X.ι,
        (closedTensorQ r₁ r₂ (φ.f p.1 t.1) (ψ.f p.2 t.2) ≫
          FoamCat.shiftMap (r₁ + r₂) ((closedTensor.tensor K' L').d t q)).val) =
        Web.tmul ((φ.f ≫ ((FoamCat.shiftCx r₁).obj K').d) p.1 q.1).val (ψ.f p.2 q.2).val +
          Web.tmul ((φ.f ≫ ((FoamCat.shiftCx r₁).obj K').sgn) p.1 q.1).val
            ((ψ.f ≫ ((FoamCat.shiftCx r₂).obj L').d) p.2 q.2).val := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ a b,
          (closedTensorQ r₁ r₂ (φ.f p.1 a) (ψ.f p.2 b) ≫
            FoamCat.shiftMap (r₁ + r₂) ((closedTensor.tensor K' L').d (a, b) q)).val =
          Web.tmul ((φ.f p.1 a).val ⬝ (K'.d a q.1).val)
            ((ψ.f p.2 b).val ⬝ ((𝟙 L'.X : L'.X ⟶ L'.X) b q.2).val) +
          Web.tmul ((φ.f p.1 a).val ⬝ (K'.sgn a q.1).val)
            ((ψ.f p.2 b).val ⬝ (L'.d b q.2).val) := fun a b => by
        change Web.tmul (φ.f p.1 a).val (ψ.f p.2 b).val ⬝
            ((closedTensor.map (K'.d a q.1) ((𝟙 L'.X : L'.X ⟶ L'.X) b q.2)).val +
              (closedTensor.map (K'.sgn a q.1) (L'.d b q.2)).val) = _
        rw [closedTensor_map_val, closedTensor_map_val, Matrix.mul_add,
          Web.tmul_mul_tmul, Web.tmul_mul_tmul]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · refine Matrix.ext fun (σ : (K.X.X p.1).E ⊕ (L.X.X p.2).E → Bool)
            (τ : (K'.X.X q.1).E ⊕ (L'.X.X q.2).E → Bool) => ?_
        simp only [Matrix.sum_apply, Web.tmul_apply, Mat_.comp_apply, foam_sum_val,
          ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        rw [Finset.sum_eq_single q.2]
        · rw [Mat_.id_apply_self, FoamCat.id_val]
          have hmul : (ψ.f p.2 q.2).val ⬝ (L'.X.X q.2).web.proj = (ψ.f p.2 q.2).val :=
            (ψ.f p.2 q.2).property.supported.mul_proj
          exact congrFun₂ hmul (σ ∘ Sum.inr) (τ ∘ Sum.inr)
        · intro b _ hb
          rw [Mat_.id_apply_of_ne L'.X b q.2 hb, FoamCat.zero_val, Matrix.mul_zero]
          rfl
        · simp
      · refine Matrix.ext fun (σ : (K.X.X p.1).E ⊕ (L.X.X p.2).E → Bool)
            (τ : (K'.X.X q.1).E ⊕ (L'.X.X q.2).E → Bool) => ?_
        simp only [Matrix.sum_apply, Web.tmul_apply, Mat_.comp_apply, foam_sum_val,
          ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Cx.sgn, FoamCat.shiftCx, Cx.map, Functor.mapMat_]
        by_cases ha : a = q.1
        · subst ha
          change ((φ.f p.1 q.1).val ⬝ ((K'.deg q.1).negOnePow • 𝟙 K'.X q.1 q.1).val) _ _ =
            (φ.f p.1 q.1 ≫ ((K'.deg q.1).negOnePow •
              𝟙 ((FoamCat.shiftCx r₁).obj K').X q.1 q.1)).val _ _
          rw [Mat_.id_apply_self, Mat_.id_apply_self]
          rfl
        · change ((φ.f p.1 a).val ⬝ ((K'.deg a).negOnePow • 𝟙 K'.X a q.1).val) _ _ =
            (φ.f p.1 a ≫ ((K'.deg a).negOnePow • 𝟙 ((FoamCat.shiftCx r₁).obj K').X a q.1)).val _ _
          rw [Mat_.id_apply_of_ne K'.X a q.1 ha,
            Mat_.id_apply_of_ne ((FoamCat.shiftCx r₁).obj K').X a q.1 ha]
          rfl
    rw [hL, hR, hφc, hψc]
    congr 2
    have hc := Cx.sgn_comm φ.deg
    exact congrArg Subtype.val (congrFun₂ hc p.1 q.1)

/-- Canonical swap isomorphism `X ⊔ Y ≅ Y ⊔ X` on closed foam objects. -/
def swapObjIso (X Y : FoamCat P k Empty) :
    closedTensor.obj X Y ≅ closedTensor.obj Y X :=
  relabelIsoEq (Equiv.sumComm X.E Y.E)
    (by
      ext p
      · rcases p with y | x <;> rfl
      · exact p.elim)
    (add_comm _ _)

/-- Naturality of `swapObjIso` under disjoint unions of arrows. -/
theorem swapObjIso_natural {X X' Y Y' : FoamCat P k Empty} (f : X ⟶ X') (g : Y ⟶ Y') :
    closedTensor.map f g ≫ (swapObjIso X' Y').hom =
      (swapObjIso X Y).hom ≫ closedTensor.map g f := by
  apply FoamCat.hom_ext
  rw [FoamCat.comp_val, FoamCat.comp_val, closedTensor_map_val, closedTensor_map_val]
  refine Matrix.ext fun (σ : X.E ⊕ Y.E → Bool) (τ : Y'.E ⊕ X'.E → Bool) => ?_
  change (Web.tmul f.val g.val ⬝
      ((X'.web.tensor Y'.web).reindex emptyEmbed).relabelMat (Equiv.sumComm X'.E Y'.E)) σ τ =
    (((X.web.tensor Y.web).reindex emptyEmbed).relabelMat (Equiv.sumComm X.E Y.E) ⬝
      Web.tmul g.val f.val) σ τ
  rw [Web.mul_relabelMat_apply, Matrix.mul_apply,
    Finset.sum_eq_single (σ ∘ (Equiv.sumComm X.E Y.E).symm)]
  · rw [Web.relabelMat]
    have hcomp : (σ ∘ (Equiv.sumComm X.E Y.E).symm) ∘ Equiv.sumComm X.E Y.E = σ := by
      funext x; simp
    rw [hcomp, eq_self_iff_true, and_true, Web.tmul_apply, Web.tmul_apply]
    have h1 : (τ ∘ Equiv.sumComm X'.E Y'.E) ∘ Sum.inl = τ ∘ Sum.inr := rfl
    have h2 : (τ ∘ Equiv.sumComm X'.E Y'.E) ∘ Sum.inr = τ ∘ Sum.inl := rfl
    have h3 : (σ ∘ (Equiv.sumComm X.E Y.E).symm) ∘ Sum.inl = σ ∘ Sum.inr := rfl
    have h4 : (σ ∘ (Equiv.sumComm X.E Y.E).symm) ∘ Sum.inr = σ ∘ Sum.inl := rfl
    rw [h1, h2, h3, h4]
    by_cases hfg : f.val (σ ∘ Sum.inl) (τ ∘ Sum.inr) * g.val (σ ∘ Sum.inr) (τ ∘ Sum.inl) = 0
    · rw [hfg, zero_mul, mul_comm (g.val _ _), hfg, mul_zero]
    · have hf0 : f.val (σ ∘ Sum.inl) (τ ∘ Sum.inr) ≠ 0 := left_ne_zero_of_mul hfg
      have hg0 : g.val (σ ∘ Sum.inr) (τ ∘ Sum.inl) ≠ 0 := right_ne_zero_of_mul hfg
      have hA : ((X.web.tensor Y.web).reindex emptyEmbed).Adm σ := by
        rw [closedTensorWeb_adm, Web.tensor_adm]
        exact ⟨(f.property.supported _ _ hf0).1, (g.property.supported _ _ hg0).1⟩
      have hB : ((X'.web.tensor Y'.web).reindex emptyEmbed).Adm
          (τ ∘ Equiv.sumComm X'.E Y'.E) := by
        rw [closedTensorWeb_adm, Web.tensor_adm]
        exact ⟨(f.property.supported _ _ hf0).2.1, (g.property.supported _ _ hg0).2.1⟩
      rw [Web.chi_pos hA, Web.chi_pos hB, one_mul, mul_one, mul_comm]
  · intro μ _ hμ
    have hne : μ ∘ Equiv.sumComm X.E Y.E ≠ σ := fun h => hμ (by
      funext x
      have := congrFun h ((Equiv.sumComm X.E Y.E).symm x)
      simpa using this)
    rw [Web.relabelMat, Web.chi_neg (fun h => hne h.2), zero_mul]
  · simp

/-- The Koszul swap chain map `K ⊔ L → L ⊔ K` with sign `(-1)^{deg i · deg j}`. -/
def closedTensorSwap (K L : Cx (FoamCat P k Empty)) :
    closedTensor.tensor K L ⟶ closedTensor.tensor L K where
  f p q := by
    classical
    exact if h : p.1 = q.2 ∧ p.2 = q.1 then
      (Int.negOnePow (K.deg p.1 * L.deg p.2) : ℤ) •
        ((swapObjIso (K.X.X p.1) (L.X.X p.2)).hom ≫
          eqToHom (show closedTensor.obj (L.X.X p.2) (K.X.X p.1) =
            closedTensor.obj (L.X.X q.1) (K.X.X q.2) by rw [h.1, h.2]))
    else 0
  deg := by
    classical
    intro p q h
    by_cases hpq : p.1 = q.2 ∧ p.2 = q.1
    · change L.deg q.1 + K.deg q.2 = (K.deg p.1 + L.deg p.2) + 0
      rw [← hpq.1, ← hpq.2]
      omega
    · exact (h (dite_eq_right_iff.mpr fun h' => (hpq h').elim)).elim
  comm := by
    classical
    refine Mat_.hom_ext _ _ fun p q => ?_
    rcases p with ⟨i, j⟩
    rcases q with ⟨j', i'⟩
    change (∑ t : K.X.ι × L.X.ι, (closedTensor.tensor K L).d (i, j) t ≫
        (if h : t.1 = i' ∧ t.2 = j' then
          (Int.negOnePow (K.deg t.1 * L.deg t.2) : ℤ) •
            ((swapObjIso (K.X.X t.1) (L.X.X t.2)).hom ≫
              eqToHom (show closedTensor.obj (L.X.X t.2) (K.X.X t.1) =
                closedTensor.obj (L.X.X j') (K.X.X i') by rw [h.1, h.2]))
        else 0)) =
      ∑ t : L.X.ι × K.X.ι,
        (if h : i = t.2 ∧ j = t.1 then
          (Int.negOnePow (K.deg i * L.deg j) : ℤ) •
            ((swapObjIso (K.X.X i) (L.X.X j)).hom ≫
              eqToHom (show closedTensor.obj (L.X.X j) (K.X.X i) =
                closedTensor.obj (L.X.X t.1) (K.X.X t.2) by rw [h.1, h.2]))
        else 0) ≫ (closedTensor.tensor L K).d t (j', i')
    rw [Finset.sum_eq_single (i', j')]
    · rw [Finset.sum_eq_single (j, i)]
      · simp only [dite_eq_ite, eqToHom_refl, Category.comp_id]
        change (closedTensor.map (K.d i i') ((𝟙 L.X : L.X ⟶ L.X) j j') +
            closedTensor.map (K.sgn i i') (L.d j j')) ≫
            ((Int.negOnePow (K.deg i' * L.deg j') : ℤ) • (swapObjIso (K.X.X i') (L.X.X j')).hom) =
          ((Int.negOnePow (K.deg i * L.deg j) : ℤ) • (swapObjIso (K.X.X i) (L.X.X j)).hom) ≫
            (closedTensor.map (L.d j j') ((𝟙 K.X : K.X ⟶ K.X) i i') +
              closedTensor.map (L.sgn j j') (K.d i i'))
        rw [Preadditive.add_comp, Preadditive.comp_add,
          add_comm (a := _ ≫ closedTensor.map (L.d j j') _)]
        have hzsmul : ∀ (A A' B B' : FoamCat P k Empty) (z : ℤ) (u : A ⟶ A') (v : B ⟶ B'),
            closedTensor.map (z • u) v = z • closedTensor.map u v := fun A A' B B' z u v => by
          apply FoamCat.hom_ext
          have hcoe : ∀ {C D : FoamCat P k Empty} (m : C ⟶ D), (z • m).val = z • m.val :=
            fun _ => rfl
          rw [hcoe, closedTensor_map_val, closedTensor_map_val, hcoe]
          ext σ τ
          simp only [Matrix.smul_apply, Web.tmul_apply, zsmul_eq_mul, mul_assoc]
        congr 1
        · by_cases hj : j = j'
          · subst hj
            by_cases hkd : K.d i i' = 0
            · simp [hkd, closedTensor.map_zero_left, closedTensor.map_zero_right]
            · have hdeg : K.deg i' = K.deg i + 1 := K.d_deg i i' hkd
              rw [Mat_.id_apply_self, Cx.sgn, Mat_.id_apply_self,
                Preadditive.comp_zsmul, Preadditive.zsmul_comp, swapObjIso_natural]
              rw [Units.smul_def, hzsmul, Preadditive.comp_zsmul, smul_smul, ← Units.val_mul,
                ← Int.negOnePow_add, hdeg, add_mul, one_mul]
          · rw [Mat_.id_apply_of_ne L.X j j' hj, Cx.sgn, Mat_.id_apply_of_ne L.X j j' hj,
              smul_zero, closedTensor.map_zero_right, closedTensor.map_zero_left,
              Limits.zero_comp, Limits.comp_zero]
        · by_cases hi : i = i'
          · subst hi
            by_cases hld : L.d j j' = 0
            · simp [hld, closedTensor.map_zero_right, closedTensor.map_zero_left]
            · have hdeg : L.deg j' = L.deg j + 1 := L.d_deg j j' hld
              rw [Mat_.id_apply_self, Cx.sgn, Mat_.id_apply_self,
                Preadditive.comp_zsmul, Preadditive.zsmul_comp]
              rw [Units.smul_def, hzsmul, Preadditive.zsmul_comp, smul_smul, swapObjIso_natural,
                ← Units.val_mul, ← Int.negOnePow_add, hdeg, mul_add, mul_one,
                show K.deg i * L.deg j + K.deg i + K.deg i = K.deg i * L.deg j + (K.deg i + K.deg i)
                  by ring,
                Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), mul_one]
          · rw [Mat_.id_apply_of_ne K.X i i' hi, Cx.sgn, Mat_.id_apply_of_ne K.X i i' hi,
              smul_zero, closedTensor.map_zero_left, closedTensor.map_zero_right,
              Limits.zero_comp, Limits.comp_zero]
      · intro t _ ht
        have hne : ¬(i = t.2 ∧ j = t.1) := fun ⟨h1, h2⟩ => ht (Prod.ext h2.symm h1.symm)
        simp [hne]
      · simp
    · intro t _ ht
      have hne : ¬(t.1 = i' ∧ t.2 = j') := fun ⟨h1, h2⟩ => ht (Prod.ext h1 h2)
      simp [hne]
    · simp

/-- `closedTensorSwap` is an involution, hence a strict chain isomorphism. -/
theorem closedTensorSwap_comp_swap (K L : Cx (FoamCat P k Empty)) :
    closedTensorSwap K L ≫ closedTensorSwap L K = 𝟙 (closedTensor.tensor K L) := by
  classical
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun p q => ?_)
  rcases p with ⟨i, j⟩
  rcases q with ⟨i', j'⟩
  change (∑ t : L.X.ι × K.X.ι, (closedTensorSwap K L).f (i, j) t ≫
      (closedTensorSwap L K).f t (i', j')) =
    Cx.Hom.f (𝟙 (closedTensor.tensor K L)) (i, j) (i', j')
  rw [Finset.sum_eq_single (j, i)]
  · by_cases h : i = i' ∧ j = j'
    · rcases h with ⟨rfl, rfl⟩
      rw [Cx.id_f, Mat_.id_apply_self]
      simp only [closedTensorSwap, and_self, dite_true, eqToHom_refl, Category.comp_id,
        Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, ← Units.val_mul,
        ← Int.negOnePow_add, mul_comm (L.deg j) (K.deg i),
        Int.negOnePow_even _ (Even.add_self _), Units.val_one, one_smul]
      apply FoamCat.hom_ext
      refine Matrix.ext fun (σ τ : (K.X.X i).E ⊕ (L.X.X j).E → Bool) => ?_
      change ((((K.X.X i).web.tensor (L.X.X j).web).reindex emptyEmbed).relabelMat
            (Equiv.sumComm _ _) ⬝
          (((L.X.X j).web.tensor (K.X.X i).web).reindex emptyEmbed).relabelMat
            (Equiv.sumComm _ _)) σ τ =
        (((K.X.X i).web.tensor (L.X.X j).web).reindex emptyEmbed).proj σ τ
      rw [Web.mul_relabelMat_apply, Web.relabelMat]
      have hcomp : (τ ∘ Equiv.sumComm (L.X.X j).E (K.X.X i).E) ∘
          Equiv.sumComm (K.X.X i).E (L.X.X j).E = τ := by
        funext x; rcases x with a | b <;> rfl
      rw [hcomp]
      by_cases hστ : σ = τ
      · subst hστ
        rw [Web.proj_apply_self, Web.chi_mul_chi]
        apply Web.chi_congr
        rw [closedTensorWeb_adm, closedTensorWeb_adm, Web.tensor_adm, Web.tensor_adm]
        exact ⟨fun h => h.1.1, fun ⟨h1, h2⟩ => ⟨⟨⟨h1, h2⟩, rfl⟩, ⟨h2, h1⟩⟩⟩
      · rw [Web.proj_apply_ne _ hστ,
          Web.chi_neg (fun h => hστ h.2.symm), zero_mul]
    · have hpq : (i, j) ≠ (i', j') := fun he => h ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
      rw [Cx.id_f, Mat_.id_apply_of_ne _ _ _ hpq]
      have hne : ¬(j = j' ∧ i = i') := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
      simp [closedTensorSwap, hne]
  · intro t _ ht
    have hne : ¬(i = t.2 ∧ j = t.1) := fun ⟨h1, h2⟩ => ht (Prod.ext h2.symm h1.symm)
    simp [closedTensorSwap, hne]
  · simp

/-- Reduced quantum-summand congruence helper. -/
theorem reducedHomIncl_congr {K L : Cx (FoamCat P k Empty)} {q₁ q₂ : ℤ} (hq : q₁ = q₂)
    (f : (FoamCat.Reduced.homComplexQ K L q₁).V)
    (g : (FoamCat.Reduced.homComplexQ K L q₂).V)
    (hfg : ∀ i j, HEq (f i j) (g i j)) :
    FoamCat.Reduced.homIncl K L q₁ f = FoamCat.Reduced.homIncl K L q₂ g := by
  subst hq
  exact congrArg (FoamCat.Reduced.homIncl K L q₁)
    (funext fun i => funext fun j => eq_of_heq (hfg i j))

/-- Chain-level naturality of `closedSplitChain` under quantum-shifted chain maps. -/
theorem closedSplitChain_naturalShift {K K' L L' : Cx (FoamCat P k Empty)} (r₁ r₂ : ℤ)
    (φ : K ⟶ (FoamCat.shiftCx r₁).obj K') (ψ : L ⟶ (FoamCat.shiftCx r₂).obj L')
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum K).V)
    (y : (FoamCat.Reduced.homComplex Diagram.vacuum L).V) :
    FoamCat.Reduced.homCompL Diagram.vacuum (closedTensor.tensor K L) (closedTensor.tensor K' L')
        ((FoamCat.Reduced.reduceHom _ _).f
          (FoamCat.homIncl _ _ (r₁ + r₂) (closedTensorMapShift r₁ r₂ φ ψ).f))
        ((closedSplitChain K L).f (x ⊗ₜ[k] y)) =
      (closedSplitChain K' L').f
        (FoamCat.Reduced.homCompL Diagram.vacuum K K'
            ((FoamCat.Reduced.reduceHom K K').f (FoamCat.homIncl K K' r₁ φ.f)) x ⊗ₜ[k]
          FoamCat.Reduced.homCompL Diagram.vacuum L L'
            ((FoamCat.Reduced.reduceHom L L').f (FoamCat.homIncl L L' r₂ ψ.f)) y) := by
  have H :
      (closedSplitBilinear K L).compr₂
          (FoamCat.Reduced.homCompL Diagram.vacuum
            (closedTensor.tensor K L) (closedTensor.tensor K' L')
            ((FoamCat.Reduced.reduceHom _ _).f
              (FoamCat.homIncl _ _ (r₁ + r₂) (closedTensorMapShift r₁ r₂ φ ψ).f))) =
        (closedSplitBilinear K' L').compl₁₂
          (FoamCat.Reduced.homCompL Diagram.vacuum K K'
            ((FoamCat.Reduced.reduceHom K K').f (FoamCat.homIncl K K' r₁ φ.f)))
          (FoamCat.Reduced.homCompL Diagram.vacuum L L'
            ((FoamCat.Reduced.reduceHom L L').f (FoamCat.homIncl L L' r₂ ψ.f))) := by
    refine QuantumSum.bilinear_ext _ _ fun q₁ q₂ f g => ?_
    change FoamCat.Reduced.homCompL Diagram.vacuum
        (closedTensor.tensor K L) (closedTensor.tensor K' L')
        ((FoamCat.Reduced.reduceHom _ _).f
          (FoamCat.homIncl _ _ (r₁ + r₂) (closedTensorMapShift r₁ r₂ φ ψ).f))
        (closedSplitBilinear K L
          (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f)
          (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g)) =
      closedSplitBilinear K' L'
        (FoamCat.Reduced.homCompL Diagram.vacuum K K'
          ((FoamCat.Reduced.reduceHom K K').f (FoamCat.homIncl K K' r₁ φ.f))
          (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f))
        (FoamCat.Reduced.homCompL Diagram.vacuum L L'
          ((FoamCat.Reduced.reduceHom L L').f (FoamCat.homIncl L L' r₂ ψ.f))
          (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g))
    rw [closedSplitBilinear_incl, FoamCat.Reduced.reduceHom_incl, FoamCat.Reduced.reduceHom_incl,
      FoamCat.Reduced.reduceHom_incl, FoamCat.Reduced.homCompL_incl, FoamCat.Reduced.homCompL_incl,
      FoamCat.Reduced.homCompL_incl, closedSplitBilinear_incl]
    refine reducedHomIncl_congr (by ring) _ _ fun u q' => ?_
    rcases u with ⟨⟩
    rcases q' with ⟨i', j'⟩
    let fa : ∀ a : K.X.ι, emptyObj P k ⟶ FoamCat.shiftObj (K.X.X a) q₁ :=
      fun a => Classical.choose (FoamCat₀.map_surjective (f () a))
    have hfa : ∀ a, (FoamCat₀.reduce P k Empty).map (fa a) = f () a :=
      fun a => Classical.choose_spec (FoamCat₀.map_surjective (f () a))
    let gb : ∀ b : L.X.ι, emptyObj P k ⟶ FoamCat.shiftObj (L.X.X b) q₂ :=
      fun b => Classical.choose (FoamCat₀.map_surjective (g () b))
    have hgb : ∀ b, (FoamCat₀.reduce P k Empty).map (gb b) = g () b :=
      fun b => Classical.choose_spec (FoamCat₀.map_surjective (g () b))
    have hLHS :
        FoamCat.Reduced.matrixCompQ Diagram.vacuum
            (closedTensor.tensor K L) (closedTensor.tensor K' L') (q₁ + q₂) (r₁ + r₂)
            (closedSplitQ K L q₁ q₂ f g)
            ((FoamCat.Reduced.reduceQ _ _ (r₁ + r₂)).f (closedTensorMapShift r₁ r₂ φ ψ).f)
            () (i', j') =
          (FoamCat₀.reduce P k Empty).map
            (∑ p : K.X.ι × L.X.ι,
              FoamCat.compQ (q₁ + q₂) (r₁ + r₂)
                (vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ (fa p.1) (gb p.2))
                (closedTensorQ r₁ r₂ (φ.f p.1 i') (ψ.f p.2 j'))) := by
      have hstep : ∀ p : K.X.ι × L.X.ι,
          FoamCat₀.compQ (q₁ + q₂) (r₁ + r₂) (closedSplitQ K L q₁ q₂ f g () p)
            ((FoamCat₀.reduce P k Empty).map (closedTensorQ r₁ r₂ (φ.f p.1 i') (ψ.f p.2 j'))) =
          (FoamCat₀.reduce P k Empty).map
            (FoamCat.compQ (q₁ + q₂) (r₁ + r₂)
              (vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ (fa p.1) (gb p.2))
              (closedTensorQ r₁ r₂ (φ.f p.1 i') (ψ.f p.2 j'))) := fun p => by
        change FoamCat₀.compQ (q₁ + q₂) (r₁ + r₂)
          ((FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
            closedTensor₀Q _ _ _ _ q₁ q₂ (f () p.1) (g () p.2))
          ((FoamCat₀.reduce P k Empty).map (closedTensorQ r₁ r₂ (φ.f p.1 i') (ψ.f p.2 j'))) = _
        rw [← hfa p.1, ← hgb p.2, closedTensor₀Q_reduce, ← CategoryTheory.Functor.map_comp,
          FoamCat₀.compQ_reduce]
      exact (Finset.sum_congr rfl fun p _ => hstep p).trans (reduce_map_sum _ _).symm
    have hRHS :
        closedSplitQ K' L' (q₁ + r₁) (q₂ + r₂)
            (FoamCat.Reduced.matrixCompQ Diagram.vacuum K K' q₁ r₁ f
              ((FoamCat.Reduced.reduceQ K K' r₁).f φ.f))
            (FoamCat.Reduced.matrixCompQ Diagram.vacuum L L' q₂ r₂ g
              ((FoamCat.Reduced.reduceQ L L' r₂).f ψ.f))
            () (i', j') =
          (FoamCat₀.reduce P k Empty).map
            (vacuumTensorIso.hom ≫
              closedTensorQ (q₁ + r₁) (q₂ + r₂)
                (∑ a : K.X.ι, FoamCat.compQ q₁ r₁ (fa a) (φ.f a i'))
                (∑ b : L.X.ι, FoamCat.compQ q₂ r₂ (gb b) (ψ.f b j'))) := by
      change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
        closedTensor₀Q _ _ _ _ (q₁ + r₁) (q₂ + r₂)
          (∑ a : K.X.ι, FoamCat₀.compQ q₁ r₁ (f () a) ((FoamCat₀.reduce P k Empty).map (φ.f a i')))
          (∑ b : L.X.ι, FoamCat₀.compQ q₂ r₂ (g () b) ((FoamCat₀.reduce P k Empty).map (ψ.f b j')))
        = _
      have h1 : (∑ a : K.X.ι, FoamCat₀.compQ q₁ r₁ (f () a)
            ((FoamCat₀.reduce P k Empty).map (φ.f a i'))) =
          (FoamCat₀.reduce P k Empty).map (∑ a : K.X.ι, FoamCat.compQ q₁ r₁ (fa a) (φ.f a i')) :=
        (Finset.sum_congr rfl fun a _ => by
          rw [← hfa a, FoamCat₀.compQ_reduce]).trans (reduce_map_sum _ _).symm
      have h2 : (∑ b : L.X.ι, FoamCat₀.compQ q₂ r₂ (g () b)
            ((FoamCat₀.reduce P k Empty).map (ψ.f b j'))) =
          (FoamCat₀.reduce P k Empty).map (∑ b : L.X.ι, FoamCat.compQ q₂ r₂ (gb b) (ψ.f b j')) :=
        (Finset.sum_congr rfl fun b _ => by
          rw [← hgb b, FoamCat₀.compQ_reduce]).trans (reduce_map_sum _ _).symm
      rw [h1, h2, closedTensor₀Q_reduce, ← CategoryTheory.Functor.map_comp]
    rw [hLHS, hRHS]
    have hmat :
        (∑ p : K.X.ι × L.X.ι,
            FoamCat.compQ (q₁ + q₂) (r₁ + r₂)
              (vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ (fa p.1) (gb p.2))
              (closedTensorQ r₁ r₂ (φ.f p.1 i') (ψ.f p.2 j'))).val =
          (vacuumTensorIso.hom ≫
            closedTensorQ (q₁ + r₁) (q₂ + r₂)
              (∑ a : K.X.ι, FoamCat.compQ q₁ r₁ (fa a) (φ.f a i'))
              (∑ b : L.X.ι, FoamCat.compQ q₂ r₂ (gb b) (ψ.f b j'))).val := by
      rw [foam_sum_val]
      change (∑ p : K.X.ι × L.X.ι,
          (vacuumTensorIso.hom.val ⬝ Web.tmul (fa p.1).val (gb p.2).val) ⬝
            Web.tmul (φ.f p.1 i').val (ψ.f p.2 j').val) =
        vacuumTensorIso.hom.val ⬝
          Web.tmul (∑ a : K.X.ι, FoamCat.compQ q₁ r₁ (fa a) (φ.f a i')).val
            (∑ b : L.X.ι, FoamCat.compQ q₂ r₂ (gb b) (ψ.f b j')).val
      rw [foam_sum_val, foam_sum_val, Fintype.sum_prod_type]
      let hA : Matrix (Empty → Bool) ((K'.X.X i').E → Bool) R :=
        ∑ a : K.X.ι, (fa a).val ⬝ (φ.f a i').val
      let hB : Matrix (Empty → Bool) ((L'.X.X j').E → Bool) R :=
        ∑ b : L.X.ι, (gb b).val ⬝ (ψ.f b j').val
      have hterm : ∀ (a : K.X.ι) (b : L.X.ι),
          (vacuumTensorIso.hom.val ⬝ Web.tmul (fa a).val (gb b).val) ⬝
              Web.tmul (φ.f a i').val (ψ.f b j').val =
            vacuumTensorIso.hom.val ⬝
              Web.tmul ((fa a).val ⬝ (φ.f a i').val) ((gb b).val ⬝ (ψ.f b j').val) :=
        fun a b => by rw [Matrix.mul_assoc, Web.tmul_mul_tmul]
      change (∑ a : K.X.ι, ∑ b : L.X.ι,
          (vacuumTensorIso.hom.val ⬝ Web.tmul (fa a).val (gb b).val) ⬝
            Web.tmul (φ.f a i').val (ψ.f b j').val) =
        vacuumTensorIso.hom.val ⬝ Web.tmul hA hB
      simp_rw [hterm, ← Matrix.mul_sum]
      congr 1
      refine Matrix.ext fun (σ : Empty ⊕ Empty → Bool)
          (τ : (K'.X.X i').E ⊕ (L'.X.X j').E → Bool) => ?_
      simp only [hA, hB, Matrix.sum_apply, Web.tmul_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    exact reduce_hom_heq (by ring) _ _ hmat
  exact LinearMap.congr_fun (LinearMap.congr_fun H x) y

/-- Entrywise matrix calculation for the Koszul swap on `closedSplitChain`. -/
theorem closedSplitChain_swap_entry (K L : Cx (FoamCat P k Empty))
    {q₁ q₂ h₁ h₂ : ℤ} {i : K.X.ι} {j : L.X.ι} (hdi : K.deg i = h₁) (hdj : L.deg j = h₂)
    (fa : emptyObj P k ⟶ FoamCat.shiftObj (K.X.X i) q₁)
    (gb : emptyObj P k ⟶ FoamCat.shiftObj (L.X.X j) q₂) :
    (FoamCat.compQ (q₁ + q₂) 0
      (vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ fa gb)
      (FoamCat.matrixAtZero _ _ (closedTensorSwap K L).f (i, j) (j, i))).val =
    ((Int.negOnePow (h₁ * h₂) : ℤ) •
      (vacuumTensorIso.hom ≫ closedTensorQ q₂ q₁ gb fa)).val := by
  refine Matrix.ext fun (σ : Empty → Bool) (τ : (L.X.X j).E ⊕ (K.X.X i).E → Bool) => ?_
  change ((vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ fa gb).val ⬝
    ((closedTensorSwap K L).f (i, j) (j, i)).val) σ τ = _
  simp only [closedTensorSwap, and_self, dite_true, eqToHom_refl, Category.comp_id, hdi, hdj]
  change ((vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ fa gb).val ⬝
    ((Int.negOnePow (h₁ * h₂) : ℤ) •
      (((K.X.X i).web.tensor (L.X.X j).web).reindex emptyEmbed).relabelMat
        (Equiv.sumComm _ _))) σ τ =
    ((Int.negOnePow (h₁ * h₂) : ℤ) •
      (vacuumTensorIso.hom ≫ closedTensorQ q₂ q₁ gb fa).val) σ τ
  rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply]
  congr 1
  rw [Web.mul_relabelMat_apply, vacuumTensor_closedTensorQ_val, vacuumTensor_closedTensorQ_val]
  change fa.val σ (τ ∘ Sum.inr) * gb.val σ (τ ∘ Sum.inl) *
      Web.chi ((((K.X.X i).web.tensor (L.X.X j).web).reindex emptyEmbed).Adm
        (τ ∘ Equiv.sumComm (K.X.X i).E (L.X.X j).E)) =
    gb.val σ (τ ∘ Sum.inl) * fa.val σ (τ ∘ Sum.inr)
  by_cases h0 : fa.val σ (τ ∘ Sum.inr) * gb.val σ (τ ∘ Sum.inl) = 0
  · rw [h0, zero_mul, mul_comm, h0]
  · have hA : (((K.X.X i).web.tensor (L.X.X j).web).reindex emptyEmbed).Adm
        (τ ∘ Equiv.sumComm (K.X.X i).E (L.X.X j).E) := by
      rw [closedTensorWeb_adm, Web.tensor_adm]
      exact ⟨(fa.property.supported _ _ (left_ne_zero_of_mul h0)).2.1,
        (gb.property.supported _ _ (right_ne_zero_of_mul h0)).2.1⟩
    rw [Web.chi_pos hA, mul_one, mul_comm]

/-- Chain-level Koszul compatibility of `closedSplitChain` with `closedTensorSwap`. -/
theorem closedSplitChain_swap (K L : Cx (FoamCat P k Empty))
    (x : (FoamCat.Reduced.homComplex Diagram.vacuum K).V)
    (y : (FoamCat.Reduced.homComplex Diagram.vacuum L).V) :
    FoamCat.Reduced.homCompL Diagram.vacuum (closedTensor.tensor K L) (closedTensor.tensor L K)
        (FoamCat.Reduced.reducedMatrix (closedTensor.tensor K L) (closedTensor.tensor L K)
          (closedTensorSwap K L).f)
        ((closedSplitChain K L).f (x ⊗ₜ[k] y)) =
      (closedSplitChain L K).f ((GComplex.koszulHom _ _).f (x ⊗ₜ[k] y)) := by
  have H :
      ((FoamCat.Reduced.homCompL Diagram.vacuum
          (closedTensor.tensor K L) (closedTensor.tensor L K)
          (FoamCat.Reduced.reducedMatrix (closedTensor.tensor K L) (closedTensor.tensor L K)
            (closedTensorSwap K L).f)).comp (closedSplitChain K L).f) =
        (closedSplitChain L K).f.comp (GComplex.koszulHom _ _).f := by
    refine GComplex.tensor_hom_ext _ _ fun h₁ q₁ h₂ q₂ a b ha hb => ?_
    change FoamCat.Reduced.homCompL Diagram.vacuum
        (closedTensor.tensor K L) (closedTensor.tensor L K)
        (FoamCat.Reduced.reducedMatrix _ _ (closedTensorSwap K L).f)
        ((closedSplitChain K L).f (a ⊗ₜ[k] b)) =
      (closedSplitChain L K).f ((GComplex.koszulHom _ _).f (a ⊗ₜ[k] b))
    rw [show (GComplex.koszulHom _ _).f (a ⊗ₜ[k] b) =
        (Int.negOnePow (h₁ * h₂) : ℤ) • (b ⊗ₜ[k] a) from GComplex.koszul_tmul _ _ ha hb,
      map_zsmul]
    refine GComplex.sum_deg_le
      (S := LinearMap.eqLocus
        ((FoamCat.Reduced.homCompL Diagram.vacuum
            (closedTensor.tensor K L) (closedTensor.tensor L K)
            (FoamCat.Reduced.reducedMatrix _ _ (closedTensorSwap K L).f)).comp
          ((closedSplitBilinear K L).flip b))
        ((Int.negOnePow (h₁ * h₂) : ℤ) • (closedSplitBilinear L K b)))
      (fun r₁ f hf => ?_) ha
    by_cases hr₁ : q₁ = r₁
    · subst hr₁
      refine GComplex.sum_deg_le
        (S := LinearMap.eqLocus
          ((FoamCat.Reduced.homCompL Diagram.vacuum
              (closedTensor.tensor K L) (closedTensor.tensor L K)
              (FoamCat.Reduced.reducedMatrix _ _ (closedTensorSwap K L).f)).comp
            (closedSplitBilinear K L (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f)))
          ((Int.negOnePow (h₁ * h₂) : ℤ) •
            ((closedSplitBilinear L K).flip (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f))))
        (fun r₂ g hg => ?_) hb
      by_cases hr₂ : q₂ = r₂
      · subst hr₂
        have hf' : IsHomog (FoamCat₀.reduceCx.obj Diagram.vacuum).deg
            ((FoamCat₀.shiftCx q₁).obj (FoamCat₀.reduceCx.obj K)).deg h₁ f := by
          simpa [FoamCat₀.homComplexQ, GComplex.qshift, Cx.homComplex₀, Cx.homBideg,
            Cx.homPart] using hf
        have hg' : IsHomog (FoamCat₀.reduceCx.obj Diagram.vacuum).deg
            ((FoamCat₀.shiftCx q₂).obj (FoamCat₀.reduceCx.obj L)).deg h₂ g := by
          simpa [FoamCat₀.homComplexQ, GComplex.qshift, Cx.homComplex₀, Cx.homBideg,
            Cx.homPart] using hg
        change FoamCat.Reduced.homCompL Diagram.vacuum
            (closedTensor.tensor K L) (closedTensor.tensor L K)
            ((FoamCat.Reduced.reduceHom _ _).f
              (FoamCat.homIncl _ _ 0 (FoamCat.matrixAtZero _ _ (closedTensorSwap K L).f)))
            (closedSplitBilinear K L
              (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f)
              (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g)) =
          (Int.negOnePow (h₁ * h₂) : ℤ) •
            closedSplitBilinear L K
              (FoamCat.Reduced.homIncl Diagram.vacuum L q₂ g)
              (FoamCat.Reduced.homIncl Diagram.vacuum K q₁ f)
        rw [closedSplitBilinear_incl, closedSplitBilinear_incl, FoamCat.Reduced.reduceHom_incl,
          FoamCat.Reduced.homCompL_incl, ← map_zsmul]
        refine reducedHomIncl_congr (by ring) _ _ fun u q' => ?_
        rcases u with ⟨⟩
        rcases q' with ⟨j, i⟩
        classical
        change HEq
          (∑ p : K.X.ι × L.X.ι,
            FoamCat₀.compQ (q₁ + q₂) 0 (closedSplitQ K L q₁ q₂ f g () p)
              ((FoamCat₀.reduce P k Empty).map
                (FoamCat.matrixAtZero _ _ (closedTensorSwap K L).f p (j, i))))
          ((Int.negOnePow (h₁ * h₂) : ℤ) • closedSplitQ L K q₂ q₁ g f () (j, i))
        rw [Finset.sum_eq_single (i, j)]
        · by_cases hfi : f () i = 0
          · have h1 : closedSplitQ K L q₁ q₂ f g () (i, j) = 0 := by
              change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
                closedTensor₀Q _ _ _ _ q₁ q₂ (f () i) (g () j) = 0
              rw [hfi, map_zero, LinearMap.zero_apply, Limits.comp_zero]
            have h2 : closedSplitQ L K q₂ q₁ g f () (j, i) = 0 := by
              change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
                closedTensor₀Q _ _ _ _ q₂ q₁ (g () j) (f () i) = 0
              rw [hfi, map_zero, Limits.comp_zero]
            have hL0 : FoamCat₀.compQ (X := emptyObj P k) (q₁ + q₂) 0 0
                ((FoamCat₀.reduce P k Empty).map
                  (FoamCat.matrixAtZero _ _ (closedTensorSwap K L).f (i, j) (j, i))) = 0 :=
              (LinearMap.congr_fun
                (FoamCat₀.compQL (emptyObj P k) ((closedTensor.tensor K L).X.X (i, j))
                  ((closedTensor.tensor L K).X.X (j, i)) (q₁ + q₂) 0).map_zero
                ((FoamCat₀.reduce P k Empty).map
                  (FoamCat.matrixAtZero _ _ (closedTensorSwap K L).f (i, j) (j, i)))).trans
                (LinearMap.zero_apply _)
            rw [h1, hL0, h2, smul_zero]
            exact reduce_hom_heq (by ring) 0 0 rfl
          · by_cases hgj : g () j = 0
            · have h1 : closedSplitQ K L q₁ q₂ f g () (i, j) = 0 := by
                change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
                  closedTensor₀Q _ _ _ _ q₁ q₂ (f () i) (g () j) = 0
                rw [hgj, map_zero, Limits.comp_zero]
              have h2 : closedSplitQ L K q₂ q₁ g f () (j, i) = 0 := by
                change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
                  closedTensor₀Q _ _ _ _ q₂ q₁ (g () j) (f () i) = 0
                rw [hgj, map_zero, LinearMap.zero_apply, Limits.comp_zero]
              have hL0 : FoamCat₀.compQ (X := emptyObj P k) (q₁ + q₂) 0 0
                  ((FoamCat₀.reduce P k Empty).map
                    (FoamCat.matrixAtZero _ _ (closedTensorSwap K L).f (i, j) (j, i))) = 0 :=
                (LinearMap.congr_fun
                  (FoamCat₀.compQL (emptyObj P k) ((closedTensor.tensor K L).X.X (i, j))
                    ((closedTensor.tensor L K).X.X (j, i)) (q₁ + q₂) 0).map_zero
                  ((FoamCat₀.reduce P k Empty).map
                    (FoamCat.matrixAtZero _ _ (closedTensorSwap K L).f (i, j) (j, i)))).trans
                  (LinearMap.zero_apply _)
              rw [h1, hL0, h2, smul_zero]
              exact reduce_hom_heq (by ring) 0 0 rfl
            · have hdi : K.deg i = h₁ := by
                have h := hf' () i hfi
                change K.deg i = 0 + h₁ at h
                omega
              have hdj : L.deg j = h₂ := by
                have h := hg' () j hgj
                change L.deg j = 0 + h₂ at h
                omega
              obtain ⟨fa, hfa⟩ := FoamCat₀.map_surjective (f () i)
              obtain ⟨gb, hgb⟩ := FoamCat₀.map_surjective (g () j)
              have hL1 : closedSplitQ K L q₁ q₂ f g () (i, j) =
                  (FoamCat₀.reduce P k Empty).map
                    (vacuumTensorIso.hom ≫ closedTensorQ q₁ q₂ fa gb) := by
                change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
                  closedTensor₀Q _ _ _ _ q₁ q₂ (f () i) (g () j) = _
                rw [← hfa, ← hgb, closedTensor₀Q_reduce, ← CategoryTheory.Functor.map_comp]
              have hR1 : closedSplitQ L K q₂ q₁ g f () (j, i) =
                  (FoamCat₀.reduce P k Empty).map
                    (vacuumTensorIso.hom ≫ closedTensorQ q₂ q₁ gb fa) := by
                change (FoamCat₀.reduce P k Empty).map vacuumTensorIso.hom ≫
                  closedTensor₀Q _ _ _ _ q₂ q₁ (g () j) (f () i) = _
                rw [← hfa, ← hgb, closedTensor₀Q_reduce, ← CategoryTheory.Functor.map_comp]
              rw [hL1, hR1, FoamCat₀.compQ_reduce, ← (FoamCat₀.reduce P k Empty).map_zsmul]
              exact reduce_hom_heq (by ring) _ _
                (closedSplitChain_swap_entry K L hdi hdj fa gb)
        · intro p _ hp
          have hne : ¬(p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)
          have hz : FoamCat.matrixAtZero _ _ (closedTensorSwap K L).f p (j, i) = 0 := by
            apply FoamCat.hom_ext
            change ((closedTensorSwap K L).f p (j, i)).val = 0
            simp [closedTensorSwap, hne]
          rw [hz, (FoamCat₀.reduce P k Empty).map_zero]
          exact (FoamCat₀.compQL _ _ _ (q₁ + q₂) 0 _).map_zero
        · simp
      · have hg0 : g = 0 := by
          have : q₂ - r₂ ≠ 0 := by omega
          simpa [FoamCat₀.homComplexQ, GComplex.qshift, Cx.homComplex₀, Cx.homBideg, this] using hg
        simp [hg0]
    · have hf0 : f = 0 := by
        have : q₁ - r₁ ≠ 0 := by omega
        simpa [FoamCat₀.homComplexQ, GComplex.qshift, Cx.homComplex₀, Cx.homBideg, this] using hf
      simp [hf0]
  exact LinearMap.congr_fun H (x ⊗ₜ[k] y)

end BinaryKunneth

section BinaryKunnethField

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [Field k] [Algebra k R] {P : Pigments R}

/-- **Binary link-homology Künneth equivalence** for closed foam complexes
(MWW Proposition 4.15, F l.203–207, 1287–1302). -/
def closedSplitKunneth (hT : Transcendental k P.teeVal) (K L : Cx (FoamCat P k Empty)) :
    (FoamCat.Reduced.homComplex Diagram.vacuum K).H ⊗[k]
      (FoamCat.Reduced.homComplex Diagram.vacuum L).H ≃ₗ[k]
        (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor K L)).H :=
  (closedSplitChain K L).splitKunneth (closedSplitChain_quasiIso hT K L)

/-- Exact `(h, q)` degree additivity of `closedSplitKunneth`. -/
theorem closedSplitKunneth_mem_Hdeg (hT : Transcendental k P.teeVal)
    (K L : Cx (FoamCat P k Empty)) {h₁ q₁ h₂ q₂ : ℤ}
    {x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H}
    {y : (FoamCat.Reduced.homComplex Diagram.vacuum L).H}
    (hx : x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum K).Hdeg h₁ q₁)
    (hy : y ∈ (FoamCat.Reduced.homComplex Diagram.vacuum L).Hdeg h₂ q₂) :
    closedSplitKunneth hT K L (x ⊗ₜ[k] y) ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor K L)).Hdeg
        (h₁ + h₂) (q₁ + q₂) :=
  (closedSplitChain K L).splitKunneth_mem_Hdeg (closedSplitChain_quasiIso hT K L) hx hy

/-- Homological degree additivity of `closedSplitKunneth` on `homologicalPiece`. -/
theorem closedSplitKunneth_mem_homologicalPiece (hT : Transcendental k P.teeVal)
    (K L : Cx (FoamCat P k Empty)) {h₁ h₂ : ℤ}
    {x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H}
    {y : (FoamCat.Reduced.homComplex Diagram.vacuum L).H}
    (hx : x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum K).homologicalPiece h₁)
    (hy : y ∈ (FoamCat.Reduced.homComplex Diagram.vacuum L).homologicalPiece h₂) :
    closedSplitKunneth hT K L (x ⊗ₜ[k] y) ∈
      (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor K L)).homologicalPiece
        (h₁ + h₂) := by
  let S := (FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor K L)).homologicalPiece
    (h₁ + h₂)
  refine (iSup_le fun q₁ _ ha => ?_ :
    (FoamCat.Reduced.homComplex Diagram.vacuum K).homologicalPiece h₁ ≤
      S.comap ((closedSplitKunneth hT K L).toLinearMap.comp
        ((TensorProduct.mk k _ _).flip y))) hx
  refine (iSup_le fun q₂ _ hb => ?_ :
    (FoamCat.Reduced.homComplex Diagram.vacuum L).homologicalPiece h₂ ≤
      S.comap ((closedSplitKunneth hT K L).toLinearMap.comp (TensorProduct.mk k _ _ _))) hy
  exact le_iSup
    ((FoamCat.Reduced.homComplex Diagram.vacuum (closedTensor.tensor K L)).Hdeg (h₁ + h₂))
    (q₁ + q₂) (closedSplitKunneth_mem_Hdeg hT K L ha hb)

/-- Naturality of `closedSplitKunneth` under quantum-shifted chain maps `mapFromShift`. -/
theorem closedSplitKunneth_naturalShift (hT : Transcendental k P.teeVal)
    {K K' L L' : Cx (FoamCat P k Empty)} (r₁ r₂ : ℤ)
    (φ : K ⟶ (FoamCat.shiftCx r₁).obj K') (ψ : L ⟶ (FoamCat.shiftCx r₂).obj L') :
    FoamCat.Reduced.mapFromShift Diagram.vacuum (r₁ + r₂) (closedTensorMapShift r₁ r₂ φ ψ) ∘ₗ
        (closedSplitKunneth hT K L).toLinearMap =
      (closedSplitKunneth hT K' L').toLinearMap ∘ₗ
        TensorProduct.map
          (FoamCat.Reduced.mapFromShift Diagram.vacuum r₁ φ)
          (FoamCat.Reduced.mapFromShift Diagram.vacuum r₂ ψ) := by
  refine TensorProduct.ext' fun x y => ?_
  obtain ⟨a, ha, rfl⟩ := (FoamCat.Reduced.homComplex Diagram.vacuum K).exists_cls x
  obtain ⟨b, hb, rfl⟩ := (FoamCat.Reduced.homComplex Diagram.vacuum L).exists_cls y
  change FoamCat.Reduced.mapFromShift Diagram.vacuum (r₁ + r₂) (closedTensorMapShift r₁ r₂ φ ψ)
      (closedSplitKunneth hT K L
        ((FoamCat.Reduced.homComplex Diagram.vacuum K).cls a ha ⊗ₜ[k]
          (FoamCat.Reduced.homComplex Diagram.vacuum L).cls b hb)) =
    closedSplitKunneth hT K' L'
      (FoamCat.Reduced.mapFromShift Diagram.vacuum r₁ φ
          ((FoamCat.Reduced.homComplex Diagram.vacuum K).cls a ha) ⊗ₜ[k]
        FoamCat.Reduced.mapFromShift Diagram.vacuum r₂ ψ
          ((FoamCat.Reduced.homComplex Diagram.vacuum L).cls b hb))
  rw [closedSplitKunneth, closedSplitKunneth,
    GComplex.Hom.splitKunneth_tmul, GComplex.Hom.splitKunneth_tmul,
    GComplex.Hom.mapH₂_cls, FoamCat.Reduced.mapFromShift, FoamCat.Reduced.mapFromShift,
    FoamCat.Reduced.mapFromShift, FoamCat.Reduced.shiftedChainClass,
    FoamCat.Reduced.shiftedChainClass, FoamCat.Reduced.shiftedChainClass,
    GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH₂_cls, GComplex.Hom.mapH₂_cls,
    GComplex.Hom.mapH₂_cls]
  exact GComplex.cls_congr _ _ _ (by
    change TensorProduct.lift (FoamCat.Reduced.homCompL _ _ _) (_ ⊗ₜ[k] _) =
      (closedSplitChain K' L').f
        (TensorProduct.lift (FoamCat.Reduced.homCompL _ _ _) (_ ⊗ₜ[k] _) ⊗ₜ[k]
          TensorProduct.lift (FoamCat.Reduced.homCompL _ _ _) (_ ⊗ₜ[k] _))
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact closedSplitChain_naturalShift r₁ r₂ φ ψ a b)

/-- Naturality of `closedSplitKunneth` under degree-zero chain maps `mapFrom`. -/
theorem closedSplitKunneth_natural (hT : Transcendental k P.teeVal)
    {K K' L L' : Cx (FoamCat P k Empty)} (φ : K ⟶ K') (ψ : L ⟶ L') :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensor.tensorMap φ ψ) ∘ₗ
        (closedSplitKunneth hT K L).toLinearMap =
      (closedSplitKunneth hT K' L').toLinearMap ∘ₗ
        TensorProduct.map
          (FoamCat.Reduced.mapFrom Diagram.vacuum φ)
          (FoamCat.Reduced.mapFrom Diagram.vacuum ψ) := by
  let φ0 : K ⟶ (FoamCat.shiftCx 0).obj K' :=
    { f := FoamCat.matrixAtZero K K' φ.f
      deg := fun i j h => φ.deg i j fun h0 => h
        (FoamCat.hom_ext (show (φ.f i j).val = 0 from congrArg Subtype.val h0))
      comm := by
        refine Mat_.hom_ext _ _ fun i j => FoamCat.hom_ext ?_
        have h := congrArg Subtype.val (congrFun₂ φ.comm i j)
        simp only [Mat_.comp_apply, foam_sum_val] at h
        change (∑ t, K.d i t ≫ FoamCat.matrixAtZero K K' φ.f t j).val =
          (∑ t, FoamCat.matrixAtZero K K' φ.f i t ≫ FoamCat.shiftMap 0 (K'.d t j)).val
        rw [foam_sum_val, foam_sum_val]
        exact Matrix.ext fun σ τ => congrFun₂ h σ τ }
  let ψ0 : L ⟶ (FoamCat.shiftCx 0).obj L' :=
    { f := FoamCat.matrixAtZero L L' ψ.f
      deg := fun i j h => ψ.deg i j fun h0 => h
        (FoamCat.hom_ext (show (ψ.f i j).val = 0 from congrArg Subtype.val h0))
      comm := by
        refine Mat_.hom_ext _ _ fun i j => FoamCat.hom_ext ?_
        have h := congrArg Subtype.val (congrFun₂ ψ.comm i j)
        simp only [Mat_.comp_apply, foam_sum_val] at h
        change (∑ t, L.d i t ≫ FoamCat.matrixAtZero L L' ψ.f t j).val =
          (∑ t, FoamCat.matrixAtZero L L' ψ.f i t ≫ FoamCat.shiftMap 0 (L'.d t j)).val
        rw [foam_sum_val, foam_sum_val]
        exact Matrix.ext fun σ τ => congrFun₂ h σ τ }
  have h1 : FoamCat.Reduced.mapFromShift Diagram.vacuum 0 φ0 =
      FoamCat.Reduced.mapFrom Diagram.vacuum φ := rfl
  have h2 : FoamCat.Reduced.mapFromShift Diagram.vacuum 0 ψ0 =
      FoamCat.Reduced.mapFrom Diagram.vacuum ψ := rfl
  have h3 : FoamCat.Reduced.mapFromShift Diagram.vacuum (0 + 0) (closedTensorMapShift 0 0 φ0 ψ0) =
      FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensor.tensorMap φ ψ) := by
    have hmat : (closedTensorMapShift 0 0 φ0 ψ0).f =
        FoamCat.matrixAtZero (closedTensor.tensor K L) (closedTensor.tensor K' L')
          (closedTensor.tensorMap φ ψ).f := by
      refine Mat_.hom_ext _ _ fun p q => FoamCat.hom_ext ?_
      change Web.tmul (φ.f p.1 q.1).val (ψ.f p.2 q.2).val =
        (closedTensor.map (φ.f p.1 q.1) (ψ.f p.2 q.2)).val
      exact (closedTensor_map_val (φ.f p.1 q.1) (ψ.f p.2 q.2)).symm
    change (FoamCat.Reduced.homComp _ _ _).mapH₂ (FoamCat.Reduced.shiftedChainClass 0 _) =
      (FoamCat.Reduced.homComp _ _ _).mapH₂ (FoamCat.Reduced.chainClass _)
    congr 1
    apply GComplex.cls_congr
    change (FoamCat.Reduced.reduceHom _ _).f
        (FoamCat.homIncl _ _ 0 (closedTensorMapShift 0 0 φ0 ψ0).f) =
      (FoamCat.Reduced.reduceHom _ _).f
        (FoamCat.homIncl _ _ 0 (FoamCat.matrixAtZero _ _ (closedTensor.tensorMap φ ψ).f))
    rw [hmat]
  simpa only [h1, h2, h3] using closedSplitKunneth_naturalShift hT 0 0 φ0 ψ0

/-- **Koszul swap sign** for `closedSplitKunneth` (F l.203–207, 1283): swapping two homogeneous
factors multiplies by `(-1)^{h₁ h₂}`. -/
theorem closedSplitKunneth_koszul (hT : Transcendental k P.teeVal)
    (K L : Cx (FoamCat P k Empty)) {h₁ q₁ h₂ q₂ : ℤ}
    {x : (FoamCat.Reduced.homComplex Diagram.vacuum K).H}
    {y : (FoamCat.Reduced.homComplex Diagram.vacuum L).H}
    (hx : x ∈ (FoamCat.Reduced.homComplex Diagram.vacuum K).Hdeg h₁ q₁)
    (hy : y ∈ (FoamCat.Reduced.homComplex Diagram.vacuum L).Hdeg h₂ q₂) :
    FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorSwap K L)
        (closedSplitKunneth hT K L (x ⊗ₜ[k] y)) =
      (Int.negOnePow (h₁ * h₂) : ℤ) • closedSplitKunneth hT L K (y ⊗ₜ[k] x) := by
  obtain ⟨a, ha, da, rfl⟩ := (FoamCat.Reduced.homComplex Diagram.vacuum K).exists_cls_of_mem_Hdeg hx
  obtain ⟨b, hb, db, rfl⟩ := (FoamCat.Reduced.homComplex Diagram.vacuum L).exists_cls_of_mem_Hdeg hy
  have hL :
      FoamCat.Reduced.mapFrom Diagram.vacuum (closedTensorSwap K L)
          (closedSplitKunneth hT K L
            ((FoamCat.Reduced.homComplex Diagram.vacuum K).cls a ha ⊗ₜ[k]
              (FoamCat.Reduced.homComplex Diagram.vacuum L).cls b hb)) =
        (closedSplitChain L K).mapH
          ((GComplex.koszulHom _ _).mapH
            (GComplex.kunnethMap _ _
              ((FoamCat.Reduced.homComplex Diagram.vacuum K).cls a ha ⊗ₜ[k]
                (FoamCat.Reduced.homComplex Diagram.vacuum L).cls b hb))) := by
    rw [closedSplitKunneth, GComplex.Hom.splitKunneth_tmul, GComplex.Hom.mapH₂_cls,
      FoamCat.Reduced.mapFrom, FoamCat.Reduced.chainClass, GComplex.Hom.mapH₂_cls,
      GComplex.kunnethMap_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
    exact GComplex.cls_congr _ _ _ (by
      change TensorProduct.lift (FoamCat.Reduced.homCompL _ _ _) (_ ⊗ₜ[k] _) = _
      rw [TensorProduct.lift.tmul]
      exact closedSplitChain_swap K L a b)
  rw [hL, GComplex.kunnethMap_koszul
    ((FoamCat.Reduced.homComplex Diagram.vacuum K).cls_mem_Hdeg ha da)
    ((FoamCat.Reduced.homComplex Diagram.vacuum L).cls_mem_Hdeg hb db), map_zsmul]
  rfl

end BinaryKunnethField

/-! ### Part 5: `n`-ary `PiTensorProduct` iteration -/

section NAryKunneth

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

/-- Iterated disjoint union of `n` closed foam complexes, with `n = 0` equal to `Diagram.vacuum`. -/
def disjointUnion : ∀ {n : ℕ}, (Fin n → Cx (FoamCat P k Empty)) → Cx (FoamCat P k Empty)
  | 0, _ => Diagram.vacuum
  | _ + 1, K => closedTensor.tensor (K 0) (disjointUnion (fun i => K i.succ))

/-- Iterated disjoint union of `n` chain maps between closed foam complexes. -/
def disjointUnionMap : ∀ {n : ℕ} {K L : Fin n → Cx (FoamCat P k Empty)},
    (∀ i, K i ⟶ L i) → (disjointUnion K ⟶ disjointUnion L)
  | 0, _, _, _ => 𝟙 Diagram.vacuum
  | _ + 1, _, _, φ => closedTensor.tensorMap (φ 0) (disjointUnionMap (fun i => φ i.succ))

/-- Forward multilinear map peeling off the `0`-th factor of a `PiTensorProduct`. -/
def piTensorFinSuccFwd {n : ℕ} (M : Fin (n + 1) → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] :
    MultilinearMap (RingHom.id k) M (M 0 ⊗[k] (⨂[k] i : Fin n, M i.succ)) where
  toFun f := f 0 ⊗ₜ[k] PiTensorProduct.tprod k (fun i => f i.succ)
  map_update_add' f i x y := by
    classical
    cases i using Fin.cases with
    | zero =>
      simp [Function.update_self, add_tmul]
    | succ j =>
      have hupd : ∀ z : M j.succ,
          (fun a : Fin n => Function.update f j.succ z a.succ) =
            Function.update (fun a : Fin n => f a.succ) j z := fun z =>
        funext fun a => by
          by_cases ha : a = j
          · subst ha; simp
          · simp [ha, (Fin.succ_injective _).ne ha]
      simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, hupd,
        MultilinearMap.map_update_add, tmul_add]
  map_update_smul' f i c x := by
    classical
    cases i using Fin.cases with
    | zero =>
      simp [Function.update_self, smul_tmul']
    | succ j =>
      have hupd : ∀ z : M j.succ,
          (fun a : Fin n => Function.update f j.succ z a.succ) =
            Function.update (fun a : Fin n => f a.succ) j z := fun z =>
        funext fun a => by
          by_cases ha : a = j
          · subst ha; simp
          · simp [ha, (Fin.succ_injective _).ne ha]
      simp only [Function.update_of_ne (Fin.succ_ne_zero j).symm, hupd,
        MultilinearMap.map_update_smul, tmul_smul]

/-- Inverse bilinear map re-inserting the `0`-th factor into a `PiTensorProduct`. -/
def piTensorFinSuccInv {n : ℕ} (M : Fin (n + 1) → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] :
    M 0 →ₗ[k] (⨂[k] i : Fin n, M i.succ) →ₗ[k] (⨂[k] i : Fin (n + 1), M i) where
  toFun x := PiTensorProduct.lift
    { toFun := fun g => PiTensorProduct.tprod k (Fin.cons x g)
      map_update_add' := fun g j y z => by
        classical
        have hupd : ∀ w : M j.succ,
            Fin.cons (α := M) x (Function.update g j w) =
              Function.update (Fin.cons x g) j.succ w := fun w => by
          funext i
          refine Fin.cases ?_ (fun a => ?_) i
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · by_cases ha : a = j
            · subst ha; simp
            · simp [ha, (Fin.succ_injective _).ne ha]
        rw [hupd, hupd, hupd, MultilinearMap.map_update_add]
      map_update_smul' := fun g j c y => by
        classical
        have hupd : ∀ w : M j.succ,
            Fin.cons (α := M) x (Function.update g j w) =
              Function.update (Fin.cons x g) j.succ w := fun w => by
          funext i
          refine Fin.cases ?_ (fun a => ?_) i
          · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
          · by_cases ha : a = j
            · subst ha; simp
            · simp [ha, (Fin.succ_injective _).ne ha]
        rw [hupd, hupd, MultilinearMap.map_update_smul] }
  map_add' x y := PiTensorProduct.ext (MultilinearMap.ext fun g => by
    classical
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
      LinearMap.add_apply, MultilinearMap.coe_mk]
    have hupd : ∀ w : M 0, Fin.cons (α := M) w g = Function.update (Fin.cons x g) 0 w := fun w => by
      funext i; refine Fin.cases (by simp) (fun a => by simp [Fin.succ_ne_zero]) i
    rw [hupd (x + y), MultilinearMap.map_update_add, ← hupd x, ← hupd y])
  map_smul' c x := PiTensorProduct.ext (MultilinearMap.ext fun g => by
    classical
    simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.lift.tprod,
      LinearMap.smul_apply, RingHom.id_apply, MultilinearMap.coe_mk]
    have hupd : ∀ w : M 0, Fin.cons (α := M) w g = Function.update (Fin.cons x g) 0 w := fun w => by
      funext i; refine Fin.cases (by simp) (fun a => by simp [Fin.succ_ne_zero]) i
    rw [hupd (c • x), MultilinearMap.map_update_smul, ← hupd x]
    rfl)

/-- Peel off the `0`-th factor of a `PiTensorProduct` over `Fin (n + 1)`. -/
def piTensorFinSucc {n : ℕ} (M : Fin (n + 1) → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] :
    (⨂[k] i : Fin (n + 1), M i) ≃ₗ[k] M 0 ⊗[k] (⨂[k] i : Fin n, M i.succ) :=
  LinearEquiv.ofLinearMap
    (PiTensorProduct.lift (piTensorFinSuccFwd M))
    (TensorProduct.lift (piTensorFinSuccInv M))
    (TensorProduct.ext' fun x t => by
      refine PiTensorProduct.induction_on t ?_ (fun a b ha hb => by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.tmul_add, map_add]
          at ha hb ⊢
        rw [ha, hb])
      intro r g
      simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.tmul_smul, map_smul,
        TensorProduct.lift.tmul, piTensorFinSuccInv, LinearMap.coe_mk, AddHom.coe_mk,
        PiTensorProduct.lift.tprod, piTensorFinSuccFwd, MultilinearMap.coe_mk,
        Fin.cons_zero, Fin.cons_succ])
    (PiTensorProduct.ext (MultilinearMap.ext fun f => by
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
        PiTensorProduct.lift.tprod, piTensorFinSuccFwd, MultilinearMap.coe_mk,
        TensorProduct.lift.tmul, piTensorFinSuccInv, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      funext i
      cases i using Fin.cases <;> rfl))

theorem piTensorFinSucc_tprod {n : ℕ} (M : Fin (n + 1) → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] (x : ∀ i, M i) :
    piTensorFinSucc M (PiTensorProduct.tprod k x) =
      x 0 ⊗ₜ[k] PiTensorProduct.tprod k (fun i : Fin n => x i.succ) :=
  PiTensorProduct.lift.tprod x

end NAryKunneth

section NAryKunnethField

variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [Field k] [Algebra k R] {P : Pigments R}

/-- The vacuum unit equivalence `k ≃ₗ[k] (homComplex vacuum vacuum).H` sending `1` to the
class of the identity of `Diagram.vacuum`. -/
def vacuumUnitEquiv (hT : Transcendental k P.teeVal) :
    k ≃ₗ[k] (FoamCat.Reduced.homComplex (P := P) (k := k) Diagram.vacuum Diagram.vacuum).H :=
  LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton k _ (FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum)))
    ⟨smul_left_injective k (vacuum_cls_ne_zero hT),
      fun ξ => (vacuum_cls_span hT ξ).imp fun _ h => h.symm⟩

@[simp] theorem vacuumUnitEquiv_one (hT : Transcendental k P.teeVal) :
    vacuumUnitEquiv (P := P) (k := k) hT 1 = FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum) := by
  change (1 : k) • FoamCat.Reduced.chainClass (𝟙 (Diagram.vacuum (P := P) (k := k))) = _
  exact one_smul k _

/-- **`n`-ary split Künneth equivalence** for finite closed foam complexes
(`ClosedDiskMovies.states`, MWW Proposition 4.15, F l.203–207, 1287–1302). -/
def closedSplitKunnethN (hT : Transcendental k P.teeVal) :
    ∀ {n : ℕ} (K : Fin n → Cx (FoamCat P k Empty)),
      (⨂[k] i, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H) ≃ₗ[k]
        (FoamCat.Reduced.homComplex Diagram.vacuum (disjointUnion K)).H
  | 0, _ => (PiTensorProduct.isEmptyEquiv (Fin 0)).trans (vacuumUnitEquiv hT)
  | _ + 1, K =>
    (piTensorFinSucc _).trans
      ((TensorProduct.congr (LinearEquiv.refl k _)
          (closedSplitKunnethN hT (fun i => K i.succ))).trans
        (closedSplitKunneth hT (K 0) (disjointUnion (fun i => K i.succ))))

/-- For `n = 0`, `closedSplitKunnethN` sends the empty pure tensor to the vacuum identity class
(`ClosedDiskMovies.empty_states`). -/
theorem closedSplitKunnethN_zero_tprod (hT : Transcendental k P.teeVal)
    (K : Fin 0 → Cx (FoamCat P k Empty))
    (x : ∀ i : Fin 0, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H) :
    closedSplitKunnethN hT K (PiTensorProduct.tprod k x) =
      FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum) := by
  simp only [closedSplitKunnethN, LinearEquiv.trans_apply,
    PiTensorProduct.isEmptyEquiv_apply_tprod]
  exact vacuumUnitEquiv_one hT

/-- Recursive formula for `closedSplitKunnethN` on a pure tensor of `n + 1` classes. -/
theorem closedSplitKunnethN_succ_tprod (hT : Transcendental k P.teeVal) {n : ℕ}
    (K : Fin (n + 1) → Cx (FoamCat P k Empty))
    (x : ∀ i, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H) :
    closedSplitKunnethN hT K (PiTensorProduct.tprod k x) =
      closedSplitKunneth hT (K 0) (disjointUnion (fun i => K i.succ))
        (x 0 ⊗ₜ[k]
          closedSplitKunnethN hT (fun i => K i.succ)
            (PiTensorProduct.tprod k (fun i => x i.succ))) := by
  simp only [closedSplitKunnethN, LinearEquiv.trans_apply, piTensorFinSucc_tprod,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  rfl

/-- `closedSplitKunnethN` sums both homological and quantum bidegrees across all `n` factors. -/
theorem closedSplitKunnethN_mem_Hdeg (hT : Transcendental k P.teeVal) :
    ∀ {n : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (h q : Fin n → ℤ)
      (x : ∀ i, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H),
      (∀ i, x i ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).Hdeg (h i) (q i)) →
      closedSplitKunnethN hT K (PiTensorProduct.tprod k x) ∈
        (FoamCat.Reduced.homComplex Diagram.vacuum (disjointUnion K)).Hdeg (∑ i, h i) (∑ i, q i)
  | 0, K, h, q, x, _ => by
    rw [closedSplitKunnethN_zero_tprod, Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty]
    exact (FoamCat.Reduced.homComplex Diagram.vacuum Diagram.vacuum).cls_mem_Hdeg _
      (FoamCat.Reduced.homId_deg Diagram.vacuum)
  | _ + 1, K, h, q, x, hx => by
    rw [closedSplitKunnethN_succ_tprod, Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact closedSplitKunneth_mem_Hdeg hT (K 0) (disjointUnion (fun i => K i.succ)) (hx 0)
      (closedSplitKunnethN_mem_Hdeg hT (fun i => K i.succ) (fun i => h i.succ)
        (fun i => q i.succ) (fun i => x i.succ) (fun i => hx i.succ))

/-- **Summed homological grading** (`KhovanovGluingInputs.states_grade`, F l.203–207):
`closedSplitKunnethN` sends a pure tensor of classes in homological degrees `h i` into
homological degree `∑ i, h i`. -/
theorem closedSplitKunnethN_mem_homologicalPiece (hT : Transcendental k P.teeVal) :
    ∀ {n : ℕ} (K : Fin n → Cx (FoamCat P k Empty)) (h : Fin n → ℤ)
      (x : ∀ i, (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).H),
      (∀ i, x i ∈ (FoamCat.Reduced.homComplex Diagram.vacuum (K i)).homologicalPiece (h i)) →
      closedSplitKunnethN hT K (PiTensorProduct.tprod k x) ∈
        (FoamCat.Reduced.homComplex Diagram.vacuum (disjointUnion K)).homologicalPiece (∑ i, h i)
  | 0, K, h, x, _ => by
    rw [closedSplitKunnethN_zero_tprod, Finset.univ_eq_empty, Finset.sum_empty]
    exact le_iSup ((FoamCat.Reduced.homComplex Diagram.vacuum Diagram.vacuum).Hdeg 0) 0
      ((FoamCat.Reduced.homComplex Diagram.vacuum Diagram.vacuum).cls_mem_Hdeg _
        (FoamCat.Reduced.homId_deg Diagram.vacuum))
  | _ + 1, K, h, x, hx => by
    rw [closedSplitKunnethN_succ_tprod, Fin.sum_univ_succ]
    exact closedSplitKunneth_mem_homologicalPiece hT (K 0) (disjointUnion (fun i => K i.succ))
      (hx 0) (closedSplitKunnethN_mem_homologicalPiece hT (fun i => K i.succ)
        (fun i => h i.succ) (fun i => x i.succ) (fun i => hx i.succ))

/-- Naturality of `closedSplitKunnethN` under `n`-tuples of degree-zero chain maps. -/
theorem closedSplitKunnethN_natural (hT : Transcendental k P.teeVal) :
    ∀ {n : ℕ} {K L : Fin n → Cx (FoamCat P k Empty)} (φ : ∀ i, K i ⟶ L i),
      FoamCat.Reduced.mapFrom Diagram.vacuum (disjointUnionMap φ) ∘ₗ
          (closedSplitKunnethN hT K).toLinearMap =
        (closedSplitKunnethN hT L).toLinearMap ∘ₗ
          PiTensorProduct.map (fun i => FoamCat.Reduced.mapFrom Diagram.vacuum (φ i))
  | 0, K, L, φ => by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, disjointUnionMap, PiTensorProduct.map_tprod,
      closedSplitKunnethN_zero_tprod]
    change FoamCat.Reduced.mapFrom (Diagram.vacuum (P := P) (k := k)) (𝟙 Diagram.vacuum)
        (FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum)) =
      FoamCat.Reduced.chainClass (𝟙 Diagram.vacuum)
    rw [FoamCat.Reduced.mapFrom_id, LinearMap.id_apply]
  | _ + 1, K, L, φ => by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    change FoamCat.Reduced.mapFrom Diagram.vacuum
        (closedTensor.tensorMap (φ 0) (disjointUnionMap (fun i => φ i.succ)))
        (closedSplitKunnethN hT K (PiTensorProduct.tprod k x)) =
      closedSplitKunnethN hT L
        (PiTensorProduct.map (fun i => FoamCat.Reduced.mapFrom Diagram.vacuum (φ i))
          (PiTensorProduct.tprod k x))
    rw [PiTensorProduct.map_tprod, closedSplitKunnethN_succ_tprod, closedSplitKunnethN_succ_tprod]
    have hbin := LinearMap.congr_fun
      (closedSplitKunneth_natural hT (φ 0) (disjointUnionMap (fun i => φ i.succ)))
      (x 0 ⊗ₜ[k] closedSplitKunnethN hT (fun i => K i.succ)
        (PiTensorProduct.tprod k (fun i => x i.succ)))
    have hih := LinearMap.congr_fun
      (closedSplitKunnethN_natural hT (fun i => φ i.succ))
      (PiTensorProduct.tprod k (fun i => x i.succ))
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul,
      PiTensorProduct.map_tprod] using hbin.trans (congrArg (closedSplitKunneth hT _ _)
        (congrArg (FoamCat.Reduced.mapFrom Diagram.vacuum (φ 0) (x 0) ⊗ₜ[k] ·) hih))

end NAryKunnethField

end ExoticS4.Gl2.Tangle
