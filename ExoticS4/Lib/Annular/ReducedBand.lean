module

public import ExoticS4.Lib.Annular.CutCoherence
public import ExoticS4.Lib.Gl2.Tangle.Fibre

/-!
# Reduced foam band actions

The band actions in the cut description (X l.1752–1759, 3982–3993, 4030–4062)
stack the actual planar foams at a common boundary. They descend through the
homogeneous \(T=0\) relation of F l.1196–1200 in both variables. This gives the
signed stacking operation on finite complexes of reduced foams.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Annular.PlanarStack

open CategoryTheory Gl2.Tangle
open scoped Web

variable {A B D : Type} {R : Type} [CommRing R] {P : Gl2.Pigments R}
  {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Changing the left representative by a degree-four parameter multiple
changes the stack by a parameter multiple of the same homogeneous degree. -/
theorem teeRel_map_left {X X' : FoamCat P k (A ⊕ B)}
    {Y Y' : FoamCat P k (B ⊕ D)} {f f' : X ⟶ X'} (hf : FoamCat.teeRel f f') (g : Y ⟶ Y') :
    FoamCat.teeRel (map f g) (map f' g) := by
  obtain ⟨N, hN, heq⟩ := mem_teeFoamSub.1 hf
  refine mem_teeFoamSub.2 ⟨(web X.web Y.web).proj ⬝ Web.tmul N g.val,
    (((hN.tmul g.property).reglue seam).reindex exterior).of_eq (by
      change X'.shift - X.shift - 4 + (Y'.shift - Y.shift) =
        X'.shift + Y'.shift - (X.shift + Y.shift) - 4
      ring), ?_⟩
  ext σ τ
  simp only [Matrix.smul_apply, smul_eq_mul, Web.proj, Matrix.diagonal_mul, Web.tmul_apply,
    Matrix.sub_apply, map_val_apply]
  have h := congrFun₂ heq (σ ∘ Sum.inl) (τ ∘ Sum.inl)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at h
  linear_combination (Web.chi ((web X.web Y.web).Adm σ) * g.val (σ ∘ Sum.inr) (τ ∘ Sum.inr)) *
    h

/-- The degree-four parameter relation also survives stacking on the right. -/
theorem teeRel_map_right {X X' : FoamCat P k (A ⊕ B)}
    {Y Y' : FoamCat P k (B ⊕ D)} (f : X ⟶ X') {g g' : Y ⟶ Y'} (hg : FoamCat.teeRel g g') :
    FoamCat.teeRel (map f g) (map f g') := by
  obtain ⟨N, hN, heq⟩ := mem_teeFoamSub.1 hg
  refine mem_teeFoamSub.2 ⟨(web X.web Y.web).proj ⬝ Web.tmul f.val N,
    (((f.property.tmul hN).reglue seam).reindex exterior).of_eq (by
      change X'.shift - X.shift + (Y'.shift - Y.shift - 4) =
        X'.shift + Y'.shift - (X.shift + Y.shift) - 4
      ring), ?_⟩
  ext σ τ
  simp only [Matrix.smul_apply, smul_eq_mul, Web.proj, Matrix.diagonal_mul, Web.tmul_apply,
    Matrix.sub_apply, map_val_apply]
  have h := congrFun₂ heq (σ ∘ Sum.inr) (τ ∘ Sum.inr)
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at h
  linear_combination (Web.chi ((web X.web Y.web).Adm σ) * f.val (σ ∘ Sum.inl) (τ ∘ Sum.inl)) *
    h

/-- The reduced stacked object has the same underlying planar presentation (F l.1196–1200). -/
abbrev reducedObj (X : FoamCat₀ P k (A ⊕ B)) (Y : FoamCat₀ P k (B ⊕ D)) :
    FoamCat₀ P k (A ⊕ D) := (FoamCat₀.reduce P k _).obj (obj X.as Y.as)

/-- Stack reduced foam arrows using the actual gluing at the shared cut
(X l.1752–1759 and 4030–4062). -/
def reducedMap {X X' : FoamCat₀ P k (A ⊕ B)} {Y Y' : FoamCat₀ P k (B ⊕ D)}
    (f : X ⟶ X') (g : Y ⟶ Y') : reducedObj X Y ⟶ reducedObj X' Y' :=
  Quot.liftOn f
    (fun a => Quot.liftOn g (fun b => (FoamCat₀.reduce P k _).map (map a b))
      (fun _ _ h => CategoryTheory.Quotient.sound _
        (teeRel_map_right a ((HomRel.compClosure_iff_self _ _ _).1 h))))
    (by
      intro _ _ h
      induction g using Quot.ind
      exact CategoryTheory.Quotient.sound _
        (teeRel_map_left ((HomRel.compClosure_iff_self _ _ _).1 h) _))

/-- Stacking commutes with reduction on both cut components (F l.1196–1200). -/
@[simp] theorem reducedMap_reduce {X X' : FoamCat P k (A ⊕ B)} {Y Y' : FoamCat P k (B ⊕ D)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    reducedMap ((FoamCat₀.reduce P k _).map f) ((FoamCat₀.reduce P k _).map g) =
      (FoamCat₀.reduce P k _).map (map f g) := rfl

/-- The reduced band action is biadditive and preserves foam composition
(X l.1752–1759, 4030–4062). -/
def reducedPairing (P : Gl2.Pigments R) (k A B D : Type) [CommRing k] [Algebra k R] :
    Pairing (FoamCat₀ P k (A ⊕ B)) (FoamCat₀ P k (B ⊕ D)) (FoamCat₀ P k (A ⊕ D)) where
  obj := reducedObj
  map := reducedMap
  map_id X Y := by
    change (FoamCat₀.reduce P k _).map (map (𝟙 X.as) (𝟙 Y.as)) = _
    rw [map_id]
    exact (FoamCat₀.reduce P k _).map_id _
  map_comp {X X' X'' Y Y' Y''} f f' g g' := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f
    obtain ⟨f', rfl⟩ := FoamCat₀.map_surjective (X := X'.as) (Y := X''.as) f'
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := Y.as) (Y := Y'.as) g
    obtain ⟨g', rfl⟩ := FoamCat₀.map_surjective (X := Y'.as) (Y := Y''.as) g'
    simp only [← Functor.map_comp, reducedMap_reduce, map_comp]
  map_add_left {X X' Y Y'} f f' g := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f
    obtain ⟨f', rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f'
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := Y.as) (Y := Y'.as) g
    rw [← (FoamCat₀.reduce P k _).map_add (f := f) (g := f'), reducedMap_reduce, reducedMap_reduce,
      reducedMap_reduce, ← (FoamCat₀.reduce P k _).map_add]
    exact congrArg (FoamCat₀.reduce P k _).map (pairing.map_add_left f f' g)
  map_add_right {X X' Y Y'} f g g' := by
    obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f
    obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := Y.as) (Y := Y'.as) g
    obtain ⟨g', rfl⟩ := FoamCat₀.map_surjective (X := Y.as) (Y := Y'.as) g'
    rw [← (FoamCat₀.reduce P k _).map_add (f := g) (g := g'), reducedMap_reduce, reducedMap_reduce,
      reducedMap_reduce, ← (FoamCat₀.reduce P k _).map_add]
    exact congrArg (FoamCat₀.reduce P k _).map (pairing.map_add_right f g g')

/-- The left reduced band action is linear over the coefficient ring
(F l.1196–1200 and X l.4030–4062). -/
theorem reducedMap_smul_left {X X' : FoamCat₀ P k (A ⊕ B)} {Y Y' : FoamCat₀ P k (B ⊕ D)}
    (r : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    reducedMap (r • f) g = r • reducedMap f g := by
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f
  obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := Y.as) (Y := Y'.as) g
  simp only [← Functor.map_smul, reducedMap_reduce]
  apply congrArg (FoamCat₀.reduce P k _).map
  apply FoamCat.hom_ext
  ext σ τ
  simp only [map_val_apply, FoamCat.smul_val, Matrix.smul_apply, Algebra.smul_def]
  ring

/-- The right reduced band action is linear over the coefficient ring
(F l.1196–1200 and X l.4030–4062). -/
theorem reducedMap_smul_right {X X' : FoamCat₀ P k (A ⊕ B)} {Y Y' : FoamCat₀ P k (B ⊕ D)}
    (r : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    reducedMap f (r • g) = r • reducedMap f g := by
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f
  obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := Y.as) (Y := Y'.as) g
  simp only [← Functor.map_smul, reducedMap_reduce]
  apply congrArg (FoamCat₀.reduce P k _).map
  apply FoamCat.hom_ext
  ext σ τ
  simp only [map_val_apply, FoamCat.smul_val, Matrix.smul_apply, Algebra.smul_def]
  ring

variable {F : Type}

/-- The associativity comparison is the reduction of the degree-zero relabelling foam
(X l.1757–1759). -/
def reducedAssocIso (X : FoamCat₀ P k (A ⊕ B)) (Y : FoamCat₀ P k (B ⊕ D))
    (Z : FoamCat₀ P k (D ⊕ F)) :
    reducedObj (reducedObj X Y) Z ≅ reducedObj X (reducedObj Y Z) :=
  (FoamCat₀.reduce P k _).mapIso (objAssocIso X.as Y.as Z.as)

/-- Reassociation commutes with both cut actions on reduced foams (X l.1757–1759). -/
theorem reducedAssocIso_natural {X X' : FoamCat₀ P k (A ⊕ B)}
    {Y Y' : FoamCat₀ P k (B ⊕ D)} {Z Z' : FoamCat₀ P k (D ⊕ F)}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (reducedAssocIso X Y Z).hom ≫ reducedMap f (reducedMap g h) =
      reducedMap (reducedMap f g) h ≫ (reducedAssocIso X' Y' Z').hom := by
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f
  obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := Y.as) (Y := Y'.as) g
  obtain ⟨h, rfl⟩ := FoamCat₀.map_surjective (X := Z.as) (Y := Z'.as) h
  simpa only [reducedMap_reduce, reducedAssocIso, Functor.mapIso_hom, ← Functor.map_comp]
    using congrArg (FoamCat₀.reduce P k _).map (objAssocIso_natural f g h)

end ExoticS4.Annular.PlanarStack
