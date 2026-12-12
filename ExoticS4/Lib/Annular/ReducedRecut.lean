module

public import ExoticS4.Lib.Annular.CyclicRecut
public import ExoticS4.Lib.Annular.PortPotential

/-!
# Reduced sewing at an annular cut

The planar operations for exchanging the two boundary sides of a cut descend
through the homogeneous foam specialization of F l.1196–1200. Their signed
port potential is transported by the same sewing functor (F l.1599–1613
and 1628–1637, X l.4406–4418).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Annular.CyclicRecut

open CategoryTheory Gl2.Tangle
open scoped Web

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R} {C C' A B : Type}

/-- Permute incoming ends and sew all except the retained ports. -/
abbrev sew (θ : Equiv.Perm C) (keep : C' ↪ C) :
    FoamCat P k C ⥤ FoamCat P k C' :=
  FoamCat.reglue θ ⋙ FoamCat.reindex keep

/-- Sewing preserves the homogeneous parameter relation on foam morphisms. -/
theorem teeRel_sew (θ : Equiv.Perm C) (keep : C' ↪ C)
    {X Y : FoamCat P k C} {f g : X ⟶ Y} (h : FoamCat.teeRel f g) :
    FoamCat.teeRel ((sew θ keep).map f) ((sew θ keep).map g) := by
  obtain ⟨N, hN, heq⟩ := mem_teeFoamSub.1 h
  refine mem_teeFoamSub.2
    ⟨((X.web.reglue θ).reindex keep).proj ⬝ N, (hN.reglue θ).reindex keep, ?_⟩
  change P.teeVal • (((X.web.reglue θ).reindex keep).proj ⬝ N) =
    (((X.web.reglue θ).reindex keep).proj ⬝ f.val) -
      (((X.web.reglue θ).reindex keep).proj ⬝ g.val)
  rw [← Matrix.mul_sub, ← heq, Matrix.mul_smul]

/-- Sewing the indicated cut in the homogeneous `T = 0` foam category. -/
def reducedSew (θ : Equiv.Perm C) (keep : C' ↪ C) : FoamCat₀ P k C ⥤ FoamCat₀ P k C' :=
  CategoryTheory.Quotient.lift FoamCat.teeRel
    (sew θ keep ⋙ FoamCat₀.reduce P k C') fun _ _ _ _ h =>
      CategoryTheory.Quotient.sound _ (teeRel_sew θ keep h)

/-- Sewing commutes with specialization on the actual foam representatives. -/
@[simp] theorem reducedSew_map_reduce (θ : Equiv.Perm C) (keep : C' ↪ C)
    {X Y : FoamCat P k C} (f : X ⟶ Y) :
    (reducedSew θ keep).map ((FoamCat₀.reduce P k C).map f) =
      (FoamCat₀.reduce P k C').map ((sew θ keep).map f) := rfl

/-- After specialization sewn ends of matching weight cancel from the signed
port potential, with the remaining weights transported by the cut pairing
(F l.1628–1637). -/
theorem reducedSew_portPotential [Fintype C] [Fintype C'] (θ : Equiv.Perm C) (keep : C' ↪ C)
    (X : FoamCat P k C) (outWeight inWeight : C → k)
    (matched : ∀ c, c ∉ Set.range keep → outWeight c = inWeight (θ c)) :
    (reducedSew θ keep).map
        ((FoamCat₀.reduce P k C).map (PlanarStack.portPotential X outWeight inWeight)) =
      (FoamCat₀.reduce P k C').map
        (PlanarStack.portPotential ((sew θ keep).obj X)
          (outWeight ∘ keep) (inWeight ∘ θ ∘ keep)) :=
  congrArg (FoamCat₀.reduce P k C').map
    (PlanarStack.sew_portPotential θ keep X outWeight inWeight matched)

/-- Close the remaining marked boundary side of a reduced stack. -/
abbrev reducedCloseSeam : FoamCat₀ P k (A ⊕ A) ⥤ FoamCat₀ P k Empty :=
  reducedSew (Equiv.sumComm A A) (SeamedWeb.closeEmbedding _)

/-- The two-step placement: first stack along one side, then close the other. -/
abbrev reducedPlacement (X : FoamCat₀ P k (A ⊕ B)) (Y : FoamCat₀ P k (B ⊕ A)) :
    FoamCat₀ P k Empty :=
  reducedCloseSeam.obj (PlanarStack.reducedObj X Y)

/-- The two-step placement on the actual reduced foam arrows. -/
def reducedPlacementMap {X X' : FoamCat₀ P k (A ⊕ B)} {Y Y' : FoamCat₀ P k (B ⊕ A)}
    (f : X ⟶ X') (g : Y ⟶ Y') : reducedPlacement X Y ⟶ reducedPlacement X' Y' :=
  reducedCloseSeam.map (PlanarStack.reducedMap f g)

/-- Stacking and then closing has the same object as simultaneous two-sided sewing. -/
theorem closeStack_eq (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ A)) :
    closeSeam.obj (PlanarStack.obj X Y) = obj X Y :=
  congrArg (fun W : Web Empty (X.E ⊕ Y.E) =>
    (⟨X.E ⊕ Y.E, W, X.shift + Y.shift⟩ : FoamCat P k Empty)) (closeWeb_stack X.web Y.web)

private theorem cylinder_val {D E : Type} [Fintype E] [DecidableEq E] {W V : Web D E}
    {n : ℤ} (h : (⟨E, W, n⟩ : FoamCat P k D) = ⟨E, V, n⟩) :
    (eqToHom h).val = W.proj := by
  cases h
  rfl

private theorem closeStack_natural {X X' : FoamCat P k (A ⊕ B)} {Y Y' : FoamCat P k (B ⊕ A)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    closeSeam.map (PlanarStack.map f g) ≫ eqToHom (closeStack_eq X' Y') =
      eqToHom (closeStack_eq X Y) ≫ map f g := by
  apply FoamCat.hom_ext
  simp only [FoamCat.comp_val, cylinder_val]
  change (closeSeam.map (PlanarStack.map f g)).val ⬝
      (closeWeb (PlanarStack.web X'.web Y'.web)).proj =
    (closeWeb (PlanarStack.web X.web Y.web)).proj ⬝ (map f g).val
  rw [funext₂ (closeSeam_map_stack f g)]
  simp only [closeWeb_stack]
  exact (map f g).property.supported.mul_proj.trans (map f g).property.supported.proj_mul.symm

/-- Closing both marked boundary sides at once gives the comparison object for the
reduced two-step placement. -/
def reducedPlacementIso (X : FoamCat₀ P k (A ⊕ B)) (Y : FoamCat₀ P k (B ⊕ A)) :
    reducedPlacement X Y ≅ (FoamCat₀.reduce P k Empty).obj (obj X.as Y.as) :=
  (FoamCat₀.reduce P k Empty).mapIso (eqToIso (closeStack_eq X.as Y.as))

/-- The comparison to simultaneous closure commutes with reduced placement
of both actual foam representatives. -/
theorem reducedPlacementIso_map {X X' : FoamCat P k (A ⊕ B)}
    {Y Y' : FoamCat P k (B ⊕ A)} (f : X ⟶ X') (g : Y ⟶ Y') :
    reducedPlacementMap ((FoamCat₀.reduce P k _).map f) ((FoamCat₀.reduce P k _).map g) ≫
        (reducedPlacementIso ((FoamCat₀.reduce P k _).obj X')
          ((FoamCat₀.reduce P k _).obj Y')).hom =
      (reducedPlacementIso ((FoamCat₀.reduce P k _).obj X)
        ((FoamCat₀.reduce P k _).obj Y)).hom ≫ (FoamCat₀.reduce P k Empty).map (map f g) := by
  simpa only [reducedPlacementMap, PlanarStack.reducedMap_reduce, reducedSew_map_reduce,
    reducedPlacementIso, Functor.mapIso_hom, eqToIso.hom, ← Functor.map_comp] using
    congrArg (FoamCat₀.reduce P k Empty).map (closeStack_natural f g)

/-- Moving the cut to the opposite boundary side is a reduced placement isomorphism. -/
def reducedRotate (X : FoamCat₀ P k (A ⊕ B)) (Y : FoamCat₀ P k (B ⊕ A)) :
    reducedPlacement X Y ≅ reducedPlacement Y X :=
  reducedPlacementIso X Y ≪≫ (FoamCat₀.reduce P k Empty).mapIso (rotate X.as Y.as) ≪≫
    (reducedPlacementIso Y X).symm

/-- The opposite-side recut intertwines placement on both reduced foam Homs
(X l.1757–1760, F l.1196–1200 and 262–266). -/
theorem reducedRotate_natural {X X' : FoamCat₀ P k (A ⊕ B)} {Y Y' : FoamCat₀ P k (B ⊕ A)}
    (f : X ⟶ X') (g : Y ⟶ Y') :
    (reducedRotate X Y).hom ≫ reducedPlacementMap g f =
      reducedPlacementMap f g ≫ (reducedRotate X' Y').hom := by
  obtain ⟨f, rfl⟩ := FoamCat₀.map_surjective (X := X.as) (Y := X'.as) f
  obtain ⟨g, rfl⟩ := FoamCat₀.map_surjective (X := Y.as) (Y := Y'.as) g
  apply (cancel_mono (reducedPlacementIso Y' X').hom).mp
  simp only [reducedRotate, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, Functor.mapIso_hom]
  erw [reducedPlacementIso_map g f, Iso.inv_hom_id_assoc]
  conv_rhs =>
    erw [← Category.assoc, reducedPlacementIso_map f g, Category.assoc]
  simp only [← Functor.map_comp, rotate_natural]
  rfl

/-- Recuts in opposite directions are inverse on the reduced placement. -/
theorem reducedRotate_hom_reverse (X : FoamCat₀ P k (A ⊕ B)) (Y : FoamCat₀ P k (B ⊕ A)) :
    (reducedRotate Y X).hom = (reducedRotate X Y).inv := by
  simp only [reducedRotate, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, rotate_hom_reverse, Category.assoc]

end ExoticS4.Annular.CyclicRecut
