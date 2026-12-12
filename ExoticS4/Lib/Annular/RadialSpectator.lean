module

public import ExoticS4.Lib.Annular.RadialGradedMate

/-!
# Spectator cuts in the marked radial collar

Keep the added radial foot and close any selection of the other boundary labels.
We compare sewing before and after the normalized bend on actual generated
foam arrows (F l.1355–1371, 1444–1453, 1520–1528, 1543–1545).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Annular.RadialClosure

open CategoryTheory Gl2 Gl2.Tangle
open scoped Web

variable {A B C R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R}

/-- The actual inclusion for a spectator cut. The extra marked foot stays on
the same branch in both presentations (F l.1444–1453, 1536–1538). -/
abbrev keepFoot (e : A ↪ B) : A ⊕ Unit ↪ B ⊕ Unit := e.sumMap (Function.Embedding.refl Unit)

variable (e : A ↪ B)

/-- Closing spectators before or after placing the marked strand has the same
successor permutation and the same retained boundary cuts (F l.1444–1446). -/
theorem reindex_place_web (X : FoamCat P k B) :
    ((place.obj X).web.reindex (keepFoot e)) = (place.obj ((FoamCat.reindex e).obj X)).web :=
  Web.ext rfl (Function.Embedding.ext fun c => by cases c <;> rfl)

/-- Closing the marked foot and the specified spectator cuts in either order
gives the same shifted foam object (F l.1444–1446, 1522–1523). -/
theorem reindex_close_obj (Y : FoamCat P k (B ⊕ Unit)) :
    (FoamCat.reindex e).obj (close.obj Y) = close.obj ((FoamCat.reindex (keepFoot e)).obj Y) :=
  rfl

/-- Close the spectator cuts on a foam from a placed strand, using the common
source web and the retained foot on its target (F l.1448–1453). -/
def sewPlaced {X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)} (f : place.obj X ⟶ Y) :
    place.obj ((FoamCat.reindex e).obj X) ⟶ (FoamCat.reindex (keepFoot e)).obj Y :=
  FoamCat.homMk ((FoamCat.reindex (keepFoot e)).map f).val
    (reindex_place_web e X ▸ ((FoamCat.reindex (keepFoot e)).map f).property)

private theorem reindex_entry {X Y : FoamCat P k B} (f : X ⟶ Y)
    (σ : X.E → Bool) (τ : Y.E → Bool) :
    ((FoamCat.reindex e).map f).val σ τ = Web.chi ((X.web.reindex e).Adm σ) * f.val σ τ :=
  Matrix.diagonal_mul _ _ _ _

/-- Sewing at the free leg projects onto spectator-admissible states. The new
foot colour stays free (F l.1448–1453). -/
theorem sewPlaced_entry {X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)} (f : place.obj X ⟶ Y)
    (σ : X.E ⊕ Unit → Bool) (τ : Y.E → Bool) :
    (sewPlaced e f).val σ τ = Web.chi ((X.web.reindex e).Adm (σ ∘ Sum.inl)) * f.val σ τ :=
  (reindex_entry (keepFoot e) f σ τ).trans (congrArg (· * f.val σ τ)
    (Web.chi_congr ((reindex_place_web e X) ▸ place_adm ((FoamCat.reindex e).obj X) σ)))

/-- The square comparing a marked bend with a spectator sewing commutes on
every foam. Shifts of the target allow arbitrary homogeneous quantum degrees
(F l.1355–1371, 1520–1528 and 1543–1545). -/
theorem sew_mate {X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)} (f : place.obj X ⟶ Y) :
    homEquiv _ _ (sewPlaced e f) = (FoamCat.reindex e).map (homEquiv X Y f) :=
  FoamCat.hom_ext (Matrix.ext fun σ τ => by
    change (cup _ ≫ close.map (sewPlaced e f)).val σ τ = _
    rw [mate_entry, sewPlaced_entry, reindex_entry]
    change _ = _ * (cup X ≫ close.map f).val σ τ
    rw [mate_entry]
    exact mul_left_comm _ _ _)

/-- The inverse square retains the same marked closing saddle, even when the
foam meets the spectator cuts (F l.1520–1528, 1534–1545). -/
theorem sew_unmate {X : FoamCat P k B} {Y : FoamCat P k (B ⊕ Unit)} (g : X ⟶ close.obj Y) :
    sewPlaced e ((homEquiv X Y).symm g) =
      (homEquiv _ ((FoamCat.reindex (keepFoot e)).obj Y)).symm ((FoamCat.reindex e).map g) :=
  (homEquiv _ _).injective ((sew_mate e _).trans
    ((congrArg (FoamCat.reindex e).map ((homEquiv X Y).apply_symm_apply g)).trans
      ((homEquiv ((FoamCat.reindex e).obj X)
        ((FoamCat.reindex (keepFoot e)).obj Y)).apply_symm_apply
        ((FoamCat.reindex e).map g)).symm))

/-- The sewn birth is the marked undotted birth on the sewn spectator. This
compares the actual cylinder matrices for both placements (F l.1448–1453,
1522–1524). -/
theorem sew_cup (X : FoamCat P k B) :
    ((FoamCat.reindex e).map (cup X)).val = (cup ((FoamCat.reindex e).obj X)).val :=
  Matrix.ext fun σ τ => by
    rw [reindex_entry, cup_entry, cup_entry, ← mul_assoc, Web.chi_mul_chi]
    exact congrArg (· * _) (Web.chi_congr
      ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (Web.reindex_adm e).1 h.1 |>.1, h.2⟩⟩)

private theorem unmate_identity (Y : FoamCat P k (B ⊕ Unit)) :
    (homEquiv (close.obj Y) Y).symm (𝟙 (close.obj Y)) = cap Y :=
  (congrArg (· ≫ cap Y) (place.map_id (close.obj Y))).trans (Category.id_comp _)

/-- Closing spectators carries the marked saddle and its subdivision cylinder
to the counit of the new presentation (F l.1448–1453, 1522–1528). -/
theorem sew_cap (Y : FoamCat P k (B ⊕ Unit)) :
    sewPlaced e (cap Y) = cap ((FoamCat.reindex (keepFoot e)).obj Y) :=
  let Z := (FoamCat.reindex (keepFoot e)).obj Y
  (congrArg (sewPlaced e) (unmate_identity Y).symm).trans
    ((sew_unmate e (Y := Y) (𝟙 (close.obj Y))).trans
      ((congrArg (homEquiv (close.obj Z) Z).symm ((FoamCat.reindex e).map_id (close.obj Y))).trans
        (unmate_identity Z)))

/-- A subdivision of spectator sewings projects to the state space of the
composite cut. All entries, including dots and shifts, survive according to
this same final projector (F l.1355–1371, 1439–1453). -/
theorem sew_refinement (d : C ↪ A) {X Y : FoamCat P k B} (f : X ⟶ Y) :
    (FoamCat.reindex d).map ((FoamCat.reindex e).map f) =
      (FoamCat.reindex (d.trans e)).map f :=
  FoamCat.hom_ext ((Matrix.mul_assoc _ _ _).symm.trans
    (congrArg (· ⬝ f.val) (Web.reindex_proj_mul_proj (X.web.reindex e) d)))

variable (K : Cx (FoamCat P k B)) (L : Cx (FoamCat P k (B ⊕ Unit)))

/-- Each matrix entry of the Hom comparison evaluates to the marked foam
mate, without a cocycle condition on the input (F l.812–826, 1539–1545). -/
theorem matrixMate_entry (f : ((Cx.map place).obj K).X ⟶ L.X) (i : K.X.ι) (j : L.X.ι) :
    ((matrixMate K L).hom.f f) i j = homEquiv _ _ (f i j) :=
  normalizedAdjunction₀_mate_entry (fun _ : Unit => K) (fun _ : Unit => L)
    (.input ()) (.input ()) f i j

/-- Sewing at the free end commutes with the unit comparison of the entire
finite-complex Hom. Taking `L` to be a quantum-shifted target checks each
quantum summand; the matrix can have arbitrary homological degrees
(F l.812–826, 1448–1453, 1543–1545). -/
theorem sew_matrixMate (f : ((Cx.map place).obj K).X ⟶ L.X) :
    (matrixMate ((Cx.map (FoamCat.reindex e)).obj K)
        ((Cx.map (FoamCat.reindex (keepFoot e))).obj L)).hom.f
        (fun i j => sewPlaced e (f i j)) =
      (FoamCat.reindex e).mapMat_.map ((matrixMate K L).hom.f f) :=
  funext fun i => funext fun j => (matrixMate_entry _ _ _ i j).trans
    ((sew_mate e (f i j)).trans
      (congrArg (FoamCat.reindex e).map (matrixMate_entry K L f i j).symm))

end ExoticS4.Annular.RadialClosure
