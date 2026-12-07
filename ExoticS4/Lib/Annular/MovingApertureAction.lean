module

public import ExoticS4.Lib.Annular.ExteriorChartHomotopies
public import ExoticS4.Lib.Annular.MovingApertureFamilies

/-!
# Transport of the cubical operators on exterior family chains

F 354–368. A change of the moving cover acts on parameter simplices.
The signed disk operators and their higher homotopies act in the foam
direction. The cubical boundary equation below holds as an equality
of maps on the whole singular chain complex in every cubical dimension.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.MeridionalCut.MovingCover

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory ExteriorChart

variable {k P W : Type} [CommRing k] [TopologicalSpace P] [CompactSpace P] [T2Space P]
  [TopologicalSpace W] [T2Space W] (T : ThomModel) (E E' : MovingCover P W)
  {A B : GComplex k}

/-- On the full graded coefficient module, each linear operator gives a
singular chain map. Its internal degree belongs to the foam grading
(F 354–368, 1346–1354). -/
abbrev coefficientFunctor (X : SSet.{0}) :=
  SSet.chainComplexFunctor (ModuleCat.{0} k) ⋙ (evaluation _ _).obj X

/-- Act in the foam direction while recutting in the singular direction
(F 354–368). Applied to a zero-cell, the homogeneous pieces are the
coefficient maps of the moving chart action. -/
def onChains (v : A.V →ₗ[k] B.V) :
    (coefficientFunctor (k := k) (patchFamilies T E.track)).obj (ModuleCat.of k A.V) ⟶
      (coefficientFunctor (k := k) (patchFamilies T E'.track)).obj (ModuleCat.of k B.V) :=
  SSet.chainComplexMap (E.chartIso T E').hom _ ≫
    (coefficientFunctor (k := k) (patchFamilies T E'.track)).map (ModuleCat.ofHom v)

variable {T E E'}

/-- The signed boundary and the term on the input foam differential
transport simultaneously through the change of moving chart (F 354–368).
Every term is already a map of singular complexes, so also respects all
parameter boundaries, including sweeps of colliding configurations. -/
theorem onChains_stokes {n : ℕ} (t : Cell A B n) :
    onChains (A := A) (B := B) T E E' t.op ≫
      (coefficientFunctor (k := k) (patchFamilies T E'.track)).map (ModuleCat.ofHom B.d) =
    onChains (A := A) (B := B) T E E' t.boundary +
      ((-1 : ℤ) ^ n) • ((coefficientFunctor (k := k) (patchFamilies T E.track)).map
        (ModuleCat.ofHom A.d) ≫ onChains (A := A) (B := B) T E E' t.op) := by
  let F := SSet.chainComplexFunctor (ModuleCat.{0} k)
  let u := (E.chartIso T E').hom
  let X := patchFamilies T E.track
  let Y := patchFamilies T E'.track
  have square : (coefficientFunctor X).map (ModuleCat.ofHom A.d) ≫
      SSet.chainComplexMap u _ = SSet.chainComplexMap u _ ≫
      (coefficientFunctor Y).map (ModuleCat.ofHom A.d) :=
    ((F.map (ModuleCat.ofHom A.d)).naturality u).symm
  have face : ModuleCat.ofHom t.op ≫ ModuleCat.ofHom B.d = ModuleCat.ofHom t.boundary +
      ((-1 : ℤ) ^ n) • (ModuleCat.ofHom A.d ≫ ModuleCat.ofHom t.op) :=
    ModuleCat.hom_ext (LinearMap.ext t.stokes)
  change (_ ≫ (coefficientFunctor Y).map _) ≫ _ =
    _ ≫ (coefficientFunctor Y).map _ + _ •
      ((coefficientFunctor X).map _ ≫ SSet.chainComplexMap u _ ≫ (coefficientFunctor Y).map _)
  rw [← Category.assoc ((coefficientFunctor X).map _) _ _, square, Category.assoc, Category.assoc,
    ← Functor.map_comp, face, Functor.map_add, Functor.map_zsmul, Preadditive.comp_add,
    Preadditive.comp_zsmul, Functor.map_comp]

end ExoticS4.Annular.MeridionalCut.MovingCover
