module

public import ExoticS4.Lib.Annular.MeridionalLiftChains
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero

/-!
# Two cut directions in a product corner

Use the two collar parameters as the coordinates of a square. Restrict a
single Thom lift to each slice, including its collapse and entire path.
Routes with the same ends give homotopic parametrizations relative to those ends.
This is the product-ribbon case of F 817–836. The signed maps of the disk
coefficients in the two directions are separate data (F 354–355, 1539–1545).
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.LiftedBandCorner

open CategoryTheory AlgebraicTopology
open scoped unitInterval ExoticS4.FramedLift Simplicial

variable {W : Type} [TopologicalSpace W] {T : ThomModel} {S : SurfaceData W}

/-- Evaluate a product surface in both band parameters, retaining the given lift even
when its collapse or trivialization varies across the square (F 817–824). -/
def slices (L : FramedLift T (S.pullback (Prod.snd : (I × I) × W → W))) :
    C(I × I, FramedLift T S) where
  toFun u := L.pullback (ContinuousMap.coev W (I × I) u)
  continuous_toFun := continuous_induced_rng.mpr <|
    L.collapse.curry.continuous.prodMk
      (L.path.toContinuousMap.comp
        (⟨fun z : (I × I) × (I × W) => (z.2.1, z.1, z.2.2),
          continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)⟩)).curry.continuous

/-- Every value of the interpolating cylinder realizes the original Thom path
with its original parameter (F 820–824). -/
theorem slices_path (L : FramedLift T (S.pullback (Prod.snd : (I × I) × W → W)))
    (u : I × I) (s : I) (w : W) : (slices L u).path (s, w) = L.path (s, u, w) := rfl

variable {a b c : I × I}

/-- Pointwise interpolation of two routes around the corner fixes both ends.
The normal coordinates on the product sheet stay fixed (F 817–825). -/
def slide (p q : Path a b) : p.Homotopy q where
  toFun z := (Set.Icc.convexComb (p z.2).1 (q z.2).1 z.1,
    Set.Icc.convexComb (p z.2).2 (q z.2).2 z.1)
  continuous_toFun := Set.Icc.continuous_convexComb_prod.comp
    (((p.continuous.comp continuous_snd).fst).prodMk
      (((q.continuous.comp continuous_snd).fst).prodMk continuous_fst)) |>.prodMk
        (Set.Icc.continuous_convexComb_prod.comp
          (((p.continuous.comp continuous_snd).snd).prodMk
            (((q.continuous.comp continuous_snd).snd).prodMk continuous_fst)))
  map_zero_left _ := by simp
  map_one_left _ := by simp
  prop' _ t ht := by rcases ht with rfl | rfl <;> simp

private theorem slide_apply (p q : Path a b) (z : I × I) :
    slide p q z = (Set.Icc.convexComb (p z.2).1 (q z.2).1 z.1,
      Set.Icc.convexComb (p z.2).2 (q z.2).2 z.1) := rfl

/-- The two boundary routes from the incoming to the outgoing corner. They
use opposite orders of the same two marked product directions (F 817–824). -/
def boundaryRoute (verticalFirst : Bool) : Path ((0, 0) : I × I) (1, 1) :=
  if verticalFirst then ((Path.refl 0).prod Path.id).trans (Path.id.prod (.refl 1))
  else (Path.id.prod (.refl 0)).trans ((Path.refl 1).prod Path.id)

/-- Subdivision does not change the chosen interpolation: for any two successive
mixed routes it is the actual pasted homotopy, before taking path classes
(F 827–839). -/
theorem slide_trans (p q : Path a b) (r s : Path b c) :
    slide (p.trans r) (q.trans s) = (slide p q).hcomp (slide r s) :=
  Path.Homotopy.coeFn_injective (funext fun z => by
    simp only [Path.Homotopy.hcomp_apply, slide_apply, Path.trans_apply]
    split <;> rfl)

/-- Restrict the actual lifted square along the two independently specified
routes. The homotopy is relative to their complete endpoint lifts (F 817–825). -/
def slideLifts (L : FramedLift T (S.pullback (Prod.snd : (I × I) × W → W)))
    (p q : Path a b) := (slide p q).map (slices L)

section Coefficients

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory.Limits

variable {C : Type*} [Category C] [Preadditive C] [HasCoproducts.{0} C]
  {A B : C} {X Y : TopCat.{0}}

/-- Apply the spatial parametrization and the signed coefficient arrow in an exterior term
(F 354–355, 817–826). At a fixed quantum degree this is the map used by the
meridional foam-family action, with cochain complexes as coefficients. -/
abbrev placed (u : X ⟶ Y) (f : A ⟶ B) :=
  ((singularChainComplexFunctor C).obj A).map u ≫
    ((singularChainComplexFunctor C).map f).app Y

private def augmentation (Y : TopCat.{0}) (B : C) :
    ((TopCat.toSSet.obj Y).chainComplex B).X 0 ⟶ B :=
  SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj Y) B ≫ Sigma.desc (fun _ => 𝟙 B)

private theorem augmented_vertex (x : (TopCat.toSSet.obj Y) _⦋0⦌) :
    (TopCat.toSSet.obj Y).ιChainComplex x ≫ augmentation Y B = 𝟙 B := by
  simp [augmentation]

private theorem augmented_boundary :
    (((singularChainComplexFunctor C).obj B).obj Y).d 1 0 ≫ augmentation Y B = 0 :=
  by
  change ((TopCat.toSSet.obj Y).chainComplex B).d 1 0 ≫ _ = _
  simp [augmentation]

private theorem placed_vertex (u : X ⟶ Y) (f : A ⟶ B) (x : (TopCat.toSSet.obj X) _⦋0⦌) :
    (TopCat.toSSet.obj X).ιChainComplex x ≫ (placed u f).f 0 ≫ augmentation Y B = f :=
  have hv : (TopCat.toSSet.obj X).ιChainComplex x ≫ (placed u f).f 0 =
      f ≫ (TopCat.toSSet.obj Y).ιChainComplex ((TopCat.toSSet.map u).app _ x) := by
    change _ ≫ ((SSet.chainComplexMap (TopCat.toSSet.map u) A).f 0 ≫
      Limits.Sigma.map (fun _ => f)) = _
    exact (SSet.ι_chainComplexMap_f_assoc _ _ _ _ x _).trans (Limits.Sigma.ι_map _ _)
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ augmentation Y B) hv).trans
    (by simp [Category.assoc, augmented_vertex]))

/-- A homotopy in singular degree between two placed maps forces the two
coefficient arrows to agree. Evaluate at a vertex, then augment. This test
applies to the complete foam cochain map in F 354–355, 817–826. -/
theorem coefficient_eq {u v : X ⟶ Y} {f g : A ⟶ B} (x : X)
    (H : Homotopy (placed u f) (placed v g)) : f = g :=
  let vertex := TopCat.toSSetObj₀Equiv.symm x
  have atZero : (placed u f).f 0 = H.hom 0 1 ≫
      (((singularChainComplexFunctor C).obj B).obj Y).d 1 0 + (placed v g).f 0 :=
    (H.comm 0).trans (congrArg (· + (placed v g).f 0)
      ((congrArg₂ (· + ·) (dNext_eq_zero H.hom 0 (by decide))
        (prevD_eq H.hom (j := 0) (j' := 1) rfl)).trans (zero_add _)))
  (placed_vertex u f vertex).symm.trans (by
    simp only [atZero, Preadditive.add_comp, Category.assoc, augmented_boundary,
      Limits.comp_zero, zero_add, placed_vertex])

/-- For homotopic spatial parametrizations of a nonempty model, equality of the signed
coefficient maps is necessary and sufficient for a homotopy in singular degree
with values in the coefficient category (F 354–355, 817–826). -/
theorem placed_homotopy_iff {u v : X ⟶ Y} (h : TopCat.Homotopy u v)
    (x : X) (f g : A ⟶ B) : Nonempty (Homotopy (placed u f) (placed v g)) ↔ f = g :=
  ⟨fun ⟨H⟩ => coefficient_eq x H, fun e => e ▸
    ⟨(h.singularChainComplexFunctorObjMap A).compRight
      (((singularChainComplexFunctor C).map f).app Y)⟩⟩

/-- Successive placements apply the two coefficient arrows in their given
order, with the intermediate spatial chart retained (F 827–839). -/
theorem placed_comp {Z : TopCat.{0}} {D : C} (u : X ⟶ Y) (v : Y ⟶ Z) (f : A ⟶ B) (g : B ⟶ D) :
    placed u f ≫ placed v g = placed (u ≫ v) (f ≫ g) := by
  simp only [placed, Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]

/-- Deleting a level in a strict foam family has precisely one coefficient
test once the stacked and direct spatial parametrizations are homotopic (F 827–852). -/
theorem mergedCut_iff {Z : TopCat.{0}} {D : C} (u : X ⟶ Y) (v : Y ⟶ Z)
    (w : X ⟶ Z) (h : TopCat.Homotopy (u ≫ v) w) (x : X) (f : A ⟶ B) (g : B ⟶ D) (j : A ⟶ D) :
    Nonempty (Homotopy (placed u f ≫ placed v g) (placed w j)) ↔ f ≫ g = j := by
  rw [placed_comp, placed_homotopy_iff h x]

/-- Apply the signed test to the two boundary routes of the same lifted
cylinder (F 817–825). The coefficient objects may themselves be complexes. -/
theorem boundary_iff (L : FramedLift T (S.pullback (Prod.snd : (I × I) × W → W)))
    (f g : A ⟶ B) :
    let read : Bool → (TopCat.of I ⟶ TopCat.of (FramedLift T S)) :=
      fun d => TopCat.ofHom ((boundaryRoute d).map (slices L).continuous).toContinuousMap
    Nonempty (Homotopy (placed (read false) f) (placed (read true) g)) ↔ f = g :=
  placed_homotopy_iff (slideLifts L (boundaryRoute false) (boundaryRoute true)).toHomotopy
    (0 : I) f g

end Coefficients

end ExoticS4.Annular.LiftedBandCorner
