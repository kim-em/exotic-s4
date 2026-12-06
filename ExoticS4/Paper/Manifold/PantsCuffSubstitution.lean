module

public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.AlgebraicTopology.SingularSet
public import TauCeti.Topology.Sym.Basic

/-!
# Substitution of dotted product strands on the U08 cuff

A list of product-strand apertures has one two-foot disk algebra per strand.
At T = 0 its tensor product has a basis with at most one dot per aperture.
A map of aperture indices multiplies the factors on each fibre. The
construction works on all flags and faces of a simplicial index set. Its
target consists of the product-strand coefficients, before descent to the
category of the thickened pants (F 354–368, 498–505, 1217–1244).
-/

@[expose] public noncomputable section

namespace ExoticS4.PantsCuffMovie.StrandSubstitution

open CategoryTheory AlgebraicTopology ModuleCat

variable (k : Type) [CommRing k] (j : ℕ)

/-- The absolute positions before disk multiplication, in one weight (F 354–368). -/
def positions : Type ⥤ Type where
  obj I := Sym I j
  map f := ↾(Sym.map f)
  map_id _ := ConcreteCategory.hom_ext _ _ (fun s => Sym.map_id s)
  map_comp f g := ConcreteCategory.hom_ext _ _ (fun s => (Sym.map_map g f s).symm)

/-- The weight-j tensor basis for a list of two-foot disks (F 1217–1244). -/
abbrev Occupied (I : Type) := {s : Sym I j // s.val.Nodup}

open Classical in
/-- Multiply the dot decorations arriving at each output strand (F 1217–1244). -/
def productState {I : Type} (s : Sym I j) : (free k).obj (Occupied j I) :=
  if h : s.val.Nodup then freeMk ⟨s, h⟩ else 0

theorem productState_collision {I : Type} (s : Sym I j) (h : ¬ s.val.Nodup) :
    productState k j s = 0 := dite_eq_right h

/-- All occupied input strands contribute their dots at the specified output.
Empty fibres insert the undotted unit (F 354–366). -/
def substitute {I J : Type} (f : I → J) :
    (free k).obj (Occupied j I) ⟶ (free k).obj (Occupied j J) :=
  freeDesc (↾fun s => productState k j (Sym.map f s.val))

theorem substitute_product {I J : Type} (f : I → J) (s : Sym I j) :
    substitute k j f (productState k j s) = productState k j (Sym.map f s) := by
  classical
  by_cases h : s.val.Nodup
  · exact (congrArg (substitute k j f) (dite_eq_left h)).trans (freeDesc_apply _ _)
  · have bad : ¬ (Sym.map f s).val.Nodup := fun h' => h (Multiset.Nodup.of_map f h')
    exact (congrArg (substitute k j f) (productState_collision k j s h)).trans
      ((map_zero _).trans (productState_collision k j _ bad).symm)

theorem substitute_basis {I J : Type} (f : I → J) (s : Occupied j I) :
    substitute k j f (freeMk s) = productState k j (Sym.map f s.val) :=
  freeDesc_apply _ _

/-- Disk substitution under composition of exterior flags (F 354–368, 498–505). -/
def strandFactors : Type ⥤ ModuleCat k where
  obj I := (free k).obj (Occupied j I)
  map f := substitute k j f
  map_id _ := free_hom_ext fun s =>
    (substitute_basis k j id s).trans
      ((congrArg (productState k j) (Sym.map_id s.val)).trans (dite_eq_left s.property))
  map_comp f g := free_hom_ext fun s =>
    (substitute_basis k j (g ∘ f) s).trans
      ((congrArg (productState k j) (Sym.map_map g f s.val).symm).trans
        ((substitute_product k j g (Sym.map f s.val)).symm.trans
          (congrArg (substitute k j g) (substitute_basis k j f s).symm)))

/-- Evaluate absolute dot words on the tensor of strand factors at every
stage, naturally for substitutions between stages (F 354–368). -/
def evaluation : positions j ⋙ free k ⟶ strandFactors k j where
  app _ := freeDesc (↾(productState k j))
  naturality _ _ f := free_hom_ext fun s => by
    change freeDesc (↾(productState k j)) (((free k).map ((positions j).map f)) (freeMk s)) =
      substitute k j f (freeDesc (↾(productState k j)) (freeMk s))
    exact (congrArg (freeDesc (↾(productState k j))) (free_map_apply _ s)).trans
      ((freeDesc_apply _ _).trans ((substitute_product k j f s).symm.trans
        (congrArg (substitute k j f) (freeDesc_apply (↾(productState k j)) s).symm)))

/-- Chain evaluation on a simplicial family of strand indices. Its boundary
uses every signed face, including coincident arrivals (F 498–505). -/
def evaluateChains (S : SSet.{0}) :=
  (alternatingFaceMapComplex (ModuleCat k)).map
    (Functor.whiskerLeft S (StrandSubstitution.evaluation k j))

/-- A repeated position stays repeated when two or more apertures merge
(F 354–368, 498–505). -/
def repeated : Type ⥤ Type where
  obj I := {s : Sym I j // ¬ s.val.Nodup}
  map f := ↾fun s => ⟨Sym.map f s.val, fun h => s.property (Multiset.Nodup.of_map f h)⟩
  map_id _ := ConcreteCategory.hom_ext _ _ (fun s => Subtype.ext (Sym.map_id s.val))
  map_comp f g := ConcreteCategory.hom_ext _ _ (fun s => Subtype.ext (Sym.map_map g f s.val).symm)

/-- Include configurations with at least one repeated index (F 1217–1226). -/
def includeRepeated : repeated j ⟶ positions j where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

/-- The full restriction of strand evaluation to the collision simplicial
module, before taking any homology (F 354–368, 578–586, 1217–1226). -/
def collisionChains (S : SSet.{0}) :=
  (alternatingFaceMapComplex (ModuleCat k)).map
    (Functor.whiskerLeft S (Functor.whiskerRight (includeRepeated j) (free k)))

theorem collision_evaluation (S : SSet.{0}) :
    collisionChains k j S ≫ evaluateChains k j S = 0 :=
  HomologicalComplex.hom_ext _ _ fun _ => free_hom_ext fun s =>
    (congrArg (freeDesc (↾(productState k j))) (free_map_apply _ s)).trans
      ((freeDesc_apply (↾(productState k j)) s.val).trans
        (productState_collision k j s.val s.property))

/-- The zero homotopy works simultaneously on every multiple collision
and on its faces. In particular it applies along the swept double dot,
not just at a stationary vertex (F 498–505, 1217–1226). -/
def collisionNull (S : SSet.{0}) :
    Homotopy (collisionChains k j S ≫ evaluateChains k j S) 0 :=
  Homotopy.ofEq (collision_evaluation k j S)

section Apertures

open Topology

variable {X I : Type} [TopologicalSpace X] [TopologicalSpace I] [DiscreteTopology I]

local instance : DiscreteTopology (Sym I j) :=
  discreteTopology_iff_forall_isOpen.mpr fun _ =>
    Sym.isQuotientMap_ofFn.isCoinducing.isOpen_preimage.mp (isOpen_discrete _)

/-- On any union of disjoint aperture intervals, read the interval labels
of an unordered singular family. No ordering or continuous individual
lifts of its dots are required (F 313–324, 447–454). -/
def chartLabels (c : C(X, I)) :
    TopCat.toSSet.obj (TopCat.of (Sym X j)) ⟶ (Functor.const _).obj (Sym I j) :=
  TopCat.toSSet.map (TopCat.ofHom ⟨Sym.map c, Sym.continuous_map c.continuous⟩) ≫
    (TopCat.toSSetIsoConst (TopCat.of (Sym I j))).hom

/-- Every singular simplex in the aperture chart is sent to the product
of its disk labels. The codomain is constant in the singular direction;
the flag direction retains the substitutions (F 354–368, 498–505). -/
def chartStates (c : C(X, I)) :
    TopCat.toSSet.obj (TopCat.of (Sym X j)) ⋙ free k ⟶
      (Functor.const _).obj ((strandFactors k j).obj I) :=
  Functor.whiskerRight (chartLabels j c) (free k) ≫ (Functor.constComp _ _ _).hom ≫
    (Functor.const _).map ((StrandSubstitution.evaluation k j).app I)

/-- Exterior evaluation in an individual interval chart on absolute
singular chains, before quotienting any collisions (F 354–368). -/
def chartChains (c : C(X, I)) :=
  (alternatingFaceMapComplex _).map (chartStates k j c)

theorem chartStates_simplex (c : C(X, I)) (n : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj (TopCat.of (Sym X j))).obj n) :
    (chartStates k j c).app n (freeMk s) = productState k j ((chartLabels j c).app n s) :=
  (congrArg (freeDesc (↾(productState k j))) (free_map_apply _ s)).trans
    (freeDesc_apply (↾(productState k j)) _)

theorem chartLabels_sample (c : C(X, I)) (n : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj (TopCat.of (Sym X j))).obj n) :
    (chartLabels j c).app n s =
      Sym.map c (((TopCat.of (Sym X j)).toSSetObjEquiv n s) (Classical.arbitrary _)) := rfl

/-- Relabel a finer spatial chart inside a coarser one. A family can
pass through a collision on any face; the equality uses the same product
on both routes through the refinement (F 498–505). -/
theorem chart_refinement {Y J : Type} [TopologicalSpace Y] [TopologicalSpace J]
    [DiscreteTopology J] (c : C(X, I)) (d : C(Y, J)) (u : C(X, Y)) (f : I → J)
    (covers : ∀ x, d (u x) = f (c x)) (n : SimplexCategoryᵒᵖ)
    (s : (TopCat.toSSet.obj (TopCat.of (Sym X j))).obj n) :
    let move := TopCat.toSSet.map (TopCat.ofHom ⟨Sym.map u, Sym.continuous_map u.continuous⟩)
    (chartStates k j d).app n (freeMk (move.app n s)) =
      substitute k j f ((chartStates k j c).app n (freeMk s)) := by
  dsimp only
  rw [chartStates_simplex, chartStates_simplex, chartLabels_sample, chartLabels_sample,
    substitute_product]
  let t := (TopCat.of (Sym X j)).toSSetObjEquiv n s (Classical.arbitrary _)
  exact congrArg (productState k j) ((Sym.map_map d u t).trans
    ((congrArg (fun g => Sym.map g t) (funext covers)).trans (Sym.map_map f c t).symm))

/-- In an unordered physical family all positions may move. Sampling a
colliding simplex still produces a repeated label even when its individual
dots admit no chosen ordering (F 354–368, 498–505). -/
def physicalCollision (X : Type) [TopologicalSpace X] :
    TopCat.of {s : Sym X j // ¬ s.val.Nodup} ⟶ TopCat.of (Sym X j) :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩

theorem chart_collision (c : C(X, I)) :
    (alternatingFaceMapComplex _).map
      (Functor.whiskerRight (TopCat.toSSet.map (physicalCollision j X)) (free k)) ≫
      chartChains k j c = 0 :=
  HomologicalComplex.hom_ext _ _ fun _ => free_hom_ext fun s =>
    let inc := TopCat.toSSet.map (physicalCollision j X)
    let t := (TopCat.of {s : Sym X j // ¬ s.val.Nodup}).toSSetObjEquiv _ s (Classical.arbitrary _)
    (congrArg ((chartStates k j c).app _) (free_map_apply _ s)).trans
      ((chartStates_simplex k j c _ (inc.app _ s)).trans
        ((congrArg (productState k j) (chartLabels_sample j c _ _)).trans
          (productState_collision k j (Sym.map c t.val) (fun h => t.property
            (Multiset.Nodup.of_map c h)))))

end Apertures

end ExoticS4.PantsCuffMovie.StrandSubstitution
