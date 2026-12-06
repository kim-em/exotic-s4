module

public import ExoticS4.Lib.Gluing.ReturningCollar
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The linear path model for a framed collar

F l.578–581, X l.5844–5849. The objects are framed parameters and the
basis of each Hom is its endpoint-relative path classes. Placing these
Homs jointly with the cut is a strict model in which the rotation and
its inverse have specified chain representatives.
-/

@[expose] public noncomputable section

namespace ExoticS4.DGCat.ReturningCollar

open CategoryTheory TensorProduct GComplex

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Type} [TopologicalSpace X]

/-- Finite linear combinations of endpoint-relative path classes (F l.578–581). -/
abbrev PathChains (k : Type) [Zero k] (a b : FundamentalGroupoid X) := (a ⟶ b) →₀ k

/-- Linear extension of path concatenation in dg stacking order. -/
def pathStack (a b c : FundamentalGroupoid X) :
    PathChains k b c →ₗ[k] PathChains k a b →ₗ[k] PathChains k a c :=
  Finsupp.linearCombination k fun g => Finsupp.lmapDomain k k fun f => f ≫ g

private theorem stack_single {a b c : FundamentalGroupoid X} (f : a ⟶ b) (g : b ⟶ c) (r s : k) :
    pathStack a b c (Finsupp.single g s) (Finsupp.single f r) = Finsupp.single (f ≫ g) (s * r) := by
  simp [pathStack, Finsupp.lmapDomain_apply]

/-- A constant final path is the left unit. -/
theorem stack_unit {a b : FundamentalGroupoid X} (f : PathChains k a b) :
    pathStack a b b (Finsupp.single (𝟙 b) 1) f = f := by
  induction f using Finsupp.induction_linear <;> simp_all [stack_single]

/-- A constant initial path is the right unit. -/
theorem unit_stack {a b : FundamentalGroupoid X} (f : PathChains k a b) :
    pathStack a a b f (Finsupp.single (𝟙 a) 1) = f := by
  induction f using Finsupp.induction_linear <;> simp_all [stack_single]

/-- Concatenation of endpoint-relative path classes is associative on chains. -/
theorem stack_assoc {a b c d : FundamentalGroupoid X}
    (f : PathChains k a b) (g : PathChains k b c) (h : PathChains k c d) :
    pathStack a b d (pathStack b c d h g) f = pathStack a c d h (pathStack a b c g f) := by
  induction h using Finsupp.induction_linear <;> try simp_all only [map_zero, LinearMap.zero_apply,
    map_add, LinearMap.add_apply]
  rename_i h t
  induction g using Finsupp.induction_linear <;> try simp_all only [map_zero, LinearMap.zero_apply,
    map_add, LinearMap.add_apply]
  rename_i g s
  induction f using Finsupp.induction_linear <;> simp_all only [map_zero, map_add, stack_single,
    Category.assoc, mul_assoc]

/-- Path stacking as a map of complexes concentrated in bidegree zero. -/
def stackHom (a b c : FundamentalGroupoid X) :
    GComplex.Hom ((ofModule (k := k) (PathChains k b c)).tensor (ofModule (PathChains k a b)))
      (ofModule (PathChains k a c)) where
  f := TensorProduct.lift (pathStack a b c)
  comm := TensorProduct.ext' fun (x : PathChains k b c) (y : PathChains k a b) => by
    change TensorProduct.lift (pathStack a b c) ((0 : PathChains k b c) ⊗ₜ[k] y +
      x ⊗ₜ[k] (0 : PathChains k a b)) = 0
    simp
  deg_le h q := tensorDeg_le _ _ fun i j (x : PathChains k b c) (y : PathChains k a b) hx hy => by
    change pathStack a b c x y ∈ (ofModule (k := k) (PathChains k a c)).deg h q
    by_cases h₀ : i = 0 ∧ j = 0
    · by_cases h₁ : h - i = 0 ∧ q - j = 0
      · obtain ⟨rfl, rfl⟩ : h = 0 ∧ q = 0 := by omega
        exact mem_ofModule_deg_zero (k := k) (PathChains k a c) _
      · rw [eq_zero_of_mem_ofModule_deg (PathChains k a b) h₁ hy, map_zero]
        exact zero_mem _
    · rw [eq_zero_of_mem_ofModule_deg (PathChains k b c) h₀ hx, map_zero, LinearMap.zero_apply]
      exact zero_mem _

/-- The linearized fundamental groupoid in bidegree zero (F l.578–581).
Distinct path classes remain independent basis elements. -/
def pathCategory (k X : Type) [Field k] [TopologicalSpace X] : DGCat k where
  Obj := FundamentalGroupoid X
  Hom a b := ofModule (k := k) (PathChains k a b)
  comp := stackHom
  id a := Finsupp.single (𝟙 a) 1
  id_deg a := mem_ofModule_deg_zero (k := k) (PathChains k a a) _
  id_closed _ := rfl
  id_comp _ _ := stack_unit
  comp_id _ _ := unit_stack
  assoc _ _ _ _ := stack_assoc

/-- The marked cycle for a path class in the linear collar (F l.578–581). -/
def basisCycle (k : Type) [Field k] {a b : FundamentalGroupoid X} (p : a ⟶ b) :
    ModuleCycle ((pathCategory k X).coyoneda b) a :=
  ⟨Finsupp.single p 1, rfl, mem_ofModule_deg_zero (k := k) (PathChains k a b) _⟩

/-- Placing two marked basis paths gives the basis of their concatenation
in the same order (X l.5848–5849). -/
theorem basisCycle_comp {a b c : FundamentalGroupoid X} (f : a ⟶ b) (g : b ⟶ c) :
    (pathCategory k X).compL a b c (basisCycle k g).val (basisCycle k f).val =
      (basisCycle k (f ≫ g)).val := by
  change pathStack a b c (Finsupp.single g (1 : k)) (Finsupp.single f 1) = Finsupp.single (f ≫ g) 1
  simpa only [one_mul] using stack_single f g (1 : k) 1

/-- The path marking into the degree-zero category of the linearized
groupoid uses the basis cylinders, with inverse given by path reversal
(F l.578–581, X l.5845–5849). -/
def basisReading (k X : Type) [Field k] [TopologicalSpace X] :
    FundamentalGroupoid X ⥤ DegreeZero (pathCategory k X) where
  obj a := a
  map f := ⟨cycleClass (basisCycle k f), ((pathCategory k X).Hom _ _).cls_mem_Hdeg
    (basisCycle k f).property.1 (basisCycle k f).property.2⟩
  map_id _ := rfl
  map_comp {a b c} f g := Subtype.ext
    ((((pathCategory k X).Hom a c).cls_congr _ _ (basisCycle_comp f g).symm).trans
      ((((pathCategory k X).comp a b c).cohomologyTensor_cls
        (basisCycle k g).property.1 (basisCycle k f).property.1).symm))

/-- In this strict collar model the signed cut functor and the joint
placement suffice to construct the natural quasi-isomorphism for the
actual path. No separate rotation or path representation is required
(F l.574–581, X l.5845–5849). -/
def linearRotation {B C D : DGCat k} (compare : DGFunctor B D)
    (place : DGFunctor ((pathCategory k X).tensor C) B) {x y : X} (γ : Path x y) :
    (atMark (place.comp compare) ⟨x⟩).NatQuasiIso (atMark (place.comp compare) ⟨y⟩) :=
  comparePath compare place (basisReading k X) γ
    (basisCycle k (FundamentalGroupoid.fromPath (.mk γ))) rfl

/-- The forward component uses the endpoint-relative path class at the
specified object of the cut (F 574–581). -/
theorem linearRotation_component {B C D : DGCat k} (compare : DGFunctor B D)
    (place : DGFunctor ((pathCategory k X).tensor C) B) {x y : X} (γ : Path x y) (a : C.Obj) :
    (linearRotation compare place γ).η a =
      ((place.comp compare).map (⟨x⟩, a) (⟨y⟩, a)).f
        ((basisCycle k (FundamentalGroupoid.fromPath (.mk γ))).val ⊗ₜ[k] C.id a) :=
  comparePath_component compare place (basisReading k X) γ _ rfl a

/-- Endpoint-relative homotopies give the same placed forward cylinder
on chains (F 574–581, 1346–1350). -/
theorem linearRotation_congr {B C D : DGCat k} (compare : DGFunctor B D)
    (place : DGFunctor ((pathCategory k X).tensor C) B) {x y : X}
    {γ δ : Path x y} (h : γ.Homotopic δ) (a : C.Obj) :
    (linearRotation compare place γ).η a = (linearRotation compare place δ).η a := by
  rw [linearRotation_component, linearRotation_component]
  exact congrArg (fun f : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y =>
    ((place.comp compare).map (⟨x⟩, a) (⟨y⟩, a)).f
      ((basisCycle k f).val ⊗ₜ[k] C.id a)) (Quotient.sound h)

/-- Placing the reversed path after the forward path gives the chain
identity in the linearized collar model (F 574–581, 1346–1350). -/
theorem linearRotation_reverse {B C D : DGCat k} (compare : DGFunctor B D)
    (place : DGFunctor ((pathCategory k X).tensor C) B) {x y : X} (γ : Path x y) (a : C.Obj) :
    D.compL _ _ _ ((linearRotation compare place γ.symm).η a)
      ((linearRotation compare place γ).η a) = D.id ((place.comp compare).obj (⟨x⟩, a)) := by
  let H := (inrFunctor (pathCategory k X) C a).comp (place.comp compare)
  let f := FundamentalGroupoid.fromPath (.mk γ)
  let g := FundamentalGroupoid.fromPath (.mk γ.symm)
  have h : f ≫ g = 𝟙 _ := Quotient.sound (Path.Homotopic.trans_symm γ)
  rw [linearRotation_component, linearRotation_component]
  change D.compL _ _ _ ((H.map _ _).f (basisCycle k g).val)
      ((H.map _ _).f (basisCycle k f).val) = D.id (H.obj ⟨x⟩)
  refine (H.map_comp _ _ _ (basisCycle k f).val (basisCycle k g).val).symm.trans ?_
  change (H.map _ _).f ((pathCategory k X).compL _ _ _ _ _) = _
  rw [basisCycle_comp, h]
  exact H.map_id _

end ExoticS4.DGCat.ReturningCollar
