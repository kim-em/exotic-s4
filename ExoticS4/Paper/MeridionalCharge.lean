module

public import ExoticS4.Paper.AnnularClosure
public import ExoticS4.Lib.Annular.MeridionalCut
public import ExoticS4.Lib.HomotopySphere.SingularChains.LowDegrees
public import ExoticS4.Lib.Strict.TraceLayerUpperBound

/-!
# The incompatible meridional sector

The integral boundary of a cut band has total charge zero (X 1744–1747,
1765 and F 1201–1204). Keep the locations of the two signed endpoint lists
in the boundary equation. Empty geometric generators can still generate a dg
category with zero objects. The normalized trace of that category is acyclic.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.MarkedMeridionalCut

open OAI.AlgebraicTopology.SingularChains DGCat Strict
open scoped TensorProduct

variable {X : Type*} [TopologicalSpace X]

/-- The integral zero-chain of an ordered signed endpoint configuration,
before reversing the other bank (X 3982–3988, 4030–4033). -/
def feet : (P : List Bool) → (Fin P.length → X) → Chains ℤ X 0
  | [], _ => 0
  | s :: P, p => (if s then (1 : ℤ) else -1) • Paths.pointChain ℤ (p 0) +
      feet P (fun i => p i.succ)

/-- Counting these endpoint coefficients recovers the winding of the actual
core word (X 1744–1748). -/
theorem augmentation_feet (P : List Bool) (p : Fin P.length → X) :
    Chains.augmentation ℤ (feet P p) = coreWinding P := by
  induction P with
  | nil => simp [feet, coreWinding]
  | cons s P ih => cases s <;> simp [feet, coreWinding, ih, Paths.pointChain]

/-- Cut the actual placed parallel cores into their oriented product intervals
(X 1748–1756). Each summand is the path used in the solid-torus sewing. -/
def coreChain : (P : List Bool) → (Fin P.length → X) → Chains ℤ (unitInterval × X) 1
  | [], _ => 0
  | s :: P, p => Paths.pathChain ℤ (Annular.MeridionalCut.coreInterval (p 0) s) +
      coreChain P (fun i => p i.succ)

/-- The boundary of the actual cut of a product core word reads the specified
points with opposite bank signs, including the empty word (X 1748–1756). -/
theorem boundary_coreChain (P : List Bool) (p : Fin P.length → X) :
    Chains.boundary ℤ 0 (coreChain P p) =
      feet P (fun i => ((1 : unitInterval), p i)) -
        feet P (fun i => ((0 : unitInterval), p i)) := by
  induction P with
  | nil => simp [coreChain, feet]
  | cons s P ih =>
    cases s <;> simp only [coreChain, map_add, Paths.boundary_pathChain, ih, feet] <;>
      simp [Annular.MeridionalCut.bank] <;> abel

/-- Endpoint multiplicities on a set of vertices, retaining the individual
signed feet of the meridional disk (X 1744–1748, F 1201–1204). -/
def charges {V : Type*} : (P : List Bool) → (Fin P.length → V) → V →₀ ℤ
  | [], _ => 0
  | s :: P, v => Finsupp.single (v 0) (if s then 1 else -1) + charges P (fun i => v i.succ)

private theorem realize_charges {V : Type*} (pos : V → X) (P : List Bool) (v : Fin P.length → V) :
    Finsupp.linearCombination ℤ (fun u => Paths.pointChain ℤ (pos u)) (charges P v) =
      feet P (pos ∘ v) := by
  induction P with
  | nil => simp [charges, feet]
  | cons s P ih => simp only [charges, feet, map_add, Finsupp.linearCombination_single, ih]; rfl

/-- A placed finite web gives the required integral chain from the incidence
equation at each vertex. Its edges are actual paths. Weight two on a red edge
cancels the two blue weights at a merge or split (X 1744–1747, F 1201–1204). -/
theorem boundary_weighted_web {V E : Type*} [Fintype E] (pos : V → X) (src dst : E → V)
    (edge : ∀ t, Path (pos (src t)) (pos (dst t))) (weight : E → ℤ)
    {P Q : List Bool} (p : Fin P.length → V) (q : Fin Q.length → V)
    (incidence : ∀ v, (∑ t, (Finsupp.single (dst t) (weight t) -
      Finsupp.single (src t) (weight t) : V →₀ ℤ)) v = (charges Q q - charges P p) v) :
    Chains.boundary ℤ 0 (∑ t, weight t • Paths.pathChain ℤ (edge t)) =
      feet Q (pos ∘ q) - feet P (pos ∘ p) := by
  have h := congrArg (Finsupp.linearCombination ℤ (fun u => Paths.pointChain ℤ (pos u)))
    (Finsupp.ext incidence)
  simpa only [map_sum, map_sub, Finsupp.linearCombination_single, realize_charges,
    map_smul, Paths.boundary_pathChain, smul_sub] using h

/-- A band with the prescribed signed boundary forces equal winding.
Arbitrary closed components and subdivided or weighted strands are allowed
in the integral chain (X 1744–1747, 1765). -/
theorem winding_of_boundary {P Q : List Bool} {p : Fin P.length → X} {q : Fin Q.length → X}
    {z : Chains ℤ X 1} (hz : Chains.boundary ℤ 0 z = feet Q q - feet P p) :
    coreWinding P = coreWinding Q := by
  simpa only [Chains.augmentation_boundary, map_sub, augmentation_feet, eq_comm (a := (0 : ℤ)),
    sub_eq_zero, eq_comm (a := coreWinding Q)] using congrArg (Chains.augmentation ℤ) hz

/-- In a path-connected slab this obstruction is exact for integral chains
(X 1752–1756). The constructed chain has no embeddedness or framing assertion. -/
theorem exists_boundary_iff [PathConnectedSpace X] (P Q : List Bool)
    (p : Fin P.length → X) (q : Fin Q.length → X) :
    (∃ z : Chains ℤ X 1, Chains.boundary ℤ 0 z = feet Q q - feet P p) ↔
      coreWinding P = coreWinding Q :=
  ⟨fun ⟨_, hz⟩ => winding_of_boundary hz, fun h =>
    ⟨Paths.pathContraction ℤ (Classical.arbitrary X) (feet Q q - feet P p), by
      rw [Paths.boundary_pathContraction, map_sub, augmentation_feet, augmentation_feet, h,
        sub_self, zero_smul, sub_zero]⟩⟩

variable {k : Type} [Field k] {D : DGCat k}

private theorem acyclic_of_empty_generators (gen : D.Generates ∅)
    (N : D.RightModule) (a : D.Obj) : (N.obj a).Acyclic := by
  let z : N.Hom N := {
    app := fun b => {
      f := 0
      comm := by simp
      deg_le := fun h q _ _ => ((N.obj b).deg h q).zero_mem }
    natural := fun a b f _ =>
      ((congrArg (N.act a b).f (TensorProduct.zero_tmul (N.obj b).V f)).trans
      ((N.act a b).f.map_zero)).symm }
  have hz := gen N N z (fun _ h => h.elim) a
  intro u
  obtain ⟨v, hv, rfl⟩ := GComplex.exists_cls u
  apply hz.1
  rw [GComplex.Hom.mapH_cls, map_zero]
  exact ((N.obj a).cls_eq_zero_iff_exists _ _).2 ⟨0, map_zero _⟩

/-- If each generating band carries an integral one-chain with the prescribed
boundary, the full trace in incompatible sectors is acyclic, for any
coefficient bimodule (X 1752–1765, F 245–246, 263–266). Only the generators
need a geometric reading, including when the completed category has a zero object. -/
theorem incompatible_trace {P Q : List Bool} (p : Fin P.length → X) (q : Fin Q.length → X)
    {I : Type*} (web : I → D.Obj) (gen : D.Generates (Set.range web))
    (chain : I → Chains ℤ X 1) (ends : ∀ i, Chains.boundary ℤ 0 (chain i) = feet Q q - feet P p)
    (hw : coreWinding P ≠ coreWinding Q) (B : Bimodule D D) : (Trace.complex B).Acyclic := by
  have he : Set.range web = ∅ := Set.eq_empty_iff_forall_notMem.2
    (fun _ ⟨i, _⟩ => hw (winding_of_boundary (ends i)))
  have hg : D.Generates ∅ := he ▸ gen
  have bound (n : ℤ) : (Trace.complex B).CohHLE n :=
    Trace.complexCohHLE B
      (fun a b h q _ => (acyclic_of_empty_generators hg (D.coyoneda b) a).Hdeg_eq_bot h q)
      (fun a b h q _ => (acyclic_of_empty_generators hg (B.right b) a).Hdeg_eq_bot h q)
  intro x
  obtain ⟨s, hs⟩ := (Trace.complex B).exists_sum_HProj x
  refine hs.trans (Finset.sum_eq_zero fun j _ => ?_)
  have hj := (Trace.complex B).HProj_mem j x
  exact (Submodule.mem_bot k).1 (bound (j.1 - 1) j.1 j.2 (by omega) ▸ hj)

/-- Surjectivity of the geometric placement on cohomology now suffices for
the incompatible field of C9 (X 1752–1765, F 263–266). -/
theorem incompatible_annular {P Q : List Bool} (p : Fin P.length → X) (q : Fin Q.length → X)
    {I : Type*} (web : I → D.Obj) (gen : D.Generates (Set.range web))
    (chain : I → Chains ℤ X 1) (ends : ∀ i, Chains.boundary ℤ 0 (chain i) = feet Q q - feet P p)
    (hw : coreWinding P ≠ coreWinding Q) (B : Bimodule D D) (A : AnnularTheory k)
    (place : GComplex.Hom (Trace.complex B) (A.Ann.Hom (A.core P) (A.core Q)))
    (covers : Function.Surjective place.mapH) : Subsingleton (A.Ann.Hom (A.core P) (A.core Q)).H :=
  let zero := incompatible_trace p q web gen chain ends hw B
  ⟨covers.forall₂.2 (fun x y => congrArg place.mapH ((zero x).trans (zero y).symm))⟩

end ExoticS4.MarkedMeridionalCut
