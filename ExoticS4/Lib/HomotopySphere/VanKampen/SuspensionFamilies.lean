import TauCeti.Topology.Constructions.UnreducedSuspension
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.CompactOpen

/-!
# Continuous families on an unreduced suspension

The explicit contraction of the two-ball face-zero core at X 1489–1496
uses interval deformations on the suspension. Families descend through the
actual quotient, including both poles. No smoothness is asserted.
-/

open TauCeti Topology
open scoped unitInterval ContinuousMap

noncomputable section
namespace ExoticS4.SuspensionComplement

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Descend a continuous family which is constant on each polar fibre
(X 1489–1496). -/
def suspensionFamily (G : C((X × I) × I, Y))
    (h₀ : ∀ x y s, G ((x, 0), s) = G ((y, 0), s))
    (h₁ : ∀ x y s, G ((x, 1), s) = G ((y, 1), s)) :
    C(I × UnreducedSuspension X, Y) :=
  (UnreducedSuspension.lift (ContinuousMap.curry G)
    (fun x y => ContinuousMap.ext (h₀ x y))
    (fun x y => ContinuousMap.ext (h₁ x y))).uncurry.comp ⟨Prod.swap, continuous_swap⟩

/-- The descended family retains its formula on all representatives
(X 1489–1496). -/
theorem suspensionFamily_mk (G : C((X × I) × I, Y))
    (h₀ : ∀ x y s, G ((x, 0), s) = G ((y, 0), s))
    (h₁ : ∀ x y s, G ((x, 1), s) = G ((y, 1), s)) (x : X) (t s : I) :
    suspensionFamily G h₀ h₁ (s, UnreducedSuspension.mk X (x, t)) = G ((x, t), s) := rfl

/-- A homotopy of maps induces a homotopy of unreduced suspensions
(X 1489–1496). -/
def suspensionHomotopy {f g : C(X, Y)} (H : f.Homotopy g) :
    (UnreducedSuspension.map f).Homotopy (UnreducedSuspension.map g) where
  toContinuousMap := suspensionFamily
    ⟨fun p => UnreducedSuspension.mk Y (H (p.2, p.1.1), p.1.2), by fun_prop⟩
    (fun _ _ _ => UnreducedSuspension.mk_zero_eq _ _)
    (fun _ _ _ => UnreducedSuspension.mk_one_eq _ _)
  map_zero_left := by
    exact UnreducedSuspension.induction fun p => congrArg (UnreducedSuspension.mk Y)
      (Prod.ext (H.map_zero_left p.1) rfl)
  map_one_left := by
    exact UnreducedSuspension.induction fun p => congrArg (UnreducedSuspension.mk Y)
      (Prod.ext (H.map_one_left p.1) rfl)

/-- The suspension of a constant map contracts along its interval
(X 1489–1496). -/
def suspensionConstantHomotopy (x : X) :
    (UnreducedSuspension.map (ContinuousMap.const X x)).Homotopy
      (ContinuousMap.const _ (UnreducedSuspension.mk X (x, 0))) where
  toContinuousMap := suspensionFamily
    ⟨fun p => UnreducedSuspension.mk X
      (x, ⟨p.1.2.val * (1 - p.2.val),
        unitInterval.mul_mem p.1.2.property (unitInterval.symm p.2).property⟩), by fun_prop⟩
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  map_zero_left := by
    exact UnreducedSuspension.induction fun p => congrArg (UnreducedSuspension.mk X)
      (Prod.ext rfl (Subtype.ext (by simp)))
  map_one_left := by
    exact UnreducedSuspension.induction fun p => congrArg (UnreducedSuspension.mk X)
      (Prod.ext rfl (Subtype.ext (by simp)))

/-- A contractible transverse disk has contractible unreduced suspension;
this is used for the actual face-zero core at X 1489–1496. -/
theorem contractible_unreducedSuspension [ContractibleSpace X] :
    ContractibleSpace (UnreducedSuspension X) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  exact (contractible_iff_id_nullhomotopic _).mpr ⟨_, ⟨
    (UnreducedSuspension.map_id (X := X)) ▸
      (suspensionHomotopy H).trans (suspensionConstantHomotopy x)⟩⟩

/-- An end-preserving interval deformation acts continuously on the
unreduced suspension, including the poles (X 1489–1496). -/
def suspensionTimeFamily (F : C(I × I, I))
    (h₀ : ∀ s, F (s, 0) = 0) (h₁ : ∀ s, F (s, 1) = 1) :
    C(I × UnreducedSuspension X, UnreducedSuspension X) :=
  suspensionFamily ⟨fun p => UnreducedSuspension.mk X (p.1.1, F (p.2, p.1.2)), by fun_prop⟩
    (fun x y s => by simpa only [ContinuousMap.coe_mk, h₀] using UnreducedSuspension.mk_zero_eq x y)
    (fun x y s => by simpa only [ContinuousMap.coe_mk, h₁] using UnreducedSuspension.mk_one_eq x y)

/-- Exact formula for the descended time deformation (X 1489–1496). -/
theorem suspensionTimeFamily_mk (F : C(I × I, I))
    (h₀ : ∀ s, F (s, 0) = 0) (h₁ : ∀ s, F (s, 1) = 1) (s t : I) (x : X) :
    suspensionTimeFamily F h₀ h₁ (s, UnreducedSuspension.mk X (x, t)) =
      UnreducedSuspension.mk X (x, F (s, t)) := rfl

end ExoticS4.SuspensionComplement
