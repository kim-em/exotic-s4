module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Jet
public import TauCeti.Algebra.Coalgebra.Comodule.PointsAction

/-!
# Congruence stabilizers of rational loop-group representations

For an affine group with coordinate Hopf algebra `H`, the coordinate algebra
of its positive loop group is the directed colimit of the finite-jet
coordinate algebras. A comodule vector has only finitely many coefficients
in its coaction, so its orbit map factors pointwise through a single jet
order. The order works over every test algebra after scalar extension.
This supplies the rational finite-dependence input to the use of density
in X §7, lines 4809–4826.
-/

@[expose] public section

noncomputable section

open TauCeti WithConv
open TauCeti.HopfAlgebra
open scoped TensorProduct PowerSeries

namespace ExoticS4.ArcGroup

universe w

variable {k H V : Type*} [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]
  [AddCommMonoid V] [Module k V]

private theorem jetProjection_eq_of_le {A : Type*} [CommRing A] [Algebra k A]
    {i j : ℕ} (hij : i ≤ j) {g h : WithConv (H →ₐ[k] A⟦X⟧)}
    (heq : jetProjection k H A j g = jetProjection k H A j h) :
    jetProjection k H A i g = jetProjection k H A i h := by
  induction j, hij using Nat.le_induction with
  | base => exact heq
  | succ j _ ih =>
    apply ih
    rw [← mapDomain_jetTruncation_jetProjection (N := j) g,
      ← mapDomain_jetTruncation_jetProjection (N := j) h, heq]

private theorem pointCochain_factors_through_jet (t : V ⊗[k] positiveLoopHopfAlgebra k H) :
    ∃ N : ℕ, ∀ (A : Type w) [CommRing A] [Algebra k A] (g h : WithConv (H →ₐ[k] A⟦X⟧)),
      jetProjection k H A (N + 1) g = jetProjection k H A (N + 1) h →
      Comodule.pointCochain V ((positiveLoopPointsMulEquiv k H A).symm g).ofConv t =
        Comodule.pointCochain V ((positiveLoopPointsMulEquiv k H A).symm h).ofConv t := by
  induction t using TensorProduct.inductionOn with
  | tmul v b =>
    induction b using Quotient.inductionOn with
    | _ a =>
      obtain ⟨N, a⟩ := a
      refine ⟨N, fun A _ _ g h heq ↦ ?_⟩
      have hN := jetProjection_eq_of_le (Nat.le_succ N) heq
      rw [← mapDomain_of_positiveLoopPointsMulEquiv_symm g N,
        ← mapDomain_of_positiveLoopPointsMulEquiv_symm h N] at hN
      simp only [Comodule.pointCochain_tmul]
      have ha := congrArg (fun p ↦ p.ofConv a) hN
      simp only [BialgHom.mapDomain_apply_apply, DirectLimit.Bialgebra.of_apply] at ha
      exact congrArg (fun z : A ↦ z ⊗ₜ[k] v) ha
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨max n m, fun A _ _ g h heq ↦ ?_⟩
    rw [map_add, map_add,
      hn A g h (jetProjection_eq_of_le (Nat.succ_le_succ (le_max_left n m)) heq),
      hm A g h (jetProjection_eq_of_le (Nat.succ_le_succ (le_max_right n m)) heq)]

variable [Comodule k (positiveLoopHopfAlgebra k H) V]

/-- The point action of a rational positive-loop comodule, expressed on loops
`G(A[[u]])` via the representing Hopf algebra. -/
def rationalLoopAction (k H V A : Type*) [CommRing k] [CommRing H] [_root_.HopfAlgebra k H]
    [AddCommMonoid V] [Module k V] [Comodule k (positiveLoopHopfAlgebra k H) V]
    [CommRing A] [Algebra k A] :
    Representation A (WithConv (H →ₐ[k] A⟦X⟧)) (A ⊗[k] V) :=
  (Comodule.pointsRepresentation V).comp (positiveLoopPointsMulEquiv k H A).symm.toMonoidHom

/-- A comodule vector admits one jet order for its point actions after every
scalar extension. -/
theorem exists_jetOrder_rationalLoopAction_tmul (v : V) :
    ∃ N : ℕ, ∀ (A : Type w) [CommRing A] [Algebra k A] (a : A) (g h : WithConv (H →ₐ[k] A⟦X⟧)),
      jetProjection k H A (N + 1) g = jetProjection k H A (N + 1) h →
      rationalLoopAction k H V A g (a ⊗ₜ[k] v) = rationalLoopAction k H V A h (a ⊗ₜ[k] v) := by
  obtain ⟨N, hN⟩ := pointCochain_factors_through_jet (H := H)
    (Comodule.coact (R := k) (C := positiveLoopHopfAlgebra k H) v)
  refine ⟨N, fun A _ _ a g h heq ↦ ?_⟩
  simpa only [rationalLoopAction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    Comodule.pointsRepresentation_apply, Comodule.endOfPoint_tmul, Comodule.pointCochain_apply]
    using congrArg (fun z : A ⊗[k] V ↦ a • z) (hN A g h heq)

/-- For an arbitrary vector in the scalar extension of a rational comodule,
the orbit depends on a finite positive jet. -/
theorem exists_jetOrder_rationalLoopAction {A : Type*} [CommRing A] [Algebra k A]
    (x : A ⊗[k] V) :
    ∃ N : ℕ, ∀ g h : WithConv (H →ₐ[k] A⟦X⟧),
      jetProjection k H A (N + 1) g = jetProjection k H A (N + 1) h →
      rationalLoopAction k H V A g x = rationalLoopAction k H V A h x := by
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    obtain ⟨N, hN⟩ := exists_jetOrder_rationalLoopAction_tmul (k := k) (H := H) v
    exact ⟨N, hN A a⟩
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨max n m, fun g h heq ↦ ?_⟩
    rw [map_add, map_add, hn g h (jetProjection_eq_of_le (Nat.succ_le_succ (le_max_left n m)) heq),
      hm g h (jetProjection_eq_of_le (Nat.succ_le_succ (le_max_right n m)) heq)]

/-- Every vector in the point representation of a rational loop-group comodule
is fixed by the kernel of a positive jet projection. -/
theorem exists_congruenceKernel_fixing {A : Type*} [CommRing A] [Algebra k A]
    (x : A ⊗[k] V) :
    ∃ N : ℕ, ∀ g ∈ (jetProjection k H A (N + 1)).ker, rationalLoopAction k H V A g x = x := by
  obtain ⟨N, hN⟩ := exists_jetOrder_rationalLoopAction (H := H) x
  refine ⟨N, fun g hg ↦ ?_⟩
  simpa using hN g 1 (by simpa only [map_one] using MonoidHom.mem_ker.mp hg)

end ExoticS4.ArcGroup
