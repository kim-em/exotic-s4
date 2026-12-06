module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Jet
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.DominantPoints
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.RingTheory.WeilRestriction.Smooth

/-! # Lifting dense cuff reductions into the represented closure -/

public section

open CategoryTheory WithConv TauCeti
open scoped PowerSeries

namespace ExoticS4.Handles

universe u

/-- If the reductions of a subgroup separate functions on a lower jet group,
then every point of that lower group lifts to the reduced closure of the original
subgroup. This supplies the lift of constant conjugations and the lifts between
successive dense stages in X l.5620–5637. The statement also applies to other
affine group homomorphisms of finite type. -/
theorem cuffClosure_lift_of_dense {k : Type u} [Field k] [IsAlgClosed k]
    {B H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k B] [Algebra.FiniteType k H]
    (π : B ⟶ H) (S : Subgroup (WithConv (H →ₐ[k] k)))
    (dense : ∀ b : B, (∀ g ∈ S, g.ofConv (π.hom b) = 0) → b = 0)
    (b : WithConv (B →ₐ[k] k)) :
    ∃ g : WithConv (H →ₐ[k] k),
      (∀ x ∈ HopfIdeal.vanishingIdeal S, g.ofConv x = 0) ∧ BialgHom.mapDomain π.hom g = b := by
  let I := HopfIdeal.vanishingIdeal S
  let q := _root_.CommHopfAlgCat.mkQuotient H I
  let f := π ≫ q
  have hf₀ (x : B) (hx : f.hom x = 0) : x = 0 := by
    apply dense x
    exact fun g hg => (HopfIdeal.mem_vanishingIdeal S (π.hom x)).mp
      ((_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff H I (π.hom x)).mp hx) ⟨g, hg⟩
  have hf : Function.Injective f.hom := fun x y h =>
    sub_eq_zero.mp (hf₀ (x - y) (by rw [map_sub, h, sub_self]))
  let : Algebra.FiniteType k (H.quotient I) :=
    Algebra.FiniteType.of_surjective q.hom.toAlgHom
      (_root_.CommHopfAlgCat.mkQuotient_surjective H I)
  obtain ⟨p, hp⟩ := TauCeti.CommHopfAlgCat.mapDomain_surjective_of_injective k f hf b
  refine ⟨BialgHom.mapDomain q.hom p, ?_, ?_⟩
  · intro x hx
    rw [BialgHom.mapDomain_apply_apply,
      (_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff H I x).mpr hx, map_zero]
  · simpa only [f, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp,
      MonoidHom.comp_apply] using hp

/-- Density at the lower stage and membership of the full reduction kernel in
the closed cuff subgroup imply density at the current stage (X l.5620–5637). -/
theorem cuffDensity_of_reduction_and_kernel {k : Type u} [Field k] [IsAlgClosed k]
    {B H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k B] [Algebra.FiniteType k H]
    [IsReduced H] (π : B ⟶ H) (S : Subgroup (WithConv (H →ₐ[k] k)))
    (dense : ∀ b : B, (∀ g ∈ S, g.ofConv (π.hom b) = 0) → b = 0)
    (kernel : ∀ g : WithConv (H →ₐ[k] k), BialgHom.mapDomain π.hom g = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal S, g.ofConv x = 0)
    (x : H) (hx : ∀ g ∈ S, g.ofConv x = 0) : x = 0 := by
  let closure := TauCeti.CommHopfAlgCat.quotientPointsSubgroup H
    (HopfIdeal.vanishingIdeal S) (CommAlgCat.of k k)
  have hmem (g : WithConv (H →ₐ[k] k)) : g ∈ closure ↔
      ∀ y ∈ HopfIdeal.vanishingIdeal S, g.ofConv y = 0 :=
    TauCeti.CommHopfAlgCat.mem_quotientPointsSubgroup_iff H
      (HopfIdeal.vanishingIdeal S) (CommAlgCat.of k k) g
  have hall (g : WithConv (H →ₐ[k] k)) : g ∈ closure := by
    obtain ⟨p, hp, hpπ⟩ := cuffClosure_lift_of_dense π S dense (BialgHom.mapDomain π.hom g)
    have hd : BialgHom.mapDomain π.hom (g * p⁻¹) = 1 := by
      rw [map_mul, map_inv, hpπ, mul_inv_cancel]
    simpa using closure.mul_mem ((hmem _).mpr (kernel _ hd)) ((hmem _).mpr hp)
  have hxI : x ∈ HopfIdeal.vanishingIdeal S :=
    (HopfIdeal.mem_vanishingIdeal S x).mpr (fun g => hx g.val g.property)
  exact TauCeti.eq_of_forall_algHom_apply_eq (k := k) (K := k) fun g =>
    ((hmem (toConv g)).mp (hall (toConv g)) x hxI).trans (map_zero g).symm

section FiniteJets

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [_root_.HopfAlgebra k A]
  [Algebra.Smooth k A]

local notation "J" => HopfAlgebra.jetHopfAlgebra k A
local notation "π" => HopfAlgebra.jetTruncation k A
local notation "proj" => HopfAlgebra.jetProjection k A k

/-- For the represented finite jet groups, the induction step from X l.5635–5637
reduces to inclusion of the successive congruence kernel in the closed cuff subgroup.
Smoothness gives reducedness of the upper jet coordinate algebra. -/
theorem cuffJetDensity_step (n : ℕ) (S : Subgroup (WithConv (J (n + 1) →ₐ[k] k)))
    (dense : ∀ b : J n, (∀ g ∈ S, g.ofConv (π n b) = 0) → b = 0)
    (kernel : ∀ g : WithConv (J (n + 1) →ₐ[k] k), BialgHom.mapDomain (π n) g = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal S, g.ofConv x = 0)
    (x : J (n + 1)) (hx : ∀ g ∈ S, g.ofConv x = 0) : x = 0 := by
  let : IsReduced (J (n + 1)) := TauCeti.isReduced_of_smooth k (J (n + 1))
  exact cuffDensity_of_reduction_and_kernel (_root_.CommHopfAlgCat.ofHom (π n)) S
    dense kernel x hx

/-- Starting at the constant group, containment of the successive kernels
in the closures of the compatible cuff subgroups gives density at every finite
stage (X l.5620–5644). Index `n` denotes reduction modulo `X ^ (n + 1)`. -/
theorem cuffJetDensity_of_kernels
    (S : ∀ n : ℕ, Subgroup (WithConv (J (n + 1) →ₐ[k] k)))
    (trunc : ∀ n, (S (n + 1)).map (BialgHom.mapDomain (π (n + 1))) = S n)
    (constant : ∀ x : J 1, (∀ g ∈ S 0, g.ofConv x = 0) → x = 0)
    (kernel : ∀ n (g : WithConv (J (n + 2) →ₐ[k] k)),
      BialgHom.mapDomain (π (n + 1)) g = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (S (n + 1)), g.ofConv x = 0) :
    ∀ n (x : J (n + 1)), (∀ g ∈ S n, g.ofConv x = 0) → x = 0 := by
  intro n
  induction n with
  | zero => exact constant
  | succ n ih =>
    refine cuffJetDensity_step (n + 1) (S (n + 1)) ?_ (kernel n)
    refine fun b hb => ih b fun g hg => ?_
    obtain ⟨q, hq, rfl⟩ := (trunc n).symm ▸ hg
    exact (BialgHom.mapDomain_apply_apply _ _ _).trans (hb q hq)

/-- Apply the finite-jet induction to the two projected holonomies of a cuff pair.
The same holonomies generate the subgroup at each stage (X l.5615–5644). -/
theorem cuffJetPairDensity_of_kernels (a b : WithConv (A →ₐ[k] k⟦X⟧))
    (constant : ∀ x : J 1, (∀ g ∈ Subgroup.closure {proj 1 a, proj 1 b}, g.ofConv x = 0) →
      x = 0)
    (kernel : ∀ n : ℕ, ∀ g : WithConv (J (n + 2) →ₐ[k] k),
      BialgHom.mapDomain (π (n + 1)) g = 1 →
      ∀ x ∈ HopfIdeal.vanishingIdeal (Subgroup.closure {proj (n + 2) a, proj (n + 2) b}),
        g.ofConv x = 0) :
    ∀ n : ℕ, ∀ x : J (n + 1),
      (∀ g ∈ Subgroup.closure {proj (n + 1) a, proj (n + 1) b}, g.ofConv x = 0) → x = 0 := by
  refine cuffJetDensity_of_kernels (fun n => Subgroup.closure {proj (n + 1) a, proj (n + 1) b})
    ?_ constant kernel
  intro n
  simp only [MonoidHom.map_closure, Set.image_insert_eq, Set.image_singleton,
    HopfAlgebra.mapDomain_jetTruncation_jetProjection]

end FiniteJets

end ExoticS4.Handles
