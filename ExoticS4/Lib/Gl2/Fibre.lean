/-
The fibre `T = 0` of the arc category: Khovanov's arc category, the undeformed theory of paper F
(F l.1196-1200).
-/
module

public import ExoticS4.Lib.Gl2.Free
public import Mathlib.CategoryTheory.Quotient.Linear

/-!
# The fibre at `T = 0`

`Arc P k O` is a category over `A = k[T]`: `T` acts on every `Hom` by multiplication with the
constant function `tee`, and composition is `T`-bilinear. "The fibers at `T = 0, 1` are the
undeformed theory `B` and Lee's deformation" (F l.1198-1199). The fibre at `T = 0` is the
quotient category `Arc₀ P k O` of `Arc P k O` by the morphisms divisible by `T`:
`Hom₀(a, b) = Hom(a, b) / T · Hom(a, b)`.

`Arc₀.map_eq_zero_iff` identifies the kernel of the quotient map on each `Hom`, and
`Arc₀.dotted₀_basis` shows that, for `T` transcendental, the classes of the dotted generators
`b_S` form a `k`-basis of `Hom₀`: `Hom₀(z_a, z_b) = (k[X]/X²)^{⊗ c(a,b)}` (F l.1206-1211).
-/

@[expose] public section

namespace ExoticS4.Gl2

open Equiv CategoryTheory

variable {O : Type*} [Fintype O] {R : Type*} [CommRing R] [Invertible (2 : R)]
  {k : Type*} [CommRing k] [Algebra k R]

namespace Pigments

variable (P : Pigments R)

variable (k) in
/-- The morphisms divisible by `T`: the submodule `T · λ_π 𝔸`. -/
noncomputable def teeSub (π : Perm O) : Submodule k (ColFun O R) :=
  (P.homSub k π).map (LinearMap.mulLeft k P.tee)

theorem mem_teeSub {π : Perm O} {f : ColFun O R} :
    f ∈ P.teeSub k π ↔ ∃ g ∈ P.homSub k π, P.tee * g = f := by
  rw [teeSub, Submodule.mem_map]
  rfl

theorem tee_mul_mem {π : Perm O} {f : ColFun O R} (hf : f ∈ P.homSub k π) :
    P.tee * f ∈ P.homSub k π := by
  obtain ⟨a, ha, rfl⟩ := P.mem_homSub.1 hf
  exact P.mem_homSub.2 ⟨P.tee * a, mul_mem P.tee_mem ha, by ring⟩

theorem teeSub_le (π : Perm O) : P.teeSub k π ≤ P.homSub k π := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := P.mem_teeSub.1 hf
  exact P.tee_mul_mem hg

theorem teeSub_mul_mem_left {ρ τ : Perm O} {f g : ColFun O R} (hf : f ∈ P.teeSub k ρ)
    (hg : g ∈ P.homSub k τ) : f * g * P.theta ∈ P.teeSub k (τ * ρ) := by
  obtain ⟨f', hf', rfl⟩ := P.mem_teeSub.1 hf
  exact P.mem_teeSub.2 ⟨_, P.mul_mul_theta_mem hf' hg, by ring⟩

theorem teeSub_mul_mem_right {ρ τ : Perm O} {f g : ColFun O R} (hf : f ∈ P.homSub k ρ)
    (hg : g ∈ P.teeSub k τ) : f * g * P.theta ∈ P.teeSub k (τ * ρ) := by
  obtain ⟨g', hg', rfl⟩ := P.mem_teeSub.1 hg
  exact P.mem_teeSub.2 ⟨_, P.mul_mul_theta_mem hf hg', by ring⟩

end Pigments

namespace Arc

variable {P : Pigments R}

/-- Two morphisms of the arc category are congruent modulo `T`. -/
def teeRel : HomRel (Arc P k O) := fun a b f g =>
  f.val - g.val ∈ P.teeSub k (b.perm⁻¹ * a.perm)

instance : Congruence (teeRel (P := P) (k := k) (O := O)) where
  equivalence :=
    { refl := fun f => by simp [teeRel]
      symm := fun {f g} h => by
        have := neg_mem h
        rwa [neg_sub] at this
      trans := fun {f g h} h₁ h₂ => by
        have := add_mem h₁ h₂
        rwa [sub_add_sub_cancel] at this }
  comp_left {a b c} f g g' h := by
    have := P.teeSub_mul_mem_right f.property h
    rw [mul_assoc, mul_inv_cancel_left] at this
    change f.val * g.val * P.theta - f.val * g'.val * P.theta ∈ _
    convert this using 1
    ring
  comp_right {a b c} f f' g h := by
    have := P.teeSub_mul_mem_left h g.property
    rw [mul_assoc, mul_inv_cancel_left] at this
    change f.val * g.val * P.theta - f'.val * g.val * P.theta ∈ _
    convert this using 1
    ring

theorem teeRel_add ⦃a b : Arc P k O⦄ (f₁ f₂ g₁ g₂ : a ⟶ b) (hf : teeRel f₁ f₂)
    (hg : teeRel g₁ g₂) : teeRel (f₁ + g₁) (f₂ + g₂) := by
  have := add_mem hf hg
  change f₁.val + g₁.val - (f₂.val + g₂.val) ∈ _
  convert this using 1
  ring

theorem teeRel_smul (r : k) ⦃a b : Arc P k O⦄ (f₁ f₂ : a ⟶ b) (hf : teeRel f₁ f₂) :
    teeRel (r • f₁) (r • f₂) := by
  have := Submodule.smul_mem _ r hf
  change r • f₁.val - r • f₂.val ∈ _
  rwa [← smul_sub]

end Arc

/-- **Khovanov's arc category**: the fibre at `T = 0` of the arc category (F l.1196-1200). -/
abbrev Arc₀ (P : Pigments R) (k : Type*) [CommRing k] [Algebra k R] (O : Type*) [Fintype O] :
    Type _ :=
  Quotient (Arc.teeRel (P := P) (k := k) (O := O))

namespace Arc₀

variable {P : Pigments R}

noncomputable instance : Preadditive (Arc₀ P k O) := Quotient.preadditive _ Arc.teeRel_add

instance : (Quotient.functor (Arc.teeRel (P := P) (k := k) (O := O))).Additive :=
  Quotient.functor_additive _ Arc.teeRel_add

noncomputable instance : Linear k (Arc₀ P k O) := Quotient.linear k _ Arc.teeRel_smul

instance : (Quotient.functor (Arc.teeRel (P := P) (k := k) (O := O))).Linear k :=
  Quotient.linear_functor k _ Arc.teeRel_smul

/-- The reduction functor modulo `T`. -/
noncomputable abbrev reduce (P : Pigments R) (k : Type*) [CommRing k] [Algebra k R] (O : Type*)
    [Fintype O] : Arc P k O ⥤ Arc₀ P k O := Quotient.functor Arc.teeRel

/-- A morphism reduces to zero exactly when it is divisible by `T`. -/
theorem map_eq_zero_iff {a b : Arc P k O} (f : a ⟶ b) :
    (reduce P k O).map f = 0 ↔ f.val ∈ P.teeSub k (b.perm⁻¹ * a.perm) := by
  rw [← (reduce P k O).map_zero, Quotient.functor_map_eq_iff]
  change f.val - 0 ∈ _ ↔ _
  rw [sub_zero]

theorem map_surjective {a b : Arc P k O} :
    Function.Surjective ((reduce P k O).map : (a ⟶ b) → _) :=
  (reduce P k O).map_surjective

/-- The reduction modulo `T` on a `Hom`, as a linear map. -/
noncomputable abbrev reduceHom (a b : Arc P k O) :
    (a ⟶ b) →ₗ[k] ((reduce P k O).obj a ⟶ (reduce P k O).obj b) :=
  (reduce P k O).mapLinearMap k

/-- Multiplication by `T` on a `Hom`. -/
noncomputable def teeMul (a b : Arc P k O) : (a ⟶ b) →ₗ[k] (a ⟶ b) :=
  (LinearMap.mulLeft k P.tee).restrict fun _ hf => P.tee_mul_mem hf

theorem teeMul_val {a b : Arc P k O} (f : a ⟶ b) : (teeMul a b f).val = P.tee * f.val := rfl

theorem reduceHom_teeMul {a b : Arc P k O} (f : a ⟶ b) : reduceHom a b (teeMul a b f) = 0 :=
  (map_eq_zero_iff _).2 (P.mem_teeSub.2 ⟨f.val, f.property, rfl⟩)

theorem exists_teeMul_of_reduceHom_eq_zero {a b : Arc P k O} {f : a ⟶ b}
    (h : reduceHom a b f = 0) : ∃ g : a ⟶ b, teeMul a b g = f := by
  obtain ⟨g, hg, hfg⟩ := P.mem_teeSub.1 ((map_eq_zero_iff f).1 h)
  exact ⟨⟨g, hg⟩, Subtype.ext hfg⟩

section Basis

variable (hT : Transcendental k P.teeVal) (a b : Arc P k O)

/-- The `k`-basis `T^j b_S` of `Hom(a, b)`. -/
noncomputable abbrev homBasis :
    Module.Basis (ℕ × Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) k (a ⟶ b) :=
  P.homBasis hT (b.perm⁻¹ * a.perm)

theorem teeMul_homBasis (x : ℕ × Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    teeMul a b (homBasis hT a b x) = homBasis hT a b (x.1 + 1, x.2) := by
  refine Subtype.ext ?_
  rw [teeMul_val, P.homBasis_apply, P.homBasis_apply, pow_succ]
  ring

/-- The coordinate of an undotted-`T` generator vanishes on multiples of `T`. -/
theorem coord_teeMul (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))))
    (g : a ⟶ b) : (homBasis hT a b).coord (0, S) (teeMul a b g) = 0 := by
  classical
  have h : (homBasis hT a b).coord (0, S) ∘ₗ teeMul a b = 0 := by
    refine (homBasis hT a b).ext fun x => ?_
    rw [LinearMap.comp_apply, teeMul_homBasis, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, if_neg (by simp), LinearMap.zero_apply]
  exact LinearMap.congr_fun h g

/-- The class modulo `T` of the dotted generator `b_S`. -/
noncomputable def dotted₀ (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    (reduce P k O).obj a ⟶ (reduce P k O).obj b :=
  reduceHom a b (homBasis hT a b (0, S))

theorem linearIndependent_dotted₀ : LinearIndependent k (dotted₀ hT a b) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg S₀ hS₀
  simp only [dotted₀, ← map_smul, ← map_sum] at hg
  obtain ⟨f, hf⟩ := exists_teeMul_of_reduceHom_eq_zero hg
  have h := congrArg ((homBasis hT a b).coord (0, S₀)) hf
  rw [coord_teeMul, map_sum] at h
  simp only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, smul_eq_mul,
    Finsupp.single_apply, Prod.mk.injEq, true_and, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', hS₀, if_true] at h
  exact h.symm

theorem span_dotted₀ : Submodule.span k (Set.range (dotted₀ hT a b)) = ⊤ := by
  rw [eq_top_iff]
  rintro φ -
  obtain ⟨f, rfl⟩ := map_surjective φ
  change reduceHom a b f ∈ _
  rw [← (homBasis hT a b).linearCombination_repr f, Finsupp.linearCombination_apply,
    map_finsuppSum]
  refine Submodule.sum_mem _ fun x _ => ?_
  change reduceHom a b (_ • homBasis hT a b x) ∈ _
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨j, S⟩ := x
  cases j with
  | zero => exact Submodule.subset_span ⟨S, rfl⟩
  | succ j =>
    rw [← teeMul_homBasis hT a b (j, S), reduceHom_teeMul]
    exact zero_mem _

/-- **Lemma F:2.2 at `T = 0`.** The classes of the dotted generators `b_S`, `S` a set of circles
of `a ∪ b̄`, form a `k`-basis of `Hom₀(a, b)`: `Hom₀(z_a, z_b) = (k[X]/X²)^{⊗ c(a,b)}`
(F l.1206-1211). -/
noncomputable def dotted₀Basis :
    Module.Basis (Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) k
      ((reduce P k O).obj a ⟶ (reduce P k O).obj b) :=
  Module.Basis.mk (linearIndependent_dotted₀ hT a b) (span_dotted₀ hT a b).ge

end Basis

end Arc₀

end ExoticS4.Gl2
