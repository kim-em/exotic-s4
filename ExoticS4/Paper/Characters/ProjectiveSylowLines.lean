module

public import Mathlib.GroupTheory.Sylow
public import ExoticS4.Paper.Characters.ProjectiveFixedPoints
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# The projective line as a Sylow space

We identify the points of the projective line with the Sylow subgroups in the
defining characteristic. This realization makes the permutation induced by
an abstract automorphism visible in the standard projective action.
-/

public noncomputable section

open scoped Pointwise LinearAlgebra.Projectivization

namespace ExoticS4.Characters

section SylowAction

variable {p : ℕ} {G X : Type*} [Group G] [MulAction G X]

private def fixes (P : Subgroup G) (x : X) : Prop :=
  ∀ a ∈ P, a • x = x

private theorem fixes_smul_iff (g : G) (P : Sylow p G) (x : X) :
    fixes (↑(g • P) : Subgroup G) (g • x) ↔ fixes (↑P : Subgroup G) x := by
  have move (a : G) : MulAut.conj g a • (g • x) = g • (a • x) := by
    simp [MulAut.conj_apply, smul_smul, mul_assoc]
  constructor
  · intro h a ha
    apply (MulAction.injective g)
    change g • (a • x) = g • x
    rw [← move]
    apply h
    change MulAut.conj g a ∈ ((g • P : Sylow p G) : Set G)
    rw [Sylow.coe_smul]
    exact ⟨a, ha, rfl⟩
  · intro h a ha
    change a ∈ ((g • P : Sylow p G) : Set G) at ha
    rw [Sylow.coe_smul] at ha
    obtain ⟨u, hu, rfl⟩ := ha
    change MulAut.conj g u • (g • x) = g • x
    rw [move, h u hu]

variable [Fact p.Prime] [Finite G] [MulAction.IsPretransitive G X]

/-- If one point has a unique maximal p-subgroup in its stabilizer, and that
subgroup fixes only that point, the Sylow conjugation action is the original
transitive action. The prime-to-p size ensures every p-subgroup fixes a point. -/
theorem exists_equivariant_sylowEquiv (hcard : ¬ p ∣ Nat.card X)
    (x₀ : X) (U : Subgroup G) (hU : IsPGroup p U)
    (hfix : ∀ x : X, (∀ a ∈ U, a • x = x) ↔ x = x₀)
    (hstab : ∀ P : Subgroup G, IsPGroup p P → (∀ a ∈ P, a • x₀ = x₀) → P ≤ U) :
    ∃ e : Sylow p G ≃ X, ∀ (g : G) (P : Sylow p G), e (g • P) = g • e P := by
  classical
  have hpoint (P : Subgroup G) (hP : IsPGroup p P) : ∃ x : X, fixes P x := by
    obtain ⟨x, hx⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card X hcard
    exact ⟨x, fun a ha => hx ⟨a, ha⟩⟩
  let S : Sylow p G :=
    ⟨U, hU, fun P hP hUP => by
      obtain ⟨x, hx⟩ := hpoint P hP
      have he : x = x₀ := (hfix x).1 fun a ha => hx a (hUP ha)
      exact hstab P hP (he ▸ hx)⟩
  have hS (x : X) : fixes (↑S : Subgroup G) x ↔ x = x₀ := hfix x
  have huniq (P : Sylow p G) : ∃! x : X, fixes (↑P : Subgroup G) x := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G S P
    refine ⟨g • x₀, (fixes_smul_iff _ _ _).2 ((hS _).2 rfl), ?_⟩
    intro x hx
    have hh : fixes (↑(g • S) : Subgroup G) (g • (g⁻¹ • x)) := by simpa using hx
    have h := (hS (g⁻¹ • x)).1 ((fixes_smul_iff _ _ _).1 hh)
    simpa using congrArg (g • ·) h
  let f (P : Sylow p G) : X := Classical.choose (huniq P)
  have hf (P : Sylow p G) : fixes (↑P : Subgroup G) (f P) :=
    (Classical.choose_spec (huniq P)).1
  have hu (P : Sylow p G) (y : X) : fixes (↑P : Subgroup G) y → y = f P :=
    (Classical.choose_spec (huniq P)).2 y
  have heq (g : G) (P : Sylow p G) : f (g • P) = g • f P :=
    (hu (g • P) _ ((fixes_smul_iff _ _ _).2 (hf P))).symm
  have hS' : f S = x₀ := (hS _).1 (hf S)
  have hat (P : Sylow p G) (hp : f P = x₀) : P = S := by
    apply Sylow.ext
    symm
    apply P.maximal_isPGroup.eq_of_ge hU
    exact hstab P P.isPGroup (hp ▸ hf P)
  have hinj : Function.Injective f := by
    intro P Q h
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (f P) x₀
    have hp := hat (g • P) ((heq _ _).trans hg)
    have hq := hat (g • Q) (by rwa [heq, ← h])
    exact (MulAction.injective g) (hp.trans hq.symm)
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G x₀ x
    exact ⟨g • S, by rw [heq, hS', hg]⟩
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, heq⟩

end SylowAction

namespace ProjectiveSylowLines

open Matrix

variable {F : Type*} [Field F]

open ProjectiveLine

local notation "PSL" => ProjectiveSpecialLinearGroup (Fin 2) F
local notation "Line" => ℙ F (Fin 2 → F)

variable {p : ℕ} [Fact p.Prime] [CharP F p]

omit [Fact p.Prime] in
private theorem translations_isPGroup : IsPGroup p (translation F).range := by
  refine IsPGroup.of_surjective ?_ (translation F).rangeRestrict
    (MonoidHom.rangeRestrict_surjective _)
  intro x
  refine ⟨1, ?_⟩
  rw [pow_one]
  change p • x.toAdd = 0
  simp [nsmul_eq_mul]

private theorem translations_fixed_iff (x : Line) :
    (∀ a ∈ (translation F).range, a • x = x) ↔ x = infinity F := by
  constructor
  · intro h
    exact (translation_smul_eq_iff one_ne_zero x).1 (h _ ⟨Multiplicative.ofAdd 1, rfl⟩)
  · rintro rfl _ ⟨a, rfl⟩
    exact translation_smul_infinity a.toAdd

private theorem pSubgroup_le_translations_of_fixes_infinity (P : Subgroup PSL)
    (hP : IsPGroup p P) (hfix : ∀ a ∈ P, a • infinity F = infinity F) :
    P ≤ (translation F).range := by
  intro a ha
  let g : MulAction.stabilizer PSL (infinity F) := ⟨a, hfix a ha⟩
  obtain ⟨k, hk⟩ := hP ⟨a, ha⟩
  have hg : g ^ (p ^ k) = 1 := Subtype.ext (congrArg (fun x : P => (x : PSL)) hk)
  have hm : multiplier F g = 1 := by
    apply Units.ext
    apply (iterateFrobenius F p k).injective
    simpa [iterateFrobenius_def] using
      congrArg (fun x : MulAction.stabilizer PSL (infinity F) => ((multiplier F x : Fˣ) : F)) hg
  obtain ⟨x, hx⟩ := (multiplier_eq_one_iff g).1 hm
  exact ⟨Multiplicative.ofAdd x, hx.symm⟩

/-- In defining characteristic, the projective action of `PSL₂(F)` is
equivalent to its conjugation action on the Sylow subgroups. -/
theorem exists_equivariant_projectiveSylowLines [Finite F] :
    ∃ e : Sylow p PSL ≃ (ℙ F (Fin 2 → F)), ∀ (g : PSL) (P : Sylow p PSL), e (g • P) = g • e P := by
  have hcard : ¬ p ∣ Nat.card Line := by
    rw [Projectivization.card_of_finrank_two F _ (by simp),
      ← Nat.dvd_add_iff_right (dvd_card_field (K := F) (p := p))]
    exact (Fact.out : p.Prime).not_dvd_one
  exact exists_equivariant_sylowEquiv hcard (infinity F) _ translations_isPGroup
    translations_fixed_iff pSubgroup_le_translations_of_fixes_infinity

/-- An abstract automorphism of the finite projective special linear group
acts on the projective line by transporting the Sylow subgroups. -/
theorem exists_equivariant_projectivePermutation [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (a : MulAut PSL) :
    ∃ τ : Equiv.Perm (ℙ F (Fin 2 → F)), ∀ (g : PSL) (x : ℙ F (Fin 2 → F)),
      τ (g • x) = a g • τ x := by
  obtain ⟨e, he⟩ := exists_equivariant_projectiveSylowLines (F := F) (p := p)
  let A : Equiv.Perm (Sylow p PSL) := MulAction.toPerm a
  refine ⟨e.symm.trans (A.trans e), ?_⟩
  intro g x
  obtain ⟨P, rfl⟩ := e.surjective x
  have hc : a * MulAut.conj g = MulAut.conj (a g) * a := by
    ext y
    simp [MulAut.conj_apply, map_mul, map_inv, MulAut.mul_apply]
  have hs : a • (g • P) = (a g) • (a • P) := by
    rw [Sylow.smul_def (g := g), Sylow.smul_def (g := a g), ← mul_smul, ← mul_smul, hc]
  change e (a • e.symm (g • e P)) = a g • e (a • e.symm (e P))
  rw [← he g P, e.symm_apply_apply, e.symm_apply_apply, hs, he]

end ProjectiveSylowLines

end ExoticS4.Characters
