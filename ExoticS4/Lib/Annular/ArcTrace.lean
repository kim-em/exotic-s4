module

public import ExoticS4.Lib.Annular.Normalization
public import ExoticS4.Lib.Annular.CocenterFlip
public import ExoticS4.Lib.Strict.DotAlgebra
public import ExoticS4.Lib.Homological.Hochschild.Evaluation

/-!
# Cyclic disk trace, Euler derivation, and `HH₁` residue detector

This file formalizes the first three components of `blueprint/spikes/T-annular-defect.md`
(paper X, Lemma 7.4, lines 4399–4470):

1. **Degree-one characterization in `Arc₀`**: `Arc₀.degree a b S = 1` holds if and only if
   `S = ∅` and `b.perm⁻¹ * a.perm` is a transposition `Equiv.swap p q` with `p ≠ q`.
2. **All-arity cyclic disk trace `arcTrace`**: for any fixed foot `e : O`, the coordinate of
   the single dot at `e` in `Arc₀.dotted₀Basis` defines a `k`-linear functional on `End₀(a)`
   supported in quantum degree `2` that is cyclic on all opposite `Arc₀` morphisms.
3. **Euler derivation and residue `HH₁` detector**: the quantum-weight Euler derivation
   `Arc₀.euler` (multiplying degree `q` by `q / 2`) pairs with `arcTrace` to produce a cocycle
   functional `residueDetector` on `Hochschild.complex (matchingDisk hT r)`, descending to
   cohomology `residueDetectorH` and proving `[1_a[dot₀ a e]] ≠ 0` in `HH₁` (`Hdeg (-1) 2`)
   for every arity `m`, matching `a`, and foot `e`.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Gl2

open CategoryTheory Equiv

/-! ### Part 1: Degree-1 characterization and dot naturality in `Arc₀` -/

section DegreeOne

variable {O : Type*}

private theorem zpow_apply_eq_self_of_apply_eq_self {π : Perm O} {x : O} (hx : π x = x) :
    ∀ n : ℤ, (π ^ n) x = x := by
  intro n
  have hinv : π⁻¹ x = x := Perm.inv_eq_iff_eq.mpr hx.symm
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Perm.mul_apply, hx, ih]
  | pred n ih => rw [zpow_sub_one, Perm.mul_apply, hinv, ih]

open Classical in
/-- A permutation whose number of cycles is `|O| - 1` is a transposition. -/
theorem perm_eq_swap_of_circles_add_one [Fintype O] [DecidableEq O] (π : Perm O)
    (h : Fintype.card (Quotient (Perm.SameCycle.setoid π)) + 1 = Fintype.card O) :
    ∃ p q : O, p ≠ q ∧ π = Equiv.swap p q := by
  let qmk : O → Quotient (Perm.SameCycle.setoid π) := Quotient.mk _
  let fib (c : Quotient (Perm.SameCycle.setoid π)) : Finset O :=
    Finset.univ.filter fun x => qmk x = c
  have hpos : ∀ c, 1 ≤ (fib c).card := by
    intro c
    obtain ⟨x, hx⟩ := Quotient.mk_surjective c
    exact Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩⟩
  have hsum_fib : ∑ c, (fib c).card = Fintype.card O := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := qmk) (s := Finset.univ)
      (t := Finset.univ) (fun x _ => Finset.mem_univ (qmk x))
    simpa [fib] using h1.symm
  have hsum_sub : ∑ c, ((fib c).card - 1) = 1 := by
    have hadd : ∑ c, ((fib c).card - 1) + ∑ _c : Quotient (Perm.SameCycle.setoid π), 1 =
        ∑ c, (fib c).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => Nat.sub_add_cancel (hpos c)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hsum_fib] at hadd
    omega
  obtain ⟨c₀, -, hc₀_ne⟩ : ∃ c₀ ∈ (Finset.univ : Finset _), (fib c₀).card - 1 ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum_sub]; exact one_ne_zero)
  have herase : ((fib c₀).card - 1) + ∑ c ∈ Finset.univ.erase c₀, ((fib c).card - 1) = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun c => (fib c).card - 1) (Finset.mem_univ c₀),
      hsum_sub]
  have hc₀_card : (fib c₀).card = 2 := by
    have := hpos c₀
    omega
  have hother_card : ∀ c, c ≠ c₀ → (fib c).card = 1 := by
    intro c hc
    have hzero : ∑ d ∈ Finset.univ.erase c₀, ((fib d).card - 1) = 0 := by omega
    have hmem : c ∈ Finset.univ.erase c₀ := Finset.mem_erase.2 ⟨hc, Finset.mem_univ c⟩
    have hc0 : (fib c).card - 1 = 0 := (Finset.sum_eq_zero_iff.1 hzero) c hmem
    have := hpos c
    omega
  obtain ⟨p, q, hpq, hfib0⟩ := Finset.card_eq_two.1 hc₀_card
  have hp_mem : p ∈ fib c₀ := by rw [hfib0]; simp
  have hq_mem : q ∈ fib c₀ := by rw [hfib0]; simp
  have hqp : qmk p = c₀ := (Finset.mem_filter.1 hp_mem).2
  have hqq : qmk q = c₀ := (Finset.mem_filter.1 hq_mem).2
  have hsc : π.SameCycle p q := Quotient.exact (s := Perm.SameCycle.setoid π) (hqp.trans hqq.symm)
  have hq_apply : ∀ x : O, qmk (π x) = qmk x := fun x =>
    Quotient.sound (s := Perm.SameCycle.setoid π) ((Perm.SameCycle.refl π x).apply_left)
  refine ⟨p, q, hpq, Equiv.ext fun x => ?_⟩
  by_cases hxp : x = p
  · subst hxp
    have hmem : π x ∈ ({x, q} : Finset O) := by
      rw [← hfib0]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hq_apply x).trans hqp⟩
    rcases Finset.mem_insert.1 hmem with h1 | h2
    · obtain ⟨n, hn⟩ := hsc
      exact absurd (hn.symm.trans (zpow_apply_eq_self_of_apply_eq_self h1 n)).symm hpq
    · rw [Finset.mem_singleton.1 h2, Equiv.swap_apply_left]
  · by_cases hxq : x = q
    · subst hxq
      have hmem : π x ∈ ({p, x} : Finset O) := by
        rw [← hfib0]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hq_apply x).trans hqq⟩
      rcases Finset.mem_insert.1 hmem with h1 | h2
      · rw [h1, Equiv.swap_apply_right]
      · obtain ⟨n, hn⟩ := hsc.symm
        exact absurd (hn.symm.trans (zpow_apply_eq_self_of_apply_eq_self
          (Finset.mem_singleton.1 h2) n)) hpq
    · have hne : qmk x ≠ c₀ := by
        intro heq
        have hmem : x ∈ ({p, q} : Finset O) := by
          rw [← hfib0]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ x, heq⟩
        rcases Finset.mem_insert.1 hmem with h1 | h2
        · exact hxp h1
        · exact hxq (Finset.mem_singleton.1 h2)
      have hle : (fib (qmk x)).card ≤ 1 := le_of_eq (hother_card (qmk x) hne)
      have h1 : π x ∈ fib (qmk x) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq_apply x⟩
      have h2 : x ∈ fib (qmk x) := Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
      rw [Finset.card_le_one.1 hle (π x) h1 x h2, Equiv.swap_apply_of_ne_of_ne hxp hxq]

end DegreeOne

namespace Arc

variable {O R k : Type} [Fintype O] [CommRing R] [Invertible (2 : R)]
  [CommRing k] [Algebra k R] {P : Pigments R}

/-- Precomposing with a dot multiplies the underlying function by `P.dot p`. -/
theorem dotEnd_comp_val {a b : Arc P k O} (p : O) (f : a ⟶ b) :
    (dotEnd a p ≫ f).val = P.dot p * f.val := by
  change (P.lam 1 * P.dot p) * f.val * P.theta = P.dot p * f.val
  rw [mul_right_comm (P.lam 1 * P.dot p) f.val P.theta, mul_assoc (P.lam 1),
    mul_comm (P.dot p) P.theta, ← mul_assoc (P.lam 1), P.lam_one_mul_theta, one_mul, mul_comm]

/-- Every point dot is natural on all morphisms of `Arc`. -/
theorem dotEnd_natural {a b : Arc P k O} (p : O) (f : a ⟶ b) :
    dotEnd a p ≫ f = f ≫ dotEnd b p :=
  Subtype.ext ((dotEnd_comp_val p f).trans (comp_dotEnd_val f p).symm)

end Arc

namespace Arc₀

variable {O R k : Type} [Fintype O] [CommRing R] [Invertible (2 : R)]
  [CommRing k] [Algebra k R] {P : Pigments R}

omit [Invertible (2 : R)] [CommRing k] [Algebra k R] in
/-- **Degree-one characterization in `Arc₀`**: a dotted basis arrow has quantum degree `1`
if and only if it is undotted and the two permutations differ by a transposition. -/
theorem degree_eq_one_iff [DecidableEq O] (a b : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    degree a b S = 1 ↔ S = ∅ ∧ ∃ p q : O, p ≠ q ∧ b.perm⁻¹ * a.perm = Equiv.swap p q := by
  classical
  constructor
  · intro hd
    have hle : circles a b ≤ Fintype.card O :=
      Fintype.card_le_of_surjective (Quotient.mk _) Quotient.mk_surjective
    have hd' : (Fintype.card O : ℤ) - circles a b + 2 * S.card = 1 := hd
    have hS : S = ∅ := Finset.card_eq_zero.1 (by omega)
    have hc : Fintype.card (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) + 1 =
        Fintype.card O := by
      have heq : Fintype.card (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) =
          circles a b := by
        unfold circles
        exact Fintype.card_congr (Equiv.refl _)
      omega
    exact ⟨hS, perm_eq_swap_of_circles_add_one (b.perm⁻¹ * a.perm) hc⟩
  · rintro ⟨rfl, p, q, hpq, hab⟩
    exact degree_empty_of_swap hab hpq

/-- Every point dot is natural on all morphisms of `Arc₀`. -/
theorem dot₀_natural {a b : Arc P k O} (p : O)
    (f : (reduce P k O).obj a ⟶ (reduce P k O).obj b) :
    dot₀ a p ≫ f = f ≫ dot₀ b p := by
  obtain ⟨f₀, rfl⟩ := map_surjective f
  change (reduce P k O).map (Arc.dotEnd a p) ≫ (reduce P k O).map f₀ =
    (reduce P k O).map f₀ ≫ (reduce P k O).map (Arc.dotEnd b p)
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, Arc.dotEnd_natural]

variable (hT : Transcendental k P.teeVal)

/-- On an endomorphism space, the single dot `dot₀ a p` is the dotted basis element at `{mk p}`. -/
theorem dot₀_eq_dotted₀_singleton (a : Arc P k O) (p : O) :
    dot₀ a p = dotted₀ hT a a {Quotient.mk _ p} := by
  classical
  have hid : dotted₀ hT a a ∅ = 𝟙 ((reduce P k O).obj a) := Annular.dotted_empty_id hT a
  simpa only [hid, Category.id_comp, Finset.notMem_empty, ite_false, Finset.insert_empty] using
    dotted₀_comp_dot₀ hT a a ∅ p

/-- Every single dot has quantum degree `2`. -/
theorem dot₀_mem_homDeg (a : Arc P k O) (p : O) :
    dot₀ a p ∈ homDeg hT a a 2 := by
  rw [dot₀_eq_dotted₀_singleton hT a p]
  exact Submodule.subset_span ⟨⟨{Quotient.mk _ p}, by simp [degree, circles_self]⟩, rfl⟩

include hT in
/-- The square of any point dot vanishes in `Arc₀` (at `T = 0`). -/
theorem dot₀_comp_dot₀ (a : Arc P k O) (p : O) :
    dot₀ a p ≫ dot₀ a p = 0 := by
  classical
  calc
    dot₀ a p ≫ dot₀ a p = dotted₀ hT a a {Quotient.mk _ p} ≫ dot₀ a p := by
      rw [dot₀_eq_dotted₀_singleton hT a p]
    _ = 0 := by rw [dotted₀_comp_dot₀]; simp

/-! ### Part 2: All-arity cyclic disk trace `arcTrace` -/

/-- The cyclic disk trace at a chosen foot `e : O`: the coefficient of the single dot at `e`
in the diagonal dotted basis `Arc₀.dotted₀Basis`, extended by zero outside quantum degree `2`. -/
def arcTrace (e : O) (a : Arc P k O) :
    ((reduce P k O).obj a ⟶ (reduce P k O).obj a) →ₗ[k] k :=
  (dotted₀Basis hT a a).coord {Quotient.mk _ e}

open Classical in
theorem arcTrace_dotted₀ (e : O) (a : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)))) :
    arcTrace hT e a (dotted₀ hT a a S) = if S = {Quotient.mk _ e} then 1 else 0 := by
  have hS : dotted₀ hT a a S = dotted₀Basis hT a a S := (Module.Basis.mk_apply _ _ S).symm
  rw [hS]
  change (dotted₀Basis hT a a).repr (dotted₀Basis hT a a S) {Quotient.mk _ e} = _
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

omit [Fintype O] [Invertible (2 : R)] [CommRing k] [Algebra k R] in
private theorem mk_eq_mk_self_iff (a : Arc P k O) (p e : O) :
    (Quotient.mk (Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)) p =
      Quotient.mk (Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)) e) ↔ p = e := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Quotient.exact (s := Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)) h
    rw [inv_mul_cancel, one_zpow] at hn
    exact hn
  · rintro rfl
    rfl

/-- `arcTrace e` evaluates to `1` on `dot₀ a e` and `0` on `dot₀ a p` for `p ≠ e`. -/
theorem arcTrace_dot₀ [DecidableEq O] (e : O) (a : Arc P k O) (p : O) :
    arcTrace hT e a (dot₀ a p) = if p = e then 1 else 0 := by
  classical
  rw [dot₀_eq_dotted₀_singleton hT a p, arcTrace_dotted₀]
  have hiff : ({Quotient.mk (Perm.SameCycle.setoid (a.perm⁻¹ * a.perm)) p} : Finset _) =
      {Quotient.mk _ e} ↔ p = e := by
    rw [Finset.singleton_inj, mk_eq_mk_self_iff]
  by_cases hpe : p = e
  · rw [ite_eq_left (hiff.2 hpe), ite_eq_left hpe]
  · rw [ite_eq_right (fun h => hpe (hiff.1 h)), ite_eq_right hpe]

@[simp] theorem arcTrace_dot₀_self (e : O) (a : Arc P k O) :
    arcTrace hT e a (dot₀ a e) = 1 := by
  classical
  simp [arcTrace_dot₀]

/-- `arcTrace e` vanishes on every homogeneous part of quantum degree `q ≠ 2`. -/
theorem arcTrace_eq_zero_of_mem_homDeg_ne (e : O) (a : Arc P k O) {q : ℤ} (hq : q ≠ 2)
    {f : (reduce P k O).obj a ⟶ (reduce P k O).obj a} (hf : f ∈ homDeg hT a a q) :
    arcTrace hT e a f = 0 := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨S, hS⟩, rfl⟩ := hx
    rw [arcTrace_dotted₀]
    split_ifs with hSe
    · exfalso
      apply hq
      have hSe' : S = {Quotient.mk _ e} := hSe
      have hdeg : degree a a S = 2 := by
        rw [hSe', degree, circles_self]
        simp
      exact hS.symm.trans hdeg
    · rfl
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

private theorem arcTrace_cyclic_dotted₀ (e : O) (a b : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))))
    (S' : Finset (Quotient (Perm.SameCycle.setoid (a.perm⁻¹ * b.perm)))) :
    arcTrace hT e a (dotted₀ hT a b S ≫ dotted₀ hT b a S') =
      arcTrace hT e b (dotted₀ hT b a S' ≫ dotted₀ hT a b S) := by
  classical
  have hd₁ : 0 ≤ degree a b S := Annular.dotted_degree_nonneg a b S
  have hd₂ : 0 ≤ degree b a S' := Annular.dotted_degree_nonneg b a S'
  by_cases hsum : degree a b S + degree b a S' = 2
  · have hcases : (degree a b S = 0 ∧ degree b a S' = 2) ∨
        (degree a b S = 2 ∧ degree b a S' = 0) ∨
        (degree a b S = 1 ∧ degree b a S' = 1) := by omega
    rcases hcases with ⟨h0, _⟩ | ⟨_, h0⟩ | ⟨h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := (Annular.dotted_degree_zero_iff a b S).1 h0
      rw [Annular.dotted_empty_id hT a, Category.id_comp, Category.comp_id]
    · obtain ⟨rfl, rfl⟩ := (Annular.dotted_degree_zero_iff b a S').1 h0
      rw [Annular.dotted_empty_id hT b, Category.id_comp, Category.comp_id]
    · obtain ⟨rfl, p, q, hpq, hab⟩ := (degree_eq_one_iff a b S).1 h1
      obtain ⟨rfl, -⟩ := (degree_eq_one_iff b a S').1 h2
      have hba : a.perm⁻¹ * b.perm = Equiv.swap p q := by
        simpa using congrArg Inv.inv hab
      rw [opposite_saddles hT hpq hab, opposite_saddles hT hpq hba,
        map_add, map_add, arcTrace_dot₀, arcTrace_dot₀, arcTrace_dot₀, arcTrace_dot₀]
  · have hmem₁ := dotted₀_comp_mem hT a b a S S'
    have hmem₂ := dotted₀_comp_mem hT b a b S' S
    rw [arcTrace_eq_zero_of_mem_homDeg_ne hT e a hsum hmem₁,
      arcTrace_eq_zero_of_mem_homDeg_ne hT e b (by omega) hmem₂]

/-- **All-arity cyclicity of `arcTrace e`**: for any two objects `a, b : Arc P k O` and any
opposite morphisms `f : a ⟶ b`, `g : b ⟶ a` in `Arc₀`, `arcTrace e (f ≫ g) = arcTrace e (g ≫ f)`. -/
theorem arcTrace_cyclic (e : O) (a b : Arc P k O)
    (f : (reduce P k O).obj a ⟶ (reduce P k O).obj b)
    (g : (reduce P k O).obj b ⟶ (reduce P k O).obj a) :
    arcTrace hT e a (f ≫ g) = arcTrace hT e b (g ≫ f) := by
  classical
  let lhs : ((reduce P k O).obj a ⟶ (reduce P k O).obj b) →ₗ[k]
      ((reduce P k O).obj b ⟶ (reduce P k O).obj a) →ₗ[k] k :=
    LinearMap.mk₂ k (fun x y => arcTrace hT e a (x ≫ y))
      (fun x₁ x₂ y => by simp [Preadditive.add_comp])
      (fun r x y => by simp [Linear.smul_comp])
      (fun x y₁ y₂ => by simp [Preadditive.comp_add])
      (fun r x y => by simp [Linear.comp_smul])
  let rhs : ((reduce P k O).obj a ⟶ (reduce P k O).obj b) →ₗ[k]
      ((reduce P k O).obj b ⟶ (reduce P k O).obj a) →ₗ[k] k :=
    LinearMap.mk₂ k (fun x y => arcTrace hT e b (y ≫ x))
      (fun x₁ x₂ y => by simp [Preadditive.comp_add])
      (fun r x y => by simp [Linear.comp_smul])
      (fun x y₁ y₂ => by simp [Preadditive.add_comp])
      (fun r x y => by simp [Linear.smul_comp])
  have heq : lhs = rhs := by
    refine (dotted₀Basis hT a b).ext fun S => (dotted₀Basis hT b a).ext fun S' => ?_
    simp only [dotted₀Basis, Module.Basis.mk_apply]
    exact arcTrace_cyclic_dotted₀ hT e a b S S'
  exact LinearMap.congr_fun (LinearMap.congr_fun heq f) g

/-! ### Part 3a: The Euler derivation on `Arc₀` -/

/-- The quantum-weight Euler derivation on `Arc₀`: multiplies quantum degree `q` by `q / 2`. -/
def euler [Invertible (2 : k)] (a b : Arc P k O) :
    ((reduce P k O).obj a ⟶ (reduce P k O).obj b) →ₗ[k]
      ((reduce P k O).obj a ⟶ (reduce P k O).obj b) :=
  (dotted₀Basis hT a b).constr k fun S =>
    ((degree a b S : k) * ⅟(2 : k)) • dotted₀ hT a b S

theorem euler_dotted₀ [Invertible (2 : k)] (a b : Arc P k O)
    (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm)))) :
    euler hT a b (dotted₀ hT a b S) =
      ((degree a b S : k) * ⅟(2 : k)) • dotted₀ hT a b S := by
  have hS : dotted₀ hT a b S = dotted₀Basis hT a b S := (Module.Basis.mk_apply _ _ S).symm
  rw [hS, euler, Module.Basis.constr_basis, ← hS]

/-- On a homogeneous morphism of quantum degree `q`, `euler` acts by scalar `q / 2`. -/
theorem euler_of_mem_homDeg [Invertible (2 : k)] (a b : Arc P k O) {q : ℤ}
    {f : (reduce P k O).obj a ⟶ (reduce P k O).obj b} (hf : f ∈ homDeg hT a b q) :
    euler hT a b f = ((q : k) * ⅟(2 : k)) • f := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨S, hS⟩, rfl⟩ := hx
    rw [euler_dotted₀, hS]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul r x _ hx => rw [map_smul, hx, smul_comm]

/-- `euler` kills object identities (quantum degree `0`). -/
@[simp] theorem euler_id [Invertible (2 : k)] (a : Arc P k O) :
    euler hT a a (𝟙 ((reduce P k O).obj a)) = 0 := by
  rw [euler_of_mem_homDeg hT a a (id_mem_homDeg hT a)]
  simp

/-- `euler` fixes every single dot (quantum degree `2`). -/
@[simp] theorem euler_dot₀ [Invertible (2 : k)] (a : Arc P k O) (p : O) :
    euler hT a a (dot₀ a p) = dot₀ a p := by
  rw [euler_of_mem_homDeg hT a a (dot₀_mem_homDeg hT a p)]
  simp

/-- **Leibniz rule**: `Arc₀.euler` is a derivation for categorical composition. -/
theorem euler_comp [Invertible (2 : k)] (a b c : Arc P k O)
    (f : (reduce P k O).obj a ⟶ (reduce P k O).obj b)
    (g : (reduce P k O).obj b ⟶ (reduce P k O).obj c) :
    euler hT a c (f ≫ g) = euler hT a b f ≫ g + f ≫ euler hT b c g := by
  let lhs : ((reduce P k O).obj a ⟶ (reduce P k O).obj b) →ₗ[k]
      ((reduce P k O).obj b ⟶ (reduce P k O).obj c) →ₗ[k]
        ((reduce P k O).obj a ⟶ (reduce P k O).obj c) :=
    LinearMap.mk₂ k (fun x y => euler hT a c (x ≫ y))
      (fun x₁ x₂ y => by simp [Preadditive.add_comp])
      (fun r x y => by simp [Linear.smul_comp])
      (fun x y₁ y₂ => by simp [Preadditive.comp_add])
      (fun r x y => by simp [Linear.comp_smul])
  let rhs : ((reduce P k O).obj a ⟶ (reduce P k O).obj b) →ₗ[k]
      ((reduce P k O).obj b ⟶ (reduce P k O).obj c) →ₗ[k]
        ((reduce P k O).obj a ⟶ (reduce P k O).obj c) :=
    LinearMap.mk₂ k (fun x y => euler hT a b x ≫ y + x ≫ euler hT b c y)
      (fun x₁ x₂ y => by simp only [map_add, Preadditive.add_comp]; abel)
      (fun r x y => by simp [Linear.smul_comp, smul_add])
      (fun x y₁ y₂ => by simp only [map_add, Preadditive.comp_add]; abel)
      (fun r x y => by simp [Linear.comp_smul, smul_add])
  have heq : lhs = rhs := by
    refine (dotted₀Basis hT a b).ext fun S => (dotted₀Basis hT b c).ext fun S' => ?_
    simp only [dotted₀Basis, Module.Basis.mk_apply]
    change euler hT a c (dotted₀ hT a b S ≫ dotted₀ hT b c S') =
      euler hT a b (dotted₀ hT a b S) ≫ dotted₀ hT b c S' +
        dotted₀ hT a b S ≫ euler hT b c (dotted₀ hT b c S')
    rw [euler_of_mem_homDeg hT a c (dotted₀_comp_mem hT a b c S S'),
      euler_dotted₀, euler_dotted₀, Linear.smul_comp, Linear.comp_smul, ← add_smul,
      Int.cast_add, add_mul]
  exact LinearMap.congr_fun (LinearMap.congr_fun heq f) g

end Arc₀

/-! ### Part 3b: Naturality of port dots on noncrossing matchings -/

namespace Annular

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [CommRing k] [Algebra k R]
  {P : Pigments R}

/-- The dot on the arc of matching `a` meeting port `i : Fin (2 * m)` (even or odd). -/
def portDot {m : ℕ} (r a : Matching m) (i : Fin (2 * m)) :
    (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
      (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) :=
  Arc₀.dot₀ (Matching.toArc P k r a) (a.evenFoot i)

/-- **Dot migration across all ports**: for every port `i : Fin (2 * m)` (even or odd) and every
matching morphism `f : a ⟶ b` in `Arc₀`, `portDot a i ≫ f = f ≫ portDot b i`. -/
theorem portDot_natural {m : ℕ} (r a b : Matching m) (i : Fin (2 * m))
    (f : (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
      (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r b)) :
    portDot (P := P) (k := k) r a i ≫ f = f ≫ portDot (P := P) (k := k) r b i := by
  by_cases hi : Even i.val
  · have ha : a.evenFoot i = ⟨i, hi⟩ := dite_eq_left hi
    have hb : b.evenFoot i = ⟨i, hi⟩ := dite_eq_left hi
    simpa only [portDot, ha, hb] using Arc₀.dot₀_natural ⟨i, hi⟩ f
  · obtain ⟨f₀, rfl⟩ := Arc₀.map_surjective f
    change (Arc₀.reduce P k _).map (Arc.dotEnd _ (a.evenFoot i)) ≫ (Arc₀.reduce P k _).map f₀ =
      (Arc₀.reduce P k _).map f₀ ≫ (Arc₀.reduce P k _).map (Arc.dotEnd _ (b.evenFoot i))
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    apply congrArg (Arc₀.reduce P k _).map
    apply Subtype.ext
    rw [Arc.dotEnd_comp_val, Arc.comp_dotEnd_val]
    obtain ⟨u, _, hu⟩ := P.mem_homSub.1 f₀.property
    have hperm : (Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm =
        a.evenPerm b := Matching.toArc_perm a b P k r
    have hstep : (a.evenPerm b) (a.evenFoot i) = b.evenFoot i := by
      apply Subtype.ext
      change b.σ (a.σ (a.evenFoot i).val) = (b.evenFoot i).val
      simp only [Matching.evenFoot, dite_eq_right hi, a.σ_σ]
    have hsc : ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm).SameCycle
        (a.evenFoot i) (b.evenFoot i) := ⟨1, by rw [zpow_one, hperm, hstep]⟩
    have hq : Quotient.mk (Perm.SameCycle.setoid
        ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)) (a.evenFoot i) =
      Quotient.mk _ (b.evenFoot i) := Quotient.sound hsc
    have hlam : P.lam ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm) *
        P.dot (a.evenFoot i) =
      P.lam ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm) *
        P.dot (b.evenFoot i) := by
      rw [P.lam_mul_dot _ (a.evenFoot i), hq, ← P.lam_mul_dot _ (b.evenFoot i)]
    rw [← hu]
    calc
      P.dot (a.evenFoot i) * (P.lam _ * u) = (P.lam _ * P.dot (a.evenFoot i)) * u := by ring
      _ = (P.lam _ * P.dot (b.evenFoot i)) * u := by rw [hlam]
      _ = P.dot (b.evenFoot i) * (P.lam _ * u) := by ring

end Annular

end ExoticS4.Gl2

/-! ### Part 3c: Universal Euler `HH₁` detector on `Hochschild.complex` -/

namespace ExoticS4.Hochschild

variable {k : Type} [CommRing k] [Invertible (2 : k)] (C : DGCat k)

/-- Value of the Euler `HH₁` detector on a single cyclic word: `f[g] ↦ (deg(g) / 2) · tr(g ∘ f)`
in length `1`, and `0` in all other bar lengths. -/
def eulerWordVal (tr : ∀ a : C.Obj, (C.Hom a a).V →ₗ[k] k) : Word C → k
  | ⟨a, ⟨b, g, .cons f _ (.nil _)⟩⟩ =>
      ((f.weight : k) * ⅟(2 : k)) * tr a (C.compL a b a g.val f.val)
  | _ => 0

/-- Linear extension of `eulerWordVal` to formal cyclic chains. -/
def eulerDetectorRaw (tr : ∀ a : C.Obj, (C.Hom a a).V →ₗ[k] k) : Raw C →ₗ[k] k :=
  Finsupp.linearCombination k (eulerWordVal C tr)

@[simp] theorem eulerDetectorRaw_single (tr : ∀ a : C.Obj, (C.Hom a a).V →ₗ[k] k)
    (w : Word C) (r : k) :
    eulerDetectorRaw C tr (Finsupp.single w r) = r * eulerWordVal C tr w := by
  simp [eulerDetectorRaw]

private theorem eulerWordVal_of_length_ne_one (tr : ∀ a : C.Obj, (C.Hom a a).V →ₗ[k] k)
    {w : Word C} (hw : w.2.path.length ≠ 1) : eulerWordVal C tr w = 0 := by
  rcases w with ⟨a, b, g, p⟩
  cases p with
  | nil => rfl
  | cons f hf p =>
    cases p with
    | nil => exact (hw rfl).elim
    | cons f' hf' p' => rfl

theorem eulerDetectorRaw_relation (tr : ∀ a : C.Obj, (C.Hom a a).V →ₗ[k] k)
    {x : Raw C} (hx : Relation C x) : eulerDetectorRaw C tr x = 0 := by
  cases hx with
  | coeff_add f g hq p =>
    cases p with
    | nil => simp [cyclic, eulerWordVal]
    | cons h hh p =>
      cases p with
      | nil => simp [cyclic, eulerWordVal, Arrow.add, map_add, mul_add]
      | cons _ _ _ => simp [cyclic, eulerWordVal]
  | coeff_smul r f p =>
    cases p with
    | nil => simp [cyclic, eulerWordVal]
    | cons h hh p =>
      cases p with
      | nil => simp [cyclic, eulerWordVal, Arrow.smul, mul_left_comm]
      | cons _ _ _ => simp [cyclic, eulerWordVal]
  | bar_add g p f f' hq hf hf' s =>
    cases p with
    | nil =>
      cases s with
      | nil =>
        simp [barSlot, cyclic, Path.append, eulerWordVal, Arrow.add, hq, map_add, mul_add]
      | cons _ _ _ => simp [barSlot, cyclic, Path.append, eulerWordVal]
    | cons x hx p =>
      have h1 : (barSlot C g (.cons x hx p) (f.add f' hq) hf s).2.path.length ≠ 1 := by
        simp [barSlot, cyclic, Hochschild.Path.length]; omega
      have h2 : (barSlot C g (.cons x hx p) f hf s).2.path.length ≠ 1 := by
        simp [barSlot, cyclic, Hochschild.Path.length]; omega
      have h3 : (barSlot C g (.cons x hx p) f' hf' s).2.path.length ≠ 1 := by
        simp [barSlot, cyclic, Hochschild.Path.length]; omega
      simp [eulerWordVal_of_length_ne_one C tr h1, eulerWordVal_of_length_ne_one C tr h2,
        eulerWordVal_of_length_ne_one C tr h3]
  | bar_smul r g p f hf s =>
    cases p with
    | nil =>
      cases s with
      | nil =>
        simp [barSlot, cyclic, Path.append, eulerWordVal, Arrow.smul, mul_left_comm]
      | cons _ _ _ => simp [barSlot, cyclic, Path.append, eulerWordVal]
    | cons x hx p =>
      have h1 : (barSlot C g (.cons x hx p) (f.smul r) hf s).2.path.length ≠ 1 := by
        simp [barSlot, cyclic, Hochschild.Path.length]; omega
      have h2 : (barSlot C g (.cons x hx p) f hf s).2.path.length ≠ 1 := by
        simp [barSlot, cyclic, Hochschild.Path.length]; omega
      simp [eulerWordVal_of_length_ne_one C tr h1, eulerWordVal_of_length_ne_one C tr h2]

/-- The Euler `HH₁` detector on positive cyclic tensor chains. -/
def eulerDetector (tr : ∀ a : C.Obj, (C.Hom a a).V →ₗ[k] k) : Chains C →ₗ[k] k :=
  lift C (eulerDetectorRaw C tr) (fun _ hx => eulerDetectorRaw_relation C tr hx)

@[simp] theorem eulerDetector_tensor (tr : ∀ a : C.Obj, (C.Hom a a).V →ₗ[k] k) (w : Word C) :
    eulerDetector C tr (tensor C w) = eulerWordVal C tr w := by
  change eulerDetectorRaw C tr (Finsupp.single w 1) = _
  simp

omit [Invertible (2 : k)] in
private theorem linearCombination_tailBoundary_eq_zero {a b c : C.Obj} (g : Arrow C c a)
    (p : Path C b c) (φ : OpenWord C a b → k)
    (hφ : ∀ u : OpenWord C a b, u.path.length = p.length - 1 → φ u = 0) :
    Finsupp.linearCombination k φ (OpenWord.tailBoundary g p) = 0 := by
  induction p with
  | nil => simp [OpenWord.tailBoundary]
  | cons f hf p ih =>
    cases p with
    | nil =>
      simp only [OpenWord.tailBoundary, Finsupp.linearCombination_single, one_smul]
      exact hφ _ rfl
    | cons f' hf' p' =>
      simp only [OpenWord.tailBoundary, map_sub, Finsupp.linearCombination_single, one_smul]
      have h1 : φ ⟨_, g, .cons (f.comp f') (Nat.add_pos_left hf _) p'⟩ = 0 :=
        hφ _ (by simp [Hochschild.Path.length])
      have h2 : Finsupp.linearCombination k φ
          (Finsupp.lmapDomain k k (OpenWord.prepend f hf)
            (OpenWord.tailBoundary g (.cons f' hf' p'))) =
          Finsupp.linearCombination k (φ ∘ OpenWord.prepend f hf)
            (OpenWord.tailBoundary g (.cons f' hf' p')) := by
        rw [← LinearMap.comp_apply, Finsupp.linearCombination_comp_lmapDomain]
      rw [h1, zero_sub, neg_eq_zero, h2]
      exact ih g (φ ∘ OpenWord.prepend f hf) fun u hu => hφ (OpenWord.prepend f hf u) (by
        simp only [OpenWord.prepend, Hochschild.Path.length] at hu ⊢
        omega)

private theorem eulerDetectorRaw_boundary_word (tr : ∀ a : C.Obj, (C.Hom a a).V →ₗ[k] k)
    (htr : ∀ a b (f : (C.Hom a b).V) (g : (C.Hom b a).V),
      tr a (C.compL a b a g f) = tr b (C.compL b a b f g))
    (w : Word C) : eulerDetectorRaw C tr w.boundary = 0 := by
  rcases w with ⟨a, c, g, p⟩
  cases p with
  | nil => simp [Word.boundary]
  | cons f₁ hf₁ p₁ =>
    cases p₁ with
    | nil =>
      simp [Word.boundary, OpenWord.tailBoundary, eulerWordVal]
    | cons f₂ hf₂ p₂ =>
      cases p₂ with
      | nil =>
        simp only [Word.boundary, OpenWord.tailBoundary, map_sub, Finsupp.lmapDomain_apply,
          Finsupp.mapDomain_single, OpenWord.prepend,
          eulerDetectorRaw_single, one_mul, eulerWordVal, Arrow.comp_weight, Arrow.comp_val,
          Nat.cast_add]
        have h1 : tr _ (C.compL _ _ _ (C.compL _ _ _ f₁.val g.val) f₂.val) =
            tr _ (C.compL _ _ _ g.val (C.compL _ _ _ f₂.val f₁.val)) := by
          rw [htr, ← C.compL_assoc, htr]
        have h2 : tr _ (C.compL _ _ _ (C.compL _ _ _ g.val f₂.val) f₁.val) =
            tr _ (C.compL _ _ _ g.val (C.compL _ _ _ f₂.val f₁.val)) :=
          congrArg (tr a) (C.compL_assoc _ _ _ _ _ _ _)
        rw [h1, h2]
        ring
      | cons f₃ hf₃ p₃ =>
        simp only [Word.boundary, map_sub, eulerDetectorRaw_single, one_mul]
        have hfirst : eulerWordVal C tr ⟨_, ⟨_, g.comp f₁, .cons f₂ hf₂ (.cons f₃ hf₃ p₃)⟩⟩ = 0 :=
          rfl
        rw [hfirst, zero_sub, neg_eq_zero]
        change Finsupp.linearCombination k (eulerWordVal C tr)
          (Finsupp.lmapDomain k k (fun u : OpenWord C a a => (⟨a, u⟩ : Word C))
            (OpenWord.tailBoundary g (.cons f₁ hf₁ (.cons f₂ hf₂ (.cons f₃ hf₃ p₃))))) = 0
        rw [← LinearMap.comp_apply, Finsupp.linearCombination_comp_lmapDomain]
        exact linearCombination_tailBoundary_eq_zero C g
          (.cons f₁ hf₁ (.cons f₂ hf₂ (.cons f₃ hf₃ p₃))) _ fun u hu =>
          eulerWordVal_of_length_ne_one C tr (by
            change u.path.length ≠ 1
            simp only [Hochschild.Path.length] at hu
            omega)

/-- For any cyclic trace `tr`, the Euler `HH₁` detector vanishes on all Hochschild boundaries. -/
theorem eulerDetector_boundary (tr : ∀ a : C.Obj, (C.Hom a a).V →ₗ[k] k)
    (htr : ∀ a b (f : (C.Hom a b).V) (g : (C.Hom b a).V),
      tr a (C.compL a b a g f) = tr b (C.compL b a b f g)) :
    eulerDetector C tr ∘ₗ boundary C = 0 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := (relations C).mkQ_surjective x
  change eulerDetector C tr (boundary C ((relations C).mkQ y)) = 0
  rw [boundary_mkQ]
  change eulerDetectorRaw C tr (rawBoundary C y) = 0
  refine Finsupp.induction_linear y (by simp) (fun y₁ y₂ h₁ h₂ => by simp [h₁, h₂]) ?_
  intro w r
  rw [rawBoundary_single, map_smul, eulerDetectorRaw_boundary_word C tr htr w, smul_zero]

/-- The descended Euler `HH₁` detector on Hochschild cohomology `(Hochschild.complex C).H`. -/
def eulerDetectorH (tr : ∀ a : C.Obj, (C.Hom a a).V →ₗ[k] k)
    (htr : ∀ a b (f : (C.Hom a b).V) (g : (C.Hom b a).V),
      tr a (C.compL a b a g f) = tr b (C.compL b a b f g)) :
    (complex C).H →ₗ[k] k :=
  Submodule.liftQ _ ((eulerDetector C tr).comp (complex C).cocycles.subtype) <| by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    change eulerDetector C tr x = 0
    have hy' : boundary C y = x := hy
    rw [← hy']
    exact LinearMap.congr_fun (eulerDetector_boundary C tr htr) y

@[simp] theorem eulerDetectorH_cls (tr : ∀ a : C.Obj, (C.Hom a a).V →ₗ[k] k)
    (htr : ∀ a b (f : (C.Hom a b).V) (g : (C.Hom b a).V),
      tr a (C.compL a b a g f) = tr b (C.compL b a b f g))
    (x : (complex C).V) (hx : (complex C).d x = 0) :
    eulerDetectorH C tr htr ((complex C).cls x hx) = eulerDetector C tr x := rfl

end ExoticS4.Hochschild

/-! ### Part 3d: Residue `HH₁` detector on `Hochschild.complex (matchingDisk hT r)` -/

namespace ExoticS4.Gl2.Annular

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Hochschild

variable {R k : Type} [CommRing R] [Invertible (2 : R)]
  [CommRing k] [Algebra k R] {P : Pigments R} (hT : Transcendental k P.teeVal)

/-- The cyclic disk trace specialized to `matchingDisk hT r` at foot `e : Matching.Evens m`. -/
def matchingTrace {m : ℕ} (r : Matching m) (e : Matching.Evens m) (a : Matching m) :
    ((matchingDisk hT r).Hom a a).V →ₗ[k] k :=
  Arc₀.arcTrace hT e (Matching.toArc P k r a)

/-- Cyclicity of `matchingTrace` in `matchingDisk hT r`. -/
theorem matchingTrace_cyclic {m : ℕ} (r : Matching m) (e : Matching.Evens m)
    (a b : Matching m) (f : ((matchingDisk hT r).Hom a b).V)
    (g : ((matchingDisk hT r).Hom b a).V) :
    matchingTrace hT r e a ((matchingDisk hT r).compL a b a g f) =
      matchingTrace hT r e b ((matchingDisk hT r).compL b a b f g) :=
  Arc₀.arcTrace_cyclic hT e (Matching.toArc P k r a) (Matching.toArc P k r b) f g

/-- The residue `HH₁` detector on `Hochschild.Chains (matchingDisk hT r)` at foot `e`. -/
def residueDetector [Invertible (2 : k)] {m : ℕ} (r : Matching m) (e : Matching.Evens m) :
    chains hT r →ₗ[k] k :=
  eulerDetector (matchingDisk hT r) (matchingTrace hT r e)

/-- The residue `HH₁` detector on cohomology `(complex hT r).H` at foot `e`. -/
def residueDetectorH [Invertible (2 : k)] {m : ℕ} (r : Matching m) (e : Matching.Evens m) :
    (complex hT r).H →ₗ[k] k :=
  eulerDetectorH (matchingDisk hT r) (matchingTrace hT r e) (matchingTrace_cyclic hT r e)

/-- The homogeneous dot arrow `dot₀ a e` of quantum weight `2` in `matchingDisk hT r`. -/
def dotArrow {m : ℕ} (r : Matching m) (a : Matching m) (e : Matching.Evens m) :
    Arrow (matchingDisk hT r) a a where
  weight := 2
  val := Arc₀.dot₀ (Matching.toArc P k r a) e
  homogeneous := Arc₀.dot₀_mem_homDeg hT (Matching.toArc P k r a) e

/-- The length-one cyclic word `1_a [dot₀ a e]` in `matchingDisk hT r`. -/
def dotCycleWord {m : ℕ} (r : Matching m) (a : Matching m) (e : Matching.Evens m) :
    Word (matchingDisk hT r) :=
  cyclic (matchingDisk hT r) (identityArrow (matchingDisk hT r) a)
    (.cons (dotArrow hT r a e) (by decide : 0 < 2) (Path.nil (C := matchingDisk hT r) a))

/-- `1_a [dot₀ a e]` is a cocycle in `Hochschild.complex (matchingDisk hT r)`. -/
theorem dotCycle_closed {m : ℕ} (r : Matching m) (a : Matching m) (e : Matching.Evens m) :
    (complex hT r).d (tensor (matchingDisk hT r) (dotCycleWord hT r a e)) = 0 := by
  have hcomp :
      (identityArrow (matchingDisk hT r) a).comp (dotArrow hT r a e) =
        (dotArrow hT r a e).comp (identityArrow (matchingDisk hT r) a) :=
    Arrow.ext (by change 0 + 2 = 2 + 0; omega)
      (by
        change (matchingDisk hT r).compL a a a (dotArrow hT r a e).val
            ((matchingDisk hT r).id a) =
          (matchingDisk hT r).compL a a a ((matchingDisk hT r).id a)
            (dotArrow hT r a e).val
        rw [(matchingDisk hT r).compL_id, (matchingDisk hT r).id_compL])
  change Hochschild.boundary (matchingDisk hT r)
    (tensor (matchingDisk hT r) (dotCycleWord hT r a e)) = 0
  rw [boundary_tensor]
  change (relations (matchingDisk hT r)).mkQ
    (Word.boundary (⟨a, ⟨a, identityArrow (matchingDisk hT r) a,
      .cons (dotArrow hT r a e) (by decide : 0 < 2)
        (Path.nil (C := matchingDisk hT r) a)⟩⟩ : Word (matchingDisk hT r))) = 0
  rw [boundary_one (identityArrow (matchingDisk hT r) a) (dotArrow hT r a e) (by decide : 0 < 2),
    hcomp, sub_self, map_zero]

/-- The `HH₁` cohomology class `[1_a [dot₀ a e]]` in `(complex hT r).H`. -/
def dotCycleClass {m : ℕ} (r : Matching m) (a : Matching m) (e : Matching.Evens m) :
    (complex hT r).H :=
  (complex hT r).cls (tensor (matchingDisk hT r) (dotCycleWord hT r a e))
    (dotCycle_closed hT r a e)

/-- `[1_a [dot₀ a e]]` lies in bidegree `(-1, 2)` (so `HH₁` of quantum weight `2`). -/
theorem dotCycleClass_mem_Hdeg {m : ℕ} (r : Matching m) (a : Matching m) (e : Matching.Evens m) :
    dotCycleClass hT r a e ∈ (complex hT r).Hdeg (-1) 2 := by
  refine (complex hT r).cls_mem_Hdeg (dotCycle_closed hT r a e) ?_
  change tensor (matchingDisk hT r) (dotCycleWord hT r a e) ∈
    Hochschild.degree (matchingDisk hT r) (-1) 2
  simpa [dotCycleWord, cyclic, Word.degree, OpenWord.hdeg, OpenWord.weight,
    Hochschild.Path.length, Path.weight, identityArrow, dotArrow] using
    tensor_mem_degree (C := matchingDisk hT r) (dotCycleWord hT r a e)

/-- The residue `HH₁` detector pairs `[1_a [dot₀ a e]]` with `1`. -/
theorem residueDetectorH_dotCycleClass [Invertible (2 : k)] {m : ℕ} (r : Matching m)
    (a : Matching m) (e : Matching.Evens m) :
    residueDetectorH hT r e (dotCycleClass hT r a e) = 1 := by
  change eulerDetector (matchingDisk hT r) (matchingTrace hT r e)
    (tensor (matchingDisk hT r) (dotCycleWord hT r a e)) = 1
  rw [eulerDetector_tensor]
  change (((2 : ℕ) : k) * ⅟(2 : k)) *
    Arc₀.arcTrace hT e (Matching.toArc P k r a)
      ((matchingDisk hT r).compL a a a ((matchingDisk hT r).id a) (Arc₀.dot₀ _ e)) = 1
  rw [(matchingDisk hT r).id_compL, Nat.cast_ofNat, mul_invOf_self, one_mul,
    Arc₀.arcTrace_dot₀_self]

/-- **All-arity nonvanishing in `HH₁`** (X, Lemma 7.4): for every arity `m`, matching `a`,
and foot `e`, the class `[1_a [dot₀ a e]]` is nonzero in `HH₁(matchingDisk hT r)`. -/
theorem dotCycleClass_ne_zero [Nontrivial k] [Invertible (2 : k)] {m : ℕ} (r : Matching m)
    (a : Matching m) (e : Matching.Evens m) :
    dotCycleClass hT r a e ≠ 0 := by
  intro h
  have h1 := congrArg (residueDetectorH hT r e) h
  rw [residueDetectorH_dotCycleClass, map_zero] at h1
  exact one_ne_zero h1

/-- The connecting class `-[1_a [dot₀ a e]]` of `T-annular-defect.md` is nonzero in `HH₁`. -/
theorem connectingClass_ne_zero [Nontrivial k] [Invertible (2 : k)] {m : ℕ} (r : Matching m)
    (a : Matching m) (e : Matching.Evens m) :
    -dotCycleClass hT r a e ≠ 0 :=
  neg_ne_zero.2 (dotCycleClass_ne_zero hT r a e)

/-- An undotted degree-one saddle arrow in `matchingDisk hT r` between matchings differing by a
transposition `swap p q`. -/
def saddleArrow {m : ℕ} (r a b : Matching m) {p q : Matching.Evens m} (hpq : p ≠ q)
    (hab : (Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm = Equiv.swap p q) :
    Arrow (matchingDisk hT r) a b where
  weight := 1
  val := Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r b) ∅
  homogeneous := show _ ∈ Arc₀.homDeg hT _ _ 1 from
    Submodule.subset_span ⟨⟨∅, Arc₀.degree_empty_of_swap hab hpq⟩, rfl⟩

/-- **Saddle consistency test** (`T-annular-defect.md`): for opposite degree-one saddles between
matchings differing by `swap p q`, each saddle word pairs to `1 / 2` if `e ∈ {p, q}` and `0`
otherwise, so their sum matches `1_a [dot₀ a p + dot₀ a q]`. -/
theorem residueDetector_opposite_saddles [Invertible (2 : k)] {m : ℕ} (r a b : Matching m)
    (e p q : Matching.Evens m) (hpq : p ≠ q)
    (hab : (Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm = Equiv.swap p q)
    (hba : (Matching.toArc P k r a).perm⁻¹ * (Matching.toArc P k r b).perm = Equiv.swap p q) :
    residueDetector hT r e
      (tensor (matchingDisk hT r)
        (cyclic (matchingDisk hT r) (saddleArrow hT r b a hpq hba)
          (.cons (saddleArrow hT r a b hpq hab) (by decide : 0 < 1)
            (Path.nil (C := matchingDisk hT r) b)))) =
      ⅟(2 : k) * ((if p = e then 1 else 0) + (if q = e then 1 else 0)) := by
  dsimp only [residueDetector]
  rw [eulerDetector_tensor]
  change (((1 : ℕ) : k) * ⅟(2 : k)) *
    Arc₀.arcTrace hT e (Matching.toArc P k r a)
      (Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r b) ∅ ≫
        Arc₀.dotted₀ hT (Matching.toArc P k r b) (Matching.toArc P k r a) ∅) = _
  rw [Arc₀.opposite_saddles hT hpq hab, map_add, Arc₀.arcTrace_dot₀, Arc₀.arcTrace_dot₀]
  simp

end ExoticS4.Gl2.Annular
