/-
The dot-algebra lemma of paper F, l.1483-1491 (node F.6a of `blueprint/blueprint-F.md`), in
Khovanov's arc category at `T = 0`.
-/
module

public import ExoticS4.Lib.Gl2.Rank

/-!
# The dot-algebra lemma

"By naturality the ratio commutes with the dot on each such segment. By the cup basis in
Lemma 2.2, the copies of the output matching form, up to shift, the regular module of the dot
algebra of the circles. Thus the ratio is determined by its value on the undotted copy, the one
of lowest quantum degree. A degree-zero map from that copy to a higher one would have negative
degree on the underlying matching. Only a scalar on the undotted copy remains, and a unipotent
scalar is the identity" (F l.1485-1491).

Here this is proved for `Hom₀(a, b)` in the arc category `ExoticS4.Gl2.Arc₀` (the fibre `T = 0`),
which is the regular module of the dot algebra of the circles of `a ∪ b̄` on the undotted
generator `b_∅` (`Arc₀.dotted₀Basis`). For a `k`-linear endomorphism `U` of `Hom₀(a, b)`:

* `Arc₀.eq_smul_of_comm_dot`: if `U` commutes with composition with every dot and
  `U b_∅ = c • b_∅`, then `U = c • 1`;
* `Arc₀.eq_one_of_comm_dot_of_nilpotent`: if `U` commutes with every dot, preserves the part of
  lowest quantum degree, and `U - 1` is nilpotent, then `U = 1` (for `k` reduced).

With the triangle and retract steps of `Lib/Strict/Unipotent.lean` this is the algebra behind
decision S5 of `blueprint-F.md`, Section 5.7.
-/

@[expose] public section

namespace ExoticS4.Gl2

open Equiv CategoryTheory

variable {O : Type*} [Fintype O] {R : Type*} [CommRing R] [Invertible (2 : R)]
  {k : Type*} [CommRing k] [Algebra k R]

namespace Arc

variable {P : Pigments R}

/-- The dot at the point `p`, as an endomorphism of an object of the arc category. -/
noncomputable def dotEnd (b : Arc P k O) (p : O) : b ⟶ b :=
  ⟨P.lam 1 * P.dot p, by
    rw [inv_mul_cancel]; exact P.mem_homSub.2 ⟨_, P.dot_mem p, rfl⟩⟩

theorem comp_dotEnd_val {a b : Arc P k O} (f : a ⟶ b) (p : O) :
    (f ≫ dotEnd b p).val = P.dot p * f.val := by
  change f.val * (P.lam 1 * P.dot p) * P.theta = P.dot p * f.val
  rw [mul_assoc, mul_right_comm (P.lam 1), P.lam_one_mul_theta, one_mul, mul_comm]

end Arc

namespace Arc₀

variable {P : Pigments R} (hT : Transcendental k P.teeVal) (a b : Arc P k O)

/-- The dot at `p` on an object of the fibre `T = 0`. -/
noncomputable def dot₀ (p : O) : (reduce P k O).obj b ⟶ (reduce P k O).obj b :=
  (reduce P k O).map (Arc.dotEnd b p)

open Classical in
/-- A dot on a circle not yet dotted adds that circle; a second dot on a circle gives zero at
`T = 0`. -/
theorem dotted₀_comp_dot₀ (S : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))))
    (p : O) :
    dotted₀ hT a b S ≫ dot₀ b p =
      if Quotient.mk _ p ∈ S then 0 else dotted₀ hT a b (insert (Quotient.mk _ p) S) := by
  change (reduce P k O).map (homBasis hT a b (0, S)) ≫ (reduce P k O).map (Arc.dotEnd b p) = _
  rw [← Functor.map_comp]
  split_ifs with h
  · have e : homBasis hT a b (0, S) ≫ Arc.dotEnd b p =
        teeMul a b (homBasis hT a b (0, S.erase (Quotient.mk _ p))) := by
      refine Subtype.ext ?_
      rw [Arc.comp_dotEnd_val, teeMul_val, P.homBasis_apply, P.homBasis_apply, pow_zero, one_mul,
        one_mul, P.dot_mul_dotted, if_pos h]
    rw [e]
    exact reduceHom_teeMul _
  · have e : homBasis hT a b (0, S) ≫ Arc.dotEnd b p =
        homBasis hT a b (0, insert (Quotient.mk _ p) S) := by
      refine Subtype.ext ?_
      rw [Arc.comp_dotEnd_val, P.homBasis_apply, P.homBasis_apply, pow_zero, one_mul, one_mul,
        P.dot_mul_dotted, if_neg h]
    rw [e]
    rfl

variable {hT a b}

/-- **Dot-algebra lemma, determination** (F l.1485-1489): an endomorphism of `Hom₀(a, b)` that
commutes with every dot is determined by its value on the undotted generator. -/
theorem eq_smul_of_comm_dot
    (U : ((reduce P k O).obj a ⟶ (reduce P k O).obj b) →ₗ[k]
      ((reduce P k O).obj a ⟶ (reduce P k O).obj b))
    (hU : ∀ f p, U (f ≫ dot₀ b p) = U f ≫ dot₀ b p) {c : k}
    (h0 : U (dotted₀ hT a b ∅) = c • dotted₀ hT a b ∅) : U = c • LinearMap.id := by
  classical
  refine (dotted₀Basis hT a b).ext fun S => ?_
  rw [dotted₀Basis, Module.Basis.mk_apply, LinearMap.smul_apply, LinearMap.id_apply]
  induction S using Finset.induction_on with
  | empty => exact h0
  | insert C S hC ih =>
    have e : dotted₀ hT a b (insert C S) = dotted₀ hT a b S ≫ dot₀ b C.out := by
      rw [dotted₀_comp_dot₀, Quotient.out_eq]; exact (if_neg hC).symm
    rw [e, hU, ih, Linear.smul_comp]

/-- The part of lowest quantum degree is spanned by the undotted generator. -/
theorem homDeg_lowest :
    homDeg hT a b ((Fintype.card O : ℤ) - circles a b) = Submodule.span k {dotted₀ hT a b ∅} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨S, hS⟩, rfl⟩
    have : S = ∅ := by
      have h : (S.card : ℤ) = 0 := by
        have := hS
        simp only [degree] at this
        omega
      exact Finset.card_eq_zero.1 (by exact_mod_cast h)
    subst this
    exact Submodule.subset_span rfl
  · rintro _ rfl
    exact Submodule.subset_span ⟨⟨∅, by simp [degree]⟩, rfl⟩

/-- **Dot-algebra lemma** (F l.1485-1491). An endomorphism of `Hom₀(a, b)` that commutes with
every dot, preserves the part of lowest quantum degree and is unipotent is the identity. -/
theorem eq_one_of_comm_dot_of_nilpotent [IsReduced k]
    (U : ((reduce P k O).obj a ⟶ (reduce P k O).obj b) →ₗ[k]
      ((reduce P k O).obj a ⟶ (reduce P k O).obj b))
    (hU : ∀ f p, U (f ≫ dot₀ b p) = U f ≫ dot₀ b p)
    (hdeg : ∀ f ∈ homDeg hT a b ((Fintype.card O : ℤ) - circles a b),
      U f ∈ homDeg hT a b ((Fintype.card O : ℤ) - circles a b))
    (hnil : IsNilpotent (U - 1)) : U = 1 := by
  have hmem : U (dotted₀ hT a b ∅) ∈ Submodule.span k {dotted₀ hT a b ∅} := by
    rw [← homDeg_lowest]
    exact hdeg _ (by rw [homDeg_lowest]; exact Submodule.subset_span rfl)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have hUc : U = c • LinearMap.id := eq_smul_of_comm_dot U hU hc.symm
  obtain ⟨n, hn⟩ := hnil
  have hpow : ∀ (m : ℕ) (x : (reduce P k O).obj a ⟶ (reduce P k O).obj b),
      ((U - 1) ^ m) x = (c - 1) ^ m • x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, mul_smul]
      congr 1
      rw [hUc, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, one_apply_eq_self,
        sub_smul, one_smul]
  have h1 : (c - 1) ^ n • dotted₀ hT a b ∅ = 0 := by
    rw [← hpow, hn]; rfl
  have h2 : (c - 1) ^ n = 0 :=
    linearIndependent_iff'.1 (linearIndependent_dotted₀ hT a b) {∅} (fun _ => (c - 1) ^ n)
      (by simpa using h1) ∅ (by simp)
  have h3 : c = 1 := sub_eq_zero.1 (IsReduced.eq_zero _ ⟨n, h2⟩)
  rw [hUc, h3, one_smul]
  rfl

end Arc₀

end ExoticS4.Gl2
