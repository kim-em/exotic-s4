import ExoticS4.Paper.PageEstimate.FourHoledSkein

/-!
# The Farey recursion in the skein algebra of the four-holed sphere

The relations of `Skein D` are written for the triple `(x₁, x₂, x₃)` of slopes `(1, 0)`,
`(0, 1)`, `(1, 1)`. This file proves that they hold for every Farey triple
(`Skein.triple_fareyRel`): the two moves of the recursion and the flip
`(u, v) ↦ (v, -u)` preserve the three commutation relations and the cubic relation
(`FareyRel.stepL`, `FareyRel.stepR`, `FareyRel.flip`). These are the actions of the two
half twists and of the rotation of the pillowcase on the presentation.

Consequences for positivity in the basis of irreducibly labelled multicurves
(`Skein.BandsPositive`, the shadow of Proposition X:7.3 in the Grothendieck group):

* `adjacent_mem_cone`: for every Farey triple `(γ_u, γ_v, γ_{u+v})`, the products of
  `γ_{u+v}` with `γ_u` and with `γ_v`, in both orders, are positive. So is every product of
  two curves that meet twice.
* `distTwo_mem_cone`, `distTwo_mem_cone'`: the products of `γ_v` with `γ_{2u+v}` and of
  `γ_u` with `γ_{u+2v}`, curves that meet four times, are positive in both orders: `γ_v γ_{2u+v} = a² S₂(γ_u) + a⁻² S₂(γ_{u+v}) + a P_u γ_u +
  a⁻¹ P_{u+v} γ_{u+v} + Σ S₂(aᵢ) + z y p q + 2`.
* `x₁_mul_pass`, `pass_mul_x₁`: the node class `c_B` moves the passes `γ_{(n,1)}` of
  Section 11.5 (X 7153–7189) by `n ↦ n ± 1`.
* `mul_band_two_mem_cone`: the product `γ_u S₂(γ_{u+v})` of a curve with the label of
  weight two on an adjacent curve is positive.
-/

set_option linter.unusedSimpArgs false

namespace ExoticS4.PageTrace

namespace Skein

variable {R : Type} [CommRing R] (D : SkeinData R)

/-- The relations of Bullock and Przytycki for a triple of elements, with the peripheral
terms of the three classes. -/
structure FareyRel (X₁ X₂ X₃ : Skein D) (P₁ P₂ P₃ : R) : Prop where
  r12 : (D.a : R) • (X₁ * X₂) - D.b • (X₂ * X₁) =
    ((D.a : R) ^ 2 - D.b ^ 2) • X₃ + (((D.a : R) - D.b) * P₃) • (1 : Skein D)
  r23 : (D.a : R) • (X₂ * X₃) - D.b • (X₃ * X₂) =
    ((D.a : R) ^ 2 - D.b ^ 2) • X₁ + (((D.a : R) - D.b) * P₁) • (1 : Skein D)
  r31 : (D.a : R) • (X₃ * X₁) - D.b • (X₁ * X₃) =
    ((D.a : R) ^ 2 - D.b ^ 2) • X₂ + (((D.a : R) - D.b) * P₂) • (1 : Skein D)
  cubic : (D.a : R) • (X₁ * X₂ * X₃) =
    ((D.a : R) ^ 2) • (X₁ * X₁) + (D.b ^ 2) • (X₂ * X₂) + ((D.a : R) ^ 2) • (X₃ * X₃) +
      ((D.a : R) * P₁) • X₁ + (D.b * P₂) • X₂ + ((D.a : R) * P₃) • X₃ + D.K • (1 : Skein D)

theorem fareyRel_x : FareyRel D (x₁ D) (x₂ D) (x₃ D) D.P₁ D.P₂ D.P₃ :=
  ⟨rel12 D, rel23 D, rel31 D, cubic D⟩

variable {D}

private theorem comb1 {e e₁ : Skein D} (c₁ : R) (h₁ : e₁ = 0)
    (h : e - c₁ • e₁ = 0) : e = 0 := by
  subst h₁; simpa using h

private theorem comb2 {e e₁ e₂ : Skein D} (c₁ c₂ : R) (h₁ : e₁ = 0) (h₂ : e₂ = 0)
    (h : e - (c₁ • e₁ + c₂ • e₂) = 0) : e = 0 := by
  subst h₁ h₂; simpa using h

private theorem comb4 {e e₁ e₂ e₃ e₄ : Skein D} (c₁ c₂ c₃ c₄ : R) (h₁ : e₁ = 0) (h₂ : e₂ = 0)
    (h₃ : e₃ = 0) (h₄ : e₄ = 0)
    (h : e - (c₁ • e₁ + c₂ • e₂ + c₃ • e₃ + c₄ • e₄) = 0) : e = 0 := by
  subst h₁ h₂ h₃ h₄; simpa using h

/-- The defining property of the next curve: `c c' = a (next) + a⁻¹ d + P`. -/
theorem mul_eq_next (c c' d : Skein D) (P : R) :
    c * c' = (D.a : R) • next D c c' d P + D.b • d + P • (1 : Skein D) := by
  have hab := D.a_mul_b
  simp only [next]
  match_scalars <;> grind

namespace FareyRel

variable {X₁ X₂ X₃ : Skein D} {P₁ P₂ P₃ : R} (h : FareyRel D X₁ X₂ X₃ P₁ P₂ P₃)
include h

/-- `γ_{u+v} γ_u = a⁻¹ γ_{2u+v} + a γ_v + P_v`. -/
theorem mul_next_left' : X₃ * X₁ =
    D.b • next D X₁ X₃ X₂ P₂ + (D.a : R) • X₂ + P₂ • (1 : Skein D) := by
  have hab := D.a_mul_b
  have h31 := h.r31
  simp only [next]
  rw [← sub_eq_zero] at h31 ⊢
  apply comb1 D.b h31
  match_scalars <;> grind

/-- `γ_v γ_{u+v} = a⁻¹ γ_{u+2v} + a γ_u + P_u`. -/
theorem mul_next_right' : X₂ * X₃ =
    D.b • next D X₃ X₂ X₁ P₁ + (D.a : R) • X₁ + P₁ • (1 : Skein D) := by
  have hab := D.a_mul_b
  have h23 := h.r23
  simp only [next]
  rw [← sub_eq_zero] at h23 ⊢
  apply comb1 D.b h23
  match_scalars <;> grind

/-- The product of `γ_v` and `γ_{2u+v}`, which meet four times. -/
theorem mul_distTwo_left : X₂ * next D X₁ X₃ X₂ P₂ =
    ((D.a : R) ^ 2) • (X₁ * X₁) + (D.b ^ 2) • (X₃ * X₃) + ((D.a : R) * P₁) • X₁ +
      (D.b * P₃) • X₃ + D.K • (1 : Skein D) := by
  have hab := D.a_mul_b
  have h12 := congrArg (fun e => e * X₃) h.r12
  have hc := h.cubic
  simp only [next, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    mul_assoc, mul_one, one_mul] at h12 hc ⊢
  rw [← sub_eq_zero] at h12 hc ⊢
  apply comb2 (-1) 1 h12 hc
  match_scalars <;> grind

/-- The product of `γ_u` and `γ_{u+2v}`, which meet four times. -/
theorem mul_distTwo_right : X₁ * next D X₃ X₂ X₁ P₁ =
    ((D.a : R) ^ 2) • (X₃ * X₃) + (D.b ^ 2) • (X₂ * X₂) + ((D.a : R) * P₃) • X₃ +
      (D.b * P₂) • X₂ + D.K • (1 : Skein D) := by
  have hab := D.a_mul_b
  have h23 := congrArg (fun e => X₁ * e) h.r23
  have hc := h.cubic
  simp only [next, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    mul_assoc, mul_one, one_mul] at h23 hc ⊢
  rw [← sub_eq_zero] at h23 hc ⊢
  apply comb2 (-1) 1 h23 hc
  match_scalars <;> grind

/-- The product of `γ_{u+v}` and `γ_{v-u}`, which meet four times. -/
theorem mul_distTwo_flip : X₃ * next D X₂ X₁ X₃ P₃ =
    (D.b ^ 2) • (X₁ * X₁) + ((D.a : R) ^ 2) • (X₂ * X₂) + (D.b * P₁) • X₁ +
      ((D.a : R) * P₂) • X₂ + D.K • (1 : Skein D) := by
  have hab := D.a_mul_b
  have h23 := congrArg (fun e => e * X₁) h.r23
  have h31 := congrArg (fun e => X₂ * e) h.r31
  have h12 := congrArg (fun e => e * X₃) h.r12
  have hc := h.cubic
  simp only [next, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    mul_assoc, mul_one, one_mul] at h23 h31 h12 hc ⊢
  rw [← sub_eq_zero] at h23 h31 h12 hc ⊢
  apply comb4 (-1) 1 (-1) 1 h23 h31 h12 hc
  match_scalars <;> grind

/-- The product of `γ_{2u+v}` and `γ_v`, in the other order. -/
theorem mul_distTwo_left' : next D X₁ X₃ X₂ P₂ * X₂ =
    (D.b ^ 2) • (X₁ * X₁) + ((D.a : R) ^ 2) • (X₃ * X₃) + (D.b * P₁) • X₁ +
      ((D.a : R) * P₃) • X₃ + D.K • (1 : Skein D) := by
  have hab := D.a_mul_b
  have h23 := congrArg (fun e => X₁ * e) h.r23
  have hc := h.cubic
  simp only [next, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    mul_assoc, mul_one, one_mul] at h23 hc ⊢
  rw [← sub_eq_zero] at h23 hc ⊢
  apply comb2 (-1) 1 h23 hc
  match_scalars <;> grind

/-- The product of `γ_{u+2v}` and `γ_u`, in the other order. -/
theorem mul_distTwo_right' : next D X₃ X₂ X₁ P₁ * X₁ =
    ((D.a : R) ^ 2) • (X₂ * X₂) + (D.b ^ 2) • (X₃ * X₃) + ((D.a : R) * P₂) • X₂ +
      (D.b * P₃) • X₃ + D.K • (1 : Skein D) := by
  have hab := D.a_mul_b
  have e := h.mul_distTwo_flip
  simp only [next, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    mul_assoc, mul_one, one_mul] at e ⊢
  rw [← sub_eq_zero] at e ⊢
  apply comb1 1 e
  match_scalars <;> grind

/-- **The move `(u, v) ↦ (u, u + v)` preserves the relations.** -/
theorem stepL : FareyRel D X₁ X₃ (next D X₁ X₃ X₂ P₂) P₁ P₃ P₂ := by
  have hab := D.a_mul_b
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h31 := h.r31
    simp only [next]
    rw [← sub_eq_zero] at h31 ⊢
    apply comb1 (-D.b ^ 2) h31
    match_scalars <;> grind
  · have h31 := congrArg (fun e => e * X₃) h.r31
    have h23 := h.r23
    simp only [next, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
      mul_assoc, mul_one, one_mul] at h31 h23 ⊢
    rw [← sub_eq_zero] at h31 h23 ⊢
    apply comb2 D.b 1 h31 h23
    match_scalars <;> grind
  · have h31 := congrArg (fun e => X₁ * e) h.r31
    have h12 := h.r12
    simp only [next, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
      mul_assoc, mul_one, one_mul] at h31 h12 ⊢
    rw [← sub_eq_zero] at h31 h12 ⊢
    apply comb2 D.b 1 h31 h12
    match_scalars <;> grind
  · have hN := mul_eq_next X₁ X₃ X₂ P₂
    have hXN := h.mul_distTwo_left
    generalize next D X₁ X₃ X₂ P₂ = N at hN hXN ⊢
    rw [hN]
    simp only [add_mul, smul_mul_assoc, one_mul, hXN]
    match_scalars <;> grind

/-- **The move `(u, v) ↦ (u + v, v)` preserves the relations.** -/
theorem stepR : FareyRel D X₃ X₂ (next D X₃ X₂ X₁ P₁) P₃ P₂ P₁ := by
  have hab := D.a_mul_b
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h23 := h.r23
    simp only [next]
    rw [← sub_eq_zero] at h23 ⊢
    apply comb1 (-D.b ^ 2) h23
    match_scalars <;> grind
  · have h23 := congrArg (fun e => e * X₂) h.r23
    have h12 := h.r12
    simp only [next, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
      mul_assoc, mul_one, one_mul] at h23 h12 ⊢
    rw [← sub_eq_zero] at h23 h12 ⊢
    apply comb2 D.b 1 h23 h12
    match_scalars <;> grind
  · have h23 := congrArg (fun e => X₃ * e) h.r23
    have h31 := h.r31
    simp only [next, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
      mul_assoc, mul_one, one_mul] at h23 h31 ⊢
    rw [← sub_eq_zero] at h23 h31 ⊢
    apply comb2 D.b 1 h23 h31
    match_scalars <;> grind
  · have hN := mul_eq_next X₃ X₂ X₁ P₁
    have hXN := h.mul_distTwo_right
    generalize next D X₃ X₂ X₁ P₁ = N at hN hXN ⊢
    rw [hN]
    simp only [add_mul, smul_mul_assoc, one_mul, hXN]
    match_scalars <;> grind

/-- **The flip `(u, v) ↦ (v, -u)` preserves the relations.** -/
theorem flip : FareyRel D X₂ X₁ (next D X₂ X₁ X₃ P₃) P₂ P₁ P₃ := by
  have hab := D.a_mul_b
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h12 := h.r12
    simp only [next]
    rw [← sub_eq_zero] at h12 ⊢
    apply comb1 (-D.b ^ 2) h12
    match_scalars <;> grind
  · have h12 := congrArg (fun e => e * X₁) h.r12
    have h31 := h.r31
    simp only [next, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
      mul_assoc, mul_one, one_mul] at h12 h31 ⊢
    rw [← sub_eq_zero] at h12 h31 ⊢
    apply comb2 D.b 1 h12 h31
    match_scalars <;> grind
  · have h12 := congrArg (fun e => X₂ * e) h.r12
    have h23 := h.r23
    simp only [next, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
      mul_assoc, mul_one, one_mul] at h12 h23 ⊢
    rw [← sub_eq_zero] at h12 h23 ⊢
    apply comb2 D.b 1 h12 h23
    match_scalars <;> grind
  · have hN := mul_eq_next X₂ X₁ X₃ P₃
    have hXN := h.mul_distTwo_flip
    generalize next D X₂ X₁ X₃ P₃ = N at hN hXN ⊢
    rw [hN]
    simp only [add_mul, smul_mul_assoc, one_mul, hXN]
    match_scalars <;> grind

end FareyRel

variable (D)

theorem triple_snoc (neg : Bool) (w : List Bool) (m : Bool) :
    triple D neg (w ++ [m]) = (triple D neg w).step D m := by
  simp [triple, List.foldl_append]

/-- **Every Farey triple satisfies the relations of Bullock and Przytycki.** -/
theorem triple_fareyRel (neg : Bool) (w : List Bool) :
    FareyRel D (triple D neg w).cu (triple D neg w).cv (triple D neg w).cw
      (triple D neg w).pu (triple D neg w).pv (triple D neg w).pw := by
  induction w using List.reverseRecOn with
  | nil =>
    cases neg
    · exact fareyRel_x D
    · exact (fareyRel_x D).flip
  | append_singleton w m ih =>
    rw [triple_snoc]
    cases m
    · exact ih.stepL
    · exact ih.stepR

/-- The peripheral terms `p q + z y`, `y q + z p`, `y p + z q`. -/
def IsPeriph (P : R) : Prop := P = D.P₁ ∨ P = D.P₂ ∨ P = D.P₃

theorem triple_isPeriph (neg : Bool) (w : List Bool) :
    IsPeriph D (triple D neg w).pu ∧ IsPeriph D (triple D neg w).pv ∧
      IsPeriph D (triple D neg w).pw := by
  induction w using List.reverseRecOn with
  | nil => cases neg <;> simp [triple, start, IsPeriph]
  | append_singleton w m ih =>
    rw [triple_snoc]
    obtain ⟨h1, h2, h3⟩ := ih
    cases m
    · exact ⟨h1, h3, h2⟩
    · exact ⟨h3, h2, h1⟩

variable {D}

theorem isCurve_cu (neg : Bool) (w : List Bool) : IsCurve D (triple D neg w).cu :=
  ⟨neg, w, Or.inl rfl⟩

theorem isCurve_cv (neg : Bool) (w : List Bool) : IsCurve D (triple D neg w).cv :=
  ⟨neg, w, Or.inr (Or.inl rfl)⟩

theorem isCurve_cw (neg : Bool) (w : List Bool) : IsCurve D (triple D neg w).cw :=
  ⟨neg, w, Or.inr (Or.inr rfl)⟩

theorem isCurve_step_cw (neg : Bool) (w : List Bool) (m : Bool) :
    IsCurve D ((triple D neg w).step D m).cw :=
  ⟨neg, w ++ [m], Or.inr (Or.inr (by rw [triple_snoc]))⟩

/-- A term `(a^k P) • S_n(c)` with `P` a peripheral term is positive. -/
theorem periph_term_mem_cone {P : R} (hP : IsPeriph D P) {c : Skein D} (hc : IsCurve D c)
    (k : ℤ) (n : ℕ) {r : R} (hr : r = ((D.a ^ k : Rˣ) : R) * P) : r • cheb c n ∈ cone D := by
  subst hr
  rcases hP with rfl | rfl | rfl
  · rw [SkeinData.P₁, mul_add, add_smul]
    exact add_mem (term_mem_cone hc k n 0 0 1 1 (by simp [cheb]))
      (term_mem_cone hc k n 1 1 0 0 (by simp [cheb]))
  · rw [SkeinData.P₂, mul_add, add_smul]
    exact add_mem (term_mem_cone hc k n 0 1 0 1 (by simp [cheb]))
      (term_mem_cone hc k n 1 0 1 0 (by simp [cheb]))
  · rw [SkeinData.P₃, mul_add, add_smul]
    exact add_mem (term_mem_cone hc k n 0 1 1 0 (by simp [cheb]))
      (term_mem_cone hc k n 1 0 0 1 (by simp [cheb]))

/-- An element `a^i c + a^j c' + P` with `c, c'` curves and `P` a peripheral term is
positive. -/
theorem adjacent_form_mem_cone {c c' : Skein D} (hc : IsCurve D c) (hc' : IsCurve D c')
    {P : R} (hP : IsPeriph D P) (i j : ℤ) {r r' : R} (hr : r = ((D.a ^ i : Rˣ) : R))
    (hr' : r' = ((D.a ^ j : Rˣ) : R)) :
    r • c + r' • c' + P • (1 : Skein D) ∈ cone D := by
  refine add_mem (add_mem ?_ ?_) ?_
  · exact term_mem_cone hc i 1 0 0 0 0 (by simp [cheb, hr])
  · exact term_mem_cone hc' j 1 0 0 0 0 (by simp [cheb, hr'])
  · exact periph_term_mem_cone hP hc 0 0 (by simp)

/-- **Products of curves meeting twice are positive.** For a Farey triple
`(γ_u, γ_v, γ_{u+v})`, the products of `γ_{u+v}` with `γ_u` and with `γ_v` are positive in
both orders. -/
theorem adjacent_mem_cone (neg : Bool) (w : List Bool) :
    (triple D neg w).cu * (triple D neg w).cw ∈ cone D ∧
      (triple D neg w).cw * (triple D neg w).cu ∈ cone D ∧
      (triple D neg w).cw * (triple D neg w).cv ∈ cone D ∧
      (triple D neg w).cv * (triple D neg w).cw ∈ cone D := by
  have h := triple_fareyRel D neg w
  obtain ⟨hpu, hpv, -⟩ := triple_isPeriph D neg w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_eq_next _ _ (triple D neg w).cv (triple D neg w).pv]
    exact adjacent_form_mem_cone (isCurve_step_cw neg w false) (isCurve_cv neg w) hpv 1 (-1)
      (by simp) (by simp [SkeinData.b])
  · rw [h.mul_next_left']
    exact adjacent_form_mem_cone (isCurve_step_cw neg w false) (isCurve_cv neg w) hpv (-1) 1
      (by simp [SkeinData.b]) (by simp)
  · rw [mul_eq_next _ _ (triple D neg w).cu (triple D neg w).pu]
    exact adjacent_form_mem_cone (isCurve_step_cw neg w true) (isCurve_cu neg w) hpu 1 (-1)
      (by simp) (by simp [SkeinData.b])
  · rw [h.mul_next_right']
    exact adjacent_form_mem_cone (isCurve_step_cw neg w true) (isCurve_cu neg w) hpu (-1) 1
      (by simp [SkeinData.b]) (by simp)

/-- The normal form of a product of two curves meeting four times is positive. -/
theorem distTwo_form_mem_cone {c c' : Skein D} (hc : IsCurve D c) (hc' : IsCurve D c')
    {P P' : R} (hP : IsPeriph D P) (hP' : IsPeriph D P') :
    ((D.a : R) ^ 2) • (c * c) + (D.b ^ 2) • (c' * c') + ((D.a : R) * P) • c +
      (D.b * P') • c' + D.K • (1 : Skein D) ∈ cone D := by
  have hab := D.a_mul_b
  have e : ((D.a : R) ^ 2) • (c * c) + (D.b ^ 2) • (c' * c') + ((D.a : R) * P) • c +
      (D.b * P') • c' + D.K • (1 : Skein D) =
      ((D.a : R) ^ 2) • cheb c 2 + (D.b ^ 2) • cheb c' 2 + ((D.a : R) * P) • cheb c 1 +
      (D.b * P') • cheb c' 1 +
      cheb D.z 2 • cheb c 0 + cheb D.y 2 • cheb c 0 + cheb D.p 2 • cheb c 0 +
      cheb D.q 2 • cheb c 0 + (D.z * D.y * D.p * D.q) • cheb c 0 +
      (1 : R) • cheb c 0 + (1 : R) • cheb c 0 := by
    simp only [cheb, SkeinData.K]
    match_scalars <;> grind
  rw [e]
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (add_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact term_mem_cone hc 2 2 0 0 0 0 (by simp [cheb, zpow_ofNat])
  · exact term_mem_cone hc' (-2) 2 0 0 0 0 (by simp [cheb, b_sq_eq_zpow])
  · exact periph_term_mem_cone hP hc 1 1 (by simp)
  · exact periph_term_mem_cone hP' hc' (-1) 1 (by simp [SkeinData.b])
  · exact term_mem_cone hc 0 0 2 0 0 0 (by simp [cheb])
  · exact term_mem_cone hc 0 0 0 2 0 0 (by simp [cheb])
  · exact term_mem_cone hc 0 0 0 0 2 0 (by simp [cheb])
  · exact term_mem_cone hc 0 0 0 0 0 2 (by simp [cheb])
  · exact term_mem_cone hc 0 0 1 1 1 1 (by simp [cheb])
  · exact term_mem_cone hc 0 0 0 0 0 0 (by simp [cheb])
  · exact term_mem_cone hc 0 0 0 0 0 0 (by simp [cheb])

/-- **Products of curves meeting four times are positive**, in the order of the cubic
relation: for a Farey triple `(γ_u, γ_v, γ_{u+v})`, the products `γ_v γ_{2u+v}` and
`γ_u γ_{u+2v}`. -/
theorem distTwo_mem_cone (neg : Bool) (w : List Bool) :
    (triple D neg w).cv * ((triple D neg w).step D false).cw ∈ cone D ∧
      (triple D neg w).cu * ((triple D neg w).step D true).cw ∈ cone D := by
  have h := triple_fareyRel D neg w
  obtain ⟨hpu, hpv, hpw⟩ := triple_isPeriph D neg w
  constructor
  · change (triple D neg w).cv * next D _ _ _ _ ∈ cone D
    rw [h.mul_distTwo_left]
    exact distTwo_form_mem_cone (isCurve_cu neg w) (isCurve_cw neg w) hpu hpw
  · change (triple D neg w).cu * next D _ _ _ _ ∈ cone D
    rw [h.mul_distTwo_right]
    exact distTwo_form_mem_cone (isCurve_cw neg w) (isCurve_cv neg w) hpw hpv

/-- The same in the other order: `γ_{2u+v} γ_v` and `γ_{u+2v} γ_u` are positive. -/
theorem distTwo_mem_cone' (neg : Bool) (w : List Bool) :
    ((triple D neg w).step D false).cw * (triple D neg w).cv ∈ cone D ∧
      ((triple D neg w).step D true).cw * (triple D neg w).cu ∈ cone D := by
  have h := triple_fareyRel D neg w
  obtain ⟨hpu, hpv, hpw⟩ := triple_isPeriph D neg w
  constructor
  · change next D _ _ _ _ * (triple D neg w).cv ∈ cone D
    rw [h.mul_distTwo_left', show ∀ x₁ x₂ x₃ x₄ x₅ : Skein D,
      x₁ + x₂ + x₃ + x₄ + x₅ = x₂ + x₁ + x₄ + x₃ + x₅ from fun _ _ _ _ _ => by abel]
    exact distTwo_form_mem_cone (isCurve_cw neg w) (isCurve_cu neg w) hpw hpu
  · change next D _ _ _ _ * (triple D neg w).cu ∈ cone D
    rw [h.mul_distTwo_right']
    exact distTwo_form_mem_cone (isCurve_cv neg w) (isCurve_cw neg w) hpv hpw

/-- **A curve on the label of weight two of an adjacent curve.** For a Farey triple
`(γ_u, γ_v, γ_{u+v})`:
`γ_u S₂(γ_{u+v}) = a² γ_{3u+2v} + a⁻² γ_{u+2v} + γ_u + (a + a⁻¹) P_u + P_v γ_{u+v}`. -/
theorem mul_band_two (neg : Bool) (w : List Bool) :
    (triple D neg w).cu * cheb (triple D neg w).cw 2 =
      ((D.a : R) ^ 2) • (((triple D neg w).step D false).step D true).cw +
        (D.b ^ 2) • ((triple D neg w).step D true).cw + (1 : R) • (triple D neg w).cu +
        ((D.a : R) * (triple D neg w).pu) • (1 : Skein D) +
        (D.b * (triple D neg w).pu) • (1 : Skein D) +
        (triple D neg w).pv • (triple D neg w).cw := by
  have hab := D.a_mul_b
  have h := triple_fareyRel D neg w
  generalize triple D neg w = t at h ⊢
  have e1 := mul_eq_next t.cu t.cw t.cv t.pv
  have e2 := mul_eq_next (next D t.cu t.cw t.cv t.pv) t.cw t.cu t.pu
  have e3 := h.mul_next_right'
  change t.cu * (t.cw * t.cw - 1) =
    ((D.a : R) ^ 2) • next D (next D t.cu t.cw t.cv t.pv) t.cw t.cu t.pu +
      (D.b ^ 2) • next D t.cw t.cv t.cu t.pu + (1 : R) • t.cu +
      ((D.a : R) * t.pu) • (1 : Skein D) + (D.b * t.pu) • (1 : Skein D) + t.pv • t.cw
  generalize next D (next D t.cu t.cw t.cv t.pv) t.cw t.cu t.pu = N₂ at e2 ⊢
  generalize next D t.cw t.cv t.cu t.pu = N₃ at e3 ⊢
  generalize next D t.cu t.cw t.cv t.pv = N at e1 e2
  rw [mul_sub, mul_one, ← mul_assoc, e1]
  simp only [add_mul, smul_mul_assoc, one_mul]
  rw [e2, e3]
  match_scalars <;> grind

/-- **A curve on the label of weight two of an adjacent curve is positive.** This is the
first case of the stack of a planar generator on a simple label which is not a curve. -/
theorem mul_band_two_mem_cone (neg : Bool) (w : List Bool) :
    (triple D neg w).cu * cheb (triple D neg w).cw 2 ∈ cone D := by
  obtain ⟨hpu, hpv, -⟩ := triple_isPeriph D neg w
  have hc := isCurve_cu (D := D) neg w
  have hN₂ : IsCurve D (((triple D neg w).step D false).step D true).cw :=
    ⟨neg, w ++ [false] ++ [true], Or.inr (Or.inr (by rw [triple_snoc, triple_snoc]))⟩
  rw [mul_band_two]
  refine add_mem (add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_
  · exact term_mem_cone hN₂ 2 1 0 0 0 0 (by simp [cheb, zpow_ofNat])
  · exact term_mem_cone (isCurve_step_cw neg w true) (-2) 1 0 0 0 0
      (by simp [cheb, b_sq_eq_zpow])
  · exact term_mem_cone hc 0 1 0 0 0 0 (by simp [cheb])
  · exact periph_term_mem_cone hpu hc 1 0 (by simp)
  · exact periph_term_mem_cone hpu hc (-1) 0 (by simp [SkeinData.b])
  · exact periph_term_mem_cone hpv (isCurve_cw neg w) 0 1 (by simp)

/-! ### The passes and the node class -/

variable (D)

/-- The peripheral term of the class of `(n, 1)`. -/
def passPeriph : ℕ → R
  | 0 => D.P₂
  | 1 => D.P₃
  | n + 2 => passPeriph n

/-- The passes of Section 11.5 of paper X: the curves `γ_{(n,1)}`, which cross the node
`c_B` twice. `pass 0 = c_C`. -/
noncomputable def pass : ℕ → Skein D
  | 0 => x₂ D
  | 1 => x₃ D
  | n + 2 => next D (x₁ D) (pass (n + 1)) (pass n) (passPeriph D n)

theorem pass_fareyRel (n : ℕ) :
    FareyRel D (x₁ D) (pass D n) (pass D (n + 1)) D.P₁ (passPeriph D n)
      (passPeriph D (n + 1)) := by
  induction n with
  | zero => exact fareyRel_x D
  | succ n ih => exact ih.stepL

/-- **The node class moves the passes**:
`c_B γ_{(n+1,1)} = a γ_{(n+2,1)} + a⁻¹ γ_{(n,1)} + P`. -/
theorem x₁_mul_pass (n : ℕ) : x₁ D * pass D (n + 1) =
    (D.a : R) • pass D (n + 2) + D.b • pass D n + passPeriph D n • (1 : Skein D) :=
  mul_eq_next _ _ _ _

/-- The same with the node class below:
`γ_{(n+1,1)} c_B = a⁻¹ γ_{(n+2,1)} + a γ_{(n,1)} + P`. -/
theorem pass_mul_x₁ (n : ℕ) : pass D (n + 1) * x₁ D =
    D.b • pass D (n + 2) + (D.a : R) • pass D n + passPeriph D n • (1 : Skein D) :=
  (pass_fareyRel D n).mul_next_left'

/-- The product of the node of `C` with the pass `γ_{(2,1)} = σ γ_{(1,1)}`: the five layers
of the stack that carries the weight-one pass at `μ = γ_{(1,1)}`. -/
theorem x₂_mul_pass_two : x₂ D * pass D 2 =
    ((D.a : R) ^ 2) • (x₁ D * x₁ D) + (D.b ^ 2) • (x₃ D * x₃ D) + ((D.a : R) * D.P₁) • x₁ D +
      (D.b * D.P₃) • x₃ D + D.K • (1 : Skein D) :=
  (fareyRel_x D).mul_distTwo_left

end Skein

end ExoticS4.PageTrace
