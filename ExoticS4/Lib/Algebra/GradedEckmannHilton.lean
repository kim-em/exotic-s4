/-
Paper F, Lemma 6.5, first step of the proof: the graded Eckmann-Hilton argument.
-/
module

public import Mathlib

/-!
# The graded Eckmann-Hilton argument (F l.≈3888-3901)

In the proof of Lemma 6.5 of paper F (the meridian sphere algebra `E`), the first step reads
(F l.≈3897-3901): "The two products on `E`, composition of endomorphisms and stacking of
bands, have the same unit and obey graded interchange. Hence they coincide and are graded
commutative." This file proves the algebraic content of that sentence.

**Setting.** `V` is a module over a commutative ring `k`, bigraded by submodules
`𝒱 : ℤ × ℤ → Submodule k V`; the first coordinate is the homological degree `h`, the second the
quantum degree `q`. We are given two `k`-bilinear products `μ ν : V →ₗ[k] V →ₗ[k] V` with a
common two-sided unit `e ∈ 𝒱 (0, 0)` (the hypothesis `GradedInterchange` below).

**Sign convention.** Graded interchange is the Koszul rule with the sign taken from the
homological degree only: for homogeneous `a, b, c, d` with `b ∈ 𝒱 j`, `c ∈ 𝒱 i`,
`ν (μ a b) (μ c d) = (-1)^(j.1 * i.1) • μ (ν a c) (ν b d)`.
This is the standard sign of the interchange law `(f ⊗ g) ∘ (f' ⊗ g') = (-1)^{|g| |f'|}
(f ∘ f') ⊗ (g ∘ g')` in a monoidal dg category, which is the situation of the paper (`μ` the
composition of endomorphisms, `ν` the stacking of bands). The paper does not write the sign out;
it states only that `E` is bigraded and that the resulting product is graded commutative.
The sign is the unit `Int.negOnePow (j.1 * i.1) : ℤˣ`, acting on `V` through its `ℤ`-module
structure.

**Results.**
* `GradedInterchange.eq_of_mem`, `GradedInterchange.eq`: the two products coincide, on
  homogeneous elements and, if `V` is spanned by its homogeneous submodules, everywhere.
* `GradedInterchange.graded_comm`: `μ a b = (-1)^(|a|_h |b|_h) • μ b a` for homogeneous `a, b`.
* `GradedInterchange.assoc`: `μ` is associative (when `V` is spanned by homogeneous elements).

**Scope.** Not formalized: the meridian sphere algebra `E` itself, the geometric construction
of the two products, the identification of the cutting category with empty ends with `Perf(k)`
(F l.≈3895-3897), and the Hopf algebra structure of Lemma 6.5.
-/

@[expose] public section

namespace ExoticS4.GradedEckmannHilton

variable {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]

/-- Two bilinear products `μ` and `ν` on a module `V` bigraded by `𝒱 : ℤ × ℤ → Submodule k V`
have the common two-sided unit `e`, homogeneous of bidegree `(0, 0)`, and obey graded interchange
with the Koszul sign of the homological degrees (F l.≈3897-3900):
`ν (μ a b) (μ c d) = (-1)^(|b|_h |c|_h) • μ (ν a c) (ν b d)` for homogeneous `a, b, c, d`. -/
structure GradedInterchange (𝒱 : ℤ × ℤ → Submodule k V) (μ ν : V →ₗ[k] V →ₗ[k] V) (e : V) :
    Prop where
  /-- The unit is homogeneous of bidegree `(0, 0)`. -/
  unit_mem : e ∈ 𝒱 (0, 0)
  /-- `e` is a left unit for `μ`. -/
  μ_unit_left : ∀ x, μ e x = x
  /-- `e` is a right unit for `μ`. -/
  μ_unit_right : ∀ x, μ x e = x
  /-- `e` is a left unit for `ν`. -/
  ν_unit_left : ∀ x, ν e x = x
  /-- `e` is a right unit for `ν`. -/
  ν_unit_right : ∀ x, ν x e = x
  /-- Graded interchange, with the sign `(-1)^(|b|_h |c|_h)`. -/
  interchange : ∀ ⦃a b c d : V⦄ ⦃ia ib ic jd : ℤ × ℤ⦄, a ∈ 𝒱 ia → b ∈ 𝒱 ib → c ∈ 𝒱 ic →
    d ∈ 𝒱 jd → ν (μ a b) (μ c d) = (ib.1 * ic.1).negOnePow • μ (ν a c) (ν b d)

namespace GradedInterchange

variable {𝒱 : ℤ × ℤ → Submodule k V} {μ ν : V →ₗ[k] V →ₗ[k] V} {e : V}

/-- The two products agree on homogeneous elements (F l.≈3900-3901). -/
theorem eq_of_mem (H : GradedInterchange 𝒱 μ ν e) {a d : V} {ia jd : ℤ × ℤ}
    (ha : a ∈ 𝒱 ia) (hd : d ∈ 𝒱 jd) : μ a d = ν a d := by
  have := H.interchange ha H.unit_mem H.unit_mem hd
  simpa [H.μ_unit_left, H.μ_unit_right, H.ν_unit_left, H.ν_unit_right] using this.symm

/-- If `V` is spanned by its homogeneous submodules, the two products coincide
(F l.≈3900-3901). -/
theorem eq (H : GradedInterchange 𝒱 μ ν e) (h𝒱 : iSup 𝒱 = ⊤) : μ = ν := by
  ext x y
  have hx : x ∈ iSup 𝒱 := h𝒱 ▸ Submodule.mem_top
  have hy : y ∈ iSup 𝒱 := h𝒱 ▸ Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem i x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem j y hy => exact H.eq_of_mem hx hy
    | zero => simp
    | add y₁ y₂ _ _ h₁ h₂ => simp [h₁, h₂]
  | zero => simp
  | add x₁ x₂ _ _ h₁ h₂ => simp [h₁, h₂]

/-- Graded commutativity on homogeneous elements: `μ a b = (-1)^(|a|_h |b|_h) • μ b a`
(F l.≈3901). -/
theorem graded_comm (H : GradedInterchange 𝒱 μ ν e) {a b : V} {ia ib : ℤ × ℤ}
    (ha : a ∈ 𝒱 ia) (hb : b ∈ 𝒱 ib) : μ a b = (ia.1 * ib.1).negOnePow • μ b a := by
  have := H.interchange H.unit_mem ha hb H.unit_mem
  simp only [H.μ_unit_left, H.μ_unit_right, H.ν_unit_left, H.ν_unit_right] at this
  rw [H.eq_of_mem ha hb, this]

/-- Graded commutativity, stated for the second product `ν`. -/
theorem graded_comm' (H : GradedInterchange 𝒱 μ ν e) {a b : V} {ia ib : ℤ × ℤ}
    (ha : a ∈ 𝒱 ia) (hb : b ∈ 𝒱 ib) : ν a b = (ia.1 * ib.1).negOnePow • ν b a := by
  rw [← H.eq_of_mem ha hb, ← H.eq_of_mem hb ha]
  exact H.graded_comm ha hb

/-- The mixed associativity `ν (μ a b) c = μ a (ν b c)` on homogeneous elements. -/
theorem ν_μ_assoc_of_mem (H : GradedInterchange 𝒱 μ ν e) {a b c : V} {ia ib ic : ℤ × ℤ}
    (ha : a ∈ 𝒱 ia) (hb : b ∈ 𝒱 ib) (hc : c ∈ 𝒱 ic) : ν (μ a b) c = μ a (ν b c) := by
  have := H.interchange ha hb H.unit_mem hc
  simpa [H.μ_unit_left, H.ν_unit_right] using this

/-- If `V` is spanned by its homogeneous submodules, the common product is associative. -/
theorem assoc (H : GradedInterchange 𝒱 μ ν e) (h𝒱 : iSup 𝒱 = ⊤) (a b c : V) :
    μ (μ a b) c = μ a (μ b c) := by
  have hμν := H.eq h𝒱
  have key : ∀ a : V, ∀ ia, a ∈ 𝒱 ia → ∀ b : V, ∀ ib, b ∈ 𝒱 ib → ∀ c : V, ∀ ic, c ∈ 𝒱 ic →
      μ (μ a b) c = μ a (μ b c) := by
    intro a ia ha b ib hb c ic hc
    have := H.ν_μ_assoc_of_mem ha hb hc
    rwa [← hμν] at this
  have mem : ∀ x : V, x ∈ iSup 𝒱 := fun x => h𝒱 ▸ Submodule.mem_top
  induction mem a using Submodule.iSup_induction' with
  | mem i a ha =>
    induction mem b using Submodule.iSup_induction' with
    | mem j b hb =>
      induction mem c using Submodule.iSup_induction' with
      | mem l c hc => exact key a i ha b j hb c l hc
      | zero => simp
      | add c₁ c₂ _ _ h₁ h₂ => simp [h₁, h₂]
    | zero => simp
    | add b₁ b₂ _ _ h₁ h₂ => simp [h₁, h₂]
  | zero => simp
  | add a₁ a₂ _ _ h₁ h₂ => simp [h₁, h₂]

end GradedInterchange

end ExoticS4.GradedEckmannHilton
