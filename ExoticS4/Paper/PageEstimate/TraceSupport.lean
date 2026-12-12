import Mathlib

/-!
# The support of the `δ = 0` part of a mapping torus trace, in bar length zero

This file formalizes Lemma A and Theorem B of `blueprint/spikes/X-page-trace-support.md`
(Section 3) over an abstract heart. The four-holed sphere is the pillowcase, its essential
nonperipheral curves are `γ_u` for `u` a primitive vector of `ℤ²` up to sign, and
`i(γ_u, γ_v) = 2 |det(u, v)|`. A simple object of the heart of Proposition X:7.3
(X 4202–4290) is an irreducibly labelled multicurve: a weight `n`, a slope `u` and a
peripheral part.

The input from the paper is packaged as `TraceHeart`:

* `IsFactor L X Y`: "`L` is a composition factor of the stack `X ⊗ Y`";
* `HomInto L X Y`, `HomOut X Y L`: "`Hom^{δ=0}(L, X ⊗ Y) ≠ 0`", "`Hom^{δ=0}(X ⊗ Y, L) ≠ 0`";
* a nonzero map to or from a simple makes it a composition factor (X:7.3, stacks of labels
  are in the heart);
* the two bending adjunctions (Theorem F:1.1 as used at X 4275–4281);
* the intersection bound (Lemma A): a factor `S_k(γ)` of `S_m(α) ⊗ S_n(β)` satisfies
  `k · i(γ, c) ≤ m · i(α, c) + n · i(β, c)` for every slope `c`.

**Scope.** Computed on the simples, the trace `∫^w hom(w, T w ⊗ g)` has in total degree
`δ = 0` the chains `(f₁, …, f_n; m)` with every `f_i` of `δ = 1` and `m` of `δ = 0`, for all
bar lengths `n` (`FirstPage.lean`, `blueprint/spikes/X-page-first-extensions.md`, Section 1).
The groups `Hom^{δ=0}(L_μ, T L_μ ⊗ g)` treated here are the summand `n = 0`. It is a direct
summand of `H⁰_δ` of the first page (`FirstPage.cocycles_zero_eq_sup`) and in general not all
of it (`jetPage_positive_cocycle`). Nothing in this file controls the cocycles of positive
bar length.

Results, for a linear map `T` of slopes of determinant one (the monodromy of the mapping
torus):

* `TraceHeart.support_det`: if `Hom^{δ=0}(L_μ, T L_μ ⊗ g) ≠ 0`, with `μ` of weight `n` and
  slope `u` and `g` of weight `w` and slope `v`, then
  `w · |det(v, u)| = n · |det(u, T u)| = w · |det(v, T u)|`.
* `TraceHeart.support_halfTwist` (Theorem B): for the half twist `σ(a, b) = (a + b, b)`
  about `c_B` and `g` crossing `c_B`, `n ≥ 1`, `b ≠ 0`, `u + σ u ∝ v` and
  `w · |det(v, u)| = n · b²`.
* `TraceHeart.four_dvd_of_node`: for the node `c_C = γ_{(0,1)}`, `4 ∣ w`. So the trace has
  no class of `δ = 0` and bar length zero at the labels of weight one, two and three on
  `c_C`, in particular at the labels of the two-intersection test of Section 11.5
  (X 7153–7189) and at the adjoint label.
* `TraceHeart.support_fullTwist`: the same for the full twist `τ(a, b) = (a, b + 2a)` about
  `c_C` (Section 6 of the note): `u + τ u ∝ v` and `w · |det(v, u)| = 2 n a²`.
* `TraceHeart.support_unique`: the conditions of Theorem B determine the primitive slope
  and the weight.
* `TraceClasses.act_eq_zero` (Theorem C of the note, Section 4): if the classes of `δ = 0`
  and bar length zero sit at simples with one nonperipheral part, and the trace class of the stack with the node
  is supported on simples with a different nonperipheral part, the node class acts by zero.
  `TraceClasses.act_sq_eq_zero` is the same for the slot class `t = c_B²`.
* `localizedModule_atPrime_subsingleton`: a module killed by `t` vanishes after localization
  at a prime not containing `t`. `DGCat.residueTorOneAt_of_slot_class` in
  `ResidueEdgeCohomology.lean` draws the consequence for the first Tor group under the
  stronger hypothesis that the slot class kills all of `H⁰_δ`, not only bar length zero.

Nothing here proves the hypotheses packaged in `TraceHeart` and `TraceClasses` for the page
category of the paper: they are Proposition X:7.2, Proposition X:7.3, Theorem F:1.1 and the
mapping torus trace (H4) of the note.
-/

namespace ExoticS4.PageTrace

/-- The determinant of two vectors of `ℤ²`. The geometric intersection number of the curves
of slopes `u` and `v` on the four-holed sphere is `2 |det u v|`. -/
def det (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

/-- An irreducibly labelled multicurve of the four-holed sphere: the simple label of highest
weight `weight` on the curve of slope `slope`, with a peripheral part. For `weight = 0`
there is no nonperipheral part. -/
structure Label (P : Type) where
  /-- The highest weight of the label on the nonperipheral curve. -/
  weight : ℕ
  /-- The slope of the nonperipheral curve, a vector of `ℤ²` up to sign. -/
  slope : ℤ × ℤ
  /-- The peripheral part. -/
  periph : P

/-- The half twist about `c_B = γ_{(1,0)}` on slopes. -/
def halfTwist (u : ℤ × ℤ) : ℤ × ℤ := (u.1 + u.2, u.2)

/-- The full twist about `c_C = γ_{(0,1)}` on slopes. -/
def fullTwist (u : ℤ × ℤ) : ℤ × ℤ := (u.1, u.2 + 2 * u.1)

/-- The combinatorial shadow of the heart of Proposition X:7.3 that the support theorem
uses. -/
structure TraceHeart (P : Type) where
  /-- `IsFactor L X Y`: the simple `L` is a composition factor of the stack `X ⊗ Y`. -/
  IsFactor : Label P → Label P → Label P → Prop
  /-- `HomInto L X Y`: there is a nonzero map of `δ = 0` from the simple `L` to `X ⊗ Y`. -/
  HomInto : Label P → Label P → Label P → Prop
  /-- `HomOut X Y L`: there is a nonzero map of `δ = 0` from `X ⊗ Y` to the simple `L`. -/
  HomOut : Label P → Label P → Label P → Prop
  /-- Reflection of labels. -/
  star : Label P → Label P
  /-- Reflection preserves the weight. -/
  star_weight : ∀ L, (star L).weight = L.weight
  /-- Reflection preserves the slope. -/
  star_slope : ∀ L, (star L).slope = L.slope
  /-- A simple with a nonzero map into a stack is a composition factor. -/
  factor_of_homInto : ∀ {L X Y}, HomInto L X Y → IsFactor L X Y
  /-- A simple with a nonzero map from a stack is a composition factor. -/
  factor_of_homOut : ∀ {L X Y}, HomOut X Y L → IsFactor L X Y
  /-- Bending the first factor: `Hom(L, X ⊗ Y) = Hom(X* ⊗ L, Y)`. -/
  bend_left : ∀ {L X Y}, HomInto L X Y → HomOut (star X) L Y
  /-- Bending the second factor: `Hom(L, X ⊗ Y) = Hom(L ⊗ Y*, X)`. -/
  bend_right : ∀ {L X Y}, HomInto L X Y → HomOut L (star Y) X
  /-- **Lemma A.** The intersection bound for composition factors of a stack, divided by
  two. -/
  intersection_bound : ∀ {L X Y}, IsFactor L X Y → ∀ c : ℤ × ℤ,
    (L.weight : ℤ) * |det L.slope c| ≤
      (X.weight : ℤ) * |det X.slope c| + (Y.weight : ℤ) * |det Y.slope c|

namespace TraceHeart

variable {P : Type} (H : TraceHeart P)

theorem det_self (u : ℤ × ℤ) : det u u = 0 := by
  simp only [det]; ring

theorem det_comm_abs (u v : ℤ × ℤ) : |det u v| = |det v u| := by
  rw [show det u v = -det v u by simp only [det]; ring, abs_neg]

/-- **The support of the trace, determinant form.** Let `T` be a map of slopes with
`|det(T u, T u')| = |det(u, u')|` and `Tμ` a label with the weight of `μ` and slope
`T (slope μ)`. If `Hom^{δ=0}(L_μ, L_{Tμ} ⊗ g) ≠ 0` then
`w |det(v, u)| = n |det(u, T u)| = w |det(v, T u)|`. -/
theorem support_det (T : ℤ × ℤ → ℤ × ℤ) {μ Tμ g : Label P}
    (hw : Tμ.weight = μ.weight) (hs : Tμ.slope = T μ.slope)
    (h : H.HomInto μ Tμ g) :
    (g.weight : ℤ) * |det g.slope μ.slope| = (μ.weight : ℤ) * |det μ.slope (T μ.slope)| ∧
      (g.weight : ℤ) * |det g.slope (T μ.slope)| =
        (μ.weight : ℤ) * |det μ.slope (T μ.slope)| := by
  have h1 := H.intersection_bound (H.factor_of_homInto h)
  have h2 := H.intersection_bound (H.factor_of_homOut (H.bend_left h))
  have h3 := H.intersection_bound (H.factor_of_homOut (H.bend_right h))
  simp only [H.star_weight, H.star_slope, hw, hs] at h1 h2 h3
  have a2 := h2 μ.slope
  have a3 := h3 μ.slope
  have b2 := h2 (T μ.slope)
  have b1 := h1 (T μ.slope)
  simp only [det_self, abs_zero, mul_zero, add_zero, zero_add] at a2 a3 b2 b1
  rw [det_comm_abs (T μ.slope) μ.slope] at a2 a3
  constructor <;> omega

/-- A label with a class of `δ = 0` in the trace has a nonperipheral part, as soon as the
label `g` has one that meets some curve. -/
theorem weight_pos_of_homInto {μ Tμ g : Label P} (hw : Tμ.weight = μ.weight)
    (h : H.HomInto μ Tμ g) (c : ℤ × ℤ) (hg : 0 < g.weight) (hc : det g.slope c ≠ 0) :
    0 < μ.weight := by
  have h2 := H.intersection_bound (H.factor_of_homOut (H.bend_left h)) c
  simp only [H.star_weight, hw] at h2
  by_contra h0
  have h0' : μ.weight = 0 := by omega
  simp only [h0', Nat.cast_zero, zero_mul, add_zero] at h2
  have := mul_pos (Int.natCast_pos.mpr hg) (abs_pos.mpr hc)
  omega

/-- **Theorem B.** Let `g = S_w(γ_v)` with `v = (x, y)`, `y ≠ 0` and `w ≥ 1` (a label
crossing `c_B`), and `μ` a label with slope `u = (a, b) ≠ 0`. If
`Hom^{δ=0}(L_μ, σ L_μ ⊗ g) ≠ 0` then `μ` has a nonperipheral part, `b ≠ 0`,
`(2a + b, 2b)` is proportional to `(x, y)` and `w |det(v, u)| = n b²`. -/
theorem support_halfTwist {μ σμ g : Label P}
    (hw : σμ.weight = μ.weight) (hs : σμ.slope = halfTwist μ.slope)
    (h : H.HomInto μ σμ g) (hg : 0 < g.weight) (hy : g.slope.2 ≠ 0) (hu : μ.slope ≠ 0) :
    0 < μ.weight ∧ μ.slope.2 ≠ 0 ∧
      g.slope.1 * (2 * μ.slope.2) = g.slope.2 * (2 * μ.slope.1 + μ.slope.2) ∧
      (g.weight : ℤ) * |det g.slope μ.slope| = (μ.weight : ℤ) * μ.slope.2 ^ 2 := by
  have hpos : 0 < μ.weight :=
    H.weight_pos_of_homInto hw h (1, 0) hg (by simpa [det] using hy)
  obtain ⟨e1, e2⟩ := H.support_det halfTwist hw hs h
  obtain ⟨n, ⟨a, b⟩, _⟩ := μ
  obtain ⟨w, ⟨x, y⟩, _⟩ := g
  simp only [det, halfTwist] at e1 e2 hy hu hpos hg ⊢
  have hdet : a * b - b * (a + b) = -(b ^ 2) := by ring
  rw [hdet, abs_neg, abs_of_nonneg (sq_nonneg b)] at e1 e2
  have hw0 : (w : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hb : b ≠ 0 := by
    rintro rfl
    have : y * a = 0 := by simpa [hg.ne'] using e1
    rcases mul_eq_zero.mp this with h | h
    · exact hy h
    · exact hu (by rw [h]; rfl)
  refine ⟨hpos, hb, ?_, e1⟩
  have heq : |x * b - y * a| = |x * b - y * (a + b)| :=
    mul_left_cancel₀ hw0 (e1.trans e2.symm)
  rcases abs_eq_abs.mp heq with h | h
  · have : y * b = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hy
    · exact absurd h hb
  · linarith

/-- **The node of `C` in `W_B`.** For `g = S_w(c_C)`, `c_C = γ_{(0,1)}`: a class of `δ = 0`
at a label `μ` forces `4 ∣ w`. In particular there is none for `w = 1, 2, 3`. -/
theorem four_dvd_of_node {μ σμ g : Label P}
    (hw : σμ.weight = μ.weight) (hs : σμ.slope = halfTwist μ.slope)
    (h : H.HomInto μ σμ g) (hg : 0 < g.weight) (hv : g.slope = (0, 1)) (hu : μ.slope ≠ 0) :
    4 ∣ g.weight := by
  obtain ⟨-, hb, hprop, hdet⟩ :=
    H.support_halfTwist hw hs h hg (by rw [hv]; exact one_ne_zero) hu
  rw [hv] at hprop hdet
  simp only [det, zero_mul, one_mul, zero_sub, abs_neg] at hprop hdet
  have hb2 : μ.slope.2 = -2 * μ.slope.1 := by linarith
  have ha : μ.slope.1 ≠ 0 := by
    intro h0
    exact hb (by rw [hb2, h0, mul_zero])
  rw [hb2] at hdet
  have h4 : (g.weight : ℤ) * |μ.slope.1| = (4 * μ.weight * |μ.slope.1|) * |μ.slope.1| := by
    rw [hdet, mul_assoc, mul_assoc, abs_mul_abs_self]; ring
  have := mul_right_cancel₀ (abs_ne_zero.mpr ha) h4
  have h5 : (4 : ℤ) ∣ g.weight := ⟨μ.weight * |μ.slope.1|, by rw [this]; ring⟩
  exact_mod_cast h5

/-- The trace of the half twist has no class of `δ = 0` at the labels of weight one, two and
three on the node of `C`. -/
theorem not_homInto_node_of_lt_four {μ σμ g : Label P}
    (hw : σμ.weight = μ.weight) (hs : σμ.slope = halfTwist μ.slope)
    (hg : 0 < g.weight) (hg4 : g.weight < 4) (hv : g.slope = (0, 1)) (hu : μ.slope ≠ 0) :
    ¬ H.HomInto μ σμ g := fun h =>
  absurd (Nat.le_of_dvd hg (H.four_dvd_of_node hw hs h hg hv hu)) (by omega)

/-- **The side of `C`.** Let `g = S_w(γ_v)` with `v = (x, y)`, `x ≠ 0` and `w ≥ 1` (a label
crossing `c_C`), and `μ` a label with slope `u = (a, b) ≠ 0`. If
`Hom^{δ=0}(L_μ, τ L_μ ⊗ g) ≠ 0` for the full twist `τ` about `c_C`, then `μ` has a
nonperipheral part, `a ≠ 0`, `(a, a + b)` is proportional to `(x, y)` and
`w |det(v, u)| = 2 n a²`. -/
theorem support_fullTwist {μ τμ g : Label P}
    (hw : τμ.weight = μ.weight) (hs : τμ.slope = fullTwist μ.slope)
    (h : H.HomInto μ τμ g) (hg : 0 < g.weight) (hx : g.slope.1 ≠ 0) (hu : μ.slope ≠ 0) :
    0 < μ.weight ∧ μ.slope.1 ≠ 0 ∧
      g.slope.1 * (μ.slope.1 + μ.slope.2) = g.slope.2 * μ.slope.1 ∧
      (g.weight : ℤ) * |det g.slope μ.slope| = (μ.weight : ℤ) * (2 * μ.slope.1 ^ 2) := by
  have hpos : 0 < μ.weight :=
    H.weight_pos_of_homInto hw h (0, 1) hg (by simpa [det] using hx)
  obtain ⟨e1, e2⟩ := H.support_det fullTwist hw hs h
  obtain ⟨n, ⟨a, b⟩, _⟩ := μ
  obtain ⟨w, ⟨x, y⟩, _⟩ := g
  simp only [det, fullTwist] at e1 e2 hx hu hpos hg ⊢
  have hdet : a * (b + 2 * a) - b * a = 2 * a ^ 2 := by ring
  rw [hdet, abs_of_nonneg (show (0 : ℤ) ≤ 2 * a ^ 2 by positivity)] at e1 e2
  have hw0 : (w : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have ha : a ≠ 0 := by
    rintro rfl
    have : x * b = 0 := by simpa [hg.ne'] using e1
    rcases mul_eq_zero.mp this with h | h
    · exact hx h
    · exact hu (by rw [h]; rfl)
  refine ⟨hpos, ha, ?_, e1⟩
  have heq : |x * b - y * a| = |x * (b + 2 * a) - y * a| :=
    mul_left_cancel₀ hw0 (e1.trans e2.symm)
  rcases abs_eq_abs.mp heq with h | h
  · have : x * a = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hx
    · exact absurd h ha
  · linarith

end TraceHeart

end ExoticS4.PageTrace

namespace ExoticS4.PageTrace

namespace TraceHeart

variable {P : Type} (H : TraceHeart P)

/-- **The supporting curve is determined.** Two solutions `(u, n)`, `(u', n')` of the
conditions of Theorem B for the same label `g`, with primitive slopes normalized by
`b, b' > 0`, are equal: the curve is `a / b = x / y - 1 / 2` and then the weight is fixed. -/
theorem support_unique {v u u' : ℤ × ℤ} {w n n' : ℤ} (hy : v.2 ≠ 0)
    (hb : 0 < u.2) (hb' : 0 < u'.2) (hc : IsCoprime u.1 u.2) (hc' : IsCoprime u'.1 u'.2)
    (hp : v.1 * (2 * u.2) = v.2 * (2 * u.1 + u.2))
    (hp' : v.1 * (2 * u'.2) = v.2 * (2 * u'.1 + u'.2))
    (hd : w * |det v u| = n * u.2 ^ 2) (hd' : w * |det v u'| = n' * u'.2 ^ 2) :
    u = u' ∧ n = n' := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := u'
  obtain ⟨x, y⟩ := v
  simp only at hy hb hb' hc hc' hp hp' hd hd'
  have hcross : a * b' = a' * b := by
    have h1 : y * (2 * (a * b' - a' * b)) = 0 := by linear_combination b * hp' - b' * hp
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hy
    · linarith
  have hbb' : b ∣ b' := hc.symm.dvd_of_dvd_mul_left ⟨a', by rw [hcross]; ring⟩
  have hb'b : b' ∣ b := hc'.symm.dvd_of_dvd_mul_left ⟨a, by rw [← hcross]; ring⟩
  have hbe : b = b' := Int.dvd_antisymm hb.le hb'.le hbb' hb'b
  subst hbe
  have hae : a = a' := mul_right_cancel₀ hb.ne' hcross
  subst hae
  refine ⟨rfl, ?_⟩
  have : n * b ^ 2 = n' * b ^ 2 := hd.symm.trans hd'
  exact mul_right_cancel₀ (pow_ne_zero 2 hb.ne') this

end TraceHeart

/-! ### The node class annihilates the trace -/

/-- The classes of `δ = 0` and bar length zero of a trace, sorted by the simple object that
carries them, with the action of one class of the endomorphism ring
(`blueprint/spikes/X-page-trace-support.md`, Sections 1(c), 1(d) and 4, as corrected in
`blueprint/spikes/X-page-first-extensions.md`, Section 1).

* `M` is the summand of bar length zero of `H⁰_δ hom(e, i g)` on the first page of the trace
  over the simples, and `at μ` is its summand `Hom^{δ=0}(L_μ, σ L_μ ⊗ g)`
  (`FirstPageData.lengthZeroClasses`). The field `iSup_at` fails for all of `H⁰_δ` when
  there are cocycles of positive bar length (`jetPage_positive_cocycle`).
* `act` is the action of a class `[L_ν]`, for instance the node class `[c_B]`.
* `states μ` is a set of simples over which the stack `L_ν ⊗ L_μ` is a twisted complex
  (the simple constituents of the states of its cube). The trace class of an endomorphism
  of a twisted complex over a set of simples comes from the coend over that set: this is
  `act_mem`. -/
structure TraceClasses (k : Type) [CommRing k] (ι : Type) where
  /-- The classes of `δ = 0`. -/
  M : Type
  [addCommGroup : AddCommGroup M]
  [module : Module k M]
  /-- The classes at a simple. -/
  «at» : ι → Submodule k M
  /-- The classes at the simples span. -/
  iSup_at : ⨆ μ, «at» μ = ⊤
  /-- The action of the class. -/
  act : M →ₗ[k] M
  /-- The simple constituents of the states of the stack. -/
  states : ι → Set ι
  /-- The trace class of the stack is supported on the constituents of its states. -/
  act_mem : ∀ μ, ∀ f ∈ «at» μ, act f ∈ ⨆ L ∈ states μ, «at» L

attribute [instance] TraceClasses.addCommGroup TraceClasses.module

namespace TraceClasses

variable {k : Type} [CommRing k] {ι : Type} (T : TraceClasses k ι)

/-- **Theorem C.** Suppose the simples carrying a class have the same nonperipheral part
(Theorem B), and no constituent of a state of the stack `L_ν ⊗ L_μ` has the nonperipheral
part of `L_μ` (for the node class: the row count of Proposition X:7.3, X 4244–4252). Then
the class acts by zero. -/
theorem act_eq_zero {N : Type} (nonper : ι → N)
    (hsupp : ∀ μ ν, T.at μ ≠ ⊥ → T.at ν ≠ ⊥ → nonper μ = nonper ν)
    (hstates : ∀ μ, ∀ L ∈ T.states μ, nonper L ≠ nonper μ) : T.act = 0 := by
  have key : ∀ μ, ∀ f ∈ T.at μ, T.act f = 0 := by
    intro μ f hf
    by_cases hμ : T.at μ = ⊥
    · rw [hμ, Submodule.mem_bot] at hf
      rw [hf, map_zero]
    · have hbot : (⨆ L ∈ T.states μ, T.at L) = ⊥ := by
        rw [iSup₂_eq_bot]
        intro L hL
        by_contra hne
        exact hstates μ L hL (hsupp L μ hne hμ)
      have := T.act_mem μ f hf
      rwa [hbot, Submodule.mem_bot] at this
  have hle : (⨆ μ, T.at μ) ≤ LinearMap.ker T.act :=
    iSup_le fun μ f hf => LinearMap.mem_ker.mpr (key μ f hf)
  rw [T.iSup_at] at hle
  exact LinearMap.ext fun f => LinearMap.mem_ker.mp (hle Submodule.mem_top)

/-- The slot class `t = c_B²` of the node acts by zero. -/
theorem act_sq_eq_zero {N : Type} (nonper : ι → N)
    (hsupp : ∀ μ ν, T.at μ ≠ ⊥ → T.at ν ≠ ⊥ → nonper μ = nonper ν)
    (hstates : ∀ μ, ∀ L ∈ T.states μ, nonper L ≠ nonper μ) : T.act ∘ₗ T.act = 0 := by
  rw [T.act_eq_zero nonper hsupp hstates, LinearMap.zero_comp]

end TraceClasses

/-- **Localization.** A module killed by an element `t` vanishes after any localization that
inverts `t`. For the ordinary localization at a pin this applies as soon as `t(pin) ≠ 0`
(X 6043–6045). -/
theorem localizedModule_subsingleton_of_smul_eq_zero {A : Type} [CommRing A]
    (S : Submonoid A) {M : Type} [AddCommGroup M] [Module A M] {t : A} (ht : t ∈ S)
    (h : ∀ m : M, t • m = 0) : Subsingleton (LocalizedModule S M) :=
  LocalizedModule.subsingleton_iff.mpr fun m => ⟨t, ht, h m⟩

/-- At a prime `𝔭` (the pin) with `t ∉ 𝔭`, a module killed by `t` has zero localization. -/
theorem localizedModule_atPrime_subsingleton {A : Type} [CommRing A]
    (𝔭 : Ideal A) [𝔭.IsPrime] {M : Type} [AddCommGroup M] [Module A M] {t : A} (ht : t ∉ 𝔭)
    (h : ∀ m : M, t • m = 0) : Subsingleton (LocalizedModule 𝔭.primeCompl M) :=
  localizedModule_subsingleton_of_smul_eq_zero 𝔭.primeCompl ht h

end ExoticS4.PageTrace
