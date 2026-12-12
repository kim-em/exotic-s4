/-
Paper F, proof of Theorem 6.1: the passage maps of a loop surgery and the reduction to the matrix.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Passages of a loop surgery and the reduction to the matrix (F l.≈4015-4075)

In the completion of the proof of Theorem 6.1 of paper F ("The two modules" and "Reduction to
the matrix"), a loop surgery is described by `n` passages. Each passage `a` has a loop
`i(a) ∈ Fin r`, a generator `j(a) ∈ Fin r` and a sign `ε_a = ±1`. For an abelian group `G`
(in the paper the group functor represented by the Hopf algebra `E`) there are two maps:

* `u : G^r → G^n`, `u(y)_a = y_{i(a)}`, repeating the meridian variable along the passages
  of each loop (`Passages.u`);
* `f : G^n → G^r`, `f(x)_j = ∑_{j(a) = j} ε_a x_a`, summing signed passage variables at each
  generator (`Passages.f`).

This file proves the linear algebra used in the reduction to the matrix.

* `Passages.f_u`: with the surgery matrix `A_{ji} = ∑_{i(a) = i, j(a) = j} ε_a`
  (`Passages.matrix`), `f(u(y))_j = ∑_i A_{ji} y_i`, that is `[A] = f ∘ u`.
* `Passages.gen_surjective`: since `A` has no zero row, every generator has a passage.
* Choosing one passage `s j` in each generator gives a section `Passages.fSection` of `f`
  (`Passages.f_fSection`), carrying the sign on the chosen coordinate. Hence
  `Passages.splitEquiv : G^n ≃+ G^r × ker f` with first component `f`, and the other
  coordinates freely parametrize the kernel: `Passages.kerEquiv : ker f ≃+ (Free s → G)`,
  where `Passages.Free s` is the set of the `n - r` unchosen passages
  (`Passages.card_free`).
* All these maps are natural in `G` (`Passages.f_comp`, `Passages.splitEquiv_comp`,
  `Passages.kerEquiv_comp`, ...).

**Scope.** Not formalized here: the identification of the meridian cap module with `O(G^r)`
via `u*` and of the generator cap module with `O(ker f)` (coproduct and antipode argument),
the freeness of `O(G^n)` over `O(G^r)` and the derived tensor identity, the Tor computation
and the Smith reduction.
-/

@[expose] public section

namespace ExoticS4.LoopSurgery

open Finset

/-- The passage data of a loop surgery (F l.≈4017-4020): each of the `n` passages has a loop,
a generator and a sign. -/
structure Passages (r n : ℕ) where
  /-- The loop `i(a)` of the passage `a`. -/
  loop : Fin n → Fin r
  /-- The generator `j(a)` of the passage `a`. -/
  gen : Fin n → Fin r
  /-- The sign `ε_a` of the passage `a`. -/
  sign : Fin n → ℤˣ

namespace Passages

variable {r n : ℕ} (P : Passages r n) (G : Type*) [AddCommGroup G]
variable {H : Type*} [AddCommGroup H]

/-! ### The two homomorphisms and the matrix -/

/-- The map `u : G^r → G^n`, `u(y)_a = y_{i(a)}`, repeating the meridian variable along the
passages of each loop (F l.≈4021-4024). -/
def u : (Fin r → G) →+ (Fin n → G) where
  toFun y a := y (P.loop a)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The map `f : G^n → G^r`, `f(x)_j = ∑_{j(a) = j} ε_a x_a`, summing signed passage variables
at each generator (F l.≈4021-4024). -/
def f : (Fin n → G) →+ (Fin r → G) where
  toFun x j := ∑ a with P.gen a = j, (P.sign a : ℤ) • x a
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [smul_add, sum_add_distrib]

/-- The coordinates of `u`. -/
@[simp] theorem u_apply (y : Fin r → G) (a : Fin n) : P.u G y a = y (P.loop a) := rfl

/-- The coordinates of `f`. -/
theorem f_apply (x : Fin n → G) (j : Fin r) :
    P.f G x j = ∑ a with P.gen a = j, (P.sign a : ℤ) • x a := rfl

/-- The surgery matrix `A_{ji} = ∑_{i(a) = i, j(a) = j} ε_a`: the signed count of the passages
of the loop `i` through the generator `j`. -/
def matrix : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.of fun j i ↦ ∑ a with P.loop a = i ∧ P.gen a = j, (P.sign a : ℤ)

/-- `[A] = f ∘ u`: `f(u(y))_j = ∑_i A_{ji} y_i` (F l.≈4062-4064). -/
theorem f_u (y : Fin r → G) (j : Fin r) :
    P.f G (P.u G y) j = ∑ i, P.matrix j i • y i := by
  simp only [f_apply, u_apply, matrix, Matrix.of_apply, sum_smul, sum_filter, ite_smul,
    zero_smul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases h : P.gen a = j <;> simp [h]

/-- Since `A` has no zero row, every generator has at least one passage (F l.≈4053). -/
theorem gen_surjective (h : ∀ j, P.matrix j ≠ 0) : Function.Surjective P.gen := by
  intro j
  by_contra hj
  simp only [not_exists] at hj
  refine h j (funext fun i ↦ ?_)
  simp [matrix, sum_filter, hj]


/-! ### Splitting `f` by a choice of passages -/

/-- The section of `f` given by a choice `s j` of one passage at each generator `j`: `y_j` goes
to the coordinate `s j`, multiplied by its sign (F l.≈4053-4055). It is a section of `f`
when `j(s j) = j` (`Passages.f_fSection`). -/
def fSection (s : Fin r → Fin n) : (Fin r → G) →+ (Fin n → G) where
  toFun y a := if s (P.gen a) = a then (P.sign a : ℤ) • y (P.gen a) else 0
  map_zero' := by ext; simp
  map_add' x y := by ext a; by_cases h : s (P.gen a) = a <;> simp [h, smul_add]

/-- Signs square to one: `ε_a • ε_a • g = g`. -/
theorem sign_smul_sign_smul (a : Fin n) (g : G) :
    (P.sign a : ℤ) • (P.sign a : ℤ) • g = g := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- The passages not chosen by `s`; they freely parametrize `ker f`. -/
abbrev Free (s : Fin r → Fin n) : Type := {a : Fin n // a ∉ Set.range s}

variable {s : Fin r → Fin n} (hs : ∀ j, P.gen (s j) = j)

include hs

/-- A passage is chosen iff it is the chosen passage of its own generator. -/
theorem mem_range_iff (a : Fin n) : a ∈ Set.range s ↔ s (P.gen a) = a := by
  refine ⟨?_, fun h ↦ ⟨_, h⟩⟩
  rintro ⟨k, rfl⟩
  rw [hs]

/-- There are `n - r` unchosen passages. -/
theorem card_free : Nat.card (Free s) = n - r := by
  classical
  have hinj : Function.Injective s := fun j k h ↦ by rw [← hs j, h, hs]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
    ← Nat.card_eq_fintype_card, Nat.card_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- `f ∘ fSection = id`: choosing one passage at each generator splits `f`
(F l.≈4053-4054). -/
theorem f_fSection (y : Fin r → G) : P.f G (P.fSection G s y) = y := by
  ext j
  rw [f_apply, sum_eq_single_of_mem (s j) (by simp [hs])]
  · simp [fSection, hs, sign_smul_sign_smul]
  · intro b hb hne
    have hb : P.gen b = j := (mem_filter.1 hb).2
    simp [fSection, hb, Ne.symm hne]

/-- The section vanishes on the unchosen passages. -/
theorem fSection_free (y : Fin r → G) (c : Free s) : P.fSection G s y c = 0 := by
  have : s (P.gen c) ≠ c := fun h ↦ c.property ((P.mem_range_iff hs _).2 h)
  simp [fSection, this]

/-- A vector vanishing on the unchosen passages is recovered from its image under `f`. -/
theorem fSection_f_of_free (w : Fin n → G) (hw : ∀ c : Free s, w c = 0) :
    P.fSection G s (P.f G w) = w := by
  ext a
  by_cases ha : s (P.gen a) = a
  · simp only [fSection, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ha, ↓reduceIte]
    rw [f_apply, sum_eq_single_of_mem a (by simp)]
    · exact P.sign_smul_sign_smul G a (w a)
    · intro b hb hne
      have hb : P.gen b = P.gen a := (mem_filter.1 hb).2
      have : b ∉ Set.range s := by
        rw [P.mem_range_iff hs, hb, ha]
        exact Ne.symm hne
      simp [hw ⟨b, this⟩]
  · have : a ∉ Set.range s := by rwa [P.mem_range_iff hs]
    simp [fSection, ha, hw ⟨a, this⟩]

/-- `G^n ≃+ G^r × ker f` with first component `f` (F l.≈4055-4057). -/
def splitEquiv : (Fin n → G) ≃+ (Fin r → G) × (P.f G).ker where
  toFun x := (P.f G x, ⟨x - P.fSection G s (P.f G x), by simp [P.f_fSection G hs]⟩)
  invFun p := P.fSection G s p.1 + p.2
  left_inv x := by simp
  right_inv p := by
    have hp : P.f G p.2 = 0 := p.2.property
    ext <;> simp [P.f_fSection G hs, hp]
  map_add' x y := by
    ext <;> simp [sub_add_sub_comm]

/-- The first component of `splitEquiv` is `f`. -/
@[simp] theorem splitEquiv_fst (x : Fin n → G) : (P.splitEquiv G hs x).1 = P.f G x := rfl

/-- The second component of `splitEquiv` is `x - fSection (f x)`. -/
theorem coe_splitEquiv_snd (x : Fin n → G) :
    ((P.splitEquiv G hs x).2 : Fin n → G) = x - P.fSection G s (P.f G x) := rfl

/-- The extension by zero from the unchosen passages. -/
def extend (z : Free s → G) : Fin n → G := fun a ↦
  if h : s (P.gen a) = a then 0 else z ⟨a, fun h' ↦ h ((P.mem_range_iff hs a).1 h')⟩

/-- The extension by zero restricts to the given values on the unchosen passages. -/
theorem extend_free (z : Free s → G) (c : Free s) : P.extend G hs z c = z c := by
  have : s (P.gen c) ≠ c := fun h ↦ c.property ((P.mem_range_iff hs _).2 h)
  simp [extend, this]

/-- The unchosen coordinates freely parametrize `ker f`, so `ker f ≅ G^{n-r}`
(F l.≈4055-4056). -/
def kerEquiv : (P.f G).ker ≃+ (Free s → G) where
  toFun x c := (x : Fin n → G) c
  invFun z := ⟨P.extend G hs z - P.fSection G s (P.f G (P.extend G hs z)),
    by simp [P.f_fSection G hs]⟩
  left_inv x := by
    have hx : P.f G x = 0 := x.property
    have hfree : ∀ c : Free s,
        ((x : Fin n → G) - P.extend G hs (fun c ↦ (x : Fin n → G) c)) c = 0 := fun c ↦ by
      simp [P.extend_free G hs]
    have key := P.fSection_f_of_free G hs _ hfree
    simp only [map_sub, hx, zero_sub, map_neg] at key
    ext1
    change P.extend G hs (fun c ↦ (x : Fin n → G) c) -
      P.fSection G s (P.f G (P.extend G hs (fun c ↦ (x : Fin n → G) c))) = x
    rw [sub_eq_add_neg, key, add_sub_cancel]
  right_inv z := by
    ext c
    simp [P.extend_free G hs, P.fSection_free G hs]
  map_add' _ _ := rfl

/-- `kerEquiv` restricts a kernel vector to the unchosen passages. -/
@[simp] theorem kerEquiv_apply (x : (P.f G).ker) (c : Free s) :
    P.kerEquiv G hs x c = (x : Fin n → G) c := rfl

omit hs

/-! ### Naturality in `G` -/

variable {G}

/-- `u` is natural in `G`. -/
theorem u_comp (φ : G →+ H) (y : Fin r → G) : P.u H (φ ∘ y) = φ ∘ P.u G y := rfl

/-- `f` is natural in `G`. -/
theorem f_comp (φ : G →+ H) (x : Fin n → G) : P.f H (φ ∘ x) = φ ∘ P.f G x := by
  ext j
  simp [f_apply, map_sum, map_zsmul]

/-- An additive map `G → H` maps `ker f` for `G` to `ker f` for `H`. -/
def kerMap (φ : G →+ H) : (P.f G).ker →+ (P.f H).ker where
  toFun x := ⟨φ ∘ x, by
    have hx : P.f G x = 0 := x.property
    simp [f_comp, hx]⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- `kerMap φ` applies `φ` coordinatewise. -/
@[simp] theorem coe_kerMap (φ : G →+ H) (x : (P.f G).ker) :
    (P.kerMap φ x : Fin n → H) = φ ∘ x := rfl

/-- The section of `f` is natural in `G`. -/
theorem fSection_comp (φ : G →+ H) (s : Fin r → Fin n) (y : Fin r → G) :
    P.fSection H s (φ ∘ y) = φ ∘ P.fSection G s y := by
  ext a
  simp only [fSection, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply]
  split_ifs <;> simp [map_zsmul]

include hs in
/-- `splitEquiv` is natural in `G`. -/
theorem splitEquiv_comp (φ : G →+ H) (x : Fin n → G) :
    P.splitEquiv H hs (φ ∘ x) =
      (φ ∘ (P.splitEquiv G hs x).1, P.kerMap φ (P.splitEquiv G hs x).2) := by
  ext a
  · simp [f_comp]
  · simp [coe_splitEquiv_snd, f_comp, fSection_comp]

include hs in
/-- `kerEquiv` is natural in `G`. -/
theorem kerEquiv_comp (φ : G →+ H) (x : (P.f G).ker) :
    P.kerEquiv H hs (P.kerMap φ x) = φ ∘ P.kerEquiv G hs x := rfl

end Passages

end ExoticS4.LoopSurgery
