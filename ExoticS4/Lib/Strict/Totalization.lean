/-
The column filtration of a product totalization: the homological-algebra kernel of the rigidity
lemma (node K.2 of `blueprint/blueprint-F.md`, Section 3.2), which replaces the discreteness
statement of paper F, l.1330-1340.
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module

/-!
# Product totalizations and their column filtration

A `Tower k` is a sequence of complexes `E 0, E 1, …` of `k`-modules (the columns, with vertical
differential `d` of degree `1`) with horizontal maps `δ : E s → E (s + 1)` of degree `0` that
commute with `d` and square to zero. Its product totalization has
`Tot^n = ∏_s (E s)^{n - s}` and `D φ s = (-1)^s d (φ s) + δ (φ (s - 1))`.

Paper F computes spaces of natural transformations as such a totalization: "The end computing
transformations is the totalization of mapping complexes over strings of generators. When the
inputs are free in homological degree zero and the outputs have cohomology only in homological
degree zero, all terms are discrete. The end then gives precisely ordinary natural
transformations of degree `(0,0)`" (F l.1330-1340).

The statements proved here are the precise form of that paragraph, under the weaker hypothesis
that the columns have no cohomology in negative degrees
(`blueprint/blueprint-F.md`, Section 3.2):

* `Tower.exists_primitive`: if `H^{n-s}(E s) = 0` for all `s`, then `H^n(Tot) = 0`.
  For `n < 0` the hypothesis holds as soon as all columns have no negative cohomology.
* `Tower.exists_primitive_of_zeroth`: if `H^{-s}(E s) = 0` for all `s ≥ 1`, a degree-zero
  cocycle of `Tot` whose component in column `0` is a coboundary is a coboundary. So
  `H^0(Tot) → H^0(E 0)` is injective.
* `Tower.exists_cocycle_extending`: if `H^{1-s}(E s) = 0` for all `s ≥ 2`, every cocycle `x` of
  degree `0` in column `0` with `δ x` a coboundary is the zeroth component of a cocycle of
  `Tot`. So the image of `H^0(Tot) → H^0(E 0)` is the kernel of `δ` on `H^0`.

All three are instances of one extension lemma, `Tower.exists_extension`. The filtration is
complete because the totalization is a product: this is where products (ends) and not sums
(coends) are needed, and it is why the bound survives the limit.

Degrees are recorded by submodules of one total module per column, as for
`ExoticS4.GComplex`, so no casts between degrees occur.
-/

@[expose] public section

namespace ExoticS4.Strict

/-- A tower of complexes: columns `E s` with vertical differential `d` (degree `1`) and
horizontal maps `δ : E s → E (s + 1)` (degree `0`) commuting with `d`, with `δ ∘ δ = 0`.
`deg s t` is the part of `E s` of degree `t`. -/
structure Tower (k : Type) [CommRing k] where
  /-- The columns. -/
  E : ℕ → Type
  [acg : ∀ s, AddCommGroup (E s)]
  [mod : ∀ s, Module k (E s)]
  /-- The part of column `s` of degree `t`. -/
  deg : ∀ s, ℤ → Submodule k (E s)
  /-- The vertical differential. -/
  d : ∀ s, E s →ₗ[k] E s
  /-- The horizontal differential. -/
  δ : ∀ s, E s →ₗ[k] E (s + 1)
  d_sq : ∀ s x, d s (d s x) = 0
  δ_sq : ∀ s x, δ (s + 1) (δ s x) = 0
  d_δ : ∀ s x, d (s + 1) (δ s x) = δ s (d s x)
  d_deg : ∀ s t x, x ∈ deg s t → d s x ∈ deg s (t + 1)
  δ_deg : ∀ s t x, x ∈ deg s t → δ s x ∈ deg (s + 1) t

attribute [instance] Tower.acg Tower.mod

namespace Tower

variable {k : Type} [CommRing k] (T : Tower k)

/-- The total module of the product totalization. -/
abbrev Tot : Type := ∀ s, T.E s

/-- The sign `(-1)^s`. -/
def sign (s : ℕ) : k := (-1) ^ s

@[simp] theorem sign_mul_self (s : ℕ) : (sign s : k) * sign s = 1 := by
  simp [sign, ← pow_add, ← two_mul]

theorem sign_succ (s : ℕ) : (sign (s + 1) : k) = -sign s := by
  simp [sign, pow_succ]

/-- The horizontal part of the total differential: `δ` applied to the previous column. -/
def prev (φ : T.Tot) : T.Tot
  | 0 => 0
  | s + 1 => T.δ s (φ s)

/-- The total differential `D φ s = (-1)^s d (φ s) + δ (φ (s - 1))`. -/
def D : T.Tot →ₗ[k] T.Tot where
  toFun φ s := (sign s : k) • T.d s (φ s) + T.prev φ s
  map_add' φ ψ := by
    funext s
    cases s <;> simp [prev]
    module
  map_smul' c φ := by
    funext s
    cases s <;> simp [prev, smul_comm c]

@[simp] theorem D_zero (φ : T.Tot) : T.D φ 0 = T.d 0 (φ 0) := by
  simp [D, prev, sign]

@[simp] theorem D_succ (φ : T.Tot) (s : ℕ) :
    T.D φ (s + 1) = (sign (s + 1) : k) • T.d (s + 1) (φ (s + 1)) + T.δ s (φ s) := rfl

/-- The total differential squares to zero. -/
theorem D_D (φ : T.Tot) : T.D (T.D φ) = 0 := by
  funext s
  rcases s with _ | _ | s
  · simp [T.d_sq]
  · simp [T.d_sq, T.d_δ, sign]
  · simp only [D_succ, map_add, map_smul, T.d_sq, T.d_δ, T.δ_sq, smul_zero, zero_add, add_zero,
      Pi.zero_apply]
    rw [sign_succ (s + 1), neg_smul, neg_add_cancel]

/-- The part of the totalization of total degree `n`: column `s` contributes degree `n - s`. -/
def totDeg (n : ℤ) : Submodule k T.Tot where
  carrier := {φ | ∀ s : ℕ, φ s ∈ T.deg s (n - s)}
  add_mem' ha hb s := add_mem (ha s) (hb s)
  zero_mem' _ := zero_mem _
  smul_mem' c _ ha s := Submodule.smul_mem _ c (ha s)

theorem mem_totDeg {n : ℤ} {φ : T.Tot} : φ ∈ T.totDeg n ↔ ∀ s : ℕ, φ s ∈ T.deg s (n - s) :=
  Iff.rfl

/-- The total differential has degree `1`. -/
theorem D_mem_totDeg {n : ℤ} {φ : T.Tot} (hφ : φ ∈ T.totDeg n) : T.D φ ∈ T.totDeg (n + 1) := by
  intro s
  rcases s with _ | s
  · rw [D_zero]
    have := T.d_deg 0 _ _ (hφ 0)
    simpa [add_sub_right_comm] using this
  · rw [D_succ]
    refine add_mem (Submodule.smul_mem _ _ ?_) ?_
    · have := T.d_deg (s + 1) _ _ (hφ (s + 1))
      rwa [← add_sub_right_comm] at this
    · have := T.δ_deg s _ _ (hφ s)
      have e : n - (s : ℤ) = n + 1 - ((s + 1 : ℕ) : ℤ) := by push_cast; ring
      rwa [e] at this

/-- Column `s` is exact in degree `t`: every cocycle of degree `t` is the differential of an
element of degree `t - 1`. -/
def ColExact (s : ℕ) (t : ℤ) : Prop :=
  ∀ x ∈ T.deg s t, T.d s x = 0 → ∃ y ∈ T.deg s (t - 1), T.d s y = x

/-! ### The extension lemma -/

section Extension

variable (n : ℤ) (c ψ₀ : T.Tot) (m : ℕ)

open Classical in
/-- A solution `y` of degree `n - s` of `(-1)^s d y = z`, if there is one. -/
noncomputable def pick (s : ℕ) (z : T.E s) : T.E s :=
  if h : ∃ y ∈ T.deg s (n - s), (sign s : k) • T.d s y = z then h.choose else 0

/-- The solution of `D ψ = c` that agrees with `ψ₀` in columns `< m` and is chosen column by
column beyond. -/
noncomputable def extend : T.Tot
  | 0 => if 0 < m then ψ₀ 0 else T.pick n 0 (c 0)
  | s + 1 => if s + 1 < m then ψ₀ (s + 1) else T.pick n (s + 1) (c (s + 1) - T.δ s (extend s))

variable {n c ψ₀ m}

theorem pick_spec {s : ℕ} {z : T.E s} (hz : z ∈ T.deg s (n + 1 - s)) (hd : T.d s z = 0)
    (hex : T.ColExact s (n + 1 - s)) :
    T.pick n s z ∈ T.deg s (n - s) ∧ (sign s : k) • T.d s (T.pick n s z) = z := by
  have h : ∃ y ∈ T.deg s (n - s), (sign s : k) • T.d s y = z := by
    obtain ⟨y, hy, hyz⟩ := hex z hz hd
    refine ⟨(sign s : k) • y, Submodule.smul_mem _ _ ?_, ?_⟩
    · have e : n + 1 - (s : ℤ) - 1 = n - s := by ring
      rwa [e] at hy
    · rw [map_smul, smul_smul, sign_mul_self, one_smul, hyz]
  unfold pick
  split
  next h' => exact h'.choose_spec
  next h' => exact absurd h h'

/-- The invariant of the column-by-column construction. -/
theorem extend_spec (hc : c ∈ T.totDeg (n + 1)) (hDc : T.D c = 0)
    (hψ₀ : ∀ s < m, ψ₀ s ∈ T.deg s (n - s)) (heq : ∀ s < m, T.D ψ₀ s = c s)
    (hex : ∀ s, m ≤ s → T.ColExact s (n + 1 - s)) (s : ℕ) :
    T.extend n c ψ₀ m s ∈ T.deg s (n - s) ∧ T.D (T.extend n c ψ₀ m) s = c s ∧
      (s < m → T.extend n c ψ₀ m s = ψ₀ s) := by
  induction s with
  | zero =>
    by_cases h : 0 < m
    · have e : T.extend n c ψ₀ m 0 = ψ₀ 0 := by simp [extend, h]
      refine ⟨e ▸ hψ₀ 0 h, ?_, fun _ => e⟩
      rw [D_zero, e, ← D_zero, heq 0 h]
    · have e : T.extend n c ψ₀ m 0 = T.pick n 0 (c 0) := by simp [extend, h]
      have hd : T.d 0 (c 0) = 0 := by
        have := congrFun hDc 0
        simpa using this
      obtain ⟨h1, h2⟩ := T.pick_spec (hc 0) hd (hex 0 (by omega))
      refine ⟨e ▸ h1, ?_, fun h' => absurd h' h⟩
      rw [D_zero, e]
      simpa [sign] using h2
  | succ s ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    by_cases h : s + 1 < m
    · have e : T.extend n c ψ₀ m (s + 1) = ψ₀ (s + 1) := by simp [extend, h]
      refine ⟨e ▸ hψ₀ _ h, ?_, fun _ => e⟩
      rw [D_succ, e, ih3 (by omega), ← D_succ, heq _ h]
    · set z := c (s + 1) - T.δ s (T.extend n c ψ₀ m s) with hz
      have e : T.extend n c ψ₀ m (s + 1) = T.pick n (s + 1) z := by
        rw [hz]; simp [extend, h]
      have hzdeg : z ∈ T.deg (s + 1) (n + 1 - ((s + 1 : ℕ) : ℤ)) := by
        refine sub_mem (hc (s + 1)) ?_
        have := T.δ_deg s _ _ ih1
        have e' : n - (s : ℤ) = n + 1 - ((s + 1 : ℕ) : ℤ) := by push_cast; ring
        rwa [e'] at this
      have hzd : T.d (s + 1) z = 0 := by
        have h1 : (sign (s + 1) : k) • T.d (s + 1) (c (s + 1)) + T.δ s (c s) = 0 := by
          have := congrFun hDc (s + 1)
          simpa using this
        have h2 : T.δ s (c s) = (sign s : k) • T.δ s (T.d s (T.extend n c ψ₀ m s)) := by
          rw [← ih2]
          rcases s with _ | s
          · simp [sign]
          · rw [D_succ, map_add, map_smul, T.δ_sq, add_zero]
        rw [h2, sign_succ, neg_smul, neg_add_eq_zero] at h1
        have h3 := congrArg (fun x => (sign s : k) • x) h1
        simp only [smul_smul, sign_mul_self, one_smul] at h3
        rw [hz, map_sub, T.d_δ, h3, sub_self]
      obtain ⟨h1, h2⟩ := T.pick_spec hzdeg hzd (hex _ (by omega))
      refine ⟨e ▸ h1, ?_, fun h' => absurd h' h⟩
      rw [D_succ, e, h2, hz, sub_add_cancel]

/-- **Extension lemma.** Let `c` be a cocycle of total degree `n + 1` and let `ψ₀` solve
`D ψ₀ = c` in columns `< m`, with components of degree `n - s` there. If column `s` is exact in
degree `n + 1 - s` for every `s ≥ m`, there is `ψ` of total degree `n` with `D ψ = c` that
agrees with `ψ₀` in columns `< m`. -/
theorem exists_extension (hc : c ∈ T.totDeg (n + 1)) (hDc : T.D c = 0)
    (hψ₀ : ∀ s < m, ψ₀ s ∈ T.deg s (n - s)) (heq : ∀ s < m, T.D ψ₀ s = c s)
    (hex : ∀ s, m ≤ s → T.ColExact s (n + 1 - s)) :
    ∃ ψ ∈ T.totDeg n, T.D ψ = c ∧ ∀ s < m, ψ s = ψ₀ s :=
  ⟨T.extend n c ψ₀ m, fun s => (T.extend_spec hc hDc hψ₀ heq hex s).1,
    funext fun s => (T.extend_spec hc hDc hψ₀ heq hex s).2.1,
    fun s => (T.extend_spec hc hDc hψ₀ heq hex s).2.2⟩

end Extension

/-! ### Consequences -/

/-- **Vanishing.** If column `s` is exact in degree `n - s` for every `s`, every cocycle of total
degree `n` is a coboundary. -/
theorem exists_primitive {n : ℤ} {φ : T.Tot} (hφ : φ ∈ T.totDeg n) (hD : T.D φ = 0)
    (hex : ∀ s : ℕ, T.ColExact s (n - s)) : ∃ ψ ∈ T.totDeg (n - 1), T.D ψ = φ := by
  have hφ' : φ ∈ T.totDeg (n - 1 + 1) := by rwa [sub_add_cancel]
  obtain ⟨ψ, hψ, h, -⟩ := T.exists_extension (ψ₀ := 0) (m := 0) hφ' hD
    (fun s hs => absurd hs (Nat.not_lt_zero s)) (fun s hs => absurd hs (Nat.not_lt_zero s))
    (fun s _ => by rw [sub_add_cancel]; exact hex s)
  exact ⟨ψ, hψ, h⟩

/-- The columns have no cohomology in negative degrees. -/
def NegExact : Prop := ∀ (s : ℕ) (t : ℤ), t < 0 → T.ColExact s t

/-- **Vanishing in negative degrees** (`blueprint-F.md`, Section 3.2; F l.1330-1340). If the
columns have no cohomology in negative degrees, neither does the totalization. -/
theorem exists_primitive_of_neg (h : T.NegExact) {n : ℤ} (hn : n < 0) {φ : T.Tot}
    (hφ : φ ∈ T.totDeg n) (hD : T.D φ = 0) : ∃ ψ ∈ T.totDeg (n - 1), T.D ψ = φ :=
  T.exists_primitive hφ hD fun s => h s _ (by omega)

/-- **Injectivity of `H^0(Tot) → H^0(E 0)`.** If column `s` is exact in degree `-s` for `s ≥ 1`,
a cocycle of total degree `0` whose zeroth component is a coboundary is a coboundary, with a
primitive extending the given one. -/
theorem exists_primitive_of_zeroth {φ : T.Tot} (hφ : φ ∈ T.totDeg 0) (hD : T.D φ = 0)
    (hex : ∀ s : ℕ, 1 ≤ s → T.ColExact s (-s)) {y : T.E 0} (hy : y ∈ T.deg 0 (-1))
    (hyφ : T.d 0 y = φ 0) : ∃ ψ ∈ T.totDeg (-1), T.D ψ = φ ∧ ψ 0 = y := by
  have hφ' : φ ∈ T.totDeg (-1 + 1) := by simpa using hφ
  obtain ⟨ψ, hψ, h, h0⟩ := T.exists_extension (ψ₀ := Function.update 0 0 y) (m := 1) hφ' hD
    (fun s hs => by
      obtain rfl : s = 0 := by omega
      simpa using hy)
    (fun s hs => by
      obtain rfl : s = 0 := by omega
      simpa using hyφ)
    (fun s hs => by
      have := hex s hs
      simpa using this)
  exact ⟨ψ, hψ, h, by simpa using h0 0 Nat.zero_lt_one⟩

/-- **Surjectivity onto the kernel of `δ`.** If column `s` is exact in degree `1 - s` for
`s ≥ 2`, a cocycle `x` of degree `0` in column `0` such that `δ x = d y` with `y` of degree `-1`
in column `1` is the zeroth component of a cocycle of total degree `0`. -/
theorem exists_cocycle_extending (hex : ∀ s : ℕ, 2 ≤ s → T.ColExact s (1 - s))
    {x : T.E 0} (hx : x ∈ T.deg 0 0) (hdx : T.d 0 x = 0)
    {y : T.E 1} (hy : y ∈ T.deg 1 (-1)) (hxy : T.δ 0 x = T.d 1 y) :
    ∃ φ ∈ T.totDeg 0, T.D φ = 0 ∧ φ 0 = x := by
  let ψ₀ : T.Tot := Function.update (Function.update 0 0 x) 1 y
  have h0 : ψ₀ 0 = x := by simp [ψ₀]
  have h1 : ψ₀ 1 = y := by simp [ψ₀]
  obtain ⟨φ, hφ, h, hφ0⟩ := T.exists_extension (n := 0) (c := 0) (ψ₀ := ψ₀) (m := 2)
    (zero_mem _) (map_zero _)
    (fun s hs => by
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      · rw [h0]; simpa using hx
      · rw [h1]; simpa using hy)
    (fun s hs => by
      obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
      · rw [D_zero, h0, hdx]; rfl
      · rw [D_succ, h0, h1, hxy]; simp [sign])
    (fun s hs => by
      have := hex s hs
      simpa using this)
  exact ⟨φ, hφ, h, by rw [hφ0 0 (by omega), h0]⟩

/-- A cocycle of total degree `0` has a cocycle in column `0` whose image under `δ` is the
differential of its component in column `1`: its class in `H^0(E 0)` lies in the kernel of
`δ`. -/
theorem zeroth_of_cocycle {φ : T.Tot} (hD : T.D φ = 0) :
    T.d 0 (φ 0) = 0 ∧ T.δ 0 (φ 0) = T.d 1 (φ 1) := by
  have h0 := congrFun hD 0
  have h1 := congrFun hD 1
  simp only [D_zero, D_succ, Pi.zero_apply] at h0 h1
  have h1' : -(T.d 1 (φ 1)) + T.δ 0 (φ 0) = 0 := by simpa [sign] using h1
  exact ⟨h0, (neg_add_eq_zero.mp h1').symm⟩

end Tower

end ExoticS4.Strict
