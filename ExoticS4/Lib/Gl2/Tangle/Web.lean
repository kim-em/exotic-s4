/-
Flat tangles as cut permutations, and their state spaces in the colouring model of paper F,
Lemma 2.2 (F l.1201-1247). This is the object level of the Bar-Natan category of flat tangles
that F l.1213-1219 identifies with the gl₂ disk category.
-/
module

public import ExoticS4.Lib.Gl2.Colour
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Option

/-!
# Flat tangles as cut permutations

A *web* is a compact oriented 1-manifold with boundary, presented as a closed oriented
1-manifold cut at some points. The points of `E` are the arcs; `next p` is the arc that follows
`p`; and the junction between `p` and `next p` is cut when `p = out c` for a label `c : C`. So a
web has, for each `c`, an outgoing end (the head of `out c`) and an incoming end (the tail of
`next (out c)`), and it is closed when `C` is empty.

The orientation is not the orientation of a tangle. It is the orientation of the arcs of a flat
tangle as the boundary of the shaded regions of a checkerboard shading
(Beliakova-Hogancamp-Putyra-Wehrli, arXiv:1903.12194, Proposition 3.4, used at F l.1213-1215).
Its role is to make every surgery `next ↦ swap a a' * next` an orientable saddle: a transposition
changes the number of cycles of a permutation by one. Compare the arc category of
`ExoticS4.Lib.Gl2.Arc`, whose objects are permutations.

A *state* of a web is a colouring `σ : E → Bool` of its arcs that is constant along uncut
junctions (`Web.Adm`). Morphisms of webs will be matrices indexed by colourings, supported on
pairs of states with the same boundary colours (`Web.Supported`).
-/

@[expose] public section

namespace ExoticS4.Gl2.Tangle

open Equiv

/-- A flat tangle with `C` outgoing and `C` incoming ends, as a permutation `next` of its arcs
cut after the arcs `out c`. -/
@[ext]
structure Web (C : Type) (E : Type) where
  /-- The arc following a given arc. -/
  next : Perm E
  /-- The arcs whose heads are the outgoing ends. -/
  out : C → E

namespace Web

variable {C C' E E' E'' : Type}

/-- A colouring is a state when it is constant along the uncut junctions. -/
def Adm (W : Web C E) (σ : E → Bool) : Prop :=
  ∀ p, p ∉ Set.range W.out → σ (W.next p) = σ p

/-- The colours of the outgoing ends. -/
def bdOut (W : Web C E) (σ : E → Bool) (c : C) : Bool := σ (W.out c)

/-- The colours of the incoming ends. -/
def bdIn (W : Web C E) (σ : E → Bool) (c : C) : Bool := σ (W.next (W.out c))

/-- Surgery at the tails of the arcs `a` and `a'`: the arcs preceding them are exchanged. -/
def surgery [DecidableEq E] (W : Web C E) (a a' : E) : Web C E := ⟨swap a a' * W.next, W.out⟩

/-- Add a circle consisting of one arc. -/
def addCircle (W : Web C E) : Web C (Option E) := ⟨optionCongr W.next, some ∘ W.out⟩

/-- Rename the arcs. -/
def relabel (W : Web C E) (e : E ≃ E') : Web C E' := ⟨e.permCongr W.next, e ∘ W.out⟩

@[simp] theorem surgery_next [DecidableEq E] (W : Web C E) (a a' p : E) :
    (W.surgery a a').next p = swap a a' (W.next p) := rfl

@[simp] theorem surgery_out [DecidableEq E] (W : Web C E) (a a' : E) :
    (W.surgery a a').out = W.out := rfl

@[simp] theorem addCircle_next_some (W : Web C E) (p : E) :
    W.addCircle.next (some p) = some (W.next p) := rfl

@[simp] theorem addCircle_next_none (W : Web C E) : W.addCircle.next none = none := rfl

@[simp] theorem addCircle_out (W : Web C E) (c : C) : W.addCircle.out c = some (W.out c) := rfl

@[simp] theorem relabel_next (W : Web C E) (e : E ≃ E') (p : E') :
    (W.relabel e).next p = e (W.next (e.symm p)) := rfl

@[simp] theorem relabel_out (W : Web C E) (e : E ≃ E') (c : C) :
    (W.relabel e).out c = e (W.out c) := rfl

theorem apply_swap_of_eq {σ : E → Bool} [DecidableEq E] {a a' : E} (h : σ a = σ a') (x : E) :
    σ (swap a a' x) = σ x := by
  rw [swap_apply_def]
  split_ifs with h₁ h₂
  · rw [h₁, h]
  · rw [h₂, h]
  · rfl

theorem addCircle_adm {W : Web C E} {τ : Option E → Bool} :
    W.addCircle.Adm τ ↔ W.Adm (τ ∘ some) := by
  constructor
  · intro h p hp
    exact h (some p) (by rintro ⟨c, hc⟩; exact hp ⟨c, Option.some_injective _ hc⟩)
  · intro h p hp
    cases p with
    | none => rfl
    | some p => exact h p (by rintro ⟨c, hc⟩; exact hp ⟨c, congrArg some hc⟩)

theorem relabel_adm {W : Web C E} (e : E ≃ E') {τ : E' → Bool} :
    (W.relabel e).Adm τ ↔ W.Adm (τ ∘ e) := by
  constructor
  · intro h p hp
    have := h (e p) (by rintro ⟨c, hc⟩; exact hp ⟨c, e.injective hc⟩)
    simpa using this
  · intro h p hp
    have := h (e.symm p) (by rintro ⟨c, hc⟩; exact hp ⟨c, by simp [hc]⟩)
    simpa using this

/-! ### Matrices on colourings -/

/-- Matrix multiplication. The notation pins the instance: with `CStarMatrix` in scope, `*`
between matrices of different shapes can elaborate to the multiplication of `CStarMatrix`. -/
scoped notation:70 M:70 " ⬝ " N:71 =>
  @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid M N

variable {R : Type*} [CommRing R]

/-- A matrix on colourings is supported on a pair of webs when its nonzero entries are at pairs
of states with the same boundary colours. -/
def Supported (W : Web C E) (W' : Web C E') (M : Matrix (E → Bool) (E' → Bool) R) : Prop :=
  ∀ σ τ, M σ τ ≠ 0 →
    W.Adm σ ∧ W'.Adm τ ∧ W.bdOut σ = W'.bdOut τ ∧ W.bdIn σ = W'.bdIn τ

/-- The indicator of a proposition, as an element of `R`. -/
noncomputable def chi (p : Prop) : R := by
  classical exact if p then 1 else 0

theorem chi_pos {p : Prop} (h : p) : (chi p : R) = 1 := by
  simp [chi, h]

theorem chi_neg {p : Prop} (h : ¬p) : (chi p : R) = 0 := by
  simp [chi, h]

theorem of_chi_mul_ne_zero {p : Prop} {x : R} (h : chi p * x ≠ 0) : p := by
  by_contra hp
  exact h (by rw [chi_neg hp, zero_mul])

theorem chi_mul_chi (p q : Prop) : (chi p * chi q : R) = chi (p ∧ q) := by
  by_cases hp : p
  · by_cases hq : q
    · rw [chi_pos hp, chi_pos hq, chi_pos ⟨hp, hq⟩, one_mul]
    · rw [chi_neg hq, chi_neg (p := p ∧ q) fun h => hq h.2, mul_zero]
  · rw [chi_neg hp, chi_neg (p := p ∧ q) fun h => hp h.1, zero_mul]

theorem chi_congr {p q : Prop} (h : p ↔ q) : (chi p : R) = chi q := by
  rw [propext h]

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

section

variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] [Fintype E''] [DecidableEq E'']

/-- The identity of a web: the projection onto its states. -/
noncomputable def proj (W : Web C E) : Matrix (E → Bool) (E → Bool) R :=
  Matrix.diagonal fun σ => chi (W.Adm σ)

theorem supported_zero (W : Web C E) (W' : Web C E') :
    Supported W W' (0 : Matrix (E → Bool) (E' → Bool) R) := fun _ _ h => (h rfl).elim

theorem Supported.add {W : Web C E} {W' : Web C E'} {M N : Matrix (E → Bool) (E' → Bool) R}
    (hM : Supported W W' M) (hN : Supported W W' N) : Supported W W' (M + N) := by
  intro σ τ h
  by_cases h' : M σ τ = 0
  · exact hN σ τ (by rwa [Matrix.add_apply, h', zero_add] at h)
  · exact hM σ τ h'

theorem Supported.smul {k : Type*} [Monoid k] [DistribMulAction k R] {W : Web C E}
    {W' : Web C E'} {M : Matrix (E → Bool) (E' → Bool) R} (hM : Supported W W' M) (a : k) :
    Supported W W' (a • M) := by
  intro σ τ h
  refine hM σ τ fun h' => h ?_
  rw [Matrix.smul_apply, h', smul_zero]

theorem Supported.mul {W : Web C E} {W' : Web C E'} {W'' : Web C E''}
    {M : Matrix (E → Bool) (E' → Bool) R} {N : Matrix (E' → Bool) (E'' → Bool) R}
    (hM : Supported W W' M) (hN : Supported W' W'' N) : Supported W W'' (M ⬝ N) := by
  intro σ υ h
  rw [Matrix.mul_apply] at h
  obtain ⟨τ, -, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h₁, -, h₂, h₃⟩ := hM σ τ (left_ne_zero_of_mul hτ)
  obtain ⟨-, h₄, h₅, h₆⟩ := hN τ υ (right_ne_zero_of_mul hτ)
  exact ⟨h₁, h₄, h₂.trans h₅, h₃.trans h₆⟩

theorem Supported.proj_mul {W : Web C E} {W' : Web C E'} {M : Matrix (E → Bool) (E' → Bool) R}
    (hM : Supported W W' M) : W.proj ⬝ M = M := by
  ext σ τ
  rw [proj, Matrix.diagonal_mul]
  by_cases h : M σ τ = 0
  · rw [h, mul_zero]
  · rw [chi_pos (hM σ τ h).1, one_mul]

theorem Supported.mul_proj {W : Web C E} {W' : Web C E'} {M : Matrix (E → Bool) (E' → Bool) R}
    (hM : Supported W W' M) : M ⬝ W'.proj = M := by
  ext σ τ
  rw [proj, Matrix.mul_diagonal]
  by_cases h : M σ τ = 0
  · rw [h, zero_mul]
  · rw [chi_pos (hM σ τ h).2.1, mul_one]

/-- A diagonal matrix is supported between two webs on the same arcs when its entries vanish
off the common states with the same incoming colours. -/
theorem supported_diagonal {W W' : Web C E} (hout : W.out = W'.out) {f : (E → Bool) → R}
    (hf : ∀ σ, f σ ≠ 0 → W.Adm σ ∧ W'.Adm σ ∧ W.bdIn σ = W'.bdIn σ) :
    Supported W W' (Matrix.diagonal f) := by
  intro σ τ h
  rw [Matrix.diagonal_apply] at h
  have hστ : σ = τ := by
    by_contra h'
    exact h (by simp [h'])
  subst hστ
  obtain ⟨h₁, h₂, h₃⟩ := hf σ (by simpa using h)
  exact ⟨h₁, h₂, funext fun c => congrArg σ (congrFun hout c), h₃⟩

theorem supported_proj (W : Web C E) : Supported W W (W.proj : Matrix _ _ R) :=
  supported_diagonal rfl fun σ h =>
    have h' : W.Adm σ := by
      by_contra h'
      exact h (chi_neg h')
    ⟨h', h', rfl⟩

end

end Web

end ExoticS4.Gl2.Tangle
