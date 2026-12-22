/-
Paper X, Definition 10.2 and Lemma 10.3: good and positive modules have no horizontal vectors in
negative quantum degree.
-/
module

public import ExoticS4.Lib.Algebra.HorizontalPoles

/-!
# Good and positive modules (X l.6176-6198, 6206-6208, 6229-6236)

Definition 10.2 of paper X (X l.6176-6198) specifies two classes of modules with a connection `∂`
and a quantum grading `q`. The *good* modules form the smallest class containing

1. *lattice generators*: `(H⁰_δ Y)_f`, the localization at a product `f` of first jets of a
   lattice `L = H⁰_δ Y` supported in `q ≥ 0`, where the connection on `L` satisfies the Leibniz
   rule over `A` before localization (X l.6181-6183);
2. *increasing generators*: modules with an exhaustive filtration `0 = F₋₁ ⊆ F₀ ⊆ ⋯` with
   `∂ F_j ⊆ F_{j+1}` and injective induced maps `gr_j → gr_{j+1}` (X l.6186-6188),

and closed under differential submodules and filtered extensions, i.e. modules with an exhaustive
increasing filtration from zero by `∂`-stable submodules whose successive quotients lie in the
class (X l.6177-6180). The *positive* modules are defined by the same operations, with `q > 0`
required for the lattice before localization (X l.6194-6198).

Lemma 10.3 (X l.6206-6208) states that a good module has no nonzero horizontal vectors (vectors
killed by `∂`) in `q < 0`, a positive module none in `q ≤ 0`, and that for a lattice generator
every horizontal vector belongs to the lattice before first-jet inversion. This file proves these
three statements (`IsGoodModule.eq_zero_of_horizontal`, `IsPositiveModule.eq_zero_of_horizontal`,
`IsLatticeGenerator.mem_of_horizontal`), following the proof at X l.6229-6236, from the algebraic
core in `ExoticS4.Lib.Algebra.HorizontalPoles`.

**Encoding.** Both classes are instances of one inductive predicate `GoodClass b`, where the lattice
of a lattice generator is supported in `q ≥ b`: good modules are `GoodClass 0`, positive modules
`GoodClass 1` (the grading is by `ℤ`, so `q > 0` means `q ≥ 1`). A module in the class is an
abelian group `M` with a connection `∂ : M →+ M` and a quantum grading, given by the subgroups
`𝓜 q` of homogeneous vectors of degree `q`. A filtration is a family `F : ℤ → AddSubgroup M` with
`F (-1) = 0` (`HorizontalPoles.IsExhaustiveFiltration`). The successive quotient
`F j / F (j - 1)` (`Subquotient`) carries the connection induced from `∂` (`Subquotient.conn`,
defined because the filtration is `∂`-stable) and the image grading (`Subquotient.grading`).

The horizontal bounds use neither the module structure over the slot ring `T_f`, nor that the
connection has quantum degree two, nor that the filtrations of increasing generators and the
submodules are graded. These conditions are therefore not imposed; the class `GoodClass b`
contains the class of Definition 10.2.

**Lattice generators.** The proof inverts the first jets one at a time (X l.6229-6233). The lattice
generator is the `A`-module `M` with a connection satisfying the Leibniz rule over a derivation
`D` of `A` (`HorizontalPoles.IsLeibniz`), together with a chain of `∂`-stable `A`-submodules
`N 0 ⊆ N 1 ⊆ ⋯ ⊆ N k = M` such that `N (i + 1) = N i [1 / s i]` for first jets `s i`. Here
`N 0` is the image of the lattice `L` and `N i` that of `L [1 / s 0 ⋯ s (i - 1)]`. The proof
uses that `s i` is a nonzero divisor on `N i`, which holds since `N i` embeds into its
localization, and that `D (s i)` is a nonzero divisor on `N i / s i N i`
(X l.6221-6229). The latter is a hypothesis (`IsLatticeGenerator.regular_quot`): in the paper it
follows from relative bound zero of `Y` over `A` and from the smooth charts of Lemma 10.1, neither
of which is formalized here. The ring `A` is a `ℚ`-algebra: the horizontal estimates are in
characteristic zero (X l.6157).

**Scope.** Not formalized: complexes of relative bound zero and the derivation of the regularity
hypothesis from them (X l.6220-6229), and the second half of Lemma 10.3 on the functor
`F(X) = H⁰_δ(X ⊗ D₀)` (X l.6209-6219, 6237-6255).
-/

@[expose] public section

namespace ExoticS4.GoodModules

open ExoticS4.HorizontalPoles

universe u v

variable {M : Type*} [AddCommGroup M]

/-- The restriction of an additive map `∂ : M →+ M` to a `∂`-stable subgroup or submodule `N`. -/
def restrictConn {S : Type*} [SetLike S M] [AddSubgroupClass S M] (δ : M →+ M) (N : S)
    (h : ∀ y ∈ N, δ y ∈ N) : N →+ N where
  toFun y := ⟨δ y, h y y.property⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

@[simp]
theorem coe_restrictConn {S : Type*} [SetLike S M] [AddSubgroupClass S M] (δ : M →+ M) (N : S)
    (h : ∀ y ∈ N, δ y ∈ N) (y : N) : (restrictConn δ N h y : M) = δ y :=
  rfl

/-- The successive quotient `F j / F (j - 1)` of a filtration `F`. -/
abbrev Subquotient (F : ℤ → AddSubgroup M) (j : ℤ) : Type _ :=
  ↥(F j) ⧸ (F (j - 1)).addSubgroupOf (F j)

/-- The grading of `F j / F (j - 1)` induced by a grading `𝓜` of `M`: the homogeneous vectors of
degree `q` are the images of the homogeneous vectors of degree `q` in `F j`. -/
def Subquotient.grading (𝓜 : ℤ → AddSubgroup M) (F : ℤ → AddSubgroup M) (j : ℤ) :
    ℤ → AddSubgroup (Subquotient F j) :=
  fun q => ((𝓜 q).addSubgroupOf (F j)).map (QuotientAddGroup.mk' _)

/-- The connection on `F j / F (j - 1)` induced by a connection `∂` preserving the filtration. -/
def Subquotient.conn (δ : M →+ M) (F : ℤ → AddSubgroup M) (hδ : ∀ j, ∀ y ∈ F j, δ y ∈ F j)
    (j : ℤ) : Subquotient F j →+ Subquotient F j :=
  QuotientAddGroup.map _ _ (restrictConn δ (F j) (hδ j)) fun y hy => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, coe_restrictConn]
    exact hδ (j - 1) y (AddSubgroup.mem_addSubgroupOf.1 hy)

/-- A **lattice generator** (Definition 10.2(1), X l.6181-6183), with its lattice supported in
`q ≥ b`. The `A`-module `M` carries a connection `∂` satisfying the Leibniz rule over the
derivation `D` of `A`. The `∂`-stable `A`-submodules `N 0 ⊆ N 1 ⊆ ⋯ ⊆ N k = M` exhibit `M` as
obtained from the lattice `N 0` by inverting the first jets `s 0, …, s (k - 1)` one at a time:
`N (i + 1) = N i [1 / s i]`. For each `i < k`, `D (s i)` is a nonzero divisor on
`N i / s i N i` (X l.6220-6229), and the lattice `N 0` has no nonzero homogeneous vectors of
degree `q < b`. -/
structure IsLatticeGenerator {A : Type*} [CommRing A] [Algebra ℚ A] (D : Derivation ℚ A A)
    [Module A M] (δ : M →+ M) (𝓜 : ℤ → AddSubgroup M) (b : ℤ) (k : ℕ) (s : ℕ → A)
    (N : ℕ → Submodule A M) : Prop where
  /-- The connection satisfies the Leibniz rule over `D`. -/
  leibniz : IsLeibniz D δ
  /-- The submodules `N i` are `∂`-stable. -/
  apply_mem : ∀ i, ∀ y ∈ N i, δ y ∈ N i
  /-- The chain is increasing. -/
  le_succ : ∀ i < k, N i ≤ N (i + 1)
  /-- `N (i + 1)` is the localization `N i [1 / s i]`. -/
  isLocalized : ∀ i (hi : i < k), IsLocalizedModule.Away (s i) (Submodule.inclusion (le_succ i hi))
  /-- The last stage is all of `M`. -/
  eq_top : N k = ⊤
  /-- `D (s i)` is a nonzero divisor on `N i / s i N i` (X l.6221-6229). -/
  regular_quot : ∀ i < k, IsSMulRegular (QuotSMulTop (s i) (N i)) (D (s i))
  /-- The lattice `N 0` is supported in `q ≥ b`. -/
  support : ∀ q < b, ∀ y ∈ N 0, y ∈ 𝓜 q → y = 0

/-- **Horizontal vectors of a lattice generator lie in the lattice** (Lemma 10.3, X l.6207-6208,
proof X l.6229-6233). -/
theorem IsLatticeGenerator.mem_of_horizontal {A : Type*} [CommRing A] [Algebra ℚ A]
    {D : Derivation ℚ A A} [Module A M] {δ : M →+ M} {𝓜 : ℤ → AddSubgroup M} {b : ℤ} {k : ℕ}
    {s : ℕ → A} {N : ℕ → Submodule A M} (h : IsLatticeGenerator D δ 𝓜 b k s N) {z : M}
    (hz : δ z = 0) : z ∈ N 0 := by
  have hleib : ∀ i, IsLeibniz D (restrictConn δ (N i) (h.apply_mem i)) := fun i a y =>
    Subtype.ext (by simp [h.leibniz a y])
  -- undo the inversions in reverse order
  have key : ∀ n, n ≤ k → z ∈ N (k - n) := by
    intro n
    induction n with
    | zero => intro _; simp [h.eq_top]
    | succ n ih =>
      intro hn
      set i := k - (n + 1)
      have hi : i < k := by omega
      have hi' : i + 1 = k - n := by omega
      have hzi : z ∈ N (i + 1) := hi' ▸ ih (by omega)
      have := h.isLocalized i hi
      let ι := Submodule.inclusion (h.le_succ i hi)
      -- `s i` is a nonzero divisor on `N i`, since `N i` embeds into its localization
      have hs : IsSMulRegular (N i) (s i) := fun x y hxy => by
        have hu := IsLocalizedModule.map_units (S := .powers (s i)) ι ⟨s i, 1, pow_one _⟩
        apply Submodule.inclusion_injective (h.le_succ i hi)
        apply ((Module.End.isUnit_iff _).1 hu).injective
        simp only [Module.algebraMap_end_apply]
        simpa only [map_smul] using congrArg ι hxy
      obtain ⟨w, hw⟩ := mem_range_of_horizontal (hleib i) hs (h.regular_quot i hi) (hleib (i + 1))
        ι (fun y => rfl) (z := ⟨z, hzi⟩) (Subtype.ext (by simp [hz]))
      have : (w : M) = z := congrArg Subtype.val hw
      exact this ▸ w.property
  simpa using key k le_rfl

/-- **The class of Definition 10.2** (X l.6176-6198), with lattices supported in `q ≥ b`: the
smallest class of abelian groups `M` with a connection `∂` and a quantum grading `𝓜` that contains
the lattice generators with lattice supported in `q ≥ b` (`IsLatticeGenerator`) and the
increasing generators (`HorizontalPoles.IsIncreasingGenerator`), and is closed under `∂`-stable
subgroups and filtered extensions. The good modules are `GoodClass 0`, the positive modules
`GoodClass 1`. -/
inductive GoodClass (b : ℤ) :
    (M : Type u) → [AddCommGroup M] → (ℤ → AddSubgroup M) → (M →+ M) → Prop
  /-- Lattice generators (Definition 10.2(1), X l.6181-6183). -/
  | lattice {M : Type u} [AddCommGroup M] {𝓜 : ℤ → AddSubgroup M} {δ : M →+ M}
      {A : Type v} [CommRing A] [Algebra ℚ A] [Module A M] (D : Derivation ℚ A A) (k : ℕ)
      (s : ℕ → A) (N : ℕ → Submodule A M) (h : IsLatticeGenerator D δ 𝓜 b k s N) :
      GoodClass b M 𝓜 δ
  /-- Increasing generators (Definition 10.2(2), X l.6186-6188). -/
  | increasing {M : Type u} [AddCommGroup M] {𝓜 : ℤ → AddSubgroup M} {δ : M →+ M}
      (F : ℤ → AddSubgroup M) (h : IsIncreasingGenerator δ F) : GoodClass b M 𝓜 δ
  /-- Differential submodules (X l.6178). -/
  | submodule {M : Type u} [AddCommGroup M] {𝓜 : ℤ → AddSubgroup M} {δ : M →+ M}
      (h : GoodClass b M 𝓜 δ) (N : AddSubgroup M) (hN : ∀ y ∈ N, δ y ∈ N) :
      GoodClass b N (fun q => (𝓜 q).addSubgroupOf N) (restrictConn δ N hN)
  /-- Filtered extensions (X l.6178-6180): an exhaustive increasing filtration from zero by
  `∂`-stable subgroups whose successive quotients lie in the class. -/
  | extension {M : Type u} [AddCommGroup M] {𝓜 : ℤ → AddSubgroup M} {δ : M →+ M}
      (F : ℤ → AddSubgroup M) (hF : IsExhaustiveFiltration F) (hδ : ∀ j, ∀ y ∈ F j, δ y ∈ F j)
      (h : ∀ j, GoodClass b (Subquotient F j) (Subquotient.grading 𝓜 F j)
        (Subquotient.conn δ F hδ j)) :
      GoodClass b M 𝓜 δ

/-- **Good modules** (Definition 10.2, X l.6176-6193): lattices supported in `q ≥ 0`. -/
abbrev IsGoodModule (M : Type u) [AddCommGroup M] (𝓜 : ℤ → AddSubgroup M) (δ : M →+ M) : Prop :=
  GoodClass.{u, v} 0 M 𝓜 δ

/-- **Positive modules** (Definition 10.2, X l.6194-6198): lattices supported in `q > 0`. -/
abbrev IsPositiveModule (M : Type u) [AddCommGroup M] (𝓜 : ℤ → AddSubgroup M) (δ : M →+ M) :
    Prop :=
  GoodClass.{u, v} 1 M 𝓜 δ

/-- A filtration step with a degree restriction (X l.6235-6236): if every horizontal vector of
`F j` lying in `S` lies in `F (j - 1)`, then every horizontal vector in `S` vanishes. -/
theorem eq_zero_of_horizontal_of_mem {F : ℤ → AddSubgroup M}
    (hF : IsExhaustiveFiltration F) {δ : M →+ M} {S : Set M}
    (hstep : ∀ j y, y ∈ S → y ∈ F j → δ y = 0 → y ∈ F (j - 1)) {y : M} (hyS : y ∈ S)
    (hy : δ y = 0) : y = 0 := by
  obtain ⟨j, hj⟩ := hF.exhaustive y
  have key : ∀ n : ℕ, y ∈ F (j - n) := by
    intro n
    induction n with
    | zero => simpa using hj
    | succ n ih => simpa [sub_sub] using hstep _ y hyS ih hy
  have hle : F (j - (j.toNat + 1 : ℕ)) ≤ F (-1) := hF.mono (by omega)
  simpa [hF.eq_bot] using hle (key (j.toNat + 1))

/-- **No horizontal vectors below the lattice bound** (Lemma 10.3, X l.6206-6207, proof
X l.6229-6236): a module in `GoodClass b` has no nonzero horizontal vectors of degree `q < b`. -/
theorem GoodClass.eq_zero_of_horizontal {b : ℤ} {M : Type u} [AddCommGroup M]
    {𝓜 : ℤ → AddSubgroup M} {δ : M →+ M} (h : GoodClass.{u, v} b M 𝓜 δ) {q : ℤ} (hq : q < b)
    {z : M} (hz : z ∈ 𝓜 q) (hδz : δ z = 0) : z = 0 := by
  induction h generalizing q with
  | lattice D k s N h => exact h.support q hq z (h.mem_of_horizontal hδz) hz
  | increasing F h => exact h.eq_zero_of_horizontal hδz
  | submodule h N hN ih =>
    exact Subtype.ext (ih hq hz (congrArg Subtype.val hδz))
  | @extension M _ 𝓜 δ F hF hδ h ih =>
    refine eq_zero_of_horizontal_of_mem hF (S := (𝓜 q : Set M)) (fun j y hyS hyj hy0 => ?_) hz hδz
    have hmk : (QuotientAddGroup.mk ⟨y, hyj⟩ : Subquotient F j) = 0 :=
      ih j hq ⟨⟨y, hyj⟩, AddSubgroup.mem_addSubgroupOf.2 hyS, rfl⟩
        (by
          change QuotientAddGroup.mk (restrictConn δ (F j) (hδ j) ⟨y, hyj⟩) = 0
          rw [QuotientAddGroup.eq_zero_iff]
          exact AddSubgroup.mem_addSubgroupOf.2 (by simp [hy0]))
    exact AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 hmk)

/-- **Good modules have no horizontal vectors in `q < 0`** (Lemma 10.3, X l.6206). -/
theorem IsGoodModule.eq_zero_of_horizontal {M : Type u} [AddCommGroup M]
    {𝓜 : ℤ → AddSubgroup M} {δ : M →+ M} (h : IsGoodModule.{u, v} M 𝓜 δ) {q : ℤ} (hq : q < 0)
    {z : M} (hz : z ∈ 𝓜 q) (hδz : δ z = 0) : z = 0 :=
  GoodClass.eq_zero_of_horizontal h hq hz hδz

/-- **Positive modules have no horizontal vectors in `q ≤ 0`** (Lemma 10.3, X l.6206-6207). -/
theorem IsPositiveModule.eq_zero_of_horizontal {M : Type u} [AddCommGroup M]
    {𝓜 : ℤ → AddSubgroup M} {δ : M →+ M} (h : IsPositiveModule.{u, v} M 𝓜 δ) {q : ℤ}
    (hq : q ≤ 0) {z : M} (hz : z ∈ 𝓜 q) (hδz : δ z = 0) : z = 0 :=
  GoodClass.eq_zero_of_horizontal h (by omega) hz hδz

end ExoticS4.GoodModules
