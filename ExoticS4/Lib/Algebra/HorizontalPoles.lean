/-
Paper X, Lemma 10.3: pole removal and horizontal vectors.
-/
module

public import Mathlib

/-!
# Pole removal and horizontal vectors (X l.6206-6255, core X l.6220-6233)

Section 10.2 of paper X excludes *horizontal vectors*, vectors killed by a connection `∂`, in two
ways (X l.6157-6163): by removing poles from a lattice before localization, and by a filtration
on which the leading action of `∂` is injective. Lemma 10.3 (X l.6206-6208) states that good
modules (Definition 10.2, X l.6176-6198) have no horizontal vectors in negative quantum degree
and that for a lattice generator every horizontal vector lies in the lattice before first-jet
inversion. This file formalizes the algebraic core of its proof (X l.6220-6233).

**Connections.** `A` is a commutative ring with a derivation `D` (the simultaneous derivative on
the scalar ring) and `L` an `A`-module with an additive map `∂ : L → L` satisfying the Leibniz
rule `∂ (a • y) = D a • y + a • ∂ y` (`IsLeibniz`, X l.6165, 6182-6183).

**Pole removal.** Let `s` be a first jet to be inverted. The proof uses that `s` is a nonzero
divisor on the lattice `L` and that `D s` is a nonzero divisor on `L / s L` (X l.6220-6229):
`IsSMulRegular L s` and `IsSMulRegular (QuotSMulTop s L) (D s)`. If `y / s ^ m` is horizontal,
then `s ∂ y = m (D s) y` in `L` (X l.6230-6231). Reduction modulo `s` gives `y ∈ s L`, since `m`
is invertible in characteristic zero; dividing by `s` and repeating removes the pole
(X l.6231-6233). This is `exists_eq_pow_smul_of_smul_eq`. In terms of the localization
`ι : L → L[1/s]` (`IsLocalizedModule.Away s ι`) with a compatible connection,
`mem_range_of_horizontal` says that every horizontal vector of `L[1/s]` lies in the image of
`L`. Iterating over several first jets ("then undo the other inversions in reverse order",
X l.6233) is a repeated application.

**Filtrations.** An exhaustive increasing filtration from zero is encoded as `F : ℤ → AddSubgroup L`
with `F (-1) = ⊥` (`IsExhaustiveFiltration`). Both remaining tests of the proof
(X l.6233-6236) are instances of one statement, `IsExhaustiveFiltration.eq_zero_of_horizontal`:
if every horizontal vector in `F j` lies in `F (j - 1)`, there are no nonzero horizontal vectors
("taking the first filtration stage containing a given vector").
* An increasing generator (Definition 10.2(2), X l.6186-6188, `IsIncreasingGenerator`) has
  `∂ F_j ⊆ F_{j+1}` and injective induced maps `gr_j → gr_{j+1}`; a nonzero vector in
  `F_j \ F_{j-1}` has derivative in `F_{j+1} \ F_j` (`IsIncreasingGenerator.apply_notMem`), so
  it has no nonzero horizontal vectors (`IsIncreasingGenerator.eq_zero_of_horizontal`).
* A filtered extension (X l.6178-6180) has a filtration by `∂`-stable subgroups whose
  successive quotients have no nonzero horizontal vectors
  (`eq_zero_of_horizontal_of_filteredExtension`). For differential submodules the test is
  immediate.

The injectivity statements on quotients are written elementwise: the induced map
`gr_j → gr_{j+1}`, `[y] ↦ [∂ y]`, is injective iff `y ∈ F j` and `∂ y ∈ F j` imply
`y ∈ F (j - 1)`; the induced connection on `F j / F (j - 1)` has no nonzero horizontal vectors
iff `y ∈ F j` and `∂ y ∈ F (j - 1)` imply `y ∈ F (j - 1)`.

**Scope.** Not formalized: the regularity of the first jets on smooth charts (X l.6221-6225,
via Lemma 10.1), the derivation of the two injectivity hypotheses from relative bound zero
(X l.6226-6229), the quantum-degree bookkeeping of Definition 10.2 and Lemma 10.3, and the
second half of Lemma 10.3 on the functor `F(X) = H⁰_δ(X ⊗ D₀)` (X l.6209-6219, 6237-6255).
-/

@[expose] public section

namespace ExoticS4.HorizontalPoles

open Pointwise

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup L] [Module A L]

/-- The additive map `∂ : L → L` is a connection over the derivation `D` of the scalar ring:
it satisfies the Leibniz rule `∂ (a • y) = D a • y + a • ∂ y` (X l.6165, 6182-6183). -/
def IsLeibniz (D : Derivation R A A) (δ : L →+ L) : Prop :=
  ∀ (a : A) (y : L), δ (a • y) = D a • y + a • δ y

/-- If `D s` is a nonzero divisor on `L / s L`, then `D s • y ∈ s L` implies `y ∈ s L`. -/
theorem exists_eq_smul_of_smul_eq {D : Derivation R A A} {s : A}
    (hDs : IsSMulRegular (QuotSMulTop s L) (D s)) {y z : L} (h : D s • y = s • z) :
    ∃ w, y = s • w := by
  have hmem : ∀ x : L, x ∈ s • (⊤ : Submodule A L) ↔ ∃ w, s • w = x := fun x => by
    simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
  have h0 : D s • (Submodule.Quotient.mk y : QuotSMulTop s L) = D s • 0 := by
    rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hmem]
    exact ⟨z, h.symm⟩
  obtain ⟨w, hw⟩ := (hmem y).1 ((Submodule.Quotient.mk_eq_zero _).1 (hDs h0))
  exact ⟨w, hw.symm⟩

/-- **Pole removal** (X l.6229-6233). Let `∂` be a connection on `L` over a commutative
`ℚ`-algebra `A` with derivation `D`, let `s` be a nonzero divisor on `L` and `D s` a nonzero
divisor on `L / s L`. If `s ∂ y = m (D s) y`, the equation expressing that `y / s ^ m` is
horizontal, then `y ∈ s ^ m L`. -/
theorem exists_eq_pow_smul_of_smul_eq [Algebra ℚ A] {D : Derivation R A A} {δ : L →+ L}
    (hδ : IsLeibniz D δ) {s : A} (hs : IsSMulRegular L s)
    (hDs : IsSMulRegular (QuotSMulTop s L) (D s)) :
    ∀ (m : ℕ) (y : L), s • δ y = m • D s • y → ∃ w, y = s ^ m • w := by
  intro m
  induction m with
  | zero => exact fun y _ => ⟨y, by simp⟩
  | succ m ih =>
    intro y h
    -- reduction modulo `s`: `(m + 1) (D s) y ∈ s L`, and `m + 1` is a unit
    obtain ⟨c, hc⟩ : ∃ c : A, c * ((m + 1 : ℕ) : A) = 1 :=
      ⟨algebraMap ℚ A ((m + 1 : ℕ) : ℚ)⁻¹, by
        rw [← map_natCast (algebraMap ℚ A) (m + 1), ← map_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 m.succ_ne_zero), map_one]⟩
    have hy : D s • y = s • (c • δ y) := by
      rw [smul_comm s c, h, ← Nat.cast_smul_eq_nsmul A, smul_smul, hc, one_smul]
    obtain ⟨w, rfl⟩ := exists_eq_smul_of_smul_eq hDs hy
    -- divide by `s`: `s ∂ w = m (D s) w`
    have hw : s • δ w = m • D s • w := by
      apply hs
      have h' := h
      rw [hδ, smul_add, succ_nsmul, smul_comm (D s) s w, add_comm (m • _)] at h'
      change s • s • δ w = s • m • D s • w
      rw [smul_comm s m]
      exact add_left_cancel h'
    obtain ⟨w', rfl⟩ := ih w hw
    exact ⟨w', by rw [pow_succ', mul_smul]⟩

/-- `s D (s ^ m) = m s ^ m D s` for a derivation `D`. -/
theorem mul_apply_pow (D : Derivation R A A) (s : A) (m : ℕ) :
    s * D (s ^ m) = m • (s ^ m * D s) := by
  rcases m with _ | m
  · simp
  · rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, mul_smul_comm, ← mul_assoc,
      ← pow_succ']

/-- **Horizontal vectors of the localization lie in the lattice** (X l.6207-6208, 6229-6233).
Let `ι : L → L'` exhibit `L'` as the localization `L[1/s]`, with connections on `L` and `L'`
intertwined by `ι`. If `s` is a nonzero divisor on `L` and `D s` a nonzero divisor on `L / s L`,
every horizontal vector of `L'` lies in the image of `L`. -/
theorem mem_range_of_horizontal [Algebra ℚ A] {D : Derivation R A A} {δ : L →+ L}
    (hδ : IsLeibniz D δ) {s : A} (hs : IsSMulRegular L s)
    (hDs : IsSMulRegular (QuotSMulTop s L) (D s)) {L' : Type*} [AddCommGroup L'] [Module A L']
    {δ' : L' →+ L'} (hδ' : IsLeibniz D δ') (ι : L →ₗ[A] L') [IsLocalizedModule.Away s ι]
    (hι : ∀ y, δ' (ι y) = ι (δ y)) {z : L'} (hz : δ' z = 0) : z ∈ LinearMap.range ι := by
  have hinj : Function.Injective ι := fun x₁ x₂ h => by
    obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq s h
    exact (hs.pow n) hn
  have hs' : ∀ n : ℕ, Function.Injective (s ^ n • · : L' → L') := fun n x₁ x₂ h => by
    have hu := IsLocalizedModule.map_units (S := .powers s) ι ⟨s ^ n, n, rfl⟩
    apply ((Module.End.isUnit_iff _).1 hu).injective
    simp only [Module.algebraMap_end_apply]
    exact h
  obtain ⟨m, y, hy⟩ := IsLocalizedModule.Away.surj ι s z
  have key : s • δ y = m • D s • y := by
    apply hinj
    rw [map_smul, ← hι, ← hy, hδ', hz, smul_zero, add_zero, smul_smul, mul_apply_pow, map_nsmul,
      map_smul, ← hy, smul_assoc, mul_smul, smul_comm (s ^ m) (D s) z]
  obtain ⟨w, rfl⟩ := exists_eq_pow_smul_of_smul_eq hδ hs hDs m y key
  exact ⟨w, hs' m (show s ^ m • ι w = s ^ m • z by rw [hy, map_smul])⟩

/-! ### Filtrations -/

/-- An exhaustive increasing filtration from zero, `0 = F (-1) ⊆ F 0 ⊆ F 1 ⊆ ⋯`, indexed by `ℤ`
(X l.6179-6180, 6186-6187). -/
structure IsExhaustiveFiltration (F : ℤ → AddSubgroup L) : Prop where
  /-- The filtration is increasing. -/
  mono : Monotone F
  /-- The filtration starts from zero: `F (-1) = 0`. -/
  eq_bot : F (-1) = ⊥
  /-- The filtration is exhaustive. -/
  exhaustive : ∀ y, ∃ j, y ∈ F j

/-- **First filtration stage** (X l.6235-6236). If every horizontal vector of `F j` lies in
`F (j - 1)`, then every horizontal vector vanishes. -/
theorem IsExhaustiveFiltration.eq_zero_of_horizontal {F : ℤ → AddSubgroup L}
    (hF : IsExhaustiveFiltration F) {δ : L →+ L}
    (hstep : ∀ j y, y ∈ F j → δ y = 0 → y ∈ F (j - 1)) {y : L} (hy : δ y = 0) : y = 0 := by
  obtain ⟨j, hj⟩ := hF.exhaustive y
  have key : ∀ n : ℕ, y ∈ F (j - n) := by
    intro n
    induction n with
    | zero => simpa using hj
    | succ n ih => simpa [sub_sub] using hstep _ y ih hy
  have hle : F (j - (j.toNat + 1 : ℕ)) ≤ F (-1) := hF.mono (by omega)
  simpa [hF.eq_bot] using hle (key (j.toNat + 1))

/-- An **increasing generator** (Definition 10.2(2), X l.6186-6188): an exhaustive filtration
`0 = F (-1) ⊆ F 0 ⊆ ⋯` with `∂ F j ⊆ F (j + 1)` such that the induced maps `gr_j → gr_{j+1}`,
`[y] ↦ [∂ y]`, are injective. -/
structure IsIncreasingGenerator (δ : L →+ L) (F : ℤ → AddSubgroup L) : Prop
    extends IsExhaustiveFiltration F where
  /-- The connection raises the filtration index by at most one. -/
  apply_mem : ∀ j y, y ∈ F j → δ y ∈ F (j + 1)
  /-- The leading part `gr_j → gr_{j+1}` of the connection is injective. -/
  gr_injective : ∀ j y, y ∈ F j → δ y ∈ F j → y ∈ F (j - 1)

/-- In an increasing generator, a vector in `F j \ F (j - 1)` has derivative in
`F (j + 1) \ F j` (X l.6234). -/
theorem IsIncreasingGenerator.apply_notMem {δ : L →+ L} {F : ℤ → AddSubgroup L}
    (hF : IsIncreasingGenerator δ F) {j : ℤ} {y : L} (hy : y ∈ F j) (hy' : y ∉ F (j - 1)) :
    δ y ∈ F (j + 1) ∧ δ y ∉ F j :=
  ⟨hF.apply_mem j y hy, fun h => hy' (hF.gr_injective j y hy h)⟩

/-- An increasing generator has no nonzero horizontal vectors (X l.6234-6236). -/
theorem IsIncreasingGenerator.eq_zero_of_horizontal {δ : L →+ L} {F : ℤ → AddSubgroup L}
    (hF : IsIncreasingGenerator δ F) {y : L} (hy : δ y = 0) : y = 0 :=
  hF.toIsExhaustiveFiltration.eq_zero_of_horizontal
    (fun j x hx hx0 => hF.gr_injective j x hx (by rw [hx0]; exact zero_mem _)) hy

/-- **Filtered extensions** (X l.6178-6180, 6235-6236). Let `F` be an exhaustive increasing
filtration from zero by `∂`-stable subgroups such that the induced connection on each quotient
`F j / F (j - 1)` has no nonzero horizontal vectors (`hquot`). Then `∂` has no nonzero horizontal
vectors. The `∂`-stability of the filtration, which makes the induced connections well defined,
is not needed for the argument and is omitted. -/
theorem eq_zero_of_horizontal_of_filteredExtension {δ : L →+ L} {F : ℤ → AddSubgroup L}
    (hF : IsExhaustiveFiltration F)
    (hquot : ∀ j y, y ∈ F j → δ y ∈ F (j - 1) → y ∈ F (j - 1)) {y : L} (hy : δ y = 0) :
    y = 0 :=
  hF.eq_zero_of_horizontal (fun j x hx hx0 => hquot j x hx (by rw [hx0]; exact zero_mem _)) hy

end ExoticS4.HorizontalPoles
