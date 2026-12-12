/-
Paper X, Section 14.1: horizontal classes come from length zero.
-/
module

public import ExoticS4.Lib.Algebra.HorizontalPoles

/-!
# Horizontal classes come from length zero (X l.8274-8281, reused X l.8343-8347)

In the inductive step of the proof in Section 14.1 of paper X, the lowest cohomology `H⁰_δ` of a
bar construction carries the increasing filtration by bar length, preserved by the translation
derivative `∂` (X l.8276-8277). The successive quotients embed into `H⁰_δ` of the bar quotients
(X l.8274-8276), whose horizontal subspaces vanish in quantum degrees `q ≤ 0` at positive length
(X l.8266-8270). The paper concludes (X l.8277-8281): "A horizontal class in `q ≤ 0` at positive
filtration degree would have a nonzero horizontal leading class in a positive-length quotient.
[...] Since cohomology commutes with the filtered colimit of the skeleta, the horizontal classes
in the indicated degrees come from length zero." The same argument reduces the horizontal
subspace of the joint `N` side to length zero in Proposition 14.2 (X l.8343-8347).

This file formalizes this algebraic step. A filtration `F : ℕ → AddSubgroup L` is increasing and
exhaustive (the filtered colimit of the skeleta); unlike `HorizontalPoles.IsExhaustiveFiltration`
it need not start from zero, since length zero carries the horizontal classes. The degree
restriction `q ≤ 0` is a subgroup `S` of `L`. The induced connection on the quotient
`F m / F (m - 1)` has no nonzero horizontal vectors in `S` iff `y ∈ S`, `y ∈ F m` and
`∂ y ∈ F (m - 1)` imply `y ∈ F (m - 1)`; this elementwise form is used throughout.

* `mem_zero_of_apply_mem_zero`: if the positive-length quotients have no nonzero horizontal
  vectors in `S`, every `y ∈ S` with `∂ y ∈ F 0` lies in `F 0`; in particular every horizontal
  vector in `S` lies in `F 0` (`mem_zero_of_horizontal`).
* `mem_zero_of_horizontal_of_forall`: the version without degree restriction.
* `noHorizontal_quotient_of_embedding`: the hypothesis on the quotients follows from an
  embedding of `F m / F (m - 1)` into a module with a compatible connection and no nonzero
  horizontal vectors in the relevant degrees ("each successive quotient of that group embeds
  into `H⁰_δ` of the corresponding bar quotient", X l.8274-8276).
* `eq_zero_of_horizontal_of_zero`: if moreover `F 0` has no nonzero horizontal vectors in `S`,
  neither has `L`. Applied to the shifted filtration `m ↦ F (m - 1)` of an exhaustive filtration
  from zero, this recovers `HorizontalPoles.eq_zero_of_horizontal_of_filteredExtension`
  (`eq_zero_of_horizontal_of_filteredExtension'`).

That `∂` preserves the filtration (X l.8276-8277) makes the induced connections on the quotients
well defined, but it is not needed for the argument and is omitted.

**Scope.** Not formalized: the bar construction and its skeletal filtration, the injectivity of
the skeletal inclusions on `H⁰_δ` from nonnegative bounds (X l.8274-8275), the vanishing of the
horizontal subspaces of the positive-length quotients from Lemma 10.3 (X l.8266-8270), and the
identification of the length-zero term with the empty filling (X l.8281-8282).
-/

@[expose] public section

namespace ExoticS4.HorizontalLengthZero

variable {L : Type*} [AddCommGroup L]

/-- **Horizontal classes come from length zero** (X l.8277-8281). Let `F` be an increasing
exhaustive filtration of `L` indexed by `ℕ` and `S` a subgroup (the degrees `q ≤ 0`). If for
every `m > 0` the induced connection on `F m / F (m - 1)` has no nonzero horizontal vectors in
`S`, then every `y ∈ S` with `∂ y ∈ F 0` lies in `F 0`. -/
theorem mem_zero_of_apply_mem_zero {F : ℕ → AddSubgroup L} (hmono : Monotone F)
    (hex : ∀ y, ∃ m, y ∈ F m) {δ : L →+ L} {S : AddSubgroup L}
    (hquot : ∀ m, 0 < m → ∀ y ∈ S, y ∈ F m → δ y ∈ F (m - 1) → y ∈ F (m - 1))
    {y : L} (hyS : y ∈ S) (hy : δ y ∈ F 0) : y ∈ F 0 := by
  obtain ⟨m, hm⟩ := hex y
  induction m with
  | zero => exact hm
  | succ m ih =>
    exact ih (hquot (m + 1) m.succ_pos y hyS hm (hmono (Nat.zero_le _) hy))

/-- Every horizontal vector in `S` lies in filtration level zero (X l.8277-8281). -/
theorem mem_zero_of_horizontal {F : ℕ → AddSubgroup L} (hmono : Monotone F)
    (hex : ∀ y, ∃ m, y ∈ F m) {δ : L →+ L} {S : AddSubgroup L}
    (hquot : ∀ m, 0 < m → ∀ y ∈ S, y ∈ F m → δ y ∈ F (m - 1) → y ∈ F (m - 1))
    {y : L} (hyS : y ∈ S) (hy : δ y = 0) : y ∈ F 0 :=
  mem_zero_of_apply_mem_zero hmono hex hquot hyS (by rw [hy]; exact zero_mem _)

/-- The version of `mem_zero_of_apply_mem_zero` without degree restriction: if the
positive-length quotients have no nonzero horizontal vectors, every `y` with `∂ y ∈ F 0` lies in
`F 0`. -/
theorem mem_zero_of_horizontal_of_forall {F : ℕ → AddSubgroup L} (hmono : Monotone F)
    (hex : ∀ y, ∃ m, y ∈ F m) {δ : L →+ L}
    (hquot : ∀ m, 0 < m → ∀ y, y ∈ F m → δ y ∈ F (m - 1) → y ∈ F (m - 1))
    {y : L} (hy : δ y ∈ F 0) : y ∈ F 0 :=
  mem_zero_of_apply_mem_zero (S := ⊤) hmono hex (fun m hm y _ => hquot m hm y)
    (AddSubgroup.mem_top y) hy

/-- **Embedding of a quotient** (X l.8274-8279). Let `φ : L → G` vanish exactly on `F (m - 1)`
within `F m`, so that it embeds `F m / F (m - 1)` into `G`, and intertwine `∂` on `F m` with a
connection `∂'` on `G`. If `∂'` has no nonzero horizontal vectors in the subgroup `T` and `φ`
maps `S ∩ F m` into `T`, the induced connection on `F m / F (m - 1)` has no nonzero horizontal
vectors in `S`. -/
theorem noHorizontal_quotient_of_embedding {F : ℕ → AddSubgroup L} (hmono : Monotone F)
    {δ : L →+ L} {S : AddSubgroup L} {G : Type*} [AddCommGroup G] {δ' : G →+ G}
    {T : AddSubgroup G} {m : ℕ} (φ : L →+ G) (hker : ∀ y ∈ F m, φ y = 0 ↔ y ∈ F (m - 1))
    (hδ : ∀ y ∈ F m, φ (δ y) = δ' (φ y)) (hST : ∀ y ∈ S, y ∈ F m → φ y ∈ T)
    (hT : ∀ z ∈ T, δ' z = 0 → z = 0) {y : L} (hyS : y ∈ S) (hy : y ∈ F m)
    (hδy : δ y ∈ F (m - 1)) : y ∈ F (m - 1) := by
  refine (hker y hy).1 (hT _ (hST y hyS hy) ?_)
  rw [← hδ y hy]
  exact (hker _ (hmono (Nat.sub_le m 1) hδy)).2 hδy

/-- If moreover `F 0` has no nonzero horizontal vectors in `S`, neither has `L`. -/
theorem eq_zero_of_horizontal_of_zero {F : ℕ → AddSubgroup L} (hmono : Monotone F)
    (hex : ∀ y, ∃ m, y ∈ F m) {δ : L →+ L} {S : AddSubgroup L}
    (hquot : ∀ m, 0 < m → ∀ y ∈ S, y ∈ F m → δ y ∈ F (m - 1) → y ∈ F (m - 1))
    (hzero : ∀ y ∈ S, y ∈ F 0 → δ y = 0 → y = 0) {y : L} (hyS : y ∈ S) (hy : δ y = 0) :
    y = 0 :=
  hzero y hyS (mem_zero_of_horizontal hmono hex hquot hyS hy) hy

/-- `HorizontalPoles.eq_zero_of_horizontal_of_filteredExtension` is the case of
`eq_zero_of_horizontal_of_zero` for the shifted filtration `m ↦ F (m - 1)` of an exhaustive
filtration from zero, whose level zero is `F (-1) = 0`. -/
theorem eq_zero_of_horizontal_of_filteredExtension' {δ : L →+ L} {F : ℤ → AddSubgroup L}
    (hF : HorizontalPoles.IsExhaustiveFiltration F)
    (hquot : ∀ j y, y ∈ F j → δ y ∈ F (j - 1) → y ∈ F (j - 1)) {y : L} (hy : δ y = 0) :
    y = 0 := by
  -- all vectors of `F j` with `j < 0` vanish
  have hneg : ∀ j : ℤ, j < 0 → ∀ x ∈ F j, x = 0 := fun j hj x hx => by
    simpa [hF.eq_bot] using hF.mono (show j ≤ -1 by omega) hx
  refine eq_zero_of_horizontal_of_zero (F := fun m : ℕ => F ((m : ℤ) - 1))
    (fun a b h => hF.mono (by omega)) (fun x => ?_) (S := ⊤)
    (fun m hm x _ hx hδx => ?_) (fun x _ hx _ => ?_) (AddSubgroup.mem_top y) hy
  · obtain ⟨j, hj⟩ := hF.exhaustive x
    by_cases h0 : j < 0
    · exact ⟨0, by rw [hneg j h0 x hj]; exact zero_mem _⟩
    · exact ⟨(j + 1).toNat, by simpa [Int.toNat_of_nonneg (by omega : 0 ≤ j + 1)] using hj⟩
  · have := hquot _ x hx (by simpa [Nat.cast_sub hm, sub_sub] using hδx)
    simpa [Nat.cast_sub hm, sub_sub] using this
  · exact hneg _ (by simp) x hx

end ExoticS4.HorizontalLengthZero
