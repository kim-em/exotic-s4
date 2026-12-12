/-
The degree-zero (weight-0) part of a nonnegatively graded idempotent-split algebra as a
standalone nonnegatively graded algebra, and its Hochschild homology (Paper X l. 1761–1768,
`blueprint/notes-A-sec4-5.md` §C.4).
-/
module

public import ExoticS4.Lib.Homological.Hochschild.DirectedGraded

/-!
# The degree-zero algebra and its Hochschild homology

For an `IdempotentSplitAlg A` we form `degreeZero A`, the standalone `IdempotentSplitAlg` whose
weight-`q` morphism spaces are `A`'s weight-0 morphism spaces when `q = 0` and the singleton
`PUnit` when `q > 0`. Its positive-weight chains all vanish, so its Hochschild homology is
concentrated in bidegree `(0, 0)`.

Main statements:

* `chainsDegreeZeroPos_subsingleton`: `q > 0` implies `Chains (degreeZero A) p q` is subsingleton.
* `hhDegreeZero_subsingleton_of_pos_weight` / `hhDegreeZero_subsingleton_of_pos_left`:
  the corresponding vanishing of the Hochschild homology.
* `hhDegreeZero_subsingleton_of_ne`: every bidegree `(p, q) ≠ (0, 0)` is subsingleton.
* `hhZeroZeroEquivFinsupp`: `HH_0(A)_0 ≃ₗ[k] (ι →₀ k)` for any idempotent-split `A`.
* `hhDegreeZeroZeroEquiv`: `HH_0 (degreeZero A) 0 ≃ₗ[k] (ι →₀ k)`.
* `hhDegreeZeroEquivHH`: the weight-zero Hochschild homology of the degree-zero algebra agrees
  with that of `A` in every bar length `p`; in degree zero both are `(ι →₀ k)`, in positive bar
  length both are subsingleton. This is the degree-zero case of Paper X l. 1761–1768.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Hochschild.DirectedGraded

variable {k : Type u} [CommRing k] {ι : Type v}

/-- The degree-zero part `A₀` of `A`: weight-`q` morphisms are `A`'s weight-0 morphisms when
`q = 0`, and the singleton `PUnit` when `q > 0`. Paper X l.1761–1768. -/
def degHom (A : IdempotentSplitAlg k ι) (i j : ι) (q : ℕ) : Type _ :=
  match q with
  | 0 => A.hom i j 0
  | _ + 1 => PUnit

instance (A : IdempotentSplitAlg k ι) (i j : ι) (q : ℕ) : AddCommGroup (degHom A i j q) := by
  cases q with
  | zero => exact A.addCommGroup i j 0
  | succ q => exact inferInstanceAs (AddCommGroup PUnit)

instance (A : IdempotentSplitAlg k ι) (i j : ι) (q : ℕ) : Module k (degHom A i j q) := by
  cases q with
  | zero => exact A.module i j 0
  | succ q => exact inferInstanceAs (Module k PUnit)

/-- The degree-zero morphisms are `A`'s weight-zero morphisms. -/
def degHomZeroEquiv (A : IdempotentSplitAlg k ι) (i j : ι) : degHom A i j 0 ≃ₗ[k] A.hom i j 0 where
  toFun f := f
  invFun f := f
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem degHom_succ (A : IdempotentSplitAlg k ι) (i j : ι) (q : ℕ) :
    degHom A i j (q + 1) = PUnit := rfl

theorem subsingleton_degHom_succ (A : IdempotentSplitAlg k ι) (i j : ι) (q : ℕ) :
    Subsingleton (degHom A i j (q + 1)) := inferInstanceAs (Subsingleton PUnit)

/-- Composition for the degree-zero algebra: `A`'s composition in weight `(0, 0)`, and the unique
map to/from a singleton otherwise. -/
def degComp (A : IdempotentSplitAlg k ι) {i j l : ι} (q₁ q₂ : ℕ) :
    degHom A i j q₁ →ₗ[k] degHom A j l q₂ →ₗ[k] degHom A i l (q₁ + q₂) := by
  cases q₁ with
  | zero =>
    cases q₂ with
    | zero => exact A.comp (i := i) (j := j) (l := l) (q₁ := 0) (q₂ := 0)
    | succ q₂ =>
        exact
          { toFun := fun _ =>
              { toFun := fun _ => (PUnit.unit : degHom A i l (0 + (q₂ + 1)))
                map_add' := by intro g g'; rfl
                map_smul' := by intro c g; rfl }
            map_add' := by intro f f'; rfl
            map_smul' := by intro c f; rfl }
  | succ q₁ =>
    cases q₂ with
    | zero =>
        exact
          { toFun := fun _ =>
              { toFun := fun _ => (PUnit.unit : degHom A i l (q₁ + 1 + 0))
                map_add' := by intro g g'; rfl
                map_smul' := by intro c g; rfl }
            map_add' := by intro f f'; rfl
            map_smul' := by intro c f; rfl }
    | succ q₂ =>
        exact
          { toFun := fun _ =>
              { toFun := fun _ => (PUnit.unit : degHom A i l (q₁ + 1 + (q₂ + 1)))
                map_add' := by intro g g'; rfl
                map_smul' := by intro c g; rfl }
            map_add' := by intro f f'; rfl
            map_smul' := by intro c f; rfl }

/-- The composition in the degree-zero algebra is associative: the only nontrivial case is
weight `(0, 0, 0)`, which is `A.comp_assoc`; every other case lands in a singleton. -/
theorem degComp_assoc (A : IdempotentSplitAlg k ι) {i j l m : ι} (q₁ q₂ q₃ : ℕ)
    (f : degHom A i j q₁) (g : degHom A j l q₂) (h : degHom A l m q₃) :
    degComp A (q₁ + q₂) q₃ (degComp A q₁ q₂ f g) h ≍
      degComp A q₁ (q₂ + q₃) f (degComp A q₂ q₃ g h) := by
  cases q₁ with
  | zero =>
    cases q₂ with
    | zero =>
      cases q₃ with
      | zero => exact A.comp_assoc f g h
      | succ q₃ => rfl
    | succ q₂ =>
      cases q₃ with
      | zero => rfl
      | succ q₃ => rfl
  | succ q₁ =>
    cases q₂ with
    | zero =>
      cases q₃ with
      | zero => rfl
      | succ q₃ => rfl
    | succ q₂ =>
      cases q₃ with
      | zero => rfl
      | succ q₃ => rfl

/-- The degree-zero algebra `A₀` of `A`. -/
def degreeZero (A : IdempotentSplitAlg k ι) : IdempotentSplitAlg k ι where
  hom := degHom A
  addCommGroup := fun i j q => inferInstance
  module := fun i j q => inferInstance
  comp {i j l q₁ q₂} := degComp A q₁ q₂
  comp_assoc := fun {i j l m q₁ q₂ q₃} f g h => degComp_assoc A q₁ q₂ q₃ f g h
  weightZeroDiag i := (degHomZeroEquiv A i i).trans (A.weightZeroDiag i)
  weightZeroOff {i j} hij := by
    show Subsingleton (degHom A i j 0)
    exact A.weightZeroOff hij

variable {A : IdempotentSplitAlg k ι}

/-- The weight-zero morphisms of `degreeZero A` are definitionally those of `A`. -/
theorem degreeZero_hom_zero (A : IdempotentSplitAlg k ι) (i j : ι) :
    (degreeZero A).hom i j 0 = A.hom i j 0 := rfl

theorem subsingleton_degreeZero_hom_succ (A : IdempotentSplitAlg k ι) (i j : ι) (q : ℕ) :
    Subsingleton ((degreeZero A).hom i j (q + 1)) :=
  inferInstanceAs (Subsingleton PUnit)

/-- Every word of positive total weight over `degreeZero A` has an arrow in a positive-weight
slot, which is a singleton; hence its tensor vanishes. -/
theorem tensor_degreeZero_eq_zero_of_pos {p q : ℕ} (hq : 1 ≤ q)
    (w : Word (degreeZero A) p q) : tensor (degreeZero A) w = 0 := by
  have hsum : ∑ r : Fin (p + 1), w.wt r = q := w.wt_sum
  have hex : ∃ r, 1 ≤ w.wt r := by
    by_contra hcon
    simp only [not_exists, not_le] at hcon
    have hzero : ∀ r ∈ Finset.univ, w.wt r = 0 := fun r _ => Nat.lt_one_iff.mp (hcon r)
    rw [Finset.sum_eq_zero hzero] at hsum
    omega
  obtain ⟨r, hr⟩ := hex
  have hsub : Subsingleton
      ((degreeZero A).hom (w.obj r) (w.obj (next r)) (w.wt r)) := by
    obtain ⟨m, hm⟩ : ∃ m, w.wt r = m + 1 := ⟨w.wt r - 1, by omega⟩
    rw [hm]
    exact subsingleton_degHom_succ A (w.obj r) (w.obj (next r)) m
  exact tensor_eq_zero_of_arrow_zero (degreeZero A) w r (Subsingleton.elim _ _)

/-- Positive-weight chains over `degreeZero A` vanish. Paper X l.1761–1768. -/
theorem chainsDegreeZeroPos_subsingleton (A : IdempotentSplitAlg k ι) {p q : ℕ} (hq : 1 ≤ q) :
    Subsingleton (Chains (degreeZero A) p q) :=
  chains_subsingleton_of_forall_tensor_zero _ (tensor_degreeZero_eq_zero_of_pos hq)

/-- `HH_p` of `degreeZero A` vanishes in positive internal weight. Paper X l.1761–1768. -/
theorem hhDegreeZero_subsingleton_of_pos_weight (A : IdempotentSplitAlg k ι)
    {p q : ℕ} (hq : 1 ≤ q) : Subsingleton (HH (degreeZero A) p q) :=
  @hh_subsingleton_of_chains_subsingleton k _ ι (degreeZero A) p q
    (chainsDegreeZeroPos_subsingleton A hq)

/-- `HH_p` of `degreeZero A` vanishes in bidegree `(p, 0)` with `p > 0`. Paper X l.1761–1768. -/
theorem hhDegreeZero_subsingleton_of_pos_left (A : IdempotentSplitAlg k ι)
    {p : ℕ} (hp : 1 ≤ p) : Subsingleton (HH (degreeZero A) p 0) :=
  @hh_subsingleton_of_chains_subsingleton k _ ι (degreeZero A) p 0
    (chains_subsingleton_of_weight_lt_length (degreeZero A) hp)

/-- Every bidegree `(p, q) ≠ (0, 0)` is subsingleton for `degreeZero A`. Paper X l.1761–1768. -/
theorem hhDegreeZero_subsingleton_of_ne (A : IdempotentSplitAlg k ι)
    {p q : ℕ} (h : p ≠ 0 ∨ q ≠ 0) : Subsingleton (HH (degreeZero A) p q) := by
  rcases h with hp | hq
  · cases q with
    | zero => exact hhDegreeZero_subsingleton_of_pos_left A (Nat.pos_of_ne_zero hp)
    | succ q => exact hhDegreeZero_subsingleton_of_pos_weight A (Nat.succ_pos q)
  · exact hhDegreeZero_subsingleton_of_pos_weight A (Nat.pos_of_ne_zero hq)

/-- `HH_0(A)_0` as a finitely supported function on `ι`, for any idempotent-split `A`.
Paper X l.1761–1768. -/
def hhZeroZeroEquivFinsupp (A : IdempotentSplitAlg k ι) : HH A 0 0 ≃ₗ[k] (ι →₀ k) :=
  have : Subsingleton (Chains A 1 0) :=
    chains_subsingleton_of_weight_lt_length A (le_refl 1)
  (hhEquivCyclesOfSubsingleton A 0 0).trans
    ((Submodule.topEquiv (R := k) (M := Chains A 0 0)).trans (chainsZeroZeroEquivFinsupp A))

/-- `HH_0` of the degree-zero algebra, as a finitely supported function on `ι`.
Paper X l.1761–1768. -/
def hhDegreeZeroZeroEquiv (A : IdempotentSplitAlg k ι) :
    HH (degreeZero A) 0 0 ≃ₗ[k] (ι →₀ k) :=
  hhZeroZeroEquivFinsupp (degreeZero A)

/-- **Paper X l. 1761–1768, §C.4**: the degree-zero algebra `A₀` has the same weight-0
Hochschild homology as `A` for every bar length `p` — in `p = 0` both are `(ι →₀ k)`, and in
positive bar length both are subsingleton. -/
def hhDegreeZeroEquivHH (A : IdempotentSplitAlg k ι) (p : ℕ) :
    HH (degreeZero A) p 0 ≃ₗ[k] HH A p 0 := by
  cases p with
  | zero =>
      exact (hhZeroZeroEquivFinsupp (degreeZero A)).trans (hhZeroZeroEquivFinsupp A).symm
  | succ p =>
      letI : Subsingleton (Chains (degreeZero A) (p + 1) 0) :=
        chains_subsingleton_of_weight_lt_length (degreeZero A) (Nat.succ_pos p)
      letI : Subsingleton (Chains A (p + 1) 0) :=
        chains_subsingleton_of_weight_lt_length A (Nat.succ_pos p)
      exact LinearEquiv.ofSubsingleton _ _

end ExoticS4.Hochschild.DirectedGraded
