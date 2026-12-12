/-
Graded `I`-adic completion, graded Nakayama lemma, and graded inverse-limit recovery
for positively graded commutative rings and bounded-below graded modules.
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.Linarith

/-!
# Graded `I`-adic completion, graded Nakayama lemma, and graded inverse-limit recovery

This module formalizes the commutative and homological algebra of positively graded rings and
bounded-below `ℤ`-graded modules behind Paper X §6.5 (l. 3651–3667) and
`blueprint/notes-B-sec6-7.md` §C.11:

* **Irrelevant ideal of an `ℕ`-graded ring** (`𝒜 : ℕ → AddSubgroup R`, `[GradedRing 𝒜]`):
  - `degZeroSubring 𝒜 : Subring R` and the degree-`0` projection `degZeroProj 𝒜 : R →+* R₀`.
  - `irrelevantIdeal 𝒜 : Ideal R`, with `mem_irrelevantIdeal_iff`, `irrelevantIdeal_eq_iSup`,
    and `irrelevantIdeal_isHomogeneous`.
  - `pow_irrelevantIdeal_component_eq_zero`: every `x ∈ (irrelevantIdeal 𝒜) ^ n` has vanishing
    degree-`d` component for all `d < n`.
  - `iInf_pow_irrelevantIdeal_eq_bot`: `⨅ n : ℕ, (irrelevantIdeal 𝒜) ^ n = ⊥` (graded Krull
    intersection for `R`, without any Noetherian hypothesis).

* **Bounded-below `ℤ`-graded modules and the Graded Nakayama Lemma**:
  - `GradedMod 𝒜 ℳ`: an `R`-module `M` with an internal `ℤ`-grading `ℳ : ℤ → AddSubgroup M`
    and compatible scalar action `𝒜 d • ℳ q ⊆ ℳ (q + d)`.
  - `BoundedBelow ℳ q₀`: `∀ q < q₀, ℳ q = ⊥`.
  - `pow_irrelevantIdeal_smul_component_eq_zero`: every `x ∈ I ^ n • ⊤` has vanishing degree-`q`
    component for all `q < q₀ + n`.
  - `iInf_pow_smul_eq_bot`: `⨅ n : ℕ, I ^ n • ⊤ = ⊥` without Noetherian hypotheses.
  - `graded_nakayama_eq_bot`, `graded_nakayama_submodule`, `graded_nakayama_surjective`,
    `graded_nakayama_surjective_iff`, `graded_nakayama_injective_of_split`,
    `graded_nakayama_bijective_of_projective`, `graded_nakayama_bijective_of_free`.

* **Degreewise stabilization and graded inverse-limit recovery** (§C.11):
  - `quotientDegreeEquivOfLt`: `ℳ q ≃ₗ[R₀] (M / I^n M)_q` for `q < q₀ + n`.
  - `invLimitDegEquiv` and `gradedInverseLimitEquiv`: the canonical graded `R`-module isomorphism
    `M ≃ₗ[R] GradedInvLimit 𝒜 ℳ` for every bounded-below `M`.

* **Graded chain complexes and homogeneous Hom recovery** (Paper X l. 3651–3667):
  - `gradedComplexHomologyEquivModPow`: `H^h(P)_q ≃ₗ[R₀] H^h(P / I^n P)_q` for `q < q₀ + n`.
  - `gradedComplex_iso_iff_mod_pow` and `gradedComplex_quasiIso_iff_mod_pow`: isomorphism and
    quasi-isomorphism of homogeneous chain maps are detected modulo `I^n` in degrees `q < q₀ + n`.
  - `homGradedInverseLimitEquiv`: `Hom^{gr}_R(M, N) ≃ₗ[R₀] varprojlim_n Hom^{gr}(M/I^n, N/I^n)`
    for any graded `M` and bounded-below `N`, plus finite-level stabilization
    `homGr_modPow_injective_of_generatedInDegLe` and `homGrModPowEquivOfBasisDegLe`.
-/

@[expose] public noncomputable section

open scoped DirectSum Pointwise

namespace ExoticS4.GradedCompletionLimit

theorem directSum_finset_sum_apply {ι α : Type*} {β : ι → Type*}
    [∀ i, AddCommMonoid (β i)] (s : Finset α) (f : α → ⨁ i, β i) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i :=
  map_sum (DFinsupp.evalAddMonoidHom i) f s

theorem addSubgroup_coe_sum {G α : Type*} [AddCommGroup G] (H : AddSubgroup G)
    (s : Finset α) (f : α → H) :
    ((∑ a ∈ s, f a : H) : G) = ∑ a ∈ s, (f a : G) :=
  map_sum H.subtype f s

/-! ### Section 1: Degree-zero subring and irrelevant ideal of an `ℕ`-graded ring -/

section IrrelevantIdeal

variable {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜]

/-- The degree-`0` piece `𝒜 0` of an `ℕ`-graded ring as a subring of `R`. -/
def degZeroSubring : Subring R where
  carrier := 𝒜 0
  mul_mem' := fun {a b} ha hb ↦ by
    simpa using SetLike.GradedMul.mul_mem ha hb
  one_mem' := SetLike.GradedOne.one_mem
  add_mem' := fun ha hb ↦ (𝒜 0).add_mem ha hb
  zero_mem' := (𝒜 0).zero_mem
  neg_mem' := fun ha ↦ (𝒜 0).neg_mem ha

@[simp]
theorem mem_degZeroSubring {r : R} : r ∈ degZeroSubring 𝒜 ↔ r ∈ 𝒜 0 := Iff.rfl

/-- Antidiagonal formula for the degree-`d` component of a product in an `ℕ`-graded ring. -/
theorem decompose_mul_eq_sum (x y : R) (d : ℕ) :
    (DirectSum.decompose 𝒜 (x * y) d : R) =
      ∑ p ∈ Finset.antidiagonal d,
        (DirectSum.decompose 𝒜 x p.fst : R) * (DirectSum.decompose 𝒜 y p.snd : R) := by
  classical
  have hmul :
      x * y =
        ∑ i ∈ (DirectSum.decompose 𝒜 x).support,
          ∑ j ∈ (DirectSum.decompose 𝒜 y).support,
            (DirectSum.decompose 𝒜 x i : R) * (DirectSum.decompose 𝒜 y j : R) := by
    conv_lhs =>
      rw [← DirectSum.sum_support_decompose 𝒜 x, ← DirectSum.sum_support_decompose 𝒜 y]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [hmul, DirectSum.decompose_sum]
  simp_rw [DirectSum.decompose_sum, directSum_finset_sum_apply, addSubgroup_coe_sum]
  have hterm :
      ∀ i j : ℕ,
        (DirectSum.decompose 𝒜
          ((DirectSum.decompose 𝒜 x i : R) * (DirectSum.decompose 𝒜 y j : R)) d : R) =
          if i + j = d then
            (DirectSum.decompose 𝒜 x i : R) * (DirectSum.decompose 𝒜 y j : R)
          else 0 := by
    intro i j
    have hmem :
        (DirectSum.decompose 𝒜 x i : R) * (DirectSum.decompose 𝒜 y j : R) ∈ 𝒜 (i + j) :=
      SetLike.GradedMul.mul_mem (DirectSum.decompose 𝒜 x i).property
        (DirectSum.decompose 𝒜 y j).property
    split_ifs with hij
    · subst hij
      exact DirectSum.decompose_of_mem_same 𝒜 hmem
    · exact DirectSum.decompose_of_mem_ne 𝒜 hmem hij
  simp_rw [hterm]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ p) ?_ ?_ ?_ ?_
  · intro p _ hne
    rw [Finset.mem_product]
    have hne1 : (DirectSum.decompose 𝒜 x p.fst : R) ≠ 0 := left_ne_zero_of_mul hne
    have hne2 : (DirectSum.decompose 𝒜 y p.snd : R) ≠ 0 := right_ne_zero_of_mul hne
    refine ⟨?_, ?_⟩
    · rw [DFinsupp.mem_support_iff]
      intro h0
      exact hne1 (by simp [h0])
    · rw [DFinsupp.mem_support_iff]
      intro h0
      exact hne2 (by simp [h0])
  · intro _ _ _ _ _ _ h
    exact h
  · intro p _ hne
    have hij : p.fst + p.snd = d := by
      by_contra h
      exact hne (by rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)])
    refine ⟨p, Finset.mem_antidiagonal.mpr hij, ?_, rfl⟩
    simpa [hij] using hne
  · intro p hp _
    exact (ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_antidiagonal.mp hp) h)).symm

/-- The degree-`0` component of a product is the product of the degree-`0` components. -/
theorem decompose_mul_zero (x y : R) :
    (DirectSum.decompose 𝒜 (x * y) 0 : R) =
      (DirectSum.decompose 𝒜 x 0 : R) * (DirectSum.decompose 𝒜 y 0 : R) := by
  rw [decompose_mul_eq_sum]
  simp

/-- The canonical ring homomorphism projecting `R` onto its degree-`0` subring `𝒜 0`. -/
def degZeroProj : R →+* degZeroSubring 𝒜 where
  toFun x := ⟨(DirectSum.decompose 𝒜 x 0 : R), (DirectSum.decompose 𝒜 x 0).property⟩
  map_one' := by
    apply Subtype.ext
    simpa using DirectSum.decompose_of_mem_same 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜))
  map_mul' x y := by
    apply Subtype.ext
    exact decompose_mul_zero 𝒜 x y
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' x y := by
    apply Subtype.ext
    simp

@[simp]
theorem coe_degZeroProj (x : R) :
    (degZeroProj 𝒜 x : R) = (DirectSum.decompose 𝒜 x 0 : R) := rfl

theorem degZeroProj_of_mem {r : R} (hr : r ∈ 𝒜 0) :
    (degZeroProj 𝒜 r : R) = r :=
  DirectSum.decompose_of_mem_same 𝒜 hr

theorem degZeroProj_surjective : Function.Surjective (degZeroProj 𝒜) := by
  intro r
  refine ⟨r.val, Subtype.ext ?_⟩
  exact degZeroProj_of_mem 𝒜 r.property

/-- The irrelevant ideal `I = ⨁_{d > 0} 𝒜 d` of an `ℕ`-graded ring, defined as the kernel
of the degree-`0` projection `degZeroProj 𝒜`. -/
def irrelevantIdeal : Ideal R := RingHom.ker (degZeroProj 𝒜)

/-- Membership in `irrelevantIdeal 𝒜` is equivalent to vanishing of the degree-`0` component. -/
theorem mem_irrelevantIdeal_iff {x : R} :
    x ∈ irrelevantIdeal 𝒜 ↔ (DirectSum.decompose 𝒜 x 0 : R) = 0 := by
  rw [irrelevantIdeal, RingHom.mem_ker, Subtype.ext_iff]
  rfl

/-- Every homogeneous element of positive degree belongs to `irrelevantIdeal 𝒜`. -/
theorem mem_irrelevantIdeal_of_pos {d : ℕ} (hd : 0 < d) {x : R} (hx : x ∈ 𝒜 d) :
    x ∈ irrelevantIdeal 𝒜 := by
  rw [mem_irrelevantIdeal_iff]
  exact DirectSum.decompose_of_mem_ne 𝒜 hx (Nat.ne_of_gt hd)

/-- The irrelevant ideal is a homogeneous ideal. -/
theorem irrelevantIdeal_isHomogeneous : Ideal.IsHomogeneous 𝒜 (irrelevantIdeal 𝒜) := by
  intro d x hx
  rw [mem_irrelevantIdeal_iff] at hx ⊢
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [hx]
    simp
  · exact DirectSum.decompose_of_mem_ne 𝒜 (DirectSum.decompose 𝒜 x d).property (Nat.ne_of_gt hd)

/-- The irrelevant ideal equals the ideal generated by all positive-degree pieces `𝒜 d`
(`d > 0`). -/
theorem irrelevantIdeal_eq_iSup :
    irrelevantIdeal 𝒜 = ⨆ d : {d : ℕ // 0 < d}, Ideal.span (𝒜 d.val : Set R) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [mem_irrelevantIdeal_iff] at hx
    rw [← DirectSum.sum_support_decompose 𝒜 x]
    refine Submodule.sum_mem _ fun d _ ↦ ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [hx]
      exact Submodule.zero_mem _
    · refine Ideal.mem_iSup_of_mem ⟨d, hd⟩ ?_
      exact Ideal.subset_span (DirectSum.decompose 𝒜 x d).property
  · refine iSup_le fun ⟨d, hd⟩ ↦ Ideal.span_le.mpr ?_
    intro x hx
    exact mem_irrelevantIdeal_of_pos 𝒜 hd hx

/-- The product of two homogeneous ideals in an `ℕ`-graded ring is homogeneous. -/
theorem isHomogeneous_mul {I J : Ideal R}
    (hI : Ideal.IsHomogeneous 𝒜 I) (hJ : Ideal.IsHomogeneous 𝒜 J) :
    Ideal.IsHomogeneous 𝒜 (I * J) := by
  intro d x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro r hr s hs
    rw [decompose_mul_eq_sum]
    exact Submodule.sum_mem _ fun p _ ↦
      Ideal.mul_mem_mul (hI p.fst hr) (hJ p.snd hs)
  · intro a b ha hb
    simpa using (I * J).add_mem ha hb

/-- Every power `(irrelevantIdeal 𝒜) ^ n` of the irrelevant ideal is homogeneous. -/
theorem pow_irrelevantIdeal_isHomogeneous (n : ℕ) :
    Ideal.IsHomogeneous 𝒜 ((irrelevantIdeal 𝒜) ^ n) := by
  induction n with
  | zero =>
    intro d x _
    rw [pow_zero, Ideal.one_eq_top]
    trivial
  | succ n ih =>
    rw [pow_succ]
    exact isHomogeneous_mul 𝒜 ih (irrelevantIdeal_isHomogeneous 𝒜)

/-- Every element of `(irrelevantIdeal 𝒜) ^ n` has vanishing homogeneous components in all
degrees `d < n`. -/
theorem pow_irrelevantIdeal_component_eq_zero :
    ∀ {n : ℕ} {x : R}, x ∈ (irrelevantIdeal 𝒜) ^ n →
      ∀ d < n, (DirectSum.decompose 𝒜 x d : R) = 0
  | 0, _, _, d, hd => absurd hd (Nat.not_lt_zero d)
  | n + 1, x, hx, d, hd => by
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro r hr s hs
      rw [decompose_mul_eq_sum]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hsum : p.fst + p.snd = d := Finset.mem_antidiagonal.mp hp
      by_cases hp2 : p.snd = 0
      · rw [hp2, (mem_irrelevantIdeal_iff 𝒜).mp hs, mul_zero]
      · have hp1 : p.fst < n := by omega
        rw [pow_irrelevantIdeal_component_eq_zero hr p.fst hp1, zero_mul]
    · intro a b ha hb
      simp [ha, hb]

/-- **Graded Krull intersection theorem for `R`** (no Noetherian hypothesis needed):
the intersection of all powers of the irrelevant ideal is `⊥`. -/
theorem iInf_pow_irrelevantIdeal_eq_bot :
    (⨅ n : ℕ, (irrelevantIdeal 𝒜) ^ n) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot, ← DirectSum.sum_support_decompose 𝒜 x]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have hmem : x ∈ (irrelevantIdeal 𝒜) ^ (d + 1) := (Submodule.mem_iInf _).mp hx (d + 1)
  exact pow_irrelevantIdeal_component_eq_zero 𝒜 hmem d (Nat.lt_succ_self d)

end IrrelevantIdeal

/-! ### Section 2: `ℤ`-graded modules, homogeneous submodules, quotients, and maps -/

section GradedModules

variable {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜]

/-- A `ℤ`-graded `R`-module over an `ℕ`-graded ring `(R, 𝒜)`: an internal direct-sum
decomposition `ℳ : ℤ → AddSubgroup M` such that `𝒜 d • ℳ q ⊆ ℳ (q + d)`. -/
class GradedMod {M : Type*} [AddCommGroup M] [Module R M]
    (ℳ : ℤ → AddSubgroup M) extends DirectSum.Decomposition ℳ where
  /-- Homogeneous scalars shift degree additively. -/
  smul_mem : ∀ {d : ℕ} {q : ℤ} {r : R} {m : M}, r ∈ 𝒜 d → m ∈ ℳ q → r • m ∈ ℳ (q + d)

variable {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ℤ → AddSubgroup M) [GradedMod 𝒜 ℳ]

/-- Each graded piece `ℳ q` is naturally a module over the degree-`0` subring `degZeroSubring 𝒜`. -/
instance gradedPieceModule (q : ℤ) : Module (degZeroSubring 𝒜) (ℳ q) where
  smul r m := ⟨(r : R) • (m : M), by
    simpa using GradedMod.smul_mem (𝒜 := 𝒜) (ℳ := ℳ) (d := 0) r.property m.property⟩
  one_smul m := Subtype.ext (one_smul R (m : M))
  mul_smul r s m := Subtype.ext (mul_smul (r : R) (s : R) (m : M))
  smul_zero r := Subtype.ext (smul_zero (r : R))
  smul_add r m₁ m₂ := Subtype.ext (smul_add (r : R) (m₁ : M) (m₂ : M))
  add_smul r s m := Subtype.ext (add_smul (r : R) (s : R) (m : M))
  zero_smul m := Subtype.ext (zero_smul R (m : M))

@[simp]
theorem coe_gradedPiece_smul {q : ℤ} (r : degZeroSubring 𝒜) (m : ℳ q) :
    ((r • m : ℳ q) : M) = (r : R) • (m : M) := rfl

/-- Exact formula for the degree-`q` component of `r • m` in a `ℤ`-graded `R`-module. -/
theorem decompose_smul_eq_sum [∀ (d : ℕ) (x : 𝒜 d), Decidable (x ≠ 0)]
    (r : R) (m : M) (q : ℤ) :
    (DirectSum.decompose ℳ (r • m) q : M) =
      ∑ d ∈ (DirectSum.decompose 𝒜 r).support,
        (DirectSum.decompose 𝒜 r d : R) • (DirectSum.decompose ℳ m (q - d) : M) := by
  classical
  have hsmul :
      r • m =
        ∑ d ∈ (DirectSum.decompose 𝒜 r).support,
          ∑ j ∈ (DirectSum.decompose ℳ m).support,
            (DirectSum.decompose 𝒜 r d : R) • (DirectSum.decompose ℳ m j : M) := by
    conv_lhs =>
      rw [← DirectSum.sum_support_decompose 𝒜 r, ← DirectSum.sum_support_decompose ℳ m]
    simp_rw [Finset.sum_smul, Finset.smul_sum]
  rw [hsmul, DirectSum.decompose_sum]
  simp_rw [DirectSum.decompose_sum, directSum_finset_sum_apply, addSubgroup_coe_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hterm :
      ∀ j : ℤ,
        (DirectSum.decompose ℳ
          ((DirectSum.decompose 𝒜 r d : R) • (DirectSum.decompose ℳ m j : M)) q : M) =
          if j = q - d then
            (DirectSum.decompose 𝒜 r d : R) • (DirectSum.decompose ℳ m j : M)
          else 0 := by
    intro j
    have hmem :
        (DirectSum.decompose 𝒜 r d : R) • (DirectSum.decompose ℳ m j : M) ∈ ℳ (j + d) :=
      GradedMod.smul_mem (𝒜 := 𝒜) (DirectSum.decompose 𝒜 r d).property
        (DirectSum.decompose ℳ m j).property
    split_ifs with hj
    · have hjd : j + (d : ℤ) = q := by omega
      rw [hjd] at hmem
      exact DirectSum.decompose_of_mem_same ℳ hmem
    · have hjd : j + (d : ℤ) ≠ q := by omega
      exact DirectSum.decompose_of_mem_ne ℳ hmem hjd
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · have hzero : (DirectSum.decompose ℳ m (q - d) : M) = 0 := by
      have : DirectSum.decompose ℳ m (q - d) = 0 := by
        simpa [DFinsupp.mem_support_iff] using hmem
      simp [this]
    rw [hzero, smul_zero]

/-- Degree-`0` scalars commute with taking homogeneous components. -/
theorem decompose_smul_of_mem_zero {r : R} (hr : r ∈ 𝒜 0) (m : M) (q : ℤ) :
    (DirectSum.decompose ℳ (r • m) q : M) = r • (DirectSum.decompose ℳ m q : M) := by
  classical
  rw [decompose_smul_eq_sum 𝒜 ℳ]
  have hsup : (DirectSum.decompose 𝒜 r).support ⊆ {0} := by
    intro d hd
    rw [Finset.mem_singleton]
    by_contra hd0
    have h0 : (DirectSum.decompose 𝒜 r d : R) = 0 :=
      DirectSum.decompose_of_mem_ne 𝒜 hr (Ne.symm hd0)
    have hne : DirectSum.decompose 𝒜 r d ≠ 0 := DFinsupp.mem_support_iff.mp hd
    exact hne (Subtype.ext h0)
  rw [Finset.sum_subset hsup]
  · rw [Finset.sum_singleton, DirectSum.decompose_of_mem_same 𝒜 hr, Nat.cast_zero, sub_zero]
  · intro d _ hd
    have h0 : DirectSum.decompose 𝒜 r d = 0 := by
      simpa [DFinsupp.mem_support_iff] using hd
    simp [h0]

/-- The degree-`q` projection `M →ₗ[degZeroSubring 𝒜] ℳ q`. -/
def projDeg (q : ℤ) : M →ₗ[degZeroSubring 𝒜] ℳ q where
  toFun m := DirectSum.decompose ℳ m q
  map_add' x y := by simp
  map_smul' r m := by
    apply Subtype.ext
    exact decompose_smul_of_mem_zero 𝒜 ℳ r.property m q

@[simp]
theorem coe_projDeg (q : ℤ) (m : M) :
    (projDeg 𝒜 ℳ q m : M) = (DirectSum.decompose ℳ m q : M) := rfl

/-- If `J` is a homogeneous ideal of `R` and `N` is a homogeneous submodule of `M`,
then `J • N` is homogeneous. -/
theorem smul_isHomogeneous {J : Ideal R} {N : Submodule R M}
    (hJ : Ideal.IsHomogeneous 𝒜 J) (hN : N.IsHomogeneous ℳ) :
    (J • N).IsHomogeneous ℳ := by
  classical
  intro q x hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr m hm
    rw [decompose_smul_eq_sum 𝒜 ℳ]
    exact Submodule.sum_mem _ fun d _ ↦
      Submodule.smul_mem_smul (hJ d hr) (hN (q - d) hm)
  · intro a b ha hb
    simpa using (J • N).add_mem ha hb

/-- Every submodule `(irrelevantIdeal 𝒜) ^ n • ⊤` is homogeneous in `M`. -/
theorem pow_irrelevantIdeal_smul_isHomogeneous (n : ℕ) :
    ((irrelevantIdeal 𝒜) ^ n • (⊤ : Submodule R M)).IsHomogeneous ℳ :=
  smul_isHomogeneous 𝒜 ℳ (pow_irrelevantIdeal_isHomogeneous 𝒜 n) (fun _ _ _ ↦ Submodule.mem_top)

/-! #### Induced grading on a homogeneous submodule -/

/-- The degree-`q` piece of a submodule `K ≤ M`, viewed as an `AddSubgroup K`. -/
def subGrading (K : Submodule R M) (q : ℤ) : AddSubgroup K :=
  (ℳ q).comap K.subtype.toAddMonoidHom

@[simp]
theorem mem_subGrading {K : Submodule R M} {q : ℤ} {x : K} :
    x ∈ subGrading ℳ K q ↔ (x : M) ∈ ℳ q := Iff.rfl

/-- Helper `AddMonoidHom` decomposing elements of a homogeneous submodule `K ≤ M`. -/
def subDecomposeAux (K : Submodule R M) (hK : K.IsHomogeneous ℳ) :
    K →+ ⨁ q : ℤ, subGrading ℳ K q where
  toFun x :=
    letI : ∀ (i : ℤ) (y : ℳ i), Decidable (y ≠ 0) := fun _ y ↦ Classical.propDecidable (y ≠ 0)
    ∑ q ∈ (DirectSum.decompose ℳ x.val).support,
      DirectSum.of (fun q ↦ subGrading ℳ K q) q
        ⟨⟨(DirectSum.decompose ℳ x.val q : M), hK q x.property⟩,
          (DirectSum.decompose ℳ x.val q).property⟩
  map_zero' := by
    let _ : ∀ (i : ℤ) (y : ℳ i), Decidable (y ≠ 0) := fun _ y ↦ Classical.propDecidable (y ≠ 0)
    ext q
    simp
  map_add' x y := by
    let _ : ∀ (i : ℤ) (y : ℳ i), Decidable (y ≠ 0) := fun _ y ↦ Classical.propDecidable (y ≠ 0)
    have heval : ∀ (z : K) (q : ℤ),
        ((∑ j ∈ (DirectSum.decompose ℳ z.val).support,
          DirectSum.of (fun j ↦ subGrading ℳ K j) j
            ⟨⟨(DirectSum.decompose ℳ z.val j : M), hK j z.property⟩,
              (DirectSum.decompose ℳ z.val j).property⟩ :
          ⨁ j : ℤ, subGrading ℳ K j) q : K).val =
          (DirectSum.decompose ℳ z.val q : M) := by
      intro z q
      rw [directSum_finset_sum_apply]
      by_cases hq : q ∈ (DirectSum.decompose ℳ z.val).support
      · rw [Finset.sum_eq_single q]
        · rw [DirectSum.of_eq_same]
        · intro b _ hb
          rw [DirectSum.of_eq_of_ne _ _ _ hb.symm]
        · intro h
          exact absurd hq h
      · have h0 : DirectSum.decompose ℳ z.val q = 0 := by
          simpa [DFinsupp.mem_support_iff] using hq
        rw [Finset.sum_eq_zero]
        · simp [h0]
        · intro b hb
          have hbq : b ≠ q := fun h ↦ hq (h ▸ hb)
          rw [DirectSum.of_eq_of_ne _ _ _ hbq.symm]
    ext q
    change ((_ : ⨁ j : ℤ, subGrading ℳ K j) q : K).val =
      ((_ : ⨁ j : ℤ, subGrading ℳ K j) q : K).val +
        ((_ : ⨁ j : ℤ, subGrading ℳ K j) q : K).val
    rw [heval (x + y) q, heval x q, heval y q]
    simp

omit [GradedRing 𝒜] in
theorem subDecomposeAux_apply (K : Submodule R M) (hK : K.IsHomogeneous ℳ) (x : K) (q : ℤ) :
    ((subDecomposeAux 𝒜 ℳ K hK x q : K) : M) = (DirectSum.decompose ℳ x.val q : M) := by
  let _ : ∀ (i : ℤ) (y : ℳ i), Decidable (y ≠ 0) := fun _ y ↦ Classical.propDecidable (y ≠ 0)
  dsimp only [subDecomposeAux, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [directSum_finset_sum_apply]
  by_cases hq : q ∈ (DirectSum.decompose ℳ x.val).support
  · rw [Finset.sum_eq_single q]
    · rw [DirectSum.of_eq_same]
    · intro b _ hb
      rw [DirectSum.of_eq_of_ne _ _ _ hb.symm]
    · intro h
      exact absurd hq h
  · have h0 : DirectSum.decompose ℳ x.val q = 0 := by
      simpa [DFinsupp.mem_support_iff] using hq
    rw [Finset.sum_eq_zero]
    · simp [h0]
    · intro b hb
      have hbq : b ≠ q := fun h ↦ hq (h ▸ hb)
      rw [DirectSum.of_eq_of_ne _ _ _ hbq.symm]

/-- A homogeneous submodule `K ≤ M` inherits a `GradedMod 𝒜` structure. -/
@[instance_reducible]
def subGradedMod (K : Submodule R M) (hK : K.IsHomogeneous ℳ) :
    GradedMod 𝒜 (subGrading ℳ K) :=
  { DirectSum.Decomposition.ofAddHom (ℳ := subGrading ℳ K) (subDecomposeAux 𝒜 ℳ K hK)
      (by
        let _ : ∀ (i : ℤ) (y : ℳ i), Decidable (y ≠ 0) := fun _ y ↦ Classical.propDecidable (y ≠ 0)
        ext x
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
        dsimp only [subDecomposeAux, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [map_sum]
        simp only [DirectSum.coeAddMonoidHom_of, Submodule.coe_sum]
        exact DirectSum.sum_support_decompose ℳ x.val)
      (by
        ext q y q'
        simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
        rw [subDecomposeAux_apply]
        have hy : (y.val : M) ∈ ℳ q := y.property
        by_cases hq : q' = q
        · subst hq
          rw [DirectSum.of_eq_same, DirectSum.decompose_of_mem_same ℳ hy]
        · rw [DirectSum.of_eq_of_ne _ _ _ hq, DirectSum.decompose_of_mem_ne ℳ hy (Ne.symm hq)]
          rfl) with
    smul_mem := fun hr hm ↦ GradedMod.smul_mem (𝒜 := 𝒜) (ℳ := ℳ) hr hm }

omit [GradedRing 𝒜] in
theorem subGradedMod_decompose {K : Submodule R M} (hK : K.IsHomogeneous ℳ)
    [inst : GradedMod 𝒜 (subGrading ℳ K)] (x : K) (q : ℤ) :
    ((DirectSum.decompose (subGrading ℳ K) x q : K) : M) =
      (DirectSum.decompose ℳ x.val q : M) := by
  have heq : inst.toDecomposition = (subGradedMod 𝒜 ℳ K hK).toDecomposition :=
    Subsingleton.elim _ _
  have hdec : DirectSum.decompose (subGrading ℳ K) x = subDecomposeAux 𝒜 ℳ K hK x := by
    change inst.decompose' x = (subGradedMod 𝒜 ℳ K hK).decompose' x
    exact congrArg (fun d ↦ d.decompose' x) heq
  rw [hdec]
  exact subDecomposeAux_apply 𝒜 ℳ K hK x q

/-! #### Induced grading on a quotient by a homogeneous submodule -/

/-- The degree-`q` piece of the quotient `M ⧸ K`, defined as the image of `ℳ q` under `K.mkQ`. -/
def quotientGrading (K : Submodule R M) (q : ℤ) : AddSubgroup (M ⧸ K) :=
  (ℳ q).map K.mkQ.toAddMonoidHom

theorem mem_quotientGrading {K : Submodule R M} {q : ℤ} {y : M ⧸ K} :
    y ∈ quotientGrading ℳ K q ↔ ∃ x ∈ ℳ q, K.mkQ x = y := Iff.rfl

/-- Helper `AddMonoidHom` sending `M` into `⨁ q, quotientGrading ℳ K q` by applying `K.mkQ`
to each homogeneous component. -/
def quotientDecomposeAux (K : Submodule R M) :
    M →+ ⨁ q : ℤ, quotientGrading ℳ K q :=
  (DirectSum.map fun q ↦
    ({ toFun := fun x : ℳ q ↦ ⟨K.mkQ x.val, ⟨x.val, x.property, rfl⟩⟩
       map_zero' := Subtype.ext (map_zero _)
       map_add' := fun x y ↦ Subtype.ext (map_add _ x.val y.val) } :
      ℳ q →+ quotientGrading ℳ K q)).comp (DirectSum.decomposeAddEquiv ℳ).toAddMonoidHom

omit [GradedRing 𝒜] in
theorem quotientDecomposeAux_apply (K : Submodule R M) (x : M) (q : ℤ) :
    (quotientDecomposeAux 𝒜 ℳ K x q : M ⧸ K) = K.mkQ (DirectSum.decompose ℳ x q : M) := rfl

omit [GradedRing 𝒜] in
theorem quotientDecomposeAux_eq_zero_of_mem {K : Submodule R M}
    (hK : K.IsHomogeneous ℳ) {x : M} (hx : x ∈ K) :
    quotientDecomposeAux 𝒜 ℳ K x = 0 := by
  ext q
  rw [quotientDecomposeAux_apply, DFinsupp.zero_apply, ZeroMemClass.coe_zero,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact hK q hx

/-- The quotient `M ⧸ K` by a homogeneous submodule `K` inherits a canonical `GradedMod 𝒜`
structure. -/
@[instance_reducible]
def quotientGradedMod (K : Submodule R M) (hK : K.IsHomogeneous ℳ) :
    GradedMod 𝒜 (quotientGrading ℳ K) :=
  let dec : M ⧸ K →+ ⨁ q : ℤ, quotientGrading ℳ K q :=
    QuotientAddGroup.lift K.toAddSubgroup (quotientDecomposeAux 𝒜 ℳ K)
      (fun _ hx ↦ quotientDecomposeAux_eq_zero_of_mem 𝒜 ℳ hK hx)
  { DirectSum.Decomposition.ofAddHom (ℳ := quotientGrading ℳ K) dec
      (by
        classical
        ext y
        obtain ⟨x, rfl⟩ := K.mkQ_surjective y
        change DirectSum.coeAddMonoidHom (quotientGrading ℳ K)
          (quotientDecomposeAux 𝒜 ℳ K x) = K.mkQ x
        conv_rhs => rw [← DirectSum.sum_support_decompose ℳ x]
        rw [map_sum]
        have hcomp :
            quotientDecomposeAux 𝒜 ℳ K x =
              ∑ q ∈ (DirectSum.decompose ℳ x).support,
                DirectSum.of (fun q ↦ quotientGrading ℳ K q) q
                  ⟨K.mkQ (DirectSum.decompose ℳ x q : M),
                    ⟨(DirectSum.decompose ℳ x q : M),
                      (DirectSum.decompose ℳ x q).property, rfl⟩⟩ := by
          ext q
          rw [directSum_finset_sum_apply]
          by_cases hq : q ∈ (DirectSum.decompose ℳ x).support
          · rw [Finset.sum_eq_single q]
            · rw [quotientDecomposeAux_apply, DirectSum.of_eq_same]
            · intro b _ hb
              rw [DirectSum.of_eq_of_ne _ _ _ hb.symm]
            · intro h
              exact absurd hq h
          · have h0 : DirectSum.decompose ℳ x q = 0 := by
              simpa [DFinsupp.mem_support_iff] using hq
            rw [Finset.sum_eq_zero]
            · rw [quotientDecomposeAux_apply, h0]
              simp
            · intro b hb
              have hbq : b ≠ q := fun h ↦ hq (h ▸ hb)
              rw [DirectSum.of_eq_of_ne _ _ _ hbq.symm]
        rw [hcomp, map_sum]
        simp)
      (by
        ext q y q'
        rcases y with ⟨y, x, hx, rfl⟩
        simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
        change (quotientDecomposeAux 𝒜 ℳ K x q' : M ⧸ K) = _
        rw [quotientDecomposeAux_apply]
        by_cases hq : q' = q
        · subst hq
          rw [DirectSum.of_eq_same, DirectSum.decompose_of_mem_same ℳ hx]
          rfl
        · rw [DirectSum.of_eq_of_ne _ _ _ hq, DirectSum.decompose_of_mem_ne ℳ hx (Ne.symm hq),
            map_zero, ZeroMemClass.coe_zero]) with
    smul_mem := fun {d q r y} hr hy ↦ by
      rcases hy with ⟨x, hx, rfl⟩
      refine ⟨r • x, GradedMod.smul_mem (𝒜 := 𝒜) hr hx, ?_⟩
      change K.mkQ (r • x) = r • K.mkQ x
      exact map_smul K.mkQ r x }

omit [GradedRing 𝒜] in
/-- The quotient map `K.mkQ` commutes with taking homogeneous components. -/
theorem quotientGradedMod_decompose {K : Submodule R M} (hK : K.IsHomogeneous ℳ)
    [inst : GradedMod 𝒜 (quotientGrading ℳ K)] (x : M) (q : ℤ) :
    (DirectSum.decompose (quotientGrading ℳ K) (K.mkQ x) q : M ⧸ K) =
      K.mkQ (DirectSum.decompose ℳ x q : M) := by
  have heq : inst.toDecomposition = (quotientGradedMod 𝒜 ℳ K hK).toDecomposition :=
    Subsingleton.elim _ _
  have hdec : DirectSum.decompose (quotientGrading ℳ K) (K.mkQ x) =
      quotientDecomposeAux 𝒜 ℳ K x := by
    change inst.decompose' (K.mkQ x) = (quotientGradedMod 𝒜 ℳ K hK).decompose' (K.mkQ x)
    exact congrArg (fun d ↦ d.decompose' (K.mkQ x)) heq
  rw [hdec]
  exact quotientDecomposeAux_apply 𝒜 ℳ K x q

end GradedModules

/-! #### Homogeneous linear maps -/

section HomogeneousMaps

variable {R : Type*} [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ℤ → AddSubgroup M)
variable {N : Type*} [AddCommGroup N] [Module R N] (𝒩 : ℤ → AddSubgroup N)

/-- A degree-preserving (homogeneous of degree `0`) `R`-linear map between `ℤ`-graded modules. -/
def IsHomogeneousMap (f : M →ₗ[R] N) : Prop :=
  ∀ ⦃q : ℤ⦄ ⦃x : M⦄, x ∈ ℳ q → f x ∈ 𝒩 q

namespace IsHomogeneousMap

variable {ℳ 𝒩}

theorem id : IsHomogeneousMap ℳ ℳ (LinearMap.id (R := R) (M := M)) :=
  fun _ _ hx ↦ hx

theorem comp {L : Type*} [AddCommGroup L] [Module R L] {ℒ : ℤ → AddSubgroup L}
    {f : M →ₗ[R] N} {g : N →ₗ[R] L}
    (hg : IsHomogeneousMap 𝒩 ℒ g) (hf : IsHomogeneousMap ℳ 𝒩 f) :
    IsHomogeneousMap ℳ ℒ (g.comp f) :=
  fun _ _ hx ↦ hg (hf hx)

theorem zero : IsHomogeneousMap ℳ 𝒩 (0 : M →ₗ[R] N) :=
  fun _ _ _ ↦ (𝒩 _).zero_mem

theorem add {f g : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) (hg : IsHomogeneousMap ℳ 𝒩 g) :
    IsHomogeneousMap ℳ 𝒩 (f + g) :=
  fun _ _ hx ↦ (𝒩 _).add_mem (hf hx) (hg hx)

theorem neg {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) :
    IsHomogeneousMap ℳ 𝒩 (-f) :=
  fun _ _ hx ↦ (𝒩 _).neg_mem (hf hx)

theorem smul_degZero {𝒜 : ℕ → AddSubgroup R} [GradedRing 𝒜] [GradedMod 𝒜 𝒩]
    {r : degZeroSubring 𝒜} {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) :
    IsHomogeneousMap ℳ 𝒩 ((r : R) • f) := by
  intro q x hx
  simpa using GradedMod.smul_mem (𝒜 := 𝒜) (ℳ := 𝒩) (d := 0) r.property (hf hx)

/-- Homogeneous maps commute with taking homogeneous components. -/
theorem decompose [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] {f : M →ₗ[R] N}
    (hf : IsHomogeneousMap ℳ 𝒩 f) (x : M) (q : ℤ) :
    (DirectSum.decompose 𝒩 (f x) q : N) = f (DirectSum.decompose ℳ x q : M) := by
  classical
  have hfx : f x = ∑ j ∈ (DirectSum.decompose ℳ x).support, f (DirectSum.decompose ℳ x j : M) := by
    conv_lhs => rw [← DirectSum.sum_support_decompose ℳ x]
    rw [map_sum]
  rw [hfx, DirectSum.decompose_sum, directSum_finset_sum_apply, addSubgroup_coe_sum]
  have hterm :
      ∀ j : ℤ,
        (DirectSum.decompose 𝒩 (f (DirectSum.decompose ℳ x j : M)) q : N) =
          if j = q then f (DirectSum.decompose ℳ x j : M) else 0 := by
    intro j
    have hmem : f (DirectSum.decompose ℳ x j : M) ∈ 𝒩 j :=
      hf (DirectSum.decompose ℳ x j).property
    split_ifs with h
    · subst h
      exact DirectSum.decompose_of_mem_same 𝒩 hmem
    · exact DirectSum.decompose_of_mem_ne 𝒩 hmem h
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  split_ifs with hq
  · rfl
  · have h0 : DirectSum.decompose ℳ x q = 0 := by
      simpa [DFinsupp.mem_support_iff] using hq
    simp [h0]

/-- The kernel of a homogeneous map is a homogeneous submodule. -/
theorem ker_isHomogeneous [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] {f : M →ₗ[R] N}
    (hf : IsHomogeneousMap ℳ 𝒩 f) :
    (LinearMap.ker f).IsHomogeneous ℳ := by
  intro q x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← hf.decompose x q, hx]
  simp

/-- The range of a homogeneous map is a homogeneous submodule. -/
theorem range_isHomogeneous [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] {f : M →ₗ[R] N}
    (hf : IsHomogeneousMap ℳ 𝒩 f) :
    (LinearMap.range f).IsHomogeneous 𝒩 := by
  intro q y hy
  rcases hy with ⟨x, rfl⟩
  rw [hf.decompose x q]
  exact ⟨(DirectSum.decompose ℳ x q : M), rfl⟩

/-- Restriction of a homogeneous map `f : M →ₗ[R] N` to degree `q` as a `degZeroSubring 𝒜`-linear
map `ℳ q →ₗ[degZeroSubring 𝒜] 𝒩 q`. -/
def restrictDeg (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜] [GradedMod 𝒜 ℳ] [GradedMod 𝒜 𝒩]
    {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) (q : ℤ) :
    ℳ q →ₗ[degZeroSubring 𝒜] 𝒩 q where
  toFun x := ⟨f x.val, hf x.property⟩
  map_add' x y := Subtype.ext (map_add f x.val y.val)
  map_smul' r x := Subtype.ext (map_smul f (r : R) x.val)

@[simp]
theorem coe_restrictDeg (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜] [GradedMod 𝒜 ℳ] [GradedMod 𝒜 𝒩]
    {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) (q : ℤ) (x : ℳ q) :
    (hf.restrictDeg 𝒜 q x : N) = f x.val := rfl

/-- A homogeneous map is injective iff its restriction to every degree `q` is injective. -/
theorem injective_iff_forall_deg (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜]
    [GradedMod 𝒜 ℳ] [GradedMod 𝒜 𝒩] {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) :
    Function.Injective f ↔ ∀ q : ℤ, Function.Injective (hf.restrictDeg 𝒜 q) := by
  classical
  constructor
  · intro hinj q x y hxy
    apply Subtype.ext
    exact hinj (congrArg Subtype.val hxy)
  · intro hinj
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot, ← DirectSum.sum_support_decompose ℳ x]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hq : hf.restrictDeg 𝒜 q (DirectSum.decompose ℳ x q) = 0 := by
      apply Subtype.ext
      change f (DirectSum.decompose ℳ x q : M) = 0
      rw [← hf.decompose x q, LinearMap.mem_ker.mp hx]
      simp
    have h0 : DirectSum.decompose ℳ x q = 0 := hinj q (by simpa using hq)
    simp [h0]

/-- A homogeneous map is surjective iff its restriction to every degree `q` is surjective. -/
theorem surjective_iff_forall_deg (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜]
    [GradedMod 𝒜 ℳ] [GradedMod 𝒜 𝒩] {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) :
    Function.Surjective f ↔ ∀ q : ℤ, Function.Surjective (hf.restrictDeg 𝒜 q) := by
  classical
  constructor
  · intro hsurj q y
    obtain ⟨x, hx⟩ := hsurj y.val
    refine ⟨DirectSum.decompose ℳ x q, Subtype.ext ?_⟩
    change f (DirectSum.decompose ℳ x q : M) = y.val
    rw [← hf.decompose x q, hx, DirectSum.decompose_of_mem_same 𝒩 y.property]
  · intro hsurj y
    have hq : ∀ q : ℤ, ∃ x : ℳ q, f x.val = (DirectSum.decompose 𝒩 y q : N) := fun q ↦ by
      obtain ⟨x, hx⟩ := hsurj q (DirectSum.decompose 𝒩 y q)
      exact ⟨x, congrArg Subtype.val hx⟩
    choose g hg using hq
    refine ⟨∑ q ∈ (DirectSum.decompose 𝒩 y).support, (g q : M), ?_⟩
    rw [map_sum]
    conv_rhs => rw [← DirectSum.sum_support_decompose 𝒩 y]
    exact Finset.sum_congr rfl fun q _ ↦ hg q

/-- A homogeneous map is bijective iff its restriction to every degree `q` is bijective. -/
theorem bijective_iff_forall_deg (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜]
    [GradedMod 𝒜 ℳ] [GradedMod 𝒜 𝒩] {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) :
    Function.Bijective f ↔ ∀ q : ℤ, Function.Bijective (hf.restrictDeg 𝒜 q) := by
  simp only [Function.Bijective, hf.injective_iff_forall_deg 𝒜, hf.surjective_iff_forall_deg 𝒜,
    forall_and]

/-- The inverse of a homogeneous linear equivalence is homogeneous. -/
theorem symm [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] {e : M ≃ₗ[R] N}
    (he : IsHomogeneousMap ℳ 𝒩 e.toLinearMap) :
    IsHomogeneousMap 𝒩 ℳ e.symm.toLinearMap := by
  intro q y hy
  have h1 : (DirectSum.decompose ℳ (e.symm y) q : M) = e.symm y := by
    apply e.injective
    change e.toLinearMap (DirectSum.decompose ℳ (e.symm y) q : M) = e (e.symm y)
    rw [← he.decompose (e.symm y) q]
    have happ : e.toLinearMap (e.symm y) = y := e.apply_symm_apply y
    rw [happ, DirectSum.decompose_of_mem_same 𝒩 hy]
    exact (e.apply_symm_apply y).symm
  change e.symm y ∈ ℳ q
  rw [← h1]
  exact (DirectSum.decompose ℳ (e.symm y) q).property

end IsHomogeneousMap

end HomogeneousMaps

/-! ### Section 3: Bounded-below graded modules, Krull intersection, and Graded Nakayama -/

section BoundedBelowDef

variable {M : Type*} [AddCommGroup M] (ℳ : ℤ → AddSubgroup M)

/-- A `ℤ`-graded module `M` is bounded below by `q₀` if `ℳ q = ⊥` for all `q < q₀`. -/
def BoundedBelow (q₀ : ℤ) : Prop :=
  ∀ q < q₀, ℳ q = ⊥

namespace BoundedBelow

variable {ℳ}

theorem eq_zero_of_lt {q₀ : ℤ} (h : BoundedBelow ℳ q₀) {q : ℤ} (hq : q < q₀)
    {x : M} (hx : x ∈ ℳ q) : x = 0 := by
  rw [h q hq] at hx
  exact AddSubgroup.mem_bot.mp hx

theorem decompose_eq_zero_of_lt [DirectSum.Decomposition ℳ] {q₀ : ℤ} (h : BoundedBelow ℳ q₀)
    (x : M) {q : ℤ} (hq : q < q₀) :
    (DirectSum.decompose ℳ x q : M) = 0 :=
  h.eq_zero_of_lt hq (DirectSum.decompose ℳ x q).property

theorem mono {q₀ q₁ : ℤ} (h : BoundedBelow ℳ q₀) (hle : q₁ ≤ q₀) : BoundedBelow ℳ q₁ :=
  fun q hq ↦ h q (lt_of_lt_of_le hq hle)

theorem subGrading {R : Type*} [CommRing R] [Module R M] {q₀ : ℤ} (h : BoundedBelow ℳ q₀)
    (K : Submodule R M) :
    BoundedBelow (subGrading ℳ K) q₀ := by
  intro q hq
  rw [eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_bot]
  exact Subtype.ext (h.eq_zero_of_lt hq hx)

theorem quotientGrading {R : Type*} [CommRing R] [Module R M] {q₀ : ℤ} (h : BoundedBelow ℳ q₀)
    (K : Submodule R M) :
    BoundedBelow (quotientGrading ℳ K) q₀ := by
  intro q hq
  rw [eq_bot_iff]
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  rw [h.eq_zero_of_lt hq hx, map_zero]
  exact AddSubgroup.zero_mem _

end BoundedBelow

end BoundedBelowDef

section BoundedBelowAndNakayama

variable {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜]
variable {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ℤ → AddSubgroup M) [GradedMod 𝒜 ℳ]

/-- If `M` is bounded below by `q₀`, then every element of `I ^ n • ⊤` has vanishing homogeneous
components in all degrees `q < q₀ + n`. -/
theorem pow_irrelevantIdeal_smul_component_eq_zero {q₀ : ℤ} (hM : BoundedBelow ℳ q₀)
    {n : ℕ} {x : M} (hx : x ∈ (irrelevantIdeal 𝒜) ^ n • (⊤ : Submodule R M))
    {q : ℤ} (hq : q < q₀ + n) :
    (DirectSum.decompose ℳ x q : M) = 0 := by
  classical
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr m _
    rw [decompose_smul_eq_sum 𝒜 ℳ]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    by_cases hdn : d < n
    · rw [pow_irrelevantIdeal_component_eq_zero 𝒜 hr d hdn, zero_smul]
    · have hlt : q - (d : ℤ) < q₀ := by omega
      rw [hM.decompose_eq_zero_of_lt m hlt, smul_zero]
  · intro a b ha hb
    simp [ha, hb]

/-- **Graded Krull intersection theorem for bounded-below modules** (no Noetherian hypothesis):
`⨅ n : ℕ, (irrelevantIdeal 𝒜) ^ n • ⊤ = ⊥`. -/
theorem iInf_pow_smul_eq_bot {q₀ : ℤ} (hM : BoundedBelow ℳ q₀) :
    (⨅ n : ℕ, (irrelevantIdeal 𝒜) ^ n • (⊤ : Submodule R M)) = ⊥ := by
  classical
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot, ← DirectSum.sum_support_decompose ℳ x]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  set n : ℕ := (max 0 (q - q₀ + 1)).toNat
  have hlt : q < q₀ + (n : ℤ) := by
    have hn : q - q₀ + 1 ≤ (n : ℤ) := by
      have : max 0 (q - q₀ + 1) ≤ ((max 0 (q - q₀ + 1)).toNat : ℤ) := by omega
      exact le_trans (le_max_right _ _) this
    linarith
  have hmem : x ∈ (irrelevantIdeal 𝒜) ^ n • (⊤ : Submodule R M) :=
    (Submodule.mem_iInf _).mp hx n
  exact pow_irrelevantIdeal_smul_component_eq_zero 𝒜 ℳ hM hmem hlt

/-- **Graded Nakayama Lemma (vanishing form)**: if `M` is bounded below and `I • ⊤ = ⊤`,
then `M` is subsingleton (every element of `M` is `0`). -/
theorem graded_nakayama_eq_bot {q₀ : ℤ} (hM : BoundedBelow ℳ q₀)
    (hI : (irrelevantIdeal 𝒜) • (⊤ : Submodule R M) = ⊤) :
    Subsingleton M := by
  have hpow : ∀ n : ℕ, (irrelevantIdeal 𝒜) ^ n • (⊤ : Submodule R M) = ⊤ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_smul, hI, ih]
  have htop : (⊤ : Submodule R M) = ⊥ := by
    have := iInf_pow_smul_eq_bot 𝒜 ℳ hM
    simpa [hpow] using this
  refine ⟨fun x y ↦ ?_⟩
  have hxy : x - y ∈ (⊥ : Submodule R M) := by
    rw [← htop]
    exact Submodule.mem_top
  exact sub_eq_zero.mp ((Submodule.mem_bot R).mp hxy)

/-- **Graded Nakayama Lemma (submodule form)**: if `M` is bounded below, `N ≤ M` is a
homogeneous submodule, and `N ⊔ I • ⊤ = ⊤`, then `N = ⊤`. -/
theorem graded_nakayama_submodule {q₀ : ℤ} (hM : BoundedBelow ℳ q₀)
    {N : Submodule R M} (hN : N.IsHomogeneous ℳ)
    (hsup : N ⊔ (irrelevantIdeal 𝒜) • (⊤ : Submodule R M) = ⊤) :
    N = ⊤ := by
  let _ : GradedMod 𝒜 (quotientGrading ℳ N) := quotientGradedMod 𝒜 ℳ N hN
  have hQ : BoundedBelow (quotientGrading ℳ N) q₀ := hM.quotientGrading N
  have hIQ : (irrelevantIdeal 𝒜) • (⊤ : Submodule R (M ⧸ N)) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := N.mkQ_surjective y
    have hx : x ∈ N ⊔ (irrelevantIdeal 𝒜) • (⊤ : Submodule R M) := by
      rw [hsup]; exact Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero N).mpr ha, zero_add]
    refine Submodule.smul_induction_on hb ?_ ?_
    · intro r hr m _
      rw [map_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro u v hu hv
      rw [map_add]
      exact Submodule.add_mem _ hu hv
  have _ : Subsingleton (M ⧸ N) :=
    graded_nakayama_eq_bot 𝒜 (quotientGrading ℳ N) hQ hIQ
  rw [eq_top_iff]
  intro x _
  have h0 : N.mkQ x = 0 := Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero N).mp h0

/-! #### Quotients `M / I^n M` and Nakayama criteria for homogeneous maps -/

/-- The submodule `I ^ n • ⊤` of `M`. -/
abbrev modPowSub (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) : Submodule R M :=
  (irrelevantIdeal 𝒜) ^ n • (⊤ : Submodule R M)

/-- The quotient module `M ⧸ (I ^ n • ⊤)`. -/
abbrev ModPow (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) : Type _ :=
  M ⧸ modPowSub 𝒜 M n

/-- The induced `ℤ`-grading on `M ⧸ (I ^ n • ⊤)`. -/
abbrev modPowGrading (n : ℕ) : ℤ → AddSubgroup (ModPow 𝒜 M n) :=
  quotientGrading ℳ (modPowSub 𝒜 M n)

/-- Canonical `GradedMod 𝒜` instance on `M ⧸ (I ^ n • ⊤)`. -/
instance modPowGradedMod (n : ℕ) : GradedMod 𝒜 (modPowGrading 𝒜 ℳ n) :=
  quotientGradedMod 𝒜 ℳ (modPowSub 𝒜 M n) (pow_irrelevantIdeal_smul_isHomogeneous 𝒜 ℳ n)

theorem modPowSub_antitone (M : Type*) [AddCommGroup M] [Module R M] {m n : ℕ} (hmn : m ≤ n) :
    modPowSub 𝒜 M n ≤ modPowSub 𝒜 M m :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right hmn)

theorem map_modPowSub_le {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (n : ℕ) :
    Submodule.map f (modPowSub 𝒜 M n) ≤ modPowSub 𝒜 N n := by
  rintro _ ⟨x, hx, rfl⟩
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr m _
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro u v hu hv
    rw [map_add]
    exact Submodule.add_mem _ hu hv

/-- The induced `R`-linear map `M / I^n M →ₗ[R] N / I^n N` associated to `f : M →ₗ[R] N`. -/
def modPowMap {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (n : ℕ) :
    ModPow 𝒜 M n →ₗ[R] ModPow 𝒜 N n :=
  Submodule.mapQ (modPowSub 𝒜 M n) (modPowSub 𝒜 N n) f
    (fun x hx ↦ map_modPowSub_le 𝒜 f n ⟨x, hx, rfl⟩)

theorem modPowMap_mkQ {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (n : ℕ) (x : M) :
    modPowMap 𝒜 f n ((modPowSub 𝒜 M n).mkQ x) = (modPowSub 𝒜 N n).mkQ (f x) := rfl

@[simp]
theorem modPowMap_id (n : ℕ) :
    modPowMap 𝒜 (LinearMap.id (R := R) (M := M)) n = LinearMap.id := by
  ext x
  rfl

theorem modPowMap_comp {N L : Type*} [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]
    (g : N →ₗ[R] L) (f : M →ₗ[R] N) (n : ℕ) :
    modPowMap 𝒜 (g.comp f) n = (modPowMap 𝒜 g n).comp (modPowMap 𝒜 f n) := by
  ext x
  rfl

@[simp]
theorem modPowMap_zero {N : Type*} [AddCommGroup N] [Module R N] (n : ℕ) :
    modPowMap 𝒜 (0 : M →ₗ[R] N) n = 0 := by
  ext x
  change (modPowSub 𝒜 N n).mkQ (0 : N) = 0
  exact map_zero _

omit [GradedMod 𝒜 ℳ] in
theorem modPowMap_isHomogeneous {N : Type*} [AddCommGroup N] [Module R N]
    (𝒩 : ℤ → AddSubgroup N) {f : M →ₗ[R] N}
    (hf : IsHomogeneousMap ℳ 𝒩 f) (n : ℕ) :
    IsHomogeneousMap (modPowGrading 𝒜 ℳ n) (modPowGrading 𝒜 𝒩 n)
      (modPowMap 𝒜 f n) := by
  intro q y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨f x, hf hx, rfl⟩

/-- **Graded Nakayama Lemma (surjectivity, submodule form)**: if `N` is bounded below,
`f : M →ₗ[R] N` is homogeneous, and `range f ⊔ I • ⊤ = ⊤`, then `f` is surjective. -/
theorem graded_nakayama_surjective {N : Type*} [AddCommGroup N] [Module R N]
    (𝒩 : ℤ → AddSubgroup N) [GradedMod 𝒜 𝒩] {q₀ : ℤ} (hN : BoundedBelow 𝒩 q₀)
    {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f)
    (hsup : LinearMap.range f ⊔ (irrelevantIdeal 𝒜) • (⊤ : Submodule R N) = ⊤) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top]
  exact graded_nakayama_submodule 𝒜 𝒩 hN hf.range_isHomogeneous hsup

/-- **Graded Nakayama Lemma (surjectivity modulo `I`)**: a homogeneous map `f : M →ₗ[R] N`
into a bounded-below `N` is surjective iff `f mod I : M / I M → N / I N` is surjective. -/
theorem graded_nakayama_surjective_iff {N : Type*} [AddCommGroup N] [Module R N]
    (𝒩 : ℤ → AddSubgroup N) [GradedMod 𝒜 𝒩] {q₀ : ℤ} (hN : BoundedBelow 𝒩 q₀)
    {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) :
    Function.Surjective f ↔ Function.Surjective (modPowMap 𝒜 f 1) := by
  constructor
  · intro hsurj y
    obtain ⟨y', rfl⟩ := (modPowSub 𝒜 N 1).mkQ_surjective y
    obtain ⟨x, rfl⟩ := hsurj y'
    exact ⟨(modPowSub 𝒜 M 1).mkQ x, rfl⟩
  · intro hsurj
    refine graded_nakayama_surjective 𝒜 ℳ 𝒩 hN hf ?_
    rw [eq_top_iff]
    intro y _
    obtain ⟨z, hz⟩ := hsurj ((modPowSub 𝒜 N 1).mkQ y)
    obtain ⟨x, rfl⟩ := (modPowSub 𝒜 M 1).mkQ_surjective z
    have hdiff : y - f x ∈ (irrelevantIdeal 𝒜) • (⊤ : Submodule R N) := by
      have h0 : (modPowSub 𝒜 N 1).mkQ (y - f x) = 0 := by
        rw [map_sub, ← hz, modPowMap_mkQ, sub_self]
      simpa [modPowSub, pow_one] using (Submodule.Quotient.mk_eq_zero _).mp h0
    have hy : y = f x + (y - f x) := by abel
    rw [hy]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ hdiff

/-- **Graded Nakayama Lemma (injectivity for split maps)**: if `M` is bounded below, `f` is
homogeneous with a linear section `s` (`f ∘ s = id`), and `f mod I` is injective, then `f` is
injective. -/
theorem graded_nakayama_injective_of_split {N : Type*} [AddCommGroup N] [Module R N]
    (𝒩 : ℤ → AddSubgroup N) [GradedMod 𝒜 𝒩] {q₀ : ℤ} (hM : BoundedBelow ℳ q₀)
    {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f)
    (hsplit : ∃ s : N →ₗ[R] M, f.comp s = LinearMap.id)
    (hinj : Function.Injective (modPowMap 𝒜 f 1)) :
    Function.Injective f := by
  obtain ⟨s, hs⟩ := hsplit
  let K : Submodule R M := LinearMap.ker f
  have hK : K.IsHomogeneous ℳ := hf.ker_isHomogeneous
  let _ : GradedMod 𝒜 (subGrading ℳ K) := subGradedMod 𝒜 ℳ K hK
  have hKbb : BoundedBelow (subGrading ℳ K) q₀ := hM.subGrading K
  have hIK : (irrelevantIdeal 𝒜) • (⊤ : Submodule R K) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hxI : x.val ∈ (irrelevantIdeal 𝒜) • (⊤ : Submodule R M) := by
      have h0 : modPowMap 𝒜 f 1 ((modPowSub 𝒜 M 1).mkQ x.val) = 0 := by
        rw [modPowMap_mkQ, LinearMap.mem_ker.mp x.property, map_zero]
      have hmk0 : (modPowSub 𝒜 M 1).mkQ x.val = 0 := hinj (by simpa using h0)
      simpa [modPowSub, pow_one] using (Submodule.Quotient.mk_eq_zero _).mp hmk0
    let p : M →ₗ[R] K :=
      LinearMap.codRestrict K (LinearMap.id - s.comp f) fun m ↦ by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
          map_sub]
        have hfs : f (s (f m)) = f m := LinearMap.congr_fun hs (f m)
        rw [hfs, sub_self]
    have hpx : p x.val = x := by
      apply Subtype.ext
      change x.val - s (f x.val) = x.val
      rw [LinearMap.mem_ker.mp x.property, map_zero, sub_zero]
    rw [← hpx]
    refine Submodule.smul_induction_on hxI ?_ ?_
    · intro r hr m _
      rw [map_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro u v hu hv
      rw [map_add]
      exact Submodule.add_mem _ hu hv
  have _ : Subsingleton K := graded_nakayama_eq_bot 𝒜 (subGrading ℳ K) hKbb hIK
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  have h0 : (⟨x, hx⟩ : K) = 0 := Subsingleton.elim _ _
  exact (Submodule.mem_bot R).mpr (congrArg Subtype.val h0)

/-- **Graded Nakayama Lemma (bijectivity onto a projective target)**: if `M, N` are bounded below,
`N` is projective over `R`, and `f : M →ₗ[R] N` is homogeneous, then `f` is bijective iff
`f mod I : M / I M → N / I N` is bijective. -/
theorem graded_nakayama_bijective_of_projective {N : Type*} [AddCommGroup N] [Module R N]
    (𝒩 : ℤ → AddSubgroup N) [GradedMod 𝒜 𝒩] [Module.Projective R N]
    {q₀ q₁ : ℤ} (hM : BoundedBelow ℳ q₀) (hN : BoundedBelow 𝒩 q₁)
    {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) :
    Function.Bijective f ↔ Function.Bijective (modPowMap 𝒜 f 1) := by
  constructor
  · intro hbij
    refine ⟨?_, (graded_nakayama_surjective_iff 𝒜 ℳ 𝒩 hN hf).mp hbij.2⟩
    intro x y hxy
    obtain ⟨x', rfl⟩ := (modPowSub 𝒜 M 1).mkQ_surjective x
    obtain ⟨y', rfl⟩ := (modPowSub 𝒜 M 1).mkQ_surjective y
    have hdiff : f (x' - y') ∈ modPowSub 𝒜 N 1 := by
      have h0 : (modPowSub 𝒜 N 1).mkQ (f (x' - y')) = 0 := by
        rw [map_sub, map_sub]
        exact sub_eq_zero.mpr hxy
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    let e := LinearEquiv.ofBijective f hbij
    have hpre : x' - y' ∈ modPowSub 𝒜 M 1 := by
      have : x' - y' = e.symm (f (x' - y')) := (e.symm_apply_apply _).symm
      rw [this]
      exact map_modPowSub_le 𝒜 e.symm.toLinearMap 1 ⟨f (x' - y'), hdiff, rfl⟩
    exact sub_eq_zero.mp (by rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero _).mpr hpre)
  · intro hbij
    have hsurj : Function.Surjective f :=
      (graded_nakayama_surjective_iff 𝒜 ℳ 𝒩 hN hf).mpr hbij.2
    have hsplit : ∃ s : N →ₗ[R] M, f.comp s = LinearMap.id :=
      Module.projective_lifting_property f LinearMap.id hsurj
    exact ⟨graded_nakayama_injective_of_split 𝒜 ℳ 𝒩 hM hf hsplit hbij.1, hsurj⟩

/-- **Graded Nakayama Lemma (bijectivity onto a free target)**: specialization of
`graded_nakayama_bijective_of_projective` to `[Module.Free R N]`. -/
theorem graded_nakayama_bijective_of_free {N : Type*} [AddCommGroup N] [Module R N]
    (𝒩 : ℤ → AddSubgroup N) [GradedMod 𝒜 𝒩] [Module.Free R N]
    {q₀ q₁ : ℤ} (hM : BoundedBelow ℳ q₀) (hN : BoundedBelow 𝒩 q₁)
    {f : M →ₗ[R] N} (hf : IsHomogeneousMap ℳ 𝒩 f) :
    Function.Bijective f ↔ Function.Bijective (modPowMap 𝒜 f 1) :=
  graded_nakayama_bijective_of_projective 𝒜 ℳ 𝒩 hM hN hf

end BoundedBelowAndNakayama

/-! ### Section 4: Degreewise stabilization and graded inverse-limit recovery -/

section InverseLimitRecovery

variable {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜]
variable {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ℤ → AddSubgroup M) [GradedMod 𝒜 ℳ]

/-- The canonical transition map `M / I^n M →ₗ[R] M / I^m M` for `m ≤ n`. -/
def transitionMap (M : Type*) [AddCommGroup M] [Module R M] {m n : ℕ} (hmn : m ≤ n) :
    ModPow 𝒜 M n →ₗ[R] ModPow 𝒜 M m :=
  Submodule.factor (modPowSub_antitone 𝒜 M hmn)

theorem transitionMap_mkQ {m n : ℕ} (hmn : m ≤ n) (x : M) :
    transitionMap 𝒜 M hmn ((modPowSub 𝒜 M n).mkQ x) = (modPowSub 𝒜 M m).mkQ x := rfl

@[simp]
theorem transitionMap_refl (n : ℕ) :
    transitionMap 𝒜 M (le_refl n) = LinearMap.id := by
  ext x
  rfl

theorem transitionMap_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (transitionMap 𝒜 M hkm).comp (transitionMap 𝒜 M hmn) =
      transitionMap 𝒜 M (hkm.trans hmn) := by
  ext x
  rfl

theorem transitionMap_surjective {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (transitionMap 𝒜 M hmn) := by
  intro y
  obtain ⟨x, rfl⟩ := (modPowSub 𝒜 M m).mkQ_surjective y
  exact ⟨(modPowSub 𝒜 M n).mkQ x, rfl⟩

omit [GradedMod 𝒜 ℳ] in
theorem transitionMap_isHomogeneous {m n : ℕ} (hmn : m ≤ n) :
    IsHomogeneousMap (modPowGrading 𝒜 ℳ n) (modPowGrading 𝒜 ℳ m) (transitionMap 𝒜 M hmn) := by
  intro q y hy
  rcases hy with ⟨x, hx, rfl⟩
  exact ⟨x, hx, rfl⟩

/-- The restriction of `transitionMap` to internal degree `q`. -/
def transitionDegMap {m n : ℕ} (hmn : m ≤ n) (q : ℤ) :
    modPowGrading 𝒜 ℳ n q →ₗ[degZeroSubring 𝒜] modPowGrading 𝒜 ℳ m q :=
  (transitionMap_isHomogeneous 𝒜 ℳ hmn).restrictDeg 𝒜 q

@[simp]
theorem coe_transitionDegMap {m n : ℕ} (hmn : m ≤ n) (q : ℤ) (y : modPowGrading 𝒜 ℳ n q) :
    (transitionDegMap 𝒜 ℳ hmn q y : ModPow 𝒜 M m) = transitionMap 𝒜 M hmn y.val := rfl

/-- The restriction of `(modPowSub 𝒜 M n).mkQ` to internal degree `q`. -/
def quotientDegMap (n : ℕ) (q : ℤ) :
    ℳ q →ₗ[degZeroSubring 𝒜] modPowGrading 𝒜 ℳ n q where
  toFun x := ⟨(modPowSub 𝒜 M n).mkQ x.val, ⟨x.val, x.property, rfl⟩⟩
  map_add' x y := Subtype.ext (map_add _ x.val y.val)
  map_smul' r x := Subtype.ext (map_smul _ (r : R) x.val)

@[simp]
theorem coe_quotientDegMap (n : ℕ) (q : ℤ) (x : ℳ q) :
    (quotientDegMap 𝒜 ℳ n q x : ModPow 𝒜 M n) = (modPowSub 𝒜 M n).mkQ x.val := rfl

theorem transitionDegMap_comp_quotientDegMap {m n : ℕ} (hmn : m ≤ n) (q : ℤ) :
    (transitionDegMap 𝒜 ℳ hmn q).comp (quotientDegMap 𝒜 ℳ n q) = quotientDegMap 𝒜 ℳ m q := by
  ext x
  rfl

theorem quotientDegMap_surjective (n : ℕ) (q : ℤ) :
    Function.Surjective (quotientDegMap 𝒜 ℳ n q) := by
  rintro ⟨y, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

/-- **Degreewise stabilization**: for a bounded-below graded module `M` (bound `q₀`) and any
`q < q₀ + n`, the quotient map `M → M / I^n M` restricts to an `R₀`-linear equivalence on the
degree-`q` component `ℳ q ≃ₗ[degZeroSubring 𝒜] (M / I^n M)_q`. -/
def quotientDegreeEquivOfLt {q₀ : ℤ} (hM : BoundedBelow ℳ q₀)
    {n : ℕ} {q : ℤ} (hq : q < q₀ + n) :
    ℳ q ≃ₗ[degZeroSubring 𝒜] modPowGrading 𝒜 ℳ n q :=
  LinearEquiv.ofBijective (quotientDegMap 𝒜 ℳ n q)
    ⟨by
      intro x y hxy
      apply Subtype.ext
      have hdiff : x.val - y.val ∈ modPowSub 𝒜 M n := by
        have h0 : (modPowSub 𝒜 M n).mkQ (x.val - y.val) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
      have hcomp := pow_irrelevantIdeal_smul_component_eq_zero 𝒜 ℳ hM hdiff hq
      have hmem : x.val - y.val ∈ ℳ q := (ℳ q).sub_mem x.property y.property
      rw [DirectSum.decompose_of_mem_same ℳ hmem] at hcomp
      exact sub_eq_zero.mp hcomp,
    quotientDegMap_surjective 𝒜 ℳ n q⟩

@[simp]
theorem quotientDegreeEquivOfLt_apply {q₀ : ℤ} (hM : BoundedBelow ℳ q₀)
    {n : ℕ} {q : ℤ} (hq : q < q₀ + n) (x : ℳ q) :
    (quotientDegreeEquivOfLt 𝒜 ℳ hM hq x : ModPow 𝒜 M n) =
      (modPowSub 𝒜 M n).mkQ x.val := rfl

/-- For `m ≤ n` and `q < q₀ + m`, the transition map `(M / I^n M)_q → (M / I^m M)_q` is
bijective. -/
theorem transitionDegMap_bijective_of_lt {q₀ : ℤ} (hM : BoundedBelow ℳ q₀)
    {m n : ℕ} (hmn : m ≤ n) {q : ℤ} (hq : q < q₀ + m) :
    Function.Bijective (transitionDegMap 𝒜 ℳ hmn q) := by
  have hqn : q < q₀ + n := by
    have : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast hmn
    linarith
  have hcomp :
      ⇑(transitionDegMap 𝒜 ℳ hmn q) ∘ ⇑(quotientDegMap 𝒜 ℳ n q) =
        ⇑(quotientDegMap 𝒜 ℳ m q) := by
    funext x
    exact LinearMap.congr_fun (transitionDegMap_comp_quotientDegMap 𝒜 ℳ hmn q) x
  have hbm : Function.Bijective (quotientDegMap 𝒜 ℳ m q) :=
    (quotientDegreeEquivOfLt 𝒜 ℳ hM hq).bijective
  have hbn : Function.Bijective (quotientDegMap 𝒜 ℳ n q) :=
    (quotientDegreeEquivOfLt 𝒜 ℳ hM hqn).bijective
  refine ⟨?_, ?_⟩
  · intro x y hxy
    obtain ⟨x', rfl⟩ := hbn.2 x
    obtain ⟨y', rfl⟩ := hbn.2 y
    have h1 : quotientDegMap 𝒜 ℳ m q x' = quotientDegMap 𝒜 ℳ m q y' := by
      simpa [Function.comp_apply] using
        (congrFun hcomp x').symm.trans (hxy.trans (congrFun hcomp y'))
    rw [hbm.1 h1]
  · intro z
    obtain ⟨x, rfl⟩ := hbm.2 z
    exact ⟨quotientDegMap 𝒜 ℳ n q x, congrFun hcomp x⟩

/-- The degree-`q` inverse limit `varprojlim_n (M / I^n M)_q`: compatible families in
`∀ n, (M / I^n M)_q`. -/
def invLimitDeg (q : ℤ) :
    Submodule (degZeroSubring 𝒜) (∀ n : ℕ, modPowGrading 𝒜 ℳ n q) where
  carrier := { f | ∀ ⦃m n : ℕ⦄ (h : m ≤ n), transitionDegMap 𝒜 ℳ h q (f n) = f m }
  add_mem' {_ _} hf hg _ _ h := by
    simp [hf h, hg h]
  zero_mem' _ _ _ := by
    simp
  smul_mem' _ {_} hf _ _ h := by
    simp [hf h]

/-- Canonical map `ℳ q →ₗ[degZeroSubring 𝒜] invLimitDeg 𝒜 ℳ q`. -/
def toInvLimitDeg (q : ℤ) : ℳ q →ₗ[degZeroSubring 𝒜] invLimitDeg 𝒜 ℳ q where
  toFun x := ⟨fun n ↦ quotientDegMap 𝒜 ℳ n q x, fun _ _ h ↦
    LinearMap.congr_fun (transitionDegMap_comp_quotientDegMap 𝒜 ℳ h q) x⟩
  map_add' x y := Subtype.ext (funext fun _ ↦ map_add _ x y)
  map_smul' r x := Subtype.ext (funext fun _ ↦ map_smul _ r x)

/-- Degree-`q` inverse-limit recovery: for bounded-below `M`, `ℳ q ≃ₗ[R₀] invLimitDeg 𝒜 ℳ q`
for every `q : ℤ`. -/
def invLimitDegEquiv {q₀ : ℤ} (hM : BoundedBelow ℳ q₀) (q : ℤ) :
    ℳ q ≃ₗ[degZeroSubring 𝒜] invLimitDeg 𝒜 ℳ q :=
  LinearEquiv.ofBijective (toInvLimitDeg 𝒜 ℳ q)
    ⟨by
      intro x y hxy
      set N : ℕ := (max 0 (q - q₀ + 1)).toNat
      have hlt : q < q₀ + (N : ℤ) := by
        have hn : q - q₀ + 1 ≤ (N : ℤ) := by
          have : max 0 (q - q₀ + 1) ≤ ((max 0 (q - q₀ + 1)).toNat : ℤ) := by omega
          exact le_trans (le_max_right _ _) this
        linarith
      have hN : quotientDegMap 𝒜 ℳ N q x = quotientDegMap 𝒜 ℳ N q y :=
        congrFun (congrArg Subtype.val hxy) N
      exact (quotientDegreeEquivOfLt 𝒜 ℳ hM hlt).injective hN,
    by
      intro f
      set N : ℕ := (max 0 (q - q₀ + 1)).toNat
      have hlt : q < q₀ + (N : ℤ) := by
        have hn : q - q₀ + 1 ≤ (N : ℤ) := by
          have : max 0 (q - q₀ + 1) ≤ ((max 0 (q - q₀ + 1)).toNat : ℤ) := by omega
          exact le_trans (le_max_right _ _) this
        linarith
      let eN := quotientDegreeEquivOfLt 𝒜 ℳ hM hlt
      let x : ℳ q := eN.symm (f.val N)
      refine ⟨x, Subtype.ext (funext fun n ↦ ?_)⟩
      change quotientDegMap 𝒜 ℳ n q x = f.val n
      have hN : quotientDegMap 𝒜 ℳ N q x = f.val N := eN.apply_symm_apply (f.val N)
      rcases le_total n N with hnN | hNn
      · rw [← f.property hnN, ← hN]
        exact (LinearMap.congr_fun (transitionDegMap_comp_quotientDegMap 𝒜 ℳ hnN q) x).symm
      · have hinj := (transitionDegMap_bijective_of_lt 𝒜 ℳ hM hNn hlt).1
        apply hinj
        rw [f.property hNn, ← hN]
        exact LinearMap.congr_fun (transitionDegMap_comp_quotientDegMap 𝒜 ℳ hNn q) x⟩

/-- The **graded inverse limit** `GradedInvLimit 𝒜 ℳ` of the system `{M / I^n M}_{n : ℕ}`:
compatible families in `∀ n, M / I^n M` whose homogeneous support is uniformly bounded in a
single finite set of degrees `S : Finset ℤ` (equivalently `⨁_{q : ℤ} varprojlim_n (M / I^n M)_q`).
-/
def GradedInvLimit : Submodule R (∀ n : ℕ, ModPow 𝒜 M n) where
  carrier :=
    { f | (∀ ⦃m n : ℕ⦄ (h : m ≤ n), transitionMap 𝒜 M h (f n) = f m) ∧
      ∃ S : Finset ℤ, ∀ (n : ℕ) (q : ℤ), q ∉ S →
        (DirectSum.decompose (modPowGrading 𝒜 ℳ n) (f n) q : ModPow 𝒜 M n) = 0 }
  zero_mem' := ⟨fun _ _ _ ↦ map_zero _, ∅, fun _ _ _ ↦ by simp⟩
  add_mem' {_ _} hf hg := by
    refine ⟨fun _ _ h ↦ by simp [hf.1 h, hg.1 h], ?_⟩
    rcases hf.2 with ⟨Sf, hSf⟩
    rcases hg.2 with ⟨Sg, hSg⟩
    refine ⟨Sf ∪ Sg, fun n q hq ↦ ?_⟩
    have hqf : q ∉ Sf := fun h ↦ hq (Finset.mem_union_left _ h)
    have hqg : q ∉ Sg := fun h ↦ hq (Finset.mem_union_right _ h)
    simp [hSf n q hqf, hSg n q hqg]
  smul_mem' r {f} hf := by
    classical
    refine ⟨fun _ _ h ↦ by simp [hf.1 h], ?_⟩
    rcases hf.2 with ⟨Sf, hSf⟩
    refine ⟨(Sf ×ˢ (DirectSum.decompose 𝒜 r).support).image
      (fun p ↦ p.fst + (p.snd : ℤ)), fun n q hq ↦ ?_⟩
    change (DirectSum.decompose (modPowGrading 𝒜 ℳ n) (r • f n) q : ModPow 𝒜 M n) = 0
    rw [decompose_smul_eq_sum 𝒜 (modPowGrading 𝒜 ℳ n)]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hqdf : q - (d : ℤ) ∉ Sf := by
      intro hmem
      apply hq
      refine Finset.mem_image.mpr ⟨(q - d, d), Finset.mem_product.mpr ⟨hmem, hd⟩, ?_⟩
      simp
    rw [hSf n (q - d) hqdf, smul_zero]

/-- The degree-`q` piece of `GradedInvLimit 𝒜 ℳ`: compatible families supported in degree `q`. -/
def gradedInvLimitGrading (q : ℤ) : AddSubgroup (GradedInvLimit 𝒜 ℳ) where
  carrier := { f | ∀ n : ℕ, f.val n ∈ modPowGrading 𝒜 ℳ n q }
  zero_mem' _ := (modPowGrading 𝒜 ℳ _ q).zero_mem
  add_mem' hf hg n := (modPowGrading 𝒜 ℳ n q).add_mem (hf n) (hg n)
  neg_mem' hf n := (modPowGrading 𝒜 ℳ n q).neg_mem (hf n)

/-- Degree-`q` component of an element `f ∈ GradedInvLimit 𝒜 ℳ`. -/
def gradedInvLimitComponent (f : GradedInvLimit 𝒜 ℳ) (q : ℤ) :
    gradedInvLimitGrading 𝒜 ℳ q :=
  ⟨⟨fun n ↦ (DirectSum.decompose (modPowGrading 𝒜 ℳ n) (f.val n) q : ModPow 𝒜 M n),
    ⟨fun _ _ h ↦ by
      rw [← (transitionMap_isHomogeneous 𝒜 ℳ h).decompose (f.val _) q, f.property.1 h],
    ⟨{q}, fun n q' hq' ↦ by
      have hne : q ≠ q' := fun h ↦ hq' (Finset.mem_singleton.mpr h.symm)
      exact DirectSum.decompose_of_mem_ne (modPowGrading 𝒜 ℳ n)
        (DirectSum.decompose (modPowGrading 𝒜 ℳ n) (f.val n) q).property hne⟩⟩⟩,
    fun n ↦ (DirectSum.decompose (modPowGrading 𝒜 ℳ n) (f.val n) q).property⟩

/-- `GradedInvLimit 𝒜 ℳ` is canonically a `ℤ`-graded `R`-module (`GradedMod 𝒜`). -/
instance gradedInvLimitGradedMod : GradedMod 𝒜 (gradedInvLimitGrading 𝒜 ℳ) where
  decompose' f :=
    ∑ q ∈ f.property.2.choose,
      DirectSum.of (fun q ↦ gradedInvLimitGrading 𝒜 ℳ q) q (gradedInvLimitComponent 𝒜 ℳ f q)
  left_inv f := by
    classical
    apply Subtype.ext
    funext n
    rw [map_sum]
    simp only [DirectSum.coeAddMonoidHom_of, Submodule.coe_sum, Finset.sum_apply]
    change ∑ q ∈ f.property.2.choose,
      (DirectSum.decompose (modPowGrading 𝒜 ℳ n) (f.val n) q : ModPow 𝒜 M n) = f.val n
    have hsup :
        (DirectSum.decompose (modPowGrading 𝒜 ℳ n) (f.val n)).support ⊆ f.property.2.choose := by
      intro q hq
      by_contra hnot
      have h0 := f.property.2.choose_spec n q hnot
      exact (DFinsupp.mem_support_iff.mp hq) (Subtype.ext h0)
    rw [← Finset.sum_subset hsup]
    · exact DirectSum.sum_support_decompose (modPowGrading 𝒜 ℳ n) (f.val n)
    · intro q _ hq
      have h0 : DirectSum.decompose (modPowGrading 𝒜 ℳ n) (f.val n) q = 0 := by
        simpa [DFinsupp.mem_support_iff] using hq
      simp [h0]
  right_inv y := by
    classical
    ext q
    rw [directSum_finset_sum_apply]
    set f : GradedInvLimit 𝒜 ℳ := DirectSum.coeAddMonoidHom (gradedInvLimitGrading 𝒜 ℳ) y
    have hcomp : gradedInvLimitComponent 𝒜 ℳ f q = y q := by
      apply Subtype.ext
      apply Subtype.ext
      funext n
      change (DirectSum.decompose (modPowGrading 𝒜 ℳ n) (f.val n) q : ModPow 𝒜 M n) =
        ((y q).val.val n)
      have hfn : f.val n = ∑ j ∈ y.support, ((y j).val.val n) := by
        have hsum : f = ∑ j ∈ y.support, ((y j).val) := by
          change DirectSum.coeAddMonoidHom (gradedInvLimitGrading 𝒜 ℳ) y = _
          conv_lhs => rw [← DirectSum.sum_support_of y]
          rw [map_sum]
          simp
        rw [hsum, Submodule.coe_sum, Finset.sum_apply]
      rw [hfn, DirectSum.decompose_sum, directSum_finset_sum_apply, addSubgroup_coe_sum]
      have hterm :
          ∀ j : ℤ,
            (DirectSum.decompose (modPowGrading 𝒜 ℳ n) ((y j).val.val n) q : ModPow 𝒜 M n) =
              if j = q then (y j).val.val n else 0 := by
        intro j
        split_ifs with hj
        · subst hj
          exact DirectSum.decompose_of_mem_same (modPowGrading 𝒜 ℳ n) ((y j).property n)
        · exact DirectSum.decompose_of_mem_ne (modPowGrading 𝒜 ℳ n) ((y j).property n) hj
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · have h0 : y q = 0 := by simpa [DFinsupp.mem_support_iff] using hmem
        simp [h0]
    by_cases hq : q ∈ f.property.2.choose
    · rw [Finset.sum_eq_single q]
      · rw [DirectSum.of_eq_same, hcomp]
      · intro b _ hb
        rw [DirectSum.of_eq_of_ne _ _ _ hb.symm]
      · intro h
        exact absurd hq h
    · rw [Finset.sum_eq_zero]
      · symm
        rw [← hcomp]
        exact f.property.2.choose_spec _ q hq
      · intro b hb
        have hbq : b ≠ q := fun h ↦ hq (h ▸ hb)
        rw [DirectSum.of_eq_of_ne _ _ _ hbq.symm]
  smul_mem := fun {_ _ _ _} hr hf n ↦
    GradedMod.smul_mem (𝒜 := 𝒜) (ℳ := modPowGrading 𝒜 ℳ n) hr (hf n)

/-- Identification of the degree-`q` piece of `GradedInvLimit 𝒜 ℳ` with `invLimitDeg 𝒜 ℳ q`. -/
def gradedInvLimitGradingEquiv (q : ℤ) :
    gradedInvLimitGrading 𝒜 ℳ q ≃ₗ[degZeroSubring 𝒜] invLimitDeg 𝒜 ℳ q where
  toFun f := ⟨fun n ↦ ⟨f.val.val n, f.property n⟩, fun _ _ h ↦ Subtype.ext (f.val.property.1 h)⟩
  invFun g :=
    ⟨⟨fun n ↦ (g.val n).val,
      ⟨fun _ _ h ↦ congrArg Subtype.val (g.property h),
      ⟨{q}, fun n q' hq' ↦ by
        have hne : q ≠ q' := fun h ↦ hq' (Finset.mem_singleton.mpr h.symm)
        exact DirectSum.decompose_of_mem_ne (modPowGrading 𝒜 ℳ n) (g.val n).property hne⟩⟩⟩,
      fun n ↦ (g.val n).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The canonical `R`-linear map `M →ₗ[R] GradedInvLimit 𝒜 ℳ`. -/
def toGradedInvLimit : M →ₗ[R] GradedInvLimit 𝒜 ℳ where
  toFun m :=
    ⟨fun n ↦ (modPowSub 𝒜 M n).mkQ m,
      ⟨fun _ _ _ ↦ rfl, by
        classical
        refine ⟨(DirectSum.decompose ℳ m).support, fun n q hq ↦ ?_⟩
        rw [quotientGradedMod_decompose 𝒜 ℳ (pow_irrelevantIdeal_smul_isHomogeneous 𝒜 ℳ n) m q]
        have h0 : DirectSum.decompose ℳ m q = 0 := by
          simpa [DFinsupp.mem_support_iff] using hq
        simp [h0]⟩⟩
  map_add' x y := Subtype.ext (funext fun _ ↦ map_add _ x y)
  map_smul' r x := Subtype.ext (funext fun _ ↦ map_smul _ r x)

@[simp]
theorem toGradedInvLimit_apply (m : M) (n : ℕ) :
    (toGradedInvLimit 𝒜 ℳ m).val n = (modPowSub 𝒜 M n).mkQ m := rfl

theorem toGradedInvLimit_isHomogeneous :
    IsHomogeneousMap ℳ (gradedInvLimitGrading 𝒜 ℳ) (toGradedInvLimit 𝒜 ℳ) :=
  fun _ _ hx _ ↦ ⟨_, hx, rfl⟩

/-- **Graded inverse-limit recovery (`notes-B-sec6-7.md` §C.11)**: for every bounded-below
`ℤ`-graded `R`-module `M`, the canonical map `M → GradedInvLimit 𝒜 ℳ` is an exact graded
`R`-module isomorphism `M ≃ₗ[R] GradedInvLimit 𝒜 ℳ`. -/
def gradedInverseLimitEquiv {q₀ : ℤ} (hM : BoundedBelow ℳ q₀) :
    M ≃ₗ[R] GradedInvLimit 𝒜 ℳ :=
  LinearEquiv.ofBijective (toGradedInvLimit 𝒜 ℳ)
    ⟨by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      have hmem : x ∈ ⨅ n : ℕ, modPowSub 𝒜 M n := by
        rw [Submodule.mem_iInf]
        intro n
        have h0 : (modPowSub 𝒜 M n).mkQ x = 0 :=
          congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp hx)) n
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
      rw [iInf_pow_smul_eq_bot 𝒜 ℳ hM] at hmem
      exact hmem,
    by
      classical
      intro f
      rcases f.property.2 with ⟨S, hS⟩
      let m : ℤ → M := fun q ↦
        ((invLimitDegEquiv 𝒜 ℳ hM q).symm
          (gradedInvLimitGradingEquiv 𝒜 ℳ q (gradedInvLimitComponent 𝒜 ℳ f q))).val
      refine ⟨∑ q ∈ S, m q, Subtype.ext (funext fun n ↦ ?_)⟩
      rw [toGradedInvLimit_apply, map_sum]
      have hterm :
          ∀ q ∈ S,
            (modPowSub 𝒜 M n).mkQ (m q) =
              (DirectSum.decompose (modPowGrading 𝒜 ℳ n) (f.val n) q : ModPow 𝒜 M n) := by
        intro q _
        have heq :=
          (invLimitDegEquiv 𝒜 ℳ hM q).apply_symm_apply
            (gradedInvLimitGradingEquiv 𝒜 ℳ q (gradedInvLimitComponent 𝒜 ℳ f q))
        exact congrArg Subtype.val (congrFun (congrArg Subtype.val heq) n)
      rw [Finset.sum_congr rfl hterm]
      have hsup : (DirectSum.decompose (modPowGrading 𝒜 ℳ n) (f.val n)).support ⊆ S := by
        intro q hq
        by_contra hnot
        exact (DFinsupp.mem_support_iff.mp hq) (Subtype.ext (hS n q hnot))
      rw [← Finset.sum_subset hsup]
      · exact DirectSum.sum_support_decompose (modPowGrading 𝒜 ℳ n) (f.val n)
      · intro q _ hq
        have h0 : DirectSum.decompose (modPowGrading 𝒜 ℳ n) (f.val n) q = 0 := by
          simpa [DFinsupp.mem_support_iff] using hq
        simp [h0]⟩

theorem gradedInverseLimitEquiv_isHomogeneous {q₀ : ℤ} (hM : BoundedBelow ℳ q₀) :
    IsHomogeneousMap ℳ (gradedInvLimitGrading 𝒜 ℳ)
      (gradedInverseLimitEquiv 𝒜 ℳ hM).toLinearMap :=
  toGradedInvLimit_isHomogeneous 𝒜 ℳ

theorem gradedInverseLimitEquiv_symm_isHomogeneous {q₀ : ℤ} (hM : BoundedBelow ℳ q₀) :
    IsHomogeneousMap (gradedInvLimitGrading 𝒜 ℳ) ℳ
      (gradedInverseLimitEquiv 𝒜 ℳ hM).symm.toLinearMap :=
  (gradedInverseLimitEquiv_isHomogeneous 𝒜 ℳ hM).symm

end InverseLimitRecovery

/-! ### Section 5: Graded chain complexes and cohomology recovery (Paper X l. 3651–3667) -/

section GradedComplexes

universe u

variable {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜]

/-- A cochain complex of `ℤ`-graded `R`-modules with degree-`0` homogeneous differentials of
cohomological degree `+1` (bidegree `(1, 0)` in the `(h, q)` convention of Paper X §6.5). -/
structure GradedComplex where
  /-- The underlying `R`-module in cohomological degree `h`. -/
  obj : ℤ → Type u
  /-- Additive group structure on each degree. -/
  addCommGroup : ∀ h : ℤ, AddCommGroup (obj h)
  /-- `R`-module structure on each degree. -/
  module : ∀ h : ℤ, Module R (obj h)
  /-- Internal `ℤ`-grading on `obj h`. -/
  grading : ∀ h : ℤ, ℤ → AddSubgroup (obj h)
  /-- Graded `R`-module structure on `obj h`. -/
  gradedMod : ∀ h : ℤ, GradedMod 𝒜 (grading h)
  /-- The differentials `d i j : obj i →ₗ[R] obj j` (zero unless `i + 1 = j`). -/
  d : ∀ i j : ℤ, obj i →ₗ[R] obj j
  /-- Differentials vanish off `j = i + 1`. -/
  d_eq_zero : ∀ i j : ℤ, i + 1 ≠ j → d i j = 0
  /-- Each differential preserves the internal `ℤ`-grading. -/
  d_homogeneous : ∀ i j : ℤ, IsHomogeneousMap (grading i) (grading j) (d i j)
  /-- `d j k ∘ d i j = 0`. -/
  d_comp_d : ∀ i j k : ℤ, (d j k).comp (d i j) = 0

attribute [instance] GradedComplex.addCommGroup GradedComplex.module GradedComplex.gradedMod

namespace GradedComplex

variable {𝒜}

/-- Convenience constructor building a `GradedComplex` from consecutive differentials
`d h : obj h →ₗ[R] obj (h + 1)`. -/
def ofSucc (obj : ℤ → Type u) [∀ h, AddCommGroup (obj h)] [∀ h, Module R (obj h)]
    (grading : ∀ h, ℤ → AddSubgroup (obj h)) [∀ h, GradedMod 𝒜 (grading h)]
    (d : ∀ h : ℤ, obj h →ₗ[R] obj (h + 1))
    (d_hom : ∀ h : ℤ, IsHomogeneousMap (grading h) (grading (h + 1)) (d h))
    (d_sq : ∀ h : ℤ, (d (h + 1)).comp (d h) = 0) : GradedComplex.{u} 𝒜 where
  obj := obj
  addCommGroup := inferInstance
  module := inferInstance
  grading := grading
  gradedMod := inferInstance
  d i j := if h : i + 1 = j then h ▸ d i else 0
  d_eq_zero i j h := by split_ifs with h' <;> [exact absurd h' h; rfl]
  d_homogeneous i j := by
    split_ifs with h
    · subst h
      exact d_hom i
    · exact IsHomogeneousMap.zero
  d_comp_d i j k := by
    split_ifs with h2 h1
    · subst h1 h2
      exact d_sq i
    · ext x; simp
    · ext x; simp
    · ext x; simp

/-- A graded complex is uniformly bounded below by `q₀` if every cohomological degree `P.obj h`
is bounded below by `q₀` in internal degree. -/
def UniformlyBoundedBelow (P : GradedComplex.{u} 𝒜) (q₀ : ℤ) : Prop :=
  ∀ h : ℤ, BoundedBelow (P.grading h) q₀

/-- Degree-`q` differential `P^i_q →ₗ[R₀] P^j_q`. -/
def dDeg (P : GradedComplex.{u} 𝒜) (i j q : ℤ) :
    P.grading i q →ₗ[degZeroSubring 𝒜] P.grading j q :=
  (P.d_homogeneous i j).restrictDeg 𝒜 q

theorem dDeg_comp_dDeg (P : GradedComplex.{u} 𝒜) (i j k q : ℤ) :
    (P.dDeg j k q).comp (P.dDeg i j q) = 0 := by
  ext x
  exact congrArg (fun f : P.obj i →ₗ[R] P.obj k ↦ f x.val) (P.d_comp_d i j k)

/-- Cocycles `Z^h(P) = ker(d : P^h → P^{h+1})`. -/
def cycles (P : GradedComplex.{u} 𝒜) (h : ℤ) : Submodule R (P.obj h) :=
  LinearMap.ker (P.d h (h + 1))

/-- Coboundaries `B^h(P) = range(d : P^{h-1} → P^h)`. -/
def boundaries (P : GradedComplex.{u} 𝒜) (h : ℤ) : Submodule R (P.obj h) :=
  LinearMap.range (P.d (h - 1) h)

omit [GradedRing 𝒜] in
theorem boundaries_le_cycles (P : GradedComplex.{u} 𝒜) (h : ℤ) :
    P.boundaries h ≤ P.cycles h := by
  rintro _ ⟨x, rfl⟩
  rw [cycles, LinearMap.mem_ker]
  exact LinearMap.congr_fun (P.d_comp_d (h - 1) h (h + 1)) x

omit [GradedRing 𝒜] in
theorem cycles_isHomogeneous (P : GradedComplex.{u} 𝒜) (h : ℤ) :
    (P.cycles h).IsHomogeneous (P.grading h) :=
  (P.d_homogeneous h (h + 1)).ker_isHomogeneous

omit [GradedRing 𝒜] in
theorem boundaries_isHomogeneous (P : GradedComplex.{u} 𝒜) (h : ℤ) :
    (P.boundaries h).IsHomogeneous (P.grading h) :=
  (P.d_homogeneous (h - 1) h).range_isHomogeneous

/-- Total cohomology `H^h(P) = Z^h(P) ⧸ B^h(P)`. -/
def cohomology (P : GradedComplex.{u} 𝒜) (h : ℤ) : Type u :=
  P.cycles h ⧸ (P.boundaries h).comap (P.cycles h).subtype

instance cohomologyAddCommGroup (P : GradedComplex.{u} 𝒜) (h : ℤ) :
    AddCommGroup (P.cohomology h) :=
  Submodule.Quotient.addCommGroup _

instance cohomologyModule (P : GradedComplex.{u} 𝒜) (h : ℤ) :
    Module R (P.cohomology h) :=
  Submodule.Quotient.module _

/-- Degree-`q` cocycles `Z^h(P)_q = ker(d_q : P^h_q → P^{h+1}_q)`. -/
def cyclesDeg (P : GradedComplex.{u} 𝒜) (h q : ℤ) :
    Submodule (degZeroSubring 𝒜) (P.grading h q) :=
  LinearMap.ker (P.dDeg h (h + 1) q)

/-- Degree-`q` coboundaries `B^h(P)_q = range(d_q : P^{h-1}_q → P^h_q)`. -/
def boundariesDeg (P : GradedComplex.{u} 𝒜) (h q : ℤ) :
    Submodule (degZeroSubring 𝒜) (P.grading h q) :=
  LinearMap.range (P.dDeg (h - 1) h q)

theorem boundariesDeg_le_cyclesDeg (P : GradedComplex.{u} 𝒜) (h q : ℤ) :
    P.boundariesDeg h q ≤ P.cyclesDeg h q := by
  rintro _ ⟨x, rfl⟩
  rw [cyclesDeg, LinearMap.mem_ker]
  exact LinearMap.congr_fun (P.dDeg_comp_dDeg (h - 1) h (h + 1) q) x

/-- Degree-`q` cohomology `H^h(P)_q = Z^h(P)_q ⧸ B^h(P)_q`. -/
abbrev cohomologyDeg (P : GradedComplex.{u} 𝒜) (h q : ℤ) : Type u :=
  P.cyclesDeg h q ⧸ (P.boundariesDeg h q).comap (P.cyclesDeg h q).subtype

/-- Canonical `GradedMod 𝒜` on `P.cycles h`. -/
instance cyclesGradedMod (P : GradedComplex.{u} 𝒜) (h : ℤ) :
    GradedMod 𝒜 (subGrading (P.grading h) (P.cycles h)) :=
  subGradedMod 𝒜 (P.grading h) (P.cycles h) (P.cycles_isHomogeneous h)

omit [GradedRing 𝒜] in
theorem boundariesInCycles_isHomogeneous (P : GradedComplex.{u} 𝒜) (h : ℤ) :
    ((P.boundaries h).comap (P.cycles h).subtype).IsHomogeneous
      (subGrading (P.grading h) (P.cycles h)) := by
  intro q x hx
  change ((DirectSum.decompose (subGrading (P.grading h) (P.cycles h)) x q : P.cycles h) :
    P.obj h) ∈ P.boundaries h
  rw [subGradedMod_decompose 𝒜 (P.grading h) (P.cycles_isHomogeneous h) x q]
  exact P.boundaries_isHomogeneous h q hx

/-- The induced internal `ℤ`-grading on total cohomology `H^h(P)`. -/
def cohomologyGrading (P : GradedComplex.{u} 𝒜) (h : ℤ) : ℤ → AddSubgroup (P.cohomology h) :=
  quotientGrading (subGrading (P.grading h) (P.cycles h))
    ((P.boundaries h).comap (P.cycles h).subtype)

/-- Canonical `GradedMod 𝒜` structure on total cohomology `H^h(P)`. -/
instance cohomologyGradedMod (P : GradedComplex.{u} 𝒜) (h : ℤ) :
    GradedMod 𝒜 (P.cohomologyGrading h) :=
  quotientGradedMod 𝒜 (subGrading (P.grading h) (P.cycles h))
    ((P.boundaries h).comap (P.cycles h).subtype) (P.boundariesInCycles_isHomogeneous h)

/-- Canonical `R₀`-linear isomorphism between the degree-`q` graded piece of total cohomology
`H^h(P)` and the degree-`q` cohomology `H^h(P)_q = Z^h(P)_q ⧸ B^h(P)_q`. -/
def cohomologyPieceEquiv (P : GradedComplex.{u} 𝒜) (h q : ℤ) :
    P.cohomologyDeg h q ≃ₗ[degZeroSubring 𝒜] P.cohomologyGrading h q := by
  let toCyclesFun : P.cyclesDeg h q → P.cycles h := fun z ↦
    ⟨z.val.val, by
      rw [cycles, LinearMap.mem_ker]
      exact congrArg Subtype.val (LinearMap.mem_ker.mp z.property)⟩
  let mkB := ((P.boundaries h).comap (P.cycles h).subtype).mkQ
  let toCycles : P.cyclesDeg h q →ₗ[degZeroSubring 𝒜] P.cohomologyGrading h q :=
    { toFun := fun z ↦ ⟨mkB (toCyclesFun z), ⟨toCyclesFun z, z.val.property, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (by
        change mkB (toCyclesFun x + toCyclesFun y) = mkB (toCyclesFun x) + mkB (toCyclesFun y)
        exact map_add mkB (toCyclesFun x) (toCyclesFun y))
      map_smul' := fun r z ↦ Subtype.ext (by
        change mkB ((r : R) • toCyclesFun z) = (r : R) • mkB (toCyclesFun z)
        exact map_smul mkB (r : R) (toCyclesFun z)) }
  have hker :
      (P.boundariesDeg h q).comap (P.cyclesDeg h q).subtype ≤ LinearMap.ker toCycles := by
    rintro z ⟨w, hw⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change mkB (toCyclesFun z) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨w.val, congrArg Subtype.val hw⟩
  let φ : P.cohomologyDeg h q →ₗ[degZeroSubring 𝒜] P.cohomologyGrading h q :=
    Submodule.liftQ _ toCycles hker
  refine LinearEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    have h0 : mkB (toCyclesFun z) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hy)
    have hbd : z.val.val ∈ P.boundaries h :=
      Submodule.mem_comap.mp
        ((Submodule.Quotient.mk_eq_zero ((P.boundaries h).comap (P.cycles h).subtype)).mp h0)
    rcases hbd with ⟨w, hw⟩
    have hbdq : z.val ∈ P.boundariesDeg h q := by
      refine ⟨DirectSum.decompose (P.grading (h - 1)) w q, Subtype.ext ?_⟩
      change P.d (h - 1) h (DirectSum.decompose (P.grading (h - 1)) w q : P.obj (h - 1)) =
        z.val.val
      rw [← (P.d_homogeneous (h - 1) h).decompose w q, hw,
        DirectSum.decompose_of_mem_same (P.grading h) z.val.property]
    exact (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hbdq)
  · rintro ⟨y, ⟨z, hz, rfl⟩⟩
    refine ⟨Submodule.mkQ _ ⟨⟨z.val, hz⟩, Subtype.ext (LinearMap.mem_ker.mp z.property)⟩, rfl⟩

theorem coe_cohomologyPieceEquiv_mkQ (P : GradedComplex.{u} 𝒜) (h q : ℤ) (z : P.cyclesDeg h q) :
    (P.cohomologyPieceEquiv h q
      (Submodule.mkQ ((P.boundariesDeg h q).comap (P.cyclesDeg h q).subtype) z) :
      P.cohomology h) =
      ((P.boundaries h).comap (P.cycles h).subtype).mkQ
        ⟨z.val.val, by
          rw [cycles, LinearMap.mem_ker]
          exact congrArg Subtype.val (LinearMap.mem_ker.mp z.property)⟩ := rfl

/-- Reduction of a graded chain complex `P` modulo `I^n`: `(P / I^n P)^h = P^h / I^n P^h`. -/
def modPow (P : GradedComplex.{u} 𝒜) (n : ℕ) : GradedComplex.{u} 𝒜 where
  obj h := ModPow 𝒜 (P.obj h) n
  addCommGroup _ := inferInstance
  module _ := inferInstance
  grading h := modPowGrading 𝒜 (P.grading h) n
  gradedMod _ := inferInstance
  d i j := modPowMap 𝒜 (P.d i j) n
  d_eq_zero i j h := by
    rw [P.d_eq_zero i j h, modPowMap_zero]
  d_homogeneous i j := modPowMap_isHomogeneous 𝒜 (P.grading i) (P.grading j) (P.d_homogeneous i j) n
  d_comp_d i j k := by
    rw [← modPowMap_comp, P.d_comp_d i j k, modPowMap_zero]

end GradedComplex

/-- A homogeneous chain map `f : P → Q` between graded chain complexes. -/
structure GradedComplexHom (P Q : GradedComplex.{u} 𝒜) where
  /-- Component map in cohomological degree `h`. -/
  f : ∀ h : ℤ, P.obj h →ₗ[R] Q.obj h
  /-- Each component preserves the internal `ℤ`-grading. -/
  homogeneous : ∀ h : ℤ, IsHomogeneousMap (P.grading h) (Q.grading h) (f h)
  /-- Commutation with differentials. -/
  comm : ∀ i j : ℤ, (Q.d i j).comp (f i) = (f j).comp (P.d i j)

namespace GradedComplexHom

variable {𝒜}

/-- Restriction of `f` to bidegree `(h, q)`. -/
def mapDeg {P Q : GradedComplex.{u} 𝒜} (φ : GradedComplexHom 𝒜 P Q) (h q : ℤ) :
    P.grading h q →ₗ[degZeroSubring 𝒜] Q.grading h q :=
  (φ.homogeneous h).restrictDeg 𝒜 q

theorem mapDeg_comm {P Q : GradedComplex.{u} 𝒜} (φ : GradedComplexHom 𝒜 P Q) (i j q : ℤ) :
    (Q.dDeg i j q).comp (φ.mapDeg i q) = (φ.mapDeg j q).comp (P.dDeg i j q) := by
  ext x
  exact LinearMap.congr_fun (φ.comm i j) x.val

/-- Reduction of a homogeneous chain map modulo `I^n`. -/
def modPow {P Q : GradedComplex.{u} 𝒜} (φ : GradedComplexHom 𝒜 P Q) (n : ℕ) :
    GradedComplexHom 𝒜 (P.modPow n) (Q.modPow n) where
  f h := modPowMap 𝒜 (φ.f h) n
  homogeneous h := modPowMap_isHomogeneous 𝒜 (P.grading h) (Q.grading h) (φ.homogeneous h) n
  comm i j := by
    change (modPowMap 𝒜 (Q.d i j) n).comp (modPowMap 𝒜 (φ.f i) n) =
      (modPowMap 𝒜 (φ.f j) n).comp (modPowMap 𝒜 (P.d i j) n)
    rw [← modPowMap_comp, ← modPowMap_comp, φ.comm i j]

/-- The canonical quotient chain map `P → P / I^n P`. -/
def modPowProj (P : GradedComplex.{u} 𝒜) (n : ℕ) :
    GradedComplexHom 𝒜 P (P.modPow n) where
  f h := (modPowSub 𝒜 (P.obj h) n).mkQ
  homogeneous h _ _ hx := ⟨_, hx, rfl⟩
  comm i j := by
    ext x
    rfl

/-- Induced `R`-linear map on total cohomology `H^h(P) →ₗ[R] H^h(Q)`. -/
def mapCohomology {P Q : GradedComplex.{u} 𝒜} (φ : GradedComplexHom 𝒜 P Q) (h : ℤ) :
    P.cohomology h →ₗ[R] Q.cohomology h :=
  let onCycles : P.cycles h →ₗ[R] Q.cycles h :=
    LinearMap.codRestrict (Q.cycles h) ((φ.f h).comp (P.cycles h).subtype) fun z ↦ by
      rw [GradedComplex.cycles, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
      have hc := LinearMap.congr_fun (φ.comm h (h + 1)) z.val
      simp only [LinearMap.comp_apply] at hc
      rw [hc, LinearMap.mem_ker.mp z.property, map_zero]
  Submodule.mapQ _ _ onCycles fun z hz ↦ by
    rcases hz with ⟨w, hw⟩
    refine ⟨φ.f (h - 1) w, ?_⟩
    have hc := LinearMap.congr_fun (φ.comm (h - 1) h) w
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hw]
    rfl

omit [GradedRing 𝒜] in
theorem mapCohomology_isHomogeneous {P Q : GradedComplex.{u} 𝒜}
    (φ : GradedComplexHom 𝒜 P Q) (h : ℤ) :
    IsHomogeneousMap (P.cohomologyGrading h) (Q.cohomologyGrading h) (φ.mapCohomology h) := by
  intro q y hy
  rcases hy with ⟨z, hz, rfl⟩
  refine ⟨⟨φ.f h z.val, by
      rw [GradedComplex.cycles, LinearMap.mem_ker]
      have hc := LinearMap.congr_fun (φ.comm h (h + 1)) z.val
      simp only [LinearMap.comp_apply] at hc
      rw [hc, LinearMap.mem_ker.mp z.property, map_zero]⟩,
    φ.homogeneous h hz, rfl⟩

/-- Induced `R₀`-linear map on degree-`q` cohomology `H^h(P)_q →ₗ[R₀] H^h(Q)_q`. -/
def mapCohomologyDeg {P Q : GradedComplex.{u} 𝒜} (φ : GradedComplexHom 𝒜 P Q) (h q : ℤ) :
    P.cohomologyDeg h q →ₗ[degZeroSubring 𝒜] Q.cohomologyDeg h q :=
  let onCycles : P.cyclesDeg h q →ₗ[degZeroSubring 𝒜] Q.cyclesDeg h q :=
    LinearMap.codRestrict (Q.cyclesDeg h q) ((φ.mapDeg h q).comp (P.cyclesDeg h q).subtype)
      fun z ↦ by
        rw [GradedComplex.cyclesDeg, LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.coe_subtype]
        have hc := LinearMap.congr_fun (φ.mapDeg_comm h (h + 1) q) z.val
        simp only [LinearMap.comp_apply] at hc
        rw [hc, LinearMap.mem_ker.mp z.property, map_zero]
  Submodule.mapQ _ _ onCycles fun z hz ↦ by
    rcases hz with ⟨w, hw⟩
    refine ⟨φ.mapDeg (h - 1) q w, ?_⟩
    have hc := LinearMap.congr_fun (φ.mapDeg_comm (h - 1) h q) w
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hw]
    rfl

theorem mapCohomologyDeg_comp {P Q L : GradedComplex.{u} 𝒜}
    (ψ : GradedComplexHom 𝒜 Q L) (φ : GradedComplexHom 𝒜 P Q) (h q : ℤ) :
    (ψ.mapCohomologyDeg h q).comp (φ.mapCohomologyDeg h q) =
      ({ f := fun k ↦ (ψ.f k).comp (φ.f k)
         homogeneous := fun k ↦ (ψ.homogeneous k).comp (φ.homogeneous k)
         comm := fun i j ↦ by
           rw [← LinearMap.comp_assoc, ψ.comm i j, LinearMap.comp_assoc, φ.comm i j,
             LinearMap.comp_assoc] } : GradedComplexHom 𝒜 P L).mapCohomologyDeg h q := by
  ext z
  rfl

/-- `mapCohomologyDeg` matches the degree-`q` restriction of `mapCohomology` under
`cohomologyPieceEquiv`. -/
theorem mapCohomology_restrictDeg_eq {P Q : GradedComplex.{u} 𝒜}
    (φ : GradedComplexHom 𝒜 P Q) (h q : ℤ) :
    ((φ.mapCohomology_isHomogeneous h).restrictDeg 𝒜 q).comp
        (P.cohomologyPieceEquiv h q).toLinearMap =
      (Q.cohomologyPieceEquiv h q).toLinearMap.comp (φ.mapCohomologyDeg h q) := by
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
  apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, IsHomogeneousMap.coe_restrictDeg,
    GradedComplex.coe_cohomologyPieceEquiv_mkQ]
  rfl

/-- A chain map is an isomorphism if every component `f h` is bijective. -/
def IsIso {P Q : GradedComplex.{u} 𝒜} (φ : GradedComplexHom 𝒜 P Q) : Prop :=
  ∀ h : ℤ, Function.Bijective (φ.f h)

/-- A chain map is a quasi-isomorphism if it induces a bijection on `H^h` for all `h`. -/
def IsQuasiIso {P Q : GradedComplex.{u} 𝒜} (φ : GradedComplexHom 𝒜 P Q) : Prop :=
  ∀ h : ℤ, Function.Bijective (φ.mapCohomology h)

theorem isQuasiIso_iff_forall_deg {P Q : GradedComplex.{u} 𝒜} (φ : GradedComplexHom 𝒜 P Q) :
    φ.IsQuasiIso ↔ ∀ h q : ℤ, Function.Bijective (φ.mapCohomologyDeg h q) := by
  constructor
  · intro hqi h q
    have hdeg := (((φ.mapCohomology_isHomogeneous h).bijective_iff_forall_deg 𝒜).mp (hqi h)) q
    have hcomp := φ.mapCohomology_restrictDeg_eq h q
    have hL : Function.Bijective
        (((φ.mapCohomology_isHomogeneous h).restrictDeg 𝒜 q).comp
          (P.cohomologyPieceEquiv h q).toLinearMap) :=
      hdeg.comp (P.cohomologyPieceEquiv h q).bijective
    rw [hcomp] at hL
    exact ⟨fun x y hxy ↦ hL.1 (by simp [hxy]),
      fun z ↦ by
        obtain ⟨x, hx⟩ := hL.2 (Q.cohomologyPieceEquiv h q z)
        exact ⟨x, (Q.cohomologyPieceEquiv h q).injective hx⟩⟩
  · intro hdeg h
    rw [(φ.mapCohomology_isHomogeneous h).bijective_iff_forall_deg 𝒜]
    intro q
    have hcomp := φ.mapCohomology_restrictDeg_eq h q
    have hR : Function.Bijective
        ((Q.cohomologyPieceEquiv h q).toLinearMap.comp (φ.mapCohomologyDeg h q)) :=
      (Q.cohomologyPieceEquiv h q).bijective.comp (hdeg h q)
    rw [← hcomp] at hR
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨x', rfl⟩ := (P.cohomologyPieceEquiv h q).surjective x
      obtain ⟨y', rfl⟩ := (P.cohomologyPieceEquiv h q).surjective y
      exact congrArg (P.cohomologyPieceEquiv h q) (hR.1 hxy)
    · intro z
      obtain ⟨x', hx'⟩ := hR.2 z
      exact ⟨P.cohomologyPieceEquiv h q x', hx'⟩

end GradedComplexHom

/-- **Cohomology stabilization modulo `I^n`** (Paper X §6.5 l. 3651–3667): if `P` is bounded
below by `q₀` in cohomological degrees `h - 1`, `h`, and `h + 1`, then for every `q < q₀ + n`,
the projection `P → P / I^n P` induces an `R₀`-linear isomorphism
`H^h(P)_q ≃ₗ[degZeroSubring 𝒜] H^h(P / I^n P)_q`. -/
def gradedComplexHomologyEquivModPow (P : GradedComplex.{u} 𝒜) {h q₀ q : ℤ} {n : ℕ}
    (hprev : BoundedBelow (P.grading (h - 1)) q₀)
    (hcurr : BoundedBelow (P.grading h) q₀)
    (hnext : BoundedBelow (P.grading (h + 1)) q₀)
    (hq : q < q₀ + n) :
    P.cohomologyDeg h q ≃ₗ[degZeroSubring 𝒜] (P.modPow n).cohomologyDeg h q := by
  let ePrev := quotientDegreeEquivOfLt 𝒜 (P.grading (h - 1)) hprev hq
  let eCurr := quotientDegreeEquivOfLt 𝒜 (P.grading h) hcurr hq
  let eNext := quotientDegreeEquivOfLt 𝒜 (P.grading (h + 1)) hnext hq
  let π := GradedComplexHom.modPowProj P n
  refine LinearEquiv.ofBijective (π.mapCohomologyDeg h q) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    have hbdQ : π.mapDeg h q z.val ∈ (P.modPow n).boundariesDeg h q := by
      have h0 :
          Submodule.mkQ
              (((P.modPow n).boundariesDeg h q).comap ((P.modPow n).cyclesDeg h q).subtype)
              ⟨π.mapDeg h q z.val, by
                rw [GradedComplex.cyclesDeg, LinearMap.mem_ker]
                have hc := LinearMap.congr_fun (π.mapDeg_comm h (h + 1) q) z.val
                simp only [LinearMap.comp_apply] at hc
                rw [hc, LinearMap.mem_ker.mp z.property, map_zero]⟩ = 0 :=
        LinearMap.mem_ker.mp hy
      exact Submodule.mem_comap.mp
        ((Submodule.Quotient.mk_eq_zero
          (((P.modPow n).boundariesDeg h q).comap ((P.modPow n).cyclesDeg h q).subtype)).mp h0)
    rcases hbdQ with ⟨wQ, hwQ⟩
    obtain ⟨w, rfl⟩ := ePrev.surjective wQ
    have hcomm : (P.modPow n).dDeg (h - 1) h q (ePrev w) = eCurr (P.dDeg (h - 1) h q w) := by
      apply Subtype.ext
      rfl
    have heq : eCurr (P.dDeg (h - 1) h q w) = eCurr z.val := hcomm.symm.trans hwQ
    have hbdP : z.val ∈ P.boundariesDeg h q := ⟨w, eCurr.injective heq⟩
    exact (Submodule.mem_bot _).mpr ((Submodule.Quotient.mk_eq_zero _).mpr hbdP)
  · intro yQ
    obtain ⟨zQ, rfl⟩ := Submodule.mkQ_surjective _ yQ
    obtain ⟨z, hz⟩ := eCurr.surjective zQ.val
    have hcyc : z ∈ P.cyclesDeg h q := by
      rw [GradedComplex.cyclesDeg, LinearMap.mem_ker]
      apply eNext.injective
      have h0 : eNext 0 = 0 := map_zero eNext
      rw [h0]
      have hcomm : eNext (P.dDeg h (h + 1) q z) = (P.modPow n).dDeg h (h + 1) q (eCurr z) := by
        apply Subtype.ext
        rfl
      rw [hcomm, hz]
      exact zQ.property
    refine ⟨Submodule.mkQ _ ⟨z, hcyc⟩, ?_⟩
    apply congrArg (Submodule.mkQ _)
    exact Subtype.ext hz

/-- Specialization of `gradedComplexHomologyEquivModPow` to uniformly bounded-below
complexes. -/
def gradedComplexHomologyEquivModPowOfUniform (P : GradedComplex.{u} 𝒜) {q₀ q : ℤ} {n : ℕ}
    (hP : P.UniformlyBoundedBelow q₀) (hq : q < q₀ + n) (h : ℤ) :
    P.cohomologyDeg h q ≃ₗ[degZeroSubring 𝒜] (P.modPow n).cohomologyDeg h q :=
  gradedComplexHomologyEquivModPow 𝒜 P (hP (h - 1)) (hP h) (hP (h + 1)) hq

/-- **Isomorphism detection modulo `I^n`**: a homogeneous chain map `φ : P → Q` between
uniformly bounded-below complexes is an isomorphism iff `φ mod I^n` is an isomorphism in all
internal degrees `q < q₀ + n` for every `n : ℕ`. -/
theorem gradedComplex_iso_iff_mod_pow {P Q : GradedComplex.{u} 𝒜} {q₀ : ℤ}
    (hP : P.UniformlyBoundedBelow q₀) (hQ : Q.UniformlyBoundedBelow q₀)
    (φ : GradedComplexHom 𝒜 P Q) :
    φ.IsIso ↔
      ∀ (n : ℕ) (h q : ℤ), q < q₀ + n → Function.Bijective ((φ.modPow n).mapDeg h q) := by
  have hcomm :
      ∀ (n : ℕ) (h q : ℤ) (hq : q < q₀ + n),
        ((φ.modPow n).mapDeg h q).comp
            (quotientDegreeEquivOfLt 𝒜 (P.grading h) (hP h) hq).toLinearMap =
          (quotientDegreeEquivOfLt 𝒜 (Q.grading h) (hQ h) hq).toLinearMap.comp
            (φ.mapDeg h q) := by
    intro n h q hq
    ext x
    rfl
  constructor
  · intro hiso n h q hq
    have hdeg := (((φ.homogeneous h).bijective_iff_forall_deg 𝒜).mp (hiso h)) q
    let eP := quotientDegreeEquivOfLt 𝒜 (P.grading h) (hP h) hq
    let eQ := quotientDegreeEquivOfLt 𝒜 (Q.grading h) (hQ h) hq
    have hR : Function.Bijective (eQ.toLinearMap.comp (φ.mapDeg h q)) := eQ.bijective.comp hdeg
    rw [← hcomm n h q hq] at hR
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨x', rfl⟩ := eP.surjective x
      obtain ⟨y', rfl⟩ := eP.surjective y
      exact congrArg eP (hR.1 hxy)
    · intro z
      obtain ⟨x', hx'⟩ := hR.2 z
      exact ⟨eP x', hx'⟩
  · intro hmod h
    rw [(φ.homogeneous h).bijective_iff_forall_deg 𝒜]
    intro q
    set n : ℕ := (max 0 (q - q₀ + 1)).toNat
    have hq : q < q₀ + (n : ℤ) := by
      have hn : q - q₀ + 1 ≤ (n : ℤ) := by
        have : max 0 (q - q₀ + 1) ≤ ((max 0 (q - q₀ + 1)).toNat : ℤ) := by omega
        exact le_trans (le_max_right _ _) this
      linarith
    let eP := quotientDegreeEquivOfLt 𝒜 (P.grading h) (hP h) hq
    let eQ := quotientDegreeEquivOfLt 𝒜 (Q.grading h) (hQ h) hq
    have hL : Function.Bijective (((φ.modPow n).mapDeg h q).comp eP.toLinearMap) :=
      (hmod n h q hq).comp eP.bijective
    rw [hcomm n h q hq] at hL
    exact ⟨fun _ _ hxy ↦ hL.1 (congrArg eQ hxy),
      fun z ↦ by
        obtain ⟨x, hx⟩ := hL.2 (eQ z)
        exact ⟨x, eQ.injective hx⟩⟩

/-- **Quasi-isomorphism detection modulo `I^n`** (Paper X §6.5 l. 3651–3667): a homogeneous chain
map `φ : P → Q` between uniformly bounded-below complexes is a quasi-isomorphism iff `φ mod I^n`
induces a bijection on `H^h(-)_q` for all `n : ℕ`, `h : ℤ`, and `q < q₀ + n`. -/
theorem gradedComplex_quasiIso_iff_mod_pow {P Q : GradedComplex.{u} 𝒜} {q₀ : ℤ}
    (hP : P.UniformlyBoundedBelow q₀) (hQ : Q.UniformlyBoundedBelow q₀)
    (φ : GradedComplexHom 𝒜 P Q) :
    φ.IsQuasiIso ↔
      ∀ (n : ℕ) (h q : ℤ), q < q₀ + n →
        Function.Bijective ((φ.modPow n).mapCohomologyDeg h q) := by
  have hcomm :
      ∀ (n : ℕ) (h q : ℤ) (hq : q < q₀ + n),
        ((φ.modPow n).mapCohomologyDeg h q).comp
            (gradedComplexHomologyEquivModPowOfUniform 𝒜 P hP hq h).toLinearMap =
          (gradedComplexHomologyEquivModPowOfUniform 𝒜 Q hQ hq h).toLinearMap.comp
            (φ.mapCohomologyDeg h q) := by
    intro n h q hq
    apply LinearMap.ext
    intro y
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
    rfl
  rw [φ.isQuasiIso_iff_forall_deg]
  constructor
  · intro hqi n h q hq
    let eP := gradedComplexHomologyEquivModPowOfUniform 𝒜 P hP hq h
    let eQ := gradedComplexHomologyEquivModPowOfUniform 𝒜 Q hQ hq h
    have hR : Function.Bijective (eQ.toLinearMap.comp (φ.mapCohomologyDeg h q)) :=
      eQ.bijective.comp (hqi h q)
    rw [← hcomm n h q hq] at hR
    refine ⟨?_, ?_⟩
    · intro x y hxy
      obtain ⟨x', rfl⟩ := eP.surjective x
      obtain ⟨y', rfl⟩ := eP.surjective y
      exact congrArg eP (hR.1 hxy)
    · intro z
      obtain ⟨x', hx'⟩ := hR.2 z
      exact ⟨eP x', hx'⟩
  · intro hmod h q
    set n : ℕ := (max 0 (q - q₀ + 1)).toNat
    have hq : q < q₀ + (n : ℤ) := by
      have hn : q - q₀ + 1 ≤ (n : ℤ) := by
        have : max 0 (q - q₀ + 1) ≤ ((max 0 (q - q₀ + 1)).toNat : ℤ) := by omega
        exact le_trans (le_max_right _ _) this
      linarith
    let eP := gradedComplexHomologyEquivModPowOfUniform 𝒜 P hP hq h
    let eQ := gradedComplexHomologyEquivModPowOfUniform 𝒜 Q hQ hq h
    have hL : Function.Bijective (((φ.modPow n).mapCohomologyDeg h q).comp eP.toLinearMap) :=
      (hmod n h q hq).comp eP.bijective
    rw [hcomm n h q hq] at hL
    exact ⟨fun x y hxy ↦ hL.1 (by
        change eQ (φ.mapCohomologyDeg h q x) = eQ (φ.mapCohomologyDeg h q y); rw [hxy]),
      fun z ↦ by
        obtain ⟨x, hx⟩ := hL.2 (eQ z)
        exact ⟨x, eQ.injective hx⟩⟩

end GradedComplexes

/-! ### Section 6: Homogeneous Hom recovery and finite-level stabilization -/

section HomRecovery

variable {R : Type*} [CommRing R] (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜]
variable {M : Type*} [AddCommGroup M] [Module R M] (ℳ : ℤ → AddSubgroup M) [GradedMod 𝒜 ℳ]
variable {N : Type*} [AddCommGroup N] [Module R N] (𝒩 : ℤ → AddSubgroup N) [GradedMod 𝒜 𝒩]

/-- The `R₀`-module `Hom^{gr}_R(M, N)` of degree-`0` homogeneous `R`-linear maps `M →ₗ[R] N`. -/
def HomGr : Submodule (degZeroSubring 𝒜) (M →ₗ[R] N) where
  carrier := { f | IsHomogeneousMap ℳ 𝒩 f }
  zero_mem' := IsHomogeneousMap.zero
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul_degZero (𝒜 := 𝒜) (r := r)

/-- Reduction modulo `I^n` on homogeneous Homs:
`Hom^{gr}_R(M, N) →ₗ[R₀] Hom^{gr}_R(M / I^n M, N / I^n N)`. -/
def toModPowHomGr (n : ℕ) :
    HomGr 𝒜 ℳ 𝒩 →ₗ[degZeroSubring 𝒜]
      HomGr 𝒜 (modPowGrading 𝒜 ℳ n) (modPowGrading 𝒜 𝒩 n) where
  toFun f := ⟨modPowMap 𝒜 f.val n, modPowMap_isHomogeneous 𝒜 ℳ 𝒩 f.property n⟩
  map_add' _ _ := Subtype.ext (by ext x; rfl)
  map_smul' _ _ := Subtype.ext (by ext x; rfl)

/-- Transition map on homogeneous Homs for `m ≤ n`:
`Hom^{gr}(M / I^n M, N / I^n N) →ₗ[R₀] Hom^{gr}(M / I^m M, N / I^m N)`. -/
def homTransition {m n : ℕ} (hmn : m ≤ n) :
    HomGr 𝒜 (modPowGrading 𝒜 ℳ n) (modPowGrading 𝒜 𝒩 n) →ₗ[degZeroSubring 𝒜]
      HomGr 𝒜 (modPowGrading 𝒜 ℳ m) (modPowGrading 𝒜 𝒩 m) where
  toFun g :=
    let lift : ModPow 𝒜 M m →ₗ[R] ModPow 𝒜 N m :=
      Submodule.liftQ (modPowSub 𝒜 M m)
        ((transitionMap 𝒜 N hmn).comp (g.val.comp (modPowSub 𝒜 M n).mkQ))
        (fun x hx ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply]
          refine Submodule.smul_induction_on hx ?_ ?_
          · intro r hr y _
            rw [map_smul, map_smul, map_smul]
            obtain ⟨z, hz⟩ := (modPowSub 𝒜 N m).mkQ_surjective
              (transitionMap 𝒜 N hmn (g.val ((modPowSub 𝒜 M n).mkQ y)))
            rw [← hz, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact Submodule.smul_mem_smul hr Submodule.mem_top
          · intro u v hu hv
            rw [map_add, map_add, map_add, hu, hv, add_zero])
    ⟨lift, by
      intro q y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact transitionMap_isHomogeneous 𝒜 𝒩 hmn (g.property ⟨x, hx, rfl⟩)⟩
  map_add' _ _ := Subtype.ext (by ext x; simp)
  map_smul' _ _ := Subtype.ext (by ext x; simp)

omit [GradedMod 𝒜 ℳ] in
theorem homTransition_apply_mkQ {m n : ℕ} (hmn : m ≤ n)
    (g : HomGr 𝒜 (modPowGrading 𝒜 ℳ n) (modPowGrading 𝒜 𝒩 n)) (x : M) :
    (homTransition 𝒜 ℳ 𝒩 hmn g).val ((modPowSub 𝒜 M m).mkQ x) =
      transitionMap 𝒜 N hmn (g.val ((modPowSub 𝒜 M n).mkQ x)) := rfl

omit [GradedMod 𝒜 ℳ] in
theorem homTransition_toModPowHomGr {m n : ℕ} (hmn : m ≤ n) (f : HomGr 𝒜 ℳ 𝒩) :
    homTransition 𝒜 ℳ 𝒩 hmn (toModPowHomGr 𝒜 ℳ 𝒩 n f) = toModPowHomGr 𝒜 ℳ 𝒩 m f := by
  apply Subtype.ext
  ext x
  rfl

/-- The inverse limit `varprojlim_n Hom^{gr}(M / I^n M, N / I^n N)` of compatible homogeneous
maps modulo powers of `I`. -/
def HomGrInvLimit :
    Submodule (degZeroSubring 𝒜)
      (∀ n : ℕ, HomGr 𝒜 (modPowGrading 𝒜 ℳ n) (modPowGrading 𝒜 𝒩 n)) where
  carrier := { g | ∀ ⦃m n : ℕ⦄ (h : m ≤ n), homTransition 𝒜 ℳ 𝒩 h (g n) = g m }
  zero_mem' _ _ _ := map_zero _
  add_mem' hf hg _ _ h := by simp [hf h, hg h]
  smul_mem' _ _ hf _ _ h := by simp [hf h]

/-- Canonical `R₀`-linear map `Hom^{gr}_R(M, N) →ₗ[R₀] varprojlim_n Hom^{gr}(M/I^n, N/I^n)`. -/
def toHomGrInvLimit : HomGr 𝒜 ℳ 𝒩 →ₗ[degZeroSubring 𝒜] HomGrInvLimit 𝒜 ℳ 𝒩 where
  toFun f := ⟨fun n ↦ toModPowHomGr 𝒜 ℳ 𝒩 n f, fun _ _ h ↦ homTransition_toModPowHomGr 𝒜 ℳ 𝒩 h f⟩
  map_add' f g := Subtype.ext (funext fun _ ↦ map_add _ f g)
  map_smul' r f := Subtype.ext (funext fun _ ↦ map_smul _ r f)

/-- **Homogeneous Hom inverse-limit recovery** (Paper X §6.5 l. 3651–3667): for any `ℤ`-graded
`R`-module `M` and any bounded-below `ℤ`-graded `R`-module `N`, the canonical map
`Hom^{gr}_R(M, N) ≃ₗ[R₀] varprojlim_n Hom^{gr}(M / I^n M, N / I^n N)` is an isomorphism. -/
def homGradedInverseLimitEquiv {q₁ : ℤ} (hN : BoundedBelow 𝒩 q₁) :
    HomGr 𝒜 ℳ 𝒩 ≃ₗ[degZeroSubring 𝒜] HomGrInvLimit 𝒜 ℳ 𝒩 :=
  LinearEquiv.ofBijective (toHomGrInvLimit 𝒜 ℳ 𝒩)
    ⟨by
      intro f₁ f₂ h
      apply Subtype.ext
      ext x
      have hdiff : f₁.val x - f₂.val x ∈ ⨅ n : ℕ, modPowSub 𝒜 N n := by
        rw [Submodule.mem_iInf]
        intro n
        have hn : (modPowSub 𝒜 N n).mkQ (f₁.val x) = (modPowSub 𝒜 N n).mkQ (f₂.val x) :=
          LinearMap.congr_fun (congrArg Subtype.val (congrFun (congrArg Subtype.val h) n))
            ((modPowSub 𝒜 M n).mkQ x)
        have h0 : (modPowSub 𝒜 N n).mkQ (f₁.val x - f₂.val x) = 0 := by
          rw [map_sub]
          exact sub_eq_zero.mpr hn
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
      rw [iInf_pow_smul_eq_bot 𝒜 𝒩 hN] at hdiff
      exact sub_eq_zero.mp ((Submodule.mem_bot R).mp hdiff),
    by
      intro g
      let F : M →ₗ[R] GradedInvLimit 𝒜 𝒩 :=
        { toFun := fun x ↦
            ⟨fun n ↦ (g.val n).val ((modPowSub 𝒜 M n).mkQ x),
              ⟨fun m n h ↦ by
                have hcompat := g.property h
                exact LinearMap.congr_fun (congrArg Subtype.val hcompat)
                  ((modPowSub 𝒜 M m).mkQ x), by
                classical
                refine ⟨(DirectSum.decompose ℳ x).support, fun n q hq ↦ ?_⟩
                have hhom :
                    IsHomogeneousMap ℳ (modPowGrading 𝒜 𝒩 n)
                      ((g.val n).val.comp (modPowSub 𝒜 M n).mkQ) :=
                  (g.val n).property.comp (fun _ _ hx ↦ ⟨_, hx, rfl⟩)
                change (DirectSum.decompose (modPowGrading 𝒜 𝒩 n)
                  (((g.val n).val.comp (modPowSub 𝒜 M n).mkQ) x) q : ModPow 𝒜 N n) = 0
                rw [hhom.decompose x q]
                have h0 : DirectSum.decompose ℳ x q = 0 := by
                  simpa [DFinsupp.mem_support_iff] using hq
                simp [h0]⟩⟩
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp)
          map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp) }
      have hF : IsHomogeneousMap ℳ (gradedInvLimitGrading 𝒜 𝒩) F :=
        fun _ _ hx n ↦ (g.val n).property ⟨_, hx, rfl⟩
      let eN := gradedInverseLimitEquiv 𝒜 𝒩 hN
      let f : M →ₗ[R] N := eN.symm.toLinearMap.comp F
      have hf : IsHomogeneousMap ℳ 𝒩 f :=
        (gradedInverseLimitEquiv_symm_isHomogeneous 𝒜 𝒩 hN).comp hF
      refine ⟨⟨f, hf⟩, Subtype.ext (funext fun n ↦ Subtype.ext ?_)⟩
      ext x
      change (modPowSub 𝒜 N n).mkQ (eN.symm (F x)) = (g.val n).val ((modPowSub 𝒜 M n).mkQ x)
      have happly : eN (eN.symm (F x)) = F x := eN.apply_symm_apply (F x)
      exact congrFun (congrArg Subtype.val happly) n⟩

/-- `M` is generated as an `R`-module in internal degrees `≤ d₁`. -/
def GeneratedInDegLe (d₁ : ℤ) : Prop :=
  Submodule.span R (⋃ (q : ℤ) (_ : q ≤ d₁), (ℳ q : Set M)) = ⊤

omit [GradedMod 𝒜 ℳ] in
/-- **Finite-level injectivity of `Hom^{gr}` modulo `I^n`**: if `M` is generated in degrees `≤ d₁`
and `N` is bounded below by `q₁`, then for any single `n` with `d₁ < q₁ + n`, two homogeneous maps
`M →ₗ[R] N` are equal iff they agree modulo `I^n`. -/
theorem homGr_modPow_injective_of_generatedInDegLe {d₁ q₁ : ℤ} {n : ℕ}
    (hgen : GeneratedInDegLe (R := R) ℳ d₁) (hN : BoundedBelow 𝒩 q₁) (hd : d₁ < q₁ + n) :
    Function.Injective (toModPowHomGr 𝒜 ℳ 𝒩 n) := by
  intro f₁ f₂ h
  apply Subtype.ext
  have hker : Submodule.span R (⋃ (q : ℤ) (_ : q ≤ d₁), (ℳ q : Set M)) ≤
      LinearMap.ker (f₁.val - f₂.val) := by
    rw [Submodule.span_le]
    rintro x hx
    simp only [Set.mem_iUnion, SetLike.mem_coe] at hx
    rcases hx with ⟨q, hq, hxq⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply]
    have hqlt : q < q₁ + n := lt_of_le_of_lt hq hd
    have hmod :
        (modPowSub 𝒜 N n).mkQ (f₁.val x) = (modPowSub 𝒜 N n).mkQ (f₂.val x) :=
      LinearMap.congr_fun (congrArg Subtype.val h) ((modPowSub 𝒜 M n).mkQ x)
    have h12 :
        quotientDegreeEquivOfLt 𝒜 𝒩 hN hqlt ⟨f₁.val x, f₁.property hxq⟩ =
          quotientDegreeEquivOfLt 𝒜 𝒩 hN hqlt ⟨f₂.val x, f₂.property hxq⟩ :=
      Subtype.ext hmod
    exact sub_eq_zero.mpr (congrArg Subtype.val
      ((quotientDegreeEquivOfLt 𝒜 𝒩 hN hqlt).injective h12))
  rw [hgen, top_le_iff] at hker
  ext x
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hker ▸ Submodule.mem_top))

/-- **Finite-level Hom stabilization for free graded modules generated in degrees `≤ d₁`**:
if `M` has a homogeneous `R`-basis `(b i)` with `deg i ≤ d₁`, `N` is bounded below by `q₁`,
and `d₁ < q₁ + n`, then reduction modulo `I^n` induces an `R₀`-linear isomorphism
`Hom^{gr}_R(M, N) ≃ₗ[R₀] Hom^{gr}_R(M / I^n M, N / I^n N)`. -/
def homGrModPowEquivOfBasisDegLe {ι : Type*} (b : Module.Basis ι R M) (deg : ι → ℤ)
    (hb_hom : ∀ i : ι, b i ∈ ℳ (deg i)) {d₁ q₁ : ℤ} {n : ℕ}
    (hb_deg : ∀ i : ι, deg i ≤ d₁) (hN : BoundedBelow 𝒩 q₁) (hd : d₁ < q₁ + n) :
    HomGr 𝒜 ℳ 𝒩 ≃ₗ[degZeroSubring 𝒜]
      HomGr 𝒜 (modPowGrading 𝒜 ℳ n) (modPowGrading 𝒜 𝒩 n) := by
  have hgen : GeneratedInDegLe (R := R) ℳ d₁ := by
    rw [GeneratedInDegLe, eq_top_iff, ← b.span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    simp only [Set.mem_iUnion, SetLike.mem_coe]
    exact ⟨deg i, hb_deg i, hb_hom i⟩
  refine LinearEquiv.ofBijective (toModPowHomGr 𝒜 ℳ 𝒩 n)
    ⟨homGr_modPow_injective_of_generatedInDegLe 𝒜 ℳ 𝒩 hgen hN hd, ?_⟩
  intro g
  let y : ι → N := fun i ↦
    ((quotientDegreeEquivOfLt 𝒜 𝒩 hN (lt_of_le_of_lt (hb_deg i) hd)).symm
      ⟨g.val ((modPowSub 𝒜 M n).mkQ (b i)), g.property ⟨b i, hb_hom i, rfl⟩⟩).val
  have hy_mem : ∀ i : ι, y i ∈ 𝒩 (deg i) := fun i ↦
    ((quotientDegreeEquivOfLt 𝒜 𝒩 hN (lt_of_le_of_lt (hb_deg i) hd)).symm
      ⟨g.val ((modPowSub 𝒜 M n).mkQ (b i)), g.property ⟨b i, hb_hom i, rfl⟩⟩).property
  have hy_mod : ∀ i : ι, (modPowSub 𝒜 N n).mkQ (y i) = g.val ((modPowSub 𝒜 M n).mkQ (b i)) :=
    fun i ↦ congrArg Subtype.val
      ((quotientDegreeEquivOfLt 𝒜 𝒩 hN (lt_of_le_of_lt (hb_deg i) hd)).apply_symm_apply
        ⟨g.val ((modPowSub 𝒜 M n).mkQ (b i)), g.property ⟨b i, hb_hom i, rfl⟩⟩)
  let f : M →ₗ[R] N := b.constr R y
  have hf_hom : IsHomogeneousMap ℳ 𝒩 f := by
    classical
    intro q x hx
    have hx_repr :
        x = ∑ i ∈ (b.repr x).support,
          ∑ d ∈ (DirectSum.decompose 𝒜 (b.repr x i)).support,
            (DirectSum.decompose 𝒜 (b.repr x i) d : R) • b i := by
      conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul, DirectSum.sum_support_decompose 𝒜 (b.repr x i)]
    have hx_q :
        x = ∑ i ∈ (b.repr x).support,
          ∑ d ∈ (DirectSum.decompose 𝒜 (b.repr x i)).support,
            if deg i + (d : ℤ) = q then
              (DirectSum.decompose 𝒜 (b.repr x i) d : R) • b i
            else 0 := by
      conv_lhs => rw [← DirectSum.decompose_of_mem_same ℳ hx, hx_repr]
      rw [DirectSum.decompose_sum]
      simp_rw [DirectSum.decompose_sum, directSum_finset_sum_apply, addSubgroup_coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      have hmem : (DirectSum.decompose 𝒜 (b.repr x i) d : R) • b i ∈ ℳ (deg i + d) :=
        GradedMod.smul_mem (𝒜 := 𝒜) (DirectSum.decompose 𝒜 (b.repr x i) d).property (hb_hom i)
      split_ifs with h
      · rw [h] at hmem
        exact DirectSum.decompose_of_mem_same ℳ hmem
      · exact DirectSum.decompose_of_mem_ne ℳ hmem h
    rw [hx_q, map_sum]
    refine (𝒩 q).sum_mem fun i _ ↦ ?_
    rw [map_sum]
    refine (𝒩 q).sum_mem fun d _ ↦ ?_
    split_ifs with h
    · rw [map_smul, Module.Basis.constr_basis]
      have hmem : (DirectSum.decompose 𝒜 (b.repr x i) d : R) • y i ∈ 𝒩 (deg i + d) :=
        GradedMod.smul_mem (𝒜 := 𝒜) (DirectSum.decompose 𝒜 (b.repr x i) d).property (hy_mem i)
      rwa [h] at hmem
    · rw [map_zero]
      exact (𝒩 q).zero_mem
  refine ⟨⟨f, hf_hom⟩, Subtype.ext ?_⟩
  have hspan :
      Submodule.span R (Set.range (fun i : ι ↦ (modPowSub 𝒜 M n).mkQ (b i))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨x, rfl⟩ := (modPowSub 𝒜 M n).mkQ_surjective z
    rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine LinearMap.ext_on hspan ?_
  rintro _ ⟨i, rfl⟩
  change (modPowSub 𝒜 N n).mkQ (b.constr R y (b i)) = g.val ((modPowSub 𝒜 M n).mkQ (b i))
  rw [Module.Basis.constr_basis]
  exact hy_mod i

end HomRecovery

end ExoticS4.GradedCompletionLimit
