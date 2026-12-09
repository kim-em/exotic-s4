import ExoticS4.Paper.PageEstimate.TraceSupport

/-!
# The first page of a trace over simples

This file formalizes Section 1 of `blueprint/spikes/X-page-first-extensions.md`, which
corrects formula (1.1) of `blueprint/spikes/X-page-trace-support.md`.

The trace `∫^w hom(w, Φ w)` (X 5855–5860, 5927–5929) is computed by the normalized cyclic bar
complex over a set of simples. A chain of bar length `n` is `(f₁, …, f_n; m)` with
`f_i : L_{μ_{i-1}} → L_{μ_i}` reduced and `m : L_{μ_n} → Φ L_{μ_0}`. Its total degree is
`δ = Σ (δ(f_i) - 1) + δ(m)`. By Proposition X:7.2(2) (X 3947–3953) a reduced morphism between
simples has `δ ≥ 1`, and by Proposition X:7.3 (X 4202–4205) the coefficient has `δ ≥ 0`.

* `FirstPageData`: the graded spaces `E μ ν d` of reduced morphisms and `B μ ν d` of
  coefficients, with these two vanishing conditions.
* `FirstPageData.summand_subsingleton_of_delta_neg`, `FirstPage.chains_subsingleton_of_neg`:
  the complex is in `δ ≥ 0`.
* `FirstPageData.chainsZeroEquiv`: its part of `δ = 0` and bar length `n` is
  `⊕ E¹(μ_0, μ_1) ⊗ … ⊗ E¹(μ_{n-1}, μ_n) ⊗ B⁰(μ_n, μ_0)`, where `E¹` is all of `δ = 1`
  (bidegrees `(0, 1)`, `(-1, 2)`, …). For `n = 0` this is `⊕_μ Hom^{δ=0}(L_μ, Φ L_μ)`
  (`FirstPageData.chainsZeroZeroEquiv`), the formula (1.1) of the earlier note.
* `FirstPage`: the chains with a differential that removes one bar letter and raises `δ` by
  one. `FirstPage.HZeroEquivCocycles`: `H⁰_δ` is the kernel of the differential on the chains
  of `δ = 0`.
* `FirstPage.cocycles_zero_eq_sup`, `FirstPage.disjoint_lengthZero_positiveLength`: bar
  length zero is a direct summand of `H⁰_δ`, with complement the cocycles of positive bar
  length. `LengthComplex.lengthZero_eq_cocycles_iff`: it is all of `H⁰_δ` exactly when there
  is no cocycle of positive bar length.
* `FirstPage.lof_one_mem_cocycles_inf_positiveLength`, `jetPage_positive_cocycle`: a chain
  `(f; m)` whose two faces cancel is such a cocycle, and for the jets `(θ; 1)` of X 5903 it
  is not zero. So the summand of bar length zero is a proper summand in general.

**Scope of the support theorems.** `TraceHeart.support_halfTwist`,
`TraceHeart.four_dvd_of_node` and `TraceClasses.act_eq_zero` in `TraceSupport.lean` concern
`Hom^{δ=0}(L_μ, Φ L_μ)`, that is the summand of bar length zero
(`FirstPageData.lengthZeroClasses`). `LengthComplex.lengthZero_eq_bot_of_slot` is what they
give for a label crossing a node: that summand vanishes after localization. The hypothesis
`hzero` of `DGCat.residueTorOneAt_of_slot_class` asks for the vanishing of the slot class on
all of `H⁰_δ`, which needs in addition that it kills the cocycles of positive bar length
(`LengthComplex.cocycles_eq_bot_of_slot` when there are none). This is not proved, and not
claimed in X.

The differential of a `FirstPage` is a field. The statements here use its bidegree only,
not the formula for the faces.
-/

open DirectSum TensorProduct

namespace ExoticS4.PageTrace

/-- A complex graded by bar length and total degree: the differential removes one bar
letter and raises the total degree `δ` by one. -/
structure LengthComplex (k : Type) [CommRing k] where
  /-- The chains of bar length `n` and total degree `δ`. -/
  X : ℕ → ℤ → Type
  [acg : ∀ n δ, AddCommGroup (X n δ)]
  [mod : ∀ n δ, Module k (X n δ)]
  /-- The differential. -/
  d : ∀ (n : ℕ) {δ δ' : ℤ}, δ + 1 = δ' → X (n + 1) δ →ₗ[k] X n δ'
  d_d : ∀ (n : ℕ) {δ δ' δ'' : ℤ} (h : δ + 1 = δ') (h' : δ' + 1 = δ'') (x : X (n + 2) δ),
    d n h' (d (n + 1) h x) = 0

attribute [instance] LengthComplex.acg LengthComplex.mod

namespace LengthComplex

variable {k : Type} [CommRing k] (P : LengthComplex k)

/-- The chains of total degree `δ`, of all bar lengths. -/
abbrev C (δ : ℤ) : Type := ⨁ n, P.X n δ

/-- The total differential. It has no component out of bar length zero. -/
noncomputable def dTot {δ δ' : ℤ} (h : δ + 1 = δ') : P.C δ →ₗ[k] P.C δ' :=
  DirectSum.toModule k ℕ (P.C δ') fun n =>
    match n with
    | 0 => 0
    | n + 1 => DirectSum.lof k ℕ (fun n => P.X n δ') n ∘ₗ P.d n h

theorem dTot_lof_zero {δ δ' : ℤ} (h : δ + 1 = δ') (x : P.X 0 δ) :
    P.dTot h (DirectSum.lof k ℕ (fun n => P.X n δ) 0 x) = 0 := by
  simp [dTot]

theorem dTot_lof_succ {δ δ' : ℤ} (h : δ + 1 = δ') (n : ℕ) (x : P.X (n + 1) δ) :
    P.dTot h (DirectSum.lof k ℕ (fun n => P.X n δ) (n + 1) x) =
      DirectSum.lof k ℕ (fun n => P.X n δ') n (P.d n h x) := by
  simp [dTot]

theorem dTot_dTot {δ δ' δ'' : ℤ} (h : δ + 1 = δ') (h' : δ' + 1 = δ'') :
    P.dTot h' ∘ₗ P.dTot h = 0 := by
  refine DirectSum.linearMap_ext k fun n => LinearMap.ext fun x => ?_
  rcases n with _ | _ | n
  · simp [dTot_lof_zero]
  · simp [dTot_lof_succ, dTot_lof_zero]
  · simp [dTot_lof_succ, P.d_d]

/-- The cocycles of total degree `δ`. -/
noncomputable def cocycles (δ : ℤ) : Submodule k (P.C δ) :=
  LinearMap.ker (P.dTot (rfl : δ + 1 = δ + 1))

/-- The coboundaries of total degree `δ`. -/
noncomputable def coboundaries (δ : ℤ) : Submodule k (P.C δ) :=
  LinearMap.range (P.dTot (sub_add_cancel δ 1))

/-- The cohomology of total degree `δ`. -/
abbrev H (δ : ℤ) : Type := P.cocycles δ ⧸ (P.coboundaries δ).comap (P.cocycles δ).subtype

/-- The chains of bar length zero. -/
noncomputable def lengthZero (δ : ℤ) : Submodule k (P.C δ) :=
  LinearMap.range (DirectSum.lof k ℕ (fun n => P.X n δ) 0)

/-- The chains without component of bar length zero. -/
noncomputable def positiveLength (δ : ℤ) : Submodule k (P.C δ) :=
  LinearMap.ker (DirectSum.component k ℕ (fun n => P.X n δ) 0)

/-- Chains of bar length zero are cocycles: there is no face. -/
theorem lengthZero_le_cocycles (δ : ℤ) : P.lengthZero δ ≤ P.cocycles δ := by
  rintro _ ⟨x, rfl⟩
  exact P.dTot_lof_zero _ x

theorem disjoint_lengthZero_positiveLength (δ : ℤ) :
    Disjoint (P.lengthZero δ) (P.positiveLength δ) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, rfl⟩ hx
  have : x = 0 := by simpa [positiveLength] using hx
  rw [this, map_zero]

/-- **Bar length zero is a direct summand of the cocycles.** -/
theorem cocycles_eq_sup (δ : ℤ) :
    P.cocycles δ = P.lengthZero δ ⊔ (P.cocycles δ ⊓ P.positiveLength δ) := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (P.lengthZero_le_cocycles δ) inf_le_left)
  set y := DirectSum.lof k ℕ (fun n => P.X n δ) 0
    (DirectSum.component k ℕ (fun n => P.X n δ) 0 x) with hy
  have hy0 : y ∈ P.lengthZero δ := ⟨_, rfl⟩
  have : x = y + (x - y) := by abel
  rw [this]
  refine Submodule.add_mem_sup hy0 ⟨sub_mem hx (P.lengthZero_le_cocycles δ hy0), ?_⟩
  simp [positiveLength, hy]

/-- If there are no chains of total degree `δ - 1`, the cohomology of degree `δ` is the
module of cocycles. -/
noncomputable def HEquivCocycles (δ : ℤ) (h : ∀ n, Subsingleton (P.X n (δ - 1))) :
    P.H δ ≃ₗ[k] P.cocycles δ :=
  Submodule.quotEquivOfEqBot _ (by
    have : P.coboundaries δ = ⊥ := by
      rw [coboundaries, LinearMap.range_eq_bot]
      exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
    rw [this, Submodule.comap_bot, Submodule.ker_subtype])

/-- Bar length zero is all of the cocycles exactly when no cocycle has positive bar
length. -/
theorem lengthZero_eq_cocycles_iff (δ : ℤ) :
    P.lengthZero δ = P.cocycles δ ↔ P.cocycles δ ⊓ P.positiveLength δ = ⊥ := by
  constructor
  · intro h
    rw [← h]
    exact (P.disjoint_lengthZero_positiveLength δ).eq_bot
  · intro h
    have := P.cocycles_eq_sup δ
    rw [h, sup_bot_eq] at this
    exact this.symm

/-- An endomorphism that is injective on the cocycles and zero on bar length zero forces
bar length zero to vanish. It gives nothing on the cocycles of positive bar length. -/
theorem lengthZero_eq_bot_of_slot (δ : ℤ) (τ : P.C δ →ₗ[k] P.C δ)
    (hinj : ∀ x ∈ P.cocycles δ, τ x = 0 → x = 0) (hzero : ∀ x ∈ P.lengthZero δ, τ x = 0) :
    P.lengthZero δ = ⊥ :=
  eq_bot_iff.mpr fun x hx =>
    (Submodule.mem_bot k).mpr (hinj x (P.lengthZero_le_cocycles δ hx) (hzero x hx))

/-- If moreover no cocycle has positive bar length, there is no cocycle at all. -/
theorem cocycles_eq_bot_of_slot (δ : ℤ) (τ : P.C δ →ₗ[k] P.C δ)
    (hinj : ∀ x ∈ P.cocycles δ, τ x = 0 → x = 0) (hzero : ∀ x ∈ P.lengthZero δ, τ x = 0)
    (hpos : P.cocycles δ ⊓ P.positiveLength δ = ⊥) : P.cocycles δ = ⊥ := by
  rw [← (P.lengthZero_eq_cocycles_iff δ).mpr hpos]
  exact P.lengthZero_eq_bot_of_slot δ τ hinj hzero

end LengthComplex

/-! ### Chains over simples -/

section Reindex

variable {k : Type} [CommRing k]

/-- A direct sum whose summands away from the image of an injection of index types are zero
is the direct sum over the smaller index type. -/
noncomputable def directSumEquivOfInjective {I J : Type} [DecidableEq I] [DecidableEq J]
    (M : I → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)]
    (e : J → I) (he : Function.Injective e) (h : ∀ i, i ∉ Set.range e → Subsingleton (M i)) :
    (⨁ j, M (e j)) ≃ₗ[k] ⨁ i, M i :=
  LinearEquiv.ofBijective
    (DirectSum.toModule k J (⨁ i, M i) fun j => DirectSum.lof k I M (e j)) (by
      constructor
      · refine Function.LeftInverse.injective
          (g := fun x : ⨁ i, M i => (DFinsupp.comapDomain e he x : ⨁ j, M (e j))) ?_
        intro y
        induction y using DirectSum.induction_on with
        | zero => simp
        | of j x =>
          rw [← DirectSum.lof_eq_of k, DirectSum.toModule_lof, DirectSum.lof_eq_of]
          exact DFinsupp.comapDomain_single e he j x
        | add x y hx hy =>
          simp only [map_add] at hx hy ⊢
          exact (DFinsupp.comapDomain_add e he _ _).trans (congrArg₂ (· + ·) hx hy)
      · intro y
        induction y using DirectSum.induction_on with
        | zero => exact ⟨0, map_zero _⟩
        | of i x =>
          by_cases hi : i ∈ Set.range e
          · obtain ⟨j, rfl⟩ := hi
            exact ⟨DirectSum.lof k J (fun j => M (e j)) j x, by
              rw [DirectSum.toModule_lof, DirectSum.lof_eq_of]⟩
          · have := h i hi
            exact ⟨0, by rw [map_zero, Subsingleton.elim x 0, map_zero]⟩
        | add x y hx hy =>
          obtain ⟨a, rfl⟩ := hx
          obtain ⟨b, rfl⟩ := hy
          exact ⟨a + b, map_add _ _ _⟩)

theorem piTensorProduct_subsingleton {I : Type} (s : I → Type)
    [∀ i, AddCommGroup (s i)] [∀ i, Module k (s i)] (i : I) [Subsingleton (s i)] :
    Subsingleton (⨂[k] i, s i) := by
  classical
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : ⨂[k] i, s i, z = 0 := by
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [(PiTensorProduct.tprod k).map_coord_zero i (Subsingleton.elim _ _), smul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [key x, key y]

theorem tensorProduct_subsingleton_left (M N : Type) [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [Subsingleton M] : Subsingleton (M ⊗[k] N) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : M ⊗[k] N, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul m n => rw [Subsingleton.elim m 0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [key x, key y]

theorem tensorProduct_subsingleton_right (M N : Type) [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [Subsingleton N] : Subsingleton (M ⊗[k] N) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : M ⊗[k] N, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul m n => rw [Subsingleton.elim n 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [key x, key y]

end Reindex

/-- The graded Hom spaces between a set `ι` of simple objects that enter the first page of
the trace `∫^w hom(w, Φ w)`.

* `E μ ν d` is the part of total degree `δ = d` of the reduced morphisms `L_μ → L_ν`.
* `B μ ν d` is the part of total degree `δ = d` of `Hom(L_μ, Φ L_ν)`.
* `E_pos`: reduced morphisms between simples have `δ ≥ 1` (Proposition X:7.2(2),
  X 3947–3953: the part of `δ = 0` is spanned by the identities).
* `B_nonneg`: `Hom(L_μ, Φ L_ν)` is in `δ ≥ 0` (Proposition X:7.3, X 4202–4205: `Φ L_ν` is in
  the heart). -/
structure FirstPageData (k : Type) [CommRing k] (ι : Type) where
  /-- Reduced morphisms between simples, by total degree. -/
  E : ι → ι → ℤ → Type
  /-- The coefficient bimodule, by total degree. -/
  B : ι → ι → ℤ → Type
  [acgE : ∀ μ ν d, AddCommGroup (E μ ν d)]
  [modE : ∀ μ ν d, Module k (E μ ν d)]
  [acgB : ∀ μ ν d, AddCommGroup (B μ ν d)]
  [modB : ∀ μ ν d, Module k (B μ ν d)]
  E_pos : ∀ (μ ν : ι) (d : ℤ), d ≤ 0 → Subsingleton (E μ ν d)
  B_nonneg : ∀ (μ ν : ι) (d : ℤ), d < 0 → Subsingleton (B μ ν d)

attribute [instance] FirstPageData.acgE FirstPageData.modE FirstPageData.acgB
  FirstPageData.modB

/-- The index of a summand of the chains of bar length `n`: the simples
`μ_0, …, μ_n`, the degrees of the bar letters `f_i : L_{μ_{i-1}} → L_{μ_i}` and the degree of
the coefficient `m : L_{μ_n} → Φ L_{μ_0}`. -/
@[ext]
structure ChainIndex (ι : Type) (n : ℕ) where
  /-- The simples. -/
  obj : Fin (n + 1) → ι
  /-- The degrees of the bar letters. -/
  deg : Fin n → ℤ
  /-- The degree of the coefficient. -/
  coeff : ℤ

namespace ChainIndex

variable {ι : Type} {n : ℕ}

/-- The total degree of a chain `(f₁, …, f_n; m)`: a bar letter of degree `d` counts `d - 1`. -/
def delta (I : ChainIndex ι n) : ℤ := ∑ i, (I.deg i - 1) + I.coeff

/-- The index of the chains whose bar letters have degree one and whose coefficient has
degree zero. -/
def unit (μ : Fin (n + 1) → ι) : ChainIndex ι n := ⟨μ, fun _ => 1, 0⟩

@[simp] theorem delta_unit (μ : Fin (n + 1) → ι) : (unit μ).delta = 0 := by
  simp [delta, unit]

theorem unit_injective : Function.Injective (unit : (Fin (n + 1) → ι) → ChainIndex ι n) :=
  fun _ _ h => congrArg ChainIndex.obj h

/-- A chain index is positive if every bar letter has degree at least one and the
coefficient has degree at least zero. -/
def Positive (I : ChainIndex ι n) : Prop := (∀ i, 1 ≤ I.deg i) ∧ 0 ≤ I.coeff

theorem Positive.delta_nonneg {I : ChainIndex ι n} (h : I.Positive) : 0 ≤ I.delta :=
  add_nonneg (Finset.sum_nonneg fun i _ => by linarith [h.1 i]) h.2

/-- A positive index of total degree zero is a unit index. -/
theorem Positive.eq_unit {I : ChainIndex ι n} (h : I.Positive) (h0 : I.delta = 0) :
    I = unit I.obj := by
  have hs : 0 ≤ ∑ i, (I.deg i - 1) := Finset.sum_nonneg fun i _ => by linarith [h.1 i]
  have hc : I.coeff = 0 := by have := h.2; unfold delta at h0; omega
  have hz : ∑ i, (I.deg i - 1) = 0 := by unfold delta at h0; omega
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by linarith [h.1 i]).mp hz
  ext i
  · rfl
  · have := this i (Finset.mem_univ i)
    simp only [unit]; omega
  · exact hc

end ChainIndex

namespace FirstPageData

variable {k : Type} [CommRing k] {ι : Type} (D : FirstPageData k ι)

/-- The chains `(f₁, …, f_n; m)` with prescribed simples and degrees. -/
abbrev Summand {n : ℕ} (I : ChainIndex ι n) : Type :=
  (⨂[k] i : Fin n, D.E (I.obj i.castSucc) (I.obj i.succ) (I.deg i)) ⊗[k]
    D.B (I.obj (Fin.last n)) (I.obj 0) I.coeff

/-- A summand at an index that is not positive is zero. -/
theorem summand_subsingleton {n : ℕ} {I : ChainIndex ι n} (h : ¬ I.Positive) :
    Subsingleton (D.Summand I) := by
  by_cases h1 : ∀ i, 1 ≤ I.deg i
  · have := D.B_nonneg (I.obj (Fin.last n)) (I.obj 0) I.coeff
      (not_le.mp fun hc => h ⟨h1, hc⟩)
    exact tensorProduct_subsingleton_right _ _
  · simp only [not_forall, not_le] at h1
    obtain ⟨i, hi⟩ := h1
    have := D.E_pos (I.obj i.castSucc) (I.obj i.succ) (I.deg i) (by omega)
    have := piTensorProduct_subsingleton (k := k)
      (fun i : Fin n => D.E (I.obj i.castSucc) (I.obj i.succ) (I.deg i)) i
    exact tensorProduct_subsingleton_left _ _

/-- **The complex is in `δ ≥ 0`.** A summand of negative total degree is zero. -/
theorem summand_subsingleton_of_delta_neg {n : ℕ} {I : ChainIndex ι n} (h : I.delta < 0) :
    Subsingleton (D.Summand I) :=
  D.summand_subsingleton fun hp => absurd hp.delta_nonneg (not_le.mpr h)

/-- A nonzero summand of total degree zero has all its bar letters in degree one and its
coefficient in degree zero. -/
theorem eq_unit_of_nontrivial {n : ℕ} {I : ChainIndex ι n} (h0 : I.delta = 0)
    [Nontrivial (D.Summand I)] : I = ChainIndex.unit I.obj := by
  by_contra hne
  have : ¬ I.Positive := fun hp => hne (hp.eq_unit h0)
  exact not_subsingleton _ (D.summand_subsingleton this)

open scoped Classical in
/-- The chains of bar length `n` and total degree `δ`. -/
abbrev Chains (n : ℕ) (δ : ℤ) : Type :=
  ⨁ I : {I : ChainIndex ι n // I.delta = δ}, D.Summand I.val

theorem chains_subsingleton_of_neg (n : ℕ) {δ : ℤ} (h : δ < 0) :
    Subsingleton (D.Chains n δ) := by
  classical
  have : ∀ I : {I : ChainIndex ι n // I.delta = δ}, Subsingleton (D.Summand I.val) :=
    fun I => D.summand_subsingleton_of_delta_neg (by rw [I.property]; exact h)
  refine ⟨fun x y => DFinsupp.ext fun I => Subsingleton.elim _ _⟩

open scoped Classical in
/-- **The part of `δ = 0`.** The chains of bar length `n` and total degree zero are
`⊕ E¹(μ_0, μ_1) ⊗ … ⊗ E¹(μ_{n-1}, μ_n) ⊗ B⁰(μ_n, μ_0)`. -/
noncomputable def chainsZeroEquiv (n : ℕ) :
    (⨁ μ : Fin (n + 1) → ι,
      (⨂[k] i : Fin n, D.E (μ i.castSucc) (μ i.succ) 1) ⊗[k] D.B (μ (Fin.last n)) (μ 0) 0)
      ≃ₗ[k] D.Chains n 0 :=
  directSumEquivOfInjective (fun I : {I : ChainIndex ι n // I.delta = 0} => D.Summand I.val)
    (fun μ => ⟨ChainIndex.unit μ, ChainIndex.delta_unit μ⟩)
    (fun _ _ h => ChainIndex.unit_injective (congrArg Subtype.val h))
    (fun I hI => D.summand_subsingleton fun hp =>
      hI ⟨I.val.obj, Subtype.ext (hp.eq_unit I.property).symm⟩)

open scoped Classical in
/-- The chains of bar length zero and total degree zero are `⊕_μ Hom^{δ=0}(L_μ, Φ L_μ)`:
formula (1.1) of `blueprint/spikes/X-page-trace-support.md`. -/
noncomputable def chainsZeroZeroEquiv :
    (⨁ μ : Fin 1 → ι, D.B (μ 0) (μ 0) 0) ≃ₗ[k] D.Chains 0 0 :=
  (DFinsupp.mapRange.linearEquiv fun μ : Fin 1 → ι =>
    ((TensorProduct.lid k (D.B (μ 0) (μ 0) 0)).symm ≪≫ₗ
      TensorProduct.congr (PiTensorProduct.isEmptyEquiv (Fin 0)).symm
        (LinearEquiv.refl k _) :
      D.B (μ 0) (μ 0) 0 ≃ₗ[k]
        (⨂[k] i : Fin 0, D.E (μ i.castSucc) (μ i.succ) 1) ⊗[k] D.B (μ (Fin.last 0)) (μ 0) 0))
    ≪≫ₗ D.chainsZeroEquiv 0

open scoped Classical in
/-- The summand of bar length zero as a `TraceClasses`: this is the module to which
`TraceClasses.act_eq_zero` (Theorem C) applies. It is a direct summand of the classes of
`δ = 0` of the first page (`FirstPage.cocycles_zero_eq_sup`), in general a proper one
(`jetPage_positive_cocycle`). -/
noncomputable def lengthZeroClasses
    (act : (⨁ μ, D.B μ μ 0) →ₗ[k] (⨁ μ, D.B μ μ 0)) (states : ι → Set ι)
    (act_mem : ∀ μ, ∀ f ∈ LinearMap.range (DirectSum.lof k ι (fun μ => D.B μ μ 0) μ),
      act f ∈ ⨆ L ∈ states μ, LinearMap.range (DirectSum.lof k ι (fun μ => D.B μ μ 0) L)) :
    TraceClasses k ι where
  M := ⨁ μ, D.B μ μ 0
  «at» μ := LinearMap.range (DirectSum.lof k ι (fun μ => D.B μ μ 0) μ)
  iSup_at := by
    refine eq_top_iff.mpr fun x _ => ?_
    clear ‹x ∈ ⊤›
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of μ x => exact Submodule.mem_iSup_of_mem μ ⟨x, rfl⟩
    | add x y hx hy => exact add_mem hx hy
  act := act
  states := states
  act_mem := act_mem

end FirstPageData

/-- The first page of the trace over the simples: the chains of `FirstPageData.Chains` with
a differential that removes one bar letter and raises the total degree by one. For the
normalized cyclic bar complex the differential is the alternating sum of the faces
`(f₁, …, f_n; m) ↦ (f₂, …, f_n; m ∘ f₁)`, `(…, f_{i+1} ∘ f_i, …; m)` and
`(f₁, …, f_{n-1}; Φ(f_n) ∘ m)`. Only its bidegree is used below, so it is a field. -/
structure FirstPage {k : Type} [CommRing k] {ι : Type} (D : FirstPageData k ι) where
  /-- The differential. -/
  d : ∀ (n : ℕ) {δ δ' : ℤ}, δ + 1 = δ' → D.Chains (n + 1) δ →ₗ[k] D.Chains n δ'
  d_d : ∀ (n : ℕ) {δ δ' δ'' : ℤ} (h : δ + 1 = δ') (h' : δ' + 1 = δ'')
    (x : D.Chains (n + 2) δ), d n h' (d (n + 1) h x) = 0

namespace FirstPage

variable {k : Type} [CommRing k] {ι : Type} {D : FirstPageData k ι} (P : FirstPage D)

/-- The first page as a complex graded by bar length and total degree. -/
@[reducible] def complex : LengthComplex k where
  X := D.Chains
  d := P.d
  d_d := P.d_d

/-- **The first page is in `δ ≥ 0`.** -/
theorem chains_subsingleton_of_neg {δ : ℤ} (h : δ < 0) : Subsingleton (P.complex.C δ) := by
  have : ∀ n, Subsingleton (P.complex.X n δ) := fun n => D.chains_subsingleton_of_neg n h
  exact ⟨fun x y => DFinsupp.ext fun n => Subsingleton.elim _ _⟩

/-- **`H⁰_δ` of the first page is the kernel of the differential on the chains of `δ = 0`**,
of all bar lengths: there is nothing in `δ = -1`. -/
noncomputable def HZeroEquivCocycles : P.complex.H 0 ≃ₗ[k] P.complex.cocycles 0 :=
  P.complex.HEquivCocycles 0 fun n => D.chains_subsingleton_of_neg n (by norm_num)

/-- **Bar length zero is a direct summand of the cocycles of `δ = 0`**, with complement the
cocycles of positive bar length. -/
theorem cocycles_zero_eq_sup :
    P.complex.cocycles 0 =
      P.complex.lengthZero 0 ⊔ (P.complex.cocycles 0 ⊓ P.complex.positiveLength 0) :=
  P.complex.cocycles_eq_sup 0

theorem disjoint_lengthZero_positiveLength :
    Disjoint (P.complex.lengthZero 0) (P.complex.positiveLength 0) :=
  P.complex.disjoint_lengthZero_positiveLength 0

/-- **A cocycle of positive bar length.** A chain of bar length one and total degree zero
whose two faces cancel is a class of `δ = 0` that is not in bar length zero. For `Φ = 1` and
`θ` an endomorphism of a simple of bidegree `(-1, 2)` (Lemma X:7.4, X 4399) the chain
`(θ; 1)` has faces `θ - θ = 0`: these are the jets of X 5903. -/
theorem lof_one_mem_cocycles_inf_positiveLength (x : D.Chains 1 0)
    (hx : P.d 0 (rfl : (0 : ℤ) + 1 = 0 + 1) x = 0) :
    DirectSum.lof k ℕ (fun n => D.Chains n 0) 1 x ∈
      P.complex.cocycles 0 ⊓ P.complex.positiveLength 0 := by
  refine ⟨?_, ?_⟩
  · change P.complex.dTot rfl (DirectSum.lof k ℕ (fun n => P.complex.X n 0) (0 + 1) x) = 0
    rw [P.complex.dTot_lof_succ]
    change DirectSum.lof k ℕ (fun n => D.Chains n (0 + 1)) 0 (P.d 0 rfl x) = 0
    rw [hx, map_zero]
  · change DirectSum.component k ℕ (fun n => D.Chains n 0) 0
      (DirectSum.lof k ℕ (fun n => D.Chains n 0) 1 x) = 0
    rw [DirectSum.component.of]
    simp

theorem lof_one_notMem_lengthZero (x : D.Chains 1 0) (hx0 : x ≠ 0) :
    DirectSum.lof k ℕ (fun n => D.Chains n 0) 1 x ∉ P.complex.lengthZero 0 := by
  intro h
  have h1 : DirectSum.lof k ℕ (fun n => D.Chains n 0) 1 x ∈ P.complex.positiveLength 0 := by
    change DirectSum.component k ℕ (fun n => D.Chains n 0) 0
      (DirectSum.lof k ℕ (fun n => D.Chains n 0) 1 x) = 0
    rw [DirectSum.component.of]
    simp
  have h2 := (Submodule.disjoint_def.mp P.disjoint_lengthZero_positiveLength) _ h h1
  exact hx0 (DirectSum.of_injective (β := fun n => D.Chains n 0) 1
    (h2.trans (map_zero (DirectSum.of (fun n => D.Chains n 0) 1)).symm))

end FirstPage

/-! ### The jets: a class of `δ = 0` of bar length one -/

/-- A pure tensor of elements of submodules of the ground ring is not zero if the product of
its entries is not zero. -/
theorem tprod_tmul_ne_zero {k : Type} [CommRing k] {n : ℕ} (S : Fin n → Submodule k k)
    (T : Submodule k k) (x : ∀ i, S i) (y : T) (h : (∏ i, (x i : k)) * (y : k) ≠ 0) :
    (PiTensorProduct.tprod k x) ⊗ₜ[k] y ≠ (0 : (⨂[k] i, S i) ⊗[k] T) := by
  intro h0
  have := congrArg (LinearMap.mul' k k ∘ₗ TensorProduct.map
      (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap
        fun i => (S i).subtype)) T.subtype) h0
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, PiTensorProduct.lift.tprod, map_zero] at this
  exact h (by simpa using this)

/-- The Hom spaces of one simple with an endomorphism `θ` of `δ = 1` and `θ² = 0`:
`E = k θ` in degree one. The coefficient bimodule is `Hom(L, L) = k ⊕ k θ` (`Φ = 1`). -/
def jetData (k : Type) [CommRing k] : FirstPageData k Unit where
  E _ _ d := (⨅ _ : d ≠ 1, ⊥ : Submodule k k)
  B _ _ d := (⨅ _ : d ≠ 0 ∧ d ≠ 1, ⊥ : Submodule k k)
  E_pos _ _ d hd := ⟨fun x y => Subtype.ext (by
    have hx := x.property; have hy := y.property
    simp only [Submodule.mem_iInf, Submodule.mem_bot] at hx hy
    rw [hx (by omega), hy (by omega)])⟩
  B_nonneg _ _ d hd := ⟨fun x y => Subtype.ext (by
    have hx := x.property; have hy := y.property
    simp only [Submodule.mem_iInf, Submodule.mem_bot] at hx hy
    rw [hx (by omega), hy (by omega)])⟩

/-- The first page of the jets with zero differential. On the chain `(θ; 1)` of bar length
one this is the differential of the cyclic bar complex: the two faces are `θ` and `θ`. -/
def jetPage (k : Type) [CommRing k] : FirstPage (jetData k) where
  d _ _ _ _ := 0
  d_d _ _ _ _ _ _ _ := rfl

/-- **Bar length zero is not all of `H⁰_δ`.** On the first page of the jets there is a
cocycle of total degree zero and positive bar length. -/
theorem jetPage_positive_cocycle (k : Type) [CommRing k] [Nontrivial k] :
    (jetPage k).complex.cocycles 0 ⊓ (jetPage k).complex.positiveLength 0 ≠ ⊥ := by
  classical
  let I : {I : ChainIndex Unit 1 // I.delta = 0} := ⟨ChainIndex.unit fun _ => (), by simp⟩
  have hs : ∃ s : (jetData k).Summand I.val, s ≠ 0 :=
    ⟨_, tprod_tmul_ne_zero (n := 1) (fun _ => ⨅ _ : (1 : ℤ) ≠ 1, ⊥)
      (⨅ _ : (0 : ℤ) ≠ 0 ∧ (0 : ℤ) ≠ 1, ⊥) (fun _ => ⟨1, by simp⟩) ⟨1, by simp⟩ (by simp)⟩
  obtain ⟨s, hs⟩ := hs
  let x : (jetData k).Chains 1 0 := DirectSum.lof k _ (fun I => (jetData k).Summand I.val) I s
  have hx : x ≠ 0 := fun h => hs (DirectSum.of_injective I (h.trans (map_zero _).symm))
  intro hbot
  have hmem := (jetPage k).lof_one_mem_cocycles_inf_positiveLength x rfl
  rw [hbot, Submodule.mem_bot] at hmem
  exact (jetPage k).lof_one_notMem_lengthZero x hx (hmem ▸ zero_mem _)

end ExoticS4.PageTrace
