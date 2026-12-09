/-
Closed-surface product formula for intrinsic Lee evaluation, Euler characteristic
of the torus, connected component decomposition of `Filling.torusPairs`, and
exact Lee skein lasagna evaluation of parallel framed torus pairs on arbitrary
closed oriented smooth four-manifolds and on `S⁴` (X l.75–80, 269–280;
Ren–Willis Proposition 2.8, equation (12), HTML l.428–438; MWW Definition 5.3).
-/
module

public import ExoticS4.Lib.Movie.LeeLasagnaSphere
import Mathlib.Algebra.Category.ModuleCat.Basic
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Manifold
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Torus
import TauCeti.Geometry.Manifold.Instances.Torus

/-!
# Exact Lee evaluation of parallel framed torus pairs

For any compact oriented smooth four-manifold `(W, o)` and any zero-input
lasagna filling `F` with labels in the Lee label spaces, the intrinsic
closed-manifold Lee evaluation `evaluateClosed F` factors over the connected
components of `F.surface.carrier`:

  `evaluateClosed F = ∏ s : ClosedSheet F, (2 ^ e(s) + (-2) ^ e(s))`

where `e(s) = (-χ(s)) / 2` is the Ren–Willis equation (12) exponent of component
`s` (`evaluateClosed_noInputs`). Consequently:

* Every closed component of odd exponent (in particular, any `2`-sphere
  component, where `χ(S²) = 2` and `e = -1`) annihilates `evaluateClosed F`
  (`evaluateClosed_noInputs_eq_zero_of_odd_exponent`,
  `evaluateClosed_noInputs_eq_zero_of_sphere2`).
* Every closed component of Euler characteristic `0` (in particular, any
  `2`-torus component, where `χ(T²) = 0` and `e = 0`) contributes a factor of
  `2` (`evaluateClosed_noInputs_of_euler_zero`).
* Disjoint unions of zero-input fillings multiply under `evaluateClosed`
  (`evaluateClosed_noInputs_of_sumHomeomorph`).

For the parallel framed torus-pair filling `Filling.torusPairs` of `j`
oppositely oriented pairs (`2j` copies of `T² = Circle × Circle`), we construct
an explicit homeomorphism from `Fin (2 * j) × (Circle × Circle)` onto the
surface carrier (`torusPairsCarrierHomeomorph`), identify the sheet set with
`Fin (2 * j)` (`torusPairsSheetEquiv`), prove `closedSheetEuler = 0` on every
sheet (`closedSheetEuler_torusPairs`), and compute:

* `evaluateClosed (Filling.torusPairs ... j) = 4 ^ j` (`evaluateClosed_torusPairs`),
* `leeLasagnaClosedEval X o (leeLasagnaTheory.torusPairs X o cap j) = 4 ^ j`
  (`leeLasagnaClosedEval_torusPairs`),
* `leeLasagnaTheory.torusPairs X o cap j ≠ 0` (`leeLasagna_torusPairs_ne_zero`),
* `Function.Injective (leeLasagnaTheory.torusPairs X o cap)`
  (`leeLasagna_torusPairs_injective`),
* on `standardS4`, `leeLasagnaTheory.torusPairs standardS4 o cap j = 4 ^ j • [∅]`
  (`leeLasagna_sphere_torusPairs_eq_smul`).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Metric Set Function Topology
open scoped BigOperators ContinuousMap Manifold ContDiff Topology

section ZeroInputProductFormula

variable {H : FramedLink → Type}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

omit [T2Space W] [CompactSpace W] in
/-- For a zero-input filling, the Ren–Willis equation (12) exponent numerator on
each closed component `s` is `-χ(s)` (Ren–Willis equation (12), HTML l.433–438). -/
theorem closedExponentNumerator_noInputs (F : Filling H W o c) (hn : F.n = 0)
    (s : ClosedSheet F) :
    closedExponentNumerator F s = -closedSheetEuler F s := by
  have : IsEmpty (Fin F.n) := hn ▸ inferInstanceAs (IsEmpty (Fin 0))
  have : IsEmpty {z : ClosedInputCircle F // closedInputSheet F z.1 z.2 = s} :=
    ⟨fun z => IsEmpty.elim ‹IsEmpty (Fin F.n)› z.val.1⟩
  simp [closedExponentNumerator, Nat.card_of_isEmpty]

omit [T2Space W] [CompactSpace W] in
/-- For a zero-input filling, the Ren–Willis equation (12) exponent on each
closed component `s` is `(-χ(s)) / 2` (Ren–Willis equation (12), HTML l.433–438). -/
theorem closedExponent_noInputs (F : Filling H W o c) (hn : F.n = 0)
    (s : ClosedSheet F) :
    closedExponent F s = (-closedSheetEuler F s) / 2 := by
  rw [closedExponent, closedExponentNumerator_noInputs F hn s]

/-- Per-sheet closed-surface factor for an even Ren–Willis exponent `k`:
`2 ^ k + (-2) ^ k = 2 ^ (k + 1)` (Ren–Willis equation (12), HTML l.433–438). -/
theorem two_zpow_add_neg_two_zpow_of_even {k : ℤ} (hk : Even k) :
    (2 : ℚ) ^ k + (-2 : ℚ) ^ k = (2 : ℚ) ^ (k + 1) := by
  have hneg : (-2 : ℚ) ^ k = (2 : ℚ) ^ k := by
    rw [show (-2 : ℚ) = (-1 : ℚ) * 2 by norm_num, mul_zpow, hk.neg_one_zpow, one_mul]
  rw [hneg, zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

/-- Per-sheet closed-surface factor for an odd Ren–Willis exponent `k`:
`2 ^ k + (-2) ^ k = 0` (Ren–Willis equation (12), HTML l.433–438). -/
theorem two_zpow_add_neg_two_zpow_of_odd {k : ℤ} (hk : Odd k) :
    (2 : ℚ) ^ k + (-2 : ℚ) ^ k = 0 := by
  have hneg : (-2 : ℚ) ^ k = -((2 : ℚ) ^ k) := by
    rw [show (-2 : ℚ) = (-1 : ℚ) * 2 by norm_num, mul_zpow, hk.neg_one_zpow, neg_one_mul]
  rw [hneg, add_neg_cancel]

attribute [local instance] finite_closedSheet

open Classical in
/-- **Product formula for zero-input closed fillings:** when `F` has no input
balls, `evaluateClosed F` is the product over all closed components `s` of the
two-orientation sum `2 ^ e(s) + (-2) ^ e(s)` (Ren–Willis Proposition 2.8,
equations (11)–(12), HTML l.428–438). -/
theorem evaluateClosed_noInputs (F : Filling Label W o c) (hn : F.n = 0) :
    letI := Fintype.ofFinite (ClosedSheet F)
    evaluateClosed F =
      ∏ s : ClosedSheet F,
        ((2 : ℚ) ^ closedExponent F s + (-2 : ℚ) ^ closedExponent F s) := by
  let := Fintype.ofFinite (ClosedSheet F)
  have : IsEmpty (Fin F.n) := hn ▸ inferInstanceAs (IsEmpty (Fin 0))
  change closedOperation F F.label = _
  rw [closedOperation_apply F]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, closedWeight]
  let f : ClosedSheet F → Bool → ℚ := fun s b =>
    (if b then (-2 : ℚ) else 2) ^ closedExponent F s
  have hprod :
      (∏ s : ClosedSheet F, ∑ b : Bool, f s b) =
        ∑ v : ClosedSheet F → Bool, ∏ s : ClosedSheet F, f s (v s) :=
    Fintype.prod_sum f
  rw [← hprod]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp [f, add_comm]

/-- A zero-input filling containing a component of odd Ren–Willis exponent
evaluates to `0` (Ren–Willis equation (12), HTML l.433–438). -/
theorem evaluateClosed_noInputs_eq_zero_of_odd_exponent (F : Filling Label W o c)
    (hn : F.n = 0) (h : ∃ s : ClosedSheet F, Odd (closedExponent F s)) :
    evaluateClosed F = 0 := by
  classical
  let := Fintype.ofFinite (ClosedSheet F)
  obtain ⟨s, hs⟩ := h
  rw [evaluateClosed_noInputs F hn]
  exact Finset.prod_eq_zero (Finset.mem_univ s) (two_zpow_add_neg_two_zpow_of_odd hs)

/-- A zero-input filling containing a component of Euler characteristic `2`
(for example, an embedded `2`-sphere) evaluates to `0` (Ren–Willis equation (12),
HTML l.433–438). -/
theorem evaluateClosed_noInputs_eq_zero_of_euler_two (F : Filling Label W o c)
    (hn : F.n = 0) (h : ∃ s : ClosedSheet F, closedSheetEuler F s = 2) :
    evaluateClosed F = 0 := by
  obtain ⟨s, hs⟩ := h
  refine evaluateClosed_noInputs_eq_zero_of_odd_exponent F hn ⟨s, ?_⟩
  rw [closedExponent_noInputs F hn s, hs]
  exact ⟨-1, by norm_num⟩

/-- **Zero-Euler closed-surface evaluation:** if `F` has no input balls and
every component of `F.surface.carrier` has Euler characteristic `0` (for
example, a disjoint union of `2`-tori), then `evaluateClosed F = 2 ^ #sheets`
(Ren–Willis equation (12), HTML l.433–438; X l.75–80). -/
theorem evaluateClosed_noInputs_of_euler_zero (F : Filling Label W o c)
    (hn : F.n = 0) (hχ : ∀ s : ClosedSheet F, closedSheetEuler F s = 0) :
    evaluateClosed F = (2 : ℚ) ^ Nat.card (ClosedSheet F) := by
  classical
  let := Fintype.ofFinite (ClosedSheet F)
  rw [evaluateClosed_noInputs F hn]
  have hterm (s : ClosedSheet F) :
      (2 : ℚ) ^ closedExponent F s + (-2 : ℚ) ^ closedExponent F s = 2 := by
    rw [closedExponent_noInputs F hn s, hχ s]
    norm_num
  simp_rw [hterm]
  rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card]

open Classical in
/-- Exact evaluation of a zero-input filling whose closed components all have
Euler characteristic `2` or `0` (disjoint unions of `2`-spheres and `2`-tori):
any `2`-sphere kills the evaluation, while `n` tori with no `2`-spheres evaluate
to `2 ^ n` (Ren–Willis equation (12), HTML l.433–438). -/
theorem evaluateClosed_noInputs_of_euler_two_or_zero (F : Filling Label W o c)
    (hn : F.n = 0)
    (hχ : ∀ s : ClosedSheet F, closedSheetEuler F s = 2 ∨ closedSheetEuler F s = 0) :
    evaluateClosed F =
      if ∃ s : ClosedSheet F, closedSheetEuler F s = 2 then 0
      else (2 : ℚ) ^ Nat.card (ClosedSheet F) := by
  by_cases h2 : ∃ s : ClosedSheet F, closedSheetEuler F s = 2
  · rw [ite_eq_left h2]
    exact evaluateClosed_noInputs_eq_zero_of_euler_two F hn h2
  · rw [ite_eq_right h2]
    refine evaluateClosed_noInputs_of_euler_zero F hn fun s => ?_
    rcases hχ s with hs | hs
    · exact (h2 ⟨s, hs⟩).elim
    · exact hs

/-- Connected components of a topological disjoint union `A ⊕ B` correspond
canonically to `ConnectedComponents A ⊕ ConnectedComponents B`. -/
private def connectedComponentsSumEquiv (A B : Type) [TopologicalSpace A] [TopologicalSpace B] :
    ConnectedComponents (A ⊕ B) ≃ ConnectedComponents A ⊕ ConnectedComponents B where
  toFun := by
    let g : A ⊕ B → ConnectedComponents A ⊕ ConnectedComponents B :=
      Sum.map ConnectedComponents.mk ConnectedComponents.mk
    have hg : Continuous g :=
      Continuous.sumMap ConnectedComponents.continuous_coe ConnectedComponents.continuous_coe
    exact hg.connectedComponentsLift
  invFun s :=
    match s with
    | Sum.inl a => continuous_inl.connectedComponentsMap a
    | Sum.inr b => continuous_inr.connectedComponentsMap b
  left_inv s := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
    cases x <;> rfl
  right_inv s := by
    cases s with
    | inl a =>
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      rfl
    | inr b =>
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
      rfl

/-- **Disjoint-union multiplicativity for zero-input fillings:** if the carrier
of a zero-input filling `F` is homeomorphic to the topological disjoint union of
the carriers of two zero-input fillings `F₁` and `F₂`, then
`evaluateClosed F = evaluateClosed F₁ * evaluateClosed F₂`
(Ren–Willis Proposition 2.8, equation (12), HTML l.428–438). -/
theorem evaluateClosed_noInputs_of_sumHomeomorph
    {W₁ W₂ : Type}
    [TopologicalSpace W₁] [T2Space W₁] [CompactSpace W₁]
    [ChartedSpace E4 W₁] [IsManifold (𝓡 4) ∞ W₁]
    {o₁ : TauCeti.Manifold.Orientation (𝓡 4) W₁ (Fin 4)} {c₁ : SurfaceData W₁}
    [TopologicalSpace W₂] [T2Space W₂] [CompactSpace W₂]
    [ChartedSpace E4 W₂] [IsManifold (𝓡 4) ∞ W₂]
    {o₂ : TauCeti.Manifold.Orientation (𝓡 4) W₂ (Fin 4)} {c₂ : SurfaceData W₂}
    {F : Filling Label W o c} {F₁ : Filling Label W₁ o₁ c₁} {F₂ : Filling Label W₂ o₂ c₂}
    (hn : F.n = 0) (hn₁ : F₁.n = 0) (hn₂ : F₂.n = 0)
    (d : F.surface.carrier ≃ₜ F₁.surface.carrier ⊕ F₂.surface.carrier) :
    evaluateClosed F = evaluateClosed F₁ * evaluateClosed F₂ := by
  classical
  let := Fintype.ofFinite (ClosedSheet F)
  let := Fintype.ofFinite (ClosedSheet F₁)
  let := Fintype.ofFinite (ClosedSheet F₂)
  let eqSum : ClosedSheet F ≃ ClosedSheet F₁ ⊕ ClosedSheet F₂ :=
    { toFun := fun s => connectedComponentsSumEquiv _ _ (d.continuous.connectedComponentsMap s)
      invFun := fun t =>
        d.symm.continuous.connectedComponentsMap ((connectedComponentsSumEquiv _ _).symm t)
      left_inv := fun s => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
        change d.symm.continuous.connectedComponentsMap
          ((connectedComponentsSumEquiv _ _).symm
            (connectedComponentsSumEquiv _ _ (ConnectedComponents.mk (d x)))) = _
        rw [(connectedComponentsSumEquiv _ _).symm_apply_apply]
        exact congrArg ConnectedComponents.mk (d.symm_apply_apply x)
      right_inv := fun t => by
        cases t with
        | inl a =>
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
          change connectedComponentsSumEquiv _ _
            (ConnectedComponents.mk (d (d.symm (Sum.inl x)))) = Sum.inl (.mk x)
          rw [d.apply_symm_apply]
          rfl
        | inr b =>
          obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
          change connectedComponentsSumEquiv _ _
            (ConnectedComponents.mk (d (d.symm (Sum.inr y)))) = Sum.inr (.mk y)
          rw [d.apply_symm_apply]
          rfl }
  have hcomp_inl (a : ClosedSheet F₁) :
      {x : F.surface.carrier // ConnectedComponents.mk x = eqSum.symm (Sum.inl a)} ≃ₜ
        {y : F₁.surface.carrier // ConnectedComponents.mk y = a} := by
    let invF : {y : F₁.surface.carrier // ConnectedComponents.mk y = a} →
        {x : F.surface.carrier // ConnectedComponents.mk x = eqSum.symm (Sum.inl a)} := fun y =>
      ⟨d.symm (Sum.inl y.val), by
        apply eqSum.injective
        rw [eqSum.apply_symm_apply]
        change connectedComponentsSumEquiv _ _
          (ConnectedComponents.mk (d (d.symm (Sum.inl y.val)))) = Sum.inl a
        rw [d.apply_symm_apply]
        exact congrArg Sum.inl y.property⟩
    have hinj : Function.Injective invF := fun y₁ y₂ h =>
      Subtype.ext (Sum.inl.inj (d.symm.injective (congrArg Subtype.val h)))
    have hsurj : Function.Surjective invF := fun x => by
      have hx : eqSum (ConnectedComponents.mk x.val) = Sum.inl a := by
        rw [x.property, eqSum.apply_symm_apply]
      cases hdx : d x.val with
      | inl y =>
        have hya : ConnectedComponents.mk y = a := by
          have : eqSum (ConnectedComponents.mk x.val) = Sum.inl (ConnectedComponents.mk y) := by
            change connectedComponentsSumEquiv _ _ (ConnectedComponents.mk (d x.val)) = _
            rw [hdx]
            rfl
          exact Sum.inl.inj (this.symm.trans hx)
        refine ⟨⟨y, hya⟩, Subtype.ext ?_⟩
        change d.symm (Sum.inl y) = x.val
        rw [← hdx, d.symm_apply_apply]
      | inr z =>
        exfalso
        have : eqSum (ConnectedComponents.mk x.val) = Sum.inr (ConnectedComponents.mk z) := by
          change connectedComponentsSumEquiv _ _ (ConnectedComponents.mk (d x.val)) = _
          rw [hdx]
          rfl
        exact Sum.inr_ne_inl (this.symm.trans hx)
    have hcont_inv : Continuous invF :=
      (d.symm.continuous.comp (continuous_inl.comp continuous_subtypeVal)).subtype_mk _
    have hcomp1 : CompactSpace {y : F₁.surface.carrier // ConnectedComponents.mk y = a} := by
      let := locallyConnected_closedCarrier F₁
      let := compactSpace_closedCarrier F₁
      exact isCompact_iff_compactSpace.mp
        ((isClopen_discrete {a}).1.preimage ConnectedComponents.continuous_coe).isCompact
    exact (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective invF ⟨hinj, hsurj⟩) hcont_inv).symm
  have hcomp_inr (b : ClosedSheet F₂) :
      {x : F.surface.carrier // ConnectedComponents.mk x = eqSum.symm (Sum.inr b)} ≃ₜ
        {z : F₂.surface.carrier // ConnectedComponents.mk z = b} := by
    let invF : {z : F₂.surface.carrier // ConnectedComponents.mk z = b} →
        {x : F.surface.carrier // ConnectedComponents.mk x = eqSum.symm (Sum.inr b)} := fun z =>
      ⟨d.symm (Sum.inr z.val), by
        apply eqSum.injective
        rw [eqSum.apply_symm_apply]
        change connectedComponentsSumEquiv _ _
          (ConnectedComponents.mk (d (d.symm (Sum.inr z.val)))) = Sum.inr b
        rw [d.apply_symm_apply]
        exact congrArg Sum.inr z.property⟩
    have hinj : Function.Injective invF := fun z₁ z₂ h =>
      Subtype.ext (Sum.inr.inj (d.symm.injective (congrArg Subtype.val h)))
    have hsurj : Function.Surjective invF := fun x => by
      have hx : eqSum (ConnectedComponents.mk x.val) = Sum.inr b := by
        rw [x.property, eqSum.apply_symm_apply]
      cases hdx : d x.val with
      | inl y =>
        exfalso
        have : eqSum (ConnectedComponents.mk x.val) = Sum.inl (ConnectedComponents.mk y) := by
          change connectedComponentsSumEquiv _ _ (ConnectedComponents.mk (d x.val)) = _
          rw [hdx]
          rfl
        exact Sum.inl_ne_inr (this.symm.trans hx)
      | inr z =>
        have hzb : ConnectedComponents.mk z = b := by
          have : eqSum (ConnectedComponents.mk x.val) = Sum.inr (ConnectedComponents.mk z) := by
            change connectedComponentsSumEquiv _ _ (ConnectedComponents.mk (d x.val)) = _
            rw [hdx]
            rfl
          exact Sum.inr.inj (this.symm.trans hx)
        refine ⟨⟨z, hzb⟩, Subtype.ext ?_⟩
        change d.symm (Sum.inr z) = x.val
        rw [← hdx, d.symm_apply_apply]
    have hcont_inv : Continuous invF :=
      (d.symm.continuous.comp (continuous_inr.comp continuous_subtypeVal)).subtype_mk _
    have hcomp2 : CompactSpace {z : F₂.surface.carrier // ConnectedComponents.mk z = b} := by
      let := locallyConnected_closedCarrier F₂
      let := compactSpace_closedCarrier F₂
      exact isCompact_iff_compactSpace.mp
        ((isClopen_discrete {b}).1.preimage ConnectedComponents.continuous_coe).isCompact
    exact (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective invF ⟨hinj, hsurj⟩) hcont_inv).symm
  have hexp_inl (a : ClosedSheet F₁) :
      closedExponent F (eqSum.symm (Sum.inl a)) = closedExponent F₁ a := by
    rw [closedExponent_noInputs F hn, closedExponent_noInputs F₁ hn₁]
    have he := hcomp_inl a
    simp only [closedSheetEuler, he.toHomotopyEquiv.bettiNumber_eq ℚ 0,
      he.toHomotopyEquiv.bettiNumber_eq ℚ 1, he.toHomotopyEquiv.bettiNumber_eq ℚ 2]
  have hexp_inr (b : ClosedSheet F₂) :
      closedExponent F (eqSum.symm (Sum.inr b)) = closedExponent F₂ b := by
    rw [closedExponent_noInputs F hn, closedExponent_noInputs F₂ hn₂]
    have he := hcomp_inr b
    simp only [closedSheetEuler, he.toHomotopyEquiv.bettiNumber_eq ℚ 0,
      he.toHomotopyEquiv.bettiNumber_eq ℚ 1, he.toHomotopyEquiv.bettiNumber_eq ℚ 2]
  rw [evaluateClosed_noInputs F hn, evaluateClosed_noInputs F₁ hn₁, evaluateClosed_noInputs F₂ hn₂]
  rw [← eqSum.symm.prod_comp, Fintype.prod_sum_type]
  congr 1
  · exact Finset.prod_congr rfl fun a _ => by rw [hexp_inl a]
  · exact Finset.prod_congr rfl fun b _ => by rw [hexp_inr b]

end ZeroInputProductFormula

section TorusAndSphereTopology

/-- The `2`-torus `Circle × Circle` has finite surface type (finite CW type and
vanishing rational Betti numbers above degree `2`). -/
theorem finiteSurfaceType_torus : FiniteSurfaceType (Circle × Circle) where
  finiteCW := inferInstance
  betti_vanish n hn := by
    let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
      TauCeti.torusChartedSpace
    rw [TauCeti.bettiNumber_def]
    exact ModuleCat.finrank_eq_zero_of_isZero
      (TauCeti.isZero_singularHomology_of_lt (M := Circle × Circle)
        (E := EuclideanSpace ℝ (Fin 2)) (ModuleCat.of ℚ ℚ)
        (finrank_euclideanSpace_fin (𝕜 := ℝ)) (by omega))

/-- **Euler characteristic of the `2`-torus:** `χ(Circle × Circle) = 0`. -/
theorem eulerChar_torus : TauCeti.eulerChar (Circle × Circle) = 0 := by
  rw [TauCeti.eulerChar_prod, TauCeti.eulerChar_circle, mul_zero]

/-- Rational Betti-number alternating sum of the `2`-torus `Circle × Circle`:
`b₀ - b₁ + b₂ = 0`. -/
theorem betti_euler_torus :
    (TauCeti.bettiNumber ℚ (Circle × Circle) 0 : ℤ) -
      TauCeti.bettiNumber ℚ (Circle × Circle) 1 +
      TauCeti.bettiNumber ℚ (Circle × Circle) 2 = 0 := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Circle × Circle) :=
    TauCeti.torusChartedSpace
  have he := TauCeti.eulerChar_eq_sum_range_finrank_singularHomology
    (E := EuclideanSpace ℝ (Fin 2)) (Circle × Circle) ℚ
  rw [eulerChar_torus, finrank_euclideanSpace_fin] at he
  simp only [← TauCeti.bettiNumber_def, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, pow_one, neg_one_sq, one_mul, neg_one_mul] at he
  linarith

/-- Any closed sheet homeomorphic to `Circle × Circle` has `closedSheetEuler = 0`. -/
theorem closedSheetEuler_eq_zero_of_homeomorph_torus {H : FramedLink → Type}
    {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    (F : Filling H W o c) (s : ClosedSheet F)
    (e : {x : F.surface.carrier // ConnectedComponents.mk x = s} ≃ₜ Circle × Circle) :
    closedSheetEuler F s = 0 := by
  dsimp only [closedSheetEuler]
  rw [e.toHomotopyEquiv.bettiNumber_eq ℚ 0, e.toHomotopyEquiv.bettiNumber_eq ℚ 1,
    e.toHomotopyEquiv.bettiNumber_eq ℚ 2]
  exact betti_euler_torus

/-- The unit `2`-sphere `S² ⊂ ℝ³` has finite surface type (finite CW type and
vanishing rational Betti numbers above degree `2`). -/
theorem finiteSurfaceType_sphere2 :
    FiniteSurfaceType (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  finiteCW := inferInstance
  betti_vanish n hn := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨by simp⟩
    rw [TauCeti.bettiNumber_def]
    exact ModuleCat.finrank_eq_zero_of_isZero
      (TauCeti.isZero_singularHomology_of_lt
        (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (E := EuclideanSpace ℝ (Fin 2)) (ModuleCat.of ℚ ℚ)
        (finrank_euclideanSpace_fin (𝕜 := ℝ)) (by omega))

/-- **Euler characteristic of the `2`-sphere:** `χ(S²) = 2`. -/
theorem eulerChar_sphere2 :
    TauCeti.eulerChar (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 2 := by
  rw [TauCeti.eulerChar_sphere (n := 2) (by simp)]
  norm_num

/-- Rational Betti-number alternating sum of the `2`-sphere `S²`:
`b₀ - b₁ + b₂ = 2`. -/
theorem betti_euler_sphere2 :
    (TauCeti.bettiNumber ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 : ℤ) -
      TauCeti.bettiNumber ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 1 +
      TauCeti.bettiNumber ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 = 2 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by simp⟩
  have he := TauCeti.eulerChar_eq_sum_range_finrank_singularHomology
    (E := EuclideanSpace ℝ (Fin 2))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℚ
  rw [eulerChar_sphere2, finrank_euclideanSpace_fin] at he
  simp only [← TauCeti.bettiNumber_def, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, pow_zero, pow_one, neg_one_sq, one_mul, neg_one_mul] at he
  linarith

/-- Any closed sheet homeomorphic to `S²` has `closedSheetEuler = 2`. -/
theorem closedSheetEuler_eq_two_of_homeomorph_sphere2 {H : FramedLink → Type}
    {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    (F : Filling H W o c) (s : ClosedSheet F)
    (e : {x : F.surface.carrier // ConnectedComponents.mk x = s} ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    closedSheetEuler F s = 2 := by
  dsimp only [closedSheetEuler]
  rw [e.toHomotopyEquiv.bettiNumber_eq ℚ 0, e.toHomotopyEquiv.bettiNumber_eq ℚ 1,
    e.toHomotopyEquiv.bettiNumber_eq ℚ 2]
  exact betti_euler_sphere2

/-- Any zero-input filling containing a component homeomorphic to `S²` evaluates
to `0` under `evaluateClosed` (Ren–Willis equation (12), HTML l.433–438). -/
theorem evaluateClosed_noInputs_eq_zero_of_sphere2
    {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}
    (F : Filling Label W o c) (hn : F.n = 0)
    (hs : ∃ s : ClosedSheet F,
      Nonempty ({x : F.surface.carrier // ConnectedComponents.mk x = s} ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    evaluateClosed F = 0 := by
  obtain ⟨s, ⟨e⟩⟩ := hs
  exact evaluateClosed_noInputs_eq_zero_of_euler_two F hn
    ⟨s, closedSheetEuler_eq_two_of_homeomorph_sphere2 F s e⟩

end TorusAndSphereTopology

section TorusPairsDecomposition

variable {H : FramedLink → Type}
  {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)} {c : SurfaceData W}

/-- The `k`-th normal-plane basepoint `(k + 1, 0)` of `torusPoints j`
(X l.75–80, 269–272). -/
def torusPointIndex (j : ℕ) (k : Fin (2 * j)) : E2 :=
  !₂[(k.val + 1 : ℝ), 0]

theorem torusPointIndex_mem (j : ℕ) (k : Fin (2 * j)) :
    torusPointIndex j k ∈ torusPoints j := by
  refine ⟨by simp [torusPointIndex], k.val + 1, by omega, by omega, ?_⟩
  simp [torusPointIndex]

theorem torusPointIndex_injective (j : ℕ) : Function.Injective (torusPointIndex j) := by
  intro k₁ k₂ h
  have h0 : (k₁.val + 1 : ℝ) = (k₂.val + 1 : ℝ) := by
    simpa [torusPointIndex] using congrFun (congrArg (⇑) h) 0
  have hnat : k₁.val = k₂.val := by exact_mod_cast add_right_cancel h0
  exact Fin.ext hnat

theorem torusPoints_eq_range (j : ℕ) :
    torusPoints j = Set.range (torusPointIndex j) := by
  ext z
  constructor
  · rintro ⟨h1, m, hm1, hm2, h0⟩
    refine ⟨⟨m - 1, by omega⟩, ?_⟩
    ext i
    fin_cases i
    · have hm : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        exact_mod_cast (show m - 1 + 1 = m by omega)
      simpa [torusPointIndex, h0] using hm
    · simp [torusPointIndex, h1]
  · rintro ⟨k, rfl⟩
    exact torusPointIndex_mem j k

/-- **Explicit homeomorphism of the torus-pairs surface carrier:** the carrier
of `Filling.torusPairs ... j` is homeomorphic to `Fin (2 * j) × (Circle × Circle)`
(X l.75–80, 269–272). -/
def torusPairsCarrierHomeomorph {ι : (Circle × Circle) × E2 → W}
    (hι : Function.Injective ι) (hloc : IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ ι) (j : ℕ) :
    Fin (2 * j) × (Circle × Circle) ≃ₜ
      (Filling.torusPairs H o c hι hloc j).surface.carrier := by
  let g : Fin (2 * j) × (Circle × Circle) →
      (Filling.torusPairs H o c hι hloc j).surface.carrier :=
    fun p => ⟨torusPairsChart ι (p.2, torusPointIndex j p.1),
      ⟨(p.2, torusPointIndex j p.1), ⟨mem_univ _, torusPointIndex_mem j p.1⟩, rfl⟩⟩
  have hcont : Continuous g := by
    have hchart : Continuous (torusPairsChart ι) :=
      (isLocalDiffeomorph_torusPairsChart hloc).contMDiff.continuous
    have hpt : Continuous (torusPointIndex j) := continuous_of_discreteTopology
    have harg : Continuous (fun p : Fin (2 * j) × (Circle × Circle) =>
        (p.2, torusPointIndex j p.1)) :=
      continuous_snd.prodMk (hpt.comp continuous_fst)
    exact (hchart.comp harg).subtype_mk _
  have hinj : Function.Injective g := by
    rintro ⟨k₁, t₁⟩ ⟨k₂, t₂⟩ h
    have he := torusPairsChart_injective hι (congrArg Subtype.val h)
    have ht : t₁ = t₂ := (Prod.ext_iff.mp he).1
    have hk : k₁ = k₂ := torusPointIndex_injective j (Prod.ext_iff.mp he).2
    exact Prod.ext hk ht
  have hsurj : Function.Surjective g := by
    rintro ⟨x, ⟨t, z⟩, ⟨-, hz⟩, rfl⟩
    rw [torusPoints_eq_range j] at hz
    obtain ⟨k, rfl⟩ := hz
    exact ⟨(k, t), rfl⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hinj, hsurj⟩) hcont

/-- Connected components of `Fin m × T` for a connected space `T` are canonically
indexed by `Fin m`. -/
def connectedComponentsProdConnected {m : ℕ} {T : Type}
    [TopologicalSpace T] [ConnectedSpace T] :
    ConnectedComponents (Fin m × T) ≃ Fin m := by
  refine Equiv.ofBijective continuous_fst.connectedComponentsLift ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨⟨k₁, t₁⟩, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨⟨k₂, t₂⟩, rfl⟩ := ConnectedComponents.surjective_coe b
    have hk : k₁ = k₂ := hab
    subst hk
    let slice : T → Fin m × T := fun t => (k₁, t)
    have hconn : IsConnected (Set.range slice) :=
      isConnected_range (continuous_const.prodMk continuous_id)
    exact (ConnectedComponents.coe_eq_coe'.mpr
      (hconn.isPreconnected.subset_connectedComponent ⟨t₁, rfl⟩ ⟨t₂, rfl⟩)).symm
  · intro k
    let t₀ : T := Classical.arbitrary T
    exact ⟨ConnectedComponents.mk (k, t₀), rfl⟩

/-- **Bijection between sheets of `Filling.torusPairs` and `Fin (2 * j)`**
(X l.75–80, 269–272). -/
def torusPairsSheetEquiv {ι : (Circle × Circle) × E2 → W}
    (hι : Function.Injective ι) (hloc : IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ ι) (j : ℕ) :
    ClosedSheet (Filling.torusPairs H o c hι hloc j) ≃ Fin (2 * j) :=
  let e := torusPairsCarrierHomeomorph (H := H) (o := o) (c := c) hι hloc j
  let compEq : ClosedSheet (Filling.torusPairs H o c hι hloc j) ≃
      ConnectedComponents (Fin (2 * j) × (Circle × Circle)) :=
    { toFun := e.symm.continuous.connectedComponentsMap
      invFun := e.continuous.connectedComponentsMap
      left_inv := fun s => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe s
        exact congrArg ConnectedComponents.mk (e.apply_symm_apply x)
      right_inv := fun s => by
        obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe s
        exact congrArg ConnectedComponents.mk (e.symm_apply_apply p) }
  compEq.trans connectedComponentsProdConnected

/-- `Filling.torusPairs ... j` has exactly `2 * j` closed sheets
(X l.75–80, 269–272). -/
theorem card_closedSheet_torusPairs {ι : (Circle × Circle) × E2 → W}
    (hι : Function.Injective ι) (hloc : IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ ι) (j : ℕ) :
    Nat.card (ClosedSheet (Filling.torusPairs H o c hι hloc j)) = 2 * j := by
  rw [Nat.card_congr (torusPairsSheetEquiv (H := H) (o := o) (c := c) hι hloc j), Nat.card_fin]

/-- Each individual closed sheet of `Filling.torusPairs ... j` is homeomorphic
to the `2`-torus `Circle × Circle` (X l.75–80, 269–272). -/
def torusPairsSheetHomeomorph {ι : (Circle × Circle) × E2 → W}
    (hι : Function.Injective ι) (hloc : IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ ι) (j : ℕ)
    (s : ClosedSheet (Filling.torusPairs H o c hι hloc j)) :
    {x : (Filling.torusPairs H o c hι hloc j).surface.carrier //
      ConnectedComponents.mk x = s} ≃ₜ Circle × Circle := by
  let e := torusPairsCarrierHomeomorph (H := H) (o := o) (c := c) hι hloc j
  let k : Fin (2 * j) := torusPairsSheetEquiv (H := H) (o := o) (c := c) hι hloc j s
  have hmem (p : Fin (2 * j) × (Circle × Circle)) :
      ConnectedComponents.mk (e p) = s ↔ p.1 = k := by
    constructor
    · intro hp
      have h := congrArg (torusPairsSheetEquiv (H := H) (o := o) (c := c) hι hloc j) hp
      change connectedComponentsProdConnected (ConnectedComponents.mk (e.symm (e p))) = k at h
      rwa [e.symm_apply_apply] at h
    · intro hp
      apply (torusPairsSheetEquiv (H := H) (o := o) (c := c) hι hloc j).injective
      change connectedComponentsProdConnected (ConnectedComponents.mk (e.symm (e p))) = k
      rw [e.symm_apply_apply]
      exact hp
  let subEq : {x : (Filling.torusPairs H o c hι hloc j).surface.carrier //
      ConnectedComponents.mk x = s} ≃ₜ
      {p : Fin (2 * j) × (Circle × Circle) // p.1 = k} :=
    (e.subtype (p := fun p => p.1 = k) (q := fun x => ConnectedComponents.mk x = s)
      (fun p => (hmem p).symm)).symm
  let sliceEq : {p : Fin (2 * j) × (Circle × Circle) // p.1 = k} ≃ₜ Circle × Circle :=
    { toFun := fun p => p.val.2
      invFun := fun t => ⟨(k, t), rfl⟩
      left_inv := fun ⟨⟨k', t⟩, hk⟩ => Subtype.ext (Prod.ext hk.symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.comp continuous_subtypeVal
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  exact subEq.trans sliceEq

/-- Every closed sheet of `Filling.torusPairs ... j` has Euler characteristic `0`
(X l.75–80, 269–272; Ren–Willis equation (12)). -/
theorem closedSheetEuler_torusPairs {ι : (Circle × Circle) × E2 → W}
    (hι : Function.Injective ι) (hloc : IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ ι) (j : ℕ)
    (s : ClosedSheet (Filling.torusPairs H o c hι hloc j)) :
    closedSheetEuler (Filling.torusPairs H o c hι hloc j) s = 0 :=
  closedSheetEuler_eq_zero_of_homeomorph_torus _ s
    (torusPairsSheetHomeomorph (H := H) (o := o) (c := c) hι hloc j s)

/-- **Exact Lee evaluation of `Filling.torusPairs`:** `j` parallel oppositely
oriented framed torus pairs evaluate to `2 ^ (2 * j) = 4 ^ j`
(X l.75–80, 269–280; Ren–Willis Proposition 2.8, equation (12), HTML l.428–438). -/
theorem evaluateClosed_torusPairs {ι : (Circle × Circle) × E2 → W}
    (hι : Function.Injective ι) (hloc : IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ ι) (j : ℕ) :
    evaluateClosed (Filling.torusPairs Label o c hι hloc j) = (4 : ℚ) ^ j := by
  rw [evaluateClosed_noInputs_of_euler_zero _ rfl (closedSheetEuler_torusPairs hι hloc j),
    card_closedSheet_torusPairs hι hloc j, pow_mul]
  norm_num

end TorusPairsDecomposition

end ExoticS4.Movie.LeeFilling

namespace ExoticS4

open Movie.LeeFilling
open scoped Manifold ContDiff Topology

section LeeLasagnaTorusPairs

/-- **Closed-manifold Lee skein evaluation of `Filling.torusPairs`:** on any
compact oriented smooth four-manifold `(W, o)` and any boundary condition `c`,
`j` parallel framed torus pairs evaluate to `4 ^ j`
(X l.75–80, 269–280; Ren–Willis equation (12)). -/
theorem leeSkeinEval_torusPairs
    {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
    (o : TauCeti.Manifold.Orientation (𝓡 4) W (Fin 4)) (c : SurfaceData W)
    {ι : (Circle × Circle) × E2 → W} (hι : Function.Injective ι)
    (hloc : IsLocalDiffeomorph 𝓣 (𝓡 4) ∞ ι) (j : ℕ) :
    leeSkeinEval W o c
        (Skein.mk (A := leeLasagnaAlgebra)
          (Filling.torusPairs leeLasagnaAlgebra.H o c hι hloc j)) =
      (4 : ℚ) ^ j := by
  rw [leeSkeinEval_mk]
  exact evaluateClosed_torusPairs hι hloc j

/-- **Exact Lee evaluation of `leeLasagnaTheory.torusPairs`:** on every closed
oriented smooth four-manifold `(X, o)` and every `TorusCap X`, the class of `j`
parallel framed torus pairs evaluates to `4 ^ j` under `leeLasagnaClosedEval`
(X l.75–80, 269–280; Ren–Willis equation (12); MWW Definition 5.3). -/
theorem leeLasagnaClosedEval_torusPairs (X : ClosedSmooth4) (o : X.Orientation)
    (cap : TorusCap X) (j : ℕ) :
    leeLasagnaClosedEval X o (leeLasagnaTheory.torusPairs X o cap j) = (4 : ℚ) ^ j :=
  leeSkeinEval_torusPairs o (SurfaceData.empty X) cap.injective cap.isLocalDiffeomorph j

/-- At `j = 0`, `leeLasagnaClosedEval` sends `torusPairs ... 0` to `1`, agreeing
with `LasagnaTheory.torusPairs_zero` and `leeLasagnaClosedEval_empty`
(X l.75–80, 269–272). -/
theorem leeLasagna_torusPairs_zero (X : ClosedSmooth4) (o : X.Orientation)
    (cap : TorusCap X) :
    leeLasagnaClosedEval X o (leeLasagnaTheory.torusPairs X o cap 0) = 1 := by
  rw [leeLasagnaClosedEval_torusPairs, pow_zero]

/-- **Nonvanishing of parallel torus-pair classes in Lee homology:** for every
closed oriented smooth four-manifold `(X, o)`, every `TorusCap X`, and every
`j : ℕ`, the class `leeLasagnaTheory.torusPairs X o cap j` is nonzero in
`leeLasagnaTheory.S X o` (X l.75–80, 269–280; Ren–Willis equation (12)). -/
theorem leeLasagna_torusPairs_ne_zero (X : ClosedSmooth4) (o : X.Orientation)
    (cap : TorusCap X) (j : ℕ) :
    leeLasagnaTheory.torusPairs X o cap j ≠ 0 := by
  intro h
  have hval : (4 : ℚ) ^ j = 0 := by
    calc (4 : ℚ) ^ j
        = leeLasagnaClosedEval X o (leeLasagnaTheory.torusPairs X o cap j) :=
          (leeLasagnaClosedEval_torusPairs X o cap j).symm
      _ = leeLasagnaClosedEval X o 0 := congrArg (leeLasagnaClosedEval X o) h
      _ = 0 := map_zero _
  exact pow_ne_zero j (by norm_num : (4 : ℚ) ≠ 0) hval

/-- **Pairwise distinctness of parallel torus-pair classes in Lee homology:** for
every closed oriented smooth four-manifold `(X, o)` and every `TorusCap X`, the
family `j ↦ leeLasagnaTheory.torusPairs X o cap j` is injective
(X l.75–80, 269–280; Ren–Willis equation (12)). -/
theorem leeLasagna_torusPairs_injective (X : ClosedSmooth4) (o : X.Orientation)
    (cap : TorusCap X) :
    Function.Injective (leeLasagnaTheory.torusPairs X o cap) := by
  intro i j hij
  have heq : (4 : ℚ) ^ i = (4 : ℚ) ^ j := by
    calc (4 : ℚ) ^ i
        = leeLasagnaClosedEval X o (leeLasagnaTheory.torusPairs X o cap i) :=
          (leeLasagnaClosedEval_torusPairs X o cap i).symm
      _ = leeLasagnaClosedEval X o (leeLasagnaTheory.torusPairs X o cap j) :=
          congrArg (leeLasagnaClosedEval X o) hij
      _ = (4 : ℚ) ^ j := leeLasagnaClosedEval_torusPairs X o cap j
  exact (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 4)).injective heq

/-- **Exact scalar identity on `S⁴`:** in `leeLasagnaTheory.S standardS4 o`, the
class of `j` parallel framed torus pairs equals `(4 : ℚ) ^ j` times the empty
filling class (X l.62–64, 75–80, 269–280; Ren–Willis equation (12)). -/
theorem leeLasagna_sphere_torusPairs_eq_smul (o : standardS4.Orientation)
    (cap : TorusCap standardS4) (j : ℕ) :
    leeLasagnaTheory.torusPairs standardS4 o cap j =
      ((4 : ℚ) ^ j) •
        leeLasagnaTheory.cls
          (Filling.empty leeLasagnaAlgebra.H o (SurfaceData.empty standardS4) (by simp)) := by
  apply (leeLasagnaSphereEquiv o).injective
  rw [map_smul, leeLasagnaSphereEquiv_empty, smul_eq_mul, mul_one]
  exact leeLasagnaClosedEval_torusPairs standardS4 o cap j

end LeeLasagnaTorusPairs

end ExoticS4
