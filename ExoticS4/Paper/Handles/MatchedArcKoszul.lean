module

public import ExoticS4.Paper.Handles.MatchedArcEquiv
public import ExoticS4.Lib.Homological.KoszulComplex

/-!
# All-orders bigraded Koszul discreteness for matched arcs

Building on the order-`m` linearization (`ArcLinearization`), the all-orders polynomial equivalence
and domain transfer (`MatchedArcEquiv`), and the bigraded Koszul primitives (`KoszulComplex`),
this file proves S3-19 (Paper X l.6090–6177, 6421–6445):

1. Over the order-zero matched ring `A₀`, the finite-order Koszul complex `finiteOrderKoszul`
   obtained by iterating `GComplex.tensor` over the `9n` independent weighted variables
   `F^{[1]}, …, F^{[n]}` admits an explicit bigraded deformation retract onto `A₀[s₁, …, sₙ]`,
   hence has `H^{<0}_δ = 0`, `H^{m}_δ = 0` for `m ≠ 0`, `H^0_δ = ⊤`, and `H ≃ₗ[k] OrderRing`.
2. Passing to the filtered colimit over `m ≥ 1` via `DirectedComplex.colimit` yields a
   quasi-isomorphism `allOrdersKoszul → ringFalseComplex` with `H^{m}_δ = 0` (`m ≠ 0`),
   `CohGE 0`, and `H ≃ₗ[k] MatchedArcs.Ring a tests false`.
3. Passing to the homogeneous multiplication telescope inverting the four first-jet polygon
   coefficients `polygonCoeff a tests false j 1` yields a quasi-isomorphism
   `localizedAllOrdersKoszul → ringTrueComplex` with `H^{m}_δ = 0` (`m ≠ 0`), `CohGE 0`, and
   `H ≃ₗ[k] MatchedArcs.Ring a tests true`.
-/

public noncomputable section

namespace ExoticS4.Handles.MatchedArcs

open MvPolynomial TensorProduct DirectSum
open ExoticS4.GComplex

variable {k : Type} [CommRing k]

/-! ### Order-graded complex of the finite-order free polynomial ring `A₀[s₁, …, sₙ]` -/

/-- The `k`-submodule of weight-`w` homogeneous polynomials in `MvPolynomial (Fin 4 × Fin n) A₀`. -/
@[expose] def freeFinGrade (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (n : ℕ)
    (w : ℤ) : Submodule k (MvPolynomial (Fin 4 × Fin n) (OrderZeroRing a tests)) :=
  (weightedHomogeneousSubmodule (OrderZeroRing a tests) (freeFinWeight n) w).restrictScalars k

theorem freeFinGrade_isInternal (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) : DirectSum.IsInternal (freeFinGrade a tests n) := by
  let _ := MvPolynomial.weightedGradedAlgebra (OrderZeroRing a tests) (freeFinWeight n)
  exact DirectSum.Decomposition.isInternal
    (weightedHomogeneousSubmodule (OrderZeroRing a tests) (freeFinWeight n))

/-- `MvPolynomial (Fin 4 × Fin n) A₀` as a `ℤ`-graded `k`-algebra by arc weight. -/
@[expose, instance_reducible] def freeFinGradedAlgebra (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :
    GradedAlgebra (freeFinGrade a tests n) where
  toDecomposition := (freeFinGrade_isInternal a tests n).chooseDecomposition
  one_mem := isWeightedHomogeneous_one (OrderZeroRing a tests) (freeFinWeight n)
  mul_mem _ _ _ _ hp hq := hp.mul hq

/-- Zero-differential order-graded complex of `MvPolynomial (Fin 4 × Fin n) A₀`. -/
@[expose, reducible] def freeOrderComplex (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) : GComplex k :=
  GComplex.ofOrderGrading (freeFinGrade a tests n) (freeFinGrade_isInternal a tests n)

/-- Weight-preserving inclusion `A₀[s₁, …, s_r] → A₀[s₁, …, s_s]` for `r ≤ s`. -/
@[expose] def freeOrderTrans (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    {r s : ℕ} (h : r ≤ s) :
    GComplex.Hom (freeOrderComplex a tests r) (freeOrderComplex a tests s) where
  f := ((rename (R := OrderZeroRing a tests)
    (Prod.map id (Fin.castLE h))).restrictScalars k).toLinearMap
  comm := rfl
  deg_le h0 q0 p hp := by
    change rename (Prod.map id (Fin.castLE h)) p ∈ orderDeg (freeFinGrade a tests s) h0 q0
    change p ∈ orderDeg (freeFinGrade a tests r) h0 q0 at hp
    unfold orderDeg at hp ⊢
    split at hp
    · rename_i hcond
      rw [ite_eq_left hcond]
      exact rename_isWeightedHomogeneous (fun _ => rfl) hp
    · rw [(Submodule.mem_bot k).mp hp, map_zero]
      exact zero_mem _

/-! ### Finite-order Koszul complex over `A₀` -/

/-- Iterated bigraded Koszul factor for the `9n` equation variables `F^{[1]}, …, F^{[n]}`
in weights `1, …, n` (9 variables at each order `m`, generators in bidegree `(-2m-1, 2m)`). -/
@[expose] def ordersKoszul (k : Type) [CommRing k] : ℕ → GComplex k
  | 0 => GComplex.unit k
  | n + 1 =>
    (ordersKoszul k n).tensor (GComplex.iterKoszul k (fun _ : Fin 9 => ((n + 1 : ℕ) : ℤ)))

/-- Explicit bigraded deformation retract of `ordersKoszul k n` onto `GComplex.unit k`. -/
@[expose] def ordersKoszulRetract (k : Type) [CommRing k] :
    ∀ n : ℕ, GComplex.DeformationRetract (ordersKoszul k n) (GComplex.unit k)
  | 0 => GComplex.DeformationRetract.id (GComplex.unit k)
  | n + 1 =>
    ((ordersKoszulRetract k n).tensor
      (GComplex.iterKoszulRetract k (fun _ : Fin 9 => ((n + 1 : ℕ) : ℤ)))).trans
      (GComplex.DeformationRetract.unitRight (GComplex.unit k))

/-- Step inclusion `ordersKoszul k n → ordersKoszul k (n + 1)` inserting the `(0, 0)` unit. -/
@[expose] def ordersKoszulStep (k : Type) [CommRing k] (n : ℕ) :
    GComplex.Hom (ordersKoszul k n) (ordersKoszul k (n + 1)) where
  f := (TensorProduct.mk k (ordersKoszul k n).V
    (GComplex.iterKoszul k (fun _ : Fin 9 => ((n + 1 : ℕ) : ℤ))).V).flip
      (GComplex.iterKoszulUnit k (fun _ : Fin 9 => ((n + 1 : ℕ) : ℤ)))
  comm := LinearMap.ext fun x => by
    let u := GComplex.iterKoszulUnit k (fun _ : Fin 9 => ((n + 1 : ℕ) : ℤ))
    change (ordersKoszul k n).d x ⊗ₜ[k] u =
      (ordersKoszul k n).d x ⊗ₜ[k] u +
        (ordersKoszul k n).sgn x ⊗ₜ[k]
          (GComplex.iterKoszul k (fun _ : Fin 9 => ((n + 1 : ℕ) : ℤ))).d u
    rw [GComplex.iterKoszulUnit_closed, tmul_zero, add_zero]
  deg_le h q x hx := by
    change x ⊗ₜ[k] GComplex.iterKoszulUnit k (fun _ : Fin 9 => ((n + 1 : ℕ) : ℤ)) ∈
      (ordersKoszul k (n + 1)).deg h q
    exact GComplex.tmul_mem_tensorDeg _ _ hx (GComplex.iterKoszulUnit_mem k _)
      (add_zero h) (add_zero q)

theorem ordersKoszulRetract_project_step (k : Type) [CommRing k] (n : ℕ)
    (x : (ordersKoszul k n).V) :
    (ordersKoszulRetract k (n + 1)).project.f ((ordersKoszulStep k n).f x) =
      (ordersKoszulRetract k n).project.f x := by
  change (TensorProduct.rid k k)
      ((ordersKoszulRetract k n).project.f x ⊗ₜ[k]
        (GComplex.iterKoszulRetract k (fun _ : Fin 9 => ((n + 1 : ℕ) : ℤ))).project.f
          (GComplex.iterKoszulUnit k (fun _ : Fin 9 => ((n + 1 : ℕ) : ℤ)))) =
    (ordersKoszulRetract k n).project.f x
  rw [GComplex.iterKoszulRetract_project_unit]
  let c : k := (ordersKoszulRetract k n).project.f x
  change (1 : k) • c = c
  exact one_smul k c

/-- Transition maps `ordersKoszul k r → ordersKoszul k s` for `r ≤ s`. -/
@[expose] def ordersKoszulTrans (k : Type) [CommRing k] :
    ∀ {r s : ℕ}, r ≤ s → GComplex.Hom (ordersKoszul k r) (ordersKoszul k s)
  | r, 0, h => by
      obtain rfl : r = 0 := Nat.eq_zero_of_le_zero h
      exact GComplex.Hom.id _
  | r, s + 1, h =>
      if heq : r = s + 1 then
        heq ▸ GComplex.Hom.id _
      else
        (ordersKoszulStep k s).comp
          (ordersKoszulTrans k (Nat.le_of_lt_succ (lt_of_le_of_ne h heq)))

theorem ordersKoszulTrans_refl (k : Type) [CommRing k] (r : ℕ) (x : (ordersKoszul k r).V) :
    (ordersKoszulTrans k (le_refl r)).f x = x := by
  cases r <;> simp [ordersKoszulTrans, GComplex.Hom.id]

theorem ordersKoszulTrans_comp (k : Type) [CommRing k] {r s t : ℕ}
    (hrs : r ≤ s) (hst : s ≤ t) (x : (ordersKoszul k r).V) :
    (ordersKoszulTrans k hst).f ((ordersKoszulTrans k hrs).f x) =
      (ordersKoszulTrans k (hrs.trans hst)).f x := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hst
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrs
    rfl
  | succ t ih =>
    by_cases hs : s = t + 1
    · subst hs
      rw [ordersKoszulTrans_refl]
    · have hst' : s ≤ t := Nat.le_of_lt_succ (lt_of_le_of_ne hst hs)
      have hrt : r ≤ t := hrs.trans hst'
      have hr : r ≠ t + 1 := by omega
      simp only [ordersKoszulTrans, hs, hr, ↓reduceDIte]
      change (ordersKoszulStep k t).f
          ((ordersKoszulTrans k hst').f ((ordersKoszulTrans k hrs).f x)) =
        (ordersKoszulStep k t).f ((ordersKoszulTrans k hrt).f x)
      rw [ih hst']

theorem ordersKoszulRetract_project_trans (k : Type) [CommRing k] {r s : ℕ} (h : r ≤ s)
    (x : (ordersKoszul k r).V) :
    (ordersKoszulRetract k s).project.f ((ordersKoszulTrans k h).f x) =
      (ordersKoszulRetract k r).project.f x := by
  induction s with
  | zero =>
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero h
    rfl
  | succ s ih =>
    by_cases hr : r = s + 1
    · subst hr
      rw [ordersKoszulTrans_refl]
    · have hrs : r ≤ s := Nat.le_of_lt_succ (lt_of_le_of_ne h hr)
      simp only [ordersKoszulTrans, hr, ↓reduceDIte]
      change (ordersKoszulRetract k (s + 1)).project.f
          ((ordersKoszulStep k s).f ((ordersKoszulTrans k hrs).f x)) =
        (ordersKoszulRetract k r).project.f x
      rw [ordersKoszulRetract_project_step, ih hrs]

/-- The finite-order bigraded Koszul complex over `A₀`, built via `GComplex.tensor` over the
`9n` independent equation variables `F^{[1]}, …, F^{[n]}` (X l.6147–6163). -/
@[expose, reducible] def finiteOrderKoszul (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) : GComplex k :=
  (freeOrderComplex a tests n).tensor (ordersKoszul k n)

/-- Explicit bigraded deformation retract of `finiteOrderKoszul a tests n` onto
`freeOrderComplex a tests n` (`A₀[s₁, …, sₙ]`). -/
@[expose] def finiteOrderKoszulRetract (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :
    GComplex.DeformationRetract (finiteOrderKoszul a tests n) (freeOrderComplex a tests n) :=
  ((GComplex.DeformationRetract.id (freeOrderComplex a tests n)).tensor
    (ordersKoszulRetract k n)).trans
    (GComplex.DeformationRetract.unitRight (freeOrderComplex a tests n))

theorem finiteOrderKoszul_project_quasiIso (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :
    (finiteOrderKoszulRetract a tests n).project.QuasiIso :=
  (finiteOrderKoszulRetract a tests n).project_quasiIso

/-- All nonzero diagonal cohomology of `finiteOrderKoszul a tests n` vanishes (X l.6147–6163). -/
theorem finiteOrderKoszul_Hδ_eq_bot (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) {m : ℤ} (hm : m ≠ 0) :
    (finiteOrderKoszul a tests n).Hδ m = ⊥ :=
  (finiteOrderKoszul_project_quasiIso a tests n).Hδ_eq_bot
    (GComplex.ofOrderGrading_Hδ_eq_bot (freeFinGrade a tests n) (freeFinGrade_isInternal a tests n)
      hm)

/-- Total cohomology of `finiteOrderKoszul a tests n` is concentrated in `δ = 0`. -/
theorem finiteOrderKoszul_Hδ_zero_eq_top (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (n : ℕ) :
    (finiteOrderKoszul a tests n).Hδ 0 = ⊤ :=
  GComplex.Hδ_zero_eq_top_of_ne_zero fun _ hm => finiteOrderKoszul_Hδ_eq_bot a tests n hm

/-- `H^{<0}_δ = 0` for the finite-order Koszul complex over `A₀`. -/
theorem finiteOrderKoszul_cohGE (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (n : ℕ) : (finiteOrderKoszul a tests n).CohGE 0 :=
  fun _ hm => finiteOrderKoszul_Hδ_eq_bot a tests n (ne_of_lt hm)

/-- `H^0_δ ≃ A_n` for the finite-order Koszul complex over `A₀` (X l.6147–6163). -/
@[expose] def finiteOrderKoszulCohomologyEquiv (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests)
    (n : ℕ) : (finiteOrderKoszul a tests n).H ≃ₗ[k] OrderRing a tests n := by
  let _ := orderRingAlgebra a tests n
  let eH : (finiteOrderKoszul a tests n).H ≃ₗ[k] (freeOrderComplex a tests n).H :=
    LinearEquiv.ofBijective (finiteOrderKoszulRetract a tests n).project.mapH
      (finiteOrderKoszul_project_quasiIso a tests n)
  let eOrd : (freeOrderComplex a tests n).H ≃ₗ[k]
      MvPolynomial (Fin 4 × Fin n) (OrderZeroRing a tests) :=
    (GComplex.ofOrderGradingClassEquiv (freeFinGrade a tests n)
      (freeFinGrade_isInternal a tests n)).symm
  let eAlg := orderRingEquiv a tests htest n
  let eRing : OrderRing a tests n ≃ₗ[k] MvPolynomial (Fin 4 × Fin n) (OrderZeroRing a tests) :=
    { toFun := orderRingToFree a tests htest n
      invFun := eAlg.symm
      left_inv := eAlg.left_inv
      right_inv := eAlg.right_inv
      map_add' := map_add _
      map_smul' := map_smul _ }
  exact (eH.trans eOrd).trans eRing.symm

/-! ### All-orders filtered union (`m ≥ 1`) and `δ = 0` concentration -/

/-- Directed system of finite-order Koszul complexes over `m ≥ 1` (stage `r` is order `r + 1`). -/
@[expose, reducible] def directedKoszul (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) : DirectedComplex k ℕ where
  stage r := finiteOrderKoszul a tests (r + 1)
  transition r s h :=
    (freeOrderTrans a tests (Nat.succ_le_succ h)).tensorMap
      (ordersKoszulTrans k (Nat.succ_le_succ h))
  directedSystem :=
    { map_self := fun r z => by
        suffices h : ((freeOrderTrans a tests (le_refl (r + 1))).tensorMap
            (ordersKoszulTrans k (le_refl (r + 1)))).f = LinearMap.id from
          LinearMap.congr_fun h z
        refine TensorProduct.ext' fun p y => ?_
        change rename (Prod.map id (Fin.castLE (le_refl (r + 1)))) p ⊗ₜ[k]
            (ordersKoszulTrans k (le_refl (r + 1))).f y = p ⊗ₜ[k] y
        have hid : Prod.map (id : Fin 4 → Fin 4) (Fin.castLE (le_refl (r + 1))) = id := by
          ext ⟨_, _⟩ <;> rfl
        rw [hid, rename_id, AlgHom.id_apply, ordersKoszulTrans_refl]
      map_map := fun {r s t} hrs hst z => by
        suffices h : (((freeOrderTrans a tests (Nat.succ_le_succ hst)).tensorMap
              (ordersKoszulTrans k (Nat.succ_le_succ hst))).comp
            ((freeOrderTrans a tests (Nat.succ_le_succ hrs)).tensorMap
              (ordersKoszulTrans k (Nat.succ_le_succ hrs)))).f =
            ((freeOrderTrans a tests (Nat.succ_le_succ (hrs.trans hst))).tensorMap
              (ordersKoszulTrans k (Nat.succ_le_succ (hrs.trans hst)))).f from
          LinearMap.congr_fun h z
        refine TensorProduct.ext' fun p y => ?_
        change rename (Prod.map id (Fin.castLE (Nat.succ_le_succ hst)))
              (rename (Prod.map id (Fin.castLE (Nat.succ_le_succ hrs))) p) ⊗ₜ[k]
            (ordersKoszulTrans k (Nat.succ_le_succ hst)).f
              ((ordersKoszulTrans k (Nat.succ_le_succ hrs)).f y) =
          rename (Prod.map id (Fin.castLE (Nat.succ_le_succ (hrs.trans hst)))) p ⊗ₜ[k]
            (ordersKoszulTrans k (Nat.succ_le_succ (hrs.trans hst))).f y
        rw [rename_rename, ordersKoszulTrans_comp]
        rfl }

/-- Directed system of finite-order free polynomial models `A₀[s₁, …, s_{r+1}]`. -/
@[expose, reducible] def directedBase (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) : DirectedComplex k ℕ where
  stage r := freeOrderComplex a tests (r + 1)
  transition r s h := freeOrderTrans a tests (Nat.succ_le_succ h)
  directedSystem :=
    { map_self := fun r p => by
        change rename (Prod.map id (Fin.castLE (le_refl (r + 1)))) p = p
        have hid : Prod.map (id : Fin 4 → Fin 4) (Fin.castLE (le_refl (r + 1))) = id := by
          ext ⟨_, _⟩ <;> rfl
        rw [hid, rename_id, AlgHom.id_apply]
      map_map := fun {r s t} hrs hst p => by
        change rename (Prod.map id (Fin.castLE (Nat.succ_le_succ hst)))
            (rename (Prod.map id (Fin.castLE (Nat.succ_le_succ hrs))) p) =
          rename (Prod.map id (Fin.castLE (Nat.succ_le_succ (hrs.trans hst)))) p
        rw [rename_rename]
        rfl }

/-- The all-orders bigraded Koszul complex over `A₀` (filtered union over `m ≥ 1`). -/
@[expose, reducible] def allOrdersKoszul (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) : GComplex k :=
  (directedKoszul a tests).colimit

/-- Zero-differential order-graded complex of `MatchedArcs.Ring a tests false`. -/
@[expose, reducible] def ringFalseComplex (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) : GComplex k :=
  GComplex.ofOrderGrading (presentation a tests false).homogeneousPart
    (presentation a tests false).homogeneousPart_isInternal

private theorem finiteOrderKoszulRetract_project_comm (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) {r s : ℕ} (h : r ≤ s)
    (z : (finiteOrderKoszul a tests (r + 1)).V) :
    (finiteOrderKoszulRetract a tests (s + 1)).project.f
        (((directedKoszul a tests).transition r s h).f z) =
      ((directedBase a tests).transition r s h).f
        ((finiteOrderKoszulRetract a tests (r + 1)).project.f z) := by
  suffices heq : (finiteOrderKoszulRetract a tests (s + 1)).project.f ∘ₗ
      ((directedKoszul a tests).transition r s h).f =
      ((directedBase a tests).transition r s h).f ∘ₗ
        (finiteOrderKoszulRetract a tests (r + 1)).project.f from
    LinearMap.congr_fun heq z
  refine TensorProduct.ext' fun p y => ?_
  change (TensorProduct.rid k _
      (rename (Prod.map id (Fin.castLE (Nat.succ_le_succ h))) p ⊗ₜ[k]
        (ordersKoszulRetract k (s + 1)).project.f
          ((ordersKoszulTrans k (Nat.succ_le_succ h)).f y))) =
    rename (Prod.map id (Fin.castLE (Nat.succ_le_succ h)))
      (TensorProduct.rid k _ (p ⊗ₜ[k] (ordersKoszulRetract k (r + 1)).project.f y))
  rw [ordersKoszulRetract_project_trans]
  let c : k := (ordersKoszulRetract k (r + 1)).project.f y
  change c • rename (Prod.map id (Fin.castLE (Nat.succ_le_succ h))) p =
    rename (Prod.map id (Fin.castLE (Nat.succ_le_succ h))) (c • p)
  exact (map_smul ((rename (Prod.map id (Fin.castLE (Nat.succ_le_succ h)))).restrictScalars k)
    c p).symm

/-- Projection from `allOrdersKoszul` to `(directedBase a tests).colimit`. -/
def allOrdersKoszulProject (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    GComplex.Hom (allOrdersKoszul a tests) (directedBase a tests).colimit :=
  DirectedComplex.mapColimit (directedKoszul a tests) (directedBase a tests)
    (fun r => (finiteOrderKoszulRetract a tests (r + 1)).project)
    (fun _ _ h z => finiteOrderKoszulRetract_project_comm a tests h z)

theorem allOrdersKoszulProject_quasiIso (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    (allOrdersKoszulProject a tests).QuasiIso :=
  DirectedComplex.mapColimit_quasiIso _ _ _ _ fun r =>
    finiteOrderKoszul_project_quasiIso a tests (r + 1)

private theorem freeFinToAll_castLE (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    {r s : ℕ} (h : r ≤ s) (p : MvPolynomial (Fin 4 × Fin r) (OrderZeroRing a tests)) :
    freeFinToAll a tests s (rename (Prod.map id (Fin.castLE h)) p) = freeFinToAll a tests r p := by
  have hcomp : (freeFinToAll a tests s).comp (rename (Prod.map id (Fin.castLE h))) =
      freeFinToAll a tests r := by
    ext ⟨l, i⟩ : 1
    simp [freeFinToAll]
  exact DFunLike.congr_fun hcomp p

/-- Stage-`r` map from `freeOrderComplex a tests (r + 1)` to `ringFalseComplex a tests`. -/
def baseToRingFalseStage (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) (r : ℕ) :
    GComplex.Hom (freeOrderComplex a tests (r + 1)) (ringFalseComplex a tests) where
  f :=
    letI := ringFalseAlgebra a tests
    (((freeAllToRingFalse a tests).comp
      (freeFinToAll a tests (r + 1))).restrictScalars k).toLinearMap
  comm := rfl
  deg_le h q p hp := by
    let _ := ringFalseAlgebra a tests
    change freeAllToRingFalse a tests (freeFinToAll a tests (r + 1) p) ∈
      orderDeg (presentation a tests false).homogeneousPart h q
    change p ∈ orderDeg (freeFinGrade a tests (r + 1)) h q at hp
    unfold orderDeg at hp ⊢
    split at hp
    · rename_i hcond
      rw [ite_eq_left hcond]
      rw [ringFalseEquiv_weight a tests htest]
      have heq : ringFalseEquiv a tests htest
          (freeAllToRingFalse a tests (freeFinToAll a tests (r + 1) p)) =
          freeFinToAll a tests (r + 1) p :=
        (ringFalseEquiv a tests htest).apply_symm_apply _
      rw [heq]
      exact rename_isWeightedHomogeneous (fun _ => rfl) hp
    · rw [(Submodule.mem_bot k).mp hp, map_zero, map_zero]
      exact zero_mem _

/-- Identification of `(directedBase a tests).colimit` with `ringFalseComplex a tests`. -/
def baseColimitToRingFalse (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) :
    GComplex.Hom (directedBase a tests).colimit (ringFalseComplex a tests) :=
  DirectedComplex.liftColimit (directedBase a tests) (ringFalseComplex a tests)
    (baseToRingFalseStage a tests htest)
    (fun r s h p => by
      let _ := ringFalseAlgebra a tests
      let p' : MvPolynomial (Fin 4 × Fin (r + 1)) (OrderZeroRing a tests) := p
      exact congrArg (freeAllToRingFalse a tests)
        (freeFinToAll_castLE a tests (Nat.succ_le_succ h) p'))

theorem baseColimitToRingFalse_incl (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests)
    (r : ℕ) (p : MvPolynomial (Fin 4 × Fin (r + 1)) (OrderZeroRing a tests)) :
    (baseColimitToRingFalse a tests htest).f (((directedBase a tests).intoColimit r).f p) =
      (baseToRingFalseStage a tests htest r).f p := by
  dsimp only [baseColimitToRingFalse]
  exact DirectedComplex.liftColimit_incl (directedBase a tests) (ringFalseComplex a tests)
    (baseToRingFalseStage a tests htest) _ r p

theorem baseColimitToRingFalse_bijective (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests) :
    Function.Bijective (baseColimitToRingFalse a tests htest).f := by
  let _ := ringFalseAlgebra a tests
  let e := ringFalseEquiv a tests htest
  constructor
  · intro x y hxy
    suffices h0 : ∀ z, (baseColimitToRingFalse a tests htest).f z = 0 → z = 0 from
      sub_eq_zero.mp (h0 (x - y) (by rw [map_sub, hxy, sub_self]))
    intro z hz
    obtain ⟨r, p, rfl⟩ := DirectedComplex.exists_intoColimit (directedBase a tests) z
    rw [baseColimitToRingFalse_incl] at hz
    change e.symm (freeFinToAll a tests (r + 1) p) = 0 at hz
    have hq : freeFinToAll a tests (r + 1) p = 0 := e.symm.injective (hz.trans (map_zero _).symm)
    have hinj : Function.Injective (fun u : Fin 4 × Fin (r + 1) =>
        (u.1, (⟨u.2.val + 1, Nat.succ_pos _⟩ : ℕ+))) := by
      rintro ⟨l1, i1⟩ ⟨l2, i2⟩ h
      have h1 : l1 = l2 := congrArg Prod.fst h
      have h2 : i1.val + 1 = i2.val + 1 := congrArg (fun v : Fin 4 × ℕ+ => v.2.val) h
      exact Prod.ext h1 (Fin.ext (Nat.succ.inj h2))
    have hp : p = 0 := MvPolynomial.rename_injective _ hinj (hq.trans (map_zero _).symm)
    rw [hp, map_zero]
  · intro y
    classical
    let q : MvPolynomial (Fin 4 × ℕ+) (OrderZeroRing a tests) := e y
    let r : ℕ := q.vars.sup fun v => v.2.val
    let g : Fin 4 × ℕ+ → MvPolynomial (Fin 4 × Fin (r + 1)) (OrderZeroRing a tests) :=
      fun v => if hv : v.2.val < r + 1 then X (v.1, ⟨v.2.val - 1, by omega⟩) else 0
    let p : MvPolynomial (Fin 4 × Fin (r + 1)) (OrderZeroRing a tests) := aeval g q
    refine ⟨((directedBase a tests).intoColimit r).f p, ?_⟩
    rw [baseColimitToRingFalse_incl]
    change e.symm (freeFinToAll a tests (r + 1) p) = y
    have hren : freeFinToAll a tests (r + 1) p = q := by
      have h1 : freeFinToAll a tests (r + 1) (aeval g q) =
          aeval (fun v => freeFinToAll a tests (r + 1) (g v)) q := by
        have hcomp : (freeFinToAll a tests (r + 1)).comp (aeval g) =
            aeval (fun v => freeFinToAll a tests (r + 1) (g v)) := by
          ext v : 1
          simp
        exact DFunLike.congr_fun hcomp q
      rw [h1]
      have h2 : aeval (fun v => freeFinToAll a tests (r + 1) (g v)) q = aeval X q := by
        simp only [aeval_def]
        apply MvPolynomial.eval₂_congr
        intro v c hv hc
        have hmem : v ∈ q.vars :=
          (MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨c, Finsupp.mem_support_iff.mpr hc, hv⟩
        have hle : v.2.val ≤ r := Finset.le_sup (f := fun u : Fin 4 × ℕ+ => u.2.val) hmem
        have hlt : v.2.val < r + 1 := Nat.lt_succ_of_le hle
        simp only [g, hlt, ↓reduceDIte, freeFinToAll, rename_X]
        congr 1
        refine Prod.ext rfl (Subtype.ext ?_)
        exact Nat.sub_add_cancel v.2.property
      rw [h2, aeval_X_left, AlgHom.id_apply]
    rw [hren]
    exact e.symm_apply_apply y

theorem baseColimitToRingFalse_quasiIso (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests) :
    (baseColimitToRingFalse a tests htest).QuasiIso :=
  GComplex.Hom.quasiIso_of_bijective_of_d_zero _
    (DirectedComplex.colimit_d_eq_zero _ fun _ => rfl) rfl
    (baseColimitToRingFalse_bijective a tests htest)

/-- Quasi-isomorphism from the all-orders bigraded Koszul complex to `ringFalseComplex`. -/
def allOrdersKoszulToRingFalse (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) :
    GComplex.Hom (allOrdersKoszul a tests) (ringFalseComplex a tests) :=
  (baseColimitToRingFalse a tests htest).comp (allOrdersKoszulProject a tests)

/-- S3-19 all-orders Koszul discreteness (before first-jet localization):
`allOrdersKoszulToRingFalse` is a quasi-isomorphism (X l.6147–6163). -/
theorem allOrdersKoszulToRingFalse_quasiIso (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests) :
    (allOrdersKoszulToRingFalse a tests htest).QuasiIso :=
  GComplex.Hom.QuasiIso.comp (baseColimitToRingFalse_quasiIso a tests htest)
    (allOrdersKoszulProject_quasiIso a tests)

theorem allOrdersKoszul_Hδ_eq_bot (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) {m : ℤ} (hm : m ≠ 0) :
    (allOrdersKoszul a tests).Hδ m = ⊥ :=
  (allOrdersKoszulToRingFalse_quasiIso a tests htest).Hδ_eq_bot
    (GComplex.ofOrderGrading_Hδ_eq_bot _ _ hm)

theorem allOrdersKoszul_Hδ_zero_eq_top (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests) :
    (allOrdersKoszul a tests).Hδ 0 = ⊤ :=
  GComplex.Hδ_zero_eq_top_of_ne_zero fun _ hm => allOrdersKoszul_Hδ_eq_bot a tests htest hm

theorem allOrdersKoszul_cohGE (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) :
    (allOrdersKoszul a tests).CohGE 0 :=
  fun _ hm => allOrdersKoszul_Hδ_eq_bot a tests htest (ne_of_lt hm)

/-- `H^0_δ ≃ MatchedArcs.Ring a tests false` for the all-orders Koszul complex (X l.6147–6163). -/
def allOrdersKoszulCohomologyEquiv (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (htest : exteriorMinorTest a ∈ ordinary tests) :
    (allOrdersKoszul a tests).H ≃ₗ[k] Ring a tests false :=
  (LinearEquiv.ofBijective (allOrdersKoszulToRingFalse a tests htest).mapH
    (allOrdersKoszulToRingFalse_quasiIso a tests htest)).trans
    (GComplex.ofOrderGradingClassEquiv (presentation a tests false).homogeneousPart
      (presentation a tests false).homogeneousPart_isInternal).symm

/-! ### Survival under localization at the four first jets `polygonCoeff _ _ _ j 1` -/

/-- The order-1 polynomial in `A₀[s₁]` representing `polygonCoeff a tests false j 1`. -/
def firstJetPoly (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (j : Fin 4) :
    MvPolynomial (Fin 4 × Fin 1) (OrderZeroRing a tests) :=
  solvedToFree a tests 1 (ambientToSolved a tests 1 (X (.inr j, Fin.last 0)))

theorem firstJetPoly_mem (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (j : Fin 4) :
    firstJetPoly a tests j ∈ freeFinGrade a tests 1 1 := by
  have hX : IsWeightedHomogeneous (ambientWeight 1)
      (X (.inr j, Fin.last 0) : PolyAmbient tests 1) (1 : ℤ) := by
    simpa [ambientWeight] using
      isWeightedHomogeneous_X (R := AmbientZero tests) (ambientWeight 1) (.inr j, Fin.last 0)
  exact solvedToFree_weight a tests 1 (ambientToSolved_weight a tests 1 hX)

/-- The product of the four order-1 first-jet polynomials in `A₀[s₁]` (weight `4`). -/
def firstJetProdPoly (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    MvPolynomial (Fin 4 × Fin 1) (OrderZeroRing a tests) :=
  ∏ j : Fin 4, firstJetPoly a tests j

theorem firstJetProdPoly_mem (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    firstJetProdPoly a tests ∈ freeFinGrade a tests 1 4 := by
  rw [firstJetProdPoly, Fin.prod_univ_four]
  have h01 := (firstJetPoly_mem a tests 0).mul (firstJetPoly_mem a tests 1)
  have h012 := h01.mul (firstJetPoly_mem a tests 2)
  simpa [freeFinGrade] using h012.mul (firstJetPoly_mem a tests 3)

theorem freeFinToAll_firstJetProdPoly (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests) :
    letI := ringFalseAlgebra a tests
    freeFinToAll a tests 1 (firstJetProdPoly a tests) =
      ringFalseEquiv a tests htest (firstJetProduct a tests) := by
  let _ := ringFalseAlgebra a tests
  rw [firstJetProdPoly, firstJetProduct, map_prod, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  change freeFinToAll a tests 1 (firstJetPoly a tests j) =
    (freeAllPoint a tests htest).eval (presentation a tests false)
      ((presentation a tests false).read (X (.inr j)) 1)
  rw [ArcPresentation.Point.eval_read]
  simp [freeAllPoint, solveCoordAll, firstJetPoly]

/-- First-jet product lifted into `A₀[s₁, …, s_{r+1}]` (weight `4`). -/
def firstJetProdAt (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (r : ℕ) :
    MvPolynomial (Fin 4 × Fin (r + 1)) (OrderZeroRing a tests) :=
  rename (Prod.map id (Fin.castLE (Nat.succ_le_succ (Nat.zero_le r)))) (firstJetProdPoly a tests)

theorem firstJetProdAt_mem (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (r : ℕ) :
    firstJetProdAt a tests r ∈ freeFinGrade a tests (r + 1) 4 :=
  rename_isWeightedHomogeneous (fun _ => rfl) (firstJetProdPoly_mem a tests)

private theorem firstJetProdAt_trans (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    {r s : ℕ} (h : r ≤ s) :
    rename (Prod.map id (Fin.castLE (Nat.succ_le_succ h))) (firstJetProdAt a tests r) =
      firstJetProdAt a tests s := by
  rw [firstJetProdAt, firstJetProdAt, rename_rename]
  rfl

/-- Multiplication by the first-jet product on stage `r` of `directedKoszul`. -/
def mulByFirstJetStage (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) (r : ℕ) :
    GComplex.Hom ((finiteOrderKoszul a tests (r + 1)).orderShift 4)
      (finiteOrderKoszul a tests (r + 1)) := by
  let _ := freeFinGradedAlgebra a tests (r + 1)
  let μFree := GComplex.mulByHom (MvPolynomial (Fin 4 × Fin (r + 1)) (OrderZeroRing a tests))
    (freeFinGrade a tests (r + 1)) 4 (firstJetProdAt a tests r) (firstJetProdAt_mem a tests r)
  exact
    { f := TensorProduct.map μFree.f LinearMap.id
      comm := (μFree.tensorMap (GComplex.Hom.id (ordersKoszul k (r + 1)))).comm
      deg_le := fun h q z hz => by
        refine (GComplex.tensorDeg_le (freeOrderComplex a tests (r + 1)) (ordersKoszul k (r + 1))
          (S := ((finiteOrderKoszul a tests (r + 1)).deg h q).comap
            (TensorProduct.map μFree.f LinearMap.id)) ?_) hz
        intro a0 b0 p y hp hy
        change μFree.f p ⊗ₜ[k] y ∈ (finiteOrderKoszul a tests (r + 1)).deg h q
        have hμ : μFree.f p ∈ (freeOrderComplex a tests (r + 1)).deg (a0 - 8) (b0 + 8) := by
          refine μFree.deg_le (a0 - 8) (b0 + 8) ?_
          change p ∈ (freeOrderComplex a tests (r + 1)).deg (a0 - 8 + 2 * 4) (b0 + 8 - 2 * 4)
          rwa [show a0 - 8 + 2 * 4 = a0 by ring, show b0 + 8 - 2 * 4 = b0 by ring]
        exact GComplex.tmul_mem_tensorDeg _ _ hμ hy (by ring) (by ring) }

/-- Multiplication by the first-jet product on `allOrdersKoszul`. -/
def mulByFirstJetKoszul (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    GComplex.Hom ((allOrdersKoszul a tests).orderShift 4) (allOrdersKoszul a tests) :=
  DirectedComplex.mapColimitShift (directedKoszul a tests) (directedKoszul a tests) 4
    (mulByFirstJetStage a tests) fun r s h z => by
      suffices heq : (mulByFirstJetStage a tests s).f ∘ₗ
            ((directedKoszul a tests).transition r s h).f =
          ((directedKoszul a tests).transition r s h).f ∘ₗ (mulByFirstJetStage a tests r).f from
        LinearMap.congr_fun heq z
      refine TensorProduct.ext' fun p y => ?_
      change (rename (Prod.map id (Fin.castLE (Nat.succ_le_succ h))) p * firstJetProdAt a tests s)
          ⊗ₜ[k] (ordersKoszulTrans k (Nat.succ_le_succ h)).f y =
        rename (Prod.map id (Fin.castLE (Nat.succ_le_succ h))) (p * firstJetProdAt a tests r)
          ⊗ₜ[k] (ordersKoszulTrans k (Nat.succ_le_succ h)).f y
      rw [map_mul, firstJetProdAt_trans a tests h]

theorem firstJetProduct_mem_homogeneousPart (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    firstJetProduct a tests ∈ (presentation a tests false).homogeneousPart 4 := by
  let _ := (presentation a tests false).gradedAlgebra
  rw [firstJetProduct, Fin.prod_univ_four]
  have h01 := SetLike.mul_mem_graded
    ((presentation a tests false).read_mem_homogeneousPart (polygon 0) 1)
    ((presentation a tests false).read_mem_homogeneousPart (polygon 1) 1)
  have h012 := SetLike.mul_mem_graded h01
    ((presentation a tests false).read_mem_homogeneousPart (polygon 2) 1)
  simpa [polygonCoeff] using SetLike.mul_mem_graded h012
    ((presentation a tests false).read_mem_homogeneousPart (polygon 3) 1)

/-- Multiplication by `firstJetProduct a tests` on `ringFalseComplex a tests`. -/
def mulByFirstJetRingFalse (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    GComplex.Hom ((ringFalseComplex a tests).orderShift 4) (ringFalseComplex a tests) :=
  letI := (presentation a tests false).gradedAlgebra
  GComplex.mulByHom (Ring a tests false) (presentation a tests false).homogeneousPart 4
    (firstJetProduct a tests) (firstJetProduct_mem_homogeneousPart a tests)

theorem allOrdersKoszulToRingFalse_mulByFirstJet (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests)
    (z : (allOrdersKoszul a tests).V) :
    (allOrdersKoszulToRingFalse a tests htest).f ((mulByFirstJetKoszul a tests).f z) =
      (mulByFirstJetRingFalse a tests).f ((allOrdersKoszulToRingFalse a tests htest).f z) := by
  let _ := ringFalseAlgebra a tests
  obtain ⟨r, w, rfl⟩ := DirectedComplex.exists_intoColimit (directedKoszul a tests) z
  have h1 : (mulByFirstJetKoszul a tests).f (((directedKoszul a tests).intoColimit r).f w) =
      ((directedKoszul a tests).intoColimit r).f ((mulByFirstJetStage a tests r).f w) :=
    DirectedComplex.mapColimitShift_incl _ _ _ _ _ r w
  rw [h1]
  have h2 (u : (finiteOrderKoszul a tests (r + 1)).V) :
      (allOrdersKoszulToRingFalse a tests htest).f
          (((directedKoszul a tests).intoColimit r).f u) =
        (baseToRingFalseStage a tests htest r).f
          ((finiteOrderKoszulRetract a tests (r + 1)).project.f u) := by
    change (baseColimitToRingFalse a tests htest).f
        ((allOrdersKoszulProject a tests).f (((directedKoszul a tests).intoColimit r).f u)) = _
    rw [allOrdersKoszulProject, DirectedComplex.mapColimit_incl, baseColimitToRingFalse_incl]
  rw [h2, h2]
  suffices heq : (baseToRingFalseStage a tests htest r).f ∘ₗ
        (finiteOrderKoszulRetract a tests (r + 1)).project.f ∘ₗ
        (mulByFirstJetStage a tests r).f =
      (mulByFirstJetRingFalse a tests).f ∘ₗ
        (baseToRingFalseStage a tests htest r).f ∘ₗ
        (finiteOrderKoszulRetract a tests (r + 1)).project.f from
    LinearMap.congr_fun heq w
  refine TensorProduct.ext' fun p y => ?_
  let c : k := (ordersKoszulRetract k (r + 1)).project.f y
  change freeAllToRingFalse a tests (freeFinToAll a tests (r + 1)
      (c • (p * firstJetProdAt a tests r))) =
    freeAllToRingFalse a tests (freeFinToAll a tests (r + 1) (c • p)) * firstJetProduct a tests
  have hpi : freeAllToRingFalse a tests (freeFinToAll a tests (r + 1) (firstJetProdAt a tests r)) =
      firstJetProduct a tests := by
    rw [firstJetProdAt, freeFinToAll_castLE, freeFinToAll_firstJetProdPoly a tests htest]
    exact (ringFalseEquiv a tests htest).symm_apply_apply _
  rw [← smul_mul_assoc, map_mul, map_mul, hpi]

/-- The localized all-orders bigraded Koszul complex inverting the four first-jet polygon
coefficients `polygonCoeff a tests false j 1` (X l.6157–6163, 6421–6445). -/
@[expose, reducible] def localizedAllOrdersKoszul (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) : GComplex k :=
  (GComplex.mulTelescope (allOrdersKoszul a tests) 4 (mulByFirstJetKoszul a tests)).colimit

/-- Zero-differential order-graded complex of `MatchedArcs.Ring a tests true`. -/
@[expose, reducible] def ringTrueComplex (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) : GComplex k :=
  GComplex.ofOrderGrading (presentation a tests true).homogeneousPart
    (presentation a tests true).homogeneousPart_isInternal

private theorem toFinal_mk_var (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (v : (presentation a tests false).Variable) :
    toFinal a tests
      (Ideal.Quotient.mkₐ k (Ideal.span (presentation a tests false).relations) (X v)) ∈
      (presentation a tests true).homogeneousPart ((presentation a tests false).weight v) := by
  let P0 := presentation a tests false
  let P1 := presentation a tests true
  rcases v with ⟨c, n⟩ | (u | u)
  · have hEq : toFinal a tests (Ideal.Quotient.mkₐ k (Ideal.span P0.relations) (X (.inl (c, n)))) =
        P1.read (X c) n := by
      rw [toFinal, ArcPresentation.Point.eval_mk, aeval_X]
      simp [ArcPresentation.Point.evalVar, ArcPresentation.Point.ofHom, ArcPresentation.read,
        ArcPresentation.coeff, ArcPresentation.series, P1]
    rw [hEq]
    exact P1.read_mem_homogeneousPart (X c) n
  · have hEq : toFinal a tests
        (Ideal.Quotient.mkₐ k (Ideal.span P0.relations) (X (.inr (.inl u)))) =
        Ideal.Quotient.mkₐ k (Ideal.span P1.relations) (X (.inr (.inl ⟨u.val, u.property⟩))) := by
      rw [toFinal, ArcPresentation.Point.eval_mk, aeval_X]
      rfl
    rw [hEq]
    exact Submodule.mem_map.mpr ⟨X (.inr (.inl ⟨u.val, u.property⟩)),
      isWeightedHomogeneous_X k P1.weight (.inr (.inl ⟨u.val, u.property⟩)), rfl⟩
  · exact False.elim u.property

private theorem toFinal_mem_homogeneousPart (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) {w : ℤ} {x : Ring a tests false}
    (hx : x ∈ (presentation a tests false).homogeneousPart w) :
    toFinal a tests x ∈ (presentation a tests true).homogeneousPart w := by
  let P0 := presentation a tests false
  let P1 := presentation a tests true
  let _ := P1.gradedAlgebra
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
  change toFinal a tests (Ideal.Quotient.mkₐ k (Ideal.span P0.relations) f) ∈ P1.homogeneousPart w
  refine IsWeightedHomogeneous.induction_on
    (motive := fun q _ => toFinal a tests (Ideal.Quotient.mkₐ k (Ideal.span P0.relations) q) ∈
      P1.homogeneousPart w) ?_ ?_ ?_ hf
  · rw [map_zero, map_zero]; exact zero_mem _
  · intro p q _ _ hp hq; rw [map_add, map_add]; exact add_mem hp hq
  · intro d r hd
    rw [monomial_eq, map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      AlgHom.commutes, Finsupp.prod, map_prod, map_prod]
    have hprod : (∏ v ∈ d.support,
        toFinal a tests (Ideal.Quotient.mkₐ k (Ideal.span P0.relations) (X v ^ d v))) ∈
        P1.homogeneousPart w := by
      rw [← hd, Finsupp.weight_apply, Finsupp.sum]
      have hterm (v : P0.Variable) :
          toFinal a tests (Ideal.Quotient.mkₐ k (Ideal.span P0.relations) (X v ^ d v)) =
            (toFinal a tests (Ideal.Quotient.mkₐ k (Ideal.span P0.relations) (X v))) ^ d v := by
        rw [map_pow, map_pow]
      simp_rw [hterm]
      simpa [Finsupp.prod] using
        SetLike.prod_pow_mem_graded P1.homogeneousPart P0.weight
          (fun v : P0.Variable =>
            toFinal a tests (Ideal.Quotient.mkₐ k (Ideal.span P0.relations) (X v)))
          d fun v _ => toFinal_mk_var a tests v
    simpa [zero_add] using
      SetLike.mul_mem_graded (SetLike.algebraMap_mem_graded P1.homogeneousPart r) hprod

/-- The explicit inverse of `toFinal a tests (firstJetProduct a tests)` in `Ring a tests true`,
homogeneous of weight `-4`. -/
def firstJetProductInv (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    Ring a tests true :=
  ∏ j : Fin 4, Ideal.Quotient.mkₐ k (Ideal.span (presentation a tests true).relations)
    (X (.inr (.inr ⟨polygon j, by simp [presentation]⟩)))

theorem toFinal_firstJetProduct_mul_inv (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    toFinal a tests (firstJetProduct a tests) * firstJetProductInv a tests = 1 := by
  rw [firstJetProduct, firstJetProductInv, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [toFinal_polygonCoeff]
  let P1 := presentation a tests true
  let dj : P1.first := ⟨polygon j, by simp [P1, presentation]⟩
  apply sub_eq_zero.mp
  change P1.read dj.val 1 * Ideal.Quotient.mkₐ k (Ideal.span P1.relations) (X (.inr (.inr dj))) -
    1 = 0
  rw [ArcPresentation.read, ← map_mul, ← map_one (Ideal.Quotient.mkₐ k (Ideal.span P1.relations)),
    ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨dj, rfl⟩))

theorem firstJetProductInv_mem_homogeneousPart (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    firstJetProductInv a tests ∈ (presentation a tests true).homogeneousPart (-4) := by
  let P1 := presentation a tests true
  let _ := P1.gradedAlgebra
  have h1 (j : Fin 4) :
      Ideal.Quotient.mkₐ k (Ideal.span P1.relations)
        (X (.inr (.inr ⟨polygon j, by simp [P1, presentation]⟩))) ∈ P1.homogeneousPart (-1) :=
    Submodule.mem_map.mpr ⟨X (.inr (.inr ⟨polygon j, by simp [P1, presentation]⟩)),
      isWeightedHomogeneous_X k P1.weight _, rfl⟩
  rw [firstJetProductInv, Fin.prod_univ_four]
  have h01 := SetLike.mul_mem_graded (h1 0) (h1 1)
  have h012 := SetLike.mul_mem_graded h01 (h1 2)
  simpa using SetLike.mul_mem_graded h012 (h1 3)

/-- Stage-`r` map from the multiplication telescope of `ringFalseComplex` to `ringTrueComplex`. -/
def telescopeStageToRingTrue (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (r : ℕ) :
    GComplex.Hom ((ringFalseComplex a tests).orderShift (-4 * (r : ℤ)))
      (ringTrueComplex a tests) where
  f := LinearMap.mulRight k (firstJetProductInv a tests ^ r) ∘ₗ (toFinal a tests).toLinearMap
  comm := LinearMap.ext fun _ => by
    change toFinal a tests (0 : Ring a tests false) * firstJetProductInv a tests ^ r =
      (0 : Ring a tests true)
    rw [map_zero, zero_mul]
  deg_le h q x hx := by
    let P1 := presentation a tests true
    let _ := P1.gradedAlgebra
    change toFinal a tests x * firstJetProductInv a tests ^ r ∈ orderDeg P1.homogeneousPart h q
    change x ∈ orderDeg (presentation a tests false).homogeneousPart
      (h + 2 * (-4 * (r : ℤ))) (q - 2 * (-4 * (r : ℤ))) at hx
    unfold orderDeg at hx ⊢
    split at hx
    · rename_i hcond
      have hcond' : h = -2 * (q / 2) ∧ q = 2 * (q / 2) := by omega
      rw [ite_eq_left hcond']
      have htx : toFinal a tests x ∈ P1.homogeneousPart ((q - 2 * (-4 * (r : ℤ))) / 2) :=
        toFinal_mem_homogeneousPart a tests hx
      have hinv : firstJetProductInv a tests ^ r ∈ P1.homogeneousPart (-4 * (r : ℤ)) := by
        simpa [nsmul_eq_mul, mul_comm] using
          SetLike.pow_mem_graded r (firstJetProductInv_mem_homogeneousPart a tests)
      have hmul := SetLike.mul_mem_graded htx hinv
      have hdeg : (q - 2 * (-4 * (r : ℤ))) / 2 + -4 * (r : ℤ) = q / 2 := by omega
      rwa [hdeg] at hmul
    · rw [(Submodule.mem_bot k).mp hx, map_zero, zero_mul]
      exact zero_mem _

/-- Identification of the multiplication telescope of `ringFalseComplex` with `ringTrueComplex`. -/
def telescopeToRingTrue (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k)) :
    GComplex.Hom
      (GComplex.mulTelescope (ringFalseComplex a tests) 4 (mulByFirstJetRingFalse a tests)).colimit
      (ringTrueComplex a tests) :=
  DirectedComplex.liftColimit _ (ringTrueComplex a tests) (telescopeStageToRingTrue a tests)
    (fun r s h x => by
      have hpow : ∀ (n : ℕ) (y : Ring a tests false),
          (((mulByFirstJetRingFalse a tests).f : Module.End k (Ring a tests false)) ^ n :
            Module.End k (Ring a tests false)) y = y * firstJetProduct a tests ^ n := by
        intro n
        induction n with
        | zero => intro y; simp
        | succ n ih =>
          intro y
          rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih]
          change (y * firstJetProduct a tests ^ n) * firstJetProduct a tests =
            y * firstJetProduct a tests ^ (n + 1)
          rw [pow_succ, mul_assoc]
      let y : Ring a tests false := x
      change toFinal a tests
          ((((mulByFirstJetRingFalse a tests).f : Module.End k (Ring a tests false)) ^ (s - r) :
            Module.End k (Ring a tests false)) y) * firstJetProductInv a tests ^ s =
        toFinal a tests y * firstJetProductInv a tests ^ r
      rw [hpow, map_mul, map_pow]
      have hinv_split : firstJetProductInv a tests ^ s =
          firstJetProductInv a tests ^ (s - r) * firstJetProductInv a tests ^ r := by
        rw [← pow_add, Nat.sub_add_cancel h]
      rw [hinv_split]
      calc toFinal a tests y * toFinal a tests (firstJetProduct a tests) ^ (s - r) *
            (firstJetProductInv a tests ^ (s - r) * firstJetProductInv a tests ^ r)
          = toFinal a tests y *
              (toFinal a tests (firstJetProduct a tests) * firstJetProductInv a tests) ^ (s - r) *
              firstJetProductInv a tests ^ r := by rw [mul_pow]; ring
        _ = toFinal a tests y * firstJetProductInv a tests ^ r := by
            rw [toFinal_firstJetProduct_mul_inv, one_pow, mul_one])

theorem telescopeToRingTrue_incl (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (r : ℕ) (x : Ring a tests false) :
    (telescopeToRingTrue a tests).f
        (((GComplex.mulTelescope (ringFalseComplex a tests) 4
          (mulByFirstJetRingFalse a tests)).intoColimit r).f x) =
      toFinal a tests x * firstJetProductInv a tests ^ r := by
  dsimp only [telescopeToRingTrue]
  exact DirectedComplex.liftColimit_incl
    (GComplex.mulTelescope (ringFalseComplex a tests) 4 (mulByFirstJetRingFalse a tests))
    (ringTrueComplex a tests) (telescopeStageToRingTrue a tests) _ r x

theorem telescopeToRingTrue_bijective (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    Function.Bijective (telescopeToRingTrue a tests).f := by
  let _ := ringTrueAlgebra a tests
  have _ : IsLocalization.Away (firstJetProduct a tests) (Ring a tests true) :=
    ringTrue_isLocalization a tests
  have hpow : ∀ (n : ℕ) (y : Ring a tests false),
      (((mulByFirstJetRingFalse a tests).f : Module.End k (Ring a tests false)) ^ n :
        Module.End k (Ring a tests false)) y = y * firstJetProduct a tests ^ n := by
    intro n
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih]
      change (y * firstJetProduct a tests ^ n) * firstJetProduct a tests =
        y * firstJetProduct a tests ^ (n + 1)
      rw [pow_succ, mul_assoc]
  constructor
  · intro z1 z2 hz
    suffices h0 : ∀ z, (telescopeToRingTrue a tests).f z = 0 → z = 0 from
      sub_eq_zero.mp (h0 (z1 - z2) (by rw [map_sub, hz, sub_self]))
    intro z h0
    obtain ⟨r, x, rfl⟩ := DirectedComplex.exists_intoColimit _ z
    have h0' : toFinal a tests x * firstJetProductInv a tests ^ r = 0 :=
      (telescopeToRingTrue_incl a tests r x).symm.trans h0
    have htf : toFinal a tests x = 0 := by
      have hm := congrArg (· * toFinal a tests (firstJetProduct a tests) ^ r) h0'
      rw [zero_mul] at hm
      calc toFinal a tests x
          = toFinal a tests x *
              (toFinal a tests (firstJetProduct a tests) * firstJetProductInv a tests) ^ r := by
            rw [toFinal_firstJetProduct_mul_inv, one_pow, mul_one]
        _ = toFinal a tests x * firstJetProductInv a tests ^ r *
              toFinal a tests (firstJetProduct a tests) ^ r := by rw [mul_pow]; ring
        _ = 0 := hm
    have hker := (IsLocalization.map_eq_zero_iff (Submonoid.powers (firstJetProduct a tests))
      (Ring a tests true) x).mp htf
    rcases hker with ⟨⟨_, t, rfl⟩, ht⟩
    rw [DirectedComplex.intoColimit_eq_zero_iff]
    refine ⟨r + t, Nat.le_add_right r t, ?_⟩
    let x' : Ring a tests false := x
    change (((mulByFirstJetRingFalse a tests).f : Module.End k (Ring a tests false)) ^
      (r + t - r) : Module.End k (Ring a tests false)) x' = 0
    rw [hpow, Nat.add_sub_cancel_left, mul_comm]
    exact ht
  · intro y
    obtain ⟨⟨x, ⟨_, r, rfl⟩⟩, hxy⟩ :=
      IsLocalization.surj (Submonoid.powers (firstJetProduct a tests)) y
    refine ⟨((GComplex.mulTelescope (ringFalseComplex a tests) 4
      (mulByFirstJetRingFalse a tests)).intoColimit r).f x, ?_⟩
    rw [telescopeToRingTrue_incl]
    change y * toFinal a tests (firstJetProduct a tests ^ r) = toFinal a tests x at hxy
    rw [← hxy, map_pow]
    calc y * toFinal a tests (firstJetProduct a tests) ^ r * firstJetProductInv a tests ^ r
        = y * (toFinal a tests (firstJetProduct a tests) * firstJetProductInv a tests) ^ r := by
          rw [mul_pow, mul_assoc]
      _ = y := by rw [toFinal_firstJetProduct_mul_inv, one_pow, mul_one]

theorem telescopeToRingTrue_quasiIso (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) :
    (telescopeToRingTrue a tests).QuasiIso :=
  GComplex.Hom.quasiIso_of_bijective_of_d_zero _
    (DirectedComplex.colimit_d_eq_zero _ fun _ => rfl) rfl
    (telescopeToRingTrue_bijective a tests)

/-- Quasi-isomorphism from the first-jet localized all-orders bigraded Koszul complex to
`ringTrueComplex` (S3-19 localization survival, X l.6157–6163, 6421–6445). -/
def localizedAllOrdersKoszulToRingTrue (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests) :
    GComplex.Hom (localizedAllOrdersKoszul a tests) (ringTrueComplex a tests) :=
  (telescopeToRingTrue a tests).comp
    (GComplex.mulTelescopeMap 4 (mulByFirstJetKoszul a tests) (mulByFirstJetRingFalse a tests)
      (allOrdersKoszulToRingFalse a tests htest)
      (allOrdersKoszulToRingFalse_mulByFirstJet a tests htest))

/-- S3-19 all-orders bigraded Koszul discreteness survives localization at the four first jets
`polygonCoeff a tests false j 1` (X l.6157–6163, 6421–6445). -/
theorem localizedAllOrdersKoszulToRingTrue_quasiIso (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests) :
    (localizedAllOrdersKoszulToRingTrue a tests htest).QuasiIso :=
  GComplex.Hom.QuasiIso.comp (telescopeToRingTrue_quasiIso a tests)
    (GComplex.mulTelescopeMap_quasiIso 4 _ _ _ _
      (allOrdersKoszulToRingFalse_quasiIso a tests htest))

theorem localizedAllOrdersKoszul_Hδ_eq_bot (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests)
    {m : ℤ} (hm : m ≠ 0) :
    (localizedAllOrdersKoszul a tests).Hδ m = ⊥ :=
  (localizedAllOrdersKoszulToRingTrue_quasiIso a tests htest).Hδ_eq_bot
    (GComplex.ofOrderGrading_Hδ_eq_bot _ _ hm)

theorem localizedAllOrdersKoszul_Hδ_zero_eq_top (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests) :
    (localizedAllOrdersKoszul a tests).Hδ 0 = ⊤ :=
  GComplex.Hδ_zero_eq_top_of_ne_zero fun _ hm =>
    localizedAllOrdersKoszul_Hδ_eq_bot a tests htest hm

theorem localizedAllOrdersKoszul_cohGE (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests) :
    (localizedAllOrdersKoszul a tests).CohGE 0 :=
  fun _ hm => localizedAllOrdersKoszul_Hδ_eq_bot a tests htest (ne_of_lt hm)

/-- `H^0_δ ≃ MatchedArcs.Ring a tests true` for the first-jet localized all-orders Koszul complex
(X l.6157–6163, 6421–6445). -/
def localizedAllOrdersKoszulCohomologyEquiv (a : ActiveData k)
    (tests : Set (MvPolynomial Coordinate k)) (htest : exteriorMinorTest a ∈ ordinary tests) :
    (localizedAllOrdersKoszul a tests).H ≃ₗ[k] Ring a tests true :=
  (LinearEquiv.ofBijective (localizedAllOrdersKoszulToRingTrue a tests htest).mapH
    (localizedAllOrdersKoszulToRingTrue_quasiIso a tests htest)).trans
    (GComplex.ofOrderGradingClassEquiv (presentation a tests true).homogeneousPart
      (presentation a tests true).homogeneousPart_isInternal).symm

end ExoticS4.Handles.MatchedArcs
