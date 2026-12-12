module

public import ExoticS4.Lib.Algebra.AdNilpotentOre.Localization

/-!
# Module localization and the left/right comparison

Given a ring, a submonoid and the stated local nilpotence hypotheses, these are
algebraic localization results relevant to F 3155–3179. The geometric morphism
telescopes and cap Kan extension remain separate constructions.
-/

@[expose] public noncomputable section

namespace ExoticS4.AdNilpotentOre

open scoped OreLocalization

/-! ### Section 7: Universal property of module localization & bimodule left/right equivalence -/

section ModuleUniversalProperty

variable {R : Type*} [Ring R] (S : Submonoid R) [OreLocalization.OreSet S]

/-- Universal property of Ore localization for left `R`-modules: if every `s : S` acts
bijectively on `N`, then any `R`-linear map `f : M →ₗ[R] N` lifts to an `R`-linear map
`M[S⁻¹] →ₗ[R] N` sending `m /ₒ s ↦ (s • ·)⁻¹ (f m)`. -/
def liftModule {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (hN : ∀ s : S, Function.Bijective (fun n : N => (s : R) • n)) (f : M →ₗ[R] N) :
    M[S⁻¹] →ₗ[R] N := by
  let invS : S → (N → N) := fun s => (Equiv.ofBijective _ (hN s)).symm
  have hS_inv : ∀ (s : S) (n : N), (s : R) • invS s n = n :=
    fun s n => (Equiv.ofBijective _ (hN s)).apply_symm_apply n
  have hS_inj : ∀ s : S, Function.Injective (fun n : N => (s : R) • n) :=
    fun s => (hN s).injective
  refine
    { toFun :=
        OreLocalization.liftExpand (fun m s => invS s (f m)) fun m t s ht => by
          apply hS_inj ⟨t * (s : R), ht⟩
          change (t * (s : R)) • invS s (f m) =
            (t * (s : R)) • invS ⟨t * (s : R), ht⟩ (f (t • m))
          rw [mul_smul, hS_inv, hS_inv ⟨t * (s : R), ht⟩, map_smul]
      map_add' := fun x y => by
        induction x with | _ m₁ s₁
        induction y with | _ m₂ s₂
        rcases OreLocalization.oreDivAddChar' m₁ m₂ s₁ s₂ with ⟨r'', s'', h, hadd⟩
        rw [hadd, OreLocalization.liftExpand_of, OreLocalization.liftExpand_of,
          OreLocalization.liftExpand_of]
        apply hS_inj (s'' * s₁)
        dsimp only
        rw [hS_inv (s'' * s₁), smul_add, map_add, Submonoid.smul_def, map_smul, map_smul,
          Submonoid.coe_mul, mul_smul, hS_inv s₁, h, mul_smul, hS_inv s₂]
      map_smul' := fun r x => by
        induction x with | _ m s
        rw [RingHom.id_apply, ← OreLocalization.oreDiv_one_smul]
        rcases OreLocalization.oreDivSMulChar' r m 1 s with ⟨r', s', h, hsmul⟩
        rw [hsmul, mul_one, OreLocalization.liftExpand_of, OreLocalization.liftExpand_of]
        apply hS_inj s'
        dsimp only
        rw [hS_inv s', ← mul_smul, h, mul_smul, hS_inv s, map_smul] }

lemma liftModule_smul_apply {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (hN : ∀ s : S, Function.Bijective (fun n : N => (s : R) • n)) (f : M →ₗ[R] N)
    (m : M) (s : S) :
    (s : R) • liftModule S hN f (m /ₒ s) = f m :=
  (Equiv.ofBijective _ (hN s)).apply_symm_apply (f m)

@[simp]
lemma liftModule_oreDiv_one {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (hN : ∀ s : S, Function.Bijective (fun n : N => (s : R) • n)) (f : M →ₗ[R] N) (m : M) :
    liftModule S hN f (m /ₒ (1 : S)) = f m := by
  have h := liftModule_smul_apply S hN f m 1
  simpa using h

/-- Uniqueness of the universal lift `liftModule`. -/
theorem liftModule_unique {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (hN : ∀ s : S, Function.Bijective (fun n : N => (s : R) • n)) (f : M →ₗ[R] N)
    (φ : M[S⁻¹] →ₗ[R] N) (hφ : ∀ m : M, φ (m /ₒ (1 : S)) = f m) :
    φ = liftModule S hN f := by
  ext x
  induction x with | _ m s
  apply (hN s).injective
  change (s : R) • φ (m /ₒ s) = (s : R) • liftModule S hN f (m /ₒ s)
  rw [← map_smul, ← OreLocalization.oreDiv_one_smul, OreLocalization.smul_cancel,
    hφ m, liftModule_smul_apply]

/-- On `M[S⁻¹]`, every `s : S` acts bijectively on the left. -/
lemma bijective_smul_oreLocalization {M : Type*} [AddCommGroup M] [Module R M] (s : S) :
    Function.Bijective (fun x : M[S⁻¹] => (s : R) • x) := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h1 := congrArg (fun z : M[S⁻¹] => ((1 : R) /ₒ s) • z) hxy
    simp only [← OreLocalization.oreDiv_one_smul, ← mul_smul] at h1
    have hinv : ((1 : R) /ₒ s) * ((s : R) /ₒ (1 : S)) = 1 :=
      OreLocalization.mul_inv 1 s
    simpa [hinv] using h1
  · intro x
    refine ⟨((1 : R) /ₒ s) • x, ?_⟩
    dsimp only
    rw [← OreLocalization.oreDiv_one_smul, ← mul_smul]
    have hinv : ((s : R) /ₒ (1 : S)) * ((1 : R) /ₒ s) = 1 := OreLocalization.mul_inv s 1
    rw [hinv, one_smul]

end ModuleUniversalProperty

section BimoduleLocalizationEquiv

variable {R : Type*} [Ring R]

/-- Right multiplication by `r : R` on an `(R, R)`-bimodule `M`, viewed as a left `R`-linear map.
-/
def rightMulLinear (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] (r : R) : M →ₗ[R] M where
  toFun m := MulOpposite.op r • m
  map_add' _ _ := smul_add _ _ _
  map_smul' a m := by
    simp only [RingHom.id_apply]
    exact (smul_comm a (MulOpposite.op r) m).symm

/-- Left multiplication by `r : R` on an `(R, R)`-bimodule `M`, viewed as an `Rᵐᵒᵖ`-linear map. -/
def leftMulLinear (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M]
    [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] (r : R) : M →ₗ[Rᵐᵒᵖ] M where
  toFun m := r • m
  map_add' _ _ := smul_add _ _ _
  map_smul' a m := by
    simp only [RingHom.id_apply]
    exact smul_comm r a m

/-- The natural right `R`-module structure (`Module Rᵐᵒᵖ`) on the left Ore localization `M[S⁻¹]`
of an `(R, R)`-bimodule `M`, defined via `op r • (m /ₒ s) = (op r • m) /ₒ s`. -/
@[instance_reducible]
def rightModuleOnLeftLoc (S : Submonoid R) [OreLocalization.OreSet S]
    (M : Type*) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    Module Rᵐᵒᵖ M[S⁻¹] where
  smul r x := mapLinear S (rightMulLinear R M r.unop) x
  one_smul x := by
    induction x with | _ m s
    change mapLinear S (rightMulLinear R M (1 : Rᵐᵒᵖ).unop) (m /ₒ s) = m /ₒ s
    simp [rightMulLinear]
  mul_smul r₁ r₂ x := by
    induction x with | _ m s
    change mapLinear S (rightMulLinear R M (r₁ * r₂).unop) (m /ₒ s) =
      mapLinear S (rightMulLinear R M r₁.unop)
        (mapLinear S (rightMulLinear R M r₂.unop) (m /ₒ s))
    simp [rightMulLinear, mul_smul]
  smul_zero r := map_zero _
  smul_add r x y := map_add _ x y
  add_smul r₁ r₂ x := by
    induction x with | _ m s
    change mapLinear S (rightMulLinear R M (r₁ + r₂).unop) (m /ₒ s) =
      mapLinear S (rightMulLinear R M r₁.unop) (m /ₒ s) +
        mapLinear S (rightMulLinear R M r₂.unop) (m /ₒ s)
    simp [rightMulLinear, add_smul]
  zero_smul x := by
    induction x with | _ m s
    change mapLinear S (rightMulLinear R M (0 : Rᵐᵒᵖ).unop) (m /ₒ s) = 0
    simp [rightMulLinear]

/-- The natural left `R`-module structure (`Module R`) on the right Ore localization
`OreLocalization S.op M` of an `(R, R)`-bimodule `M`, defined via `r • (m /ₒ s) = (r • m) /ₒ s`.
-/
@[instance_reducible]
def leftModuleOnRightLoc (S : Submonoid R) [OreLocalization.OreSet S.op]
    (M : Type*) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    Module R (OreLocalization S.op M) where
  smul r x := mapLinear S.op (leftMulLinear R M r) x
  one_smul x := by
    induction x with | _ m s
    change mapLinear S.op (leftMulLinear R M 1) (m /ₒ s) = m /ₒ s
    simp [leftMulLinear]
  mul_smul r₁ r₂ x := by
    induction x with | _ m s
    change mapLinear S.op (leftMulLinear R M (r₁ * r₂)) (m /ₒ s) =
      mapLinear S.op (leftMulLinear R M r₁) (mapLinear S.op (leftMulLinear R M r₂) (m /ₒ s))
    simp [leftMulLinear, mul_smul]
  smul_zero r := map_zero _
  smul_add r x y := map_add _ x y
  add_smul r₁ r₂ x := by
    induction x with | _ m s
    change mapLinear S.op (leftMulLinear R M (r₁ + r₂)) (m /ₒ s) =
      mapLinear S.op (leftMulLinear R M r₁) (m /ₒ s) +
        mapLinear S.op (leftMulLinear R M r₂) (m /ₒ s)
    simp [leftMulLinear, add_smul]
  zero_smul x := by
    induction x with | _ m s
    change mapLinear S.op (leftMulLinear R M 0) (m /ₒ s) = 0
    simp [leftMulLinear]

lemma smulCommClass_leftLoc (S : Submonoid R) [OreLocalization.OreSet S]
    (M : Type*) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    let _ : Module Rᵐᵒᵖ M[S⁻¹] := rightModuleOnLeftLoc S M
    SMulCommClass R Rᵐᵒᵖ M[S⁻¹] := by
  let _ : Module Rᵐᵒᵖ M[S⁻¹] := rightModuleOnLeftLoc S M
  refine ⟨fun r₁ r₂ x => ?_⟩
  change r₁ • mapLinear S (rightMulLinear R M r₂.unop) x =
    mapLinear S (rightMulLinear R M r₂.unop) (r₁ • x)
  rw [← OreLocalization.oreDiv_one_smul (r := r₁),
    ← OreLocalization.oreDiv_one_smul (r := r₁), map_smul]

lemma smulCommClass_rightLoc (S : Submonoid R) [OreLocalization.OreSet S.op]
    (M : Type*) [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M] :
    let _ : Module R (OreLocalization S.op M) := leftModuleOnRightLoc S M
    SMulCommClass R Rᵐᵒᵖ (OreLocalization S.op M) := by
  let _ : Module R (OreLocalization S.op M) := leftModuleOnRightLoc S M
  refine ⟨fun r₁ r₂ x => ?_⟩
  change mapLinear S.op (leftMulLinear R M r₁) (r₂ • x) =
    r₂ • mapLinear S.op (leftMulLinear R M r₁) x
  rw [← OreLocalization.oreDiv_one_smul (r := r₂),
    ← OreLocalization.oreDiv_one_smul (r := r₂), map_smul]

/-- If `s : R` commutes with every element of `S` and acts locally ad-nilpotently on `M`,
then `s` acts locally ad-nilpotently on the left localization `M[S⁻¹]`. -/
lemma isLocallyAdNilpotentOn_leftLoc (S : Submonoid R) [OreLocalization.OreSet S]
    {M : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    {s : R} (hcomm : ∀ t : S, Commute s (t : R)) (hs : IsLocallyAdNilpotentOn s M) :
    let _ : Module Rᵐᵒᵖ M[S⁻¹] := rightModuleOnLeftLoc S M
    IsLocallyAdNilpotentOn s M[S⁻¹] := by
  let _ : Module Rᵐᵒᵖ M[S⁻¹] := rightModuleOnLeftLoc S M
  have hsmul : ∀ (m : M) (t : S), s • (m /ₒ t : M[S⁻¹]) = (s • m) /ₒ t := by
    intro m t
    rw [← OreLocalization.oreDiv_one_smul,
      OreLocalization.oreDiv_smul_char s m 1 t s t (by simp [(hcomm t).eq]), mul_one]
  have had : ∀ (k : ℕ) (m : M) (t : S),
      adLeftIterMod s k (m /ₒ t : M[S⁻¹]) = (adLeftIterMod s k m) /ₒ t := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro m t
      rw [adLeftIterMod_succ, ih, adLeftMod_apply, hsmul]
      change (s • adLeftIterMod s k m) /ₒ t -
          mapLinear S (rightMulLinear R M s) (adLeftIterMod s k m /ₒ t) =
        adLeftIterMod s (k + 1) m /ₒ t
      rw [mapLinear_apply, sub_eq_add_neg, OreLocalization.neg_def, OreLocalization.add_oreDiv,
        ← sub_eq_add_neg]
      simp [rightMulLinear, adLeftIterMod_succ]
  dsimp only
  intro x
  induction x with | _ m t
  obtain ⟨n, hn⟩ := hs m
  have hn' : adLeftIterMod s n m = 0 := hn
  exact ⟨n, by change adLeftIterMod s n (m /ₒ t : M[S⁻¹]) = 0; rw [had n m t, hn',
    OreLocalization.zero_oreDiv]⟩

/-- If `s : R` commutes with every element of `S` and acts locally ad-nilpotently on `M`,
then `s` acts locally ad-nilpotently on the right localization `OreLocalization S.op M`. -/
lemma isLocallyAdNilpotentOn_rightLoc (S : Submonoid R) [OreLocalization.OreSet S.op]
    {M : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    {s : R} (hcomm : ∀ t : S, Commute s (t : R)) (hs : IsLocallyAdNilpotentOn s M) :
    let _ : Module R (OreLocalization S.op M) := leftModuleOnRightLoc S M
    IsLocallyAdNilpotentOn s (OreLocalization S.op M) := by
  let _ : Module R (OreLocalization S.op M) := leftModuleOnRightLoc S M
  have hop_smul : ∀ (m : M) (t : S.op),
      MulOpposite.op s • (m /ₒ t : OreLocalization S.op M) = (MulOpposite.op s • m) /ₒ t := by
    intro m t
    have hct : Commute (MulOpposite.op s) (t : Rᵐᵒᵖ) := by
      have hc := hcomm ⟨t.val.unop, t.property⟩
      apply MulOpposite.unop_injective
      simpa [MulOpposite.unop_mul] using hc.symm.eq
    rw [← OreLocalization.oreDiv_one_smul,
      OreLocalization.oreDiv_smul_char (MulOpposite.op s) m 1 t (MulOpposite.op s) t
        (by simp [hct.eq]), mul_one]
  have had : ∀ (k : ℕ) (m : M) (t : S.op),
      adLeftIterMod s k (m /ₒ t : OreLocalization S.op M) = (adLeftIterMod s k m) /ₒ t := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro m t
      rw [adLeftIterMod_succ, ih, adLeftMod_apply, hop_smul]
      change mapLinear S.op (leftMulLinear R M s) (adLeftIterMod s k m /ₒ t) -
          (MulOpposite.op s • adLeftIterMod s k m) /ₒ t =
        adLeftIterMod s (k + 1) m /ₒ t
      rw [mapLinear_apply, sub_eq_add_neg, OreLocalization.neg_def, OreLocalization.add_oreDiv,
        ← sub_eq_add_neg]
      simp [leftMulLinear, adLeftIterMod_succ]
  dsimp only
  intro x
  induction x with | _ m t
  obtain ⟨n, hn⟩ := hs m
  have hn' : adLeftIterMod s n m = 0 := hn
  exact ⟨n, by change adLeftIterMod s n (m /ₒ t : OreLocalization S.op M) = 0; rw [had n m t, hn',
    OreLocalization.zero_oreDiv]⟩

/-- Right multiplication by each `s ∈ S` is bijective on `M[S⁻¹]` when `S` is commutative and
acts locally ad-nilpotently on `M`. -/
lemma bijective_rightMul_on_leftLoc (S : Submonoid R) [OreLocalization.OreSet S]
    {M : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    (hcomm : ∀ s t : S, Commute (s : R) (t : R))
    (hM : ∀ s ∈ S, IsLocallyAdNilpotentOn s M) (s : S.op) :
    Function.Bijective (fun x : M[S⁻¹] => mapLinear S (rightMulLinear R M s.val.unop) x) := by
  let _ : Module Rᵐᵒᵖ M[S⁻¹] := rightModuleOnLeftLoc S M
  let _ : SMulCommClass R Rᵐᵒᵖ M[S⁻¹] := smulCommClass_leftLoc S M
  have had : IsLocallyAdNilpotentOn s.val.unop M[S⁻¹] :=
    isLocallyAdNilpotentOn_leftLoc S (fun t => hcomm ⟨s.val.unop, s.property⟩ t)
      (hM s.val.unop s.property)
  have hL : Function.Bijective (fun x : M[S⁻¹] => s.val.unop • x) :=
    bijective_smul_oreLocalization S ⟨s.val.unop, s.property⟩
  exact (bijective_smul_iff_bijective_op_smul had).mp hL

/-- Left multiplication by each `s ∈ S` is bijective on `OreLocalization S.op M` when `S` is
commutative and acts locally ad-nilpotently on `M`. -/
lemma bijective_leftMul_on_rightLoc (S : Submonoid R) [OreLocalization.OreSet S.op]
    {M : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    (hcomm : ∀ s t : S, Commute (s : R) (t : R))
    (hM : ∀ s ∈ S, IsLocallyAdNilpotentOn s M) (s : S) :
    Function.Bijective
      (fun x : OreLocalization S.op M => mapLinear S.op (leftMulLinear R M (s : R)) x) := by
  let _ : Module R (OreLocalization S.op M) := leftModuleOnRightLoc S M
  let _ : SMulCommClass R Rᵐᵒᵖ (OreLocalization S.op M) := smulCommClass_rightLoc S M
  have had : IsLocallyAdNilpotentOn (s : R) (OreLocalization S.op M) :=
    isLocallyAdNilpotentOn_rightLoc S (fun t => hcomm s t) (hM s.val s.property)
  have hR : Function.Bijective
      (fun x : OreLocalization S.op M => MulOpposite.op (s : R) • x) :=
    bijective_smul_oreLocalization S.op ⟨MulOpposite.op (s : R), s.property⟩
  exact (bijective_smul_iff_bijective_op_smul had).mpr hR

/-- **Paper F, Theorem 4.4 / Lemma 5.3 — Bimodule left/right localization equivalence** for a
commutative submonoid `S` acting locally ad-nilpotently on an `(R, R)`-bimodule `M`:
the left localization `M[S⁻¹]` and right localization `OreLocalization S.op M` are canonically
isomorphic as `(R, R)`-bimodules. -/
def bimoduleLeftRightLocEquivOfComm (S : Submonoid R)
    [OreLocalization.OreSet S] [OreLocalization.OreSet S.op]
    {M : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    (hcomm : ∀ s t : S, Commute (s : R) (t : R))
    (hM : ∀ s ∈ S, IsLocallyAdNilpotentOn s M) :
    M[S⁻¹] ≃+ OreLocalization S.op M := by
  letI : Module Rᵐᵒᵖ M[S⁻¹] := rightModuleOnLeftLoc S M
  letI : SMulCommClass R Rᵐᵒᵖ M[S⁻¹] := smulCommClass_leftLoc S M
  letI : Module R (OreLocalization S.op M) := leftModuleOnRightLoc S M
  letI : SMulCommClass R Rᵐᵒᵖ (OreLocalization S.op M) := smulCommClass_rightLoc S M
  have hRightBijOnLeftLoc : ∀ s : S.op,
      Function.Bijective (fun x : M[S⁻¹] => (s : Rᵐᵒᵖ) • x) :=
    bijective_rightMul_on_leftLoc S hcomm hM
  have hLeftBijOnRightLoc : ∀ s : S,
      Function.Bijective (fun x : OreLocalization S.op M => (s : R) • x) :=
    bijective_leftMul_on_rightLoc S hcomm hM
  let ιL : M →ₗ[Rᵐᵒᵖ] M[S⁻¹] :=
    { toFun := fun m => m /ₒ (1 : S)
      map_add' := fun _ _ => OreLocalization.add_oreDiv.symm
      map_smul' := fun r m => by
        change (r • m) /ₒ (1 : S) = mapLinear S (rightMulLinear R M r.unop) (m /ₒ (1 : S))
        simp [rightMulLinear] }
  let ιR : M →ₗ[R] OreLocalization S.op M :=
    { toFun := fun m => m /ₒ (1 : S.op)
      map_add' := fun _ _ => OreLocalization.add_oreDiv.symm
      map_smul' := fun r m => by
        change (r • m) /ₒ (1 : S.op) = mapLinear S.op (leftMulLinear R M r) (m /ₒ (1 : S.op))
        simp [leftMulLinear] }
  let toRight : M[S⁻¹] →ₗ[R] OreLocalization S.op M :=
    liftModule S hLeftBijOnRightLoc ιR
  let toLeft : OreLocalization S.op M →ₗ[Rᵐᵒᵖ] M[S⁻¹] :=
    liftModule S.op hRightBijOnLeftLoc ιL
  have htoRight_op : ∀ (r : Rᵐᵒᵖ) (x : M[S⁻¹]), toRight (r • x) = r • toRight x := by
    intro r x
    induction x with | _ m s
    apply (hLeftBijOnRightLoc s).injective
    dsimp only
    rw [smul_comm (s : R) r (toRight (m /ₒ s)), ← map_smul toRight,
      smul_comm (s : R) r (m /ₒ s), ← OreLocalization.oreDiv_one_smul (r := (s : R)),
      OreLocalization.smul_cancel, liftModule_smul_apply S hLeftBijOnRightLoc ιR m s]
    change toRight (mapLinear S (rightMulLinear R M r.unop) (m /ₒ (1 : S))) =
      r • (m /ₒ (1 : S.op))
    rw [mapLinear_apply, liftModule_oreDiv_one]
    change (r • m) /ₒ (1 : S.op) = r • (m /ₒ (1 : S.op))
    exact (OreLocalization.smul_oreDiv_one r m).symm
  have htoLeft_smul : ∀ (r : R) (x : OreLocalization S.op M),
      toLeft (r • x) = r • toLeft x := by
    intro r x
    induction x with | _ m s
    apply (hRightBijOnLeftLoc s).injective
    dsimp only
    rw [← smul_comm r (s : Rᵐᵒᵖ) (toLeft (m /ₒ s)), ← map_smul toLeft,
      ← smul_comm r (s : Rᵐᵒᵖ) (m /ₒ s), ← OreLocalization.oreDiv_one_smul (r := (s : Rᵐᵒᵖ)),
      OreLocalization.smul_cancel, liftModule_smul_apply S.op hRightBijOnLeftLoc ιL m s]
    change toLeft (mapLinear S.op (leftMulLinear R M r) (m /ₒ (1 : S.op))) =
      r • (m /ₒ (1 : S))
    rw [mapLinear_apply, liftModule_oreDiv_one]
    change (r • m) /ₒ (1 : S) = r • (m /ₒ (1 : S))
    exact (OreLocalization.smul_oreDiv_one r m).symm
  let toLeft_R : OreLocalization S.op M →ₗ[R] M[S⁻¹] :=
    { toFun := toLeft
      map_add' := map_add toLeft
      map_smul' := htoLeft_smul }
  let toRight_Rop : M[S⁻¹] →ₗ[Rᵐᵒᵖ] OreLocalization S.op M :=
    { toFun := toRight
      map_add' := map_add toRight
      map_smul' := htoRight_op }
  have hleft_inv : ∀ x : M[S⁻¹], toLeft (toRight x) = x := by
    have hcomp : toLeft_R.comp toRight = LinearMap.id := by
      let inclL : M →ₗ[R] M[S⁻¹] :=
        { toFun := fun m : M => (m /ₒ (1 : S) : M[S⁻¹])
          map_add' := fun _ _ => OreLocalization.add_oreDiv.symm
          map_smul' := fun r m => (OreLocalization.smul_oreDiv_one r m).symm }
      have h1 := liftModule_unique S (bijective_smul_oreLocalization S) inclL
        (toLeft_R.comp toRight) (fun m => by
          change toLeft (toRight (m /ₒ (1 : S))) = m /ₒ (1 : S)
          rw [liftModule_oreDiv_one]
          exact liftModule_oreDiv_one S.op hRightBijOnLeftLoc ιL m)
      have h2 := liftModule_unique S (bijective_smul_oreLocalization S) inclL
        LinearMap.id (fun _ => rfl)
      exact h1.trans h2.symm
    exact fun x => LinearMap.congr_fun hcomp x
  have hright_inv : ∀ y : OreLocalization S.op M, toRight (toLeft y) = y := by
    have hcomp : toRight_Rop.comp toLeft = LinearMap.id := by
      let inclR : M →ₗ[Rᵐᵒᵖ] OreLocalization S.op M :=
        { toFun := fun m : M => (m /ₒ (1 : S.op) : OreLocalization S.op M)
          map_add' := fun _ _ => OreLocalization.add_oreDiv.symm
          map_smul' := fun r m => (OreLocalization.smul_oreDiv_one r m).symm }
      have h1 := liftModule_unique S.op (bijective_smul_oreLocalization S.op) inclR
        (toRight_Rop.comp toLeft) (fun m => by
          change toRight (toLeft (m /ₒ (1 : S.op))) = m /ₒ (1 : S.op)
          rw [liftModule_oreDiv_one]
          exact liftModule_oreDiv_one S hLeftBijOnRightLoc ιR m)
      have h2 := liftModule_unique S.op (bijective_smul_oreLocalization S.op) inclR
        LinearMap.id (fun _ => rfl)
      exact h1.trans h2.symm
    exact fun y => LinearMap.congr_fun hcomp y
  exact
    { toFun := toRight
      invFun := toLeft
      left_inv := hleft_inv
      right_inv := hright_inv
      map_add' := map_add toRight }

@[simp]
lemma bimoduleLeftRightLocEquivOfComm_apply_one (S : Submonoid R)
    [OreLocalization.OreSet S] [OreLocalization.OreSet S.op]
    {M : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    (hcomm : ∀ s t : S, Commute (s : R) (t : R))
    (hM : ∀ s ∈ S, IsLocallyAdNilpotentOn s M) (m : M) :
    bimoduleLeftRightLocEquivOfComm S hcomm hM (m /ₒ (1 : S)) = m /ₒ (1 : S.op) := by
  let _ : Module R (OreLocalization S.op M) := leftModuleOnRightLoc S M
  unfold bimoduleLeftRightLocEquivOfComm
  exact liftModule_oreDiv_one S (bijective_leftMul_on_rightLoc S hcomm hM) _ m

lemma bimoduleLeftRightLocEquivOfComm_map_smul (S : Submonoid R)
    [OreLocalization.OreSet S] [OreLocalization.OreSet S.op]
    {M : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    (hcomm : ∀ s t : S, Commute (s : R) (t : R))
    (hM : ∀ s ∈ S, IsLocallyAdNilpotentOn s M) (r : R) (x : M[S⁻¹]) :
    bimoduleLeftRightLocEquivOfComm S hcomm hM (r • x) =
      mapLinear S.op (leftMulLinear R M r) (bimoduleLeftRightLocEquivOfComm S hcomm hM x) := by
  let _ : Module R (OreLocalization S.op M) := leftModuleOnRightLoc S M
  unfold bimoduleLeftRightLocEquivOfComm
  dsimp only [AddEquiv.coe_mk, Equiv.coe_fn_mk]
  exact map_smul (liftModule S (bijective_leftMul_on_rightLoc S hcomm hM) _) r x

lemma bimoduleLeftRightLocEquivOfComm_map_op_smul (S : Submonoid R)
    [OreLocalization.OreSet S] [OreLocalization.OreSet S.op]
    {M : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]
    (hcomm : ∀ s t : S, Commute (s : R) (t : R))
    (hM : ∀ s ∈ S, IsLocallyAdNilpotentOn s M) (r : R) (x : M[S⁻¹]) :
    bimoduleLeftRightLocEquivOfComm S hcomm hM (mapLinear S (rightMulLinear R M r) x) =
      MulOpposite.op r • bimoduleLeftRightLocEquivOfComm S hcomm hM x := by
  induction x with | _ m s
  apply (bijective_leftMul_on_rightLoc S hcomm hM s).injective
  dsimp only
  have h1 :
      mapLinear S.op (leftMulLinear R M (s : R))
          (bimoduleLeftRightLocEquivOfComm S hcomm hM
            (mapLinear S (rightMulLinear R M r) (m /ₒ s))) =
        bimoduleLeftRightLocEquivOfComm S hcomm hM
          ((s : R) • mapLinear S (rightMulLinear R M r) (m /ₒ s)) :=
    (bimoduleLeftRightLocEquivOfComm_map_smul S hcomm hM (s : R) _).symm
  have h2 :
      (s : R) • mapLinear S (rightMulLinear R M r) (m /ₒ s) =
        (MulOpposite.op r • m) /ₒ (1 : S) := by
    rw [mapLinear_apply, ← OreLocalization.oreDiv_one_smul, OreLocalization.smul_cancel]
    rfl
  have h3 :
      mapLinear S.op (leftMulLinear R M (s : R))
          (MulOpposite.op r • bimoduleLeftRightLocEquivOfComm S hcomm hM (m /ₒ s)) =
        MulOpposite.op r •
          mapLinear S.op (leftMulLinear R M (s : R))
            (bimoduleLeftRightLocEquivOfComm S hcomm hM (m /ₒ s)) := by
    rw [← OreLocalization.oreDiv_one_smul (r := MulOpposite.op r),
      ← OreLocalization.oreDiv_one_smul (r := MulOpposite.op r), map_smul]
  have h4 :
      mapLinear S.op (leftMulLinear R M (s : R))
          (bimoduleLeftRightLocEquivOfComm S hcomm hM (m /ₒ s)) =
        m /ₒ (1 : S.op) := by
    rw [← bimoduleLeftRightLocEquivOfComm_map_smul S hcomm hM (s : R) (m /ₒ s),
      ← OreLocalization.oreDiv_one_smul, OreLocalization.smul_cancel,
      bimoduleLeftRightLocEquivOfComm_apply_one]
  rw [h1, h2, bimoduleLeftRightLocEquivOfComm_apply_one, h3, h4,
    OreLocalization.smul_oreDiv_one]

/-- **Single-element bimodule left/right localization equivalence**: if `s : R` is locally
ad-nilpotent on `R` and acts locally ad-nilpotently on an `(R, R)`-bimodule `M`, then the left
localization `M[(Submonoid.powers s)⁻¹]` and right localization
`OreLocalization (Submonoid.powers s).op M` are canonically isomorphic as `(R, R)`-bimodules. -/
def bimoduleLeftRightLocEquiv {M : Type*} [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
    [SMulCommClass R Rᵐᵒᵖ M] {s : R} (hs : IsLocallyAdNilpotent s)
    (hM : IsLocallyAdNilpotentOn s M) :
    letI : OreLocalization.OreSet (Submonoid.powers s) :=
      oreSetPowersOfLocallyAdNilpotent hs
    letI : OreLocalization.OreSet (Submonoid.powers s).op :=
      oreSetOpPowersOfLocallyAdNilpotent hs
    M[(Submonoid.powers s)⁻¹] ≃+ OreLocalization (Submonoid.powers s).op M :=
  letI : OreLocalization.OreSet (Submonoid.powers s) :=
    oreSetPowersOfLocallyAdNilpotent hs
  letI : OreLocalization.OreSet (Submonoid.powers s).op :=
    oreSetOpPowersOfLocallyAdNilpotent hs
  bimoduleLeftRightLocEquivOfComm (Submonoid.powers s)
    (fun ⟨_, ⟨a, ha⟩⟩ ⟨_, ⟨b, hb⟩⟩ => by
      subst ha; subst hb
      exact (Commute.refl s).pow_pow a b)
    (fun _ ht => hM.mem_powers ht)

end BimoduleLocalizationEquiv

end ExoticS4.AdNilpotentOre
