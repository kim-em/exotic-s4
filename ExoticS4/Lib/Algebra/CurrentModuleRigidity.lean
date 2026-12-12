/-
Rigidity of `L[u]`-modules with a translation derivation `d` satisfying `[Y_l, d] = l Y_{l-1}`
(Paper X, §10.5 eq. (10.2), Lemmas 10.7–10.8, l. 6524–6577 & 6678–6681; blueprint
`notes-C-sec8-10.md` §A §10.5, §C.5, and D16).
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Lie.IdealOperations
public import Mathlib.Tactic.Abel

/-!
# Rigidity of current Lie algebra modules with a translation derivation

In Paper X §10.5 (l. 6524–6577) and Lemma 10.8 (l. 6678–6681), a one-color coefficient module `M`
over a characteristic-zero ring `k` carries a locally finite representation of the current Lie
algebra `L[u]` (in Paper X, `L = sl₂` and `P = PGL₂[[u]]`), where `act l Y` represents `u^l ⊗ Y`,
together with a translation derivation `d : Module.End k M` satisfying the commutation relations
(eqs. `(8.1)` and `(10.2)`):
* `[Y_0, d] = 0`,
* `[Y_{l+1}, d] = (l + 1) Y_l` for all `l : ℕ`.

We model this abstractly via `CurrentDerivModule k L M` (and its `ℕ`-graded refinement
`GradedCurrentDerivModule k L M`, where `d` has weight `+1` and `act l Y` has weight `-l`) over
any commutative `ℚ`-algebra `k` and Lie algebra `L` over `k`.

## Main results

* `CurrentDerivModule.d_comm_zero` & `CurrentDerivModule.d_maps_invariants`: `d` commutes with
  the constant Lie action `act 0 Y`, preserves the constant-Lie invariants `constInvariants`
  (`M^{L_0}`), preserves `L_0`-equivariance of linear maps `L →ₗ[k] M`, and intertwines
  `μ : constInvariants →ₗ[k] equivHom` (`μ w Y = act 1 Y w`).
* `CurrentDerivModule.d_injective_of_invariants_eq_bot` (Paper X, Lemma 10.7(a), l. 6541–6552):
  if `allInvariants = ⊥` (`M^{L[u]} = 0`), then `d` is injective.
* `CurrentDerivModule.cocycle_recurrence_of_first_lift` &
  `CurrentDerivModule.exists_liftRecurrence_of_first_lift`: if `allInvariants = ⊥` and
  `w ∈ constInvariants`, any family `a : ℕ → L →ₗ[k] M` satisfying the lift recurrence
  `d (a 0 Y) = act 1 Y w` and `d (a (l + 1) Y) = act (l + 2) Y w - (l + 2) • a l Y` is
  automatically `L_0`-equivariant and a 1-cocycle of the positive current Lie algebra `u · L[u]`
  (equivalently, its zero-extension is a 1-cocycle of `L[u]`). When `L` is perfect
  (`⁅⊤, ⊤⁆ = ⊤`), the existence of the first lift `∀ Y, act 1 Y w ∈ range d` already produces
  such a family `a`.
* `CurrentDerivModule.mem_range_d_invariants_of_first_lift` (Paper X, Lemma 10.7(b),
  l. 6553–6577): when `allInvariants = ⊥`, `L` is perfect, and `H¹(L[u], M) = 0` (or via the
  Hochschild–Serre splitting `H¹(u · L[u], M) = 0` and `H¹(L_0, M^{u · L[u]}) = 0`), every
  `w ∈ constInvariants` with `∀ Y, act 1 Y w ∈ range d` lies in `d(constInvariants)`.
* `GradedCurrentDerivModule.intersection_mu_eq_d_mu` (Paper X, Lemma 10.8, l. 6678–6681): in the
  `ℕ`-graded setting, under the same rigidity hypotheses (requiring `H¹ = 0` only on finitely
  supported cocycles), `μ(M_{j+2}^{L_0}) ∩ d(Hom_{L_0}(L, M_j)) = d(μ(M_{j+1}^{L_0}))`, so `d`
  is injective on the quotients `Hom_{L_0}(L, M_j) / μ(M_{j+1}^{L_0})`.
-/

@[expose] public section

namespace ExoticS4.CurrentModuleRigidity

section CurrentDerivModule

/-- A `k`-module `M` equipped with a locally finite action of the current Lie algebra `L[u]`
(`act l Y` representing `u^l ⊗ Y`) and a translation derivation `d : Module.End k M` satisfying
`[Y_0, d] = 0` and `[Y_{l+1}, d] = (l + 1) Y_l` (Paper X, eqs. (8.1) & (10.2)). -/
structure CurrentDerivModule (k L M : Type*) [CommRing k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup M] [Module k M] where
  /-- Action of `u^l ⊗ Y` on `M`. -/
  act : ℕ → L →ₗ[k] Module.End k M
  /-- Current Lie algebra commutator `[u^i Y, u^j Z] = u^{i+j} [Y, Z]`. -/
  act_lie : ∀ (i j : ℕ) (Y Z : L),
    act i Y ∘ₗ act j Z - act j Z ∘ₗ act i Y = act (i + j) ⁅Y, Z⁆
  /-- Local finiteness: every vector is annihilated by sufficiently high loop orders. -/
  act_eventually_zero : ∀ m : M, ∃ N : ℕ, ∀ l ≥ N, ∀ Y : L, act l Y m = 0
  /-- The translation derivation `d_M` on `M`. -/
  d : Module.End k M
  /-- Constant Lie elements commute with `d`. -/
  comm_zero : ∀ Y : L, act 0 Y ∘ₗ d = d ∘ₗ act 0 Y
  /-- Positive-order commutation relation `[u^{l+1} Y, d] = (l + 1) u^l Y`. -/
  comm_succ : ∀ (l : ℕ) (Y : L),
    act (l + 1) Y ∘ₗ d - d ∘ₗ act (l + 1) Y = ((l + 1 : ℕ) : k) • act l Y

namespace CurrentDerivModule

variable {k L M : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup M] [Module k M] (C : CurrentDerivModule k L M)

/-! ### Basic commutation identities, invariants, and `L₀`-equivariant maps -/

theorem act_lie_apply (i j : ℕ) (Y Z : L) (m : M) :
    C.act i Y (C.act j Z m) - C.act j Z (C.act i Y m) = C.act (i + j) ⁅Y, Z⁆ m := by
  have h := LinearMap.congr_fun (C.act_lie i j Y Z) m
  simpa using h

/-- `d` commutes pointwise with the constant Lie action `act 0 Y`. -/
theorem d_comm_zero (Y : L) (m : M) : C.act 0 Y (C.d m) = C.d (C.act 0 Y m) := by
  have h := LinearMap.congr_fun (C.comm_zero Y) m
  simpa using h

theorem comm_succ_apply (l : ℕ) (Y : L) (m : M) :
    C.act (l + 1) Y (C.d m) - C.d (C.act (l + 1) Y m) = ((l + 1 : ℕ) : k) • C.act l Y m := by
  have h := LinearMap.congr_fun (C.comm_succ l Y) m
  simpa using h

theorem d_act_succ_apply (l : ℕ) (Y : L) (m : M) :
    C.d (C.act (l + 1) Y m) = C.act (l + 1) Y (C.d m) - ((l + 1 : ℕ) : k) • C.act l Y m := by
  have h := C.comm_succ_apply l Y m
  rw [← h]
  abel

theorem act_succ_d_apply (l : ℕ) (Y : L) (m : M) :
    C.act (l + 1) Y (C.d m) = C.d (C.act (l + 1) Y m) + ((l + 1 : ℕ) : k) • C.act l Y m := by
  have h := C.comm_succ_apply l Y m
  rw [← h]
  abel

/-- The submodule `M^{L_0}` of constant-Lie invariants. -/
def constInvariants : Submodule k M :=
  ⨅ Y : L, LinearMap.ker (C.act 0 Y)

theorem mem_constInvariants (m : M) :
    m ∈ C.constInvariants ↔ ∀ Y : L, C.act 0 Y m = 0 := by
  simp [constInvariants]

/-- The submodule `M^{u · L[u]}` of positive-loop invariants. -/
def posInvariants : Submodule k M :=
  ⨅ (l : ℕ) (Y : L), LinearMap.ker (C.act (l + 1) Y)

theorem mem_posInvariants (m : M) :
    m ∈ C.posInvariants ↔ ∀ (l : ℕ) (Y : L), C.act (l + 1) Y m = 0 := by
  simp [posInvariants]

/-- The submodule `M^{L[u]}` of full current-Lie invariants. -/
def allInvariants : Submodule k M :=
  ⨅ (l : ℕ) (Y : L), LinearMap.ker (C.act l Y)

theorem mem_allInvariants (m : M) :
    m ∈ C.allInvariants ↔ ∀ (l : ℕ) (Y : L), C.act l Y m = 0 := by
  simp [allInvariants]

/-- `d` preserves the constant-Lie invariants `M^{L_0}`. -/
theorem d_maps_invariants {m : M} (hm : m ∈ C.constInvariants) :
    C.d m ∈ C.constInvariants := by
  rw [mem_constInvariants] at hm ⊢
  intro Y
  rw [C.d_comm_zero, hm Y, map_zero]

/-- `L_0`-equivariance of a `k`-linear map `φ : L →ₗ[k] M`. -/
def IsEquiv (φ : L →ₗ[k] M) : Prop :=
  ∀ Y Z : L, C.act 0 Y (φ Z) = φ ⁅Y, Z⁆

/-- Post-composition by `d` preserves `L_0`-equivariance. -/
theorem d_maps_equiv {φ : L →ₗ[k] M} (hφ : C.IsEquiv φ) :
    C.IsEquiv (C.d ∘ₗ φ) := by
  intro Y Z
  simp only [LinearMap.comp_apply]
  rw [C.d_comm_zero, hφ Y Z]

/-- The `k`-submodule `Hom_{L_0}(L, M)` of `L_0`-equivariant linear maps `L →ₗ[k] M`. -/
def equivHom : Submodule k (L →ₗ[k] M) where
  carrier := {φ | C.IsEquiv φ}
  add_mem' {_ _} hφ hψ Y Z := by
    simp only [LinearMap.add_apply, map_add, hφ Y Z, hψ Y Z]
  zero_mem' _ _ := by simp
  smul_mem' _ {_} hφ Y Z := by
    simp only [LinearMap.smul_apply, map_smul, hφ Y Z]

@[simp]
theorem mem_equivHom {φ : L →ₗ[k] M} : φ ∈ C.equivHom ↔ C.IsEquiv φ :=
  Iff.rfl

/-- Restriction of `d` to `constInvariants`. -/
def dInvariants : Module.End k C.constInvariants where
  toFun w := ⟨C.d w.val, C.d_maps_invariants w.property⟩
  map_add' w₁ w₂ := Subtype.ext (map_add C.d w₁.val w₂.val)
  map_smul' c w := Subtype.ext (map_smul C.d c w.val)

@[simp]
theorem dInvariants_coe (w : C.constInvariants) : (C.dInvariants w : M) = C.d w.val :=
  rfl

/-- Post-composition by `d` as an endomorphism of `Hom_{L_0}(L, M)`. -/
def dEquivHom : Module.End k C.equivHom where
  toFun φ := ⟨C.d ∘ₗ φ.val, C.d_maps_equiv φ.property⟩
  map_add' _ _ := Subtype.ext (by ext Y; simp)
  map_smul' _ _ := Subtype.ext (by ext Y; simp)

@[simp]
theorem dEquivHom_apply (φ : C.equivHom) (Y : L) : (C.dEquivHom φ).val Y = C.d (φ.val Y) :=
  rfl

/-- The first-jet evaluation map `μ : M^{L_0} → Hom_{L_0}(L, M)`, `(μ w) Y = Y_1 w`. -/
def mu : C.constInvariants →ₗ[k] C.equivHom where
  toFun w :=
    ⟨{ toFun := fun Y => C.act 1 Y w.val
       map_add' := fun _ _ => by simp
       map_smul' := fun _ _ => by simp },
     by
      intro Y Z
      have hw := (C.mem_constInvariants w.val).mp w.property Y
      have hlie := C.act_lie_apply 0 1 Y Z w.val
      rw [hw, map_zero, sub_zero, zero_add] at hlie
      exact hlie⟩
  map_add' _ _ := Subtype.ext (by ext Y; simp)
  map_smul' _ _ := Subtype.ext (by ext Y; simp)

@[simp]
theorem mu_apply (w : C.constInvariants) (Y : L) : (C.mu w).val Y = C.act 1 Y w.val :=
  rfl

/-- `μ` intertwines `d` on `M^{L_0}` and `d` on `Hom_{L_0}(L, M)` (since `[Y_1, d] = Y_0`
vanishes on `M^{L_0}`). -/
theorem mu_d (w : C.constInvariants) : C.mu (C.dInvariants w) = C.dEquivHom (C.mu w) := by
  apply Subtype.ext
  ext Y
  simp only [mu_apply, dInvariants_coe, dEquivHom_apply]
  rw [C.act_succ_d_apply 0 Y w.val, (C.mem_constInvariants w.val).mp w.property Y, smul_zero,
    add_zero]

/-! ### Lemma 10.7(a): injectivity of `d` -/

private lemma nat_succ_smul_eq_zero [Algebra ℚ k] {n : ℕ} {m : M}
    (h : ((n + 1 : ℕ) : k) • m = 0) : m = 0 := by
  have hq : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hinv : algebraMap ℚ k ((n + 1 : ℕ) : ℚ)⁻¹ * ((n + 1 : ℕ) : k) = 1 := by
    rw [← map_natCast (algebraMap ℚ k), ← map_mul, inv_mul_cancel₀ hq, map_one]
  calc
    m = (1 : k) • m := (one_smul k m).symm
    _ = (algebraMap ℚ k ((n + 1 : ℕ) : ℚ)⁻¹ * ((n + 1 : ℕ) : k)) • m := by rw [hinv]
    _ = algebraMap ℚ k ((n + 1 : ℕ) : ℚ)⁻¹ • (((n + 1 : ℕ) : k) • m) := mul_smul _ _ _
    _ = 0 := by rw [h, smul_zero]

/-- Paper X, Lemma 10.7(a) (l. 6541–6552): if `M^{L[u]} = 0`, then `d` is injective. -/
theorem d_injective_of_invariants_eq_bot [Algebra ℚ k]
    (hinv : C.allInvariants = ⊥) : Function.Injective C.d := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro m hm
  rw [LinearMap.mem_ker] at hm
  obtain ⟨N, hN⟩ := C.act_eventually_zero m
  have hdesc : ∀ s : ℕ, ∀ l ≥ N - s, ∀ Y : L, C.act l Y m = 0 := by
    intro s
    induction s with
    | zero => simpa using hN
    | succ s ih =>
      intro l hl Y
      by_cases hle : N - s ≤ l
      · exact ih l hle Y
      · have hl1 : N - s ≤ l + 1 := by omega
        have h0 : ((l + 1 : ℕ) : k) • C.act l Y m = 0 := by
          rw [← C.comm_succ_apply, hm, map_zero, ih (l + 1) hl1 Y, map_zero, sub_self]
        exact nat_succ_smul_eq_zero h0
  have hmem : m ∈ C.allInvariants := (C.mem_allInvariants m).mpr fun l Y => hdesc N l (by omega) Y
  rwa [hinv, Submodule.mem_bot] at hmem

theorem dEquivHom_injective [Algebra ℚ k] (hinv : C.allInvariants = ⊥) :
    Function.Injective C.dEquivHom := by
  have hd := C.d_injective_of_invariants_eq_bot hinv
  intro φ₁ φ₂ h
  apply Subtype.ext
  ext Y
  exact hd (congrFun (congrArg (fun ψ : C.equivHom => (ψ.val : L → M)) h) Y)

/-! ### Current Lie algebra 1-cocycles, coboundaries, and the lift recurrence -/

/-- A 1-cocycle `a : ℕ → L →ₗ[k] M` of the positive current Lie algebra `u · L[u]`, where
`a l Y` is the value on `u^{l+1} ⊗ Y`. -/
def IsPosCurrentCocycle (a : ℕ → L →ₗ[k] M) : Prop :=
  ∀ (i j : ℕ) (Y Z : L),
    C.act (i + 1) Y (a j Z) - C.act (j + 1) Z (a i Y) = a (i + j + 1) ⁅Y, Z⁆

/-- A 1-coboundary of the positive current Lie algebra `u · L[u]`. -/
def IsPosCurrentCoboundary (a : ℕ → L →ₗ[k] M) : Prop :=
  ∃ u : M, ∀ (l : ℕ) (Y : L), a l Y = C.act (l + 1) Y u

/-- A 1-cocycle `c : ℕ → L →ₗ[k] M` of the full current Lie algebra `L[u]`, where
`c l Y` is the value on `u^l ⊗ Y`. -/
def IsCurrentCocycle (c : ℕ → L →ₗ[k] M) : Prop :=
  ∀ (i j : ℕ) (Y Z : L), C.act i Y (c j Z) - C.act j Z (c i Y) = c (i + j) ⁅Y, Z⁆

/-- A 1-coboundary of the full current Lie algebra `L[u]`. -/
def IsCurrentCoboundary (c : ℕ → L →ₗ[k] M) : Prop :=
  ∃ u : M, ∀ (l : ℕ) (Y : L), c l Y = C.act l Y u

/-- A finitely supported 1-cocycle of `L[u]` (continuous for the pro-unipotent topology on
`G[[u]]`). -/
def IsFinSuppCocycle (c : ℕ → L →ₗ[k] M) : Prop :=
  C.IsCurrentCocycle c ∧ ∃ N : ℕ, ∀ l ≥ N, c l = 0

/-- An `L_0` 1-cocycle with values in `M^{u · L[u]}`. -/
def IsConstCocycleInPosInv (b : L →ₗ[k] M) : Prop :=
  (∀ Y : L, b Y ∈ C.posInvariants) ∧
    ∀ Y Z : L, C.act 0 Y (b Z) - C.act 0 Z (b Y) = b ⁅Y, Z⁆

/-- An `L_0` 1-coboundary in `M^{u · L[u]}`. -/
def IsConstCoboundaryInPosInv (b : L →ₗ[k] M) : Prop :=
  ∃ v ∈ C.posInvariants, ∀ Y : L, b Y = C.act 0 Y v

/-- Extend a positive-loop cochain `a : ℕ → L →ₗ[k] M` by `0` at loop order `0`. -/
def extendZero (a : ℕ → L →ₗ[k] M) : ℕ → L →ₗ[k] M
  | 0 => 0
  | l + 1 => a l

@[simp]
theorem extendZero_zero (a : ℕ → L →ₗ[k] M) : extendZero a 0 = 0 :=
  rfl

@[simp]
theorem extendZero_succ (a : ℕ → L →ₗ[k] M) (l : ℕ) : extendZero a (l + 1) = a l :=
  rfl

theorem isCurrentCocycle_extendZero_iff (a : ℕ → L →ₗ[k] M) :
    C.IsCurrentCocycle (extendZero a) ↔ C.IsPosCurrentCocycle a ∧ ∀ l, C.IsEquiv (a l) := by
  constructor
  · intro hc
    refine ⟨fun i j Y Z => ?_, fun l Y Z => ?_⟩
    · have h := hc (i + 1) (j + 1) Y Z
      have hidx : i + 1 + (j + 1) = (i + j + 1) + 1 := by omega
      rw [hidx] at h
      simpa using h
    · have h := hc 0 (l + 1) Y Z
      simpa using h
  · rintro ⟨hpos, heq⟩ i j Y Z
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ j => simpa using heq j Y Z
    | succ i =>
      cases j with
      | zero =>
        simp only [extendZero_zero, LinearMap.zero_apply, map_zero, zero_sub, add_zero,
          extendZero_succ]
        rw [heq i Z Y, ← lie_skew Y Z, map_neg]
      | succ j =>
        have h := hpos i j Y Z
        have hidx : i + 1 + (j + 1) = (i + j + 1) + 1 := by omega
        rw [hidx]
        simpa using h

theorem isCurrentCoboundary_extendZero_iff (a : ℕ → L →ₗ[k] M) :
    C.IsCurrentCoboundary (extendZero a) ↔
      ∃ u ∈ C.constInvariants, ∀ (l : ℕ) (Y : L), a l Y = C.act (l + 1) Y u := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, (C.mem_constInvariants u).mpr fun Y => (hu 0 Y).symm, fun l Y => hu (l + 1) Y⟩
  · rintro ⟨u, hu0, hupos⟩
    refine ⟨u, fun l Y => ?_⟩
    cases l with
    | zero => exact ((C.mem_constInvariants u).mp hu0 Y).symm
    | succ l => exact hupos l Y

/-- Hochschild–Serre reduction: vanishing of `H¹(u · L[u], M)` and `H¹(L_0, M^{u · L[u]})`
implies that every `L_0`-equivariant positive-loop 1-cocycle is the coboundary of an element of
`M^{L_0}`. -/
theorem isCurrentCoboundary_extendZero_of_pos_and_const
    (hH1pos : ∀ a, C.IsPosCurrentCocycle a → C.IsPosCurrentCoboundary a)
    (hH1const : ∀ b, C.IsConstCocycleInPosInv b → C.IsConstCoboundaryInPosInv b)
    {a : ℕ → L →ₗ[k] M} (ha : C.IsPosCurrentCocycle a) (heq : ∀ l, C.IsEquiv (a l)) :
    C.IsCurrentCoboundary (extendZero a) := by
  obtain ⟨u₀, hu₀⟩ := hH1pos a ha
  let b : L →ₗ[k] M :=
    { toFun := fun Y => C.act 0 Y u₀
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  have hb : C.IsConstCocycleInPosInv b := by
    refine ⟨fun Y => (C.mem_posInvariants _).mpr fun l Z => ?_, fun Y Z => ?_⟩
    · have hlie := C.act_lie_apply (l + 1) 0 Z Y u₀
      have heq' := heq l Y Z
      rw [hu₀ l Z, ← lie_skew Y Z, map_neg] at heq'
      have h1 : C.act (l + 1) Z (C.act 0 Y u₀) =
          C.act 0 Y (C.act (l + 1) Z u₀) + C.act (l + 1) ⁅Z, Y⁆ u₀ := by
        rw [← hlie]; abel
      change C.act (l + 1) Z (C.act 0 Y u₀) = 0
      rw [h1, ← hu₀ l ⁅Z, Y⁆, heq']
      abel
    · simpa [b] using C.act_lie_apply 0 0 Y Z u₀
  obtain ⟨v, hv, hbv⟩ := hH1const b hb
  rw [C.isCurrentCoboundary_extendZero_iff]
  refine ⟨u₀ - v, (C.mem_constInvariants _).mpr fun Y => ?_, fun l Y => ?_⟩
  · rw [map_sub]
    have hY : C.act 0 Y u₀ = C.act 0 Y v := hbv Y
    rw [hY, sub_self]
  · rw [map_sub, (C.mem_posInvariants v).mp hv l Y, sub_zero, hu₀ l Y]

/-- A family `a : ℕ → L →ₗ[k] M` satisfies the translation lift recurrence for `w` if
`d (a 0 Y) = act 1 Y w` and `d (a (l + 1) Y) = act (l + 2) Y w - (l + 2) • a l Y`. -/
def IsLiftRecurrence (w : M) (a : ℕ → L →ₗ[k] M) : Prop :=
  (∀ Y : L, C.d (a 0 Y) = C.act 1 Y w) ∧
    (∀ (l : ℕ) (Y : L), C.d (a (l + 1) Y) = C.act (l + 2) Y w - ((l + 2 : ℕ) : k) • a l Y)

theorem IsLiftRecurrence.apply_all {C : CurrentDerivModule k L M} {w : M} {a : ℕ → L →ₗ[k] M}
    (ha : C.IsLiftRecurrence w a) (l : ℕ) (Y : L) :
    C.d (a l Y) = C.act (l + 1) Y w - ((l + 1 : ℕ) : k) • extendZero a l Y := by
  cases l with
  | zero => simp [ha.left Y]
  | succ l => exact ha.right l Y

/-- Unified cocycle and `L_0`-equivariance property of a lift recurrence: when
`allInvariants = ⊥` and `w ∈ constInvariants`, any lift recurrence `a` has `extendZero a` an
`L[u]` 1-cocycle (in particular `IsPosCurrentCocycle a` and `∀ l, IsEquiv (a l)`). -/
theorem isCurrentCocycle_extendZero_of_liftRecurrence [Algebra ℚ k]
    (hinv : C.allInvariants = ⊥) {w : M} (hw : w ∈ C.constInvariants)
    {a : ℕ → L →ₗ[k] M} (ha : C.IsLiftRecurrence w a) :
    C.IsCurrentCocycle (extendZero a) := by
  have hd := C.d_injective_of_invariants_eq_bot hinv
  have hmain : ∀ n : ℕ, ∀ (i j : ℕ) (Y Z : L), i + j = n →
      C.act i Y (a j Z) - C.act (j + 1) Z (extendZero a i Y) = a (i + j) ⁅Y, Z⁆ := by
    intro n
    induction n with
    | zero =>
      intro i j Y Z hij
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 0 := by omega
      simp only [extendZero_zero, LinearMap.zero_apply, map_zero, sub_zero, zero_add]
      apply hd
      rw [← C.d_comm_zero, ha.left Z, ha.left ⁅Y, Z⁆]
      have hlie := C.act_lie_apply 0 1 Y Z w
      rw [(C.mem_constInvariants w).mp hw Y, map_zero, sub_zero, zero_add] at hlie
      exact hlie
    | succ n ih =>
      intro i j Y Z hij
      cases i with
      | zero =>
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨n, by omega⟩
        simp only [extendZero_zero, LinearMap.zero_apply, map_zero, sub_zero, zero_add]
        apply hd
        rw [← C.d_comm_zero, ha.right j' Z, ha.right j' ⁅Y, Z⁆, map_sub, map_smul]
        have hlie := C.act_lie_apply 0 (j' + 2) Y Z w
        rw [(C.mem_constInvariants w).mp hw Y, map_zero, sub_zero, zero_add] at hlie
        have heq := ih 0 j' Y Z (by omega)
        simp only [extendZero_zero, LinearMap.zero_apply, map_zero, sub_zero, zero_add] at heq
        rw [hlie, heq]
      | succ i =>
        simp only [extendZero_succ]
        apply hd
        rw [map_sub, C.d_act_succ_apply i Y (a j Z), C.d_act_succ_apply j Z (a i Y),
          ha.apply_all j Z, ha.apply_all i Y, map_sub, map_sub, map_smul, map_smul]
        have h1 := ih i j Y Z (by omega)
        have h2 := ih j i Z Y (by omega)
        rw [Nat.add_comm j i, ← lie_skew Z Y, map_neg] at h2
        have hlie := C.act_lie_apply (i + 1) (j + 1) Y Z w
        have hidx : i + 1 + (j + 1) = (i + j) + 2 := by omega
        rw [hidx] at hlie
        have hgoal := ha.right (i + j) ⁅Y, Z⁆
        have hcast : (((i + j + 2 : ℕ) : k)) = ((i + 1 : ℕ) : k) + ((j + 1 : ℕ) : k) := by
          push_cast; ring
        have hidx2 : i + 1 + j = i + j + 1 := by omega
        rw [hidx2, hgoal, hcast, add_smul, ← hlie]
        have hsub1 : ((i + 1 : ℕ) : k) • a (i + j) ⁅Y, Z⁆ =
            ((i + 1 : ℕ) : k) • (C.act i Y (a j Z) - C.act (j + 1) Z (extendZero a i Y)) := by
          rw [h1]
        have hsub2 : ((j + 1 : ℕ) : k) • a (i + j) ⁅Y, Z⁆ =
            -(((j + 1 : ℕ) : k) • (C.act j Z (a i Y) - C.act (i + 1) Y (extendZero a j Z))) := by
          rw [h2, smul_neg, neg_neg]
        rw [hsub1, hsub2, smul_sub, smul_sub]
        abel
  rw [C.isCurrentCocycle_extendZero_iff]
  refine ⟨fun i j Y Z => ?_, fun l Y Z => ?_⟩
  · have h := hmain (i + 1 + j) (i + 1) j Y Z rfl
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h
  · have h := hmain l 0 l Y Z (zero_add l)
    simpa using h

/-- Positive-current cocycle consequence of `isCurrentCocycle_extendZero_of_liftRecurrence`. -/
theorem cocycle_recurrence_of_first_lift [Algebra ℚ k]
    (hinv : C.allInvariants = ⊥) {w : M} (hw : w ∈ C.constInvariants)
    {a : ℕ → L →ₗ[k] M} (ha : C.IsLiftRecurrence w a) :
    C.IsPosCurrentCocycle a :=
  ((C.isCurrentCocycle_extendZero_iff a).mp
    (C.isCurrentCocycle_extendZero_of_liftRecurrence hinv hw ha)).left

private noncomputable def liftThroughD (hd : Function.Injective C.d)
    (g : L →ₗ[k] M) (hg : ∀ Y : L, g Y ∈ LinearMap.range C.d) : L →ₗ[k] M where
  toFun Y := (LinearMap.mem_range.mp (hg Y)).choose
  map_add' Y Z := hd (by
    rw [map_add C.d, (LinearMap.mem_range.mp (hg (Y + Z))).choose_spec,
      (LinearMap.mem_range.mp (hg Y)).choose_spec,
      (LinearMap.mem_range.mp (hg Z)).choose_spec, map_add])
  map_smul' c Y := hd (by
    rw [map_smul C.d, (LinearMap.mem_range.mp (hg (c • Y))).choose_spec,
      (LinearMap.mem_range.mp (hg Y)).choose_spec, map_smul]; rfl)

private lemma d_liftThroughD (hd : Function.Injective C.d)
    (g : L →ₗ[k] M) (hg : ∀ Y : L, g Y ∈ LinearMap.range C.d) (Y : L) :
    C.d (C.liftThroughD hd g hg Y) = g Y :=
  (LinearMap.mem_range.mp (hg Y)).choose_spec

private structure LiftStep (w : M) (a₀ : L →ₗ[k] M) (n : ℕ) where
  prev : L →ₗ[k] M
  curr : L →ₗ[k] M
  rec_eq : ∀ Y : L, C.d (curr Y) = C.act (n + 1) Y w - ((n + 1 : ℕ) : k) • prev Y
  equiv : C.IsEquiv curr
  coc_prev : ∀ Y Z : L, C.act 1 Y (prev Z) - C.act n Z (a₀ Y) = curr ⁅Y, Z⁆

/-- When `allInvariants = ⊥` and `L` is perfect (`⁅⊤, ⊤⁆ = ⊤`), lifting just the first jet
`∀ Y, act 1 Y w ∈ range d` of `w ∈ constInvariants` inductively constructs a full lift recurrence
`a : ℕ → L →ₗ[k] M`. -/
theorem exists_liftRecurrence_of_first_lift [Algebra ℚ k]
    (hinv : C.allInvariants = ⊥)
    (hperf : ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ = ⊤)
    {w : M} (hw : w ∈ C.constInvariants)
    (hfirst : ∀ Y : L, C.act 1 Y w ∈ LinearMap.range C.d) :
    ∃ a : ℕ → L →ₗ[k] M, C.IsLiftRecurrence w a := by
  classical
  have hd := C.d_injective_of_invariants_eq_bot hinv
  let g₀ : L →ₗ[k] M :=
    { toFun := fun Y => C.act 1 Y w
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  let a₀ : L →ₗ[k] M := C.liftThroughD hd g₀ hfirst
  have ha₀_d : ∀ Y : L, C.d (a₀ Y) = C.act 1 Y w := C.d_liftThroughD hd g₀ hfirst
  have ha₀_eq : C.IsEquiv a₀ := by
    intro Y Z
    apply hd
    rw [← C.d_comm_zero, ha₀_d Z, ha₀_d ⁅Y, Z⁆]
    have hlie := C.act_lie_apply 0 1 Y Z w
    rw [(C.mem_constInvariants w).mp hw Y, map_zero, sub_zero, zero_add] at hlie
    exact hlie
  let base : C.LiftStep w a₀ 0 :=
    { prev := 0
      curr := a₀
      rec_eq := fun Y => by simp [ha₀_d Y]
      equiv := ha₀_eq
      coc_prev := fun Y Z => by
        simp only [LinearMap.zero_apply, map_zero, zero_sub]
        rw [ha₀_eq Z Y, ← lie_skew Y Z, map_neg] }
  let next : ∀ {n : ℕ}, C.LiftStep w a₀ n → C.LiftStep w a₀ (n + 1) := fun {n} s =>
    let g : L →ₗ[k] M :=
      { toFun := fun X => C.act (n + 2) X w - ((n + 2 : ℕ) : k) • s.curr X
        map_add' := fun _ _ => by simp [smul_add]; abel
        map_smul' := fun c _ => by simp [smul_sub, smul_comm c] }
    have hbr : ∀ Y Z : L,
        C.d (C.act 1 Y (s.curr Z) - C.act (n + 1) Z (a₀ Y)) = g ⁅Y, Z⁆ := by
      intro Y Z
      change C.d (C.act 1 Y (s.curr Z) - C.act (n + 1) Z (a₀ Y)) =
        C.act (n + 2) ⁅Y, Z⁆ w - ((n + 2 : ℕ) : k) • s.curr ⁅Y, Z⁆
      rw [map_sub, C.d_act_succ_apply 0 Y (s.curr Z), C.d_act_succ_apply n Z (a₀ Y),
        s.rec_eq Z, ha₀_d Y, map_sub, map_smul, s.equiv Y Z]
      have hlie := C.act_lie_apply 1 (n + 1) Y Z w
      have hidx : 1 + (n + 1) = n + 2 := by omega
      rw [hidx] at hlie
      have hcast : ((n + 2 : ℕ) : k) = ((n + 1 : ℕ) : k) + (1 : k) := by push_cast; ring
      rw [hcast, add_smul, one_smul, ← hlie, ← s.coc_prev Y Z]
      simp only [Nat.zero_add, Nat.cast_one, one_smul, smul_sub]
      abel
    have hg : ∀ X : L, g X ∈ LinearMap.range C.d := by
      have hspan : (⊤ : Submodule k L) ≤ (LinearMap.range C.d).comap g := by
        have htop : (⊤ : Submodule k L) =
            Submodule.span k { ⁅Y, Z⁆ | (Y ∈ (⊤ : LieIdeal k L)) (Z ∈ (⊤ : LieIdeal k L)) } := by
          rw [← LieSubmodule.lieIdeal_oper_eq_linear_span', hperf]
          rfl
        rw [htop, Submodule.span_le]
        rintro _ ⟨Y, -, Z, -, rfl⟩
        exact ⟨C.act 1 Y (s.curr Z) - C.act (n + 1) Z (a₀ Y), hbr Y Z⟩
      intro X
      exact hspan trivial
    let aNext : L →ₗ[k] M := C.liftThroughD hd g hg
    have haNext_d : ∀ X : L, C.d (aNext X) = g X := C.d_liftThroughD hd g hg
    { prev := s.curr
      curr := aNext
      rec_eq := fun Y => haNext_d Y
      equiv := fun Y Z => hd (by
        rw [← C.d_comm_zero, haNext_d Z, haNext_d ⁅Y, Z⁆]
        change C.act 0 Y (C.act (n + 2) Z w - ((n + 2 : ℕ) : k) • s.curr Z) =
          C.act (n + 2) ⁅Y, Z⁆ w - ((n + 2 : ℕ) : k) • s.curr ⁅Y, Z⁆
        rw [map_sub, map_smul, s.equiv Y Z]
        have hlie := C.act_lie_apply 0 (n + 2) Y Z w
        rw [(C.mem_constInvariants w).mp hw Y, map_zero, sub_zero, zero_add] at hlie
        rw [hlie])
      coc_prev := fun Y Z => hd (by rw [haNext_d ⁅Y, Z⁆, hbr Y Z]) }
  let steps : ∀ n : ℕ, C.LiftStep w a₀ n := fun n => Nat.rec base (fun _ s => next s) n
  refine ⟨fun n => (steps n).curr, ?_, ?_⟩
  · intro Y
    have h := (steps 0).rec_eq Y
    simpa [steps, base] using h
  · intro l Y
    exact (steps (l + 1)).rec_eq Y

/-! ### Lemma 10.7(b): surjectivity criterion for `d` on `M^{L_0}` -/

/-- If `a` is a lift recurrence for `w ∈ constInvariants` and `extendZero a` is a coboundary of
`L[u]`, then `w ∈ d(constInvariants)` (whenever `allInvariants = ⊥`). -/
theorem mem_range_d_invariants_of_liftRecurrence_coboundary
    (hinv : C.allInvariants = ⊥) {w : M} (hw : w ∈ C.constInvariants)
    {a : ℕ → L →ₗ[k] M} (ha : C.IsLiftRecurrence w a)
    (hcob : C.IsCurrentCoboundary (extendZero a)) :
    ∃ u ∈ C.constInvariants, C.d u = w := by
  obtain ⟨u, hu0, hupos⟩ := (C.isCurrentCoboundary_extendZero_iff a).mp hcob
  refine ⟨u, hu0, ?_⟩
  have hdiff : w - C.d u ∈ C.allInvariants := by
    rw [C.mem_allInvariants]
    intro l Y
    rw [map_sub]
    cases l with
    | zero =>
      rw [(C.mem_constInvariants w).mp hw Y,
        (C.mem_constInvariants _).mp (C.d_maps_invariants hu0) Y, sub_self]
    | succ l =>
      rw [C.act_succ_d_apply l Y u, ← hupos l Y, ha.apply_all l Y]
      cases l with
      | zero =>
        rw [(C.mem_constInvariants u).mp hu0 Y]
        simp
      | succ l =>
        rw [← hupos l Y]
        simp
  rw [hinv, Submodule.mem_bot, sub_eq_zero] at hdiff
  exact hdiff.symm

/-- Paper X, Lemma 10.7(b) (l. 6553–6577), recurrence form: given a lift recurrence for
`w ∈ constInvariants` and `H¹(L[u], M) = 0`, we have `w ∈ d(constInvariants)`. -/
theorem mem_range_d_invariants_of_liftRecurrence [Algebra ℚ k]
    (hinv : C.allInvariants = ⊥)
    (hH1 : ∀ c, C.IsCurrentCocycle c → C.IsCurrentCoboundary c)
    {w : M} (hw : w ∈ C.constInvariants)
    {a : ℕ → L →ₗ[k] M} (ha : C.IsLiftRecurrence w a) :
    ∃ u ∈ C.constInvariants, C.d u = w :=
  C.mem_range_d_invariants_of_liftRecurrence_coboundary hinv hw ha
    (hH1 _ (C.isCurrentCocycle_extendZero_of_liftRecurrence hinv hw ha))

/-- Paper X, Lemma 10.7(b) (l. 6553–6577): when `M^{L[u]} = 0`, `L` is perfect (`⁅⊤, ⊤⁆ = ⊤`),
and `H¹(L[u], M) = 0`, any `w ∈ M^{L_0}` with `∀ Y, Y_1 w ∈ range d` satisfies
`w ∈ d(M^{L_0})`. -/
theorem mem_range_d_invariants_of_first_lift [Algebra ℚ k]
    (hinv : C.allInvariants = ⊥)
    (hperf : ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ = ⊤)
    (hH1 : ∀ c, C.IsCurrentCocycle c → C.IsCurrentCoboundary c)
    {w : M} (hw : w ∈ C.constInvariants)
    (hfirst : ∀ Y : L, C.act 1 Y w ∈ LinearMap.range C.d) :
    ∃ u ∈ C.constInvariants, C.d u = w := by
  obtain ⟨a, ha⟩ := C.exists_liftRecurrence_of_first_lift hinv hperf hw hfirst
  exact C.mem_range_d_invariants_of_liftRecurrence hinv hH1 hw ha

/-- Split-cohomology form of Paper X, Lemma 10.7(b): assuming `H¹(u · L[u], M) = 0` and
`H¹(L_0, M^{u · L[u]}) = 0` (the Hochschild–Serre pieces of `H¹(L[u], M) = 0`). -/
theorem mem_range_d_invariants_of_first_lift_split [Algebra ℚ k]
    (hinv : C.allInvariants = ⊥)
    (hperf : ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ = ⊤)
    (hH1pos : ∀ a, C.IsPosCurrentCocycle a → C.IsPosCurrentCoboundary a)
    (hH1const : ∀ b, C.IsConstCocycleInPosInv b → C.IsConstCoboundaryInPosInv b)
    {w : M} (hw : w ∈ C.constInvariants)
    (hfirst : ∀ Y : L, C.act 1 Y w ∈ LinearMap.range C.d) :
    ∃ u ∈ C.constInvariants, C.d u = w := by
  obtain ⟨a, ha⟩ := C.exists_liftRecurrence_of_first_lift hinv hperf hw hfirst
  obtain ⟨hpos, heq⟩ :=
    (C.isCurrentCocycle_extendZero_iff a).mp
      (C.isCurrentCocycle_extendZero_of_liftRecurrence hinv hw ha)
  exact C.mem_range_d_invariants_of_liftRecurrence_coboundary hinv hw ha
    (C.isCurrentCoboundary_extendZero_of_pos_and_const hH1pos hH1const hpos heq)

end CurrentDerivModule

end CurrentDerivModule

section GradedCurrentDerivModule

/-- An `ℕ`-graded `CurrentDerivModule` where `d` raises weight by `+1` and `act l Y` lowers
weight by `l` (annihilating weights `< l`), as in Paper X §10.5 & Lemma 10.8 (l. 6678–6681). -/
structure GradedCurrentDerivModule (k L M : Type*) [CommRing k] [LieRing L] [LieAlgebra k L]
    [AddCommGroup M] [Module k M] extends CurrentDerivModule k L M where
  /-- Weight-`j` homogeneous component `M_j`. -/
  grade : ℕ → Submodule k M
  /-- `M` is the internal direct sum `⨁ j, grade j`. -/
  isInternal : DirectSum.IsInternal grade
  /-- `d` maps weight `j` into weight `j + 1`. -/
  d_grade : ∀ (j : ℕ) {m : M}, m ∈ grade j → d m ∈ grade (j + 1)
  /-- `act l Y` maps weight `j + l` into weight `j`. -/
  act_grade_add : ∀ (l j : ℕ) (Y : L) {m : M}, m ∈ grade (j + l) → act l Y m ∈ grade j
  /-- `act l Y` annihilates homogeneous elements of weight `< l`. -/
  act_grade_gt : ∀ (l j : ℕ) (Y : L) {m : M}, j < l → m ∈ grade j → act l Y m = 0

namespace GradedCurrentDerivModule

variable {k L M : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup M] [Module k M]

/-- Construct a `GradedCurrentDerivModule` without supplying `act_eventually_zero`, which follows
automatically from the internal `ℕ`-grading and `act_grade_gt`. -/
def ofGraded
    (act : ℕ → L →ₗ[k] Module.End k M)
    (act_lie : ∀ (i j : ℕ) (Y Z : L),
      act i Y ∘ₗ act j Z - act j Z ∘ₗ act i Y = act (i + j) ⁅Y, Z⁆)
    (d : Module.End k M)
    (comm_zero : ∀ Y : L, act 0 Y ∘ₗ d = d ∘ₗ act 0 Y)
    (comm_succ : ∀ (l : ℕ) (Y : L),
      act (l + 1) Y ∘ₗ d - d ∘ₗ act (l + 1) Y = ((l + 1 : ℕ) : k) • act l Y)
    (grade : ℕ → Submodule k M)
    (isInternal : DirectSum.IsInternal grade)
    (d_grade : ∀ (j : ℕ) {m : M}, m ∈ grade j → d m ∈ grade (j + 1))
    (act_grade_add : ∀ (l j : ℕ) (Y : L) {m : M}, m ∈ grade (j + l) → act l Y m ∈ grade j)
    (act_grade_gt : ∀ (l j : ℕ) (Y : L) {m : M}, j < l → m ∈ grade j → act l Y m = 0) :
    GradedCurrentDerivModule k L M where
  act := act
  act_lie := act_lie
  act_eventually_zero := fun m => by
    classical
    obtain ⟨x, rfl⟩ := isInternal.surjective m
    refine ⟨x.support.sup id + 1, fun l hl Y => ?_⟩
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hlt : i < l := lt_of_le_of_lt (Finset.le_sup (f := id) hi) hl
    exact act_grade_gt l i Y hlt (x i).property
  d := d
  comm_zero := comm_zero
  comm_succ := comm_succ
  grade := grade
  isInternal := isInternal
  d_grade := d_grade
  act_grade_add := act_grade_add
  act_grade_gt := act_grade_gt

variable (G : GradedCurrentDerivModule k L M)

/-- If `d` is injective and `d m ∈ grade 0`, then `m = 0`. -/
theorem eq_zero_of_d_mem_grade_zero (hd : Function.Injective G.d)
    {m : M} (hm : G.d m ∈ G.grade 0) : m = 0 := by
  classical
  obtain ⟨x, rfl⟩ := G.isInternal.surjective m
  have hmem : G.d (DirectSum.coeAddMonoidHom G.grade x) ∈
      ⨆ i ∈ ({n : ℕ | n ≠ 0} : Set ℕ), G.grade i := by
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.mem_iSup_of_mem (i + 1)
      (Submodule.mem_iSup_of_mem (Nat.succ_ne_zero i) (G.d_grade i (x i).property))
  have hdisj : Disjoint (G.grade 0) (⨆ i ∈ ({n : ℕ | n ≠ 0} : Set ℕ), G.grade i) :=
    G.isInternal.submodule_iSupIndep.disjoint_biSup (by simp)
  have hd0 : G.d (DirectSum.coeAddMonoidHom G.grade x) = 0 :=
    (Submodule.disjoint_def.mp hdisj) _ hm hmem
  exact hd (by simpa using hd0)

/-- If `d` is injective and `d m ∈ grade (j + 1)`, then `m ∈ grade j`. -/
theorem mem_grade_of_d_mem_grade_succ (hd : Function.Injective G.d)
    {j : ℕ} {m : M} (hm : G.d m ∈ G.grade (j + 1)) : m ∈ G.grade j := by
  classical
  obtain ⟨x, rfl⟩ := G.isInternal.surjective m
  let m' : M := DirectSum.coeAddMonoidHom G.grade x
  let r : M := m' - (x j : M)
  have hm'_eq : m' = ∑ i ∈ x.support, (x i : M) := by
    dsimp only [m']
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
  have hr_sum : r = ∑ i ∈ x.support.erase j, (x i : M) := by
    by_cases hj : j ∈ x.support
    · rw [show r = m' - (x j : M) from rfl, hm'_eq, ← Finset.add_sum_erase _ _ hj]
      abel
    · have hxj : (x j : M) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp hj]; rfl
      rw [show r = m' - (x j : M) from rfl, hxj, sub_zero, Finset.erase_eq_of_notMem hj, hm'_eq]
  have hdr_grade : G.d r ∈ G.grade (j + 1) := by
    rw [show r = m' - (x j : M) from rfl, map_sub]
    exact Submodule.sub_mem _ hm (G.d_grade j (x j).property)
  have hdr_ne : G.d r ∈ ⨆ i ∈ ({n : ℕ | n ≠ j + 1} : Set ℕ), G.grade i := by
    rw [hr_sum, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hne : i + 1 ≠ j + 1 := Nat.succ_ne_succ_iff.mpr (Finset.ne_of_mem_erase hi)
    exact Submodule.mem_iSup_of_mem (i + 1)
      (Submodule.mem_iSup_of_mem hne (G.d_grade i (x i).property))
  have hdisj : Disjoint (G.grade (j + 1)) (⨆ i ∈ ({n : ℕ | n ≠ j + 1} : Set ℕ), G.grade i) :=
    G.isInternal.submodule_iSupIndep.disjoint_biSup (by simp)
  have hdr0 : G.d r = 0 := (Submodule.disjoint_def.mp hdisj) _ hdr_grade hdr_ne
  have hr0 : r = 0 := hd (by simpa using hdr0)
  have hmeq : m' = (x j : M) := sub_eq_zero.mp hr0
  change m' ∈ G.grade j
  rw [hmeq]
  exact (x j).property

/-- A lift recurrence for a homogeneous element `w ∈ grade j` respects weights and vanishes for
all `l` with `j < l + 2` (in particular, `extendZero a` is finitely supported). -/
theorem liftRecurrence_grade_and_vanish (hd : Function.Injective G.d)
    {j : ℕ} {w : M} (hw : w ∈ G.grade j)
    {a : ℕ → L →ₗ[k] M} (ha : G.IsLiftRecurrence w a) :
    (∀ l k : ℕ, j = k + l + 2 → ∀ Y : L, a l Y ∈ G.grade k) ∧
      (∀ l : ℕ, j < l + 2 → ∀ Y : L, a l Y = 0) := by
  have hboth : ∀ l : ℕ,
      (∀ k : ℕ, j = k + l + 2 → ∀ Y : L, a l Y ∈ G.grade k) ∧
        (j < l + 2 → ∀ Y : L, a l Y = 0) := by
    intro l
    induction l with
    | zero =>
      refine ⟨fun k hk Y => ?_, fun hlt Y => ?_⟩
      · apply G.mem_grade_of_d_mem_grade_succ hd
        rw [ha.left Y]
        have hw' : w ∈ G.grade ((k + 1) + 1) := by simpa [hk] using hw
        exact G.act_grade_add 1 (k + 1) Y hw'
      · cases j with
        | zero =>
          apply hd
          rw [ha.left Y, map_zero]
          exact G.act_grade_gt 1 0 Y (by omega) hw
        | succ j' =>
          cases j' with
          | zero =>
            apply G.eq_zero_of_d_mem_grade_zero hd
            rw [ha.left Y]
            exact G.act_grade_add 1 0 Y hw
          | succ _ => omega
    | succ l ih =>
      refine ⟨fun k hk Y => ?_, fun hlt Y => ?_⟩
      · apply G.mem_grade_of_d_mem_grade_succ hd
        rw [ha.right l Y]
        have hw' : w ∈ G.grade ((k + 1) + (l + 2)) := by
          have : k + (l + 1) + 2 = (k + 1) + (l + 2) := by omega
          simpa [hk, this] using hw
        have h1 : G.act (l + 2) Y w ∈ G.grade (k + 1) := G.act_grade_add (l + 2) (k + 1) Y hw'
        have h2 : a l Y ∈ G.grade (k + 1) := ih.left (k + 1) (by omega) Y
        exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)
      · by_cases hlt' : j < l + 2
        · apply hd
          rw [ha.right l Y, G.act_grade_gt (l + 2) j Y hlt' hw, ih.right hlt' Y, smul_zero,
            sub_self, map_zero]
        · have hj : j = l + 2 := by omega
          apply G.eq_zero_of_d_mem_grade_zero hd
          rw [ha.right l Y]
          have hw' : w ∈ G.grade (0 + (l + 2)) := by simpa [hj] using hw
          have h1 : G.act (l + 2) Y w ∈ G.grade 0 := G.act_grade_add (l + 2) 0 Y hw'
          have h2 : a l Y ∈ G.grade 0 := ih.left 0 (by omega) Y
          exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ h2)
  exact ⟨fun l => (hboth l).left, fun l => (hboth l).right⟩

/-- Graded constant-Lie invariants `M_j^{L_0}` as a submodule of `constInvariants`. -/
def gradeConstInvariants (j : ℕ) : Submodule k G.constInvariants :=
  (G.grade j).comap G.constInvariants.subtype

@[simp]
theorem mem_gradeConstInvariants (j : ℕ) (w : G.constInvariants) :
    w ∈ G.gradeConstInvariants j ↔ w.val ∈ G.grade j :=
  Iff.rfl

/-- Graded `L_0`-equivariant maps `Hom_{L_0}(L, M_j)` as a submodule of `equivHom`. -/
def gradeEquivHom (j : ℕ) : Submodule k G.equivHom where
  carrier := {φ | ∀ Y : L, φ.val Y ∈ G.grade j}
  add_mem' {_ _} h₁ h₂ Y := Submodule.add_mem _ (h₁ Y) (h₂ Y)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c {_} h Y := Submodule.smul_mem _ c (h Y)

@[simp]
theorem mem_gradeEquivHom (j : ℕ) (φ : G.equivHom) :
    φ ∈ G.gradeEquivHom j ↔ ∀ Y : L, φ.val Y ∈ G.grade j :=
  Iff.rfl

/-- Weight-zero constant-Lie invariants vanish when `allInvariants = ⊥`. -/
theorem gradeConstInvariants_zero_eq_bot (hinv : G.allInvariants = ⊥) :
    G.gradeConstInvariants 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  have hall : w.val ∈ G.allInvariants := by
    rw [G.mem_allInvariants]
    intro l Y
    cases l with
    | zero => exact (G.mem_constInvariants w.val).mp w.property Y
    | succ l => exact G.act_grade_gt (l + 1) 0 Y (Nat.succ_pos l) hw
  rw [hinv, Submodule.mem_bot] at hall
  exact Subtype.ext hall

/-- Graded form of Paper X, Lemma 10.7(b) (l. 6553–6577), requiring `H¹ = 0` only on finitely
supported cocycles: any `w ∈ M_{j+2}^{L_0}` with `∀ Y, Y_1 w ∈ range d` has a preimage
`u ∈ M_{j+1}^{L_0}` with `d u = w`. -/
theorem mem_range_d_gradeConstInvariants_of_first_lift [Algebra ℚ k]
    (hinv : G.allInvariants = ⊥)
    (hperf : ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ = ⊤)
    (hH1 : ∀ c, G.IsFinSuppCocycle c → G.IsCurrentCoboundary c)
    {j : ℕ} {w : M} (hw : w ∈ G.constInvariants) (hwg : w ∈ G.grade (j + 2))
    (hfirst : ∀ Y : L, G.act 1 Y w ∈ LinearMap.range G.d) :
    ∃ u ∈ G.constInvariants, u ∈ G.grade (j + 1) ∧ G.d u = w := by
  have hd := G.d_injective_of_invariants_eq_bot hinv
  obtain ⟨a, ha⟩ := G.exists_liftRecurrence_of_first_lift hinv hperf hw hfirst
  have hcoc := G.isCurrentCocycle_extendZero_of_liftRecurrence hinv hw ha
  have hvan := (G.liftRecurrence_grade_and_vanish hd hwg ha).right
  have hfin : G.IsFinSuppCocycle (CurrentDerivModule.extendZero a) := by
    refine ⟨hcoc, j + 2, fun l hl => ?_⟩
    cases l with
    | zero => rfl
    | succ l =>
      ext Y
      exact hvan l (by omega) Y
  obtain ⟨u, hu0, hdu⟩ :=
    G.mem_range_d_invariants_of_liftRecurrence_coboundary hinv hw ha (hH1 _ hfin)
  refine ⟨u, hu0, ?_, hdu⟩
  apply G.mem_grade_of_d_mem_grade_succ hd
  rwa [hdu]

/-- Paper X, Lemma 10.8 (l. 6678–6681): exact intersection identity
`μ(M_{j+2}^{L_0}) ∩ d(Hom_{L_0}(L, M_j)) = d(μ(M_{j+1}^{L_0}))`. -/
theorem intersection_mu_eq_d_mu [Algebra ℚ k]
    (hinv : G.allInvariants = ⊥)
    (hperf : ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ = ⊤)
    (hH1 : ∀ c, G.IsFinSuppCocycle c → G.IsCurrentCoboundary c)
    (j : ℕ) :
    (G.gradeConstInvariants (j + 2)).map G.mu ⊓ (G.gradeEquivHom j).map G.dEquivHom =
      ((G.gradeConstInvariants (j + 1)).map G.mu).map G.dEquivHom := by
  apply le_antisymm
  · rintro ψ ⟨⟨w, hwg, rfl⟩, ⟨φ, _, hφ⟩⟩
    have hfirst : ∀ Y : L, G.act 1 Y w.val ∈ LinearMap.range G.d := fun Y =>
      ⟨φ.val Y, congrFun (congrArg (fun ξ : G.equivHom => (ξ.val : L → M)) hφ) Y⟩
    obtain ⟨u, hu0, hug, hdu⟩ :=
      G.mem_range_d_gradeConstInvariants_of_first_lift hinv hperf hH1 w.property hwg hfirst
    let u' : G.constInvariants := ⟨u, hu0⟩
    refine ⟨G.mu u', ⟨u', hug, rfl⟩, ?_⟩
    rw [← G.mu_d u']
    congr 1
    exact Subtype.ext hdu
  · rintro ψ ⟨ξ, ⟨u, hug, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · refine ⟨G.dInvariants u, G.d_grade (j + 1) hug, G.mu_d u⟩
    · refine ⟨G.mu u, fun Y => G.act_grade_add 1 j Y hug, rfl⟩

/-- Corollary of Paper X, Lemma 10.8 (l. 6678–6681): `d` is injective on the quotient
`Hom_{L_0}(L, M_j) / μ(M_{j+1}^{L_0})`, i.e., for `φ ∈ Hom_{L_0}(L, M_j)`,
`d φ ∈ μ(M_{j+2}^{L_0})` if and only if `φ ∈ μ(M_{j+1}^{L_0})`. -/
theorem dEquivHom_mem_mu_iff [Algebra ℚ k]
    (hinv : G.allInvariants = ⊥)
    (hperf : ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆ = ⊤)
    (hH1 : ∀ c, G.IsFinSuppCocycle c → G.IsCurrentCoboundary c)
    {j : ℕ} {φ : G.equivHom} (hφ : φ ∈ G.gradeEquivHom j) :
    G.dEquivHom φ ∈ (G.gradeConstInvariants (j + 2)).map G.mu ↔
      φ ∈ (G.gradeConstInvariants (j + 1)).map G.mu := by
  constructor
  · intro h
    have hmem : G.dEquivHom φ ∈
        (G.gradeConstInvariants (j + 2)).map G.mu ⊓ (G.gradeEquivHom j).map G.dEquivHom :=
      ⟨h, ⟨φ, hφ, rfl⟩⟩
    rw [G.intersection_mu_eq_d_mu hinv hperf hH1 j] at hmem
    obtain ⟨ξ, hξ, heq⟩ := hmem
    rwa [← G.dEquivHom_injective hinv heq]
  · rintro ⟨u, hug, rfl⟩
    exact ⟨G.dInvariants u, G.d_grade (j + 1) hug, G.mu_d u⟩

end GradedCurrentDerivModule

end GradedCurrentDerivModule

end ExoticS4.CurrentModuleRigidity
