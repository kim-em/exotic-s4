/-
Risk spike R19, Part B (node II.19, Lemma 6.6): exact multiplicative sets killing the inserted
diagonal cofiber `cofib(Δ_A → Δ_a)`, persistence of end differences onto the cofiber, prime
contraction at the common string prime `q`, the Lemma 6.6 denominator contradiction, and explicit
negative controls at the exterior prime (X l.3468-3524; F l.3001-3009, 3155-3184).
-/
module

public import ExoticS4.Spikes.DiagonalCofiberBimodule
public import ExoticS4.Lib.Algebra.Support

/-!
# R19 (Part B): Multiplicative sets, prime contraction, and negative controls

Building on `ExoticS4.Spikes.DiagonalCofiberBimodule`:
* Section 1 (`MultiplicativeSets`): proves subalgebra closure of locally nilpotent end differences
  (`endDiffSubalgebra`), proves that the target-fraction isomorphism `LocalizedModule U_R M₀ ≃ Mₐ`
  of Lemma F:5.3 forces `Subsingleton (LocalizedModule U_R C)`, and transfers local nilpotence onto
  `Mₐ` and onto the cofiber `C` itself (`locallyNilpotent_cofiber_of_fraction_iso`).
* Section 2 (`AdjacentMapsAndPrimeSupport`): identifies the two adjacent symbol-ring maps
  `sourceSlotMap, targetSlotMap : S →ₐ[k] S ⊗[k] S` and proves source/bilateral annihilation
  (`subsingleton_source_and_bilateral_of_target`), shows that both `U_R` and `U_L` meet the
  contracted common prime `q.comap j_xy` while equating both `A`-readings at `q`
  (`diagonal_cofiber_meets_common_prime`), and closes the denominator contradiction
  (`lemma_6_6_prime_contradiction`).
* Section 3 (`EndToEndDG`): combines Parts A and B directly on `DGCat` and
  `GComplex.cone (j.map x y)` (`dg_diagonal_cofiber_contradiction`).
* Section 4 (`NegativeControls`): proves why the exterior prime `p` alone cannot carry the
  contradiction (`exterior_prime_does_not_lift_vanishing`,
  `toy_cofiber_detected_only_on_interior_ring`).
-/

@[expose] public section

namespace ExoticS4.Spikes.R19

open TensorProduct DGCat

/-! ## 1. Multiplicative sets killing the inserted cofiber and persistence of end differences -/

section MultiplicativeSets

/-- Denominators in a commutative symbol ring `S` tested by nonvanishing at a domain-valued pin
`ev : S →+* K` form a multiplicative submonoid (X l.2014-2015, 3442-3445; F l.3124-3135). -/
def pinSubmonoid {S K : Type*} [CommRing S] [CommRing K] [IsDomain K] (ev : S →+* K) :
    Submonoid S where
  carrier := { f : S | ev f ≠ 0 }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ev (a * b) ≠ 0
    rw [map_mul]
    exact mul_ne_zero ha hb

/-- **Subalgebra closure of locally nilpotent end differences (`F l.3167-3169`).**
On any `(S ⊗[k] S)`-module `M`, the elements `s ∈ S` whose target-minus-source difference
`1 ⊗ₜ s - s ⊗ₜ 1` acts locally nilpotently form a `k`-subalgebra of `S`. Hence local nilpotence on
single-word generators implies local nilpotence for all joint polynomials in `S`. -/
def endDiffSubalgebra (k : Type*) [CommRing k] (S : Type*) [CommRing S] [Algebra k S]
    (M : Type*) [AddCommGroup M] [Module (S ⊗[k] S) M] : Subalgebra k S where
  carrier := { s : S | ∀ m : M, ∃ n : ℕ, ((1 : S) ⊗ₜ[k] s - s ⊗ₜ[k] (1 : S)) ^ n • m = 0 }
  mul_mem' {a b} ha hb := by
    change ∀ m : M, ∃ n : ℕ, ((1 : S) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : S)) ^ n • m = 0 at ha
    change ∀ m : M, ∃ n : ℕ, ((1 : S) ⊗ₜ[k] b - b ⊗ₜ[k] (1 : S)) ^ n • m = 0 at hb
    change ∀ m : M, ∃ n : ℕ, ((1 : S) ⊗ₜ[k] (a * b) - (a * b) ⊗ₜ[k] (1 : S)) ^ n • m = 0
    rw [locallyNilpotent_iff_forall_mem_support] at ha hb ⊢
    intro p hp
    have hdecomp : (1 : S) ⊗ₜ[k] (a * b) - (a * b) ⊗ₜ[k] (1 : S) =
        ((1 : S) ⊗ₜ[k] a) * ((1 : S) ⊗ₜ[k] b - b ⊗ₜ[k] (1 : S)) +
          (b ⊗ₜ[k] (1 : S)) * ((1 : S) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : S)) := by
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_sub, mul_one, one_mul, mul_comm b a]
      abel
    rw [hdecomp]
    exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (hb p hp))
      (p.asIdeal.mul_mem_left _ (ha p hp))
  one_mem' m := ⟨1, by simp⟩
  add_mem' {a b} ha hb := by
    change ∀ m : M, ∃ n : ℕ, ((1 : S) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : S)) ^ n • m = 0 at ha
    change ∀ m : M, ∃ n : ℕ, ((1 : S) ⊗ₜ[k] b - b ⊗ₜ[k] (1 : S)) ^ n • m = 0 at hb
    change ∀ m : M, ∃ n : ℕ, ((1 : S) ⊗ₜ[k] (a + b) - (a + b) ⊗ₜ[k] (1 : S)) ^ n • m = 0
    rw [locallyNilpotent_iff_forall_mem_support] at ha hb ⊢
    intro p hp
    have hadd : (1 : S) ⊗ₜ[k] (a + b) - (a + b) ⊗ₜ[k] (1 : S) =
        ((1 : S) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : S)) + ((1 : S) ⊗ₜ[k] b - b ⊗ₜ[k] (1 : S)) := by
      rw [tmul_add, add_tmul]; abel
    rw [hadd]
    exact p.asIdeal.add_mem (ha p hp) (hb p hp)
  zero_mem' m := ⟨1, by simp⟩
  algebraMap_mem' c m := ⟨1, by
    have : (1 : S) ⊗ₜ[k] algebraMap k S c - algebraMap k S c ⊗ₜ[k] (1 : S) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul', sub_self]
    simp [this]⟩

/-- Five-line induction: if `y • c = 0` and `(y - x)^n • c = 0` in a commutative ring `R`, then
`x^n • c = 0`. Used to transfer target-fraction annihilation `U_R` to source-fraction annihilation
`U_L` directly on `C`. -/
theorem pow_smul_eq_zero_of_sub_pow_smul_eq_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {x y : R} {n : ℕ} :
    ∀ {c : M}, y • c = 0 → (y - x) ^ n • c = 0 → x ^ n • c = 0 := by
  induction n with
  | zero =>
    intro c _ h0
    simpa using h0
  | succ n ih =>
    intro c hy hdiff
    have hy' : y • (x • c) = 0 := by rw [smul_comm, hy, smul_zero]
    have hstep : (y - x) • c = -(x • c) := by rw [sub_smul, hy, zero_sub]
    have hdiff' : (y - x) ^ n • (x • c) = 0 := by
      have : -((y - x) ^ n • (x • c)) = 0 := by
        calc
          -((y - x) ^ n • (x • c)) = (y - x) ^ n • -(x • c) := (smul_neg _ _).symm
          _ = (y - x) ^ n • ((y - x) • c) := by rw [← hstep]
          _ = (y - x) ^ (n + 1) • c := by rw [pow_succ, mul_smul]
          _ = 0 := hdiff
      exact neg_eq_zero.mp this
    simpa [pow_succ, mul_smul] using ih hy' hdiff'

section ExactCofiberLocalization

variable {R : Type*} [CommRing R] {M₀ Mₐ C : Type*}
  [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup Mₐ] [Module R Mₐ]
  [AddCommGroup C] [Module R C]

theorem localized_mk_eq_zero_of_smul {W : Submonoid R} {M : Type*} [AddCommGroup M] [Module R M]
    (m : M) (w : W) (u : W) (hu : (u : R) • m = 0) :
    LocalizedModule.mk m w = 0 := by
  rw [← LocalizedModule.zero_mk w, LocalizedModule.mk_eq]
  refine ⟨u, ?_⟩
  simp only [Submonoid.smul_def, smul_zero]
  rw [smul_comm, hu, smul_zero]

/-- When every element of a submonoid `W ≤ R` acts bijectively on `Mₐ`, the canonical map
`Mₐ →ₗ[R] LocalizedModule W Mₐ` is a linear isomorphism. -/
noncomputable def localizedEquivOfBijective (W : Submonoid R)
    (hbij : ∀ w : W, Function.Bijective (fun m : Mₐ => (w : R) • m)) :
    Mₐ ≃ₗ[R] LocalizedModule W Mₐ :=
  LinearEquiv.ofBijective (LocalizedModule.mkLinearMap W Mₐ)
    ⟨fun x y hxy => by
      obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp hxy
      exact (hbij u).1 (by simpa [Submonoid.smul_def] using hu),
     fun z => by
      induction z using LocalizedModule.induction_on with
      | h m w =>
        obtain ⟨m', hm'⟩ := (hbij w).2 m
        refine ⟨m', LocalizedModule.mk_eq.mpr ⟨1, ?_⟩⟩
        simp only [Submonoid.smul_def, one_smul]
        exact hm'⟩

/-- The universal fraction map `LocalizedModule W M₀ →ₗ[R] Mₐ` induced by `φ : M₀ →ₗ[R] Mₐ` when
`W` acts invertibly on `Mₐ` (Lemma F:5.3, F l.3155-3158). -/
noncomputable def universalFractionMap (W : Submonoid R) (φ : M₀ →ₗ[R] Mₐ)
    (hbij : ∀ w : W, Function.Bijective (fun m : Mₐ => (w : R) • m)) :
    LocalizedModule W M₀ →ₗ[R] Mₐ :=
  (localizedEquivOfBijective W hbij).symm.toLinearMap ∘ₗ
    IsLocalizedModule.map W (LocalizedModule.mkLinearMap W M₀)
      (LocalizedModule.mkLinearMap W Mₐ) φ

/-- **Fraction annihilation of the cofiber (`X l.3485-3486`, `F l.3155-3158`).**
Given an exact sequence `M₀ →^φ Mₐ →^ι C →^conn M₀ →^φ Mₐ` of `R`-modules and a submonoid `W ≤ R`
whose elements act bijectively on `Mₐ` and whose universal fraction map `M₀[W⁻¹] → Mₐ` is
bijective, inverting `W` annihilates `C`: `Subsingleton (LocalizedModule W C)`. -/
theorem subsingleton_localized_of_fraction_iso (W : Submonoid R)
    (φ : M₀ →ₗ[R] Mₐ) (ι : Mₐ →ₗ[R] C) (conn : C →ₗ[R] M₀)
    (h₁ : Function.Exact φ ι) (h₂ : Function.Exact ι conn) (h₃ : Function.Exact conn φ)
    (hbij : ∀ w : W, Function.Bijective (fun m : Mₐ => (w : R) • m))
    (hfrac : Function.Bijective (universalFractionMap W φ hbij)) :
    Subsingleton (LocalizedModule W C) := by
  have hmap_bij : Function.Bijective
      (IsLocalizedModule.map W (LocalizedModule.mkLinearMap W M₀)
        (LocalizedModule.mkLinearMap W Mₐ) φ) := by
    have : IsLocalizedModule.map W (LocalizedModule.mkLinearMap W M₀)
        (LocalizedModule.mkLinearMap W Mₐ) φ =
        (localizedEquivOfBijective W hbij).toLinearMap ∘ₗ universalFractionMap W φ hbij := by
      ext z; simp [universalFractionMap]
    rw [this]
    exact (localizedEquivOfBijective W hbij).bijective.comp hfrac
  refine Subsingleton.intro fun z₁ z₂ => sub_eq_zero.mp ?_
  set z := z₁ - z₂
  induction z using LocalizedModule.induction_on with
  | h c w =>
    have hphi_conn : φ (conn c) = 0 := h₃.apply_apply_eq_zero c
    have hzero_M0 : LocalizedModule.mk (conn c) (1 : W) = LocalizedModule.mk (0 : M₀) (1 : W) := by
      apply hmap_bij.1
      change (IsLocalizedModule.map W (LocalizedModule.mkLinearMap W M₀)
          (LocalizedModule.mkLinearMap W Mₐ) φ) (LocalizedModule.mkLinearMap W M₀ (conn c)) =
        (IsLocalizedModule.map W (LocalizedModule.mkLinearMap W M₀)
          (LocalizedModule.mkLinearMap W Mₐ) φ) (LocalizedModule.mkLinearMap W M₀ 0)
      rw [IsLocalizedModule.map_apply, IsLocalizedModule.map_apply, hphi_conn, map_zero,
        map_zero, map_zero]
    obtain ⟨u₁, hu₁⟩ := LocalizedModule.mk_eq.mp hzero_M0
    have hu₁' : conn ((u₁ : R) • c) = 0 := by
      rw [map_smul]
      simpa [Submonoid.smul_def] using hu₁
    obtain ⟨mₐ, hmₐ⟩ := (h₂ ((u₁ : R) • c)).mp hu₁'
    obtain ⟨z₀, hz₀⟩ := hfrac.2 mₐ
    induction z₀ using LocalizedModule.induction_on with
    | h m₀ u₂ =>
      have happ : IsLocalizedModule.map W (LocalizedModule.mkLinearMap W M₀)
          (LocalizedModule.mkLinearMap W Mₐ) φ (LocalizedModule.mk m₀ u₂) =
          localizedEquivOfBijective W hbij mₐ := by
        simpa [universalFractionMap] using congrArg (localizedEquivOfBijective W hbij) hz₀
      have hmul : (u₂ : R) • LocalizedModule.mk m₀ u₂ = LocalizedModule.mk m₀ (1 : W) := by
        rw [LocalizedModule.smul'_mk]
        exact LocalizedModule.mk_eq.mpr ⟨1, by simp [Submonoid.smul_def]⟩
      have hmul_rhs : (u₂ : R) • (localizedEquivOfBijective W hbij mₐ) =
          LocalizedModule.mk ((u₂ : R) • mₐ) (1 : W) :=
        (map_smul (localizedEquivOfBijective W hbij) (u₂ : R) mₐ).symm
      have hstep : LocalizedModule.mk (φ m₀) (1 : W) =
          LocalizedModule.mk ((u₂ : R) • mₐ) (1 : W) := by
        calc
          LocalizedModule.mk (φ m₀) (1 : W) =
              IsLocalizedModule.map W (LocalizedModule.mkLinearMap W M₀)
                (LocalizedModule.mkLinearMap W Mₐ) φ ((u₂ : R) • LocalizedModule.mk m₀ u₂) := by
            rw [hmul]
            exact (IsLocalizedModule.map_apply W (LocalizedModule.mkLinearMap W M₀)
              (LocalizedModule.mkLinearMap W Mₐ) φ m₀).symm
          _ = (u₂ : R) • (localizedEquivOfBijective W hbij mₐ) := by rw [map_smul, happ]
          _ = LocalizedModule.mk ((u₂ : R) • mₐ) (1 : W) := hmul_rhs
      obtain ⟨u₃, hu₃⟩ := LocalizedModule.mk_eq.mp hstep
      have hu₃' : (u₃ : R) • φ m₀ = ((u₃ * u₂ : W) : R) • mₐ := by
        simpa [Submonoid.smul_def, mul_smul] using hu₃
      have hkill : ((u₃ * u₂ * u₁ : W) : R) • c = 0 := by
        calc
          ((u₃ * u₂ * u₁ : W) : R) • c = ((u₃ * u₂ : W) : R) • ((u₁ : R) • c) := by
            simp [Submonoid.coe_mul, mul_smul]
          _ = ((u₃ * u₂ : W) : R) • ι mₐ := by rw [← hmₐ]
          _ = ι (((u₃ * u₂ : W) : R) • mₐ) := (map_smul ι _ mₐ).symm
          _ = ι ((u₃ : R) • φ m₀) := by rw [← hu₃']
          _ = (u₃ : R) • ι (φ m₀) := map_smul ι _ _
          _ = 0 := by rw [h₁.apply_apply_eq_zero, smul_zero]
      exact localized_mk_eq_zero_of_smul c w (u₃ * u₂ * u₁) hkill

/-- Local nilpotence of `r ∈ R` on `M₀` persists to `Mₐ` across the fraction isomorphism
`M₀[W⁻¹] ≃ₗ[R] Mₐ`, and hence persists to the cofiber `C` by exactness (`X l.3484`). -/
theorem locallyNilpotent_cofiber_of_fraction_iso (W : Submonoid R)
    (φ : M₀ →ₗ[R] Mₐ) (ι : Mₐ →ₗ[R] C) (conn : C →ₗ[R] M₀)
    (h₂ : Function.Exact ι conn)
    (hbij : ∀ w : W, Function.Bijective (fun m : Mₐ => (w : R) • m))
    (hfrac : Function.Bijective (universalFractionMap W φ hbij))
    {r : R} (hr : ∀ m₀ : M₀, ∃ n : ℕ, r ^ n • m₀ = 0) :
    ∀ c : C, ∃ n : ℕ, r ^ n • c = 0 := by
  have hMa : ∀ mₐ : Mₐ, ∃ n : ℕ, r ^ n • mₐ = 0 := by
    intro mₐ
    obtain ⟨z, rfl⟩ := hfrac.2 mₐ
    induction z using LocalizedModule.induction_on with
    | h m₀ w =>
      obtain ⟨n, hn⟩ := hr m₀
      refine ⟨n, ?_⟩
      rw [← map_smul]
      have hz : r ^ n • LocalizedModule.mk m₀ w = 0 := by
        rw [LocalizedModule.smul'_mk, hn, LocalizedModule.zero_mk]
      rw [hz, map_zero]
  exact locallyNilpotent_of_exact ι conn h₂ hMa hr

end ExactCofiberLocalization

end MultiplicativeSets

/-! ## 2. The two adjacent symbol-ring maps, multiplicative sets, and prime contradiction -/

section AdjacentMapsAndPrimeSupport

variable {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]

/-- **First adjacent symbol-ring map (`ι_L`)**: source-vertex inclusion `s ↦ s ⊗ₜ 1` into the
adjacent-pair ring `S ⊗[k] S` (`X l.3470-3476`, `F l.3005-3007`). -/
abbrev sourceSlotMap (k S : Type*) [CommRing k] [CommRing S] [Algebra k S] : S →ₐ[k] S ⊗[k] S :=
  Algebra.TensorProduct.includeLeft

/-- **Second adjacent symbol-ring map (`ι_R`)**: target-vertex inclusion `t ↦ 1 ⊗ₜ t` into the
adjacent-pair ring `S ⊗[k] S` (`X l.3470-3476`, `F l.3005-3007`). -/
abbrev targetSlotMap (k S : Type*) [CommRing k] [CommRing S] [Algebra k S] : S →ₐ[k] S ⊗[k] S :=
  Algebra.TensorProduct.includeRight

/-- Source multiplicative set `U_L = { f ⊗ₜ 1 : f ∈ U } ≤ S ⊗[k] S`. -/
def sourceSubmonoid (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (U : Submonoid S) : Submonoid (S ⊗[k] S) :=
  U.map (sourceSlotMap k S).toMonoidHom

/-- Target multiplicative set `U_R = { 1 ⊗ₜ f : f ∈ U } ≤ S ⊗[k] S` (`F l.3156-3157`). -/
def targetSubmonoid (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (U : Submonoid S) : Submonoid (S ⊗[k] S) :=
  U.map (targetSlotMap k S).toMonoidHom

/-- Bilateral multiplicative set `U_L ⊔ U_R = { f₁ ⊗ₜ f₂ : f₁, f₂ ∈ U } ≤ S ⊗[k] S`. -/
def bilateralSubmonoid (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (U : Submonoid S) : Submonoid (S ⊗[k] S) :=
  sourceSubmonoid k U ⊔ targetSubmonoid k U

section CofiberPackage

variable {M₀ Mₐ C : Type*}
  [AddCommGroup M₀] [Module (S ⊗[k] S) M₀]
  [AddCommGroup Mₐ] [Module (S ⊗[k] S) Mₐ]
  [AddCommGroup C] [Module (S ⊗[k] S) C]

/-- Target-fraction annihilation (`Subsingleton (LocalizedModule U_R C)`) plus end-difference
local nilpotence on `C` implies **source-fraction annihilation**
(`Subsingleton (LocalizedModule U_L C)`)
and **bilateral annihilation** (`Subsingleton (LocalizedModule (U_L ⊔ U_R) C)`). -/
theorem subsingleton_source_and_bilateral_of_target (U : Submonoid S)
    (htarget : Subsingleton (LocalizedModule (targetSubmonoid k U) C))
    (hend : ∀ s : S, ∀ c : C, ∃ n : ℕ,
      (targetSlotMap k S s - sourceSlotMap k S s) ^ n • c = 0) :
    Subsingleton (LocalizedModule (sourceSubmonoid k U) C) ∧
      Subsingleton (LocalizedModule (bilateralSubmonoid k U) C) := by
  have hsrc : Subsingleton (LocalizedModule (sourceSubmonoid k U) C) := by
    refine Subsingleton.intro fun z₁ z₂ => sub_eq_zero.mp ?_
    set z := z₁ - z₂
    induction z using LocalizedModule.induction_on with
    | h c w =>
      have h0 : LocalizedModule.mk c (1 : targetSubmonoid k U) =
          LocalizedModule.mk (0 : C) (1 : targetSubmonoid k U) := Subsingleton.elim _ _
      obtain ⟨⟨_, u, hu, rfl⟩, hkill⟩ := LocalizedModule.mk_eq.mp h0
      have hy : targetSlotMap k S u • c = 0 := by simpa [Submonoid.smul_def] using hkill
      obtain ⟨n, hn⟩ := hend u c
      have hxn : (sourceSlotMap k S (u ^ n)) • c = 0 := by
        rw [map_pow]
        exact pow_smul_eq_zero_of_sub_pow_smul_eq_zero hy hn
      have hmem : sourceSlotMap k S (u ^ n) ∈ sourceSubmonoid k U :=
        ⟨u ^ n, U.pow_mem hu n, rfl⟩
      exact localized_mk_eq_zero_of_smul c w ⟨sourceSlotMap k S (u ^ n), hmem⟩ hxn
  refine ⟨hsrc, Subsingleton.intro fun z₁ z₂ => sub_eq_zero.mp ?_⟩
  set z := z₁ - z₂
  induction z using LocalizedModule.induction_on with
  | h c w =>
    have h0 : LocalizedModule.mk c (1 : targetSubmonoid k U) =
        LocalizedModule.mk (0 : C) (1 : targetSubmonoid k U) := Subsingleton.elim _ _
    obtain ⟨⟨t, ht⟩, hkill⟩ := LocalizedModule.mk_eq.mp h0
    have hy : t • c = 0 := by simpa [Submonoid.smul_def] using hkill
    have ht_mem : t ∈ bilateralSubmonoid k U := Submonoid.mem_sup_right ht
    exact localized_mk_eq_zero_of_smul c w ⟨t, ht_mem⟩ hy

/-- **Main R19 verification at the restriction of the common prime (`X l.3484-3486`, `F l.3006`).**
Let `j_xy : S ⊗[k] S →+* T` be the inclusion of the two `A`-slots `(x, y)` adjacent to the
inserted diagonal cofiber `C = H^* cofib(Δ_A → Δ_a)(x, y)` into the string ring `T`, and let
`q ∈ Spec T` be a common prime whose restriction `q.comap j_xy` lies in `Supp_{S ⊗ S}(C)` by the
factor clause of Lemma F:5.1. From the fraction hypothesis of Lemma F:5.3 and end-difference
local nilpotence on `M₀ = H^* A(x, y)`:
1. Both `targetSubmonoid k U` and `sourceSubmonoid k U` meet `(q.comap j_xy).asIdeal`;
2. Every symbol `s ∈ S` has equal values in the two `A`-slots at `q`
   (`j_y s - j_x s ∈ q.asIdeal`, proving X l.3484);
3. A single `a`-denominator `f ∈ U` vanishes in **both** `A`-slots at `q`
   (`j_x f ∈ q.asIdeal ∧ j_y f ∈ q.asIdeal`, proving X l.3485-3486). -/
theorem diagonal_cofiber_meets_common_prime {T : Type*} [CommRing T]
    (U : Submonoid S)
    (φ : M₀ →ₗ[S ⊗[k] S] Mₐ) (ι : Mₐ →ₗ[S ⊗[k] S] C) (conn : C →ₗ[S ⊗[k] S] M₀)
    (h₁ : Function.Exact φ ι) (h₂ : Function.Exact ι conn) (h₃ : Function.Exact conn φ)
    (hbij : ∀ w : targetSubmonoid k U, Function.Bijective (fun m : Mₐ => (w : S ⊗[k] S) • m))
    (hfrac : Function.Bijective (universalFractionMap (targetSubmonoid k U) φ hbij))
    (hend : ∀ s : S, ∀ m₀ : M₀, ∃ n : ℕ,
      (targetSlotMap k S s - sourceSlotMap k S s) ^ n • m₀ = 0)
    (j_xy : (S ⊗[k] S) →+* T) (q : PrimeSpectrum T)
    (hsupp : q.comap j_xy ∈ Module.support (S ⊗[k] S) C) :
    (∃ w ∈ targetSubmonoid k U, w ∈ (q.comap j_xy).asIdeal) ∧
      (∃ w ∈ sourceSubmonoid k U, w ∈ (q.comap j_xy).asIdeal) ∧
      (∀ s : S, j_xy (targetSlotMap k S s) - j_xy (sourceSlotMap k S s) ∈ q.asIdeal) ∧
      (∃ f ∈ U, j_xy (sourceSlotMap k S f) ∈ q.asIdeal ∧
        j_xy (targetSlotMap k S f) ∈ q.asIdeal) := by
  have hsubR : Subsingleton (LocalizedModule (targetSubmonoid k U) C) :=
    subsingleton_localized_of_fraction_iso (targetSubmonoid k U) φ ι conn h₁ h₂ h₃ hbij hfrac
  have hendC : ∀ s : S, ∀ c : C, ∃ n : ℕ,
      (targetSlotMap k S s - sourceSlotMap k S s) ^ n • c = 0 :=
    fun s => locallyNilpotent_cofiber_of_fraction_iso (targetSubmonoid k U) φ ι conn h₂ hbij hfrac
      (hend s)
  have hsubL : Subsingleton (LocalizedModule (sourceSubmonoid k U) C) :=
    (subsingleton_source_and_bilateral_of_target U hsubR hendC).1
  have hmeetR := exists_mem_of_subsingleton_localizedModule (targetSubmonoid k U) hsubR hsupp
  have hmeetL := exists_mem_of_subsingleton_localizedModule (sourceSubmonoid k U) hsubL hsupp
  have heqA : ∀ s : S, j_xy (targetSlotMap k S s) - j_xy (sourceSlotMap k S s) ∈ q.asIdeal := by
    intro s
    have hmem := mem_of_mem_support_of_locallyNilpotent (hendC s) hsupp
    simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, map_sub] using hmem
  obtain ⟨_, ⟨f, hfU, rfl⟩, hfR⟩ :=
    exists_mem_of_subsingleton_localizedModule (targetSubmonoid k U) hsubR hsupp
  have hfR_q : j_xy (targetSlotMap k S f) ∈ q.asIdeal := by
    simpa [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using hfR
  have hfL_q : j_xy (sourceSlotMap k S f) ∈ q.asIdeal := by
    have hdiff := heqA f
    have : j_xy (sourceSlotMap k S f) =
        j_xy (targetSlotMap k S f) -
          (j_xy (targetSlotMap k S f) - j_xy (sourceSlotMap k S f)) := by ring
    rw [this]
    exact q.asIdeal.sub_mem hfR_q hdiff
  exact ⟨hmeetR, hmeetL, heqA, ⟨f, hfU, hfL_q, hfR_q⟩⟩

/-- **Closing the Lemma 6.6 contradiction at `q` (`X l.3519-3524`).**
For each middle denominator it suffices to match its value modulo the common prime with an
exterior denominator inverted on the string. The representative may depend on the denominator. -/
theorem lemma_6_6_prime_contradiction {T S_D : Type*} [CommRing T] [CommRing S_D]
    (U : Submonoid S) (U_D : Submonoid S_D)
    (j_D : S_D →+* T) (hunit_D : ∀ g ∈ U_D, IsUnit (j_D g))
    (φ : M₀ →ₗ[S ⊗[k] S] Mₐ) (ι : Mₐ →ₗ[S ⊗[k] S] C) (conn : C →ₗ[S ⊗[k] S] M₀)
    (h₁ : Function.Exact φ ι) (h₂ : Function.Exact ι conn) (h₃ : Function.Exact conn φ)
    (hbij : ∀ w : targetSubmonoid k U, Function.Bijective (fun m : Mₐ => (w : S ⊗[k] S) • m))
    (hfrac : Function.Bijective (universalFractionMap (targetSubmonoid k U) φ hbij))
    (hend : ∀ s : S, ∀ m₀ : M₀, ∃ n : ℕ,
      (targetSlotMap k S s - sourceSlotMap k S s) ^ n • m₀ = 0)
    (j_xy : (S ⊗[k] S) →+* T) (q : PrimeSpectrum T)
    (hsupp : q.comap j_xy ∈ Module.support (S ⊗[k] S) C)
    (hmatch_q : ∀ f ∈ U, ∃ g ∈ U_D, j_xy (sourceSlotMap k S f) - j_D g ∈ q.asIdeal) :
    False := by
  obtain ⟨_, _, _, ⟨f, hfU, hf_q, _⟩⟩ :=
    diagonal_cofiber_meets_common_prime U φ ι conn h₁ h₂ h₃ hbij hfrac hend j_xy q hsupp
  obtain ⟨g, hg, hdiff⟩ := hmatch_q f hfU
  have hg_q : j_D g ∈ q.asIdeal := by
    simpa only [sub_sub_cancel] using q.asIdeal.sub_mem hf_q hdiff
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem q.asIdeal hg_q (hunit_D g hg))

end CofiberPackage

end AdjacentMapsAndPrimeSupport

/-! ## 3. End-to-end packaging on `DGCat` and `GComplex.cone (j.map x y)` -/

section EndToEndDG

variable {k : Type} [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
  {A Aa : DGCat k}

/-- Source and target word actions on the original diagonal Hom cohomology (X 3470–3476). -/
@[instance_reducible]
def dgModuleM0 (sym : EvenSymbolData k S A) (x y : A.Obj) : Module (S ⊗[k] S) (A.Hom x y).H :=
  Module.compHom (A.Hom x y).H (adjacentPairActionM0 sym x y).toRingHom

/-- The two word actions on the pulled-back localized diagonal (X 3470–3476). -/
@[instance_reducible]
def dgModuleMa (sym : EvenSymbolData k S A) (j : DGFunctor A Aa) (x y : A.Obj) :
    Module (S ⊗[k] S) (Aa.Hom (j.obj x) (j.obj y)).H :=
  Module.compHom (Aa.Hom (j.obj x) (j.obj y)).H (adjacentPairActionMa sym j x y).toRingHom

/-- The two word actions on the cohomology of the inserted diagonal cofiber (X 3470–3476). -/
@[instance_reducible]
def dgModuleCone (sym : EvenSymbolData k S A) (j : DGFunctor A Aa) (x y : A.Obj) :
    Module (S ⊗[k] S) (GComplex.cone (j.map x y)).H :=
  Module.compHom (GComplex.cone (j.map x y)).H (adjacentPairActionCone sym j x y).toRingHom

/-- The `(S ⊗[k] S)`-linear morphism `(j.map x y).mapH` from `M₀` to `Mₐ`. -/
def dgMapPhi (sym : EvenSymbolData k S A) (j : DGFunctor A Aa) (x y : A.Obj) :
    letI := dgModuleM0 sym x y
    letI := dgModuleMa sym j x y
    (A.Hom x y).H →ₗ[S ⊗[k] S] (Aa.Hom (j.obj x) (j.obj y)).H :=
  letI := dgModuleM0 sym x y
  letI := dgModuleMa sym j x y
  { toFun := (j.map x y).mapH
    map_add' := map_add _
    map_smul' r ξ := (cone_exact_sequence_intertwines sym j x y r).1 ξ }

/-- The `(S ⊗[k] S)`-linear inclusion `(coneIncl (j.map x y)).mapH` from `Mₐ` to `C`. -/
def dgMapIncl (sym : EvenSymbolData k S A) (j : DGFunctor A Aa) (x y : A.Obj) :
    letI := dgModuleMa sym j x y
    letI := dgModuleCone sym j x y
    (Aa.Hom (j.obj x) (j.obj y)).H →ₗ[S ⊗[k] S] (GComplex.cone (j.map x y)).H :=
  letI := dgModuleMa sym j x y
  letI := dgModuleCone sym j x y
  { toFun := (GComplex.coneIncl (j.map x y)).mapH
    map_add' := map_add _
    map_smul' r η := (cone_exact_sequence_intertwines sym j x y r).2.1 η }

/-- The `(S ⊗[k] S)`-linear connecting map `coneConnecting (j.map x y)` from `C` to `M₀`. -/
def dgMapConn (sym : EvenSymbolData k S A) (j : DGFunctor A Aa) (x y : A.Obj) :
    letI := dgModuleCone sym j x y
    letI := dgModuleM0 sym x y
    (GComplex.cone (j.map x y)).H →ₗ[S ⊗[k] S] (A.Hom x y).H :=
  letI := dgModuleCone sym j x y
  letI := dgModuleM0 sym x y
  { toFun := coneConnecting (j.map x y)
    map_add' := map_add _
    map_smul' r ζ := (cone_exact_sequence_intertwines sym j x y r).2.2 ζ }

/-- **End-to-end dg diagonal-cofiber contradiction for Lemma 6.6 (`X l.3468-3524`).**
Starting directly from `j : DGFunctor A Aa`, bidegree-`(0, 0)` symbol data `sym` on `A`, the
target-fraction isomorphism of Lemma F:5.3 on `(x, y)`, and end-difference local nilpotence on
`(A.Hom x y).H`, no common string prime `q` can restrict into the support of
`((diagonalCofiber j).obj x y).H = (GComplex.cone (j.map x y)).H` once external `A`-symbols match
inverted `d`-denominators at `q`. -/
theorem dg_diagonal_cofiber_contradiction {T S_D : Type*} [CommRing T] [CommRing S_D]
    (sym : EvenSymbolData k S A) (j : DGFunctor A Aa) (x y : A.Obj)
    (U : Submonoid S) (U_D : Submonoid S_D)
    (j_D : S_D →+* T) (hunit_D : ∀ g ∈ U_D, IsUnit (j_D g))
    (hbij : letI := dgModuleMa sym j x y
      ∀ w : targetSubmonoid k U,
        Function.Bijective (fun m : (Aa.Hom (j.obj x) (j.obj y)).H => (w : S ⊗[k] S) • m))
    (hfrac : letI := dgModuleM0 sym x y; letI := dgModuleMa sym j x y
      Function.Bijective
        (universalFractionMap (targetSubmonoid k U) (dgMapPhi sym j x y) hbij))
    (hend : letI := dgModuleM0 sym x y
      ∀ s : S, ∀ m₀ : (A.Hom x y).H, ∃ n : ℕ,
        (targetSlotMap k S s - sourceSlotMap k S s) ^ n • m₀ = 0)
    (j_xy : (S ⊗[k] S) →+* T) (q : PrimeSpectrum T)
    (hsupp : letI := dgModuleCone sym j x y
      q.comap j_xy ∈ Module.support (S ⊗[k] S) (GComplex.cone (j.map x y)).H)
    (hmatch_q : ∀ f ∈ U, ∃ g ∈ U_D, j_xy (sourceSlotMap k S f) - j_D g ∈ q.asIdeal) :
    False := by
  let _ := dgModuleM0 sym x y
  let _ := dgModuleMa sym j x y
  let _ := dgModuleCone sym j x y
  exact lemma_6_6_prime_contradiction U U_D j_D hunit_D
    (dgMapPhi sym j x y) (dgMapIncl sym j x y) (dgMapConn sym j x y)
    (exact_mapH_coneIncl (j.map x y))
    (exact_coneIncl_coneConnecting (j.map x y))
    (exact_coneConnecting_mapH (j.map x y))
    hbij hfrac hend j_xy q hsupp hmatch_q

end EndToEndDG

/-! ## 4. Negative controls: why the exterior prime `p` alone is invalid -/

section NegativeControls

/-- **Negative control 1 (`q ∩ S_ext ⊆ p` goes the wrong way, `F l.3006`).**
Over any field `k`, let `S_ext = k[X]` and `T = RatFunc k` with `ι = algebraMap k[X] (RatFunc k)`.
For the exterior prime `p = (X)` and the string prime `q = (0)`, the Lemma F:5.1 relation
`q.comap ι ≤ p` holds and `X ∈ p`, yet `ι X` is a **unit** in `T` (so `ι X ∉ q`). Thus vanishing
at the exterior prime alone does not imply vanishing at the common string prime. -/
theorem exterior_prime_does_not_lift_vanishing (k : Type*) [Field k] :
    ∃ (p : PrimeSpectrum (Polynomial k)) (q : PrimeSpectrum (RatFunc k)),
      q.asIdeal.comap (algebraMap (Polynomial k) (RatFunc k)) ≤ p.asIdeal ∧
      Polynomial.X ∈ p.asIdeal ∧
      IsUnit (algebraMap (Polynomial k) (RatFunc k) Polynomial.X) ∧
      algebraMap (Polynomial k) (RatFunc k) Polynomial.X ∉ q.asIdeal := by
  let p : PrimeSpectrum (Polynomial k) :=
    ⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
  let q : PrimeSpectrum (RatFunc k) :=
    ⟨⊥, ⟨bot_ne_top, fun {a b} hab => by simpa [Ideal.mem_bot] using hab⟩⟩
  have hX_ne : algebraMap (Polynomial k) (RatFunc k) Polynomial.X ≠ 0 :=
    RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  refine ⟨p, q, ?_, Ideal.subset_span (Set.mem_singleton _), IsUnit.mk0 _ hX_ne, ?_⟩
  · intro f hf
    rw [Ideal.mem_comap, Ideal.mem_bot] at hf
    have hf0 : f = 0 := (injective_iff_map_eq_zero _).mp (RatFunc.algebraMap_injective k) f hf
    rw [hf0]
    exact p.asIdeal.zero_mem
  · simpa [q, Ideal.mem_bot] using hX_ne

/-- **Negative control 2 (the exterior ring `k` sees no interior `a`-denominators).**
For the toy middle localization `k[X] → Localization (Submonoid.powers X)` over an exterior
ground field `k`, the cofiber quotient `C = k[X][X⁻¹] / k[X]` is nontrivial (`[X⁻¹] ≠ 0`), its
unique exterior support prime `⊥ ∈ Spec k` contains no nonzero elements, whereas every prime
`q_A ∈ Supp_{k[X]}(C)` of the interior symbol ring contains the `a`-denominator `X`. -/
theorem toy_cofiber_detected_only_on_interior_ring (k : Type*) [Field k] :
    let U := Submonoid.powers (Polynomial.X : Polynomial k)
    let C := Localization U ⧸ LinearMap.range (Algebra.linearMap (Polynomial k) (Localization U))
    Nontrivial C ∧
      (⊥ : PrimeSpectrum k) ∈ Module.support k C ∧
      (∀ c : k, c ∈ (⊥ : PrimeSpectrum k).asIdeal → c = 0) ∧
      (∀ q_A ∈ Module.support (Polynomial k) C, Polynomial.X ∈ q_A.asIdeal) := by
  intro U C
  have hX_mem : (Polynomial.X : Polynomial k) ∈ U := ⟨1, pow_one _⟩
  let x_inv : Localization U := IsLocalization.mk' (Localization U) 1 ⟨Polynomial.X, hX_mem⟩
  have hx_not_range :
      x_inv ∉ LinearMap.range (Algebra.linearMap (Polynomial k) (Localization U)) := by
    rintro ⟨f, hf⟩
    have hf' : algebraMap (Polynomial k) (Localization U) f = x_inv := hf
    have hmul : algebraMap (Polynomial k) (Localization U) (Polynomial.X * f) =
        algebraMap (Polynomial k) (Localization U) 1 := by
      rw [map_mul, hf']
      exact IsLocalization.mk'_spec' (Localization U) 1 ⟨Polynomial.X, hX_mem⟩
    have hinj : Function.Injective (algebraMap (Polynomial k) (Localization U)) :=
      IsLocalization.injective _ (Submonoid.powers_le.mpr
        (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero))
    have hdeg := congrArg Polynomial.natDegree (hinj hmul)
    have hf0 : f ≠ 0 := by
      intro h0
      have h1 := hinj hmul
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hf0, Polynomial.natDegree_X,
      Polynomial.natDegree_one] at hdeg
    omega
  have hnt : Nontrivial C :=
    ⟨Submodule.Quotient.mk x_inv, 0, fun h => hx_not_range ((Submodule.Quotient.mk_eq_zero _).mp h)⟩
  refine ⟨hnt, ?_, fun c hc => hc, ?_⟩
  · rw [Module.mem_support_iff_exists_annihilator]
    obtain ⟨c, hc⟩ := exists_ne (0 : C)
    refine ⟨c, fun r hr => ?_⟩
    rw [Submodule.mem_annihilator_span_singleton] at hr
    exact (smul_eq_zero.mp hr).resolve_right hc
  · intro q_A hqA
    have hsub : Subsingleton (LocalizedModule U C) := by
      refine Subsingleton.intro fun z₁ z₂ => sub_eq_zero.mp ?_
      set z := z₁ - z₂
      induction z using LocalizedModule.induction_on with
      | h c w =>
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
        induction y using Localization.induction_on with
        | H p =>
          obtain ⟨f, u⟩ := p
          have hu_kill : (u : Polynomial k) •
              (Submodule.Quotient.mk (Localization.mk f u) : C) = 0 := by
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
            refine ⟨f, ?_⟩
            rw [Algebra.linearMap_apply, Algebra.smul_def, Localization.mk_eq_mk',
              IsLocalization.mk'_spec']
          exact localized_mk_eq_zero_of_smul _ w u hu_kill
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_mem_of_subsingleton_localizedModule U hsub hqA
    exact q_A.isPrime.mem_of_pow_mem n hn

end NegativeControls

end ExoticS4.Spikes.R19
