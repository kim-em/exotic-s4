/-
Paper F, Lemma 6.5 ("The meridian sphere algebra"), paragraph "Inverting the power maps"
(F l.3981-4008).
-/
module

public import ExoticS4.Lib.Algebra.ConilpotentCoalgebra
public import ExoticS4.Paper.LoopSurgery.HopfPower

/-!
# Termination of the convolution powers of `J = id - ηε` (F, Lemma 6.5, l.3898-3899, 3981-4008)

Lemma 6.5 of paper F ends with the claim that for each positive integer `d` the `d`th power on
the abelian group functor represented by the charge-zero factor `H` of the meridian sphere
algebra induces an automorphism of `H` (F l.3898-3899). The proof (F l.3981-4008, "Inverting the
power maps") writes `Ψ_s = ∑_{j ≥ 0} binom(s, j) J^{*j}` with `J = id - ηε` and notes that
`J^{*j}` applies the `j`-fold iterated reduced coproduct, hence "only finitely many terms act on
a given element".

This file makes that termination step explicit, without any grading hypothesis:

* `augmentationProjection_one`, `augmentationProjection_pow_one`: `J` kills the unit.
* `augmentationProjection_pow_apply_of_coradFil`: `J ^ (n + m)` kills `coradFil k C n` for `m ≥ 1`.
* `isConilpotent_augmentationProjection_pow_apply_eq_zero`: over a field, every element of a
  conilpotent bialgebra is killed by all sufficiently high powers of `J`.
* `powerMap_bijective_of_isConilpotent`: the `d`th power map of a commutative cocommutative
  conilpotent bialgebra over a characteristic-zero field is bijective for `d ≠ 0`
  (F l.3898-3899, 4001-4013), via `HopfPower.powerMap_bijective`.
-/

@[expose] public section

namespace ExoticS4.LoopSurgery

open TensorProduct WithConv

open ExoticS4.ConilpotentCoalgebra

variable {k : Type*} [Field k] {C : Type*} [CommRing C] [Bialgebra k C]

/-- `J = id - ηε` kills the unit of the bialgebra (F l.3981-3984). -/
theorem augmentationProjection_one : augmentationProjection k C (1 : C) = 0 := by
  show (augmentationProjection k C).ofConv (1 : C) = 0
  rw [augmentationProjection, ofConv_sub, ofConv_toConv, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.convOne_apply, Bialgebra.counit_one,
    Algebra.algebraMap_eq_smul_one]
  simp

/-- `J ^ m` kills the unit for `m ≥ 1` (F l.3981-3984). -/
theorem augmentationProjection_pow_one {m : ℕ} (hm : 1 ≤ m) :
    (augmentationProjection k C ^ m) (1 : C) = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm, pow_succ', LinearMap.convMul_apply, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, TensorProduct.map_tmul, LinearMap.mul'_apply,
    augmentationProjection_one]
  simp

/-- `r • 1` is killed by `J ^ m` for `m ≥ 1` (F l.3981-3984). -/
theorem augmentationProjection_pow_smul_one {m : ℕ} (hm : 1 ≤ m) (r : k) :
    (augmentationProjection k C ^ m) (r • (1 : C)) = 0 := by
  rw [map_smul, augmentationProjection_pow_one hm, smul_zero]

/-- The comultiplication of a scalar is `r • 1 ⊗ 1` (`Δ` is an algebra homomorphism).
Used in the base case of the filtration induction (F l.3981-4008: `J^{∗j}` for `j ≥ 1` applies the
iterated reduced coproduct, whose scalar factors are killed by the augmentation). -/
theorem comul_algebraMap (r : k) :
    Coalgebra.comul (R := k) (algebraMap k C r) = (r • (1 : C)) ⊗ₜ[k] (1 : C) := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    TensorProduct.smul_tmul']

/-- `J ^ m` (`m ≥ 1`) kills every scalar multiple of the unit (F l.3981-3984). -/
theorem augmentationProjection_pow_algebraMap {m : ℕ} (hm : 1 ≤ m) (r : k) :
    (augmentationProjection k C ^ m) (algebraMap k C r) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact augmentationProjection_pow_smul_one hm r

/-- The key step: `J ^ (n + 1 + m)` kills `coradFil k C (n + 1)` given that `J ^ (n + m)` kills
`coradFil k C n`. Proved by decomposing `Δ x` into the reduced comultiplication (bounded via
`coradFil_reducedComul_mem`, then killed by the induction hypothesis on the second factor) and
the scalar terms `x ⊗ 1`, `1 ⊗ x`, `ε x • (1 ⊗ 1)`, each killed because `J` kills `1`
(F l.3981-4008). -/
theorem augmentationProjection_pow_apply_of_coradFil_succ {n m : ℕ} (hm : 1 ≤ m) {x : C}
    (ih : ∀ {y : C}, y ∈ coradFil k C n →
      (augmentationProjection k C ^ (n + m)) y = 0)
    (hx : x ∈ coradFil k C (n + 1)) :
    (augmentationProjection k C ^ (n + 1 + m)) x = 0 := by
  have hred : reducedComul k C x ∈
      submoduleTensor (coradFil k C n ⊓ kerCounit k C) (coradFil k C n ⊓ kerCounit k C) :=
    coradFil_reducedComul_mem n hx
  have hΔ : Coalgebra.comul (R := k) x =
      reducedComul k C x + x ⊗ₜ[k] 1 + 1 ⊗ₜ[k] x -
        Coalgebra.counit (R := k) x • (1 : C) ⊗ₜ[k] (1 : C) := by
    rw [reducedComul_apply]; abel
  have hN : n + 1 + m = n + m + 1 := by omega
  rw [hN, pow_succ', LinearMap.convMul_apply, hΔ]
  simp only [map_add, map_sub, map_smul]
  have h1 : TensorProduct.map (augmentationProjection k C).ofConv
        (augmentationProjection k C ^ (n + m)).ofConv (reducedComul k C x) = 0 := by
    obtain ⟨t, ht⟩ := hred
    rw [← ht]
    have hle : ∀ z ∈ submoduleTensor (coradFil k C n ⊓ kerCounit k C)
        (coradFil k C n ⊓ kerCounit k C),
        TensorProduct.map (augmentationProjection k C).ofConv
          (augmentationProjection k C ^ (n + m)).ofConv z = 0 := by
      intro z hz
      rw [submoduleTensor_eq_span] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro y ⟨a, ha, b, hb, rfl⟩
        rw [TensorProduct.map_tmul]
        have hbC : b ∈ coradFil k C n := (Submodule.mem_inf.mp hb).1
        have hJ : (augmentationProjection k C ^ (n + m)) b = 0 := ih hbC
        rw [hJ, TensorProduct.tmul_zero]
      · simp
      · intro y z _ _ hy hz; rw [map_add, hy, hz, add_zero]
      · intro a y _ hy; rw [map_smul, hy, smul_zero]
    exact hle _ ⟨t, rfl⟩
  have h2 : TensorProduct.map (augmentationProjection k C).ofConv
        (augmentationProjection k C ^ (n + m)).ofConv (x ⊗ₜ[k] (1 : C)) = 0 := by
    rw [TensorProduct.map_tmul,
      show (augmentationProjection k C ^ (n + m)).ofConv (1 : C) = 0 from
        augmentationProjection_pow_one (show 1 ≤ n + m by omega),
      TensorProduct.tmul_zero]
  have h3 : TensorProduct.map (augmentationProjection k C).ofConv
        (augmentationProjection k C ^ (n + m)).ofConv ((1 : C) ⊗ₜ[k] x) = 0 := by
    rw [TensorProduct.map_tmul, augmentationProjection_one, TensorProduct.zero_tmul]
  have h4 : TensorProduct.map (augmentationProjection k C).ofConv
        (augmentationProjection k C ^ (n + m)).ofConv ((1 : C) ⊗ₜ[k] (1 : C)) = 0 := by
    rw [TensorProduct.map_tmul, augmentationProjection_one, TensorProduct.zero_tmul]
  rw [h1, h2, h3, h4]
  simp

/-- For every `x ∈ coradFil k C n` and `m ≥ 1`, `J ^ (n + m)` kills `x` (F l.3981-3990). -/
theorem augmentationProjection_pow_apply_of_coradFil {n m : ℕ} (hm : 1 ≤ m) {x : C}
    (hx : x ∈ coradFil k C n) :
    (augmentationProjection k C ^ (n + m)) x = 0 := by
  induction n generalizing m x with
  | zero =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [coradFil_zero] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [Nat.zero_add]
    change (augmentationProjection k C ^ (1 + m')) (algebraMap k C r) = 0
    rw [add_comm 1 m', pow_succ', LinearMap.convMul_apply]
    change (LinearMap.mul' k C) ((TensorProduct.map (augmentationProjection k C).ofConv
      (augmentationProjection k C ^ m').ofConv)
      (Coalgebra.comul (R := k) (algebraMap k C r))) = 0
    rw [comul_algebraMap, TensorProduct.map_tmul, LinearMap.mul'_apply]
    have hJ : (augmentationProjection k C).ofConv (r • (1 : C)) = 0 := by
      change augmentationProjection k C (r • (1 : C)) = 0
      rw [map_smul, augmentationProjection_one, smul_zero]
    rw [hJ, zero_mul]
  | succ n ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    have ih' : ∀ {y : C}, y ∈ coradFil k C n →
        (augmentationProjection k C ^ (n + (m' + 1))) y = 0 := by
      intro y hy
      exact ih (m := m' + 1) (by omega) hy
    have h := augmentationProjection_pow_apply_of_coradFil_succ (n := n) (m := m' + 1)
      (by omega) ih' hx
    -- h : (J ^ (n + 1 + (m' + 1))) x = 0; goal: (J ^ (n + 1 + (1 + m'))) x = 0
    rw [show n + 1 + (1 + m') = n + 1 + (m' + 1) from by omega]
    exact h

/-- Over a field, every element of a conilpotent bialgebra is killed by all sufficiently high
powers of `J = id - ηε` (F l.3981-3984). -/
theorem isConilpotent_augmentationProjection_pow_apply_eq_zero (hC : IsConilpotent k C) (x : C) :
    ∃ N, ∀ m, N ≤ m → (augmentationProjection k C ^ m) x = 0 := by
  have hx : x ∈ ⨆ n, coradFil k C n := by
    have htop : ⨆ n, coradFil k C n = ⊤ := hC
    rw [htop]; exact Submodule.mem_top
  have hdir : Directed (· ≤ ·) (coradFil k C) := coradFil_mono.directed_le
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed (coradFil k C) hdir).mp hx
  refine ⟨n + 1, fun m hm => ?_⟩
  have hd : m - (n + 1) + 1 = m - n := by omega
  have h1 : 1 ≤ m - n := by omega
  have h := augmentationProjection_pow_apply_of_coradFil (n := n) (m := m - n) h1 hn
  rwa [show n + (m - n) = m by omega] at h

/-- The `d`th power map of a commutative cocommutative conilpotent bialgebra over a
characteristic-zero field is bijective for `d ≠ 0` (F l.3898-3899, 4001-4013). -/
theorem powerMap_bijective_of_isConilpotent [Coalgebra.IsCocomm k C] [CharZero k] {d : ℕ}
    (hC : IsConilpotent k C) (hd : d ≠ 0) :
    Function.Bijective (powerMap k C d) :=
  powerMap_bijective hd fun x => isConilpotent_augmentationProjection_pow_apply_eq_zero hC x

end ExoticS4.LoopSurgery
