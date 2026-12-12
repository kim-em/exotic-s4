/-
Paper F, Lemma 6.5, paragraph "Inverting the power maps": conilpotency from the degree bounds.
-/
module

public import ExoticS4.Paper.LoopSurgery.HopfPower

/-!
# Conilpotency of the charge-zero Hopf factor from the degree bounds (F l.≈3924-3929, 3980-3995)

The last clause of Lemma 6.5 of paper F inverts the power maps on the charge-zero factor `H` of
the meridian sphere algebra by a binomial series in `J = id − ηε`, which must terminate on each
element. The paper deduces this termination from the degree bounds

  `H^{h,q} = 0` for `h > 0` or `h = 0, q > 0`, and `H^{0,0} = k · 1`

(F l.≈3924-3929) as follows (F l.≈3980-3995). Each element lies in a finite-dimensional bigraded
subcoalgebra. Choose a positive integer `M` with `−M h − q > 0` on all its bidegrees other than
`(0, 0)`. Every factor of the reduced coproduct lies in the augmentation ideal, whose `(0, 0)`
part is zero, so each factor contributes at least one to the total weight `−M h − q`, and an
iterated reduced coproduct with more factors than this weight vanishes.

This file formalizes this argument.

* `augmentationProjection_pow_apply_eq_zero_of_weight` (the weight argument): if a family
  `W : ℕ → Submodule k H` satisfies `Δ(W w) ⊆ ∑_{i+j=w} W i ⊗ W j` and `W 0 ⊆ k · 1`, then
  `J^{*n}` kills `W w` for `n > w`. The proof uses `J^{*(n+1)} = μ ∘ (J ⊗ J^{*n}) ∘ Δ` and
  `J(k · 1) = 0`.
* `exists_pos_weight` (choosing the weight): for a finite set `S` of bidegrees in which every
  nonzero `(h, q)` has `h < 0`, or `h = 0` and `q < 0`, there is a positive integer `M` with
  `−M h − q > 0` on all nonzero elements of `S`.
* `exists_augmentationProjection_pow_apply_eq_zero_of_bigraded`: an element of a
  finite-dimensional bigraded subcoalgebra whose bidegrees satisfy these bounds, and whose
  `(0, 0)` part lies in `k · 1`, is killed by all sufficiently high powers of `J`.
* `powerMap_bijective_of_degree_bounds`: the degree bounds on a bigrading of `H`, together with
  the existence of such a bigraded subcoalgebra through each element, discharge the termination
  hypothesis of `powerMap_bijective`, so the power maps `id^{*d}`, `d > 0`, are bijective.

**Scope.** A finite-dimensional bigraded subcoalgebra is described by its bigraded pieces
`C : ℤ × ℤ → Submodule k H`, finitely many of them nonzero, with
`Δ(C s) ⊆ ∑_a C a ⊗ C (s − a)`. The existence of such a subcoalgebra through each element (the
fundamental theorem of coalgebras together with homogeneity of the coproduct, F l.≈3981-3984)
and the geometric degree bounds `H^{h,q} = 0` for `h > 0` or `h = 0, q > 0` and
`H^{0,0} = k · 1` (F l.≈3924-3979) remain hypotheses. As in `HopfPower`, `H` is an ungraded
commutative cocommutative bialgebra: the weight argument does not involve Koszul signs.
-/

@[expose] public section

namespace ExoticS4.LoopSurgery

open TensorProduct WithConv

section Weight

variable {k H : Type*} [Field k] [CommRing H] [Bialgebra k H]

/-- `J = id − ηε` kills the line `k · 1` spanned by the unit (F l.≈3985-3986). -/
lemma augmentationProjection_apply_eq_zero_of_mem_span_one {x : H}
    (hx : x ∈ Submodule.span k {(1 : H)}) : augmentationProjection k H x = 0 := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  change (LinearMap.id - ofConv (1 : WithConv (H →ₗ[k] H)) : H →ₗ[k] H) (c • 1) = 0
  simp [Algebra.smul_def]

/-- Ranges of tensor products of inclusions of submodules are monotone in the submodules. -/
lemma range_map_subtype_mono {A A' B B' : Submodule k H} (hA : A ≤ A') (hB : B ≤ B') :
    LinearMap.range (TensorProduct.map A.subtype B.subtype) ≤
      LinearMap.range (TensorProduct.map A'.subtype B'.subtype) := by
  have h : TensorProduct.map A.subtype B.subtype = TensorProduct.map A'.subtype B'.subtype ∘ₗ
      TensorProduct.map (Submodule.inclusion hA) (Submodule.inclusion hB) :=
    TensorProduct.ext' fun _ _ => rfl
  rw [h]
  exact LinearMap.range_comp_le_range _ _

/-- The weight argument (F l.≈3985-3988): let `W : ℕ → Submodule k H` be a family with
`Δ(W w) ⊆ ∑_{i+j=w} W i ⊗ W j` and `W 0 ⊆ k · 1`. Then `J^{*n}` kills `W w` for every `n > w`:
in `J^{*n} = μ^{(n)} ∘ J^{⊗n} ∘ Δ^{(n)}` every factor of positive weight is needed, since `J`
kills the weight-zero part. -/
theorem augmentationProjection_pow_apply_eq_zero_of_weight (W : ℕ → Submodule k H)
    (hW0 : W 0 ≤ Submodule.span k {(1 : H)})
    (hW : ∀ w, (W w).map (Coalgebra.comul (R := k)) ≤
      ⨆ p ∈ Finset.antidiagonal w,
        LinearMap.range (TensorProduct.map (W p.1).subtype (W p.2).subtype))
    {w n : ℕ} (hwn : w < n) {x : H} (hx : x ∈ W w) :
    (augmentationProjection k H ^ n) x = 0 := by
  induction n generalizing w x with
  | zero => exact absurd hwn (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ']
    change (LinearMap.mul' k H ∘ₗ TensorProduct.map (augmentationProjection k H).ofConv
      (augmentationProjection k H ^ n).ofConv) (Coalgebra.comul x) = 0
    rw [← LinearMap.mem_ker]
    refine (iSup₂_le fun p hp => ?_ : _ ≤ LinearMap.ker _) (hW w (Submodule.mem_map_of_mem hx))
    rintro _ ⟨t, rfl⟩
    rw [LinearMap.mem_ker]
    obtain ⟨i, j⟩ := p
    rw [Finset.mem_antidiagonal] at hp
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        Submodule.subtype_apply]
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rw [show (augmentationProjection k H).ofConv a = 0 from
          augmentationProjection_apply_eq_zero_of_mem_span_one (hW0 a.property), zero_mul]
      · rw [show (augmentationProjection k H ^ n).ofConv b = 0 from ih (by omega) b.property,
          mul_zero]
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]

end Weight

/-- Choosing the weight (F l.≈3984-3985): for a finite set `S` of bidegrees `(h, q)` in which
every nonzero bidegree has `h < 0`, or `h = 0` and `q < 0`, there is a positive integer `M` with
`−M h − q > 0` on all nonzero bidegrees in `S`. -/
theorem exists_pos_weight (S : Finset (ℤ × ℤ))
    (hS : ∀ s ∈ S, s ≠ 0 → s.1 < 0 ∨ s.1 = 0 ∧ s.2 < 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ s ∈ S, s ≠ 0 → 0 < -(M : ℤ) * s.1 - s.2 := by
  set K := ∑ s ∈ S, s.2.natAbs
  refine ⟨K + 1, Nat.succ_pos K, fun s hs hs0 => ?_⟩
  have hK : s.2.natAbs ≤ K :=
    Finset.single_le_sum (f := fun s : ℤ × ℤ => s.2.natAbs) (fun _ _ => Nat.zero_le _) hs
  have hK' : (s.2.natAbs : ℤ) ≤ K := by exact_mod_cast hK
  have h2 : s.2 ≤ (s.2.natAbs : ℤ) := Int.le_natAbs
  push_cast
  rcases hS s hs hs0 with h | ⟨h1, h2'⟩
  · have hp : 0 ≤ ((K : ℤ) + 1) * (-s.1 - 1) := mul_nonneg (by positivity) (by omega)
    linarith
  · rw [h1]
    omega

section Assembly

variable {k H : Type*} [Field k] [CommRing H] [Bialgebra k H]

/-- An element of a finite family of submodules `C s` with homogeneous coproduct
`Δ(C s) ⊆ ∑_a C a ⊗ C (s − a)` is killed by all sufficiently high convolution powers of `J`,
given a weight `ω` on the index set `S` that is additive on `S` and vanishes only at `0`, where
`C 0 ⊆ k · 1`. -/
theorem exists_augmentationProjection_pow_apply_eq_zero_of_additive_weight
    (C : ℤ × ℤ → Submodule k H) (S : Finset (ℤ × ℤ)) (hCS : ∀ s ∉ S, C s = ⊥)
    (hC0 : C 0 ≤ Submodule.span k {(1 : H)})
    (hC : ∀ s, (C s).map (Coalgebra.comul (R := k)) ≤
      ⨆ a, LinearMap.range (TensorProduct.map (C a).subtype (C (s - a)).subtype))
    (ω : ℤ × ℤ → ℕ) (hω0 : ∀ s ∈ S, ω s = 0 → s = 0)
    (hωadd : ∀ a ∈ S, ∀ b ∈ S, ω (a + b) = ω a + ω b)
    {x : H} (hx : x ∈ ⨆ s ∈ S, C s) :
    ∃ N, ∀ n, N ≤ n → (augmentationProjection k H ^ n) x = 0 := by
  obtain ⟨W, hW⟩ : ∃ W : ℕ → Submodule k H, ∀ w, W w = ⨆ s ∈ S, ⨆ (_ : ω s = w), C s :=
    ⟨_, fun _ => rfl⟩
  have hCW : ∀ s ∈ S, C s ≤ W (ω s) := fun s hs => by
    rw [hW]
    exact le_iSup₂_of_le (f := fun t _ => ⨆ (_ : ω t = ω s), C t) s hs
      (le_iSup_of_le rfl le_rfl)
  have hW0 : W 0 ≤ Submodule.span k {(1 : H)} := by
    rw [hW]
    refine iSup₂_le fun s hs => iSup_le fun h0 => ?_
    rw [hω0 s hs h0]
    exact hC0
  have hWΔ : ∀ w, (W w).map (Coalgebra.comul (R := k)) ≤
      ⨆ p ∈ Finset.antidiagonal w,
        LinearMap.range (TensorProduct.map (W p.1).subtype (W p.2).subtype) := by
    intro w
    rw [hW, Submodule.map_iSup]
    refine iSup_le fun s => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hs => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hsw => (hC s).trans (iSup_le fun a => ?_)
    by_cases ha : a ∈ S ∧ s - a ∈ S
    · refine le_iSup₂_of_le (f := fun (p : ℕ × ℕ) _ =>
        LinearMap.range (TensorProduct.map (W p.1).subtype (W p.2).subtype))
        (ω a, ω (s - a)) ?_ (range_map_subtype_mono (hCW a ha.1) (hCW _ ha.2))
      rw [Finset.mem_antidiagonal, ← hsw, ← hωadd a ha.1 _ ha.2, add_sub_cancel]
    · refine le_of_eq_of_le (LinearMap.range_eq_bot.mpr (TensorProduct.ext' fun c d => ?_))
        bot_le
      by_cases h : a ∈ S
      · have hd : (d : H) = 0 :=
          (Submodule.mem_bot k).mp (hCS _ (fun h' => ha ⟨h, h'⟩) ▸ d.property)
        simp [hd]
      · have hc : (c : H) = 0 := (Submodule.mem_bot k).mp (hCS _ h ▸ c.property)
        simp [hc]
  refine ⟨S.sup ω + 1, fun n hn => ?_⟩
  change x ∈ LinearMap.ker (augmentationProjection k H ^ n).ofConv
  refine (iSup₂_le fun s hs => (hCW s hs).trans fun y hy => ?_ : _ ≤ LinearMap.ker _) hx
  have : ω s ≤ S.sup ω := Finset.le_sup hs
  exact augmentationProjection_pow_apply_eq_zero_of_weight W hW0 hWΔ (by omega) hy

/-- An element of a finite-dimensional bigraded subcoalgebra satisfying the degree bounds is
killed by all sufficiently high convolution powers of `J = id − ηε` (F l.≈3980-3988).

The subcoalgebra is given by its bigraded pieces `C s`, `s = (h, q) ∈ ℤ × ℤ`: they vanish
outside the finite set `S`, the coproduct is homogeneous, `Δ(C s) ⊆ ∑_a C a ⊗ C (s − a)`, every
nonzero `s ∈ S` has `h < 0`, or `h = 0` and `q < 0`, and the `(0, 0)` piece lies in `k · 1`. The
proof gives `C s` the weight `−M h − q` of `exists_pos_weight`. -/
theorem exists_augmentationProjection_pow_apply_eq_zero_of_bigraded
    (C : ℤ × ℤ → Submodule k H) (S : Finset (ℤ × ℤ)) (hCS : ∀ s ∉ S, C s = ⊥)
    (hS : ∀ s ∈ S, s ≠ 0 → s.1 < 0 ∨ s.1 = 0 ∧ s.2 < 0)
    (hC0 : C 0 ≤ Submodule.span k {(1 : H)})
    (hC : ∀ s, (C s).map (Coalgebra.comul (R := k)) ≤
      ⨆ a, LinearMap.range (TensorProduct.map (C a).subtype (C (s - a)).subtype))
    {x : H} (hx : x ∈ ⨆ s ∈ S, C s) :
    ∃ N, ∀ n, N ≤ n → (augmentationProjection k H ^ n) x = 0 := by
  obtain ⟨M, -, hM⟩ := exists_pos_weight S hS
  have hnonneg : ∀ s ∈ S, 0 ≤ -(M : ℤ) * s.1 - s.2 := fun s hs => by
    by_cases h : s = 0
    · simp [h]
    · exact (hM s hs h).le
  refine exists_augmentationProjection_pow_apply_eq_zero_of_additive_weight C S hCS hC0 hC
    (fun s => (-(M : ℤ) * s.1 - s.2).toNat) (fun s hs h0 => ?_) (fun a ha b hb => ?_) hx
  · by_contra hs0
    have := hM s hs hs0
    omega
  · have h1 := hnonneg a ha
    have h2 := hnonneg b hb
    simp only [Prod.fst_add, Prod.snd_add]
    rw [show -(M : ℤ) * (a.1 + b.1) - (a.2 + b.2) =
      (-(M : ℤ) * a.1 - a.2) + (-(M : ℤ) * b.1 - b.2) by ring]
    exact Int.toNat_add h1 h2

variable [CharZero k] [Coalgebra.IsCocomm k H]

/-- The degree bounds give the power maps (F l.≈3924-3929, 3980-3995): let `𝒜 : ℤ × ℤ →
Submodule k H` be a bigrading of `H` (only the bounds are used) with `𝒜 (h, q) = 0` for `h > 0`
or `h = 0, q > 0`, and `𝒜 (0, 0) ⊆ k · 1`. Suppose every element lies in a finite-dimensional
bigraded subcoalgebra, given by pieces `C s ⊆ 𝒜 s` vanishing outside a finite set, with
homogeneous coproduct `Δ(C s) ⊆ ∑_a C a ⊗ C (s − a)`. Then for `d > 0` the `d`th power map
`id^{*d}` is bijective.

The existence of these subcoalgebras (fundamental theorem of coalgebras, F l.≈3981-3984) and
the degree bounds (F l.≈3924-3979) are hypotheses. -/
theorem powerMap_bijective_of_degree_bounds {d : ℕ} (hd : d ≠ 0) (𝒜 : ℤ × ℤ → Submodule k H)
    (h𝒜 : ∀ s : ℤ × ℤ, 0 < s.1 ∨ s.1 = 0 ∧ 0 < s.2 → 𝒜 s = ⊥)
    (h𝒜0 : 𝒜 0 ≤ Submodule.span k {(1 : H)})
    (hsub : ∀ x : H, ∃ (C : ℤ × ℤ → Submodule k H) (S : Finset (ℤ × ℤ)),
      (∀ s, C s ≤ 𝒜 s) ∧ (∀ s ∉ S, C s = ⊥) ∧
      (∀ s, (C s).map (Coalgebra.comul (R := k)) ≤
        ⨆ a, LinearMap.range (TensorProduct.map (C a).subtype (C (s - a)).subtype)) ∧
      x ∈ ⨆ s ∈ S, C s) :
    Function.Bijective (powerMap k H d) := by
  classical
  refine powerMap_bijective hd fun x => ?_
  obtain ⟨C, S, hC𝒜, hCS, hC, hx⟩ := hsub x
  -- discard the bidegrees excluded by the bounds, where `C` vanishes
  have hbad : ∀ s : ℤ × ℤ, ¬(s = 0 ∨ s.1 < 0 ∨ s.1 = 0 ∧ s.2 < 0) → C s = ⊥ := fun s hs =>
    eq_bot_iff.mpr ((hC𝒜 s).trans (h𝒜 s (by
      obtain ⟨s1, s2⟩ := s
      simp only [Prod.mk_eq_zero, not_or, not_and, not_lt] at hs ⊢
      omega)).le)
  set S' := S.filter fun s => s = 0 ∨ s.1 < 0 ∨ s.1 = 0 ∧ s.2 < 0
  refine exists_augmentationProjection_pow_apply_eq_zero_of_bigraded C S' (fun s hs => ?_)
    (fun s hs hs0 => ?_) ((hC𝒜 0).trans h𝒜0) hC ?_
  · by_cases h : s ∈ S
    · exact hbad s fun h' => hs (Finset.mem_filter.mpr ⟨h, h'⟩)
    · exact hCS s h
  · exact ((Finset.mem_filter.mp hs).2.resolve_left hs0)
  · refine (iSup₂_le fun s hs => ?_ : _ ≤ ⨆ s ∈ S', C s) hx
    by_cases h : s = 0 ∨ s.1 < 0 ∨ s.1 = 0 ∧ s.2 < 0
    · exact le_iSup₂_of_le (f := fun s _ => C s) s (Finset.mem_filter.mpr ⟨hs, h⟩) le_rfl
    · rw [hbad s h]
      exact bot_le

end Assembly

end ExoticS4.LoopSurgery
