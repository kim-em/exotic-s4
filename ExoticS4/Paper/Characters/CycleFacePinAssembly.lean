import ExoticS4.Paper.Characters.ComplexRigidPin
import ExoticS4.Paper.Characters.CycleFaceMultiplicativeIndependence

/-!
# Cycle-face multiplicative independence, integral descent, and C7 pin assembly

Unite C7 cycle-face multiquadratic Galois multiplicative independence
(`CycleFaceMultiplicativeIndependence`), integral-domain descent (`ConcretePinIntegralDescent`),
external rigidity and pole exclusion (`ConcretePinExternalRigidity`), and unconditional `ℂ`-valued
two-prime rigid matched pins (`ComplexRigidPin`, `DetectionPinAssembly`) into `NarrowMarking` and
`DetectionPin` (paper X, Propositions 3.2 and 3.4(2), lines 1153–1313, 1397–1405, 1589–1611,
1998–2024, 2130–2219; blueprint I.19–I.24; advancing `DetectionInputs.c7` → `Detection.lean:212`):

1. **Char-0 cycle-face independence → `NarrowMarking.independent` bridge:**
   `EigenvalueRatiosIndependent` packages the exact algebraic condition of
   `NarrowMarking.independent`. We prove its invariance under permutation, conjugacy, inversion,
   and arbitrary field embeddings `f : K →+* L` (in particular into `ℂ`), and wire
   `not_isAlgebraic_rat_prod_zpow_of_mod_prime_independent`,
   `not_isAlgebraic_rat_prod_zpow_of_mod_prime_nonsquare`, and
   `not_isAlgebraic_rat_prod_zpow_of_integral_rep_mod_prime` directly into it.
2. **Functorial `IntegralMatchedPin` transport and automatic finite-type char-0 cycle-face
   independence:**
   `IntegralMatchedPin.transport` transports integral matched pins across `BarGroups.MarkedEquiv`,
   commuting with `IntegralMatchedPin.map` and preserving descent of `MatchedPinData` across both
   `MarkedEquiv` and `MatchedPinData.baseChange`. Combining `exists_normalized_pin_slice`,
   geometric constant composita inside `AlgebraicClosure`, and
   `IntegralMatchedPin.exists_cycleFace_multiplicative_independence` eliminates all slice, chart,
   and function-field hypotheses: any finite-type `ZMod 41`-domain reduction (in particular any
   prime ideal containing `41`) of an integral matched pin yields unconditional char-0
   `EigenvalueRatiosIndependent` on every marked three-test cycle face.
3. **Simultaneous rigid + integral-descent + pole-excluding + cycle-face-independent `ℂ`-pin
   (`RigidIndependentSatellitePin`):**
   combines `exists_two_prime_rigid_matchedPin_complex`, `exists_common_domain_of_satellitePin`,
   `ConcretePinExternalRigidity`, and `CycleFaceMultiplicativeIndependence` into a single `ℂ`-valued
   satellite pin package with unconditional existence in arbitrarily large two-prime families
   avoiding any prescribed nonzero peripheral polynomial.
4. **Eliminating `NarrowMarking.independent` from C7:**
   `GeometricNarrowMarking` and `PlacedBarGeometricMarking` factor out the purely topological
   Heegaard splitting and narrow pants decomposition data (independent of `ℂ` and `ρ`), while
   `NarrowMarking.ofCycleFaceIntegralPin`, `DetectionPin.ofCycleFaceRigidPin`, and
   `exists_complex_detectionPin_of_cycleFace_reduction` discharge `NarrowMarking.independent`
   automatically from mod-`p` cycle-face certification on the descended integral pin.
-/

namespace ExoticS4

open Matrix

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)
local notation "SLmap" => Matrix.SpecialLinearGroup.map (n := Fin 2)

/-! ### 1. Char-0 `NarrowMarking.independent` predicate and base-change invariance -/

section EigenvalueRatiosIndependence

/-- Multiplicative independence modulo `ℚ`-algebraic constants for the eigenvalue ratios of three
`SL₂(k)` matrices (the exact algebraic condition in `NarrowMarking.independent`;
paper X, Proposition 3.4(2), lines 1464–1468, 1589–1611). -/
def EigenvalueRatiosIndependent {k : Type} [Field k] [CharZero k]
    (M : Fin 3 → SL₂ k) : Prop :=
  ∀ (r : Fin 3 → AlgebraicClosure k),
    (∀ t, r t ≠ 0 ∧ r t + (r t)⁻¹ =
      algebraMap k (AlgebraicClosure k) ((M t).val.trace ^ 2 - 2)) →
    ∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic ℚ (∏ t, r t ^ e t)

/-- `EigenvalueRatiosIndependent` depends only on the unordered triple of squared traces. -/
theorem EigenvalueRatiosIndependent.of_sq_trace_perm {k : Type} [Field k] [CharZero k]
    {M N : Fin 3 → SL₂ k} (hM : EigenvalueRatiosIndependent M) (σ : Equiv.Perm (Fin 3))
    (htr : ∀ t, (N t).val.trace ^ 2 = (M (σ t)).val.trace ^ 2) :
    EigenvalueRatiosIndependent N := by
  intro r hr e he halg
  let r' : Fin 3 → AlgebraicClosure k := fun t => r (σ.symm t)
  let e' : Fin 3 → ℤ := fun t => e (σ.symm t)
  have hr' : ∀ t, r' t ≠ 0 ∧ r' t + (r' t)⁻¹ =
      algebraMap k (AlgebraicClosure k) ((M t).val.trace ^ 2 - 2) := by
    intro t
    have h := hr (σ.symm t)
    refine ⟨h.1, ?_⟩
    simpa only [htr (σ.symm t), Equiv.apply_symm_apply] using h.2
  have he' : e' ≠ 0 := by
    intro h0
    apply he
    funext t
    have ht := congrFun h0 (σ t)
    simpa only [e', Equiv.symm_apply_apply, Pi.zero_apply] using ht
  have hprod : ∏ t : Fin 3, r' t ^ e' t = ∏ t : Fin 3, r t ^ e t :=
    Equiv.prod_comp σ.symm (fun t => r t ^ e t)
  exact hM r' hr' e' he' (hprod ▸ halg)

/-- `EigenvalueRatiosIndependent` for a triple of group words is invariant under conjugacy,
inversion, and permutation of the three words. -/
theorem EigenvalueRatiosIndependent.of_isConj_or_inv_perm {k : Type} [Field k] [CharZero k]
    {Γ : Type*} [Group Γ] (ρ : Γ →* SL₂ k) {cuff face : Fin 3 → Γ}
    (hface : EigenvalueRatiosIndependent (fun t => ρ (face t)))
    (σ : Equiv.Perm (Fin 3))
    (hconj : ∀ t, IsConj (cuff t) (face (σ t)) ∨ IsConj (cuff t) (face (σ t))⁻¹) :
    EigenvalueRatiosIndependent (fun t => ρ (cuff t)) := by
  refine hface.of_sq_trace_perm σ (fun t => ?_)
  rcases hconj t with hc | hc
  · rw [sl2_trace_eq_of_isConj ρ hc]
  · rw [sl2_trace_eq_of_isConj ρ hc, map_inv, sl2_trace_inv]

private theorem trace_map_sl2_local {K L : Type} [Field K] [Field L] (f : K →+* L) (A : SL₂ K) :
    ((SLmap f A).val).trace = f A.val.trace :=
  (AddMonoidHom.map_trace f.toAddMonoidHom A.val).symm

/-- `EigenvalueRatiosIndependent` is preserved forward along any field homomorphism
`f : K →+* L` (in particular, along any embedding `K →+* ℂ`). -/
theorem EigenvalueRatiosIndependent.baseChange {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] (f : K →+* L) {M : Fin 3 → SL₂ K}
    (hM : EigenvalueRatiosIndependent M) :
    EigenvalueRatiosIndependent (fun t => SLmap f (M t)) := by
  intro r hr e he halg
  let : Algebra K (AlgebraicClosure L) := ((algebraMap L (AlgebraicClosure L)).comp f).toAlgebra
  let φ : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  have hlift : ∀ t : Fin 3, ∃ s : AlgebraicClosure K,
      φ s = r t ∧ s ≠ 0 ∧
      s + s⁻¹ = algebraMap K (AlgebraicClosure K) ((M t).val.trace ^ 2 - 2) := by
    intro t
    set τ : K := (M t).val.trace ^ 2 - 2
    set a : AlgebraicClosure K := algebraMap K (AlgebraicClosure K) τ
    obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1) (by
        have hdeg : (Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + 1 :
            Polynomial (AlgebraicClosure K)).degree = 2 := by compute_degree!
        rw [hdeg]
        norm_num)
    have hs₀_eq : s₀ ^ 2 - a * s₀ + 1 = 0 := by simpa using hs₀
    have hs₀_ne : s₀ ≠ 0 := by
      rintro rfl
      simp at hs₀_eq
    have hs₀_sum : s₀ + s₀⁻¹ = a := by
      field_simp [hs₀_ne]
      linear_combination hs₀_eq
    have hr_sum : r t + (r t)⁻¹ = φ a := by
      have h1 := (hr t).2
      have htr : (SLmap f (M t)).val.trace ^ 2 - 2 = f τ := by
        rw [trace_map_sl2_local]
        simp [τ, map_sub, map_pow, map_ofNat]
      rw [htr] at h1
      exact h1.trans (φ.commutes τ).symm
    have hquad : (r t - φ s₀) * (r t - (φ s₀)⁻¹) = 0 := by
      have hφs : φ s₀ ≠ 0 := (map_ne_zero φ).mpr hs₀_ne
      have hφsum : φ s₀ + (φ s₀)⁻¹ = φ a := by
        rw [← map_inv₀, ← map_add, hs₀_sum]
      have hrt_ne := (hr t).1
      have hr_quad : r t ^ 2 - φ a * r t + 1 = 0 := by
        have := congrArg (· * r t) hr_sum
        field_simp [hrt_ne] at this
        linear_combination this
      have hmul : (r t - φ s₀) * (r t - (φ s₀)⁻¹) =
          r t ^ 2 - (φ s₀ + (φ s₀)⁻¹) * r t + φ s₀ * (φ s₀)⁻¹ := by ring
      rw [hmul, hφsum, mul_inv_cancel₀ hφs]
      exact hr_quad
    rcases mul_eq_zero.mp hquad with h | h
    · exact ⟨s₀, (sub_eq_zero.mp h).symm, hs₀_ne, hs₀_sum⟩
    · refine ⟨s₀⁻¹, ?_, inv_ne_zero hs₀_ne, by rw [inv_inv, add_comm]; exact hs₀_sum⟩
      rw [map_inv₀]
      exact (sub_eq_zero.mp h).symm
  choose s hsφ hs0 hssum using hlift
  refine hM s (fun t => ⟨hs0 t, hssum t⟩) e he ?_
  have hprod : φ (∏ t, s t ^ e t) = ∏ t, r t ^ e t := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [map_zpow₀, hsφ t]
  rw [← hprod] at halg
  obtain ⟨p, hp0, hpeval⟩ := halg
  refine ⟨p, hp0, ?_⟩
  have hφq : φ.toRingHom.comp (algebraMap ℚ (AlgebraicClosure K)) =
      algebraMap ℚ (AlgebraicClosure L) := Subsingleton.elim _ _
  apply φ.injective
  rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, hφq]
  simpa [Polynomial.aeval_def] using hpeval

/-- `EigenvalueRatiosIndependent` is reflected backward along any field homomorphism
`f : K →+* L`. -/
theorem EigenvalueRatiosIndependent.of_baseChange {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] (f : K →+* L) {M : Fin 3 → SL₂ K}
    (hL : EigenvalueRatiosIndependent (fun t => SLmap f (M t))) :
    EigenvalueRatiosIndependent M := by
  intro s hs e he halg
  let : Algebra K (AlgebraicClosure L) := ((algebraMap L (AlgebraicClosure L)).comp f).toAlgebra
  let φ : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let r : Fin 3 → AlgebraicClosure L := fun t => φ (s t)
  have hr : ∀ t, r t ≠ 0 ∧ r t + (r t)⁻¹ =
      algebraMap L (AlgebraicClosure L) ((SLmap f (M t)).val.trace ^ 2 - 2) := by
    intro t
    refine ⟨(map_ne_zero φ).mpr (hs t).1, ?_⟩
    have hsum : φ (s t) + (φ (s t))⁻¹ = φ (algebraMap K (AlgebraicClosure K)
        ((M t).val.trace ^ 2 - 2)) := by
      rw [← map_inv₀, ← map_add, (hs t).2]
    rw [hsum, φ.commutes]
    change algebraMap L (AlgebraicClosure L) (f ((M t).val.trace ^ 2 - 2)) = _
    congr 1
    rw [trace_map_sl2_local]
    simp [map_sub, map_pow, map_ofNat]
  refine hL r hr e he ?_
  have hprod : ∏ t, r t ^ e t = φ (∏ t, s t ^ e t) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [map_zpow₀]
  rw [hprod]
  obtain ⟨p, hp0, hpeval⟩ := halg
  refine ⟨p, hp0, ?_⟩
  have hφq : φ.toRingHom.comp (algebraMap ℚ (AlgebraicClosure K)) =
      algebraMap ℚ (AlgebraicClosure L) := Subsingleton.elim _ _
  have heval := Polynomial.hom_eval₂ p (algebraMap ℚ (AlgebraicClosure K)) φ.toRingHom
    (∏ t, s t ^ e t)
  rw [Polynomial.aeval_def, ← hφq]
  change Polynomial.eval₂ (φ.toRingHom.comp (algebraMap ℚ (AlgebraicClosure K)))
    (φ.toRingHom (∏ t, s t ^ e t)) p = 0
  rw [← heval]
  simpa [Polynomial.aeval_def, hpeval]

/-- Base-change invariance of `EigenvalueRatiosIndependent` across any field homomorphism
`f : K →+* L` (in particular, across any embedding into `ℂ`). -/
theorem EigenvalueRatiosIndependent.baseChange_iff {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] (f : K →+* L) (M : Fin 3 → SL₂ K) :
    EigenvalueRatiosIndependent (fun t => SLmap f (M t)) ↔ EigenvalueRatiosIndependent M :=
  ⟨EigenvalueRatiosIndependent.of_baseChange f, EigenvalueRatiosIndependent.baseChange f⟩

/-- Char-0 `EigenvalueRatiosIndependent` from mod-`p` multiplicative independence of reduced
eigenvalue ratios (wrapping `not_isAlgebraic_rat_prod_zpow_of_mod_prime_independent`). -/
theorem EigenvalueRatiosIndependent.of_mod_prime_independent
    {R K F L : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K))
    {p : ℕ} [Fact p.Prime] [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
    [Algebra (ZMod p) L]
    (φ : R →+* F) (M : Fin 3 → SL₂ R)
    (hind : ∀ rF : Fin 3 → L,
      (∀ i, rF i ≠ 0 ∧ rF i + (rF i)⁻¹ =
        algebraMap F L ((SLmap φ (M i)).val.trace ^ 2 - 2)) →
      ∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic (ZMod p) (∏ i, rF i ^ e i)) :
    EigenvalueRatiosIndependent (fun i => SLmap (algebraMap R K) (M i)) := by
  intro r hr e he
  have hr' : ∀ i, r i ≠ 0 ∧ r i + (r i)⁻¹ =
      algebraMap K (AlgebraicClosure K) ((algebraMap R K (M i).val.trace) ^ 2 - 2) := by
    intro i
    refine ⟨(hr i).1, ?_⟩
    rw [(hr i).2]
    congr 3
    exact (AddMonoidHom.map_trace (algebraMap R K) (M i).val).symm
  exact Characters.not_isAlgebraic_rat_prod_zpow_of_mod_prime_independent (p := p)
    hinj φ M hind r hr' e he

/-- Char-0 `EigenvalueRatiosIndependent` from pairwise non-square mod-`p` discriminants and
transcendental mod-`p` squared traces (wrapping
`not_isAlgebraic_rat_prod_zpow_of_mod_prime_nonsquare`). -/
theorem EigenvalueRatiosIndependent.of_mod_prime_nonsquare
    {R K F : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K))
    {p : ℕ} [Fact p.Prime] [Field F] [NeZero (2 : F)] [Algebra (ZMod p) F]
    (φ : R →+* F) (M : Fin 3 → SL₂ R)
    (ht : ∀ i, Transcendental (ZMod p) ((SLmap φ (M i)).val.trace ^ 2))
    (hnsq : ∀ i j : Fin 3, i ≠ j → ¬ IsSquare
      (Characters.Marking.traceDiscriminant (SLmap φ (M i)) *
        Characters.Marking.traceDiscriminant (SLmap φ (M j)))) :
    EigenvalueRatiosIndependent (fun i => SLmap (algebraMap R K) (M i)) := by
  intro r hr e he
  have hr' : ∀ i, r i ≠ 0 ∧ r i + (r i)⁻¹ =
      algebraMap K (AlgebraicClosure K) ((algebraMap R K (M i).val.trace) ^ 2 - 2) := by
    intro i
    refine ⟨(hr i).1, ?_⟩
    rw [(hr i).2]
    congr 3
    exact (AddMonoidHom.map_trace (algebraMap R K) (M i).val).symm
  exact Characters.not_isAlgebraic_rat_prod_zpow_of_mod_prime_nonsquare (p := p)
    hinj φ M ht hnsq r hr' e he

/-- Char-0 `EigenvalueRatiosIndependent` for a group representation descending to a domain `R`
and reducing mod `p` to transcendental squared traces with pairwise non-square discriminants
(wrapping `not_isAlgebraic_rat_prod_zpow_of_integral_rep_mod_prime`). -/
theorem EigenvalueRatiosIndependent.of_integral_rep_mod_prime
    {R K F Γ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K))
    {p : ℕ} [Fact p.Prime] [Field F] [NeZero (2 : F)] [Algebra (ZMod p) F]
    [Group Γ] (ρ : Γ →* SL₂ K) (ρR : Γ →* SL₂ R)
    (hdesc : ∀ g, ρ g = SLmap (algebraMap R K) (ρR g))
    (φ : R →+* F) (cuff : Fin 3 → Γ)
    (ht : ∀ i, Transcendental (ZMod p) ((SLmap φ (ρR (cuff i))).val.trace ^ 2))
    (hnsq : ∀ i j : Fin 3, i ≠ j → ¬ IsSquare
      (Characters.Marking.traceDiscriminant (SLmap φ (ρR (cuff i))) *
        Characters.Marking.traceDiscriminant (SLmap φ (ρR (cuff j))))) :
    EigenvalueRatiosIndependent (fun i => ρ (cuff i)) :=
  fun r hr e he =>
    Characters.not_isAlgebraic_rat_prod_zpow_of_integral_rep_mod_prime (p := p)
      hinj ρ ρR hdesc φ cuff ht hnsq r hr e he

end EigenvalueRatiosIndependence

/-! ### 2. `IntegralMatchedPin` transport and automatic char-0 cycle-face independence -/

namespace Characters

open SL2 KnotBar.Satellite ProjectiveLine Marking TauCeti
open scoped MatrixGroups IntermediateField PowerSeries LaurentSeries

section IntegralMatchedPinTransport

/-- Pull back an `IntegralMatchedPin R B` along `e : BarGroups.MarkedEquiv A B`, preserving
`PolygonMatched`, `IsMatched`, and all peripheral trace relations. -/
def IntegralMatchedPin.transport {R : Type} [CommRing R] {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (M : IntegralMatchedPin R B) : IntegralMatchedPin R A where
  ρ i := (M.ρ i).comp (e.group i).toMonoidHom
  c := M.c
  h := M.h
  C := M.C
  H' := M.H'
  t := M.t
  Z := M.Z
  matched := (PolygonMatched.transport_iff e (fun i g => (M.ρ i g).val.trace) M.t).mpr M.matched
  isMatched := M.isMatched
  tr_c := by
    change (M.ρ 0 (e.group 0 (A.selfA 0 * A.selfB 0))).val.trace = M.c
    rw [map_mul, e.selfA_eq, e.selfB_eq]
    exact M.tr_c
  tr_C := by
    change (M.ρ 1 (e.group 1 (A.selfA 1 * A.selfB 1))).val.trace = M.C
    rw [map_mul, e.selfA_eq, e.selfB_eq]
    exact M.tr_C
  h_def := by
    change M.h * (M.c ^ 2 - 4) = (M.ρ 0 (e.group 0 (A.long 0))).val.trace ^ 2 - 4
    rw [e.longitude_eq]
    exact M.h_def
  H'_def := by
    change M.H' * (M.C ^ 2 - 4) = (M.ρ 1 (e.group 1 (A.long 1))).val.trace ^ 2 - 4
    rw [e.longitude_eq]
    exact M.H'_def
  Z_def := by
    change M.Z = 2 * (M.ρ 2 (e.group 2 (A.selfA 2 * A.selfB 2))).val.trace - M.t 2 * M.t 0
    rw [map_mul, e.selfA_eq, e.selfB_eq]
    exact M.Z_def

/-- Transporting an integral matched pin along `MarkedEquiv.refl` is the identity. -/
theorem IntegralMatchedPin.transport_refl {R : Type} [CommRing R] {A : BarGroups}
    (M : IntegralMatchedPin R A) :
    M.transport (BarGroups.MarkedEquiv.refl A) = M := by
  cases M
  rfl

/-- Transport of `IntegralMatchedPin` is contravariantly functorial under `MarkedEquiv.trans`. -/
theorem IntegralMatchedPin.transport_trans {R : Type} [CommRing R] {A B C : BarGroups}
    (e₁ : BarGroups.MarkedEquiv A B) (e₂ : BarGroups.MarkedEquiv B C)
    (M : IntegralMatchedPin R C) :
    M.transport (e₁.trans e₂) = (M.transport e₂).transport e₁ := by
  cases M
  rfl

/-- Transporting an `IntegralMatchedPin` along `e` and then `e.symm` recovers the original pin. -/
theorem IntegralMatchedPin.transport_symm_transport {R : Type} [CommRing R] {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (M : IntegralMatchedPin R B) :
    (M.transport e).transport e.symm = M := by
  cases M with
  | mk ρ c h C H' t Z matched isMatched tr_c tr_C h_def H'_def Z_def =>
    simp only [IntegralMatchedPin.transport]
    congr 1
    funext i
    ext g
    simp [BarGroups.MarkedEquiv.symm]

/-- Ring-homomorphism pushforward `IntegralMatchedPin.map` commutes with `MarkedEquiv` transport. -/
theorem IntegralMatchedPin.map_transport {R S : Type} [CommRing R] [CommRing S]
    {A B : BarGroups} (e : BarGroups.MarkedEquiv A B) (M : IntegralMatchedPin R B)
    (φ : R →+* S) :
    (M.transport e).map φ = (M.map φ).transport e := by
  cases M
  rfl

/-- `IntegralMatchedPin.jacobianFactor` is invariant under `MarkedEquiv` transport. -/
theorem IntegralMatchedPin.jacobianFactor_transport {R : Type} [CommRing R] {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (M : IntegralMatchedPin R B) :
    (M.transport e).jacobianFactor = M.jacobianFactor :=
  rfl

/-- `IntegralMatchedPin.sharedMeridian` is invariant under `MarkedEquiv` transport. -/
theorem IntegralMatchedPin.sharedMeridian_transport {R : Type} [CommRing R] {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (M : IntegralMatchedPin R B) :
    (M.transport e).sharedMeridian = M.sharedMeridian := by
  funext k
  fin_cases k
  · change M.ρ 0 (e.group 0 (A.selfA 0 * A.selfB 0)) = M.ρ 0 (B.selfA 0 * B.selfB 0)
    rw [map_mul, e.selfA_eq, e.selfB_eq]
  · exact congrArg (M.ρ 0) (e.meridian_eq 0)
  · change M.ρ 1 (e.group 1 (A.selfA 1 * A.selfB 1)) = M.ρ 1 (B.selfA 1 * B.selfB 1)
    rw [map_mul, e.selfA_eq, e.selfB_eq]
  · exact congrArg (M.ρ 1) (e.meridian_eq 1)

/-- `IntegralMatchedPin.zoneRep` intertwines `MarkedEquiv` transport with `e.piece`. -/
theorem IntegralMatchedPin.zoneRep_transport {R : Type} [CommRing R] {A B : BarGroups}
    (e : BarGroups.MarkedEquiv A B) (M : IntegralMatchedPin R B) (i : Fin 6)
    (g : pinZoneGroup A i) :
    (M.transport e).zoneRep i g = M.zoneRep i (e.piece (pinZoneBar i) (pinZonePiece i) g) :=
  congrArg (M.ρ (pinZoneBar i)) (e.incl_eq (pinZoneBar i) (pinZonePiece i) g)

/-- Integral descent of a `MatchedPinData` commutes with `BarGroups.MarkedEquiv` transport. -/
theorem IntegralMatchedPin.descends_transport {R K : Type} [CommRing R] [Field K] [CharZero K]
    {A B : BarGroups} (e : BarGroups.MarkedEquiv A B) (ι : R →+* K)
    {M : IntegralMatchedPin R B} {pin : MatchedPinData K B}
    (hdesc : ∀ i, (SLmap ι).comp (M.ρ i) = pin.ρ i) :
    ∀ i, (SLmap ι).comp ((M.transport e).ρ i) = (pin.transport e).ρ i := by
  intro i
  ext g a b
  exact congrArg (fun f => (f (e.group i g)).val a b) (hdesc i)

/-- Integral descent of a `MatchedPinData` along `ι : R →+* K` extends to `pin.baseChange f`
along `f.comp ι : R →+* L`. -/
theorem IntegralMatchedPin.descends_baseChange {R K L : Type} [CommRing R]
    [Field K] [CharZero K] [Field L] [CharZero L] {B : BarGroups}
    (ι : R →+* K) (f : K →+* L)
    {M : IntegralMatchedPin R B} {pin : MatchedPinData K B}
    (hdesc : ∀ i, (SLmap ι).comp (M.ρ i) = pin.ρ i) :
    ∀ i, (SLmap (f.comp ι)).comp (M.ρ i) = (pin.baseChange f).ρ i := by
  intro i
  ext g a b
  have hg := congrArg (fun h => (h g).val a b) (hdesc i)
  change f (ι ((M.ρ i g).val a b)) = f ((pin.ρ i g).val a b)
  exact congrArg f hg

/-- Base change preserves common finitely generated `ℤ`-subalgebra descent: pushing forward a
`Subalgebra ℤ K` model along a field homomorphism `f : K →+* L` produces a finitely generated
`ℤ`-subalgebra of `L` with an `IntegralMatchedPin` descending `pin.baseChange f`. -/
theorem exists_common_domain_baseChange {K L : Type} [Field K] [CharZero K]
    [Field L] [CharZero L] {B : BarGroups} (f : K →+* L) {pin : MatchedPinData K B}
    (A : Subalgebra ℤ K) [Algebra.FiniteType ℤ A] (M : IntegralMatchedPin A B)
    (hdesc : ∀ i, (SLmap A.val.toRingHom).comp (M.ρ i) = pin.ρ i)
    (ht : ∀ k, (M.t k : K) = ![pin.x, pin.y, pin.X, pin.Y] k)
    (hc : (M.c : K) = pin.c) (hh : (M.h : K) = pin.h)
    (hC : (M.C : K) = pin.C) (hH' : (M.H' : K) = pin.H')
    (hZ : (M.Z : K) = pin.Z) :
    ∃ (A' : Subalgebra ℤ L) (_ : Algebra.FiniteType ℤ A') (M' : IntegralMatchedPin A' B),
      (∀ i, (SLmap A'.val.toRingHom).comp (M'.ρ i) = (pin.baseChange f).ρ i) ∧
      (∀ k, (M'.t k : L) = ![(pin.baseChange f).x, (pin.baseChange f).y,
        (pin.baseChange f).X, (pin.baseChange f).Y] k) ∧
      (M'.c : L) = (pin.baseChange f).c ∧ (M'.h : L) = (pin.baseChange f).h ∧
      (M'.C : L) = (pin.baseChange f).C ∧ (M'.H' : L) = (pin.baseChange f).H' ∧
      (M'.Z : L) = (pin.baseChange f).Z := by
  let fAlg : K →ₐ[ℤ] L := { toRingHom := f, commutes' := fun n => map_intCast f n }
  let A' : Subalgebra ℤ L := A.map fAlg
  have hsurj : Function.Surjective (fAlg.subalgebraMap A) := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hA'ft : Algebra.FiniteType ℤ A' :=
    Algebra.FiniteType.of_surjective (fAlg.subalgebraMap A) hsurj
  let M' : IntegralMatchedPin A' B := M.map (fAlg.subalgebraMap A).toRingHom
  refine ⟨A', hA'ft, M', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    ext g a b
    have hg := congrArg (fun h => (h g).val a b) (hdesc i)
    change f ((M.ρ i g).val a b : K) = f ((pin.ρ i g).val a b)
    exact congrArg f hg
  · intro k
    change f (M.t k : K) = _
    rw [ht k]
    fin_cases k <;> rfl
  · change f (M.c : K) = f pin.c; exact congrArg f hc
  · change f (M.h : K) = f pin.h; exact congrArg f hh
  · change f (M.C : K) = f pin.C; exact congrArg f hC
  · change f (M.H' : K) = f pin.H'; exact congrArg f hH'
  · change f (M.Z : K) = f pin.Z; exact congrArg f hZ

end IntegralMatchedPinTransport

section CharZeroCycleFaceBridge

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

/-- **Characteristic-zero cycle-face multiplicative independence from a geometric function-field
mod-41 reduction of an `IntegralMatchedPin`** (paper X, Proposition 3.4(2), lines 1552–1611;
blueprint I.24).

Wires `IntegralMatchedPin.exists_cycleFace_multiplicative_independence` directly into
`not_isAlgebraic_rat_prod_zpow_of_mod_prime_independent`: every marked zone `i`, meridian index `k`,
and meridian element `μ` admits a word `w` whose cycle face `(μ, w⁻¹, μ * w⁻¹)` satisfies
`EigenvalueRatiosIndependent` over `K` (the exact `NarrowMarking.independent` condition). -/
theorem IntegralMatchedPin.exists_charZero_cycleFace_independence_of_functionField
    {R K : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K))
    {B₀ A41 G : Type} [Field B₀] [Finite B₀] [CharP B₀ 41]
    [CommRing A41] [Algebra B₀ A41] [Algebra.FiniteType B₀ A41] [IsIntegrallyClosed A41]
    [Field G] [Algebra B₀ G] [Algebra (AlgebraicClosure B₀) G]
    [IsScalarTower B₀ (AlgebraicClosure B₀) G] {C : IntermediateField B₀ G}
    [Algebra A41 C] [IsScalarTower B₀ A41 C] [IsFractionRing A41 C]
    (hF : IsFunctionField B₀ C) (hex : IsIntegrallyClosedIn B₀ C)
    (hgeom : TauCeti.constantCompositum C (AlgebraicClosure B₀) G = ⊤)
    {B : BarGroups} (M : IntegralMatchedPin R B)
    (φ : R →+* A41) (s : A41) (hs : s ≠ 0)
    (trace : Fin 6 → A41) (eigenvalue : Fin 4 → A41ˣ)
    (chart : ∀ i, PinTraceChart.{0, 0, 0} B₀ s (trace i))
    (meridianChart : ∀ k, PinTraceChart.{0, 0, 0} B₀ s
      (((M.map φ).sharedMeridian k).val.trace ^ 2))
    (hEigen : ∀ k, ((M.map φ).sharedMeridian k).val.charpoly.IsRoot (eigenvalue k : A41))
    (u v : ∀ i, pinZoneGroup B i)
    (htest : ∀ i, squareWordDefect ((M.map φ).zoneRep i (u i)) ((M.map φ).zoneRep i (v i)) ≠ 0)
    (openFactor : A41) (hopen : openFactor ≠ 0) :
    ∀ (i : Fin 6) (k : Fin 4) (μ : pinZoneGroup B i),
      ((M.map φ).zoneRep i μ).val.charpoly.IsRoot (eigenvalue k : A41) →
      ∃ w : pinZoneGroup B i,
        EigenvalueRatiosIndependent
          (fun a : Fin 3 =>
            SLmap (algebraMap R K)
              ((![M.zoneRep i μ, M.zoneRep i w⁻¹, M.zoneRep i (μ * w⁻¹)] : Fin 3 → SL₂ R) a)) := by
  let M41 := M.map φ
  obtain ⟨_, _, _, _, _, _, _, hfaces⟩ :=
    M41.exists_cycleFace_multiplicative_independence
      (B₀ := B₀) (A := A41) (G := G) (C := C)
      hF hex hgeom s hs trace eigenvalue chart meridianChart hEigen u v htest openFactor hopen 0
  intro i k μ hμ
  obtain ⟨w, -, -, -, -, hind⟩ := hfaces i k μ hμ
  refine ⟨w, ?_⟩
  let ιG : A41 →+* G := C.val.toRingHom.comp (algebraMap A41 C)
  let φG : R →+* G := ιG.comp φ
  let : CharP G 41 := charP_of_injective_algebraMap (algebraMap B₀ G).injective 41
  let : Algebra (ZMod 41) G := ZMod.algebra G 41
  let faceR : Fin 3 → SL₂ R := ![M.zoneRep i μ, M.zoneRep i w⁻¹, M.zoneRep i (μ * w⁻¹)]
  let face41 : Fin 3 → SL₂ A41 := ![M41.zoneRep i μ, M41.zoneRep i w⁻¹, M41.zoneRep i (μ * w⁻¹)]
  have hmapFace (a : Fin 3) : SLmap φ (faceR a) = face41 a := by
    fin_cases a <;> rfl
  refine EigenvalueRatiosIndependent.of_mod_prime_independent
    (R := R) (K := K) (F := G) (L := AlgebraicClosure G) (p := 41) hinj φG faceR ?_
  intro rF hrF e he
  have hrF' : ∀ a, rF a ≠ 0 ∧ rF a + (rF a)⁻¹ =
      algebraMap G (AlgebraicClosure G) (ιG (face41 a).val.trace ^ 2 - 2) := by
    intro a
    refine ⟨(hrF a).1, ?_⟩
    rw [(hrF a).2]
    congr 3
    have hcomp : SLmap φG (faceR a) = SLmap ιG (face41 a) := by
      rw [← hmapFace a]
      ext x y
      rfl
    rw [hcomp]
    exact (AddMonoidHom.map_trace ιG (face41 a).val).symm
  exact (hind rF hrF' e he).2

private theorem isFunctionField_of_algEquiv {k F F' : Type*} [Field k] [Field F] [Field F']
    [Algebra k F] [Algebra k F'] (hF : IsFunctionField k F) (e : F ≃ₐ[k] F') :
    IsFunctionField k F' := by
  obtain ⟨x, hx, hfin⟩ := hF
  have hx' : Transcendental k (e x) := fun halg =>
    hx ((isAlgebraic_algHom_iff e.toAlgHom e.injective).mp halg)
  refine ⟨e x, hx', ?_⟩
  let : Module k⟮x⟯ F := Algebra.toModule
  have : FiniteDimensional k⟮x⟯ F := hfin
  let eSub : k⟮x⟯ ≃ₐ[k] k⟮e x⟯ :=
    (k⟮x⟯.equivMap e.toAlgHom).trans
      (IntermediateField.equivOfEq (by
        simp [IntermediateField.adjoin_map]))
  let φ : F →ₛₗ[eSub.toRingHom] F' :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun c y => by
        change e ((c : F) * y) = (eSub c : F') * e y
        rw [map_mul]
        rfl }
  have hsurj : Function.Surjective φ := e.surjective
  have : RingHomSurjective eSub.toRingHom := ⟨eSub.surjective⟩
  exact Module.Finite.of_surjective φ hsurj

private theorem exists_geometric_compositum_model
    {B Cring F : Type} [Field B] [CommRing Cring] [Algebra B Cring]
    [Field F] [Algebra B F] [Algebra Cring F] [IsScalarTower B Cring F] [IsFractionRing Cring F]
    (hF : IsFunctionField B F) (hex : IsIntegrallyClosedIn B F) :
    ∃ (G : Type) (_ : Field G) (_ : Algebra B G) (_ : Algebra (AlgebraicClosure B) G)
      (_ : IsScalarTower B (AlgebraicClosure B) G)
      (Cfield : IntermediateField B G)
      (_ : Algebra Cring Cfield) (_ : IsScalarTower B Cring Cfield)
      (_ : IsFractionRing Cring Cfield),
      IsFunctionField B Cfield ∧ IsIntegrallyClosedIn B Cfield ∧
      TauCeti.constantCompositum Cfield (AlgebraicClosure B) G = ⊤ := by
  let Ω := AlgebraicClosure F
  let jL : AlgebraicClosure B →ₐ[B] Ω := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure B) Ω := jL.toRingHom.toAlgebra
  have : IsScalarTower B (AlgebraicClosure B) Ω :=
    IsScalarTower.of_algebraMap_eq fun b => (jL.commutes b).symm
  let Gsub : IntermediateField F Ω := TauCeti.constantCompositum F (AlgebraicClosure B) Ω
  let G := (Gsub : Type)
  let : Algebra F G := Gsub.algebra
  let : Algebra B G := ((algebraMap F G).comp (algebraMap B F)).toAlgebra
  have : IsScalarTower B F G := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let jG : AlgebraicClosure B →ₐ[B] G :=
    { toFun := fun x => ⟨jL x, TauCeti.algebraMap_mem_constantCompositum F (AlgebraicClosure B) Ω x⟩
      map_one' := Subtype.ext jL.map_one
      map_mul' := fun x y => Subtype.ext (jL.map_mul x y)
      map_zero' := Subtype.ext jL.map_zero
      map_add' := fun x y => Subtype.ext (jL.map_add x y)
      commutes' := fun b => Subtype.ext (jL.commutes b) }
  let : Algebra (AlgebraicClosure B) G := jG.toRingHom.toAlgebra
  have : IsScalarTower B (AlgebraicClosure B) G :=
    IsScalarTower.of_algebraMap_eq fun b => (jG.commutes b).symm
  have : IsScalarTower (AlgebraicClosure B) G Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let fFG : F →ₐ[B] G := IsScalarTower.toAlgHom B F G
  let Cfield : IntermediateField B G := fFG.fieldRange
  let eF : F ≃ₐ[B] Cfield := AlgEquiv.ofInjectiveField fFG
  let : Algebra Cring Cfield := (eF.toRingHom.comp (algebraMap Cring F)).toAlgebra
  have : IsScalarTower B Cring Cfield :=
    IsScalarTower.of_algebraMap_eq fun b => by
      change algebraMap B Cfield b = eF (algebraMap Cring F (algebraMap B Cring b))
      rw [← IsScalarTower.algebraMap_apply B Cring F b, eF.commutes]
  have hFrac : IsFractionRing Cring Cfield := by
    let eC : F ≃ₐ[Cring] Cfield := AlgEquiv.ofCommutes (R := Cring) eF.toRingEquiv fun _ => rfl
    exact IsFractionRing.of_algEquiv eC
  have hFC : IsFunctionField B Cfield := isFunctionField_of_algEquiv hF eF
  have hexC : IsIntegrallyClosedIn B Cfield := eF.isIntegrallyClosedIn.mp hex
  have hGtop : TauCeti.constantCompositum F (AlgebraicClosure B) G = ⊤ :=
    (TauCeti.constantCompositum_eq_top_iff F (AlgebraicClosure B) Ω Gsub).mpr rfl
  have hrange : (algebraMap Cfield G).range = (algebraMap F G).range := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := y.property
      exact ⟨z, hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨⟨fFG z, ⟨z, rfl⟩⟩, rfl⟩
  have hgeom : TauCeti.constantCompositum Cfield (AlgebraicClosure B) G = ⊤ :=
    (TauCeti.constantCompositum_eq_top_iff_of_range_eq F (AlgebraicClosure B) G hrange).mpr hGtop
  exact ⟨G, inferInstance, inferInstance, inferInstance, inferInstance,
    Cfield, inferInstance, inferInstance, hFrac, hFC, hexC, hgeom⟩

private theorem map_trace_sq_local {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (M : SL₂ R) :
    (SLmap f M).val.trace ^ 2 = f (M.val.trace ^ 2) := by
  rw [map_pow]
  congr 1
  exact (AddMonoidHom.map_trace f M.val).symm

private theorem transcendental_of_injective_algHom_local {R A B : Type*}
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (hf : Function.Injective f) {a : A} (ha : Transcendental R a) :
    Transcendental R (f a) := by
  rintro ⟨p, hp, hpe⟩
  apply ha
  refine ⟨p, hp, hf ?_⟩
  rw [← Polynomial.aeval_algHom_apply, hpe, map_zero]

private theorem exists_charZero_cycleFace_independence_of_slice_model
    {R K A41 B₀ Cring F : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K))
    [CommRing A41] [Field B₀] [Finite B₀] [CharP B₀ 41]
    [Field F] [Algebra B₀ F]
    {instC : CommRing Cring} {instBC : @Algebra B₀ Cring _ instC.toSemiring}
    {instCF : @Algebra Cring F instC.toCommSemiring _}
    (hCnormal : @IsIntegrallyClosed Cring instC)
    (hCtype : @Algebra.FiniteType B₀ Cring _ instC.toSemiring instBC)
    (hCfrac : @IsFractionRing Cring instC.toCommSemiring F _ instCF)
    (htower : ∀ b : B₀, algebraMap B₀ F b = @algebraMap Cring F instC.toCommSemiring _ instCF
      (@algebraMap B₀ Cring _ instC.toSemiring instBC b))
    (hF : IsFunctionField B₀ F) (hex : IsIntegrallyClosedIn B₀ F)
    {B : BarGroups} (M : IntegralMatchedPin R B)
    (φ : R →+* A41) (ψU : @RingHom A41 Cring _ instC.toNonAssocSemiring)
    (s : Cring) (hs : s ≠ @OfNat.ofNat Cring 0 (@Zero.toOfNat0 Cring instC.toZero))
    (trace : Fin 6 → A41) (eigenvalue : Fin 4 → A41ˣ)
    (hEigen : ∀ k, ((M.map φ).sharedMeridian k).val.charpoly.IsRoot (eigenvalue k : A41))
    (chart : ∀ i, @PinTraceChart.{0, 0, 0} B₀ Cring _ instC instBC s (ψU (trace i)))
    (meridianChart : ∀ k, @PinTraceChart.{0, 0, 0} B₀ Cring _ instC instBC s
      (ψU (((M.map φ).sharedMeridian k).val.trace ^ 2)))
    (u v : ∀ i, pinZoneGroup B i)
    (htest : ∀ i,
      @Ne Cring
        (letI := instC; squareWordDefect ((M.map (ψU.comp φ)).zoneRep i (u i))
          ((M.map (ψU.comp φ)).zoneRep i (v i)))
        (@OfNat.ofNat Cring 0 (@Zero.toOfNat0 Cring instC.toZero)))
    (openFactor : A41)
    (hopen : ψU openFactor ≠ @OfNat.ofNat Cring 0 (@Zero.toOfNat0 Cring instC.toZero)) :
    ∀ (i : Fin 6) (k : Fin 4) (μ : pinZoneGroup B i),
      ((M.map φ).zoneRep i μ).val.charpoly.IsRoot (eigenvalue k : A41) →
      ∃ w : pinZoneGroup B i,
        EigenvalueRatiosIndependent
          (fun a : Fin 3 =>
            SLmap (algebraMap R K)
              ((![M.zoneRep i μ, M.zoneRep i w⁻¹, M.zoneRep i (μ * w⁻¹)] : Fin 3 → SL₂ R) a)) := by
  let : CommRing Cring := instC
  let : Algebra B₀ Cring := instBC
  let : Algebra Cring F := instCF
  have : IsIntegrallyClosed Cring := hCnormal
  have : Algebra.FiniteType B₀ Cring := hCtype
  have : IsFractionRing Cring F := hCfrac
  have : IsScalarTower B₀ Cring F := IsScalarTower.of_algebraMap_eq htower
  obtain ⟨G, _, _, _, _, Cfield, _, _, _, hFC, hexC, hgeom⟩ :=
    exists_geometric_compositum_model (B := B₀) (Cring := Cring) (F := F) hF hex
  let M41 := M.map φ
  let φC : R →+* Cring := ψU.comp φ
  let traceC (i : Fin 6) : Cring := ψU (trace i)
  let eigenvalueC (k : Fin 4) : Cringˣ := Units.map ψU.toMonoidHom (eigenvalue k)
  let meridianChartC (k : Fin 4) :
      PinTraceChart.{0, 0, 0} B₀ s (((M.map φC).sharedMeridian k).val.trace ^ 2) := by
    have hsm : ((M.map φC).sharedMeridian k).val.trace ^ 2 =
        ψU ((M41.sharedMeridian k).val.trace ^ 2) := by
      have h1 : (M.map φC).sharedMeridian k = SLmap ψU (M41.sharedMeridian k) := by
        fin_cases k <;> rfl
      rw [h1]
      exact map_trace_sq_local ψU (M41.sharedMeridian k)
    rw [hsm]
    exact meridianChart k
  have hEigenC (k : Fin 4) :
      ((M.map φC).sharedMeridian k).val.charpoly.IsRoot (eigenvalueC k : Cring) := by
    have h1 : (M.map φC).sharedMeridian k = SLmap ψU (M41.sharedMeridian k) := by
      fin_cases k <;> rfl
    rw [h1]
    change (((M41.sharedMeridian k).val.map ψU).charpoly).IsRoot (ψU (eigenvalue k : A41))
    rw [Matrix.charpoly_map]
    exact (hEigen k).map ψU
  intro i k μ hμ
  have hμC : ((M.map φC).zoneRep i μ).val.charpoly.IsRoot (eigenvalueC k : Cring) := by
    have h1 : (M.map φC).zoneRep i μ = SLmap ψU (M41.zoneRep i μ) := by
      ext a b
      rfl
    rw [h1]
    change (((M41.zoneRep i μ).val.map ψU).charpoly).IsRoot (ψU (eigenvalue k : A41))
    rw [Matrix.charpoly_map]
    exact hμ.map ψU
  exact M.exists_charZero_cycleFace_independence_of_functionField
    (B₀ := B₀) (A41 := Cring) (G := G) (C := Cfield)
    hinj hFC hexC hgeom φC s hs traceC eigenvalueC chart meridianChartC hEigenC
    u v htest (ψU openFactor) hopen i k μ hμC

/-- **Automatic finite-type characteristic-zero cycle-face multiplicative independence**
(paper X, Proposition 3.4(2), lines 1523–1611; blueprint I.24).

Eliminates all auxiliary slice, trace-chart, function-field, and geometric-compositum hypotheses:
given ANY integral matched pin `M : IntegralMatchedPin R B` descending along an injective
`algebraMap R K` (`CharZero K`) and ANY reduction `φ : R →+* A41` into a finite-type integral
domain `A41` over `ZMod 41` with transcendental zone traces, transcendental meridian squared traces
with unit eigenvalues, nonzero zone `squareWordDefect`s, and a nonzero `openFactor`, every zone
`i : Fin 6`, meridian index `k : Fin 4`, and meridian element `μ` admits a word `w` whose
characteristic-zero cycle face `(μ, w⁻¹, μ * w⁻¹)` satisfies `EigenvalueRatiosIndependent` over
`K`. -/
theorem IntegralMatchedPin.exists_charZero_cycleFace_independence_of_finiteType
    {R K A41 : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K))
    [CommRing A41] [IsDomain A41] [Algebra (ZMod 41) A41] [Algebra.FiniteType (ZMod 41) A41]
    {B : BarGroups} (M : IntegralMatchedPin R B) (φ : R →+* A41)
    (trace : Fin 6 → A41) (htrace : ∀ i, Transcendental (ZMod 41) (trace i))
    (hmeridian : ∀ k, Transcendental (ZMod 41) (((M.map φ).sharedMeridian k).val.trace ^ 2))
    (eigenvalue : Fin 4 → A41ˣ)
    (hEigen : ∀ k, ((M.map φ).sharedMeridian k).val.charpoly.IsRoot (eigenvalue k : A41))
    (u v : ∀ i, pinZoneGroup B i)
    (htest : ∀ i, squareWordDefect ((M.map φ).zoneRep i (u i)) ((M.map φ).zoneRep i (v i)) ≠ 0)
    (openFactor : A41) (hopen : openFactor ≠ 0) :
    ∀ (i : Fin 6) (k : Fin 4) (μ : pinZoneGroup B i),
      ((M.map φ).zoneRep i μ).val.charpoly.IsRoot (eigenvalue k : A41) →
      ∃ w : pinZoneGroup B i,
        EigenvalueRatiosIndependent
          (fun a : Fin 3 =>
            SLmap (algebraMap R K)
              ((![M.zoneRep i μ, M.zoneRep i w⁻¹, M.zoneRep i (μ * w⁻¹)] : Fin 3 → SL₂ R) a)) := by
  let M41 := M.map φ
  let d0 : A41 := openFactor * sixZoneDefectProduct M41.zoneRep u v
  have hd0 : d0 ≠ 0 := mul_ne_zero hopen (sixZoneDefectProduct_ne_zero M41.zoneRep u v htest)
  let U := Localization.Away d0
  obtain ⟨hUdom, hUinj⟩ := isDomain_localizationAway hd0
  have : IsDomain U := hUdom
  have : Algebra.FiniteType (ZMod 41) U := finiteType_localizationAway d0
  let ιAlg : A41 →ₐ[ZMod 41] U := IsScalarTower.toAlgHom (ZMod 41) A41 U
  let ι : A41 →+* U := algebraMap A41 U
  let traceU (i : Fin 6) : U := ι (trace i)
  have htraceU (i : Fin 6) : Transcendental (ZMod 41) (traceU i) :=
    transcendental_of_injective_algHom_local ιAlg hUinj (htrace i)
  let MU := M41.map ι
  have hmeridianU (k : Fin 4) : Transcendental (ZMod 41) ((MU.sharedMeridian k).val.trace ^ 2) := by
    have htr : (MU.sharedMeridian k).val.trace ^ 2 = ι ((M41.sharedMeridian k).val.trace ^ 2) := by
      have hsm : MU.sharedMeridian k = SLmap ι (M41.sharedMeridian k) := by
        fin_cases k <;> rfl
      rw [hsm]
      exact map_trace_sq_local ι (M41.sharedMeridian k)
    rw [htr]
    exact transcendental_of_injective_algHom_local ιAlg hUinj (hmeridian k)
  obtain ⟨hopenU, htestU⟩ := isUnit_open_and_defects_localizationAway M41.zoneRep u v openFactor
  let f : Fin 6 ⊕ Fin 4 → U := Sum.elim traceU fun k => (MU.sharedMeridian k).val.trace ^ 2
  have hf : ∀ j, Transcendental (ZMod 41) (f j) := Sum.rec htraceU hmeridianU
  obtain ⟨Q, hQ, j, -, -, hBfin, hF, hex, hCtype, hCfrac, hCnormal, σ, s, hs, -, hcharts⟩ :=
    exists_normalized_pin_slice.{0, 0, 0, 0} f hf
  let F := FractionRing (U ⧸ Q)
  let B₀ := algebraicClosure (ZMod 41) F
  let Cring := pinSliceModel (ZMod 41) F (algebraMap _ _ (j Polynomial.X))
  have : Finite B₀ := hBfin
  have : CharP B₀ 41 := charP_of_injective_algebraMap (algebraMap (ZMod 41) B₀).injective 41
  let ψU : A41 →+* Cring := σ.toRingHom.comp ι
  have hmerEq (k : Fin 4) :
      ψU ((M41.sharedMeridian k).val.trace ^ 2) = σ ((MU.sharedMeridian k).val.trace ^ 2) := by
    have hsm : MU.sharedMeridian k = SLmap ι (M41.sharedMeridian k) := by
      fin_cases k <;> rfl
    rw [hsm, map_trace_sq_local]
    rfl
  have htestC (i : Fin 6) :
      squareWordDefect ((M.map (ψU.comp φ)).zoneRep i (u i))
        ((M.map (ψU.comp φ)).zoneRep i (v i)) ≠ 0 := by
    have h1 : squareWordDefect ((M.map (ψU.comp φ)).zoneRep i (u i))
          ((M.map (ψU.comp φ)).zoneRep i (v i)) =
        σ.toRingHom (squareWordDefect ((SLmap ι).comp (M41.zoneRep i) (u i))
          ((SLmap ι).comp (M41.zoneRep i) (v i))) :=
      (ProjectiveLine.map_squareWordDefect σ.toRingHom
        ((SLmap ι).comp (M41.zoneRep i) (u i))
        ((SLmap ι).comp (M41.zoneRep i) (v i))).symm
    rw [h1]
    exact ((htestU i).map σ.toRingHom).ne_zero
  have hopenC : ψU openFactor ≠ 0 := (hopenU.map σ.toRingHom).ne_zero
  exact exists_charZero_cycleFace_independence_of_slice_model
    (B₀ := B₀) (Cring := Cring) (F := F) hinj
    hCnormal hCtype hCfrac (fun _ => rfl) hF hex M φ ψU s hs trace eigenvalue hEigen
    (fun i => (hcharts (Sum.inl i)).some)
    (fun k => hmerEq k ▸ (hcharts (Sum.inr k)).some)
    u v htestC openFactor hopenC

/-- **Mod-prime characteristic-zero cycle-face multiplicative independence for a finite-type
`ℤ`-algebra `IntegralMatchedPin`**: given a prime ideal `P : Ideal A` containing `41`, every
marked three-test cycle face satisfies `EigenvalueRatiosIndependent` in characteristic zero. -/
theorem IntegralMatchedPin.exists_charZero_cycleFace_independence_mod_prime
    {A K : Type} [CommRing A] [Algebra.FiniteType ℤ A] [Field K] [CharZero K] [Algebra A K]
    (hinj : Function.Injective (algebraMap A K))
    {B : BarGroups} (M : IntegralMatchedPin A B)
    (P : Ideal A) [P.IsPrime] (h41 : (41 : A) ∈ P)
    (trace : Fin 6 → A)
    (htrace :
      letI : CharP (A ⧸ P) 41 := charP_quotient_of_mem_prime P h41
      letI : Algebra (ZMod 41) (A ⧸ P) := ZMod.algebra (A ⧸ P) 41
      ∀ i, Transcendental (ZMod 41) (Ideal.Quotient.mk P (trace i)))
    (hmeridian :
      letI : CharP (A ⧸ P) 41 := charP_quotient_of_mem_prime P h41
      letI : Algebra (ZMod 41) (A ⧸ P) := ZMod.algebra (A ⧸ P) 41
      ∀ k, Transcendental (ZMod 41)
        (((M.map (Ideal.Quotient.mk P)).sharedMeridian k).val.trace ^ 2))
    (eigenvalue : Fin 4 → (A ⧸ P)ˣ)
    (hEigen : ∀ k,
      ((M.map (Ideal.Quotient.mk P)).sharedMeridian k).val.charpoly.IsRoot
        (eigenvalue k : A ⧸ P))
    (u v : ∀ i, pinZoneGroup B i)
    (htest : ∀ i,
      Ideal.Quotient.mk P (squareWordDefect (M.zoneRep i (u i)) (M.zoneRep i (v i))) ≠ 0)
    (openFactor : A) (hopen : Ideal.Quotient.mk P openFactor ≠ 0) :
    ∀ (i : Fin 6) (k : Fin 4) (μ : pinZoneGroup B i),
      ((M.map (Ideal.Quotient.mk P)).zoneRep i μ).val.charpoly.IsRoot
        (eigenvalue k : A ⧸ P) →
      ∃ w : pinZoneGroup B i,
        EigenvalueRatiosIndependent
          (fun a : Fin 3 =>
            SLmap (algebraMap A K)
              ((![M.zoneRep i μ, M.zoneRep i w⁻¹, M.zoneRep i (μ * w⁻¹)] : Fin 3 → SL₂ A) a)) := by
  let : CharP (A ⧸ P) 41 := charP_quotient_of_mem_prime P h41
  let : Algebra (ZMod 41) (A ⧸ P) := ZMod.algebra (A ⧸ P) 41
  have : Algebra.FiniteType (ZMod 41) (A ⧸ P) := finiteType_zmod41_quotient_of_int P
  let q := Ideal.Quotient.mk P
  have htestQ (i : Fin 6) :
      squareWordDefect ((M.map q).zoneRep i (u i)) ((M.map q).zoneRep i (v i)) ≠ 0 := by
    change squareWordDefect (SLmap q (M.zoneRep i (u i))) (SLmap q (M.zoneRep i (v i))) ≠ 0
    rw [← ProjectiveLine.map_squareWordDefect]
    exact htest i
  exact M.exists_charZero_cycleFace_independence_of_finiteType
    hinj q (fun i => q (trace i)) htrace hmeridian eigenvalue hEigen u v htestQ (q openFactor) hopen

end CharZeroCycleFaceBridge

/-! ### 3. Simultaneous rigid + integral-descent + cycle-face-independent `ℂ`-pin package -/

section RigidIndependentSatellitePinSection

/-- **Simultaneous rigid, realizable, integrally descended `ℂ`-valued satellite pin**
(paper X, Propositions 3.2 and 3.4, lines 1153–1313, 1397–1405, 1589–1611, 2130–2219;
blueprint I.19–I.24).

Bundles a `ℂ`-valued `MatchedPinData` on `satelliteBarGroups p₁ p₂ hp₁ hp₂` together with:
- `P¹`-open rigidity (`rigid`), affine-line rigidity (`affineRigid`), and generic-point
  realizability (`realizable`);
- whole-bar Zariski density (`dense`), rank-3 Jacobian tangent differentials (`exists_tangent`),
  and unconditional finite-word pole exclusion (`exists_finite_pole_test`);
- a common finitely generated `ℤ`-subalgebra `domain : Subalgebra ℤ ℂ` and whole-bar
  `IntegralMatchedPin domain` descending `pin` on all three bars and all peripheral parameters,
  ready for mod-`p` / mod-41 char-0 cycle-face multiplicative independence. -/
structure RigidIndependentSatellitePin (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂) where
  /-- The `ℂ`-valued matched pin data on `satelliteBarGroups p₁ p₂ hp₁ hp₂`. -/
  pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂)
  /-- Rigidity on nonempty open subsets of `P¹` (Proposition 3.2(2)). -/
  rigid : pin.Rigid
  /-- Rigidity on the affine line (Theorem 5.A / pole exclusion). -/
  affineRigid : pin.AffineRigid
  /-- Generic-point realization property of external character families. -/
  realizable : pin.Realizable
  /-- Common finitely generated `ℤ`-subalgebra of `ℂ` over which all three whole bars descend. -/
  domain : Subalgebra ℤ ℂ
  /-- Finite-type witness over `ℤ` for `domain`. -/
  domainFiniteType : Algebra.FiniteType ℤ domain
  /-- Whole-bar integral matched pin descending `pin` to `domain`. -/
  integralPin : IntegralMatchedPin domain (satelliteBarGroups p₁ p₂ hp₁ hp₂)
  /-- All three whole-bar representations of `pin` descend to `integralPin`. -/
  descendsRho : ∀ i,
    (SLmap domain.val.toRingHom).comp (integralPin.ρ i) = pin.ρ i
  /-- All four polygon traces descend to `integralPin`. -/
  descendsT : ∀ k, (integralPin.t k : ℂ) = ![pin.x, pin.y, pin.X, pin.Y] k
  /-- First meridian trace `c` descends to `integralPin`. -/
  descendsC : (integralPin.c : ℂ) = pin.c
  /-- First longitude parameter `h` descends to `integralPin`. -/
  descendsH : (integralPin.h : ℂ) = pin.h
  /-- Second meridian trace `C` descends to `integralPin`. -/
  descendsC2 : (integralPin.C : ℂ) = pin.C
  /-- Second longitude parameter `H'` descends to `integralPin`. -/
  descendsH2 : (integralPin.H' : ℂ) = pin.H'
  /-- Discriminant trace coordinate `Z` descends to `integralPin`. -/
  descendsZ : (integralPin.Z : ℂ) = pin.Z

namespace RigidIndependentSatellitePin

variable {p₁ p₂ : ℕ} {hp₁ : Odd p₁} {hp₂ : Odd p₂}

/-- Construct a `RigidIndependentSatellitePin` unconditionally from any rigid `ℂ`-valued
`MatchedPinData` on `satelliteBarGroups p₁ p₂ hp₁ hp₂` via `exists_common_domain_of_satellitePin`
and `ConcretePinExternalRigidity`. -/
noncomputable def ofRigidPin (pin : MatchedPinData ℂ (satelliteBarGroups p₁ p₂ hp₁ hp₂))
    (hrigid : pin.Rigid) : RigidIndependentSatellitePin p₁ p₂ hp₁ hp₂ :=
  let h := exists_common_domain_of_satellitePin pin
  let A := Classical.choose h
  let hA := Classical.choose_spec h
  let hAft := Classical.choose hA
  let hM := Classical.choose_spec hA
  let M := Classical.choose hM
  let hspec := Classical.choose_spec hM
  { pin := pin
    rigid := hrigid
    affineRigid := satellitePin_affineRigid pin hrigid
    realizable := satellitePin_realizable pin
    domain := A
    domainFiniteType := hAft
    integralPin := M
    descendsRho := hspec.1
    descendsT := hspec.2.1
    descendsC := hspec.2.2.1
    descendsH := hspec.2.2.2.1
    descendsC2 := hspec.2.2.2.2.1
    descendsH2 := hspec.2.2.2.2.2.1
    descendsZ := hspec.2.2.2.2.2.2 }

/-- Whole-bar Zariski density on all three bars of a `RigidIndependentSatellitePin`. -/
theorem dense (P : RigidIndependentSatellitePin p₁ p₂ hp₁ hp₂) (i : Fin 3)
    (Q : MvPolynomial (Fin 2 × Fin 2) ℂ)
    (hQ : ∀ g, MvPolynomial.eval (fun ij => (P.pin.ρ i g).val ij.1 ij.2) Q = 0) :
    ∀ A : SL₂ ℂ, MvPolynomial.eval (fun ij => A.val ij.1 ij.2) Q = 0 :=
  P.pin.dense i Q hQ

/-- Rank-3 Jacobian / nonzero tangent differentials on all four polygon traces of a
`RigidIndependentSatellitePin`. -/
theorem exists_tangent (P : RigidIndependentSatellitePin p₁ p₂ hp₁ hp₂) (v : Fin 4) :
    ∃ ξ : Fin 5 → ℂ,
      (matchingJacobian P.pin.c P.pin.h P.pin.C P.pin.H' P.pin.x P.pin.y P.pin.X P.pin.Y
        P.pin.Z).mulVec ξ = 0 ∧ ξ v.castSucc ≠ 0 :=
  P.pin.exists_tangent v

/-- Unconditional finite-word pole exclusion over every Noetherian ring `R` for a
`RigidIndependentSatellitePin`. -/
theorem exists_finite_pole_test (P : RigidIndependentSatellitePin p₁ p₂ hp₁ hp₂)
    (R : Type) [CommRing R] [IsNoetherianRing R] :
    ∃ s : Finset (Σ i, ExternalWord (satelliteBarGroups p₁ p₂ hp₁ hp₂) i),
      Algebra.adjoin R
        (Set.range fun j : s =>
          MatchedPoint.squareSymbol
            (MatchedCoordinateRing.universal (satelliteBarGroups p₁ p₂ hp₁ hp₂) R)
            R j.val.1 j.val.2) = ⊤ ∧
      ∀ (K' L : Type) [Field K'] [IsAlgClosed K'] [Field L] [IsAlgClosed L] [Algebra ℂ L]
        (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L)
        (d : ℕ) (A : s → O⟦X⟧)
        (φ : MatchedCoordinateRing.ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R →+*
          K'⸨X⸩),
        (∀ a, φ (algebraMap R _ a) = MatchedCoordinateRing.integralSeries O
          (PowerSeries.C (base a))) →
        (∀ j : s, φ (MatchedPoint.squareSymbol
          (MatchedCoordinateRing.universal (satelliteBarGroups p₁ p₂ hp₁ hp₂) R) R
          j.val.1 j.val.2) =
          MatchedCoordinateRing.integralSeries O (A j) /
            MatchedCoordinateRing.integralSeries O (PowerSeries.X ^ d)) →
        (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
        (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
          algebraMap ℂ L (tr (P.pin.ρ j.val.1 j.val.2.eval) ^ 2)) →
        (∀ j n, n < d → (A j).coeff n = 0) ∧
        (∀ z : MatchedCoordinateRing.ExternalAlgebra (satelliteBarGroups p₁ p₂ hp₁ hp₂) R,
          φ z ∈ (MatchedCoordinateRing.integralSeries O).range) :=
  satellitePin_exists_finite_pole_test P.pin P.rigid R

/-- Direct `ℂ`-valued char-0 `EigenvalueRatiosIndependent` certificate for any three words on bar
`i` from a mod-`p` reduction of `P.integralPin` with transcendental squared traces and pairwise
non-square discriminants. -/
theorem eigenvalueRatiosIndependent_of_mod_prime_nonsquare
    (P : RigidIndependentSatellitePin p₁ p₂ hp₁ hp₂)
    {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [NeZero (2 : F)] [Algebra (ZMod p) F]
    (φ : P.domain →+* F) (i : Fin 3)
    (cuff : Fin 3 → (satelliteBarGroups p₁ p₂ hp₁ hp₂).H i)
    (ht : ∀ t, Transcendental (ZMod p)
      ((SLmap φ (P.integralPin.ρ i (cuff t))).val.trace ^ 2))
    (hnsq : ∀ a b : Fin 3, a ≠ b → ¬ IsSquare
      (Marking.traceDiscriminant (SLmap φ (P.integralPin.ρ i (cuff a))) *
        Marking.traceDiscriminant (SLmap φ (P.integralPin.ρ i (cuff b))))) :
    EigenvalueRatiosIndependent (fun t => P.pin.ρ i (cuff t)) :=
  EigenvalueRatiosIndependent.of_integral_rep_mod_prime (p := p)
    (R := P.domain) (K := ℂ) Subtype.val_injective (P.pin.ρ i) (P.integralPin.ρ i)
    (fun g => (DFunLike.congr_fun (P.descendsRho i) g).symm) φ cuff ht hnsq

/-- Direct `ℂ`-valued char-0 cycle-face multiplicative independence on `P.pin` from any
finite-type `ZMod 41`-domain reduction of `P.integralPin`. -/
theorem exists_cycleFace_independence_of_finiteType
    (P : RigidIndependentSatellitePin p₁ p₂ hp₁ hp₂)
    {A41 : Type} [CommRing A41] [IsDomain A41] [Algebra (ZMod 41) A41]
    [Algebra.FiniteType (ZMod 41) A41] (φ : P.domain →+* A41)
    (trace : Fin 6 → A41) (htrace : ∀ i, Transcendental (ZMod 41) (trace i))
    (hmeridian : ∀ k,
      Transcendental (ZMod 41) (((P.integralPin.map φ).sharedMeridian k).val.trace ^ 2))
    (eigenvalue : Fin 4 → A41ˣ)
    (hEigen : ∀ k,
      ((P.integralPin.map φ).sharedMeridian k).val.charpoly.IsRoot (eigenvalue k : A41))
    (u v : ∀ i, pinZoneGroup (satelliteBarGroups p₁ p₂ hp₁ hp₂) i)
    (htest : ∀ i, squareWordDefect ((P.integralPin.map φ).zoneRep i (u i))
      ((P.integralPin.map φ).zoneRep i (v i)) ≠ 0)
    (openFactor : A41) (hopen : openFactor ≠ 0) :
    ∀ (i : Fin 6) (k : Fin 4) (μ : pinZoneGroup (satelliteBarGroups p₁ p₂ hp₁ hp₂) i),
      ((P.integralPin.map φ).zoneRep i μ).val.charpoly.IsRoot (eigenvalue k : A41) →
      ∃ w : pinZoneGroup (satelliteBarGroups p₁ p₂ hp₁ hp₂) i,
        EigenvalueRatiosIndependent
          (fun a : Fin 3 =>
            P.pin.ρ (pinZoneBar i)
              ((satelliteBarGroups p₁ p₂ hp₁ hp₂).incl (pinZoneBar i) (pinZonePiece i)
                ((![μ, w⁻¹, μ * w⁻¹] :
                  Fin 3 → pinZoneGroup (satelliteBarGroups p₁ p₂ hp₁ hp₂) i) a))) := by
  intro i k μ hμ
  obtain ⟨w, hw⟩ := P.integralPin.exists_charZero_cycleFace_independence_of_finiteType
    (R := P.domain) (K := ℂ) Subtype.val_injective φ trace htrace hmeridian eigenvalue hEigen
    u v htest openFactor hopen i k μ hμ
  refine ⟨w, ?_⟩
  have hfun :
      (fun a : Fin 3 =>
        SLmap (algebraMap P.domain ℂ)
          ((![P.integralPin.zoneRep i μ, P.integralPin.zoneRep i w⁻¹,
            P.integralPin.zoneRep i (μ * w⁻¹)] : Fin 3 → SL₂ P.domain) a)) =
      (fun a : Fin 3 =>
        P.pin.ρ (pinZoneBar i)
          ((satelliteBarGroups p₁ p₂ hp₁ hp₂).incl (pinZoneBar i) (pinZonePiece i)
            ((![μ, w⁻¹, μ * w⁻¹] :
              Fin 3 → pinZoneGroup (satelliteBarGroups p₁ p₂ hp₁ hp₂) i) a))) := by
    funext a
    fin_cases a <;> exact DFunLike.congr_fun (P.descendsRho (pinZoneBar i)) _
  rwa [hfun] at hw

/-- Specialization of `exists_cycleFace_independence_of_finiteType` to any prime ideal
`Q : Ideal P.domain` containing `41`. -/
theorem exists_cycleFace_independence_mod_prime
    (P : RigidIndependentSatellitePin p₁ p₂ hp₁ hp₂)
    (Q : Ideal P.domain) [Q.IsPrime] (h41 : (41 : P.domain) ∈ Q)
    (trace : Fin 6 → P.domain)
    (htrace :
      letI : CharP (P.domain ⧸ Q) 41 := charP_quotient_of_mem_prime Q h41
      letI : Algebra (ZMod 41) (P.domain ⧸ Q) := ZMod.algebra (P.domain ⧸ Q) 41
      ∀ i, Transcendental (ZMod 41) (Ideal.Quotient.mk Q (trace i)))
    (hmeridian :
      letI : CharP (P.domain ⧸ Q) 41 := charP_quotient_of_mem_prime Q h41
      letI : Algebra (ZMod 41) (P.domain ⧸ Q) := ZMod.algebra (P.domain ⧸ Q) 41
      ∀ k, Transcendental (ZMod 41)
        (((P.integralPin.map (Ideal.Quotient.mk Q)).sharedMeridian k).val.trace ^ 2))
    (eigenvalue : Fin 4 → (P.domain ⧸ Q)ˣ)
    (hEigen : ∀ k,
      ((P.integralPin.map (Ideal.Quotient.mk Q)).sharedMeridian k).val.charpoly.IsRoot
        (eigenvalue k : P.domain ⧸ Q))
    (u v : ∀ i, pinZoneGroup (satelliteBarGroups p₁ p₂ hp₁ hp₂) i)
    (htest : ∀ i,
      Ideal.Quotient.mk Q (squareWordDefect (P.integralPin.zoneRep i (u i))
        (P.integralPin.zoneRep i (v i))) ≠ 0)
    (openFactor : P.domain) (hopen : Ideal.Quotient.mk Q openFactor ≠ 0) :
    ∀ (i : Fin 6) (k : Fin 4) (μ : pinZoneGroup (satelliteBarGroups p₁ p₂ hp₁ hp₂) i),
      ((P.integralPin.map (Ideal.Quotient.mk Q)).zoneRep i μ).val.charpoly.IsRoot
        (eigenvalue k : P.domain ⧸ Q) →
      ∃ w : pinZoneGroup (satelliteBarGroups p₁ p₂ hp₁ hp₂) i,
        EigenvalueRatiosIndependent
          (fun a : Fin 3 =>
            P.pin.ρ (pinZoneBar i)
              ((satelliteBarGroups p₁ p₂ hp₁ hp₂).incl (pinZoneBar i) (pinZonePiece i)
                ((![μ, w⁻¹, μ * w⁻¹] :
                  Fin 3 → pinZoneGroup (satelliteBarGroups p₁ p₂ hp₁ hp₂) i) a))) := by
  have : Algebra.FiniteType ℤ P.domain := P.domainFiniteType
  let : CharP (P.domain ⧸ Q) 41 := charP_quotient_of_mem_prime Q h41
  let : Algebra (ZMod 41) (P.domain ⧸ Q) := ZMod.algebra (P.domain ⧸ Q) 41
  have : Algebra.FiniteType (ZMod 41) (P.domain ⧸ Q) := finiteType_zmod41_quotient_of_int Q
  let q := Ideal.Quotient.mk Q
  have htestQ (i : Fin 6) :
      squareWordDefect ((P.integralPin.map q).zoneRep i (u i))
        ((P.integralPin.map q).zoneRep i (v i)) ≠ 0 := by
    change squareWordDefect (SLmap q (P.integralPin.zoneRep i (u i)))
      (SLmap q (P.integralPin.zoneRep i (v i))) ≠ 0
    rw [← ProjectiveLine.map_squareWordDefect]
    exact htest i
  exact P.exists_cycleFace_independence_of_finiteType q (fun i => q (trace i))
    htrace hmeridian eigenvalue hEigen u v htestQ (q openFactor) hopen

end RigidIndependentSatellitePin

/-- **Unconditional existence of a `RigidIndependentSatellitePin` over `ℂ` in any prescribed
peripheral open** (paper X, lines 1103–1116, Propositions 3.2 and 3.4, lines 1153–1313,
1397–1405, 2130–2219; blueprint I.19–I.24). -/
theorem exists_rigidIndependentSatellitePin (ι : AlgebraicClosure ℚ →+* ℂ) (N : ℕ)
    (Q : MvPolynomial (Fin 4) (AlgebraicClosure ℚ)) (hQ : Q ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (P : RigidIndependentSatellitePin p₁ p₂ hp₁ hp₂),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      MvPolynomial.eval₂ ι ![P.pin.c, P.pin.C, P.pin.h, P.pin.H'] Q ≠ 0 := by
  obtain ⟨p₁, p₂, hp₁, hp₂, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, -, -, hQ_pin, -, -, -⟩ :=
    exists_two_prime_rigid_matchedPin_complex ι N Q hQ
  exact ⟨p₁, p₂, hp₁, hp₂, RigidIndependentSatellitePin.ofRigidPin pin hrigid,
    hp₁_p, hp₂_p, hN, hp₁5, hp12, hQ_pin⟩

/-- Rational-polynomial specialization of `exists_rigidIndependentSatellitePin` with no auxiliary
embedding parameter on `ℂ`. -/
theorem exists_rigidIndependentSatellitePin_rat (N : ℕ)
    (Q : MvPolynomial (Fin 4) ℚ) (hQ : Q ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (P : RigidIndependentSatellitePin p₁ p₂ hp₁ hp₂),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      MvPolynomial.aeval ![P.pin.c, P.pin.C, P.pin.h, P.pin.H'] Q ≠ 0 := by
  obtain ⟨p₁, p₂, hp₁, hp₂, pin, hp₁_p, hp₂_p, hN, hp₁5, hp12, hrigid, -, -, hQ_pin⟩ :=
    exists_two_prime_rigid_matchedPin_complex_rat N Q hQ
  exact ⟨p₁, p₂, hp₁, hp₂, RigidIndependentSatellitePin.ofRigidPin pin hrigid,
    hp₁_p, hp₂_p, hN, hp₁5, hp12, hQ_pin⟩

/-- **Simultaneous transport of `RigidIndependentSatellitePin` onto any `KnotBarSphere p₁ p₂` with
`SphereGroupMarking`**: transports `MatchedPinData ℂ`, `Rigid`, `AffineRigid`, `Realizable`,
whole-bar `IntegralMatchedPin` descent, whole-bar density, tangent differentials, and
unconditional finite-word pole exclusion simultaneously. -/
theorem exists_rigidIndependentSatellitePin_for_sphere_marking (N : ℕ)
    (Q : MvPolynomial (Fin 4) ℚ) (hQ : Q ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (P : RigidIndependentSatellitePin p₁ p₂ hp₁ hp₂),
      p₁.Prime ∧ p₂.Prime ∧ N ≤ p₁ ∧ 5 ≤ p₁ ∧ p₁ < p₂ ∧
      MvPolynomial.aeval ![P.pin.c, P.pin.C, P.pin.h, P.pin.H'] Q ≠ 0 ∧
      ∀ (S : KnotBarSphere p₁ p₂) (G : SphereGroupMarking S),
        let pinS : MatchedPinData ℂ S.bars := P.pin.transport G.bars.symm
        let MS : IntegralMatchedPin P.domain S.bars := P.integralPin.transport G.bars.symm
        pinS.Rigid ∧ pinS.AffineRigid ∧ pinS.Realizable ∧
        (∀ i, (SLmap P.domain.val.toRingHom).comp (MS.ρ i) = pinS.ρ i) ∧
        (∀ (i : Fin 3) (Rpoly : MvPolynomial (Fin 2 × Fin 2) ℂ),
          (∀ g, MvPolynomial.eval (fun ij => (pinS.ρ i g).val ij.1 ij.2) Rpoly = 0) →
          ∀ A : SL₂ ℂ, MvPolynomial.eval (fun ij => A.val ij.1 ij.2) Rpoly = 0) ∧
        (∀ v : Fin 4, ∃ ξ : Fin 5 → ℂ,
          (matchingJacobian pinS.c pinS.h pinS.C pinS.H' pinS.x pinS.y pinS.X pinS.Y
            pinS.Z).mulVec ξ = 0 ∧ ξ v.castSucc ≠ 0) ∧
        (∀ (R : Type) [CommRing R] [IsNoetherianRing R],
          ∃ s : Finset (Σ i, ExternalWord S.bars i),
            Algebra.adjoin R
              (Set.range fun j : s =>
                MatchedPoint.squareSymbol
                  (MatchedCoordinateRing.universal S.bars R) R j.val.1 j.val.2) = ⊤ ∧
            ∀ (K' L' : Type) [Field K'] [IsAlgClosed K'] [Field L'] [IsAlgClosed L'] [Algebra ℂ L']
              (O : ValuationSubring K') (base : R →+* O) (incl : IsLocalRing.ResidueField O →+* L')
              (d : ℕ) (A : s → O⟦X⟧)
              (φ : MatchedCoordinateRing.ExternalAlgebra S.bars R →+* K'⸨X⸩),
              (∀ a, φ (algebraMap R _ a) = MatchedCoordinateRing.integralSeries O
                (PowerSeries.C (base a))) →
              (∀ j : s, φ (MatchedPoint.squareSymbol
                (MatchedCoordinateRing.universal S.bars R) R j.val.1 j.val.2) =
                MatchedCoordinateRing.integralSeries O (A j) /
                  MatchedCoordinateRing.integralSeries O (PowerSeries.X ^ d)) →
              (∀ j n, n < d → IsLocalRing.residue O ((A j).coeff n) = 0) →
              (∀ j : s, incl (IsLocalRing.residue O ((A j).coeff d)) =
                algebraMap ℂ L' (tr (pinS.ρ j.val.1 j.val.2.eval) ^ 2)) →
              (∀ j n, n < d → (A j).coeff n = 0) ∧
              (∀ z : MatchedCoordinateRing.ExternalAlgebra S.bars R,
                φ z ∈ (MatchedCoordinateRing.integralSeries O).range)) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, P, hp₁_p, hp₂_p, hN, hp₁5, hp12, hQ_pin⟩ :=
    exists_rigidIndependentSatellitePin_rat N Q hQ
  refine ⟨p₁, p₂, hp₁, hp₂, P, hp₁_p, hp₂_p, hN, hp₁5, hp12, hQ_pin, fun S G => ?_⟩
  let pinS : MatchedPinData ℂ S.bars := P.pin.transport G.bars.symm
  have hfg : ∀ i : Fin 2, ∀ j, Group.FG (S.bars.piece i.castSucc j) := fun i j => by
    have := satelliteBarGroups_piece_fg p₁ p₂ hp₁ hp₂ i j
    exact G.bars.piece_fg i.castSucc j
  have hhandle : Group.FG (S.bars.H 2) := by
    have := satelliteBarGroups_handle_fg p₁ p₂ hp₁ hp₂
    exact G.bars.group_fg 2
  exact ⟨P.rigid.transport G.bars.symm,
    P.affineRigid.transport G.bars.symm,
    P.realizable.transport G.bars.symm,
    IntegralMatchedPin.descends_transport G.bars.symm P.domain.val.toRingHom P.descendsRho,
    fun i Rpoly hR => pinS.dense i Rpoly hR,
    pinS.exists_tangent,
    fun R _ _ =>
      exists_finite_pole_test_of_realizable pinS (P.affineRigid.transport G.bars.symm)
        (P.realizable.transport G.bars.symm) R hfg hhandle⟩

end RigidIndependentSatellitePinSection

end Characters

/-! ### 4. Eliminating `NarrowMarking.independent` from C7's remaining geometric input -/

section GeometricMarkingAndC7Reduction

/-- Purely geometric narrow Heegaard marking of bar `i` of `B : BarGroups`: carries all
topological and combinatorial data of `NarrowMarking` (Heegaard splitting, embedded pants
decomposition, generating words, cuff identifications, and narrowness), completely independent
of any field `k` or `SL₂` representation `ρ` (paper X, Proposition 3.4(1), lines 1456–1522). -/
structure GeometricNarrowMarking (B : BarGroups) (i : Fin 3) where
  /-- The genus of the Heegaard surface. -/
  genus : ℕ
  two_le_genus : 2 ≤ genus
  /-- The images of `x₀ = 1, x₁, …, x_g` in `π₁ H`. -/
  word : Fin (genus + 1) → B.H i
  word_zero : word 0 = 1
  generates : Subgroup.closure (Set.range word) = ⊤
  /-- The two vertices of each edge of the triangulation. -/
  edge : Fin (3 * genus - 3) → Fin (genus + 1) × Fin (genus + 1)
  /-- The three edges of each triangle. -/
  pants : Fin (2 * genus - 2) → Fin 3 → Fin (3 * genus - 3)
  triangle : ∀ P, ∃ a b c : Fin (genus + 1), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    s((edge (pants P 0)).1, (edge (pants P 0)).2) = s(a, b) ∧
    s((edge (pants P 1)).1, (edge (pants P 1)).2) = s(b, c) ∧
    s((edge (pants P 2)).1, (edge (pants P 2)).2) = s(a, c)
  two_faces : ∀ e, (Finset.univ.filter fun P => ∃ t, pants P t = e).card = 2
  /-- The actual bar factor, with its marked identification of the fundamental group. -/
  bar : MarkedBarSpace B i
  /-- A relative splitting of that factor and both complete nonseparating disk systems. -/
  splitting : KnotBar.BarHeegaardSplitting bar.space genus
  /-- Embedded cuffs and complementary pants on that same splitting surface. -/
  embeddedPants : KnotBar.BarPantsDecomposition splitting.surface pants
  /-- The cuff word matches the oriented, based, embedded cuff. -/
  cuffClass_eq : ∀ e, bar.groupEquiv (embeddedPants.cuffClass e) =
    word (edge e).1 * (word (edge e).2)⁻¹
  narrow : ∀ e, ∃ (j : Fin 3) (g : B.H i),
    g * (word (edge e).1 * (word (edge e).2)⁻¹) * g⁻¹ ∈ (B.incl i j).range

/-- The cuff word `x_a x_b⁻¹` of an edge `e` of a `GeometricNarrowMarking`. -/
def GeometricNarrowMarking.cuff {B : BarGroups} {i : Fin 3}
    (G : GeometricNarrowMarking B i) (e : Fin (3 * G.genus - 3)) : B.H i :=
  G.word (G.edge e).1 * (G.word (G.edge e).2)⁻¹

/-- Transport a `GeometricNarrowMarking` back along `e : BarGroups.MarkedEquiv A B`, keeping the
underlying Heegaard splitting and embedded pants unchanged. -/
noncomputable def GeometricNarrowMarking.transport {A B : BarGroups} {i : Fin 3}
    (e : BarGroups.MarkedEquiv A B) (G : GeometricNarrowMarking B i) :
    GeometricNarrowMarking A i where
  genus := G.genus
  two_le_genus := G.two_le_genus
  word v := (e.group i).symm (G.word v)
  word_zero := by rw [G.word_zero, map_one]
  generates := by
    have hrange : Set.range (fun v => (e.group i).symm (G.word v)) =
        ((e.group i).symm.toMonoidHom : B.H i → A.H i) '' Set.range G.word := by
      ext x
      simp
    rw [hrange, ← MonoidHom.map_closure, G.generates,
      Subgroup.map_top_of_surjective _ (e.group i).symm.surjective]
  edge := G.edge
  pants := G.pants
  triangle := G.triangle
  two_faces := G.two_faces
  bar := G.bar.transport e.symm
  splitting := G.splitting
  embeddedPants := G.embeddedPants
  cuffClass_eq c := by
    change (e.group i).symm (G.bar.groupEquiv (G.embeddedPants.cuffClass c)) =
      (e.group i).symm (G.word (G.edge c).1) * ((e.group i).symm (G.word (G.edge c).2))⁻¹
    rw [G.cuffClass_eq, map_mul, map_inv]
  narrow c := by
    obtain ⟨j, g, x, hx⟩ := G.narrow c
    refine ⟨j, (e.group i).symm g, (e.piece i j).symm x, ?_⟩
    apply (e.group i).injective
    rw [e.incl_eq, MulEquiv.apply_symm_apply, map_mul, map_mul, map_mul, map_inv, map_inv,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact hx

/-- Upgrade a `GeometricNarrowMarking` to a `NarrowMarking` by supplying
`EigenvalueRatiosIndependent` on each pants face. -/
def GeometricNarrowMarking.toNarrowMarking {k : Type} [Field k] [CharZero k]
    {B : BarGroups} {i : Fin 3} (G : GeometricNarrowMarking B i) (ρ : B.H i →* SL₂ k)
    (hind : ∀ P : Fin (2 * G.genus - 2),
      EigenvalueRatiosIndependent (fun t => ρ (G.cuff (G.pants P t)))) :
    NarrowMarking B i ρ where
  genus := G.genus
  two_le_genus := G.two_le_genus
  word := G.word
  word_zero := G.word_zero
  generates := G.generates
  edge := G.edge
  pants := G.pants
  triangle := G.triangle
  two_faces := G.two_faces
  bar := G.bar
  splitting := G.splitting
  embeddedPants := G.embeddedPants
  cuffClass_eq := G.cuffClass_eq
  narrow := G.narrow
  independent := hind

/-- **Eliminate `NarrowMarking.independent` via integral descent + mod-`p` cycle-face
discriminants** (paper X, Proposition 3.4(2), lines 1589–1611; blueprint I.24).

Given a purely geometric `GeometricNarrowMarking B i`, a representation `ρ : B.H i →* SL₂ k`
descending to `ρR : B.H i →* SL₂ R` along an injective `algebraMap R k`, and a mod-`p` reduction
`φ : R →+* F` (`p` odd prime) under which every pants face's three cuffs are conjugate (up to
inversion and permutation) to a triple of words with transcendental squared traces over `ZMod p`
and pairwise non-square discriminants in `F`, produces `NarrowMarking B i ρ` with `independent`
discharged automatically. -/
def NarrowMarking.ofCycleFaceIntegralPin {R k F : Type} [CommRing R] [Field k] [CharZero k]
    [Algebra R k] (hinj : Function.Injective (algebraMap R k))
    {p : ℕ} [Fact p.Prime] [Field F] [NeZero (2 : F)] [Algebra (ZMod p) F]
    {B : BarGroups} {i : Fin 3} (G : GeometricNarrowMarking B i)
    (ρ : B.H i →* SL₂ k) (ρR : B.H i →* SL₂ R)
    (hdesc : ∀ g, ρ g = SLmap (algebraMap R k) (ρR g))
    (φ : R →+* F)
    (hfaces : ∀ P : Fin (2 * G.genus - 2),
      ∃ (face : Fin 3 → B.H i) (σ : Equiv.Perm (Fin 3)),
        (∀ t, IsConj (G.cuff (G.pants P t)) (face (σ t)) ∨
          IsConj (G.cuff (G.pants P t)) (face (σ t))⁻¹) ∧
        (∀ t, Transcendental (ZMod p) ((SLmap φ (ρR (face t))).val.trace ^ 2)) ∧
        (∀ a b : Fin 3, a ≠ b → ¬ IsSquare
          (Characters.Marking.traceDiscriminant (SLmap φ (ρR (face a))) *
            Characters.Marking.traceDiscriminant (SLmap φ (ρR (face b)))))) :
    NarrowMarking B i ρ :=
  G.toNarrowMarking ρ fun P => by
    obtain ⟨face, σ, hconj, ht, hnsq⟩ := hfaces P
    have hface_ind : EigenvalueRatiosIndependent (fun t => ρ (face t)) :=
      EigenvalueRatiosIndependent.of_integral_rep_mod_prime (p := p)
        hinj ρ ρR hdesc φ face ht hnsq
    exact hface_ind.of_isConj_or_inv_perm ρ σ hconj

/-- Variant of `NarrowMarking.ofCycleFaceIntegralPin` taking a direct mod-`p` eigenvalue-ratio
independence witness in an algebraically closed extension `L / F` (for instance `AlgebraicClosure G`
from `IntegralMatchedPin.exists_cycleFace_multiplicative_independence`). -/
def NarrowMarking.ofCycleFaceMod41Pin {R k F L : Type} [CommRing R] [Field k] [CharZero k]
    [Algebra R k] (hinj : Function.Injective (algebraMap R k))
    {p : ℕ} [Fact p.Prime] [Field F] [Field L] [Algebra F L] [IsAlgClosed L]
    [Algebra (ZMod p) L]
    {B : BarGroups} {i : Fin 3} (G : GeometricNarrowMarking B i)
    (pin : MatchedPinData k B) (M : Characters.IntegralMatchedPin R B)
    (hdesc : ∀ g, pin.ρ i g = SLmap (algebraMap R k) (M.ρ i g))
    (φ : R →+* F)
    (hfaces : ∀ P : Fin (2 * G.genus - 2),
      ∃ (face : Fin 3 → B.H i) (σ : Equiv.Perm (Fin 3)),
        (∀ t, IsConj (G.cuff (G.pants P t)) (face (σ t)) ∨
          IsConj (G.cuff (G.pants P t)) (face (σ t))⁻¹) ∧
        ∀ rF : Fin 3 → L,
          (∀ t, rF t ≠ 0 ∧ rF t + (rF t)⁻¹ =
            algebraMap F L ((SLmap φ (M.ρ i (face t))).val.trace ^ 2 - 2)) →
          ∀ e : Fin 3 → ℤ, e ≠ 0 → ¬ IsAlgebraic (ZMod p) (∏ t, rF t ^ e t)) :
    NarrowMarking B i (pin.ρ i) :=
  G.toNarrowMarking (pin.ρ i) fun P => by
    obtain ⟨face, σ, hconj, hind⟩ := hfaces P
    have hface_ind : EigenvalueRatiosIndependent (fun t => pin.ρ i (face t)) := by
      have h1 := EigenvalueRatiosIndependent.of_mod_prime_independent (p := p)
        (R := R) (K := k) (F := F) (L := L) hinj φ (fun t => M.ρ i (face t)) hind
      have hfun : (fun t => SLmap (algebraMap R k) (M.ρ i (face t))) =
          (fun t => pin.ρ i (face t)) := funext fun t => (hdesc (face t)).symm
      rwa [hfun] at h1
    exact hface_ind.of_isConj_or_inv_perm (pin.ρ i) σ hconj

/-- Purely geometric placed-bar narrow Heegaard marking on `(m.sphere.placedBar i).marked` of a
`DetectionManifold m`: all geometric data of `PlacedBarNarrowMarking`, completely independent of
`ℂ` and `ρ` (with `NarrowMarking.independent` removed). -/
structure PlacedBarGeometricMarking (m : DetectionManifold) (i : Fin 3) where
  /-- The genus of the Heegaard surface. -/
  genus : ℕ
  two_le_genus : 2 ≤ genus
  /-- The images of `x₀ = 1, x₁, …, x_g` in `π₁ H`. -/
  word : Fin (genus + 1) → m.sphere.bars.H i
  word_zero : word 0 = 1
  generates : Subgroup.closure (Set.range word) = ⊤
  /-- The two vertices of each edge of the triangulation. -/
  edge : Fin (3 * genus - 3) → Fin (genus + 1) × Fin (genus + 1)
  /-- The three edges of each triangle. -/
  pants : Fin (2 * genus - 2) → Fin 3 → Fin (3 * genus - 3)
  triangle : ∀ P, ∃ a b c : Fin (genus + 1), a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
    s((edge (pants P 0)).1, (edge (pants P 0)).2) = s(a, b) ∧
    s((edge (pants P 1)).1, (edge (pants P 1)).2) = s(b, c) ∧
    s((edge (pants P 2)).1, (edge (pants P 2)).2) = s(a, c)
  two_faces : ∀ e, (Finset.univ.filter fun P => ∃ t, pants P t = e).card = 2
  /-- A relative splitting of the placed bar factor and both complete disk systems. -/
  splitting : KnotBar.BarHeegaardSplitting (m.sphere.placedBar i).marked.space genus
  /-- Embedded cuffs and complementary pants on that splitting surface. -/
  embeddedPants : KnotBar.BarPantsDecomposition splitting.surface pants
  /-- The cuff words match the based, oriented embedded cuffs. -/
  cuffClass_eq : ∀ e, (m.sphere.placedBar i).marked.groupEquiv (embeddedPants.cuffClass e) =
    word (edge e).1 * (word (edge e).2)⁻¹
  narrow : ∀ e, ∃ (j : Fin 3) (g : m.sphere.bars.H i),
    g * (word (edge e).1 * (word (edge e).2)⁻¹) * g⁻¹ ∈ (m.sphere.bars.incl i j).range

/-- The cuff word `x_a x_b⁻¹` of an edge `e` of a `PlacedBarGeometricMarking`. -/
def PlacedBarGeometricMarking.cuff {m : DetectionManifold} {i : Fin 3}
    (G : PlacedBarGeometricMarking m i) (e : Fin (3 * G.genus - 3)) : m.sphere.bars.H i :=
  G.word (G.edge e).1 * (G.word (G.edge e).2)⁻¹

/-- Convert a `PlacedBarGeometricMarking` to a `GeometricNarrowMarking` whose `bar` field is
definitionally `(m.sphere.placedBar i).marked`. -/
def PlacedBarGeometricMarking.toGeometricNarrowMarking {m : DetectionManifold} {i : Fin 3}
    (G : PlacedBarGeometricMarking m i) : GeometricNarrowMarking m.sphere.bars i where
  genus := G.genus
  two_le_genus := G.two_le_genus
  word := G.word
  word_zero := G.word_zero
  generates := G.generates
  edge := G.edge
  pants := G.pants
  triangle := G.triangle
  two_faces := G.two_faces
  bar := (m.sphere.placedBar i).marked
  splitting := G.splitting
  embeddedPants := G.embeddedPants
  cuffClass_eq := G.cuffClass_eq
  narrow := G.narrow

/-- Upgrade a `PlacedBarGeometricMarking` to a `PlacedBarNarrowMarking` given
`EigenvalueRatiosIndependent` on each pants face. -/
def PlacedBarGeometricMarking.toPlacedBarNarrowMarking {k : Type} [Field k] [CharZero k]
    {m : DetectionManifold} {i : Fin 3} (G : PlacedBarGeometricMarking m i)
    (ρ : m.sphere.bars.H i →* SL₂ k)
    (hind : ∀ P : Fin (2 * G.genus - 2),
      EigenvalueRatiosIndependent (fun t => ρ (G.cuff (G.pants P t)))) :
    PlacedBarNarrowMarking (k := k) m i ρ where
  genus := G.genus
  two_le_genus := G.two_le_genus
  word := G.word
  word_zero := G.word_zero
  generates := G.generates
  edge := G.edge
  pants := G.pants
  triangle := G.triangle
  two_faces := G.two_faces
  splitting := G.splitting
  embeddedPants := G.embeddedPants
  cuffClass_eq := G.cuffClass_eq
  narrow := G.narrow
  independent := hind

/-- **Assemble `DetectionPin (k := ℂ) m` from a `RigidIndependentSatellitePin` and purely geometric
`PlacedBarGeometricMarking`, discharging `NarrowMarking.independent` automatically from mod-`p`
cycle-face certification on the descended integral pin** (paper X, Propositions 3.2 and 3.4(2),
lines 1589–1611, 1998–2024; blueprint I.24; advancing `DetectionInputs.c7`). -/
noncomputable def DetectionPin.ofCycleFaceRigidPin (m : DetectionManifold)
    (P : Characters.RigidIndependentSatellitePin m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)
    (geom : ∀ i, PlacedBarGeometricMarking m i)
    (hfaces : ∀ (i : Fin 3) (Q : Fin (2 * (geom i).genus - 2)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (F : Type) (_ : Field F) (_ : NeZero (2 : F))
        (_ : Algebra (ZMod p) F) (φ : P.domain →+* F)
        (face : Fin 3 → (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁
          m.groups.odd₂).H i)
        (σ : Equiv.Perm (Fin 3)),
        (∀ t, IsConj ((m.groups.bars.group i).symm ((geom i).cuff ((geom i).pants Q t)))
            (face (σ t)) ∨
          IsConj ((m.groups.bars.group i).symm ((geom i).cuff ((geom i).pants Q t)))
            (face (σ t))⁻¹) ∧
        (∀ t, Transcendental (ZMod p) ((SLmap φ (P.integralPin.ρ i (face t))).val.trace ^ 2)) ∧
        (∀ a b : Fin 3, a ≠ b → ¬ IsSquare
          (Characters.Marking.traceDiscriminant (SLmap φ (P.integralPin.ρ i (face a))) *
            Characters.Marking.traceDiscriminant (SLmap φ (P.integralPin.ρ i (face b))))))
    (base : ∀ i, (geom i).splitting.surface.carrier)
    (tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
      ((geom i).splitting.surface.incl (base i))) :
    DetectionPin (k := ℂ) m :=
  DetectionPin.ofComplexTwoPrimePin m P.pin P.rigid
    (fun i => (geom i).toPlacedBarNarrowMarking
      ((P.pin.transport m.groups.bars.symm).ρ i) fun Q => by
        obtain ⟨p, hp, F, hF, h2, hZ, φ, face, σ, hconj, ht, hnsq⟩ := hfaces i Q
        have hface_ind : EigenvalueRatiosIndependent (fun t => P.pin.ρ i (face t)) :=
          P.eigenvalueRatiosIndependent_of_mod_prime_nonsquare φ i face ht hnsq
        have hsat_ind :
            EigenvalueRatiosIndependent
              (fun t => P.pin.ρ i
                ((m.groups.bars.group i).symm ((geom i).cuff ((geom i).pants Q t)))) :=
          hface_ind.of_isConj_or_inv_perm (P.pin.ρ i) σ hconj
        exact hsat_ind)
    base tail

/-- `DetectionPin.ofCycleFaceRigidPin` satisfies `pin_bar` definitionally (`rfl`). -/
theorem DetectionPin.ofCycleFaceRigidPin_pin_bar (m : DetectionManifold)
    (P : Characters.RigidIndependentSatellitePin m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)
    (geom : ∀ i, PlacedBarGeometricMarking m i)
    (hfaces : ∀ (i : Fin 3) (Q : Fin (2 * (geom i).genus - 2)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (F : Type) (_ : Field F) (_ : NeZero (2 : F))
        (_ : Algebra (ZMod p) F) (φ : P.domain →+* F)
        (face : Fin 3 → (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁
          m.groups.odd₂).H i)
        (σ : Equiv.Perm (Fin 3)),
        (∀ t, IsConj ((m.groups.bars.group i).symm ((geom i).cuff ((geom i).pants Q t)))
            (face (σ t)) ∨
          IsConj ((m.groups.bars.group i).symm ((geom i).cuff ((geom i).pants Q t)))
            (face (σ t))⁻¹) ∧
        (∀ t, Transcendental (ZMod p) ((SLmap φ (P.integralPin.ρ i (face t))).val.trace ^ 2)) ∧
        (∀ a b : Fin 3, a ≠ b → ¬ IsSquare
          (Characters.Marking.traceDiscriminant (SLmap φ (P.integralPin.ρ i (face a))) *
            Characters.Marking.traceDiscriminant (SLmap φ (P.integralPin.ρ i (face b))))))
    (base : ∀ i, (geom i).splitting.surface.carrier)
    (tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
      ((geom i).splitting.surface.incl (base i)))
    (i : Fin 3) :
    ((DetectionPin.ofCycleFaceRigidPin m P geom hfaces base tail).pin.marking i).bar =
      (m.sphere.placedBar i).marked :=
  rfl

/-- Variant of `DetectionPin.ofCycleFaceRigidPin` discharging `NarrowMarking.independent` from
direct `EigenvalueRatiosIndependent` cycle-face witnesses on `P.pin` (such as those produced by
`RigidIndependentSatellitePin.exists_cycleFace_independence_of_finiteType` or
`exists_cycleFace_independence_mod_prime`). -/
noncomputable def DetectionPin.ofCycleFaceRigidPinOfFaces (m : DetectionManifold)
    (P : Characters.RigidIndependentSatellitePin m.p₁ m.p₂ m.groups.odd₁ m.groups.odd₂)
    (geom : ∀ i, PlacedBarGeometricMarking m i)
    (hfaces : ∀ (i : Fin 3) (Q : Fin (2 * (geom i).genus - 2)),
      ∃ (face : Fin 3 → (KnotBar.Satellite.satelliteBarGroups m.p₁ m.p₂ m.groups.odd₁
          m.groups.odd₂).H i)
        (σ : Equiv.Perm (Fin 3)),
        (∀ t, IsConj ((m.groups.bars.group i).symm ((geom i).cuff ((geom i).pants Q t)))
            (face (σ t)) ∨
          IsConj ((m.groups.bars.group i).symm ((geom i).cuff ((geom i).pants Q t)))
            (face (σ t))⁻¹) ∧
        EigenvalueRatiosIndependent (fun t => P.pin.ρ i (face t)))
    (base : ∀ i, (geom i).splitting.surface.carrier)
    (tail : ∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
      ((geom i).splitting.surface.incl (base i))) :
    DetectionPin (k := ℂ) m :=
  DetectionPin.ofComplexTwoPrimePin m P.pin P.rigid
    (fun i => (geom i).toPlacedBarNarrowMarking
      ((P.pin.transport m.groups.bars.symm).ρ i) fun Q => by
        obtain ⟨face, σ, hconj, hface_ind⟩ := hfaces i Q
        exact hface_ind.of_isConj_or_inv_perm (P.pin.ρ i) σ hconj)
    base tail

namespace Characters

open KnotBar.Satellite

/-- **End-to-end C7 cycle-face complex reduction theorem** (paper X, Propositions 3.2 and 3.4(2),
lines 1103–1116, 1589–1611, 1998–2024; blueprint I.19–I.24; advancing `DetectionInputs.c7`).

For every `N : ℕ` and nonzero rational peripheral polynomial `Q ∈ ℚ[c, C, h, H']`, there exist
distinct odd primes `N ≤ p₁ < p₂` (`5 ≤ p₁`) and a `RigidIndependentSatellitePin p₁ p₂ hp₁ hp₂`
avoiding `Q` such that for EVERY `KnotBarSphere p₁ p₂` with `SphereGroupMarking S` (forming a
`DetectionManifold m`), assembling `DetectionPin (k := ℂ) m` (carrying `Rigid`, `AffineRigid`,
`Realizable`, `IntegralMatchedPin` descent, and unconditional finite-word pole exclusion) reduces
purely to supplying the topological `PlacedBarGeometricMarking m i`, mod-`p` cycle-face
certification on `P.integralPin`, and `BasedPageLoops` (`base`, `tail`) — with
`NarrowMarking.independent` eliminated completely from the geometric input. -/
theorem exists_complex_detectionPin_of_cycleFace_reduction (N : ℕ)
    (Q : MvPolynomial (Fin 4) ℚ) (hQ : Q ≠ 0) :
    ∃ (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)
      (hp₁_p : p₁.Prime) (hp₂_p : p₂.Prime) (hp₁5 : 5 ≤ p₁) (hp12 : p₁ < p₂)
      (P : RigidIndependentSatellitePin p₁ p₂ hp₁ hp₂),
      N ≤ p₁ ∧
      MvPolynomial.aeval ![P.pin.c, P.pin.C, P.pin.h, P.pin.H'] Q ≠ 0 ∧
      ∀ (S : KnotBarSphere p₁ p₂) (G : SphereGroupMarking S),
        let m : DetectionManifold :=
          { p₁ := p₁
            p₂ := p₂
            prime₁ := hp₁_p
            prime₂ := hp₂_p
            distinct := Nat.ne_of_lt hp12
            five_le₁ := hp₁5
            five_le₂ := le_trans hp₁5 (le_of_lt hp12)
            sphere := S
            groups := G }
        let pinS : MatchedPinData ℂ m.sphere.bars := P.pin.transport G.bars.symm
        let MS : IntegralMatchedPin P.domain m.sphere.bars := P.integralPin.transport G.bars.symm
        ∀ (geom : ∀ i, PlacedBarGeometricMarking m i)
          (_hfaces : ∀ (i : Fin 3) (Fidx : Fin (2 * (geom i).genus - 2)),
            ∃ (p : ℕ) (_ : Fact p.Prime) (F : Type) (_ : Field F) (_ : NeZero (2 : F))
              (_ : Algebra (ZMod p) F) (φ : P.domain →+* F)
              (face : Fin 3 → (satelliteBarGroups p₁ p₂ hp₁ hp₂).H i)
              (σ : Equiv.Perm (Fin 3)),
              (∀ t, IsConj ((G.bars.group i).symm ((geom i).cuff ((geom i).pants Fidx t)))
                  (face (σ t)) ∨
                IsConj ((G.bars.group i).symm ((geom i).cuff ((geom i).pants Fidx t)))
                  (face (σ t))⁻¹) ∧
              (∀ t, Transcendental (ZMod p)
                ((SLmap φ (P.integralPin.ρ i (face t))).val.trace ^ 2)) ∧
              (∀ a b : Fin 3, a ≠ b → ¬ IsSquare
                (Marking.traceDiscriminant (SLmap φ (P.integralPin.ρ i (face a))) *
                  Marking.traceDiscriminant (SLmap φ (P.integralPin.ρ i (face b))))))
          (base : ∀ i, (geom i).splitting.surface.carrier),
          (∀ i, Path (m.sphere.placedBar i).marked.space.basepoint
            ((geom i).splitting.surface.incl (base i))) →
          ∃ D : DetectionPin (k := ℂ) m,
            D.pin.toMatchedPinData = pinS ∧
            D.pin.toMatchedPinData.Rigid ∧
            D.pin.toMatchedPinData.Realizable ∧
            (∀ i, (SLmap P.domain.val.toRingHom).comp (MS.ρ i) = D.pin.ρ i) := by
  obtain ⟨p₁, p₂, hp₁, hp₂, P, hp₁_p, hp₂_p, hN, hp₁5, hp12, hQ_pin⟩ :=
    exists_rigidIndependentSatellitePin_rat N Q hQ
  refine ⟨p₁, p₂, hp₁, hp₂, hp₁_p, hp₂_p, hp₁5, hp12, P, hN, hQ_pin,
    fun S G geom hfaces base tail => ?_⟩
  let m : DetectionManifold :=
    { p₁ := p₁
      p₂ := p₂
      prime₁ := hp₁_p
      prime₂ := hp₂_p
      distinct := Nat.ne_of_lt hp12
      five_le₁ := hp₁5
      five_le₂ := le_trans hp₁5 (le_of_lt hp12)
      sphere := S
      groups := G }
  exact ⟨DetectionPin.ofCycleFaceRigidPin m P geom hfaces base tail, rfl,
    P.rigid.transport G.bars.symm, P.realizable.transport G.bars.symm,
    IntegralMatchedPin.descends_transport G.bars.symm P.domain.val.toRingHom P.descendsRho⟩

end Characters

end GeometricMarkingAndC7Reduction

end ExoticS4
