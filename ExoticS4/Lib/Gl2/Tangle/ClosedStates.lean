/- Integral closed-web states for matching spanning (F l.1201–1232). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MorseGeneration
public import ExoticS4.Lib.Gl2.Tangle.MatchingLattice
public import TauCeti.GroupTheory.Perm.SumCongr

/-! # Integral closed states and local matching spanning

Ordinary closed Morse foams preserve the homogeneous integral state lattices
`Pigments.closedDegree`. The cap case is proved by squarefree dot reduction and
the Frobenius trace, with no foam/MOY rank input. Closing a fully cut matching
endomorphism against itself then proves `MatchingModel.degree_zero_matching_span`.
This is the local degree-zero spanning result needed by the movie moves;
arbitrary matching-to-matching degrees and the reduced category comparison remain open.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace ExoticS4.Gl2

open Equiv TauCeti

variable {E F : Type} [Fintype E] [Fintype F] {R : Type} [CommRing R]
  (P : Pigments R)

namespace Pigments

/-- Evaluate the undotted cup using any chosen representative of each cycle. -/
theorem lam_apply_representatives {I : Type} [Fintype I] (π : Perm E)
    (e : I ≃ Quotient (Perm.SameCycle.setoid π)) (p : I → E)
    (hp : ∀ i, Quotient.mk _ (p i) = e i) {σ : E → Bool}
    (hσ : π ∈ colourStabilizer σ) :
    P.lam π σ = ((∏ i, (P.r (σ (p i)))⁻¹ : Rˣ) : R) := by
  classical
  rw [P.lam_apply_of_mem hσ, ← e.prod_comp]
  exact congrArg (fun u : Rˣ => (u : R)) (Finset.prod_congr rfl fun i _ =>
    congrArg (fun b => (P.r b)⁻¹)
      (eq_of_sameCycle hσ (Quotient.exact ((e i).out_eq.trans (hp i).symm))))
omit [Fintype E] [Fintype F] in
/-- Pigment-invariance is unchanged by renaming arcs. -/
theorem mem_colourStabilizer_congr (e : E ≃ F) (π : Perm E) (σ : F → Bool) :
    e.permCongr π ∈ colourStabilizer σ ↔ π ∈ colourStabilizer (σ ∘ e) := by
  constructor
  · intro h p
    simpa [Equiv.permCongr_apply] using h (e p)
  · intro h p
    simpa [Equiv.permCongr_apply] using h (e.symm p)

/-- The undotted closed-web state is natural under arc renaming. -/
theorem lam_congr (e : E ≃ F) (π : Perm E) (σ : F → Bool) :
    P.lam (e.permCongr π) σ = P.lam π (σ ∘ e) := by
  classical
  by_cases h : π ∈ colourStabilizer (σ ∘ e)
  · rw [P.lam_apply_representatives (e.permCongr π) (sameCycleQuotientCongr e rfl)
        (fun q => e q.out) (fun q => by simp [← sameCycleQuotientCongr_mk])
        ((mem_colourStabilizer_congr e π σ).mpr h), P.lam_apply_of_mem h]
    rfl
  · rw [P.lam_apply_of_not_mem h, P.lam_apply_of_not_mem
      (fun he => h ((mem_colourStabilizer_congr e π σ).mp he))]

omit [Fintype E] [Fintype F] in
/-- Cycle-invariant colourings of a disjoint union are independent. -/
theorem mem_colourStabilizer_sum (π : Perm E) (ρ : Perm F) (σ : E ⊕ F → Bool) :
    Perm.sumCongr π ρ ∈ colourStabilizer σ ↔
      π ∈ colourStabilizer (σ ∘ Sum.inl) ∧ ρ ∈ colourStabilizer (σ ∘ Sum.inr) :=
  ⟨fun h => ⟨fun p => h (Sum.inl p), fun p => h (Sum.inr p)⟩,
    fun h p => match p with | .inl p => h.1 p | .inr p => h.2 p⟩

/-- The undotted cup state factors across a disjoint union. -/
theorem lam_sumCongr (π : Perm E) (ρ : Perm F) (σ : E ⊕ F → Bool) :
    P.lam (Perm.sumCongr π ρ) σ = P.lam π (σ ∘ Sum.inl) * P.lam ρ (σ ∘ Sum.inr) := by
  classical
  by_cases h : Perm.sumCongr π ρ ∈ colourStabilizer σ
  · rw [P.lam_apply_representatives (Perm.sumCongr π ρ)
        (Perm.sameCycleQuotientSumCongrEquiv π ρ).symm
        (Sum.elim (fun q => Sum.inl q.out) (fun q => Sum.inr q.out))
        (by rintro (q | q) <;> simp [← Perm.sameCycleQuotientSumCongrEquiv_symm_inl_mk,
          ← Perm.sameCycleQuotientSumCongrEquiv_symm_inr_mk]) h,
        Fintype.prod_sum_type, Units.val_mul,
        P.lam_apply_of_mem ((mem_colourStabilizer_sum π ρ σ).mp h).1,
        P.lam_apply_of_mem ((mem_colourStabilizer_sum π ρ σ).mp h).2]
    rfl
  · rw [P.lam_apply_of_not_mem h]
    rcases not_and_or.mp (fun hs => h ((mem_colourStabilizer_sum π ρ σ).mpr hs)) with hπ | hρ
    · rw [P.lam_apply_of_not_mem hπ, zero_mul]
    · rw [P.lam_apply_of_not_mem hρ, mul_zero]

/-- A one-point closed web has the inverse-pigment cup coefficient. -/
theorem lam_punit (σ : PUnit.{1} → Bool) :
    P.lam (1 : Perm PUnit.{1}) σ = ((P.r (σ PUnit.unit))⁻¹ : Rˣ) := by
  classical
  simp [Pigments.lam]

omit [Fintype E] in
/-- Adjoining a fixed point is a disjoint union after the standard Option renaming. -/
theorem optionCongr_as_sum (π : Perm E) :
    (optionEquivSumPUnit E).permCongr (optionCongr π) = Perm.sumCongr π (1 : Perm PUnit.{1}) := by
  ext p
  cases p <;> rfl

/-- The cup coefficient for a newborn circle factors from the old state. -/
theorem lam_optionCongr (π : Perm E) (σ : Option E → Bool) :
    P.lam (optionCongr π) σ =
      P.lam π (σ ∘ some) * ((P.r (σ none))⁻¹ : Rˣ) := by
  have h := P.lam_congr (optionEquivSumPUnit E) (optionCongr π)
    (σ ∘ (optionEquivSumPUnit E).symm)
  simpa only [optionCongr_as_sum, P.lam_sumCongr, P.lam_punit, Function.comp_def,
    optionEquivSumPUnit_symm_inl, optionEquivSumPUnit_symm_inr, Equiv.symm_apply_apply] using h.symm

variable {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Squarefree dot monomials with the full homogeneous T exponent retained. -/
def squarefreeDotDegree (n : ℕ) : Submodule k (ColFun E R) :=
  Submodule.span k {f | ∃ (j : ℕ) (S : Finset E), S.card + 2 * j = n ∧
    f = P.tee ^ j * ∏ p ∈ S, P.dot p}

omit [Fintype E] in
/-- Dot reduction on a squarefree monomial, before taking any quotient. -/
theorem dot_mul_squarefree [DecidableEq E] (p : E) (S : Finset E) :
    P.dot p * (∏ q ∈ S, P.dot q) =
      if p ∈ S then P.tee * ∏ q ∈ S.erase p, P.dot q else ∏ q ∈ insert p S, P.dot q := by
  split_ifs with hp
  · rw [← Finset.mul_prod_erase S P.dot hp, ← mul_assoc, P.dot_mul_dot]
  · exact (Finset.prod_insert hp).symm

omit [Fintype E] in
/-- Multiplication by a dot preserves the homogeneous squarefree span. -/
theorem dot_mul_mem_squarefreeDotDegree (p : E) {n : ℕ} {x : ColFun E R}
    (hx : x ∈ P.squarefreeDotDegree (k := k) n) :
    P.dot p * x ∈ P.squarefreeDotDegree (k := k) (n + 1) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, S, rfl, rfl⟩ := hx
    rw [mul_left_comm, P.dot_mul_squarefree]
    split_ifs with h
    · refine Submodule.subset_span ⟨j + 1, S.erase p, ?_, by rw [pow_succ]; ring⟩
      have := Finset.card_pos.2 ⟨_, h⟩
      rw [Finset.card_erase_of_mem h]
      omega
    · exact Submodule.subset_span ⟨j, insert p S,
        by rw [Finset.card_insert_of_notMem h]; ring, rfl⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

omit [Fintype E] in
/-- T multiplication preserves the homogeneous squarefree span. -/
theorem tee_mul_mem_squarefreeDotDegree {n : ℕ} {x : ColFun E R}
    (hx : x ∈ P.squarefreeDotDegree (k := k) n) :
    P.tee * x ∈ P.squarefreeDotDegree (k := k) (n + 2) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, S, rfl, rfl⟩ := hx
    exact Submodule.subset_span ⟨j + 1, S, by ring, by rw [pow_succ]; ring⟩
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

omit [Fintype E] in
/-- Every dot monomial reduces to the squarefree span in the same degree. -/
theorem monomial_mem_squarefreeDotDegree (l : List E) (j : ℕ) :
    P.tee ^ j * (l.map P.dot).prod ∈ P.squarefreeDotDegree (k := k) (l.length + 2 * j) := by
  induction j with
  | zero =>
    induction l with
    | nil => exact Submodule.subset_span ⟨0, ∅, rfl, by simp⟩
    | cons p l ih => simpa using P.dot_mul_mem_squarefreeDotDegree p ih
  | succ j ih =>
    convert P.tee_mul_mem_squarefreeDotDegree ih using 1
    ring

omit [Fintype E] in
/-- Integral homogeneous dot reduction: no generic-fibre coefficient extension is used. -/
theorem dotDeg_le_squarefreeDotDegree (n : ℕ) :
    P.dotDeg k n ≤ P.squarefreeDotDegree (E := E) (k := k) n := by
  rw [dotDeg, Submodule.span_le]
  rintro _ ⟨l, j, rfl, rfl⟩
  exact P.monomial_mem_squarefreeDotDegree l j

/-- The Frobenius trace of a dot polynomial on one circle. -/
def dotTrace (f : ColFun (Option E) R) : ColFun E R := fun σ =>
  (((P.r false)⁻¹ : Rˣ) : R) ^ 2 * f (Tangle.Web.extend false σ) +
  (((P.r true)⁻¹ : Rˣ) : R) ^ 2 * f (Tangle.Web.extend true σ)

omit [Fintype E] in
/-- A single dotted pigment has trace one half, before summing the pigments. -/
theorem inv_sq_mul_dot (b : Bool) (σ : E → Bool) :
    (((P.r b)⁻¹ : Rˣ) : R) ^ 2 * P.dot none (Tangle.Web.extend b σ) = (⅟2 : R) := by
  unfold Pigments.dot
  rw [Tangle.Web.extend_none, mul_left_comm, ← mul_pow, Units.inv_mul, one_pow, mul_one]

omit [Fintype E] in
/-- Dots away from the new circle are unchanged by extending a colouring. -/
theorem prod_erase_none_dot [DecidableEq E] (S : Finset (Option E)) (b : Bool) (σ : E → Bool) :
    (∏ p ∈ S.erase none, P.dot p (Tangle.Web.extend b σ)) =
      ∏ p ∈ S.eraseNone, P.dot p σ := by
  rw [← Finset.map_some_eraseNone, Finset.prod_map]
  rfl

omit [Fintype E] in
/-- On squarefree dot monomials, a cap extracts exactly the circle-dot coefficient. -/
theorem dotTrace_squarefree [DecidableEq E] (j : ℕ) (S : Finset (Option E)) :
    P.dotTrace (P.tee ^ j * ∏ p ∈ S, P.dot p) =
      if none ∈ S then P.tee ^ j * ∏ p ∈ S.eraseNone, P.dot p else 0 := by
  funext σ
  simp only [dotTrace, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply]
  by_cases h : none ∈ S
  · rw [ite_eq_left h, Pi.mul_apply, Pi.pow_apply, Finset.prod_apply,
      ← Finset.mul_prod_erase S (fun p => P.dot p (Tangle.Web.extend false σ)) h,
      ← Finset.mul_prod_erase S (fun p => P.dot p (Tangle.Web.extend true σ)) h,
      P.prod_erase_none_dot, P.prod_erase_none_dot]
    have ht : (((P.r false)⁻¹ : Rˣ) : R) ^ 2 * P.dot none (Tangle.Web.extend false σ) +
        (((P.r true)⁻¹ : Rˣ) : R) ^ 2 * P.dot none (Tangle.Web.extend true σ) = 1 := by
      rw [P.inv_sq_mul_dot, P.inv_sq_mul_dot, invOf_two_add_invOf_two]
    dsimp only [Pigments.tee]
    linear_combination (((⅟2 * (P.r false : R) ^ 2) ^ 2) ^ j *
      ∏ p ∈ S.eraseNone, P.dot p σ) * ht
  · rw [ite_eq_right h]
    have hp := P.prod_erase_none_dot S
    rw [Finset.erase_eq_of_notMem h] at hp
    rw [hp false σ, hp true σ]
    dsimp only [Pigments.tee, Pi.zero_apply]
    linear_combination (((⅟2 * (P.r false : R) ^ 2) ^ 2) ^ j *
      ∏ p ∈ S.eraseNone, P.dot p σ) * P.inv_sq_add_inv_sq

/-- Reinterpreting dot polynomials along a map of arc labels. -/
def colourPull (e : E → F) : ColFun E R →ₗ[k] ColFun F R where
  toFun f σ := f (σ ∘ e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype E] in
/-- A change of arc labels preserves the homogeneous dot degree. -/
theorem colourPull_mem_dotDeg (e : E → F) {n : ℕ} {f : ColFun E R}
    (hf : f ∈ P.dotDeg k n) : colourPull (k := k) e f ∈ P.dotDeg k n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, j, rfl, rfl⟩ := hf
    convert P.monomial_mem_dotDeg (k := k) (l.map e) j using 1
    · simp only [List.length_map]
    · ext σ
      simp [colourPull, Pi.list_prod_apply, List.map_map, Pigments.tee, Pigments.dot,
        Function.comp_def]
  | zero => exact zero_mem _
  | add f g _ _ hf hg => exact add_mem hf hg
  | smul a f _ hf => exact Submodule.smul_mem _ a hf

/-- The integral state module of a closed permutation web in quantum degree q.
The undotted state starts in degree minus the number of circles (F l.1229). -/
def closedDegree (π : Perm E) (q : ℤ) : Submodule k (ColFun E R) :=
  ⨆ n : ℕ, if q = -(orbitCount π : ℤ) + 2 * n then P.gradedHom k π n else ⊥

/-- A homogeneous dot polynomial gives a closed-web state in the advertised degree. -/
theorem gradedHom_le_closedDegree (π : Perm E) (n : ℕ) :
    P.gradedHom k π n ≤ P.closedDegree (k := k) π (-(orbitCount π : ℤ) + 2 * n) := by
  classical
  exact le_iSup_of_le n (by simp only; exact le_rfl)

/-- To preserve all state degrees, it suffices to check the homogeneous arc generators. -/
theorem closedDegree_map_le (π : Perm E) (ρ : Perm F) (d : ℤ)
    (L : ColFun E R →ₗ[k] ColFun F R)
    (h : ∀ n, (P.gradedHom k π n).map L ≤
      P.closedDegree (k := k) ρ (-(orbitCount π : ℤ) + 2 * n + d)) (q : ℤ) :
    (P.closedDegree (k := k) π q).map L ≤ P.closedDegree (k := k) ρ (q + d) := by
  classical
  simp only [closedDegree, Submodule.map_iSup, iSup_le_iff]
  intro n
  split_ifs with hn
  · exact hn ▸ h n
  · simp only [Submodule.map_bot, bot_le]

/-- A new bare circle adds one permutation cycle. -/
theorem orbitCount_optionCongr (π : Perm E) : orbitCount (optionCongr π) = orbitCount π + 1 := by
  have h := congrArg orbitCount (optionCongr_as_sum π)
  simpa only [Equiv.orbitCount_permCongr, Perm.orbitCount_sumCongr, orbitCount_one,
    Nat.card_eq_fintype_card, Fintype.card_punit] using h

/-- The one-circle trace is linear over the original coefficient ring. -/
def dotTraceLinear : ColFun (Option E) R →ₗ[k] ColFun E R where
  toFun := P.dotTrace
  map_add' f g := by
    ext σ
    simp only [dotTrace, Pi.add_apply]
    ring
  map_smul' a f := by
    ext σ
    simp only [dotTrace, Pi.smul_apply, Algebra.smul_def, RingHom.id_apply]
    ring

/-- An integral cap lowers the actual quantum state degree by one. -/
theorem lam_mul_dotTrace_mem (π : Perm E) {n : ℕ} {g : ColFun (Option E) R}
    (hg : g ∈ P.dotDeg k n) :
    P.lam π * P.dotTrace g ∈ P.closedDegree (k := k) π
      (-(orbitCount (optionCongr π) : ℤ) + 2 * n - 1) := by
  classical
  have hs : P.squarefreeDotDegree (k := k) n ≤
      (P.closedDegree (k := k) π (-(orbitCount (optionCongr π) : ℤ) + 2 * n - 1)).comap
        ((LinearMap.mulLeft k (P.lam π)).comp (P.dotTraceLinear (k := k))) := by
    rw [squarefreeDotDegree, Submodule.span_le]
    rintro _ ⟨j, S, hn, rfl⟩
    change P.lam π * P.dotTrace (P.tee ^ j * ∏ p ∈ S, P.dot p) ∈
      P.closedDegree (k := k) π (-(orbitCount (optionCongr π) : ℤ) + 2 * n - 1)
    rw [P.dotTrace_squarefree]
    split_ifs with hS
    · have hg' : P.tee ^ j * (∏ p ∈ S.eraseNone, P.dot p) ∈
          P.dotDeg k (S.eraseNone.card + 2 * j) := by
        simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Nat.mul_comm,
          Nat.add_comm] using P.mul_mem_dotDeg
            (P.pow_mem_dotDeg (P.tee_mem_dotDeg (k := k) (O := E)) j)
            (P.prod_mem_dotDeg S.eraseNone P.dot (fun _ => 1) (fun p _ => P.dot_mem_dotDeg p))
      have he : -(orbitCount (optionCongr π) : ℤ) + 2 * n - 1 =
          -(orbitCount π : ℤ) + 2 * (S.eraseNone.card + 2 * j : ℕ) := by
        have hc := Finset.card_eraseNone_of_mem hS
        have hp := Finset.card_pos.mpr ⟨none, hS⟩
        rw [orbitCount_optionCongr]
        omega
      rw [he]
      exact P.gradedHom_le_closedDegree π _ (P.mem_gradedHom.mpr ⟨_, hg', rfl⟩)
    · simpa only [mul_zero] using (zero_mem (P.closedDegree (k := k) π
        (-(orbitCount (optionCongr π) : ℤ) + 2 * n - 1)))
  exact hs (P.dotDeg_le_squarefreeDotDegree n hg)

/-- At the lowest state degree, the integral closed lattice is exactly the undotted line. -/
theorem closedDegree_low_eq_span (π : Perm E) :
    P.closedDegree (k := k) π (-(orbitCount π : ℤ)) = Submodule.span k {P.lam π} := by
  classical
  apply le_antisymm
  · rw [closedDegree, iSup_le_iff]
    intro n
    split_ifs with hn
    · have hn0 : n = 0 := by omega
      subst n
      rw [gradedHom, Submodule.map_le_iff_le_comap, dotDeg, Submodule.span_le]
      rintro _ ⟨l, j, hj, rfl⟩
      have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
      have hj0 : j = 0 := by omega
      subst l
      subst j
      simp
    · exact bot_le
  · rw [Submodule.span_le]
    rintro _ (rfl : _ = _)
    change P.lam π ∈ P.closedDegree (k := k) π (-(orbitCount π : ℤ))
    simpa only [Nat.cast_zero, mul_zero, add_zero] using
      P.gradedHom_le_closedDegree (k := k) π 0
        (P.mem_gradedHom.mpr ⟨1, P.one_mem_dotDeg, mul_one _⟩)


end Pigments
namespace Tangle

open Web

variable {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Applying a colouring matrix to a row state, over the original coefficient ring. -/
def stateAction [DecidableEq E] (M : Matrix (E → Bool) (F → Bool) R) :
  ColFun E R →ₗ[k] ColFun F R :=
  M.vecMulLinear.restrictScalars k

omit [Fintype E] in
/-- Admissibility on a closed web is invariance around every cycle. -/
theorem closed_adm_iff (W : Web Empty E) (σ : E → Bool) :
    W.Adm σ ↔ W.next ∈ colourStabilizer σ :=
  ⟨fun h p => h p (fun ⟨c, _⟩ => nomatch c), fun h p _ => h p⟩

omit [Invertible (2 : R)] in
/-- The undotted state already vanishes off the admissible closed colourings. -/
theorem chi_mul_lam_closed (W : Web Empty E) (σ : E → Bool) :
    chi (W.Adm σ) * P.lam W.next σ = P.lam W.next σ := by
  by_cases h : W.Adm σ
  · rw [chi_pos h, one_mul]
  · rw [chi_neg h, P.lam_apply_of_not_mem (fun hs => h ((closed_adm_iff W σ).mpr hs)),
      mul_zero]

omit [Invertible (2 : R)] in
/-- A closed-circle cap is exactly the integral Frobenius trace on dot polynomials. -/
theorem stateAction_death [DecidableEq E] (W : Web Empty E) (g : ColFun (Option E) R) :
    stateAction (k := k) (W.deathMat P) (P.lam W.addCircle.next * g) =
      P.lam W.next * P.dotTrace g := by
  funext σ
  change (∑ τ, (P.lam W.addCircle.next τ * g τ) * W.deathMat P τ σ) = _
  have hs (τ : Option E → Bool) :
      P.lam W.addCircle.next τ * g τ * W.deathMat P τ σ =
        chi (τ ∘ some = σ) * (chi (W.Adm σ) *
          (P.lam W.addCircle.next τ * g τ * (((P.r (τ none))⁻¹ : Rˣ) : R))) := by
    rw [Web.deathMat, ← chi_mul_chi]
    ring
  rw [Finset.sum_congr rfl (fun τ _ => hs τ), Web.sum_extend]
  simp only [Web.addCircle, P.lam_optionCongr, Web.extend_comp_some, Web.extend_none, Pi.mul_apply]
  dsimp only [Pigments.dotTrace]
  linear_combination
    ((((P.r false)⁻¹ : Rˣ) : R) ^ 2 * g (extend false σ) +
      (((P.r true)⁻¹ : Rˣ) : R) ^ 2 * g (extend true σ)) * chi_mul_lam_closed P W σ

omit [Invertible (2 : R)] in
/-- A circle birth adds the inverse-pigment cup and leaves the old dot polynomial unchanged. -/
theorem stateAction_birth [DecidableEq E] (W : Web Empty E) (g : ColFun E R) :
    stateAction (k := k) (W.birthMat P) (P.lam W.next * g) =
      P.lam W.addCircle.next * Pigments.colourPull (k := k) some g := by
  funext τ
  change (∑ σ, (P.lam W.next σ * g σ) * W.birthMat P σ τ) = _
  rw [Finset.sum_eq_single (τ ∘ some)]
  · simp only [Web.birthMat, and_true, Pi.mul_apply, Web.addCircle, P.lam_optionCongr,
      Pigments.colourPull, LinearMap.coe_mk, AddHom.coe_mk]
    linear_combination (g (τ ∘ some) * (((P.r (τ none))⁻¹ : Rˣ) : R)) *
      chi_mul_lam_closed P W (τ ∘ some)
  · intro σ _ hσ
    simp [Web.birthMat, chi, Ne.symm hσ]
  · simp

/-- A dot multiplies the closed-state polynomial by the corresponding dot. -/
theorem stateAction_dot [DecidableEq E] (W : Web Empty E) (p : E) (g : ColFun E R) :
    stateAction (k := k) (W.dotMat P p) (P.lam W.next * g) =
      P.lam W.next * (g * P.dot p) := by
  funext σ
  change Matrix.vecMul (P.lam W.next * g) (W.dotMat P p) σ = _
  rw [Web.dotMat, Matrix.vecMul_diagonal]
  simp only [Pi.mul_apply]
  linear_combination (g σ * P.dot p σ) * chi_mul_lam_closed P W σ

omit [Invertible (2 : R)] in
/-- A saddle acts by the graded arc product with the transposition cup. -/
theorem stateAction_saddle [DecidableEq E] (W : Web Empty E) (a b : E) (hab : a ≠ b)
    (f : ColFun E R) :
    stateAction (k := k) (W.saddleMat P a b) (P.lam W.next * f) =
      (P.lam W.next * f) * P.lam (swap a b) * P.theta := by
  funext σ
  change Matrix.vecMul (P.lam W.next * f) (W.saddleMat P a b) σ = _
  rw [Web.saddleMat, Matrix.vecMul_diagonal]
  simp only [Pi.mul_apply, ← chi_mul_chi]
  rw [mul_assoc (P.lam W.next σ * f σ), P.lam_swap_mul_theta_apply hab]
  by_cases hc : σ a = σ b
  · rw [ite_eq_left hc, chi_pos hc, mul_one]
    linear_combination (f σ * (P.r (σ a) : R)) * chi_mul_lam_closed P W σ
  · simp only [ite_eq_right hc, chi_neg hc, mul_zero, zero_mul]

omit [Invertible (2 : R)] in
/-- Arc renaming carries a closed state to the same dot polynomial with renamed labels. -/
theorem stateAction_relabel [DecidableEq E] (W : Web Empty E)
    (e : E ≃ F) (g : ColFun E R) :
    stateAction (k := k) (W.relabelMat e) (P.lam W.next * g) =
      P.lam (W.relabel e).next * Pigments.colourPull (k := k) e g := by
  funext τ
  have hm := Web.mul_relabelMat_apply W e (fun (_ : Unit) σ => (P.lam W.next * g) σ) () τ
  change ((fun (_ : Unit) σ => (P.lam W.next * g) σ) ⬝ W.relabelMat e) () τ = _
  rw [hm]
  simp only [Pi.mul_apply, Web.relabel, P.lam_congr, Pigments.colourPull,
    LinearMap.coe_mk, AddHom.coe_mk]
  linear_combination g (τ ∘ e) * chi_mul_lam_closed P W (τ ∘ e)

variable {P}

/-- An ordinary closed Morse foam preserves the integral homogeneous state lattices. -/
theorem IsMorseFoam.closedStates [DecidableEq E] [DecidableEq F]
    {W : Web Empty E} {V : Web Empty F} {d : ℤ}
    {M : Matrix (E → Bool) (F → Bool) R} (h : IsMorseFoam P k W V d M) (q : ℤ) :
    (P.closedDegree (k := k) W.next q).map (stateAction (k := k) M) ≤
      P.closedDegree (k := k) V.next (q + d) := by
  induction h generalizing q with
  | zero W V d =>
    rintro _ ⟨f, hf, rfl⟩
    simpa only [stateAction, LinearMap.restrictScalars_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_zero] using (zero_mem (P.closedDegree (k := k) V.next (q + d)))
  | add h g ih ig =>
    rintro _ ⟨f, hf, rfl⟩
    simpa only [stateAction, LinearMap.restrictScalars_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_add] using add_mem (ih q ⟨f, hf, rfl⟩) (ig q ⟨f, hf, rfl⟩)
  | smul a h ih =>
    rintro _ ⟨f, hf, rfl⟩
    simpa only [stateAction, LinearMap.restrictScalars_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_smul] using Submodule.smul_mem _ a (ih q ⟨f, hf, rfl⟩)
  | id W =>
    refine P.closedDegree_map_le _ _ 0 _ ?_ q
    intro n f hf
    obtain ⟨f, hf, rfl⟩ := hf
    obtain ⟨g, hg, rfl⟩ := P.mem_gradedHom.mp hf
    have he : stateAction (k := k) W.proj (P.lam W.next * g) = P.lam W.next * g := by
      funext σ
      change Matrix.vecMul (P.lam W.next * g) W.proj σ = _
      rw [Web.proj, Matrix.vecMul_diagonal]
      simp only [Pi.mul_apply]
      linear_combination g σ * chi_mul_lam_closed P W σ
    rw [he, add_zero]
    exact P.gradedHom_le_closedDegree _ n (P.mem_gradedHom.mpr ⟨g, hg, rfl⟩)
  | comp h g ih ig =>
    rintro _ ⟨f, hf, rfl⟩
    have hf' := ih q ⟨f, hf, rfl⟩
    have hf'' := ig _ ⟨_, hf', rfl⟩
    simpa only [stateAction, LinearMap.restrictScalars_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul, add_assoc] using hf''
  | dot W p =>
    refine P.closedDegree_map_le _ _ 2 _ ?_ q
    intro n f hf
    obtain ⟨f, hf, rfl⟩ := hf
    obtain ⟨g, hg, rfl⟩ := P.mem_gradedHom.mp hf
    rw [stateAction_dot]
    convert P.gradedHom_le_closedDegree W.next (n + 1) (P.mem_gradedHom.mpr
      ⟨_, P.mul_mem_dotDeg hg (P.dot_mem_dotDeg p), rfl⟩) using 1
    congr 1
    push_cast
    ring
  | saddle W a b hab =>
    refine P.closedDegree_map_le _ _ 1 _ ?_ q
    intro n f hf
    obtain ⟨f, hf, rfl⟩ := hf
    obtain ⟨g, hg, rfl⟩ := P.mem_gradedHom.mp hf
    rw [stateAction_saddle P W a b hab]
    have hm := P.mul_mul_theta_mem_gradedHom W.next (swap a b)
      (P.mem_gradedHom.mpr ⟨g, hg, rfl⟩ : P.lam W.next * g ∈ P.gradedHom k W.next n)
      (P.mem_gradedHom.mpr ⟨1, P.one_mem_dotDeg, mul_one _⟩ :
        P.lam (swap a b) ∈ P.gradedHom k (swap a b) 0)
    have hw := two_mul_compWeight W.next (swap a b)
    simp only [← Nat.card_eq_fintype_card, ← orbitCount_def] at hw
    have hc := orbitCount_swap_add_one hab
    have he : -(orbitCount W.next : ℤ) + 2 * n + 1 =
        -(orbitCount (swap a b * W.next) : ℤ) +
          2 * (n + 0 + compWeight W.next (swap a b) : ℕ) := by omega
    rw [he]
    simpa only [Web.surgery] using P.gradedHom_le_closedDegree _ _ hm
  | birth W =>
    refine P.closedDegree_map_le _ _ (-1) _ ?_ q
    intro n f hf
    obtain ⟨f, hf, rfl⟩ := hf
    obtain ⟨g, hg, rfl⟩ := P.mem_gradedHom.mp hf
    rw [stateAction_birth]
    have he : -(orbitCount W.next : ℤ) + 2 * n + -1 =
        -(orbitCount W.addCircle.next : ℤ) + 2 * n := by
      simp only [Web.addCircle, Pigments.orbitCount_optionCongr, Nat.cast_add, Nat.cast_one]
      ring
    rw [he]
    exact P.gradedHom_le_closedDegree _ n (P.mem_gradedHom.mpr
      ⟨_, P.colourPull_mem_dotDeg some hg, rfl⟩)
  | death W =>
    refine P.closedDegree_map_le _ _ (-1) _ ?_ q
    intro n f hf
    obtain ⟨f, hf, rfl⟩ := hf
    obtain ⟨g, hg, rfl⟩ := P.mem_gradedHom.mp hf
    rw [stateAction_death]
    simpa only [Web.addCircle, sub_eq_add_neg] using P.lam_mul_dotTrace_mem W.next hg
  | relabel W e =>
    refine P.closedDegree_map_le _ _ 0 _ ?_ q
    intro n f hf
    obtain ⟨f, hf, rfl⟩ := hf
    obtain ⟨g, hg, rfl⟩ := P.mem_gradedHom.mp hf
    rw [stateAction_relabel]
    have he : -(orbitCount W.next : ℤ) + 2 * n + 0 =
        -(orbitCount (W.relabel e).next : ℤ) + 2 * n := by
      simp only [Web.relabel, Equiv.orbitCount_permCongr, add_zero]
    rw [he]
    exact P.gradedHom_le_closedDegree _ n (P.mem_gradedHom.mpr
      ⟨_, P.colourPull_mem_dotDeg e hg, rfl⟩)
/-- All generated closed foams preserve the integral state lattices; planar constructors
are first eliminated by the proved ordinary Morse-generation equivalence. -/
theorem IsFoam.closedStates [DecidableEq E] [DecidableEq F]
    {W : Web Empty E} {V : Web Empty F} {d : ℤ}
    {M : Matrix (E → Bool) (F → Bool) R} (h : IsFoam P k W V d M) (q : ℤ) :
    (P.closedDegree (k := k) W.next q).map (stateAction (k := k) M) ≤
      P.closedDegree (k := k) V.next (q + d) := h.isMorseFoam.closedStates q

namespace MatchingModel

/-- The disjoint union of circles with one arc per circle. -/
def closedIdentityWeb : Web Empty E := ⟨1, Function.Embedding.ofIsEmpty⟩

omit [Fintype E] in
/-- Every colouring of the disjoint one-arc circles is admissible. -/
theorem closedIdentityWeb_adm (σ : E → Bool) : (closedIdentityWeb (E := E)).Adm σ :=
  fun _ _ => rfl

omit [Fintype E] in
/-- Closing a fully cut matching against itself gives the one-arc circle presentation. -/
theorem close_matching_self (a : Perm E) :
    ((web a).reglue a).reindex (Function.Embedding.ofIsEmpty : Empty ↪ E) =
      closedIdentityWeb (E := E) := by
  refine Web.ext (Equiv.ext fun p => ?_) (Function.Embedding.ext fun c => nomatch c)
  change a⁻¹ (a.viaEmbedding (Function.Embedding.refl E) p) = p
  exact (congrArg (fun q => a.symm q) (a.viaEmbedding_apply (Function.Embedding.refl E) p)).trans
    (a.symm_apply_apply p)

/-- Closing a matching endomorphism against itself keeps its actual matrix. -/
theorem close_matching_self_isFoam [DecidableEq E] {a : Perm E} {d : ℤ}
    {M : Matrix (E → Bool) (E → Bool) R} (h : IsFoam P k (web a) (web a) d M) :
    IsFoam P k (closedIdentityWeb (E := E)) (closedIdentityWeb (E := E)) d M := by
  have hc := (h.reglue a).reindex (Function.Embedding.ofIsEmpty : Empty ↪ E)
  rw [MatchingModel.close_matching_self] at hc
  have hp : (closedIdentityWeb (E := E)).proj = (1 : Matrix (E → Bool) (E → Bool) R) := by
    simp [Web.proj, chi_pos (closedIdentityWeb_adm (E := E) _)]
  simpa only [hp, Matrix.one_mul] using hc
/-- **Local matching spanning, degree zero.** Every actual generated endomorphism
of a fully cut interval matching is an integral scalar identity (F l.1206–1211).
No foam/MOY rank hypothesis or scalar extension is used. -/
theorem degree_zero_matching_span [DecidableEq E] (a : Perm E)
    {M : Matrix (E → Bool) (E → Bool) R} (h : IsFoam P k (web a) (web a) 0 M) :
    ∃ c : k, M = c • (web a).proj := by
  have hclosed := close_matching_self_isFoam h
  have hl : P.lam (1 : Perm E) ∈
      P.closedDegree (k := k) (1 : Perm E) (-(orbitCount (1 : Perm E) : ℤ)) := by
    rw [P.closedDegree_low_eq_span]
    exact Submodule.mem_span_singleton_self _
  have hm := hclosed.closedStates (-(orbitCount (1 : Perm E) : ℤ)) ⟨P.lam 1, hl, rfl⟩
  have hm' : stateAction (k := k) M (P.lam (1 : Perm E)) ∈
      Submodule.span k {P.lam (1 : Perm E)} := by
    simpa only [closedIdentityWeb, add_zero, P.closedDegree_low_eq_span] using hm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm'
  have hact : stateAction (k := k) M (P.lam (1 : Perm E)) =
      P.lam (1 : Perm E) * Matrix.diag M := by
    funext σ
    change Matrix.vecMul (P.lam (1 : Perm E)) M σ = _
    conv_lhs => rw [← diagonal_diag h.supported]
    exact Matrix.vecMul_diagonal _ _ σ
  have hf : c • (1 : ColFun E R) = Matrix.diag M := by
    calc
      c • (1 : ColFun E R) = (c • P.lam (1 : Perm E)) * P.theta := by
        rw [smul_mul_assoc, P.lam_one_mul_theta]
      _ = (P.lam (1 : Perm E) * Matrix.diag M) * P.theta := by rw [hc, hact]
      _ = Matrix.diag M := by rw [mul_right_comm, P.lam_one_mul_theta, one_mul]
  refine ⟨c, ?_⟩
  have hp : (web a).proj = (Matrix.diagonal 1 : Matrix (E → Bool) (E → Bool) R) :=
    congrArg Matrix.diagonal (funext fun σ => chi_pos (adm a σ))
  rw [← diagonal_diag h.supported, ← hf, Matrix.diagonal_smul, hp]




end MatchingModel

end Tangle

end ExoticS4.Gl2
