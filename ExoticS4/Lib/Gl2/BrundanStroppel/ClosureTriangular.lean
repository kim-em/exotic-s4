module

public import ExoticS4.Lib.Gl2.BrundanStroppel.ClosureProduct
public import ExoticS4.Lib.Gl2.BrundanStroppel.GlobalGrade
public import ExoticS4.Lib.Gl2.Disk

/-!
# Triangular support and maximal-label products in the Brundan–Stroppel closure

In the fibre `Arc₀` at `T = 0`, we expand the product `dotted₀ S₁ ≫ dotted₀ S₂` explicitly
orbit by orbit using `lam_mul_lam_mul_theta`. Combined with the circle parity alternation and
global degree equality of `GlobalGrade`, this yields:

* **Bruhat/prefix triangularity** (Brundan–Stroppel I, Corollary 3.2): every surviving basis term
  `(a λ c)` in `(a μ b) ≫ (b ν c)` satisfies `μ.PrefixLE λ` and `ν.PrefixLE λ`, so upper sets
  of weights generate two-sided ideals in both `Arc₀` and `projectedClosureComp`.
* **Associativity, units, and dg-category structure** on the extended block `K^m_m` defined via
  `projectedClosureComp` (Brundan–Stroppel I, (4.8)).
* **Maximal-label coefficient-one product and deletion-ideal factorization**
  (Brundan–Stroppel I, Theorem 3.1(iii), Theorem 4.4(iii), Corollary 4.5): for a maximal remaining
  weight `μ`, the basis pairs indexed by `maximumBasisEquiv` multiply to the corresponding basis
  diagram with coefficient `1`, yielding the linear equivalence
  `K e_μ ⊗_k e_μ K ≃ₗ[k] K e_μ K` in the surviving quotient.
-/

public noncomputable section

namespace ExoticS4.Gl2

open CategoryTheory Equiv TensorProduct

/-! ### Closed-form multiplication in `Arc₀` -/

section ArcComp

variable {O : Type*} [Fintype O] {R k : Type*} [CommRing R] [Invertible (2 : R)]
  [CommRing k] [Algebra k R] {P : Pigments R}

open Classical in
/-- The cycles of `τ * ρ` lying in a given orbit `K` of `⟨ρ, τ⟩`. -/
def outCycles (ρ τ : Perm O) (K : PairOrbit ρ τ) :
    Finset (Quotient (Perm.SameCycle.setoid (τ * ρ))) :=
  Finset.univ.filter fun C => cycleOrbit ρ τ (mul_mem_closure ρ τ) C = K

open Classical in
/-- The subset of `S₁` (cycles of `ρ`) lying in orbit `K`. -/
def leftCyclesIn (ρ τ : Perm O) (S₁ : Finset (Quotient (Perm.SameCycle.setoid ρ)))
    (K : PairOrbit ρ τ) : Finset (Quotient (Perm.SameCycle.setoid ρ)) :=
  S₁.filter fun C => cycleOrbit ρ τ (left_mem_closure ρ τ) C = K

open Classical in
/-- The subset of `S₂` (cycles of `τ`) lying in orbit `K`. -/
def rightCyclesIn (ρ τ : Perm O) (S₂ : Finset (Quotient (Perm.SameCycle.setoid τ)))
    (K : PairOrbit ρ τ) : Finset (Quotient (Perm.SameCycle.setoid τ)) :=
  S₂.filter fun D => cycleOrbit ρ τ (right_mem_closure ρ τ) D = K

open Classical in
/-- Total dot + genus budget on orbit `K` for composing `S₁` and `S₂`. -/
def orbitDotCount (ρ τ : Perm O) (S₁ : Finset (Quotient (Perm.SameCycle.setoid ρ)))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid τ))) (K : PairOrbit ρ τ) : ℕ :=
  (leftCyclesIn ρ τ S₁ K).card + (rightCyclesIn ρ τ S₂ K).card + orbitGenus ρ τ K

open Classical in
/-- The valid dotted cycle subsets of `τ * ρ` surviving in the product `b_{S₁} ≫ b_{S₂}` at
`T = 0`: on each orbit `K`, the sum of incoming dots, genus, and undotted outgoing cycles is `1`. -/
def validOrbitSets (ρ τ : Perm O) (S₁ : Finset (Quotient (Perm.SameCycle.setoid ρ)))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid τ)))
    (Ks : Finset (PairOrbit ρ τ)) :
    Finset (Finset (Quotient (Perm.SameCycle.setoid (τ * ρ)))) :=
  Finset.univ.filter fun U =>
    (∀ C ∈ U, cycleOrbit ρ τ (mul_mem_closure ρ τ) C ∈ Ks) ∧
    ∀ K ∈ Ks, orbitDotCount ρ τ S₁ S₂ K + ((outCycles ρ τ K).filter (· ∉ U)).card = 1

private theorem finsupp_sum_apply {ι α β : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → (α →₀ β)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

private theorem mem_teeSub_of_dot_mul_dotted_mem (P : Pigments R) (π : Perm O) (p : O)
    (U : Finset (Quotient (Perm.SameCycle.setoid π)))
    (h : Quotient.mk (Perm.SameCycle.setoid π) p ∈ U) :
    P.dot p * P.dotted π U ∈ P.teeSub k π := by
  classical
  rw [P.dot_mul_dotted, ite_eq_left h]
  exact P.mem_teeSub.2 ⟨_, P.dotted_mem k π _, rfl⟩

private theorem dot_mul_mem_teeSub (P : Pigments R) (π : Perm O) (f : ColFun O R)
    (hf : f ∈ P.teeSub k π) (a : ColFun O R) (ha : a ∈ P.dotAlg k O) :
    f * a ∈ P.teeSub k π := by
  obtain ⟨g, hg, rfl⟩ := P.mem_teeSub.1 hf
  obtain ⟨b, hb, rfl⟩ := P.mem_homSub.1 hg
  exact P.mem_teeSub.2 ⟨P.lam π * (b * a), P.mem_homSub.2 ⟨_, mul_mem hb ha, rfl⟩, by ring⟩

open Classical in
private theorem dotted_mul_comul_sub_mem_teeSub (P : Pigments R) (π : Perm O) (p : O)
    (T U : Finset (Quotient (Perm.SameCycle.setoid π)))
    (hp : Quotient.mk (Perm.SameCycle.setoid π) p ∉ T)
    (hdisj : Disjoint U (insert (Quotient.mk (Perm.SameCycle.setoid π) p) T)) :
    P.dotted π U * (∏ C ∈ T, (P.dot C.out + P.dot p)) -
      ∑ C₀ ∈ insert (Quotient.mk (Perm.SameCycle.setoid π) p) T,
        P.dotted π (U ∪ (insert (Quotient.mk (Perm.SameCycle.setoid π) p) T).erase C₀) ∈
      P.teeSub k π := by
  let r : Quotient (Perm.SameCycle.setoid π) := Quotient.mk _ p
  induction T using Finset.induction_on with
  | empty =>
    simp
  | insert B T hBT ih =>
    have hBr : B ≠ r := fun h => hp (h ▸ Finset.mem_insert_self _ _)
    have hpT : r ∉ T := fun h => hp (Finset.mem_insert_of_mem h)
    have hdisjT : Disjoint U (insert r T) :=
      hdisj.mono_right (Finset.insert_subset_insert r (Finset.subset_insert B T))
    have hBU : B ∉ U :=
      Finset.disjoint_right.1 hdisj (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hrU : r ∉ U := Finset.disjoint_right.1 hdisj (Finset.mem_insert_self _ _)
    have hstep : (P.dotted π U * (∏ C ∈ T, (P.dot C.out + P.dot p)) -
        ∑ C₀ ∈ insert r T, P.dotted π (U ∪ (insert r T).erase C₀)) *
        (P.dot B.out + P.dot p) ∈ P.teeSub k π :=
      dot_mul_mem_teeSub P π _ (ih hpT hdisjT) _ (add_mem (P.dot_mem _) (P.dot_mem _))
    have hBprod : P.dotted π U * (∏ C ∈ insert B T, (P.dot C.out + P.dot p)) =
        P.dotted π U * (∏ C ∈ T, (P.dot C.out + P.dot p)) * (P.dot B.out + P.dot p) := by
      rw [Finset.prod_insert hBT]; ring
    have htermB (C₀ : Quotient (Perm.SameCycle.setoid π)) (hC₀ : C₀ ∈ insert r T) :
        P.dotted π (U ∪ (insert r T).erase C₀) * P.dot B.out =
          P.dotted π (U ∪ (insert r (insert B T)).erase C₀) := by
      have hBnot : B ∉ U ∪ (insert r T).erase C₀ := by
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, not_or]
        exact ⟨hBU, fun h => hBr (h.2.resolve_right hBT)⟩
      rw [mul_comm, P.dot_mul_dotted, Quotient.out_eq, ite_eq_right hBnot]
      congr 1; ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
      have hBC₀ : B ≠ C₀ := fun h => by
        subst h; exact (Finset.mem_insert.1 hC₀).elim hBr hBT
      have hxBC₀ : x = B → x ≠ C₀ := fun h => h ▸ hBC₀
      tauto
    have htermR_ne (C₀ : Quotient (Perm.SameCycle.setoid π)) (hne : C₀ ≠ r) :
        P.dotted π (U ∪ (insert r T).erase C₀) * P.dot p ∈ P.teeSub k π := by
      rw [mul_comm]
      exact mem_teeSub_of_dot_mul_dotted_mem P π p _
        (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_insert_self _ _⟩))
    have htermR_eq : P.dotted π (U ∪ (insert r T).erase r) * P.dot p =
        P.dotted π (U ∪ (insert r (insert B T)).erase B) := by
      have hrnot : r ∉ U ∪ (insert r T).erase r := by simp [hrU]
      rw [mul_comm, P.dot_mul_dotted, ite_eq_right hrnot]
      congr 1; ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (rfl | hx | ⟨_, rfl | hx⟩)
        · exact Or.inr ⟨hBr.symm, Or.inl rfl⟩
        · exact Or.inl hx
        · contradiction
        · exact Or.inr ⟨fun h => hBT (h ▸ hx), Or.inr (Or.inr hx)⟩
      · rintro (hx | ⟨hB, rfl | rfl | hx⟩)
        · exact Or.inr (Or.inl hx)
        · exact Or.inl rfl
        · exact (hB rfl).elim
        · exact Or.inr (Or.inr ⟨fun h => hpT (h ▸ hx), Or.inr hx⟩)
    have hsum_split :
        (∑ C₀ ∈ insert r T, P.dotted π (U ∪ (insert r T).erase C₀)) * (P.dot B.out + P.dot p) -
          ∑ C₀ ∈ insert r (insert B T), P.dotted π (U ∪ (insert r (insert B T)).erase C₀) ∈
        P.teeSub k π := by
      have hcomm : insert r (insert B T) = insert B (insert r T) := Finset.insert_comm r B T
      have hBnotin : B ∉ insert r T := by simp [hBr, hBT]
      rw [Finset.sum_mul, hcomm, Finset.sum_insert hBnotin]
      have h1 : (∑ C₀ ∈ insert r T, P.dotted π (U ∪ (insert r T).erase C₀) *
          (P.dot B.out + P.dot p)) =
          (∑ C₀ ∈ insert r T, P.dotted π (U ∪ (insert r T).erase C₀) * P.dot B.out) +
          (∑ C₀ ∈ insert r T, P.dotted π (U ∪ (insert r T).erase C₀) * P.dot p) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun C₀ _ => mul_add _ _ _
      have h2 : (∑ C₀ ∈ insert r T, P.dotted π (U ∪ (insert r T).erase C₀) * P.dot p) =
          P.dotted π (U ∪ (insert r T).erase r) * P.dot p +
            ∑ C₀ ∈ (insert r T).erase r, P.dotted π (U ∪ (insert r T).erase C₀) * P.dot p :=
        (Finset.add_sum_erase _ _ (Finset.mem_insert_self r T)).symm
      rw [h1, Finset.sum_congr rfl (fun C₀ hC₀ => htermB C₀ hC₀), h2, htermR_eq]
      have hcancel :
          ((∑ C₀ ∈ insert r T, P.dotted π (U ∪ (insert r (insert B T)).erase C₀)) +
            (P.dotted π (U ∪ (insert r (insert B T)).erase B) +
              ∑ C₀ ∈ (insert r T).erase r, P.dotted π (U ∪ (insert r T).erase C₀) * P.dot p)) -
            (P.dotted π (U ∪ (insert B (insert r T)).erase B) +
              ∑ C₀ ∈ insert r T, P.dotted π (U ∪ (insert B (insert r T)).erase C₀)) =
          ∑ C₀ ∈ (insert r T).erase r, P.dotted π (U ∪ (insert r T).erase C₀) * P.dot p := by
        rw [← hcomm]; abel
      rw [hcancel]
      exact Submodule.sum_mem _ fun C₀ hC₀ => htermR_ne C₀ (Finset.ne_of_mem_erase hC₀)
    have hadd := add_mem hstep hsum_split
    have heq : (P.dotted π U * (∏ C ∈ T, (P.dot C.out + P.dot p)) -
          ∑ C₀ ∈ insert r T, P.dotted π (U ∪ (insert r T).erase C₀)) * (P.dot B.out + P.dot p) +
        ((∑ C₀ ∈ insert r T, P.dotted π (U ∪ (insert r T).erase C₀)) * (P.dot B.out + P.dot p) -
          ∑ C₀ ∈ insert r (insert B T), P.dotted π (U ∪ (insert r (insert B T)).erase C₀)) =
        P.dotted π U * (∏ C ∈ insert B T, (P.dot C.out + P.dot p)) -
          ∑ C₀ ∈ insert r (insert B T), P.dotted π (U ∪ (insert r (insert B T)).erase C₀) := by
      rw [hBprod]; ring
    rwa [heq] at hadd

open Classical in
private theorem dot_mul_sum_erase_sub_mem_teeSub (P : Pigments R) (π : Perm O) (p : O)
    (A U : Finset (Quotient (Perm.SameCycle.setoid π)))
    (hpA : Quotient.mk (Perm.SameCycle.setoid π) p ∈ A) (hdisj : Disjoint U A) :
    (∑ C₀ ∈ A, P.dotted π (U ∪ A.erase C₀)) * P.dot p - P.dotted π (U ∪ A) ∈ P.teeSub k π := by
  let D : Quotient (Perm.SameCycle.setoid π) := Quotient.mk _ p
  rw [Finset.sum_mul, ← Finset.add_sum_erase _ _ hpA]
  have hDnot : D ∉ U ∪ A.erase D := by
    simp only [Finset.mem_union, Finset.mem_erase, not_or]
    exact ⟨Finset.disjoint_right.1 hdisj hpA, fun h => h.1 rfl⟩
  have hdiag : P.dotted π (U ∪ A.erase D) * P.dot p = P.dotted π (U ∪ A) := by
    rw [mul_comm, P.dot_mul_dotted, ite_eq_right hDnot]
    congr 1; ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
    constructor
    · rintro (rfl | h | ⟨_, h⟩)
      · exact Or.inr hpA
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inr (Or.inl h)
      · by_cases hx : x = D
        · exact Or.inl hx
        · exact Or.inr (Or.inr ⟨hx, h⟩)
  rw [hdiag, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun C₀ hC₀ => ?_
  rw [mul_comm]
  exact mem_teeSub_of_dot_mul_dotted_mem P π p _
    (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hC₀).symm, hpA⟩))

omit [Fintype O] in
private theorem two_mul_dot_pow_eq (P : Pigments R) (p : O) (g : ℕ) :
    (2 * P.dot p) ^ g = ((2 : k) ^ g) • (P.dot p ^ g) := by
  funext σ
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.ofNat_apply, Pi.smul_apply, Algebra.smul_def,
    map_pow, map_ofNat, mul_pow]

private theorem dot_pow_mul_homSub_mem_teeSub (P : Pigments R) (π : Perm O) (p : O)
    {g : ℕ} (hg : 2 ≤ g) {f : ColFun O R} (hf : f ∈ P.homSub k π) :
    f * P.dot p ^ g ∈ P.teeSub k π := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
  have hpow : P.dot p ^ (g' + 2) = P.tee * P.dot p ^ g' := by
    rw [pow_add, pow_two, P.dot_mul_dot, mul_comm]
  obtain ⟨a, ha, rfl⟩ := P.mem_homSub.1 hf
  refine P.mem_teeSub.2 ⟨P.lam π * (a * P.dot p ^ g'),
    P.mem_homSub.2 ⟨_, mul_mem ha (pow_mem (P.dot_mem p) g'), rfl⟩, ?_⟩
  rw [hpow]; ring

open Classical in
private def orbitFactor (P : Pigments R) (ρ τ : Perm O)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid ρ)))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid τ))) (K : PairOrbit ρ τ) : ColFun O R :=
  (2 * P.dot K.out) ^ orbitGenus ρ τ K *
    (∏ C ∈ (outCycles ρ τ K).erase (rootCycle ρ τ K), (P.dot C.out + P.dot K.out)) *
    (∏ C ∈ leftCyclesIn ρ τ S₁ K, P.dot C.out) *
    (∏ D ∈ rightCyclesIn ρ τ S₂ K, P.dot D.out)

open Classical in
private def orbitLocalValid (ρ τ : Perm O)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid ρ)))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid τ))) (K : PairOrbit ρ τ) :
    Finset (Finset (Quotient (Perm.SameCycle.setoid (τ * ρ)))) :=
  if orbitDotCount ρ τ S₁ S₂ K = 0 then
    (outCycles ρ τ K).image fun C₀ => (outCycles ρ τ K).erase C₀
  else if orbitDotCount ρ τ S₁ S₂ K = 1 then {outCycles ρ τ K}
  else ∅

open Classical in
private theorem orbitFactor_kill_of_ge_two (P : Pigments R) (ρ τ : Perm O)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid ρ)))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid τ))) (K : PairOrbit ρ τ)
    (U : Finset (Quotient (Perm.SameCycle.setoid (τ * ρ))))
    (hdisj : Disjoint U (outCycles ρ τ K))
    (hge2 : 2 ≤ orbitDotCount ρ τ S₁ S₂ K) :
    (∑ C₀ ∈ outCycles ρ τ K, P.dotted (τ * ρ) (U ∪ (outCycles ρ τ K).erase C₀)) *
      ((2 * P.dot K.out) ^ orbitGenus ρ τ K *
        (∏ C ∈ leftCyclesIn ρ τ S₁ K, P.dot C.out) *
        (∏ D ∈ rightCyclesIn ρ τ S₂ K, P.dot D.out)) ∈
      P.teeSub k (τ * ρ) := by
  let A := outCycles ρ τ K
  let s1 := leftCyclesIn ρ τ S₁ K
  let s2 := rightCyclesIn ρ τ S₂ K
  let g := orbitGenus ρ τ K
  change (∑ C₀ ∈ A, P.dotted (τ * ρ) (U ∪ A.erase C₀)) *
    ((2 * P.dot K.out) ^ g * (∏ C ∈ s1, P.dot C.out) * (∏ D ∈ s2, P.dot D.out)) ∈
    P.teeSub k (τ * ρ)
  have hge : 2 ≤ s1.card + s2.card + g := hge2
  have hrA : Quotient.mk (Perm.SameCycle.setoid (τ * ρ)) K.out ∈ A :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, cycleOrbit_rootCycle ρ τ K⟩
  have hs1_mem (C : Quotient (Perm.SameCycle.setoid ρ)) (hC : C ∈ s1) :
      Quotient.mk (Perm.SameCycle.setoid (τ * ρ)) C.out ∈ A :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (pairOrbit_out_cycle ρ τ (left_mem_closure ρ τ) C).trans (Finset.mem_filter.1 hC).2⟩
  have hs2_mem (D : Quotient (Perm.SameCycle.setoid τ)) (hD : D ∈ s2) :
      Quotient.mk (Perm.SameCycle.setoid (τ * ρ)) D.out ∈ A :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (pairOrbit_out_cycle ρ τ (right_mem_closure ρ τ) D).trans (Finset.mem_filter.1 hD).2⟩
  have hkill_two (p q : O) (hp : Quotient.mk (Perm.SameCycle.setoid (τ * ρ)) p ∈ A)
      (hq : Quotient.mk (Perm.SameCycle.setoid (τ * ρ)) q ∈ A) :
      (∑ C₀ ∈ A, P.dotted (τ * ρ) (U ∪ A.erase C₀)) * (P.dot p * P.dot q) ∈
        P.teeSub k (τ * ρ) := by
    have h1 := dot_mul_mem_teeSub (k := k) P (τ * ρ) _
      (dot_mul_sum_erase_sub_mem_teeSub (k := k) P (τ * ρ) p A U hp hdisj) (P.dot q) (P.dot_mem q)
    have h2 : P.dotted (τ * ρ) (U ∪ A) * P.dot q ∈ P.teeSub k (τ * ρ) := by
      rw [mul_comm]
      exact mem_teeSub_of_dot_mul_dotted_mem P (τ * ρ) q (U ∪ A) (Finset.mem_union_right _ hq)
    have hadd := add_mem h1 h2
    convert hadd using 1; ring
  have hbase_hom : (∑ C₀ ∈ A, P.dotted (τ * ρ) (U ∪ A.erase C₀)) ∈ P.homSub k (τ * ρ) :=
    Submodule.sum_mem _ fun _ _ => P.dotted_mem k (τ * ρ) _
  by_cases hg2 : 2 ≤ g
  · rw [two_mul_dot_pow_eq (k := k) P K.out g, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
    refine Submodule.smul_mem _ _ ?_
    have h1 := dot_pow_mul_homSub_mem_teeSub P (τ * ρ) K.out hg2 hbase_hom
    have h2 := dot_mul_mem_teeSub P (τ * ρ) _ h1
      ((∏ C ∈ s1, P.dot C.out) * ∏ D ∈ s2, P.dot D.out)
      (mul_mem (prod_mem fun _ _ => P.dot_mem _) (prod_mem fun _ _ => P.dot_mem _))
    convert h2 using 1; ring
  · by_cases hg1 : g = 1
    · rw [hg1, pow_one, show (2 * P.dot K.out : ColFun O R) = (2 : k) • P.dot K.out by
        simpa only [pow_one] using two_mul_dot_pow_eq (k := k) P K.out 1,
        smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
      refine Submodule.smul_mem _ _ ?_
      by_cases hs1pos : 0 < s1.card
      · obtain ⟨C, hC⟩ := Finset.card_pos.1 hs1pos
        have h1 := dot_mul_mem_teeSub P (τ * ρ) _ (hkill_two K.out C.out hrA (hs1_mem C hC))
          ((∏ C' ∈ s1.erase C, P.dot C'.out) * ∏ D ∈ s2, P.dot D.out)
          (mul_mem (prod_mem fun _ _ => P.dot_mem _) (prod_mem fun _ _ => P.dot_mem _))
        convert h1 using 1; rw [← Finset.mul_prod_erase s1 _ hC]; ring
      · obtain ⟨D, hD⟩ := Finset.card_pos.1 (by omega : 0 < s2.card)
        have h1 := dot_mul_mem_teeSub P (τ * ρ) _ (hkill_two K.out D.out hrA (hs2_mem D hD))
          ((∏ C ∈ s1, P.dot C.out) * ∏ D' ∈ s2.erase D, P.dot D'.out)
          (mul_mem (prod_mem fun _ _ => P.dot_mem _) (prod_mem fun _ _ => P.dot_mem _))
        convert h1 using 1; rw [← Finset.mul_prod_erase s2 _ hD]; ring
    · have hg0 : g = 0 := by omega
      rw [hg0, pow_zero, one_mul]
      by_cases hs12 : 2 ≤ s1.card
      · obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < s1.card)
        have hC₂' : C₂ ∈ s1.erase C₁ := Finset.mem_erase.2 ⟨hne.symm, hC₂⟩
        have h1 := dot_mul_mem_teeSub P (τ * ρ) _
          (hkill_two C₁.out C₂.out (hs1_mem C₁ hC₁) (hs1_mem C₂ hC₂))
          ((∏ C' ∈ (s1.erase C₁).erase C₂, P.dot C'.out) * ∏ D ∈ s2, P.dot D.out)
          (mul_mem (prod_mem fun _ _ => P.dot_mem _) (prod_mem fun _ _ => P.dot_mem _))
        convert h1 using 1
        rw [← Finset.mul_prod_erase s1 _ hC₁, ← Finset.mul_prod_erase _ _ hC₂']; ring
      · by_cases hs22 : 2 ≤ s2.card
        · obtain ⟨D₁, hD₁, D₂, hD₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < s2.card)
          have hD₂' : D₂ ∈ s2.erase D₁ := Finset.mem_erase.2 ⟨hne.symm, hD₂⟩
          have h1 := dot_mul_mem_teeSub P (τ * ρ) _
            (hkill_two D₁.out D₂.out (hs2_mem D₁ hD₁) (hs2_mem D₂ hD₂))
            ((∏ C ∈ s1, P.dot C.out) * ∏ D' ∈ (s2.erase D₁).erase D₂, P.dot D'.out)
            (mul_mem (prod_mem fun _ _ => P.dot_mem _) (prod_mem fun _ _ => P.dot_mem _))
          convert h1 using 1
          rw [← Finset.mul_prod_erase s2 _ hD₁, ← Finset.mul_prod_erase _ _ hD₂']; ring
        · obtain ⟨C, hC⟩ := Finset.card_pos.1 (by omega : 0 < s1.card)
          obtain ⟨D, hD⟩ := Finset.card_pos.1 (by omega : 0 < s2.card)
          have h1 := dot_mul_mem_teeSub P (τ * ρ) _
            (hkill_two C.out D.out (hs1_mem C hC) (hs2_mem D hD))
            ((∏ C' ∈ s1.erase C, P.dot C'.out) * ∏ D' ∈ s2.erase D, P.dot D'.out)
            (mul_mem (prod_mem fun _ _ => P.dot_mem _) (prod_mem fun _ _ => P.dot_mem _))
          convert h1 using 1
          rw [← Finset.mul_prod_erase s1 _ hC, ← Finset.mul_prod_erase s2 _ hD]; ring

open Classical in
private theorem dotted_mul_orbitFactor_sub_mem_teeSub (P : Pigments R) (ρ τ : Perm O)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid ρ)))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid τ))) (K : PairOrbit ρ τ)
    (U : Finset (Quotient (Perm.SameCycle.setoid (τ * ρ))))
    (hdisj : Disjoint U (outCycles ρ τ K)) :
    P.dotted (τ * ρ) U * orbitFactor P ρ τ S₁ S₂ K -
      ((2 : k) ^ orbitGenus ρ τ K) •
        ∑ V ∈ orbitLocalValid ρ τ S₁ S₂ K, P.dotted (τ * ρ) (U ∪ V) ∈
      P.teeSub k (τ * ρ) := by
  let A := outCycles ρ τ K
  let r := rootCycle ρ τ K
  let s1 := leftCyclesIn ρ τ S₁ K
  let s2 := rightCyclesIn ρ τ S₂ K
  let g := orbitGenus ρ τ K
  have hr_eq : r = Quotient.mk (Perm.SameCycle.setoid (τ * ρ)) K.out := rfl
  have hrA : r ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, cycleOrbit_rootCycle ρ τ K⟩
  have hA_eq : insert r (A.erase r) = A := Finset.insert_erase hrA
  have hcomul : P.dotted (τ * ρ) U * (∏ C ∈ A.erase r, (P.dot C.out + P.dot K.out)) -
      ∑ C₀ ∈ A, P.dotted (τ * ρ) (U ∪ A.erase C₀) ∈ P.teeSub k (τ * ρ) := by
    have hA_eq' : insert (Quotient.mk (Perm.SameCycle.setoid (τ * ρ)) K.out) (A.erase r) = A := by
      rw [← hr_eq]; exact hA_eq
    have h := dotted_mul_comul_sub_mem_teeSub (k := k) P (τ * ρ) K.out (A.erase r) U
      (by rw [← hr_eq]; exact Finset.notMem_erase r A) (by rwa [hA_eq'])
    simpa only [hA_eq'] using h
  have hstep0 : P.dotted (τ * ρ) U * orbitFactor P ρ τ S₁ S₂ K -
      (∑ C₀ ∈ A, P.dotted (τ * ρ) (U ∪ A.erase C₀)) *
        ((2 * P.dot K.out) ^ g * (∏ C ∈ s1, P.dot C.out) * (∏ D ∈ s2, P.dot D.out)) ∈
      P.teeSub k (τ * ρ) := by
    have h := dot_mul_mem_teeSub (k := k) P (τ * ρ) _ hcomul
      ((2 * P.dot K.out) ^ g * (∏ C ∈ s1, P.dot C.out) * (∏ D ∈ s2, P.dot D.out))
      (mul_mem (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (P.dot_mem _)) g)
        (prod_mem fun _ _ => P.dot_mem _)) (prod_mem fun _ _ => P.dot_mem _))
    convert h using 1; unfold orbitFactor; ring
  have hsum_img : ∑ V ∈ A.image (fun C₀ => A.erase C₀), P.dotted (τ * ρ) (U ∪ V) =
      ∑ C₀ ∈ A, P.dotted (τ * ρ) (U ∪ A.erase C₀) := by
    refine Finset.sum_image fun C₁ h₁ C₂ h₂ heq => ?_
    by_contra hne
    have h1 : C₁ ∈ A.erase C₂ := Finset.mem_erase.2 ⟨hne, h₁⟩
    rw [← heq] at h1
    exact (Finset.notMem_erase C₁ A) h1
  by_cases hd0 : orbitDotCount ρ τ S₁ S₂ K = 0
  · have hc0 : s1.card + s2.card + g = 0 := hd0
    have hs1e : s1 = ∅ := Finset.card_eq_zero.1 (by omega)
    have hs2e : s2 = ∅ := Finset.card_eq_zero.1 (by omega)
    have hge : g = 0 := by omega
    have hloc : orbitLocalValid ρ τ S₁ S₂ K = A.image fun C₀ => A.erase C₀ := by
      unfold orbitLocalValid; rw [ite_eq_left hd0]
    change P.dotted (τ * ρ) U * orbitFactor P ρ τ S₁ S₂ K -
      ((2 : k) ^ g) • ∑ V ∈ orbitLocalValid ρ τ S₁ S₂ K, P.dotted (τ * ρ) (U ∪ V) ∈
      P.teeSub k (τ * ρ)
    simpa only [hloc, hge, pow_zero, one_smul, hs1e, hs2e, Finset.prod_empty, mul_one,
      hsum_img] using hstep0
  · by_cases hd1 : orbitDotCount ρ τ S₁ S₂ K = 1
    · have hloc : orbitLocalValid ρ τ S₁ S₂ K = {A} := by
        unfold orbitLocalValid; rw [ite_eq_right hd0, ite_eq_left hd1]
      change P.dotted (τ * ρ) U * orbitFactor P ρ τ S₁ S₂ K -
        ((2 : k) ^ g) • ∑ V ∈ orbitLocalValid ρ τ S₁ S₂ K, P.dotted (τ * ρ) (U ∪ V) ∈
        P.teeSub k (τ * ρ)
      rw [hloc, Finset.sum_singleton]
      have hmid : (∑ C₀ ∈ A, P.dotted (τ * ρ) (U ∪ A.erase C₀)) *
          ((2 * P.dot K.out) ^ g * (∏ C ∈ s1, P.dot C.out) * (∏ D ∈ s2, P.dot D.out)) -
          ((2 : k) ^ g) • P.dotted (τ * ρ) (U ∪ A) ∈ P.teeSub k (τ * ρ) := by
        have hcount : s1.card + s2.card + g = 1 := hd1
        by_cases hg1 : g = 1
        · have hs1e : s1 = ∅ := Finset.card_eq_zero.1 (by omega)
          have hs2e : s2 = ∅ := Finset.card_eq_zero.1 (by omega)
          rw [hg1, hs1e, hs2e, pow_one, pow_one, Finset.prod_empty, Finset.prod_empty,
            mul_one, mul_one, show (2 * P.dot K.out : ColFun O R) = (2 : k) • P.dot K.out by
              simpa only [pow_one] using two_mul_dot_pow_eq (k := k) P K.out 1,
            mul_smul_comm, ← smul_sub]
          exact Submodule.smul_mem _ (2 : k)
            (dot_mul_sum_erase_sub_mem_teeSub P (τ * ρ) K.out A U hrA hdisj)
        · have hg0 : g = 0 := by omega
          rw [hg0, pow_zero, pow_zero, one_mul, one_smul]
          by_cases hs11 : s1.card = 1
          · obtain ⟨C, hC⟩ := Finset.card_eq_one.1 hs11
            have hs2e : s2 = ∅ := Finset.card_eq_zero.1 (by omega)
            have hCs1 : C ∈ s1 := hC ▸ Finset.mem_singleton_self C
            rw [hC, hs2e, Finset.prod_singleton, Finset.prod_empty, mul_one]
            exact dot_mul_sum_erase_sub_mem_teeSub P (τ * ρ) C.out A U
              (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                (pairOrbit_out_cycle ρ τ (left_mem_closure ρ τ) C).trans
                  (Finset.mem_filter.1 hCs1).2⟩) hdisj
          · have hs1e : s1 = ∅ := Finset.card_eq_zero.1 (by omega)
            obtain ⟨D, hD⟩ := Finset.card_eq_one.1 (by omega : s2.card = 1)
            have hDs2 : D ∈ s2 := hD ▸ Finset.mem_singleton_self D
            rw [hs1e, hD, Finset.prod_empty, Finset.prod_singleton, one_mul]
            exact dot_mul_sum_erase_sub_mem_teeSub P (τ * ρ) D.out A U
              (Finset.mem_filter.2 ⟨Finset.mem_univ _,
                (pairOrbit_out_cycle ρ τ (right_mem_closure ρ τ) D).trans
                  (Finset.mem_filter.1 hDs2).2⟩) hdisj
      simpa only [sub_add_sub_cancel] using add_mem hstep0 hmid
    · have hloc : orbitLocalValid ρ τ S₁ S₂ K = ∅ := by
        unfold orbitLocalValid; rw [ite_eq_right hd0, ite_eq_right hd1]
      rw [hloc, Finset.sum_empty, smul_zero, sub_zero]
      have hmid : (∑ C₀ ∈ A, P.dotted (τ * ρ) (U ∪ A.erase C₀)) *
          ((2 * P.dot K.out) ^ g * (∏ C ∈ s1, P.dot C.out) * (∏ D ∈ s2, P.dot D.out)) ∈
          P.teeSub k (τ * ρ) :=
        orbitFactor_kill_of_ge_two (k := k) P ρ τ S₁ S₂ K U hdisj (by omega)
      simpa only [sub_add_cancel] using add_mem hstep0 hmid

open Classical in
private theorem mem_orbitLocalValid_iff (ρ τ : Perm O)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid ρ)))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid τ))) (K : PairOrbit ρ τ)
    (V : Finset (Quotient (Perm.SameCycle.setoid (τ * ρ)))) :
    V ∈ orbitLocalValid ρ τ S₁ S₂ K ↔
      V ⊆ outCycles ρ τ K ∧
        orbitDotCount ρ τ S₁ S₂ K + ((outCycles ρ τ K).filter (· ∉ V)).card = 1 := by
  let A := outCycles ρ τ K
  change V ∈ (if orbitDotCount ρ τ S₁ S₂ K = 0 then A.image fun C₀ => A.erase C₀
      else if orbitDotCount ρ τ S₁ S₂ K = 1 then {A} else ∅) ↔
    V ⊆ A ∧ orbitDotCount ρ τ S₁ S₂ K + (A.filter (· ∉ V)).card = 1
  split_ifs with h0 h1
  · simp only [Finset.mem_image, h0, zero_add]
    constructor
    · rintro ⟨C₀, hC₀, rfl⟩
      refine ⟨Finset.erase_subset C₀ A, ?_⟩
      have hf : A.filter (· ∉ A.erase C₀) = {C₀} := by
        ext C; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
        by_cases h : C = C₀ <;> simp [h, hC₀]
      rw [hf, Finset.card_singleton]
    · rintro ⟨hsub, hcard⟩
      obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.1 hcard
      have hC₀A : C₀ ∈ A := (Finset.mem_filter.1 (hC₀ ▸ Finset.mem_singleton_self C₀)).1
      refine ⟨C₀, hC₀A, ?_⟩
      ext C; simp only [Finset.mem_erase]
      constructor
      · rintro ⟨hne, hCA⟩
        by_contra hnot
        have hm : C ∈ A.filter (· ∉ V) := Finset.mem_filter.2 ⟨hCA, hnot⟩
        rw [hC₀, Finset.mem_singleton] at hm
        exact hne hm
      · intro hC
        refine ⟨fun h => ?_, hsub hC⟩
        subst h
        exact (Finset.mem_filter.1
          (hC₀ ▸ Finset.mem_singleton_self C : C ∈ A.filter (· ∉ V))).2 hC
  · simp only [Finset.mem_singleton, h1]
    constructor
    · rintro rfl
      refine ⟨Finset.Subset.refl _, ?_⟩
      have hf : A.filter (· ∉ A) = ∅ := by ext C; simp
      rw [hf, Finset.card_empty]
    · rintro ⟨hsub, hcard⟩
      have hf : A.filter (· ∉ V) = ∅ := Finset.card_eq_zero.1 (by omega)
      apply Finset.Subset.antisymm hsub
      intro C hCA
      by_contra hnot
      exact (Finset.notMem_empty C) (hf ▸ Finset.mem_filter.2 ⟨hCA, hnot⟩)
  · simp only [Finset.notMem_empty, false_iff, not_and]
    intro _; omega

open Classical in
private theorem sum_validOrbitSets_insert (P : Pigments R) (ρ τ : Perm O)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid ρ)))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid τ)))
    (K : PairOrbit ρ τ) (Ks : Finset (PairOrbit ρ τ)) (hK : K ∉ Ks) :
    ∑ U ∈ validOrbitSets ρ τ S₁ S₂ Ks, ∑ V ∈ orbitLocalValid ρ τ S₁ S₂ K,
        P.dotted (τ * ρ) (U ∪ V) =
      ∑ W ∈ validOrbitSets ρ τ S₁ S₂ (insert K Ks), P.dotted (τ * ρ) W := by
  rw [← Finset.sum_product']
  let A := outCycles ρ τ K
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨U, V⟩ hp
    obtain ⟨hU, hV⟩ := Finset.mem_product.1 hp
    obtain ⟨hUorb, hUcnt⟩ := (Finset.mem_filter.1 hU).2
    obtain ⟨hVsub, hVcnt⟩ := (mem_orbitLocalValid_iff ρ τ S₁ S₂ K V).1 hV
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun C hC => ?_, fun K' hK' => ?_⟩
    · rcases Finset.mem_union.1 hC with h | h
      · exact Finset.mem_insert_of_mem (hUorb C h)
      · exact Finset.mem_insert.2 (Or.inl (Finset.mem_filter.1 (hVsub h)).2)
    · rcases Finset.mem_insert.1 hK' with hEq | hK'
      · rw [hEq]
        have heq : A.filter (· ∉ U ∪ V) = A.filter (· ∉ V) := by
          ext C; simp only [Finset.mem_filter, Finset.mem_union, not_or]
          exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun hCU => hK ((Finset.mem_filter.1 h.1).2 ▸
            hUorb C hCU), h.2⟩⟩
        change orbitDotCount ρ τ S₁ S₂ K + (A.filter (· ∉ U ∪ V)).card = 1
        rw [heq]; exact hVcnt
      · have heq : (outCycles ρ τ K').filter (· ∉ U ∪ V) = (outCycles ρ τ K').filter (· ∉ U) := by
          ext C; simp only [Finset.mem_filter, Finset.mem_union, not_or]
          exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun hCV =>
            hK ((Finset.mem_filter.1 (hVsub hCV)).2.symm.trans (Finset.mem_filter.1 h.1).2 ▸ hK')⟩⟩
        rw [heq]; exact hUcnt K' hK'
  · rintro ⟨U₁, V₁⟩ hp₁ ⟨U₂, V₂⟩ hp₂ heq
    obtain ⟨hU₁, hV₁⟩ := Finset.mem_product.1 hp₁
    obtain ⟨hU₂, hV₂⟩ := Finset.mem_product.1 hp₂
    have hU₁orb := (Finset.mem_filter.1 hU₁).2.1
    have hU₂orb := (Finset.mem_filter.1 hU₂).2.1
    have hV₁sub := ((mem_orbitLocalValid_iff ρ τ S₁ S₂ K V₁).1 hV₁).1
    have hV₂sub := ((mem_orbitLocalValid_iff ρ τ S₁ S₂ K V₂).1 hV₂).1
    apply Prod.ext
    · ext C; constructor <;> intro hC
      · rcases Finset.mem_union.1 (heq ▸ Finset.mem_union_left _ hC) with h | h
        · exact h
        · exact (hK ((Finset.mem_filter.1 (hV₂sub h)).2 ▸ hU₁orb C hC)).elim
      · rcases Finset.mem_union.1 (heq.symm ▸ Finset.mem_union_left _ hC) with h | h
        · exact h
        · exact (hK ((Finset.mem_filter.1 (hV₁sub h)).2 ▸ hU₂orb C hC)).elim
    · ext C; constructor <;> intro hC
      · rcases Finset.mem_union.1 (heq ▸ Finset.mem_union_right _ hC) with h | h
        · exact (hK ((Finset.mem_filter.1 (hV₁sub hC)).2 ▸ hU₂orb C h)).elim
        · exact h
      · rcases Finset.mem_union.1 (heq.symm ▸ Finset.mem_union_right _ hC) with h | h
        · exact (hK ((Finset.mem_filter.1 (hV₂sub hC)).2 ▸ hU₁orb C h)).elim
        · exact h
  · intro W hW
    obtain ⟨hWorb, hWcnt⟩ := (Finset.mem_filter.1 hW).2
    let U := W.filter fun C => cycleOrbit ρ τ (mul_mem_closure ρ τ) C ≠ K
    let V := W.filter fun C => cycleOrbit ρ τ (mul_mem_closure ρ τ) C = K
    refine ⟨(U, V), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun C hC => ?_, fun K' hK' => ?_⟩
      · obtain ⟨hCW, hne⟩ := Finset.mem_filter.1 hC
        exact (Finset.mem_insert.1 (hWorb C hCW)).resolve_left hne
      · have heq : (outCycles ρ τ K').filter (· ∉ U) = (outCycles ρ τ K').filter (· ∉ W) := by
          ext C; simp only [Finset.mem_filter, U, not_and, not_not]
          refine ⟨fun h => ⟨h.1, fun hCW => ?_⟩, fun h => ⟨h.1, fun hCW => (h.2 hCW).elim⟩⟩
          exact hK ((h.2 hCW).symm.trans (Finset.mem_filter.1 h.1).2 ▸ hK')
        rw [heq]; exact hWcnt K' (Finset.mem_insert_of_mem hK')
    · rw [mem_orbitLocalValid_iff]
      refine ⟨fun C hC => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hC).2⟩, ?_⟩
      have heq : A.filter (· ∉ V) = A.filter (· ∉ W) := by
        ext C; simp only [Finset.mem_filter, V, A, outCycles, Finset.mem_univ, true_and]; tauto
      rw [heq]; exact hWcnt K (Finset.mem_insert_self K Ks)
    · ext C; simp only [Finset.mem_union, Finset.mem_filter, U, V]; tauto

open Classical in
private theorem lam_mul_prod_orbitFactor_sub_mem_teeSub (P : Pigments R) (ρ τ : Perm O)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid ρ)))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid τ))) (Ks : Finset (PairOrbit ρ τ)) :
    P.lam (τ * ρ) * (∏ K ∈ Ks, orbitFactor P ρ τ S₁ S₂ K) -
      (∏ K ∈ Ks, (2 : k) ^ orbitGenus ρ τ K) •
        ∑ U ∈ validOrbitSets ρ τ S₁ S₂ Ks, P.dotted (τ * ρ) U ∈
      P.teeSub k (τ * ρ) := by
  induction Ks using Finset.induction_on with
  | empty =>
    have hval : validOrbitSets ρ τ S₁ S₂ ∅ = {∅} := by
      ext U
      simp only [validOrbitSets, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, imp_false, Finset.mem_singleton]
      exact ⟨fun h => Finset.eq_empty_iff_forall_notMem.2 h.1, fun h => by subst h; simp⟩
    rw [Finset.prod_empty, Finset.prod_empty, one_smul, hval, Finset.sum_singleton,
      Pigments.dotted, Finset.prod_empty, sub_self]
    exact zero_mem _
  | insert K Ks hK ih =>
    have hof_mem : orbitFactor P ρ τ S₁ S₂ K ∈ P.dotAlg k O :=
      mul_mem (mul_mem (mul_mem (pow_mem (mul_mem (ofNat_mem _ 2) (P.dot_mem _)) _)
        (prod_mem fun _ _ => add_mem (P.dot_mem _) (P.dot_mem _)))
        (prod_mem fun _ _ => P.dot_mem _)) (prod_mem fun _ _ => P.dot_mem _)
    have h1 := dot_mul_mem_teeSub P (τ * ρ) _ ih _ hof_mem
    have h2 : ∑ U ∈ validOrbitSets ρ τ S₁ S₂ Ks,
        (P.dotted (τ * ρ) U * orbitFactor P ρ τ S₁ S₂ K -
          ((2 : k) ^ orbitGenus ρ τ K) •
            ∑ V ∈ orbitLocalValid ρ τ S₁ S₂ K, P.dotted (τ * ρ) (U ∪ V)) ∈
        P.teeSub k (τ * ρ) := by
      refine Submodule.sum_mem _ fun U hU =>
        dotted_mul_orbitFactor_sub_mem_teeSub P ρ τ S₁ S₂ K U ?_
      rw [Finset.disjoint_left]
      intro C hCU hCA
      exact hK ((Finset.mem_filter.1 hCA).2 ▸ (Finset.mem_filter.1 hU).2.1 C hCU)
    have hadd := add_mem h1 (Submodule.smul_mem _ (∏ K' ∈ Ks, (2 : k) ^ orbitGenus ρ τ K') h2)
    have heq :
        (P.lam (τ * ρ) * (∏ K' ∈ Ks, orbitFactor P ρ τ S₁ S₂ K') -
            (∏ K' ∈ Ks, (2 : k) ^ orbitGenus ρ τ K') •
              ∑ U ∈ validOrbitSets ρ τ S₁ S₂ Ks, P.dotted (τ * ρ) U) *
          orbitFactor P ρ τ S₁ S₂ K +
        (∏ K' ∈ Ks, (2 : k) ^ orbitGenus ρ τ K') •
          ∑ U ∈ validOrbitSets ρ τ S₁ S₂ Ks,
            (P.dotted (τ * ρ) U * orbitFactor P ρ τ S₁ S₂ K -
              ((2 : k) ^ orbitGenus ρ τ K) •
                ∑ V ∈ orbitLocalValid ρ τ S₁ S₂ K, P.dotted (τ * ρ) (U ∪ V)) =
        P.lam (τ * ρ) * (∏ K' ∈ insert K Ks, orbitFactor P ρ τ S₁ S₂ K') -
          (∏ K' ∈ insert K Ks, (2 : k) ^ orbitGenus ρ τ K') •
            ∑ W ∈ validOrbitSets ρ τ S₁ S₂ (insert K Ks), P.dotted (τ * ρ) W := by
      rw [Finset.prod_insert hK, Finset.prod_insert hK, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.smul_sum, sum_validOrbitSets_insert P ρ τ S₁ S₂ K Ks hK,
        smul_sub, smul_smul, mul_comm ((2 : k) ^ orbitGenus ρ τ K), sub_mul, smul_mul_assoc,
        mul_comm (orbitFactor P ρ τ S₁ S₂ K), mul_assoc]
      abel
    rwa [heq] at hadd

open Classical in
private theorem dotted_mul_dotted_mul_theta_sub_mem_teeSub (P : Pigments R) (ρ τ : Perm O)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid ρ)))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid τ))) :
    P.dotted ρ S₁ * P.dotted τ S₂ * P.theta -
      (∏ K : PairOrbit ρ τ, (2 : k) ^ orbitGenus ρ τ K) •
        ∑ U ∈ validOrbitSets ρ τ S₁ S₂ Finset.univ, P.dotted (τ * ρ) U ∈
      P.teeSub k (τ * ρ) := by
  have hprod : P.dotted ρ S₁ * P.dotted τ S₂ * P.theta =
      P.lam (τ * ρ) * ∏ K : PairOrbit ρ τ, orbitFactor P ρ τ S₁ S₂ K := by
    have h1 : P.dotted ρ S₁ * P.dotted τ S₂ * P.theta =
        P.lam (τ * ρ) * weight P ρ τ * (∏ C ∈ S₁, P.dot C.out) * (∏ D ∈ S₂, P.dot D.out) := by
      unfold Pigments.dotted
      have h := lam_mul_lam_mul_theta P ρ τ
      calc
        P.lam ρ * (∏ C ∈ S₁, P.dot C.out) * (P.lam τ * ∏ D ∈ S₂, P.dot D.out) * P.theta =
            (P.lam ρ * P.lam τ * P.theta) * (∏ C ∈ S₁, P.dot C.out) *
              (∏ D ∈ S₂, P.dot D.out) := by ring
        _ = P.lam (τ * ρ) * weight P ρ τ * (∏ C ∈ S₁, P.dot C.out) *
              (∏ D ∈ S₂, P.dot D.out) := by rw [h]
    have hcomul :
        (∏ C : Quotient (Perm.SameCycle.setoid (τ * ρ)),
          if C = rootCycle ρ τ (cycleOrbit ρ τ (mul_mem_closure ρ τ) C) then (1 : ColFun O R)
          else P.dot C.out + P.dot (cycleOrbit ρ τ (mul_mem_closure ρ τ) C).out) =
        ∏ K : PairOrbit ρ τ,
          ∏ C ∈ (outCycles ρ τ K).erase (rootCycle ρ τ K), (P.dot C.out + P.dot K.out) := by
      rw [← Finset.prod_fiberwise Finset.univ (cycleOrbit ρ τ (mul_mem_closure ρ τ))]
      refine Finset.prod_congr rfl fun K _ => ?_
      have hr : rootCycle ρ τ K ∈ outCycles ρ τ K :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, cycleOrbit_rootCycle ρ τ K⟩
      change (∏ C ∈ outCycles ρ τ K, _) = _
      rw [← Finset.mul_prod_erase _ _ hr, cycleOrbit_rootCycle, ite_eq_left rfl, one_mul]
      refine Finset.prod_congr rfl fun C hC => ?_
      rw [(Finset.mem_filter.1 (Finset.mem_of_mem_erase hC)).2,
        ite_eq_right (Finset.ne_of_mem_erase hC)]
    have hs1 : ∏ C ∈ S₁, P.dot C.out =
        ∏ K : PairOrbit ρ τ, ∏ C ∈ leftCyclesIn ρ τ S₁ K, P.dot C.out :=
      (Finset.prod_fiberwise S₁ (cycleOrbit ρ τ (left_mem_closure ρ τ)) _).symm
    have hs2 : ∏ D ∈ S₂, P.dot D.out =
        ∏ K : PairOrbit ρ τ, ∏ D ∈ rightCyclesIn ρ τ S₂ K, P.dot D.out :=
      (Finset.prod_fiberwise S₂ (cycleOrbit ρ τ (right_mem_closure ρ τ)) _).symm
    rw [h1, weight, hcomul, hs1, hs2]
    simp only [orbitFactor, Finset.prod_mul_distrib]
    ring
  rw [hprod]
  exact lam_mul_prod_orbitFactor_sub_mem_teeSub P ρ τ S₁ S₂ Finset.univ

namespace Arc₀

open Classical in
/-- Transport `validOrbitSets` along `τ * ρ = c.perm⁻¹ * a.perm`. -/
def validCompSets (a b c : Arc P k O)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid (c.perm⁻¹ * b.perm)))) :
    Finset (Finset (Quotient (Perm.SameCycle.setoid (c.perm⁻¹ * a.perm)))) :=
  let h : (c.perm⁻¹ * b.perm) * (b.perm⁻¹ * a.perm) = c.perm⁻¹ * a.perm := by
    rw [mul_assoc, mul_inv_cancel_left]
  (validOrbitSets (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm) S₁ S₂ Finset.univ).map
    (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p)) h)).finsetCongr.toEmbedding

private theorem dotted_cast {π₁ π₂ : Perm O} (h : π₁ = π₂)
    (U : Finset (Quotient (Perm.SameCycle.setoid π₁))) :
    P.dotted π₂ ((Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p)) h)).finsetCongr
      U) = P.dotted π₁ U := by
  subst h; simp

private theorem arc_sum_val {ι : Type*} (s : Finset ι) {a c : Arc P k O} (f : ι → (a ⟶ c)) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl

open Classical in
/-- **Closed-form multiplication in `Arc₀`**: the product of two dotted basis morphisms expands
explicitly over `validCompSets` with scalar `∏ K, 2 ^ orbitGenus K`. -/
theorem dotted₀_comp_eq (hT : Transcendental k P.teeVal) (a b c : Arc P k O)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid (c.perm⁻¹ * b.perm)))) :
    dotted₀ hT a b S₁ ≫ dotted₀ hT b c S₂ =
      (∏ K : PairOrbit (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm),
        (2 : k) ^ orbitGenus (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm) K) •
        ∑ U ∈ validCompSets a b c S₁ S₂, dotted₀ hT a c U := by
  let ρ := b.perm⁻¹ * a.perm
  let τ := c.perm⁻¹ * b.perm
  have hπ : τ * ρ = c.perm⁻¹ * a.perm := by simp [ρ, τ, mul_assoc]
  let lhs : a ⟶ c := homBasis hT a b (0, S₁) ≫ homBasis hT b c (0, S₂)
  let rhs : a ⟶ c :=
    (∏ K : PairOrbit ρ τ, (2 : k) ^ orbitGenus ρ τ K) •
      ∑ U ∈ validCompSets a b c S₁ S₂, homBasis hT a c (0, U)
  have hmap_lhs : (reduce P k O).map lhs = dotted₀ hT a b S₁ ≫ dotted₀ hT b c S₂ :=
    (reduce P k O).map_comp _ _
  have hmap_rhs : (reduce P k O).map rhs =
      (∏ K : PairOrbit ρ τ, (2 : k) ^ orbitGenus ρ τ K) •
        ∑ U ∈ validCompSets a b c S₁ S₂, dotted₀ hT a c U := by
    simp only [rhs, Functor.map_smul, Functor.map_sum]; rfl
  rw [← hmap_lhs, ← hmap_rhs, ← sub_eq_zero, ← Functor.map_sub, map_eq_zero_iff]
  have hsub : (lhs - rhs).val =
      P.dotted ρ S₁ * P.dotted τ S₂ * P.theta -
        (∏ K : PairOrbit ρ τ, (2 : k) ^ orbitGenus ρ τ K) •
          ∑ U ∈ validOrbitSets ρ τ S₁ S₂ Finset.univ, P.dotted (τ * ρ) U := by
    change lhs.val - rhs.val = _
    have hl : lhs.val = P.dotted ρ S₁ * P.dotted τ S₂ * P.theta := by
      simp only [lhs, Arc.comp_val, P.homBasis_apply, pow_zero, one_mul, ρ, τ]
    have hr : rhs.val = (∏ K : PairOrbit ρ τ, (2 : k) ^ orbitGenus ρ τ K) •
        ∑ U ∈ validOrbitSets ρ τ S₁ S₂ Finset.univ, P.dotted (τ * ρ) U := by
      change (∏ K : PairOrbit ρ τ, (2 : k) ^ orbitGenus ρ τ K) •
          (∑ U ∈ validCompSets a b c S₁ S₂, homBasis hT a c (0, U)).val = _
      rw [arc_sum_val, validCompSets, Finset.sum_map]
      congr 1
      refine Finset.sum_congr rfl fun U _ => ?_
      simp only [Equiv.coe_toEmbedding, P.homBasis_apply, pow_zero, one_mul]
      exact dotted_cast (P := P) hπ U
    rw [hl, hr]
  rw [hsub, ← hπ]
  exact dotted_mul_dotted_mul_theta_sub_mem_teeSub P ρ τ S₁ S₂

open Classical in
/-- Exact coordinate formula for composition in the dotted basis of `Arc₀`. -/
theorem dotted₀Basis_repr_comp (hT : Transcendental k P.teeVal) (a b c : Arc P k O)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid (c.perm⁻¹ * b.perm))))
    (U : Finset (Quotient (Perm.SameCycle.setoid (c.perm⁻¹ * a.perm)))) :
    (dotted₀Basis hT a c).repr (dotted₀ hT a b S₁ ≫ dotted₀ hT b c S₂) U =
      if U ∈ validCompSets a b c S₁ S₂ then
        ∏ K : PairOrbit (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm),
          (2 : k) ^ orbitGenus (b.perm⁻¹ * a.perm) (c.perm⁻¹ * b.perm) K
      else 0 := by
  rw [dotted₀_comp_eq, map_smul, map_sum, Finsupp.smul_apply, finsupp_sum_apply]
  have hsingle (W : Finset (Quotient (Perm.SameCycle.setoid (c.perm⁻¹ * a.perm)))) :
      (dotted₀Basis hT a c).repr (dotted₀ hT a c W) U = if U = W then 1 else 0 := by
    have h : dotted₀ hT a c W = dotted₀Basis hT a c W := by simp [dotted₀Basis]
    rw [h, Module.Basis.repr_self, Finsupp.single_apply]
  simp only [hsingle, Finset.sum_ite_eq, smul_eq_mul, mul_ite, mul_one, mul_zero]

end Arc₀

end ArcComp

/-! ### Prefix-count formula per circle and Bruhat triangularity -/

namespace BrundanStroppel

section Triangular

private theorem cast_quotient_mk {O : Type*} {ρ τ : Perm O} (h : ρ = τ) (x : O) :
    Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p)) h) (Quotient.mk _ x) =
      Quotient.mk _ x := by
  subst h; rfl

private theorem card_filter_even_fin (r : ℕ) :
    (Finset.univ.filter fun k : Fin r => Even k.val).card = (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : (Finset.univ.filter fun k : Fin (r + 1) => Even k.val) =
        (Finset.univ.filter fun k : Fin r => Even k.val).map Fin.castSuccEmb ∪
          if Even r then {Fin.last r} else ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Fin.coe_castSuccEmb]
      refine Fin.lastCases ?_ ?_ k
      · simp only [Fin.val_last]
        constructor
        · intro hr; right; rw [ite_eq_left hr]; exact Finset.mem_singleton_self _
        · rintro (⟨j, _, hj⟩ | h)
          · exact ((Fin.castSucc_lt_last j).ne hj).elim
          · split_ifs at h with hr
            · exact hr
            · exact (Finset.notMem_empty _ h).elim
      · intro j
        simp only [Fin.val_castSucc]
        constructor
        · intro hj; exact Or.inl ⟨j, hj, rfl⟩
        · rintro (⟨j', hj', he⟩ | h)
          · exact (Fin.castSucc_injective r he) ▸ hj'
          · split_ifs at h with _
            · exact ((Fin.castSucc_lt_last j).ne (Finset.mem_singleton.1 h)).elim
            · exact (Finset.notMem_empty _ h).elim
    have hdisj : Disjoint ((Finset.univ.filter fun k : Fin r => Even k.val).map Fin.castSuccEmb)
        (if Even r then {Fin.last r} else ∅) := by
      split_ifs
      · rw [Finset.disjoint_singleton_right]
        intro h; obtain ⟨j, _, hj⟩ := Finset.mem_map.1 h; exact (Fin.castSucc_lt_last j).ne hj
      · exact Finset.disjoint_empty_right _
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map, ih]
    by_cases hr : Even r
    · rw [ite_eq_left hr, Finset.card_singleton]; obtain ⟨t, rfl⟩ := hr; omega
    · rw [ite_eq_right hr, Finset.card_empty]; obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.1 hr; omega

open Classical in
/-- On a single circle `C` of `(a, b)`, twice the number of down symbols strictly before `n`
equals `r ± (r % 2)`, with `+` for anticlockwise and `-` for clockwise. -/
private theorem two_mul_circle_downs_eq {m : ℕ} (a b : Matching m) (S : Finset (Circle a b))
    (C : Circle a b) (n : ℕ) :
    let A := Finset.univ.filter fun i : Fin (2 * m) => circle a b i = C ∧ i.val < n
    (2 * (A.filter fun i => i ∈ (orientCircles a b S).val.val).card : ℤ) =
      (A.card : ℤ) + if C ∉ S then ((A.card % 2 : ℕ) : ℤ) else -((A.card % 2 : ℕ) : ℤ) := by
  intro A
  let r := A.card
  let e : Fin r ↪o Fin (2 * m) := A.orderEmbOfFin rfl
  have hmem_iff (k : Fin r) : e k ∈ (orientCircles a b S).val.val ↔ (Even k.val ↔ C ∉ S) := by
    have heA : e k ∈ A := Finset.orderEmbOfFin_mem A rfl k
    obtain ⟨hc, hn⟩ := (Finset.mem_filter.1 heA).2
    rw [mem_orientCircles, down_iff, hc]
    have hpar := even_iff_even_leftmost_iff_even_circle_lt a b (e k)
    rw [hc] at hpar
    have hlt_eq : (Finset.univ.filter fun x => circle a b x = C ∧ x < e k).card = k.val := by
      have hset : Finset.univ.filter (fun x => circle a b x = C ∧ x < e k) =
          (Finset.univ.filter (· < k)).map e.toEmbedding := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨hcx, hxe⟩
          have hxA : x ∈ A := Finset.mem_filter.2 ⟨Finset.mem_univ _, hcx,
            lt_trans (Fin.lt_def.1 hxe) hn⟩
          have hx_rng : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxA
          obtain ⟨j, rfl⟩ := hx_rng
          exact ⟨j, e.lt_iff_lt.1 hxe, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨(Finset.mem_filter.1 (Finset.orderEmbOfFin_mem A rfl j)).2.1, e.lt_iff_lt.2 hjk⟩
      rw [hset, Finset.card_map]
      have hiio : Finset.univ.filter (· < k) = Finset.Iio k := by ext j; simp
      rw [hiio, Fin.card_Iio]
    rw [hlt_eq] at hpar
    tauto
  have hcard_eq : (A.filter fun i => i ∈ (orientCircles a b S).val.val).card =
      (Finset.univ.filter fun k : Fin r => Even k.val ↔ C ∉ S).card := by
    refine Finset.card_bij (fun i hi =>
      ((Finset.range_orderEmbOfFin A rfl) ▸ (Finset.mem_filter.1 hi).1 : i ∈ Set.range e).choose)
      ?_ ?_ ?_
    · intro i hi
      have hmem : i ∈ Set.range e := (Finset.range_orderEmbOfFin A rfl) ▸ (Finset.mem_filter.1 hi).1
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [← hmem_iff, hmem.choose_spec]
      exact (Finset.mem_filter.1 hi).2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ ∈ Set.range e := (Finset.range_orderEmbOfFin A rfl) ▸ (Finset.mem_filter.1 hi₁).1
      have h2 : i₂ ∈ Set.range e := (Finset.range_orderEmbOfFin A rfl) ▸ (Finset.mem_filter.1 hi₂).1
      rw [← h1.choose_spec, ← h2.choose_spec, heq]
    · intro k hk
      refine ⟨e k, Finset.mem_filter.2 ⟨Finset.orderEmbOfFin_mem A rfl k,
        (hmem_iff k).2 (Finset.mem_filter.1 hk).2⟩,
        e.injective (⟨k, rfl⟩ : e k ∈ Set.range e).choose_spec⟩
  rw [hcard_eq]
  by_cases hCS : C ∈ S
  · simp only [hCS, not_true_eq_false, iff_false, ite_false]
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin r)))
      (fun k : Fin r => Even k.val)
    rw [Finset.card_univ, Fintype.card_fin, card_filter_even_fin r] at hcomp
    omega
  · simp only [hCS, not_false_eq_true, iff_true, ite_true]
    rw [card_filter_even_fin r]; omega

/-- Pure parity arithmetic behind orbit-by-orbit Bruhat triangularity. -/
private theorem orbit_parity_ineq {α β : Type*} (I : Finset α) (J : Finset β)
    (f : α → ℕ) (g : β → ℕ) (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (hsum : ∑ i ∈ I, f i = ∑ j ∈ J, g j)
    (hcnt : (I.filter p).card + (J.filter q).card ≤ 1) :
    ∑ j ∈ J, ((g j : ℤ) + if q j then ((g j % 2 : ℕ) : ℤ) else -((g j % 2 : ℕ) : ℤ)) ≤
      ∑ i ∈ I, ((f i : ℤ) + if ¬ p i then ((f i % 2 : ℕ) : ℤ) else -((f i % 2 : ℕ) : ℤ)) := by
  classical
  have hmod : (∑ i ∈ I, f i % 2) % 2 = (∑ j ∈ J, g j % 2) % 2 := by
    rw [← Finset.sum_nat_mod, ← Finset.sum_nat_mod, hsum]
  have hsumZ : (∑ i ∈ I, (f i : ℤ)) = ∑ j ∈ J, (g j : ℤ) := by exact_mod_cast hsum
  simp only [Finset.sum_add_distrib, hsumZ, add_le_add_iff_left]
  by_cases hp : (I.filter p).card = 0
  · have hp0 : ∀ i ∈ I, ¬ p i := fun i hi hpi =>
      (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, hpi⟩⟩).ne' hp
    have hI : ∑ i ∈ I, (if ¬ p i then ((f i % 2 : ℕ) : ℤ) else -((f i % 2 : ℕ) : ℤ)) =
        ∑ i ∈ I, ((f i % 2 : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun i hi => ite_eq_left (hp0 i hi)
    rw [hI]
    by_cases hq : (J.filter q).card = 0
    · have hq0 : ∀ j ∈ J, ¬ q j := fun j hj hqj =>
        (Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, hqj⟩⟩).ne' hq
      have hJ : ∑ j ∈ J, (if q j then ((g j % 2 : ℕ) : ℤ) else -((g j % 2 : ℕ) : ℤ)) =
          - ∑ j ∈ J, ((g j % 2 : ℕ) : ℤ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj => ite_eq_right (hq0 j hj)
      rw [hJ]
      have h1 : (0 : ℤ) ≤ ∑ j ∈ J, ((g j % 2 : ℕ) : ℤ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have h2 : (0 : ℤ) ≤ ∑ i ∈ I, ((f i % 2 : ℕ) : ℤ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      omega
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.1 (by omega : (J.filter q).card = 1)
      have hj₀J : j₀ ∈ J := (Finset.mem_filter.1 (hj₀ ▸ Finset.mem_singleton_self j₀)).1
      have hj₀q : q j₀ := (Finset.mem_filter.1 (hj₀ ▸ Finset.mem_singleton_self j₀)).2
      have hJ : ∑ j ∈ J, (if q j then ((g j % 2 : ℕ) : ℤ) else -((g j % 2 : ℕ) : ℤ)) =
          ((g j₀ % 2 : ℕ) : ℤ) - ∑ j ∈ J.erase j₀, ((g j % 2 : ℕ) : ℤ) := by
        rw [← Finset.add_sum_erase _ _ hj₀J, ite_eq_left hj₀q, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ite_eq_right fun hqj => ?_
        have hm : j ∈ J.filter q := Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hj, hqj⟩
        rw [hj₀, Finset.mem_singleton] at hm
        exact Finset.ne_of_mem_erase hj hm
      rw [hJ]
      have hmod' : (g j₀ % 2 + ∑ j ∈ J.erase j₀, g j % 2) % 2 = (∑ i ∈ I, f i % 2) % 2 := by
        rw [Finset.add_sum_erase J (fun j => g j % 2) hj₀J, hmod]
      have hcast : ((∑ j ∈ J.erase j₀, g j % 2 : ℕ) : ℤ) =
          ∑ j ∈ J.erase j₀, ((g j % 2 : ℕ) : ℤ) := by push_cast; rfl
      have hcastI : ((∑ i ∈ I, f i % 2 : ℕ) : ℤ) = ∑ i ∈ I, ((f i % 2 : ℕ) : ℤ) := by
        push_cast; rfl
      rw [← hcast, ← hcastI]; omega
  · have hq0 : ∀ j ∈ J, ¬ q j := fun j hj hqj =>
      (Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨hj, hqj⟩⟩).ne' (by omega)
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.1 (by omega : (I.filter p).card = 1)
    have hi₀I : i₀ ∈ I := (Finset.mem_filter.1 (hi₀ ▸ Finset.mem_singleton_self i₀)).1
    have hi₀p : p i₀ := (Finset.mem_filter.1 (hi₀ ▸ Finset.mem_singleton_self i₀)).2
    have hI : ∑ i ∈ I, (if ¬ p i then ((f i % 2 : ℕ) : ℤ) else -((f i % 2 : ℕ) : ℤ)) =
        -((f i₀ % 2 : ℕ) : ℤ) + ∑ i ∈ I.erase i₀, ((f i % 2 : ℕ) : ℤ) := by
      rw [← Finset.add_sum_erase _ _ hi₀I, ite_eq_right (not_not_intro hi₀p)]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ite_eq_left fun hpi => ?_
      have hm : i ∈ I.filter p := Finset.mem_filter.2 ⟨Finset.mem_of_mem_erase hi, hpi⟩
      rw [hi₀, Finset.mem_singleton] at hm
      exact Finset.ne_of_mem_erase hi hm
    have hJ : ∑ j ∈ J, (if q j then ((g j % 2 : ℕ) : ℤ) else -((g j % 2 : ℕ) : ℤ)) =
        - ∑ j ∈ J, ((g j % 2 : ℕ) : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj => ite_eq_right (hq0 j hj)
    rw [hI, hJ]
    have hmod' : (f i₀ % 2 + ∑ i ∈ I.erase i₀, f i % 2) % 2 = (∑ j ∈ J, g j % 2) % 2 := by
      rw [Finset.add_sum_erase I (fun i => f i % 2) hi₀I, hmod]
    have hcast : ((∑ i ∈ I.erase i₀, f i % 2 : ℕ) : ℤ) =
        ∑ i ∈ I.erase i₀, ((f i % 2 : ℕ) : ℤ) := by push_cast; rfl
    have hcastJ : ((∑ j ∈ J, g j % 2 : ℕ) : ℤ) = ∑ j ∈ J, ((g j % 2 : ℕ) : ℤ) := by
      push_cast; rfl
    rw [← hcast, ← hcastJ]; omega

/-- The triple orbit of a vertex in `Fin (2 * m)` under `⟨a.evenPerm b, b.evenPerm c⟩`. -/
def tripleOrbit {m : ℕ} (a b c : Matching m) (i : Fin (2 * m)) :
    PairOrbit (a.evenPerm b) (b.evenPerm c) :=
  if hi : Even i.val then
    pairOrbit (a.evenPerm b) (b.evenPerm c) ⟨i, hi⟩
  else
    pairOrbit (a.evenPerm b) (b.evenPerm c) ⟨a.σ i, (a.even_apply_iff i).2 hi⟩

private theorem tripleOrbit_apply_left {m : ℕ} (a b c : Matching m) (i : Fin (2 * m)) :
    tripleOrbit a b c (a.σ i) = tripleOrbit a b c i := by
  unfold tripleOrbit
  by_cases hi : Even i.val
  · have hno : ¬ Even (a.σ i).val := by rw [a.even_apply_iff]; exact not_not_intro hi
    simp only [dite_eq_left hi, dite_eq_right hno, a.invol]
  · simp only [dite_eq_right hi, dite_eq_left ((a.even_apply_iff i).2 hi)]

private theorem tripleOrbit_apply_mid {m : ℕ} (a b c : Matching m) (i : Fin (2 * m)) :
    tripleOrbit a b c (b.σ i) = tripleOrbit a b c i := by
  unfold tripleOrbit
  by_cases hi : Even i.val
  · have hno : ¬ Even (b.σ i).val := by rw [b.even_apply_iff]; exact not_not_intro hi
    simp only [dite_eq_left hi, dite_eq_right hno]
    have hstep : (a.evenPerm b) ⟨a.σ (b.σ i), (a.even_apply_iff _).2 hno⟩ = ⟨i, hi⟩ :=
      Subtype.ext (by change b.σ (a.σ (a.σ (b.σ i))) = i; rw [a.invol, b.invol])
    rw [← hstep]
    exact (pairOrbit_apply_of_mem _ _ (left_mem_closure _ _) _).symm
  · have hyes : Even (b.σ i).val := (b.even_apply_iff i).2 hi
    simp only [dite_eq_right hi, dite_eq_left hyes]
    have hstep : (a.evenPerm b) ⟨a.σ i, (a.even_apply_iff i).2 hi⟩ = ⟨b.σ i, hyes⟩ :=
      Subtype.ext (by change b.σ (a.σ (a.σ i)) = b.σ i; rw [a.invol])
    rw [← hstep]
    exact pairOrbit_apply_of_mem _ _ (left_mem_closure _ _) _

private theorem tripleOrbit_eq_of_circle_ab {m : ℕ} (a b c : Matching m) (i : Fin (2 * m)) :
    tripleOrbit a b c i =
      cycleOrbit (a.evenPerm b) (b.evenPerm c) (left_mem_closure _ _)
        ((Matching.cyclesEvenPermEquiv a b).symm (circle a b i)) := by
  by_cases hi : Even i.val
  · have hsymm : (Matching.cyclesEvenPermEquiv a b).symm (circle a b i) =
        Quotient.mk _ ⟨i, hi⟩ := (Matching.cyclesEvenPermEquiv a b).injective
      (by rw [Equiv.apply_symm_apply, circle_eq_pairOrbit]; rfl)
    rw [hsymm, cycleOrbit_mk, tripleOrbit, dite_eq_left hi]
  · rw [← tripleOrbit_apply_left, ← circle_left a b i]
    have hev : Even (a.σ i).val := (a.even_apply_iff i).2 hi
    have hsymm : (Matching.cyclesEvenPermEquiv a b).symm (circle a b (a.σ i)) =
        Quotient.mk _ ⟨a.σ i, hev⟩ := (Matching.cyclesEvenPermEquiv a b).injective
      (by rw [Equiv.apply_symm_apply, circle_eq_pairOrbit]; rfl)
    rw [hsymm, cycleOrbit_mk, tripleOrbit, dite_eq_left hev]

private theorem tripleOrbit_eq_of_circle_bc {m : ℕ} (a b c : Matching m) (i : Fin (2 * m)) :
    tripleOrbit a b c i =
      cycleOrbit (a.evenPerm b) (b.evenPerm c) (right_mem_closure _ _)
        ((Matching.cyclesEvenPermEquiv b c).symm (circle b c i)) := by
  by_cases hi : Even i.val
  · have hsymm : (Matching.cyclesEvenPermEquiv b c).symm (circle b c i) =
        Quotient.mk _ ⟨i, hi⟩ := (Matching.cyclesEvenPermEquiv b c).injective
      (by rw [Equiv.apply_symm_apply, circle_eq_pairOrbit]; rfl)
    rw [hsymm, cycleOrbit_mk, tripleOrbit, dite_eq_left hi]
  · rw [← tripleOrbit_apply_mid, ← circle_left b c i]
    have hev : Even (b.σ i).val := (b.even_apply_iff i).2 hi
    have hsymm : (Matching.cyclesEvenPermEquiv b c).symm (circle b c (b.σ i)) =
        Quotient.mk _ ⟨b.σ i, hev⟩ := (Matching.cyclesEvenPermEquiv b c).injective
      (by rw [Equiv.apply_symm_apply, circle_eq_pairOrbit]; rfl)
    rw [hsymm, cycleOrbit_mk, tripleOrbit, dite_eq_left hev]

private theorem tripleOrbit_eq_of_circle_ac {m : ℕ} (a b c : Matching m) (i : Fin (2 * m)) :
    tripleOrbit a b c i =
      cycleOrbit (a.evenPerm b) (b.evenPerm c) (mul_mem_closure _ _)
        (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
          (Matching.evenPerm_mul a b c).symm)
          ((Matching.cyclesEvenPermEquiv a c).symm (circle a c i))) := by
  by_cases hi : Even i.val
  · have hsymm : (Matching.cyclesEvenPermEquiv a c).symm (circle a c i) =
        Quotient.mk _ ⟨i, hi⟩ := (Matching.cyclesEvenPermEquiv a c).injective
      (by rw [Equiv.apply_symm_apply, circle_eq_pairOrbit]; rfl)
    rw [hsymm, cast_quotient_mk (Matching.evenPerm_mul a b c).symm, cycleOrbit_mk, tripleOrbit,
      dite_eq_left hi]
  · rw [← tripleOrbit_apply_left, ← circle_left a c i]
    have hev : Even (a.σ i).val := (a.even_apply_iff i).2 hi
    have hsymm : (Matching.cyclesEvenPermEquiv a c).symm (circle a c (a.σ i)) =
        Quotient.mk _ ⟨a.σ i, hev⟩ := (Matching.cyclesEvenPermEquiv a c).injective
      (by rw [Equiv.apply_symm_apply, circle_eq_pairOrbit]; rfl)
    rw [hsymm, cast_quotient_mk (Matching.evenPerm_mul a b c).symm, cycleOrbit_mk, tripleOrbit,
      dite_eq_left hev]

private theorem card_filter_fiber_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (P : α → Prop) [DecidablePred P] (s : Finset β) :
    (Finset.univ.filter fun a => f a ∈ s ∧ P a).card =
      ∑ b ∈ s, (Finset.univ.filter fun a => f a = b ∧ P a).card := by
  classical
  have hdisj : Set.PairwiseDisjoint (↑s : Set β)
      (fun b => Finset.univ.filter fun a => f a = b ∧ P a) := by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a h1 h2
    exact hne ((Finset.mem_filter.1 h1).2.1.symm.trans (Finset.mem_filter.1 h2).2.1)
  rw [← Finset.card_biUnion hdisj]
  congr 1; ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
  exact ⟨fun ⟨hf, hP⟩ => ⟨f a, hf, rfl, hP⟩, fun ⟨_, hb, hfa, hP⟩ => ⟨hfa ▸ hb, hP⟩⟩

open Classical in
/-- Generic orbit-level prefix inequality for any two circle partitions of `tripleOrbit`. -/
private theorem prefixLE_of_orbit_bound {m : ℕ} (a b c u v : Matching m)
    (orbUV : Circle u v → PairOrbit (a.evenPerm b) (b.evenPerm c))
    (horbUV : ∀ i, tripleOrbit a b c i = orbUV (circle u v i))
    (S : Finset (Circle u v)) (U : Finset (Circle a c))
    (hbound : ∀ K : PairOrbit (a.evenPerm b) (b.evenPerm c),
      let inUV := Finset.univ.filter fun C : Circle u v => orbUV C = K
      let out := Finset.univ.filter fun C : Circle a c =>
        cycleOrbit (a.evenPerm b) (b.evenPerm c) (mul_mem_closure _ _)
          (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
            (Matching.evenPerm_mul a b c).symm)
            ((Matching.cyclesEvenPermEquiv a c).symm C)) = K
      (inUV.filter (· ∈ S)).card + (out.filter (· ∉ U)).card ≤ 1) :
    (orientCircles u v S).val.PrefixLE (orientCircles a c U).val := by
  rw [Weight.prefixLE_iff]
  intro n
  let orbAC (C : Circle a c) :=
    cycleOrbit (a.evenPerm b) (b.evenPerm c) (mul_mem_closure _ _)
      (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
        (Matching.evenPerm_mul a b c).symm)
        ((Matching.cyclesEvenPermEquiv a c).symm C))
  have horbAC (i : Fin (2 * m)) : tripleOrbit a b c i = orbAC (circle a c i) :=
    tripleOrbit_eq_of_circle_ac a b c i
  have hfib {p q : Matching m} (orb : Circle p q → PairOrbit (a.evenPerm b) (b.evenPerm c))
      (horb : ∀ i, tripleOrbit a b c i = orb (circle p q i))
      (K : PairOrbit (a.evenPerm b) (b.evenPerm c)) (Q : Fin (2 * m) → Prop) [DecidablePred Q] :
      (Finset.univ.filter fun i => tripleOrbit a b c i = K ∧ Q i).card =
        ∑ C ∈ Finset.univ.filter (fun C : Circle p q => orb C = K),
          (Finset.univ.filter fun i => circle p q i = C ∧ Q i).card := by
    rw [← card_filter_fiber_sum (circle p q) Q (Finset.univ.filter fun C : Circle p q => orb C = K)]
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, horb i]
  have hrew {p q : Matching m} (T : Finset (Circle p q)) (C : Circle p q) :
      (2 : ℤ) * ((Finset.univ.filter fun i : Fin (2 * m) =>
        circle p q i = C ∧ i.val < n ∧ i ∈ (orientCircles p q T).val.val).card : ℤ) =
      ((Finset.univ.filter fun i : Fin (2 * m) => circle p q i = C ∧ i.val < n).card : ℤ) +
        if C ∉ T then
          (((Finset.univ.filter fun i : Fin (2 * m) =>
            circle p q i = C ∧ i.val < n).card % 2 : ℕ) : ℤ)
        else
          -(((Finset.univ.filter fun i : Fin (2 * m) =>
            circle p q i = C ∧ i.val < n).card % 2 : ℕ) : ℤ) := by
    have h := two_mul_circle_downs_eq p q T C n
    dsimp only at h
    have hf : ((Finset.univ.filter fun i : Fin (2 * m) => circle p q i = C ∧ i.val < n).filter
        fun i => i ∈ (orientCircles p q T).val.val) =
        Finset.univ.filter fun i : Fin (2 * m) =>
          circle p q i = C ∧ i.val < n ∧ i ∈ (orientCircles p q T).val.val := by
      ext i; simp [and_assoc]
    rw [hf] at h
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
  have horb (K : PairOrbit (a.evenPerm b) (b.evenPerm c)) :
      (2 : ℤ) * ((Finset.univ.filter fun i : Fin (2 * m) =>
        tripleOrbit a b c i = K ∧ i.val < n ∧ i ∈ (orientCircles a c U).val.val).card : ℤ) ≤
      (2 : ℤ) * ((Finset.univ.filter fun i : Fin (2 * m) =>
        tripleOrbit a b c i = K ∧ i.val < n ∧ i ∈ (orientCircles u v S).val.val).card : ℤ) := by
    let wu : Weight m := (orientCircles u v S).val
    let wa : Weight m := (orientCircles a c U).val
    have h1 := hfib orbUV horbUV K (fun i => i.val < n ∧ i ∈ wu.val)
    have h2 := hfib orbAC horbAC K (fun i => i.val < n ∧ i ∈ wa.val)
    change (2 : ℤ) * ((Finset.univ.filter fun i : Fin (2 * m) =>
        tripleOrbit a b c i = K ∧ i.val < n ∧ i ∈ wa.val).card : ℤ) ≤
      (2 : ℤ) * ((Finset.univ.filter fun i : Fin (2 * m) =>
        tripleOrbit a b c i = K ∧ i.val < n ∧ i ∈ wu.val).card : ℤ)
    rw [h1, h2, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_congr rfl fun C _ => hrew S C, Finset.sum_congr rfl fun C _ => hrew U C]
    have hsum_eq := (hfib orbUV horbUV K (fun i => i.val < n)).symm.trans
      (hfib orbAC horbAC K (fun i => i.val < n))
    exact orbit_parity_ineq _ _ _ _ (· ∈ S) (· ∉ U) hsum_eq (hbound K)
  have hpart (w : Weight m) :
      (w.val.filter fun i => i.val < n).card =
        ∑ K : PairOrbit (a.evenPerm b) (b.evenPerm c),
          (Finset.univ.filter fun i : Fin (2 * m) =>
            tripleOrbit a b c i = K ∧ i.val < n ∧ i ∈ w.val).card := by
    rw [← card_filter_fiber_sum (tripleOrbit a b c) (fun i => i.val < n ∧ i ∈ w.val) Finset.univ]
    congr 1; ext i; simp [and_comm]
  have htot :
      (2 : ℤ) * (((orientCircles a c U).val.val.filter fun i => i.val < n).card : ℤ) ≤
        (2 : ℤ) * (((orientCircles u v S).val.val.filter fun i => i.val < n).card : ℤ) := by
    rw [hpart (orientCircles a c U).val, hpart (orientCircles u v S).val,
      Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun K _ => horb K
  omega

open Classical in
private theorem pairOrbit_cast_transport {O : Type*} [Fintype O] {ρ₁ ρ₂ τ₁ τ₂ : Perm O}
    (hρ : ρ₁ = ρ₂) (hτ : τ₁ = τ₂)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid ρ₁)))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid τ₁)))
    (U : Finset (Quotient (Perm.SameCycle.setoid (τ₁ * ρ₁))))
    (hU : U ∈ validOrbitSets ρ₁ τ₁ S₁ S₂ Finset.univ) :
    (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
      (congrArg₂ (· * ·) hτ hρ))).finsetCongr U ∈
      validOrbitSets ρ₂ τ₂
        ((Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p)) hρ)).finsetCongr S₁)
        ((Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p)) hτ)).finsetCongr S₂)
        Finset.univ := by
  subst hρ; subst hτ; simpa using hU

private theorem cornerCircleEquiv_eq_cycles {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)]
    [Field k] [Algebra k R] {P : Pigments R} (r a b : Matching m)
    (D : Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm))) :
    cornerCircleEquiv (P := P) (k := k) r a b D =
      Matching.cyclesEvenPermEquiv a b
        (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
          (Matching.toArc_perm a b P k r)) D) := by
  induction D using Quotient.inductionOn with | _ x
  rw [cornerCircleEquiv_mk, cast_quotient_mk (Matching.toArc_perm a b P k r),
    circle_eq_pairOrbit]; rfl

open Classical in
private theorem card_circle_filter_map {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)]
    [Field k] [Algebra k R] {P : Pigments R} (r a b : Matching m)
    {β : Type*} (f : Quotient (Perm.SameCycle.setoid (a.evenPerm b)) → β) (K : β)
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    ((Finset.univ.filter fun C : Circle a b =>
        f ((Matching.cyclesEvenPermEquiv a b).symm C) = K).filter
      (· ∈ S.map (cornerCircleEquiv (P := P) (k := k) r a b).toEmbedding)).card =
    (((Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
      (Matching.toArc_perm a b P k r))).finsetCongr S).filter fun D => f D = K).card := by
  refine Finset.card_bij (fun C _ => (Matching.cyclesEvenPermEquiv a b).symm C) ?_ ?_ ?_
  · intro C hC
    obtain ⟨hCK, hCS⟩ := Finset.mem_filter.1 hC
    obtain ⟨D, hDS, rfl⟩ := Finset.mem_map.1 hCS
    refine Finset.mem_filter.2 ⟨?_, (Finset.mem_filter.1 hCK).2⟩
    simp only [Equiv.coe_toEmbedding]
    rw [cornerCircleEquiv_eq_cycles, Equiv.symm_apply_apply]
    exact Finset.mem_map.2 ⟨D, hDS, rfl⟩
  · intro C₁ _ C₂ _ h; exact (Matching.cyclesEvenPermEquiv a b).symm.injective h
  · intro D hD
    obtain ⟨hDS, hDK⟩ := Finset.mem_filter.1 hD
    obtain ⟨D₀, hD₀S, rfl⟩ := Finset.mem_map.1 hDS
    refine ⟨Matching.cyclesEvenPermEquiv a b (Equiv.cast _ D₀), ?_, Equiv.symm_apply_apply _ _⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rwa [Equiv.symm_apply_apply]⟩, ?_⟩
    exact Finset.mem_map.2 ⟨D₀, hD₀S, cornerCircleEquiv_eq_cycles r a b D₀⟩

/-- **Bruhat/prefix triangularity in `Arc₀`** (Brundan–Stroppel I, Corollary 3.2):
every surviving basis term `(a λ c)` in `(a μ b) ≫ (b ν c)` satisfies `μ ≤ λ` and `ν ≤ λ`
in prefix order. -/
theorem cornerBasis_comp_prefixLE {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)]
    [Field k] [Algebra k R] {P : Pigments R} (hT : Transcendental k P.teeVal) (r a b c : Matching m)
    (x : ExtendedHomDiagram (cupWeight a) (cupWeight b))
    (y : ExtendedHomDiagram (cupWeight b) (cupWeight c))
    (z : ExtendedHomDiagram (cupWeight a) (cupWeight c))
    (hne : (cornerBasis r a c hT).repr
      (cornerBasis r a b hT x ≫ cornerBasis r b c hT y) z ≠ 0) :
    x.val.PrefixLE z.val ∧ y.val.PrefixLE z.val := by
  classical
  obtain ⟨S₁, rfl⟩ := (cornerDiagramEquiv (P := P) (k := k) r a b).surjective x
  obtain ⟨S₂, rfl⟩ := (cornerDiagramEquiv (P := P) (k := k) r b c).surjective y
  obtain ⟨U, rfl⟩ := (cornerDiagramEquiv (P := P) (k := k) r a c).surjective z
  simp only [cornerBasis_apply_diagramEquiv, cornerBasis_repr_apply_diagramEquiv] at hne
  rw [Arc₀.dotted₀Basis_repr_comp] at hne
  have hmem : U ∈ Arc₀.validCompSets (Matching.toArc P k r a) (Matching.toArc P k r b)
      (Matching.toArc P k r c) S₁ S₂ := by
    by_contra h; exact hne (ite_eq_right h)
  obtain ⟨U₀, hU₀, hU₀eq⟩ := Finset.mem_map.1 hmem
  have htrans := pairOrbit_cast_transport (Matching.toArc_perm a b P k r)
    (Matching.toArc_perm b c P k r) S₁ S₂ U₀ hU₀
  set S₁' := S₁.map (cornerCircleEquiv (P := P) (k := k) r a b).toEmbedding
  set S₂' := S₂.map (cornerCircleEquiv (P := P) (k := k) r b c).toEmbedding
  set U' := U.map (cornerCircleEquiv (P := P) (k := k) r a c).toEmbedding
  rw [cornerDiagramEquiv_weight, cornerDiagramEquiv_weight, cornerDiagramEquiv_weight]
  let eMul := Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
    (Matching.evenPerm_mul a b c).symm)
  let eTrans := Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
    (congrArg₂ (· * ·) (Matching.toArc_perm b c P k r) (Matching.toArc_perm a b P k r)))
  let eComp := Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
    (by rw [mul_assoc, mul_inv_cancel_left] :
      ((Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r b).perm) *
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm) =
      (Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r a).perm))
  have hU_card (K : PairOrbit (a.evenPerm b) (b.evenPerm c)) :
      ((Finset.univ.filter fun C : Circle a c =>
          cycleOrbit (a.evenPerm b) (b.evenPerm c) (mul_mem_closure _ _)
            (eMul ((Matching.cyclesEvenPermEquiv a c).symm C)) = K).filter (· ∉ U')).card =
      ((outCycles (a.evenPerm b) (b.evenPerm c) K).filter (· ∉ eTrans.finsetCongr U₀)).card := by
    have hcast_eq (D₀) :
        cornerCircleEquiv (P := P) (k := k) r a c (eComp D₀) =
        Matching.cyclesEvenPermEquiv a c (eMul.symm (eTrans D₀)) := by
      induction D₀ using Quotient.inductionOn with | _ x
      rw [cast_quotient_mk (by rw [mul_assoc, mul_inv_cancel_left]), cornerCircleEquiv_mk,
        cast_quotient_mk (congrArg₂ (· * ·) (Matching.toArc_perm b c P k r)
          (Matching.toArc_perm a b P k r))]
      have hsym : eMul.symm (Quotient.mk _ x) = Quotient.mk _ x :=
        cast_quotient_mk (Matching.evenPerm_mul a b c) x
      rw [hsym, circle_eq_pairOrbit]; rfl
    have hU_bij (C : Circle a c) :
        C ∈ U' ↔ eMul ((Matching.cyclesEvenPermEquiv a c).symm C) ∈ eTrans.finsetCongr U₀ := by
      constructor
      · intro hCU
        obtain ⟨D, hDU, rfl⟩ := Finset.mem_map.1 hCU
        rw [← hU₀eq] at hDU
        obtain ⟨D₀, hD₀, rfl⟩ := Finset.mem_map.1 hDU
        change eMul ((Matching.cyclesEvenPermEquiv a c).symm
          (cornerCircleEquiv (P := P) (k := k) r a c (eComp D₀))) ∈ _
        rw [hcast_eq D₀, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
        exact Finset.mem_map.2 ⟨D₀, hD₀, rfl⟩
      · intro hCU
        obtain ⟨D₀, hD₀, hD₀eq⟩ := Finset.mem_map.1 hCU
        have hC : C = cornerCircleEquiv (P := P) (k := k) r a c (eComp D₀) := by
          rw [hcast_eq D₀]
          apply (Matching.cyclesEvenPermEquiv a c).symm.injective
          apply eMul.injective
          rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
          exact hD₀eq.symm
        rw [hC]
        change cornerCircleEquiv (P := P) (k := k) r a c (eComp D₀) ∈
          U.map (cornerCircleEquiv (P := P) (k := k) r a c).toEmbedding
        rw [← hU₀eq]
        exact Finset.mem_map.2 ⟨eComp D₀, Finset.mem_map.2 ⟨D₀, hD₀, rfl⟩, rfl⟩
    refine Finset.card_bij (fun C _ => eMul ((Matching.cyclesEvenPermEquiv a c).symm C)) ?_ ?_ ?_
    · intro C hC
      obtain ⟨hCK, hCnU⟩ := Finset.mem_filter.1 hC
      exact Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hCK).2⟩,
          fun hm => hCnU ((hU_bij C).2 hm)⟩
    · intro C₁ _ C₂ _ h
      exact (Matching.cyclesEvenPermEquiv a c).symm.injective (eMul.injective h)
    · intro D hD
      obtain ⟨hDK, hDnU⟩ := Finset.mem_filter.1 hD
      let C := Matching.cyclesEvenPermEquiv a c (eMul.symm D)
      have hCD : eMul ((Matching.cyclesEvenPermEquiv a c).symm C) = D := by simp [C]
      refine ⟨C, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [hCD]; exact (Finset.mem_filter.1 hDK).2⟩, fun hm => hDnU (hCD ▸ (hU_bij C).1 hm)⟩, hCD⟩
  have hcnt := (Finset.mem_filter.1 htrans).2.2
  constructor
  · refine prefixLE_of_orbit_bound a b c a b
      (fun C => cycleOrbit (a.evenPerm b) (b.evenPerm c) (left_mem_closure _ _)
        ((Matching.cyclesEvenPermEquiv a b).symm C))
      (tripleOrbit_eq_of_circle_ab a b c) S₁' U' fun K => ?_
    have hK := hcnt K (Finset.mem_univ K)
    dsimp only
    refine (add_le_add (le_of_eq ?_) (le_of_eq ?_)).trans
      (show (((Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
            (Matching.toArc_perm a b P k r))).finsetCongr S₁).filter fun D =>
              cycleOrbit (a.evenPerm b) (b.evenPerm c) (left_mem_closure _ _) D = K).card +
          ((outCycles (a.evenPerm b) (b.evenPerm c) K).filter (· ∉ eTrans.finsetCongr U₀)).card ≤ 1
        by dsimp only [eTrans]; unfold orbitDotCount leftCyclesIn at hK; omega)
    · convert card_circle_filter_map (P := P) (k := k) r a b
        (cycleOrbit (a.evenPerm b) (b.evenPerm c) (left_mem_closure _ _)) K S₁
    · convert hU_card K
  · refine prefixLE_of_orbit_bound a b c b c
      (fun C => cycleOrbit (a.evenPerm b) (b.evenPerm c) (right_mem_closure _ _)
        ((Matching.cyclesEvenPermEquiv b c).symm C))
      (tripleOrbit_eq_of_circle_bc a b c) S₂' U' fun K => ?_
    have hK := hcnt K (Finset.mem_univ K)
    dsimp only
    refine (add_le_add (le_of_eq ?_) (le_of_eq ?_)).trans
      (show (((Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
            (Matching.toArc_perm b c P k r))).finsetCongr S₂).filter fun D =>
              cycleOrbit (a.evenPerm b) (b.evenPerm c) (right_mem_closure _ _) D = K).card +
          ((outCycles (a.evenPerm b) (b.evenPerm c) K).filter (· ∉ eTrans.finsetCongr U₀)).card ≤ 1
        by dsimp only [eTrans]; unfold orbitDotCount rightCyclesIn at hK; omega)
    · convert card_circle_filter_map (P := P) (k := k) r b c
        (cycleOrbit (a.evenPerm b) (b.evenPerm c) (right_mem_closure _ _)) K S₂
    · convert hU_card K

/-- **Bruhat/prefix triangularity in `projectedClosureComp`** (Brundan–Stroppel I, Cor 3.2 &
Thm 4.4(iii)): every surviving basis term `(a λ c)` in `(a μ b) ≫ (b ν c)` satisfies `μ ≤ λ`
and `ν ≤ λ` in prefix order. -/
theorem projectedClosureComp_single_prefixLE {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)]
    [Field k] [Algebra k R] {P : Pigments R} (hT : Transcendental k P.teeVal)
    (r : Matching (2 * m)) {a b c : Weight m}
    (x : ExtendedHomDiagram a b) (y : ExtendedHomDiagram b c) (z : ExtendedHomDiagram a c)
    (hne : projectedClosureComp hT r (Finsupp.single x 1) (Finsupp.single y 1) z ≠ 0) :
    x.val.PrefixLE z.val ∧ y.val.PrefixLE z.val := by
  rw [projectedClosureComp_single] at hne
  have h := cornerBasis_comp_prefixLE hT r a.closure b.closure c.closure
    (closureIndex x) (closureIndex y) (closureIndex z) hne
  simp only [closureIndex_weight, Weight.pad_prefixLE_iff] at h
  exact h

/-- The submodule spanned by extended Hom basis diagrams whose middle weight lies in `I`. -/
def middleWeightSub (k : Type) [Field k] {m : ℕ} (I : Set (Weight m)) (a b : Weight m) :
    Submodule k (ExtendedHom k a b) where
  carrier := {f | ∀ d : ExtendedHomDiagram a b, f d ≠ 0 → d.val ∈ I}
  add_mem' {f g} hf hg d hd := by
    by_cases h1 : f d = 0
    · exact hg d (by simpa [h1] using hd)
    · exact hf d h1
  zero_mem' _ hd := (hd rfl).elim
  smul_mem' _ _ hf d hd := hf d (right_ne_zero_of_mul hd)

private theorem exists_support_single_comp_ne_zero {m : ℕ} {R k : Type} [CommRing R]
    [Invertible (2 : R)] [Field k] [Algebra k R] {P : Pigments R} (hT : Transcendental k P.teeVal)
    (r : Matching (2 * m)) {a b c : Weight m} (x : ExtendedHom k a b) (y : ExtendedHom k b c)
    (z : ExtendedHomDiagram a c) (hz : projectedClosureComp hT r x y z ≠ 0) :
    ∃ d₁ ∈ x.support, ∃ d₂ ∈ y.support,
      projectedClosureComp hT r (Finsupp.single d₁ 1) (Finsupp.single d₂ 1) z ≠ 0 := by
  rw [projectedClosureComp_def, ← Finsupp.sum_single x, ← Finsupp.sum_single y] at hz
  simp only [Finsupp.sum, map_sum, Preadditive.sum_comp, Preadditive.comp_sum,
    finsupp_sum_apply] at hz
  by_contra hall
  push Not at hall
  apply hz
  refine Finset.sum_eq_zero fun d₂ hd₂ => Finset.sum_eq_zero fun d₁ hd₁ => ?_
  have h1 : Finsupp.single d₁ (x d₁) = x d₁ • Finsupp.single d₁ 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have h2 : Finsupp.single d₂ (y d₂) = y d₂ • Finsupp.single d₂ 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have h0 := hall d₁ hd₁ d₂ hd₂
  rw [projectedClosureComp_def] at h0
  rw [h1, h2, map_smul, map_smul, Linear.smul_comp, Linear.comp_smul, map_smul, map_smul,
    Finsupp.smul_apply, Finsupp.smul_apply, h0, smul_zero, smul_zero]

/-- Upper sets of weights in prefix order generate left ideals for `projectedClosureComp`
(Brundan–Stroppel I, Corollary 3.2). -/
theorem projectedClosureComp_mem_upperIdeal_left {m : ℕ} {R k : Type} [CommRing R]
    [Invertible (2 : R)] [Field k] [Algebra k R] {P : Pigments R} (hT : Transcendental k P.teeVal)
    (r : Matching (2 * m)) {I : Set (Weight m)}
    (hupper : ∀ u v : Weight m, u ∈ I → u.PrefixLE v → v ∈ I)
    {a b c : Weight m} {x : ExtendedHom k a b} (hx : x ∈ middleWeightSub k I a b)
    (y : ExtendedHom k b c) :
    projectedClosureComp hT r x y ∈ middleWeightSub k I a c := by
  intro z hz
  obtain ⟨d₁, hd₁, d₂, _, hne⟩ := exists_support_single_comp_ne_zero hT r x y z hz
  exact hupper d₁.val z.val (hx d₁ (Finsupp.mem_support_iff.1 hd₁))
    (projectedClosureComp_single_prefixLE hT r d₁ d₂ z hne).1

/-- Upper sets of weights in prefix order generate right ideals for `projectedClosureComp`
(Brundan–Stroppel I, Corollary 3.2). -/
theorem projectedClosureComp_mem_upperIdeal_right {m : ℕ} {R k : Type} [CommRing R]
    [Invertible (2 : R)] [Field k] [Algebra k R] {P : Pigments R} (hT : Transcendental k P.teeVal)
    (r : Matching (2 * m)) {I : Set (Weight m)}
    (hupper : ∀ u v : Weight m, u ∈ I → u.PrefixLE v → v ∈ I)
    {a b c : Weight m} (x : ExtendedHom k a b)
    {y : ExtendedHom k b c} (hy : y ∈ middleWeightSub k I b c) :
    projectedClosureComp hT r x y ∈ middleWeightSub k I a c := by
  intro z hz
  obtain ⟨d₁, _, d₂, hd₂, hne⟩ := exists_support_single_comp_ne_zero hT r x y z hz
  exact hupper d₂.val z.val (hy d₂ (Finsupp.mem_support_iff.1 hd₂))
    (projectedClosureComp_single_prefixLE hT r d₁ d₂ z hne).2

end Triangular

/-! ### Associativity, units, and dg-category packaging of `projectedClosureComp` -/

section AlgebraStructure

variable {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching (2 * m))

private theorem readClosedHom_eq_zero_iff {a b : Weight m}
    (f : (closureObj r a : Arc₀ P k _) ⟶ closureObj r b) :
    readClosedHom hT r a b f = 0 ↔
      ∀ d : ExtendedHomDiagram (cupWeight a.closure) (cupWeight b.closure),
        (cornerBasis r a.closure b.closure hT).repr f d ≠ 0 →
          d.val ∉ Set.range (Weight.pad (m := m)) := by
  constructor
  · intro hf d hd ⟨w, hw⟩
    let d₀ : ExtendedHomDiagram a b :=
      ⟨w, (Weight.pad_oriented_iff a w).1 (by
          rw [hw, ← Weight.ofMatching_closure, ← cups_cupWeight]; exact d.property.1),
        (Weight.pad_oriented_iff b w).1 (by
          rw [hw, ← Weight.ofMatching_closure, ← cups_cupWeight]; exact d.property.2)⟩
    have hidx : closureIndex d₀ = d := Subtype.ext (by rw [closureIndex_weight]; exact hw)
    have h0 : readClosedHom hT r a b f d₀ = 0 := by rw [hf]; rfl
    rw [readClosedHom_apply, hidx] at h0
    exact hd h0
  · intro hf
    ext d
    by_contra hne
    rw [Finsupp.zero_apply, readClosedHom_apply] at hne
    exact hf (closureIndex d) hne ⟨d.val, (closureIndex_weight d).symm⟩

private theorem readClosedHom_comp_eq_zero_left {a b c : Weight m}
    {f : (closureObj r a : Arc₀ P k _) ⟶ closureObj r b}
    (hf : readClosedHom hT r a b f = 0)
    (g : (closureObj r b : Arc₀ P k _) ⟶ closureObj r c) :
    readClosedHom hT r a c (f ≫ g) = 0 := by
  classical
  have hker := (readClosedHom_eq_zero_iff hT r f).1 hf
  ext z
  rw [Finsupp.zero_apply, readClosedHom_apply]
  let B₁ := cornerBasis r a.closure b.closure hT
  let B₂ := cornerBasis r b.closure c.closure hT
  let B₃ := cornerBasis r a.closure c.closure hT
  rw [← B₁.linearCombination_repr f, ← B₂.linearCombination_repr g]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, map_sum, map_smul,
    finsupp_sum_apply, Finsupp.smul_apply]
  refine Finset.sum_eq_zero fun d₂ _ => ?_
  rw [Finset.sum_eq_zero (fun d₁ hd₁ => ?_), smul_zero]
  by_cases h0 : B₃.repr (B₁ d₁ ≫ B₂ d₂) (closureIndex z) = 0
  · change (B₁.repr f) d₁ • B₃.repr (B₁ d₁ ≫ B₂ d₂) (closureIndex z) = 0
    rw [h0, smul_zero]
  · exfalso
    have hle := (cornerBasis_comp_prefixLE hT r a.closure b.closure c.closure d₁ d₂
      (closureIndex z) h0).1
    rw [closureIndex_weight] at hle
    exact hker d₁ (Finsupp.mem_support_iff.1 hd₁) (Weight.exists_pad_of_prefixLE hle)

private theorem readClosedHom_comp_eq_zero_right {a b c : Weight m}
    (f : (closureObj r a : Arc₀ P k _) ⟶ closureObj r b)
    {g : (closureObj r b : Arc₀ P k _) ⟶ closureObj r c}
    (hg : readClosedHom hT r b c g = 0) :
    readClosedHom hT r a c (f ≫ g) = 0 := by
  classical
  have hker := (readClosedHom_eq_zero_iff hT r g).1 hg
  ext z
  rw [Finsupp.zero_apply, readClosedHom_apply]
  let B₁ := cornerBasis r a.closure b.closure hT
  let B₂ := cornerBasis r b.closure c.closure hT
  let B₃ := cornerBasis r a.closure c.closure hT
  rw [← B₁.linearCombination_repr f, ← B₂.linearCombination_repr g]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, map_sum, map_smul,
    finsupp_sum_apply, Finsupp.smul_apply]
  refine Finset.sum_eq_zero fun d₂ hd₂ => ?_
  rw [Finset.sum_eq_zero (fun d₁ _ => ?_), smul_zero]
  by_cases h0 : B₃.repr (B₁ d₁ ≫ B₂ d₂) (closureIndex z) = 0
  · change (B₁.repr f) d₁ • B₃.repr (B₁ d₁ ≫ B₂ d₂) (closureIndex z) = 0
    rw [h0, smul_zero]
  · exfalso
    have hle := (cornerBasis_comp_prefixLE hT r a.closure b.closure c.closure d₁ d₂
      (closureIndex z) h0).2
    rw [closureIndex_weight] at hle
    exact hker d₂ (Finsupp.mem_support_iff.1 hd₂) (Weight.exists_pad_of_prefixLE hle)

/-- `readClosedHom` is multiplicative from `Arc₀` to `projectedClosureComp`: discarding
non-padded middle labels is a quotient by a two-sided ideal. -/
theorem readClosedHom_comp {a b c : Weight m}
    (f : (closureObj r a : Arc₀ P k _) ⟶ closureObj r b)
    (g : (closureObj r b : Arc₀ P k _) ⟶ closureObj r c) :
    readClosedHom hT r a c (f ≫ g) =
      projectedClosureComp hT r (readClosedHom hT r a b f) (readClosedHom hT r b c g) := by
  rw [projectedClosureComp_def]
  have h1 : readClosedHom hT r a b (f - liftClosedHom hT r a b (readClosedHom hT r a b f)) = 0 := by
    rw [map_sub, readClosedHom_liftClosedHom, sub_self]
  have h2 : readClosedHom hT r b c (g - liftClosedHom hT r b c (readClosedHom hT r b c g)) = 0 := by
    rw [map_sub, readClosedHom_liftClosedHom, sub_self]
  have hc1 := readClosedHom_comp_eq_zero_left hT r h1 g
  have hc2 := readClosedHom_comp_eq_zero_right hT r
    (liftClosedHom hT r a b (readClosedHom hT r a b f)) h2
  rw [Preadditive.sub_comp, map_sub, sub_eq_zero] at hc1
  rw [Preadditive.comp_sub, map_sub, sub_eq_zero] at hc2
  exact hc1.trans hc2

/-- **Associativity of `projectedClosureComp`** (Brundan–Stroppel I, Theorem 4.4). -/
theorem projectedClosureComp_assoc {a b c d : Weight m}
    (x : ExtendedHom k a b) (y : ExtendedHom k b c) (z : ExtendedHom k c d) :
    projectedClosureComp hT r (projectedClosureComp hT r x y) z =
      projectedClosureComp hT r x (projectedClosureComp hT r y z) := by
  have h1 : projectedClosureComp hT r (projectedClosureComp hT r x y) z =
      readClosedHom hT r a d ((liftClosedHom hT r a b x ≫ liftClosedHom hT r b c y) ≫
        liftClosedHom hT r c d z) := by
    rw [readClosedHom_comp hT r, readClosedHom_liftClosedHom, ← projectedClosureComp_def]
  have h2 : projectedClosureComp hT r x (projectedClosureComp hT r y z) =
      readClosedHom hT r a d (liftClosedHom hT r a b x ≫
        (liftClosedHom hT r b c y ≫ liftClosedHom hT r c d z)) := by
    rw [readClosedHom_comp hT r, readClosedHom_liftClosedHom, ← projectedClosureComp_def]
  rw [h1, h2, Category.assoc]

private theorem closureIndex_identityDiagram_eq_empty (a : Weight m) :
    closureIndex (identityDiagram a) =
      cornerDiagramEquiv (P := P) (k := k) r a.closure a.closure ∅ := by
  apply Subtype.ext
  rw [closureIndex_weight, cornerDiagramEquiv_empty_weight]
  have hcw : clockwiseCircles (HomDiagram.matchingIdentity a.closure) = ∅ := by
    ext C
    simp only [mem_clockwiseCircles, Finset.notMem_empty, iff_false, not_not]
    have hlt : leftmost a.closure a.closure C < a.closure.σ (leftmost a.closure a.closure C) :=
      lt_of_le_of_ne (by
        have h := leftmost_le a.closure a.closure (a.closure.σ (leftmost a.closure a.closure C))
        rwa [circle_left, circle_leftmost] at h) (a.closure.noFix _).symm
    exact (mem_cupWeight a.closure _).2 hlt
  have hor := orientCircles_clockwiseCircles (HomDiagram.matchingIdentity a.closure)
  rw [hcw] at hor
  rw [hor]
  have hid : (identityDiagram a).val = a :=
    (weight_eq_of_hom_degree_zero (identityDiagram a) (identityDiagram_degree a)).1.symm
  rw [hid]
  exact (Weight.cupWeight_closure a).symm

/-- Lifting the identity diagram gives the actual categorical identity in `Arc₀`. -/
theorem liftClosedHom_identityDiagram (a : Weight m) :
    liftClosedHom hT r a a (Finsupp.single (identityDiagram a) 1) = 𝟙 (closureObj r a) := by
  rw [liftClosedHom_single, closureIndex_identityDiagram_eq_empty (P := P) (k := k) r a,
    cornerBasis_apply_diagramEquiv, Annular.dotted_empty_id]

/-- Left unit law for `projectedClosureComp`. -/
theorem projectedClosureComp_id_left {a b : Weight m} (y : ExtendedHom k a b) :
    projectedClosureComp hT r (Finsupp.single (identityDiagram a) 1) y = y := by
  rw [projectedClosureComp_def, liftClosedHom_identityDiagram, Category.id_comp,
    readClosedHom_liftClosedHom]

/-- Right unit law for `projectedClosureComp`. -/
theorem projectedClosureComp_id_right {a b : Weight m} (x : ExtendedHom k a b) :
    projectedClosureComp hT r x (Finsupp.single (identityDiagram b) 1) = x := by
  rw [projectedClosureComp_def, liftClosedHom_identityDiagram, Category.comp_id,
    readClosedHom_liftClosedHom]

/-- `projectedClosureComp` is additive in the quantum degree of diagrams. -/
theorem projectedClosureComp_single_degree {a b c : Weight m}
    (x : ExtendedHomDiagram a b) (y : ExtendedHomDiagram b c) (z : ExtendedHomDiagram a c)
    (hne : projectedClosureComp hT r (Finsupp.single x 1) (Finsupp.single y 1) z ≠ 0) :
    z.degree = x.degree + y.degree := by
  classical
  rw [projectedClosureComp_single] at hne
  obtain ⟨S₁, hS₁⟩ := (cornerDiagramEquiv (P := P) (k := k) r a.closure b.closure).surjective
    (closureIndex x)
  obtain ⟨S₂, hS₂⟩ := (cornerDiagramEquiv (P := P) (k := k) r b.closure c.closure).surjective
    (closureIndex y)
  obtain ⟨U, hU⟩ := (cornerDiagramEquiv (P := P) (k := k) r a.closure c.closure).surjective
    (closureIndex z)
  have hmem := Arc₀.dotted₀_comp_mem hT (Matching.toArc P k r a.closure)
    (Matching.toArc P k r b.closure) (Matching.toArc P k r c.closure) S₁ S₂
  have hdeg_z : (z.degree : ℤ) =
      Arc₀.degree (Matching.toArc P k r a.closure) (Matching.toArc P k r c.closure) U := by
    rw [← closureIndex_degree z, ← hU, cornerDiagramEquiv_degree]
  have hdeg_x : (x.degree : ℤ) =
      Arc₀.degree (Matching.toArc P k r a.closure) (Matching.toArc P k r b.closure) S₁ := by
    rw [← closureIndex_degree x, ← hS₁, cornerDiagramEquiv_degree]
  have hdeg_y : (y.degree : ℤ) =
      Arc₀.degree (Matching.toArc P k r b.closure) (Matching.toArc P k r c.closure) S₂ := by
    rw [← closureIndex_degree y, ← hS₂, cornerDiagramEquiv_degree]
  rw [← hS₁, ← hS₂, ← hU, cornerBasis_apply_diagramEquiv, cornerBasis_apply_diagramEquiv,
    cornerBasis_repr_apply_diagramEquiv] at hne
  have hdeg_eq : Arc₀.degree (Matching.toArc P k r a.closure) (Matching.toArc P k r c.closure) U =
      Arc₀.degree (Matching.toArc P k r a.closure) (Matching.toArc P k r b.closure) S₁ +
        Arc₀.degree (Matching.toArc P k r b.closure) (Matching.toArc P k r c.closure) S₂ := by
    by_contra hne_deg
    have hzero : ∀ f ∈ Arc₀.homDeg hT (Matching.toArc P k r a.closure)
        (Matching.toArc P k r c.closure)
        (Arc₀.degree (Matching.toArc P k r a.closure) (Matching.toArc P k r b.closure) S₁ +
          Arc₀.degree (Matching.toArc P k r b.closure) (Matching.toArc P k r c.closure) S₂),
        (Arc₀.dotted₀Basis hT (Matching.toArc P k r a.closure)
          (Matching.toArc P k r c.closure)).repr f U = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨⟨W, hW⟩, rfl⟩ := h
        have hWne : W ≠ U := fun he => hne_deg (he ▸ hW)
        have hb : Arc₀.dotted₀ hT (Matching.toArc P k r a.closure)
            (Matching.toArc P k r c.closure) W =
            Arc₀.dotted₀Basis hT (Matching.toArc P k r a.closure)
              (Matching.toArc P k r c.closure) W := by
          simp [Arc₀.dotted₀Basis]
        dsimp only
        rw [hb, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right (Ne.symm hWne)]
      | zero => simp
      | add _ _ _ _ h1 h2 => simp [h1, h2]
      | smul _ _ _ h1 => simp [h1]
    exact hne (hzero _ hmem)
  omega

/-- The degree-`q` piece of `ExtendedHom k a b`. -/
def extendedHomDeg (k : Type) [Field k] (a b : Weight m) (q : ℤ) :
    Submodule k (ExtendedHom k a b) :=
  Submodule.span k (Set.range fun d : {d : ExtendedHomDiagram a b // (d.degree : ℤ) = q} =>
    Finsupp.single d.val (1 : k))

/-- `ExtendedHom k a b` as a bigraded complex concentrated in homological degree `0`. -/
@[expose] def extendedHomComplex (k : Type) [Field k] (a b : Weight m) : GComplex k where
  V := ExtendedHom k a b
  deg h q := if h = 0 then extendedHomDeg k a b q else ⊥
  d := 0
  sgn := LinearMap.id
  isInternal := by
    classical
    have hli : LinearIndependent k (fun d : ExtendedHomDiagram a b => Finsupp.single d (1 : k)) :=
      Finsupp.basisSingleOne.linearIndependent
    have hspan : Submodule.span k (Set.range fun d : ExtendedHomDiagram a b =>
        Finsupp.single d (1 : k)) = ⊤ := Finsupp.basisSingleOne.span_eq
    have himg (q : ℤ) : extendedHomDeg k a b q =
        Submodule.span k ((fun d : ExtendedHomDiagram a b => Finsupp.single d (1 : k)) ''
          {d | (d.degree : ℤ) = q}) := by
      unfold extendedHomDeg; congr 1; ext f; simp
    have hint : DirectSum.IsInternal (extendedHomDeg k a b) := by
      refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun q => ?_) ?_
      · have hdisj : Disjoint {d : ExtendedHomDiagram a b | (d.degree : ℤ) = q}
            {d : ExtendedHomDiagram a b | (d.degree : ℤ) ≠ q} :=
          Set.disjoint_left.2 fun _ h1 h2 => h2 h1
        rw [himg]
        refine (hli.disjoint_span_image hdisj).mono_right (iSup₂_le fun j hj => ?_)
        rw [himg]
        exact Submodule.span_mono (Set.image_mono fun d hd => by
          rw [Set.mem_ofPred_eq] at hd ⊢; rw [hd]; exact hj)
      · rw [eq_top_iff, ← hspan, Submodule.span_le]
        rintro _ ⟨d, rfl⟩
        exact Submodule.mem_iSup_of_mem (d.degree : ℤ) (Submodule.subset_span ⟨⟨d, rfl⟩, rfl⟩)
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun p => ?_) ?_
    · by_cases hp : p.1 = 0
      · rw [ite_eq_left hp]
        refine (hint.submodule_iSupIndep p.2).mono_right (iSup₂_le fun p' hp' => ?_)
        by_cases hp'0 : p'.1 = 0
        · rw [ite_eq_left hp'0]
          exact le_iSup₂_of_le p'.2 (fun h => hp' (Prod.ext (hp'0.trans hp.symm) h)) le_rfl
        · rw [ite_eq_right hp'0]; exact bot_le
      · rw [ite_eq_right hp]; exact disjoint_bot_left
    · rw [eq_top_iff, ← hint.submodule_iSup_eq_top]
      exact iSup_le fun q => le_iSup_of_le (0, q) (by simp)
  d_sq := by simp
  d_deg := fun _ _ _ _ => by simp
  sgn_deg := fun h _ _ hx => by
    by_cases hh : h = 0
    · subst hh; simp
    · rw [ite_eq_right hh] at hx; rw [(Submodule.mem_bot k).1 hx]; simp

/-- Bilinear form of `projectedClosureComp`. -/
def projectedClosureCompBilin (a b c : Weight m) :
    ExtendedHom k a b →ₗ[k] ExtendedHom k b c →ₗ[k] ExtendedHom k a c :=
  LinearMap.mk₂ k (projectedClosureComp hT r)
    (fun x₁ x₂ y => by simp only [projectedClosureComp_def, map_add, Preadditive.add_comp])
    (fun c x y => by simp only [projectedClosureComp_def, map_smul, Linear.smul_comp])
    (fun x y₁ y₂ => by simp only [projectedClosureComp_def, map_add, Preadditive.comp_add])
    (fun c x y => by simp only [projectedClosureComp_def, map_smul, Linear.comp_smul])

private theorem projectedClosureComp_zero_left {a b c : Weight m} (y : ExtendedHom k b c) :
    projectedClosureComp hT r (0 : ExtendedHom k a b) y = 0 := by
  simp [projectedClosureComp_def]

private theorem projectedClosureComp_zero_right {a b c : Weight m} (x : ExtendedHom k a b) :
    projectedClosureComp hT r x (0 : ExtendedHom k b c) = 0 := by
  simp [projectedClosureComp_def]

private theorem projectedClosureComp_mem_extendedHomDeg {a b c : Weight m} {q₁ q₂ : ℤ}
    {x : ExtendedHom k a b} {y : ExtendedHom k b c}
    (hx : x ∈ extendedHomDeg k a b q₁) (hy : y ∈ extendedHomDeg k b c q₂) :
    projectedClosureComp hT r x y ∈ extendedHomDeg k a c (q₁ + q₂) := by
  induction hx using Submodule.span_induction with
  | mem _ hmx =>
    obtain ⟨⟨d₁, hd₁⟩, rfl⟩ := hmx
    induction hy using Submodule.span_induction with
    | mem _ hmy =>
      obtain ⟨⟨d₂, hd₂⟩, rfl⟩ := hmy
      dsimp only
      rw [← Finsupp.sum_single (projectedClosureComp hT r (Finsupp.single d₁ 1)
        (Finsupp.single d₂ 1))]
      refine Submodule.sum_mem _ fun z hz => ?_
      have hdeg := projectedClosureComp_single_degree hT r d₁ d₂ z
        (Finsupp.mem_support_iff.1 hz)
      have hq : (z.degree : ℤ) = q₁ + q₂ := by omega
      have hs : Finsupp.single z
          (projectedClosureComp hT r (Finsupp.single d₁ 1) (Finsupp.single d₂ 1) z) =
          projectedClosureComp hT r (Finsupp.single d₁ 1) (Finsupp.single d₂ 1) z •
            Finsupp.single z 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨z, hq⟩, rfl⟩)
    | zero =>
      dsimp only
      rw [projectedClosureComp_zero_right]
      exact zero_mem _
    | add _ _ _ _ h1 h2 =>
      simpa only [projectedClosureComp_def, map_add, Preadditive.comp_add] using add_mem h1 h2
    | smul _ _ _ h1 =>
      simpa only [projectedClosureComp_def, map_smul, Linear.comp_smul] using
        Submodule.smul_mem _ _ h1
  | zero =>
    rw [projectedClosureComp_zero_left]
    exact zero_mem _
  | add _ _ _ _ h1 h2 =>
    simpa only [projectedClosureComp_def, map_add, Preadditive.add_comp] using add_mem h1 h2
  | smul _ _ _ h1 =>
    simpa only [projectedClosureComp_def, map_smul, Linear.smul_comp] using
      Submodule.smul_mem _ _ h1

/-- **The extended Brundan–Stroppel block `K^m_m` as a dg category** (homological degree `0`,
zero differential, composition `g ⊗ f ↦ projectedClosureComp f g`). -/
def extendedBlockDGCat : DGCat k where
  Obj := Weight m
  Hom a b := extendedHomComplex k a b
  comp a b c :=
    { f := TensorProduct.lift (projectedClosureCompBilin hT r a b c).flip
      comm := by
        have hd : ((extendedHomComplex k b c).tensor (extendedHomComplex k a b)).d = 0 := by
          change TensorProduct.map (0 : _ →ₗ[k] _) LinearMap.id +
            TensorProduct.map LinearMap.id (0 : _ →ₗ[k] _) = 0
          rw [TensorProduct.map_zero_left, TensorProduct.map_zero_right]
          exact add_zero _
        refine LinearMap.ext fun t => (congrArg _ (LinearMap.congr_fun hd t)).trans (map_zero _)
      deg_le := fun h q => GComplex.tensorDeg_le _ _ fun a' b' x y hx hy => by
        have key : TensorProduct.lift (projectedClosureCompBilin hT r a b c).flip (x ⊗ₜ[k] y) =
            projectedClosureComp hT r y x := TensorProduct.lift.tmul x y
        change TensorProduct.lift (projectedClosureCompBilin hT r a b c).flip (x ⊗ₜ[k] y) ∈
          (if h = 0 then extendedHomDeg k a c q else ⊥)
        rw [key]
        change x ∈ (if a' = 0 then extendedHomDeg k b c b' else ⊥) at hx
        change y ∈ (if h - a' = 0 then extendedHomDeg k a b (q - b') else ⊥) at hy
        by_cases ha : a' = 0
        · by_cases hh : h - a' = 0
          · rw [ite_eq_left ha] at hx
            rw [ite_eq_left hh] at hy
            rw [ite_eq_left (by omega : h = 0)]
            have hmem := projectedClosureComp_mem_extendedHomDeg hT r hy hx
            rwa [sub_add_cancel] at hmem
          · rw [ite_eq_right hh] at hy
            have hy0 : (y : ExtendedHom k a b) = 0 := (Submodule.mem_bot k).1 hy
            have h0 : projectedClosureComp hT r (y : ExtendedHom k a b) (x : ExtendedHom k b c) =
                0 := by
              rw [hy0]; exact projectedClosureComp_zero_left hT r _
            rw [h0]; exact zero_mem _
        · rw [ite_eq_right ha] at hx
          have hx0 : (x : ExtendedHom k b c) = 0 := (Submodule.mem_bot k).1 hx
          have h0 : projectedClosureComp hT r (y : ExtendedHom k a b) (x : ExtendedHom k b c) =
              0 := by
            rw [hx0]; exact projectedClosureComp_zero_right hT r _
          rw [h0]; exact zero_mem _ }
  id a := Finsupp.single (identityDiagram a) 1
  id_deg a := by
    change _ ∈ (if (0 : ℤ) = 0 then extendedHomDeg k a a 0 else ⊥)
    rw [ite_eq_left rfl]
    exact Submodule.subset_span ⟨⟨identityDiagram a, by simp⟩, rfl⟩
  id_closed _ := rfl
  id_comp _ _ f := projectedClosureComp_id_right hT r f
  comp_id _ _ f := projectedClosureComp_id_left hT r f
  assoc _ _ _ _ f g h := (projectedClosureComp_assoc hT r f g h).symm

end AlgebraStructure

/-! ### Maximal-label coefficient-one product and deletion-ideal factorization -/

section MaximalProduct

private theorem clockwiseCircles_eq_empty_of_cupWeight_right {m : ℕ} (A M : Matching m)
    (x : HomDiagram (.ofMatching A) (.ofMatching M)) (hx : x.val = cupWeight M) :
    clockwiseCircles x = ∅ := by
  ext C
  simp only [mem_clockwiseCircles, Finset.notMem_empty, iff_false, not_not, hx, mem_cupWeight]
  have hle : leftmost A M C ≤ M.σ (leftmost A M C) := by
    have h := leftmost_le A M (M.σ (leftmost A M C))
    rwa [circle_right, circle_leftmost] at h
  exact lt_of_le_of_ne hle (M.noFix _).symm

private theorem clockwiseCircles_eq_empty_of_cupWeight_left {m : ℕ} (M B : Matching m)
    (y : HomDiagram (.ofMatching M) (.ofMatching B)) (hy : y.val = cupWeight M) :
    clockwiseCircles y = ∅ := by
  ext C
  simp only [mem_clockwiseCircles, Finset.notMem_empty, iff_false, not_not, hy, mem_cupWeight]
  have hle : leftmost M B C ≤ M.σ (leftmost M B C) := by
    have h := leftmost_le M B (M.σ (leftmost M B C))
    rwa [circle_left, circle_leftmost] at h
  exact lt_of_le_of_ne hle (M.noFix _).symm

open Classical in
private theorem sum_orbitGenus_spec {O : Type*} [Fintype O] (ρ τ : Perm O) :
    Fintype.card O + 2 * Fintype.card (PairOrbit ρ τ) =
      Nat.card (Quotient (Perm.SameCycle.setoid ρ)) +
        Nat.card (Quotient (Perm.SameCycle.setoid τ)) +
        Nat.card (Quotient (Perm.SameCycle.setoid (τ * ρ))) +
        2 * ∑ K : PairOrbit ρ τ, orbitGenus ρ τ K := by
  have hspec : ∑ K : PairOrbit ρ τ, (Nat.card {p // pairOrbit ρ τ p = K} + 2) =
      ∑ K : PairOrbit ρ τ,
        (cyclesIn ρ τ K (left_mem_closure ρ τ) + cyclesIn ρ τ K (right_mem_closure ρ τ) +
          cyclesIn ρ τ K (mul_mem_closure ρ τ) + 2 * orbitGenus ρ τ K) :=
    Finset.sum_congr rfl fun K _ => orbitGenus_spec ρ τ K
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum] at hspec
  have hpts : ∑ K : PairOrbit ρ τ, Nat.card {p // pairOrbit ρ τ p = K} = Fintype.card O := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset O)
      (Finset.univ : Finset (PairOrbit ρ τ)) (pairOrbit ρ τ)
    simpa only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] using h
  have hcyc (g : Perm O) (hg : g ∈ Subgroup.closure {ρ, τ}) :
      ∑ K : PairOrbit ρ τ, cyclesIn ρ τ K hg =
        Nat.card (Quotient (Perm.SameCycle.setoid g)) := by
    simp only [cyclesIn, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid g)))
      (Finset.univ : Finset (PairOrbit ρ τ)) (cycleOrbit ρ τ hg)
    simpa only [Finset.mem_univ, Finset.filter_true, Finset.card_univ] using h
  rw [hpts, hcyc ρ (left_mem_closure ρ τ), hcyc τ (right_mem_closure ρ τ),
    hcyc (τ * ρ) (mul_mem_closure ρ τ)] at hspec
  omega

open Classical in
private theorem exists_anticlockwise_in_orbit {N : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)]
    [Field k] [Algebra k R] {P : Pigments R} (r A M B : Matching N)
    (z₀ : HomDiagram (.ofMatching A) (.ofMatching B)) (hz₀ : z₀.val = cupWeight M)
    (K : PairOrbit ((Matching.toArc P k r M).perm⁻¹ * (Matching.toArc P k r A).perm)
      ((Matching.toArc P k r B).perm⁻¹ * (Matching.toArc P k r M).perm)) :
    let ρ := (Matching.toArc P k r M).perm⁻¹ * (Matching.toArc P k r A).perm
    let τ := (Matching.toArc P k r B).perm⁻¹ * (Matching.toArc P k r M).perm
    let hπ : τ * ρ = (Matching.toArc P k r B).perm⁻¹ * (Matching.toArc P k r A).perm := by
      simp [ρ, τ, mul_assoc]
    let eCast := Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p)) hπ)
    let U₀ := ((clockwiseCircles z₀).map
      (cornerCircleEquiv (P := P) (k := k) r A B).symm.toEmbedding).map eCast.symm.toEmbedding
    1 ≤ ((outCycles ρ τ K).filter (· ∉ U₀)).card := by
  intro ρ τ hπ eCast U₀
  let e3 := cornerCircleEquiv (P := P) (k := k) r A B
  let eOrb : PairOrbit ρ τ ≃ PairOrbit (A.evenPerm M) (M.evenPerm B) :=
    Equiv.cast (congrArg₂ PairOrbit (Matching.toArc_perm A M P k r)
      (Matching.toArc_perm M B P k r))
  let K' := eOrb K
  let verts := Finset.univ.filter fun i : Fin (2 * N) => tripleOrbit A M B i = K'
  have hne : verts.Nonempty := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep K'
    refine ⟨x.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rw [tripleOrbit, dite_eq_left x.property]; exact hx
  let i₀ := verts.min' hne
  have hi₀_orb : tripleOrbit A M B i₀ = K' := (Finset.mem_filter.1 (verts.min'_mem hne)).2
  have hi₀_lt : i₀ < M.σ i₀ := by
    have hmem : M.σ i₀ ∈ verts := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (tripleOrbit_apply_mid A M B i₀).trans hi₀_orb⟩
    exact lt_of_le_of_ne (verts.min'_le _ hmem) (M.noFix i₀).symm
  have hi₀_down : i₀ ∈ z₀.val.val := by rw [hz₀, mem_cupWeight]; exact hi₀_lt
  have hi₀_lm : leftmost A B (circle A B i₀) = i₀ := by
    apply le_antisymm (leftmost_le A B i₀)
    let l := leftmost A B (circle A B i₀)
    have hl_orb : tripleOrbit A M B l = K' := by
      rw [tripleOrbit_eq_of_circle_ac A M B l, circle_leftmost,
        ← tripleOrbit_eq_of_circle_ac A M B i₀]
      exact hi₀_orb
    exact verts.min'_le l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl_orb⟩)
  have hC_not_cw : circle A B i₀ ∉ clockwiseCircles z₀ := by
    rw [mem_clockwiseCircles, hi₀_lm, not_not]; exact hi₀_down
  let C₀ : Quotient (Perm.SameCycle.setoid (τ * ρ)) := eCast.symm (e3.symm (circle A B i₀))
  have hC₀_in : C₀ ∈ outCycles ρ τ K := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    apply eOrb.injective
    have hcast_orb {ρ₁ ρ₂ τ₁ τ₂ : Perm (Matching.Evens N)} (h1 : ρ₁ = ρ₂) (h2 : τ₁ = τ₂)
        (x : Matching.Evens N) :
        Equiv.cast (congrArg₂ PairOrbit h1 h2)
          (cycleOrbit ρ₁ τ₁ (mul_mem_closure ρ₁ τ₁) (Quotient.mk _ x)) =
          pairOrbit ρ₂ τ₂ x := by subst h1; subst h2; rfl
    obtain ⟨x, hx⟩ := Quotient.exists_rep C₀
    have hcx : circle A B x.val = circle A B i₀ := by
      have h1 : e3 (eCast C₀) = circle A B i₀ := by simp [C₀]
      rw [← h1, ← hx, cast_quotient_mk hπ x, cornerCircleEquiv_mk]
    have htr : eOrb (cycleOrbit ρ τ (mul_mem_closure ρ τ) C₀) = tripleOrbit A M B i₀ := by
      rw [← hx, hcast_orb (Matching.toArc_perm A M P k r) (Matching.toArc_perm M B P k r) x,
        tripleOrbit_eq_of_circle_ac A M B i₀, ← hcx,
        ← tripleOrbit_eq_of_circle_ac A M B x.val, tripleOrbit, dite_eq_left x.property]
    exact htr.trans hi₀_orb
  have hC₀_notU : C₀ ∉ U₀ := by
    intro hmem
    obtain ⟨D, hDU, hDeq⟩ := Finset.mem_map.1 hmem
    obtain ⟨C', hC'cw, rfl⟩ := Finset.mem_map.1 hDU
    exact hC_not_cw ((e3.symm.injective (eCast.symm.injective hDeq)) ▸ hC'cw)
  exact Finset.card_pos.2 ⟨C₀, Finset.mem_filter.2 ⟨hC₀_in, hC₀_notU⟩⟩

/-- **All-cup coefficient-one product (`Brundan–Stroppel I, Theorem 3.1(iii)`)**:
if `A, M, B` are matchings and `cupWeight M` orients `A` and `B`, then the unique diagrams
`x : A → M`, `y : M → B` with middle weight `cupWeight M` multiply to give `z : A → B`
(middle weight `cupWeight M`) with coefficient `1`. -/
theorem cornerBasis_comp_cupWeight_coeff_one {N : ℕ} {R k : Type} [CommRing R]
    [Invertible (2 : R)] [Field k] [Algebra k R] {P : Pigments R}
    (hT : Transcendental k P.teeVal) (r A M B : Matching N)
    (x : ExtendedHomDiagram (cupWeight A) (cupWeight M))
    (y : ExtendedHomDiagram (cupWeight M) (cupWeight B))
    (z : ExtendedHomDiagram (cupWeight A) (cupWeight B))
    (hx : x.val = cupWeight M) (hy : y.val = cupWeight M) (hz : z.val = cupWeight M) :
    (cornerBasis r A B hT).repr (cornerBasis r A M hT x ≫ cornerBasis r M B hT y) z = 1 := by
  classical
  let x₀ := (matchingDiagramEquiv A M).symm x
  let y₀ := (matchingDiagramEquiv M B).symm y
  let z₀ := (matchingDiagramEquiv A B).symm z
  have hx₀ : x₀.val = cupWeight M := by
    rw [← matchingDiagramEquiv_weight A M x₀, Equiv.apply_symm_apply]; exact hx
  have hy₀ : y₀.val = cupWeight M := by
    rw [← matchingDiagramEquiv_weight M B y₀, Equiv.apply_symm_apply]; exact hy
  have hz₀ : z₀.val = cupWeight M := by
    rw [← matchingDiagramEquiv_weight A B z₀, Equiv.apply_symm_apply]; exact hz
  have hcw_x : clockwiseCircles x₀ = ∅ := clockwiseCircles_eq_empty_of_cupWeight_right A M x₀ hx₀
  have hcw_y : clockwiseCircles y₀ = ∅ := clockwiseCircles_eq_empty_of_cupWeight_left M B y₀ hy₀
  let e3 := cornerCircleEquiv (P := P) (k := k) r A B
  let U := (clockwiseCircles z₀).map e3.symm.toEmbedding
  have hx_eq : x = cornerDiagramEquiv (P := P) (k := k) r A M ∅ := by
    rw [cornerDiagramEquiv_apply, Finset.map_empty, ← hcw_x, orientCircles_clockwiseCircles]
    exact (Equiv.apply_symm_apply _ x).symm
  have hy_eq : y = cornerDiagramEquiv (P := P) (k := k) r M B ∅ := by
    rw [cornerDiagramEquiv_apply, Finset.map_empty, ← hcw_y, orientCircles_clockwiseCircles]
    exact (Equiv.apply_symm_apply _ y).symm
  have hz_eq : z = cornerDiagramEquiv (P := P) (k := k) r A B U := by
    rw [cornerDiagramEquiv_apply]
    have hmap : U.map e3.toEmbedding = clockwiseCircles z₀ := by ext C; simp [U]
    rw [hmap, orientCircles_clockwiseCircles]
    exact (Equiv.apply_symm_apply _ z).symm
  rw [hx_eq, hy_eq, hz_eq, cornerBasis_apply_diagramEquiv, cornerBasis_apply_diagramEquiv,
    cornerBasis_repr_apply_diagramEquiv, Arc₀.dotted₀Basis_repr_comp]
  let ρ := (Matching.toArc P k r M).perm⁻¹ * (Matching.toArc P k r A).perm
  let τ := (Matching.toArc P k r B).perm⁻¹ * (Matching.toArc P k r M).perm
  have hπ : τ * ρ = (Matching.toArc P k r B).perm⁻¹ * (Matching.toArc P k r A).perm := by
    simp [ρ, τ, mul_assoc]
  let eCast := Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p)) hπ)
  let U₀ : Finset (Quotient (Perm.SameCycle.setoid (τ * ρ))) := U.map eCast.symm.toEmbedding
  have hdeg_x := homDiagram_degree_add_circleCount A M x₀
  have hdeg_y := homDiagram_degree_add_circleCount M B y₀
  have hdeg_z := homDiagram_degree_add_circleCount A B z₀
  rw [hcw_x, Finset.card_empty] at hdeg_x
  rw [hcw_y, Finset.card_empty] at hdeg_y
  have hdeg_sum : z₀.degree = x₀.degree + y₀.degree := by
    change (CupDiagram.ofMatching A).degree z₀.val + (CupDiagram.ofMatching B).degree z₀.val =
      ((CupDiagram.ofMatching A).degree x₀.val + (CupDiagram.ofMatching M).degree x₀.val) +
      ((CupDiagram.ofMatching M).degree y₀.val + (CupDiagram.ofMatching B).degree y₀.val)
    rw [hx₀, hy₀, hz₀, CupDiagram.degree_cupWeight]; omega
  have hsum_genus := sum_orbitGenus_spec ρ τ
  have hc1 : Nat.card (Quotient (Perm.SameCycle.setoid ρ)) = A.circleCount M := by
    rw [← Matching.circles_toArc A M P k r, Arc₀.circles_eq_natCard]
  have hc2 : Nat.card (Quotient (Perm.SameCycle.setoid τ)) = M.circleCount B := by
    rw [← Matching.circles_toArc M B P k r, Arc₀.circles_eq_natCard]
  have hc3 : Nat.card (Quotient (Perm.SameCycle.setoid (τ * ρ))) = A.circleCount B := by
    rw [hπ, ← Matching.circles_toArc A B P k r, Arc₀.circles_eq_natCard]
  rw [Matching.card_evens A, hc1, hc2, hc3] at hsum_genus
  have hu_total : ∑ K : PairOrbit ρ τ, ((outCycles ρ τ K).filter (· ∉ U₀)).card =
      A.circleCount B - (clockwiseCircles z₀).card := by
    have hpart : ∑ K : PairOrbit ρ τ, ((outCycles ρ τ K).filter (· ∉ U₀)).card =
        (Finset.univ.filter (· ∉ U₀)).card := by
      have h1 : ∀ K : PairOrbit ρ τ, (outCycles ρ τ K).filter (· ∉ U₀) =
          Finset.univ.filter (fun C => cycleOrbit ρ τ (mul_mem_closure ρ τ) C = K ∧ C ∉ U₀) := by
        intro K; ext C; simp [outCycles]
      simp_rw [h1]
      trans (Finset.univ.filter fun C =>
          cycleOrbit ρ τ (mul_mem_closure ρ τ) C ∈ Finset.univ ∧ C ∉ U₀).card
      · exact (card_filter_fiber_sum (cycleOrbit ρ τ (mul_mem_closure ρ τ)) (· ∉ U₀)
          Finset.univ).symm
      · congr 1; ext C; simp
    rw [hpart]
    have hcomp := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid (τ * ρ))))) (· ∈ U₀)
    have huniv : (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid (τ * ρ)))).card =
        A.circleCount B := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hc3]
    have hU₀card : (Finset.univ.filter (· ∈ U₀)).card = (clockwiseCircles z₀).card := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]; simp [U₀, U]
    omega
  have hcw_le : (clockwiseCircles z₀).card ≤ A.circleCount B := by
    have h := Finset.card_le_univ (clockwiseCircles z₀)
    rwa [← Nat.card_eq_fintype_card] at h
  have hsum_eq : ∑ K : PairOrbit ρ τ,
      (((outCycles ρ τ K).filter (· ∉ U₀)).card + orbitGenus ρ τ K) =
      ∑ _K : PairOrbit ρ τ, 1 := by
    rw [Finset.sum_add_distrib, hu_total, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    omega
  have hge_one (K : PairOrbit ρ τ) : 1 ≤ ((outCycles ρ τ K).filter (· ∉ U₀)).card :=
    exists_anticlockwise_in_orbit (P := P) (k := k) r A M B z₀ hz₀ K
  have hpointwise : ∀ K : PairOrbit ρ τ,
      ((outCycles ρ τ K).filter (· ∉ U₀)).card + orbitGenus ρ τ K = 1 := fun K =>
    ((Finset.sum_eq_sum_iff_of_le (fun K' _ => (hge_one K').trans (Nat.le_add_right _ _))).1
      hsum_eq.symm K (Finset.mem_univ K)).symm
  have hvalid : U ∈ Arc₀.validCompSets (Matching.toArc P k r A) (Matching.toArc P k r M)
      (Matching.toArc P k r B) ∅ ∅ := by
    refine Finset.mem_map.2 ⟨U₀, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun _ _ => Finset.mem_univ _, fun K _ => ?_⟩, ?_⟩
    · change orbitDotCount ρ τ ∅ ∅ K + ((outCycles ρ τ K).filter (· ∉ U₀)).card = 1
      have hK := hpointwise K
      have hg0 : orbitGenus ρ τ K = 0 := by have := hge_one K; omega
      simp only [orbitDotCount, leftCyclesIn, rightCyclesIn, Finset.filter_empty,
        Finset.card_empty, zero_add, hg0, add_zero]
      omega
    · ext D
      change D ∈ eCast.finsetCongr U₀ ↔ D ∈ U
      simp [U₀]
  rw [ite_eq_left hvalid]
  refine Finset.prod_eq_one fun K _ => ?_
  have hK := hpointwise K
  have hg0 : orbitGenus ρ τ K = 0 := by have := hge_one K; omega
  rw [hg0, pow_zero]

/-- **Extended-block coefficient-one product (`Brundan–Stroppel I, Theorem 4.4(iii)`)**:
for any outer weights `a, b` and middle weight `μ` orienting both `cups a` and `cups b`, the
basis diagrams `(a μ μ)` and `(μ μ b)` multiply in `projectedClosureComp` to give `(a μ b)`
with coefficient `1`. -/
theorem projectedClosureComp_same_middle_coeff_one {m : ℕ} {R k : Type} [CommRing R]
    [Invertible (2 : R)] [Field k] [Algebra k R] {P : Pigments R}
    (hT : Transcendental k P.teeVal) (r : Matching (2 * m)) {a μ b : Weight m}
    (x : ExtendedHomDiagram a μ) (y : ExtendedHomDiagram μ b) (z : ExtendedHomDiagram a b)
    (hx : x.val = μ) (hy : y.val = μ) (hz : z.val = μ) :
    projectedClosureComp hT r (Finsupp.single x 1) (Finsupp.single y 1) z = 1 := by
  rw [projectedClosureComp_single]
  exact cornerBasis_comp_cupWeight_coeff_one hT r a.closure μ.closure b.closure
    (closureIndex x) (closureIndex y) (closureIndex z)
    (by rw [closureIndex_weight, hx, Weight.cupWeight_closure])
    (by rw [closureIndex_weight, hy, Weight.cupWeight_closure])
    (by rw [closureIndex_weight, hz, Weight.cupWeight_closure])

/-- Prefix order strictly increases `Weight.rank` on distinct weights. -/
theorem Weight.rank_lt_of_prefixLE_ne {m : ℕ} {u v : Weight m}
    (hle : u.PrefixLE v) (hne : u ≠ v) : Weight.rank u < Weight.rank v := by
  have hident (w : Weight m) :
      Weight.rank w + ∑ n ∈ Finset.range (2 * m), (w.val.filter fun i => i.val < n).card =
        m * (2 * m - 1) := by
    rw [Weight.rank_eq]
    have hswap : ∑ n ∈ Finset.range (2 * m), (w.val.filter fun i => i.val < n).card =
        ∑ i ∈ w.val, (2 * m - 1 - i.val) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter]
      have hset : (Finset.range (2 * m)).filter (fun n => i.val < n) =
          Finset.Ico (i.val + 1) (2 * m) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hset, Nat.card_Ico]; omega
    rw [hswap, ← Finset.sum_add_distrib]
    have hconst : ∑ i ∈ w.val, (i.val + (2 * m - 1 - i.val)) = ∑ _i ∈ w.val, (2 * m - 1) :=
      Finset.sum_congr rfl fun i _ => by omega
    rw [hconst, Finset.sum_const, w.property, smul_eq_mul]
  have hex_lt : ∃ n ∈ Finset.range (2 * m),
      (v.val.filter fun i => i.val < n).card < (u.val.filter fun i => i.val < n).card := by
    by_contra hall
    push Not at hall
    have heq_n (n : ℕ) (hn : n ≤ 2 * m) :
        (v.val.filter fun i => i.val < n).card = (u.val.filter fun i => i.val < n).card := by
      by_cases hlt : n < 2 * m
      · exact le_antisymm ((Weight.prefixLE_iff u v).1 hle n)
          (hall n (Finset.mem_range.2 hlt))
      · have htop : n = 2 * m := by omega
        subst htop
        rw [Finset.filter_true_of_mem (fun i _ => i.isLt),
          Finset.filter_true_of_mem (fun i _ => i.isLt), v.property, u.property]
    apply hne; apply Subtype.ext; ext i
    have hstep (w : Weight m) :
        (w.val.filter fun x => x.val < i.val + 1).card =
          (w.val.filter fun x => x.val < i.val).card + if i ∈ w.val then 1 else 0 := by
      have hs : w.val.filter (fun x => x.val < i.val + 1) =
          (w.val.filter fun x => x.val < i.val) ∪ (if i ∈ w.val then {i} else ∅) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_union]
        by_cases hiw : i ∈ w.val
        · rw [ite_eq_left hiw, Finset.mem_singleton]
          constructor
          · rintro ⟨hxw, hlt⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h | h
            · exact Or.inl ⟨hxw, h⟩
            · exact Or.inr (Fin.ext h)
          · rintro (⟨hxw, hlt⟩ | rfl)
            · exact ⟨hxw, Nat.lt_succ_of_lt hlt⟩
            · exact ⟨hiw, Nat.lt_succ_self _⟩
        · simp only [ite_eq_right hiw, Finset.notMem_empty, or_false]
          refine ⟨fun ⟨hxw, hlt⟩ => ⟨hxw, lt_of_le_of_ne (Nat.le_of_lt_succ hlt)
            fun he => hiw (Fin.ext he ▸ hxw)⟩, fun ⟨hxw, hlt⟩ => ⟨hxw, Nat.lt_succ_of_lt hlt⟩⟩
      have hdisj : Disjoint (w.val.filter fun x => x.val < i.val)
          (if i ∈ w.val then {i} else ∅) := by
        split_ifs
        · rw [Finset.disjoint_singleton_right]; simp
        · exact Finset.disjoint_empty_right _
      rw [hs, Finset.card_union_of_disjoint hdisj]
      split_ifs <;> simp
    have h1 := heq_n (i.val + 1) i.isLt
    have h2 := heq_n i.val i.isLt.le
    rw [hstep v, hstep u, h2] at h1
    by_cases hiu : i ∈ u.val <;> by_cases hiv : i ∈ v.val <;> simp_all
  obtain ⟨n₀, hn₀, hlt₀⟩ := hex_lt
  have hlt_sum : ∑ n ∈ Finset.range (2 * m), (v.val.filter fun i => i.val < n).card <
      ∑ n ∈ Finset.range (2 * m), (u.val.filter fun i => i.val < n).card :=
    Finset.sum_lt_sum (fun n _ => (Weight.prefixLE_iff u v).1 hle n) ⟨n₀, hn₀, hlt₀⟩
  have hu := hident u
  have hv := hident v
  omega

/-- Projection from `ExtendedHom k a b` onto the surviving basis diagrams. -/
def survivingProj (k : Type) [Field k] {m : ℕ} (remaining : Set (Weight m)) (a b : Weight m) :
    ExtendedHom k a b →ₗ[k] (SurvivingDiagram remaining a b →₀ k) :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective

/-- **Maximal-label surviving product (`Brundan–Stroppel I, Theorem 4.4(iii), Corollary 4.5`)**:
for a maximal remaining weight `μ`, every pair `p` of surviving basis diagrams incident to `μ`
multiplies in the surviving quotient to `maximumBasisEquiv hμ maximum p` with coefficient `1`. -/
theorem survivingProj_projectedClosureComp_maximumBasisEquiv {m : ℕ} {R k : Type} [CommRing R]
    [Invertible (2 : R)] [Field k] [Algebra k R] {P : Pigments R}
    (hT : Transcendental k P.teeVal) (r : Matching (2 * m))
    {remaining : Set (Weight m)} {a b μ : Weight m}
    (hμ : μ ∈ remaining) (maximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank μ)
    (p : SurvivingDiagram remaining a μ × SurvivingDiagram remaining μ b) :
    survivingProj k remaining a b
      (projectedClosureComp hT r (Finsupp.single p.1.val 1) (Finsupp.single p.2.val 1)) =
      Finsupp.single ⟨(maximumBasisEquiv hμ maximum p).val,
        (maximumBasisEquiv hμ maximum p).property.symm ▸ hμ⟩ 1 := by
  classical
  have hp1 : p.1.val.val = μ := middle_eq_maximum_of_right maximum p.1
  have hp2 : p.2.val.val = μ := by
    by_contra h
    exact (not_lt_of_ge (maximum _ p.2.property))
      (CupDiagram.rank_lt_of_oriented_ne μ p.2.val.val p.2.val.property.1 (Ne.symm h))
  ext z
  change projectedClosureComp hT r (Finsupp.single p.1.val 1) (Finsupp.single p.2.val 1) z.val = _
  rw [Finsupp.single_apply]
  by_cases hz : z.val.val = μ
  · have hzeq : (⟨(maximumBasisEquiv hμ maximum p).val,
        (maximumBasisEquiv hμ maximum p).property.symm ▸ hμ⟩ :
        SurvivingDiagram remaining a b) = z :=
      Subtype.ext (Subtype.ext ((maximumBasisEquiv hμ maximum p).property.trans hz.symm))
    rw [ite_eq_left hzeq.symm]
    exact projectedClosureComp_same_middle_coeff_one hT r p.1.val p.2.val z.val hp1 hp2 hz
  · have hzne : (⟨(maximumBasisEquiv hμ maximum p).val,
        (maximumBasisEquiv hμ maximum p).property.symm ▸ hμ⟩ :
        SurvivingDiagram remaining a b) ≠ z := fun h =>
      hz ((congrArg (fun d : SurvivingDiagram remaining a b => d.val.val) h).symm.trans
        (maximumBasisEquiv hμ maximum p).property)
    rw [ite_eq_right (Ne.symm hzne)]
    by_contra hne
    have hle := (projectedClosureComp_single_prefixLE hT r p.1.val p.2.val z.val hne).1
    rw [hp1] at hle
    exact (not_lt_of_ge (maximum _ z.property))
      (Weight.rank_lt_of_prefixLE_ne hle (Ne.symm hz))

/-- The multiplication map `K e_μ ⊗_k e_μ K → K` in the surviving quotient for a maximal
remaining weight `μ` (Brundan–Stroppel I, Corollary 4.5). -/
def maximumMulMap {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
    {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching (2 * m))
    (remaining : Set (Weight m)) (a b μ : Weight m) :
    (SurvivingDiagram remaining a μ →₀ k) ⊗[k] (SurvivingDiagram remaining μ b →₀ k) →ₗ[k]
      (SurvivingDiagram remaining a b →₀ k) :=
  TensorProduct.lift <|
    (LinearMap.llcomp k _ _ _ (survivingProj k remaining a b) ∘ₗ
      (projectedClosureCompBilin hT r a μ b ∘ₗ Finsupp.lmapDomain k k Subtype.val)).compl₂
      (Finsupp.lmapDomain k k Subtype.val)

theorem maximumMulMap_tmul_single {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)]
    [Field k] [Algebra k R] {P : Pigments R} (hT : Transcendental k P.teeVal)
    (r : Matching (2 * m)) {remaining : Set (Weight m)} {a b μ : Weight m}
    (hμ : μ ∈ remaining) (maximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank μ)
    (d₁ : SurvivingDiagram remaining a μ) (d₂ : SurvivingDiagram remaining μ b) :
    maximumMulMap hT r remaining a b μ (Finsupp.single d₁ 1 ⊗ₜ[k] Finsupp.single d₂ 1) =
      Finsupp.single ⟨(maximumBasisEquiv hμ maximum (d₁, d₂)).val,
        (maximumBasisEquiv hμ maximum (d₁, d₂)).property.symm ▸ hμ⟩ 1 := by
  unfold maximumMulMap
  simp only [TensorProduct.lift.tmul, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.llcomp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  exact survivingProj_projectedClosureComp_maximumBasisEquiv hT r hμ maximum (d₁, d₂)

/-- **Injectivity of the deletion-ideal factorization (`Brundan–Stroppel I, Corollary 4.5`)**:
for a maximal remaining weight `μ`, the multiplication map `K e_μ ⊗_k e_μ K → K` in the
surviving quotient is injective. -/
theorem maximumMulMap_injective {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)]
    [Field k] [Algebra k R] {P : Pigments R} (hT : Transcendental k P.teeVal)
    (r : Matching (2 * m)) {remaining : Set (Weight m)} {a b μ : Weight m}
    (hμ : μ ∈ remaining) (maximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank μ) :
    Function.Injective (maximumMulMap hT r remaining a b μ) := by
  let B :=
    (Finsupp.basisSingleOne : Module.Basis (SurvivingDiagram remaining a μ) k _).tensorProduct
      (Finsupp.basisSingleOne : Module.Basis (SurvivingDiagram remaining μ b) k _)
  have hB (p : SurvivingDiagram remaining a μ × SurvivingDiagram remaining μ b) :
      maximumMulMap hT r remaining a b μ (B p) =
        Finsupp.single ⟨(maximumBasisEquiv hμ maximum p).val,
          (maximumBasisEquiv hμ maximum p).property.symm ▸ hμ⟩ 1 := by
    have hBp : B p = Finsupp.single p.1 (1 : k) ⊗ₜ[k] Finsupp.single p.2 (1 : k) := by
      rcases p with ⟨d₁, d₂⟩
      exact Module.Basis.tensorProduct_apply
        (Finsupp.basisSingleOne : Module.Basis (SurvivingDiagram remaining a μ) k _)
        (Finsupp.basisSingleOne : Module.Basis (SurvivingDiagram remaining μ b) k _) d₁ d₂
    rw [hBp]
    exact maximumMulMap_tmul_single hT r hμ maximum p.1 p.2
  have hinj : Function.Injective (fun p : SurvivingDiagram remaining a μ ×
      SurvivingDiagram remaining μ b =>
      (⟨(maximumBasisEquiv hμ maximum p).val,
        (maximumBasisEquiv hμ maximum p).property.symm ▸ hμ⟩ :
        SurvivingDiagram remaining a b)) := fun p₁ p₂ h =>
    (maximumBasisEquiv hμ maximum).injective
      (Subtype.ext (congrArg (fun x : SurvivingDiagram remaining a b => x.val) h))
  have hli : LinearIndependent k (fun p => maximumMulMap hT r remaining a b μ (B p)) := by
    simp_rw [hB]
    exact Finsupp.basisSingleOne.linearIndependent.comp _ hinj
  intro x y hxy
  have hx : maximumMulMap hT r remaining a b μ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [← B.linearCombination_repr (x - y), Finsupp.linearCombination_apply, map_finsuppSum] at hx
  have hzero : B.repr (x - y) = 0 :=
    linearIndependent_iff.1 hli (B.repr (x - y)) <| by
      rw [Finsupp.linearCombination_apply]
      simpa only [map_smul] using hx
  exact sub_eq_zero.1 (B.repr.injective (hzero.trans (map_zero _).symm))

/-- **Deletion-ideal factorization isomorphism (`Brundan–Stroppel I, Corollary 4.5`)**:
for a maximal remaining weight `μ`, multiplication induces a `k`-linear isomorphism
`(Surviving a μ →₀ k) ⊗_k (Surviving μ b →₀ k) ≃ₗ[k] ({d // d.val = μ} →₀ k)`. -/
def maximumMulEquiv {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
    {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching (2 * m))
    {remaining : Set (Weight m)} {a b μ : Weight m}
    (hμ : μ ∈ remaining) (maximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank μ) :
    (SurvivingDiagram remaining a μ →₀ k) ⊗[k] (SurvivingDiagram remaining μ b →₀ k) ≃ₗ[k]
      ({d : ExtendedHomDiagram a b // d.val = μ} →₀ k) :=
  let incl : {d : ExtendedHomDiagram a b // d.val = μ} → SurvivingDiagram remaining a b :=
    fun d => ⟨d.val, d.property.symm ▸ hμ⟩
  have hincl : Function.Injective incl := fun _ _ h =>
    Subtype.ext (congrArg (fun x : SurvivingDiagram remaining a b => x.val) h)
  let f : (SurvivingDiagram remaining a μ →₀ k) ⊗[k] (SurvivingDiagram remaining μ b →₀ k) →ₗ[k]
      ({d : ExtendedHomDiagram a b // d.val = μ} →₀ k) :=
    Finsupp.lcomapDomain incl hincl ∘ₗ maximumMulMap hT r remaining a b μ
  LinearEquiv.ofBijective f <| by
    classical
    let B :=
      (Finsupp.basisSingleOne : Module.Basis (SurvivingDiagram remaining a μ) k _).tensorProduct
        (Finsupp.basisSingleOne : Module.Basis (SurvivingDiagram remaining μ b) k _)
    have hfB (p : SurvivingDiagram remaining a μ × SurvivingDiagram remaining μ b) :
        f (B p) = Finsupp.single (maximumBasisEquiv hμ maximum p) 1 := by
      simp only [f, LinearMap.comp_apply]
      have hBp : B p = Finsupp.single p.1 (1 : k) ⊗ₜ[k] Finsupp.single p.2 (1 : k) := by
        rcases p with ⟨d₁, d₂⟩
        exact Module.Basis.tensorProduct_apply
          (Finsupp.basisSingleOne : Module.Basis (SurvivingDiagram remaining a μ) k _)
          (Finsupp.basisSingleOne : Module.Basis (SurvivingDiagram remaining μ b) k _) d₁ d₂
      have hB : maximumMulMap hT r remaining a b μ (B p) =
          Finsupp.single (incl (maximumBasisEquiv hμ maximum p)) 1 := by
        rw [hBp]
        exact maximumMulMap_tmul_single hT r hμ maximum p.1 p.2
      rw [hB]
      ext d
      simp only [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply, Finsupp.single_apply,
        hincl.eq_iff]
    constructor
    · intro x y hxy
      have hx : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
      rw [← B.linearCombination_repr (x - y), Finsupp.linearCombination_apply, map_finsuppSum] at hx
      have hli : LinearIndependent k (fun p => f (B p)) := by
        simp_rw [hfB]
        exact Finsupp.basisSingleOne.linearIndependent.comp _
          (maximumBasisEquiv hμ maximum).injective
      have hzero : B.repr (x - y) = 0 :=
        linearIndependent_iff.1 hli (B.repr (x - y)) <| by
          rw [Finsupp.linearCombination_apply]
          simpa only [map_smul] using hx
      exact sub_eq_zero.1 (B.repr.injective (hzero.trans (map_zero _).symm))
    · rw [← LinearMap.range_eq_top, eq_top_iff, ← Finsupp.basisSingleOne.span_eq, Submodule.span_le]
      rintro _ ⟨d, rfl⟩
      exact ⟨B ((maximumBasisEquiv hμ maximum).symm d), by rw [hfB, Equiv.apply_symm_apply]; rfl⟩

end MaximalProduct

end BrundanStroppel

end ExoticS4.Gl2
