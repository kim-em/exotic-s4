/-
Paper X, Lemma 11.4 (lines 7019–7063): general-`r` through-state bottom-layer classification,
disjoint-pair count, signed Euler character, and top-weight multiplicity one.
-/
import ExoticS4.Paper.Heart.ThroughStateCube

/-!
# General-`r` through-state bottom-layer classification and character (Lemma X:11.4)

`ExoticS4/Paper/Heart/ThroughStateCube.lean` checks the lowest-layer classification and signed
Euler count of Lemma X:11.4 on the transcribed `r = 4` table for `γ_(1,2)` over `γ_(-1,2)`,
and proves `euler_sign` and `throughChar_eq_S` for general `r`. This file generalizes the
combinatorial and character heart of Lemma X:11.4 (X 7019–7063) to **all `r : ℕ`** and **all
spanning-chord configurations**:

1. **1-manifold surgery step model and `c ≤ j`** (X 7019–7023):
   * `CircleCount`, `SurgeryKind`, `SurgeryStep`, `SurgeryTrace`: models all topological
     band-surgery transitions on a finite collection of contractible and essential circles.
   * `SurgeryStep.contractibles_le_succ`, `SurgeryTrace.contractibles_le`: every surgery
     increases the contractible count by at most `1`, so `j` surgeries from `r` parallel
     essential circles produce at most `j` contractible circles, with equality iff every step
     is a parallel merge or a contractible/mixed split.
2. **Chord-configuration cubes and bottom-layer classification** (X 7024–7037):
   * `ThroughSurgeryCube r ι`: a cube of resolutions on `r` parallel through circles with
     spanning chords in annuli `Fin (r - 1)` and optional non-spanning chords.
   * `ThroughSurgeryCube.contractibles_le`: `contractibles S ≤ S.card`.
   * `ThroughSurgeryCube.bottom_iff`: `contractibles S = S.card` iff `S` consists of spanning
     chords in pairwise disjoint adjacent pairs `{p, p + 1}` of through circles.
   * `ThroughSurgeryCube.remaining_through_count`: in any bottom-layer state with `i` pairs,
     precisely `r - 2 * i` essential circles remain.
3. **Disjoint-pair count, general signed Euler sum, and character of `∇(r)`** (X 7045–7053):
   * `disjointPairs r i`, `card_disjointPairs`: the `i`-element subsets of `Fin (r - 1)` with
     no consecutive elements have cardinality `(r - i).choose i`.
   * `ChordState r m`, `bottomStates r m`, `bottomStatesWithPairs r m i`: bottom-layer switch
     states for arbitrary positive spanning-chord multiplicities `m : Fin (r - 1) → ℕ`.
   * `euler_sum_bottomStatesWithPairs`: for every `i` and every `m` with `∀ p, 1 ≤ m p`, the
     signed sum over `bottomStatesWithPairs r m i` equals `(-1 : ℤ) ^ i * ((r - i).choose i : ℤ)`,
     independent of `m`, via `ExoticS4.PageTrace.ThroughState.euler_sign`.
   * `character_bottomStates`, `character_bottomStates_eq_S`: over any commutative ring `R`,
     the signed character equals `Polynomial.aeval v (ThroughState.throughChar r)` and hence
     the Chebyshev / standard-module character `S_r(v)` of `∇(r)`.
   * `ThroughSurgeryCube.euler_pairCount`, `ThroughSurgeryCube.bottom_character`: transport to
     any spanned `ThroughSurgeryCube r ι`.
4. **Top-weight multiplicity one and specialization to `r = 4`** (X 7054–7063):
   * `coeff_throughChar_self`, `coeff_throughChar_of_gt`, `coeff_throughChar_of_parity`,
     `natDegree_throughChar`, `monic_throughChar`, `natDegree_throughChar_sub_X_pow_lt`:
     `throughChar r` is monic of degree `r` with parity support, formalizing that `L(r)` occurs
     once in `∇(r)` and all remaining factors of `∇(r)/L(r)` have strictly smaller weight.
   * `gammaStackMultiplicity`, `gammaStackCube`: specialization to `r = 4`, `m = ![2, 2, 2]`,
     and verification that `ThroughStateCube.table` instantiates `ThroughSurgeryCube 4 (Fin 8)`,
     recovering `[1, -3, 1]` and `v ^ 4 - 3 * v ^ 2 + 1`.
-/

namespace ExoticS4.ThroughStateCharacter

open Polynomial
open ExoticS4.PageTrace

/-! ### 1. Combinatorial 1-manifold surgery model and `c ≤ j` (X 7019–7023) -/

/-- The circle counts of a state in a cube of resolutions: contractible circles and
non-contractible (essential or peripheral) circles. -/
@[ext]
structure CircleCount where
  /-- Number of contractible circles. -/
  contractibles : ℕ
  /-- Number of non-contractible circles. -/
  essentials : ℕ
  deriving DecidableEq

/-- The eight topological types of a single band surgery (merge or split) on a finite
collection of contractible (`C`) and non-contractible (`E`) circles on an oriented surface. -/
inductive SurgeryKind
  /-- Merge two contractible circles into one contractible circle (`CC → C`). -/
  | mergeContractibles
  /-- Merge a contractible and a non-contractible circle into one non-contractible (`CE → E`). -/
  | mergeMixed
  /-- Merge two non-contractible circles into one non-contractible circle (`EE → E`). -/
  | mergeEssentialsToEssential
  /-- Merge two parallel non-contractible circles into one contractible circle (`EE → C`). -/
  | mergeEssentialsToContractible
  /-- Split one contractible circle into two contractible circles (`C → CC`). -/
  | splitContractibleToContractibles
  /-- Split one contractible circle into two non-contractible circles (`C → EE`). -/
  | splitContractibleToEssentials
  /-- Split one non-contractible circle into a contractible and a non-contractible (`E → CE`). -/
  | splitEssentialToMixed
  /-- Split one non-contractible circle into two non-contractible circles (`E → EE`). -/
  | splitEssentialToEssentials
  deriving DecidableEq

/-- The transition relation `SurgeryStep k s s'` describing how a single band surgery of
kind `k` changes the circle counts from `s` to `s'`. -/
inductive SurgeryStep : SurgeryKind → CircleCount → CircleCount → Prop
  | mergeContractibles (c e : ℕ) :
      SurgeryStep .mergeContractibles ⟨c + 2, e⟩ ⟨c + 1, e⟩
  | mergeMixed (c e : ℕ) :
      SurgeryStep .mergeMixed ⟨c + 1, e + 1⟩ ⟨c, e + 1⟩
  | mergeEssentialsToEssential (c e : ℕ) :
      SurgeryStep .mergeEssentialsToEssential ⟨c, e + 2⟩ ⟨c, e + 1⟩
  | mergeEssentialsToContractible (c e : ℕ) :
      SurgeryStep .mergeEssentialsToContractible ⟨c, e + 2⟩ ⟨c + 1, e⟩
  | splitContractibleToContractibles (c e : ℕ) :
      SurgeryStep .splitContractibleToContractibles ⟨c + 1, e⟩ ⟨c + 2, e⟩
  | splitContractibleToEssentials (c e : ℕ) :
      SurgeryStep .splitContractibleToEssentials ⟨c + 1, e⟩ ⟨c, e + 2⟩
  | splitEssentialToMixed (c e : ℕ) :
      SurgeryStep .splitEssentialToMixed ⟨c, e + 1⟩ ⟨c + 1, e + 1⟩
  | splitEssentialToEssentials (c e : ℕ) :
      SurgeryStep .splitEssentialToEssentials ⟨c, e + 1⟩ ⟨c, e + 2⟩

/-- A surgery step increases the number of contractible circles by at most `1` (X 7019–7020). -/
theorem SurgeryStep.contractibles_le_succ {k : SurgeryKind} {s s' : CircleCount}
    (h : SurgeryStep k s s') : s'.contractibles ≤ s.contractibles + 1 := by
  cases h <;> dsimp <;> omega

/-- A surgery step increases the number of contractible circles by `1` iff it merges two
parallel essentials into a contractible circle or splits off a contractible circle. -/
theorem SurgeryStep.contractibles_eq_succ_iff {k : SurgeryKind} {s s' : CircleCount}
    (h : SurgeryStep k s s') :
    s'.contractibles = s.contractibles + 1 ↔
      k = .mergeEssentialsToContractible ∨
      k = .splitContractibleToContractibles ∨
      k = .splitEssentialToMixed := by
  cases h <;> simp <;> omega

/-- A finite sequence of surgeries from `s₀` to `s₁` labeled by the list `ks` of surgery kinds. -/
inductive SurgeryTrace : List SurgeryKind → CircleCount → CircleCount → Prop
  | nil (s : CircleCount) : SurgeryTrace [] s s
  | cons {k : SurgeryKind} {ks : List SurgeryKind} {s₀ s₁ s₂ : CircleCount} :
      SurgeryStep k s₀ s₁ → SurgeryTrace ks s₁ s₂ → SurgeryTrace (k :: ks) s₀ s₂

/-- After `ks.length` surgeries, the number of contractible circles increases by at most
`ks.length` (X 7019–7020). -/
theorem SurgeryTrace.contractibles_le {ks : List SurgeryKind} {s₀ s₁ : CircleCount}
    (h : SurgeryTrace ks s₀ s₁) : s₁.contractibles ≤ s₀.contractibles + ks.length := by
  induction h with
  | nil => simp
  | cons hstep _ ih =>
    have h1 := hstep.contractibles_le_succ
    simp only [List.length_cons]
    omega

/-- Starting from `r` parallel essential circles (`0` contractibles), `j` surgeries produce at
most `j` contractible circles (X 7019–7020). -/
theorem SurgeryTrace.contractibles_le_length {r : ℕ} {ks : List SurgeryKind} {s : CircleCount}
    (h : SurgeryTrace ks ⟨0, r⟩ s) : s.contractibles ≤ ks.length := by
  simpa using h.contractibles_le

/-- Equality `s.contractibles = ks.length` holds iff every step along the trace increases the
contractible count by `1`. -/
theorem SurgeryTrace.contractibles_eq_iff {ks : List SurgeryKind} {s₀ s₁ : CircleCount}
    (h : SurgeryTrace ks s₀ s₁) :
    s₁.contractibles = s₀.contractibles + ks.length ↔
      ∀ k ∈ ks, k = .mergeEssentialsToContractible ∨
        k = .splitContractibleToContractibles ∨
        k = .splitEssentialToMixed := by
  induction h with
  | nil => simp
  | @cons k ks s₀ s₁ s₂ hstep hrest ih =>
    have h1 := hstep.contractibles_le_succ
    have h2 := hrest.contractibles_le
    simp only [List.length_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro heq
      have hs1 : s₁.contractibles = s₀.contractibles + 1 := by omega
      have hs2 : s₂.contractibles = s₁.contractibles + ks.length := by omega
      exact ⟨(hstep.contractibles_eq_succ_iff).1 hs1, ih.1 hs2⟩
    · rintro ⟨hk, hks⟩
      have hs1 := (hstep.contractibles_eq_succ_iff).2 hk
      have hs2 := ih.2 hks
      omega

/-- Along a bottom-layer trace consisting solely of parallel merges and contractible splits,
the remaining essential count is `r - 2 * (# parallel merges)`. -/
theorem SurgeryTrace.essentials_of_parallel_and_split {r : ℕ} {ks : List SurgeryKind}
    {s : CircleCount} (h : SurgeryTrace ks ⟨0, r⟩ s)
    (hks : ∀ k ∈ ks, k = .mergeEssentialsToContractible ∨
      k = .splitContractibleToContractibles) :
    s.essentials + 2 * ks.count .mergeEssentialsToContractible = r := by
  have aux : ∀ {ks : List SurgeryKind} {s₀ s : CircleCount}, SurgeryTrace ks s₀ s →
      (∀ k ∈ ks, k = .mergeEssentialsToContractible ∨ k = .splitContractibleToContractibles) →
      s.essentials + 2 * ks.count .mergeEssentialsToContractible = s₀.essentials := by
    intro ks s₀ s ht
    induction ht with
    | nil => simp
    | @cons k ks s₀ s₁ s₂ hstep _ ih =>
      intro hmem
      have hrest := ih fun k' hk' => hmem k' (List.mem_cons_of_mem k hk')
      rcases hmem k (List.mem_cons_self ..) with rfl | rfl
      · cases hstep
        simp only [List.count_cons_self] at *
        omega
      · cases hstep
        simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero] at *
        omega
  exact aux h hks

/-! ### 2. Chord-configuration cubes and bottom-layer classification (X 7024–7037) -/

/-- A subset `P ⊆ Fin (r - 1)` of annuli selects pairwise disjoint adjacent pairs `{p, p + 1}`
of the `r` parallel through circles iff `P` contains no two consecutive indices `p` and `p + 1`. -/
def IsDisjointPairs {r : ℕ} (P : Finset (Fin (r - 1))) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p.val + 1 ≠ q.val

instance instDecidableIsDisjointPairs {r : ℕ} (P : Finset (Fin (r - 1))) :
    Decidable (IsDisjointPairs P) := by
  unfold IsDisjointPairs
  infer_instance

/-- A cube of resolutions on `r` parallel essential through circles with crossing set `ι`.
Each crossing `e : ι` is either a spanning chord across annulus `p : Fin (r - 1)` (between
parallel circles `p` and `p + 1`) or a non-spanning chord (`none`). The axioms encode only:
* the all-through state `∅` (`0` contractibles, `r` essential circles),
* the universal 1-surgery transition law (`SurgeryStep`),
* the 1-chord non-spanning obstruction and 2-chord adjacent-annulus obstruction, and
* the local effect of adding a spanning chord in a disjoint adjacent pair. -/
structure ThroughSurgeryCube (r : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The annulus between parallels `p` and `p + 1` spanned by crossing `e`, if any. -/
  annulus : ι → Option (Fin (r - 1))
  /-- Number of contractible circles in the switched state `S`. -/
  contractibles : Finset ι → ℕ
  /-- Number of non-contractible circles in the switched state `S`. -/
  essentials : Finset ι → ℕ
  /-- The all-through state has no contractible circles. -/
  contractibles_empty : contractibles ∅ = 0
  /-- The all-through state has `r` parallel essential circles. -/
  essentials_empty : essentials ∅ = r
  /-- Every single switch performs a topological 1-manifold surgery step. -/
  step_exists : ∀ (S : Finset ι) (e : ι), e ∉ S →
    ∃ k : SurgeryKind, SurgeryStep k ⟨contractibles S, essentials S⟩
      ⟨contractibles (insert e S), essentials (insert e S)⟩
  /-- Switching a single non-spanning chord produces no contractible circle (X 7024–7026). -/
  contractibles_singleton_none : ∀ e : ι, annulus e = none → contractibles {e} = 0
  /-- Switching two chords in adjacent annuli produces fewer than `2` contractible circles
  (X 7027–7030). -/
  contractibles_pair_adjacent : ∀ (e₁ e₂ : ι) (p q : Fin (r - 1)),
    annulus e₁ = some p → annulus e₂ = some q → p.val + 1 = q.val →
    contractibles {e₁, e₂} < 2
  /-- Switching a chord in an admissible state while remaining admissible increases the
  contractible count by `1` (X 7030–7034). -/
  contractibles_insert_admissible : ∀ (S : Finset ι) (e : ι), e ∉ S →
    (∀ x ∈ insert e S, (annulus x).isSome) →
    (∀ x ∈ insert e S, ∀ y ∈ insert e S, ∀ p q : Fin (r - 1),
      annulus x = some p → annulus y = some q → p.val + 1 ≠ q.val) →
    contractibles (insert e S) = contractibles S + 1
  /-- The first switched chord in a new disjoint annulus merges its two parallel circles into
  a contractible circle, removing `2` essential circles (X 7030–7035). -/
  essentials_insert_new : ∀ (S : Finset ι) (e : ι) (p : Fin (r - 1)), e ∉ S →
    annulus e = some p →
    (∀ x ∈ insert e S, (annulus x).isSome) →
    (∀ x ∈ insert e S, ∀ y ∈ insert e S, ∀ p' q' : Fin (r - 1),
      annulus x = some p' → annulus y = some q' → p'.val + 1 ≠ q'.val) →
    (∀ x ∈ S, annulus x ≠ some p) →
    essentials (insert e S) + 2 = essentials S
  /-- Any subsequent switched chord in an already-used disjoint annulus splits a contractible
  circle, leaving the essential count unchanged (X 7032–7035). -/
  essentials_insert_used : ∀ (S : Finset ι) (e : ι) (p : Fin (r - 1)), e ∉ S →
    annulus e = some p →
    (∀ x ∈ insert e S, (annulus x).isSome) →
    (∀ x ∈ insert e S, ∀ y ∈ insert e S, ∀ p' q' : Fin (r - 1),
      annulus x = some p' → annulus y = some q' → p'.val + 1 ≠ q'.val) →
    (∃ x ∈ S, annulus x = some p) →
    essentials (insert e S) = essentials S

namespace ThroughSurgeryCube

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (C : ThroughSurgeryCube r ι)

/-- The set of annuli containing at least one switched chord in state `S`. -/
def usedAnnuli (S : Finset ι) : Finset (Fin (r - 1)) :=
  Finset.univ.filter fun p => ∃ e ∈ S, C.annulus e = some p

/-- A state `S` is admissible (bottom-layer) iff every switched chord spans an annulus and
no two switched chords span adjacent annuli (X 7024–7035). -/
def IsAdmissible (S : Finset ι) : Prop :=
  (∀ e ∈ S, (C.annulus e).isSome) ∧ IsDisjointPairs (C.usedAnnuli S)

instance instDecidableIsAdmissible (S : Finset ι) : Decidable (C.IsAdmissible S) := by
  unfold IsAdmissible
  infer_instance

theorem mem_usedAnnuli {S : Finset ι} {p : Fin (r - 1)} :
    p ∈ C.usedAnnuli S ↔ ∃ e ∈ S, C.annulus e = some p := by
  simp [usedAnnuli]

theorem usedAnnuli_empty : C.usedAnnuli ∅ = ∅ := by
  ext p
  simp [mem_usedAnnuli]

theorem usedAnnuli_insert {S : Finset ι} {e : ι} {p : Fin (r - 1)} (hp : C.annulus e = some p) :
    C.usedAnnuli (insert e S) = insert p (C.usedAnnuli S) := by
  ext q
  simp only [mem_usedAnnuli, Finset.mem_insert]
  constructor
  · rintro ⟨x, rfl | hx, hxq⟩
    · left
      rw [hp] at hxq
      exact Option.some.inj hxq.symm
    · exact Or.inr ⟨x, hx, hxq⟩
  · rintro (rfl | ⟨x, hx, hxq⟩)
    · exact ⟨e, Or.inl rfl, hp⟩
    · exact ⟨x, Or.inr hx, hxq⟩

theorem isAdmissible_subset {T S : Finset ι} (hTS : T ⊆ S) (hS : C.IsAdmissible S) :
    C.IsAdmissible T := by
  refine ⟨fun e he => hS.1 e (hTS he), fun p hp q hq => hS.2 p ?_ q ?_⟩
  · rcases (C.mem_usedAnnuli).1 hp with ⟨e, he, hep⟩
    exact (C.mem_usedAnnuli).2 ⟨e, hTS he, hep⟩
  · rcases (C.mem_usedAnnuli).1 hq with ⟨e, he, heq⟩
    exact (C.mem_usedAnnuli).2 ⟨e, hTS he, heq⟩

theorem contractibles_insert_le (S : Finset ι) (e : ι) (he : e ∉ S) :
    C.contractibles (insert e S) ≤ C.contractibles S + 1 := by
  obtain ⟨k, hk⟩ := C.step_exists S e he
  exact hk.contractibles_le_succ

/-- Adding a finite set of switches `S \ T` to a state `T` adds at most `(S \ T).card`
contractible circles. -/
theorem contractibles_le_of_subset {T S : Finset ι} (hTS : T ⊆ S) :
    C.contractibles S ≤ C.contractibles T + (S \ T).card := by
  have haux : ∀ D : Finset ι, Disjoint T D →
      C.contractibles (T ∪ D) ≤ C.contractibles T + D.card := by
    intro D
    induction D using Finset.induction with
    | empty =>
      intro _
      simp
    | @insert e D heD ih =>
      intro hdisj
      have hdisj' : Disjoint T D :=
        Disjoint.mono_right (Finset.subset_insert e D) hdisj
      have heT : e ∉ T :=
        Finset.disjoint_right.1 hdisj (Finset.mem_insert_self e D)
      have heTD : e ∉ T ∪ D := by simp [heT, heD]
      have h1 := C.contractibles_insert_le (T ∪ D) e heTD
      have h2 := ih hdisj'
      rw [Finset.union_insert]
      rw [Finset.card_insert_of_notMem heD]
      omega
  have h := haux (S \ T) disjoint_sdiff_self_right
  rwa [Finset.union_sdiff_of_subset hTS] at h

/-- **General `c ≤ j` bound** (X 7019–7020): after `S.card` surgeries from the all-through
state, there are at most `S.card` contractible circles. -/
theorem contractibles_le (S : Finset ι) : C.contractibles S ≤ S.card := by
  have h := C.contractibles_le_of_subset (Finset.empty_subset S)
  rw [C.contractibles_empty, Finset.sdiff_empty, zero_add] at h
  exact h

/-- **General bottom-layer classification** (X 7024–7035): a state `S` achieves the maximal
contractible count `C.contractibles S = S.card` iff `S` consists of spanning chords in
pairwise disjoint adjacent pairs of through circles. -/
theorem bottom_iff (S : Finset ι) : C.contractibles S = S.card ↔ C.IsAdmissible S := by
  constructor
  · intro heq
    refine ⟨?_, ?_⟩
    · intro e he
      cases hne : C.annulus e with
      | some p => simp
      | none =>
        have hsub : {e} ⊆ S := Finset.singleton_subset_iff.2 he
        have hle := C.contractibles_le_of_subset hsub
        rw [C.contractibles_singleton_none e hne, zero_add, Finset.card_sdiff_of_subset hsub,
          Finset.card_singleton] at hle
        have hpos : 1 ≤ S.card := Finset.one_le_card.2 ⟨e, he⟩
        omega
    · intro p hp q hq hpq
      rcases (C.mem_usedAnnuli).1 hp with ⟨e₁, he₁, hep⟩
      rcases (C.mem_usedAnnuli).1 hq with ⟨e₂, he₂, heq'⟩
      have hne : e₁ ≠ e₂ := by
        intro h
        subst h
        rw [hep] at heq'
        have := Option.some.inj heq'
        omega
      have hsub : ({e₁, e₂} : Finset ι) ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact he₁
        · rw [Finset.mem_singleton.1 hx]
          exact he₂
      have hle := C.contractibles_le_of_subset hsub
      have hlt := C.contractibles_pair_adjacent e₁ e₂ p q hep heq' hpq
      have hcard2 : ({e₁, e₂} : Finset ι).card = 2 := Finset.card_pair hne
      rw [Finset.card_sdiff_of_subset hsub, hcard2] at hle
      have h2le : 2 ≤ S.card := by
        calc 2 = ({e₁, e₂} : Finset ι).card := hcard2.symm
          _ ≤ S.card := Finset.card_le_card hsub
      omega
  · intro hadm
    induction S using Finset.induction with
    | empty =>
      simp [C.contractibles_empty]
    | @insert e S heS ih =>
      have hadmS : C.IsAdmissible S := C.isAdmissible_subset (Finset.subset_insert e S) hadm
      have hnoAdj : ∀ x ∈ insert e S, ∀ y ∈ insert e S, ∀ p q : Fin (r - 1),
          C.annulus x = some p → C.annulus y = some q → p.val + 1 ≠ q.val := by
        intro x hx y hy p q hxp hyq
        exact hadm.2 p ((C.mem_usedAnnuli).2 ⟨x, hx, hxp⟩) q ((C.mem_usedAnnuli).2 ⟨y, hy, hyq⟩)
      rw [C.contractibles_insert_admissible S e heS hadm.1 hnoAdj, ih hadmS,
        Finset.card_insert_of_notMem heS]

/-- In a bottom-layer state `S`, the remaining essential circles and the `2 * |usedAnnuli S|`
matched through circles account for all `r` parallels (X 7034–7037). -/
theorem essentials_add_two_mul_usedAnnuli (S : Finset ι) (hS : C.IsAdmissible S) :
    C.essentials S + 2 * (C.usedAnnuli S).card = r := by
  induction S using Finset.induction with
  | empty =>
    simp [C.essentials_empty, C.usedAnnuli_empty]
  | @insert e S heS ih =>
    have hS' : C.IsAdmissible S := C.isAdmissible_subset (Finset.subset_insert e S) hS
    have heSome : (C.annulus e).isSome := hS.1 e (Finset.mem_insert_self e S)
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 heSome
    have hnoAdj : ∀ x ∈ insert e S, ∀ y ∈ insert e S, ∀ p' q' : Fin (r - 1),
        C.annulus x = some p' → C.annulus y = some q' → p'.val + 1 ≠ q'.val := by
      intro x hx y hy p' q' hxp hyq
      exact hS.2 p' ((C.mem_usedAnnuli).2 ⟨x, hx, hxp⟩) q' ((C.mem_usedAnnuli).2 ⟨y, hy, hyq⟩)
    have hih := ih hS'
    rw [C.usedAnnuli_insert hp]
    by_cases hpS : p ∈ C.usedAnnuli S
    · rw [Finset.insert_eq_of_mem hpS]
      have hused := C.essentials_insert_used S e p heS hp hS.1 hnoAdj ((C.mem_usedAnnuli).1 hpS)
      omega
    · rw [Finset.card_insert_of_notMem hpS]
      have hnew := C.essentials_insert_new S e p heS hp hS.1 hnoAdj
        (fun x hx hxp => hpS ((C.mem_usedAnnuli).2 ⟨x, hx, hxp⟩))
      omega

/-- **Remaining through-circle count** (X 7034–7037): in any admissible (bottom-layer) state
`S` with `i` disjoint adjacent pairs, the remaining essential circles are precisely the
`r - 2 * i` unmatched through circles. -/
theorem remaining_through_count (S : Finset ι) (hS : C.IsAdmissible S) :
    C.essentials S = r - 2 * (C.usedAnnuli S).card := by
  have h := C.essentials_add_two_mul_usedAnnuli S hS
  omega

end ThroughSurgeryCube

/-! ### 3. Disjoint-pair count, general signed Euler sum, and character (X 7045–7053) -/

/-- The `i`-element subsets `P ⊆ Fin (r - 1)` containing no two consecutive indices,
corresponding to `i` disjoint adjacent pairs of `r` parallel through circles. -/
def disjointPairs (r i : ℕ) : Finset (Finset (Fin (r - 1))) :=
  Finset.univ.filter fun P => P.card = i ∧ IsDisjointPairs P

theorem mem_disjointPairs {r i : ℕ} {P : Finset (Fin (r - 1))} :
    P ∈ disjointPairs r i ↔ P.card = i ∧ IsDisjointPairs P := by
  simp [disjointPairs]

theorem card_disjointPairs_zero_right (r : ℕ) : (disjointPairs r 0).card = 1 := by
  have h : disjointPairs r 0 = {∅} := by
    ext P
    simp only [mem_disjointPairs, Finset.card_eq_zero, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  rw [h, Finset.card_singleton]

private theorem isDisjointPairs_map_castSucc {n : ℕ} {P : Finset (Fin n)} :
    IsDisjointPairs (r := n + 2) (P.map Fin.castSuccEmb) ↔ IsDisjointPairs (r := n + 1) P := by
  unfold IsDisjointPairs
  simp

private theorem card_disjointPairs_add_three (r i : ℕ) :
    (disjointPairs (r + 3) (i + 1)).card =
      (disjointPairs (r + 2) (i + 1)).card + (disjointPairs (r + 1) i).card := by
  let last : Fin (r + 2) := Fin.last (r + 1)
  let emb1 : Fin (r + 1) ↪ Fin (r + 2) := Fin.castSuccEmb
  let emb2 : Fin r ↪ Fin (r + 2) := Fin.castSuccEmb.trans Fin.castSuccEmb
  let withoutLast : Finset (Finset (Fin (r + 2))) :=
    (disjointPairs (r + 2) (i + 1)).image (Finset.map emb1)
  let withLast : Finset (Finset (Fin (r + 2))) :=
    (disjointPairs (r + 1) i).image fun P => insert last (P.map emb2)
  have hpart : disjointPairs (r + 3) (i + 1) = withoutLast ∪ withLast := by
    ext P
    rw [mem_disjointPairs]
    simp only [Finset.mem_union, Finset.mem_image, withoutLast, withLast]
    constructor
    · rintro ⟨hcard, hdisj⟩
      by_cases hlast : last ∈ P
      · right
        have hprev : (⟨r, by omega⟩ : Fin (r + 2)) ∉ P := by
          intro hmem
          exact hdisj ⟨r, by omega⟩ hmem last hlast (by simp [last])
        let Q : Finset (Fin r) := Finset.univ.filter fun x => emb2 x ∈ P
        refine ⟨Q, mem_disjointPairs.2 ⟨?_, ?_⟩, ?_⟩
        · have hmap : P.erase last = Q.map emb2 := by
            ext y
            simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, Q]
            constructor
            · rintro ⟨hne, hyP⟩
              have hlt : y.val < r := by
                have hy1 : y.val ≠ r + 1 := fun h => hne (Fin.ext h)
                have hy2 : y.val ≠ r := fun h => hprev (by
                  have hEq : (⟨r, by omega⟩ : Fin (r + 2)) = y := Fin.ext h.symm
                  rwa [hEq])
                omega
              have hEq : emb2 ⟨y.val, hlt⟩ = y := Fin.ext rfl
              exact ⟨⟨y.val, hlt⟩, by rwa [hEq], hEq⟩
            · rintro ⟨x, hxP, rfl⟩
              refine ⟨?_, hxP⟩
              intro h
              have := congrArg Fin.val h
              simp [emb2, last] at this
              omega
          have hcardErase : (P.erase last).card = i := by
            rw [Finset.card_erase_of_mem hlast, hcard]
            omega
          rw [hmap, Finset.card_map] at hcardErase
          exact hcardErase
        · intro p hp q hq hpq
          have hpP : emb2 p ∈ P := (Finset.mem_filter.1 hp).2
          have hqP : emb2 q ∈ P := (Finset.mem_filter.1 hq).2
          exact hdisj (emb2 p) hpP (emb2 q) hqP (by simpa [emb2] using hpq)
        · ext y
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Q]
          constructor
          · rintro (rfl | ⟨x, hxP, rfl⟩)
            · exact hlast
            · exact hxP
          · intro hyP
            by_cases hyl : y = last
            · exact Or.inl hyl
            · right
              have hlt : y.val < r := by
                have hy1 : y.val ≠ r + 1 := fun h => hyl (Fin.ext h)
                have hy2 : y.val ≠ r := fun h => hprev (by
                  have hEq : (⟨r, by omega⟩ : Fin (r + 2)) = y := Fin.ext h.symm
                  rwa [hEq])
                omega
              have hEq : emb2 ⟨y.val, hlt⟩ = y := Fin.ext rfl
              exact ⟨⟨y.val, hlt⟩, by rwa [hEq], hEq⟩
      · left
        let Q : Finset (Fin (r + 1)) := Finset.univ.filter fun x => emb1 x ∈ P
        have hmap : P = Q.map emb1 := by
          ext y
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Q]
          constructor
          · intro hyP
            have hlt : y.val < r + 1 := by
              have hy1 : y.val ≠ r + 1 := fun h => hlast (by
                have hEq : last = y := Fin.ext h.symm
                rwa [hEq])
              omega
            have hEq : emb1 ⟨y.val, hlt⟩ = y := Fin.ext rfl
            exact ⟨⟨y.val, hlt⟩, by rwa [hEq], hEq⟩
          · rintro ⟨x, hxP, rfl⟩
            exact hxP
        refine ⟨Q, mem_disjointPairs.2 ⟨?_, ?_⟩, hmap.symm⟩
        · rw [hmap, Finset.card_map] at hcard
          exact hcard
        · rwa [hmap, isDisjointPairs_map_castSucc] at hdisj
    · rintro (⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩)
      · rcases mem_disjointPairs.1 hQ with ⟨hcard, hdisj⟩
        exact ⟨by simpa using hcard, isDisjointPairs_map_castSucc.2 hdisj⟩
      · rcases mem_disjointPairs.1 hQ with ⟨hcard, hdisj⟩
        have hnotmem : last ∉ Q.map emb2 := by
          simp only [Finset.mem_map]
          rintro ⟨x, _, hx⟩
          have := congrArg Fin.val hx
          simp [emb2, last] at this
          omega
        refine ⟨by rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map, hcard], ?_⟩
        intro p hp q hq
        rcases Finset.mem_insert.1 hp with rfl | hp' <;>
          rcases Finset.mem_insert.1 hq with rfl | hq'
        · simp [last]
        · rcases Finset.mem_map.1 hq' with ⟨y, _, rfl⟩
          simp [emb2, last]
          omega
        · rcases Finset.mem_map.1 hp' with ⟨x, _, rfl⟩
          simp [emb2, last]
          omega
        · rcases Finset.mem_map.1 hp' with ⟨x, hx, rfl⟩
          rcases Finset.mem_map.1 hq' with ⟨y, hy, rfl⟩
          simpa [emb2] using hdisj x hx y hy
  have hdisjSets : Disjoint withoutLast withLast := by
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    rcases Finset.mem_image.1 hP1 with ⟨Q1, _, rfl⟩
    rcases Finset.mem_image.1 hP2 with ⟨Q2, _, hEq⟩
    have hmem : last ∈ Q1.map emb1 := by
      rw [← hEq]
      exact Finset.mem_insert_self last _
    rcases Finset.mem_map.1 hmem with ⟨x, _, hx⟩
    have := congrArg Fin.val hx
    simp [emb1, last] at this
    omega
  have hinj1 : Function.Injective (Finset.map emb1) := Finset.map_injective emb1
  have hinj2 :
      Function.Injective (fun P : Finset (Fin (r + 1 - 1)) => insert last (P.map emb2)) := by
    intro P₁ P₂ hEq
    have h1 : last ∉ P₁.map emb2 := by
      simp only [Finset.mem_map]
      rintro ⟨x, _, hx⟩
      have := congrArg Fin.val hx
      simp [emb2, last] at this
      omega
    have h2 : last ∉ P₂.map emb2 := by
      simp only [Finset.mem_map]
      rintro ⟨x, _, hx⟩
      have := congrArg Fin.val hx
      simp [emb2, last] at this
      omega
    have herase := congrArg (fun S => S.erase last) hEq
    simp only [Finset.erase_insert h1, Finset.erase_insert h2] at herase
    exact Finset.map_injective emb2 herase
  rw [hpart, Finset.card_union_of_disjoint hdisjSets]
  dsimp only [withoutLast, withLast]
  rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]

/-- **Exact count of disjoint adjacent pairs** (X 7047–7049): for all `r i : ℕ`, the number of
ways to choose `i` disjoint adjacent pairs among `r` parallel through circles is
`(r - i).choose i`. -/
theorem card_disjointPairs (r i : ℕ) : (disjointPairs r i).card = (r - i).choose i := by
  induction r using Nat.strong_induction_on generalizing i with
  | ind r ih =>
    cases i with
    | zero =>
      rw [card_disjointPairs_zero_right]
      simp
    | succ i =>
      match r with
      | 0 =>
        have hempty : disjointPairs 0 (i + 1) = ∅ := by
          ext P
          simp only [mem_disjointPairs, Finset.notMem_empty, iff_false, not_and]
          intro hcard
          have hP : P = ∅ := Finset.eq_empty_of_forall_notMem fun x _ => absurd x.isLt (by omega)
          rw [hP, Finset.card_empty] at hcard
          omega
        simp [hempty]
      | 1 =>
        have hempty : disjointPairs 1 (i + 1) = ∅ := by
          ext P
          simp only [mem_disjointPairs, Finset.notMem_empty, iff_false, not_and]
          intro hcard
          have hP : P = ∅ := Finset.eq_empty_of_forall_notMem fun x _ => absurd x.isLt (by omega)
          rw [hP, Finset.card_empty] at hcard
          omega
        simp [hempty]
      | 2 =>
        cases i with
        | zero =>
          have h1 : disjointPairs 2 1 = {{0}} := by
            ext P
            simp only [mem_disjointPairs, Finset.mem_singleton]
            constructor
            · rintro ⟨hcard, _⟩
              obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hcard
              fin_cases x
              rfl
            · rintro rfl
              exact ⟨rfl, fun p hp q hq => by simp_all⟩
          rw [h1, Finset.card_singleton]
          rfl
        | succ i =>
          have hempty : disjointPairs 2 (i + 2) = ∅ := by
            ext P
            simp only [mem_disjointPairs, Finset.notMem_empty, iff_false, not_and]
            intro hcard
            have hle : P.card ≤ 1 := by simpa using Finset.card_le_univ P
            omega
          rw [hempty, Finset.card_empty]
          symm
          exact Nat.choose_eq_zero_of_lt (by omega)
      | r + 3 =>
        rw [card_disjointPairs_add_three, ih (r + 2) (by omega), ih (r + 1) (by omega)]
        by_cases hle : i + 1 ≤ r + 2
        · have e1 : r + 3 - (i + 1) = (r + 1 - i) + 1 := by omega
          have e2 : r + 2 - (i + 1) = r + 1 - i := by omega
          rw [e1, e2, Nat.choose_succ_succ, add_comm]
        · have e1 : r + 3 - (i + 1) = 0 := by omega
          have e2 : r + 2 - (i + 1) = 0 := by omega
          have e3 : r + 1 - i = 0 := by omega
          rw [e1, e2, e3, Nat.choose_zero_succ, Nat.choose_eq_zero_of_lt (by omega)]

/-- Any `P ∈ disjointPairs r i` satisfies `2 * i ≤ r`. -/
theorem two_mul_le_of_mem_disjointPairs {r i : ℕ} {P : Finset (Fin (r - 1))}
    (hP : P ∈ disjointPairs r i) : 2 * i ≤ r := by
  have hpos : 0 < (disjointPairs r i).card := Finset.card_pos.2 ⟨P, hP⟩
  rw [card_disjointPairs] at hpos
  have hle : i ≤ r - i := by
    by_contra hlt
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt)] at hpos
    omega
  omega

/-- A spanning-chord switch state on `r` parallel through circles with `m p` available spanning
chords in each annulus `p : Fin (r - 1)`. -/
@[ext]
structure ChordState (r : ℕ) (m : Fin (r - 1) → ℕ) where
  /-- For each annulus `p`, the subset of switched spanning chords in `Fin (m p)`. -/
  chords : ∀ p : Fin (r - 1), Finset (Fin (m p))
  deriving DecidableEq

/-- Equivalence between `ChordState r m` and the dependent function space of chord subsets. -/
def chordStateEquiv (r : ℕ) (m : Fin (r - 1) → ℕ) :
    ChordState r m ≃ (∀ p : Fin (r - 1), Finset (Fin (m p))) where
  toFun := ChordState.chords
  invFun := ChordState.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeChordState (r : ℕ) (m : Fin (r - 1) → ℕ) : Fintype (ChordState r m) :=
  Fintype.ofEquiv _ (chordStateEquiv r m).symm

namespace ChordState

variable {r : ℕ} {m : Fin (r - 1) → ℕ} (s : ChordState r m)

/-- The set of annuli in which `s` has at least one switched spanning chord. -/
def usedAnnuli : Finset (Fin (r - 1)) :=
  Finset.univ.filter fun p => (s.chords p).Nonempty

/-- The number of disjoint adjacent pairs of through circles joined by `s`. -/
def pairCount : ℕ := s.usedAnnuli.card

/-- The total number of switched chords in `s`. -/
def switchCount : ℕ := ∑ p : Fin (r - 1), (s.chords p).card

theorem mem_usedAnnuli {p : Fin (r - 1)} : p ∈ s.usedAnnuli ↔ (s.chords p).Nonempty := by
  simp [usedAnnuli]

end ChordState

/-- All nonempty subsets of `Fin k`. -/
def nonemptySubsets (k : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.filter Finset.Nonempty

/-- The lowest-layer switch states for `r` parallel circles with spanning-chord multiplicities
`m`: states whose used annuli form pairwise disjoint adjacent pairs. -/
def bottomStates (r : ℕ) (m : Fin (r - 1) → ℕ) : Finset (ChordState r m) :=
  Finset.univ.filter fun s => IsDisjointPairs s.usedAnnuli

/-- The lowest-layer switch states joining exactly `i` disjoint adjacent pairs. -/
def bottomStatesWithPairs (r : ℕ) (m : Fin (r - 1) → ℕ) (i : ℕ) : Finset (ChordState r m) :=
  (bottomStates r m).filter fun s => s.pairCount = i

/-- The switch states whose used annuli are precisely `P`. -/
def statesWithAnnuli (r : ℕ) (m : Fin (r - 1) → ℕ) (P : Finset (Fin (r - 1))) :
    Finset (ChordState r m) :=
  Finset.univ.filter fun s => s.usedAnnuli = P

theorem mem_bottomStates {r : ℕ} {m : Fin (r - 1) → ℕ} {s : ChordState r m} :
    s ∈ bottomStates r m ↔ IsDisjointPairs s.usedAnnuli := by
  simp [bottomStates]

theorem mem_bottomStatesWithPairs {r : ℕ} {m : Fin (r - 1) → ℕ} {i : ℕ} {s : ChordState r m} :
    s ∈ bottomStatesWithPairs r m i ↔ IsDisjointPairs s.usedAnnuli ∧ s.pairCount = i := by
  simp [bottomStatesWithPairs, mem_bottomStates]

theorem mem_statesWithAnnuli {r : ℕ} {m : Fin (r - 1) → ℕ} {P : Finset (Fin (r - 1))}
    {s : ChordState r m} :
    s ∈ statesWithAnnuli r m P ↔ s.usedAnnuli = P := by
  simp [statesWithAnnuli]

/-- The total Euler sign of all nonempty subsets of `Fin k` is `-1` for every `k ≥ 1`, via
`ExoticS4.PageTrace.ThroughState.euler_sign` (X 7045–7046). -/
theorem euler_sign_nonemptySubsets (k : ℕ) (hk : 1 ≤ k) :
    ∑ A ∈ nonemptySubsets k, (-1 : ℤ) ^ A.card = -1 := by
  have hpart : nonemptySubsets k =
      (Finset.range k).biUnion fun a =>
        Finset.powersetCard (a + 1) (Finset.univ : Finset (Fin k)) := by
    ext A
    simp only [nonemptySubsets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hA
      have hpos : 0 < A.card := Finset.Nonempty.card_pos hA
      have hle : A.card ≤ k := by simpa using Finset.card_le_univ A
      exact ⟨A.card - 1, by omega, by omega⟩
    · rintro ⟨a, _, ha⟩
      exact Finset.card_pos.1 (by omega)
  have hdisj : Set.PairwiseDisjoint (Finset.range k : Set ℕ) fun a =>
      Finset.powersetCard (a + 1) (Finset.univ : Finset (Fin k)) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro A hAa hAb
    have h1 := (Finset.mem_powersetCard.1 hAa).2
    have h2 := (Finset.mem_powersetCard.1 hAb).2
    omega
  rw [hpart, Finset.sum_biUnion hdisj]
  have hterm : ∀ a ∈ Finset.range k,
      ∑ A ∈ Finset.powersetCard (a + 1) (Finset.univ : Finset (Fin k)), (-1 : ℤ) ^ A.card =
        (-1 : ℤ) ^ (a + 1) * (k.choose (a + 1) : ℤ) := by
    intro a _
    have hconst : ∑ A ∈ Finset.powersetCard (a + 1) (Finset.univ : Finset (Fin k)),
        (-1 : ℤ) ^ A.card =
        ∑ _A ∈ Finset.powersetCard (a + 1) (Finset.univ : Finset (Fin k)),
          (-1 : ℤ) ^ (a + 1) := by
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [(Finset.mem_powersetCard.1 hA).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hterm]
  exact ThroughState.euler_sign k hk

/-- For any fixed set `P` of annuli and any positive chord multiplicities `m p ≥ 1`, the signed
Euler sum over all switch states with used annuli `P` is `(-1) ^ P.card` (X 7045–7047). -/
theorem euler_sum_statesWithAnnuli (r : ℕ) (m : Fin (r - 1) → ℕ) (hm : ∀ p, 1 ≤ m p)
    (P : Finset (Fin (r - 1))) :
    ∑ s ∈ statesWithAnnuli r m P, (-1 : ℤ) ^ s.switchCount = (-1 : ℤ) ^ P.card := by
  let allowed : ∀ p : Fin (r - 1), Finset (Finset (Fin (m p))) :=
    fun p => if p ∈ P then nonemptySubsets (m p) else {∅}
  have hbij : ∑ s ∈ statesWithAnnuli r m P, (-1 : ℤ) ^ s.switchCount =
      ∑ f ∈ Fintype.piFinset allowed, ∏ p : Fin (r - 1), (-1 : ℤ) ^ (f p).card := by
    refine Finset.sum_bij (fun s _ => s.chords) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Fintype.mem_piFinset]
      intro p
      have hused : s.usedAnnuli = P := (Finset.mem_filter.1 hs).2
      by_cases hp : p ∈ P
      · simp only [allowed, hp, ↓reduceIte, nonemptySubsets, Finset.mem_filter, Finset.mem_univ,
          true_and]
        rw [← hused] at hp
        exact s.mem_usedAnnuli.1 hp
      · simp only [allowed, hp, ↓reduceIte, Finset.mem_singleton]
        rw [← hused] at hp
        exact Finset.not_nonempty_iff_eq_empty.1 fun h => hp (s.mem_usedAnnuli.2 h)
    · intro s₁ _ s₂ _ hEq
      exact ChordState.ext hEq
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨⟨f⟩, ?_, rfl⟩
      simp only [statesWithAnnuli, Finset.mem_filter, Finset.mem_univ, true_and]
      ext p
      rw [ChordState.mem_usedAnnuli]
      have hfp := hf p
      by_cases hp : p ∈ P
      · simp only [allowed, hp, ↓reduceIte, nonemptySubsets, Finset.mem_filter, Finset.mem_univ,
          true_and] at hfp
        exact ⟨fun _ => hp, fun _ => hfp⟩
      · simp only [allowed, hp, ↓reduceIte, Finset.mem_singleton] at hfp
        simp [hfp, hp]
    · intro s _
      simp [ChordState.switchCount, Finset.prod_pow_eq_pow_sum]
  rw [hbij, ← Finset.prod_univ_sum allowed (fun p A => (-1 : ℤ) ^ A.card)]
  have hfactor : ∀ p : Fin (r - 1),
      ∑ A ∈ allowed p, (-1 : ℤ) ^ A.card = if p ∈ P then (-1 : ℤ) else 1 := by
    intro p
    by_cases hp : p ∈ P
    · simp only [allowed, hp, ↓reduceIte]
      exact euler_sign_nonemptySubsets (m p) (hm p)
    · simp [allowed, hp]
  simp_rw [hfactor]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- **General signed Euler count theorem** (X 7045–7049): for every `r i : ℕ` and every
positive chord multiplicity function `m : Fin (r - 1) → ℕ`, the signed count of lowest-layer
states with `i` disjoint adjacent pairs is `(-1) ^ i * (r - i choose i)`, independent of `m`. -/
theorem euler_sum_bottomStatesWithPairs (r : ℕ) (m : Fin (r - 1) → ℕ) (hm : ∀ p, 1 ≤ m p)
    (i : ℕ) :
    ∑ s ∈ bottomStatesWithPairs r m i, (-1 : ℤ) ^ s.switchCount =
      (-1 : ℤ) ^ i * ((r - i).choose i : ℤ) := by
  have hmaps : ∀ s ∈ bottomStatesWithPairs r m i, s.usedAnnuli ∈ disjointPairs r i := by
    intro s hs
    rw [mem_bottomStatesWithPairs] at hs
    exact mem_disjointPairs.2 ⟨hs.2, hs.1⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ P ∈ disjointPairs r i,
      ∑ s ∈ (bottomStatesWithPairs r m i).filter (fun s => s.usedAnnuli = P),
        (-1 : ℤ) ^ s.switchCount = (-1 : ℤ) ^ i := by
    intro P hP
    have hP' := mem_disjointPairs.1 hP
    have hset : (bottomStatesWithPairs r m i).filter (fun s => s.usedAnnuli = P) =
        statesWithAnnuli r m P := by
      ext s
      rw [Finset.mem_filter, mem_bottomStatesWithPairs, mem_statesWithAnnuli]
      constructor
      · exact And.right
      · intro hEq
        refine ⟨⟨?_, ?_⟩, hEq⟩
        · rw [hEq]
          exact hP'.2
        · change s.usedAnnuli.card = i
          rw [hEq]
          exact hP'.1
    rw [hset, euler_sum_statesWithAnnuli r m hm P, hP'.1]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, card_disjointPairs, nsmul_eq_mul, mul_comm]

/-- Evaluating `ThroughState.throughChar r` at any element `v` of a commutative ring `R`. -/
theorem aeval_throughChar {R : Type*} [CommRing R] (r : ℕ) (v : R) :
    Polynomial.aeval v (ThroughState.throughChar r) =
      ∑ i ∈ Finset.range (r + 1), (-1 : R) ^ i * ((r - i).choose i : R) * v ^ (r - 2 * i) := by
  rw [ThroughState.throughChar, ExoticS4.ChebyshevCharacter.binomS]
  simp only [ExoticS4.ChebyshevCharacter.binomTerm, map_sum, map_mul, map_pow, map_neg, map_one,
    map_natCast, aeval_X]

/-- **General bottom-layer character theorem** (X 7049–7053): for any commutative ring `R`,
any `v : R`, any `r : ℕ`, and any positive spanning-chord multiplicities `m`, the signed
character of the lowest quantum layer equals `Polynomial.aeval v (ThroughState.throughChar r)`. -/
theorem character_bottomStates {R : Type*} [CommRing R] (r : ℕ) (m : Fin (r - 1) → ℕ)
    (hm : ∀ p, 1 ≤ m p) (v : R) :
    ∑ s ∈ bottomStates r m, (-1 : R) ^ s.switchCount * v ^ (r - 2 * s.pairCount) =
      Polynomial.aeval v (ThroughState.throughChar r) := by
  have hmaps : ∀ s ∈ bottomStates r m, s.pairCount ∈ Finset.range (r + 1) := by
    intro s _
    rw [Finset.mem_range]
    have hle : s.pairCount ≤ r - 1 := by
      simpa [ChordState.pairCount] using Finset.card_le_univ s.usedAnnuli
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, aeval_throughChar]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hconst : ∑ s ∈ (bottomStates r m).filter (fun s => s.pairCount = i),
      (-1 : R) ^ s.switchCount * v ^ (r - 2 * s.pairCount) =
      (∑ s ∈ bottomStatesWithPairs r m i, (-1 : R) ^ s.switchCount) * v ^ (r - 2 * i) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [(Finset.mem_filter.1 hs).2]
  rw [hconst]
  congr 1
  have hint := congrArg (Int.cast : ℤ → R) (euler_sum_bottomStatesWithPairs r m hm i)
  simpa using hint

/-- **General bottom-layer character equals the Chebyshev / standard-module character `S_r`**
(X 7049–7053, via `ThroughState.throughChar_eq_S`). -/
theorem character_bottomStates_eq_S {R : Type*} [CommRing R] (r : ℕ) (m : Fin (r - 1) → ℕ)
    (hm : ∀ p, 1 ≤ m p) (v : R) :
    ∑ s ∈ bottomStates r m, (-1 : R) ^ s.switchCount * v ^ (r - 2 * s.pairCount) =
      Polynomial.aeval v (Polynomial.Chebyshev.S ℤ r) := by
  rw [character_bottomStates r m hm v, ThroughState.throughChar_eq_S]

/-- Polynomial version of the general bottom-layer character identity in `ℤ[X]`. -/
theorem character_bottomStates_poly (r : ℕ) (m : Fin (r - 1) → ℕ) (hm : ∀ p, 1 ≤ m p) :
    ∑ s ∈ bottomStates r m,
      C ((-1 : ℤ) ^ s.switchCount) * X ^ (r - 2 * s.pairCount) = ThroughState.throughChar r := by
  have h := character_bottomStates (R := ℤ[X]) r m hm X
  rw [Polynomial.aeval_def] at h
  have heval : ∀ f : ℤ →+* ℤ[X],
      Polynomial.eval₂ f X (ThroughState.throughChar r) = ThroughState.throughChar r := by
    intro f
    rw [RingHom.ext_int f C]
    exact Polynomial.eval₂_C_X
  rw [heval] at h
  simpa using h

/-! #### Transporting the signed Euler count and character to any `ThroughSurgeryCube` -/

namespace ThroughSurgeryCube

variable {r : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (C : ThroughSurgeryCube r ι)

/-- The set of crossings whose surgery chord spans annulus `p`. -/
def annulusFiber (p : Fin (r - 1)) : Finset ι :=
  Finset.univ.filter fun e => C.annulus e = some p

/-- The number of available spanning chords in annulus `p`. -/
def chordMultiplicity (p : Fin (r - 1)) : ℕ := (C.annulusFiber p).card

/-- The bottom quantum layer of `C`: states achieving `contractibles S = S.card`. -/
def bottomLayer : Finset (Finset ι) :=
  Finset.univ.filter fun S => C.contractibles S = S.card

/-- The bottom-layer states of `C` joining exactly `i` disjoint adjacent pairs. -/
def bottomLayerWithPairs (i : ℕ) : Finset (Finset ι) :=
  C.bottomLayer.filter fun S => (C.usedAnnuli S).card = i

theorem chordMultiplicity_pos (hspan : ∀ p : Fin (r - 1), ∃ e : ι, C.annulus e = some p)
    (p : Fin (r - 1)) : 1 ≤ C.chordMultiplicity p := by
  obtain ⟨e, he⟩ := hspan p
  exact Finset.one_le_card.2 ⟨e, by simp [annulusFiber, he]⟩

private noncomputable def fiberEquiv (p : Fin (r - 1)) :
    {e : ι // e ∈ C.annulusFiber p} ≃ Fin (C.chordMultiplicity p) :=
  Fintype.equivFinOfCardEq (by simp [chordMultiplicity])

private noncomputable def toChordState (S : Finset ι) : ChordState r C.chordMultiplicity where
  chords p := ((C.annulusFiber p).attach.filter fun x => x.val ∈ S).map (C.fiberEquiv p).toEmbedding

private noncomputable def ofChordState (s : ChordState r C.chordMultiplicity) : Finset ι :=
  Finset.univ.biUnion fun p =>
    (s.chords p).map ((C.fiberEquiv p).symm.toEmbedding.trans (Function.Embedding.subtype _))

private theorem mem_ofChordState {s : ChordState r C.chordMultiplicity} {e : ι} :
    e ∈ C.ofChordState s ↔
      ∃ (p : Fin (r - 1)) (hp : e ∈ C.annulusFiber p), C.fiberEquiv p ⟨e, hp⟩ ∈ s.chords p := by
  simp only [ofChordState, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨p, a, ha, rfl⟩
    exact ⟨p, ((C.fiberEquiv p).symm a).property, by simpa using ha⟩
  · rintro ⟨p, hp, hmem⟩
    exact ⟨p, C.fiberEquiv p ⟨e, hp⟩, hmem, by simp⟩

private theorem toChordState_ofChordState (s : ChordState r C.chordMultiplicity) :
    C.toChordState (C.ofChordState s) = s := by
  ext p a
  simp only [toChordState, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Equiv.coe_toEmbedding, mem_ofChordState]
  constructor
  · rintro ⟨⟨e, he⟩, ⟨q, hq, hmem⟩, rfl⟩
    have hpq : p = q := by
      have h1 := (Finset.mem_filter.1 he).2
      have h2 := (Finset.mem_filter.1 hq).2
      rw [h1] at h2
      exact Option.some.inj h2
    subst hpq
    exact hmem
  · intro ha
    refine ⟨(C.fiberEquiv p).symm a, ⟨p, ((C.fiberEquiv p).symm a).property, by simpa using ha⟩, ?_⟩
    simp

private theorem ofChordState_toChordState {S : Finset ι} (hspan : ∀ e ∈ S, (C.annulus e).isSome) :
    C.ofChordState (C.toChordState S) = S := by
  ext e
  rw [mem_ofChordState]
  simp only [toChordState, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨p, _, ⟨x, hxS, hEq⟩⟩
    have hx := (C.fiberEquiv p).injective hEq
    have hxe : x.val = e := congrArg Subtype.val hx
    rwa [← hxe]
  · intro heS
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (hspan e heS)
    have hmem : e ∈ C.annulusFiber p := by simp [annulusFiber, hp]
    exact ⟨p, hmem, ⟨⟨e, hmem⟩, heS, rfl⟩⟩

private theorem card_ofChordState (s : ChordState r C.chordMultiplicity) :
    (C.ofChordState s).card = s.switchCount := by
  unfold ofChordState ChordState.switchCount
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun p _ => Finset.card_map _
  · intro p _ q _ hpq
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_map.1 he1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.1 he2 with ⟨b, _, hEq⟩
    have h1 : C.annulus ((C.fiberEquiv p).symm a).val = some p :=
      (Finset.mem_filter.1 ((C.fiberEquiv p).symm a).property).2
    have h2 : C.annulus ((C.fiberEquiv q).symm b).val = some q :=
      (Finset.mem_filter.1 ((C.fiberEquiv q).symm b).property).2
    change ((C.fiberEquiv q).symm b).val = ((C.fiberEquiv p).symm a).val at hEq
    rw [hEq, h1] at h2
    exact hpq (Option.some.inj h2)

private theorem usedAnnuli_ofChordState (s : ChordState r C.chordMultiplicity) :
    C.usedAnnuli (C.ofChordState s) = s.usedAnnuli := by
  ext p
  rw [C.mem_usedAnnuli, ChordState.mem_usedAnnuli]
  constructor
  · rintro ⟨e, he, hep⟩
    rcases (C.mem_ofChordState).1 he with ⟨q, hq, hmem⟩
    have hq' : C.annulus e = some q := (Finset.mem_filter.1 hq).2
    rw [hep] at hq'
    obtain rfl := Option.some.inj hq'
    exact ⟨_, hmem⟩
  · rintro ⟨a, ha⟩
    let x := (C.fiberEquiv p).symm a
    refine ⟨x.val, (C.mem_ofChordState).2 ⟨p, x.property, by simpa [x] using ha⟩, ?_⟩
    exact (Finset.mem_filter.1 x.property).2

private theorem ofChordState_isAdmissible_iff (s : ChordState r C.chordMultiplicity) :
    C.IsAdmissible (C.ofChordState s) ↔ IsDisjointPairs s.usedAnnuli := by
  unfold IsAdmissible
  rw [C.usedAnnuli_ofChordState]
  refine and_iff_right_of_imp fun _ e he => ?_
  rcases (C.mem_ofChordState).1 he with ⟨p, hp, _⟩
  have h1 : C.annulus e = some p := (Finset.mem_filter.1 hp).2
  simp [h1]

/-- **General signed Euler count on any spanned `ThroughSurgeryCube`** (X 7045–7049). -/
theorem euler_pairCount (hspan : ∀ p : Fin (r - 1), ∃ e : ι, C.annulus e = some p) (i : ℕ) :
    ∑ S ∈ C.bottomLayerWithPairs i, (-1 : ℤ) ^ S.card =
      (-1 : ℤ) ^ i * ((r - i).choose i : ℤ) := by
  rw [← euler_sum_bottomStatesWithPairs r C.chordMultiplicity (C.chordMultiplicity_pos hspan) i]
  symm
  refine Finset.sum_bij (fun s _ => C.ofChordState s) ?_ ?_ ?_ ?_
  · intro s hs
    rw [mem_bottomStatesWithPairs] at hs
    simp only [bottomLayerWithPairs, bottomLayer, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(C.bottom_iff _).2 ((C.ofChordState_isAdmissible_iff s).2 hs.1), ?_⟩
    rw [C.usedAnnuli_ofChordState]
    exact hs.2
  · intro s₁ _ s₂ _ hEq
    have := congrArg C.toChordState hEq
    rwa [C.toChordState_ofChordState, C.toChordState_ofChordState] at this
  · intro S hS
    simp only [bottomLayerWithPairs, bottomLayer, Finset.mem_filter, Finset.mem_univ,
      true_and] at hS
    have hadm := (C.bottom_iff S).1 hS.1
    refine ⟨C.toChordState S, ?_, C.ofChordState_toChordState hadm.1⟩
    rw [mem_bottomStatesWithPairs]
    have hused : (C.toChordState S).usedAnnuli = C.usedAnnuli S := by
      rw [← C.usedAnnuli_ofChordState (C.toChordState S), C.ofChordState_toChordState hadm.1]
    refine ⟨?_, ?_⟩
    · rw [hused]
      exact hadm.2
    · change (C.toChordState S).usedAnnuli.card = i
      rw [hused]
      exact hS.2
  · intro s _
    rw [C.card_ofChordState]

/-- **General bottom-layer character on any spanned `ThroughSurgeryCube`** (X 7049–7053):
the signed sum over all bottom-layer states weighted by `v ^ (C.essentials S)` equals
`Polynomial.aeval v (ThroughState.throughChar r)` = `Polynomial.aeval v (Chebyshev.S ℤ r)`. -/
theorem bottom_character {R : Type*} [CommRing R]
    (hspan : ∀ p : Fin (r - 1), ∃ e : ι, C.annulus e = some p) (v : R) :
    ∑ S ∈ C.bottomLayer, (-1 : R) ^ S.card * v ^ C.essentials S =
      Polynomial.aeval v (ThroughState.throughChar r) := by
  rw [← character_bottomStates r C.chordMultiplicity (C.chordMultiplicity_pos hspan) v]
  symm
  refine Finset.sum_bij (fun s _ => C.ofChordState s) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [bottomStates, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [bottomLayer, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (C.bottom_iff _).2 ((C.ofChordState_isAdmissible_iff s).2 hs)
  · intro s₁ _ s₂ _ hEq
    have := congrArg C.toChordState hEq
    rwa [C.toChordState_ofChordState, C.toChordState_ofChordState] at this
  · intro S hS
    simp only [bottomLayer, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hadm := (C.bottom_iff S).1 hS
    refine ⟨C.toChordState S, ?_, C.ofChordState_toChordState hadm.1⟩
    simp only [bottomStates, Finset.mem_filter, Finset.mem_univ, true_and]
    have hused : (C.toChordState S).usedAnnuli = C.usedAnnuli S := by
      rw [← C.usedAnnuli_ofChordState (C.toChordState S), C.ofChordState_toChordState hadm.1]
    rw [hused]
    exact hadm.2
  · intro s hs
    simp only [bottomStates, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have hadm : C.IsAdmissible (C.ofChordState s) := (C.ofChordState_isAdmissible_iff s).2 hs
    rw [C.card_ofChordState, C.remaining_through_count _ hadm, C.usedAnnuli_ofChordState]
    rfl

theorem bottom_character_eq_S {R : Type*} [CommRing R]
    (hspan : ∀ p : Fin (r - 1), ∃ e : ι, C.annulus e = some p) (v : R) :
    ∑ S ∈ C.bottomLayer, (-1 : R) ^ S.card * v ^ C.essentials S =
      Polynomial.aeval v (Polynomial.Chebyshev.S ℤ r) := by
  rw [C.bottom_character hspan v, ThroughState.throughChar_eq_S]

end ThroughSurgeryCube

/-! ### 4. Top-weight multiplicity one and parity support of `throughChar r` (X 7054–7063) -/

/-- Whenever `2 * i > r`, `ThroughState.throughTerm r i` vanishes. -/
theorem throughTerm_eq_zero_of_lt {r i : ℕ} (hi : r < 2 * i) :
    ThroughState.throughTerm r i = 0 := by
  change ExoticS4.ChebyshevCharacter.binomTerm (R := ℤ) r i = 0
  unfold ExoticS4.ChebyshevCharacter.binomTerm
  rw [Nat.choose_eq_zero_of_lt (show r - i < i by omega), Nat.cast_zero, mul_zero, map_zero,
    zero_mul]

/-- The `(r - 2 * i)`-th coefficient of `throughChar r` is `(-1)^i (r - i choose i)` for
every `2 * i ≤ r`. -/
theorem coeff_throughChar_sub_two_mul (r i : ℕ) (hi : 2 * i ≤ r) :
    (ThroughState.throughChar r).coeff (r - 2 * i) = (-1 : ℤ) ^ i * ((r - i).choose i : ℤ) := by
  unfold ThroughState.throughChar ExoticS4.ChebyshevCharacter.binomS
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · simp only [ExoticS4.ChebyshevCharacter.binomTerm, Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
  · intro j _ hji
    by_cases hj : r < 2 * j
    · rw [show ExoticS4.ChebyshevCharacter.binomTerm (R := ℤ) r j = 0 from
    throughTerm_eq_zero_of_lt hj, Polynomial.coeff_zero]
    · simp only [ExoticS4.ChebyshevCharacter.binomTerm, Polynomial.coeff_C_mul_X_pow]
      rw [ite_eq_right (by omega)]
  · intro hiMem
    exact absurd (Finset.mem_range.2 (by omega)) hiMem

/-- **Top-weight multiplicity one** (X 7058–7063): the coefficient of `X ^ r` in
`throughChar r` is `1`. -/
theorem coeff_throughChar_self (r : ℕ) : (ThroughState.throughChar r).coeff r = 1 := by
  have h := coeff_throughChar_sub_two_mul r 0 (by omega)
  simpa using h

/-- All coefficients of `throughChar r` above degree `r` vanish (X 7058–7063). -/
theorem coeff_throughChar_of_gt {r k : ℕ} (hk : r < k) :
    (ThroughState.throughChar r).coeff k = 0 := by
  unfold ThroughState.throughChar ExoticS4.ChebyshevCharacter.binomS
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [ExoticS4.ChebyshevCharacter.binomTerm, Polynomial.coeff_C_mul_X_pow]
  rw [ite_eq_right (by omega)]

/-- **Parity support** of `throughChar r`: the `k`-th coefficient vanishes whenever
`k % 2 ≠ r % 2`. -/
theorem coeff_throughChar_of_parity {r k : ℕ} (hpar : k % 2 ≠ r % 2) :
    (ThroughState.throughChar r).coeff k = 0 := by
  unfold ThroughState.throughChar ExoticS4.ChebyshevCharacter.binomS
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : r < 2 * i
  · rw [show ExoticS4.ChebyshevCharacter.binomTerm (R := ℤ) r i = 0 from
      throughTerm_eq_zero_of_lt hi, Polynomial.coeff_zero]
  · simp only [ExoticS4.ChebyshevCharacter.binomTerm, Polynomial.coeff_C_mul_X_pow]
    rw [ite_eq_right (by omega)]

/-- `throughChar r` has exact degree `r`. -/
theorem natDegree_throughChar (r : ℕ) : (ThroughState.throughChar r).natDegree = r := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact coeff_throughChar_of_gt hk
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_throughChar_self]
    exact one_ne_zero

/-- `throughChar r` is monic of degree `r` (X 7058–7063). -/
theorem monic_throughChar (r : ℕ) : (ThroughState.throughChar r).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_throughChar, coeff_throughChar_self]

/-- Subtracting the top-weight simple `X ^ r` cancels all terms of degree `≥ r` (X 7061). -/
theorem coeff_throughChar_sub_X_pow_eq_zero (r k : ℕ) (hk : r ≤ k) :
    (ThroughState.throughChar r - X ^ r).coeff k = 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp [coeff_throughChar_self]
  · rw [coeff_throughChar_of_gt hlt, ite_eq_right (by omega), sub_zero]

/-- All remaining weights of `∇(r) / L(r)` are strictly smaller than `r` (X 7061). -/
theorem natDegree_throughChar_sub_X_pow_lt (r : ℕ) (hr : 1 ≤ r) :
    (ThroughState.throughChar r - X ^ r).natDegree < r := by
  have hle : (ThroughState.throughChar r - X ^ r).natDegree ≤ r - 1 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact coeff_throughChar_sub_X_pow_eq_zero r k (by omega)
  omega

/-! ### 5. Specialization to `ThroughStateCube.lean` (`r = 4`, `m = ![2, 2, 2]`) -/

/-- The spanning-chord multiplicities `![2, 2, 2]` of the stack `γ_(1,2)` over `γ_(-1,2)`
in `ThroughStateCube.lean` (`r = 4`, two spanning chords in each of the three annuli). -/
def gammaStackMultiplicity : Fin 3 → ℕ := ![2, 2, 2]

theorem gammaStackMultiplicity_pos (p : Fin 3) : 1 ≤ gammaStackMultiplicity p := by
  fin_cases p <;> decide

/-- Signed counts `[1, -3, 1]` of `bottomStatesWithPairs 4 ![2, 2, 2] i` for `i = 0, 1, 2`. -/
theorem gammaStack_euler (i : ℕ) (hi : i < 3) :
    ∑ s ∈ bottomStatesWithPairs 4 gammaStackMultiplicity i, (-1 : ℤ) ^ s.switchCount =
      [1, -3, 1].getD i 0 := by
  rw [euler_sum_bottomStatesWithPairs 4 gammaStackMultiplicity gammaStackMultiplicity_pos i]
  interval_cases i <;> decide

/-- Matching `ThroughState.euler` directly for `r = 4`, `m = ![2, 2, 2]`. -/
theorem gammaStack_euler_eq_cube (i : ℕ) (hi : i < 3) :
    ∑ s ∈ bottomStatesWithPairs 4 gammaStackMultiplicity i, (-1 : ℤ) ^ s.switchCount =
      (((List.range 256).filter fun v =>
        ThroughState.admissible v && ThroughState.pairs v == i).map
        fun v => (-1 : ℤ) ^ ThroughState.switches v).sum := by
  rw [gammaStack_euler i hi, ThroughState.euler i (List.mem_range.2 hi)]

/-- Total lowest-layer character `v^4 - 3 * v^2 + 1` for `r = 4`, `m = ![2, 2, 2]`. -/
theorem gammaStack_character {R : Type*} [CommRing R] (v : R) :
    ∑ s ∈ bottomStates 4 gammaStackMultiplicity,
      (-1 : R) ^ s.switchCount * v ^ (4 - 2 * s.pairCount) = v ^ 4 - 3 * v ^ 2 + 1 := by
  rw [character_bottomStates 4 gammaStackMultiplicity gammaStackMultiplicity_pos v,
    ThroughState.throughChar_four]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X]

/-! #### Instantiating `ThroughSurgeryCube 4 (Fin 8)` on `ThroughStateCube.table` -/

/-- Bitmask encoding a subset `S ⊆ Fin 8` as a state index in `0..255`. -/
def bitmask (S : Finset (Fin 8)) : ℕ := ∑ e ∈ S, 2 ^ e.val

theorem bitmask_empty : bitmask ∅ = 0 := rfl

theorem bitmask_insert {S : Finset (Fin 8)} {e : Fin 8} (he : e ∉ S) :
    bitmask (insert e S) = bitmask S + 2 ^ e.val := by
  simp [bitmask, Finset.sum_insert he, add_comm]

theorem bitmask_lt (S : Finset (Fin 8)) : bitmask S < 256 := by
  calc bitmask S ≤ ∑ e : Fin 8, 2 ^ e.val := by
        exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ < 256 := by decide

private theorem nat_add_eq_or_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) : a + b = a ||| b := by
  induction b using Nat.div2Induction generalizing a with
  | ind b ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · have hdiv : (a / 2) &&& (b / 2) = 0 := by
        rw [← Nat.and_div_two, h]
      have h0 : (a &&& b).testBit 0 = false := by
        rw [h]
        rfl
      simp only [Nat.testBit_zero, decide_eq_false_iff_not] at h0
      have ih' := ih hb hdiv
      rw [← Nat.mod_add_div (a ||| b) 2, Nat.or_mod_two, Nat.or_div_two, ← ih']
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb' | hb' <;>
        simp [ha, hb'] at h0 ⊢ <;> omega

theorem testBit_bitmask (S : Finset (Fin 8)) (e : Fin 8) :
    (bitmask S).testBit e.val = decide (e ∈ S) := by
  unfold bitmask
  induction S using Finset.induction generalizing e with
  | empty => simp
  | @insert a T haT ih =>
    rw [Finset.sum_insert haT]
    have hdisj : (2 ^ a.val) &&& (∑ x ∈ T, 2 ^ x.val) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hia : a.val = i
      · subst hia
        have hfalse := ih a
        simp [haT] at hfalse
        simp [hfalse]
      · simp [hia]
    rw [nat_add_eq_or_of_and_eq_zero hdisj, Nat.testBit_or, Nat.testBit_two_pow, ih e]
    by_cases hea : a = e
    · subst hea
      simp
    · have hval : a.val ≠ e.val := fun h => hea (Fin.ext h)
      simp [Ne.symm hea, hval]

/-- The annulus assignment of the eight crossings of `γ_(1,2)` over `γ_(-1,2)` in
`ThroughStateCube.lean`, matching `ThroughState.annulus`. -/
def gammaStackAnnulus : Fin 8 → Option (Fin 3) :=
  ![some 0, some 0, some 2, some 2, some 1, none, some 1, none]

/-- Number of non-contractible circles in state `v` of `ThroughStateCube.table`. -/
def gammaStackEssentials (v : ℕ) : ℕ := (ThroughState.circles v).countP (· ≠ 0)

private theorem gammaStackAnnulus_eq_annulus (e : Fin 8) :
    (gammaStackAnnulus e).map Fin.val = ThroughState.annulus.getD e.val none := by
  fin_cases e <;> rfl

private theorem gammaStack_step_check :
    ∀ v ∈ List.range 256, ∀ b ∈ List.range 8, v.testBit b = false →
      let c0 := ThroughState.contractibles v
      let e0 := gammaStackEssentials v
      let c1 := ThroughState.contractibles (v + 2 ^ b)
      let e1 := gammaStackEssentials (v + 2 ^ b)
      (c1 + 1 = c0 ∧ e1 = e0 ∧ (2 ≤ c0 ∨ (1 ≤ c0 ∧ 1 ≤ e0))) ∨
      (c1 = c0 ∧ e1 + 1 = e0 ∧ 2 ≤ e0) ∨
      (c1 = c0 + 1 ∧ e1 + 2 = e0 ∧ 2 ≤ e0) ∨
      (c1 = c0 + 1 ∧ e1 = e0 ∧ (1 ≤ c0 ∨ 1 ≤ e0)) ∨
      (c1 + 1 = c0 ∧ e1 = e0 + 2 ∧ 1 ≤ c0) ∨
      (c1 = c0 ∧ e1 = e0 + 1 ∧ 1 ≤ e0) := by
  decide +kernel

private theorem gammaStack_insert_admissible_check :
    ∀ v ∈ List.range 256, ∀ b ∈ List.range 8,
      v.testBit b = false → ThroughState.admissible (v + 2 ^ b) = true →
      ThroughState.contractibles (v + 2 ^ b) = ThroughState.contractibles v + 1 ∧
      (∀ p ∈ List.range 3, ThroughState.annulus.getD b none = some p →
        if ThroughState.used v p then
          gammaStackEssentials (v + 2 ^ b) = gammaStackEssentials v
        else
          gammaStackEssentials (v + 2 ^ b) + 2 = gammaStackEssentials v) := by
  decide +kernel

private theorem used_bitmask_iff (S : Finset (Fin 8)) (p : Fin 3) :
    ThroughState.used (bitmask S) p.val = true ↔ ∃ x ∈ S, gammaStackAnnulus x = some p := by
  unfold ThroughState.used
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨c, hc, hbit, hann⟩
    let x : Fin 8 := ⟨c, hc⟩
    have hxS : x ∈ S := by
      have htb := testBit_bitmask S x
      rw [hbit] at htb
      exact of_decide_eq_true htb.symm
    have hmap : (gammaStackAnnulus x).map Fin.val = some p.val := by
      rw [gammaStackAnnulus_eq_annulus x, hann]
    cases hgx : gammaStackAnnulus x with
    | none => simp [hgx] at hmap
    | some q =>
      simp only [hgx, Option.map_some, Option.some.injEq] at hmap
      exact ⟨x, hxS, by rw [hgx, Fin.ext hmap]⟩
  · rintro ⟨x, hxS, hgx⟩
    refine ⟨x.val, x.isLt, ?_, ?_⟩
    · rw [testBit_bitmask S x]
      exact decide_eq_true hxS
    · rw [← gammaStackAnnulus_eq_annulus x, hgx]
      rfl

private theorem admissible_bitmask {S : Finset (Fin 8)}
    (hspan : ∀ x ∈ S, (gammaStackAnnulus x).isSome)
    (hdisj : ∀ x ∈ S, ∀ y ∈ S, ∀ p q : Fin 3,
      gammaStackAnnulus x = some p → gammaStackAnnulus y = some q → p.val + 1 ≠ q.val) :
    ThroughState.admissible (bitmask S) = true := by
  unfold ThroughState.admissible ThroughState.spanning
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro c hc
    let x : Fin 8 := ⟨c, hc⟩
    by_cases hx : x ∈ S
    · right
      rw [← gammaStackAnnulus_eq_annulus x]
      simpa using hspan x hx
    · left
      rw [testBit_bitmask S x]
      exact decide_eq_false hx
  · rw [Bool.and_eq_false_iff]
    by_contra h
    push Not at h
    have h0 := (used_bitmask_iff S 0).1 (Bool.eq_true_of_not_eq_false h.1)
    have h1 := (used_bitmask_iff S 1).1 (Bool.eq_true_of_not_eq_false h.2)
    rcases h0 with ⟨x, hx, hgx⟩
    rcases h1 with ⟨y, hy, hgy⟩
    exact hdisj x hx y hy 0 1 hgx hgy rfl
  · rw [Bool.and_eq_false_iff]
    by_contra h
    push Not at h
    have h1 := (used_bitmask_iff S 1).1 (Bool.eq_true_of_not_eq_false h.1)
    have h2 := (used_bitmask_iff S 2).1 (Bool.eq_true_of_not_eq_false h.2)
    rcases h1 with ⟨x, hx, hgx⟩
    rcases h2 with ⟨y, hy, hgy⟩
    exact hdisj x hx y hy 1 2 hgx hgy rfl

private theorem surgeryStep_of_check {c0 e0 c1 e1 : ℕ}
    (h :
      (c1 + 1 = c0 ∧ e1 = e0 ∧ (2 ≤ c0 ∨ (1 ≤ c0 ∧ 1 ≤ e0))) ∨
      (c1 = c0 ∧ e1 + 1 = e0 ∧ 2 ≤ e0) ∨
      (c1 = c0 + 1 ∧ e1 + 2 = e0 ∧ 2 ≤ e0) ∨
      (c1 = c0 + 1 ∧ e1 = e0 ∧ (1 ≤ c0 ∨ 1 ≤ e0)) ∨
      (c1 + 1 = c0 ∧ e1 = e0 + 2 ∧ 1 ≤ c0) ∨
      (c1 = c0 ∧ e1 = e0 + 1 ∧ 1 ≤ e0)) :
    ∃ k : SurgeryKind, SurgeryStep k ⟨c0, e0⟩ ⟨c1, e1⟩ := by
  rcases h with ⟨hc, heq, hc0 | ⟨hc0, he0⟩⟩ | ⟨hc, heq, he0⟩ | ⟨hc, heq, he0⟩ |
    ⟨hc, heq, hc0 | he0⟩ | ⟨hc, heq, hc0⟩ | ⟨hc, heq, he0⟩
  · refine ⟨.mergeContractibles, ?_⟩
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc0
    have : c1 = c + 1 := by omega
    rw [this, heq]
    exact .mergeContractibles c e0
  · refine ⟨.mergeMixed, ?_⟩
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc0
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he0
    have : c1 = c := by omega
    rw [this, heq]
    exact .mergeMixed c e'
  · refine ⟨.mergeEssentialsToEssential, ?_⟩
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he0
    have : e1 = e' + 1 := by omega
    rw [hc, this]
    exact .mergeEssentialsToEssential c0 e'
  · refine ⟨.mergeEssentialsToContractible, ?_⟩
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he0
    have : e1 = e' := by omega
    rw [hc, this]
    exact .mergeEssentialsToContractible c0 e'
  · refine ⟨.splitContractibleToContractibles, ?_⟩
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc0
    rw [hc, heq]
    exact .splitContractibleToContractibles c e0
  · refine ⟨.splitEssentialToMixed, ?_⟩
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he0
    rw [hc, heq]
    exact .splitEssentialToMixed c0 e'
  · refine ⟨.splitContractibleToEssentials, ?_⟩
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hc0
    have : c1 = c := by omega
    rw [this, heq]
    exact .splitContractibleToEssentials c e0
  · refine ⟨.splitEssentialToEssentials, ?_⟩
    obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' he0
    rw [hc, heq]
    exact .splitEssentialToEssentials c0 e'

private theorem gammaStack_empty_contractibles : ThroughState.contractibles 0 = 0 := by
  decide +kernel

private theorem gammaStack_empty_essentials : gammaStackEssentials 0 = 4 := by
  decide +kernel

private theorem gammaStack_singleton_none_check :
    ∀ b ∈ List.range 8, ThroughState.annulus.getD b none = none →
      ThroughState.contractibles (2 ^ b) = 0 := by
  decide +kernel

private theorem gammaStack_pair_adjacent_check :
    ∀ b₁ ∈ List.range 8, ∀ b₂ ∈ List.range 8,
      ∀ p ∈ List.range 3, ∀ q ∈ List.range 3,
        ThroughState.annulus.getD b₁ none = some p →
        ThroughState.annulus.getD b₂ none = some q →
        p + 1 = q →
        ThroughState.contractibles (2 ^ b₁ + 2 ^ b₂) < 2 := by
  decide +kernel

/-- The `r = 4` stack of `γ_(1,2)` over `γ_(-1,2)` from `ThroughStateCube.lean` as a
verified instance of `ThroughSurgeryCube 4 (Fin 8)`. -/
def gammaStackCube : ThroughSurgeryCube 4 (Fin 8) where
  annulus := gammaStackAnnulus
  contractibles S := ThroughState.contractibles (bitmask S)
  essentials S := gammaStackEssentials (bitmask S)
  contractibles_empty := gammaStack_empty_contractibles
  essentials_empty := gammaStack_empty_essentials
  step_exists S e he := by
    rw [bitmask_insert he]
    have hbit : (bitmask S).testBit e.val = false := by
      rw [testBit_bitmask S e]
      exact decide_eq_false he
    exact surgeryStep_of_check <|
      gammaStack_step_check (bitmask S) (List.mem_range.2 (bitmask_lt S))
        e.val (List.mem_range.2 e.isLt) hbit
  contractibles_singleton_none e he := by
    have hbit : bitmask {e} = 2 ^ e.val := by simp [bitmask]
    rw [hbit]
    exact gammaStack_singleton_none_check e.val (List.mem_range.2 e.isLt)
      (by rw [← gammaStackAnnulus_eq_annulus e, he]; rfl)
  contractibles_pair_adjacent e₁ e₂ p q hp hq hpq := by
    have hne : e₁ ≠ e₂ := by
      intro h
      subst h
      rw [hp] at hq
      have := Option.some.inj hq
      omega
    have hbit : bitmask ({e₁, e₂} : Finset (Fin 8)) = 2 ^ e₁.val + 2 ^ e₂.val := by
      simp [bitmask, Finset.sum_pair hne]
    rw [hbit]
    exact gammaStack_pair_adjacent_check e₁.val (List.mem_range.2 e₁.isLt)
      e₂.val (List.mem_range.2 e₂.isLt) p.val (List.mem_range.2 p.isLt)
      q.val (List.mem_range.2 q.isLt)
      (by rw [← gammaStackAnnulus_eq_annulus e₁, hp]; rfl)
      (by rw [← gammaStackAnnulus_eq_annulus e₂, hq]; rfl)
      hpq
  contractibles_insert_admissible S e he hspan hdisj := by
    rw [bitmask_insert he]
    have hbit : (bitmask S).testBit e.val = false := by
      rw [testBit_bitmask S e]
      exact decide_eq_false he
    have hadm : ThroughState.admissible (bitmask S + 2 ^ e.val) = true := by
      rw [← bitmask_insert he]
      exact admissible_bitmask hspan hdisj
    exact (gammaStack_insert_admissible_check (bitmask S) (List.mem_range.2 (bitmask_lt S))
      e.val (List.mem_range.2 e.isLt) hbit hadm).1
  essentials_insert_new S e p he hep hspan hdisj hnot := by
    rw [bitmask_insert he]
    have hbit : (bitmask S).testBit e.val = false := by
      rw [testBit_bitmask S e]
      exact decide_eq_false he
    have hadm : ThroughState.admissible (bitmask S + 2 ^ e.val) = true := by
      rw [← bitmask_insert he]
      exact admissible_bitmask hspan hdisj
    have hchk := (gammaStack_insert_admissible_check (bitmask S) (List.mem_range.2 (bitmask_lt S))
      e.val (List.mem_range.2 e.isLt) hbit hadm).2 p.val (List.mem_range.2 p.isLt)
      (by rw [← gammaStackAnnulus_eq_annulus e, hep]; rfl)
    have hfalse : ThroughState.used (bitmask S) p.val = false := by
      cases hu : ThroughState.used (bitmask S) p.val with
      | false => rfl
      | true =>
        rcases (used_bitmask_iff S p).1 hu with ⟨x, hx, hxp⟩
        exact absurd hxp (hnot x hx)
    simpa [hfalse] using hchk
  essentials_insert_used S e p he hep hspan hdisj hused := by
    rw [bitmask_insert he]
    have hbit : (bitmask S).testBit e.val = false := by
      rw [testBit_bitmask S e]
      exact decide_eq_false he
    have hadm : ThroughState.admissible (bitmask S + 2 ^ e.val) = true := by
      rw [← bitmask_insert he]
      exact admissible_bitmask hspan hdisj
    have hchk := (gammaStack_insert_admissible_check (bitmask S) (List.mem_range.2 (bitmask_lt S))
      e.val (List.mem_range.2 e.isLt) hbit hadm).2 p.val (List.mem_range.2 p.isLt)
      (by rw [← gammaStackAnnulus_eq_annulus e, hep]; rfl)
    have htrue : ThroughState.used (bitmask S) p.val = true := (used_bitmask_iff S p).2 hused
    simpa [htrue] using hchk

theorem gammaStackCube_spanned (p : Fin 3) : ∃ e : Fin 8, gammaStackCube.annulus e = some p := by
  fin_cases p
  · exact ⟨0, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨2, rfl⟩

theorem gammaStackCube_chordMultiplicity :
    gammaStackCube.chordMultiplicity = gammaStackMultiplicity := by
  ext p
  fin_cases p <;> decide

/-- Recovering the exact signed counts `[1, -3, 1]` of `ThroughStateCube.euler` via the
general theorem `ThroughSurgeryCube.euler_pairCount`. -/
theorem gammaStackCube_euler (i : ℕ) (hi : i < 3) :
    ∑ S ∈ gammaStackCube.bottomLayerWithPairs i, (-1 : ℤ) ^ S.card = [1, -3, 1].getD i 0 := by
  rw [gammaStackCube.euler_pairCount gammaStackCube_spanned i]
  interval_cases i <;> decide

/-- Recovering the exact bottom-layer character `v^4 - 3 * v^2 + 1` on `ThroughStateCube.table`
via the general theorem `ThroughSurgeryCube.bottom_character`. -/
theorem gammaStackCube_character {R : Type*} [CommRing R] (v : R) :
    ∑ S ∈ gammaStackCube.bottomLayer, (-1 : R) ^ S.card * v ^ gammaStackCube.essentials S =
      v ^ 4 - 3 * v ^ 2 + 1 := by
  rw [gammaStackCube.bottom_character gammaStackCube_spanned v, ThroughState.throughChar_four]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X]

end ExoticS4.ThroughStateCharacter
