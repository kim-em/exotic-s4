/-
Paper X, Lemma 11.4 (lines 6970–7067): assembly of signed Euler character accounting, general-`r`
`ThroughSurgeryCube` bottom-layer extraction, cone perverse bounds, width-strictly-smaller sorted
filtrations, `CrossingStep` / `PlacedFiltration` constructors, and the `r = 4` `gammaStackCube`
instantiation.
-/
import ExoticS4.Paper.Heart.QuantumSorting
import ExoticS4.Paper.Heart.ThroughStateCharacter
import ExoticS4.Paper.Heart.FilteredSource
import ExoticS4.Paper.Heart.CubeFiltration

/-!
# Assembly of Lemma X:11.4

This module combines the components of Paper X, Lemma 11.4 (X 6970–7067):

1. **Signed Euler character and multiplicity accounting** (`ExoticS4.DGCat.eulerChar`):
   * `eulerChar χ l`: for any character map `χ : ι → A` into an abelian group `A`, assigns to a
     multiset of `ShiftLabel ι` the signed sum `∑ ⟨μ, a, b⟩, (-1)^a • χ μ`.
   * Exact additivity on `SimpleFiltration.append`, `StagedFiltration.simpleFiltration`,
     `SimpleFiltration.cone_hom`, and quantum-layer splitting (`exists_quantumTriangle`), plus
     exact invariance under `SimpleFiltration.sortQuantum` and `SimpleFiltration.sort` (since
     cancelled pairs `S`, `S[1]` have opposite homological signs).
   * Top-degree coefficient extraction (`coeff_eulerChar_top_pred`, `coeff_eulerChar_top_unique`,
     `count_eq_of_coeff_eulerChar_top`, `count_eq_one_of_coeff_eulerChar_top`): when all factors
     other than a unique monic degree-`r` label `μ₀` have character degree `< r`, the degree-`r`
     coefficient of `eulerChar χ l` equals `signedMultiplicity μ₀ l`, and when the `μ₀`-factors
     lie in a single perverse degree `d` and quantum shift `q`, it recovers `Multiset.count`
     exactly.

2. **Connecting `ThroughSurgeryCube` + `StagedFiltration` to `QuantumSorting`**:
   * `qshift_ge_of_throughSurgeryCube`, `filter_totalFactors_eq_sum_bottomLayer`: for a
     `StagedFiltration` indexed by the states `Finset E` of a `ThroughSurgeryCube r E` whose
     state factors satisfy `b₀ + |S| - c(S) ≤ x.2.2`, every factor has quantum shift `≥ b₀`, and
     the bottom-layer factors `·.2.2 ≤ b₀` come exclusively from `cube.bottomLayer` (the
     admissible states with `c(S) = |S|`).
   * `eulerChar_bottomFactors_of_throughSurgeryCube`,
     `eulerChar_bottomFactors_poly_of_throughSurgeryCube`: on a spanned `ThroughSurgeryCube r E`,
     the signed Euler character of the bottom quantum layer equals `throughChar r = Chebyshev.S r`
     (up to the base sign and peripheral factor `pP`), giving top-weight coefficient `±1` by
     `ThroughStateCharacter.coeff_throughChar_self`.
   * `StagedFiltration.exists_bottomQuantumLayer_of_throughSurgeryCube`,
     `StagedFiltration.bottomLayer_top_multiplicity_one`: extracts the bottom quantum layer via
     `QuantumSorting.exists_minQuantumLayer` (given `SimpleLabels`, `QuantumSemiorthogonal`, and
     a `ThroughSurgeryCube`-staged filtration), sorts it by perverse degree, and extracts
     top-weight multiplicity one.

3. **Conditional Lemma X:11.4 cone and filtration assembly** (`SurgeryCubeFiltration`):
   * Given a `SimpleFiltration` or `SurgeryCubeFiltration` of a stack `X` with `CohGE 0`,
     `QuantumSemiorthogonal`, `SimpleLabels`, and a `δ = 0`-injective socle map from a
     degree-zero filtered source `Y` into the extracted bottom quantum layer:
     - `BottomLayer.ofFiltration` + `BottomLayer.proj_injective` give `δ = 0`-injectivity of
       `D.proj`;
     - `SimpleFiltration.cone_ofElement_cohGE_of_injective` gives `CohGE 0` on the fiber `U`;
     - `SimpleFiltration.cone_ofElement_of_filtration` + `StagedFiltration.exists_factors` +
       `SortedFiltration.of_cohGE` give a `DGCat.SortedFiltration` of `U` starting at degree `0`
       whose factors all have strictly smaller width `< W_top`;
     - `SortedFiltration.series_cone_vacuumHom` lifts the result to `Series` of the placed cone.

4. **Wiring into `ThroughStateCube`, `CrossingStep`, and the `r = 4` `gammaStackCube`**:
   * `ofBitmask`, `bitmask_ofBitmask`, `ofBitmask_bitmask`, `gammaStackStates`: bijective bridge
     between `List.range 256` and `Finset (Fin 8)`.
   * `ThroughStateCube.toSurgeryCubeFiltration`: instantiates `SurgeryCubeFiltration` on
     `ThroughStateCharacter.gammaStackCube` (`r = 4`, `W_top = 8`).
   * `SurgeryCubeFiltration.stackFactors`, `SurgeryCubeFiltration.placedFiltration`,
     `ThroughStateCube.bottomLayer`, `ThroughStateCube.lemma11_4_placed`,
     `gammaStackCube_bottomLayer_eulerChar`: complete `r = 4` and general-`r` assembly wired into
     `StackFactors`, `PlacedFiltration`, and `CrossingStep`.
-/

noncomputable section

namespace ExoticS4

open Polynomial

/-! ### 1. Signed Euler character and multiplicity accounting -/

namespace DGCat

section EulerChar

variable {ι : Type}

/-- The signed Euler character of a multiset of shifted simple labels with respect to a
character map `χ : ι → A` into an abelian group `A`: each factor `(μ, a, b)` contributes
`(-1)^a • χ μ`, where `(-1)^a = Int.negOnePow a`. -/
def eulerChar {A : Type*} [AddCommGroup A] (χ : ι → A) (l : Multiset (ShiftLabel ι)) : A :=
  (l.map fun t => (t.2.1.negOnePow : ℤ) • χ t.1).sum

theorem negOnePow_sub_one (a : ℤ) : ((a - 1).negOnePow : ℤ) = -(a.negOnePow : ℤ) := by
  rw [sub_eq_add_neg, Int.negOnePow_add, Int.negOnePow_neg, Int.negOnePow_one]
  simp

theorem negOnePow_natCast_eq (n : ℕ) : ((n : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ n := by
  rw [Int.negOnePow_def]
  simp

theorem negOnePow_mul_self (a : ℤ) : (a.negOnePow : ℤ) * (a.negOnePow : ℤ) = 1 := by
  rcases Int.isUnit_iff.1 a.negOnePow.isUnit with h | h <;> rw [h] <;> norm_num

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

@[simp]
theorem eulerChar_zero (χ : ι → A) : eulerChar χ 0 = 0 := by
  simp [eulerChar]

@[simp]
theorem eulerChar_cons (χ : ι → A) (t : ShiftLabel ι) (l : Multiset (ShiftLabel ι)) :
    eulerChar χ (t ::ₘ l) = (t.2.1.negOnePow : ℤ) • χ t.1 + eulerChar χ l := by
  simp [eulerChar]

@[simp]
theorem eulerChar_singleton (χ : ι → A) (t : ShiftLabel ι) :
    eulerChar χ {t} = (t.2.1.negOnePow : ℤ) • χ t.1 := by
  simp [eulerChar]

@[simp]
theorem eulerChar_add (χ : ι → A) (l₁ l₂ : Multiset (ShiftLabel ι)) :
    eulerChar χ (l₁ + l₂) = eulerChar χ l₁ + eulerChar χ l₂ := by
  simp [eulerChar]

theorem eulerChar_listSum (χ : ι → A) (ls : List (Multiset (ShiftLabel ι))) :
    eulerChar χ ls.sum = (ls.map (eulerChar χ)).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih => simp [ih]

theorem eulerChar_finsetSum {α : Type*} (χ : ι → A) (s : Finset α)
    (f : α → Multiset (ShiftLabel ι)) :
    eulerChar χ (∑ a ∈ s, f a) = ∑ a ∈ s, eulerChar χ (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, eulerChar_add, ih, Finset.sum_insert ha]

theorem map_eulerChar (φ : A →+ B) (χ : ι → A) (l : Multiset (ShiftLabel ι)) :
    φ (eulerChar χ l) = eulerChar (fun μ => φ (χ μ)) l := by
  induction l using Multiset.induction with
  | empty => simp
  | cons t l ih => simp [ih, map_zsmul]

@[simp]
theorem eulerChar_map_susp (χ : ι → A) (l : Multiset (ShiftLabel ι)) :
    eulerChar χ (l.map ShiftLabel.susp) = -eulerChar χ l := by
  induction l using Multiset.induction with
  | empty => simp
  | cons t l ih =>
    rw [Multiset.map_cons, eulerChar_cons, eulerChar_cons, ih]
    change ((t.2.1 - 1).negOnePow : ℤ) • χ t.1 + -eulerChar χ l =
      -((t.2.1.negOnePow : ℤ) • χ t.1 + eulerChar χ l)
    rw [negOnePow_sub_one, neg_zsmul, neg_add]

theorem eulerChar_cone_hom (χ : ι → A) (l₁ l₂ : Multiset (ShiftLabel ι)) :
    eulerChar χ (l₁.map ShiftLabel.susp + l₂) = eulerChar χ l₂ - eulerChar χ l₁ := by
  rw [eulerChar_add, eulerChar_map_susp, sub_eq_add_neg, add_comm]

theorem eulerChar_cone (χ : ι → A) (t : ShiftLabel ι) (l : Multiset (ShiftLabel ι)) :
    eulerChar χ (t.susp ::ₘ l) = eulerChar χ l - (t.2.1.negOnePow : ℤ) • χ t.1 := by
  rw [eulerChar_cons]
  change ((t.2.1 - 1).negOnePow : ℤ) • χ t.1 + eulerChar χ l = _
  rw [negOnePow_sub_one, neg_zsmul, sub_eq_add_neg, add_comm]

theorem eulerChar_of_cancel (χ : ι → A) {l l' c : Multiset (ShiftLabel ι)}
    (hl : l = l' + c + c.map ShiftLabel.susp) : eulerChar χ l' = eulerChar χ l := by
  rw [hl, eulerChar_add, eulerChar_add, eulerChar_map_susp, add_assoc, add_neg_cancel, add_zero]

theorem eulerChar_filter_add_not (χ : ι → A) (p : ShiftLabel ι → Prop) [DecidablePred p]
    (l : Multiset (ShiftLabel ι)) :
    eulerChar χ l = eulerChar χ (l.filter p) + eulerChar χ (l.filter fun t => ¬ p t) := by
  rw [← eulerChar_add, Multiset.filter_add_not]

theorem eulerChar_quantumSplit (χ : ι → A) (a : ℤ) (l : Multiset (ShiftLabel ι)) :
    eulerChar χ l =
      eulerChar χ (l.filter (·.2.2 ≤ a)) + eulerChar χ (l.filter fun t => a < t.2.2) := by
  have h : l.filter (fun t : ShiftLabel ι => a < t.2.2) =
      l.filter (fun t : ShiftLabel ι => ¬ t.2.2 ≤ a) :=
    Multiset.filter_congr fun _ _ => not_le.symm
  rw [h, ← eulerChar_filter_add_not]

/-! #### Exact compatibility with `SimpleFiltration`, `StagedFiltration`, and sorting -/

section FiltrationEulerChar

variable {k : Type} [Field k] {P : DGCat k} {L : ι → P.Obj}

/-- Additivity of `eulerChar` on `SimpleFiltration.append`. -/
theorem SimpleFiltration.eulerChar_append (χ : ι → A) {l₁ l₂ : Multiset (ShiftLabel ι)}
    {e : ℤ} {N M : P.LeftModule} (φ : N.Hom M)
    (F₁ : SimpleFiltration L false l₁ e N)
    (F₂ : SimpleFiltration L false l₂ e (LeftModule.cone φ)) :
    SimpleFiltration L false (l₁ + l₂) e M ∧
      eulerChar χ (l₁ + l₂) = eulerChar χ l₁ + eulerChar χ l₂ :=
  ⟨SimpleFiltration.append φ F₁ F₂, eulerChar_add χ l₁ l₂⟩

/-- Additivity of `eulerChar` on `StagedFiltration.simpleFiltration`. -/
theorem StagedFiltration.eulerChar_simpleFiltration (χ : ι → A)
    {ls : List (Multiset (ShiftLabel ι))} {M : P.LeftModule}
    (F : StagedFiltration L ls M) (e : ℤ) :
    SimpleFiltration L false ls.sum e M ∧
      eulerChar χ ls.sum = (ls.map (eulerChar χ)).sum :=
  ⟨F.simpleFiltration e, eulerChar_listSum χ ls⟩

/-- Additivity of `eulerChar` on `SimpleFiltration.cone_hom`. -/
theorem SimpleFiltration.cone_hom_eulerChar (χ : ι → A) {l₁ l₂ : Multiset (ShiftLabel ι)}
    {e e₂ : ℤ} {N M : P.LeftModule} (F₁ : SimpleFiltration L false l₁ e N) (φ : N.Hom M)
    (F₂ : SimpleFiltration L false l₂ e₂ M) :
    SimpleFiltration L false (l₁.map ShiftLabel.susp + l₂) e (LeftModule.cone φ) ∧
      eulerChar χ (l₁.map ShiftLabel.susp + l₂) = eulerChar χ l₂ - eulerChar χ l₁ :=
  ⟨F₁.cone_hom φ F₂, eulerChar_cone_hom χ l₁ l₂⟩

/-- Invariance of `eulerChar` under perverse sorting (`SimpleFiltration.sort`). -/
theorem SimpleFiltration.sort_preserving_eulerChar (S : P.SimpleLabels L) (χ : ι → A)
    {l : Multiset (ShiftLabel ι)} {e : ℤ} {M : P.LeftModule}
    (F : SimpleFiltration L false l e M) :
    ∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ), SimpleFiltration L true l' e' M ∧
      (∀ x ∈ l', x ∈ l) ∧ eulerChar χ l' = eulerChar χ l := by
  obtain ⟨l', c, e', F', hl⟩ := F.sort S
  refine ⟨l', e', F', fun x hx => ?_, eulerChar_of_cancel χ hl⟩
  rw [hl]
  exact Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl hx)))

/-- Invariance of `eulerChar` under quantum sorting and additivity across the quantum triangle
(`SimpleFiltration.sortQuantum` and `SimpleFiltration.exists_quantumTriangle`). -/
theorem SimpleFiltration.exists_quantumTriangle_eulerChar (Q : P.QuantumSemiorthogonal L)
    (χ : ι → A) {l : Multiset (ShiftLabel ι)} {e : ℤ} {W : P.LeftModule}
    (F : SimpleFiltration L false l e W) (a : ℤ) :
    ∃ (B : P.LeftModule) (u : B.Hom W),
      SimpleFiltration L false (l.filter (·.2.2 ≤ a)) 0 B ∧
      SimpleFiltration L false (l.filter fun t => a < t.2.2) 0 (LeftModule.cone u) ∧
      eulerChar χ l =
        eulerChar χ (l.filter (·.2.2 ≤ a)) + eulerChar χ (l.filter fun t => a < t.2.2) := by
  obtain ⟨B, u, FB, FC⟩ := F.exists_quantumTriangle Q a
  exact ⟨B, u, FB, FC, eulerChar_quantumSplit χ a l⟩

/-- `eulerChar` accounting for `SimpleFiltration.sort_of_cohGE_of_factors`: the sorted
filtration `l'` of the cone `U` has `eulerChar χ l' = eulerChar χ l - eulerChar χ T`. -/
theorem SimpleFiltration.sort_of_cohGE_of_factors_eulerChar [DecidableEq ι]
    (S : P.SimpleLabels L) (χ : ι → A) {l T : Multiset (ShiftLabel ι)} {e d : ℤ}
    {U : P.LeftModule} (F : SimpleFiltration L false (T.map ShiftLabel.susp + l) e U)
    (hT : ∀ t ∈ T, t.deg = d) (hU : ∀ ν, (U.obj (L ν)).CohGE d)
    (hcount : ∀ t ∈ T, l.count t = T.count t) (h2 : ∀ t ∈ T, t.susp.susp ∉ l) :
    ∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ), SimpleFiltration L true l' e' U ∧
      (∀ x ∈ l', x ∈ l ∧ x ∉ T) ∧ eulerChar χ l' = eulerChar χ l - eulerChar χ T := by
  obtain ⟨l', c, e', F', hl⟩ := F.sort S
  have hdeg := F'.forall_deg_ge S hU
  have hE : ∀ x, Multiset.count x (T.map ShiftLabel.susp) + Multiset.count x l =
      Multiset.count x l' + Multiset.count x c + Multiset.count x (c.map ShiftLabel.susp) :=
    fun x => by rw [← Multiset.count_add, hl, Multiset.count_add, Multiset.count_add]
  have hmap : ∀ (m : Multiset (ShiftLabel ι)) (x : ShiftLabel ι),
      Multiset.count x.susp (m.map ShiftLabel.susp) = Multiset.count x m := fun m x =>
    Multiset.count_map_eq_count' _ _ ShiftLabel.susp_injective x
  have hsd : ∀ x : ShiftLabel ι, x.susp.deg = x.deg - 1 := fun x => by
    change x.2.1 - 1 + x.2.2 = x.2.1 + x.2.2 - 1
    ring
  have hnotT : ∀ x : ShiftLabel ι, x.deg ≠ d - 1 → Multiset.count x (T.map ShiftLabel.susp) = 0 :=
    fun x hx => Multiset.count_eq_zero.2 fun hmem => by
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hmem
      exact hx (by rw [hsd, hT t ht])
  refine ⟨l', e', F', fun x hx => ⟨?_, fun hxT => ?_⟩, ?_⟩
  · have hx' : x ∈ T.map ShiftLabel.susp + l := by
      rw [hl]
      exact Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl hx)))
    rcases Multiset.mem_add.1 hx' with h | h
    · exact absurd h (Multiset.count_eq_zero.1 (hnotT x (by have := hdeg x hx; omega)))
    · exact h
  · have hxd := hT x hxT
    have h0 : Multiset.count x.susp l' = 0 := Multiset.count_eq_zero.2 fun hmem => by
      have := hdeg _ hmem
      have := hsd x
      omega
    have e1 := hE x.susp
    rw [hmap T, hmap c, h0, zero_add] at e1
    have e2 := hE x.susp.susp
    rw [hnotT x.susp.susp (by have := hsd x; have := hsd x.susp; omega),
      Multiset.count_eq_zero.2 (h2 x hxT), hmap c] at e2
    have e3 := hE x
    rw [hnotT x (by omega), hcount x hxT] at e3
    have hpos : 0 < Multiset.count x l' := Multiset.count_pos.2 hx
    omega
  · exact (eulerChar_of_cancel χ hl).trans (eulerChar_cone_hom χ T l)

end FiltrationEulerChar

/-! #### Polynomial coefficients and top-weight multiplicity extraction -/

section TopDegreeExtraction

variable {R : Type*} [CommRing R]

/-- The `n`-th polynomial coefficient of `eulerChar χ l` equals the signed Euler sum of the
`n`-th coefficients of `χ`. -/
theorem coeff_eulerChar (χ : ι → R[X]) (l : Multiset (ShiftLabel ι)) (n : ℕ) :
    (eulerChar χ l).coeff n = eulerChar (fun μ => (χ μ).coeff n) l :=
  map_eulerChar (Polynomial.lcoeff R n).toAddMonoidHom χ l

/-- Evaluating `eulerChar χ l` at `v : R` commutes with `eulerChar`. -/
theorem aeval_eulerChar {S : Type*} [CommRing S] [Algebra R S] (v : S) (χ : ι → R[X])
    (l : Multiset (ShiftLabel ι)) :
    Polynomial.aeval v (eulerChar χ l) = eulerChar (fun μ => Polynomial.aeval v (χ μ)) l :=
  map_eulerChar (Polynomial.aeval v).toAddMonoidHom χ l

/-- The signed multiplicity of labels satisfying a predicate `p : ι → Prop` in a multiset `l`
of shifted simple labels. -/
def signedMultiplicityPred (p : ι → Prop) [DecidablePred p] (l : Multiset (ShiftLabel ι)) : ℤ :=
  ((l.filter fun t => p t.1).map fun t => (t.2.1.negOnePow : ℤ)).sum

/-- The signed multiplicity of a specific simple label `μ₀ : ι` in a multiset `l` of shifted
simple labels. -/
def signedMultiplicity [DecidableEq ι] (μ₀ : ι) (l : Multiset (ShiftLabel ι)) : ℤ :=
  signedMultiplicityPred (· = μ₀) l

theorem signedMultiplicityPred_zero (p : ι → Prop) [DecidablePred p] :
    signedMultiplicityPred p 0 = 0 := by
  simp [signedMultiplicityPred]

theorem signedMultiplicityPred_add (p : ι → Prop) [DecidablePred p]
    (l₁ l₂ : Multiset (ShiftLabel ι)) :
    signedMultiplicityPred p (l₁ + l₂) =
      signedMultiplicityPred p l₁ + signedMultiplicityPred p l₂ := by
  simp [signedMultiplicityPred]

/-- **Top-degree coefficient extraction for a predicate `p` of top-width labels**: if every
factor in `l` satisfying `p` has `coeff r = 1` and every factor failing `p` has `coeff r = 0`,
then `(eulerChar χ l).coeff r` equals `signedMultiplicityPred p l` (cast to `R`). -/
theorem coeff_eulerChar_top_pred (χ : ι → R[X]) (r : ℕ) (p : ι → Prop) [DecidablePred p]
    {l : Multiset (ShiftLabel ι)}
    (htop : ∀ t ∈ l, p t.1 → (χ t.1).coeff r = 1)
    (hlow : ∀ t ∈ l, ¬ p t.1 → (χ t.1).coeff r = 0) :
    (eulerChar χ l).coeff r = (signedMultiplicityPred p l : R) := by
  rw [coeff_eulerChar, eulerChar_filter_add_not (p := fun t : ShiftLabel ι => p t.1)]
  have hzero : eulerChar (fun μ => (χ μ).coeff r) (l.filter fun t => ¬ p t.1) = 0 := by
    unfold eulerChar
    apply Multiset.sum_eq_zero
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨htl, htp⟩ := Multiset.mem_filter.1 ht
    dsimp only
    rw [hlow t htl htp, smul_zero]
  rw [hzero, add_zero]
  unfold eulerChar signedMultiplicityPred
  have hmap : ((l.filter fun t => p t.1).map fun t => (t.2.1.negOnePow : ℤ) • (χ t.1).coeff r) =
      ((l.filter fun t => p t.1).map fun t => ((t.2.1.negOnePow : ℤ) : R)) := by
    refine Multiset.map_congr rfl fun t ht => ?_
    obtain ⟨htl, htp⟩ := Multiset.mem_filter.1 ht
    rw [htop t htl htp, zsmul_one]
  rw [hmap]
  rw [show ((l.filter fun t => p t.1).map fun t => ((t.2.1.negOnePow : ℤ) : R)) =
      (((l.filter fun t => p t.1).map fun t => (t.2.1.negOnePow : ℤ)).map (Int.cast : ℤ → R)) by
    rw [Multiset.map_map]; rfl]
  exact (Int.cast_multiset_sum _).symm

/-- Top-degree coefficient extraction for a predicate `p` whose non-`p` factors have
`natDegree < r`. -/
theorem coeff_eulerChar_top_of_natDegree_lt (χ : ι → R[X]) (r : ℕ) (p : ι → Prop)
    [DecidablePred p] {l : Multiset (ShiftLabel ι)}
    (htop : ∀ t ∈ l, p t.1 → (χ t.1).Monic ∧ (χ t.1).natDegree = r)
    (hlow : ∀ t ∈ l, ¬ p t.1 → (χ t.1).natDegree < r) :
    (eulerChar χ l).coeff r = (signedMultiplicityPred p l : R) := by
  refine coeff_eulerChar_top_pred χ r p (fun t ht hp => ?_) (fun t ht hp => ?_)
  · obtain ⟨hmon, hdeg⟩ := htop t ht hp
    rw [← hdeg]
    exact hmon.leadingCoeff
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hlow t ht hp)

/-- **Top-degree coefficient extraction for a unique monic degree-`r` label `μ₀`**: if `χ μ₀` is
monic of degree `r` and every other factor in `l` has `natDegree < r`, then the degree-`r`
coefficient of `eulerChar χ l` determines `signedMultiplicity μ₀ l`. -/
theorem coeff_eulerChar_top_unique [DecidableEq ι] (χ : ι → R[X]) (r : ℕ) (μ₀ : ι)
    {l : Multiset (ShiftLabel ι)} (hmon : (χ μ₀).Monic) (hdeg : (χ μ₀).natDegree = r)
    (hlow : ∀ t ∈ l, t.1 ≠ μ₀ → (χ t.1).natDegree < r) :
    (eulerChar χ l).coeff r = (signedMultiplicity μ₀ l : R) :=
  coeff_eulerChar_top_of_natDegree_lt χ r (· = μ₀)
    (fun _ _ hEq => hEq ▸ ⟨hmon, hdeg⟩) hlow

/-- When all `p`-factors in `l` lie in a single homological degree `a₀`,
`signedMultiplicityPred p l` equals `(-1)^a₀ * (l.filter (p ·.1)).card`. -/
theorem signedMultiplicityPred_eq_mul_card_of_hdeg (p : ι → Prop) [DecidablePred p]
    {l : Multiset (ShiftLabel ι)} {a₀ : ℤ}
    (hh : ∀ t ∈ l, p t.1 → t.2.1 = a₀) :
    signedMultiplicityPred p l = (a₀.negOnePow : ℤ) * ((l.filter fun t => p t.1).card : ℤ) := by
  unfold signedMultiplicityPred
  have hmap : ((l.filter fun t => p t.1).map fun t => (t.2.1.negOnePow : ℤ)) =
      (l.filter fun t => p t.1).map (fun _ => (a₀.negOnePow : ℤ)) := by
    refine Multiset.map_congr rfl fun t ht => ?_
    obtain ⟨htl, htp⟩ := Multiset.mem_filter.1 ht
    rw [hh t htl htp]
  rw [hmap, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_comm]

/-- When all `μ₀`-factors in `l` lie in a single perverse degree `d` and quantum shift `q`,
every such factor equals `(μ₀, d - q, q)` and `signedMultiplicity μ₀ l` recovers exact
`Multiset.count (μ₀, d - q, q) l`. -/
theorem signedMultiplicity_eq_mul_count_of_deg_qshift [DecidableEq ι] (μ₀ : ι)
    {l : Multiset (ShiftLabel ι)} {d q : ℤ}
    (hdq : ∀ t ∈ l, t.1 = μ₀ → t.deg = d ∧ t.2.2 = q) :
    signedMultiplicity μ₀ l = ((d - q).negOnePow : ℤ) * (l.count (μ₀, d - q, q) : ℤ) := by
  have hh : ∀ t ∈ l, t.1 = μ₀ → t.2.1 = d - q := by
    intro t ht hμ
    obtain ⟨hd, hq⟩ := hdq t ht hμ
    have hdeg : t.2.1 + t.2.2 = d := hd
    omega
  rw [signedMultiplicity, signedMultiplicityPred_eq_mul_card_of_hdeg (· = μ₀) hh]
  congr 2
  have hfilt : l.filter (fun t : ShiftLabel ι => t.1 = μ₀) =
      l.filter (fun t : ShiftLabel ι => t = (μ₀, d - q, q)) := by
    refine Multiset.filter_congr fun t ht => ?_
    constructor
    · intro hμ
      obtain ⟨hd, hq⟩ := hdq t ht hμ
      have ha : t.2.1 = d - q := hh t ht hμ
      rcases t with ⟨μ, a, b⟩
      simp only at hμ ha hq
      subst hμ; subst ha; subst hq
      rfl
    · rintro rfl
      rfl
  rw [hfilt, Multiset.count_eq_card_filter_eq]
  congr 1
  exact Multiset.filter_congr fun _ _ => eq_comm

/-- **Exact `Multiset.count` recovery from the top-degree Euler character coefficient** over
`ℤ[X]`: when `χ μ₀` is monic of degree `r`, all other factors in `l` have `natDegree < r`, and
all `μ₀`-factors in `l` lie in a single perverse degree `d` and quantum shift `q`, the signed
top coefficient of `eulerChar χ l` equals `l.count (μ₀, d - q, q)`. -/
theorem count_eq_of_coeff_eulerChar_top [DecidableEq ι] (χ : ι → ℤ[X]) (r : ℕ) (μ₀ : ι)
    {l : Multiset (ShiftLabel ι)} {d q : ℤ}
    (hmon : (χ μ₀).Monic) (hdeg : (χ μ₀).natDegree = r)
    (hlow : ∀ t ∈ l, t.1 ≠ μ₀ → (χ t.1).natDegree < r)
    (hdq : ∀ t ∈ l, t.1 = μ₀ → t.deg = d ∧ t.2.2 = q) :
    ((d - q).negOnePow : ℤ) * (eulerChar χ l).coeff r = (l.count (μ₀, d - q, q) : ℤ) := by
  have htop := coeff_eulerChar_top_unique χ r μ₀ hmon hdeg hlow
  rw [Int.cast_id] at htop
  rw [htop, signedMultiplicity_eq_mul_count_of_deg_qshift μ₀ hdq, ← mul_assoc,
    negOnePow_mul_self, one_mul]

/-- Multiplicity-one corollary: when `(eulerChar χ l).coeff r = ((d - q).negOnePow : ℤ)` under
the hypotheses of `count_eq_of_coeff_eulerChar_top`, the label `(μ₀, d - q, q)` occurs with
exact multiplicity `1` in `l`. -/
theorem count_eq_one_of_coeff_eulerChar_top [DecidableEq ι] (χ : ι → ℤ[X]) (r : ℕ) (μ₀ : ι)
    {l : Multiset (ShiftLabel ι)} {d q : ℤ}
    (hmon : (χ μ₀).Monic) (hdeg : (χ μ₀).natDegree = r)
    (hlow : ∀ t ∈ l, t.1 ≠ μ₀ → (χ t.1).natDegree < r)
    (hdq : ∀ t ∈ l, t.1 = μ₀ → t.deg = d ∧ t.2.2 = q)
    (hcoeff : (eulerChar χ l).coeff r = ((d - q).negOnePow : ℤ)) :
    l.count (μ₀, d - q, q) = 1 := by
  have h := count_eq_of_coeff_eulerChar_top χ r μ₀ hmon hdeg hlow hdq
  rw [hcoeff, negOnePow_mul_self] at h
  exact Int.ofNat.inj h.symm

/-- Given `hlow` (all labels `≠ μ₀` have polynomial degree `< r`) and `hne` (the `r`-th
coefficient of `eulerChar χ l` is nonzero), `μ₀` appears in `l` (without any single-degree
assumption). -/
theorem exists_mem_of_coeff_eulerChar_top_ne_zero (χ : ι → R[X]) (r : ℕ) (μ₀ : ι)
    {l : Multiset (ShiftLabel ι)}
    (hlow : ∀ t ∈ l, t.1 ≠ μ₀ → (χ t.1).natDegree < r)
    (hne : (eulerChar χ l).coeff r ≠ 0) :
    ∃ t ∈ l, t.1 = μ₀ := by
  by_contra hnone
  push Not at hnone
  apply hne
  rw [coeff_eulerChar]
  unfold eulerChar
  apply Multiset.sum_eq_zero
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  dsimp only
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hlow t ht (hnone t ht)), smul_zero]

end TopDegreeExtraction

end EulerChar

/-! ### 2. Connecting `ThroughSurgeryCube` + `StagedFiltration` to `QuantumSorting` -/

section SurgeryCubeQuantumBridge

open ExoticS4.ThroughStateCharacter

variable {ι E : Type} [Fintype E] [DecidableEq E] {r : ℕ}

private theorem filter_listMap_sum {α β : Type*} (p : β → Prop) [DecidablePred p]
    (xs : List α) (f : α → Multiset β) :
    ((xs.map f).sum).filter p = (xs.map fun a => (f a).filter p).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Multiset.filter_add]

private theorem listMap_sum_eq_finsetSum {α β : Type*} [Fintype α]
    [AddCommMonoid β] (xs : List α) (hnodup : xs.Nodup) (hcover : ∀ a : α, a ∈ xs)
    (f : α → β) : (xs.map f).sum = ∑ a : α, f a := by
  classical
  have htoFinset : xs.toFinset = Finset.univ := by
    ext a
    simp [hcover a]
  rw [← htoFinset, List.sum_toFinset _ hnodup]

/-- Under the cube quantum-shift lower bound `b₀ + |S| - c(S) ≤ x.2.2`, every factor of every
state in a `ThroughSurgeryCube` has quantum shift at least `b₀` (by `c(S) ≤ |S|`, X 7019–7020). -/
theorem qshift_ge_of_throughSurgeryCube (cube : ThroughSurgeryCube r E)
    (states : List (Finset E)) (fac : Finset E → Multiset (ShiftLabel ι)) (b₀ : ℤ)
    (hq : ∀ S : Finset E, ∀ x ∈ fac S, b₀ + (S.card : ℤ) - (cube.contractibles S : ℤ) ≤ x.2.2) :
    ∀ x ∈ (states.map fac).sum, b₀ ≤ x.2.2 := by
  intro x hx
  obtain ⟨m, hm, hxm⟩ := StagedFiltration.exists_mem_of_mem_sum hx
  obtain ⟨S, -, rfl⟩ := List.mem_map.mp hm
  have hc : cube.contractibles S ≤ S.card := cube.contractibles_le S
  have h1 := hq S x hxm
  omega

/-- Every state outside `cube.bottomLayer` (`c(S) < |S|`) contributes no factors of quantum
shift `≤ b₀`. -/
theorem filter_eq_zero_of_not_mem_bottomLayer (cube : ThroughSurgeryCube r E)
    (fac : Finset E → Multiset (ShiftLabel ι)) (b₀ : ℤ)
    (hq : ∀ S : Finset E, ∀ x ∈ fac S, b₀ + (S.card : ℤ) - (cube.contractibles S : ℤ) ≤ x.2.2)
    {S : Finset E} (hS : S ∉ cube.bottomLayer) :
    (fac S).filter (·.2.2 ≤ b₀) = 0 := by
  rw [Multiset.filter_eq_nil]
  intro x hx hle
  have hne : cube.contractibles S ≠ S.card := by
    simpa [ThroughSurgeryCube.bottomLayer] using hS
  have hlt : cube.contractibles S < S.card := lt_of_le_of_ne (cube.contractibles_le S) hne
  have h1 := hq S x hx
  omega

/-- **Bottom-layer localization to `cube.bottomLayer`** (X 7019–7035): filtering the total
factors of a cube-staged filtration to quantum shifts `≤ b₀` (equivalently `= b₀`) keeps
exclusively the quantum-shift-`b₀` factors of the admissible states `S ∈ cube.bottomLayer`. -/
theorem filter_totalFactors_eq_sum_bottomLayer (cube : ThroughSurgeryCube r E)
    (states : List (Finset E)) (hnodup : states.Nodup) (hcover : ∀ S : Finset E, S ∈ states)
    (fac : Finset E → Multiset (ShiftLabel ι)) (b₀ : ℤ)
    (hq : ∀ S : Finset E, ∀ x ∈ fac S, b₀ + (S.card : ℤ) - (cube.contractibles S : ℤ) ≤ x.2.2) :
    ((states.map fac).sum).filter (·.2.2 ≤ b₀) =
      ∑ S ∈ cube.bottomLayer, (fac S).filter (·.2.2 = b₀) := by
  rw [filter_listMap_sum, listMap_sum_eq_finsetSum states hnodup hcover]
  rw [← Finset.sum_subset (Finset.subset_univ cube.bottomLayer)]
  · refine Finset.sum_congr rfl fun S hS => ?_
    have hcb : cube.contractibles S = S.card := (Finset.mem_filter.1 hS).2
    refine Multiset.filter_congr fun x hx => ?_
    have h1 := hq S x hx
    rw [hcb] at h1
    omega
  · intro S _ hS
    exact filter_eq_zero_of_not_mem_bottomLayer cube fac b₀ hq hS

/-- Every factor in the bottom quantum layer comes from an admissible state `S ∈ cube.bottomLayer`
(X 7024–7035). -/
theorem exists_bottomState_of_mem_bottomFactors (cube : ThroughSurgeryCube r E)
    (states : List (Finset E)) (hnodup : states.Nodup) (hcover : ∀ S : Finset E, S ∈ states)
    (fac : Finset E → Multiset (ShiftLabel ι)) (b₀ : ℤ)
    (hq : ∀ S : Finset E, ∀ x ∈ fac S, b₀ + (S.card : ℤ) - (cube.contractibles S : ℤ) ≤ x.2.2)
    {x : ShiftLabel ι} (hx : x ∈ ((states.map fac).sum).filter (·.2.2 ≤ b₀)) :
    ∃ S ∈ cube.bottomLayer, cube.IsAdmissible S ∧ x ∈ (fac S).filter (·.2.2 = b₀) := by
  rw [filter_totalFactors_eq_sum_bottomLayer cube states hnodup hcover fac b₀ hq] at hx
  have haux : ∀ (s : Finset (Finset E)) (f : Finset E → Multiset (ShiftLabel ι)),
      x ∈ ∑ S ∈ s, f S → ∃ S ∈ s, x ∈ f S := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Multiset.mem_add]
      rintro (h | h)
      · exact ⟨a, Finset.mem_insert_self a s, h⟩
      · obtain ⟨S, hS, hxS⟩ := ih h
        exact ⟨S, Finset.mem_insert_of_mem hS, hxS⟩
  obtain ⟨S, hS, hxS⟩ := haux cube.bottomLayer (fun S => (fac S).filter (·.2.2 = b₀)) hx
  have hadm : cube.IsAdmissible S := (cube.bottom_iff S).1 (Finset.mem_filter.1 hS).2
  exact ⟨S, hS, hadm, hxS⟩

/-- **Signed Euler character of the bottom quantum layer of a spanned `ThroughSurgeryCube`**
(X 7045–7053): over any commutative ring `R`, if each bottom state `S ∈ cube.bottomLayer`
contributes `(-1)^{a₀ + |S|} * v^{essentials S} * pP` to the bottom quantum shift `b₀`, then the
signed Euler character of the bottom layer equals
`(-1)^{a₀} • (aeval v (throughChar r) * pP) = (-1)^{a₀} • (aeval v (Chebyshev.S ℤ r) * pP)`. -/
theorem eulerChar_bottomFactors_of_throughSurgeryCube {R : Type*} [CommRing R]
    (cube : ThroughSurgeryCube r E)
    (hspan : ∀ p : Fin (r - 1), ∃ e : E, cube.annulus e = some p)
    (states : List (Finset E)) (hnodup : states.Nodup) (hcover : ∀ S : Finset E, S ∈ states)
    (fac : Finset E → Multiset (ShiftLabel ι)) (b₀ a₀ : ℤ) (χ : ι → R) (v pP : R)
    (hq : ∀ S : Finset E, ∀ x ∈ fac S, b₀ + (S.card : ℤ) - (cube.contractibles S : ℤ) ≤ x.2.2)
    (hchar : ∀ S ∈ cube.bottomLayer,
      eulerChar χ ((fac S).filter (·.2.2 = b₀)) =
        (a₀.negOnePow : ℤ) • (((-1 : R) ^ S.card * v ^ cube.essentials S) * pP)) :
    eulerChar χ (((states.map fac).sum).filter (·.2.2 ≤ b₀)) =
      (a₀.negOnePow : ℤ) • (Polynomial.aeval v (PageTrace.ThroughState.throughChar r) * pP) ∧
    eulerChar χ (((states.map fac).sum).filter (·.2.2 ≤ b₀)) =
      (a₀.negOnePow : ℤ) • (Polynomial.aeval v (Polynomial.Chebyshev.S ℤ r) * pP) := by
  have h1 : eulerChar χ (((states.map fac).sum).filter (·.2.2 ≤ b₀)) =
      (a₀.negOnePow : ℤ) • (Polynomial.aeval v (PageTrace.ThroughState.throughChar r) * pP) := by
    rw [filter_totalFactors_eq_sum_bottomLayer cube states hnodup hcover fac b₀ hq,
      eulerChar_finsetSum, Finset.sum_congr rfl hchar, ← Finset.smul_sum, ← Finset.sum_mul,
      cube.bottom_character hspan v]
  exact ⟨h1, by rw [h1, PageTrace.ThroughState.throughChar_eq_S]⟩

/-- **Polynomial (`ℤ[X]`) bottom-layer Euler character and top-weight coefficient `±1`**
(X 7049–7061): when each bottom state `S` carries `(-1)^{a₀ + |S|} X^{essentials S}` in `ℤ[X]`,
the bottom quantum layer has signed Euler character `(-1)^{a₀} • throughChar r = (-1)^{a₀} • S_r`,
with `X^r`-coefficient `(-1)^{a₀}` (in particular `1` when `a₀ = 0` or `Even a₀`). -/
theorem eulerChar_bottomFactors_poly_of_throughSurgeryCube (cube : ThroughSurgeryCube r E)
    (hspan : ∀ p : Fin (r - 1), ∃ e : E, cube.annulus e = some p)
    (states : List (Finset E)) (hnodup : states.Nodup) (hcover : ∀ S : Finset E, S ∈ states)
    (fac : Finset E → Multiset (ShiftLabel ι)) (b₀ a₀ : ℤ) (χ : ι → ℤ[X])
    (hq : ∀ S : Finset E, ∀ x ∈ fac S, b₀ + (S.card : ℤ) - (cube.contractibles S : ℤ) ≤ x.2.2)
    (hchar : ∀ S ∈ cube.bottomLayer,
      eulerChar χ ((fac S).filter (·.2.2 = b₀)) =
        (a₀.negOnePow : ℤ) •
          (Polynomial.C ((-1 : ℤ) ^ S.card) * Polynomial.X ^ cube.essentials S)) :
    eulerChar χ (((states.map fac).sum).filter (·.2.2 ≤ b₀)) =
      (a₀.negOnePow : ℤ) • PageTrace.ThroughState.throughChar r ∧
    eulerChar χ (((states.map fac).sum).filter (·.2.2 ≤ b₀)) =
      (a₀.negOnePow : ℤ) • Polynomial.Chebyshev.S ℤ r ∧
    (eulerChar χ (((states.map fac).sum).filter (·.2.2 ≤ b₀))).coeff r = (a₀.negOnePow : ℤ) := by
  have hchar' : ∀ S ∈ cube.bottomLayer,
      eulerChar χ ((fac S).filter (·.2.2 = b₀)) =
        (a₀.negOnePow : ℤ) • (((-1 : ℤ[X]) ^ S.card * Polynomial.X ^ cube.essentials S) * 1) := by
    intro S hS
    rw [hchar S hS, mul_one, map_pow, map_neg, map_one]
  obtain ⟨h1, _⟩ := eulerChar_bottomFactors_of_throughSurgeryCube (R := ℤ[X]) cube hspan
    states hnodup hcover fac b₀ a₀ χ Polynomial.X 1 hq hchar'
  have heval : ∀ f : ℤ →+* ℤ[X],
      Polynomial.eval₂ f Polynomial.X (PageTrace.ThroughState.throughChar r) =
        PageTrace.ThroughState.throughChar r := by
    intro f
    rw [RingHom.ext_int f Polynomial.C]
    exact Polynomial.eval₂_C_X
  rw [Polynomial.aeval_def, heval, mul_one] at h1
  have hS : eulerChar χ (((states.map fac).sum).filter (·.2.2 ≤ b₀)) =
      (a₀.negOnePow : ℤ) • Polynomial.Chebyshev.S ℤ r := by
    rw [h1, PageTrace.ThroughState.throughChar_eq_S]
  refine ⟨h1, hS, ?_⟩
  rw [h1]
  change (Polynomial.lcoeff ℤ r) ((a₀.negOnePow : ℤ) • PageTrace.ThroughState.throughChar r) = _
  rw [map_zsmul, Polynomial.lcoeff_apply, coeff_throughChar_self r, smul_eq_mul, mul_one]

section CategoricalQuantumBridge

variable {k : Type} [Field k] {P : DGCat k} {L : ι → P.Obj}

/-- **Bottom quantum layer extraction from a `ThroughSurgeryCube`-staged filtration**
(X 6988–7001, 7019–7035): given `SimpleLabels`, `QuantumSemiorthogonal`, a `ThroughSurgeryCube`
with complete state list, and a staged filtration with `CohGE 0` at every simple, combines
`StagedFiltration.simpleFiltration`, `ThroughSurgeryCube.contractibles_le`,
`ThroughSurgeryCube.bottom_iff`, and `SimpleFiltration.exists_minQuantumLayer`. -/
theorem StagedFiltration.exists_bottomQuantumLayer_of_throughSurgeryCube
    (S : P.SimpleLabels L) (Q : P.QuantumSemiorthogonal L)
    (cube : ThroughSurgeryCube r E) (states : List (Finset E))
    (hnodup : states.Nodup) (hcover : ∀ s : Finset E, s ∈ states)
    (fac : Finset E → Multiset (ShiftLabel ι)) (b₀ : ℤ) {M : P.LeftModule}
    (F : StagedFiltration L (states.map fac) M)
    (hq : ∀ s : Finset E, ∀ x ∈ fac s, b₀ + (s.card : ℤ) - (cube.contractibles s : ℤ) ≤ x.2.2)
    (hM : ∀ ν, (M.obj (L ν)).CohGE 0) :
    ∃ (B : P.LeftModule) (u : B.Hom M),
      SimpleFiltration L false (∑ s ∈ cube.bottomLayer, (fac s).filter (·.2.2 = b₀)) 0 B ∧
      SimpleFiltration L false (((states.map fac).sum).filter fun t => b₀ < t.2.2) 0
        (LeftModule.cone u) ∧
      (∀ ν, (B.obj (L ν)).CohGE 0) ∧
      (∀ ν, ∀ ξ ∈ (B.obj (L ν)).Hδ 0, (u.app (L ν)).mapH ξ = 0 → ξ = 0) := by
  have hmin := qshift_ge_of_throughSurgeryCube cube states fac b₀ hq
  obtain ⟨B, u, FB, FC, hB, hinj⟩ := (F.simpleFiltration 0).exists_bottomQuantumLayer S Q b₀ hM
  rw [filter_totalFactors_eq_sum_bottomLayer cube states hnodup hcover fac b₀ hq] at FB
  exact ⟨B, u, FB, FC, hB, hinj⟩

/-- **Top-weight multiplicity one in the perverse-sorted bottom quantum layer** (X 7049–7061):
sorting the extracted bottom quantum layer `B` by perverse degree preserves its signed Euler
character `(-1)^{a₀} • throughChar r`, forces all surviving factors to satisfy `0 ≤ t.deg` and
`t.2.2 = b₀`, and recovers exact multiplicity `1` for `(μ₀, -b₀, b₀)` when `μ₀` is the unique
monic degree-`r` simple and its factors in `B` lie in perverse degree `0` with `a₀ = -b₀`. -/
theorem StagedFiltration.bottomLayer_top_multiplicity_one [DecidableEq ι]
    (S : P.SimpleLabels L) (Q : P.QuantumSemiorthogonal L)
    (cube : ThroughSurgeryCube r E)
    (hspan : ∀ p : Fin (r - 1), ∃ e : E, cube.annulus e = some p)
    (states : List (Finset E)) (hnodup : states.Nodup) (hcover : ∀ s : Finset E, s ∈ states)
    (fac : Finset E → Multiset (ShiftLabel ι)) (b₀ a₀ : ℤ) (χ : ι → ℤ[X]) {M : P.LeftModule}
    (F : StagedFiltration L (states.map fac) M)
    (hq : ∀ s : Finset E, ∀ x ∈ fac s, b₀ + (s.card : ℤ) - (cube.contractibles s : ℤ) ≤ x.2.2)
    (hchar : ∀ s ∈ cube.bottomLayer,
      eulerChar χ ((fac s).filter (·.2.2 = b₀)) =
        (a₀.negOnePow : ℤ) • (Polynomial.C ((-1 : ℤ) ^ s.card) * Polynomial.X ^ cube.essentials s))
    (hM : ∀ ν, (M.obj (L ν)).CohGE 0) :
    let B := (F.simpleFiltration 0).quantumLayer Q b₀
    ∃ (lB' : Multiset (ShiftLabel ι)) (eB' : ℤ),
      SimpleFiltration L true lB' eB' B ∧
      (∀ t ∈ lB', 0 ≤ t.deg ∧ t.2.2 = b₀) ∧
      eulerChar χ lB' = (a₀.negOnePow : ℤ) • PageTrace.ThroughState.throughChar r ∧
      (eulerChar χ lB').coeff r = (a₀.negOnePow : ℤ) ∧
      (∀ (μ₀ : ι), (χ μ₀).Monic → (χ μ₀).natDegree = r →
        (∀ t ∈ lB', t.1 ≠ μ₀ → (χ t.1).natDegree < r) →
        signedMultiplicity μ₀ lB' = (a₀.negOnePow : ℤ) ∧
        (a₀ = -b₀ → (∀ t ∈ lB', t.1 = μ₀ → t.deg = 0) →
          lB'.count (μ₀, -b₀, b₀) = 1)) := by
  intro B
  have hmin := qshift_ge_of_throughSurgeryCube cube states fac b₀ hq
  have hB : ∀ ν, (B.obj (L ν)).CohGE 0 :=
    (F.simpleFiltration 0).quantumLayer_cohGE S Q b₀ hM
  obtain ⟨lB', eB', FB', hmem, heuler⟩ :=
    ((F.simpleFiltration 0).quantumLayer_filtration Q b₀).sort_preserving_eulerChar S χ
  obtain ⟨hpoly, -, hcoeff⟩ := eulerChar_bottomFactors_poly_of_throughSurgeryCube cube hspan
    states hnodup hcover fac b₀ a₀ χ hq hchar
  have heuler' : eulerChar χ lB' = (a₀.negOnePow : ℤ) • PageTrace.ThroughState.throughChar r :=
    heuler.trans hpoly
  have hcoeff' : (eulerChar χ lB').coeff r = (a₀.negOnePow : ℤ) := by
    rw [heuler]
    exact hcoeff
  have hdegq : ∀ t ∈ lB', 0 ≤ t.deg ∧ t.2.2 = b₀ := by
    intro t ht
    refine ⟨FB'.forall_deg_ge S hB t ht, ?_⟩
    have hflt := Multiset.mem_filter.1 (hmem t ht)
    exact le_antisymm hflt.2 (hmin t hflt.1)
  refine ⟨lB', eB', FB', hdegq, heuler', hcoeff', fun μ₀ hmon hdeg hlow => ⟨?_, ?_⟩⟩
  · have htop := coeff_eulerChar_top_unique χ r μ₀ hmon hdeg hlow
    rw [Int.cast_id, hcoeff'] at htop
    exact htop.symm
  · intro ha₀ hdeg0
    have hdq : ∀ t ∈ lB', t.1 = μ₀ → t.deg = 0 ∧ t.2.2 = b₀ :=
      fun t ht hμ => ⟨hdeg0 t ht hμ, (hdegq t ht).2⟩
    have hcnt := count_eq_one_of_coeff_eulerChar_top χ r μ₀ hmon hdeg hlow hdq
      (by rw [hcoeff', ha₀, zero_sub])
    simpa only [zero_sub] using hcnt

end CategoricalQuantumBridge

end SurgeryCubeQuantumBridge

/-! ### 3. Conditional Lemma X:11.4 cone and filtration assembly -/

section Lemma11_4Assembly

variable {k : Type} [Field k] {P : DGCat k} {ι : Type} {L : ι → P.Obj}

/-- **Perverse lower bound on the cone of Lemma X:11.4**, given `SimpleLabels`,
`QuantumSemiorthogonal`, `SimpleFiltration`s `FX, FY`, `CohGE 0` on `X`, and a `δ = 0`-injective
socle map into the bottom quantum layer (`BottomLayer.ofFiltration` + `BottomLayer.proj_injective`
+ `SimpleFiltration.cone_ofElement_cohGE_of_injective`). -/
theorem SimpleFiltration.lemma11_4_cone_cohGE (S : P.SimpleLabels L)
    (Q : P.QuantumSemiorthogonal L) {X Y : P.Obj} {T l : Multiset (ShiftLabel ι)}
    {eY eX q : ℤ} (FX : SimpleFiltration L false l eX (P.yoneda X))
    (hT : ∀ t ∈ T, t.deg = 0)
    (FY : SimpleFiltration L false T eY (P.yoneda Y))
    (hmin : ∀ t ∈ l, q ≤ t.2.2) (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0)
    (socle : (P.yoneda Y).Hom (FX.quantumLayer Q q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0) :
    let D := BottomLayer.ofFiltration Q FX hmin socle hsocle
    ∀ μ, ((LeftModule.cone ((P.yoneda X).ofElement Y D.proj D.proj_closed D.proj_deg)).obj
      (L μ)).CohGE 0 := by
  intro D μ
  exact SimpleFiltration.cone_ofElement_cohGE_of_injective S D.proj D.proj_closed D.proj_deg
    FY (fun x hx => (hT x hx).ge) hX (D.proj_injective S hX) μ

/-- **Lemma X:11.4 assembly given a `SimpleFiltration`**: given `SimpleLabels`,
`QuantumSemiorthogonal`, `SimpleFiltration`s `FX, FY`, `CohGE 0` on `X`, and a `δ = 0`-injective
socle map into the bottom quantum layer, constructs `BottomLayer`, proves `δ = 0`-injectivity of
`D.proj`, proves `CohGE 0` on the fiber `U`, constructs a perverse-sorted `SimpleFiltration` of
`U` whose factors lie strictly in `rest` with degree `≥ 0`, and computes its signed Euler
character. -/
theorem SimpleFiltration.lemma11_4_assembly (S : P.SimpleLabels L)
    (Q : P.QuantumSemiorthogonal L) {X Y : P.Obj} {T rest : Multiset (ShiftLabel ι)}
    {eY eX q : ℤ} (FX : SimpleFiltration L false (T + rest) eX (P.yoneda X))
    (hT : ∀ t ∈ T, t.deg = 0)
    (FY : SimpleFiltration L false T eY (P.yoneda Y))
    (hmin : ∀ t ∈ T + rest, q ≤ t.2.2) (hdisj : ∀ x ∈ rest, ∀ t ∈ T, x.1 ≠ t.1)
    (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0)
    (socle : (P.yoneda Y).Hom (FX.quantumLayer Q q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0)
    {A : Type*} [AddCommGroup A] (χ : ι → A) :
    let D := BottomLayer.ofFiltration Q FX hmin socle hsocle
    let U := LeftModule.cone ((P.yoneda X).ofElement Y D.proj D.proj_closed D.proj_deg)
    (∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0,
      (((P.yoneda X).ofElement Y D.proj D.proj_closed D.proj_deg).app (L μ)).mapH ξ = 0 →
        ξ = 0) ∧
    (∀ μ, (U.obj (L μ)).CohGE 0) ∧
    ∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ),
      SimpleFiltration L true l' e' U ∧
      (∀ x ∈ l', x ∈ rest ∧ 0 ≤ x.deg) ∧
      eulerChar χ l' = eulerChar χ rest := by
  classical
  intro D U
  have hinj := D.proj_injective S hX
  have hU : ∀ μ, (U.obj (L μ)).CohGE 0 :=
    FX.lemma11_4_cone_cohGE S Q hT FY hmin hX socle hsocle
  have hnot : ∀ t ∈ T, t ∉ rest := fun t ht h => hdisj t h t ht rfl
  obtain ⟨l', e', F', hmem, heuler⟩ :=
    (FY.cone_hom ((P.yoneda X).ofElement Y D.proj D.proj_closed D.proj_deg)
      FX).sort_of_cohGE_of_factors_eulerChar S χ hT hU
      (fun t ht => by
        rw [Multiset.count_add, Multiset.count_eq_zero.2 (hnot t ht), add_zero])
      (fun t ht h => by
        rcases Multiset.mem_add.1 h with h | h
        · have h1 : t.susp.susp.deg = 0 := hT _ h
          have h2 : t.deg = 0 := hT t ht
          have h3 : t.susp.susp.deg = t.deg - 2 := by
            change t.2.1 - 1 - 1 + t.2.2 = t.2.1 + t.2.2 - 2
            ring
          omega
        · exact hdisj _ h t ht rfl)
  refine ⟨hinj, hU, l', e', F', fun x hx => ⟨?_, F'.forall_deg_ge S hU x hx⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hmem x hx
    exact (Multiset.mem_add.1 h1).resolve_left h2
  · rw [heuler, eulerChar_add, add_sub_cancel_left]

/-- Upgrading the sorted filtration of the Lemma X:11.4 fiber `U` to a `DGCat.SortedFiltration`
starting at perverse degree `0` with all factors of strictly smaller width `< W_top`. -/
theorem SimpleFiltration.lemma11_4_sortedFiltration (S : P.SimpleLabels L)
    (Q : P.QuantumSemiorthogonal L) {X Y : P.Obj} {T rest : Multiset (ShiftLabel ι)}
    {eY eX q : ℤ} (FX : SimpleFiltration L false (T + rest) eX (P.yoneda X))
    (w : ι → ℕ) (W_top : ℕ)
    (hT : ∀ t ∈ T, t.deg = 0) (hTw : ∀ t ∈ T, w t.1 = W_top)
    (hrestw : ∀ x ∈ rest, w x.1 < W_top)
    (FY : SimpleFiltration L false T eY (P.yoneda Y))
    (hmin : ∀ t ∈ T + rest, q ≤ t.2.2)
    (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0)
    (socle : (P.yoneda Y).Hom (FX.quantumLayer Q q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0) :
    let D := BottomLayer.ofFiltration Q FX hmin socle hsocle
    SortedFiltration
      (fun e N => ∃ t : ShiftLabel ι, t.deg = e ∧ w t.1 < W_top ∧ N = shiftedSimple L t)
      0 (LeftModule.cone ((P.yoneda X).ofElement Y D.proj D.proj_closed D.proj_deg)) := by
  intro D
  have hdisj : ∀ x ∈ rest, ∀ t ∈ T, x.1 ≠ t.1 := by
    intro x hx t ht hEq
    have h1 := hrestw x hx
    have h2 := hTw t ht
    rw [hEq] at h1
    omega
  obtain ⟨-, hU, l', e', F', hmem, -⟩ :=
    FX.lemma11_4_assembly S Q hT FY hmin hdisj hX socle hsocle (fun _ => (0 : ℤ))
  have hSF := F'.sortedFiltration
    (fac := fun e N => ∃ t : ShiftLabel ι, t.deg = e ∧ w t.1 < W_top ∧ N = shiftedSimple L t)
    fun x hx => ⟨x, rfl, hrestw x (hmem x hx).1, rfl⟩
  refine hSF.of_cohGE S (fun e N hN => ?_) hU
  obtain ⟨t, rfl, -, rfl⟩ := hN
  exact ShiftedSimple.bishift L t.1 t.2.1 t.2.2

/-- **A stack module filtered by the states of a `ThroughSurgeryCube`** (Lemma X:11.4,
X 6975–6986, 7006–7063). The stack `X` has a `StagedFiltration` indexed by a duplicate-free
complete listing of the states `Finset E` of a `ThroughSurgeryCube r E`, whose quantum shifts
satisfy the cube lower bound `b₀ + |S| - c(S)` and whose widths drop strictly below `W_top` on
every switched state and on the non-top factors `rest` of the all-through state `∅`. -/
structure SurgeryCubeFiltration {E : Type} [Fintype E] [DecidableEq E] {r : ℕ}
    (cube : ThroughStateCharacter.ThroughSurgeryCube r E) (L : ι → P.Obj) (X : P.Obj)
    (T : Multiset (ShiftLabel ι)) (b₀ : ℤ) (W_top : ℕ) where
  /-- A duplicate-free enumeration of all states of the cube. -/
  states : List (Finset E)
  /-- The enumeration has no duplicate states. -/
  states_nodup : states.Nodup
  /-- Every state of the cube occurs in `states`. -/
  states_complete : ∀ s : Finset E, s ∈ states
  /-- The shifted-simple factors of each state `s`, after delooping contractibles and filtering
  powers by simples. -/
  fac : Finset E → Multiset (ShiftLabel ι)
  /-- The staged filtration of `P.yoneda X` by the states of the cube. -/
  filtration : StagedFiltration L (states.map fac) (P.yoneda X)
  /-- Cube quantum-shift lower bound `b₀ + |s| - c(s)` (X 7006, 7019–7020). -/
  qshift_ge : ∀ s : Finset E, ∀ x ∈ fac s, b₀ + (s.card : ℤ) - (cube.contractibles s : ℤ) ≤ x.2.2
  /-- Width of each simple label (minimal intersection with the node on the page). -/
  w : ι → ℕ
  /-- Width of each cube state after discarding contractible circles. -/
  stateWidth : Finset E → ℕ
  /-- Non-top factors of the all-through state `∅`. -/
  rest : Multiset (ShiftLabel ι)
  /-- The all-through state splits into the top-width factors `T` and smaller-width `rest`. -/
  through_eq : fac ∅ = T + rest
  /-- All factors in `T` have width `W_top`. -/
  through_width : ∀ x ∈ T, w x.1 = W_top
  /-- All non-top factors of the all-through state have width strictly below `W_top`. -/
  rest_width : ∀ x ∈ rest, w x.1 < W_top
  /-- Filtering powers by simples does not increase width (X 7062–7063). -/
  fac_width : ∀ s : Finset E, s ≠ ∅ → ∀ x ∈ fac s, w x.1 ≤ stateWidth s
  /-- Every switched state has strictly smaller width than `W_top` (X 6977–6978). -/
  switched_width_lt : ∀ s : Finset E, s ≠ ∅ → stateWidth s < W_top

namespace SurgeryCubeFiltration

variable {E : Type} [Fintype E] [DecidableEq E] {r : ℕ}
  {cube : ThroughStateCharacter.ThroughSurgeryCube r E}
  {X : P.Obj} {T : Multiset (ShiftLabel ι)} {b₀ : ℤ} {W_top : ℕ}
  (C : SurgeryCubeFiltration cube L X T b₀ W_top)

/-- The multiset of all strictly smaller-width factors of the stack: `rest` from the all-through
state together with all factors of every switched state. -/
def otherFactors : Multiset (ShiftLabel ι) :=
  C.rest + ((C.states.erase ∅).map C.fac).sum

/-- The total factor multiset of `C.filtration` equals `T + C.otherFactors`. -/
theorem totalFactors_eq : (C.states.map C.fac).sum = T + C.otherFactors := by
  have hmem : (∅ : Finset E) ∈ C.states := C.states_complete ∅
  have hperm : (C.states.map C.fac).Perm (C.fac ∅ :: (C.states.erase ∅).map C.fac) :=
    (List.perm_cons_erase hmem).map C.fac
  rw [hperm.sum_eq, List.sum_cons, C.through_eq, add_assoc, otherFactors]

/-- Refining `C.filtration` via `StagedFiltration.exists_factors` produces a `SimpleFiltration`
of `P.yoneda X` by `T + C.otherFactors`. -/
theorem simpleFiltration :
    SimpleFiltration L false (T + C.otherFactors) 0 (P.yoneda X) :=
  (StagedFiltration.exists_factors C.states ∅ C.fac T C.rest C.w C.stateWidth W_top
    (List.count_eq_one_of_mem C.states_nodup (C.states_complete ∅)) C.through_eq C.rest_width
    (fun s _ hne => C.fac_width s hne) (fun s _ hne => C.switched_width_lt s hne)
    C.filtration 0).1

/-- Every factor in `C.otherFactors` has width strictly below `W_top`. -/
theorem otherFactors_width : ∀ x ∈ C.otherFactors, C.w x.1 < W_top :=
  (StagedFiltration.exists_factors C.states ∅ C.fac T C.rest C.w C.stateWidth W_top
    (List.count_eq_one_of_mem C.states_nodup (C.states_complete ∅)) C.through_eq C.rest_width
    (fun s _ hne => C.fac_width s hne) (fun s _ hne => C.switched_width_lt s hne)
    C.filtration 0).2

/-- Every factor in `C.otherFactors` has a simple label distinct from every label in `T`. -/
theorem otherFactors_disjoint : ∀ x ∈ C.otherFactors, ∀ t ∈ T, x.1 ≠ t.1 := by
  intro x hx t ht hEq
  have h1 := C.otherFactors_width x hx
  have h2 := C.through_width t ht
  rw [hEq] at h1
  omega

/-- Every factor of `T + C.otherFactors` has quantum shift at least `b₀`. -/
theorem qshift_min : ∀ x ∈ T + C.otherFactors, b₀ ≤ x.2.2 := by
  rw [← C.totalFactors_eq]
  exact qshift_ge_of_throughSurgeryCube cube C.states C.fac b₀ C.qshift_ge

/-- The bottom quantum layer factors of `C` come exclusively from `cube.bottomLayer`. -/
theorem bottomFactors_eq :
    (T + C.otherFactors).filter (·.2.2 ≤ b₀) =
      ∑ s ∈ cube.bottomLayer, (C.fac s).filter (·.2.2 = b₀) := by
  rw [← C.totalFactors_eq]
  exact filter_totalFactors_eq_sum_bottomLayer cube C.states C.states_nodup C.states_complete
    C.fac b₀ C.qshift_ge

/-- The canonical bottom quantum layer extracted from `C.simpleFiltration` via `QuantumSorting`. -/
def quantumLayer (Q : P.QuantumSemiorthogonal L) : P.LeftModule :=
  C.simpleFiltration.quantumLayer Q b₀

/-- `BottomLayer L Y X b₀` constructed given `C : SurgeryCubeFiltration`,
`Q : P.QuantumSemiorthogonal L`, and a `δ = 0`-injective socle map into `C.quantumLayer Q`. -/
def bottomLayer (Q : P.QuantumSemiorthogonal L) {Y : P.Obj}
    (socle : (P.yoneda Y).Hom (C.quantumLayer Q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0) :
    BottomLayer L Y X b₀ :=
  BottomLayer.ofFiltration Q C.simpleFiltration C.qshift_min socle hsocle

/-- Signed Euler character of the bottom quantum layer of `C` over any commutative ring `R`. -/
theorem bottomLayer_eulerChar {R : Type*} [CommRing R]
    (hspan : ∀ p : Fin (r - 1), ∃ e : E, cube.annulus e = some p)
    (a₀ : ℤ) (χ : ι → R) (v pP : R)
    (hchar : ∀ s ∈ cube.bottomLayer,
      eulerChar χ ((C.fac s).filter (·.2.2 = b₀)) =
        (a₀.negOnePow : ℤ) • (((-1 : R) ^ s.card * v ^ cube.essentials s) * pP)) :
    eulerChar χ ((T + C.otherFactors).filter (·.2.2 ≤ b₀)) =
      (a₀.negOnePow : ℤ) • (Polynomial.aeval v (PageTrace.ThroughState.throughChar r) * pP) ∧
    eulerChar χ ((T + C.otherFactors).filter (·.2.2 ≤ b₀)) =
      (a₀.negOnePow : ℤ) • (Polynomial.aeval v (Polynomial.Chebyshev.S ℤ r) * pP) := by
  rw [← C.totalFactors_eq]
  exact eulerChar_bottomFactors_of_throughSurgeryCube cube hspan C.states C.states_nodup
    C.states_complete C.fac b₀ a₀ χ v pP C.qshift_ge hchar

/-- Polynomial (`ℤ[X]`) bottom-layer Euler character of `C`, matching `throughChar r = S_r` with
top coefficient `(-1)^{a₀}`. -/
theorem bottomLayer_eulerChar_poly
    (hspan : ∀ p : Fin (r - 1), ∃ e : E, cube.annulus e = some p)
    (a₀ : ℤ) (χ : ι → ℤ[X])
    (hchar : ∀ s ∈ cube.bottomLayer,
      eulerChar χ ((C.fac s).filter (·.2.2 = b₀)) =
        (a₀.negOnePow : ℤ) •
          (Polynomial.C ((-1 : ℤ) ^ s.card) * Polynomial.X ^ cube.essentials s)) :
    eulerChar χ ((T + C.otherFactors).filter (·.2.2 ≤ b₀)) =
      (a₀.negOnePow : ℤ) • PageTrace.ThroughState.throughChar r ∧
    eulerChar χ ((T + C.otherFactors).filter (·.2.2 ≤ b₀)) =
      (a₀.negOnePow : ℤ) • Polynomial.Chebyshev.S ℤ r ∧
    (eulerChar χ ((T + C.otherFactors).filter (·.2.2 ≤ b₀))).coeff r = (a₀.negOnePow : ℤ) := by
  rw [← C.totalFactors_eq]
  exact eulerChar_bottomFactors_poly_of_throughSurgeryCube cube hspan C.states C.states_nodup
    C.states_complete C.fac b₀ a₀ χ C.qshift_ge hchar

/-- **Lemma X:11.4 assembly given a `SurgeryCubeFiltration`**, `SimpleLabels`,
`QuantumSemiorthogonal`, a degree-zero `SimpleFiltration` of `Y`, `CohGE 0` on `X`, and a
`δ = 0`-injective socle map into `C.quantumLayer Q`:
1. `D := C.bottomLayer Q socle hsocle` has `D.proj` injective on `δ = 0`;
2. its fiber `U` satisfies `CohGE 0` at every simple;
3. `U` admits a perverse-sorted `SimpleFiltration` with all factors of width `< W_top` and
   perverse degree `≥ 0`, and signed Euler character `eulerChar χ C.otherFactors`;
4. `U` admits a `DGCat.SortedFiltration` starting at degree `0` with all factors of width
   `< W_top`. -/
theorem lemma11_4_assembly (S : P.SimpleLabels L) (Q : P.QuantumSemiorthogonal L) {Y : P.Obj}
    {eY : ℤ} (hT : ∀ t ∈ T, t.deg = 0)
    (FY : SimpleFiltration L false T eY (P.yoneda Y))
    (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0)
    (socle : (P.yoneda Y).Hom (C.quantumLayer Q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0)
    {A : Type*} [AddCommGroup A] (χ : ι → A) :
    let D := C.bottomLayer Q socle hsocle
    let U := LeftModule.cone ((P.yoneda X).ofElement Y D.proj D.proj_closed D.proj_deg)
    (∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0,
      (((P.yoneda X).ofElement Y D.proj D.proj_closed D.proj_deg).app (L μ)).mapH ξ = 0 →
        ξ = 0) ∧
    (∀ μ, (U.obj (L μ)).CohGE 0) ∧
    (∃ (l' : Multiset (ShiftLabel ι)) (e' : ℤ),
      SimpleFiltration L true l' e' U ∧
      (∀ x ∈ l', x ∈ C.otherFactors ∧ C.w x.1 < W_top ∧ 0 ≤ x.deg) ∧
      eulerChar χ l' = eulerChar χ C.otherFactors) ∧
    SortedFiltration
      (fun e N => ∃ t : ShiftLabel ι, t.deg = e ∧ C.w t.1 < W_top ∧ N = shiftedSimple L t)
      0 U := by
  intro D U
  obtain ⟨hinj, hU, l', e', F', hmem, heuler⟩ :=
    C.simpleFiltration.lemma11_4_assembly S Q hT FY C.qshift_min C.otherFactors_disjoint hX
      socle hsocle χ
  have hSF := C.simpleFiltration.lemma11_4_sortedFiltration S Q C.w W_top hT C.through_width
    C.otherFactors_width FY C.qshift_min hX socle hsocle
  refine ⟨hinj, hU, ⟨l', e', F', fun x hx => ?_, heuler⟩, hSF⟩
  exact ⟨(hmem x hx).1, C.otherFactors_width x (hmem x hx).1, (hmem x hx).2⟩

/-- **Lifting the Lemma X:11.4 fiber to `Series` of the placed cone** via
`SortedFiltration.series_cone_vacuumHom` (X 6983–6984, 7558–7559, 7574–7575). -/
theorem series_cone_vacuumHom {R D_cat : DGCat k} (vacuum : R.DGFunctor D_cat)
    (place : P.DGFunctor D_cat) {base : ℤ → R.LeftModule → Prop}
    (S : P.SimpleLabels L) (Q : P.QuantumSemiorthogonal L) {Y : P.Obj} {eY : ℤ}
    (hT : ∀ t ∈ T, t.deg = 0) (FY : SimpleFiltration L false T eY (P.yoneda Y))
    (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0)
    (socle : (P.yoneda Y).Hom (C.quantumLayer Q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0)
    (hbase : ∀ t : ShiftLabel ι, C.w t.1 < W_top →
      Series base t.deg (vacuum.transfer place (shiftedSimple L t))) :
    let D := C.bottomLayer Q socle hsocle
    Series base 0 (LeftModule.cone (PageCalculation.vacuumHomMap vacuum
      ((place.map X Y).f D.proj) ((place.map X Y).map_closed D.proj_closed)
      ((place.map X Y).map_mem_deg D.proj_deg))) := by
  intro D
  obtain ⟨-, hU, -, hSF⟩ := C.lemma11_4_assembly S Q hT FY hX socle hsocle (fun _ => (0 : ℤ))
  refine hSF.series_cone_vacuumHom vacuum place S (fun e N hN => ?_) (fun e N hN => ?_)
    D.proj D.proj_closed D.proj_deg hU
  · obtain ⟨t, rfl, -, rfl⟩ := hN
    exact ShiftedSimple.bishift L t.1 t.2.1 t.2.2
  · obtain ⟨t, rfl, hwt, rfl⟩ := hN
    exact hbase t hwt

end SurgeryCubeFiltration

end Lemma11_4Assembly

end DGCat

/-! ### 4. Wiring into `ThroughStateCube`, `CrossingStep`, and the `r = 4` `gammaStackCube` -/

namespace PageCalculation

open DGCat ExoticS4.PageTrace.ThroughState ExoticS4.ThroughStateCharacter

/-! #### Bitmask bijection between `Finset (Fin 8)` and `List.range 256` -/

/-- Inverse of `ThroughStateCharacter.bitmask`: the subset of `Fin 8` whose bits are set in `v`. -/
def ofBitmask (v : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter fun e : Fin 8 => v.testBit e.val

theorem mem_ofBitmask {v : ℕ} {e : Fin 8} : e ∈ ofBitmask v ↔ v.testBit e.val = true := by
  simp [ofBitmask]

theorem ofBitmask_bitmask (S : Finset (Fin 8)) : ofBitmask (bitmask S) = S := by
  ext e
  rw [mem_ofBitmask, testBit_bitmask]
  simp

theorem bitmask_ofBitmask {v : ℕ} (hv : v < 256) : bitmask (ofBitmask v) = v := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · let e : Fin 8 := ⟨i, hi⟩
    have h1 := testBit_bitmask (ofBitmask v) e
    simpa [e, mem_ofBitmask] using h1
  · have hpow : (256 : ℕ) ≤ 2 ^ i := by
      calc (256 : ℕ) = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hlt1 : bitmask (ofBitmask v) < 2 ^ i := lt_of_lt_of_le (bitmask_lt (ofBitmask v)) hpow
    have hlt2 : v < 2 ^ i := lt_of_lt_of_le hv hpow
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

theorem bitmask_eq_zero_iff (S : Finset (Fin 8)) : bitmask S = 0 ↔ S = ∅ := by
  constructor
  · intro h
    have h1 := ofBitmask_bitmask S
    rw [h] at h1
    rw [← h1]
    ext e
    simp [mem_ofBitmask]
  · rintro rfl
    exact bitmask_empty

theorem switches_bitmask (S : Finset (Fin 8)) : switches (bitmask S) = S.card := by
  unfold switches
  have hrange : List.range 8 = (List.finRange 8).map Fin.val := by decide
  rw [hrange, List.filter_map, List.length_map]
  have hnodup :
      ((List.finRange 8).filter ((bitmask S).testBit ∘ Fin.val)).Nodup :=
    (List.nodup_finRange 8).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  have hset :
      ((List.finRange 8).filter ((bitmask S).testBit ∘ Fin.val)).toFinset = S := by
    ext e
    simp [testBit_bitmask]
  rw [hset]

/-- The 256 states of `gammaStackCube` listed in the exact order of `List.range 256`. -/
def gammaStackStates : List (Finset (Fin 8)) := (List.range 256).map ofBitmask

theorem gammaStackStates_map_bitmask : gammaStackStates.map bitmask = List.range 256 := by
  unfold gammaStackStates
  rw [List.map_map]
  have h : ∀ v ∈ List.range 256, (bitmask ∘ ofBitmask) v = v := fun v hv =>
    bitmask_ofBitmask (List.mem_range.1 hv)
  simpa using List.map_congr_left h

theorem gammaStackStates_nodup : gammaStackStates.Nodup := by
  refine List.Nodup.of_map bitmask ?_
  rw [gammaStackStates_map_bitmask]
  exact List.nodup_range

theorem gammaStackStates_complete (S : Finset (Fin 8)) : S ∈ gammaStackStates := by
  unfold gammaStackStates
  rw [List.mem_map]
  exact ⟨bitmask S, List.mem_range.2 (bitmask_lt S), ofBitmask_bitmask S⟩

/-! #### General-`r` `SurgeryCubeFiltration` wiring into `StackFactors` and `PlacedFiltration` -/

section GeneralPlacedWiring

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}
  {G : PageTestGeometry R pt} {Tmod : R.RightModule}
  {P : DGCat k} {ι E : Type} [Fintype E] [DecidableEq E] {r : ℕ}
  {cube : ThroughSurgeryCube r E} {L : ι → P.Obj} {X : P.Obj}
  {t : Multiset (ShiftLabel ι)} {b₀ : ℤ} {W_top : ℕ}

/-- **General-`r` `StackFactors` from a `SurgeryCubeFiltration`**: generalizes
`ThroughStateCube.stackFactors` to arbitrary `r` and arbitrary `ThroughSurgeryCube r E`. -/
theorem SurgeryCubeFiltration.stackFactors (C : SurgeryCubeFiltration cube L X t b₀ W_top)
    {place : P.DGFunctor G.C} {l : G.Label}
    (small : ∀ μ, C.w μ < W_top →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ)))) :
    StackFactors G Tmod place L l t X :=
  ⟨C.otherFactors, 0, C.simpleFiltration, fun x hx =>
    ⟨C.otherFactors_disjoint x hx, small _ (C.otherFactors_width x hx)⟩⟩

/-- **General-`r` `PlacedFiltration` and placed-cone `Series` from a `SurgeryCubeFiltration`**
(Lemma X:11.4 + Section X:11.6, X 6983–6984, 7556–7575). -/
theorem SurgeryCubeFiltration.placedFiltration_and_series
    (C : SurgeryCubeFiltration cube L X t b₀ W_top)
    (S : P.SimpleLabels L) (Q : P.QuantumSemiorthogonal L)
    {place : P.DGFunctor G.C} {l : G.Label} {Y : P.Obj} {eY : ℤ}
    (ht : ∀ x ∈ t, x.deg = 0) (FY : SimpleFiltration L false t eY (P.yoneda Y))
    (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0)
    (socle : (P.yoneda Y).Hom (C.quantumLayer Q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0)
    (small : ∀ μ, C.w μ < W_top →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ)))) :
    let D := C.bottomLayer Q socle hsocle
    PlacedFiltration G place L (ShiftOfSeries Tmod (SmallerFactor G Tmod l))
      D.proj D.proj_closed D.proj_deg ∧
    Series (ShiftOfSeries Tmod (SmallerFactor G Tmod l)) 0
      (LeftModule.cone (placedMap G place D.proj D.proj_closed D.proj_deg)) := by
  intro D
  have hU := C.simpleFiltration.lemma11_4_cone_cohGE S Q ht FY C.qshift_min hX socle hsocle
  have hPF : PlacedFiltration G place L (ShiftOfSeries Tmod (SmallerFactor G Tmod l))
      D.proj D.proj_closed D.proj_deg :=
    PlacedFiltration.of_filteredSource S ht FY C.simpleFiltration
      (fun x hx => ⟨C.otherFactors_disjoint x hx,
        Series.transfer_shiftedSimple Tmod G.vacuum place L x
          (small _ (C.otherFactors_width x hx))⟩) hU
  exact ⟨hPF, hPF.series S hU⟩

end GeneralPlacedWiring

/-! #### Instantiation on `ThroughStateCube` and `gammaStackCube` (`r = 4`, `W_top = 8`) -/

section GammaStackInstantiation

variable {k : Type} [Field k] {R : DGCat k} {pt : R.Obj}
  {G : PageTestGeometry R pt} {Tmod : R.RightModule}
  {P : DGCat k} {ι : Type} {L : ι → P.Obj} {X : P.Obj} {t : Multiset (ShiftLabel ι)}

/-- **Instantiating `SurgeryCubeFiltration` on `gammaStackCube` (`r = 4`, `W_top = 8`)** from
any `ThroughStateCube L X t` whose state factors satisfy the cube quantum-shift lower bound. -/
def ThroughStateCube.toSurgeryCubeFiltration (c : ThroughStateCube L X t) (b₀ : ℤ)
    (hq : ∀ v ∈ List.range 256, ∀ x ∈ c.fac v,
      b₀ + (switches v : ℤ) - (contractibles v : ℤ) ≤ x.2.2) :
    SurgeryCubeFiltration gammaStackCube L X t b₀ 8 where
  states := gammaStackStates
  states_nodup := gammaStackStates_nodup
  states_complete := gammaStackStates_complete
  fac S := c.fac (bitmask S)
  filtration := by
    have hmap : gammaStackStates.map (fun S => c.fac (bitmask S)) = (List.range 256).map c.fac := by
      rw [← gammaStackStates_map_bitmask, List.map_map]
      rfl
    rw [hmap]
    exact c.filtration
  qshift_ge S x hx := by
    dsimp only [gammaStackCube]
    have h := hq (bitmask S) (List.mem_range.2 (bitmask_lt S)) x hx
    rw [switches_bitmask S] at h
    exact h
  w := c.w
  stateWidth S := width (bitmask S)
  rest := c.rest
  through_eq := c.through
  through_width := c.through_width
  rest_width := c.rest_width
  fac_width S hne x hx :=
    c.fac_width (bitmask S) (List.mem_range.2 (bitmask_lt S))
      (mt (bitmask_eq_zero_iff S).1 hne) x hx
  switched_width_lt S hne :=
    width_lt (bitmask S) (List.mem_range.2 (bitmask_lt S))
      (mt (bitmask_eq_zero_iff S).1 hne)

/-- **Bottom-layer signed Euler character for the `r = 4` stack of `γ_(1,2)` over `γ_(-1,2)`**:
evaluates to `(-1)^{a₀} • (X^4 - 3 X^2 + 1) = (-1)^{a₀} • Chebyshev.S ℤ 4` with `X^4`-coefficient
`(-1)^{a₀}`, matching `ThroughStateCharacter.gammaStackCube_character`. -/
theorem gammaStackCube_bottomLayer_eulerChar (c : ThroughStateCube L X t) (b₀ a₀ : ℤ)
    (χ : ι → ℤ[X])
    (hq : ∀ v ∈ List.range 256, ∀ x ∈ c.fac v,
      b₀ + (switches v : ℤ) - (contractibles v : ℤ) ≤ x.2.2)
    (hchar : ∀ s ∈ gammaStackCube.bottomLayer,
      eulerChar χ ((c.fac (bitmask s)).filter (·.2.2 = b₀)) =
        (a₀.negOnePow : ℤ) •
          (Polynomial.C ((-1 : ℤ) ^ s.card) * Polynomial.X ^ gammaStackCube.essentials s)) :
    let C := c.toSurgeryCubeFiltration b₀ hq
    eulerChar χ ((t + C.otherFactors).filter (·.2.2 ≤ b₀)) =
      (a₀.negOnePow : ℤ) • (Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1) ∧
    eulerChar χ ((t + C.otherFactors).filter (·.2.2 ≤ b₀)) =
      (a₀.negOnePow : ℤ) • Polynomial.Chebyshev.S ℤ 4 ∧
    (eulerChar χ ((t + C.otherFactors).filter (·.2.2 ≤ b₀))).coeff 4 = (a₀.negOnePow : ℤ) := by
  intro C
  obtain ⟨h1, h2, h3⟩ := C.bottomLayer_eulerChar_poly gammaStackCube_spanned a₀ χ hchar
  rw [throughChar_four] at h1
  exact ⟨h1, h2, h3⟩

/-- **`BottomLayer` for `ThroughStateCube`** (`r = 4`): builds the `CrossingStep.bottom` field
given `c : ThroughStateCube L X t`, `Q : P.QuantumSemiorthogonal L`, lower quantum-shift bound
`hq`, and a `δ = 0`-injective socle map into the extracted bottom quantum layer. -/
def ThroughStateCube.bottomLayer (c : ThroughStateCube L X t) (Q : P.QuantumSemiorthogonal L)
    {Y : P.Obj} (b₀ : ℤ)
    (hq : ∀ v ∈ List.range 256, ∀ x ∈ c.fac v,
      b₀ + (switches v : ℤ) - (contractibles v : ℤ) ≤ x.2.2)
    (socle : (P.yoneda Y).Hom ((c.toSurgeryCubeFiltration b₀ hq).quantumLayer Q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0) :
    BottomLayer L Y X b₀ :=
  (c.toSurgeryCubeFiltration b₀ hq).bottomLayer Q socle hsocle

/-- **Complete `r = 4` Lemma X:11.4 assembly on `ThroughStateCube` / `gammaStackCube`**:
produces `BottomLayer`, `δ = 0`-injectivity of `D.proj`, `CohGE 0` on the fiber `U`, a
`SortedFiltration` of `U` starting at degree `0` with all factors of width `< 8`, `StackFactors`,
`PlacedFiltration`, and `Series` of the placed cone. -/
theorem ThroughStateCube.lemma11_4_placed (c : ThroughStateCube L X t)
    (S : P.SimpleLabels L) (Q : P.QuantumSemiorthogonal L)
    {place : P.DGFunctor G.C} {l : G.Label} {Y : P.Obj} {eY : ℤ} (b₀ : ℤ)
    (hq : ∀ v ∈ List.range 256, ∀ x ∈ c.fac v,
      b₀ + (switches v : ℤ) - (contractibles v : ℤ) ≤ x.2.2)
    (ht : ∀ x ∈ t, x.deg = 0) (FY : SimpleFiltration L false t eY (P.yoneda Y))
    (hX : ∀ μ, (P.Hom X (L μ)).CohGE 0)
    (socle : (P.yoneda Y).Hom ((c.toSurgeryCubeFiltration b₀ hq).quantumLayer Q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0)
    (small : ∀ μ, c.w μ < 8 →
      Series (SmallerFactor G Tmod l) 0 (vacuumHom G.vacuum (place.obj (L μ)))) :
    let D := c.bottomLayer Q b₀ hq socle hsocle
    let U := LeftModule.cone ((P.yoneda X).ofElement Y D.proj D.proj_closed D.proj_deg)
    (∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0,
      (((P.yoneda X).ofElement Y D.proj D.proj_closed D.proj_deg).app (L μ)).mapH ξ = 0 →
        ξ = 0) ∧
    (∀ μ, (U.obj (L μ)).CohGE 0) ∧
    SortedFiltration
      (fun e N => ∃ s : ShiftLabel ι, s.deg = e ∧ c.w s.1 < 8 ∧ N = shiftedSimple L s)
      0 U ∧
    StackFactors G Tmod place L l t X ∧
    PlacedFiltration G place L (ShiftOfSeries Tmod (SmallerFactor G Tmod l))
      D.proj D.proj_closed D.proj_deg ∧
    Series (ShiftOfSeries Tmod (SmallerFactor G Tmod l)) 0
      (LeftModule.cone (placedMap G place D.proj D.proj_closed D.proj_deg)) := by
  intro D U
  let C := c.toSurgeryCubeFiltration b₀ hq
  obtain ⟨hinj, hU, -, hSF⟩ := C.lemma11_4_assembly S Q ht FY hX socle hsocle (fun _ => (0 : ℤ))
  obtain ⟨hPF, hSer⟩ :=
    SurgeryCubeFiltration.placedFiltration_and_series C S Q ht FY hX socle hsocle small
  exact ⟨hinj, hU, hSF, c.stackFactors small, hPF, hSer⟩

end GammaStackInstantiation

end PageCalculation

end ExoticS4
