module

public import ExoticS4.Lib.Gl2.BrundanStroppel.Diagrams
public import ExoticS4.Lib.Gl2.BrundanStroppel.CupWeights
public import ExoticS4.Lib.Gl2.BrundanStroppel.CanonicalCups
public import ExoticS4.Lib.Gl2.BrundanStroppel.WeightOrder
public import ExoticS4.Lib.Gl2.BrundanStroppel.ClosedDiagrams
public import ExoticS4.Lib.Gl2.BrundanStroppel.ClosureWeights
public import ExoticS4.Lib.Gl2.BrundanStroppel.ClosureCups
public import ExoticS4.Lib.Gl2.BrundanStroppel.ClosureProduct
public import ExoticS4.Lib.Gl2.BrundanStroppel.ClosureTriangular
public import ExoticS4.Lib.Gl2.BrundanStroppel.CornerBasis
public import ExoticS4.Lib.Gl2.BrundanStroppel.DiagonalProduct
public import ExoticS4.Lib.Gl2.BrundanStroppel.GlobalGrade
public import ExoticS4.Lib.Gl2.BrundanStroppel.KinkGrade
public import ExoticS4.Lib.Gl2.BrundanStroppel.MixedSaddles

/-!
# Closure, Corner Basis, Grading, and Triangularity Assembly for Brundan–Stroppel Blocks

This pure-library assembly unifies the 14 Brundan–Stroppel leaf modules for the balanced
extended block `K^m_m` and its all-cup corner in `Arc₀` (Brundan–Stroppel I, §§2–4 and
(6.7)–(6.8); Paper X l.3982–4007):

1. **Balanced Block Weight Padding & Canonical Cup Closure Package (`ClosureEmbeddingPackage`)**:
   Establishes antisymmetry of the prefix Bruhat order `Weight.PrefixLE`, exact rank transport
   under `Weight.pad`, injectivity of greedy `cups`, the Dyck-path characterization of all-cup
   weights (`exists_matching_cupWeight_iff_prefix_balance`), and functorial closure embedding of
   balanced weights and oriented diagrams (`Weight.closure`, `closeDiagram`, `closureDiagramEquiv`).
2. **All-Cup Corner Circle Orientation, Global Degree & Kink Grading Package
   (`CornerGradingPackage`)**:
   Combines `ClosedDiagrams.orientCircles` / `clockwiseCircles`, `KinkGrade.kink_arcDegree`, and
   `GlobalGrade.homDiagram_degree_add_circleCount` / `cornerDiagramEquiv_degree` to derive exact
   circle-count bounds (`circleCount_le`, `circleCount_eq_m_iff`), degree parity, minimal/maximal
   degree bounds, complement Poincaré duality `(orientCircles a b S).degree + (orientCircles a b
   (allCircles a b \ S)).degree = 2 * m`, sum-of-arc-degrees formulas, intrinsic left-to-right
   circle parity rules, and quantum-to-combinatorial degree matching.
3. **Corner Basis Coordinates, Diagonal Frobenius & Mixed Undotted Saddle Package
   (`CornerLowDegreePackage`, `MixedSaddleComposition`)**:
   Proves commutativity of the full diagonal corner endomorphism algebra (`cornerBasis_end_comm`),
   square-zero nilpotence of every positive-degree diagonal basis element, pigeonhole degree
   vanishing, degree additivity for `cornerBasis` composition, unique degree-1 transposition
   saddles (`swap_unique_degree_one`), and exact degree-2 / prefix-dominant composition of
   distinct undotted saddles (`cornerBasis_undotted_comp_of_swap_ne`).
4. **Projected Closure Algebra, Ideal Filtration & Maximal-Label Triangularity Package
   (`TriangularClosurePackage`, `MaximalDeletionStep`)**:
   Combines `WeightOrder.rank` / `maximumBasisEquiv`, `ClosureProduct.projectedClosureComp`, and
   `ClosureTriangular` to establish bilinearity, commutativity and positive-degree square-zero
   nilpotence on diagonal `ExtendedHom k a a`, bounded antitone rank-threshold and principal-upper
   two-sided ideal filtrations, lower-set quotient descent, inductive preservation of lower sets
   under maximal-weight deletion (`erase_maximum_lowerSet`), degree additivity of
   `maximumBasisEquiv`, and the linear isomorphism `maximumMulEquiv`.
5. **Master Unifying Assembly (`BrundanStroppelClosureAssembly`)**:
   Bundles all four packages and proves top-level bridge theorems connecting closure embeddings,
   global grading, low-degree corner classification, and iterated maximal-weight deletion.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.BrundanStroppel.ClosureCornerBasisAssembly

open CategoryTheory Equiv TensorProduct
open ExoticS4.Gl2
open ExoticS4.Gl2.BrundanStroppel

/-! ## Section 1: Balanced Block Weight Padding & Canonical Cup Closure Package -/

section WeightClosure

variable {m : ℕ}

/-- The prefix-count Bruhat order on balanced weights is antisymmetric, hence a partial order
(Brundan–Stroppel I, §2). -/
theorem prefixLE_antisymm {u v : Weight m} (huv : u.PrefixLE v) (hvu : v.PrefixLE u) :
    u = v := by
  by_contra hne
  exact (Weight.rank_lt_of_prefixLE_ne huv hne).not_gt
    (Weight.rank_lt_of_prefixLE_ne hvu (Ne.symm hne))

/-- The prefix-count order preserves `Weight.rank` weakly. -/
theorem rank_le_of_prefixLE {u v : Weight m} (h : u.PrefixLE v) :
    Weight.rank u ≤ Weight.rank v := by
  by_cases he : u = v
  · rw [he]
  · exact (Weight.rank_lt_of_prefixLE_ne h he).le

/-- The rank of any balanced weight on `2 * m` vertices is bounded by `m * (2 * m)`. -/
theorem rank_le_bound (w : Weight m) : Weight.rank w ≤ m * (2 * m) := by
  rw [Weight.rank_eq]
  calc
    ∑ i ∈ w.val, i.val ≤ ∑ _i ∈ w.val, (2 * m) :=
      Finset.sum_le_sum fun i _ => i.isLt.le
    _ = m * (2 * m) := by rw [Finset.sum_const, w.property, smul_eq_mul]

/-- The left padding vertices `{0, ..., m - 1}` inside `Fin (2 * (2 * m))`. -/
def leftPaddingFinset (m : ℕ) : Finset (Fin (2 * (2 * m))) :=
  Finset.univ.filter fun i => i.val < m

@[simp] theorem mem_leftPaddingFinset (i : Fin (2 * (2 * m))) :
    i ∈ leftPaddingFinset m ↔ i.val < m := by
  simp [leftPaddingFinset]

/-- The sum of indices of the left padding vertices equals `∑ j : Fin m, j.val`. -/
theorem sum_leftPaddingFinset (m : ℕ) :
    ∑ i ∈ leftPaddingFinset m, i.val = ∑ j : Fin m, j.val := by
  refine Finset.sum_bij (fun i hi => (⟨i.val, (mem_leftPaddingFinset i).1 hi⟩ : Fin m))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro j _
    refine ⟨⟨j.val, by omega⟩, (mem_leftPaddingFinset _).2 j.isLt, Fin.ext rfl⟩
  · intro _ _; rfl

/-- Exact decomposition of `w.pad.val` into the left padding block and the shifted middle block. -/
theorem pad_val_eq_union (w : Weight m) :
    w.pad.val = leftPaddingFinset m ∪ w.val.map (Weight.middleFoot m) := by
  ext i
  simp only [Weight.mem_pad, Finset.mem_union, mem_leftPaddingFinset]

/-- The left padding block is disjoint from the image of `Weight.middleFoot`. -/
theorem disjoint_leftPadding_middle (w : Weight m) :
    Disjoint (leftPaddingFinset m) (w.val.map (Weight.middleFoot m)) := by
  rw [Finset.disjoint_left]
  intro i hi hm
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hm
  have hlt := (mem_leftPaddingFinset _).1 hi
  rw [Weight.val_middleFoot] at hlt
  omega

/-- Exact rank shift formula under weight padding: `w.pad.rank` differs from `w.rank` by a
constant depending only on `m`. -/
theorem pad_rank_eq (w : Weight m) :
    Weight.rank w.pad = (∑ j : Fin m, j.val) + m * m + Weight.rank w := by
  rw [Weight.rank_eq, Weight.rank_eq, pad_val_eq_union,
    Finset.sum_union (disjoint_leftPadding_middle w), sum_leftPaddingFinset, Finset.sum_map]
  have hmid : ∑ j ∈ w.val, (Weight.middleFoot m j).val = m * m + ∑ j ∈ w.val, j.val := by
    simp only [Weight.val_middleFoot, Finset.sum_add_distrib, Finset.sum_const, w.property,
      smul_eq_mul]
  rw [hmid, Nat.add_assoc]

/-- Padding strictly preserves and reflects `Weight.rank`. -/
theorem pad_rank_lt_iff (u v : Weight m) :
    Weight.rank u.pad < Weight.rank v.pad ↔ Weight.rank u < Weight.rank v := by
  rw [pad_rank_eq, pad_rank_eq]
  omega

/-- Padding weakly preserves and reflects `Weight.rank`. -/
theorem pad_rank_le_iff (u v : Weight m) :
    Weight.rank u.pad ≤ Weight.rank v.pad ↔ Weight.rank u ≤ Weight.rank v := by
  rw [pad_rank_eq, pad_rank_eq]
  omega

/-- The greedy cup construction `cups : Weight m → CupDiagram m` is injective: distinct weights
produce distinct canonical cup-and-ray diagrams (Brundan–Stroppel I, Lemma 2.2). -/
theorem cups_injective : Function.Injective (cups (m := m)) := by
  intro u v h
  exact (cups u).weight_eq_of_degree_zero (cups_oriented u) (h ▸ cups_oriented v)
    (cups_degree_zero u) (h ▸ cups_degree_zero v)

/-- A weight's canonical cup diagram equals `CupDiagram.ofMatching a` iff the weight is
`cupWeight a`. -/
theorem cups_eq_ofMatching_iff (w : Weight m) (a : Matching m) :
    cups w = CupDiagram.ofMatching a ↔ w = cupWeight a := by
  constructor
  · intro h
    exact cups_injective (h.trans (cups_cupWeight a).symm)
  · rintro rfl
    exact cups_cupWeight a

/-- A balanced weight belongs to the all-cup sector `Set.range cupWeight` iff its canonical
cup diagram has no rays. -/
theorem exists_matching_cupWeight_iff_no_rays (w : Weight m) :
    (∃ a : Matching m, w = cupWeight a) ↔ ∀ i : Fin (2 * m), (cups w).mate i ≠ i := by
  constructor
  · rintro ⟨a, rfl⟩ i
    rw [cups_cupWeight]
    exact a.noFix i
  · intro hno
    let a : Matching m :=
      { σ := (cups w).invol.toPerm (cups w).mate
        invol := (cups w).invol
        noFix := hno
        noncrossing := fun i j hi hj =>
          ⟨((cups w).nested i j hi hj).1, ((cups w).nested i j hi hj).2.1⟩ }
    have hdiag : cups w = CupDiagram.ofMatching a := by
      apply CupDiagram.ext
      rfl
    exact ⟨a, (cups_eq_ofMatching_iff w a).1 hdiag⟩

/-- Every all-cup weight `cupWeight a` satisfies the Dyck prefix-balance inequality: every prefix
contains at least as many down symbols (left endpoints) as up symbols (right endpoints). -/
theorem cupWeight_prefix_balance (a : Matching m) (n : ℕ) :
    ((cupWeight a).valᶜ.filter (fun i => i.val < n)).card ≤
      ((cupWeight a).val.filter (fun i => i.val < n)).card := by
  refine Finset.card_le_card_of_injOn a.σ ?_ (fun x _ y _ h => a.σ.injective h)
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_compl, mem_cupWeight] at hx ⊢
  have hlt : a.σ x < x := lt_of_le_of_ne (le_of_not_gt hx.1) (a.noFix x)
  refine ⟨?_, Nat.lt_trans hlt hx.2⟩
  rwa [a.invol]

/-- **Dyck-path characterization of all-cup weights**: a balanced weight `w` arises from a
noncrossing matching `a : Matching m` iff every prefix of `w` has at least as many down symbols
as up symbols (Brundan–Stroppel I, §2 and (4.4)). -/
theorem exists_matching_cupWeight_iff_prefix_balance (w : Weight m) :
    (∃ a : Matching m, w = cupWeight a) ↔
      ∀ n : ℕ, (w.valᶜ.filter (fun i => i.val < n)).card ≤
        (w.val.filter (fun i => i.val < n)).card :=
  ⟨fun ⟨a, ha⟩ => ha ▸ cupWeight_prefix_balance a,
    fun hb => (exists_matching_cupWeight_iff_no_rays w).2 (cups_no_ray_of_prefix_balance w hb)⟩

/-- Every padded weight `w.pad` has a ray-free canonical cup diagram matching `w.closure`. -/
theorem closure_mate_eq (w : Weight m) (i : Fin (2 * (2 * m))) :
    w.closure.σ i = (cups w.pad).mate i :=
  congrFun (congrArg CupDiagram.mate (Weight.ofMatching_closure w)) i

/-- Every original cup of `cups w` is preserved verbatim by `w.closure.σ` on `middleFoot m`. -/
theorem closure_middleFoot_of_ne (w : Weight m) {i : Fin (2 * m)} (hi : (cups w).mate i ≠ i) :
    w.closure.σ (Weight.middleFoot m i) = Weight.middleFoot m ((cups w).mate i) := by
  rw [closure_mate_eq]
  exact Weight.pad_mate_of_ne w hi

/-- A cup of `w.closure` whose endpoints both lie in the middle block must already be a cup of
`cups w`. -/
theorem mate_eq_of_closure_middleFoot (w : Weight m) {i j : Fin (2 * m)}
    (h : w.closure.σ (Weight.middleFoot m i) = Weight.middleFoot m j) :
    (cups w).mate i = j := by
  rw [closure_mate_eq] at h
  exact Weight.mate_eq_of_pad_mate_eq w h

/-- Membership in the range of `Weight.pad` is characterized as the lower set generated by
padded weights in `Weight.PrefixLE` (Brundan–Stroppel I, Lemma 4.1). -/
theorem mem_range_pad_iff (v : Weight (2 * m)) :
    v ∈ Set.range (Weight.pad (m := m)) ↔ ∃ w : Weight m, v.PrefixLE w.pad :=
  ⟨fun ⟨w, hw⟩ => ⟨w, hw ▸ Weight.prefixLE_refl w.pad⟩,
    fun ⟨_, hle⟩ => Weight.exists_pad_of_prefixLE hle⟩

/-- A weight in `Weight (2 * m)` lies below `w.pad` in prefix order iff it is `u.pad` for a
unique `u : Weight m` with `u.PrefixLE w`. -/
theorem prefixLE_pad_iff {v : Weight (2 * m)} {w : Weight m} :
    v.PrefixLE w.pad ↔ ∃ u : Weight m, u.pad = v ∧ u.PrefixLE w := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := Weight.exists_pad_of_prefixLE h
    exact ⟨u, rfl, (Weight.pad_prefixLE_iff u w).1 h⟩
  · rintro ⟨u, rfl, h⟩
    exact (Weight.pad_prefixLE_iff u w).2 h

/-- The middle weight of `identityDiagram a` is `a`. -/
@[simp] theorem identityDiagram_val (a : Weight m) : (identityDiagram a).val = a :=
  (weight_eq_of_hom_degree_zero (identityDiagram a) (identityDiagram_degree a)).1.symm

/-- An extended Hom diagram has degree zero iff both outer weights equal the middle weight. -/
theorem degree_zero_extendedHom_iff {a b : Weight m} (d : ExtendedHomDiagram a b) :
    d.degree = 0 ↔ a = b ∧ d.val = a := by
  constructor
  · intro hd
    obtain ⟨ha, hb⟩ := weight_eq_of_hom_degree_zero d hd
    exact ⟨ha.trans hb.symm, ha.symm⟩
  · rintro ⟨rfl, hval⟩
    change (cups a).degree d.val + (cups a).degree d.val = 0
    rw [hval, cups_degree_zero]

/-- At most one extended Hom diagram between fixed outer weights has degree zero. -/
theorem degree_zero_extendedHom_subsingleton (a b : Weight m) :
    Subsingleton {d : ExtendedHomDiagram a b // d.degree = 0} := by
  constructor
  intro x y
  apply Subtype.ext
  apply Subtype.ext
  exact ((degree_zero_extendedHom_iff x.val).1 x.property).2.trans
    ((degree_zero_extendedHom_iff y.val).1 y.property).2.symm

/-- Every degree-zero diagonal extended Hom diagram is `identityDiagram a`. -/
theorem eq_identityDiagram_of_degree_zero {a : Weight m} (d : ExtendedHomDiagram a a)
    (hd : d.degree = 0) : d = identityDiagram a := by
  apply Subtype.ext
  rw [identityDiagram_val]
  exact ((degree_zero_extendedHom_iff d).1 hd).2

/-- Closing the identity diagram produces the matching identity of `a.closure`. -/
@[simp] theorem closeDiagram_identityDiagram (a : Weight m) :
    closeDiagram (identityDiagram a) = HomDiagram.matchingIdentity a.closure := by
  apply Subtype.ext
  rw [closeDiagram_weight, identityDiagram_val]
  exact (Weight.cupWeight_closure a).symm

/-- `closeDiagram` is injective on `ExtendedHomDiagram a b`. -/
theorem closeDiagram_injective (a b : Weight m) :
    Function.Injective (closeDiagram (a := a) (b := b)) := by
  intro d₁ d₂ h
  apply Subtype.ext
  apply Weight.pad_injective
  have hv := congrArg Subtype.val h
  simpa only [closeDiagram_weight] using hv

/-- Helper opening a closed diagram on `a.closure, b.closure` whose middle weight is `w.pad`. -/
def openDiagramAux {a b : Weight m}
    (d : HomDiagram (.ofMatching a.closure) (.ofMatching b.closure))
    (w : Weight m) (hw : w.pad = d.val) : ExtendedHomDiagram a b :=
  ⟨w, (Weight.pad_oriented_iff a w).1 (by
      rw [hw, ← Weight.ofMatching_closure]; exact d.property.1),
    (Weight.pad_oriented_iff b w).1 (by
      rw [hw, ← Weight.ofMatching_closure]; exact d.property.2)⟩

/-- Explicit exposed equivalence between `ExtendedHomDiagram a b` and closed diagrams on
`a.closure, b.closure` whose middle weight is padded. -/
def closeDiagramEquiv (a b : Weight m) :
    ExtendedHomDiagram a b ≃
      {d : HomDiagram (.ofMatching a.closure) (.ofMatching b.closure) //
        d.val ∈ Set.range (Weight.pad (m := m))} where
  toFun d := ⟨closeDiagram d, ⟨d.val, (closeDiagram_weight d).symm⟩⟩
  invFun d := openDiagramAux d.val (Classical.choose d.property) (Classical.choose_spec d.property)
  left_inv d := by
    apply Subtype.ext
    unfold openDiagramAux
    apply Weight.pad_injective
    exact (Classical.choose_spec
      (show (closeDiagram d).val ∈ Set.range (Weight.pad (m := m)) from
        ⟨d.val, (closeDiagram_weight d).symm⟩)).trans (closeDiagram_weight d)
  right_inv d := by
    apply Subtype.ext
    apply Subtype.ext
    rw [closeDiagram_weight]
    unfold openDiagramAux
    exact Classical.choose_spec d.property

@[simp] theorem closeDiagramEquiv_val {a b : Weight m} (d : ExtendedHomDiagram a b) :
    (closeDiagramEquiv a b d).val = closeDiagram d :=
  rfl

/-- Greedy cup recovery on the closed matching `w.closure`: every nonempty `w.closure`-closed
set of feet contains an adjacent down–up pair in `w.pad` whose removal remains closed
(Brundan–Stroppel I, §2 and (4.4)–(4.5)). -/
theorem greedy_closure_step (w : Weight m) (live : Finset (Fin (2 * (2 * m))))
    (hclosed : ∀ i ∈ live, w.closure.σ i ∈ live) (hne : live.Nonempty) :
    ∃ i ∈ live, ∃ j ∈ live, i < j ∧ w.closure.σ i = j ∧
      i ∈ w.pad.val ∧ j ∉ w.pad.val ∧
      (∀ k ∈ live, i < k → ¬ k < j) ∧
      (∀ k ∈ (live.erase i).erase j, w.closure.σ k ∈ (live.erase i).erase j) := by
  obtain ⟨i, hi, j, hj, hij, hσ, hdown, hup, hgap⟩ :=
    exists_adjacent_cupPair w.closure live hclosed hne
  rw [Weight.cupWeight_closure] at hdown hup
  refine ⟨i, hi, j, hj, hij, hσ, hdown, hup, hgap, ?_⟩
  simpa only [hσ] using erase_cupPair_closed w.closure live hclosed i

/-- Bundled functorial closure embedding of the balanced extended block `Weight m` into the
closed all-cup sector `Matching (2 * m)` (Brundan–Stroppel I, §§2, 4.1–4.2; X 3982–3996). -/
structure ClosureEmbeddingPackage (m : ℕ) where
  /-- Injecting balanced weights into padded weights of double size. -/
  padEmb : Weight m ↪ Weight (2 * m)
  /-- Injecting balanced weights into closed matchings of double size. -/
  closureEmb : Weight m ↪ Matching (2 * m)
  /-- Closure compatibility with `cupWeight`. -/
  cupWeight_closure : ∀ w : Weight m, cupWeight (closureEmb w) = padEmb w
  /-- Closure compatibility with canonical cups. -/
  ofMatching_closure : ∀ w : Weight m, CupDiagram.ofMatching (closureEmb w) = cups (padEmb w)
  /-- Prefix-order reflection and preservation. -/
  prefixLE_iff : ∀ u v : Weight m, (padEmb u).PrefixLE (padEmb v) ↔ u.PrefixLE v
  /-- Strict rank reflection and preservation. -/
  rank_lt_iff : ∀ u v : Weight m,
    Weight.rank (padEmb u) < Weight.rank (padEmb v) ↔ Weight.rank u < Weight.rank v
  /-- Lower-set characterization of the padded image. -/
  lowerSet : ∀ {v : Weight (2 * m)} {w : Weight m},
    v.PrefixLE (padEmb w) → ∃ u : Weight m, padEmb u = v
  /-- Diagram-level equivalence preserving degrees. -/
  diagramEquiv : ∀ a b : Weight m,
    ExtendedHomDiagram a b ≃
      {d : HomDiagram (.ofMatching (closureEmb a)) (.ofMatching (closureEmb b)) //
        d.val ∈ Set.range padEmb}
  /-- Degree preservation on every diagram. -/
  degree_preserved : ∀ {a b : Weight m} (d : ExtendedHomDiagram a b),
    (diagramEquiv a b d).val.degree = d.degree

/-- The canonical closure embedding package for balanced weights of size `m`. -/
def ClosureEmbeddingPackage.canonical (m : ℕ) : ClosureEmbeddingPackage m where
  padEmb := ⟨Weight.pad, Weight.pad_injective⟩
  closureEmb := ⟨Weight.closure, Weight.closure_injective⟩
  cupWeight_closure := Weight.cupWeight_closure
  ofMatching_closure := Weight.ofMatching_closure
  prefixLE_iff := Weight.pad_prefixLE_iff
  rank_lt_iff := pad_rank_lt_iff
  lowerSet := Weight.exists_pad_of_prefixLE
  diagramEquiv := closeDiagramEquiv
  degree_preserved d := closeDiagram_degree d

/-- The canonical `ClosureEmbeddingPackage` has the same cardinality of padded diagrams as
`closureDiagramEquiv`. -/
def ClosureEmbeddingPackage.toClosureDiagramEquiv (a b : Weight m) :
    {d : HomDiagram (.ofMatching a.closure) (.ofMatching b.closure) //
        d.val ∈ Set.range (Weight.pad (m := m))} ≃
      {d : HomDiagram (.ofMatching a.closure) (.ofMatching b.closure) //
        d.val ∈ Set.range (Weight.pad (m := m))} :=
  (closeDiagramEquiv a b).symm.trans (closureDiagramEquiv a b)

end WeightClosure

/-! ## Section 2: All-Cup Corner Circle Orientation, Global Degree & Kink Grading Package -/

section CornerGrading

variable {m : ℕ}

open Classical in
/-- The finite set of all circles formed by two noncrossing matchings `a, b : Matching m`,
constructed without requiring an explicit `Fintype` instance on the quotient. -/
def allCircles (a b : Matching m) : Finset (Circle a b) :=
  Finset.univ.image (circle a b)

/-- Every circle belongs to `allCircles a b`. -/
@[simp] theorem mem_allCircles (a b : Matching m) (c : Circle a b) :
    c ∈ allCircles a b := by
  classical
  obtain ⟨i, hi⟩ := Quotient.exists_rep c
  refine Finset.mem_image.2 ⟨i, Finset.mem_univ i, ?_⟩
  rw [circle_eq_pairOrbit]
  exact hi

/-- Every finite set of circles is a subset of `allCircles a b`. -/
theorem subset_allCircles (a b : Matching m) (S : Finset (Circle a b)) :
    S ⊆ allCircles a b :=
  fun c _ => mem_allCircles a b c

/-- The cardinality of `allCircles a b` equals `a.circleCount b`. -/
theorem card_allCircles (a b : Matching m) : (allCircles a b).card = a.circleCount b := by
  classical
  let _ : Fintype (Circle a b) := Fintype.ofFinite (Circle a b)
  have huniv : allCircles a b = Finset.univ := by
    ext c
    exact ⟨fun _ => Finset.mem_univ c, fun _ => mem_allCircles a b c⟩
  rw [huniv, Finset.card_univ, ← Nat.card_eq_fintype_card]
  rfl

/-- Two noncrossing matchings on `2 * m` vertices form at most `m` circles. -/
theorem circleCount_le (a b : Matching m) : a.circleCount b ≤ m := by
  have h := orientCircles_degree_add_circleCount a b ∅
  simp only [Finset.card_empty, mul_zero, add_zero] at h
  omega

/-- The undotted all-cup diagram `orientCircles a b ∅` has degree `m - a.circleCount b`. -/
theorem orientCircles_empty_degree (a b : Matching m) :
    (orientCircles a b ∅).degree = m - a.circleCount b := by
  have h := orientCircles_degree_add_circleCount a b ∅
  simp only [Finset.card_empty, mul_zero, add_zero] at h
  omega

/-- Natural-number global degree formula: `(orientCircles a b S).degree = m - c(a, b) + 2 |S|`. -/
theorem orientCircles_degree_eq (a b : Matching m) (S : Finset (Circle a b)) :
    (orientCircles a b S).degree = m - a.circleCount b + 2 * S.card := by
  have h := orientCircles_degree_add_circleCount a b S
  have hle := circleCount_le a b
  omega

/-- Every oriented closed Hom diagram has degree `m - c(a, b) + 2 |clockwiseCircles x|`. -/
theorem homDiagram_degree_eq (a b : Matching m)
    (x : HomDiagram (.ofMatching a) (.ofMatching b)) :
    x.degree = m - a.circleCount b + 2 * (clockwiseCircles x).card := by
  have h := homDiagram_degree_add_circleCount a b x
  have hle := circleCount_le a b
  omega

/-- Decomposing any oriented diagram's degree as the minimal (undotted) degree plus twice the
number of clockwise circles. -/
theorem homDiagram_degree_eq_empty_add (a b : Matching m)
    (x : HomDiagram (.ofMatching a) (.ofMatching b)) :
    x.degree = (orientCircles a b ∅).degree + 2 * (clockwiseCircles x).card := by
  rw [homDiagram_degree_eq, orientCircles_empty_degree]

/-- The all-anticlockwise diagram `orientCircles a b ∅` achieves the minimum degree in
`HomDiagram (.ofMatching a) (.ofMatching b)`. -/
theorem orientCircles_empty_degree_le (a b : Matching m)
    (x : HomDiagram (.ofMatching a) (.ofMatching b)) :
    (orientCircles a b ∅).degree ≤ x.degree := by
  rw [homDiagram_degree_eq_empty_add a b x]
  exact Nat.le_add_right _ _

/-- All oriented diagrams between fixed matchings `a, b` share the same degree parity. -/
theorem homDiagram_degree_parity (a b : Matching m)
    (x : HomDiagram (.ofMatching a) (.ofMatching b)) :
    x.degree % 2 = (m - a.circleCount b) % 2 := by
  rw [homDiagram_degree_eq]
  omega

/-- The matching identity has no clockwise circles. -/
theorem clockwiseCircles_matchingIdentity (a : Matching m) :
    clockwiseCircles (HomDiagram.matchingIdentity a) = ∅ := by
  ext C
  simp only [mem_clockwiseCircles, Finset.notMem_empty, iff_false, not_not]
  have hle : leftmost a a C ≤ a.σ (leftmost a a C) := by
    have h := leftmost_le a a (a.σ (leftmost a a C))
    rwa [circle_left, circle_leftmost] at h
  have hlt : leftmost a a C < a.σ (leftmost a a C) := lt_of_le_of_ne hle (a.noFix _).symm
  exact (mem_cupWeight a _).2 hlt

/-- Orienting all circles anticlockwise on the diagonal recovers `HomDiagram.matchingIdentity`. -/
@[simp] theorem orientCircles_empty_self (a : Matching m) :
    orientCircles a a ∅ = HomDiagram.matchingIdentity a := by
  rw [← clockwiseCircles_matchingIdentity a, orientCircles_clockwiseCircles]

/-- A matching paired with itself forms exactly `m` circles. -/
@[simp] theorem circleCount_self (a : Matching m) : a.circleCount a = m := by
  have h := homDiagram_degree_add_circleCount a a (HomDiagram.matchingIdentity a)
  rw [HomDiagram.degree_matchingIdentity, clockwiseCircles_matchingIdentity,
    Finset.card_empty] at h
  omega

/-- Two noncrossing matchings form `m` circles iff they are equal. -/
theorem circleCount_eq_m_iff (a b : Matching m) : a.circleCount b = m ↔ a = b := by
  constructor
  · intro hc
    have hd : (orientCircles a b ∅).degree = 0 := by
      rw [orientCircles_empty_degree, hc, Nat.sub_self]
    change (CupDiagram.ofMatching a).degree (orientCircles a b ∅).val +
      (CupDiagram.ofMatching b).degree (orientCircles a b ∅).val = 0 at hd
    obtain ⟨hda, hdb⟩ := Nat.add_eq_zero_iff.1 hd
    have ha := (CupDiagram.ofMatching a).weight_eq_of_degree_zero
      (CupDiagram.oriented_cupWeight a) (orientCircles a b ∅).property.1
      (CupDiagram.degree_cupWeight a) hda
    have hb := (CupDiagram.ofMatching b).weight_eq_of_degree_zero
      (CupDiagram.oriented_cupWeight b) (orientCircles a b ∅).property.2
      (CupDiagram.degree_cupWeight b) hdb
    exact cupWeight_injective (ha.trans hb.symm)
  · rintro rfl
    exact circleCount_self a

/-- The undotted all-cup diagram has degree zero iff `a = b`. -/
theorem orientCircles_empty_degree_zero_iff (a b : Matching m) :
    (orientCircles a b ∅).degree = 0 ↔ a = b := by
  rw [orientCircles_empty_degree, ← circleCount_eq_m_iff]
  have hle := circleCount_le a b
  omega

/-- An all-cup diagram `orientCircles a b S` has degree zero iff `a = b` and `S = ∅`. -/
theorem orientCircles_degree_zero_iff (a b : Matching m) (S : Finset (Circle a b)) :
    (orientCircles a b S).degree = 0 ↔ a = b ∧ S = ∅ := by
  rw [orientCircles_degree_eq]
  have hle := circleCount_le a b
  constructor
  · intro h
    have hcard : S.card = 0 := by omega
    have hc : a.circleCount b = m := by omega
    exact ⟨(circleCount_eq_m_iff a b).1 hc, Finset.card_eq_zero.1 hcard⟩
  · rintro ⟨rfl, rfl⟩
    simp [circleCount_self]

/-- An all-cup diagram `orientCircles a b S` has degree one iff `c(a, b) + 1 = m` and `S = ∅`
(so every degree-one corner morphism is undotted). -/
theorem orientCircles_degree_one_iff (a b : Matching m) (S : Finset (Circle a b)) :
    (orientCircles a b S).degree = 1 ↔ a.circleCount b + 1 = m ∧ S = ∅ := by
  rw [orientCircles_degree_eq]
  have hle := circleCount_le a b
  constructor
  · intro h
    have hcard : S.card = 0 := by omega
    exact ⟨by omega, Finset.card_eq_zero.1 hcard⟩
  · rintro ⟨hc, rfl⟩
    simp only [Finset.card_empty, mul_zero, add_zero]
    omega

open Classical in
/-- Flipping a single anticlockwise circle to clockwise increases the degree by exactly `2`. -/
theorem orientCircles_degree_insert (a b : Matching m) {S : Finset (Circle a b)}
    {c : Circle a b} (hc : c ∉ S) :
    (orientCircles a b (insert c S)).degree = (orientCircles a b S).degree + 2 := by
  rw [orientCircles_degree_eq, orientCircles_degree_eq, Finset.card_insert_of_notMem hc]
  omega

open Classical in
/-- Flipping a single clockwise circle to anticlockwise decreases the degree by exactly `2`. -/
theorem orientCircles_degree_erase (a b : Matching m) {S : Finset (Circle a b)}
    {c : Circle a b} (hc : c ∈ S) :
    (orientCircles a b (S.erase c)).degree + 2 = (orientCircles a b S).degree := by
  have h := orientCircles_degree_insert a b (S := S.erase c) (c := c) (Finset.notMem_erase c S)
  rw [Finset.insert_erase hc] at h
  exact h.symm

/-- Reversing all circles achieves the maximum degree `m + a.circleCount b`. -/
theorem orientCircles_degree_allCircles (a b : Matching m) :
    (orientCircles a b (allCircles a b)).degree = m + a.circleCount b := by
  rw [orientCircles_degree_eq, card_allCircles]
  have hle := circleCount_le a b
  omega

/-- Every oriented closed diagram has degree at most `m + a.circleCount b`. -/
theorem homDiagram_degree_le_max (a b : Matching m)
    (x : HomDiagram (.ofMatching a) (.ofMatching b)) :
    x.degree ≤ m + a.circleCount b := by
  rw [homDiagram_degree_eq]
  have hcard : (clockwiseCircles x).card ≤ a.circleCount b := by
    rw [← card_allCircles]
    exact Finset.card_le_card (subset_allCircles a b _)
  have hle := circleCount_le a b
  omega

open Classical in
/-- **Complement Poincaré duality of the closed corner degree**: reversing the orientation of
every circle sends degree `d` to `2 * m - d`. -/
theorem orientCircles_degree_compl_sum (a b : Matching m) (S : Finset (Circle a b)) :
    (orientCircles a b S).degree + (orientCircles a b (allCircles a b \ S)).degree = 2 * m := by
  rw [orientCircles_degree_eq, orientCircles_degree_eq,
    Finset.card_sdiff_of_subset (subset_allCircles a b S), card_allCircles]
  have hcard : S.card ≤ a.circleCount b := by
    rw [← card_allCircles]
    exact Finset.card_le_card (subset_allCircles a b S)
  have hle := circleCount_le a b
  omega

/-- On the diagonal `a = b`, every oriented diagram has even degree `2 * |clockwiseCircles x|`. -/
theorem homDiagram_self_degree (a : Matching m)
    (x : HomDiagram (.ofMatching a) (.ofMatching a)) :
    x.degree = 2 * (clockwiseCircles x).card := by
  rw [homDiagram_degree_eq, circleCount_self, Nat.sub_self, zero_add]

/-! ### Arc-degree decomposition, parity alternation, and kink straightening -/

/-- `arcDegree` is symmetric in its two endpoints. -/
theorem arcDegree_symm (w : Weight m) (i j : Fin (2 * m)) :
    arcDegree w i j = arcDegree w j i := by
  rw [arcDegree_eq, arcDegree_eq, min_comm]

/-- Each arc contributes at most `1` to the degree. -/
theorem arcDegree_le_one (w : Weight m) (i j : Fin (2 * m)) : arcDegree w i j ≤ 1 := by
  rw [arcDegree_eq]
  split_ifs <;> omega

/-- An arc has degree `0` iff its leftmost endpoint is down. -/
theorem arcDegree_eq_zero_iff (w : Weight m) (i j : Fin (2 * m)) :
    arcDegree w i j = 0 ↔ min i j ∈ w.val := by
  rw [arcDegree_eq]
  split_ifs with h <;> simp [h]

/-- An arc has degree `1` iff its leftmost endpoint is up. -/
theorem arcDegree_eq_one_iff (w : Weight m) (i j : Fin (2 * m)) :
    arcDegree w i j = 1 ↔ min i j ∉ w.val := by
  rw [arcDegree_eq]
  split_ifs with h <;> simp [h]

/-- The degree of an all-cup diagram `(CupDiagram.ofMatching a)` equals the sum of `arcDegree`
over its left cup endpoints. -/
theorem cupDiagram_degree_eq_sum_arcDegree (a : Matching m) (w : Weight m) :
    (CupDiagram.ofMatching a).degree w =
      ∑ i ∈ Finset.univ.filter (fun i => i < a.σ i), arcDegree w i (a.σ i) := by
  classical
  unfold CupDiagram.degree
  change (Finset.univ.filter fun i => i < a.σ i ∧ i ∉ w.val).card = _
  have hfilt : (Finset.univ.filter fun i => i < a.σ i ∧ i ∉ w.val) =
      (Finset.univ.filter fun i => i < a.σ i).filter (fun i => i ∉ w.val) := by
    ext i
    simp [and_comm]
  rw [hfilt, Finset.card_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hlt : i < a.σ i := (Finset.mem_filter.1 hi).2
  rw [arcDegree_eq, min_eq_left hlt.le]
  by_cases hm : i ∈ w.val <;> simp [hm]

/-- Total degree of an oriented closed Hom diagram expressed as the sum of local `arcDegree`s
over all cups of `a` and all caps of `b`. -/
theorem homDiagram_degree_eq_sum_arcDegree (a b : Matching m)
    (x : HomDiagram (.ofMatching a) (.ofMatching b)) :
    x.degree =
      (∑ i ∈ Finset.univ.filter (fun i => i < a.σ i), arcDegree x.val i (a.σ i)) +
        ∑ i ∈ Finset.univ.filter (fun i => i < b.σ i), arcDegree x.val i (b.σ i) := by
  unfold HomDiagram.degree
  rw [cupDiagram_degree_eq_sum_arcDegree, cupDiagram_degree_eq_sum_arcDegree]

/-- **Kink-straightening invariance across arbitrary circle orientations**: for any circle
orientation `S` and any kink `(i, j)` of `a` with `b.σ i ≠ j` and no cap partner strictly
between `i` and `j`, straightening the kink drops the local arc-degree by exactly `1`. -/
theorem kink_arcDegree_orientCircles (a b : Matching m) (S : Finset (Circle a b))
    {i j : Fin (2 * m)} (hij : i < j) (hcup : a.σ i = j) (hcap : b.σ i ≠ j)
    (hid : ¬ (i < b.σ i ∧ b.σ i < j)) (hjd : ¬ (i < b.σ j ∧ b.σ j < j)) :
    arcDegree (orientCircles a b S).val i j +
        arcDegree (orientCircles a b S).val i (b.σ i) +
        arcDegree (orientCircles a b S).val j (b.σ j) =
      arcDegree (orientCircles a b S).val (b.σ i) (b.σ j) + 1 :=
  kink_arcDegree a b (orientCircles a b S).val (orientCircles a b S).property.1
    (orientCircles a b S).property.2 hij hcup hcap hid hjd

open Classical in
/-- **Intrinsic left-to-right circle orientation rule**: in `orientCircles a b S`, a vertex `u`
carries a down symbol iff the parity of the number of vertices on its circle strictly to its
left agrees with whether its circle is anticlockwise (`∉ S`). -/
theorem mem_orientCircles_iff_even_circle_lt (a b : Matching m) (S : Finset (Circle a b))
    (u : Fin (2 * m)) :
    u ∈ (orientCircles a b S).val.val ↔
      (Even (Finset.univ.filter fun x => circle a b x = circle a b u ∧ x < u).card ↔
        circle a b u ∉ S) := by
  rw [mem_orientCircles, down_iff]
  have hp := even_iff_even_leftmost_iff_even_circle_lt a b u
  tauto

open Classical in
/-- On any circle, the count of vertices from other circles strictly to the left of `u` has the
same parity as the leftmost vertex index of that circle. -/
theorem even_outside_iff_even_leftmost (a b : Matching m) (u : Fin (2 * m)) :
    Even (Finset.univ.filter fun x => circle a b x ≠ circle a b u ∧ x < u).card ↔
      Even (leftmost a b (circle a b u)).val := by
  have h1 := even_card_outside_const a b (circle a b u) rfl (circle_leftmost a b (circle a b u))
  have hl : (Finset.univ.filter fun x =>
      circle a b x ≠ circle a b u ∧ x < leftmost a b (circle a b u)).card =
      (leftmost a b (circle a b u)).val := by
    have hsub : Finset.univ.filter (fun x =>
        circle a b x ≠ circle a b u ∧ x < leftmost a b (circle a b u)) =
        Finset.Iio (leftmost a b (circle a b u)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio,
        and_iff_right_iff_imp]
      intro hlt hEq
      have hle : leftmost a b (circle a b u) ≤ x := hEq ▸ leftmost_le a b x
      exact hlt.not_ge hle
    rw [hsub, Fin.card_Iio]
  rwa [hl] at h1

/-! ### Quantum-to-combinatorial degree bridge in `Arc₀` -/

section QuantumDegree

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (r a b : Matching m)

/-- The quantum degree of every dotted basis morphism in the all-cup corner is nonnegative. -/
theorem arc₀_degree_nonneg
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    0 ≤ Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) S := by
  rw [← cornerDiagramEquiv_degree (P := P) (k := k) r a b S]
  exact Int.natCast_nonneg _

/-- Exact characterization of degree-zero dotted basis morphisms in the all-cup corner. -/
theorem arc₀_degree_eq_zero_iff
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) S = 0 ↔ a = b ∧ S = ∅ := by
  rw [← cornerDiagramEquiv_degree (P := P) (k := k) r a b S, Int.natCast_eq_zero,
    cornerDiagramEquiv_degree_eq, orientCircles_degree_zero_iff, Finset.map_eq_empty]

/-- Exact characterization of degree-one dotted basis morphisms in the all-cup corner. -/
theorem arc₀_degree_eq_one_iff
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) S = 1 ↔
      a.circleCount b + 1 = m ∧ S = ∅ := by
  rw [← cornerDiagramEquiv_degree (P := P) (k := k) r a b S,
    show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, Int.natCast_inj,
    cornerDiagramEquiv_degree_eq, orientCircles_degree_one_iff, Finset.map_eq_empty]

open Classical in
/-- Inserting a dot on an undotted cycle increases `Arc₀.degree` by `2`. -/
theorem arc₀_degree_insert
    {S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)))}
    {c : Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm))} (hc : c ∉ S) :
    Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) (insert c S) =
      Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) S + 2 := by
  rw [← cornerDiagramEquiv_degree (P := P) (k := k) r a b,
    ← cornerDiagramEquiv_degree (P := P) (k := k) r a b,
    cornerDiagramEquiv_degree_eq, cornerDiagramEquiv_degree_eq, Finset.map_insert]
  have hnot : cornerCircleEquiv (P := P) (k := k) r a b c ∉
      S.map (cornerCircleEquiv (P := P) (k := k) r a b).toEmbedding := by
    simpa [Finset.mem_map] using hc
  rw [Equiv.coe_toEmbedding, orientCircles_degree_insert a b hnot]
  omega

open Classical in
/-- Complement duality for `Arc₀.degree`: `deg(S) + deg(Sᶜ) = 2 * m`. -/
theorem arc₀_degree_compl_sum
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) S +
      Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) Sᶜ = 2 * (m : ℤ) := by
  let e := cornerCircleEquiv (P := P) (k := k) r a b
  have hcompl : Sᶜ.map e.toEmbedding = allCircles a b \ S.map e.toEmbedding := by
    ext C
    obtain ⟨D, rfl⟩ := e.surjective C
    simp [Finset.mem_sdiff]
  rw [← cornerDiagramEquiv_degree (P := P) (k := k) r a b S,
    ← cornerDiagramEquiv_degree (P := P) (k := k) r a b Sᶜ,
    cornerDiagramEquiv_degree_eq, cornerDiagramEquiv_degree_eq, hcompl]
  have hsum := orientCircles_degree_compl_sum a b (S.map e.toEmbedding)
  dsimp only [e] at hsum ⊢
  omega

open Classical in
/-- Bundled circle-orientation, kink-grading, and global quantum-to-combinatorial degree
package for a pair of matchings `(a, b)` in the all-cup corner
(Brundan–Stroppel I, Lemma 2.1; X 3984–3996). -/
structure CornerGradingPackage (r a b : Matching m) where
  /-- Identification of `Arc₀` cycles with matching circles. -/
  circleEquiv :
    Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)) ≃ Circle a b
  /-- Identification of dotted cycle subsets with oriented extended Hom diagrams. -/
  diagramEquiv :
    Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm))) ≃
      ExtendedHomDiagram (cupWeight a) (cupWeight b)
  /-- Global equality of combinatorial degree and quantum `Arc₀.degree`. -/
  degree_eq_quantum : ∀ S,
    ((diagramEquiv S).degree : ℤ) =
      Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) S
  /-- Global combinatorial degree formula `(diagramEquiv S).degree + c(a, b) = m + 2 |S|`. -/
  degree_add_circles : ∀ S,
    (diagramEquiv S).degree + a.circleCount b = m + 2 * S.card
  /-- Complement duality `deg(S) + deg(Sᶜ) = 2 * m`. -/
  compl_duality : ∀ S,
    (diagramEquiv S).degree + (diagramEquiv Sᶜ).degree = 2 * m
  /-- Local kink-straightening arc-degree drop across every orientation `S`. -/
  kink_drop : ∀ S {i j : Fin (2 * m)}, i < j → a.σ i = j → b.σ i ≠ j →
    ¬ (i < b.σ i ∧ b.σ i < j) → ¬ (i < b.σ j ∧ b.σ j < j) →
    arcDegree (diagramEquiv S).val i j +
      arcDegree (diagramEquiv S).val i (b.σ i) +
      arcDegree (diagramEquiv S).val j (b.σ j) =
    arcDegree (diagramEquiv S).val (b.σ i) (b.σ j) + 1

open Classical in
/-- Construct the canonical `CornerGradingPackage` for any pair of matchings `a, b : Matching m`. -/
def CornerGradingPackage.canonical (r a b : Matching m) :
    CornerGradingPackage (P := P) (k := k) r a b where
  circleEquiv := cornerCircleEquiv (P := P) (k := k) r a b
  diagramEquiv := cornerDiagramEquiv (P := P) (k := k) r a b
  degree_eq_quantum := cornerDiagramEquiv_degree (P := P) (k := k) r a b
  degree_add_circles S := by
    rw [cornerDiagramEquiv_degree_eq]
    simpa [Finset.card_map] using
      orientCircles_degree_add_circleCount a b
        (S.map (cornerCircleEquiv (P := P) (k := k) r a b).toEmbedding)
  compl_duality S := by
    have h := arc₀_degree_compl_sum (P := P) (k := k) r a b S
    rw [← cornerDiagramEquiv_degree (P := P) (k := k) r a b S,
      ← cornerDiagramEquiv_degree (P := P) (k := k) r a b Sᶜ] at h
    omega
  kink_drop S _ _ hij hcup hcap hid hjd := by
    simp only [cornerDiagramEquiv_weight]
    exact kink_arcDegree_orientCircles a b
      (S.map (cornerCircleEquiv (P := P) (k := k) r a b).toEmbedding) hij hcup hcap hid hjd

end QuantumDegree

end CornerGrading

/-! ## Section 3: Corner Basis Coordinates, Diagonal Frobenius & Mixed Saddle Package -/

section CornerAlgebra

variable {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching m)

/-- The undotted diagonal corner basis element is the categorical identity morphism. -/
theorem cornerBasis_end_id (a : Matching m) :
    cornerBasis r a a hT (cornerDiagramEquiv (P := P) (k := k) r a a ∅) =
      𝟙 ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) := by
  rw [cornerBasis_apply_diagramEquiv, Annular.dotted_empty_id]

/-- Diagonal corner basis elements commute pairwise under composition. -/
theorem cornerBasis_end_comp_comm (a : Matching m)
    (S U : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r a).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    let label := cornerDiagramEquiv (P := P) (k := k) r a a
    cornerBasis r a a hT (label S) ≫ cornerBasis r a a hT (label U) =
      cornerBasis r a a hT (label U) ≫ cornerBasis r a a hT (label S) := by
  classical
  dsimp only
  rw [cornerBasis_end_comp, cornerBasis_end_comp]
  by_cases hd : Disjoint S U
  · rw [ite_eq_left hd, ite_eq_left hd.symm, Finset.union_comm]
  · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.symm)]

include hT in
/-- **Commutativity of diagonal corner endomorphisms**: the entire endomorphism algebra of
`(Arc₀.reduce P k _).obj (Matching.toArc P k r a)` is commutative (X 3992–3996). -/
theorem cornerBasis_end_comm (a : Matching m)
    (f g : (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
      (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a)) :
    f ≫ g = g ≫ f := by
  classical
  let B := cornerBasis r a a hT
  let e := cornerDiagramEquiv (P := P) (k := k) r a a
  have hbasis (x y : ExtendedHomDiagram (cupWeight a) (cupWeight a)) :
      B x ≫ B y = B y ≫ B x := by
    obtain ⟨S, rfl⟩ := e.surjective x
    obtain ⟨U, rfl⟩ := e.surjective y
    exact cornerBasis_end_comp_comm hT r a S U
  conv_lhs => rw [← B.linearCombination_repr f, ← B.linearCombination_repr g]
  conv_rhs => rw [← B.linearCombination_repr f, ← B.linearCombination_repr g]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [hbasis x y, smul_comm]

/-- Every nonempty dotted diagonal corner basis element squares to zero (`k[X]/X²` nilpotence). -/
theorem cornerBasis_end_sq_zero (a : Matching m)
    {S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r a).perm⁻¹ * (Matching.toArc P k r a).perm)))}
    (hS : S.Nonempty) :
    let label := cornerDiagramEquiv (P := P) (k := k) r a a
    cornerBasis r a a hT (label S) ≫ cornerBasis r a a hT (label S) = 0 := by
  dsimp only
  rw [cornerBasis_end_comp]
  have hnd : ¬ Disjoint S S := fun hd => by
    obtain ⟨c, hc⟩ := hS
    exact Finset.disjoint_left.1 hd hc hc
  exact ite_eq_right hnd

open Classical in
/-- Multiplying a diagonal basis element by a single clockwise circle `c` inserts `c` if absent
and vanishes if `c` is already dotted. -/
theorem cornerBasis_end_singleton_comp (a : Matching m)
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r a).perm⁻¹ * (Matching.toArc P k r a).perm))))
    (c : Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r a).perm⁻¹ * (Matching.toArc P k r a).perm))) :
    let label := cornerDiagramEquiv (P := P) (k := k) r a a
    cornerBasis r a a hT (label S) ≫ cornerBasis r a a hT (label {c}) =
      if c ∉ S then cornerBasis r a a hT (label (insert c S)) else 0 := by
  dsimp only
  rw [cornerBasis_end_comp]
  by_cases hc : c ∉ S
  · have hd : Disjoint S {c} := Finset.disjoint_singleton_right.2 hc
    rw [ite_eq_left hd, ite_eq_left hc, Finset.union_singleton]
  · have hnd : ¬ Disjoint S {c} := fun hd => hc (Finset.disjoint_singleton_right.1 hd)
    rw [ite_eq_right hnd, ite_eq_right hc]

open Classical in
/-- Exact basis-coordinate formula for diagonal corner composition. -/
theorem cornerBasis_end_comp_repr (a : Matching m)
    (S U W : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r a).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    let label := cornerDiagramEquiv (P := P) (k := k) r a a
    (cornerBasis r a a hT).repr
        (cornerBasis r a a hT (label S) ≫ cornerBasis r a a hT (label U)) (label W) =
      if Disjoint S U ∧ S ∪ U = W then 1 else 0 := by
  dsimp only
  rw [cornerBasis_end_comp]
  by_cases hd : Disjoint S U
  · rw [ite_eq_left hd, Module.Basis.repr_self, Finsupp.single_apply,
      (cornerDiagramEquiv (P := P) (k := k) r a a).injective.eq_iff]
    by_cases heq : S ∪ U = W
    · simp [hd, heq]
    · simp [hd, heq, Ne.symm heq]
  · rw [ite_eq_right hd, map_zero, Finsupp.zero_apply, ite_eq_right (fun h => hd h.1)]

/-- Diagonal corner basis elements have even combinatorial degree `2 * |S|`. -/
theorem cornerBasis_end_degree (a : Matching m)
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r a).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    (cornerDiagramEquiv (P := P) (k := k) r a a S).degree = 2 * S.card := by
  rw [cornerDiagramEquiv_degree_eq, orientCircles_degree_eq, circleCount_self, Nat.sub_self,
    zero_add, Finset.card_map]

/-- Pigeonhole nilpotence bound on diagonal corner endomorphisms: whenever `|S| + |U| > m`,
the product of the corresponding diagonal basis elements vanishes. -/
theorem cornerBasis_end_card_add_gt_eq_zero (a : Matching m)
    {S U : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r a).perm⁻¹ * (Matching.toArc P k r a).perm)))}
    (hgt : m < S.card + U.card) :
    let label := cornerDiagramEquiv (P := P) (k := k) r a a
    cornerBasis r a a hT (label S) ≫ cornerBasis r a a hT (label U) = 0 := by
  classical
  dsimp only
  rw [cornerBasis_end_comp]
  have hnd : ¬ Disjoint S U := by
    intro hd
    have hcard_union : (S ∪ U).card = S.card + U.card := Finset.card_union_of_disjoint hd
    have hle : (S ∪ U).card ≤ m := by
      have h1 : (S ∪ U).card ≤
          ((S ∪ U).map (cornerCircleEquiv (P := P) (k := k) r a a).toEmbedding).card := by
        rw [Finset.card_map]
      have h2 : ((S ∪ U).map (cornerCircleEquiv (P := P) (k := k) r a a).toEmbedding).card ≤
          (allCircles a a).card :=
        Finset.card_le_card (subset_allCircles a a _)
      rw [card_allCircles, circleCount_self] at h2
      exact h1.trans h2
    omega
  exact ite_eq_right hnd

/-- **Degree additivity of corner basis composition**: every nonzero term `z` in the product
`cornerBasis r a b hT x ≫ cornerBasis r b c hT y` satisfies `z.degree = x.degree + y.degree`. -/
theorem cornerBasis_comp_degree {a b c : Matching m}
    (x : ExtendedHomDiagram (cupWeight a) (cupWeight b))
    (y : ExtendedHomDiagram (cupWeight b) (cupWeight c))
    (z : ExtendedHomDiagram (cupWeight a) (cupWeight c))
    (hne : (cornerBasis r a c hT).repr
      (cornerBasis r a b hT x ≫ cornerBasis r b c hT y) z ≠ 0) :
    z.degree = x.degree + y.degree := by
  classical
  obtain ⟨S₁, rfl⟩ := (cornerDiagramEquiv (P := P) (k := k) r a b).surjective x
  obtain ⟨S₂, rfl⟩ := (cornerDiagramEquiv (P := P) (k := k) r b c).surjective y
  obtain ⟨U, rfl⟩ := (cornerDiagramEquiv (P := P) (k := k) r a c).surjective z
  have hmem := Arc₀.dotted₀_comp_mem hT (Matching.toArc P k r a)
    (Matching.toArc P k r b) (Matching.toArc P k r c) S₁ S₂
  rw [cornerBasis_apply_diagramEquiv, cornerBasis_apply_diagramEquiv,
    cornerBasis_repr_apply_diagramEquiv] at hne
  have hdeg_eq : Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r c) U =
      Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) S₁ +
        Arc₀.degree (Matching.toArc P k r b) (Matching.toArc P k r c) S₂ := by
    by_contra hne_deg
    have hzero : ∀ f ∈ Arc₀.homDeg hT (Matching.toArc P k r a) (Matching.toArc P k r c)
        (Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) S₁ +
          Arc₀.degree (Matching.toArc P k r b) (Matching.toArc P k r c) S₂),
        (Arc₀.dotted₀Basis hT (Matching.toArc P k r a) (Matching.toArc P k r c)).repr f U = 0 := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨⟨W, hW⟩, rfl⟩ := h
        have hWne : W ≠ U := fun he => hne_deg (he ▸ hW)
        have hb : Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r c) W =
            Arc₀.dotted₀Basis hT (Matching.toArc P k r a) (Matching.toArc P k r c) W := by
          simp [Arc₀.dotted₀Basis]
        dsimp only
        rw [hb, Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right (Ne.symm hWne)]
      | zero => simp
      | add _ _ _ _ h1 h2 => simp [h1, h2]
      | smul _ _ _ h1 => simp [h1]
    exact hne (hzero _ hmem)
  have hx := cornerDiagramEquiv_degree (P := P) (k := k) r a b S₁
  have hy := cornerDiagramEquiv_degree (P := P) (k := k) r b c S₂
  have hz := cornerDiagramEquiv_degree (P := P) (k := k) r a c U
  omega

/-! ### Low-degree corner Homs and mixed undotted saddle compositions -/

/-- A transposition between two matchings reduces the circle count by exactly `1`. -/
theorem swap_circleCount {a b : Matching m} {p q : Matching.Evens m}
    (h : a.evenPerm b = Equiv.swap p q) (hpq : p ≠ q) :
    a.circleCount b + 1 = m := by
  classical
  have hc1 : a.circleCount b =
      Fintype.card (Quotient (Perm.SameCycle.setoid (a.evenPerm b))) := by
    unfold Matching.circleCount
    rw [← Nat.card_congr (Matching.cyclesEvenPermEquiv a b), Nat.card_eq_fintype_card]
  have hc2 : Fintype.card (Quotient (Perm.SameCycle.setoid (a.evenPerm b))) =
      Fintype.card {i : Matching.Evens m // i ≠ q} := by
    rw [h]
    exact (Fintype.card_congr (swapCycleEquiv hpq)).symm
  have hsize := Fintype.card_subtype_compl (fun i : Matching.Evens m => i = q)
  have hone : Fintype.card {i : Matching.Evens m // i = q} = 1 := Fintype.card_unique
  rw [hone, Matching.card_evens a] at hsize
  change Fintype.card {i : Matching.Evens m // i ≠ q} = m - 1 at hsize
  have hpos : 1 ≤ m := by
    have hq : 0 < Fintype.card (Matching.Evens m) := Fintype.card_pos_iff.2 ⟨q⟩
    rw [Matching.card_evens a] at hq
    omega
  omega

/-- The undotted saddle between matchings differing by a nontrivial transposition has
combinatorial degree `1`. -/
theorem swap_undotted_degree {a b : Matching m} {p q : Matching.Evens m}
    (h : a.evenPerm b = Equiv.swap p q) (hpq : p ≠ q) :
    (cornerDiagramEquiv (P := P) (k := k) r a b ∅).degree = 1 := by
  have hdeg := Arc₀.degree_empty_of_swap
    ((Matching.toArc_perm a b P k r).trans h) hpq
  have hc := cornerDiagramEquiv_degree (P := P) (k := k) r a b ∅
  omega

/-- **Uniqueness of the transposition saddle**: if `a.evenPerm b = Equiv.swap p q` (`p ≠ q`),
then `cornerDiagramEquiv r a b ∅` is the unique degree-one diagram in
`ExtendedHomDiagram (cupWeight a) (cupWeight b)`. -/
theorem swap_unique_degree_one {a b : Matching m} {p q : Matching.Evens m}
    (h : a.evenPerm b = Equiv.swap p q) (hpq : p ≠ q)
    (d : ExtendedHomDiagram (cupWeight a) (cupWeight b)) (hd : d.degree = 1) :
    d = cornerDiagramEquiv (P := P) (k := k) r a b ∅ := by
  have hsub := degree_one_hom_subsingleton (cupWeight a) (cupWeight b)
  have h1 : (⟨d, hd⟩ : {x : ExtendedHomDiagram (cupWeight a) (cupWeight b) // x.degree = 1}) =
      ⟨cornerDiagramEquiv (P := P) (k := k) r a b ∅,
        swap_undotted_degree (P := P) (k := k) r h hpq⟩ :=
    Subsingleton.elim _ _
  exact congrArg Subtype.val h1

/-- For a transposition saddle `a.evenPerm b = Equiv.swap p q`, the undotted middle weight equals
one of the two outer weights `cupWeight a` or `cupWeight b`. -/
theorem swap_middle_weight_eq_end {a b : Matching m} {p q : Matching.Evens m}
    (h : a.evenPerm b = Equiv.swap p q) (hpq : p ≠ q) :
    (orientCircles a b ∅).val = cupWeight a ∨ (orientCircles a b ∅).val = cupWeight b := by
  have hdeg : (matchingDiagramEquiv a b (orientCircles a b ∅)).degree = 1 := by
    rw [matchingDiagramEquiv_degree, orientCircles_empty_degree]
    have hc := swap_circleCount h hpq
    omega
  have h1 := weight_eq_end_of_degree_one (matchingDiagramEquiv a b (orientCircles a b ∅)) hdeg
  simpa only [matchingDiagramEquiv_weight] using h1

/-- **Complete multiplicative & grading description of two distinct undotted saddles**:
composing two distinct transposition saddles produces the undotted basis generator with
coefficient `1`, combinatorial degree `2`, circle count `m - 2`, and middle weight dominating
both factor weights in `Weight.PrefixLE` (X 3987–3996). -/
theorem mixed_saddle_comp_summary {a b c : Matching m}
    {p q u v : Matching.Evens m} (h₁ : a.evenPerm b = Equiv.swap p q)
    (h₂ : b.evenPerm c = Equiv.swap u v) (hpq : p ≠ q) (huv : u ≠ v)
    (hne : Equiv.swap p q ≠ Equiv.swap u v) :
    let d₁ := cornerDiagramEquiv (P := P) (k := k) r a b ∅
    let d₂ := cornerDiagramEquiv (P := P) (k := k) r b c ∅
    let d₃ := cornerDiagramEquiv (P := P) (k := k) r a c ∅
    cornerBasis r a b hT d₁ ≫ cornerBasis r b c hT d₂ = cornerBasis r a c hT d₃ ∧
      d₃.degree = 2 ∧
      a.circleCount c + 2 = m ∧
      (d₁.val.PrefixLE d₃.val ∧ d₂.val.PrefixLE d₃.val) := by
  dsimp only
  have hcomp := cornerBasis_undotted_comp_of_swap_ne hT r h₁ h₂ huv hne
  have hrepr : (cornerBasis r a c hT).repr
      (cornerBasis r a b hT (cornerDiagramEquiv (P := P) (k := k) r a b ∅) ≫
        cornerBasis r b c hT (cornerDiagramEquiv (P := P) (k := k) r b c ∅))
      (cornerDiagramEquiv (P := P) (k := k) r a c ∅) = 1 := by
    rw [hcomp, Module.Basis.repr_self, Finsupp.single_eq_same]
  have hrepr_ne : (cornerBasis r a c hT).repr
      (cornerBasis r a b hT (cornerDiagramEquiv (P := P) (k := k) r a b ∅) ≫
        cornerBasis r b c hT (cornerDiagramEquiv (P := P) (k := k) r b c ∅))
      (cornerDiagramEquiv (P := P) (k := k) r a c ∅) ≠ 0 := by
    rw [hrepr]
    exact one_ne_zero
  have hd₁ : (cornerDiagramEquiv (P := P) (k := k) r a b ∅).degree = 1 :=
    swap_undotted_degree (P := P) (k := k) r h₁ hpq
  have hd₂ : (cornerDiagramEquiv (P := P) (k := k) r b c ∅).degree = 1 :=
    swap_undotted_degree (P := P) (k := k) r h₂ huv
  have hd₃ : (cornerDiagramEquiv (P := P) (k := k) r a c ∅).degree = 2 := by
    have hadd := cornerBasis_comp_degree hT r _ _ _ hrepr_ne
    omega
  have hc₃ : a.circleCount c + 2 = m := by
    have hglob := orientCircles_degree_add_circleCount a c ∅
    rw [Finset.card_empty, mul_zero, add_zero] at hglob
    rw [cornerDiagramEquiv_degree_eq, Finset.map_empty] at hd₃
    omega
  have hpre := cornerBasis_comp_prefixLE hT r a b c _ _ _ hrepr_ne
  exact ⟨hcomp, hd₃, hc₃, hpre⟩

/-- Bundled low-degree corner Hom package for a pair of matchings `(a, b)`, recording the
`cornerBasis` coordinates, degree-0 and degree-1 subsingleton bounds, and diagonal Frobenius
commutativity/nilpotence (X 3984–4007). -/
structure CornerLowDegreePackage (r a b : Matching m) where
  /-- The diagram-indexed basis of the reduced matching Hom space. -/
  basis : Module.Basis (ExtendedHomDiagram (cupWeight a) (cupWeight b)) k
    ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
      (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r b))
  /-- At most one degree-zero diagram exists between `a` and `b`. -/
  degZeroSubsingleton : Subsingleton {d : ExtendedHomDiagram (cupWeight a) (cupWeight b) //
    d.degree = 0}
  /-- At most one degree-one diagram exists between `a` and `b`. -/
  degOneSubsingleton : Subsingleton {d : ExtendedHomDiagram (cupWeight a) (cupWeight b) //
    d.degree = 1}
  /-- No degree-one endomorphism diagram exists at `a`. -/
  diagNoDegOne : ∀ d : ExtendedHomDiagram (cupWeight a) (cupWeight a), d.degree ≠ 1
  /-- The diagonal corner endomorphism algebra at `a` is commutative. -/
  diagComm : ∀ f g : (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
    (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a), f ≫ g = g ≫ f
  /-- Every positive-degree diagonal corner basis element squares to zero. -/
  diagSqZero : ∀ S : Finset (Quotient (Perm.SameCycle.setoid
    ((Matching.toArc P k r a).perm⁻¹ * (Matching.toArc P k r a).perm))),
    S.Nonempty →
      cornerBasis r a a hT (cornerDiagramEquiv (P := P) (k := k) r a a S) ≫
        cornerBasis r a a hT (cornerDiagramEquiv (P := P) (k := k) r a a S) = 0

/-- Construct the canonical `CornerLowDegreePackage` for matchings `a, b : Matching m`. -/
def CornerLowDegreePackage.canonical (r a b : Matching m) :
    CornerLowDegreePackage hT r a b where
  basis := cornerBasis r a b hT
  degZeroSubsingleton := degree_zero_extendedHom_subsingleton (cupWeight a) (cupWeight b)
  degOneSubsingleton := degree_one_hom_subsingleton (cupWeight a) (cupWeight b)
  diagNoDegOne := diagonal_degree_ne_one
  diagComm := cornerBasis_end_comm hT r a
  diagSqZero _ hS := cornerBasis_end_sq_zero hT r a hS

/-- Bundled witness of two distinct consecutive undotted transposition saddles and their exact
degree-2 composition product (X 3987–3996). -/
structure MixedSaddleComposition (r : Matching m) (a b c : Matching m) where
  /-- First transposition left endpoint. -/
  p : Matching.Evens m
  /-- First transposition right endpoint. -/
  q : Matching.Evens m
  /-- Second transposition left endpoint. -/
  u : Matching.Evens m
  /-- Second transposition right endpoint. -/
  v : Matching.Evens m
  /-- First transposition is nontrivial. -/
  hpq : p ≠ q
  /-- Second transposition is nontrivial. -/
  huv : u ≠ v
  /-- First matching transition is `swap p q`. -/
  h₁ : a.evenPerm b = Equiv.swap p q
  /-- Second matching transition is `swap u v`. -/
  h₂ : b.evenPerm c = Equiv.swap u v
  /-- The two transpositions are distinct. -/
  hne : Equiv.swap p q ≠ Equiv.swap u v

/-- Every `MixedSaddleComposition` multiplies to the undotted degree-2 basis vector with
coefficient `1`, circle count `m - 2`, and prefix dominance over both factors. -/
theorem MixedSaddleComposition.product_and_grading {a b c : Matching m}
    (M : MixedSaddleComposition r a b c) :
    let d₁ := cornerDiagramEquiv (P := P) (k := k) r a b ∅
    let d₂ := cornerDiagramEquiv (P := P) (k := k) r b c ∅
    let d₃ := cornerDiagramEquiv (P := P) (k := k) r a c ∅
    cornerBasis r a b hT d₁ ≫ cornerBasis r b c hT d₂ = cornerBasis r a c hT d₃ ∧
      d₁.degree = 1 ∧ d₂.degree = 1 ∧ d₃.degree = 2 ∧
      a.circleCount c + 2 = m ∧
      (d₁.val.PrefixLE d₃.val ∧ d₂.val.PrefixLE d₃.val) := by
  obtain ⟨hcomp, hd₃, hc₃, hpre⟩ :=
    mixed_saddle_comp_summary hT r M.h₁ M.h₂ M.hpq M.huv M.hne
  exact ⟨hcomp,
    swap_undotted_degree (P := P) (k := k) r M.h₁ M.hpq,
    swap_undotted_degree (P := P) (k := k) r M.h₂ M.huv,
    hd₃, hc₃, hpre⟩

end CornerAlgebra

/-! ## Section 4: Projected Closure Product & Triangular Maximal-Label Filtration Package -/

section TriangularClosure

variable {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching (2 * m))

/-- `liftClosedHom` is injective since `readClosedHom` is its left inverse. -/
theorem liftClosedHom_injective (a b : Weight m) :
    Function.Injective (liftClosedHom hT r a b) :=
  Function.LeftInverse.injective (readClosedHom_liftClosedHom hT r a b)

/-- `readClosedHom` is surjective since `liftClosedHom` is its right inverse. -/
theorem readClosedHom_surjective (a b : Weight m) :
    Function.Surjective (readClosedHom hT r a b) :=
  Function.RightInverse.surjective (readClosedHom_liftClosedHom hT r a b)

/-- Reading the categorical identity of `closureObj r a` recovers the extended identity
diagram `Finsupp.single (identityDiagram a) 1`. -/
@[simp] theorem readClosedHom_id (a : Weight m) :
    readClosedHom hT r a a (𝟙 (closureObj r a)) = Finsupp.single (identityDiagram a) 1 := by
  rw [← liftClosedHom_identityDiagram hT r a, readClosedHom_liftClosedHom]

/-- Left additivity of `projectedClosureComp`. -/
theorem projectedClosureComp_add_left {a b c : Weight m}
    (x₁ x₂ : ExtendedHom k a b) (y : ExtendedHom k b c) :
    projectedClosureComp hT r (x₁ + x₂) y =
      projectedClosureComp hT r x₁ y + projectedClosureComp hT r x₂ y := by
  simp only [projectedClosureComp_def, map_add, Preadditive.add_comp]

/-- Right additivity of `projectedClosureComp`. -/
theorem projectedClosureComp_add_right {a b c : Weight m}
    (x : ExtendedHom k a b) (y₁ y₂ : ExtendedHom k b c) :
    projectedClosureComp hT r x (y₁ + y₂) =
      projectedClosureComp hT r x y₁ + projectedClosureComp hT r x y₂ := by
  simp only [projectedClosureComp_def, map_add, Preadditive.comp_add]

/-- Left scalar linearity of `projectedClosureComp`. -/
theorem projectedClosureComp_smul_left {a b c : Weight m} (s : k)
    (x : ExtendedHom k a b) (y : ExtendedHom k b c) :
    projectedClosureComp hT r (s • x) y = s • projectedClosureComp hT r x y := by
  simp only [projectedClosureComp_def, map_smul, Linear.smul_comp]

/-- Right scalar linearity of `projectedClosureComp`. -/
theorem projectedClosureComp_smul_right {a b c : Weight m} (s : k)
    (x : ExtendedHom k a b) (y : ExtendedHom k b c) :
    projectedClosureComp hT r x (s • y) = s • projectedClosureComp hT r x y := by
  simp only [projectedClosureComp_def, map_smul, Linear.comp_smul]

/-- Left zero absorption of `projectedClosureComp`. -/
@[simp] theorem projectedClosureComp_zero_left {a b c : Weight m} (y : ExtendedHom k b c) :
    projectedClosureComp hT r (0 : ExtendedHom k a b) y = 0 := by
  simp [projectedClosureComp_def]

/-- Right zero absorption of `projectedClosureComp`. -/
@[simp] theorem projectedClosureComp_zero_right {a b c : Weight m} (x : ExtendedHom k a b) :
    projectedClosureComp hT r x (0 : ExtendedHom k b c) = 0 := by
  simp [projectedClosureComp_def]

/-- The failure of `liftClosedHom` to preserve composition lies entirely in the kernel of
`readClosedHom` (the non-padded ideal). -/
theorem liftClosedHom_comp_sub_mem_ker {a b c : Weight m}
    (x : ExtendedHom k a b) (y : ExtendedHom k b c) :
    liftClosedHom hT r a c (projectedClosureComp hT r x y) -
        liftClosedHom hT r a b x ≫ liftClosedHom hT r b c y ∈
      LinearMap.ker (readClosedHom hT r a c) := by
  rw [LinearMap.mem_ker, map_sub, readClosedHom_liftClosedHom, ← projectedClosureComp_def,
    sub_self]

/-- **Commutativity of diagonal extended-block endomorphisms**: for every balanced weight `a`,
the projected closure product on `ExtendedHom k a a` is commutative. -/
theorem projectedClosureComp_end_comm {a : Weight m} (x y : ExtendedHom k a a) :
    projectedClosureComp hT r x y = projectedClosureComp hT r y x := by
  rw [projectedClosureComp_def, projectedClosureComp_def]
  exact congrArg (readClosedHom hT r a a) (cornerBasis_end_comm hT r a.closure _ _)

/-- **Positive-degree square-zero nilpotence on the extended diagonal**: every non-identity
diagonal basis diagram `d : ExtendedHomDiagram a a` squares to zero under
`projectedClosureComp`. -/
theorem projectedClosureComp_diag_single_sq_zero {a : Weight m}
    (d : ExtendedHomDiagram a a) (hne : d ≠ identityDiagram a) :
    projectedClosureComp hT r (Finsupp.single d 1) (Finsupp.single d 1) = 0 := by
  rw [projectedClosureComp_def, liftClosedHom_single]
  obtain ⟨S, hS⟩ :=
    (cornerDiagramEquiv (P := P) (k := k) r a.closure a.closure).surjective (closureIndex d)
  have hS_ne : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply hne
    apply eq_identityDiagram_of_degree_zero d
    have hdeg : d.degree = (cornerDiagramEquiv (P := P) (k := k) r a.closure a.closure S).degree :=
      by rw [hS, closureIndex_degree]
    rw [hdeg, hemp, cornerBasis_end_degree, Finset.card_empty, mul_zero]
  rw [← hS, cornerBasis_end_sq_zero hT r a.closure hS_ne, map_zero]

/-- **Rank monotonicity of `projectedClosureComp`**: every surviving basis diagram `z` in
`x ≫ y` has `Weight.rank` at least as large as both factor middle weights. -/
theorem projectedClosureComp_single_rank_le {a b c : Weight m}
    (x : ExtendedHomDiagram a b) (y : ExtendedHomDiagram b c) (z : ExtendedHomDiagram a c)
    (hne : projectedClosureComp hT r (Finsupp.single x 1) (Finsupp.single y 1) z ≠ 0) :
    Weight.rank x.val ≤ Weight.rank z.val ∧ Weight.rank y.val ≤ Weight.rank z.val := by
  obtain ⟨h₁, h₂⟩ := projectedClosureComp_single_prefixLE hT r x y z hne
  exact ⟨rank_le_of_prefixLE h₁, rank_le_of_prefixLE h₂⟩

/-! ### Rank-threshold and principal-upper two-sided ideal filtrations -/

/-- The set of balanced weights whose rank is at least `N`. -/
def rankUpperSet (m N : ℕ) : Set (Weight m) :=
  {w | N ≤ Weight.rank w}

/-- The principal upper set above a weight `μ` in prefix order. -/
def principalUpperSet (μ : Weight m) : Set (Weight m) :=
  {w | μ.PrefixLE w}

/-- The strict principal upper set strictly above `μ` in prefix order. -/
def strictUpperSet (μ : Weight m) : Set (Weight m) :=
  {w | μ.PrefixLE w ∧ μ ≠ w}

/-- Every rank-threshold set is an upper set for `Weight.PrefixLE`. -/
theorem rankUpperSet_isUpper (N : ℕ) :
    ∀ u v : Weight m, u ∈ rankUpperSet m N → u.PrefixLE v → v ∈ rankUpperSet m N :=
  fun _ _ hu hle => hu.trans (rank_le_of_prefixLE hle)

/-- Every principal upper set is upward-closed in `Weight.PrefixLE`. -/
theorem principalUpperSet_isUpper (μ : Weight m) :
    ∀ u v : Weight m, u ∈ principalUpperSet μ → u.PrefixLE v → v ∈ principalUpperSet μ :=
  fun _ _ hu hle => Weight.prefixLE_trans hu hle

/-- Every strict principal upper set is upward-closed in `Weight.PrefixLE`. -/
theorem strictUpperSet_isUpper (μ : Weight m) :
    ∀ u v : Weight m, u ∈ strictUpperSet μ → u.PrefixLE v → v ∈ strictUpperSet μ := by
  intro u v ⟨hμu, hne⟩ huv
  refine ⟨Weight.prefixLE_trans hμu huv, fun heq => hne ?_⟩
  exact prefixLE_antisymm hμu (heq ▸ huv)

/-- Exposed submodule of `ExtendedHom k a b` supported on diagrams with middle weight in `I`. -/
def weightSupportSub (k : Type) [Field k] (I : Set (Weight m)) (a b : Weight m) :
    Submodule k (ExtendedHom k a b) where
  carrier := {f | ∀ d : ExtendedHomDiagram a b, f d ≠ 0 → d.val ∈ I}
  add_mem' {f g} hf hg d hd := by
    by_cases h1 : f d = 0
    · exact hg d (by simpa [h1] using hd)
    · exact hf d h1
  zero_mem' _ hd := (hd rfl).elim
  smul_mem' _ _ hf d hd := hf d (right_ne_zero_of_mul hd)

@[simp] theorem mem_weightSupportSub {I : Set (Weight m)} {a b : Weight m}
    {f : ExtendedHom k a b} :
    f ∈ weightSupportSub k I a b ↔ ∀ d : ExtendedHomDiagram a b, f d ≠ 0 → d.val ∈ I :=
  Iff.rfl

/-- `weightSupportSub` is monotone in the weight subset `I`. -/
theorem weightSupportSub_mono {I J : Set (Weight m)} (hIJ : I ⊆ J) (a b : Weight m) :
    weightSupportSub k I a b ≤ weightSupportSub k J a b :=
  fun _ hf d hd => hIJ (hf d hd)

/-- At `I = Set.univ`, `weightSupportSub` is the entire Hom space `⊤`. -/
@[simp] theorem weightSupportSub_univ (a b : Weight m) :
    weightSupportSub k (Set.univ : Set (Weight m)) a b = ⊤ := by
  ext f
  simp

/-- At `I = ∅`, `weightSupportSub` is the zero submodule `⊥`. -/
@[simp] theorem weightSupportSub_empty (a b : Weight m) :
    weightSupportSub k (∅ : Set (Weight m)) a b = ⊥ := by
  ext f
  simp only [mem_weightSupportSub, Set.mem_empty_iff_false, imp_false, not_not, Submodule.mem_bot]
  exact ⟨fun h => Finsupp.ext h, fun h d => by rw [h]; rfl⟩

/-- The rank-threshold filtration `N ↦ weightSupportSub k (rankUpperSet m N) a b` is antitone. -/
theorem rankFiltration_antitone {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) (a b : Weight m) :
    weightSupportSub k (rankUpperSet m N₂) a b ≤ weightSupportSub k (rankUpperSet m N₁) a b :=
  weightSupportSub_mono (fun _ hw => h.trans hw) a b

/-- At threshold `0`, the rank filtration is the full Hom space `⊤`. -/
@[simp] theorem rankFiltration_zero (a b : Weight m) :
    weightSupportSub k (rankUpperSet m 0) a b = ⊤ := by
  have huniv : rankUpperSet m 0 = Set.univ := by
    ext w
    simp [rankUpperSet]
  rw [huniv, weightSupportSub_univ]

/-- Above threshold `m * (2 * m)`, the rank filtration vanishes (`⊥`). -/
theorem rankFiltration_eq_bot_of_gt {N : ℕ} (hN : m * (2 * m) < N) (a b : Weight m) :
    weightSupportSub k (rankUpperSet m N) a b = ⊥ := by
  have hemp : rankUpperSet m N = ∅ := by
    ext w
    simp only [rankUpperSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_le_of_lt (rank_le_bound w) hN
  rw [hemp, weightSupportSub_empty]

private theorem finsupp_sum_apply {ι α β : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → (α →₀ β)) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi]

private theorem exists_support_single_ne_zero {a b c : Weight m}
    (x : ExtendedHom k a b) (y : ExtendedHom k b c) (z : ExtendedHomDiagram a c)
    (hz : projectedClosureComp hT r x y z ≠ 0) :
    ∃ d₁ ∈ x.support, ∃ d₂ ∈ y.support,
      projectedClosureComp hT r (Finsupp.single d₁ 1) (Finsupp.single d₂ 1) z ≠ 0 := by
  rw [← Finsupp.sum_single x, ← Finsupp.sum_single y] at hz
  rw [projectedClosureComp_def] at hz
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

/-- Any prefix-upper set `I` makes `weightSupportSub k I` a two-sided ideal for
`projectedClosureComp`. -/
theorem weightSupportSub_two_sided_ideal {I : Set (Weight m)}
    (hupper : ∀ u v : Weight m, u ∈ I → u.PrefixLE v → v ∈ I) {a b c : Weight m} :
    (∀ x ∈ weightSupportSub k I a b, ∀ y : ExtendedHom k b c,
      projectedClosureComp hT r x y ∈ weightSupportSub k I a c) ∧
    (∀ x : ExtendedHom k a b, ∀ y ∈ weightSupportSub k I b c,
      projectedClosureComp hT r x y ∈ weightSupportSub k I a c) := by
  constructor
  · intro x hx y z hz
    obtain ⟨d₁, hd₁, d₂, _, hne⟩ := exists_support_single_ne_zero hT r x y z hz
    exact hupper d₁.val z.val (hx d₁ (Finsupp.mem_support_iff.1 hd₁))
      (projectedClosureComp_single_prefixLE hT r d₁ d₂ z hne).1
  · intro x y hy z hz
    obtain ⟨d₁, _, d₂, hd₂, hne⟩ := exists_support_single_ne_zero hT r x y z hz
    exact hupper d₂.val z.val (hy d₂ (Finsupp.mem_support_iff.1 hd₂))
      (projectedClosureComp_single_prefixLE hT r d₁ d₂ z hne).2

/-- The rank-threshold submodules `middleWeightSub k (rankUpperSet m N)` form a two-sided ideal
filtration for `projectedClosureComp`. -/
theorem middleWeightSub_rankUpper_two_sided_ideal (N : ℕ) {a b c : Weight m} :
    (∀ x ∈ middleWeightSub k (rankUpperSet m N) a b, ∀ y : ExtendedHom k b c,
      projectedClosureComp hT r x y ∈ middleWeightSub k (rankUpperSet m N) a c) ∧
    (∀ x : ExtendedHom k a b, ∀ y ∈ middleWeightSub k (rankUpperSet m N) b c,
      projectedClosureComp hT r x y ∈ middleWeightSub k (rankUpperSet m N) a c) :=
  ⟨fun _ hx y => projectedClosureComp_mem_upperIdeal_left hT r (rankUpperSet_isUpper N) hx y,
    fun x _ hy => projectedClosureComp_mem_upperIdeal_right hT r (rankUpperSet_isUpper N) x hy⟩

/-- Both `middleWeightSub k (principalUpperSet μ)` and `middleWeightSub k (strictUpperSet μ)`
are two-sided ideals for `projectedClosureComp`. -/
theorem middleWeightSub_principal_and_strict_ideals (μ : Weight m) {a b c : Weight m} :
    ((∀ x ∈ middleWeightSub k (principalUpperSet μ) a b, ∀ y : ExtendedHom k b c,
        projectedClosureComp hT r x y ∈ middleWeightSub k (principalUpperSet μ) a c) ∧
      (∀ x : ExtendedHom k a b, ∀ y ∈ middleWeightSub k (principalUpperSet μ) b c,
        projectedClosureComp hT r x y ∈ middleWeightSub k (principalUpperSet μ) a c)) ∧
    ((∀ x ∈ middleWeightSub k (strictUpperSet μ) a b, ∀ y : ExtendedHom k b c,
        projectedClosureComp hT r x y ∈ middleWeightSub k (strictUpperSet μ) a c) ∧
      (∀ x : ExtendedHom k a b, ∀ y ∈ middleWeightSub k (strictUpperSet μ) b c,
        projectedClosureComp hT r x y ∈ middleWeightSub k (strictUpperSet μ) a c)) :=
  ⟨⟨fun _ hx y =>
      projectedClosureComp_mem_upperIdeal_left hT r (principalUpperSet_isUpper μ) hx y,
    fun x _ hy =>
      projectedClosureComp_mem_upperIdeal_right hT r (principalUpperSet_isUpper μ) x hy⟩,
   ⟨fun _ hx y =>
      projectedClosureComp_mem_upperIdeal_left hT r (strictUpperSet_isUpper μ) hx y,
    fun x _ hy =>
      projectedClosureComp_mem_upperIdeal_right hT r (strictUpperSet_isUpper μ) x hy⟩⟩

/-! ### Surviving quotient descent and maximal-label deletion -/

/-- Exposed projection onto the surviving diagrams with middle weight in `remaining`. -/
def survivingRestrict (k : Type) [Field k] (remaining : Set (Weight m)) (a b : Weight m) :
    ExtendedHom k a b →ₗ[k] (SurvivingDiagram remaining a b →₀ k) :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective

@[simp] theorem survivingRestrict_apply {remaining : Set (Weight m)} {a b : Weight m}
    (f : ExtendedHom k a b) (d : SurvivingDiagram remaining a b) :
    survivingRestrict k remaining a b f d = f d.val := by
  simp [survivingRestrict]

/-- The kernel of `survivingRestrict k remaining a b` is precisely `weightSupportSub k
remainingᶜ a b`. -/
theorem ker_survivingRestrict_eq_weightSupportSub (remaining : Set (Weight m)) (a b : Weight m) :
    LinearMap.ker (survivingRestrict k remaining a b) = weightSupportSub k remainingᶜ a b := by
  ext f
  simp only [LinearMap.mem_ker, mem_weightSupportSub, Set.mem_compl_iff]
  constructor
  · intro hf d hd hmem
    have h0 : survivingRestrict k remaining a b f ⟨d, hmem⟩ = 0 := by rw [hf]; rfl
    rw [survivingRestrict_apply] at h0
    exact hd h0
  · intro hf
    ext d
    rw [survivingRestrict_apply, Finsupp.zero_apply]
    by_contra hne
    exact hf d.val hne d.property

/-- Complement of a lower set in `Weight.PrefixLE` is an upper set. -/
theorem compl_isUpper_of_lowerSet {remaining : Set (Weight m)}
    (hlower : ∀ u v : Weight m, v ∈ remaining → u.PrefixLE v → u ∈ remaining) :
    ∀ u v : Weight m, u ∈ remainingᶜ → u.PrefixLE v → v ∈ remainingᶜ :=
  fun u v hu huv hv => hu (hlower u v hv huv)

/-- When `remaining` is a lower set in `Weight.PrefixLE`, `projectedClosureComp` respects the
kernel of `survivingRestrict` on both sides and hence descends to the surviving quotient. -/
theorem survivingRestrict_comp_zero_of_lowerSet {remaining : Set (Weight m)}
    (hlower : ∀ u v : Weight m, v ∈ remaining → u.PrefixLE v → u ∈ remaining)
    {a b c : Weight m} :
    (∀ x : ExtendedHom k a b, ∀ y : ExtendedHom k b c,
      survivingRestrict k remaining a b x = 0 →
      survivingRestrict k remaining a c (projectedClosureComp hT r x y) = 0) ∧
    (∀ x : ExtendedHom k a b, ∀ y : ExtendedHom k b c,
      survivingRestrict k remaining b c y = 0 →
      survivingRestrict k remaining a c (projectedClosureComp hT r x y) = 0) := by
  have hup := compl_isUpper_of_lowerSet hlower
  have hideal := weightSupportSub_two_sided_ideal hT r (k := k) hup (a := a) (b := b) (c := c)
  constructor
  · intro x y hx
    have hx' : x ∈ weightSupportSub k remainingᶜ a b := by
      rw [← ker_survivingRestrict_eq_weightSupportSub]; exact hx
    have hxy := hideal.1 x hx' y
    rwa [← ker_survivingRestrict_eq_weightSupportSub] at hxy
  · intro x y hy
    have hy' : y ∈ weightSupportSub k remainingᶜ b c := by
      rw [← ker_survivingRestrict_eq_weightSupportSub]; exact hy
    have hxy := hideal.2 x y hy'
    rwa [← ker_survivingRestrict_eq_weightSupportSub] at hxy

/-- **Inductive preservation of lower sets under maximal-weight deletion**: deleting a
rank-maximal weight `μ` from a prefix-lower set `remaining` leaves a prefix-lower set
`remaining \ {μ}` (Brundan–Stroppel I, Corollary 4.5; X 4001–4007). -/
theorem erase_maximum_lowerSet {remaining : Set (Weight m)} {μ : Weight m}
    (hlower : ∀ u v : Weight m, v ∈ remaining → u.PrefixLE v → u ∈ remaining)
    (maximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank μ) :
    ∀ u v : Weight m, v ∈ remaining \ {μ} → u.PrefixLE v → u ∈ remaining \ {μ} := by
  intro u v ⟨hv_mem, hv_ne⟩ huv
  refine ⟨hlower u v hv_mem huv, ?_⟩
  intro hu_eq
  subst hu_eq
  have hlt := Weight.rank_lt_of_prefixLE_ne huv (Ne.symm hv_ne)
  exact hlt.not_ge (maximum v hv_mem)

/-- Symmetric counterpart of `middle_eq_maximum_of_right`: a surviving diagram leaving a
rank-maximal weight `μ` must have middle weight `μ`. -/
theorem middle_eq_maximum_of_left {remaining : Set (Weight m)} {μ b : Weight m}
    (maximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank μ)
    (d : SurvivingDiagram remaining μ b) : d.val.val = μ := by
  by_contra h
  exact (not_lt_of_ge (maximum _ d.property))
    (CupDiagram.rank_lt_of_oriented_ne μ d.val.val d.val.property.1 (Ne.symm h))

/-- Every surviving Hom space ending at a rank-maximal weight `μ` has at most one basis
diagram. -/
theorem survivingDiagram_maximum_right_subsingleton {remaining : Set (Weight m)} {a μ : Weight m}
    (maximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank μ) :
    Subsingleton (SurvivingDiagram remaining a μ) :=
  ⟨fun x y => Subtype.ext (Subtype.ext
    ((middle_eq_maximum_of_right maximum x).trans (middle_eq_maximum_of_right maximum y).symm))⟩

/-- Every surviving Hom space starting at a rank-maximal weight `μ` has at most one basis
diagram. -/
theorem survivingDiagram_maximum_left_subsingleton {remaining : Set (Weight m)} {μ b : Weight m}
    (maximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank μ) :
    Subsingleton (SurvivingDiagram remaining μ b) :=
  ⟨fun x y => Subtype.ext (Subtype.ext
    ((middle_eq_maximum_of_left maximum x).trans (middle_eq_maximum_of_left maximum y).symm))⟩

/-- At a rank-maximal surviving weight `μ`, the surviving endomorphism basis is a singleton
consisting solely of `identityDiagram μ`. -/
@[instance_reducible] def survivingDiagramMaximumSelfUnique {remaining : Set (Weight m)}
    {μ : Weight m} (hμ : μ ∈ remaining)
    (maximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank μ) :
    Unique (SurvivingDiagram remaining μ μ) where
  default := ⟨identityDiagram μ, by rw [identityDiagram_val]; exact hμ⟩
  uniq d := by
    apply Subtype.ext
    apply Subtype.ext
    rw [identityDiagram_val]
    exact middle_eq_maximum_of_right maximum d

/-- `maximumBasisEquiv` is strictly additive in combinatorial diagram degree. -/
theorem maximumBasisEquiv_degree_add {remaining : Set (Weight m)} {a b μ : Weight m}
    (hμ : μ ∈ remaining) (maximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank μ)
    (p : SurvivingDiagram remaining a μ × SurvivingDiagram remaining μ b) :
    (maximumBasisEquiv hμ maximum p).val.degree = p.1.val.degree + p.2.val.degree := by
  have hp1 : p.1.val.val = μ := middle_eq_maximum_of_right maximum p.1
  have hp2 : p.2.val.val = μ := middle_eq_maximum_of_left maximum p.2
  have hp3 : (maximumBasisEquiv hμ maximum p).val.val = μ :=
    (maximumBasisEquiv hμ maximum p).property
  change (cups a).degree (maximumBasisEquiv hμ maximum p).val.val +
      (cups b).degree (maximumBasisEquiv hμ maximum p).val.val =
    ((cups a).degree p.1.val.val + (cups μ).degree p.1.val.val) +
      ((cups μ).degree p.2.val.val + (cups b).degree p.2.val.val)
  rw [hp1, hp2, hp3, cups_degree_zero]
  omega

/-- Bundled maximal-weight deletion step certifying lower-set preservation, ideal factorization,
coefficient-one product, degree additivity, and the deletion-ideal linear equivalence
`maximumMulEquiv` (Brundan–Stroppel I, Theorem 4.4(iii), Corollary 4.5; X 4001–4007). -/
structure MaximalDeletionStep (hT : Transcendental k P.teeVal) (r : Matching (2 * m)) where
  /-- The currently surviving lower set of weights. -/
  remaining : Set (Weight m)
  /-- The rank-maximal weight to be deleted. -/
  maxWeight : Weight m
  /-- `remaining` is a prefix-order lower set. -/
  isLower : ∀ u v : Weight m, v ∈ remaining → u.PrefixLE v → u ∈ remaining
  /-- `maxWeight` belongs to `remaining`. -/
  memRemaining : maxWeight ∈ remaining
  /-- `maxWeight` maximizes `Weight.rank` over `remaining`. -/
  isMaximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank maxWeight

namespace MaximalDeletionStep

variable {hT r} (S : MaximalDeletionStep (m := m) (R := R) (k := k) (P := P) hT r)

/-- The next remaining set `remaining \ {maxWeight}` is again a prefix-order lower set. -/
theorem next_isLower :
    ∀ u v : Weight m, v ∈ S.remaining \ {S.maxWeight} → u.PrefixLE v →
      u ∈ S.remaining \ {S.maxWeight} :=
  erase_maximum_lowerSet S.isLower S.isMaximum

/-- The deleted-weight subspace `middleWeightSub k S.remainingᶜ` is a two-sided ideal. -/
theorem deleted_ideal {a b c : Weight m} :
    (∀ x ∈ middleWeightSub k S.remainingᶜ a b, ∀ y : ExtendedHom k b c,
      projectedClosureComp hT r x y ∈ middleWeightSub k S.remainingᶜ a c) ∧
    (∀ x : ExtendedHom k a b, ∀ y ∈ middleWeightSub k S.remainingᶜ b c,
      projectedClosureComp hT r x y ∈ middleWeightSub k S.remainingᶜ a c) :=
  ⟨fun _ hx y =>
      projectedClosureComp_mem_upperIdeal_left hT r (compl_isUpper_of_lowerSet S.isLower) hx y,
    fun x _ hy =>
      projectedClosureComp_mem_upperIdeal_right hT r (compl_isUpper_of_lowerSet S.isLower) x hy⟩

/-- The basis bijection `maximumBasisEquiv` for this deletion step. -/
def basisEquiv (a b : Weight m) :
    SurvivingDiagram S.remaining a S.maxWeight × SurvivingDiagram S.remaining S.maxWeight b ≃
      {d : ExtendedHomDiagram a b // d.val = S.maxWeight} :=
  maximumBasisEquiv S.memRemaining S.isMaximum

/-- The deletion-ideal `k`-linear isomorphism `K e_μ ⊗_k e_μ K ≃ₗ[k] K e_μ K` in the surviving
quotient. -/
def mulEquiv (a b : Weight m) :
    (SurvivingDiagram S.remaining a S.maxWeight →₀ k) ⊗[k]
        (SurvivingDiagram S.remaining S.maxWeight b →₀ k) ≃ₗ[k]
      ({d : ExtendedHomDiagram a b // d.val = S.maxWeight} →₀ k) :=
  maximumMulEquiv hT r S.memRemaining S.isMaximum

/-- On every pair of surviving basis diagrams incident to `S.maxWeight`, the surviving quotient
product produces `S.basisEquiv a b p` with coefficient `1` and additive degree. -/
theorem surviving_product_and_degree (a b : Weight m)
    (p : SurvivingDiagram S.remaining a S.maxWeight ×
      SurvivingDiagram S.remaining S.maxWeight b) :
    survivingProj k S.remaining a b
        (projectedClosureComp hT r (Finsupp.single p.1.val 1) (Finsupp.single p.2.val 1)) =
      Finsupp.single ⟨(S.basisEquiv a b p).val,
        (S.basisEquiv a b p).property.symm ▸ S.memRemaining⟩ 1 ∧
    (S.basisEquiv a b p).val.degree = p.1.val.degree + p.2.val.degree :=
  ⟨survivingProj_projectedClosureComp_maximumBasisEquiv hT r S.memRemaining S.isMaximum p,
    maximumBasisEquiv_degree_add S.memRemaining S.isMaximum p⟩

/-- Injectivity of `maximumMulMap` for this deletion step. -/
theorem mulMap_injective (a b : Weight m) :
    Function.Injective (maximumMulMap hT r S.remaining a b S.maxWeight) :=
  maximumMulMap_injective hT r S.memRemaining S.isMaximum

end MaximalDeletionStep

/-- Bundled projected closure algebra and triangular filtration package for the extended block
`K^m_m` (Brundan–Stroppel I, §§3–4; X 3984–4007). -/
structure TriangularClosurePackage (hT : Transcendental k P.teeVal) (r : Matching (2 * m)) where
  /-- The dg category `K^m_m` built from `projectedClosureComp`. -/
  dgCat : DGCat k
  /-- `readClosedHom` is left-inverse to `liftClosedHom`. -/
  read_lift : ∀ (a b : Weight m) (x : ExtendedHom k a b),
    readClosedHom hT r a b (liftClosedHom hT r a b x) = x
  /-- `readClosedHom` is multiplicative from `Arc₀` to `projectedClosureComp`. -/
  read_comp : ∀ {a b c : Weight m}
    (f : (closureObj r a : Arc₀ P k _) ⟶ closureObj r b)
    (g : (closureObj r b : Arc₀ P k _) ⟶ closureObj r c),
    readClosedHom hT r a c (f ≫ g) =
      projectedClosureComp hT r (readClosedHom hT r a b f) (readClosedHom hT r b c g)
  /-- Associativity of `projectedClosureComp`. -/
  assoc : ∀ {a b c d : Weight m}
    (x : ExtendedHom k a b) (y : ExtendedHom k b c) (z : ExtendedHom k c d),
    projectedClosureComp hT r (projectedClosureComp hT r x y) z =
      projectedClosureComp hT r x (projectedClosureComp hT r y z)
  /-- Left and right identity laws. -/
  id_left : ∀ {a b : Weight m} (y : ExtendedHom k a b),
    projectedClosureComp hT r (Finsupp.single (identityDiagram a) 1) y = y
  id_right : ∀ {a b : Weight m} (x : ExtendedHom k a b),
    projectedClosureComp hT r x (Finsupp.single (identityDiagram b) 1) = x
  /-- Commutativity on diagonal endomorphism algebras. -/
  diag_comm : ∀ {a : Weight m} (x y : ExtendedHom k a a),
    projectedClosureComp hT r x y = projectedClosureComp hT r y x
  /-- Square-zero nilpotence of non-identity diagonal basis diagrams. -/
  diag_sq_zero : ∀ {a : Weight m} (d : ExtendedHomDiagram a a), d ≠ identityDiagram a →
    projectedClosureComp hT r (Finsupp.single d 1) (Finsupp.single d 1) = 0
  /-- Bruhat/prefix triangularity on basis products. -/
  prefix_triangular : ∀ {a b c : Weight m}
    (x : ExtendedHomDiagram a b) (y : ExtendedHomDiagram b c) (z : ExtendedHomDiagram a c),
    projectedClosureComp hT r (Finsupp.single x 1) (Finsupp.single y 1) z ≠ 0 →
      x.val.PrefixLE z.val ∧ y.val.PrefixLE z.val
  /-- Exact degree additivity on basis products. -/
  degree_additive : ∀ {a b c : Weight m}
    (x : ExtendedHomDiagram a b) (y : ExtendedHomDiagram b c) (z : ExtendedHomDiagram a c),
    projectedClosureComp hT r (Finsupp.single x 1) (Finsupp.single y 1) z ≠ 0 →
      z.degree = x.degree + y.degree
  /-- Coefficient-one multiplication on matching middle weights. -/
  same_middle_one : ∀ {a μ b : Weight m}
    (x : ExtendedHomDiagram a μ) (y : ExtendedHomDiagram μ b) (z : ExtendedHomDiagram a b),
    x.val = μ → y.val = μ → z.val = μ →
      projectedClosureComp hT r (Finsupp.single x 1) (Finsupp.single y 1) z = 1

/-- Construct the canonical `TriangularClosurePackage` for `(hT, r)`. -/
def TriangularClosurePackage.canonical (hT : Transcendental k P.teeVal)
    (r : Matching (2 * m)) : TriangularClosurePackage hT r where
  dgCat := extendedBlockDGCat hT r
  read_lift := readClosedHom_liftClosedHom hT r
  read_comp := readClosedHom_comp hT r
  assoc := projectedClosureComp_assoc hT r
  id_left := projectedClosureComp_id_left hT r
  id_right := projectedClosureComp_id_right hT r
  diag_comm := projectedClosureComp_end_comm hT r
  diag_sq_zero := projectedClosureComp_diag_single_sq_zero hT r
  prefix_triangular := projectedClosureComp_single_prefixLE hT r
  degree_additive := projectedClosureComp_single_degree hT r
  same_middle_one := projectedClosureComp_same_middle_coeff_one hT r

end TriangularClosure

/-! ## Section 5: Master Unifying Assembly & Top-Level Bridge Theorems -/

section MasterAssembly

variable {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching (2 * m))

/-- **Master Brundan–Stroppel Closure & Corner Basis Assembly**: unifies all four packages
across the 14 pure-library Brundan–Stroppel modules:
1. Balanced weight padding & canonical cup closure (`ClosureEmbeddingPackage`),
2. All-cup circle orientation, kink grading & global degree equality (`CornerGradingPackage`),
3. Corner basis coordinates, diagonal Frobenius algebra & low-degree saddles
   (`CornerLowDegreePackage`),
4. Projected closure algebra, ideal filtration & maximal-label triangularity
   (`TriangularClosurePackage`). -/
structure BrundanStroppelClosureAssembly (hT : Transcendental k P.teeVal)
    (r : Matching (2 * m)) where
  /-- Package 1: functorial padded closure embedding of balanced weights. -/
  embedding : ClosureEmbeddingPackage m
  /-- Package 2: global circle-orientation and quantum-to-combinatorial grading on the closed
  all-cup corner. -/
  grading : ∀ a b : Weight m, CornerGradingPackage (P := P) (k := k) r a.closure b.closure
  /-- Package 3: corner basis coordinates, diagonal commutativity/nilpotence, and low-degree
  bounds on the closed all-cup corner. -/
  lowDegree : ∀ a b : Weight m, CornerLowDegreePackage hT r a.closure b.closure
  /-- Package 4: projected closure algebra, dg category, and triangular filtration. -/
  triangular : TriangularClosurePackage hT r

/-- The canonical master assembly for `(hT, r)`. -/
def BrundanStroppelClosureAssembly.canonical (hT : Transcendental k P.teeVal)
    (r : Matching (2 * m)) : BrundanStroppelClosureAssembly hT r where
  embedding := ClosureEmbeddingPackage.canonical m
  grading a b := CornerGradingPackage.canonical (P := P) (k := k) r a.closure b.closure
  lowDegree a b := CornerLowDegreePackage.canonical hT r a.closure b.closure
  triangular := TriangularClosurePackage.canonical hT r

/-- **Master Bridge Theorem 1 (Closure, Grading, Triangularity & Diagonal Structure)**:
for any extended-block basis diagrams `x : ExtendedHomDiagram a b`, `y : ExtendedHomDiagram b c`,
`z : ExtendedHomDiagram a c` with nonzero product coefficient in `projectedClosureComp`, all
four packages act compatibly:
1. `closureIndex` preserves both padded weights and combinatorial degrees, matching `Arc₀.degree`;
2. the product obeys prefix-order triangularity (`x.val ≤ z.val`, `y.val ≤ z.val`), rank
   monotonicity, and exact degree additivity `z.degree = x.degree + y.degree`;
3. `readClosedHom` is multiplicative from `Arc₀` onto the extended block and left-inverse to
   `liftClosedHom`;
4. every diagonal endomorphism algebra `ExtendedHom k a a` is commutative and every non-identity
   diagonal basis diagram squares to zero. -/
theorem master_closure_corner_hom_bridge {a b c : Weight m}
    (x : ExtendedHomDiagram a b) (y : ExtendedHomDiagram b c) (z : ExtendedHomDiagram a c)
    (hne : projectedClosureComp hT r (Finsupp.single x 1) (Finsupp.single y 1) z ≠ 0) :
    ((closureIndex x).val = x.val.pad ∧ (closureIndex x).degree = x.degree) ∧
    (∃ S, (cornerDiagramEquiv (P := P) (k := k) r a.closure b.closure S) = closureIndex x ∧
      (x.degree : ℤ) = Arc₀.degree (Matching.toArc P k r a.closure)
        (Matching.toArc P k r b.closure) S) ∧
    (x.val.PrefixLE z.val ∧ y.val.PrefixLE z.val ∧
      Weight.rank x.val ≤ Weight.rank z.val ∧ Weight.rank y.val ≤ Weight.rank z.val ∧
      z.degree = x.degree + y.degree) ∧
    (∀ f : ExtendedHom k a a, ∀ g : ExtendedHom k a a,
      projectedClosureComp hT r f g = projectedClosureComp hT r g f) ∧
    (∀ d : ExtendedHomDiagram a a, d ≠ identityDiagram a →
      projectedClosureComp hT r (Finsupp.single d 1) (Finsupp.single d 1) = 0) := by
  obtain ⟨S, hS⟩ :=
    (cornerDiagramEquiv (P := P) (k := k) r a.closure b.closure).surjective (closureIndex x)
  have hqdeg : (x.degree : ℤ) =
      Arc₀.degree (Matching.toArc P k r a.closure) (Matching.toArc P k r b.closure) S := by
    rw [← closureIndex_degree x, ← hS, cornerDiagramEquiv_degree]
  obtain ⟨hpx, hpy⟩ := projectedClosureComp_single_prefixLE hT r x y z hne
  obtain ⟨hrx, hry⟩ := projectedClosureComp_single_rank_le hT r x y z hne
  have hdeg := projectedClosureComp_single_degree hT r x y z hne
  exact ⟨⟨closureIndex_weight x, closureIndex_degree x⟩,
    ⟨S, hS, hqdeg⟩,
    ⟨hpx, hpy, hrx, hry, hdeg⟩,
    fun f g => projectedClosureComp_end_comm hT r f g,
    fun d hd => projectedClosureComp_diag_single_sq_zero hT r d hd⟩

/-- **Master Bridge Theorem 2 (Inductive Maximal-Weight Deletion & Quotient Factorization)**:
given any prefix-lower set `remaining : Set (Weight m)` and rank-maximal `μ ∈ remaining`,
deleting `μ` preserves the lower-set condition, the complementary subspace
`weightSupportSub k remainingᶜ` equals `ker (survivingRestrict k remaining)` and is a two-sided
ideal for `projectedClosureComp`, `maximumBasisEquiv` is degree-additive and multiplies with
coefficient `1` in the surviving quotient, and `maximumMulMap` is injective (inducing the
linear equivalence `maximumMulEquiv`). -/
theorem master_maximal_deletion_induction_step {remaining : Set (Weight m)} {a b μ : Weight m}
    (hlower : ∀ u v : Weight m, v ∈ remaining → u.PrefixLE v → u ∈ remaining)
    (hμ : μ ∈ remaining) (maximum : ∀ v ∈ remaining, Weight.rank v ≤ Weight.rank μ) :
    (∀ u v : Weight m, v ∈ remaining \ {μ} → u.PrefixLE v → u ∈ remaining \ {μ}) ∧
    (LinearMap.ker (survivingRestrict k remaining a b) = weightSupportSub k remainingᶜ a b) ∧
    (∀ p : SurvivingDiagram remaining a μ × SurvivingDiagram remaining μ b,
      survivingProj k remaining a b
          (projectedClosureComp hT r (Finsupp.single p.1.val 1) (Finsupp.single p.2.val 1)) =
        Finsupp.single ⟨(maximumBasisEquiv hμ maximum p).val,
          (maximumBasisEquiv hμ maximum p).property.symm ▸ hμ⟩ 1 ∧
      (maximumBasisEquiv hμ maximum p).val.degree = p.1.val.degree + p.2.val.degree) ∧
    Function.Injective (maximumMulMap hT r remaining a b μ) ∧
    Nonempty ((SurvivingDiagram remaining a μ →₀ k) ⊗[k]
        (SurvivingDiagram remaining μ b →₀ k) ≃ₗ[k]
      ({d : ExtendedHomDiagram a b // d.val = μ} →₀ k)) :=
  ⟨erase_maximum_lowerSet hlower maximum,
    ker_survivingRestrict_eq_weightSupportSub remaining a b,
    fun p =>
      ⟨survivingProj_projectedClosureComp_maximumBasisEquiv hT r hμ maximum p,
        maximumBasisEquiv_degree_add hμ maximum p⟩,
    maximumMulMap_injective hT r hμ maximum,
    ⟨maximumMulEquiv hT r hμ maximum⟩⟩

/-- **Master Bridge Theorem 3 (Low-Degree All-Cup Corner Classification & Mixed Saddles)**:
unifies the degree-0, degree-1, and mixed-saddle degree-2 structure on the all-cup corner
`Matching m` for any reference matching `r₀ : Matching m`:
1. `Arc₀.degree = 0` iff `a = b` and `S = ∅` (equivalently `c(a, b) = m` and `S = ∅`),
   corresponding to the categorical identity morphism `𝟙`;
2. `Arc₀.degree = 1` iff `c(a, b) + 1 = m` and `S = ∅`, and every degree-one Hom space has at
   most one diagram (and is empty on the diagonal);
3. every `MixedSaddleComposition r₀ a b c` multiplies two unique degree-1 transposition
   saddles to the undotted degree-2 basis vector with coefficient `1`, circle count `m - 2`,
   and prefix-order dominance over both factors. -/
theorem master_low_degree_corner_classification (r₀ : Matching m) {a b c : Matching m}
    (M : MixedSaddleComposition r₀ a b c) :
    (cornerBasis r₀ a a hT (cornerDiagramEquiv (P := P) (k := k) r₀ a a ∅) =
      𝟙 ((Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r₀ a))) ∧
    (∀ d : ExtendedHomDiagram (cupWeight a) (cupWeight a), d.degree ≠ 1) ∧
    (∀ d : ExtendedHomDiagram (cupWeight a) (cupWeight b), d.degree = 1 →
      d = cornerDiagramEquiv (P := P) (k := k) r₀ a b ∅) ∧
    (∀ d : ExtendedHomDiagram (cupWeight b) (cupWeight c), d.degree = 1 →
      d = cornerDiagramEquiv (P := P) (k := k) r₀ b c ∅) ∧
    (cornerBasis r₀ a b hT (cornerDiagramEquiv (P := P) (k := k) r₀ a b ∅) ≫
        cornerBasis r₀ b c hT (cornerDiagramEquiv (P := P) (k := k) r₀ b c ∅) =
      cornerBasis r₀ a c hT (cornerDiagramEquiv (P := P) (k := k) r₀ a c ∅) ∧
      (cornerDiagramEquiv (P := P) (k := k) r₀ a c ∅).degree = 2 ∧
      a.circleCount c + 2 = m ∧
      ((cornerDiagramEquiv (P := P) (k := k) r₀ a b ∅).val.PrefixLE
          (cornerDiagramEquiv (P := P) (k := k) r₀ a c ∅).val ∧
        (cornerDiagramEquiv (P := P) (k := k) r₀ b c ∅).val.PrefixLE
          (cornerDiagramEquiv (P := P) (k := k) r₀ a c ∅).val)) := by
  obtain ⟨hcomp, _, _, hd₃, hc₃, hpre⟩ := M.product_and_grading hT
  exact ⟨cornerBasis_end_id hT r₀ a,
    diagonal_degree_ne_one,
    fun d hd => swap_unique_degree_one (P := P) (k := k) r₀ M.h₁ M.hpq d hd,
    fun d hd => swap_unique_degree_one (P := P) (k := k) r₀ M.h₂ M.huv d hd,
    ⟨hcomp, hd₃, hc₃, hpre⟩⟩

end MasterAssembly

end ExoticS4.Gl2.BrundanStroppel.ClosureCornerBasisAssembly
