import ExoticS4.Lib.Gl2.BrundanStroppel.ClosureTriangular
import ExoticS4.Lib.Annular.ArcChains
import ExoticS4.Lib.Homological.Hochschild.Functoriality

/-!
# Faithful dg functor from the matching disk category into the extended block

For any arity `m`, reference matching `r : Matching m`, and closed reference matching
`r' : Matching (2 * m)`, we construct the faithful dg functor
`matchingDiskToExtendedBlock hT r r' :
  DGCat.DGFunctor (Annular.matchingDisk hT r) (extendedBlockDGCat hT r')`
sending `a ↦ cupWeight a` and using `cornerBasis r a b hT`.

Padding all-cup weights adds `m` fixed outer rainbow arcs independent of the matching, so every
outer pair orbit has genus `0` and carries no dots, while middle orbits have identical vertex
counts, circle counts, genus, and clockwise-circle labels. Thus `projectedClosureComp` on the
all-cup corner agrees verbatim with composition in `Arc₀`, and the induced map on positive cyclic
Hochschild chains admits a linear retraction and is therefore injective.
-/

noncomputable section

namespace ExoticS4.Gl2.BrundanStroppel

open CategoryTheory Equiv Hochschild

/-! ### Action of the padded closure on middle and outer feet -/

section ClosureMatching

variable {m : ℕ}

/-- On the middle `2m` feet, the closed matching of an all-cup weight reproduces the original
matching. -/
theorem cupWeight_closure_middleFoot (a : Matching m) (i : Fin (2 * m)) :
    (cupWeight a).closure.σ (Weight.middleFoot m i) = Weight.middleFoot m (a.σ i) := by
  have hne : (cups (cupWeight a)).mate i ≠ i := by
    rw [cups_cupWeight]
    exact a.noFix i
  have h := Weight.pad_mate_of_ne (cupWeight a) hne
  rw [cups_cupWeight] at h
  exact h

private theorem not_mem_range_middleFoot_of_lt {x : Fin (2 * (2 * m))} (hx : x.val < m) :
    x ∉ Set.range (Weight.middleFoot m) := by
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  rw [Weight.val_middleFoot] at hv
  omega

private theorem not_mem_range_middleFoot_of_ge {x : Fin (2 * (2 * m))} (hx : 3 * m ≤ x.val) :
    x ∉ Set.range (Weight.middleFoot m) := by
  rintro ⟨i, hi⟩
  have hv := congrArg Fin.val hi
  rw [Weight.val_middleFoot] at hv
  omega

private theorem closure_mem_range_middleFoot_iff (a : Matching m) (x : Fin (2 * (2 * m))) :
    (cupWeight a).closure.σ x ∈ Set.range (Weight.middleFoot m) ↔
      x ∈ Set.range (Weight.middleFoot m) := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨a.σ i, ?_⟩
    rw [← cupWeight_closure_middleFoot a i, hi, (cupWeight a).closure.invol]
  · rintro ⟨i, rfl⟩
    exact ⟨a.σ i, (cupWeight_closure_middleFoot a i).symm⟩

private theorem closure_outside_lt_val (a : Matching m) {x : Fin (2 * (2 * m))} (hx : x.val < m) :
    ((cupWeight a).closure.σ x).val = 4 * m - 1 - x.val := by
  classical
  set A := (cupWeight a).closure
  have hx_not_mid : x ∉ Set.range (Weight.middleFoot m) := not_mem_range_middleFoot_of_lt hx
  have hAx_not_mid : A.σ x ∉ Set.range (Weight.middleFoot m) := by
    rwa [closure_mem_range_middleFoot_iff]
  have hor : (CupDiagram.ofMatching A).Oriented (cupWeight a).pad := by
    rw [Weight.ofMatching_closure]
    exact cups_oriented _
  have hAx_not_pad : A.σ x ∉ (cupWeight a).pad.val :=
    (member_mate_iff A hor x).not.2 (not_not_intro (Weight.mem_pad_of_lt _ hx))
  have hAx_ge : 3 * m ≤ (A.σ x).val := by
    by_contra hlt
    have hge : m ≤ (A.σ x).val := Nat.le_of_not_gt fun h => hAx_not_pad (Weight.mem_pad_of_lt _ h)
    obtain ⟨i, hi⟩ := Weight.middleFoot_surj hge (Nat.lt_of_not_ge hlt)
    exact hAx_not_mid ⟨i, hi⟩
  let L := Finset.univ.filter fun z : Fin (2 * (2 * m)) => x < z ∧ z.val < m
  let R := Finset.univ.filter fun z : Fin (2 * (2 * m)) => 3 * m ≤ z.val ∧ z < A.σ x
  have hLR : L.card = R.card := by
    refine Finset.card_bij (fun z _ => A.σ z) ?_ ?_ ?_
    · intro z hz
      obtain ⟨hxz, hzm⟩ := (Finset.mem_filter.1 hz).2
      have hzAx : z < A.σ x := by rw [Fin.lt_def]; omega
      have hnc := A.noncrossing x z hxz hzAx
      have hAz_not_mid : A.σ z ∉ Set.range (Weight.middleFoot m) := by
        rw [closure_mem_range_middleFoot_iff]
        exact not_mem_range_middleFoot_of_lt hzm
      have hAz_not_pad : A.σ z ∉ (cupWeight a).pad.val :=
        (member_mate_iff A hor z).not.2 (not_not_intro (Weight.mem_pad_of_lt _ hzm))
      have hAz_ge : 3 * m ≤ (A.σ z).val := by
        by_contra hlt
        have hge : m ≤ (A.σ z).val :=
          Nat.le_of_not_gt fun h => hAz_not_pad (Weight.mem_pad_of_lt _ h)
        obtain ⟨i, hi⟩ := Weight.middleFoot_surj hge (Nat.lt_of_not_ge hlt)
        exact hAz_not_mid ⟨i, hi⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hAz_ge, hnc.2⟩
    · intro z₁ _ z₂ _ h
      exact A.σ.injective h
    · intro w hw
      obtain ⟨hwge, hwAx⟩ := (Finset.mem_filter.1 hw).2
      have hxw : x < w := by rw [Fin.lt_def]; omega
      have hnc := A.noncrossing x w hxw hwAx
      have hAw_not_mid : A.σ w ∉ Set.range (Weight.middleFoot m) := by
        rw [closure_mem_range_middleFoot_iff]
        exact not_mem_range_middleFoot_of_ge hwge
      have hw_not_pad : w ∉ (cupWeight a).pad.val := fun hp =>
        (not_lt_of_ge hwge) (Weight.lt_of_mem_pad hp)
      have hAw_pad : A.σ w ∈ (cupWeight a).pad.val := (member_mate_iff A hor w).2 hw_not_pad
      have hAw_lt : (A.σ w).val < m := by
        by_contra hge
        obtain ⟨i, hi⟩ := Weight.middleFoot_surj (Nat.le_of_not_gt hge)
          (Weight.lt_of_mem_pad hAw_pad)
        exact hAw_not_mid ⟨i, hi⟩
      exact ⟨A.σ w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hnc.1, hAw_lt⟩, A.invol w⟩
  have hLcard : L.card = m - 1 - x.val := by
    have hbij : L.card = (Finset.Ioo x.val m).card := by
      refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
      · intro z hz
        obtain ⟨hxz, hzm⟩ := (Finset.mem_filter.1 hz).2
        exact Finset.mem_Ioo.2 ⟨hxz, hzm⟩
      · intro z₁ _ z₂ _ h
        exact Fin.ext h
      · intro n hn
        obtain ⟨hxn, hnm⟩ := Finset.mem_Ioo.1 hn
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxn, hnm⟩, rfl⟩
    rw [hbij, Nat.card_Ioo]
    omega
  have hRcard : R.card = (A.σ x).val - 3 * m := by
    have hbij : R.card = (Finset.Ico (3 * m) (A.σ x).val).card := by
      refine Finset.card_bij (fun z _ => z.val) ?_ ?_ ?_
      · intro z hz
        obtain ⟨hzge, hzAx⟩ := (Finset.mem_filter.1 hz).2
        exact Finset.mem_Ico.2 ⟨hzge, hzAx⟩
      · intro z₁ _ z₂ _ h
        exact Fin.ext h
      · intro n hn
        obtain ⟨hge, hlt⟩ := Finset.mem_Ico.1 hn
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hge, hlt⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  omega

/-- Outside the middle `2m` feet, `(cupWeight a).closure` is the fixed rainbow matching
`x ↦ 4m - 1 - x`, independent of `a`. -/
theorem cupWeight_closure_outside (a b : Matching m) {x : Fin (2 * (2 * m))}
    (hx : x ∉ Set.range (Weight.middleFoot m)) :
    (cupWeight a).closure.σ x = (cupWeight b).closure.σ x := by
  by_cases hlt : x.val < m
  · exact Fin.ext ((closure_outside_lt_val a hlt).trans (closure_outside_lt_val b hlt).symm)
  · have hge : 3 * m ≤ x.val := by
      by_contra h
      obtain ⟨i, hi⟩ := Weight.middleFoot_surj (Nat.le_of_not_gt hlt) (Nat.lt_of_not_ge h)
      exact hx ⟨i, hi⟩
    let y : Fin (2 * (2 * m)) := ⟨4 * m - 1 - x.val, by omega⟩
    have hylt : y.val < m := by simp [y]; omega
    have ha : (cupWeight a).closure.σ y = x := Fin.ext <| by
      rw [closure_outside_lt_val a hylt]
      simp only [y]
      omega
    have hb : (cupWeight b).closure.σ y = x := Fin.ext <| by
      rw [closure_outside_lt_val b hylt]
      simp only [y]
      omega
    have ha' : (cupWeight a).closure.σ x = y := by rw [← ha, (cupWeight a).closure.invol]
    have hb' : (cupWeight b).closure.σ x = y := by rw [← hb, (cupWeight b).closure.invol]
    exact ha'.trans hb'.symm

private theorem closure_outside_min_lt (a : Matching m) {x : Fin (2 * (2 * m))}
    (hx : x ∉ Set.range (Weight.middleFoot m)) :
    x.val < m ∨ ((cupWeight a).closure.σ x).val < m := by
  by_cases hlt : x.val < m
  · exact Or.inl hlt
  · right
    have hge : 3 * m ≤ x.val := by
      by_contra h
      obtain ⟨i, hi⟩ := Weight.middleFoot_surj (Nat.le_of_not_gt hlt) (Nat.lt_of_not_ge h)
      exact hx ⟨i, hi⟩
    let y : Fin (2 * (2 * m)) := ⟨4 * m - 1 - x.val, by omega⟩
    have hylt : y.val < m := by simp [y]; omega
    have ha : (cupWeight a).closure.σ y = x := Fin.ext <| by
      rw [closure_outside_lt_val a hylt]
      simp only [y]
      omega
    have ha' : (cupWeight a).closure.σ x = y := by rw [← ha, (cupWeight a).closure.invol]
    rw [ha']
    exact hylt

end ClosureMatching

/-! ### Circle and triple-orbit embeddings along `middleFoot` -/

section OrbitComparison

variable {m : ℕ}

private theorem tripleOrbit_apply_left (a b c : Matching m) (i : Fin (2 * m)) :
    tripleOrbit a b c (a.σ i) = tripleOrbit a b c i := by
  unfold tripleOrbit
  by_cases hi : Even i.val
  · have hno : ¬ Even (a.σ i).val := by rw [a.even_apply_iff]; exact not_not_intro hi
    simp only [dite_eq_left hi, dite_eq_right hno, a.invol]
  · simp only [dite_eq_right hi, dite_eq_left ((a.even_apply_iff i).2 hi)]

private theorem tripleOrbit_apply_mid (a b c : Matching m) (i : Fin (2 * m)) :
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

private theorem tripleOrbit_apply_right (a b c : Matching m) (i : Fin (2 * m)) :
    tripleOrbit a b c (c.σ i) = tripleOrbit a b c i := by
  unfold tripleOrbit
  by_cases hi : Even i.val
  · have hno : ¬ Even (c.σ i).val := by rw [c.even_apply_iff]; exact not_not_intro hi
    simp only [dite_eq_left hi, dite_eq_right hno]
    have hstep : ((b.evenPerm c) * (a.evenPerm b)) ⟨a.σ (c.σ i), (a.even_apply_iff _).2 hno⟩ =
        ⟨i, hi⟩ :=
      Subtype.ext (by
        change c.σ (b.σ (b.σ (a.σ (a.σ (c.σ i))))) = i
        rw [a.invol, b.invol, c.invol])
    rw [← hstep]
    exact (pairOrbit_apply_of_mem _ _ (mul_mem_closure _ _) _).symm
  · have hyes : Even (c.σ i).val := (c.even_apply_iff i).2 hi
    simp only [dite_eq_right hi, dite_eq_left hyes]
    have hstep : ((b.evenPerm c) * (a.evenPerm b)) ⟨a.σ i, (a.even_apply_iff i).2 hi⟩ =
        ⟨c.σ i, hyes⟩ :=
      Subtype.ext (by
        change c.σ (b.σ (b.σ (a.σ (a.σ i)))) = c.σ i
        rw [a.invol, b.invol])
    rw [← hstep]
    exact pairOrbit_apply_of_mem _ _ (mul_mem_closure _ _) _

private theorem exists_mem_closure_of_tripleOrbit_eq (a b c : Matching m) {i j : Fin (2 * m)}
    (h : tripleOrbit a b c i = tripleOrbit a b c j) :
    ∃ g ∈ Subgroup.closure ({a.σ, b.σ, c.σ} : Set (Perm (Fin (2 * m)))), g j = i := by
  let S : Set (Perm (Fin (2 * m))) := {a.σ, b.σ, c.σ}
  have haS : a.σ ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have hbS : b.σ ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have hcS : c.σ ∈ Subgroup.closure S := Subgroup.subset_closure (by simp [S])
  have hlift : ∀ π ∈ Subgroup.closure {a.evenPerm b, b.evenPerm c},
      ∃ G ∈ Subgroup.closure S, ∀ x : Matching.Evens m, G x.val = (π x).val := by
    intro π hπ
    induction hπ using Subgroup.closure_induction with
    | mem π hmem =>
      rcases Set.mem_insert_iff.1 hmem with rfl | hmem
      · exact ⟨b.σ * a.σ, mul_mem hbS haS, fun _ => rfl⟩
      · obtain rfl := Set.mem_singleton_iff.1 hmem
        exact ⟨c.σ * b.σ, mul_mem hcS hbS, fun _ => rfl⟩
    | one => exact ⟨1, one_mem _, fun _ => rfl⟩
    | mul π₁ π₂ _ _ ih₁ ih₂ =>
      obtain ⟨G₁, hG₁, e₁⟩ := ih₁
      obtain ⟨G₂, hG₂, e₂⟩ := ih₂
      refine ⟨G₁ * G₂, mul_mem hG₁ hG₂, fun x => ?_⟩
      change G₁ (G₂ x.val) = (π₁ (π₂ x)).val
      rw [e₂ x, e₁ (π₂ x)]
    | inv π _ ih =>
      obtain ⟨G, hG, e⟩ := ih
      refine ⟨G⁻¹, inv_mem hG, fun x => ?_⟩
      have h1 : G (π⁻¹ x).val = x.val := by simpa using e (π⁻¹ x)
      exact Perm.inv_eq_iff_eq.2 h1.symm
  let toEven (u : Fin (2 * m)) : Matching.Evens m :=
    if hu : Even u.val then ⟨u, hu⟩ else ⟨a.σ u, (a.even_apply_iff u).2 hu⟩
  have htoEven_mem (u : Fin (2 * m)) :
      ∃ g ∈ Subgroup.closure S, g u = (toEven u).val := by
    by_cases hu : Even u.val
    · exact ⟨1, one_mem _, by simp [toEven, hu]⟩
    · exact ⟨a.σ, haS, by simp [toEven, hu]⟩
  have hpair : pairOrbit (a.evenPerm b) (b.evenPerm c) (toEven i) =
      pairOrbit (a.evenPerm b) (b.evenPerm c) (toEven j) := by
    have ht (u : Fin (2 * m)) :
        tripleOrbit a b c u = pairOrbit (a.evenPerm b) (b.evenPerm c) (toEven u) := by
      unfold tripleOrbit toEven
      split_ifs <;> rfl
    rwa [← ht i, ← ht j]
  obtain ⟨π, hπ, hπeq⟩ := (pairOrbit_eq_iff _ _).1 hpair
  obtain ⟨G, hG, hGeq⟩ := hlift π hπ
  obtain ⟨gᵢ, hgᵢ, egᵢ⟩ := htoEven_mem i
  obtain ⟨gⱼ, hgⱼ, egⱼ⟩ := htoEven_mem j
  refine ⟨gᵢ⁻¹ * (G * gⱼ), mul_mem (inv_mem hgᵢ) (mul_mem hG hgⱼ), ?_⟩
  change gᵢ⁻¹ (G (gⱼ j)) = i
  rw [egⱼ, hGeq, hπeq, ← egᵢ]
  simp

private theorem cast_quotient_mk {O : Type*} {ρ τ : Perm O} (h : ρ = τ) (x : O) :
    Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p)) h) (Quotient.mk _ x) =
      Quotient.mk _ x := by
  subst h
  rfl

private theorem tripleOrbit_eq_of_circle_ab (a b c : Matching m) (i : Fin (2 * m)) :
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

private theorem tripleOrbit_eq_of_circle_bc (a b c : Matching m) (i : Fin (2 * m)) :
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

private theorem tripleOrbit_eq_of_circle_ac (a b c : Matching m) (i : Fin (2 * m)) :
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

private theorem closure_group_preserves_middleFoot (a b c : Matching m)
    {G : Perm (Fin (2 * (2 * m)))}
    (hG : G ∈ Subgroup.closure
      ({(cupWeight a).closure.σ, (cupWeight b).closure.σ, (cupWeight c).closure.σ} :
        Set (Perm (Fin (2 * (2 * m)))))) :
    (∀ x, G x ∈ Set.range (Weight.middleFoot m) ↔ x ∈ Set.range (Weight.middleFoot m)) ∧
    (∀ i j, G (Weight.middleFoot m j) = Weight.middleFoot m i →
      tripleOrbit a b c i = tripleOrbit a b c j) := by
  induction hG using Subgroup.closure_induction with
  | mem G h =>
    rcases Set.mem_insert_iff.1 h with rfl | h
    · refine ⟨closure_mem_range_middleFoot_iff a, fun i j hij => ?_⟩
      rw [cupWeight_closure_middleFoot] at hij
      have h' := (Weight.middleFoot m).injective hij
      rw [← h', tripleOrbit_apply_left]
    · rcases Set.mem_insert_iff.1 h with rfl | h
      · refine ⟨closure_mem_range_middleFoot_iff b, fun i j hij => ?_⟩
        rw [cupWeight_closure_middleFoot] at hij
        have h' := (Weight.middleFoot m).injective hij
        rw [← h', tripleOrbit_apply_mid]
      · obtain rfl := Set.mem_singleton_iff.1 h
        refine ⟨closure_mem_range_middleFoot_iff c, fun i j hij => ?_⟩
        rw [cupWeight_closure_middleFoot] at hij
        have h' := (Weight.middleFoot m).injective hij
        rw [← h', tripleOrbit_apply_right]
  | one =>
    exact ⟨fun _ => Iff.rfl, fun _ _ h => congrArg _ ((Weight.middleFoot m).injective h.symm)⟩
  | mul G₁ G₂ _ _ ih₁ ih₂ =>
    refine ⟨fun x => (ih₁.1 (G₂ x)).trans (ih₂.1 x), fun i j hij => ?_⟩
    obtain ⟨k, hk⟩ := (ih₂.1 (Weight.middleFoot m j)).2 ⟨j, rfl⟩
    have h1 : G₁ (Weight.middleFoot m k) = Weight.middleFoot m i := by
      change G₁ (G₂ (Weight.middleFoot m j)) = Weight.middleFoot m i at hij
      rwa [← hk] at hij
    exact (ih₁.2 i k h1).trans (ih₂.2 k j hk.symm)
  | inv G _ ih =>
    refine ⟨fun x => ?_, fun i j hij => ?_⟩
    · simpa using (ih.1 (G⁻¹ x)).symm
    · have h1 : G (Weight.middleFoot m i) = Weight.middleFoot m j :=
        (Perm.inv_eq_iff_eq.1 hij).symm
      exact (ih.2 j i h1).symm

private theorem circle_middleFoot_iff (a b : Matching m) (i j : Fin (2 * m)) :
    circle (cupWeight a).closure (cupWeight b).closure (Weight.middleFoot m i) =
      circle (cupWeight a).closure (cupWeight b).closure (Weight.middleFoot m j) ↔
      circle a b i = circle a b j := by
  set A := (cupWeight a).closure
  set B := (cupWeight b).closure
  constructor
  · intro h
    obtain ⟨G, hG, hGeq⟩ := (pairOrbit_eq_iff A.σ B.σ).1 h
    have hstep : ∀ G ∈ Subgroup.closure ({A.σ, B.σ} : Set (Perm (Fin (2 * (2 * m))))),
        (∀ x, G x ∈ Set.range (Weight.middleFoot m) ↔ x ∈ Set.range (Weight.middleFoot m)) ∧
        (∀ u v, G (Weight.middleFoot m v) = Weight.middleFoot m u →
          circle a b u = circle a b v) := by
      intro G hG
      induction hG using Subgroup.closure_induction with
      | mem G hmem =>
        rcases Set.mem_insert_iff.1 hmem with rfl | hmem
        · refine ⟨closure_mem_range_middleFoot_iff a, fun u v huv => ?_⟩
          rw [cupWeight_closure_middleFoot] at huv
          rw [← (Weight.middleFoot m).injective huv, circle_left]
        · obtain rfl := Set.mem_singleton_iff.1 hmem
          refine ⟨closure_mem_range_middleFoot_iff b, fun u v huv => ?_⟩
          rw [cupWeight_closure_middleFoot] at huv
          rw [← (Weight.middleFoot m).injective huv, circle_right]
      | one =>
        exact ⟨fun _ => Iff.rfl, fun _ _ h => congrArg _ ((Weight.middleFoot m).injective h.symm)⟩
      | mul G₁ G₂ _ _ ih₁ ih₂ =>
        refine ⟨fun x => (ih₁.1 (G₂ x)).trans (ih₂.1 x), fun u v huv => ?_⟩
        obtain ⟨k, hk⟩ := (ih₂.1 (Weight.middleFoot m v)).2 ⟨v, rfl⟩
        have h1 : G₁ (Weight.middleFoot m k) = Weight.middleFoot m u := by
          change G₁ (G₂ (Weight.middleFoot m v)) = Weight.middleFoot m u at huv
          rwa [← hk] at huv
        exact (ih₁.2 u k h1).trans (ih₂.2 k v hk.symm)
      | inv G _ ih =>
        refine ⟨fun x => by simpa using (ih.1 (G⁻¹ x)).symm, fun u v huv => ?_⟩
        exact (ih.2 v u (Perm.inv_eq_iff_eq.1 huv).symm).symm
    exact (hstep G hG).2 i j hGeq
  · intro h
    obtain ⟨g, hg, rfl⟩ := (pairOrbit_eq_iff a.σ b.σ).1 h
    have key : ∀ g ∈ Subgroup.closure ({a.σ, b.σ} : Set (Perm (Fin (2 * m)))),
        ∀ u, circle A B (Weight.middleFoot m (g u)) = circle A B (Weight.middleFoot m u) := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem g hmem =>
        intro u
        rcases Set.mem_insert_iff.1 hmem with rfl | hmem
        · rw [← cupWeight_closure_middleFoot a u, circle_left]
        · obtain rfl := Set.mem_singleton_iff.1 hmem
          rw [← cupWeight_closure_middleFoot b u, circle_right]
      | one => intro _; rfl
      | mul g₁ g₂ _ _ ih₁ ih₂ => intro u; exact (ih₁ (g₂ u)).trans (ih₂ u)
      | inv g _ ih => intro u; simpa using (ih (g⁻¹ u)).symm
    exact key g hg j

private theorem circle_middleFoot_ne_outside (a b : Matching m) (i : Fin (2 * m))
    {x : Fin (2 * (2 * m))} (hx : x ∉ Set.range (Weight.middleFoot m)) :
    circle (cupWeight a).closure (cupWeight b).closure (Weight.middleFoot m i) ≠
      circle (cupWeight a).closure (cupWeight b).closure x := by
  intro h
  obtain ⟨G, hG, hGeq⟩ := (pairOrbit_eq_iff _ _).1 h
  have hsub : G ∈ Subgroup.closure ({(cupWeight a).closure.σ, (cupWeight b).closure.σ,
      (cupWeight b).closure.σ} : Set (Perm (Fin (2 * (2 * m))))) := by
    refine Subgroup.closure_mono ?_ hG
    intro g hg
    rcases Set.mem_insert_iff.1 hg with rfl | hg
    · simp
    · obtain rfl := Set.mem_singleton_iff.1 hg; simp
  have hpres := (closure_group_preserves_middleFoot a b b hsub).1 x
  rw [hGeq] at hpres
  exact hx (hpres.1 ⟨i, rfl⟩)

private theorem leftmost_circle_middleFoot (a b : Matching m) (i : Fin (2 * m)) :
    leftmost (cupWeight a).closure (cupWeight b).closure
      (circle (cupWeight a).closure (cupWeight b).closure (Weight.middleFoot m i)) =
      Weight.middleFoot m (leftmost a b (circle a b i)) := by
  set A := (cupWeight a).closure
  set B := (cupWeight b).closure
  apply le_antisymm
  · have hc : circle A B (Weight.middleFoot m (leftmost a b (circle a b i))) =
        circle A B (Weight.middleFoot m i) :=
      (circle_middleFoot_iff a b _ i).2 (circle_leftmost a b _)
    rw [← hc]
    exact leftmost_le A B _
  · let l := leftmost A B (circle A B (Weight.middleFoot m i))
    have hl_mid : l ∈ Set.range (Weight.middleFoot m) := by
      by_contra hnot
      exact circle_middleFoot_ne_outside a b i hnot (circle_leftmost A B _).symm
    obtain ⟨j, hj⟩ := hl_mid
    have hcij : circle a b j = circle a b i :=
      (circle_middleFoot_iff a b j i).1 (hj.symm ▸ circle_leftmost A B _)
    have hle : leftmost a b (circle a b i) ≤ j := by
      rw [← hcij]
      exact leftmost_le a b j
    change Weight.middleFoot m (leftmost a b (circle a b i)) ≤ l
    rw [← hj]
    exact Nat.add_le_add_left hle m

private theorem mem_clockwiseCircles_closeDiagram_middleFoot (a b : Matching m)
    (d : HomDiagram (.ofMatching a) (.ofMatching b)) (i : Fin (2 * m)) :
    circle (cupWeight a).closure (cupWeight b).closure (Weight.middleFoot m i) ∈
      clockwiseCircles (closeDiagram (matchingDiagramEquiv a b d)) ↔
      circle a b i ∈ clockwiseCircles d := by
  rw [mem_clockwiseCircles, mem_clockwiseCircles, leftmost_circle_middleFoot, closeDiagram_weight,
    matchingDiagramEquiv_weight, Weight.middleFoot_mem_pad]

private theorem not_mem_clockwiseCircles_closeDiagram_outside (a b : Matching m)
    (d : HomDiagram (.ofMatching a) (.ofMatching b)) {x : Fin (2 * (2 * m))}
    (hx : x ∉ Set.range (Weight.middleFoot m)) :
    circle (cupWeight a).closure (cupWeight b).closure x ∉
      clockwiseCircles (closeDiagram (matchingDiagramEquiv a b d)) := by
  rw [mem_clockwiseCircles, closeDiagram_weight, matchingDiagramEquiv_weight, not_not]
  rcases closure_outside_min_lt a hx with hlt | hlt
  · exact Weight.mem_pad_of_lt _ (lt_of_le_of_lt (leftmost_le _ _ x) hlt)
  · have hl := leftmost_le (cupWeight a).closure (cupWeight b).closure ((cupWeight a).closure.σ x)
    rw [circle_left] at hl
    exact Weight.mem_pad_of_lt _ (lt_of_le_of_lt hl hlt)

private theorem tripleOrbit_middleFoot_iff (a b c : Matching m) (i j : Fin (2 * m)) :
    tripleOrbit (cupWeight a).closure (cupWeight b).closure (cupWeight c).closure
        (Weight.middleFoot m i) =
      tripleOrbit (cupWeight a).closure (cupWeight b).closure (cupWeight c).closure
        (Weight.middleFoot m j) ↔
      tripleOrbit a b c i = tripleOrbit a b c j := by
  set A := (cupWeight a).closure
  set B := (cupWeight b).closure
  set C := (cupWeight c).closure
  constructor
  · intro h
    obtain ⟨G, hG, hGeq⟩ := exists_mem_closure_of_tripleOrbit_eq A B C h
    exact (closure_group_preserves_middleFoot a b c hG).2 i j hGeq
  · intro h
    obtain ⟨g, hg, rfl⟩ := exists_mem_closure_of_tripleOrbit_eq a b c h
    have key : ∀ g ∈ Subgroup.closure ({a.σ, b.σ, c.σ} : Set (Perm (Fin (2 * m)))),
        ∀ u, tripleOrbit A B C (Weight.middleFoot m (g u)) =
          tripleOrbit A B C (Weight.middleFoot m u) := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem g hmem =>
        intro u
        rcases Set.mem_insert_iff.1 hmem with rfl | hmem
        · rw [← cupWeight_closure_middleFoot a u, tripleOrbit_apply_left]
        · rcases Set.mem_insert_iff.1 hmem with rfl | hmem
          · rw [← cupWeight_closure_middleFoot b u, tripleOrbit_apply_mid]
          · obtain rfl := Set.mem_singleton_iff.1 hmem
            rw [← cupWeight_closure_middleFoot c u, tripleOrbit_apply_right]
      | one => intro _; rfl
      | mul g₁ g₂ _ _ ih₁ ih₂ => intro u; exact (ih₁ (g₂ u)).trans (ih₂ u)
      | inv g _ ih => intro u; simpa using (ih (g⁻¹ u)).symm
    exact key g hg j

private theorem tripleOrbit_middleFoot_ne_outside (a b c : Matching m) (i : Fin (2 * m))
    {x : Fin (2 * (2 * m))} (hx : x ∉ Set.range (Weight.middleFoot m)) :
    tripleOrbit (cupWeight a).closure (cupWeight b).closure (cupWeight c).closure
        (Weight.middleFoot m i) ≠
      tripleOrbit (cupWeight a).closure (cupWeight b).closure (cupWeight c).closure x := by
  intro h
  obtain ⟨G, hG, hGeq⟩ := exists_mem_closure_of_tripleOrbit_eq _ _ _ h
  have hpres := (closure_group_preserves_middleFoot a b c hG).1 x
  rw [hGeq] at hpres
  exact hx (hpres.1 ⟨i, rfl⟩)

/-- Embed the circles of `(a, b)` into the circles of the padded closures along `middleFoot`. -/
private def embedCircle (a b : Matching m) :
    Circle a b ↪ Circle (cupWeight a).closure (cupWeight b).closure where
  toFun := Quotient.lift (fun i => circle (cupWeight a).closure (cupWeight b).closure
      (Weight.middleFoot m i)) fun i j h =>
    (circle_middleFoot_iff a b i j).2 (Quotient.sound h)
  inj' := by
    intro c₁ c₂ h
    induction c₁ using Quotient.inductionOn with | _ i
    induction c₂ using Quotient.inductionOn with | _ j
    exact (circle_middleFoot_iff a b i j).1 h

private theorem embedCircle_circle (a b : Matching m) (i : Fin (2 * m)) :
    embedCircle a b (circle a b i) =
      circle (cupWeight a).closure (cupWeight b).closure (Weight.middleFoot m i) := by
  rw [circle_eq_pairOrbit]
  rfl

/-- Embed the triple orbits of `(a, b, c)` into those of their padded closures. -/
private def embedOrbit (a b c : Matching m) :
    PairOrbit (a.evenPerm b) (b.evenPerm c) ↪
      PairOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
        ((cupWeight b).closure.evenPerm (cupWeight c).closure) where
  toFun := Quotient.lift
    (fun x : Matching.Evens m =>
      tripleOrbit (cupWeight a).closure (cupWeight b).closure (cupWeight c).closure
        (Weight.middleFoot m x.val))
    fun x y h => by
      have htr : tripleOrbit a b c x.val = tripleOrbit a b c y.val := by
        simp only [tripleOrbit, dite_eq_left x.property, dite_eq_left y.property]
        exact Quotient.sound h
      exact (tripleOrbit_middleFoot_iff a b c x.val y.val).2 htr
  inj' := by
    intro K₁ K₂ h
    induction K₁ using Quotient.inductionOn with | _ x
    induction K₂ using Quotient.inductionOn with | _ y
    have htr := (tripleOrbit_middleFoot_iff a b c x.val y.val).1 h
    simp only [tripleOrbit, dite_eq_left x.property, dite_eq_left y.property] at htr
    exact htr

private theorem embedOrbit_tripleOrbit (a b c : Matching m) (i : Fin (2 * m)) :
    embedOrbit a b c (tripleOrbit a b c i) =
      tripleOrbit (cupWeight a).closure (cupWeight b).closure (cupWeight c).closure
        (Weight.middleFoot m i) := by
  by_cases hi : Even i.val
  · simp only [tripleOrbit, dite_eq_left hi]
    rfl
  · have hev : Even (a.σ i).val := (a.even_apply_iff i).2 hi
    have htri : tripleOrbit a b c i =
        pairOrbit (a.evenPerm b) (b.evenPerm c) ⟨a.σ i, hev⟩ := by
      unfold tripleOrbit
      exact dite_eq_right hi
    rw [htri]
    change tripleOrbit (cupWeight a).closure (cupWeight b).closure (cupWeight c).closure
        (Weight.middleFoot m (a.σ i)) = _
    rw [← cupWeight_closure_middleFoot a i, tripleOrbit_apply_left]

private theorem two_mul_card_even_orbit (a b c : Matching m)
    (K : PairOrbit (a.evenPerm b) (b.evenPerm c)) :
    2 * Nat.card {p : Matching.Evens m // pairOrbit (a.evenPerm b) (b.evenPerm c) p = K} =
      Nat.card {i : Fin (2 * m) // tripleOrbit a b c i = K} := by
  let e : {p : Matching.Evens m // pairOrbit (a.evenPerm b) (b.evenPerm c) p = K} ⊕
      {p : Matching.Evens m // pairOrbit (a.evenPerm b) (b.evenPerm c) p = K} ≃
      {i : Fin (2 * m) // tripleOrbit a b c i = K} :=
    { toFun := Sum.elim
        (fun p => ⟨p.val.val, by
          rw [tripleOrbit, dite_eq_left p.val.property]; exact p.property⟩)
        (fun p => ⟨a.σ p.val.val, by
          rw [tripleOrbit_apply_left, tripleOrbit, dite_eq_left p.val.property]; exact p.property⟩)
      invFun := fun i =>
        if hi : Even i.val.val then
          Sum.inl ⟨⟨i.val, hi⟩, by
            have := i.property; rw [tripleOrbit, dite_eq_left hi] at this; exact this⟩
        else
          Sum.inr ⟨⟨a.σ i.val, (a.even_apply_iff i.val).2 hi⟩, by
            have := i.property; rw [tripleOrbit, dite_eq_right hi] at this; exact this⟩
      left_inv := fun s => by
        rcases s with p | p
        · simp [p.val.property]
        · have hodd : ¬ Even (a.σ p.val.val).val := by
            rw [a.even_apply_iff]; exact not_not_intro p.val.property
          simp [hodd, a.invol]
      right_inv := fun i => by
        by_cases hi : Even i.val.val
        · simp [hi]
        · simp [hi, a.invol] }
  rw [← Nat.card_congr e, Nat.card_sum, two_mul]

private theorem card_even_orbit_embedOrbit (a b c : Matching m)
    (K : PairOrbit (a.evenPerm b) (b.evenPerm c)) :
    Nat.card {p : Matching.Evens (2 * m) //
        pairOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) p = embedOrbit a b c K} =
      Nat.card {p : Matching.Evens m // pairOrbit (a.evenPerm b) (b.evenPerm c) p = K} := by
  set A := (cupWeight a).closure
  set B := (cupWeight b).closure
  set C := (cupWeight c).closure
  have heq : Nat.card {i : Fin (2 * m) // tripleOrbit a b c i = K} =
      Nat.card {v : Fin (2 * (2 * m)) // tripleOrbit A B C v = embedOrbit a b c K} := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun i => ⟨Weight.middleFoot m i.val, by
        rw [← embedOrbit_tripleOrbit, i.property]⟩) ⟨?_, ?_⟩)
    · intro i₁ i₂ h
      exact Subtype.ext ((Weight.middleFoot m).injective (congrArg Subtype.val h))
    · rintro ⟨v, hv⟩
      have hvmid : v ∈ Set.range (Weight.middleFoot m) := by
        by_contra hnot
        obtain ⟨x, hx⟩ := Quotient.exists_rep K
        have htr : tripleOrbit a b c x.val = K := by
          rw [tripleOrbit, dite_eq_left x.property]; exact hx
        have hne := tripleOrbit_middleFoot_ne_outside a b c x.val hnot
        rw [← embedOrbit_tripleOrbit, htr] at hne
        exact hne hv.symm
      obtain ⟨i, rfl⟩ := hvmid
      refine ⟨⟨i, (embedOrbit a b c).injective ?_⟩, rfl⟩
      rw [embedOrbit_tripleOrbit]
      exact hv
  have h1 := two_mul_card_even_orbit a b c K
  have h2 := two_mul_card_even_orbit A B C (embedOrbit a b c K)
  dsimp only [A, B, C] at heq h2
  omega

private def embedCircleBijectsFiberAB (a b c : Matching m)
    (K : PairOrbit (a.evenPerm b) (b.evenPerm c)) :
    {C : Circle a b //
        cycleOrbit (a.evenPerm b) (b.evenPerm c) (left_mem_closure _ _)
          ((Matching.cyclesEvenPermEquiv a b).symm C) = K} ≃
      {C : Circle (cupWeight a).closure (cupWeight b).closure //
        cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) (left_mem_closure _ _)
          ((Matching.cyclesEvenPermEquiv (cupWeight a).closure (cupWeight b).closure).symm C) =
          embedOrbit a b c K} := by
  set A := (cupWeight a).closure
  set B := (cupWeight b).closure
  set C := (cupWeight c).closure
  refine Equiv.ofBijective (fun c0 => ⟨embedCircle a b c0.val, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := Quotient.exists_rep c0.val
    have hci : circle a b i = c0.val := by rw [circle_eq_pairOrbit]; exact hi
    rw [← hci, embedCircle_circle, ← tripleOrbit_eq_of_circle_ab, ← embedOrbit_tripleOrbit,
      tripleOrbit_eq_of_circle_ab, hci, c0.property]
  · intro c₁ c₂ h
    exact Subtype.ext ((embedCircle a b).injective (congrArg Subtype.val h))
  · rintro ⟨c', hc'⟩
    obtain ⟨v, hv⟩ := Quotient.exists_rep c'
    have hcv : circle A B v = c' := by rw [circle_eq_pairOrbit]; exact hv
    have htrv : tripleOrbit A B C v = embedOrbit a b c K := by
      rw [tripleOrbit_eq_of_circle_ab, hcv, hc']
    have hvmid : v ∈ Set.range (Weight.middleFoot m) := by
      by_contra hnot
      obtain ⟨x, hx⟩ := Quotient.exists_rep K
      have htrx : tripleOrbit a b c x.val = K := by
        rw [tripleOrbit, dite_eq_left x.property]; exact hx
      have hne := tripleOrbit_middleFoot_ne_outside a b c x.val hnot
      rw [← embedOrbit_tripleOrbit, htrx] at hne
      exact hne htrv.symm
    obtain ⟨i, rfl⟩ := hvmid
    refine ⟨⟨circle a b i, ?_⟩, Subtype.ext (by dsimp only; rw [embedCircle_circle]; exact hcv)⟩
    rw [← tripleOrbit_eq_of_circle_ab]
    exact (embedOrbit a b c).injective (by rw [embedOrbit_tripleOrbit]; exact htrv)

private def embedCircleBijectsFiberBC (a b c : Matching m)
    (K : PairOrbit (a.evenPerm b) (b.evenPerm c)) :
    {C : Circle b c //
        cycleOrbit (a.evenPerm b) (b.evenPerm c) (right_mem_closure _ _)
          ((Matching.cyclesEvenPermEquiv b c).symm C) = K} ≃
      {C : Circle (cupWeight b).closure (cupWeight c).closure //
        cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) (right_mem_closure _ _)
          ((Matching.cyclesEvenPermEquiv (cupWeight b).closure (cupWeight c).closure).symm C) =
          embedOrbit a b c K} := by
  set A := (cupWeight a).closure
  set B := (cupWeight b).closure
  set C := (cupWeight c).closure
  refine Equiv.ofBijective (fun c0 => ⟨embedCircle b c c0.val, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := Quotient.exists_rep c0.val
    have hci : circle b c i = c0.val := by rw [circle_eq_pairOrbit]; exact hi
    rw [← hci, embedCircle_circle, ← tripleOrbit_eq_of_circle_bc, ← embedOrbit_tripleOrbit,
      tripleOrbit_eq_of_circle_bc, hci, c0.property]
  · intro c₁ c₂ h
    exact Subtype.ext ((embedCircle b c).injective (congrArg Subtype.val h))
  · rintro ⟨c', hc'⟩
    obtain ⟨v, hv⟩ := Quotient.exists_rep c'
    have hcv : circle B C v = c' := by rw [circle_eq_pairOrbit]; exact hv
    have htrv : tripleOrbit A B C v = embedOrbit a b c K := by
      rw [tripleOrbit_eq_of_circle_bc, hcv, hc']
    have hvmid : v ∈ Set.range (Weight.middleFoot m) := by
      by_contra hnot
      obtain ⟨x, hx⟩ := Quotient.exists_rep K
      have htrx : tripleOrbit a b c x.val = K := by
        rw [tripleOrbit, dite_eq_left x.property]; exact hx
      have hne := tripleOrbit_middleFoot_ne_outside a b c x.val hnot
      rw [← embedOrbit_tripleOrbit, htrx] at hne
      exact hne htrv.symm
    obtain ⟨i, rfl⟩ := hvmid
    refine ⟨⟨circle b c i, ?_⟩, Subtype.ext (by dsimp only; rw [embedCircle_circle]; exact hcv)⟩
    rw [← tripleOrbit_eq_of_circle_bc]
    exact (embedOrbit a b c).injective (by rw [embedOrbit_tripleOrbit]; exact htrv)

private def embedCircleBijectsFiberAC (a b c : Matching m)
    (K : PairOrbit (a.evenPerm b) (b.evenPerm c)) :
    {C : Circle a c //
        cycleOrbit (a.evenPerm b) (b.evenPerm c) (mul_mem_closure _ _)
          (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
            (Matching.evenPerm_mul a b c).symm)
            ((Matching.cyclesEvenPermEquiv a c).symm C)) = K} ≃
      {C : Circle (cupWeight a).closure (cupWeight c).closure //
        cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) (mul_mem_closure _ _)
          (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
            (Matching.evenPerm_mul (cupWeight a).closure (cupWeight b).closure
              (cupWeight c).closure).symm)
            ((Matching.cyclesEvenPermEquiv (cupWeight a).closure (cupWeight c).closure).symm C)) =
          embedOrbit a b c K} := by
  set A := (cupWeight a).closure
  set B := (cupWeight b).closure
  set C := (cupWeight c).closure
  refine Equiv.ofBijective (fun c0 => ⟨embedCircle a c c0.val, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := Quotient.exists_rep c0.val
    have hci : circle a c i = c0.val := by rw [circle_eq_pairOrbit]; exact hi
    rw [← hci, embedCircle_circle, ← tripleOrbit_eq_of_circle_ac, ← embedOrbit_tripleOrbit,
      tripleOrbit_eq_of_circle_ac, hci, c0.property]
  · intro c₁ c₂ h
    exact Subtype.ext ((embedCircle a c).injective (congrArg Subtype.val h))
  · rintro ⟨c', hc'⟩
    obtain ⟨v, hv⟩ := Quotient.exists_rep c'
    have hcv : circle A C v = c' := by rw [circle_eq_pairOrbit]; exact hv
    have htrv : tripleOrbit A B C v = embedOrbit a b c K := by
      rw [tripleOrbit_eq_of_circle_ac, hcv, hc']
    have hvmid : v ∈ Set.range (Weight.middleFoot m) := by
      by_contra hnot
      obtain ⟨x, hx⟩ := Quotient.exists_rep K
      have htrx : tripleOrbit a b c x.val = K := by
        rw [tripleOrbit, dite_eq_left x.property]; exact hx
      have hne := tripleOrbit_middleFoot_ne_outside a b c x.val hnot
      rw [← embedOrbit_tripleOrbit, htrx] at hne
      exact hne htrv.symm
    obtain ⟨i, rfl⟩ := hvmid
    refine ⟨⟨circle a c i, ?_⟩, Subtype.ext (by dsimp only; rw [embedCircle_circle]; exact hcv)⟩
    rw [← tripleOrbit_eq_of_circle_ac]
    exact (embedOrbit a b c).injective (by rw [embedOrbit_tripleOrbit]; exact htrv)

private theorem orbitGenus_embedOrbit (a b c : Matching m)
    (K : PairOrbit (a.evenPerm b) (b.evenPerm c)) :
    orbitGenus ((cupWeight a).closure.evenPerm (cupWeight b).closure)
        ((cupWeight b).closure.evenPerm (cupWeight c).closure) (embedOrbit a b c K) =
      orbitGenus (a.evenPerm b) (b.evenPerm c) K := by
  set A := (cupWeight a).closure
  set B := (cupWeight b).closure
  set C := (cupWeight c).closure
  have h1 := orbitGenus_spec (a.evenPerm b) (b.evenPerm c) K
  have h2 := orbitGenus_spec (A.evenPerm B) (B.evenPerm C) (embedOrbit a b c K)
  have hpts := card_even_orbit_embedOrbit a b c K
  have hc1 : cyclesIn (A.evenPerm B) (B.evenPerm C) (embedOrbit a b c K) (left_mem_closure _ _) =
      cyclesIn (a.evenPerm b) (b.evenPerm c) K (left_mem_closure _ _) := by
    unfold cyclesIn
    refine Nat.card_congr
      ((Equiv.subtypeEquiv (Matching.cyclesEvenPermEquiv A B) fun D => by
        rw [Equiv.symm_apply_apply]).trans
      ((embedCircleBijectsFiberAB a b c K).symm.trans
      (Equiv.subtypeEquiv (Matching.cyclesEvenPermEquiv a b).symm fun _ => Iff.rfl)))
  have hc2 : cyclesIn (A.evenPerm B) (B.evenPerm C) (embedOrbit a b c K) (right_mem_closure _ _) =
      cyclesIn (a.evenPerm b) (b.evenPerm c) K (right_mem_closure _ _) := by
    unfold cyclesIn
    refine Nat.card_congr
      ((Equiv.subtypeEquiv (Matching.cyclesEvenPermEquiv B C) fun D => by
        rw [Equiv.symm_apply_apply]).trans
      ((embedCircleBijectsFiberBC a b c K).symm.trans
      (Equiv.subtypeEquiv (Matching.cyclesEvenPermEquiv b c).symm fun _ => Iff.rfl)))
  have hc3 : cyclesIn (A.evenPerm B) (B.evenPerm C) (embedOrbit a b c K) (mul_mem_closure _ _) =
      cyclesIn (a.evenPerm b) (b.evenPerm c) K (mul_mem_closure _ _) := by
    unfold cyclesIn
    let eCast := Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
      (Matching.evenPerm_mul a b c))
    let eCast' := Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
      (Matching.evenPerm_mul A B C))
    refine Nat.card_congr
      ((Equiv.subtypeEquiv (eCast'.trans (Matching.cyclesEvenPermEquiv A C)) fun D => by
        have hinv : Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
            (Matching.evenPerm_mul A B C).symm)
            ((Matching.cyclesEvenPermEquiv A C).symm
              ((eCast'.trans (Matching.cyclesEvenPermEquiv A C)) D)) = D := by
          rw [Equiv.trans_apply, Equiv.symm_apply_apply]
          induction D using Quotient.inductionOn with | _ x
          rw [cast_quotient_mk (Matching.evenPerm_mul A B C) x,
            cast_quotient_mk (Matching.evenPerm_mul A B C).symm x]
        rw [hinv]).trans
      ((embedCircleBijectsFiberAC a b c K).symm.trans
      (Equiv.subtypeEquiv (eCast.trans (Matching.cyclesEvenPermEquiv a c)).symm fun _ => Iff.rfl)))
  dsimp only [A, B, C] at h2 hc1 hc2 hc3
  omega

private theorem outside_orbit_fixed (a b c : Matching m)
    {K' : PairOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
      ((cupWeight b).closure.evenPerm (cupWeight c).closure)}
    (hK' : K' ∉ Set.range (embedOrbit a b c)) :
    ∃ x : Matching.Evens (2 * m),
      x.val ∉ Set.range (Weight.middleFoot m) ∧
      pairOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
        ((cupWeight b).closure.evenPerm (cupWeight c).closure) x = K' ∧
      (∀ p : Matching.Evens (2 * m),
        pairOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) p = K' → p = x) := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep K'
  have hx_orb : pairOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
      ((cupWeight b).closure.evenPerm (cupWeight c).closure) x = K' := hx
  have hx_not_mid : x.val ∉ Set.range (Weight.middleFoot m) := by
    rintro ⟨i, hi⟩
    apply hK'
    refine ⟨tripleOrbit a b c i, ?_⟩
    rw [embedOrbit_tripleOrbit, hi, tripleOrbit, dite_eq_left x.property]
    exact hx_orb
  have hfixL : ((cupWeight a).closure.evenPerm (cupWeight b).closure) x = x := Subtype.ext <| by
    change (cupWeight b).closure.σ ((cupWeight a).closure.σ x.val) = x.val
    rw [cupWeight_closure_outside a b hx_not_mid, (cupWeight b).closure.invol]
  have hfixR : ((cupWeight b).closure.evenPerm (cupWeight c).closure) x = x := Subtype.ext <| by
    change (cupWeight c).closure.σ ((cupWeight b).closure.σ x.val) = x.val
    rw [cupWeight_closure_outside b c hx_not_mid, (cupWeight c).closure.invol]
  have hfix_all : ∀ g ∈ Subgroup.closure
      ({(cupWeight a).closure.evenPerm (cupWeight b).closure,
        (cupWeight b).closure.evenPerm (cupWeight c).closure} :
      Set (Perm (Matching.Evens (2 * m)))), g x = x := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g h =>
      rcases Set.mem_insert_iff.1 h with rfl | h
      · exact hfixL
      · obtain rfl := Set.mem_singleton_iff.1 h
        exact hfixR
    | one => rfl
    | mul g₁ g₂ _ _ ih₁ ih₂ => change g₁ (g₂ x) = x; rw [ih₂, ih₁]
    | inv g _ ih => exact Perm.inv_eq_iff_eq.2 ih.symm
  refine ⟨x, hx_not_mid, hx_orb, fun p hp => ?_⟩
  obtain ⟨g, hg, hgx⟩ := (pairOrbit_eq_iff _ _).1 (hp.trans hx_orb.symm)
  exact hgx.symm.trans (hfix_all g hg)

private theorem orbitGenus_outside_eq_zero (a b c : Matching m)
    {K' : PairOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
      ((cupWeight b).closure.evenPerm (cupWeight c).closure)}
    (hK' : K' ∉ Set.range (embedOrbit a b c)) :
    orbitGenus ((cupWeight a).closure.evenPerm (cupWeight b).closure)
      ((cupWeight b).closure.evenPerm (cupWeight c).closure) K' = 0 := by
  obtain ⟨x, _, hx_orb, hx_uniq⟩ := outside_orbit_fixed a b c hK'
  have hspec := orbitGenus_spec ((cupWeight a).closure.evenPerm (cupWeight b).closure)
    ((cupWeight b).closure.evenPerm (cupWeight c).closure) K'
  have hpts : Nat.card {p : Matching.Evens (2 * m) //
      pairOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
        ((cupWeight b).closure.evenPerm (cupWeight c).closure) p = K'} = 1 := by
    have : Nonempty {p : Matching.Evens (2 * m) //
        pairOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) p = K'} := ⟨⟨x, hx_orb⟩⟩
    have : Subsingleton {p : Matching.Evens (2 * m) //
        pairOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) p = K'} :=
      ⟨fun p q => Subtype.ext ((hx_uniq p.val p.property).trans (hx_uniq q.val q.property).symm)⟩
    exact Nat.card_unique
  have hcyc {g : Perm (Matching.Evens (2 * m))}
      (hg : g ∈ Subgroup.closure
        {(cupWeight a).closure.evenPerm (cupWeight b).closure,
          (cupWeight b).closure.evenPerm (cupWeight c).closure}) :
      cyclesIn ((cupWeight a).closure.evenPerm (cupWeight b).closure)
        ((cupWeight b).closure.evenPerm (cupWeight c).closure) K' hg = 1 := by
    unfold cyclesIn
    have : Nonempty {D : Quotient (Perm.SameCycle.setoid g) //
        cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) hg D = K'} :=
      ⟨⟨Quotient.mk _ x, hx_orb⟩⟩
    have : Subsingleton {D : Quotient (Perm.SameCycle.setoid g) //
        cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) hg D = K'} :=
      ⟨fun ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩ => by
        induction D₁ using Quotient.inductionOn with | _ p₁
        induction D₂ using Quotient.inductionOn with | _ p₂
        exact Subtype.ext (congrArg (Quotient.mk _) ((hx_uniq p₁ hD₁).trans (hx_uniq p₂ hD₂).symm))⟩
    exact Nat.card_unique
  rw [hpts, hcyc (left_mem_closure _ _), hcyc (right_mem_closure _ _),
    hcyc (mul_mem_closure _ _)] at hspec
  omega

end OrbitComparison

/-! ### Exact equality of composition on the all-cup corner -/

section CornerComposition

variable {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

open Classical in
private theorem orbitGenus_cast_eq {O : Type*} [Fintype O] {ρ₁ ρ₂ τ₁ τ₂ : Perm O}
    (hρ : ρ₁ = ρ₂) (hτ : τ₁ = τ₂) (K : PairOrbit ρ₁ τ₁) :
    orbitGenus ρ₂ τ₂ (Equiv.cast (congrArg₂ PairOrbit hρ hτ) K) = orbitGenus ρ₁ τ₁ K := by
  subst hρ; subst hτ; rfl

open Classical in
private theorem pairOrbit_cast_mk {O : Type*} {ρ₁ ρ₂ τ₁ τ₂ : Perm O}
    (hρ : ρ₁ = ρ₂) (hτ : τ₁ = τ₂) (x : O) :
    Equiv.cast (congrArg₂ PairOrbit hρ hτ) (pairOrbit ρ₁ τ₁ x) = pairOrbit ρ₂ τ₂ x := by
  subst hρ; subst hτ; rfl

open Classical in
private theorem prod_two_pow_orbitGenus_closure (r : Matching m) (r' : Matching (2 * m))
    (a b c : Matching m) :
    (∏ K' : PairOrbit
        ((Matching.toArc P k r' (cupWeight b).closure).perm⁻¹ *
          (Matching.toArc P k r' (cupWeight a).closure).perm)
        ((Matching.toArc P k r' (cupWeight c).closure).perm⁻¹ *
          (Matching.toArc P k r' (cupWeight b).closure).perm),
      (2 : k) ^ orbitGenus _ _ K') =
    ∏ K : PairOrbit
        ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)
        ((Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r b).perm),
      (2 : k) ^ orbitGenus _ _ K := by
  set A := (cupWeight a).closure
  set B := (cupWeight b).closure
  set C := (cupWeight c).closure
  let e1 : PairOrbit ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)
      ((Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r b).perm) ≃
      PairOrbit (a.evenPerm b) (b.evenPerm c) :=
    Equiv.cast (congrArg₂ PairOrbit (Matching.toArc_perm a b P k r) (Matching.toArc_perm b c P k r))
  let e2 : PairOrbit ((Matching.toArc P k r' B).perm⁻¹ * (Matching.toArc P k r' A).perm)
      ((Matching.toArc P k r' C).perm⁻¹ * (Matching.toArc P k r' B).perm) ≃
      PairOrbit (A.evenPerm B) (B.evenPerm C) :=
    Equiv.cast (congrArg₂ PairOrbit (Matching.toArc_perm A B P k r')
      (Matching.toArc_perm B C P k r'))
  have hrhs : (∏ K : PairOrbit ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)
        ((Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r b).perm),
        (2 : k) ^ orbitGenus _ _ K) =
      ∏ K : PairOrbit (a.evenPerm b) (b.evenPerm c), (2 : k) ^ orbitGenus _ _ K := by
    refine Fintype.prod_equiv e1 _ _ fun K => ?_
    rw [orbitGenus_cast_eq (Matching.toArc_perm a b P k r) (Matching.toArc_perm b c P k r) K]
  have hlhs : (∏ K' : PairOrbit ((Matching.toArc P k r' B).perm⁻¹ * (Matching.toArc P k r' A).perm)
        ((Matching.toArc P k r' C).perm⁻¹ * (Matching.toArc P k r' B).perm),
        (2 : k) ^ orbitGenus _ _ K') =
      ∏ K' : PairOrbit (A.evenPerm B) (B.evenPerm C), (2 : k) ^ orbitGenus _ _ K' := by
    refine Fintype.prod_equiv e2 _ _ fun K' => ?_
    rw [orbitGenus_cast_eq (Matching.toArc_perm A B P k r') (Matching.toArc_perm B C P k r') K']
  rw [hlhs, hrhs]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun K' => K' ∈ Set.range (embedOrbit a b c))]
  have hout : (∏ K' ∈ Finset.univ.filter (fun K' => K' ∉ Set.range (embedOrbit a b c)),
      (2 : k) ^ orbitGenus (A.evenPerm B) (B.evenPerm C) K') = 1 := by
    refine Finset.prod_eq_one fun K' hK' => ?_
    rw [orbitGenus_outside_eq_zero a b c (Finset.mem_filter.1 hK').2, pow_zero]
  rw [hout, mul_one]
  refine Finset.prod_bij
    (fun K' hK' => Classical.choose (Set.mem_range.1 (Finset.mem_filter.1 hK').2)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro K₁ hK₁ K₂ hK₂ heq
    have h1 := Classical.choose_spec (Set.mem_range.1 (Finset.mem_filter.1 hK₁).2)
    have h2 := Classical.choose_spec (Set.mem_range.1 (Finset.mem_filter.1 hK₂).2)
    rw [← h1, ← h2, heq]
  · intro K _
    refine ⟨embedOrbit a b c K, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨K, rfl⟩⟩, ?_⟩
    exact (embedOrbit a b c).injective
      (Classical.choose_spec (Set.mem_range.1 (⟨K, rfl⟩ : embedOrbit a b c K ∈ Set.range _)))
  · intro K' hK'
    have hspec := Classical.choose_spec (Set.mem_range.1 (Finset.mem_filter.1 hK').2)
    dsimp only [A, B, C]
    conv_lhs => rw [← hspec]
    rw [orbitGenus_embedOrbit]

open Classical in
private theorem card_leftCyclesIn_eq_circles {N : ℕ} (r a b c : Matching N)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm))))
    (K : PairOrbit ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)
      ((Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r b).perm)) :
    let eOrb : PairOrbit ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)
        ((Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r b).perm) ≃
        PairOrbit (a.evenPerm b) (b.evenPerm c) :=
      Equiv.cast (congrArg₂ PairOrbit (Matching.toArc_perm a b P k r)
        (Matching.toArc_perm b c P k r))
    (leftCyclesIn _ _ S₁ K).card =
      ((Finset.univ.filter fun D : Circle a b =>
          cycleOrbit (a.evenPerm b) (b.evenPerm c) (left_mem_closure _ _)
            ((Matching.cyclesEvenPermEquiv a b).symm D) = eOrb K).filter
        (· ∈ S₁.map (cornerCircleEquiv (P := P) (k := k) r a b).toEmbedding)).card := by
  intro eOrb
  have horb (D) :
      cycleOrbit (a.evenPerm b) (b.evenPerm c) (left_mem_closure _ _)
        ((Matching.cyclesEvenPermEquiv a b).symm (cornerCircleEquiv (P := P) (k := k) r a b D)) =
      eOrb (cycleOrbit _ _ (left_mem_closure _ _) D) := by
    induction D using Quotient.inductionOn with | _ x
    rw [cornerCircleEquiv_mk]
    have hsym : (Matching.cyclesEvenPermEquiv a b).symm (circle a b x.val) = Quotient.mk _ x :=
      (Matching.cyclesEvenPermEquiv a b).injective
        (by rw [Equiv.apply_symm_apply, circle_eq_pairOrbit]; rfl)
    rw [hsym, cycleOrbit_mk, cycleOrbit_mk]
    exact (pairOrbit_cast_mk (Matching.toArc_perm a b P k r) (Matching.toArc_perm b c P k r) x).symm
  refine Finset.card_bij (fun D _ => cornerCircleEquiv (P := P) (k := k) r a b D) ?_ ?_ ?_
  · intro D hD
    obtain ⟨hDS, hDK⟩ := Finset.mem_filter.1 hD
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [horb, hDK]⟩,
      Finset.mem_map.2 ⟨D, hDS, rfl⟩⟩
  · intro D₁ _ D₂ _ h; exact (cornerCircleEquiv (P := P) (k := k) r a b).injective h
  · intro C hC
    obtain ⟨hCK, hCS⟩ := Finset.mem_filter.1 hC
    obtain ⟨D, hDS, rfl⟩ := Finset.mem_map.1 hCS
    refine ⟨D, Finset.mem_filter.2 ⟨hDS, eOrb.injective ?_⟩, rfl⟩
    exact (horb D).symm.trans (Finset.mem_filter.1 hCK).2

open Classical in
private theorem card_rightCyclesIn_eq_circles {N : ℕ} (r a b c : Matching N)
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r b).perm))))
    (K : PairOrbit ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)
      ((Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r b).perm)) :
    let eOrb : PairOrbit ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)
        ((Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r b).perm) ≃
        PairOrbit (a.evenPerm b) (b.evenPerm c) :=
      Equiv.cast (congrArg₂ PairOrbit (Matching.toArc_perm a b P k r)
        (Matching.toArc_perm b c P k r))
    (rightCyclesIn _ _ S₂ K).card =
      ((Finset.univ.filter fun D : Circle b c =>
          cycleOrbit (a.evenPerm b) (b.evenPerm c) (right_mem_closure _ _)
            ((Matching.cyclesEvenPermEquiv b c).symm D) = eOrb K).filter
        (· ∈ S₂.map (cornerCircleEquiv (P := P) (k := k) r b c).toEmbedding)).card := by
  intro eOrb
  have horb (D) :
      cycleOrbit (a.evenPerm b) (b.evenPerm c) (right_mem_closure _ _)
        ((Matching.cyclesEvenPermEquiv b c).symm (cornerCircleEquiv (P := P) (k := k) r b c D)) =
      eOrb (cycleOrbit _ _ (right_mem_closure _ _) D) := by
    induction D using Quotient.inductionOn with | _ x
    rw [cornerCircleEquiv_mk]
    have hsym : (Matching.cyclesEvenPermEquiv b c).symm (circle b c x.val) = Quotient.mk _ x :=
      (Matching.cyclesEvenPermEquiv b c).injective
        (by rw [Equiv.apply_symm_apply, circle_eq_pairOrbit]; rfl)
    rw [hsym, cycleOrbit_mk, cycleOrbit_mk]
    exact (pairOrbit_cast_mk (Matching.toArc_perm a b P k r) (Matching.toArc_perm b c P k r) x).symm
  refine Finset.card_bij (fun D _ => cornerCircleEquiv (P := P) (k := k) r b c D) ?_ ?_ ?_
  · intro D hD
    obtain ⟨hDS, hDK⟩ := Finset.mem_filter.1 hD
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [horb, hDK]⟩,
      Finset.mem_map.2 ⟨D, hDS, rfl⟩⟩
  · intro D₁ _ D₂ _ h; exact (cornerCircleEquiv (P := P) (k := k) r b c).injective h
  · intro C hC
    obtain ⟨hCK, hCS⟩ := Finset.mem_filter.1 hC
    obtain ⟨D, hDS, rfl⟩ := Finset.mem_map.1 hCS
    refine ⟨D, Finset.mem_filter.2 ⟨hDS, eOrb.injective ?_⟩, rfl⟩
    exact (horb D).symm.trans (Finset.mem_filter.1 hCK).2

open Classical in
private theorem card_outCycles_eq_circles {N : ℕ} (r a b c : Matching N)
    (U : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r a).perm))))
    (K : PairOrbit ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm)
      ((Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r b).perm)) :
    let ρ := (Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm
    let τ := (Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r b).perm
    let hπ : τ * ρ = (Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r a).perm := by
      simp [ρ, τ, mul_assoc]
    let eComp := Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p)) hπ)
    let eOrb : PairOrbit ρ τ ≃ PairOrbit (a.evenPerm b) (b.evenPerm c) :=
      Equiv.cast (congrArg₂ PairOrbit (Matching.toArc_perm a b P k r)
        (Matching.toArc_perm b c P k r))
    ((outCycles ρ τ K).filter (· ∉ eComp.symm.finsetCongr U)).card =
      ((Finset.univ.filter fun D : Circle a c =>
          cycleOrbit (a.evenPerm b) (b.evenPerm c) (mul_mem_closure _ _)
            (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
              (Matching.evenPerm_mul a b c).symm)
              ((Matching.cyclesEvenPermEquiv a c).symm D)) = eOrb K).filter
        (· ∉ U.map (cornerCircleEquiv (P := P) (k := k) r a c).toEmbedding)).card := by
  intro ρ τ hπ eComp eOrb
  let eOut := eComp.trans (cornerCircleEquiv (P := P) (k := k) r a c)
  have hmemU (D : Quotient (Perm.SameCycle.setoid (τ * ρ))) :
      eOut D ∈ U.map (cornerCircleEquiv (P := P) (k := k) r a c).toEmbedding ↔
        D ∈ eComp.symm.finsetCongr U := by
    simp only [eOut, Equiv.trans_apply, Finset.mem_map, Equiv.coe_toEmbedding,
      (cornerCircleEquiv (P := P) (k := k) r a c).apply_eq_iff_eq, exists_eq_right,
      Equiv.finsetCongr_apply]
    constructor
    · intro h; exact ⟨eComp D, h, by simp⟩
    · rintro ⟨D', hD', hEq⟩; rwa [← hEq, Equiv.apply_symm_apply]
  have horbOut (D : Quotient (Perm.SameCycle.setoid (τ * ρ))) :
      cycleOrbit (a.evenPerm b) (b.evenPerm c) (mul_mem_closure _ _)
        (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
          (Matching.evenPerm_mul a b c).symm)
          ((Matching.cyclesEvenPermEquiv a c).symm (eOut D))) =
        eOrb (cycleOrbit ρ τ (mul_mem_closure _ _) D) := by
    induction D using Quotient.inductionOn with | _ x
    have h1 : eOut (Quotient.mk _ x) = circle a c x.val := by
      simp only [eOut, Equiv.trans_apply, eComp, cast_quotient_mk hπ x, cornerCircleEquiv_mk]
    rw [h1]
    have hsym : (Matching.cyclesEvenPermEquiv a c).symm (circle a c x.val) = Quotient.mk _ x :=
      (Matching.cyclesEvenPermEquiv a c).injective
        (by rw [Equiv.apply_symm_apply, circle_eq_pairOrbit]; rfl)
    rw [hsym, cast_quotient_mk (Matching.evenPerm_mul a b c).symm, cycleOrbit_mk, cycleOrbit_mk]
    exact (pairOrbit_cast_mk (Matching.toArc_perm a b P k r) (Matching.toArc_perm b c P k r) x).symm
  refine Finset.card_bij (fun D _ => eOut D) ?_ ?_ ?_
  · intro D hD
    obtain ⟨hDK, hDnU⟩ := Finset.mem_filter.1 hD
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [horbOut, (Finset.mem_filter.1 hDK).2]⟩, fun h => hDnU ((hmemU D).1 h)⟩
  · intro D₁ _ D₂ _ h; exact eOut.injective h
  · intro C hC
    obtain ⟨hCK, hCnU⟩ := Finset.mem_filter.1 hC
    refine ⟨eOut.symm C, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      eOrb.injective ?_⟩, fun h => ?_⟩, Equiv.apply_symm_apply eOut C⟩
    · rw [← horbOut (eOut.symm C), Equiv.apply_symm_apply]
      exact (Finset.mem_filter.1 hCK).2
    · have hm := (hmemU (eOut.symm C)).2 h
      rw [Equiv.apply_symm_apply] at hm
      exact hCnU hm

open Classical in
private theorem validCompSets_iff_circles {N : ℕ} (r a b c : Matching N)
    (S₁ : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm))))
    (S₂ : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r b).perm))))
    (U : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r a).perm)))) :
    U ∈ Arc₀.validCompSets (Matching.toArc P k r a) (Matching.toArc P k r b)
      (Matching.toArc P k r c) S₁ S₂ ↔
      ∀ K : PairOrbit (a.evenPerm b) (b.evenPerm c),
        let C₁ := S₁.map (cornerCircleEquiv (P := P) (k := k) r a b).toEmbedding
        let C₂ := S₂.map (cornerCircleEquiv (P := P) (k := k) r b c).toEmbedding
        let C₃ := U.map (cornerCircleEquiv (P := P) (k := k) r a c).toEmbedding
        let in₁ := Finset.univ.filter fun D : Circle a b =>
          cycleOrbit (a.evenPerm b) (b.evenPerm c) (left_mem_closure _ _)
            ((Matching.cyclesEvenPermEquiv a b).symm D) = K
        let in₂ := Finset.univ.filter fun D : Circle b c =>
          cycleOrbit (a.evenPerm b) (b.evenPerm c) (right_mem_closure _ _)
            ((Matching.cyclesEvenPermEquiv b c).symm D) = K
        let out := Finset.univ.filter fun D : Circle a c =>
          cycleOrbit (a.evenPerm b) (b.evenPerm c) (mul_mem_closure _ _)
            (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
              (Matching.evenPerm_mul a b c).symm)
              ((Matching.cyclesEvenPermEquiv a c).symm D)) = K
        (in₁.filter (· ∈ C₁)).card + (in₂.filter (· ∈ C₂)).card +
          orbitGenus (a.evenPerm b) (b.evenPerm c) K + (out.filter (· ∉ C₃)).card = 1 := by
  let ρ := (Matching.toArc P k r b).perm⁻¹ * (Matching.toArc P k r a).perm
  let τ := (Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r b).perm
  have hπ : τ * ρ = (Matching.toArc P k r c).perm⁻¹ * (Matching.toArc P k r a).perm := by
    simp [ρ, τ, mul_assoc]
  let eComp := Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p)) hπ)
  let eOrb : PairOrbit ρ τ ≃ PairOrbit (a.evenPerm b) (b.evenPerm c) :=
    Equiv.cast (congrArg₂ PairOrbit (Matching.toArc_perm a b P k r) (Matching.toArc_perm b c P k r))
  have hU_mem : U ∈ Arc₀.validCompSets (Matching.toArc P k r a) (Matching.toArc P k r b)
      (Matching.toArc P k r c) S₁ S₂ ↔
      eComp.symm.finsetCongr U ∈ validOrbitSets ρ τ S₁ S₂ Finset.univ := by
    unfold Arc₀.validCompSets
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨U₀, hU₀, hEq⟩
      have heq : eComp.symm.finsetCongr U = U₀ := by
        rw [← hEq]
        ext D
        simp only [Equiv.finsetCongr_apply, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
          have hxy : eComp.symm (eComp y) = y := Equiv.symm_apply_apply eComp y
          rwa [hxy]
        · intro hD
          exact ⟨eComp D, ⟨D, hD, rfl⟩, Equiv.symm_apply_apply eComp D⟩
      rwa [heq]
    · intro h
      refine ⟨eComp.symm.finsetCongr U, h, ?_⟩
      ext D
      simp only [Equiv.finsetCongr_apply, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        have hxy : eComp (eComp.symm y) = y := Equiv.apply_symm_apply eComp y
        rwa [hxy]
      · intro hD
        exact ⟨eComp.symm D, ⟨D, hD, rfl⟩, Equiv.apply_symm_apply eComp D⟩
  rw [hU_mem]
  unfold validOrbitSets
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, forall_const, imp_true_iff]
  constructor
  · intro h K
    have hK := h (eOrb.symm K)
    unfold orbitDotCount at hK
    rw [card_leftCyclesIn_eq_circles (P := P) (k := k) r a b c S₁ (eOrb.symm K),
      card_rightCyclesIn_eq_circles (P := P) (k := k) r a b c S₂ (eOrb.symm K),
      card_outCycles_eq_circles (P := P) (k := k) r a b c U (eOrb.symm K)] at hK
    have hg := orbitGenus_cast_eq (Matching.toArc_perm a b P k r) (Matching.toArc_perm b c P k r)
      (eOrb.symm K)
    change orbitGenus (a.evenPerm b) (b.evenPerm c) (eOrb (eOrb.symm K)) =
      orbitGenus ρ τ (eOrb.symm K) at hg
    rw [Equiv.apply_symm_apply] at hg hK
    rwa [← hg] at hK
  · intro h K
    have hK := h (eOrb K)
    unfold orbitDotCount
    rw [card_leftCyclesIn_eq_circles (P := P) (k := k) r a b c S₁ K,
      card_rightCyclesIn_eq_circles (P := P) (k := k) r a b c S₂ K,
      card_outCycles_eq_circles (P := P) (k := k) r a b c U K]
    have hg := orbitGenus_cast_eq (Matching.toArc_perm a b P k r) (Matching.toArc_perm b c P k r) K
    change orbitGenus (a.evenPerm b) (b.evenPerm c) (eOrb K) = orbitGenus ρ τ K at hg
    rwa [← hg]

open Classical in
private theorem closure_circle_map_eq (r : Matching m) (r' : Matching (2 * m)) (p q : Matching m)
    (S : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r q).perm⁻¹ * (Matching.toArc P k r p).perm))))
    (S' : Finset (Quotient (Perm.SameCycle.setoid
      ((Matching.toArc P k r' (cupWeight q).closure).perm⁻¹ *
        (Matching.toArc P k r' (cupWeight p).closure).perm))))
    (hS : cornerDiagramEquiv (P := P) (k := k) r' (cupWeight p).closure (cupWeight q).closure S' =
      closureIndex (cornerDiagramEquiv (P := P) (k := k) r p q S)) :
    S'.map (cornerCircleEquiv (P := P) (k := k) r' (cupWeight p).closure
        (cupWeight q).closure).toEmbedding =
      (S.map (cornerCircleEquiv (P := P) (k := k) r p q).toEmbedding).map (embedCircle p q) := by
  have hclose : orientCircles (cupWeight p).closure (cupWeight q).closure
      (S'.map (cornerCircleEquiv (P := P) (k := k) r' (cupWeight p).closure
        (cupWeight q).closure).toEmbedding) =
      closeDiagram (matchingDiagramEquiv p q
        (orientCircles p q (S.map (cornerCircleEquiv (P := P) (k := k) r p q).toEmbedding))) := by
    apply (matchingDiagramEquiv (cupWeight p).closure (cupWeight q).closure).injective
    rw [← cornerDiagramEquiv_apply, hS, closureIndex, cornerDiagramEquiv_apply]
  have hcw := congrArg clockwiseCircles hclose
  rw [clockwiseCircles_orientCircles] at hcw
  rw [hcw]
  ext D
  obtain ⟨v, hv⟩ := Quotient.exists_rep D
  have hDv : circle (cupWeight p).closure (cupWeight q).closure v = D := by
    rw [circle_eq_pairOrbit]; exact hv
  rw [← hDv]
  by_cases hmid : v ∈ Set.range (Weight.middleFoot m)
  · obtain ⟨i, rfl⟩ := hmid
    rw [mem_clockwiseCircles_closeDiagram_middleFoot, clockwiseCircles_orientCircles]
    simp only [Finset.mem_map, ← embedCircle_circle]
    constructor
    · intro h; exact ⟨circle p q i, h, rfl⟩
    · rintro ⟨c₀, hc₀, heq⟩; rwa [(embedCircle p q).injective heq] at hc₀
  · simp only [not_mem_clockwiseCircles_closeDiagram_outside p q _ hmid, false_iff,
      Finset.mem_map, not_exists, not_and]
    intro c₀ _ heq
    obtain ⟨i, hi⟩ := Quotient.exists_rep c₀
    have hci : circle p q i = c₀ := by rw [circle_eq_pairOrbit]; exact hi
    rw [← hci, embedCircle_circle] at heq
    exact circle_middleFoot_ne_outside p q i hmid heq

open Classical in
private theorem card_fiber_filter_mem_eq {α β : Type*} [Fintype α] [Fintype β]
    {P : α → Prop} {Q : β → Prop} [DecidablePred P] [DecidablePred Q]
    (emb : α ↪ β) (e : {a // P a} ≃ {b // Q b}) (he : ∀ a, (e a).val = emb a.val)
    (S : Finset α) :
    ((Finset.univ.filter Q).filter (· ∈ S.map emb)).card =
      ((Finset.univ.filter P).filter (· ∈ S)).card := by
  refine Finset.card_bij (fun b hb =>
      (e.symm ⟨b, (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2⟩).val) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hbQ, hbS⟩ := Finset.mem_filter.1 hb
    let a₀ := e.symm ⟨b, (Finset.mem_filter.1 hbQ).2⟩
    have ha₀ : emb a₀.val = b := (he a₀).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, a₀.property⟩, ?_⟩
    obtain ⟨a, haS, haeq⟩ := Finset.mem_map.1 hbS
    exact (emb.injective (haeq.trans ha₀.symm)) ▸ haS
  · intro b₁ hb₁ b₂ hb₂ heq
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
  · intro a ha
    obtain ⟨haP, haS⟩ := Finset.mem_filter.1 ha
    let a₀ : {x // P x} := ⟨a, (Finset.mem_filter.1 haP).2⟩
    refine ⟨(e a₀).val, Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_univ _, (e a₀).property⟩, Finset.mem_map.2 ⟨a, haS, (he a₀).symm⟩⟩,
      congrArg Subtype.val (e.symm_apply_apply a₀)⟩

open Classical in
private theorem card_fiber_filter_notMem_eq {α β : Type*} [Fintype α] [Fintype β]
    {P : α → Prop} {Q : β → Prop} [DecidablePred P] [DecidablePred Q]
    (emb : α ↪ β) (e : {a // P a} ≃ {b // Q b}) (he : ∀ a, (e a).val = emb a.val)
    (S : Finset α) :
    ((Finset.univ.filter Q).filter (· ∉ S.map emb)).card =
      ((Finset.univ.filter P).filter (· ∉ S)).card := by
  refine Finset.card_bij (fun b hb =>
      (e.symm ⟨b, (Finset.mem_filter.1 (Finset.mem_filter.1 hb).1).2⟩).val) ?_ ?_ ?_
  · intro b hb
    obtain ⟨hbQ, hbS⟩ := Finset.mem_filter.1 hb
    let a₀ := e.symm ⟨b, (Finset.mem_filter.1 hbQ).2⟩
    have ha₀ : emb a₀.val = b := (he a₀).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, a₀.property⟩, ?_⟩
    intro hm
    exact hbS (Finset.mem_map.2 ⟨a₀.val, hm, ha₀⟩)
  · intro b₁ hb₁ b₂ hb₂ heq
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext heq))
  · intro a ha
    obtain ⟨haP, haS⟩ := Finset.mem_filter.1 ha
    let a₀ : {x // P x} := ⟨a, (Finset.mem_filter.1 haP).2⟩
    refine ⟨(e a₀).val, Finset.mem_filter.2 ⟨Finset.mem_filter.2
      ⟨Finset.mem_univ _, (e a₀).property⟩, ?_⟩, congrArg Subtype.val (e.symm_apply_apply a₀)⟩
    rw [Finset.mem_map]
    rintro ⟨a', ha'S, ha'eq⟩
    have haeq : a' = a := emb.injective (ha'eq.trans (he a₀))
    exact haS (haeq ▸ ha'S)

open Classical in
private theorem outside_orbit_valid_eq_one (a b c : Matching m)
    {C₁ : Finset (Circle a b)} {C₂ : Finset (Circle b c)} {C₃ : Finset (Circle a c)}
    {K' : PairOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
      ((cupWeight b).closure.evenPerm (cupWeight c).closure)}
    (hrange : K' ∉ Set.range (embedOrbit a b c)) :
    ((Finset.univ.filter fun D : Circle (cupWeight a).closure (cupWeight b).closure =>
        cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) (left_mem_closure _ _)
          ((Matching.cyclesEvenPermEquiv (cupWeight a).closure (cupWeight b).closure).symm D) =
            K').filter
      (· ∈ C₁.map (embedCircle a b))).card +
    ((Finset.univ.filter fun D : Circle (cupWeight b).closure (cupWeight c).closure =>
        cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) (right_mem_closure _ _)
          ((Matching.cyclesEvenPermEquiv (cupWeight b).closure (cupWeight c).closure).symm D) =
            K').filter
      (· ∈ C₂.map (embedCircle b c))).card +
    orbitGenus ((cupWeight a).closure.evenPerm (cupWeight b).closure)
      ((cupWeight b).closure.evenPerm (cupWeight c).closure) K' +
    ((Finset.univ.filter fun D : Circle (cupWeight a).closure (cupWeight c).closure =>
        cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) (mul_mem_closure _ _)
          (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
            (Matching.evenPerm_mul (cupWeight a).closure (cupWeight b).closure
              (cupWeight c).closure).symm)
            ((Matching.cyclesEvenPermEquiv (cupWeight a).closure (cupWeight c).closure).symm D)) =
            K').filter
      (· ∉ C₃.map (embedCircle a c))).card = 1 := by
  obtain ⟨x₀, hx₀_out, hx₀_orb, hx₀_uniq⟩ := outside_orbit_fixed a b c hrange
  have hzero1 : ((Finset.univ.filter fun D : Circle (cupWeight a).closure (cupWeight b).closure =>
        cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) (left_mem_closure _ _)
          ((Matching.cyclesEvenPermEquiv (cupWeight a).closure (cupWeight b).closure).symm D) =
            K').filter
      (· ∈ C₁.map (embedCircle a b))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro D hDK hDS
    obtain ⟨c₀, _, rfl⟩ := Finset.mem_map.1 hDS
    obtain ⟨i, hi⟩ := Quotient.exists_rep c₀
    have hci : circle a b i = c₀ := by rw [circle_eq_pairOrbit]; exact hi
    refine hrange ⟨tripleOrbit a b c i, ?_⟩
    rw [embedOrbit_tripleOrbit, tripleOrbit_eq_of_circle_ab, ← embedCircle_circle, hci]
    exact (Finset.mem_filter.1 hDK).2
  have hzero2 : ((Finset.univ.filter fun D : Circle (cupWeight b).closure (cupWeight c).closure =>
        cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) (right_mem_closure _ _)
          ((Matching.cyclesEvenPermEquiv (cupWeight b).closure (cupWeight c).closure).symm D) =
            K').filter
      (· ∈ C₂.map (embedCircle b c))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro D hDK hDS
    obtain ⟨c₀, _, rfl⟩ := Finset.mem_map.1 hDS
    obtain ⟨i, hi⟩ := Quotient.exists_rep c₀
    have hci : circle b c i = c₀ := by rw [circle_eq_pairOrbit]; exact hi
    refine hrange ⟨tripleOrbit a b c i, ?_⟩
    rw [embedOrbit_tripleOrbit, tripleOrbit_eq_of_circle_bc, ← embedCircle_circle, hci]
    exact (Finset.mem_filter.1 hDK).2
  have hone3 : ((Finset.univ.filter fun D : Circle (cupWeight a).closure (cupWeight c).closure =>
        cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) (mul_mem_closure _ _)
          (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
            (Matching.evenPerm_mul (cupWeight a).closure (cupWeight b).closure
              (cupWeight c).closure).symm)
            ((Matching.cyclesEvenPermEquiv (cupWeight a).closure (cupWeight c).closure).symm D)) =
            K').filter
      (· ∉ C₃.map (embedCircle a c))).card = 1 := by
    have hsing : ((Finset.univ.filter fun D : Circle (cupWeight a).closure (cupWeight c).closure =>
        cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
          ((cupWeight b).closure.evenPerm (cupWeight c).closure) (mul_mem_closure _ _)
          (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
            (Matching.evenPerm_mul (cupWeight a).closure (cupWeight b).closure
              (cupWeight c).closure).symm)
            ((Matching.cyclesEvenPermEquiv (cupWeight a).closure (cupWeight c).closure).symm D)) =
            K').filter
      (· ∉ C₃.map (embedCircle a c))) =
        {circle (cupWeight a).closure (cupWeight c).closure x₀.val} := by
      ext D
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hDK, _⟩
        obtain ⟨q, hq⟩ :=
          (Matching.cyclesEvenPermEquiv (cupWeight a).closure (cupWeight c).closure).surjective D
        induction q using Quotient.inductionOn with | _ p
        have hDp : D = circle (cupWeight a).closure (cupWeight c).closure p.val := by
          rw [← hq, circle_eq_pairOrbit]; rfl
        have hpK : pairOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
            ((cupWeight b).closure.evenPerm (cupWeight c).closure) p = K' := by
          rw [← hDK, ← hq, Equiv.symm_apply_apply,
            cast_quotient_mk (Matching.evenPerm_mul (cupWeight a).closure (cupWeight b).closure
              (cupWeight c).closure).symm, cycleOrbit_mk]
        rw [hDp, hx₀_uniq p hpK]
      · rintro rfl
        refine ⟨?_, ?_⟩
        · rw [← tripleOrbit_eq_of_circle_ac, tripleOrbit, dite_eq_left x₀.property]
          exact hx₀_orb
        · rw [Finset.mem_map]
          rintro ⟨c₀, _, hEq⟩
          obtain ⟨i, hi⟩ := Quotient.exists_rep c₀
          have hci : circle a c i = c₀ := by rw [circle_eq_pairOrbit]; exact hi
          rw [← hci, embedCircle_circle] at hEq
          exact circle_middleFoot_ne_outside a c i hx₀_out hEq
    rw [hsing, Finset.card_singleton]
  rw [hzero1, hzero2, orbitGenus_outside_eq_zero a b c hrange, hone3]

open Classical in
/-- **Corner composition compatibility**: on the all-cup weights `cupWeight a`,
`projectedClosureComp` agrees verbatim with composition in `Arc₀` via `cornerBasis`. -/
theorem projectedClosureComp_cupWeight_eq (r : Matching m) (r' : Matching (2 * m))
    (a b c : Matching m)
    (x : ExtendedHomDiagram (cupWeight a) (cupWeight b))
    (y : ExtendedHomDiagram (cupWeight b) (cupWeight c))
    (z : ExtendedHomDiagram (cupWeight a) (cupWeight c)) :
    projectedClosureComp hT r' (Finsupp.single x 1) (Finsupp.single y 1) z =
      (cornerBasis r a c hT).repr (cornerBasis r a b hT x ≫ cornerBasis r b c hT y) z := by
  rw [projectedClosureComp_single]
  obtain ⟨S₁, rfl⟩ := (cornerDiagramEquiv (P := P) (k := k) r a b).surjective x
  obtain ⟨S₂, rfl⟩ := (cornerDiagramEquiv (P := P) (k := k) r b c).surjective y
  obtain ⟨U, rfl⟩ := (cornerDiagramEquiv (P := P) (k := k) r a c).surjective z
  obtain ⟨S₁', hS₁'⟩ :=
    (cornerDiagramEquiv (P := P) (k := k) r' (cupWeight a).closure (cupWeight b).closure).surjective
      (closureIndex (cornerDiagramEquiv (P := P) (k := k) r a b S₁))
  obtain ⟨S₂', hS₂'⟩ :=
    (cornerDiagramEquiv (P := P) (k := k) r' (cupWeight b).closure (cupWeight c).closure).surjective
      (closureIndex (cornerDiagramEquiv (P := P) (k := k) r b c S₂))
  obtain ⟨U', hU'⟩ :=
    (cornerDiagramEquiv (P := P) (k := k) r' (cupWeight a).closure (cupWeight c).closure).surjective
      (closureIndex (cornerDiagramEquiv (P := P) (k := k) r a c U))
  rw [← hS₁', ← hS₂', ← hU']
  simp only [cornerBasis_apply_diagramEquiv, cornerBasis_repr_apply_diagramEquiv,
    Arc₀.dotted₀Basis_repr_comp]
  have hcw1 := closure_circle_map_eq (P := P) (k := k) r r' a b S₁ S₁' hS₁'
  have hcw2 := closure_circle_map_eq (P := P) (k := k) r r' b c S₂ S₂' hS₂'
  have hcw3 := closure_circle_map_eq (P := P) (k := k) r r' a c U U' hU'
  have hval_iff : U' ∈ Arc₀.validCompSets (Matching.toArc P k r' (cupWeight a).closure)
      (Matching.toArc P k r' (cupWeight b).closure)
      (Matching.toArc P k r' (cupWeight c).closure) S₁' S₂' ↔
      U ∈ Arc₀.validCompSets (Matching.toArc P k r a) (Matching.toArc P k r b)
        (Matching.toArc P k r c) S₁ S₂ := by
    rw [validCompSets_iff_circles (P := P) (k := k) r' (cupWeight a).closure
        (cupWeight b).closure (cupWeight c).closure S₁' S₂' U',
      validCompSets_iff_circles (P := P) (k := k) r a b c S₁ S₂ U]
    have hmid (K : PairOrbit (a.evenPerm b) (b.evenPerm c)) :
        ((Finset.univ.filter fun D : Circle (cupWeight a).closure (cupWeight b).closure =>
            cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
              ((cupWeight b).closure.evenPerm (cupWeight c).closure) (left_mem_closure _ _)
              ((Matching.cyclesEvenPermEquiv (cupWeight a).closure (cupWeight b).closure).symm D) =
                embedOrbit a b c K).filter
          (· ∈ (S₁.map (cornerCircleEquiv (P := P) (k := k) r a b).toEmbedding).map
            (embedCircle a b))).card =
          ((Finset.univ.filter fun D : Circle a b =>
              cycleOrbit (a.evenPerm b) (b.evenPerm c) (left_mem_closure _ _)
                ((Matching.cyclesEvenPermEquiv a b).symm D) = K).filter
            (· ∈ S₁.map (cornerCircleEquiv (P := P) (k := k) r a b).toEmbedding)).card ∧
        ((Finset.univ.filter fun D : Circle (cupWeight b).closure (cupWeight c).closure =>
            cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
              ((cupWeight b).closure.evenPerm (cupWeight c).closure) (right_mem_closure _ _)
              ((Matching.cyclesEvenPermEquiv (cupWeight b).closure (cupWeight c).closure).symm D) =
                embedOrbit a b c K).filter
          (· ∈ (S₂.map (cornerCircleEquiv (P := P) (k := k) r b c).toEmbedding).map
            (embedCircle b c))).card =
          ((Finset.univ.filter fun D : Circle b c =>
              cycleOrbit (a.evenPerm b) (b.evenPerm c) (right_mem_closure _ _)
                ((Matching.cyclesEvenPermEquiv b c).symm D) = K).filter
            (· ∈ S₂.map (cornerCircleEquiv (P := P) (k := k) r b c).toEmbedding)).card ∧
        ((Finset.univ.filter fun D : Circle (cupWeight a).closure (cupWeight c).closure =>
            cycleOrbit ((cupWeight a).closure.evenPerm (cupWeight b).closure)
              ((cupWeight b).closure.evenPerm (cupWeight c).closure) (mul_mem_closure _ _)
              (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
                (Matching.evenPerm_mul (cupWeight a).closure (cupWeight b).closure
                  (cupWeight c).closure).symm)
                ((Matching.cyclesEvenPermEquiv (cupWeight a).closure (cupWeight c).closure).symm D))
                = embedOrbit a b c K).filter
          (· ∉ (U.map (cornerCircleEquiv (P := P) (k := k) r a c).toEmbedding).map
            (embedCircle a c))).card =
          ((Finset.univ.filter fun D : Circle a c =>
              cycleOrbit (a.evenPerm b) (b.evenPerm c) (mul_mem_closure _ _)
                (Equiv.cast (congrArg (fun p => Quotient (Perm.SameCycle.setoid p))
                  (Matching.evenPerm_mul a b c).symm)
                  ((Matching.cyclesEvenPermEquiv a c).symm D)) = K).filter
            (· ∉ U.map (cornerCircleEquiv (P := P) (k := k) r a c).toEmbedding)).card := by
      refine ⟨?_, ?_, ?_⟩
      · convert card_fiber_filter_mem_eq (embedCircle a b) (embedCircleBijectsFiberAB a b c K)
          (fun _ => rfl) (S₁.map (cornerCircleEquiv (P := P) (k := k) r a b).toEmbedding)
      · convert card_fiber_filter_mem_eq (embedCircle b c) (embedCircleBijectsFiberBC a b c K)
          (fun _ => rfl) (S₂.map (cornerCircleEquiv (P := P) (k := k) r b c).toEmbedding)
      · convert card_fiber_filter_notMem_eq (embedCircle a c) (embedCircleBijectsFiberAC a b c K)
          (fun _ => rfl) (U.map (cornerCircleEquiv (P := P) (k := k) r a c).toEmbedding)
    constructor
    · intro h K
      have hK := h (embedOrbit a b c K)
      dsimp only at hK ⊢
      obtain ⟨e1, e2, e3⟩ := hmid K
      rw [hcw1, hcw2, hcw3, e1, e2, e3, orbitGenus_embedOrbit] at hK
      exact hK
    · intro h K'
      by_cases hrange : K' ∈ Set.range (embedOrbit a b c)
      · obtain ⟨K, rfl⟩ := hrange
        dsimp only
        obtain ⟨e1, e2, e3⟩ := hmid K
        rw [hcw1, hcw2, hcw3, e1, e2, e3, orbitGenus_embedOrbit]
        exact h K
      · dsimp only
        rw [hcw1, hcw2, hcw3]
        exact outside_orbit_valid_eq_one a b c hrange
  by_cases hvalid : U ∈ Arc₀.validCompSets (Matching.toArc P k r a) (Matching.toArc P k r b)
      (Matching.toArc P k r c) S₁ S₂
  · rw [ite_eq_left (hval_iff.2 hvalid), ite_eq_left hvalid,
      prod_two_pow_orbitGenus_closure (P := P) (k := k) r r' a b c]
  · rw [ite_eq_right (mt hval_iff.1 hvalid), ite_eq_right hvalid]

end CornerComposition

/-! ### The faithful dg functor `matchingDisk → extendedBlockDGCat` and chain retraction -/

section Functor

variable {m : ℕ} {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching m) (r' : Matching (2 * m))

/-- The Hom-complex isomorphism from `matchingDisk hT r` to `extendedBlockDGCat hT r'` at
`(a, b)`, given by reading coordinates in `cornerBasis`. -/
def cornerHomMap (a b : Matching m) :
    GComplex.Hom ((Annular.matchingDisk hT r).Hom a b)
      ((extendedBlockDGCat hT r').Hom (cupWeight a) (cupWeight b)) where
  f := (cornerBasis r a b hT).repr.toLinearMap
  comm := by
    refine LinearMap.ext fun x => ?_
    change (cornerBasis r a b hT).repr (0 : _) = 0
    exact map_zero _
  deg_le h q := by
    by_cases hh : h = 0
    · subst hh
      change Arc₀.homDeg hT (Matching.toArc P k r a) (Matching.toArc P k r b) q ≤
        Submodule.comap (cornerBasis r a b hT).repr.toLinearMap
          (extendedHomDeg k (cupWeight a) (cupWeight b) q)
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨S, hS⟩, rfl⟩
      change (cornerBasis r a b hT).repr
          (Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r b) S) ∈
        extendedHomDeg k (cupWeight a) (cupWeight b) q
      rw [← cornerBasis_apply_diagramEquiv (P := P) (k := k) r a b hT S, Module.Basis.repr_self]
      have hdeg : ((cornerDiagramEquiv (P := P) (k := k) r a b S).degree : ℤ) = q :=
        (cornerDiagramEquiv_degree (P := P) (k := k) r a b S).trans hS
      exact Submodule.subset_span ⟨⟨cornerDiagramEquiv (P := P) (k := k) r a b S, hdeg⟩, rfl⟩
    · intro x hx
      have hx' : x ∈ (if h = 0 then
          Arc₀.homDeg hT (Matching.toArc P k r a) (Matching.toArc P k r b) q else ⊥) := hx
      rw [ite_eq_right hh] at hx'
      have hx0 : x = 0 := (Submodule.mem_bot k).1 hx'
      have hfz : (cornerBasis r a b hT).repr x = 0 := by rw [hx0]; exact map_zero _
      change (cornerBasis r a b hT).repr x ∈
        ((extendedBlockDGCat hT r').Hom (cupWeight a) (cupWeight b)).deg h q
      rw [hfz]
      exact zero_mem _

/-- The inverse Hom-complex linear map preserves quantum degrees. -/
theorem cornerHomInv_deg (a b : Matching m) (q : ℕ)
    {x : ExtendedHom k (cupWeight a) (cupWeight b)}
    (hx : x ∈ ((extendedBlockDGCat hT r').Hom (cupWeight a) (cupWeight b)).deg 0 q) :
    (cornerBasis r a b hT).repr.symm x ∈ ((Annular.matchingDisk hT r).Hom a b).deg 0 q := by
  change x ∈ extendedHomDeg k (cupWeight a) (cupWeight b) q at hx
  change (cornerBasis r a b hT).repr.symm x ∈
    Arc₀.homDeg hT (Matching.toArc P k r a) (Matching.toArc P k r b) q
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨d, hd⟩, rfl⟩ := h
    dsimp only
    rw [Module.Basis.repr_symm_single_one]
    let S := (cornerDiagramEquiv (P := P) (k := k) r a b).symm d
    have hdS : cornerDiagramEquiv (P := P) (k := k) r a b S = d := Equiv.apply_symm_apply _ d
    rw [← hdS, cornerBasis_apply_diagramEquiv]
    have hdeg : Arc₀.degree (Matching.toArc P k r a) (Matching.toArc P k r b) S = q := by
      rw [← cornerDiagramEquiv_degree (P := P) (k := k) r a b S, hdS, hd]
    exact Submodule.subset_span ⟨⟨S, hdeg⟩, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul _ _ _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

/-- **Faithful dg functor embedding** `matchingDisk hT r → extendedBlockDGCat hT r'` sending
each matching `a` to its all-cup weight `cupWeight a` and reading Hom coordinates in `cornerBasis`
(Brundan–Stroppel I, (6.7)–(6.8); paper X, lines 3984–3996). -/
def matchingDiskToExtendedBlock :
    DGCat.DGFunctor (Annular.matchingDisk hT r) (extendedBlockDGCat hT r') where
  obj := cupWeight
  map a b := cornerHomMap hT r r' a b
  map_id := fun (a : Matching m) => by
    change (cornerBasis r a a hT).repr (𝟙 _) = Finsupp.single (identityDiagram (cupWeight a)) 1
    rw [← Annular.dotted_empty_id hT (Matching.toArc P k r a),
      ← cornerBasis_apply_diagramEquiv (P := P) (k := k) r a a hT ∅, Module.Basis.repr_self]
    congr 1
    have hdegZ : ((cornerDiagramEquiv (P := P) (k := k) r a a ∅).degree : ℤ) = 0 := by
      rw [cornerDiagramEquiv_degree]
      exact (Annular.dotted_degree_zero_iff (Matching.toArc P k r a) (Matching.toArc P k r a) ∅).2
        ⟨rfl, rfl⟩
    have hdeg : (cornerDiagramEquiv (P := P) (k := k) r a a ∅).degree = 0 := by omega
    exact Subtype.ext (weight_eq_of_hom_degree_zero _ hdeg).1.symm
  map_comp := fun (a b c : Matching m)
      (f : (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r a) ⟶
        (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r b))
      (g : (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r b) ⟶
        (Arc₀.reduce P k (Matching.Evens m)).obj (Matching.toArc P k r c)) => by
    change (cornerBasis r a c hT).repr (f ≫ g) =
      projectedClosureComp hT r' ((cornerBasis r a b hT).repr f) ((cornerBasis r b c hT).repr g)
    rw [← (cornerBasis r a b hT).linearCombination_repr f,
      ← (cornerBasis r b c hT).linearCombination_repr g]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Preadditive.sum_comp,
      Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, map_sum, map_smul,
      Module.Basis.repr_self]
    have hbil : projectedClosureComp hT r'
        (∑ x ∈ ((cornerBasis r a b hT).repr f).support,
          ((cornerBasis r a b hT).repr f) x • Finsupp.single x 1)
        (∑ y ∈ ((cornerBasis r b c hT).repr g).support,
          ((cornerBasis r b c hT).repr g) y • Finsupp.single y 1) =
        ∑ y ∈ ((cornerBasis r b c hT).repr g).support,
          ((cornerBasis r b c hT).repr g) y •
            ∑ x ∈ ((cornerBasis r a b hT).repr f).support,
              ((cornerBasis r a b hT).repr f) x •
                projectedClosureComp hT r' (Finsupp.single x 1) (Finsupp.single y 1) := by
      change projectedClosureCompBilin hT r' _ _ _ _ _ = _
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      rfl
    rw [hbil]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    ext z
    exact (projectedClosureComp_cupWeight_eq hT r r' a b c x y z).symm

end Functor

/-! ### Injectivity of `Hochschild.mapChains` for a retracted faithful dg functor -/

section ChainInjectivity

variable {k : Type} [CommRing k]

private def homCast {D : DGCat k} {a₁ a₂ b₁ b₂ : D.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (D.Hom a₁ b₁).V →ₗ[k] (D.Hom a₂ b₂).V := by
  subst ha hb
  exact LinearMap.id

private theorem homCast_deg {D : DGCat k} {a₁ a₂ b₁ b₂ : D.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (q : ℕ) {x : (D.Hom a₁ b₁).V} (hx : x ∈ (D.Hom a₁ b₁).deg 0 q) :
    homCast ha hb x ∈ (D.Hom a₂ b₂).deg 0 q := by
  subst ha hb
  exact hx

private def preObj {C D : DGCat k} (F : DGCat.DGFunctor C D) (c₀ : C.Obj) (d : D.Obj) : C.Obj := by
  classical
  exact if h : ∃ a : C.Obj, F.obj a = d then Classical.choose h else c₀

private theorem preObj_map {C D : DGCat k} {F : DGCat.DGFunctor C D}
    (hobj : Function.Injective F.obj) (c₀ a : C.Obj) :
    preObj F c₀ (F.obj a) = a := by
  classical
  have h : ∃ b : C.Obj, F.obj b = F.obj a := ⟨a, rfl⟩
  simp only [preObj, dite_eq_left h]
  exact hobj (Classical.choose_spec h)

private theorem map_preObj {C D : DGCat k} (F : DGCat.DGFunctor C D) (c₀ : C.Obj)
    {d : D.Obj} (hd : ∃ a : C.Obj, F.obj a = d) :
    F.obj (preObj F c₀ d) = d := by
  classical
  simp only [preObj, dite_eq_left hd]
  exact Classical.choose_spec hd

private def pullHom {C D : DGCat k} (F : DGCat.DGFunctor C D) (c₀ : C.Obj)
    (inv : ∀ a b : C.Obj, (D.Hom (F.obj a) (F.obj b)).V →ₗ[k] (C.Hom a b).V)
    (d₁ d₂ : D.Obj) : (D.Hom d₁ d₂).V →ₗ[k] (C.Hom (preObj F c₀ d₁) (preObj F c₀ d₂)).V := by
  classical
  exact if h : (∃ a, F.obj a = d₁) ∧ (∃ b, F.obj b = d₂) then
    (inv (preObj F c₀ d₁) (preObj F c₀ d₂)).comp
      (homCast (map_preObj F c₀ h.1).symm (map_preObj F c₀ h.2).symm)
  else 0

private theorem pullHom_deg {C D : DGCat k} (F : DGCat.DGFunctor C D) (c₀ : C.Obj)
    (inv : ∀ a b : C.Obj, (D.Hom (F.obj a) (F.obj b)).V →ₗ[k] (C.Hom a b).V)
    (hdeg : ∀ a b (q : ℕ) x, x ∈ (D.Hom (F.obj a) (F.obj b)).deg 0 q →
      inv a b x ∈ (C.Hom a b).deg 0 q)
    (d₁ d₂ : D.Obj) (q : ℕ) {x : (D.Hom d₁ d₂).V} (hx : x ∈ (D.Hom d₁ d₂).deg 0 q) :
    pullHom F c₀ inv d₁ d₂ x ∈ (C.Hom (preObj F c₀ d₁) (preObj F c₀ d₂)).deg 0 q := by
  classical
  unfold pullHom
  split_ifs with h
  · exact hdeg _ _ q _ (homCast_deg _ _ q hx)
  · exact zero_mem _

private def pullArrow {C D : DGCat k} (F : DGCat.DGFunctor C D) (c₀ : C.Obj)
    (inv : ∀ a b : C.Obj, (D.Hom (F.obj a) (F.obj b)).V →ₗ[k] (C.Hom a b).V)
    (hdeg : ∀ a b (q : ℕ) x, x ∈ (D.Hom (F.obj a) (F.obj b)).deg 0 q →
      inv a b x ∈ (C.Hom a b).deg 0 q)
    {d₁ d₂ : D.Obj} (f : Arrow D d₁ d₂) : Arrow C (preObj F c₀ d₁) (preObj F c₀ d₂) :=
  ⟨f.weight, pullHom F c₀ inv d₁ d₂ f.val, pullHom_deg F c₀ inv hdeg d₁ d₂ f.weight f.homogeneous⟩

private def pullPath {C D : DGCat k} (F : DGCat.DGFunctor C D) (c₀ : C.Obj)
    (inv : ∀ a b : C.Obj, (D.Hom (F.obj a) (F.obj b)).V →ₗ[k] (C.Hom a b).V)
    (hdeg : ∀ a b (q : ℕ) x, x ∈ (D.Hom (F.obj a) (F.obj b)).deg 0 q →
      inv a b x ∈ (C.Hom a b).deg 0 q) :
    {d₁ d₂ : D.Obj} → Path D d₁ d₂ → Path C (preObj F c₀ d₁) (preObj F c₀ d₂)
  | _, _, .nil d => .nil (preObj F c₀ d)
  | _, _, .cons f hf p => .cons (pullArrow F c₀ inv hdeg f) hf (pullPath F c₀ inv hdeg p)

private theorem pullPath_append {C D : DGCat k} (F : DGCat.DGFunctor C D) (c₀ : C.Obj)
    (inv : ∀ a b : C.Obj, (D.Hom (F.obj a) (F.obj b)).V →ₗ[k] (C.Hom a b).V)
    (hdeg : ∀ a b (q : ℕ) x, x ∈ (D.Hom (F.obj a) (F.obj b)).deg 0 q →
      inv a b x ∈ (C.Hom a b).deg 0 q)
    {d₁ d₂ d₃ : D.Obj} (p : Path D d₁ d₂) (s : Path D d₂ d₃) :
    pullPath F c₀ inv hdeg (p.append s) =
      (pullPath F c₀ inv hdeg p).append (pullPath F c₀ inv hdeg s) := by
  induction p with
  | nil => rfl
  | cons f hf p ih => simp only [Path.append, pullPath, ih]

private theorem pullArrow_map_heq {C D : DGCat k} {F : DGCat.DGFunctor C D}
    (hobj : Function.Injective F.obj) (c₀ : C.Obj)
    (inv : ∀ a b : C.Obj, (D.Hom (F.obj a) (F.obj b)).V →ₗ[k] (C.Hom a b).V)
    (hdeg : ∀ a b (q : ℕ) x, x ∈ (D.Hom (F.obj a) (F.obj b)).deg 0 q →
      inv a b x ∈ (C.Hom a b).deg 0 q)
    (hinv : ∀ a b x, inv a b ((F.map a b).f x) = x)
    {a b : C.Obj} (f : Arrow C a b) :
    HEq (pullArrow F c₀ inv hdeg (f.map F)) f := by
  classical
  have hea : preObj F c₀ (F.obj a) = a := preObj_map hobj c₀ a
  have heb : preObj F c₀ (F.obj b) = b := preObj_map hobj c₀ b
  have hval : HEq (pullArrow F c₀ inv hdeg (f.map F)).val f.val := by
    change HEq (pullHom F c₀ inv (F.obj a) (F.obj b) ((F.map a b).f f.val)) f.val
    unfold pullHom
    have hpre : (∃ u, F.obj u = F.obj a) ∧ (∃ v, F.obj v = F.obj b) := ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    rw [dite_eq_left hpre]
    dsimp only [LinearMap.comp_apply]
    have hcast : ∀ {a' b' : C.Obj} (h₁ : a' = a) (h₂ : b' = b)
        (hq₁ : F.obj a = F.obj a') (hq₂ : F.obj b = F.obj b'),
        HEq (inv a' b' (homCast hq₁ hq₂ ((F.map a b).f f.val))) f.val := by
      intro a' b' h₁ h₂ hq₁ hq₂
      subst h₁ h₂
      simpa only [homCast, LinearMap.id_apply, hinv a' b' f.val] using HEq.rfl
    exact hcast hea heb _ _
  have hw : (pullArrow F c₀ inv hdeg (f.map F)).weight = f.weight := rfl
  generalize pullArrow F c₀ inv hdeg (f.map F) = lhs at hval hw ⊢
  rcases lhs with ⟨lw, lval, lhom⟩
  rcases f with ⟨fw, fval, fhom⟩
  dsimp only at hval hw
  revert lval lhom hval
  rw [hea, heb, hw]
  intro lval lhom hval
  cases eq_of_heq hval
  rfl

private theorem pullPath_map_heq {C D : DGCat k} {F : DGCat.DGFunctor C D}
    (hobj : Function.Injective F.obj) (c₀ : C.Obj)
    (inv : ∀ a b : C.Obj, (D.Hom (F.obj a) (F.obj b)).V →ₗ[k] (C.Hom a b).V)
    (hdeg : ∀ a b (q : ℕ) x, x ∈ (D.Hom (F.obj a) (F.obj b)).deg 0 q →
      inv a b x ∈ (C.Hom a b).deg 0 q)
    (hinv : ∀ a b x, inv a b ((F.map a b).f x) = x)
    {a b : C.Obj} (p : Path C a b) :
    HEq (pullPath F c₀ inv hdeg (p.map F)) p := by
  induction p with
  | nil a =>
    have hea := preObj_map hobj c₀ a
    change HEq (Path.nil (preObj F c₀ (F.obj a))) (Path.nil a)
    rw [hea]
  | @cons a₁ b₁ c₁ f hf p ih =>
    have h1 := pullArrow_map_heq hobj c₀ inv hdeg hinv f
    have hea := preObj_map hobj c₀ a₁
    have heb := preObj_map hobj c₀ b₁
    have hec := preObj_map hobj c₀ c₁
    have hcons : ∀ {a' b' c' : C.Obj} (ha' : a' = a₁) (hb' : b' = b₁) (hc' : c' = c₁)
        (f' : Arrow C a' b') (hf' : 0 < f'.weight) (p' : Path C b' c'),
        HEq f' f → HEq p' p → HEq (Path.cons f' hf' p') (Path.cons f hf p) := by
      intro a' b' c' ha' hb' hc' f' hf' p' h1' h2'
      subst ha' hb' hc'
      cases eq_of_heq h1'
      cases eq_of_heq h2'
      rfl
    exact hcons hea heb hec _ _ _ h1 ih

/-- If a dg functor `F : C → D` is injective on objects and admits a degree-preserving linear
retraction on every Hom space (with `C.Obj` nonempty), then `Hochschild.mapChains F` is
injective. -/
theorem mapChains_injective_of_retract {C D : DGCat k} (F : DGCat.DGFunctor C D)
    (c₀ : C.Obj) (hobj : Function.Injective F.obj)
    (inv : ∀ a b : C.Obj, (D.Hom (F.obj a) (F.obj b)).V →ₗ[k] (C.Hom a b).V)
    (hdeg : ∀ a b (q : ℕ) x, x ∈ (D.Hom (F.obj a) (F.obj b)).deg 0 q →
      inv a b x ∈ (C.Hom a b).deg 0 q)
    (hinv : ∀ a b x, inv a b ((F.map a b).f x) = x) :
    Function.Injective (Hochschild.mapChains F) := by
  let rawRetract : Raw D →ₗ[k] Chains C :=
    Finsupp.lsum k fun w => LinearMap.toSpanSingleton k (Chains C) <|
      tensor C (cyclic C (pullArrow F c₀ inv hdeg w.2.coeff) (pullPath F c₀ inv hdeg w.2.path))
  have hrel : ∀ x : Raw D, Relation D x → rawRetract x = 0 := by
    intro x hx
    cases hx with
    | coeff_add f g hq p =>
      simp only [rawRetract, map_sub, map_add, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul]
      have hadd : pullArrow F c₀ inv hdeg (f.add g hq) =
          (pullArrow F c₀ inv hdeg f).add (pullArrow F c₀ inv hdeg g) hq :=
        Arrow.ext rfl (map_add _ _ _)
      dsimp only [cyclic]
      rw [hadd]
      exact sub_eq_zero.2 (tensor_coeff_add C _ _ hq _)
    | coeff_smul r f p =>
      simp only [rawRetract, map_sub, map_smul, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul]
      have hsmul : pullArrow F c₀ inv hdeg (f.smul r) = (pullArrow F c₀ inv hdeg f).smul r :=
        Arrow.ext rfl (map_smul _ _ _)
      dsimp only [cyclic]
      rw [hsmul]
      exact sub_eq_zero.2 (tensor_coeff_smul C r _ _)
    | bar_add g p f f' hq hf hf' s =>
      simp only [rawRetract, map_sub, map_add, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul]
      have hadd : pullArrow F c₀ inv hdeg (f.add f' hq) =
          (pullArrow F c₀ inv hdeg f).add (pullArrow F c₀ inv hdeg f') hq :=
        Arrow.ext rfl (map_add _ _ _)
      dsimp only [barSlot, cyclic]
      simp only [pullPath_append, pullPath, hadd]
      exact sub_eq_zero.2 (tensor_bar_add C _ _ _ _ hq hf hf' _)
    | bar_smul r g p f hf s =>
      simp only [rawRetract, map_sub, map_smul, Finsupp.lsum_single,
        LinearMap.toSpanSingleton_apply, one_smul]
      have hsmul : pullArrow F c₀ inv hdeg (f.smul r) = (pullArrow F c₀ inv hdeg f).smul r :=
        Arrow.ext rfl (map_smul _ _ _)
      dsimp only [barSlot, cyclic]
      simp only [pullPath_append, pullPath, hsmul]
      exact sub_eq_zero.2 (tensor_bar_smul C r _ _ _ hf _)
  let retract : Chains D →ₗ[k] Chains C := lift D rawRetract hrel
  have hleft : Function.LeftInverse retract (Hochschild.mapChains F) := by
    intro x
    refine mem_of_tensors (LinearMap.eqLocus (retract.comp (Hochschild.mapChains F)) LinearMap.id)
      (fun w => ?_) x
    change retract (Hochschild.mapChains F (tensor C w)) = tensor C w
    rw [mapChains_tensor]
    have hret : retract (tensor D (w.map F)) =
        tensor C (cyclic C (pullArrow F c₀ inv hdeg (w.2.coeff.map F))
          (pullPath F c₀ inv hdeg (w.2.path.map F))) := by
      change rawRetract (Finsupp.single (w.map F) 1) = _
      simp [rawRetract, Word.map, OpenWord.map]
    rw [hret]
    rcases w with ⟨a, ⟨b, g, p⟩⟩
    dsimp only
    have hg := pullArrow_map_heq hobj c₀ inv hdeg hinv g
    have hp := pullPath_map_heq hobj c₀ inv hdeg hinv p
    have hea := preObj_map hobj c₀ a
    have heb := preObj_map hobj c₀ b
    have hcyc : ∀ {a' b' : C.Obj} (ha' : a' = a) (hb' : b' = b)
        (g' : Arrow C b' a') (p' : Path C a' b'),
        HEq g' g → HEq p' p → cyclic C g' p' = ⟨a, ⟨b, g, p⟩⟩ := by
      intro a' b' ha' hb' g' p' hg' hp'
      subst ha' hb'
      cases eq_of_heq hg'
      cases eq_of_heq hp'
      rfl
    exact congrArg (tensor C) (hcyc hea heb _ _ hg hp)
  exact hleft.injective

/-- The faithful dg functor `matchingDiskToExtendedBlock` induces an injective chain map on
positive cyclic Hochschild chains (paper X, lines 4001–4007). -/
theorem mapChains_matchingDiskToExtendedBlock_injective {m : ℕ} {R k : Type}
    [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R] {P : Pigments R}
    (hT : Transcendental k P.teeVal) (r : Matching m) (r' : Matching (2 * m)) :
    Function.Injective (Hochschild.mapChains (matchingDiskToExtendedBlock hT r r')) :=
  mapChains_injective_of_retract (matchingDiskToExtendedBlock hT r r') r cupWeight_injective
    (fun a b => (cornerBasis r a b hT).repr.symm.toLinearMap)
    (fun a b q _ hx => cornerHomInv_deg hT r r' a b q hx)
    (fun a b x => (cornerBasis r a b hT).repr.symm_apply_apply x)

end ChainInjectivity

end ExoticS4.Gl2.BrundanStroppel
