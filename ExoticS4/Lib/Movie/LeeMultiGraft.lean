module

public import ExoticS4.Lib.Movie.LeeMultiGraftGeometry
public import ExoticS4.Lib.Movie.LeeSurfaceParity
public import ExoticS4.Lib.Movie.LeeGraft

/-!
# The general multi-sheet, multi-input, multi-circle Lee graft law

This module proves Ren–Willis Proposition 2.8(5) (F l.1294–1306, 1351–1354)
for arbitrary ball substitutions `B.IsSubstAlong i G D a`, with arbitrary
numbers of input balls, arbitrary disconnected sheets, and arbitrary finite
multi-circle seams (including empty seams and seams forming handles/cycles
in the sheet-gluing graph).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Set Function Metric Topology TauCeti
open scoped BigOperators ContinuousMap Manifold ContDiff

/-- The integer numerator of the Ren–Willis equation (12) exponent on sheet `c`
(F l.1294–1306; Ren–Willis equation (12)). -/
def exponentNumerator {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L)
    (out : LinkComponent L → Sheet F) (c : Sheet F) : ℤ :=
  -(sheetEuler F c) + (Nat.card {z // out z = c} : ℤ) -
    Nat.card {z : InputCircle F // inputSheet F z.1 z.2 = c}

/-- Every sheet of `F` has even exponent numerator, so the division by `2` in
`exponent` is exact on every component (F l.1294–1306; Ren–Willis (12)). -/
def HasEvenExponents {H : FramedLink → Type} {L : FramedLink} (F : BallFilling H L) : Prop :=
  ∀ c : Sheet F, Even (exponentNumerator F (endRadius F).outputSheet c)

theorem exponent_eq_numerator_div_two {H : FramedLink → Type} {L : FramedLink}
    (F : BallFilling H L) (out : LinkComponent L → Sheet F) (c : Sheet F) :
    exponent F out c = exponentNumerator F out c / 2 := rfl

section BoundaryCounting

attribute [local instance] finite_sheet Movie.finite_connectedComponents_linkSupport

open Classical in
private theorem card_fiber_comp {A S T : Type} [Finite A] [Finite S]
    (f : A → S) (g : S → T) (t : T) :
    letI := Fintype.ofFinite S
    Nat.card {x : A // g (f x) = t} =
      ∑ s ∈ Finset.univ.filter (fun s => g s = t), Nat.card {x : A // f x = s} := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite A
  let e : {x : A // g (f x) = t} ≃ Σ s : {s : S // g s = t}, {x : A // f x = s.val} :=
    { toFun := fun x => ⟨⟨f x.val, x.property⟩, ⟨x.val, rfl⟩⟩
      invFun := fun p => ⟨p.2.val, p.2.property.symm ▸ p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨s, hs⟩, ⟨x, hx⟩⟩
        cases hx
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc ∑ s : {s : S // g s = t}, Fintype.card {x : A // f x = s.val}
      = ∑ s : {s : S // g s = t}, Nat.card {x : A // f x = s.val} := by
        refine Finset.sum_congr rfl fun s _ => (Nat.card_eq_fintype_card).symm
    _ = ∑ s ∈ Finset.univ.filter (fun s => g s = t), Nat.card {x : A // f x = s} :=
        (Finset.sum_subtype (Finset.univ.filter (fun s => g s = t)) (fun _ => by simp)
          (fun s => Nat.card {x : A // f x = s})).symm

variable {H : FramedLink → Type} {L : FramedLink}
  {B D : BallFilling H L} {i : Fin B.n} {G : BallFilling H (B.link i)}
  {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}

private abbrev InputCircleNe (B : BallFilling H L) (i : Fin B.n) :=
  (j : {j : Fin B.n // j ≠ i}) × LinkComponent (B.link j.val)

open Classical in
/-- Outgoing circles on a glued sheet `d : Sheet D` are counted by summing
the outgoing circles of the `B`-sheets mapping to `d` (F l.1294–1306). -/
theorem card_output_graft_component (graft : B.IsSubstAlong i G D a) (d : Sheet D) :
    letI := Fintype.ofFinite (Sheet B)
    Nat.card {z : LinkComponent L // (endRadius D).outputSheet z = d} =
      ∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d),
        Nat.card {z : LinkComponent L // (endRadius B).outputSheet z = b} := by
  let := Fintype.ofFinite (Sheet B)
  have heq : {z : LinkComponent L // (endRadius D).outputSheet z = d} ≃
      {z : LinkComponent L // graftSheetB graft ((endRadius B).outputSheet z) = d} :=
    Equiv.subtypeEquivRight fun z => by rw [graft_outputSheet graft z]
  rw [Nat.card_congr heq]
  exact card_fiber_comp (endRadius B).outputSheet (graftSheetB graft) d

open Classical in
private theorem card_inputB_split (b : Sheet B) :
    Nat.card {z : InputCircle B // inputSheet B z.1 z.2 = b} =
      Nat.card {c : LinkComponent (B.link i) // inputSheet B i c = b} +
        Nat.card {z : InputCircleNe B i // inputSheet B z.1.val z.2 = b} := by
  let e : {z : InputCircle B // inputSheet B z.1 z.2 = b} ≃
      {c : LinkComponent (B.link i) // inputSheet B i c = b} ⊕
        {z : InputCircleNe B i // inputSheet B z.1.val z.2 = b} :=
    { toFun := fun z =>
        if h : z.val.1 = i then
          .inl ⟨linkComponentCast (congrArg B.link h) z.val.2, by
            cases h
            exact z.property⟩
        else
          .inr ⟨⟨⟨z.val.1, h⟩, z.val.2⟩, z.property⟩
      invFun := Sum.elim
        (fun c => ⟨⟨i, c.val⟩, c.property⟩)
        (fun z => ⟨⟨z.val.1.val, z.val.2⟩, z.property⟩)
      left_inv := by
        rintro ⟨⟨j, c⟩, hc⟩
        by_cases h : j = i
        · subst h
          simp [linkComponentCast]
        · simp [h]
      right_inv := by
        rintro (⟨c, hc⟩ | ⟨⟨⟨j, hj⟩, c⟩, hc⟩)
        · simp [linkComponentCast]
          rfl
        · simp [hj] }
  rw [Nat.card_congr e, Nat.card_sum]

open Classical in
private theorem card_inputD_split (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (d : Sheet D) :
    Nat.card {z : InputCircle D // inputSheet D z.1 z.2 = d} =
      Nat.card {z : InputCircleNe B i // graftSheetB graft (inputSheet B z.1.val z.2) = d} +
        Nat.card {z : InputCircle G // graftSheetG graft hG (inputSheet G z.1 z.2) = d} := by
  let eInl (j : {j : Fin B.n // j ≠ i}) :=
    linkComponentCast (congrArg Sigma.fst (graft.1 j).1.symm)
  let eInr (k : Fin G.n) :=
    linkComponentCast (congrArg Sigma.fst (graft.2.1 k).1.symm)
  let eCircle : InputCircleNe B i ⊕ InputCircle G ≃ InputCircle D :=
    ((Equiv.sigmaCongrRight eInl).sumCongr (Equiv.sigmaCongrRight eInr)).trans
      ((Equiv.sumSigmaDistrib (fun p => LinkComponent (D.link (a.symm p)))).symm.trans
        (Equiv.sigmaCongr a.symm fun _ => Equiv.refl _))
  have hsheet (x : InputCircleNe B i ⊕ InputCircle G) :
      inputSheet D (eCircle x).1 (eCircle x).2 =
        Sum.elim (fun z => graftSheetB graft (inputSheet B z.1.val z.2))
          (fun z => graftSheetG graft hG (inputSheet G z.1 z.2)) x := by
    rcases x with ⟨j, c⟩ | ⟨k, c⟩
    · exact graft_inputSheet_inl graft j c
    · exact graft_inputSheet_inr graft hG k c
  let q : InputCircleNe B i ⊕ InputCircle G → Prop :=
    fun x => Sum.elim (fun z => graftSheetB graft (inputSheet B z.1.val z.2))
      (fun z => graftSheetG graft hG (inputSheet G z.1 z.2)) x = d
  let eSub : {z : InputCircle D // inputSheet D z.1 z.2 = d} ≃
      {z : InputCircleNe B i // graftSheetB graft (inputSheet B z.1.val z.2) = d} ⊕
        {z : InputCircle G // graftSheetG graft hG (inputSheet G z.1 z.2) = d} :=
    ((eCircle.symm.subtypeEquiv (q := q) fun z => by
      have h := hsheet (eCircle.symm z)
      rw [eCircle.apply_symm_apply] at h
      exact h ▸ Iff.rfl).trans Equiv.subtypeSum)
  rw [Nat.card_congr eSub, Nat.card_sum]

open Classical in
/-- Incoming circles on a glued sheet `d : Sheet D`, accounting for the seam
circles internal to `d` (F l.1294–1306). -/
theorem card_input_graft_component (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (d : Sheet D) :
    letI := Fintype.ofFinite (Sheet B)
    letI := Fintype.ofFinite (Sheet G)
    Nat.card {z : InputCircle D // inputSheet D z.1 z.2 = d} +
        Nat.card {c : LinkComponent (B.link i) // graftSheetB graft (inputSheet B i c) = d} =
      (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d),
        Nat.card {z : InputCircle B // inputSheet B z.1 z.2 = b}) +
      (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d),
        Nat.card {z : InputCircle G // inputSheet G z.1 z.2 = g}) := by
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  rw [card_inputD_split graft hG d,
    card_fiber_comp (fun z : InputCircleNe B i => inputSheet B z.1.val z.2) (graftSheetB graft) d,
    card_fiber_comp (fun z : InputCircle G => inputSheet G z.1 z.2) (graftSheetG graft hG) d,
    card_fiber_comp (inputSheet B i) (graftSheetB graft) d]
  have hB : ∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d),
      Nat.card {z : InputCircle B // inputSheet B z.1 z.2 = b} =
      (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d),
        Nat.card {c : LinkComponent (B.link i) // inputSheet B i c = b}) +
      (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d),
        Nat.card {z : InputCircleNe B i // inputSheet B z.1.val z.2 = b}) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => card_inputB_split b
  rw [hB]
  omega

open Classical in
/-- The seam circles incident to `d : Sheet D` are equally counted as the
outgoing circles of the `G`-sheets mapping to `d` (F l.1294–1306). -/
theorem card_seam_eq_sum_outputG (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (d : Sheet D) :
    letI := Fintype.ofFinite (Sheet G)
    Nat.card {c : LinkComponent (B.link i) // graftSheetB graft (inputSheet B i c) = d} =
      ∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d),
        Nat.card {c : LinkComponent (B.link i) // (endRadius G).outputSheet c = g} := by
  let := Fintype.ofFinite (Sheet G)
  have heq : {c : LinkComponent (B.link i) // graftSheetB graft (inputSheet B i c) = d} ≃
      {c : LinkComponent (B.link i) //
        graftSheetG graft hG ((endRadius G).outputSheet c) = d} :=
    Equiv.subtypeEquivRight fun c => by
      rw [graftSheetB_inputSheet_eq_graftSheetG_outputSheet graft hG c]
  rw [Nat.card_congr heq]
  exact card_fiber_comp (endRadius G).outputSheet (graftSheetG graft hG) d

open Classical in
/-- **Componentwise boundary-circle cancellation:** on every glued sheet `d`,
every seam circle cancels `+1` (as an output of `G`) against `-1` (as an input
of `B`), including when multiple seam circles glue the same pair of sheets into
higher-genus handles (F l.1294–1306; Ren–Willis equation (12)). -/
theorem boundaryDiff_graft_component (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (d : Sheet D) :
    letI := Fintype.ofFinite (Sheet B)
    letI := Fintype.ofFinite (Sheet G)
    (Nat.card {z : LinkComponent L // (endRadius D).outputSheet z = d} : ℤ) -
        Nat.card {z : InputCircle D // inputSheet D z.1 z.2 = d} =
      (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d),
        ((Nat.card {z : LinkComponent L // (endRadius B).outputSheet z = b} : ℤ) -
          Nat.card {z : InputCircle B // inputSheet B z.1 z.2 = b})) +
      (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d),
        ((Nat.card {c : LinkComponent (B.link i) // (endRadius G).outputSheet c = g} : ℤ) -
          Nat.card {z : InputCircle G // inputSheet G z.1 z.2 = g})) := by
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  have hOut := congrArg (Nat.cast (R := ℤ)) (card_output_graft_component graft d)
  have hIn := congrArg (Nat.cast (R := ℤ)) (card_input_graft_component graft hG d)
  have hSeam := congrArg (Nat.cast (R := ℤ)) (card_seam_eq_sum_outputG graft hG d)
  simp only [Nat.cast_add, Nat.cast_sum] at hOut hIn hSeam
  simp only [Finset.sum_sub_distrib]
  linarith

end BoundaryCounting

section ExponentAdditivity

attribute [local instance] finite_sheet

private theorem even_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private theorem sum_ediv_two_of_even {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ x ∈ s, Even (f x)) :
    (∑ x ∈ s, f x) / 2 = ∑ x ∈ s, f x / 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ← ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
    obtain ⟨m, hm⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨n, hn⟩ := even_sum s f (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    omega

variable {H : FramedLink → Type} {L : FramedLink}
  {B D : BallFilling H L} {i : Fin B.n} {G : BallFilling H (B.link i)}
  {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}

open Classical in
/-- Componentwise exponent-numerator additivity from componentwise Euler
additivity (F l.1294–1306; Ren–Willis equation (12)). -/
theorem exponentNumerator_graft_component_of_euler (graft : B.IsSubstAlong i G D a)
    (hG : G.IsInUnitBall) (d : Sheet D)
    (hEuler :
      letI := Fintype.ofFinite (Sheet B)
      letI := Fintype.ofFinite (Sheet G)
      sheetEuler D d =
        (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d), sheetEuler B b) +
        (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d), sheetEuler G g)) :
    letI := Fintype.ofFinite (Sheet B)
    letI := Fintype.ofFinite (Sheet G)
    exponentNumerator D (endRadius D).outputSheet d =
      (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d),
        exponentNumerator B (endRadius B).outputSheet b) +
      (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d),
        exponentNumerator G (endRadius G).outputSheet g) := by
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  have hDiff := boundaryDiff_graft_component graft hG d
  unfold exponentNumerator
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hDiff ⊢
  linarith

open Classical in
/-- Componentwise exponent-numerator additivity on any geometric graft
(F l.1294–1306; Ren–Willis equation (12)). -/
theorem exponentNumerator_graft_component (graft : B.IsSubstAlong i G D a)
    (hG : G.IsInUnitBall) (d : Sheet D) :
    letI := Fintype.ofFinite (Sheet B)
    letI := Fintype.ofFinite (Sheet G)
    exponentNumerator D (endRadius D).outputSheet d =
      (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d),
        exponentNumerator B (endRadius B).outputSheet b) +
      (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d),
        exponentNumerator G (endRadius G).outputSheet g) :=
  exponentNumerator_graft_component_of_euler graft hG d (sheetEuler_graft_component graft hG d)

open Classical in
/-- Per-sheet exponent parity is preserved by multi-sheet, multi-circle grafting
(given componentwise Euler additivity) (F l.1294–1306; Ren–Willis (12)). -/
theorem hasEvenExponents_graft_of_euler (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (hB : HasEvenExponents B) (hG_even : HasEvenExponents G)
    (hEuler : ∀ d : Sheet D,
      letI := Fintype.ofFinite (Sheet B)
      letI := Fintype.ofFinite (Sheet G)
      sheetEuler D d =
        (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d), sheetEuler B b) +
        (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d), sheetEuler G g)) :
    HasEvenExponents D := by
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  intro d
  rw [exponentNumerator_graft_component_of_euler graft hG d (hEuler d)]
  exact (even_sum _ _ fun b _ => hB b).add (even_sum _ _ fun g _ => hG_even g)

/-- Per-sheet exponent parity is preserved by every geometric graft
(F l.1294–1306; Ren–Willis (12)). -/
theorem hasEvenExponents_graft (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (hB : HasEvenExponents B) (hG_even : HasEvenExponents G) : HasEvenExponents D :=
  hasEvenExponents_graft_of_euler graft hG hB hG_even
    (fun d => sheetEuler_graft_component graft hG d)

open Classical in
/-- **Componentwise exponent additivity** from componentwise Euler additivity
and per-sheet parity (F l.1294–1306; Ren–Willis equation (12)). -/
theorem exponent_graft_component_of_euler (graft : B.IsSubstAlong i G D a)
    (hG : G.IsInUnitBall) (hB : HasEvenExponents B) (hG_even : HasEvenExponents G)
    (d : Sheet D)
    (hEuler :
      letI := Fintype.ofFinite (Sheet B)
      letI := Fintype.ofFinite (Sheet G)
      sheetEuler D d =
        (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d), sheetEuler B b) +
        (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d), sheetEuler G g)) :
    letI := Fintype.ofFinite (Sheet B)
    letI := Fintype.ofFinite (Sheet G)
    exponent D (endRadius D).outputSheet d =
      (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d),
        exponent B (endRadius B).outputSheet b) +
      (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d),
        exponent G (endRadius G).outputSheet g) := by
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  simp only [exponent_eq_numerator_div_two]
  rw [exponentNumerator_graft_component_of_euler graft hG d hEuler]
  have hEB := even_sum (Finset.univ.filter (fun b => graftSheetB graft b = d))
    (exponentNumerator B (endRadius B).outputSheet) (fun b _ => hB b)
  have hEG := even_sum (Finset.univ.filter (fun g => graftSheetG graft hG g = d))
    (exponentNumerator G (endRadius G).outputSheet) (fun g _ => hG_even g)
  rw [← sum_ediv_two_of_even _ _ (fun b _ => hB b),
    ← sum_ediv_two_of_even _ _ (fun g _ => hG_even g)]
  obtain ⟨m, hm⟩ := hEB
  obtain ⟨n, hn⟩ := hEG
  omega

open Classical in
/-- **Componentwise exponent additivity** on any geometric graft with per-sheet
parity (F l.1294–1306; Ren–Willis equation (12)). -/
theorem exponent_graft_component (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (hB : HasEvenExponents B) (hG_even : HasEvenExponents G) (d : Sheet D) :
    letI := Fintype.ofFinite (Sheet B)
    letI := Fintype.ofFinite (Sheet G)
    exponent D (endRadius D).outputSheet d =
      (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d),
        exponent B (endRadius B).outputSheet b) +
      (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d),
        exponent G (endRadius G).outputSheet g) :=
  exponent_graft_component_of_euler graft hG hB hG_even d (sheetEuler_graft_component graft hG d)

end ExponentAdditivity

section OperationGraft

attribute [local instance] finite_sheet

private theorem prod_zpow_of_ne_zero {ι : Type*} (s : Finset ι) {q : ℚ} (hq : q ≠ 0)
    (f : ι → ℤ) :
    ∏ x ∈ s, q ^ f x = q ^ (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq]

variable {L : FramedLink} {B D : BallFilling Label L} {i : Fin B.n}
  {G : BallFilling Label (B.link i)}
  {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}

open Classical in
/-- Weight multiplicativity along a multi-sheet, multi-circle graft
(F l.1294–1306; Ren–Willis equation (12)). -/
theorem weight_graft_of_euler (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (hB : HasEvenExponents B) (hG_even : HasEvenExponents G)
    (hEuler : ∀ d : Sheet D,
      letI := Fintype.ofFinite (Sheet B)
      letI := Fintype.ofFinite (Sheet G)
      sheetEuler D d =
        (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d), sheetEuler B b) +
        (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d), sheetEuler G g))
    (sD : Sheet D → Bool) :
    weight B (endRadius B).outputSheet (sD ∘ graftSheetB graft) *
        weight G (endRadius G).outputSheet (sD ∘ graftSheetG graft hG) =
      weight D (endRadius D).outputSheet sD := by
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  let := Fintype.ofFinite (Sheet D)
  unfold weight
  have hprodB :
      ∏ b : Sheet B,
        (if (sD ∘ graftSheetB graft) b then (-2 : ℚ) else 2) ^
          exponent B (endRadius B).outputSheet b =
      ∏ d : Sheet D,
        (if sD d then (-2 : ℚ) else 2) ^
          (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d),
            exponent B (endRadius B).outputSheet b) := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := graftSheetB graft)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun d _ => ?_
    have hbase : (if sD d then (-2 : ℚ) else 2) ≠ 0 := by cases sD d <;> norm_num
    rw [← prod_zpow_of_ne_zero _ hbase]
    refine Finset.prod_congr rfl fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp [hb]
  have hprodG :
      ∏ g : Sheet G,
        (if (sD ∘ graftSheetG graft hG) g then (-2 : ℚ) else 2) ^
          exponent G (endRadius G).outputSheet g =
      ∏ d : Sheet D,
        (if sD d then (-2 : ℚ) else 2) ^
          (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d),
            exponent G (endRadius G).outputSheet g) := by
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := graftSheetG graft hG)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun d _ => ?_
    have hbase : (if sD d then (-2 : ℚ) else 2) ≠ 0 := by cases sD d <;> norm_num
    rw [← prod_zpow_of_ne_zero _ hbase]
    refine Finset.prod_congr rfl fun g hg => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp [hg]
  rw [hprodB, hprodG, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ => ?_
  have hbase : (if sD d then (-2 : ℚ) else 2) ≠ 0 := by cases sD d <;> norm_num
  rw [← zpow_add₀ hbase,
    ← exponent_graft_component_of_euler graft hG hB hG_even d (hEuler d)]

private def linkCastInl (graft : B.IsSubstAlong i G D a) (j : {j : Fin B.n // j ≠ i}) :
    LinkComponent (B.link j.val) ≃ LinkComponent (D.link (a.symm (.inl j))) :=
  linkComponentCast (congrArg Sigma.fst (graft.1 j).1.symm)

private def linkCastInr (graft : B.IsSubstAlong i G D a) (k : Fin G.n) :
    LinkComponent (G.link k) ≃ LinkComponent (D.link (a.symm (.inr k))) :=
  linkComponentCast (congrArg Sigma.fst (graft.2.1 k).1.symm)

private def graftLabelAt (graft : B.IsSubstAlong i G D a)
    (vB : ∀ j, Label (B.link j)) (vG : ∀ k, Label (G.link k)) :
    (p : {j : Fin B.n // j ≠ i} ⊕ Fin G.n) → Label (D.link (a.symm p))
  | .inl j => fun s => vB j.val (s ∘ linkCastInl graft j)
  | .inr k => fun s => vG k (s ∘ linkCastInr graft k)

/-- Assemble arbitrary label tuples on `B` (away from ball `i`) and `G` into a
label tuple on the input balls of the graft `D` (F l.1294–1306). -/
@[no_expose] def graftLabels (graft : B.IsSubstAlong i G D a)
    (vB : ∀ j, Label (B.link j)) (vG : ∀ k, Label (G.link k)) (m : Fin D.n) :
    Label (D.link m) :=
  fun s => graftLabelAt graft vB vG (a m)
    (s ∘ linkComponentCast (congrArg D.link (a.symm_apply_apply m)))

private theorem cast_apply_eq {α β : Type} (e : α ≃ β) (P : α → FramedLink)
    (f : (b : β) → Label (P (e.symm b))) {b₁ b₂ : β} (hb : b₁ = b₂)
    (heq : e.symm b₁ = e.symm b₂) (s : LinkComponent (P (e.symm b₂)) → Bool) :
    f b₁ (s ∘ linkComponentCast (congrArg P heq)) = f b₂ s := by
  subst hb
  rfl

private theorem graftLabels_symm_inl (graft : B.IsSubstAlong i G D a)
    (vB : ∀ j, Label (B.link j)) (vG : ∀ k, Label (G.link k))
    (j : {j : Fin B.n // j ≠ i}) (s : LinkComponent (D.link (a.symm (.inl j))) → Bool) :
    graftLabels graft vB vG (a.symm (.inl j)) s =
      vB j.val (s ∘ linkCastInl graft j) :=
  cast_apply_eq a D.link (graftLabelAt graft vB vG) (a.apply_symm_apply (.inl j))
    (a.symm_apply_apply (a.symm (.inl j))) s

private theorem graftLabels_symm_inr (graft : B.IsSubstAlong i G D a)
    (vB : ∀ j, Label (B.link j)) (vG : ∀ k, Label (G.link k))
    (k : Fin G.n) (s : LinkComponent (D.link (a.symm (.inr k))) → Bool) :
    graftLabels graft vB vG (a.symm (.inr k)) s =
      vG k (s ∘ linkCastInr graft k) :=
  cast_apply_eq a D.link (graftLabelAt graft vB vG) (a.apply_symm_apply (.inr k))
    (a.symm_apply_apply (a.symm (.inr k))) s

private theorem tag_apply_eq {t u : Σ K, Label K} (h : t = u) (v : LinkComponent u.1 → Bool) :
    t.2 (v ∘ linkComponentCast (congrArg Sigma.fst h)) = u.2 v := by
  subst u
  rfl

/-- Assembling the actual labels of `B` and `G` recovers the actual labels of `D`
(F l.1294–1306). -/
theorem graftLabels_self (graft : B.IsSubstAlong i G D a) :
    graftLabels graft B.label G.label = D.label := by
  funext m s
  obtain ⟨p, rfl⟩ := a.symm.surjective m
  cases p with
  | inl j =>
    rw [graftLabels_symm_inl]
    exact tag_apply_eq (graft.1 j).1.symm s
  | inr k =>
    rw [graftLabels_symm_inr]
    exact tag_apply_eq (graft.2.1 k).1.symm s

private theorem labelProduct_graft (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (vB : ∀ j, Label (B.link j)) (vG : ∀ k, Label (G.link k)) (sD : Sheet D → Bool) :
    (∏ m : Fin D.n, graftLabels graft vB vG m (sD ∘ inputSheet D m)) =
      (∏ j : {j : Fin B.n // j ≠ i}, vB j.val ((sD ∘ graftSheetB graft) ∘ inputSheet B j.val)) *
      (∏ k : Fin G.n, vG k ((sD ∘ graftSheetG graft hG) ∘ inputSheet G k)) := by
  rw [← a.symm.prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [graftLabels_symm_inl]
    apply congrArg (vB j.val)
    funext c
    exact congrArg sD (graft_inputSheet_inl graft j c)
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [graftLabels_symm_inr]
    apply congrArg (vG k)
    funext c
    exact congrArg sD (graft_inputSheet_inr graft hG k c)

open Classical in
/-- **General multi-sheet, multi-input, multi-circle Lee graft law (algebraic form,
arbitrary labels):** given componentwise Euler additivity and per-sheet parity,
the Lee operation of the graft `D` equals the Lee operation of `B` with input `i`
substituted by `operation G` (F l.1294–1306, 1351–1354; Ren–Willis Prop. 2.8(5)). -/
theorem operation_graft_labels_of_euler (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (hB : HasEvenExponents B) (hG_even : HasEvenExponents G)
    (hEuler : ∀ d : Sheet D,
      letI := Fintype.ofFinite (Sheet B)
      letI := Fintype.ofFinite (Sheet G)
      sheetEuler D d =
        (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d), sheetEuler B b) +
        (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d), sheetEuler G g))
    (vB : ∀ j, Label (B.link j)) (vG : ∀ k, Label (G.link k)) :
    operation D (graftLabels graft vB vG) =
      operation B (Function.update vB i (operation G vG)) := by
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  let := Fintype.ofFinite (Sheet D)
  funext o
  rw [operation_apply D (endRadius D), operation_apply B (endRadius B)]
  have hRHS :
      (∑ sB : Sheet B → Bool,
        (∏ j : Fin B.n, Function.update vB i (operation G vG) j (sB ∘ inputSheet B j)) *
          (if sB ∘ (endRadius B).outputSheet = o then
            weight B (endRadius B).outputSheet sB else 0)) =
      ∑ p : (Sheet B → Bool) × (Sheet G → Bool),
        if ∀ c : LinkComponent (B.link i),
            p.1 (inputSheet B i c) = p.2 ((endRadius G).outputSheet c) then
          ((∏ j : {j : Fin B.n // j ≠ i}, vB j.val (p.1 ∘ inputSheet B j.val)) *
            (∏ k : Fin G.n, vG k (p.2 ∘ inputSheet G k))) *
          (if p.1 ∘ (endRadius B).outputSheet = o then
            weight B (endRadius B).outputSheet p.1 * weight G (endRadius G).outputSheet p.2
          else 0)
        else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun sB _ => ?_
    have hprodB :
        (∏ j : Fin B.n, Function.update vB i (operation G vG) j (sB ∘ inputSheet B j)) =
          operation G vG (sB ∘ inputSheet B i) *
            ∏ j : {j : Fin B.n // j ≠ i}, vB j.val (sB ∘ inputSheet B j.val) := by
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Function.update_of_ne j.property]
    rw [hprodB, operation_apply G (endRadius G), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun sG _ => ?_
    have hcompat : sG ∘ (endRadius G).outputSheet = sB ∘ inputSheet B i ↔
        ∀ c : LinkComponent (B.link i),
          sB (inputSheet B i c) = sG ((endRadius G).outputSheet c) := by
      constructor
      · intro h c
        exact (congrFun h c).symm
      · intro h
        funext c
        exact (h c).symm
    by_cases hc : ∀ c : LinkComponent (B.link i),
        sB (inputSheet B i c) = sG ((endRadius G).outputSheet c)
    · have hceq : sG ∘ (endRadius G).outputSheet = sB ∘ inputSheet B i := hcompat.mpr hc
      by_cases ho : sB ∘ (endRadius B).outputSheet = o
      · rw [ite_eq_left hc, ite_eq_left hceq, ite_eq_left ho, ite_eq_left ho]
        ring
      · rw [ite_eq_left hc, ite_eq_left hceq, ite_eq_right ho, ite_eq_right ho]
        ring
    · have hceq : sG ∘ (endRadius G).outputSheet ≠ sB ∘ inputSheet B i := fun h =>
        hc (hcompat.mp h)
      rw [ite_eq_right hc, ite_eq_right hceq]
      ring
  rw [hRHS]
  let P : (Sheet B → Bool) × (Sheet G → Bool) → Prop := fun p =>
    ∀ c : LinkComponent (B.link i), p.1 (inputSheet B i c) = p.2 ((endRadius G).outputSheet c)
  have hsub :
      (∑ p : (Sheet B → Bool) × (Sheet G → Bool),
        if P p then
          ((∏ j : {j : Fin B.n // j ≠ i}, vB j.val (p.1 ∘ inputSheet B j.val)) *
            (∏ k : Fin G.n, vG k (p.2 ∘ inputSheet G k))) *
          (if p.1 ∘ (endRadius B).outputSheet = o then
            weight B (endRadius B).outputSheet p.1 * weight G (endRadius G).outputSheet p.2
          else 0)
        else 0) =
      ∑ p : {p : (Sheet B → Bool) × (Sheet G → Bool) // P p},
        ((∏ j : {j : Fin B.n // j ≠ i}, vB j.val (p.val.1 ∘ inputSheet B j.val)) *
          (∏ k : Fin G.n, vG k (p.val.2 ∘ inputSheet G k))) *
        (if p.val.1 ∘ (endRadius B).outputSheet = o then
          weight B (endRadius B).outputSheet p.val.1 * weight G (endRadius G).outputSheet p.val.2
        else 0) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter P) (fun _ => by simp) _
  rw [hsub]
  refine Fintype.sum_equiv (graftOrientations graft hG) _ _ fun sD => ?_
  have hout : sD ∘ (endRadius D).outputSheet =
      (sD ∘ graftSheetB graft) ∘ (endRadius B).outputSheet :=
    funext fun c => congrArg sD (graft_outputSheet graft c)
  simp only [graftOrientations_apply_fst, graftOrientations_apply_snd]
  rw [labelProduct_graft graft hG vB vG sD, hout,
    weight_graft_of_euler graft hG hB hG_even hEuler sD]

open Classical in
/-- **General multi-sheet, multi-input, multi-circle Lee graft law (algebraic form):**
on the fillings' own labels, given componentwise Euler additivity and per-sheet parity
(F l.1294–1306, 1351–1354; Ren–Willis Prop. 2.8(5)). -/
theorem operation_graft_of_euler (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (hB : HasEvenExponents B) (hG_even : HasEvenExponents G)
    (hEuler : ∀ d : Sheet D,
      letI := Fintype.ofFinite (Sheet B)
      letI := Fintype.ofFinite (Sheet G)
      sheetEuler D d =
        (∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = d), sheetEuler B b) +
        (∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = d), sheetEuler G g)) :
    operation D D.label = operation B (Function.update B.label i (operation G G.label)) := by
  rw [← graftLabels_self graft]
  exact operation_graft_labels_of_euler graft hG hB hG_even hEuler B.label G.label

/-- **General multi-sheet, multi-input, multi-circle Lee graft law (arbitrary labels):**
for any ball substitution `B.IsSubstAlong i G D a` with `G.IsInUnitBall` and
per-sheet parity on `B` and `G`, componentwise Euler additivity is discharged
geometrically and the Lee operations compose (F l.1294–1306, 1351–1354;
Ren–Willis Prop. 2.8(5)). -/
theorem operation_graft_labels (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (hB : HasEvenExponents B) (hG_even : HasEvenExponents G)
    (vB : ∀ j, Label (B.link j)) (vG : ∀ k, Label (G.link k)) :
    operation D (graftLabels graft vB vG) =
      operation B (Function.update vB i (operation G vG)) :=
  operation_graft_labels_of_euler graft hG hB hG_even
    (fun d => sheetEuler_graft_component graft hG d) vB vG

/-- **General multi-sheet, multi-input, multi-circle Lee graft law (Ren–Willis
Proposition 2.8(5)):** for any ball substitution `B.IsSubstAlong i G D a`
(arbitrary `B.n`, `G.n`, disconnected sheets, and multi-circle seam) with
`G.IsInUnitBall` and per-sheet parity,
`operation D D.label = operation B (Function.update B.label i (operation G G.label))`
(F l.1294–1306, 1351–1354). -/
theorem operation_graft (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (hB : HasEvenExponents B) (hG_even : HasEvenExponents G) :
    operation D D.label = operation B (Function.update B.label i (operation G G.label)) :=
  operation_graft_of_euler graft hG hB hG_even (fun d => sheetEuler_graft_component graft hG d)

/-- The general multi-sheet, multi-circle Lee graft law discharging per-sheet
parity from intrinsic surface capping (F l.590–598, 1294–1306, 1351–1354;
Ren–Willis Prop. 2.8(5)). -/
theorem operation_graft_of_surfaceCapping (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (cap : ∀ (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 2) N]
      [IsManifold (𝓡∂ 2) ∞ N], Manifold.Orientation (𝓡∂ 2) N (Fin 2) →
      ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
        (_ : ConnectedSpace M) (_ : ChartedSpace (Fin 2 → ℝ) M)
        (_ : IsManifold 𝓘(ℝ, Fin 2 → ℝ) ∞ M) (P : Set M),
        P.Finite ∧ Nonempty (HomologicalOrientation M (Fin 2 → ℝ) 2) ∧
        Nonempty (N ≃ₕ ↥Pᶜ) ∧ Nonempty (P ≃ ConnectedComponents ((𝓡∂ 2).boundary N))) :
    operation D D.label = operation B (Function.update B.label i (operation G G.label)) :=
  operation_graft graft hG
    (fun b => even_exponentNumerator_of_surfaceCapping B b cap)
    (fun g => even_exponentNumerator_of_surfaceCapping G g cap)

end OperationGraft

section Corollaries

attribute [local instance] finite_sheet

variable {H : FramedLink → Type} {L : FramedLink}
  {B D : BallFilling H L} {i : Fin B.n} {G : BallFilling H (B.link i)}
  {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}

/-! ### Intrinsic spectator sheets -/

open Classical in
/-- A sheet of `B` disjoint from input ball `i` is neither merged with any other
sheet of `B` nor with any sheet of `G` (F l.1294–1306). -/
theorem spectator_fiber (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (b : Sheet B) (hspec : ∀ c : LinkComponent (B.link i), inputSheet B i c ≠ b) :
    (∀ b' : Sheet B, graftSheetB graft b' = graftSheetB graft b ↔ b' = b) ∧
      (∀ g : Sheet G, graftSheetG graft hG g ≠ graftSheetB graft b) := by
  let f : Sheet B ⊕ Sheet G → Bool := Sum.elim (fun b' => decide (b' = b)) (fun _ => false)
  let q : Quot (GraftRel B i G) → Bool := Quot.lift f (by
    rintro (b' | g) (b'' | g') h
    · exact h.elim
    · obtain ⟨c, rfl, rfl⟩ := h
      simp [f, hspec c]
    · exact h.elim
    · exact h.elim)
  let p : Sheet D → Bool := q ∘ (sheetQuotientEquiv graft hG).symm
  have hpB (b' : Sheet B) : p (graftSheetB graft b') = decide (b' = b) := by
    rw [← sheetQuotientEquiv_inl graft hG b']
    change q ((sheetQuotientEquiv graft hG).symm
      (sheetQuotientEquiv graft hG (Quot.mk _ (Sum.inl b')))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hpG (g : Sheet G) : p (graftSheetG graft hG g) = false := by
    rw [← sheetQuotientEquiv_inr graft hG g]
    change q ((sheetQuotientEquiv graft hG).symm
      (sheetQuotientEquiv graft hG (Quot.mk _ (Sum.inr g)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨fun b' => ⟨fun h => ?_, fun h => h ▸ rfl⟩, fun g h => ?_⟩
  · have := congrArg p h
    rw [hpB b', hpB b] at this
    simpa using this
  · have := congrArg p h
    rw [hpG g, hpB b] at this
    simp at this

/-- An intrinsic spectator sheet of `B` (disjoint from ball `i`) retains its exact
Euler number in `D` (F l.1294–1306). -/
theorem spectator_sheetEuler (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (b : Sheet B) (hspec : ∀ c : LinkComponent (B.link i), inputSheet B i c ≠ b) :
    sheetEuler D (graftSheetB graft b) = sheetEuler B b := by
  classical
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  obtain ⟨hB, hG'⟩ := spectator_fiber graft hG b hspec
  rw [sheetEuler_graft_component graft hG (graftSheetB graft b)]
  have hsumB :
      ∑ b' ∈ Finset.univ.filter (fun b' => graftSheetB graft b' = graftSheetB graft b),
        sheetEuler B b' = sheetEuler B b := by
    rw [Finset.sum_eq_single b]
    · intro b' hb' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
      exact (hne ((hB b').mp hb')).elim
    · simp
  have hsumG :
      ∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = graftSheetB graft b),
        sheetEuler G g = 0 := by
    refine Finset.sum_eq_zero fun g hg => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact (hG' g hg).elim
  rw [hsumB, hsumG, add_zero]

/-- An intrinsic spectator sheet of `B` (disjoint from ball `i`) retains its exact
Ren–Willis equation (12) exponent in `D` (F l.1294–1306). -/
theorem spectator_exponent (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (hB_even : HasEvenExponents B) (hG_even : HasEvenExponents G)
    (b : Sheet B) (hspec : ∀ c : LinkComponent (B.link i), inputSheet B i c ≠ b) :
    exponent D (endRadius D).outputSheet (graftSheetB graft b) =
      exponent B (endRadius B).outputSheet b := by
  classical
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  obtain ⟨hB, hG'⟩ := spectator_fiber graft hG b hspec
  rw [exponent_graft_component graft hG hB_even hG_even (graftSheetB graft b)]
  have hsumB :
      ∑ b' ∈ Finset.univ.filter (fun b' => graftSheetB graft b' = graftSheetB graft b),
        exponent B (endRadius B).outputSheet b' = exponent B (endRadius B).outputSheet b := by
    rw [Finset.sum_eq_single b]
    · intro b' hb' hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb'
      exact (hne ((hB b').mp hb')).elim
    · simp
  have hsumG :
      ∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = graftSheetB graft b),
        exponent G (endRadius G).outputSheet g = 0 := by
    refine Finset.sum_eq_zero fun g hg => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    exact (hG' g hg).elim
  rw [hsumB, hsumG, add_zero]

/-! ### Multi-circle connected grafts (including handles/cycles) -/

/-- Gluing two connected pieces along any nonempty multi-circle seam produces a
connected graft, including when multiple seam circles form higher-genus handles
(F l.1294–1306). -/
theorem graft_connected_of_nonempty_seam (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    [ConnectedSpace B.surface.carrier] [ConnectedSpace G.surface.carrier]
    [Nonempty (LinkComponent (B.link i))] :
    ConnectedSpace D.surface.carrier := by
  have hsubQ : Subsingleton (Quot (GraftRel B i G)) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨c₀⟩ := ‹Nonempty (LinkComponent (B.link i))›
    have hlink : Quot.mk (GraftRel B i G) (.inl (inputSheet B i c₀)) =
        Quot.mk (GraftRel B i G) (.inr ((endRadius G).outputSheet c₀)) :=
      Quot.sound ⟨c₀, rfl, rfl⟩
    refine Quot.inductionOn x fun u => Quot.inductionOn y fun v => ?_
    rcases u with b₁ | g₁ <;> rcases v with b₂ | g₂
    · exact congrArg (Quot.mk (GraftRel B i G) ∘ Sum.inl) (Subsingleton.elim b₁ b₂)
    · calc Quot.mk (GraftRel B i G) (Sum.inl b₁)
          = Quot.mk (GraftRel B i G) (Sum.inl (inputSheet B i c₀)) :=
            congrArg (Quot.mk (GraftRel B i G) ∘ Sum.inl) (Subsingleton.elim _ _)
        _ = Quot.mk (GraftRel B i G) (Sum.inr ((endRadius G).outputSheet c₀)) := hlink
        _ = Quot.mk (GraftRel B i G) (Sum.inr g₂) :=
            congrArg (Quot.mk (GraftRel B i G) ∘ Sum.inr) (Subsingleton.elim _ _)
    · calc Quot.mk (GraftRel B i G) (Sum.inr g₁)
          = Quot.mk (GraftRel B i G) (Sum.inr ((endRadius G).outputSheet c₀)) :=
            congrArg (Quot.mk (GraftRel B i G) ∘ Sum.inr) (Subsingleton.elim _ _)
        _ = Quot.mk (GraftRel B i G) (Sum.inl (inputSheet B i c₀)) := hlink.symm
        _ = Quot.mk (GraftRel B i G) (Sum.inl b₂) :=
            congrArg (Quot.mk (GraftRel B i G) ∘ Sum.inl) (Subsingleton.elim _ _)
    · exact congrArg (Quot.mk (GraftRel B i G) ∘ Sum.inr) (Subsingleton.elim g₁ g₂)
  have hsubD : Subsingleton (Sheet D) := (sheetQuotientEquiv graft hG).symm.injective.subsingleton
  obtain ⟨x₀⟩ := ‹ConnectedSpace B.surface.carrier›.toNonempty
  let y₀ : D.surface.carrier := ⟨x₀.val, graft.2.2.1.symm ▸ Or.inl x₀.property⟩
  have hall : connectedComponent y₀ = univ := eq_univ_of_forall fun y =>
    ConnectedComponents.coe_eq_coe'.mp (Subsingleton.elim (ConnectedComponents.mk y)
      (ConnectedComponents.mk y₀))
  exact {
    isPreconnected_univ := hall ▸ isConnected_connectedComponent.isPreconnected
    toNonempty := ⟨y₀⟩ }

open Classical in
/-- Euler additivity for two connected fillings glued along any nonempty
multi-circle seam (including handles when the seam has `k ≥ 2` circles)
(F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
theorem sheetEuler_graft_multiCircle (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    [ConnectedSpace B.surface.carrier] [ConnectedSpace G.surface.carrier]
    [Nonempty (LinkComponent (B.link i))]
    (cB : Sheet B) (cG : Sheet G) (cD : Sheet D) :
    sheetEuler D cD = sheetEuler B cB + sheetEuler G cG := by
  let := graft_connected_of_nonempty_seam graft hG
  let := Fintype.ofFinite (Sheet B)
  let := Fintype.ofFinite (Sheet G)
  rw [sheetEuler_graft_component graft hG cD]
  have hB :
      ∑ b ∈ Finset.univ.filter (fun b => graftSheetB graft b = cD), sheetEuler B b =
        sheetEuler B cB := by
    rw [Finset.sum_eq_single cB]
    · intro b _ hne
      exact (hne (Subsingleton.elim b cB)).elim
    · intro hcB
      exact (hcB (by simp [Subsingleton.elim (graftSheetB graft cB) cD])).elim
  have hG' :
      ∑ g ∈ Finset.univ.filter (fun g => graftSheetG graft hG g = cD), sheetEuler G g =
        sheetEuler G cG := by
    rw [Finset.sum_eq_single cG]
    · intro g _ hne
      exact (hne (Subsingleton.elim g cG)).elim
    · intro hcG
      exact (hcG (by simp [Subsingleton.elim (graftSheetG graft hG cG) cD])).elim
  exact congrArg₂ (· + ·) hB hG'

/-- Multi-circle connected graft law: gluing two connected fillings along any
nonempty multi-circle seam (arbitrary `B.n`, `G.n`, and any `k ≥ 1` seam circles,
including higher-genus handles) composes the Lee operations and preserves parity
(F l.1294–1306, 1351–1354; Ren–Willis Prop. 2.8(5)). -/
theorem operation_graft_connected_multiCircle {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    [ConnectedSpace B.surface.carrier] [ConnectedSpace G.surface.carrier]
    [Nonempty (LinkComponent (B.link i))]
    (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (hB : HasEvenExponents B) (hG_even : HasEvenExponents G) :
    ConnectedSpace D.surface.carrier ∧
      HasEvenExponents D ∧
      operation D D.label = operation B (Function.update B.label i (operation G G.label)) :=
  ⟨graft_connected_of_nonempty_seam graft hG,
    hasEvenExponents_graft graft hG hB hG_even,
    operation_graft graft hG hB hG_even⟩

/-! ### Empty-seam (0-circle) grafts -/

/-- When the seam link `B.link i` is empty, the sheets of `D` are the disjoint
union `Sheet B ⊕ Sheet G` (F l.1294–1306). -/
@[no_expose] def sheetEquivOfEmptySeam (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    [IsEmpty (LinkComponent (B.link i))] :
    Sheet B ⊕ Sheet G ≃ Sheet D :=
  let eQuot : Sheet B ⊕ Sheet G ≃ Quot (GraftRel B i G) :=
    { toFun := Quot.mk _
      invFun := Quot.lift id (by
        rintro (b | g) (b' | g') h
        · exact h.elim
        · obtain ⟨c, _, _⟩ := h
          exact IsEmpty.elim ‹IsEmpty (LinkComponent (B.link i))› c
        · exact h.elim
        · exact h.elim)
      left_inv := fun _ => rfl
      right_inv := fun q => Quot.inductionOn q fun _ => rfl }
  eQuot.trans (sheetQuotientEquiv graft hG)

/-- Grafting a closed filling into an empty input ball (`0`-circle seam)
composes the Lee operations (F l.1294–1306; Ren–Willis Prop. 2.8(5)). -/
theorem operation_graft_empty_seam {B D : BallFilling Label L} {i : Fin B.n}
    {G : BallFilling Label (B.link i)} {a : Fin D.n ≃ {j : Fin B.n // j ≠ i} ⊕ Fin G.n}
    [IsEmpty (LinkComponent (B.link i))]
    (graft : B.IsSubstAlong i G D a) (hG : G.IsInUnitBall)
    (hB : HasEvenExponents B) (hG_even : HasEvenExponents G) :
    Nonempty (Sheet B ⊕ Sheet G ≃ Sheet D) ∧
      operation D D.label = operation B (Function.update B.label i (operation G G.label)) :=
  ⟨⟨sheetEquivOfEmptySeam graft hG⟩, operation_graft graft hG hB hG_even⟩

end Corollaries

end ExoticS4.Movie.LeeFilling
