module

public import ExoticS4.Lib.Annular.Normalization
public import ExoticS4.Lib.Gl2.BrundanStroppel.MixedSaddles
public import ExoticS4.Lib.Homological.Hochschild.TensorCoordinates

/-!
# Two consecutive saddles sharing a sheet

In the first such configuration, the middle cut is the adjacent matching on six
feet. The incoming and outgoing flips touch the central sheet (X 3987–3996).
The actual reduced product has coefficient one at the common oriented middle
weight.
-/

public noncomputable section

namespace ExoticS4.Gl2.BrundanStroppel.SixFoot

open CategoryTheory Equiv Hochschild

/-- The matching before the first flip. -/
def first : Matching 3 where
  σ := swap 0 3 * swap 1 2 * swap 4 5
  invol := by decide
  noFix := by decide
  noncrossing := by decide

/-- The middle cut has three adjacent cups. -/
def middle : Matching 3 where
  σ := swap 0 1 * swap 2 3 * swap 4 5
  invol := by decide
  noFix := by decide
  noncrossing := by decide

/-- The matching after flipping the right-hand pair. -/
def last : Matching 3 where
  σ := swap 0 1 * swap 2 5 * swap 3 4
  invol := by decide
  noFix := by decide
  noncrossing := by decide

/-- The second middle cut between the same two outer matchings. -/
def alternate : Matching 3 where
  σ := swap 0 5 * swap 1 2 * swap 3 4
  invol := by decide
  noFix := by decide
  noncrossing := by decide

theorem middle_ne_alternate : middle ≠ alternate := by
  intro he
  exact (show middle.σ 0 ≠ alternate.σ 0 by decide)
    (congrArg (fun a : Matching 3 => a.σ 0) he)

private def p₀ : Matching.Evens 3 := ⟨0, by decide⟩
private def p₂ : Matching.Evens 3 := ⟨2, by decide⟩
private def p₄ : Matching.Evens 3 := ⟨4, by decide⟩

private theorem first_transition : first.evenPerm middle = swap p₀ p₂ := by
  apply Equiv.ext
  intro i
  exact (show ∀ j : Matching.Evens 3,
    first.evenPerm middle j = swap p₀ p₂ j by decide) i

private theorem last_transition : middle.evenPerm last = swap p₂ p₄ := by
  apply Equiv.ext
  intro i
  exact (show ∀ j : Matching.Evens 3,
    middle.evenPerm last j = swap p₂ p₄ j by decide) i

private theorem different_transpositions : swap p₀ p₂ ≠ swap p₂ p₄ := by
  intro he
  exact (show swap p₀ p₂ p₀ ≠ swap p₂ p₄ p₀ by decide) (congrFun (congrArg DFunLike.coe he) p₀)

private theorem even_leftmost_of_middle_stable (a b : Matching 3)
    (h : ∀ i, circle a b (middle.σ i) = circle a b i) (c : Circle a b) :
    Even (leftmost a b c).val := by
  let i := leftmost a b c
  have hc : circle a b (middle.σ i) = c := (h i).trans (circle_leftmost a b c)
  have hlo := leftmost_le a b (middle.σ i)
  rw [hc] at hlo
  by_contra hn
  have hlt := (show ∀ j : Fin 6, ¬ Even j.val → middle.σ j < j by decide) i hn
  exact hlt.not_ge hlo

private theorem first_last_one_circle (i : Fin 6) : circle first last i = circle first last 0 := by
  have h₃ : circle first last 3 = circle first last 0 := by
    simpa only [show first.σ 0 = 3 by decide] using circle_left first last 0
  have h₄ : circle first last 4 = circle first last 3 := by
    simpa only [show last.σ 3 = 4 by decide] using circle_right first last 3
  have h₅ : circle first last 5 = circle first last 4 := by
    simpa only [show first.σ 4 = 5 by decide] using circle_left first last 4
  have h₂ : circle first last 2 = circle first last 5 := by
    simpa only [show last.σ 5 = 2 by decide] using circle_right first last 5
  have h₁ : circle first last 1 = circle first last 0 := by
    simpa only [show last.σ 0 = 1 by decide] using circle_right first last 0
  fin_cases i
  · rfl
  · exact h₁
  · exact h₂.trans (h₅.trans (h₄.trans h₃))
  · exact h₃
  · exact h₄.trans h₃
  · exact h₅.trans (h₄.trans h₃)

private theorem first_last_leftmost_zero (c : Circle first last) : leftmost first last c = 0 := by
  have hc := first_last_one_circle (leftmost first last c)
  rw [circle_leftmost] at hc
  exact le_antisymm (hc ▸ leftmost_le first last 0) (Fin.zero_le _)

private theorem undotted_weight_eq_middle (a b : Matching 3)
    (h : ∀ c : Circle a b, Even (leftmost a b c).val) :
    (orientCircles a b ∅).val = cupWeight middle := by
  apply Subtype.ext
  ext i
  rw [mem_orientCircles_empty, mem_cupWeight]
  have he := (show ∀ j : Fin 6, j < middle.σ j ↔ Even j.val by decide) i
  simp [he, h]

/-- The same middle weight orients all three undotted diagrams. -/
theorem oriented_middle_weights :
    (orientCircles first middle ∅).val = cupWeight middle ∧
    (orientCircles middle last ∅).val = cupWeight middle ∧
    (orientCircles first last ∅).val = cupWeight middle :=
  ⟨undotted_weight_eq_middle _ _ (even_leftmost_of_middle_stable _ _ (circle_right _ _)),
    undotted_weight_eq_middle _ _ (even_leftmost_of_middle_stable _ _ (circle_left _ _)),
    undotted_weight_eq_middle _ _ fun c => by rw [first_last_leftmost_zero]; decide⟩

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R} (hT : Transcendental k P.teeVal) (r : Matching 3)

/-- The shared sheet does not introduce a dot or scalar into the product. -/
theorem undotted_comp :
    cornerBasis r first middle hT (cornerDiagramEquiv (P := P) (k := k) r first middle ∅) ≫
      cornerBasis r middle last hT (cornerDiagramEquiv (P := P) (k := k) r middle last ∅) =
        cornerBasis r first last hT (cornerDiagramEquiv (P := P) (k := k) r first last ∅) :=
  cornerBasis_undotted_comp_of_swap_ne hT r first_transition last_transition
    (by decide) different_transpositions

/-- In the oriented matching basis the two input coefficients and the surviving
output coefficient all have the middle cut's weight. -/
theorem corner_middle_weights :
    ((cornerDiagramEquiv (P := P) (k := k) r first middle) ∅).val = cupWeight middle ∧
    ((cornerDiagramEquiv (P := P) (k := k) r middle last) ∅).val = cupWeight middle ∧
    ((cornerDiagramEquiv (P := P) (k := k) r first last) ∅).val = cupWeight middle := by
  simpa only [cornerDiagramEquiv_empty_weight] using oriented_middle_weights

/-- The product coefficient at the common middle label is one. The label itself
is identified in `corner_middle_weights`. -/
theorem common_middle_coefficient :
    (cornerBasis r first last hT).repr
      (cornerBasis r first middle hT (cornerDiagramEquiv (P := P) (k := k) r first middle ∅) ≫
        cornerBasis r middle last hT (cornerDiagramEquiv (P := P) (k := k) r middle last ∅))
      (cornerDiagramEquiv (P := P) (k := k) r first last ∅) = 1 := by
  rw [undotted_comp, Module.Basis.repr_self, Finsupp.single_eq_same]

private theorem alternate_first_transition : first.evenPerm alternate = swap p₀ p₄ := by
  apply Equiv.ext
  intro i
  exact (show ∀ j : Matching.Evens 3,
    first.evenPerm alternate j = swap p₀ p₄ j by decide) i

private theorem alternate_last_transition : alternate.evenPerm last = swap p₀ p₂ := by
  apply Equiv.ext
  intro i
  exact (show ∀ j : Matching.Evens 3,
    alternate.evenPerm last j = swap p₀ p₂ j by decide) i

private theorem alternate_different_transpositions : swap p₀ p₄ ≠ swap p₀ p₂ := by
  intro he
  exact (show swap p₀ p₄ p₀ ≠ swap p₀ p₂ p₀ by decide)
    (congrFun (congrArg DFunLike.coe he) p₀)

/-- The first internal face alone cannot distinguish the two different middle cuts
at six feet. The two pairs of distinct saddles have the same reduced product
(X 3997–4007). -/
theorem distinct_middle_same_product :
    cornerBasis r first middle hT (cornerDiagramEquiv (P := P) (k := k) r first middle ∅) ≫
      cornerBasis r middle last hT (cornerDiagramEquiv (P := P) (k := k) r middle last ∅) =
    cornerBasis r first alternate hT (cornerDiagramEquiv (P := P) (k := k) r first alternate ∅) ≫
      cornerBasis r alternate last hT (cornerDiagramEquiv (P := P) (k := k) r alternate last ∅) := by
  exact (undotted_comp hT r).trans
    (cornerBasis_undotted_comp_of_swap_ne hT r alternate_first_transition
      alternate_last_transition (by decide) alternate_different_transpositions).symm

private def saddleArrow {a b : Matching 3} {p q : Matching.Evens 3}
    (h : a.evenPerm b = swap p q) (hne : p ≠ q) :
    Arrow (Annular.matchingDisk hT r) a b where
  weight := 1
  val := Arc₀.dotted₀ hT (Matching.toArc P k r a) (Matching.toArc P k r b) ∅
  homogeneous := by
    change _ ∈ if (0 : ℤ) = 0 then Arc₀.homDeg hT _ _ 1 else ⊥
    rw [ite_eq_left rfl]
    exact Submodule.subset_span ⟨⟨∅, Arc₀.degree_empty_of_swap
      ((Matching.toArc_perm a b P k r).trans h) hne⟩, rfl⟩

private theorem saddleArrow_ne_zero {a b : Matching 3} {p q : Matching.Evens 3}
    (h : a.evenPerm b = swap p q) (hne : p ≠ q) : (saddleArrow hT r h hne).val ≠ 0 := by
  let a' := Matching.toArc P k r a
  let b' := Matching.toArc P k r b
  change Arc₀.dotted₀ hT a' b' ∅ ≠
    (0 : (Arc₀.reduce P k _).obj a' ⟶ (Arc₀.reduce P k _).obj b')
  simpa only [Arc₀.dotted₀Basis, Module.Basis.mk_apply] using
    (Arc₀.dotted₀Basis hT (Matching.toArc P k r a) (Matching.toArc P k r b)).ne_zero ∅

/-- The first-internal-face projection has a nonzero kernel in the six-foot complex,
with any common nonzero return path. The based words retain their identity coefficient
and differ in the first suspended slot (X 4001–4007). -/
theorem first_internal_face_collision
    (s : Path (Annular.matchingDisk hT r) last first) (hs : s.Nonzero) :
    ∃ x : Chains (Annular.matchingDisk hT r), x ≠ 0 ∧
      x ∈ degree (Annular.matchingDisk hT r) (-(↑(s.length + 2) : ℤ)) (↑(s.weight + 2)) ∧
      projectSlots (fun slots => (slots.take 2).map Prod.snd = [0, 2])
        (boundary (Annular.matchingDisk hT r) x) = 0 := by
  classical
  let C := Annular.matchingDisk hT r
  let g : Arrow C first first := ⟨0, C.id first, C.id_deg first⟩
  let f := saddleArrow hT r first_transition (by decide)
  let f' := saddleArrow hT r last_transition (by decide)
  let a := saddleArrow hT r alternate_first_transition (by decide)
  let a' := saddleArrow hT r alternate_last_transition (by decide)
  let w := cyclic C g (.cons f (Nat.zero_lt_succ 0) (.cons f' (Nat.zero_lt_succ 0) s))
  let v := cyclic C g (.cons a (Nat.zero_lt_succ 0) (.cons a' (Nat.zero_lt_succ 0) s))
  have hprod : f.comp f' = a.comp a' := by
    refine Hochschild.Arrow.ext (f := f.comp f') (g := a.comp a') rfl ?_
    change Arc₀.dotted₀ hT _ _ ∅ ≫ Arc₀.dotted₀ hT _ _ ∅ =
      Arc₀.dotted₀ hT _ _ ∅ ≫ Arc₀.dotted₀ hT _ _ ∅
    simpa only [cornerBasis_apply_diagramEquiv] using distinct_middle_same_product hT r
  have hg : g.val ≠ 0 := by
    let u := Matching.toArc P k r first
    change 𝟙 ((Arc₀.reduce P k _).obj u) ≠ 0
    rw [← Annular.dotted_empty_id hT u]
    simpa only [Arc₀.dotted₀Basis, Module.Basis.mk_apply] using
      (Arc₀.dotted₀Basis hT u u).ne_zero ∅
  have hw : tensor C w ≠ 0 :=
    tensor_ne_zero w hg ⟨saddleArrow_ne_zero hT r first_transition (by decide),
      saddleArrow_ne_zero hT r last_transition (by decide), hs⟩
  have hv : tensor C v ≠ 0 :=
    tensor_ne_zero v hg ⟨saddleArrow_ne_zero hT r alternate_first_transition (by decide),
      saddleArrow_ne_zero hT r alternate_last_transition (by decide), hs⟩
  have hslots : w.slots ≠ v.slots := by
    intro he
    have hm := congrArg (fun l : List (C.Obj × ℕ) => (l[1]?).map Prod.fst) he
    exact middle_ne_alternate (Option.some.inj hm)
  refine ⟨tensor C w - tensor C v, ?_, ?_, ?_⟩
  · intro he
    have hz : (1 : k) • tensor C w + (-1 : k) • tensor C v = 0 := by
      simpa only [one_smul, neg_smul, sub_eq_add_neg] using he
    exact one_ne_zero (smul_tensor_add_eq_zero hslots hw hv hz).1
  · have hd : w.degree = (-(↑(s.length + 2) : ℤ), (↑(s.weight + 2) : ℤ)) := by
      change (-(↑(s.length + 1 + 1) : ℤ), (↑(0 + (1 + (1 + s.weight))) : ℤ)) = _
      congr 1
      omega
    have hvd : v.degree = w.degree := rfl
    exact Submodule.sub_mem _
      (by simpa only [hd] using tensor_mem_degree w)
      (by simpa only [hvd, hd] using tensor_mem_degree v)
  · have hcons (u v : Arrow C first last) (he : u = v) (hu : 0 < u.weight) (hv : 0 < v.weight) :
        Path.cons u hu s = Path.cons v hv s := by
      subst v
      rfl
    rw [map_sub, map_sub, first_internal_face g rfl f rfl f' rfl s,
      first_internal_face g rfl a rfl a' rfl s]
    exact sub_eq_zero.2 (congrArg (fun p => -tensor C (cyclic C g p)) (hcons _ _ hprod (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 1)))

/-- The first-internal-face projection of the outgoing boundary is already
noninjective in maximal length four at six feet (X 4001–4007). -/
theorem first_internal_face_collision_length_four :
    ∃ x : Chains (Annular.matchingDisk hT r), x ≠ 0 ∧
      x ∈ degree (Annular.matchingDisk hT r) (-4) 4 ∧
      projectSlots (fun slots => (slots.take 2).map Prod.snd = [0, 2])
        (boundary (Annular.matchingDisk hT r) x) = 0 := by
  have h₁ : last.evenPerm middle = swap p₂ p₄ := by
    apply Equiv.ext
    intro i
    exact (show ∀ j : Matching.Evens 3,
      last.evenPerm middle j = swap p₂ p₄ j by decide) i
  have h₂ : middle.evenPerm first = swap p₀ p₂ := by
    apply Equiv.ext
    intro i
    exact (show ∀ j : Matching.Evens 3,
      middle.evenPerm first j = swap p₀ p₂ j by decide) i
  let f := saddleArrow hT r h₁ (by decide)
  let g := saddleArrow hT r h₂ (by decide)
  let s : Path (Annular.matchingDisk hT r) last first :=
    Path.cons f (Nat.zero_lt_succ 0) (Path.cons g (Nat.zero_lt_succ 0)
      (Path.nil (C := Annular.matchingDisk hT r) first))
  have hs : s.Nonzero :=
    ⟨saddleArrow_ne_zero hT r h₁ (by decide), saddleArrow_ne_zero hT r h₂ (by decide), trivial⟩
  exact first_internal_face_collision hT r s hs

end ExoticS4.Gl2.BrundanStroppel.SixFoot
