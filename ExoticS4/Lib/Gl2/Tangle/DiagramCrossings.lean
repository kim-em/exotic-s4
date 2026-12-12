/- The cube of a diagram indexed by its crossings (F l.1194–1198, 1281–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.DiagramDifferential
public import ExoticS4.Lib.Gl2.Tangle.KoszulReorder

/-!
# The cube of a diagram

A resolution of a diagram chooses a smoothing at each crossing. The differential changes one
smoothing. Its entry is the weight of the saddle at this crossing, with the sign of the degrees of
the crossings before it.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Diagram
open Equiv CategoryTheory
open scoped Classical

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*}

/-- The crossings of a diagram. -/
def Crossing {C : Type} : Diagram P k C → Type
  | .flat _ => Empty
  | .positive _ _ _ _ => Unit
  | .negative _ _ _ _ => Unit
  | .tensor D E => D.Crossing ⊕ E.Crossing
  | .reglue _ D => D.Crossing
  | .close _ D => D.Crossing

instance crossingFintype {C : Type} : (D : Diagram P k C) → Fintype D.Crossing
  | .flat _ => inferInstanceAs (Fintype Empty)
  | .positive _ _ _ _ => inferInstanceAs (Fintype Unit)
  | .negative _ _ _ _ => inferInstanceAs (Fintype Unit)
  | .tensor D E =>
    have := crossingFintype D
    have := crossingFintype E
    inferInstanceAs (Fintype (D.Crossing ⊕ E.Crossing))
  | .reglue _ D => crossingFintype D
  | .close _ D => crossingFintype D

/-- The order of the crossings in the tensor product. -/
def Before {C : Type} : (D : Diagram P k C) → D.Crossing → D.Crossing → Prop
  | .flat _ => fun _ _ => False
  | .positive _ _ _ _ => fun _ _ => False
  | .negative _ _ _ _ => fun _ _ => False
  | .tensor D E => Sum.Lex D.Before E.Before
  | .reglue _ D => D.Before
  | .close _ D => D.Before

private theorem lex_order {A B : Type} {r : A → A → Prop} {t : B → B → Prop}
    (hr : IsStrictTotalOrder A r) (ht : IsStrictTotalOrder B t) :
    IsStrictTotalOrder (A ⊕ B) (Sum.Lex r t) where
  trichotomous x y h h' := by
    rcases x with x | x <;> rcases y with y | y
    · exact congrArg _ (hr.trichotomous x y (fun g => h (.inl g)) fun g => h' (.inl g))
    · exact (h (.sep _ _)).elim
    · exact (h' (.sep _ _)).elim
    · exact congrArg _ (ht.trichotomous x y (fun g => h (.inr g)) fun g => h' (.inr g))
  irrefl x h := by
    rcases h with h | h
    · exact hr.irrefl _ h
    · exact ht.irrefl _ h
  trans x y z h h' := by
    rcases h with h | h | _ <;> rcases h' with h' | h' | _
    · exact .inl (hr.trans _ _ _ h h')
    · exact .sep _ _
    · exact .inr (ht.trans _ _ _ h h')
    · exact .sep _ _

instance before_order {C : Type} : (D : Diagram P k C) → IsStrictTotalOrder D.Crossing D.Before
  | .flat _ => inferInstanceAs (IsStrictTotalOrder Empty emptyRelation)
  | .positive _ _ _ _ => inferInstanceAs (IsStrictTotalOrder Unit emptyRelation)
  | .negative _ _ _ _ => inferInstanceAs (IsStrictTotalOrder Unit emptyRelation)
  | .tensor D E =>
    lex_order (before_order D) (before_order E)
  | .reglue _ D => before_order D
  | .close _ D => before_order D

/-- The two arcs at a crossing. -/
def pair {C : Type} : (D : Diagram P k C) → D.Crossing → D.smoothing.E × D.smoothing.E
  | .flat _ => Empty.elim
  | .positive _ a b _ => fun _ => (a, b)
  | .negative _ a b _ => fun _ => (a, b)
  | .tensor D E => Sum.elim (fun c => Prod.map Sum.inl Sum.inl (D.pair c))
      fun c => Prod.map Sum.inr Sum.inr (E.pair c)
  | .reglue _ D => D.pair
  | .close _ D => D.pair

/-- The degree of the first smoothing of a crossing. -/
def base {C : Type} : (D : Diagram P k C) → D.Crossing → ℤ
  | .flat _ => Empty.elim
  | .positive _ _ _ _ => fun _ => -1
  | .negative _ _ _ _ => fun _ => 0
  | .tensor D E => Sum.elim D.base E.base
  | .reglue _ D => D.base
  | .close _ D => D.base

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- A resolution is a choice of smoothing at each crossing. -/
def bits {C : Type} : (D : Diagram P k C) → D.complex.X.ι ≃ (D.Crossing → Bool)
  | .flat _ => Equiv.ofUnique Unit (Empty → Bool)
  | .positive _ _ _ _ => (Equiv.funUnique Unit Bool).symm
  | .negative _ _ _ _ => (Equiv.funUnique Unit Bool).symm
  | .tensor D E => (Equiv.prodCongr D.bits E.bits).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm
  | .reglue _ D => D.bits
  | .close _ D => D.bits

/-- The degrees of the chosen smoothings. -/
def degrees {C : Type} (D : Diagram P k C) (i : D.complex.X.ι) (c : D.Crossing) : ℤ :=
  D.base c + (D.bits i c).toInt

/-- The homological degree is the sum of the degrees at the crossings. -/
theorem deg_eq_sum {C : Type} : (D : Diagram P k C) → (i : D.complex.X.ι) →
    D.complex.deg i = ∑ c, D.degrees i c
  | .flat _, _ => (Finset.sum_empty (ι := Empty)).symm
  | .positive _ _ _ _, i => by
    refine Eq.trans ?_ (Fintype.sum_unique (ι := Unit) _).symm
    cases i <;> rfl
  | .negative _ _ _ _, i => by
    refine Eq.trans ?_ (Fintype.sum_unique (ι := Unit) _).symm
    cases i <;> rfl
  | .tensor D E, i => (congrArg₂ (· + ·) (D.deg_eq_sum i.1) (E.deg_eq_sum i.2)).trans
      (Fintype.sum_sum_type ((D.tensor E).degrees i)).symm
  | .reglue _ D, i => D.deg_eq_sum i
  | .close _ D, i => D.deg_eq_sum i

/-- The resolution `j` changes the first smoothing of `i` at the crossing `c` to the second. -/
def Raises {C : Type} (D : Diagram P k C) (i j : D.complex.X.ι) (c : D.Crossing) : Prop :=
  D.bits i c = false ∧ D.bits j c = true ∧ ∀ x, x ≠ c → D.bits j x = D.bits i x

/-- The entry of the differential at one crossing. -/
def term {C : Type} (D : Diagram P k C) (i j : D.complex.X.ι) (σ : D.smoothing.E → Bool)
    (c : D.Crossing) : R :=
  Web.chi (D.Raises i j c) * (((Koszul.edgeSign D.Before (D.degrees i) c : ℤˣ) : ℤ) : R) *
    saddleWeight P (D.pair c).1 (D.pair c).2 σ

private theorem raises_left {C C' : Type} (D : Diagram P k C) (E : Diagram P k C')
    (i j : (D.tensor E).complex.X.ι) (c : D.Crossing) :
    (D.tensor E).Raises i j (.inl c) ↔ i.2 = j.2 ∧ D.Raises i.1 j.1 c := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨E.bits.injective (funext fun x => (h₃ (.inr x) Sum.inr_ne_inl).symm), h₁, h₂,
      fun x hx => h₃ (.inl x) fun h => hx (Sum.inl_injective h)⟩
  · rintro ⟨h, h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, fun x hx => ?_⟩
    rcases x with x | x
    · exact h₃ x fun h => hx (congrArg _ h)
    · exact congrFun (congrArg E.bits h.symm) x

private theorem raises_right {C C' : Type} (D : Diagram P k C) (E : Diagram P k C')
    (i j : (D.tensor E).complex.X.ι) (c : E.Crossing) :
    (D.tensor E).Raises i j (.inr c) ↔ i.1 = j.1 ∧ E.Raises i.2 j.2 c := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨D.bits.injective (funext fun x => (h₃ (.inl x) Sum.inl_ne_inr).symm), h₁, h₂,
      fun x hx => h₃ (.inr x) fun h => hx (Sum.inr_injective h)⟩
  · rintro ⟨h, h₁, h₂, h₃⟩
    refine ⟨h₁, h₂, fun x hx => ?_⟩
    rcases x with x | x
    · exact congrFun (congrArg D.bits h.symm) x
    · exact h₃ x fun h => hx (congrArg _ h)

private theorem sign_left {A B : Type} [Fintype A] [Fintype B] (r : A → A → Prop)
    (t : B → B → Prop) (d : A ⊕ B → ℤ) (c : A) :
    Koszul.edgeSign (Sum.Lex r t) d (.inl c) = Koszul.edgeSign r (d ∘ Sum.inl) c := by
  simp [Koszul.edgeSign, Fintype.prod_sum_type]

private theorem sign_right {A B : Type} [Fintype A] [Fintype B] (r : A → A → Prop)
    (t : B → B → Prop) (d : A ⊕ B → ℤ) (c : B) :
    Koszul.edgeSign (Sum.Lex r t) d (.inr c) =
      (∑ x, d (.inl x)).negOnePow * Koszul.edgeSign t (d ∘ Sum.inr) c := by
  have h (s : Finset A) : (∑ x ∈ s, d (.inl x)).negOnePow = ∏ x ∈ s, (d (.inl x)).negOnePow := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, Int.negOnePow_add, ih]
  simp [Koszul.edgeSign, Fintype.prod_sum_type, h]

private theorem term_left {C C' : Type} (D : Diagram P k C) (E : Diagram P k C')
    (i j : (D.tensor E).complex.X.ι) (σ : (D.tensor E).smoothing.E → Bool) (c : D.Crossing) :
    (D.tensor E).term i j σ (.inl c) =
      Web.chi (i.2 = j.2) * D.term i.1 j.1 (σ ∘ Sum.inl) c := by
  have hs : Koszul.edgeSign (D.tensor E).Before ((D.tensor E).degrees i) (.inl c) =
      Koszul.edgeSign D.Before (D.degrees i.1) c := sign_left D.Before E.Before _ c
  unfold term
  rw [hs, Web.chi_congr (raises_left D E i j c), ← Web.chi_mul_chi, mul_assoc, mul_assoc, mul_assoc]
  rfl

private theorem term_right {C C' : Type} (D : Diagram P k C) (E : Diagram P k C')
    (i j : (D.tensor E).complex.X.ι) (σ : (D.tensor E).smoothing.E → Bool) (c : E.Crossing) :
    (D.tensor E).term i j σ (.inr c) = Web.chi (i.1 = j.1) *
      ((((D.complex.deg i.1).negOnePow : ℤ) : R) * E.term i.2 j.2 (σ ∘ Sum.inr) c) := by
  have hs : Koszul.edgeSign (D.tensor E).Before ((D.tensor E).degrees i) (.inr c) =
      (D.complex.deg i.1).negOnePow * Koszul.edgeSign E.Before (E.degrees i.2) c := by
    rw [D.deg_eq_sum]
    exact sign_right D.Before E.Before _ c
  have hw : saddleWeight P ((D.tensor E).pair (.inr c)).1 ((D.tensor E).pair (.inr c)).2 σ =
      saddleWeight P (E.pair c).1 (E.pair c).2 (σ ∘ Sum.inr) := rfl
  unfold term
  rw [hs, hw, Web.chi_congr (raises_right D E i j c), ← Web.chi_mul_chi]
  push_cast
  ring

omit [Invertible (2 : R)] in
private theorem crossing_term (i j : Bool) (w : R) :
    (match i, j with | false, true => w | _, _ => 0) = Web.chi (i = false ∧ j = true) * w := by
  cases i <;> cases j <;> simp [Web.chi]

private theorem unit_sign (d : Unit → ℤ) : Koszul.edgeSign (fun _ _ => False) d () = 1 := by
  simp [Koszul.edgeSign]

/-- The weights of the differential, as a sum over the crossings. -/
theorem weight_eq_sum {C : Type} : (D : Diagram P k C) → (i j : D.complex.X.ι) →
    (σ : D.smoothing.E → Bool) → D.weight i j σ = ∑ c, D.term i j σ c
  | .flat _, _, _, _ => (Finset.sum_empty (ι := Empty)).symm
  | .positive X a b h, i, j, σ => by
    refine Eq.trans ?_ (Fintype.sum_unique (ι := Unit) _).symm
    have hp : ((show Bool from i) = false ∧ (show Bool from j) = true) ↔
        (Diagram.positive X a b h).Raises i j () :=
      ⟨fun g => ⟨g.1, g.2, fun _ hx => (hx rfl).elim⟩, fun g => ⟨g.1, g.2.1⟩⟩
    have hw : (Diagram.positive X a b h).weight i j σ =
        Web.chi ((show Bool from i) = false ∧ (show Bool from j) = true) *
          saddleWeight P a b σ := by
      cases i <;> cases j
      · exact crossing_term false false (saddleWeight P a b σ)
      · exact crossing_term false true (saddleWeight P a b σ)
      · exact crossing_term true false (saddleWeight P a b σ)
      · exact crossing_term true true (saddleWeight P a b σ)
    have hs : Koszul.edgeSign (Diagram.positive X a b h).Before
        ((Diagram.positive X a b h).degrees i) () = 1 := unit_sign _
    change _ = (Diagram.positive X a b h).term i j σ ()
    rw [hw, term, hs, Web.chi_congr hp, Units.val_one, Int.cast_one, mul_one]
    rfl
  | .negative X a b h, i, j, σ => by
    refine Eq.trans ?_ (Fintype.sum_unique (ι := Unit) _).symm
    have hp : ((show Bool from i) = false ∧ (show Bool from j) = true) ↔
        (Diagram.negative X a b h).Raises i j () :=
      ⟨fun g => ⟨g.1, g.2, fun _ hx => (hx rfl).elim⟩, fun g => ⟨g.1, g.2.1⟩⟩
    have hw : (Diagram.negative X a b h).weight i j σ =
        Web.chi ((show Bool from i) = false ∧ (show Bool from j) = true) *
          saddleWeight P a b σ := by
      cases i <;> cases j
      · exact crossing_term false false (saddleWeight P a b σ)
      · exact crossing_term false true (saddleWeight P a b σ)
      · exact crossing_term true false (saddleWeight P a b σ)
      · exact crossing_term true true (saddleWeight P a b σ)
    have hs : Koszul.edgeSign (Diagram.negative X a b h).Before
        ((Diagram.negative X a b h).degrees i) () = 1 := unit_sign _
    change _ = (Diagram.negative X a b h).term i j σ ()
    rw [hw, term, hs, Web.chi_congr hp, Units.val_one, Int.cast_one, mul_one]
    rfl
  | .tensor D E, i, j, σ => by
    refine Eq.trans ?_ (Fintype.sum_sum_type ((D.tensor E).term i j σ)).symm
    refine Eq.trans ?_ (congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => term_left D E i j σ c)
      (Finset.sum_congr rfl fun c _ => term_right D E i j σ c)).symm
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← D.weight_eq_sum, ← E.weight_eq_sum]
    rfl
  | .reglue _ D, i, j, σ => D.weight_eq_sum i j σ
  | .close _ D, i, j, σ => D.weight_eq_sum i j σ

end ExoticS4.Gl2.Tangle.Diagram
