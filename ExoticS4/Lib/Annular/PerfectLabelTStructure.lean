module

public import ExoticS4.Lib.Annular.SortLabelTowers
public import ExoticS4.Lib.Annular.TruncationRetract
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

/-!
# The bounded t-structure on a perfectly generated label category

The halves are retracts of finite extensions of cells on their respective
sides of the cut. Negative Homs give orthogonality, the degree-zero Schur
test sorts towers, and splitting the induced truncation idempotent handles
an arbitrary perfect summand (X 4202–4204, 4214–4220).
-/

public section

namespace ExoticS4.Annular

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty CategoryTheory.Triangulated
open scoped ZeroObject

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {ι : Type*} (S : ι → C)

/-- Finite extensions of the allowed cohomological shifts of internally
shifted labels, closed under isomorphism. -/
inductive LabelExtensions (p : ℤ → Prop) : C → Prop where
  | zero {X} (h : IsZero X) : LabelExtensions p X
  | cell (a : ι) (n : ℤ) (h : p n) : LabelExtensions p ((S a)⟦n⟧)
  | iso {X Y} (e : X ≅ Y) : LabelExtensions p X → LabelExtensions p Y
  | ext (T : Triangle C) (hT : T ∈ distTriang C) :
      LabelExtensions p T.obj₁ → LabelExtensions p T.obj₃ → LabelExtensions p T.obj₂

variable {S} {p q : ℤ → Prop}

private theorem extensions_mono (pq : ∀ n, p n → q n) {X} (h : LabelExtensions S p X) :
    LabelExtensions S q X := by
  induction h with
  | zero h => exact .zero h
  | cell a n h => exact .cell a n (pq n h)
  | iso e _ ih => exact .iso e ih
  | ext T hT _ _ h₁ h₃ => exact .ext T hT h₁ h₃

private theorem extensions_shift (m : ℤ) (pq : ∀ n, p n → q (n + m))
    {X} (h : LabelExtensions S p X) : LabelExtensions S q (X⟦m⟧) := by
  induction h with
  | zero h => exact .zero ((shiftFunctor C m).map_isZero h)
  | cell a n h => exact .iso ((shiftFunctorAdd C n m).app (S a)) (.cell a _ (pq n h))
  | iso e _ ih => exact .iso ((shiftFunctor C m).mapIso e) ih
  | ext T hT _ _ h₁ h₃ =>
    exact .ext ((Triangle.shiftFunctor C m).obj T) (Triangle.shift_distinguished T hT m) h₁ h₃

private theorem extensions_of_tower {X} {n : ℕ} (h : (ShiftCell S p).extensionProductIter n X) :
    LabelExtensions S p X := by
  induction n generalizing X with
  | zero => exact h.elim LabelExtensions.zero fun ⟨a, t, ht, e⟩ => e ▸ .cell a t ht
  | succ n ih =>
    rw [extensionProductIter_succ] at h
    obtain ⟨_, _, i, j, e, ht, ha, hb⟩ := h
    exact .ext (.mk i j e) ht
      (ha.elim LabelExtensions.zero fun ⟨a, t, ht, eqn⟩ => eqn ▸ .cell a t ht) (ih hb)

private theorem extensions_right {Y X : C} (h : LabelExtensions S p X)
    (v : ∀ a n, p n → ∀ f : (S a)⟦n⟧ ⟶ Y, f = 0) (f : X ⟶ Y) : f = 0 := by
  induction h with
  | zero h => exact h.eq_of_src _ _
  | cell a n h => exact v a n h f
  | iso e _ ih => exact (cancel_epi e.hom).1 ((ih _).trans comp_zero.symm)
  | ext T ht _ _ ih₁ ih₃ =>
    obtain ⟨g, hg⟩ := T.yoneda_exact₂ ht f (ih₁ _)
    simpa [ih₃ g] using hg

variable (neg : ∀ a b (n : ℤ), n < 0 → ∀ f : S a ⟶ (S b)⟦n⟧, f = 0)

omit [HasZeroObject C] [Pretriangulated C] in
include neg in
private theorem cell_orthogonal (a b : ι) {i j : ℤ} (lt : j < i)
    (f : (S a)⟦i⟧ ⟶ (S b)⟦j⟧) : f = 0 := by
  let F := shiftFunctor C (-i)
  let u := (shiftFunctorCompIsoId C i (-i) (add_neg_cancel i)).app (S a)
  let v := ((shiftFunctorAdd C j (-i)).app (S b)).symm
  have h := neg a b (j + -i) (by omega) (u.inv ≫ F.map f ≫ v.hom)
  exact F.map_injective (by simpa using congrArg (fun g => u.hom ≫ g ≫ v.inv) h)

include neg in
private theorem extensions_orthogonal {X Y} (hx : LabelExtensions S p X)
    (hy : LabelExtensions S q Y) (order : ∀ i j, p i → q j → j < i) (f : X ⟶ Y) : f = 0 := by
  induction hy with
  | zero h => exact h.eq_of_tgt _ _
  | cell b j hj =>
    exact extensions_right hx (fun a i hi => cell_orthogonal neg a b (order i j hi hj)) f
  | iso e _ ih => exact (cancel_mono e.inv).1 ((ih _).trans zero_comp.symm)
  | ext T ht _ _ ih₁ ih₃ =>
    obtain ⟨g, hg⟩ := T.coyoneda_exact₂ ht f (ih₃ _)
    simpa [ih₁ g] using hg

/-- A perfect object is a summand of a finite tower of shifted labels.
This condition quantifies over the actual objects of the triangulated category. -/
def PerfectLabelGeneration (S : ι → C) : Prop :=
  ∀ X : C, ∃ Y n, (ShiftCell S (fun _ => True)).extensionProductIter n Y ∧ Nonempty (Retract X Y)

private theorem tower_of_extensions [IsTriangulated C] {X} (h : LabelExtensions S p X) :
    ∃ n, (ShiftCell S p).extensionProductIter n X := by
  let P := ShiftCell S p
  induction h with
  | zero hz => exact ⟨0, Or.inl hz⟩
  | cell a t ht => exact ⟨0, Or.inr ⟨a, t, ht, rfl⟩⟩
  | iso e _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [extensionProductIter_succ]
    exact (P.extensionProduct (P.extensionProductIter n)).prop_of_iso e
      (le_extensionProduct_right P _ hn)
  | ext T ht _ _ ih₁ ih₃ =>
    obtain ⟨n, hn⟩ := ih₁
    obtain ⟨m, hm⟩ := ih₃
    refine ⟨(n + 1) + m, ?_⟩
    rw [extensionProductIter_add _ (n' := n) rfl]
    exact ⟨_, _, T.mor₁, T.mor₂, T.mor₃, ht, hn, hm⟩

/-- Classical (thick) generation in the actual triangulated category
gives the finite perfect presentations needed for sorting (X 3931–3933,
4214). This also applies when each generating power lies in the thick
thick subcategory generated by the irreducibles via its ordinary composition series. -/
theorem perfectGeneration_of_classical [IsTriangulated C] (G : ObjectProperty C)
    (gen : G.IsClassicalTriangulatedGenerator) (h : G ≤ (ofObj S).triangEnvelope) :
    PerfectLabelGeneration S := by
  let E : ObjectProperty C := LabelExtensions S (fun _ => True)
  let P := E.retractClosure
  let : P.IsTriangulated :=
    { exists_zero := ⟨0, isZero_zero C, E.le_retractClosure _ (.zero (isZero_zero C))⟩
      isStableUnderShiftBy n := ⟨fun X ⟨Y, hy, ⟨r⟩⟩ =>
        ⟨_, extensions_shift n (fun _ _ => trivial) hy, ⟨r.map _⟩⟩⟩
      ext₂' T ht h₁ h₃ := by
        obtain ⟨Z, ⟨A, B, i, q, d, hd, ha, hb⟩, r⟩ :=
          extensionProduct_retractClosure_retractClosure_le E E T.obj₂
            ⟨_, _, T.mor₁, T.mor₂, T.mor₃, ht, h₁, h₃⟩
        exact P.le_isoClosure _ ⟨Z, .ext (.mk i q d) hd ha hb, r⟩ }
  have labels : ofObj S ≤ P := (ofObj_le_iff ..).2 fun a =>
    E.le_retractClosure _ (.iso ((shiftFunctorZero C ℤ).app (S a)) (.cell a 0 trivial))
  have all : (⊤ : ObjectProperty C) ≤ P :=
    gen ▸ (G.triangEnvelope_le_iff.mpr (h.trans ((ofObj S).triangEnvelope_le_iff.mpr labels)))
  intro X
  obtain ⟨Y, hy, r⟩ := all X trivial
  obtain ⟨n, hn⟩ := tower_of_extensions hy
  exact ⟨Y, n, hn, r⟩

variable (S) (schur : ∀ a b (f : S a ⟶ S b), f ≠ 0 → IsIso f)
  [IsTriangulated C] [IsIdempotentComplete C] (gen : PerfectLabelGeneration S)

/-- The perverse t-structure given the two Hom tests and perfect generation.
No t-structure or cohomology functor is assumed (X 4214–4220). -/
def perfectLabelTStructure : TStructure C where
  le n := ObjectProperty.retractClosure (LabelExtensions S (fun t => -n ≤ t))
  ge n := ObjectProperty.retractClosure (LabelExtensions S (fun t => t ≤ -n))
  le_shift n a n' h _ := fun ⟨Y, hy, ⟨r⟩⟩ =>
    ⟨_, extensions_shift (p := fun t => -n ≤ t) (q := fun t => -n' ≤ t) a
      (fun _ h' => by omega) hy, ⟨r.map _⟩⟩
  ge_shift n a n' h _ := fun ⟨Y, hy, ⟨r⟩⟩ =>
    ⟨_, extensions_shift (p := fun t => t ≤ -n) (q := fun t => t ≤ -n') a
      (fun _ h' => by omega) hy, ⟨r.map _⟩⟩
  le_zero_le _ := fun ⟨Y, h, r⟩ => ⟨Y, extensions_mono (fun _ h' => by dsimp at h' ⊢; omega) h, r⟩
  ge_one_le _ := fun ⟨Y, h, r⟩ => ⟨Y, extensions_mono (fun _ h' => by dsimp at h' ⊢; omega) h, r⟩
  zero' {X Y} f := fun ⟨_, hx, ⟨r⟩⟩ ⟨_, hy, ⟨s⟩⟩ => by
    have h := extensions_orthogonal neg hx hy (fun _ _ h₁ h₂ => by dsimp at h₁ h₂; omega)
      (r.r ≫ f ≫ s.i)
    simpa using congrArg (fun g => r.i ≫ g ≫ s.r) h
  exists_triangle_zero_one X := by
    let P := ShiftCell S (fun t => t ≤ -(1 : ℤ))
    let Q := ShiftCell S (fun t => -(0 : ℤ) ≤ t)
    have cells : ShiftCell S (fun _ => True) ≤ P ⊔ Q := by
      rintro _ (hz | ⟨a, t, _, rfl⟩)
      · exact Or.inl (Or.inl hz)
      · by_cases h : t ≤ -1
        · exact Or.inl (Or.inr ⟨a, t, h, rfl⟩)
        · exact Or.inr (Or.inr ⟨a, t, by omega, rfl⟩)
    obtain ⟨W, n, hw, ⟨r⟩⟩ := gen X
    have move : P.extensionProduct Q ≤ Q.extensionProduct P := exchange_cells
      (fun {_ _} => shiftCell_crossing neg schur (p := fun t => t ≤ -1) (q := fun t => -0 ≤ t)
        (fun i j hi hj => by dsimp at hi hj; omega))
    obtain ⟨L, H, i, p, e, ht, hl, hh⟩ := sort_tower_at_cut move n W
      (monotone_extensionProductIter cells n W hw)
    have low := extensions_of_tower hl
    have high := extensions_of_tower hh
    have order (i j : ℤ) (hi : -0 ≤ i) (hj : j ≤ -1) : j < i := by omega
    have next := extensions_shift (q := fun t => -0 ≤ t) 1 (fun _ h => by dsimp at h ⊢; omega) low
    obtain ⟨L', H', s, t, j, q, d, hd⟩ := retract_truncation ht r
      (extensions_orthogonal neg low high order) (extensions_orthogonal neg next high order)
    exact ⟨L', H', ⟨L, low, ⟨s⟩⟩, ⟨H, high, ⟨t⟩⟩, j, q, d, hd⟩

omit [IsTriangulated C] [IsIdempotentComplete C] in
private theorem extension_bounds {X} (h : LabelExtensions S (fun _ => True) X) :
    ∃ l u : ℤ, LabelExtensions S (fun t => l ≤ t) X ∧ LabelExtensions S (fun t => t ≤ u) X := by
  induction h with
  | zero hz => exact ⟨0, 0, .zero hz, .zero hz⟩
  | cell a n _ => exact ⟨n, n, .cell a n le_rfl, .cell a n le_rfl⟩
  | iso e _ ih => obtain ⟨l, u, hl, hu⟩ := ih; exact ⟨l, u, .iso e hl, .iso e hu⟩
  | ext T ht _ _ ih₁ ih₃ =>
    obtain ⟨l, u, hl, hu⟩ := ih₁
    obtain ⟨l', u', hl', hu'⟩ := ih₃
    exact ⟨min l l', max u u', .ext T ht (extensions_mono (fun _ => le_trans (min_le_left ..)) hl)
      (extensions_mono (fun _ => le_trans (min_le_right ..)) hl'), .ext T ht
      (extensions_mono (fun _ h => h.trans (le_max_left ..)) hu)
      (extensions_mono (fun _ h => h.trans (le_max_right ..)) hu')⟩

/-- Each perfect object lies between finite perverse bounds, including
retracts without a chosen filtration on the summand (X 4219–4220). -/
theorem perfectLabelTStructure_bounded (X : C) :
    (perfectLabelTStructure S neg schur gen).bounded X := by
  obtain ⟨Y, n, hy, r⟩ := gen X
  obtain ⟨l, u, hl, hu⟩ := extension_bounds S (extensions_of_tower hy)
  exact ⟨⟨-u, ⟨Y, by simpa using hu, r⟩⟩, ⟨-l, ⟨Y, by simpa using hl, r⟩⟩⟩

/-- The heart consists precisely of summands of finite unshifted extension
towers. Orthogonality factors the retraction through the zero-shift quotient
of a sorted tower (X 4219–4220). -/
theorem perfectLabelTStructure_heart :
    (perfectLabelTStructure S neg schur gen).heart =
      ObjectProperty.retractClosure (LabelExtensions S (· = 0)) := by
  ext X
  constructor
  · rintro ⟨⟨W, hw, ⟨r⟩⟩, ⟨Y, hy, ⟨s⟩⟩⟩
    let P := ShiftCell S (· = 0)
    let Q := ShiftCell S (0 < ·)
    obtain ⟨n, hn⟩ := tower_of_extensions hw
    have cells : ShiftCell S (fun t => -(0 : ℤ) ≤ t) ≤ P ⊔ Q := by
      rintro _ (hz | ⟨a, t, ht, rfl⟩)
      · exact Or.inl (Or.inl hz)
      · rcases eq_or_lt_of_le ht with e | h
        · exact Or.inl (Or.inr ⟨a, t, by omega, rfl⟩)
        · exact Or.inr (Or.inr ⟨a, t, h, rfl⟩)
    have move : P.extensionProduct Q ≤ Q.extensionProduct P :=
      exchange_cells (fun {_ _} => shiftCell_crossing neg schur (p := (· = 0)) (q := (0 < ·))
        (fun i j hi hj => hi ▸ hj))
    obtain ⟨A, B, i, p, d, ht, ha, hb⟩ := sort_tower_at_cut move n W
      (monotone_extensionProductIter cells n W hn)
    have hz := extensions_orthogonal neg (extensions_of_tower ha) hy
      (fun _ _ hi hj => by dsimp at hi hj; omega) (i ≫ r.r ≫ s.i)
    have hz' : i ≫ r.r = 0 := by simpa using congrArg (· ≫ s.r) hz
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ ht r.r hz'
    change r.r = p ≫ g at hg
    exact ⟨B, extensions_of_tower hb, ⟨r.i ≫ p, g, by rw [Category.assoc, ← hg, r.retract]⟩⟩
  · rintro ⟨Y, hy, r⟩
    exact ⟨⟨Y, extensions_mono (fun _ h => by dsimp at h ⊢; omega) hy, r⟩,
      ⟨Y, extensions_mono (fun _ h => by dsimp at h ⊢; omega) hy, r⟩⟩

/-- Each proposed internally shifted simple is an object of the constructed
heart (X 4202–4204), with no further heart-membership assumption. -/
theorem perfectLabelTStructure_label (a : ι) :
    (perfectLabelTStructure S neg schur gen).heart (S a) := by
  rw [perfectLabelTStructure_heart]
  exact ObjectProperty.le_retractClosure (LabelExtensions S (· = 0)) _
    (.iso ((shiftFunctorZero C ℤ).app (S a)) (.cell a 0 rfl))

end ExoticS4.Annular
