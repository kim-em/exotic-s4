/- Vertical composition of diagrams placed side by side (F l.1195–1196, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedRecut
public import ExoticS4.Lib.Gl2.Tangle.Movie.VerticalStack
import all ExoticS4.Lib.Gl2.Tangle.Movie.VerticalStack

/-!
# Interchange of vertical and horizontal composition

Composing two side-by-side pairs of diagrams vertically agrees with composing each side
separately, after a relabelling of arcs. The middle two diagrams change places, so the
differentials agree up to the Koszul sign.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Vertical
open CategoryTheory MovieTool Equiv
open scoped Web

variable {C C' : Type} (s : C → Bool) (t : C' → Bool)

section Web
variable {E F E' F' : Type} (W : Web C E) (V : Web C' F) (W' : Web C E') (V' : Web C' F')

/-- The two ways to compose four webs have the same arcs, successors and ends. -/
theorem web_interchange : (web (Sum.elim s t) (W.tensor V) (W'.tensor V')).relabel
    (sumSumSumComm E F E' F') = (web s W W').tensor (web t V V') := by
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
  · obtain ⟨x, rfl⟩ := (sumSumSumComm E F E' F').surjective x
    change sumSumSumComm E F E' F' ((web (Sum.elim s t) (W.tensor V) (W'.tensor V')).next
      ((sumSumSumComm E F E' F').symm (sumSumSumComm E F E' F' x))) = _
    rw [symm_apply_apply]
    rcases x with (p | p) | (p | p)
    · change _ = Sum.inl ((web s W W').next (.inl p))
      by_cases hp : p ∈ Set.range W.out
      · obtain ⟨c, rfl⟩ := hp
        rw [web_next_upper]
        exact congrArg _ (web_next_upper _ (W.tensor V) (W'.tensor V') (.inl c))
      · rw [web_next_inl _ _ _ _ hp, web_next_inl _ _ _ _ (by simpa [Web.tensor] using hp)]
        rfl
    · change _ = Sum.inr ((web t V V').next (.inl p))
      by_cases hp : p ∈ Set.range V.out
      · obtain ⟨c, rfl⟩ := hp
        rw [web_next_upper]
        exact congrArg _ (web_next_upper _ (W.tensor V) (W'.tensor V') (.inr c))
      · rw [web_next_inl _ _ _ _ hp, web_next_inl _ _ _ _ (by simpa [Web.tensor] using hp)]
        rfl
    · change _ = Sum.inl ((web s W W').next (.inr p))
      by_cases hp : p ∈ Set.range W'.out
      · obtain ⟨c, rfl⟩ := hp
        rw [web_next_lower]
        exact congrArg _ (web_next_lower _ (W.tensor V) (W'.tensor V') (.inl c))
      · rw [web_next_inr _ _ _ _ hp, web_next_inr _ _ _ _ (by simpa [Web.tensor] using hp)]
        rfl
    · change _ = Sum.inr ((web t V V').next (.inr p))
      by_cases hp : p ∈ Set.range V'.out
      · obtain ⟨c, rfl⟩ := hp
        rw [web_next_lower]
        exact congrArg _ (web_next_lower _ (W.tensor V) (W'.tensor V') (.inr c))
      · rw [web_next_inr _ _ _ _ hp, web_next_inr _ _ _ _ (by simpa [Web.tensor] using hp)]
        rfl
  · change sumSumSumComm E F E' F'
      ((web (Sum.elim s t) (W.tensor V) (W'.tensor V')).out c) = _
    rcases c with c | c
    · change _ = Sum.inl ((web s W W').out c)
      by_cases h : s c = true
      · rw [web_out_top _ _ _ h, web_out_top (Sum.elim s t) _ _ (c := .inl c) h]
        rfl
      · rw [web_out_bottom _ _ _ h, web_out_bottom (Sum.elim s t) _ _ (c := .inl c) h]
        rfl
    · change _ = Sum.inr ((web t V V').out c)
      by_cases h : t c = true
      · rw [web_out_top _ _ _ h, web_out_top (Sum.elim s t) _ _ (c := .inr c) h]
        rfl
      · rw [web_out_bottom _ _ _ h, web_out_bottom (Sum.elim s t) _ _ (c := .inr c) h]
        rfl

end Web

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- The interchange preserves the quantum shift. -/
theorem object_interchange (X : FoamCat P k C) (Y : FoamCat P k C') (X' : FoamCat P k C)
    (Y' : FoamCat P k C') :
    (object (Sum.elim s t) (FoamCat.tensorObj X Y) (FoamCat.tensorObj X' Y')).relabel
      (sumSumSumComm X.E Y.E X'.E Y'.E) =
      FoamCat.tensorObj (object s X X') (object t Y Y') := by
  simp only [object, FoamCat.tensorObj, FoamCat.relabel, web_interchange]
  congr 1
  ring

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The finite recut of one resolution exchanges the two middle families of arcs. -/
def interchangeTerm (X : FoamCat P k C) (Y : FoamCat P k C') (X' : FoamCat P k C)
    (Y' : FoamCat P k C') : FoamCat.WebRecut
      (object (Sum.elim s t) (FoamCat.tensorObj X Y) (FoamCat.tensorObj X' Y'))
      (FoamCat.tensorObj (object s X X') (object t Y Y')) :=
  (FoamCat.WebRecut.relabel _ (sumSumSumComm X.E Y.E X'.E Y'.E)).then
    (.identify (object_interchange s t X Y X' Y'))

private theorem units_smul_val {X Y : FoamCat P k C} (u : ℤˣ) (f : X ⟶ Y) (σ : X.E → Bool)
    (τ : Y.E → Bool) : (u • f).val σ τ = ((u : ℤ) : R) * f.val σ τ := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [Units.smul_def]

private theorem tensor_d_entry (D : Diagram P k C) (E : Diagram P k C')
    (p q : D.complex.X.ι × E.complex.X.ι)
    (σ : (D.complex.X.X p.1).E ⊕ (E.complex.X.X p.2).E → Bool)
    (τ : (D.complex.X.X q.1).E ⊕ (E.complex.X.X q.2).E → Bool) :
    entry (D.tensor E) (D.tensor E).complex.d p q σ τ =
      entry D D.complex.d p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          entry E (𝟙 _) p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) +
        entry D D.complex.sgn p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
          entry E E.complex.d p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) := rfl

private theorem tensor_id_entry (D : Diagram P k C) (E : Diagram P k C')
    (p q : D.complex.X.ι × E.complex.X.ι)
    (σ : (D.complex.X.X p.1).E ⊕ (E.complex.X.X p.2).E → Bool)
    (τ : (D.complex.X.X q.1).E ⊕ (E.complex.X.X q.2).E → Bool) :
    entry (D.tensor E) (𝟙 _) p q σ τ =
      entry D (𝟙 _) p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        entry E (𝟙 _) p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) := by
  have h := congrFun₂ (FoamCat.tensor.matMap_id D.complex.X E.complex.X) p q
  exact (congrArg (fun f => f.val σ τ) h).symm

private theorem tensor_sgn_entry (D : Diagram P k C) (E : Diagram P k C')
    (p q : D.complex.X.ι × E.complex.X.ι)
    (σ : (D.complex.X.X p.1).E ⊕ (E.complex.X.X p.2).E → Bool)
    (τ : (D.complex.X.X q.1).E ⊕ (E.complex.X.X q.2).E → Bool) :
    entry (D.tensor E) (D.tensor E).complex.sgn p q σ τ =
      entry D D.complex.sgn p.1 q.1 (σ ∘ Sum.inl) (τ ∘ Sum.inl) *
        entry E E.complex.sgn p.2 q.2 (σ ∘ Sum.inr) (τ ∘ Sum.inr) := by
  rw [sgn_entry, sgn_entry, sgn_entry, tensor_id_entry]
  have hd : (D.tensor E).complex.deg p = D.complex.deg p.1 + E.complex.deg p.2 := rfl
  rw [hd, Int.negOnePow_add]
  push_cast
  ring

private theorem id_entry_deg {D : Diagram P k C} {i j : D.complex.X.ι}
    {σ : (D.complex.X.X i).E → Bool} {τ : (D.complex.X.X j).E → Bool}
    (h : entry D (𝟙 _) i j σ τ ≠ 0) : D.complex.deg j = D.complex.deg i := by
  by_cases hij : i = j
  · rw [hij]
  · exact (h (by rw [entry, Mat_.id_apply_of_ne _ _ _ hij]; rfl)).elim

private theorem d_entry_deg {D : Diagram P k C} {i j : D.complex.X.ι}
    {σ : (D.complex.X.X i).E → Bool} {τ : (D.complex.X.X j).E → Bool}
    (h : entry D D.complex.d i j σ τ ≠ 0) : D.complex.deg j = D.complex.deg i + 1 :=
  D.complex.d_deg i j fun h0 => h (by rw [entry, h0]; rfl)

/-- The Koszul sign of exchanging the two middle diagrams. -/
def koszul (A : Diagram P k C) (B : Diagram P k C') (A' : Diagram P k C) (B' : Diagram P k C')
    (p : ((stack s A A').tensor (stack t B B')).complex.X.ι) : ℤˣ :=
  (B.complex.deg p.2.1 * A'.complex.deg p.1.2).negOnePow

omit [Invertible (2 : R)] in
private theorem mul_sign {x y : R} {m n m' n' l : ℤ}
    (h : x * y ≠ 0 → (m * n + m' * n').negOnePow = l.negOnePow) :
    x * y * ((((m * n).negOnePow * (m' * n').negOnePow : ℤˣ) : ℤ) : R) =
      ((l.negOnePow : ℤ) : R) * (x * y) := by
  by_cases h0 : x * y = 0
  · rw [h0, zero_mul, mul_zero]
  · rw [← Int.negOnePow_add, h h0, mul_comm]

omit [Invertible (2 : R)] in
private theorem negOnePow_sq (n : ℤ) : ((n.negOnePow : ℤ) : R) * ((n.negOnePow : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or n.negOnePow with h | h <;> rw [h] <;> simp

/-- The differentials agree on every state, up to the Koszul sign. -/
private theorem interchange_d (A : Diagram P k C) (B : Diagram P k C') (A' : Diagram P k C)
    (B' : Diagram P k C') (a a₁ : A.complex.X.ι) (b b₁ : B.complex.X.ι)
    (a' a₁' : A'.complex.X.ι) (b' b₁' : B'.complex.X.ι)
    (σ : ((A.complex.X.X a).E ⊕ (B.complex.X.X b).E) ⊕
      ((A'.complex.X.X a').E ⊕ (B'.complex.X.X b').E) → Bool)
    (τ : ((A.complex.X.X a₁).E ⊕ (B.complex.X.X b₁).E) ⊕
      ((A'.complex.X.X a₁').E ⊕ (B'.complex.X.X b₁').E) → Bool)
    (h : (web (Sum.elim s t) ((A.complex.X.X a).web.tensor (B.complex.X.X b).web)
      ((A'.complex.X.X a').web.tensor (B'.complex.X.X b').web)).Adm σ) :
    entry (stack (Sum.elim s t) (A.tensor B) (A'.tensor B')) (Cx.d _)
        ((a, b), (a', b')) ((a₁, b₁), (a₁', b₁')) σ τ =
      (((((B.complex.deg b * A'.complex.deg a').negOnePow *
        (B.complex.deg b₁ * A'.complex.deg a₁').negOnePow : ℤˣ) : ℤ)) : R) *
        entry ((stack s A A').tensor (stack t B B')) (Cx.d _)
          ((a, a'), (b, b')) ((a₁, a₁'), (b₁, b₁'))
          (σ ∘ (sumSumSumComm _ _ _ _).symm) (τ ∘ (sumSumSumComm _ _ _ _).symm) := by
  have h' : ((web s (A.complex.X.X a).web (A'.complex.X.X a').web).tensor
      (web t (B.complex.X.X b).web (B'.complex.X.X b').web)).Adm
        (σ ∘ (sumSumSumComm _ _ _ _).symm) := by
    rw [← web_interchange, Web.relabel_adm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id]
    exact h
  obtain ⟨h₁, h₂⟩ := Web.tensor_adm.mp h'
  refine (stack_d_entry _ (A.tensor B) (A'.tensor B') ((a, b), (a', b'))
    ((a₁, b₁), (a₁', b₁')) σ τ h).trans ?_
  rw [tensor_d_entry (stack s A A') (stack t B B')]
  dsimp only
  rw [tensor_d_entry A B, tensor_d_entry A' B', tensor_id_entry A' B', tensor_sgn_entry A B,
    stack_d_entry s A A' (a, a') (a₁, a₁') _ _ h₁, stack_sgn_entry s A A' (a, a') (a₁, a₁') _ _ h₁,
    stack_d_entry t B B' (b, b') (b₁, b₁') _ _ h₂, stack_id_entry t B B' (b, b') (b₁, b₁') _ _ h₂]
  dsimp only
  simp only [sgn_entry]
  change (entry A A.complex.d a a₁ (σ ∘ Sum.inl ∘ Sum.inl) (τ ∘ Sum.inl ∘ Sum.inl) *
      entry B (𝟙 _) b b₁ (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inl ∘ Sum.inr) +
      _ * entry A (𝟙 _) a a₁ (σ ∘ Sum.inl ∘ Sum.inl) (τ ∘ Sum.inl ∘ Sum.inl) *
      entry B B.complex.d b b₁ (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inl ∘ Sum.inr)) *
      (entry A' (𝟙 _) a' a₁' (σ ∘ Sum.inr ∘ Sum.inl) (τ ∘ Sum.inr ∘ Sum.inl) *
        entry B' (𝟙 _) b' b₁' (σ ∘ Sum.inr ∘ Sum.inr) (τ ∘ Sum.inr ∘ Sum.inr)) +
      (_ * entry A (𝟙 _) a a₁ (σ ∘ Sum.inl ∘ Sum.inl) (τ ∘ Sum.inl ∘ Sum.inl) *
        (_ * entry B (𝟙 _) b b₁ (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inl ∘ Sum.inr))) *
      (entry A' A'.complex.d a' a₁' (σ ∘ Sum.inr ∘ Sum.inl) (τ ∘ Sum.inr ∘ Sum.inl) *
        entry B' (𝟙 _) b' b₁' (σ ∘ Sum.inr ∘ Sum.inr) (τ ∘ Sum.inr ∘ Sum.inr) +
        _ * entry A' (𝟙 _) a' a₁' (σ ∘ Sum.inr ∘ Sum.inl) (τ ∘ Sum.inr ∘ Sum.inl) *
        entry B' B'.complex.d b' b₁' (σ ∘ Sum.inr ∘ Sum.inr) (τ ∘ Sum.inr ∘ Sum.inr)) =
    _ * ((entry A A.complex.d a a₁ (σ ∘ Sum.inl ∘ Sum.inl) (τ ∘ Sum.inl ∘ Sum.inl) *
        entry A' (𝟙 _) a' a₁' (σ ∘ Sum.inr ∘ Sum.inl) (τ ∘ Sum.inr ∘ Sum.inl) +
        _ * entry A (𝟙 _) a a₁ (σ ∘ Sum.inl ∘ Sum.inl) (τ ∘ Sum.inl ∘ Sum.inl) *
        entry A' A'.complex.d a' a₁' (σ ∘ Sum.inr ∘ Sum.inl) (τ ∘ Sum.inr ∘ Sum.inl)) *
      (entry B (𝟙 _) b b₁ (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inl ∘ Sum.inr) *
        entry B' (𝟙 _) b' b₁' (σ ∘ Sum.inr ∘ Sum.inr) (τ ∘ Sum.inr ∘ Sum.inr)) +
      (_ * entry A (𝟙 _) a a₁ (σ ∘ Sum.inl ∘ Sum.inl) (τ ∘ Sum.inl ∘ Sum.inl) *
        (_ * entry A' (𝟙 _) a' a₁' (σ ∘ Sum.inr ∘ Sum.inl) (τ ∘ Sum.inr ∘ Sum.inl))) *
      (entry B B.complex.d b b₁ (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inl ∘ Sum.inr) *
        entry B' (𝟙 _) b' b₁' (σ ∘ Sum.inr ∘ Sum.inr) (τ ∘ Sum.inr ∘ Sum.inr) +
        _ * entry B (𝟙 _) b b₁ (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inl ∘ Sum.inr) *
        entry B' B'.complex.d b' b₁' (σ ∘ Sum.inr ∘ Sum.inr) (τ ∘ Sum.inr ∘ Sum.inr)))
  have e₁ := mul_sign (x := entry B (𝟙 _) b b₁ (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inl ∘ Sum.inr))
    (y := entry A' (𝟙 _) a' a₁' (σ ∘ Sum.inr ∘ Sum.inl) (τ ∘ Sum.inr ∘ Sum.inl))
    (m := B.complex.deg b) (n := A'.complex.deg a') (m' := B.complex.deg b₁)
    (n' := A'.complex.deg a₁') (l := 0) fun hn => by
      rw [id_entry_deg (left_ne_zero_of_mul hn), id_entry_deg (right_ne_zero_of_mul hn),
        Int.negOnePow_even _ (Even.add_self _), Int.negOnePow_zero]
  have e₂ := mul_sign (x := entry B B.complex.d b b₁ (σ ∘ Sum.inl ∘ Sum.inr)
      (τ ∘ Sum.inl ∘ Sum.inr))
    (y := entry A' (𝟙 _) a' a₁' (σ ∘ Sum.inr ∘ Sum.inl) (τ ∘ Sum.inr ∘ Sum.inl))
    (m := B.complex.deg b) (n := A'.complex.deg a') (m' := B.complex.deg b₁)
    (n' := A'.complex.deg a₁') (l := A'.complex.deg a') fun hn => by
      rw [d_entry_deg (left_ne_zero_of_mul hn), id_entry_deg (right_ne_zero_of_mul hn), add_mul,
        one_mul, ← add_assoc, Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), one_mul]
  have e₃ := mul_sign (x := entry B (𝟙 _) b b₁ (σ ∘ Sum.inl ∘ Sum.inr) (τ ∘ Sum.inl ∘ Sum.inr))
    (y := entry A' A'.complex.d a' a₁' (σ ∘ Sum.inr ∘ Sum.inl) (τ ∘ Sum.inr ∘ Sum.inl))
    (m := B.complex.deg b) (n := A'.complex.deg a') (m' := B.complex.deg b₁)
    (n' := A'.complex.deg a₁') (l := B.complex.deg b) fun hn => by
      rw [id_entry_deg (left_ne_zero_of_mul hn), d_entry_deg (right_ne_zero_of_mul hn), mul_add,
        mul_one, ← add_assoc, Int.negOnePow_add, Int.negOnePow_even _ (Even.add_self _), one_mul]
  have e₄ := negOnePow_sq (R := R) (A'.complex.deg a')
  rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul] at e₁
  generalize entry A A.complex.d a a₁ _ _ = dA at *
  generalize entry A (𝟙 _) a a₁ _ _ = iA at *
  generalize entry B B.complex.d b b₁ _ _ = dB at *
  generalize entry B (𝟙 _) b b₁ _ _ = iB at *
  generalize entry A' A'.complex.d a' a₁' _ _ = dA' at *
  generalize entry A' (𝟙 _) a' a₁' _ _ = iA' at *
  generalize entry B' B'.complex.d b' b₁' _ _ = dB' at *
  generalize entry B' (𝟙 _) b' b₁' _ _ = iB' at *
  generalize (((A.complex.deg a).negOnePow : ℤ) : R) = pa at *
  generalize (((B.complex.deg b).negOnePow : ℤ) : R) = pb at *
  generalize (((A'.complex.deg a').negOnePow : ℤ) : R) = pa' at *
  linear_combination -(dA * iB' + pa * pb * pa' * iA * dB') * e₁ - pa * iA * iB' * e₃ -
    pa * pa' * iA * iB' * e₂ - pa * iA * dB * iA' * iB' * e₄

/-- The relabelling commutes with every edge of the two cubes, up to the Koszul sign
(F l.1272–1283). -/
theorem interchange_edge (A : Diagram P k C) (B : Diagram P k C') (A' : Diagram P k C)
    (B' : Diagram P k C') (a a₁ : A.complex.X.ι) (b b₁ : B.complex.X.ι)
    (a' a₁' : A'.complex.X.ι) (b' b₁' : B'.complex.X.ι) :
    (stack (Sum.elim s t) (A.tensor B) (A'.tensor B')).complex.d
        ((a, b), (a', b')) ((a₁, b₁), (a₁', b₁')) ≫
      (interchangeTerm s t (A.complex.X.X a₁) (B.complex.X.X b₁) (A'.complex.X.X a₁')
        (B'.complex.X.X b₁')).iso.hom =
    (interchangeTerm s t (A.complex.X.X a) (B.complex.X.X b) (A'.complex.X.X a')
        (B'.complex.X.X b')).iso.hom ≫
      (((stack s A A').tensor (stack t B B')).complex.changeSigns (koszul s t A B A' B')).d
        ((a, a'), (b, b')) ((a₁, a₁'), (b₁, b₁')) :=
  relabel_comm
    (X := object (Sum.elim s t) (FoamCat.tensorObj (A.complex.X.X a) (B.complex.X.X b))
      (FoamCat.tensorObj (A'.complex.X.X a') (B'.complex.X.X b')))
    (X' := object (Sum.elim s t) (FoamCat.tensorObj (A.complex.X.X a₁) (B.complex.X.X b₁))
      (FoamCat.tensorObj (A'.complex.X.X a₁') (B'.complex.X.X b₁')))
    (Y := FoamCat.tensorObj (object s (A.complex.X.X a) (A'.complex.X.X a'))
      (object t (B.complex.X.X b) (B'.complex.X.X b')))
    (Y' := FoamCat.tensorObj (object s (A.complex.X.X a₁) (A'.complex.X.X a₁'))
      (object t (B.complex.X.X b₁) (B'.complex.X.X b₁')))
    (sumSumSumComm _ _ _ _) (sumSumSumComm _ _ _ _) _ _ _ _
    (relabel_val _ (object_interchange s t _ _ _ _))
    (relabel_val _ (object_interchange s t _ _ _ _)) fun σ τ h =>
      (interchange_d s t A B A' B' a a₁ b b₁ a' a₁' b' b₁' σ τ h).trans (by
        rw [Cx.changeSigns_d]
        exact (units_smul_val _ _ _ _).symm)

/-- Vertical composition of side-by-side diagrams, with the Koszul sign on the resolutions. -/
def interchangeRecut (A : Diagram P k C) (B : Diagram P k C') (A' : Diagram P k C)
    (B' : Diagram P k C') :
    CubeRecut (stack (Sum.elim s t) (A.tensor B) (A'.tensor B')).complex
      (((stack s A A').tensor (stack t B B')).complex.changeSigns (koszul s t A B A' B')) where
  vertex := Equiv.prodProdProdComm A.complex.X.ι B.complex.X.ι A'.complex.X.ι B'.complex.X.ι
  term := fun ((a, b), (a', b')) => interchangeTerm s t (A.complex.X.X a) (B.complex.X.X b)
    (A'.complex.X.X a') (B'.complex.X.X b')
  degree := fun ((a, b), (a', b')) => add_add_add_comm (A.complex.deg a) (A'.complex.deg a')
    (B.complex.deg b) (B'.complex.deg b')
  edge := fun ((a, b), (a', b')) ((a₁, b₁), (a₁', b₁')) =>
    interchange_edge s t A B A' B' a a₁ b b₁ a' a₁' b' b₁'

/-- Vertical composition of side-by-side diagrams composes each side separately. -/
def interchange (A : Diagram P k C) (B : Diagram P k C') (A' : Diagram P k C)
    (B' : Diagram P k C') :
    (stack (Sum.elim s t) (A.tensor B) (A'.tensor B')).complex ≅
      ((stack s A A').tensor (stack t B B')).complex :=
  (interchangeRecut s t A B A' B').iso ≪≫ Cx.changeSignsIso _ _

end ExoticS4.Gl2.Tangle.Vertical
