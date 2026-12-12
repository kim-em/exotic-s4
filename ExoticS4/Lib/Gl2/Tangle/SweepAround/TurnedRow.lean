/- The RIII moves of the sweep at the positions where the ends are exchanged. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ReverseSign
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SignedAgreement
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.TurnThree

/-!
# The RIII moves where the ends at the top and bottom are exchanged

The orientations of the strands alternate along the row of external crossings (MWW lines 446–495).
At every second position the three strands of an RIII move have the sides opposite to `localTop`.
After a turn by 180 degrees the move goes from `121` to `212`. Its front and back maps agree in
equal external degree, with the signs of the turnbacks at every second crossing (MWW
Proposition 3.13).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical ReidemeisterThree Movie.MM6 Movie.MM10
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C S : Type} [Fintype S] [DecidableEq S]

/-- The sides of the ends at the turned positions. -/
def turnedSides (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) : C → Bool :=
  Sum.elim (fun c => !localTop c) t ∘ e

/-- Three neighbouring crossings beside parallel strands, at a turned position. -/
def turnedWord (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (w p q r : Bool) : Diagram P k C :=
  Vertical.stack (turnedSides e t) (Vertical.stack (turnedSides e t)
    (threeSite e w p) (threeSite e (!w) q)) (threeSite e w r)

section Stack
variable (e : C ≃ Fin 3 ⊕ S) (t : S → Bool)

/-- At a turned position, three diagrams beside parallel strands form a placed stack in the opposite
order. -/
def turnedStack (A₁ A₂ A₃ : Diagram P k (Fin 3)) :
    (Vertical.stack (turnedSides e t) (Vertical.stack (turnedSides e t)
      (beside e A₁) (beside e A₂)) (beside e A₃)).complex ≅
      ((siteContext e).plug (ReidemeisterThree.stack (ReidemeisterThree.stack A₃ A₂) A₁)).complex :=
  besideStackThree e (fun c => !localTop c) t A₁ A₂ A₃ ≪≫ (siteContext e).mapIso
    (X := Vertical.stack (fun c => !localTop c) (Vertical.stack (fun c => !localTop c) A₁ A₂) A₃)
    (Y := ReidemeisterThree.stack (ReidemeisterThree.stack A₃ A₂) A₁)
    ((turnThree localTop A₁ A₂ A₃).symm ≪≫ stacksIso boundary_localTop A₃ A₂ A₁)

/-- The change of cuts at a turned position has the same entries at matched resolutions. -/
theorem turnedStack_sameEntries {A₁ A₂ A₃ A₁' A₂' A₃' : Diagram P k (Fin 3)} (a₁ : A₁.Match A₁')
    (a₂ : A₂.Match A₂') (a₃ : A₃.Match A₃') (h₁ : a₁.SameParity) (h₂ : a₂.SameParity)
    (h₃ : a₃.SameParity) :
    SameEntries (stackMatch (turnedSides e t) (stackMatch (turnedSides e t) (besideMatch e a₁)
        (besideMatch e a₂)) (besideMatch e a₃))
      ((siteContextMatch e).plug (threeMatch (threeMatch a₃ a₂) a₁))
      (turnedStack e t A₁ A₂ A₃).hom.f (turnedStack e t A₁' A₂' A₃').hom.f := by
  have e₁ := besideStackThree_sameEntries e (fun c => !localTop c) t a₁ a₂ a₃ h₂ h₃
  have e₂ := (turnThree_sameEntries localTop a₁ a₂ a₃ h₁ h₂ h₃).inv
  have e₃ := stacksIso_sameEntries boundary_localTop a₃ a₂ a₁
  exact e₁.comp (SameEntries.map (φ := (turnThree localTop A₁ A₂ A₃).inv ≫
    (stacksIso boundary_localTop A₃ A₂ A₁).hom) (φ' := (turnThree localTop A₁' A₂' A₃').inv ≫
      (stacksIso boundary_localTop A₃' A₂' A₁').hom) (e₂.comp e₃) (siteContextMatch e))

/-- The change of cuts at a turned position keeps the resolution of each diagram. -/
theorem turnedStack_preserves (A₁ A₂ A₃ : Diagram P k (Fin 3)) :
    Preserves (fun i : ((A₁.complex.X.ι × Unit) × (A₂.complex.X.ι × Unit)) ×
        (A₃.complex.X.ι × Unit) => ((i.2.1, i.1.2.1), i.1.1.1))
      (fun i : ((A₃.complex.X.ι × A₂.complex.X.ι) × A₁.complex.X.ι) × Unit => i.1)
      (turnedStack e t A₁ A₂ A₃).hom.f := by
  let g (i : (A₁.complex.X.ι × A₂.complex.X.ι) × A₃.complex.X.ι) :
    (A₃.complex.X.ι × A₂.complex.X.ι) × A₁.complex.X.ι := ((i.2, i.1.2), i.1.1)
  have h₁ := besideStackThree_preserves e (fun c => !localTop c) t A₁ A₂ A₃ g
  have h₂ := (turnThree_preserves localTop A₁ A₂ A₃ g).inverse
    (congrArg Cx.Hom.f (turnThree localTop A₁ A₂ A₃).hom_inv_id)
    (congrArg Cx.Hom.f (turnThree localTop A₁ A₂ A₃).inv_hom_id)
  have h₃ := stacksIso_preserves boundary_localTop A₃ A₂ A₁ id
  exact h₁.comp (preserves_localState (φ := (turnThree localTop A₁ A₂ A₃).inv ≫
    (stacksIso boundary_localTop A₃ A₂ A₁).hom) (h₂.comp h₃) (siteContext e))

end Stack

/-- Before the move, the crossings at a turned position form a placed word `121`. -/
def turnedSourceIso (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (s r : Bool) :
    (turnedWord (P := P) (k := k) e t true s s r).complex ≅
      ((siteContext e).plug (signedWord true r s s)).complex :=
  turnedStack e t (braidCrossing true s) (braidCrossing false s) (braidCrossing true r)

/-- After the move, the crossings at a turned position form a placed word `212`. -/
def turnedTargetIso (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (s r : Bool) :
    (turnedWord (P := P) (k := k) e t false r s s).complex ≅
      ((siteContext e).plug (signedWord false s s r)).complex :=
  turnedStack e t (braidCrossing false r) (braidCrossing true s) (braidCrossing false s)

/-- The front and back crossings before the move. -/
def turnedSourceMatch (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    (turnedWord (P := P) (k := k) e t true true true r).Match
      (turnedWord e t true false false r) :=
  stackMatch _ (stackMatch _ (besideMatch e (crossingChange true true))
    (besideMatch e (crossingChange false true))) (besideMatch e (.refl _))

/-- The front and back crossings after the move. -/
def turnedTargetMatch (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    (turnedWord (P := P) (k := k) e t false r true true).Match
      (turnedWord e t false r false false) :=
  stackMatch _ (stackMatch _ (besideMatch e (.refl _)) (besideMatch e (crossingChange true true)))
    (besideMatch e (crossingChange false true))

theorem turnedSourceIso_sameEntries (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    SameEntries (turnedSourceMatch (P := P) (k := k) e t r)
      ((siteContextMatch e).plug (signedWordMatch true r true true r false false))
      (turnedSourceIso e t true r).hom.f (turnedSourceIso e t false r).hom.f := by
  rw [← targetMatch_eq]
  exact turnedStack_sameEntries e t (crossingChange true true) (crossingChange false true)
    (.refl (braidCrossing true r)) (crossingChange_sameParity _ _) (crossingChange_sameParity _ _)
    (.refl _)

theorem turnedTargetIso_sameEntries (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool) :
    SameEntries (turnedTargetMatch (P := P) (k := k) e t r)
      ((siteContextMatch e).plug (signedWordMatch false true true r false false r))
      (turnedTargetIso e t true r).hom.f (turnedTargetIso e t false r).hom.f := by
  rw [← sourceMatch_eq]
  exact turnedStack_sameEntries e t (.refl (braidCrossing false r)) (crossingChange true true)
    (crossingChange false true) (.refl _) (crossingChange_sameParity _ _)
    (crossingChange_sameParity _ _)

/-- The smoothings before the move, in the order of the word `121`. -/
def turnedSourceLabels (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (i : (turnedWord (P := P) (k := k) e t true true true r).complex.X.ι) : SweepResolution :=
  leftLabels (P := P) (k := k) r ((i.2.1, i.1.2.1), i.1.1.1)

/-- The smoothings after the move, in the order of the word `212`. -/
def turnedTargetLabels (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (i : (turnedWord (P := P) (k := k) e t false r true true).complex.X.ι) : SweepResolution :=
  rightLabels (P := P) (k := k) r ((i.2.1, i.1.2.1), i.1.1.1)

/-- The RIII map at a turned position. The external crossings have the sign `s`. -/
def turnedMove (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {s r : Bool}
    (F : (signedWord (P := P) (k := k) true r s s).complex ⟶ (signedWord false s s r).complex) :
    (turnedWord (P := P) (k := k) e t true s s r).complex ⟶
      (turnedWord e t false r s s).complex :=
  (turnedSourceIso e t s r).hom ≫ (siteContext e).map F ≫ (turnedTargetIso e t s r).inv

theorem reverseSign_sq (y x : SweepResolution) : reverseSign y x * reverseSign y x = 1 :=
  riiSign_sq _

section Move
variable (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool}
  {F : (signedWord (P := P) (k := k) true r true true).complex ⟶
    (signedWord false true true r).complex}
  {G : (signedWord (P := P) (k := k) true r false false).complex ⟶
    (signedWord false false false r).complex}
  (hF : Filtered (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm)
    (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm) F.f)
  (hG : Filtered (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm)
    (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm) G.f)
  (hpar : reverseEntry true r F ((false, false), false) ((false, false), false) =
    reverseEntry false r G ((false, false), false) ((false, false), false))

include hF hG hpar

/-- MWW Lemma 3.12 and Proposition 3.13 for the maps from `121` to `212`. -/
theorem reverse_agreement : SignedAgreement (signedWordMatch true r true true r false false)
    (signedWordMatch false true true r false false r) F G
    (fun i => sweepResolutionExternalGrade true r true true (leftLabels r i))
    (fun i => sweepResolutionExternalGrade true r false false (leftLabels r i))
    (fun i => sweepResolutionExternalGrade false true true r (rightLabels r i))
    (fun i => sweepResolutionExternalGrade false false false r (rightLabels r i))
    (fun i j => reverseSign (leftLabels r i) (rightLabels r j)) where
  front_filtered := fun i j hn => by
    have h := hF i j fun hz => hn ((congrArg FoamCat.forgetDegree.map hz).trans
      (Functor.map_zero _ _ _))
    rw [← (sweepResolutionEquiv true r true true).apply_symm_apply i,
      ← (sweepResolutionEquiv false true true r).apply_symm_apply j] at h
    exact (degree_index true r true true _).symm.le.trans (h.trans (degree_index _ _ _ _ _).le)
  back_filtered := fun i j hn =>
    (degree_index true r false false _).symm.le.trans
      ((hG _ _ (Diagram.Match.pullback_ne_zero hn)).trans (degree_index _ _ _ _ _).le)
  agree := reverse_sign F G hF hG hpar

/-- MWW Lemma 3.12 and Proposition 3.13 for the RIII maps at a turned position. -/
theorem turned_agreement : SignedAgreement (turnedSourceMatch e t r) (turnedTargetMatch e t r)
    (turnedMove e t F) (turnedMove e t G)
    (fun i => sweepResolutionExternalGrade true r true true (turnedSourceLabels e t r i))
    (fun i => sweepResolutionExternalGrade true r false false (turnedSourceLabels e t r i))
    (fun i => sweepResolutionExternalGrade false true true r (turnedTargetLabels e t r i))
    (fun i => sweepResolutionExternalGrade false false false r (turnedTargetLabels e t r i))
    (fun i j => reverseSign (turnedSourceLabels e t r i) (turnedTargetLabels e t r j)) :=
  (reverse_agreement hF hG hpar).conj (fun _ _ => reverseSign_sq _ _) (siteContextMatch e)
    (turnedSourceIso_sameEntries e t r) (turnedTargetIso_sameEntries e t r)
    (turnedStack_preserves e t _ _ _) (turnedStack_preserves e t _ _ _)

end Move

/-- The signs at every second crossing of the row change by the sign of the move at a turned
position. -/
theorem turned_row_sign {n j : ℕ} (hj : j < 2 * n) {x y : SweepResolution}
    (h : x.1.1.toNat + x.1.2.toNat = y.1.2.toNat + y.2.toNat) (u : Fin (2 * n + 1) → Bool) :
    (riiSign (alternatingCount (insertActive j y.2 y.1.2 u)) : ℤ) *
      riiSign (alternatingCount (insertActive j x.1.2 x.1.1 u)) = reverseSign y x := by
  refine (row_sign hj (x := ((y.2, y.1.2), false)) (y := ((false, x.1.2), x.1.1))
    (by simp only; omega) u).trans ?_
  simp only [moveSign, reverseSign, riiSign, pow_add, mul_comm]

section Row
variable {D : Type} {H H' : DiagramContext P k C D} (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool}
  {n : ℕ} (u : H.SpectatorState → Fin (2 * n + 1) → Bool)

/-- The state of the row before a move at a turned position. From the top, the two active crossings
are at `j` and `j + 1`. -/
def turnedSourceState (j : ℕ)
    (i : (H.plug (turnedWord (P := P) (k := k) e t true true true r)).complex.X.ι) :
    Fin (2 * n + 1) → Bool :=
  insertActive j (turnedSourceLabels e t r (H.localState _ i)).2
    (turnedSourceLabels e t r (H.localState _ i)).1.2 (u (H.spectatorState _ i))

/-- The state of the row after a move at a turned position. -/
def turnedTargetState (j : ℕ)
    (i : (H.plug (turnedWord (P := P) (k := k) e t false r true true)).complex.X.ι) :
    Fin (2 * n + 1) → Bool :=
  insertActive j (turnedTargetLabels e t r (H.localState _ i)).1.2
    (turnedTargetLabels e t r (H.localState _ i)).1.1 (u (H.spectatorState _ i))

/-- **One RIII move of the sweep in the row, at a turned position** (MWW Proposition 3.13,
lines 686–694). The exteriors contain the other external crossings, with the state `u`. -/
def turnedRowComparison {F : (signedWord (P := P) (k := k) true r true true).complex ⟶
      (signedWord false true true r).complex}
    {G : (signedWord (P := P) (k := k) true r false false).complex ⟶
      (signedWord false false false r).complex}
    (hF : Filtered (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm)
      (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm) F.f)
    (hG : Filtered (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm)
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm) G.f)
    (hpar : reverseEntry true r F ((false, false), false) ((false, false), false) =
      reverseEntry false r G ((false, false), false) ((false, false), false))
    (h : H.Match H') {j : ℕ} (hj : j < 2 * n) (a b : H.SpectatorState → ℤ) : FilteredComparison
      (M := webs (H.plug (turnedWord (P := P) (k := k) e t true true true r)))
      (N := webs (H.plug (turnedWord (P := P) (k := k) e t false r true true)))
      (addDegree H _ a fun i =>
        sweepResolutionExternalGrade true r true true (turnedSourceLabels e t r i))
      (addDegree H _ b fun i =>
        sweepResolutionExternalGrade true r false false (turnedSourceLabels e t r i))
      (addDegree H _ a fun i =>
        sweepResolutionExternalGrade false true true r (turnedTargetLabels e t r i))
      (addDegree H _ b fun i =>
        sweepResolutionExternalGrade false false false r (turnedTargetLabels e t r i)) :=
  have c := turned_agreement e t hF hG hpar
  FilteredComparison.placed (turnedSourceMatch e t r) (turnedTargetMatch e t r) h
    (turnedMove e t F) (turnedMove e t G) c.front_filtered c.back_filtered _
    (fun _ _ => reverseSign_sq _ _) c.agree a b (turnedSourceState e t u j)
    (turnedTargetState e t u j) fun i l hs hd => by
      unfold turnedSourceState turnedTargetState
      rw [hs]
      exact turned_row_sign hj (turnbacks_eq_of_degree r _ _ hd.symm) _

end Row

end ExoticS4.Gl2.Tangle.SweepAround
