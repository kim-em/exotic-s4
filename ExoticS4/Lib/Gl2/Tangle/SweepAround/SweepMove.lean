/- The RIII moves of the sweep as maps of words. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.RowComparison
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.TurnedRow
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.WordMove

/-!
# The RIII moves of the sweep as maps of words

An RIII move carries an internal crossing through two neighbouring external crossings. The front and
back maps agree in equal external degree, up to the turnbacks at one of the two external crossings
(MWW Proposition 3.13, lines 686–694). Since the total number of turnbacks is then the same before
and after the move, either of the two crossings can be used.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical ReidemeisterThree Movie.MM6 Movie.MM10
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C S : Type} [Fintype S] [DecidableEq S]

/-- Maps which agree up to a sign agree with respect to weights with the same degrees and signs. -/
theorem SignedAgreement.weights {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {φ : X.complex ⟶ Y.complex} {ψ : X'.complex ⟶ Y'.complex} {p q : X.complex.X.ι → ℤ}
    {p' q' : Y.complex.X.ι → ℤ} {ε : X.complex.X.ι → Y.complex.X.ι → ℤ}
    (c : SignedAgreement m l φ ψ p q p' q' ε) {g : X.complex.X.ι → SweepWeight}
    {g' : Y.complex.X.ι → SweepWeight} (hp : ∀ i, (g i).1 = p i) (hq : ∀ i, (g i).2.1 = q i)
    (hp' : ∀ i, (g' i).1 = p' i) (hq' : ∀ i, (g' i).2.1 = q' i)
    (hε : ∀ i j, q i = q' j → ε i j = (g i).sign * (g' j).sign) :
    SweepAgreement m l φ ψ g g' := by
  obtain rfl : (fun i => (g i).1) = p := funext hp
  obtain rfl : (fun i => (g i).2.1) = q := funext hq
  obtain rfl : (fun i => (g' i).1) = p' := funext hp'
  obtain rfl : (fun i => (g' i).2.1) = q' := funext hq'
  refine ⟨c.front_filtered, c.back_filtered, c.agree.trans (funext fun i => funext fun j => ?_)⟩
  by_cases h : (g i).2.1 = (g' j).2.1
  · rw [hε i j h]
  · simp only [gradePart, h, ite_false, smul_zero]

/-- The strands of the two crossings of an RIII move. -/
def braidStrand (w : Bool) : Fin 3 := if w then 0 else 1

theorem braidStrand_ne (w : Bool) : braidStrand w ≠ 2 := by cases w <;> decide

/-- A crossing of an RIII move. -/
def braidLetter (w : Bool) (κ : CrossingKind) : SweepLetter (Fin 3) :=
  ⟨braidStrand w, 2, braidStrand_ne w, κ⟩

/-- The front and back crossings of an RIII move. -/
def braidMatch (w : Bool) : (κ : CrossingKind) →
    (braidCrossing (P := P) (k := k) w κ.front).Match (braidCrossing w κ.back)
  | .external _ => crossingChange w true
  | .internal _ => .refl _

/-- Whether a crossing of an RIII move is resolved by the turnback. -/
def braidTurnback (w : Bool) : (p : Bool) →
    (braidCrossing (P := P) (k := k) w p).complex.X.ι → Bool :=
  match w with
  | true => fun p => match p with | true => Bool.not | false => id
  | false => fun p => match p with | true => Bool.not | false => id

/-- The identity has the same entries for equal matches. -/
theorem sameEntries_one {X X' : Diagram P k C} {m l : X.Match X'} (h : m = l) :
    SameEntries m l (Iso.refl X.complex).hom.f (Iso.refl X'.complex).hom.f := by
  subst h
  exact SameEntries.id m

/-- The crossings of an RIII move are crossings of two among three strands. -/
def braidIso (w : Bool) (κ : CrossingKind) : SweepIso (P := P) (k := k) (braidLetter w κ).change
    (braidMatch w κ) (braidLetter w κ).weight (fun i => κ.weight (braidTurnback w κ.front i)) :=
  match w, κ with
  | true, .external _ => ⟨.refl _, .refl _, sameEntries_one (congrArg (Diagram.Match.mk _)
      (funext fun i => by cases i <;> rfl)), Preserves.id _⟩
  | false, .external _ => ⟨.refl _, .refl _, sameEntries_one (congrArg (Diagram.Match.mk _)
      (funext fun i => by cases i <;> rfl)), Preserves.id _⟩
  | true, .internal true => ⟨.refl _, .refl _, SameEntries.id _, Preserves.id _⟩
  | true, .internal false => ⟨.refl _, .refl _, SameEntries.id _, Preserves.id _⟩
  | false, .internal true => ⟨.refl _, .refl _, SameEntries.id _, Preserves.id _⟩
  | false, .internal false => ⟨.refl _, .refl _, SameEntries.id _, Preserves.id _⟩

section Labels

/-- The labels of a resolution before the move `212 → 121`. -/
theorem sourceLabels_eq (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (i : (siteWord (P := P) (k := k) e t false true true r).complex.X.ι) :
    sourceLabels e t r i = ((braidTurnback false true i.1.1.1, braidTurnback true true i.1.2.1),
      braidTurnback false r i.2.1) := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  obtain ⟨⟨⟨a, _⟩, ⟨b, _⟩⟩, ⟨c, _⟩⟩ := i
  cases r <;> cases a <;> cases b <;> cases c <;> rfl

/-- The labels of a resolution after the move `212 → 121`. -/
theorem targetLabels_eq (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (i : (siteWord (P := P) (k := k) e t true r true true).complex.X.ι) :
    targetLabels e t r i = ((braidTurnback true r i.1.1.1, braidTurnback false true i.1.2.1),
      braidTurnback true true i.2.1) := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  obtain ⟨⟨⟨a, _⟩, ⟨b, _⟩⟩, ⟨c, _⟩⟩ := i
  cases r <;> cases a <;> cases b <;> cases c <;> rfl

/-- The labels of a resolution before the move at a turned position. -/
theorem turnedSourceLabels_eq (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (i : (turnedWord (P := P) (k := k) e t true true true r).complex.X.ι) :
    turnedSourceLabels e t r i = ((braidTurnback true r i.2.1, braidTurnback false true i.1.2.1),
      braidTurnback true true i.1.1.1) := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  obtain ⟨⟨⟨a, _⟩, ⟨b, _⟩⟩, ⟨c, _⟩⟩ := i
  cases r <;> cases a <;> cases b <;> cases c <;> rfl

/-- The labels of a resolution after the move at a turned position. -/
theorem turnedTargetLabels_eq (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (i : (turnedWord (P := P) (k := k) e t false r true true).complex.X.ι) :
    turnedTargetLabels e t r i = ((braidTurnback false true i.2.1, braidTurnback true true i.1.2.1),
      braidTurnback false r i.1.1.1) := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  obtain ⟨⟨⟨a, _⟩, ⟨b, _⟩⟩, ⟨c, _⟩⟩ := i
  cases r <;> cases a <;> cases b <;> cases c <;> rfl

/-- The weight of two neighbouring external crossings, of which one is counted. -/
def pairWeight (c a b : Bool) : SweepWeight :=
  (CrossingKind.external c).weight a + (CrossingKind.external !c).weight b

theorem pairWeight_degrees (c r a b d : Bool) :
    (pairWeight c a b).1 = sweepResolutionExternalGrade false true true r ((a, b), d) ∧
    (pairWeight c a b).2.1 = sweepResolutionExternalGrade false false false r ((a, b), d) ∧
    (pairWeight c a b).1 = sweepResolutionExternalGrade true r true true ((d, a), b) ∧
    (pairWeight c a b).2.1 = sweepResolutionExternalGrade true r false false ((d, a), b) := by
  revert c r a b d
  decide

theorem pairWeight_comm (c r a b d : Bool) :
    (pairWeight c a b).1 = sweepResolutionExternalGrade false true true r ((b, a), d) ∧
    (pairWeight c a b).2.1 = sweepResolutionExternalGrade false false false r ((b, a), d) ∧
    (pairWeight c a b).1 = sweepResolutionExternalGrade true r true true ((d, b), a) ∧
    (pairWeight c a b).2.1 = sweepResolutionExternalGrade true r false false ((d, b), a) := by
  revert c r a b d
  decide

/-- In equal external degree, the sign of the move is the sign of the turnbacks at either of the two
external crossings. -/
theorem moveSign_eq (c a b d a' b' d' : Bool)
    (h : (pairWeight c a b).2.1 = (pairWeight c a' b').2.1) :
    moveSign ((a, b), d) ((d', a'), b') = (pairWeight c a b).sign * (pairWeight c a' b').sign := by
  revert c a b d a' b' d'
  decide

/-- The sign of the move at a turned position. -/
theorem reverseSign_eq (c a b d a' b' d' : Bool)
    (h : (pairWeight c a b).2.1 = (pairWeight c a' b').2.1) :
    reverseSign ((d, b), a) ((b', a'), d') =
      (pairWeight c a b).sign * (pairWeight c a' b').sign := by
  revert c a b d a' b' d'
  decide

end Labels

section Letters
variable [Fintype C] [DecidableEq C] (e : C ≃ Fin 3 ⊕ S)

/-- A crossing of an RIII move, among all strands. -/
def siteLetter (w : Bool) (κ : CrossingKind) : SweepLetter C :=
  ⟨e.symm (.inl (braidStrand w)), e.symm (.inl 2),
    fun h => braidStrand_ne w (Sum.inl_injective (e.symm.injective h)), κ⟩

/-- The weight of a crossing beside parallel strands. -/
def siteWeight (w : Bool) (κ : CrossingKind)
    (i : (beside e (braidCrossing (P := P) (k := k) w κ.front)).complex.X.ι) : SweepWeight :=
  κ.weight (braidTurnback w κ.front i.1)

/-- A crossing of an RIII move is a crossing of three strands beside the remaining ones. -/
def siteLetterIso (w : Bool) (κ : CrossingKind) : SweepIso (P := P) (k := k)
    (siteLetter e w κ).change (besideMatch e (braidMatch w κ)) (siteLetter e w κ).weight
    (siteWeight e w κ) :=
  (letterLeft e _ (braidStrand_ne w) (e.apply_symm_apply _) (e.apply_symm_apply _) κ).trans
    (((braidIso w κ).place (siteContextMatch e) fun _ => 0).congr (fun _ => (zero_add _).symm)
      (fun _ => (zero_add _).symm))

/-- Three crossings of an RIII move. -/
def siteLettersIso (s : C → Bool) (w₁ w₂ w₃ : Bool) (κ₁ κ₂ κ₃ : CrossingKind) :
    SweepIso (P := P) (k := k) (stackMatch s (stackMatch s (siteLetter e w₁ κ₁).change
        (siteLetter e w₂ κ₂).change) (siteLetter e w₃ κ₃).change)
      (stackMatch s (stackMatch s (besideMatch e (braidMatch w₁ κ₁))
        (besideMatch e (braidMatch w₂ κ₂))) (besideMatch e (braidMatch w₃ κ₃)))
      (stackWeight s (stackWeight s (siteLetter e w₁ κ₁).weight (siteLetter e w₂ κ₂).weight)
        (siteLetter e w₃ κ₃).weight)
      (stackWeight s (stackWeight s (siteWeight e w₁ κ₁) (siteWeight e w₂ κ₂))
        (siteWeight e w₃ κ₃)) :=
  ((siteLetterIso e w₁ κ₁).stack s (siteLetterIso e w₂ κ₂)).stack s (siteLetterIso e w₃ κ₃)

end Letters

section Upright
variable [Fintype C] [DecidableEq C] (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool}
  {F : (signedWord (P := P) (k := k) false true true r).complex ⟶
    (signedWord true r true true).complex}
  {G : (signedWord (P := P) (k := k) false false false r).complex ⟶
    (signedWord true r false false).complex}
  (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
    (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
  (hG : Filtered (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
    (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
  (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
    sweepResolutionEntry false r G ((false, false), false) ((false, false), false))

include hF hG hpar

omit [Fintype C] [DecidableEq C] in
/-- MWW Lemma 3.12 and Proposition 3.13 for the RIII maps from `212` to `121`. -/
theorem site_agreement : SignedAgreement (siteSourceMatch e t r) (siteTargetMatch e t r)
    (frontMove e t r F) (backMove e t r G)
    (fun i => sweepResolutionExternalGrade false true true r (sourceLabels e t r i))
    (fun i => sweepResolutionExternalGrade false false false r (sourceLabels e t r i))
    (fun i => sweepResolutionExternalGrade true r true true (targetLabels e t r i))
    (fun i => sweepResolutionExternalGrade true r false false (targetLabels e t r i))
    (fun i j => moveSign (sourceLabels e t r i) (targetLabels e t r j)) where
  front_filtered := siteComparison_front e t F G hF hG hpar ▸
    (siteComparison e t F G hF hG hpar).front_filtered
  back_filtered := fun i l hn => (siteComparison e t F G hF hG hpar).back_filtered i l (by
    rw [siteComparison_back]
    exact alternatingSign_ne_zero hn)
  agree := move_sign e t F G hF hG hpar

omit [Fintype C] [DecidableEq C] in
/-- The agreement for the weights of the crossings. -/
theorem site_weights (c : Bool) : SweepAgreement (siteSourceMatch e t r) (siteTargetMatch e t r)
    (frontMove e t r F) (backMove e t r G)
    (stackWeight _ (stackWeight _ (siteWeight e false (.external c))
      (siteWeight e true (.external !c))) (siteWeight e false (.internal r)))
    (stackWeight _ (stackWeight _ (siteWeight e true (.internal r))
      (siteWeight e false (.external c))) (siteWeight e true (.external !c))) := by
  have a (i : (siteWord (P := P) (k := k) e t false true true r).complex.X.ι) :
      stackWeight (Sum.elim localTop t ∘ e) (stackWeight (Sum.elim localTop t ∘ e)
        (siteWeight (P := P) (k := k) e false (.external c)) (siteWeight e true (.external !c)))
        (siteWeight e false (.internal r)) i =
      pairWeight c (braidTurnback false true i.1.1.1) (braidTurnback true true i.1.2.1) :=
    add_zero _
  have b (i : (siteWord (P := P) (k := k) e t true r true true).complex.X.ι) :
      stackWeight (Sum.elim localTop t ∘ e) (stackWeight (Sum.elim localTop t ∘ e)
        (siteWeight (P := P) (k := k) e true (.internal r)) (siteWeight e false (.external c)))
        (siteWeight e true (.external !c)) i =
      pairWeight c (braidTurnback false true i.1.2.1) (braidTurnback true true i.2.1) :=
    congrArg (· + _) (zero_add _)
  have d := pairWeight_degrees c r
  have l := sourceLabels_eq (P := P) (k := k) e t r
  have l' := targetLabels_eq (P := P) (k := k) e t r
  have q i := (congrArg (fun w => w.2.1) (a i)).trans ((d _ _ _).2.1.trans
    (congrArg (sweepResolutionExternalGrade false false false r) (l i).symm))
  have q' i := (congrArg (fun w => w.2.1) (b i)).trans ((d _ _ _).2.2.2.trans
    (congrArg (sweepResolutionExternalGrade true r false false) (l' i).symm))
  refine (site_agreement e t hF hG hpar).weights
    (fun i => (congrArg Prod.fst (a i)).trans ((d _ _ _).1.trans
      (congrArg (sweepResolutionExternalGrade false true true r) (l i).symm))) q
    (fun i => (congrArg Prod.fst (b i)).trans ((d _ _ _).2.2.1.trans
      (congrArg (sweepResolutionExternalGrade true r true true) (l' i).symm))) q' fun i j h => ?_
  have h' := (congrArg (fun w => w.2.1) (a i)).symm.trans ((q i).trans (h.trans ((q' j).symm.trans
    (congrArg (fun w => w.2.1) (b j)))))
  exact (congrArg₂ moveSign (l i) (l' j)).trans ((moveSign_eq c _ _ _ _ _ _ h').trans
    (congrArg₂ (fun u v => u.sign * v.sign) (a i) (b j)).symm)

/-- **The RIII move `212 → 121` in a word** (MWW Proposition 3.13, lines 686–694). -/
def SweepMap.upright (c : Bool) (w : List (SweepLetter C)) :
    SweepMap (Sum.elim localTop t ∘ e) P k
      (siteLetter e false (.external c) :: siteLetter e true (.external !c) ::
        siteLetter e false (.internal r) :: w)
      (siteLetter e true (.internal r) :: siteLetter e false (.external c) ::
        siteLetter e true (.external !c) :: w) :=
  .three ((siteLettersIso e _ false true false (.external c) (.external !c) (.internal r)).conj
    (siteLettersIso e _ true false true (.internal r) (.external c) (.external !c))
    (site_weights e t hF hG hpar c)) w

end Upright

section Turned
variable [Fintype C] [DecidableEq C] (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool}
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

omit [Fintype C] [DecidableEq C] in
/-- The agreement at a turned position for the weights of the crossings. -/
theorem turned_weights (c : Bool) : SweepAgreement (turnedSourceMatch e t r)
    (turnedTargetMatch e t r) (turnedMove e t F) (turnedMove e t G)
    (stackWeight _ (stackWeight _ (siteWeight e true (.external c))
      (siteWeight e false (.external !c))) (siteWeight e true (.internal r)))
    (stackWeight _ (stackWeight _ (siteWeight e false (.internal r))
      (siteWeight e true (.external c))) (siteWeight e false (.external !c))) := by
  have a (i : (turnedWord (P := P) (k := k) e t true true true r).complex.X.ι) :
      stackWeight (turnedSides e t) (stackWeight (turnedSides e t)
        (siteWeight (P := P) (k := k) e true (.external c)) (siteWeight e false (.external !c)))
        (siteWeight e true (.internal r)) i =
      pairWeight c (braidTurnback true true i.1.1.1) (braidTurnback false true i.1.2.1) :=
    add_zero _
  have b (i : (turnedWord (P := P) (k := k) e t false r true true).complex.X.ι) :
      stackWeight (turnedSides e t) (stackWeight (turnedSides e t)
        (siteWeight (P := P) (k := k) e false (.internal r)) (siteWeight e true (.external c)))
        (siteWeight e false (.external !c)) i =
      pairWeight c (braidTurnback true true i.1.2.1) (braidTurnback false true i.2.1) :=
    congrArg (· + _) (zero_add _)
  have d := pairWeight_comm c r
  have l := turnedSourceLabels_eq (P := P) (k := k) e t r
  have l' := turnedTargetLabels_eq (P := P) (k := k) e t r
  have q i := (congrArg (fun w => w.2.1) (a i)).trans ((d _ _ _).2.2.2.trans
    (congrArg (sweepResolutionExternalGrade true r false false) (l i).symm))
  have q' i := (congrArg (fun w => w.2.1) (b i)).trans ((d _ _ _).2.1.trans
    (congrArg (sweepResolutionExternalGrade false false false r) (l' i).symm))
  refine (turned_agreement e t hF hG hpar).weights
    (fun i => (congrArg Prod.fst (a i)).trans ((d _ _ _).2.2.1.trans
      (congrArg (sweepResolutionExternalGrade true r true true) (l i).symm))) q
    (fun i => (congrArg Prod.fst (b i)).trans ((d _ _ _).1.trans
      (congrArg (sweepResolutionExternalGrade false true true r) (l' i).symm))) q' fun i j h => ?_
  have h' := (congrArg (fun w => w.2.1) (a i)).symm.trans ((q i).trans (h.trans ((q' j).symm.trans
    (congrArg (fun w => w.2.1) (b j)))))
  exact (congrArg₂ reverseSign (l i) (l' j)).trans ((reverseSign_eq c _ _ _ _ _ _ h').trans
    (congrArg₂ (fun u v => u.sign * v.sign) (a i) (b j)).symm)

/-- **The RIII move `121 → 212` in a word**, at a turned position (MWW Proposition 3.13,
lines 686–694). -/
def SweepMap.turned (c : Bool) (w : List (SweepLetter C)) : SweepMap (turnedSides e t) P k
    (siteLetter e true (.external c) :: siteLetter e false (.external !c) ::
      siteLetter e true (.internal r) :: w)
    (siteLetter e false (.internal r) :: siteLetter e true (.external c) ::
      siteLetter e false (.external !c) :: w) :=
  .three ((siteLettersIso e _ true false true (.external c) (.external !c) (.internal r)).conj
    (siteLettersIso e _ false true false (.internal r) (.external c) (.external !c))
    (turned_weights e t hF hG hpar c)) w

end Turned

end ExoticS4.Gl2.Tangle.SweepAround
