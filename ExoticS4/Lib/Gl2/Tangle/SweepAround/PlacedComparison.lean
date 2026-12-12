/- The filtered comparison of a placed RIII move (MWW Lemma 3.12, Proposition 3.13). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PlacedR3
public import ExoticS4.Lib.Gl2.Tangle.ForgetDegree

/-!
# The filtered comparison of a placed RIII move

The back matrix is written in the resolutions of the front diagram. The external state consists of
the exterior resolutions and the two active crossings. The front and back maps of an RIII move in
two matched exteriors then form a filtered comparison. Comparisons of consecutive moves compose.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle
open CategoryTheory Equiv SweepAround

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C D : Type}

namespace DiagramContext

/-- A placed map has a nonzero entry only where the local map has one. -/
theorem map_local_ne_zero {X Y : Diagram P k C} (φ : X.complex ⟶ Y.complex) : {D : Type} →
    (H : DiagramContext P k C D) → (i : (H.plug X).complex.X.ι) → (j : (H.plug Y).complex.X.ι) →
    (H.map φ).f i j ≠ 0 → φ.f (H.localState X i) (H.localState Y j) ≠ 0
  | _, .hole, _, _, h => h
  | _, .left H _, i, j, h => H.map_local_ne_zero φ i.1 j.1 fun hz =>
      h ((congrArg (fun f => FoamCat.tensor.map f _) hz).trans (FoamCat.tensor.map_zero_left _))
  | _, .right _ H, i, j, h => H.map_local_ne_zero φ i.2 j.2 fun hz =>
      h ((congrArg (fun f => FoamCat.tensor.map _ f) hz).trans (FoamCat.tensor.map_zero_right _))
  | _, .reglue θ H, i, j, h => H.map_local_ne_zero φ i j fun hz =>
      h ((congrArg (FoamCat.reglue θ).map hz).trans ((FoamCat.reglue θ).map_zero _ _))
  | _, .close f H, i, j, h => H.map_local_ne_zero φ i j fun hz =>
      h ((congrArg (FoamCat.reindex f).map hz).trans ((FoamCat.reindex f).map_zero _ _))

/-- The bijection of the exterior resolutions of two matched exteriors. -/
def Match.spectator : {D : Type} → {H H' : DiagramContext P k C D} → H.Match H' →
    (H.SpectatorState ≃ H'.SpectatorState)
  | _, _, _, .hole => Equiv.refl _
  | _, _, _, .left h e => prodCongr h.spectator e.index
  | _, _, _, .right e h => prodCongr e.index h.spectator
  | _, _, _, .reglue _ h => h.spectator
  | _, _, _, .close _ h => h.spectator

/-- The exterior resolutions at matched resolutions are matched. -/
theorem Match.spectatorState_plug {X Y : Diagram P k C} (m : X.Match Y) : {D : Type} →
    {H H' : DiagramContext P k C D} → (h : H.Match H') → (i : (H.plug X).complex.X.ι) →
    H'.spectatorState Y ((h.plug m).index i) = h.spectator (H.spectatorState X i)
  | _, _, _, .hole, _ => rfl
  | _, _, _, .left h _, i => Prod.ext (h.spectatorState_plug m i.1) rfl
  | _, _, _, .right _ h, i => Prod.ext rfl (h.spectatorState_plug m i.2)
  | _, _, _, .reglue _ h, i => h.spectatorState_plug m i
  | _, _, _, .close _ h, i => h.spectatorState_plug m i

end DiagramContext

/-- A matrix in the coordinates of matched diagrams. The quantum shifts are forgotten, since they
depend on the signs of the crossings. -/
def Diagram.Match.pullback {X X' Y Y' : Diagram P k C} (m : X.Match X') (l : Y.Match Y')
    (g : X'.complex.X ⟶ Y'.complex.X) : FoamCat.forgetDegree.mapMat_.obj X.complex.X ⟶
      FoamCat.forgetDegree.mapMat_.obj Y.complex.X := fun i j =>
  ⟨fun σ τ => (g (m.index i) (l.index j)).val (σ ∘ (m.web i).arc.symm) (τ ∘ (l.web j).arc.symm), by
    intro σ τ h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := (g (m.index i) (l.index j)).property.supported _ _ h
    have hs : (σ ∘ (m.web i).arc.symm) ∘ (m.web i).arc = σ :=
      funext fun x => congrArg σ ((m.web i).arc.symm_apply_apply x)
    have ht : (τ ∘ (l.web j).arc.symm) ∘ (l.web j).arc = τ :=
      funext fun x => congrArg τ ((l.web j).arc.symm_apply_apply x)
    refine ⟨hs ▸ ((m.web i).adm _).mpr h₁, ht ▸ ((l.web j).adm _).mpr h₂, ?_, ?_⟩
    · exact ((m.web i).bdOut σ).symm.trans (h₃.trans ((l.web j).bdOut τ))
    · exact ((m.web i).bdIn σ).symm.trans (h₄.trans ((l.web j).bdIn τ))⟩

/-- The entry of a matrix in the coordinates of matched diagrams vanishes with the original. -/
theorem Diagram.Match.pullback_ne_zero {X X' Y Y' : Diagram P k C} {m : X.Match X'} {l : Y.Match Y'}
    {g : X'.complex.X ⟶ Y'.complex.X} {i : X.complex.X.ι} {j : Y.complex.X.ι}
    (h : m.pullback l g i j ≠ 0) : g (m.index i) (l.index j) ≠ 0 := fun hz =>
  h (Subtype.ext (funext fun σ => funext fun τ => by simp only [pullback, hz]; rfl))

namespace ReidemeisterThree

variable {r : Bool} {n : ℕ} {H H' : DiagramContext P k (Fin 3) D}

/-- The resolutions of a placed signed word, without their quantum shifts. -/
abbrev placedObj (H : DiagramContext P k (Fin 3) D) (w p q r : Bool) : Mat_ (SupportedCat P k D) :=
  FoamCat.forgetDegree.mapMat_.obj (H.plug (signedWord w p q r)).complex.X

/-- The smoothing labels of the local crossings of a placed signed word. -/
def placedLabels (H : DiagramContext P k (Fin 3) D) (w p q r : Bool)
    (i : (placedObj H w p q r).ι) : SweepResolution :=
  (sweepResolutionEquiv w p q r).symm (H.localState _ i)

/-- The external state with the active crossings at the positions `j` and `j + 1`. The state `u`
gives the other external crossings. -/
def insertActive (j : ℕ) (a b : Bool) (u : Fin (2 * n + 1) → Bool) (i : Fin (2 * n + 1)) : Bool :=
  if i.val = j then a else if i.val = j + 1 then b else u i

private theorem turnbackAt_insertActive {j : ℕ} (hj : j < 2 * n) (a b : Bool)
    (u : Fin (2 * n + 1) → Bool) : turnbackAt (insertActive j a b u) j = a.toNat ∧
      turnbackAt (insertActive j a b u) (j + 1) = b.toNat := by
  constructor
  · rw [turnbackAt, dite_eq_left (by omega)]; simp [insertActive]
  · rw [turnbackAt, dite_eq_left (by omega)]; simp [insertActive]

/-- The external state before the move. The internal crossing is last. -/
def sourceState (j : ℕ) (u : H.SpectatorState → Fin (2 * n + 1) → Bool) (p q r : Bool)
    (i : (placedObj H false p q r).ι) : Fin (2 * n + 1) → Bool :=
  insertActive j (placedLabels H false p q r i).1.1 (placedLabels H false p q r i).1.2
    (u (H.spectatorState _ i))

/-- The external state after the move. The internal crossing is first. -/
def targetState (j : ℕ) (u : H.SpectatorState → Fin (2 * n + 1) → Bool) (p q r : Bool)
    (i : (placedObj H true p q r).ι) : Fin (2 * n + 1) → Bool :=
  insertActive j (placedLabels H true p q r i).1.2 (placedLabels H true p q r i).2
    (u (H.spectatorState _ i))

/-- The external degree of a placed word, for the signs `p'`, `q'`, `r'`. The function `a` is the
external degree of the exterior crossings. -/
def placedDegree (a : H.SpectatorState → ℤ) (w p q r p' q' r' : Bool)
    (i : (placedObj H w p q r).ι) : ℤ :=
  a (H.spectatorState _ i) + sweepResolutionExternalGrade w p' q' r' (placedLabels H w p q r i)

private theorem local_filtered {s : Bool} {F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex}
    (hF : Filtered (sweepExternalDegree false s s r ∘ (signedIndex false s s r).symm)
      (sweepExternalDegree true r s s ∘ (signedIndex true r s s).symm) F.f) {x y : SweepResolution}
    (h : F.f (sweepResolutionIndex false s s r x) (sweepResolutionIndex true r s s y) ≠ 0) :
    sweepResolutionExternalGrade false s s r x ≤ sweepResolutionExternalGrade true r s s y := by
  simpa only [Function.comp_apply, sweepResolutionIndex, Equiv.symm_apply_apply,
    sweepResolutionExternalGrade] using hF _ _ h

private theorem pair_of_ne_zero {s : Bool} {F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex} {x y : SweepResolution}
    (h : F.f (sweepResolutionIndex false s s r x) (sweepResolutionIndex true r s s y) ≠ 0)
    (hg : sweepResolutionExternalGrade false s s r x = sweepResolutionExternalGrade true r s s y) :
    sweepEqualGradePair x y :=
  (sweepEqualGradePair_iff (P := P) (k := k) s r x y).mp ⟨(F.deg _ _ h).trans (add_zero _), hg⟩

/-- The back map of a placed RIII move in the resolutions of the front diagram. -/
def placedBack (h : H.Match H') (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex) :
    placedObj H false true true r ⟶ placedObj H true r true true :=
  (h.plug (signedWordMatch false true true r false false r)).pullback
    (h.plug (signedWordMatch true r true true r false false)) (H'.map G).f

private theorem front_ne_zero {F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex} {i j}
    (h : FoamCat.forgetDegree.mapMat_.map (H.map F).f i j ≠ 0) :
    H.spectatorState _ i = H.spectatorState _ j ∧
      F.f (sweepResolutionIndex false true true r (placedLabels H false true true r i))
        (sweepResolutionIndex true r true true (placedLabels H true r true true j)) ≠ 0 := by
  have h' : (H.map F).f i j ≠ 0 := fun hz =>
    h ((congrArg FoamCat.forgetDegree.map hz).trans (Functor.map_zero _ _ _))
  refine ⟨H.map_preserves_spectator F i j h', ?_⟩
  have e₁ : sweepResolutionIndex false true true r (placedLabels H false true true r i) =
      H.localState _ i := (sweepResolutionEquiv false true true r).apply_symm_apply _
  have e₂ : sweepResolutionIndex true r true true (placedLabels H true r true true j) =
      H.localState _ j := (sweepResolutionEquiv true r true true).apply_symm_apply _
  rw [e₁, e₂]
  exact H.map_local_ne_zero F i j h'

private theorem entry_ne_zero {A : Type*} [Category A] [Preadditive A] {M N : Mat_ A} (f : M ⟶ N)
    {i i' : M.ι} {j j' : N.ι} (hi : i = i') (hj : j = j') (h : f i j ≠ 0) : f i' j' ≠ 0 := by
  subst hi hj
  exact h

private theorem back_ne_zero {h : H.Match H'}
    {G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex} {i j} (hn : placedBack h G i j ≠ 0) :
    H.spectatorState _ i = H.spectatorState _ j ∧
      G.f (sweepResolutionIndex false false false r (placedLabels H false true true r i))
        (sweepResolutionIndex true r false false (placedLabels H true r true true j)) ≠ 0 := by
  have h' := Diagram.Match.pullback_ne_zero hn
  constructor
  · exact h.spectator.injective ((h.spectatorState_plug _ i).symm.trans
      ((H'.map_preserves_spectator G _ _ h').trans (h.spectatorState_plug _ j)))
  · have hl := H'.map_local_ne_zero G _ _ h'
    have e₁ := h.localState_plug (signedWordMatch false true true r false false r) i
    have e₂ := h.localState_plug (signedWordMatch true r true true r false false) j
    exact entry_ne_zero G.f e₁ e₂ hl

private theorem placed_move {h : H.Match H'}
    {G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex} {j : ℕ} (hj : j < 2 * n)
    (u : H.SpectatorState → Fin (2 * n + 1) → Bool) (b : H.SpectatorState → ℤ) {i l}
    (hn : gradePart (placedDegree b false true true r false false r)
      (placedDegree b true r true true r false false) (placedBack h G) i l ≠ 0) :
    IsR3Move j (sourceState j u true true r i) (targetState j u r true true l) := by
  rw [gradePart] at hn
  split_ifs at hn with hg
  · obtain ⟨hs, hl⟩ := back_ne_zero hn
    have hp := pair_of_ne_zero hl (by
      unfold placedDegree at hg
      rw [hs] at hg
      exact add_left_cancel hg)
    refine .of_resolution hj hp (turnbackAt_insertActive hj _ _ _).1
      (turnbackAt_insertActive hj _ _ _).2 (turnbackAt_insertActive hj _ _ _).1
      (turnbackAt_insertActive hj _ _ _).2 fun q hq hq' => ?_
    simp only [sourceState, targetState, insertActive, hq, hq', ite_false]
    exact congrFun (congrArg u hs) q
  · exact (hn rfl).elim

private theorem comp_arc {E E' : Type} (e : E ≃ E') (σ : E → Bool) : (σ ∘ e.symm) ∘ e = σ :=
  funext fun x => congrArg σ (e.symm_apply_apply x)

private theorem placed_phase (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
    (h : H.Match H') {j : ℕ} (hj : j < 2 * n) (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (a b : H.SpectatorState → ℤ) (i l) :
    gradePart (placedDegree a false true true r true true r)
        (placedDegree a true r true true r true true)
        (FoamCat.forgetDegree.mapMat_.map (H.map F).f) i l =
      (riiSign (turnbackAt (sourceState j u true true r i) j +
        turnbackAt (targetState j u r true true l) j) : ℤ) •
        gradePart (placedDegree b false true true r false false r)
          (placedDegree b true r true true r false false) (placedBack h G) i l := by
  by_cases hp : H.spectatorState _ i = H.spectatorState _ l ∧
      sweepEqualGradePair (placedLabels H false true true r i) (placedLabels H true r true true l)
  · obtain ⟨hs, hp⟩ := hp
    have g₁ : placedDegree a false true true r true true r i =
        placedDegree a true r true true r true true l :=
      congrArg₂ (· + ·) (congrArg a hs)
        ((sweepEqualGradePair_iff (P := P) (k := k) true r _ _).mpr hp).2
    have g₂ : placedDegree b false true true r false false r i =
        placedDegree b true r true true r false false l :=
      congrArg₂ (· + ·) (congrArg b hs)
        ((sweepEqualGradePair_iff (P := P) (k := k) false r _ _).mpr hp).2
    rw [gradePart, gradePart, ite_eq_left g₁, ite_eq_left g₂]
    refine Subtype.ext (funext fun σ => funext fun τ => ?_)
    have key := placed_entry_eq_phase_mul r F G hF hG hpar h i l _ _
      ((sweepResolutionEquiv false true true r).apply_symm_apply _).symm
      ((sweepResolutionEquiv true r true true).apply_symm_apply _).symm hp
      (σ ∘ ((h.plug (signedWordMatch false true true r false false r)).web i).arc.symm)
      (τ ∘ ((h.plug (signedWordMatch true r true true r false false)).web l).arc.symm)
    refine (congrArg₂ ((H.map F).f i l).val (comp_arc _ σ) (comp_arc _ τ)).symm.trans
      (key.trans ?_)
    rw [sweepExternalPhase, sourceState, targetState, (turnbackAt_insertActive hj _ _ _).1,
      (turnbackAt_insertActive hj _ _ _).1]
    refine Eq.trans ?_ (zsmul_eq_mul _ _).symm
    refine congrArg (· * _) ?_
    simp only [riiSign, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl
  · have z₁ : gradePart (placedDegree a false true true r true true r)
        (placedDegree a true r true true r true true)
        (FoamCat.forgetDegree.mapMat_.map (H.map F).f) i l = 0 := by
      by_contra hn
      rw [gradePart] at hn
      split_ifs at hn with hg
      · obtain ⟨hs, hl⟩ := front_ne_zero hn
        refine hp ⟨hs, pair_of_ne_zero hl ?_⟩
        unfold placedDegree at hg
        rw [hs] at hg
        exact add_left_cancel hg
      · exact hn rfl
    have z₂ : gradePart (placedDegree b false true true r false false r)
        (placedDegree b true r true true r false false) (placedBack h G) i l = 0 := by
      by_contra hn
      rw [gradePart] at hn
      split_ifs at hn with hg
      · obtain ⟨hs, hl⟩ := back_ne_zero hn
        refine hp ⟨hs, pair_of_ne_zero hl ?_⟩
        unfold placedDegree at hg
        rw [hs] at hg
        exact add_left_cancel hg
      · exact hn rfl
    rw [z₁, z₂, smul_zero]

/-- **The comparison of a placed RIII move** (MWW Lemma 3.12 and Proposition 3.13, lines 672–694).
Let `F` and `G` be filtered chain maps for the front and back passages that agree on the parallel
resolution, placed in matched exteriors. The external crossings are the two active ones, at the
positions `j` and `j + 1`, and those of the exterior, with state `u` and degrees `a` and `b` in the
front and back diagrams. -/
def placedComparison (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
      (signedWord true r true true).complex)
    (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
      (signedWord true r false false).complex)
    (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
      (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
    (hG : Filtered
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
      (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
    (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
      sweepResolutionEntry false r G ((false, false), false) ((false, false), false))
    (h : H.Match H') {j : ℕ} (hj : j < 2 * n) (u : H.SpectatorState → Fin (2 * n + 1) → Bool)
    (a b : H.SpectatorState → ℤ) :
    FilteredComparison (placedDegree a false true true r true true r)
      (placedDegree b false true true r false false r) (placedDegree a true r true true r true true)
      (placedDegree b true r true true r false false) :=
  FilteredComparison.ofPhase
    (M := placedObj H false true true r) (N := placedObj H true r true true)
    j (sourceState j u true true r) (targetState j u r true true)
    (FoamCat.forgetDegree.mapMat_.map (H.map F).f) (placedBack h G)
    (by
      exact fun i l hn => add_le_add (congrArg a (front_ne_zero hn).1).le
        (local_filtered hF (front_ne_zero hn).2))
    (by
      exact fun i l hn => add_le_add (congrArg b (back_ne_zero hn).1).le
        (local_filtered hG (back_ne_zero hn).2))
    (by exact fun i l hn => placed_move hj u b hn)
    (by exact fun i l => placed_phase F G hF hG hpar h hj u a b i l)

end ReidemeisterThree

end ExoticS4.Gl2.Tangle
