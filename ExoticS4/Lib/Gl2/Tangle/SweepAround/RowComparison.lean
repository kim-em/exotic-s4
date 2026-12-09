/- The comparison of one RIII move in the row of external crossings. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PlacedSign

/-!
# One RIII move in the row of external crossings

The diagrams between the RII moves of the sweep have `2 n + 1` external crossings (MWW lines
446–495). An RIII move changes the states of two neighbouring ones, at the positions `j` and
`j + 1`. The exterior of the move contains the others. The front and back maps agree in equal
external degree, with the signs of the turnbacks at every second crossing (MWW Proposition 3.13).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory ReidemeisterThree

/-- In equal external degree, the two external crossings have as many turnbacks before and after the
move. -/
theorem turnbacks_eq_of_degree (r : Bool) (x y : SweepResolution)
    (h : sweepResolutionExternalGrade false false false r x =
      sweepResolutionExternalGrade true r false false y) :
    x.1.1.toNat + x.1.2.toNat = y.1.2.toNat + y.2.toNat := by
  revert h
  obtain ⟨⟨a, b⟩, c⟩ := x
  obtain ⟨⟨a', b'⟩, c'⟩ := y
  cases r <;> cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

/-- The sign between the front and back RIII maps, from the second external crossing. -/
def moveSign (x y : SweepResolution) : ℤ := riiSign x.1.2.toNat * riiSign y.2.toNat

theorem moveSign_sq (x y : SweepResolution) : moveSign x y * moveSign x y = 1 :=
  (mul_mul_mul_comm _ _ _ _).trans ((congrArg₂ (· * ·) (riiSign_sq _) (riiSign_sq _)).trans
    (one_mul 1))

/-- The signs at every second crossing of the row change by the sign of the RIII move. -/
theorem row_sign {n j : ℕ} (hj : j < 2 * n) {x y : SweepResolution}
    (h : x.1.1.toNat + x.1.2.toNat = y.1.2.toNat + y.2.toNat) (u : Fin (2 * n + 1) → Bool) :
    (riiSign (alternatingCount (insertActive j x.1.1 x.1.2 u)) : ℤ) *
      riiSign (alternatingCount (insertActive j y.1.2 y.2 u)) = moveSign x y := by
  have t (a b : Bool) : turnbackAt (insertActive j a b u) j = a.toNat ∧
      turnbackAt (insertActive j a b u) (j + 1) = b.toNat := by
    constructor <;> rw [turnbackAt, dite_eq_left (by omega)] <;> simp [insertActive]
  have m : IsR3Move j (insertActive j x.1.1 x.1.2 u) (insertActive j y.1.2 y.2 u) :=
    ⟨hj, fun i h₁ h₂ => by simp only [insertActive, h₁, h₂, ite_false], by
      rw [(t _ _).1, (t _ _).2, (t _ _).1, (t _ _).2]; exact h⟩
  rw [m.sign_eq, (t _ _).1, (t _ _).1]
  obtain ⟨⟨a, b⟩, c⟩ := x
  obtain ⟨⟨a', b'⟩, c'⟩ := y
  revert h
  cases a <;> cases b <;> cases b' <;> cases c' <;> simp [moveSign, riiSign]

theorem alternatingCount_pairExternal (a b : Bool) :
    alternatingCount (n := 1) (pairExternal a b) = b.toNat := by
  cases a <;> cases b <;> decide

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C S : Type} [Fintype S] [DecidableEq S]
  (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool}
  (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
    (signedWord true r true true).complex)
  (G : (signedWord (P := P) (k := k) false false false r).complex ⟶
    (signedWord true r false false).complex)
  (hF : Filtered (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm)
    (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm) F.f)
  (hG : Filtered (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm)
    (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm) G.f)
  (hpar : sweepResolutionEntry true r F ((false, false), false) ((false, false), false) =
    sweepResolutionEntry false r G ((false, false), false) ((false, false), false))

include hF hG hpar in
/-- The front and back RIII maps at three neighbouring crossings agree up to the sign of the second
external crossing in equal external degree (MWW Proposition 3.13, lines 686–694). -/
theorem move_sign : gradePart (M := webs (siteWord (P := P) (k := k) e t false true true r))
      (N := webs (siteWord (P := P) (k := k) e t true r true true))
      (fun i => sweepResolutionExternalGrade false true true r (sourceLabels e t r i))
      (fun i => sweepResolutionExternalGrade true r true true (targetLabels e t r i))
      (FoamCat.forgetDegree.mapMat_.map (frontMove e t r F).f) =
    fun i j => moveSign (sourceLabels e t r i) (targetLabels e t r j) •
      gradePart (M := webs (siteWord (P := P) (k := k) e t false true true r))
        (N := webs (siteWord (P := P) (k := k) e t true r true true))
        (fun i => sweepResolutionExternalGrade false false false r (sourceLabels e t r i))
        (fun i => sweepResolutionExternalGrade true r false false (targetLabels e t r i))
        ((siteSourceMatch e t r).pullback (siteTargetMatch e t r) (backMove e t r G).f) i j := by
  have h := (siteComparison e t F G hF hG hpar).agree
  rw [siteComparison_front, siteComparison_back] at h
  refine h.trans (funext fun i => funext fun j => ?_)
  simp only [gradePart, alternatingSign, alternatingCount_pairExternal, moveSign, smul_ite,
    smul_zero]

/-- A map is filtered if it is so without the quantum shifts. -/
theorem filtered_of_forget {X Y : Diagram P k C} {p : X.complex.X.ι → ℤ}
    {p' : Y.complex.X.ι → ℤ} {f : X.complex.X ⟶ Y.complex.X}
    (h : Filtered (M := webs X) (N := webs Y) p p' (FoamCat.forgetDegree.mapMat_.map f)) :
    Filtered p p' f := fun i j hn => h i j fun hz => hn (FoamCat.hom_ext (funext fun σ =>
      funext fun τ => congrArg (fun g : (webs X).X i ⟶ (webs Y).X j => g.val σ τ) hz))

section Placed
variable {D : Type} {X X' Y Y' : Diagram P k C} {H H' : DiagramContext P k C D} {n : ℕ}

/-- The signs of the states do not change which entries vanish. -/
theorem alternatingSign_ne_zero {A : Type*} [Category A] [Preadditive A] {M N : Mat_ A}
    {s : M.ι → Fin (2 * n + 1) → Bool} {t : N.ι → Fin (2 * n + 1) → Bool} {f : M ⟶ N} {i j}
    (h : f i j ≠ 0) : alternatingSign s t f i j ≠ 0 := fun hz => h (by
  have e := congrArg (((riiSign (alternatingCount (s i)) : ℤ) *
    riiSign (alternatingCount (t j))) • ·) hz
  simp only [alternatingSign, smul_smul, smul_zero] at e
  rw [mul_mul_mul_comm, riiSign_sq, riiSign_sq, one_mul, one_smul] at e
  exact e)

/-- Local front and back maps which agree up to a sign in equal external degree give a comparison in
matched exteriors, if the states of the row change by the same sign. -/
def FilteredComparison.placed (m : X.Match X') (l : Y.Match Y') (h : H.Match H')
    (φ : X.complex ⟶ Y.complex) (ψ : X'.complex ⟶ Y'.complex)
    {p q : X.complex.X.ι → ℤ} {p' q' : Y.complex.X.ι → ℤ}
    (hf : Filtered (M := webs X) (N := webs Y) p p' (FoamCat.forgetDegree.mapMat_.map φ.f))
    (hg : Filtered (M := webs X) (N := webs Y) q q' (m.pullback l ψ.f))
    (ε : X.complex.X.ι → Y.complex.X.ι → ℤ) (hε : ∀ i j, ε i j * ε i j = 1)
    (hs : gradePart (M := webs X) (N := webs Y) p p' (FoamCat.forgetDegree.mapMat_.map φ.f) =
      fun i j => ε i j • gradePart (M := webs X) (N := webs Y) q q' (m.pullback l ψ.f) i j)
    (a b : H.SpectatorState → ℤ) (s : (H.plug X).complex.X.ι → Fin (2 * n + 1) → Bool)
    (t : (H.plug Y).complex.X.ι → Fin (2 * n + 1) → Bool)
    (hst : ∀ i j, H.spectatorState X i = H.spectatorState Y j →
      q (H.localState X i) = q' (H.localState Y j) →
        (riiSign (alternatingCount (s i)) : ℤ) * riiSign (alternatingCount (t j)) =
          ε (H.localState X i) (H.localState Y j)) :
    FilteredComparison (M := webs (H.plug X)) (N := webs (H.plug Y)) (addDegree H X a p)
      (addDegree H X b q) (addDegree H Y a p') (addDegree H Y b q') where
  front := FoamCat.forgetDegree.mapMat_.map (H.map φ).f
  back := alternatingSign (M := webs (H.plug X)) (N := webs (H.plug Y)) s t
    ((h.plug m).pullback (h.plug l) (H'.map ψ).f)
  front_filtered := fun i j hn => (filtered_of_forget hf).placed a i j fun hz =>
    hn ((congrArg FoamCat.forgetDegree.map hz).trans (Functor.map_zero _ _ _))
  back_filtered := fun i j hn => by
    have hn' : (h.plug m).pullback (h.plug l) (H'.map ψ).f i j ≠ 0 := fun hz =>
      hn (by simp only [alternatingSign, hz, smul_zero])
    have e : H.spectatorState X i = H.spectatorState Y j := by
      by_contra e
      exact hn' (back_eq_zero m l h fun a => (e a).elim)
    exact add_le_add (congrArg b e).le (hg _ _ fun hz => hn' (back_eq_zero m l h fun _ => hz))
  agree := by
    funext i j
    refine (placed_sign m l h ε hε hs a b i j).trans ?_
    simp only [gradePart, alternatingSign]
    by_cases d : addDegree H X b q i = addDegree H Y b q' j
    · rw [ite_eq_left d, ite_eq_left d]
      by_cases e : H.spectatorState X i = H.spectatorState Y j
      · have d' : q (H.localState X i) = q' (H.localState Y j) := by
          unfold addDegree at d
          rw [e] at d
          exact add_left_cancel d
        rw [hst i j e d']
      · rw [back_eq_zero m l h fun a => (e a).elim, smul_zero, smul_zero]
    · rw [ite_eq_right d, ite_eq_right d, smul_zero]

end Placed

section Row
variable {D : Type} {H H' : DiagramContext P k C D} (h : H.Match H') {n j : ℕ} (hj : j < 2 * n)
  (u : H.SpectatorState → Fin (2 * n + 1) → Bool) (a b : H.SpectatorState → ℤ)

/-- The state of the row before the move. The two active crossings are at `j` and `j + 1`, and the
exterior gives the others. -/
def rowSourceState (j : ℕ)
    (i : (H.plug (siteWord (P := P) (k := k) e t false true true r)).complex.X.ι) :
    Fin (2 * n + 1) → Bool :=
  insertActive j (sourceLabels e t r (H.localState _ i)).1.1
    (sourceLabels e t r (H.localState _ i)).1.2 (u (H.spectatorState _ i))

/-- The state of the row after the move. -/
def rowTargetState (j : ℕ)
    (i : (H.plug (siteWord (P := P) (k := k) e t true r true true)).complex.X.ι) :
    Fin (2 * n + 1) → Bool :=
  insertActive j (targetLabels e t r (H.localState _ i)).1.2
    (targetLabels e t r (H.localState _ i)).2 (u (H.spectatorState _ i))

/-- **One RIII move of the sweep in the row** (MWW Proposition 3.13, lines 686–694). The front and
back maps at three neighbouring crossings are placed in matched exteriors, which contain the other
external crossings. -/
def rowComparison : FilteredComparison
    (M := webs (H.plug (siteWord (P := P) (k := k) e t false true true r)))
    (N := webs (H.plug (siteWord (P := P) (k := k) e t true r true true)))
    (addDegree H _ a fun i => sweepResolutionExternalGrade false true true r (sourceLabels e t r i))
    (addDegree H _ b fun i =>
      sweepResolutionExternalGrade false false false r (sourceLabels e t r i))
    (addDegree H _ a fun i => sweepResolutionExternalGrade true r true true (targetLabels e t r i))
    (addDegree H _ b fun i =>
      sweepResolutionExternalGrade true r false false (targetLabels e t r i)) :=
  FilteredComparison.placed (siteSourceMatch e t r) (siteTargetMatch e t r) h (frontMove e t r F)
    (backMove e t r G) (siteComparison_front e t F G hF hG hpar ▸
      (siteComparison e t F G hF hG hpar).front_filtered)
    (fun i l hn => (siteComparison e t F G hF hG hpar).back_filtered i l (by
      rw [siteComparison_back]
      exact alternatingSign_ne_zero hn))
    (fun i l => moveSign (sourceLabels e t r i) (targetLabels e t r l)) (fun _ _ => moveSign_sq _ _)
    (move_sign e t F G hF hG hpar) a b (rowSourceState e t u j) (rowTargetState e t u j)
    fun i l hs hd => by
      unfold rowSourceState rowTargetState
      rw [hs]
      exact row_sign hj (turnbacks_eq_of_degree r _ _ hd) _

end Row

end ExoticS4.Gl2.Tangle.SweepAround
