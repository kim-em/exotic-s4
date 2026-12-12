/- The sign between the front and back RIII maps from `121` to `212`. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ReverseMove
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.RowComparison

/-!
# The sign of the RIII moves from `121` to `212`

The comparison of the front and back maps from `121` to `212`, at matched resolutions of the two
words and with the external degrees of MWW (lines 686–694).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory ReidemeisterThree
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

private theorem entry_eq (s r : Bool) (F : (signedWord (P := P) (k := k) true r s s).complex ⟶
      (signedWord false s s r).complex) (i j) (x y : SweepResolution)
    (hi : sweepResolutionIndex true r s s y = i) (hj : sweepResolutionIndex false s s r x = j)
    (e : ((signedWord (P := P) (k := k) true r s s).complex.X.X i).E = Arcs)
    (f : ((signedWord (P := P) (k := k) false s s r).complex.X.X j).E = Arcs) (σ τ) :
    (F.f i j).val (σ ∘ Equiv.cast e) (τ ∘ Equiv.cast f) = reverseEntry s r F x y σ τ := by
  subst hi hj
  rfl

/-- Entries which agree up to a sign in the labels of the arcs agree up to it as maps of webs. -/
private theorem smul_of_entries {C A B : Type} {X X' Y Y' : Diagram P k C} {m : X.Match X'}
    {l : Y.Match Y'} (hm : KeepsArcs m) (hl : KeepsArcs l) (F : X.complex ⟶ Y.complex)
    (G : X'.complex ⟶ Y'.complex) (c : ℤ) (i : X.complex.X.ι) (j : Y.complex.X.ι)
    (e₁ : (X.complex.X.X i).E = A) (e₂ : (Y.complex.X.X j).E = B)
    (f₁ : (X'.complex.X.X (m.index i)).E = A) (f₂ : (Y'.complex.X.X (l.index j)).E = B)
    (h : ∀ σ τ, (F.f i j).val (σ ∘ Equiv.cast e₁) (τ ∘ Equiv.cast e₂) =
      (c : R) * (G.f (m.index i) (l.index j)).val (σ ∘ Equiv.cast f₁) (τ ∘ Equiv.cast f₂)) :
    (FoamCat.forgetDegree.mapMat_.map F.f : webs X ⟶ webs Y) i j = c • m.pullback l G.f i j := by
  subst e₁ e₂
  obtain ⟨a, u⟩ := hm i
  obtain ⟨b, v⟩ := hl j
  refine Subtype.ext (funext fun σ => funext fun τ => (h σ τ).trans ?_)
  refine Eq.trans ?_ (zsmul_eq_mul _ _).symm
  refine congrArg ((c : R) * ·) (congrArg₂ (G.f (m.index i) (l.index j)).val ?_ ?_)
  · exact (congrArg (fun w : _ ≃ _ => σ ∘ w.symm) u).symm
  · exact (congrArg (fun w : _ ≃ _ => τ ∘ w.symm) v).symm

/-- The smoothings of the crossings of `121`. -/
def leftLabels (r : Bool) (i : (signedWord (P := P) (k := k) true r true true).complex.X.ι) :
    SweepResolution := (sweepResolutionEquiv true r true true).symm i

/-- The smoothings of the crossings of `212`. -/
def rightLabels (r : Bool) (i : (signedWord (P := P) (k := k) false true true r).complex.X.ι) :
    SweepResolution := (sweepResolutionEquiv false true true r).symm i

/-- The sign between the front and back RIII maps from `121` to `212`. -/
def reverseSign (y x : SweepResolution) : ℤ := riiSign (x.1.1.toNat + y.1.2.toNat)

variable {r : Bool}
  (F : (signedWord (P := P) (k := k) true r true true).complex ⟶
    (signedWord false true true r).complex)
  (G : (signedWord (P := P) (k := k) true r false false).complex ⟶
    (signedWord false false false r).complex)
  (hF : Filtered (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm)
    (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm) F.f)
  (hG : Filtered (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm)
    (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm) G.f)
  (hpar : reverseEntry true r F ((false, false), false) ((false, false), false) =
    reverseEntry false r G ((false, false), false) ((false, false), false))

/-- The back map at the resolutions of the front words. -/
abbrev reverseBack : webs (signedWord (P := P) (k := k) true r true true) ⟶
    webs (signedWord false true true r) :=
  (signedWordMatch true r true true r false false).pullback
    (signedWordMatch false true true r false false r) G.f

include hF hG hpar in
/-- **MWW Proposition 3.13** for the moves from `121` to `212`: in equal external degree the front
and back maps agree up to a sign at matched resolutions. -/
theorem reverse_sign : gradePart (M := webs (signedWord (P := P) (k := k) true r true true))
      (N := webs (signedWord (P := P) (k := k) false true true r))
      (fun i => sweepResolutionExternalGrade true r true true (leftLabels r i))
      (fun i => sweepResolutionExternalGrade false true true r (rightLabels r i))
      (FoamCat.forgetDegree.mapMat_.map F.f) =
    fun i j => reverseSign (leftLabels r i) (rightLabels r j) •
      gradePart (M := webs (signedWord (P := P) (k := k) true r true true))
        (N := webs (signedWord (P := P) (k := k) false true true r))
        (fun i => sweepResolutionExternalGrade true r false false (leftLabels r i))
        (fun i => sweepResolutionExternalGrade false false false r (rightLabels r i))
        (reverseBack G) i j := by
  funext i j
  have hi : sweepResolutionIndex true r true true (leftLabels r i) = i :=
    (sweepResolutionEquiv true r true true).apply_symm_apply i
  have hj : sweepResolutionIndex false true true r (rightLabels r j) = j :=
    (sweepResolutionEquiv false true true r).apply_symm_apply j
  have d₁ := sweepEqualGradePair_iff (P := P) (k := k) true r (rightLabels r j) (leftLabels r i)
  have d₂ := sweepEqualGradePair_iff (P := P) (k := k) false r (rightLabels r j) (leftLabels r i)
  by_cases hxy : sweepEqualGradePair (rightLabels r j) (leftLabels r i)
  · rw [gradePart, gradePart, ite_eq_left (d₁.mpr hxy).2.symm, ite_eq_left (d₂.mpr hxy).2.symm]
    have key := reverseEntry_eq_phase_smul r F G hF hG hpar _ _ hxy
    have e₁ := congrArg FoamCat.E (sweepResolutionEquiv_obj (P := P) (k := k) true r true true i)
    have e₂ := congrArg FoamCat.E (sweepResolutionEquiv_obj (P := P) (k := k) false true true r j)
    have f₁ := congrArg FoamCat.E
      (sweepResolutionIndex_obj (P := P) (k := k) true r false false (leftLabels r i))
    have f₂ := congrArg FoamCat.E
      (sweepResolutionIndex_obj (P := P) (k := k) false false false r (rightLabels r j))
    refine smul_of_entries (A := Arcs) (B := Arcs) (keepsArcs_signedWordMatch _ _ _ _ _ _ _)
      (keepsArcs_signedWordMatch _ _ _ _ _ _ _) F G _ i j e₁ e₂ f₁ f₂
      fun σ τ => ?_
    refine (entry_eq true r F i j _ _ hi hj _ _ σ τ).trans ((congrFun₂ key σ τ).trans ?_)
    refine congrArg₂ (· * ·) ?_ (entry_eq false r G _ _ _ _ rfl rfl _ _ σ τ).symm
    simp only [sweepExternalPhase, reverseSign, riiSign, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · have z₁ (hg : sweepResolutionExternalGrade true r true true (leftLabels r i) =
        sweepResolutionExternalGrade false true true r (rightLabels r j)) : F.f i j = 0 := by
      by_contra hn
      have hd := (F.deg i j hn).trans (add_zero _)
      rw [← hi, ← hj] at hd
      exact hxy (d₁.mp ⟨hd.symm, hg.symm⟩)
    have z₂ (hg : sweepResolutionExternalGrade true r false false (leftLabels r i) =
        sweepResolutionExternalGrade false false false r (rightLabels r j)) :
        reverseBack G i j = 0 := by
      by_contra hn
      exact hxy (d₂.mp ⟨((G.deg _ _ (Diagram.Match.pullback_ne_zero hn)).trans
        (add_zero _)).symm, hg.symm⟩)
    simp only [gradePart]
    split_ifs with h₁ h₂ h₂
    · rw [z₂ h₂, smul_zero]
      exact (congrArg FoamCat.forgetDegree.map (z₁ h₁)).trans (Functor.map_zero _ _ _)
    · rw [smul_zero]
      exact (congrArg FoamCat.forgetDegree.map (z₁ h₁)).trans (Functor.map_zero _ _ _)
    · rw [z₂ h₂, smul_zero]
    · rw [smul_zero]

end ExoticS4.Gl2.Tangle.SweepAround
