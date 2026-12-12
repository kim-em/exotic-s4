/- The front and back RIII maps in the two exteriors of the sweep (MWW Proposition 3.13). -/
module

public import ExoticS4.Lib.Gl2.Tangle.CrossingChange
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.AlternatingState
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3SignedComparison

/-!
# Placed RIII moves of the sweep

The front and back diagrams of an RIII move have the same resolutions and opposite signs at the two
external crossings. The local comparison of the two maps carries over to any pair of matched
exteriors, with the phase of the two active crossings.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.ReidemeisterThree
open CategoryTheory Equiv SweepAround

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {D : Type}

/-- The resolutions of a signed word, labelled by the smoothings of its crossings. -/
def sweepResolutionEquiv (w p q r : Bool) :
    SweepResolution ≃ (signedWord (P := P) (k := k) w p q r).complex.X.ι :=
  Equiv.ofBijective _ (sweepResolutionIndex_bijective w p q r)

/-- Two objects with the same web and any shifts are matched. -/
def webMatchOfEq {C E : Type} [Fintype E] [DecidableEq E] {X Y : FoamCat P k C} {W : Web C E}
    {m n : ℤ} (hX : X = ⟨E, W, m⟩) (hY : Y = ⟨E, W, n⟩) : X.WebMatch Y where
  arc := (Equiv.cast (congrArg FoamCat.E hX)).trans (Equiv.cast (congrArg FoamCat.E hY)).symm
  next := by subst hX hY; exact fun _ => rfl
  out := by subst hX hY; exact fun _ => rfl

/-- The web of a resolution, in terms of its smoothing labels. -/
theorem sweepResolutionEquiv_obj (w p q r : Bool)
    (i : (signedWord (P := P) (k := k) w p q r).complex.X.ι) :
    (signedWord (P := P) (k := k) w p q r).complex.X.X i =
      ⟨Arcs, resolution w ((sweepResolutionEquiv w p q r).symm i).1.1
        ((sweepResolutionEquiv w p q r).symm i).1.2 ((sweepResolutionEquiv w p q r).symm i).2,
        (signedWord (P := P) (k := k) w p q r).complex.deg
          (sweepResolutionIndex w p q r ((sweepResolutionEquiv w p q r).symm i))⟩ :=
  (congrArg _ ((sweepResolutionEquiv w p q r).apply_symm_apply i).symm).trans
    (sweepResolutionIndex_obj w p q r _)

/-- Two words with the same crossings and any signs have the same resolutions
(MWW Definition 3.7). -/
def signedWordMatch (w p q r p' q' r' : Bool) : (signedWord (P := P) (k := k) w p q r).Match
    (signedWord w p' q' r') where
  index := (sweepResolutionEquiv w p q r).symm.trans (sweepResolutionEquiv w p' q' r')
  web := fun i => webMatchOfEq (sweepResolutionEquiv_obj w p q r i)
    (sweepResolutionIndex_obj w p' q' r' _)

private theorem entry_eq (s r : Bool) (F : (signedWord (P := P) (k := k) false s s r).complex ⟶
      (signedWord true r s s).complex) (i j) (x y : SweepResolution)
    (hi : sweepResolutionIndex false s s r x = i) (hj : sweepResolutionIndex true r s s y = j)
    (e : ((signedWord (P := P) (k := k) false s s r).complex.X.X i).E = Arcs)
    (f : ((signedWord (P := P) (k := k) true r s s).complex.X.X j).E = Arcs) (σ τ) :
    (F.f i j).val (σ ∘ Equiv.cast e) (τ ∘ Equiv.cast f) = sweepResolutionEntry s r F x y σ τ := by
  subst hi hj
  rfl

/-- **MWW Proposition 3.13** (lines 686–694) for a placed RIII move. Let `F` and `G` be filtered
chain maps for the front and back passages that agree on the parallel resolution (lines 612–621),
placed in matched exteriors. In equal external degree their entries at matched resolutions agree up
to the phase of the two active crossings. -/
theorem placed_entry_eq_phase_mul (r : Bool)
    (F : (signedWord (P := P) (k := k) false true true r).complex ⟶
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
    {H H' : DiagramContext P k (Fin 3) D} (h : H.Match H')
    (i : (H.plug (signedWord false true true r)).complex.X.ι)
    (j : (H.plug (signedWord true r true true)).complex.X.ι) (x y : SweepResolution)
    (hx : H.localState _ i = sweepResolutionIndex false true true r x)
    (hy : H.localState _ j = sweepResolutionIndex true r true true y)
    (hxy : sweepEqualGradePair x y) (σ τ) :
    ((H.map F).f i j).val
        (σ ∘ ((h.plug (signedWordMatch false true true r false false r)).web i).arc)
        (τ ∘ ((h.plug (signedWordMatch true r true true r false false)).web j).arc) =
      sweepExternalPhase x y * ((H'.map G).f
        ((h.plug (signedWordMatch false true true r false false r)).index i)
        ((h.plug (signedWordMatch true r true true r false false)).index j)).val σ τ := by
  refine h.map_entry _ _ F G _ i j (fun σ τ => ?_) σ τ
  generalize H.localState _ i = a at *
  generalize H.localState _ j = b at *
  have ha : (sweepResolutionEquiv false true true r).symm a = x :=
    (Equiv.symm_apply_eq _).mpr hx
  have hb : (sweepResolutionEquiv true r true true).symm b = y :=
    (Equiv.symm_apply_eq _).mpr hy
  have key := SweepCoefficients.sweepEqualGradeEntry_eq_phase_smul r F G hF hG hpar x y
  rw [sweepEqualGradeEntry, sweepEqualGradeEntry,
    ite_eq_left ((sweepEqualGradePair_iff (P := P) (k := k) true r x y).mpr hxy).2,
    ite_eq_left ((sweepEqualGradePair_iff (P := P) (k := k) false r x y).mpr hxy).2] at key
  have e₁ := congrArg FoamCat.E (sweepResolutionEquiv_obj (P := P) (k := k) false true true r a)
  have e₂ := congrArg FoamCat.E (sweepResolutionEquiv_obj (P := P) (k := k) true r true true b)
  have f₁ := congrArg FoamCat.E (sweepResolutionIndex_obj (P := P) (k := k) false false false r
    ((sweepResolutionEquiv false true true r).symm a))
  have f₂ := congrArg FoamCat.E (sweepResolutionIndex_obj (P := P) (k := k) true r false false
    ((sweepResolutionEquiv true r true true).symm b))
  have h₁ := entry_eq true r F a b x y hx.symm hy.symm e₁ e₂
    (σ ∘ (Equiv.cast f₁).symm) (τ ∘ (Equiv.cast f₂).symm)
  have h₂ := entry_eq false r G _ _ x y (congrArg _ ha.symm) (congrArg _ hb.symm) f₁ f₂
    (σ ∘ (Equiv.cast f₁).symm) (τ ∘ (Equiv.cast f₂).symm)
  have hσ : (σ ∘ (Equiv.cast f₁).symm) ∘ Equiv.cast f₁ = σ :=
    funext fun z => congrArg σ ((Equiv.cast f₁).symm_apply_apply z)
  have hτ : (τ ∘ (Equiv.cast f₂).symm) ∘ Equiv.cast f₂ = τ :=
    funext fun z => congrArg τ ((Equiv.cast f₂).symm_apply_apply z)
  rw [hσ, hτ] at h₂
  exact h₁.trans ((congrFun (congrFun key _) _).trans (congrArg _ h₂.symm))

end ExoticS4.Gl2.Tangle.ReidemeisterThree
