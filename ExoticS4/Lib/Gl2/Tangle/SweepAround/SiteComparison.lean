/- The comparison of the RIII moves of the sweep at three neighbouring crossings. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SiteState
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.StateConjugation

/-!
# The comparison of one RIII move of the sweep

The front and back RIII maps at three neighbouring crossings, beside any number of parallel strands,
agree in equal external degree up to the signs of the external crossings (MWW Proposition 3.13,
lines 686–694).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical ReidemeisterThree Movie.MM6 Movie.MM10
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C S : Type} [Fintype S] [DecidableEq S]

/-- The resolutions of a diagram, without their quantum shifts. -/
abbrev webs (X : Diagram P k C) : Mat_ (SupportedCat P k C) :=
  FoamCat.forgetDegree.mapMat_.obj X.complex.X

/-- A matrix keeps labels after the quantum shifts are forgotten. -/
theorem Preserves.forget {X Y : Diagram P k C} {T : Type*} {s : X.complex.X.ι → T}
    {t : Y.complex.X.ι → T} {f : X.complex.X ⟶ Y.complex.X} (h : Preserves s t f) :
    Preserves (M := webs X) (N := webs Y) s t (FoamCat.forgetDegree.mapMat_.map f) := fun i j hn =>
  h i j fun hz => hn ((congrArg FoamCat.forgetDegree.map hz).trans (Functor.map_zero _ _ _))

section Iso
variable {X Y Z W : Diagram P k C} (u : X.complex ≅ Z.complex) (v : Y.complex ≅ W.complex)

/-- A comparison between two changes of cuts which keep the external degrees. -/
def FilteredComparison.conj {p m : Z.complex.X.ι → ℤ} {p' m' : W.complex.X.ι → ℤ}
    {q l : X.complex.X.ι → ℤ} {q' l' : Y.complex.X.ι → ℤ}
    (c : FilteredComparison (M := webs Z) (N := webs W) p m p' m') (hp : Preserves q p u.hom.f)
    (hm : Preserves l m u.hom.f) (hp' : Preserves p' q' v.inv.f) (hm' : Preserves m' l' v.inv.f) :
    FilteredComparison (M := webs X) (N := webs Y) q l q' l' :=
  (FilteredComparison.ofPreserves _ hp.forget hm.forget).comp
    (c.comp (FilteredComparison.ofPreserves _ hp'.forget hm'.forget))

/-- The composite of a map with two changes of cuts, without the quantum shifts. -/
theorem conj_front (g : Z.complex ⟶ W.complex) :
    FoamCat.forgetDegree.mapMat_.map u.hom.f ≫ FoamCat.forgetDegree.mapMat_.map g.f ≫
      FoamCat.forgetDegree.mapMat_.map v.inv.f =
        FoamCat.forgetDegree.mapMat_.map (u.hom ≫ g ≫ v.inv).f :=
  ((FoamCat.forgetDegree.mapMat_.map_comp u.hom.f (g.f ≫ v.inv.f)).trans
    (congrArg (_ ≫ ·) (FoamCat.forgetDegree.mapMat_.map_comp g.f v.inv.f))).symm

end Iso

/-- The resolutions of the three crossings before the move. -/
def sourceWord (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (p q r : Bool)
    (i : (siteWord (P := P) (k := k) e t false p q r).complex.X.ι) :
    (signedWord (P := P) (k := k) false p q r).complex.X.ι := ((i.1.1.1, i.1.2.1), i.2.1)

/-- The resolutions of the three crossings after the move. -/
def targetWord (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (p q r : Bool)
    (i : (siteWord (P := P) (k := k) e t true p q r).complex.X.ι) :
    (signedWord (P := P) (k := k) true p q r).complex.X.ι := ((i.1.1.1, i.1.2.1), i.2.1)

/-- Before the move, the change of cuts to the placed word keeps the resolution of each crossing. -/
theorem sourceIso_preserves (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (p q r : Bool) :
    Preserves (sourceWord (P := P) (k := k) e t p q r)
      ((siteContext e).localState (signedWord false p q r)) (sourceIso e t p q r).hom.f := by
  unfold sourceIso
  exact placedStack_preserves e t (braidCrossing false p) (braidCrossing true q)
    (braidCrossing false r) id

/-- After the move, the recut from the placed word keeps the resolution of every crossing. -/
theorem targetIso_inv_preserves (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (p q r : Bool) :
    Preserves ((siteContext e).localState (signedWord true p q r))
      (targetWord (P := P) (k := k) e t p q r) (targetIso e t p q r).inv.f := by
  unfold targetIso
  exact placedStack_inv_preserves e t (braidCrossing true p) (braidCrossing false q)
    (braidCrossing true r) id

/-- A matrix which keeps a label keeps every function of it. -/
theorem Preserves.label {A : Type*} [Category A] [Preadditive A] {M N : Mat_ A} {T U : Type*}
    {s : M.ι → T} {t : N.ι → T} {f : M ⟶ N} (h : Preserves s t f) (g : T → U) :
    Preserves (fun i => g (s i)) (fun j => g (t j)) f := fun i j hn => congrArg g (h i j hn)

/-- The smoothings of the three crossings before the move. -/
def sourceLabels (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (i : (siteWord (P := P) (k := k) e t false true true r).complex.X.ι) : SweepResolution :=
  (sweepResolutionEquiv (P := P) (k := k) false true true r).symm (sourceWord e t true true r i)

/-- The smoothings of the three crossings after the move. -/
def targetLabels (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) (r : Bool)
    (i : (siteWord (P := P) (k := k) e t true r true true).complex.X.ι) : SweepResolution :=
  (sweepResolutionEquiv (P := P) (k := k) true r true true).symm (targetWord e t r true true i)

/-- The state of two external crossings. -/
def pairExternal (a b : Bool) : Fin (2 * 1 + 1) → Bool := insertActive (n := 1) 0 a b fun _ => false

section Move
variable (e : C ≃ Fin 3 ⊕ S) (t : S → Bool) {r : Bool}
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

/-- The comparison of the front and back RIII maps at three neighbouring crossings
(MWW Proposition 3.13, lines 686–694). -/
def siteComparison : FilteredComparison
    (M := webs (siteWord (P := P) (k := k) e t false true true r))
    (N := webs (siteWord (P := P) (k := k) e t true r true true))
    (fun i => sweepResolutionExternalGrade false true true r (sourceLabels e t r i))
    (fun i => sweepResolutionExternalGrade false false false r (sourceLabels e t r i))
    (fun i => sweepResolutionExternalGrade true r true true (targetLabels e t r i))
    (fun i => sweepResolutionExternalGrade true r false false (targetLabels e t r i)) :=
  FilteredComparison.conj (sourceIso e t true true r) (targetIso e t r true true)
    (placedComparison (n := 1) F G hF hG hpar (siteContextMatch e) (j := 0) (by decide)
      (fun _ _ => false) (fun _ => 0) (fun _ => 0))
    (fun i j h => (congrArg (fun x => sweepResolutionExternalGrade false true true r
      ((sweepResolutionEquiv false true true r).symm x))
        (sourceIso_preserves e t true true r i j h)).trans (zero_add _).symm)
    (fun i j h => (congrArg (fun x => sweepResolutionExternalGrade false false false r
      ((sweepResolutionEquiv false true true r).symm x))
        (sourceIso_preserves e t true true r i j h)).trans (zero_add _).symm)
    (fun i j h => (zero_add _).trans (congrArg (fun x => sweepResolutionExternalGrade true
      r true true ((sweepResolutionEquiv true r true true).symm x))
        (targetIso_inv_preserves e t r true true i j h)))
    (fun i j h => (zero_add _).trans (congrArg (fun x => sweepResolutionExternalGrade true
      r false false ((sweepResolutionEquiv true r true true).symm x))
        (targetIso_inv_preserves e t r true true i j h)))

/-- The front map of the comparison is the front RIII map. -/
theorem siteComparison_front : (siteComparison e t F G hF hG hpar).front =
    FoamCat.forgetDegree.mapMat_.map (frontMove e t r F).f :=
  conj_front (sourceIso e t true true r) (targetIso e t r true true) ((siteContext e).map F)

/-- The back map of the comparison is the back RIII map at matched resolutions, with the signs of
the external crossings. -/
theorem siteComparison_back : (siteComparison e t F G hF hG hpar).back =
    alternatingSign (M := webs (siteWord (P := P) (k := k) e t false true true r))
      (N := webs (siteWord (P := P) (k := k) e t true r true true))
      (fun i => pairExternal (sourceLabels e t r i).1.1 (sourceLabels e t r i).1.2)
      (fun i => pairExternal (targetLabels e t r i).1.2 (targetLabels e t r i).2)
      ((siteSourceMatch e t r).pullback (siteTargetMatch e t r) (backMove e t r G).f) := by
  rw [pullback_backMove]
  exact alternatingSign_conj
    ((sourceIso_preserves e t true true r).label fun x => pairExternal
      ((sweepResolutionEquiv (P := P) (k := k) false true true r).symm x).1.1
      ((sweepResolutionEquiv (P := P) (k := k) false true true r).symm x).1.2).forget
    ((targetIso_inv_preserves e t r true true).label fun x => pairExternal
      ((sweepResolutionEquiv (P := P) (k := k) true r true true).symm x).1.2
      ((sweepResolutionEquiv (P := P) (k := k) true r true true).symm x).2).forget
    (placedBack (siteContextMatch e) G)

end Move

end ExoticS4.Gl2.Tangle.SweepAround
