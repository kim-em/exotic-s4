/- A word of the sweep beside parallel strands (MWW (3.1), lines 410–441). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SiteState
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepIso

/-!
# Words beside parallel strands

A word of crossings which avoids some strands is a word on the other strands, beside parallel
strands, up to a change of cuts. The change of cuts has the same entries in the front and back
diagrams and keeps the weights. In the sweep the braid lies beside the moving strand before the
RI move (MWW (3.1), lines 410–441).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B S : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
  [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)

/-- Parallel strands beside parallel strands. -/
def strandsBeside : FoamCat.Beside (strands (P := P) (k := k) (C := C)) (strands (C := B))
    (strands (C := S)) e where
  arcs := e
  web := by
    refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
    · exact one_beside e x
    · change e c = (Function.Embedding.refl B).sumMap (Function.Embedding.refl S) (e c)
      rcases e c with x | x <;> rfl
  shift := (add_zero _).symm

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S] in
/-- Two flat webs side by side have no differential. -/
theorem single_tensor_d {C₁ C₂ : Type} (Y : FoamCat P k C₁) (Z : FoamCat P k C₂)
    (x y : (Cx.single Y 0).X.ι × (Cx.single Z 0).X.ι) :
    (FoamCat.tensor.tensor (Cx.single Y 0) (Cx.single Z 0)).d x y = 0 := by
  have h₁ : (Cx.single Y 0).d x.1 y.1 = 0 := rfl
  have h₂ : (Cx.single Z 0).d x.2 y.2 = 0 := rfl
  change FoamCat.tensor.map ((Cx.single Y 0).d x.1 y.1)
    ((𝟙 (Cx.single Z 0).X : (Cx.single Z 0).X ⟶ _) x.2 y.2) +
      FoamCat.tensor.map ((Cx.single Y 0).sgn x.1 y.1) ((Cx.single Z 0).d x.2 y.2) = 0
  rw [h₁, h₂, Pairing.map_zero_left, Pairing.map_zero_right, add_zero]

omit [Fintype C] [DecidableEq C] in
/-- Parallel strands beside parallel strands have no differential. -/
theorem beside_strands_d
    (x y : (beside e (strandsDiagram (P := P) (k := k) (C := B))).complex.X.ι) :
    (beside e (strandsDiagram (P := P) (k := k) (C := B))).complex.d x y = 0 := by
  change (FoamCat.reindex e.toEmbedding).map
    ((FoamCat.tensor.tensor (Cx.single strands 0) (Cx.single (strands (C := S)) 0)).d x y) = 0
  rw [single_tensor_d strands strands x y, Functor.map_zero]

/-- Parallel strands are parallel strands beside parallel strands, up to a change of cuts. -/
def strandsRecut : CubeRecut (strandsDiagram (P := P) (k := k) (C := C)).complex
    (beside e (strandsDiagram (C := B))).complex where
  vertex := ((Equiv.prodPUnit PUnit.{1}).symm : PUnit.{1} ≃ PUnit.{1} × PUnit.{1})
  term _ := (strandsBeside e).recut
  degree _ := add_zero _
  edge _ _ := Limits.zero_comp.trans
    ((congrArg (_ ≫ ·) (beside_strands_d e _ _)).trans Limits.comp_zero).symm

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] in
/-- A map into a diagram beside parallel strands has the same entries as itself, for the trivial
matches. -/
theorem sameEntries_refl_beside {X : Diagram P k C} {Y : Diagram P k B}
    (f : X.complex.X ⟶ (beside e Y).complex.X) :
    SameEntries (.refl X) (besideMatch e (.refl Y)) f f := by
  refine funext fun i => funext fun j => Subtype.ext (funext fun σ => funext fun τ => ?_)
  change (f i j).val (σ ∘ (Equiv.refl _).symm) (τ ∘ (sumCongr (Equiv.refl _) (Equiv.refl _)).symm) =
    (f i j).val σ τ
  exact congrArg ((f i j).val σ) (funext fun x => by rcases x with x | x <;> rfl)

/-- A crossing of the sweep, on the strands of `C` which are strands of `B`. -/
def SweepLetter.lift (x : SweepLetter B) : SweepLetter C :=
  ⟨e.symm (.inl x.fst), e.symm (.inl x.snd), fun h => x.ne (Sum.inl_injective (e.symm.injective h)),
    x.kind⟩

/-- A crossing of the sweep is a crossing beside the other strands. -/
def letterBeside (x : SweepLetter B) : SweepIso ((x.lift e).change (P := P) (k := k))
    (besideMatch e x.change) (x.lift e).weight (fun i => x.weight i.1) :=
  match x with
  | ⟨a, b, h, .external c⟩ =>
    have ha : e (e.symm (.inl a)) = .inl a := e.apply_symm_apply _
    have hb : e (e.symm (.inl b)) = .inl b := e.apply_symm_apply _
    ⟨(crossingBeside e (SweepLetter.lift e ⟨a, b, h, .external c⟩).ne h ha hb true).iso,
      (crossingBeside e (SweepLetter.lift e ⟨a, b, h, .external c⟩).ne h ha hb false).iso,
      crossingBeside_sameEntries e _ h ha hb,
      (crossingBeside_preserves e _ h ha hb true).postcomp _⟩
  | ⟨a, b, h, .internal r⟩ =>
    have ha : e (e.symm (.inl a)) = .inl a := e.apply_symm_apply _
    have hb : e (e.symm (.inl b)) = .inl b := e.apply_symm_apply _
    ⟨(crossingBeside e (SweepLetter.lift e ⟨a, b, h, .internal r⟩).ne h ha hb r).iso,
      (crossingBeside e (SweepLetter.lift e ⟨a, b, h, .internal r⟩).ne h ha hb r).iso,
      sameEntries_refl_beside e _, (crossingBeside_preserves e _ h ha hb r).postcomp _⟩

variable (q : B → Bool) (t : S → Bool)

/-- Stacking beside parallel strands, as isomorphisms which keep the weights. -/
def besideStackIso {X X' Y Y' : Diagram P k B} (m : X.Match X') (l : Y.Match Y')
    (hl : l.SameParity) (g : X.complex.X.ι → SweepWeight) (d : Y.complex.X.ι → SweepWeight) :
    SweepIso (stackMatch (Sum.elim q t ∘ e) (besideMatch e m) (besideMatch e l))
      (besideMatch e (stackMatch q m l)) (stackWeight _ (fun i => g i.1) fun i => d i.1)
      (fun i => stackWeight q g d i.1) where
  front := besideStack e q t X Y
  back := besideStack e q t X' Y'
  same := besideStack_sameEntries e q t m l hl
  keeps := besideStack_preserves e q t X Y fun i => g i.1 + d i.2

/-- A word on the strands of `B` is a word on all the strands, beside the other strands. -/
def wordBeside : (w : List (SweepLetter B)) →
    SweepIso (wordMatch (P := P) (k := k) (Sum.elim q t ∘ e) (w.map (SweepLetter.lift e)))
      (besideMatch e (wordMatch q w)) (wordWeight _ (w.map (SweepLetter.lift e)))
      (fun i => wordWeight q w i.1)
  | [] => ⟨(strandsRecut e).iso, (strandsRecut e).iso, sameEntries_refl_beside e _,
      fun _ _ _ => rfl⟩
  | x :: w => (SweepIso.stack _ (letterBeside e x) (wordBeside w)).trans
      (besideStackIso e q t x.change (wordMatch q w) (wordMatch_sameParity q w) x.weight
        (wordWeight q w))

end ExoticS4.Gl2.Tangle.SweepAround
