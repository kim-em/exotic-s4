/- The RII removals at the bottom of the sweep (MWW Lemma 3.11, Theorem 3.3, lines 709–739). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BigonRemoval
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.PairCancel
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R2AntiparallelSign
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM4

/-!
# The RII removal of a bigon around a closed strand

Two crossings of opposite signs around a closed strand, with a diagram beside it between them,
cancel: up to the changes of cuts `bigonReordering` and `removalReordering`, this is the
antiparallel RII move spliced into the neighbouring strand (`bottomCancel`). The inverse of the
cancellation is its transpose, with the sign minus one at the two oriented smoothings of the bigon
(`bottomCancel_sign`).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv Diagram MovieTool ReidemeisterDiagram

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- The antiparallel RII equivalence, between the diagrams of the move. -/
def antiparallelCancel : Cx.HEquiv (antiparallelBigon (P := P) (k := k)).complex
    (r2Strands (P := P) (k := k)).complex :=
  FoamCat.antiparallelEquiv

/-- The inverse of the antiparallel RII removal is its transpose, with the sign minus one at the
two oriented smoothings. -/
theorem TransposeSign.antiparallel :
    TransposeSign (antiparallelCancel (P := P) (k := k)).hom.f antiparallelCancel.inv.f
      FoamCat.RII.orientedSign := by
  unfold antiparallelCancel
  rw [Movie.MM4.equiv_hom, Movie.MM4.equiv_inv]
  intro i j σ τ
  exact congrFun₂ (FoamCat.RII.antiparallelInclusion_val (P := P) (k := k) i) τ σ

variable {C B B' : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
  (s : C → Bool) (e : C ≃ B ⊕ Unit) (e' : B ≃ B' ⊕ Unit) (o p : Bool)
  (W : Diagram P k B) (hc : s (closedStrand e) = !o)
  (hb : s (openStrand e (closedStrand e')) = o)

/-- The bigon spliced into the closed strand of `e'`. -/
abbrev bottomContext : DiagramContext P k Bool B :=
  bigonContext (closedStrand e') (p ^^ o) (padded s e W)

/-- Two crossings of opposite signs around the closed strand of `e`, with `W` beside it between
them, cancel: what is left is `W`, padded by parallel strands and closed at the strand of `e'`,
beside a strand on its own. -/
def bottomCancel : Cx.HEquiv (aroundStack s e (closedStrand e') p W).complex
    (beside e' (.close (closedCuts e') (padded s e W))).complex :=
  (Cx.HEquiv.ofIso (bigonReordering s e (closedStrand e') o W p hc hb).iso).trans
    (((bottomContext s e e' o p W).mapHEquiv antiparallelCancel).trans
      (Cx.HEquiv.ofIso (removalReordering e' (p ^^ o) (padded s e W)).iso))

/-- The resolution of the bigon at a resolution of the two crossings. -/
def bottomState (i : (aroundStack s e (closedStrand e') p W).complex.X.ι) : Bool × Bool :=
  (bottomContext s e e' o p W).localState antiparallelBigon
    ((bigonReordering s e (closedStrand e') o W p hc hb).vertex i)

/-- The inverse of the cancellation is its transpose, with the sign minus one at the two oriented
smoothings of the bigon. -/
theorem bottomCancel_sign : TransposeSign (bottomCancel s e e' o p W hc hb).hom.f
    (bottomCancel s e e' o p W hc hb).inv.f
      (fun i => FoamCat.RII.orientedSign (bottomState s e e' o p W hc hb i)) := by
  have h₁ := TransposeSign.reordering (bigonReordering s e (closedStrand e') o W p hc hb)
  have h₂ := (TransposeSign.antiparallel (P := P) (k := k)).map (bottomContext s e e' o p W)
  have h₃ := TransposeSign.reordering (removalReordering e' (p ^^ o) (padded s e W))
  have h₄ := h₂.comp h₃ (t := fun _ => 1) fun _ _ _ => rfl
  have h₅ := h₁.comp h₄
    (t := fun i => FoamCat.RII.orientedSign (bottomState s e e' o p W hc hb i) * 1)
    (preserves_reordering _ fun _ => rfl)
  intro i j σ τ
  exact (h₅ i j σ τ).trans (congrArg (· * _) ((one_mul _).trans (mul_one _)))

/-- With the upper crossing positive, the resolution of the bigon is that of the upper crossing,
then that of the lower one. -/
theorem bottomState_true (i) : bottomState s e e' o true W hc hb i =
    ((aroundStack s e (closedStrand e') true W).bits i (.inl (.inl ())),
      (aroundStack s e (closedStrand e') true W).bits i (.inr ())) := rfl

/-- With the upper crossing negative, the resolution of the bigon is that of the lower crossing,
then that of the upper one. -/
theorem bottomState_false (i) : bottomState s e e' o false W hc hb i =
    ((aroundStack s e (closedStrand e') false W).bits i (.inr ()),
      (aroundStack s e (closedStrand e') false W).bits i (.inl (.inl ()))) := rfl

/-- The antiparallel RII removal vanishes unless exactly one crossing of the bigon has its second
smoothing. -/
theorem antiparallelCancel_support : Preserves (fun q : Bool × Bool => q.1 ≠ q.2)
    (fun _ => True) (antiparallelCancel (P := P) (k := k)).hom.f := by
  unfold antiparallelCancel
  rw [Movie.MM4.equiv_hom]
  rintro ⟨_ | _, _ | _⟩ j h
  · exact (h rfl).elim
  · exact eq_true Bool.false_ne_true
  · exact eq_true Bool.false_ne_true.symm
  · exact (h rfl).elim

/-- The cancellation vanishes unless exactly one crossing of the bigon has its second smoothing. -/
theorem bottomCancel_support :
    Preserves (fun i => (bottomState s e e' o p W hc hb i).1 ≠ (bottomState s e e' o p W hc hb i).2)
      (fun _ => True) (bottomCancel s e e' o p W hc hb).hom.f :=
  (preserves_reordering (bigonReordering s e (closedStrand e') o W p hc hb)
    (t := fun j => ((bottomContext s e e' o p W).localState antiparallelBigon j).1 ≠
      ((bottomContext s e e' o p W).localState antiparallelBigon j).2) fun _ => rfl).comp
    ((preserves_localState antiparallelCancel_support (bottomContext s e e' o p W)).comp
      (preserves_reordering (removalReordering e' (p ^^ o) (padded s e W))
        (s := fun _ => True) (t := fun _ => True) fun _ => rfl))

end ExoticS4.Gl2.Tangle.SweepAround
