/- The cancellation of two opposite crossings of the same strands. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.MirrorExchange

/-!
# The RII move of two external crossings

A positive crossing above a negative crossing of the same two strands cancels. The cancellation is
that of K.7.r2.sign beside the other strands, so it is a signed transpose with palindromic support.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical Diagram
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type} [Fintype C] [DecidableEq C] {s : C → Bool}

/-- A cancellation of a positive crossing above a negative one, with the signs and the support of
the parallel RII maps (MWW Lemmas 3.10 and 3.11, lines 579–601). -/
structure StrandCancel (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] (s : C → Bool)
    {a b : C} (h : a ≠ b) where
  /-- The RII equivalence. -/
  equiv : Cx.HEquiv (stack s (strandCrossing (P := P) (k := k) h true)
    (strandCrossing h false)).complex (strandsDiagram (C := C)).complex
  sign : TransposeSign equiv.hom.f equiv.inv.f fun i : Bool × Bool =>
    FoamCat.RII.Parallel.turnbackSign i
  support : Preserves (fun i : Bool × Bool => i.1 ≠ i.2) (fun _ => True) equiv.hom.f

namespace StrandCancel

/-- Change the presentation of both crossings. -/
def recut {a b : C} (h : a ≠ b) {X Y : Diagram P k C}
    (u : CubeRecut (strandCrossing (P := P) (k := k) h true).complex X.complex)
    (v : CubeRecut (strandCrossing (P := P) (k := k) h false).complex Y.complex)
    (e : Cx.HEquiv (stack s X Y).complex (strandsDiagram (C := C)).complex)
    {p : X.complex.X.ι × Y.complex.X.ι → Bool × Bool}
    (hp : ∀ i j, p (u.vertex i, v.vertex j) = (i, j))
    (hs : TransposeSign e.hom.f e.inv.f fun i => FoamCat.RII.Parallel.turnbackSign (p i))
    (hq : Preserves (fun i => (p i).1 ≠ (p i).2) (fun _ => True) e.hom.f) :
    StrandCancel P k s h := by
  let X₀ := strandCrossing (P := P) (k := k) h true
  let Y₀ := strandCrossing (P := P) (k := k) h false
  let f := (Vertical.above s Y₀).mapIso (X := X₀) (Y := X) u.iso
  let g := (Vertical.below s X).mapIso (X := Y₀) (Y := Y) v.iso
  have pf : Preserves (fun i : Bool × Bool => i) (fun i : X.complex.X.ι × Bool =>
      p (i.1, v.vertex i.2)) f.hom.f := fun i j hn => by
    have e₁ : u.vertex i.1 = j.1 := preserves_localState (X := X₀) (Y := X) (φ := u.iso.hom)
      (preserves_recut u (s := u.vertex) (t := id) fun _ => rfl) (Vertical.above s Y₀) i j hn
    have e₂ : i.2 = j.2 := congrArg Prod.snd
      ((Vertical.above s Y₀).map_preserves_spectator (X := X₀) (Y := X) u.iso.hom i j hn)
    change i = p (j.1, v.vertex j.2)
    rw [← e₁, ← e₂]
    exact (hp i.1 i.2).symm
  have pg : Preserves (fun i : X.complex.X.ι × Bool => p (i.1, v.vertex i.2)) p g.hom.f :=
    fun i j hn => by
      have e₁ : v.vertex i.2 = j.2 := preserves_localState (X := Y₀) (Y := Y) (φ := v.iso.hom)
        (preserves_recut v (s := v.vertex) (t := id) fun _ => rfl) (Vertical.below s X) i j hn
      have e₂ : i.1 = j.1 := congrArg Prod.fst
        ((Vertical.below s X).map_preserves_spectator (X := Y₀) (Y := Y) v.iso.hom i j hn)
      change p (i.1, v.vertex i.2) = p (j.1, j.2)
      rw [e₁, e₂]
  have tf : TransposeSign f.hom.f f.inv.f fun _ => 1 :=
    TransposeSign.map (X := X₀) (Y := X) (φ := u.iso.hom) (ψ := u.iso.inv) (TransposeSign.recut u)
      (Vertical.above s Y₀)
  have tg : TransposeSign g.hom.f g.inv.f fun _ => 1 :=
    TransposeSign.map (X := Y₀) (Y := Y) (φ := v.iso.hom) (ψ := v.iso.inv) (TransposeSign.recut v)
      (Vertical.below s X)
  refine ⟨(Cx.HEquiv.ofIso (f ≪≫ g)).trans e, ?_, ?_⟩
  · exact ((tf.comp tg (t := fun _ => 1) fun _ _ _ => rfl).comp hs
      ((pf.comp pg).postcomp FoamCat.RII.Parallel.turnbackSign)).congr fun i => by
        rw [one_mul, one_mul]
        rfl
  · exact ((pf.comp pg).postcomp fun q : Bool × Bool => q.1 ≠ q.2).comp hq

/-- The strands `a` and `b` beside the other ones. -/
def split {a b : C} (h : a ≠ b) : {e : C ≃ Bool ⊕ {c // ¬ (c = a ∨ c = b)} //
    e a = .inl false ∧ e b = .inl true} := by
  let f : C → Bool ⊕ {c // ¬ (c = a ∨ c = b)} := fun c =>
    if ha : c = a then .inl false else if hb : c = b then .inl true else
      .inr ⟨c, not_or.mpr ⟨ha, hb⟩⟩
  let g : Bool ⊕ {c // ¬ (c = a ∨ c = b)} → C := Sum.elim (fun i => bif i then b else a) Subtype.val
  refine ⟨⟨f, g, fun c => ?_, fun x => ?_⟩, ?_, ?_⟩
  · by_cases ha : c = a
    · simp [f, g, ha]
    · by_cases hb : c = b
      · simp [f, g, hb, h.symm]
      · simp [f, g, ha, hb]
  · rcases x with (_ | _) | ⟨c, hc⟩
    · simp [f, g]
    · simp [f, g, h.symm]
    · obtain ⟨ha, hb⟩ := not_or.mp hc
      simp [f, g, ha, hb]
  · simp [f]
  · simp [f, h.symm]

/-- The cancellation, if the outer ends of the cuts are kept on the sides `true` and `false`. -/
def ofSides {a b : C} (h : a ≠ b) (ha : s a = true) (hb : s b = false) :
    StrandCancel P k s h := by
  let e := (split h).val
  have ea := (split h).property.1
  have eb := (split h).property.2
  have hs : Sum.elim pairSide (s ∘ e.symm ∘ Sum.inr) ∘ e = s := funext fun c => by
    obtain ⟨c, rfl⟩ := e.symm.surjective c
    rw [Function.comp_apply, Equiv.apply_symm_apply]
    rcases c with (_ | _) | c
    · rw [← ea, e.symm_apply_apply, ha, ea]; rfl
    · rw [← eb, e.symm_apply_apply, hb, eb]; rfl
    · rfl
  refine hs ▸ recut h (crossingBeside e h Bool.false_ne_true ea eb true)
    (crossingBeside e h Bool.false_ne_true ea eb false)
    (besideCancel e (s ∘ e.symm ∘ Sum.inr) pairSide pairCancel)
    (p := fun i => (i.1.1, i.2.1)) (fun _ _ => rfl) ?_ ?_
  · exact (besideCancel_sign e _ pairSide pairCancel_sign).congr fun i =>
      congrArg FoamCat.RII.Parallel.turnbackSign (pairState_eq (P := P) (k := k) i.1.1 i.2.1)
  · intro i j hn
    exact (congrArg (fun p : Bool × Bool => p.1 ≠ p.2)
      (pairState_eq (P := P) (k := k) i.1.1 i.2.1)).symm.trans
      (besideCancel_support e _ pairSide pairCancel_support i j hn)

/-- A positive crossing above a negative crossing of neighbouring strands cancels. -/
def ofNeighbours {a b : C} (h : a ≠ b) (hs : s b = !s a) : StrandCancel P k s h :=
  if ha : s a = true then ofSides h ha (hs.trans (congrArg _ ha)) else
    have ha : s a = false := Bool.eq_false_iff.mpr ha
    let c := ofSides (P := P) (k := k) (s := s) h.symm (hs.trans (congrArg _ ha)) ha
    recut h (crossingOrder h true) (crossingOrder h false) c.equiv (p := id) (fun _ _ => rfl)
      c.sign c.support

variable {a b : C} (h : a ≠ b) (hs : s b = !s a) (c d : Bool)

/-- The weight of the resolutions of a negative external crossing above the positive one which
cancels it, in the front diagram. Whether each of them is counted is given by `c` and `d`. -/
def frontWeight (i : (stack s (strandCrossing (P := P) (k := k) h false)
    (strandCrossing h true)).complex.X.ι) : SweepWeight :=
  (if turnback h false i.1 then (-1, 1, .ofMul (if c then -1 else 1)) else 0) +
    (CrossingKind.external d).weight (turnback h true i.2)

/-- The front RII equivalence: the mirror image of the back one. -/
def front : Cx.HEquiv (stack s (strandCrossing (P := P) (k := k) h false)
    (strandCrossing h true)).complex (strandsDiagram (C := C)).complex :=
  ((IsMirror.changeBack h).stack s (IsMirror.change h)).equiv IsMirror.strands
    (ofNeighbours (P := P) (k := k) h hs).equiv

/-- **MWW Lemmas 3.10 and 3.11** (lines 579–601) for two cancelling external crossings, exactly one
of which is counted: the front and back RII removals agree in equal external degree, and so do the
insertions. -/
theorem agreement (hd : d = !c) :
    SweepAgreement (stackMatch s (strandChangeBack h) (strandChange h)) (.refl strandsDiagram)
        (front (P := P) (k := k) h hs).hom (ofNeighbours h hs).equiv.hom (frontWeight h c d)
        (fun _ => 0) ∧
      SweepAgreement (.refl strandsDiagram) (stackMatch s (strandChangeBack h) (strandChange h))
        (front (P := P) (k := k) h hs).inv (ofNeighbours h hs).equiv.inv (fun _ => 0)
        (frontWeight h c d) := by
  refine ((IsMirror.changeBack h).stack s (IsMirror.change h)).exchange IsMirror.strands _
    (ofNeighbours h hs).sign fun i j hn => ?_
  have hp : (!i.1) ≠ (!i.2) := of_eq_true ((ofNeighbours (P := P) (k := k) h hs).support _ j hn)
  have key (x y c : Bool) (hp : (!x) ≠ (!y)) :
      ((if x then ((-1, 1, .ofMul (if c then -1 else 1)) : SweepWeight) else 0) +
        (CrossingKind.external (!c)).weight (!y)).1 = 0 ∧
      ((if x then ((-1, 1, .ofMul (if c then -1 else 1)) : SweepWeight) else 0) +
        (CrossingKind.external (!c)).weight (!y)).2.1 = 0 ∧
      FoamCat.RII.Parallel.turnbackSign ((!x, !y) : Bool × Bool) =
        ((SweepWeight.sign ((if x then ((-1, 1, .ofMul (if c then -1 else 1)) : SweepWeight)
          else 0) + (CrossingKind.external (!c)).weight (!y)) : ℤ) : R) := by
    cases x <;> cases y <;> cases c <;> first
      | exact absurd rfl hp
      | exact ⟨rfl, rfl, by simp [FoamCat.RII.Parallel.turnbackSign, CrossingKind.weight,
          SweepWeight.sign]⟩
  subst hd
  exact key i.1 i.2 c hp

end StrandCancel
end ExoticS4.Gl2.Tangle.SweepAround
