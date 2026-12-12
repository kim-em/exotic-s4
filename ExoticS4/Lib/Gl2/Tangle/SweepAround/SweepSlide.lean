/- Exchanging crossings on disjoint strands in the sweep. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.SweepIso

/-!
# Exchanging crossings on disjoint strands

An internal crossing can be moved past an external crossing on other strands. The exchange has the
same entries in the front and back diagrams and keeps the weights, so that only the RIII moves
contribute signs to the sweep (MWW Corollary 3.14, lines 695–701).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Equiv MovieTool Vertical
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B S : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
  [Fintype S] [DecidableEq S] (e : C ≃ B ⊕ S)

omit [Fintype C] [Fintype B] [Fintype S] [DecidableEq B] in
theorem swap_besideRight {a b : C} {c d : S} (ha : e a = .inr c) (hb : e b = .inr d) (x : B ⊕ S) :
    e (swap a b (e.symm x)) = sumCongr 1 (swap c d) x := by
  classical
  rw [← e.injective.swap_apply, e.apply_symm_apply, ha, hb]
  exact congrFun (congrArg DFunLike.coe (Perm.sumCongr_refl_swap c d).symm) x

/-- A web without circles on the right of parallel strands. -/
def permBesideRight (ρ : Perm C) (σ : Perm S) (n : ℤ)
    (h : ∀ x, e (ρ (e.symm x)) = sumCongr 1 σ x) : FoamCat.Beside
      ((permWeb (P := P) (k := k) ρ).shiftBy n) (strands (C := B)) ((permWeb σ).shiftBy n) e where
  arcs := e
  web := by
    refine Web.ext (Equiv.ext h) (Function.Embedding.ext fun c => ?_)
    change e c = (Function.Embedding.refl B).sumMap (Function.Embedding.refl S) (e c)
    rcases e c with x | x <;> rfl
  shift := (zero_add _).symm

section Right
variable {a b : C} {c d : S} (h : a ≠ b) (h' : c ≠ d) (ha : e a = .inr c) (hb : e b = .inr d)

/-- A crossing of two strands on the right of the remaining strands. -/
def crossingBesideRight : (p : Bool) → CubeRecut (strandCrossing (P := P) (k := k) h p).complex
    (Diagram.close e.toEmbedding (.tensor (strandsDiagram (C := B)) (strandCrossing h' p))).complex
  | true => (permBesideRight e (swap a b) (swap c d) (-1)
      (swap_besideRight e ha hb)).crossingRight (a := a) (b := b) (c := c) (d := d) ha hb h h' (-1)
  | false => (permBesideRight e 1 1 0 (one_beside e)).crossingRight
      (a := a) (b := b) (c := c) (d := d) ha hb h h' 0

/-- The change of cuts keeps the resolution. -/
theorem crossingBesideRight_preserves (p : Bool) :
    Preserves (M := (strandCrossing (P := P) (k := k) h p).complex.X)
      (N := (Diagram.close e.toEmbedding (.tensor (strandsDiagram (P := P) (k := k) (C := B))
        (strandCrossing h' p))).complex.X) (turnback h p)
      (fun i => turnback h' p i.2) (crossingBesideRight e h h' ha hb p).matrix := by
  cases p <;> exact preserves_recut _ fun _ => rfl

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [Fintype S] [DecidableEq S] in
private theorem recut_isPullback {X : FoamCat P k C} {Y : FoamCat P k B} {Z : FoamCat P k S}
    (u : FoamCat.Beside X Y Z e) : FoamCat.IsPullback u.recut.iso.hom u.arcs.symm := fun σ τ =>
  (u.recut_val σ τ).trans (Web.chi_congr (and_congr_right fun _ =>
    (u.arcs.eq_comp_symm τ σ).symm))

/-- The change of cuts has the same entries for the positive and the negative crossing. -/
theorem crossingBesideRight_sameEntries :
    SameEntries (strandChange (P := P) (k := k) h)
      ((Diagram.Match.tensor (.refl (strandsDiagram (C := B))) (strandChange h')).close
        e.toEmbedding)
      (crossingBesideRight e h h' ha hb true).matrix
      (crossingBesideRight e h h' ha hb false).matrix := by
  refine Diagram.Match.pullback_recut _ _ (crossingBesideRight e h h' ha hb true)
    (crossingBesideRight e h h' ha hb false) (fun i => by cases i <;> rfl)
    (fun i => match i with | false => e.symm | true => e.symm)
    (fun i => match i with | false => e.symm | true => e.symm) (fun i => ?_) (fun i => ?_) ?_
  · cases i
    · exact recut_isPullback e (permBesideRight e (swap a b) (swap c d) (-1)
        (swap_besideRight e ha hb))
    · exact recut_isPullback e ((permBesideRight e (swap a b) (swap c d) (-1)
        (swap_besideRight e ha hb)).surgeryRight (a := a) (b := b) (c := c) (d := d) ha hb)
  · have u := (crossingBesideRight (P := P) (k := k) e h h' ha hb false).matrix_vertex
      ((strandChange h).index i)
    cases i
    · exact u ▸ recut_isPullback e ((permBesideRight e 1 1 0 (one_beside e)).surgeryRight
        (a := a) (b := b) (c := c) (d := d) ha hb)
    · exact u ▸ recut_isPullback e (permBesideRight e 1 1 0 (one_beside e))
  · intro i x
    cases i <;> rcases x with x | x <;> rfl

end Right

section Refl
variable {D : Type} {X Y : Diagram P k D}

/-- A map has the same entries as itself if the matches do not move the arcs. -/
theorem sameEntries_self (m : X.Match X) (l : Y.Match Y) (hm : m = .refl X) (hl : l = .refl Y)
    (f : X.complex.X ⟶ Y.complex.X) : SameEntries m l f f := by
  subst hm hl
  rfl

theorem tensor_refl {D' : Type} (Z : Diagram P k D') :
    (Diagram.Match.refl X).tensor (.refl Z) = .refl (X.tensor Z) := by
  have h (i) : ((Diagram.Match.refl X).web i.1).tensor ((Diagram.Match.refl Z).web i.2) =
      (Diagram.Match.refl (X.tensor Z)).web i := by
    simp only [FoamCat.WebMatch.tensor, Diagram.Match.refl, FoamCat.WebMatch.refl]
    congr 1
    exact Equiv.sumCongr_refl
  exact congrArg (Diagram.Match.mk (Equiv.refl _)) (funext h)

end Refl

/-- A crossing with its strands on the left of the remaining strands. -/
def letterLeft {a b : C} {c d : B} (h : a ≠ b) (h' : c ≠ d) (ha : e a = .inl c)
    (hb : e b = .inl d) (κ : CrossingKind) :
    SweepIso (P := P) (k := k) (SweepLetter.change ⟨a, b, h, κ⟩)
      (besideMatch e (SweepLetter.change ⟨c, d, h', κ⟩)) (SweepLetter.weight ⟨a, b, h, κ⟩)
      (fun i => SweepLetter.weight (P := P) (k := k) ⟨c, d, h', κ⟩ i.1) where
  front := (crossingBeside e h h' ha hb κ.front).iso
  back := (crossingBeside e h h' ha hb κ.back).iso
  same := match κ with
    | .external _ => crossingBeside_sameEntries e h h' ha hb
    | .internal _ => sameEntries_self _ _ rfl
        (congrArg (Diagram.Match.close · e.toEmbedding) (tensor_refl _)) _
  keeps := (crossingBeside_preserves e h h' ha hb κ.front).label κ.weight

/-- A crossing with its strands on the right of the remaining strands. -/
def letterRight {a b : C} {c d : S} (h : a ≠ b) (h' : c ≠ d) (ha : e a = .inr c)
    (hb : e b = .inr d) (κ : CrossingKind) :
    SweepIso (P := P) (k := k) (SweepLetter.change ⟨a, b, h, κ⟩)
      ((Diagram.Match.tensor (.refl (strandsDiagram (C := B)))
        (SweepLetter.change ⟨c, d, h', κ⟩)).close e.toEmbedding)
      (SweepLetter.weight ⟨a, b, h, κ⟩)
      (fun i => SweepLetter.weight (P := P) (k := k) ⟨c, d, h', κ⟩ i.2) where
  front := (crossingBesideRight e h h' ha hb κ.front).iso
  back := (crossingBesideRight e h h' ha hb κ.back).iso
  same := match κ with
    | .external _ => crossingBesideRight_sameEntries e h h' ha hb
    | .internal _ => sameEntries_self _ _ rfl
        (congrArg (Diagram.Match.close · e.toEmbedding) (tensor_refl _)) _
  keeps := (crossingBesideRight_preserves e h h' ha hb κ.front).label κ.weight

/-- Renumbering the cuts of a stack keeps the weights. -/
def reindexIso {D : Type} (s : D → Bool) (e : C ≃ D) {X X' Y Y' : Diagram P k D} (m : X.Match X')
    (l : Y.Match Y') (g : X.complex.X.ι → SweepWeight) (g' : Y.complex.X.ι → SweepWeight) :
    SweepIso (stackMatch (s ∘ e) (m.close e.toEmbedding) (l.close e.toEmbedding))
      ((stackMatch s m l).close e.toEmbedding)
      (stackWeight (X := .close e.toEmbedding X) (Z := .close e.toEmbedding Y) (s ∘ e) g g')
      (stackWeight s g g') where
  front := (reindexRecut s e X Y).iso
  back := (reindexRecut s e X' Y').iso
  same := sameEntries_reindex s e m l
  keeps := preserves_recut (reindexRecut s e X Y) fun _ => rfl

/-- Exchanging diagrams on disjoint strands keeps the weights. -/
def distantIso (q : B → Bool) (t : S → Bool) {X X' : Diagram P k B} {Y Y' : Diagram P k S}
    (m : X.Match X') (l : Y.Match Y') (hm : m.SameParity) (hl : l.SameParity)
    (g : X.complex.X.ι → SweepWeight) (g' : Y.complex.X.ι → SweepWeight) :
    SweepIso (stackMatch (Sum.elim q t) (m.tensor (.refl strandsDiagram))
        (Diagram.Match.tensor (.refl strandsDiagram) l))
      (stackMatch (Sum.elim q t) (Diagram.Match.tensor (.refl strandsDiagram) l)
        (m.tensor (.refl strandsDiagram)))
      (stackWeight (X := X.tensor strandsDiagram) (Z := Diagram.tensor strandsDiagram Y)
        (Sum.elim q t) (fun i => g i.1) fun i => g' i.2)
      (stackWeight (X := Diagram.tensor strandsDiagram Y) (Z := X.tensor strandsDiagram)
        (Sum.elim q t) (fun i => g' i.2) fun i => g i.1) where
  front := distant q t X Y
  back := distant q t X' Y'
  same := distant_sameEntries q t m l hm hl
  keeps := fun i j hn => ((distant_preserves q t X Y).label (fun w => g w.1 + g' w.2) i j hn).trans
    (add_comm _ _)

/-- Two crossings on disjoint strands can be exchanged. -/
def exchangeBeside (q : B → Bool) (t : S → Bool) {a b a' b' : C} {c d : B} {c' d' : S}
    (h : a ≠ b) (h₁ : c ≠ d) (h' : a' ≠ b') (h₁' : c' ≠ d') (ha : e a = .inl c) (hb : e b = .inl d)
    (ha' : e a' = .inr c') (hb' : e b' = .inr d') (κ κ' : CrossingKind) :
    SweepIso (P := P) (k := k)
      (stackMatch (Sum.elim q t ∘ e) (SweepLetter.change ⟨a, b, h, κ⟩)
        (SweepLetter.change ⟨a', b', h', κ'⟩))
      (stackMatch (Sum.elim q t ∘ e) (SweepLetter.change ⟨a', b', h', κ'⟩)
        (SweepLetter.change ⟨a, b, h, κ⟩))
      (stackWeight _ (SweepLetter.weight ⟨a, b, h, κ⟩) (SweepLetter.weight ⟨a', b', h', κ'⟩))
      (stackWeight _ (SweepLetter.weight ⟨a', b', h', κ'⟩) (SweepLetter.weight ⟨a, b, h, κ⟩)) :=
  let x : SweepLetter B := ⟨c, d, h₁, κ⟩
  let y : SweepLetter S := ⟨c', d', h₁', κ'⟩
  let u := letterLeft (P := P) (k := k) e h h₁ ha hb κ
  let v := letterRight (P := P) (k := k) e h' h₁' ha' hb' κ'
  let m : (x.front.tensor strandsDiagram).Match (x.back.tensor strandsDiagram) :=
    x.change.tensor (.refl (strandsDiagram (P := P) (k := k)))
  let l : (Diagram.tensor strandsDiagram y.front).Match (.tensor strandsDiagram y.back) :=
    Diagram.Match.tensor (.refl (strandsDiagram (P := P) (k := k))) y.change
  let w := distantIso (P := P) (k := k) q t x.change y.change x.change_sameParity
    y.change_sameParity x.weight y.weight
  (u.stack _ v).trans ((reindexIso (Sum.elim q t) e m l _ _).trans
    (((w.place (.close e.toEmbedding .hole) fun _ => 0).congr (fun _ => (zero_add _).symm)
      (fun _ => (zero_add _).symm)).trans
      ((reindexIso (Sum.elim q t) e l m _ _).symm.trans (v.stack _ u).symm)))

end ExoticS4.Gl2.Tangle.SweepAround
