/- The sign of the RII removals at the bottom of the sweep (MWW proof of Theorem 3.3,
lines 709–739). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BottomSign

/-!
# The sign of the RII removals at the bottom of the sweep

The maps which carry the crossings with the closing strands around the closure (`bottomStart`)
are changes of cuts, so their inverses are their transposes (`SignOne`), and they carry each
resolution of the closed diagram to an explicit resolution of the rest of the bottom
(`startState`). With `bottomSweep_sign` this gives the inverse of the RII removals at the bottom
of the front and back sweeps as their transposes, with the product of the signs of the removed
pairs (`bottomRemovals_sign`, `bottomRemovalsBack_sign`).
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Diagram MovieTool

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C : Type} [Fintype C] [DecidableEq C] (s : C → Bool)

/-- The transpose of a map preserving labels preserves them in the other direction. -/
theorem Preserves.transpose {C : Type} {M N : Mat_ (FoamCat P k C)} {T : Type*} {s : M.ι → T}
    {t : N.ι → T} {f : M ⟶ N} {g : N ⟶ M} {u : M.ι → R} (h : Preserves s t f)
    (hg : TransposeSign f g u) : Preserves t s g := fun j i hn =>
  (h i j fun z => hn (FoamCat.hom_ext (funext fun τ => funext fun σ => by
    rw [hg i j σ τ, z]; simp))).symm

/-- A homotopy equivalence whose inverse is its transpose. -/
def SignOne {C : Type} {K L : Cx (FoamCat P k C)} (e : Cx.HEquiv K L) : Prop :=
  TransposeSign e.hom.f e.inv.f fun _ => 1

namespace SignOne

variable {C' : Type} {K L N : Cx (FoamCat P k C')}

/-- Composites of maps whose inverses are their transposes. -/
theorem trans {e : Cx.HEquiv K L} {e' : Cx.HEquiv L N} (h : SignOne e) (h' : SignOne e') :
    SignOne (e.trans e') :=
  TransposeSign.congr (h.comp h' (t := fun _ => 1) fun _ _ _ => rfl) fun _ => mul_one _

/-- The inverse of a map whose inverse is its transpose. -/
theorem symm {e : Cx.HEquiv K L} (h : SignOne e) : SignOne e.symm := fun j i τ σ => by
  change (e.hom.f i j).val σ τ = 1 * (e.inv.f j i).val τ σ
  rw [h i j σ τ, one_mul, one_mul]

/-- A change of cuts has its transpose as inverse. -/
theorem recut (r : CubeRecut K L) : SignOne (Cx.HEquiv.ofIso r.iso) := TransposeSign.recut r

/-- A change of signs has its transpose as inverse. -/
theorem changeSigns (ε : K.X.ι → ℤˣ) : SignOne (Cx.HEquiv.ofIso (Cx.changeSignsIso K ε)) :=
  TransposeSign.signs K.X ε

/-- Placing a map in a context keeps the sign one. -/
theorem map {X Y : Diagram P k C'} {e : Cx.HEquiv X.complex Y.complex} (h : SignOne e) {D : Type}
    (H : DiagramContext P k C' D) : SignOne (H.mapHEquiv e) :=
  TransposeSign.map h H

/-- A reordering has its transpose as inverse. -/
theorem reordering {X Y : Diagram P k C'} (ρ : X.Reordering Y) :
    SignOne (Cx.HEquiv.ofIso ρ.iso) :=
  TransposeSign.reordering ρ

/-- Composites of isomorphisms whose inverses are their transposes. -/
theorem ofIso_trans {φ : K ≅ L} {ψ : L ≅ N} (h : SignOne (Cx.HEquiv.ofIso φ))
    (h' : SignOne (Cx.HEquiv.ofIso ψ)) : SignOne (Cx.HEquiv.ofIso (φ ≪≫ ψ)) := by
  have := trans h h'
  unfold SignOne at this ⊢
  simpa only [Cx.HEquiv.ofIso, Cx.HEquiv.trans, Iso.trans_hom, Iso.trans_inv] using this

/-- The inverse of an isomorphism whose inverse is its transpose. -/
theorem ofIso_symm {φ : K ≅ L} (h : SignOne (Cx.HEquiv.ofIso φ)) :
    SignOne (Cx.HEquiv.ofIso φ.symm) :=
  symm h

/-- Placing an isomorphism in a context keeps the sign one. -/
theorem mapIso {X Y : Diagram P k C'} {φ : X.complex ≅ Y.complex}
    (h : SignOne (Cx.HEquiv.ofIso φ)) {D : Type} (H : DiagramContext P k C' D) :
    SignOne (Cx.HEquiv.ofIso (H.mapIso φ)) :=
  TransposeSign.map h H

end SignOne

/-- The states of the two parts of a word. -/
def wordSplit : (A B : List (SweepLetter C)) →
    (frontWord (P := P) (k := k) s (A ++ B)).complex.X.ι →
    (frontWord (P := P) (k := k) s A).complex.X.ι × (frontWord (P := P) (k := k) s B).complex.X.ι
  | [], _, i => (by exact (), i)
  | _ :: A, B, i => ((i.1, (wordSplit A B i.2).1), (wordSplit A B i.2).2)

/-- Splitting the diagram of a word keeps the resolutions of its two parts. -/
theorem frontAppend_preserves : (A B : List (SweepLetter C)) →
    Preserves (wordSplit (P := P) (k := k) s A B)
      (fun j : (frontWord (P := P) (k := k) s A).complex.X.ι ×
        (frontWord (P := P) (k := k) s B).complex.X.ι => (j.1, j.2)) (frontAppend s A B).hom.f
  | [], B => preserves_recut (Vertical.unitAbove s (frontWord s B)) fun _ => rfl
  | x :: A, B => by
    have h₁ := Preserves.postcomp (Preserves.pair (preserves_localState
      (frontAppend_preserves A B) (Vertical.below s x.front))
      ((Vertical.below s x.front).map_preserves_spectator (frontAppend s A B).hom))
      fun q => ((q.2.1, q.1.1), q.1.2)
    let r := Vertical.assoc s (x.front (P := P) (k := k)) (frontWord s A) (frontWord s B)
    have h₂ := preserves_recut_inverse r (s := r.vertex) (t := id)
      fun _ => rfl
    have h₃ := Preserves.postcomp h₂ fun j => ((j.1, j.2.1), j.2.2)
    have h₄ : Preserves (wordSplit (P := P) (k := k) s (x :: A) B)
        ((fun j => ((j.1, j.2.1), j.2.2)) ∘ id)
        ((Vertical.below s x.front).mapHEquiv (frontAppend (P := P) (k := k) s A B)).hom.f :=
      Preserves.congr h₁ (fun i => by rfl) (fun j => by rfl)
    exact Preserves.congr (Preserves.comp h₄ h₃) (fun _ => rfl) fun _ => rfl

/-- The inverse of `frontAppend` is its transpose. -/
theorem frontAppend_sign : (A B : List (SweepLetter C)) →
    TransposeSign (frontAppend (P := P) (k := k) s A B).hom.f (frontAppend s A B).inv.f
      fun _ => 1
  | [], B => TransposeSign.recut (Vertical.unitAbove s (frontWord s B))
  | x :: A, B => by
    have h := ((frontAppend_sign A B).map (Vertical.below s x.front)).comp
      (TransposeSign.recut_inverse (Vertical.assoc s x.front (frontWord s A) (frontWord s B)))
      (t := fun _ => 1) fun _ _ _ => rfl
    exact TransposeSign.congr h fun _ => by simp

section Beside

variable {C B S : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] [Fintype S]
  [DecidableEq S] (e : C ≃ B ⊕ S) (q : B → Bool) (t : S → Bool)

/-- The inverse of `letterBeside` is its transpose. -/
theorem letterBeside_sign (x : SweepLetter B) :
    SignOne (Cx.HEquiv.ofIso (letterBeside (P := P) (k := k) e x).front) := by
  obtain ⟨a, b, h, c | c⟩ := x <;> exact SignOne.recut _

omit [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B] in
/-- The inverse of `besideStack` is its transpose. -/
theorem besideStack_sign (A A' : Diagram P k B) :
    SignOne (Cx.HEquiv.ofIso (besideStack e q t A A')) :=
  SignOne.ofIso_trans (SignOne.recut _) (SignOne.ofIso_trans
    (SignOne.mapIso (SignOne.ofIso_trans (SignOne.recut _) (SignOne.changeSigns _)) _)
    (SignOne.mapIso (SignOne.ofIso_symm (SignOne.recut _)) _))

/-- The inverse of `wordBeside` is its transpose. -/
theorem wordBeside_sign : (w : List (SweepLetter B)) →
    SignOne (Cx.HEquiv.ofIso (wordBeside (P := P) (k := k) e q t w).front)
  | [] => SignOne.recut _
  | x :: w => SignOne.ofIso_trans (SignOne.ofIso_trans
      (SignOne.mapIso (letterBeside_sign e x) _) (SignOne.mapIso (wordBeside_sign w) _))
      (besideStack_sign e q t _ _)

/-- The state of a letter beside other strands. -/
def liftState : (x : SweepLetter B) → ((x.lift e).front (P := P) (k := k)).complex.X.ι →
    (x.front (P := P) (k := k)).complex.X.ι
  | ⟨_, _, _, .external _⟩, i => by exact i
  | ⟨_, _, _, .internal true⟩, i => by exact i
  | ⟨_, _, _, .internal false⟩, i => by exact i

/-- The states of the letters of a word beside other strands. -/
def besideState : (w : List (SweepLetter B)) →
    (frontWord (P := P) (k := k) (Sum.elim q t ∘ e) (w.map (SweepLetter.lift e))).complex.X.ι →
      (frontWord (P := P) (k := k) q w).complex.X.ι
  | [], _ => by exact ()
  | x :: w, i => (liftState e x i.1, besideState w i.2)

/-- A letter beside other strands keeps its resolution. -/
theorem letterBeside_preserves (x : SweepLetter B) :
    Preserves (M := ((x.lift e).front (P := P) (k := k)).complex.X)
      (N := (beside e (x.front (P := P) (k := k))).complex.X) (liftState e x)
      (fun j => j.1) (letterBeside (P := P) (k := k) e x).front.hom.f := by
  obtain ⟨a, b, h, c | (_ | _)⟩ := x <;> exact preserves_recut _ fun _ => rfl

/-- A word beside other strands keeps the resolutions of its letters. -/
theorem wordBeside_preserves : (w : List (SweepLetter B)) →
    Preserves (N := (beside e (frontWord (P := P) (k := k) q w)).complex.X)
      (besideState (P := P) (k := k) e q t w) (fun j => j.1)
      (wordBeside (P := P) (k := k) e q t w).front.hom.f
  | [] => preserves_recut _ fun _ => rfl
  | x :: w => by
    let Z := frontWord (P := P) (k := k) (Sum.elim q t ∘ e) (w.map (SweepLetter.lift e))
    have h₁ := Preserves.pair (preserves_localState (letterBeside_preserves e x)
      (Vertical.above (Sum.elim q t ∘ e) Z))
      ((Vertical.above (Sum.elim q t ∘ e) Z).map_preserves_spectator
        (letterBeside (P := P) (k := k) e x).front.hom)
    have h₂ := Preserves.pair (preserves_localState (wordBeside_preserves w)
      (Vertical.below (Sum.elim q t ∘ e) (beside e (x.front (P := P) (k := k)))))
      (DiagramContext.map_preserves_spectator
        (Vertical.below (Sum.elim q t ∘ e) (beside e (x.front (P := P) (k := k))))
        (wordBeside (P := P) (k := k) e q t w).front.hom)
    have h₃ := besideStack_preserves e q t (x.front (P := P) (k := k)) (frontWord q w) id
    have h₁' := Preserves.postcomp h₁ fun r => (r.1, besideState e q t w r.2.2)
    have h₂' := Preserves.postcomp h₂ fun r => (r.2.1.1, r.1)
    have h₄ := Preserves.comp h₁' (Preserves.comp
      (Preserves.congr h₂' (fun _ => rfl) fun _ => rfl) h₃)
    simp only [wordBeside, SweepIso.trans, SweepIso.stack, SweepIso.place, SweepIso.congr,
      besideStackIso, Iso.trans_hom, Cx.comp_f]
    simp only [DiagramContext.mapIso]
    simp only [Vertical.above, Vertical.below] at h₄
    rw [Category.assoc]
    exact Preserves.congr h₄ (fun _ => rfl) fun _ => rfl

/-- The states of the letters of a word beside other strands, for equal sides and words. -/
def besideStateOf {s : C → Bool} {w : List (SweepLetter C)} (w' : List (SweepLetter B))
    (hs : s = Sum.elim q t ∘ e) (hw : w = w'.map (SweepLetter.lift e)) :
    (frontWord (P := P) (k := k) s w).complex.X.ι →
      (frontWord (P := P) (k := k) q w').complex.X.ι := by
  subst hs hw
  exact besideState e q t w'

/-- A word beside other strands keeps the resolutions of its letters. -/
theorem wordBesideOf_preserves {s : C → Bool} {w : List (SweepLetter C)}
    (w' : List (SweepLetter B)) (hs : s = Sum.elim q t ∘ e) (hw : w = w'.map (SweepLetter.lift e)) :
    Preserves (N := (beside e (frontWord (P := P) (k := k) q w')).complex.X)
      (besideStateOf (P := P) (k := k) e q t w' hs hw) (fun j => j.1)
      (wordBesideOf (P := P) (k := k) e q t w' hs hw).front.hom.f := by
  subst hs hw
  exact wordBeside_preserves e q t w'

/-- The inverse of `wordBesideOf` is its transpose. -/
theorem wordBesideOf_sign {s : C → Bool} {w : List (SweepLetter C)}
    (w' : List (SweepLetter B)) (hs : s = Sum.elim q t ∘ e) (hw : w = w'.map (SweepLetter.lift e)) :
    SignOne (Cx.HEquiv.ofIso (wordBesideOf (P := P) (k := k) e q t w' hs hw).front) := by
  subst hs hw
  exact wordBeside_sign e q t w'

end Beside

/-- Peeling the last letter keeps the resolutions of the word and the letter. -/
theorem frontPeel_preserves (x : SweepLetter C) : (w : List (SweepLetter C)) →
    Preserves (fun i => ((wordSplit (P := P) (k := k) s w [x] i).1,
        (wordSplit (P := P) (k := k) s w [x] i).2.1))
      (fun j : (frontWord (P := P) (k := k) s w).complex.X.ι ×
        (x.front (P := P) (k := k)).complex.X.ι => (j.1, j.2)) (frontPeel s x w).hom.f
  | [] => by
    let r₁ := Vertical.unitBelow s (x.front (P := P) (k := k))
    let r₂ := Vertical.unitAbove s (x.front (P := P) (k := k))
    have h₁ := preserves_recut_inverse r₁ (s := id) (t := r₁.vertex.symm) fun _ => by simp
    have h₂ := preserves_recut r₂ (s := id) (t := r₂.vertex.symm) fun _ => by simp
    exact Preserves.congr (Preserves.postcomp (Preserves.comp h₁ h₂)
      fun a => (by exact (), a)) (fun _ => rfl) fun _ => rfl
  | y :: w => by
    have h₁ := Preserves.postcomp (Preserves.pair (preserves_localState
      (frontPeel_preserves x w) (Vertical.below s y.front))
      ((Vertical.below s y.front).map_preserves_spectator (frontPeel s x w).hom))
      fun q => ((q.2.1, q.1.1), q.1.2)
    let r := Vertical.assoc s (y.front (P := P) (k := k)) (frontWord s w) x.front
    have h₂ := Preserves.postcomp (preserves_recut_inverse r (s := r.vertex) (t := id)
      fun _ => rfl) fun j => ((j.1, j.2.1), j.2.2)
    exact Preserves.congr (Preserves.comp (Preserves.congr h₁ (fun _ => rfl) fun _ => rfl) h₂)
      (fun _ => rfl) fun _ => rfl

/-- Transport of a preserved label along a rewrite of the source. -/
theorem preserves_mpr {α : Type*} {D : Type} (F : α → Diagram P k D) (G : Diagram P k D) {a a' : α}
    (h : a = a') (hh : Cx.HEquiv (F a).complex G.complex = Cx.HEquiv (F a').complex G.complex)
    (E : Cx.HEquiv (F a').complex G.complex) {T : Type*} {s : (F a').complex.X.ι → T}
    {t : G.complex.X.ι → T} (hE : Preserves s t E.hom.f) :
    Preserves (s ∘ cast (congrArg (fun w => (F w).complex.X.ι) h)) t (Eq.mpr hh E).hom.f := by
  subst h
  exact hE

/-- Transport of a sign along a rewrite of the source. -/
theorem signOne_mpr {α : Type*} {D : Type} (F : α → Diagram P k D) (G : Diagram P k D) {a a' : α}
    (h : a = a') (hh : Cx.HEquiv (F a).complex G.complex = Cx.HEquiv (F a').complex G.complex)
    (E : Cx.HEquiv (F a').complex G.complex) (hE : SignOne E) : SignOne (Eq.mpr hh E) := by
  subst h
  exact hE

/-- The state of a crossing on other strands. -/
def strandState {C : Type} [Fintype C] [DecidableEq C] {a b a' b' : C} (h : a ≠ b)
    (h' : a' ≠ b') : (p : Bool) → (strandCrossing (P := P) (k := k) h p).complex.X.ι →
      (strandCrossing (P := P) (k := k) h' p).complex.X.ι
  | true, i => by exact i
  | false, i => by exact i

/-- `crossingCongr` keeps the resolution of the crossing. -/
theorem crossingCongr_preserves {C : Type} [Fintype C] [DecidableEq C] {a b a' b' : C} (h : a ≠ b)
    (h' : a' ≠ b') (ha : a = a') (hb : b = b') (p : Bool) :
    Preserves (strandState (P := P) (k := k) h h' p) id
      (crossingCongr (P := P) (k := k) h h' ha hb p).hom.f := by
  subst ha hb
  cases p <;> exact Preserves.id _

/-- The inverse of `crossingCongr` is its transpose. -/
theorem crossingCongr_sign {C : Type} [Fintype C] [DecidableEq C] {a b a' b' : C} (h : a ≠ b)
    (h' : a' ≠ b') (ha : a = a') (hb : b = b') (p : Bool) :
    SignOne (Cx.HEquiv.ofIso (crossingCongr (P := P) (k := k) h h' ha hb p)) := by
  subst ha hb
  intro i j σ τ
  rw [one_mul]
  exact TransposeSign.id_val _ i j σ τ

/-- The resolution of the rest of the bottom given by a resolution of its word. -/
def restState (p : Bool) : (m : ℕ) → (c : Bool) → (s : Fin (m + 2) → Bool) →
    (frontWord (P := P) (k := k) s (bottomWord p m c)).complex.X.ι →
      (bottomRest (P := P) (k := k) p m s).complex.X.ι
  | 0, c, s, i =>
    have i' : ((externalCrossing c (0 : Fin 1)).withKind (.internal !p)).front.complex.X.ι ×
        (strandsDiagram (P := P) (k := k) (C := Fin 2)).complex.X.ι := i
    strandState _ _ (!p) i'.1
  | m + 1, c, s, i =>
    let i' := cast (congrArg (fun w => (frontWord (P := P) (k := k) s w).complex.X.ι)
      (bottomWord_succ p m c)) i
    let l := wordSplit s ((bottomWord p m (!c)).map (SweepLetter.lift (firstSplit (m + 2))))
      [⟨0, Fin.succ 0, by simp, .internal p⟩] i'.2
    (strandState _ _ (!p) i'.1,
      ((restState p m (!c) (s ∘ Fin.succ) (besideStateOf (firstSplit (m + 2)) (s ∘ Fin.succ)
        (fun _ => s 0) (bottomWord p m (!c)) (sides_split s) rfl l.1), ()), by exact l.2.1))

/-- `restIso` carries a resolution of the word to `restState` of it. -/
theorem restIso_preserves (p : Bool) : (m : ℕ) → (c : Bool) → (s : Fin (m + 2) → Bool) →
    Preserves (restState (P := P) (k := k) p m c s) id (restIso (P := P) (k := k) p m c s).hom.f
  | 0, c, s => by
    let x := (externalCrossing c (0 : Fin 1)).withKind (.internal !p)
    let r := Vertical.unitBelow s (x.front (P := P) (k := k))
    have h₁ := preserves_recut_inverse r (s := strandState _
      (closedStrand_ne (firstSplit 1) (closedStrand (firstSplit 0))) (!p))
      (t := fun j => strandState _ (closedStrand_ne (firstSplit 1) (closedStrand (firstSplit 0)))
        (!p) j.1) fun _ => rfl
    exact Preserves.comp h₁ (crossingCongr_preserves _ _ rfl rfl (!p))
  | m + 1, c, s => by
    unfold restIso
    let x := (externalCrossing c (0 : Fin (m + 2))).withKind (.internal !p)
    let y : SweepLetter (Fin (m + 3)) := ⟨0, Fin.succ 0, by simp, .internal p⟩
    let L := (bottomWord p m (!c)).map (SweepLetter.lift (firstSplit (m + 2)))
    let e := firstSplit (m + 2)
    let cs := strandState (P := P) (k := k) x.ne
      (closedStrand_ne e (closedStrand (firstSplit (m + 1)))) (!p)
    let bs := besideStateOf (P := P) (k := k) e (s ∘ Fin.succ) (fun _ => s 0) (bottomWord p m (!c))
      (sides_split s) rfl
    let rs := restState (P := P) (k := k) p m (!c) (s ∘ Fin.succ)
    let lab : (frontWord (P := P) (k := k) s (x :: (L ++ [y]))).complex.X.ι →
        (bottomRest (P := P) (k := k) p (m + 1) s).complex.X.ι := fun i =>
      (cs i.1, ((rs (bs (wordSplit s L [y] i.2).1), ()), by exact (wordSplit s L [y] i.2).2.1))
    refine Preserves.congr (s := lab ∘ cast (congrArg
      (fun w => (frontWord (P := P) (k := k) s w).complex.X.ι) (bottomWord_succ p m c)))
      (t := id) ?_ (fun _ => rfl) fun _ => rfl
    refine preserves_mpr (fun w => frontWord (P := P) (k := k) s w) (bottomRest p (m + 1) s)
      (bottomWord_succ p m c) _ _ ?_
    have h₁ := Preserves.postcomp (Preserves.pair (preserves_localState
      (frontPeel_preserves s y L) (Vertical.below s x.front))
      ((Vertical.below s x.front).map_preserves_spectator (frontPeel (P := P) (k := k) s y L).hom))
      fun q => (cs q.2.1, rs (bs q.1.1), q.1.2)
    let W := (wordBesideOf (P := P) (k := k) e (s ∘ Fin.succ) (fun _ => s 0) (bottomWord p m (!c))
      (sides_split s) rfl).front
    have h₂ := Preserves.postcomp (Preserves.pair (preserves_localState (Preserves.pair
      (preserves_localState (wordBesideOf_preserves e (s ∘ Fin.succ) (fun _ => s 0)
        (bottomWord p m (!c)) (sides_split s) rfl) (Vertical.above s y.front))
      ((Vertical.above s y.front).map_preserves_spectator W.hom)) (Vertical.below s x.front))
      ((Vertical.below s x.front).map_preserves_spectator ((Vertical.above s y.front).map W.hom)))
      fun q => (cs q.2.1, rs q.1.1, q.1.2.2)
    let K₀ : DiagramContext P k (Fin (m + 2)) (Fin (m + 3)) :=
      .close e.toEmbedding (.left .hole strandsDiagram)
    let Rr := restIso (P := P) (k := k) p m (!c) (s ∘ Fin.succ)
    have h₃ := Preserves.postcomp (Preserves.pair (preserves_localState (Preserves.pair
      (preserves_localState (Preserves.pair (preserves_localState
        (restIso_preserves p m (!c) (s ∘ Fin.succ)) K₀) (K₀.map_preserves_spectator Rr.hom))
        (Vertical.above s y.front))
      ((Vertical.above s y.front).map_preserves_spectator (K₀.map Rr.hom)))
      (Vertical.below s x.front))
      ((Vertical.below s x.front).map_preserves_spectator
        ((Vertical.above s y.front).map (K₀.map Rr.hom))))
      fun q => (cs q.2.1, q.1.1.1, q.1.2.2)
    let K₄ := Vertical.above s (Vertical.stack s (beside e (bottomRest (P := P) (k := k) p m
      (s ∘ Fin.succ))) y.front)
    let X₄ := crossingCongr (P := P) (k := k) x.ne
      (closedStrand_ne e (closedStrand (firstSplit (m + 1))))
      (by simp [x, SweepLetter.withKind, externalCrossing, neighbours]; rfl) rfl !p
    have h₄ := Preserves.postcomp (Preserves.pair (preserves_localState
      (crossingCongr_preserves _ _ _ _ (!p)) K₄) (K₄.map_preserves_spectator X₄.hom))
      fun q => (q.1, q.2.2.1.1, q.2.2.2)
    have h34 := Preserves.comp h₃ h₄
    have h234 := Preserves.comp h₂ h34
    have h1234 := Preserves.comp h₁ h234
    have h := Preserves.postcomp h1234 fun q => (q.1, ((q.2.1, ()), q.2.2))
    simp only [Cx.HEquiv.trans, Cx.HEquiv.ofIso, DiagramContext.mapIso, DiagramContext.mapHEquiv,
      Cx.comp_f]
    exact Preserves.congr h (fun _ => rfl) fun _ => rfl

/-- The inverse of `restIso` is its transpose. -/
theorem restIso_sign (p : Bool) : (m : ℕ) → (c : Bool) → (s : Fin (m + 2) → Bool) →
    SignOne (restIso (P := P) (k := k) p m c s)
  | 0, c, s => SignOne.trans (SignOne.ofIso_symm (SignOne.recut _)) (crossingCongr_sign _ _ _ _ _)
  | m + 1, c, s => by
    unfold restIso
    refine signOne_mpr (fun w => frontWord (P := P) (k := k) s w) (bottomRest p (m + 1) s)
      (bottomWord_succ p m c) _ _ ?_
    dsimp only
    exact SignOne.trans (SignOne.map (frontPeel_sign _ _ _) _) (SignOne.trans
      (SignOne.mapIso (SignOne.mapIso (wordBesideOf_sign _ _ _ _ _ _) _) _) (SignOne.trans
        (SignOne.map (SignOne.map (SignOne.map (restIso_sign p m (!c) (s ∘ Fin.succ)) _) _) _)
        (SignOne.mapIso (crossingCongr_sign _ _ _ _ _) _)))

/-- Transport of a preserved label along a rewrite of the source diagram. -/
theorem preserves_mpr' {D : Type} {X X' G : Diagram P k D} (h : X = X')
    (hh : Cx.HEquiv X.complex G.complex = Cx.HEquiv X'.complex G.complex)
    (E : Cx.HEquiv X'.complex G.complex) {T : Type*} {s : X'.complex.X.ι → T}
    {t : G.complex.X.ι → T} (hE : Preserves s t E.hom.f) :
    Preserves (s ∘ cast (congrArg (fun Z : Diagram P k D => Z.complex.X.ι) h)) t
      (Eq.mpr hh E).hom.f := by
  subst h
  exact hE

/-- Transport of a preserved label along a rewrite of the target diagram. -/
theorem preserves_mp' {D : Type} {X G G' : Diagram P k D} (h : G = G')
    (hh : Cx.HEquiv X.complex G.complex = Cx.HEquiv X.complex G'.complex)
    (E : Cx.HEquiv X.complex G.complex) {T : Type*} {s : X.complex.X.ι → T}
    {t : G.complex.X.ι → T} (hE : Preserves s t E.hom.f) :
    Preserves s (t ∘ cast (congrArg (fun Z : Diagram P k D => Z.complex.X.ι) h.symm))
      (Eq.mp hh E).hom.f := by
  subst h
  exact hE

/-- Transport of the sign one along a rewrite of the source diagram. -/
theorem signOne_mpr' {D : Type} {X X' G : Diagram P k D} (h : X = X')
    (hh : Cx.HEquiv X.complex G.complex = Cx.HEquiv X'.complex G.complex)
    (E : Cx.HEquiv X'.complex G.complex) (hE : SignOne E) : SignOne (Eq.mpr hh E) := by
  subst h
  exact hE

/-- Transport of the sign one along a rewrite of the target diagram. -/
theorem signOne_mp' {D : Type} {X G G' : Diagram P k D} (h : G = G')
    (hh : Cx.HEquiv X.complex G.complex = Cx.HEquiv X.complex G'.complex)
    (E : Cx.HEquiv X.complex G.complex) (hE : SignOne E) : SignOne (Eq.mp hh E) := by
  subst h
  exact hE

/-- The state of a word from the states of its two parts. -/
def wordJoin : (A B : List (SweepLetter C)) →
    (frontWord (P := P) (k := k) s A).complex.X.ι × (frontWord (P := P) (k := k) s B).complex.X.ι →
      (frontWord (P := P) (k := k) s (A ++ B)).complex.X.ι
  | [], _, i => i.2
  | _ :: A, B, i => (i.1.1, wordJoin A B (i.1.2, i.2))

/-- `wordJoin` inverts `wordSplit`. -/
theorem wordJoin_split : (A B : List (SweepLetter C)) →
    (i : (frontWord (P := P) (k := k) s (A ++ B)).complex.X.ι) →
      wordJoin s A B (wordSplit s A B i) = i
  | [], _, _ => rfl
  | _ :: A, B, i => by
    change (i.1, wordJoin s A B (wordSplit s A B i.2)) = i
    rw [wordJoin_split A B i.2]
    rfl

/-- The word below the braid followed by the crossings with the closing strands. -/
theorem wordBelowOf_append (p : Bool) {m : ℕ} (β : List (Fin (m + 1) × Bool)) :
    wordBelowOf p β ++ closingLetters p (m + 1) =
      braidAfter β ++ bottomWord p (m + 1) (m + 1).bodd := by
  simp only [wordBelowOf, bottomWord, List.append_assoc]

/-- The inverse of `bottomStart` is its transpose. -/
theorem bottomStart_sign (p : Bool) {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool)) :
    SignOne (bottomStart (P := P) (k := k) p o β) := by
  unfold bottomStart
  dsimp only
  refine signOne_mpr' ?_ _ _ (signOne_mpr' ?_ _ _ ?_)
  rotate_left 2
  · exact SignOne.trans (SignOne.map (frontAppend_sign _ _ _) _) (SignOne.trans
      (SignOne.reordering _) (SignOne.trans (signOne_mp' (by rw [wordBelowOf_append]) _ _
        (SignOne.symm (SignOne.map (frontAppend_sign _ _ _) _))) (SignOne.trans
          (SignOne.map (frontAppend_sign _ _ _) _) (SignOne.trans
            (SignOne.mapIso (wordBesideOf_sign _ _ _ _ _ _) _)
            (SignOne.map (restIso_sign _ _ _ _) _)))))
  · rw [closingRow_plug]
  · rw [Bool.not_not]

section Start
variable (p : Bool) {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool))

/-- The resolution of the rest of the bottom read on the word below the braid. -/
def wordRestState (i : (frontWord (P := P) (k := k) (alternatingSides o)
    (braidAfter β ++ bottomWord p (m + 1) (m + 1).bodd)).complex.X.ι) :
    (bottomRest (P := P) (k := k) p (m + 1) (alternatingSides o)).complex.X.ι :=
  restState p (m + 1) (m + 1).bodd _ (wordSplit _ (braidAfter β) _ i).2

/-- The resolution of the rest of the bottom read on the closed diagram after the RIII moves, with
the crossings with the closing strands. -/
def startState (i : (frontWord (P := P) (k := k) (alternatingSides o)
    (closingLetters p (m + 1) ++ wordBelowOf p β)).complex.X.ι) :
    (bottomRest (P := P) (k := k) p (m + 1) (alternatingSides o)).complex.X.ι :=
  let ab := wordSplit _ (closingLetters p (m + 1)) (wordBelowOf p β) i
  wordRestState p o β (cast (congrArg (fun w => (frontWord (P := P) (k := k)
    (alternatingSides o) w).complex.X.ι) (wordBelowOf_append p β))
    (wordJoin _ (wordBelowOf p β) (closingLetters p (m + 1)) (ab.2, ab.1)))

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The closed diagram after the RIII moves as the diagram of one word. -/
theorem closedStart_eq : Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
    ((closingRow (P := P) (k := k) o (!p) (List.finRange (m + 1))).plug
      (frontWord (alternatingSides o) (wordBelowOf p β))) =
    Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (frontWord (alternatingSides o) (closingLetters p (m + 1) ++ wordBelowOf p β)) := by
  rw [closingRow_plug, Bool.not_not]
  rfl

/-- `bottomStart` carries a resolution to `startState` of it on the rest of the bottom. -/
theorem bottomStart_preserves :
    Preserves (fun i => startState (P := P) (k := k) p o β
        (cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) (closedStart_eq p o β)) i))
      (fun j : (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.stack (alternatingSides o) (beside (firstSplit (m + 2))
          (frontWord (alternatingSides o ∘ Fin.succ) (braidLetters β)))
          (bottomRest (P := P) (k := k) p (m + 1) (alternatingSides o)))).complex.X.ι => j.2)
      (bottomStart p o β).hom.f := by
  let s := alternatingSides (n := m + 1) o
  let c : DiagramContext P k (Fin (m + 3)) (Fin (m + 3)) → DiagramContext P k (Fin (m + 3)) Empty :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
  let A := closingLetters p (m + 1)
  let B := wordBelowOf p β
  let bw := bottomWord p (m + 1) (m + 1).bodd
  let K' := wordRestState (P := P) (k := k) p o β
  let Kc := K' ∘ cast (congrArg (fun w => (frontWord (P := P) (k := k) s w).complex.X.ι)
    (wordBelowOf_append p β))
  let F := fun q : (frontWord (P := P) (k := k) s B).complex.X.ι ×
      (frontWord (P := P) (k := k) s A).complex.X.ι => Kc (wordJoin s B A q)
  have g₁ := Preserves.postcomp (preserves_localState (frontAppend_preserves s A B) (c .hole))
    fun q => F (q.2, q.1)
  have g₂ := preserves_reordering (rotateReordering s s (Function.Embedding.ofIsEmpty (α := Empty))
    (frontWord (P := P) (k := k) s A) (frontWord s B) fun b : Empty => b.elim)
    (s := fun i => F (i.2, i.1)) (t := fun j => F (j.1, j.2))
    fun _ => by rw [rotateReordering_vertex]
  have g₃ := Preserves.congr (Preserves.postcomp (Preserves.transpose
    (preserves_localState (frontAppend_preserves s B A) (c .hole))
    (TransposeSign.map (frontAppend_sign s B A) (c .hole))) fun q => Kc (wordJoin s B A q))
    (fun _ => rfl) fun j => (congrArg Kc (wordJoin_split s B A j)).symm
  have g₃' := preserves_mp' (congrArg (fun w => Diagram.close
    (Function.Embedding.ofIsEmpty (α := Empty)) (frontWord (P := P) (k := k) s w))
    (wordBelowOf_append p β)) (by rw [wordBelowOf_append])
    ((c .hole).mapHEquiv (frontAppend (P := P) (k := k) s B A)).symm g₃
  have g₄ := Preserves.postcomp (preserves_localState
    (frontAppend_preserves s (braidAfter β) bw) (c .hole))
    fun q => restState (P := P) (k := k) p (m + 1) (m + 1).bodd s q.2
  have g₅ := Preserves.postcomp ((c (Vertical.above s (frontWord s bw))).map_preserves_spectator
    (wordBesideOf (P := P) (k := k) (firstSplit (m + 2)) (s ∘ Fin.succ) (fun _ => s 0)
      (braidLetters β) (sides_split s) (braidAfter_eq_lift β)).front.hom)
    fun q => restState (P := P) (k := k) p (m + 1) (m + 1).bodd s q.2
  have g₆ := preserves_localState (restIso_preserves p (m + 1) (m + 1).bodd s)
    (c (Vertical.below s (beside (firstSplit (m + 2)) (frontWord (s ∘ Fin.succ) (braidLetters β)))))
  have g₃'' := Preserves.congr g₃' (fun _ => rfl) fun j => by
    change K' j = K' (cast _ (cast _ j))
    rw [cast_cast, cast_eq]
  have h01 : Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      ((closingRow (P := P) (k := k) o (!p) (List.finRange (m + 1))).plug (frontWord s B)) =
      Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (frontWord s ((List.finRange (m + 1)).map (closingLetter (!!p)) ++ B)) := by
    rw [closingRow_plug]
  have h12 : Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (frontWord (P := P) (k := k) s ((List.finRange (m + 1)).map (closingLetter (!!p)) ++ B)) =
      Diagram.close (Function.Embedding.ofIsEmpty (α := Empty)) (frontWord s (A ++ B)) := by
    rw [Bool.not_not]
    rfl
  unfold bottomStart
  dsimp only
  refine Preserves.congr (s := (startState (P := P) (k := k) p o β ∘
    cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) h12)) ∘
    cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) h01)) ?_
    (fun i => by simp only [Function.comp, cast_cast]) fun _ => rfl
  refine preserves_mpr' h01 _ _ (preserves_mpr' h12 _ _ ?_)
  simp only [Cx.HEquiv.trans, Cx.HEquiv.ofIso, DiagramContext.mapIso, DiagramContext.mapHEquiv,
    Cx.comp_f]
  exact Preserves.comp g₁ (Preserves.comp g₂ (Preserves.comp g₃''
    (Preserves.comp g₄ (Preserves.comp g₅ g₆))))

end Start

/-- Transport of a sign along a rewrite of the source diagram. -/
theorem transposeSign_mpr' {D : Type} {X X' G : Diagram P k D} (h : X = X')
    (hh : Cx.HEquiv X.complex G.complex = Cx.HEquiv X'.complex G.complex)
    (E : Cx.HEquiv X'.complex G.complex) {u : X'.complex.X.ι → R}
    (hE : TransposeSign E.hom.f E.inv.f u) :
    TransposeSign (Eq.mpr hh E).hom.f (Eq.mpr hh E).inv.f
      (u ∘ cast (congrArg (fun Z : Diagram P k D => Z.complex.X.ι) h)) := by
  subst h
  exact hE

section Removals
variable {m : ℕ} (o : Bool) (β : List (Fin (m + 1) × Bool))

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The closed front diagram after the RIII moves, in the form of `bottomStart`. -/
theorem closedFront_eq : closedFront (P := P) (k := k) o (wordBelow β) =
    Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      ((closingRow (P := P) (k := k) o (!false) (List.finRange (m + 1))).plug
        (frontWord (alternatingSides o) (wordBelowOf false β))) := by
  rw [closedFront, frontWord_internal, wordBelow_front]
  rfl

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The closed back diagram after the RIII moves, in the form of `bottomStart`. -/
theorem closedBack_eq : closedBack (P := P) (k := k) o (wordBelow β) =
    Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      ((closingRow (P := P) (k := k) o (!true) (List.finRange (m + 1))).plug
        (frontWord (alternatingSides o) (wordBelowOf true β))) := by
  rw [closedBack, backWord_internal, wordBelow_back]
  rfl

/-- The sign of the RII removals at the bottom of the front sweep. -/
def frontRemovalSign (i : (closedFront (P := P) (k := k) o (wordBelow β)).complex.X.ι) : R :=
  restSign false (m + 1) (alternatingSides o) (startState (P := P) (k := k) false o β
    (cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) (closedStart_eq false o β))
      (cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) (closedFront_eq o β)) i)))

/-- The inverse of the RII removals at the bottom of the front sweep is their transpose, with
the product of the signs of the removed pairs (MWW lines 709–739, PI-001c). -/
theorem bottomRemovals_sign : TransposeSign (bottomRemovals (P := P) (k := k) o β).hom.f
    (bottomRemovals o β).inv.f (frontRemovalSign o β) := by
  have h := TransposeSign.comp (bottomStart_sign false o β)
    (bottomSweep_sign false m _ (alternatingSides_succ o) _)
    (Preserves.postcomp (bottomStart_preserves false o β)
      (restSign (P := P) (k := k) false (m + 1) (alternatingSides o)))
  let s := alternatingSides (n := m + 1) o
  have h01 : closedFront (P := P) (k := k) o (wordBelow β) =
      (closing (P := P) (k := k) o (m + 1) true).plug (frontWord s (wordBelow β)) := by
    rw [closedFront]
  have h12 : (closing (P := P) (k := k) o (m + 1) true).plug (frontWord s (wordBelow β)) =
      (closing (P := P) (k := k) o (m + 1) true).plug (frontWord s
        ((wordBelow β).map fun x => x.withKind (.internal x.kind.front))) := by
    rw [frontWord_internal]
  have h23 : (closing (P := P) (k := k) o (m + 1) true).plug (frontWord s
        ((wordBelow β).map fun x => x.withKind (.internal x.kind.front))) =
      (closing (P := P) (k := k) o (m + 1) true).plug (frontWord s (wordBelowOf false β)) := by
    rw [wordBelow_front]
  unfold bottomRemovals
  refine TransposeSign.congr (s := (((fun i => 1 * restSign false (m + 1) s
      (startState (P := P) (k := k) false o β (cast (congrArg
        (fun Z : Diagram P k Empty => Z.complex.X.ι) (closedStart_eq false o β)) i))) ∘
      cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) h23)) ∘
      cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) h12)) ∘
      cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) h01)) ?_ fun i => by
    simp only [Function.comp, cast_cast, one_mul, frontRemovalSign]
    rfl
  exact transposeSign_mpr' h01 _ _ (transposeSign_mpr' h12 _ _ (transposeSign_mpr' h23 _ _ h))

/-- The sign of the RII removals at the bottom of the back sweep. -/
def backRemovalSign (i : (closedBack (P := P) (k := k) o (wordBelow β)).complex.X.ι) : R :=
  restSign true (m + 1) (alternatingSides o) (startState (P := P) (k := k) true o β
    (cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) (closedStart_eq true o β))
      (cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) (closedBack_eq o β)) i)))

/-- The inverse of the RII removals at the bottom of the back sweep is their transpose, with
the product of the signs of the removed pairs (MWW lines 709–739, PI-001c). -/
theorem bottomRemovalsBack_sign : TransposeSign (bottomRemovalsBack (P := P) (k := k) o β).hom.f
    (bottomRemovalsBack o β).inv.f (backRemovalSign o β) := by
  have h := TransposeSign.comp (bottomStart_sign true o β)
    (bottomSweep_sign true m _ (alternatingSides_succ o) _)
    (Preserves.postcomp (bottomStart_preserves true o β)
      (restSign (P := P) (k := k) true (m + 1) (alternatingSides o)))
  let s := alternatingSides (n := m + 1) o
  have h01 : closedBack (P := P) (k := k) o (wordBelow β) =
      (closing (P := P) (k := k) o (m + 1) false).plug (backWord s (wordBelow β)) := by
    rw [closedBack]
  have h12 : (closing (P := P) (k := k) o (m + 1) false).plug (backWord s (wordBelow β)) =
      (closing (P := P) (k := k) o (m + 1) false).plug (frontWord s
        ((wordBelow β).map fun x => x.withKind (.internal x.kind.back))) := by
    rw [backWord_internal]
  have h23 : (closing (P := P) (k := k) o (m + 1) false).plug (frontWord s
        ((wordBelow β).map fun x => x.withKind (.internal x.kind.back))) =
      (closing (P := P) (k := k) o (m + 1) false).plug (frontWord s (wordBelowOf true β)) := by
    rw [wordBelow_back]
  unfold bottomRemovalsBack
  refine TransposeSign.congr (s := (((fun i => 1 * restSign true (m + 1) s
      (startState (P := P) (k := k) true o β (cast (congrArg
        (fun Z : Diagram P k Empty => Z.complex.X.ι) (closedStart_eq true o β)) i))) ∘
      cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) h23)) ∘
      cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) h12)) ∘
      cast (congrArg (fun Z : Diagram P k Empty => Z.complex.X.ι) h01)) ?_ fun i => by
    simp only [Function.comp, cast_cast, one_mul, backRemovalSign]
    rfl
  exact transposeSign_mpr' h01 _ _ (transposeSign_mpr' h12 _ _ (transposeSign_mpr' h23 _ _ h))

end Removals

end ExoticS4.Gl2.Tangle.SweepAround
