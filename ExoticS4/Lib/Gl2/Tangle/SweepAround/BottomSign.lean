/- The sign of the bottom of the sweep (MWW proof of Theorem 3.3, lines 709–739). -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.FinalCurl

/-!
# The sign of the bottom of the sweep

Each level of the bottom of the sweep removes a pair of crossings by an antiparallel RII move, whose
inverse is its transpose up to the sign `FoamCat.RII.orientedSign` of the smoothings of the pair.
The inverse of the whole bottom (`bottomSweep`) is then its transpose, with the product
`restSign` of the signs of the removed pairs.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Diagram MovieTool

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)] {C B : Type} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]

/-- A map preserving two labels preserves the pair of them. -/
theorem Preserves.pair {A : Type*} [Category A] [Preadditive A] {M N : Mat_ A} {S S' : Type*}
    {s : M.ι → S} {t : N.ι → S} {s' : M.ι → S'} {t' : N.ι → S'} {f : M ⟶ N}
    (h : Preserves s t f) (h' : Preserves s' t' f) :
    Preserves (fun i => (s i, s' i)) (fun j => (t j, t' j)) f :=
  fun i j hf => Prod.ext (h i j hf) (h' i j hf)

/-- Preservation of labels only depends on their values. -/
theorem Preserves.congr {A : Type*} [Category A] [Preadditive A] {M N : Mat_ A} {S : Type*}
    {s s' : M.ι → S} {t t' : N.ι → S} {f : M ⟶ N} (h : Preserves s t f) (hs : ∀ i, s' i = s i)
    (ht : ∀ j, t' j = t j) : Preserves s' t' f :=
  fun i j hf => (hs i).trans ((h i j hf).trans (ht j).symm)

section Level

variable (s : C → Bool) {B' : Type} (e : C ≃ B ⊕ Unit)
  (e' : B ≃ B' ⊕ Unit) (o p : Bool) (X R : Diagram P k B) (hc : s (closedStrand e) = !o)
  (hb : s (openStrand e (closedStrand e')) = o)

/-- A level keeps the resolutions of the closed diagram and of the diagram below. -/
theorem bottomLevel_preserves :
    Preserves (fun i : (traceStack s e (aroundPair s e e' p X) R).complex.X.ι => (i.1.1.2.1, i.2.1))
      (fun j : (Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
        (Vertical.stack (openSides s e) (beside e' (.close (closedCuts e') X)) R)).complex.X.ι =>
          (j.1.1, j.2))
      (bottomLevel s e e' o p X R hc hb).hom.f := by
  have h₁ := preserves_reordering (traceReordering s e (aroundPair s e e' p X) R)
    (s := fun i => (i.1.1.2.1, i.2.1)) (t := fun j => (j.1.1.2.1, j.2))
    fun i => by rw [traceReordering_vertex]
  have h₂ := Preserves.pair (preserves_localState (bottomStep_preserves s e e' o p X hc hb)
    (levelContext s e R)) ((levelContext s e R).map_preserves_spectator
      (bottomStep s e e' o p X hc hb).hom)
  exact h₁.comp (h₂.postcomp fun x => (x.1, x.2.2))

end Level

omit [Fintype C] [DecidableEq C] in
/-- The inverse of a change of cuts in a context keeps the local and spectator states. -/
theorem recutInv_context {D E : Diagram P k C} (r : CubeRecut D.complex E.complex) {F : Type}
    (H : DiagramContext P k C F) :
    Preserves (fun j => (H.localState E j, H.spectatorState E j))
      (fun i => (r.vertex (H.localState D i), H.spectatorState D i)) (H.map r.iso.inv).f :=
  have h : Preserves (id : E.complex.X.ι → E.complex.X.ι) r.vertex r.iso.inv.f :=
    preserves_recut_inverse r (s := r.vertex) (t := id) fun _ => rfl
  Preserves.pair (preserves_localState (φ := r.iso.inv) (s := id) (t := r.vertex) h H)
    (H.map_preserves_spectator r.iso.inv)

section Entry

variable (e : C ≃ B ⊕ Unit) (t : C → Bool) (x x' : Diagram P k C) (Y R' : Diagram P k B)

omit [DecidableEq C] [Fintype B] [DecidableEq B] in
/-- The entry keeps the resolutions of the two crossings and of `R'`. -/
theorem levelEntry_preserves :
    Preserves (fun i : ((Diagram.close (Function.Embedding.ofIsEmpty (α := Empty))
      (Vertical.stack t (beside e Y)
        (Vertical.stack t x' (Vertical.stack t (beside e R') x)))).complex.X.ι) =>
          (i.2.2.2, i.2.1, i.2.2.1.1))
      (fun j : (traceStack t e (Vertical.stack t (Vertical.stack t x (beside e Y)) x')
        R').complex.X.ι => (j.1.1.1, j.1.2, j.2.1))
      (levelEntry e t x x' Y R').hom.f := by
  let c : DiagramContext P k C C → DiagramContext P k C Empty :=
    .close (Function.Embedding.ofIsEmpty (α := Empty))
  have h₁ := Preserves.postcomp (recutInv_context (Vertical.assoc t x' (beside e R') x)
    (c (Vertical.below t (beside e Y)))) fun q => (q.1.2.2, q.1.1, q.1.2.1.1)
  have h₂ := Preserves.postcomp (recutInv_context
    (Vertical.assoc t (beside e Y) (Vertical.stack t x' (beside e R')) x) (c .hole))
    fun q => (q.1.2.2, q.1.2.1.1, q.1.2.1.2.1)
  have h₃ := preserves_reordering (rotateReordering t t
    (Function.Embedding.ofIsEmpty (α := Empty))
    (Vertical.stack t (beside e Y) (Vertical.stack t x' (beside e R'))) x
    fun b : Empty => b.elim)
    (s := fun i => (i.2, i.1.2.1, i.1.2.2.1)) (t := fun j => (j.1, j.2.2.1, j.2.2.2.1))
    fun _ => by rw [rotateReordering_vertex]
  have h₄ := Preserves.postcomp (recutInv_context (Vertical.assoc t (beside e Y) x' (beside e R'))
    (c (Vertical.below t x))) fun q => (q.2.1, q.1.2.1, q.1.2.2.1)
  have h₅ := Preserves.postcomp (recutInv_context
    (Vertical.assoc t x (Vertical.stack t (beside e Y) x') (beside e R')) (c .hole))
    fun q => (q.1.1, q.1.2.1.2, q.1.2.2.1)
  have h₆ := Preserves.postcomp (recutInv_context (Vertical.assoc t x (beside e Y) x')
    (c (Vertical.above t (beside e R')))) fun q => (q.1.1, q.1.2.2, q.2.2.1)
  exact Preserves.comp h₁ (Preserves.comp h₂ (Preserves.comp h₃
    (Preserves.comp h₄ (Preserves.comp h₅ h₆))))

end Entry

/-- The sign of the removal of a pair: minus one exactly when the positive crossing has resolution
`true` and the negative crossing resolution `false`. -/
def pairSign (m : ℕ) : (p : Bool) → (firstCrossing (P := P) (k := k) m p).complex.X.ι →
    (firstCrossing (P := P) (k := k) m !p).complex.X.ι → R
  | true, a, b => FoamCat.RII.orientedSign
      ((firstCrossing (P := P) (k := k) m true).bits a (by exact ()),
        (firstCrossing m false).bits b (by exact ()))
  | false, a, b => FoamCat.RII.orientedSign
      ((firstCrossing (P := P) (k := k) m true).bits b (by exact ()),
        (firstCrossing m false).bits a (by exact ()))

/-- The sign of the removals of all pairs of the rest of the bottom. -/
def restSign (p : Bool) : (m : ℕ) → (s : Fin (m + 2) → Bool) →
    (bottomRest (P := P) (k := k) p m s).complex.X.ι → R
  | 0, _, _ => 1
  | m + 1, s, r => pairSign (m + 1) p r.2.2 r.1 * restSign p m (s ∘ Fin.succ) r.2.1.1

/-- The sign of a level is the sign of its pair. -/
theorem level_sign_eq (p : Bool) (m : ℕ) (s : Fin (m + 3) → Bool)
    (hs : ∀ i : Fin (m + 2), s i.succ = !s i.castSucc) (Y : Diagram P k (Fin (m + 2)))
    (Rr : Diagram P k (Fin (m + 2)))
    (i : (traceStack s (firstSplit (m + 2)) (aroundPair s (firstSplit (m + 2)) (firstSplit (m + 1))
      p Y) Rr).complex.X.ι) :
    FoamCat.RII.orientedSign (bottomState s (firstSplit (m + 2)) (firstSplit (m + 1))
      (s (Fin.succ 0)) p Y (first_side s hs) rfl
      ((levelContext s (firstSplit (m + 2)) Rr).localState
        (aroundStack s (firstSplit (m + 2)) (closedStrand (firstSplit (m + 1))) p Y)
        ((traceReordering s (firstSplit (m + 2))
          (aroundPair s (firstSplit (m + 2)) (firstSplit (m + 1)) p Y) Rr).vertex i))) =
      (pairSign (m + 1) p i.1.1.1 i.1.2 : R) := by
  rw [traceReordering_vertex]
  cases p <;> rfl

/-- The inverse of the bottom of the sweep is its transpose, with the product of the signs of the
removed pairs. -/
theorem bottomSweep_sign (p : Bool) : (m : ℕ) → (s : Fin (m + 3) → Bool) →
    (hs : ∀ i : Fin (m + 2), s i.succ = !s i.castSucc) → (Y : Diagram P k (Fin (m + 2))) →
    TransposeSign (bottomSweep p m s hs Y).hom.f (bottomSweep p m s hs Y).inv.f
      (fun i => restSign p (m + 1) s i.2)
  | 0, s, hs, Y => by
    have hl := bottomLevel_sign s (firstSplit 2) (firstSplit 1) (s (Fin.succ 0)) p Y
      (bottomRest p 0 (s ∘ Fin.succ)) (first_side s hs) rfl
    have he := levelEntry_sign (firstSplit 2) s (firstCrossing 1 p) (firstCrossing 1 !p) Y
      (bottomRest p 0 (s ∘ Fin.succ))
    have hp := Preserves.postcomp (levelEntry_preserves (firstSplit 2) s (firstCrossing 1 p)
      (firstCrossing 1 !p) Y (bottomRest p 0 (s ∘ Fin.succ)))
      (fun q => (pairSign (P := P) (k := k) 1 p q.1 q.2.1 : R))
    have h := he.comp hl (Preserves.congr hp (fun _ => rfl)
      fun j => level_sign_eq p 0 s hs Y _ j)
    intro i j σ τ
    refine (h i j σ τ).trans ?_
    simp only [restSign, one_mul, mul_one, Function.comp]
    rfl
  | m + 1, s, hs, Y => by
    have hl := bottomLevel_sign s (firstSplit (m + 3)) (firstSplit (m + 2)) (s (Fin.succ 0)) p Y
      (bottomRest p (m + 1) (s ∘ Fin.succ)) (first_side s hs) rfl
    have he := levelEntry_sign (firstSplit (m + 3)) s (firstCrossing (m + 2) p)
      (firstCrossing (m + 2) !p) Y (bottomRest p (m + 1) (s ∘ Fin.succ))
    have hE := levelEntry_preserves (firstSplit (m + 3)) s (firstCrossing (m + 2) p)
      (firstCrossing (m + 2) !p) Y (bottomRest p (m + 1) (s ∘ Fin.succ))
    have hp := Preserves.postcomp hE (fun q => (pairSign (P := P) (k := k) (m + 2) p q.1 q.2.1 : R))
    have h₁ := he.comp hl (Preserves.congr hp (fun _ => rfl)
      fun j => level_sign_eq p (m + 1) s hs Y _ j)
    have hL := bottomLevel_preserves s (firstSplit (m + 3)) (firstSplit (m + 2)) (s (Fin.succ 0)) p
      Y (bottomRest p (m + 1) (s ∘ Fin.succ)) (first_side s hs) rfl
    have hR := Preserves.postcomp (Preserves.comp (Preserves.postcomp hE fun q => q.2.2)
      (Preserves.postcomp hL Prod.snd)) (restSign (P := P) (k := k) p (m + 1) (s ∘ Fin.succ))
    have hS := bottomSweep_sign p m (s ∘ Fin.succ) (fun i => hs i.succ)
      (Diagram.close (closedCuts (firstSplit (m + 2))) Y)
    have h := TransposeSign.comp (s := fun i => 1 * _) h₁ hS hR
    rw [bottomSweep]
    refine TransposeSign.congr h fun i => ?_
    change 1 * pairSign (m + 2) p i.2.2.2 i.2.1 * restSign p (m + 1) (s ∘ Fin.succ) i.2.2.1.1 =
      restSign (P := P) (k := k) p (m + 2) s i.2
    rw [one_mul]
    rfl

end ExoticS4.Gl2.Tangle.SweepAround
