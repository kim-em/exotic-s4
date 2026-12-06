/-
Internal/external grading for local sweep clips (MWW Lemma 3.8).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.Support

/-!
# Grading a local clip inside its exterior

MWW arXiv:1907.12194, Definition 3.5 and Lemma 3.8 (`k7-mww.txt`,
lines 452–459 and 511–517), distinguish the internal crossings of the
original tangle from the external crossings introduced by the sweep.
For a presented local R1 clip, the original crossings are exactly the
spectator factors of its context. This module computes their grading and
the grading of the hole separately. Both use MWW homological degree,
the negative of the corresponding degree in the Lean cochain complex.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.DiagramContext

open CategoryTheory SweepAround

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- Recover the resolution of the diagram in the hole of a context. -/
def localState : {D : Type} → (H : DiagramContext P k C D) →
    (X : Diagram P k C) → (H.plug X).complex.X.ι → X.complex.X.ι
  | _, .hole, _, p => p
  | _, .left H _, X, p => H.localState X p.1
  | _, .right _ H, X, p => H.localState X p.2
  | _, .reglue _ H, X, p => H.localState X p
  | _, .close _ H, X, p => H.localState X p

/-- Sum of the Lean cohomological degrees of all spectator resolutions. -/
def spectatorDegree : {D : Type} → (H : DiagramContext P k C D) →
    H.SpectatorState → ℤ
  | _, .hole, _ => 0
  | _, .left H E, p => H.spectatorDegree p.1 + E.complex.deg p.2
  | _, .right E H, p => E.complex.deg p.1 + H.spectatorDegree p.2
  | _, .reglue _ H, p => H.spectatorDegree p
  | _, .close _ H, p => H.spectatorDegree p

/-- MWW internal degree when the exterior contains the original tangle crossings. -/
def internalDegree {D : Type} (H : DiagramContext P k C D) (X : Diagram P k C)
    (p : (H.plug X).complex.X.ι) : ℤ := -H.spectatorDegree (H.spectatorState X p)

/-- MWW external degree when the hole contains the newly introduced crossings. -/
def externalDegree {D : Type} (H : DiagramContext P k C D) (X : Diagram P k C)
    (p : (H.plug X).complex.X.ι) : ℤ := -X.complex.deg (H.localState X p)

private theorem cohomological_degree_split {D : Type} (H : DiagramContext P k C D)
    (X : Diagram P k C) (p : (H.plug X).complex.X.ι) :
    (H.plug X).complex.deg p =
      H.spectatorDegree (H.spectatorState X p) + X.complex.deg (H.localState X p) := by
  induction H <;> simp_all only [spectatorDegree, spectatorState, localState, plug,
    Diagram.complex, Pairing.tensor, Cx.map, add_assoc, add_comm, add_left_comm, zero_add]
  all_goals apply_assumption

/-- Total MWW homological degree splits into internal and external degrees,
including contexts with closure and incoming-boundary regluing (Definition 3.5). -/
theorem degree_split {D : Type} (H : DiagramContext P k C D) (X : Diagram P k C)
    (p : (H.plug X).complex.X.ι) :
    -(H.plug X).complex.deg p = H.internalDegree X p + H.externalDegree X p :=
  (congrArg Neg.neg (cohomological_degree_split H X p)).trans (neg_add _ _)

/-- A local support condition on resolution labels survives every presented exterior.
Unlike spectator preservation, this follows the resolution in the hole. -/
theorem map_preserves_local {S : Type*} {X Y : Diagram P k C}
    {s : X.complex.X.ι → S} {t : Y.complex.X.ι → S}
    {φ : X.complex ⟶ Y.complex} (hf : Preserves s t φ.f) :
    {D : Type} → (H : DiagramContext P k C D) →
      Preserves (s ∘ H.localState X) (t ∘ H.localState Y) (H.map φ).f
  | _, .hole => hf
  | _, .left H _ =>
      (Preserves.tensor FoamCat.tensor (H.map_preserves_local hf)
        (Preserves.id (fun _ => ()))).postcomp Prod.fst
  | _, .right _ H =>
      (Preserves.tensor FoamCat.tensor (Preserves.id (fun _ => ()))
        (H.map_preserves_local hf)).postcomp Prod.snd
  | _, .reglue θ H => Preserves.map (FoamCat.reglue θ) (H.map_preserves_local hf)
  | _, .close f H => Preserves.map (FoamCat.reindex f) (H.map_preserves_local hf)

/-- A placed local map preserves the internal homological degree, since it keeps
all spectator resolutions (MWW Lemma 3.8 for a local R1 clip). -/
theorem map_preserves_internal {D : Type} (H : DiagramContext P k C D)
    {X Y : Diagram P k C} (φ : X.complex ⟶ Y.complex) :
    Preserves (H.internalDegree X) (H.internalDegree Y) (H.map φ).f :=
  (H.map_preserves_spectator φ).postcomp (fun p => -H.spectatorDegree p)

/-- A placed chain map also preserves the homological degree of the local
crossings, separately from the internal spectator degree. -/
theorem map_preserves_external {D : Type} (H : DiagramContext P k C D)
    {X Y : Diagram P k C} (φ : X.complex ⟶ Y.complex) :
    Preserves (H.externalDegree X) (H.externalDegree Y) (H.map φ).f :=
  H.map_preserves_local (fun i j h =>
    congrArg Neg.neg ((add_zero (X.complex.deg i)).symm.trans (φ.deg i j h).symm))

/-- External-degree-zero support of a local map extends through every exterior.
The statement retains both endpoints, as required in MWW Lemma 3.8. -/
theorem map_external_zero {D : Type} (H : DiagramContext P k C D)
    {X Y : Diagram P k C} (φ : X.complex ⟶ Y.complex)
    (hf : ∀ i j, φ.f i j ≠ 0 → X.complex.deg i = 0 ∧ Y.complex.deg j = 0)
    (i : (H.plug X).complex.X.ι) (j : (H.plug Y).complex.X.ι)
    (h : (H.map φ).f i j ≠ 0) :
    H.externalDegree X i = 0 ∧ H.externalDegree Y j = 0 :=
  ⟨neg_eq_zero.mpr (H.map_preserves_local (s := X.complex.deg) (t := fun _ => (0 : ℤ))
      (fun i j h => (hf i j h).1) i j h),
    neg_eq_zero.mpr (H.map_preserves_local (s := fun _ => (0 : ℤ)) (t := Y.complex.deg)
      (fun i j h => (hf i j h).2.symm) i j h).symm⟩

end ExoticS4.Gl2.Tangle.DiagramContext
