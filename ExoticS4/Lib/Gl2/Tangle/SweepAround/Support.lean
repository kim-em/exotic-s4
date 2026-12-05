/-
Spectator cube-state support for local maps in MWW Section 3.6.
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Diagram

/-!
# Spatially separated crossings retain their resolutions

MWW arXiv:1907.12194, §3.6, lines 723–726 of `k7-mww.txt`, uses that the first half
of the external state is unchanged by the RIII passage. Here the analogous statement
is proved for every actual `DiagramContext.map`: every cube index in the exterior
is unchanged on nonzero entries. Tensor identities prove this support property;
no choice of a local Reidemeister representative is involved.

Identifying the spatially separated crossings of a geometric sweep with the exterior
of these contexts remains a geometric obligation. This module does not construct
mixed-sign RIII maps or assert their filtration properties.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.SweepAround

open CategoryTheory

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Preadditive A] [Preadditive B] [Preadditive D]

/-- A matrix preserves a label on every nonzero component. Labels may be complete
cube states, rather than just their thick-edge counts. -/
def Preserves {M N : Mat_ A} {S : Type*} (s : M.ι → S) (t : N.ι → S)
    (f : M ⟶ N) : Prop := ∀ i j, f i j ≠ 0 → s i = t j

namespace Preserves

variable {M N K : Mat_ A} {S : Type*} {s : M.ι → S} {t : N.ι → S} {u : K.ι → S}

/-- The identity preserves every label. -/
theorem id (s : M.ι → S) : Preserves s s (𝟙 M) := by
  intro i j h
  exact congrArg s (Classical.byContradiction fun hij => h (Mat_.id_apply_of_ne M i j hij))

/-- Spatial labels survive arbitrarily long composites by repeated application. -/
theorem comp {f : M ⟶ N} {g : N ⟶ K} (hf : Preserves s t f)
    (hg : Preserves t u g) : Preserves s u (f ≫ g) :=
  fun i k h =>
    let ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (fun hz => h ((Mat_.comp_apply f g i k).trans hz))
    (hf i j (fun hz => hj ((congrArg (fun x => x ≫ g j k) hz).trans
      (Limits.zero_comp)))).trans
      (hg j k (fun hz => hj ((congrArg (fun x => f i j ≫ x) hz).trans
        (Limits.comp_zero))))

/-- A function of the spectator state, for example its thick-edge count, is preserved. -/
theorem postcomp {f : M ⟶ N} (hf : Preserves s t f) {T : Type*} (v : S → T) :
    Preserves (v ∘ s) (v ∘ t) f := fun i j h => congrArg v (hf i j h)

/-- Applying an additive planar functor cannot introduce a new support entry. -/
theorem map (F : A ⥤ B) [F.Additive] {f : M ⟶ N} (hf : Preserves s t f) :
    Preserves (M := F.mapMat_.obj M) (N := F.mapMat_.obj N) s t (F.mapMat_.map f) :=
  fun i j h => hf i j (fun hz => h ((congrArg F.map hz).trans (F.map_zero _ _)))

/-- Tensor support preserves both factor labels. In particular an identity factor keeps
its entire cube index, not merely its homological degree. -/
theorem tensor (T : Pairing A B D) {M' N' : Mat_ B} {S' : Type*}
    {s' : M'.ι → S'} {t' : N'.ι → S'} {f : M ⟶ N} {g : M' ⟶ N'}
    (hf : Preserves s t f) (hg : Preserves s' t' g) :
    Preserves (M := T.matObj M M') (N := T.matObj N N')
      (fun p => (s p.1, s' p.2)) (fun q => (t q.1, t' q.2))
      (T.matMap f g) :=
  fun p q h => Prod.ext
    (hf p.1 q.1 (fun hz => h ((congrArg (fun x => T.map x (g p.2 q.2)) hz).trans
      (T.map_zero_left _))))
    (hg p.2 q.2 (fun hz => h ((congrArg (fun x => T.map (f p.1 q.1) x) hz).trans
      (T.map_zero_right _))))

end Preserves

end ExoticS4.Gl2.Tangle.SweepAround

namespace ExoticS4.Gl2.Tangle.DiagramContext

open CategoryTheory SweepAround

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- All exterior cube indices in a one-hole diagram context. -/
def SpectatorState : {D : Type} → DiagramContext P k C D → Type _
  | _, .hole => Unit
  | _, .left H E => H.SpectatorState × E.complex.X.ι
  | _, .right E H => E.complex.X.ι × H.SpectatorState
  | _, .reglue _ H => H.SpectatorState
  | _, .close _ H => H.SpectatorState

/-- Extract the exterior resolutions, independently of the diagram in the hole. -/
def spectatorState : {D : Type} → (H : DiagramContext P k C D) →
    (X : Diagram P k C) → (H.plug X).complex.X.ι → H.SpectatorState
  | _, .hole, _, _ => ()
  | _, .left H _, X, p => (H.spectatorState X p.1, p.2)
  | _, .right _ H, X, p => (p.1, H.spectatorState X p.2)
  | _, .reglue _ H, X, p => H.spectatorState X p
  | _, .close _ H, X, p => H.spectatorState X p

/-- Every actual contextual local chain map fixes all exterior cube indices on its
support (the locality input in MWW §3.6, lines 723–726). -/
theorem map_preserves_spectator : {D : Type} → (H : DiagramContext P k C D) →
    {X Y : Diagram P k C} → (φ : X.complex ⟶ Y.complex) →
    Preserves (H.spectatorState X) (H.spectatorState Y) (H.map φ).f
  | _, .hole, _, _, _ => fun _ _ _ => rfl
  | _, .left H _, _, _, φ =>
      Preserves.tensor FoamCat.tensor (H.map_preserves_spectator φ) (Preserves.id id)
  | _, .right _ H, _, _, φ =>
      Preserves.tensor FoamCat.tensor (Preserves.id id) (H.map_preserves_spectator φ)
  | _, .reglue θ H, _, _, φ =>
      Preserves.map (FoamCat.reglue θ) (H.map_preserves_spectator φ)
  | _, .close f H, _, _, φ =>
      Preserves.map (FoamCat.reindex f) (H.map_preserves_spectator φ)

end ExoticS4.Gl2.Tangle.DiagramContext
