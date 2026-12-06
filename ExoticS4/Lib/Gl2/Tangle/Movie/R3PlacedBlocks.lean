module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreePositiveNormalization
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ThreeNegativeNormalization
public import ExoticS4.Lib.Gl2.Tangle.Movie.Placement

/-!
# The actual oriented R3 block in arbitrary presented exteriors

F 1272–1283. Tensor left/right, reglue and close are allowed in any order,
with arbitrary spectator diagrams. We extract the all-oriented component
in the actual contextual chain map, retaining its spectator indices.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieTool.R3Placement

open CategoryTheory ReidemeisterThree R3Input
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)] {C : Type}

/-- A choice of resolution of each spectator crossing outside the local disk. -/
abbrev Spectators : {D : Type} → DiagramContext P k C D → Type
  | _, .hole => Unit
  | _, .left H E => Spectators H × E.complex.X.ι
  | _, .right E H => E.complex.X.ι × Spectators H
  | _, .reglue _ H | _, .close _ H => Spectators H

/-- Recover the exact index of the full diagram from the interior vertex
and spectator resolutions. -/
def vertex {X : Diagram P k C} : {D : Type} → (H : DiagramContext P k C D) →
    X.complex.X.ι → Spectators H → (H.plug X).complex.X.ι
  | _, .hole => fun i _ => i
  | _, .left H _ => fun i s => (vertex (X := X) H i s.1, s.2)
  | _, .right _ H => fun i s => (s.1, vertex (X := X) H i s.2)
  | _, .reglue _ H => fun i s => vertex (X := X) H i s
  | _, .close _ H => fun i s => vertex (X := X) H i s

/-- An equality cylinder at the given endpoints. -/
def ProductBlock {A : Type*} [Category A] {X Y : A} (f : X ⟶ Y) : Prop :=
  ∃ h : X = Y, f = eqToHom h

private theorem functor_block {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {X Y : A} {f : X ⟶ Y} (h : ProductBlock f) : ProductBlock (F.map f) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, F.map_id _⟩

private theorem tensor_block {A B D : Type*} [Category A] [Preadditive A]
    [Category B] [Preadditive B] [Category D] [Preadditive D] (T : Pairing A B D)
    {X Y : A} {U V : B} {f : X ⟶ Y} {g : U ⟶ V} (h : ProductBlock f) (h' : ProductBlock g) :
    ProductBlock (T.map f g) := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨rfl, T.map_id _ _⟩

/-- At matched spectators a product in the hole is a product on the
whole resolved web, even when closing identifies boundary components. -/
theorem contextual_block {X Y : Diagram P k C} (f : X.complex ⟶ Y.complex)
    {i : X.complex.X.ι} {j : Y.complex.X.ι} (h : ProductBlock (f.f i j)) :
    ∀ {D : Type} (H : DiagramContext P k C D) (s : Spectators H),
      ProductBlock ((H.map f).f (vertex H i s) (vertex H j s))
  | _, .hole => fun _ => h
  | _, .left H E => fun s => tensor_block FoamCat.tensor (contextual_block f h H s.1)
      ⟨rfl, Mat_.id_apply_self E.complex.X s.2⟩
  | _, .right E H => fun s => tensor_block FoamCat.tensor ⟨rfl, Mat_.id_apply_self E.complex.X s.1⟩
      (contextual_block f h H s.2)
  | _, .reglue θ H => fun s => functor_block (FoamCat.reglue θ) (contextual_block f h H s)
  | _, .close ι H => fun s => functor_block (FoamCat.reindex ι) (contextual_block f h H s)

/-- Distinct spectator resolutions contribute zero even when the local block
is nontrivial. The hole contains the entire active crossing word. -/
theorem distinct_spectators {X Y : Diagram P k C} (f : X.complex ⟶ Y.complex)
    (i : X.complex.X.ι) (j : Y.complex.X.ι) :
    ∀ {D : Type} (H : DiagramContext P k C D) (s t : Spectators H), s ≠ t →
      (H.map f).f (vertex H i s) (vertex H j t) = 0
  | _, .hole => fun s t h => (h (Subsingleton.elim s t)).elim
  | _, .left H E => fun s₁ t₁ h => by
    obtain ⟨s, e⟩ := s₁
    obtain ⟨t, e'⟩ := t₁
    change FoamCat.tensor.map ((H.map f).f (vertex H i s) (vertex H j t)) ((𝟙 E.complex.X) e e') = _
    by_cases hs : s = t
    · have he : e ≠ e' := fun he => h (Prod.ext hs he)
      rw [Mat_.id_apply_of_ne _ _ _ he, Pairing.map_zero_right]
    · rw [distinct_spectators f i j H s t hs, Pairing.map_zero_left]
  | _, .right E H => fun s₁ t₁ h => by
    obtain ⟨e, s⟩ := s₁
    obtain ⟨e', t⟩ := t₁
    change FoamCat.tensor.map ((𝟙 E.complex.X) e e') ((H.map f).f (vertex H i s) (vertex H j t)) = _
    by_cases hs : s = t
    · have he : e ≠ e' := fun he => h (Prod.ext he hs)
      rw [Mat_.id_apply_of_ne _ _ _ he, Pairing.map_zero_left]
    · rw [distinct_spectators f i j H s t hs, Pairing.map_zero_right]
  | _, .reglue θ H => fun s t h => (congrArg (FoamCat.reglue θ).map
      (distinct_spectators f i j H s t h)).trans (Functor.map_zero _ _ _)
  | _, .close ι H => fun s t h => (congrArg (FoamCat.reindex ι).map
      (distinct_spectators f i j H s t h)).trans (Functor.map_zero _ _ _)

private theorem of_test {A : Type*} [Category A] {X Y Z : A} (hX : X = Z) (hY : Y = Z)
    (f : X ⟶ Y) (h : eqToHom hX.symm ≫ f ≫ eqToHom hY = 𝟙 Z) : ProductBlock f := by
  subst X; subst Y
  exact ⟨rfl, by simpa using h⟩

/-- Both actual full Gaussian maps in each uniform height order. -/
def braidEquiv (b : Bool) : Cx.HEquiv (leftSigned (P := P) (k := k) b b b).complex
    (rightSigned b b b).complex :=
  match b with | false => negativeEquiv | true => positiveEquiv

private theorem forward_test (b : Bool) :
    forwardEntry (p := b) (q := b) (r := b) (braidEquiv (P := P) (k := k) b).hom = 𝟙 _ := by
  cases b
  · exact negative_forwardEntry_id (P := P) (k := k)
  · exact positive_forwardEntry_id (P := P) (k := k)

private theorem backward_test (b : Bool) :
    backwardEntry (p := b) (q := b) (r := b) (braidEquiv (P := P) (k := k) b).inv = 𝟙 _ := by
  cases b
  · exact negative_backwardEntry_id (P := P) (k := k)
  · exact positive_backwardEntry_id (P := P) (k := k)

/-- Actual primitive entries after arbitrary nesting of fixed exteriors.
The two full maps use their own independently computed oriented block. -/
theorem uniform_blocks (b : Bool) {D : Type} (H : DiagramContext P k (Fin 3) D)
    (s : Spectators H) :
    ProductBlock ((H.map (X := leftSigned b b b) (Y := rightSigned b b b) (braidEquiv b).hom).f
      (vertex (X := leftSigned b b b) H (leftOriented b b b) s)
      (vertex (X := rightSigned b b b) H (rightOriented b b b) s)) ∧
    ProductBlock ((H.map (X := rightSigned b b b) (Y := leftSigned b b b) (braidEquiv b).inv).f
      (vertex (X := rightSigned b b b) H (rightOriented b b b) s)
      (vertex (X := leftSigned b b b) H (leftOriented b b b) s)) :=
  ⟨contextual_block (X := leftSigned b b b) (Y := rightSigned b b b) (braidEquiv b).hom
      (of_test (left_oriented_obj b b b) (right_oriented_obj b b b) _
        (forward_test (P := P) (k := k) b)) H s,
   contextual_block (X := rightSigned b b b) (Y := leftSigned b b b) (braidEquiv b).inv
      (of_test (right_oriented_obj b b b) (left_oriented_obj b b b) _
        (backward_test (P := P) (k := k) b)) H s⟩

end ExoticS4.Gl2.Tangle.MovieTool.R3Placement
