module

public import ExoticS4.Lib.Gl2.Tangle.Planar
public import ExoticS4.Lib.Gl2.Tangle.Crossing
public import ExoticS4.Lib.Gl2.Tangle.Quantum

/-!
# Stacking at a chosen annular cut

X l.1757–1758, 3980–3993: stacking the indexing planar webs glues the two copies of
an intermediate boundary. Here that gluing is an explicit permutation followed by
`FoamCat.reindex`. In `(A ⊕ B) ⊕ (B ⊕ D)` we exchange the two `B` cuts and close
them; the `A` and `D` cuts survive. This gives actual foam maps, their interchange
law, and the signed operation on complexes, without changing `Lib/Gl2`.

This is an operation on cut presentations. The annular isotopy quotient, bending
of oriented boundary words, and the geometric Hom comparison are not asserted by
these planar laws.
-/

@[expose] public noncomputable section

namespace ExoticS4.Annular.PlanarStack

open CategoryTheory Gl2.Tangle

variable {A B D : Type}

/-- The seam pairing exchanges exactly the two copies of the intermediate boundary. -/
def seam : Equiv.Perm ((A ⊕ B) ⊕ (B ⊕ D)) where
  toFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr d) => .inr (.inr d)
  invFun
    | .inl (.inl a) => .inl (.inl a)
    | .inl (.inr b) => .inr (.inl b)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr d) => .inr (.inr d)
  left_inv := by rintro ((a | b) | (b | d)) <;> rfl
  right_inv := by rintro ((a | b) | (b | d)) <;> rfl

/-- Only the exterior boundaries remain cut after stacking. -/
def exterior : A ⊕ D ↪ (A ⊕ B) ⊕ (B ⊕ D) where
  toFun
    | .inl a => .inl (.inl a)
    | .inr d => .inr (.inr d)
  inj' := by rintro (a | d) (a' | d') h <;> simp_all

/-- The two middle ends are glued crosswise, rather than closed separately. -/
@[simp] theorem seam_left (b : B) :
    seam (A := A) (D := D) (.inl (.inr b)) = .inr (.inl b) := rfl

/-- The other half of the same seam gluing. -/
@[simp] theorem seam_right (b : B) :
    seam (A := A) (D := D) (.inr (.inl b)) = .inl (.inr b) := rfl

variable {R : Type} [CommRing R] {P : Gl2.Pigments R}
  {k : Type} [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Reglue the seam, then close precisely its middle cuts. -/
def glue : FoamCat P k ((A ⊕ B) ⊕ (B ⊕ D)) ⥤ FoamCat P k (A ⊕ D) :=
  FoamCat.reglue seam ⋙ FoamCat.reindex exterior

instance : (glue (P := P) (k := k) (A := A) (B := B) (D := D)).Additive :=
  inferInstanceAs ((FoamCat.reglue seam ⋙ FoamCat.reindex exterior).Additive)

/-- Stacking two planar generators at the specified cut. -/
def obj (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ D)) :
    FoamCat P k (A ⊕ D) := glue.obj (FoamCat.tensorObj X Y)

/-- Stacking actual foam morphisms uses the existing planar operations. -/
def map {X X' : FoamCat P k (A ⊕ B)} {Y Y' : FoamCat P k (B ⊕ D)}
    (f : X ⟶ X') (g : Y ⟶ Y') : obj X Y ⟶ obj X' Y' :=
  glue.map (FoamCat.tensorHom f g)

/-- Stacking identity foams gives the identity of the stacked generator. -/
theorem map_id (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ D)) :
    map (𝟙 X) (𝟙 Y) = 𝟙 (obj X Y) := by
  exact (congrArg glue.map (FoamCat.tensor.map_id X Y)).trans (glue.map_id _)

/-- The foam interchange law survives gluing the intermediate seam. -/
theorem map_comp {X X' X'' : FoamCat P k (A ⊕ B)}
    {Y Y' Y'' : FoamCat P k (B ⊕ D)}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    map (f ≫ f') (g ≫ g') = map f g ≫ map f' g' := by
  exact (congrArg glue.map (FoamCat.tensor.map_comp f f' g g')).trans
    (glue.map_comp _ _)

/-- The complete biadditive planar stacking operation on actual foam arrows. -/
def pairing : Pairing (FoamCat P k (A ⊕ B)) (FoamCat P k (B ⊕ D))
    (FoamCat P k (A ⊕ D)) where
  obj := obj
  map := map
  map_id := map_id
  map_comp := map_comp
  map_add_left f f' g := (congrArg glue.map
    (FoamCat.tensor.map_add_left f f' g)).trans glue.map_add
  map_add_right f g g' := (congrArg glue.map
    (FoamCat.tensor.map_add_right f g g')).trans glue.map_add

/-- The incoming end on the first middle boundary is now the end on the second. -/
theorem middle_next_left (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ D)) (b : B) :
    (obj X Y).web.next (.inl (X.web.out (.inr b))) =
      .inr (Y.web.next (Y.web.out (.inl b))) :=
  Web.reglue_next_out (X.web.tensor Y.web) seam (.inl (.inr b))

/-- The incoming end on the second middle boundary is now the end on the first. -/
theorem middle_next_right (X : FoamCat P k (A ⊕ B)) (Y : FoamCat P k (B ⊕ D)) (b : B) :
    (obj X Y).web.next (.inr (Y.web.out (.inl b))) =
      .inl (X.web.next (X.web.out (.inr b))) :=
  Web.reglue_next_out (X.web.tensor Y.web) seam (.inr (.inl b))

/-- Complex-level stacking includes the Koszul sign in the tensor differential. -/
def complex (K : Cx (FoamCat P k (A ⊕ B))) (L : Cx (FoamCat P k (B ⊕ D))) :
    Cx (FoamCat P k (A ⊕ D)) := FoamCat.compose seam exterior K L

/-- Stacking preserves actual chain homotopy equivalences in both inputs. -/
def complexHEquiv {K K' : Cx (FoamCat P k (A ⊕ B))}
    {L L' : Cx (FoamCat P k (B ⊕ D))} (e : Cx.HEquiv K K') (f : Cx.HEquiv L L') :
    Cx.HEquiv (complex K L) (complex K' L') :=
  FoamCat.composeHEquiv seam exterior e f

end ExoticS4.Annular.PlanarStack
