/- Presented local placements, including closure exteriors (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Reidemeister

/-!
# Local placement calculus

These laws apply to every local chain map, including the explicit R1 and R2 maps.
Closing cuts after tensoring and regluing permits turnbacks in the shaded presentation.
It does not supply a blue orientation or identify distinct presentations by isotopy.
The interchange theorem concerns disjoint holes; overlapping placements must be composed
in their specified order and do not in general commute.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ExoticS4.Gl2.Tangle

open CategoryTheory

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

namespace DiagramContext

variable {C D E : Type}

/-- Place one exterior inside another. -/
def nest (H : DiagramContext P k C D) :
    {E : Type} → DiagramContext P k D E → DiagramContext P k C E
  | _, .hole => H
  | _, .left J X => .left (H.nest J) X
  | _, .right X J => .right X (H.nest J)
  | _, .reglue θ J => .reglue θ (H.nest J)
  | _, .close f J => .close f (H.nest J)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The nested exterior has the specified diagram as its endpoint. -/
theorem plug_nest (H : DiagramContext P k C D) (J : DiagramContext P k D E)
    (X : Diagram P k C) : (H.nest J).plug X = J.plug (H.plug X) := by
  induction J <;> simp_all [nest, plug]

/-- Placement preserves the identity, including after bending by closure. -/
@[simp] theorem map_id (H : DiagramContext P k C D) (X : Diagram P k C) :
    H.map (𝟙 X.complex) = 𝟙 (H.plug X).complex := by
  induction H <;> simp_all [map, plug, Diagram.complex, Pairing.tensorMap_id]

/-- Placement preserves composition. No disjointness hypothesis is required. -/
@[simp] theorem map_comp (H : DiagramContext P k C D) {X Y Z : Diagram P k C}
    (φ : X.complex ⟶ Y.complex) (ψ : Y.complex ⟶ Z.complex) :
    H.map (φ ≫ ψ) = H.map φ ≫ H.map ψ := by
  induction H <;> simp_all [map, plug, Diagram.complex,
    ← Pairing.tensorMap_comp, ← CategoryTheory.Functor.map_comp]

/-- Place both sides of an explicit homotopy equivalence. -/
def mapHEquiv (H : DiagramContext P k C D) {X Y : Diagram P k C}
    (e : Cx.HEquiv X.complex Y.complex) :
    Cx.HEquiv (H.plug X).complex (H.plug Y).complex where
  hom := H.map e.hom
  inv := H.map e.inv
  hom_inv := by simpa only [map_comp, map_id] using H.map_homotopic e.hom_inv
  inv_hom := by simpa only [map_comp, map_id] using H.map_homotopic e.inv_hom

/-- Retarget a placed map along displayed endpoint isomorphisms. This lets successive,
possibly overlapping local sites share an exact intermediate complex. The isomorphisms
must be constructed (for example by subdivision); no planar isotopy is assumed. -/
def mapBetween (H : DiagramContext P k C D) {X Y : Diagram P k C}
    {K L : Cx (FoamCat P k D)} (s : K ≅ (H.plug X).complex)
    (t : L ≅ (H.plug Y).complex) (φ : X.complex ⟶ Y.complex) : K ⟶ L :=
  s.hom ≫ H.map φ ≫ t.inv

/-- Endpoint transport and placement preserve the specified local homotopy. -/
theorem mapBetween_homotopic (H : DiagramContext P k C D) {X Y : Diagram P k C}
    {K L : Cx (FoamCat P k D)} (s : K ≅ (H.plug X).complex)
    (t : L ≅ (H.plug Y).complex) {φ ψ : X.complex ⟶ Y.complex}
    (h : Cx.Homotopic φ ψ) : Cx.Homotopic (H.mapBetween s t φ) (H.mapBetween s t ψ) := by
  simpa only [mapBetween, Category.assoc] using
    ((H.map_homotopic h).comp_right s.hom).comp_left t.inv

/-- A turnback exterior: attach a flat web, permute its incoming ends, then close cuts.
The embedding records precisely which cuts survive. This is presented gluing data,
not a claim that an arbitrary permutation is geometrically planar. -/
def bent (X : FoamCat P k E) (θ : Equiv.Perm (C ⊕ E)) (f : D ↪ C ⊕ E) :
    DiagramContext P k C D := .close f (.reglue θ (.left .hole (.flat X)))

/-- Formula for the chain map in a turnback exterior. -/
theorem map_bent (X : FoamCat P k E) (θ : Equiv.Perm (C ⊕ E)) (f : D ↪ C ⊕ E)
    {Y Z : Diagram P k C} (φ : Y.complex ⟶ Z.complex) :
    (bent X θ f).map φ = (Cx.map (FoamCat.reindex f)).map
      ((Cx.map (FoamCat.reglue θ)).map
        (FoamCat.tensor.tensorMap φ (𝟙 (Cx.single X 0)))) := rfl

/-- Naturality for disjoint placements. Overlapping holes have no such interchange law. -/
theorem disjoint_naturality {X Y : Diagram P k C} {U V : Diagram P k D}
    (φ : X.complex ⟶ Y.complex) (ψ : U.complex ⟶ V.complex) :
    (DiagramContext.left .hole U).map φ ≫ (DiagramContext.right Y .hole).map ψ =
      (DiagramContext.right X .hole).map ψ ≫ (DiagramContext.left .hole V).map φ := by
  calc
    _ = FoamCat.tensor.tensorMap φ ψ := by
      simpa only [map, Category.comp_id, Category.id_comp] using
        (FoamCat.tensor.tensorMap_comp φ (𝟙 Y.complex) (𝟙 U.complex) ψ).symm
    _ = _ := by
      simpa only [map, Category.comp_id, Category.id_comp] using
        FoamCat.tensor.tensorMap_comp (𝟙 X.complex) φ ψ (𝟙 V.complex)

/-- Example: the explicit antiparallel R2 inverse pair cancels in any turnback exterior.
This checks the induced placed maps themselves, rather than only their local antecedents. -/
theorem bent_antiparallel_cancel (X : FoamCat P k E)
    (θ : Equiv.Perm (Bool ⊕ E)) (f : D ↪ Bool ⊕ E) :
    (bent X θ f).map (X := ReidemeisterDiagram.r2Strands)
      (Y := ReidemeisterDiagram.antiparallelBigon) FoamCat.RII.antiparallelInclusion ≫
      (bent X θ f).map (X := ReidemeisterDiagram.antiparallelBigon)
      (Y := ReidemeisterDiagram.r2Strands) FoamCat.RII.antiparallelProjection =
      𝟙 ((bent X θ f).plug ReidemeisterDiagram.r2Strands).complex := by
  calc
    _ = (bent X θ f).map (X := ReidemeisterDiagram.r2Strands)
        (Y := ReidemeisterDiagram.r2Strands)
        (FoamCat.RII.antiparallelInclusion ≫ FoamCat.RII.antiparallelProjection) :=
      (map_comp (X := ReidemeisterDiagram.r2Strands)
        (Y := ReidemeisterDiagram.antiparallelBigon) (Z := ReidemeisterDiagram.r2Strands)
        (bent X θ f) _ _).symm
    _ = (bent X θ f).map (𝟙 (ReidemeisterDiagram.r2Strands (P := P) (k := k)).complex) :=
      congrArg (fun φ : ReidemeisterDiagram.r2Strands.complex ⟶
        ReidemeisterDiagram.r2Strands.complex => (bent X θ f).map φ)
        FoamCat.RII.antiparallelInclusion_projection
    _ = _ := map_id _ _

end DiagramContext
end ExoticS4.Gl2.Tangle
