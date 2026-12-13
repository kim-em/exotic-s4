module

public import ExoticS4.Lib.Gl2.Blanchet.WebLocalRelationInsertion
public import ExoticS4.Lib.Gl2.Blanchet.SignedSaddleStates
public import ExoticS4.Lib.Gl2.Blanchet.WebSurfaceReduction

/-!
# Both radicals and inserted red saddle relations

The two signs of BHPW (2.10), l.514–523, hold in both arguments of
actual whole-web closure, and after insertion along a closed common web.
The relation submodule here contains the actual local saddle differences;
it does not assert a presentation of embedded foams.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet.SignedSaddle

variable (R : Type*) [CommRing R]

/-- The literal local signed saddle difference (BHPW (2.10), l.514–523). -/
def signedDifference (c : Bool) : (foam false c).WebCombinations R :=
  Finsupp.single (compatibleFoam false c) 1 -
    (if c then 1 else -1 : Coeff R) • Finsupp.single (compatibleFoam true c) 1

/-- Both signed saddle differences vanish in both evaluation radicals,
against all compatible original prefoams (BHPW l.514–523, 728–774). -/
theorem signedDifference_mem_radicals (c : Bool) :
    signedDifference R c ∈ (foam false c).webRadical R ⊓ (foam false c).webClosingRadical R := by
  simpa only [WebPrefoam.webClosingRadical_eq_webRadical, inf_idem, signedDifference] using
    signedDifference_mem_webRadical R c

/-- Each signed saddle equation holds with the arbitrary test occupying
the first argument as well (BHPW l.514–523, 621–627, 728–774). -/
theorem foam_eval_signed_right (c : Bool) (G : WebPrefoam web)
    (h : (foam false c).BlueCornersCompatible G) :
    (G.closedWebComposite (foam false c) (h.symm _ _)).eval R =
      (if c then 1 else -1 : Coeff R) *
        (G.closedWebComposite (foam true c)
          (fun v j => ((foam_blueCornersCompatible true false c v j).trans (h v j)).symm)).eval
            R :=
  (G.closedWebComposite_eval_swap (foam false c) (h.symm _ _) R).trans
    ((foam_eval_signed R c G h).trans
      (congrArg ((if c then 1 else -1 : Coeff R) * ·)
        ((foam true c).closedWebComposite_eval_swap G
          (fun v j => (foam_blueCornersCompatible true false c v j).trans (h v j)) R)))

/-- The surface relations together with the indicated signed saddle
relation on their common ordered boundary (BHPW l.489–523). -/
def saddleSurfaceRelations (c : Bool) :
    Submodule (Coeff R) ((foam false c).WebCombinations R) :=
  (foam false c).surfaceRelations R ⊔ Submodule.span (Coeff R) {signedDifference R c}

/-- The explicitly generated saddle and surface submodule lies in
both actual evaluation radicals (BHPW l.489–523, 728–774). -/
theorem saddleSurfaceRelations_le_radicals (c : Bool) :
    saddleSurfaceRelations R c ≤
      (foam false c).webRadical R ⊓ (foam false c).webClosingRadical R := by
  exact sup_le ((foam false c).surfaceRelations_le_radicals R)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (signedDifference_mem_radicals R c)))

open PartialComposition in
/-- All actual partial insertions of these local saddle and surface
relations along closed common webs vanish in both output radicals
(BHPW l.489–523, 597–627, 728–774). -/
theorem inserted_saddleSurfaceRelations_mem_radicals {W U : BicoloredWeb}
    (c : Bool) (G : WebPrefoam U) (ι : W.Embedding web) (κ : W.reverse.Embedding U)
    (h : Compatible (foam false c) G ι κ)
    (x : (foam false c).WebCombinations R) (hx : x ∈ saddleSurfaceRelations R c) :
    insertLinear (foam false c) G ι κ h R x ∈
      (webPrefoam (foam false c) G ι κ h).webRadical R ⊓
        (webPrefoam (foam false c) G ι κ h).webClosingRadical R :=
  insertLinear_mem_radicals (foam false c) G ι κ h R x
    (saddleSurfaceRelations_le_radicals R c hx).1

end ExoticS4.Gl2.Blanchet.SignedSaddle
