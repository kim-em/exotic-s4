import ExoticS4.Paper.Manifold.FourPlatCrossingSideGroups

/-!
# Reading transverse passages on the original crossing halves

A based passage across the negative transverse open piece reads the stable
letter of its entrance component followed by the inverse letter of its exit
component. The points and paths can be chosen anywhere in the named open
pieces and components.
-/

open TauCeti Set Topology
open OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen

noncomputable section

namespace ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap

variable (b : Bool)

private abbrev leftEndpoint {i : Fin 3} (q : roundOverlapRegion b i) :
    (roundStar b).U :=
  Set.inclusion ((roundStar b).overlap_subset_left () i) q

private abbrev rightEndpoint {i : Fin 3} (q : roundOverlapRegion b i) :
    (roundStar b).V () :=
  Set.inclusion ((roundStar b).overlap_subset_right () i) q

private theorem roundOpen_arrow_eq (side : Bool) {x y : roundCover b side}
    (a c : Arrow x y) : a = c := by
  have hs := @SimplyConnectedSpace.ofContractible (roundCover b side) _
    (roundCover_contractible b side)
  have h := (simply_connected_iff_unique_homotopic _).mp hs
  let : Unique (Arrow x y) := (h.2 x y).some
  exact Subsingleton.elim _ _

private abbrev connectorAt {i : Fin 3} (q : roundOverlapRegion b i)
    (l : Arrow (roundStar b).center (leftEndpoint b q))
    (r : Arrow ((roundStar b).sideBasepoint ()) (rightEndpoint b q)) :
    Arrow (roundStar b).basepoint ((roundStar b).sidePoint ()) :=
  l.map (into (roundStar b).U) ▷ (r.map (into ((roundStar b).V ()))).symm

set_option backward.isDefEq.respectTransparency false in
private theorem connectorAt_eq {i : Fin 3} (q : roundOverlapRegion b i)
    (l : Arrow (roundStar b).center (leftEndpoint b q))
    (r : Arrow ((roundStar b).sideBasepoint ()) (rightEndpoint b q)) :
    connectorAt b q l r = (roundStar b).connectingPath () i := by
  let P := roundStar b
  let : PathConnectedSpace (roundOverlapRegion b i) := roundOverlapRegion_pathConnected b i
  let s : Arrow (P.overlapBasepoint () i) q :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
  let a := P.leftPath () i
  let c := P.rightPath () i
  let sl := s.map (P.leftInclusion () i)
  let sr := s.map (P.rightInclusion () i)
  have hl : l = a ▷ sl := roundOpen_arrow_eq b true _ _
  have hr : r = c ▷ sr := roundOpen_arrow_eq b false _ _
  have hs : sr.map (into (P.V ())) = sl.map (into P.U) := P.bridge_map s
  change l.map (into P.U) ▷ (r.map (into (P.V ()))).symm =
    a.map (into P.U) ▷ (c.map (into (P.V ()))).symm
  rw [hl,hr]
  simp only [sl,sr,map_trans,rev_trans,hs,Path.Homotopic.Quotient.trans_assoc,right_cancelled]

/-- A based loop formed from a positive transverse tail, a negative transverse
passage, and the reverse of a second positive transverse tail. -/
def roundPassage {i j : Fin 3} (q : roundOverlapRegion b i) (r : roundOverlapRegion b j)
    (l : Arrow (roundStar b).center (leftEndpoint b q))
    (d : Arrow (rightEndpoint b q) (rightEndpoint b r))
    (k : Arrow (roundStar b).center (leftEndpoint b r)) :
    Loops (roundHalf b) (roundHalfMark b 2) :=
  toLoop (l.map (into (roundStar b).U) ▷ d.map (into ((roundStar b).V ())) ▷
    (k.map (into (roundStar b).U)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Read the two actual passage components in entrance-to-exit order. -/
theorem roundPassage_eq {i j : Fin 3} (q : roundOverlapRegion b i)
    (r : roundOverlapRegion b j)
    (l : Arrow (roundStar b).center (leftEndpoint b q))
    (d : Arrow (rightEndpoint b q) (rightEndpoint b r))
    (k : Arrow (roundStar b).center (leftEndpoint b r)) :
    roundPassage b q r l d k =
      (roundStar b).stableLetter () i * ((roundStar b).stableLetter () j)⁻¹ := by
  let P := roundStar b
  let : PathConnectedSpace (roundCover b false) :=
    let : ContractibleSpace (roundCover b false) := roundCover_contractible b false
    inferInstance
  let t : Arrow (P.sideBasepoint ()) (rightEndpoint b q) :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath (X := roundCover b false) _ _)
  have hi := connectorAt_eq b q l t
  have hj := connectorAt_eq b r k (t ▷ d)
  let u := l.map (into P.U)
  let v := k.map (into P.U)
  let w := d.map (into (P.V ()))
  let z := t.map (into (P.V ()))
  have hi' : P.connectingPath () i = u ▷ z.symm := hi.symm
  have hj' : P.connectingPath () j = v ▷ (z ▷ w).symm := by
    exact hj.symm.trans (by simp only [connectorAt,map_trans]; rfl)
  let h := P.connectingPath () P.preferred
  change toLoop (u ▷ w ▷ v.symm) =
    toLoop (P.connectingPath () i ▷ h.symm) * (toLoop (P.connectingPath () j ▷ h.symm))⁻¹
  rw [hi',hj']
  apply toPathClass_injective
  erw [toPathClass_mul,toPathClass_inv,toPathClass_toLoop,toPathClass_toLoop]
  simp [Path.Homotopic.Quotient.trans_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The preferred overlap marking is the common basepoint of the two transverse pieces
(paper X, lines 947–955 and 1034–1039). -/
theorem roundStar_connectingPath_preferred :
    (roundStar b).connectingPath () (roundStar b).preferred = .refl (roundHalfMark b 2) := by
  let P := roundStar b
  have he := (connectorAt_eq b (P.overlapBasepoint () P.preferred)
    (.refl P.center) (.refl (P.sideBasepoint ()))).symm
  change P.connectingPath () P.preferred =
    Path.Homotopic.Quotient.refl P.basepoint ▷
      (Path.Homotopic.Quotient.refl P.basepoint).symm at he
  change P.connectingPath () P.preferred = .refl P.basepoint
  simpa only [rev_refl, Path.Homotopic.Quotient.refl_trans] using he

set_option backward.isDefEq.respectTransparency false in
/-- A passage through the positive transverse piece, based in the negative piece, represents
the inverse stable letter of its entrance followed by the stable letter of its exit
(paper X, lines 947–955 and 1034–1039). -/
theorem roundPositivePassage_eq {i j : Fin 3} (q : roundOverlapRegion b i)
    (r : roundOverlapRegion b j)
    (l : Arrow ((roundStar b).sideBasepoint ()) (rightEndpoint b q))
    (d : Arrow (leftEndpoint b q) (leftEndpoint b r))
    (k : Arrow ((roundStar b).sideBasepoint ()) (rightEndpoint b r)) :
    toLoop (l.map (into (roundCover b false)) ▷ d.map (into (roundCover b true)) ▷
      (k.map (into (roundCover b false))).symm) =
      ((roundStar b).stableLetter () i)⁻¹ * (roundStar b).stableLetter () j := by
  let P := roundStar b
  let t : Arrow P.center (leftEndpoint b q) :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
  have hi := (connectorAt_eq b q t l).symm
  have hj := (connectorAt_eq b r (t ▷ d) k).symm
  apply toPathClass_injective
  rw [toPathClass_mul, toPathClass_inv]
  simp only [StarCover.stableLetter, toPathClass_toLoop]
  rw [show (roundStar b).connectingPath () i = connectorAt b q t l from hi,
    show (roundStar b).connectingPath () j = connectorAt b r (t ▷ d) k from hj,
    roundStar_connectingPath_preferred b]
  simp only [connectorAt, rev_trans, rev_rev, map_trans,
    Path.Homotopic.Quotient.trans_assoc, left_cancelled]
  let u : Arrow P.basepoint q.val := l.map (into (roundCover b false))
  let v : Arrow q.val r.val := d.map (into (roundCover b true))
  let w : Arrow P.basepoint r.val := k.map (into (roundCover b false))
  change u ▷ v ▷ w.symm = (Path.Homotopic.Quotient.refl P.basepoint).symm ▷
    u ▷ v ▷ w.symm ▷ Path.Homotopic.Quotient.refl P.basepoint
  simp

end ExoticS4.KnotBar.Satellite.FourPlat.CrossingOverlap
