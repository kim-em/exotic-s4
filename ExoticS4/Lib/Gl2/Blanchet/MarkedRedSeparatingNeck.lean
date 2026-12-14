module

public import ExoticS4.Lib.Gl2.Blanchet.MarkedSurfaceReplacement
public import ExoticS4.Lib.Gl2.Blanchet.WholeWebSymmetry
public import ExoticS4.Lib.Gl2.Blanchet.SeparatingNeck

/-!
# Red separating neck cutting in marked sewings

The rank-one red state compares the actual red cut surfaces by their
total Euler characteristics and boundary counts. The two marked
replacements have the same blue cut facets and binding attachments.
This also covers closures that connect the two cut red facets through
the exterior (BHPW (2.7), l.496–498, l.616–627, l.728–747).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Blanchet

open scoped BigOperators

namespace FacetSurface

/-- Sum of Euler characteristics of all original cut facets
(BHPW l.458–487, l.525–530). -/
def totalEuler {B : Type} [Fintype B] (S : FacetSurface B) : ℤ :=
  ∑ c : S.Component, S.toNilPreFoam.eulerChar c

private theorem totalEuler_eq {B : Type} [Fintype B] (S : FacetSurface B) :
    S.totalEuler = 2 * (Fintype.card S.Component : ℤ) -
      2 * (∑ c, S.genus c : ℕ) - Fintype.card B := by
  classical
  have hb : ∑ c, S.boundaryCount c = Fintype.card B := by
    simpa only [boundaryCount, Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, mul_one] using Fintype.sum_fiberwise S.boundary (fun _ => (1 : ℕ))
  unfold totalEuler
  simp only [toNilPreFoam_eulerChar, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm _ (2 : ℤ), ← Nat.cast_sum, hb]

/-- At a fixed cut boundary subtracting two from the total Euler
characteristic negates the red state (BHPW l.496–498, l.710–714). -/
theorem redState_neg_of_totalEuler {B : Type} [Fintype B] (S T : FacetSurface B)
    (R : Type*) [CommRing R] (hχ : S.totalEuler = T.totalEuler - 2) :
    S.redState R = -T.redState R := by
  have hS := totalEuler_eq S
  have hT := totalEuler_eq T
  let s := (∑ c, S.genus c) + Fintype.card B + Fintype.card S.Component
  let t := (∑ c, T.genus c) + Fintype.card B + Fintype.card T.Component
  have he : s + 2 * Fintype.card T.Component = t + 2 * Fintype.card S.Component + 1 := by
    dsimp [s, t]
    omega
  have hp := congrArg (fun k : ℕ => (-1 : Coeff R) ^ k) he
  rw [redState_eq_pow R, redState_eq_pow R]
  change (-1 : Coeff R) ^ s = -((-1 : Coeff R) ^ t)
  simpa only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, pow_one, mul_neg] using hp

end FacetSurface

namespace MarkedWebSewing

open WebPrefoam.MarkedBoundary SeparatingNeck

variable {W V : BicoloredWeb} {F : WebPrefoam W} {G : WebPrefoam V}
  (D : MarkedWebSewing F G) (h : D.Compatible)

/-- The ordered sides at a binding form a finite set (BHPW l.478–487). -/
local instance redNeckSideFintype (red : Bool) : Fintype (FacetSide red) := Fintype.ofFinite _
/-- The marked input boundary has finitely many pieces (BHPW l.616–627). -/
local instance redNeckLeftFintype (red : Bool) : Fintype (Segment F red (D.sewing red).circleLeft
    (D.sewing red).marksLeft) := Fintype.ofFinite _
/-- The marked exterior boundary has finitely many pieces (BHPW l.616–627). -/
local instance redNeckRightFintype (red : Bool) : Fintype (Segment G red (D.sewing red).circleRight
    (D.sewing red).marksRight) := Fintype.ofFinite _
/-- The output cut boundary has finitely many circles (BHPW l.616–627). -/
local instance redNeckOutputFintype (red : Bool) :
    Fintype ((D.outputCorners red).Boundary D.CompositeBindingCircle) :=
  (D.outputCorners red).instFintypeBoundaryOfFinite _
/-- Use the cut-boundary indexing of each original prefoam (BHPW l.478–487, l.616–627). -/
local instance (priority := high) redNeckBoundaryFintype {U : BicoloredWeb}
    (P : WebPrefoam U) (red : Bool) :
    Fintype ((P.corners red).Boundary P.BindingCircle) :=
  (P.corners red).instFintypeBoundaryOfFinite _

private theorem outputSurfaceWithLeft_totalEuler
    (S : (red : Bool) → FacetSurface ((F.corners red).Boundary F.BindingCircle)) (red : Bool) :
    (D.outputSurfaceWithLeft h S red).totalEuler = (S red).totalEuler +
      (G.surface red).totalEuler - Nat.card (D.sewing red).Interval := by
  let s := D.sewing red
  have he (K : (D.outputSurfaceWithLeft h S red).Component) :
      (D.outputSurfaceWithLeft h S red).toNilPreFoam.eulerChar K =
        PartialSewing.eulerChar s.leftPiece s.rightPiece (D.markedLeftSurface S red)
          s.rightSurface K :=
    (FacetSurface.reindexBoundary_eulerChar
      (PartialSewing.sew s.leftPiece s.rightPiece (D.markedLeftSurface S red) s.rightSurface)
      (D.outputSewnBoundaryEquiv h red) K).trans (PartialSewing.sew_eulerChar _ _ _ _ K)
  unfold FacetSurface.totalEuler
  simp only [he]
  have hl := funext ((S red).reindexBoundary_eulerChar
    (boundaryEquiv F red s.circleLeft s.marksLeft))
  have hr := funext (surface_eulerChar G red s.circleRight s.marksRight)
  have hsum :=
    PartialSewing.sum_eulerChar s.leftPiece s.rightPiece (D.markedLeftSurface S red) s.rightSurface
  change (D.markedLeftSurface S red).toNilPreFoam.eulerChar = _ at hl
  erw [hl, hr] at hsum
  exact hsum

private theorem closedRed_totalEuler {U : BicoloredWeb} (P H : WebPrefoam U)
    (hH : P.BlueCornersCompatible H) :
    (P.closedWebComposite H hH).red.totalEuler = (P.surface true).totalEuler +
      (H.surface true).totalEuler - Nat.card {e : U.Edge // U.redEdge e = true} := by
  unfold FacetSurface.totalEuler
  calc
    _ = ∑ K, PartialComposition.eulerChar P H.reverse (.refl U) (.refl U.reverse) true K :=
      Finset.sum_congr rfl (fun K _ => P.closedWebComposite_red_eulerChar H hH K)
    _ = _ := by
      have he := PartialComposition.sum_eulerChar P H.reverse (.refl U) (.refl U.reverse) true
      erw [funext (WebPrefoam.reverse_surface_eulerChar H true)] at he
      exact he

private theorem joined_totalEuler {B C : Type} [Fintype B] [Fintype C]
    (v : C) (g : Option C → ℕ) (b : B → Option C) :
    (joinedSurface v g b).totalEuler = (cutSurface g b).totalEuler - 2 := by
  classical
  rw [FacetSurface.totalEuler_eq, FacetSurface.totalEuler_eq]
  have hg : (∑ c, (joinedSurface v g b).genus c) = ∑ c, (cutSurface g b).genus c := by
    change (∑ c, joinNat v g c) = ∑ c, g c
    have hf (c : C) : joinNat v g c = (if c = v then g none else 0) + g (some c) := by
      by_cases hc : c = v <;> simp [joinNat, hc]
    simp [hf, Fintype.sum_option, Finset.sum_add_distrib]
  rw [hg]
  have hc : Fintype.card (joinedSurface v g b).Component = Fintype.card C := rfl
  have hd : Fintype.card (cutSurface g b).Component = Fintype.card (Option C) := rfl
  rw [hc, hd, Fintype.card_option, Nat.cast_add, Nat.cast_one]
  ring

/-- Replace the red cut surface and sew it along the original marked
seam, retaining the entire blue surface (BHPW l.496–498, l.616–627). -/
abbrev sewRedSurface (T : FacetSurface ((F.corners true).Boundary F.BindingCircle)) :
    (D.webPrefoam h).CompatiblePrefoam :=
  ⟨D.webPrefoamWithLeft h (fun red => match red with | false => F.surface false | true => T)
    F.dots, fun _ _ => rfl⟩

variable (R : Type*) [CommRing R]

/-- The red separating neck-cutting combination uses the actual sewn
cut and joined surfaces (BHPW l.496–498, l.616–627). -/
def contextualRedSeparatingRelation {C : Type} [Fintype C]
    (v : C) (g : Option C → ℕ) (b : (F.corners true).Boundary F.BindingCircle → Option C) :
    (D.webPrefoam h).WebCombinations R :=
  Finsupp.single (D.sewRedSurface h (joinedSurface v g b)) 1 +
    Finsupp.single (D.sewRedSurface h (cutSurface g b)) 1

private theorem sewRedSurface_closed_totalEuler
    (T : FacetSurface ((F.corners true).Boundary F.BindingCircle))
    (H : WebPrefoam D.outputWeb) (hH : (D.webPrefoam h).BlueCornersCompatible H) :
    ((D.sewRedSurface h T).val.closedWebComposite H hH).red.totalEuler =
      T.totalEuler + (G.surface true).totalEuler - Nat.card (D.sewing true).Interval +
        @FacetSurface.totalEuler _ ((H.corners true).instFintypeBoundaryOfFinite _)
          (H.surface true) -
          Nat.card {e : D.outputWeb.Edge // D.outputWeb.redEdge e = true} :=
  (closedRed_totalEuler (D.sewRedSurface h T).val H hH).trans
    (congrArg (fun z : ℤ => z +
      @FacetSurface.totalEuler _ ((H.corners true).instFintypeBoundaryOfFinite _) (H.surface true) -
      Nat.card {e : D.outputWeb.Edge // D.outputWeb.redEdge e = true})
      (D.outputSurfaceWithLeft_totalEuler h
        (fun red => match red with | false => F.surface false | true => T) true))

set_option maxHeartbeats 800000 in
-- The closed attachments are compared through their original binding representatives.
/-- The red separating neck relation vanishes against every compatible
closing test on the actual marked output, in both pairing arguments
(BHPW l.496–498, l.616–627, l.728–747). -/
theorem contextualRedSeparatingRelation_mem_radicals {C : Type} [Fintype C]
    (v : C) (g : Option C → ℕ) (b : (F.corners true).Boundary F.BindingCircle → Option C) :
    D.contextualRedSeparatingRelation h R v g b ∈
      (D.webPrefoam h).webRadical R ⊓ (D.webPrefoam h).webClosingRadical R := by
  let P := D.webPrefoam h
  simp only [WebPrefoam.webClosingRadical_eq_webRadical, inf_idem]
  apply (Submodule.Quotient.mk_eq_zero (P.webRadical R)).mp
  apply (P.webStateSpace_mk_eq_zero_iff R _).mpr
  intro H
  let J := (D.sewRedSurface h (joinedSurface v g b)).val.closedWebComposite H.val H.property
  let K := (D.sewRedSurface h (cutSurface g b)).val.closedWebComposite H.val H.property
  have hJ := D.sewRedSurface_closed_totalEuler h (joinedSurface v g b) H.val H.property
  have hK := D.sewRedSurface_closed_totalEuler h (cutSurface g b) H.val H.property
  have hχ : J.red.totalEuler = K.red.totalEuler - 2 := by
    rw [show J.red.totalEuler = _ from hJ, show K.red.totalEuler = _ from hK,
      joined_totalEuler v g b]
    ring
  have hs := J.red.redState_neg_of_totalEuler K.red R hχ
  simp only [contextualRedSeparatingRelation, map_add, LinearMap.add_apply,
    WebPrefoam.webClosurePairing_single, mul_one, one_mul]
  change J.eval R + K.eval R = 0
  let j := (D.sewRedSurface h (joinedSurface v g b)).val
  let k := (D.sewRedSurface h (cutSurface g b)).val
  let e := (j.closedBindingNormalization H.val H.property).trans
    (k.closedBindingNormalization H.val H.property).symm
  let eu := e.prodCongr (Equiv.refl (Fin 2))
  have hattach (a : J.Binding × Fin 2) : J.blue.boundary a = K.blue.boundary (eu a) := by
    rcases a with ⟨s, i⟩
    obtain ⟨x, rfl⟩ := j.closedBindingClass_surjective H.val H.property s
    have hx : e (j.closedBindingClass H.val H.property x) =
        k.closedBindingClass H.val H.property x := by
      have hj := (j.closedBindingNormalization H.val H.property).apply_symm_apply
        (FacetGraph.component (j.selectedBinding (.refl _)) (H.val.selectedBinding (.refl _)) x)
      exact congrArg (k.closedBindingNormalization H.val H.property).symm hj
    change J.blue.boundary (j.closedBindingClass H.val H.property x, i) =
      K.blue.boundary (e (j.closedBindingClass H.val H.property x), i)
    rw [hx]
    exact (j.closedBindingClass_attachment H.val H.property false i x).trans
      (k.closedBindingClass_attachment H.val H.property false i x).symm
  have hg (c : J.blue.Component) : J.blue.genus c = K.blue.genus c := by
    have hJχ := (D.sewRedSurface h (joinedSurface v g b)).val.closedWebComposite_blue_eulerChar
      H.val H.property c
    have hKχ := (D.sewRedSurface h (cutSurface g b)).val.closedWebComposite_blue_eulerChar
      H.val H.property c
    have heχ : J.blue.toNilPreFoam.eulerChar c = K.blue.toNilPreFoam.eulerChar c :=
      hJχ.trans hKχ.symm
    have hb : J.blue.boundaryCount c = K.blue.boundaryCount c :=
      FacetSurface.boundaryCount_congr (S := J.blue) (T := K.blue) eu
        (Equiv.refl _) hattach c
    erw [FacetSurface.toNilPreFoam_eulerChar, FacetSurface.toNilPreFoam_eulerChar, hb] at heχ
    omega
  have he : J.eval R = -K.eval R := by
    classical
    simp only [ClosedPrefoam.eval, hs, neg_mul]
    apply congrArg (fun z => -(K.red.redState R * z))
    symm
    refine Fintype.sum_equiv (eu.symm.arrowCongr (Equiv.refl (Fin 2))) _ _ fun i => ?_
    symm
    congr 1
    · exact FacetSurface.blueState_congr R (S := J.blue) (T := K.blue)
        eu (Equiv.refl _) hattach hg (fun _ => rfl) i
    · exact Fintype.prod_equiv e _ _ fun _ => rfl
  rw [he, neg_add_cancel]

end MarkedWebSewing

end ExoticS4.Gl2.Blanchet
