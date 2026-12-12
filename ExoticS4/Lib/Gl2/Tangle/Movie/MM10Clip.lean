/- Assembled 4-step MM10 tetrahedron clips and ETW Lemma 4.16 phase agreement. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM10Recut
public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedEvaluator

/-!
# Assembled MM10 tetrahedron movie-move clips (`MM10Clip`)

Bar-Natan Fig. 12, ETW Lemma 4.16 (lines 2137–2142), and F lines 1272–1283.

Composes the four signed R3 step equivalences and their intermediate recut isomorphisms
on each side `side : Bool` of the tetrahedron movie move, identifies the common initial
and terminal four-strand endpoints between the two sides, and proves exact `+1`
evaluation on the alternating boundary pigment line `ThroughTest` in both forward and
reverse time directions over any commutative ring `R` with `[CommRing k] [Algebra k R]`
and `[Invertible (2 : R)]`. Deduces phase agreement (`+1`) between the two sides of MM10
and for any homotopy-invariant evaluator comparison (`SignedEvaluatorComparison`).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.Movie.MM10

open CategoryTheory
open ExoticS4.Movie.ExceptionalQuadruple.ReferenceWord

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}
  [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-! ### `ThroughTest` composition for chain homotopy equivalences -/

/-- Entry evaluation for the composite of two chain homotopy equivalences. -/
theorem ThroughTest.entry_hequiv_trans {D E F : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (w : ThroughTest F)
    (e1 : Cx.HEquiv D.complex E.complex) (e2 : Cx.HEquiv E.complex F.complex)
    (h1 : u.entry v e1.hom.f = 1 ∧ v.entry u e1.inv.f = 1)
    (h2 : v.entry w e2.hom.f = 1 ∧ w.entry v e2.inv.f = 1) :
    u.entry w (e1.trans e2).hom.f = 1 ∧ w.entry u (e1.trans e2).inv.f = 1 :=
  ⟨by change u.entry w (e1.hom.f ≫ e2.hom.f) = 1; rw [u.entry_comp v w, h1.1, h2.1, mul_one],
   by change w.entry u (e2.inv.f ≫ e1.inv.f) = 1; rw [w.entry_comp v u, h2.2, h1.2, mul_one]⟩

/-- Entry evaluation for the inverse of a chain homotopy equivalence. -/
theorem ThroughTest.entry_hequiv_symm {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (e : Cx.HEquiv D.complex E.complex)
    (h : u.entry v e.hom.f = 1 ∧ v.entry u e.inv.f = 1) :
    v.entry u e.symm.hom.f = 1 ∧ u.entry v e.symm.inv.f = 1 :=
  ⟨h.2, h.1⟩

/-- Entry evaluation for a chain isomorphism viewed as a `Cx.HEquiv`. -/
theorem ThroughTest.entry_hequiv_ofIso {D E : Diagram P k (Fin 4)}
    (u : ThroughTest D) (v : ThroughTest E) (Φ : D.complex ≅ E.complex)
    (h : u.entry v Φ.hom.f = 1 ∧ v.entry u Φ.inv.f = 1) :
    u.entry v (Cx.HEquiv.ofIso Φ).hom.f = 1 ∧ v.entry u (Cx.HEquiv.ofIso Φ).inv.f = 1 :=
  h

/-! ### Assembled 4-step MM10 clips -/

/-- One measured R3 step from `stillDiagram side step.castSucc` to `stillDiagram side step.succ`,
sandwiching the local R3 step equivalence between its incoming and outgoing recut isomorphisms. -/
def measuredStep (side : Bool) (step : Fin 4) :
    Cx.HEquiv (stillDiagram (P := P) (k := k) side step.castSucc).complex
      (stillDiagram side step.succ).complex :=
  (Cx.HEquiv.ofIso (preRecutIso side step)).trans
    ((stepEquiv side step).trans (Cx.HEquiv.ofIso (postRecutIso side step)))

/-- Every measured R3 step evaluates to `+1` on `ThroughTest` in both time directions. -/
theorem measuredStep_entry (side : Bool) (step : Fin 4) :
    let u := stillDiagramTest (P := P) (k := k) side step.castSucc
    let v := stillDiagramTest (P := P) (k := k) side step.succ
    u.entry v (measuredStep side step).hom.f = 1 ∧
      v.entry u (measuredStep side step).inv.f = 1 :=
  ThroughTest.entry_hequiv_trans _ _ _ _ _
    (ThroughTest.entry_hequiv_ofIso _ _ _ (preRecutIso_entry side step))
    (ThroughTest.entry_hequiv_trans _ _ _ _ _
      (stepEquiv_entry side step)
      (ThroughTest.entry_hequiv_ofIso _ _ _ (postRecutIso_entry side step)))

/-- Full 4-step MM10 chain equivalence in physical forward movie order on `side : Bool`. -/
def sideClip (side : Bool) :
    Cx.HEquiv (stillDiagram (P := P) (k := k) side 0).complex
      (stillDiagram side 4).complex :=
  ((measuredStep side 0).trans (measuredStep side 1)).trans
    ((measuredStep side 2).trans (measuredStep side 3))

/-- Both 4-step MM10 clips evaluate to `+1` on `ThroughTest` in both forward and reverse
time directions. -/
theorem sideClip_entry (side : Bool) :
    let u := stillDiagramTest (P := P) (k := k) side 0
    let v := stillDiagramTest (P := P) (k := k) side 4
    u.entry v (sideClip side).hom.f = 1 ∧ v.entry u (sideClip side).inv.f = 1 :=
  ThroughTest.entry_hequiv_trans _ _ _ _ _
    (ThroughTest.entry_hequiv_trans _ _ _ _ _
      (measuredStep_entry side 0) (measuredStep_entry side 1))
    (ThroughTest.entry_hequiv_trans _ _ _ _ _
      (measuredStep_entry side 2) (measuredStep_entry side 3))

/-- Full 4-step MM10 chain equivalence indexed directly by `Placed.diagram side 0` to
`Placed.diagram side 4`. For `side = true` this is `sideClip true`; for `side = false`
the parameter stage order reverses physical movie order, so this is `(sideClip false).symm`. -/
def placedSideClip (side : Bool) :
    Cx.HEquiv (Placed.diagram (P := P) (k := k) side 0).complex
      (Placed.diagram side 4).complex :=
  match side with
  | true => sideClip true
  | false => (sideClip false).symm

/-- Exact alternating-line evaluation (`+1` in both directions) for `placedSideClip`. -/
theorem placedSideClip_entry (side : Bool) :
    let u := stillTest (P := P) (k := k) side 0
    let v := stillTest (P := P) (k := k) side 4
    u.entry v (placedSideClip side).hom.f = 1 ∧
      v.entry u (placedSideClip side).inv.f = 1 := by
  cases side
  · exact ThroughTest.entry_hequiv_symm _ _ _ (sideClip_entry false)
  · exact sideClip_entry true

/-- The right-hand (`side = true`) 4-step MM10 clip on the common endpoint chart. -/
def rightClip :
    Cx.HEquiv (Placed.diagram (P := P) (k := k) true 0).complex
      (Placed.diagram true 4).complex :=
  sideClip true

/-- The left-hand (`side = false`) 4-step MM10 clip transported to the common endpoint chart
via `initialEndIso` and `terminalEndIso`. -/
def leftClip :
    Cx.HEquiv (Placed.diagram (P := P) (k := k) true 0).complex
      (Placed.diagram true 4).complex :=
  (Cx.HEquiv.ofIso initialEndIso.symm).trans
    ((sideClip false).trans (Cx.HEquiv.ofIso terminalEndIso))

/-- Exact alternating-line evaluation (`+1` in both directions) for `rightClip`. -/
theorem rightClip_entry :
    let u := stillTest (P := P) (k := k) true 0
    let v := stillTest (P := P) (k := k) true 4
    u.entry v (rightClip (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (rightClip (P := P) (k := k)).inv.f = 1 :=
  sideClip_entry true

/-- Exact alternating-line evaluation (`+1` in both directions) for `leftClip`. -/
theorem leftClip_entry :
    let u := stillTest (P := P) (k := k) true 0
    let v := stillTest (P := P) (k := k) true 4
    u.entry v (leftClip (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (leftClip (P := P) (k := k)).inv.f = 1 :=
  ThroughTest.entry_hequiv_trans _ _ _ _ _
    (ThroughTest.entry_hequiv_ofIso _ _ _
      (ThroughTest.entry_iso_symm _ _ _ initialEndIso_entry))
    (ThroughTest.entry_hequiv_trans _ _ _ _ _
      (sideClip_entry false)
      (ThroughTest.entry_hequiv_ofIso _ _ _ terminalEndIso_entry))

/-! ### ETW Lemma 4.16 phase agreement -/

/-- **ETW Lemma 4.16 (MM10 phase agreement):** The two 4-step R3 paths of the tetrahedron
movie move agree on the alternating boundary pigment line `ThroughTest` with exact phase
`+1`, in both forward and reverse time directions. -/
theorem mm10_phase_agreement :
    let u := stillTest (P := P) (k := k) true 0
    let v := stillTest (P := P) (k := k) true 4
    u.entry v (leftClip (P := P) (k := k)).hom.f =
        u.entry v (rightClip (P := P) (k := k)).hom.f ∧
      u.entry v (leftClip (P := P) (k := k)).hom.f = 1 ∧
      v.entry u (leftClip (P := P) (k := k)).inv.f =
        v.entry u (rightClip (P := P) (k := k)).inv.f ∧
      v.entry u (leftClip (P := P) (k := k)).inv.f = 1 := by
  have hL := leftClip_entry (P := P) (k := k)
  have hR := rightClip_entry (P := P) (k := k)
  exact ⟨hL.1.trans hR.1.symm, hL.1, hL.2.trans hR.2.symm, hL.2⟩

/-- Any pair of chain maps homotopic to `leftClip.hom` and `rightClip.hom` agree on
`ThroughTest` with phase `+1`. -/
theorem mm10_homotopic_phase_agreement
    {f g : (Placed.diagram (P := P) (k := k) true 0).complex ⟶
      (Placed.diagram true 4).complex}
    (hf : Cx.Homotopic f leftClip.hom) (hg : Cx.Homotopic g rightClip.hom) :
    let u := stillTest (P := P) (k := k) true 0
    let v := stillTest (P := P) (k := k) true 4
    u.entry v f.f = u.entry v g.f ∧ u.entry v f.f = 1 := by
  intro u v
  have hL := (u.entry_homotopic v hf).trans (leftClip_entry (P := P) (k := k)).1
  have hR := (u.entry_homotopic v hg).trans (rightClip_entry (P := P) (k := k)).1
  exact ⟨hL.trans hR.symm, hL⟩

/-- Reverse-time homotopy phase agreement: any pair of chain maps homotopic to
`leftClip.inv` and `rightClip.inv` agree on `ThroughTest` with phase `+1`. -/
theorem mm10_homotopic_phase_agreement_inv
    {f g : (Placed.diagram (P := P) (k := k) true 4).complex ⟶
      (Placed.diagram true 0).complex}
    (hf : Cx.Homotopic f leftClip.inv) (hg : Cx.Homotopic g rightClip.inv) :
    let u := stillTest (P := P) (k := k) true 0
    let v := stillTest (P := P) (k := k) true 4
    v.entry u f.f = v.entry u g.f ∧ v.entry u f.f = 1 := by
  intro u v
  have hL := (v.entry_homotopic u hf).trans (leftClip_entry (P := P) (k := k)).2
  have hR := (v.entry_homotopic u hg).trans (rightClip_entry (P := P) (k := k)).2
  exact ⟨hL.trans hR.symm, hL⟩

/-- Any homotopy-invariant evaluator comparison against the two MM10 reference clips
(`SignedEvaluatorComparison`) yields identical alternating-line readings equal to `+1`. -/
theorem mm10_evaluator_phase_agreement
    {K L : Cx (FoamCat P k (Fin 4))}
    (source : K ≅ (Placed.diagram (P := P) (k := k) true 0).complex)
    (target : L ≅ (Placed.diagram true 4).complex)
    (readLeft readRight : K ⟶ L)
    (h : SignedEvaluatorComparison source target readLeft readRight
      leftClip.hom rightClip.hom Cx.Homotopic) :
    let u := stillTest (P := P) (k := k) true 0
    let v := stillTest (P := P) (k := k) true 4
    u.entry v (source.inv ≫ readLeft ≫ target.hom).f =
        u.entry v (source.inv ≫ readRight ≫ target.hom).f ∧
      u.entry v (source.inv ≫ readLeft ≫ target.hom).f = 1 :=
  mm10_homotopic_phase_agreement h.left h.right

/-- Reverse-time `SignedEvaluatorComparison` phase agreement for MM10. -/
theorem mm10_evaluator_phase_agreement_inv
    {K L : Cx (FoamCat P k (Fin 4))}
    (source : K ≅ (Placed.diagram (P := P) (k := k) true 4).complex)
    (target : L ≅ (Placed.diagram true 0).complex)
    (readLeft readRight : K ⟶ L)
    (h : SignedEvaluatorComparison source target readLeft readRight
      leftClip.inv rightClip.inv Cx.Homotopic) :
    let u := stillTest (P := P) (k := k) true 0
    let v := stillTest (P := P) (k := k) true 4
    v.entry u (source.inv ≫ readLeft ≫ target.hom).f =
        v.entry u (source.inv ≫ readRight ≫ target.hom).f ∧
      v.entry u (source.inv ≫ readLeft ≫ target.hom).f = 1 :=
  mm10_homotopic_phase_agreement_inv h.left h.right

end ExoticS4.Gl2.Tangle.Movie.MM10
