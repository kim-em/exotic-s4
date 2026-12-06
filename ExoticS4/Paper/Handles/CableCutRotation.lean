import ExoticS4.Lib.Gluing.CollarPathCategory
import ExoticS4.Paper.Handles.CableCollarPlacement
import ExoticS4.Paper.Manifold.CableFramedReturn

/-!
# Marked rotations at the cable cut

X l.5844–5849, 5865–5871. Use the point in the actual unfolded cuff and
the ambient fibre frame as the parameter. A reading of paths in this
parameter space and a dg placement beside the cut object give the marked
comparison for each cuff orbit.
-/

noncomputable section

namespace ExoticS4.Handles.CableCutRotation

open CategoryTheory DGCat DGCat.ReturningCollar KnotBar.CableBar Strict
open scoped unitInterval

variable {U : TopologicalSpace.Opens ℂ}

/-- The geometric parameter records both the actual collar point and the
ambient frame phase (X l.5844–5849). -/
def framedTrack (z : HalfTurnFiber) (hz : (z : ℂ) ^ 2 ∈ U) :
    C(ℝ, cuffRegion U × Circle) :=
  ⟨fun t => (cuffUnfold z hz t, (Circle.exp (t / 2))⁻¹),
    ((continuous_unfoldAngle.comp (continuous_const.prodMk continuous_id)).subtype_mk _).prodMk
      ((Circle.isCoveringMap_exp.continuous.comp (continuous_id.div_const 2)).inv)⟩

/-- The second coordinate is the derivative on the initial unit frame,
also in the interior of each passage (X l.5846–5849). -/
theorem framedTrack_frame (z : HalfTurnFiber) (hz : (z : ℂ) ^ 2 ∈ U) (t : ℝ) :
    ((framedTrack z hz t).2 : ℂ) = angularFrame t 1 := by
  change (((Circle.exp (t / 2))⁻¹ : Circle) : ℂ) = angularFrame t 1
  simp [angularFrame_apply]

/-- On the exchanged double passage this is the winding minus one frame
loop of the actual cable (X l.5848–5849, 5867–5871). -/
theorem framedTrack_double (z : HalfTurnFiber) (hz : (z : ℂ) ^ 2 ∈ exchangedCuffBase) (t : I) :
    (framedTrack z hz (4 * Real.pi * (t : ℝ))).2 = exchangedFrameLoop t :=
  Circle.ext ((framedTrack_frame z hz _).trans (exchangedFrameLoop_apply t).symm)

variable {k : Type} [Field k] {P B L : DGCat k}
  (compare : DGFunctor B L) (place : DGFunctor (P.tensor L) B)
  (paths : FundamentalGroupoid (cuffRegion U × Circle) ⥤ DegreeZero P)
  (z : HalfTurnFiber) (hz : (z : ℂ) ^ 2 ∈ U)

/-- The parameter objects at each lifted time are read in the same collar
chart on the pants and collar side (X l.5846–5849). -/
abbrev mark (t : ℝ) : DegreeZero P := paths.obj ⟨framedTrack z hz t⟩

/-- The isomorphism read on a specified framed segment, before placing it
beside a cut object (X l.5847–5849). -/
def segmentIso (s t : ℝ) : mark paths z hz s ≅ mark paths z hz t :=
  pathIso paths ((Path.segment s t).map (framedTrack z hz).continuous)

/-- A named chain for one of the marked passages (X l.5847–5849). -/
structure Passage (s t : ℝ) where
  /-- Forward cylinder on the specified angular segment (X l.5847–5849). -/
  chain : ModuleCycle (P.coyoneda (mark paths z hz t)) (mark paths z hz s)
  reads : cycleClass chain = (segmentIso paths z hz s t).hom.val

/-- A marked homotopy reading always admits a degree-zero chain lift
(X l.5847–5849). Specific cylinder representatives can be supplied directly. -/
def Passage.ofClass (s t : ℝ) : Passage paths z hz s t :=
  ⟨readCycle (segmentIso paths z hz s t).hom, readCycle_spec _⟩

/-- In the linear path model this is the actual segment as a basis chain.
It works on either slab and requires no choices of cylinder lifts
(X l.5845–5849, 5865–5871). -/
def basisPassage (k : Type) [Field k] (s t : ℝ) :
    Passage (basisReading k (cuffRegion U × Circle)) z hz s t :=
  let γ := (Path.segment s t).map (framedTrack z hz).continuous
  ⟨basisCycle k (FundamentalGroupoid.fromPath (.mk γ)), rfl⟩

/-- The normal component of the full exchanged passage differs from the
stationary cylinder already on the linear path chains (X l.5848–5849,
5867–5871). Its endpoints agree and its degree is minus one. -/
theorem exchangedFrame_basis_ne_id (k : Type) [Field k] :
    (basisCycle k (FundamentalGroupoid.fromPath (.mk exchangedFrameLoop))).val ≠
      (pathCategory k Circle).id ⟨(1 : Circle) ^ (-1 : ℤ)⟩ := by
  intro h
  have he := Finsupp.single_left_injective (one_ne_zero (α := k)) h
  have hd := Circle.degree_eq_of_homotopic (Path.Homotopic.Quotient.exact
    (show Path.Homotopic.Quotient.mk exchangedFrameLoop = .mk (Path.refl _) from he))
  simp only [degree_exchangedFrameLoop, Circle.degree_refl] at hd
  omega

/-- The dg endofunctor at a cut mark after the signed comparison
(X l.5844–5849). -/
abbrev returnAt (t : ℝ) := atMark (place.comp compare) (mark paths z hz t)

/-- The one-period fixed-cuff rotation compares the two return functors
on all Homs (X l.5845–5849, 5865–5871). -/
def fixedRotation
    (paths : FundamentalGroupoid (cuffRegion fixedCuffBase × Circle) ⥤ DegreeZero P)
    (z : HalfTurnFiber) (hz : (z : ℂ) ^ 2 ∈ fixedCuffBase)
    (u : Passage paths z hz 0 (2 * Real.pi)) :
    (returnAt compare place paths z hz 0).NatQuasiIso
      (returnAt compare place paths z hz (2 * Real.pi)) :=
  ofMarkedIso (place.comp compare) _ u.chain u.reads

/-- The normalized fixed-cuff trace comparison uses the geometric path
on its coefficient (X l.5865–5871). -/
theorem fixedTrace_quasiIso
    (paths : FundamentalGroupoid (cuffRegion fixedCuffBase × Circle) ⥤ DegreeZero P)
    (z : HalfTurnFiber) (hz : (z : ℂ) ^ 2 ∈ fixedCuffBase)
    (u : Passage paths z hz 0 (2 * Real.pi)) :
    (Trace.mapHom (collarReturnCoefficient _ _
      (fixedRotation compare place paths z hz u))).QuasiIso :=
  collarReturnTrace_quasiIso _ _ _

section Exchanged

variable (paths : FundamentalGroupoid (cuffRegion exchangedCuffBase × Circle) ⥤ DegreeZero P)
  (z : HalfTurnFiber) (hz : (z : ℂ) ^ 2 ∈ exchangedCuffBase)
  (u : Passage paths z hz 0 (2 * Real.pi)) (v : Passage paths z hz (2 * Real.pi) (4 * Real.pi))

/-- The frame at the exchanged bank is the common endpoint of the two
segments. Stack their marked chains in passage order (X l.5848–5849, 5867–5871). -/
def exchangedRotation :
    (returnAt compare place paths z hz 0).NatQuasiIso
      (returnAt compare place paths z hz (4 * Real.pi)) :=
  twoPassages compare place _ _ u.chain v.chain u.reads v.reads

/-- Contract the intermediate cuff and use the two framed passages on
the resulting return. The endpoint identification names the initial
two-cuff transport (X l.5867–5871). -/
theorem exchangedTrace_quasiIso {L' : DGCat k} (F : DGFunctor L' L) (G : DGFunctor L L')
    (start : F.compFunctor G = returnAt compare place paths z hz 0) :
    (exchangedCollarTrace (returnAt compare place paths z hz (4 * Real.pi)) F G
      ((congrArg (fun H : DGFunctor L L => H.NatQuasiIso
        (returnAt compare place paths z hz (4 * Real.pi))) start).mpr
          (exchangedRotation compare place paths z hz u v))).QuasiIso :=
  exchangedCollarTrace_quasiIso _ F G _

end Exchanged

/-- The two orbit comparisons for a joint placement of each linearized
framed collar with the cut, followed by the same signed gluing functor
(X l.5844–5849, 5865–5871). The legs stay ordered fixed, exchanged. -/
def linearOrbitRotations
    (fixed : DGFunctor ((pathCategory k (cuffRegion fixedCuffBase × Circle)).tensor L) B)
    (exchanged : DGFunctor ((pathCategory k (cuffRegion exchangedCuffBase × Circle)).tensor L) B)
    (a b : HalfTurnFiber) (ha : (a : ℂ) ^ 2 ∈ fixedCuffBase)
    (hb : (b : ℂ) ^ 2 ∈ exchangedCuffBase) :
    (atMark (fixed.comp compare) ⟨framedTrack a ha 0⟩).NatQuasiIso
        (atMark (fixed.comp compare) ⟨framedTrack a ha (2 * Real.pi)⟩) ×
      (atMark (exchanged.comp compare) ⟨framedTrack b hb 0⟩).NatQuasiIso
        (atMark (exchanged.comp compare) ⟨framedTrack b hb (4 * Real.pi)⟩) :=
  ⟨fixedRotation compare fixed _ a ha (basisPassage a ha k _ _),
    exchangedRotation compare exchanged _ b hb (basisPassage b hb k _ _) (basisPassage b hb k _ _)⟩

end ExoticS4.Handles.CableCutRotation
