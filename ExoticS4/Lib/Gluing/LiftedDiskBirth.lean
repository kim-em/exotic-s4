/-
Length-zero placement of a local cup at the actual lifted cut tangles
(F l.254–266, 578–586, 692–698, 1272–1283).
-/
module

public import ExoticS4.Lib.Gluing.MarkedBankSewing
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reduction
public import ExoticS4.Lib.Gl2.Tangle.Shift

/-!
# Placing a disk birth across two lifted ends

The local foam cup acts in the negative bank while the positive bank
and the joining band are stationary. Its relative insertion has the
same coefficient on both sides of the two-sided cap bar.
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedExcision

open DGCat Strict
open scoped TensorProduct

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
  {F : FaceTheory k o cut T} {C : S.ProductCollar} (E : MarkedExcision F C)

/-- Hold the positive tangle and its lifted seam profile fixed. Its
identity is the spectator coefficient in joint sewing (F l.254–266, 578–586). -/
def negativePlacement {p : E.bands.Conf} (b : S.PieceTangle .pos (E.profile p)) :
    DGFunctor (E.negative.Cat p) F.C :=
  (inrFunctor _ _ (E.posObj p b)).comp (E.bankSewing p)

/-- The fixed-bank map inserts exactly the moving arrow and the spectator
identity at the actual lifted product band (F l.254–266, 578–586). -/
theorem negativePlacement_onProduct {p : E.bands.Conf}
    (b : S.PieceTangle .pos (E.profile p))
    (band : C.BandTangle (E.profile p) (E.profile p)) (product : band.IsProduct)
    {x y : (E.negative.Cat p).Obj} (f : ((E.negative.Cat p).Hom x y).V) :
    let z := E.posObj p b
    let e := (E.band_unit p band product).symm
    ((E.negativePlacement b).map x y).f f =
      (E.insert (x := ⟨p, x, z⟩) (y := ⟨p, y, z⟩) band).f
        ((E.negative.castCoefficient x y e).f ((E.negative.bankCoefficient x y).f f) ⊗ₜ[k]
          (E.positive.castCoefficient z z e).f
            ((E.positive.bankCoefficient z z).f ((E.positive.Cat p).id z))) :=
  E.bankSewing_onProduct p (x := (x, E.posObj p b)) (y := (y, E.posObj p b))
    band product f ((E.positive.Cat p).id (E.posObj p b))

/-- Compose the local disk action with marked excision. Use the exact
lifted readings to identify the result on every object, retaining
composition and identities (F l.254–266, 578–586, 692–698). -/
def liftedNegativePlacement {D : DGCat k} {p : E.bands.Conf}
    (b : S.PieceTangle .pos (E.profile p)) (J : DGFunctor D (E.negative.Cat p))
    (a : D.Obj → S.PieceTangle .neg (E.profile p)) (t : D.Obj → F.Link)
    (objects : ∀ i, J.obj i = E.negObj p (a i))
    (read : ∀ i, C.Reading (t i) (E.profile p) (a i) b) : DGFunctor D F.C :=
  let K := J.comp (E.negativePlacement b)
  let h : ∀ i, K.obj i = F.obj (t i) := fun i =>
    (congrArg (E.negativePlacement b).obj (objects i)).trans
      (E.bankSewing_obj _ _ _ _ (read i))
  { obj := fun i => F.obj (t i)
    map := fun i j => (F.C.castHom (h i) (h j)).comp (K.map i j)
    map_id := fun i => (congrArg (F.C.castHom (h i) (h i)).f (K.map_id i)).trans
      (F.C.castHom_id_obj (h i))
    map_comp := fun i j l f g =>
      (congrArg (F.C.castHom (h i) (h l)).f (K.map_comp i j l f g)).trans
        (F.C.castHom_comp_f (h i) (h j) (h l) _ _) }

end ExoticS4.MarkedExcision

namespace ExoticS4.MarkedExcision

open CategoryTheory Gl2 Gl2.Tangle DGCat

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} {B : Type}

/-- The full dg Hom of a crossingless exterior before and after adding
a bare circle. Both objects retain their original shift (F l.1196–1200). -/
def birthDisk (W : FoamCat P k B) : DGCat k :=
  FoamCat.dgCatOn (fun b : Bool => Cx.single (if b then W.circleObject else W) 0)

/-- Read the canonical birth chain map using a quantum shift on its target. -/
def birthMapToShift (W : FoamCat P k B) :
    Cx.single W 0 ⟶ (FoamCat.shiftCx (-1)).obj (Cx.single W.circleObject 0) :=
  W.birthMap ≫ eqToHom (Cx.map_single (FoamCat.shiftFunctor P k B (-1)) W.circleObject 0).symm

/-- The ordinary Morse cup between the unshifted local tangles. The stored
quantum degree is `-1`, as in the signed birth evaluator (F l.1272–1283). -/
def birthLetter (W : FoamCat P k B) : ((birthDisk W).Hom false true).V :=
  FoamCat.homIncl _ _ (-1) (birthMapToShift W).f

theorem birthLetter_closed (W : FoamCat P k B) :
    ((birthDisk W).Hom false true).d (birthLetter W) = 0 :=
  FoamCat.homIncl_closed (-1) (birthMapToShift W)

theorem birthLetter_deg (W : FoamCat P k B) :
    birthLetter W ∈ ((birthDisk W).Hom false true).deg 0 (-1) :=
  FoamCat.homIncl_deg (-1) (birthMapToShift W)

section Placement

variable {X : ClosedSmooth4} {cut : Cut X} {o : X.Orientation}
  {T : ThomModel} {S : cut.Seam} {F : FaceTheory k o cut T}
  {C : S.ProductCollar} (E : MarkedExcision F C)
  {s t : F.Link} {p : E.bands.Conf}
  {a a' : S.PieceTangle .neg (E.profile p)} {b : S.PieceTangle .pos (E.profile p)}
  (hs : C.Reading s (E.profile p) a b) (ht : C.Reading t (E.profile p) a' b)
  (W : FoamCat P k B) (J : DGFunctor (birthDisk W) (E.negative.Cat p))
  (emptyObj : J.obj false = E.negObj p a) (circleObj : J.obj true = E.negObj p a')

/-- The supplied disk-to-bank action, followed by the stationary joining-band
insertion, lands in the Hom of the actual lifted ends (F l.578–586, 692–698). -/
def birthPlacement :
    GComplex.Hom ((birthDisk W).Hom false true) (F.C.Hom (F.obj s) (F.obj t)) :=
  (E.liftedNegativePlacement b J (fun i : Bool => if i then a' else a)
    (fun i : Bool => if i then t else s)
    (fun i => Bool.rec emptyObj circleObj i) (fun i => Bool.rec hs ht i)).map false true

/-- The birth uses the actual foam matrix in the common face category,
with the original phase represented as a scalar (F l.578–586, 1272–1283). -/
def placedBirth (phase : k) : (F.C.Hom (F.obj s) (F.obj t)).H :=
  (E.birthPlacement hs ht W J emptyObj circleObj).mapH
    (phase • ((birthDisk W).Hom false true).cls (birthLetter W) (birthLetter_closed W))

/-- The placed class retains both degrees of the local Morse arrow
(F l.1200, 1272–1283). -/
theorem placedBirth_deg (phase : k) :
    E.placedBirth hs ht W J emptyObj circleObj phase ∈ (F.C.Hom (F.obj s) (F.obj t)).Hdeg 0 (-1) :=
  (E.birthPlacement hs ht W J emptyObj circleObj).mapH_mem_Hdeg
    (Submodule.smul_mem _ _ (((birthDisk W).Hom false true).cls_mem_Hdeg
      (birthLetter_closed W) (birthLetter_deg W)))

/-- The two cap actions on the same placed disk give identical bar classes,
with the same scalar even for nonrepresentable exterior caps (F l.692–698).
The comparison uses the signed length-one word, with both exterior classes
retained. -/
theorem placedBirth_balance (phase : k) (M : F.C.RightModule) (L : F.C.LeftModule)
    (m : (M.obj (F.obj t)).H) (x : (L.obj (F.obj s)).H) :
    (barPair M L (F.obj t)).mapH₂ m
        ((L.act (F.obj s) (F.obj t)).mapH₂
          (E.placedBirth hs ht W J emptyObj circleObj phase) x) =
      (barPair M L (F.obj s)).mapH₂
        ((M.act (F.obj s) (F.obj t)).mapH₂ m
          (E.placedBirth hs ht W J emptyObj circleObj phase)) x :=
  barPair_balance M L m (E.placedBirth hs ht W J emptyObj circleObj phase) x

/-- A nonzero balanced disk pairing detects any discrepancy between two
independently chosen phases (F l.692–698, 1272–1283). -/
theorem placedBirth_balance_iff_phase_eq (phaseNeg phasePos : k)
    (M : F.C.RightModule) (L : F.C.LeftModule)
    (m : (M.obj (F.obj t)).H) (x : (L.obj (F.obj s)).H)
    (nonzero : (barPair M L (F.obj t)).mapH₂ m
      ((L.act (F.obj s) (F.obj t)).mapH₂ (E.placedBirth hs ht W J emptyObj circleObj 1) x) ≠ 0) :
    (barPair M L (F.obj t)).mapH₂ m
        ((L.act (F.obj s) (F.obj t)).mapH₂
          (E.placedBirth hs ht W J emptyObj circleObj phaseNeg) x) =
      (barPair M L (F.obj s)).mapH₂
        ((M.act (F.obj s) (F.obj t)).mapH₂ m
          (E.placedBirth hs ht W J emptyObj circleObj phasePos)) x ↔ phaseNeg = phasePos := by
  have balance := E.placedBirth_balance hs ht W J emptyObj circleObj (1 : k) M L m x
  simp only [placedBirth, map_smul, LinearMap.smul_apply, one_smul] at balance nonzero ⊢
  rw [← balance]
  exact (smul_left_injective k nonzero).eq_iff

end Placement

end ExoticS4.MarkedExcision
