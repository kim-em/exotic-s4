module

public import ExoticS4.Paper.SeamVolumeGeometry
public import ExoticS4.Lib.Homological.DGCat.CohomologyBar
public import ExoticS4.Paper.Characters.Trace

/-!
# Both actions of one marked volume

X 6281–6309, 6367–6383, 6498–6523, 8096–8127. The input is the polygon
data *before* adjoining a sector splitting. The local comparisons below mark
unnormalized sheets. Neither a normalized eigenvalue nor a sector is supplied.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.SeamVolume

open Handles.MatchedArcs

open Characters.SL2 in
/-- Cut a punctured torus along its self circle. With one whisker the two
meridians are g and a conjugate of its inverse. Closing the pants relation
determines the third lift and its signed trace (X 868–884, 6503–6515). -/
theorem handle_trace {A : Type*} [CommRing A] (g h : Matrix.SpecialLinearGroup (Fin 2) A) :
    tr g * tr (h * g⁻¹ * h⁻¹) * tr ((g * (h * g⁻¹ * h⁻¹))⁻¹) =
      tr g ^ 2 * tr (g * h * g⁻¹ * h⁻¹) := by
  rw [tr_conj, tr_inv, tr_inv, pow_two, mul_assoc g h, mul_assoc g (h * g⁻¹), mul_assoc h]

open Characters.SL2 in
/-- On knot bars 03 and 12 the two strand meridians multiply to the
peripheral meridian. Its longitude commutes with that product. Hence reading
the *other* meridian gives the same signed external trace, without choosing a
square root or a common sign (X 866–884, 1118–1125, 6506–6515). -/
theorem knot_external_trace {A : Type*} [CommRing A]
    (a b l : Matrix.SpecialLinearGroup (Fin 2) A) (peripheral : Commute (a * b) l) :
    tr (b * l * b⁻¹ * l⁻¹) = tr (a * l * a⁻¹ * l⁻¹) := by
  have transport : b * l * b⁻¹ = a⁻¹ * l * a := calc
    _ = a⁻¹ * ((a * b) * l * (a * b)⁻¹) * a := by group
    _ = _ := by rw [peripheral.eq]; group
  have word : b * l * b⁻¹ * l⁻¹ = a⁻¹ * (a * l * a⁻¹ * l⁻¹)⁻¹ * (a⁻¹)⁻¹ := by
    rw [transport]; group
  rw [word, tr_conj, tr_inv]

open Characters.SL2 in
/-- On bar 45, cutting at the other self circle interchanges the two generators
of the punctured torus. Its external word becomes the inverse, retaining the
signed trace (X 1125–1127, 6506–6515). -/
theorem free_external_trace {A : Type*} [CommRing A] (a b : Matrix.SpecialLinearGroup (Fin 2) A) :
    tr (b * a * b⁻¹ * a⁻¹) = tr (a * b * a⁻¹ * b⁻¹) := by
  rw [show b * a * b⁻¹ * a⁻¹ = (a * b * a⁻¹ * b⁻¹)⁻¹ by group, tr_inv]

/-- Opposite-end composition of the cable reads each leg in the two opposite
orientations. Before any determinant-one choice the two products are the two
ordinary squared traces (X 6299–6308, 6516–6519). -/
theorem cable_trace {A : Type} [Field A] (l r : Matrix (Fin 2) (Fin 2) A) :
    (l.trace * r.trace) * (l⁻¹.trace * r⁻¹.trace) = sqTrace l * sqTrace r := by
  exact mul_mul_mul_comm _ _ _ _

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}
  (M : PolygonData S)

/-- The combined ordinary and matched tests of the polygon chart. -/
abbrev tests := cableTests M.cableOrdinaryTests M.matchedTests

/-- The determinant-one self and external traces from the three *signed* handle
charts at order zero, before taking their squares (X 1117–1137, 6503–6515). -/
def traceAt (i : Fin 9) : M.Af :=
  (presentation M.matchedActive (tests M) true).read (signedReading M.matchedActive i) 0

/-- The actual handle matching equation at order zero (X 6147–6159, 6514–6515).
The sign of an external trace has not been chosen by taking a square root. -/
theorem traceAt_sq (i : Fin 9) :
    traceAt M i ^ 2 = M.t (matchPolygon (i.castLE (by decide))) := by
  simpa only [traceAt, PolygonData.t, squaredReading, ArcPresentation.read,
    ArcPresentation.coeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow] using
    handleCoeff_eq_polygon M.matchedActive (tests M) true i 0

/-- In order 0,3,1,2,4,5 the face products are self trace squared times
signed external trace. The last block is the opposite-end cable composition
on 6,7. It uses the two free legs, in Table 2 order (X 6498–6519). -/
def blockCoeff : Fin 7 → M.Af :=
  let r := traceAt M
  ![r 0 ^ 2 * r 2, r 1 ^ 2 * r 2, r 3 ^ 2 * r 5, r 4 ^ 2 * r 5,
    r 6 ^ 2 * r 8, r 7 ^ 2 * r 8,
    cableCoeff M.matchedActive (tests M) true 0 0 * cableCoeff M.matchedActive (tests M) true 1 0]

/-- The product is computed on the matched jet ring itself. Each signed external
trace occurs twice, even when its value is negative (X 6506–6523). -/
theorem block_product :
    (List.ofFn (blockCoeff M)).prod = (List.ofFn fun e : Fin 11 => M.t (slotPolygon e)).prod :=
  calc
    _ = (∏ i : Fin 9, traceAt M i ^ 2) * (M.t 0 * M.t 2) := by
      simp [blockCoeff, List.ofFn_succ, Fin.prod_univ_succ, cableCoeff, PolygonData.t]; ring
    _ = _ := by
      simp [traceAt_sq, List.ofFn_succ, Fin.prod_univ_succ, matchPolygon, slotPolygon]; ring

/-- Before any dg comparison, the two readings agree as a pair consisting of
the signed matched scalar and the component of the framed, lifted page
representative. No sector or marking map is an input (X 6498–6523, 8096–8120). -/
theorem geometric_readings :
    ((List.ofFn (blockCoeff M)).prod, banks cores,
        ZerothHomotopy.mk ((1 : Circle), liftReading K.cutY cores)) =
      ((List.ofFn fun e : Fin 11 => M.t (slotPolygon e)).prod, banks negCollars,
        ZerothHomotopy.mk ((-1 : Circle), liftReading K.cutY negCollars)) :=
  Prod.ext (block_product M) (Prod.ext (funext fun e =>
    (boundary_and_level e).1.trans (boundary_and_level e).2.1.symm) (framed_level K.cutY))

variable {M}

/-- Cohomology of the endomorphisms of the marked final vacuum object. -/
abbrev EndAt (M : PolygonData S) := (M.Rf.Hom M.ptf M.ptf).H
/-- Composition in seam cohomology, with the later arrow first. -/
abbrev mulAt := M.Rf.cohomologyCategory.compL M.ptf M.ptf M.ptf
/-- The polygon action of seam cohomology. -/
abbrev rightAct := M.Nf.cohomology.actR M.ptf M.ptf
/-- The page action of the same seam cohomology. -/
abbrev leftAct := M.Kf.cohomology.actL M.ptf M.ptf
/-- The class of the marked page vacuum. -/
abbrev vacuum (M : PolygonData S) := (M.Kf.obj M.ptf).cls M.kOf M.kOf_closed

private theorem right_mul (x : (M.Nf.obj M.ptf).H) (u v : EndAt M) :
    rightAct (M := M) x (mulAt (M := M) u v) =
      rightAct (M := M) (rightAct (M := M) x u) v :=
  (M.Nf.cohomology.actR_actR M.ptf M.ptf M.ptf v u x).symm

private theorem left_mul (u v : EndAt M) (x : (M.Kf.obj M.ptf).H) :
    leftAct (M := M) (mulAt (M := M) u v) x =
      leftAct (M := M) u (leftAct (M := M) v x) :=
  (M.Kf.cohomology.actL_actL M.ptf M.ptf M.ptf v u x).symm

/-- Disjoint stacking in a fixed order in the single actual endomorphism space
of the localized seam. No product on the polygon module is used (X 6363–6373). -/
def stack (M : PolygonData S) (word : List (EndAt M)) : EndAt M :=
  word.foldr (fun x y => mulAt (M := M) x y) (M.Rf.cohomologyCategory.id M.ptf)

/-- The eight oriented cores and the eleven ordered opposite pairs in the *same*
localized seam. Order the handle factors by bar and group the cable ends
(X 6367–6377, 8042–8058, 8109–8113). -/
structure Sheets (M : PolygonData S) where
  /-- Empty object at each core before placement. -/
  corePt : ∀ i, (S.seamAlg i).Obj
  corePt_eq : ∀ i, (S.seamToR i).obj (corePt i) = S.pt
  finalPt_eq : M.vacuumToFinal.obj S.pt = M.ptf
  /-- Class of the boundary-oriented free legs with the core as bounding chain. -/
  coreClass : ∀ i, ((S.seamAlg i).Hom (corePt i) (corePt i)).H
  /-- Order-zero opposite pair with the negative collar as bounding chain. -/
  slotClass : ∀ e, ((S.slotAlg e).Hom (M.slotVacuum e) (M.slotVacuum e)).H

namespace Sheets

variable (s : Sheets M)

/-- Place a local endomorphism at the common vacuum object. -/
def atSeam {A : DGCat k} (F : DGCat.DGFunctor A S.R) {a : A.Obj}
    (h : F.obj a = S.pt) (x : (A.Hom a a).H) : (S.R.Hom S.pt S.pt).H :=
  Eq.rec (motive := fun z _ => (S.R.Hom z z).H) ((F.map a a).mapH x) h

/-- Localize the *same* placed seam endomorphism for both actions. -/
def localize (x : (S.R.Hom S.pt S.pt).H) : EndAt M :=
  Eq.rec (motive := fun z _ => (M.Rf.Hom z z).H) ((M.vacuumToFinal.map S.pt S.pt).mapH x)
    s.finalPt_eq

/-- Localize the marked core representative through its own seam inclusion. -/
def core (i : Fin 8) :=
  s.localize (atSeam (S.seamToR i) (s.corePt_eq i) (s.coreClass i))

/-- The ordinary paired torus at the *source* of final localization. -/
def sourceSlot (e : Fin 11) := atSeam (S.slotToR e) (M.slot_vacuum e) (s.slotClass e)

/-- Localize the paired torus through its actual slot inclusion. -/
def slot (e : Fin 11) := s.localize (s.sourceSlot e)

/-- Actual factors in the order used to read the three handles and the cable. -/
def block : Fin 7 → EndAt M := ![s.core 0, s.core 3, s.core 1, s.core 2, s.core 4, s.core 5,
  mulAt (M := M) (s.core 6) (s.core 7)]

/-- Numerator of (10.1) with all eight oriented sheet factors. -/
def num := stack M (List.ofFn s.block)

/-- Denominator of (10.1) with all eleven slot factors. -/
def den := stack M (List.ofFn s.slot)

end Sheets

/-- The actual order-zero squared trace of a free leg of the cable. -/
def leg (i : Fin 2) : ((Handles.CableLegs.category M.cableOrdinaryTests).Hom () ()).H :=
  ((Handles.CableLegs.category M.cableOrdinaryTests).Hom () ()).cls
    (Handles.CableLegs.coeff M.cableOrdinaryTests i 0) rfl

private theorem scalar_leg (a : M.Af) (i : Fin 2) :
    (M.afMod.act () ()).mapH₂ (M.afCls a) (leg (M := M) i) =
      M.afCls (a * cableCoeff M.matchedActive (tests M) true i 0) :=
  ((M.afMod.act () ()).mapH₂_cls (x := a) (y := Handles.CableLegs.coeff M.cableOrdinaryTests i 0)
    rfl rfl).trans (congrArg M.afCls
      (cableScalarModule_act_coeff M.matchedActive M.cableOrdinaryTests M.matchedTests true a i 0))

/-- Insert a cable coefficient in the actual length-zero term of the polygon
skeleton. This uses the same inclusion that defines the scalar map. -/
def insertCable (a : M.Af) (x : (M.Rcab.obj ()).H) : (M.Nf.obj M.ptf).H :=
  ((M.skel M.ptf).incl 0).mapH (M.v0.mapH
    ((DGCat.barPair M.afMod M.Rcab ()).mapH₂ (M.afCls a) x))

/-- Each leg slides through the two-sided cable bar by its actual length-one
boundary, before taking the inclusion into the polygon skeleton (X 6516–6519). -/
theorem slide_leg (a : M.Af) (i : Fin 2) (x : (M.Rcab.obj ()).H) :
    insertCable a ((M.Rcab.act () ()).mapH₂ (leg (M := M) i) x) =
      insertCable (a * cableCoeff M.matchedActive (tests M) true i 0) x :=
  congrArg (fun z => ((M.skel M.ptf).incl 0).mapH (M.v0.mapH z))
    ((DGCat.barPair_balance M.afMod M.Rcab (M.afCls a) (leg (M := M) i) x).trans
      (congrArg (fun y => (DGCat.barPair M.afMod M.Rcab ()).mapH₂ y x) (scalar_leg a i)))

/-- The two free-leg actions on the cable vacuum, still on the unslid side
of its relative bar (X 6516–6519). -/
def cablePair (M : PolygonData S) : (M.Rcab.obj ()).H :=
  (M.Rcab.act () ()).mapH₂ (leg (M := M) 0)
    ((M.Rcab.act () ()).mapH₂ (leg (M := M) 1) ((M.Rcab.obj ()).cls M.cabUnit M.cabUnit_closed))

private theorem cable_pair_scalar (a : M.Af) :
    insertCable a (cablePair M) = M.scal (a * blockCoeff M 6) :=
  have empty (y : M.Af) :
      insertCable y ((M.Rcab.obj ()).cls M.cabUnit M.cabUnit_closed) = M.scal y :=
    congrArg (fun z => ((M.skel M.ptf).incl 0).mapH (M.v0.mapH z))
      (DGCat.barPair_mapH₂_eq_barClass M.afMod M.Rcab () (m := y) rfl
        M.cabUnit_closed M.cabUnit_deg)
  (slide_leg a 0 _).trans ((slide_leg _ 1 _).trans ((empty _).trans
    (congrArg M.scal (mul_assoc _ _ _))))

/-- Local placements required from the cut comparison at length zero. The page
mark takes a component of the product-chart framed push-offs with the relative
circle displacement on the attached bank. Its two evaluation laws identify the
actual unnormalized cylinder actions. These are geometric construction inputs
(X 6498–6523, 8096–8120), independent of the sector-splitting fields. -/
structure PolygonPlacement (s : Sheets M) where
  /-- Ordinary slot inverses in the final seam and on the matched chart. -/
  inverse : EndAt M
  den_inverse : mulAt (M := M) s.den inverse = M.Rf.cohomologyCategory.id M.ptf
  inverse_den : mulAt (M := M) inverse s.den = M.Rf.cohomologyCategory.id M.ptf
  scalarUnit : IsUnit (List.ofFn fun e : Fin 11 => M.t (slotPolygon e)).prod
  /-- Signed boundary-trace reading of each of the six handle faces. -/
  handles : ∀ (i : Fin 6) a, rightAct (M := M) (M.scal a) (s.block i.castSucc) =
    M.scal (a * blockCoeff M i.castSucc)
  /-- Placement of the opposite end compositions on the actual cable vacuum. -/
  cable : ∀ a, rightAct (M := M) (M.scal a) (s.block 6) = insertCable a (cablePair M)
  /-- Ordinary, order-zero squared slot traces, using the same orientation on both sides. -/
  slots : ∀ e a, rightAct (M := M) (M.scal a) (s.slot e) = M.scal (a * M.t (slotPolygon e))

/-- Add the page readings for the same sheet coefficients and localization
(X 8096–8127). -/
structure Placement (s : Sheets M) extends PolygonPlacement s where
  /-- Mark framed placements relative to the empty outgoing boundary, after gluing to O. -/
  page : (Fin 11 → ℤ × ℤ) → ZerothHomotopy (Circle × Displacement K.cutY) → (M.Kf.obj M.ptf).H
  num_page : leftAct (M := M) s.num (vacuum M) =
    page (banks cores) (.mk (1, liftReading K.cutY cores))
  den_page : leftAct (M := M) s.den (vacuum M) =
    page (banks negCollars) (.mk (-1, liftReading K.cutY negCollars))

private theorem read_stack {ι : Type} (b : ι → EndAt M) (r : ι → M.Af)
    (read : ∀ i a, rightAct (M := M) (M.scal a) (b i) = M.scal (a * r i))
    (w : List ι) (a : M.Af) :
    rightAct (M := M) (M.scal a) (stack M (w.map b)) = M.scal (a * (w.map r).prod) :=
  match w with
  | [] => (M.Nf.cohomology.actR_id _ (M.scal a)).trans (congrArg M.scal (mul_one a).symm)
  | i :: is =>
    (M.Nf.cohomology.actR_actR _ _ _ (stack M (is.map b)) (b i) (M.scal a)).symm.trans
      ((congrArg (fun x => rightAct (M := M) x (stack M (is.map b))) (read i a)).trans
        ((read_stack b r read is (a * r i)).trans (congrArg M.scal (mul_assoc _ _ _))))

private theorem read_all {n : ℕ} (b : Fin n → EndAt M) (r : Fin n → M.Af)
    (read : ∀ i a, rightAct (M := M) (M.scal a) (b i) = M.scal (a * r i)) (a : M.Af) :
    rightAct (M := M) (M.scal a) (stack M (List.ofFn b)) = M.scal (a * (List.ofFn r).prod) := by
  simpa using read_stack b r read (List.ofFn id) a

namespace Placement

variable {s : Sheets M} (P : Placement s)

/-- Normalize *once*, using the inverse of the same slot stack on both modules
(X 6370–6377, 8053–8058). -/
def volume : EndAt M := mulAt (M := M) P.inverse s.num

include P

private theorem handleCable (i : Fin 7) (a : M.Af) :
    rightAct (M := M) (M.scal a) (s.block i) = M.scal (a * blockCoeff M i) :=
  Fin.lastCases (motive := fun j => rightAct (M := M) (M.scal a) (s.block j) =
    M.scal (a * blockCoeff M j)) ((P.cable a).trans (cable_pair_scalar a))
      (fun j => P.handles j a) i

/-- Both right readings of the unnormalized stacks agree on every scalar,
including nonconstant functions of the jets (X 6498–6523). -/
theorem polygon_raw (a : M.Af) :
    rightAct (M := M) (M.scal a) s.num = rightAct (M := M) (M.scal a) s.den :=
  (read_all s.block _ P.handleCable a).trans ((congrArg (fun z => M.scal (a * z))
    (block_product M)).trans (read_all s.slot _ P.slots a).symm)

/-- One isotopy of framed charts and one homotopy relative to the free boundary
identify the two left readings on the actual marked vacuum (X 8106–8120). -/
theorem page_raw : leftAct (M := M) s.num (vacuum M) = leftAct (M := M) s.den (vacuum M) :=
  P.num_page.trans ((congrArg₂ P.page (funext fun e =>
    (boundary_and_level e).1.trans (boundary_and_level e).2.1.symm)
    (framed_level K.cutY)).trans P.den_page.symm)

/-- The same class of the same seam fixes both endpoints. The proof uses neither
C10's positive-sector field nor C11's vacuum boundary field (X 6522–6523, 8126–8127). -/
theorem fixes_both (a : M.Af) :
    rightAct (M := M) (M.scal a) P.volume = M.scal a ∧
      leftAct (M := M) P.volume (vacuum M) = vacuum M :=
  let u := P.scalarUnit.unit
  let a' := a * (↑u⁻¹ : M.Af)
  have hcoeff : a' * (List.ofFn fun e : Fin 11 => M.t (slotPolygon e)).prod = a :=
    (congrArg (a' * ·) P.scalarUnit.unit_spec.symm).trans
      ((mul_assoc a (↑u⁻¹ : M.Af) (u : M.Af)).trans (by simp))
  have recover : rightAct (M := M) (M.scal a') s.den = M.scal a :=
    (read_all s.slot _ P.slots a').trans (congrArg M.scal hcoeff)
  have remove : rightAct (M := M) (M.scal a) P.inverse = M.scal a' :=
    (congrArg (fun z => rightAct (M := M) z P.inverse) recover.symm).trans
      ((right_mul (M := M) (M.scal a') s.den P.inverse).symm.trans
        ((congrArg (rightAct (M := M) (M.scal a')) P.den_inverse).trans
          (M.Nf.cohomology.actR_id M.ptf (M.scal a'))))
  ⟨(right_mul (M := M) (M.scal a) P.inverse s.num).trans
      ((congrArg (fun z => rightAct (M := M) z s.num) remove).trans
        ((P.polygon_raw a').trans recover)),
    (left_mul (M := M) P.inverse s.num (vacuum M)).trans
      ((congrArg (leftAct (M := M) P.inverse) P.page_raw).trans
        ((left_mul (M := M) P.inverse s.den (vacuum M)).symm.trans
          ((congrArg (fun e => leftAct (M := M) e (vacuum M)) P.inverse_den).trans
            (M.Kf.cohomology.id_actL M.ptf (vacuum M)))))⟩

omit P [CharZero k] in
private theorem negative_fixed {V : Type} [AddCommGroup V] [Module k V]
    (f : Module.End k V) (x : V) (hx : f x = x) : DGCat.sheetProjector f false x = 0 := by
  simp [DGCat.sheetProjector, hx]

set_option maxRecDepth 4096 in
/-- Feed the computation into the existing C10/C11 sector projections. The
normalized class at the marked object must be the localized fraction built
from these sheets. The negative components of every scalar and of the page
vacuum vanish without either positive-sector premise (X 8126–8127). -/
theorem negative_projections (Q : DGCat.SectorSplitting M.Rf M.Nf M.Kf)
    (u : ∀ b, (M.Rf.Hom b b).H) (read : Q.ReadsVolume u) (mark : u M.ptf = P.volume)
    (a : M.Af) :
    ((Q.toRight false).app M.ptf).mapH (M.scal a) = 0 ∧
      ((Q.toLeft false).app M.ptf).mapH (vacuum M) = 0 :=
  have hh := P.fixes_both a
  have hr : (M.Nf.act M.ptf M.ptf).mapH₂ (M.scal a) P.volume = M.scal a :=
    ((M.Nf.act M.ptf M.ptf).cohomologyTensor_tmul (M.scal a) P.volume).symm.trans hh.1
  have hl : (M.Kf.act M.ptf M.ptf).mapH₂ P.volume (vacuum M) = vacuum M :=
    ((M.Kf.act M.ptf M.ptf).cohomologyTensor_tmul P.volume (vacuum M)).symm.trans hh.2
  ⟨(Q.right_projector_eq_zero_iff u read two_ne_zero false M.ptf _).mp
     (negative_fixed _ _ ((congrArg (fun b => (M.Nf.act M.ptf M.ptf).mapH₂ (M.scal a) b)
       mark).trans hr)),
   (Q.left_projector_eq_zero_iff u read two_ne_zero false M.ptf _).mp
     (negative_fixed _ _ ((congrArg (fun b => (M.Kf.act M.ptf M.ptf).mapH₂ b (vacuum M))
       mark).trans hl))⟩

end Placement

end ExoticS4.SeamVolume
