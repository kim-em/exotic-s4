import ExoticS4.Paper.NeutralSewing.AppendedHom
import ExoticS4.Lib.Gluing.SweepCyclicPlacement
import ExoticS4.Lib.Strict.RelativeBankSewing

/-!
# A bank-local sweep reading in the Hom of the uncut face

F l.254–266, 2467–2496, 2564–2574. Read the active disk in the negative
bank and retain a closed return on the positive bank. The two marked tangle
readings determine the old ends. The band between their lifted endpoint
profiles specifies the summand of the relative bar on which to sew.
-/

noncomputable section

namespace ExoticS4.MarkedExcision.HomReading

open DGCat Strict TensorProduct

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
    {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
    {F : FaceTheory k o cut T} {C : S.ProductCollar} {E : MarkedExcision F C}
    {a b : F.Link} (x : HomReading E a) (y : HomReading E b)
    (band : C.BandTangle (E.profile x.profile) (E.profile y.profile))

local notation "u" => E.bandObj _ _ band
local notation "N" => (RightModule.obj (x.right y) u)
local notation "L" => (LeftModule.obj (x.left y) u)

/-- Sew at the band of the marked profiles and identify the glued ends
with the original page objects (F l.254–266, 2590–2595). -/
def sweepPair : GComplex.Hom ((N).tensor L) (F.C.Hom (F.obj a) (F.obj b)) :=
  (x.compareHom y).comp (barPair (x.right y) (x.left y) u)


/-- Keep the specified spectator coupon on the positive bank at every
input bar length in the active disk (F l.2564–2574). -/
private def withSpectator (v : (L).cocycles) (hv : v.val ∈ (L).deg 0 0) :
    GComplex.Hom N ((N).tensor L) where
  f := (TensorProduct.mk k (N).V (L).V).flip v.val
  comm := LinearMap.ext fun m => (show (N).d m ⊗ₜ[k] v.val =
      ((N).tensor L).d (m ⊗ₜ[k] v.val) from by
    simp only [GComplex.tensor_d_tmul, show (L).d v.val = 0 from v.property, tmul_zero, add_zero])
  deg_le h q _ hm := GComplex.tmul_mem_tensorDeg _ _ hm hv (add_zero h) (add_zero q)

/-- A reading in the active bank gives a signed reading between the original
page objects. At equal ends its type is precisely the C4 coefficient input
(F l.2472–2496, 2524–2543). -/
def sewSweep (v : (L).cocycles) (hv : v.val ∈ (L).deg 0 0)
    (R : SignedSweepReading N) : SignedSweepReading (F.C.Hom (F.obj a) (F.obj b)) where
  cutCategory := R.cutCategory
  exterior := R.exterior
  place := (x.sweepPair y band).comp ((x.withSpectator y band v hv).comp R.place)
  cycle := R.cycle
  cycle_deg := R.cycle_deg

/-- The coefficient on the original page is the marked bar pairing of the
local coefficient and the spectator class (F l.2472–2484, 2524–2543). -/
theorem sewSweep_coeff (v : (L).cocycles) (hv : v.val ∈ (L).deg 0 0)
    (R : SignedSweepReading N) (n : ℤ) :
    (x.sewSweep y band v hv R).coeff n =
      (x.sweepPair y band).mapH₂ (R.coeff n) ((L).cls v.val v.property) := by
  exact ((x.sweepPair y band).mapH₂_cls (R.place.map_closed (R.cycle n).property) v.property).symm

/-- Moving a band morphism from the spectator to the active sweep
coefficient gives the same class in the *uncut* page (F l.254–266, 2564–2574).
The two bands can be distinct objects at the given profiles. -/
theorem sweepPair_balance (band' : C.BandTangle (E.profile x.profile) (E.profile y.profile))
    (m : ((x.right y).obj (E.bandObj _ _ band')).H)
    (f : ((E.bands.Cat x.profile y.profile).Hom u (E.bandObj _ _ band')).H) (v : (L).H) :
    (x.sweepPair y band').mapH₂ m (((x.left y).act _ _).mapH₂ f v) =
      (x.sweepPair y band).mapH₂ (((x.right y).act _ _).mapH₂ m f) v := by
  exact (GComplex.Hom.mapH_comp (x.compareHom y) (barPair (x.right y) (x.left y) _) _).trans
    ((congrArg (x.compareHom y).mapH (barPair_balance (x.right y) (x.left y) m f v)).trans
      (GComplex.Hom.mapH_comp (x.compareHom y) (barPair (x.right y) (x.left y) _) _).symm)

section IdentityBand

/-- Sew a sweep supported on the negative bank back to the specified link.
The positive bank supplies its cylinder at the actual lifted profile
(F l.254–266, 2467–2480, 2572–2574). -/
def negativeSweepPlace :
    GComplex.Hom ((E.negative.Cat x.profile).Hom x.obj.2.1 x.obj.2.1)
      (F.C.Hom (F.obj a) (F.obj a)) :=
  (x.compareHom x).comp
    (((E.bands.bankSewing E.negative E.positive x.profile).map
      (x.obj.2.1, x.obj.2.2) (x.obj.2.1, x.obj.2.2)).comp
      (inrIdHom _ _ x.obj.2.1 x.obj.2.1 x.obj.2.2))

/-- The signed reading for the C4 endomorphism coefficient when the disk
is supported on one bank (F l.2472–2496). -/
def negativeSweep (R : SignedSweepReading ((E.negative.Cat x.profile).Hom x.obj.2.1 x.obj.2.1)) :
    SignedSweepReading (F.C.Hom (F.obj a) (F.obj a)) where
  cutCategory := R.cutCategory
  exterior := R.exterior
  place := x.negativeSweepPlace.comp R.place
  cycle := R.cycle
  cycle_deg := R.cycle_deg

/-- At every Laurent order the uncut reading is obtained by sewing the
local cohomology class with the other bank's cylinder (F l.2472–2484). -/
theorem negativeSweep_coeff
    (R : SignedSweepReading ((E.negative.Cat x.profile).Hom x.obj.2.1 x.obj.2.1)) (n : ℤ) :
    (x.negativeSweep R).coeff n = x.negativeSweepPlace.mapH (R.coeff n) :=
  GComplex.Hom.mapH_comp x.negativeSweepPlace R.place _

/-- The leading C4 arrow of this bank-local reading depends only on its
local coefficient at the geometric width of the given colour and cut
(F l.2491–2496, 2971–2974). -/
theorem negativeSweep_leadingArrow (G : SweepFaceGeometry F) (page : SweepPerfectPage (F := F))
    (p : G.geometry.AdaptedPresentation) (t : Fin G.geometry.numCuts) (i : Fin G.geometry.numColors)
    (w : HomReading E (G.link p))
    (R R' : SignedSweepReading ((E.negative.Cat w.profile).Hom w.obj.2.1 w.obj.2.1))
    (h : R.coeff (-(p.width t i : ℤ)) = R'.coeff (-(p.width t i : ℤ))) :
    page.leadingArrow G p t i (w.negativeSweep R) =
      page.leadingArrow G p t i (w.negativeSweep R') := by
  exact congrArg (page.shiftedHom _ _ _ _) (Subtype.ext
    ((w.negativeSweep_coeff R _).trans ((congrArg w.negativeSweepPlace.mapH h).trans
      (w.negativeSweep_coeff R' _).symm)))

end IdentityBand
end ExoticS4.MarkedExcision.HomReading
