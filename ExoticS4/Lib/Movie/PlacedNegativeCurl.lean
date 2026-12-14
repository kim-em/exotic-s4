/- The depth reflection of the placed Reidemeister I band (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.PlacedPositiveCurl
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse
import TauCeti.Topology.Circle.Lift
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FreeLoop.Basic

/-! # The negative Reidemeister I band with stationary exterior -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings.NegativeCurl

open Set
open scoped ContDiff Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Reflect depth in the active band while preserving height and the
planar projection (F l.1272–1279). -/
def reflect (z : SlabSpace E3) : SlabSpace E3 :=
  (z.1, WithLp.toLp 2 ![z.2 0, z.2 1, -z.2 2])

/-- Depth reflection is an involution in the fixed pole coordinates
(F l.1272–1279). -/
@[simp] theorem reflect_reflect (z : SlabSpace E3) : reflect (reflect z) = z :=
  Prod.ext rfl (PiLp.ext fun i => by fin_cases i <;> simp [reflect])

/-- Reflect the graph of the original band, with the same oriented
parameter circle (F l.1272–1279). -/
def graph (b : ℝ) (z : ℝ × (ℝ × ℝ)) : SlabSpace E3 :=
  reflect (PositiveCurl.graph b z)

/-- Pull back the ordered normal equation by depth reflection. Reversing
the first normal coordinate compensates for the reversal of ambient
orientation (F l.1274–1279). -/
def core (b : ℝ) : SurfaceData (SlabSpace E3) :=
  ⟨reflect ⁻¹' (PositiveCurl.core b).carrier,
    fun z => WithLp.toLp 2 ![-(PositiveCurl.normal b (reflect z)).1,
      (PositiveCurl.normal b (reflect z)).2]⟩

/-- The reflected band remains in the same half-plane as the positive
band, separated from the spectator and its cuts (F l.1272–1275). -/
theorem core_separated (b : ℝ) (z : SlabSpace E3) (hz : z ∈ (core b).carrier) :
    b + 1 < z.2 0 :=
  PositiveCurl.core_separated b (reflect z) hz

/-- The negative crossing has the same two projected tangent vectors
as the positive crossing, with their overpass and underpass exchanged
(F l.1272–1282). -/
theorem upper_crossing_sign :
    ExceptionalQuadruple.planarDet (deriv (PositiveCurl.leftPlane (1 / 128)) (-1 / 4))
      (deriv (PositiveCurl.leftPlane (1 / 128)) (1 / 4)) < 0 := by
  simpa only [ExceptionalQuadruple.planarDet, neg_sub, mul_comm] using
    neg_lt_zero.mpr PositiveCurl.upper_crossing_sign

/-- The reflected carrier is the same graph parametrization followed by
depth reflection, including the two fixed depth collars (F l.1272–1279). -/
theorem core_carrier (b : ℝ) :
    (core b).carrier =
      graph b '' {z | |z.1| < 1 ∧ z.2.1 ^ 2 + z.2.2 ^ 2 = 4} := by
  ext z
  change reflect z ∈ (PositiveCurl.core b).carrier ↔ _
  rw [PositiveCurl.core_carrier]
  constructor
  · rintro ⟨w, hw, he⟩
    exact ⟨w, hw, by simpa only [graph, reflect_reflect] using congrArg reflect he⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, hw, (reflect_reflect _).symm⟩

private theorem contDiff_reflect : ContDiff ℝ ∞ reflect :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have h : ContDiff ℝ ∞ (fun z : SlabSpace E3 => ![z.2 0, z.2 1, -z.2 2]) :=
    contDiff_pi.mpr (fun i => by
      fin_cases i
      · exact (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
      · exact (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd
      · exact ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).neg)
  contDiff_fst.prodMk (e.symm.contDiff.comp h)

/-- The reflected graph is embedded by the same height and circle
coordinates, with the sign of the depth coordinate restored
(F l.1272–1279). -/
theorem graph_isSmoothEmbedding (b : ℝ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, SlabSpace E3) ∞ (graph b) :=
  have hl : ContDiff ℝ ∞ (fun z : SlabSpace E3 =>
      (z.1, EuclideanSpace.proj 1 z.2, -EuclideanSpace.proj 2 z.2)) :=
    contDiff_fst.prodMk (((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).prodMk
      ((EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).neg)
  have hg : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, SlabSpace E3) ∞ (graph b) :=
    contDiff_reflect.contMDiff.comp (PositiveCurl.graph_isSmoothEmbedding b).contMDiff
  hg.isSmoothEmbedding_of_leftInverse (by simp) (hl.of_le (by simp)).contMDiff
      (fun z => by simp [graph, reflect, PositiveCurl.graph])

/-- A double point of the reflected movie is absent at the lower cut
and at the upper cut has distinct physical depths `±1/4`
(F l.596–601, 1272–1282). -/
theorem double_point_depths {b t v w u d : ℝ} (ht : t ∈ Icc (-1 / 16) (1 / 128))
    (hc : v ^ 2 + u ^ 2 = 4) (hne : (v, u) ≠ (w, d))
    (he : plane (graph b (t, v, u)).2 = plane (graph b (t, w, d)).2)
    (hd : w ^ 2 + d ^ 2 = 4) :
    0 < t ∧ w = v ∧ (graph b (t, w, d)).2 2 = -(graph b (t, v, u)).2 2 ∧
      v < -1 ∧ (t = 1 / 128 →
        (graph b (t, v, u)).2 2 = 1 / 4 ∨ (graph b (t, v, u)).2 2 = -1 / 4) := by
  have hy : v = w := congrArg (fun q : ℝ × ℝ => q.2) he
  have he' : PositiveCurl.plane t v u = PositiveCurl.plane t w d :=
    Prod.ext (add_left_cancel (congrArg Prod.fst he)) hy
  obtain ⟨ht', hv, hdepth, hbranch, hend⟩ := PositiveCurl.double_point_depths ht hc hne he' hd
  refine ⟨ht', hv, congrArg Neg.neg hdepth, hbranch, fun h => ?_⟩
  rcases hend h with h | h <;> norm_num [graph, reflect, PositiveCurl.graph, h]

/-- The two points at the upper crossing project to one point with the
new overpass on the original lower sheet (F l.1272–1282). -/
theorem upper_crossing (b : ℝ) :
    let v := -Real.sqrt (4 - (1 / 4 : ℝ) ^ 2)
    v < -1 ∧ v ^ 2 + (1 / 4 : ℝ) ^ 2 = 4 ∧
      plane (graph b (1 / 128, v, 1 / 4)).2 = plane (graph b (1 / 128, v, -1 / 4)).2 ∧
      (graph b (1 / 128, v, -1 / 4)).2 2 = 1 / 4 ∧
      (graph b (1 / 128, v, 1 / 4)).2 2 = -1 / 4 := by
  obtain ⟨hv, hc, he⟩ := PositiveCurl.upper_crossing
  exact ⟨hv, hc, Prod.ext (congrArg (b + 100 + ·) (congrArg Prod.fst he)) rfl,
    by change -(-1 / 4 : ℝ) = _; norm_num, (neg_div (4 : ℝ) 1).symm⟩

variable (L : FramedLink) (p : LinkPole L)

/-- The reflected curl is attached to the original stationary spectator,
with its original normal equation (F l.1272–1279). -/
def continuation (b : ℝ) : SurfaceData (SlabSpace E3) :=
  (SplitBirth.exterior L p b).attach (core b)

/-- The projected band has precisely the stationary exterior and the
reflected active component (F l.1272–1279). -/
theorem continuation_mem_iff (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b)
    (t : ℝ) (z : E3) :
    (t, z) ∈ (continuation L p b).carrier ↔
      z ∈ (SplitBirth.profile L p).carrier ∨ (t, z) ∈ (core b).carrier :=
  SplitBirth.attach_mem_iff L p b hb (core b) (core_separated b) t z

/-- Depth reflection acts only on the curl. The complete defining map
on the stationary link and its vertex squares is retained (F l.1272–1279). -/
theorem continuation_exterior (b : ℝ) (z : SlabSpace E3) (hz : z.2 0 < b + 1) :
    (continuation L p b).f z = normalEquation L p z.2 :=
  (TraceExterior.attach_agrees_exterior (SplitBirth.exterior L p b) (core b) (fun w hw =>
    (lt_asymm (show b + 1 < w.2 0 from hw.1) (show w.2 0 < b + 1 from hw.2)).elim) z hz).2

/-- In the active half-plane the attached ordered normal equation is the
reflected equation on the entire neighbourhood (F l.1272–1279). -/
theorem continuation_core (b : ℝ) (z : SlabSpace E3) (hz : b + 1 < z.2 0) :
    (continuation L p b).f z = (core b).f z :=
  (SplitBirth.attach_agrees_core L p b (core b) z hz).2

/-- The covector phase on the reflected band is complex conjugate to the
original one, with the same oriented circle parameter (F l.1276–1282). -/
def verticalCoordinate (t : ℝ) : C(Circle, ℂ) :=
  (⟨Complex.conjCLE, Complex.conjCLE.continuous⟩ : C(ℂ, ℂ)).comp
    (PositiveCurl.verticalCoordinate t)

/-- Differentiating the two transported normal coordinates on the actual
vertical vector gives the conjugate. Depth reversal changes the derivative
sign and the first normal coordinate changes sign again (F l.1276–1282). -/
theorem verticalCoordinate_derivative (b t : ℝ) (z : Circle) :
    let w := PositiveCurl.circleCoordinates z
    HasDerivAt
      (fun d : ℝ =>
        let n := (core b).f (t,
          WithLp.toLp 2 ![b + 100 + PositiveCurl.horizontal t w.1 w.2, w.1, d])
        (⟨n 0, n 1⟩ : ℂ))
      (verticalCoordinate t z) (-w.2) := by
  let w := PositiveCurl.circleCoordinates z
  let e : ℂ →L[ℝ] ℂ := -Complex.conjCLE.toContinuousLinearMap
  have h := (PositiveCurl.verticalCoordinate_derivative b t z).scomp_of_eq
    (h := fun d : ℝ => -d) (y := w.2) (-w.2)
    (show HasDerivAt (fun d : ℝ => -d) (-1) (-w.2) from (hasDerivAt_id _).neg)
      (neg_neg w.2).symm
  have h' := e.hasFDerivAt.comp_hasDerivAt (-w.2) h
  simp only [neg_smul, one_smul, map_neg] at h'
  rw [show -(e (PositiveCurl.verticalCoordinate t z)) = verticalCoordinate t z by
    simp [e, verticalCoordinate]] at h'
  have he (x y : ℝ) : -(starRingEnd ℂ) (⟨x, y⟩ : ℂ) = ⟨-x, y⟩ :=
    Complex.ext rfl (by simp)
  simpa [e, core, reflect, Function.comp_def, he] using h'

/-- At the regular cuts the vertical direction is transverse in the
reflected ordered normal framing (F l.1276–1282). -/
theorem verticalCoordinate_ne_zero (upper : Bool) (z : Circle) :
    verticalCoordinate (PositiveCurl.endpointHeight upper) z ≠ 0 :=
  fun h => PositiveCurl.verticalCoordinate_ne_zero upper z
    (Complex.conjCLE.injective (h.trans (map_zero Complex.conjCLE).symm))

/-- The reflected normal phase has degree zero at the straight cut and
minus one at the curled cut (F l.1276–1282). -/
theorem verticalPhase_degree (upper : Bool) :
    ((verticalCoordinate (PositiveCurl.endpointHeight upper)).normalizeToCircle
      (verticalCoordinate_ne_zero upper)).circleDegree = if upper then -1 else 0 := by
  let phase := (PositiveCurl.verticalCoordinate
    (PositiveCurl.endpointHeight upper)).normalizeToCircle
      (PositiveCurl.verticalCoordinate_ne_zero upper)
  have he : (verticalCoordinate (PositiveCurl.endpointHeight upper)).normalizeToCircle
      (verticalCoordinate_ne_zero upper) = (Homeomorph.inv Circle).toContinuousMap.comp phase := by
    ext z
    change _ = (↑((phase z)⁻¹) : ℂ)
    rw [Circle.coe_inv_eq_conj]
    simp [phase, verticalCoordinate, ContinuousMap.coe_normalizeToCircle_apply, map_div₀]
  rw [he, ContinuousMap.circleDegree_comp, ContinuousMap.circleDegree_inv,
    show phase.circleDegree = _ from PositiveCurl.verticalPhase_degree upper]
  cases upper <;> decide

section Film

open CategoryTheory Gl2.Tangle

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R}

local notation "B₀" => MorseModel.closedBoundary

/-- The lower cut is the straight blue strand and the upper cut is the
negative crossing with its curl closure (F l.1272–1283). -/
def diagram (upper : Bool) : Diagram P k Unit :=
  if upper then ReidemeisterDiagram.negativeCurl else ReidemeisterDiagram.negativeStrand

/-- The two physical ports belong to the same oriented component, and the
negative self-crossing has normal correction plus one (F l.1276–1282). -/
def endpoint (upper : Bool) : FramedDiagram P k MM7Endpoints.boundary where
  diagram := diagram upper
  decoration :=
    { components := 1
      boundaryComponent := fun _ => 0
      boundary_shape := (MM7Endpoints.Presentation.initial.decorated (P := P) (k := k) 0)
        |>.decoration.boundary_shape
      overComponent := fun _ => 0
      underComponent := fun _ => 0
      correction := fun _ => if upper then 1 else 0 }

/-- The correction at each reference cut is computed from the actual
differential of the reflected normal equation (F l.1276–1282). -/
theorem endpoint_correction (upper : Bool) (i : Fin 1) :
    (endpoint (P := P) (k := k) upper).ledger.correction i =
      -((verticalCoordinate (PositiveCurl.endpointHeight upper)).normalizeToCircle
        (verticalCoordinate_ne_zero upper)).circleDegree := by
  rw [verticalPhase_degree]
  cases upper <;> rfl

/-- The signed self-writhe is zero at the lower cut and minus one at the
upper cut of the same oriented component (F l.1276–1282). -/
theorem endpoint_writhe (upper : Bool) (i : Fin 1) :
    (endpoint (P := P) (k := k) upper).ledger.writhe i = if upper then -1 else 0 := by
  cases upper <;> fin_cases i <;> rfl

/-- The component and the two ports are retained by the reflected
insertion and its time reverse (F l.1276–1282). -/
def framing (reverse : Bool) :
    CurlTransport (endpoint (P := P) (k := k) reverse) (endpoint (!reverse)) .negative
      (if reverse then .remove else .create) where
  component := Equiv.refl (Fin 1)
  boundary := fun _ => rfl
  active := (0 : Fin 1)
  writhe i := by
    cases reverse <;> fin_cases i <;> rfl
  correction i := by
    cases reverse <;> fin_cases i <;> rfl

/-- Use the same closing-arc context and the same physically placed
spectator as the positive curl. The depth reflection exchanges the
depth ports and preserves their pairing (F l.1272–1279). -/
def Exterior.continued {C C' : Type} {B : DiagramBoundary C} {B' : DiagramBoundary C'}
    {H : FramedContext P k B B'} : PositiveCurl.Exterior H → SurfaceData (SlabSpace E3)
  | .split (L := L) (p := p) _ _ b _ => continuation L p b

/-- The local event records the reflected geometry in both time
directions (F l.1272–1283). -/
inductive Cell : {C : Type} → (B : DiagramBoundary C) → AdditionalKind Empty →
    FramedDiagram P k B → FramedDiagram P k B → Type
  | insert : Cell MM7Endpoints.boundary (.reidemeisterOne .negative .create)
      (endpoint false) (endpoint true)
  | remove : Cell MM7Endpoints.boundary (.reidemeisterOne .negative .remove)
      (endpoint true) (endpoint false)

/-- The reflected local event uses the original placement data of the
spectator and closing arc (F l.1272–1283). -/
def templates : LocalTemplates P k Empty where
  additional := Cell
  morse _ _ _ _ := Empty
  exterior := PositiveCurl.Exterior

/-- Insert the reflected negative curl with its compensated framing
(F l.1272–1283). -/
def insertion : AdditionalTemplate (templates (P := P) (k := k)) MM7Endpoints.boundary
    (.reidemeisterOne .negative .create) (endpoint false) (endpoint true) :=
  ⟨framing false, .insert⟩

/-- Remove the same curl with the reverse framing transport
(F l.1272–1283). -/
def removal : AdditionalTemplate (templates (P := P) (k := k)) MM7Endpoints.boundary
    (.reidemeisterOne .negative .remove) (endpoint true) (endpoint false) :=
  ⟨framing true, .remove⟩

/-- Insert the negative curl in the actual return arc and stationary
spectator (F l.1272–1283). -/
def film (D : FramedDiagram P k B₀) (ext : PositiveCurl.Exterior (PositiveCurl.framedContext D)) :
    FramedMovie templates ((PositiveCurl.framedContext D).plug (endpoint false))
      ((PositiveCurl.framedContext D).plug (endpoint true)) :=
  .inContext (PositiveCurl.framedContext D) ext
    (.additional (.reidemeisterOne .negative .create) insertion)

/-- Traverse the same attached band from the curled cut to the straight
cut (F l.1272–1283). -/
def reverseFilm (D : FramedDiagram P k B₀)
    (ext : PositiveCurl.Exterior (PositiveCurl.framedContext D)) :
    FramedMovie templates ((PositiveCurl.framedContext D).plug (endpoint true))
      ((PositiveCurl.framedContext D).plug (endpoint false)) :=
  .inContext (PositiveCurl.framedContext D) ext
    (.additional (.reidemeisterOne .negative .remove) removal)

/-- Reflection transposes the positive removal foam to obtain insertion,
and the positive cup to obtain removal (F l.1272–1283). -/
def evaluator : (templates (P := P) (k := k)).SignedEvaluator :=
  fun g => match g.model with
  | .insert => FoamCat.negativeCurlInclusion
  | .remove => FoamCat.negativeCurlProjection

/-- The reflected dotted cup is zero on equal pigments and is the circle
pigment weight on opposite pigments (F l.1272–1283). -/
theorem insertion_entry (s : Bool) :
    let f := ((evaluator (insertion (P := P) (k := k))).f () false).val
    f (fun _ => s) (MovieTool.MM7Recut.curlState s s) = 0 ∧
      f (fun _ => s) (MovieTool.MM7Recut.curlState s (!s)) = (P.r (!s) : R) :=
  ⟨MovieTool.MM7Recut.negativeInsertion_equal_zero s,
    MovieTool.MM7Recut.negativeInsertion_opposite s⟩

/-- The reflected undotted cap has inverse pigment weight on either
circle pigment (F l.1272–1283). -/
theorem removal_entry (s t : Bool) :
    ((evaluator (removal (P := P) (k := k))).f false ()).val
      (MovieTool.MM7Recut.curlState s t) (fun _ => s) = ((P.r t)⁻¹ : Rˣ) := by
  change (FoamCat.negativeCurlProjectionFoam (P := P) (k := k)).val
    (MovieTool.MM7Recut.curlState s t) (fun _ => s) = _
  rw [FoamCat.negativeCurlProjectionFoam_val]
  exact PositiveCurl.insertion_entry (P := P) (k := k) s t

/-- The common quantum offset is plus one. On the curl it is the
physical correction, and on the straight end it cancels the shift
already carried by the strand in the negative R1 equivalence
(F l.1276–1283). -/
def normalizedComplex (D : Diagram P k Empty) (upper : Bool) : Cx (FoamCat P k Empty) :=
  (FoamCat.shiftCx 1).obj ((PositiveCurl.context D).plug (diagram upper)).complex

/-- The evaluated insertion uses that offset on both ends of the actual
placed word (F l.1272–1283). -/
def normalizedMap (D : FramedDiagram P k B₀)
    (ext : PositiveCurl.Exterior (PositiveCurl.framedContext D)) :
    normalizedComplex D.diagram false ⟶ normalizedComplex D.diagram true :=
  (FoamCat.shiftCx 1).map
    ((film D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluator))

/-- The evaluated removal uses the same common offset (F l.1272–1283). -/
def normalizedReverseMap (D : FramedDiagram P k B₀)
    (ext : PositiveCurl.Exterior (PositiveCurl.framedContext D)) :
    normalizedComplex D.diagram true ⟶ normalizedComplex D.diagram false :=
  (FoamCat.shiftCx 1).map
    ((reverseFilm D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluator))

/-- The normalized maps are the two directions of the homotopy
equivalence in this stationary exterior (F l.1272–1283). -/
def normalizedEquiv (D : FramedDiagram P k B₀) :
    Cx.HEquiv (normalizedComplex D.diagram false) (normalizedComplex D.diagram true) :=
  ((PositiveCurl.context D.diagram).mapHEquiv
    (X := diagram false) (Y := diagram true)
    FoamCat.reidemeisterOneNeg.symm).map (FoamCat.shiftFunctor P k Empty 1)

/-- Both maps of the homotopy equivalence are the signed maps of the
placed word (F l.1272–1283). -/
theorem normalizedEquiv_maps (D : FramedDiagram P k B₀)
    (ext : PositiveCurl.Exterior (PositiveCurl.framedContext D)) :
    (normalizedEquiv D).hom = normalizedMap D ext ∧
    (normalizedEquiv D).inv = normalizedReverseMap D ext :=
  ⟨rfl, rfl⟩

/-- The chain-map square for the normalized negative curl with a recut
of the stationary spectator (F l.1272–1283). -/
def recutSquare {D E : Diagram P k Empty} {U V : Diagram P k Unit}
    (r : MovieTool.Recut D E) (f : U.complex ⟶ V.complex) : Prop :=
  let F := FoamCat.shiftCx (P := P) (k := k) (C := Empty) 1
  F.map ((PositiveCurl.context D).map f) ≫ F.map (PositiveCurl.recut r V).iso.hom =
    F.map (PositiveCurl.recut r U).iso.hom ≫ F.map ((PositiveCurl.context E).map f)

private theorem recut_normalized_map {D E : Diagram P k Empty} {U V : Diagram P k Unit}
    (r : MovieTool.Recut D E) (f : U.complex ⟶ V.complex) : recutSquare r f := by
  dsimp only [recutSquare]
  rw [← Functor.map_comp, ← Functor.map_comp, PositiveCurl.recut_map]

/-- The spectator recut commutes with both time directions of the signed
curl before passing to homology (F l.1272–1283). -/
theorem recut_normalized {D E : Diagram P k Empty} (r : MovieTool.Recut D E) :
    recutSquare (U := diagram false) (V := diagram true) r (evaluator insertion) ∧
    recutSquare (U := diagram true) (V := diagram false) r (evaluator removal) :=
  ⟨recut_normalized_map (U := diagram false) (V := diagram true) r (evaluator insertion),
    recut_normalized_map (U := diagram true) (V := diagram false) r (evaluator removal)⟩

end Film

end ExoticS4.Movie.SmoothSphericalCrossings.NegativeCurl

namespace ExoticS4.Movie.SphericalCobordism

open Set SmoothSphericalCrossings

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I" => Icc (PositiveCurl.endpointHeight false) (PositiveCurl.endpointHeight true)

variable {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
  (hK : ∀ v, IsVertexSquare L p v (K v))

local notation "b₀" => Classical.choose (SplitBirth.exists_exterior_bound L p hK)

/-- Cut the reflected band at the same regular heights in the same pole
coordinates as the positive band (F l.1272–1283). -/
def negativeCurlBandTrace : SurfaceData (SlabSpace E3) :=
  traceOn (NegativeCurl.continuation L p b₀) I

/-- The isolated band consists of the original stationary spectator and
the reflected graph over the parameter circle (F l.1272–1279). -/
theorem negativeCurlBandTrace_carrier :
    (negativeCurlBandTrace hK).carrier =
      (I ×ˢ (SplitBirth.profile L p).carrier) ∪
        NegativeCurl.graph b₀ '' {z | z.1 ∈ I ∧ z.2.1 ^ 2 + z.2.2 ^ 2 = 4} := by
  ext ⟨t, z⟩
  change ((t, z) ∈ (NegativeCurl.continuation L p b₀).carrier ∧ t ∈ I) ↔ _
  rw [NegativeCurl.continuation_mem_iff L p b₀
    (SplitBirth.exists_exterior_bound L p hK).choose_spec.1, NegativeCurl.core_carrier]
  constructor
  · rintro ⟨hs | ⟨u, hu, he⟩, ht⟩
    · exact Or.inl ⟨ht, hs⟩
    · exact Or.inr ⟨u, ⟨show u.1 ∈ I from congrArg Prod.fst he ▸ ht, hu.2⟩, he⟩
  · rintro (⟨ht, hs⟩ | ⟨u, hu, he⟩)
    · exact ⟨Or.inl hs, ht⟩
    · have he' : u.1 = t := congrArg Prod.fst he
      have ht : t ∈ I := he' ▸ hu.1
      have ht' : |u.1| < 1 := abs_lt.mpr ⟨by
        have h : -1 / 16 ≤ u.1 := hu.1.1
        linarith, by
        have h : u.1 ≤ 1 / 128 := hu.1.2
        linarith⟩
      exact ⟨Or.inr ⟨u, ⟨ht', hu.2⟩, he⟩, ht⟩

/-- The negative curl band retains the complete ordered normal equation
throughout the original vertex squares (F l.1272–1279). -/
theorem negativeCurlBandTrace_exterior (z : SlabSpace E3)
    (v : projectionVertices L p) (hz : plane z.2 ∈ K v) :
    (negativeCurlBandTrace hK).f z = normalEquation L p z.2 :=
  NegativeCurl.continuation_exterior L p b₀ z
    (((SplitBirth.exists_exterior_bound L p hK).choose_spec.2 v _ hz).trans (lt_add_one b₀))

/-- Reverse the negative R1 trace by the height reflection, carrying its
ordered defining map (F l.1272–1283). -/
def negativeCurlReverseBandTrace : SurfaceData (SlabSpace E3) :=
  let flip := fun z : SlabSpace E3 =>
    (PositiveCurl.endpointHeight false + PositiveCurl.endpointHeight true - z.1, z.2)
  ⟨flip ⁻¹' (negativeCurlBandTrace hK).carrier, (negativeCurlBandTrace hK).f ∘ flip⟩

/-- The two regular cuts exchange their carriers and complete normal
equations in the reverse trace (F l.1272–1283). -/
theorem negativeCurlReverseBandTrace_endpoint (upper : Bool) (z : E3) :
    let tr := negativeCurlBandTrace hK
    let rev := negativeCurlReverseBandTrace hK
    ((PositiveCurl.endpointHeight upper, z) ∈ rev.carrier ↔
      (PositiveCurl.endpointHeight (!upper), z) ∈ tr.carrier) ∧
    rev.f (PositiveCurl.endpointHeight upper, z) =
      tr.f (PositiveCurl.endpointHeight (!upper), z) := by
  have he :
      PositiveCurl.endpointHeight false + PositiveCurl.endpointHeight true -
        PositiveCurl.endpointHeight upper = PositiveCurl.endpointHeight (!upper) := by
    cases upper <;> simp
  simp only [negativeCurlReverseBandTrace, mem_preimage, Function.comp_apply, he, and_self]

end ExoticS4.Movie.SphericalCobordism
