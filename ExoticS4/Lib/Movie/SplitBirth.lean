/- A split birth in the coordinates of a projected spherical link (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.SmoothExteriorRecut
public import ExoticS4.Lib.Movie.SmoothDiagramFraming
public import ExoticS4.Lib.Movie.TraceAssembly
public import ExoticS4.Lib.Gl2.Tangle.Movie.SplitKunnethCoherence

/-! # A split birth with stationary framed exterior -/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SmoothSphericalCrossings.SplitBirth

open CategoryTheory Set Gl2.Tangle
open scoped ContDiff Manifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable (L : FramedLink) (p : LinkPole L)

/-- The spatial link in the pole coordinates of the global diagram, with its original
transported defining equation (F l.1272–1279). -/
def profile : SurfaceData E3 :=
  ⟨range (point L p), normalEquation L p⟩

/-- Bound the first planar coordinate of the entire already projected link
(F l.1272–1275). -/
theorem exists_exterior_bound : ∃ b : ℝ, ∀ a : Parameter L, point L p a 0 < b := by
  have hc : IsCompact (range fun a : Parameter L => point L p a 0) := by
    exact isCompact_range (continuous_fst.comp (continuous_projectedPoint L p))
  obtain ⟨b, hb⟩ := hc.bddAbove
  exact ⟨b + 1, fun a => (hb (mem_range_self a)).trans_lt (lt_add_one b)⟩

/-- In the same plane and at depth zero, use the standard local Morse graph with
centre at first coordinate (b+3) (F l.1274–1279). -/
def coordinates (b : ℝ) (z : SlabSpace E3) : MorseModel.Ambient :=
  (z.1, (z.2 0 - (b + 3), z.2 1), z.2 2)

/-- The standard cup continued past both cuts, in the coordinates of the exterior
(F l.1274–1279). -/
def core (b : ℝ) : SurfaceData (SlabSpace E3) :=
  ⟨{z | z.1 < 2 ∧ MorseModel.normal .birth (coordinates b z) = 0},
    MorseModel.normal .birth ∘ coordinates b⟩

/-- The entire continued cup lies in a planar half-plane disjoint from the exterior
(F l.1274–1275). -/
theorem core_separated (b : ℝ) {z : SlabSpace E3} (hz : z ∈ (core b).carrier) :
    b + 1 < z.2 0 := by
  change z.1 < 2 ∧ MorseModel.normal .birth (coordinates b z) = 0 at hz
  have he := (MorseModel.normal_eq_zero_iff .birth _).mp hz.2
  change z.1 = (z.2 0 - (b + 3)) ^ 2 + (z.2 1) ^ 2 ∧ z.2 2 = 0 at he
  by_contra! h
  have hsq : (2 : ℝ) ^ 2 ≤ (b + 3 - z.2 0) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith [sq_nonneg (z.2 1)]

/-- Put the cup and the unchanged exterior in the same projection. The two open
half-planes are disjoint and cover their respective sheets throughout the band
(F l.1272–1279). -/
def exterior (b : ℝ) : TraceExterior E3 where
  placement := Diffeomorph.refl _ _ _
  height_eq := fun _ => rfl
  innerDomain := ⟨{z | b + 1 < z.2 0},
    isOpen_lt continuous_const ((EuclideanSpace.proj 0).continuous.comp continuous_snd)⟩
  outerDomain := ⟨{z | z.2 0 < b + 1},
    isOpen_lt ((EuclideanSpace.proj 0).continuous.comp continuous_snd) continuous_const⟩
  exterior := productTrace (profile L p) univ

/-- Attach the actual stationary projected link to the translated cup
(F l.1272–1279). -/
def continuation (b : ℝ) : SurfaceData (SlabSpace E3) :=
  (exterior L p b).attach (core b)

/-- Alongside the cup the original exterior is stationary with its full
ordered normal germ, also at off-sheet points (F l.1272–1279). -/
theorem continuation_exterior (b : ℝ) :
    AgreeOn (continuation L p b) (productTrace (profile L p) univ)
      (exterior L p b).outerDomain :=
  TraceExterior.attach_agrees_exterior _ _ (fun z hz =>
    (lt_asymm (show b + 1 < z.2 0 from hz.1) (show z.2 0 < b + 1 from hz.2)).elim)

/-- In the cup half-plane the full ordered normal equation is that of the
same elementary graph (F l.1272–1279). -/
theorem continuation_core (b : ℝ) :
    AgreeOn (continuation L p b) (core b) (exterior L p b).innerDomain := by
  have h : AgreeOn (core b) (exterior L p b).exterior
      ((exterior L p b).innerDomain ∩ (exterior L p b).outerDomain : Set (SlabSpace E3)) :=
    fun z hz => (lt_asymm (show b + 1 < z.2 0 from hz.1)
      (show z.2 0 < b + 1 from hz.2)).elim
  have hmap : (core b).map (exterior L p b).placement.toHomeomorph.toEquiv = core b :=
    congrArg₂ SurfaceData.mk (show id '' (core b).carrier = (core b).carrier from image_id _) rfl
  rw [continuation, TraceExterior.attach, hmap]
  exact pasteSurface_agree_left h

/-- The standard cup has no incoming circle below the critical height
(F l.1274–1279). -/
theorem core_lower (b : ℝ) (z : E3) :
    (-1, z) ∉ (core b).carrier := by
  intro h
  have hheight := ((MorseModel.normal_eq_zero_iff .birth _).mp h.2).1
  change (-1 : ℝ) = (z 0 - (b + 3)) ^ 2 + (z 1) ^ 2 at hheight
  nlinarith [sq_nonneg (z 0 - (b + 3)), sq_nonneg (z 1)]

/-- The upper slice of the physical cup is the unit circle in the projection
plane, at depth zero (F l.1274–1279). -/
theorem core_upper (b : ℝ) (z : E3) :
    (1, z) ∈ (core b).carrier ↔ (z 0 - (b + 3)) ^ 2 + (z 1) ^ 2 = 1 ∧ z 2 = 0 := by
  change ((1 : ℝ) < 2 ∧ MorseModel.normal .birth (coordinates b (1, z)) = 0) ↔ _
  rw [MorseModel.normal_eq_zero_iff]
  change ((1 : ℝ) < 2 ∧ (1 = (z 0 - (b + 3)) ^ 2 + (z 1) ^ 2 ∧ z 2 = 0)) ↔ _
  simp [eq_comm]

/-- Along a vertical normal offset to the newborn circle the full ordered defining
coordinates are `(0, t)`. The vertical reference vector therefore has constant
nonzero phase on the entire circle, giving framing correction zero (F l.1276–1279). -/
theorem core_upper_vertical (b : ℝ) (z : E3) (hz : (1, z) ∈ (core b).carrier) (t : ℝ) :
    (core b).f (1, z + EuclideanSpace.single 2 t) = WithLp.toLp 2 ![0, t] := by
  obtain ⟨hr, hd⟩ := (core_upper b z).mp hz
  simp [core, coordinates, MorseModel.normal, MorseModel.height, EuclideanSpace.single, hr, hd]


/-- At each height the placed carrier is exactly the union of the stationary
spatial link and the corresponding cup slice (F l.1272–1279). -/
theorem continuation_mem_iff (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b)
    (t : ℝ) (z : E3) :
    (t, z) ∈ (continuation L p b).carrier ↔
      z ∈ (profile L p).carrier ∨ (t, z) ∈ (core b).carrier := by
  have hmap : (core b).map (exterior L p b).placement.toHomeomorph.toEquiv = core b :=
    congrArg₂ SurfaceData.mk (show id '' (core b).carrier = (core b).carrier from image_id _) rfl
  rw [continuation, TraceExterior.attach, hmap]
  change (((t, z) ∈ (core b).carrier ∧ b + 1 < z 0) ∨
    (t ∈ (univ : Set ℝ) ∧ z ∈ (profile L p).carrier) ∧ z 0 < b + 1) ↔ _
  exact ⟨fun h => h.elim (fun h' => Or.inr h'.1) (fun h' => Or.inl h'.1.2),
    fun h => h.elim
      (fun he => Or.inr ⟨⟨mem_univ _, he⟩, by
        obtain ⟨a, rfl⟩ := he
        exact (hb a).trans (lt_add_one b)⟩)
      (fun hc => Or.inl ⟨hc, core_separated b hc⟩)⟩

/-- The first and last slices used by the empty and round endpoints of the
framed Morse word (F l.1272–1279). -/
theorem continuation_endpoints (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b) (z : E3) :
    ((-1, z) ∈ (continuation L p b).carrier ↔ z ∈ (profile L p).carrier) ∧
      ((1, z) ∈ (continuation L p b).carrier ↔
        z ∈ (profile L p).carrier ∨
          (z 0 - (b + 3)) ^ 2 + (z 1) ^ 2 = 1 ∧ z 2 = 0) := by
  simp only [continuation_mem_iff L p b hb, core_lower, or_false, core_upper, and_self]

section Film

variable {R k : Type} [CommRing R] {P : Gl2.Pigments R}

local notation "B₀" => MorseModel.closedBoundary

/-- There are no ports between the two factors of the split birth. Crossings
and components keep their original factor labels (F l.1272–1279). -/
def framedContext (D : FramedDiagram P k B₀) : FramedContext P k B₀ B₀ where
  algebra := .close emptyEmbed (.right D.diagram .hole)
  decorate E :=
    { components := D.decoration.components + E.decoration.components
      boundaryComponent := Sum.elim Empty.elim Empty.elim
      boundary_shape := fun _ => Or.inl (fun x => nomatch x)
      overComponent := Fin.addCases
        (fun j => Fin.castAdd E.decoration.components (D.decoration.overComponent j))
        (fun j => Fin.natAdd D.decoration.components (E.decoration.overComponent j))
      underComponent := Fin.addCases
        (fun j => Fin.castAdd E.decoration.components (D.decoration.underComponent j))
        (fun j => Fin.natAdd D.decoration.components (E.decoration.underComponent j))
      correction := Fin.addCases D.decoration.correction E.decoration.correction }

/-- A split exterior is the actual stationary spatial projection with its
transported framing and a planar half-plane available for the cup
(F l.1272–1279). -/
inductive BirthExterior : {C C' : Type} → {B : DiagramBoundary C} →
    {B' : DiagramBoundary C'} → FramedContext P k B B' → Type
  | split {L : FramedLink} {p : LinkPole L} {K : projectionVertices L p → Set (ℝ × ℝ)}
      (hK : ∀ v, IsVertexSquare L p v (K v))
      (hdisj : Pairwise (fun v w => Disjoint (K v) (K w)))
      (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b) :
      BirthExterior (framedContext (globalFramedDiagram hK hdisj P k))

/-- Local templates for Morse cores with a split exterior (F l.1272–1279). -/
def templates (P : Gl2.Pigments R) (k : Type) : LocalTemplates P k Empty where
  additional _ _ _ _ := Empty
  morse _ _ _ := MorseModel.Core
  exterior := BirthExterior

/-- The continued surface of the cup inserted in the certified split exterior
(F l.1272–1279). -/
def BirthExterior.continuedCup {C C' : Type} {B : DiagramBoundary C}
    {B' : DiagramBoundary C'} {H : FramedContext P k B B'} :
    BirthExterior H → SurfaceData (SlabSpace E3)
  | .split (L := L) (p := p) _ _ b _ => continuation L p b

/-- The exact decorated word of the cup, with the stationary exterior inserted
by the ordinary planar context constructor (F l.1272–1279). -/
def film (D : FramedDiagram P k B₀) (ext : BirthExterior (framedContext D)) :
    FramedMovie (templates P k) ((framedContext D).plug (MorseModel.emptyDiagram 0))
      ((framedContext D).plug (MorseModel.roundDiagram 0 (-1))) :=
  .inContext (framedContext D) ext (.morse (MorseModel.birth 0) (MorseModel.Core.cup 0))

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- The frozen cup selects the undotted birth label with positive phase. In the
pigment basis its coefficient on each of the two labels is the inverse pigment
weight of that label (F l.1272–1279). -/
theorem birth_coefficient (s : Bool) :
    ((MorseModel.birth (P := P) (k := k) 0).map.f () ()).val
      (fun e => nomatch e) (fun _ => s) = (↑((P.r s)⁻¹) : R) := by
  simp only [MorseModel.birth, Morse.map, FoamCat.birthMap, Cx.singleMap, FoamCat.birth,
    FoamCat.homMk, Web.birthMat, Web.chi]
  split
  · exact one_mul _
  · rename_i h
    exact (h ⟨(fun e => nomatch e), funext fun e => nomatch e⟩).elim

/-- The raw movie map is insertion of the specified signed cup, independently
of how other types of clips are evaluated (F l.1272–1279). -/
theorem film_rawMap (D : FramedDiagram P k B₀) (ext : BirthExterior (framedContext D))
    (evaluate : (templates P k).SignedEvaluator) :
    (film D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluate) =
      (framedContext D).algebra.map (MorseModel.birth 0).map := rfl

end Film

end ExoticS4.Movie.SmoothSphericalCrossings.SplitBirth
