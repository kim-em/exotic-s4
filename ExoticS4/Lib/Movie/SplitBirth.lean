/- A split birth in the coordinates of a projected spherical link (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.SmoothExteriorRecut
public import ExoticS4.Lib.Movie.SmoothDiagramFraming
public import ExoticS4.Lib.Movie.TraceAssembly
public import ExoticS4.Lib.Gl2.Tangle.Movie.SplitKunnethCoherence
import TauCeti.Geometry.Manifold.SmoothEmbedding.LeftInverse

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

/-- The projected link and its finite family of actual vertex squares fit in
one planar half-plane, leaving room for the disjoint birth (F l.1272–1275). -/
theorem exists_exterior_bound
    {K : projectionVertices L p → Set (ℝ × ℝ)}
    (hK : ∀ v, IsVertexSquare L p v (K v)) :
    ∃ b : ℝ, (∀ a : Parameter L, point L p a 0 < b) ∧ ∀ v z, z ∈ K v → z.1 < b := by
  have hc : IsCompact (range (projectedPoint L p) ∪ ⋃ v, K v) :=
    (isCompact_range (continuous_projectedPoint L p)).union
      (isCompact_iUnion fun v => (hK v).isCompact)
  obtain ⟨b, hb⟩ := (hc.image continuous_fst).bddAbove
  exact ⟨b + 1,
    fun a => (hb ⟨projectedPoint L p a, Or.inl (mem_range_self a), rfl⟩).trans_lt (lt_add_one b),
    fun v z hz => (hb ⟨z, Or.inr (mem_iUnion.mpr ⟨v, hz⟩), rfl⟩).trans_lt (lt_add_one b)⟩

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

/-- Parametrize a translated Morse graph by its two planar coordinates
(F l.1274–1279). -/
def translatedGraph (kind : MorseModel.Kind) (b : ℝ) (u : MorseModel.Domain) : SlabSpace E3 :=
  (MorseModel.height kind u, WithLp.toLp 2 ![b + 3 + u.1, u.2, 0])

/-- The planar coordinates give a smooth left inverse, including at the
critical point (F l.1274–1279). -/
theorem translatedGraph_isSmoothEmbedding (kind : MorseModel.Kind) (b : ℝ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, MorseModel.Domain) 𝓘(ℝ, SlabSpace E3) ∞
      (translatedGraph kind b) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have h₁ : ContDiff ℝ ∞ (fun u : MorseModel.Domain => ![b + 3 + u.1, u.2, 0]) := by
    refine contDiff_pi.mpr fun i => ?_
    fin_cases i
    · exact contDiff_const.add contDiff_fst
    · exact contDiff_snd
    · exact contDiff_const
  have h₂ : ContDiff ℝ ∞ (translatedGraph kind b) :=
    (MorseModel.smooth_height kind).prodMk (e.symm.contDiff.comp h₁)
  have h₃ : ContDiff ℝ ∞ (fun z : SlabSpace E3 => (coordinates b z).2.1) := by
    change ContDiff ℝ ∞ (fun z : SlabSpace E3 =>
      (EuclideanSpace.proj 0 z.2 - (b + 3), EuclideanSpace.proj 1 z.2))
    exact ((((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).sub
      contDiff_const).prodMk ((EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).contDiff.comp contDiff_snd))
  exact h₂.contMDiff.isSmoothEmbedding_of_leftInverse (by simp) (h₃.of_le (by simp)).contMDiff
    (fun u => by simp [translatedGraph, coordinates])

/-- The translated cup graph (F l.1274–1279). -/
def diskGraph (b : ℝ) : MorseModel.Domain → SlabSpace E3 := translatedGraph .birth b

/-- The continued cup, including its minimum, is smoothly embedded (F l.1274–1279). -/
theorem diskGraph_isSmoothEmbedding (b : ℝ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, MorseModel.Domain) 𝓘(ℝ, SlabSpace E3) ∞ (diskGraph b) :=
  translatedGraph_isSmoothEmbedding .birth b

/-- The core of the height band is exactly the graph over a closed unit disk
(F l.1274–1279). -/
theorem core_disk (b : ℝ) :
    (traceOn (core b) (Icc (-1) 1)).carrier =
      diskGraph b '' {u : MorseModel.Domain | MorseModel.height .birth u ≤ 1} := by
  ext z
  constructor
  · rintro ⟨hz, ht⟩
    obtain ⟨hh, hd⟩ := (MorseModel.normal_eq_zero_iff .birth _).mp hz.2
    let u := (coordinates b z).2.1
    change z.1 = MorseModel.height .birth u at hh
    change z.2 2 = 0 at hd
    have hu : MorseModel.height .birth u ≤ 1 := hh ▸ ht.2
    refine ⟨u, hu, Prod.ext hh.symm ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [diskGraph, translatedGraph, u, coordinates, hd]
  · rintro ⟨u, hu, rfl⟩
    change MorseModel.height .birth u ≤ 1 at hu
    have hc : coordinates b (diskGraph b u) = MorseModel.graph .birth u := by
      simp [coordinates, diskGraph, translatedGraph, MorseModel.graph]
    have hn : 0 ≤ MorseModel.height .birth u := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hlower : (-1 : ℝ) ≤ (diskGraph b u).1 := (by norm_num : (-1 : ℝ) ≤ 0).trans hn
    exact ⟨⟨hu.trans_lt (by norm_num), by rw [hc, MorseModel.normal_graph]⟩, hlower, hu⟩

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

/-- Pasting a core in the disjoint half-plane retains its whole defining
map on that side (F l.1272–1279). -/
theorem attach_agrees_core (b : ℝ) (S : SurfaceData (SlabSpace E3)) :
    AgreeOn ((exterior L p b).attach S) S (exterior L p b).innerDomain := by
  have h : AgreeOn S (exterior L p b).exterior
      ((exterior L p b).innerDomain ∩ (exterior L p b).outerDomain : Set (SlabSpace E3)) :=
    fun z hz => (lt_asymm (show b + 1 < z.2 0 from hz.1)
      (show z.2 0 < b + 1 from hz.2)).elim
  have hmap : S.map (exterior L p b).placement.toHomeomorph.toEquiv = S :=
    congrArg₂ SurfaceData.mk (show id '' S.carrier = S.carrier from image_id _) rfl
  rw [TraceExterior.attach, hmap]
  exact pasteSurface_agree_left h

/-- In the cup half-plane the full ordered normal equation is that of the
same elementary graph (F l.1272–1279). -/
theorem continuation_core (b : ℝ) :
    AgreeOn (continuation L p b) (core b) (exterior L p b).innerDomain :=
  attach_agrees_core L p b (core b)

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


/-- At each height the split placement is the union of the stationary
spatial link and the corresponding local slice (F l.1272–1279). -/
theorem attach_mem_iff (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b)
    (S : SurfaceData (SlabSpace E3)) (hS : ∀ z ∈ S.carrier, b + 1 < z.2 0)
    (t : ℝ) (z : E3) :
    (t, z) ∈ ((exterior L p b).attach S).carrier ↔
      z ∈ (profile L p).carrier ∨ (t, z) ∈ S.carrier := by
  have hmap : S.map (exterior L p b).placement.toHomeomorph.toEquiv = S :=
    congrArg₂ SurfaceData.mk (show id '' S.carrier = S.carrier from image_id _) rfl
  rw [TraceExterior.attach, hmap]
  change (((t, z) ∈ S.carrier ∧ b + 1 < z 0) ∨
    (t ∈ (univ : Set ℝ) ∧ z ∈ (profile L p).carrier) ∧ z 0 < b + 1) ↔ _
  exact ⟨fun h => h.elim (fun h' => Or.inr h'.1) (fun h' => Or.inl h'.1.2),
    fun h => h.elim
      (fun he => Or.inr ⟨⟨mem_univ _, he⟩, by
        obtain ⟨a, rfl⟩ := he
        exact (hb a).trans (lt_add_one b)⟩)
      (fun hc => Or.inl ⟨hc, hS _ hc⟩)⟩

/-- At each height the cup uses the stationary spatial link and the
corresponding cup slice (F l.1272–1279). -/
theorem continuation_mem_iff (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b)
    (t : ℝ) (z : E3) :
    (t, z) ∈ (continuation L p b).carrier ↔
      z ∈ (profile L p).carrier ∨ (t, z) ∈ (core b).carrier :=
  attach_mem_iff L p b hb (core b) (fun _ => core_separated b) t z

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

/-- The closed exterior lies in the other factor from the cup, with no
attaching ports (F l.1272–1279). -/
def context (D : Diagram P k Empty) : DiagramContext P k Empty Empty :=
  .close emptyEmbed (.reglue (Equiv.refl _) (.right D .hole))

/-- There are no ports between the two factors of the split birth. Crossings
and components keep their original factor labels (F l.1272–1279). -/
def framedContext (D : FramedDiagram P k B₀) : FramedContext P k B₀ B₀ where
  algebra := context D.diagram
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

/-- In this vocabulary the Morse matrices give every nonidentity local map
(F l.1272–1279). -/
def evaluator (P : Gl2.Pigments R) (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)] :
    (templates P k).SignedEvaluator :=
  fun model => model.model.elim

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

/-- The stored outgoing shift of the placed cup is a shift of the entire
closed complex, after adjoining the circle with blackboard correction zero
(F l.1276–1280). -/
def targetNormalization (D : Diagram P k Empty) :
    ((context D).plug (MorseModel.roundDiagram 0 (-1)).diagram).complex ≅
      (FoamCat.shiftCx (-1)).obj ((context D).plug (MorseModel.roundDiagram 0 0).diagram).complex :=
  Diagram.composeFlatOffsetIso (Equiv.refl _) emptyEmbed D
    (MovieTool.BentMorse.bareCircle 0) (-1)

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
private theorem reglue_empty_web (X : FoamCat P k (Empty ⊕ Empty)) :
    X.web.reglue (Equiv.refl _) = X.web :=
  Web.ext (Equiv.ext fun a => X.web.reglue_next_of_notMem _ (p := a)
    (by rintro ⟨i, _⟩; exact i.elim Empty.elim Empty.elim)) rfl

private theorem reglue_empty (X : FoamCat P k (Empty ⊕ Empty)) :
    (FoamCat.reglue (Equiv.refl _)).obj X = X :=
  congrArg (fun W => (⟨X.E, W, X.shift⟩ : FoamCat P k (Empty ⊕ Empty))) (reglue_empty_web X)

/-- The split context computes the closed tensor product in the specified order
(F l.1272–1283). -/
theorem placed_complex (D E : FramedDiagram P k B₀) :
    ((framedContext D).plug E).diagram.complex =
      closedTensor.tensor D.diagram.complex E.diagram.complex := by
  let F := FoamCat.reindex (P := P) (k := k) emptyEmbed
  let G := FoamCat.reglue (P := P) (k := k) (Equiv.refl (Empty ⊕ Empty))
  let K := FoamCat.tensor.tensor D.diagram.complex E.diagram.complex
  have hG : (Cx.map G).obj K = K := by
    have h : G = 𝟭 _ := Functor.hext reglue_empty fun X Y _ =>
      (Subtype.heq_iff_coe_eq (fun M => show
        Gl2.Tangle.IsFoam P k (X.web.reglue (Equiv.refl _)) (Y.web.reglue (Equiv.refl _))
          (Y.shift - X.shift) M ↔
          Gl2.Tangle.IsFoam P k X.web Y.web (Y.shift - X.shift) M from by
        rw [reglue_empty_web X, reglue_empty_web Y])).2 rfl
    let mapComplex (J : {J : FoamCat P k (Empty ⊕ Empty) ⥤ FoamCat P k (Empty ⊕ Empty) //
        J.Additive}) :=
      letI := J.property
      (Cx.map J.val).obj K
    let J₁ : {J : FoamCat P k (Empty ⊕ Empty) ⥤ FoamCat P k (Empty ⊕ Empty) // J.Additive} :=
      ⟨G, inferInstance⟩
    let J₂ : {J : FoamCat P k (Empty ⊕ Empty) ⥤ FoamCat P k (Empty ⊕ Empty) // J.Additive} :=
      ⟨𝟭 _, inferInstance⟩
    have hJ : J₁ = J₂ := Subtype.ext h
    exact congrArg mapComplex hJ
  change (Cx.map F).obj ((Cx.map G).obj K) = _
  rw [hG]
  simp only [F, K, Cx.map, Pairing.tensor, Cx.mapMat_map_add]
  rfl

/-- The incoming diagram is the given exterior with a vacuum factor. Delete
that factor by the closed right unitor (F l.1272–1275). -/
def sourceNormalization (D : FramedDiagram P k B₀) :
    ((framedContext D).plug (MorseModel.emptyDiagram 0)).diagram.complex ≅ D.diagram.complex :=
  eqToIso (placed_complex D (MorseModel.emptyDiagram 0)) ≪≫
    closedTensorRightUnitor D.diagram.complex

/-- A recut of the stationary exterior leaves the cup factor and its
normal framing untouched (F l.1272–1283). -/
def recut {D E : Diagram P k Empty} (r : MovieTool.Recut D E) (cup : Diagram P k Empty) :
    MovieTool.Recut ((context D).plug cup) ((context E).plug cup) :=
  .inContext (.close emptyEmbed (.reglue (Equiv.refl _) (.left .hole cup))) r

/-- A map in the split factor commutes with recutting the exterior as chain
maps before specialization (F l.1272–1283). -/
theorem recut_map {D E U V : Diagram P k Empty} (r : MovieTool.Recut D E)
    (f : U.complex ⟶ V.complex) :
    (context D).map f ≫ (recut r V).iso.hom =
      (recut r U).iso.hom ≫ (context E).map f := by
  let F := Cx.map (FoamCat.reglue (P := P) (k := k) (Equiv.refl (Empty ⊕ Empty))) ⋙
    Cx.map (FoamCat.reindex emptyEmbed)
  change F.map (FoamCat.tensor.tensorMap (𝟙 D.complex) f) ≫
      F.map (FoamCat.tensor.tensorMap r.iso.hom (𝟙 _)) =
    F.map (FoamCat.tensor.tensorMap r.iso.hom (𝟙 _)) ≫
      F.map (FoamCat.tensor.tensorMap (𝟙 E.complex) f)
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (DiagramContext.disjoint_naturality r.iso.hom f).symm

/-- The cup and the exterior recut commute as chain maps before specialization
(F l.1272–1283). -/
theorem recut_naturality {D E : Diagram P k Empty} (r : MovieTool.Recut D E) :
    (context D).map (MorseModel.birth 0).map ≫
        (recut r (MorseModel.roundDiagram 0 (-1)).diagram).iso.hom =
      (recut r (MorseModel.emptyDiagram 0).diagram).iso.hom ≫
        (context E).map (MorseModel.birth 0).map :=
  recut_map r (MorseModel.birth 0).map

/-- The normalized map has the actual exterior as source and stores the
outgoing degree once, on the target (F l.1272–1283). -/
def normalizedMap (D : FramedDiagram P k B₀) (ext : BirthExterior (framedContext D)) :
    D.diagram.complex ⟶ (FoamCat.shiftCx (-1)).obj
      ((context D.diagram).plug (MorseModel.roundDiagram 0 0).diagram).complex :=
  (sourceNormalization D).inv ≫
    (film D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap (evaluator P k)) ≫
      (targetNormalization D.diagram).hom

/-- In reduced homology a split birth preserves homological degree and lowers
quantum degree by one (F l.1276–1280). -/
theorem normalizedMap_mem (D : FramedDiagram P k B₀) (ext : BirthExterior (framedContext D))
    {h q : ℤ} {x : D.diagram.linkComplex.H}
    (hx : x ∈ D.diagram.linkComplex.Hdeg h q) :
    FoamCat.Reduced.mapFromShift Diagram.vacuum (-1) (normalizedMap D ext) x ∈
      ((context D.diagram).plug (MorseModel.roundDiagram 0 0).diagram).linkComplex.Hdeg h
        (-1 + q) :=
  FoamCat.Reduced.mapFromShift_mem _ _ hx

set_option maxHeartbeats 800000 in
-- Compare the compositions by unfolding the dependent complexes in the split context.
/-- An exterior recut commutes with moving the shift of the flat split
factor to the whole complex (F l.1276–1283). -/
theorem recut_flatOffset {D E : Diagram P k Empty} (r : MovieTool.Recut D E)
    (X : FoamCat P k Empty) (q : ℤ) :
    (recut r (.flat (FoamCat.shiftObj X q))).iso.hom ≫
        (Diagram.composeFlatOffsetIso (Equiv.refl _) emptyEmbed E X q).hom =
      (Diagram.composeFlatOffsetIso (Equiv.refl _) emptyEmbed D X q).hom ≫
        (FoamCat.shiftCx q).map (recut r (.flat X)).iso.hom := by
  have hid (Y : FoamCat P k Empty) : Cx.singleMap (𝟙 Y) 0 = 𝟙 (Cx.single Y 0) :=
    Cx.hom_ext (Mat_.hom_ext _ _ fun ⟨⟩ ⟨⟩ => (Mat_.id_apply_self (Cx.single Y 0).X ()).symm)
  have h := Diagram.composeFlatOffsetIso_naturality (Equiv.refl _) emptyEmbed
    r.iso.hom (𝟙 X) q
  rw [show FoamCat.shiftMap q (𝟙 X) = 𝟙 (FoamCat.shiftObj X q) from
    (FoamCat.shiftFunctor P k Empty q).map_id X] at h
  let F := Cx.map (FoamCat.reglue (P := P) (k := k) (Equiv.refl (Empty ⊕ Empty))) ⋙
    Cx.map (FoamCat.reindex emptyEmbed)
  change F.map (FoamCat.tensor.tensorMap r.iso.hom
      (Cx.singleMap (𝟙 (FoamCat.shiftObj X q)) 0)) ≫
      (Diagram.composeFlatOffsetIso (Equiv.refl _) emptyEmbed E X q).hom =
    (Diagram.composeFlatOffsetIso (Equiv.refl _) emptyEmbed D X q).hom ≫
      (FoamCat.shiftCx q).map
        (F.map (FoamCat.tensor.tensorMap r.iso.hom (Cx.singleMap (𝟙 X) 0))) at h
  rw [hid, hid] at h
  exact h

/-- The outgoing cup normalization commutes with the exterior recut on the
circle endpoint (F l.1276–1283). -/
theorem recut_targetNormalization {D E : Diagram P k Empty} (r : MovieTool.Recut D E) :
    (recut r (MorseModel.roundDiagram 0 (-1)).diagram).iso.hom ≫ (targetNormalization E).hom =
      (targetNormalization D).hom ≫
        (FoamCat.shiftCx (-1)).map (recut r (MorseModel.roundDiagram 0 0).diagram).iso.hom :=
  recut_flatOffset r (MovieTool.BentMorse.bareCircle 0) (-1)

end Film

end ExoticS4.Movie.SmoothSphericalCrossings.SplitBirth
