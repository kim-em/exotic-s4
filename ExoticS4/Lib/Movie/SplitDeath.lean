/- A split death in the original coordinates of a projected spherical link (F l.1272–1283). -/
module

public import ExoticS4.Lib.Movie.SplitBirth

/-! # A split death with stationary framed exterior -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Movie.SmoothSphericalCrossings.SplitDeath

open CategoryTheory Set Gl2.Tangle
open scoped Manifold ContDiff

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable (L : FramedLink) (p : LinkPole L)

/-- The standard cap graph, continued below and above the two regular cuts
(F l.1274–1279). -/
def core (b : ℝ) : SurfaceData (SlabSpace E3) :=
  ⟨{z | -2 < z.1 ∧ MorseModel.normal .death (SplitBirth.coordinates b z) = 0},
    MorseModel.normal .death ∘ SplitBirth.coordinates b⟩

/-- Height reversal identifies the two local carriers. The defining map of the cap
uses the ordered coordinates of the death model (F l.1274–1279). -/
theorem core_mem_iff_birth (b t : ℝ) (z : E3) :
    (t, z) ∈ (core b).carrier ↔ (-t, z) ∈ (SplitBirth.core b).carrier := by
  simp only [core, SplitBirth.core, mem_ofPred_eq, MorseModel.normal_eq_zero_iff,
    SplitBirth.coordinates, MorseModel.height]
  exact and_congr (by constructor <;> intro h <;> linarith)
    (and_congr neg_eq_iff_eq_neg.symm Iff.rfl)

/-- The cap is disjoint from the stationary exterior in the original pole
coordinates (F l.1274–1279). -/
theorem core_separated (b : ℝ) (z : SlabSpace E3) (hz : z ∈ (core b).carrier) :
    b + 1 < z.2 0 :=
  SplitBirth.core_separated b (z := (-z.1, z.2)) ((core_mem_iff_birth b z.1 z.2).mp hz)

/-- The cap has an incoming unit circle at depth zero, and no outgoing circle
(F l.1274–1279). -/
theorem core_endpoints (b : ℝ) (z : E3) :
    ((-1, z) ∈ (core b).carrier ↔ (z 0 - (b + 3)) ^ 2 + (z 1) ^ 2 = 1 ∧ z 2 = 0) ∧
      (1, z) ∉ (core b).carrier := by
  rw [core_mem_iff_birth, core_mem_iff_birth, neg_neg]
  exact ⟨SplitBirth.core_upper b z, SplitBirth.core_lower b z⟩

/-- Along every vertical offset the ordered defining coordinates are `(0,t)`.
The dying circle has blackboard framing correction zero (F l.1276–1279). -/
theorem core_lower_vertical (b : ℝ) (z : E3) (hz : (-1, z) ∈ (core b).carrier) (t : ℝ) :
    (core b).f (-1, z + EuclideanSpace.single 2 t) = WithLp.toLp 2 ![0, t] := by
  obtain ⟨hr, hd⟩ := (core_endpoints b z).1.mp hz
  simp [core, SplitBirth.coordinates, MorseModel.normal, MorseModel.height,
    EuclideanSpace.single, hr, hd]

/-- The closed cap is the smooth translated height graph over the closed unit
disk (F l.1274–1279). -/
theorem core_disk (b : ℝ) :
    (traceOn (core b) (Icc (-1) 1)).carrier =
      SplitBirth.translatedGraph .death b '' {u | MorseModel.height .birth u ≤ 1} := by
  ext z
  let e := fun w : SlabSpace E3 => (-w.1, w.2)
  have he (w : SlabSpace E3) : e (e w) = w := Prod.ext (neg_neg _) rfl
  have hc : z ∈ (traceOn (core b) (Icc (-1) 1)).carrier ↔
      e z ∈ (traceOn (SplitBirth.core b) (Icc (-1) 1)).carrier := by
    change (_ ∧ z.1 ∈ Icc (-1) 1) ↔ (_ ∧ -z.1 ∈ Icc (-1) 1)
    refine and_congr (core_mem_iff_birth b z.1 z.2) ?_
    simp only [Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hg (u : MorseModel.Domain) :
      e (SplitBirth.translatedGraph .death b u) = SplitBirth.diskGraph b u :=
    Prod.ext (neg_neg _) rfl
  rw [hc, SplitBirth.core_disk]
  exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu,
    (he _).symm.trans ((congrArg e ((hg u).trans h)).trans (he z))⟩,
    fun ⟨u, hu, h⟩ => ⟨u, hu, (hg u).symm.trans (congrArg e h)⟩⟩

/-- Paste the cap and the physical exterior between the same two height cuts
(F l.1272–1279). -/
def continuation (b : ℝ) : SurfaceData (SlabSpace E3) :=
  (SplitBirth.exterior L p b).attach (core b)

/-- The full original normal equation is preserved throughout the stationary
exterior (F l.1272–1279). -/
theorem continuation_exterior (b : ℝ) :
    AgreeOn (continuation L p b) (productTrace (SplitBirth.profile L p) univ)
      (SplitBirth.exterior L p b).outerDomain :=
  TraceExterior.attach_agrees_exterior _ _ (fun z hz =>
    (lt_asymm (show b + 1 < z.2 0 from hz.1) (show z.2 0 < b + 1 from hz.2)).elim)

/-- The pasted trace has exactly the prescribed slices
(F l.1272–1279). -/
theorem continuation_mem_iff (b : ℝ) (hb : ∀ a : Parameter L, point L p a 0 < b)
    (t : ℝ) (z : E3) :
    (t, z) ∈ (continuation L p b).carrier ↔
      z ∈ (SplitBirth.profile L p).carrier ∨ (t, z) ∈ (core b).carrier :=
  SplitBirth.attach_mem_iff L p b hb (core b) (core_separated b) t z

section Film

variable {R k : Type} [CommRing R] {P : Gl2.Pigments R}

local notation "B₀" => MorseModel.closedBoundary
local notation "n₀" => ((0 : ℤ) + (-1))

/-- The cap occupies the same available half-plane of the physical exterior
as a split cup (F l.1272–1279). -/
def continuedCap {C C' : Type} {B : DiagramBoundary C} {B' : DiagramBoundary C'}
    {H : FramedContext P k B B'} :
    SplitBirth.BirthExterior H → SurfaceData (SlabSpace E3)
  | .split (L := L) (p := p) _ _ b _ => continuation L p b

/-- Store the degree on the empty outgoing leaf of the cap. Its incoming
circle is unshifted because the two shifts on that leaf sum to zero
(F l.1276–1280). -/
def film (D : FramedDiagram P k B₀)
    (ext : SplitBirth.BirthExterior (SplitBirth.framedContext D)) :
    FramedMovie (SplitBirth.templates P k)
      ((SplitBirth.framedContext D).plug (MorseModel.roundDiagram n₀ 1))
      ((SplitBirth.framedContext D).plug (MorseModel.emptyDiagram n₀)) :=
  .inContext (SplitBirth.framedContext D) ext
    (.morse (MorseModel.death n₀) (MorseModel.Core.cap n₀))

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- In the pigment basis the undotted cap has the inverse pigment weight
on either incoming label, with the standard cap phase (F l.1272–1279). -/
theorem death_coefficient (s : Bool) :
    (FoamCat.death (MovieTool.BentMorse.empty (P := P) (k := k) n₀)).val
      (fun _ => s) (fun e => nomatch e) = (↑((P.r s)⁻¹) : R) := by
  simp only [FoamCat.death, FoamCat.homMk, Web.deathMat, Web.chi]
  split
  · exact one_mul _
  · rename_i h
    exact (h ⟨(fun e => nomatch e), funext fun e => nomatch e⟩).elim

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The two stored offsets on the incoming cap cancel on the circle
(F l.1276–1280). -/
theorem source_unshifted :
    MorseModel.roundDiagram (P := P) (k := k) n₀ 1 = MorseModel.roundDiagram 0 0 :=
  congrArg (fun q => MorseModel.closedFlat
    (⟨Option Empty, (MovieTool.BentMorse.empty (P := P) (k := k) 0).web.addCircle, q⟩) 1)
    (by decide : n₀ + 1 = (0 : ℤ) + 0)

/-- The actual word inserts the signed cap in the certified exterior
for every evaluator (F l.1272–1283). -/
theorem film_rawMap (D : FramedDiagram P k B₀)
    (ext : SplitBirth.BirthExterior (SplitBirth.framedContext D))
    (evaluate : (SplitBirth.templates P k).SignedEvaluator) :
    (film D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap evaluate) =
      (SplitBirth.context D.diagram).map (MorseModel.death n₀).map := rfl

/-- Move the outgoing cap degree from the empty leaf to the entire closed
complex (F l.1276–1280). -/
def targetNormalization (D : Diagram P k Empty) :
    ((SplitBirth.context D).plug (MorseModel.emptyDiagram n₀).diagram).complex ≅
      (FoamCat.shiftCx (-1)).obj
        ((SplitBirth.context D).plug (MorseModel.emptyDiagram 0).diagram).complex :=
  Diagram.composeFlatOffsetIso (Equiv.refl _) emptyEmbed D (MovieTool.BentMorse.empty 0) (-1)

/-- The unshifted empty leaf is removed by the closed right unitor
(F l.1272–1279). -/
def normalizedMap (D : FramedDiagram P k B₀)
    (ext : SplitBirth.BirthExterior (SplitBirth.framedContext D)) :
    ((SplitBirth.context D.diagram).plug (MorseModel.roundDiagram n₀ 1).diagram).complex ⟶
      (FoamCat.shiftCx (-1)).obj D.diagram.complex :=
  (film D ext).rawMap (LocalTemplates.SignedEvaluator.eventMap (SplitBirth.evaluator P k)) ≫
    (targetNormalization D.diagram).hom ≫
    (FoamCat.shiftCx (-1)).map (SplitBirth.sourceNormalization D).hom

/-- The placed cap preserves homological degree and lowers quantum degree
by one in reduced homology (F l.1276–1280). -/
theorem normalizedMap_mem (D : FramedDiagram P k B₀)
    (ext : SplitBirth.BirthExterior (SplitBirth.framedContext D)) {h q : ℤ}
    {x : ((SplitBirth.context D.diagram).plug (MorseModel.roundDiagram n₀ 1).diagram).linkComplex.H}
    (hx : x ∈ ((SplitBirth.context D.diagram).plug
      (MorseModel.roundDiagram n₀ 1).diagram).linkComplex.Hdeg h q) :
    FoamCat.Reduced.mapFromShift Diagram.vacuum (-1) (normalizedMap D ext) x ∈
      D.diagram.linkComplex.Hdeg h (-1 + q) :=
  FoamCat.Reduced.mapFromShift_mem _ _ hx

/-- The cap commutes with recutting the stationary exterior, including moving
its outgoing shift across the closed tensor product (F l.1272–1283). -/
theorem recut_naturality {D E : Diagram P k Empty} (r : MovieTool.Recut D E) :
    (SplitBirth.context D).map (MorseModel.death n₀).map ≫ (targetNormalization D).hom ≫
        (FoamCat.shiftCx (-1)).map
          (SplitBirth.recut r (MorseModel.emptyDiagram 0).diagram).iso.hom =
      (SplitBirth.recut r (MorseModel.roundDiagram n₀ 1).diagram).iso.hom ≫
        (SplitBirth.context E).map (MorseModel.death n₀).map ≫ (targetNormalization E).hom := by
  have h : (SplitBirth.recut r (MorseModel.emptyDiagram n₀).diagram).iso.hom ≫
        (targetNormalization E).hom =
      (targetNormalization D).hom ≫
        (FoamCat.shiftCx (-1)).map
          (SplitBirth.recut r (MorseModel.emptyDiagram 0).diagram).iso.hom :=
    SplitBirth.recut_flatOffset r (MovieTool.BentMorse.empty 0) (-1)
  rw [← h, ← Category.assoc, SplitBirth.recut_map, Category.assoc]

end Film

end ExoticS4.Movie.SmoothSphericalCrossings.SplitDeath
