/- Spherical descent from signed diagram movies, F l.582–605, 1272–1302. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.LinkHomology
public import ExoticS4.Lib.Movie.Contracts
public import ExoticS4.Lib.Movie.LinkPole
public import ExoticS4.Lib.Movie.SphericalCobordism

/-!
# Spherical link movie descent

The geometric inputs name the actual framed link, admissible pole, chosen
diagram and relative spherical cobordism. Their presentations and completeness
are GM.1–GM.4 obligations. The algebraic inputs compare signed chain maps of
the supplied decorated movies. All evaluations use the reduced foam disk Hom
from the vacuum.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Gl2.Tangle CategoryTheory

variable {R k : Type} [CommRing R] [CommRing k] [Algebra k R] [Invertible (2 : R)]
  {P : Gl2.Pigments R} {Label : Type} {T : LocalTemplates P k Label} {B : DiagramBoundary Empty}

/-- Generators used by relative completeness on spherical movie presentations
(F l.587–605, MWW Theorem 1.1). -/
inductive SphericalMove
  | recut
  | reidemeister
  | carterSaito
  | sweepAround

/-- The geometric reading of a framed spherical link using its specified pole (GM.1).
The relation must retain the actual carrier and normal framing. -/
abbrev SphericalLinkRealization (P : Gl2.Pigments R) (k : Type) (B : DiagramBoundary Empty) :=
  (ℓ : FramedLink) → LinkPole ℓ → FramedDiagram P k B → Prop

/-- Geometry of presentations on fixed source and target diagrams (GM.1–GM.4,
F l.582–605). The GM realization is supplied independently of the signed evaluator. -/
structure SphericalMovieGeometry (T : LocalTemplates P k Label) (B : DiagramBoundary Empty)
    (realizesLink : SphericalLinkRealization P k B) where
  /-- An admissible pole for the reference projection of each link. -/
  pole : ∀ ℓ : FramedLink, LinkPole ℓ
  /-- The reference diagram of the given spherical link. -/
  diagram : FramedLink → FramedDiagram P k B
  diagram_represents : ∀ ℓ, realizesLink ℓ (pole ℓ) (diagram ℓ)
  /-- The exterior degree `−χ` in the chosen framed normalization (F l.203–207, 1272–1283).
  The identified data must come from the geometric surface. -/
  quantumDegree : ∀ {ℓ ℓ'}, SphericalCobordism ℓ ℓ' → ℤ
  quantumDegree_isotopic : ∀ {ℓ ℓ'} {S S' : SphericalCobordism ℓ ℓ'}, S.Isotopic S' →
    quantumDegree S = quantumDegree S'
  /-- A framed movie stores its target with the outgoing quantum shift already inserted. -/
  shiftedTarget : FramedLink → ℤ → FramedDiagram P k B
  /-- Identify the stored target complex with the indicated shift of the reference complex. -/
  targetNormalization : ∀ ℓ q, (shiftedTarget ℓ q).diagram.complex ≅
    (FoamCat.shiftCx q).obj (diagram ℓ).diagram.complex
  /-- Geometric readings include their placement and trace data. -/
  Presentation : FramedLink → FramedLink → ℤ → Type 1
  /-- The exact framed word in the chosen presentation. -/
  film : ∀ {ℓ ℓ' q}, Presentation ℓ ℓ' q → FramedMovie T (diagram ℓ) (shiftedTarget ℓ' q)
  /-- The presentation realizes the full geometric trace of the collared surface. -/
  represents : ∀ {ℓ ℓ' q}, Presentation ℓ ℓ' q → SphericalCobordism ℓ ℓ' → Prop
  represents_degree : ∀ {ℓ ℓ' q} {m : Presentation ℓ ℓ' q} {S : SphericalCobordism ℓ ℓ'},
    represents m S → q = quantumDegree S
  /-- A specified local comparison between actual presentations. -/
  move : ∀ {ℓ ℓ' q}, SphericalMove → Presentation ℓ ℓ' q → Presentation ℓ ℓ' q → Prop
  presents : ∀ (ℓ ℓ') (S : SphericalCobordism ℓ ℓ'), ∃ m : Presentation ℓ ℓ' (quantumDegree S),
    represents m S
  complete : ∀ {ℓ ℓ' q} {S S' : SphericalCobordism ℓ ℓ'} {m n : Presentation ℓ ℓ' q},
    represents m S → represents n S' → S.Isotopic S' →
      Relation.EqvGen (fun m n => ∃ kind, move kind m n) m n
  sound : ∀ {ℓ ℓ' q} {S S' : SphericalCobordism ℓ ℓ'} {m n : Presentation ℓ ℓ' q} {kind},
    represents m S → represents n S' → move kind m n → S.Isotopic S'

namespace SphericalMovieGeometry

variable {realizesLink : SphericalLinkRealization P k B}
  (G : SphericalMovieGeometry T B realizesLink) {ℓ ℓ' : FramedLink}

/-- The geometric movie calculus specializes the general presentation interface
in each quantum degree. -/
def toSyntax (ℓ ℓ' : FramedLink) (q : ℤ) : Syntax (SphericalCobordism ℓ ℓ') where
  Presentation := G.Presentation ℓ ℓ' q
  represents := G.represents
  step m n := ∃ kind, G.move kind m n

/-- Relative completeness holds between readings at the same degree. -/
theorem syntax_complete (q : ℤ) : (G.toSyntax ℓ ℓ' q).Complete SphericalCobordism.Isotopic :=
  fun _ _ _ _ => G.complete

/-- Generating movie changes are sound in their actual geometric interpretation. -/
theorem syntax_sound (q : ℤ) : (G.toSyntax ℓ ℓ' q).Sound SphericalCobordism.Isotopic :=
  fun _ _ _ _ hm hn ⟨_, h⟩ => G.sound hm hn h

end SphericalMovieGeometry

/-- A spherical change of projection can replace the realized K.7 loop by the stationary
cylinder within the same movie. The two comparisons retain the chosen attaching words
and the actual signed maps (F l.1294–1302, MWW Theorem 1.1). -/
structure SphericalSweepComparison (eventMap : ∀ {C : Type} {D E : Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex))
    {D E : FramedDiagram P k B} (m n : FramedMovie T D E) where
  /-- The K.7 front and back transfers of the realized sweep. -/
  pair : SweepAround.TransferPair (TemplateEvent T)
  /-- The part of the movie leading into the sweep. -/
  before : Gl2.Tangle.Movie (TemplateEvent T) D.diagram pair.right
  /-- The part of the movie following the sweep. -/
  after : Gl2.Tangle.Movie (TemplateEvent T) pair.right E.diagram
  withSweep : Cx.Homotopic (m.rawMap eventMap)
    (before.map eventMap ≫ pair.loop.map eventMap ≫ after.map eventMap)
  withoutSweep : Cx.Homotopic (n.rawMap eventMap) (before.map eventMap ≫ after.map eventMap)
  k7 : pair.IdentityLaw eventMap

/-- The K.7 chain homotopy survives the two attaching words. -/
theorem SphericalSweepComparison.homotopic {eventMap : ∀ {C : Type} {D E : Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex)}
    {D E : FramedDiagram P k B} {m n : FramedMovie T D E}
    (S : SphericalSweepComparison eventMap m n) :
    Cx.Homotopic (m.rawMap eventMap) (n.rawMap eventMap) := by
  refine S.withSweep.trans ((?_ : Cx.Homotopic _ _).trans S.withoutSweep.symm)
  simpa only [Category.id_comp] using
    (Cx.Homotopic.comp_left S.k7 (S.after.map eventMap)).comp_right (S.before.map eventMap)

/-- The named inputs from the signed evaluator (mmA), the recut (mmB), Reidemeister map (rmaps),
Carter–Saito (mmC) and sweep-around (K.7) comparisons. These apply to the actual framed words
from the geometric presentation, with no projective ambiguity (F l.1272–1302). -/
structure SignedSphericalMovies {realizesLink : SphericalLinkRealization P k B}
    (G : SphericalMovieGeometry T B realizesLink) where
  /-- The signed evaluation of the additional framed local templates. -/
  eventMap : ∀ {C : Type} {D E : Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex)
  recut : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q}, G.move .recut m n →
    Cx.Homotopic ((G.film m).rawMap eventMap) ((G.film n).rawMap eventMap)
  reidemeister : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q}, G.move .reidemeister m n →
    Cx.Homotopic ((G.film m).rawMap eventMap) ((G.film n).rawMap eventMap)
  carterSaito : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q}, G.move .carterSaito m n →
    Cx.Homotopic ((G.film m).rawMap eventMap) ((G.film n).rawMap eventMap)
  sweepAround : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q}, G.move .sweepAround m n →
    Nonempty (SphericalSweepComparison eventMap (G.film m) (G.film n))

namespace SignedSphericalMovies

variable {realizesLink : SphericalLinkRealization P k B}
  {G : SphericalMovieGeometry T B realizesLink} (M : SignedSphericalMovies G)
  {ℓ ℓ' : FramedLink}

/-- A presented cobordism evaluates via the signed evaluator and reduced foam Hom. -/
def evaluate {q : ℤ} (m : G.Presentation ℓ ℓ' q) :
    (G.diagram ℓ).diagram.linkComplex.H →ₗ[k] (G.diagram ℓ').diagram.linkComplex.H :=
  FoamCat.Reduced.mapFromShift Diagram.vacuum q
    ((G.film m).rawMap M.eventMap ≫ (G.targetNormalization ℓ' q).hom)

/-- The signed local comparisons hold before applying a fibre functor,
including the two attaching words of a sweep (F l.1272–1283, 1294–1303). -/
theorem raw_homotopic_of_step {q : ℤ} {m n : G.Presentation ℓ ℓ' q}
    (h : (G.toSyntax ℓ ℓ' q).step m n) :
    Cx.Homotopic ((G.film m).rawMap M.eventMap) ((G.film n).rawMap M.eventMap) := by
  obtain ⟨kind, hkind⟩ := h
  cases kind with
  | recut => exact M.recut hkind
  | reidemeister => exact M.reidemeister hkind
  | carterSaito => exact M.carterSaito hkind
  | sweepAround =>
    obtain ⟨comparison⟩ := M.sweepAround hkind
    exact comparison.homotopic

/-- Each of the named comparisons preserves the signed spherical map. -/
theorem evaluate_eq_of_step {q : ℤ} {m n : G.Presentation ℓ ℓ' q}
    (h : (G.toSyntax ℓ ℓ' q).step m n) : M.evaluate m = M.evaluate n :=
  FoamCat.Reduced.mapFromShift_homotopic Diagram.vacuum
    (Cx.Homotopic.comp_left (M.raw_homotopic_of_step h) _)

/-- A normalized reading adds its exterior quantum degree to the input bidegree. -/
theorem evaluate_mem {q : ℤ} (m : G.Presentation ℓ ℓ' q)
    {h r : ℤ} {x : (G.diagram ℓ).diagram.linkComplex.H}
    (hx : x ∈ (G.diagram ℓ).diagram.linkComplex.Hdeg h r) :
    M.evaluate m x ∈ (G.diagram ℓ').diagram.linkComplex.Hdeg h (q + r) :=
  FoamCat.Reduced.mapFromShift_mem _ _ hx

/-- The map of a smooth spherical cobordism, using geometric coverage (F l.582–605). -/
def mapCobordism (S : SphericalCobordism ℓ ℓ') :
    (G.diagram ℓ).diagram.linkComplex.H →ₗ[k] (G.diagram ℓ').diagram.linkComplex.H :=
  M.evaluate (G.presents ℓ ℓ' S).choose

/-- Compare two readings of isotopic surfaces after identifying their outgoing degrees. -/
theorem evaluate_eq_of_isotopic {S S' : SphericalCobordism ℓ ℓ'} (h : S.Isotopic S')
    {q q' : ℤ} {m : G.Presentation ℓ ℓ' q} {n : G.Presentation ℓ ℓ' q'}
    (hm : G.represents m S) (hn : G.represents n S') : M.evaluate m = M.evaluate n := by
  have hq : q = q' := (G.represents_degree hm).trans
    ((G.quantumDegree_isotopic h).trans (G.represents_degree hn).symm)
  subst q'
  exact (G.toSyntax ℓ ℓ' q).eval_eq_of_isotopic (G.syntax_complete q) M.evaluate
    (fun _ _ => M.evaluate_eq_of_step) hm hn h

/-- Relative completeness and signed local comparisons imply invariance under
ambient isotopy of the actual collared surface (F l.582–605, 1294–1302). -/
theorem mapCobordism_eq_of_isotopic {S S' : SphericalCobordism ℓ ℓ'} (h : S.Isotopic S') :
    M.mapCobordism S = M.mapCobordism S' :=
  M.evaluate_eq_of_isotopic h (G.presents ℓ ℓ' S).choose_spec
    (G.presents ℓ ℓ' S').choose_spec

/-- The chosen map agrees with every presentation of the same spherical cobordism
at its exterior degree (F l.587–605). -/
theorem mapCobordism_eq_evaluate {S : SphericalCobordism ℓ ℓ'}
    {m : G.Presentation ℓ ℓ' (G.quantumDegree S)} (h : G.represents m S) :
    M.mapCobordism S = M.evaluate m :=
  M.evaluate_eq_of_isotopic (.refl S) (G.presents ℓ ℓ' S).choose_spec h

end SignedSphericalMovies

end ExoticS4.Movie
