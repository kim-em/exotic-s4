/- Spherical descent from signed diagram movies, F l.582–605, 1272–1302. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.LinkHomology
public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedEvaluator
public import ExoticS4.Lib.Movie.CollarTurn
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

/-- The changed clips of a spherical move share a placed exterior and the same
attaching movies (F l.582–605). Factorization holds for every evaluation of the
actual words, allowing different parenthesizations of the same composition. -/
structure SphericalLocalMove {D E : FramedDiagram P k B} (m n : FramedMovie T D E) where
  /-- Boundary ports of the clip. -/
  Port : Type
  /-- The common exterior of both clips. -/
  exterior : DiagramContext P k Port Empty
  /-- The common initial local diagram. -/
  source : Diagram P k Port
  /-- The common final local diagram. -/
  target : Diagram P k Port
  /-- The local part of the first reading. -/
  left : Gl2.Tangle.Movie (TemplateEvent T) source target
  /-- The local part of the second reading. -/
  right : Gl2.Tangle.Movie (TemplateEvent T) source target
  /-- The common movie before the placed local move. -/
  before : Gl2.Tangle.Movie (TemplateEvent T) D.diagram (exterior.plug source)
  /-- The common movie after the placed local move. -/
  after : Gl2.Tangle.Movie (TemplateEvent T) (exterior.plug target) E.diagram
  left_word : ∀ (evaluate : ∀ {C : Type} {X Y : Diagram P k C},
    TemplateEvent T X Y → (X.complex ⟶ Y.complex)),
    m.rawMap evaluate =
      (before.then ((Gl2.Tangle.Movie.inContext exterior left).then after)).map evaluate
  right_word : ∀ (evaluate : ∀ {C : Type} {X Y : Diagram P k C},
    TemplateEvent T X Y → (X.complex ⟶ Y.complex)),
    n.rawMap evaluate =
      (before.then ((Gl2.Tangle.Movie.inContext exterior right).then after)).map evaluate

namespace SphericalLocalMove

variable {D E : FramedDiagram P k B} {m n : FramedMovie T D E}
  (S : SphericalLocalMove m n)
  {eventMap : ∀ {C : Type} {X Y : Diagram P k C},
    TemplateEvent T X Y → (X.complex ⟶ Y.complex)}

/-- A signed homotopy of the actual local readings survives the outer context
and the two attaching movies (F l.599–605, 1272–1275). -/
theorem homotopic (h : Cx.Homotopic (S.left.map eventMap) (S.right.map eventMap)) :
    Cx.Homotopic (m.rawMap eventMap) (n.rawMap eventMap) := by
  simpa only [S.left_word eventMap, S.right_word eventMap, Gl2.Tangle.Movie.map_then] using
    (((Gl2.Tangle.Movie.inContext_homotopic eventMap S.exterior S.left S.right h).comp_left
      (S.after.map eventMap)).comp_right (S.before.map eventMap))

/-- Use the independent signed reference comparisons in the common endpoint chart.
The transport convention is `source.inv ≫ reading ≫ target.hom` (F l.1272–1302). -/
theorem homotopic_of_chart {U V : Cx (FoamCat P k S.Port)}
    {source : S.source.complex ≅ U} {target : S.target.complex ≅ V}
    {refLeft refRight : U ⟶ V}
    (comparison : Gl2.Tangle.Movie.SignedEvaluatorComparison source target
      (S.left.map eventMap) (S.right.map eventMap) refLeft refRight Cx.Homotopic)
    (reference : Cx.Homotopic refLeft refRight) :
    Cx.Homotopic (m.rawMap eventMap) (n.rawMap eventMap) :=
  S.homotopic (comparison.homotopic reference)

end SphericalLocalMove

/-- Reference diagrams and their normalized targets, determined before
constructing movie presentations (F l.1272–1283). -/
structure SphericalMovieEndpoints (P : Gl2.Pigments R) (k : Type)
    [CommRing k] [Algebra k R] (B : DiagramBoundary Empty)
    (realizesLink : SphericalLinkRealization P k B) where
  /-- An admissible pole for the reference projection of each link. -/
  pole : ∀ ℓ : FramedLink, LinkPole ℓ
  /-- The reference diagram of the given spherical link. -/
  diagram : FramedLink → FramedDiagram P k B
  diagram_represents : ∀ ℓ, realizesLink ℓ (pole ℓ) (diagram ℓ)
  /-- A framed movie stores its target with the outgoing quantum shift already inserted. -/
  shiftedTarget : FramedLink → ℤ → FramedDiagram P k B
  /-- Identify the stored target complex with the indicated shift of the reference complex. -/
  targetNormalization : ∀ ℓ q, (shiftedTarget ℓ q).diagram.complex ≅
    (FoamCat.shiftCx q).obj (diagram ℓ).diagram.complex

/-- Geometry of presentations on fixed source and target diagrams (GM.1–GM.4,
F l.582–605). The GM realization is supplied independently of the signed evaluator. -/
structure SphericalMovieData (T : LocalTemplates P k Label) (B : DiagramBoundary Empty)
    (realizesLink : SphericalLinkRealization P k B)
    extends SphericalMovieEndpoints P k B realizesLink where
  /-- The exterior degree `−χ` in the chosen framed normalization (F l.203–207, 1272–1283).
  The identified data must come from the geometric surface. -/
  quantumDegree : ∀ {ℓ ℓ'}, SphericalCobordism ℓ ℓ' → ℤ
  quantumDegree_isotopic : ∀ {ℓ ℓ'} {S S' : SphericalCobordism ℓ ℓ'}, S.Isotopic S' →
    quantumDegree S = quantumDegree S'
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
  /-- The local clips are specified by geometric realization before evaluating their maps. -/
  localMove : ∀ {ℓ ℓ' q kind} {m n : Presentation ℓ ℓ' q}, kind ≠ .sweepAround → move kind m n →
    SphericalLocalMove (film m) (film n)

/-- Geometric presentation data together with existence and completeness
(F l.582–605). Keeping the data separate allows G and T to supply these
last two properties without assuming them during translation. -/
structure SphericalMovieGeometry (T : LocalTemplates P k Label) (B : DiagramBoundary Empty)
    (realizesLink : SphericalLinkRealization P k B)
    extends SphericalMovieData T B realizesLink where
  presents : ∀ (ℓ ℓ') (S : SphericalCobordism ℓ ℓ'), ∃ m : Presentation ℓ ℓ' (quantumDegree S),
    represents m S
  complete : ∀ {ℓ ℓ' q} {S S' : SphericalCobordism ℓ ℓ'} {m n : Presentation ℓ ℓ' q},
    represents m S → represents n S' → S.Isotopic S' →
      Relation.EqvGen (fun m n => ∃ kind, move kind m n) m n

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

end SphericalMovieGeometry

/-- A spherical change of projection replaces the actual GM.4 meridional
collar turn by the stationary cylinder (F l.590–598, MWW Lemma 4.11). The K.7
transfer can use a different presentation with signed endpoint comparison. -/
structure SphericalSweepComparison (eventMap : ∀ {C : Type} {D E : Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex))
    {D E : FramedDiagram P k B} (m n : FramedMovie T D E) where
  /-- The closed diagram of the fixed framed link in the collar. -/
  collar : Diagram P k Empty
  /-- The movie read in the complement of the meridional pole track. -/
  turn : Gl2.Tangle.Movie (TemplateEvent T) collar collar
  /-- The movie leading to the chosen collar diagram. -/
  before : Gl2.Tangle.Movie (TemplateEvent T) D.diagram collar
  /-- The movie following the stationary or rotating collar. -/
  after : Gl2.Tangle.Movie (TemplateEvent T) collar E.diagram
  withTurn : Cx.Homotopic (m.rawMap eventMap) ((before.then (turn.then after)).map eventMap)
  withoutTurn : Cx.Homotopic (n.rawMap eventMap) ((before.then after).map eventMap)
  /-- The K.7 front and back transfers of the sweep. -/
  pair : SweepAround.TransferPair (TemplateEvent T)
  /-- The signed endpoint comparison of the collar and sweep diagrams. -/
  endpoint : Cx.HEquiv collar.complex pair.right.complex
  realizes_sweep : Cx.Homotopic (turn.map eventMap)
    (endpoint.hom ≫ pair.loop.map eventMap ≫ endpoint.inv)
  k7 : pair.IdentityLaw eventMap

/-- The signed GM.4 collar identity survives the two attaching words. -/
theorem SphericalSweepComparison.homotopic {eventMap : ∀ {C : Type} {D E : Diagram P k C},
    TemplateEvent T D E → (D.complex ⟶ E.complex)}
    {D E : FramedDiagram P k B} {m n : FramedMovie T D E}
    (S : SphericalSweepComparison eventMap m n) :
    Cx.Homotopic (m.rawMap eventMap) (n.rawMap eventMap) :=
  S.withTurn.trans ((collarTurn_between_readings eventMap S.before S.turn S.after
    (collarTurn_eval_eq_id eventMap S.turn S.pair S.endpoint S.realizes_sweep S.k7)).trans
      S.withoutTurn.symm)

/-- A normalized event map takes the actual local template at its original
endpoints (F l.1272–1283). Its geometric model and framing shift are available
before forgetting the surrounding framed movie. -/
abbrev LocalTemplates.SignedEvaluator (T : LocalTemplates P k Label) :=
  ∀ {C : Type} {boundary : DiagramBoundary C} {kind : AdditionalKind Label}
    {D E : FramedDiagram P k boundary},
    AdditionalTemplate T boundary kind D E → (D.diagram.complex ⟶ E.diagram.complex)

/-- Evaluate the erased event with the same normalized local template map. -/
def LocalTemplates.SignedEvaluator.eventMap (evaluator : T.SignedEvaluator)
    {C : Type} {D E : Diagram P k C} (event : TemplateEvent T D E) : D.complex ⟶ E.complex :=
  match event with
  | .additional _ model => evaluator model

/-- The local signed evaluator and its comparisons for recuts, Reidemeister
changes, Carter–Saito moves and the meridional collar (F l.1272–1302). -/
structure SignedSphericalMovies {realizesLink : SphericalLinkRealization P k B}
    (G : SphericalMovieGeometry T B realizesLink) where
  /-- The normalized maps of the independently placed framed generators. -/
  evaluator : T.SignedEvaluator
  /-- Compare the independently placed local readings with the same signed evaluator. -/
  localComparison : ∀ {ℓ ℓ' q kind} {m n : G.Presentation ℓ ℓ' q}
    (notSweep : kind ≠ .sweepAround) (h : G.move kind m n),
    let S := G.localMove notSweep h
    Cx.Homotopic (S.left.map (LocalTemplates.SignedEvaluator.eventMap evaluator))
      (S.right.map (LocalTemplates.SignedEvaluator.eventMap evaluator))
  sweepAround : ∀ {ℓ ℓ' q} {m n : G.Presentation ℓ ℓ' q}, G.move .sweepAround m n →
    Nonempty (SphericalSweepComparison (LocalTemplates.SignedEvaluator.eventMap evaluator)
      (G.film m) (G.film n))

namespace SignedSphericalMovies

variable {realizesLink : SphericalLinkRealization P k B}
  {G : SphericalMovieGeometry T B realizesLink} (M : SignedSphericalMovies G)
  {ℓ ℓ' : FramedLink}

/-- The same evaluator used by the local comparisons and the spherical map. -/
abbrev eventMap {C : Type} {D E : Diagram P k C} (event : TemplateEvent T D E) :
    D.complex ⟶ E.complex := LocalTemplates.SignedEvaluator.eventMap M.evaluator event

/-- A presented cobordism evaluates via the signed evaluator and reduced foam Hom. -/
def evaluate {q : ℤ} (m : G.Presentation ℓ ℓ' q) :
    (G.diagram ℓ).diagram.linkComplex.H →ₗ[k] (G.diagram ℓ').diagram.linkComplex.H :=
  FoamCat.Reduced.mapFromShift Diagram.vacuum q
    ((G.film m).rawMap M.eventMap ≫ (G.targetNormalization ℓ' q).hom)

/-- A generating move preserves the signed chain map before any specialization
(F l.1272–1306). -/
theorem rawMap_homotopic_of_step {q : ℤ} {m n : G.Presentation ℓ ℓ' q}
    (h : (G.toSyntax ℓ ℓ' q).step m n) :
    Cx.Homotopic ((G.film m).rawMap M.eventMap) ((G.film n).rawMap M.eventMap) := by
  obtain ⟨kind, hkind⟩ := h
  by_cases hs : kind = .sweepAround
  · subst kind
    obtain ⟨comparison⟩ := M.sweepAround hkind
    exact comparison.homotopic
  · exact (G.localMove hs hkind).homotopic (M.localComparison hs hkind)

/-- A recut preserves the signed movie before coefficient specialization. -/
theorem recut {q : ℤ} {m n : G.Presentation ℓ ℓ' q} (h : G.move .recut m n) :
    Cx.Homotopic ((G.film m).rawMap M.eventMap) ((G.film n).rawMap M.eventMap) :=
  M.rawMap_homotopic_of_step ⟨.recut, h⟩

/-- A Reidemeister comparison preserves the signed movie before coefficient specialization. -/
theorem reidemeister {q : ℤ} {m n : G.Presentation ℓ ℓ' q} (h : G.move .reidemeister m n) :
    Cx.Homotopic ((G.film m).rawMap M.eventMap) ((G.film n).rawMap M.eventMap) :=
  M.rawMap_homotopic_of_step ⟨.reidemeister, h⟩

/-- A Carter–Saito comparison preserves the signed movie before coefficient specialization. -/
theorem carterSaito {q : ℤ} {m n : G.Presentation ℓ ℓ' q} (h : G.move .carterSaito m n) :
    Cx.Homotopic ((G.film m).rawMap M.eventMap) ((G.film n).rawMap M.eventMap) :=
  M.rawMap_homotopic_of_step ⟨.carterSaito, h⟩

/-- Each of the named comparisons preserves the signed spherical map. -/
theorem evaluate_eq_of_step {q : ℤ} {m n : G.Presentation ℓ ℓ' q}
    (h : (G.toSyntax ℓ ℓ' q).step m n) : M.evaluate m = M.evaluate n :=
  FoamCat.Reduced.mapFromShift_homotopic Diagram.vacuum
    ((M.rawMap_homotopic_of_step h).comp_left (G.targetNormalization ℓ' q).hom)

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
