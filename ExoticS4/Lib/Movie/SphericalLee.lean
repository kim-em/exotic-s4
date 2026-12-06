/- Unfiltered Lee readings of signed spherical movies (F l.1294–1306). -/
module

public import ExoticS4.Lib.Movie.SphericalEvaluation
public import ExoticS4.Lib.Gl2.Tangle.Movie.TransportedFillingLee

/-!
# The specialized vacuum reading of a spherical movie

Apply the coefficient specialization to the signed foam movie and its framed
target normalization. Forget the quantum shift and act on the homology of the
matrix Hom out of the vacuum. The same signed comparisons control this action
and the reduced action in `SphericalEvaluation`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.Cx

open CategoryTheory

universe u

variable {k : Type} {A : Type u} [CommRing k] [Category.{0} A] [Preadditive A] [Linear k A]

/-- The class of an actual chain map in the degree-zero Hom complex. This also
applies to the Lee matrices after forgetting quantum degree (F l.1302–1306). -/
def chainClass₀ {K L : Cx A} (f : K ⟶ L) : (homComplex₀ (k := k) K L).H :=
  (homComplex₀ (k := k) K L).cls f.f f.closed

/-- Chain-map classes are homogeneous in homological degree zero. -/
theorem chainClass₀_mem {K L : Cx A} (f : K ⟶ L) :
    chainClass₀ (k := k) f ∈ (homComplex₀ (k := k) K L).Hdeg 0 0 :=
  (homComplex₀ (k := k) K L).cls_mem_Hdeg f.closed f.deg

/-- Equality of degree-zero classes detects signed homotopy in the given Hom
complex (F l.1295–1303, 1351–1354). -/
theorem chainClass₀_eq_iff {K L : Cx A} (f g : K ⟶ L) :
    chainClass₀ (k := k) f = chainClass₀ (k := k) g ↔ Homotopic f g := by
  rw [homotopic_iff_boundary (k := k)]
  constructor
  · intro h
    let A := homComplex₀ (k := k) K L
    change Submodule.Quotient.mk (p := A.coboundaries.comap A.cocycles.subtype) ⟨f.f, f.closed⟩ =
      Submodule.Quotient.mk ⟨g.f, g.closed⟩ at h
    rw [Submodule.Quotient.eq] at h
    obtain ⟨u, hu⟩ := h
    have hdeg : f.f - g.f ∈ A.deg 0 0 := f.deg.sub g.deg
    exact A.exists_primitive_of_mem_deg hdeg u hu
  · rintro ⟨u, _, hu⟩
    exact (homComplex₀ (k := k) K L).cls_eq_of_sub_eq_d f.closed g.closed u hu

/-- A bend faithful in homological degree zero detects equality of actual
chain maps up to homotopy (F l.1295–1303, 1351–1354). -/
theorem homotopic_of_rounded_class_eq {K L : Cx A} {f g : K ⟶ L}
    {V : Type} [AddCommGroup V] [Module k V]
    (bend : (homComplex₀ (k := k) K L).H →ₗ[k] V)
    (faithful : Set.InjOn bend ((homComplex₀ (k := k) K L).Hdeg 0 0 : Set _))
    (h : bend (chainClass₀ f) = bend (chainClass₀ g)) : Homotopic f g :=
  (chainClass₀_eq_iff f g).1 (faithful (chainClass₀_mem f) (chainClass₀_mem g) h)

end ExoticS4.Gl2.Tangle.Cx

namespace ExoticS4.Movie.SignedSphericalMovies

open CategoryTheory Gl2 Gl2.Tangle

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
  {P : Pigments R} {Label : Type} {T : LocalTemplates P k Label} {B : DiagramBoundary Empty}
  {realizesLink : SphericalLinkRealization P k B} {G : SphericalMovieGeometry T B realizesLink}
  (M : SignedSphericalMovies G) (φ : R →ₐ[k] S) {ℓ ℓ' : FramedLink}

local notation "Read[" φ "]" => Cx.map (FoamCat.readSpecialization P φ)

/-- The unfiltered vacuum matrix Hom, with the homological degree retained
(F l.1295–1303). The Lee reading uses the specialization at `T = 1`. -/
abbrev leeVacuumHom (D : Diagram P k Empty) : GComplex k :=
  Cx.homComplex₀ (Read[φ].obj Diagram.vacuum) (Read[φ].obj D.complex)

/-- Specialize the entire signed word, including the outgoing normalization.
Erasing quantum degree identifies the shifted target with the reference target
(F l.1272–1283, 1302–1306). -/
def leeChain {q : ℤ} (m : G.Presentation ℓ ℓ' q) :
    Read[φ].obj (G.diagram ℓ).diagram.complex ⟶ Read[φ].obj (G.diagram ℓ').diagram.complex :=
  Read[φ].map (Y := (FoamCat.shiftCx q).obj (G.diagram ℓ').diagram.complex)
    ((G.film m).rawMap M.eventMap ≫ (G.targetNormalization ℓ' q).hom)

/-- The signed spherical word acts by postcomposition on the specialized
vacuum Hom (F l.1295–1303). -/
def leeEvaluate {q : ℤ} (m : G.Presentation ℓ ℓ' q) :
    (leeVacuumHom φ (G.diagram ℓ).diagram).H →ₗ[k]
      (leeVacuumHom φ (G.diagram ℓ').diagram).H :=
  (Cx.homComp₀ (Read[φ].obj Diagram.vacuum) _ _).mapH₂ (Cx.chainClass₀ (M.leeChain φ m))

/-- Each signed comparison specializes to a chain homotopy with the same
normalized endpoints (F l.1294–1306). -/
theorem leeChain_homotopic_of_step {q : ℤ} {m n : G.Presentation ℓ ℓ' q}
    (h : (G.toSyntax ℓ ℓ' q).step m n) : Cx.Homotopic (M.leeChain φ m) (M.leeChain φ n) := by
  apply Cx.Homotopic.map (FoamCat.readSpecialization P φ)
  apply Cx.Homotopic.comp_left
  obtain ⟨kind, hkind⟩ := h
  cases kind with
  | recut => exact M.recut hkind
  | reidemeister => exact M.reidemeister hkind
  | carterSaito => exact M.carterSaito hkind
  | sweepAround =>
    obtain ⟨comparison⟩ := M.sweepAround hkind
    exact comparison.homotopic

/-- The specialized movie preserves the homological degree of a vacuum label
(F l.203–210, 1272–1283). -/
theorem leeEvaluate_mem {q : ℤ} (m : G.Presentation ℓ ℓ' q) {h : ℤ}
    {x : (leeVacuumHom φ (G.diagram ℓ).diagram).H}
    (hx : x ∈ (leeVacuumHom φ (G.diagram ℓ).diagram).Hdeg h 0) :
    M.leeEvaluate φ m x ∈ (leeVacuumHom φ (G.diagram ℓ').diagram).Hdeg h 0 := by
  simpa only [leeVacuumHom, leeEvaluate, zero_add] using
    (Cx.homComp₀ (Read[φ].obj Diagram.vacuum) _ _).mapH₂_mem_Hdeg
      (Cx.chainClass₀_mem (M.leeChain φ m)) hx

/-- The signed vacuum value depends on the spherical cobordism up to relative
isotopy, with the presented word normalized at its own exterior degree
(F l.1294–1306). -/
theorem leeEvaluate_eq_of_isotopic {F F' : SphericalCobordism ℓ ℓ'} (h : F.Isotopic F')
    {q q' : ℤ} {m : G.Presentation ℓ ℓ' q} {n : G.Presentation ℓ ℓ' q'}
    (hm : G.represents m F) (hn : G.represents n F') :
    M.leeEvaluate φ m = M.leeEvaluate φ n := by
  have hq : q = q' := (G.represents_degree hm).trans
    ((G.quantumDegree_isotopic h).trans (G.represents_degree hn).symm)
  subst q'
  exact (G.toSyntax ℓ ℓ' q).eval_eq_of_isotopic (G.syntax_complete q) (M.leeEvaluate φ)
    (fun _ _ hstep => congrArg ((Cx.homComp₀ (Read[φ].obj Diagram.vacuum) _ _).mapH₂)
      ((Cx.chainClass₀_eq_iff _ _).2 (M.leeChain_homotopic_of_step φ hstep))) hm hn h

/-- Evaluate a smooth spherical cobordism using the supplied geometric
presentation and the signed evaluator (F l.582–605, 1294–1303). -/
def mapLeeCobordism (F : SphericalCobordism ℓ ℓ') :
    (leeVacuumHom φ (G.diagram ℓ).diagram).H →ₗ[k]
      (leeVacuumHom φ (G.diagram ℓ').diagram).H :=
  M.leeEvaluate φ (G.presents ℓ ℓ' F).choose

/-- The chosen Lee map agrees with any presentation of the same cobordism in
the normalizations given by the atlas (F l.1294–1303). -/
theorem mapLeeCobordism_eq_evaluate {F : SphericalCobordism ℓ ℓ'}
    {q : ℤ} {m : G.Presentation ℓ ℓ' q} (h : G.represents m F) :
    M.mapLeeCobordism φ F = M.leeEvaluate φ m :=
  M.leeEvaluate_eq_of_isotopic φ (.refl F) (G.presents ℓ ℓ' F).choose_spec h

end ExoticS4.Movie.SignedSphericalMovies

namespace ExoticS4.Gl2.Tangle.BraidReduction

open CategoryTheory ExoticS4.Movie

universe w

variable {R RLee k : Type} [CommRing R] [CommRing RLee] [CommRing k]
  [Algebra k R] [Algebra k RLee] [Invertible (2 : R)] [Invertible (2 : RLee)]
  {P : Pigments R} {C : Type} [Fintype C] [DecidableEq C]
  {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, w} (Filling H X o c)}
  {ι : Type w} {B : ι → BallReadingContext S}
  {D E : Diagram P k C} {a b : Arc P k C}

local notation "Read[" φ "]" => Cx.map (FoamCat.readSpecialization P φ)

set_option maxHeartbeats 800000 in
-- The two specialized endpoint complexes involve both the braid and foam matrix instances.
/-- Compare each rounded slide composite with its own signed filling reading
in a common vacuum chart. The bend and the two class computations are inputs.
The sphere chart comparison needs faithfulness only on the chain-map degree
(F l.1294–1306, 1351–1354). -/
theorem homotopic_of_rounded_classes (φ : R →ₐ[k] RLee)
    (hT : Transcendental k P.teeVal) (hLee : φ P.teeVal = 1)
    (hScalar : Function.Injective (algebraMap k RLee))
    {s t : ℤ} (left : BraidReduction D (.flat (MatchingModel.obj P a s)))
    (right : BraidReduction E (.flat (MatchingModel.obj P b t))) {f g : D.complex ⟶ E.complex}
    (evaluator : SignedBallEvaluator S (Read[φ].obj D.complex) (Read[φ].obj E.complex))
    (atlas : BallMovieAtlas B) {F G : Filling H X o c} {m n : S.Presentation}
    (hm : S.represents m F) (hn : S.represents n G) (motion : F.Isotopic G)
    (L : Diagram P k Empty)
    (bend : (Cx.homComplex₀ (k := k) (Read[φ].obj D.complex) (Read[φ].obj E.complex)).H →ₗ[k]
      (SignedSphericalMovies.leeVacuumHom φ L).H)
    (faithful : Set.InjOn bend ((Cx.homComplex₀ (k := k) (Read[φ].obj D.complex)
      (Read[φ].obj E.complex)).Hdeg 0 0 : Set _))
    (roundLeft : bend (Cx.chainClass₀ (Read[φ].map f)) = bend (Cx.chainClass₀ (evaluator.read m)))
    (roundRight : bend (Cx.chainClass₀ (Read[φ].map g)) =
      bend (Cx.chainClass₀ (evaluator.read n))) :
    Cx.Homotopic f g :=
  homotopic_of_signed_fillings φ hT hLee hScalar left right evaluator atlas hm hn motion
    (Cx.homotopic_of_rounded_class_eq bend faithful roundLeft)
    (Cx.homotopic_of_rounded_class_eq bend faithful roundRight)

end ExoticS4.Gl2.Tangle.BraidReduction
