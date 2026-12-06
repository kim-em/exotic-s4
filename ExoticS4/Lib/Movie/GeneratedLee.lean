module

public import ExoticS4.Lib.Gl2.Tangle.LeeStates
public import ExoticS4.Lib.Movie.SphericalLee

/-!
# Spherical movie evaluation on generated Lee labels

A film acts on the closed-resolution modules over the ground ring at every
time slice. Its signed chain homotopies act on the same modules. The source
of the matrix Hom is the one-term complex on the ground ring in degree zero.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.SignedSphericalMovies

open CategoryTheory Gl2 Gl2.Tangle

variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Invertible (2 : R)] [Invertible (2 : S)]
  {P : Pigments R} {Label : Type} {T : LocalTemplates P k Label} {B : DiagramBoundary Empty}
  {realizesLink : SphericalLinkRealization P k B} {G : SphericalMovieGeometry T B realizesLink}
  (M : SignedSphericalMovies G) (φ : R →ₐ[k] S) (h : φ P.teeVal = 1)
  {ℓ ℓ' : FramedLink}

/-- Specialize and then read a closed foam over the original ground ring. -/
abbrev generatedLeeFunctor := FoamCat.specialize (B := Empty) P φ ⋙
  FoamCat.leeStates ((P.map_teeVal φ).trans h)

/-- The ground line as a one-term complex in homological degree zero. -/
abbrev groundLineCx (k : Type) [CommRing k] : Cx (ModuleCat k) :=
  Cx.single (ModuleCat.of k k) 0

/-- The closed complex at the Lee parameter has generated ground-ring labels
on its resolutions and the original homological grading (F l.1196–1200, 1294–1303). -/
abbrev generatedLeeComplex (D : Diagram P k Empty) : GComplex k :=
  Cx.homComplex₀ (k := k) (groundLineCx k) ((Cx.map (generatedLeeFunctor φ h)).obj D.complex)

/-- Read the signed foam map and its target normalization on the generated
modules of the two diagrams (F l.1272–1283, 1295–1303). -/
def generatedLeeChain {q : ℤ} (m : G.Presentation ℓ ℓ' q) :
    (Cx.map (generatedLeeFunctor φ h)).obj (G.diagram ℓ).diagram.complex ⟶
      (Cx.map (generatedLeeFunctor φ h)).obj (G.diagram ℓ').diagram.complex :=
  (Cx.map (generatedLeeFunctor φ h)).map
    (Y := (FoamCat.shiftCx q).obj (G.diagram ℓ').diagram.complex)
    ((G.film m).rawMap M.eventMap ≫ (G.targetNormalization ℓ' q).hom)

/-- Action on the generated link homology, with the sign of the chosen movie
(F l.1294–1303). -/
def generatedLeeEvaluate {q : ℤ} (m : G.Presentation ℓ ℓ' q) :
    (generatedLeeComplex φ h (G.diagram ℓ).diagram).H →ₗ[k]
      (generatedLeeComplex φ h (G.diagram ℓ').diagram).H :=
  (Cx.homComp₀ (groundLineCx k) _ _).mapH₂ (Cx.chainClass₀ (M.generatedLeeChain φ h m))

/-- The action on a closed vacuum representative is postcomposition by the
actual signed chain map, with its target normalization (F l.1294–1303). -/
theorem generatedLeeEvaluate_chainClass {q : ℤ} (m : G.Presentation ℓ ℓ' q)
    (x : groundLineCx k ⟶ (Cx.map (generatedLeeFunctor φ h)).obj (G.diagram ℓ).diagram.complex) :
    M.generatedLeeEvaluate φ h m (Cx.chainClass₀ x) =
      Cx.chainClass₀ (x ≫ M.generatedLeeChain φ h m) := by
  exact ((Cx.homComp₀ (k := k) (groundLineCx k) _ _).mapH₂_cls
    (M.generatedLeeChain φ h m).closed x.closed).trans
    (GComplex.cls_congr _ _ _ (TensorProduct.lift.tmul _ _))

/-- Each move in the signed movie calculus compares the two actual generated
maps, including their target normalization (F l.1272–1283, 1294–1303). -/
theorem generatedLeeChain_homotopic_of_step {q : ℤ} {m n : G.Presentation ℓ ℓ' q}
    (step : (G.toSyntax ℓ ℓ' q).step m n) :
    Cx.Homotopic (M.generatedLeeChain φ h m) (M.generatedLeeChain φ h n) :=
  (Cx.Homotopic.comp_left (M.rawMap_homotopic_of_step step) _).map (generatedLeeFunctor φ h)

/-- Relative isotopy compares the normalized generated chain maps, even when
the two readings initially use different quantum degrees (F l.1294–1306). -/
theorem generatedLeeChain_homotopic_of_isotopic {F F' : SphericalCobordism ℓ ℓ'}
    (motion : F.Isotopic F') {q q' : ℤ}
    {m : G.Presentation ℓ ℓ' q} {n : G.Presentation ℓ ℓ' q'}
    (hm : G.represents m F) (hn : G.represents n F') :
    Cx.Homotopic (M.generatedLeeChain φ h m) (M.generatedLeeChain φ h n) := by
  have eqDegree := (G.represents_degree hm).trans
    ((G.quantumDegree_isotopic motion).trans (G.represents_degree hn).symm)
  subst q'
  apply (Cx.chainClass₀_eq_iff (k := k) _ _).mp
  exact (G.toSyntax ℓ ℓ' q).eval_eq_of_isotopic (G.syntax_complete q)
    (fun m => Cx.chainClass₀ (M.generatedLeeChain φ h m))
    (fun _ _ step => (Cx.chainClass₀_eq_iff _ _).mpr
      (M.generatedLeeChain_homotopic_of_step φ h step)) hm hn motion

/-- Relative isotopy preserves the Lee action on generated labels. Each
presentation is normalized at its own exterior degree (F l.1294–1306). -/
theorem generatedLeeEvaluate_eq_of_isotopic {F F' : SphericalCobordism ℓ ℓ'}
    (motion : F.Isotopic F') {q q' : ℤ}
    {m : G.Presentation ℓ ℓ' q} {n : G.Presentation ℓ ℓ' q'}
    (hm : G.represents m F) (hn : G.represents n F') :
    M.generatedLeeEvaluate φ h m = M.generatedLeeEvaluate φ h n :=
  congrArg ((Cx.homComp₀ (groundLineCx k) _ _).mapH₂)
    ((Cx.chainClass₀_eq_iff _ _).mpr (M.generatedLeeChain_homotopic_of_isotopic φ h motion hm hn))

/-- Evaluate a smooth one-input shell by the signed movie on its generated
Lee labels (Ren–Willis Proposition 2.6, HTML l.362–367). -/
def generatedLeeCobordism (F : SphericalCobordism ℓ ℓ') :
    (generatedLeeComplex φ h (G.diagram ℓ).diagram).H →ₗ[k]
      (generatedLeeComplex φ h (G.diagram ℓ').diagram).H :=
  M.generatedLeeEvaluate φ h (G.presents ℓ ℓ' F).choose

/-- A shell preserves the homological degrees of the input labels, with
the quantum filtration forgotten (F l.203–207, 1302–1303). -/
theorem generatedLeeCobordism_mem (F : SphericalCobordism ℓ ℓ') {a b : ℤ}
    {x : (generatedLeeComplex φ h (G.diagram ℓ).diagram).H}
    (hx : x ∈ (generatedLeeComplex φ h (G.diagram ℓ).diagram).Hdeg a b) :
    M.generatedLeeCobordism φ h F x ∈
      (generatedLeeComplex φ h (G.diagram ℓ').diagram).Hdeg a b := by
  simpa only [generatedLeeComplex, generatedLeeCobordism, generatedLeeEvaluate, zero_add] using
    (Cx.homComp₀ (groundLineCx k) _ _).mapH₂_mem_Hdeg
    (Cx.chainClass₀_mem (M.generatedLeeChain φ h (G.presents ℓ ℓ' F).choose)) hx

/-- Any presentation of the shell computes its map on the generated modules. -/
theorem generatedLeeCobordism_eq_evaluate {F : SphericalCobordism ℓ ℓ'}
    {q : ℤ} {m : G.Presentation ℓ ℓ' q} (hm : G.represents m F) :
    M.generatedLeeCobordism φ h F = M.generatedLeeEvaluate φ h m :=
  M.generatedLeeEvaluate_eq_of_isotopic φ h (.refl F) (G.presents ℓ ℓ' F).choose_spec hm

end ExoticS4.Movie.SignedSphericalMovies
