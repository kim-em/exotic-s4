/-
Paper X, Theorem 8.5: relative content of the handle-page comparisons.
-/
module

public import ExoticS4.Paper.Handles.BoundaryLocalization
public import ExoticS4.Paper.Handles.BoundaryLayer
public import ExoticS4.Paper.Handles.BoundarySewing
public import ExoticS4.Lib.Homological.DGCat.BarModuleFiltration

/-!
# Handle pages: explicit relative proof obligations

The old `PolygonData` records only strictness of `J → E` and of one seam comparison.
The paper also needs the intermediate classical collars, the distinction between proper
and full boundary, and a bound over the *joint jet ring* on the punctured torus.

The structures below expose these relative statements without claiming to construct the
geometry. `PositiveComparison` replaces an assumed strictness assertion by tested double
filtrations and the graph layer estimates. It applies to `C → E` and to the pants map
`S → R_U` (X l.5525–5539). `BoundaryComparison` records exactly where the exceptional
`(1, 2)` argument is needed (X l.5587–5644). Its fields are proof obligations, not proofs
of density, local-coefficient duality, or independent-axis gauge classes.

These are dg shadows. An E₂-algebra, formal jet scheme, finite étale chart, and coherent
axis/translation action are not defined by this file. See `blueprint/sec8-9.md` for the
remaining clauses of Proposition 8.1, Lemma 8.2 and Theorem 8.5.
-/

@[expose] public section

namespace ExoticS4.Handles

variable {k : Type} [Field k] {C D : DGCat k}

/-- Tested geometric input for the positive part of Proposition 8.3, X l.5525–5539.
Both module structures, and both tests, are retained. -/
structure PositiveComparison (F : C.DGFunctor D) where
  leftLayer : C.Obj → ℕ → ℕ → C.LeftModule
  rightLayer : C.Obj → ℕ → ℕ → C.RightModule
  left_layer_bound : ∀ a p n, (leftLayer a p n).HasRelativeBound ((n : ℤ) - p)
  right_layer_bound : ∀ a p n, (rightLayer a p n).HasRelativeBound ((n : ℤ) - p)
  left_filtration : ∀ a (T : C.RightModule), T.CohGE 0 →
    GComplex.DoubleFiltered (DGCat.barTensor T (F.leftCofiber a))
      (fun p n => DGCat.barTensor T (leftLayer a (p + 1) (2 * (p + 1) + n)))
  right_filtration : ∀ a (T : C.LeftModule), T.CohGE 0 →
    GComplex.DoubleFiltered (DGCat.barTensor (F.rightCofiber a) T)
      (fun p n => DGCat.barTensor (rightLayer a (p + 1) (2 * (p + 1) + n)) T)

/-- Construct the positive comparison from the two geometric module towers.
The inner layers are identified at the actual graph indices before testing,
and the bar supplies convergence for both coefficient actions
(X l.5155–5174, 5525–5539). -/
def PositiveComparison.ofModuleFiltrations {F : C.DGFunctor D}
    (leftLayer : C.Obj → ℕ → ℕ → C.LeftModule)
    (rightLayer : C.Obj → ℕ → ℕ → C.RightModule)
    (hLeft : ∀ a p n, (leftLayer a p n).HasRelativeBound ((n : ℤ) - p))
    (hRight : ∀ a p n, (rightLayer a p n).HasRelativeBound ((n : ℤ) - p))
    (leftOuter : ∀ a, (F.leftCofiber a).Filtration)
    (rightOuter : ∀ a, (F.rightCofiber a).Filtration)
    (leftInner : ∀ a p, ((leftOuter a).layer p).Filtration)
    (rightInner : ∀ a p, ((rightOuter a).layer p).Filtration)
    (leftIndex : ∀ a p n, (leftInner a p).layer n = leftLayer a (p + 1) (2 * (p + 1) + n))
    (rightIndex : ∀ a p n, (rightInner a p).layer n = rightLayer a (p + 1) (2 * (p + 1) + n)) :
    PositiveComparison F where
  leftLayer := leftLayer
  rightLayer := rightLayer
  left_layer_bound := hLeft
  right_layer_bound := hRight
  left_filtration a T _ := by
    simpa only [leftIndex] using (leftOuter a).test_doubleFiltered (leftInner a) T
  right_filtration a T _ := by
    simpa only [rightIndex] using (rightOuter a).test_doubleFiltered (rightInner a) T

/-- Relative part of Theorem 8.5(1),(2), X l.5533–5539, from the two graph filtrations. -/
theorem PositiveComparison.strict {F : C.DGFunctor D} (P : PositiveComparison F) :
    F.IsStrict :=
  fun a => ⟨positive_left_bound (P.left_filtration a) (P.left_layer_bound a),
    positive_right_bound (P.right_filtration a) (P.right_layer_bound a)⟩

/-- The punctured-torus relative assertion of Theorem 8.5(2), X l.5470–5475.
`R` and `classical` are modules over the *joint parameter category*, not over the page.
`comparison` is the map `S → R_U` in those modules. Geometric construction, flatness of
`S` over the joint jet ring, and the connection with the vacuum algebra remain inputs. -/
structure PuncturedTorusBounds (J : DGCat k) where
  classical : J.LeftModule
  R : J.LeftModule
  comparison : classical.Hom R
  R_bound : R.HasRelativeBound 0
  cofiber_bound : (DGCat.LeftModule.cone comparison).HasRelativeBound 1
  classicalRight : J.RightModule
  RRight : J.RightModule
  comparisonRight : classicalRight.Hom RRight
  R_right_bound : RRight.HasRelativeBound 0
  cofiber_right_bound : (DGCat.RightModule.cone comparisonRight).HasRelativeBound 1

/-- The ordinary boundary extensions of Theorem 8.5(3), X l.5476–5487 and
5645–5719. The page and placed cuff maps are parameters fixed by the geometry.
The two extensions are required to realize the central bars and the comparison
under them to carry a surviving transverse gauge class in the full case. -/
structure BoundaryComparison (S R : DGCat k)
    (pants : S.DGFunctor R) {E : Finset (Fin 3) → DGCat k}
    (placed : ∀ I, (E I).DGFunctor R) where
  /-- The joint jet category on the indicated cuff set. -/
  J : Finset (Fin 3) → DGCat k
  /-- The classical collar category with the axis along the pants fiber. -/
  collar : Finset (Fin 3) → DGCat k
  /-- The classical collar category with the transverse axis. -/
  transverse : Finset (Fin 3) → DGCat k
  Sstar : Finset (Fin 3) → DGCat k
  Ssharp : Finset (Fin 3) → DGCat k
  /-- Place the joint jets in the classical pants. -/
  jetToPage : ∀ I, (J I).DGFunctor S
  /-- Place the same jets in the transverse classical collars. -/
  jetToTransverse : ∀ I, (J I).DGFunctor (transverse I)
  /-- Place the fiber-axis classical collars in the pants. -/
  collarToPage : ∀ I, (collar I).DGFunctor S
  /-- Include the fiber-axis classical collars in the full cuffs. -/
  collarToFull : ∀ I, (collar I).DGFunctor (E I)
  toStar : ∀ I, S.DGFunctor (Sstar I)
  toSharp : ∀ I, S.DGFunctor (Ssharp I)
  /-- The transverse collar action on the classical central extension. -/
  transverseToStar : ∀ I, (transverse I).DGFunctor (Sstar I)
  /-- The full collar action on the full central extension. -/
  fullToSharp : ∀ I, (E I).DGFunctor (Ssharp I)
  /-- The transverse extension is the central bar over the joint jets. -/
  starBar : ∀ I, CentralExtension (jetToPage I) (jetToTransverse I) (toStar I)
    (transverseToStar I)
  /-- The full extension is the central bar over the classical collars. -/
  sharpBar : ∀ I, CentralExtension (collarToPage I) (collarToFull I) (toSharp I) (fullToSharp I)
  starToSharp : ∀ I, (Sstar I).DGFunctor (Ssharp I)
  sharpToR : ∀ I, (Ssharp I).DGFunctor R
  star_triangle : ∀ I, (toStar I).comp (starToSharp I) = toSharp I
  pants_triangle : ∀ I, (toSharp I).comp (sharpToR I) = pants
  cuff_triangle : ∀ I, (fullToSharp I).comp (sharpToR I) = placed I
  classical : ∀ a b, (S.Hom a b).Hδ 1 = ⊥
  /-- A marked degree-one transverse gauge class survives in S# (X l.5692–5713).
  In particular the full extension cannot make every arrow an identity. -/
  transverse_gauge : ∃ a : (transverse Finset.univ).Obj,
    ∃ x ∈ ((transverse Finset.univ).Hom a a).Hδ 1,
      let f := (transverseToStar Finset.univ).comp (starToSharp Finset.univ)
      (f.map a a).mapH x ≠ 0
  toStar_strict : ∀ I, (toStar I).IsStrict
  toSharp_strict : ∀ I, (toSharp I).IsStrict
  independent_axes : ∀ I, (starToSharp I).IsStrict
  proper_boundary : ∀ I, I ≠ Finset.univ → (sharpToR I).IsStrict

/-- The full central extension has degree-one cohomology, as witnessed by the
placed transverse gauge (X l.5692–5713). -/
theorem BoundaryComparison.full_gauge {S R : DGCat k} {pants : S.DGFunctor R}
    {E : Finset (Fin 3) → DGCat k} {placed : ∀ I, (E I).DGFunctor R}
    (B : BoundaryComparison S R pants placed) :
    ∃ a : (B.Ssharp Finset.univ).Obj, ∃ x ∈ ((B.Ssharp Finset.univ).Hom a a).Hδ 1, x ≠ 0 := by
  obtain ⟨a, x, hx, hne⟩ := B.transverse_gauge
  exact ⟨_, _, GComplex.Hom.mapH_mem_Hδ _ hx, hne⟩

/-- The full-boundary first-jet open of the specified ordinary cuff arrow.
The chosen cuff may depend on the color (X l.5483–5487). -/
structure LocalizedBoundary {ι : Type} {S R : DGCat k} {pants : S.DGFunctor R}
    {E : Finset (Fin 3) → DGCat k} {placed : ∀ I, (E I).DGFunctor R}
    (B : BoundaryComparison S R pants placed) (cuff : ι → Fin 3)
    (markedJets : Fin 3 → ι → FirstJet (E Finset.univ)) where
  /-- The transverse extension on the specified first-jet open. -/
  SstarFirstJet : DGCat k
  /-- The full collar extension on the specified first-jet open. -/
  SsharpFirstJet : DGCat k
  /-- The pants algebra on the specified first-jet open. -/
  RFirstJet : DGCat k
  /-- The comparison of transverse axes on the first-jet open. -/
  axisFirstJet : SstarFirstJet.DGFunctor SsharpFirstJet
  /-- The geometric full-cuff comparison on the first-jet open. -/
  fullFirstJet : SsharpFirstJet.DGFunctor RFirstJet
  /-- The selected first jets on the ordinary transverse extension. -/
  starJets : ι → FirstJet (B.Sstar Finset.univ)
  /-- The selected first jets on the ordinary full collar extension. -/
  sharpJets : ι → FirstJet (B.Ssharp Finset.univ)
  /-- The selected first jets on the ordinary pants. -/
  pantsJets : ι → FirstJet R
  placed_source : ∀ i, (markedJets (cuff i) i).PreservedBy (sharpJets i)
    (B.fullToSharp Finset.univ)
  /-- The first-jet square for the transverse-axis comparison. -/
  axisSquare : FirstJetSquare (B.starToSharp Finset.univ) axisFirstJet starJets sharpJets
  /-- The first-jet square for the marked full-cuff comparison. -/
  fullSquare : FirstJetSquare (B.sharpToR Finset.univ) fullFirstJet sharpJets pantsJets
  sameMiddle : axisSquare.target = fullSquare.source
  /-- Localized independent-axis comparison from the transverse bar and F:5.3
  (X l.5714–5719, 8003–8014). -/
  axisStrict : axisFirstJet.IsStrict
  /-- The tested local filtrations of the localized full cofiber. -/
  filtration : FullBoundaryFiltration fullFirstJet

/-- The full-boundary part of Theorem 8.5(3) on the indicated first-jet square. -/
theorem LocalizedBoundary.strict {ι : Type} {S R : DGCat k} {pants : S.DGFunctor R}
    {E : Finset (Fin 3) → DGCat k} {placed : ∀ I, (E I).DGFunctor R}
    {B : BoundaryComparison S R pants placed} {cuff : ι → Fin 3}
    {markedJets : Fin 3 → ι → FirstJet (E Finset.univ)}
    (L : LocalizedBoundary B cuff markedJets) : L.fullFirstJet.IsStrict :=
  L.filtration.strict

/-- Once a strict comparison has been constructed, its cofiber estimate applies to every
connective right test, including tests relating the colors (X l.5488–5491). -/
theorem strict_left_test {F : C.DGFunctor D} (hF : F.IsStrict) (a : C.Obj)
    (T : C.RightModule) (hT : T.CohGE 0) :
    (DGCat.barTensor T (F.leftCofiber a)).CohGE 1 :=
  (hF a).1 T hT

/-- The reflected estimate requires the other half of strictness, X l.5714–5715. -/
theorem strict_right_test {F : C.DGFunctor D} (hF : F.IsStrict) (a : C.Obj)
    (T : C.LeftModule) (hT : T.CohGE 0) :
    (DGCat.barTensor (F.rightCofiber a) T).CohGE 1 :=
  (hF a).2 T hT

end ExoticS4.Handles
