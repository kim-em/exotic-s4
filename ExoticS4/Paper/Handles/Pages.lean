/-
Paper X, Theorem 8.5: relative content of the handle-page comparisons.
-/
module

public import ExoticS4.Paper.Handles.Relative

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

/-- The precise remaining strictness obligations in Theorem 8.5(3), X l.5476–5487.
The full-boundary conclusion is only asserted for the separately localized map. In
particular this interface never asserts unlocalized full-boundary strictness.

`Sstar`, `Ssharp` and `R` stand for the displayed central extensions and the pants algebra;
the central two-sided-bar formulas and their commuting triangles are still to construct. -/
structure BoundaryComparison (S : DGCat k) where
  Sstar : Finset (Fin 3) → DGCat k
  Ssharp : Finset (Fin 3) → DGCat k
  R : DGCat k
  toStar : ∀ I, S.DGFunctor (Sstar I)
  toSharp : ∀ I, S.DGFunctor (Ssharp I)
  starToSharp : ∀ I, (Sstar I).DGFunctor (Ssharp I)
  sharpToR : ∀ I, (Ssharp I).DGFunctor R
  toStar_strict : ∀ I, (toStar I).IsStrict
  toSharp_strict : ∀ I, (toSharp I).IsStrict
  independent_axes : ∀ I, (starToSharp I).IsStrict
  proper_boundary : ∀ I, I ≠ Finset.univ → (sharpToR I).IsStrict
  /-- Source and target after inverting a first jet on one cuff per color. This is
  separate data: ordinary-trace localization alone does not meet the hypothesis. -/
  SsharpFirstJet : DGCat k
  RFirstJet : DGCat k
  fullFirstJet : SsharpFirstJet.DGFunctor RFirstJet
  full_boundary : fullFirstJet.IsStrict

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
