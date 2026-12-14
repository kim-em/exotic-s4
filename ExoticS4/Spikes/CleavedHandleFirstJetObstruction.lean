module

public import ExoticS4.Paper.Handles.CleavedPolygonAssembly
public import ExoticS4.Lib.Homological.RayReduction
public import ExoticS4.Paper.PageEstimate.ResidueModule

/-!
# The first bar 03 match in the cleaved scalar comparison

The first bar 03 self circle acts on the zeroth handle layer by the coefficients
of its squared trace (X 6082–6089, 6417–6429). The first jet has bidegree
`(-2, 2)` in both scalar localizations (X 6042–6052, 6066–6074).
-/

@[expose] public noncomputable section

namespace ExoticS4.CleavedPolygonPackage

open DGCat GComplex GComplex.RayReduction Handles.MatchedArcs

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars}
  {S : VacuumSewing G K pin} (P : CleavedPolygonPackage S)

/-- With the current source of the classical handle comparison, Corollary 8.4
forces the bidegree of a first jet to vanish at the image of the classical
vacuum (X 5391–5393, 6086–6089). -/
theorem handleVacuum_Hdeg_firstJet_eq_bot :
    (P.handleAlg.Hom (P.classicalToHandle.obj ()) (P.classicalToHandle.obj ())).Hdeg
      (-2) 2 = ⊥ := by
  have ht : ((DGCat.ofAlgebra (k := k) P.SH).yoneda ()).CohGE 0 :=
    fun _ => GComplex.ofModule_cohGE P.SH
  have hb := (P.handlePositive.strict ()).2 _ ht
  have hc : (GComplex.cone (P.classicalToHandle.map () ())).CohGE 1 :=
    GComplex.CohGE.of_surjective (yonedaAug (P.classicalToHandle.rightCofiber ()) ())
      (yonedaAug_quasiIso _ _).2 hb
  exact Hdeg_target_eq_bot_of_cone (P.classicalToHandle.map () ())
    (GComplex.ofModule_Hdeg_eq_bot P.SH (by decide)) (Hdeg_eq_bot_of_CohGE hc (by decide))

variable (final : Bool)

/-- The cohomology class of the first squared-trace jet of the first bar 03
self circle in the ordinary or final matched scalar module (X 6088–6089,
6132–6136, 6426–6429). -/
def firstHandleMatchClass :
    ((cableScalarModule P.matchedActive P.cableOrdinaryTests P.matchedTests final).obj ()).H :=
  let tests := cableTests P.cableOrdinaryTests P.matchedTests
  cableScalarClass P.matchedActive P.cableOrdinaryTests P.matchedTests final
    ((presentation P.matchedActive tests final).read (squaredReading P.matchedActive 0) 1)

/-- The first handle match has a nonzero class in both scalar localizations.
The ordinary case uses `orderZeroDomain` and the specified exterior minor.
The final case uses the same domain input and inverts that coefficient
(X 6090–6098, 6111–6116, 6169–6177). -/
theorem firstHandleMatchClass_ne_zero : P.firstHandleMatchClass final ≠ 0 := by
  apply (cableScalarClass_injective _ _ _ _).ne
  rw [handleCoeff_eq_polygon]
  cases final with
  | false => exact polygonCoeff_one_ne_zero _ _ P.exteriorMinor_mem 0
  | true =>
      let := cableRing_true_isDomain _ _ _ P.exteriorMinor_mem
      exact (firstJet_unit _ _ 0).ne_zero

/-- The first handle match class is homogeneous in bidegree `(-2, 2)`
before and after localization (X 6042–6052, 6426–6429). -/
theorem firstHandleMatchClass_mem_Hdeg : P.firstHandleMatchClass final ∈
    ((cableScalarModule P.matchedActive P.cableOrdinaryTests P.matchedTests final).obj ()).Hdeg
      (-2) 2 := by
  apply GComplex.cls_mem_Hdeg _ rfl
  exact ArcPresentation.read_mem_homogeneousPart
    (cableChart P.matchedActive P.cableOrdinaryTests P.matchedTests final)
    (squaredReading P.matchedActive 0) 1

/-- At the image of the classical handle vacuum, a bigraded comparison cannot
carry a first jet to the first bar 03 match class of either cleaved scalar
model (X 6417–6432, 6439–6444). -/
theorem firstHandleMatchClass_not_mem_handle_image
    (f : GComplex.Hom (P.handleAlg.Hom (P.classicalToHandle.obj ()) (P.classicalToHandle.obj ()))
      ((cableScalarModule P.matchedActive P.cableOrdinaryTests P.matchedTests final).obj ())) :
    P.firstHandleMatchClass final ∉ Submodule.map f.mapH
      ((P.handleAlg.Hom (P.classicalToHandle.obj ()) (P.classicalToHandle.obj ())).Hdeg
        (-2) 2) := by
  rw [P.handleVacuum_Hdeg_firstJet_eq_bot, Submodule.map_bot, Submodule.mem_bot]
  exact P.firstHandleMatchClass_ne_zero final

end ExoticS4.CleavedPolygonPackage
