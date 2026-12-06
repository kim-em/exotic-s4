/-
Carter–Saito MM4: R2 removal/insertion (F l.1272–1283).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Cancellation
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM3
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Two

/-!
# MM4: the bigon-side R2 round trip

Bar-Natan Figure 11 and Section 8.3 (`mmA-bn.txt` l.1695–1699,
1857–1860). The two clips start on the bigon, unlike MM3. The homotopy
must compare the *named* projection/inclusion maps of PR #190, rather
than unrelated witnesses of an R2 existence theorem. PR #194 supplies
the negative cap/cup contraction used here. For parallel R2, PR #207
supplies the named matrices together with their explicit equivalence. The full
oriented/geometric template family and local Hom bound remain separate obligations.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.Movie.MM4
open CategoryTheory ReidemeisterDiagram
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Remove the actual antiparallel bigon and insert it again. -/
def antiparallel : Movie (ReidemeisterEvent (P := P) (k := k))
    antiparallelBigon antiparallelBigon :=
  .then (.event .r2AntiparallelRemove) (.event .r2AntiparallelInsert)

/-- The stationary clip on the same four-vertex bigon complex. -/
def stationary : Movie (ReidemeisterEvent (P := P) (k := k))
    antiparallelBigon antiparallelBigon := .identity antiparallelBigon

/-- Negative cap and cup entries on the original, unexpanded crossing cube. -/
def contractionMatrix :
    (antiparallelBigon (P := P) (k := k)).complex.X ⟶ antiparallelBigon.complex.X :=
  fun p => match p with
  | (true, false) => fun | (false, false) => -FoamCat.RII.beta | _ => 0
  | (true, true) => fun | (true, false) => -FoamCat.RII.gamma | _ => 0
  | _ => fun _ => 0

/-- The concrete MM4 contraction has homological degree minus one. -/
theorem contractionMatrix_degree :
    IsHomog (antiparallelBigon (P := P) (k := k)).complex.deg
      antiparallelBigon.complex.deg (-1) contractionMatrix := by
  rintro ⟨(_ | _), (_ | _)⟩ ⟨(_ | _), (_ | _)⟩ h <;>
    first | rfl | exact (h rfl).elim

/-- PR #194's explicit contraction uses exactly PR #190's movie projection. -/
theorem equiv_hom : (FoamCat.antiparallelEquiv (P := P) (k := k)).hom =
    FoamCat.RII.antiparallelProjection := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun p q => ?_
  rcases p with ⟨(_ | _), (_ | _)⟩ <;> cases q
  all_goals simp only [FoamCat.antiparallelEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso,
    Cx.FourCube.extractIso, Cx.FourCube.toHom, Cx.comp_f, Mat_.comp_apply,
    Cx.RIIDiamond.equiv, Cx.RIIDiamond.projection, Cx.singleIso, Cx.singleMap,
    Cx.single, Cx.FourCube.obj, Cx.FourCube.normal, Cx.FourCube.source,
    Cx.FourCube.target, Cx.RIIDiamond.obj, Cx.RIIDiamond.singleObj, Cx.RIIDiamond.complex,
    Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool,
    Cx.FourCube.toMatrix, Cx.RIIDiamond.projectionMatrix,
    FoamCat.RII.antiparallelProjection, Limits.zero_comp, Limits.comp_zero,
    Category.id_comp, zero_add, add_zero, Iso.symm_hom,
    Preadditive.neg_comp]
  exact Category.id_comp _

/-- The inverse of PR #194's contraction is exactly the named R2 movie inclusion. -/
theorem equiv_inv : (FoamCat.antiparallelEquiv (P := P) (k := k)).inv =
    FoamCat.RII.antiparallelInclusion := by
  apply Cx.hom_ext
  refine Mat_.hom_ext _ _ fun p q => ?_
  cases p
  rcases q with ⟨(_ | _), (_ | _)⟩
  all_goals simp only [FoamCat.antiparallelEquiv, Cx.HEquiv.trans, Cx.HEquiv.ofIso,
    Cx.FourCube.extractIso, Cx.FourCube.fromHom, Cx.comp_f, Mat_.comp_apply,
    Cx.RIIDiamond.equiv, Cx.RIIDiamond.inclusion, Cx.singleIso, Cx.singleMap,
    Cx.single, Cx.FourCube.obj, Cx.FourCube.normal, Cx.FourCube.source,
    Cx.FourCube.target, Cx.RIIDiamond.obj, Cx.RIIDiamond.singleObj, Cx.RIIDiamond.complex,
    Fintype.sum_unique, Fintype.sum_prod_type, Fintype.sum_bool,
    Cx.FourCube.fromMatrix, Cx.RIIDiamond.inclusionMatrix,
    FoamCat.RII.antiparallelInclusion, Limits.zero_comp, Limits.comp_zero,
    Category.id_comp, zero_add, add_zero, Iso.symm_inv,
    Preadditive.comp_neg]
  all_goals erw [Category.comp_id]
  simp only [Preadditive.comp_neg]

/-- The actual antiparallel MM4 clip is homotopic to positive identity. -/
theorem antiparallel_comparison :
    Cx.Homotopic ((antiparallel (P := P) (k := k)).map ReidemeisterEvent.map)
      (stationary.map ReidemeisterEvent.map) := by
  simpa only [equiv_hom, equiv_inv, antiparallel, stationary, Movie.map,
    ReidemeisterEvent.map, antiparallelBigon, Diagram.compose, Diagram.complex,
    FoamCat.bigon, FoamCat.compose, FoamCat.posCrossing₀, FoamCat.negCrossing₀] using
    (FoamCat.antiparallelEquiv (P := P) (k := k)).hom_inv

/-- Cancel the bigon on both ends by the explicit PR #194 equivalence. -/
def reduction : Cx.LocalHomReduction
    (antiparallelBigon (P := P) (k := k)).complex antiparallelBigon.complex
    (Cx.single FoamCat.swapArcs 0) (Cx.single FoamCat.swapArcs 0) :=
  .ofHEquivs FoamCat.antiparallelEquiv FoamCat.antiparallelEquiv

/-- The antiparallel MM4 homotopy extends through every presented exterior. -/
theorem antiparallel_inContext {C : Type} (H : DiagramContext P k Bool C) :
    Cx.Homotopic ((Movie.inContext H antiparallel).map ReidemeisterEvent.map)
      ((Movie.inContext H stationary).map ReidemeisterEvent.map) :=
  Movie.inContext_homotopic ReidemeisterEvent.map H antiparallel stationary
    antiparallel_comparison

/-- The reduced bigon-side round trip has coefficient positive one. -/
theorem antiparallel_coefficient :
    FoamCat.singleCoefficient (FoamCat.swapArcs (P := P) (k := k)) (fun _ => false)
      (reduction.bend (antiparallel.map ReidemeisterEvent.map)) = 1 := by
  simpa only [reduction, Cx.LocalHomReduction.ofHEquivs, antiparallel, Movie.map,
    ReidemeisterEvent.map, equiv_hom, equiv_inv] using
    (FoamCat.reduced_roundTrip_coefficient (FoamCat.swapArcs (P := P) (k := k))
      (fun _ => false) (fun _ _ => rfl) FoamCat.antiparallelEquiv)

/-- The stationary antiparallel clip has coefficient `+1` under the same reduction. -/
theorem stationary_coefficient :
    FoamCat.singleCoefficient (FoamCat.swapArcs (P := P) (k := k)) (fun _ => false)
      (reduction.bend (stationary.map ReidemeisterEvent.map)) = 1 :=
  FoamCat.reduced_identity_coefficient _ _ (fun _ _ => rfl) FoamCat.antiparallelEquiv

/-- The tested reduced MM4 coefficient is nonzero over a nontrivial ring. -/
theorem antiparallel_coefficient_ne_zero [Nontrivial R] :
    FoamCat.singleCoefficient (FoamCat.swapArcs (P := P) (k := k)) (fun _ => false)
      (reduction.bend (antiparallel.map ReidemeisterEvent.map)) ≠ 0 :=
  fun h => one_ne_zero (antiparallel_coefficient.symm.trans h)

/-- The remaining rank-one Hom and scalar-functional target after bigon cancellation. -/
def CertificateTarget : Prop :=
  FoamCat.CrossinglessCertificateTarget (FoamCat.swapArcs (P := P) (k := k))

/-- Remove the actual parallel bigon and insert it again (F l.1272–1283). -/
def parallel : Movie (ReidemeisterEvent (P := P) (k := k))
    parallelBigon parallelBigon :=
  .then (.event .r2ParallelRemove) (.event .r2ParallelInsert)

/-- The stationary clip on the same parallel four-vertex bigon. -/
def parallelIdentity : Movie (ReidemeisterEvent (P := P) (k := k))
    parallelBigon parallelBigon := .identity parallelBigon

/-- Cancel both parallel bigon endpoints by the equivalence with the named maps. -/
def parallelReduction : Cx.LocalHomReduction
    (parallelBigon (P := P) (k := k)).complex parallelBigon.complex
    (Cx.single FoamCat.swapArcs 0) (Cx.single FoamCat.swapArcs 0) :=
  .ofHEquivs FoamCat.RII.Parallel.equiv FoamCat.RII.Parallel.equiv

/-- The actual parallel MM4 clip is homotopic to positive identity. -/
theorem parallel_comparison :
    Cx.Homotopic ((parallel (P := P) (k := k)).map ReidemeisterEvent.map)
      (parallelIdentity.map ReidemeisterEvent.map) :=
  FoamCat.RII.Parallel.projection_inclusion

/-- Parallel MM4 extends through every presented exterior. -/
theorem parallel_inContext {C : Type} (H : DiagramContext P k Bool C) :
    Cx.Homotopic ((Movie.inContext H parallel).map ReidemeisterEvent.map)
      ((Movie.inContext H parallelIdentity).map ReidemeisterEvent.map) :=
  Movie.inContext_homotopic ReidemeisterEvent.map H parallel parallelIdentity
    parallel_comparison

/-- The actual reduced parallel MM4 coefficient is positive one. -/
theorem parallel_coefficient :
    FoamCat.singleCoefficient (FoamCat.swapArcs (P := P) (k := k)) (fun _ => false)
      (parallelReduction.bend (parallel.map ReidemeisterEvent.map)) = 1 :=
  FoamCat.reduced_roundTrip_coefficient (FoamCat.swapArcs (P := P) (k := k))
    (fun _ => false) (fun _ _ => rfl) FoamCat.RII.Parallel.equiv

/-- The stationary parallel clip has reduced coefficient `+1` as well. -/
theorem parallelIdentity_coefficient :
    FoamCat.singleCoefficient (FoamCat.swapArcs (P := P) (k := k)) (fun _ => false)
      (parallelReduction.bend (parallelIdentity.map ReidemeisterEvent.map)) = 1 :=
  FoamCat.reduced_identity_coefficient _ _ (fun _ _ => rfl) FoamCat.RII.Parallel.equiv

/-- The reduced parallel MM4 coefficient is nonzero over a nontrivial ring. -/
theorem parallel_coefficient_ne_zero [Nontrivial R] :
    FoamCat.singleCoefficient (FoamCat.swapArcs (P := P) (k := k)) (fun _ => false)
      (parallelReduction.bend (parallel.map ReidemeisterEvent.map)) ≠ 0 :=
  fun h => one_ne_zero (parallel_coefficient.symm.trans h)

end ExoticS4.Gl2.Tangle.Movie.MM4
