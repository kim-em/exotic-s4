/- Complete matrix tests on the computed bent R2 reductions (F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Bent

/-!
# Comparing the actual bent reductions by both pigment entries

PR #256 computes four bent-bigon contractions to `curlStrand`. The base strand
has exactly two admissible states. Boundary support makes every endomorphism
diagonal on these states, so testing both entries detects equality. This gives
a homotopy comparison without an unproved integral rank-one Hom theorem.

This does not identify different overlapping event placements. In particular,
no same-site round trip below is asserted to be MM7 or MM9. Once those clips
have been constructed, their two reduced entries are explicit proof obligations.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.MovieTool.Bent
open CategoryTheory
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The only admissible strand states are the two constant pigment assignments. -/
theorem strand_adm_iff (σ : Bool → Bool) :
    (FoamCat.curlStrand (P := P) (k := k)).web.Adm σ ↔ σ false = σ true := by
  simp [FoamCat.curlStrand, FoamCat.reindex, FoamCat.swapArcs, FoamCat.curlEmb,
    Web.reindex, Web.Adm]

/-- Admissibility fixes both arc colours from the retained outgoing cut. -/
theorem strand_state_const {σ : Bool → Bool}
    (hσ : (FoamCat.curlStrand (P := P) (k := k)).web.Adm σ) :
    σ = fun _ => σ false :=
  funext (Bool.rec rfl ((strand_adm_iff σ).mp hσ).symm)

/-- A nonzero strand entry has the same constant pigment on source and target. -/
theorem strand_nonzero_states
    (f : FoamCat.curlStrand (P := P) (k := k) ⟶ FoamCat.curlStrand)
    (σ τ : Bool → Bool) (h : f.val σ τ ≠ 0) :
    σ = (fun _ => σ false) ∧ τ = (fun _ => σ false) :=
  ⟨strand_state_const (f.property.supported σ τ h).1,
    (strand_state_const (f.property.supported σ τ h).2.1).trans
      (congrArg (fun s => fun _ : Bool => s)
        (show σ false = τ false from
          congrFun (f.property.supported σ τ h).2.2.1 ()).symm)⟩

/-- Both diagonal pigment entries determine the actual generated strand foam. -/
theorem strand_hom_ext
    {f g : FoamCat.curlStrand (P := P) (k := k) ⟶ FoamCat.curlStrand}
    (h : ∀ s : Bool, f.val (fun _ => s) (fun _ => s) =
      g.val (fun _ => s) (fun _ => s)) : f = g := by
  apply sub_eq_zero.mp
  apply FoamCat.hom_ext
  ext σ τ
  by_contra hne
  obtain ⟨hσ, hτ⟩ := strand_nonzero_states (f - g) σ τ hne
  exact hne ((congrArg₂ (fun u v => (f - g).val u v) hσ hτ).trans
    (sub_eq_zero.mpr (h (σ false))))

/-- The two diagonal entries of the computed one-term strand model. -/
def strandCoefficient
    (φ : Cx.single (FoamCat.curlStrand (P := P) (k := k)) 0 ⟶
      Cx.single FoamCat.curlStrand 0) (s : Bool) : R :=
  FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s) φ

/-- Testing both pigments determines the whole chain map in the reduced model. -/
theorem strand_map_ext
    {φ ψ : Cx.single (FoamCat.curlStrand (P := P) (k := k)) 0 ⟶
      Cx.single FoamCat.curlStrand 0}
    (h : ∀ s, strandCoefficient φ s = strandCoefficient ψ s) : φ = ψ :=
  Cx.single_entry_ext (strand_hom_ext h)

/-- The test is automatically invariant under homotopy after this cancellation. -/
theorem strandCoefficient_homotopic
    {φ ψ : Cx.single (FoamCat.curlStrand (P := P) (k := k)) 0 ⟶
      Cx.single FoamCat.curlStrand 0}
    (h : Cx.Homotopic φ ψ) (s : Bool) :
    strandCoefficient φ s = strandCoefficient ψ s :=
  congrArg (fun f => strandCoefficient f s) (Cx.single_homotopic_eq h)

/-- Read one entry after the explicit cap/cup cancellation of both bent endpoints. -/
def reducedCoefficient (parallel b parallel' b' : Bool)
    (φ : (bigon (P := P) (k := k) parallel b).complex ⟶
      (bigon parallel' b').complex) (s : Bool) : R :=
  strandCoefficient ((homReduction parallel b parallel' b').bend φ) s

/-- Both reduced entries suffice to compare maps between any of the four actual
bent bigons. This uses their computed reductions, with no base-Hom parameter. -/
theorem compare {parallel b parallel' b' : Bool}
    {φ ψ : (bigon (P := P) (k := k) parallel b).complex ⟶
      (bigon parallel' b').complex}
    (h : ∀ s, reducedCoefficient parallel b parallel' b' φ s =
      reducedCoefficient parallel b parallel' b' ψ s) : Cx.Homotopic φ ψ :=
  (homReduction parallel b parallel' b').reflect (.of_eq (strand_map_ext h))

/-- Both tested entries descend to the homotopy classes of the original maps. -/
theorem reducedCoefficient_homotopic {parallel b parallel' b' : Bool}
    {φ ψ : (bigon (P := P) (k := k) parallel b).complex ⟶
      (bigon parallel' b').complex} (h : Cx.Homotopic φ ψ) (s : Bool) :
    reducedCoefficient parallel b parallel' b' φ s =
      reducedCoefficient parallel b parallel' b' ψ s :=
  strandCoefficient_homotopic
    ((h.comp_left (toCommonStrand parallel' b').hom).comp_right
      (toCommonStrand parallel b).inv) s

/-- This is a complete homotopy test on these four presented endpoints. -/
theorem homotopic_iff {parallel b parallel' b' : Bool}
    {φ ψ : (bigon (P := P) (k := k) parallel b).complex ⟶
      (bigon parallel' b').complex} : Cx.Homotopic φ ψ ↔
      ∀ s, reducedCoefficient parallel b parallel' b' φ s =
        reducedCoefficient parallel b parallel' b' ψ s :=
  ⟨fun h s => reducedCoefficient_homotopic h s, compare⟩

/-- The stationary clip has reduced coefficient +1 for each pigment. -/
theorem reducedCoefficient_identity (parallel b s : Bool) :
    reducedCoefficient parallel b parallel b
      (𝟙 (bigon (P := P) (k := k) parallel b).complex) s = 1 := by
  simpa only [reducedCoefficient, strandCoefficient, homReduction,
    Cx.LocalHomReduction.ofHEquivs, Category.id_comp] using
      cancellation_coefficient (P := P) (k := k) parallel b s

/-- A concrete loop on a bent endpoint is the identity if both reduced entries
are +1. Constructing that loop from actual distinct movie sites is still required. -/
theorem compare_identity_one {parallel b : Bool}
    {φ : (bigon (P := P) (k := k) parallel b).complex ⟶
      (bigon parallel b).complex}
    (h : ∀ s, reducedCoefficient parallel b parallel b φ s = 1) :
    Cx.Homotopic φ (𝟙 (bigon parallel b).complex) :=
  compare (fun s => (h s).trans (reducedCoefficient_identity parallel b s).symm)

/-- The coefficient comparison extends through every presented exterior. -/
theorem compare_inContext {parallel b parallel' b' : Bool} {C : Type}
    (H : DiagramContext P k Unit C)
    {φ ψ : (bigon (P := P) (k := k) parallel b).complex ⟶
      (bigon parallel' b').complex}
    (h : ∀ s, reducedCoefficient parallel b parallel' b' φ s =
      reducedCoefficient parallel b parallel' b' ψ s) :
    Cx.Homotopic (H.map φ) (H.map ψ) :=
  H.map_homotopic (compare h)

end ExoticS4.Gl2.Tangle.MovieTool.Bent
