/- Explicit two-sided turnback endpoints (F l.1272–1283; Bar-Natan §8.3). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Placement
public import ExoticS4.Lib.Gl2.Tangle.Movie.Coefficient
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reduction
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.Two

/-!
# Two concrete bent R2 presentations

Closing either of the two external cuts turns the R2 matching into a single strand.
We specify both embeddings, all four-arc resolution endpoints, and the relabelling
cylinder relating the two surviving strand presentations. Both R2 alignments have
computed contractions to the same single strand. These are building blocks for
MM7/MM9/MM14/MM15, not identifications of their different local event placements.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.MovieTool.Bent
open CategoryTheory Equiv
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- Retain the indicated cut and turn the other two ends into a cup/cap exterior. -/
def cut (b : Bool) : Unit ↪ Bool := ⟨fun _ => b, fun _ _ _ => rfl⟩

/-- The actual four-arc flat endpoint of any bent bigon resolution. -/
def resolution (b s t : Bool) : Web Unit (Bool ⊕ Bool) :=
  (Web.bigonResolution s t).reindex (cut b)

/-- The two choices really retain different external arcs of the common four-arc model. -/
theorem resolution_out (b s t : Bool) :
    (resolution b s t).out () = bif b then .inr true else .inl true :=
  Web.bigonResolution_out s t b

/-- Closing the right cut imposes the right-hand turnback colour equation. -/
theorem resolution_left_adm (s t : Bool) (σ : Bool ⊕ Bool → Bool) :
    (resolution false s t).Adm σ ↔
      (σ (.inr t) = σ (.inl false) ∧ σ (.inl (!s)) = σ (.inr false)) ∧
      σ (.inr (!t)) = σ (.inr true) := by
  simp [resolution, Web.reindex_adm, Web.bigonResolution_adm, cut,
    Web.bdIn, Web.bdOut, Web.bigonResolution_next, Web.bigonResolution_out]

/-- Closing the left cut imposes the other turnback equation on the same arc labels. -/
theorem resolution_right_adm (s t : Bool) (σ : Bool ⊕ Bool → Bool) :
    (resolution true s t).Adm σ ↔
      (σ (.inr t) = σ (.inl false) ∧ σ (.inl (!s)) = σ (.inr false)) ∧
      σ (.inl s) = σ (.inl true) := by
  simp [resolution, Web.reindex_adm, Web.bigonResolution_adm, cut,
    Web.bdIn, Web.bdOut, Web.bigonResolution_next, Web.bigonResolution_out]

/-- A specific turnback exterior, with no unspecified permutation or embedding. -/
def exterior (b : Bool) : DiagramContext P k Bool Unit := .close (cut b) .hole

/-- The surviving strand presentation for the chosen turnback. -/
def strand (b : Bool) : FoamCat P k Unit := (FoamCat.reindex (cut b)).obj FoamCat.swapArcs

/-- The chosen bent two-crossing endpoint, for either alignment of R2. -/
def bigon (parallel b : Bool) : Diagram P k Unit :=
  (exterior b).plug (if parallel then ReidemeisterDiagram.parallelBigon
    else ReidemeisterDiagram.antiparallelBigon)

/-- Every vertex of the actual bent antiparallel cube has the displayed turnback web. -/
theorem antiparallel_vertex (b i j : Bool) :
    (bigon (P := P) (k := k) false b).complex.X.X (i, j) =
      ⟨Bool ⊕ Bool, resolution b i j,
        (bif i then 0 else -1) + (bif j then 1 else 0)⟩ :=
  congrArg (FoamCat.reindex (cut b)).obj (FoamCat.antiparallel_resolution_obj i j)

/-- The parallel cube uses the opposite two smoothing indices on these same arc labels. -/
theorem parallel_vertex (b i j : Bool) :
    (bigon (P := P) (k := k) true b).complex.X.X (i, j) =
      ⟨Bool ⊕ Bool, resolution b (!i) (!j),
        (bif i then 0 else -1) + (bif j then 1 else 0)⟩ :=
  congrArg (FoamCat.reindex (cut b)).obj (FoamCat.parallel_resolution_obj i j)

/-- Relabelling the two arcs identifies the other surviving turnback with `curlStrand`. -/
theorem rightStrand_web :
    (strand (P := P) (k := k) true).web.relabel (swap false true) = FoamCat.curlStrand.web :=
  Web.ext (Equiv.ext (fun b => by cases b <;> rfl))
    (Function.Embedding.ext (fun ⟨⟩ => rfl))

/-- Both turnback matchings have an explicit cylinder to the same strand endpoint. -/
def strandIso : (b : Bool) → strand (P := P) (k := k) b ≅ FoamCat.curlStrand
  | false => Iso.refl _
  | true => (FoamCat.relabelIso (strand true) (swap false true)).trans
      (eqToIso (congrArg (fun W : Web Unit Bool =>
        (⟨Bool, W, (0 : ℤ)⟩ : FoamCat P k Unit)) rightStrand_web))

/-- The actual local cap/cup contraction, selected by alignment. -/
def localEquiv : (parallel : Bool) →
    Cx.HEquiv (if parallel then ReidemeisterDiagram.parallelBigon
      else ReidemeisterDiagram.antiparallelBigon).complex
      (Cx.single (FoamCat.swapArcs (P := P) (k := k)) 0)
  | false => FoamCat.antiparallelEquiv
  | true => FoamCat.parallelEquiv

/-- Contract either bent R2 endpoint, with its own specified retained cut. -/
def toStrand (parallel b : Bool) :
    Cx.HEquiv (bigon (P := P) (k := k) parallel b).complex (Cx.single (strand b) 0) :=
  ((localEquiv parallel).map (FoamCat.reindex (cut b))).trans
    (Cx.HEquiv.ofIso (eqToIso (Cx.map_single (FoamCat.reindex (cut b)) _ 0)))

/-- All four bent R2 endpoints contract to one exact single-term complex, with no
endpoint isomorphism supplied by the caller. Both maps and both homotopies are explicit. -/
def toCommonStrand (parallel b : Bool) :
    Cx.HEquiv (bigon (P := P) (k := k) parallel b).complex
      (Cx.single (FoamCat.curlStrand (P := P) (k := k)) 0) :=
  (toStrand parallel b).trans (Cx.HEquiv.ofIso (Cx.singleIso (strandIso b) 0))

/-- Maps between any two bent bigon endpoints reduce to maps of the same strand. -/
def homReduction (parallel b parallel' b' : Bool) :
    Cx.LocalHomReduction (bigon (P := P) (k := k) parallel b).complex
      (bigon parallel' b').complex (Cx.single FoamCat.curlStrand 0)
      (Cx.single FoamCat.curlStrand 0) :=
  Cx.LocalHomReduction.ofHEquivs (toCommonStrand parallel b) (toCommonStrand parallel' b')

/-- Both constant-pigment entries of the common-strand inverse cancellation are +1.
This is a same-site round trip, not the missing coefficient test for MM7 or MM9. -/
theorem cancellation_coefficient (parallel b s : Bool) :
    FoamCat.movieCoefficient () () (fun _ => s) (fun _ => s)
      ((toCommonStrand (P := P) (k := k) parallel b).inv ≫
        (toCommonStrand parallel b).hom) = 1 :=
  (FoamCat.movieCoefficient_homotopic (toCommonStrand parallel b).inv_hom () ()
    (fun _ => s) (fun _ => s) (fun _ => rfl) (fun _ => rfl)).trans
      (FoamCat.movieCoefficient_identity FoamCat.curlStrand 0 _ (fun _ _ => rfl))

end ExoticS4.Gl2.Tangle.MovieTool.Bent
