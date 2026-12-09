/- The front and back RII maps at matched resolutions (MWW Lemmas 3.10 and 3.11). -/
module

public import ExoticS4.Lib.Gl2.Tangle.MirrorMatch
public import ExoticS4.Lib.Gl2.Tangle.Movie.StackInverse
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R2Sign

/-!
# The front and back RII maps

The front bigon has a positive crossing followed by a negative one. The back bigon is its mirror
image, with the signs exchanged and the same order of the crossings. The two RII insertions agree at
the parallel resolution and differ by minus one at the two turnbacks. The same holds for the two
removals. All other components vanish.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory Diagram ReidemeisterDiagram ReidemeisterThree FoamCat.RII.Parallel

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- The RII equivalence of the back bigon. -/
def backBigonEquiv : Cx.HEquiv (parallelBigon (P := P) (k := k)).mirror.complex
    (r2Strands (P := P) (k := k)).mirror.complex := mirrorEquiv bigonEquiv

omit [Invertible (2 : R)] in
private theorem turnbackSign_sq (p : Bool × Bool) :
    (turnbackSign p : R) * turnbackSign p = 1 := by
  unfold turnbackSign
  split_ifs <;> ring

/-- The resolution of the bigon in the hole of an exterior. -/
def bigonState {D : Type} (H : DiagramContext P k Bool D) (i : (H.plug parallelBigon).complex.X.ι) :
    Bool × Bool := H.localState parallelBigon i

variable {D : Type} {H H' : DiagramContext P k Bool D}

/-- **MWW Lemma 3.11** (lines 586–601) for the removal of one bigon. In matched exteriors the
entries of the front and back maps differ by minus one at the two turnbacks. -/
theorem placed_removal (h : H.Match H') (i : (H.plug parallelBigon).complex.X.ι)
    (j : (H.plug r2Strands).complex.X.ι) (σ τ) :
    ((H.map (X := parallelBigon (P := P) (k := k)) (Y := r2Strands) bigonEquiv.hom).f i j).val
        (σ ∘ ((h.plug parallelBigon.mirrorMatch).web i).arc)
        (τ ∘ ((h.plug r2Strands.mirrorMatch).web j).arc) =
      turnbackSign (bigonState H i) * ((H'.map backBigonEquiv.hom).f
        ((h.plug parallelBigon.mirrorMatch).index i)
        ((h.plug r2Strands.mirrorMatch).index j)).val σ τ := by
  refine h.map_entry _ _ _ _ _ i j (fun σ τ => ?_) σ τ
  generalize hl : H.localState r2Strands j = l
  have e := mirrorEquiv_match (bigonEquiv (P := P) (k := k)) (H.localState parallelBigon i) l σ τ
  refine Eq.trans ?_ (congrArg (turnbackSign (bigonState H i) * ·) e).symm
  have f := congrFun₂ (inclusion_val (P := P) (k := k) (H.localState parallelBigon i))
    (τ ∘ (r2Strands.mirrorMatch.web l).arc)
    (σ ∘ (parallelBigon.mirrorMatch.web (H.localState parallelBigon i)).arc)
  refine Eq.trans ?_ (congrArg (turnbackSign (bigonState H i) * ·) f).symm
  refine Eq.trans ?_ (mul_assoc _ _ _)
  exact ((congrArg (· * _) (turnbackSign_sq _)).trans (one_mul _)).symm

/-- **MWW Lemma 3.11** (lines 586–601) for the insertion of one bigon. -/
theorem placed_insertion (h : H.Match H') (i : (H.plug r2Strands).complex.X.ι)
    (j : (H.plug parallelBigon).complex.X.ι) (σ τ) :
    ((H.map (X := r2Strands (P := P) (k := k)) (Y := parallelBigon) bigonEquiv.inv).f i j).val
        (σ ∘ ((h.plug r2Strands.mirrorMatch).web i).arc)
        (τ ∘ ((h.plug parallelBigon.mirrorMatch).web j).arc) =
      turnbackSign (bigonState H j) * ((H'.map backBigonEquiv.inv).f
        ((h.plug r2Strands.mirrorMatch).index i)
        ((h.plug parallelBigon.mirrorMatch).index j)).val σ τ := by
  have hs : (mirrorEquiv (bigonEquiv (P := P) (k := k)).symm).hom = backBigonEquiv.inv :=
    (Category.assoc _ _ _).symm
  refine h.map_entry _ _ _ _ _ i j (fun σ τ => ?_) σ τ
  generalize hl : H.localState r2Strands i = l
  have e := mirrorEquiv_match (bigonEquiv (P := P) (k := k)).symm l
    (H.localState parallelBigon j) σ τ
  rw [hs] at e
  refine Eq.trans ?_ (congrArg (turnbackSign (bigonState H j) * ·) e).symm
  exact congrFun₂ (inclusion_val (P := P) (k := k) (H.localState parallelBigon j))
    (σ ∘ (r2Strands.mirrorMatch.web l).arc)
    (τ ∘ (parallelBigon.mirrorMatch.web (H.localState parallelBigon j)).arc)

end ExoticS4.Gl2.Tangle.SweepAround
