/- The common target of the two sides of MM6 (F l.599–601, 1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM6Cuts
public import ExoticS4.Lib.Gl2.Tangle.Movie.StackUnit

/-!
# The two sides of MM6 as maps between the same complexes

After the R2 removals in ETW Lemma 4.12 (l.1900–1924) the pair `2- 1-` lies below or above
three parallel strands. Removing these strands gives two homotopy equivalences from the
complex of `1+ 2- 1- 2-` to the complex of `2- 1-`.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ExoticS4.Gl2.Tangle.Movie.MM6
open CategoryTheory ReidemeisterThree MovieTool ReidemeisterDiagram

/-- The strands of the R2 disk in the order of the boundary cuts. -/
def diskStrandLabels (front : Bool) : Bool ⊕ Unit ≃ Fin 3 where
  toFun
    | .inl b => if b then 2 else pairArc front false
    | .inr _ => pairArc front true
  invFun := pairBoundary front
  left_inv := by decide +revert
  right_inv := by decide +revert

/-- The crossingless R2 disk. -/
def diskStrandsWeb (front : Bool) : Web (Fin 3) (Bool ⊕ Unit) :=
  (((Web.smoothing true).reglue (Equiv.swap false true)).tensor
    ⟨1, Function.Embedding.refl Unit⟩).reindex (pairBoundary front)

/-- The crossingless R2 disk consists of three parallel strands. -/
theorem diskStrands_web (front : Bool) :
    (diskStrandsWeb front).relabel (diskStrandLabels front) = strandsWeb := by
  have hb (b : Bool) : ((Web.smoothing true).reglue (Equiv.swap false true)).next b = b :=
    (Web.reglue_next_out (Web.smoothing true) (Equiv.swap false true) b).trans
      (by cases b <;> rfl)
  refine Web.ext (Equiv.ext fun x => ?_) (Function.Embedding.ext fun c => ?_)
  · obtain ⟨y, rfl⟩ := (diskStrandLabels front).surjective x
    change diskStrandLabels front ((diskStrandsWeb front).next
      ((diskStrandLabels front).symm (diskStrandLabels front y))) = diskStrandLabels front y
    rw [Equiv.symm_apply_apply]
    rcases y with b | ⟨⟩
    · exact congrArg (fun b => diskStrandLabels front (.inl b)) (hb b)
    · rfl
  · cases front <;> fin_cases c <;> rfl

variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

/-- The crossingless disk and the parallel strands have the same quantum shift. -/
theorem diskStrands_object (front : Bool) :
    (⟨Bool ⊕ Unit, diskStrandsWeb front, 0 + 0⟩ : FoamCat P k (Fin 3)).relabel
      (diskStrandLabels front) = strands := by
  simp only [FoamCat.relabel, diskStrands_web, add_zero]
  rfl

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Relabel the crossingless R2 disk as three parallel strands. -/
def diskStrandsRecut (front : Bool) : CubeRecut
    ((pairDisk (P := P) (k := k) front).plug r2Strands).complex
    (Diagram.flat strands).complex where
  vertex :=
    { toFun := fun _ => ()
      invFun := fun _ => ((), ())
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  term _ := (FoamCat.WebRecut.relabel
    (⟨Bool ⊕ Unit, diskStrandsWeb front, 0 + 0⟩ : FoamCat P k (Fin 3))
      (diskStrandLabels front)).then (.identify (diskStrands_object front))
  degree _ := rfl
  edge p q := by
    have hd : ((pairDisk (P := P) (k := k) front).plug r2Strands).complex.d p q = 0 := by
      change (FoamCat.reindex (pairBoundary front)).map
        (FoamCat.tensor.map ((FoamCat.reglue (Equiv.swap false true)).map 0) _ +
          FoamCat.tensor.map _ 0) = 0
      rw [Functor.map_zero, Pairing.map_zero_left, Pairing.map_zero_right, add_zero,
        Functor.map_zero]
    have he : (Diagram.flat (strands (P := P) (k := k))).complex.d () () = 0 := rfl
    rw [hd]
    exact Limits.zero_comp.trans Limits.comp_zero.symm

/-- Remove the parallel strands left by the R2 move. -/
def targetRecut (front : Bool) : Recut
    ((pairExterior (P := P) (k := k) front).plug r2Strands) survivingPair :=
  match front with
  | true => (Recut.inContext (survivingExterior true) (Recut.cube (diskStrandsRecut true))).then
      (Recut.cube (D := survivingPair) (E := stack (.flat strands) survivingPair)
        (stackAbove survivingPair)).reverse
  | false => (Recut.inContext (survivingExterior false) (Recut.cube (diskStrandsRecut false))).then
      (Recut.cube (D := survivingPair) (E := stack survivingPair (.flat strands))
        (stackBelow survivingPair)).reverse

/-- The side of MM6 through the mixed R3 move, from `1+ 2- 1- 2-` to `2- 1-`. -/
def mixedEquivalence : Cx.HEquiv (sourceDiagram (P := P) (k := k) true).complex
    (survivingPair (P := P) (k := k)).complex :=
  mixedSide.trans (Cx.HEquiv.ofIso (targetRecut false).iso)

/-- The side of MM6 through the uniform R3 move, between the same two complexes. -/
def uniformEquivalence : Cx.HEquiv (sourceDiagram (P := P) (k := k) true).complex
    (survivingPair (P := P) (k := k)).complex :=
  ((Cx.HEquiv.ofIso sourceIso).trans uniformSide).trans (Cx.HEquiv.ofIso (targetRecut true).iso)

end ExoticS4.Gl2.Tangle.Movie.MM6
