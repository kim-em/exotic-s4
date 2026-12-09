/- The filtered RIII maps of the sweep. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedR3Events
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.BraidSweep
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.ParallelEntry
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3MixedSupport
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3NegativeSupport

/-!
# The filtered RIII maps of the sweep

The RIII maps of the braid-like moves have filtered representatives (MWW Lemma 3.12), and all of
them are the identity at the parallel resolution. So the front and back maps satisfy the hypotheses
of MWW Proposition 3.13.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory ReidemeisterThree MovieTool ReidemeisterEvent
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type} [CommRing k] [Algebra k R]
  [Invertible (2 : R)]

/-- The RIII equivalence from `121` to `212`. The external crossings have the sign `s` and the
internal one the sign `r`. -/
def sweepEquiv (s r : Bool) : Cx.HEquiv (signedWord (P := P) (k := k) true r s s).complex
    (signedWord false s s r).complex := (r3SignedForward r s s (.inr rfl)).timeEquiv

/-- The filtered map from `212` to `121`. -/
def uprightMap : (s r : Bool) → ((signedWord (P := P) (k := k) false s s r).complex ⟶
    (signedWord true r s s).complex)
  | true, true => positiveInv
  | false, false => negativeSweepInv
  | true, false => mixedSweepRepresentative true (sweepEquiv true false).inv
  | false, true => mixedSweepRepresentative false (sweepEquiv false true).inv

/-- The filtered map represents the inverse RIII map. -/
theorem uprightMap_homotopic (s r : Bool) :
    Cx.Homotopic (uprightMap (P := P) (k := k) s r) (sweepEquiv s r).inv := by
  cases s <;> cases r
  · exact negativeSweepInv_homotopic
  · exact mixedSweepRepresentative_homotopic false _
  · exact mixedSweepRepresentative_homotopic true _
  · exact .refl _

private theorem filtered_index {A : Type*} [Category A] [Preadditive A] {M N : Mat_ A}
    {I J : Type} (e : I ≃ M.ι) (e' : J ≃ N.ι) {p : I → ℤ} {p' : J → ℤ} {g : M.ι → ℤ} {g' : N.ι → ℤ}
    {f : M ⟶ N} (h : Filtered g g' f) (hg : ∀ i, g (e i) = p i) (hg' : ∀ j, g' (e' j) = p' j) :
    Filtered (p ∘ e.symm) (p' ∘ e'.symm) f := by
  obtain rfl : g ∘ e = p := funext hg
  obtain rfl : g' ∘ e' = p' := funext hg'
  intro i j hn
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h i j hn

/-- MWW Lemma 3.12 (lines 672–683) for the maps from `212` to `121`. -/
theorem uprightMap_filtered (s r : Bool) :
    Filtered (sweepExternalDegree false s s r ∘ (signedIndex false s s r).symm)
      (sweepExternalDegree true r s s ∘ (signedIndex true r s s).symm)
      (uprightMap (P := P) (k := k) s r).f := by
  cases s <;> cases r
  · exact filtered_index (signedIndex false false false false) (signedIndex true false false false)
      negativeSweepInv_filtered (fun _ => rfl) (fun _ => rfl)
  · exact mixedSweepRepresentative_filtered false _
  · exact mixedSweepRepresentative_filtered true _
  · exact filtered_index (signedIndex false true true true) (signedIndex true true true true)
      positiveInv_sweep_filtered (fun _ => rfl) (fun _ => rfl)

/-- The front and back RIII maps from `212` to `121`. -/
def uprightMaps (r : Bool) : UprightMaps P k r where
  front := uprightMap true r
  back := uprightMap false r
  front_filtered := uprightMap_filtered true r
  back_filtered := uprightMap_filtered false r
  parallel := (parallel_of_homotopic_inv (r3SignedForward_normalization r true true (.inr rfl))
    (uprightMap_homotopic true r)).trans (parallel_of_homotopic_inv
      (r3SignedForward_normalization r false false (.inr rfl)) (uprightMap_homotopic false r)).symm

end ExoticS4.Gl2.Tangle.SweepAround
