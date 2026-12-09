/- The filtered RIII maps of the sweep. -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM5Certificate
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
open CategoryTheory ReidemeisterThree MovieTool ReidemeisterEvent Movie.MM5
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

/-- The filtered map from `121` to `212`, the transpose of the one from `212` to `121` with the
opposite signs. -/
def turnedMap (s r : Bool) : (signedWord (P := P) (k := k) true r s s).complex ⟶
    (signedWord false s s r).complex := reverseTranspose (uprightMap (!s) (!r))

/-- MWW Lemma 3.12 (lines 672–683) for the maps from `121` to `212`. -/
theorem turnedMap_filtered (s r : Bool) :
    Filtered (sweepExternalDegree true r s s ∘ (signedIndex true r s s).symm)
      (sweepExternalDegree false s s r ∘ (signedIndex false s s r).symm)
      (turnedMap (P := P) (k := k) s r).f :=
  reverseTranspose_filtered (uprightMap_filtered (!s) (!r))

/-- The map from `121` to `212` is the identity at the parallel resolution. -/
theorem turnedMap_parallel (s r : Bool) :
    reverseEntry s r (turnedMap (P := P) (k := k) s r) ((false, false), false)
      ((false, false), false) = (𝟙 (R3Input.orientedObject (P := P) (k := k)) : _ ⟶ _).val :=
  (reverseTranspose_entry _ _ _).trans ((congrArg Matrix.transpose (parallel_of_homotopic_inv
    (r3SignedForward_normalization (!r) (!s) (!s) (.inr rfl))
      (uprightMap_homotopic (!s) (!r)))).trans (Matrix.diagonal_transpose _))

private theorem reverseEntry_smul {s r : Bool} (c : k)
    (F : (signedWord (P := P) (k := k) true r s s).complex ⟶ (signedWord false s s r).complex)
    (x y : SweepResolution) (σ τ : Arcs → Bool) :
    reverseEntry s r (Cx.smulMap c F) x y σ τ = c • reverseEntry s r F x y σ τ := rfl

/-- The filtered map represents the RIII map. Both are multiples of one another, and they agree at
the parallel resolution. -/
theorem turnedMap_homotopic (hinj : Function.Injective (algebraMap k R)) (s r : Bool) :
    Cx.Homotopic (turnedMap (P := P) (k := k) s r) (sweepEquiv s r).hom := by
  let e := sweepEquiv (P := P) (k := k) s r
  obtain ⟨c, hc⟩ := ((signedWordInverse (P := P) (k := k) true r s s).simple hinj).spans
    (turnedMap s r ≫ e.inv)
  have h₁ : Cx.Homotopic ((turnedMap s r ≫ e.inv) ≫ e.hom) (turnedMap s r) := by
    have := e.inv_hom.comp_right (turnedMap s r)
    rwa [Category.comp_id, ← Category.assoc] at this
  have h₂ : Cx.Homotopic ((turnedMap s r ≫ e.inv) ≫ e.hom) (Cx.smulMap c e.hom) :=
    (hc.comp_left e.hom).trans (.of_eq ((Cx.smulMap_comp c _ _).trans
      (congrArg (Cx.smulMap c) (Category.id_comp e.hom))))
  have h := h₁.symm.trans h₂
  have hp := parallel_homotopic (w := true) (p := r) (q := s) (r := s) (w' := false) (p' := s)
    (q' := s) (r' := r) h
  let σ := R3Input.orientedState fun _ => false
  have he : reverseEntry s r (turnedMap (P := P) (k := k) s r) ((false, false), false)
      ((false, false), false) σ σ = reverseEntry s r (Cx.smulMap c e.hom) ((false, false), false)
        ((false, false), false) σ σ :=
    congrFun₂ (congrArg Subtype.val hp) _ _
  have h1 : (𝟙 (R3Input.orientedObject (P := P) (k := k)) : _ ⟶ _).val σ σ = 1 :=
    (Matrix.diagonal_apply_eq _ _).trans (Web.chi_pos (R3Input.orientedState_adm _))
  have h2 : reverseEntry s r e.hom ((false, false), false) ((false, false), false) σ σ = 1 :=
    (congrFun₂ (parallel_of_homotopic_hom (r3SignedForward_normalization r s s (.inr rfl))
      (.refl _)) σ σ).trans h1
  rw [reverseEntry_smul, turnedMap_parallel, h1, h2, Algebra.smul_def, mul_one] at he
  obtain rfl : c = 1 := hinj (he.symm.trans (map_one _).symm)
  refine h.trans (.of_eq (Cx.hom_ext (Mat_.hom_ext _ _ fun i j => ?_)))
  exact one_smul k (e.hom.f i j)

/-- The front and back RIII maps from `121` to `212`. -/
def turnedMaps (r : Bool) : TurnedMaps P k r where
  front := turnedMap true r
  back := turnedMap false r
  front_filtered := turnedMap_filtered true r
  back_filtered := turnedMap_filtered false r
  parallel := (turnedMap_parallel true r).trans (turnedMap_parallel false r).symm

/-- **MWW Corollary 3.14** (lines 695–701) for the RIII maps: a braid word is carried through the
row of external crossings. -/
def braidSweep {n : ℕ} (o c : Bool) (β : List (Fin n × Bool)) :
    SweepMap (alternatingSides o) P k (externalRow n c ++ braidBefore β)
      (braidAfter β ++ externalRow n c) :=
  .throughBraid uprightMaps turnedMaps o c β

end ExoticS4.Gl2.Tangle.SweepAround
