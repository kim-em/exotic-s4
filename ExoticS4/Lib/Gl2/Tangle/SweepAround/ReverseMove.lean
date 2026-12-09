/- The comparison of the sweep RIII moves from `121` to `212`. -/
module

public import ExoticS4.Lib.Gl2.Tangle.MirrorMatch
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.R3SignedComparison
public import ExoticS4.Lib.Gl2.Tangle.SweepAround.WordMatch

/-!
# The RIII moves of the sweep from `121` to `212`

The orientations of the strands alternate along the row of external crossings. At every second
position the RIII move of the sweep goes from the word `121` to `212`. The transposes of its front
and back maps are the back and front maps of a move from `212` to `121` for the mirror images, so
MWW Proposition 3.13 holds for these moves too.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory ReidemeisterThree MovieTool.R3Input
variable {R : Type} [CommRing R] {P : Pigments R} {k : Type}

private theorem crossing_congr {a b : Fin 3} (h : a ≠ b) {W V : Web (Fin 3) (Fin 3)}
    (hW : W = V) : (Diagram.positive ⟨Fin 3, W, -0⟩ a b h : Diagram P k (Fin 3)) =
        .positive ⟨Fin 3, V, 0⟩ a b h ∧
      (Diagram.negative ⟨Fin 3, W, -0⟩ a b h : Diagram P k (Fin 3)) =
        .negative ⟨Fin 3, V, 0⟩ a b h := by
  subst hW
  rw [neg_zero]
  exact ⟨rfl, rfl⟩

private theorem surgery_one (a b : Fin 3) :
    (⟨1, .refl _⟩ : Web (Fin 3) (Fin 3)).surgery a b = ⟨Equiv.swap a b, .refl _⟩ :=
  Web.ext (by revert a b; decide) rfl

private theorem surgery_swap (a b : Fin 3) :
    (⟨Equiv.swap a b, .refl _⟩ : Web (Fin 3) (Fin 3)).surgery a b = ⟨1, .refl _⟩ :=
  Web.ext (by revert a b; decide) rfl

theorem mirror_first (p : Bool) : (first (P := P) (k := k) p).mirror = first (!p) := by
  have h : (0 : Fin 3) ≠ 2 := by decide
  cases p
  · exact (crossing_congr h (surgery_one 0 2)).1
  · exact (crossing_congr h (surgery_swap 0 2)).2

theorem mirror_second (p : Bool) : (second (P := P) (k := k) p).mirror = second (!p) := by
  have h : (1 : Fin 3) ≠ 2 := by decide
  cases p
  · exact (crossing_congr h (surgery_one 1 2)).1
  · exact (crossing_congr h (surgery_swap 1 2)).2

/-- The mirror image of an RIII word is the word with the opposite signs. -/
theorem mirror_signedWord (w p q r : Bool) :
    (signedWord (P := P) (k := k) w p q r).mirror = signedWord w (!p) (!q) (!r) := by
  have h (D E : Diagram P k (Fin 3)) : (stack D E).mirror = stack D.mirror E.mirror := rfl
  cases w <;> simp only [signedWord, cond, leftSigned, rightSigned, h, mirror_first, mirror_second]

variable [CommRing k] [Algebra k R] [Invertible (2 : R)]

theorem keepsArcs_mirror {C : Type} : (D : Diagram P k C) → KeepsArcs D.mirrorMatch
  | .flat _ => fun _ => ⟨rfl, rfl⟩
  | .positive _ _ _ _ => fun i => by cases i <;> exact ⟨rfl, rfl⟩
  | .negative _ _ _ _ => fun i => by cases i <;> exact ⟨rfl, rfl⟩
  | .tensor D E => fun i => by
    obtain ⟨h, e⟩ := keepsArcs_mirror D i.1
    obtain ⟨h', e'⟩ := keepsArcs_mirror E i.2
    exact ⟨congrArg₂ Sum h h', (congrArg₂ Equiv.sumCongr e e').trans (sumCongr_cast h h')⟩
  | .reglue _ D => fun i => keepsArcs_mirror D i
  | .close _ D => fun i => keepsArcs_mirror D i

private theorem mirror_vertex (w p q r : Bool) (b : SweepResolution) :
    HEq ((signedWord (P := P) (k := k) w p q r).mirrorVertex (signedVertex w p q r b))
      (signedVertex (P := P) (k := k) w (!p) (!q) (!r) ((!b.1.1, !b.1.2), !b.2)) := by
  obtain ⟨⟨a, b⟩, c⟩ := b
  cases w <;> cases p <;> cases q <;> cases r <;>
    exact heq_of_eq (show (((!a, !b), !c) : (Bool × Bool) × Bool) = ((!a, !b), !c) from rfl)

private theorem mirror_index (w p q r : Bool) (x : SweepResolution) :
    HEq ((signedWord (P := P) (k := k) w p q r).mirrorMatch.index (sweepResolutionIndex w p q r x))
      (sweepResolutionIndex (P := P) (k := k) w (!p) (!q) (!r) x) := by
  have h : sweepResolutionBits (!p) (!q) (!r) x =
      ((!(sweepResolutionBits p q r x).1.1, !(sweepResolutionBits p q r x).1.2),
        !(sweepResolutionBits p q r x).2) := by decide +revert
  unfold sweepResolutionIndex
  rw [h]
  exact mirror_vertex w p q r _

/-- The transpose of a chain map, between diagrams equal to the mirror images. -/
def transpose {C : Type} {D E D' E' : Diagram P k C} (hD : D.mirror = D') (hE : E.mirror = E')
    (φ : E.complex ⟶ D.complex) : D'.complex ⟶ E'.complex :=
  eqToHom (congrArg Diagram.complex hD.symm) ≫ Diagram.mirrorMap φ ≫
    eqToHom (congrArg Diagram.complex hE)

theorem transpose_val {C A B : Type} {D E D' E' : Diagram P k C} (hD : D.mirror = D')
    (hE : E.mirror = E') (φ : E.complex ⟶ D.complex) {i : D.complex.X.ι} {j : E.complex.X.ι}
    {i' : D'.complex.X.ι} {j' : E'.complex.X.ι} (hi : HEq (D.mirrorMatch.index i) i')
    (hj : HEq (E.mirrorMatch.index j) j') (a : (D.complex.X.X i).E = A)
    (a' : (D'.complex.X.X i').E = A) (b : (E.complex.X.X j).E = B) (b' : (E'.complex.X.X j').E = B)
    (σ : A → Bool) (τ : B → Bool) :
    ((transpose hD hE φ).f i' j').val (σ ∘ Equiv.cast a') (τ ∘ Equiv.cast b') =
      (φ.f j i).val (τ ∘ Equiv.cast b) (σ ∘ Equiv.cast a) := by
  subst hD hE
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hj
  have ht : transpose rfl rfl φ = Diagram.mirrorMap φ := by
    simp only [transpose, eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [ht, Diagram.mirrorMap_match]
  obtain ⟨h, e⟩ := keepsArcs_mirror D i
  obtain ⟨h', e'⟩ := keepsArcs_mirror E j
  rw [e, e']
  exact congrArg₂ (φ.f j i).val (funext fun x => congrArg τ (cast_cast _ _ x))
    (funext fun x => congrArg σ (cast_cast _ _ x))

/-- The entries of a map from `121` to `212` in the common nine arcs. As in `sweepResolutionEntry`,
`x` is the resolution of `212` and `y` that of `121`. -/
def reverseEntry (s r : Bool) (F : (signedWord (P := P) (k := k) true r s s).complex ⟶
      (signedWord false s s r).complex) (x y : SweepResolution) :
    Matrix (Arcs → Bool) (Arcs → Bool) R := fun σ τ =>
  (F.f (sweepResolutionIndex true r s s y) (sweepResolutionIndex false s s r x)).val
    (σ ∘ Equiv.cast (congrArg FoamCat.E (sweepResolutionIndex_obj (P := P) (k := k) true r s s y)))
    (τ ∘ Equiv.cast (congrArg FoamCat.E (sweepResolutionIndex_obj (P := P) (k := k) false s s r x)))

/-- The transpose of a map from `121` to `212`, for the words with the opposite signs. -/
def wordTranspose {s r : Bool} (F : (signedWord (P := P) (k := k) true r s s).complex ⟶
      (signedWord false s s r).complex) :
    (signedWord (P := P) (k := k) false (!s) (!s) (!r)).complex ⟶
      (signedWord true (!r) (!s) (!s)).complex :=
  transpose (mirror_signedWord false s s r) (mirror_signedWord true r s s) F

theorem wordTranspose_entry {s r : Bool} (F : (signedWord (P := P) (k := k) true r s s).complex ⟶
      (signedWord false s s r).complex) (x y : SweepResolution) :
    sweepResolutionEntry (!s) (!r) (wordTranspose F) x y = (reverseEntry s r F x y).transpose :=
  funext fun σ => funext fun τ => transpose_val _ _ F (mirror_index false s s r x)
    (mirror_index true r s s y) _ _ _ _ σ τ

/-- The external degree of a resolution in the common labels. -/
theorem degree_index (w p q r : Bool) (x : SweepResolution) :
    (sweepExternalDegree w p q r ∘ (signedIndex (P := P) (k := k) w p q r).symm)
      (sweepResolutionIndex w p q r x) = sweepResolutionExternalGrade w p q r x :=
  congrArg (sweepExternalDegree w p q r) ((signedIndex w p q r).symm_apply_apply _)

/-- The transpose of a filtered map is filtered, since the external degrees change their signs. -/
theorem wordTranspose_filtered {s r : Bool}
    {F : (signedWord (P := P) (k := k) true r s s).complex ⟶ (signedWord false s s r).complex}
    (hF : Filtered (sweepExternalDegree true r s s ∘ (signedIndex true r s s).symm)
      (sweepExternalDegree false s s r ∘ (signedIndex false s s r).symm) F.f) :
    Filtered (sweepExternalDegree false (!s) (!s) (!r) ∘ (signedIndex false (!s) (!s) (!r)).symm)
      (sweepExternalDegree true (!r) (!s) (!s) ∘ (signedIndex true (!r) (!s) (!s)).symm)
      (wordTranspose F).f := by
  intro i j hn
  obtain ⟨x, rfl⟩ := (sweepResolutionIndex_bijective false (!s) (!s) (!r)).surjective i
  obtain ⟨y, rfl⟩ := (sweepResolutionIndex_bijective true (!r) (!s) (!s)).surjective j
  have h := hF (sweepResolutionIndex true r s s y) (sweepResolutionIndex false s s r x) fun hz =>
    hn (FoamCat.hom_ext (funext fun σ => funext fun τ => by
      have e := congrFun₂ (wordTranspose_entry F x y)
        (σ ∘ (Equiv.cast (congrArg FoamCat.E (sweepResolutionIndex_obj _ _ _ _ _))).symm)
        (τ ∘ (Equiv.cast (congrArg FoamCat.E (sweepResolutionIndex_obj _ _ _ _ _))).symm)
      simp only [sweepResolutionEntry, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id] at e
      refine e.trans ?_
      simp only [Matrix.transpose_apply, reverseEntry, hz, FoamCat.zero_val, Matrix.zero_apply]))
  rw [degree_index, degree_index] at h ⊢
  have key : ∀ s r x y, sweepResolutionExternalGrade true r s s y ≤
      sweepResolutionExternalGrade false s s r x →
        sweepResolutionExternalGrade false (!s) (!s) (!r) x ≤
          sweepResolutionExternalGrade true (!r) (!s) (!s) y := by decide
  exact key s r x y h

omit [CommRing k] [Algebra k R] [Invertible (2 : R)] in
/-- The mirror image of the word with the opposite signs. -/
theorem mirror_word (w p q r : Bool) :
    (signedWord (P := P) (k := k) w (!p) (!q) (!r)).mirror = signedWord w p q r := by
  simpa only [Bool.not_not] using mirror_signedWord (P := P) (k := k) w (!p) (!q) (!r)

private theorem mirror_word_index (w p q r : Bool) (x : SweepResolution) :
    HEq ((signedWord (P := P) (k := k) w (!p) (!q) (!r)).mirrorMatch.index
      (sweepResolutionIndex w (!p) (!q) (!r) x))
      (sweepResolutionIndex (P := P) (k := k) w p q r x) := by
  have h := mirror_index (P := P) (k := k) w (!p) (!q) (!r) x
  cases p <;> cases q <;> cases r <;> exact h

/-- The transpose of a map from `212` to `121` with the opposite signs. -/
def reverseTranspose {s r : Bool} (F : (signedWord (P := P) (k := k) false (!s) (!s) (!r)).complex ⟶
      (signedWord true (!r) (!s) (!s)).complex) :
    (signedWord (P := P) (k := k) true r s s).complex ⟶ (signedWord false s s r).complex :=
  transpose (mirror_word true r s s) (mirror_word false s s r) F

theorem reverseTranspose_entry {s r : Bool}
    (F : (signedWord (P := P) (k := k) false (!s) (!s) (!r)).complex ⟶
      (signedWord true (!r) (!s) (!s)).complex) (x y : SweepResolution) :
    reverseEntry s r (reverseTranspose F) x y =
      (sweepResolutionEntry (!s) (!r) F x y).transpose :=
  funext fun σ => funext fun τ => transpose_val _ _ F (mirror_word_index true r s s y)
    (mirror_word_index false s s r x) _ _ _ _ σ τ

/-- The transpose of a filtered map from `212` to `121` is filtered. -/
theorem reverseTranspose_filtered {s r : Bool}
    {F : (signedWord (P := P) (k := k) false (!s) (!s) (!r)).complex ⟶
      (signedWord true (!r) (!s) (!s)).complex}
    (hF : Filtered
      (sweepExternalDegree false (!s) (!s) (!r) ∘ (signedIndex false (!s) (!s) (!r)).symm)
      (sweepExternalDegree true (!r) (!s) (!s) ∘ (signedIndex true (!r) (!s) (!s)).symm) F.f) :
    Filtered (sweepExternalDegree true r s s ∘ (signedIndex true r s s).symm)
      (sweepExternalDegree false s s r ∘ (signedIndex false s s r).symm)
      (reverseTranspose F).f := by
  intro j i hn
  obtain ⟨x, rfl⟩ := (sweepResolutionIndex_bijective false s s r).surjective i
  obtain ⟨y, rfl⟩ := (sweepResolutionIndex_bijective true r s s).surjective j
  have h := hF (sweepResolutionIndex false (!s) (!s) (!r) x)
    (sweepResolutionIndex true (!r) (!s) (!s) y) fun hz =>
    hn (FoamCat.hom_ext (funext fun σ => funext fun τ => by
      have e := congrFun₂ (reverseTranspose_entry F x y)
        (σ ∘ (Equiv.cast (congrArg FoamCat.E (sweepResolutionIndex_obj _ _ _ _ _))).symm)
        (τ ∘ (Equiv.cast (congrArg FoamCat.E (sweepResolutionIndex_obj _ _ _ _ _))).symm)
      simp only [reverseEntry, Function.comp_assoc, Equiv.symm_comp_self,
        Function.comp_id] at e
      refine e.trans ((Matrix.transpose_apply _ _ _).trans ?_)
      simp only [sweepResolutionEntry, hz, FoamCat.zero_val, Matrix.zero_apply]))
  rw [degree_index, degree_index] at h ⊢
  have key : ∀ s r x y, sweepResolutionExternalGrade false (!s) (!s) (!r) x ≤
      sweepResolutionExternalGrade true (!r) (!s) (!s) y →
        sweepResolutionExternalGrade true r s s y ≤
          sweepResolutionExternalGrade false s s r x := by decide
  exact key s r x y h

/-- **MWW Proposition 3.13** (lines 686–694) for the moves from `121` to `212`. Let `F` and `G` be
filtered chain maps for the front and back passages that agree on the parallel resolution. In equal
external degree their entries agree up to the sign of the first external turnbacks. -/
theorem reverseEntry_eq_phase_smul (r : Bool)
    (F : (signedWord (P := P) (k := k) true r true true).complex ⟶
      (signedWord false true true r).complex)
    (G : (signedWord (P := P) (k := k) true r false false).complex ⟶
      (signedWord false false false r).complex)
    (hF : Filtered (sweepExternalDegree true r true true ∘ (signedIndex true r true true).symm)
      (sweepExternalDegree false true true r ∘ (signedIndex false true true r).symm) F.f)
    (hG : Filtered (sweepExternalDegree true r false false ∘ (signedIndex true r false false).symm)
      (sweepExternalDegree false false false r ∘ (signedIndex false false false r).symm) G.f)
    (hpar : reverseEntry true r F ((false, false), false) ((false, false), false) =
      reverseEntry false r G ((false, false), false) ((false, false), false))
    (x y : SweepResolution) (hxy : sweepEqualGradePair x y) :
    reverseEntry true r F x y = sweepExternalPhase (R := R) x y • reverseEntry false r G x y := by
  have key := (sweepEqualGradeEntry_signed_comparison_iff true (!r) (wordTranspose G)
    (wordTranspose F)).mp (SweepCoefficients.sweepEqualGradeEntry_eq_phase_smul (!r)
      (wordTranspose G) (wordTranspose F) (wordTranspose_filtered hG) (wordTranspose_filtered hF)
      ((wordTranspose_entry G _ _).trans ((congrArg Matrix.transpose hpar.symm).trans
        (wordTranspose_entry F _ _).symm))) x y hxy
  have h : (reverseEntry false r G x y).transpose =
      sweepExternalPhase (R := R) x y • (reverseEntry true r F x y).transpose :=
    (wordTranspose_entry G x y).symm.trans (key.trans (congrArg _ (wordTranspose_entry F x y)))
  have h' := congrArg Matrix.transpose h
  rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.transpose_transpose] at h'
  rw [h', smul_smul, sweepExternalPhase, riiSign_sq, one_smul]

end ExoticS4.Gl2.Tangle.SweepAround
