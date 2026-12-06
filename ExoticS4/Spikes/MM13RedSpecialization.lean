module

public import ExoticS4.Lib.Gl2.Tangle.Movie.MM13
public import ExoticS4.Lib.Gl2.Tangle.Movie.R10LeftEvents
public import ExoticS4.Spikes.T1

/-!
# MM13 in the two completions of S3-07

The annular recut gives a signed identity at each vertex. Its signs at
the curl are `(-,+)`, and at the final crossing they are `(+,-)`.
See the cup and primitive calculations in the S3-07 spike (BHPW
(4.1), (5.7)–(5.11), (5.18)–(5.21); F 207–210 and 1272–1302).
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MovieMove.MM13.RedRecut

open CategoryTheory FoamCat R10 Web

set_option backward.isDefEq.respectTransparency false

section ChainCoordinates

variable {A : Type*} [Category A] [Preadditive A]

/-- The extra passive loops contribute one to each crossing differential. -/
def withRedPair (K : Cx A) : Cx A :=
  { K with
    d := -K.d
    d_deg := K.d_deg.neg
    d_comp_d := by
      simpa only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg] using K.d_comp_d }

/-- An elementary blue Morse block acquires the same extra sign as the
differential. This applies to the decorated cup, since its dots retain their
signs. Its two chain degrees are represented in their new cup bases. -/
def morse {K L : Cx A} (f : K ⟶ L) : withRedPair K ⟶ withRedPair L where
  f := -f.f
  deg := f.deg.neg
  comm := by simpa only [withRedPair, Preadditive.comp_neg, Preadditive.neg_comp, neg_neg]
    using f.comm

/-- Whether the vertex cup sign is negative. -/
def negative (negativeAtZero : Bool) (degree : ℤ) : Bool :=
  negativeAtZero == decide (Even degree)

private theorem negative_succ (b : Bool) (d : ℤ) : negative b (d + 1) = !negative b d := by
  simp only [negative, Int.even_add_one, decide_not]
  cases b <;> cases (decide (Even d)) <;> rfl

private theorem negative_flip (b : Bool) (d : ℤ) : negative (!b) d = !negative b d := by
  cases b <;> by_cases h : Even d <;> simp [negative, h]

/-- The product foam with its coefficient in the two cup bases. -/
def signedIdentity (X : A) (negative : Bool) : X ≅ X :=
  if negative then
    ⟨-𝟙 _, -𝟙 _, by simp only [Preadditive.neg_comp, Preadditive.comp_neg,
      neg_neg, Category.id_comp], by simp only [Preadditive.neg_comp, Preadditive.comp_neg,
      neg_neg, Category.id_comp]⟩
  else Iso.refl _

private theorem signedIdentity_square {X Y : A} (f : X ⟶ Y) (b : Bool) :
    (-f) ≫ (signedIdentity Y (!b)).hom = (signedIdentity X b).hom ≫ f := by
  cases b <;> simp [signedIdentity, Preadditive.neg_comp, Preadditive.comp_neg]

/-- The annulus erases to the product foam. Its diagonal on the cup bases
alternates with blue component count, so each crossed differential
connects the two opposite signs. -/
def chart (K : Cx A) (negativeAtZero : Bool) : withRedPair K ≅ K :=
  Cx.coordinateIso (withRedPair K) K (Equiv.refl _)
    (fun i => signedIdentity (K.X.X i) (negative negativeAtZero (K.deg i)))
    (fun _ => rfl) (by
      intro i j
      change (-K.d i j) ≫ (signedIdentity _ (negative negativeAtZero (K.deg j))).hom =
        (signedIdentity _ (negative negativeAtZero (K.deg i))).hom ≫ K.d i j
      by_cases hd : K.d i j = 0
      · simp only [hd, neg_zero, Limits.zero_comp, Limits.comp_zero]
      · rw [K.d_deg i j hd, negative_succ]
        exact signedIdentity_square _ _)

/-- Move the oriented recut across a primitive, including any short-edge
block. Source and target degree zero differ in their blue component parity. -/
theorem morse_square {K L : Cx A} (f : K ⟶ L) (negativeAtZero : Bool) :
    morse f ≫ (chart L (!negativeAtZero)).hom =
      (chart K negativeAtZero).hom ≫ f := by
  refine Cx.hom_ext (Mat_.hom_ext _ _ fun i j => ?_)
  change ((-f.f) ≫ MatIndex.coordinateHom (Equiv.refl _)
      (fun t => signedIdentity (L.X.X t) (negative (!negativeAtZero) (L.deg t))))
        i ((Equiv.refl L.X.ι) j) =
    (MatIndex.coordinateHom (Equiv.refl _)
      (fun t => signedIdentity (K.X.X t) (negative negativeAtZero (K.deg t))) ≫ f.f) i j
  rw [MatIndex.comp_coordinateHom, MatIndex.coordinateHom_comp]
  change (-f.f i j) ≫ (signedIdentity _ (negative (!negativeAtZero) (L.deg j))).hom =
    (signedIdentity _ (negative negativeAtZero (K.deg i))).hom ≫ f.f i j
  by_cases hf : f.f i j = 0
  · simp only [hf, neg_zero, Limits.zero_comp, Limits.comp_zero]
  · rw [f.deg i j hf, add_zero, negative_flip]
    exact signedIdentity_square _ _

/-- The intermediate comparison cancels between consecutive primitive maps. -/
theorem transported_pair {K L N : Cx A} (f : K ⟶ L) (g : L ⟶ N) (b : Bool) :
    (chart K b).inv ≫ (morse f ≫ morse g) ≫ (chart N b).hom = f ≫ g := by
  have hg := morse_square g (!b)
  rw [Bool.not_not] at hg
  rw [Category.assoc (morse f), hg, ← Category.assoc (morse f), morse_square,
    Category.assoc, Iso.inv_hom_id_assoc]

end ChainCoordinates


variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

local notation "X" => twoArcs (P := P) (k := k)
local notation "h" => Bool.false_ne_true

/-- The downward reading in the new cup bases, with the two separate
Morse factors retained. The parameter chooses the right column. -/
def downRead (right : Bool) :
    withRedPair (Cx.single ((X).shiftBy (-1)) 0) ⟶ withRedPair (((X).shiftBy 1).negCrossing h) :=
  if right then
    morse (RightEvents.insertion X true) ≫ morse (RightEvents.saddleDown X h)
  else
    morse (LeftEvents.insertion X false) ≫ morse (LeftEvents.saddleDown X h)

/-- The reverse reading in the new cup bases. The split and the removal
are transported individually. -/
def upRead (right : Bool) : withRedPair ((X).negCrossing h) ⟶ withRedPair (Cx.single X 0) :=
  if right then
    morse (RightEvents.saddleUp X h) ≫ morse (RightEvents.removal X true)
  else
    morse LeftEvents.saddleUp ≫ morse (LeftEvents.removal X false)

/-- The common nonzero downward entry, computed path by path from the
decorated cup and the band, then transported across the outer recuts. -/
theorem down_reading_coefficient (right : Bool) :
    downCoefficient ((chart _ false).inv ≫ downRead (P := P) (k := k) right ≫
      (chart _ false).hom) = 1 := by
  cases right <;>
    simp only [downRead, Bool.false_eq_true, ite_false, ite_true, transported_pair,
      downCoefficient, LeftEvents.down_entry_eq, RightEvents.down_entry_eq,
      down_opposite X true false id (twoArcs_adm id) (Ne.symm h),
      id_eq, ← mul_pow, Units.inv_mul, one_pow]

/-- The reverse detector reads the identity from the split and cap,
using the same outside comparisons as the downward calculation. -/
theorem up_reading_coefficient (right : Bool) :
    upCoefficient ((chart _ false).inv ≫ upRead (P := P) (k := k) right ≫
      (chart _ false).hom) = 1 := by
  cases right <;>
    simp only [upRead, Bool.false_eq_true, ite_false, ite_true, transported_pair,
      upCoefficient, LeftEvents.up_entry_eq, RightEvents.up_entry_eq, id_val,
      proj_apply_self, chi_pos (twoArcs_adm id)]

/-- Closing the two transported downward readings in the same exterior
gives the vacuum cylinder. The old right-dot closure of the raw left
clip was negative, so omitting the left transport would fail this test. -/
theorem detecting_closure {C : Type} (Y : FoamCat P k C) :
    let Z := Y.circleObject.circleObject
    let hab : (some none : Z.E) ≠ none := Option.some_ne_none _
    closeOnRight P Y.web
      (((chart _ false).inv ≫
        (morse (LeftEvents.insertion Z (some none)) ≫ morse (LeftEvents.saddleDown Z hab)) ≫
        (chart _ false).hom).f () false).val = Y.web.proj ∧
    closeOnRight P Y.web
      (((chart _ false).inv ≫
        (morse (RightEvents.insertion Z none) ≫ morse (RightEvents.saddleDown Z hab)) ≫
        (chart _ false).hom).f () false).val = Y.web.proj := by
  dsimp only
  rw [transported_pair, transported_pair, LeftEvents.down_entry_eq, RightEvents.down_entry_eq]
  exact ⟨(closeOnRight_raw P Y).2, (closeOnRight_raw P Y).2⟩

/-- In the left old and right new cup basis the marked cup and cap each
carry a minus. In the other two readings each carries a plus. The two
closures give the same unit before any movie comparison. -/
theorem dotted_sphere {C : Type} (Y : FoamCat P k C) :
    (-Y.circleDotCup) ≫ (-Y.circleCap) = 𝟙 (Y.shiftBy (-1)) ∧
      Y.circleDotCup ≫ Y.circleCap = 𝟙 (Y.shiftBy (-1)) := by
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
    circleDotCup_cap, and_self]

/-- Both independent downward hypotheses of `framed_down` in the S3-07 chart. -/
theorem down_comparison :
    Movie.SignedEvaluatorComparison (chart _ false) (chart _ false)
      (downRead (P := P) (k := k) false) (downRead true)
      (R10.downComparisonChain X h false) (R10.downComparisonChain X h true)
      (fun f g => downCoefficient f = downCoefficient g) :=
  ⟨(down_reading_coefficient false).trans (down_one false).symm,
    (down_reading_coefficient true).trans (down_one true).symm⟩

/-- Both independent upward hypotheses of `framed_up` in the S3-07 chart. -/
theorem up_comparison :
    Movie.SignedEvaluatorComparison (chart _ false) (chart _ false)
      (upRead (P := P) (k := k) false) (upRead true)
      (R10.upComparisonChain X h false) (R10.upComparisonChain X h true)
      (fun f g => upCoefficient f = upCoefficient g) :=
  ⟨(up_reading_coefficient false).trans (up_one false).symm,
    (up_reading_coefficient true).trans (up_one true).symm⟩


private theorem read_in_chart {A : Type*} [Category A] [Preadditive A]
    {K L U V U' V' : Cx A} (s : K ≅ U) (t : L ≅ V) (c : U ≅ U') (d : V ≅ V')
    {f : K ⟶ L} {g : U ⟶ V} (read : s.inv ≫ f ≫ t.hom = g) :
    (s.trans c).inv ≫ f ≫ (t.trans d).hom = c.inv ≫ g ≫ d.hom := by
  simpa only [Iso.trans_inv, Iso.trans_hom, Category.assoc] using
    congrArg (fun a => c.inv ≫ a ≫ d.hom) read

section Framed

variable {Label : Type} {B : ExoticS4.Movie.DiagramBoundary Bool}
  {T : ExoticS4.Movie.LocalTemplates P k Label}
  {D E : ExoticS4.Movie.FramedDiagram P k B}
  {K L : Cx (FoamCat P k Bool)}
  (eval : ExoticS4.Movie.FramedMovie T D E → (K ⟶ L))
  (clip : Bool → ExoticS4.Movie.FramedMovie T D E)

/-- Apply the downward framed equation when the geometric presentation
reads the two independently evaluated S3-07 clips in the new bases.
The presentation identification supplies the clip and endpoint data. -/
theorem framed_down_of_readings
    (s : K ≅ withRedPair (Cx.single ((X).shiftBy (-1)) 0))
    (t : L ≅ withRedPair (((X).shiftBy 1).negCrossing h))
    (read : ∀ right, s.inv ≫ eval (clip right) ≫ t.hom = downRead right) :
    eval (clip false) = eval (clip true) := by
  apply framed_down eval (clip false) (clip true) (s.trans (chart _ false))
    (t.trans (chart _ false))
  exact ⟨(congrArg downCoefficient (read_in_chart s t _ _ (read false))).trans
      down_comparison.left,
    (congrArg downCoefficient (read_in_chart s t _ _ (read true))).trans
      down_comparison.right⟩

/-- Apply the upward framed equation with the reverse primitive readings
at their indicated raw quantum shifts. -/
theorem framed_up_of_readings
    (s : K ≅ withRedPair ((X).negCrossing h)) (t : L ≅ withRedPair (Cx.single X 0))
    (read : ∀ right, s.inv ≫ eval (clip right) ≫ t.hom = upRead right) :
    eval (clip false) = eval (clip true) := by
  apply framed_up eval (clip false) (clip true) (s.trans (chart _ false))
    (t.trans (chart _ false))
  exact ⟨(congrArg upCoefficient (read_in_chart s t _ _ (read false))).trans
      up_comparison.left,
    (congrArg upCoefficient (read_in_chart s t _ _ (read true))).trans
      up_comparison.right⟩

end Framed
end ExoticS4.Gl2.Tangle.MovieMove.MM13.RedRecut
