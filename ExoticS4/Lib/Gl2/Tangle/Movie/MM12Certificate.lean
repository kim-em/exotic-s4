/- Integral closed MM12 comparisons (Bar-Natan l.1897–1908; F l.1272–1283). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.SignedEvaluator
public import ExoticS4.Lib.Gl2.Tangle.Movie.MM12Decorated
public import ExoticS4.Lib.Gl2.Tangle.Movie.Recut
public import ExoticS4.Lib.Gl2.Tangle.Movie.CircleHom

/-! The computed closed R1 recuts and integral local Hom certificates for MM12. -/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.MovieMove.MM12
open CategoryTheory Equiv Web
open MovieTool
variable {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] {P : Pigments R}

set_option backward.isDefEq.respectTransparency false

/-- The existing curl-core and bare-circle identifications give one arc relabelling
for both crossing resolutions and both signs. -/
def closedLabels : Bool ≃ Option (Option Empty) :=
  FoamCat.curlArcEquiv.symm.trans (optionCongr BentMorse.circleArc)

/-- Arc labels at the two positive resolutions. -/
def positiveLabels : (b : Bool) →
    ((BentMorse.closedCurl (P := P) (k := k) true).X.X b).E ≃
      ((positiveCurl (P := P) (k := k)).complex.X.X b).E
  | false => closedLabels
  | true => closedLabels

/-- The positive resolution webs agree after renaming the closed curl arcs. -/
theorem positive_vertex (b : Bool) :
    (((BentMorse.closedCurl (P := P) (k := k) true).X.X b).relabel (positiveLabels b)) =
      (positiveCurl (P := P) (k := k)).complex.X.X b := by
  cases b with
  | false =>
    have h : (((BentMorse.closedCurl (P := P) (k := k) true).X.X false).relabel
        (positiveLabels false)).web = ((positiveCurl (P := P) (k := k)).complex.X.X false).web :=
      Web.ext (Equiv.ext (fun | none => rfl | some none => rfl | some (some e) => nomatch e))
        (Function.Embedding.ext (fun e => nomatch e))
    exact congrArg (fun W => (⟨_, W, -1⟩ : FoamCat P k Empty)) h
  | true =>
    have h : (((BentMorse.closedCurl (P := P) (k := k) true).X.X true).relabel
        (positiveLabels true)).web = (pair (P := P) (k := k)).web :=
      Web.ext (Equiv.ext (fun | none => rfl | some none => rfl | some (some e) => nomatch e))
        (Function.Embedding.ext (fun e => nomatch e))
    exact (congrArg (fun W => (⟨_, W, 0⟩ : FoamCat P k Empty)) h).trans positive_last.symm

/-- Arc labels at the two negative resolutions. -/
def negativeLabels : (b : Bool) →
    ((BentMorse.closedCurl (P := P) (k := k) false).X.X b).E ≃
      ((negativeCurl (P := P) (k := k)).complex.X.X b).E
  | false => closedLabels
  | true => closedLabels

/-- The negative resolution webs agree after the same renaming. -/
theorem negative_vertex (b : Bool) :
    (((BentMorse.closedCurl (P := P) (k := k) false).X.X b).relabel (negativeLabels b)) =
      (negativeCurl (P := P) (k := k)).complex.X.X b := by
  exact match b with
  | false => congrArg (fun W : Web Empty (Option (Option Empty)) =>
      (⟨_, W, 0⟩ : FoamCat P k Empty))
      (Web.ext (Equiv.ext (fun | none => rfl | some none => rfl | some (some e) => nomatch e))
        (Function.Embedding.ext (fun e => nomatch e)))
  | true => congrArg (fun W : Web Empty (Option (Option Empty)) =>
      (⟨_, W, 1⟩ : FoamCat P k Empty))
      (Web.ext (Equiv.ext (fun | none => rfl | some none => rfl | some (some e) => nomatch e))
        (Function.Embedding.ext (fun e => nomatch e)))

private theorem comp_webEqHom_val {E : Type} [Fintype E] [DecidableEq E]
    {X : FoamCat P k Empty} {W V : Web Empty E} (n : ℤ)
    (h : (⟨E, W, n⟩ : FoamCat P k Empty) = ⟨E, V, n⟩)
    (f : X ⟶ (⟨E, W, n⟩ : FoamCat P k Empty)) : (f ≫ eqToHom h).val = f.val := by
  cases h
  exact congrArg Subtype.val (Category.comp_id f)

private theorem bool_adm (W : Web Empty Bool) (σ : Bool → Bool) (h : σ false = σ true) :
    W.Adm σ :=
  have hc : σ = fun _ => σ false := funext fun | false => rfl | true => h.symm
  hc.symm ▸ fun _ _ => rfl

private theorem project_closed_saddle (W : Web Empty Bool) :
    W.proj ⬝ (FoamCat.curlCircle (P := P) (k := k)).web.saddleMat P false true =
      (FoamCat.curlCircle (P := P) (k := k)).web.saddleMat P false true := by
  ext σ τ
  simp only [Web.proj, Web.saddleMat, Matrix.diagonal_mul_diagonal]
  exact congrArg (fun d : (Bool → Bool) → R => Matrix.diagonal d σ τ)
    (funext fun s =>
      if h : s false = s true then by simp only [chi_pos (bool_adm W s h), one_mul]
      else by simp only [h, and_false, chi_neg (show ¬ False from id), zero_mul, mul_zero])

private theorem saddle_recut_matrix (W V : Web Empty Bool) :
    (FoamCat.curlCircle (P := P) (k := k)).web.saddleMat P false true ⬝
        V.relabelMat closedLabels =
      W.relabelMat closedLabels ⬝ (pair (P := P) (k := k)).web.saddleMat P
        (oldArc (P := P) (k := k)) none := by
  ext σ τ
  simp only [Web.saddleMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Web.relabelMat]
  exact if h : τ ∘ closedLabels = σ then
    have h₀ : τ (oldArc (P := P) (k := k)) = σ false := congrFun h false
    have h₁ : τ none = σ true := congrFun h true
    if hc : σ false = σ true then by
      simp only [h, h₀, h₁, hc, bool_adm W σ hc, bool_adm V σ hc, and_true,
        FoamCat.curlCircle_adm, chi_pos (pair_adm (P := P) (k := k) τ),
        chi_pos trivial, one_mul, mul_one]
    else by
      simp only [h, h₀, h₁, hc, and_false, chi_neg (show ¬ False from id), zero_mul, mul_zero]
  else by simp only [h, and_false, chi_neg (show ¬ False from id), zero_mul, mul_zero]

/-- The computed positive vertex recut. -/
def positiveTerm (b : Bool) :
    FoamCat.WebRecut ((BentMorse.closedCurl (P := P) (k := k) true).X.X b)
      ((positiveCurl (P := P) (k := k)).complex.X.X b) :=
  (FoamCat.WebRecut.relabel ((BentMorse.closedCurl (P := P) (k := k) true).X.X b)
    (positiveLabels (P := P) (k := k) b)).then (.identify (positive_vertex b))

/-- The computed negative vertex recut. -/
def negativeTerm (b : Bool) :
    FoamCat.WebRecut ((BentMorse.closedCurl (P := P) (k := k) false).X.X b)
      ((negativeCurl (P := P) (k := k)).complex.X.X b) :=
  (FoamCat.WebRecut.relabel ((BentMorse.closedCurl (P := P) (k := k) false).X.X b)
    (negativeLabels (P := P) (k := k) b)).then (.identify (negative_vertex b))

private theorem closed_positive_edge :
    ((BentMorse.closedCurl (P := P) (k := k) true).d false true).val =
      (FoamCat.curlCircle (P := P) (k := k)).web.saddleMat P false true := by
  change ((((FoamCat.posCurl (P := P) (k := k)).X.X false).web.reindex
      (BentMorse.noCuts Unit)).proj ⬝ ((FoamCat.posCurl (P := P) (k := k)).d false true).val) = _
  rw [FoamCat.posCurl_d_val]
  exact project_closed_saddle _

private theorem closed_negative_edge :
    ((BentMorse.closedCurl (P := P) (k := k) false).d false true).val =
      (FoamCat.curlCircle (P := P) (k := k)).web.saddleMat P false true := by
  change ((((FoamCat.negCurl (P := P) (k := k)).X.X false).web.reindex
      (BentMorse.noCuts Unit)).proj ⬝ ((FoamCat.negCurl (P := P) (k := k)).d false true).val) = _
  rw [FoamCat.negCurl_d_val]
  exact project_closed_saddle _

private theorem positive_term_val (b : Bool) :
    (positiveTerm (P := P) (k := k) b).iso.hom.val =
      ((BentMorse.closedCurl (P := P) (k := k) true).X.X b).web.relabelMat
        (positiveLabels b) := by
  exact match b with
  | false => comp_webEqHom_val (E := Option (Option Empty)) (-1) (positive_vertex false)
      ((((BentMorse.closedCurl (P := P) (k := k) true).X.X false).relabelIso
        (positiveLabels false)).hom)
  | true => comp_webEqHom_val (E := Option (Option Empty)) 0 (positive_vertex true)
      ((((BentMorse.closedCurl (P := P) (k := k) true).X.X true).relabelIso
        (positiveLabels true)).hom)

private theorem negative_term_val (b : Bool) :
    (negativeTerm (P := P) (k := k) b).iso.hom.val =
      ((BentMorse.closedCurl (P := P) (k := k) false).X.X b).web.relabelMat
        (negativeLabels b) := by
  exact match b with
  | false => comp_webEqHom_val (E := Option (Option Empty)) 0 (negative_vertex false)
      ((((BentMorse.closedCurl (P := P) (k := k) false).X.X false).relabelIso
        (negativeLabels false)).hom)
  | true => comp_webEqHom_val (E := Option (Option Empty)) 1 (negative_vertex true)
      ((((BentMorse.closedCurl (P := P) (k := k) false).X.X true).relabelIso
        (negativeLabels true)).hom)

private theorem off_edge (K : Cx (FoamCat P k Empty)) (i j : K.X.ι)
    (h : K.deg j ≠ K.deg i + 1) : K.d i j = 0 :=
  Classical.byContradiction fun hn => h (K.d_deg i j hn)

/-- Recap the positive closed R1 complex with the actual two bare-circle labels. -/
def positiveRecut :
    CubeRecut (BentMorse.closedCurl (P := P) (k := k) true) positiveCurl.complex where
  vertex := Equiv.refl Bool
  term := positiveTerm
  degree _ := rfl
  edge i j := by
    cases i <;> cases j
    · erw [off_edge (BentMorse.closedCurl (P := P) (k := k) true) false false
        (by change (-1 : ℤ) ≠ 0; decide),
        off_edge (positiveCurl (P := P) (k := k)).complex false false
        (by change (-1 : ℤ) ≠ 0; decide),
        Limits.zero_comp, Limits.comp_zero]
    · apply FoamCat.hom_ext
      erw [FoamCat.comp_val, closed_positive_edge, positive_term_val (P := P) (k := k) true,
        FoamCat.comp_val, positive_term_val (P := P) (k := k) false]
      exact (saddle_recut_matrix
        ((BentMorse.closedCurl (P := P) (k := k) true).X.X false).web
        ((BentMorse.closedCurl (P := P) (k := k) true).X.X true).web).trans
        (congrArg (fun M =>
          ((BentMorse.closedCurl (P := P) (k := k) true).X.X false).web.relabelMat
            closedLabels ⬝ M)
          (Web.surgery_saddleMat (P := P) (pair (P := P) (k := k)).web
            (oldArc (P := P) (k := k)) none).symm)
    · erw [off_edge (BentMorse.closedCurl (P := P) (k := k) true) true false
        (by change (-1 : ℤ) ≠ 1; decide),
        off_edge (positiveCurl (P := P) (k := k)).complex true false
        (by change (-1 : ℤ) ≠ 1; decide),
        Limits.zero_comp, Limits.comp_zero]
    · erw [off_edge (BentMorse.closedCurl (P := P) (k := k) true) true true
        (by change (0 : ℤ) ≠ 1; decide),
        off_edge (positiveCurl (P := P) (k := k)).complex true true
        (by change (0 : ℤ) ≠ 1; decide),
        Limits.zero_comp, Limits.comp_zero]

/-- Recap the negative closed R1 complex with the same arc renaming. -/
def negativeRecut :
    CubeRecut (BentMorse.closedCurl (P := P) (k := k) false) negativeCurl.complex where
  vertex := Equiv.refl Bool
  term := negativeTerm
  degree _ := rfl
  edge i j := by
    cases i <;> cases j
    · erw [off_edge (BentMorse.closedCurl (P := P) (k := k) false) false false
        (by change (0 : ℤ) ≠ 1; decide),
        off_edge (negativeCurl (P := P) (k := k)).complex false false
        (by change (0 : ℤ) ≠ 1; decide),
        Limits.zero_comp, Limits.comp_zero]
    · apply FoamCat.hom_ext
      erw [FoamCat.comp_val, closed_negative_edge, negative_term_val (P := P) (k := k) true,
        FoamCat.comp_val, negative_term_val (P := P) (k := k) false]
      exact saddle_recut_matrix
        ((BentMorse.closedCurl (P := P) (k := k) false).X.X false).web
        ((BentMorse.closedCurl (P := P) (k := k) false).X.X true).web
    · erw [off_edge (BentMorse.closedCurl (P := P) (k := k) false) true false
        (by change (0 : ℤ) ≠ 2; decide),
        off_edge (negativeCurl (P := P) (k := k)).complex true false
        (by change (0 : ℤ) ≠ 2; decide),
        Limits.zero_comp, Limits.comp_zero]
    · erw [off_edge (BentMorse.closedCurl (P := P) (k := k) false) true true
        (by change (1 : ℤ) ≠ 2; decide),
        off_edge (negativeCurl (P := P) (k := k)).complex true true
        (by change (1 : ℤ) ≠ 2; decide),
        Limits.zero_comp, Limits.comp_zero]

/-- Cancel the positive MM12 crossing with the existing closed R1 contraction. -/
def positiveToBare :
    Cx.HEquiv (positiveCurl (P := P) (k := k)).complex (Cx.single (BentMorse.bareCircle 1) 0) :=
  (Cx.HEquiv.ofIso positiveRecut.iso.symm).trans (BentMorse.closedCurlToBare true)

/-- Cancel the negative MM12 crossing once for both its birth and death clips. -/
def negativeToBare :
    Cx.HEquiv (negativeCurl (P := P) (k := k)).complex
      (Cx.single (BentMorse.bareCircle (-1)) 0) :=
  (Cx.HEquiv.ofIso negativeRecut.iso.symm).trans (BentMorse.closedCurlToBare false)

/-- The lightest-degree cup coordinate for the actual downward positive clip. -/
def downSimple [CharZero R] :
    Cx.SimpleLocalHom (k := ℤ) (Cx.single (birthSource (P := P) (k := ℤ)) 0)
      (Cx.single (BentMorse.bareCircle 1) 0) :=
  Cx.singleSimpleLocalHom 0
    (FoamCat.matchingCircleCupHomEquiv (⟨1⟩ : Arc P ℤ Empty) 1 Int.cast_injective)

/-- The dual cap coordinate for the actual upward negative clip. -/
def upSimple [CharZero R] :
    Cx.SimpleLocalHom (k := ℤ) (Cx.single (BentMorse.bareCircle (P := P) (k := ℤ) (-1)) 0)
      (Cx.single empty 0) := by
  simpa only [empty, BentMorse.bareCircle, BentMorse.empty, FoamCat.withCircle,
    MatchingModel.obj, MatchingModel.web, FoamCat.circleObject, FoamCat.shiftBy,
    inv_one, Int.reduceAdd] using
    (Cx.singleSimpleLocalHom 0
      (FoamCat.matchingCircleCapHomEquiv (⟨1⟩ : Arc P ℤ Empty) (-1) Int.cast_injective))

/-- Decoration changes the curl sign and quantum shifts but leaves a cup Hom line. -/
def decoratedSimple [CharZero R] :
    Cx.SimpleLocalHom (k := ℤ) (Cx.single (MM12Decorated.source (P := P) (k := ℤ)) 0)
      (Cx.single (BentMorse.bareCircle (-1)) 0) := by
  simpa only [MM12Decorated.source, BentMorse.bareCircle, BentMorse.empty,
    FoamCat.withCircle, MatchingModel.obj, MatchingModel.web, FoamCat.circleObject,
    FoamCat.shiftBy, inv_one, Int.reduceAdd] using
    (Cx.singleSimpleLocalHom 0
      (FoamCat.matchingCircleCupHomEquiv (⟨1⟩ : Arc P ℤ Empty) (-1) Int.cast_injective))

/-- The actual local reduction of the undotted birth clips. -/
def downReduction :
    Cx.LocalHomReduction (Diagram.flat (birthSource (P := P) (k := k))).complex
      positiveCurl.complex (Cx.single birthSource 0) (Cx.single (BentMorse.bareCircle 1) 0) :=
  .ofHEquivs (.refl _) positiveToBare

/-- The actual local reduction of the undotted death clips. -/
def upReduction :
    Cx.LocalHomReduction (negativeCurl (P := P) (k := k)).complex (Diagram.flat empty).complex
      (Cx.single (BentMorse.bareCircle (-1)) 0) (Cx.single empty 0) :=
  .ofHEquivs negativeToBare (.refl _)

/-- The decorated birth clips use the same reduction of their negative crossing. -/
def decoratedReduction :
    Cx.LocalHomReduction (Diagram.flat (MM12Decorated.source (P := P) (k := k))).complex
      negativeCurl.complex (Cx.single MM12Decorated.source 0)
      (Cx.single (BentMorse.bareCircle (-1)) 0) :=
  .ofHEquivs (.refl _) negativeToBare

/-- Both undotted downward maps have the same integral Hom coordinate. -/
theorem down_integral_comparison [CharZero R] :
    (downSimple (P := P)).coefficient (downReduction.bend (left.map Event.map)) =
      (downSimple (P := P)).coefficient (downReduction.bend (right.map Event.map)) :=
  congrArg (fun f => (downSimple (P := P)).coefficient (downReduction.bend f))
    map_left_eq_right

/-- Both undotted upward maps have the same integral Hom coordinate. -/
theorem up_integral_comparison [CharZero R] :
    (upSimple (P := P)).coefficient (upReduction.bend (reverseLeft.map Event.map)) =
      (upSimple (P := P)).coefficient (upReduction.bend (reverseRight.map Event.map)) :=
  congrArg (fun f => (upSimple (P := P)).coefficient (upReduction.bend f))
    map_reverseLeft_eq_reverseRight

/-- The explicit relative minus sign is retained in the integral decorated comparison. -/
theorem decorated_integral_comparison [CharZero R] :
    (decoratedSimple (P := P)).coefficient
        (decoratedReduction.bend (MM12Decorated.left.map MM12Decorated.Event.map)) =
      (decoratedSimple (P := P)).coefficient
        (decoratedReduction.bend
          (Cx.smulMap (-1 : ℤ) (MM12Decorated.right.map MM12Decorated.Event.map))) :=
  congrArg (fun f => (decoratedSimple (P := P)).coefficient (decoratedReduction.bend f))
    MM12Decorated.map_left_eq_corrected_right

section Framed

variable {K L : Cx (FoamCat P ℤ Empty)} (readLeft readRight : K ⟶ L)

/-- The signed birth readings agree once transported to their positive curl references. -/
theorem framed_down
    (s : K ≅ (Diagram.flat (birthSource (P := P) (k := ℤ))).complex)
    (t : L ≅ (positiveCurl (P := P) (k := ℤ)).complex)
    (comparison : Movie.SignedEvaluatorComparison s t readLeft readRight
      (left.map Event.map) (right.map Event.map) Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison.homotopic (.of_eq map_left_eq_right)

/-- The signed death readings agree once transported to their negative curl references. -/
theorem framed_up
    (s : K ≅ (negativeCurl (P := P) (k := ℤ)).complex)
    (t : L ≅ (Diagram.flat (empty (P := P) (k := ℤ))).complex)
    (comparison : Movie.SignedEvaluatorComparison s t readLeft readRight
      (reverseLeft.map Event.map) (reverseRight.map Event.map) Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison.homotopic (.of_eq map_reverseLeft_eq_reverseRight)

/-- The right decorated reading is compared to the explicitly negated raw
right-hand map. The evaluator must supply this phase before comparison. -/
theorem framed_decorated
    (s : K ≅ (Diagram.flat (MM12Decorated.source (P := P) (k := ℤ))).complex)
    (t : L ≅ (negativeCurl (P := P) (k := ℤ)).complex)
    (comparison : Movie.SignedEvaluatorComparison s t readLeft readRight
      (MM12Decorated.left.map MM12Decorated.Event.map)
      (Cx.smulMap (-1 : ℤ) (MM12Decorated.right.map MM12Decorated.Event.map)) Cx.Homotopic) :
    Cx.Homotopic readLeft readRight :=
  comparison.homotopic (.of_eq MM12Decorated.map_left_eq_corrected_right)

end Framed

end ExoticS4.Gl2.Tangle.MovieMove.MM12
