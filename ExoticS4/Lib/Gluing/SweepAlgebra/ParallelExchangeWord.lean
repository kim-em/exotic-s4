module

public import ExoticS4.Lib.Gluing.SweepExchangeWord
public import ExoticS4.Lib.Gluing.SweepAlgebra.ParallelPassage
public import ExoticS4.Lib.Gl2.Tangle.Quantum

/-!
# The two graded letters of a parallel crossing

F 1641–1651, 1741–1745 and 2515–2523. Keep the two crossing complexes in
their own shifts. The reverse saddle has degree (−1,2); the two coefficients
of the exchange are the cylinders on complementary smoothing summands.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.Gl2.Tangle.FoamCat

open CategoryTheory CategoryTheory.Limits SweepExchange

variable {R k : Type} [CommRing R] [Invertible (2 : R)] [Field k] [Algebra k R]
  {P : Pigments R}

/-- The two terms are ordered by homological degree at each sign of the
parallel crossing (F 1641–1651). -/
def exchangeCx (s : Bool) : Cx (FoamCat P k Bool) :=
  Cx.twoTerm (parallelDifferential s) (if s then 0 else -1)

local notation "K" => exchangeCx (P := P) (k := k)
local notation "𝒞" => dgCatOn K

/-- The moving part of the differential is the negative reverse saddle
from the upper to the lower term (F 1646–1651). -/
def reverseEntry (s : Bool) : (homComplexQ (K s) (K s) 2).V :=
  fun i j => match i, j with
  | true, false => parallelPerturbation s 1 0
  | _, _ => 0

/-- The reverse saddle with its homological and quantum degrees restored
(F 1628–1634, 1646–1651). -/
def reversePerturbation (s : Bool) : Perturbation (C := 𝒞) s :=
  ⟨homIncl _ _ 2 (reverseEntry s), homIncl_homog _ _ _ _ _ (by
    rintro (_ | _) (_ | _) h <;> first | exact (h rfl).elim | cases s <;> rfl)⟩

/-- Lowest Laurent order at the two crossing signs, with the auxiliary
ordered last (F 2515–2523). -/
def exchangeLower (s : Bool) : ℤ := if s then 0 else -1

/-- The lowest-order block goes from the lower term to the upper term.
It is minus the turnback cylinder in the decreasing chart and the
through cylinder in the increasing chart (F 1741–1745). -/
def exchangeBase (s : Bool) : (homComplexQ (K s) (K (!s)) (2 * exchangeLower s)).V := by
  cases s
  · exact fun i j => match i, j with
    | false, true => -𝟙 _
    | _, _ => 0
  · exact fun i j => match i, j with
    | false, true => 𝟙 _
    | _, _ => 0

/-- One power higher the other smoothing carries its signed cylinder
(F 1741–1745). -/
def exchangeSlope (s : Bool) : (homComplexQ (K s) (K (!s)) (2 * (exchangeLower s + 1))).V := by
  cases s
  · exact fun i j => match i, j with
    | true, false => 𝟙 _
    | _, _ => 0
  · exact fun i j => match i, j with
    | true, false => -𝟙 _
    | _, _ => 0

private theorem base_degree (s : Bool) :
    IsHomog (K s).deg ((shiftCx (2 * exchangeLower s)).obj (K (!s))).deg
      (-2 * exchangeLower s) (exchangeBase s) := by
  cases s <;> rintro (_ | _) (_ | _) h <;> first | exact (h rfl).elim | rfl

private theorem slope_degree (s : Bool) :
    IsHomog (K s).deg ((shiftCx (2 * (exchangeLower s + 1))).obj (K (!s))).deg
      (-2 * (exchangeLower s + 1)) (exchangeSlope s) := by
  cases s <;> rintro (_ | _) (_ | _) h <;> first | exact (h rfl).elim | rfl

private theorem comp_incl (a b c : Bool) (q r : ℤ) (f : (homComplexQ (K a) (K b) q).V)
    (g : (homComplexQ (K b) (K c) r).V) :
    (𝒞).compL a b c (homIncl _ _ r g) (homIncl _ _ q f) =
      homIncl _ _ (q + r) (matrixCompQ _ _ _ q r f g) :=
  (TensorProduct.lift.tmul _ _).trans (homCompL_incl _ _ _ _ _ _ _)

private theorem disjoint_comp {V : Type*} [Category V] [Preadditive V] {X Y Z : Mat_ V}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : ∀ t, (∀ i, f i t = 0) ∨ (∀ j, g t j = 0)) :
    f ≫ g = 0 :=
  Mat_.hom_ext _ _ fun i j => Finset.sum_eq_zero fun t _ =>
    (h t).elim (fun e => (congrArg (· ≫ g t j) (e i)).trans zero_comp)
      (fun e => (congrArg (f i t ≫ ·) (e j)).trans comp_zero)

private theorem base_closed (s : Bool) :
    (homComplexQ (K s) (K (!s)) (2 * exchangeLower s)).d (exchangeBase s) = 0 := by
  change Cx.homDifferential (k := k) (K s) _ _ = _
  rw [Cx.homDifferential_apply, Cx.matrixSign_of_homog (base_degree s),
    Int.negOnePow_even _ (show Even (-2 * exchangeLower s) from ⟨-exchangeLower s, by omega⟩),
    Units.val_one, one_smul]
  have h₁ : exchangeBase (P := P) (k := k) s ≫ ((shiftCx _).obj (K (!s))).d = 0 :=
    disjoint_comp _ _ fun t => by
      cases t with
      | false => exact Or.inl (fun i => by cases s <;> cases i <;> rfl)
      | true => exact Or.inr (fun j => by cases s <;> cases j <;> rfl)
  have h₂ : (K s).d ≫ exchangeBase (P := P) (k := k) s = 0 :=
    disjoint_comp _ _ fun t => by
      cases t with
      | false => exact Or.inl (fun i => by cases s <;> cases i <;> rfl)
      | true => exact Or.inr (fun j => by cases s <;> cases j <;> rfl)
  rw [h₁, h₂, sub_zero]

private abbrev erased (s : Bool) := (forgetCx (K s)).X

local notation "U" => erased (P := P) (k := k)

private def up {a b : Bool} (e : (U a).X false ⟶ (U b).X true) : U a ⟶ U b :=
  fun i j => match i, j with
    | false, true => e
    | _, _ => 0

private def down {a b : Bool} (e : (U a).X true ⟶ (U b).X false) : U a ⟶ U b :=
  fun i j => match i, j with
    | true, false => e
    | _, _ => 0

private theorem ordinary_false : (forgetCx (K false)).d =
    up (a := false) (b := false) (parallelSaddleEntry true) := by
  funext i j
  cases i <;> cases j <;> rfl

private theorem ordinary_true : (forgetCx (K true)).d =
    up (a := true) (b := true) (parallelSaddleEntry false) := by
  funext i j
  cases i <;> cases j <;> rfl

private theorem reverse_eq (s : Bool) : matrixForget (K s) (K s) 2 (reverseEntry s) =
    down (a := s) (b := s) (-parallelSaddleEntry s) := by
  funext i j
  cases i <;> cases j <;> try rfl
  apply Subtype.ext
  change ((0 : k) - 1) • _ = -_
  simp [parallelSaddleEntry, forgetDegree]

private theorem base_false : matrixForget (K false) (K true) _ (exchangeBase false) =
    up (P := P) (k := k) (a := false) (b := true) (-𝟙 ((U false).X false)) := by
  funext i j
  cases i <;> cases j <;> rfl

private theorem base_true : matrixForget (K true) (K false) _ (exchangeBase true) =
    up (P := P) (k := k) (a := true) (b := false) (𝟙 ((U true).X false)) := by
  funext i j
  cases i <;> cases j <;> rfl

private theorem slope_false : matrixForget (K false) (K true) _ (exchangeSlope false) =
    down (P := P) (k := k) (a := false) (b := true) (𝟙 ((U false).X true)) := by
  funext i j
  cases i <;> cases j <;> rfl

private theorem slope_true : matrixForget (K true) (K false) _ (exchangeSlope true) =
    down (P := P) (k := k) (a := true) (b := false) (-𝟙 ((U true).X true)) := by
  funext i j
  cases i <;> cases j <;> rfl

private theorem slot_comp {a b c : Bool} (f : U a ⟶ U b) (g : U b ⟶ U c) (i j : Bool) :
    (f ≫ g) i j = f i true ≫ g true j + f i false ≫ g false j :=
  Fintype.sum_bool (fun t : Bool => f i t ≫ g t j)

private theorem slot_sub {a b : Bool} (f g : U a ⟶ U b) (i j : Bool) :
    (f - g) i j = f i j - g i j := rfl

private theorem linear_slots (s : Bool) :
    let f := matrixForget (K s) (K (!s)) _ (exchangeBase s)
    let g := matrixForget (K s) (K (!s)) _ (exchangeSlope s)
    let α := fun b => matrixForget (K b) (K b) 2 (reverseEntry b)
    g ≫ (forgetCx (K (!s))).d - (forgetCx (K s)).d ≫ g = α s ≫ f - f ≫ α (!s) := by
  cases s
  · dsimp only
    erw [slope_false, base_false, ordinary_true, ordinary_false, reverse_eq, reverse_eq]
    apply Mat_.hom_ext
    rintro (_ | _) (_ | _) <;> simp only [slot_sub, slot_comp, up, down] <;> simp; rfl
  · dsimp only
    erw [slope_true, base_true, ordinary_false, ordinary_true, reverse_eq, reverse_eq]
    apply Mat_.hom_ext
    rintro (_ | _) (_ | _) <;> simp only [slot_sub, slot_comp, up, down] <;> simp; rfl

private theorem quadratic_slots (s : Bool) :
    let g := matrixForget (K s) (K (!s)) _ (exchangeSlope s)
    let α := fun b => matrixForget (K b) (K b) 2 (reverseEntry b)
    α s ≫ g = g ≫ α (!s) := by
  cases s
  · dsimp only
    erw [slope_false, reverse_eq, reverse_eq]
    apply Mat_.hom_ext
    rintro (_ | _) (_ | _) <;> simp only [slot_comp, down] <;> simp
  · dsimp only
    erw [slope_true, reverse_eq, reverse_eq]
    apply Mat_.hom_ext
    rintro (_ | _) (_ | _) <;> simp only [slot_comp, down] <;> simp

private theorem linear_entry (s : Bool) :
    (homComplex (K s) (K (!s))).d (homIncl _ _ _ (exchangeSlope s)) =
      (𝒞).compL s s (!s) (homIncl _ _ _ (exchangeBase s)) (reversePerturbation s).val -
      (𝒞).compL s (!s) (!s) (reversePerturbation (!s)).val (homIncl _ _ _ (exchangeBase s)) := by
  simp only [reversePerturbation, hom_d_incl, comp_incl]
  have parity := Cx.matrixSign_of_homog (k := k)
    ((matrixForget_homog _ _ _ _ _).2 (slope_degree (P := P) (k := k) s))
  rw [Int.negOnePow_even _ (show Even (-2 * (exchangeLower s + 1)) from
    ⟨-(exchangeLower s + 1), by omega⟩), Units.val_one, one_smul] at parity
  have slots := linear_slots (P := P) (k := k) s
  cases s <;> apply (congrArg (homIncl _ _ _) ?_).trans (map_sub _ _ _) <;>
    apply matrixForget_injective <;>
    rw [map_sub, matrixForget_d, Cx.homDifferential_apply, parity] <;>
    exact slots.trans (congrArg₂ (· - ·)
      (matrixForget_compQ _ _ _ _ _ (reverseEntry _) (exchangeBase _)).symm
      (matrixForget_compQ _ _ _ _ _ (exchangeBase _) (reverseEntry _)).symm)

private theorem quadratic_entry (s : Bool) :
    (𝒞).compL s s (!s) (homIncl _ _ _ (exchangeSlope s)) (reversePerturbation s).val =
      (𝒞).compL s (!s) (!s) (reversePerturbation (!s)).val (homIncl _ _ _ (exchangeSlope s)) := by
  simp only [reversePerturbation, comp_incl]
  apply homIncl_congr _ _ (add_comm _ _)
  simpa only [matrixForget_compQ] using quadratic_slots (P := P) (k := k) s

/-- Both actual crossing signs give composable letters of the graded
Laurent movie. The coefficient equations hold in the shift-sensitive foam
Hom, including the linear equation for the nonclosed higher cylinder
(F 1641–1651, 1741–1745, 2515–2523). -/
def parallelExchangeLetter (s : Bool) :
    Exchange (reversePerturbation (P := P) (k := k) s)
      (reversePerturbation (!s)) (exchangeLower s) where
  base := homIncl _ _ _ (exchangeBase s)
  slope := homIncl _ _ _ (exchangeSlope s)
  base_deg := by exact homIncl_homog _ _ _ _ _ (base_degree s)
  slope_deg := by exact homIncl_homog _ _ _ _ _ (slope_degree s)
  closed := by exact (hom_d_incl _ _ _ _).trans ((congrArg _ (base_closed s)).trans (map_zero _))
  linear := by exact linear_entry s
  quadratic := by exact quadratic_entry s

/-- The return passage with the original crossing sign as its target. -/
def parallelReturnLetter (s : Bool) :
    Exchange (reversePerturbation (P := P) (k := k) (!s))
      (reversePerturbation s) (exchangeLower (!s)) := by
  cases s <;> exact parallelExchangeLetter _

private theorem up_up_zero {a b c : Bool}
    (e : (U a).X false ⟶ (U b).X true) (f : (U b).X false ⟶ (U c).X true) :
    up e ≫ up f = 0 :=
  disjoint_comp _ _ fun t => by
    cases t with
    | false => exact Or.inl (fun i => by cases i <;> rfl)
    | true => exact Or.inr (fun j => by cases j <;> rfl)

private theorem down_down_zero {a b c : Bool}
    (e : (U a).X true ⟶ (U b).X false) (f : (U b).X true ⟶ (U c).X false) :
    down e ≫ down f = 0 :=
  disjoint_comp _ _ fun t => by
    cases t with
    | false => exact Or.inr (fun j => by cases j <;> rfl)
    | true => exact Or.inl (fun i => by cases i <;> rfl)

private theorem complementary_blocks {a b : Bool}
    (e : (U a).X true ⟶ (U b).X false) (v : (U b).X false ⟶ (U a).X true)
    (f : (U a).X false ⟶ (U b).X true) (w : (U b).X true ⟶ (U a).X false)
    (ev : e ≫ v = 𝟙 _) (fw : f ≫ w = 𝟙 _) :
    down e ≫ up v + up f ≫ down w = 𝟙 (U a) := by
  apply Mat_.hom_ext
  rintro (_ | _) (_ | _) <;>
    simp only [Mat_.add_apply, slot_comp, up, down, zero_comp, comp_zero, zero_add,
      add_zero, ev, fw, Mat_.id_apply_self] <;>
    first | exact (Mat_.id_apply_of_ne (U a) false true Bool.false_ne_true).symm
          | exact (Mat_.id_apply_of_ne (U a) true false Bool.false_ne_true.symm).symm

private theorem zeroProduct {a b c : Bool} {q r : ℤ}
    (f : (homComplexQ (K a) (K b) q).V) (g : (homComplexQ (K b) (K c) r).V)
    (h : matrixForget _ _ q f ≫ matrixForget _ _ r g = 0) :
    (𝒞).compL a b c (homIncl _ _ _ g) (homIncl _ _ _ f) = 0 :=
  (comp_incl a b c q r f g).trans ((congrArg (homIncl _ _ _)
    (matrixForget_injective _ _ _ ((matrixForget_compQ _ _ _ _ _ f g).trans
      (h.trans (map_zero _).symm)))).trans (map_zero _))

private theorem mixedIdentity {s : Bool} {q r : ℤ} (hq : q = 0) (hr : r = 0)
    (f : (homComplexQ (K s) (K s) q).V) (g : (homComplexQ (K s) (K s) r).V)
    (h : matrixForget _ _ _ f + matrixForget _ _ _ g = 𝟙 (U s)) :
    homIncl _ _ _ f + homIncl _ _ _ g = (𝒞).id s := by
  subst q; subst r
  exact (map_add _ _ _).symm.trans (congrArg (homIncl _ _ 0)
    (matrixForget_injective _ _ 0 ((map_add _ _ _).trans (h.trans (matrixForget_id _).symm))))

set_option maxHeartbeats 750000 in
-- The two charts have different quantum shifts on both smoothing terms.
private theorem roundTrip_blocks (s : Bool) :
    let f := parallelExchangeLetter (P := P) (k := k) s
    let g := parallelReturnLetter (P := P) (k := k) s
    (𝒞).compL s (!s) s g.base f.base = 0 ∧
    (𝒞).compL s (!s) s g.slope f.slope = 0 ∧
    (𝒞).compL s (!s) s g.base f.slope + (𝒞).compL s (!s) s g.slope f.base = (𝒞).id s := by
  cases s
  case false =>
    refine ⟨zeroProduct _ _ ((congrArg₂ (· ≫ ·) base_false base_true).trans (up_up_zero _ _)),
      zeroProduct _ _ ((congrArg₂ (· ≫ ·) slope_false slope_true).trans (down_down_zero _ _)), ?_⟩
    apply (congrArg₂ (· + ·)
      (comp_incl false true false _ _ (exchangeSlope false) (exchangeBase true))
      (comp_incl false true false _ _ (exchangeBase false) (exchangeSlope true))).trans
    apply mixedIdentity (s := false) rfl rfl
    exact (congrArg₂ (· + ·)
      (matrixForget_compQ _ _ _ _ _ (exchangeSlope false) (exchangeBase true))
      (matrixForget_compQ _ _ _ _ _ (exchangeBase false) (exchangeSlope true))).trans
      ((congrArg₂ (· + ·) (congrArg₂ (· ≫ ·) slope_false base_true)
        (congrArg₂ (· ≫ ·) base_false slope_true)).trans
        (complementary_blocks _ _ _ _ (by simp) (by simp)))
  case true =>
    refine ⟨zeroProduct _ _ ((congrArg₂ (· ≫ ·) base_true base_false).trans (up_up_zero _ _)),
      zeroProduct _ _ ((congrArg₂ (· ≫ ·) slope_true slope_false).trans (down_down_zero _ _)), ?_⟩
    apply (congrArg₂ (· + ·)
      (comp_incl true false true _ _ (exchangeSlope true) (exchangeBase false))
      (comp_incl true false true _ _ (exchangeBase true) (exchangeSlope false))).trans
    apply mixedIdentity (s := true) rfl rfl
    exact (congrArg₂ (· + ·)
      (matrixForget_compQ _ _ _ _ _ (exchangeSlope true) (exchangeBase false))
      (matrixForget_compQ _ _ _ _ _ (exchangeBase true) (exchangeSlope false))).trans
      ((congrArg₂ (· + ·) (congrArg₂ (· ≫ ·) slope_true base_false)
        (congrArg₂ (· ≫ ·) base_true slope_false)).trans
        (complementary_blocks _ _ _ _ (by simp) (by simp)))

/-- In either parallel crossing chart, append a crossing and its reverse
to an arbitrary incoming Laurent expansion. The cleared round trip has one
extra power of the parameter, so its regularized coefficient `j` equals
the incoming coefficient `j-1`, with positive sign on both resolutions
(F 1741–1745, 1775–1780, 2739–2747). -/
theorem parallel_slide_roundTrip (s : Bool) {a : Bool}
    {A : Perturbation (C := 𝒞) a} {l : ℤ}
    (z : Expansion A (reversePerturbation s) l) (j : ℤ) :
    ((z.append (parallelExchangeLetter s)).append (parallelReturnLetter s)).coeff j =
      z.coeff (j - 1) := by
  obtain ⟨base, slope, mix⟩ := roundTrip_blocks (P := P) (k := k) s
  simp only [Expansion.append, map_add, ← (𝒞).compL_assoc, base, slope, map_zero,
    LinearMap.zero_apply, zero_add, add_zero]
  exact (map_add (((𝒞).compL a s s).flip (z.coeff (j - 1))) _ _).symm.trans
    ((congrArg (fun f => (𝒞).compL a s s f (z.coeff (j - 1))) mix).trans ((𝒞).id_compL a s _))

end ExoticS4.Gl2.Tangle.FoamCat
