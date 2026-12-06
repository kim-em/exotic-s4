module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Coefficients of an affine arc presentation

An equation of the ordinary affine chart imposes one equation in every coefficient.
Ordinary tests use coefficient zero, and final tests use coefficient one. Assigning
weight `n` to a coefficient of order `n` and weight `-1` to a first-jet inverse makes
every defining relation homogeneous. The paper uses bidegree `(-2n, 2n)` for
weight `n` (X l.6042–6052, 6072–6074, 6147–6173).
-/

@[expose] public noncomputable section

open scoped PowerSeries

namespace ExoticS4

/-- An affine chart with marked ordinary and first-jet localization tests
(X l.6042–6052). -/
structure ArcPresentation (k σ : Type*) [CommRing k] where
  /-- Equations of the ordinary chart, imposed in every arc coefficient. -/
  equations : Set (MvPolynomial σ k)
  /-- Functions whose constant coefficients are inverted. -/
  ordinary : Set (MvPolynomial σ k)
  /-- Functions whose first coefficients are inverted. -/
  first : Set (MvPolynomial σ k)

namespace ArcPresentation

open MvPolynomial

variable {k σ : Type*} [CommRing k] (P : ArcPresentation k σ)

/-- The coefficient variables and the inverses of the marked tests
(X l.6042–6052, 6157–6163). -/
abbrev Variable := (σ × ℕ) ⊕ (P.ordinary ⊕ P.first)

/-- Arc order, extended by the degrees of the inverse variables
(X l.6042–6052, 6072–6074). -/
def weight : P.Variable → ℤ
  | .inl (_, n) => n
  | .inr (.inl _) => 0
  | .inr (.inr _) => -1

/-- The universal power series on a coordinate of the ambient affine space. -/
def series (v : σ) : (MvPolynomial P.Variable k)⟦X⟧ :=
  PowerSeries.mk fun n => X (.inl (v, n))

/-- The order-`n` coefficient of a function on the affine coordinates. -/
def coeff (f : MvPolynomial σ k) (n : ℕ) : MvPolynomial P.Variable k :=
  PowerSeries.coeff n (aeval P.series f)

/-- Equations of the chart at every order and inverse equations for the chosen tests
(X l.6042–6052, 6147–6163). -/
def relations : Set (MvPolynomial P.Variable k) :=
  Set.range (fun en : P.equations × ℕ => P.coeff en.1 en.2) ∪
    Set.range (fun d : P.ordinary => P.coeff d 0 * X (.inr (.inl d)) - 1) ∪
    Set.range (fun d : P.first => P.coeff d 1 * X (.inr (.inr d)) - 1)

/-- The arc ring with the specified localization tests (X l.6090–6098, 6169–6173). -/
abbrev Ring := MvPolynomial P.Variable k ⧸ Ideal.span P.relations

/-- The actual coefficient in the localized arc ring. -/
def read (f : MvPolynomial σ k) (n : ℕ) : P.Ring :=
  Ideal.Quotient.mkₐ k (Ideal.span P.relations) (P.coeff f n)

/-- Each equation vanishes in every coefficient of the constructed ring. -/
theorem read_eq_zero (f : P.equations) (n : ℕ) : P.read f n = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Or.inl (Or.inl ⟨(f, n), rfl⟩)))

/-- Coefficient readings are additive. -/
theorem read_sub (f g : MvPolynomial σ k) (n : ℕ) :
    P.read (f - g) n = P.read f n - P.read g n := by
  simp only [read, coeff, map_sub]

/-- The formal inverse of an ordinary test really inverts its constant coefficient. -/
theorem ordinary_unit (f : P.ordinary) : IsUnit (P.read f 0) := by
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mkₐ k _ (X (.inr (.inl f)))) ?_
  apply sub_eq_zero.mp
  rw [read, ← map_mul, ← map_one (Ideal.Quotient.mkₐ k (Ideal.span P.relations)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inl (Or.inr ⟨f, rfl⟩)))

/-- The formal inverse of a final test really inverts its first coefficient. -/
theorem first_unit (f : P.first) : IsUnit (P.read f 1) := by
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mkₐ k _ (X (.inr (.inr f)))) ?_
  apply sub_eq_zero.mp
  rw [read, ← map_mul, ← map_one (Ideal.Quotient.mkₐ k (Ideal.span P.relations)), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Or.inr ⟨f, rfl⟩))

/-- The spectrum may be tested over an arbitrary coefficient algebra. -/
structure Point (R : Type*) [CommRing R] [Algebra k R] where
  /-- The formal arc in the ambient coordinates. -/
  val : σ → R⟦X⟧
  /-- The arc lies on the affine chart as a formal series. -/
  satisfies : ∀ f : P.equations, aeval val f.val = 0
  /-- Inverses of the ordinary localization tests. -/
  ordinaryInv : P.ordinary → R
  /-- The actual constant coefficients are invertible. -/
  ordinary_inv : ∀ d, PowerSeries.coeff 0 (aeval val d.val) * ordinaryInv d = 1
  /-- Inverses of the final first-jet tests. -/
  firstInv : P.first → R
  /-- The actual first coefficients are invertible. -/
  first_inv : ∀ d, PowerSeries.coeff 1 (aeval val d.val) * firstInv d = 1

variable {R : Type*} [CommRing R] [Algebra k R]

/-- Evaluate every ambient coefficient and inverse in an arc with marked tests. -/
def Point.evalVar (a : P.Point R) : P.Variable → R
  | .inl (v, n) => PowerSeries.coeff n (a.val v)
  | .inr (.inl d) => a.ordinaryInv d
  | .inr (.inr d) => a.firstInv d

/-- Coefficient evaluation commutes with substitution into the universal arc. -/
theorem mapUniversalSeries (e : MvPolynomial P.Variable k →ₐ[k] R) :
    (PowerSeries.mapAlgHom e).comp (aeval P.series) =
      aeval (fun v => PowerSeries.mk (fun n => e (X (.inl (v, n))))) := by
  ext v : 1
  simp only [AlgHom.comp_apply, aeval_X, PowerSeries.mapAlgHom_apply]
  exact PowerSeries.ext fun n => by
    simp only [PowerSeries.coeff_map, series, PowerSeries.coeff_mk, AlgHom.coe_toRingHom]

private theorem eval_coeff (a : P.Point R) (f : MvPolynomial σ k) (n : ℕ) :
    aeval (a.evalVar P) (P.coeff f n) = PowerSeries.coeff n (aeval a.val f) := by
  have h := DFunLike.congr_fun (mapUniversalSeries P (aeval (a.evalVar P))) f
  have hval : (fun v => PowerSeries.mk (fun n => PowerSeries.coeff n (a.val v))) = a.val :=
    funext fun v => PowerSeries.ext fun n => PowerSeries.coeff_mk n _
  simpa only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
    AlgHom.coe_toRingHom, aeval_X, Point.evalVar, hval, coeff] using
    congrArg (PowerSeries.coeff n) h

/-- An arbitrary arc on the chart with the marked inverses evaluates the constructed ring. -/
def Point.eval (a : P.Point R) : P.Ring →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval (a.evalVar P)) fun _ hf => by
    have hker : Ideal.span P.relations ≤ RingHom.ker (aeval (a.evalVar P)).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ((⟨⟨f, n⟩, rfl⟩ | ⟨d, rfl⟩) | ⟨d, rfl⟩)
      · simp [RingHom.mem_ker, eval_coeff, a.satisfies f]
      · simpa [RingHom.mem_ker, eval_coeff, Point.evalVar] using sub_eq_zero.mpr (a.ordinary_inv d)
      · simp [RingHom.mem_ker, eval_coeff, Point.evalVar, a.first_inv d]
    exact hker hf

/-- Evaluation of a polynomial representative. -/
theorem Point.eval_mk (a : P.Point R) (g : MvPolynomial P.Variable k) :
    a.eval P (Ideal.Quotient.mkₐ k (Ideal.span P.relations) g) = aeval (a.evalVar P) g := rfl

/-- Evaluation reads the coefficient of the same function at the same order. -/
@[simp] theorem Point.eval_read (a : P.Point R) (f : MvPolynomial σ k) (n : ℕ) :
    a.eval P (P.read f n) = PowerSeries.coeff n (aeval a.val f) :=
  eval_coeff P a f n

/-- A map from the constructed ring yields a formal arc with the specified inverses. -/
def Point.ofHom (f : P.Ring →ₐ[k] R) : P.Point R := by
  let q := Ideal.Quotient.mkₐ k (Ideal.span P.relations)
  let e := f.comp q
  have h (g : MvPolynomial σ k) (n : ℕ) :
      PowerSeries.coeff n (aeval
        (fun v => PowerSeries.mk (fun m => e (X (.inl (v, m))))) g) = e (P.coeff g n) := by
    rw [← DFunLike.congr_fun (mapUniversalSeries P e) g]
    simp only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map,
      AlgHom.coe_toRingHom, coeff]
  have kills (g : MvPolynomial P.Variable k) (hg : g ∈ P.relations) : e g = 0 :=
    (congrArg f (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg))).trans (map_zero f)
  refine ⟨fun v => PowerSeries.mk (fun n => e (X (.inl (v, n)))), ?_,
    fun d => e (X (.inr (.inl d))), ?_, fun d => e (X (.inr (.inr d))), ?_⟩
  · exact fun g => PowerSeries.ext fun n => by
      rw [h, map_zero]
      exact kills _ (Or.inl (Or.inl ⟨(g, n), rfl⟩))
  · intro d
    rw [h, ← map_mul]
    exact sub_eq_zero.mp (by
      simpa only [map_sub, map_one] using
        kills _ (Or.inl (Or.inr ⟨d, rfl⟩)))
  · intro d
    rw [h, ← map_mul]
    exact sub_eq_zero.mp (by
      simpa only [map_sub, map_one] using kills _ (Or.inr ⟨d, rfl⟩))

/-- Evaluating at the recovered arc gives back the original map. -/
theorem Point.eval_ofHom (f : P.Ring →ₐ[k] R) : (Point.ofHom P f).eval P = f := by
  apply Ideal.Quotient.algHom_ext
  ext v : 1
  rcases v with (⟨v, n⟩ | (d | d)) <;>
    simp only [AlgHom.comp_apply, Point.eval_mk, aeval_X, Point.ofHom, Point.evalVar,
      PowerSeries.coeff_mk]

/-- A point is determined by its formal arc. The inverse of each marked coefficient is unique. -/
@[ext] theorem Point.ext_val {a b : P.Point R} (h : a.val = b.val) : a = b := by
  cases a with
  | mk v hv o ho f hf =>
    cases b with
    | mk w hw p hp g hg =>
      cases h
      have hInv (x y z : R) (h₁ : x * y = 1) (h₂ : x * z = 1) : y = z :=
        calc y = y * (x * z) := by rw [h₂, mul_one]
          _ = (x * y) * z := by ac_rfl
          _ = z := by rw [h₁, one_mul]
      have ho' : o = p := funext fun d => hInv _ _ _ (ho d) (hp d)
      have hf' : f = g := funext fun d => hInv _ _ _ (hf d) (hg d)
      cases ho'
      cases hf'
      rfl

/-- The constructed ring represents arcs on the original chart with the indicated tests
(X l.6090–6101, 6147–6163). The test algebra can have nilpotents. -/
def pointsEquiv : (P.Ring →ₐ[k] R) ≃ P.Point R where
  toFun := Point.ofHom P
  invFun := Point.eval P
  left_inv := Point.eval_ofHom P
  right_inv a := Point.ext_val P (funext fun v => PowerSeries.ext fun n => by
    simp only [Point.ofHom, PowerSeries.coeff_mk, AlgHom.comp_apply, Point.eval_mk, aeval_X,
      Point.evalVar])

private theorem coeff_weight (f : MvPolynomial σ k) :
    ∀ n, IsWeightedHomogeneous P.weight (P.coeff f n) (n : ℤ) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    intro n
    rw [coeff, aeval_C, PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
    cases n with
    | zero => simpa using isWeightedHomogeneous_C P.weight a
    | succ n => simp [isWeightedHomogeneous_zero]
  | add f g hf hg =>
    intro n
    simpa [coeff] using (hf n).add (hg n)
  | mul_X f v hf =>
    intro n
    rw [coeff, map_mul, PowerSeries.coeff_mul, aeval_X]
    refine IsWeightedHomogeneous.sum _ _ _ fun p hp => ?_
    have hp' : (p.1 : ℤ) + (p.2 : ℤ) = n := by
      exact_mod_cast Finset.mem_antidiagonal.mp hp
    simpa only [coeff, series, PowerSeries.coeff_mk, weight, hp'] using
      (hf p.1).mul (isWeightedHomogeneous_X (R := k) P.weight (.inl (v, p.2)))

attribute [local instance] weightedGradedAlgebra

/-- The defining ideal is homogeneous for arc order, including after the first-jet
localization. Weight `n` gives the paper's `(h,q) = (-2n,2n)` (X l.6042–6052, 6072–6074). -/
theorem homogeneous_relations : (Ideal.span P.relations).IsHomogeneous
    (weightedHomogeneousSubmodule k P.weight) := by
  apply Ideal.homogeneous_span
  rintro _ ((⟨⟨f, n⟩, rfl⟩ | ⟨d, rfl⟩) | ⟨d, rfl⟩)
  · exact ⟨n, coeff_weight P f n⟩
  · refine ⟨0, ?_⟩
    have h := (coeff_weight P d 0).mul (isWeightedHomogeneous_X k P.weight (.inr (.inl d)))
    exact (show IsWeightedHomogeneous P.weight _ 0 by simpa [weight] using h).sub
      (isWeightedHomogeneous_one k P.weight)
  · refine ⟨0, ?_⟩
    have h := (coeff_weight P d 1).mul (isWeightedHomogeneous_X k P.weight (.inr (.inr d)))
    exact (show IsWeightedHomogeneous P.weight _ 0 by simpa [weight] using h).sub
      (isWeightedHomogeneous_one k P.weight)

open DirectSum

/-- The weight-`n` component of the constructed ring. -/
def homogeneousPart (n : ℤ) : Submodule k P.Ring :=
  (weightedHomogeneousSubmodule k P.weight n).map
    (Ideal.Quotient.mkₐ k (Ideal.span P.relations)).toLinearMap

private def quotientOfWeight (n : ℤ) :
    weightedHomogeneousSubmodule k P.weight n →ₗ[k] P.homogeneousPart n :=
  ((Ideal.Quotient.mkₐ k (Ideal.span P.relations)).toLinearMap.comp
    (weightedHomogeneousSubmodule k P.weight n).subtype).codRestrict _
      fun x => Submodule.mem_map.mpr ⟨x, x.property, rfl⟩

private def reduceWeights : MvPolynomial P.Variable k →ₗ[k] ⨁ n : ℤ, P.homogeneousPart n :=
  (DirectSum.lmap P.quotientOfWeight).comp
    (DirectSum.decomposeLinearEquiv (weightedHomogeneousSubmodule k P.weight)).toLinearMap

private theorem reduceWeights_kills (f : MvPolynomial P.Variable k)
    (hf : f ∈ Ideal.span P.relations) : P.reduceWeights f = 0 := by
  apply DFinsupp.ext
  intro n
  apply Subtype.ext
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (P.homogeneous_relations n hf)

private def quotientWeights : P.Ring →+ ⨁ n : ℤ, P.homogeneousPart n where
  toFun := Quotient.lift P.reduceWeights fun f g h => by
    change Submodule.quotientRel (Ideal.span P.relations) f g at h
    rw [Submodule.quotientRel_def] at h
    exact sub_eq_zero.mp ((map_sub P.reduceWeights f g).symm.trans (P.reduceWeights_kills _ h))
  map_zero' := map_zero P.reduceWeights
  map_add' x y := Quotient.inductionOn₂ x y fun f g => map_add P.reduceWeights f g

private theorem quotientWeights_mk (f : MvPolynomial P.Variable k) :
    P.quotientWeights (Ideal.Quotient.mkₐ k (Ideal.span P.relations) f) = P.reduceWeights f := rfl

/-- The quotient has an internal direct sum grading, with positive jet weights and
negative weights for inverse first coefficients (X l.6042–6052, 6072–6074). -/
theorem homogeneousPart_isInternal : DirectSum.IsInternal P.homogeneousPart := by
  have d : DirectSum.Decomposition P.homogeneousPart := by
    refine ⟨P.quotientWeights, ?_, ?_⟩
    · intro x
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span P.relations) x
      rw [quotientWeights_mk]
      have h : (DirectSum.coeAddMonoidHom P.homogeneousPart).comp
            (DirectSum.lmap P.quotientOfWeight).toAddMonoidHom =
          (Ideal.Quotient.mk (Ideal.span P.relations)).toAddMonoidHom.comp
            (DirectSum.coeAddMonoidHom (weightedHomogeneousSubmodule k P.weight)) := by
        apply DirectSum.addHom_ext
        intro n x
        simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
          DirectSum.lmap_of, DirectSum.coeAddMonoidHom_of]
        rfl
      change (DirectSum.coeAddMonoidHom P.homogeneousPart) (P.reduceWeights f) = _
      have he := DFunLike.congr_fun h
        (DirectSum.decompose (weightedHomogeneousSubmodule k P.weight) f)
      have hl := (DirectSum.decompose (weightedHomogeneousSubmodule k P.weight)).left_inv f
      change (DirectSum.coeAddMonoidHom (weightedHomogeneousSubmodule k P.weight))
        (DirectSum.decompose (weightedHomogeneousSubmodule k P.weight) f) = f at hl
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hl] at he
      exact he
    · refine DFunLike.congr_fun (show P.quotientWeights.comp
          (DirectSum.coeAddMonoidHom P.homogeneousPart) = AddMonoidHom.id _ from ?_)
      apply DirectSum.addHom_ext
      intro n x
      obtain ⟨f, hf, hfx⟩ := Submodule.mem_map.mp x.property
      have hx : P.quotientOfWeight n ⟨f, hf⟩ = x := Subtype.ext hfx
      rw [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply, ← hx]
      change P.quotientWeights (Ideal.Quotient.mkₐ k (Ideal.span P.relations) f) = _
      rw [quotientWeights_mk]
      change DirectSum.lmap P.quotientOfWeight
        (DirectSum.decompose (weightedHomogeneousSubmodule k P.weight) f) = _
      rw [DirectSum.decompose_of_mem _ hf, DirectSum.lmap_of]
  exact DirectSum.Decomposition.isInternal P.homogeneousPart

/-- The internal grading respects multiplication (X l.6072–6074). -/
@[instance_reducible]
def gradedAlgebra : GradedAlgebra P.homogeneousPart where
  toDecomposition := P.homogeneousPart_isInternal.chooseDecomposition
  one_mem := Submodule.mem_map.mpr ⟨1, isWeightedHomogeneous_one k P.weight,
    map_one (Ideal.Quotient.mkₐ k (Ideal.span P.relations))⟩
  mul_mem := by
    intro i j x y hx hy
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hy
    refine Submodule.mem_map.mpr
      ⟨f * g, ?_, map_mul (Ideal.Quotient.mkₐ k (Ideal.span P.relations)) f g⟩
    exact IsWeightedHomogeneous.mul hf hg

/-- The order-`n` reading has weight `n`, corresponding to bidegree `(-2n,2n)`
(X l.6072–6074). -/
theorem read_mem_homogeneousPart (f : MvPolynomial σ k) (n : ℕ) :
    P.read f n ∈ P.homogeneousPart (n : ℤ) :=
  Submodule.mem_map.mpr ⟨_, coeff_weight P f n, rfl⟩

/-- A formal arc substitution is graded if the coefficient and inverse readings
of its generators have their prescribed orders (X l.6072–6089). -/
theorem Point.eval_homogeneous {τ : Type*} (Q : ArcPresentation k τ)
    (a : P.Point Q.Ring) (ha : ∀ v, a.evalVar P v ∈ Q.homogeneousPart (P.weight v))
    {n : ℤ} {x : P.Ring} (hx : x ∈ P.homogeneousPart n) :
    a.eval P x ∈ Q.homogeneousPart n := by
  let := Q.gradedAlgebra
  obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.mp hx
  change a.eval P (Ideal.Quotient.mkₐ k (Ideal.span P.relations) f) ∈ Q.homogeneousPart n
  rw [Point.eval_mk]
  let ev : MvPolynomial P.Variable k →ₐ[k] Q.Ring := aeval (a.evalVar P)
  refine IsWeightedHomogeneous.induction_on
    (motive := fun p _ => ev p ∈ Q.homogeneousPart n) ?_ ?_ ?_ hf
  · rw [map_zero]
    exact zero_mem _
  · intro p q _ _ hp hq
    rw [map_add]
    exact add_mem hp hq
  · intro d r hd
    change aeval (a.evalVar P) (monomial d r) ∈ Q.homogeneousPart n
    rw [aeval_monomial, ← hd, Finsupp.weight_apply]
    simpa only [zero_add, Finsupp.sum, Finsupp.prod] using
      SetLike.mul_mem_graded (SetLike.algebraMap_mem_graded Q.homogeneousPart r)
        (SetLike.prod_pow_mem_graded Q.homogeneousPart P.weight (a.evalVar P) d fun v _ => ha v)

end ArcPresentation

end ExoticS4
