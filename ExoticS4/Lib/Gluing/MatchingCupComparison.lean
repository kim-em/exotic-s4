module

public import ExoticS4.Lib.Gluing.LeeBendMarkingBridge
public import ExoticS4.Lib.Homological.GComplexRetractKoszulAssembly
public import ExoticS4.Lib.Lasagna.SkeinLasagnaSphereAssembly

/-!
# The comparison by complementary caps for rounded matching Homs

For F Lemma 2.2 (l.1201–1231), the reduced matching Hom has a basis indexed
by dot subsets of the circles of the relative matching. A test on a
geometric cup consists of inserting its evaluated label in a prescribed
cap and evaluating in the normalized empty-link line. If the complementary
cap matrix is diagonal with unit entries, the geometric cups give a faithful
comparison. Equality of the same signed evaluations calibrates the bend used
in the meridional cut (F l.1294–1302).
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4

open Gl2 Gl2.Tangle CategoryTheory Equiv

variable {k R : Type} [Field k] [CommRing R] [Algebra k R] [Invertible (2 : R)]
  {P : Pigments R} (hT : Transcendental k P.teeVal)

namespace Gl2DiskTheory

variable (P k) in
/-- Subsets of the circles of the relative matching, specifying the dots on
the cups in F Lemma 2.2 (l.1217–1219). -/
abbrev MatchingCupDots {m : ℕ} (a b : Matching m) :=
  Finset (Quotient (Perm.SameCycle.setoid
    ((arcGenerator (k := k) P b).perm⁻¹ * (arcGenerator (k := k) P a).perm)))

/-- The reduced dotted matching foams as a basis of the actual disk Hom on
cohomology (F Lemma 2.2, l.1217–1231). -/
def matchingCupBasis {m : ℕ} (a b : Matching m) :
    Module.Basis (MatchingCupDots k P a b) k
      (((arc P hT).disk m).Hom a b).H :=
  (Arc₀.dotted₀Basis hT (arcGenerator P a) (arcGenerator P b)).map
    (Homological.GComplexRetractKoszulAssembly.zeroDiffCohomologyEquiv
      (Arc₀.homComplex hT (arcGenerator P a) (arcGenerator P b)) rfl)

/-- The dot subset has the open cup degree of F l.1229–1231 before the
rounding shift. -/
theorem matchingCupBasis_mem_Hdeg {m : ℕ} (a b : Matching m) (S : MatchingCupDots k P a b) :
    matchingCupBasis hT a b S ∈ (((arc P hT).disk m).Hom a b).Hdeg 0
      ((m : ℤ) - a.circleCount b + 2 * S.card) := by
  let A := arcGenerator (k := k) P a
  let B := arcGenerator (k := k) P b
  let C := Arc₀.homComplex hT A B
  simp only [matchingCupBasis, Module.Basis.map_apply, Arc₀.dotted₀Basis, Module.Basis.mk_apply]
  change C.cls (Arc₀.dotted₀ hT A B S) rfl ∈ C.Hdeg 0 _
  apply C.cls_mem_Hdeg rfl
  change Arc₀.dotted₀ hT A B S ∈ if (0 : ℤ) = 0 then Arc₀.homDeg hT A B _ else ⊥
  rw [ite_eq_left rfl, Arc₀.homDeg_eq_span_image]
  exact Submodule.subset_span ⟨S, by
    simp only [Set.mem_ofPred_eq, Arc₀.degree, A, B, Matching.card_evens a, Matching.circles_toArc],
    rfl⟩

/-- The number of dot subsets is the total matching rank (F l.1203–1208). -/
theorem card_matchingCupDots {m : ℕ} (a b : Matching m) :
    Nat.card (MatchingCupDots k P a b) = 2 ^ a.circleCount b := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_finset]
  exact congrArg (2 ^ ·) (Matching.circles_toArc a b P k (Classical.choice ⟨a⟩))

end Gl2DiskTheory

namespace LasagnaTheory

variable (L : LasagnaTheory k) {ℓ : FramedLink}

/-- Close an ordinary rounded skein by placing its label in the designated
input of a cap filling. Evaluate using the empty filling as the unit of the
vacuum line (F l.1219–1227, 1299–1302). -/
def capEvaluation (C : BallFilling L.algebra.H FramedLink.empty)
    (i : Fin C.n) (hi : C.link i = ℓ) :
    Skein L.algebra E4 stdOrientation ℓ.toSurfaceData →ₗ[k] k :=
  let scalar := Lasagna.SkeinLasagnaSphereAssembly.emptyLinkEquiv L
  scalar.symm.toLinearMap.comp
    ((show L.algebra.H ℓ →ₗ[k] L.algebra.H FramedLink.empty from by
      subst ℓ
      exact
        { toFun := fun v => L.algebra.ev (C.updateLabel i v)
          map_add' := L.algebra.ev_update_add C i
          map_smul' := L.algebra.ev_update_smul C i }).comp
      (Skein.ballEquiv L.algebra ℓ).toLinearMap)

end LasagnaTheory

namespace MarkedMeridionalCut

variable {ι V W : Type} [DecidableEq ι] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

private theorem cap_comp_cupComparison (B : Module.Basis ι k V) (cup : ι → W)
    (cap : ι → W →ₗ[k] k) (sign : ι → kˣ)
    (pairing : ∀ i j, cap i (cup j) = if i = j then (sign i : k) else 0) (i : ι) :
    (cap i).comp (B.constr k cup) = (sign i : k) • B.coord i := by
  apply B.ext
  intro j
  simp only [LinearMap.comp_apply, Module.Basis.constr_basis, pairing, LinearMap.smul_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- Complementary caps with the given signed diagonal entries detect every
linear combination of the coefficient cups in the geometric state space
(F Lemma 2.2, l.1219–1227). The cap with index `i` carries the dots
complementary to the cup at `i`. -/
theorem cupComparison_injective (B : Module.Basis ι k V) (cup : ι → W)
    (cap : ι → W →ₗ[k] k) (sign : ι → kˣ)
    (pairing : ∀ i j, cap i (cup j) = if i = j then (sign i : k) else 0) :
    Function.Injective (B.constr k cup) := by
  intro x y h
  apply B.repr.injective
  ext i
  have hc := cap_comp_cupComparison B cup cap sign pairing i
  exact mul_left_cancel₀ (Units.ne_zero (sign i))
    ((LinearMap.congr_fun hc x).symm.trans
      ((congrArg (cap i) h).trans (LinearMap.congr_fun hc y)))

/-- A rounded cup comparison is a linear equivalence when the geometric
state space has the matching rank and its prescribed complementary caps have
the signed diagonal evaluations (F Lemma 2.2, l.1219–1231). -/
def cupComparisonEquiv [Fintype ι] [FiniteDimensional k W] (B : Module.Basis ι k V) (cup : ι → W)
    (cap : ι → W →ₗ[k] k) (sign : ι → kˣ)
    (pairing : ∀ i j, cap i (cup j) = if i = j then (sign i : k) else 0)
    (rank : Module.finrank k W = Fintype.card ι) : V ≃ₗ[k] W :=
  letI : FiniteDimensional k V := Module.Finite.of_basis B
  (B.constr k cup).linearEquivOfInjective (cupComparison_injective B cup cap sign pairing)
    ((Module.finrank_eq_card_basis B).trans rank.symm)

/-- Equality against all prescribed complementary caps detects equality of
rounded skeins when those caps pair diagonally with a basis
(F Lemma 2.2, l.1219–1227). -/
theorem eq_of_cap_evaluations (B : Module.Basis ι k V) (e : V ≃ₗ[k] W)
    (cap : ι → W →ₗ[k] k) (sign : ι → kˣ)
    (pairing : ∀ i j, cap i (e (B j)) = if i = j then (sign i : k) else 0)
    {x y : W} (h : ∀ i, cap i x = cap i y) : x = y := by
  have he : B.constr k (fun i => e (B i)) = e.toLinearMap :=
    B.ext fun i => B.constr_basis k _ i
  apply e.symm.injective
  apply B.repr.injective
  ext i
  have hc := cap_comp_cupComparison B _ cap sign pairing i
  rw [he] at hc
  have hx := LinearMap.congr_fun hc (e.symm x)
  have hy := LinearMap.congr_fun hc (e.symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply] at hx hy
  exact mul_left_cancel₀ (Units.ne_zero (sign i)) (hx.symm.trans ((h i).trans hy))

end MarkedMeridionalCut

namespace ArcDiskGluingInputs

variable {hT} (I : ArcDiskGluingInputs P hT)

local notation "G" => I.toDerivedGluingTheory

open MarkedMeridionalCut Gl2DiskTheory

/-- At a realized matching boundary the ordinary rounded four-ball has
the total matching rank (F Lemma 2.2, l.1203–1208, 1265–1269). The framed
link is the one in the supplied arc movie geometry. -/
theorem rounded_finrank {m : ℕ} (a b : Matching m) :
    Module.finrank k (Rounded G a b) = 2 ^ a.circleCount b := by
  classical
  let : Fintype (MatchingCupDots k P a b) := Fintype.ofFinite _
  rw [(unbend G a b).finrank_eq]
  change Module.finrank k (((Gl2DiskTheory.arc P hT).disk m).Hom a b).H = _
  rw [Module.finrank_eq_card_basis (matchingCupBasis hT a b), ← Nat.card_eq_fintype_card]
  exact card_matchingCupDots (P := P) (k := k) a b

open Classical in
/-- At a realized matching boundary, the map sending each reduced
matching cup to its specified ordinary ball filling is an isomorphism
once the complementary cap evaluations have been computed
(F Lemma 2.2, l.1217–1231, 1294–1302). -/
def matchingCupComparison {m : ℕ} (a b : Matching m)
    (cup : MatchingCupDots k P a b →
      BallFilling I.toFunctorialGl2Theory.linkHomology (I.round a b))
    (cap : MatchingCupDots k P a b → Rounded G a b →ₗ[k] k)
    (sign : MatchingCupDots k P a b → kˣ)
    (pairing : ∀ i j, cap i (Skein.mk (cup j)) = if i = j then (sign i : k) else 0) :
    (((Gl2DiskTheory.arc P hT).disk m).Hom a b).H ≃ₗ[k] Rounded G a b := by
  letI : Fintype (MatchingCupDots k P a b) := Fintype.ofFinite _
  let B := matchingCupBasis hT a b
  letI : FiniteDimensional k (((Gl2DiskTheory.arc P hT).disk m).Hom a b).H :=
    Module.Finite.of_basis B
  let e : Rounded G a b ≃ₗ[k] (((Gl2DiskTheory.arc P hT).disk m).Hom a b).H := unbend G a b
  letI : FiniteDimensional k (Rounded G a b) := Module.Finite.equiv e.symm
  exact cupComparisonEquiv B (fun j => Skein.mk (cup j)) cap sign pairing
    (e.finrank_eq.trans (Module.finrank_eq_card_basis B))

open Classical in
/-- The same signed matrix on the actual cups and on the coefficient
cups identifies the chosen geometric bend in the meridional comparison
(F l.1219–1227, 1294–1302). -/
def calibratedOfMatchingCaps
    (cup : ∀ {m : ℕ} (a b : Matching m), MatchingCupDots k P a b →
      BallFilling I.toFunctorialGl2Theory.linkHomology (I.round a b))
    (cap : ∀ {m : ℕ} (a b : Matching m), MatchingCupDots k P a b →
      Rounded G a b →ₗ[k] k)
    (sign : ∀ {m : ℕ} (a b : Matching m), MatchingCupDots k P a b → kˣ)
    (cupEval : ∀ {m : ℕ} (a b : Matching m) i j,
      cap a b i (Skein.mk (cup a b j)) = if i = j then (sign a b i : k) else 0)
    (coeffEval : ∀ {m : ℕ} (a b : Matching m) i j,
      cap a b i ((unbend G a b).symm (matchingCupBasis hT a b j)) =
        if i = j then (sign a b i : k) else 0) :
    CalibratedArcGluingPackage P hT := by
  refine CalibratedArcGluingPackage.ofArcBendReads I
    (fun a b => MatchingCupDots k P a b) (fun a b j => matchingCupBasis hT a b j)
    cup (fun a b => (matchingCupBasis hT a b).span_eq) ?_
  intro m a b j
  have hj := eq_of_cap_evaluations (matchingCupBasis hT a b) (unbend G a b).symm
    (cap a b) (sign a b) (coeffEval a b) (x := (unbend G a b).symm (matchingCupBasis hT a b j))
    (y := Skein.mk (cup a b j)) fun i => (coeffEval a b i j).trans (cupEval a b i j).symm
  let e : Rounded G a b ≃ₗ[k] (((Gl2DiskTheory.arc P hT).disk m).Hom a b).H := unbend G a b
  have hc := (e.apply_symm_apply (matchingCupBasis hT a b j)).symm.trans (congrArg e hj)
  exact (congrArg (I.bend a b) hc).trans (unbend_mk G a b (cup a b j))

end ArcDiskGluingInputs
end ExoticS4
