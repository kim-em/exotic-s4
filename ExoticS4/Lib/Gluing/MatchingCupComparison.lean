module

public import ExoticS4.Lib.Gluing.EquatorialCap
public import ExoticS4.Lib.Gluing.LeeBendMarkingBridge
public import ExoticS4.Lib.Homological.GComplexRetractKoszulAssembly
public import ExoticS4.Lib.Lasagna.SkeinLasagnaSphereAssembly
public import ExoticS4.Lib.Movie.RoundedMatchingReference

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

open Movie.RoundedMatching in
/-- Identify a subset of dotted matching circles with a subset of the components
of the planar carrier (F l.1203–1206, 1217–1219). -/
def matchingCupDotsEquiv {m : ℕ} (a b : Matching m) :
    MatchingCupDots k P a b ≃ Finset (_root_.ConnectedComponents (carrier a b)) := by
  have h : (arcGenerator (k := k) P b).perm⁻¹ * (arcGenerator P a).perm = a.evenPerm b :=
    Equiv.ext fun i => Subtype.ext (roundedDiagram_next (k := k) P a b i)
  exact Equiv.finsetCongr ((Equiv.cast (congrArg
    (fun p => Quotient (Perm.SameCycle.setoid p)) h)).trans (componentsEquiv a b))

open Movie.RoundedMatching in
/-- At arity at least two the transported matching cups form a basis on the
chosen spherical round, indexed by dot subsets of its actual planar components
(F l.1217–1231, 1296–1299). -/
def roundedCupBasis {m : ℕ} (a b : Matching (m + 2)) :
    Module.Basis (Finset (_root_.ConnectedComponents (carrier a b))) k
      ((reference (k := k) P (Movie.RoundedMatching.round a b)).2.val.diagram.linkComplex).H :=
  ((matchingCupBasis hT a b).map (referenceBend P hT a b)).reindex
    (matchingCupDotsEquiv (k := k) (P := P) a b)

open Movie.RoundedMatching in
/-- A rounded cup with dot subset `S` has degree `(0, -c + 2 |S|)`, where
`c` is the number of circles (F l.1229–1231). -/
theorem roundedCupBasis_mem_Hdeg {m : ℕ} (a b : Matching (m + 2))
    (S : Finset (_root_.ConnectedComponents (carrier a b))) :
    roundedCupBasis hT a b S ∈
      ((reference (k := k) P (Movie.RoundedMatching.round a b)).2.val.diagram.linkComplex).Hdeg
        0 (-(a.circleCount b : ℤ) + 2 * S.card) := by
  let T := (matchingCupDotsEquiv (k := k) (P := P) a b).symm S
  have hTcard : T.card = S.card := Finset.card_map _
  simp only [roundedCupBasis, Module.Basis.reindex_apply, Module.Basis.map_apply, ← hTcard]
  let q : ℤ := ((m + 2 : ℕ) : ℤ) - a.circleCount b + 2 * T.card
  have hq : -(a.circleCount b : ℤ) + 2 * T.card = q - ((m + 2 : ℕ) : ℤ) := by omega
  rw [hq, ← referenceBend_grade P hT a b 0 q]
  exact ⟨_, matchingCupBasis_mem_Hdeg hT a b T, rfl⟩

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

/-- The cap of an ordinary ball representative evaluates with the signed
label of that representative at the designated input (F l.1299–1302). -/
theorem capEvaluation_mk (C : BallFilling L.algebra.H FramedLink.empty) (i : Fin C.n)
    (B : BallFilling L.algebra.H (C.link i)) :
    L.capEvaluation C i rfl (Skein.mk B) =
      (Lasagna.SkeinLasagnaSphereAssembly.emptyLinkEquiv L).symm
        (L.algebra.ev (C.updateLabel i (L.algebra.ev B))) := by
  simp only [capEvaluation, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Skein.ballEquiv_mk]
  rfl

/-- The actual equatorial cap as a scalar-valued functional on ordinary
rounded one-circle skeins (F l.1219–1227, 1299–1302). -/
def equatorialCapEvaluation :
    Skein L.algebra E4 stdOrientation equatorialUnknot.toSurfaceData →ₗ[k] k :=
  L.capEvaluation (Filling.equatorialCap (0 : L.algebra.H equatorialUnknot)) (0 : Fin 1) rfl

/-- The equatorial closing test inserts the signed cup evaluation in the
unique hole of the explicit cap (F l.1219–1227, 1299–1302). -/
theorem equatorialCapEvaluation_mk (B : BallFilling L.algebra.H equatorialUnknot) :
    L.equatorialCapEvaluation (Skein.mk B) =
      (Lasagna.SkeinLasagnaSphereAssembly.emptyLinkEquiv L).symm
        (L.algebra.ev (Filling.equatorialCap (L.algebra.ev B))) := by
  let C := Filling.equatorialCap (0 : L.algebra.H equatorialUnknot)
  let i : Fin C.n := ⟨0, Nat.zero_lt_succ 0⟩
  refine (L.capEvaluation_mk C i B).trans ?_
  have hl : Function.update (fun _ : Fin 1 => (0 : L.algebra.H equatorialUnknot))
      (0 : Fin 1) (L.algebra.ev B) = fun _ => L.algebra.ev B := by
    funext j
    rw [Subsingleton.elim j 0, Function.update_self]
  have he : C.updateLabel i (L.algebra.ev B) = Filling.equatorialCap (L.algebra.ev B) := by
    exact congrArg (fun label => { C with label := label }) hl
  exact congrArg ((Lasagna.SkeinLasagnaSphereAssembly.emptyLinkEquiv L).symm ∘ L.algebra.ev) he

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

section Sewing

variable (G : DerivedGluingTheory k) {m : ℕ} (a b c : Matching m)

local notation "w" => G.gl2.web


/-- For an independently prescribed bilinear sewing of rounded matching
skeins, complementary cap evaluations on pairs of basis cups suffice to
prove ordered composition on all ordinary arrows (F l.1299–1302). -/
theorem unbend_sew_of_cap_evaluations {ι₁ ι₂ ι₃ : Type} [DecidableEq ι₃]
    (first : Module.Basis ι₁ k (((G.gl2.disk m).Hom (w b) (w c)).H))
    (second : Module.Basis ι₂ k (((G.gl2.disk m).Hom (w a) (w b)).H))
    (out : Module.Basis ι₃ k (((G.gl2.disk m).Hom (w a) (w c)).H))
    (sew : Rounded G b c →ₗ[k] Rounded G a b →ₗ[k] Rounded G a c)
    (cap : ι₃ → Rounded G a c →ₗ[k] k) (sign : ι₃ → kˣ)
    (pairing : ∀ i j, cap i ((unbend G a c).symm (out j)) =
      if i = j then (sign i : k) else 0)
    (tests : ∀ i j t,
      cap t (sew ((unbend G b c).symm (first i)) ((unbend G a b).symm (second j))) =
        cap t ((unbend G a c).symm
          ((G.gl2.disk m).cohomologyCategory.compL (w a) (w b) (w c) (first i) (second j))))
    (x : Rounded G b c) (y : Rounded G a b) :
    unbend G a c (sew x y) =
      (G.gl2.disk m).cohomologyCategory.compL (w a) (w b) (w c)
        (unbend G b c x) (unbend G a b y) := by
  let comp := (G.gl2.disk m).cohomologyCategory.compL (w a) (w b) (w c)
  let e := unbend G a c
  have h : sew.compl₁₂ (unbend G b c).symm.toLinearMap (unbend G a b).symm.toLinearMap =
      comp.compr₂ e.symm.toLinearMap := by
    apply first.ext
    intro i
    apply second.ext
    intro j
    exact eq_of_cap_evaluations out e.symm cap sign pairing (tests i j)
  have hxy := LinearMap.congr_fun (LinearMap.congr_fun h (unbend G b c x)) (unbend G a b y)
  simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply] at hxy
  exact (congrArg e hxy).trans (e.apply_symm_apply _)

end Sewing

end MarkedMeridionalCut

namespace ArcDiskGluingInputs

variable {hT} (I : ArcDiskGluingInputs P hT)

local notation "G" => I.toDerivedGluingTheory

open MarkedMeridionalCut Gl2DiskTheory

local notation "arc" => Matching.oneArc

/-- Ordinary ball fillings on the realized one-arc boundary. The optional
state labels a separate ball at the mark; without a state the filling is
the undotted cup (F l.1217–1219, 1294–1302). -/
def oneArcCupFilling
    (dot : Option (I.toFunctorialGl2Theory.linkHomology equatorialUnknot)) :
    BallFilling I.toFunctorialGl2Theory.linkHomology (I.round arc arc) :=
  let h : I.round arc arc = equatorialUnknot := I.round_oneArc
  h.symm ▸ dot.elim (Filling.equatorialCup I.toFunctorialGl2Theory.linkHomology)
    Filling.markedEquatorialCup

/-- The geometric undotted cap test on the actual one-arc rounded disk of
the arc input (F l.1219–1227, 1299–1302). -/
def oneArcCapEvaluation : Rounded G arc arc →ₗ[k] k := by
  change Skein I.toDerivedGluingTheory.lasagna.algebra E4 stdOrientation
    (I.round arc arc).toSurfaceData →ₗ[k] k
  have h : I.round arc arc = equatorialUnknot := I.round_oneArc
  rw [h]
  exact I.toDerivedGluingTheory.lasagna.equatorialCapEvaluation

/-- After the coefficient bend, the dotted cup has closed quantum degree
`-c + 2 |S|` in the realized rounded link (F l.1229–1231). -/
theorem bend_matchingCupBasis_mem_Hdeg {m : ℕ} (a b : Matching m)
    (S : MatchingCupDots k P a b) :
    I.bend a b (matchingCupBasis hT a b S) ∈
      (I.toFunctorialGl2Theory.linkComplex (I.round a b)).Hdeg 0
        (-(a.circleCount b : ℤ) + 2 * S.card) := by
  let q : ℤ := (m : ℤ) - a.circleCount b + 2 * S.card
  have hq : -(a.circleCount b : ℤ) + 2 * S.card = q + -(m : ℤ) := by
    dsimp [q]
    ring
  rw [hq, ← I.toDerivedGluingTheory_bend_grade a b 0 q]
  exact ⟨_, matchingCupBasis_mem_Hdeg hT a b S, rfl⟩

/-- At a realized matching boundary the ordinary rounded four-ball has
the total matching rank (F Lemma 2.2, l.1203–1208, 1265–1269). The framed
link is the one in the supplied arc movie geometry. -/
theorem rounded_finrank {m : ℕ} (a b : Matching m) :
    Module.finrank k (Rounded G a b) = 2 ^ a.circleCount b := by
  classical
  let : Fintype (MatchingCupDots k P a b) := Fintype.ofFinite _
  let evaluation : Rounded G a b ≃ₗ[k]
      I.toFunctorialGl2Theory.linkHomology (I.round a b) := Skein.ballEquiv _ _
  rw [evaluation.finrank_eq, (I.bend a b).symm.finrank_eq]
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
