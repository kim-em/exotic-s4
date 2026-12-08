module

public import ExoticS4.Lib.Algebra.Support
public import ExoticS4.Lib.Gluing.ThomFootOrientation
public import ExoticS4.Lib.Gluing.WidthRelativePrime
public import ExoticS4.Lib.Homological.DGCat.ChangeOfSewing
public import ExoticS4.Lib.Homological.DGCat.WidthQuotientDiagonal
public import ExoticS4.Paper.SewingWidthTuple
public import ExoticS4.Lib.Gluing.SweepAlgebra.MarkedCoefficients
public import ExoticS4.Paper.Characters.ExternalIntegrality

/-!
# Positive width at a common signed string prime

The remaining geometric data for the field case of X 2223–2245 concern
the enhanced quotient of the geometric stage and the signed coefficients
of its two actual Kan-extended caps. Only nonempty positive even stages
are tested. The relative term is formed over the cohomology category as in
F 3017–3033.
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedInitialSewing

open DGCat GComplex Strict

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {T : ThomModel} {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
    {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T} (S : MarkedInitialSewing Y P)

/-- The current geometric width stage and its inclusion in the marked face
category (X 2223–2225). -/
abbrev tupleStage (n : ℕ) := S.localized.fullSubcategory (fun a => S.widthIndex a ≤ n)

/-- The ambient inclusion supplies both cap restrictions on the stage (X 2224–2228). -/
abbrev tupleStageMap (n : ℕ) := S.localized.fullInclusion (fun a => S.widthIndex a ≤ n)

/-- The width quotient on geometric generators, specified by the dg quotient
module criterion. The perfect completion can be taken after the Hom test
(`widthPairingCompletedQuotient`, X 2224–2228). -/
structure GeometricWidthQuotient (n : ℕ) where
  /-- Enhancement of the quotient on its original generators. -/
  target : DGCat k
  /-- Projection from the larger width stage. -/
  projection : DGFunctor (S.tupleStage (n+1)) target
  /-- Work on the original generators before passing to the perfect hull. -/
  generators : Function.Surjective projection.obj
  /-- Contracting homotopies of the killed identities. -/
  contract : ∀ c, let d := projection.obj ((S.tupleInclusion n).obj c)
    ∃ h, (target.Hom d d).d h = target.id d
  /-- The cone of each covariant Hom map is recovered by derived induction
  from the smaller stage (Drinfeld, Proposition 1.4). -/
  induced : ∀ a b, ((S.tupleInclusion n).relativeAugApp (projection.leftCofiber a) b).QuasiIso

variable {S}

/-- The quotient sewing uses Kan extensions of the actual two geometric caps,
with no representability condition (X 2224–2228). -/
abbrev GeometricWidthQuotient.pos {n : ℕ} (V : S.GeometricWidthQuotient n) :=
  V.projection.induceRight ((S.tupleStageMap (n+1)).restrictRight S.pos)

/-- The negative Kan extension on the same quotient (X 2241–2242). -/
abbrev GeometricWidthQuotient.neg {n : ℕ} (V : S.GeometricWidthQuotient n) :=
  V.projection.induceLeft ((S.tupleStageMap (n+1)).restrictLeft S.neg)

/-- Evaluate the signed sweep coefficients of one actual face in the common
string ring. The equations are those read on this face after the cable,
polygon, and page identifications (X 2044–2084). -/
structure SignedFaceSymbols {cut : Cut K.X} {face : FaceTheory k K.o cut T}
    {geo : SweepFaceGeometry face} (W : SweepTheory k face geo)
    (p : geo.geometry.AdaptedPresentation) (A : Type) [CommRing A] where
  /-- The additive reading in this string ring of the actual signed coefficients at colour `j`. -/
  record : ∀ j, W.coefficientGroup p j →+ A
  /-- The face relations written in the marked word, colour and Laurent-order variables. -/
  equations : Set (MvPolynomial (geo.Word × Fin geo.geometry.numColors × ℤ) A)

variable {cut : Cut K.X} {face : FaceTheory k K.o cut T} {geo : SweepFaceGeometry face}
    {W : SweepTheory k face geo} {p : geo.geometry.AdaptedPresentation} {A : Type} [CommRing A]

/-- The signed reading of a word at its marked object, including orientation
and lift. A collar uses the cut word by `SweepTheory.collarReading_class`. -/
def SignedFaceSymbols.symbol (Z : SignedFaceSymbols (K := K) W p A)
    (g : geo.Word) (j : Fin geo.geometry.numColors) (e : ℤ) : A :=
  Z.record j (W.coefficient p j g e)

/-- Evaluate all equations using the same coefficient maps as the sweep. -/
def SignedFaceSymbols.ideal (Z : SignedFaceSymbols (K := K) W p A) : Ideal A :=
  Ideal.span ((MvPolynomial.eval (fun u => Z.symbol u.1 u.2.1 u.2.2)) '' Z.equations)

omit [CharZero k] in
/-- Cap and Hom equations can be checked before extending the two coefficients.
For each polynomial it suffices to realize its signed reading by a locally
nilpotent scalar on one incident factor, provided the string prime contracts
to that factor's support (F 3001–3007, X 2238–2243). -/
theorem SignedFaceSymbols.locallyNilpotent_of_factors
    (Z : SignedFaceSymbols (K := K) W p A) (H : ModuleCat.{0} A)
    {ι : Type} (R : ι → CommRingCat.{0}) (N : ∀ j, ModuleCat.{0} (R j))
    (φ : ∀ j, R j →+* A)
    (supports : ∀ q ∈ Module.support A H, ∀ j, q.comap (φ j) ∈ Module.support (R j) (N j))
    (equations : ∀ f ∈ Z.equations, ∃ j r,
      MvPolynomial.eval (fun u => Z.symbol u.1 u.2.1 u.2.2) f = φ j r ∧
      ∀ z : N j, ∃ d : ℕ, r ^ d • z = 0) :
    ∀ r ∈ Z.ideal, ∀ z : H, ∃ d : ℕ, r ^ d • z = 0 := by
  intro r hr
  apply locallyNilpotent_iff_forall_mem_support.mpr
  intro q hq
  apply (Ideal.span_le.mpr ?_ : Z.ideal ≤ q.asIdeal) hr
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨j, t, ht, hn⟩ := equations f hf
  rw [ht]
  exact mem_of_mem_support_of_locallyNilpotent hn (supports q hq j)

variable (E : SweepTheory k F Y) (B : ∀ j, SweepTheory k (P.face j) (P.geometry j))

/-- The four marked readings at a vertex of a derived relative string.
The inverse and regularity refer to the *same signed coefficient* at the
specified cut and colour. The geometric inputs on the coefficient module
are the local nilpotence of the four sets of equations and the inverse action. -/
structure SignedFourFaces (x : S.localized.Obj) (A : Type) [CommRing A] where
  /-- The signed symbols of the placed exterior cut. -/
  exterior : SignedFaceSymbols (K := K) E (S.presentation x).1 A
  /-- The signed symbols of each Heegaard page at the same geometric tuple. -/
  page : ∀ j, SignedFaceSymbols (K := K) (B j) ((S.presentation x).2 j) A

variable {E B}

/-- Read the specified cut from the exterior or the corresponding page,
using the prescribed marked presentation in both cases (X 2229–2242). -/
def SignedFourFaces.collar {x : S.localized.Obj} (Z : SignedFourFaces E B x A)
    (site : S.WidthSite) (e : ℤ) : A :=
  match site with
  | .inl (t, j) => Z.exterior.symbol (Y.cutWord (S.slotIndex t)) j e
  | .inr ⟨f, t, j⟩ => (Z.page f).symbol ((P.geometry f).cutWord (P.cuffIndex f t)) j e

/-- Data on a supported string. X 2235–2243 needs the cap equations, the
comparison with the shifted inverse, and regularity after imposing all four
sets of equations. The exponent uses this very vertex's width.

Regularity is not a field. The geometric input is `pinned`: at a common point
on the support of the string, the coefficients of the selected collar are read
as an external Laurent series through the pin (X 2044–2204, 2221–2222).
`SignedStringAt.regular` derives regularity from the rigidity of the pin on
the affine line (X 2205–2219). -/
structure SignedStringAt (x : S.localized.Obj) (site : S.WidthSite) (A : Type)
    [CommRing A] (H : ModuleCat.{0} A) (E : SweepTheory k F Y)
    (B : ∀ j, SweepTheory k (P.face j) (P.geometry j)) where
  /-- The four readings at this vertex, all valued in the same coefficient ring. -/
  faces : SignedFourFaces E B x A
  exterior : ∀ r ∈ faces.exterior.ideal, ∀ z : H, ∃ d : ℕ, r ^ d • z = 0
  pages : ∀ j, ∀ r ∈ (faces.page j).ideal, ∀ z : H, ∃ d : ℕ, r ^ d • z = 0
  /-- The symbol of the inverse to the shifted leading arrow at the selected site. -/
  inverse : A
  inverseAction : ∀ z : H, (faces.collar site (-(S.widthTuple x site : ℤ)) * inverse - 1) • z = 0
  /-- The pin reading of the selected collar at each common point on the support
  (X 2143–2182, 2221–2222). -/
  pinned : ∀ q ∈ Module.support A H, faces.exterior.ideal ≤ q.asIdeal →
    (∀ j, (faces.page j).ideal ≤ q.asIdeal) →
    Nonempty (Characters.MatchedCoordinateRing.PinSeriesReading pin.toMatchedPinData
      (faces.collar site) q.asIdeal)

/-- **Regularity at a common point** (X 2205–2219). The first test in the proof of
Theorem 5.A: the pin forces the external coordinates of a supported string to be regular.
The only input beyond the pin reading is rigidity of the pin on the affine line
(`MatchedPin.affineRigid`, Proposition 3.2(2) on the domain of X 2206–2207). -/
theorem SignedStringAt.regular {x : S.localized.Obj} {site : S.WidthSite} {A : Type}
    [CommRing A] {H : ModuleCat.{0} A} {E : SweepTheory k F Y}
    {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)} (Z : SignedStringAt x site A H E B)
    (q : PrimeSpectrum A) (hq : q ∈ Module.support A H)
    (ext : Z.faces.exterior.ideal ≤ q.asIdeal)
    (pages : ∀ j, (Z.faces.page j).ideal ≤ q.asIdeal) (e : ℤ) (he : e < 0) :
    Z.faces.collar site e ∈ q.asIdeal :=
  let ⟨D⟩ := Z.pinned q hq ext pages
  D.mem_of_neg pin.affineRigid he

/-- A surviving #806 term must have a fixed-string coefficient carrying
a new marked vertex and the signed geometric realizations there. An old-only
string requires no choice of a new vertex when its coefficient vanishes. -/
structure SignedWidthStrings {n : ℕ} (V : S.GeometricWidthQuotient n) (site : S.WidthSite)
    (E : SweepTheory k F Y) (B : ∀ j, SweepTheory k (P.face j) (P.geometry j)) where
  /-- The symbol category of the relative bar on the graded quotient generators (F 3022–3033). -/
  symbols : DGCat k
  /-- The symbol functor into the cohomology category of the enhanced quotient. -/
  realization : DGFunctor symbols V.target.cohomologyCategory
  coversObjects : Function.Surjective realization.obj
  /-- The commutative ring of symbols for one fixed object string. -/
  ring : ∀ i : ℕ, (Fin (i+1) → symbols.Obj) → CommRingCat.{0}
  /-- The cohomology module of the corresponding derived string coefficient. -/
  coefficient : ∀ i s, ModuleCat.{0} (ring i s)
  /-- Class maps from the fixed strings to the actual iterated relative term. -/
  includeString : ∀ i s, coefficient i s →+
    (barTensor (realization.restrictRight V.pos.cohomology)
      (realization.relativeLeftTerm V.neg.cohomology i)).H
  generates : ∀ i, (⨆ s, (includeString i s).range) = ⊤
  marked : ∀ i s, Nontrivial (coefficient i s) → ∃ (v : Fin (i+1)) (x : (S.tupleStage (n+1)).Obj),
    S.widthIndex x.val = n+1 ∧ realization.obj (s v) = V.projection.obj x ∧
    Nonempty (SignedStringAt x.val site (ring i s) (coefficient i s) E B)

/-- Choose the derived term, fixed string and prime before applying the signed
equations or inverting its leading coefficient (X 2238–2244). -/
theorem SignedWidthStrings.acyclic {n : ℕ} {site : S.WidthSite} {V : S.GeometricWidthQuotient n}
    (D : SignedWidthStrings V site E B)
    (hw : ∀ x : S.localized.Obj, S.widthIndex x = n+1 → 0 < S.widthTuple x site) :
    (barTensor V.pos V.neg).Acyclic := by
  by_contra h
  obtain ⟨i, hi⟩ := DGFunctor.exists_nontrivial_graded_relativeTerm V.pos V.neg
    D.realization D.coversObjects h
  have survives : ∃ s, Nontrivial (D.coefficient i s) := by
    by_contra! missing
    have zero : (⨆ s, (D.includeString i s).range) ≤ ⊥ := iSup_le fun s y hy => by
      obtain ⟨z, rfl⟩ := hy
      have he : z = 0 := (missing s).elim _ _
      simp [he]
    rw [D.generates] at zero
    obtain ⟨z, hz⟩ := @exists_ne _ hi 0
    exact hz (zero (AddSubgroup.mem_top z))
  obtain ⟨s, hs⟩ := survives
  obtain ⟨_, x, hx, _, ⟨Z⟩⟩ := D.marked i s hs
  obtain ⟨q, hq⟩ := (Module.nonempty_support_iff (R := D.ring i s)).2 hs
  have ext r hr := mem_of_mem_support_of_locallyNilpotent (Z.exterior r hr) hq
  have page j r hr := mem_of_mem_support_of_locallyNilpotent (Z.pages j r hr) hq
  have inv := mem_of_mem_support_of_locallyNilpotent
    (r := Z.faces.collar site (-(S.widthTuple x.val site : ℤ)) * Z.inverse - 1)
    (fun z => ⟨1, by simpa only [pow_one] using Z.inverseAction z⟩) hq
  exact DGFunctor.no_prime_of_signed_leading (hw x.val hx) (Z.faces.collar site)
    Z.inverse q Z.faces.exterior.ideal (fun j => (Z.faces.page j).ideal)
    (fun _ => ext _) (fun _ _ => page _ _) (Z.regular q hq) inv

set_option maxHeartbeats 1400000 in
-- The two restrictions of the ambient caps have nested full-subcategory types.
/-- The restricted geometric bar map is an equivalence when the actual two
quotient coefficients pair to zero (X 2224–2228, 2242–2244). -/
theorem GeometricWidthQuotient.step_quasiIso {n : ℕ} (V : S.GeometricWidthQuotient n)
    (vanish : (barTensor V.pos V.neg).Acyclic) :
    (fullBarMap S.pos S.neg (P := fun a => S.widthIndex a ≤ n)
      (Q := fun a => S.widthIndex a ≤ n+1) (fun _ h => h.trans (Nat.le_succ n))).QuasiIso := by
  let J := S.tupleInclusion n
  let π := V.projection
  let M := (S.tupleStageMap (n+1)).restrictRight S.pos
  let L := (S.tupleStageMap (n+1)).restrictLeft S.neg
  have hJ : J.IsQuasiFullyFaithful := fun a b =>
    (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id
  have kills a c := DGFunctor.quotientHom_acyclic_of_id_boundary
    (π.obj (J.obj c)) (V.contract c) (π.obj a)
  let e := J.changeOfSewingCofiber M L ≪≫ₗ
    J.widthQuotientDiagonalPairing π hJ kills V.induced M L ≪≫ₗ
    LinearEquiv.ofBijective _ (π.quotientSewing_zigzag M L).1 ≪≫ₗ
    (LinearEquiv.ofBijective _ (π.quotientSewing_zigzag M L).2).symm
  have hj := (J.restrictedBarComparison M L).quasiIso_of_acyclic_cone fun ξ =>
    e.injective ((vanish (e ξ)).trans e.map_zero.symm)
  exact J.pushBar_quasiIso_of_restricted M L
    (N := (S.tupleStageMap n).restrictRight S.pos) (A := (S.tupleStageMap n).restrictLeft S.neg)
    ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩
    ⟨fun _ => GComplex.Hom.id _, fun _ _ _ _ => rfl⟩
    (fun _ => (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id)
    (fun _ => (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id) hj

private theorem even_component (a : S.localized.Obj) (i : S.WidthSite) : 2 ∣ S.widthTuple a i :=
  match i with
  | .inl (e, j) => (S.presentation a).1.two_dvd_width (S.slotIndex e) j
  | .inr ⟨f, e, j⟩ => ((S.presentation a).2 f).two_dvd_width (P.cuffIndex f e) j

/-- At each occupied successor tuple the signed string model is needed at
one positive even site. Equal width indices give equal full tuples. -/
def HasSignedWidthTests (S : MarkedInitialSewing Y P) (E : SweepTheory k F Y) : Prop :=
  ∃ B : ∀ j, SweepTheory k (P.face j) (P.geometry j),
    ∀ n (a : S.localized.Obj), S.widthIndex a = n+1 →
    ∃ i : S.WidthSite, 0 < S.widthTuple a i ∧
      (2 ∣ S.widthTuple a i → ∃ V : S.GeometricWidthQuotient n,
        Nonempty (SignedWidthStrings V i E B))

/-- Given the geometric quotient and signed string realizations, the
inclusion of the actual width-zero sewing is a quasi-isomorphism (X 2244–2245). -/
theorem zeroIncl_quasiIso_of_signedWidthTests (tests : S.HasSignedWidthTests E) :
    S.zeroIncl.QuasiIso := by
  obtain ⟨B, tests⟩ := tests
  apply S.zeroIncl_quasiIso_of_tupleSteps
  intro n
  by_cases occ : ∃ a, S.widthIndex a = n+1
  · obtain ⟨a, ha⟩ := occ
    obtain ⟨i, hpos, realize⟩ := tests n a ha
    obtain ⟨V, ⟨A⟩⟩ := realize (even_component a i)
    exact V.step_quasiIso (A.acyclic fun x hx =>
      (congrFun (S.widthTuple_eq_of_widthIndex_eq (hx.trans ha.symm)) i).symm ▸ hpos)
  · exact fullBarMap_quasiIso_of_iff _ _ _ fun a =>
      ⟨fun h => h.trans (Nat.le_succ n), fun h =>
        Nat.le_of_lt_succ (lt_of_le_of_ne h fun he => occ ⟨a, he⟩)⟩

end ExoticS4.MarkedInitialSewing
