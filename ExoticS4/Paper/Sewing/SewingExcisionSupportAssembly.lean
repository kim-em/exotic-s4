/-
Paper F §5 and Paper X §§6 & 13: unified sewing excision, localized common-prime support,
transverse band compression with cuff-fraction naturality, marked knot-cap excision with
crossing-word evaluation, and pasted product-cap torus-power survival assembly.
-/
import ExoticS4.Paper.Sewing.CuffFractions
import ExoticS4.Paper.Sewing.KnotCapExcision
import ExoticS4.Paper.Sewing.LocalizedSignedSupport
import ExoticS4.Paper.Sewing.MiddleSupport
import ExoticS4.Paper.Sewing.ProductCapEvaluation
import ExoticS4.Paper.Sewing.TotalStringSupport
import ExoticS4.Paper.Sewing.TransverseCircle
import ExoticS4.Paper.Sewing.TransverseFeet
import ExoticS4.Paper.Survival.PairedComparison
import ExoticS4.Paper.Survival.ProductCap

/-!
# Sewing Excision & Support Assembly (Paper F §5, Paper X §§6 & 13)

This module bridges the remaining sewing-support, transverse compression, knot-cap excision,
and product-cap survival leaves across `ExoticS4/Paper/Sewing/` and `ExoticS4/Paper/Survival/`
(advancing C8, C10, and C11 toward `Detection.lean:212`):

1. **C8 initial-sewing and middle-localization common-prime support (`LocalizedSewingSupport`)**:
   Unifies `MarkedInitialSewing.exists_support_string_of_Wini`,
   `MarkedInitialSewing.exists_commonPrime_of_Wini`,
   `MarkedInitialSewing.exists_localized_string_of_signed_model`,
   `Sewing.middleLocalization_quasiIso_of_strings`, and `Sewing.rename_middle_test` into
   localization quasi-isomorphism theorems driven by signed cap lifts and supporting strings.
2. **Transverse band compression, winding obstruction, and cuff-fraction naturality**:
   Combines `TransverseCircle` (Paper X Lemma 6.2 balanced transverse longitude winding
   obstruction), `TransverseFeet` (`Strict.Bimodule.Hom.tensor_quasiIso`), and `CuffFractions`
   (`Handles.placedLeftJetWord_natural`) across all shifted first-jet stages.
3. **Marked knot-cap excision and crossing-word evaluation (`ExcisionCapBridge`)**:
   Packages `KnotCapExcision` (`evaluatePlacedKernel`, `evaluatePlacedPositive`,
   `evaluatePlacedPositive_marked_id`, `knotCapPairOfPlacement`, `knotCapPairOfExcision`,
   `reflectedFootIndex`, `MarkedBanks.Reading.evaluatedCrossing_d`) with
   `Survival/PairedComparison` (`DGFunctor.pushBarTensor_crossingWord`,
   `barMapRight_crossingWord`, `DGFunctor.pairedRightMap`).
4. **Pasted product-cap evaluation and torus-power class survival (`PastedProductCapSurvival`)**:
   Wires `ProductCapEvaluation` (`productCapPaste`, `productCapPaste_fromRight`,
   `productCapPaste_pair`, `productCapPaste_assoc`) with `Survival/ProductCap` (`cls_succ`,
   `map_cls`, `map_cls_eq_powers`, `vacuum_preserving_insufficient`).
-/

noncomputable section

namespace ExoticS4.Sewing.ExcisionSupportAssembly

open DGCat Strict TensorProduct Handles MarkedInitialSewing Spikes.R19 Survival
open scoped ContinuousMap

/-! ## Section 1: C8 Initial-Sewing & Middle-Localization Common-Prime Support -/

section LocalizedSupport

/-- Ground-coefficient Heegaard polynomial renaming data on a family of supporting strings
(X l.3431–3446, 3519–3524). Reindexing each middle word to its exterior representative yields
both the pin-submonoid membership and the congruence modulo every supporting string prime. -/
structure MiddleRenameData {k : Type} [Field k] {A Aa : DGCat k}
    {B₀ K : Type*} [CommRing B₀] [Algebra k B₀] [CommRing K] [IsDomain K]
    {I₀ J₀ I : Type*} (T : I → Type*) [∀ i, CommRing (T i)]
    (N : I → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module (T i) (N i)]
    (j : DGFunctor A Aa)
    (sym : EvenSymbolData k (MvPolynomial I₀ B₀) A)
    (x y : I → A.Obj)
    (middle : ∀ i, MvPolynomial I₀ B₀ ⊗[k] MvPolynomial I₀ B₀ →+* T i)
    (outside : ∀ i, MvPolynomial J₀ B₀ →+* T i) where
  /-- Exterior representative assigned to each middle Heegaard variable. -/
  representative : I₀ → J₀
  /-- Ground-ring specialization at the chosen pin. -/
  groundPin : B₀ →+* K
  /-- Pin values of the middle variables. -/
  pinMiddle : I₀ → K
  /-- Pin values of the exterior variables. -/
  pinOutside : J₀ → K
  /-- Middle and exterior pin evaluations match along `representative`. -/
  atPin : ∀ u, pinMiddle u = pinOutside (representative u)
  /-- Ground-ring homomorphism into each string ring `T i`. -/
  groundString : ∀ i, B₀ →+* T i
  /-- String-ring values of the middle variables. -/
  midVal : ∀ i, I₀ → T i
  /-- String-ring values of the exterior variables. -/
  outVal : ∀ i, J₀ → T i
  /-- The source slot of `middle i` evaluates polynomials at `(groundString i, midVal i)`. -/
  middleSourceEq : ∀ i (f : MvPolynomial I₀ B₀),
    middle i (sourceSlotMap k (MvPolynomial I₀ B₀) f) =
      MvPolynomial.eval₂Hom (groundString i) (midVal i) f
  /-- The exterior map `outside i` evaluates polynomials at `(groundString i, outVal i)`. -/
  outsideEq : ∀ i (g : MvPolynomial J₀ B₀),
    outside i g = MvPolynomial.eval₂Hom (groundString i) (outVal i) g
  /-- On every supporting string prime, each middle variable agrees with its representative. -/
  atPrime : ∀ i (q : PrimeSpectrum (T i)), q ∈ Module.support (T i) (N i) →
    ∀ u, midVal i u - outVal i (representative u) ∈ q.asIdeal
  /-- Every exterior pin-submonoid element acts as a unit on every string ring `T i`. -/
  units : ∀ i g, g ∈ pinSubmonoid (MvPolynomial.eval₂Hom groundPin pinOutside) →
    IsUnit (outside i g)
  /-- Invertibility of target-slot middle pin denominators on localized Hom cohomology. -/
  invertible : ∀ i, letI := dgModuleMa sym j (x i) (y i)
    ∀ w : targetSubmonoid k (pinSubmonoid (MvPolynomial.eval₂Hom groundPin pinMiddle)),
      Function.Bijective (fun z : (Aa.Hom (j.obj (x i)) (j.obj (y i))).H =>
        (w : MvPolynomial I₀ B₀ ⊗[k] MvPolynomial I₀ B₀) • z)
  /-- Bijectivity of the universal fraction map on each string's middle Hom complex. -/
  fractions : ∀ i,
    letI := dgModuleM0 sym (x i) (y i)
    letI := dgModuleMa sym j (x i) (y i)
    Function.Bijective (universalFractionMap
      (targetSubmonoid k (pinSubmonoid (MvPolynomial.eval₂Hom groundPin pinMiddle)))
      (dgMapPhi sym j (x i) (y i)) (invertible i))
  /-- Locally nilpotent action of target-minus-source symbol differences on middle Hom. -/
  endDifference : ∀ i, letI := dgModuleM0 sym (x i) (y i)
    ∀ s : MvPolynomial I₀ B₀, ∀ z : (A.Hom (x i) (y i)).H,
      ∃ n : ℕ, (targetSlotMap k (MvPolynomial I₀ B₀) s -
        sourceSlotMap k (MvPolynomial I₀ B₀) s) ^ n • z = 0
  /-- Every supporting string prime restricts into the support of the middle Hom cone. -/
  factor : ∀ i (q : PrimeSpectrum (T i)), q ∈ Module.support (T i) (N i) →
    letI := dgModuleCone sym j (x i) (y i)
    q.comap (middle i) ∈ Module.support (MvPolynomial I₀ B₀ ⊗[k] MvPolynomial I₀ B₀)
      (GComplex.cone (j.map (x i) (y i))).H

/-- Discharging the transport step of `middleLocalization_quasiIso_of_strings` via
`rename_middle_test` gives a direct middle-localization quasi-isomorphism from exterior
variable renaming and string-support detection (X l.3431–3524, F l.3001–3034). -/
theorem middleLocalization_quasiIso_of_rename {k : Type} [Field k] {A Aa D : DGCat k}
    (j : DGFunctor A Aa) (M : D.RightModule) (P : Bimodule A D) (L : A.LeftModule)
    {R B₀ K : Type*} [CommRing R] [CommRing B₀] [Algebra k B₀] [CommRing K] [IsDomain K]
    [Module R (barTensor M (P.tensorLeft (j.relativeCofiber.tensorLeft L))).H]
    {I₀ J₀ I : Type*} (T N : I → Type*)
    [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, Module (T i) (N i)] [∀ i, IsScalarTower R (T i) (N i)]
    (sym : EvenSymbolData k (MvPolynomial I₀ B₀) A)
    (x y : I → A.Obj)
    (middle : ∀ i, MvPolynomial I₀ B₀ ⊗[k] MvPolynomial I₀ B₀ →+* T i)
    (outside : ∀ i, MvPolynomial J₀ B₀ →+* T i)
    (ren : MiddleRenameData (K := K) T N j sym x y middle outside)
    (detect : ∀ p ∈ Module.support R
      (barTensor M (P.tensorLeft (j.relativeCofiber.tensorLeft L))).H,
      ∃ i, p ∈ Module.support R (N i)) :
    (middleLocalizationMap j M P L).QuasiIso := by
  refine middleLocalization_quasiIso_of_strings j M P L sym
    (pinSubmonoid (MvPolynomial.eval₂Hom ren.groundPin ren.pinMiddle))
    (pinSubmonoid (MvPolynomial.eval₂Hom ren.groundPin ren.pinOutside))
    T N x y middle outside ren.units ren.invertible ren.fractions ren.endDifference detect
    ren.factor fun i q hq f hf => ?_
  obtain ⟨hg, hmod⟩ := rename_middle_test ren.representative ren.groundPin (ren.groundString i)
    ren.pinMiddle ren.pinOutside (ren.midVal i) (ren.outVal i) q ren.atPin
    (ren.atPrime i q hq) f hf
  refine ⟨MvPolynomial.rename ren.representative f, hg, ?_⟩
  rw [ren.middleSourceEq i f, ren.outsideEq i (MvPolynomial.rename ren.representative f)]
  exact hmod

/-- Unified C8 initial-sewing and localized signed-support package (F l.3001–3048,
3164–3176; X l.2023–2028, 2062–2072). Bundles a marked initial sewing `S`, its signed-model
exterior comparison at a fraction localization `B` of `R`, and the factor-ring slot actions
producing common primes across all string factors. -/
structure LocalizedSewingSupport {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ}
    {K : KnotBarSphere p₁ p₂} {T : ThomModel}
    {G : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
    {Y : SweepFaceGeometry G} {mark : InitialPageMarking K pin T}
    (S : MarkedInitialSewing Y mark)
    (E C F : DGCat k) (P : Bimodule E C) (Q : Bimodule C F) (a : E.Obj) (b : F.Obj)
    (R : Type) [CommRing R] [Algebra k R]
    [Module R (barTensor (Q.right b) (P.left a)).H]
    [IsScalarTower k R (barTensor (Q.right b) (P.left a)).H]
    [∀ n, Module R (barLayer (Q.right b) (P.left a) n).H]
    [∀ n, IsScalarTower k R (barLayer (Q.right b) (P.left a) n).H]
    [Module R (barTensor (Q.right b).cohomology (P.left a).cohomology).H]
    [IsScalarTower k R (barTensor (Q.right b).cohomology (P.left a).cohomology).H]
    [Module R S.Wini.H] [∀ n, Module R (barLayer S.pos S.neg n).H]
    [∀ n (d : Fin (n + 1) → S.localized.Obj), Module R (S.stringTerm d)]
    (D : Submonoid R) (B : Type) [CommRing B] [Algebra R B] [IsLocalization D B]
    (V : ∀ m : ℕ, (Fin (m + 1) → S.localized.Obj) → Type)
    [∀ m d, CommRing (V m d)] [∀ m d, Algebra R (V m d)]
    [∀ m d, Module (V m d) (S.stringTerm d)]
    [∀ m d, IsScalarTower R (V m d) (S.stringTerm d)]
    (rings : ∀ m : ℕ, (Fin (m + 1) → S.localized.Obj) → StringFactor m → Type)
    [∀ m d i, CommRing (rings m d i)] [∀ m d i, Algebra (rings m d i) (V m d)]
    [∀ m d i, Module (rings m d i) (S.stringFactorComplex d i).H]
    [∀ m d i, Module (rings m d i) (S.stringTerm d)]
    [∀ m d i, IsScalarTower (rings m d i) (V m d) (S.stringTerm d)] where
  /-- Generating set of the exterior algebra `R`. -/
  generators : Set R
  /-- The signed generators span `R` as a `k`-algebra. -/
  generate : Algebra.adjoin k generators = ⊤
  /-- Each generator acts by a signed sweep reading on the strict cap model. -/
  read : ∀ r ∈ generators, SignedSweepReading.IsSignedScalar P Q a b r
  /-- Each generator acts as a graded cycle scalar on the strict cap pairing. -/
  graded : ∀ r ∈ generators, GradedCycleScalar (Q.right b) (P.left a) r
  /-- Exterior-linear surjection from strict bar cohomology onto `S.Wini.H`. -/
  total : (barTensor (Q.right b) (P.left a)).H →ₗ[R] S.Wini.H
  /-- Surjectivity of `total`. -/
  htotal : Function.Surjective total
  /-- Exterior-linear injections on each bar-length layer. -/
  layer : ∀ n, (barLayer (Q.right b) (P.left a) n).H →ₗ[R] (barLayer S.pos S.neg n).H
  /-- Injectivity of each length-layer comparison. -/
  hlayer : ∀ n, Function.Injective (layer n)
  /-- Compatibility of the exterior action with every fixed-string subspace inclusion. -/
  inclSmul : ∀ n (d : Fin (n + 1) → S.localized.Obj) (r : R) (z : S.stringTerm d),
    (r • z).val = r • z.val
  /-- Pure-word slot actions comparing each factor ring against `S.stringTerm d`. -/
  actions : ∀ m d i, S.SlotAction d i (rings m d i)

namespace LocalizedSewingSupport

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {T : ThomModel}
  {G : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
  {Y : SweepFaceGeometry G} {mark : InitialPageMarking K pin T}
  {S : MarkedInitialSewing Y mark}
  {E C F : DGCat k} {P : Bimodule E C} {Q : Bimodule C F} {a : E.Obj} {b : F.Obj}
  {R : Type} [CommRing R] [Algebra k R]
  [Module R (barTensor (Q.right b) (P.left a)).H]
  [IsScalarTower k R (barTensor (Q.right b) (P.left a)).H]
  [∀ n, Module R (barLayer (Q.right b) (P.left a) n).H]
  [∀ n, IsScalarTower k R (barLayer (Q.right b) (P.left a) n).H]
  [Module R (barTensor (Q.right b).cohomology (P.left a).cohomology).H]
  [IsScalarTower k R (barTensor (Q.right b).cohomology (P.left a).cohomology).H]
  [Module R S.Wini.H] [∀ n, Module R (barLayer S.pos S.neg n).H]
  [∀ n (d : Fin (n + 1) → S.localized.Obj), Module R (S.stringTerm d)]
  {D : Submonoid R} {B : Type} [CommRing B] [Algebra R B] [IsLocalization D B]
  {V : ∀ m : ℕ, (Fin (m + 1) → S.localized.Obj) → Type}
  [∀ m d, CommRing (V m d)] [∀ m d, Algebra R (V m d)]
  [∀ m d, Module (V m d) (S.stringTerm d)]
  [∀ m d, IsScalarTower R (V m d) (S.stringTerm d)]
  {rings : ∀ m : ℕ, (Fin (m + 1) → S.localized.Obj) → StringFactor m → Type}
  [∀ m d i, CommRing (rings m d i)] [∀ m d i, Algebra (rings m d i) (V m d)]
  [∀ m d i, Module (rings m d i) (S.stringFactorComplex d i).H]
  [∀ m d i, Module (rings m d i) (S.stringTerm d)]
  [∀ m d i, IsScalarTower (rings m d i) (V m d) (S.stringTerm d)]

attribute [local instance] LocalizedModule.moduleOfIsLocalization in
/-- At a supporting prime `q` of the localized initial sewing, simultaneously extract:
(1) a localized supporting string `(n, d)` of `S`,
(2) support of the localized strict graded cap pairing at `q`, and
(3) a common string prime `q₀` of `V n d` whose contractions lie inside `q.comap (algebraMap R B)`
and support every incident cap and adjacent Hom factor `(S.stringFactorComplex d i).H`
(F l.3001–3048, 3164–3176; X l.2062–2072). -/
theorem exists_localized_string_and_commonPrime
    (sup : LocalizedSewingSupport S E C F P Q a b R D B V rings)
    (q : PrimeSpectrum B) (hq : q ∈ Module.support B (LocalizedModule D S.Wini.H)) :
    (∃ (n : ℕ) (d : Fin (n + 1) → S.localized.Obj),
      q ∈ Module.support B (LocalizedModule D (S.stringTerm d)) ∧
      ∃ q₀ ∈ Module.support (V n d) (S.stringTerm d),
        (q₀.comap (algebraMap R (V n d))).asIdeal ≤ (q.comap (algebraMap R B)).asIdeal ∧
        ∀ i, q₀.comap (algebraMap (rings n d i) (V n d)) ∈
          Module.support (rings n d i) (S.stringFactorComplex d i).H) ∧
      q ∈ Module.support B
        (LocalizedModule D (barTensor (Q.right b).cohomology (P.left a).cohomology).H) := by
  obtain ⟨⟨n, d, hloc⟩, hgrad⟩ := S.exists_localized_string_of_signed_model P Q a b
    sup.generators sup.generate sup.read sup.graded sup.total sup.htotal
    sup.layer sup.hlayer sup.inclSmul D q hq
  have hbase : q.comap (algebraMap R B) ∈ Module.support R (S.stringTerm d) :=
    (mem_support_localizedModule_iff D (S.stringTerm d) q).mp hloc
  obtain ⟨q₀, hq₀, hle, hfac⟩ :=
    S.exists_commonPrime_of_stringTerm d (rings n d) (V := V n d) (sup.actions n d)
      (q.comap (algebraMap R B)) hbase
  exact ⟨⟨n, d, hloc, q₀, hq₀, hle, hfac⟩, hgrad⟩

attribute [local instance] LocalizedModule.moduleOfIsLocalization in
/-- **Unified C8 middle-localization quasi-isomorphism from signed cap lifts**:
when the exterior-localized support of the paired diagonal cofiber is detected by
`LocalizedModule D S.Wini.H`, signed cap lifts select localized supporting strings and
exterior variable renaming discharges `middleLocalization_quasiIso_of_strings`, yielding
both `(middleLocalizationMap j M Pmid Lmid).QuasiIso` and acyclicity of the paired
diagonal cofiber (F l.3001–3048, 3164–3176; X l.2062–2072, 3431–3524). -/
theorem middleLocalization_quasiIso_of_signedLifts
    (sup : LocalizedSewingSupport S E C F P Q a b R D B V rings)
    {A Aa Dcat : DGCat k} (j : DGFunctor A Aa)
    (M : Dcat.RightModule) (Pmid : Bimodule A Dcat) (Lmid : A.LeftModule)
    [Module B (barTensor M (Pmid.tensorLeft (j.relativeCofiber.tensorLeft Lmid))).H]
    {B₀ K₀ : Type*} [CommRing B₀] [Algebra k B₀] [CommRing K₀] [IsDomain K₀]
    {I₀ J₀ : Type*}
    (sym : EvenSymbolData k (MvPolynomial I₀ B₀) A)
    (U : (Σ n : ℕ, Fin (n + 1) → S.localized.Obj) → Type*)
    [∀ idx, CommRing (U idx)] [∀ idx, Algebra B (U idx)]
    [∀ idx, Module (U idx) (LocalizedModule D (S.stringTerm idx.2))]
    [∀ idx, IsScalarTower B (U idx) (LocalizedModule D (S.stringTerm idx.2))]
    (x y : (Σ n : ℕ, Fin (n + 1) → S.localized.Obj) → A.Obj)
    (middle : ∀ idx, MvPolynomial I₀ B₀ ⊗[k] MvPolynomial I₀ B₀ →+* U idx)
    (outside : ∀ idx, MvPolynomial J₀ B₀ →+* U idx)
    (ren : MiddleRenameData (K := K₀) U (fun idx => LocalizedModule D (S.stringTerm idx.2))
      j sym x y middle outside)
    (detectWini : ∀ q ∈ Module.support B
      (barTensor M (Pmid.tensorLeft (j.relativeCofiber.tensorLeft Lmid))).H,
      q ∈ Module.support B (LocalizedModule D S.Wini.H)) :
    (middleLocalizationMap j M Pmid Lmid).QuasiIso ∧
      (barTensor M (Pmid.tensorLeft (j.relativeCofiber.tensorLeft Lmid))).Acyclic := by
  have hqi : (middleLocalizationMap j M Pmid Lmid).QuasiIso := by
    refine middleLocalization_quasiIso_of_rename (R := B) j M Pmid Lmid U
      (fun idx => LocalizedModule D (S.stringTerm idx.2)) sym x y middle outside ren ?_
    intro q hq
    obtain ⟨⟨n, d, hloc⟩, _⟩ := S.exists_localized_string_of_signed_model P Q a b
      sup.generators sup.generate sup.read sup.graded sup.total sup.htotal
      sup.layer sup.hlayer sup.inclSmul D q (detectWini q hq)
    exact ⟨⟨n, d⟩, hloc⟩
  exact ⟨hqi, (middleLocalization_quasiIso_iff j M Pmid Lmid).mp hqi⟩

end LocalizedSewingSupport

/-- **Unified C8 middle-localization quasi-isomorphism from filtered total-sewing lifts**:
when filtered bar-length-preserving chain lifts induce the exterior action on `S.Wini.H`
and its length layers, `TotalStringSupport.exists_support_string_of_Wini` reduces support
detection on `S.Wini.H` to fixed strings `S.stringTerm d`, and `MiddleSupport` concludes
`(middleLocalizationMap j M Pmid Lmid).QuasiIso` (F l.3014–3034; X l.2023–2028, 3431–3524). -/
theorem middleLocalization_quasiIso_of_totalLifts {k : Type} [Field k] [CharZero k]
    {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {T : ThomModel}
    {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
    {Y : SweepFaceGeometry F} {mark : InitialPageMarking K pin T}
    (S : MarkedInitialSewing Y mark)
    {R : Type} [CommRing R] [Module R S.Wini.H]
    [∀ m, Module R (barLayer S.pos S.neg m).H]
    [∀ m (d : Fin (m + 1) → S.localized.Obj), Module R (S.stringTerm d)]
    (lift : R → S.Wini.V →ₗ[k] S.Wini.V)
    (hLength : ∀ s, PreservesLengthLinear S.pos S.neg (lift s))
    (hComm : ∀ s x, lift s (S.Wini.d x) = S.Wini.d (lift s x))
    (hTotal : ∀ s ξ, GComplex.mapTotalH (lift s) (hComm s) ξ = s • ξ)
    (hPage : ∀ s m ξ, barPageOneMap S.pos S.neg (lift s) (hLength s) (hComm s) m ξ = s • ξ)
    (inclSmul : ∀ m (d : Fin (m + 1) → S.localized.Obj) (r : R) (z : S.stringTerm d),
      (r • z).val = r • z.val)
    {A Aa Dcat : DGCat k} (j : DGFunctor A Aa)
    (M : Dcat.RightModule) (Pmid : Bimodule A Dcat) (Lmid : A.LeftModule)
    [Module R (barTensor M (Pmid.tensorLeft (j.relativeCofiber.tensorLeft Lmid))).H]
    {B₀ K₀ : Type*} [CommRing B₀] [Algebra k B₀] [CommRing K₀] [IsDomain K₀]
    {I₀ J₀ : Type*}
    (sym : EvenSymbolData k (MvPolynomial I₀ B₀) A)
    (U : (Σ m : ℕ, Fin (m + 1) → S.localized.Obj) → Type*)
    [∀ idx, CommRing (U idx)] [∀ idx, Algebra R (U idx)]
    [∀ idx, Module (U idx) (S.stringTerm idx.2)]
    [∀ idx, IsScalarTower R (U idx) (S.stringTerm idx.2)]
    (x y : (Σ m : ℕ, Fin (m + 1) → S.localized.Obj) → A.Obj)
    (middle : ∀ idx, MvPolynomial I₀ B₀ ⊗[k] MvPolynomial I₀ B₀ →+* U idx)
    (outside : ∀ idx, MvPolynomial J₀ B₀ →+* U idx)
    (ren : MiddleRenameData (K := K₀) U (fun idx => S.stringTerm idx.2) j sym x y middle outside)
    (detectWini : ∀ p ∈ Module.support R
      (barTensor M (Pmid.tensorLeft (j.relativeCofiber.tensorLeft Lmid))).H,
      p ∈ Module.support R S.Wini.H) :
    (middleLocalizationMap j M Pmid Lmid).QuasiIso ∧
      (barTensor M (Pmid.tensorLeft (j.relativeCofiber.tensorLeft Lmid))).Acyclic := by
  have hqi : (middleLocalizationMap j M Pmid Lmid).QuasiIso := by
    refine middleLocalization_quasiIso_of_rename (R := R) j M Pmid Lmid U
      (fun idx => S.stringTerm idx.2) sym x y middle outside ren ?_
    intro p hp
    obtain ⟨m, d, hd⟩ := S.exists_support_string_of_Wini lift hLength hComm hTotal hPage
      inclSmul p (detectWini p hp)
    exact ⟨⟨m, d⟩, hd⟩
  exact ⟨hqi, (middleLocalization_quasiIso_iff j M Pmid Lmid).mp hqi⟩

attribute [local instance] LocalizedModule.moduleOfIsLocalization in
/-- Bridge `TotalStringSupport.exists_commonPrime_of_Wini` to a localized fraction prime:
any prime supporting `LocalizedModule D S.Wini.H` contracts to an exterior prime of `R`
which, under filtered chain lifts, produces a common string prime supporting both caps
and every adjacent Hom factor (F l.3014–3048, X l.2023–2028, 2062–2072). -/
theorem exists_commonPrime_of_localizedWini {k : Type} [Field k] [CharZero k]
    {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂} {T : ThomModel}
    {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
    {Y : SweepFaceGeometry F} {mark : InitialPageMarking K pin T}
    (S : MarkedInitialSewing Y mark)
    {R : Type} [CommRing R] [Module R S.Wini.H]
    [∀ m, Module R (barLayer S.pos S.neg m).H]
    [∀ m (d : Fin (m + 1) → S.localized.Obj), Module R (S.stringTerm d)]
    (lift : R → S.Wini.V →ₗ[k] S.Wini.V)
    (hLength : ∀ s, PreservesLengthLinear S.pos S.neg (lift s))
    (hComm : ∀ s x, lift s (S.Wini.d x) = S.Wini.d (lift s x))
    (hTotal : ∀ s ξ, GComplex.mapTotalH (lift s) (hComm s) ξ = s • ξ)
    (hPage : ∀ s m ξ, barPageOneMap S.pos S.neg (lift s) (hLength s) (hComm s) m ξ = s • ξ)
    (inclSmul : ∀ m (d : Fin (m + 1) → S.localized.Obj) (r : R) (z : S.stringTerm d),
      (r • z).val = r • z.val)
    (V : ∀ m : ℕ, (Fin (m + 1) → S.localized.Obj) → Type)
    [∀ m d, CommRing (V m d)] [∀ m d, Algebra R (V m d)]
    [∀ m d, Module (V m d) (S.stringTerm d)]
    [∀ m d, IsScalarTower R (V m d) (S.stringTerm d)]
    (rings : ∀ m : ℕ, (Fin (m + 1) → S.localized.Obj) → StringFactor m → Type)
    [∀ m d i, CommRing (rings m d i)] [∀ m d i, Algebra (rings m d i) (V m d)]
    [∀ m d i, Module (rings m d i) (S.stringFactorComplex d i).H]
    [∀ m d i, Module (rings m d i) (S.stringTerm d)]
    [∀ m d i, IsScalarTower (rings m d i) (V m d) (S.stringTerm d)]
    (actions : ∀ m d i, S.SlotAction d i (rings m d i))
    (D : Submonoid R) {B : Type} [CommRing B] [Algebra R B] [IsLocalization D B]
    (q : PrimeSpectrum B)
    (hq : q ∈ Module.support B (LocalizedModule D S.Wini.H)) :
    ∃ (m : ℕ) (d : Fin (m + 1) → S.localized.Obj), ∃ q₀ ∈ Module.support (V m d) (S.stringTerm d),
      (q₀.comap (algebraMap R (V m d))).asIdeal ≤ (q.comap (algebraMap R B)).asIdeal ∧
      ∀ i, q₀.comap (algebraMap (rings m d i) (V m d)) ∈
        Module.support (rings m d i) (S.stringFactorComplex d i).H :=
  S.exists_commonPrime_of_Wini lift hLength hComm hTotal hPage inclSmul
    (q.comap (algebraMap R B)) ((mem_support_localizedModule_iff D S.Wini.H q).mp hq)
    V rings actions

end LocalizedSupport

/-! ## Section 2: Transverse Band Compression, Winding Obstruction & Cuff-Fraction Naturality -/

section TransverseAndCuff

/-- The negative component of the balanced transverse pair also cannot lift into any simply
connected transverse disk chart, since its degree is `-1 ≠ 0` (X l.3237–3242). -/
theorem transverse_longitude_symm_no_disk_lift {X : Type*}
    [TopologicalSpace X] [SimplyConnectedSpace X] (p : C(X, Circle)) {x : X}
    (γ : Path x x) (h : ∀ t, p (γ t) = Circle.expLoop.symm t) : False :=
  (by decide : (0 : ℤ) ≠ -1)
    ((transverse_degree_of_lift p γ).symm.trans
      ((Circle.degree_congr (γ.map p.continuous) Circle.expLoop.symm h).trans
        transverse_pair_winding.2.1))

/-- A balanced pair of transverse longitudes at distinct heights in the circle collar
`S¹ × S¹ × ℝ` (Paper X Lemma 6.2, l.3237–3242). -/
structure BalancedTransversePair where
  /-- Height of the positively oriented transverse longitude. -/
  heightPos : ℝ
  /-- Height of the negatively oriented transverse longitude. -/
  heightNeg : ℝ
  /-- Distinct heights ensure the two longitudes are disjoint in the collar. -/
  heightsNe : heightPos ≠ heightNeg

namespace BalancedTransversePair

/-- Both transverse longitudes are topological embeddings with disjoint ranges in `S¹ × S¹ × ℝ`
(X l.3237–3242). -/
theorem disjoint_embeddings (P : BalancedTransversePair) :
    Topology.IsEmbedding (transverseLongitude P.heightPos) ∧
      Topology.IsEmbedding (transverseLongitude P.heightNeg) ∧
      Disjoint (Set.range (transverseLongitude P.heightPos))
        (Set.range (transverseLongitude P.heightNeg)) :=
  ⟨transverseLongitude_embedding P.heightPos,
    transverseLongitude_embedding P.heightNeg,
    transverseLongitude_disjoint P.heightsNe⟩

/-- **Paper X Lemma 6.2 winding obstruction**: although the two oriented transverse longitudes
have total winding degree zero, neither orientation lifts into any simply connected transverse
disk chart `X` (X l.3194–3206, 3237–3242). -/
theorem no_common_disk_chart (_P : BalancedTransversePair) {X : Type*}
    [TopologicalSpace X] [SimplyConnectedSpace X] (p : C(X, Circle)) {x : X}
    (γ : Path x x) :
    Circle.degree Circle.expLoop + Circle.degree Circle.expLoop.symm = 0 ∧
      ¬ (∀ t, p (γ t) = Circle.expLoop t) ∧
      ¬ (∀ t, p (γ t) = Circle.expLoop.symm t) :=
  ⟨transverse_pair_winding.2.2,
    fun h => transverse_longitude_no_disk_lift p γ h,
    fun h => transverse_longitude_symm_no_disk_lift p γ h⟩

end BalancedTransversePair

variable {k : Type} [Field k]

/-- Shifting bidegrees to any first-jet telescope stage preserves quasi-isomorphisms, since
`jetStage` leaves the underlying vector space and differential unchanged. -/
theorem jetStageMap_quasiIso {V W : GComplex k} (f : GComplex.Hom V W)
    (hf : f.QuasiIso) (r : ℕ) : (jetStageMap f r).QuasiIso :=
  hf

/-- View a left-module morphism `η : L.Hom L'` as a morphism into
`(DGFunctor.id D).restrictLeft L'`, enabling `placedLeftJetWord_natural` on the same category. -/
def leftHomAsIdRestrict {D : DGCat k} {L L' : D.LeftModule} (η : L.Hom L') :
    L.Hom ((DGFunctor.id D).restrictLeft L') where
  app a := η.app a
  natural a b f x := η.natural a b f x

private theorem placedLeftJetWord_comp_id {C D : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F : DGFunctor C D) (L : D.LeftModule)
    (b : C.Obj) (r : ℕ) (word : List ι) (x : (jetStage (L.obj (F.obj b)) r).V) :
    (placedLeftJetWord jets (F.comp (DGFunctor.id D)) L b r word).f x =
      (placedLeftJetWord jets F L b r word).f x := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    change (L.actL (F.obj b) (F.obj b) ((F.map b b).f ((jets i).cycle b)))
      ((placedLeftJetWord jets (F.comp (DGFunctor.id D)) L b r word).f x) =
      (L.actL (F.obj b) (F.obj b) ((F.map b b).f ((jets i).cycle b)))
        ((placedLeftJetWord jets F L b r word).f x)
    rw [ih]

/-- Naturality of finite first-jet cuff denominator words for an endofunctor-free left-module
comparison `η : L.Hom L'` on the same category `D` (X l.6042–6063, 7624–7632; F l.3155–3179). -/
theorem placedLeftJetWord_natural_same {C D : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F : DGFunctor C D) {L L' : D.LeftModule}
    (η : L.Hom L') (b : C.Obj) (r : ℕ) (word : List ι)
    (x : (jetStage (L.obj (F.obj b)) r).V) :
    (jetStageMap (η.app (F.obj b)) (r + word.length)).f
        ((placedLeftJetWord jets F L b r word).f x) =
      (placedLeftJetWord jets F L' b r word).f
        ((jetStageMap (η.app (F.obj b)) r).f x) :=
  (placedLeftJetWord_natural jets F (DGFunctor.id D) (leftHomAsIdRestrict η) b r word x).trans
    (placedLeftJetWord_comp_id jets F L' b r word ((jetStageMap (η.app (F.obj b)) r).f x))

/-- Cohomology-level naturality of finite first-jet cuff denominator words across a functor
comparison `φ : L.Hom (G.restrictLeft L')` (X l.6042–6063, 7624–7632; F l.3175–3179). -/
theorem placedLeftJetWord_natural_mapH {C D E : DGCat k} {ι : Type}
    (jets : ι → FirstJet C) (F : DGFunctor C D) (G : DGFunctor D E)
    {L : D.LeftModule} {L' : E.LeftModule} (φ : L.Hom (G.restrictLeft L'))
    (b : C.Obj) (r : ℕ) (word : List ι) (ξ : (jetStage (L.obj (F.obj b)) r).H) :
    (jetStageMap (φ.app (F.obj b)) (r + word.length)).mapH
        ((placedLeftJetWord jets F L b r word).mapH ξ) =
      (placedLeftJetWord jets (F.comp G) L' b r word).mapH
        ((jetStageMap (φ.app (F.obj b)) r).mapH ξ) := by
  refine Submodule.Quotient.induction_on _ ξ fun ⟨x, _⟩ => ?_
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext (placedLeftJetWord_natural jets F G φ b r word x))

/-- **Transverse band compression with shifted first-jet cuff naturality**:
putting the same empty-ended arc band between two componentwise quasi-isomorphic coefficient
bimodules `φ : P.Hom P'` and `ψ : Q.Hom Q'` yields:
1. a quasi-isomorphism `(jetStageMap ((φ.tensor ψ).app c (F.obj b)) s).QuasiIso` at every
   first-jet telescope stage `s : ℕ`, and
2. chain- and cohomology-level intertwining with every finite cuff denominator word
   `placedLeftJetWord jets F _ b r word` (X l.3227–3242, 3396–3403, 6042–6063). -/
theorem transverseCompression_cuff_natural {C₀ C B D : DGCat k} {ι : Type}
    {P P' : Bimodule C B} {Q Q' : Bimodule B D}
    (φ : P.Hom P') (ψ : Q.Hom Q')
    (hφ : ∀ c b, (φ.app c b).QuasiIso) (hψ : ∀ b d, (ψ.app b d).QuasiIso)
    (jets : ι → FirstJet C₀) (F : DGFunctor C₀ D)
    (c : C.Obj) (b : C₀.Obj) (r : ℕ) (word : List ι) :
    (∀ s : ℕ, (jetStageMap ((φ.tensor ψ).app c (F.obj b)) s).QuasiIso) ∧
      (∀ x : (jetStage (((P.tensor Q).left c).obj (F.obj b)) r).V,
        (jetStageMap ((φ.tensor ψ).app c (F.obj b)) (r + word.length)).f
            ((placedLeftJetWord jets F ((P.tensor Q).left c) b r word).f x) =
          (placedLeftJetWord jets F ((P'.tensor Q').left c) b r word).f
            ((jetStageMap ((φ.tensor ψ).app c (F.obj b)) r).f x)) ∧
      (∀ ξ : (jetStage (((P.tensor Q).left c).obj (F.obj b)) r).H,
        (jetStageMap ((φ.tensor ψ).app c (F.obj b)) (r + word.length)).mapH
            ((placedLeftJetWord jets F ((P.tensor Q).left c) b r word).mapH ξ) =
          (placedLeftJetWord jets F ((P'.tensor Q').left c) b r word).mapH
            ((jetStageMap ((φ.tensor ψ).app c (F.obj b)) r).mapH ξ)) := by
  have hqi : ((φ.tensor ψ).app c (F.obj b)).QuasiIso :=
    Bimodule.Hom.tensor_quasiIso φ ψ hφ hψ c (F.obj b)
  have hchain : ∀ x : (jetStage (((P.tensor Q).left c).obj (F.obj b)) r).V,
      (jetStageMap ((φ.tensor ψ).app c (F.obj b)) (r + word.length)).f
          ((placedLeftJetWord jets F ((P.tensor Q).left c) b r word).f x) =
        (placedLeftJetWord jets F ((P'.tensor Q').left c) b r word).f
          ((jetStageMap ((φ.tensor ψ).app c (F.obj b)) r).f x) :=
    fun x => placedLeftJetWord_natural_same jets F ((φ.tensor ψ).left c) b r word x
  refine ⟨fun s => jetStageMap_quasiIso _ hqi s, hchain, fun ξ => ?_⟩
  refine Submodule.Quotient.induction_on _ ξ fun ⟨x, _⟩ => ?_
  exact congrArg Submodule.Quotient.mk (Subtype.ext (hchain x))

/-- Package combining the Lemma 6.2 balanced transverse winding obstruction with transverse
band compression and finite first-jet cuff-fraction naturality (X l.3227–3242, 3396–3403,
6042–6063, 7624–7632). -/
structure TransverseCompressionCuffPackage {C₀ C B D : DGCat k} {ι : Type}
    (P P' : Bimodule C B) (Q Q' : Bimodule B D)
    (jets : ι → FirstJet C₀) (F : DGFunctor C₀ D) where
  /-- Balanced transverse longitude pair at distinct collar heights. -/
  circlePair : BalancedTransversePair
  /-- Componentwise quasi-isomorphism on the left coefficient bimodule. -/
  leftMap : P.Hom P'
  /-- Componentwise quasi-isomorphism proof for `leftMap`. -/
  leftQuasiIso : ∀ c b, (leftMap.app c b).QuasiIso
  /-- Componentwise quasi-isomorphism on the right coefficient bimodule. -/
  rightMap : Q.Hom Q'
  /-- Componentwise quasi-isomorphism proof for `rightMap`. -/
  rightQuasiIso : ∀ b d, (rightMap.app b d).QuasiIso

namespace TransverseCompressionCuffPackage

/-- The compressed transverse band comparison induces a cohomology equivalence at every
first-jet telescope stage `s : ℕ`. -/
def stageEquiv {C₀ C B D : DGCat k} {ι : Type}
    {P P' : Bimodule C B} {Q Q' : Bimodule B D}
    {jets : ι → FirstJet C₀} {F : DGFunctor C₀ D}
    (pkg : TransverseCompressionCuffPackage P P' Q Q' jets F)
    (c : C.Obj) (b : C₀.Obj) (s : ℕ) :
    (jetStage (((P.tensor Q).left c).obj (F.obj b)) s).H ≃ₗ[k]
      (jetStage (((P'.tensor Q').left c).obj (F.obj b)) s).H :=
  LinearEquiv.ofBijective
    (jetStageMap ((pkg.leftMap.tensor pkg.rightMap).app c (F.obj b)) s).mapH
    (jetStageMap_quasiIso _
      (Bimodule.Hom.tensor_quasiIso pkg.leftMap pkg.rightMap
        pkg.leftQuasiIso pkg.rightQuasiIso c (F.obj b)) s)

/-- On cohomology, the compressed stage equivalences intertwine every finite first-jet cuff
denominator word (X l.3396–3403, 6042–6063). -/
theorem stageEquiv_placedLeftJetWord {C₀ C B D : DGCat k} {ι : Type}
    {P P' : Bimodule C B} {Q Q' : Bimodule B D}
    {jets : ι → FirstJet C₀} {F : DGFunctor C₀ D}
    (pkg : TransverseCompressionCuffPackage P P' Q Q' jets F)
    (c : C.Obj) (b : C₀.Obj) (r : ℕ) (word : List ι)
    (ξ : (jetStage (((P.tensor Q).left c).obj (F.obj b)) r).H) :
    pkg.stageEquiv c b (r + word.length)
        ((placedLeftJetWord jets F ((P.tensor Q).left c) b r word).mapH ξ) =
      (placedLeftJetWord jets F ((P'.tensor Q').left c) b r word).mapH
        (pkg.stageEquiv c b r ξ) :=
  (transverseCompression_cuff_natural pkg.leftMap pkg.rightMap
    pkg.leftQuasiIso pkg.rightQuasiIso jets F c b r word).2.2 ξ

/-- Neither orientation of the packaged balanced transverse pair lifts into any simply
connected transverse disk chart (Paper X Lemma 6.2). -/
theorem no_disk_lift {C₀ C B D : DGCat k} {ι : Type}
    {P P' : Bimodule C B} {Q Q' : Bimodule B D}
    {jets : ι → FirstJet C₀} {F : DGFunctor C₀ D}
    (pkg : TransverseCompressionCuffPackage P P' Q Q' jets F)
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    (p : C(X, Circle)) {x : X} (γ : Path x x) :
    Circle.degree Circle.expLoop + Circle.degree Circle.expLoop.symm = 0 ∧
      ¬ (∀ t, p (γ t) = Circle.expLoop t) ∧
      ¬ (∀ t, p (γ t) = Circle.expLoop.symm t) :=
  pkg.circlePair.no_common_disk_chart p γ

end TransverseCompressionCuffPackage

end TransverseAndCuff

/-! ## Section 3: Marked Knot-Cap Excision & Crossing-Word Evaluation -/

section ExcisionCap

variable {k : Type} [Field k]

/-- On a marked length-zero pair, `knotCapPairOfPlacement` evaluates as the triple composition
in `D` of the placed positive cap and the two placed pre-handle kernels (X l.3758–3763). -/
theorem knotCapPairOfPlacement_pair {T J S B D : DGCat k} (read : DGFunctor B D)
    (t : DGFunctor T B) (j : DGFunctor J B) (s : DGFunctor S B)
    (vac : B.Obj) {P : Bimodule T J} {Q : Bimodule J S} {M : S.RightModule}
    (p : P.Hom ((Bimodule.ofFunctor t).restrictTarget j))
    (q : Q.Hom ((Bimodule.ofFunctor j).restrictTarget s))
    (pos : M.Hom (s.restrictRight (B.coyoneda vac)))
    (a : T.Obj) (b : S.Obj) (c : J.Obj)
    (m : (M.obj b).V) (y : (Q.obj c b).V) (x : (P.obj a c).V) :
    let compression := (barPair (Q.right b) (P.left a) c).f (y ⊗ₜ[k] x)
    ((knotCapPairOfPlacement read t j s vac p q pos).app a).f
        ((barPair M ((P.tensor Q).left a) b).f (m ⊗ₜ[k] compression)) =
      D.compL (read.obj (t.obj a)) (read.obj (s.obj b)) (read.obj vac)
        ((read.map (s.obj b) vac).f ((pos.app b).f m))
        (D.compL (read.obj (t.obj a)) (read.obj (j.obj c)) (read.obj (s.obj b))
          ((read.map (j.obj c) (s.obj b)).f ((q.app c b).f y))
          ((read.map (t.obj a) (j.obj c)).f ((p.app a c).f x))) := by
  exact knotCapPairFromBoundary_pair (s.comp read) (t.comp read) (read.obj vac)
    (CompressionBoundaryReading.ofHom (t.comp read) (j.comp read) (s.comp read)
      (evaluatePlacedKernel read t j p) (evaluatePlacedKernel read j s q))
    (evaluatePlacedPositive read s vac pos) a b c m y x

/-- Pushing a retained length-one `crossingWord` along `t.comp read` with
`knotCapPairOfPlacement` on the right and an exterior left comparison `ψ` evaluates the
exterior bar letter through `read ∘ t` while applying `knotCapPairOfPlacement` to the
excised knot-cap coefficient (X l.3451–3455, 3758–3774). -/
theorem pushBarTensor_knotCapPairOfPlacement_crossingWord {T J S B D : DGCat k}
    (read : DGFunctor B D) (t : DGFunctor T B) (j : DGFunctor J B) (s : DGFunctor S B)
    (vac : B.Obj) {P : Bimodule T J} {Q : Bimodule J S} {M : S.RightModule}
    (p : P.Hom ((Bimodule.ofFunctor t).restrictTarget j))
    (q : Q.Hom ((Bimodule.ofFunctor j).restrictTarget s))
    (pos : M.Hom (s.restrictRight (B.coyoneda vac)))
    {L : T.LeftModule} {L' : D.LeftModule}
    (ψ : L.Hom ((t.comp read).restrictLeft L'))
    {a b : T.Obj} (m : (((P.tensor Q).tensorRight M).obj b).V)
    (f : (T.Hom a b).V) (x : (L.obj a).V) :
    ((t.comp read).pushBarTensor (knotCapPairOfPlacement read t j s vac p q pos) ψ).f
        (crossingWord ((P.tensor Q).tensorRight M) L m f x) =
      crossingWord (D.coyoneda (read.obj vac)) L'
        (((knotCapPairOfPlacement read t j s vac p q pos).app b).f m)
        ((read.map (t.obj a) (t.obj b)).f ((t.map a b).f f))
        ((ψ.app a).f x) :=
  (t.comp read).pushBarTensor_crossingWord
    (knotCapPairOfPlacement read t j s vac p q pos) ψ m f x

/-- Pushing a length-one `crossingWord` along `s.comp read` with `evaluatePlacedPositive`
on the right evaluates both the positive cap coefficient and the exterior bar arrow via
`read` (F l.607–610, X l.3451–3455, 3758–3774). -/
theorem pushBarTensor_evaluatePlacedPositive_crossingWord {S B D : DGCat k}
    (read : DGFunctor B D) (s : DGFunctor S B) (vac : B.Obj) {M : S.RightModule}
    (pos : M.Hom (s.restrictRight (B.coyoneda vac)))
    {L : S.LeftModule} {L' : D.LeftModule}
    (ψ : L.Hom ((s.comp read).restrictLeft L'))
    {a b : S.Obj} (m : (M.obj b).V) (f : (S.Hom a b).V) (x : (L.obj a).V) :
    ((s.comp read).pushBarTensor (evaluatePlacedPositive read s vac pos) ψ).f
        (crossingWord M L m f x) =
      crossingWord (D.coyoneda (read.obj vac)) L'
        ((read.map (s.obj b) vac).f ((pos.app b).f m))
        ((read.map (s.obj a) (s.obj b)).f ((s.map a b).f f))
        ((ψ.app a).f x) :=
  (s.comp read).pushBarTensor_crossingWord (evaluatePlacedPositive read s vac pos) ψ m f x

/-- Applying `DGFunctor.pairedRightMap` to a retained length-one `crossingWord` transforms
only the induced right handle coefficient while keeping the exterior bar letter and left
test coefficient fixed (X l.3447–3472, 3764–3774). -/
theorem pairedRightMap_crossingWord {C D : DGCat k} (i : DGFunctor C D)
    {M M' : C.RightModule} (δ : M.Hom M') (L : C.LeftModule)
    {a b : D.Obj} (m : ((i.induceRight M).obj b).V)
    (f : (D.Hom a b).V) (x : ((i.induceLeft L).obj a).V) :
    (i.pairedRightMap δ L).f (crossingWord (i.induceRight M) (i.induceLeft L) m f x) =
      crossingWord (i.induceRight M') (i.induceLeft L)
        ((((Bimodule.diagonal D).restrictTarget i).tensorRightMap δ).app b |>.f m) f x :=
  barMapRight_crossingWord (((Bimodule.diagonal D).restrictTarget i).tensorRightMap δ)
    (i.induceLeft L) m f x

/-- **Marked knot-cap excision and crossing-word bridge** (F l.554–576, 607–610, 692–713;
X l.3447–3472, 3613–3619, 3758–3777). Packages a marked excision `exc` with an independent
face evaluation `eval`, two placed pre-handle kernels, a placed positive cap, and an exterior
left test comparison, unifying `KnotCapExcision` with `Survival/PairedComparison`. -/
structure ExcisionCapBridge {X : ClosedSmooth4} {cut : Cut X}
    {o : X.Orientation} {Th : ThomModel} {seam : cut.Seam} {C : seam.ProductCollar}
    {face : FaceTheory k o cut Th}
    (exc : MarkedExcision face C) {D : DGCat k} (eval : DGFunctor face.C D)
    (T J S : DGCat k)
    (t : DGFunctor T (exc.bands.relTensor exc.negative exc.positive))
    (j : DGFunctor J (exc.bands.relTensor exc.negative exc.positive))
    (s : DGFunctor S (exc.bands.relTensor exc.negative exc.positive))
    (P : Bimodule T J) (Q : Bimodule J S) (M : S.RightModule)
    (L : T.LeftModule) (L' : D.LeftModule) where
  /-- First placed pre-handle kernel in the marked relative Hom presentation. -/
  leftKernel : P.Hom ((Bimodule.ofFunctor t).restrictTarget j)
  /-- Second placed pre-handle kernel in the marked relative Hom presentation. -/
  rightKernel : Q.Hom ((Bimodule.ofFunctor j).restrictTarget s)
  /-- Placed positive cap coefficient read against the marked vacuum. -/
  positiveCap : M.Hom (s.restrictRight
    ((exc.bands.relTensor exc.negative exc.positive).coyoneda exc.vacuum))
  /-- Exterior left-module comparison along `t ∘ (exc.compare ∘ eval)`. -/
  leftTest : L.Hom ((t.comp (exc.compare.comp eval)).restrictLeft L')

namespace ExcisionCapBridge

variable {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {Th : ThomModel} {seam : cut.Seam} {C : seam.ProductCollar}
  {face : FaceTheory k o cut Th}
  {exc : MarkedExcision face C} {D : DGCat k} {eval : DGFunctor face.C D}
  {T J S : DGCat k}
  {t : DGFunctor T (exc.bands.relTensor exc.negative exc.positive)}
  {j : DGFunctor J (exc.bands.relTensor exc.negative exc.positive)}
  {s : DGFunctor S (exc.bands.relTensor exc.negative exc.positive)}
  {P : Bimodule T J} {Q : Bimodule J S} {M : S.RightModule}
  {L : T.LeftModule} {L' : D.LeftModule}

/-- The excised knot-cap right-module comparison obtained by pasting both evaluated kernels
and contracting the splitting surface against the positive cap (X l.3758–3763). -/
def pairMap (B : ExcisionCapBridge exc eval T J S t j s P Q M L L') :
    ((P.tensor Q).tensorRight M).Hom
      ((t.comp (exc.compare.comp eval)).restrictRight
        (D.coyoneda ((exc.compare.comp eval).obj exc.vacuum))) :=
  knotCapPairOfExcision exc eval t j s B.leftKernel B.rightKernel B.positiveCap

/-- The evaluated positive cap right-module map at the marked vacuum. -/
def positiveMap (B : ExcisionCapBridge exc eval T J S t j s P Q M L L') :
    M.Hom ((s.comp (exc.compare.comp eval)).restrictRight
      (D.coyoneda ((exc.compare.comp eval).obj exc.vacuum))) :=
  evaluatePlacedPositive (exc.compare.comp eval) s exc.vacuum B.positiveCap

/-- On a marked length-zero pair, `pairMap` composes the evaluated positive cap and the two
evaluated pre-handle kernels in `D` (X l.3758–3763). -/
theorem pairMap_pair (B : ExcisionCapBridge exc eval T J S t j s P Q M L L')
    (a : T.Obj) (b : S.Obj) (c : J.Obj)
    (m : (M.obj b).V) (y : (Q.obj c b).V) (x : (P.obj a c).V) :
    let E := exc.compare.comp eval
    let compression := (barPair (Q.right b) (P.left a) c).f (y ⊗ₜ[k] x)
    (B.pairMap.app a).f
        ((barPair M ((P.tensor Q).left a) b).f (m ⊗ₜ[k] compression)) =
      D.compL (E.obj (t.obj a)) (E.obj (s.obj b)) (E.obj exc.vacuum)
        ((E.map (s.obj b) exc.vacuum).f ((B.positiveCap.app b).f m))
        (D.compL (E.obj (t.obj a)) (E.obj (j.obj c)) (E.obj (s.obj b))
          ((E.map (j.obj c) (s.obj b)).f ((B.rightKernel.app c b).f y))
          ((E.map (t.obj a) (j.obj c)).f ((B.leftKernel.app a c).f x))) :=
  knotCapPairOfPlacement_pair (exc.compare.comp eval) t j s exc.vacuum
    B.leftKernel B.rightKernel B.positiveCap a b c m y x

/-- Transport a length-one `crossingWord` through the excised knot-cap comparison
`B.pairMap` and exterior left test `B.leftTest` (X l.3451–3455, 3758–3774). -/
theorem pushBarTensor_crossingWord (B : ExcisionCapBridge exc eval T J S t j s P Q M L L')
    {a b : T.Obj} (m : (((P.tensor Q).tensorRight M).obj b).V)
    (f : (T.Hom a b).V) (x : (L.obj a).V) :
    ((t.comp (exc.compare.comp eval)).pushBarTensor B.pairMap B.leftTest).f
        (crossingWord ((P.tensor Q).tensorRight M) L m f x) =
      crossingWord (D.coyoneda ((exc.compare.comp eval).obj exc.vacuum)) L'
        ((B.pairMap.app b).f m)
        (((exc.compare.comp eval).map (t.obj a) (t.obj b)).f ((t.map a b).f f))
        ((B.leftTest.app a).f x) :=
  pushBarTensor_knotCapPairOfPlacement_crossingWord (exc.compare.comp eval) t j s exc.vacuum
    B.leftKernel B.rightKernel B.positiveCap B.leftTest m f x

/-- Transport a length-one `crossingWord` through `pairedRightMap` induced along an outer
dg functor `i : DGFunctor T D'` with right comparison `B.pairMap`, keeping the exterior
letter `f` and left test fixed (X l.3447–3472, 3764–3774). -/
theorem pairedRightMap_crossingWord (B : ExcisionCapBridge exc eval T J S t j s P Q M L L')
    {D' : DGCat k} (i : DGFunctor T D') (Ltest : T.LeftModule)
    {a b : D'.Obj} (m : ((i.induceRight ((P.tensor Q).tensorRight M)).obj b).V)
    (f : (D'.Hom a b).V) (x : ((i.induceLeft Ltest).obj a).V) :
    (i.pairedRightMap B.pairMap Ltest).f
        (crossingWord (i.induceRight ((P.tensor Q).tensorRight M)) (i.induceLeft Ltest) m f x) =
      crossingWord
        (i.induceRight ((t.comp (exc.compare.comp eval)).restrictRight
          (D.coyoneda ((exc.compare.comp eval).obj exc.vacuum))))
        (i.induceLeft Ltest)
        ((((Bimodule.diagonal D').restrictTarget i).tensorRightMap B.pairMap).app b |>.f m)
        f x :=
  ExcisionSupportAssembly.pairedRightMap_crossingWord i B.pairMap Ltest m f x

/-- The terminal positive product unit evaluates to the identity at the marked empty link
of the independent face (F l.607–610, X l.3775–3777). -/
theorem marked_vacuum_id (_B : ExcisionCapBridge exc eval T J S t j s P Q M L L') :
    let A := exc.bands.relTensor exc.negative exc.positive
    let E := exc.compare.comp eval
    let positive := evaluatePlacedPositive E (DGFunctor.id A) exc.vacuum
      ((DGFunctor.id A).coyonedaMap exc.vacuum)
    let mark := congrArg eval.obj exc.compare_vacuum
    (D.castHom mark mark).f ((positive.app exc.vacuum).f (A.id exc.vacuum)) =
      D.id (eval.obj face.vacObj) :=
  evaluatePlacedPositive_marked_id exc eval

/-- Reflected band stacking in the marked excision uses the reversed order of the two foot
charts (F l.692–713, 1515–1545; X l.3613–3619). -/
theorem reflected_foot_stack (_B : ExcisionCapBridge exc eval T J S t j s P Q M L L')
    {p q r : exc.bands.Conf}
    {a : C.BandTangle (exc.profile p) (exc.profile q)}
    {b : C.BandTangle (exc.profile q) (exc.profile r)}
    {ab : C.BandTangle (exc.profile p) (exc.profile r)}
    (stack : C.Stacks a b ab)
    (ha : C.BandRegular (a.surface.pullback C.reverseBand))
    (hb : C.BandRegular (b.surface.pullback C.reverseBand))
    (hab : C.BandRegular (ab.surface.pullback C.reverseBand)) :
    exc.bands.mulObj (exc.bandObj r q (b.reflect hb)) (exc.bandObj q p (a.reflect ha)) =
      exc.bandObj r p (ab.reflect hab) :=
  reflectedFootIndex exc stack ha hb hab

/-- Both signed collar absorptions and all three internal differentials survive evaluation
through a bank reading `r` of `exc.toMarkedBanks` into `face` followed by `eval`
(F l.554–576; X l.3613–3619, 3758–3763). -/
theorem evaluated_crossing_d (_B : ExcisionCapBridge exc eval T J S t j s P Q M L L')
    (r : exc.toMarkedBanks.Reading face)
    (x y : (exc.bands.relTensor exc.negative exc.positive).Obj)
    {a b : (exc.bands.Cat x.1 y.1).Obj}
    (m : ((exc.negative.homModule x.2.1 y.2.1).obj b).V)
    (f : ((exc.bands.Cat x.1 y.1).Hom a b).V)
    (l : ((exc.positive.homModule x.2.2 y.2.2).obj a).V) :
    let value := (eval.map (r.obj x) (r.obj y)).f
    let e := r.place x y
    (D.Hom (eval.obj (r.obj x)) (eval.obj (r.obj y))).d (value (e.crossing m f l)) =
      value (e 0 b m ((exc.positive.homModule x.2.2 y.2.2).actL a b f l)) -
      value (e 0 a ((exc.negative.homModule x.2.1 y.2.1).actR a b m f) l) -
      value (e.crossing (((exc.negative.homModule x.2.1 y.2.1).obj b).d m) f l) -
      value (e.crossing (((exc.negative.homModule x.2.1 y.2.1).obj b).sgn m)
        (((exc.bands.Cat x.1 y.1).Hom a b).d f) l) -
      value (e.crossing (((exc.negative.homModule x.2.1 y.2.1).obj b).sgn m)
        (((exc.bands.Cat x.1 y.1).Hom a b).sgn f)
        (((exc.positive.homModule x.2.2 y.2.2).obj a).d l)) :=
  r.evaluatedCrossing_d eval x y m f l

end ExcisionCapBridge

end ExcisionCap

/-! ## Section 4: Pasted Product-Cap Evaluation & Torus-Power Class Survival -/

section ProductCapSurvival

variable {k : Type} [CommRing k]

/-- Evaluation of a local `Survival.ProductCap k` through the pasted diagonal comparison
`DGFunctor.productCapPaste` of a dg evaluation functor `F : DGFunctor C D` at a marked empty
boundary object `vac : C.Obj` (X l.3613–3620, 8164–8172; F:1.1(1),(4)). -/
structure PastedProductCapModel {C D : DGCat k} (F : DGFunctor C D) (vac : C.Obj) where
  /-- Local product-cap coefficient complex, empty cycle, and parallel-pair insertion. -/
  cap : Survival.ProductCap k
  /-- Chain map pasting the local cap into the two-factor diagonal at `(vac, vac)`. -/
  paste : GComplex.Hom cap.C (((Bimodule.diagonal C).tensor (Bimodule.diagonal C)).obj vac vac)

namespace PastedProductCapModel

variable {C D : DGCat k} {F : DGFunctor C D} {vac : C.Obj}

/-- The evaluated product-cap chain map into `D.Hom (F.obj vac) (F.obj vac)` obtained by
contracting the shared diagonal and applying `F` (X l.3613–3619). -/
def evalCap (M : PastedProductCapModel F vac) :
    GComplex.Hom M.cap.C (D.Hom (F.obj vac) (F.obj vac)) :=
  (F.productCapPaste.app vac vac).comp M.paste

/-- Contracting the common diagonal from the right bank gives the exact same evaluated
product-cap chain map (X l.3615–3619). -/
theorem evalCap_fromRight (M : PastedProductCapModel F vac) :
    M.evalCap =
      ((F.relativeDiagonalMap.comp (Bimodule.rightUnitHom (Bimodule.diagonal C))).app vac vac).comp
        M.paste := by
  rw [evalCap, F.productCapPaste_fromRight]

/-- Evaluating the `j`-th parallel-pair class from the left or right bank produces the same
cohomology class in `(D.Hom (F.obj vac) (F.obj vac)).H`. -/
theorem evalCap_mapH_fromRight (M : PastedProductCapModel F vac) (j : ℕ) :
    M.evalCap.mapH (M.cap.cls j) =
      (((F.relativeDiagonalMap.comp
          (Bimodule.rightUnitHom (Bimodule.diagonal C))).app vac vac).comp M.paste).mapH
        (M.cap.cls j) :=
  congrArg (fun φ => φ.mapH (M.cap.cls j)) M.evalCap_fromRight

/-- When the `j`-th pasted product-cap cycle is represented by a length-zero bar pair
`(g ⊗ₜ f)` at a shared boundary object `b : C.Obj`, its evaluated cohomology class is the
class of the composite `(F.map b vac).f g ∘ (F.map vac b).f f` (X l.3613–3619, 8165–8170). -/
theorem evalCap_cls_of_pair (M : PastedProductCapModel F vac) (j : ℕ) (b : C.Obj)
    (f : (C.Hom vac b).V) (g : (C.Hom b vac).V)
    (hpair : M.paste.f (M.cap.term j) =
      (barPair (C.coyoneda vac) (C.yoneda vac) b).f (g ⊗ₜ[k] f))
    (hclosed : (D.Hom (F.obj vac) (F.obj vac)).d
      ((D.comp (F.obj vac) (F.obj b) (F.obj vac)).f
        ((F.map b vac).f g ⊗ₜ[k] (F.map vac b).f f)) = 0) :
    M.evalCap.mapH (M.cap.cls j) =
      (D.Hom (F.obj vac) (F.obj vac)).cls
        ((D.comp (F.obj vac) (F.obj b) (F.obj vac)).f
          ((F.map b vac).f g ⊗ₜ[k] (F.map vac b).f f))
        hclosed := by
  have heval : M.evalCap.f (M.cap.term j) =
      (D.comp (F.obj vac) (F.obj b) (F.obj vac)).f
        ((F.map b vac).f g ⊗ₜ[k] (F.map vac b).f f) := by
    change (F.productCapPaste.app vac vac).f (M.paste.f (M.cap.term j)) = _
    rw [hpair]
    exact F.productCapPaste_pair vac b vac f g
  have hclosed' : (D.Hom (F.obj vac) (F.obj vac)).d (M.evalCap.f (M.cap.term j)) = 0 := by
    rw [heval]
    exact hclosed
  rw [M.cap.map_cls M.evalCap j hclosed']
  congr 1

end PastedProductCapModel

/-- Cohomology-level associativity of pasting three product caps before evaluating along `F`
(X l.3616–3619). -/
theorem productCapPaste_assoc_mapH {C D : DGCat k} (F : DGFunctor C D) (a c : C.Obj) :
    let I := Bimodule.diagonal C
    let μ := Bimodule.leftUnitHom I
    ((F.productCapPaste.comp ((Bimodule.Hom.id I).tensor μ)).app a c).mapH =
      (((F.productCapPaste.comp (μ.tensor (Bimodule.Hom.id I))).comp
        (Bimodule.associatorInvHom I I I)).app a c).mapH := by
  dsimp only
  rw [F.productCapPaste_assoc]

/-- Full torus-power survival package for a pasted product cap (Paper X §13, l.8164–8173;
Theorem 10.6, l.6381–6383, 6451–6453). Combines `PastedProductCapModel` with a linear
comparison into a target cohomology module `V` intertwining the local pair-insertion map
with multiplication by the trace scalar `t`. -/
structure PastedProductCapSurvival {C D : DGCat k} (F : DGFunctor C D) (vac : C.Obj)
    (A V : Type) [Monoid A] [AddCommGroup V] [Module k V]
    extends PastedProductCapModel F vac where
  /-- Linear comparison out of the evaluated endomorphism cohomology at `F.obj vac`. -/
  compare : (D.Hom (F.obj vac) (F.obj vac)).H →ₗ[k] V
  /-- Endomorphism of `V` representing geometric insertion of one parallel torus pair. -/
  insert : V →ₗ[k] V
  /-- Scalar embedding `A → V` reading powers of the trace parameter. -/
  scal : A → V
  /-- Trace parameter multiplied by each parallel torus pair. -/
  trace : A
  /-- Empty cap normalization (`j = 0`). -/
  hzero : compare (toPastedProductCapModel.evalCap.mapH (cap.cls 0)) = scal 1
  /-- Locality of parallel-pair insertion through pasted product-cap evaluation and `compare`. -/
  hpair : (compare ∘ₗ toPastedProductCapModel.evalCap.mapH) ∘ₗ cap.pair.mapH =
    insert ∘ₗ (compare ∘ₗ toPastedProductCapModel.evalCap.mapH)
  /-- Single-pair normalization identifying `insert` with multiplication by `trace`. -/
  hscal : ∀ a, insert (scal a) = scal (trace * a)

namespace PastedProductCapSurvival

variable {C D : DGCat k} {F : DGFunctor C D} {vac : C.Obj}
  {A V : Type} [Monoid A] [AddCommGroup V] [Module k V]

/-- Adding one local parallel pair advances the compared pasted product-cap class by `insert`
(X l.8169–8170). -/
theorem eval_cls_succ (S : PastedProductCapSurvival F vac A V) (j : ℕ) :
    S.compare (S.evalCap.mapH (S.cap.cls (j + 1))) =
      S.insert (S.compare (S.evalCap.mapH (S.cap.cls j))) := by
  calc
    S.compare (S.evalCap.mapH (S.cap.cls (j + 1)))
        = (S.compare ∘ₗ S.evalCap.mapH) (S.cap.pair.mapH (S.cap.cls j)) := by
            rw [S.cap.cls_succ j]; rfl
    _ = S.insert (S.compare (S.evalCap.mapH (S.cap.cls j))) :=
          LinearMap.congr_fun S.hpair (S.cap.cls j)

/-- **Torus-power class formula through pasted product-cap evaluation** (X l.8168–8172):
every `j`-pair cap class maps to `scal (trace ^ j)`. -/
theorem eval_cls_eq_powers (S : PastedProductCapSurvival F vac A V) :
    ∀ j : ℕ, S.compare (S.evalCap.mapH (S.cap.cls j)) = S.scal (S.trace ^ j) :=
  S.cap.map_cls_eq_powers (S.compare ∘ₗ S.evalCap.mapH) S.insert S.scal S.trace
    S.hzero S.hpair S.hscal

/-- The same torus-power identity holds when contracting the product cap from the right bank
via `productCapPaste_fromRight` (X l.3615–3619, 8168–8172). -/
theorem eval_cls_fromRight_eq_powers (S : PastedProductCapSurvival F vac A V) (j : ℕ) :
    S.compare ((((F.relativeDiagonalMap.comp
        (Bimodule.rightUnitHom (Bimodule.diagonal C))).app vac vac).comp S.paste).mapH
      (S.cap.cls j)) = S.scal (S.trace ^ j) := by
  rw [← S.evalCap_mapH_fromRight j]
  exact S.eval_cls_eq_powers j

/-- **Torus-power class survival (linear independence)**: whenever the trace-power images
`fun j => S.scal (S.trace ^ j)` are linearly independent over `k`, both the local cap classes
`fun j => S.cap.cls j` and their pasted evaluations `fun j => S.evalCap.mapH (S.cap.cls j)`
are linearly independent over `k` (X l.8160–8180). -/
theorem cls_and_eval_linearIndependent (S : PastedProductCapSurvival F vac A V)
    (hind : LinearIndependent k (fun j : ℕ => S.scal (S.trace ^ j))) :
    LinearIndependent k (fun j : ℕ => S.cap.cls j) ∧
      LinearIndependent k (fun j : ℕ => S.evalCap.mapH (S.cap.cls j)) := by
  have hcomp : LinearIndependent k
      (fun j : ℕ => S.compare (S.evalCap.mapH (S.cap.cls j))) := by
    simpa only [S.eval_cls_eq_powers] using hind
  have hcap : LinearIndependent k (fun j : ℕ => S.cap.cls j) :=
    LinearIndependent.of_comp (S.compare ∘ₗ S.evalCap.mapH) hcomp
  have heval : LinearIndependent k (fun j : ℕ => S.evalCap.mapH (S.cap.cls j)) :=
    LinearIndependent.of_comp S.compare hcomp
  exact ⟨hcap, heval⟩

end PastedProductCapSurvival

/-- **Necessity of retaining the pair-insertion law `hpair`**: preserving only the empty
vacuum vector (`f 1 = 1`) does not prevent killing the first torus variable `X` or collapsing
linear independence of the power family `fun j => f (X ^ j)` (X l.3742–3745, 8170–8171). -/
theorem vacuum_preservation_insufficient_for_powers [Nontrivial k] :
    ∃ f : Polynomial k →ₗ[k] Polynomial k,
      f 1 = 1 ∧ f Polynomial.X = 0 ∧ (Polynomial.X : Polynomial k) ≠ 0 ∧
        ¬ LinearIndependent k (fun j : ℕ => f (Polynomial.X ^ j)) := by
  obtain ⟨f, h1, hX, hne⟩ := Survival.vacuum_preserving_insufficient (k := k)
  refine ⟨f, h1, hX, hne, fun hind => ?_⟩
  have hzero : f (Polynomial.X ^ (1 : ℕ)) = 0 := by simpa only [pow_one] using hX
  exact hind.ne_zero 1 hzero

end ProductCapSurvival

end ExoticS4.Sewing.ExcisionSupportAssembly
