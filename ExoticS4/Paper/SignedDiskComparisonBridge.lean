/-
Signed disk comparison bridge: constructive discharge of `AdmitsSignedDiskComparison`,
uniform characteristic-`p` / mod-41 signed ball specialization, omitted-disk shell
restoration & band-slide recut Künneth placement, and localized bank-mark cap-pairing
(nodes C3 → C8/C9; Paper F §2.5, l.1547–1575, 2712–2755, 3148–3169; Paper X l.2023–2024,
2241–2242, 3859–3862).
-/
module

public import ExoticS4.Lib.Gluing.BandSlideFilling
public import ExoticS4.Lib.Gluing.BandSlideTuple
public import ExoticS4.Lib.Gluing.LeeBendMarkingBridge
public import ExoticS4.Lib.Gluing.LocalizedBankMarks
public import ExoticS4.Lib.Gluing.OmittedDiskCylinder
public import ExoticS4.Lib.Gluing.SignedDiskReduction
public import ExoticS4.Paper.AnnularClosure
public import ExoticS4.Paper.SelectedTail

/-!
# Signed disk comparison, mod-41 specialization, recut placement, and localized bank pairing

This module bridges the integral signed-ball reduction (`SignedDiskReduction`, `SelectedTail`),
calibrated C3 arc gluing (`LeeBendMarkingBridge`), omitted-disk shell restorations and cyclic
band-slide recuts (`OmittedDiskCylinder`, `BandSlideFilling`, `BandSlideTuple`), and localized
bank-mark cap pairings (`LocalizedBankMarks`) toward `AnnularClosure` and C8/C9:

1. **Constructive discharge of `AdmitsSignedDiskComparison k` (`AnnularClosure.lean`)**:
   - Proves `SelectedTail.diskDenominator_even`, `diskDenominator_pos`, and
     `diskDenominator_ne_zero`, plus automatic injectivity and `FaithfulSMul` for any
     characteristic-zero `Algebra (Localization.Away b) k`.
   - Packages `IntegralSignedBallComparisonData` on top of any characteristic-zero
     `DerivedGluingTheory k` (in particular `CalibratedArcGluingPackage.toDerivedGluingTheory`),
     proving `admitsSignedDiskComparison_of_faithfulFiber` via
     `IntegralSignedBallOps.eq_of_generic_marking`.
   - Provides base-change transfer of `AdmitsSignedDiskComparison` along field embeddings
     `k →+* k'`.
2. **Uniform characteristic-`p` and mod-41 signed ball specialization (`specializeMarkingAt41`)**:
   - Wires `SelectedTail.diskReduction41`, `signedDiskReductionMap_comp`,
     `IntegralSignedBallOps.specializeMarkingAtPrime`, `SelectedTail.seed_specializes_zero`, and
     `SelectedTail.twist_fixes_word` into `Mod41SignedBallPackage`, transporting a single generic
     `CalibratedArcGluingPackage` and faithful `IntegralSignedBallOps.Fiber` to any good residue
     field (and in particular any `CharP F 41` recipient field) while preserving
     `SignedBallMarking.cylinder`, `SignedBallMarking.reindex_ball`, seed annihilation, and
     Frobenius-power twist fixation.
3. **Omitted-disk shell restoration & band-slide recut Künneth placement**:
   - Combines `SphericalCobordism.isotopic_of_disk_restorations`,
     `SignedBallMarking.disk_restorations_boundary`, `SignedBallMarking.recut_filling_boundary`,
     and `DGCat.DGFunctor.placeTensorHom_target` / `_source` / `placed_end_nilpotent` to establish
     explicit chain-level primitives, cohomology equality, target/source composition compatibility,
     and mod-41 twist fixation on jointly placed Künneth Hom classes.
4. **Localized bank-mark cap-pairing bridge (`SignedBankPairingPackage`)**:
   - Bundles `DerivedGluingTheory k`, `ClosedEvaluation k G.lasagna X o cut`, and a localized cut
     functor `loc : DGFunctor E.face.C D` with Kan-extended positive/negative bank caps, wiring
     `bankTests_quasiIso`, `widthCofiber_bankTests`, `derivedChangeOfRings_bankClasses`,
     `localizedPairInCutOrder_test`, and `torusPairs_bankTests` into a direct linear-independence
     criterion for `G.lasagna.torusPairs X o cap`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4

open CategoryTheory DGCat Gl2 Gl2.Tangle Movie Strict Strict.Trace
open SignedSweepReading Annular.MeridionalCut PageDisk
open scoped TensorProduct

/-! ### Part 1: Constructive discharge of `AdmitsSignedDiskComparison k` & base-change -/

section SignedDiskComparisonDischarge

namespace SelectedTail

/-- The uniform disk denominator `diskDenominator localCoefficients` is always even in `ℤ`
(Paper F l.1547–1559). -/
theorem diskDenominator_even (localCoefficients : List ℚ) :
    Even (diskDenominator localCoefficients : ℤ) :=
  ⟨((localCoefficients.map Rat.den).prod : ℤ), by
    simp only [diskDenominator, Nat.cast_mul, Nat.cast_ofNat]
    ring⟩

/-- The uniform disk denominator `diskDenominator localCoefficients` is strictly positive. -/
theorem diskDenominator_pos (localCoefficients : List ℚ) :
    0 < diskDenominator localCoefficients := by
  refine Nat.mul_pos (by decide) ?_
  refine List.prod_pos ?_
  intro d hd
  rcases List.mem_map.mp hd with ⟨c, _, rfl⟩
  exact c.den_pos

/-- The uniform disk denominator `diskDenominator localCoefficients` is nonzero in `ℤ`. -/
theorem diskDenominator_ne_zero (localCoefficients : List ℚ) :
    (diskDenominator localCoefficients : ℤ) ≠ 0 :=
  Int.natCast_ne_zero.mpr (Nat.ne_of_gt (diskDenominator_pos localCoefficients))

end SelectedTail

/-- Two `Algebra A k` structures with equal structure homomorphisms `algebraMap` are equal. -/
theorem algebra_eq_of_algebraMap_eq {A k : Type} [CommRing A] [CommRing k]
    (alg₁ alg₂ : Algebra A k)
    (h : @algebraMap A k _ _ alg₁ = @algebraMap A k _ _ alg₂) :
    alg₁ = alg₂ :=
  Algebra.algebra_ext alg₁ alg₂ fun a => RingHom.congr_fun h a

/-- Transport an `IntegralSignedBallOps.Fiber` across two `Algebra A k` structures whose
structure maps `algebraMap` coincide (for instance via `signedDiskReductionMap_comp`). -/
def IntegralSignedBallOps.Fiber.castAlgebra {A k : Type} [CommRing A] [Field k]
    {T : Gl2DiskTheory k} {U : CoherentDiskAlgebra k T} {L : LasagnaTheory k}
    {I : IntegralSignedBallOps A} {E : DiskBallEvaluator U}
    {label : ∀ ℓ, L.algebra.H ℓ ≃ₗ[k] E.signed.linkHomology ℓ}
    {alg₁ alg₂ : Algebra A k}
    (h : @algebraMap A k _ _ alg₁ = @algebraMap A k _ _ alg₂)
    (F : @IntegralSignedBallOps.Fiber A k _ _ alg₁ T U I E L label) :
    @IntegralSignedBallOps.Fiber A k _ _ alg₂ T U I E L label :=
  algebra_eq_of_algebraMap_eq alg₁ alg₂ h ▸ F

/-- Canonical characteristic-zero coefficient map `ℤ[1/b] →+* k` for any nonzero denominator `b`
(Paper F §2.5, l.1547–1567). -/
def charZeroDiskMap (b : ℤ) (k : Type) [Field k] [CharZero k] (hb : b ≠ 0) :
    Localization.Away b →+* k :=
  IsLocalization.Away.lift b (g := Int.castRingHom k)
    (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hb))

/-- In characteristic zero, `charZeroDiskMap` agrees with `signedDiskReductionMap` at `p = 0`. -/
theorem charZeroDiskMap_eq_reduction (b : ℤ) (k : Type) [Field k] [CharZero k] (hb : b ≠ 0) :
    charZeroDiskMap b k hb =
      signedDiskReductionMap b 0 k (by simpa only [Nat.cast_zero, zero_dvd_iff] using hb) :=
  IsLocalization.ringHom_ext (Submonoid.powers b) (Subsingleton.elim _ _)

/-- Any ring homomorphism between characteristic-zero fields intertwines the canonical
`charZeroDiskMap` coefficient homomorphisms. -/
theorem charZeroDiskMap_comp {b : ℤ} {k k' : Type} [Field k] [Field k']
    [CharZero k] [CharZero k'] (hb : b ≠ 0) (f : k →+* k') :
    f.comp (charZeroDiskMap b k hb) = charZeroDiskMap b k' hb :=
  IsLocalization.ringHom_ext (Submonoid.powers b) (Subsingleton.elim _ _)

/-- Any `Algebra (Localization.Away b) k` structure on a characteristic-zero field has an
injective structure map `algebraMap`. -/
theorem localizationAway_algebraMap_injective {b : ℤ} {k : Type} [Field k] [CharZero k]
    [Algebra (Localization.Away b) k] :
    Function.Injective (algebraMap (Localization.Away b) k) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨n, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers b) x
  have hspec : algebraMap ℤ (Localization.Away b) (s : ℤ) *
      IsLocalization.mk' (Localization.Away b) n s =
      algebraMap ℤ (Localization.Away b) n := by
    simpa only [mul_comm] using IsLocalization.mk'_spec (Localization.Away b) n s
  have hmap := congrArg (algebraMap (Localization.Away b) k) hspec
  rw [map_mul, hx, mul_zero] at hmap
  have hcomp : (algebraMap (Localization.Away b) k).comp (algebraMap ℤ (Localization.Away b)) =
      Int.castRingHom k := Subsingleton.elim _ _
  have hn0 : (n : k) = 0 := by
    have h1 := RingHom.congr_fun hcomp n
    simpa only [RingHom.comp_apply, Int.coe_castRingHom] using h1.symm.trans hmap.symm
  have hn : n = 0 := Int.cast_eq_zero.mp hn0
  exact (congrArg (fun r => IsLocalization.mk' (Localization.Away b) r s) hn).trans
    (IsLocalization.mk'_zero s)

/-- Any `Algebra (Localization.Away b) k` structure on a characteristic-zero field is
automatically faithful (`FaithfulSMul`). -/
theorem localizationAway_faithfulSMul {b : ℤ} {k : Type} [Field k] [CharZero k]
    [Algebra (Localization.Away b) k] :
    FaithfulSMul (Localization.Away b) k :=
  (faithfulSMul_iff_algebraMap_injective (Localization.Away b) k).mpr
    localizationAway_algebraMap_injective

/-- The canonical characteristic-zero disk coefficient map `ℤ[1/b] →+* k` is injective. -/
theorem charZeroDiskMap_injective {b : ℤ} {k : Type} [Field k] [CharZero k] (hb : b ≠ 0) :
    Function.Injective (charZeroDiskMap b k hb) := by
  let _ : Algebra (Localization.Away b) k := (charZeroDiskMap b k hb).toAlgebra
  exact localizationAway_algebraMap_injective

/-- Constructive discharge of `AdmitsSignedDiskComparison k` from any characteristic-zero
`DerivedGluingTheory k`, even nonzero denominator `b`, flat integral local Hom model `I`, and
faithful generic fiber `F` (Paper F §2.5, l.1547–1567; Paper X l.3859–3862). -/
theorem admitsSignedDiskComparison_of_faithfulFiber {k : Type} [Field k] [CharZero k]
    (G : DerivedGluingTheory k) {b : ℤ} (heven : Even b) (hb : b ≠ 0)
    [Algebra (Localization.Away b) k]
    (I : IntegralSignedBallOps (Localization.Away b))
    (F : I.Fiber G.marking.evaluator G.lasagna G.marking.label)
    (faithful : ∀ ℓ B, Function.Injective (F.read ℓ B)) :
    AdmitsSignedDiskComparison k := by
  have : FaithfulSMul (Localization.Away b) k := localizationAway_faithfulSMul
  exact ⟨G, b, heven, hb, inferInstance, I,
    IntegralSignedBallOps.eq_of_generic_marking G.marking F faithful, ⟨F⟩⟩

/-- **Integral signed-ball comparison data on a characteristic-zero `DerivedGluingTheory k`**
(nodes C3 → C9; Paper F §2.5, l.1547–1575; Paper X l.3859–3862).

Packages a finite list of rational local coefficients (`SelectedTail.diskDenominator`), flat
integral local Hom models over `ℤ[1/b₀]`, and a faithful characteristic-zero geometric fiber on
`G`. Automatically proves `I.ordinary = I.signed` on every geometric ball and discharges
`AdmitsSignedDiskComparison k`. -/
structure IntegralSignedBallComparisonData {k : Type} [Field k] [CharZero k]
    (G : DerivedGluingTheory k) where
  /-- Finite list of local rational Reidemeister, Morse, framing, coherence, and bend
  coefficients whose denominators determine the uniform even denominator `b₀`. -/
  localCoefficients : List ℚ
  /-- Flat integral local Hom models over `ℤ[1/b₀]` for every geometric ball. -/
  ops : IntegralSignedBallOps
    (Localization.Away (SelectedTail.diskDenominator localCoefficients : ℤ))
  /-- Geometric reading of `ops` in the characteristic-zero fiber `G`. -/
  fiber :
    letI := (charZeroDiskMap (SelectedTail.diskDenominator localCoefficients : ℤ) k
      (SelectedTail.diskDenominator_ne_zero localCoefficients)).toAlgebra
    ops.Fiber G.marking.evaluator G.lasagna G.marking.label
  /-- Faithfulness of the characteristic-zero geometric reading on every ball. -/
  faithful :
    letI := (charZeroDiskMap (SelectedTail.diskDenominator localCoefficients : ℤ) k
      (SelectedTail.diskDenominator_ne_zero localCoefficients)).toAlgebra
    ∀ ℓ B, Function.Injective (fiber.read ℓ B)

namespace IntegralSignedBallComparisonData

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k}
  (D : IntegralSignedBallComparisonData G)

/-- The uniform even nonzero integer denominator `b₀` computed from `D.localCoefficients`. -/
abbrev denominator : ℤ :=
  (SelectedTail.diskDenominator D.localCoefficients : ℤ)

/-- The uniform denominator `D.denominator` is even. -/
theorem denominator_even : Even D.denominator :=
  SelectedTail.diskDenominator_even D.localCoefficients

/-- The uniform denominator `D.denominator` is nonzero. -/
theorem denominator_ne_zero : D.denominator ≠ 0 :=
  SelectedTail.diskDenominator_ne_zero D.localCoefficients

/-- The canonical coefficient ring homomorphism `ℤ[1/b₀] →+* k`. -/
def diskMap : Localization.Away D.denominator →+* k :=
  charZeroDiskMap D.denominator k D.denominator_ne_zero

/-- The generic faithful fiber proves equality of ordinary and signed ball operations in every
integral local Hom over `ℤ[1/b₀]` (Paper F l.1560–1567). -/
theorem ordinary_eq_signed (ℓ : FramedLink) (B : BallFilling (fun _ => Unit) ℓ) :
    D.ops.ordinary ℓ B = D.ops.signed ℓ B := by
  let _ : Algebra (Localization.Away D.denominator) k := D.diskMap.toAlgebra
  have : FaithfulSMul (Localization.Away D.denominator) k := localizationAway_faithfulSMul
  exact IntegralSignedBallOps.eq_of_generic_marking G.marking D.fiber D.faithful ℓ B

/-- Constructive discharge of `AdmitsSignedDiskComparison k` from
`IntegralSignedBallComparisonData G` (Paper X l.3859–3862). -/
theorem admitsSignedDiskComparison (D : IntegralSignedBallComparisonData G) :
    AdmitsSignedDiskComparison k := by
  let _ : Algebra (Localization.Away D.denominator) k := D.diskMap.toAlgebra
  exact admitsSignedDiskComparison_of_faithfulFiber G D.denominator_even D.denominator_ne_zero
    D.ops D.fiber D.faithful

/-- **Base-change specialization of `IntegralSignedBallComparisonData` along a field embedding
`f : k →+* k'`**: transports the integral equality `D.ordinary_eq_signed` to any target fiber
over `k'`, constructing `SignedBallMarking`, `DerivedGluingTheory k'`, and discharging
`AdmitsSignedDiskComparison k'`. -/
def specializeMarkingAlongHom {k' : Type} [Field k'] (f : k →+* k')
    {T' : Gl2DiskTheory k'} {U' : CoherentDiskAlgebra k' T'} {L' : LasagnaTheory k'}
    (E' : DiskBallEvaluator U') (label' : ∀ ℓ, L'.algebra.H ℓ ≃ₗ[k'] E'.signed.linkHomology ℓ)
    (grade' : ∀ ℓ h, (L'.algebra.grade ℓ h).map (label' ℓ).toLinearMap = E'.signed.linkGrade ℓ h)
    (special : letI := (f.comp D.diskMap).toAlgebra; D.ops.Fiber E' L' label') :
    SignedBallMarking U' L' :=
  letI := (f.comp D.diskMap).toAlgebra
  special.marking grade' D.ordinary_eq_signed

/-- Base-changed `DerivedGluingTheory k'` built from `D.specializeMarkingAlongHom`. -/
def specializeDerivedGluingAlongHom {k' : Type} [Field k'] (f : k →+* k')
    {T' : Gl2DiskTheory k'} {U' : CoherentDiskAlgebra k' T'} {L' : LasagnaTheory k'}
    (E' : DiskBallEvaluator U') (label' : ∀ ℓ, L'.algebra.H ℓ ≃ₗ[k'] E'.signed.linkHomology ℓ)
    (grade' : ∀ ℓ h, (L'.algebra.grade ℓ h).map (label' ℓ).toLinearMap = E'.signed.linkGrade ℓ h)
    (special : letI := (f.comp D.diskMap).toAlgebra; D.ops.Fiber E' L' label') :
    DerivedGluingTheory k' where
  gl2 := T'
  disks := U'
  lasagna := L'
  marking := D.specializeMarkingAlongHom f E' label' grade' special

/-- Base-change transfer of `AdmitsSignedDiskComparison` along any field embedding `f : k →+* k'`
from `IntegralSignedBallComparisonData G`. -/
theorem admitsSignedDiskComparison_baseChange {k' : Type} [Field k'] (f : k →+* k')
    {T' : Gl2DiskTheory k'} {U' : CoherentDiskAlgebra k' T'} {L' : LasagnaTheory k'}
    (E' : DiskBallEvaluator U') (label' : ∀ ℓ, L'.algebra.H ℓ ≃ₗ[k'] E'.signed.linkHomology ℓ)
    (grade' : ∀ ℓ h, (L'.algebra.grade ℓ h).map (label' ℓ).toLinearMap = E'.signed.linkGrade ℓ h)
    (special : letI := (f.comp D.diskMap).toAlgebra; D.ops.Fiber E' L' label') :
    AdmitsSignedDiskComparison k' :=
  letI := (f.comp D.diskMap).toAlgebra
  ⟨D.specializeDerivedGluingAlongHom f E' label' grade' special, D.denominator,
    D.denominator_even, D.denominator_ne_zero, inferInstance, D.ops,
    D.ordinary_eq_signed, ⟨special⟩⟩

end IntegralSignedBallComparisonData

/-- **C3 calibrated arc-gluing discharge of `AdmitsSignedDiskComparison k`**: a
`CalibratedArcGluingPackage` equipped with `IntegralSignedBallComparisonData` on its assembled
`DerivedGluingTheory k` constructively discharges `AdmitsSignedDiskComparison k` while retaining
its calibrated `MarkedMeridionalCut.GeometricBendMarking` for C9. -/
theorem CalibratedArcGluingPackage.admitsSignedDiskComparison
    {R k : Type} [CommRing R] [Field k] [CharZero k] [Algebra k R] [Invertible (2 : R)]
    {P : Pigments R} {hT : Transcendental k P.teeVal}
    (pkg : CalibratedArcGluingPackage P hT)
    (D : IntegralSignedBallComparisonData pkg.toDerivedGluingTheory) :
    AdmitsSignedDiskComparison k :=
  D.admitsSignedDiskComparison

/-- **Base-change transfer of `AdmitsSignedDiskComparison` along a field embedding `f : k →+* k'`**:
if `AdmitsSignedDiskComparison k` holds and the integral local Hom witness admits a geometric
fiber over `k'` along `f ∘ algebraMap`, then `AdmitsSignedDiskComparison k'` holds (building the
target `SignedBallMarking` automatically via `Fiber.marking`, without assuming `ball_eq` over
`k'`). -/
theorem admitsSignedDiskComparison_baseChange_of_fiber {k k' : Type} [Field k] [Field k']
    (f : k →+* k') (hk : AdmitsSignedDiskComparison k)
    (lift : ∀ (b : ℤ), Even b → b ≠ 0 → ∀ [Algebra (Localization.Away b) k]
      (I : IntegralSignedBallOps (Localization.Away b)),
      (∀ ℓ B, I.ordinary ℓ B = I.signed ℓ B) →
      ∃ (T' : Gl2DiskTheory k') (U' : CoherentDiskAlgebra k' T') (L' : LasagnaTheory k')
        (E' : DiskBallEvaluator U')
        (label' : ∀ ℓ, L'.algebra.H ℓ ≃ₗ[k'] E'.signed.linkHomology ℓ),
        (∀ ℓ h, (L'.algebra.grade ℓ h).map (label' ℓ).toLinearMap = E'.signed.linkGrade ℓ h) ∧
        letI := (f.comp (algebraMap (Localization.Away b) k)).toAlgebra
        Nonempty (I.Fiber E' L' label')) :
    AdmitsSignedDiskComparison k' := by
  obtain ⟨_, b, heven, hb, alg, I, heq, _⟩ := hk
  let _ : Algebra (Localization.Away b) k := alg
  obtain ⟨T', U', L', E', label', grade', ⟨special⟩⟩ := lift b heven hb I heq
  let _ : Algebra (Localization.Away b) k' :=
    (f.comp (algebraMap (Localization.Away b) k)).toAlgebra
  refine ⟨⟨T', U', L', special.marking grade' heq⟩, b, heven, hb, inferInstance, I, heq,
    ⟨special⟩⟩

/-- **Characteristic-zero Laurent reduction for `AdmitsSignedDiskComparison k`**: over any
characteristic-zero field `k`, a `CalibratedArcGluingPackage` at `Pigments.laurent i hi` paired
with `IntegralSignedBallComparisonData` discharges `AdmitsSignedDiskComparison k`. -/
theorem admitsSignedDiskComparison_of_laurent (k : Type) [Field k] [CharZero k]
    (h : ∀ (i : AlgebraicClosure k) (hi : i ^ 2 = -1),
      letI := algebraicClosureInvertibleTwo k
      letI := laurentInvertibleTwo k
      ∃ pkg : CalibratedArcGluingPackage (k := k) (Pigments.laurent i hi)
        (Pigments.laurent_transcendental i hi (algebraMap k (AlgebraicClosure k)).injective),
        Nonempty (IntegralSignedBallComparisonData pkg.toDerivedGluingTheory)) :
    AdmitsSignedDiskComparison k := by
  let _ := algebraicClosureInvertibleTwo k
  let _ := laurentInvertibleTwo k
  obtain ⟨i, hi, _⟩ := exists_laurentPigments k
  obtain ⟨pkg, ⟨D⟩⟩ := h i hi
  exact pkg.admitsSignedDiskComparison D

end SignedDiskComparisonDischarge

/-! ### Part 2: Uniform characteristic-`p` and mod-41 signed ball specialization -/

section UniformCharPSpecialization

/-- For any recipient field `F` of characteristic `41`, the canonical prime-field embedding
`ZMod 41 →+* F` composed with `SelectedTail.diskReduction41` equals `signedDiskReductionMap` at
characteristic `41` (Paper F l.1573–1575; M l.580–583, 1648–1650). -/
theorem diskReduction41_comp_recipient (localCoefficients : List ℚ)
    (h41 : ∀ c ∈ localCoefficients, ¬ 41 ∣ c.den)
    (F : Type) [Field F] [CharP F 41] :
    (ZMod.castHom (dvd_refl 41) F).comp (SelectedTail.diskReduction41 localCoefficients h41) =
      signedDiskReductionMap (SelectedTail.diskDenominator localCoefficients : ℤ) 41 F
        ((SelectedTail.diskDenominator_good41_iff localCoefficients).mpr h41) := by
  let _ : Fact (Nat.Prime 41) := ⟨by decide⟩
  exact signedDiskReductionMap_comp
    ((SelectedTail.diskDenominator_good41_iff localCoefficients).mpr h41)
    (ZMod.castHom (dvd_refl 41) F)

/-- Specialization of a characteristic-zero `IntegralSignedBallComparisonData` to any good
residue characteristic `p` (`¬ (p : ℤ) ∣ D.denominator`), constructing a `SignedBallMarking` on
the special fiber via `IntegralSignedBallOps.specializeMarkingAtPrime` (Paper F §2.5). -/
def IntegralSignedBallComparisonData.specializeMarkingAtGoodPrime
    {K F : Type} [Field K] [CharZero K] [Field F] {G : DerivedGluingTheory K}
    (D : IntegralSignedBallComparisonData G) {p : ℕ} [CharP F p]
    (good : ¬ (p : ℤ) ∣ D.denominator)
    {T_F : Gl2DiskTheory F} {U_F : CoherentDiskAlgebra F T_F} {L_F : LasagnaTheory F}
    (E_F : DiskBallEvaluator U_F)
    (label_F : ∀ ℓ, L_F.algebra.H ℓ ≃ₗ[F] E_F.signed.linkHomology ℓ)
    (grade_F : ∀ ℓ h, (L_F.algebra.grade ℓ h).map (label_F ℓ).toLinearMap =
      E_F.signed.linkGrade ℓ h)
    (special : letI := (signedDiskReductionMap D.denominator p F good).toAlgebra
      D.ops.Fiber E_F L_F label_F) :
    SignedBallMarking U_F L_F :=
  letI : Algebra (Localization.Away D.denominator) K := D.diskMap.toAlgebra
  haveI : FaithfulSMul (Localization.Away D.denominator) K := localizationAway_faithfulSMul
  IntegralSignedBallOps.specializeMarkingAtPrime good G.marking D.fiber D.faithful
    E_F label_F grade_F special

/-- Assemble the specialized `DerivedGluingTheory F` at any good residue characteristic `p`. -/
def IntegralSignedBallComparisonData.specializeDerivedGluingAtGoodPrime
    {K F : Type} [Field K] [CharZero K] [Field F] {G : DerivedGluingTheory K}
    (D : IntegralSignedBallComparisonData G) {p : ℕ} [CharP F p]
    (good : ¬ (p : ℤ) ∣ D.denominator)
    {T_F : Gl2DiskTheory F} {U_F : CoherentDiskAlgebra F T_F} {L_F : LasagnaTheory F}
    (E_F : DiskBallEvaluator U_F)
    (label_F : ∀ ℓ, L_F.algebra.H ℓ ≃ₗ[F] E_F.signed.linkHomology ℓ)
    (grade_F : ∀ ℓ h, (L_F.algebra.grade ℓ h).map (label_F ℓ).toLinearMap =
      E_F.signed.linkGrade ℓ h)
    (special : letI := (signedDiskReductionMap D.denominator p F good).toAlgebra
      D.ops.Fiber E_F L_F label_F) :
    DerivedGluingTheory F where
  gl2 := T_F
  disks := U_F
  lasagna := L_F
  marking := D.specializeMarkingAtGoodPrime good E_F label_F grade_F special

/-- **Uniform mod-41 signed ball specialization (`specializeMarkingAt41`)**: transports a single
generic characteristic-zero `IntegralSignedBallComparisonData` (in particular from a
`CalibratedArcGluingPackage`) to any recipient field `F` of characteristic `41`, using the
finite denominator test `∀ c ∈ D.localCoefficients, ¬ 41 ∣ c.den` and `SelectedTail.diskReduction41`
(Paper F §2.5, l.1547–1575; M l.567–583, 1637–1650). -/
def specializeMarkingAt41
    {K F : Type} [Field K] [CharZero K] [Field F] [CharP F 41]
    {G : DerivedGluingTheory K} (D : IntegralSignedBallComparisonData G)
    (h41 : ∀ c ∈ D.localCoefficients, ¬ 41 ∣ c.den)
    {T_F : Gl2DiskTheory F} {U_F : CoherentDiskAlgebra F T_F} {L_F : LasagnaTheory F}
    (E_F : DiskBallEvaluator U_F)
    (label_F : ∀ ℓ, L_F.algebra.H ℓ ≃ₗ[F] E_F.signed.linkHomology ℓ)
    (grade_F : ∀ ℓ h, (L_F.algebra.grade ℓ h).map (label_F ℓ).toLinearMap =
      E_F.signed.linkGrade ℓ h)
    (special : letI := ((ZMod.castHom (dvd_refl 41) F).comp
        (SelectedTail.diskReduction41 D.localCoefficients h41)).toAlgebra
      D.ops.Fiber E_F L_F label_F) :
    SignedBallMarking U_F L_F :=
  let good : ¬ (41 : ℤ) ∣ D.denominator :=
    (SelectedTail.diskDenominator_good41_iff D.localCoefficients).mpr h41
  let special' : letI := (signedDiskReductionMap D.denominator 41 F good).toAlgebra
      D.ops.Fiber E_F L_F label_F :=
    IntegralSignedBallOps.Fiber.castAlgebra
      (alg₁ := ((ZMod.castHom (dvd_refl 41) F).comp
        (SelectedTail.diskReduction41 D.localCoefficients h41)).toAlgebra)
      (alg₂ := (signedDiskReductionMap D.denominator 41 F good).toAlgebra)
      (diskReduction41_comp_recipient D.localCoefficients h41 F) special
  D.specializeMarkingAtGoodPrime good E_F label_F grade_F special'

/-- The specialized mod-41 signed ball marking preserves `SignedBallMarking.cylinder` on every
spherical cobordism (Paper F l.1272–1302, 1547–1575). -/
theorem specializeMarkingAt41_cylinder
    {K F : Type} [Field K] [CharZero K] [Field F] [CharP F 41]
    {G : DerivedGluingTheory K} (D : IntegralSignedBallComparisonData G)
    (h41 : ∀ c ∈ D.localCoefficients, ¬ 41 ∣ c.den)
    {T_F : Gl2DiskTheory F} {U_F : CoherentDiskAlgebra F T_F} {L_F : LasagnaTheory F}
    (E_F : DiskBallEvaluator U_F)
    (label_F : ∀ ℓ, L_F.algebra.H ℓ ≃ₗ[F] E_F.signed.linkHomology ℓ)
    (grade_F : ∀ ℓ h, (L_F.algebra.grade ℓ h).map (label_F ℓ).toLinearMap =
      E_F.signed.linkGrade ℓ h)
    (special : letI := ((ZMod.castHom (dvd_refl 41) F).comp
        (SelectedTail.diskReduction41 D.localCoefficients h41)).toAlgebra
      D.ops.Fiber E_F L_F label_F)
    {a b : FramedLink} (c : SphericalCobordism a b)
    (v : ∀ i, L_F.algebra.H (c.filling.link i)) :
    label_F b (L_F.algebra.ev { c.filling with label := v }) =
      E_F.signed.cobordismMap c (c.input ▸ label_F _ (v ⟨0, by have := c.one; omega⟩)) :=
  (specializeMarkingAt41 D h41 E_F label_F grade_F special).cylinder c v

/-- The specialized mod-41 signed ball marking preserves `SignedBallMarking.reindex_ball` and
its exact Koszul signs on homogeneous inputs (Paper F l.1283–1302, 1547–1575). -/
theorem specializeMarkingAt41_reindex_ball
    {K F : Type} [Field K] [CharZero K] [Field F] [CharP F 41]
    {G : DerivedGluingTheory K} (D : IntegralSignedBallComparisonData G)
    (h41 : ∀ c ∈ D.localCoefficients, ¬ 41 ∣ c.den)
    {T_F : Gl2DiskTheory F} {U_F : CoherentDiskAlgebra F T_F} {L_F : LasagnaTheory F}
    (E_F : DiskBallEvaluator U_F)
    (label_F : ∀ ℓ, L_F.algebra.H ℓ ≃ₗ[F] E_F.signed.linkHomology ℓ)
    (grade_F : ∀ ℓ h, (L_F.algebra.grade ℓ h).map (label_F ℓ).toLinearMap =
      E_F.signed.linkGrade ℓ h)
    (special : letI := ((ZMod.castHom (dvd_refl 41) F).comp
        (SelectedTail.diskReduction41 D.localCoefficients h41)).toAlgebra
      D.ops.Fiber E_F L_F label_F)
    {ℓ : FramedLink} (B : BallFilling L_F.algebra.H ℓ) (e : Equiv.Perm (Fin B.n))
    (h q : Fin B.n → ℤ)
    (homogeneous : ∀ i, label_F _ (B.label i) ∈ (E_F.signed.linkComplex (B.link i)).Hdeg
      (h i) (q i)) :
    L_F.algebra.ev (B.reindex e) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : F) • L_F.algebra.ev B :=
  (specializeMarkingAt41 D h41 E_F label_F grade_F special).reindex_ball B e h q homogeneous

/-- Outside the finite seed exclusion set `SelectedTail.seedExcludedPrimes seedNumerator`, any
additive specialization into a field of prime characteristic `ℓ` annihilates the marked seed
class (Paper F l.4259–4267; M l.1054–1057). -/
theorem seed_specializes_zero_of_not_mem_excluded {ℓ : ℕ} (hℓ : ℓ.Prime) {F C V : Type*}
    [Field F] [CharP F ℓ] [AddCommGroup C] [AddCommGroup V] [Module F V]
    (specialize : C →+ V) {seed : C} {seedNumerator : ℤ}
    (hn : seedNumerator ≠ 0) (annihilates : seedNumerator • seed = 0)
    (hgood : ℓ ∉ SelectedTail.seedExcludedPrimes seedNumerator) :
    specialize seed = 0 :=
  SelectedTail.seed_specializes_zero (k := F) specialize annihilates
    ((SelectedTail.seed_allowed_iff hℓ hn).mp hgood)

/-- At characteristic `41`, excluding `41` from `SelectedTail.seedExcludedPrimes seedNumerator`
forces every additive specialization into a characteristic-41 vector space to annihilate the
marked seed class (Paper F l.4259–4267). -/
theorem seed_specializes_zero_at41 {F C V : Type*} [Field F] [CharP F 41]
    [AddCommGroup C] [AddCommGroup V] [Module F V]
    (specialize : C →+ V) {seed : C} {seedNumerator : ℤ}
    (hn : seedNumerator ≠ 0) (annihilates : seedNumerator • seed = 0)
    (hgood : 41 ∉ SelectedTail.seedExcludedPrimes seedNumerator) :
    specialize seed = 0 :=
  seed_specializes_zero_of_not_mem_excluded (F := F) (by decide) specialize hn annihilates hgood

/-- At characteristic `41`, every signed multiple of `41 ^ (cutoff41 d + 1)` (for `1 < d`) fixes
a word annihilated by `(T - 1) ^ d` (M l.1664–1678; X l.1415–1417). -/
theorem twist_fixes_word_of_cutoff41 {R V : Type*} [Ring R] [CharP R 41]
    [AddCommGroup V] [Module R V] (T : Rˣ) (word : V) {d : ℕ} (hd : 1 < d)
    (h : ((T : R) - 1) ^ d • word = 0)
    {z : ℤ} (hz : ((41 ^ (SelectedTail.cutoff41 d + 1) : ℕ) : ℤ) ∣ z) :
    (T ^ z) • word = word := by
  have hpos : 0 < Nat.clog 41 d := Nat.clog_pos (by decide) hd
  have hcut : SelectedTail.cutoff41 d + 1 = Nat.clog 41 d := Nat.sub_add_cancel hpos
  rw [hcut] at hz
  exact SelectedTail.twist_fixes_word T word h hz

/-- **Uniform mod-41 specialization package for a calibrated C3 gluing theory**
(Paper F §2.5, l.1547–1575, 4259–4267; M l.567–583, 1637–1678).

Packages a generic characteristic-zero `CalibratedArcGluingPackage`, its faithful
`IntegralSignedBallComparisonData`, the finite mod-41 denominator check, and a special fiber
over any `CharP F 41` recipient field `F`, exporting the specialized `DerivedGluingTheory F`,
`cylinder`, `reindex_ball`, `diskReduction41` factorization, seed annihilation, and Frobenius
twist fixation. -/
structure Mod41SignedBallPackage {R K F : Type} [CommRing R] [Field K] [CharZero K]
    [Algebra K R] [Invertible (2 : R)] [Field F] [CharP F 41]
    {P : Pigments R} {hT : Transcendental K P.teeVal}
    (pkg : CalibratedArcGluingPackage P hT) where
  /-- Faithful characteristic-zero integral signed-ball comparison data on `pkg`. -/
  comparison : IntegralSignedBallComparisonData pkg.toDerivedGluingTheory
  /-- Finite test ensuring `41` does not divide any listed local denominator. -/
  good41 : ∀ c ∈ comparison.localCoefficients, ¬ 41 ∣ c.den
  /-- Target disk theory over the characteristic-41 recipient field `F`. -/
  diskTheory : Gl2DiskTheory F
  /-- Target coherent disk algebra over `F`. -/
  disks : CoherentDiskAlgebra F diskTheory
  /-- Target ordinary lasagna theory over `F`. -/
  lasagna : LasagnaTheory F
  /-- Target signed disk ball evaluator over `F`. -/
  evaluator : DiskBallEvaluator disks
  /-- Label identification on the characteristic-41 fiber. -/
  label : ∀ ℓ, lasagna.algebra.H ℓ ≃ₗ[F] evaluator.signed.linkHomology ℓ
  /-- Homological grading preservation on the characteristic-41 fiber. -/
  grade : ∀ ℓ h, (lasagna.algebra.grade ℓ h).map (label ℓ).toLinearMap =
    evaluator.signed.linkGrade ℓ h
  /-- Geometric reading of the integral local Homs in the characteristic-41 fiber through
  `SelectedTail.diskReduction41`. -/
  specialFiber :
    letI := ((ZMod.castHom (dvd_refl 41) F).comp
      (SelectedTail.diskReduction41 comparison.localCoefficients good41)).toAlgebra
    comparison.ops.Fiber evaluator lasagna label

namespace Mod41SignedBallPackage

variable {R K F : Type} [CommRing R] [Field K] [CharZero K]
  [Algebra K R] [Invertible (2 : R)] [Field F] [CharP F 41]
  {P : Pigments R} {hT : Transcendental K P.teeVal}
  {pkg : CalibratedArcGluingPackage P hT} (S : Mod41SignedBallPackage (F := F) pkg)

/-- The specialized signed ball marking over the characteristic-41 recipient field `F`. -/
def marking : SignedBallMarking S.disks S.lasagna :=
  specializeMarkingAt41 S.comparison S.good41 S.evaluator S.label S.grade S.specialFiber

/-- The specialized `DerivedGluingTheory F` over the characteristic-41 recipient field `F`. -/
def toDerivedGluingTheory : DerivedGluingTheory F where
  gl2 := S.diskTheory
  disks := S.disks
  lasagna := S.lasagna
  marking := S.marking

/-- The underlying generic characteristic-zero theory satisfies `AdmitsSignedDiskComparison K`. -/
theorem generic_admitsSignedDiskComparison (S : Mod41SignedBallPackage (F := F) pkg) :
    AdmitsSignedDiskComparison K :=
  pkg.admitsSignedDiskComparison S.comparison

/-- The mod-41 coefficient map to `F` factors through `SelectedTail.diskReduction41`. -/
theorem reductionMap_eq :
    (ZMod.castHom (dvd_refl 41) F).comp
        (SelectedTail.diskReduction41 S.comparison.localCoefficients S.good41) =
      signedDiskReductionMap S.comparison.denominator 41 F
        ((SelectedTail.diskDenominator_good41_iff S.comparison.localCoefficients).mpr S.good41) :=
  diskReduction41_comp_recipient S.comparison.localCoefficients S.good41 F

/-- `SignedBallMarking.cylinder` on the mod-41 specialized theory. -/
theorem cylinder {a b : FramedLink} (c : SphericalCobordism a b)
    (v : ∀ i, S.lasagna.algebra.H (c.filling.link i)) :
    S.label b (S.lasagna.algebra.ev { c.filling with label := v }) =
      S.evaluator.signed.cobordismMap c
        (c.input ▸ S.label _ (v ⟨0, by have := c.one; omega⟩)) :=
  S.marking.cylinder c v

/-- `SignedBallMarking.reindex_ball` on the mod-41 specialized theory. -/
theorem reindex_ball {ℓ : FramedLink} (B : BallFilling S.lasagna.algebra.H ℓ)
    (e : Equiv.Perm (Fin B.n)) (h q : Fin B.n → ℤ)
    (homogeneous : ∀ i, S.label _ (B.label i) ∈
      (S.evaluator.signed.linkComplex (B.link i)).Hdeg (h i) (q i)) :
    S.lasagna.algebra.ev (B.reindex e) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : F) • S.lasagna.algebra.ev B :=
  S.marking.reindex_ball B e h q homogeneous

/-- Unsigned permutation invariance on the mod-41 specialized theory when all input homological
degrees are even. -/
theorem reindex_ball_even {ℓ : FramedLink} (B : BallFilling S.lasagna.algebra.H ℓ)
    (e : Equiv.Perm (Fin B.n)) (h q : Fin B.n → ℤ) (heven : ∀ i, h i % 2 = 0)
    (homogeneous : ∀ i, S.label _ (B.label i) ∈
      (S.evaluator.signed.linkComplex (B.link i)).Hdeg (h i) (q i)) :
    S.lasagna.algebra.ev (B.reindex e) = S.lasagna.algebra.ev B := by
  have hre := S.reindex_ball B e h q homogeneous
  rw [Lasagna.SignedInputs.sign_eq_one_of_even heven] at hre
  simpa only [Units.val_one, Int.cast_one, one_smul] using hre

/-- Seed annihilation in the specialized mod-41 link homology `S.lasagna.algebra.H ℓ` (and hence
its signed image under `S.label ℓ`) when `41` is outside
`SelectedTail.seedExcludedPrimes seedNumerator` (Paper F l.4259–4267). -/
theorem seed_zero {C : Type*} [AddCommGroup C] (ℓ : FramedLink)
    (specialize : C →+ S.lasagna.algebra.H ℓ) {seed : C} {seedNumerator : ℤ}
    (hn : seedNumerator ≠ 0) (annihilates : seedNumerator • seed = 0)
    (hgood : 41 ∉ SelectedTail.seedExcludedPrimes seedNumerator) :
    specialize seed = 0 ∧ S.label ℓ (specialize seed) = 0 := by
  have h0 : specialize seed = 0 :=
    seed_specializes_zero_at41 (F := F) specialize hn annihilates hgood
  exact ⟨h0, by rw [h0, map_zero]⟩

/-- Frobenius-power twist fixation on the specialized mod-41 link homology `S.lasagna.algebra.H ℓ`
under any characteristic-41 ring action `A` (M l.1671–1678). -/
theorem twist_fixes {A : Type*} [Ring A] [CharP A 41] (ℓ : FramedLink)
    [Module A (S.lasagna.algebra.H ℓ)]
    (T : Aˣ) (word : S.lasagna.algebra.H ℓ) {d : ℕ} (h : ((T : A) - 1) ^ d • word = 0)
    {z : ℤ} (hz : ((41 ^ Nat.clog 41 d : ℕ) : ℤ) ∣ z) :
    (T ^ z) • word = word :=
  SelectedTail.twist_fixes_word T word h hz

end Mod41SignedBallPackage

end UniformCharPSpecialization

/-! ### Part 3: Omitted-disk shell restoration & band-slide recut Künneth bridge -/

section OmittedDiskRecutBridge

open Movie.SphericalCobordism

variable {k : Type} [Field k] {DT : Gl2DiskTheory k} {A : CoherentDiskAlgebra k DT}
  {L : LasagnaTheory k} (M : SignedBallMarking A L)

/-- **Explicit chain-level primitive for omitted-disk shell restorations**: refines
`SignedBallMarking.disk_restorations_boundary` by producing the explicit foam homotopy
`H ∈ homComplex K N` of bidegree `(-1, q)` and the exact primitive built from `recutChain` and
`homCompL` inside `familyCoefficients` (Paper F l.2712–2717, 2744–2755, 2770–2772). -/
theorem SignedBallMarking.disk_restorations_explicit_primitive
    {Q W : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [T2Space Q]
    [TopologicalSpace W] [CompactSpace W] [T2Space W] {T : ThomModel}
    (π : C(W, Q)) (d : Bool → PageDisk (Q := Q)) (e : C(markedShell, W))
    {t : SimplexCategoryᵒᵖ} (s : (patchFamilies T (commonLeg π d)).obj t)
    (p : SimplexCategory.toTop₀.obj t.unop) {i o : FramedLink}
    (c : Bool → SphericalCobordism i o)
    (read : ∀ b, (c b).ReadsChart π e (d b) ((fillOther π d T b).hom.app t s) p)
    (m : M.evaluator.signed.spherical.Presentation i o
      (M.evaluator.signed.spherical.quantumDegree (c false)))
    (hm : M.evaluator.signed.spherical.represents m (c true))
    {C : DGCat k} (P : Bimodule C C) {a b : C.Obj} (f : Segment (C.Hom b a))
    (g : Segment (P.obj a b)) (n : ℤ) (x : (M.evaluator.signed.linkComplex i).cocycles) :
    let D := M.evaluator.signed
    let G := D.spherical
    let q := G.quantumDegree (c false)
    let V := Diagram.vacuum (P := D.pigments) (k := k)
    let K := (G.diagram i).diagram.complex
    let N := (G.diagram o).diagram.complex
    let B := (Trace.complex P).tensor (D.linkComplex o)
    let E := familyCoefficients T W t B
    let film := (G.film m).rawMap D.signedMovies.eventMap ≫ (G.targetNormalization o q).hom
    let y : (D.linkComplex o).V := (M.cylinderAction (c false)).f x.val
    let z : (D.linkComplex o).V := (FoamCat.Reduced.fillingAction V q film).f x.val
    ∃ H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) q,
      E.d ((placeOrder π d s B false).f (recutChain P f g n ⊗ₜ[k] y +
          (closeSegments P f g false n).val ⊗ₜ[k] FoamCat.Reduced.homCompL V K N H x.val)) =
        (placeOrder π d s B false).f ((closeSegments P f g true n).val ⊗ₜ[k] y) -
        (placeOrder π d s B true).f ((closeSegments P f g false n).val ⊗ₜ[k] z) := by
  let B := (Trace.complex P).tensor (M.evaluator.signed.linkComplex o)
  have iso := isotopic_of_disk_restorations π d e s p c read
  obtain ⟨H, hH, hbd⟩ := M.recut_filling_boundary (c false) iso m hm P f g n
    (placeOrder π d s B false) x
  refine ⟨H, hH, hbd.trans ?_⟩
  rw [← placeOrder_eq π d s B]

/-- **Cohomology-level compatibility of omitted-disk restorations**: in the cohomology of
`familyCoefficients`, the two independently restored punctured-chart placements of the cyclic
sweep recut and appended disk cylinder represent the exact same cohomology class
(Paper F l.2712–2717, 2744–2755, 2770–2772). -/
theorem SignedBallMarking.disk_restorations_cls_eq
    {Q W : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [T2Space Q]
    [TopologicalSpace W] [CompactSpace W] [T2Space W] {T : ThomModel}
    (π : C(W, Q)) (d : Bool → PageDisk (Q := Q)) (e : C(markedShell, W))
    {t : SimplexCategoryᵒᵖ} (s : (patchFamilies T (commonLeg π d)).obj t)
    (p : SimplexCategory.toTop₀.obj t.unop) {i o : FramedLink}
    (c : Bool → SphericalCobordism i o)
    (read : ∀ b, (c b).ReadsChart π e (d b) ((fillOther π d T b).hom.app t s) p)
    (m : M.evaluator.signed.spherical.Presentation i o
      (M.evaluator.signed.spherical.quantumDegree (c false)))
    (hm : M.evaluator.signed.spherical.represents m (c true))
    {C : DGCat k} (P : Bimodule C C) {a b : C.Obj} (f : Segment (C.Hom b a))
    (g : Segment (P.obj a b)) (n : ℤ) (x : (M.evaluator.signed.linkComplex i).cocycles) :
    let D := M.evaluator.signed
    let G := D.spherical
    let q := G.quantumDegree (c false)
    let V := Diagram.vacuum (P := D.pigments) (k := k)
    let B := (Trace.complex P).tensor (D.linkComplex o)
    let film := (G.film m).rawMap D.signedMovies.eventMap ≫ (G.targetNormalization o q).hom
    let y : (D.linkComplex o).V := (M.cylinderAction (c false)).f x.val
    let z : (D.linkComplex o).V := (FoamCat.Reduced.fillingAction V q film).f x.val
    let hy : (D.linkComplex o).d y = 0 := (M.cylinderAction (c false)).map_closed x.property
    let hz : (D.linkComplex o).d z = 0 :=
      (FoamCat.Reduced.fillingAction V q film).map_closed x.property
    (placeOrder π d s B false).mapH (GComplex.kunnethMap (Trace.complex P) (D.linkComplex o)
        ((Trace.complex P).cls (closeSegments P f g true n).val
            (closeSegments P f g true n).property ⊗ₜ[k]
          (D.linkComplex o).cls y hy)) =
      (placeOrder π d s B true).mapH (GComplex.kunnethMap (Trace.complex P) (D.linkComplex o)
        ((Trace.complex P).cls (closeSegments P f g false n).val
            (closeSegments P f g false n).property ⊗ₜ[k]
          (D.linkComplex o).cls z hz)) := by
  let D := M.evaluator.signed
  let G := D.spherical
  let q := G.quantumDegree (c false)
  let V := Diagram.vacuum (P := D.pigments) (k := k)
  let B := (Trace.complex P).tensor (D.linkComplex o)
  let E := familyCoefficients T W t B
  let film := (G.film m).rawMap D.signedMovies.eventMap ≫ (G.targetNormalization o q).hom
  let y : (D.linkComplex o).V := (M.cylinderAction (c false)).f x.val
  let z : (D.linkComplex o).V := (FoamCat.Reduced.fillingAction V q film).f x.val
  have hy : (D.linkComplex o).d y = 0 := (M.cylinderAction (c false)).map_closed x.property
  have hz : (D.linkComplex o).d z = 0 :=
    (FoamCat.Reduced.fillingAction V q film).map_closed x.property
  obtain ⟨u, hu⟩ := M.disk_restorations_boundary π d e s p c read m hm P f g n x
  dsimp only
  rw [GComplex.kunnethMap_cls, GComplex.kunnethMap_cls,
    GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact E.cls_eq_of_sub_eq_d _ _ u hu

/-- **Lasagna cylinder recovery for omitted-disk restorations**: when a cocycle `x` represents
the marked input of `c false`, any presentation `m` of the independently restored cylinder
`c true` computes the exact same cohomology class as `M.cylinderAction (c false)` and recovers
the marked ordinary lasagna evaluation `M.label o (L.algebra.ev { (c false).filling with ... })`
(Paper F l.578–605, 2712–2717, 2770–2772). -/
theorem SignedBallMarking.disk_restorations_lasagna_eq
    {Q W : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [T2Space Q]
    [TopologicalSpace W] [CompactSpace W] [T2Space W] {T : ThomModel}
    (π : C(W, Q)) (d : Bool → PageDisk (Q := Q)) (e : C(markedShell, W))
    {t : SimplexCategoryᵒᵖ} (s : (patchFamilies T (commonLeg π d)).obj t)
    (p : SimplexCategory.toTop₀.obj t.unop) {i o : FramedLink}
    (c : Bool → SphericalCobordism i o)
    (read : ∀ b, (c b).ReadsChart π e (d b) ((fillOther π d T b).hom.app t s) p)
    (m : M.evaluator.signed.spherical.Presentation i o
      (M.evaluator.signed.spherical.quantumDegree (c false)))
    (hm : M.evaluator.signed.spherical.represents m (c true))
    (v : ∀ j, L.algebra.H ((c false).filling.link j))
    (x : (M.evaluator.signed.linkComplex i).cocycles)
    (input : (M.evaluator.signed.linkComplex i).cls x.val x.property =
      (c false).input ▸ M.label _ (v ⟨0, by have := (c false).one; omega⟩)) :
    let D := M.evaluator.signed
    let G := D.spherical
    let q := G.quantumDegree (c false)
    let V := Diagram.vacuum (P := D.pigments) (k := k)
    let film := (G.film m).rawMap D.signedMovies.eventMap ≫ (G.targetNormalization o q).hom
    let y : (D.linkComplex o).V := (M.cylinderAction (c false)).f x.val
    let z : (D.linkComplex o).V := (FoamCat.Reduced.fillingAction V q film).f x.val
    (D.linkComplex o).cls y ((M.cylinderAction (c false)).map_closed x.property) =
      (D.linkComplex o).cls z ((FoamCat.Reduced.fillingAction V q film).map_closed x.property) ∧
    (D.linkComplex o).cls z ((FoamCat.Reduced.fillingAction V q film).map_closed x.property) =
      M.label o (L.algebra.ev { (c false).filling with label := v }) := by
  let D := M.evaluator.signed
  let G := D.spherical
  let q := G.quantumDegree (c false)
  let V := Diagram.vacuum (P := D.pigments) (k := k)
  let K := (G.diagram i).diagram.complex
  let N := (G.diagram o).diagram.complex
  let film := (G.film m).rawMap D.signedMovies.eventMap ≫ (G.targetNormalization o q).hom
  have iso := isotopic_of_disk_restorations π d e s p c read
  obtain ⟨H, _, hhtpy⟩ := M.cylinderAction_isotopic (c false) iso m hm
  have hdx : (D.linkComplex i).d x.val = 0 := x.property
  have hbd : (D.linkComplex o).d (FoamCat.Reduced.homCompL V K N H x.val) =
      (M.cylinderAction (c false)).f x.val -
        (FoamCat.Reduced.fillingAction V q film).f x.val := by
    have h1 := hhtpy x.val
    rw [hdx, map_zero, add_zero] at h1
    exact h1
  have hyz : (D.linkComplex o).cls ((M.cylinderAction (c false)).f x.val)
      ((M.cylinderAction (c false)).map_closed x.property) =
      (D.linkComplex o).cls ((FoamCat.Reduced.fillingAction V q film).f x.val)
        ((FoamCat.Reduced.fillingAction V q film).map_closed x.property) :=
    (D.linkComplex o).cls_eq_of_sub_eq_d _ _ _ hbd
  have hyEv := M.cylinderAction_agrees (c false) v x.val x.property input
  exact ⟨hyz, hyz.symm.trans hyEv⟩

/-- **Chain-level primitive and Künneth cohomology compatibility under a joint dg functor
placement `J.placeTensorHom`**: combines `SignedBallMarking.recut_filling_boundary` and
`SphericalCobordism.isotopic_of_disk_restorations` with `DGFunctor.placeTensorHom`
(`BandSlideTuple`), producing both an explicit bounding chain in `E.Hom (J.obj p) (J.obj q)` and
exact equality of the jointly placed Künneth Hom classes (Paper F l.2712–2755, 3163–3169). -/
theorem SignedBallMarking.placeTensorHom_disk_restorations
    {Q W : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [T2Space Q]
    [TopologicalSpace W] [CompactSpace W] [T2Space W] {T : ThomModel}
    (π : C(W, Q)) (d : Bool → PageDisk (Q := Q)) (e : C(markedShell, W))
    {t : SimplexCategoryᵒᵖ} (s : (patchFamilies T (commonLeg π d)).obj t)
    (pt : SimplexCategory.toTop₀.obj t.unop) {i o : FramedLink}
    (c : Bool → SphericalCobordism i o)
    (read : ∀ b, (c b).ReadsChart π e (d b) ((fillOther π d T b).hom.app t s) pt)
    (m : M.evaluator.signed.spherical.Presentation i o
      (M.evaluator.signed.spherical.quantumDegree (c false)))
    (hm : M.evaluator.signed.spherical.represents m (c true))
    {Ccut : DGCat k} (P : Bimodule Ccut Ccut) {a b : Ccut.Obj}
    (f : Segment (Ccut.Hom b a)) (g : Segment (P.obj a b)) (n : ℤ)
    (x : (M.evaluator.signed.linkComplex i).cocycles)
    {C D E : DGCat k} (J : DGFunctor (C.tensor D) E) (p q : C.Obj × D.Obj)
    (placeSweep : GComplex.Hom (Trace.complex P) (C.Hom p.1 q.1))
    (placeCyl : GComplex.Hom (M.evaluator.signed.linkComplex o) (D.Hom p.2 q.2)) :
    let DS := M.evaluator.signed
    let GS := DS.spherical
    let qd := GS.quantumDegree (c false)
    let V := Diagram.vacuum (P := DS.pigments) (k := k)
    let K := (GS.diagram i).diagram.complex
    let N := (GS.diagram o).diagram.complex
    let film := (GS.film m).rawMap DS.signedMovies.eventMap ≫ (GS.targetNormalization o qd).hom
    let y : (DS.linkComplex o).V := (M.cylinderAction (c false)).f x.val
    let z : (DS.linkComplex o).V := (FoamCat.Reduced.fillingAction V qd film).f x.val
    let hy : (DS.linkComplex o).d y = 0 := (M.cylinderAction (c false)).map_closed x.property
    let hz : (DS.linkComplex o).d z = 0 :=
      (FoamCat.Reduced.fillingAction V qd film).map_closed x.property
    let place := (J.map p q).comp (placeSweep.tensorMap placeCyl)
    (∃ H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) qd,
      (E.Hom (J.obj p) (J.obj q)).d
        (place.f (recutChain P f g n ⊗ₜ[k] y +
          (closeSegments P f g false n).val ⊗ₜ[k] FoamCat.Reduced.homCompL V K N H x.val)) =
        place.f ((closeSegments P f g true n).val ⊗ₜ[k] y) -
        place.f ((closeSegments P f g false n).val ⊗ₜ[k] z)) ∧
    J.placeTensorHom p q
        ((SignedSweepReading.reading P f g placeSweep true).coeff n ⊗ₜ[k]
          placeCyl.mapH ((DS.linkComplex o).cls y hy)) =
      J.placeTensorHom p q
        ((SignedSweepReading.reading P f g placeSweep false).coeff n ⊗ₜ[k]
          placeCyl.mapH ((DS.linkComplex o).cls z hz)) := by
  let DS := M.evaluator.signed
  let GS := DS.spherical
  let qd := GS.quantumDegree (c false)
  let V := Diagram.vacuum (P := DS.pigments) (k := k)
  let film := (GS.film m).rawMap DS.signedMovies.eventMap ≫ (GS.targetNormalization o qd).hom
  let y : (DS.linkComplex o).V := (M.cylinderAction (c false)).f x.val
  let z : (DS.linkComplex o).V := (FoamCat.Reduced.fillingAction V qd film).f x.val
  have hy : (DS.linkComplex o).d y = 0 := (M.cylinderAction (c false)).map_closed x.property
  have hz : (DS.linkComplex o).d z = 0 :=
    (FoamCat.Reduced.fillingAction V qd film).map_closed x.property
  let place := (J.map p q).comp (placeSweep.tensorMap placeCyl)
  have iso := isotopic_of_disk_restorations π d e s pt c read
  obtain ⟨H, hH, hbd⟩ := M.recut_filling_boundary (c false) iso m hm P f g n place x
  refine ⟨⟨H, hH, hbd⟩, ?_⟩
  change (J.map p q).mapH (GComplex.kunnethMap (C.Hom p.1 q.1) (D.Hom p.2 q.2)
      (placeSweep.mapH ((Trace.complex P).cls (closeSegments P f g true n).val
          (closeSegments P f g true n).property) ⊗ₜ[k]
        placeCyl.mapH ((DS.linkComplex o).cls y hy))) =
    (J.map p q).mapH (GComplex.kunnethMap (C.Hom p.1 q.1) (D.Hom p.2 q.2)
      (placeSweep.mapH ((Trace.complex P).cls (closeSegments P f g false n).val
          (closeSegments P f g false n).property) ⊗ₜ[k]
        placeCyl.mapH ((DS.linkComplex o).cls z hz)))
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls,
    GComplex.kunnethMap_cls, GComplex.kunnethMap_cls]
  erw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  have hbd' : (E.Hom (J.obj p) (J.obj q)).d
      (place.f (recutChain P f g n ⊗ₜ[k] y +
        (closeSegments P f g false n).val ⊗ₜ[k]
          FoamCat.Reduced.homCompL V ((GS.diagram i).diagram.complex)
            ((GS.diagram o).diagram.complex) H x.val)) =
      (J.map p q).f (placeSweep.f (closeSegments P f g true n).val ⊗ₜ[k] placeCyl.f y) -
      (J.map p q).f (placeSweep.f (closeSegments P f g false n).val ⊗ₜ[k] placeCyl.f z) := by
    have h1 : (E.Hom (J.obj p) (J.obj q)).d
        (place.f (recutChain P f g n ⊗ₜ[k] y +
          (closeSegments P f g false n).val ⊗ₜ[k]
            FoamCat.Reduced.homCompL V ((GS.diagram i).diagram.complex)
              ((GS.diagram o).diagram.complex) H x.val)) =
        (J.map p q).f ((placeSweep.tensorMap placeCyl).f
          ((closeSegments P f g true n).val ⊗ₜ[k] y)) -
        (J.map p q).f ((placeSweep.tensorMap placeCyl).f
          ((closeSegments P f g false n).val ⊗ₜ[k] z)) := hbd
    rwa [GComplex.Hom.tensorMap_tmul, GComplex.Hom.tensorMap_tmul] at h1
  exact (E.Hom (J.obj p) (J.obj q)).cls_eq_of_sub_eq_d _ _ _ hbd'

/-- **Target and source endomorphism compatibility of omitted-disk restorations under
`J.placeTensorHom`**: left target composition by any `v : (C.Hom q.1 q.1).H` and right source
composition by any even-degree `u ∈ (C.Hom p.1 p.1).Hdeg h j` commute with the omitted-disk
shell restoration and cyclic sweep recut placement (Paper F l.2750–2755, 3163–3169). -/
theorem SignedBallMarking.placeTensorHom_endActions_disk_restorations
    {Q W : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [T2Space Q]
    [TopologicalSpace W] [CompactSpace W] [T2Space W] {T : ThomModel}
    (π : C(W, Q)) (d : Bool → PageDisk (Q := Q)) (e : C(markedShell, W))
    {t : SimplexCategoryᵒᵖ} (s : (patchFamilies T (commonLeg π d)).obj t)
    (pt : SimplexCategory.toTop₀.obj t.unop) {i o : FramedLink}
    (c : Bool → SphericalCobordism i o)
    (read : ∀ b, (c b).ReadsChart π e (d b) ((fillOther π d T b).hom.app t s) pt)
    (m : M.evaluator.signed.spherical.Presentation i o
      (M.evaluator.signed.spherical.quantumDegree (c false)))
    (hm : M.evaluator.signed.spherical.represents m (c true))
    {Ccut : DGCat k} (P : Bimodule Ccut Ccut) {a b : Ccut.Obj}
    (f : Segment (Ccut.Hom b a)) (g : Segment (P.obj a b)) (n : ℤ)
    (x : (M.evaluator.signed.linkComplex i).cocycles)
    {C D E : DGCat k} (J : DGFunctor (C.tensor D) E) (p q : C.Obj × D.Obj)
    (placeSweep : GComplex.Hom (Trace.complex P) (C.Hom p.1 q.1))
    (placeCyl : GComplex.Hom (M.evaluator.signed.linkComplex o) (D.Hom p.2 q.2))
    (v : (C.Hom q.1 q.1).H) {u : (C.Hom p.1 p.1).H} {huDeg j : ℤ}
    (hu : u ∈ (C.Hom p.1 p.1).Hdeg huDeg j) (heven : Even huDeg) :
    let DS := M.evaluator.signed
    let GS := DS.spherical
    let qd := GS.quantumDegree (c false)
    let V := Diagram.vacuum (P := DS.pigments) (k := k)
    let film := (GS.film m).rawMap DS.signedMovies.eventMap ≫ (GS.targetNormalization o qd).hom
    let y : (DS.linkComplex o).V := (M.cylinderAction (c false)).f x.val
    let z : (DS.linkComplex o).V := (FoamCat.Reduced.fillingAction V qd film).f x.val
    let hy : (DS.linkComplex o).d y = 0 := (M.cylinderAction (c false)).map_closed x.property
    let hz : (DS.linkComplex o).d z = 0 :=
      (FoamCat.Reduced.fillingAction V qd film).map_closed x.property
    let rT := (SignedSweepReading.reading P f g placeSweep true).coeff n
    let rF := (SignedSweepReading.reading P f g placeSweep false).coeff n
    let cY := placeCyl.mapH ((DS.linkComplex o).cls y hy)
    let cZ := placeCyl.mapH ((DS.linkComplex o).cls z hz)
    let U := (J.map p p).mapH ((inrIdHom C D _ _ p.2).mapH u)
    let V' := (J.map q q).mapH ((inrIdHom C D _ _ q.2).mapH v)
    J.placeTensorHom p q ((C.comp p.1 q.1 q.1).mapH₂ v rT ⊗ₜ[k] cY) =
      (E.comp (J.obj p) (J.obj q) (J.obj q)).mapH₂ V' (J.placeTensorHom p q (rF ⊗ₜ[k] cZ)) ∧
    J.placeTensorHom p q ((C.comp p.1 p.1 q.1).mapH₂ rT u ⊗ₜ[k] cY) =
      (E.comp (J.obj p) (J.obj p) (J.obj q)).mapH₂ (J.placeTensorHom p q (rF ⊗ₜ[k] cZ)) U := by
  have heq := (M.placeTensorHom_disk_restorations π d e s pt c read m hm P f g n x
    J p q placeSweep placeCyl).2
  refine ⟨?_, ?_⟩
  · rw [J.placeTensorHom_target p q v, heq]
  · rw [J.placeTensorHom_source p q hu heven, heq]

/-- **Characteristic-41 twist fixation from jointly placed nilpotence (`BandSlideTuple` +
`SelectedTail`)**: if `J : DGFunctor (C.tensor D) E` is full on cohomology at `(p, q)` and the
active end difference `v_L - u_R` is locally nilpotent on `(C.Hom p.1 q.1).H`, then any unit
`T : Rˣ` in characteristic `41` whose `(T - 1)`-action on `(E.Hom (J.obj p) (J.obj q)).H` agrees
with the placed end difference fixes every placed class under all signed multiples of the
associated Frobenius power `41 ^ Nat.clog 41 d` (Paper F l.2753–2756, 3163–3169; M l.1671–1678). -/
theorem placeTensorHom_twist_fixes_at41 {k R : Type} [Field k] [Ring R] [CharP R 41]
    {C D E : DGCat k} (J : DGFunctor (C.tensor D) E) (p q : C.Obj × D.Obj)
    [Module R (E.Hom (J.obj p) (J.obj q)).H]
    {u : (C.Hom p.1 p.1).H} {h j : ℤ}
    (hu : u ∈ (C.Hom p.1 p.1).Hdeg h j) (heven : Even h) (v : (C.Hom q.1 q.1).H)
    (covers : Function.Surjective (J.map p q).mapH)
    (nilp : ∀ y, ∃ d : ℕ, (((C.comp p.1 q.1 q.1).mapH₂ v -
      (C.comp p.1 p.1 q.1).mapH₂.flip u) ^ d) y = 0)
    (T : Rˣ)
    (hAct : ∀ x : (E.Hom (J.obj p) (J.obj q)).H,
      ((T : R) - 1) • x =
        ((E.comp (J.obj p) (J.obj q) (J.obj q)).mapH₂
          ((J.map q q).mapH ((inrIdHom C D _ _ q.2).mapH v)) -
         (E.comp (J.obj p) (J.obj p) (J.obj q)).mapH₂.flip
          ((J.map p p).mapH ((inrIdHom C D _ _ p.2).mapH u))) x)
    (x : (E.Hom (J.obj p) (J.obj q)).H) :
    ∃ d : ℕ, ∀ z : ℤ, ((41 ^ Nat.clog 41 d : ℕ) : ℤ) ∣ z → (T ^ z) • x = x := by
  let U := (J.map p p).mapH ((inrIdHom C D _ _ p.2).mapH u)
  let V := (J.map q q).mapH ((inrIdHom C D _ _ q.2).mapH v)
  let g := (E.comp (J.obj p) (J.obj q) (J.obj q)).mapH₂ V -
    (E.comp (J.obj p) (J.obj p) (J.obj q)).mapH₂.flip U
  obtain ⟨d, hd⟩ := J.placed_end_nilpotent p q hu heven v covers nilp x
  have hpow : ∀ n : ℕ, ∀ w : (E.Hom (J.obj p) (J.obj q)).H,
      ((T : R) - 1) ^ n • w = (g ^ n) w := by
    intro n
    induction n with
    | zero => intro w; simp
    | succ n ih =>
      intro w
      rw [pow_succ', mul_smul, ih, hAct, pow_succ', mul_apply_eq_comp]
  refine ⟨d, fun z hz => SelectedTail.twist_fixes_word T x ?_ hz⟩
  rw [hpow d x]
  exact hd

end OmittedDiskRecutBridge

/-! ### Part 4: Localized bank-mark cap-pairing bridge (`SignedBankPairingPackage`) -/

section LocalizedBankPairingBridge

/-- **Unified localized bank-mark cap-pairing package** (nodes C3 → C8/C9; Paper F l.267–280,
692–713, 3148–3158; Paper X l.269–280, 2023–2024, 2225–2228, 2241–2242, 8162–8171).

Connects a `DerivedGluingTheory k`, a `ClosedEvaluation k G.lasagna X o cut` on a closed
oriented 4-manifold, and a localization functor `loc : DGFunctor E.face.C D` with Kan-extended
positive/negative bank caps `M` and `N`, wiring `bankTests_quasiIso`, `widthCofiber_bankTests`,
`derivedChangeOfRings_bankClasses`, `localizedPairInCutOrder_test`, and `torusPairs_bankTests`
directly to `SignedBallMarking` and linear independence of `G.lasagna.torusPairs`. -/
structure SignedBankPairingPackage {k : Type} [Field k] (G : DerivedGluingTheory k)
    (X : ClosedSmooth4) (o : X.Orientation) (cut : Cut X) where
  /-- Closed four-manifold evaluation on the ordinary lasagna theory `G.lasagna`. -/
  eval : ClosedEvaluation k G.lasagna X o cut
  /-- Target localized cut category `D`. -/
  locCat : DGCat k
  /-- Localization dg functor from the cutting face category `eval.face.C` to `locCat`. -/
  loc : DGFunctor eval.face.C locCat
  /-- Target localized positive cap right module over `locCat`. -/
  locPos : locCat.RightModule
  /-- Target localized negative cap left module over `locCat`. -/
  locNeg : locCat.LeftModule
  /-- Comparison map from the geometric positive cap to the restriction of `locPos`. -/
  posHom : eval.capPos.Hom (loc.restrictRight locPos)
  /-- Comparison map from the geometric negative cap to the restriction of `locNeg`. -/
  negHom : eval.capNeg.Hom (loc.restrictLeft locNeg)
  /-- Base-change quasi-isomorphism hypothesis for the positive cap. -/
  posBaseChange : ∀ T : locCat.LeftModule,
    (loc.pushBarTensor posHom (L₂ := T) (loc.restrictLeftIdentity T)).QuasiIso
  /-- Base-change quasi-isomorphism hypothesis for the negative cap. -/
  negBaseChange : ∀ T : locCat.RightModule,
    (loc.pushBarTensor (M₂ := T) (loc.restrictRightIdentity T) negHom).QuasiIso

namespace SignedBankPairingPackage

variable {k : Type} [Field k] {G : DerivedGluingTheory k}
  {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  (P : SignedBankPairingPackage G X o cut)

/-- Both representable bank tests `posBankTest` and `negBankTest` are quasi-isomorphisms at
every object of the localized cut category (Paper F l.3148–3158; X l.2023–2024). -/
theorem bankTests_quasiIso (d : P.locCat.Obj) :
    (P.loc.posBankTest P.posHom d).QuasiIso ∧ (P.loc.negBankTest P.negHom d).QuasiIso :=
  P.loc.bankTests_quasiIso P.posHom P.negHom P.posBaseChange P.negBaseChange d

/-- The positive representable bank test agrees with the strict right-module augmentation
`CutBaseChange.residueAug` (Paper F l.3148–3158; X l.2241–2242). -/
theorem posBankTest_eq_residueAug (d : P.locCat.Obj) :
    P.loc.posBankTest P.posHom d = (CutBaseChange.residueAug P.loc P.posHom).app d :=
  P.loc.posBankTest_eq P.posHom d

/-- The negative representable bank test agrees with the strict left-module augmentation
`inducedAug` (Paper X l.2241–2242). -/
theorem negBankTest_eq_inducedAug (d : P.locCat.Obj) :
    P.loc.negBankTest P.negHom d = (P.loc.inducedAug P.eval.capNeg P.locNeg P.negHom).app d :=
  P.loc.negBankTest_eq P.negHom d

/-- The representable bank tests identify both cap modules across any paired width cofiber
(Paper X l.2225–2228, 2241–2242). -/
theorem widthCofiber_quasiIso {Old : DGCat k} (J : DGFunctor Old P.locCat) :
    ((J.widthCofiber (Bimodule.diagonal P.locCat)).mapCaps
      (CutBaseChange.residueAug P.loc P.posHom)
      (P.loc.inducedAug P.eval.capNeg P.locNeg P.negHom)).QuasiIso :=
  P.loc.widthCofiber_bankTests J P.posHom P.negHom
    (fun d => (P.bankTests_quasiIso d).1) (fun d => (P.bankTests_quasiIso d).2)

/-- Testing the localized cut-order pairing of any transverse filling via `derivedChangeOfRings`
returns the induced positive bank paired with the original negative bank
(Paper F l.275–280, 607–610; X l.2023–2024). -/
theorem localizedPairInCutOrder_test (f : Filling G.lasagna.algebra.H X o (SurfaceData.empty X))
    (h : f.TransverseAt cut)
    (lift : FramedLift P.eval.thom (f.surface.pullback (Subtype.val : f.Exterior → X))) :
    let t := CutTangle.ofFilling h lift
    let pos := P.eval.caps.markPos t (f.restrictBank h .pos)
      (f.restrictBankLift h P.eval.thom lift .pos)
      (Filling.BankRestriction.restrict_matches h lift .pos)
    let neg := P.eval.caps.markNeg t (f.restrictBank h .neg)
      (f.restrictBankLift h P.eval.thom lift .neg)
      (Filling.BankRestriction.restrict_matches h lift .neg)
    (P.loc.derivedChangeOfRings (P.loc.induceRight P.eval.caps.pos) P.eval.caps.neg).mapH
        (P.eval.caps.localizedPairInCutOrder P.loc f h lift) =
      (barPair (P.loc.restrictRight (P.loc.induceRight P.eval.caps.pos)) P.eval.caps.neg
        (P.eval.face.obj t)).mapH₂
        (P.loc.posBankClass (P.eval.face.obj t) pos) neg :=
  P.loc.derivedChangeOfRings_bankClasses P.eval.caps.pos P.eval.caps.neg _ _ _

/-- For any unlabelled transverse filling (`f.n = 0`), pushing its closed evaluation forward into
`barTensor P.locPos P.locNeg` factors through the positive and negative representable bank tests
at the localized cut tangle (Paper F l.275–280; X l.2023–2024). -/
theorem pushBarTensor_fromLasagna_noInputs
    (f : Filling G.lasagna.algebra.H X o (SurfaceData.empty X))
    (h : f.TransverseAt cut)
    (lift : FramedLift P.eval.thom (f.surface.pullback (Subtype.val : f.Exterior → X)))
    (empty : f.n = 0) :
    let t := CutTangle.ofFilling h lift
    let pos := P.eval.caps.markPos t (f.restrictBank h .pos)
      (f.restrictBankLift h P.eval.thom lift .pos)
      (Filling.BankRestriction.restrict_matches h lift .pos)
    let neg := P.eval.caps.markNeg t (f.restrictBank h .neg)
      (f.restrictBankLift h P.eval.thom lift .neg)
      (Filling.BankRestriction.restrict_matches h lift .neg)
    (P.loc.pushBarTensor P.posHom P.negHom).mapH (P.eval.fromLasagna (G.lasagna.cls f)) =
      (barPair P.locPos P.locNeg (P.loc.obj (P.eval.face.obj t))).mapH₂
        ((P.loc.posBankTest P.posHom _).mapH (P.loc.posBankClass _ pos))
        ((P.loc.negBankTest P.negHom _).mapH (P.loc.negBankClass _ neg)) := by
  rw [P.eval.fromLasagna_cut_noInputs f h lift empty]
  dsimp only [MarkedCutCaps.pairInCutOrder]
  exact P.loc.pushBarTensor_bankTests P.posHom P.negHom
    (P.eval.face.obj (CutTangle.ofFilling h lift))
    (P.eval.caps.markPos (CutTangle.ofFilling h lift) (f.restrictBank h .pos)
      (f.restrictBankLift h P.eval.thom lift .pos)
      (Filling.BankRestriction.restrict_matches h lift .pos))
    (P.eval.caps.markNeg (CutTangle.ofFilling h lift) (f.restrictBank h .neg)
      (f.restrictBankLift h P.eval.thom lift .neg)
      (Filling.BankRestriction.restrict_matches h lift .neg))

/-- The Kan-extended bank-tested class of `j` parallel torus pairs in a positive torus cap
(Paper X l.269–272, 2023–2024, 8162–8171). -/
def localizedTorusPairClass (cap : TorusCap X) (side : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ) :
    (barTensor P.locPos P.locNeg).H :=
  let a := P.eval.face.vacObj
  let x := (P.eval.capPos.obj a).cls (P.eval.torusPos cap side j)
    (P.eval.torusPos_closed cap side j)
  let y := (P.eval.capNeg.obj a).cls P.eval.emptyNeg P.eval.emptyNeg_closed
  (barPair P.locPos P.locNeg (P.loc.obj a)).mapH₂
    ((P.loc.posBankTest P.posHom _).mapH (P.loc.posBankClass a x))
    ((P.loc.negBankTest P.negHom _).mapH (P.loc.negBankClass a y))

/-- Pushing `P.eval.torusClass cap j` forward along `P.loc.pushBarTensor P.posHom P.negHom`
produces `P.localizedTorusPairClass cap side j` (Paper X l.269–272, 8162–8171). -/
theorem torusClass_bankTests (cap : TorusCap X) (side : ∀ p, 0 < cut.f (cap.ι p)) (j : ℕ) :
    (P.loc.pushBarTensor P.posHom P.negHom).mapH (P.eval.torusClass cap j) =
      P.localizedTorusPairClass cap side j :=
  P.eval.torusPairs_bankTests P.loc P.posHom P.negHom cap side j

/-- Derived change-of-rings reassociation of the Kan-extended torus-pair bank classes at the
vacuum cut object (Paper F l.275–280; X l.2241–2242). -/
theorem torusClass_derivedChangeOfRings (cap : TorusCap X) (side : ∀ p, 0 < cut.f (cap.ι p))
    (j : ℕ) :
    let a := P.eval.face.vacObj
    let x := (P.eval.capPos.obj a).cls (P.eval.torusPos cap side j)
      (P.eval.torusPos_closed cap side j)
    let y := (P.eval.capNeg.obj a).cls P.eval.emptyNeg P.eval.emptyNeg_closed
    (P.loc.derivedChangeOfRings (P.loc.induceRight P.eval.capPos) P.eval.capNeg).mapH
        ((barPair (P.loc.induceRight P.eval.capPos) (P.loc.induceLeft P.eval.capNeg)
          (P.loc.obj a)).mapH₂ (P.loc.posBankClass a x) (P.loc.negBankClass a y)) =
      (barPair (P.loc.restrictRight (P.loc.induceRight P.eval.capPos)) P.eval.capNeg a).mapH₂
        (P.loc.posBankClass a x) y :=
  P.loc.derivedChangeOfRings_bankClasses P.eval.capPos P.eval.capNeg _ _ _

/-- **Localized bank-cap linear-independence criterion for torus pairs** (node C8 / G.3a;
Paper X Theorem 1.1(1), l.269–280, 2023–2024, 8158–8171).

If the Kan-extended bank-tested torus-pair classes `P.localizedTorusPairClass cap side` are
linearly independent in `H(barTensor P.locPos P.locNeg)`, then both `P.eval.torusClass cap` in
`H(P.eval.V)` and `G.lasagna.torusPairs X o cap` in the ordinary lasagna skein module
`G.lasagna.S X o` are linearly independent over `k`. -/
theorem torusPairs_linearIndependent_of_localizedBankTests (cap : TorusCap X)
    (side : ∀ p, 0 < cut.f (cap.ι p))
    (h : LinearIndependent k (P.localizedTorusPairClass cap side)) :
    LinearIndependent k (P.eval.torusClass cap) ∧
      LinearIndependent k (G.lasagna.torusPairs X o cap) := by
  have hcomp : P.localizedTorusPairClass cap side =
      (P.loc.pushBarTensor P.posHom P.negHom).mapH ∘ P.eval.torusClass cap :=
    funext fun j => (P.torusClass_bankTests cap side j).symm
  rw [hcomp] at h
  have hEval : LinearIndependent k (P.eval.torusClass cap) :=
    LinearIndependent.of_comp (P.loc.pushBarTensor P.posHom P.negHom).mapH h
  exact ⟨hEval, P.eval.torusPairs_linearIndependent cap hEval⟩

/-- The underlying `SignedBallMarking.cylinder` law on the same `DerivedGluingTheory k`. -/
theorem signedBall_cylinder {a b : FramedLink} (c : SphericalCobordism a b)
    (v : ∀ i, G.lasagna.algebra.H (c.filling.link i)) :
    G.marking.label b (G.lasagna.algebra.ev { c.filling with label := v }) =
      G.marking.evaluator.signed.cobordismMap c
        (c.input ▸ G.marking.label _ (v ⟨0, by have := c.one; omega⟩)) :=
  G.marking.cylinder c v

/-- The underlying `SignedBallMarking.reindex_ball` law on the same `DerivedGluingTheory k`. -/
theorem signedBall_reindex_ball {ℓ : FramedLink} (B : BallFilling G.lasagna.algebra.H ℓ)
    (e : Equiv.Perm (Fin B.n)) (h q : Fin B.n → ℤ)
    (homogeneous : ∀ i, G.marking.label _ (B.label i) ∈
      (G.marking.evaluator.signed.linkComplex (B.link i)).Hdeg (h i) (q i)) :
    G.lasagna.algebra.ev (B.reindex e) =
      ((Lasagna.SignedInputs.sign h (Equiv.refl _) e : ℤ) : k) • G.lasagna.algebra.ev B :=
  G.marking.reindex_ball B e h q homogeneous

end SignedBankPairingPackage

/-- **Unified C3 → C8/C9 handoff**: given a calibrated characteristic-zero
`CalibratedArcGluingPackage`, faithful `IntegralSignedBallComparisonData`, and a
`SignedBankPairingPackage` on a closed oriented 4-manifold `X`, simultaneously discharges
`AdmitsSignedDiskComparison k` (C9 input), provides the calibrated `GeometricBendMarking`,
certifies representable bank-test quasi-isomorphisms at every localized object, and lifts
localized bank-tested torus-pair linear independence to the ordinary lasagna module (C8). -/
theorem CalibratedArcGluingPackage.c3_to_c8_c9_handoff
    {R k : Type} [CommRing R] [Field k] [CharZero k] [Algebra k R] [Invertible (2 : R)]
    {P : Pigments R} {hT : Transcendental k P.teeVal}
    (pkg : CalibratedArcGluingPackage P hT)
    (D : IntegralSignedBallComparisonData pkg.toDerivedGluingTheory)
    {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
    (B : SignedBankPairingPackage pkg.toDerivedGluingTheory X o cut)
    (cap : TorusCap X) (side : ∀ p, 0 < cut.f (cap.ι p))
    (hLin : LinearIndependent k (B.localizedTorusPairClass cap side)) :
    AdmitsSignedDiskComparison k ∧
      (∀ d : B.locCat.Obj, (B.loc.posBankTest B.posHom d).QuasiIso ∧
        (B.loc.negBankTest B.negHom d).QuasiIso) ∧
      LinearIndependent k (pkg.toDerivedGluingTheory.lasagna.torusPairs X o cap) :=
  ⟨pkg.admitsSignedDiskComparison D,
    fun d => B.bankTests_quasiIso d,
    (B.torusPairs_linearIndependent_of_localizedBankTests cap side hLin).2⟩

end LocalizedBankPairingBridge

end ExoticS4
