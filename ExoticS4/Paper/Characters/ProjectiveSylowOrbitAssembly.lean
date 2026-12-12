module

public import ExoticS4.Paper.Characters.FiniteProjectiveImage
public import ExoticS4.Paper.Characters.ProjectiveLineStabilizer
public import ExoticS4.Paper.Characters.ProjectiveFixedPoints
public import ExoticS4.Paper.Characters.ProjectiveTranslationGroup
public import ExoticS4.Paper.Characters.ProjectiveSylowLines
public import ExoticS4.Paper.Characters.ProjectiveSylowOrbits
public import ExoticS4.Paper.Characters.TameProjectiveAction
public import ExoticS4.Paper.Characters.ProjectiveOrbitCount
public import ExoticS4.Paper.Characters.LargeOrderProjectiveImage
public import ExoticS4.Paper.Characters.ProjectiveFrames
public import ExoticS4.Paper.Characters.ProjectiveNormalizer
public import ExoticS4.Paper.Characters.ProjectiveSemilinearTrace
public import ExoticS4.Paper.Characters.FiniteTrace
public import ExoticS4.Paper.Characters.SL2TraceFiniteness
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Adjoin.FG
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Tactic

/-!
# Projective Sylow–Orbit Classification, Automorphism Normalizers & `SL₂` Trace Finiteness Assembly

This flagship assembly unifies fourteen `Paper.Characters` leaf modules covering the finite
projective image classification, projective line stabilizers and translation groups, Sylow lines
and wild orbits, tame orbit counting, large-order projective surjectivity, `GL₂`-frame
normalization and `Aut(PSL₂(𝔽_q))` semilinearity, squared-trace Frobenius equivariance, and
`SL₂` trace-algebra finiteness (Paper X §§3.1–3.4, lines 1195–1555):

1. **Section 1 — Finite Projective Image, Line Stabilizers, Fixed Points & Translation Groups:**
   Unifies `FiniteProjectiveImage`, `ProjectiveLineStabilizer`, `ProjectiveFixedPoints`, and
   `ProjectiveTranslationGroup` into affine-chart and split-eigenvalue trace/order identities,
   multiplier-subfield divisibility, basis/moving-line projective generation, conjugation and
   base-change stabilizer transport, and the bundled `ProjectiveLineStabilizerPackage`.
2. **Section 2 — Projective Sylow Lines, Sylow Orbits, Tame Action & Orbit Counting:**
   Unifies `ProjectiveSylowLines`, `ProjectiveSylowOrbits`, `TameProjectiveAction`, and
   `ProjectiveOrbitCount` into the full `PSL₂(F)` Sylow count (`q + 1` Sylows of order `q`),
   global Burnside–incidence identity on `QuadraticLine F p`, tame order-6 ceiling, equivariant
   identification of `Sylow p H` with the unique wild orbit `O_wild`, non-wild stabilizer bounds,
   and the bundled `ProjectiveSylowOrbitPackage`.
3. **Section 3 — Large-Order Projective Images, Projective Frames & Normalizers:**
   Unifies `LargeOrderProjectiveImage`, `ProjectiveFrames`, `ProjectiveNormalizer`, and
   `ProjectiveSylowLines` into both split-meridian and general large-order surjectivity onto
   `PSL₂(F)`, `GL₂`-frame normalization fixing `[0:1]`, `[1:1]`, `[1:0]`, square-affine field
   automorphisms, and the complete `Aut(PSL₂(F))` projective semilinear conjugacy package
   (`ProjectiveAutSemilinearData`).
4. **Section 4 — Semilinear Traces, Finite Traces & `SL₂` Trace Finiteness:**
   Unifies `ProjectiveSemilinearTrace`, `FiniteTrace`, and `SL2TraceFiniteness` into uniform
   Frobenius squared-trace equivariance, Goursat kernel separation for surjective projective
   reductions, exact free-pair and finitely generated trace subalgebras, equivalence of
   irreducibility with having no fixed point on `ℙ¹(K)`, automatic geometric irreducibility of
   projectively surjective representations, and finiteness of irreducible `SL₂(K)` subgroups from
   finite-subalgebra or characteristic-`p` integral traces.
5. **Section 5 — Master Projective Sylow–Orbit & `SL₂` Trace Finiteness Assembly:**
   Combines all four packages into `ProjectiveSubgroupClassificationMaster`,
   `ProjectiveRepresentationMaster`, `ProjectiveKernelSeparationMaster`, and the top-level
   `ProjectiveSylowOrbitAssemblyMaster`.
-/

@[expose] public noncomputable section

namespace ExoticS4.Characters.ProjectiveSylowOrbitAssembly

open Matrix Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise

/-! ### 1. Finite Projective Image, Line Stabilizers, Fixed Points & Translation Groups -/

section StabilizerAndTranslation

open ExoticS4.Characters.ProjectiveLine

variable {K F : Type*} [Field K] [Field F]

/-- The affine chart equivalence `Option K ≃ ℙ K (Fin 2 → K)` sending `none` to `infinity K`
and `some t` to `affine t`. -/
def affineChartEquiv (K : Type*) [Field K] : Option K ≃ ℙ K (Fin 2 → K) :=
  Equiv.ofBijective (Option.elim' (infinity K) affine)
    ⟨by
      intro x y h
      cases x <;> cases y
      · rfl
      · exact (affine_ne_infinity _ h.symm).elim
      · exact (affine_ne_infinity _ h).elim
      · exact congrArg some (affine_injective h),
    by
      intro P
      obtain rfl | ⟨t, rfl⟩ := eq_infinity_or_exists_affine P
      · exact ⟨none, rfl⟩
      · exact ⟨some t, rfl⟩⟩

@[simp] theorem affineChartEquiv_none : affineChartEquiv K none = infinity K := rfl

@[simp] theorem affineChartEquiv_some (t : K) : affineChartEquiv K (some t) = affine t := rfl

/-- Over a finite field `K`, the projective line `ℙ¹(K)` has cardinality `|K| + 1`. -/
theorem card_projectiveLine_eq_card_add_one [Finite K] :
    Nat.card (ℙ K (Fin 2 → K)) = Nat.card K + 1 :=
  Projectivization.card_of_finrank_two K _ (by simp)

/-- In prime characteristic `p`, `p` does not divide the cardinality of `ℙ¹(K)`. -/
theorem not_dvd_card_projectiveLine [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    ¬ p ∣ Nat.card (ℙ K (Fin 2 → K)) := by
  rw [card_projectiveLine_eq_card_add_one,
    ← Nat.dvd_add_iff_right (dvd_card_field (K := K) (p := p))]
  exact (Fact.out : Nat.Prime p).not_dvd_one

/-- The full upper translation subgroup of `PSL₂(K)` has the same cardinality as `K`. -/
theorem card_translation_range :
    Nat.card (translation K).range = Nat.card K := by
  let e : K ≃ (translation K).range :=
    Equiv.ofBijective (fun x ↦ ⟨translation K (Multiplicative.ofAdd x), ⟨_, rfl⟩⟩)
      ⟨fun x y h ↦ translation_injective (congrArg Subtype.val h),
       fun ⟨_, ⟨a, ha⟩⟩ ↦ ⟨a.toAdd, Subtype.ext ha⟩⟩
  exact (Nat.card_congr e).symm

/-- For an upper triangular matrix `g ∈ SL₂(K)`, the squared trace equals
`2 + r + r⁻¹` where `r` is the multiplier of its projective image at infinity. -/
theorem upper_trace_sq_eq_multiplier (g : SL(2, K)) (hg : g 1 0 = 0) :
    SL2.tr g ^ 2 =
      2 + (multiplier K ⟨projectiveQuotient K g, (smul_infinity_eq_iff g).mpr hg⟩ : Kˣ).val +
        (((multiplier K ⟨projectiveQuotient K g,
          (smul_infinity_eq_iff g).mpr hg⟩ : Kˣ)⁻¹ : Kˣ) : K) := by
  have hdet : g 0 0 * g 1 1 = 1 := upper_diag_mul g hg
  have ha : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  have hm := multiplier_eq_div g hg
  have hminv :
      (((multiplier K ⟨projectiveQuotient K g,
        (smul_infinity_eq_iff g).mpr hg⟩ : Kˣ)⁻¹ : Kˣ) : K) = g 1 1 / g 0 0 := by
    rw [Units.val_inv_eq_inv_val, hm, inv_div]
  have hsq1 : g 0 0 / g 1 1 = g 0 0 ^ 2 := by
    rw [div_eq_iff hd, sq, mul_assoc, hdet, mul_one]
  have hsq2 : g 1 1 / g 0 0 = g 1 1 ^ 2 := by
    rw [div_eq_iff ha, sq]
    linear_combination -g 1 1 * hdet
  rw [hm, hminv, hsq1, hsq2, SL2.tr, Matrix.trace_fin_two]
  linear_combination 2 * hdet

/-- Any determinant-one matrix with a rational eigenvector of eigenvalue `z : Kˣ` satisfies
`tr(m)² = 2 + z² + (z²)⁻¹`. -/
theorem split_eigenvalue_trace_sq (m : SL(2, K)) {v : Fin 2 → K} (hv : v ≠ 0)
    {z : Kˣ} (heig : m.val *ᵥ v = (z : K) • v) :
    SL2.tr m ^ 2 = 2 + ((z ^ 2 : Kˣ) : K) + (((z ^ 2)⁻¹ : Kˣ) : K) := by
  have hch : (m.val * m.val) *ᵥ v =
      (SL2.tr m • m.val - (1 : Matrix (Fin 2) (Fin 2) K)) *ᵥ v := by
    simp only [SL2.coe_mul_self]
  have hlhs : (m.val * m.val) *ᵥ v = ((z : K) ^ 2) • v := by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, sq]
  have hrhs : (SL2.tr m • m.val - (1 : Matrix (Fin 2) (Fin 2) K)) *ᵥ v =
      (SL2.tr m * (z : K) - 1) • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, heig, Matrix.one_mulVec, smul_smul, sub_smul,
      one_smul]
  rw [hlhs, hrhs] at hch
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hquad : (z : K) ^ 2 = SL2.tr m * (z : K) - 1 := by
    apply mul_right_cancel₀ hi
    simpa [Pi.smul_apply, smul_eq_mul] using congrFun hch i
  have hz : (z : K) ≠ 0 := z.ne_zero
  have htr : SL2.tr m = (z : K) + (z : K)⁻¹ := by
    field_simp [hz]
    linear_combination -hquad
  rw [htr, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  field_simp [hz]
  ring

/-- If `m ∈ SL₂(K)` has a rational eigenvector with eigenvalue `z : Kˣ` satisfying `z² ≠ 1`, then
the projective order of `m` equals `orderOf (z ^ 2)` exactly. -/
theorem split_eigenvalue_projective_order_eq (m : SL(2, K)) {v : Fin 2 → K} (hv : v ≠ 0)
    {z : Kˣ} (heig : m.val *ᵥ v = (z : K) • v) (hz : z ^ 2 ≠ 1) :
    orderOf (projectiveQuotient K m) = orderOf (z ^ 2) := by
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq SL(2, K) (mk K v hv) (infinity K)
  let m' : SL(2, K) := u * m * u⁻¹
  have hinvu : u⁻¹.val * u.val = (1 : Matrix (Fin 2) (Fin 2) K) := by
    have h := congrArg (fun x : SL(2, K) ↦ x.val) (inv_mul_cancel u)
    simpa only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] using h
  have huv : u.val *ᵥ v ≠ 0 := by
    intro h0
    apply hv
    have h1 := congrArg (u⁻¹.val *ᵥ ·) h0
    rw [Matrix.mulVec_mulVec, hinvu, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  have hu' : ∃ c : K, u.val *ᵥ v = c • ![1, 0] := by
    rw [Projectivization.smul_mk, infinity] at hu
    obtain ⟨a, ha⟩ := (mk_eq_mk_iff' _ ..).mp hu
    change a • (![1, 0] : Fin 2 → K) = u.val *ᵥ v at ha
    exact ⟨a, ha.symm⟩
  obtain ⟨c, hc⟩ := hu'
  have hc0 : c ≠ 0 := fun h0 ↦ huv (by simpa [h0] using hc)
  have hm'u : m'.val * u.val = u.val * m.val := by
    have h := congrArg (fun x : SL(2, K) ↦ x.val) (show m' * u = u * m by simp [m'])
    simpa only [Matrix.SpecialLinearGroup.coe_mul] using h
  have hm'e : m'.val *ᵥ ![1, 0] = (z : K) • ![1, 0] := by
    have h1 : m'.val *ᵥ (c • ![1, 0]) = (z : K) • (c • ![1, 0]) := by
      rw [← hc, Matrix.mulVec_mulVec, hm'u, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
    rw [Matrix.mulVec_smul, smul_comm] at h1
    have h2 := congrArg (c⁻¹ • ·) h1
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hc0, one_smul, one_smul] at h2
    exact h2
  have hm'10 : m' 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hm'e 1
  have hm'00 : m' 0 0 = z := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hm'e 0
  have hm'11 : m' 1 1 = (z : K)⁻¹ := by
    have hdet := upper_diag_mul m' hm'10
    rw [hm'00] at hdet
    exact eq_inv_of_mul_eq_one_right hdet
  let g' : MulAction.stabilizer PSL(2, K) (infinity K) :=
    ⟨projectiveQuotient K m', (smul_infinity_eq_iff m').mpr hm'10⟩
  have hmult : multiplier K g' = z ^ 2 := by
    apply Units.ext
    rw [multiplier_eq_div m' hm'10, hm'00, hm'11, div_inv_eq_mul, Units.val_pow_eq_pow_val, sq]
  have hord' : orderOf g' = orderOf (z ^ 2) := by
    rw [orderOf_eq_orderOf_multiplier g' (hmult ▸ hz), hmult]
  have hconj : projectiveQuotient K m' =
      MulAut.conj (projectiveQuotient K u) (projectiveQuotient K m) := by
    simp [m', MulAut.conj_apply]
  rw [← (MulAut.conj (projectiveQuotient K u)).orderOf_eq (projectiveQuotient K m), ← hconj]
  exact (Subgroup.orderOf_coe g').trans hord'

open scoped Classical in
/-- Over a finite field `K`, the squared traces of split elements `m ∈ SL₂(K)` whose projective
order is at most `B` (for `1 ≤ B`) occupy at most `d(|K| - 1) · B` values. -/
theorem card_split_trace_sq_of_order_le [Fintype K] {B : ℕ} (hB : 1 ≤ B) :
    (Finset.univ.filter fun x : K ↦
      ∃ (m : SL(2, K)) (v : Fin 2 → K) (z : Kˣ),
        v ≠ 0 ∧ m.val *ᵥ v = (z : K) • v ∧
          orderOf (projectiveQuotient K m) ≤ B ∧ SL2.tr m ^ 2 = x).card ≤
      (Fintype.card K - 1).divisors.card * B := by
  classical
  have hsub :
      (Finset.univ.filter fun x : K ↦
        ∃ (m : SL(2, K)) (v : Fin 2 → K) (z : Kˣ),
          v ≠ 0 ∧ m.val *ᵥ v = (z : K) • v ∧
            orderOf (projectiveQuotient K m) ≤ B ∧ SL2.tr m ^ 2 = x) ⊆
      (Finset.univ.filter fun r : Kˣ ↦ orderOf r ≤ B).image
        (fun r : Kˣ ↦ (2 : K) + (r : K) + (↑(r⁻¹) : K)) := by
    intro x hx
    obtain ⟨m, v, z, hv, heig, hord, rfl⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_image.mpr ⟨z ^ 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      (split_eigenvalue_trace_sq m hv heig).symm⟩
    by_cases hz : z ^ 2 = 1
    · simpa [hz] using hB
    · rw [← split_eigenvalue_projective_order_eq m hv heig hz]
      exact hord
  exact (Finset.card_le_card hsub).trans (card_trace_sq_of_short_ratio_le_divisors (E := K) B)

/-- The multiplier homomorphism of `MulAction.stabilizer H (infinity F)` valued in the unit group
of the translation multiplier subfield `translationMultiplierField (translationParameters H)`. -/
def stabilizerMultiplierToSubfield [Finite F] (H : Subgroup PSL(2, F)) :
    MulAction.stabilizer H (infinity F) →*
      (translationMultiplierField (translationParameters H))ˣ where
  toFun g :=
    { val := ⟨(stabilizerMultiplier H g : Fˣ).val,
        fun _ ha ↦ mul_mem_translationParameters H ⟨_, ⟨g, rfl⟩⟩ ha⟩
      inv := ⟨((stabilizerMultiplier H g)⁻¹ : Fˣ).val,
        fun _ ha ↦ by
          have hinv : (stabilizerMultiplier H g)⁻¹ ∈ (stabilizerMultiplier H).range :=
            ⟨g⁻¹, map_inv _ _⟩
          exact mul_mem_translationParameters H ⟨_, hinv⟩ ha⟩
      val_inv := Subtype.ext (Units.mul_inv _)
      inv_val := Subtype.ext (Units.inv_mul _) }
  map_one' := Units.ext (Subtype.ext (by simp))
  map_mul' g h := Units.ext (Subtype.ext (by simp))

/-- The kernel of `stabilizerMultiplierToSubfield H` coincides with the kernel of
`stabilizerMultiplier H`. -/
theorem ker_stabilizerMultiplierToSubfield [Finite F] (H : Subgroup PSL(2, F)) :
    (stabilizerMultiplierToSubfield H).ker = (stabilizerMultiplier H).ker := by
  ext g
  constructor
  · intro hg
    change stabilizerMultiplierToSubfield H g = 1 at hg
    apply Units.ext
    exact congrArg
      (fun u : (translationMultiplierField (translationParameters H))ˣ ↦ (u.val : F)) hg
  · intro hg
    change stabilizerMultiplier H g = 1 at hg
    apply Units.ext
    apply Subtype.ext
    change (stabilizerMultiplier H g : Fˣ).val = 1
    simp [hg]

/-- The image of `stabilizerMultiplier H` embeds into the unit group of the translation
multiplier subfield, so its cardinality divides `|L| - 1`. -/
theorem card_multiplier_dvd_card_subfield_sub_one [Finite F] (H : Subgroup PSL(2, F)) :
    Nat.card (stabilizerMultiplier H).range ∣
      Nat.card (translationMultiplierField (translationParameters H)) - 1 := by
  let L := translationMultiplierField (translationParameters H)
  let φ : (stabilizerMultiplier H).range →* Lˣ :=
    { toFun := fun u ↦
        { val := ⟨u.val, fun _ ha ↦ mul_mem_translationParameters H u ha⟩
          inv := ⟨(u.val⁻¹ : Fˣ), fun _ ha ↦
            mul_mem_translationParameters H ⟨u.val⁻¹, (stabilizerMultiplier H).range.inv_mem u.prop⟩
              ha⟩
          val_inv := Subtype.ext (Units.mul_inv _)
          inv_val := Subtype.ext (Units.inv_mul _) }
      map_one' := Units.ext (Subtype.ext rfl)
      map_mul' := fun _ _ ↦ Units.ext (Subtype.ext rfl) }
  have hinj : Function.Injective φ := fun x y h ↦
    Subtype.ext (Units.ext (congrArg (fun u : Lˣ ↦ (u.val : F)) h))
  rw [← Nat.card_units (α := L), Nat.card_congr (Equiv.ofInjective φ hinj)]
  change Nat.card φ.range ∣ Nat.card Lˣ
  exact Subgroup.card_subgroup_dvd_card φ.range

/-- The order of the stabilizer at infinity divides `|V| · (|L| - 1)`, where `V` is the
translation parameter subgroup and `L` is its multiplier subfield. -/
theorem card_stabilizer_dvd_translation_mul_subfield_sub_one [Finite F] (H : Subgroup PSL(2, F)) :
    Nat.card (MulAction.stabilizer H (infinity F)) ∣
      Nat.card (translationParameters H) *
        (Nat.card (translationMultiplierField (translationParameters H)) - 1) := by
  rw [card_stabilizer_eq_card_translationParameters_mul_card_multiplier]
  exact mul_dvd_mul_left _ (card_multiplier_dvd_card_subfield_sub_one H)

/-- In characteristic `p`, if `translationParameters H` contains a nonzero element then
`p ∣ |translationParameters H|`. -/
theorem dvd_card_translationParameters_of_ne_zero {p : ℕ} [Fact p.Prime] [CharP F p]
    (H : Subgroup PSL(2, F)) {a : F} (ha : a ∈ translationParameters H) (ha₀ : a ≠ 0) :
    p ∣ Nat.card (translationParameters H) := by
  let g : (stabilizerMultiplier H).ker := translationParametersEquivKer H ⟨a, ha⟩
  have hord : orderOf g = p := by
    have hval : g.val.val.val = translation F (Multiplicative.ofAdd a) := rfl
    rw [← Subgroup.orderOf_coe g, ← Subgroup.orderOf_coe g.val, ← Subgroup.orderOf_coe g.val.val,
      hval]
    exact orderOf_translation (p := p) ha₀
  rw [Nat.card_congr (translationParametersEquivKer H), ← hord]
  exact orderOf_dvd_natCard g

/-- The cardinality of `translationParameters H` always divides `|F|`. -/
theorem card_translationParameters_dvd_card_field (H : Subgroup PSL(2, F)) :
    Nat.card (translationParameters H) ∣ Nat.card F := by
  let φ : Multiplicative (translationParameters H) →* Multiplicative F :=
    { toFun := fun a ↦ Multiplicative.ofAdd a.toAdd.val
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective φ := fun x y h ↦ Subtype.ext h
  have h1 : Nat.card (translationParameters H) = Nat.card φ.range :=
    (Nat.card_congr (Equiv.ofInjective φ hinj))
  have h2 : Nat.card F = Nat.card (Multiplicative F) := rfl
  rw [h1, h2]
  exact Subgroup.card_subgroup_dvd_card φ.range

/-- A subgroup containing the full upper translation group and at least one element moving
infinity is all of `PSL₂(F)`. -/
theorem eq_top_of_translationParameters_eq_top_of_mover (H : Subgroup PSL(2, F))
    (hV : translationParameters H = ⊤) {g : PSL(2, F)} (hg : g ∈ H)
    (hmove : g • infinity F ≠ infinity F) : H = ⊤ := by
  obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, F)) g
  have hm10 : m 1 0 ≠ 0 := fun h ↦ hmove ((smul_infinity_eq_iff m).mpr h)
  let H' : Subgroup SL(2, F) := H.comap (projectiveQuotient F)
  have hupper (x : F) :
      SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) x ∈ H' := by
    have hx : x ∈ translationParameters H := hV ▸ AddSubgroup.mem_top x
    simpa [H', translationParameters, translation,
      SpecialLinearGroup.transvectionHom_apply] using hx
  have hH' : H' = ⊤ := eq_top_of_upper_transvections_of_moving_line H' hupper hg hm10
  apply top_unique
  intro q _
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, F)) q
  exact (show a ∈ H' by rw [hH']; trivial)

/-- A subgroup whose translation parameters contain a `ZMod p`-basis of `F` and which contains an
element moving infinity is all of `PSL₂(F)`. -/
theorem eq_top_of_translation_basis_of_mover {p : ℕ} [Module (ZMod p) F] {ι : Type*}
    (basis : Module.Basis ι (ZMod p) F) (H : Subgroup PSL(2, F))
    (hbasis : ∀ k, basis k ∈ translationParameters H) {g : PSL(2, F)} (hg : g ∈ H)
    (hmove : g • infinity F ≠ infinity F) : H = ⊤ := by
  obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, F)) g
  have hm10 : m 1 0 ≠ 0 := fun h ↦ hmove ((smul_infinity_eq_iff m).mpr h)
  let H' : Subgroup SL(2, F) := H.comap (projectiveQuotient F)
  have hupper (x : F) :
      SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) x ∈ H' :=
    transvection_mem_of_additive_basis basis H' (zero_ne_one : (0 : Fin 2) ≠ 1)
      (fun k ↦ by
        simpa [H', translationParameters, translation,
          SpecialLinearGroup.transvectionHom_apply] using hbasis k) x
  have hH' : H' = ⊤ := eq_top_of_upper_transvections_of_moving_line H' hupper hg hm10
  apply top_unique
  intro q _
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(2, F)) q
  exact (show a ∈ H' by rw [hH']; trivial)

/-- Representation-level root-basis criterion: if the projective image of `ρ : Γ →* SL₂(F)`
contains upper translations on a `ZMod p`-basis of `F` together with a word moving infinity,
then `projectiveQuotient F ∘ ρ` is surjective and every matrix in `SL₂(F)` is realized up to sign.
-/
theorem surjective_and_sign_lift_of_translation_basis {p : ℕ} [Module (ZMod p) F] {Γ ι : Type*}
    [Group Γ] (basis : Module.Basis ι (ZMod p) F) (ρ : Γ →* SL(2, F))
    (hbasis : ∀ k, basis k ∈ translationParameters ((projectiveQuotient F).comp ρ).range)
    {g : Γ} (hg : (ρ g) 1 0 ≠ 0) :
    Function.Surjective ((projectiveQuotient F).comp ρ) ∧
      ∀ M : SL(2, F), ∃ w : Γ, ρ w = M ∨ ρ w = -M := by
  have hmove : projectiveQuotient F (ρ g) • infinity F ≠ infinity F :=
    fun h ↦ hg ((smul_infinity_eq_iff (ρ g)).mp h)
  have htop := eq_top_of_translation_basis_of_mover basis ((projectiveQuotient F).comp ρ).range
    hbasis ⟨g, rfl⟩ hmove
  have hsurj : Function.Surjective ((projectiveQuotient F).comp ρ) :=
    ((projectiveQuotient F).comp ρ).range_eq_top.mp htop
  exact ⟨hsurj, exists_eq_or_neg_of_projective_surjective ρ hsurj⟩

/-- For the full group `⊤ : Subgroup PSL₂(F)`, all field elements occur as translation parameters.
-/
theorem translationParameters_top : translationParameters (⊤ : Subgroup PSL(2, F)) = ⊤ :=
  top_unique fun _ _ ↦ trivial

/-- Base change sends the point at infinity of `ℙ¹(F)` to the point at infinity of `ℙ¹(K)`. -/
theorem mapProjective_infinity (f : F →+* K) :
    f.mapProjective (infinity F) = infinity K := by
  rw [infinity, infinity, RingHom.mapProjective_mk]
  apply (mk_eq_mk_iff' _ ..).mpr
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext i
  fin_cases i <;> simp

/-- Base change commutes with the affine chart embedding `t ↦ [t : 1]`. -/
theorem mapProjective_affine (f : F →+* K) (t : F) :
    f.mapProjective (affine t) = affine (f t) := by
  rw [affine, affine, RingHom.mapProjective_mk]
  apply (mk_eq_mk_iff' _ ..).mpr
  refine ⟨1, ?_⟩
  rw [one_smul]
  ext i
  fin_cases i <;> simp

/-- Base change commutes with upper translations. -/
theorem mapProjectiveMatrix_translation (f : F →+* K) (x : F) :
    mapProjectiveMatrix f (translation F (Multiplicative.ofAdd x)) =
      translation K (Multiplicative.ofAdd (f x)) := by
  rw [translation, translation, MonoidHom.comp_apply, MonoidHom.comp_apply,
    mapProjectiveMatrix_quotient]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.transvectionHom_apply, SpecialLinearGroup.transvection_coe]

/-- For any field homomorphism `f : F →+* K`, the stabilizer of a rational point `x ∈ ℙ¹(F)`
in `H ≤ PSL₂(F)` coincides with the stabilizer of its base-changed image `f.mapProjective x`
under the extended action. -/
theorem stabilizer_baseChange_rational (f : F →+* K) (H : Subgroup PSL(2, F))
    (x : ℙ F (Fin 2 → F)) :
    letI : MulAction H (ℙ K (Fin 2 → K)) :=
      MulAction.compHom _ ((mapProjectiveMatrix f).comp H.subtype)
    MulAction.stabilizer H (f.mapProjective x) = MulAction.stabilizer H x := by
  let : MulAction H (ℙ K (Fin 2 → K)) :=
    MulAction.compHom _ ((mapProjectiveMatrix f).comp H.subtype)
  ext g
  change mapProjectiveMatrix f g.val • f.mapProjective x = f.mapProjective x ↔ g.val • x = x
  rw [← mapProjective_smul f g.val x, (RingHom.mapProjective_injective (ι := Fin 2) f).eq_iff]

open scoped Classical in
/-- Over the quadratic extension `E = FiniteField.Extension F p 2`, every nonidentity element
`g ∈ PSL₂(F)` has exactly `1` fixed point if `orderOf g = p`, and `2` fixed points otherwise. -/
theorem card_fixedBy_quadratic_dichotomy [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]
    {g : PSL(2, F)} (hg : g ≠ 1) :
    Nat.card (MulAction.fixedBy (QuadraticLine F p)
      (mapProjectiveMatrix (algebraMap F (FiniteField.Extension F p 2)) g)) =
      if orderOf g = p then 1 else 2 := by
  let E := FiniteField.Extension F p 2
  let f := algebraMap F E
  let : CharP E p := charP_of_injective_algebraMap f.injective p
  obtain ⟨x, hx⟩ := exists_fixed_point_quadratic (p := p) g
  have hne : mapProjectiveMatrix f g ≠ 1 := fun h ↦
    hg (mapProjectiveMatrix_injective f (h.trans (map_one _).symm))
  have hord : orderOf (mapProjectiveMatrix f g) = orderOf g :=
    orderOf_injective (mapProjectiveMatrix f) (mapProjectiveMatrix_injective f) g
  rw [card_fixedBy_eq_if (p := p) hne hx, hord]

/-- Conjugating `H ≤ PSL₂(F)` by an element `u` carrying a rational point `x` to `infinity F`
gives a multiplicative isomorphism between `MulAction.stabilizer H x` and
`MulAction.stabilizer (H.map (MulAut.conj u).toMonoidHom) (infinity F)`. -/
def conjStabilizerEquiv (H : Subgroup PSL(2, F)) {x : ℙ F (Fin 2 → F)} {u : PSL(2, F)}
    (hu : u • x = infinity F) :
    MulAction.stabilizer H x ≃*
      MulAction.stabilizer (H.map (MulAut.conj u : PSL(2, F) →* PSL(2, F))) (infinity F) where
  toFun g :=
    ⟨(MulAut.conj u).subgroupMap H g.val, by
      change (u * g.val.val * u⁻¹) • infinity F = infinity F
      rw [← hu, mul_smul, mul_smul, inv_smul_smul]
      exact congrArg (u • ·) g.property⟩
  invFun g :=
    ⟨((MulAut.conj u).subgroupMap H).symm g.val, by
      let y : H := ((MulAut.conj u).subgroupMap H).symm g.val
      have h1 : u * y.val * u⁻¹ = g.val.val := by
        simpa [y, MulAut.conj_apply] using
          congrArg Subtype.val (MulEquiv.apply_symm_apply ((MulAut.conj u).subgroupMap H) g.val)
      have hfix : (u * y.val * u⁻¹) • infinity F = infinity F := by
        rw [h1]
        exact g.property
      have hux : u • (y.val • x) = u • x := by
        calc
          u • (y.val • x) = (u * y.val * u⁻¹) • (u • x) := by
            simp [mul_smul]
          _ = (u * y.val * u⁻¹) • infinity F := by rw [hu]
          _ = infinity F := hfix
          _ = u • x := hu.symm
      exact MulAction.injective u hux⟩
  left_inv g := Subtype.ext (MulEquiv.symm_apply_apply ((MulAut.conj u).subgroupMap H) g.val)
  right_inv g := Subtype.ext (MulEquiv.apply_symm_apply ((MulAut.conj u).subgroupMap H) g.val)
  map_mul' g h := Subtype.ext (map_mul ((MulAut.conj u).subgroupMap H) g.val h.val)

/-- Every rational point `x ∈ ℙ¹(F)` can be moved to `infinity F` by an element of `PSL₂(F)`. -/
theorem exists_psl_smul_eq_infinity (x : ℙ F (Fin 2 → F)) :
    ∃ u : PSL(2, F), u • x = infinity F := by
  obtain ⟨m, hm⟩ := MulAction.exists_smul_eq SL(2, F) x (infinity F)
  exact ⟨projectiveQuotient F m, hm⟩

/-- Bundled stabilizer, translation-parameter, multiplier-subfield, and fixed-point invariants
at `infinity F` for a subgroup `H ≤ PSL₂(F)` over a finite field `F` of characteristic `p`. -/
structure ProjectiveLineStabilizerPackage {F : Type*} [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (H : Subgroup PSL(2, F)) : Prop where
  /-- Exact factorization `|Stab_H(∞)| = |V| · |Im(mult)|`. -/
  card_stabilizer_eq :
    Nat.card (MulAction.stabilizer H (infinity F)) =
      Nat.card (translationParameters H) * Nat.card (stabilizerMultiplier H).range
  /-- Divisibility `|Im(mult)| ∣ (|L| - 1)` for `L = translationMultiplierField V`. -/
  card_multiplier_dvd :
    Nat.card (stabilizerMultiplier H).range ∣
      Nat.card (translationMultiplierField (translationParameters H)) - 1
  /-- Exact count of order-`p` elements in `Stab_H(∞)`. -/
  card_order_p_stabilizer :
    Nat.card {g : MulAction.stabilizer H (infinity F) // orderOf g = p} =
      Nat.card (translationParameters H) - 1
  /-- Every nonunipotent element fixing infinity has order bounded by `|Im(mult)|`. -/
  nonunipotent_order_le :
    ∀ g : MulAction.stabilizer H (infinity F),
      g.val.val ≠ 1 → orderOf g ≠ p →
        orderOf g ≤ Nat.card (stabilizerMultiplier H).range
  /-- If `translationParameters H` is nonzero, `|Im(mult)| < |translationParameters H|`. -/
  multiplier_lt_translations :
    ∀ a ∈ translationParameters H, a ≠ 0 →
      Nat.card (stabilizerMultiplier H).range < Nat.card (translationParameters H)
  /-- If `translationParameters H` is proper and nonzero, `|L|² ≤ |F|` and
  `|Im(mult)| + 1 ≤ √|F|`. -/
  proper_sqrt_bounds :
    translationParameters H ≠ ⊤ → (∃ a ∈ translationParameters H, a ≠ 0) →
      Nat.card (translationMultiplierField (translationParameters H)) ^ 2 ≤ Nat.card F ∧
        Nat.card (stabilizerMultiplier H).range + 1 ≤ (Nat.card F).sqrt
  /-- Quadratic fixed-point dichotomy for all nonidentity elements of `H`. -/
  quadratic_fixed_count :
    ∀ g : H, g ≠ 1 →
      Nat.card (MulAction.fixedBy (QuadraticLine F p) g) = if orderOf g = p then 1 else 2

/-- Construct the bundled `ProjectiveLineStabilizerPackage` for any subgroup `H ≤ PSL₂(F)`. -/
theorem ProjectiveLineStabilizerPackage.ofSubgroup {F : Type*} [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (H : Subgroup PSL(2, F)) :
    ProjectiveLineStabilizerPackage p H where
  card_stabilizer_eq := card_stabilizer_eq_card_translationParameters_mul_card_multiplier H
  card_multiplier_dvd := card_multiplier_dvd_card_subfield_sub_one H
  card_order_p_stabilizer :=
    card_orderOf_stabilizer_eq_card_translationParameters_sub_one (p := p) H
  nonunipotent_order_le := fun g hne hord ↦ orderOf_le_card_multiplier (p := p) H g hne hord
  multiplier_lt_translations := fun _ ha ha₀ ↦
    card_multiplier_lt_card_translationParameters H ha ha₀
  proper_sqrt_bounds := fun hprop ⟨_, ha, ha₀⟩ ↦
    ⟨card_sq_translationMultiplierField_le hprop ha ha₀,
     card_multiplier_add_one_le_sqrt H hprop ha ha₀⟩
  quadratic_fixed_count := fun g hg ↦ by
    have hne : g.val ≠ 1 := fun h ↦ hg (Subtype.ext h)
    have hord : orderOf g.val = orderOf g := Subgroup.orderOf_coe g
    exact (card_fixedBy_quadratic_dichotomy (p := p) hne).trans (by rw [hord])

/-- From a stabilizer package, the stabilizer order at infinity divides
`|V| · (|translationMultiplierField V| - 1)`. -/
theorem ProjectiveLineStabilizerPackage.card_stabilizer_dvd
    {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p] {H : Subgroup PSL(2, F)}
    (pkg : ProjectiveLineStabilizerPackage p H) :
    Nat.card (MulAction.stabilizer H (infinity F)) ∣
      Nat.card (translationParameters H) *
        (Nat.card (translationMultiplierField (translationParameters H)) - 1) := by
  rw [pkg.card_stabilizer_eq]
  exact mul_dvd_mul_left _ pkg.card_multiplier_dvd

end StabilizerAndTranslation

/-! ### 2. Projective Sylow Lines, Sylow Orbits, Tame Action & Orbit Counting -/

section SylowAndOrbitCounting

open ExoticS4.Characters.ProjectiveLine

variable {F : Type*} [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Over a finite field `F` of characteristic `p`, `PSL₂(F)` has exactly `|F| + 1` Sylow
`p`-subgroups, in equivariant bijection with `ℙ¹(F)`. -/
theorem card_sylow_PSL2 :
    Nat.card (Sylow p PSL(2, F)) = Nat.card F + 1 := by
  obtain ⟨e, _⟩ := ProjectiveSylowLines.exists_equivariant_projectiveSylowLines (F := F) (p := p)
  exact (Nat.card_congr e).trans card_projectiveLine_eq_card_add_one

omit [Finite F] [Fact p.Prime] in
/-- Every upper translation subgroup in characteristic `p` is a `p`-group. -/
theorem isPGroup_translation_range : IsPGroup p (translation F).range := by
  refine IsPGroup.of_surjective ?_ (translation F).rangeRestrict
    (MonoidHom.rangeRestrict_surjective _)
  intro x
  refine ⟨1, ?_⟩
  rw [pow_one]
  change p • x.toAdd = 0
  simp [nsmul_eq_mul]

omit [Finite F] in
/-- Every `p`-subgroup of `PSL₂(F)` fixing `infinity F` is contained in `(translation F).range`. -/
theorem pSubgroup_le_translation_range_of_fixes_infinity (P : Subgroup PSL(2, F))
    (hP : IsPGroup p P) (hfix : ∀ a ∈ P, a • infinity F = infinity F) :
    P ≤ (translation F).range := by
  intro a ha
  let g : MulAction.stabilizer PSL(2, F) (infinity F) := ⟨a, hfix a ha⟩
  obtain ⟨k, hk⟩ := hP ⟨a, ha⟩
  have hg : g ^ (p ^ k) = 1 := Subtype.ext (congrArg (fun x : P ↦ (x : PSL(2, F))) hk)
  have hm : multiplier F g = 1 := by
    apply Units.ext
    apply (iterateFrobenius F p k).injective
    simpa [iterateFrobenius_def] using
      congrArg (fun x : MulAction.stabilizer PSL(2, F) (infinity F) ↦
        ((multiplier F x : Fˣ) : F)) hg
  obtain ⟨x, hx⟩ := (multiplier_eq_one_iff g).mp hm
  exact ⟨Multiplicative.ofAdd x, hx.symm⟩

/-- The upper translation group `(translation F).range` is a Sylow `p`-subgroup of `PSL₂(F)`. -/
def infinitySylow (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p] :
    Sylow p PSL(2, F) :=
  ⟨(translation F).range, isPGroup_translation_range, fun P hP hle ↦ by
    obtain ⟨x, hx⟩ := exists_fixed_point_of_isPGroup P hP
    have hinf : x = infinity F := by
      have h1 : translation F (Multiplicative.ofAdd (1 : F)) ∈ P :=
        hle ⟨Multiplicative.ofAdd 1, rfl⟩
      exact (translation_smul_eq_iff one_ne_zero x).mp (hx ⟨_, h1⟩)
    exact pSubgroup_le_translation_range_of_fixes_infinity P hP
      (fun a ha ↦ hinf ▸ hx ⟨a, ha⟩)⟩

@[simp] theorem coe_infinitySylow :
    ((infinitySylow F p : Sylow p PSL(2, F)) : Subgroup PSL(2, F)) = (translation F).range := rfl

/-- Every Sylow `p`-subgroup of `PSL₂(F)` has cardinality `|F|`. -/
theorem card_sylow_subgroup_PSL2 (P : Sylow p PSL(2, F)) :
    Nat.card (P : Subgroup PSL(2, F)) = Nat.card F := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PSL(2, F) (infinitySylow F p) P
  let e : (infinitySylow F p : Subgroup PSL(2, F)) ≃*
      ((g • infinitySylow F p : Sylow p PSL(2, F)) : Subgroup PSL(2, F)) :=
    ((MulAut.conj g).subgroupMap (infinitySylow F p : Subgroup PSL(2, F))).trans
      (MulEquiv.subgroupCongr (by rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]; rfl))
  exact (Nat.card_congr e.toEquiv).symm.trans card_translation_range

/-- Every element of a Sylow `p`-subgroup of `PSL₂(F)` has order dividing `p`. -/
theorem sylow_PSL2_pow_p_eq_one (P : Sylow p PSL(2, F)) (a : P) : a ^ p = 1 := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq PSL(2, F) (infinitySylow F p) P
  have ha : a.val ∈ ((g • infinitySylow F p : Sylow p PSL(2, F)) : Set PSL(2, F)) := a.property
  rw [Sylow.coe_smul] at ha
  obtain ⟨b, hb, hba⟩ := ha
  obtain ⟨x, hx⟩ := hb
  have hbp : b ^ p = 1 := by
    rw [← hx, ← map_pow]
    have hxp : x ^ p = 1 := show p • x.toAdd = 0 by simp [nsmul_eq_mul]
    rw [hxp, map_one]
  apply Subtype.ext
  change a.val ^ p = 1
  have haeq : a.val = g * b * g⁻¹ := hba.symm
  rw [haeq, conj_pow, hbp, mul_one, mul_inv_cancel]

/-- The normalizer of the upper translation Sylow `p`-subgroup in `PSL₂(F)` is precisely the
stabilizer of `infinity F`. -/
theorem normalizer_infinitySylow_eq_stabilizer :
    Subgroup.normalizer ((infinitySylow F p : Sylow p PSL(2, F)) : Subgroup PSL(2, F)) =
      MulAction.stabilizer PSL(2, F) (infinity F) := by
  ext g
  constructor
  · intro hg
    have hmem : g⁻¹ * translation F (Multiplicative.ofAdd (1 : F)) * g ∈ (translation F).range := by
      have h1 := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg)
        (translation F (Multiplicative.ofAdd 1))).mp ⟨Multiplicative.ofAdd 1, rfl⟩
      simpa using h1
    obtain ⟨a, ha⟩ := hmem
    have hfix : translation F (Multiplicative.ofAdd (1 : F)) • (g • infinity F) =
        g • infinity F := by
      have h2 : g * translation F a = translation F (Multiplicative.ofAdd 1) * g := by
        rw [ha]
        group
      have h3 := congrArg (fun u : PSL(2, F) ↦ u • infinity F) h2
      have haInf : translation F a • infinity F = infinity F := translation_smul_infinity a.toAdd
      simpa only [mul_smul, haInf] using h3.symm
    exact (translation_smul_eq_iff one_ne_zero (g • infinity F)).mp hfix
  · intro hg
    rw [Subgroup.mem_normalizer_iff]
    intro h
    let gS : MulAction.stabilizer PSL(2, F) (infinity F) := ⟨g, hg⟩
    constructor
    · rintro ⟨x, rfl⟩
      have hconj := mul_translation_eq_translation_mul gS x.toAdd
      have h1 : g * translation F x * g⁻¹ =
          translation F (Multiplicative.ofAdd ((multiplier F gS : Fˣ) * x.toAdd)) :=
        mul_inv_eq_iff_eq_mul.mpr hconj
      exact ⟨_, h1.symm⟩
    · rintro ⟨x, hx⟩
      have hconj := mul_translation_eq_translation_mul gS⁻¹ x.toAdd
      have h1 : g⁻¹ * translation F x * g =
          translation F (Multiplicative.ofAdd ((multiplier F gS⁻¹ : Fˣ) * x.toAdd)) := by
        have := mul_inv_eq_iff_eq_mul.mpr hconj
        simpa [gS] using this
      have hh : h = g⁻¹ * (g * h * g⁻¹) * g := by group
      rw [hh, ← hx, h1]
      exact ⟨_, rfl⟩

/-- The exact number of elements of order `p` in `PSL₂(F)` is `(|F| + 1) · (|F| - 1)`. -/
theorem card_orderOf_p_PSL2 :
    Nat.card {g : PSL(2, F) // orderOf g = p} = (Nat.card F + 1) * (Nat.card F - 1) := by
  have hunique : ∀ g : PSL(2, F), orderOf g = p → ∃! x : ℙ F (Fin 2 → F), g • x = x := by
    intro g hg
    have hP : IsPGroup p (Subgroup.zpowers g) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
    obtain ⟨x, hx⟩ := exists_fixed_point_of_isPGroup _ hP
    have hgx : g • x = x := hx ⟨g, Subgroup.mem_zpowers g⟩
    have hne : g ≠ 1 := fun h ↦ (Fact.out : Nat.Prime p).ne_one (by simpa [h] using hg.symm)
    have hcard1 : Nat.card (MulAction.fixedBy (ℙ F (Fin 2 → F)) g) = 1 := by
      simpa [hg] using card_fixedBy_eq_if (p := p) hne hgx
    obtain ⟨y, hy⟩ := Nat.card_eq_one_iff_exists.mp hcard1
    refine ⟨y.val, y.property, fun z hz ↦ congrArg Subtype.val (hy ⟨z, hz⟩)⟩
  have hfix :
      ∀ P : Sylow p PSL(2, F), ∃ x : ℙ F (Fin 2 → F), ∀ u : P, (u.val : PSL(2, F)) • x = x :=
    fun P ↦ exists_fixed_point_of_isPGroup (P : Subgroup PSL(2, F)) P.isPGroup
  have hcount := card_orderOf_eq_mul_card_stabilizer hunique hfix
    (g := translation F (Multiplicative.ofAdd 1)) (x := infinity F)
    (orderOf_translation (p := p) one_ne_zero) (translation_smul_infinity 1)
  have horbit : Nat.card (MulAction.orbit PSL(2, F) (infinity F)) = Nat.card F + 1 := by
    let e : ℙ F (Fin 2 → F) ≃ MulAction.orbit PSL(2, F) (infinity F) :=
      Equiv.ofBijective (fun x ↦ ⟨x, by
        obtain ⟨m, hm⟩ := MulAction.exists_smul_eq SL(2, F) (infinity F) x
        exact MulAction.mem_orbit_iff.mpr ⟨projectiveQuotient F m, hm⟩⟩)
        ⟨fun _ _ h ↦ congrArg Subtype.val h, fun ⟨x, _⟩ ↦ ⟨x, rfl⟩⟩
    exact (Nat.card_congr e).symm.trans card_projectiveLine_eq_card_add_one
  have hstab :
      Nat.card {u : MulAction.stabilizer PSL(2, F) (infinity F) // orderOf u = p} =
        Nat.card F - 1 := by
    let eTop : MulAction.stabilizer (⊤ : Subgroup PSL(2, F)) (infinity F) ≃*
        MulAction.stabilizer PSL(2, F) (infinity F) :=
      { toFun := fun u ↦ ⟨u.val.val, u.property⟩
        invFun := fun u ↦ ⟨⟨u.val, trivial⟩, u.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    let eSub :
        {u : MulAction.stabilizer (⊤ : Subgroup PSL(2, F)) (infinity F) // orderOf u = p} ≃
        {u : MulAction.stabilizer PSL(2, F) (infinity F) // orderOf u = p} :=
      eTop.toEquiv.subtypeEquiv (fun u ↦ by
        change orderOf u = p ↔ orderOf (eTop u) = p
        rw [eTop.orderOf_eq])
    have h1 := Nat.card_congr eSub
    rw [← h1, card_orderOf_stabilizer_eq_card_translationParameters_sub_one (p := p) ⊤,
      translationParameters_top]
    have htopCard : Nat.card (⊤ : AddSubgroup F) = Nat.card F :=
      Nat.card_congr AddSubgroup.topEquiv.toEquiv
    rw [htopCard]
  rw [hcount, horbit, hstab]

/-- Global Burnside–incidence identity for any subgroup `H ≤ PSL₂(F)` acting on
`QuadraticLine F p`: the sum of `|H| - |o|` over all geometric orbits plus the number of
order-`p` elements in `H` equals `2 (|H| - 1)`. -/
theorem quadratic_burnside_incidence_eq (H : Subgroup PSL(2, F)) :
    letI : Fintype (MulAction.orbitRel.Quotient H (QuadraticLine F p)) := Fintype.ofFinite _
    (∑ o : MulAction.orbitRel.Quotient H (QuadraticLine F p),
      (Nat.card H - Nat.card (MulAction.orbit H o.out))) +
      Nat.card {g : H // orderOf g = p} = 2 * (Nat.card H - 1) := by
  classical
  let : Fintype H := Fintype.ofFinite _
  let : Fintype (MulAction.orbitRel.Quotient H (QuadraticLine F p)) := Fintype.ofFinite _
  have hburn := sum_card_fixedBy_ne_one_eq_sum_card_sub_orbit (G := H) (X := QuadraticLine F p)
  have hcardH : Nat.card H = Fintype.card H := Nat.card_eq_fintype_card
  let A := Finset.univ.erase (1 : H)
  have hpone : orderOf (1 : H) ≠ p := by
    simpa using (Fact.out : Nat.Prime p).ne_one.symm
  have hsub :
      A.filter (fun g : H ↦ orderOf g = p) = Finset.univ.filter (fun g ↦ orderOf g = p) := by
    ext g
    simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
      and_iff_right_iff_imp]
    exact fun hg h ↦ hpone (h ▸ hg)
  have hordCard : (A.filter (fun g : H ↦ orderOf g = p)).card =
      Nat.card {g : H // orderOf g = p} := by
    rw [hsub, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum :
      (∑ g ∈ A, Nat.card (MulAction.fixedBy (QuadraticLine F p) g)) +
        Nat.card {g : H // orderOf g = p} = 2 * (Fintype.card H - 1) := by
    rw [← hordCard, Finset.card_filter, ← Finset.sum_add_distrib]
    calc
      ∑ g ∈ A, (Nat.card (MulAction.fixedBy (QuadraticLine F p) g) +
          if orderOf g = p then 1 else 0)
        = ∑ _g ∈ A, 2 := by
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hne : g ≠ 1 := (Finset.mem_erase.mp hg).1
          have hfix : Nat.card (MulAction.fixedBy (QuadraticLine F p) g) =
              if orderOf g = p then 1 else 2 := by
            have hne' : g.val ≠ 1 := fun h ↦ hne (Subtype.ext h)
            exact (card_fixedBy_quadratic_dichotomy (p := p) hne').trans
              (by rw [Subgroup.orderOf_coe])
          rw [hfix]
          split <;> simp
      _ = 2 * (Fintype.card H - 1) := by
          simp [A, Finset.card_erase_of_mem, mul_comm]
  rw [hcardH, ← hsum, hburn]

/-- In the tame case (no elements of order `p` in `H`), the Burnside incidence sum equals
`2 (|H| - 1)` directly. -/
theorem tame_burnside_incidence_eq (H : Subgroup PSL(2, F))
    (htame : ∀ g : H, orderOf g ≠ p) :
    letI : Fintype (MulAction.orbitRel.Quotient H (QuadraticLine F p)) := Fintype.ofFinite _
    ∑ o : MulAction.orbitRel.Quotient H (QuadraticLine F p),
      (Nat.card H - Nat.card (MulAction.orbit H o.out)) = 2 * (Nat.card H - 1) := by
  have hempty : IsEmpty {g : H // orderOf g = p} := ⟨fun g ↦ htame g.val g.property⟩
  have hzero : Nat.card {g : H // orderOf g = p} = 0 := by simp
  simpa only [hzero, add_zero] using quadratic_burnside_incidence_eq (p := p) H

/-- In a tame subgroup `H ≤ PSL₂(F)`, any geometric point stabilizer of order at least `7` forces
a geometric orbit of size at most `2`. -/
theorem tame_exists_small_orbit_of_stabilizer_ge_seven (H : Subgroup PSL(2, F))
    (htame : ∀ g : H, orderOf g ≠ p) (x : QuadraticLine F p)
    (hx : 7 ≤ Nat.card (MulAction.stabilizer H x)) :
    ∃ y : QuadraticLine F p, Nat.card (MulAction.orbit H y) ≤ 2 := by
  refine exists_small_orbit_of_two_fixed_points ?_ x hx
  intro g hg
  have hne : g.val ≠ 1 := fun h ↦ hg (Subtype.ext h)
  have hfix : Nat.card (MulAction.fixedBy (QuadraticLine F p) g) =
      if orderOf g = p then 1 else 2 :=
    (card_fixedBy_quadratic_dichotomy (p := p) hne).trans (by rw [Subgroup.orderOf_coe])
  rw [hfix, ite_eq_right (htame g)]

/-- If a tame subgroup `H ≤ PSL₂(F)` has no geometric orbit of size at most `2`, then every
geometric point stabilizer has order at most `6`. -/
theorem tame_stabilizer_le_six_of_no_small_orbit (H : Subgroup PSL(2, F))
    (htame : ∀ g : H, orderOf g ≠ p)
    (hNoSmall : ∀ x : QuadraticLine F p, 2 < Nat.card (MulAction.orbit H x))
    (x : QuadraticLine F p) :
    Nat.card (MulAction.stabilizer H x) ≤ 6 := by
  by_contra! h7
  obtain ⟨y, hy⟩ := tame_exists_small_orbit_of_stabilizer_ge_seven H htame x h7
  exact (hNoSmall y).not_ge hy

/-- If a tame subgroup `H ≤ PSL₂(F)` has no geometric orbit of size at most `2`, then every
element of `H` (split or nonsplit) has order at most `6`. -/
theorem tame_orderOf_le_six_of_no_small_orbit (H : Subgroup PSL(2, F))
    (htame : ∀ g : H, orderOf g ≠ p)
    (hNoSmall : ∀ x : QuadraticLine F p, 2 < Nat.card (MulAction.orbit H x))
    (g : H) : orderOf g ≤ 6 := by
  obtain ⟨x, hx⟩ := exists_fixed_point_quadratic (p := p) g.val
  have hdiv : orderOf g ∣ Nat.card (MulAction.stabilizer H x) :=
    (MulAction.stabilizer H x).orderOf_dvd_natCard hx
  exact (Nat.le_of_dvd Nat.card_pos hdiv).trans
    (tame_stabilizer_le_six_of_no_small_orbit H htame hNoSmall x)

/-- Contrapositive of the tame ceiling: any subgroup `H ≤ PSL₂(F)` with no geometric orbit of
size at most `2` and containing an element (split or nonsplit) of order at least `7` must contain
an element of order `p`. -/
theorem exists_order_p_of_no_small_orbit_of_order_ge_seven (H : Subgroup PSL(2, F))
    (hNoSmall : ∀ x : QuadraticLine F p, 2 < Nat.card (MulAction.orbit H x))
    {g : H} (hg : 7 ≤ orderOf g) : ∃ w : H, orderOf w = p := by
  by_contra! htame
  have hle := tame_orderOf_le_six_of_no_small_orbit H htame hNoSmall g
  omega

/-- Every `p`-subgroup of `H ≤ PSL₂(F)` fixes a rational point of `ℙ¹(F)`. -/
theorem exists_rational_fixed_of_isPGroup_subgroup (H : Subgroup PSL(2, F))
    (P : Subgroup H) (hP : IsPGroup p P) :
    ∃ x : ℙ F (Fin 2 → F), ∀ g : P, g.val • x = x := by
  obtain ⟨x, hx⟩ := exists_fixed_point_of_isPGroup (P.map H.subtype) (hP.map H.subtype)
  exact ⟨x, fun g ↦ hx ⟨g.val.val, Subgroup.mem_map_of_mem _ g.property⟩⟩

/-- Every Sylow `p`-subgroup of `H ≤ PSL₂(F)` fixes a rational point on `QuadraticLine F p`. -/
theorem exists_quadratic_fixed_of_sylow (H : Subgroup PSL(2, F)) (P : Sylow p H) :
    ∃ x : QuadraticLine F p, ∀ g : P, g.val • x = x := by
  obtain ⟨x, hx⟩ := exists_rational_fixed_of_isPGroup_subgroup H P P.isPGroup
  refine ⟨(algebraMap F (FiniteField.Extension F p 2)).mapProjective x, fun g ↦ ?_⟩
  exact (mapProjective_smul (algebraMap F (FiniteField.Extension F p 2)) g.val.val x).symm.trans
    (congrArg _ (hx g))

/-- Every element of order `p` in `H ≤ PSL₂(F)` has a unique fixed point on `QuadraticLine F p`,
and that fixed point is rational over `F`. -/
theorem existsUnique_quadratic_fixed_of_orderOf (H : Subgroup PSL(2, F))
    {g : H} (hg : orderOf g = p) :
    ∃! x : QuadraticLine F p, g • x = x := by
  have hne : g.val ≠ 1 := fun h ↦
    (Fact.out : Nat.Prime p).ne_one (by simpa [show g = 1 from Subtype.ext h] using hg.symm)
  have hcard1 : Nat.card (MulAction.fixedBy (QuadraticLine F p) g) = 1 := by
    have h1 := card_fixedBy_quadratic_dichotomy (p := p) hne
    rw [Subgroup.orderOf_coe, hg, ite_eq_left rfl] at h1
    exact h1
  obtain ⟨x, hx⟩ := Nat.card_eq_one_iff_exists.mp hcard1
  exact ⟨x.val, x.property, fun y hy ↦ congrArg Subtype.val (hx ⟨y, hy⟩)⟩

/-- Any fixed point on `QuadraticLine F p` of an order-`p` element in `H` is rational over `F`. -/
theorem isRational_of_fixed_by_orderOf (H : Subgroup PSL(2, F))
    {g : H} (hg : orderOf g = p) {x : QuadraticLine F p} (hx : g • x = x) :
    ∃ y : ℙ F (Fin 2 → F), (algebraMap F (FiniteField.Extension F p 2)).mapProjective y = x := by
  have hP : IsPGroup p (Subgroup.zpowers g) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  obtain ⟨y, hy⟩ := exists_rational_fixed_of_isPGroup_subgroup H _ hP
  have hgy : g • (algebraMap F (FiniteField.Extension F p 2)).mapProjective y =
      (algebraMap F (FiniteField.Extension F p 2)).mapProjective y := by
    exact (mapProjective_smul _ g.val y).symm.trans (congrArg _ (hy ⟨g, Subgroup.mem_zpowers g⟩))
  obtain ⟨w, _, hw⟩ := existsUnique_quadratic_fixed_of_orderOf H hg
  exact ⟨y, (hw _ hgy).trans (hw _ hx).symm⟩

/-- All points on `QuadraticLine F p` fixed by elements of order `p` in `H` form a single
`H`-orbit (the wild orbit). -/
theorem wild_points_single_orbit (H : Subgroup PSL(2, F))
    {g h : H} {x y : QuadraticLine F p} (hg : orderOf g = p) (hh : orderOf h = p)
    (hx : g • x = x) (hy : h • y = y) : y ∈ MulAction.orbit H x :=
  mem_orbit_of_fixed_by_orderOf
    (fun a ha s t hs ht ↦ by
      obtain ⟨w, _, hw⟩ := existsUnique_quadratic_fixed_of_orderOf H ha
      exact (hw s hs).trans (hw t ht).symm)
    (exists_quadratic_fixed_of_sylow H) hg hh hx hy

omit [Finite F] in
/-- Every `p`-subgroup of `H` fixing a rational point `x₀ ∈ ℙ¹(F)` is contained in the unique
maximal `p`-subgroup of `MulAction.stabilizer H x₀` (the conjugate of the translation kernel). -/
theorem exists_unique_max_pSubgroup_stabilizer_rational (H : Subgroup PSL(2, F))
    (x₀ : ℙ F (Fin 2 → F)) :
    ∃ U : Subgroup H, IsPGroup p U ∧ (∀ a ∈ U, a • x₀ = x₀) ∧
      ∀ Q : Subgroup H, IsPGroup p Q → (∀ a ∈ Q, a • x₀ = x₀) → Q ≤ U := by
  obtain ⟨u, hu⟩ := exists_psl_smul_eq_infinity x₀
  let H' : Subgroup PSL(2, F) := H.map (MulAut.conj u : PSL(2, F) →* PSL(2, F))
  let eStab := conjStabilizerEquiv H hu
  let K' : Subgroup (MulAction.stabilizer H' (infinity F)) := (stabilizerMultiplier H').ker
  let U : Subgroup H :=
    (K'.comap eStab.toMonoidHom).map (MulAction.stabilizer H x₀).subtype
  have hK' : IsPGroup p K' := by
    intro g
    refine ⟨1, ?_⟩
    rw [pow_one]
    obtain ⟨a, ha⟩ := (multiplier_eq_one_iff ⟨g.val.val.val, g.val.property⟩).mp g.property
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    change g.val.val.val ^ p = 1
    rw [ha, ← map_pow]
    have hap : (Multiplicative.ofAdd a : Multiplicative F) ^ p = 1 :=
      show p • a = 0 by simp [nsmul_eq_mul]
    rw [hap, map_one]
  have hU_p : IsPGroup p U :=
    (hK'.comap_of_injective eStab.toMonoidHom eStab.injective).map
      (MulAction.stabilizer H x₀).subtype
  have hU_fix : ∀ a ∈ U, a • x₀ = x₀ := by
    rintro a ⟨s, _, rfl⟩
    exact s.property
  refine ⟨U, hU_p, hU_fix, fun Q hQ hQfix ↦ ?_⟩
  intro q hq
  let qs : MulAction.stabilizer H x₀ := ⟨q, hQfix q hq⟩
  refine ⟨qs, ?_, rfl⟩
  change stabilizerMultiplier H' (eStab qs) = 1
  obtain ⟨k, hk⟩ := hQ ⟨q, hq⟩
  have hpow : (eStab qs) ^ (p ^ k) = 1 := by
    rw [← map_pow]
    have hqs : qs ^ (p ^ k) = 1 := Subtype.ext (congrArg (fun x : Q ↦ (x : H)) hk)
    rw [hqs, map_one]
  apply Units.ext
  apply (iterateFrobenius F p k).injective
  simpa [iterateFrobenius_def] using
    congrArg (fun z : MulAction.stabilizer H' (infinity F) ↦
      ((stabilizerMultiplier H' z : Fˣ) : F)) hpow

/-- In any wild subgroup `H ≤ PSL₂(F)`, the conjugation action of `H` on its Sylow `p`-subgroups
is equivariantly equivalent to its action on the unique wild orbit `MulAction.orbit H x₀`. -/
theorem exists_equivariant_sylowEquiv_wildOrbit (H : Subgroup PSL(2, F))
    {w : H} (hw : orderOf w = p) {x₀ : QuadraticLine F p} (hx₀ : w • x₀ = x₀) :
    ∃ e : Sylow p H ≃ MulAction.orbit H x₀,
      ∀ (g : H) (P : Sylow p H), e (g • P) = g • e P := by
  obtain ⟨xrat, hxrat⟩ := isRational_of_fixed_by_orderOf H hw hx₀
  obtain ⟨P, hwP, hPstab⟩ := exists_sylow_le_stabilizer_of_orderOf hw hx₀
    (fun y hy ↦ by
      obtain ⟨z, _, hz⟩ := existsUnique_quadratic_fixed_of_orderOf H hw
      exact (hz y hy).trans (hz x₀ hx₀).symm)
    (exists_quadratic_fixed_of_sylow H)
  have hcardNotDvd : ¬ p ∣ Nat.card (MulAction.orbit H x₀) := by
    have hmul : Nat.card (MulAction.orbit H x₀) * Nat.card (MulAction.stabilizer H x₀) =
        Nat.card H := card_orbit_mul_card_stabilizer x₀
    have hPdvd : Nat.card (P : Subgroup H) ∣ Nat.card (MulAction.stabilizer H x₀) := by
      let P' : Subgroup (MulAction.stabilizer H x₀) :=
        (P : Subgroup H).subgroupOf (MulAction.stabilizer H x₀)
      have hcardP' : Nat.card P' = Nat.card (P : Subgroup H) := by
        let e : P' ≃ (P : Subgroup H) :=
          Equiv.ofBijective (fun g ↦ ⟨g.val.val, g.property⟩)
            ⟨fun x y h ↦ Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
             fun g ↦ ⟨⟨⟨g.val, hPstab g.property⟩, g.property⟩, rfl⟩⟩
        exact Nat.card_congr e
      rw [← hcardP']
      exact Subgroup.card_subgroup_dvd_card P'
    obtain ⟨m, hm⟩ := hPdvd
    have hind : Nat.card (P : Subgroup H) * (P : Subgroup H).index = Nat.card H := by
      rw [mul_comm]
      exact Subgroup.index_mul_card (P : Subgroup H)
    have hpos : 0 < Nat.card (P : Subgroup H) := Nat.card_pos
    have hdivInd : Nat.card (MulAction.orbit H x₀) ∣ (P : Subgroup H).index := by
      refine ⟨m, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hpos
      calc
        Nat.card (P : Subgroup H) * (P : Subgroup H).index = Nat.card H := hind
        _ = Nat.card (MulAction.orbit H x₀) * (Nat.card (P : Subgroup H) * m) := by rw [← hm, hmul]
        _ = Nat.card (P : Subgroup H) * (Nat.card (MulAction.orbit H x₀) * m) := by ring
    exact fun h ↦ P.not_dvd_index (h.trans hdivInd)
  obtain ⟨U, hU_p, hU_fix_rat, hU_max⟩ :=
    exists_unique_max_pSubgroup_stabilizer_rational H xrat
  have hP_le_U : (P : Subgroup H) ≤ U := by
    apply hU_max P P.isPGroup
    intro a ha
    have hfix : a • x₀ = x₀ := hPstab ha
    rw [← hxrat] at hfix
    have hstabEq := stabilizer_baseChange_rational
      (algebraMap F (FiniteField.Extension F p 2)) H xrat
    have ha_mem : a ∈ MulAction.stabilizer H xrat := by
      rw [← hstabEq]
      exact hfix
    exact ha_mem
  have hU_eq_P : U = (P : Subgroup H) := P.maximal_isPGroup.eq_of_ge hU_p hP_le_U
  let x₀' : MulAction.orbit H x₀ := ⟨x₀, MulAction.mem_orbit_self x₀⟩
  have hfix : ∀ y : MulAction.orbit H x₀, (∀ a ∈ (P : Subgroup H), a • y = y) ↔ y = x₀' := by
    intro y
    constructor
    · intro hy
      have hwy : w • y.val = y.val := congrArg Subtype.val (hy w hwP)
      obtain ⟨z, _, hz⟩ := existsUnique_quadratic_fixed_of_orderOf H hw
      exact Subtype.ext ((hz y.val hwy).trans (hz x₀ hx₀).symm)
    · rintro rfl a ha
      exact Subtype.ext (hPstab ha)
  have hstab :
      ∀ Q : Subgroup H, IsPGroup p Q → (∀ a ∈ Q, a • x₀' = x₀') → Q ≤ (P : Subgroup H) := by
    intro Q hQ hQfix
    rw [← hU_eq_P]
    apply hU_max Q hQ
    intro a ha
    have hfix' : a • x₀ = x₀ := congrArg Subtype.val (hQfix a ha)
    rw [← hxrat] at hfix'
    have hstabEq := stabilizer_baseChange_rational
      (algebraMap F (FiniteField.Extension F p 2)) H xrat
    have ha_mem : a ∈ MulAction.stabilizer H xrat := by
      rw [← hstabEq]
      exact hfix'
    exact ha_mem
  exact exists_equivariant_sylowEquiv hcardNotDvd x₀' (P : Subgroup H) P.isPGroup hfix hstab

/-- In a wild subgroup `H ≤ PSL₂(F)`, the number of Sylow `p`-subgroups of `H` equals the size
of the wild orbit. -/
theorem card_sylow_eq_card_wildOrbit (H : Subgroup PSL(2, F))
    {w : H} (hw : orderOf w = p) {x₀ : QuadraticLine F p} (hx₀ : w • x₀ = x₀) :
    Nat.card (Sylow p H) = Nat.card (MulAction.orbit H x₀) := by
  obtain ⟨e, _⟩ := exists_equivariant_sylowEquiv_wildOrbit H hw hx₀
  exact Nat.card_congr e

/-- In a wild subgroup `H ≤ PSL₂(F)`, the number of order-`p` elements equals the wild orbit size
times `|V| - 1` when `infinity F` is a wild point. -/
theorem card_orderOf_p_eq_wildOrbit_mul_translation_sub_one (H : Subgroup PSL(2, F))
    {w : H} (hw : orderOf w = p) (hwfix : w • infinity F = infinity F) :
    let f := algebraMap F (FiniteField.Extension F p 2)
    Nat.card {g : H // orderOf g = p} =
      Nat.card (MulAction.orbit H (f.mapProjective (infinity F))) *
        (Nat.card (translationParameters H) - 1) := by
  let f := algebraMap F (FiniteField.Extension F p 2)
  have hws : w • f.mapProjective (infinity F) = f.mapProjective (infinity F) :=
    (mapProjective_smul f w.val (infinity F)).symm.trans (congrArg _ hwfix)
  have hcount := card_orderOf_eq_mul_card_stabilizer
    (fun _ hg ↦ existsUnique_quadratic_fixed_of_orderOf H hg)
    (exists_quadratic_fixed_of_sylow H) hw hws
  have hstabEq := stabilizer_baseChange_rational f H (infinity F)
  let e := MulEquiv.subgroupCongr hstabEq
  have hcardStab :
      Nat.card {u : MulAction.stabilizer H (f.mapProjective (infinity F)) // orderOf u = p} =
        Nat.card {u : MulAction.stabilizer H (infinity F) // orderOf u = p} :=
    Nat.card_congr (e.toEquiv.subtypeEquiv fun u ↦ by
      change orderOf u = p ↔ orderOf (e u) = p
      rw [e.orderOf_eq])
  rw [hcount, hcardStab,
    card_orderOf_stabilizer_eq_card_translationParameters_sub_one (p := p) H]

/-- If `5 ≤ p` and `H ≤ PSL₂(F)` has an order-`p` element fixing `infinity F`, then every point
`y` outside the wild orbit of `infinity F` has stabilizer order at most `|Im(mult)| + 2`. -/
theorem wild_outside_stabilizer_le_multiplier_add_two (hp : 5 ≤ p) (H : Subgroup PSL(2, F))
    {w : H} (hw : orderOf w = p) (hwfix : w • infinity F = infinity F)
    (y : QuadraticLine F p)
    (hy : y ∉ MulAction.orbit H
      ((algebraMap F (FiniteField.Extension F p 2)).mapProjective (infinity F))) :
    Nat.card (MulAction.stabilizer H y) ≤ Nat.card (stabilizerMultiplier H).range + 2 := by
  let f := algebraMap F (FiniteField.Extension F p 2)
  let x' := f.mapProjective (infinity F)
  let u : MulAction.stabilizer PSL(2, F) (infinity F) := ⟨w.val, hwfix⟩
  have hwne : w.val ≠ 1 := fun h ↦
    (Fact.out : Nat.Prime p).ne_one (by simpa [show w = 1 from Subtype.ext h] using hw.symm)
  have hmu : multiplier F u = 1 :=
    (multiplier_eq_one_iff_orderOf (p := p) u hwne).mpr ((Subgroup.orderOf_coe w).trans hw)
  obtain ⟨a, ha⟩ := (multiplier_eq_one_iff u).mp hmu
  have ha₀ : a ≠ 0 := fun h ↦ hwne (ha.trans (by rw [h]; exact map_one (translation F)))
  have haH : a ∈ translationParameters H := by
    change translation F (Multiplicative.ofAdd a) ∈ H
    rw [← ha]
    exact w.property
  have hs : 5 ≤ Nat.card (translationParameters H) :=
    hp.trans (Nat.le_of_dvd Nat.card_pos
      (dvd_card_translationParameters_of_ne_zero (p := p) H haH ha₀))
  have hc : Nat.card (stabilizerMultiplier H).range < Nat.card (translationParameters H) :=
    card_multiplier_lt_card_translationParameters H haH ha₀
  have hstabEq := stabilizer_baseChange_rational f H (infinity F)
  have hstab : Nat.card (MulAction.stabilizer H x') =
      Nat.card (translationParameters H) * Nat.card (stabilizerMultiplier H).range := by
    rw [congrArg (fun S : Subgroup H ↦ Nat.card S) hstabEq]
    exact card_stabilizer_eq_card_translationParameters_mul_card_multiplier H
  have horderP := card_orderOf_p_eq_wildOrbit_mul_translation_sub_one H hw hwfix
  refine card_stabilizer_le_multiplier_add_two (p := p) ?_ x' y hy hs hc hstab horderP
  intro g hg
  have hne : g.val ≠ 1 := fun h ↦ hg (Subtype.ext h)
  exact (card_fixedBy_quadratic_dichotomy (p := p) hne).trans (by rw [Subgroup.orderOf_coe])

/-- If `5 ≤ p` and `H ≤ PSL₂(F)` has an order-`p` element fixing `infinity F` with a proper
translation subgroup `translationParameters H ≠ ⊤`, then EVERY element `g : H` of order `≠ p`
(split or nonsplit!) satisfies `orderOf g ≤ √|F| + 1`. -/
theorem wild_proper_orderOf_le_sqrt_add_one (hp : 5 ≤ p) (H : Subgroup PSL(2, F))
    {w : H} (hw : orderOf w = p) (hwfix : w • infinity F = infinity F)
    (hproper : translationParameters H ≠ ⊤) {g : H} (hg : orderOf g ≠ p) :
    orderOf g ≤ (Nat.card F).sqrt + 1 := by
  let f := algebraMap F (FiniteField.Extension F p 2)
  let x' := f.mapProjective (infinity F)
  let u : MulAction.stabilizer PSL(2, F) (infinity F) := ⟨w.val, hwfix⟩
  have hwne : w.val ≠ 1 := fun h ↦
    (Fact.out : Nat.Prime p).ne_one (by simpa [show w = 1 from Subtype.ext h] using hw.symm)
  have hmu : multiplier F u = 1 :=
    (multiplier_eq_one_iff_orderOf (p := p) u hwne).mpr ((Subgroup.orderOf_coe w).trans hw)
  obtain ⟨a, ha⟩ := (multiplier_eq_one_iff u).mp hmu
  have ha₀ : a ≠ 0 := fun h ↦ hwne (ha.trans (by rw [h]; exact map_one (translation F)))
  have haH : a ∈ translationParameters H := by
    change translation F (Multiplicative.ofAdd a) ∈ H
    rw [← ha]
    exact w.property
  have hsqrt : Nat.card (stabilizerMultiplier H).range + 1 ≤ (Nat.card F).sqrt :=
    card_multiplier_add_one_le_sqrt H hproper haH ha₀
  obtain ⟨y, hgy⟩ := exists_fixed_point_quadratic (p := p) g.val
  by_cases hy : y ∈ MulAction.orbit H x'
  · obtain ⟨b, hb⟩ := MulAction.mem_orbit_iff.mp hy
    let g' : H := MulAut.conj b⁻¹ g
    have hg' : g' • x' = x' := by
      change (b⁻¹ * g * b⁻¹⁻¹) • x' = x'
      rw [inv_inv, mul_smul, mul_smul, hb, show g • y = y from hgy, ← hb, inv_smul_smul]
    have hgg : orderOf g' = orderOf g := (MulAut.conj b⁻¹).orderOf_eq g
    have hstabEq := stabilizer_baseChange_rational f H (infinity F)
    have hfixInf : g' • infinity F = infinity F := by
      change g' ∈ MulAction.stabilizer H (infinity F)
      rw [← hstabEq]
      exact hg'
    by_cases hg1 : g' = 1
    · rw [← hgg, hg1, orderOf_one]
      omega
    · let v : MulAction.stabilizer H (infinity F) := ⟨g', hfixInf⟩
      have hvo : orderOf v = orderOf g := (Subgroup.orderOf_mk _ _).trans hgg
      have hvne : v.val.val ≠ 1 := fun h ↦ hg1 (Subtype.ext h)
      have hle := orderOf_le_card_multiplier (p := p) H v hvne
        (fun h ↦ hg (hvo.symm.trans h))
      rw [hvo] at hle
      omega
  · have hle := wild_outside_stabilizer_le_multiplier_add_two hp H hw hwfix y hy
    have hdiv : orderOf g ∣ Nat.card (MulAction.stabilizer H y) :=
      (MulAction.stabilizer H y).orderOf_dvd_natCard hgy
    have hord := (Nat.le_of_dvd Nat.card_pos hdiv).trans hle
    omega

/-- Bundled Sylow, wild-orbit, Burnside-incidence, and tame/wild stabilizer-bound package for a
subgroup `H ≤ PSL₂(F)` acting on `QuadraticLine F p`. -/
structure ProjectiveSylowOrbitPackage {F : Type*} [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (H : Subgroup PSL(2, F)) where
  /-- Global Burnside–incidence identity for `H` on `QuadraticLine F p`. -/
  burnside_incidence :
    letI : Fintype (MulAction.orbitRel.Quotient H (QuadraticLine F p)) := Fintype.ofFinite _
    (∑ o : MulAction.orbitRel.Quotient H (QuadraticLine F p),
      (Nat.card H - Nat.card (MulAction.orbit H o.out))) +
      Nat.card {g : H // orderOf g = p} = 2 * (Nat.card H - 1)
  /-- Tame ceiling: without order-`p` elements and small orbits, every element has order `≤ 6`. -/
  tame_order_le_six :
    (∀ g : H, orderOf g ≠ p) →
      (∀ x : QuadraticLine F p, 2 < Nat.card (MulAction.orbit H x)) →
        ∀ g : H, orderOf g ≤ 6
  /-- Every Sylow `p`-subgroup of `H` fixes a point on `QuadraticLine F p`. -/
  sylow_fixes_point :
    ∀ P : Sylow p H, ∃ x : QuadraticLine F p, ∀ g : P, g.val • x = x
  /-- Uniqueness and rationality of fixed points of order-`p` elements. -/
  order_p_unique_fixed :
    ∀ g : H, orderOf g = p → ∃! x : QuadraticLine F p, g • x = x
  /-- Wild orbit uniqueness: all points fixed by order-`p` elements lie in one `H`-orbit. -/
  wild_single_orbit :
    ∀ {g h : H} {x y : QuadraticLine F p},
      orderOf g = p → orderOf h = p → g • x = x → h • y = y → y ∈ MulAction.orbit H x
  /-- Equivariant identification of `Sylow p H` with the wild orbit when `H` is wild. -/
  sylow_equiv_wildOrbit :
    ∀ {w : H} {x₀ : QuadraticLine F p},
      orderOf w = p → w • x₀ = x₀ →
        ∃ e : Sylow p H ≃ MulAction.orbit H x₀,
          ∀ (g : H) (P : Sylow p H), e (g • P) = g • e P
  /-- Full `PSL₂(F)` Sylow count (`|Sylow p PSL₂(F)| = |F| + 1`) and Sylow order (`|F|`). -/
  ambient_sylow_card :
    Nat.card (Sylow p PSL(2, F)) = Nat.card F + 1 ∧
      ∀ P : Sylow p PSL(2, F), Nat.card (P : Subgroup PSL(2, F)) = Nat.card F

/-- Construct the bundled `ProjectiveSylowOrbitPackage` for any subgroup `H ≤ PSL₂(F)`. -/
theorem ProjectiveSylowOrbitPackage.ofSubgroup {F : Type*} [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (H : Subgroup PSL(2, F)) :
    ProjectiveSylowOrbitPackage p H where
  burnside_incidence := quadratic_burnside_incidence_eq H
  tame_order_le_six := fun htame hNoSmall g ↦
    tame_orderOf_le_six_of_no_small_orbit H htame hNoSmall g
  sylow_fixes_point := exists_quadratic_fixed_of_sylow H
  order_p_unique_fixed := fun _ hg ↦ existsUnique_quadratic_fixed_of_orderOf H hg
  wild_single_orbit := fun hg hh hx hy ↦ wild_points_single_orbit H hg hh hx hy
  sylow_equiv_wildOrbit := fun hw hx₀ ↦ exists_equivariant_sylowEquiv_wildOrbit H hw hx₀
  ambient_sylow_card := ⟨card_sylow_PSL2, card_sylow_subgroup_PSL2⟩

end SylowAndOrbitCounting

/-! ### 3. Large-Order Projective Images, Projective Frames & Normalizers -/

section LargeOrderAndNormalizer

open ExoticS4.Characters.ProjectiveLine ExoticS4.Characters.ProjectiveNormalizer
  ExoticS4.Characters.ProjectiveSylowLines

variable {F : Type*} [Field F]

/-- Conjugation by `c : GL (Fin 2) F` defines a multiplicative automorphism of `SL₂(F)`. -/
def conjugateSLMulEquiv (c : GL (Fin 2) F) : SL(2, F) ≃* SL(2, F) where
  toFun := conjugateSL c
  invFun := conjugateSL c⁻¹
  left_inv g := by
    apply SpecialLinearGroup.toGL_injective
    simp [conjugateSL_toGL, mul_assoc]
  right_inv g := by
    apply SpecialLinearGroup.toGL_injective
    simp [conjugateSL_toGL, mul_assoc]
  map_mul' g h := by
    apply SpecialLinearGroup.toGL_injective
    simp [conjugateSL_toGL, mul_assoc]

/-- Conjugation of `SL₂(F)` by an invertible `2 × 2` matrix preserves traces. -/
theorem conjugateSL_trace (c : GL (Fin 2) F) (g : SL(2, F)) :
    SL2.tr (conjugateSL c g) = SL2.tr g := by
  have hval : (conjugateSL c g).val = c.val * g.val * c⁻¹.val :=
    congrArg Units.val (conjugateSL_toGL c g)
  change (conjugateSL c g).val.trace = g.val.trace
  rw [hval]
  exact Matrix.trace_units_conj c g.val

/-- If a permutation of `ℙ¹(F)` fixes `infinity F` and acts by a field automorphism `σ : F ≃+* F`
on the affine chart, then it coincides with `σ.toRingHom.mapProjective` on the whole projective
line. -/
theorem eq_mapProjective_of_affine_chart (τ : Equiv.Perm (ℙ F (Fin 2 → F))) (σ : F ≃+* F)
    (hInf : τ (ProjectiveLine.infinity F) = ProjectiveLine.infinity F)
    (hAff : ∀ x : F, τ (affinePoint x) = affinePoint (σ x)) (P : ℙ F (Fin 2 → F)) :
    τ P = σ.toRingHom.mapProjective P := by
  obtain rfl | ⟨x, rfl⟩ := eq_infinity_or_exists_affine P
  · rw [hInf, mapProjective_infinity]
  · exact (hAff x).trans (mapProjective_affine σ.toRingHom x).symm

/-- Two surjective group homomorphisms with the same kernel differ by a multiplicative
automorphism of the codomain. -/
theorem exists_mulAut_of_surjective_eq_ker {Γ G : Type*} [Group Γ] [Group G]
    (π₁ π₂ : Γ →* G) (h₁ : Function.Surjective π₁) (h₂ : Function.Surjective π₂)
    (hker : π₁.ker = π₂.ker) :
    ∃ φ : G ≃* G, ∀ γ : Γ, φ (π₁ γ) = π₂ γ := by
  let e₁ : Γ ⧸ π₁.ker ≃* G := QuotientGroup.quotientKerEquivOfSurjective π₁ h₁
  let e₂ : Γ ⧸ π₂.ker ≃* G := QuotientGroup.quotientKerEquivOfSurjective π₂ h₂
  let eK : Γ ⧸ π₁.ker ≃* Γ ⧸ π₂.ker := QuotientGroup.quotientMulEquivOfEq hker
  refine ⟨(e₁.symm.trans eK).trans e₂, fun γ ↦ ?_⟩
  have h1 : e₁ (QuotientGroup.mk γ) = π₁ γ := rfl
  have h2 : e₁.symm (π₁ γ) = QuotientGroup.mk γ := by
    rw [← h1, MulEquiv.symm_apply_apply]
  change e₂ (eK (e₁.symm (π₁ γ))) = π₂ γ
  rw [h2]
  rfl

section FiniteFieldLargeOrder

variable [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]

/-- Generalized large-order surjectivity: a subgroup `H ≤ PSL₂(F)` over a finite field of
characteristic `p ≥ 5` and cardinality `|F| ≥ 41` with no geometric orbit of size `≤ 2` and
containing ANY element `g : H` (split or nonsplit) of order `≠ p` and `> √|F| + 1` is all of
`PSL₂(F)`. -/
theorem eq_top_of_large_order (hp : 5 ≤ p) (hq : 41 ≤ Nat.card F) (H : Subgroup PSL(2, F))
    (hNoSmall : ∀ x : QuadraticLine F p, 2 < Nat.card (MulAction.orbit H x))
    {g : H} (hg : orderOf g ≠ p) (hlarge : (Nat.card F).sqrt + 1 < orderOf g) :
    H = ⊤ := by
  have hq6 : 6 ≤ (Nat.card F).sqrt := Nat.le_sqrt'.mpr (by omega)
  obtain ⟨w, hw⟩ :=
    exists_order_p_of_no_small_orbit_of_order_ge_seven H hNoSmall (g := g) (by omega)
  have hP : IsPGroup p (Subgroup.zpowers w) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hw, pow_one])
  obtain ⟨x, hx⟩ := exists_rational_fixed_of_isPGroup_subgroup H _ hP
  have hwx : w • x = x := hx ⟨w, Subgroup.mem_zpowers w⟩
  obtain ⟨u, hu⟩ := exists_psl_smul_eq_infinity x
  let H' : Subgroup PSL(2, F) := H.map (MulAut.conj u : PSL(2, F) →* PSL(2, F))
  let a : H ≃* H' := (MulAut.conj u).subgroupMap H
  let f := algebraMap F (FiniteField.Extension F p 2)
  let U : PSL(2, FiniteField.Extension F p 2) := mapProjectiveMatrix f u
  have hact (b : H) (z : QuadraticLine F p) : a b • (U • z) = U • (b • z) := by
    change mapProjectiveMatrix f (u * b.val * u⁻¹) • (U • z) =
      U • (mapProjectiveMatrix f b.val • z)
    simp [U, mul_smul]
  have horbit (z : QuadraticLine F p) :
      Nat.card (MulAction.orbit H z) = Nat.card (MulAction.orbit H' (U • z)) := by
    apply Nat.card_congr ((MulAction.toPerm U).subtypeEquiv ?_)
    intro t
    change t ∈ MulAction.orbit H z ↔ U • t ∈ MulAction.orbit H' (U • z)
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨a b, hact b z⟩
    · rintro ⟨b, hb⟩
      refine ⟨a.symm b, smul_left_cancel U ?_⟩
      exact (hact (a.symm b) z).symm.trans (by simpa only [MulEquiv.apply_symm_apply] using hb)
  have hNoSmall' (z : QuadraticLine F p) : 2 < Nat.card (MulAction.orbit H' z) := by
    have h := hNoSmall (U⁻¹ • z)
    rwa [horbit, smul_inv_smul] at h
  have hwfix' : a w • ProjectiveLine.infinity F = ProjectiveLine.infinity F := by
    change (u * w.val * u⁻¹) • ProjectiveLine.infinity F = ProjectiveLine.infinity F
    rw [← hu, mul_smul, mul_smul, inv_smul_smul]
    exact congrArg (u • ·) hwx
  have hfull : translationParameters H' = ⊤ := by
    by_contra hprop
    have hle := wild_proper_orderOf_le_sqrt_add_one hp H' ((a.orderOf_eq w).trans hw) hwfix' hprop
      (g := a g) (fun h ↦ hg ((a.orderOf_eq g).symm.trans h))
    rw [a.orderOf_eq g] at hle
    omega
  have hmover : ∃ b : H', b.val • ProjectiveLine.infinity F ≠ ProjectiveLine.infinity F := by
    by_contra! hfix
    have hfix' : ∀ b : H',
        b • f.mapProjective (ProjectiveLine.infinity F) =
          f.mapProjective (ProjectiveLine.infinity F) := fun b ↦
      (mapProjective_smul f b.val (ProjectiveLine.infinity F)).symm.trans (congrArg _ (hfix b))
    have hcard1 : Nat.card (MulAction.orbit H' (f.mapProjective (ProjectiveLine.infinity F))) = 1 :=
      Nat.card_eq_one_iff_exists.mpr
        ⟨⟨_, MulAction.mem_orbit_self _⟩, fun ⟨y, hy⟩ ↦ Subtype.ext (by
          obtain ⟨b, rfl⟩ := MulAction.mem_orbit_iff.mp hy
          exact hfix' b)⟩
    have hbig := hNoSmall' (f.mapProjective (ProjectiveLine.infinity F))
    omega
  obtain ⟨b, hb⟩ := hmover
  have htop' : H' = ⊤ := eq_top_of_translationParameters_eq_top_of_mover H' hfull b.property hb
  apply top_unique
  intro d _
  have hd : MulAut.conj u d ∈ H' := htop' ▸ Subgroup.mem_top _
  obtain ⟨c, hc, hcd⟩ := hd
  exact (MulAut.conj u).injective hcd ▸ hc

/-- Representation-level general large-order surjectivity: any representation `ρ : Γ →* SL₂(F)`
with no small geometric orbit and some word `γ : Γ` whose projective image has order `≠ p` and
`> √|F| + 1` is projectively surjective and realizes every `SL₂(F)` matrix up to sign. -/
theorem surjective_and_sign_lift_of_large_order_word {Γ : Type*} [Group Γ]
    (hp : 5 ≤ p) (hq : 41 ≤ Nat.card F) (ρ : Γ →* SL(2, F))
    (hNoSmall : ∀ x : QuadraticLine F p,
      2 < Nat.card (MulAction.orbit ((projectiveQuotient F).comp ρ).range x))
    (γ : Γ) (hnep : orderOf (projectiveQuotient F (ρ γ)) ≠ p)
    (hlarge : (Nat.card F).sqrt + 1 < orderOf (projectiveQuotient F (ρ γ))) :
    Function.Surjective ((projectiveQuotient F).comp ρ) ∧
      ∀ M : SL(2, F), ∃ w : Γ, ρ w = M ∨ ρ w = -M := by
  let π := (projectiveQuotient F).comp ρ
  let g : π.range := ⟨π γ, ⟨γ, rfl⟩⟩
  have hord : orderOf g = orderOf (projectiveQuotient F (ρ γ)) := (Subgroup.orderOf_coe g).symm
  have htop : π.range = ⊤ :=
    eq_top_of_large_order hp hq π.range hNoSmall (hord ▸ hnep) (hord ▸ hlarge)
  have hsurj : Function.Surjective π := π.range_eq_top.mp htop
  exact ⟨hsurj, exists_eq_or_neg_of_projective_surjective ρ hsurj⟩

/-- A certified large-order split-meridian package for a representation `ρ : Γ →* SL₂(F)` over a
finite field `F` of characteristic `p ≥ 5` and cardinality `≥ 41` (Paper X l.1537–1551). -/
structure LargeOrderMeridianCertificate {Γ : Type*} [Group Γ] {F : Type*} [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (ρ : Γ →* SL(2, F)) where
  /-- Characteristic lower bound `5 ≤ p`. -/
  hp : 5 ≤ p
  /-- Field cardinality lower bound `41 ≤ |F|`. -/
  hq : 41 ≤ Nat.card F
  /-- Absence of invariant points or pairs on the quadratic projective line. -/
  noSmallOrbit :
    ∀ x : QuadraticLine F p,
      2 < Nat.card (MulAction.orbit ((projectiveQuotient F).comp ρ).range x)
  /-- The split meridian word in `Γ`. -/
  meridian : Γ
  /-- The split eigenvalue `z : Fˣ` of `ρ meridian`. -/
  eigenvalue : Fˣ
  /-- A nonzero eigenvector for `ρ meridian`. -/
  eigenvector : Fin 2 → F
  /-- Nonvanishing of the chosen eigenvector. -/
  eigenvector_ne_zero : eigenvector ≠ 0
  /-- The eigenvector equation `(ρ meridian) *ᵥ v = z • v`. -/
  eigenvector_eq : (ρ meridian).val *ᵥ eigenvector = (eigenvalue : F) • eigenvector
  /-- Large-order eigenvalue-ratio test: `√|F| + 1 < orderOf (z ^ 2)`. -/
  largeRatioOrder : (Nat.card F).sqrt + 1 < orderOf (eigenvalue ^ 2)

namespace LargeOrderMeridianCertificate

variable {Γ : Type*} [Group Γ] {ρ : Γ →* SL(2, F)}

/-- A certified large-order meridian forces projective surjectivity onto `PSL₂(F)`. -/
theorem surjective (cert : LargeOrderMeridianCertificate p ρ) :
    Function.Surjective ((projectiveQuotient F).comp ρ) :=
  surjective_projective_of_large_meridian cert.hp cert.hq ρ cert.noSmallOrbit cert.meridian
    cert.eigenvalue cert.eigenvector_ne_zero cert.eigenvector_eq cert.largeRatioOrder

/-- Every matrix in `SL₂(F)` is realized up to sign by a word in `Γ`. -/
theorem sign_lift (cert : LargeOrderMeridianCertificate p ρ) (M : SL(2, F)) :
    ∃ w : Γ, ρ w = M ∨ ρ w = -M :=
  exists_eq_or_neg_of_projective_surjective ρ cert.surjective M

/-- The squared trace of the certified meridian equals `2 + z² + (z²)⁻¹`. -/
theorem meridian_trace_sq (cert : LargeOrderMeridianCertificate p ρ) :
    SL2.tr (ρ cert.meridian) ^ 2 =
      2 + ((cert.eigenvalue ^ 2 : Fˣ) : F) + (((cert.eigenvalue ^ 2)⁻¹ : Fˣ) : F) :=
  split_eigenvalue_trace_sq (ρ cert.meridian) cert.eigenvector_ne_zero cert.eigenvector_eq

/-- The projective order of the certified meridian equals `orderOf (z ^ 2)` exactly. -/
theorem meridian_projective_order (cert : LargeOrderMeridianCertificate p ρ) :
    orderOf (projectiveQuotient F (ρ cert.meridian)) = orderOf (cert.eigenvalue ^ 2) := by
  have hz : cert.eigenvalue ^ 2 ≠ 1 := by
    intro h
    have hord := cert.largeRatioOrder
    rw [h, orderOf_one] at hord
    omega
  exact split_eigenvalue_projective_order_eq (ρ cert.meridian) cert.eigenvector_ne_zero
    cert.eigenvector_eq hz

/-- The eigenvalue-ratio order divides the projective order and strictly exceeds `√|F| + 1`. -/
theorem meridian_order_div_and_gt (cert : LargeOrderMeridianCertificate p ρ) :
    orderOf (cert.eigenvalue ^ 2) ∣ orderOf (projectiveQuotient F (ρ cert.meridian)) ∧
      (Nat.card F).sqrt + 1 < orderOf (projectiveQuotient F (ρ cert.meridian)) :=
  ⟨orderOf_sq_dvd_projective_order (ρ cert.meridian) cert.eigenvector_ne_zero cert.eigenvector_eq,
   cert.meridian_projective_order ▸ cert.largeRatioOrder⟩

end LargeOrderMeridianCertificate

/-- Complete projective semilinear conjugacy data extracted from an abstract automorphism
`φ : PSL₂(F) ≃* PSL₂(F)` via `ProjectiveSylowLines`, `ProjectiveFrames`, and
`ProjectiveNormalizer`. -/
structure ProjectiveAutSemilinearData {F : Type*} [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (φ : PSL(2, F) ≃* PSL(2, F)) where
  /-- Permutation of `ℙ¹(F)` induced by the Sylow conjugation action of `φ`. -/
  sylowPerm : Equiv.Perm (ℙ F (Fin 2 → F))
  /-- Equivariance of `sylowPerm` with respect to `φ`. -/
  sylowPerm_equivariant : ∀ (g : PSL(2, F)) (P : ℙ F (Fin 2 → F)),
    sylowPerm (g • P) = φ g • sylowPerm P
  /-- Invertible `GL₂(F)` frame matrix normalizing `[0:1]`, `[1:1]`, and `[1:0]`. -/
  frameMatrix : GL (Fin 2) F
  /-- The normalized permutation fixes `[0:1]`. -/
  normalized_zero : (sylowPerm.trans (MulAction.toPerm frameMatrix)) (affinePoint 0) =
    affinePoint 0
  /-- The normalized permutation fixes `[1:1]`. -/
  normalized_one : (sylowPerm.trans (MulAction.toPerm frameMatrix)) (affinePoint 1) =
    affinePoint 1
  /-- The normalized permutation fixes `[1:0]`. -/
  normalized_infinity :
    (sylowPerm.trans (MulAction.toPerm frameMatrix)) (ProjectiveLine.infinity F) =
      ProjectiveLine.infinity F
  /-- Field automorphism governing the normalized permutation on the affine chart. -/
  fieldAut : F ≃+* F
  /-- Agreement of the normalized permutation with `fieldAut` on the affine chart. -/
  normalized_eq_fieldAut :
    ∀ x : F, (sylowPerm.trans (MulAction.toPerm frameMatrix)) (affinePoint x) =
      affinePoint (fieldAut x)
  /-- Uniform Frobenius exponent representing `fieldAut`. -/
  frobExp : ℕ
  /-- `fieldAut` acts as `x ↦ x ^ (p ^ frobExp)` everywhere on `F`. -/
  fieldAut_eq_frobenius : ∀ x : F, fieldAut x = x ^ (p ^ frobExp)
  /-- The `PGL₂(F)` conjugator `c = (mk frameMatrix)⁻¹`. -/
  pglConjugator : PGL(2, F)
  /-- Projective semilinear conjugacy formula in `PGL₂(F)`. -/
  toPGL_eq : ∀ g : PSL(2, F),
    ProjectiveSpecialLinearGroup.toPGL (φ g) =
      pglConjugator *
        ProjGenLinGroup.map fieldAut.toRingHom (ProjectiveSpecialLinearGroup.toPGL g) *
        pglConjugator⁻¹

/-- Construct the full `ProjectiveAutSemilinearData` for any abstract automorphism
`φ : PSL₂(F) ≃* PSL₂(F)` over a finite field of characteristic `p`. -/
def ProjectiveAutSemilinearData.ofMulAut (p : ℕ) [Fact p.Prime] [CharP F p]
    (φ : PSL(2, F) ≃* PSL(2, F)) : ProjectiveAutSemilinearData p φ := by
  have hperm := exists_equivariant_projectivePermutation (F := F) p φ
  let τ : Equiv.Perm (ℙ F (Fin 2 → F)) := hperm.choose
  have hτ : ∀ (g : PSL(2, F)) (P : ℙ F (Fin 2 → F)), τ (g • P) = φ g • τ P := hperm.choose_spec
  have hframe := exists_normalizing_frame τ (fun g ↦ ⟨φ g, hτ g⟩)
  let C : GL (Fin 2) F := hframe.choose
  have hC := hframe.choose_spec
  let ν : Equiv.Perm (ℙ F (Fin 2 → F)) := τ.trans (MulAction.toPerm C)
  have h0 : ν (affinePoint 0) = affinePoint 0 := hC.1
  have h1 : ν (affinePoint 1) = affinePoint 1 := hC.2.1
  have hInf : ν (ProjectiveLine.infinity F) = ProjectiveLine.infinity F := hC.2.2.1
  have hnorm : ∀ g : PSL(2, F), ∃ g' : PSL(2, F), ∀ P : ℙ F (Fin 2 → F), ν (g • P) = g' • ν P :=
    hC.2.2.2
  have hfe := exists_fieldEquiv ν hInf h0 h1 hnorm
  let σ : F ≃+* F := hfe.choose
  have hσ : ∀ x : F, ν (affinePoint x) = affinePoint (σ x) := hfe.choose_spec
  have hfrob := exists_frobenius_power p σ
  let n : ℕ := hfrob.choose
  have hn : ∀ x : F, σ x = x ^ (p ^ n) := hfrob.choose_spec
  have hchart : ∀ P : ℙ F (Fin 2 → F), ν P = σ.toRingHom.mapProjective P :=
    eq_mapProjective_of_affine_chart ν σ hInf hσ
  refine
    { sylowPerm := τ
      sylowPerm_equivariant := hτ
      frameMatrix := C
      normalized_zero := h0
      normalized_one := h1
      normalized_infinity := hInf
      fieldAut := σ
      normalized_eq_fieldAut := hσ
      frobExp := n
      fieldAut_eq_frobenius := hn
      pglConjugator := (ProjGenLinGroup.mk C)⁻¹
      toPGL_eq := fun x ↦ ?_ }
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective (φ (QuotientGroup.mk g))
  have hact (P : ℙ F (Fin 2 → F)) :
      ν ((g : PSL(2, F)) • P) = (conjugateSL C g' : PSL(2, F)) • ν P := by
    change C • τ ((g : PSL(2, F)) • P) = (conjugateSL C g' : PSL(2, F)) • (C • τ P)
    rw [hτ, ← hg', conjugateSL_smul_point]
  have hmat : (conjugateSL C g' : PSL(2, F)) =
      (SpecialLinearGroup.map σ.toRingHom g : PSL(2, F)) := by
    apply eq_of_smul_eq_smul (α := ℙ F (Fin 2 → F))
    intro Q
    obtain ⟨P, rfl⟩ := ν.surjective Q
    rw [← hact, hchart, hchart, mapProjective_smul]
    rfl
  have he := congrArg (ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := F)) hmat
  change ProjGenLinGroup.mk (SpecialLinearGroup.toGL (conjugateSL C g')) =
    ProjGenLinGroup.mk (SpecialLinearGroup.toGL (SpecialLinearGroup.map σ.toRingHom g)) at he
  have hGL : SpecialLinearGroup.toGL (SpecialLinearGroup.map σ.toRingHom g) =
      GeneralLinearGroup.map σ.toRingHom (SpecialLinearGroup.toGL g) := Units.ext rfl
  rw [conjugateSL_toGL, map_mul, map_mul, map_inv, hGL] at he
  change ProjectiveSpecialLinearGroup.toPGL (φ (QuotientGroup.mk g)) = _
  rw [← hg', ProjectiveSpecialLinearGroup.toPGL_mk, ProjectiveSpecialLinearGroup.toPGL_mk,
    ProjGenLinGroup.map_mk, ← he, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
    ← mul_assoc, inv_mul_cancel, one_mul]

end FiniteFieldLargeOrder

end LargeOrderAndNormalizer

/-! ### 4. Semilinear Traces, Finite Traces & `SL₂` Trace Finiteness -/

section SemilinearTraceAndFiniteness

open ExoticS4.Characters.ProjectiveLine ExoticS4.Characters.SL2
  ExoticS4.Characters.TranscendentalDensity

/-- The `R`-subalgebra of `A` generated by all ordinary traces `SL2.tr (ρ g)` of a representation
`ρ : G →* SL₂(A)`. -/
def traceSubalgebra (R : Type*) [CommRing R] {A G : Type*} [CommRing A] [Algebra R A] [Group G]
    (ρ : G →* SL(2, A)) : Subalgebra R A :=
  Algebra.adjoin R (Set.range fun g ↦ SL2.tr (ρ g))

/-- For any finitely generated group `G`, the trace subalgebra of `ρ : G →* SL₂(A)` is finitely
generated over any commutative base `R` (`FiniteTrace.fg_trace_adjoin`). -/
theorem traceSubalgebra_fg (R : Type*) [CommRing R] {A G : Type*} [CommRing A] [Algebra R A]
    [Group G] [Group.FG G] (ρ : G →* SL(2, A)) :
    (traceSubalgebra R ρ).FG :=
  fg_trace_adjoin ρ

/-- For a free pair `ρ : FreeGroup (Fin 2) →* SL₂(A)`, the trace subalgebra is generated by the
three traces `tr (ρ a)`, `tr (ρ b)`, and `tr (ρ (a * b))` (`FiniteTrace.tr_mem_of_free_pair`). -/
theorem traceSubalgebra_free_pair_eq (R : Type*) [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] (ρ : FreeGroup (Fin 2) →* SL(2, A)) :
    traceSubalgebra R ρ =
      Algebra.adjoin R
        ({SL2.tr (ρ (FreeGroup.of 0)), SL2.tr (ρ (FreeGroup.of 1)),
          SL2.tr (ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1))} : Set A) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨w, rfl⟩
    refine tr_mem_of_free_pair _ ρ
      (Algebra.subset_adjoin (by simp))
      (Algebra.subset_adjoin (by simp))
      (Algebra.subset_adjoin (by simp)) w
  · refine Algebra.adjoin_le ?_
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact Algebra.subset_adjoin ⟨FreeGroup.of 0, rfl⟩
    · exact Algebra.subset_adjoin ⟨FreeGroup.of 1, rfl⟩
    · exact Algebra.subset_adjoin ⟨FreeGroup.of 0 * FreeGroup.of 1, by dsimp; rw [map_mul]⟩

/-- If a subalgebra `S : Subalgebra R A` contains the traces of all duplicate-free words in a
monoid generating set `s` of `G`, then `traceSubalgebra R ρ ≤ S`. -/
theorem traceSubalgebra_le_of_nodup_generators {R A G : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Group G] (ρ : G →* SL(2, A)) (S : Subalgebra R A)
    {s : Set G} (hs : Submonoid.closure s = ⊤)
    (hnodup : ∀ l : List s, l.Nodup → SL2.tr (ρ (l.map Subtype.val).prod) ∈ S) :
    traceSubalgebra R ρ ≤ S := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨u, rfl⟩
  have hmem : u ∈ Submonoid.closure s := hs ▸ Submonoid.mem_top u
  have hword : ∃ l : List s, (l.map Subtype.val).prod = u := by
    induction hmem using Submonoid.closure_induction with
    | mem x hx => exact ⟨[⟨x, hx⟩], by simp⟩
    | one => exact ⟨[], rfl⟩
    | mul _ _ _ _ hx hy =>
      obtain ⟨l, rfl⟩ := hx
      obtain ⟨m, rfl⟩ := hy
      exact ⟨l ++ m, by simp⟩
  obtain ⟨l, rfl⟩ := hword
  have h1 := trace_word_mem (fun i : s ↦ ρ i.val) S
    (fun m hm ↦ by
      have := hnodup m hm
      rwa [MonoidHom.map_list_prod, List.map_map] at this) l
  dsimp only
  rw [MonoidHom.map_list_prod, List.map_map]
  exact h1

/-- From `ProjectiveAutSemilinearData p φ`, the automorphism `φ : PSL₂(F) ≃* PSL₂(F)` acts on
squared traces of determinant-one lifts by the uniform Frobenius power `p ^ data.frobExp`. -/
theorem sq_trace_frobenius_of_semilinearData {F : Type*} [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p] {φ : PSL(2, F) ≃* PSL(2, F)}
    (data : ProjectiveAutSemilinearData p φ) (g g' : SL(2, F))
    (h : φ (projectiveQuotient F g) = projectiveQuotient F g') :
    SL2.tr g' ^ 2 = (SL2.tr g ^ 2) ^ (p ^ data.frobExp) := by
  obtain ⟨C, hC⟩ := ProjGenLinGroup.mk_surjective data.pglConjugator
  have htoPGL := data.toPGL_eq (projectiveQuotient F g)
  rw [h, ← hC] at htoPGL
  have hsq : g'.val.trace ^ 2 = data.fieldAut.toRingHom (g.val.trace ^ 2) :=
    sq_trace_of_projective_semilinear data.fieldAut.toRingHom C htoPGL
  exact hsq.trans (data.fieldAut_eq_frobenius (g.val.trace ^ 2))

/-- Any abstract automorphism `φ : PSL₂(F) ≃* PSL₂(F)` acts on squared traces of determinant-one
lifts by a single power of Frobenius (`ProjectiveSylowLines` + `ProjectiveFrames` +
`ProjectiveNormalizer` + `ProjectiveSemilinearTrace`). -/
theorem exists_frobenius_sq_trace_of_mulAut {F : Type*} [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (φ : PSL(2, F) ≃* PSL(2, F)) :
    ∃ e : ℕ, ∀ g g' : SL(2, F),
      φ (projectiveQuotient F g) = projectiveQuotient F g' →
        SL2.tr g' ^ 2 = (SL2.tr g ^ 2) ^ (p ^ e) := by
  let data := ProjectiveAutSemilinearData.ofMulAut p φ
  exact aut_PSL2_sq_trace_of_semilinear p φ data.pglConjugator data.fieldAut data.toPGL_eq

/-- If two representations `ρ₁, ρ₂ : Γ →* SL₂(F)` over a finite field of characteristic `p` are
both projectively surjective and share the same projective kernel, then their squared traces are
related everywhere on `Γ` by a single uniform power of Frobenius. -/
theorem sq_trace_frobenius_of_surjective_eq_ker {Γ F : Type*} [Group Γ] [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (ρ₁ ρ₂ : Γ →* SL(2, F))
    (h₁ : Function.Surjective ((projectiveQuotient F).comp ρ₁))
    (h₂ : Function.Surjective ((projectiveQuotient F).comp ρ₂))
    (hker : ((projectiveQuotient F).comp ρ₁).ker = ((projectiveQuotient F).comp ρ₂).ker) :
    ∃ e : ℕ, ∀ γ : Γ, SL2.tr (ρ₂ γ) ^ 2 = (SL2.tr (ρ₁ γ) ^ 2) ^ (p ^ e) := by
  obtain ⟨φ, hφ⟩ := exists_mulAut_of_surjective_eq_ker
    ((projectiveQuotient F).comp ρ₁) ((projectiveQuotient F).comp ρ₂) h₁ h₂ hker
  obtain ⟨e, he⟩ := exists_frobenius_sq_trace_of_mulAut p φ
  exact ⟨e, fun γ ↦ he (ρ₁ γ) (ρ₂ γ) (hφ γ)⟩

/-- Goursat kernel-separation criterion (Paper X l.1553–1555): if two projectively surjective
representations `ρ₁, ρ₂ : Γ →* SL₂(F)` fail to have Frobenius-conjugate squared traces for any
uniform exponent `e : ℕ`, then their projective kernels are distinct. -/
theorem projective_ker_ne_of_not_frobenius_sq_trace {Γ F : Type*} [Group Γ] [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (ρ₁ ρ₂ : Γ →* SL(2, F))
    (h₁ : Function.Surjective ((projectiveQuotient F).comp ρ₁))
    (h₂ : Function.Surjective ((projectiveQuotient F).comp ρ₂))
    (hnot : ¬ ∃ e : ℕ, ∀ γ : Γ, SL2.tr (ρ₂ γ) ^ 2 = (SL2.tr (ρ₁ γ) ^ 2) ^ (p ^ e)) :
    ((projectiveQuotient F).comp ρ₁).ker ≠ ((projectiveQuotient F).comp ρ₂).ker :=
  fun hker ↦ hnot (sq_trace_frobenius_of_surjective_eq_ker p ρ₁ ρ₂ h₁ h₂ hker)

/-- Under a projective semilinear conjugacy `(C, σ)` intertwining `ρ₁, ρ₂ : Γ →* SL₂(F)`, the
squared-trace range of `ρ₂` is the `σ`-image of the squared-trace range of `ρ₁`. -/
theorem sq_trace_range_eq_image_of_semilinear {Γ F : Type*} [Group Γ] [Field F]
    (σ : F →+* F) (C : GL (Fin 2) F) (ρ₁ ρ₂ : Γ →* SL(2, F))
    (h : ∀ γ : Γ, SpecialLinearGroup.toPGL (ρ₂ γ) =
      ProjGenLinGroup.mk C *
        ProjGenLinGroup.map σ (SpecialLinearGroup.toPGL (ρ₁ γ)) *
        (ProjGenLinGroup.mk C)⁻¹) :
    Set.range (fun γ ↦ SL2.tr (ρ₂ γ) ^ 2) = σ '' Set.range (fun γ ↦ SL2.tr (ρ₁ γ) ^ 2) := by
  ext x
  constructor
  · rintro ⟨γ, rfl⟩
    exact ⟨SL2.tr (ρ₁ γ) ^ 2, ⟨γ, rfl⟩, (sq_trace_of_projective_semilinear σ C (h γ)).symm⟩
  · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
    exact ⟨γ, sq_trace_of_projective_semilinear σ C (h γ)⟩

/-- If `ρ₁, ρ₂ : Γ →* SL₂(F)` are projectively surjective over a finite field of characteristic
`p` with equal projective kernels, then every squared trace `SL2.tr (ρ₂ γ) ^ 2` lies in the
`ZMod p`-subalgebra generated by the squared traces of `ρ₁`. -/
theorem sq_trace_mem_adjoin_of_surjective_eq_ker {Γ F : Type*} [Group Γ] [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (ρ₁ ρ₂ : Γ →* SL(2, F))
    (h₁ : Function.Surjective ((projectiveQuotient F).comp ρ₁))
    (h₂ : Function.Surjective ((projectiveQuotient F).comp ρ₂))
    (hker : ((projectiveQuotient F).comp ρ₁).ker = ((projectiveQuotient F).comp ρ₂).ker) :
    letI : Algebra (ZMod p) F := ZMod.algebra F p
    ∀ γ : Γ, SL2.tr (ρ₂ γ) ^ 2 ∈
      Algebra.adjoin (ZMod p) (Set.range fun δ : Γ ↦ SL2.tr (ρ₁ δ) ^ 2) := by
  let : Algebra (ZMod p) F := ZMod.algebra F p
  obtain ⟨e, he⟩ := sq_trace_frobenius_of_surjective_eq_ker p ρ₁ ρ₂ h₁ h₂ hker
  intro γ
  rw [he γ]
  exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self γ)) (p ^ e)

/-- A subgroup `G ≤ SL₂(K)` has no invariant line in `K²` if and only if its projective action
has no global fixed point on `ℙ¹(K)`. -/
theorem no_invariant_line_iff_no_fixed_point {K : Type*} [Field K] (G : Subgroup SL(2, K)) :
    (¬ ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : K, g.val *ᵥ v = c • v) ↔
      (∀ x : ℙ K (Fin 2 → K), ∃ g ∈ G, projectiveQuotient K g • x ≠ x) := by
  constructor
  · intro hline x
    induction x using Projectivization.ind with
    | _ v hv =>
      by_contra! hfix
      refine hline ⟨v, hv, fun g hg ↦ ?_⟩
      exact (smul_mk_eq_iff g hv).mp (hfix g hg)
  · rintro hnofix ⟨v, hv, hinv⟩
    obtain ⟨g, hg, hne⟩ := hnofix (mk K v hv)
    exact hne ((smul_mk_eq_iff g hv).mpr (hinv g hg))

/-- Any representation `ρ : Γ →* SL₂(F)` whose projective image is surjective onto `PSL₂(F)` has
no invariant line after base change along any field homomorphism `f : F →+* K`. -/
theorem no_invariant_line_baseChange_of_projective_surjective {Γ F K : Type*} [Group Γ]
    [Field F] [Field K] (f : F →+* K) (ρ : Γ →* SL(2, F))
    (hsurj : Function.Surjective ((projectiveQuotient F).comp ρ)) :
    ¬ ∃ v : Fin 2 → K, v ≠ 0 ∧
      ∀ g ∈ ((SpecialLinearGroup.map f).comp ρ).range, ∃ c : K, g.val *ᵥ v = c • v := by
  rw [no_invariant_line_iff_no_fixed_point]
  obtain ⟨w₁, hw₁⟩ := exists_eq_or_neg_of_projective_surjective ρ hsurj
    (SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : F))
  obtain ⟨w₂, hw₂⟩ := exists_eq_or_neg_of_projective_surjective ρ hsurj
    (SpecialLinearGroup.transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (1 : F))
  have hnegQuot : ∀ m : SL(2, K), projectiveQuotient K (-m) = projectiveQuotient K m := by
    intro m
    apply (QuotientGroup.mk'_eq_mk' (Subgroup.center SL(2, K))).mpr
    refine ⟨-1, SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mpr (Or.inr rfl), ?_⟩
    simp
  have hmapTrans :
      SpecialLinearGroup.map f
          (SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : F)) =
        SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.transvection_coe]
  have hmap₁ :
      projectiveQuotient K (SpecialLinearGroup.map f (ρ w₁)) =
        translation K (Multiplicative.ofAdd (1 : K)) := by
    rcases hw₁ with h | h
    · rw [h, hmapTrans]
      simp [translation, SpecialLinearGroup.transvectionHom_apply]
    · rw [h]
      have hneg : SpecialLinearGroup.map f
          (-SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : F)) =
          -(SpecialLinearGroup.map f
            (SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 : F))) := by
        ext i j; simp
      rw [hneg, hnegQuot, hmapTrans]
      simp [translation, SpecialLinearGroup.transvectionHom_apply]
  have hmap₂ : (SpecialLinearGroup.map f (ρ w₂)) 1 0 ≠ 0 := by
    rcases hw₂ with h | h
    · rw [h]
      simp
    · rw [h]
      simp
  intro x
  by_cases hx : x = infinity K
  · refine ⟨SpecialLinearGroup.map f (ρ w₂), ⟨w₂, rfl⟩, ?_⟩
    rw [hx]
    exact fun h ↦ hmap₂ ((smul_infinity_eq_iff _).mp h)
  · refine ⟨SpecialLinearGroup.map f (ρ w₁), ⟨w₁, rfl⟩, ?_⟩
    rw [hmap₁]
    exact fun h ↦ hx ((translation_smul_eq_iff one_ne_zero x).mp h)

/-- Over an algebraically closed field `K`, a subgroup `G ≤ SL₂(K)` with no global fixed point on
`ℙ¹(K)` and finitely many trace values is finite, and so is its projective image in `PSL₂(K)`. -/
theorem finite_of_no_fixed_point_and_finite_trace {K : Type*} [Field K] [IsAlgClosed K]
    (G : Subgroup SL(2, K))
    (hnofix : ∀ x : ℙ K (Fin 2 → K), ∃ g ∈ G, projectiveQuotient K g • x ≠ x)
    (htr : (Set.range fun g : G ↦ SL2.tr g.val).Finite) :
    Finite G ∧ Finite (G.map (projectiveQuotient K)) := by
  have hfin : Finite G :=
    finite_of_finite_trace G ((no_invariant_line_iff_no_fixed_point G).mpr hnofix) htr
  let φ : G → G.map (projectiveQuotient K) :=
    fun g ↦ ⟨projectiveQuotient K g.val, ⟨g.val, g.property, rfl⟩⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨_, ⟨g, hg, rfl⟩⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  exact ⟨hfin, Finite.of_surjective φ hsurj⟩

/-- If an irreducible free-pair representation `ρ : FreeGroup (Fin 2) →* SL₂(K)` over an
algebraically closed field `K` has its three generating traces in a finite subalgebra `S`, then
its image `ρ.range` is finite. -/
theorem finite_range_of_free_pair_finite_subalgebra {R K : Type*} [CommRing R] [Field K]
    [Algebra R K] [IsAlgClosed K] (ρ : FreeGroup (Fin 2) →* SL(2, K))
    (hnofix : ∀ x : ℙ K (Fin 2 → K), ∃ g ∈ ρ.range, projectiveQuotient K g • x ≠ x)
    (S : Subalgebra R K) [Finite S]
    (ha : SL2.tr (ρ (FreeGroup.of 0)) ∈ S) (hb : SL2.tr (ρ (FreeGroup.of 1)) ∈ S)
    (hab : SL2.tr (ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1)) ∈ S) :
    Finite ρ.range := by
  have hsub : Set.range (fun g : ρ.range ↦ SL2.tr g.val) ⊆ (S : Set K) := by
    rintro _ ⟨⟨_, ⟨w, rfl⟩⟩, rfl⟩
    exact tr_mem_of_free_pair S ρ ha hb hab w
  have hfin : (Set.range fun g : ρ.range ↦ SL2.tr g.val).Finite :=
    (Set.toFinite (S : Set K)).subset hsub
  exact (finite_of_no_fixed_point_and_finite_trace ρ.range hnofix hfin).1

/-- In prime characteristic `p`, an irreducible representation `ρ : G →* SL₂(K)` of a finitely
generated group into an algebraically closed field `K` whose traces are all integral over
`ZMod p` has finite image (`FiniteTrace.fg_trace_adjoin` + `SL2TraceFiniteness`). -/
theorem finite_range_of_fg_integral_charP {G K : Type*} [Group G] [Group.FG G] [Field K]
    [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (ρ : G →* SL(2, K))
    (hnofix : ∀ x : ℙ K (Fin 2 → K), ∃ g ∈ ρ.range, projectiveQuotient K g • x ≠ x)
    (hint : letI : Algebra (ZMod p) K := ZMod.algebra K p
      ∀ g : G, IsIntegral (ZMod p) (SL2.tr (ρ g))) :
    Finite ρ.range := by
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have hfg : (traceSubalgebra (ZMod p) ρ).FG := traceSubalgebra_fg (ZMod p) ρ
  obtain ⟨s, hsfin, hseq⟩ := Subalgebra.fg_def.mp hfg
  have hle : traceSubalgebra (ZMod p) ρ ≤ integralClosure (ZMod p) K := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨g, rfl⟩
    exact hint g
  have hsint : ∀ x ∈ s, IsIntegral (ZMod p) x := fun x hx ↦
    hle (hseq ▸ Algebra.subset_adjoin hx)
  have hmod : Module.Finite (ZMod p) (traceSubalgebra (ZMod p) ρ) := by
    rw [← hseq]
    exact Algebra.finite_adjoin_of_finite_of_isIntegral hsfin hsint
  have hfinS : Finite (traceSubalgebra (ZMod p) ρ) := Module.finite_of_finite (ZMod p)
  have hsub : Set.range (fun g : ρ.range ↦ SL2.tr g.val) ⊆
      (traceSubalgebra (ZMod p) ρ : Set K) := by
    rintro _ ⟨⟨_, ⟨w, rfl⟩⟩, rfl⟩
    exact Algebra.subset_adjoin ⟨w, rfl⟩
  have htrFin : (Set.range fun g : ρ.range ↦ SL2.tr g.val).Finite :=
    (Set.toFinite (traceSubalgebra (ZMod p) ρ : Set K)).subset hsub
  exact (finite_of_no_fixed_point_and_finite_trace ρ.range hnofix htrFin).1

/-- For a free pair `ρ : FreeGroup (Fin 2) →* SL₂(K)` over an algebraically closed field of
characteristic `p`, integrality of just the three generating traces `tr(ρ a)`, `tr(ρ b)`,
`tr(ρ(ab))` over `ZMod p` together with irreducibility forces `ρ.range` to be finite. -/
theorem finite_range_of_free_pair_integral_charP {K : Type*} [Field K] [IsAlgClosed K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (ρ : FreeGroup (Fin 2) →* SL(2, K))
    (hnofix : ∀ x : ℙ K (Fin 2 → K), ∃ g ∈ ρ.range, projectiveQuotient K g • x ≠ x)
    (ha : letI : Algebra (ZMod p) K := ZMod.algebra K p
      IsIntegral (ZMod p) (SL2.tr (ρ (FreeGroup.of 0))))
    (hb : letI : Algebra (ZMod p) K := ZMod.algebra K p
      IsIntegral (ZMod p) (SL2.tr (ρ (FreeGroup.of 1))))
    (hab : letI : Algebra (ZMod p) K := ZMod.algebra K p
      IsIntegral (ZMod p) (SL2.tr (ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1)))) :
    Finite ρ.range := by
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  let S := Algebra.adjoin (ZMod p)
    ({SL2.tr (ρ (FreeGroup.of 0)), SL2.tr (ρ (FreeGroup.of 1)),
      SL2.tr (ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1))} : Set K)
  have hsfin : ({SL2.tr (ρ (FreeGroup.of 0)), SL2.tr (ρ (FreeGroup.of 1)),
      SL2.tr (ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1))} : Set K).Finite := by
    simp
  have hsint : ∀ x ∈ ({SL2.tr (ρ (FreeGroup.of 0)), SL2.tr (ρ (FreeGroup.of 1)),
      SL2.tr (ρ (FreeGroup.of 0) * ρ (FreeGroup.of 1))} : Set K), IsIntegral (ZMod p) x := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hab
  have hmod : Module.Finite (ZMod p) S := Algebra.finite_adjoin_of_finite_of_isIntegral hsfin hsint
  have hfinS : Finite S := Module.finite_of_finite (ZMod p)
  exact finite_range_of_free_pair_finite_subalgebra ρ hnofix S
    (Algebra.subset_adjoin (by simp))
    (Algebra.subset_adjoin (by simp))
    (Algebra.subset_adjoin (by simp))

/-- Bundled semilinear trace, finitely generated trace-algebra, and `SL₂` trace-finiteness package
for a finitely generated group representation `ρ : Γ →* SL₂(F)` and a base change `f : F →+* K`
into an algebraically closed field `K`. -/
structure SemilinearTraceFinitenessPackage {Γ F K : Type*} [Group Γ] [Group.FG Γ]
    [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    [Field K] [IsAlgClosed K] (f : F →+* K) (ρ : Γ →* SL(2, F)) where
  /-- The trace subalgebra of `ρ` over `ZMod p` is finitely generated. -/
  traceSubalgebra_fg :
    letI : Algebra (ZMod p) F := ZMod.algebra F p
    (traceSubalgebra (ZMod p) ρ).FG
  /-- Every abstract automorphism of `PSL₂(F)` acts on squared traces by a single Frobenius power.
  -/
  aut_sq_trace_frobenius :
    ∀ φ : PSL(2, F) ≃* PSL(2, F),
      ∃ e : ℕ, ∀ g g' : SL(2, F),
        φ (projectiveQuotient F g) = projectiveQuotient F g' →
          SL2.tr g' ^ 2 = (SL2.tr g ^ 2) ^ (p ^ e)
  /-- If `ρ` is projectively surjective onto `PSL₂(F)`, its base change to `K` has no invariant
  line in `K²` and has finite image in `SL₂(K)`. -/
  baseChange_irred_and_finite :
    Function.Surjective ((projectiveQuotient F).comp ρ) →
      (¬ ∃ v : Fin 2 → K, v ≠ 0 ∧
        ∀ g ∈ ((SpecialLinearGroup.map f).comp ρ).range, ∃ c : K, g.val *ᵥ v = c • v) ∧
        Finite ((SpecialLinearGroup.map f).comp ρ).range

/-- Construct the bundled `SemilinearTraceFinitenessPackage` for any finitely generated group
representation `ρ : Γ →* SL₂(F)` and field embedding `f : F →+* K` into an algebraically closed
field `K`. -/
theorem SemilinearTraceFinitenessPackage.ofRep {Γ F K : Type*} [Group Γ] [Group.FG Γ]
    [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    [Field K] [IsAlgClosed K] (f : F →+* K) (ρ : Γ →* SL(2, F)) :
    SemilinearTraceFinitenessPackage p f ρ where
  traceSubalgebra_fg := by
    let : Algebra (ZMod p) F := ZMod.algebra F p
    exact fg_trace_adjoin ρ
  aut_sq_trace_frobenius := fun φ ↦ exists_frobenius_sq_trace_of_mulAut p φ
  baseChange_irred_and_finite := fun hsurj ↦ by
    have hline := no_invariant_line_baseChange_of_projective_surjective f ρ hsurj
    have htrFin :
        (Set.range fun g : ((SpecialLinearGroup.map f).comp ρ).range ↦ SL2.tr g.val).Finite := by
      have hsub :
          Set.range (fun g : ((SpecialLinearGroup.map f).comp ρ).range ↦ SL2.tr g.val) ⊆
            Set.range f := by
        rintro _ ⟨⟨_, ⟨γ, rfl⟩⟩, rfl⟩
        exact ⟨SL2.tr (ρ γ), by
          change f ((ρ γ).val.trace) = (SpecialLinearGroup.map f (ρ γ)).val.trace
          exact AddMonoidHom.map_trace f (ρ γ).val⟩
      exact (Set.finite_range f).subset hsub
    exact ⟨hline, finite_of_finite_trace _ hline htrFin⟩

end SemilinearTraceAndFiniteness

/-! ### 5. Master Projective Sylow–Orbit & `SL₂` Trace Finiteness Assembly -/

section MasterAssembly

open ExoticS4.Characters.ProjectiveLine ExoticS4.Characters.ProjectiveNormalizer
  ExoticS4.Characters.SL2

/-- Complete subgroup classification trichotomy for a subgroup `H ≤ PSL₂(F)` over a finite field
of characteristic `p ≥ 5` and cardinality `|F| ≥ 41` with no small geometric orbit (`> 2`). -/
theorem projective_subgroup_trichotomy {F : Type*} [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] [CharP F p] (hp : 5 ≤ p) (hq : 41 ≤ Nat.card F)
    (H : Subgroup PSL(2, F))
    (hNoSmall : ∀ x : QuadraticLine F p, 2 < Nat.card (MulAction.orbit H x)) :
    H = ⊤ ∨
      ((∀ g : H, orderOf g ≠ p) ∧ ∀ g : H, orderOf g ≤ 6) ∨
      ((∃ w : H, orderOf w = p) ∧ ∀ g : H, orderOf g ≠ p → orderOf g ≤ (Nat.card F).sqrt + 1) := by
  by_cases htop : H = ⊤
  · exact Or.inl htop
  · by_cases hwild : ∃ w : H, orderOf w = p
    · refine Or.inr (Or.inr ⟨hwild, fun g hg ↦ ?_⟩)
      by_contra! hlarge
      exact htop (eq_top_of_large_order hp hq H hNoSmall hg hlarge)
    · push Not at hwild
      exact Or.inr (Or.inl ⟨hwild, tame_orderOf_le_six_of_no_small_orbit H hwild hNoSmall⟩)

/-- Master subgroup classification assembly combining Section 1 (`ProjectiveLineStabilizerPackage`),
Section 2 (`ProjectiveSylowOrbitPackage`), and the large-order trichotomy (Section 3) for any
subgroup `H ≤ PSL₂(F)`. -/
structure ProjectiveSubgroupClassificationMaster {F : Type*} [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (H : Subgroup PSL(2, F)) where
  /-- Characteristic lower bound `5 ≤ p`. -/
  hp : 5 ≤ p
  /-- Field cardinality lower bound `41 ≤ |F|`. -/
  hq : 41 ≤ Nat.card F
  /-- Stabilizer, translation-parameter, and multiplier-subfield package at infinity. -/
  stabilizerPkg : ProjectiveLineStabilizerPackage p H
  /-- Global Burnside, Sylow-line, wild-orbit, and tame/wild stabilizer package. -/
  sylowOrbitPkg : ProjectiveSylowOrbitPackage p H
  /-- Trichotomy under absence of geometric orbits of size `≤ 2`. -/
  trichotomy :
    (∀ x : QuadraticLine F p, 2 < Nat.card (MulAction.orbit H x)) →
      H = ⊤ ∨
        ((∀ g : H, orderOf g ≠ p) ∧ ∀ g : H, orderOf g ≤ 6) ∨
        ((∃ w : H, orderOf w = p) ∧
          ∀ g : H, orderOf g ≠ p → orderOf g ≤ (Nat.card F).sqrt + 1)
  /-- Large-order surjectivity criterion for arbitrary elements of order `≠ p`. -/
  eq_top_of_large :
    (∀ x : QuadraticLine F p, 2 < Nat.card (MulAction.orbit H x)) →
      ∀ g : H, orderOf g ≠ p → (Nat.card F).sqrt + 1 < orderOf g → H = ⊤

/-- Construct `ProjectiveSubgroupClassificationMaster` for any subgroup `H ≤ PSL₂(F)` with
`5 ≤ p` and `41 ≤ |F|`. -/
theorem ProjectiveSubgroupClassificationMaster.ofSubgroup {F : Type*} [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] (hp : 5 ≤ p) (hq : 41 ≤ Nat.card F)
    (H : Subgroup PSL(2, F)) : ProjectiveSubgroupClassificationMaster p H where
  hp := hp
  hq := hq
  stabilizerPkg := ProjectiveLineStabilizerPackage.ofSubgroup p H
  sylowOrbitPkg := ProjectiveSylowOrbitPackage.ofSubgroup p H
  trichotomy := fun hNoSmall ↦ projective_subgroup_trichotomy hp hq H hNoSmall
  eq_top_of_large := fun hNoSmall _ hg hlarge ↦
    eq_top_of_large_order hp hq H hNoSmall hg hlarge

/-- Master assembly for a single finitely generated group representation `ρ : Γ →* SL₂(F)`
certified projectively surjective via a `LargeOrderMeridianCertificate`, together with its base
change `f : F →+* K` into an algebraically closed field `K`. -/
structure ProjectiveRepresentationMaster {Γ F K : Type*} [Group Γ] [Group.FG Γ]
    [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    [Field K] [IsAlgClosed K] (f : F →+* K) (ρ : Γ →* SL(2, F)) where
  /-- The underlying large-order split-meridian certificate. -/
  cert : LargeOrderMeridianCertificate p ρ
  /-- Surjectivity onto `PSL₂(F)`. -/
  surjective : Function.Surjective ((projectiveQuotient F).comp ρ)
  /-- Sign-lift realization of every `SL₂(F)` matrix. -/
  sign_lift : ∀ M : SL(2, F), ∃ w : Γ, ρ w = M ∨ ρ w = -M
  /-- Exact count of Sylow `p`-subgroups (`|F| + 1`) and order-`p` elements of `PSL₂(F)`. -/
  sylow_and_unipotent_counts :
    Nat.card (Sylow p PSL(2, F)) = Nat.card F + 1 ∧
      Nat.card {g : PSL(2, F) // orderOf g = p} = (Nat.card F + 1) * (Nat.card F - 1)
  /-- Subgroup classification master for the projective image
  `((projectiveQuotient F).comp ρ).range`. -/
  subgroupMaster : ProjectiveSubgroupClassificationMaster p ((projectiveQuotient F).comp ρ).range
  /-- Semilinear trace and `SL₂` trace-finiteness package. -/
  traceFinitenessPkg : SemilinearTraceFinitenessPackage p f ρ
  /-- Automatic geometric irreducibility and finiteness of the base-changed image in `SL₂(K)`. -/
  baseChange_irred_and_finite :
    (¬ ∃ v : Fin 2 → K, v ≠ 0 ∧
      ∀ g ∈ ((SpecialLinearGroup.map f).comp ρ).range, ∃ c : K, g.val *ᵥ v = c • v) ∧
      Finite ((SpecialLinearGroup.map f).comp ρ).range

/-- Construct `ProjectiveRepresentationMaster` from a `LargeOrderMeridianCertificate`. -/
def ProjectiveRepresentationMaster.ofCertificate {Γ F K : Type*} [Group Γ] [Group.FG Γ]
    [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]
    [Field K] [IsAlgClosed K] (f : F →+* K) {ρ : Γ →* SL(2, F)}
    (cert : LargeOrderMeridianCertificate p ρ) :
    ProjectiveRepresentationMaster p f ρ :=
  let pkg := SemilinearTraceFinitenessPackage.ofRep p f ρ
  { cert := cert
    surjective := cert.surjective
    sign_lift := cert.sign_lift
    sylow_and_unipotent_counts := ⟨card_sylow_PSL2, card_orderOf_p_PSL2⟩
    subgroupMaster := ProjectiveSubgroupClassificationMaster.ofSubgroup p cert.hp cert.hq _
    traceFinitenessPkg := pkg
    baseChange_irred_and_finite := pkg.baseChange_irred_and_finite cert.surjective }

/-- Top-level master assembly unifying all 14 `Paper.Characters` leaf modules for a pair of
large-meridian-certified representations `ρ₁, ρ₂ : Γ →* SL₂(F)` and an algebraically closed
extension `f : F →+* K`: combines individual projective surjectivity, Sylow/orbit classification,
`Aut(PSL₂(F))` semilinearity, Goursat kernel separation via Frobenius squared traces, finite
generation of trace subalgebras, and `SL₂` trace-finiteness. -/
structure ProjectiveSylowOrbitAssemblyMaster {Γ F K : Type*} [Group Γ] [Group.FG Γ]
    [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    [Field K] [IsAlgClosed K] (f : F →+* K) (ρ₁ ρ₂ : Γ →* SL(2, F)) where
  /-- Full projective representation master for `ρ₁`. -/
  leftMaster : ProjectiveRepresentationMaster p f ρ₁
  /-- Full projective representation master for `ρ₂`. -/
  rightMaster : ProjectiveRepresentationMaster p f ρ₂
  /-- Kernel equivalence forces a full `ProjectiveAutSemilinearData` and a uniform Frobenius power
  on all squared traces. -/
  frobenius_sq_trace_of_eq_ker :
    ((projectiveQuotient F).comp ρ₁).ker = ((projectiveQuotient F).comp ρ₂).ker →
      ∃ (φ : PSL(2, F) ≃* PSL(2, F)) (data : ProjectiveAutSemilinearData p φ),
        (∀ γ : Γ, φ (projectiveQuotient F (ρ₁ γ)) = projectiveQuotient F (ρ₂ γ)) ∧
        (∀ γ : Γ, SL2.tr (ρ₂ γ) ^ 2 = (SL2.tr (ρ₁ γ) ^ 2) ^ (p ^ data.frobExp))
  /-- Contrapositive Goursat kernel separation: failure of uniform Frobenius conjugacy on squared
  traces forces distinct projective kernels. -/
  ker_ne_of_not_frobenius_sq_trace :
    (¬ ∃ e : ℕ, ∀ γ : Γ, SL2.tr (ρ₂ γ) ^ 2 = (SL2.tr (ρ₁ γ) ^ 2) ^ (p ^ e)) →
      ((projectiveQuotient F).comp ρ₁).ker ≠ ((projectiveQuotient F).comp ρ₂).ker
  /-- Trace subalgebras of both `ρ₁` and `ρ₂` over `ZMod p` are finitely generated. -/
  both_traceSubalgebras_fg :
    letI : Algebra (ZMod p) F := ZMod.algebra F p
    (traceSubalgebra (ZMod p) ρ₁).FG ∧ (traceSubalgebra (ZMod p) ρ₂).FG
  /-- Both base-changed images in `SL₂(K)` are geometrically irreducible and finite. -/
  both_baseChange_finite :
    Finite ((SpecialLinearGroup.map f).comp ρ₁).range ∧
      Finite ((SpecialLinearGroup.map f).comp ρ₂).range

/-- Construct the top-level `ProjectiveSylowOrbitAssemblyMaster` from large-order split-meridian
certificates for `ρ₁` and `ρ₂`. -/
def ProjectiveSylowOrbitAssemblyMaster.ofCertificates {Γ F K : Type*} [Group Γ] [Group.FG Γ]
    [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]
    [Field K] [IsAlgClosed K] (f : F →+* K) {ρ₁ ρ₂ : Γ →* SL(2, F)}
    (cert₁ : LargeOrderMeridianCertificate p ρ₁)
    (cert₂ : LargeOrderMeridianCertificate p ρ₂) :
    ProjectiveSylowOrbitAssemblyMaster p f ρ₁ ρ₂ :=
  let m₁ := ProjectiveRepresentationMaster.ofCertificate f cert₁
  let m₂ := ProjectiveRepresentationMaster.ofCertificate f cert₂
  { leftMaster := m₁
    rightMaster := m₂
    frobenius_sq_trace_of_eq_ker := fun hker ↦ by
      obtain ⟨φ, hφ⟩ := exists_mulAut_of_surjective_eq_ker
        ((projectiveQuotient F).comp ρ₁) ((projectiveQuotient F).comp ρ₂)
        m₁.surjective m₂.surjective hker
      let data := ProjectiveAutSemilinearData.ofMulAut p φ
      exact ⟨φ, data, hφ, fun γ ↦ sq_trace_frobenius_of_semilinearData data (ρ₁ γ) (ρ₂ γ) (hφ γ)⟩
    ker_ne_of_not_frobenius_sq_trace := fun hnot ↦
      projective_ker_ne_of_not_frobenius_sq_trace p ρ₁ ρ₂ m₁.surjective m₂.surjective hnot
    both_traceSubalgebras_fg :=
      ⟨m₁.traceFinitenessPkg.traceSubalgebra_fg, m₂.traceFinitenessPkg.traceSubalgebra_fg⟩
    both_baseChange_finite :=
      ⟨m₁.baseChange_irred_and_finite.2, m₂.baseChange_irred_and_finite.2⟩ }

/-- Existential master theorem summarizing the entire projective Sylow–orbit, automorphism
normalizer, and `SL₂` trace-finiteness assembly across all fourteen `Paper.Characters` leaves. -/
theorem exists_projectiveSylowOrbitAssemblyMaster {Γ F K : Type*} [Group Γ] [Group.FG Γ]
    [Field F] [Finite F] {p : ℕ} [Fact p.Prime] [CharP F p]
    [Field K] [IsAlgClosed K] (f : F →+* K) {ρ₁ ρ₂ : Γ →* SL(2, F)}
    (cert₁ : LargeOrderMeridianCertificate p ρ₁)
    (cert₂ : LargeOrderMeridianCertificate p ρ₂) :
    Nonempty (ProjectiveSylowOrbitAssemblyMaster p f ρ₁ ρ₂) :=
  ⟨ProjectiveSylowOrbitAssemblyMaster.ofCertificates f cert₁ cert₂⟩

end MasterAssembly

end ExoticS4.Characters.ProjectiveSylowOrbitAssembly
