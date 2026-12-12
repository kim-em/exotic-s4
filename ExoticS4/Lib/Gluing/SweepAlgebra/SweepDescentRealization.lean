module

public import ExoticS4.Lib.Gluing.SweepAlgebra.CapCompression
public import ExoticS4.Lib.Gluing.SweepAlgebra.CollisionCompletion
public import ExoticS4.Lib.Gluing.SweepAlgebra.CyclicSweepTrace
public import ExoticS4.Lib.Gluing.SweepAlgebra.SquareRootDescent
public import ExoticS4.Lib.Gluing.SweepAlgebra.WidthRegularization

/-!
# Sweep descent realization, width-regularized cap compression, and completion transfer

Combines the `SweepAlgebra` modules into conditional assemblies for Paper F
Sections 3.5–3.6, 4.4, and 5.2–5.3:

1. **Cyclic sweep square-root normalization (F l.2500–2619, 3095–3112):**
   Normalizes any `CyclicSkeinTrace` (with arbitrary determinant character `detChar`) by a unit
   square-root character `α` to a determinant-one `RankTwoTrace` whose squared traces equal the
   original paired traces, without requiring `2` to be invertible. Over any characteristic-zero
   field `K`, realizes every point of a `CyclicSkeinTrace` on a free group (or on the canonical
   central double cover `detRootCover`) by a semisimple `SL₂(AlgebraicClosure K)` representation.
2. **Deck-displacement-zero descent and `SL₂` realization (F l.2500–2619, 3095–3145):**
   Wires `CyclicSweepFamily` (constructed from commuting regularized sweep operators) and
   fiber-invariant descent (`CyclicSweepFamily.descendRankTwoTrace`) through `SquareRootDescent`
   and `VertexRealization` over any characteristic-zero field `K`, producing semisimple
   `SL₂(AlgebraicClosure K)` representations that preserve all pin denominators, match paired
   (`PGL₂`) characters and `ker δ` traces, and commute with localization.
3. **Multi-vertex realization with shared central elements (F l.3095–3145, X l.2130–2160):**
   Lifts a single characteristic-zero field point of the joint square or deck-zero subalgebra of a
   family of vertex rank-two traces in a common commutative algebra to simultaneous semisimple
   `SL₂(AlgebraicClosure K)` representations across all vertices, preserving matched ordinary
   traces, matched squared/paired traces, and all pin denominator tests (including
   `oneColorDenominators`).
4. **Width regularization, bar-length cap compression, and localization (F l.2805–2933, 3061–3079,
   3155–3179):**
   Wires `WidthRegularization` (`PoleSeries.pairedBalancedSweep`, `TensorInvertible` stacking
   traces) with `CapCompression` (`FilteredBarEnd`, `barCohomologyFiltration`, `InsertionAlg`),
   `PolynomialComparison`, `Localization.isUnit_unit_sub`, and `FractionActions`: a filtered bar
   endomorphism whose associated graded action agrees with a width-`m` leading unit modulo a
   locally nilpotent lower-width ideal is invertible on `H*(barTensor M L)`, transfers
   invertibility across cap-transport differences with an explicit geometric-series inverse, and
   preserves all localizations.
5. **Collision completion, finite-order nilpotent reduction, and inverse-limit transfer
   (F l.2153–2171, 2524–2559, 2812–2827):**
   Embeds `PoleSeries.clearedModQuot` compatibly into `OrderedCompletion X`, inverts
   separated-center `LinearPassage` pole products in `OrderedCompletion (X - C z)`, and transfers
   coprime-unit perturbations by locally nilpotent endomorphisms on finite-order `p^n`-torsion
   modules to automorphisms of `ModuleInverseLimit` and its `p`-localized ordered Laurent module.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepAlgebra

open Matrix Polynomial DGCat GComplex CategoryTheory MonoidalCategory

/-! ## Section 1: Square-root normalization of cyclic skein traces (F l.2500–2619, 3095–3112) -/

namespace CyclicSkeinTrace

variable {Γ A : Type*} [Group Γ] [CommRing A]

/-- Twist the rank-two trace of a `CyclicSkeinTrace` by a multiplicative unit character
`α : Γ →* Aˣ` (F l.2615–2619, 3095–3112). -/
def normalize (S : CyclicSkeinTrace Γ A) (α : Γ →* Aˣ) : RankTwoTrace Γ A :=
  S.toRankTwoTrace.twist ((Units.coeHom A).comp α)

@[simp]
theorem normalize_trace (S : CyclicSkeinTrace Γ A) (α : Γ →* Aˣ) (g : Γ) :
    (S.normalize α).trace g = (α g : A) * S.trace g :=
  rfl

/-- Twisting a `CyclicSkeinTrace` by a square root `α` of `detChar⁻¹` normalizes `twiceDet` to `2`
over any commutative ring `A`, without requiring `2` to be invertible (F l.2612–2619). -/
theorem normalize_twiceDet (S : CyclicSkeinTrace Γ A) (α : Γ →* Aˣ)
    (hα : ∀ g, (α g : A) ^ 2 * S.detChar g = 1) (g : Γ) :
    (S.normalize α).twiceDet g = 2 := by
  rw [normalize, RankTwoTrace.twist_twiceDet, S.toRankTwoTrace_twiceDet]
  change (α g : A) ^ 2 * (2 * S.detChar g) = 2
  calc
    (α g : A) ^ 2 * (2 * S.detChar g) = 2 * ((α g : A) ^ 2 * S.detChar g) := by ring
    _ = 2 * 1 := by rw [hα g]
    _ = 2 := mul_one 2

/-- Twisting a `CyclicSkeinTrace` by any unit character leaves paired traces unchanged. -/
theorem normalize_pairedTrace (S : CyclicSkeinTrace Γ A) (α : Γ →* Aˣ) (g : Γ) :
    (S.normalize α).pairedTrace g = S.toRankTwoTrace.pairedTrace g :=
  S.toRankTwoTrace.twist_pairedTrace α g

/-- When `(α g)^2 * detChar g = 1`, the squared normalized trace equals the original paired trace
`S.trace g * S.trace g⁻¹` over any commutative ring `A` (F l.2618–2619, 3095–3112). -/
theorem normalize_trace_sq (S : CyclicSkeinTrace Γ A) (α : Γ →* Aˣ)
    (hα : ∀ g, (α g : A) ^ 2 * S.detChar g = 1) (g : Γ) :
    (S.normalize α).trace g ^ 2 = S.toRankTwoTrace.pairedTrace g := by
  change ((α g : A) * S.trace g) ^ 2 = S.trace g * S.trace g⁻¹
  have hinv := S.trace_eq_detChar_mul_inv g
  calc
    ((α g : A) * S.trace g) ^ 2 = (α g : A) ^ 2 * S.trace g * S.trace g := by ring
    _ = (α g : A) ^ 2 * S.trace g * (S.detChar g * S.trace g⁻¹) := by
      conv_lhs => rhs; rw [hinv]
    _ = ((α g : A) ^ 2 * S.detChar g) * (S.trace g * S.trace g⁻¹) := by ring
    _ = S.trace g * S.trace g⁻¹ := by rw [hα g, one_mul]

/-- Over any characteristic-zero field `K`, every point `ψ : A →+* K` of a `CyclicSkeinTrace` on a
free group (with arbitrary determinant character) admits a square-root normalization and a
semisimple `SL₂(AlgebraicClosure K)` realization whose squared traces equal the paired traces
(F l.2581–2619, 3095–3112). -/
theorem exists_specialLinearRep_of_freeGroup_point {S_gen K : Type*} [Field K] [CharZero K]
    (S : CyclicSkeinTrace (FreeGroup S_gen) A) (ψ : A →+* K) :
    let ιK := algebraMap K (AlgebraicClosure K)
    ∃ (α : FreeGroup S_gen →* (AlgebraicClosure K)ˣ)
      (ρ : FreeGroup S_gen →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K)),
      (Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace = (α g : AlgebraicClosure K) * ιK (ψ (S.trace g))) ∧
      (∀ g, (adRep ρ).character g = ιK (ψ (S.toRankTwoTrace.pairedTrace g))) := by
  intro ιK
  let T : RankTwoTrace (FreeGroup S_gen) (AlgebraicClosure K) :=
    S.toRankTwoTrace.map (ιK.comp ψ)
  obtain ⟨α, hdet, hsq⟩ := T.exists_normalize_freeGroup
  obtain ⟨ρ, hss, hρ⟩ :=
    (T.twist ((Units.coeHom (AlgebraicClosure K)).comp α)).exists_specialLinearRep hdet
  refine ⟨α, ρ, hss, fun g => ?_, fun g => ?_⟩
  · simpa [T, RankTwoTrace.map, toRankTwoTrace] using hρ g
  · rw [adRep_character, hρ g, hsq g]
    simp [T, RankTwoTrace.pairedTrace, RankTwoTrace.map, toRankTwoTrace, map_mul]

/-- Over any characteristic-zero field `K` and any group `Γ`, pulling a `CyclicSkeinTrace Γ A` back
to the canonical square-root double cover `detRootCover` at a point `ψ : A →+* K` produces a
semisimple `SL₂(AlgebraicClosure K)` representation whose squared trace at `(g, u)` equals the
paired trace `ψ (S.trace g * S.trace g⁻¹)` (F l.2581–2619, 3095–3112). -/
theorem exists_specialLinearRep_on_detRootCover {K : Type*} [Field K] [CharZero K]
    (S : CyclicSkeinTrace Γ A) (ψ : A →+* K) :
    let ιK := algebraMap K (AlgebraicClosure K)
    let T := S.toRankTwoTrace.map (ιK.comp ψ)
    ∃ ρ : T.detRootCover →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K),
      (Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ x, (ρ x).val.trace =
        (T.detRootCoverChar x : AlgebraicClosure K) * ιK (ψ (S.trace (T.detRootCoverProj x)))) ∧
      (∀ x, (adRep ρ).character x =
        ιK (ψ (S.toRankTwoTrace.pairedTrace (T.detRootCoverProj x)))) := by
  intro ιK T
  obtain ⟨hdet, hsq⟩ := T.comap_detRootCover_normalize
  let T' := (T.comap T.detRootCoverProj).twist
    ((Units.coeHom (AlgebraicClosure K)).comp T.detRootCoverChar)
  obtain ⟨ρ, hss, hρ⟩ := T'.exists_specialLinearRep hdet
  refine ⟨ρ, hss, fun x => ?_, fun x => ?_⟩
  · exact hρ x
  · rw [adRep_character, hρ x, hsq x]
    simp [T, RankTwoTrace.pairedTrace, RankTwoTrace.map, toRankTwoTrace, map_mul]

end CyclicSkeinTrace

/-! ## Section 2: Deck-displacement-zero descent over arbitrary char-0 fields (F l.2500–2619,
3095–3145) -/

section DeckZeroClosure

variable {Γ M R A K : Type*} [Group Γ] [CommGroup M] [CommRing R] [CommRing A] [Algebra R A]
  [Field K] [CharZero K]

/-- Over any characteristic-zero field `K` (not assumed algebraically closed), every `K`-point `χ`
of `deckZeroSubalgebra` lifts to `fullTraceAlgebra` over `AlgebraicClosure K` preserving all pin
denominators, and is realized by a semisimple `SL₂(AlgebraicClosure K)` representation matching
paired (`PGL₂`) characters, `ker δ` traces, and commutator traces (F l.3095–3145). -/
theorem RankTwoTrace.exists_specialLinearRep_of_deckZeroPoint_closure
    (T : RankTwoTrace Γ A) (δ : Γ →* M)
    (h2 : ∀ x : A, 2 * x = 0 → x = 0) (hdet : ∀ g, T.twiceDet g = 2)
    (χ : deckZeroSubalgebra (R := R) T δ →+* K) :
    let ιK := algebraMap K (AlgebraicClosure K)
    let incl :=
      (Subalgebra.inclusion (deckZeroSubalgebra_le_fullTraceAlgebra (R := R) T δ)).toRingHom
    ∃ (ψ : fullTraceAlgebra (R := R) T →+* AlgebraicClosure K)
      (ρ : Γ →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K)),
      ψ.comp incl = ιK.comp χ ∧
      (pinDenominators ψ).comap incl = pinDenominators χ ∧
      (Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace = ψ ⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩) ∧
      (∀ g, (adRep ρ).character g =
        ιK (χ ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩)) ∧
      (∀ g : δ.ker, (ρ g.val).val.trace =
        ιK (χ ⟨T.trace g.val, trace_mem_deckZeroSubalgebra_of_ker T δ g.property⟩)) ∧
      (∀ g h : Γ, (ρ (g * h * g⁻¹ * h⁻¹)).val.trace =
        ιK (χ ⟨T.trace (g * h * g⁻¹ * h⁻¹), commutator_trace_mem_deckZeroSubalgebra T δ g h⟩)) := by
  intro ιK incl
  obtain ⟨ψ, ρ, hcomp, hpin, hss, hρ, had, hker, hcomm⟩ :=
    exists_specialLinearRep_of_deckZeroPoint T δ h2 hdet (ιK.comp χ)
  rw [pinDenominators_extend] at hpin
  exact ⟨ψ, ρ, hcomp, hpin, hss, hρ, had, hker, hcomm⟩

/-- Localization-compatible deck-zero descent over any characteristic-zero field `K`: inverting any
submonoid `S ≤ pinDenominators χ` commutes with the integral lift to `fullTraceAlgebra` over
`AlgebraicClosure K` and realizes `χ` by a semisimple `SL₂(AlgebraicClosure K)` representation
(F l.3095–3145). -/
theorem RankTwoTrace.exists_specialLinearRep_of_deckZero_localized_closure
    (T : RankTwoTrace Γ A) (δ : Γ →* M)
    (h2 : ∀ x : A, 2 * x = 0 → x = 0) (hdet : ∀ g, T.twiceDet g = 2)
    (χ : deckZeroSubalgebra (R := R) T δ →+* K)
    (S : Submonoid (deckZeroSubalgebra (R := R) T δ)) (hS : S ≤ pinDenominators χ) :
    let ιK := algebraMap K (AlgebraicClosure K)
    let incl :=
      (Subalgebra.inclusion (deckZeroSubalgebra_le_fullTraceAlgebra (R := R) T δ)).toRingHom
    let iS : Localization S →+* Localization (S.map incl) :=
      IsLocalization.map (Localization (S.map incl)) incl (Submonoid.le_comap_map S)
    let χS : Localization S →+* K :=
      IsLocalization.lift (M := S) (g := χ) fun s => isUnit_iff_ne_zero.mpr (hS s.property)
    ∃ (ψ : fullTraceAlgebra (R := R) T →+* AlgebraicClosure K)
      (ψS : Localization (S.map incl) →+* AlgebraicClosure K)
      (ρ : Γ →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K)),
      ψ.comp incl = ιK.comp χ ∧
      ψS.comp (algebraMap (fullTraceAlgebra (R := R) T) _) = ψ ∧
      ψS.comp iS = ιK.comp χS ∧
      (pinDenominators ψ).comap incl = pinDenominators χ ∧
      (Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace =
        ψS (algebraMap (fullTraceAlgebra (R := R) T) _
          ⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩)) ∧
      (∀ g, (adRep ρ).character g =
        ιK (χS (algebraMap (deckZeroSubalgebra (R := R) T δ) _
          ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩))) := by
  intro ιK incl iS χS
  have hsq := squareAlgebra_le_deckZeroSubalgebra (R := R) T δ h2 hdet
  have hle := deckZeroSubalgebra_le_fullTraceAlgebra (R := R) T δ
  let _ : Algebra (deckZeroSubalgebra (R := R) T δ) (fullTraceAlgebra (R := R) T) := incl.toAlgebra
  have _ : Algebra.IsIntegral (deckZeroSubalgebra (R := R) T δ) (fullTraceAlgebra (R := R) T) :=
    isIntegral_fullTraceAlgebra_of_square_le T hsq hle
  have _ : FaithfulSMul (deckZeroSubalgebra (R := R) T δ) (fullTraceAlgebra (R := R) T) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective hle)
  have hS' : S ≤ pinDenominators (ιK.comp χ) := by
    rw [pinDenominators_extend]
    exact hS
  obtain ⟨ψ, ψS, hcomp, hψS, hsq_comm, hpin⟩ :=
    exists_localized_lift_of_isIntegral (B := deckZeroSubalgebra (R := R) T δ)
      (C := fullTraceAlgebra (R := R) T) (ιK.comp χ) S hS'
  rw [pinDenominators_extend] at hpin
  have hχS_eq :
      IsLocalization.lift (M := S) (g := ιK.comp χ)
        (fun s => isUnit_iff_ne_zero.mpr (hS' s.property)) = ιK.comp χS := by
    apply IsLocalization.ringHom_ext S
    ext b
    simp only [RingHom.comp_apply, χS, IsLocalization.lift_eq]
  rw [hχS_eq] at hsq_comm
  obtain ⟨ρ, hss, hρ⟩ := T.exists_specialLinearRep_of_point
    (fullTraceAlgebra (R := R) T).toSubring (fun g => Algebra.subset_adjoin ⟨g, rfl⟩) ψ hdet
  refine ⟨ψ, ψS, ρ, hcomp, hψS, hsq_comm, hpin, hss, fun g => ?_, fun g => ?_⟩
  · rw [hρ g]
    exact (DFunLike.congr_fun hψS ⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩).symm
  · rw [adRep_character, hρ g, ← map_pow]
    have hval : (⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ : fullTraceAlgebra (R := R) T) ^ 2 =
        incl ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩ :=
      Subtype.ext (T.pairedTrace_eq_sq h2 hdet g).symm
    rw [hval]
    have h1 := DFunLike.congr_fun hcomp ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩
    have h2' : χS (algebraMap (deckZeroSubalgebra (R := R) T δ) _
        ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩) =
        χ ⟨T.pairedTrace g, pairedTrace_mem_deckZeroSubalgebra T δ g⟩ :=
      IsLocalization.lift_eq _ _
    rw [h2']
    exact h1

end DeckZeroClosure

namespace CyclicSweepFamily

variable {R E Γ M W K : Type*} [CommRing R] [Ring E] [Algebra R E] [Group Γ] [CommGroup M]
  [Group W] [Field K] [CharZero K]

/-- **Cyclic sweep → square-root normalization → `SL₂` realization at a square-algebra point**
(F l.2500–2619, 3095–3112): for a `CyclicSweepFamily` normalized by a unit character `α` with
`(α g)^2 * detChar g = 1`, every characteristic-zero field point `χ` of the normalized square
algebra is realized by a semisimple `SL₂(AlgebraicClosure K)` representation whose squared traces
match the original paired sweep traces `c₀(g) * c₀(g⁻¹)`. -/
theorem exists_specialLinearRep_of_normalized_squarePoint
    (F : CyclicSweepFamily R E Γ)
    (α : @MonoidHom Γ (@Units F.CoeffAlgebra F.coeffCommRing.toMonoid) _ _)
    (hα : ∀ g, @HMul.hMul F.CoeffAlgebra F.CoeffAlgebra F.CoeffAlgebra _
      (@HPow.hPow F.CoeffAlgebra ℕ F.CoeffAlgebra _ (α g : F.CoeffAlgebra) 2)
      (F.detChar g) = 1)
    (χ : @RingHom (letI := F.coeffCommRing;
      squareAlgebra (R := R) (F.toCyclicSkeinTrace.normalize α).trace) K
      (letI := F.coeffCommRing;
        (squareAlgebra (R := R)
          (F.toCyclicSkeinTrace.normalize α).trace).toCommRing.toNonAssocSemiring)
      _) :
    letI : CommRing F.CoeffAlgebra := F.coeffCommRing
    let T := F.toCyclicSkeinTrace.normalize α
    ∃ ρ : Γ →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K),
      (Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      ∀ g, (ρ g).val.trace ^ 2 =
        algebraMap K (AlgebraicClosure K) (χ (T.squareValue (R := R) g)) ∧
      ((T.squareValue (R := R) g : F.CoeffAlgebra) : E) =
        (F.op g).coeff 0 * (F.op g⁻¹).coeff 0 := by
  let _ : CommRing F.CoeffAlgebra := F.coeffCommRing
  let T := F.toCyclicSkeinTrace.normalize α
  have hdet : ∀ g, T.twiceDet g = 2 := F.toCyclicSkeinTrace.normalize_twiceDet α hα
  obtain ⟨ρ, hss, hρ⟩ := T.exists_specialLinearRep_of_squarePoint (R := R) χ hdet
  refine ⟨ρ, hss, fun g => ⟨hρ g, ?_⟩⟩
  change ((T.trace g ^ 2 : F.CoeffAlgebra) : E) = (F.op g).coeff 0 * (F.op g⁻¹).coeff 0
  have hsq : T.trace g ^ 2 = F.toCyclicSkeinTrace.toRankTwoTrace.pairedTrace g :=
    F.toCyclicSkeinTrace.normalize_trace_sq α hα g
  rw [hsq]
  rfl

/-- **Cyclic sweep → square-root normalization → deck-displacement-zero descent →
semisimple `SL₂` realization** (F l.2500–2619, 3095–3145):
given a commuting regularized sweep family `F`, a square-root normalization `α`, a
deck-displacement homomorphism `δ : Γ →* M`, and a characteristic-zero field point `χ` of
`deckZeroSubalgebra`, lifts `χ` to `fullTraceAlgebra` over `AlgebraicClosure K` preserving all pin
denominators, and produces a semisimple `SL₂(AlgebraicClosure K)` representation whose `PGL₂`
character equals the descended paired sweep character `c₀(g) c₀(g⁻¹)`, whose `ker δ` character
matches the normalized sweep traces, and whose commutator traces match `χ`. -/
theorem exists_specialLinearRep_of_deckZeroPoint
    (F : CyclicSweepFamily R E Γ)
    (α : @MonoidHom Γ (@Units F.CoeffAlgebra F.coeffCommRing.toMonoid) _ _)
    (hα : ∀ g, @HMul.hMul F.CoeffAlgebra F.CoeffAlgebra F.CoeffAlgebra _
      (@HPow.hPow F.CoeffAlgebra ℕ F.CoeffAlgebra _ (α g : F.CoeffAlgebra) 2)
      (F.detChar g) = 1)
    (δ : Γ →* M)
    (h2 : ∀ x : F.CoeffAlgebra, 2 * x = 0 → x = 0)
    (χ : @RingHom (letI := F.coeffCommRing;
      deckZeroSubalgebra (R := R) (F.toCyclicSkeinTrace.normalize α) δ) K
      (letI := F.coeffCommRing;
        (deckZeroSubalgebra (R := R)
          (F.toCyclicSkeinTrace.normalize α) δ).toCommRing.toNonAssocSemiring)
      _) :
    letI : CommRing F.CoeffAlgebra := F.coeffCommRing
    let T := F.toCyclicSkeinTrace.normalize α
    let ιK := algebraMap K (AlgebraicClosure K)
    let incl :=
      (Subalgebra.inclusion (deckZeroSubalgebra_le_fullTraceAlgebra (R := R) T δ)).toRingHom
    ∃ (ψ : fullTraceAlgebra (R := R) T →+* AlgebraicClosure K)
      (ρ : Γ →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K)),
      ψ.comp incl = ιK.comp χ ∧
      (pinDenominators ψ).comap incl = pinDenominators χ ∧
      (Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g, (ρ g).val.trace = ψ ⟨T.trace g, Algebra.subset_adjoin ⟨g, rfl⟩⟩) ∧
      (∀ g, (adRep ρ).character g =
        ιK (χ ⟨F.toRankTwoTrace.pairedTrace g, by
          change F.toCyclicSkeinTrace.toRankTwoTrace.pairedTrace g ∈ _
          rw [← F.toCyclicSkeinTrace.normalize_pairedTrace α g]
          exact pairedTrace_mem_deckZeroSubalgebra T δ g⟩)) ∧
      (∀ g : δ.ker, (ρ g.val).val.trace =
        ιK (χ ⟨T.trace g.val, trace_mem_deckZeroSubalgebra_of_ker T δ g.property⟩)) ∧
      (∀ g h : Γ, (ρ (g * h * g⁻¹ * h⁻¹)).val.trace =
        ιK (χ ⟨T.trace (g * h * g⁻¹ * h⁻¹), commutator_trace_mem_deckZeroSubalgebra T δ g h⟩)) := by
  let _ : CommRing F.CoeffAlgebra := F.coeffCommRing
  let T := F.toCyclicSkeinTrace.normalize α
  have hdet : ∀ g, T.twiceDet g = 2 := F.toCyclicSkeinTrace.normalize_twiceDet α hα
  obtain ⟨ψ, ρ, hcomp, hpin, hss, hρ, had, hker, hcomm⟩ :=
    T.exists_specialLinearRep_of_deckZeroPoint_closure (R := R) δ h2 hdet χ
  refine ⟨ψ, ρ, hcomp, hpin, hss, hρ, fun g => ?_, hker, hcomm⟩
  rw [had g]
  congr 2
  exact Subtype.ext (F.toCyclicSkeinTrace.normalize_pairedTrace α g)

/-- Fiber-invariant descent along a surjective group homomorphism `proj : Γ →* W` preserves
determinant-one (`twiceDet = 2`) when `S.detChar = 1` (F l.2457, 2581–2619). -/
theorem descendRankTwoTrace_twiceDet {A : Type*} [CommRing A]
    (S : CyclicSkeinTrace Γ A) (hdet : ∀ g, S.detChar g = 1)
    (proj : Γ →* W) (hsurj : Function.Surjective proj)
    (hinv : ∀ g₁ g₂ : Γ, proj g₁ = proj g₂ → S.trace g₁ = S.trace g₂) (w : W) :
    (descendRankTwoTrace S proj hsurj hinv).twiceDet w = 2 := by
  obtain ⟨g, rfl⟩ := hsurj w
  change (descendRankTwoTrace S proj hsurj hinv).trace (proj g) ^ 2 -
    (descendRankTwoTrace S proj hsurj hinv).trace (proj g * proj g) = 2
  rw [← map_mul, descendRankTwoTrace_apply, descendRankTwoTrace_apply]
  have h := S.toRankTwoTrace_twiceDet g
  rw [hdet g, mul_one] at h
  exact h

/-- Fiber-invariant descent along a surjective projection `proj : Γ →* W` followed by
deck-displacement-zero descent and semisimple `SL₂(AlgebraicClosure K)` realization
(F l.2457, 2581–2619, 3095–3145). -/
theorem descendRankTwoTrace_exists_specialLinearRep_of_deckZeroPoint {A : Type*} [CommRing A]
    [Algebra R A] (S : CyclicSkeinTrace Γ A) (hdet : ∀ g, S.detChar g = 1)
    (proj : Γ →* W) (hsurj : Function.Surjective proj)
    (hinv : ∀ g₁ g₂ : Γ, proj g₁ = proj g₂ → S.trace g₁ = S.trace g₂)
    (δ : W →* M) (h2 : ∀ x : A, 2 * x = 0 → x = 0)
    (χ : deckZeroSubalgebra (R := R) (descendRankTwoTrace S proj hsurj hinv) δ →+* K) :
    let T := descendRankTwoTrace S proj hsurj hinv
    let ιK := algebraMap K (AlgebraicClosure K)
    let incl :=
      (Subalgebra.inclusion (deckZeroSubalgebra_le_fullTraceAlgebra (R := R) T δ)).toRingHom
    ∃ (ψ : fullTraceAlgebra (R := R) T →+* AlgebraicClosure K)
      (ρ : W →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K)),
      ψ.comp incl = ιK.comp χ ∧
      (pinDenominators ψ).comap incl = pinDenominators χ ∧
      (Representation.ofGL (SpecialLinearGroup.toGL.comp ρ)).IsSemisimpleRepresentation ∧
      (∀ g : Γ, (ρ (proj g)).val.trace =
        ψ ⟨S.trace g, by
          rw [← descendRankTwoTrace_apply S proj hsurj hinv g]
          exact Algebra.subset_adjoin ⟨proj g, rfl⟩⟩) ∧
      (∀ g : Γ, (adRep ρ).character (proj g) =
        ιK (χ ⟨S.toRankTwoTrace.pairedTrace g, by
          have heq : T.pairedTrace (proj g) = S.toRankTwoTrace.pairedTrace g := by
            change T.trace (proj g) * T.trace (proj g)⁻¹ = S.trace g * S.trace g⁻¹
            rw [← map_inv, descendRankTwoTrace_apply, descendRankTwoTrace_apply]
          rw [← heq]
          exact pairedTrace_mem_deckZeroSubalgebra T δ (proj g)⟩)) := by
  intro T ιK incl
  have hTdet : ∀ w, T.twiceDet w = 2 := descendRankTwoTrace_twiceDet S hdet proj hsurj hinv
  obtain ⟨ψ, ρ, hcomp, hpin, hss, hρ, had, _, _⟩ :=
    T.exists_specialLinearRep_of_deckZeroPoint_closure (R := R) δ h2 hTdet χ
  refine ⟨ψ, ρ, hcomp, hpin, hss, fun g => ?_, fun g => ?_⟩
  · rw [hρ (proj g)]
    congr 1
    exact Subtype.ext (descendRankTwoTrace_apply S proj hsurj hinv g)
  · rw [had (proj g)]
    congr 2
    apply Subtype.ext
    change T.trace (proj g) * T.trace (proj g)⁻¹ = S.trace g * S.trace g⁻¹
    rw [← map_inv, descendRankTwoTrace_apply, descendRankTwoTrace_apply]

end CyclicSweepFamily

/-! ## Section 3: Multi-vertex realization with shared central elements and pin tests
(F l.3095–3145, X l.2130–2160) -/

section MultiVertexRealization

variable {V R A K : Type*} {Γ : V → Type*} [∀ v, Group (Γ v)]
  [CommRing R] [CommRing A] [Algebra R A] [Field K] [CharZero K]

/-- The joint `R`-subalgebra of a common coefficient algebra `A` generated by all ordinary traces
of a family of vertex rank-two traces `T : ∀ v, RankTwoTrace (Γ v) A` (X l.2130–2160). -/
def jointFullTraceAlgebra (T : ∀ v, RankTwoTrace (Γ v) A) : Subalgebra R A :=
  Algebra.adjoin R (⋃ v : V, Set.range (T v).trace)

/-- The joint `R`-subalgebra of `A` generated by all squared traces `(T v).trace g ^ 2` across
all vertices (F l.3097–3112, X l.2143–2160). -/
def jointSquareAlgebra (T : ∀ v, RankTwoTrace (Γ v) A) : Subalgebra R A :=
  Algebra.adjoin R (⋃ v : V, Set.range fun g : Γ v => (T v).trace g ^ 2)

/-- The joint deck-displacement-zero `R`-subalgebra of `A` generated by degree-zero trace words
across all vertices (F l.3100–3109). -/
def jointDeckZeroSubalgebra {M : V → Type*} [∀ v, CommGroup (M v)]
    (T : ∀ v, RankTwoTrace (Γ v) A) (δ : ∀ v, Γ v →* M v) : Subalgebra R A :=
  Algebra.adjoin R (⋃ v : V, deckZeroGenerators (T v) (δ v))

theorem trace_mem_jointFullTraceAlgebra (T : ∀ v, RankTwoTrace (Γ v) A) (v : V) (g : Γ v) :
    (T v).trace g ∈ jointFullTraceAlgebra (R := R) T :=
  Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, ⟨g, rfl⟩⟩)

theorem sq_mem_jointSquareAlgebra (T : ∀ v, RankTwoTrace (Γ v) A) (v : V) (g : Γ v) :
    (T v).trace g ^ 2 ∈ jointSquareAlgebra (R := R) T :=
  Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, ⟨g, rfl⟩⟩)

theorem jointSquareAlgebra_le_jointFullTraceAlgebra (T : ∀ v, RankTwoTrace (Γ v) A) :
    jointSquareAlgebra (R := R) T ≤ jointFullTraceAlgebra (R := R) T := by
  apply Algebra.adjoin_le
  intro x hx
  obtain ⟨v, g, rfl⟩ := Set.mem_iUnion.mp hx
  dsimp only
  rw [sq]
  exact Subalgebra.mul_mem _ (trace_mem_jointFullTraceAlgebra T v g)
    (trace_mem_jointFullTraceAlgebra T v g)

theorem jointSquareAlgebra_le_jointDeckZeroSubalgebra {M : V → Type*} [∀ v, CommGroup (M v)]
    (T : ∀ v, RankTwoTrace (Γ v) A) (δ : ∀ v, Γ v →* M v)
    (h2 : ∀ x : A, 2 * x = 0 → x = 0) (hdet : ∀ v g, (T v).twiceDet g = 2) :
    jointSquareAlgebra (R := R) T ≤ jointDeckZeroSubalgebra (R := R) T δ := by
  apply Algebra.adjoin_le
  intro x hx
  obtain ⟨v, g, rfl⟩ := Set.mem_iUnion.mp hx
  dsimp only
  rw [← (T v).pairedTrace_eq_sq h2 (hdet v) g]
  exact Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, ⟨[g, g⁻¹], by simp, by
    simp [RankTwoTrace.pairedTrace]⟩⟩)

theorem jointDeckZeroSubalgebra_le_jointFullTraceAlgebra {M : V → Type*} [∀ v, CommGroup (M v)]
    (T : ∀ v, RankTwoTrace (Γ v) A) (δ : ∀ v, Γ v →* M v) :
    jointDeckZeroSubalgebra (R := R) T δ ≤ jointFullTraceAlgebra (R := R) T := by
  apply Algebra.adjoin_le
  intro x hx
  obtain ⟨v, l, _, rfl⟩ := Set.mem_iUnion.mp hx
  have hprod : ∀ ls : List (Γ v), (ls.map (T v).trace).prod ∈ jointFullTraceAlgebra (R := R) T := by
    intro ls
    induction ls with
    | nil => exact (jointFullTraceAlgebra (R := R) T).one_mem
    | cons g gs ih =>
      simpa only [List.map_cons, List.prod_cons] using
        (jointFullTraceAlgebra (R := R) T).mul_mem (trace_mem_jointFullTraceAlgebra T v g) ih
  exact hprod l

/-- The joint full trace algebra is integral over any intermediate subalgebra `B` containing
`jointSquareAlgebra` (F l.3109–3112, X l.2143–2160). -/
theorem isIntegral_jointFullTraceAlgebra_of_square_le (T : ∀ v, RankTwoTrace (Γ v) A)
    {B : Subalgebra R A} (hsq : jointSquareAlgebra (R := R) T ≤ B)
    (hle : B ≤ jointFullTraceAlgebra (R := R) T) :
    letI : Algebra B (jointFullTraceAlgebra (R := R) T) :=
      (Subalgebra.inclusion hle).toRingHom.toAlgebra
    Algebra.IsIntegral B (jointFullTraceAlgebra (R := R) T) := by
  let _ : Algebra B (jointFullTraceAlgebra (R := R) T) :=
    (Subalgebra.inclusion hle).toRingHom.toAlgebra
  refine ⟨fun x => ?_⟩
  have hadj : ∀ y (hy : y ∈ jointFullTraceAlgebra (R := R) T),
      IsIntegral B (⟨y, hy⟩ : jointFullTraceAlgebra (R := R) T) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨v, g, rfl⟩ := Set.mem_iUnion.mp hz
      refine IsIntegral.of_pow (by decide : 0 < 2) ?_
      have hg2 : (T v).trace g ^ 2 ∈ B := hsq (sq_mem_jointSquareAlgebra T v g)
      have heq : (⟨(T v).trace g, trace_mem_jointFullTraceAlgebra T v g⟩ :
          jointFullTraceAlgebra (R := R) T) ^ 2 =
          algebraMap B (jointFullTraceAlgebra (R := R) T) ⟨(T v).trace g ^ 2, hg2⟩ :=
        Subtype.ext rfl
      rw [heq]
      exact isIntegral_algebraMap
    | algebraMap r =>
      have heq : (⟨algebraMap R A r, Subalgebra.algebraMap_mem _ r⟩ :
          jointFullTraceAlgebra (R := R) T) =
          algebraMap B (jointFullTraceAlgebra (R := R) T) (algebraMap R B r) :=
        Subtype.ext rfl
      rw [heq]
      exact isIntegral_algebraMap
    | add a b ha hb iha ihb => exact iha.add ihb
    | mul a b ha hb iha ihb => exact iha.mul ihb
  exact hadj x.val x.property

/-- **Multi-vertex simultaneous `SL₂` realization with shared central elements and pin tests**
(F l.3095–3145, X l.2130–2160):
for any subalgebra `B` between `jointSquareAlgebra` and `jointFullTraceAlgebra`, every
characteristic-zero field point `χ : B →+* K` lifts to a single point `ψ` of `jointFullTraceAlgebra`
over `AlgebraicClosure K` preserving all pin denominators, and yields semisimple representations
`ρ v : Γ v →* SL₂(AlgebraicClosure K)` at every vertex `v` such that shared ordinary traces and
matched squared traces across vertices agree identically. -/
theorem exists_joint_specialLinearReps_of_subalgebraPoint
    (T : ∀ v, RankTwoTrace (Γ v) A) {B : Subalgebra R A}
    (hsq : jointSquareAlgebra (R := R) T ≤ B)
    (hle : B ≤ jointFullTraceAlgebra (R := R) T)
    (hdet : ∀ v g, (T v).twiceDet g = 2) (χ : B →+* K) :
    let ιK := algebraMap K (AlgebraicClosure K)
    let incl := (Subalgebra.inclusion hle).toRingHom
    ∃ (ψ : jointFullTraceAlgebra (R := R) T →+* AlgebraicClosure K)
      (ρ : ∀ v, Γ v →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K)),
      ψ.comp incl = ιK.comp χ ∧
      (pinDenominators ψ).comap incl = pinDenominators χ ∧
      (∀ v, (Representation.ofGL (SpecialLinearGroup.toGL.comp (ρ v))).IsSemisimpleRepresentation) ∧
      (∀ v g, (ρ v g).val.trace = ψ ⟨(T v).trace g, trace_mem_jointFullTraceAlgebra T v g⟩) ∧
      (∀ v g, (ρ v g).val.trace ^ 2 =
        ιK (χ ⟨(T v).trace g ^ 2, hsq (sq_mem_jointSquareAlgebra T v g)⟩)) ∧
      (∀ v₁ v₂ (g₁ : Γ v₁) (g₂ : Γ v₂),
        (T v₁).trace g₁ = (T v₂).trace g₂ → (ρ v₁ g₁).val.trace = (ρ v₂ g₂).val.trace) ∧
      (∀ v₁ v₂ (g₁ : Γ v₁) (g₂ : Γ v₂),
        (T v₁).trace g₁ ^ 2 = (T v₂).trace g₂ ^ 2 →
          (ρ v₁ g₁).val.trace ^ 2 = (ρ v₂ g₂).val.trace ^ 2) := by
  intro ιK incl
  let _ : Algebra B (jointFullTraceAlgebra (R := R) T) := incl.toAlgebra
  have _ : Algebra.IsIntegral B (jointFullTraceAlgebra (R := R) T) :=
    isIntegral_jointFullTraceAlgebra_of_square_le T hsq hle
  have _ : FaithfulSMul B (jointFullTraceAlgebra (R := R) T) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subalgebra.inclusion_injective hle)
  obtain ⟨ψ, hcomp, hpin⟩ := exists_ringHom_over_of_isIntegral (B := B)
    (C := jointFullTraceAlgebra (R := R) T) (ιK.comp χ)
  rw [pinDenominators_extend] at hpin
  have hrep : ∀ v, ∃ r : Γ v →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K),
      (Representation.ofGL (SpecialLinearGroup.toGL.comp r)).IsSemisimpleRepresentation ∧
      ∀ g, (r g).val.trace = ψ ⟨(T v).trace g, trace_mem_jointFullTraceAlgebra T v g⟩ := fun v =>
    (T v).exists_specialLinearRep_of_point (jointFullTraceAlgebra (R := R) T).toSubring
      (trace_mem_jointFullTraceAlgebra T v) ψ (hdet v)
  choose ρ hss hρ using hrep
  have hρsq : ∀ v g, (ρ v g).val.trace ^ 2 =
      ιK (χ ⟨(T v).trace g ^ 2, hsq (sq_mem_jointSquareAlgebra T v g)⟩) := by
    intro v g
    rw [hρ v g, ← map_pow]
    have hval : (⟨(T v).trace g, trace_mem_jointFullTraceAlgebra T v g⟩ :
        jointFullTraceAlgebra (R := R) T) ^ 2 =
        incl ⟨(T v).trace g ^ 2, hsq (sq_mem_jointSquareAlgebra T v g)⟩ := Subtype.ext rfl
    rw [hval]
    exact DFunLike.congr_fun hcomp ⟨(T v).trace g ^ 2, hsq (sq_mem_jointSquareAlgebra T v g)⟩
  refine ⟨ψ, ρ, hcomp, hpin, hss, hρ, hρsq, ?_, ?_⟩
  · intro v₁ v₂ g₁ g₂ hmatch
    rw [hρ v₁ g₁, hρ v₂ g₂]
    congr 1
    exact Subtype.ext hmatch
  · intro v₁ v₂ g₁ g₂ hmatch
    rw [hρsq v₁ g₁, hρsq v₂ g₂]
    congr 2
    exact Subtype.ext hmatch

/-- Multi-vertex deck-displacement-zero realization preserving paired (`PGL₂`) characters,
`ker (δ v)` traces, shared central elements across vertices, and all pin denominators
(F l.3095–3145, X l.2130–2160). -/
theorem exists_joint_specialLinearReps_of_deckZeroPoint {M : V → Type*} [∀ v, CommGroup (M v)]
    (T : ∀ v, RankTwoTrace (Γ v) A) (δ : ∀ v, Γ v →* M v)
    (h2 : ∀ x : A, 2 * x = 0 → x = 0) (hdet : ∀ v g, (T v).twiceDet g = 2)
    (χ : jointDeckZeroSubalgebra (R := R) T δ →+* K) :
    let ιK := algebraMap K (AlgebraicClosure K)
    let incl :=
      (Subalgebra.inclusion
        (jointDeckZeroSubalgebra_le_jointFullTraceAlgebra (R := R) T δ)).toRingHom
    ∃ (ψ : jointFullTraceAlgebra (R := R) T →+* AlgebraicClosure K)
      (ρ : ∀ v, Γ v →* SpecialLinearGroup (Fin 2) (AlgebraicClosure K)),
      ψ.comp incl = ιK.comp χ ∧
      (pinDenominators ψ).comap incl = pinDenominators χ ∧
      (∀ v, (Representation.ofGL (SpecialLinearGroup.toGL.comp (ρ v))).IsSemisimpleRepresentation) ∧
      (∀ v g, (adRep (ρ v)).character g =
        ιK (χ ⟨(T v).pairedTrace g,
          Algebra.subset_adjoin (Set.mem_iUnion.mpr ⟨v, ⟨[g, g⁻¹], by simp, by
            simp [RankTwoTrace.pairedTrace]⟩⟩)⟩)) ∧
      (∀ v (g : (δ v).ker), (ρ v g.val).val.trace =
        ιK (χ ⟨(T v).trace g.val,
          Algebra.subset_adjoin (Set.mem_iUnion.mpr
            ⟨v, ⟨[g.val], by simp [MonoidHom.mem_ker.mp g.property], by simp⟩⟩)⟩)) ∧
      (∀ v₁ v₂ (g₁ : Γ v₁) (g₂ : Γ v₂),
        (T v₁).pairedTrace g₁ = (T v₂).pairedTrace g₂ →
          (adRep (ρ v₁)).character g₁ = (adRep (ρ v₂)).character g₂) := by
  intro ιK incl
  have hsq := jointSquareAlgebra_le_jointDeckZeroSubalgebra (R := R) T δ h2 hdet
  have hle := jointDeckZeroSubalgebra_le_jointFullTraceAlgebra (R := R) T δ
  obtain ⟨ψ, ρ, hcomp, hpin, hss, hρ, hρsq, _, _⟩ :=
    exists_joint_specialLinearReps_of_subalgebraPoint T hsq hle hdet χ
  refine ⟨ψ, ρ, hcomp, hpin, hss, ?_, ?_, ?_⟩
  · intro v g
    rw [adRep_character, hρsq v g]
    congr 2
    exact Subtype.ext ((T v).pairedTrace_eq_sq h2 (hdet v) g).symm
  · intro v g
    rw [hρ v g.val]
    exact DFunLike.congr_fun hcomp
      ⟨(T v).trace g.val,
        Algebra.subset_adjoin (Set.mem_iUnion.mpr
          ⟨v, ⟨[g.val], by simp [MonoidHom.mem_ker.mp g.property], by simp⟩⟩)⟩
  · intro v₁ v₂ g₁ g₂ hmatch
    rw [adRep_character, adRep_character, hρsq v₁ g₁, hρsq v₂ g₂]
    congr 2
    apply Subtype.ext
    change (T v₁).trace g₁ ^ 2 = (T v₂).trace g₂ ^ 2
    rw [← (T v₁).pairedTrace_eq_sq h2 (hdet v₁) g₁, ← (T v₂).pairedTrace_eq_sq h2 (hdet v₂) g₂]
    exact hmatch

/-- Compatibility of `Character.oneColorDenominators` with integral pin-denominator lifting:
if a `ℚ`-algebra evaluation `ev : MvPolynomial (W × ℤ) ℚ →ₐ[ℚ] B` specialized at `χ : B →+* K`
agrees with `oneColorPin p`, then every `f ∈ oneColorDenominators p` evaluates to a pin denominator
of `χ`, and therefore remains nonzero under any integral lift `ψ` over `AlgebraicClosure K`
(F l.3124–3150, X l.2014–2024). -/
theorem oneColorDenominators_mem_pinDenominators {W B C : Type*} [CommRing B] [CommRing C]
    [Algebra ℚ B] (p : W → K) (ev : MvPolynomial (W × ℤ) ℚ →ₐ[ℚ] B)
    (χ : B →+* K) (incl : B →+* C) (ψ : C →+* AlgebraicClosure K)
    (hpin : (pinDenominators ψ).comap incl = pinDenominators χ)
    (hev : ∀ (w : W) (n : ℤ), χ (ev (MvPolynomial.X (w, n))) = if n = 0 then p w else 0)
    {f : MvPolynomial (W × ℤ) ℚ} (hf : f ∈ oneColorDenominators p) :
    ev f ∈ pinDenominators χ ∧ ψ (incl (ev f)) ≠ 0 := by
  have hcomp : χ.comp ev.toRingHom = (oneColorPin p).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp [oneColorPin]
    · rintro ⟨w, n⟩
      simpa [oneColorPin] using hev w n
  have hmem : ev f ∈ pinDenominators χ := by
    change (χ.comp ev.toRingHom) f ≠ 0
    rw [hcomp]
    exact hf.2
  refine ⟨hmem, ?_⟩
  have hmem' : ev f ∈ (pinDenominators ψ).comap incl := by rwa [hpin]
  exact hmem'

end MultiVertexRealization

/-! ## Section 4: Width regularization, bar-length cap compression, and localization pipeline
(F l.2805–2933, 3061–3079, 3155–3179) -/

section WidthCapCompression

variable {k : Type} [CommRing k] {C : DGCat k} {M : C.RightModule} {L : C.LeftModule}

/-- Scalar multiplication by `c : k` packaged as a `FilteredBarEnd M L` on `DGCat.barTensor M L`
(F l.3061–3079). -/
def FilteredBarEnd.scalar (M : C.RightModule) (L : C.LeftModule) (c : k) : FilteredBarEnd M L where
  toFun := algebraMap k (Module.End k (DGCat.barTensor M L).V) c
  comm x := by
    change c • (DGCat.barTensor M L).d x = (DGCat.barTensor M L).d (c • x)
    rw [map_smul]
  preservesLength n x hx := Submodule.smul_mem _ c hx

/-- On total bar cohomology `H*(barTensor M L)`, `FilteredBarEnd.scalar M L c` acts as scalar
multiplication by `c`. -/
theorem FilteredBarEnd.scalar_mapH (M : C.RightModule) (L : C.LeftModule) (c : k) :
    (FilteredBarEnd.scalar M L c).mapH =
      algebraMap k (Module.End k (DGCat.barTensor M L).H) c := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  rfl

/-- On every associated graded cohomology `H*(F_n / F_{n-1})`, `FilteredBarEnd.scalar M L c` acts as
scalar multiplication by `c`. -/
theorem FilteredBarEnd.scalar_associatedGradedMapH (M : C.RightModule) (L : C.LeftModule)
    (c : k) (n : ℕ) :
    (FilteredBarEnd.scalar M L c).associatedGradedMapH n =
      algebraMap k (Module.End k (barAssociatedGraded M L n).H) c := by
  refine LinearMap.ext fun ξ => ?_
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  induction x using Submodule.Quotient.induction_on with
  | H y => rfl

/-- **Cap-compression invertibility from an associated-graded unit modulo a nilpotent ideal**
(F l.2805–2933, 3061–3079, 3155–3179):
if a filtered bar endomorphism `Φ` agrees on every associated graded cohomology `H*(F_n / F_{n-1})`
with scalar multiplication by `c : k`, and `c` is a unit modulo an ideal `I` acting locally
nilpotently on `H*(barTensor M L)`, then `Φ.mapH` is a unit in `Module.End k (barTensor M L).H`
(hence bijective), with `algebraMap c - Φ.mapH` killing level `n` at power `n + 1`. -/
theorem FilteredBarEnd.isUnit_mapH_of_associatedGraded_unit_mod (Φ : FilteredBarEnd M L)
    (I : Ideal k) (c : k) (hc : IsUnit (Ideal.Quotient.mk I c))
    (hI : I ≤ nilScalarIdeal k (DGCat.barTensor M L).H)
    (hgr : ∀ n, Φ.associatedGradedMapH n =
      algebraMap k (Module.End k (barAssociatedGraded M L n).H) c) :
    IsUnit Φ.mapH ∧ Function.Bijective Φ.mapH ∧
      ∀ n, ∀ ξ ∈ (barCohomologyFiltration M L).piece n,
        ((algebraMap k (Module.End k (DGCat.barTensor M L).H) c - Φ.mapH) ^ (n + 1)) ξ = 0 := by
  let S := FilteredBarEnd.scalar M L c
  have hgr' : ∀ n, S.associatedGradedMapH n = Φ.associatedGradedMapH n := fun n =>
    (FilteredBarEnd.scalar_associatedGradedMapH M L c n).trans (hgr n).symm
  have hnil : ∀ ξ : (DGCat.barTensor M L).H,
      ∃ N : ℕ, ((algebraMap k (Module.End k (DGCat.barTensor M L).H) c - Φ.mapH) ^ N) ξ = 0 := by
    simpa only [S, FilteredBarEnd.scalar_mapH M L c] using
      FilteredBarEnd.mapH_sub_locallyNilpotent S Φ hgr'
  have hcU : IsUnit (algebraMap k (Module.End k (DGCat.barTensor M L).H) c) :=
    isUnit_end_of_unit_mod_of_nil I c hc hI
  have hcomm : Commute (hcU.unit : Module.End k (DGCat.barTensor M L).H)
      (algebraMap k (Module.End k (DGCat.barTensor M L).H) c - Φ.mapH) := by
    rw [IsUnit.unit_spec]
    exact Algebra.commutes c _
  have hΦU : IsUnit Φ.mapH := by
    simpa only [IsUnit.unit_spec, sub_sub_cancel] using
      isUnit_unit_sub hcU.unit
        (algebraMap k (Module.End k (DGCat.barTensor M L).H) c - Φ.mapH) hcomm hnil
  refine ⟨hΦU, (Module.End.isUnit_iff _).mp hΦU, fun n ξ hξ => ?_⟩
  simpa only [S, FilteredBarEnd.scalar_mapH M L c] using
    FilteredBarEnd.mapH_sub_pow_kills S Φ hgr' n hξ

/-- **Width-regularized paired leading unit on bar-length-filtered cap-compression cohomology**
(F l.2805–2933, 3061–3079, 3155–3179):
if `pos, neg : PoleSeries k (m / 2)` (with `2 * (m / 2) = m`) have leading coefficients invertible
modulo `I (m - 2)` where `I (m - 2)` acts locally nilpotently on `H*(barTensor M L)`, then any
filtered bar endomorphism `Φ` whose associated graded action on `H*(F_n / F_{n-1})` equals the
paired leading coefficient `(PoleSeries.pairedBalancedSweep hm pos neg).leading` acts invertibly
and bijectively on `H*(barTensor M L)`. -/
theorem FilteredBarEnd.isUnit_mapH_of_pairedBalancedSweep (Φ : FilteredBarEnd M L)
    (I : ℕ → Ideal k) {m : ℕ} (hm : 2 * (m / 2) = m)
    (pos neg : PoleSeries k (m / 2))
    (hpos : IsUnit (Ideal.Quotient.mk (I (m - 2)) pos.leading))
    (hneg : IsUnit (Ideal.Quotient.mk (I (m - 2)) neg.leading))
    (hI : I (m - 2) ≤ nilScalarIdeal k (DGCat.barTensor M L).H)
    (hgr : ∀ n, Φ.associatedGradedMapH n =
      algebraMap k (Module.End k (barAssociatedGraded M L n).H)
        (PoleSeries.pairedBalancedSweep hm pos neg).leading) :
    IsUnit Φ.mapH ∧ Function.Bijective Φ.mapH := by
  have h := Φ.isUnit_mapH_of_associatedGraded_unit_mod (I (m - 2))
    (PoleSeries.pairedBalancedSweep hm pos neg).leading
    (pairedBalancedSweep_leading_isUnit_mod I hm pos neg hpos hneg) hI hgr
  exact ⟨h.1, h.2.1⟩

/-- **Width regularization (`TensorInvertible` stacking traces) → cap-compression bijectivity on
`H*(barTensor M L)`** (F l.2805–2933, 3061–3079): given `UnitScalars`, a monoidal ideal `J`,
balanced width `m`, `TensorInvertible` passages `posPass` and `negPass`, and `FilteredBarEnd` cap
compression data, combines `width_regularization_paired_unit` with `FilteredBarEnd` cap
compression. -/
theorem FilteredBarEnd.isUnit_mapH_of_width_regularization
    {D : Type*} [Category* D] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]
    [Linear k D] [MonoidalLinear k D]
    (S : UnitScalars k D) (J : MonoidalIdeal D) (I : ℕ → Ideal k) {m : ℕ}
    (hm : 2 * (m / 2) = m)
    (hJI : ∀ e : 𝟙_ D ⟶ 𝟙_ D, J.mem e → S.eval e ∈ I (m - 2))
    (posPass negPass : Fin (m / 2) → PoleSeries k 1)
    {Bpos Bneg : D} (Tpos : TensorInvertible J Bpos) (Tneg : TensorInvertible J Bneg)
    (fpos : ModIso J Bpos Bpos) (fneg : ModIso J Bneg Bneg)
    (hposCone : (∏ j : Fin (m / 2), (posPass j).leading) -
      S.eval (Tpos.stackTrace fpos.hom) ∈ I (m - 2))
    (hnegCone : (∏ j : Fin (m / 2), (negPass j).leading) -
      S.eval (Tneg.stackTrace fneg.hom) ∈ I (m - 2))
    (hM : ∀ r ∈ I (m - 2), ∀ ξ : (DGCat.barTensor M L).H, r • ξ = 0)
    (Φ : FilteredBarEnd M L)
    (hgr : ∀ n, Φ.associatedGradedMapH n =
      algebraMap k (Module.End k (barAssociatedGraded M L n).H)
        (PoleSeries.pairedBalancedSweep hm
          (PoleSeries.finProd posPass) (PoleSeries.finProd negPass)).leading) :
    IsUnit Φ.mapH ∧ Function.Bijective Φ.mapH := by
  have hw := width_regularization_paired_unit S J I hm hJI posPass negPass Tpos Tneg fpos fneg
    hposCone hnegCone
  have hmod := hw.2.2.2.2.2 (DGCat.barTensor M L).H hM
  let c := (PoleSeries.pairedBalancedSweep hm
    (PoleSeries.finProd posPass) (PoleSeries.finProd negPass)).leading
  have hgr' : ∀ n, (FilteredBarEnd.scalar M L c).associatedGradedMapH n =
      Φ.associatedGradedMapH n := fun n =>
    (FilteredBarEnd.scalar_associatedGradedMapH M L c n).trans (hgr n).symm
  have hnil : ∀ ξ : (DGCat.barTensor M L).H,
      ∃ N : ℕ, ((algebraMap k (Module.End k (DGCat.barTensor M L).H) c - Φ.mapH) ^ N) ξ = 0 := by
    simpa only [FilteredBarEnd.scalar_mapH M L c] using
      FilteredBarEnd.mapH_sub_locallyNilpotent (FilteredBarEnd.scalar M L c) Φ hgr'
  have hΦU : IsUnit Φ.mapH := by
    simpa only [c, sub_sub_cancel] using
      hmod.2 (algebraMap k (Module.End k (DGCat.barTensor M L).H) c - Φ.mapH)
        (Algebra.commutes c _) hnil
  exact ⟨hΦU, (Module.End.isUnit_iff _).mp hΦU⟩

/-- Any pairwise-commuting family of filtered bar endomorphisms automatically satisfies
`PairwiseCommuting` with any family of scalar endomorphisms `FilteredBarEnd.scalar M L (c i)`. -/
theorem pairwiseCommuting_with_scalar {ι : Type*} (Φ : ι → FilteredBarEnd M L) (c : ι → k)
    (hΦ : ∀ i j, Commute (Φ i).mapH (Φ j).mapH) :
    PairwiseCommuting Φ (fun i => FilteredBarEnd.scalar M L (c i)) := by
  refine ⟨hΦ, fun i j => ?_, fun i j => ?_⟩
  · rw [FilteredBarEnd.scalar_mapH, FilteredBarEnd.scalar_mapH]
    exact (Commute.all (c i) (c j)).map (algebraMap k (Module.End k (DGCat.barTensor M L).H))
  · rw [FilteredBarEnd.scalar_mapH]
    exact (Algebra.commutes (c j) (Φ i).mapH).symm

/-- Evaluating a multivariate polynomial at `FilteredBarEnd.scalar M L (c i)` equals scalar
multiplication by `MvPolynomial.eval c p` on `H*(barTensor M L)`. -/
theorem evalBarEndRight_scalar {ι : Type*} {Φ : ι → FilteredBarEnd M L} (c : ι → k)
    (hcomm : PairwiseCommuting Φ (fun i => FilteredBarEnd.scalar M L (c i)))
    (p : MvPolynomial ι k) :
    evalBarEndRight hcomm p =
      algebraMap k (Module.End k (DGCat.barTensor M L).H) (MvPolynomial.eval c p) := by
  have heq : evalBarEndRight hcomm =
      (Algebra.ofId k (Module.End k (DGCat.barTensor M L).H)).comp (MvPolynomial.aeval c) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [FilteredBarEnd.scalar_mapH]
  exact AlgHom.congr_fun heq p

/-- **Multivariate polynomial width-unit invertibility on bar cohomology**
(F l.2920–2933, 3061–3079, 3161–3176):
if a pairwise-commuting family `Φ : ι → FilteredBarEnd M L` agrees on every `H*(F_n / F_{n-1})`
with scalars `c : ι → k`, and `I ≤ nilScalarIdeal k (barTensor M L).H`, then every polynomial `p`
whose evaluation `MvPolynomial.eval c p` is a unit modulo `I` acts as a unit (and bijectively)
on `H*(barTensor M L)`. -/
theorem isUnit_evalBarEnd_of_unit_mod_of_associatedGraded {ι : Type*}
    (Φ : ι → FilteredBarEnd M L) (c : ι → k)
    (hcomm : PairwiseCommuting Φ (fun i => FilteredBarEnd.scalar M L (c i)))
    (hgr : ∀ i n, (Φ i).associatedGradedMapH n =
      algebraMap k (Module.End k (barAssociatedGraded M L n).H) (c i))
    (I : Ideal k) (hI : I ≤ nilScalarIdeal k (DGCat.barTensor M L).H)
    (p : MvPolynomial ι k) (hp : IsUnit (Ideal.Quotient.mk I (MvPolynomial.eval c p))) :
    IsUnit (evalBarEndLeft hcomm p) ∧ Function.Bijective (evalBarEndLeft hcomm p) := by
  have hgr' : ∀ i n, (Φ i).associatedGradedMapH n =
      (FilteredBarEnd.scalar M L (c i)).associatedGradedMapH n := fun i n =>
    (hgr i n).trans (FilteredBarEnd.scalar_associatedGradedMapH M L (c i) n).symm
  have hR : IsUnit (evalBarEndRight hcomm p) := by
    rw [evalBarEndRight_scalar c hcomm p]
    exact isUnit_end_of_unit_mod_of_nil I (MvPolynomial.eval c p) hp hI
  have hL : IsUnit (evalBarEndLeft hcomm p) :=
    (isUnit_evalBarEndLeft_iff_right hcomm hgr' p).mpr hR
  exact ⟨hL, (Module.End.isUnit_iff _).mp hL⟩

/-- **Localization invariance when every denominator in `S` is a width-regularized unit modulo a
locally nilpotent lower-width ideal** (F l.2920–2933, 3061–3079, 3161–3176):
if every `p ∈ S` evaluates at `c` to a unit modulo `I` (with `I ≤ nilScalarIdeal k H*(Bar)`), then
`H*(barTensor M L)` is already `S(H*(Φ))`-local, giving a canonical `InsertionAlg`-linear
equivalence `H*(Bar) ≃ₗ H*(Bar)[S(H*(Φ))⁻¹]`. -/
def localizedBarCohomologyEquivSelf {ι : Type*}
    (Φ : ι → FilteredBarEnd M L) (c : ι → k)
    (hcomm : PairwiseCommuting Φ (fun i => FilteredBarEnd.scalar M L (c i)))
    (hgr : ∀ i n, (Φ i).associatedGradedMapH n =
      algebraMap k (Module.End k (barAssociatedGraded M L n).H) (c i))
    (I : Ideal k) (hI : I ≤ nilScalarIdeal k (DGCat.barTensor M L).H)
    (S : Submonoid (MvPolynomial ι k))
    (hS : ∀ p ∈ S, IsUnit (Ideal.Quotient.mk I (MvPolynomial.eval c p))) :
    (DGCat.barTensor M L).H ≃ₗ[InsertionAlg Φ (fun i => FilteredBarEnd.scalar M L (c i)) hcomm]
      LocalizedModule (S.map (evalInsertionLeft hcomm).toMonoidHom) (DGCat.barTensor M L).H := by
  let S₁ := S.map (evalInsertionLeft hcomm).toMonoidHom
  have hloc : IsLocalizedModule S₁
      (LinearMap.id : (DGCat.barTensor M L).H →ₗ[
        InsertionAlg Φ (fun i => FilteredBarEnd.scalar M L (c i)) hcomm]
        (DGCat.barTensor M L).H) := by
    refine ⟨fun s => ?_, fun y => ⟨⟨y, 1⟩, by simp⟩, fun h => ⟨1, by simpa using h⟩⟩
    obtain ⟨p, hp, hps⟩ := Submonoid.mem_map.mp s.property
    have hu : IsUnit (evalBarEndLeft hcomm p) :=
      (isUnit_evalBarEnd_of_unit_mod_of_associatedGraded Φ c hcomm hgr I hI p (hS p hp)).1
    obtain ⟨u, hu_eq⟩ := hu
    let invMap : Module.End (InsertionAlg Φ (fun i => FilteredBarEnd.scalar M L (c i)) hcomm)
        (DGCat.barTensor M L).H :=
      { toFun := (↑u⁻¹ : Module.End k (DGCat.barTensor M L).H)
        map_add' := map_add _
        map_smul' := fun a x => by
          change (↑u⁻¹ : Module.End k _) (a.toSub.val x) =
            a.toSub.val ((↑u⁻¹ : Module.End k _) x)
          have hc : Commute (u : Module.End k _) a.toSub.val := by
            rw [hu_eq]
            exact (Commute.all (evalInsertionLeft hcomm p) a).map InsertionAlg.toEndAlgHom
          exact congrArg (fun f : Module.End k (DGCat.barTensor M L).H => f x)
            hc.units_inv_left.eq }
    have hs_eq : s.val.toSub.val = (u : Module.End k _) := by
      rw [← hps]
      exact hu_eq.symm
    refine ⟨⟨algebraMap _ (Module.End _ (DGCat.barTensor M L).H) s.val, invMap, ?_, ?_⟩, rfl⟩
    · apply LinearMap.ext
      intro x
      change s.val.toSub.val ((↑u⁻¹ : Module.End k _) x) = x
      rw [hs_eq]
      exact congrArg (fun f : Module.End k (DGCat.barTensor M L).H => f x) u.mul_inv
    · apply LinearMap.ext
      intro x
      change (↑u⁻¹ : Module.End k _) (s.val.toSub.val x) = x
      rw [hs_eq]
      exact congrArg (fun f : Module.End k (DGCat.barTensor M L).H => f x) u.inv_mul
  exact (IsLocalizedModule.iso S₁ (LinearMap.id : (DGCat.barTensor M L).H →ₗ[_] _)).symm

/-- **Two-family cap-compression transfer with width-regularized units**
(F l.2920–2933, 3061–3079, 3161–3176):
if two pairwise-commuting filtered insertion families `Φ₁, Φ₂` agree on `H*(F_n / F_{n-1})`, and a
polynomial `p` evaluates at `Φ₁` to a scalar unit modulo `I ≤ nilScalarIdeal k H*(Bar)` (such as a
paired balanced sweep leading coefficient), then `p(H*(Φ₁))` and `p(H*(Φ₂))` are both units on
`H*(barTensor M L)`, and localizing at any multiplicative set `S` yields canonically isomorphic
modules `H*(Bar)[S(H*(Φ₁))⁻¹] ≃ₗ H*(Bar)[S(H*(Φ₂))⁻¹]`. -/
theorem width_unit_cap_compression_transfer {ι : Type*}
    {Φ₁ Φ₂ : ι → FilteredBarEnd M L}
    (hcomm : PairwiseCommuting Φ₁ Φ₂)
    (hgr : ∀ i n, (Φ₁ i).associatedGradedMapH n = (Φ₂ i).associatedGradedMapH n)
    (I : Ideal k) (hI : I ≤ nilScalarIdeal k (DGCat.barTensor M L).H)
    (p : MvPolynomial ι k) (c : k) (hc : IsUnit (Ideal.Quotient.mk I c))
    (hp₁ : evalBarEndLeft hcomm p = algebraMap k (Module.End k (DGCat.barTensor M L).H) c)
    (S : Submonoid (MvPolynomial ι k)) :
    IsUnit (evalBarEndLeft hcomm p) ∧
    IsUnit (evalBarEndRight hcomm p) ∧
    Function.Bijective (evalBarEndRight hcomm p) ∧
    Nonempty (LocalizedModule (S.map (evalInsertionLeft hcomm).toMonoidHom)
        (DGCat.barTensor M L).H ≃ₗ[InsertionAlg Φ₁ Φ₂ hcomm]
      LocalizedModule (S.map (evalInsertionRight hcomm).toMonoidHom)
        (DGCat.barTensor M L).H) := by
  have hL : IsUnit (evalBarEndLeft hcomm p) := by
    rw [hp₁]
    exact isUnit_end_of_unit_mod_of_nil I c hc hI
  have hR : IsUnit (evalBarEndRight hcomm p) :=
    (isUnit_evalBarEndLeft_iff_right hcomm hgr p).mp hL
  exact ⟨hL, hR, (Module.End.isUnit_iff _).mp hR, ⟨localizedBarCohomologyEquiv hcomm hgr S⟩⟩

end WidthCapCompression

section AbstractFiltrationLocalization

variable {A M N D : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N] [Monoid D]

/-- On any `A`-module `M` where an ideal `I` acts locally nilpotently, any multiplicative set `S`
of units modulo `I` acts invertibly, so `M` is already `S`-local (F l.2805–2933, 3155–3179). -/
theorem isLocalizedModule_id_of_unit_mod_of_nil (I : Ideal A) (hI : I ≤ nilScalarIdeal A M)
    (S : Submonoid A) (hS : ∀ s ∈ S, IsUnit (Ideal.Quotient.mk I s)) :
    IsLocalizedModule S (LinearMap.id : M →ₗ[A] M) := by
  refine ⟨fun s => ?_, fun y => ⟨⟨y, 1⟩, by simp⟩, fun h => ⟨1, by simpa using h⟩⟩
  exact isUnit_end_of_unit_mod_of_nil I s.val (hS s.val s.property) hI

/-- **Filtration-lowering localization transfer on arbitrary modules**
(F l.2920–2933, 3069–3079, 3155–3179):
if `left, right : D →* A` differ on every `d ∈ S` by an endomorphism that kills `F.piece 0` and
lowers `F.piece (n + 1)` into `F.piece n` for an exhaustive `LengthFiltration F`, then:
1. `f : M →ₗ[A] N` is a localization at `S.map left` iff it is a localization at `S.map right`.
2. If in addition `I ≤ nilScalarIdeal A M` and `left d` is a unit modulo `I` for all `d ∈ S`, then
   `right d` acts as a unit on `M` for all `d ∈ S` and `M` is already `(S.map right)`-local. -/
theorem isLocalizedModule_iff_of_filtrationLowering
    (F : LengthFiltration (R := A) M) (S : Submonoid D) (left right : D →* A)
    (hzero : ∀ d ∈ S, ∀ x ∈ F.piece 0, (left d - right d) • x = 0)
    (hlower : ∀ d ∈ S, ∀ n x, x ∈ F.piece (n + 1) → (left d - right d) • x ∈ F.piece n)
    (f : M →ₗ[A] N) :
    IsLocalizedModule (S.map left) f ↔ IsLocalizedModule (S.map right) f := by
  have hnil : ∀ d ∈ S, ∀ x : M, ∃ n : ℕ, (left d - right d) ^ n • x = 0 := by
    intro d hd x
    obtain ⟨n, hn⟩ := F.locallyNilpotent (algebraMap A (Module.End A M) (left d - right d))
      (hzero d hd) (hlower d hd) x
    refine ⟨n, ?_⟩
    simpa only [← map_pow, Module.algebraMap_end_apply] using hn
  constructor
  · intro _
    exact isLocalizedModule_right_of_left S left right f hnil
  · intro _
    refine isLocalizedModule_right_of_left S right left f fun d hd x => ?_
    obtain ⟨n, hn⟩ := hnil d hd x
    refine ⟨n, ?_⟩
    rw [← neg_sub (left d) (right d), neg_pow, mul_smul, hn, smul_zero]

/-- If `left d` is a unit modulo a locally nilpotent ideal `I` for every `d ∈ S` and
`left d - right d` lowers an exhaustive `LengthFiltration`, then `right d` acts bijectively on `M`
and `M` is already `(S.map right)`-local (F l.2920–2933, 3069–3079, 3155–3179). -/
theorem isLocalizedModule_right_id_of_unit_mod_of_filtrationLowering
    (F : LengthFiltration (R := A) M) (I : Ideal A) (hI : I ≤ nilScalarIdeal A M)
    (S : Submonoid D) (left right : D →* A)
    (hunit : ∀ d ∈ S, IsUnit (Ideal.Quotient.mk I (left d)))
    (hzero : ∀ d ∈ S, ∀ x ∈ F.piece 0, (left d - right d) • x = 0)
    (hlower : ∀ d ∈ S, ∀ n x, x ∈ F.piece (n + 1) → (left d - right d) • x ∈ F.piece n) :
    (∀ d ∈ S, IsUnit (algebraMap A (Module.End A M) (right d))) ∧
    IsLocalizedModule (S.map right) (LinearMap.id : M →ₗ[A] M) := by
  have hleft_loc : IsLocalizedModule (S.map left) (LinearMap.id : M →ₗ[A] M) := by
    refine isLocalizedModule_id_of_unit_mod_of_nil I hI (S.map left) ?_
    rintro _ ⟨d, hd, rfl⟩
    exact hunit d hd
  have hright_loc : IsLocalizedModule (S.map right) (LinearMap.id : M →ₗ[A] M) :=
    (isLocalizedModule_iff_of_filtrationLowering F S left right hzero hlower LinearMap.id).mp
      hleft_loc
  refine ⟨fun d hd => ?_, hright_loc⟩
  exact IsLocalizedModule.map_units (S := S.map right) (LinearMap.id : M →ₗ[A] M)
    ⟨right d, Submonoid.mem_map_of_mem right hd⟩

end AbstractFiltrationLocalization

/-! ## Section 5: Collision completion, finite-order nilpotent reduction, and inverse-limit transfer
(F l.2153–2171, 2524–2559, 2812–2827) -/

section CollisionCompletionWiring

variable {R : Type*} [CommRing R]

/-- Compatible embedding of a pole-cleared `PoleSeries R m` (at any clearing exponent `N ≥ m`)
into the ordered formal completion `OrderedCompletion (X : R[X])` via `PoleSeries.clearedModQuot`
(F l.2153–2171, 2524–2559). -/
def PoleSeries.toOrderedCompletion {m : ℕ} (F : PoleSeries R m) (N : ℕ) (hN : m ≤ N) :
    OrderedCompletion (Polynomial.X : R[X]) where
  val n := F.clearedModQuot N hN n
  property n := by
    change collisionTrunc (Polynomial.X : R[X]) n
        (Ideal.Quotient.mk (R[X] ∙ (Polynomial.X ^ (n + 1)))
          (PowerSeries.trunc (n + 1) (PowerSeries.X ^ (N - m) * F.numerator))) =
      Ideal.Quotient.mk (R[X] ∙ (Polynomial.X ^ n))
        (PowerSeries.trunc n (PowerSeries.X ^ (N - m) * F.numerator))
    rw [collisionTrunc_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    set P := PowerSeries.X ^ (N - m) * F.numerator
    refine ⟨Polynomial.C (PowerSeries.coeff n P), ?_⟩
    ext r
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, PowerSeries.coeff_trunc,
      Polynomial.coeff_X_pow_mul']
    by_cases hr : r < n
    · have hr1 : r < n + 1 := Nat.lt_succ_of_lt hr
      have hge : ¬ n ≤ r := Nat.not_le.mpr hr
      simp [hr, hr1, hge]
    · by_cases heq : r = n
      · subst heq
        simp
      · have hgt : n < r := lt_of_le_of_ne (Nat.le_of_not_gt hr) (Ne.symm heq)
        have hr1 : ¬ r < n + 1 := by omega
        have hge : n ≤ r := Nat.le_of_lt hgt
        have hne : r - n ≠ 0 := by omega
        simp [hr, hr1, hge, Polynomial.coeff_C, hne]

theorem PoleSeries.toOrderedCompletion_proj {m : ℕ} (F : PoleSeries R m) (N : ℕ) (hN : m ≤ N)
    (n : ℕ) :
    OrderedCompletion.proj (Polynomial.X : R[X]) n (F.toOrderedCompletion N hN) =
      F.clearedModQuot N hN n :=
  rfl

/-- Equality in `OrderedCompletion X` determines every recovered Laurent coefficient and the full
Laurent series of a `PoleSeries` uniquely (F l.2153–2171, 2524–2559). -/
theorem PoleSeries.coeff_eq_of_toOrderedCompletion_eq {m n : ℕ}
    (F : PoleSeries R m) (G : PoleSeries R n) {N : ℕ} (hm : m ≤ N) (hn : n ≤ N)
    (heq : F.toOrderedCompletion N hm = G.toOrderedCompletion N hn) (j : ℤ) :
    F.coeff j = G.coeff j := by
  let M : ℕ := (j + N).toNat + 1
  have hM : F.clearedModQuot N hm M = G.clearedModQuot N hn M :=
    congrArg (OrderedCompletion.proj (Polynomial.X : R[X]) M) heq
  exact PoleSeries.coeff_eq_of_clearedModQuot_eq F G hm hn hM (by omega)

/-- Equality in `OrderedCompletion X` implies equality of underlying Laurent series. -/
theorem PoleSeries.toLaurent_eq_of_toOrderedCompletion_eq {m n : ℕ}
    (F : PoleSeries R m) (G : PoleSeries R n) {N : ℕ} (hm : m ≤ N) (hn : n ≤ N)
    (heq : F.toOrderedCompletion N hm = G.toOrderedCompletion N hn) :
    F.toLaurent = G.toLaurent := by
  apply HahnSeries.coeff_injective
  ext j
  rw [PoleSeries.toLaurent_coeff, PoleSeries.toLaurent_coeff]
  exact PoleSeries.coeff_eq_of_toOrderedCompletion_eq F G hm hn heq j

/-- In `OrderedCompletion (X - C z)`, the product of linear pole factors `(X - C p.center)` for any
list of `LinearPassage`s whose centers are separated from `z` by units is a unit
(F l.2153–2171, 2812–2824). -/
theorem linearPassage_listProd_isUnit_of_separated (z : R)
    (passages : List (LinearPassage R (OrderedCompletion (X - C z))))
    (hsep : ∀ p ∈ passages, IsUnit (z - p.center)) :
    IsUnit (algebraMap R[X] (OrderedCompletion (X - C z))
      (passages.map (fun p => X - C p.center)).prod) := by
  induction passages with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    have hp : IsUnit (algebraMap R[X] (OrderedCompletion (X - C z)) (X - C p.center)) :=
      OrderedCompletion.isUnit_of_isCoprime (isCoprime_X_sub_C (hsep p List.mem_cons_self))
    exact hp.mul (ih fun q hq => hsep q (List.mem_cons_of_mem p hq))

/-- In `OrderedCompletion (X - C z)`, the unregularized composite of separated-center
`LinearPassage`s is uniquely recovered from the regular numerator composite via the unit inverse of
the pole product (F l.2153–2171, 2812–2824). -/
theorem linearPassage_listProd_op_eq_of_separated (z : R)
    (passages : List (LinearPassage R (OrderedCompletion (X - C z))))
    (hsep : ∀ p ∈ passages, IsUnit (z - p.center)) :
    let u := (linearPassage_listProd_isUnit_of_separated z passages hsep).unit
    (passages.map (·.op)).prod = (↑u⁻¹ : OrderedCompletion (X - C z)) *
      (passages.map (·.numerator)).prod := by
  intro u
  have hreg := linearPassage_listProd_regularized passages
  have hu : (u : OrderedCompletion (X - C z)) =
      algebraMap R[X] (OrderedCompletion (X - C z))
        (passages.map (fun p => X - C p.center)).prod :=
    (linearPassage_listProd_isUnit_of_separated z passages hsep).unit_spec
  rw [← hu] at hreg
  calc
    (passages.map (·.op)).prod
      = (↑u⁻¹ : OrderedCompletion (X - C z)) *
          ((u : OrderedCompletion (X - C z)) * (passages.map (·.op)).prod) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑u⁻¹ : OrderedCompletion (X - C z)) * (passages.map (·.numerator)).prod := by
        rw [hreg]

/-- On any `R[X]`-module `M` annihilated by `p ^ n` (in particular, any `CollisionQuotient (p ^ n)`-
module), the ideal `Ideal.span {p}` acts locally nilpotently (F l.2153–2171). -/
theorem span_le_nilScalarIdeal_of_pow_smul_eq_zero {M : Type*} [AddCommGroup M] [Module R[X] M]
    (p : R[X]) (n : ℕ) (hpow : ∀ x : M, p ^ n • x = 0) :
    Ideal.span {p} ≤ nilScalarIdeal R[X] M := by
  intro f hf x
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
  refine ⟨n, ?_⟩
  rw [← map_pow, Module.algebraMap_end_apply, mul_pow, mul_comm (p ^ n), mul_smul, hpow x,
    smul_zero]

/-- **Finite-order nilpotent cone / perturbation invertibility** (F l.2153–2171, 2920–2933,
3161–3176):
on any `R[X]`-module `M` annihilated by `p ^ n`, any factor `q : R[X]` coprime to `p` remains a
unit in `Module.End R[X] M` after subtracting any locally nilpotent `R[X]`-linear endomorphism `N`
(no extra commutation hypothesis needed since `q` acts centrally). -/
theorem isUnit_coprime_sub_locallyNilpotent_of_pow_kill {M : Type*} [AddCommGroup M] [Module R[X] M]
    {p q : R[X]} (hcop : IsCoprime p q) (n : ℕ) (hpow : ∀ x : M, p ^ n • x = 0)
    (N : Module.End R[X] M) (hN : ∀ x : M, ∃ k : ℕ, (N ^ k) x = 0) :
    IsUnit (algebraMap R[X] (Module.End R[X] M) q - N) := by
  have hunit_mod : IsUnit (Ideal.Quotient.mk (Ideal.span {p}) q) := by
    obtain ⟨u, v, huv⟩ := hcop
    refine unit_mod_of_inverse (Ideal.span {p}) q v ?_
    rw [Ideal.mem_span_singleton]
    refine ⟨-u, ?_⟩
    calc q * v - 1 = (u * p + v * q - 1) + p * (-u) := by ring
      _ = p * (-u) := by rw [huv, sub_self, zero_add]
  have hqU : IsUnit (algebraMap R[X] (Module.End R[X] M) q) :=
    isUnit_end_of_unit_mod_of_nil (Ideal.span {p}) q hunit_mod
      (span_le_nilScalarIdeal_of_pow_smul_eq_zero p n hpow)
  have hcomm : Commute (hqU.unit : Module.End R[X] M) N := by
    rw [IsUnit.unit_spec]
    exact Algebra.commutes q N
  simpa only [IsUnit.unit_spec] using isUnit_unit_sub hqU.unit N hcomm hN

/-- **Inverse-limit and ordered Laurent localization transfer of finite-order perturbed units**
(F l.2153–2171, 2920–2933, 3161–3176):
given a compatible inverse system `(M, tM)` of `R[X]`-modules with `p ^ n` annihilating `M n`, and
a compatible family of endomorphisms `φ n : Module.End R[X] (M n)` each differing from a coprime
factor `q` (`IsCoprime p q`) by a locally nilpotent `R[X]`-linear endomorphism `N n`, `φ` induces
canonical `R[X]`-linear automorphisms on BOTH:
1. the inverse limit `ModuleInverseLimit M tM`, and
2. its `p`-localized ordered Laurent module
   `LocalizedModule (Submonoid.powers p) (ModuleInverseLimit M tM)`. -/
def moduleInverseLimitEquivsOfCoprimePerturbation
    {M : ℕ → Type*} [∀ n, AddCommGroup (M n)] [∀ n, Module R[X] (M n)]
    (tM : ∀ n, M (n + 1) →ₗ[R[X]] M n) {p q : R[X]} (hcop : IsCoprime p q)
    (hpow : ∀ n (x : M n), p ^ n • x = 0)
    (φ : ∀ n, Module.End R[X] (M n))
    (hcompat : ∀ n (x : M (n + 1)), tM n (φ (n + 1) x) = φ n (tM n x))
    (hpert : ∀ n (x : M n), ∃ k : ℕ,
      (((algebraMap R[X] (Module.End R[X] (M n)) q - φ n) ^ k) x) = 0) :
    (ModuleInverseLimit M tM ≃ₗ[R[X]] ModuleInverseLimit M tM) ×
    (LocalizedModule (Submonoid.powers p) (ModuleInverseLimit M tM) ≃ₗ[R[X]]
      LocalizedModule (Submonoid.powers p) (ModuleInverseLimit M tM)) := by
  let he : ∀ n, M n ≃ₗ[R[X]] M n := fun n =>
    LinearEquiv.ofBijective (φ n) ((Module.End.isUnit_iff _).mp (by
      have h := isUnit_coprime_sub_locallyNilpotent_of_pow_kill hcop n (hpow n)
        (algebraMap R[X] (Module.End R[X] (M n)) q - φ n) (hpert n)
      simpa only [sub_sub_cancel] using h))
  exact (ModuleInverseLimit.equiv he hcompat, ModuleInverseLimit.localizedEquiv p he hcompat)

end CollisionCompletionWiring

end ExoticS4.SweepAlgebra
