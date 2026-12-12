/-
Paper X §§3.1–3.3 & §5.1 (Lemma 3.1, Proposition 3.2, Realization (R2), and Pin Rigidity):
unified SL₂ character trace identities, active companion spectral disjointness, double-twist
longitude nonvanishing, diagonal-torus Zariski density, regular rational specialization and
signed matching recovery, satellite knot-bar gluing and vertex realization, universal
polygon-matched coordinate ring, fixed-knot rigidity, and affine pin-point rigidity assembly.
-/
module

public import ExoticS4.Paper.Characters.Trace
public import ExoticS4.Paper.Characters.Companion
public import ExoticS4.Paper.Characters.Longitude
public import ExoticS4.Paper.Characters.TranscendentalDensityTorus
public import ExoticS4.Paper.Characters.TranscendentalDensity
public import ExoticS4.Paper.Characters.External
public import ExoticS4.Paper.Characters.RationalSpecialization
public import ExoticS4.Paper.Characters.MatchingTrace
public import ExoticS4.Paper.Characters.SatelliteRealization
public import ExoticS4.Paper.Characters.SatellitePoint
public import ExoticS4.Paper.Characters.MatchedPoint
public import ExoticS4.Paper.Characters.MatchedCoordinateRing
public import ExoticS4.Paper.Characters.MatchingTracePoint
public import ExoticS4.Paper.Characters.AffineRigidity
public import ExoticS4.Paper.Characters.PinPoint

/-!
# Matched External Character Rigidity Assembly (Paper X §§3.1–3.3 & §5.1)

This module unifies fifteen character-variety, realization, and rigidity leaves of Paper X
into four cohesive mathematical packages and a top-level master assembly:

1. **Character traces, companion/longitude curves, and transcendental torus density
   (`TraceCompanionLongitudeDensityPackage`):** bridges `Trace` (`SL2.coe_mul_self`,
   `SL2.coe_inv_eq`, `SL2.sq_trace_identity`, `SL2.trace_commutator`, `SL2.trace_commutator_sq`,
   `SL2.trace_commutator_sub_two`, `SL2.trace_commutator_mul_self`,
   `SL2.trace_commutator_inv_right`, `SL2.trace_commutator_longitude`, `SL2.longitude_coeff_sq`,
   `SL2.fricke_discriminant_form`, `SL2.fricke_Z_inv`, `SL2.coe_zpow`,
   `exists_eq_smul_one_add_smul_of_commute`), `Companion` (`IsReduciblePair`,
   `companion_central`, `companion_active`, `two_add_add_inv_ne_four`, `tr_one_sq`), `Longitude`
   (`DoubleTwist.longitude_trace`, `DoubleTwist.exists_trace_parameter`,
   `DoubleTwist.exists_longitude_trace_ne`), `TranscendentalDensityTorus` (`diagonalHom`,
   `laurent_eq_zero_of_eval_powers`, `eval_diagonal_eq_zero_of_eval_powers`,
   `PreservesCoordinatePair`, `exists_all_entries_ne_zero`, `diagonalNormalizer_counterexample`),
   and `TranscendentalDensity` (`zariski_dense_of_diagonal`,
   `zariski_dense_of_regular_infinite_order`, `zariski_dense_of_infinite`).
2. **External characters, regular rational specialization, and signed matching trace recovery
   (`ExternalSpecializationMatchingPackage`):** bridges `External` (`matchingSurface_not_uniruled`,
   `longitude_trace_ne`, `zariski_dense_SL2`), `RationalSpecialization`
   (`eval₂_ratFunc_specialize`, `eval₂_ratFunc_ne_zero_of_specialize`), and `MatchingTrace`
   (`RatFunc.constAt`, `RatFunc.unitAt`, `PairTraceSquares`, `recover_factor`,
   `eq_of_sq_eq_of_specialize`, `exists_signed_matching`, `IsMatched.eq_conic_chart`,
   `IsMatched.constant_of_generic_pin`).
3. **Satellite gluing, vertex trace realization, and polygon-matched points
   (`SatelliteMatchedPointPackage`):** bridges `SatelliteRealization` (`changeBasis`,
   `trace_changeBasis`, `exists_integral_satellite_rep`, `exists_satellite_rep`,
   `exists_knotBar_rep`), `SatellitePoint` (`KnotBar.knot`, `KnotBar.free`, `KnotBar.free_pair`,
   `external_trace_at_point`, `exists_vertex_rep_at_point`, `exists_knotBar_rep_at_point`), and
   `MatchedPoint` (`KnotBarPresentation`, `externalTraces`, `squareSymbol`,
   `exists_polygonMatched_at_squarePoint`, `exists_polygonMatched_at_squarePoint_of_surjective`).
4. **Universal matched coordinate ring, fixed-knot rigidity, affine rigidity, and pin point
   (`CoordinateRingPinRigidityPackage`):** bridges `MatchedCoordinateRing` (`CoordinateRing`,
   `universal`, `polygonValues`, `universal_matched`, `specialization_matched`,
   `existsUnique_specialization`, `ExternalAlgebra`, `exists_matched_of_external_point`),
   `MatchingTracePoint` (`external_family_constant_of_fixed_knots`), `AffineRigidity`
   (`ExternalRigid`, `ExternalAffineRigid`, `MatchedPinData.rigid_iff`,
   `MatchedPinData.affineRigid_iff`, `MatchedPinData.Rigid.affineRigid`), and `PinPoint`
   (`exists_family_at_pin`, `MatchedPinData.Realizable`, `realizable_of_presentation`,
   `realizable_of_surjective`, `external_family_constant`,
   `external_family_constant_of_affineRigid`,
   `external_family_constant_at_squarePoint_of_fixed_knots`).
5. **Master matched external character rigidity assembly
   (`MatchedExternalCharacterRigidityMaster`):** connects all four packages and all fifteen leaf
   modules into a single unified trace-density, satellite-realization, and pin-rigidity interface.
-/

@[expose] public noncomputable section

open Matrix Polynomial
open scoped MatrixGroups

namespace ExoticS4.Characters.MatchedExternalCharacterRigidityAssembly

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-! ### 1. Character Traces, Companion/Longitude Curves & Transcendental Torus Density -/

section TraceCompanionLongitudeDensitySection

open ExoticS4.Characters ExoticS4.Characters.SL2 ExoticS4.Characters.DoubleTwist
open ExoticS4.Characters.TranscendentalDensity

section TraceAndCompanionBridge

variable {R : Type*} [CommRing R]

/-- The trace of an integer power `w ^ n` in `SL₂(R)` expressed via the Chebyshev recurrence
`wⁿ = S_{n-1}(s) w - S_{n-2}(s) I`. -/
theorem tr_zpow_eq_chebyshev (w : SL₂ R) (n : ℤ) :
    tr (w ^ n) =
      (Chebyshev.S R (n - 1)).eval (tr w) * tr w - 2 * (Chebyshev.S R (n - 2)).eval (tr w) := by
  have h := congrArg Matrix.trace (SL2.coe_zpow w n)
  simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, Nat.cast_ofNat] at h
  change (↑(w ^ n) : Matrix (Fin 2) (Fin 2) R).trace =
    (Chebyshev.S R (n - 1)).eval (tr w) * (↑w : Matrix (Fin 2) (Fin 2) R).trace -
      2 * (Chebyshev.S R (n - 2)).eval (tr w)
  rw [h]
  ring

/-- Complete Fricke trace relations for a pair `(g, h)` in `SL₂(R)`, combining the commutator
formula, squared-trace identity, discriminant form, and inverse sign flip. -/
theorem fricke_pair_identities (g h : SL₂ R) :
    (tr (g * h) + tr (g * h⁻¹) = tr g * tr h) ∧
    (2 * tr g * tr h * tr (g * h) =
      tr g ^ 2 * tr h ^ 2 + tr (g * h) ^ 2 - tr (g * h⁻¹) ^ 2) ∧
    (tr (g * h * g⁻¹ * h⁻¹) =
      tr g ^ 2 + tr h ^ 2 + tr (g * h) ^ 2 - tr g * tr h * tr (g * h) - 2) ∧
    (2 * tr (g * h * g⁻¹ * h⁻¹) =
      2 * tr g ^ 2 + 2 * tr h ^ 2 + tr (g * h) ^ 2 + tr (g * h⁻¹) ^ 2
        - tr g ^ 2 * tr h ^ 2 - 4) ∧
    ((2 * tr (g * h) - tr g * tr h) ^ 2 =
      (tr g ^ 2 - 4) * (tr h ^ 2 - 4) + 4 * (tr (g * h * g⁻¹ * h⁻¹) - 2)) ∧
    (2 * tr (g * h⁻¹) - tr g * tr h⁻¹ = -(2 * tr (g * h) - tr g * tr h)) :=
  ⟨SL2.trace_mul_add_trace_mul_inv g h, SL2.sq_trace_identity g h, SL2.trace_commutator g h,
    SL2.trace_commutator_sq g h, SL2.fricke_discriminant_form g h, SL2.fricke_Z_inv g h⟩

variable {K : Type*} [Field K]

/-- Over a field, a matrix in `SL₂(K)` with `tr g ^ 2 ≠ 4` is non-scalar. -/
theorem nonscalar_of_tr_sq_ne_four {g : SL₂ K} (hreg : tr g ^ 2 ≠ 4) :
    ∀ a : K, (g : Matrix (Fin 2) (Fin 2) K) ≠ a • 1 := by
  intro a ha
  rcases scalar_SL2 ha with rfl | rfl
  · apply hreg
    have ht : tr g = 2 := by simp [tr, ha]
    rw [ht]
    norm_num
  · apply hreg
    have ht : tr g = -2 := by simp [tr, ha]
    rw [ht]
    norm_num

/-- Any matrix in `SL₂(K)` commuting with a regular element `m` (`tr m ^ 2 ≠ 4`) is a linear
combination `α I + β m` whose coefficient satisfies `β² (tr m² - 4) = tr l² - 4`. -/
theorem exists_commuting_coeff_of_tr_sq_ne_four {m l : SL₂ K}
    (hreg : tr m ^ 2 ≠ 4) (hc : Commute l m) :
    ∃ α β : K, (l : Matrix (Fin 2) (Fin 2) K) = α • 1 + β • (m : Matrix (Fin 2) (Fin 2) K) ∧
      β ^ 2 * (tr m ^ 2 - 4) = tr l ^ 2 - 4 := by
  have hmc : Commute (l : Matrix (Fin 2) (Fin 2) K) (m : Matrix (Fin 2) (Fin 2) K) :=
    congrArg Subtype.val hc.eq
  obtain ⟨α, β, hαβ⟩ := exists_eq_smul_one_add_smul_of_commute (nonscalar_of_tr_sq_ne_four hreg) hmc
  exact ⟨α, β, hαβ, SL2.longitude_coeff_sq m l α β hαβ⟩

/-- Over a field, a reducible pair in `SL₂(K)` has commutator trace equal to `2`: the common
eigenvector lies in the kernel of `a b - b a`, forcing `det (a b - b a) = 0`. -/
theorem trace_commutator_eq_two_of_isReduciblePair {a b : SL₂ K}
    (hred : IsReduciblePair (a : Matrix (Fin 2) (Fin 2) K) (b : Matrix (Fin 2) (Fin 2) K)) :
    tr (a * b * a⁻¹ * b⁻¹) = 2 := by
  obtain ⟨v, hv, ⟨α, hα⟩, ⟨β, hβ⟩⟩ := hred
  let A : Matrix (Fin 2) (Fin 2) K := a
  let B : Matrix (Fin 2) (Fin 2) K := b
  have hcomm_vec : (A * B - B * A) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hα, hβ,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hα, hβ, smul_smul, smul_smul, mul_comm, sub_self]
  have hdet : (A * B - B * A).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hcomm_vec⟩
  have hsub := SL2.trace_commutator_sub_two a b
  change tr (a * b * a⁻¹ * b⁻¹) - 2 = -(A * B - B * A).det at hsub
  rw [hdet, neg_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- Non-parabolic commutator trace (`tr [a, b] ≠ 2`) certifies irreducibility of a pair in
`SL₂(K)`. -/
theorem not_isReduciblePair_of_trace_commutator_ne_two {a b : SL₂ K}
    (h : tr (a * b * a⁻¹ * b⁻¹) ≠ 2) :
    ¬ IsReduciblePair (a : Matrix (Fin 2) (Fin 2) K) (b : Matrix (Fin 2) (Fin 2) K) :=
  fun hred => h (trace_commutator_eq_two_of_isReduciblePair hred)

/-- A free pair `(a, b)` together with a commuting regular peripheral longitude `l` commuting with
`m = a * b` in `SL₂(K)`. -/
structure SL2PeripheralData (K : Type*) [Field K] where
  /-- First free meridian generator. -/
  a : SL₂ K
  /-- Second free meridian generator. -/
  b : SL₂ K
  /-- Commuting peripheral longitude. -/
  l : SL₂ K
  /-- Peripheral commutativity `l (a b) = (a b) l`. -/
  comm : Commute l (a * b)
  /-- Regularity of the meridian `a b`. -/
  reg : tr (a * b) ^ 2 ≠ 4

namespace SL2PeripheralData

variable {K : Type*} [Field K]

/-- Linear-combination expansion `l = α I + β (ab)` and quadratic longitude coefficient equation
(3.5) for peripheral data. -/
theorem exists_longitude_expansion (D : SL2PeripheralData K) :
    ∃ α β : K,
      (D.l : Matrix (Fin 2) (Fin 2) K) =
        α • 1 + β • ((D.a : Matrix (Fin 2) (Fin 2) K) * (D.b : Matrix (Fin 2) (Fin 2) K)) ∧
      β ^ 2 * (tr (D.a * D.b) ^ 2 - 4) = tr D.l ^ 2 - 4 ∧
      tr (D.a * D.l * D.a⁻¹ * D.l⁻¹) =
        2 + β ^ 2 * (tr D.a ^ 2 + tr D.b ^ 2 + tr (D.a * D.b) ^ 2
          - tr (D.a * D.b) * tr D.a * tr D.b - 4) := by
  obtain ⟨α, β, hαβ, hcoeff⟩ := exists_commuting_coeff_of_tr_sq_ne_four D.reg D.comm
  have hαβ' : (D.l : Matrix (Fin 2) (Fin 2) K) =
      α • 1 + β • ((D.a : Matrix (Fin 2) (Fin 2) K) * (D.b : Matrix (Fin 2) (Fin 2) K)) := hαβ
  exact ⟨α, β, hαβ', hcoeff, SL2.trace_commutator_longitude D.a D.b D.l α β hαβ'⟩

/-- Cleared-denominator longitude commutator identity expressing `tr [a, l] - 2` purely in terms
of the four traces `tr a, tr b, tr (a b), tr l`. -/
theorem commutator_eq_cleared (D : SL2PeripheralData K) :
    (tr (D.a * D.b) ^ 2 - 4) * (tr (D.a * D.l * D.a⁻¹ * D.l⁻¹) - 2) =
      (tr D.l ^ 2 - 4) *
        (tr D.a ^ 2 + tr D.b ^ 2 + tr (D.a * D.b) ^ 2 - tr (D.a * D.b) * tr D.a * tr D.b - 4) := by
  obtain ⟨_, β, _, hcoeff, hcomm⟩ := D.exists_longitude_expansion
  rw [hcomm, add_sub_cancel_left]
  linear_combination (tr D.a ^ 2 + tr D.b ^ 2 + tr (D.a * D.b) ^ 2
    - tr (D.a * D.b) * tr D.a * tr D.b - 4) * hcoeff

/-- Orientation invariance of the external commutator trace under inverting the longitude. -/
theorem commutator_inv_eq (D : SL2PeripheralData K) :
    tr (D.a * D.l⁻¹ * D.a⁻¹ * D.l⁻¹⁻¹) = tr (D.a * D.l * D.a⁻¹ * D.l⁻¹) :=
  SL2.trace_commutator_inv_right D.a D.l

/-- When `tr [a, l] ≠ 2`, the pair `(a, b)` is irreducible and `tr l ^ 2 ≠ 4`. -/
theorem irreducible_and_longitude_regular (D : SL2PeripheralData K)
    (h : tr (D.a * D.l * D.a⁻¹ * D.l⁻¹) ≠ 2) :
    ¬ IsReduciblePair (D.a : Matrix (Fin 2) (Fin 2) K) (D.b : Matrix (Fin 2) (Fin 2) K) ∧
      tr D.l ^ 2 ≠ 4 := by
  have hcl := D.commutator_eq_cleared
  have hlhs : (tr (D.a * D.b) ^ 2 - 4) * (tr (D.a * D.l * D.a⁻¹ * D.l⁻¹) - 2) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr D.reg) (sub_ne_zero.mpr h)
  rw [hcl] at hlhs
  have hregl : tr D.l ^ 2 ≠ 4 := sub_ne_zero.mp (left_ne_zero_of_mul hlhs)
  have hcomm_ab : tr (D.a * D.b * D.a⁻¹ * D.b⁻¹) ≠ 2 := by
    intro h2
    have hf := SL2.trace_commutator D.a D.b
    rw [h2] at hf
    apply right_ne_zero_of_mul hlhs
    linear_combination -hf
  exact ⟨not_isReduciblePair_of_trace_commutator_ne_two hcomm_ab, hregl⟩

end SL2PeripheralData

/-- An active irreducible companion torus-knot representation `r ^ p = b ^ 2` in `SL₂(K)` for an
odd prime `p` (Lemma 3.1 of Paper X). -/
structure ActiveCompanionWitness (K : Type*) [Field K] (p : ℕ) where
  /-- Primality of the torus-knot parameter `p`. -/
  prime : p.Prime
  /-- Oddness of `p`. -/
  odd : Odd p
  /-- Invertibility of `2` in `K`. -/
  two_ne_zero : (2 : K) ≠ 0
  /-- Invertibility of `p` in `K`. -/
  p_ne_zero : (p : K) ≠ 0
  /-- Braid axis element `r`. -/
  r : SL₂ K
  /-- Companion Seifert generator `b`. -/
  b : SL₂ K
  /-- Torus-knot relation `r ^ p = b ^ 2`. -/
  rel : r ^ p = b ^ 2
  /-- Irreducibility of the pair `(r, b)`. -/
  irred : ¬ IsReduciblePair (r : Matrix (Fin 2) (Fin 2) K) (b : Matrix (Fin 2) (Fin 2) K)

namespace ActiveCompanionWitness

variable {K : Type*} [Field K] {p : ℕ}

/-- The central element `f = r ^ p = b ^ 2` equals `-I` over an algebraically closed field. -/
theorem central_eq_neg_one [IsAlgClosed K] (W : ActiveCompanionWitness K p) :
    ((W.r ^ p : SL₂ K) : Matrix (Fin 2) (Fin 2) K) = -1 ∧
      ((W.b ^ 2 : SL₂ K) : Matrix (Fin 2) (Fin 2) K) = -1 := by
  have hr := companion_central W.two_ne_zero W.rel W.irred
  exact ⟨hr, by simpa only [W.rel] using hr⟩

/-- Since `b ^ 2 = -I`, the companion generator `b` has trace zero. -/
theorem tr_b_eq_zero [IsAlgClosed K] (W : ActiveCompanionWitness K p) : tr W.b = 0 := by
  have hb2 : (W.b : Matrix (Fin 2) (Fin 2) K) * (W.b : Matrix (Fin 2) (Fin 2) K) = -1 := by
    have h := W.central_eq_neg_one.2
    rw [pow_two] at h
    exact h
  have hch := SL2.coe_mul_self W.b
  rw [hb2] at hch
  have hsmul : tr W.b • (W.b : Matrix (Fin 2) (Fin 2) K) = 0 := by
    have : tr W.b • (W.b : Matrix (Fin 2) (Fin 2) K) - 1 = -1 := hch.symm
    exact sub_eq_iff_eq_add.mp this |>.trans (neg_add_cancel 1)
  have hbne : (W.b : Matrix (Fin 2) (Fin 2) K) ≠ 0 := by
    intro h0
    have hd := W.b.det_coe
    rw [h0, Matrix.det_zero] at hd
    exact zero_ne_one hd
  exact (smul_eq_zero.mp hsmul).resolve_right hbne

/-- Complete spectral characterization of an active companion witness: `r` has eigenvalues
`z, z⁻¹` with `z ^ p = -1`, `z ≠ -1`, primitive `p`-th root `ξ = z²`, and squared trace
`2 + ξ + ξ⁻¹` strictly disjoint from the trivial squared trace `4`. -/
theorem spectral_disjointness [IsAlgClosed K] (W : ActiveCompanionWitness K p) :
    ((W.r ^ p : SL₂ K) : Matrix (Fin 2) (Fin 2) K) = -1 ∧
    ∃ z : K, z ^ p = -1 ∧ z ≠ -1 ∧ tr W.r = z + z⁻¹ ∧
      ∃ ξ : K, IsPrimitiveRoot ξ p ∧ tr W.r ^ 2 = 2 + ξ + ξ⁻¹ ∧
        tr W.r ^ 2 ≠ 4 ∧ tr W.r ^ 2 ≠ tr (1 : SL₂ K) ^ 2 := by
  obtain ⟨hf, z, hzp, hzne, htr, ξ, hξ, hsq⟩ :=
    companion_active W.two_ne_zero W.prime W.odd W.p_ne_zero W.rel W.irred
  have hξ0 : ξ ≠ 0 := hξ.ne_zero W.prime.ne_zero
  have hξ1 : ξ ≠ 1 := fun h => W.prime.ne_one (by
    have hord := hξ.eq_orderOf
    rw [h, orderOf_one] at hord
    exact hord)
  have hne4 : tr W.r ^ 2 ≠ 4 := hsq.symm ▸ two_add_add_inv_ne_four hξ0 hξ1
  exact ⟨hf, z, hzp, hzne, htr, ξ, hξ, hsq, hne4, by rwa [tr_one_sq]⟩

/-- The braid axis `r` of an active companion witness is regular semisimple (`tr r ^ 2 ≠ 4`),
non-scalar, and its centralizer consists of linear combinations `α I + β r`. -/
theorem braid_axis_regular_and_centralizer [IsAlgClosed K] (W : ActiveCompanionWitness K p) :
    tr W.r ^ 2 ≠ 4 ∧
    (∀ a : K, (W.r : Matrix (Fin 2) (Fin 2) K) ≠ a • 1) ∧
    (∀ l : SL₂ K, Commute l W.r →
      ∃ α β : K, (l : Matrix (Fin 2) (Fin 2) K) = α • 1 + β • (W.r : Matrix (Fin 2) (Fin 2) K) ∧
        β ^ 2 * (tr W.r ^ 2 - 4) = tr l ^ 2 - 4) := by
  obtain ⟨_, _, _, _, _, _, _, _, hne4, _⟩ := W.spectral_disjointness
  exact ⟨hne4, nonscalar_of_tr_sq_ne_four hne4,
    fun l hc => exists_commuting_coeff_of_tr_sq_ne_four hne4 hc⟩

/-- In characteristic zero, the braid axis of an active companion witness admits a regular
semisimple eigenvalue trace parameter via `DoubleTwist.exists_trace_parameter`. -/
theorem exists_braid_axis_parameter [IsAlgClosed K] [CharZero K]
    (W : ActiveCompanionWitness K p) :
    ∃ q : K, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ (q + q⁻¹) ^ 2 = tr W.r ^ 2 :=
  DoubleTwist.exists_trace_parameter W.braid_axis_regular_and_centralizer.1

end ActiveCompanionWitness

end TraceAndCompanionBridge

section DoubleTwistLongitudeAndTorusDensity

open ExoticS4.Characters ExoticS4.Characters.SL2 ExoticS4.Characters.DoubleTwist
open ExoticS4.Characters.TranscendentalDensity

/-- A complex irreducible representation of the double-twist knot group `D(n)` at which every
nonzero power of the preferred longitude `w(v, u)ⁿ w(u, v)ⁿ` has squared trace different from
`4` (`Longitude.lean`). -/
structure DoubleTwistLongitudeWitness (n : ℤ) where
  /-- First meridian generator. -/
  u : SL₂ ℂ
  /-- Second meridian generator. -/
  v : SL₂ ℂ
  /-- Equal meridian traces. -/
  eq_tr : tr u = tr v
  /-- Double-twist relator `w(u, v)ⁿ u w(u, v)⁻ⁿ = v`. -/
  rel : w u v ^ n * u * (w u v ^ n)⁻¹ = v
  /-- Irreducibility: commutator trace different from `2`. -/
  comm_ne_two : tr (u * v * u⁻¹ * v⁻¹) ≠ 2
  /-- Nonvanishing of squared trace minus four for every nonzero power of the longitude. -/
  long_pow_ne_four : ∀ m : ℤ, m ≠ 0 → tr ((w v u ^ n * w u v ^ n) ^ m) ^ 2 ≠ 4

namespace DoubleTwistLongitudeWitness

/-- The preferred longitude `w(v, u)ⁿ w(u, v)ⁿ` of the double-twist knot group. -/
def longitude {n : ℤ} (W : DoubleTwistLongitudeWitness n) : SL₂ ℂ :=
  w W.v W.u ^ n * w W.u W.v ^ n

/-- Existence of a `DoubleTwistLongitudeWitness` for every nonzero even twist exponent `n`. -/
theorem exists_of_even {n : ℤ} (hn : n ≠ 0) (heven : Even n) :
    Nonempty (DoubleTwistLongitudeWitness n) := by
  obtain ⟨u, v, huv, hrel, hcomm, hpow⟩ := DoubleTwist.exists_longitude_trace_ne hn heven
  exact ⟨⟨u, v, huv, hrel, hcomm, hpow⟩⟩

/-- Existence of a `DoubleTwistLongitudeWitness` for prime parameters `n = ±2p` (`p ≥ 5` prime). -/
theorem exists_of_prime {p : ℕ} (_hp : p.Prime) (hp5 : 5 ≤ p) {n : ℤ}
    (hn : n = 2 * p ∨ n = -(2 * p)) : Nonempty (DoubleTwistLongitudeWitness n) := by
  have hn0 : n ≠ 0 := by
    rcases hn with rfl | rfl <;> omega
  have heven : Even n := by
    rcases hn with rfl | rfl
    · exact ⟨p, by omega⟩
    · exact ⟨-(p : ℤ), by omega⟩
  exact exists_of_even hn0 heven

/-- The generators `(u, v)` of a double-twist longitude witness form an irreducible pair. -/
theorem irreducible {n : ℤ} (W : DoubleTwistLongitudeWitness n) :
    ¬ IsReduciblePair (W.u : Matrix (Fin 2) (Fin 2) ℂ) (W.v : Matrix (Fin 2) (Fin 2) ℂ) :=
  not_isReduciblePair_of_trace_commutator_ne_two W.comm_ne_two

/-- Explicit polynomial trace formula for the preferred longitude in `(s, t)` coordinates. -/
theorem longitude_tr_formula {n : ℤ} (W : DoubleTwistLongitudeWitness n) :
    let s := tr (w W.u W.v)
    let t := tr (W.u * W.v⁻¹)
    tr W.longitude =
      2 + ((Chebyshev.S ℂ (n - 1)).eval s) ^ 2 * (s - 2) * (s - 2 + 4 * t ^ 2 - t ^ 4) :=
  DoubleTwist.longitude_trace W.u W.v W.eq_tr n

/-- The preferred longitude is regular semisimple (`tr ℓ ^ 2 ≠ 4`) and non-scalar. -/
theorem longitude_regular {n : ℤ} (W : DoubleTwistLongitudeWitness n) :
    tr W.longitude ^ 2 ≠ 4 ∧ ∀ a : ℂ, (W.longitude : Matrix (Fin 2) (Fin 2) ℂ) ≠ a • 1 := by
  have h1 : tr W.longitude ^ 2 ≠ 4 := by
    simpa only [longitude, zpow_one] using W.long_pow_ne_four 1 one_ne_zero
  exact ⟨h1, nonscalar_of_tr_sq_ne_four h1⟩

/-- The preferred longitude has infinite order in `SL₂(ℂ)`: any positive power equal to `1`
would force squared trace `4`, contradicting `long_pow_ne_four`. -/
theorem longitude_not_isOfFinOrder {n : ℤ} (W : DoubleTwistLongitudeWitness n) :
    ¬ IsOfFinOrder W.longitude := by
  intro hfin
  obtain ⟨k, hkpos, hk⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hne := W.long_pow_ne_four (k : ℤ) (Int.natCast_ne_zero.mpr hkpos.ne')
  rw [zpow_natCast] at hne
  change tr (W.longitude ^ k) ^ 2 ≠ 4 at hne
  rw [hk, SL2.tr_one] at hne
  exact hne (by norm_num)

/-- Regular semisimple eigenvalue parameter for the preferred longitude. -/
theorem exists_longitude_trace_parameter {n : ℤ} (W : DoubleTwistLongitudeWitness n) :
    ∃ q : ℂ, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ (q + q⁻¹) ^ 2 = tr W.longitude ^ 2 :=
  DoubleTwist.exists_trace_parameter W.longitude_regular.1

/-- Any subgroup of `SL₂(ℂ)` containing the preferred longitude is infinite. -/
theorem subgroup_infinite_of_longitude_mem {n : ℤ} (W : DoubleTwistLongitudeWitness n)
    {G : Subgroup (SL₂ ℂ)} (hl : W.longitude ∈ G) : Infinite G := by
  have hinj : Function.Injective (fun k : ℕ => (⟨W.longitude ^ k, G.pow_mem hl k⟩ : G)) := by
    intro a b hab
    exact injective_pow_iff_not_isOfFinOrder.mpr W.longitude_not_isOfFinOrder
      (congrArg Subtype.val hab)
  exact Infinite.of_injective _ hinj

/-- If `u, v ∈ G`, then the preferred longitude `w(v, u)ⁿ w(u, v)ⁿ` automatically lies in `G`. -/
theorem longitude_mem_subgroup {n : ℤ} (W : DoubleTwistLongitudeWitness n)
    {G : Subgroup (SL₂ ℂ)} (hu : W.u ∈ G) (hv : W.v ∈ G) : W.longitude ∈ G := by
  have hw (x y : SL₂ ℂ) (hx : x ∈ G) (hy : y ∈ G) : w x y ∈ G := by
    change (y * x⁻¹) ^ 2 * (y⁻¹ * x) ^ 2 ∈ G
    exact G.mul_mem (G.pow_mem (G.mul_mem hy (G.inv_mem hx)) 2)
      (G.pow_mem (G.mul_mem (G.inv_mem hy) hx) 2)
  exact G.mul_mem (G.zpow_mem (hw W.v W.u hv hu) n) (G.zpow_mem (hw W.u W.v hu hv) n)

end DoubleTwistLongitudeWitness

section TorusDensityBridge

variable {K : Type*} [Field K]

/-- Predicate that a subgroup `G ≤ SL₂(K)` fixes no geometric line in `K²`. -/
def SL2NoInvariantLine (G : Subgroup (SL₂ K)) : Prop :=
  ¬ ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : K, g.val *ᵥ v = c • v

/-- Predicate that a subgroup `G ≤ SL₂(K)` preserves no unordered pair of independent lines in
`K²`. -/
def SL2NoInvariantLinePair (G : Subgroup (SL₂ K)) : Prop :=
  ¬ ∃ v w : Fin 2 → K, LinearIndependent K ![v, w] ∧ ∀ g ∈ G,
    ((∃ c : K, g.val *ᵥ v = c • v) ∧ ∃ c : K, g.val *ᵥ w = c • w) ∨
      ((∃ c : K, g.val *ᵥ v = c • w) ∧ ∃ c : K, g.val *ᵥ w = c • v)

/-- Polynomial Zariski density of a subgroup `G ≤ SL₂(K)`: every four-variable entry polynomial
vanishing on `G` vanishes on all of `SL₂(K)`. -/
def SL2ZariskiDense (G : Subgroup (SL₂ K)) : Prop :=
  ∀ (P : MvPolynomial (Fin 2 × Fin 2) K),
    (∀ g ∈ G, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0) →
    ∀ A : SL₂ K, MvPolynomial.eval (fun ij => A.val ij.1 ij.2) P = 0

/-- Trace of the diagonal torus parameter `diagonalHom t`. -/
theorem diagonalHom_tr (t : Kˣ) :
    tr (diagonalHom t) = (t : K) + ((t⁻¹ : Kˣ) : K) := by
  simp [tr, diagonalHom_val, Matrix.trace_fin_two]

/-- The diagonal element `diagonalHom t` has squared trace `4` iff `t ^ 2 = 1`. -/
theorem diagonalHom_tr_sq_eq_four_iff (t : Kˣ) :
    tr (diagonalHom t) ^ 2 = 4 ↔ t ^ 2 = 1 := by
  rw [diagonalHom_tr, Units.val_inv_eq_inv_val]
  constructor
  · intro h
    have hsq : ((t : K) - (t : K)⁻¹) ^ 2 = 0 := by
      have hmul : (t : K) * (t : K)⁻¹ = 1 := mul_inv_cancel₀ t.ne_zero
      linear_combination h - 4 * hmul
    have hsub : (t : K) = (t : K)⁻¹ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, pow_two]
    calc (t : K) * (t : K) = (t : K) * (t : K)⁻¹ := by rw [← hsub]
      _ = 1 := mul_inv_cancel₀ t.ne_zero
  · intro h
    have ht2 : (t : K) ^ 2 = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val h
    have hinv : (t : K)⁻¹ = (t : K) :=
      inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using ht2)
    rw [hinv]
    linear_combination 4 * ht2

/-- An infinite-order unit `t : Kˣ` yields a regular infinite-order element `diagonalHom t` in
`SL₂(K)`. -/
theorem diagonalHom_regular_and_infinite_of_not_finOrder {t : Kˣ} (ht : ¬ IsOfFinOrder t) :
    tr (diagonalHom t) ^ 2 ≠ 4 ∧ ¬ IsOfFinOrder (diagonalHom t) := by
  refine ⟨?_, ?_⟩
  · intro h4
    exact ht (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨2, by decide, (diagonalHom_tr_sq_eq_four_iff t).mp h4⟩)
  · intro hfin
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hpow' : diagonalHom (t ^ n) = 1 := by
      rw [map_pow]
      exact hpow
    have hval := congrArg (fun g : SL₂ K => g.val 0 0) hpow'
    rw [diagonalHom_val] at hval
    have htn : (t ^ n : Kˣ) = 1 := Units.ext (by simpa using hval)
    exact ht (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, htn⟩)

/-- A subgroup containing an irreducible pair `(a, b)` fixes no geometric line. -/
theorem noInvariantLine_of_irreducible_pair {G : Subgroup (SL₂ K)} {a b : SL₂ K}
    (ha : a ∈ G) (hb : b ∈ G)
    (hirr : ¬ IsReduciblePair (a : Matrix (Fin 2) (Fin 2) K) (b : Matrix (Fin 2) (Fin 2) K)) :
    SL2NoInvariantLine G := by
  rintro ⟨v, hv, hline⟩
  exact hirr ⟨v, hv, hline a ha, hline b hb⟩

/-- Diagonal-torus criterion for polynomial Zariski density (`TranscendentalDensity`). -/
theorem zariskiDense_of_diagonal_witness [IsAlgClosed K] {G : Subgroup (SL₂ K)}
    {z : Kˣ} (hz : ¬ IsOfFinOrder z) (hd : diagonalHom z ∈ G)
    (hline : ∀ i : Fin 2, ∃ g ∈ G, g.val (1 - i) i ≠ 0)
    (hpair : ∃ g ∈ G, ¬ PreservesCoordinatePair g) :
    SL2ZariskiDense G :=
  fun P hP A => zariski_dense_of_diagonal G hz hd hline hpair P hP A

/-- Regular infinite-order criterion for polynomial Zariski density (`TranscendentalDensity`). -/
theorem zariskiDense_of_regular_infinite_witness [IsAlgClosed K] {G : Subgroup (SL₂ K)}
    {a : SL₂ K} (ha : a ∈ G) (hreg : tr a ^ 2 ≠ 4) (hinf : ¬ IsOfFinOrder a)
    (hline : SL2NoInvariantLine G) (hpair : SL2NoInvariantLinePair G) :
    SL2ZariskiDense G :=
  fun P hP A => zariski_dense_of_regular_infinite_order G ha hreg hinf hline hpair P hP A

/-- Infinite-subgroup criterion for polynomial Zariski density (`TranscendentalDensity`). -/
theorem zariskiDense_of_infinite_witness [IsAlgClosed K] (G : Subgroup (SL₂ K)) [Infinite G]
    (hline : SL2NoInvariantLine G) (hpair : SL2NoInvariantLinePair G) :
    SL2ZariskiDense G :=
  fun P hP A => zariski_dense_of_infinite G hline hpair P hP A

/-- Any subgroup of `SL₂(ℂ)` containing a `DoubleTwistLongitudeWitness` and preserving no
unordered pair of lines is automatically Zariski dense in `SL₂(ℂ)`. -/
theorem zariskiDense_of_doubleTwist_longitude_witness {n : ℤ}
    (W : DoubleTwistLongitudeWitness n) {G : Subgroup (SL₂ ℂ)}
    (hu : W.u ∈ G) (hv : W.v ∈ G) (hpair : SL2NoInvariantLinePair G) :
    SL2ZariskiDense G :=
  zariskiDense_of_regular_infinite_witness (W.longitude_mem_subgroup hu hv)
    W.longitude_regular.1 W.longitude_not_isOfFinOrder
    (noInvariantLine_of_irreducible_pair hu hv W.irreducible) hpair

/-- Sharpness of the pair-exclusion hypothesis: the diagonal torus normalizer contains an
infinite-order diagonal element and fixes no line, yet fails to be Zariski dense because every
element preserves the coordinate pair (`TranscendentalDensityTorus`). -/
theorem diagonalNormalizer_not_zariskiDense {z : Kˣ} (hz : ¬ IsOfFinOrder z) :
    let N := Subgroup.normalizer (SpecialLinearGroup.diagonalTorus K 2 : Set (SL₂ K))
    diagonalHom z ∈ N ∧ SL2NoInvariantLine N ∧ (∀ g ∈ N, PreservesCoordinatePair g) ∧
      ¬ SL2ZariskiDense N := by
  intro N
  obtain ⟨hd, hline, hpair, P, A, hP, hA⟩ := diagonalNormalizer_counterexample hz
  exact ⟨hd, hline, hpair, fun hdense => hA (hdense P hP A)⟩

end TorusDensityBridge

/-- **Section 1 Unifying Package:** combines `SL₂` trace identities, active companion spectral
disjointness, double-twist longitude infiniteness, and diagonal-torus Zariski density. -/
structure TraceCompanionLongitudeDensityPackage (n : ℤ) where
  /-- Irreducible double-twist representation with infinite-order regular longitude. -/
  longitudeWitness : DoubleTwistLongitudeWitness n
  /-- Irreducibility of the double-twist meridian pair. -/
  generators_irred :
    ¬ IsReduciblePair (longitudeWitness.u : Matrix (Fin 2) (Fin 2) ℂ)
      (longitudeWitness.v : Matrix (Fin 2) (Fin 2) ℂ)
  /-- Regularity of the preferred longitude. -/
  longitude_reg : tr longitudeWitness.longitude ^ 2 ≠ 4
  /-- Infinite order of the preferred longitude. -/
  longitude_inf : ¬ IsOfFinOrder longitudeWitness.longitude
  /-- Regular semisimple eigenvalue parameter of the preferred longitude. -/
  longitude_param : ∃ q : ℂ, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ (q + q⁻¹) ^ 2 = tr longitudeWitness.longitude ^ 2

namespace TraceCompanionLongitudeDensityPackage

/-- Construct Section 1's package from any nonzero even twist exponent `n`. -/
theorem exists_of_even {n : ℤ} (hn : n ≠ 0) (heven : Even n) :
    Nonempty (TraceCompanionLongitudeDensityPackage n) := by
  obtain ⟨W⟩ := DoubleTwistLongitudeWitness.exists_of_even hn heven
  exact ⟨⟨W, W.irreducible, W.longitude_regular.1, W.longitude_not_isOfFinOrder,
    W.exists_longitude_trace_parameter⟩⟩

/-- Construct Section 1's package from any prime `p ≥ 5` with `n = ±2p`. -/
theorem exists_of_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {n : ℤ}
    (hn : n = 2 * p ∨ n = -(2 * p)) :
    Nonempty (TraceCompanionLongitudeDensityPackage n) := by
  obtain ⟨W⟩ := DoubleTwistLongitudeWitness.exists_of_prime hp hp5 hn
  exact ⟨⟨W, W.irreducible, W.longitude_regular.1, W.longitude_not_isOfFinOrder,
    W.exists_longitude_trace_parameter⟩⟩

/-- The subgroup generated by `(u, v)` of a Section 1 package is infinite and Zariski dense
whenever it preserves no unordered pair of lines. -/
theorem generated_subgroup_infinite_and_dense {n : ℤ}
    (P : TraceCompanionLongitudeDensityPackage n) :
    let G := Subgroup.closure ({P.longitudeWitness.u, P.longitudeWitness.v} : Set (SL₂ ℂ))
    Infinite G ∧ SL2NoInvariantLine G ∧ (SL2NoInvariantLinePair G → SL2ZariskiDense G) := by
  intro G
  have hu : P.longitudeWitness.u ∈ G := Subgroup.subset_closure (by simp)
  have hv : P.longitudeWitness.v ∈ G := Subgroup.subset_closure (by simp)
  exact ⟨P.longitudeWitness.subgroup_infinite_of_longitude_mem
      (P.longitudeWitness.longitude_mem_subgroup hu hv),
    noInvariantLine_of_irreducible_pair hu hv P.generators_irred,
    fun hpair => zariskiDense_of_doubleTwist_longitude_witness P.longitudeWitness hu hv hpair⟩

end TraceCompanionLongitudeDensityPackage

end DoubleTwistLongitudeAndTorusDensity

end TraceCompanionLongitudeDensitySection

/-! ### 2. External Characters, Rational Specialization & Matching Trace Package -/

section ExternalSpecializationMatchingSection

open ExoticS4.Characters ExoticS4.Characters.SL2 ExoticS4.Characters.PairTraceSquares
open ExoticS4.Certificate TauCeti.RationalSpecialization

section RegularSpecializationBridge

variable {k L ι : Type*} [Field k] [Field L]

/-- Evaluating a multivariate polynomial over `k` on elements of `regularSubring s` remains
regular at `s` and commutes with `regularEval s` (`RationalSpecialization` + `MatchingTrace`). -/
theorem eval₂_regularSubring_spec (f : k →+* L) (s : L) (v : ι → regularSubring s)
    (P : MvPolynomial ι k) :
    let r := MvPolynomial.eval₂ (RatFunc.C.comp f) (fun i => (v i : RatFunc L)) P
    r ∈ regularSubring s ∧
      RatFunc.eval (RingHom.id L) s r =
        MvPolynomial.eval₂ f (fun i => regularEval s (v i)) P := by
  have hv : ∀ i, Polynomial.eval₂ (RingHom.id L) s (v i : RatFunc L).denom ≠ 0 :=
    fun i => mem_regularSubring_iff.mp (v i).property
  have h := eval₂_ratFunc_specialize f s (fun i => (v i : RatFunc L)) hv P
  refine ⟨mem_regularSubring_iff.mpr h.1, ?_⟩
  simpa only [regularEval_apply] using h.2

/-- Algebraic independence of the specialized values `regularEval s (v i)` over `k` implies
non-vanishing of every nonzero polynomial evaluated on `(v i : RatFunc L)`. -/
theorem eval₂_regularSubring_ne_zero_of_algebraicIndependent [Algebra k L]
    (s : L) (v : ι → regularSubring s)
    (hi : AlgebraicIndependent k (fun i => regularEval s (v i)))
    {P : MvPolynomial ι k} (hP : P ≠ 0) :
    MvPolynomial.eval₂ (RatFunc.C.comp (algebraMap k L)) (fun i => (v i : RatFunc L)) P ≠ 0 := by
  have hi' : AlgebraicIndependent k (fun i => RatFunc.eval (RingHom.id L) s (v i : RatFunc L)) := by
    simpa only [regularEval_apply] using hi
  exact eval₂_ratFunc_ne_zero_of_specialize s (fun i => (v i : RatFunc L))
    (fun i => mem_regularSubring_iff.mp (v i).property) hi' hP

/-- Exact constant-value extraction: if a rational function equals `RatFunc.C a` and evaluates
to `v` at `s`, then `a = v` and the rational function equals `RatFunc.C v`. -/
theorem ratFunc_eq_C_of_eval {r : RatFunc L} {s a v : L}
    (hc : r = RatFunc.C a) (he : r.eval (RingHom.id L) s = v) :
    a = v ∧ r = RatFunc.C v := by
  have hav : a = v := by
    rw [hc, RatFunc.eval_C, RingHom.id_apply] at he
    exact he
  exact ⟨hav, hav ▸ hc⟩

/-- Exact constant-value extraction for elements of `regularSubring s`. -/
theorem regularSubring_eq_C_of_eval {s a v : L} {r : regularSubring s}
    (hc : (r : RatFunc L) = RatFunc.C a) (he : regularEval s r = v) :
    a = v ∧ (r : RatFunc L) = RatFunc.C v :=
  ratFunc_eq_C_of_eval hc (by simpa only [regularEval_apply] using he)

/-- Uniqueness of the recovered factor in `regularSubring s` when the divisor specializes
nonvanishingly. -/
theorem recover_factor_unique {s : L} {m b f₁ f₂ : regularSubring s}
    (hb : regularEval s b ≠ 0) (h₁ : f₁ * b = m) (h₂ : f₂ * b = m) : f₁ = f₂ := by
  have hb0 : b ≠ 0 := fun e => hb (by rw [e, map_zero])
  exact mul_right_cancel₀ hb0 (h₁.trans h₂.symm)

/-- Specialization of a unit constructed via `RatFunc.unitAt` is nonzero and respects inversion. -/
theorem regularEval_unitAt_inv {s : L} (f : regularSubring s) (hf : regularEval s f ≠ 0) :
    regularEval s (↑(RatFunc.unitAt f hf)⁻¹ : regularSubring s) = (regularEval s f)⁻¹ := by
  have hmul :
      regularEval s f * regularEval s (↑(RatFunc.unitAt f hf)⁻¹ : regularSubring s) = 1 := by
    rw [← map_mul]
    change regularEval s ((RatFunc.unitAt f hf : regularSubring s) *
      (↑(RatFunc.unitAt f hf)⁻¹ : regularSubring s)) = 1
    rw [Units.mul_inv, map_one]
  exact eq_inv_of_mul_eq_one_right hmul

end RegularSpecializationBridge

section PairTraceSquaresBridge

variable {R S : Type*} [CommRing R] [CommRing S]

/-- `twiceMixed` of a matrix pair equals `2 tr(a) tr(b) tr(ab)` by `SL2.sq_trace_identity`. -/
theorem twiceMixed_ofPair (a b : SL₂ R) :
    (ofPair a b).twiceMixed = 2 * tr a * tr b * tr (a * b) := by
  simp only [ofPair, twiceMixed]
  exact (SL2.sq_trace_identity a b).symm

/-- `mixed` of a matrix pair recovers `tr(a) tr(b) tr(ab)` whenever `2` is invertible. -/
theorem mixed_ofPair (a b : SL₂ R) {half : R} (hhalf : half * 2 = 1) :
    (ofPair a b).mixed half = tr a * tr b * tr (a * b) := by
  rw [ofPair_eq_ofTraces, mixed_ofTraces half _ _ _ hhalf]

/-- The squared triple-product identity `(mixed)² = left * right * product` holds identically
for every matrix pair in `SL₂(R)` when `2` is invertible. -/
theorem mixed_sq_ofPair (a b : SL₂ R) {half : R} (hhalf : half * 2 = 1) :
    ((ofPair a b).mixed half) ^ 2 =
      (ofPair a b).left * (ofPair a b).right * (ofPair a b).product := by
  rw [mixed_ofPair a b hhalf]
  simp only [ofPair]
  ring

/-- The external trace with parameter `h = 1` recovers the commutator trace `tr [a, b]` on the
handlebody bar `45`. -/
theorem externalTrace_ofPair_one (a b : SL₂ R) {half : R} (hhalf : half * 2 = 1) :
    (ofPair a b).externalTrace half 1 = tr (a * b * a⁻¹ * b⁻¹) := by
  rw [ofPair_eq_ofTraces, externalTrace_ofTraces half 1 _ _ _ hhalf, SL2.trace_commutator]
  ring

/-- For a commuting longitude `lam = α I + β (a b)`, the external trace with parameter `h = β²`
recovers the longitude commutator trace `tr [a, lam]`. -/
theorem externalTrace_ofPair_longitude (a b lam : SL₂ R) {α β half : R}
    (hhalf : half * 2 = 1)
    (hlam : (lam : Matrix (Fin 2) (Fin 2) R) =
      α • 1 + β • ((a : Matrix (Fin 2) (Fin 2) R) * (b : Matrix (Fin 2) (Fin 2) R))) :
    (ofPair a b).externalTrace half (β ^ 2) = tr (a * lam * a⁻¹ * lam⁻¹) := by
  rw [ofPair_eq_ofTraces, externalTrace_ofTraces half (β ^ 2) _ _ _ hhalf,
    SL2.trace_commutator_longitude a b lam α β hlam]
  ring

/-- Functoriality of `PairTraceSquares.ofPair` under base change `SpecialLinearGroup.map`. -/
theorem map_ofPair (f : R →+* S) (a b : SL₂ R) :
    (ofPair a b).map f =
      ofPair (SpecialLinearGroup.map f a) (SpecialLinearGroup.map f b) := by
  have htr (g : SL₂ R) : tr (SpecialLinearGroup.map f g) = f (tr g) := by
    change (f.mapMatrix g.val).trace = f g.val.trace
    exact (AddMonoidHom.map_trace f.toAddMonoidHom g.val).symm
  simp only [PairTraceSquares.map, ofPair, map_pow, ← htr, ← map_mul, ← map_inv]

/-- Recovering the fourth squared trace `quotient` from `left, right, product, mixed` when `2`
is invertible. -/
theorem quotient_eq_of_mixed {half : R} (hhalf : half * 2 = 1) (p : PairTraceSquares R) :
    p.quotient = p.left * p.right + p.product - 2 * p.mixed half := by
  simp only [mixed, twiceMixed]
  linear_combination (p.left * p.right + p.product - p.quotient) * hhalf

end PairTraceSquaresBridge

section SignedMatchingRigidityBridge

/-- Scalar parameters for a regular squared-trace family specializing to a matching pin:
the specialization point `s : L`, knot parameters `(q, Q, h, H')` over `k`, and pin traces
`(x₀, y₀, X₀, Y₀, d₀)` in `L`. -/
structure MatchingPinParameters (k L : Type*) where
  /-- Specialization parameter in `L`. -/
  s : L
  /-- Degree-36 knot parameters over `k`. -/
  (q Q h H' : k)
  /-- Pin traces in `L`. -/
  (x₀ y₀ X₀ Y₀ d₀ : L)

/-- Equational, regularity, degree-36, and generic-independence hypotheses for a regular
squared-trace family `p : Fin 3 → PairTraceSquares (regularSubring P.s)` specializing to a
matching pin (`MatchingTrace` + `RationalSpecialization` + `External`). -/
structure SignedMatchingFamilySpec (k L : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] (P : MatchingPinParameters k L)
    (p : Fin 3 → PairTraceSquares (regularSubring P.s)) : Prop where
  hq : P.q ≠ 0
  hq₁ : P.q ^ 2 ≠ 1
  hQ : P.Q ≠ 0
  hQ₁ : P.Q ^ 2 ≠ 1
  hh : P.h ≠ 0
  hH : P.H' ≠ 0
  /-- Degree-36 condition on Weil's `j`-invariant (`External.jInvariant`). -/
  j_degree_36 :
    max (External.jInvariant P.q P.Q P.h P.H').num.natDegree
      (External.jInvariant P.q P.Q P.h P.H').denom.natDegree = 36
  /-- Pin specializations of the three squared-trace triples. -/
  hp₀ : (p 0).map (regularEval P.s) = ofTraces P.x₀ P.y₀ (algebraMap k L (Certificate.tr P.q))
  hp₁ : (p 1).map (regularEval P.s) = ofTraces P.X₀ P.Y₀ (algebraMap k L (Certificate.tr P.Q))
  hp₂ : (p 2).map (regularEval P.s) = ofTraces P.X₀ P.x₀ P.d₀
  /-- Matching equations at the pin. -/
  hpin₀ :
    P.x₀ = 2 + algebraMap k L P.h *
      (P.x₀ ^ 2 + P.y₀ ^ 2 + algebraMap k L (Certificate.tr P.q) ^ 2
        - P.x₀ * P.y₀ * algebraMap k L (Certificate.tr P.q) - 4)
  hpin₁ :
    P.y₀ = 2 + algebraMap k L P.H' *
      (P.X₀ ^ 2 + P.Y₀ ^ 2 + algebraMap k L (Certificate.tr P.Q) ^ 2
        - P.X₀ * P.Y₀ * algebraMap k L (Certificate.tr P.Q) - 4)
  hpin₂ : P.Y₀ = P.X₀ ^ 2 + P.x₀ ^ 2 + P.d₀ ^ 2 - P.X₀ * P.x₀ * P.d₀ - 2
  /-- Nonvanishing of the six pin traces used in recovery. -/
  hnonzero :
    P.x₀ ≠ 0 ∧ P.y₀ ≠ 0 ∧ P.X₀ ≠ 0 ∧ P.Y₀ ≠ 0 ∧
      algebraMap k L (Certificate.tr P.q) ≠ 0 ∧ algebraMap k L (Certificate.tr P.Q) ≠ 0
  /-- Constant peripheral squared traces on the two knot bars. -/
  hc : (p 0).product = RatFunc.constAt P.s (algebraMap k L (Certificate.tr P.q)) ^ 2
  hC : (p 1).product = RatFunc.constAt P.s (algebraMap k L (Certificate.tr P.Q)) ^ 2
  /-- Squared triple-product relations on all three bars. -/
  hm : ∀ i, ((p i).mixed (RatFunc.constAt P.s (2⁻¹))) ^ 2 =
    (p i).left * (p i).right * (p i).product
  /-- Polygon-matching external squared-trace identities across the three bars. -/
  hx : ((p 0).externalTrace (RatFunc.constAt P.s (2⁻¹))
      (RatFunc.constAt P.s (algebraMap k L P.h))) ^ 2 = (p 0).left ∧
    (p 0).left = (p 2).right
  hy : ((p 1).externalTrace (RatFunc.constAt P.s (2⁻¹))
      (RatFunc.constAt P.s (algebraMap k L P.H'))) ^ 2 = (p 0).right
  hY : ((p 2).externalTrace (RatFunc.constAt P.s (2⁻¹)) 1) ^ 2 = (p 1).right
  hX : (p 1).left = (p 2).left
  /-- Algebraic independence of the pin's conic chart coordinates over `k`. -/
  hgeneric :
    AlgebraicIndependent k
      ![P.x₀ - algebraMap k L (Certificate.x₀ P.q P.h) -
          algebraMap k L P.q * (P.y₀ - algebraMap k L (Certificate.y₀ P.q P.h)),
        P.X₀ - algebraMap k L P.Q * P.Y₀]

/-- Complete bundled data for a regular squared-trace family
`p : Fin 3 → PairTraceSquares (regularSubring params.s)` specializing to a generic matching pin
on a degree-36 matching surface (`MatchingTrace` + `RationalSpecialization` + `External`). -/
structure SignedMatchingFamilyData (k L : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] where
  /-- Scalar knot and pin parameters. -/
  params : MatchingPinParameters k L
  /-- Regular squared-trace triples on the three bars. -/
  p : Fin 3 → PairTraceSquares (regularSubring params.s)
  /-- Equational, regularity, degree-36, and generic-independence specification. -/
  spec : SignedMatchingFamilySpec k L params p

namespace SignedMatchingFamilyData

variable {k L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L]

/-- Recover the signed matching tuple `(x, y, X, Y, d)` over `regularSubring F.params.s`
satisfying `IsMatched`, specializing to `(x₀, y₀, X₀, Y₀, d₀)`, and squaring to the bar trace
squares. -/
theorem recover_signed (F : SignedMatchingFamilyData k L) :
    let P := F.params
    let c := (RatFunc.constAt P.s).comp (algebraMap k L)
    ∃ x y X Y d : regularSubring P.s,
      IsMatched (c (Certificate.tr P.q)) (c P.h) (c (Certificate.tr P.Q)) (c P.H')
        x y X Y (2 * d - X * x) ∧
      (regularEval P.s x = P.x₀ ∧ regularEval P.s y = P.y₀ ∧
        regularEval P.s X = P.X₀ ∧ regularEval P.s Y = P.Y₀ ∧ regularEval P.s d = P.d₀) ∧
      (x ^ 2 = (F.p 0).left ∧ y ^ 2 = (F.p 0).right ∧ X ^ 2 = (F.p 1).left ∧
        Y ^ 2 = (F.p 1).right ∧ d ^ 2 = (F.p 2).product) := by
  let _ : CharZero L := Algebra.charZero_of_charZero k L
  exact exists_signed_matching F.p F.spec.hp₀ F.spec.hp₁ F.spec.hp₂ F.spec.hpin₀ F.spec.hpin₁
    F.spec.hpin₂ F.spec.hnonzero F.spec.hc F.spec.hC F.spec.hm F.spec.hx F.spec.hy F.spec.hY
    F.spec.hX

/-- End-to-end signed matching constancy: the recovered signed coordinates `(x, y, X, Y, d)` are
constant rational functions equal to their exact pin values `(x₀, y₀, X₀, Y₀, d₀)`. -/
theorem signed_coordinates_eq_pin_const (F : SignedMatchingFamilyData k L) :
    let P := F.params
    let c := (RatFunc.constAt P.s).comp (algebraMap k L)
    ∃ x y X Y d : regularSubring P.s,
      IsMatched (c (Certificate.tr P.q)) (c P.h) (c (Certificate.tr P.Q)) (c P.H')
        x y X Y (2 * d - X * x) ∧
      ((x : RatFunc L) = RatFunc.C P.x₀ ∧ (y : RatFunc L) = RatFunc.C P.y₀ ∧
        (X : RatFunc L) = RatFunc.C P.X₀ ∧ (Y : RatFunc L) = RatFunc.C P.Y₀ ∧
        (d : RatFunc L) = RatFunc.C P.d₀) ∧
      (x ^ 2 = (F.p 0).left ∧ y ^ 2 = (F.p 0).right ∧ X ^ 2 = (F.p 1).left ∧
        Y ^ 2 = (F.p 1).right ∧ d ^ 2 = (F.p 2).product) := by
  obtain ⟨x, y, X, Y, d, hmatch, ⟨ex, ey, eX, eY, ed⟩, hsq⟩ := F.recover_signed
  obtain ⟨ax, ay, aX, aY, ad, hxC, hyC, hXC, hYC, hdC⟩ :=
    IsMatched.constant_of_generic_pin F.spec.hq F.spec.hq₁ F.spec.hQ F.spec.hQ₁ F.spec.hh
      F.spec.hH F.spec.j_degree_36 hmatch
      (by simpa only [ex, ey, eX, eY] using F.spec.hgeneric)
  exact ⟨x, y, X, Y, d, hmatch,
    ⟨(regularSubring_eq_C_of_eval hxC ex).2, (regularSubring_eq_C_of_eval hyC ey).2,
      (regularSubring_eq_C_of_eval hXC eX).2, (regularSubring_eq_C_of_eval hYC eY).2,
      (regularSubring_eq_C_of_eval hdC ed).2⟩, hsq⟩

/-- Every single squared trace in all three `PairTraceSquares` triples (all 12 entries: `left`,
`right`, `product`, AND `quotient` on bars `0, 1, 2`) is constant in `RatFunc L`, equal to its
pin value. -/
theorem all_squared_traces_constant (F : SignedMatchingFamilyData k L) :
    ∀ i : Fin 3,
      ((F.p i).left : RatFunc L) = RatFunc.C (regularEval F.params.s (F.p i).left) ∧
      ((F.p i).right : RatFunc L) = RatFunc.C (regularEval F.params.s (F.p i).right) ∧
      ((F.p i).product : RatFunc L) = RatFunc.C (regularEval F.params.s (F.p i).product) ∧
      ((F.p i).quotient : RatFunc L) = RatFunc.C (regularEval F.params.s (F.p i).quotient) := by
  let _ : CharZero L := Algebra.charZero_of_charZero k L
  obtain ⟨x, y, X, Y, d, -, ⟨hxC, hyC, hXC, hYC, hdC⟩, ⟨hxs, hys, hXs, hYs, hds⟩⟩ :=
    F.signed_coordinates_eq_pin_const
  let P := F.params
  let sub := (regularSubring P.s).subtype
  have hsub (r : regularSubring P.s) : sub r = (r : RatFunc L) := rfl
  have const_of_sq {r : regularSubring P.s} {v : L} (hv : (r : RatFunc L) = RatFunc.C v) :
      ((r ^ 2 : regularSubring P.s) : RatFunc L) = RatFunc.C (v ^ 2) := by
    rw [← hsub, map_pow, hsub, hv, map_pow]
  have const_triple (i : Fin 3)
      (hl : ∃ a : L, ((F.p i).left : RatFunc L) = RatFunc.C a)
      (hr : ∃ b : L, ((F.p i).right : RatFunc L) = RatFunc.C b)
      (hp : ∃ c : L, ((F.p i).product : RatFunc L) = RatFunc.C c) :
      ((F.p i).left : RatFunc L) = RatFunc.C (regularEval P.s (F.p i).left) ∧
      ((F.p i).right : RatFunc L) = RatFunc.C (regularEval P.s (F.p i).right) ∧
      ((F.p i).product : RatFunc L) = RatFunc.C (regularEval P.s (F.p i).product) ∧
      ((F.p i).quotient : RatFunc L) = RatFunc.C (regularEval P.s (F.p i).quotient) := by
    obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hr
    obtain ⟨c, hc⟩ := hp
    have hl' := (regularSubring_eq_C_of_eval ha rfl).2
    have hr' := (regularSubring_eq_C_of_eval hb rfl).2
    have hp' := (regularSubring_eq_C_of_eval hc rfl).2
    let m := (F.p i).mixed (RatFunc.constAt P.s (2⁻¹))
    let m0 := regularEval P.s m
    have hmsq : (m : RatFunc L) ^ 2 = RatFunc.C m0 ^ 2 := by
      have h1 : (m : RatFunc L) ^ 2 =
          ((F.p i).left : RatFunc L) * ((F.p i).right : RatFunc L) *
            ((F.p i).product : RatFunc L) := by
        have h0 := congrArg sub (F.spec.hm i)
        rw [map_pow, map_mul, map_mul] at h0
        exact h0
      have hm0sq : m0 ^ 2 =
          regularEval P.s (F.p i).left * regularEval P.s (F.p i).right *
            regularEval P.s (F.p i).product := by
        simpa only [map_pow, map_mul] using congrArg (regularEval P.s) (F.spec.hm i)
      rw [h1, hl', hr', hp', ← map_pow, hm0sq, map_mul, map_mul]
    have hmC : (m : RatFunc L) = RatFunc.C m0 := by
      have hfact : ((m : RatFunc L) - RatFunc.C m0) * ((m : RatFunc L) + RatFunc.C m0) = 0 := by
        linear_combination hmsq
      rcases mul_eq_zero.mp hfact with h1 | h2
      · exact sub_eq_zero.mp h1
      · have hneg : (m : RatFunc L) = RatFunc.C (-m0) := by
          rw [map_neg]
          exact eq_neg_of_add_eq_zero_left h2
        have hev : m0 = -m0 := (regularSubring_eq_C_of_eval hneg rfl).1.symm
        have hm0z : m0 = 0 := by
          have : (2 : L) * m0 = 0 := by linear_combination hev
          exact (mul_eq_zero.mp this).resolve_left (by norm_num)
        simpa only [hm0z, neg_zero] using hneg
    have hhalf : RatFunc.constAt P.s (2⁻¹) * (2 : regularSubring P.s) = 1 := by
      apply Subtype.ext
      change RatFunc.C (2⁻¹ : L) * (2 : RatFunc L) = 1
      rw [show (2 : RatFunc L) = RatFunc.C (2 : L) from (map_ofNat RatFunc.C 2).symm,
        ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : L) ≠ 0), map_one]
    have hq_eq : ((F.p i).quotient : RatFunc L) =
        ((F.p i).left : RatFunc L) * ((F.p i).right : RatFunc L) +
          ((F.p i).product : RatFunc L) - 2 * (m : RatFunc L) := by
      have h0 := congrArg sub (quotient_eq_of_mixed hhalf (F.p i))
      rw [map_sub, map_add, map_mul, map_mul, map_ofNat] at h0
      exact h0
    have hqC : ∃ q0 : L, ((F.p i).quotient : RatFunc L) = RatFunc.C q0 := by
      refine ⟨regularEval P.s (F.p i).left * regularEval P.s (F.p i).right +
        regularEval P.s (F.p i).product - 2 * m0, ?_⟩
      rw [hq_eq, hl', hr', hp', hmC]
      simp only [map_sub, map_add, map_mul, map_ofNat]
      rfl
    obtain ⟨q0, hq0⟩ := hqC
    exact ⟨hl', hr', hp', (regularSubring_eq_C_of_eval hq0 rfl).2⟩
  intro i
  fin_cases i
  · exact const_triple 0
      ⟨P.x₀ ^ 2, hxs ▸ const_of_sq hxC⟩
      ⟨P.y₀ ^ 2, hys ▸ const_of_sq hyC⟩
      ⟨algebraMap k L (Certificate.tr P.q) ^ 2, by
        rw [F.spec.hc]
        change (RatFunc.C (algebraMap k L (Certificate.tr P.q))) ^ 2 = _
        rw [map_pow]⟩
  · exact const_triple 1
      ⟨P.X₀ ^ 2, hXs ▸ const_of_sq hXC⟩
      ⟨P.Y₀ ^ 2, hYs ▸ const_of_sq hYC⟩
      ⟨algebraMap k L (Certificate.tr P.Q) ^ 2, by
        rw [F.spec.hC]
        change (RatFunc.C (algebraMap k L (Certificate.tr P.Q))) ^ 2 = _
        rw [map_pow]⟩
  · exact const_triple 2
      ⟨P.X₀ ^ 2, F.spec.hX ▸ hXs ▸ const_of_sq hXC⟩
      ⟨P.x₀ ^ 2, F.spec.hx.2 ▸ hxs ▸ const_of_sq hxC⟩
      ⟨P.d₀ ^ 2, hds ▸ const_of_sq hdC⟩

end SignedMatchingFamilyData

end SignedMatchingRigidityBridge

/-- **Section 2 Unifying Package:** bundles the three algebraic rigidity pillars of `External.lean`
(`matchingSurface_not_uniruled`, `longitude_trace_ne`, `zariski_dense_SL2`) together with regular
rational specialization (`RationalSpecialization`) and signed recovery (`MatchingTrace`). -/
structure ExternalSpecializationMatchingPackage.{u} (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (q Q h H' : k) where
  /-- Degree-36 condition on the matching surface `j`-invariant. -/
  j_degree_36 :
    max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36
  /-- Non-uniruledness of the degree-36 matching surface over any extension `L/k`. -/
  surface_constant :
    ∀ {L : Type u} [Field L] [Algebra k L] {T U Z : RatFunc L},
      (∀ P : MvPolynomial (Fin 2) k, P ≠ 0 →
        MvPolynomial.eval₂ ((RatFunc.C (K := L)).comp (algebraMap k L)) ![T, U] P ≠ 0) →
      (let ι : k → RatFunc L := fun a => RatFunc.C (algebraMap k L a);
        (U * Z) ^ 2 =
          a₄ (ι q) (ι Q) (ι h) (ι H') T * U ^ 4 + a₃ (ι q) (ι Q) (ι h) (ι H') T * U ^ 3 +
          a₂ (ι q) (ι Q) (ι h) (ι H') T * U ^ 2 + a₁ (ι q) (ι Q) (ι h) (ι H') T * U +
          a₀ (ι q) (ι Q) (ι h) (ι H') T) →
      ∃ T₀ U₀ Z₀ : L, T = RatFunc.C T₀ ∧ U = RatFunc.C U₀ ∧ Z = RatFunc.C Z₀
  /-- Generic longitude nonvanishing for every prime `p ≥ 5`, `n = ±2p`, `m ≠ 0`. -/
  longitude_nonvanishing :
    ∀ {p : ℕ} {n m : ℤ}, p.Prime → 5 ≤ p → (n = 2 * p ∨ n = -(2 * p)) → m ≠ 0 →
      ∃ u v : SL₂ ℂ, tr u = tr v ∧
        DoubleTwist.w u v ^ n * u * (DoubleTwist.w u v ^ n)⁻¹ = v ∧
        tr (u * v * u⁻¹ * v⁻¹) ≠ 2 ∧
        tr ((DoubleTwist.w v u ^ n * DoubleTwist.w u v ^ n) ^ m) ^ 2 ≠ 4
  /-- Polynomial Zariski density in `SL₂(k)` for infinite irreducible non-dihedral subgroups. -/
  sl2_dense :
    ∀ (G : Subgroup (SL₂ k)), Infinite G → SL2NoInvariantLine G → SL2NoInvariantLinePair G →
      SL2ZariskiDense G

namespace ExternalSpecializationMatchingPackage

/-- Construct Section 2's unifying package from any degree-36 matching parameter tuple. -/
theorem ofDegree36.{u} {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {q Q h H' : k}
    (hdeg : max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36) :
    ExternalSpecializationMatchingPackage k q Q h H' where
  j_degree_36 := hdeg
  surface_constant hTU hsurf := External.matchingSurface_not_uniruled hdeg hTU hsurf
  longitude_nonvanishing hp hp5 hn hm := External.longitude_trace_ne hp hp5 hn hm
  sl2_dense G hinf hline hpair P hP A := External.zariski_dense_SL2 G hinf hline hpair P hP A

/-- Rational specialization variant of matching-surface rigidity: if `(T, U)` are regular at
`s : L` and their specializations at `s` are algebraically independent over `k`, then `(T, U, Z)`
are constant in `RatFunc L`. -/
theorem surface_constant_of_regular_pin.{u} {k L : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [Field L] [Algebra k L] {q Q h H' : k}
    (P : ExternalSpecializationMatchingPackage k q Q h H')
    {s : L} {T U : regularSubring s} {Z : RatFunc L}
    (hi : AlgebraicIndependent k ![regularEval s T, regularEval s U])
    (hsurf : let ι : k → RatFunc L := fun a => RatFunc.C (algebraMap k L a);
      ((U : RatFunc L) * Z) ^ 2 =
        a₄ (ι q) (ι Q) (ι h) (ι H') (T : RatFunc L) * (U : RatFunc L) ^ 4 +
        a₃ (ι q) (ι Q) (ι h) (ι H') (T : RatFunc L) * (U : RatFunc L) ^ 3 +
        a₂ (ι q) (ι Q) (ι h) (ι H') (T : RatFunc L) * (U : RatFunc L) ^ 2 +
        a₁ (ι q) (ι Q) (ι h) (ι H') (T : RatFunc L) * (U : RatFunc L) +
        a₀ (ι q) (ι Q) (ι h) (ι H') (T : RatFunc L)) :
    ∃ Z₀ : L, (T : RatFunc L) = RatFunc.C (regularEval s T) ∧
      (U : RatFunc L) = RatFunc.C (regularEval s U) ∧ Z = RatFunc.C Z₀ := by
  have hTU : ∀ Qp : MvPolynomial (Fin 2) k, Qp ≠ 0 →
      MvPolynomial.eval₂ ((RatFunc.C (K := L)).comp (algebraMap k L))
        ![(T : RatFunc L), (U : RatFunc L)] Qp ≠ 0 := by
    intro Qp hQp
    refine eval₂_ratFunc_ne_zero_of_specialize s ![(T : RatFunc L), (U : RatFunc L)] ?_ ?_ hQp
    · intro i
      fin_cases i
      · exact mem_regularSubring_iff.mp T.property
      · exact mem_regularSubring_iff.mp U.property
    · have heq : (fun i : Fin 2 =>
          RatFunc.eval (RingHom.id L) s (![(T : RatFunc L), (U : RatFunc L)] i)) =
          ![regularEval s T, regularEval s U] := by
        funext i
        fin_cases i <;> exact (regularEval_apply _ _).symm
      rwa [heq]
  obtain ⟨T₀, U₀, Z₀, hT, hU, hZ⟩ := P.surface_constant hTU hsurf
  exact ⟨Z₀, (regularSubring_eq_C_of_eval hT rfl).2, (regularSubring_eq_C_of_eval hU rfl).2, hZ⟩

end ExternalSpecializationMatchingPackage

end ExternalSpecializationMatchingSection

/-! ### 3. Satellite Realization, Satellite Points & Matched Points Package -/

section SatelliteMatchedPointSection

open ExoticS4.Characters ExoticS4.Characters.SL2 ExoticS4.Characters.SatelliteRealization
open ExoticS4.Characters.MatchedPoint KnotBar.Satellite SweepAlgebra

section BasisChangeInvariance

variable {K : Type*} [CommRing K]

/-- Basis change by the identity matrix is the identity endomorphism of `SL₂(K)`. -/
theorem changeBasis_one (g : SL₂ K) : changeBasis (1 : (Matrix (Fin 2) (Fin 2) K)ˣ) g = g := by
  apply Subtype.ext
  change (1 : Matrix (Fin 2) (Fin 2) K) * g.val * (1 : Matrix (Fin 2) (Fin 2) K) = g.val
  simp

/-- Basis change defines a left action of `GL₂(K)` on `SL₂(K)`. -/
theorem changeBasis_mul_units (C D : (Matrix (Fin 2) (Fin 2) K)ˣ) (g : SL₂ K) :
    changeBasis (C * D) g = changeBasis C (changeBasis D g) := by
  apply Subtype.ext
  change ((C * D : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) * g.val *
      ((↑((C * D)⁻¹) : Matrix (Fin 2) (Fin 2) K)) =
    (C : Matrix (Fin 2) (Fin 2) K) *
      ((D : Matrix (Fin 2) (Fin 2) K) * g.val * (↑(D⁻¹) : Matrix (Fin 2) (Fin 2) K)) *
      (↑(C⁻¹) : Matrix (Fin 2) (Fin 2) K)
  simp [mul_assoc]

/-- Left inversion for `GL₂(K)` basis change. -/
theorem changeBasis_inv_cancel (C : (Matrix (Fin 2) (Fin 2) K)ˣ) (g : SL₂ K) :
    changeBasis C⁻¹ (changeBasis C g) = g := by
  rw [← changeBasis_mul_units, inv_mul_cancel, changeBasis_one]

/-- Right inversion for `GL₂(K)` basis change. -/
theorem changeBasis_cancel_inv (C : (Matrix (Fin 2) (Fin 2) K)ˣ) (g : SL₂ K) :
    changeBasis C (changeBasis C⁻¹ g) = g := by
  rw [← changeBasis_mul_units, mul_inv_cancel, changeBasis_one]

/-- `GL₂(K)` basis change preserves every commutator trace in `SL₂(K)`. -/
theorem trace_commutator_changeBasis (C : (Matrix (Fin 2) (Fin 2) K)ˣ) (a b : SL₂ K) :
    tr (changeBasis C a * changeBasis C b * (changeBasis C a)⁻¹ * (changeBasis C b)⁻¹) =
      tr (a * b * a⁻¹ * b⁻¹) := by
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, trace_changeBasis]

/-- `GL₂(K)` basis change preserves all four squared traces of `PairTraceSquares.ofPair`. -/
theorem pairTraceSquares_changeBasis (C : (Matrix (Fin 2) (Fin 2) K)ˣ) (a b : SL₂ K) :
    PairTraceSquares.ofPair (changeBasis C a) (changeBasis C b) =
      PairTraceSquares.ofPair a b := by
  simp only [PairTraceSquares.ofPair, ← map_inv, ← map_mul, trace_changeBasis]

/-- Independent `GL₂` basis changes on the three handle bars preserve unsigned polygon matching. -/
theorem polygonMatched_changeBasis {B : BarGroups} {R : Type} [CommRing R]
    (ρ : ∀ i, B.H i →* SL₂ R) (C : ∀ _ : Fin 3, (Matrix (Fin 2) (Fin 2) R)ˣ) {t : Fin 4 → R}
    (hm : PolygonMatched B (fun i g => tr (ρ i g)) t) :
    PolygonMatched B (fun i g => tr (changeBasis (C i) (ρ i g))) t := by
  simpa only [trace_changeBasis] using hm

/-- Independent `GL₂` basis changes on the three handle bars preserve squared polygon matching. -/
theorem polygonMatched_sq_changeBasis {B : BarGroups} {R : Type} [CommRing R]
    (ρ : ∀ i, B.H i →* SL₂ R) (C : ∀ _ : Fin 3, (Matrix (Fin 2) (Fin 2) R)ˣ) {t : Fin 4 → R}
    (hm : PolygonMatched B (fun i g => tr (ρ i g) ^ 2) t) :
    PolygonMatched B (fun i g => tr (changeBasis (C i) (ρ i g)) ^ 2) t := by
  simpa only [trace_changeBasis] using hm

end BasisChangeInvariance

section SatelliteAndBarGluing

/-- Two-stage gluing on the full satellite knot-bar group `BarGroupOf mD mJ lJ mT lT`: given
constituent `SL₂(K)` representations `(ρL, ρT, ρF)` with matching peripheral traces on both
regular meridians (`lJ ↔ mT` and `mD ↔ a b`), constructs a global representation preserving `ρL`,
conjugating `ρT` and `ρF` by `GL₂(K)` matrices, and matching every constituent trace and the
external commutator trace (`SatelliteRealization` + `SatellitePoint`). -/
theorem exists_barGroup_rep_of_constituents {K L T : Type*} [Field K] [Group L] [Group T]
    (mD mJ lJ : L) (mT lT : T) (hJ : Commute mJ lJ) (hT : Commute lT mT)
    (ρL : L →* SL₂ K) (ρT : T →* SL₂ K) (ρF : FreeGroup (Fin 2) →* SL₂ K)
    (hmJ : tr (ρL lJ) = tr (ρT mT)) (hlJ : tr (ρL mJ) = tr (ρT lT))
    (hpJ : tr (ρL (lJ * mJ)) = tr (ρT (mT * lT)))
    (hmD : tr (ρL mD) = tr (ρF (FreeGroup.of 0 * FreeGroup.of 1)))
    (hregJ : tr (ρL lJ) ^ 2 ≠ 4) (hregD : tr (ρL mD) ^ 2 ≠ 4) :
    ∃ (R : BarGroupOf mD mJ lJ mT lT →* SL₂ K)
      (C₁ C₂ : (Matrix (Fin 2) (Fin 2) K)ˣ),
      (∀ x : L, R (KnotBar.knot (link mJ lJ mT lT mD) (link mJ lJ mT lT x)) = ρL x) ∧
      (∀ y : T, R (KnotBar.knot (link mJ lJ mT lT mD) (companion mJ lJ mT lT y)) =
        changeBasis C₁ (ρT y)) ∧
      (∀ w : FreeGroup (Fin 2), R (KnotBar.free (link mJ lJ mT lT mD) w) =
        changeBasis C₂ (ρF w)) ∧
      (∀ y : T, tr (R (KnotBar.knot (link mJ lJ mT lT mD) (companion mJ lJ mT lT y))) =
        tr (ρT y)) ∧
      (∀ w : FreeGroup (Fin 2), tr (R (KnotBar.free (link mJ lJ mT lT mD) w)) = tr (ρF w)) ∧
      R (KnotBar.free (link mJ lJ mT lT mD) (FreeGroup.of 0 * FreeGroup.of 1)) =
        ρL mD := by
  obtain ⟨rK, C₁, hkL, hkT⟩ :=
    exists_satellite_rep mJ lJ mT lT hJ hT ρL ρT hmJ hlJ hpJ hregJ
  have hmer : tr (rK (link mJ lJ mT lT mD)) = tr (ρF (FreeGroup.of 0 * FreeGroup.of 1)) := by
    rw [hkL]
    exact hmD
  have hregK : tr (rK (link mJ lJ mT lT mD)) ^ 2 ≠ 4 := by
    rw [hkL]
    exact hregD
  obtain ⟨R, C₂, hK, hF⟩ := exists_knotBar_rep (link mJ lJ mT lT mD) rK ρF hmer hregK
  have hRL (x : L) : R (KnotBar.knot (link mJ lJ mT lT mD) (link mJ lJ mT lT x)) = ρL x := by
    change R (QuotientGroup.mk (Monoid.Coprod.inr (link mJ lJ mT lT x))) = ρL x
    rw [hK, hkL]
  have hRT (y : T) : R (KnotBar.knot (link mJ lJ mT lT mD) (companion mJ lJ mT lT y)) =
      changeBasis C₁ (ρT y) := by
    change R (QuotientGroup.mk (Monoid.Coprod.inr (companion mJ lJ mT lT y))) = _
    rw [hK, hkT]
  have hRF (w : FreeGroup (Fin 2)) :
      R (KnotBar.free (link mJ lJ mT lT mD) w) = changeBasis C₂ (ρF w) := hF w
  refine ⟨R, C₁, C₂, hRL, hRT, hRF,
    fun y => by rw [hRT, trace_changeBasis],
    fun w => by rw [hRF, trace_changeBasis], ?_⟩
  rw [KnotBar.free_pair, hRL]

/-- Integral local-ring gluing preserves all link traces, companion traces, and peripheral
identifications simultaneously (`SatelliteRealization`). -/
theorem exists_integral_satellite_rep_traces {K L T : Type*} [CommRing K] [IsLocalRing K]
    [Group L] [Group T] (mJ lJ : L) (mT lT : T) (hJ : Commute mJ lJ) (hT : Commute lT mT)
    (ρ : L →* SL₂ K) (σ : T →* SL₂ K)
    (hm : tr (ρ lJ) = tr (σ mT)) (hl : tr (ρ mJ) = tr (σ lT))
    (hp : tr (ρ (lJ * mJ)) = tr (σ (mT * lT))) (hreg : IsUnit (tr (ρ lJ) ^ 2 - 4)) :
    ∃ (R : GroupOf mJ lJ mT lT →* SL₂ K) (C : (Matrix (Fin 2) (Fin 2) K)ˣ),
      (∀ x, R (link mJ lJ mT lT x) = ρ x) ∧
      (∀ y, R (companion mJ lJ mT lT y) = changeBasis C (σ y)) ∧
      (∀ y, tr (R (companion mJ lJ mT lT y)) = tr (σ y)) ∧
      R (link mJ lJ mT lT lJ) = R (companion mJ lJ mT lT mT) ∧
      R (link mJ lJ mT lT mJ) = R (companion mJ lJ mT lT lT) := by
  obtain ⟨R, C, hL, hT'⟩ :=
    exists_integral_satellite_rep mJ lJ mT lT hJ hT ρ σ hm hl hp hreg
  exact ⟨R, C, hL, hT', fun y => by rw [hT', trace_changeBasis],
    congrArg R (longitude_eq mJ lJ mT lT), congrArg R (meridian_eq mJ lJ mT lT)⟩

end SatelliteAndBarGluing

section KnotBarPresentationBridge

variable {B : BarGroups}

/-- Under a `KnotBarPresentation`, the external circle `B.ext i.castSucc` has the exact same
`SL₂` trace as the commutator `[selfA, long]` regardless of the longitude orientation
(`MatchedPoint` + `Trace`). -/
theorem knotBarPresentation_external_commutator_trace {i : Fin 2}
    (P : KnotBarPresentation B i) {K : Type*} [CommRing K] (ρ : B.H i.castSucc →* SL₂ K) :
    tr (ρ (B.ext i.castSucc)) =
      tr (ρ (B.selfA i.castSucc) * ρ (B.long i.castSucc) *
        (ρ (B.selfA i.castSucc))⁻¹ * (ρ (B.long i.castSucc))⁻¹) := by
  rw [P.external_circle]
  rcases P.longitude with h | h
  · rw [h]
    simp only [map_mul, map_inv]
  · rw [h]
    simp only [map_mul, map_inv, SL2.trace_commutator_inv_right]

/-- Under a `KnotBarPresentation`, any `SL₂(K)` representation with regular meridian
`tr (ρ (selfA * selfB)) ^ 2 ≠ 4` satisfies the cleared-denominator external commutator equation
on bar `i.castSucc` (`MatchedPoint` + `Trace`). -/
theorem knotBarPresentation_external_trace_cleared {i : Fin 2}
    (P : KnotBarPresentation B i) {K : Type*} [Field K] (ρ : B.H i.castSucc →* SL₂ K)
    (hreg : tr (ρ (B.selfA i.castSucc * B.selfB i.castSucc)) ^ 2 ≠ 4) :
    (tr (ρ (B.selfA i.castSucc * B.selfB i.castSucc)) ^ 2 - 4) *
        (tr (ρ (B.ext i.castSucc)) - 2) =
      (tr (ρ (B.long i.castSucc)) ^ 2 - 4) *
        (tr (ρ (B.selfA i.castSucc)) ^ 2 + tr (ρ (B.selfB i.castSucc)) ^ 2 +
          tr (ρ (B.selfA i.castSucc * B.selfB i.castSucc)) ^ 2 -
          tr (ρ (B.selfA i.castSucc * B.selfB i.castSucc)) *
            tr (ρ (B.selfA i.castSucc)) * tr (ρ (B.selfB i.castSucc)) - 4) := by
  let D : SL2PeripheralData K :=
    { a := ρ (B.selfA i.castSucc)
      b := ρ (B.selfB i.castSucc)
      l := ρ (B.long i.castSucc)
      comm := by simpa only [map_mul] using (B.long_comm i.castSucc).map ρ
      reg := by simpa only [map_mul] using hreg }
  have hcl := D.commutator_eq_cleared
  rw [knotBarPresentation_external_commutator_trace P ρ]
  simpa only [D, ← map_mul] using hcl

/-- Explicit polygon values realized by `exists_polygonMatched_at_squarePoint` and preservation
of regularity (`≠ 4`) from `χ` to the realized representations (`MatchedPoint`). -/
theorem exists_polygonMatched_at_squarePoint_explicit {A K R : Type} [CommRing A] [Field K]
    [CharZero K] [CommRing R] [Algebra R A]
    (u : ∀ i, B.H i →* SL₂ A) (P : ∀ i : Fin 2, KnotBarPresentation B i)
    (χ : squareAlgebra (R := R) (externalTraces u) →+* K)
    (hJ : ∀ i : Fin 2, χ (squareSymbol u R i.castSucc (.piece 1 (P i).lJ)) ≠ 4)
    (hD : ∀ i : Fin 2, χ (squareSymbol u R i.castSucc (.piece 1 (P i).mD)) ≠ 4)
    {t : Fin 4 → A} (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) :
    ∃ ρ : ∀ i, B.H i →* SL₂ (AlgebraicClosure K),
      PolygonMatched B (fun i g => tr (ρ i g) ^ 2)
        ![tr (ρ 0 (B.selfA 0)) ^ 2, tr (ρ 0 (B.selfB 0)) ^ 2,
          tr (ρ 1 (B.selfA 1)) ^ 2, tr (ρ 1 (B.selfB 1)) ^ 2] ∧
      (∀ i (e : ExternalWord B i), tr (ρ i e.eval) ^ 2 =
        algebraMap K (AlgebraicClosure K) (χ (squareSymbol u R i e))) ∧
      (∀ i (e : ExternalWord B i), χ (squareSymbol u R i e) ≠ 4 → tr (ρ i e.eval) ^ 2 ≠ 4) := by
  obtain ⟨ρ, t', hmatch, hsq⟩ := exists_polygonMatched_at_squarePoint u R P χ hJ hD hm
  refine ⟨ρ, ?_, hsq, ?_⟩
  · exact ⟨⟨rfl, hmatch.p0.2.1.trans hmatch.p0.1.symm, hmatch.p0.2.2.trans hmatch.p0.1.symm⟩,
      ⟨rfl, hmatch.p1.2.trans hmatch.p1.1.symm⟩,
      ⟨rfl, hmatch.p2.2.trans hmatch.p2.1.symm⟩,
      ⟨rfl, hmatch.p3.2.trans hmatch.p3.1.symm⟩⟩
  · intro i e hne h4
    rw [hsq] at h4
    exact hne ((algebraMap K (AlgebraicClosure K)).injective (by simpa only [map_ofNat] using h4))

/-- Explicit polygon values and regularity preservation in the single-vertex surjective case
(`MatchedPoint.exists_polygonMatched_at_squarePoint_of_surjective`). -/
theorem exists_polygonMatched_at_squarePoint_surjective_explicit {A K R : Type} [CommRing A]
    [Field K] [CharZero K] [CommRing R] [Algebra R A]
    (u : ∀ i, B.H i →* SL₂ A) (hsurj : ∀ i, Function.Surjective (B.incl i 0))
    (χ : squareAlgebra (R := R) (externalTraces u) →+* K)
    {t : Fin 4 → A} (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) :
    ∃ ρ : ∀ i, B.H i →* SL₂ (AlgebraicClosure K),
      PolygonMatched B (fun i g => tr (ρ i g) ^ 2)
        ![tr (ρ 0 (B.selfA 0)) ^ 2, tr (ρ 0 (B.selfB 0)) ^ 2,
          tr (ρ 1 (B.selfA 1)) ^ 2, tr (ρ 1 (B.selfB 1)) ^ 2] ∧
      (∀ i (e : ExternalWord B i), tr (ρ i e.eval) ^ 2 =
        algebraMap K (AlgebraicClosure K) (χ (squareSymbol u R i e))) := by
  obtain ⟨ρ, t', hmatch, hsq⟩ :=
    exists_polygonMatched_at_squarePoint_of_surjective u R hsurj χ hm
  exact ⟨ρ,
    ⟨⟨rfl, hmatch.p0.2.1.trans hmatch.p0.1.symm, hmatch.p0.2.2.trans hmatch.p0.1.symm⟩,
      ⟨rfl, hmatch.p1.2.trans hmatch.p1.1.symm⟩,
      ⟨rfl, hmatch.p2.2.trans hmatch.p2.1.symm⟩,
      ⟨rfl, hmatch.p3.2.trans hmatch.p3.1.symm⟩⟩, hsq⟩

end KnotBarPresentationBridge

/-- **Section 3 Unifying Package:** bundles the satellite knot-bar presentations for `B : BarGroups`
together with vertex trace realization (`SatellitePoint`), per-bar gluing (`SatelliteRealization`),
and common squared-trace realization (`MatchedPoint`). -/
structure SatelliteMatchedPointPackage (B : BarGroups) where
  /-- Marked satellite presentations of the two knot bars `i = 0, 1`. -/
  presentation : ∀ i : Fin 2, KnotBarPresentation B i
  /-- Meridian identification `B.incl i.castSucc 1 mD = selfA * selfB` on both knot bars. -/
  meridian_eq_self_prod : ∀ i : Fin 2,
    B.incl i.castSucc 1 (presentation i).mD = B.selfA i.castSucc * B.selfB i.castSucc
  /-- Crossing-circle longitude equals the recorded gluing meridian on both knot bars. -/
  crossing_eq_gluing : ∀ i : Fin 2,
    B.incl i.castSucc 1 (presentation i).lJ = B.gluingMeridian i

namespace SatelliteMatchedPointPackage

/-- Construct Section 3's package directly from the two marked knot-bar presentations. -/
def ofPresentations {B : BarGroups} (P : ∀ i : Fin 2, KnotBarPresentation B i) :
    SatelliteMatchedPointPackage B where
  presentation := P
  meridian_eq_self_prod i := (P i).meridian_word
  crossing_eq_gluing i := (P i).crossing_meridian

/-- Realize a single knot bar `i : Fin 2` at any regular trace-subring point `ψ : S →+* K`
over an algebraically closed field of characteristic zero (`SatellitePoint` + `MatchedPoint`). -/
theorem realize_knotBar_at_trace_point {B : BarGroups} (S_pkg : SatelliteMatchedPointPackage B)
    {A K : Type} [CommRing A] [Field K] [IsAlgClosed K] [CharZero K]
    (i : Fin 2) (u : B.H i.castSucc →* SL₂ A) (S : Subring A) (ψ : S →+* K)
    (h : ∀ e : ExternalWord B i.castSucc, tr (u e.eval) ∈ S)
    (hJ : ψ ⟨_, h (.piece 1 (S_pkg.presentation i).lJ)⟩ ^ 2 ≠ 4)
    (hD : ψ ⟨_, h (.piece 1 (S_pkg.presentation i).mD)⟩ ^ 2 ≠ 4) :
    ∃ ρ : B.H i.castSucc →* SL₂ K,
      ∀ e : ExternalWord B i.castSucc, tr (ρ e.eval) = ψ ⟨_, h e⟩ :=
  (S_pkg.presentation i).exists_rep_at_point u S ψ h hJ hD

/-- Realize a full polygon-matched triple at any regular field point `χ` of the common
squared-trace algebra (`MatchedPoint`). -/
theorem realize_matched_at_squarePoint {B : BarGroups} (S_pkg : SatelliteMatchedPointPackage B)
    {A K R : Type} [CommRing A] [Field K] [CharZero K] [CommRing R] [Algebra R A]
    (u : ∀ i, B.H i →* SL₂ A) (χ : squareAlgebra (R := R) (externalTraces u) →+* K)
    (hJ : ∀ i : Fin 2,
      χ (squareSymbol u R i.castSucc (.piece 1 (S_pkg.presentation i).lJ)) ≠ 4)
    (hD : ∀ i : Fin 2,
      χ (squareSymbol u R i.castSucc (.piece 1 (S_pkg.presentation i).mD)) ≠ 4)
    {t : Fin 4 → A} (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) :
    ∃ (ρ : ∀ i, B.H i →* SL₂ (AlgebraicClosure K)) (t' : Fin 4 → AlgebraicClosure K),
      PolygonMatched B (fun i g => tr (ρ i g) ^ 2) t' ∧
      ∀ i (e : ExternalWord B i), tr (ρ i e.eval) ^ 2 =
        algebraMap K (AlgebraicClosure K) (χ (squareSymbol u R i e)) :=
  exists_polygonMatched_at_squarePoint u R S_pkg.presentation χ hJ hD hm

end SatelliteMatchedPointPackage

end SatelliteMatchedPointSection

/-! ### 4. Matched Coordinate Ring, Matching Trace Point, Affine Rigidity & Pin Point -/

section CoordinateRingPinRigiditySection

open ExoticS4 ExoticS4.Characters ExoticS4.Characters.SL2
open ExoticS4.Characters.SatelliteRealization ExoticS4.Characters.MatchedPoint
open ExoticS4.Characters.MatchedCoordinateRing SweepAlgebra

section UniversalCoordinateRingBridge

variable (B : BarGroups) (R : Type) [CommRing R]

/-- The unique `R`-algebra specialization morphism `CoordinateRing B R →ₐ[R] S` determined by
any polygon-matched family `u : ∀ i, B.H i →* SL₂ S` (`MatchedCoordinateRing`). -/
def specializationOf {S : Type} [CommRing S] [Algebra R S]
    (u : ∀ i, B.H i →* SL₂ S) {t : Fin 4 → S}
    (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) :
    CoordinateRing B R →ₐ[R] S :=
  (existsUnique_specialization B R u hm).choose

/-- The universal family pushed forward by `specializationOf` recovers `u` on every word. -/
theorem specializationOf_universal {S : Type} [CommRing S] [Algebra R S]
    (u : ∀ i, B.H i →* SL₂ S) {t : Fin 4 → S}
    (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) (i : Fin 3) (g : B.H i) :
    Matrix.SpecialLinearGroup.map (specializationOf B R u hm).toRingHom (universal B R i g) =
      u i g :=
  (existsUnique_specialization B R u hm).choose_spec.1 i g

/-- Uniqueness of `specializationOf`: any algebra hom inducing `u` equals `specializationOf`. -/
theorem specializationOf_unique {S : Type} [CommRing S] [Algebra R S]
    (u : ∀ i, B.H i →* SL₂ S) {t : Fin 4 → S}
    (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t)
    (ψ : CoordinateRing B R →ₐ[R] S)
    (hψ : ∀ i g, Matrix.SpecialLinearGroup.map ψ.toRingHom (universal B R i g) = u i g) :
    ψ = specializationOf B R u hm :=
  (existsUnique_specialization B R u hm).choose_spec.2 ψ hψ

/-- Pushing forward a polygon-matched family along an `R`-algebra map commutes with
`specializationOf`. -/
theorem specializationOf_comp {S T : Type} [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T]
    (u : ∀ i, B.H i →* SL₂ S) {t : Fin 4 → S}
    (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) (φ : S →ₐ[R] T) :
    let u' : ∀ i, B.H i →* SL₂ T := fun i =>
      (Matrix.SpecialLinearGroup.map φ.toRingHom).comp (u i)
    have hm' : PolygonMatched B (fun i g => tr (u' i g) ^ 2) (fun j => φ (t j)) := by
      have htr (i : Fin 3) (g : B.H i) : tr (u' i g) ^ 2 = φ (tr (u i g) ^ 2) := by
        change (φ.toRingHom.mapMatrix (u i g).val).trace ^ 2 = φ ((u i g).val.trace ^ 2)
        rw [map_pow, AddMonoidHom.map_trace]
        rfl
      simp_rw [htr]
      exact ⟨⟨congrArg φ hm.p0.1, congrArg φ hm.p0.2.1, congrArg φ hm.p0.2.2⟩,
        ⟨congrArg φ hm.p1.1, congrArg φ hm.p1.2⟩,
        ⟨congrArg φ hm.p2.1, congrArg φ hm.p2.2⟩,
        ⟨congrArg φ hm.p3.1, congrArg φ hm.p3.2⟩⟩
    φ.comp (specializationOf B R u hm) = specializationOf B R u' hm' := by
  intro u' hm'
  apply specializationOf_unique
  intro i g
  have h1 := specializationOf_universal B R u hm i g
  apply Subtype.ext
  ext a b
  change φ (((Matrix.SpecialLinearGroup.map (specializationOf B R u hm).toRingHom
    (universal B R i g)).val) a b) = (u' i g).val a b
  rw [h1]
  rfl

/-- `specializationOf` maps the four tautological `polygonValues` to the matching vector `t`. -/
theorem specializationOf_polygonValues {S : Type} [CommRing S] [Algebra R S]
    (u : ∀ i, B.H i →* SL₂ S) {t : Fin 4 → S}
    (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) (j : Fin 4) :
    specializationOf B R u hm (polygonValues B R j) = t j := by
  have htr (i : Fin 3) (g : B.H i) :
      specializationOf B R u hm (tr (universal B R i g) ^ 2) = tr (u i g) ^ 2 := by
    have h1 := specializationOf_universal B R u hm i g
    rw [← h1]
    change (specializationOf B R u hm).toRingHom ((universal B R i g).val.trace ^ 2) =
      ((specializationOf B R u hm).toRingHom.mapMatrix (universal B R i g).val).trace ^ 2
    rw [map_pow]
    exact congrArg (· ^ 2)
      (AddMonoidHom.map_trace (specializationOf B R u hm).toRingHom.toAddMonoidHom
        (universal B R i g).val)
  fin_cases j
  · change specializationOf B R u hm (tr (universal B R 0 (B.selfA 0)) ^ 2) = t 0
    rw [htr]
    exact hm.p0.1
  · change specializationOf B R u hm (tr (universal B R 0 (B.selfB 0)) ^ 2) = t 1
    rw [htr]
    exact hm.p1.1
  · change specializationOf B R u hm (tr (universal B R 1 (B.selfA 1)) ^ 2) = t 2
    rw [htr]
    exact hm.p2.1
  · change specializationOf B R u hm (tr (universal B R 1 (B.selfB 1)) ^ 2) = t 3
    rw [htr]
    exact hm.p3.1

/-- Induced `R`-algebra morphism `ExternalAlgebra B R →ₐ[R] S` from any polygon-matched family
`u : ∀ i, B.H i →* SL₂ S`, obtained by restricting `specializationOf` to `ExternalAlgebra B R`. -/
def externalAlgHomOfMatched {S : Type} [CommRing S] [Algebra R S]
    (u : ∀ i, B.H i →* SL₂ S) {t : Fin 4 → S}
    (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) :
    ExternalAlgebra B R →ₐ[R] S :=
  (specializationOf B R u hm).comp (ExternalAlgebra B R).val

/-- On every external squared-trace generator `squareSymbol`, `externalAlgHomOfMatched` evaluates
to `tr (u i e.eval) ^ 2`. -/
theorem externalAlgHomOfMatched_squareSymbol {S : Type} [CommRing S] [Algebra R S]
    (u : ∀ i, B.H i →* SL₂ S) {t : Fin 4 → S}
    (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t)
    (i : Fin 3) (e : ExternalWord B i) :
    externalAlgHomOfMatched B R u hm (squareSymbol (universal B R) R i e) =
      tr (u i e.eval) ^ 2 := by
  change (specializationOf B R u hm) (tr (universal B R i e.eval) ^ 2) = _
  have h1 := specializationOf_universal B R u hm i e.eval
  rw [← h1]
  change (specializationOf B R u hm).toRingHom ((universal B R i e.eval).val.trace ^ 2) =
    ((specializationOf B R u hm).toRingHom.mapMatrix (universal B R i e.eval).val).trace ^ 2
  rw [map_pow]
  exact congrArg (· ^ 2)
    (AddMonoidHom.map_trace (specializationOf B R u hm).toRingHom.toAddMonoidHom
      (universal B R i e.eval).val)

/-- Combining `MatchedCoordinateRing.exists_matched_of_external_point` with
`existsUnique_specialization`: every regular field point `χ : ExternalAlgebra B R →+* K` over
an `R`-algebra field `K` of characteristic zero lifts simultaneously to a polygon-matched triple
`ρ` over `AlgebraicClosure K` AND a unique `R`-algebra specialization
`φ : CoordinateRing B R →ₐ[R] AlgebraicClosure K` realizing every external squared trace. -/
theorem exists_matched_and_specialization_of_external_point {K : Type} [Field K] [CharZero K]
    [Algebra R (AlgebraicClosure K)]
    (P : ∀ i : Fin 2, KnotBarPresentation B i) (χ : ExternalAlgebra B R →+* K)
    (hJ : ∀ i : Fin 2, χ (squareSymbol (universal B R) R i.castSucc (.piece 1 (P i).lJ)) ≠ 4)
    (hD : ∀ i : Fin 2, χ (squareSymbol (universal B R) R i.castSucc (.piece 1 (P i).mD)) ≠ 4) :
    ∃ (ρ : ∀ i, B.H i →* SL₂ (AlgebraicClosure K))
      (φ : CoordinateRing B R →ₐ[R] AlgebraicClosure K),
      (∀ i g, Matrix.SpecialLinearGroup.map φ.toRingHom (universal B R i g) = ρ i g) ∧
      (∀ i (e : ExternalWord B i), tr (ρ i e.eval) ^ 2 =
        algebraMap K (AlgebraicClosure K) (χ (squareSymbol (universal B R) R i e))) := by
  obtain ⟨ρ, t, hmatch, hsq⟩ := exists_matched_of_external_point B R P χ hJ hD
  exact ⟨ρ, specializationOf B R ρ hmatch, specializationOf_universal B R ρ hmatch, hsq⟩

end UniversalCoordinateRingBridge

section RigidityInvarianceAndSubalgebraConstancy

/-- A homomorphism `χ : squareAlgebra (R := R) (externalTraces u) →+* RatFunc L` that maps
`R` and every external squared-trace generator `squareSymbol` into constant rational functions
maps the ENTIRE `squareAlgebra` into `RatFunc.C.range`. -/
theorem squareAlgebra_hom_constant_of_generators {B : BarGroups} {A R L : Type}
    [CommRing A] [CommRing R] [Algebra R A] [Field L]
    (u : ∀ i, B.H i →* SL₂ A)
    (χ : squareAlgebra (R := R) (externalTraces u) →+* RatFunc L)
    (hR : ∀ r : R, ∃ c : L, χ (algebraMap R _ r) = RatFunc.C c)
    (hgen : ∀ i (e : ExternalWord B i), ∃ c : L, χ (squareSymbol u R i e) = RatFunc.C c)
    (z : squareAlgebra (R := R) (externalTraces u)) :
    ∃ c : L, χ z = RatFunc.C c := by
  rcases z with ⟨x, hx⟩
  refine Algebra.adjoin_induction
    (p := fun y hy => ∃ c : L, χ ⟨y, hy⟩ = RatFunc.C c) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨⟨i, e⟩, rfl⟩
    exact hgen i e
  · intro r
    exact hR r
  · rintro x y hx hy ⟨cx, hcx⟩ ⟨cy, hcy⟩
    refine ⟨cx + cy, ?_⟩
    have hadd : (⟨x + y, Subalgebra.add_mem _ hx hy⟩ :
        squareAlgebra (R := R) (externalTraces u)) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [hadd, map_add, hcx, hcy, map_add]
  · rintro x y hx hy ⟨cx, hcx⟩ ⟨cy, hcy⟩
    refine ⟨cx * cy, ?_⟩
    have hmul : (⟨x * y, Subalgebra.mul_mem _ hx hy⟩ :
        squareAlgebra (R := R) (externalTraces u)) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [hmul, map_mul, hcx, hcy, map_mul]

/-- Exact pin-value constancy under `MatchedPinData.Rigid` (`PinPoint` + `AffineRigidity`):
every external squared trace is not only constant, it equals `RatFunc.C` of the pin's value. -/
theorem external_family_eq_pin_const_of_rigid {B : BarGroups} {A k L R : Type}
    [CommRing A] [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
    [CommRing R] [Algebra R A]
    (pin : MatchedPinData k B) (rigid : pin.Rigid)
    (u : ∀ i, B.H i →* SL₂ A) (P : ∀ i : Fin 2, KnotBarPresentation B i)
    (χ : squareAlgebra (R := R) (externalTraces u) →+* RatFunc L)
    {t : Fin 4 → A} (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t)
    (bad : Finset L) (s₀ : L) (hs : s₀ ∉ bad)
    (hpoles : ∀ i e, ∀ a ∉ bad, (χ (squareSymbol u R i e)).denom.eval a ≠ 0)
    (hpin : ∀ i e, (χ (squareSymbol u R i e)).eval (RingHom.id L) s₀ =
      algebraMap k L (tr (pin.ρ i e.eval) ^ 2)) :
    ∀ i e, χ (squareSymbol u R i e) =
      RatFunc.C (algebraMap k L (tr (pin.ρ i e.eval) ^ 2)) := by
  have hconst := external_family_constant pin rigid u R P χ hm bad s₀ hs hpoles hpin
  intro i e
  obtain ⟨a, ha⟩ := hconst i e
  exact (ratFunc_eq_C_of_eval ha (hpin i e)).2

/-- Exact pin-value constancy under `MatchedPinData.AffineRigid` + `MatchedPinData.Realizable`
(`PinPoint` + `AffineRigidity`). -/
theorem external_family_eq_pin_const_of_affineRigid {B : BarGroups} {A k L R : Type}
    [CommRing A] [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
    [CommRing R] [Algebra R A]
    (pin : MatchedPinData k B) (rigid : pin.AffineRigid) (hreal : pin.Realizable)
    (u : ∀ i, B.H i →* SL₂ A)
    (χ : squareAlgebra (R := R) (externalTraces u) →+* RatFunc L)
    {t : Fin 4 → A} (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) (s₀ : L)
    (hpoles : ∀ i e, ∀ a, (χ (squareSymbol u R i e)).denom.eval a ≠ 0)
    (hpin : ∀ i e, (χ (squareSymbol u R i e)).eval (RingHom.id L) s₀ =
      algebraMap k L (tr (pin.ρ i e.eval) ^ 2)) :
    ∀ i e, χ (squareSymbol u R i e) =
      RatFunc.C (algebraMap k L (tr (pin.ρ i e.eval) ^ 2)) := by
  have hconst :=
    external_family_constant_of_affineRigid pin rigid hreal u R χ hm s₀ hpoles hpin
  intro i e
  obtain ⟨a, ha⟩ := hconst i e
  exact (ratFunc_eq_C_of_eval ha (hpin i e)).2

/-- Universal coordinate-ring form of affine pin rigidity: every regular rational point
`χ : ExternalAlgebra B R →+* RatFunc L` of the universal external algebra specializing to an
affine-rigid realizable pin equals the pin constant on every external word, and maps the entire
`ExternalAlgebra B R` into `RatFunc.C.range` whenever `R` maps into constants. -/
theorem universal_externalAlgebra_constant_of_affineRigid {B : BarGroups} {k L R : Type}
    [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L] [CommRing R]
    (pin : MatchedPinData k B) (rigid : pin.AffineRigid) (hreal : pin.Realizable)
    (χ : ExternalAlgebra B R →+* RatFunc L) (s₀ : L)
    (hpoles : ∀ i e, ∀ a, (χ (squareSymbol (universal B R) R i e)).denom.eval a ≠ 0)
    (hpin : ∀ i e, (χ (squareSymbol (universal B R) R i e)).eval (RingHom.id L) s₀ =
      algebraMap k L (tr (pin.ρ i e.eval) ^ 2)) :
    (∀ i e, χ (squareSymbol (universal B R) R i e) =
      RatFunc.C (algebraMap k L (tr (pin.ρ i e.eval) ^ 2))) ∧
    ((∀ r : R, ∃ c : L, χ (algebraMap R _ r) = RatFunc.C c) →
      ∀ z : ExternalAlgebra B R, ∃ c : L, χ z = RatFunc.C c) := by
  have hgen := external_family_eq_pin_const_of_affineRigid pin rigid hreal
    (universal B R) χ (universal_matched B R) s₀ hpoles hpin
  exact ⟨hgen, fun hR z => squareAlgebra_hom_constant_of_generators (universal B R) χ hR
    (fun i e => ⟨_, hgen i e⟩) z⟩

/-- `ExternalRigid` implies `ExternalAffineRigid` directly (`AffineRigidity`). -/
theorem externalRigid_imp_externalAffineRigid {k : Type} [Field k] {B : BarGroups}
    {ρ : ∀ i, B.H i →* SL₂ k} (h : ExternalRigid B ρ) : ExternalAffineRigid B ρ :=
  fun L _ _ _ ρ' r t' s₀ hr hreg hpin hm =>
    h L ρ' r t' ∅ s₀ (Finset.notMem_empty s₀) hr (fun i w a _ => hreg i w a) hpin hm

/-- `ExternalRigid` is invariant under independent `GL₂(k)` basis changes on the three bars
(`AffineRigidity` + `SatelliteRealization`). -/
theorem externalRigid_changeBasis_iff {k : Type} [Field k] {B : BarGroups}
    (ρ : ∀ i, B.H i →* SL₂ k) (C : ∀ _ : Fin 3, (Matrix (Fin 2) (Fin 2) k)ˣ) :
    ExternalRigid B ρ ↔
      ExternalRigid B (fun i => (changeBasis (C i)).comp (ρ i)) := by
  have htr (i : Fin 3) (w : ExternalWord B i) :
      ((changeBasis (C i) (ρ i w.eval)).val.trace) ^ 2 = (ρ i w.eval).val.trace ^ 2 := by
    exact congrArg (· ^ 2) (trace_changeBasis (C i) (ρ i w.eval))
  constructor
  · intro h L _ _ _ ρ' r t' bad s₀ hs hr hreg hpin hm
    exact h L ρ' r t' bad s₀ hs hr hreg
      (fun i w => by simpa only [MonoidHom.comp_apply, htr] using hpin i w) hm
  · intro h L _ _ _ ρ' r t' bad s₀ hs hr hreg hpin hm
    exact h L ρ' r t' bad s₀ hs hr hreg
      (fun i w => by simpa only [MonoidHom.comp_apply, htr] using hpin i w) hm

/-- `ExternalAffineRigid` is invariant under independent `GL₂(k)` basis changes on the three bars
(`AffineRigidity` + `SatelliteRealization`). -/
theorem externalAffineRigid_changeBasis_iff {k : Type} [Field k] {B : BarGroups}
    (ρ : ∀ i, B.H i →* SL₂ k) (C : ∀ _ : Fin 3, (Matrix (Fin 2) (Fin 2) k)ˣ) :
    ExternalAffineRigid B ρ ↔
      ExternalAffineRigid B (fun i => (changeBasis (C i)).comp (ρ i)) := by
  have htr (i : Fin 3) (w : ExternalWord B i) :
      ((changeBasis (C i) (ρ i w.eval)).val.trace) ^ 2 = (ρ i w.eval).val.trace ^ 2 := by
    exact congrArg (· ^ 2) (trace_changeBasis (C i) (ρ i w.eval))
  constructor
  · intro h L _ _ _ ρ' r t' s₀ hr hreg hpin hm
    exact h L ρ' r t' s₀ hr hreg
      (fun i w => by simpa only [MonoidHom.comp_apply, htr] using hpin i w) hm
  · intro h L _ _ _ ρ' r t' s₀ hr hreg hpin hm
    exact h L ρ' r t' s₀ hr hreg
      (fun i w => by simpa only [MonoidHom.comp_apply, htr] using hpin i w) hm

end RigidityInvarianceAndSubalgebraConstancy

section FixedKnotRigidityBridge

/-- Bundled fixed-knot degree-36 pin rigidity setup over a knot field `k₀`, pin field `k`, and
ambient algebraically closed extension `L` (`MatchingTracePoint` + `PinPoint` +
`MatchedCoordinateRing`). -/
structure FixedKnotPinRigiditySetup (B : BarGroups) (k₀ : Type*) (k L : Type)
    [Field k₀] [IsAlgClosed k₀] [CharZero k₀] [Field k] [CharZero k]
    [Field L] [IsAlgClosed L] [Algebra k₀ L] [Algebra k L] where
  /-- The matched pin carrying narrow markings and affine rigidity. -/
  pin : MatchedPin k B
  /-- Marked satellite presentations of the two knot bars. -/
  presentation : ∀ i : Fin 2, KnotBarPresentation B i
  /-- Free-pair generators surject onto the handlebody group `B.H 2`. -/
  handle_gen : Function.Surjective (FreeGroup.lift ![B.selfA 2, B.selfB 2])
  /-- External circle on bar `45` is the commutator of its two self circles. -/
  handle_ext : B.ext 2 = B.selfA 2 * B.selfB 2 * (B.selfA 2)⁻¹ * (B.selfB 2)⁻¹
  /-- Knot parameters `(q, Q, h, H')` over `k₀`. -/
  (q Q h H' : k₀)
  hq : q ≠ 0
  hQ : Q ≠ 0
  /-- Degree-36 condition on Weil's `j`-invariant (`External.jInvariant`). -/
  j_degree_36 :
    max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36
  /-- Compatibility of the pin knot data `(c, C, h, H')` with `(q, Q, h, H')` in `L`. -/
  hdata :
    algebraMap k L pin.c = algebraMap k₀ L (Certificate.tr q) ∧
    algebraMap k L pin.C = algebraMap k₀ L (Certificate.tr Q) ∧
    algebraMap k L pin.h = algebraMap k₀ L h ∧
    algebraMap k L pin.H' = algebraMap k₀ L H'
  /-- Algebraic independence of the pin conic coordinates over the knot field `k₀`. -/
  hgeneric :
    AlgebraicIndependent k₀
      ![algebraMap k L pin.x - algebraMap k₀ L (Certificate.x₀ q h) -
          algebraMap k₀ L q * (algebraMap k L pin.y - algebraMap k₀ L (Certificate.y₀ q h)),
        algebraMap k L pin.X - algebraMap k₀ L Q * algebraMap k L pin.Y]
  /-- Nonvanishing of the six pin traces entering signed recovery. -/
  hnz : pin.x ≠ 0 ∧ pin.y ≠ 0 ∧ pin.X ≠ 0 ∧ pin.Y ≠ 0 ∧ pin.c ≠ 0 ∧ pin.C ≠ 0

namespace FixedKnotPinRigiditySetup

variable {B : BarGroups} {k₀ : Type*} {k L : Type}
  [Field k₀] [IsAlgClosed k₀] [CharZero k₀] [Field k] [CharZero k]
  [Field L] [IsAlgClosed L] [Algebra k₀ L] [Algebra k L]

/-- Realizability of the underlying pin from its knot-bar presentations. -/
theorem pin_realizable (S : FixedKnotPinRigiditySetup B k₀ k L) :
    S.pin.toMatchedPinData.Realizable :=
  S.pin.toMatchedPinData.realizable_of_presentation S.presentation

/-- Any regular external family through the pin whose link and companion constituents are fixed
equals the exact pin constant `RatFunc.C (algebraMap k L (tr (pin.ρ i w.eval) ^ 2))` on every
external word (`MatchingTracePoint`). -/
theorem family_eq_pin_const (S : FixedKnotPinRigiditySetup B k₀ k L)
    (ρ : ∀ i, B.H i →* SL₂ (AlgebraicClosure (RatFunc L)))
    (r : ∀ i, ExternalWord B i → RatFunc L) (t : Fin 4 → AlgebraicClosure (RatFunc L)) (s : L)
    (hρ : ∀ i w, algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L)) (r i w) =
      tr (ρ i w.eval) ^ 2)
    (hreg : ∀ i w, (r i w).denom.eval s ≠ 0)
    (hpin : ∀ i w, (r i w).eval (RingHom.id L) s =
      algebraMap k L (tr (S.pin.ρ i w.eval) ^ 2))
    (hm : PolygonMatched B (fun i g => tr (ρ i g) ^ 2) t)
    (hfixed : ∀ (i : Fin 2) (j : Fin 3) (w : B.piece i.castSucc j), j ≠ 0 →
      ∃ a : L, r i.castSucc (.piece j w) = RatFunc.C a) :
    ∀ i w, r i w = RatFunc.C (algebraMap k L (tr (S.pin.ρ i w.eval) ^ 2)) := by
  have hconst := external_family_constant_of_fixed_knots S.pin.toMatchedPinData S.presentation
    S.handle_gen S.handle_ext S.hq S.hQ S.j_degree_36 S.hdata S.hgeneric S.hnz
    ρ r t s hρ hreg hpin hm hfixed
  intro i w
  obtain ⟨a, ha⟩ := hconst i w
  exact (ratFunc_eq_C_of_eval ha (hpin i w)).2

/-- Any rational point `χ` of the squared-trace algebra specializing to the pin with fixed knot
constituents equals the exact pin constant on every `squareSymbol` (`PinPoint`). -/
theorem squarePoint_eq_pin_const (S : FixedKnotPinRigiditySetup B k₀ k L)
    {A R : Type} [CommRing A] [CommRing R] [Algebra R A]
    (u : ∀ i, B.H i →* SL₂ A)
    (χ : squareAlgebra (R := R) (externalTraces u) →+* RatFunc L)
    {t : Fin 4 → A} (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t) (s : L)
    (hreg : ∀ i e, (χ (squareSymbol u R i e)).denom.eval s ≠ 0)
    (hpin : ∀ i e, (χ (squareSymbol u R i e)).eval (RingHom.id L) s =
      algebraMap k L (tr (S.pin.ρ i e.eval) ^ 2))
    (hfixed : ∀ (i : Fin 2) (j : Fin 3) (w : B.piece i.castSucc j), j ≠ 0 →
      ∃ a : L, χ (squareSymbol u R i.castSucc (.piece j w)) = RatFunc.C a) :
    ∀ i e, χ (squareSymbol u R i e) =
      RatFunc.C (algebraMap k L (tr (S.pin.ρ i e.eval) ^ 2)) := by
  have hconst := external_family_constant_at_squarePoint_of_fixed_knots S.pin S.presentation
    S.handle_gen S.handle_ext S.hq S.hQ S.j_degree_36 S.hdata S.hgeneric S.hnz
    u R χ hm s hreg hpin hfixed
  intro i e
  obtain ⟨a, ha⟩ := hconst i e
  exact (ratFunc_eq_C_of_eval ha (hpin i e)).2

/-- Universal coordinate-ring version of fixed-knot pin rigidity: any rational point
`χ : ExternalAlgebra B R →+* RatFunc L` specializing to the pin with fixed knot constituents
equals the exact pin constant on every external word, and maps the entire `ExternalAlgebra B R`
into `RatFunc.C.range` whenever `R` maps into constants. -/
theorem universal_externalAlgebra_eq_pin_const (S : FixedKnotPinRigiditySetup B k₀ k L)
    {R : Type} [CommRing R] (χ : ExternalAlgebra B R →+* RatFunc L) (s : L)
    (hreg : ∀ i e, (χ (squareSymbol (universal B R) R i e)).denom.eval s ≠ 0)
    (hpin : ∀ i e, (χ (squareSymbol (universal B R) R i e)).eval (RingHom.id L) s =
      algebraMap k L (tr (S.pin.ρ i e.eval) ^ 2))
    (hfixed : ∀ (i : Fin 2) (j : Fin 3) (w : B.piece i.castSucc j), j ≠ 0 →
      ∃ a : L, χ (squareSymbol (universal B R) R i.castSucc (.piece j w)) = RatFunc.C a) :
    (∀ i e, χ (squareSymbol (universal B R) R i e) =
      RatFunc.C (algebraMap k L (tr (S.pin.ρ i e.eval) ^ 2))) ∧
    ((∀ r : R, ∃ c : L, χ (algebraMap R _ r) = RatFunc.C c) →
      ∀ z : ExternalAlgebra B R, ∃ c : L, χ z = RatFunc.C c) := by
  have hgen := S.squarePoint_eq_pin_const (universal B R) χ (universal_matched B R) s
    hreg hpin hfixed
  exact ⟨hgen, fun hR z => squareAlgebra_hom_constant_of_generators (universal B R) χ hR
    (fun i e => ⟨_, hgen i e⟩) z⟩

end FixedKnotPinRigiditySetup

end FixedKnotRigidityBridge

/-- **Section 4 Unifying Package:** bundles the universal polygon-matched coordinate ring,
realizability, affine rigidity, and pin-point constancy for `(B, R, k)`. -/
structure CoordinateRingPinRigidityPackage (B : BarGroups) (R k : Type)
    [CommRing R] [Field k] [CharZero k] where
  /-- Matched pin with narrow Heegaard markings and affine rigidity. -/
  pin : MatchedPin k B
  /-- Marked knot-bar presentations certifying realizability of the pin. -/
  satPkg : SatelliteMatchedPointPackage B
  /-- Realizability of the pin (`PinPoint`). -/
  realizable : pin.toMatchedPinData.Realizable
  /-- Affine rigidity of the pin (`AffineRigidity`). -/
  affine_rigid : ExternalAffineRigid B pin.ρ
  /-- Tautological universal family is polygon-matched (`MatchedCoordinateRing`). -/
  universal_is_matched :
    PolygonMatched B (fun i g => tr (universal B R i g) ^ 2) (polygonValues B R)

namespace CoordinateRingPinRigidityPackage

/-- Construct Section 4's package from a `MatchedPin` and a `SatelliteMatchedPointPackage`. -/
def mkOfPin {B : BarGroups} {R k : Type} [CommRing R] [Field k] [CharZero k]
    (pin : MatchedPin k B) (satPkg : SatelliteMatchedPointPackage B) :
    CoordinateRingPinRigidityPackage B R k where
  pin := pin
  satPkg := satPkg
  realizable := pin.toMatchedPinData.realizable_of_presentation satPkg.presentation
  affine_rigid := (pin.toMatchedPinData.affineRigid_iff).mp pin.affineRigid
  universal_is_matched := universal_matched B R

/-- Every rational point `χ : ExternalAlgebra B R →+* RatFunc L` regular on `𝔸¹_L` specializing
to the package's pin equals the exact pin constant on every external word. -/
theorem universal_affine_constancy {B : BarGroups} {R k L : Type}
    [CommRing R] [Field k] [CharZero k] [Field L] [IsAlgClosed L] [Algebra k L]
    (pkg : CoordinateRingPinRigidityPackage B R k)
    (χ : ExternalAlgebra B R →+* RatFunc L) (s₀ : L)
    (hpoles : ∀ i e, ∀ a, (χ (squareSymbol (universal B R) R i e)).denom.eval a ≠ 0)
    (hpin : ∀ i e, (χ (squareSymbol (universal B R) R i e)).eval (RingHom.id L) s₀ =
      algebraMap k L (tr (pkg.pin.ρ i e.eval) ^ 2)) :
    (∀ i e, χ (squareSymbol (universal B R) R i e) =
      RatFunc.C (algebraMap k L (tr (pkg.pin.ρ i e.eval) ^ 2))) ∧
    ((∀ r : R, ∃ c : L, χ (algebraMap R _ r) = RatFunc.C c) →
      ∀ z : ExternalAlgebra B R, ∃ c : L, χ z = RatFunc.C c) :=
  universal_externalAlgebra_constant_of_affineRigid pkg.pin.toMatchedPinData
    pkg.pin.affineRigid pkg.realizable χ s₀ hpoles hpin

/-- Realize any field point of the universal external algebra specializing to the pin as a
polygon-matched triple of `SL₂` representations over `AlgebraicClosure (RatFunc L)`. -/
theorem realize_universal_at_pin {B : BarGroups} {R k L : Type}
    [CommRing R] [Field k] [CharZero k] [Field L] [Algebra k L]
    (pkg : CoordinateRingPinRigidityPackage B R k)
    (χ : ExternalAlgebra B R →+* RatFunc L) (s₀ : L)
    (hpin : ∀ i e, (χ (squareSymbol (universal B R) R i e)).eval (RingHom.id L) s₀ =
      algebraMap k L (tr (pkg.pin.ρ i e.eval) ^ 2)) :
    ∃ (ρ : ∀ i, B.H i →* SL₂ (AlgebraicClosure (RatFunc L)))
      (t' : Fin 4 → AlgebraicClosure (RatFunc L)),
      PolygonMatched B (fun i g => tr (ρ i g) ^ 2) t' ∧
      ∀ i e, tr (ρ i e.eval) ^ 2 =
        algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L))
          (χ (squareSymbol (universal B R) R i e)) :=
  exists_family_at_pin pkg.pin.toMatchedPinData (universal B R) R pkg.satPkg.presentation
    χ pkg.universal_is_matched s₀ hpin

end CoordinateRingPinRigidityPackage

end CoordinateRingPinRigiditySection

/-! ### 5. Master Matched External Character Rigidity Unifying Assembly -/

section MasterRigidityAssemblySection

open ExoticS4 ExoticS4.Characters ExoticS4.Characters.SL2 ExoticS4.Characters.DoubleTwist
open ExoticS4.Characters.TranscendentalDensity ExoticS4.Characters.PairTraceSquares
open ExoticS4.Characters.SatelliteRealization ExoticS4.Characters.MatchedPoint
open ExoticS4.Characters.MatchedCoordinateRing SweepAlgebra TauCeti.RationalSpecialization

/-- **Master Unifying Structure (`MatchedExternalCharacterRigidityMaster`):** connects all four
packages and all fifteen `Paper.Characters` leaf modules into a single coherent trace-density,
external-specialization, satellite-realization, and pin-rigidity interface. -/
structure MatchedExternalCharacterRigidityMaster
    (B : BarGroups) (R k₀ : Type) (k : Type) (n : ℤ) (q Q h H' : k₀)
    [CommRing R] [Field k₀] [IsAlgClosed k₀] [CharZero k₀] [Field k] [CharZero k] where
  /-- Section 1 package: double-twist longitude witness, irreducibility, and torus density. -/
  sec1Density : TraceCompanionLongitudeDensityPackage n
  /-- Section 2 package: degree-36 matching surface, longitude nonvanishing, and `SL₂` density. -/
  sec2External : ExternalSpecializationMatchingPackage k₀ q Q h H'
  /-- Section 3 package: marked knot-bar presentations and satellite/matched realization. -/
  sec3Satellite : SatelliteMatchedPointPackage B
  /-- Section 4 package: universal matched coordinate ring, realizability, and affine rigidity. -/
  sec4PinRigidity : CoordinateRingPinRigidityPackage B R k
  /-- Coherence: Sections 3 and 4 share the exact same satellite knot-bar presentations. -/
  satellite_coherence : sec4PinRigidity.satPkg = sec3Satellite

namespace MatchedExternalCharacterRigidityMaster

/-- Construct a coherent `MatchedExternalCharacterRigidityMaster` from any prime parameter
`p ≥ 5` (`n = ±2p`), degree-36 matching parameters `(q, Q, h, H')` over `k₀`, matched pin `pin`,
and marked knot-bar presentations `P`. -/
theorem exists_master {B : BarGroups} {R k₀ k : Type}
    [CommRing R] [Field k₀] [IsAlgClosed k₀] [CharZero k₀] [Field k] [CharZero k]
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {n : ℤ} (hn : n = 2 * p ∨ n = -(2 * p))
    {q Q h H' : k₀}
    (hdeg : max (External.jInvariant q Q h H').num.natDegree
      (External.jInvariant q Q h H').denom.natDegree = 36)
    (pin : MatchedPin k B) (P : ∀ i : Fin 2, KnotBarPresentation B i) :
    ∃ M : MatchedExternalCharacterRigidityMaster B R k₀ k n q Q h H',
      M.sec4PinRigidity.pin = pin ∧
      M.sec3Satellite.presentation = P := by
  obtain ⟨pkg1⟩ := TraceCompanionLongitudeDensityPackage.exists_of_prime hp hp5 hn
  let pkg2 := ExternalSpecializationMatchingPackage.ofDegree36 hdeg
  let pkg3 := SatelliteMatchedPointPackage.ofPresentations P
  let pkg4 := CoordinateRingPinRigidityPackage.mkOfPin (R := R) pin pkg3
  exact ⟨⟨pkg1, pkg2, pkg3, pkg4, rfl⟩, rfl, rfl⟩

/-- **Master Theorem 1 (Section 1 + External — Trace, Companion, Longitude & Torus Density):**
unifies `Trace`, `Companion`, `Longitude`, `TranscendentalDensityTorus`,
`TranscendentalDensity`, and `External`:
1. every active companion witness for an odd prime `p` has `r ^ p = b ^ 2 = -I`, `tr b = 0`,
   regular semisimple braid axis `tr r ^ 2 = 2 + ξ + ξ⁻¹ ≠ 4` disjoint from trivial traces,
   and spanned centralizer;
2. for every prime `p ≥ 5` and `n = ±2p`, there is an irreducible double-twist representation
   whose preferred longitude is regular of infinite order, generating an infinite subgroup with no
   invariant line that is Zariski dense whenever it preserves no unordered pair of lines;
3. over any algebraically closed field `K`, every infinite subgroup fixing no line and no
   unordered pair of lines is Zariski dense, while the diagonal torus normalizer shows the pair
   exclusion is sharp. -/
theorem master_trace_companion_longitude_density
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) {n : ℤ} (hn : n = 2 * p ∨ n = -(2 * p)) :
    (∀ {K : Type*} [Field K] [IsAlgClosed K] (W : ActiveCompanionWitness K p),
      ((W.r ^ p : SL₂ K) : Matrix (Fin 2) (Fin 2) K) = -1 ∧ tr W.b = 0 ∧
      tr W.r ^ 2 ≠ 4 ∧ tr W.r ^ 2 ≠ tr (1 : SL₂ K) ^ 2) ∧
    (∃ W : DoubleTwistLongitudeWitness n,
      ¬ IsReduciblePair (W.u : Matrix (Fin 2) (Fin 2) ℂ) (W.v : Matrix (Fin 2) (Fin 2) ℂ) ∧
      tr W.longitude ^ 2 ≠ 4 ∧ ¬ IsOfFinOrder W.longitude ∧
      (∀ G : Subgroup (SL₂ ℂ), W.u ∈ G → W.v ∈ G →
        Infinite G ∧ SL2NoInvariantLine G ∧ (SL2NoInvariantLinePair G → SL2ZariskiDense G))) ∧
    (∀ {K : Type*} [Field K] [IsAlgClosed K] (G : Subgroup (SL₂ K)),
      Infinite G → SL2NoInvariantLine G → SL2NoInvariantLinePair G → SL2ZariskiDense G) ∧
    (∀ {K : Type*} [Field K] {z : Kˣ}, ¬ IsOfFinOrder z →
      let N := Subgroup.normalizer (SpecialLinearGroup.diagonalTorus K 2 : Set (SL₂ K))
      diagonalHom z ∈ N ∧ SL2NoInvariantLine N ∧ ¬ SL2ZariskiDense N) := by
  obtain ⟨W⟩ := DoubleTwistLongitudeWitness.exists_of_prime hp hp5 hn
  refine ⟨?_, ⟨W, W.irreducible, W.longitude_regular.1, W.longitude_not_isOfFinOrder, ?_⟩,
    ?_, ?_⟩
  · intro K _ _ C
    obtain ⟨hf, _, _, _, _, _, _, _, hne4, hne1⟩ := C.spectral_disjointness
    exact ⟨hf, C.tr_b_eq_zero, hne4, hne1⟩
  · intro G hu hv
    exact ⟨W.subgroup_infinite_of_longitude_mem (W.longitude_mem_subgroup hu hv),
      noInvariantLine_of_irreducible_pair hu hv W.irreducible,
      fun hpair => zariskiDense_of_doubleTwist_longitude_witness W hu hv hpair⟩
  · intro K _ _ G hinf hline hpair P hP A
    exact External.zariski_dense_SL2 G hinf hline hpair P hP A
  · intro K _ z hz
    obtain ⟨hd, hline, -, hnd⟩ := diagonalNormalizer_not_zariskiDense hz
    exact ⟨hd, hline, hnd⟩

/-- **Master Theorem 2 (Section 2 — External Specialization & Signed Matching Recovery):**
unifies `External`, `RationalSpecialization`, `MatchingTrace`, and `Trace`:
for any `SignedMatchingFamilyData k L`, simultaneously:
1. the signed coordinates `(x, y, X, Y, d)` over `regularSubring F.s` satisfy `IsMatched` and
   equal the constant pin values `(F.x₀, F.y₀, F.X₀, F.Y₀, F.d₀)` in `RatFunc L`;
2. all 12 squared traces `(F.p i).left, right, product, quotient` (`i : Fin 3`) are constant in
   `RatFunc L`, equal to their exact specializations at `F.s`;
3. every regular rational pair `(T, U)` on the degree-36 matching surface whose specializations
   at `s` are algebraically independent over `k` is constant in `(T, U, Z)`. -/
theorem master_external_specialization_signed_matching.{u}
    {k L : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L]
    (F : SignedMatchingFamilyData k L) :
    (let P := F.params
      let c := (RatFunc.constAt P.s).comp (algebraMap k L)
      ∃ x y X Y d : regularSubring P.s,
        IsMatched (c (Certificate.tr P.q)) (c P.h) (c (Certificate.tr P.Q)) (c P.H')
          x y X Y (2 * d - X * x) ∧
        (x : RatFunc L) = RatFunc.C P.x₀ ∧ (y : RatFunc L) = RatFunc.C P.y₀ ∧
        (X : RatFunc L) = RatFunc.C P.X₀ ∧ (Y : RatFunc L) = RatFunc.C P.Y₀ ∧
        (d : RatFunc L) = RatFunc.C P.d₀) ∧
    (∀ i : Fin 3,
      ((F.p i).left : RatFunc L) = RatFunc.C (regularEval F.params.s (F.p i).left) ∧
      ((F.p i).right : RatFunc L) = RatFunc.C (regularEval F.params.s (F.p i).right) ∧
      ((F.p i).product : RatFunc L) = RatFunc.C (regularEval F.params.s (F.p i).product) ∧
      ((F.p i).quotient : RatFunc L) = RatFunc.C (regularEval F.params.s (F.p i).quotient)) ∧
    (∀ {s : L} {T U : regularSubring s} {Z : RatFunc L},
      AlgebraicIndependent k ![regularEval s T, regularEval s U] →
      (let P := F.params
        let ι : k → RatFunc L := fun a => RatFunc.C (algebraMap k L a)
        ((U : RatFunc L) * Z) ^ 2 =
          Certificate.a₄ (ι P.q) (ι P.Q) (ι P.h) (ι P.H') (T : RatFunc L) * (U : RatFunc L) ^ 4 +
          Certificate.a₃ (ι P.q) (ι P.Q) (ι P.h) (ι P.H') (T : RatFunc L) * (U : RatFunc L) ^ 3 +
          Certificate.a₂ (ι P.q) (ι P.Q) (ι P.h) (ι P.H') (T : RatFunc L) * (U : RatFunc L) ^ 2 +
          Certificate.a₁ (ι P.q) (ι P.Q) (ι P.h) (ι P.H') (T : RatFunc L) * (U : RatFunc L) +
          Certificate.a₀ (ι P.q) (ι P.Q) (ι P.h) (ι P.H') (T : RatFunc L)) →
      ∃ Z₀ : L, (T : RatFunc L) = RatFunc.C (regularEval s T) ∧
        (U : RatFunc L) = RatFunc.C (regularEval s U) ∧ Z = RatFunc.C Z₀) := by
  obtain ⟨x, y, X, Y, d, hmatch, ⟨hx, hy, hX, hY, hd⟩, -⟩ := F.signed_coordinates_eq_pin_const
  let pkg2 := ExternalSpecializationMatchingPackage.ofDegree36 F.spec.j_degree_36
  exact ⟨⟨x, y, X, Y, d, hmatch, hx, hy, hX, hY, hd⟩,
    F.all_squared_traces_constant,
    fun hi hsurf => pkg2.surface_constant_of_regular_pin hi hsurf⟩

/-- **Master Theorem 3 (Sections 3 + 4 — Universal Coordinate Ring, Realization & Pin Rigidity):**
unifies `SatelliteRealization`, `SatellitePoint`, `MatchedPoint`, `MatchedCoordinateRing`,
`MatchingTracePoint`, `AffineRigidity`, and `PinPoint` for a `CoordinateRingPinRigidityPackage`:
1. every polygon-matched family `u` over an `R`-algebra `S` induces a unique specialization
   `CoordinateRing B R →ₐ[R] S` sending `polygonValues` to `t` and `squareSymbol` to squared
   external traces;
2. every regular field point `χ : ExternalAlgebra B R →+* K` (`CharZero K`) lifts to a
   polygon-matched triple over `AlgebraicClosure K`;
3. `ExternalAffineRigid B pkg.pin.ρ` holds and is invariant under all per-bar `GL₂(k)` basis
   changes;
4. every rational point `χ : ExternalAlgebra B R →+* RatFunc L` regular on `𝔸¹_L` specializing to
   the pin equals `RatFunc.C (algebraMap k L (tr (pin.ρ i e.eval) ^ 2))` on every external word,
   and maps the entire `ExternalAlgebra B R` into `RatFunc.C.range` whenever `R` maps into
   constants. -/
theorem master_satellite_coordinate_rigidity_pin {B : BarGroups} {R k : Type}
    [CommRing R] [Field k] [CharZero k]
    (pkg : CoordinateRingPinRigidityPackage B R k) :
    (∀ {S : Type} [CommRing S] [Algebra R S] (u : ∀ i, B.H i →* SL₂ S) {t : Fin 4 → S}
      (hm : PolygonMatched B (fun i g => tr (u i g) ^ 2) t),
      (∀ i g, Matrix.SpecialLinearGroup.map (specializationOf B R u hm).toRingHom
        (universal B R i g) = u i g) ∧
      (∀ j, specializationOf B R u hm (polygonValues B R j) = t j) ∧
      (∀ i e, externalAlgHomOfMatched B R u hm (squareSymbol (universal B R) R i e) =
        tr (u i e.eval) ^ 2)) ∧
    (∀ {K : Type} [Field K] [CharZero K] (χ : ExternalAlgebra B R →+* K),
      (∀ i : Fin 2, χ (squareSymbol (universal B R) R i.castSucc
        (.piece 1 (pkg.satPkg.presentation i).lJ)) ≠ 4) →
      (∀ i : Fin 2, χ (squareSymbol (universal B R) R i.castSucc
        (.piece 1 (pkg.satPkg.presentation i).mD)) ≠ 4) →
      ∃ (ρ : ∀ i, B.H i →* SL₂ (AlgebraicClosure K)) (t : Fin 4 → AlgebraicClosure K),
        PolygonMatched B (fun i g => tr (ρ i g) ^ 2) t ∧
        ∀ i e, tr (ρ i e.eval) ^ 2 =
          algebraMap K (AlgebraicClosure K) (χ (squareSymbol (universal B R) R i e))) ∧
    (∀ C : ∀ _ : Fin 3, (Matrix (Fin 2) (Fin 2) k)ˣ,
      ExternalAffineRigid B (fun i => (changeBasis (C i)).comp (pkg.pin.ρ i))) ∧
    (∀ {L : Type} [Field L] [IsAlgClosed L] [Algebra k L]
      (χ : ExternalAlgebra B R →+* RatFunc L) (s₀ : L),
      (∀ i e, ∀ a, (χ (squareSymbol (universal B R) R i e)).denom.eval a ≠ 0) →
      (∀ i e, (χ (squareSymbol (universal B R) R i e)).eval (RingHom.id L) s₀ =
        algebraMap k L (tr (pkg.pin.ρ i e.eval) ^ 2)) →
      (∀ i e, χ (squareSymbol (universal B R) R i e) =
        RatFunc.C (algebraMap k L (tr (pkg.pin.ρ i e.eval) ^ 2))) ∧
      ((∀ r : R, ∃ c : L, χ (algebraMap R _ r) = RatFunc.C c) →
        ∀ z : ExternalAlgebra B R, ∃ c : L, χ z = RatFunc.C c)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S _ _ u t hm
    exact ⟨specializationOf_universal B R u hm, specializationOf_polygonValues B R u hm,
      externalAlgHomOfMatched_squareSymbol B R u hm⟩
  · intro K _ _ χ hJ hD
    exact exists_matched_of_external_point B R pkg.satPkg.presentation χ hJ hD
  · intro C
    exact (externalAffineRigid_changeBasis_iff pkg.pin.ρ C).mp pkg.affine_rigid
  · intro L _ _ _ χ s₀ hpoles hpin
    exact pkg.universal_affine_constancy χ s₀ hpoles hpin

/-- **Capstone Theorem (Paper X §§3.1–3.3 & §5.1 — All 15 `Paper.Characters` Leaves):**
from a single coherent `MatchedExternalCharacterRigidityMaster B R k₀ k n q Q h H'`,
simultaneously delivers:
1. the irreducible double-twist longitude witness with infinite-order regular longitude, its
   subgroup infiniteness & Zariski density criterion, and `External.longitude_trace_ne`;
2. degree-36 matching-surface rigidity over every regular pin specialization;
3. satellite knot-bar meridian/commutator identities and universal coordinate-ring realization at
   every regular point of `ExternalAlgebra B R`;
4. `GL₂`-invariant affine rigidity and exact pin-value constancy on every external word (and on the
   whole `ExternalAlgebra B R`) for every affine-regular rational family through the pin;
5. exact pin-value constancy for every fixed-knot rational family through the pin whenever a
   `FixedKnotPinRigiditySetup` attaches to `M.sec4PinRigidity.pin`. -/
theorem capstone_matched_external_character_rigidity
    {B : BarGroups} {R k₀ k : Type} {n : ℤ} {q Q h H' : k₀}
    [CommRing R] [Field k₀] [IsAlgClosed k₀] [CharZero k₀] [Field k] [CharZero k]
    (M : MatchedExternalCharacterRigidityMaster B R k₀ k n q Q h H') :
    -- (1) Double-twist longitude infiniteness, irreducibility, and Zariski density
    (¬ IsReduciblePair (M.sec1Density.longitudeWitness.u : Matrix (Fin 2) (Fin 2) ℂ)
        (M.sec1Density.longitudeWitness.v : Matrix (Fin 2) (Fin 2) ℂ) ∧
      tr M.sec1Density.longitudeWitness.longitude ^ 2 ≠ 4 ∧
      ¬ IsOfFinOrder M.sec1Density.longitudeWitness.longitude) ∧
    -- (2) Degree-36 matching surface rigidity at any regular independent pin
    (∀ {L : Type} [Field L] [Algebra k₀ L] {s : L} {T U : regularSubring s} {Z : RatFunc L},
      AlgebraicIndependent k₀ ![regularEval s T, regularEval s U] →
      (let ι : k₀ → RatFunc L := fun a => RatFunc.C (algebraMap k₀ L a);
        ((U : RatFunc L) * Z) ^ 2 =
          Certificate.a₄ (ι q) (ι Q) (ι h) (ι H') (T : RatFunc L) * (U : RatFunc L) ^ 4 +
          Certificate.a₃ (ι q) (ι Q) (ι h) (ι H') (T : RatFunc L) * (U : RatFunc L) ^ 3 +
          Certificate.a₂ (ι q) (ι Q) (ι h) (ι H') (T : RatFunc L) * (U : RatFunc L) ^ 2 +
          Certificate.a₁ (ι q) (ι Q) (ι h) (ι H') (T : RatFunc L) * (U : RatFunc L) +
          Certificate.a₀ (ι q) (ι Q) (ι h) (ι H') (T : RatFunc L)) →
      ∃ Z₀ : L, (T : RatFunc L) = RatFunc.C (regularEval s T) ∧
        (U : RatFunc L) = RatFunc.C (regularEval s U) ∧ Z = RatFunc.C Z₀) ∧
    -- (3) Satellite knot-bar commutator trace identity & universal realization at pin
    ((∀ (i : Fin 2) (F : Type*) [CommRing F] (ρ : B.H i.castSucc →* SL₂ F),
        tr (ρ (B.ext i.castSucc)) =
          tr (ρ (B.selfA i.castSucc) * ρ (B.long i.castSucc) *
            (ρ (B.selfA i.castSucc))⁻¹ * (ρ (B.long i.castSucc))⁻¹)) ∧
      (∀ {L : Type} [Field L] [Algebra k L]
        (χ : ExternalAlgebra B R →+* RatFunc L) (s₀ : L),
        (∀ i e, (χ (squareSymbol (universal B R) R i e)).eval (RingHom.id L) s₀ =
          algebraMap k L (tr (M.sec4PinRigidity.pin.ρ i e.eval) ^ 2)) →
        ∃ (ρ : ∀ i, B.H i →* SL₂ (AlgebraicClosure (RatFunc L)))
          (t' : Fin 4 → AlgebraicClosure (RatFunc L)),
          PolygonMatched B (fun i g => tr (ρ i g) ^ 2) t' ∧
          ∀ i e, tr (ρ i e.eval) ^ 2 =
            algebraMap (RatFunc L) (AlgebraicClosure (RatFunc L))
              (χ (squareSymbol (universal B R) R i e)))) ∧
    -- (4) GL₂-invariant affine rigidity & exact pin-value constancy on ExternalAlgebra B R
    ((∀ C : ∀ _ : Fin 3, (Matrix (Fin 2) (Fin 2) k)ˣ,
        ExternalAffineRigid B (fun i => (changeBasis (C i)).comp (M.sec4PinRigidity.pin.ρ i))) ∧
      (∀ {L : Type} [Field L] [IsAlgClosed L] [Algebra k L]
        (χ : ExternalAlgebra B R →+* RatFunc L) (s₀ : L),
        (∀ i e, ∀ a, (χ (squareSymbol (universal B R) R i e)).denom.eval a ≠ 0) →
        (∀ i e, (χ (squareSymbol (universal B R) R i e)).eval (RingHom.id L) s₀ =
          algebraMap k L (tr (M.sec4PinRigidity.pin.ρ i e.eval) ^ 2)) →
        ∀ i e, χ (squareSymbol (universal B R) R i e) =
          RatFunc.C (algebraMap k L (tr (M.sec4PinRigidity.pin.ρ i e.eval) ^ 2)))) ∧
    -- (5) Fixed-knot degree-36 pin rigidity on the universal external algebra
    (∀ {L : Type} [Field L] [IsAlgClosed L] [Algebra k₀ L] [Algebra k L]
      (S : FixedKnotPinRigiditySetup B k₀ k L),
      S.pin = M.sec4PinRigidity.pin →
      ∀ (χ : ExternalAlgebra B R →+* RatFunc L) (s : L),
        (∀ i e, (χ (squareSymbol (universal B R) R i e)).denom.eval s ≠ 0) →
        (∀ i e, (χ (squareSymbol (universal B R) R i e)).eval (RingHom.id L) s =
          algebraMap k L (tr (M.sec4PinRigidity.pin.ρ i e.eval) ^ 2)) →
        (∀ (i : Fin 2) (j : Fin 3) (w : B.piece i.castSucc j), j ≠ 0 →
          ∃ a : L, χ (squareSymbol (universal B R) R i.castSucc (.piece j w)) = RatFunc.C a) →
        ∀ i e, χ (squareSymbol (universal B R) R i e) =
          RatFunc.C (algebraMap k L (tr (M.sec4PinRigidity.pin.ρ i e.eval) ^ 2))) := by
  refine ⟨⟨M.sec1Density.generators_irred, M.sec1Density.longitude_reg,
      M.sec1Density.longitude_inf⟩,
    fun hi hsurf => M.sec2External.surface_constant_of_regular_pin hi hsurf,
    ⟨fun i F _ ρ =>
        knotBarPresentation_external_commutator_trace (M.sec3Satellite.presentation i) ρ,
      fun χ s₀ hpin => M.sec4PinRigidity.realize_universal_at_pin χ s₀ hpin⟩,
    ⟨fun C => (externalAffineRigid_changeBasis_iff M.sec4PinRigidity.pin.ρ C).mp
        M.sec4PinRigidity.affine_rigid,
      fun χ s₀ hpoles hpin => (M.sec4PinRigidity.universal_affine_constancy χ s₀ hpoles hpin).1⟩,
    ?_⟩
  intro L _ _ _ _ S hSpin χ s hreg hpin hfixed i e
  have hpin' : ∀ i e, (χ (squareSymbol (universal B R) R i e)).eval (RingHom.id L) s =
      algebraMap k L (tr (S.pin.ρ i e.eval) ^ 2) := by
    simpa only [hSpin] using hpin
  simpa only [hSpin] using (S.universal_externalAlgebra_eq_pin_const χ s hreg hpin' hfixed).1 i e

end MatchedExternalCharacterRigidityMaster

end MasterRigidityAssemblySection

end ExoticS4.Characters.MatchedExternalCharacterRigidityAssembly
