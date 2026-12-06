module

public import ExoticS4.Paper.Characters.DoubleTwistGeneric
public import ExoticS4.Paper.Characters.Longitude

/-!
# Peripheral traces of generic double-twist representations

For every transcendental word trace, an algebraically closed ambient field contains a
representation satisfying the double-twist relator. For any such representation both
the meridian and every nonzero power of the longitude have transcendental trace.
-/

@[expose] public section

open Polynomial Matrix

namespace ExoticS4.Characters.DoubleTwist

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

variable {k K : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K]

/-- The trace of an integer power evaluates the normalized Chebyshev polynomial
at the trace of the matrix. -/
theorem tr_zpow_eq_chebyshevC {R : Type*} [CommRing R] (g : SL₂ R) (m : ℤ) :
    SL2.tr (g ^ m) = (Chebyshev.C R m).eval (SL2.tr g) := by
  have hr := congrArg (Polynomial.eval (SL2.tr g)) (Chebyshev.S_eq R m)
  rw [Chebyshev.C_eq_S_sub_X_mul_S]
  change ((g ^ m).val).trace = _
  rw [SL2.coe_zpow, trace_sub, trace_smul, trace_smul, trace_one]
  simp only [Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, eval_sub, eval_mul, eval_X,
    eval_ofNat] at hr ⊢
  linear_combination -2 * hr

omit [IsAlgClosed k] [CharZero k] in
/-- A nonzero power keeps the trace transcendental, including when the exponent
is divisible by the residue characteristic (X 1088–1090, 1507–1511). -/
theorem transcendental_tr_zpow {R : Type*} [CommRing R] [Algebra k R] [NeZero (2 : k)]
    {g : SL₂ R} (hg : Transcendental k (SL2.tr g))
    {m : ℤ} (hm : m ≠ 0) : Transcendental k (SL2.tr (g ^ m)) := by
  rw [tr_zpow_eq_chebyshevC, ← Chebyshev.aeval_C (R := k)]
  have hd : (Chebyshev.C k m).natDegree ≠ 0 := by
    rw [natDegree_chebyshevC]
    exact Int.natAbs_ne_zero.mpr hm
  exact hg.aeval _ hd (mem_nonZeroDivisors_of_ne_zero
    (leadingCoeff_ne_zero.mpr (fun h ↦ hd (by rw [h, natDegree_zero]))))

omit [IsAlgClosed k] [CharZero k] in
private theorem ne_natCast_of_transcendental {x : K} (hx : Transcendental k x) (n : ℕ) :
    x ≠ n := by
  rintro rfl
  exact hx (by simpa only [map_natCast] using (isAlgebraic_algebraMap (A := K) (n : k)))

/-- **I.18 for a generic representation.** A transcendental word trace forces the
squared meridian trace and the trace of every nonzero longitude power to be transcendental. -/
theorem generic_peripheral_traces {n : ℤ} (hn : 5 ≤ n.natAbs) {u v : SL₂ K}
    (huv : SL2.tr u = SL2.tr v)
    (hrel : w u v ^ n * u * (w u v ^ n)⁻¹ = v)
    (hs : Transcendental k (SL2.tr (w u v))) :
    Transcendental k (SL2.tr u ^ 2) ∧ ∀ m : ℤ, m ≠ 0 →
      Transcendental k (SL2.tr ((w v u ^ n * w u v ^ n) ^ m)) := by
  have h32 := tr_w (rfl : SL2.tr u = SL2.tr u) huv.symm
  have hs2 : SL2.tr (w u v) ≠ 2 := ne_natCast_of_transcendental hs 2
  have hd : (SL2.tr (u * v⁻¹) - 2) * (SL2.tr (u * v⁻¹) + 2 - SL2.tr u ^ 2) ≠ 0 := by
    intro h
    rw [h, mul_zero, add_zero] at h32
    exact hs2 h32
  have hne : u ≠ v := by
    rintro rfl
    apply hd
    simp
  have h33 := (relator_iff rfl huv.symm hne n).mp hrel
  refine ⟨transcendental_meridianTraceSq hn hs h32 h33 hd, ?_⟩
  have hl : Transcendental k (SL2.tr (w v u ^ n * w u v ^ n)) := by
    rw [longitude_trace u v huv n]
    exact transcendental_longitudeTrace hn hs h32 h33 hd
  exact fun _ hm ↦ transcendental_tr_zpow hl hm

/-- The parameter `h = ((tr λᵐ)² − 4)/((tr u)² − 4)` of (3.5) is defined with
nonzero numerator and denominator at a generic representation. -/
theorem generic_longitude_parameter_ne_zero {n m : ℤ} (hn : 5 ≤ n.natAbs) (hm : m ≠ 0)
    {u v : SL₂ K} (huv : SL2.tr u = SL2.tr v) (hrel : w u v ^ n * u * (w u v ^ n)⁻¹ = v)
    (hs : Transcendental k (SL2.tr (w u v))) :
    SL2.tr u ^ 2 ≠ 4 ∧
      (SL2.tr ((w v u ^ n * w u v ^ n) ^ m) ^ 2 - 4) / (SL2.tr u ^ 2 - 4) ≠ 0 := by
  obtain ⟨hc, hl⟩ := generic_peripheral_traces hn huv hrel hs
  have hc4 := ne_natCast_of_transcendental hc 4
  refine ⟨hc4, div_ne_zero (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr hc4)⟩
  have hsq : Transcendental k (SL2.tr ((w v u ^ n * w u v ^ n) ^ m) ^ 2) := by
    have h := (hl m hm).aeval (X ^ 2 : k[X]) (by simp) (by simp)
    simpa only [map_pow, aeval_X] using h
  exact ne_natCast_of_transcendental hsq 4

/-- A generic family exists with any prescribed transcendental word trace in an
algebraically closed ambient field. Taking `s = τ` in the algebraic closure of `k(τ)`
gives one irreducible family realizing every nonzero power of the longitude. -/
theorem exists_generic_peripheral_representation [IsAlgClosed K] {n : ℤ} (hn : 5 ≤ n.natAbs)
    {s : K} (hs : Transcendental k s) :
    ∃ u v : SL₂ K, SL2.tr u = SL2.tr v ∧ SL2.tr (w u v) = s ∧
      w u v ^ n * u * (w u v ^ n)⁻¹ = v ∧ SL2.tr (u * v * u⁻¹ * v⁻¹) ≠ 2 ∧
      Transcendental k (SL2.tr u ^ 2) ∧ ∀ m : ℤ, m ≠ 0 →
        (SL2.tr ((w v u ^ n * w u v ^ n) ^ m) ^ 2 - 4) / (SL2.tr u ^ 2 - 4) ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨t, c2, h32, h33, hd⟩ := exists_generic_coordinates (n := n) (by rintro rfl; simp at hn) hs
  have hc := transcendental_meridianTraceSq hn hs h32 h33 hd
  obtain ⟨q, hq, hq1, hqt⟩ := exists_trace_parameter (ne_natCast_of_transcendental hc 4)
  obtain ⟨u, v, _, hu, hv, ht, hw, hrel⟩ := exists_representation (n := n) (s := s) (t := t)
    hq hq1 (by rwa [hqt]) (by rwa [hqt])
  have huv := hu.trans hv.symm
  have hc2 : SL2.tr u ^ 2 = c2 := by rw [hu, hqt]
  refine ⟨u, v, huv, hw, hrel, ?_, hc2 ▸ hc, fun m hm ↦
    (generic_longitude_parameter_ne_zero hn hm huv hrel (hw ▸ hs)).2⟩
  intro he
  have h := trace_commutator_eq hu hv
  rw [he, sub_self, ht, hqt] at h
  exact hd h.symm

end ExoticS4.Characters.DoubleTwist
