import ExoticS4.Paper.Characters.DetectionPrimes
import ExoticS4.Paper.Characters.Generic
import ExoticS4.Paper.Characters.PrimePairFamily
import ExoticS4.Paper.SelectedTail
import ExoticS4.Spikes.LinkGram

/-!
# Periodic residue points for X Proposition 3.3

The original R09 point on bar 03 has `W ^ 21 = 1`. The first pair can use it for a
fixed-point calculation, but the class `7 mod 21` cannot choose new primes as in X 1360.
A different residue point on the same character curve gives the period `40`, and retains
regularity, a simple root and the degree-36 open. The second point can keep its period `42`.
-/

namespace ExoticS4.Spikes.U04Periodic

open Matrix Polynomial ListPoly Characters Characters.Generic

local notation "F" => ZMod 41
local notation "SL" => SpecialLinearGroup (Fin 2) F
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

private abbrev u : SL := LinkGram.u
private def v₁ : SL := ⟨!![16, 1; 29, 7], by decide⟩
private abbrev v₂ : SL := LinkGram.v 1
private abbrev w₁ : SL := DoubleTwist.w u v₁
private abbrev w₂ : SL := DoubleTwist.w u v₂

/-- The first R09 point has a usable period for the fixed knot, but that period is a
multiple of the knot prime itself (X 1350, 1360–1363). -/
theorem original_first_period : (DoubleTwist.w u (LinkGram.v 0)) ^ (21 : ℕ) = 1 := by
  decide +kernel

/-- The original first residue class in the periodic construction cannot supply any
prime except the already selected prime `7`. -/
theorem original_first_prime {p : ℕ} (hp : p.Prime) (h : p ≡ 7 [MOD 21]) : p = 7 := by
  have h7 : 7 ∣ p := Nat.modEq_zero_iff_dvd.mp ((h.of_dvd (by decide : 7 ∣ 21)).trans (by decide))
  exact ((Nat.dvd_prime hp).mp h7).resolve_left (by decide) |>.symm

private theorem periods : w₁ ^ (40 : ℕ) = 1 ∧ w₂ ^ (42 : ℕ) = 1 := by decide +kernel

private def longitude (u v : SL) (n : ℤ) : SL :=
  let twist := (u⁻¹ * v) ^ 2
  let power := DoubleTwist.w u v ^ n
  twist⁻¹ * power⁻¹ * twist * power

/-- The signed filling equation, simple reciprocal-trace root and longitude parameter
at an auxiliary point for exponent `-m` (X l.1055–1090, 1352–1354). -/
def branchTest (u v : SL) (m : ℕ) (expectedS expectedT expectedH expectedDer : F) : Prop :=
  let W := DoubleTwist.w u v
  let s := W.val.trace
  let t := (u * v⁻¹).val.trace
  let c := u.val.trace
  let y := t⁻¹
  let L := (1 - chebS s (m + 1) / chebS s m) / (s - 2)
  let n := -(m : ℤ)
  s = expectedS ∧ t = expectedT ∧ c = 23 ∧ v.val.trace = c ∧
    s ^ 2 ≠ 4 ∧ c ^ 2 ≠ 4 ∧ t ≠ 0 ∧ t ≠ 2 ∧ chebS s m ≠ 0 ∧
    (t - 2) * (t + 2 - c ^ 2) ≠ 0 ∧
    W ^ n * u * (W ^ n)⁻¹ = v ∧
    y ^ 2 - (1 + 2 * L) * y + L = 0 ∧
    2 * y - 1 - 2 * L = expectedDer ∧ expectedDer ≠ 0 ∧
    (longitude u v n).val.trace ^ 2 - 4 = expectedH * (c ^ 2 - 4) ∧ expectedH ≠ 0

/-- The two marked branches satisfy (3.4) with simple roots, with the indicated parameters
of the matching equations (X 1055–1090, 1353–1354). -/
theorem residue_branches :
    branchTest u v₁ 14 32 22 16 29 ∧ branchTest u v₂ 26 22 13 31 3 := by
  unfold branchTest
  decide +kernel

/-- The two residue powers and hence the signed filling relations and longitude matrices
persist in the two congruence classes (X 1364–1376). -/
theorem residue_periodic {p q : ℕ} (hp : p ≡ 7 [MOD 40]) (hq : q ≡ 13 [MOD 42]) :
    w₁ ^ (-(2 * (p : ℤ))) = w₁ ^ (-14 : ℤ) ∧
    w₂ ^ (-(2 * (q : ℤ))) = w₂ ^ (-26 : ℤ) := by
  exact ⟨SL2.zpow_eq_zpow_of_modEq periods.1 (by simpa using two_mul_modEq hp (-1)),
    SL2.zpow_eq_zpow_of_modEq periods.2 (by simpa using two_mul_modEq hq (-1))⟩

/-- The candidate characteristic passes the period, rational ground-field and
single-recipient size checks (X l.1355–1363, M l.570–574 and 807–812). -/
theorem mod41_arithmetic :
    Nat.Prime 41 ∧ Odd 41 ∧ Nat.Coprime 41 (40 * 42) ∧ 1 < 41 ∧ 32 < 41 := by decide

/-- Arbitrarily large prime pairs with the two verified periods and arbitrary required
powers of 41 in `p - 1` and `q - 1` (X 1330–1331, 1359–1363). -/
theorem exists_periodic_pair (i N : ℕ) :
    ∃ p q : ℕ, N < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧
      p ≡ 7 [MOD 40] ∧ q ≡ 13 [MOD 42] ∧ 41 ^ i ∣ p - 1 ∧ 41 ^ i ∣ q - 1 := by
  obtain ⟨p, hpN, hp, hp40, hp41⟩ := exists_prime_congruent (a := 40) (pstar := 7) (ℓ := 41)
    (by decide) (by decide) (by decide) (by decide) i N
  obtain ⟨q, hqp, hq, hq42, hq41⟩ := exists_prime_congruent (a := 42) (pstar := 13) (ℓ := 41)
    (by decide) (by decide) (by decide) (by decide) i p
  exact ⟨p, q, hpN, hqp, hp, hq, hp40, hq42, hp41, hq41⟩

/-- One interleaved sequence on the certified residue branches (X l.1330–1333).
The arithmetic sequence exists unconditionally. M l.1637–1651 also requires
the disk, sweep, seed and packet hypotheses at 41. -/
noncomputable def periodicFamily : PrimePairFamily 41 40 42 7 13 :=
  PrimePairFamily.ofUnboundedPairs exists_periodic_pair

/-- An arithmetic family on the same residue branches starting with the labeled fixed
pair, in the order bar 03, bar 12 (X l.1330–1331, 1359–1363). -/
noncomputable def detectionFamily : PrimePairFamily 41 40 42 7 13 :=
  PrimePairFamily.ofFirstPair (p := DetectionPrimes.bar03) (q := DetectionPrimes.bar12)
    (by decide) DetectionPrimes.admissible.2.2.2.2 DetectionPrimes.admissible.1
    DetectionPrimes.admissible.2.1 DetectionPrimes.periodic.1 DetectionPrimes.periodic.2
    (by decide) (by decide) exists_periodic_pair

/-- The fixed pair occurs at the first index of `detectionFamily` with its bar labels intact. -/
theorem detectionFamily_first :
    detectionFamily.left 0 = DetectionPrimes.bar03 ∧
      detectionFamily.right 0 = DetectionPrimes.bar12 :=
  ⟨rfl, rfl⟩

/-- The fixed pair can only appear at paper index 1 or 2 in any mod-41 family
(X l.1330–1331). -/
theorem detection_index_lt_two (P : PrimePairFamily 41 40 42 7 13) {i : ℕ}
    (h : P.left i = DetectionPrimes.bar03) : i < 2 := by
  by_contra! hi
  have hdiv := (pow_dvd_pow 41 (show 3 ≤ i + 1 by omega)).trans (P.power_left i)
  exact (by decide : ¬ 41 ^ 3 ∣ DetectionPrimes.bar03 - 1) (h ▸ hdiv)

/-- An initial deletion from `detectionFamily` retains the fixed pair exactly when
nothing is deleted (X l.1415–1417). -/
theorem detectionFamily_tail_iff (N : ℕ) :
    (∃ i, (detectionFamily.tail N).left i = DetectionPrimes.bar03 ∧
      (detectionFamily.tail N).right i = DetectionPrimes.bar12) ↔ N = 0 := by
  constructor
  · rintro ⟨i, h, _⟩
    by_contra! hN
    have hlt := detectionFamily.max_lt_later_min (i := 0) (j := N + i) (by omega)
    exact (ne_of_lt <| ((le_max_left ..).trans_lt hlt).trans_le (min_le_left ..))
      (detectionFamily_first.1.trans h.symm)
  · rintro rfl
    exact ⟨0, detectionFamily_first⟩

/-- Exact third-power failure and second-power success for all four signed twists
of the ordered fixed pair (M l.1675–1678). -/
theorem detection_twist_divisibility :
    let m := ((DetectionPrimes.bar03 - 1) / 2 : ℕ)
    let n := ((DetectionPrimes.bar12 - 1) / 2 : ℕ)
    let exponents := [(m : ℤ), -4 * (m : ℤ), (n : ℤ), -4 * (n : ℤ)]
    ∀ z ∈ exponents, (41 : ℤ) ^ 2 ∣ z ∧ ¬ (41 : ℤ) ^ 3 ∣ z := by decide +kernel

/-- After the computed initial deletion all four signed twist exponents are
multiples of a 41-power at least `d` (M l.1671–1678). -/
theorem cutoff41_dvd_twists (P : PrimePairFamily 41 40 42 7 13) {d i : ℕ}
    (h : SelectedTail.cutoff41 d ≤ i) :
    let e := ((41 ^ Nat.clog 41 d : ℕ) : ℤ)
    let m := (((P.left i - 1) / 2 : ℕ) : ℤ)
    let n := (((P.right i - 1) / 2 : ℕ) : ℤ)
    d ≤ 41 ^ Nat.clog 41 d ∧ e ∣ m ∧ e ∣ -4 * m ∧ e ∣ n ∧ e ∣ -4 * n :=
  have ⟨hm, hn⟩ := P.pow_dvd_twists (by decide : Odd 41) h
  have hm' := Int.natCast_dvd_natCast.mpr hm
  have hn' := Int.natCast_dvd_natCast.mpr hn
  ⟨Nat.le_pow_clog (by decide) d, hm', dvd_mul_of_dvd_right hm' _, hn',
    dvd_mul_of_dvd_right hn' _⟩

/-- The two signed filling powers on every member of the sequence agree with the
reference powers at the same residue points (X l.1364–1376). -/
theorem periodicFamily_powers (i : ℕ) :
    w₁ ^ (-(2 * (periodicFamily.left i : ℤ))) = w₁ ^ (-14 : ℤ) ∧
    w₂ ^ (-(2 * (periodicFamily.right i : ℤ))) = w₂ ^ (-26 : ℤ) :=
  residue_periodic (periodicFamily.period_left i) (periodicFamily.period_right i)

/-- The signed powers of the actual ordered detection parameters agree with the two
tested branches (X l.1364–1376). -/
theorem detection_powers :
    w₁ ^ (-(2 * (DetectionPrimes.bar03 : ℤ))) = w₁ ^ (-14 : ℤ) ∧
    w₂ ^ (-(2 * (DetectionPrimes.bar12 : ℤ))) = w₂ ^ (-26 : ℤ) :=
  residue_periodic DetectionPrimes.periodic.1 DetectionPrimes.periodic.2

private def params : Params F := Params.ofField 2 2 16 31

/-- The first conic's trace numerators at the periodic specialization (X 1177–1185). -/
theorem conic_coordinates :
    xT params = ofList F [3, 25, 27] ∧ yT params = ofList F [22, 21, 13] := by
  constructor <;>
    (simp only [xT, yT, sub_eq_add_neg, neg_mul_eq_neg_mul, ← map_neg,
    show params.x₀ = 25 by decide +kernel, show params.y₀ = 21 by decide +kernel,
    show -params.e = 27 by decide +kernel, show -(params.q * params.e) = 13 by decide +kernel,
    show params.q ^ 2 * params.e * params.b = 3 by decide +kernel,
    show params.q * params.e * params.b = 22 by decide +kernel,
      ofList_cons, ofList_nil, Int.cast_ofNat, mul_zero, add_zero]; ring)

/-- Simple disjoint zeros of the two cuff discriminants for the selected bar 03
(X l.1595–1603), using its own periodic conic coordinates. -/
theorem detection_cuff_discriminants :
    let a := xT params ^ 2 - 4 * (X : F[X]) ^ 2
    let b := yT params ^ 2 - 4 * (X : F[X]) ^ 2
    a.eval 29 = 0 ∧ a.derivative.eval 29 = 40 ∧ b.eval 29 = 2 ∧
      b.eval 38 = 0 ∧ b.derivative.eval 38 = 11 ∧ a.eval 38 = 13 := by
  norm_num [conic_coordinates.1, conic_coordinates.2, ofList, derivative_sub, derivative_mul,
    derivative_pow, eval_sub, eval_add, eval_mul, eval_pow]
  decide +kernel

private def aCoeffs : List ℤ := [9, 27, 4, 38, 32]
private def bCoeffs : List ℤ := [6, 2, 11]
private def p₂Coeffs : List ℤ := [34, 9, 8, 17, 8, 13, 6]

private theorem ap_eq : Ap params = ofList F aCoeffs := by
  calc
    _ = ofList F (addL (mulL [3, 25, 27] [3, 25, 27]) [0, 0, -4]) := by
      simp only [Ap, conic_coordinates.1, ofList_addL, ofList_mulL, pow_two]
      norm_num [ofList, map_neg, map_ofNat]
      ring
    _ = _ := ofList_eq_of_eqModL F (ZMod.natCast_self 41) (by decide +kernel)

private theorem bp_eq : Bp params = ofList F bCoeffs := by
  calc
    _ = ofList F (smulL 4 [22, 21, 13]) := by
      have h41 : (41 : F[X]) = 0 := CharP.cast_eq_zero _ 41
      simp only [Bp, conic_coordinates.2, ofList_smulL,
        show params.Hi = 4 by decide +kernel,
        show (params.Q + params.Qi) ^ 2 - 4 = 33 by decide +kernel,
        Int.cast_ofNat, map_ofNat]
      linear_combination -X * h41
    _ = _ := ofList_eq_of_eqModL F (ZMod.natCast_self 41) (by decide +kernel)

private theorem p₂_eq : P₂ params = ofList F p₂Coeffs := by
  calc
    _ = ofList F (addL (addL (smulL 31 (mulL aCoeffs bCoeffs))
        (mulL [0, -4] aCoeffs)) [0, 0, 0, -8]) := by
      simp only [P₂, ap_eq, bp_eq, ofList_addL, ofList_smulL, ofList_mulL,
        show -2 * params.Q ^ 2 * params.E ^ 2 = 31 by decide +kernel, Int.cast_ofNat]
      norm_num [ofList, map_neg, map_ofNat]
      ring
    _ = _ := ofList_eq_of_eqModL F (ZMod.natCast_self 41) (by decide +kernel)

private def iCoeffs : List ℤ := [32, 34, 24, 25, 40, 2, 1, 33, 29, 21, 27, 25, 21]
private def jCoeffs : List ℤ :=
  [6, 7, 4, 25, 17, 21, 38, 12, 4, 12, 40, 34, 28, 10, 26, 35, 29, 39, 12]

private theorem i_eq : iPoly params = ofList F iCoeffs := by
  calc
    _ = ofList F (addL (addL (smulL 13 (mulL (mulL aCoeffs aCoeffs) (mulL bCoeffs bCoeffs)))
        (mulL [0, 0, 0, 0, 0, 35] bCoeffs)) (mulL p₂Coeffs p₂Coeffs)) := by
      simp only [iPoly, ap_eq, bp_eq, p₂_eq, ofList_addL, ofList_smulL, ofList_mulL,
        show 12 * params.Q ^ 4 * params.E ^ 4 = 13 by decide +kernel,
        show 48 * params.Q ^ 2 * params.E ^ 2 = 35 by decide +kernel, Int.cast_ofNat]
      norm_num [ofList, map_ofNat]
      ring
    _ = _ := ofList_eq_of_eqModL F (ZMod.natCast_self 41) (by decide +kernel)

private theorem j_eq : jPoly params = ofList F jCoeffs := by
  calc
    _ = ofList F (addL (addL
        (smulL 37 (mulL (mulL (mulL aCoeffs aCoeffs) (mulL bCoeffs bCoeffs)) p₂Coeffs))
        (mulL [0, 0, 0, 0, 0, 1]
          (addL (smulL (-23) (mulL p₂Coeffs bCoeffs))
            (smulL (-62) (mulL aCoeffs (mulL bCoeffs bCoeffs))))))
        (smulL (-2) (mulL p₂Coeffs (mulL p₂Coeffs p₂Coeffs)))) := by
      simp only [jPoly, ap_eq, bp_eq, p₂_eq, ofList_addL, ofList_smulL, ofList_mulL,
        show 72 * params.Q ^ 4 * params.E ^ 4 = 37 by decide +kernel,
        show 144 * params.Q ^ 2 * params.E ^ 2 = 23 by decide +kernel,
        show 432 * params.Q ^ 2 * params.E ^ 4 = 35 by decide +kernel,
        show 432 * params.Q ^ 6 * params.E ^ 4 = 27 by decide +kernel,
        neg_mul, map_neg, Int.cast_ofNat, Int.cast_neg]
      norm_num [ofList, map_ofNat]
      ring
    _ = _ := ofList_eq_of_eqModL F (ZMod.natCast_self 41) (by decide +kernel)

private theorem coprime_invariants : IsCoprime (iPoly params) (jPoly params) := by
  refine ⟨ofList F [6, 5, 28, 18, 15, 11, 22, 19, 11, 37, 33, 8, 15, 29, 26, 33, 27, 20],
    ofList F [16, 30, 26, 7, 37, 39, 5, 31, 32, 14, 18, 6], ?_⟩
  have hone : (1 : F[X]) = ofList F [1] := by simp
  rw [i_eq, j_eq, ← ofList_mulL, ← ofList_mulL, ← ofList_addL, hone]
  exact ofList_eq_of_eqModL F (ZMod.natCast_self 41) (by decide +kernel)

/-- The periodic characteristic-41 peripheral specialization has the nonzero
quartic open test of X 1229–1252. -/
theorem specialization_in_open : disc params ≠ 0 := by
  have hi : (iPoly params).coeff 12 ≠ 0 := by rw [i_eq, coeff_ofList]; decide +kernel
  have hj : (jPoly params).coeff 18 ≠ 0 := by rw [j_eq, coeff_ofList]; decide +kernel
  have hdi := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_iPoly_le params) hi
  have hdj := natDegree_eq_of_le_of_coeff_ne_zero (natDegree_jPoly_le params) hj
  unfold disc
  refine mul_ne_zero (mul_ne_zero hi hj) ?_
  rw [← hdi, ← hdj]
  exact fun h => (resultant_eq_zero_iff.mp h).2 coprime_invariants

/-- The Jacobian invariant at the periodic specialization has degree 36 in the first conic parameter
(X 1217–1252). This degree is the input to the two-form argument. -/
theorem specialization_j_degree :
    let j := Characters.External.jInvariant (2 : F) 2 16 31
    max j.num.natDegree j.denom.natDegree = 36 := by
  obtain ⟨_, hn, hd⟩ := j_degree_of_disc_ne_zero (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) specialization_in_open
  simpa only [hn] using max_eq_left hd

private theorem bar03_gram :
    (.of fun i j : Fin 9 =>
      (LinkGram.word u.val v₁.val i * LinkGram.word u.val v₁.val j).trace ^ 2 - 1) =
    !![35, 35, 39, 35, 36, 17, 39, 17, 7;
       35, 36, 17, 39, 17, 7, 15, 7, 7;
       39, 17, 7, 15, 7, 7, 32, 4, 17;
       35, 39, 15, 36, 17, 7, 17, 7, 7;
       36, 17, 7, 17, 7, 7, 7, 7, 15;
       17, 7, 7, 7, 7, 15, 4, 17, 8;
       39, 15, 32, 17, 7, 4, 7, 7, 17;
       17, 7, 4, 7, 7, 17, 7, 15, 8;
       7, 7, 17, 7, 15, 8, 17, 8, 8] := by decide +kernel

/-- The nine marked strand words on the periodic bar03 branch have nonzero
adjoint trace determinant (X l.2086–2095, 3500–3501). -/
theorem bar03_minor : LinkGram.minor u.val v₁.val = 37 := by
  rw [LinkGram.minor, bar03_gram]
  eval_det
  decide

private theorem bar12_gram :
    (.of fun i j : Fin 9 =>
      (LinkGram.word u.val v₂.val i * LinkGram.word u.val v₂.val j).trace ^ 2 - 1) =
    !![35, 15, 15, 15, 40, 15, 15, 15, 31;
       15, 40, 15, 15, 15, 31, 35, 17, 17;
       15, 15, 31, 35, 17, 17, 38, 30, 3;
       15, 15, 35, 40, 15, 17, 15, 31, 17;
       40, 15, 17, 15, 31, 17, 17, 17, 35;
       15, 31, 17, 17, 17, 35, 30, 3, 9;
       15, 35, 38, 15, 17, 30, 31, 17, 3;
       15, 17, 30, 31, 17, 3, 17, 35, 9;
       31, 17, 3, 17, 35, 9, 3, 9, 0] := by decide +kernel

/-- The nine marked strand words on the periodic bar12 branch have nonzero
adjoint trace determinant (X l.2086–2095, 3500–3501). -/
theorem bar12_minor : LinkGram.minor u.val v₂.val = 23 := by
  rw [LinkGram.minor, bar12_gram]
  eval_det
  decide

private def chebStep (s : F) (v : F × F) : F × F := (v.2, s * v.2 - v.1)

private theorem iterate_chebStep (s : F) (n : ℕ) :
    (chebStep s)^[n] (0, 1) = (chebS s n, chebS s (n + 1)) :=
  Nat.rec (motive := fun i ↦ (chebStep s)^[i] (0, 1) = (chebS s i, chebS s (i + 1)))
    rfl (fun _ ih ↦ (Function.iterate_succ_apply' ..).trans (congrArg (chebStep s) ih)) n

private theorem branchTest_of_modEq {u v : SL} {a m n : ℕ} {s t h δ : F}
    (hper : Function.IsPeriodicPt (chebStep (DoubleTwist.w u v).val.trace) a (0, 1))
    (hmn : m ≡ n [MOD a]) (hpow : DoubleTwist.w u v ^ (-(m : ℤ)) = DoubleTwist.w u v ^ (-(n : ℤ)))
    (hb : branchTest u v n s t h δ) : branchTest u v m s t h δ :=
  let step := chebStep (DoubleTwist.w u v).val.trace
  have hmod := congrArg (fun i ↦ step^[i] (0, 1)) hmn
  have hc := (iterate_chebStep _ m).symm.trans <|
    (hper.iterate_mod_apply m).symm.trans (hmod.trans ((hper.iterate_mod_apply n).trans
      (iterate_chebStep _ n)))
  by simpa only [branchTest, longitude, (Prod.mk.inj hc).1, (Prod.mk.inj hc).2, hpow] using hb

/-- Both complete branch tests of X l.1352–1354, 1364–1388 persist after any deletion.
This includes the reciprocal-trace derivatives and longitude parameters on the labeled bars. -/
theorem retained_residue_branches (P : PrimePairFamily 41 40 42 7 13) (N i : ℕ) :
    branchTest u v₁ (2 * ((P.tail N).left i)) 32 22 16 29 ∧
    branchTest u v₂ (2 * ((P.tail N).right i)) 22 13 31 3 :=
  let Q := P.tail N
  have hp := Q.period_left i
  have hq := Q.period_right i
  have hw := residue_periodic hp hq
  ⟨branchTest_of_modEq (a := 40) (by decide +kernel) (hp.mul_left 2)
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.reduceMul, Q] using hw.1)
      residue_branches.1,
   branchTest_of_modEq (a := 42) (by decide +kernel) (hq.mul_left 2)
      (by simpa only [Nat.cast_mul, Nat.cast_ofNat, Int.reduceMul, Q] using hw.2)
      residue_branches.2⟩

end ExoticS4.Spikes.U04Periodic
