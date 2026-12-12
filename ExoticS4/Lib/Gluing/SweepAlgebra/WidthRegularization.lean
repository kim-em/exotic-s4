module

public import ExoticS4.Lib.Gluing.SweepAlgebra.Localization
public import ExoticS4.Lib.Gluing.SweepAlgebra.PassageCone
public import ExoticS4.Lib.Gluing.SweepAlgebra.Pole
public import ExoticS4.Lib.Gluing.SweepAlgebra.PolynomialComparison
public import ExoticS4.Lib.Gluing.SweepAlgebra.Width

/-!
# Width regularization, smoothing-cone factorization, and tensor-invertible leading units

Algebraic formalization of Paper F Section 4.4 (F l.2805–2933):

1. **Multi-passage pole regularization and pole-order bounds (F l.2812–2827):**
   Products of `k` single-pole passages (or balanced sequences of `m` passages with `m / 2`
   writhe-decreasing sites) are regularized after multiplying by the `k` passage factors, with
   explicit leading coefficient equal to the product of the individual leading coefficients.
   Paired sweeps satisfy the exact pole bound `2 * k` (`m` for balanced width `m`) with paired
   leading coefficient equal to the product of the two oriented leading coefficients.
2. **Smoothing-cone factorization through lower-width ideals (F l.2849–2923):**
   Multi-cut lower-width ideals retain spectator bounds simultaneously. By induction on the
   number of passages `k`, differences between regularized composites and selected smoothings
   lie in the lower-width ideal `I (m - 2)` compatibly with stacking and with multi-passage
   triangulated transition chains built from `PassageCone.upper`.
3. **Tensor-invertible objects and adjunction units modulo lower width (F l.2828–2848,
   2924–2933):**
   A `TensorInvertible` object in an `R`-linear monoidal category carries a dual and
   evaluation/coevaluation adjunction maps that are isomorphisms modulo a monoidal lower-width
   ideal `J` and satisfy the adjunction zigzag identities modulo `J`. Its stacking trace on any
   endomorphism invertible modulo `J` (including cyclic chains of passage transitions) is a unit
   modulo the lower-width scalar ideal `I`, and `TensorInvertible` objects are closed under
   tensor product with multiplicative stacking trace.
4. **Paired leading unit and bijective action (F l.2805–2811, 2920–2933):**
   Combining the above with `PoleSeries.leading_mul_unit_mod`, `bijective_smul_of_unit_mod`,
   `LengthFiltration.locallyNilpotent`, and `isUnit_unit_sub` yields invertibility of both
   oriented leading coefficients and the paired leading coefficient modulo `I (m - 2)`,
   bijective action on every module annihilated by `I (m - 2)` (or on which `I (m - 2)` acts
   locally nilpotently), and invertibility under commuting locally nilpotent perturbations.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepAlgebra

open CategoryTheory MonoidalCategory Polynomial

/-! ## Section 1: Multi-passage regularization and pole-order bounds (F l.2812–2827) -/

namespace PoleSeries

variable {R : Type*} [CommRing R]

/-- The constant unit series of pole bound zero. -/
def one : PoleSeries R 0 := ⟨1⟩

/-- The leading coefficient of the unit series is `1`. -/
theorem leading_one : (PoleSeries.one (R := R)).leading = 1 :=
  map_one PowerSeries.constantCoeff

/-- The unit series represents `1` as a Laurent series. -/
theorem toLaurent_one : (PoleSeries.one (R := R)).toLaurent = 1 := by
  simp [one, toLaurent]

/-- Reindex the pole bound of a `PoleSeries` along an equality of natural numbers. -/
def castOrder {m n : ℕ} (_ : m = n) (F : PoleSeries R m) : PoleSeries R n :=
  ⟨F.numerator⟩

/-- Reindexing the pole bound does not change the leading coefficient. -/
theorem leading_castOrder {m n : ℕ} (h : m = n) (F : PoleSeries R m) :
    (F.castOrder h).leading = F.leading := rfl

/-- Reindexing the pole bound preserves all Laurent coefficients. -/
theorem coeff_castOrder {m n : ℕ} (h : m = n) (F : PoleSeries R m) (j : ℤ) :
    (F.castOrder h).coeff j = F.coeff j := by
  subst h; rfl

/-- Reindexing the pole bound preserves the underlying Laurent series. -/
theorem toLaurent_castOrder {m n : ℕ} (h : m = n) (F : PoleSeries R m) :
    (F.castOrder h).toLaurent = F.toLaurent := by
  subst h; rfl

/-- Composite of a list of single-pole passages, each regularized by one pole factor
(F l.2812–2824). Its pole bound is the number of passages. -/
def prodUnit : (passages : List (PoleSeries R 1)) → PoleSeries R passages.length
  | [] => PoleSeries.one
  | F :: Fs => (F.mul (prodUnit Fs)).castOrder (Nat.add_comm 1 Fs.length)

/-- The leading coefficient of a composite of single-pole passages is the product of the
individual passage leading coefficients (F l.2814–2824). -/
theorem leading_prodUnit (passages : List (PoleSeries R 1)) :
    (PoleSeries.prodUnit passages).leading = (passages.map PoleSeries.leading).prod := by
  induction passages with
  | nil => exact leading_one
  | cons F Fs ih =>
    simp [prodUnit, leading_castOrder, leading_mul, ih]

/-- The composite of single-pole passages represents the Laurent product of the passages. -/
theorem toLaurent_prodUnit (passages : List (PoleSeries R 1)) :
    (PoleSeries.prodUnit passages).toLaurent = (passages.map PoleSeries.toLaurent).prod := by
  induction passages with
  | nil => exact toLaurent_one
  | cons F Fs ih =>
    simp [prodUnit, toLaurent_castOrder, toLaurent_mul, ih]

/-- Coefficients strictly below the negative passage count vanish (F l.2812–2822). -/
theorem coeff_prodUnit_below (passages : List (PoleSeries R 1)) (j : ℤ)
    (hj : j < -(passages.length : ℤ)) :
    (PoleSeries.prodUnit passages).coeff j = 0 :=
  (PoleSeries.prodUnit passages).coeff_below j hj

/-- Total pole bound of a list of passages with individual pole bounds (e.g. `1` for
writhe-decreasing passages and `0` for writhe-increasing passages, F l.2814–2822). -/
def totalOrder (passages : List (Σ d : ℕ, PoleSeries R d)) : ℕ :=
  (passages.map Sigma.fst).sum

/-- Composite of a list of passages with arbitrary individual pole bounds (F l.2814–2824). -/
def prodMixed : (passages : List (Σ d : ℕ, PoleSeries R d)) →
    PoleSeries R (PoleSeries.totalOrder passages)
  | [] => PoleSeries.one
  | ⟨_, F⟩ :: rest => F.mul (prodMixed rest)

/-- The leading coefficient of a mixed-order passage composite is the product of the
individual leading coefficients (F l.2814–2824). -/
theorem leading_prodMixed (passages : List (Σ d : ℕ, PoleSeries R d)) :
    (PoleSeries.prodMixed passages).leading =
      (passages.map (fun s => s.snd.leading)).prod := by
  induction passages with
  | nil =>
    change PoleSeries.one.leading = 1
    exact leading_one
  | cons s rest ih =>
    rcases s with ⟨d, F⟩
    change (F.mul (prodMixed rest)).leading =
      F.leading * (rest.map (fun s => s.snd.leading)).prod
    rw [leading_mul, ih]

/-- The mixed-order passage composite represents the product of the Laurent series. -/
theorem toLaurent_prodMixed (passages : List (Σ d : ℕ, PoleSeries R d)) :
    (PoleSeries.prodMixed passages).toLaurent =
      (passages.map (fun s => s.snd.toLaurent)).prod := by
  induction passages with
  | nil =>
    change PoleSeries.one.toLaurent = 1
    exact toLaurent_one
  | cons s rest ih =>
    rcases s with ⟨d, F⟩
    change (F.mul (prodMixed rest)).toLaurent =
      F.toLaurent * (rest.map (fun s => s.snd.toLaurent)).prod
    rw [toLaurent_mul, ih]

/-- Composite of a `Fin k`-indexed family of single-pole passages (F l.2812–2824). -/
def finProd {k : ℕ} (passages : Fin k → PoleSeries R 1) : PoleSeries R k :=
  (PoleSeries.prodUnit (List.ofFn passages)).castOrder List.length_ofFn

/-- The leading coefficient of `finProd` is the product of the `k` passage leading coefficients
(F l.2814–2824). -/
theorem leading_finProd {k : ℕ} (passages : Fin k → PoleSeries R 1) :
    (PoleSeries.finProd passages).leading = ∏ j : Fin k, (passages j).leading := by
  rw [finProd, leading_castOrder, leading_prodUnit, List.map_ofFn, List.prod_ofFn]
  rfl

/-- `finProd` represents the Laurent product of the `k` passages. -/
theorem toLaurent_finProd {k : ℕ} (passages : Fin k → PoleSeries R 1) :
    (PoleSeries.finProd passages).toLaurent = ∏ j : Fin k, (passages j).toLaurent := by
  rw [finProd, toLaurent_castOrder, toLaurent_prodUnit, List.map_ofFn, List.prod_ofFn]
  rfl

/-- All Laurent coefficients of a `k`-passage composite below `-k` vanish (F l.2812–2822). -/
theorem coeff_finProd_below {k : ℕ} (passages : Fin k → PoleSeries R 1) (j : ℤ)
    (hj : j < -(k : ℤ)) :
    (PoleSeries.finProd passages).coeff j = 0 :=
  (PoleSeries.finProd passages).coeff_below j hj

/-- Oriented sweep across a balanced cut of width `m`, formed from a finite sequence of
passages whose individual pole orders sum to `m / 2` (F l.2814–2824). -/
def balancedOriented {n m : ℕ} (passages : Fin n → Σ d : ℕ, PoleSeries R d)
    (hord : (∑ i : Fin n, (passages i).fst) = m / 2) : PoleSeries R (m / 2) :=
  (PoleSeries.prodMixed (List.ofFn passages)).castOrder <| by
    rw [totalOrder, List.map_ofFn, List.sum_ofFn]
    exact hord

/-- The leading coefficient of a balanced oriented sweep is the product of all passage
leading coefficients (F l.2814–2824). -/
theorem leading_balancedOriented {n m : ℕ} (passages : Fin n → Σ d : ℕ, PoleSeries R d)
    (hord : (∑ i : Fin n, (passages i).fst) = m / 2) :
    (PoleSeries.balancedOriented passages hord).leading =
      ∏ i : Fin n, (passages i).snd.leading := by
  rw [balancedOriented, leading_castOrder, leading_prodMixed, List.map_ofFn, List.prod_ofFn]
  rfl

/-- All Laurent coefficients of a balanced oriented sweep below `-(m / 2)` vanish
(F l.2814–2822). -/
theorem coeff_balancedOriented_below {n m : ℕ} (passages : Fin n → Σ d : ℕ, PoleSeries R d)
    (hord : (∑ i : Fin n, (passages i).fst) = m / 2) (j : ℤ) (hj : j < -((m / 2 : ℕ) : ℤ)) :
    (PoleSeries.balancedOriented passages hord).coeff j = 0 :=
  (PoleSeries.balancedOriented passages hord).coeff_below j hj

/-- Paired sweep formed from two oriented sweeps of pole bound `k`, giving pole bound `2 * k`
(F l.2817–2827). -/
def pairedSweep {k : ℕ} (pos neg : PoleSeries R k) : PoleSeries R (2 * k) :=
  (pos.mul neg).castOrder (two_mul k).symm

/-- The paired leading coefficient is the product of the two oriented leading coefficients
(F l.2817–2824). -/
theorem leading_pairedSweep {k : ℕ} (pos neg : PoleSeries R k) :
    (PoleSeries.pairedSweep pos neg).leading = pos.leading * neg.leading :=
  leading_mul pos neg

/-- The paired sweep represents the product of the two oriented Laurent series. -/
theorem toLaurent_pairedSweep {k : ℕ} (pos neg : PoleSeries R k) :
    (PoleSeries.pairedSweep pos neg).toLaurent = pos.toLaurent * neg.toLaurent :=
  (toLaurent_castOrder (two_mul k).symm (pos.mul neg)).trans (toLaurent_mul pos neg)

/-- Coefficients of the paired sweep below `-(2 * k)` vanish (F l.2817–2827). -/
theorem coeff_pairedSweep_below {k : ℕ} (pos neg : PoleSeries R k) (j : ℤ)
    (hj : j < -((2 * k : ℕ) : ℤ)) :
    (PoleSeries.pairedSweep pos neg).coeff j = 0 :=
  (PoleSeries.pairedSweep pos neg).coeff_below j hj

/-- Paired sweep at balanced width `m` (`2 * (m / 2) = m`), giving exact pole bound `m`
(F l.2817–2827). -/
def pairedBalancedSweep {m : ℕ} (hm : 2 * (m / 2) = m)
    (pos neg : PoleSeries R (m / 2)) : PoleSeries R m :=
  (PoleSeries.pairedSweep pos neg).castOrder hm

/-- The paired leading coefficient at balanced width `m` is the product of the two
oriented leading coefficients (F l.2817–2827). -/
theorem leading_pairedBalancedSweep {m : ℕ} (hm : 2 * (m / 2) = m)
    (pos neg : PoleSeries R (m / 2)) :
    (PoleSeries.pairedBalancedSweep hm pos neg).leading = pos.leading * neg.leading :=
  leading_pairedSweep pos neg

/-- Coefficients of the paired sweep at balanced width `m` below `-m` vanish (F l.2817–2827). -/
theorem coeff_pairedBalancedSweep_below {m : ℕ} (hm : 2 * (m / 2) = m)
    (pos neg : PoleSeries R (m / 2)) (j : ℤ) (hj : j < -(m : ℤ)) :
    (PoleSeries.pairedBalancedSweep hm pos neg).coeff j = 0 :=
  (PoleSeries.pairedBalancedSweep hm pos neg).coeff_below j hj

end PoleSeries

/-- A single passage operator in an `R[X]`-algebra regularized by multiplying by the linear
factor `X - C center` (F l.2812–2824). Works in both commutative rings and noncommutative
endomorphism algebras because `algebraMap R[X] A` is central. -/
structure LinearPassage (R : Type*) [CommRing R] (A : Type*) [Ring A] [Algebra R[X] A] where
  /-- The weight center at which the passage has a simple pole. -/
  center : R
  /-- The unregularized passage operator. -/
  op : A
  /-- The regularized passage operator after clearing `X - C center`. -/
  numerator : A
  /-- Clearing the linear pole factor yields the regular numerator. -/
  regularized : algebraMap R[X] A (X - C center) * op = numerator

/-- Multiplying a composite of `k` linear passages by the product of their `k` linear pole
factors yields the composite of their regular numerators (F l.2812–2824). -/
theorem linearPassage_listProd_regularized {R A : Type*} [CommRing R] [Ring A] [Algebra R[X] A]
    (passages : List (LinearPassage R A)) :
    algebraMap R[X] A (passages.map (fun p => X - C p.center)).prod *
      (passages.map (·.op)).prod = (passages.map (·.numerator)).prod := by
  induction passages with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    calc
      algebraMap R[X] A (X - C p.center) *
          algebraMap R[X] A (ps.map (fun q => X - C q.center)).prod *
          (p.op * (ps.map (·.op)).prod)
        = algebraMap R[X] A (X - C p.center) *
          (algebraMap R[X] A (ps.map (fun q => X - C q.center)).prod * p.op) *
          (ps.map (·.op)).prod := by simp only [mul_assoc]
      _ = algebraMap R[X] A (X - C p.center) *
          (p.op * algebraMap R[X] A (ps.map (fun q => X - C q.center)).prod) *
          (ps.map (·.op)).prod := by
          rw [Algebra.commutes (ps.map (fun q => X - C q.center)).prod p.op]
      _ = (algebraMap R[X] A (X - C p.center) * p.op) *
          (algebraMap R[X] A (ps.map (fun q => X - C q.center)).prod *
            (ps.map (·.op)).prod) := by simp only [mul_assoc]
      _ = p.numerator * (ps.map (·.numerator)).prod := by rw [p.regularized, ih]

/-- When all `k` passages share the same active center `z`, multiplying the composite by
`(X - C z) ^ k` yields the composite of the regular numerators (F l.2812–2824). -/
theorem linearPassage_listProd_sameCenter {R A : Type*} [CommRing R] [Ring A] [Algebra R[X] A]
    (z : R) (passages : List (LinearPassage R A))
    (hz : ∀ p ∈ passages, p.center = z) :
    algebraMap R[X] A ((X - C z) ^ passages.length) * (passages.map (·.op)).prod =
      (passages.map (·.numerator)).prod := by
  have hfac : (passages.map (fun p => X - C p.center)).prod = (X - C z) ^ passages.length := by
    induction passages with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      rw [hz p (List.mem_cons_self ..),
        ih (fun q hq => hz q (List.mem_cons_of_mem p hq))]
  rw [← hfac]
  exact linearPassage_listProd_regularized passages

/-- For a paired sweep consisting of `k` forward and `k` backward passages at the same center `z`,
multiplying by `(X - C z) ^ (2 * k)` regularizes the paired composite (F l.2817–2827). -/
theorem linearPassage_paired_sameCenter {R A : Type*} [CommRing R] [Ring A] [Algebra R[X] A]
    (z : R) {k : ℕ} (pos neg : Fin k → LinearPassage R A)
    (hpos : ∀ j, (pos j).center = z) (hneg : ∀ j, (neg j).center = z) :
    algebraMap R[X] A ((X - C z) ^ (2 * k)) *
      ((List.ofFn (fun j => (pos j).op)).prod * (List.ofFn (fun j => (neg j).op)).prod) =
      (List.ofFn (fun j => (pos j).numerator)).prod *
        (List.ofFn (fun j => (neg j).numerator)).prod := by
  have h1 := linearPassage_listProd_sameCenter z (List.ofFn pos) (by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact hpos j)
  have h2 := linearPassage_listProd_sameCenter z (List.ofFn neg) (by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    exact hneg j)
  simp only [List.length_ofFn, List.map_ofFn] at h1 h2
  have hpow : (X - C z) ^ (2 * k) = (X - C z) ^ k * (X - C z) ^ k := by
    rw [two_mul, pow_add]
  rw [hpow, map_mul]
  calc
    algebraMap R[X] A ((X - C z) ^ k) * algebraMap R[X] A ((X - C z) ^ k) *
        ((List.ofFn (fun j => (pos j).op)).prod * (List.ofFn (fun j => (neg j).op)).prod)
      = algebraMap R[X] A ((X - C z) ^ k) *
        (algebraMap R[X] A ((X - C z) ^ k) * (List.ofFn (fun j => (pos j).op)).prod) *
        (List.ofFn (fun j => (neg j).op)).prod := by simp only [mul_assoc]
    _ = algebraMap R[X] A ((X - C z) ^ k) *
        ((List.ofFn (fun j => (pos j).op)).prod * algebraMap R[X] A ((X - C z) ^ k)) *
        (List.ofFn (fun j => (neg j).op)).prod := by
        rw [Algebra.commutes ((X - C z) ^ k) (List.ofFn (fun j => (pos j).op)).prod]
    _ = (algebraMap R[X] A ((X - C z) ^ k) * (List.ofFn (fun j => (pos j).op)).prod) *
        (algebraMap R[X] A ((X - C z) ^ k) * (List.ofFn (fun j => (neg j).op)).prod) := by
        simp only [mul_assoc]
    _ = (List.ofFn (fun j => (pos j).numerator)).prod *
        (List.ofFn (fun j => (neg j).numerator)).prod := by
        simpa [Function.comp_def] using congrArg₂ (· * ·) h1 h2

/-- Evaluation of a product of `k` polynomial numerators at a center `z` is the product of
their individual evaluations (F l.2814–2824). -/
theorem poly_prod_eval {R : Type*} [CommRing R] {k : ℕ} (num : Fin k → R[X]) (z : R) :
    (∏ j : Fin k, num j).eval z = ∏ j : Fin k, (num j).eval z :=
  map_prod (Polynomial.evalRingHom z) num Finset.univ

/-! ## Section 2: Smoothing-cone factorization through lower-width ideals (F l.2849–2923) -/

section LowerWidthFactorization

variable {R : Type*} [CommRing R]

/-- Multi-cut lower-width ideal: the ideal generated by expressions factoring through a
configuration of strictly smaller width at the active `cut` while respecting `bound` at every
spectator cut `c ≠ cut` (F l.2491–2496, 2805–2812, 2849–2923). -/
def multiCutWidthIdeal {Cut : Type*} (factor : (Cut → ℕ) → Set R)
    (bound : Cut → ℕ) (cut : Cut) (m : ℕ) : Ideal R :=
  Ideal.span {x | ∃ w : Cut → ℕ, w cut < m ∧ (∀ c, c ≠ cut → w c ≤ bound c) ∧ x ∈ factor w}

/-- Enlarging the active width level or any spectator bound enlarges `multiCutWidthIdeal`. -/
theorem multiCutWidthIdeal_mono {Cut : Type*} (factor : (Cut → ℕ) → Set R)
    {bound bound' : Cut → ℕ} (cut : Cut) {m m' : ℕ}
    (hm : m ≤ m') (hbound : ∀ c, c ≠ cut → bound c ≤ bound' c) :
    multiCutWidthIdeal factor bound cut m ≤ multiCutWidthIdeal factor bound' cut m' := by
  apply Ideal.span_mono
  rintro x ⟨w, hwm, hwb, hxw⟩
  exact ⟨w, lt_of_lt_of_le hwm hm, fun c hc => (hwb c hc).trans (hbound c hc), hxw⟩

/-- Any expression factoring through active width `≤ m - 2` (for `2 ≤ m`) without raising
spectator widths belongs to `multiCutWidthIdeal factor bound cut m` (F l.2874–2923). -/
theorem factor_mem_multiCutWidthIdeal_sub_two {Cut : Type*} (factor : (Cut → ℕ) → Set R)
    (bound : Cut → ℕ) (cut : Cut) {m : ℕ} (hm : 2 ≤ m) {w : Cut → ℕ}
    (hactive : w cut ≤ m - 2) (hspec : ∀ c, c ≠ cut → w c ≤ bound c)
    {x : R} (hx : x ∈ factor w) :
    x ∈ multiCutWidthIdeal factor bound cut m :=
  Ideal.subset_span ⟨w, by omega, hspec, hx⟩

/-- By induction on the list of passages, if each regularized passage agrees with its selected
smoothing modulo an ideal `J`, then the composite difference lies in `J` (F l.2849–2923). -/
theorem listProd_sub_mem_ideal (J : Ideal R) :
    ∀ (reg sel : List R) (hlen : reg.length = sel.length),
      (∀ (i : ℕ) (hi : i < reg.length), reg[i] - sel[i]'(hlen ▸ hi) ∈ J) →
      reg.prod - sel.prod ∈ J
  | [], [], _, _ => by simp
  | r :: rs, s :: ss, hlen, h => by
    simp only [List.prod_cons]
    have h0 : r - s ∈ J := h 0 (Nat.zero_lt_succ rs.length)
    have htail : rs.prod - ss.prod ∈ J :=
      listProd_sub_mem_ideal J rs ss (Nat.succ.inj hlen) fun i hi =>
        h (i + 1) (Nat.succ_lt_succ hi)
    have hdecomp : r * rs.prod - s * ss.prod = (r - s) * rs.prod + s * (rs.prod - ss.prod) := by
      ring
    rw [hdecomp]
    exact J.add_mem (J.mul_mem_right rs.prod h0) (J.mul_mem_left s htail)

/-- Induction on `k` passages: if each passage difference `reg j - sel j` lies in an ideal `J`,
then `(∏ j, reg j) - (∏ j, sel j) ∈ J` (F l.2849–2923). -/
theorem finProd_sub_mem_ideal (J : Ideal R) {k : ℕ} (reg sel : Fin k → R)
    (h : ∀ j : Fin k, reg j - sel j ∈ J) :
    (∏ j : Fin k, reg j) - (∏ j : Fin k, sel j) ∈ J := by
  have hlist := listProd_sub_mem_ideal J (List.ofFn reg) (List.ofFn sel) (by simp) (by
    intro i hi
    simp only [List.length_ofFn] at hi
    simpa [List.getElem_ofFn] using h ⟨i, hi⟩)
  simpa only [List.prod_ofFn] using hlist

/-- For a lower-width ideal filtration `I : ℕ → Ideal R`, if each of `k` passages agrees with
its selected smoothing modulo `I (m - 2)`, then the composite difference lies in `I (m - 2)`,
vanishes in `R ⧸ I (m - 2)`, and annihilates every module killed by `I (m - 2)`
(F l.2849–2923). -/
theorem finProd_sub_mem_lowerWidth (I : ℕ → Ideal R) (m : ℕ) {k : ℕ} (reg sel : Fin k → R)
    (h : ∀ j : Fin k, reg j - sel j ∈ I (m - 2)) :
    (∏ j : Fin k, reg j) - (∏ j : Fin k, sel j) ∈ I (m - 2) :=
  finProd_sub_mem_ideal (I (m - 2)) reg sel h

/-- Quotient consequence of `finProd_sub_mem_lowerWidth` in `R ⧸ I (m - 2)`. -/
theorem mk_finProd_eq_of_lowerWidth (I : ℕ → Ideal R) (m : ℕ) {k : ℕ} (reg sel : Fin k → R)
    (h : ∀ j : Fin k, reg j - sel j ∈ I (m - 2)) :
    Ideal.Quotient.mk (I (m - 2)) (∏ j : Fin k, reg j) =
      Ideal.Quotient.mk (I (m - 2)) (∏ j : Fin k, sel j) :=
  Ideal.Quotient.eq.mpr (finProd_sub_mem_lowerWidth I m reg sel h)

/-- Module consequence: on any `R`-module annihilated by `I (m - 2)`, the composite regularized
operator acts identically to the selected smoothing composite (F l.2849–2923). -/
theorem smul_finProd_eq_of_annihilated {M : Type*} [AddCommGroup M] [Module R M]
    (I : ℕ → Ideal R) (m : ℕ) {k : ℕ} (reg sel : Fin k → R)
    (h : ∀ j : Fin k, reg j - sel j ∈ I (m - 2))
    (hM : ∀ r ∈ I (m - 2), ∀ x : M, r • x = 0) (x : M) :
    (∏ j : Fin k, reg j) • x = (∏ j : Fin k, sel j) • x := by
  have hsub := hM _ (finProd_sub_mem_lowerWidth I m reg sel h) x
  rw [sub_smul] at hsub
  exact sub_eq_zero.mp hsub

/-- PoleSeries form of smoothing-cone factorization: if each passage leading coefficient agrees
with its selected smoothing modulo `I (m - 2)`, then the composite `PoleSeries.finProd`
leading coefficient agrees with the selected product modulo `I (m - 2)` (F l.2812–2923). -/
theorem poleSeries_finProd_leading_sub_mem (I : ℕ → Ideal R) (m : ℕ) {k : ℕ}
    (passages : Fin k → PoleSeries R 1) (sel : Fin k → R)
    (h : ∀ j : Fin k, (passages j).leading - sel j ∈ I (m - 2)) :
    (PoleSeries.finProd passages).leading - (∏ j : Fin k, sel j) ∈ I (m - 2) := by
  rw [PoleSeries.leading_finProd]
  exact finProd_sub_mem_lowerWidth I m (fun j => (passages j).leading) sel h

/-- Bilinear stacking compatibility: if a bilinear stacking operation maps lower-width
submodules on either side into the target lower-width submodule, then stacking two
regularized operators agrees with stacking their selected smoothings modulo the target
lower-width submodule (F l.2805–2812, 2864–2923). -/
theorem bilinear_stack_sub_mem {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃]
    (stack : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (K₁ : Submodule R M₁) (K₂ : Submodule R M₂) (K₃ : Submodule R M₃)
    (hleft : ∀ x ∈ K₁, ∀ y : M₂, stack x y ∈ K₃)
    (hright : ∀ x : M₁, ∀ y ∈ K₂, stack x y ∈ K₃)
    {a a' : M₁} {b b' : M₂} (ha : a - a' ∈ K₁) (hb : b - b' ∈ K₂) :
    stack a b - stack a' b' ∈ K₃ := by
  have hdecomp : stack a b - stack a' b' = stack (a - a') b + stack a' (b - b') := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [hdecomp]
  exact K₃.add_mem (hleft _ ha b) (hright a' _ hb)

/-- Multi-passage stacking with simultaneous spectator bounds: if each passage's non-leading
smoothing cone factors through active width `≤ m - 2` without increasing spectator widths,
then the stacked multi-passage cone lies in `multiCutWidthIdeal factor bound cut m`
(F l.2849–2923). -/
theorem stacked_passages_cone_mem_multiCut {Cut : Type*} (factor : (Cut → ℕ) → Set R)
    (bound : Cut → ℕ) (cut : Cut) {m k : ℕ} (hm : 2 ≤ m)
    (reg sel : Fin k → R)
    (hcone : ∀ j : Fin k, ∃ w : Cut → ℕ,
      w cut ≤ m - 2 ∧ (∀ c, c ≠ cut → w c ≤ bound c) ∧ reg j - sel j ∈ factor w) :
    (∏ j : Fin k, reg j) - (∏ j : Fin k, sel j) ∈ multiCutWidthIdeal factor bound cut m := by
  refine finProd_sub_mem_ideal (multiCutWidthIdeal factor bound cut m) reg sel fun j => ?_
  obtain ⟨w, hact, hspec, hmem⟩ := hcone j
  exact factor_mem_multiCutWidthIdeal_sub_two factor bound cut hm hact hspec hmem

end LowerWidthFactorization

/-! ### Multi-passage transition chains and `PassageCone` (F l.2864–2927) -/

/-- Composition of a finite chain of `n` morphisms `X 0 ⟶ X 1 ⟶ ... ⟶ X n` in any category. -/
def chainComp {C : Type*} [Category* C] :
    ∀ {n : ℕ} {X : Fin (n + 1) → C},
      (∀ i : Fin n, X i.castSucc ⟶ X i.succ) → (X 0 ⟶ X (Fin.last n))
  | 0, _, _ => 𝟙 _
  | _ + 1, X, f =>
    chainComp (X := fun j => X j.castSucc) (fun i => f i.castSucc) ≫ f (Fin.last _)

/-- Functoriality of `chainComp` under any functor `F`. -/
theorem map_chainComp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) :
    ∀ {n : ℕ} {X : Fin (n + 1) → C} (f : ∀ i : Fin n, X i.castSucc ⟶ X i.succ),
      F.map (chainComp f) = chainComp (X := fun j => F.obj (X j)) (fun i => F.map (f i))
  | 0, _, _ => F.map_id _
  | _ + 1, X, f =>
    (F.map_comp (chainComp (X := fun j => X j.castSucc) (fun i => f i.castSucc))
      (f (Fin.last _))).trans
      (congrArg (· ≫ F.map (f (Fin.last _)))
        (map_chainComp F (X := fun j => X j.castSucc) (fun i => f i.castSucc)))

section PassageConeChain

open Limits Pretriangulated CochainComplex

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

local notation "HQ" => HomotopyCategory.quotient C (ComplexShape.up ℤ)

/-- Induction on the number of consecutive transitions: a chain of `n` morphisms each inverted
modulo a triangulated subcategory `P` has composite inverted modulo `P` (F l.2864–2927). -/
theorem chainComp_mem_trW (P : ObjectProperty (HomotopyCategory C (.up ℤ))) [P.IsTriangulated] :
    ∀ {n : ℕ} {X : Fin (n + 1) → CochainComplex C ℤ}
      (f : ∀ i : Fin n, X i.castSucc ⟶ X i.succ),
      (∀ i : Fin n, P.trW ((HQ).map (f i))) →
      P.trW ((HQ).map (chainComp f))
  | 0, _, _, _ => by
    change P.trW ((HQ).map (𝟙 _))
    rw [(HQ).map_id]
    exact P.trW.id_mem _
  | _ + 1, X, f, hf => by
    change P.trW ((HQ).map
      (chainComp (X := fun j => X j.castSucc) (fun i => f i.castSucc) ≫ f (Fin.last _)))
    rw [(HQ).map_comp]
    exact P.trW.comp_mem _ _
      (chainComp_mem_trW P (X := fun j => X j.castSucc) (fun i => f i.castSucc)
        (fun i => hf i.castSucc))
      (hf (Fin.last _))

/-- A chain of `n` adjacent passage transitions `PassageCone.upper (H i)` whose mixed corners
all belong to `P` (e.g. a lower-width triangulated subcategory) is inverted modulo `P`
(F l.2868–2873, 2920–2927). -/
theorem passageCone_chain_mem_trW (P : ObjectProperty (HomotopyCategory C (.up ℤ)))
    [P.IsTriangulated] {n : ℕ} {X : Fin (n + 1) → CochainComplex C ℤ}
    (f : ∀ i : Fin n, X i.castSucc ⟶ X i.succ)
    (hstep : ∀ i : Fin n, ∃ (A B D E : CochainComplex C ℤ)
      (v : A ⟶ D) (w : B ⟶ E) (a : A ⟶ B) (b : D ⟶ E)
      (H : Homotopy (v ≫ b) (a ≫ w))
      (e₁ : X i.castSucc ≅ mappingCone w)
      (e₂ : mappingCone (a⟦(1 : ℤ)⟧') ≅ X i.succ),
      f i = e₁.hom ≫ PassageCone.upper H ≫ e₂.hom ∧
        P ((HQ).obj A) ∧ P ((HQ).obj E)) :
    P.trW ((HQ).map (chainComp f)) := by
  refine chainComp_mem_trW P f fun i => ?_
  obtain ⟨A, B, D, E, v, w, a, b, H, e₁, e₂, hfi, hA, hE⟩ := hstep i
  rw [hfi, Functor.map_comp, Functor.map_comp]
  exact P.trW.comp_mem _ _ (P.trW_of_isIso ((HQ).map e₁.hom))
    (P.trW.comp_mem _ _ (PassageCone.upper_mem H P hA hE) (P.trW_of_isIso ((HQ).map e₂.hom)))

end PassageConeChain

/-! ## Section 3: Tensor-invertible objects and adjunction units (F l.2828–2848, 2924–2933) -/

/-- A two-sided monoidal ideal of morphisms in a preadditive monoidal category: closed under
additive operations, composition on either side, and tensoring/stacking on either side
(F l.2805–2812, 2924–2933). -/
structure MonoidalIdeal (C : Type*) [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] where
  /-- Membership predicate on morphisms. -/
  mem : ∀ {X Y : C}, (X ⟶ Y) → Prop
  /-- Every zero morphism belongs to the ideal. -/
  zero_mem : ∀ {X Y : C}, mem (0 : X ⟶ Y)
  /-- Closure under addition. -/
  add_mem : ∀ {X Y : C} {f g : X ⟶ Y}, mem f → mem g → mem (f + g)
  /-- Closure under negation. -/
  neg_mem : ∀ {X Y : C} {f : X ⟶ Y}, mem f → mem (-f)
  /-- Closure under precomposition. -/
  comp_mem_left : ∀ {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z}, mem g → mem (f ≫ g)
  /-- Closure under postcomposition. -/
  comp_mem_right : ∀ {X Y Z : C} {f : X ⟶ Y} (g : Y ⟶ Z), mem f → mem (f ≫ g)
  /-- Closure under left whiskering (stacking on the left). -/
  whiskerLeft_mem : ∀ (X : C) {Y Z : C} {f : Y ⟶ Z}, mem f → mem (X ◁ f)
  /-- Closure under right whiskering (stacking on the right). -/
  whiskerRight_mem : ∀ {X Y : C} {f : X ⟶ Y} (Z : C), mem f → mem (f ▷ Z)

namespace MonoidalIdeal

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
variable (J : MonoidalIdeal C)

/-- Closure under subtraction. -/
theorem sub_mem {X Y : C} {f g : X ⟶ Y} (hf : J.mem f) (hg : J.mem g) : J.mem (f - g) := by
  simpa only [sub_eq_add_neg] using J.add_mem hf (J.neg_mem hg)

/-- Symmetry of congruence modulo `J`. -/
theorem sub_symm {X Y : C} {f g : X ⟶ Y} (h : J.mem (f - g)) : J.mem (g - f) := by
  simpa only [neg_sub] using J.neg_mem h

/-- Transitivity of congruence modulo `J`. -/
theorem sub_trans {X Y : C} {f g h : X ⟶ Y} (h₁ : J.mem (f - g)) (h₂ : J.mem (g - h)) :
    J.mem (f - h) := by
  have heq : f - h = (f - g) + (g - h) := by abel
  rw [heq]
  exact J.add_mem h₁ h₂

/-- Composition respects congruence modulo `J`. -/
theorem comp_sub_comp {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hf : J.mem (f - f')) (hg : J.mem (g - g')) : J.mem (f ≫ g - f' ≫ g') := by
  have heq : f ≫ g - f' ≫ g' = (f - f') ≫ g + f' ≫ (g - g') := by
    simp only [Preadditive.sub_comp, Preadditive.comp_sub]
    abel
  rw [heq]
  exact J.add_mem (J.comp_mem_right g hf) (J.comp_mem_left f' hg)

/-- Left whiskering commutes with subtraction. -/
private theorem whiskerLeft_sub_eq (X : C) {Y Z : C} (f g : Y ⟶ Z) :
    X ◁ (f - g) = X ◁ f - X ◁ g := by
  have hneg : X ◁ (-g) = -(X ◁ g) :=
    eq_neg_of_add_eq_zero_left
      (by rw [← MonoidalPreadditive.whiskerLeft_add, neg_add_cancel,
        MonoidalPreadditive.whiskerLeft_zero])
  rw [sub_eq_add_neg, sub_eq_add_neg, MonoidalPreadditive.whiskerLeft_add, hneg]

/-- Right whiskering commutes with subtraction. -/
private theorem whiskerRight_sub_eq {X Y : C} (f g : X ⟶ Y) (Z : C) :
    (f - g) ▷ Z = f ▷ Z - g ▷ Z := by
  have hneg : (-g) ▷ Z = -(g ▷ Z) :=
    eq_neg_of_add_eq_zero_left
      (by rw [← MonoidalPreadditive.add_whiskerRight, neg_add_cancel,
        MonoidalPreadditive.zero_whiskerRight])
  rw [sub_eq_add_neg, sub_eq_add_neg, MonoidalPreadditive.add_whiskerRight, hneg]

/-- Left whiskering respects congruence modulo `J`. -/
theorem whiskerLeft_sub (X : C) {Y Z : C} {f g : Y ⟶ Z} (h : J.mem (f - g)) :
    J.mem (X ◁ f - X ◁ g) := by
  rw [← whiskerLeft_sub_eq]
  exact J.whiskerLeft_mem X h

/-- Right whiskering respects congruence modulo `J`. -/
theorem whiskerRight_sub {X Y : C} {f g : X ⟶ Y} (Z : C) (h : J.mem (f - g)) :
    J.mem (f ▷ Z - g ▷ Z) := by
  rw [← whiskerRight_sub_eq]
  exact J.whiskerRight_mem Z h

/-- Tensor product respects congruence modulo `J`. -/
theorem tensorHom_sub_tensorHom {X₁ Y₁ X₂ Y₂ : C} {f₁ g₁ : X₁ ⟶ Y₁} {f₂ g₂ : X₂ ⟶ Y₂}
    (h₁ : J.mem (f₁ - g₁)) (h₂ : J.mem (f₂ - g₂)) :
    J.mem (f₁ ⊗ₘ f₂ - g₁ ⊗ₘ g₂) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  exact J.comp_sub_comp (J.whiskerRight_sub X₂ h₁) (J.whiskerLeft_sub Y₁ h₂)

end MonoidalIdeal

/-- Identification of endomorphisms of the monoidal unit `𝟙_ C` with scalars in a commutative
ring `R` for an `R`-linear monoidal category (F l.2828–2848). -/
structure UnitScalars (R : Type*) [CommRing R] (C : Type*) [Category* C]
    [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    [Linear R C] [MonoidalLinear R C] where
  /-- Scalar value of an endomorphism of `𝟙_ C`. -/
  eval : (𝟙_ C ⟶ 𝟙_ C) → R
  /-- The identity on `𝟙_ C` has scalar `1`. -/
  eval_id : eval (𝟙 (𝟙_ C)) = 1
  /-- Scalar evaluation is `R`-linear. -/
  eval_smul : ∀ (r : R) (e : 𝟙_ C ⟶ 𝟙_ C), eval (r • e) = r * eval e
  /-- Every endomorphism of `𝟙_ C` is a scalar multiple of the identity. -/
  eq_smul_id : ∀ e : 𝟙_ C ⟶ 𝟙_ C, e = eval e • 𝟙 (𝟙_ C)

namespace UnitScalars

variable {R C : Type*} [CommRing R] [Category* C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [Linear R C] [MonoidalLinear R C]
variable (S : UnitScalars R C)

/-- Evaluating `r • 𝟙 (𝟙_ C)` recovers `r`. -/
theorem eval_smul_id (r : R) : S.eval (r • 𝟙 (𝟙_ C)) = r := by
  rw [S.eval_smul, S.eval_id, mul_one]

/-- Evaluating `0` gives `0`. -/
theorem eval_zero : S.eval 0 = 0 := by
  simpa only [zero_smul] using S.eval_smul_id 0

/-- Scalar evaluation is additive. -/
theorem eval_add (e₁ e₂ : 𝟙_ C ⟶ 𝟙_ C) : S.eval (e₁ + e₂) = S.eval e₁ + S.eval e₂ := by
  conv_lhs => rw [S.eq_smul_id e₁, S.eq_smul_id e₂, ← add_smul, S.eval_smul_id]

/-- Scalar evaluation preserves subtraction. -/
theorem eval_sub (e₁ e₂ : 𝟙_ C ⟶ 𝟙_ C) : S.eval (e₁ - e₂) = S.eval e₁ - S.eval e₂ := by
  conv_lhs => rw [S.eq_smul_id e₁, S.eq_smul_id e₂, ← sub_smul, S.eval_smul_id]

/-- Scalar evaluation is multiplicative under composition on `𝟙_ C`. -/
theorem eval_comp (e₁ e₂ : 𝟙_ C ⟶ 𝟙_ C) : S.eval (e₁ ≫ e₂) = S.eval e₁ * S.eval e₂ := by
  conv_lhs =>
    rw [S.eq_smul_id e₁, S.eq_smul_id e₂, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, smul_smul, S.eval_smul_id]

end UnitScalars

/-- A morphism invertible modulo a monoidal ideal `J` (F l.2828–2848, 2920–2933). -/
structure ModIso {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] (J : MonoidalIdeal C) (X Y : C) where
  /-- Forward morphism. -/
  hom : X ⟶ Y
  /-- Candidate inverse morphism modulo `J`. -/
  inv : Y ⟶ X
  /-- Left-right composite equals `𝟙 X` modulo `J`. -/
  hom_inv_id : J.mem (hom ≫ inv - 𝟙 X)
  /-- Right-left composite equals `𝟙 Y` modulo `J`. -/
  inv_hom_id : J.mem (inv ≫ hom - 𝟙 Y)

namespace ModIso

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
variable {J : MonoidalIdeal C}

/-- Reflexive isomorphism modulo `J`. -/
def refl (X : C) : ModIso J X X where
  hom := 𝟙 X
  inv := 𝟙 X
  hom_inv_id := by simp [J.zero_mem]
  inv_hom_id := by simp [J.zero_mem]

/-- Any genuine isomorphism is an isomorphism modulo `J`. -/
def ofIso {X Y : C} (e : X ≅ Y) : ModIso J X Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := by simp [J.zero_mem]
  inv_hom_id := by simp [J.zero_mem]

/-- Inverse of an isomorphism modulo `J`. -/
def symm {X Y : C} (e : ModIso J X Y) : ModIso J Y X where
  hom := e.inv
  inv := e.hom
  hom_inv_id := e.inv_hom_id
  inv_hom_id := e.hom_inv_id

/-- Composition of isomorphisms modulo `J`. -/
def trans {X Y Z : C} (e₁ : ModIso J X Y) (e₂ : ModIso J Y Z) : ModIso J X Z where
  hom := e₁.hom ≫ e₂.hom
  inv := e₂.inv ≫ e₁.inv
  hom_inv_id := by
    have hmid : J.mem (e₁.hom ≫ (e₂.hom ≫ e₂.inv) ≫ e₁.inv - e₁.hom ≫ 𝟙 Y ≫ e₁.inv) := by
      simpa only [Preadditive.comp_sub, Preadditive.sub_comp] using
        J.comp_mem_left e₁.hom (J.comp_mem_right e₁.inv e₂.hom_inv_id)
    rw [Category.id_comp] at hmid
    have hassoc : (e₁.hom ≫ e₂.hom) ≫ (e₂.inv ≫ e₁.inv) =
        e₁.hom ≫ (e₂.hom ≫ e₂.inv) ≫ e₁.inv := by simp only [Category.assoc]
    rw [hassoc]
    exact J.sub_trans hmid e₁.hom_inv_id
  inv_hom_id := by
    have hmid : J.mem (e₂.inv ≫ (e₁.inv ≫ e₁.hom) ≫ e₂.hom - e₂.inv ≫ 𝟙 Y ≫ e₂.hom) := by
      simpa only [Preadditive.comp_sub, Preadditive.sub_comp] using
        J.comp_mem_left e₂.inv (J.comp_mem_right e₂.hom e₁.inv_hom_id)
    rw [Category.id_comp] at hmid
    have hassoc : (e₂.inv ≫ e₁.inv) ≫ (e₁.hom ≫ e₂.hom) =
        e₂.inv ≫ (e₁.inv ≫ e₁.hom) ≫ e₂.hom := by simp only [Category.assoc]
    rw [hassoc]
    exact J.sub_trans hmid e₂.inv_hom_id

/-- A morphism congruent modulo `J` to a `ModIso` is itself a `ModIso`. -/
def ofSubMem {X Y : C} (e : ModIso J X Y) {f : X ⟶ Y} (h : J.mem (f - e.hom)) : ModIso J X Y where
  hom := f
  inv := e.inv
  hom_inv_id :=
    J.sub_trans (by simpa only [Preadditive.sub_comp] using J.comp_mem_right e.inv h) e.hom_inv_id
  inv_hom_id :=
    J.sub_trans (by simpa only [Preadditive.comp_sub] using J.comp_mem_left e.inv h) e.inv_hom_id

/-- Left whiskering preserves isomorphisms modulo `J`. -/
def whiskerLeft (Z : C) {X Y : C} (e : ModIso J X Y) : ModIso J (Z ⊗ X) (Z ⊗ Y) where
  hom := Z ◁ e.hom
  inv := Z ◁ e.inv
  hom_inv_id := by
    rw [← whiskerLeft_comp, ← whiskerLeft_id]
    exact J.whiskerLeft_sub Z e.hom_inv_id
  inv_hom_id := by
    rw [← whiskerLeft_comp, ← whiskerLeft_id]
    exact J.whiskerLeft_sub Z e.inv_hom_id

/-- Right whiskering preserves isomorphisms modulo `J`. -/
def whiskerRight {X Y : C} (e : ModIso J X Y) (Z : C) : ModIso J (X ⊗ Z) (Y ⊗ Z) where
  hom := e.hom ▷ Z
  inv := e.inv ▷ Z
  hom_inv_id := by
    rw [← comp_whiskerRight, ← id_whiskerRight]
    exact J.whiskerRight_sub Z e.hom_inv_id
  inv_hom_id := by
    rw [← comp_whiskerRight, ← id_whiskerRight]
    exact J.whiskerRight_sub Z e.inv_hom_id

/-- Tensor product of isomorphisms modulo `J`. -/
def tensor {X₁ Y₁ X₂ Y₂ : C} (e₁ : ModIso J X₁ Y₁) (e₂ : ModIso J X₂ Y₂) :
    ModIso J (X₁ ⊗ X₂) (Y₁ ⊗ Y₂) :=
  (e₁.whiskerRight X₂).trans (e₂.whiskerLeft Y₁)

/-- The forward morphism of `ModIso.tensor` is `e₁.hom ⊗ₘ e₂.hom`. -/
theorem tensor_hom {X₁ Y₁ X₂ Y₂ : C} (e₁ : ModIso J X₁ Y₁) (e₂ : ModIso J X₂ Y₂) :
    (e₁.tensor e₂).hom = e₁.hom ⊗ₘ e₂.hom :=
  (MonoidalCategory.tensorHom_def e₁.hom e₂.hom).symm

/-- Composite of a finite chain of `n` isomorphisms modulo `J` (F l.2864–2927). -/
def chainModIso :
    ∀ {n : ℕ} {X : Fin (n + 1) → C},
      (∀ i : Fin n, ModIso J (X i.castSucc) (X i.succ)) → ModIso J (X 0) (X (Fin.last n))
  | 0, _, _ => ModIso.refl _
  | _ + 1, X, e =>
    (chainModIso (X := fun j => X j.castSucc) (fun i => e i.castSucc)).trans (e (Fin.last _))

/-- The forward morphism of `chainModIso` equals `chainComp` of the individual morphisms. -/
theorem chainModIso_hom :
    ∀ {n : ℕ} {X : Fin (n + 1) → C} (e : ∀ i : Fin n, ModIso J (X i.castSucc) (X i.succ)),
      (chainModIso e).hom = chainComp (fun i => (e i).hom)
  | 0, _, _ => rfl
  | _ + 1, X, e => by
    simp only [chainModIso, trans, chainComp,
      chainModIso_hom (X := fun j => X j.castSucc) (fun i => e i.castSucc)]
    rfl

/-- An endomorphism of `𝟙_ C` invertible modulo `J` evaluates to a unit modulo any scalar
ideal `I` containing `S.eval '' J` (F l.2828–2848, 2924–2933). -/
theorem isUnit_eval_mod {R : Type*} [CommRing R] [Linear R C] [MonoidalLinear R C]
    (S : UnitScalars R C) (I : Ideal R)
    (hJI : ∀ e : 𝟙_ C ⟶ 𝟙_ C, J.mem e → S.eval e ∈ I)
    (e : ModIso J (𝟙_ C) (𝟙_ C)) :
    IsUnit (Ideal.Quotient.mk I (S.eval e.hom)) := by
  refine unit_mod_of_inverse I (S.eval e.hom) (S.eval e.inv) ?_
  have h := hJI _ e.hom_inv_id
  simpa only [S.eval_sub, S.eval_comp, S.eval_id] using h

end ModIso

/-- A tensor-invertible object `B` modulo a monoidal lower-width ideal `J` (F l.2828–2848,
2924–2933). Unlike an arbitrary object with an invertible endomorphism (whose matrix trace may
vanish), its adjunction maps `coev`, `ev`, and `evL` are isomorphisms modulo `J` satisfying the
adjunction zigzag identities modulo `J`. -/
structure TensorInvertible {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] (J : MonoidalIdeal C) (B : C) where
  /-- The dual object `B^*`. -/
  dual : C
  /-- Coevaluation bend `𝟙_ C ⟶ B ⊗ B^*`, invertible modulo `J`. -/
  coev : ModIso J (𝟙_ C) (B ⊗ dual)
  /-- Stacking-trace evaluation bend `B ⊗ B^* ⟶ 𝟙_ C`, invertible modulo `J`. -/
  ev : ModIso J (B ⊗ dual) (𝟙_ C)
  /-- Left adjunction evaluation `B^* ⊗ B ⟶ 𝟙_ C`, invertible modulo `J`. -/
  evL : ModIso J (dual ⊗ B) (𝟙_ C)
  /-- Left adjunction zigzag on `B` equals `𝟙 B` modulo `J`. -/
  zigzagLeft_mem : J.mem
    ((λ_ B).inv ≫ (coev.hom ▷ B) ≫ (α_ B dual B).hom ≫ (B ◁ evL.hom) ≫ (ρ_ B).hom - 𝟙 B)
  /-- Right adjunction zigzag on `dual` equals `𝟙 dual` modulo `J`. -/
  zigzagRight_mem : J.mem
    ((ρ_ dual).inv ≫ (dual ◁ coev.hom) ≫ (α_ dual B dual).inv ≫
      (evL.hom ▷ dual) ≫ (λ_ dual).hom - 𝟙 dual)

namespace TensorInvertible

variable {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- The monoidal unit `𝟙_ C` is tensor-invertible modulo any monoidal ideal `J`. -/
def unit (J : MonoidalIdeal C) : TensorInvertible J (𝟙_ C) where
  dual := 𝟙_ C
  coev := ModIso.ofIso (λ_ (𝟙_ C)).symm
  ev := ModIso.ofIso (λ_ (𝟙_ C))
  evL := ModIso.ofIso (λ_ (𝟙_ C))
  zigzagLeft_mem := by
    dsimp only [ModIso.ofIso, Iso.symm_hom]
    have h : (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
        (𝟙_ C ◁ (λ_ (𝟙_ C)).hom) ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
      monoidal
    rw [h, sub_self]
    exact J.zero_mem
  zigzagRight_mem := by
    dsimp only [ModIso.ofIso, Iso.symm_hom]
    have h : (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ (λ_ (𝟙_ C)).inv) ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
        ((λ_ (𝟙_ C)).hom ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C) := by
      monoidal
    rw [h, sub_self]
    exact J.zero_mem

variable {J : MonoidalIdeal C}

/-- The cyclic stacking trace `Tr_B(f) = coev ≫ (f ▷ B^*) ≫ ev : 𝟙_ C ⟶ 𝟙_ C`
(F l.2828–2848, 2924–2933). -/
def stackTrace {B : C} (T : TensorInvertible J B) (f : B ⟶ B) : 𝟙_ C ⟶ 𝟙_ C :=
  T.coev.hom ≫ (f ▷ T.dual) ≫ T.ev.hom

/-- The normalized stacking trace `coev ≫ (f ▷ B^*) ≫ coev⁻¹ : 𝟙_ C ⟶ 𝟙_ C`. -/
def normStackTrace {B : C} (T : TensorInvertible J B) (f : B ⟶ B) : 𝟙_ C ⟶ 𝟙_ C :=
  T.coev.hom ≫ (f ▷ T.dual) ≫ T.coev.inv

/-- The trace-loop composite `coev ≫ ev : 𝟙_ C ⟶ 𝟙_ C` of the adjunction bends. -/
def traceLoop {B : C} (T : TensorInvertible J B) : 𝟙_ C ⟶ 𝟙_ C :=
  T.coev.hom ≫ T.ev.hom

/-- The stacking trace of the identity equals the trace-loop composite. -/
theorem stackTrace_id {B : C} (T : TensorInvertible J B) :
    T.stackTrace (𝟙 B) = T.traceLoop := by
  simp [stackTrace, traceLoop]

/-- Congruence of the stacking trace modulo `J`. -/
theorem stackTrace_sub_mem {B : C} (T : TensorInvertible J B) {f g : B ⟶ B}
    (h : J.mem (f - g)) : J.mem (T.stackTrace f - T.stackTrace g) := by
  have heq : T.stackTrace f - T.stackTrace g =
      T.coev.hom ≫ (f ▷ T.dual - g ▷ T.dual) ≫ T.ev.hom := by
    simp only [stackTrace, Preadditive.sub_comp, Preadditive.comp_sub]
  rw [heq]
  exact J.comp_mem_left T.coev.hom (J.comp_mem_right T.ev.hom (J.whiskerRight_sub T.dual h))

/-- The trace-loop composite of a `TensorInvertible` object is an isomorphism modulo `J`
(F l.2828–2848). -/
def traceLoopModIso {B : C} (T : TensorInvertible J B) : ModIso J (𝟙_ C) (𝟙_ C) :=
  T.coev.trans T.ev

/-- The stacking trace of an endomorphism invertible modulo `J` on a `TensorInvertible` object
is an isomorphism modulo `J` (F l.2828–2848, 2924–2933). -/
def stackTraceModIso {B : C} (T : TensorInvertible J B) (f : ModIso J B B) :
    ModIso J (𝟙_ C) (𝟙_ C) :=
  T.coev.trans ((f.whiskerRight T.dual).trans T.ev)

/-- The forward morphism of `stackTraceModIso` is `T.stackTrace f.hom`. -/
theorem stackTraceModIso_hom {B : C} (T : TensorInvertible J B) (f : ModIso J B B) :
    (T.stackTraceModIso f).hom = T.stackTrace f.hom := by
  simp [stackTraceModIso, ModIso.trans, ModIso.whiskerRight, stackTrace]

/-- The trace-loop scalar of a `TensorInvertible` object is a unit modulo `I`. -/
theorem traceLoop_isUnit_mod {R : Type*} [CommRing R] [Linear R C] [MonoidalLinear R C]
    (S : UnitScalars R C) (I : Ideal R)
    (hJI : ∀ e : 𝟙_ C ⟶ 𝟙_ C, J.mem e → S.eval e ∈ I)
    {B : C} (T : TensorInvertible J B) :
    IsUnit (Ideal.Quotient.mk I (S.eval T.traceLoop)) :=
  T.traceLoopModIso.isUnit_eval_mod S I hJI

/-- The cyclic stacking trace of an endomorphism invertible modulo `J` on a `TensorInvertible`
object evaluates to a unit modulo `I` (F l.2828–2848, 2924–2933). -/
theorem stackTrace_isUnit_mod {R : Type*} [CommRing R] [Linear R C] [MonoidalLinear R C]
    (S : UnitScalars R C) (I : Ideal R)
    (hJI : ∀ e : 𝟙_ C ⟶ 𝟙_ C, J.mem e → S.eval e ∈ I)
    {B : C} (T : TensorInvertible J B) (f : ModIso J B B) :
    IsUnit (Ideal.Quotient.mk I (S.eval (T.stackTrace f.hom))) := by
  rw [← T.stackTraceModIso_hom f]
  exact (T.stackTraceModIso f).isUnit_eval_mod S I hJI

/-- If an operator `reg : B ⟶ B` agrees modulo `J` with an invertible smoothing `sel` on a
`TensorInvertible` object `B`, its stacking trace evaluates to a unit modulo `I`. -/
theorem stackTrace_isUnit_mod_of_sub_mem {R : Type*} [CommRing R] [Linear R C] [MonoidalLinear R C]
    (S : UnitScalars R C) (I : Ideal R)
    (hJI : ∀ e : 𝟙_ C ⟶ 𝟙_ C, J.mem e → S.eval e ∈ I)
    {B : C} (T : TensorInvertible J B) (sel : ModIso J B B) {reg : B ⟶ B}
    (hreg : J.mem (reg - sel.hom)) :
    IsUnit (Ideal.Quotient.mk I (S.eval (T.stackTrace reg))) :=
  T.stackTrace_isUnit_mod S I hJI (sel.ofSubMem hreg)

/-- On a `TensorInvertible` object, the normalized stacking trace is multiplicative under
composition modulo `J` (F l.2828–2848). -/
theorem normStackTrace_comp_mod {B : C} (T : TensorInvertible J B) (f g : B ⟶ B) :
    J.mem (T.normStackTrace (f ≫ g) - T.normStackTrace f ≫ T.normStackTrace g) := by
  have heq : T.normStackTrace (f ≫ g) - T.normStackTrace f ≫ T.normStackTrace g =
      T.coev.hom ≫ (f ▷ T.dual) ≫ (𝟙 (B ⊗ T.dual) - T.coev.inv ≫ T.coev.hom) ≫
        (g ▷ T.dual) ≫ T.coev.inv := by
    simp only [normStackTrace, comp_whiskerRight, Preadditive.sub_comp, Preadditive.comp_sub,
      Category.id_comp, Category.assoc]
  rw [heq]
  exact J.comp_mem_left _ (J.comp_mem_left _ (J.comp_mem_right _
    (J.sub_symm T.coev.inv_hom_id)))

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Eckmann–Hilton commutativity on `𝟙_ C ⟶ 𝟙_ C`. -/
private theorem unit_end_comm (a b : 𝟙_ C ⟶ 𝟙_ C) : a ≫ b = b ≫ a := by
  calc
    a ≫ b = (ρ_ (𝟙_ C)).inv ≫ (a ▷ 𝟙_ C) ≫ (𝟙_ C ◁ b) ≫ (λ_ (𝟙_ C)).hom := by
      rw [← rightUnitor_inv_naturality_assoc, ← unitors_inv_equal,
        ← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    _ = (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ b) ≫ (a ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
      rw [← Category.assoc (a ▷ 𝟙_ C), ← whisker_exchange, Category.assoc]
    _ = b ≫ a := by
      rw [← unitors_inv_equal, ← leftUnitor_inv_naturality_assoc,
        unitors_inv_equal, ← rightUnitor_inv_naturality_assoc,
        unitors_equal, Iso.inv_hom_id, Category.comp_id]

/-- On a `TensorInvertible` object, `traceLoop ≫ stackTrace (f ≫ g)` agrees with
`stackTrace f ≫ stackTrace g` modulo `J` (F l.2828–2848). -/
theorem traceLoop_comp_stackTrace_comp_mod {B : C} (T : TensorInvertible J B) (f g : B ⟶ B) :
    J.mem (T.traceLoop ≫ T.stackTrace (f ≫ g) - T.stackTrace f ≫ T.stackTrace g) := by
  have hnorm (u : B ⟶ B) : J.mem (T.stackTrace u - T.normStackTrace u ≫ T.traceLoop) := by
    have heq : T.stackTrace u - T.normStackTrace u ≫ T.traceLoop =
        T.coev.hom ≫ (u ▷ T.dual) ≫ (𝟙 (B ⊗ T.dual) - T.coev.inv ≫ T.coev.hom) ≫ T.ev.hom := by
      simp only [stackTrace, normStackTrace, traceLoop, Preadditive.sub_comp, Preadditive.comp_sub,
        Category.id_comp, Category.assoc]
    rw [heq]
    exact J.comp_mem_left _ (J.comp_mem_left _ (J.comp_mem_right _ (J.sub_symm T.coev.inv_hom_id)))
  have hL : J.mem (T.traceLoop ≫ T.stackTrace (f ≫ g) -
      T.traceLoop ≫ (T.normStackTrace f ≫ T.normStackTrace g) ≫ T.traceLoop) := by
    refine J.sub_trans
      (by simpa only [Preadditive.comp_sub] using J.comp_mem_left T.traceLoop (hnorm (f ≫ g))) ?_
    have heq : T.traceLoop ≫ T.normStackTrace (f ≫ g) ≫ T.traceLoop -
        T.traceLoop ≫ (T.normStackTrace f ≫ T.normStackTrace g) ≫ T.traceLoop =
        T.traceLoop ≫ (T.normStackTrace (f ≫ g) -
          T.normStackTrace f ≫ T.normStackTrace g) ≫ T.traceLoop := by
      simp only [Preadditive.sub_comp, Preadditive.comp_sub]
    rw [heq]
    exact J.comp_mem_left _ (J.comp_mem_right _ (T.normStackTrace_comp_mod f g))
  have hR : J.mem (T.stackTrace f ≫ T.stackTrace g -
      (T.normStackTrace f ≫ T.traceLoop) ≫ (T.normStackTrace g ≫ T.traceLoop)) :=
    J.comp_sub_comp (hnorm f) (hnorm g)
  have heqMid : T.traceLoop ≫ (T.normStackTrace f ≫ T.normStackTrace g) ≫ T.traceLoop =
      (T.normStackTrace f ≫ T.traceLoop) ≫ (T.normStackTrace g ≫ T.traceLoop) := by
    simp only [← Category.assoc, unit_end_comm T.traceLoop (T.normStackTrace f)]
  rw [heqMid] at hL
  exact J.sub_trans hL (J.sub_symm hR)

/-- Adjunction mate `h^* : B₂^* ⟶ B₁^*` of a morphism `h : B₁ ⟶ B₂` (F l.2828–2848). -/
def mate {B₁ B₂ : C} (T₁ : TensorInvertible J B₁) (T₂ : TensorInvertible J B₂)
    (h : B₁ ⟶ B₂) : T₂.dual ⟶ T₁.dual :=
  (ρ_ T₂.dual).inv ≫ (T₂.dual ◁ T₁.coev.hom) ≫ (α_ T₂.dual B₁ T₁.dual).inv ≫
    (((T₂.dual ◁ h) ≫ T₂.evL.hom) ▷ T₁.dual) ≫ (λ_ T₁.dual).hom

/-- The adjunction mate of `𝟙 B` equals `𝟙 B^*` modulo `J`, via the right zigzag identity. -/
theorem mate_id_mem {B : C} (T : TensorInvertible J B) :
    J.mem (T.mate T (𝟙 B) - 𝟙 T.dual) := by
  simpa [mate] using T.zigzagRight_mem

/-- Exact interchange of two coevaluations in a monoidal category. -/
private theorem coev_interchange {B₁ B₂ : C} (T₁ : TensorInvertible J B₁)
    (T₂ : TensorInvertible J B₂) :
    T₂.coev.hom ≫ (B₂ ◁ (ρ_ T₂.dual).inv) ≫ (B₂ ◁ (T₂.dual ◁ T₁.coev.hom)) =
      T₁.coev.hom ≫ (λ_ (B₁ ⊗ T₁.dual)).inv ≫ (T₂.coev.hom ▷ (B₁ ⊗ T₁.dual)) ≫
        (α_ B₂ T₂.dual (B₁ ⊗ T₁.dual)).hom := by
  have hstep : T₂.coev.hom ≫ (ρ_ (B₂ ⊗ T₂.dual)).inv ≫ ((B₂ ⊗ T₂.dual) ◁ T₁.coev.hom) =
      T₁.coev.hom ≫ (λ_ (B₁ ⊗ T₁.dual)).inv ≫ (T₂.coev.hom ▷ (B₁ ⊗ T₁.dual)) := by
    calc
      T₂.coev.hom ≫ (ρ_ (B₂ ⊗ T₂.dual)).inv ≫ ((B₂ ⊗ T₂.dual) ◁ T₁.coev.hom)
        = (ρ_ (𝟙_ C)).inv ≫ (T₂.coev.hom ▷ 𝟙_ C) ≫ ((B₂ ⊗ T₂.dual) ◁ T₁.coev.hom) := by
          rw [rightUnitor_inv_naturality_assoc]
      _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ T₁.coev.hom) ≫ (T₂.coev.hom ▷ (B₁ ⊗ T₁.dual)) := by
          rw [unitors_inv_equal, ← whisker_exchange]
      _ = T₁.coev.hom ≫ (λ_ (B₁ ⊗ T₁.dual)).inv ≫ (T₂.coev.hom ▷ (B₁ ⊗ T₁.dual)) := by
          rw [leftUnitor_inv_naturality_assoc]
  have hcoh : (B₂ ◁ (ρ_ T₂.dual).inv) ≫ (B₂ ◁ (T₂.dual ◁ T₁.coev.hom)) =
      (ρ_ (B₂ ⊗ T₂.dual)).inv ≫ ((B₂ ⊗ T₂.dual) ◁ T₁.coev.hom) ≫
        (α_ B₂ T₂.dual (B₁ ⊗ T₁.dual)).hom := by
    have hrho : B₂ ◁ (ρ_ T₂.dual).inv =
        (ρ_ (B₂ ⊗ T₂.dual)).inv ≫ (α_ B₂ T₂.dual (𝟙_ C)).hom := by monoidal
    rw [hrho, Category.assoc, associator_naturality_right]
  rw [hcoh, ← Category.assoc, ← Category.assoc, Category.assoc T₂.coev.hom, hstep]
  simp only [Category.assoc]

/-- Exact monoidal identity for sliding a morphism `h : B₁ ⟶ B₂` across `coev` onto its mate,
picking up the left zigzag on `B₂`. -/
private theorem coev_slide_eq {B₁ B₂ : C} (T₁ : TensorInvertible J B₁)
    (T₂ : TensorInvertible J B₂) (h : B₁ ⟶ B₂) :
    T₂.coev.hom ≫ (B₂ ◁ T₁.mate T₂ h) =
      T₁.coev.hom ≫ (h ▷ T₁.dual) ≫
        (((λ_ B₂).inv ≫ (T₂.coev.hom ▷ B₂) ≫ (α_ B₂ T₂.dual B₂).hom ≫
          (B₂ ◁ T₂.evL.hom) ≫ (ρ_ B₂).hom) ▷ T₁.dual) := by
  have hmid :
      (λ_ (B₁ ⊗ T₁.dual)).inv ≫ (T₂.coev.hom ▷ (B₁ ⊗ T₁.dual)) ≫
        (α_ B₂ T₂.dual (B₁ ⊗ T₁.dual)).hom ≫ (B₂ ◁ (α_ T₂.dual B₁ T₁.dual).inv) ≫
        (B₂ ◁ ((T₂.dual ◁ h) ▷ T₁.dual)) ≫ (B₂ ◁ (T₂.evL.hom ▷ T₁.dual)) ≫
        (B₂ ◁ (λ_ T₁.dual).hom) =
      (h ▷ T₁.dual) ≫ ((λ_ B₂).inv ▷ T₁.dual) ≫ ((T₂.coev.hom ▷ B₂) ▷ T₁.dual) ≫
        ((α_ B₂ T₂.dual B₂).hom ▷ T₁.dual) ≫ ((B₂ ◁ T₂.evL.hom) ▷ T₁.dual) ≫
        ((ρ_ B₂).hom ▷ T₁.dual) := by
    have hstep1 :
        (λ_ (B₁ ⊗ T₁.dual)).inv ≫ (T₂.coev.hom ▷ (B₁ ⊗ T₁.dual)) ≫
          (α_ B₂ T₂.dual (B₁ ⊗ T₁.dual)).hom ≫ (B₂ ◁ (α_ T₂.dual B₁ T₁.dual).inv) =
        ((λ_ B₁).inv ▷ T₁.dual) ≫ ((T₂.coev.hom ▷ B₁) ▷ T₁.dual) ≫
          ((α_ B₂ T₂.dual B₁).hom ▷ T₁.dual) ≫ (α_ B₂ (T₂.dual ⊗ B₁) T₁.dual).hom := by
      calc
        (λ_ (B₁ ⊗ T₁.dual)).inv ≫ (T₂.coev.hom ▷ (B₁ ⊗ T₁.dual)) ≫
            (α_ B₂ T₂.dual (B₁ ⊗ T₁.dual)).hom ≫ (B₂ ◁ (α_ T₂.dual B₁ T₁.dual).inv)
          = ((λ_ B₁).inv ▷ T₁.dual) ≫ ((α_ (𝟙_ C) B₁ T₁.dual).hom ≫
              (T₂.coev.hom ▷ (B₁ ⊗ T₁.dual))) ≫
              (α_ B₂ T₂.dual (B₁ ⊗ T₁.dual)).hom ≫ (B₂ ◁ (α_ T₂.dual B₁ T₁.dual).inv) := by
            simp only [Category.assoc]
            rw [← Category.assoc ((λ_ B₁).inv ▷ T₁.dual)]
            have hlam : (λ_ (B₁ ⊗ T₁.dual)).inv =
                ((λ_ B₁).inv ▷ T₁.dual) ≫ (α_ (𝟙_ C) B₁ T₁.dual).hom := by monoidal
            rw [hlam, Category.assoc]
        _ = ((λ_ B₁).inv ▷ T₁.dual) ≫ ((T₂.coev.hom ▷ B₁) ▷ T₁.dual) ≫
              ((α_ (B₂ ⊗ T₂.dual) B₁ T₁.dual).hom ≫ (α_ B₂ T₂.dual (B₁ ⊗ T₁.dual)).hom ≫
              (B₂ ◁ (α_ T₂.dual B₁ T₁.dual).inv)) := by
            rw [← associator_naturality_left]
            simp only [Category.assoc]
        _ = ((λ_ B₁).inv ▷ T₁.dual) ≫ ((T₂.coev.hom ▷ B₁) ▷ T₁.dual) ≫
              ((α_ B₂ T₂.dual B₁).hom ▷ T₁.dual) ≫ (α_ B₂ (T₂.dual ⊗ B₁) T₁.dual).hom := by
            have hpent : (α_ (B₂ ⊗ T₂.dual) B₁ T₁.dual).hom ≫
                (α_ B₂ T₂.dual (B₁ ⊗ T₁.dual)).hom ≫ (B₂ ◁ (α_ T₂.dual B₁ T₁.dual).inv) =
                ((α_ B₂ T₂.dual B₁).hom ▷ T₁.dual) ≫ (α_ B₂ (T₂.dual ⊗ B₁) T₁.dual).hom := by
              monoidal
            rw [hpent]
    have hstep2 :
        (α_ B₂ (T₂.dual ⊗ B₁) T₁.dual).hom ≫ (B₂ ◁ ((T₂.dual ◁ h) ▷ T₁.dual)) ≫
          (B₂ ◁ (T₂.evL.hom ▷ T₁.dual)) ≫ (B₂ ◁ (λ_ T₁.dual).hom) =
        ((B₂ ◁ (T₂.dual ◁ h)) ▷ T₁.dual) ≫ ((B₂ ◁ T₂.evL.hom) ▷ T₁.dual) ≫
          ((ρ_ B₂).hom ▷ T₁.dual) := by
      rw [← associator_naturality_middle_assoc, ← associator_naturality_middle_assoc]
      congr 2
      monoidal
    have hnat : ((λ_ B₁).inv ▷ T₁.dual) ≫ ((T₂.coev.hom ▷ B₁) ▷ T₁.dual) ≫
        ((α_ B₂ T₂.dual B₁).hom ▷ T₁.dual) ≫ ((B₂ ◁ (T₂.dual ◁ h)) ▷ T₁.dual) =
        (h ▷ T₁.dual) ≫ ((λ_ B₂).inv ▷ T₁.dual) ≫ ((T₂.coev.hom ▷ B₂) ▷ T₁.dual) ≫
          ((α_ B₂ T₂.dual B₂).hom ▷ T₁.dual) := by
      simp only [← comp_whiskerRight]
      congr 1
      calc
        (λ_ B₁).inv ≫ (T₂.coev.hom ▷ B₁) ≫ (α_ B₂ T₂.dual B₁).hom ≫
            (B₂ ◁ (T₂.dual ◁ h))
          = (λ_ B₁).inv ≫ (T₂.coev.hom ▷ B₁) ≫ ((B₂ ⊗ T₂.dual) ◁ h) ≫
              (α_ B₂ T₂.dual B₂).hom := by
            simp only [associator_naturality_right]
        _ = (λ_ B₁).inv ≫ (𝟙_ C ◁ h) ≫ (T₂.coev.hom ▷ B₂) ≫ (α_ B₂ T₂.dual B₂).hom := by
            rw [← Category.assoc (T₂.coev.hom ▷ B₁), ← whisker_exchange, Category.assoc]
        _ = h ≫ (λ_ B₂).inv ≫ (T₂.coev.hom ▷ B₂) ≫ (α_ B₂ T₂.dual B₂).hom := by
            simp only [leftUnitor_inv_naturality_assoc]
    calc
      (λ_ (B₁ ⊗ T₁.dual)).inv ≫ (T₂.coev.hom ▷ (B₁ ⊗ T₁.dual)) ≫
          (α_ B₂ T₂.dual (B₁ ⊗ T₁.dual)).hom ≫ (B₂ ◁ (α_ T₂.dual B₁ T₁.dual).inv) ≫
          (B₂ ◁ ((T₂.dual ◁ h) ▷ T₁.dual)) ≫ (B₂ ◁ (T₂.evL.hom ▷ T₁.dual)) ≫
          (B₂ ◁ (λ_ T₁.dual).hom)
        = (((λ_ B₁).inv ▷ T₁.dual) ≫ ((T₂.coev.hom ▷ B₁) ▷ T₁.dual) ≫
            ((α_ B₂ T₂.dual B₁).hom ▷ T₁.dual)) ≫
            ((α_ B₂ (T₂.dual ⊗ B₁) T₁.dual).hom ≫ (B₂ ◁ ((T₂.dual ◁ h) ▷ T₁.dual)) ≫
            (B₂ ◁ (T₂.evL.hom ▷ T₁.dual)) ≫ (B₂ ◁ (λ_ T₁.dual).hom)) := by
          have := congrArg (· ≫ (B₂ ◁ ((T₂.dual ◁ h) ▷ T₁.dual)) ≫
            (B₂ ◁ (T₂.evL.hom ▷ T₁.dual)) ≫ (B₂ ◁ (λ_ T₁.dual).hom)) hstep1
          simpa only [Category.assoc] using this
      _ = (((λ_ B₁).inv ▷ T₁.dual) ≫ ((T₂.coev.hom ▷ B₁) ▷ T₁.dual) ≫
            ((α_ B₂ T₂.dual B₁).hom ▷ T₁.dual) ≫ ((B₂ ◁ (T₂.dual ◁ h)) ▷ T₁.dual)) ≫
            ((B₂ ◁ T₂.evL.hom) ▷ T₁.dual) ≫ ((ρ_ B₂).hom ▷ T₁.dual) := by
          rw [hstep2]
          simp only [Category.assoc]
      _ = (h ▷ T₁.dual) ≫ ((λ_ B₂).inv ▷ T₁.dual) ≫ ((T₂.coev.hom ▷ B₂) ▷ T₁.dual) ≫
            ((α_ B₂ T₂.dual B₂).hom ▷ T₁.dual) ≫ ((B₂ ◁ T₂.evL.hom) ▷ T₁.dual) ≫
            ((ρ_ B₂).hom ▷ T₁.dual) := by
          rw [hnat]
          simp only [Category.assoc]
  calc
    T₂.coev.hom ≫ (B₂ ◁ T₁.mate T₂ h)
      = (T₂.coev.hom ≫ (B₂ ◁ (ρ_ T₂.dual).inv) ≫ (B₂ ◁ (T₂.dual ◁ T₁.coev.hom))) ≫
          (B₂ ◁ (α_ T₂.dual B₁ T₁.dual).inv) ≫ (B₂ ◁ ((T₂.dual ◁ h) ▷ T₁.dual)) ≫
          (B₂ ◁ (T₂.evL.hom ▷ T₁.dual)) ≫ (B₂ ◁ (λ_ T₁.dual).hom) := by
        simp only [mate, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = T₁.coev.hom ≫ ((λ_ (B₁ ⊗ T₁.dual)).inv ≫ (T₂.coev.hom ▷ (B₁ ⊗ T₁.dual)) ≫
          (α_ B₂ T₂.dual (B₁ ⊗ T₁.dual)).hom ≫ (B₂ ◁ (α_ T₂.dual B₁ T₁.dual).inv) ≫
          (B₂ ◁ ((T₂.dual ◁ h) ▷ T₁.dual)) ≫ (B₂ ◁ (T₂.evL.hom ▷ T₁.dual)) ≫
          (B₂ ◁ (λ_ T₁.dual).hom)) := by
        rw [coev_interchange T₁ T₂]
        simp only [Category.assoc]
    _ = T₁.coev.hom ≫ (h ▷ T₁.dual) ≫
          (((λ_ B₂).inv ≫ (T₂.coev.hom ▷ B₂) ≫ (α_ B₂ T₂.dual B₂).hom ≫
            (B₂ ◁ T₂.evL.hom) ≫ (ρ_ B₂).hom) ▷ T₁.dual) := by
        rw [hmid]
        simp only [comp_whiskerRight]

/-- Sliding a morphism `h : B₁ ⟶ B₂` across `coev` onto its adjunction mate holds modulo `J`,
directly consuming the left zigzag identity (F l.2828–2848). -/
theorem coev_slide_mem {B₁ B₂ : C} (T₁ : TensorInvertible J B₁) (T₂ : TensorInvertible J B₂)
    (h : B₁ ⟶ B₂) :
    J.mem (T₂.coev.hom ≫ (B₂ ◁ T₁.mate T₂ h) - T₁.coev.hom ≫ (h ▷ T₁.dual)) := by
  rw [coev_slide_eq T₁ T₂ h]
  have heq : T₁.coev.hom ≫ (h ▷ T₁.dual) ≫
        (((λ_ B₂).inv ≫ (T₂.coev.hom ▷ B₂) ≫ (α_ B₂ T₂.dual B₂).hom ≫
          (B₂ ◁ T₂.evL.hom) ≫ (ρ_ B₂).hom) ▷ T₁.dual) -
      T₁.coev.hom ≫ (h ▷ T₁.dual) =
      T₁.coev.hom ≫ (h ▷ T₁.dual) ≫
        ((((λ_ B₂).inv ≫ (T₂.coev.hom ▷ B₂) ≫ (α_ B₂ T₂.dual B₂).hom ≫
          (B₂ ◁ T₂.evL.hom) ≫ (ρ_ B₂).hom) - 𝟙 B₂) ▷ T₁.dual) := by
    rw [MonoidalIdeal.whiskerRight_sub_eq, id_whiskerRight,
      Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id]
  rw [heq]
  exact J.comp_mem_left _ (J.comp_mem_left _ (J.whiskerRight_mem T₁.dual T₂.zigzagLeft_mem))

/-- Tensor-product coevaluation for `B₁ ⊗ B₂` with dual `B₂^* ⊗ B₁^*`. -/
def tensorCoev {B₁ B₂ : C} (T₁ : TensorInvertible J B₁) (T₂ : TensorInvertible J B₂) :
    ModIso J (𝟙_ C) ((B₁ ⊗ B₂) ⊗ (T₂.dual ⊗ T₁.dual)) :=
  T₁.coev.trans
    ((ModIso.ofIso (ρ_ B₁).symm).whiskerRight T₁.dual |>.trans
      (((T₂.coev.whiskerLeft B₁).whiskerRight T₁.dual).trans
        (((ModIso.ofIso (α_ B₁ B₂ T₂.dual).symm).whiskerRight T₁.dual).trans
          (ModIso.ofIso (α_ (B₁ ⊗ B₂) T₂.dual T₁.dual)))))

/-- Tensor-product trace evaluation for `B₁ ⊗ B₂` with dual `B₂^* ⊗ B₁^*`. -/
def tensorEv {B₁ B₂ : C} (T₁ : TensorInvertible J B₁) (T₂ : TensorInvertible J B₂) :
    ModIso J ((B₁ ⊗ B₂) ⊗ (T₂.dual ⊗ T₁.dual)) (𝟙_ C) :=
  (ModIso.ofIso (α_ (B₁ ⊗ B₂) T₂.dual T₁.dual).symm).trans
    (((ModIso.ofIso (α_ B₁ B₂ T₂.dual)).whiskerRight T₁.dual).trans
      (((T₂.ev.whiskerLeft B₁).whiskerRight T₁.dual).trans
        (((ModIso.ofIso (ρ_ B₁)).whiskerRight T₁.dual).trans T₁.ev)))

/-- Tensor-product left evaluation for `(B₂^* ⊗ B₁^*) ⊗ (B₁ ⊗ B₂) ⟶ 𝟙_ C`. -/
def tensorEvL {B₁ B₂ : C} (T₁ : TensorInvertible J B₁) (T₂ : TensorInvertible J B₂) :
    ModIso J ((T₂.dual ⊗ T₁.dual) ⊗ (B₁ ⊗ B₂)) (𝟙_ C) :=
  (ModIso.ofIso (α_ T₂.dual T₁.dual (B₁ ⊗ B₂))).trans
    (((ModIso.ofIso (α_ T₁.dual B₁ B₂).symm).whiskerLeft T₂.dual).trans
      (((T₁.evL.whiskerRight B₂).whiskerLeft T₂.dual).trans
        (((ModIso.ofIso (λ_ B₂)).whiskerLeft T₂.dual).trans T₂.evL)))

/-- Helper for `tensor_zigzagLeft_eq`: pushes `B₁ ◁ c₂` across the `T₁.dual ⊗ B₁` contraction. -/
private theorem tensor_zigzagLeft_push {B₁ B₂ : C} (T₁ : TensorInvertible J B₁)
    (T₂ : TensorInvertible J B₂) :
    (((B₁ ◁ T₂.coev.hom) ▷ T₁.dual) ▷ (B₁ ⊗ B₂)) ≫
      (((α_ B₁ B₂ T₂.dual).inv ▷ T₁.dual) ▷ (B₁ ⊗ B₂)) ≫
      ((α_ (B₁ ⊗ B₂) T₂.dual T₁.dual).hom ▷ (B₁ ⊗ B₂)) ≫
      (α_ (B₁ ⊗ B₂) (T₂.dual ⊗ T₁.dual) (B₁ ⊗ B₂)).hom ≫
      ((B₁ ⊗ B₂) ◁ (α_ T₂.dual T₁.dual (B₁ ⊗ B₂)).hom) ≫
      ((B₁ ⊗ B₂) ◁ (T₂.dual ◁ (α_ T₁.dual B₁ B₂).inv)) ≫
      ((B₁ ⊗ B₂) ◁ (T₂.dual ◁ (T₁.evL.hom ▷ B₂))) ≫
      ((B₁ ⊗ B₂) ◁ (T₂.dual ◁ (λ_ B₂).hom)) ≫
      ((B₁ ⊗ B₂) ◁ T₂.evL.hom) ≫ (ρ_ (B₁ ⊗ B₂)).hom =
    (α_ (B₁ ⊗ 𝟙_ C) T₁.dual (B₁ ⊗ B₂)).hom ≫
      ((B₁ ⊗ 𝟙_ C) ◁ (α_ T₁.dual B₁ B₂).inv) ≫
      ((B₁ ⊗ 𝟙_ C) ◁ (T₁.evL.hom ▷ B₂)) ≫
      ((B₁ ⊗ 𝟙_ C) ◁ (λ_ B₂).hom) ≫
      ((B₁ ◁ T₂.coev.hom) ▷ B₂) ≫
      (α_ B₁ (B₂ ⊗ T₂.dual) B₂).hom ≫
      (B₁ ◁ (α_ B₂ T₂.dual B₂).hom) ≫
      (B₁ ◁ (B₂ ◁ T₂.evL.hom)) ≫ (B₁ ◁ (ρ_ B₂).hom) := by
  let c₂ := T₂.coev.hom
  let e₁ := T₁.evL.hom
  let e₂ := T₂.evL.hom
  have hcoh1 :
      (((α_ B₁ B₂ T₂.dual).inv ▷ T₁.dual) ▷ (B₁ ⊗ B₂)) ≫
      ((α_ (B₁ ⊗ B₂) T₂.dual T₁.dual).hom ▷ (B₁ ⊗ B₂)) ≫
      (α_ (B₁ ⊗ B₂) (T₂.dual ⊗ T₁.dual) (B₁ ⊗ B₂)).hom ≫
      ((B₁ ⊗ B₂) ◁ (α_ T₂.dual T₁.dual (B₁ ⊗ B₂)).hom) ≫
      ((B₁ ⊗ B₂) ◁ (T₂.dual ◁ (α_ T₁.dual B₁ B₂).inv)) =
      (α_ (B₁ ⊗ (B₂ ⊗ T₂.dual)) T₁.dual (B₁ ⊗ B₂)).hom ≫
      ((B₁ ⊗ (B₂ ⊗ T₂.dual)) ◁ (α_ T₁.dual B₁ B₂).inv) ≫
      ((α_ B₁ B₂ T₂.dual).inv ▷ ((T₁.dual ⊗ B₁) ⊗ B₂)) ≫
      (α_ (B₁ ⊗ B₂) T₂.dual ((T₁.dual ⊗ B₁) ⊗ B₂)).hom := by monoidal
  have hcoh1' := congrArg (· ≫ ((B₁ ⊗ B₂) ◁ (T₂.dual ◁ (e₁ ▷ B₂))) ≫
    ((B₁ ⊗ B₂) ◁ (T₂.dual ◁ (λ_ B₂).hom)) ≫ ((B₁ ⊗ B₂) ◁ e₂) ≫ (ρ_ (B₁ ⊗ B₂)).hom) hcoh1
  simp only [Category.assoc] at hcoh1'
  rw [hcoh1', associator_naturality_left_assoc]
  congr 1
  rw [← whisker_exchange_assoc]
  congr 1
  have hmid :
      (α_ (B₁ ⊗ B₂) T₂.dual ((T₁.dual ⊗ B₁) ⊗ B₂)).hom ≫
      ((B₁ ⊗ B₂) ◁ (T₂.dual ◁ (e₁ ▷ B₂))) ≫
      ((B₁ ⊗ B₂) ◁ (T₂.dual ◁ (λ_ B₂).hom)) =
      (((B₁ ⊗ B₂) ⊗ T₂.dual) ◁ (e₁ ▷ B₂)) ≫
      (((B₁ ⊗ B₂) ⊗ T₂.dual) ◁ (λ_ B₂).hom) ≫
      (α_ (B₁ ⊗ B₂) T₂.dual B₂).hom := by
    rw [← associator_naturality_right_assoc, ← associator_naturality_right]
  have hmid' := congrArg (· ≫ ((B₁ ⊗ B₂) ◁ e₂) ≫ (ρ_ (B₁ ⊗ B₂)).hom) hmid
  simp only [Category.assoc] at hmid'
  rw [hmid', ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc]
  congr 3
  have hcoh2 :
      ((α_ B₁ B₂ T₂.dual).inv ▷ B₂) ≫ (α_ (B₁ ⊗ B₂) T₂.dual B₂).hom =
      (α_ B₁ (B₂ ⊗ T₂.dual) B₂).hom ≫ (B₁ ◁ (α_ B₂ T₂.dual B₂).hom) ≫
        (α_ B₁ B₂ (T₂.dual ⊗ B₂)).inv := by monoidal
  have hcoh2' := congrArg (· ≫ ((B₁ ⊗ B₂) ◁ e₂) ≫ (ρ_ (B₁ ⊗ B₂)).hom) hcoh2
  simp only [Category.assoc] at hcoh2'
  rw [hcoh2', ← associator_inv_naturality_right_assoc]
  congr 3
  monoidal

/-- Helper for `tensor_zigzagLeft_eq`: collapses the `B₁` zigzag factor on the left. -/
private theorem tensor_zigzagLeft_head {B₁ B₂ : C} (T₁ : TensorInvertible J B₁)
    (T₂ : TensorInvertible J B₂) :
    (λ_ (B₁ ⊗ B₂)).inv ≫ (T₁.coev.hom ▷ (B₁ ⊗ B₂)) ≫
      (((ρ_ B₁).inv ▷ T₁.dual) ▷ (B₁ ⊗ B₂)) ≫
      (α_ (B₁ ⊗ 𝟙_ C) T₁.dual (B₁ ⊗ B₂)).hom ≫
      ((B₁ ⊗ 𝟙_ C) ◁ (α_ T₁.dual B₁ B₂).inv) ≫
      ((B₁ ⊗ 𝟙_ C) ◁ (T₁.evL.hom ▷ B₂)) ≫
      ((B₁ ⊗ 𝟙_ C) ◁ (λ_ B₂).hom) ≫
      ((B₁ ◁ T₂.coev.hom) ▷ B₂) =
    ((λ_ B₁).inv ▷ B₂) ≫ ((T₁.coev.hom ▷ B₁) ▷ B₂) ≫ ((α_ B₁ T₁.dual B₁).hom ▷ B₂) ≫
      ((B₁ ◁ T₁.evL.hom) ▷ B₂) ≫ ((ρ_ B₁).hom ▷ B₂) ≫
      (B₁ ◁ (λ_ B₂).inv) ≫ (B₁ ◁ (T₂.coev.hom ▷ B₂)) ≫ (α_ B₁ (B₂ ⊗ T₂.dual) B₂).inv := by
  let c₁ := T₁.coev.hom
  let c₂ := T₂.coev.hom
  let e₁ := T₁.evL.hom
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc]
  have hlam : (λ_ (B₁ ⊗ B₂)).inv = ((λ_ B₁).inv ▷ B₂) ≫ (α_ (𝟙_ C) B₁ B₂).hom := by monoidal
  rw [hlam, Category.assoc, ← associator_naturality_left_assoc]
  congr 2
  have hcoh :
      (α_ (B₁ ⊗ T₁.dual) B₁ B₂).hom ≫ (α_ B₁ T₁.dual (B₁ ⊗ B₂)).hom ≫
      (B₁ ◁ (α_ T₁.dual B₁ B₂).inv) =
      ((α_ B₁ T₁.dual B₁).hom ▷ B₂) ≫ (α_ B₁ (T₁.dual ⊗ B₁) B₂).hom := by monoidal
  have hcoh' := congrArg (· ≫ (B₁ ◁ (e₁ ▷ B₂)) ≫ (B₁ ◁ (λ_ B₂).hom) ≫
    ((ρ_ B₁).inv ▷ B₂) ≫ ((B₁ ◁ c₂) ▷ B₂)) hcoh
  simp only [Category.assoc] at hcoh'
  rw [hcoh', ← associator_naturality_middle_assoc]
  congr 2
  have htri : (α_ B₁ (𝟙_ C) B₂).hom ≫ (B₁ ◁ (λ_ B₂).hom) ≫ ((ρ_ B₁).inv ▷ B₂) =
      ((ρ_ B₁).hom ▷ B₂) ≫ (B₁ ◁ (λ_ B₂).inv) ≫ (α_ B₁ (𝟙_ C) B₂).inv := by monoidal
  have htri' := congrArg (· ≫ ((B₁ ◁ c₂) ▷ B₂)) htri
  simp only [Category.assoc] at htri'
  rw [htri', ← associator_inv_naturality_middle]

/-- Exact monoidal identity: the left zigzag of `B₁ ⊗ B₂` equals the tensor product of the
left zigzags of `B₁` and `B₂`. -/
private theorem tensor_zigzagLeft_eq {B₁ B₂ : C} (T₁ : TensorInvertible J B₁)
    (T₂ : TensorInvertible J B₂) :
    (λ_ (B₁ ⊗ B₂)).inv ≫ ((tensorCoev T₁ T₂).hom ▷ (B₁ ⊗ B₂)) ≫
      (α_ (B₁ ⊗ B₂) (T₂.dual ⊗ T₁.dual) (B₁ ⊗ B₂)).hom ≫
      ((B₁ ⊗ B₂) ◁ (tensorEvL T₁ T₂).hom) ≫ (ρ_ (B₁ ⊗ B₂)).hom =
      ((λ_ B₁).inv ≫ (T₁.coev.hom ▷ B₁) ≫ (α_ B₁ T₁.dual B₁).hom ≫
        (B₁ ◁ T₁.evL.hom) ≫ (ρ_ B₁).hom) ⊗ₘ
      ((λ_ B₂).inv ≫ (T₂.coev.hom ▷ B₂) ≫ (α_ B₂ T₂.dual B₂).hom ≫
        (B₂ ◁ T₂.evL.hom) ≫ (ρ_ B₂).hom) := by
  dsimp only [tensorCoev, tensorEvL, ModIso.trans, ModIso.ofIso, ModIso.whiskerLeft,
    ModIso.whiskerRight, Iso.symm_hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [tensor_zigzagLeft_push T₁ T₂]
  have hhead := congrArg (· ≫ (α_ B₁ (B₂ ⊗ T₂.dual) B₂).hom ≫
    (B₁ ◁ (α_ B₂ T₂.dual B₂).hom) ≫ (B₁ ◁ (B₂ ◁ T₂.evL.hom)) ≫ (B₁ ◁ (ρ_ B₂).hom))
    (tensor_zigzagLeft_head T₁ T₂)
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at hhead
  rw [hhead, MonoidalCategory.tensorHom_def]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]

/-- Helper for `tensor_zigzagRight_eq`: pushes `c₂` across the `T₁.dual ⊗ B₁` contraction. -/
private theorem tensor_zigzagRight_push {B₁ B₂ : C} (T₁ : TensorInvertible J B₁)
    (T₂ : TensorInvertible J B₂) :
    ((T₂.dual ⊗ T₁.dual) ◁ ((B₁ ◁ T₂.coev.hom) ▷ T₁.dual)) ≫
      ((T₂.dual ⊗ T₁.dual) ◁ ((α_ B₁ B₂ T₂.dual).inv ▷ T₁.dual)) ≫
      ((T₂.dual ⊗ T₁.dual) ◁ (α_ (B₁ ⊗ B₂) T₂.dual T₁.dual).hom) ≫
      (α_ (T₂.dual ⊗ T₁.dual) (B₁ ⊗ B₂) (T₂.dual ⊗ T₁.dual)).inv ≫
      ((α_ T₂.dual T₁.dual (B₁ ⊗ B₂)).hom ▷ (T₂.dual ⊗ T₁.dual)) ≫
      ((T₂.dual ◁ (α_ T₁.dual B₁ B₂).inv) ▷ (T₂.dual ⊗ T₁.dual)) ≫
      ((T₂.dual ◁ (T₁.evL.hom ▷ B₂)) ▷ (T₂.dual ⊗ T₁.dual)) ≫
      ((T₂.dual ◁ (λ_ B₂).hom) ▷ (T₂.dual ⊗ T₁.dual)) ≫
      (T₂.evL.hom ▷ (T₂.dual ⊗ T₁.dual)) ≫ (λ_ (T₂.dual ⊗ T₁.dual)).hom =
    (α_ (T₂.dual ⊗ T₁.dual) (B₁ ⊗ 𝟙_ C) T₁.dual).inv ≫
      ((α_ T₂.dual T₁.dual (B₁ ⊗ 𝟙_ C)).hom ▷ T₁.dual) ≫
      ((T₂.dual ◁ (α_ T₁.dual B₁ (𝟙_ C)).inv) ▷ T₁.dual) ≫
      ((T₂.dual ◁ (T₁.evL.hom ▷ 𝟙_ C)) ▷ T₁.dual) ≫
      ((T₂.dual ◁ (λ_ (𝟙_ C)).hom) ▷ T₁.dual) ≫
      ((T₂.dual ◁ T₂.coev.hom) ▷ T₁.dual) ≫
      ((α_ T₂.dual B₂ T₂.dual).inv ▷ T₁.dual) ≫
      ((T₂.evL.hom ▷ T₂.dual) ▷ T₁.dual) ≫
      ((λ_ T₂.dual).hom ▷ T₁.dual) := by
  let c₂ := T₂.coev.hom
  let e₁ := T₁.evL.hom
  let e₂ := T₂.evL.hom
  have hcoh1 :
      ((T₂.dual ⊗ T₁.dual) ◁ ((α_ B₁ B₂ T₂.dual).inv ▷ T₁.dual)) ≫
      ((T₂.dual ⊗ T₁.dual) ◁ (α_ (B₁ ⊗ B₂) T₂.dual T₁.dual).hom) ≫
      (α_ (T₂.dual ⊗ T₁.dual) (B₁ ⊗ B₂) (T₂.dual ⊗ T₁.dual)).inv ≫
      ((α_ T₂.dual T₁.dual (B₁ ⊗ B₂)).hom ▷ (T₂.dual ⊗ T₁.dual)) ≫
      ((T₂.dual ◁ (α_ T₁.dual B₁ B₂).inv) ▷ (T₂.dual ⊗ T₁.dual)) =
      (α_ (T₂.dual ⊗ T₁.dual) (B₁ ⊗ (B₂ ⊗ T₂.dual)) T₁.dual).inv ≫
      ((α_ T₂.dual T₁.dual (B₁ ⊗ (B₂ ⊗ T₂.dual))).hom ▷ T₁.dual) ≫
      ((T₂.dual ◁ (α_ T₁.dual B₁ (B₂ ⊗ T₂.dual)).inv) ▷ T₁.dual) ≫
      ((T₂.dual ◁ (α_ (T₁.dual ⊗ B₁) B₂ T₂.dual).inv) ▷ T₁.dual) ≫
      ((α_ T₂.dual ((T₁.dual ⊗ B₁) ⊗ B₂) T₂.dual).inv ▷ T₁.dual) ≫
      (α_ (T₂.dual ⊗ ((T₁.dual ⊗ B₁) ⊗ B₂)) T₂.dual T₁.dual).hom := by monoidal
  have hcoh1' := congrArg (· ≫ ((T₂.dual ◁ (e₁ ▷ B₂)) ▷ (T₂.dual ⊗ T₁.dual)) ≫
    ((T₂.dual ◁ (λ_ B₂).hom) ▷ (T₂.dual ⊗ T₁.dual)) ≫
    (e₂ ▷ (T₂.dual ⊗ T₁.dual)) ≫ (λ_ (T₂.dual ⊗ T₁.dual)).hom) hcoh1
  simp only [Category.assoc] at hcoh1'
  rw [hcoh1', associator_inv_naturality_middle_assoc]
  congr 1
  rw [← associator_naturality_left_assoc, ← associator_naturality_left_assoc,
    ← associator_naturality_left_assoc]
  have hlam : (α_ (𝟙_ C) T₂.dual T₁.dual).hom ≫ (λ_ (T₂.dual ⊗ T₁.dual)).hom =
      (λ_ T₂.dual).hom ▷ T₁.dual := by monoidal
  rw [hlam]
  simp only [← comp_whiskerRight]
  congr 1
  rw [associator_naturality_right_assoc]
  congr 1
  rw [← associator_inv_naturality_middle_assoc, ← associator_inv_naturality_middle_assoc]
  have hpref :
      (T₁.dual ◁ (B₁ ◁ c₂)) ≫ (α_ T₁.dual B₁ (B₂ ⊗ T₂.dual)).inv ≫
        (α_ (T₁.dual ⊗ B₁) B₂ T₂.dual).inv ≫ ((e₁ ▷ B₂) ▷ T₂.dual) ≫ ((λ_ B₂).hom ▷ T₂.dual) =
      (α_ T₁.dual B₁ (𝟙_ C)).inv ≫ (e₁ ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ c₂ := by
    rw [associator_inv_naturality_right_assoc]
    congr 1
    calc
      ((T₁.dual ⊗ B₁) ◁ c₂) ≫ (α_ (T₁.dual ⊗ B₁) B₂ T₂.dual).inv ≫
          ((e₁ ▷ B₂) ▷ T₂.dual) ≫ ((λ_ B₂).hom ▷ T₂.dual)
        = ((T₁.dual ⊗ B₁) ◁ c₂) ≫ (e₁ ▷ (B₂ ⊗ T₂.dual)) ≫
            (α_ (𝟙_ C) B₂ T₂.dual).inv ≫ ((λ_ B₂).hom ▷ T₂.dual) := by
          rw [← associator_inv_naturality_left_assoc]
      _ = (e₁ ▷ 𝟙_ C) ≫ (𝟙_ C ◁ c₂) ≫ (λ_ (B₂ ⊗ T₂.dual)).hom := by
          rw [whisker_exchange_assoc]
          congr 2
          monoidal
      _ = (e₁ ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom ≫ c₂ := by
          rw [leftUnitor_naturality]
  have hpref' := congrArg (fun g => (T₂.dual ◁ g) ≫ (α_ T₂.dual B₂ T₂.dual).inv ≫
    (e₂ ▷ T₂.dual) ≫ (λ_ T₂.dual).hom) hpref
  simpa only [whiskerLeft_comp, Category.assoc] using hpref'

/-- Helper for `tensor_zigzagRight_eq`: collapses the `T₁.dual` zigzag factor. -/
private theorem tensor_zigzagRight_head {B₁ B₂ : C} (T₁ : TensorInvertible J B₁)
    (T₂ : TensorInvertible J B₂) :
    (ρ_ (T₂.dual ⊗ T₁.dual)).inv ≫ ((T₂.dual ⊗ T₁.dual) ◁ T₁.coev.hom) ≫
      ((T₂.dual ⊗ T₁.dual) ◁ ((ρ_ B₁).inv ▷ T₁.dual)) ≫
      (α_ (T₂.dual ⊗ T₁.dual) (B₁ ⊗ 𝟙_ C) T₁.dual).inv ≫
      ((α_ T₂.dual T₁.dual (B₁ ⊗ 𝟙_ C)).hom ▷ T₁.dual) ≫
      ((T₂.dual ◁ (α_ T₁.dual B₁ (𝟙_ C)).inv) ▷ T₁.dual) ≫
      ((T₂.dual ◁ (T₁.evL.hom ▷ 𝟙_ C)) ▷ T₁.dual) ≫
      ((T₂.dual ◁ (λ_ (𝟙_ C)).hom) ▷ T₁.dual) =
    ((ρ_ T₂.dual).inv ▷ T₁.dual) ≫ ((T₂.dual ⊗ 𝟙_ C) ◁
      ((ρ_ T₁.dual).inv ≫ (T₁.dual ◁ T₁.coev.hom) ≫ (α_ T₁.dual B₁ T₁.dual).inv ≫
        (T₁.evL.hom ▷ T₁.dual) ≫ (λ_ T₁.dual).hom)) := by
  let c₁ := T₁.coev.hom
  let e₁ := T₁.evL.hom
  rw [associator_inv_naturality_middle_assoc]
  have hr2 :
      (((T₂.dual ⊗ T₁.dual) ◁ (ρ_ B₁).inv) ▷ T₁.dual) ≫
      ((α_ T₂.dual T₁.dual (B₁ ⊗ 𝟙_ C)).hom ▷ T₁.dual) ≫
      ((T₂.dual ◁ (α_ T₁.dual B₁ (𝟙_ C)).inv) ▷ T₁.dual) ≫
      ((T₂.dual ◁ (e₁ ▷ 𝟙_ C)) ▷ T₁.dual) ≫
      ((T₂.dual ◁ (λ_ (𝟙_ C)).hom) ▷ T₁.dual) =
      ((α_ T₂.dual T₁.dual B₁).hom ▷ T₁.dual) ≫
      ((T₂.dual ◁ e₁) ▷ T₁.dual) ≫ ((ρ_ T₂.dual).hom ▷ T₁.dual) ≫
      ((ρ_ T₂.dual).inv ▷ T₁.dual) := by
    simp only [← comp_whiskerRight]
    congr 1
    rw [associator_naturality_right_assoc]
    congr 1
    simp only [← whiskerLeft_comp]
    have hmid : (T₁.dual ◁ (ρ_ B₁).inv) ≫ (α_ T₁.dual B₁ (𝟙_ C)).inv ≫
        (e₁ ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = e₁ := by
      have hu : (T₁.dual ◁ (ρ_ B₁).inv) ≫ (α_ T₁.dual B₁ (𝟙_ C)).inv =
          (ρ_ (T₁.dual ⊗ B₁)).inv := by monoidal
      rw [← Category.assoc, hu, ← rightUnitor_inv_naturality_assoc]
      simp [unitors_equal]
    rw [hmid]
    simp
  rw [hr2]
  have hcore :
      (ρ_ (T₂.dual ⊗ T₁.dual)).inv ≫ ((T₂.dual ⊗ T₁.dual) ◁ c₁) ≫
      (α_ (T₂.dual ⊗ T₁.dual) B₁ T₁.dual).inv ≫
      ((α_ T₂.dual T₁.dual B₁).hom ▷ T₁.dual) ≫
      ((T₂.dual ◁ e₁) ▷ T₁.dual) ≫ ((ρ_ T₂.dual).hom ▷ T₁.dual) =
      T₂.dual ◁ ((ρ_ T₁.dual).inv ≫ (T₁.dual ◁ c₁) ≫ (α_ T₁.dual B₁ T₁.dual).inv ≫
        (e₁ ▷ T₁.dual) ≫ (λ_ T₁.dual).hom) := by
    simp only [whiskerLeft_comp]
    have hrho : (ρ_ (T₂.dual ⊗ T₁.dual)).inv =
        (T₂.dual ◁ (ρ_ T₁.dual).inv) ≫ (α_ T₂.dual T₁.dual (𝟙_ C)).inv := by monoidal
    rw [hrho, Category.assoc, ← associator_inv_naturality_right_assoc]
    congr 2
    have hcoh :
        (α_ T₂.dual T₁.dual (B₁ ⊗ T₁.dual)).inv ≫
        (α_ (T₂.dual ⊗ T₁.dual) B₁ T₁.dual).inv ≫
        ((α_ T₂.dual T₁.dual B₁).hom ▷ T₁.dual) =
        (T₂.dual ◁ (α_ T₁.dual B₁ T₁.dual).inv) ≫
          (α_ T₂.dual (T₁.dual ⊗ B₁) T₁.dual).inv := by monoidal
    have hcoh' := congrArg (· ≫ ((T₂.dual ◁ e₁) ▷ T₁.dual) ≫
      ((ρ_ T₂.dual).hom ▷ T₁.dual)) hcoh
    simp only [Category.assoc] at hcoh'
    rw [hcoh', ← associator_inv_naturality_middle_assoc]
    congr 2
    monoidal
  have hcore' := congrArg (· ≫ ((ρ_ T₂.dual).inv ▷ T₁.dual)) hcore
  simp only [Category.assoc] at hcore'
  rw [hcore', whisker_exchange]

/-- Exact monoidal identity: the right zigzag of `B₁ ⊗ B₂` on `B₂^* ⊗ B₁^*` equals the tensor
product of the right zigzags of `B₂` and `B₁`. -/
private theorem tensor_zigzagRight_eq {B₁ B₂ : C} (T₁ : TensorInvertible J B₁)
    (T₂ : TensorInvertible J B₂) :
    (ρ_ (T₂.dual ⊗ T₁.dual)).inv ≫ ((T₂.dual ⊗ T₁.dual) ◁ (tensorCoev T₁ T₂).hom) ≫
      (α_ (T₂.dual ⊗ T₁.dual) (B₁ ⊗ B₂) (T₂.dual ⊗ T₁.dual)).inv ≫
      ((tensorEvL T₁ T₂).hom ▷ (T₂.dual ⊗ T₁.dual)) ≫ (λ_ (T₂.dual ⊗ T₁.dual)).hom =
      ((ρ_ T₂.dual).inv ≫ (T₂.dual ◁ T₂.coev.hom) ≫ (α_ T₂.dual B₂ T₂.dual).inv ≫
        (T₂.evL.hom ▷ T₂.dual) ≫ (λ_ T₂.dual).hom) ⊗ₘ
      ((ρ_ T₁.dual).inv ≫ (T₁.dual ◁ T₁.coev.hom) ≫ (α_ T₁.dual B₁ T₁.dual).inv ≫
        (T₁.evL.hom ▷ T₁.dual) ≫ (λ_ T₁.dual).hom) := by
  dsimp only [tensorCoev, tensorEvL, ModIso.trans, ModIso.ofIso, ModIso.whiskerLeft,
    ModIso.whiskerRight, Iso.symm_hom]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [tensor_zigzagRight_push T₁ T₂]
  have hhead := congrArg (· ≫ ((T₂.dual ◁ T₂.coev.hom) ▷ T₁.dual) ≫
    ((α_ T₂.dual B₂ T₂.dual).inv ▷ T₁.dual) ≫ ((T₂.evL.hom ▷ T₂.dual) ▷ T₁.dual) ≫
    ((λ_ T₂.dual).hom ▷ T₁.dual)) (tensor_zigzagRight_head T₁ T₂)
  simp only [Category.assoc] at hhead
  rw [hhead, MonoidalCategory.tensorHom_def]
  simp only [comp_whiskerRight, Category.assoc]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange_assoc, whisker_exchange]

/-- Tensor products of `TensorInvertible` objects remain `TensorInvertible` modulo `J`
(F l.2828–2848, 2924–2933). -/
def tensor {B₁ B₂ : C} (T₁ : TensorInvertible J B₁) (T₂ : TensorInvertible J B₂) :
    TensorInvertible J (B₁ ⊗ B₂) where
  dual := T₂.dual ⊗ T₁.dual
  coev := tensorCoev T₁ T₂
  ev := tensorEv T₁ T₂
  evL := tensorEvL T₁ T₂
  zigzagLeft_mem := by
    rw [tensor_zigzagLeft_eq T₁ T₂, ← id_tensorHom_id]
    exact J.tensorHom_sub_tensorHom T₁.zigzagLeft_mem T₂.zigzagLeft_mem
  zigzagRight_mem := by
    rw [tensor_zigzagRight_eq T₁ T₂, ← id_tensorHom_id]
    exact J.tensorHom_sub_tensorHom T₂.zigzagRight_mem T₁.zigzagRight_mem

/-- The stacking trace of a tensor product of endomorphisms on `B₁ ⊗ B₂` is the product of the
individual stacking traces (F l.2828–2848, 2924–2933). -/
theorem stackTrace_tensor {R : Type*} [CommRing R] [Linear R C] [MonoidalLinear R C]
    (S : UnitScalars R C) {B₁ B₂ : C}
    (T₁ : TensorInvertible J B₁) (T₂ : TensorInvertible J B₂)
    (f₁ : B₁ ⟶ B₁) (f₂ : B₂ ⟶ B₂) :
    S.eval ((T₁.tensor T₂).stackTrace (f₁ ⊗ₘ f₂)) =
      S.eval (T₁.stackTrace f₁) * S.eval (T₂.stackTrace f₂) := by
  have htr : (T₁.tensor T₂).stackTrace (f₁ ⊗ₘ f₂) =
      S.eval (T₂.stackTrace f₂) • T₁.stackTrace f₁ := by
    dsimp only [tensor, stackTrace, tensorCoev, tensorEv, ModIso.trans, ModIso.ofIso,
      ModIso.whiskerLeft, ModIso.whiskerRight, Iso.symm_hom]
    simp only [Category.assoc]
    have h1 : (α_ (B₁ ⊗ B₂) T₂.dual T₁.dual).hom ≫ ((f₁ ⊗ₘ f₂) ▷ (T₂.dual ⊗ T₁.dual)) ≫
        (α_ (B₁ ⊗ B₂) T₂.dual T₁.dual).inv = ((f₁ ⊗ₘ f₂) ▷ T₂.dual) ▷ T₁.dual := by
      rw [← associator_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
    have h2 : (α_ B₁ B₂ T₂.dual).inv ≫ ((f₁ ⊗ₘ f₂) ▷ T₂.dual) ≫ (α_ B₁ B₂ T₂.dual).hom =
        f₁ ⊗ₘ (f₂ ▷ T₂.dual) := by
      rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, comp_whiskerRight,
        Category.assoc, ← associator_inv_naturality_left_assoc,
        ← associator_inv_naturality_middle_assoc, Iso.inv_hom_id, Category.comp_id]
    have h3 : (ρ_ B₁).inv ≫ (B₁ ◁ T₂.coev.hom) ≫ (f₁ ⊗ₘ (f₂ ▷ T₂.dual)) ≫ (B₁ ◁ T₂.ev.hom) ≫
        (ρ_ B₁).hom = S.eval (T₂.stackTrace f₂) • f₁ := by
      have hm : (B₁ ◁ T₂.coev.hom) ≫ (f₁ ⊗ₘ (f₂ ▷ T₂.dual)) ≫ (B₁ ◁ T₂.ev.hom) =
          (f₁ ▷ 𝟙_ C) ≫ (B₁ ◁ T₂.stackTrace f₂) := by
        rw [MonoidalCategory.tensorHom_def, Category.assoc, ← Category.assoc (B₁ ◁ T₂.coev.hom),
          whisker_exchange, Category.assoc]
        simp only [stackTrace, whiskerLeft_comp]
      have hm' := congrArg (· ≫ (ρ_ B₁).hom) hm
      simp only [Category.assoc] at hm'
      rw [hm', ← rightUnitor_inv_naturality_assoc]
      conv_lhs => rw [S.eq_smul_id (T₂.stackTrace f₂)]
      rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
        Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id,
        Linear.comp_smul, Category.comp_id]
    have h1' := congrArg (· ≫ ((α_ B₁ B₂ T₂.dual).hom ▷ T₁.dual) ≫
      ((B₁ ◁ T₂.ev.hom) ▷ T₁.dual) ≫ ((ρ_ B₁).hom ▷ T₁.dual) ≫ T₁.ev.hom) h1
    simp only [Category.assoc] at h1'
    rw [h1']
    have h2' : ((α_ B₁ B₂ T₂.dual).inv ▷ T₁.dual) ≫ (((f₁ ⊗ₘ f₂) ▷ T₂.dual) ▷ T₁.dual) ≫
        ((α_ B₁ B₂ T₂.dual).hom ▷ T₁.dual) = (f₁ ⊗ₘ (f₂ ▷ T₂.dual)) ▷ T₁.dual := by
      simp only [← comp_whiskerRight]
      exact congrArg (· ▷ T₁.dual) h2
    have h2'' := congrArg (· ≫ ((B₁ ◁ T₂.ev.hom) ▷ T₁.dual) ≫
      ((ρ_ B₁).hom ▷ T₁.dual) ≫ T₁.ev.hom) h2'
    simp only [Category.assoc] at h2''
    rw [h2'']
    have h3' : ((ρ_ B₁).inv ▷ T₁.dual) ≫ ((B₁ ◁ T₂.coev.hom) ▷ T₁.dual) ≫
        ((f₁ ⊗ₘ (f₂ ▷ T₂.dual)) ▷ T₁.dual) ≫ ((B₁ ◁ T₂.ev.hom) ▷ T₁.dual) ≫
        ((ρ_ B₁).hom ▷ T₁.dual) = (S.eval (T₂.stackTrace f₂) • f₁) ▷ T₁.dual := by
      simp only [← comp_whiskerRight]
      exact congrArg (· ▷ T₁.dual) h3
    have h3'' := congrArg (· ≫ T₁.ev.hom) h3'
    simp only [Category.assoc] at h3''
    rw [h3'', MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
    rfl
  rw [htr, S.eval_smul, mul_comm]

/-- Stacking trace of a cyclic chain of `k` passage isomorphisms modulo `J` on a
`TensorInvertible` base object `X 0` evaluates to a unit modulo `I` (F l.2828–2848, 2924–2933). -/
theorem stackTrace_cycle_isUnit_mod {R : Type*} [CommRing R] [Linear R C] [MonoidalLinear R C]
    (S : UnitScalars R C) (I : Ideal R)
    (hJI : ∀ e : 𝟙_ C ⟶ 𝟙_ C, J.mem e → S.eval e ∈ I)
    {k : ℕ} {X : Fin (k + 1) → C} (hloop : X (Fin.last k) = X 0)
    (T : TensorInvertible J (X 0))
    (v : ∀ i : Fin k, ModIso J (X i.castSucc) (X i.succ)) :
    IsUnit (Ideal.Quotient.mk I
      (S.eval (T.stackTrace (chainComp (fun i => (v i).hom) ≫ eqToHom hloop)))) := by
  let cyc : ModIso J (X 0) (X 0) :=
    (ModIso.chainModIso v).trans (ModIso.ofIso (eqToIso hloop))
  have hhom : cyc.hom = chainComp (fun i => (v i).hom) ≫ eqToHom hloop := by
    simp [cyc, ModIso.trans, ModIso.ofIso, ModIso.chainModIso_hom]
  rw [← hhom]
  exact T.stackTrace_isUnit_mod S I hJI cyc

end TensorInvertible

/-! ## Section 4: Paired leading unit and bijective action (F l.2805–2811, 2920–2933) -/

section PairedLeadingAction

variable {R : Type*} [CommRing R]

/-- Congruence modulo `I` preserves invertibility in the quotient ring `R ⧸ I`. -/
theorem isUnit_mod_of_sub_mem (I : Ideal R) {a b : R}
    (ha : IsUnit (Ideal.Quotient.mk I a)) (hab : b - a ∈ I) :
    IsUnit (Ideal.Quotient.mk I b) := by
  have heq : Ideal.Quotient.mk I b = Ideal.Quotient.mk I a := Ideal.Quotient.eq.mpr hab
  rw [heq]
  exact ha

/-- Paired leading unit theorem at width `m`: if both oriented sweeps at balanced width `m`
have leading coefficients congruent modulo `I (m - 2)` to units modulo `I (m - 2)` (in
particular, stacking traces on `TensorInvertible` objects), then both oriented leading
coefficients and the paired leading coefficient `P_g` are units modulo `I (m - 2)`
(F l.2805–2827, 2920–2933). -/
theorem pairedBalancedSweep_leading_isUnit_mod (I : ℕ → Ideal R) {m : ℕ}
    (hm : 2 * (m / 2) = m) (pos neg : PoleSeries R (m / 2))
    (hpos : IsUnit (Ideal.Quotient.mk (I (m - 2)) pos.leading))
    (hneg : IsUnit (Ideal.Quotient.mk (I (m - 2)) neg.leading)) :
    IsUnit (Ideal.Quotient.mk (I (m - 2))
      (PoleSeries.pairedBalancedSweep hm pos neg).leading) := by
  rw [PoleSeries.pairedBalancedSweep, PoleSeries.pairedSweep,
    PoleSeries.leading_castOrder, PoleSeries.leading_castOrder]
  exact PoleSeries.leading_mul_unit_mod (I (m - 2)) pos neg hpos hneg

/-- Bijective action of the paired leading coefficient on every `R`-module annihilated by
`I (m - 2)` (F l.2805–2811, 2920–2933). -/
theorem bijective_pairedBalancedSweep_leading {M : Type*} [AddCommGroup M] [Module R M]
    (I : ℕ → Ideal R) {m : ℕ} (hm : 2 * (m / 2) = m)
    (pos neg : PoleSeries R (m / 2))
    (hpos : IsUnit (Ideal.Quotient.mk (I (m - 2)) pos.leading))
    (hneg : IsUnit (Ideal.Quotient.mk (I (m - 2)) neg.leading))
    (hM : ∀ r ∈ I (m - 2), ∀ x : M, r • x = 0) :
    Function.Bijective (fun x : M => (PoleSeries.pairedBalancedSweep hm pos neg).leading • x) :=
  bijective_smul_of_unit_mod (I (m - 2)) (PoleSeries.pairedBalancedSweep hm pos neg).leading
    (pairedBalancedSweep_leading_isUnit_mod I hm pos neg hpos hneg) hM

/-- A scalar `c : R` that is a unit modulo an ideal `I` acts as a unit in `Module.End R M` on
any module `M` where every element of `I` acts locally nilpotently (F l.2920–2933, 3161–3176). -/
theorem isUnit_end_of_unit_mod_of_nil {M : Type*} [AddCommGroup M] [Module R M]
    (I : Ideal R) (c : R) (hc : IsUnit (Ideal.Quotient.mk I c))
    (hI : I ≤ nilScalarIdeal R M) :
    IsUnit (algebraMap R (Module.End R M) c) := by
  obtain ⟨u, hu⟩ := hc
  obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ I)
  have hmem : 1 - c * d ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, map_one, map_mul, ← hu, hd]
    simp
  have hnil : ∀ x : M, ∃ n : ℕ, ((algebraMap R (Module.End R M) (1 - c * d)) ^ n) x = 0 :=
    hI hmem
  have hprod : IsUnit (algebraMap R (Module.End R M) (c * d)) := by
    have hsub := isUnit_one_sub (algebraMap R (Module.End R M) (1 - c * d)) hnil
    simpa only [map_sub, map_one, sub_sub_cancel] using hsub
  obtain ⟨v, hv⟩ := hprod
  let fc := algebraMap R (Module.End R M) c
  let fd := algebraMap R (Module.End R M) d
  have hcd : fc * fd = (v : Module.End R M) := by simpa only [fc, fd, ← map_mul] using hv.symm
  have hdc : fd * fc = (v : Module.End R M) := by
    simpa only [fc, fd, ← map_mul, mul_comm d c] using hv.symm
  have hcomm_v : Commute fc (v : Module.End R M) := by
    rw [← hcd]
    exact Commute.mul_right (Commute.refl fc)
      ((Commute.all c d).map (algebraMap R (Module.End R M)))
  have hcomm_inv : Commute fc (↑v⁻¹ : Module.End R M) := hcomm_v.units_inv_right
  refine ⟨⟨fc, fd * (↑v⁻¹ : Module.End R M), ?_, ?_⟩, rfl⟩
  · rw [← mul_assoc, hcd, Units.mul_inv]
  · rw [mul_assoc, ← hcomm_inv.eq, ← mul_assoc, hdc, Units.mul_inv]

/-- On any module `M` where `I` acts locally nilpotently, a unit modulo `I` acts bijectively. -/
theorem bijective_smul_of_unit_mod_of_nil {M : Type*} [AddCommGroup M] [Module R M]
    (I : Ideal R) (c : R) (hc : IsUnit (Ideal.Quotient.mk I c))
    (hI : I ≤ nilScalarIdeal R M) :
    Function.Bijective (fun x : M => c • x) :=
  (Module.End.isUnit_iff _).mp (isUnit_end_of_unit_mod_of_nil I c hc hI)

/-- Any module annihilated by `I` satisfies `I ≤ nilScalarIdeal R M`. -/
theorem le_nilScalarIdeal_of_annihilated {M : Type*} [AddCommGroup M] [Module R M]
    (I : Ideal R) (hM : ∀ r ∈ I, ∀ x : M, r • x = 0) :
    I ≤ nilScalarIdeal R M := by
  intro r hr x
  exact ⟨1, by simpa using hM r hr x⟩

/-- Invertibility of the paired leading coefficient after subtracting any commuting locally
nilpotent perturbation `N : Module.End R M` (F l.2920–2933, 3161–3176). -/
theorem isUnit_pairedBalancedSweep_sub_locallyNilpotent {M : Type*} [AddCommGroup M] [Module R M]
    (I : ℕ → Ideal R) {m : ℕ} (hm : 2 * (m / 2) = m)
    (pos neg : PoleSeries R (m / 2))
    (hpos : IsUnit (Ideal.Quotient.mk (I (m - 2)) pos.leading))
    (hneg : IsUnit (Ideal.Quotient.mk (I (m - 2)) neg.leading))
    (hI : I (m - 2) ≤ nilScalarIdeal R M)
    (N : Module.End R M)
    (hcomm : Commute (algebraMap R (Module.End R M)
      (PoleSeries.pairedBalancedSweep hm pos neg).leading) N)
    (hN : ∀ x : M, ∃ n : ℕ, (N ^ n) x = 0) :
    IsUnit (algebraMap R (Module.End R M)
      (PoleSeries.pairedBalancedSweep hm pos neg).leading - N) := by
  have hL := isUnit_end_of_unit_mod_of_nil (I (m - 2))
    (PoleSeries.pairedBalancedSweep hm pos neg).leading
    (pairedBalancedSweep_leading_isUnit_mod I hm pos neg hpos hneg) hI
  simpa only [IsUnit.unit_spec] using
    isUnit_unit_sub hL.unit N (hL.unit_spec.symm ▸ hcomm) hN

/-- Invertibility of the paired leading coefficient perturbed by a commuting endomorphism
lowering an exhaustive `LengthFiltration` (F l.2920–2933, 3069–3079, 3161–3176). -/
theorem isUnit_pairedBalancedSweep_sub_filtrationLowering {M : Type*} [AddCommGroup M] [Module R M]
    (I : ℕ → Ideal R) {m : ℕ} (hm : 2 * (m / 2) = m)
    (pos neg : PoleSeries R (m / 2))
    (hpos : IsUnit (Ideal.Quotient.mk (I (m - 2)) pos.leading))
    (hneg : IsUnit (Ideal.Quotient.mk (I (m - 2)) neg.leading))
    (hI : I (m - 2) ≤ nilScalarIdeal R M)
    (F : LengthFiltration (R := R) M) (N : Module.End R M)
    (hcomm : Commute (algebraMap R (Module.End R M)
      (PoleSeries.pairedBalancedSweep hm pos neg).leading) N)
    (hzero : ∀ x ∈ F.piece 0, N x = 0)
    (hlower : ∀ n x, x ∈ F.piece (n + 1) → N x ∈ F.piece n) :
    IsUnit (algebraMap R (Module.End R M)
      (PoleSeries.pairedBalancedSweep hm pos neg).leading - N) :=
  isUnit_pairedBalancedSweep_sub_locallyNilpotent I hm pos neg hpos hneg hI N hcomm
    (F.locallyNilpotent N hzero hlower)

/-- End-to-end algebraic width-`m` sweep regularization and paired leading-unit theorem
(Paper F Section 4.4, F l.2805–2933).

Given balanced width `m` (`2 * (m / 2) = m`), two sequences of `m / 2` single-pole passages
whose leading coefficients agree modulo `I (m - 2)` with the stacking traces of invertible
smoothing transitions on `TensorInvertible` objects in a monoidal category `C`:
1. The paired sweep `P_g` has pole bound `m` (coefficients below `-m` vanish).
2. Its leading coefficient is the product of the two oriented leading products.
3. Both oriented leading coefficients and the paired leading coefficient are units modulo
   `I (m - 2)`.
4. On any `R`-module `M` annihilated by `I (m - 2)`, the paired leading coefficient acts
   bijectively and remains a unit after subtracting any commuting locally nilpotent
   perturbation `N : Module.End R M`. -/
theorem width_regularization_paired_unit
    {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C]
    [Linear R C] [MonoidalLinear R C]
    (S : UnitScalars R C) (J : MonoidalIdeal C) (I : ℕ → Ideal R) {m : ℕ}
    (hm : 2 * (m / 2) = m)
    (hJI : ∀ e : 𝟙_ C ⟶ 𝟙_ C, J.mem e → S.eval e ∈ I (m - 2))
    (posPass negPass : Fin (m / 2) → PoleSeries R 1)
    {Bpos Bneg : C} (Tpos : TensorInvertible J Bpos) (Tneg : TensorInvertible J Bneg)
    (fpos : ModIso J Bpos Bpos) (fneg : ModIso J Bneg Bneg)
    (hposCone : (∏ j : Fin (m / 2), (posPass j).leading) -
      S.eval (Tpos.stackTrace fpos.hom) ∈ I (m - 2))
    (hnegCone : (∏ j : Fin (m / 2), (negPass j).leading) -
      S.eval (Tneg.stackTrace fneg.hom) ∈ I (m - 2)) :
    let pos := PoleSeries.finProd posPass
    let neg := PoleSeries.finProd negPass
    let paired := PoleSeries.pairedBalancedSweep hm pos neg
    (∀ j : ℤ, j < -(m : ℤ) → paired.coeff j = 0) ∧
    paired.leading = (∏ j : Fin (m / 2), (posPass j).leading) *
      (∏ j : Fin (m / 2), (negPass j).leading) ∧
    IsUnit (Ideal.Quotient.mk (I (m - 2)) pos.leading) ∧
    IsUnit (Ideal.Quotient.mk (I (m - 2)) neg.leading) ∧
    IsUnit (Ideal.Quotient.mk (I (m - 2)) paired.leading) ∧
    (∀ (M : Type*) [AddCommGroup M] [Module R M],
      (∀ r ∈ I (m - 2), ∀ x : M, r • x = 0) →
      Function.Bijective (fun x : M => paired.leading • x) ∧
      ∀ (N : Module.End R M),
        Commute (algebraMap R (Module.End R M) paired.leading) N →
        (∀ x : M, ∃ n : ℕ, (N ^ n) x = 0) →
        IsUnit (algebraMap R (Module.End R M) paired.leading - N)) := by
  intro pos neg paired
  have hposU : IsUnit (Ideal.Quotient.mk (I (m - 2)) pos.leading) := by
    refine isUnit_mod_of_sub_mem (I (m - 2))
      (Tpos.stackTrace_isUnit_mod S (I (m - 2)) hJI fpos) ?_
    simpa only [pos, PoleSeries.leading_finProd] using hposCone
  have hnegU : IsUnit (Ideal.Quotient.mk (I (m - 2)) neg.leading) := by
    refine isUnit_mod_of_sub_mem (I (m - 2))
      (Tneg.stackTrace_isUnit_mod S (I (m - 2)) hJI fneg) ?_
    simpa only [neg, PoleSeries.leading_finProd] using hnegCone
  refine ⟨fun j hj => PoleSeries.coeff_pairedBalancedSweep_below hm pos neg j hj,
    by simp only [paired, pos, neg, PoleSeries.leading_pairedBalancedSweep,
      PoleSeries.leading_finProd],
    hposU, hnegU,
    pairedBalancedSweep_leading_isUnit_mod I hm pos neg hposU hnegU, ?_⟩
  intro M _ _ hM
  exact ⟨bijective_pairedBalancedSweep_leading I hm pos neg hposU hnegU hM,
    fun N hcomm hN => isUnit_pairedBalancedSweep_sub_locallyNilpotent I hm pos neg hposU hnegU
      (le_nilScalarIdeal_of_annihilated (I (m - 2)) hM) N hcomm hN⟩

end PairedLeadingAction

end ExoticS4.SweepAlgebra
