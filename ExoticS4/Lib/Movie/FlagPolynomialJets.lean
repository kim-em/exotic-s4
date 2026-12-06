module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.Analysis.Calculus.Jet.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# A common coefficient space for the active flag jets

For the relative perturbation in F lines 587–601 the source configurations vary.
A bound on their cardinality and on the jet order suffices to fix a single
finite-dimensional polynomial space before choosing their centres.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open TauCeti Function Filter
open scoped ContDiff Topology

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

private theorem pow_zero_jet (r : ℕ) :
    SameJetAt ℝ r 0 (fun x : ℝ => x ^ (r + 1)) (fun _ => (0 : ℝ)) :=
  sameJetAt_iff.mpr fun k hk => ContinuousMultilinearMap.ext fun v => by
    simp [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      Nat.sub_ne_zero_of_lt (Nat.lt_succ_of_le hk)]

omit [Fintype ι] in
private theorem separating_polynomial {k : ℕ} (z : Fin (k + 1) → E) (hz : Injective z)
    (i : Fin (k + 1)) :
    ∃ f ∈ polynomialsDegLE ι k, f (z i) ≠ 0 ∧ ∀ j ≠ i, f (z j) = 0 := by
  classical
  exact
    let coord (j : Fin k) : ∃ l : ι, z i l ≠ z (i.succAbove j) l :=
      not_forall.mp fun h => hz.ne (Fin.succAbove_ne i j).symm
        (PiLp.ext h)
    let c (j : Fin k) := (coord j).choose
    let factor (j : Fin k) : E → ℝ := fun x => x (c j) - z (i.succAbove j) (c j)
    let hf (j : Fin k) : factor j ∈ polynomialsDegLE ι 1 :=
      sub_mem ((coordinate_mem_polynomialsDegLE_iff ι 1 _).2 le_rfl)
        (const_mem_polynomialsDegLE ι 1 _)
    ⟨∏ j, factor j, by simpa using finset_prod_mem_polynomialsDegLE Finset.univ (fun j _ => hf j),
      by
        simpa [factor] using Finset.prod_ne_zero_iff.mpr
          (fun (j : Fin k) (_ : j ∈ Finset.univ) => sub_ne_zero.mpr (coord j).choose_spec),
      fun j hji =>
        let ⟨l, hl⟩ := Fin.exists_succAbove_eq hji
        by simpa only [Finset.prod_apply] using
          Finset.prod_eq_zero (f := fun a => factor a (z j)) (Finset.mem_univ l)
            (by simp [factor, hl])⟩

private theorem mul_jet_right {r : ℕ} {x : E} {f g w : E → ℝ}
    (h : SameJetAt ℝ r x f g) (hf : ContDiffAt ℝ r f x)
    (hg : ContDiffAt ℝ r g x) (hw : ContDiffAt ℝ r w x) :
    SameJetAt ℝ r x (f * w) (g * w) :=
  (h.prodMk (SameJetAt.refl w x) hf hg hw hw).comp
    (SameJetAt.refl (fun p : ℝ × ℝ => p.1 * p.2) _) (hf.prodMk hw) (hg.prodMk hw)
    (contDiffAt_fst.mul contDiffAt_snd) (contDiffAt_fst.mul contDiffAt_snd)

private theorem taylor_polynomial_mem (r : ℕ) (g : E → ℝ) (c : E) :
    finiteJetPolynomial r (fun j => iteratedFDeriv ℝ j.val g c) c ∈ polynomialsDegLE ι r := by
  simpa only [funext (finiteJetPolynomial_apply r _ c), FormalMultilinearSeries.partialSum,
    ← Fin.sum_univ_eq_sum_range, finiteJetSeries_apply, smul_apply, Nat.add_sub_cancel,
    sub_eq_add_neg] using
    comp_add_mem_polynomialsDegLE
      ((finiteJetSeries r (fun j => iteratedFDeriv ℝ j.val g c)).partialSum_mem_polynomialsDegLE
        (r + 1)) (-c)

private theorem polynomial_jet_at_one_node {k r : ℕ} (z : Fin (k + 1) → E)
    (hz : Injective z) (i : Fin (k + 1)) (g : E → ℝ) (hg : ContDiffAt ℝ r g (z i)) :
    ∃ p ∈ polynomialsDegLE ι (r + (r + 1) * k), SameJetAt ℝ r (z i) p g ∧
      ∀ j ≠ i, SameJetAt ℝ r (z j) p (fun _ => (0 : ℝ)) :=
  let ⟨f, hf, hfi, hfj⟩ := separating_polynomial z hz i
  let w := f ^ (r + 1)
  have hw := pow_mem_polynomialsDegLE hf (r + 1)
  have hws : ContDiff ℝ r w := contDiff_of_mem_polynomialsDegLE hw
  have hwi : w (z i) ≠ 0 := pow_ne_zero _ hfi
  let q := g / w
  have hq : ContDiffAt ℝ r q (z i) := hg.div hws.contDiffAt hwi
  let t := finiteJetPolynomial r (fun a => iteratedFDeriv ℝ a.val q (z i)) (z i)
  have ht := taylor_polynomial_mem r q (z i)
  have hts : ContDiff ℝ r t := contDiff_of_mem_polynomialsDegLE ht
  have hi : SameJetAt ℝ r (z i) t q :=
    sameJetAt_finiteJetPolynomial_iteratedFDeriv hq (by simp)
  have hcancel : q * w =ᶠ[𝓝 (z i)] g :=
    (hws.continuous.continuousAt.eventually_ne hwi).mono fun x hx => div_mul_cancel₀ _ hx
  ⟨t * w, mul_mem_polynomialsDegLE ht hw,
    (mul_jet_right hi hts.contDiffAt hq hws.contDiffAt).trans hcancel.sameJetAt,
    fun j hji =>
      have hfs : ContDiff ℝ r f := contDiff_of_mem_polynomialsDegLE hf
      have hzero : SameJetAt ℝ r (f (z j)) (fun x : ℝ => x ^ (r + 1)) (fun _ => (0 : ℝ)) :=
        hfj j hji ▸ pow_zero_jet r
      have hwj : SameJetAt ℝ r (z j) w (fun _ => (0 : ℝ)) :=
        (SameJetAt.refl f _).comp hzero hfs.contDiffAt hfs.contDiffAt
          (contDiffAt_id.pow _) contDiffAt_const
      by simpa [mul_comm, ← Pi.zero_def] using mul_jet_right hwj hws.contDiffAt contDiffAt_const
          (hts.contDiffAt (x := z j))⟩

/-- Scalar Hermite interpolation on ambient space-time (F lines 587–601).
The coefficient space depends only on the maximum number of distinct centres
and the jet order. The centres may approach one another arbitrarily closely. -/
theorem exists_polynomial_sameJets {k r : ℕ} (z : Fin (k + 1) → E) (hz : Injective z)
    (g : Fin (k + 1) → E → ℝ) (hg : ∀ i, ContDiffAt ℝ r (g i) (z i)) :
    ∃ p ∈ polynomialsDegLE ι (r + (r + 1) * k), ∀ i, SameJetAt ℝ r (z i) p (g i) := by
  choose p hp hself hoff using fun i => polynomial_jet_at_one_node z hz i (g i) (hg i)
  exact ⟨∑ j, p j, Submodule.sum_mem _ fun j _ => hp j, fun i => sameJetAt_iff.mpr fun n hn =>
    (iteratedFDeriv_sum_apply (u := Finset.univ) (fun j _ =>
      (contDiff_of_mem_polynomialsDegLE (n := n) (hp j)).contDiffAt)).trans
      ((Finset.sum_eq_single i (fun j _ hji => by
        simpa using (hoff j i hji.symm).iteratedFDeriv_eq hn)
        (fun hi => (hi (Finset.mem_univ i)).elim)).trans ((hself i).iteratedFDeriv_eq hn))⟩

variable (ι) in
/-- Coefficients in a basis of the bounded-degree polynomial functions on space-time. -/
abbrev FlagPolynomialCoefficients (d : ℕ) :=
  Fin (Module.finrank ℝ (polynomialsDegLE ι d)) → ℝ

/-- Evaluation of a supported polynomial, linear in its coefficients. -/
def flagPolynomialEval (d : ℕ) (b : E → ℝ) (x : E) :
    FlagPolynomialCoefficients ι d →L[ℝ] ℝ :=
  b x • ∑ i, ((Module.finBasis ℝ (polynomialsDegLE ι d) i).val x) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i

/-- Joint smooth dependence of the supported evaluation operator on the point. -/
theorem contDiff_flagPolynomialEval (d : ℕ) {b : E → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (flagPolynomialEval d b) :=
  hb.smul (ContDiff.sum fun i _ =>
    (contDiff_of_mem_polynomialsDegLE ((Module.finBasis ℝ (polynomialsDegLE ι d) i).property)).smul
      contDiff_const)

/-- The same cutoff controls the support of every coefficient vector. -/
theorem tsupport_flagPolynomialEval (d : ℕ) (b : E → ℝ) :
    tsupport (flagPolynomialEval d b) ⊆ tsupport b :=
  tsupport_smul_subset_left b _

private theorem flagPolynomialEval_repr (d : ℕ) (b : E → ℝ) (p : polynomialsDegLE ι d) :
    ∀ x, flagPolynomialEval d b x ((Module.finBasis ℝ _).repr p) = b x * p.val x :=
  fun x => by
    simpa [flagPolynomialEval, mul_comm, Finset.sum_apply, -Module.Basis.sum_repr] using
      congrArg (fun q : polynomialsDegLE ι d => b x * q.val x)
        ((Module.finBasis ℝ (polynomialsDegLE ι d)).sum_repr p)

/-- At every distinct tuple where the cutoff is nonzero, one fixed supported
family realizes arbitrary jets, even on the transition region of the cutoff.
The degree budget can be fixed for the largest tuple in a countable atlas. -/
theorem exists_flagPolynomialEval_sameJets {k r d : ℕ} (hd : r + (r + 1) * k ≤ d)
    (z : Fin (k + 1) → E) (hz : Injective z) {b : E → ℝ} (hb : ContDiff ℝ r b)
    (hbz : ∀ i, b (z i) ≠ 0) (g : Fin (k + 1) → E → ℝ)
    (hg : ∀ i, ContDiffAt ℝ r (g i) (z i)) :
    ∃ a : FlagPolynomialCoefficients ι d, ∀ i,
      SameJetAt ℝ r (z i) (fun x => flagPolynomialEval d b x a) (g i) :=
  let ⟨p, hp, hj⟩ := exists_polynomial_sameJets z hz (fun i => g i / b)
    (fun i => (hg i).div hb.contDiffAt (hbz i))
  let P : polynomialsDegLE ι d := ⟨p, polynomialsDegLE_mono ι hd hp⟩
  ⟨(Module.finBasis ℝ _).repr P, fun i =>
    (mul_jet_right (hj i) (contDiff_of_mem_polynomialsDegLE hp).contDiffAt
      ((hg i).div hb.contDiffAt (hbz i)) hb.contDiffAt).congr
      (Filter.Eventually.of_forall fun x =>
        (mul_comm _ _).trans (flagPolynomialEval_repr d b P x).symm)
      ((hb.continuous.continuousAt.eventually_ne (hbz i)).mono fun _ hx => div_mul_cancel₀ _ hx)⟩

/-- Evaluation of the full order-`r` jet of the chosen displacement at one site,
as a continuous linear function of its fixed coefficients (F lines 587–601). -/
def flagPolynomialJet (r d : ℕ) (b : E → ℝ) (x : E) :
    FlagPolynomialCoefficients ι d →L[ℝ] SymmetricJet ℝ E ℝ r :=
  (symmetrizeJets ℝ E ℝ r).comp (ContinuousLinearMap.pi fun k =>
    (iteratedFDeriv ℝ k.val (flagPolynomialEval d b) x).flipLinear)

/-- Reading the jet gives the derivatives of the actual supported displacement. -/
theorem flagPolynomialJet_derivatives (r d : ℕ) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (x : E) (a : FlagPolynomialCoefficients ι d) :
    SymmetricJet.toJets ℝ E ℝ r (flagPolynomialJet r d b x a) =
      fun k : Fin (r + 1) => iteratedFDeriv ℝ k.val (fun y => flagPolynomialEval d b y a) x :=
  let F := flagPolynomialEval d b
  have hF := contDiff_flagPolynomialEval d hb
  let read := ContinuousLinearMap.apply ℝ ℝ a
  have hflip (k : Fin (r + 1)) : (iteratedFDeriv ℝ k.val F x).flipLinear a =
      iteratedFDeriv ℝ k.val (fun y => F y a) x :=
    (read.iteratedFDeriv_comp_left hF.contDiffAt (by simp : (k.val : ℕ∞ω) ≤ ∞)).symm
  (congrArg (fun J => SymmetricJet.toJets ℝ E ℝ r (symmetrizeJets ℝ E ℝ r J))
    (funext hflip)).trans (toJets_symmetrizeJets_iteratedFDeriv
      (hF.clm_apply contDiff_const).contDiffAt (by simp))

/-- One fixed parameter space maps onto all jet rows of every active configuration. -/
theorem surjective_flagPolynomialJet {k r d : ℕ} (hd : r + (r + 1) * k ≤ d)
    (z : Fin (k + 1) → E) (hz : Injective z) {b : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbz : ∀ i, b (z i) ≠ 0) :
    Surjective (fun a => fun i => flagPolynomialJet r d b (z i) a) :=
  fun J =>
    let g i := finiteJetPolynomial r (SymmetricJet.toJets ℝ E ℝ r (J i)) (z i)
    let ⟨a, ha⟩ := exists_flagPolynomialEval_sameJets hd z hz (hb.of_le (by simp)) hbz g
      fun i => (contDiff_finiteJetPolynomial r _ _).contDiffAt
    ⟨a, funext fun i => SymmetricJet.toJets_injective <|
      (flagPolynomialJet_derivatives r d hb (z i) a).trans (funext fun k =>
        ((ha i).iteratedFDeriv_eq (Nat.le_of_lt_succ k.isLt)).trans
          (iteratedFDeriv_finiteJetPolynomial_self r _ _ k
            (mem_symmetricJets.mp (SymmetricJet.toJets_mem (J i)) k)))⟩

/-- The centre and coefficients can vary jointly while evaluating the jet.
This is the smooth family used in parametric Sard on configuration charts. -/
theorem contDiff_flagPolynomialJet_apply (r d : ℕ) {b : E → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun q : E × FlagPolynomialCoefficients ι d =>
      flagPolynomialJet r d b q.1 q.2) :=
  (symmetrizeJets ℝ E ℝ r).contDiff.comp (contDiff_pi.mpr fun k =>
    let flip := (ContinuousLinearMap.flipMultilinearEquiv ℝ (fun _ : Fin k.val => E)
      (FlagPolynomialCoefficients ι d) ℝ).symm
    let hj := (contDiff_flagPolynomialEval d hb).iteratedFDeriv_right (i := k.val)
      (by simp : ∞ + (k.val : ℕ∞ω) ≤ ∞)
    ((flip.contDiff.comp hj).comp contDiff_fst).clm_apply contDiff_snd)

end ExoticS4.Movie
