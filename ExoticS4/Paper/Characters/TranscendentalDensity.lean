module

public import ExoticS4.Paper.Characters.TranscendentalDensityTorus
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import ExoticS4.Paper.Characters.Trace
import ExoticS4.Paper.Characters.Companion
import ExoticS4.Paper.Characters.SL2TraceFiniteness
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import TauCeti.LinearAlgebra.Matrix.MvPolynomial.Subst

/-! # Density from a diagonal torus and a mixing matrix -/

public section

open Matrix Polynomial

namespace ExoticS4.Characters.TranscendentalDensity

variable {K : Type*} [Field K]

local notation "SL₂" => SpecialLinearGroup (Fin 2) K
local notation "Poly" => MvPolynomial (Fin 2 × Fin 2) K

private def evalAt (g : SL₂) (P : Poly) : K :=
  MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P

private theorem evalAt_subst (a b g : SL₂) (P : Poly) :
    evalAt g (Matrix.mvPolynomialSubst a.val b.val P) = evalAt (a * g * b) P := by
  simpa [evalAt, SpecialLinearGroup.coe_mul] using
    aeval_mvPolynomialSubst a.val b.val g.val P (S := K)

private theorem evalAt_subst_adjugate (g : SL₂) (P : Poly) :
    evalAt g (MvPolynomial.eval₂ MvPolynomial.C
      (fun ij => (Matrix.mvPolynomialX (Fin 2) (Fin 2) K).adjugate ij.1 ij.2) P) =
    evalAt g⁻¹ P := by
  rw [evalAt, MvPolynomial.eval_eval₂]
  have hC : (MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => g.val ij.1 ij.2)).comp MvPolynomial.C =
      RingHom.id K := RingHom.ext fun c => MvPolynomial.eval_C c
  rw [hC, MvPolynomial.eval₂_id, evalAt, SpecialLinearGroup.coe_inv]
  congr 2
  funext ij
  have h := RingHom.map_adjugate (MvPolynomial.eval (fun ij : Fin 2 × Fin 2 => g.val ij.1 ij.2))
    (Matrix.mvPolynomialX (Fin 2) (Fin 2) K)
  rw [Matrix.mvPolynomialX_mapMatrix_eval] at h
  exact congr_fun₂ h ij.1 ij.2

/-- The common zero set in SL₂ of the entry polynomials vanishing on a subgroup
is again a subgroup (X l.1200–1205, 5615–5619). -/
private def polynomialClosure (G : Subgroup SL₂) : Subgroup SL₂ where
  carrier := {g | ∀ P, (∀ x ∈ G, evalAt x P = 0) → evalAt g P = 0}
  one_mem' := fun P hP => hP 1 G.one_mem
  mul_mem' {a b} ha hb := by
    intro P hP
    have hb' (x : SL₂) (hx : x ∈ G) : evalAt (x * b) P = 0 := by
      simpa only [evalAt_subst, mul_one] using
        hb (Matrix.mvPolynomialSubst x.val (1 : SL₂).val P) (fun y hy => by
          simpa only [evalAt_subst, mul_one] using hP _ (G.mul_mem hx hy))
    simpa only [evalAt_subst, one_mul] using
      ha (Matrix.mvPolynomialSubst (1 : SL₂).val b.val P) (fun x hx => by
        simpa only [evalAt_subst, one_mul] using hb' x hx)
  inv_mem' {g} hg := by
    intro P hP
    rw [← evalAt_subst_adjugate]
    exact hg _ (fun x hx => by rw [evalAt_subst_adjugate]; exact hP _ (G.inv_mem hx))

private theorem le_polynomialClosure (G : Subgroup SL₂) : G ≤ polynomialClosure G :=
  fun _ hg _ hP => hP _ hg

private theorem det_relation (A : SL₂) :
    A.val 0 0 * A.val 1 1 - A.val 0 1 * A.val 1 0 = 1 :=
  (Matrix.det_fin_two A.val).symm.trans A.det_coe

private theorem conj_diagonal_product (g : SL₂) (t : Kˣ) :
    let a := g.val 0 0
    let b := g.val 0 1
    let c := g.val 1 0
    let d := g.val 1 1
    let B := g * diagonalHom t * g⁻¹
    B.val 0 0 * B.val 1 1 =
      (a * d) ^ 2 + (b * c) ^ 2 - a * d * (b * c) *
        ((t : K) ^ 2 + ((t⁻¹ : Kˣ) : K) ^ 2) := by
  simp [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv, adjugate_fin_two,
    diagonalHom_val, Matrix.mul_apply, Fin.sum_univ_two, Units.val_inv_eq_inv_val]
  field_simp
  ring

private theorem exists_conj_diagonal_product [IsAlgClosed K] (g : SL₂)
    (hg : ∀ i j, g.val i j ≠ 0) (m : K) :
    ∃ t : Kˣ, let B := g * diagonalHom t * g⁻¹; B.val 0 0 * B.val 1 1 = m := by
  let e := g.val 0 0 * g.val 1 1
  let f := g.val 0 1 * g.val 1 0
  let a := e * f
  have ha : a ≠ 0 := mul_ne_zero (mul_ne_zero (hg 0 0) (hg 1 1))
    (mul_ne_zero (hg 0 1) (hg 1 0))
  let p : K[X] := C a * X ^ 2 + C (m - e ^ 2 - f ^ 2) * X + C a
  have hdegree : p.degree = 2 := degree_quadratic ha
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root p (by rw [hdegree]; decide)
  have he : a * u ^ 2 + (m - e ^ 2 - f ^ 2) * u + a = 0 := by
    simpa [Polynomial.IsRoot.def, p] using hu
  have hu0 : u ≠ 0 := fun h => ha (by simpa [h] using he)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 2)
  have hx0 : x ≠ 0 := fun h => hu0 (by simpa [h] using hx.symm)
  refine ⟨Units.mk0 x hx0, ?_⟩
  dsimp only
  rw [conj_diagonal_product]
  simp only [Units.val_mk0, Units.val_inv_eq_inv_val]
  change e ^ 2 + f ^ 2 - a * (x ^ 2 + x⁻¹ ^ 2) = m
  rw [inv_pow, hx]
  field_simp
  linear_combination -he

private theorem diagonal_sandwich_val (s t : Kˣ) (B : SL₂) :
    (diagonalHom s * B * diagonalHom t).val =
      !![(s : K) * B.val 0 0 * (t : K), (s : K) * B.val 0 1 * ((t⁻¹ : Kˣ) : K);
        ((s⁻¹ : Kˣ) : K) * B.val 1 0 * (t : K),
        ((s⁻¹ : Kˣ) : K) * B.val 1 1 * ((t⁻¹ : Kˣ) : K)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SpecialLinearGroup.coe_mul, diagonalHom_val,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem exists_diagonal_sandwich [IsAlgClosed K] (A B : SL₂)
    (hA : ∀ i j, A.val i j ≠ 0) (hm : B.val 0 0 * B.val 1 1 = A.val 0 0 * A.val 1 1) :
    ∃ s t : Kˣ, diagonalHom s * B * diagonalHom t = A := by
  have hn : B.val 0 1 * B.val 1 0 = A.val 0 1 * A.val 1 0 := by
    linear_combination -det_relation B + det_relation A + hm
  have hb0 : B.val 0 0 ≠ 0 := (mul_ne_zero_iff.mp (hm ▸ mul_ne_zero (hA 0 0) (hA 1 1))).1
  have hb1 : B.val 0 1 ≠ 0 := (mul_ne_zero_iff.mp (hn ▸ mul_ne_zero (hA 0 1) (hA 1 0))).1
  let r := A.val 0 0 / B.val 0 0
  let q := A.val 0 1 / B.val 0 1
  have hr : r ≠ 0 := div_ne_zero (hA 0 0) hb0
  have hq : q ≠ 0 := div_ne_zero (hA 0 1) hb1
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (r * q) (by decide : 0 < 2)
  have hx0 : x ≠ 0 := fun h => mul_ne_zero hr hq (by simpa [h] using hx.symm)
  let s := Units.mk0 x hx0
  let t := Units.mk0 (r / x) (div_ne_zero hr hx0)
  let D := diagonalHom s * B * diagonalHom t
  have hD := diagonal_sandwich_val s t B
  change D.val = _ at hD
  have h00 : D.val 0 0 = A.val 0 0 := by
    rw [hD]
    change x * B.val 0 0 * (r / x) = _
    dsimp [r]
    field_simp
  have h01 : D.val 0 1 = A.val 0 1 := by
    rw [hD]
    change x * B.val 0 1 * ((t⁻¹ : Kˣ) : K) = _
    rw [Units.val_inv_eq_inv_val]
    change x * B.val 0 1 * (r / x)⁻¹ = _
    rw [inv_div, show x * B.val 0 1 * (x / r) = x ^ 2 * B.val 0 1 / r by ring, hx]
    dsimp [r, q]
    field_simp [hA 0 0]
  have hdiag : D.val 0 0 * D.val 1 1 = B.val 0 0 * B.val 1 1 := by
    rw [hD]
    change ((s : K) * B.val 0 0 * (t : K)) *
      (((s⁻¹ : Kˣ) : K) * B.val 1 1 * ((t⁻¹ : Kˣ) : K)) = _
    simp only [Units.val_inv_eq_inv_val]
    field_simp
  have hoffdiag : D.val 0 1 * D.val 1 0 = B.val 0 1 * B.val 1 0 := by
    linear_combination -det_relation D + det_relation B + hdiag
  refine ⟨s, t, Subtype.ext ?_⟩
  change D.val = A.val
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · change D.val 1 0 = A.val 1 0
    exact mul_left_cancel₀ (hA 0 1) (by rw [← h01, hoffdiag, hn, h01])
  · change D.val 1 1 = A.val 1 1
    exact mul_left_cancel₀ (hA 0 0) (by rw [← h00, hdiag, hm, h00])

/-- The subset where every entry is nonzero tests polynomial vanishing on SL₂.
For each matrix, the product of two parameterized opposite shears is the identity
at zero and makes every entry nonzero away from finitely many parameters
(X l.1200–1205, 5615–5619). -/
private theorem evalAt_eq_zero_of_all_entries_ne_zero [Infinite K] (P : Poly)
    (hP : ∀ g : SL₂, (∀ i j, g.val i j ≠ 0) → evalAt g P = 0) (A : SL₂) :
    evalAt A P = 0 := by
  let V (x : K) : SL₂ := ⟨!![1 + x ^ 2, x; x, 1], by rw [det_fin_two_of]; ring⟩
  let B (x : K) : SL₂ := A * V x
  let p (i j : Fin 2) : K[X] :=
    if j = 0 then C (A.val i 0) * X ^ 2 + C (A.val i 1) * X + C (A.val i 0)
    else C (A.val i 0) * X + C (A.val i 1)
  have hentry (x : K) (i j : Fin 2) : (p i j).eval x = (B x).val i j := by
    change (p i j).eval x = (A.val * (V x).val) i j
    fin_cases j <;> simp [p, V, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hrow (i : Fin 2) : ¬ (A.val i 0 = 0 ∧ A.val i 1 = 0) := by
    rintro ⟨h0, h1⟩
    have hd := det_relation A
    fin_cases i
    · change A.val 0 0 = 0 at h0
      change A.val 0 1 = 0 at h1
      simp [h0, h1] at hd
    · change A.val 1 0 = 0 at h0
      change A.val 1 1 = 0 at h1
      simp [h0, h1] at hd
  have hp (i j : Fin 2) : p i j ≠ 0 := by
    intro he
    have h0 := congrArg (fun q : K[X] => q.coeff 0) he
    have h1 := congrArg (fun q : K[X] => q.coeff 1) he
    apply hrow i
    fin_cases j
    · exact ⟨by simpa [p, coeff_C_mul_X_pow, coeff_C_mul_X] using h0,
        by simpa [p, coeff_C_mul_X_pow, coeff_C_mul_X] using h1⟩
    · exact ⟨by simpa [p, coeff_C_mul_X] using h1,
        by simpa [p, coeff_C_mul_X] using h0⟩
  let q := MvPolynomial.eval₂ Polynomial.C (fun ij => p ij.1 ij.2) P
  have hq (x : K) : q.eval x = evalAt (B x) P := by
    change Polynomial.evalRingHom x (MvPolynomial.eval₂ Polynomial.C _ P) = _
    rw [MvPolynomial.eval₂_comp_left]
    have hC : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id K :=
      RingHom.ext fun c => Polynomial.eval_C
    rw [hC, MvPolynomial.eval₂_id]
    simp [Function.comp_def, evalAt, hentry]
  let r : K[X] := ∏ ij : Fin 2 × Fin 2, p ij.1 ij.2
  have hr : r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ij _ => hp ij.1 ij.2
  have hqr : q * r = 0 := Polynomial.zero_of_eval_zero _ fun x => by
    rw [eval_mul, hq, mul_eq_zero]
    by_cases h : r.eval x = 0
    · exact Or.inr h
    · refine Or.inl (hP _ fun i j => ?_)
      have he : (∏ ij : Fin 2 × Fin 2, (p ij.1 ij.2).eval x) ≠ 0 := by
        simpa only [r, eval_prod] using h
      rw [← hentry]
      exact Finset.prod_ne_zero_iff.mp he (i, j) (Finset.mem_univ _)
  have hq0 : q = 0 := (mul_eq_zero.mp hqr).resolve_right hr
  have hB : B 0 = A := by
    have he : V 0 = (1 : SL₂) := by
      apply Subtype.ext
      change !![1 + (0 : K) ^ 2, 0; 0, 1] = (1 : Matrix (Fin 2) (Fin 2) K)
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    exact (congrArg (A * ·) he).trans (mul_one A)
  rw [← hB, ← hq, hq0, eval_zero]

private theorem zariski_dense_of_torus [IsAlgClosed K] (G : Subgroup SL₂)
    (htorus : ∀ t : Kˣ, diagonalHom t ∈ polynomialClosure G)
    (hline : ∀ i : Fin 2, ∃ g ∈ G, g.val (1 - i) i ≠ 0)
    (hpair : ∃ g ∈ G, ¬ PreservesCoordinatePair g)
    (P : Poly) (hP : ∀ g ∈ G, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0)
    (A : SL₂) : MvPolynomial.eval (fun ij => A.val ij.1 ij.2) P = 0 := by
  let H := polynomialClosure G
  have hGH : G ≤ H := le_polynomialClosure G
  obtain ⟨g, hg, hg0⟩ := exists_all_entries_ne_zero H htorus
    (fun i => let ⟨b, hb, hb0⟩ := hline i; ⟨b, hGH hb, hb0⟩)
    (let ⟨b, hb, hb0⟩ := hpair; ⟨b, hGH hb, hb0⟩)
  refine evalAt_eq_zero_of_all_entries_ne_zero P (fun a ha => ?_) A
  obtain ⟨t, ht⟩ := exists_conj_diagonal_product g hg0 (a.val 0 0 * a.val 1 1)
  let B := g * diagonalHom t * g⁻¹
  obtain ⟨u, v, huv⟩ := exists_diagonal_sandwich a B ha ht
  have hB : B ∈ H := H.mul_mem (H.mul_mem hg (htorus t)) (H.inv_mem hg)
  have hA : a ∈ H := huv ▸ H.mul_mem (H.mul_mem (htorus u) hB) (htorus v)
  exact hA P hP

/-- In an eigenbasis, an infinite-order diagonal element and the two line
exclusions suffice for polynomial density. The closure contains the diagonal
torus by Laurent interpolation and a mixing matrix by the subgroup test. The
diagonal double cosets of its conjugate torus then cover the open set where all
four entries are nonzero (X l.1195–1207, 1529–1535, 5615–5619). -/
theorem zariski_dense_of_diagonal [IsAlgClosed K] (G : Subgroup SL₂)
    {z : Kˣ} (hz : ¬ IsOfFinOrder z) (hd : diagonalHom z ∈ G)
    (hline : ∀ i : Fin 2, ∃ g ∈ G, g.val (1 - i) i ≠ 0)
    (hpair : ∃ g ∈ G, ¬ PreservesCoordinatePair g)
    (P : Poly) (hP : ∀ g ∈ G, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0)
    (A : SL₂) : MvPolynomial.eval (fun ij => A.val ij.1 ij.2) P = 0 :=
  zariski_dense_of_torus G
    (fun t f hf => eval_diagonal_eq_zero_of_eval_powers hz f
      (fun n => hf _ (G.pow_mem hd n)) t) hline hpair P hP A

/-- Over an algebraically closed field, an SL₂ element with trace square
different from four is diagonal in a determinant-one eigenbasis
(X l.1195–1207, 1529–1535). -/
private theorem exists_diagonalize [IsAlgClosed K] (a : SL₂) (ha : SL2.tr a ^ 2 ≠ 4) :
    ∃ S : SL₂, ∃ z : Kˣ, S⁻¹ * a * S = diagonalHom z := by
  classical
  obtain ⟨z, v, hv0, hv⟩ := exists_eigenvector a.val
  let f : Module.End K (Fin 2 → K) := a.val.mulVecLin
  have hv' : f.HasEigenvector z v := ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩
  have hchar : z ^ 2 - SL2.tr a * z + 1 = 0 := by
    have he : a.val.mulVecLin.charpoly.IsRoot z :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly f z).mp
        (Module.End.hasEigenvalue_of_hasEigenvector hv')
    rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_fin_two, a.det_coe] at he
    simpa only [Polynomial.IsRoot.def, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
      eval_C, SL2.tr] using he
  have hz0 : z ≠ 0 := fun h => by simp [h] at hchar
  have htr : SL2.tr a = z + z⁻¹ := by
    apply mul_right_cancel₀ hz0
    rw [add_mul, inv_mul_cancel₀ hz0]
    linear_combination -hchar
  have hzne : z ≠ z⁻¹ := fun he => ha (by
    have hz2 : z ^ 2 = 1 := (pow_two z).trans
      ((congrArg (· * z) he).trans (inv_mul_cancel₀ hz0))
    rw [htr, ← he, ← two_mul, mul_pow, hz2]
    norm_num)
  have hz' : f.HasEigenvalue z⁻¹ := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly f _).mpr
    change (a.val.mulVecLin.charpoly).IsRoot _
    rw [Matrix.charpoly_mulVecLin, Matrix.charpoly_fin_two, a.det_coe]
    change (X ^ 2 - C a.val.trace * X + C (1 : K)).eval z⁻¹ = 0
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    change z⁻¹ ^ 2 - SL2.tr a * z⁻¹ + 1 = 0
    rw [htr, add_mul, mul_inv_cancel₀ hz0, ← pow_two]
    ring
  obtain ⟨w, hw⟩ := hz'.exists_hasEigenvector
  have hw' : a.val *ᵥ w = z⁻¹ • w := hw.apply_eq_smul
  let μ : Fin 2 → K := ![z, z⁻¹]
  let V : Fin 2 → Fin 2 → K := ![v, w]
  have hμ : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [μ, hzne.symm]
  have hV : ∀ i, f.HasEigenvector (μ i) (V i) := by
    intro i
    fin_cases i
    · exact hv'
    · exact hw
  have hlin := f.eigenvectors_linearIndependent' μ hμ V hV
  let b := basisOfPiSpaceOfLinearIndependent hlin
  let e := Pi.basisFun K (Fin 2)
  let T := e.toMatrix b
  let d := T.det
  have hd : d ≠ 0 := Matrix.det_ne_zero_of_left_inverse (b.toMatrix_mul_toMatrix_flip e)
  have hb : (b : Fin 2 → Fin 2 → K) = V := coe_basisOfPiSpaceOfLinearIndependent hlin
  have hT : T = !![v 0, w 0; v 1, w 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, e, Module.Basis.toMatrix_apply, hb, V]
  have hd' : d = v 0 * w 1 - w 0 * v 1 := by
    rw [show d = T.det from rfl, hT, det_fin_two_of]
  let S : SL₂ := ⟨!![v 0, d⁻¹ * w 0; v 1, d⁻¹ * w 1], by
    rw [det_fin_two_of]
    field_simp
    linear_combination -hd'⟩
  let u := Units.mk0 z hz0
  have hS0 : S.val *ᵥ Pi.single 0 1 = v := by
    ext i
    fin_cases i <;> simp [S]
  have hS1 : S.val *ᵥ Pi.single 1 1 = d⁻¹ • w := by
    ext i
    fin_cases i <;> simp [S]
  have hD0 : (diagonalHom u).val *ᵥ Pi.single 0 1 = z • Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp [diagonalHom_val, u]
  have hD1 : (diagonalHom u).val *ᵥ Pi.single 1 1 = z⁻¹ • Pi.single 1 1 := by
    ext i
    fin_cases i <;> simp [diagonalHom_val, u]
  have hcomm : a * S = S * diagonalHom u := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    simp only [SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    fin_cases i
    · change a.val *ᵥ (S.val *ᵥ Pi.single 0 1) =
        S.val *ᵥ ((diagonalHom u).val *ᵥ Pi.single 0 1)
      rw [hS0, hD0, Matrix.mulVec_smul, hS0, hv]
    · change a.val *ᵥ (S.val *ᵥ Pi.single 1 1) =
        S.val *ᵥ ((diagonalHom u).val *ᵥ Pi.single 1 1)
      rw [hS1, hD1, Matrix.mulVec_smul, Matrix.mulVec_smul, hS1, hw', smul_comm]
  exact ⟨S, u, by rw [mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel, one_mul]⟩

private def coordinate (i : Fin 2) : Fin 2 → K := Pi.single i 1

private theorem mulVec_coordinate_eq_smul (g : SL₂) {i j : Fin 2}
    (h : g.val (1 - j) i = 0) : g.val *ᵥ coordinate i = g.val j i • coordinate j := by
  ext k
  rw [coordinate, Matrix.mulVec_single_one]
  fin_cases j <;> fin_cases k
  · simp [coordinate, Matrix.col_apply]
  · change g.val 1 i = 0 at h
    simpa [coordinate, Matrix.col_apply] using h
  · change g.val 0 i = 0 at h
    simpa [coordinate, Matrix.col_apply] using h
  · simp [coordinate, Matrix.col_apply]

private theorem mulVec_frame_eq_smul (S g : SL₂) {i j : Fin 2}
    (h : (S⁻¹ * g * S).val (1 - j) i = 0) :
    g.val *ᵥ (S.val *ᵥ coordinate i) =
      (S⁻¹ * g * S).val j i • (S.val *ᵥ coordinate j) := by
  have he : S * (S⁻¹ * g * S) = g * S := by group
  calc
    g.val *ᵥ (S.val *ᵥ coordinate i) =
        S.val *ᵥ ((S⁻¹ * g * S).val *ᵥ coordinate i) := by
      simp only [Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, he]
    _ = _ := by rw [mulVec_coordinate_eq_smul _ h, Matrix.mulVec_smul]

private theorem zariski_dense_of_torus_in_frame [IsAlgClosed K] (G : Subgroup SL₂)
    (S : SL₂)
    (htorus : ∀ t : Kˣ, diagonalHom t ∈ polynomialClosure (G.map (MulAut.conj S⁻¹).toMonoidHom))
    (hline : ¬ ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : K, g.val *ᵥ v = c • v)
    (hpair : ¬ ∃ v w : Fin 2 → K, LinearIndependent K ![v, w] ∧ ∀ g ∈ G,
      ((∃ c : K, g.val *ᵥ v = c • v) ∧ ∃ c : K, g.val *ᵥ w = c • w) ∨
        ((∃ c : K, g.val *ᵥ v = c • w) ∧ ∃ c : K, g.val *ᵥ w = c • v))
    (P : Poly) (hP : ∀ g ∈ G, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0)
    (A : SL₂) : MvPolynomial.eval (fun ij => A.val ij.1 ij.2) P = 0 := by
  let G' := G.map (MulAut.conj S⁻¹).toMonoidHom
  have hmem (g : SL₂) (hg : g ∈ G) : S⁻¹ * g * S ∈ G' :=
    ⟨g, hg, by simp⟩
  let v (i : Fin 2) := S.val *ᵥ coordinate i
  have hlin : LinearIndependent K v := by
    have hi : Function.Injective S.val.mulVecLin :=
      Matrix.mulVec_injective_of_isUnit (SpecialLinearGroup.toGL S).isUnit
    have hv : v = S.val.mulVecLin ∘ (Pi.basisFun K (Fin 2) : Fin 2 → Fin 2 → K) := by
      funext i
      simp [v, coordinate]
    rw [hv]
    exact (Pi.basisFun K (Fin 2)).linearIndependent.map' S.val.mulVecLin
      (LinearMap.ker_eq_bot.mpr hi)
  have hline' (i : Fin 2) : ∃ g ∈ G', g.val (1 - i) i ≠ 0 := by
    by_contra! h
    exact hline ⟨v i, hlin.ne_zero i, fun g hg =>
      ⟨_, mulVec_frame_eq_smul S g (h _ (hmem g hg))⟩⟩
  have hpair' : ∃ g ∈ G', ¬ PreservesCoordinatePair g := by
    by_contra! h
    have hv : ![v 0, v 1] = v := by
      funext i
      fin_cases i <;> rfl
    refine hpair ⟨v 0, v 1, hv.symm ▸ hlin, fun g hg => ?_⟩
    rcases h _ (hmem g hg) with ⟨h01, h10⟩ | ⟨h00, h11⟩
    · exact Or.inl ⟨⟨_, mulVec_frame_eq_smul S g h10⟩, ⟨_, mulVec_frame_eq_smul S g h01⟩⟩
    · exact Or.inr ⟨⟨_, mulVec_frame_eq_smul S g h00⟩, ⟨_, mulVec_frame_eq_smul S g h11⟩⟩
  let Q := Matrix.mvPolynomialSubst S.val (S⁻¹).val P
  have htransport (g : SL₂) : S * (S⁻¹ * g * S) * S⁻¹ = g := by group
  have hQ : ∀ g ∈ G', evalAt g Q = 0 := by
    rintro g ⟨x, hx, rfl⟩
    have hm : (MulAut.conj S⁻¹).toMonoidHom x = S⁻¹ * x * S := by simp
    change evalAt ((MulAut.conj S⁻¹).toMonoidHom x) (Matrix.mvPolynomialSubst S.val (S⁻¹).val P) = 0
    rw [hm, evalAt_subst, htransport]
    exact hP x hx
  have hh : evalAt (S⁻¹ * A * S) Q = 0 :=
    zariski_dense_of_torus G' htorus hline' hpair' Q hQ _
  change evalAt A P = 0
  simpa only [Q, evalAt_subst, htransport] using hh

/-- A subgroup of SL₂ over an algebraically closed field is polynomially dense
if it contains an infinite-order element of trace square different from four
and fixes neither a geometric line nor an unordered pair of geometric lines.
The trace condition gives a split regular element in every characteristic
(X l.1195–1207, 1529–1535, 5615–5619). -/
theorem zariski_dense_of_regular_infinite_order [IsAlgClosed K] (G : Subgroup SL₂)
    {a : SL₂} (ha : a ∈ G) (hreg : SL2.tr a ^ 2 ≠ 4) (hinf : ¬ IsOfFinOrder a)
    (hline : ¬ ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : K, g.val *ᵥ v = c • v)
    (hpair : ¬ ∃ v w : Fin 2 → K, LinearIndependent K ![v, w] ∧ ∀ g ∈ G,
      ((∃ c : K, g.val *ᵥ v = c • v) ∧ ∃ c : K, g.val *ᵥ w = c • w) ∨
        ((∃ c : K, g.val *ᵥ v = c • w) ∧ ∃ c : K, g.val *ᵥ w = c • v))
    (P : Poly) (hP : ∀ g ∈ G, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0)
    (A : SL₂) : MvPolynomial.eval (fun ij => A.val ij.1 ij.2) P = 0 := by
  obtain ⟨S, z, hz⟩ := exists_diagonalize a hreg
  let G' := G.map (MulAut.conj S⁻¹).toMonoidHom
  have hmem (g : SL₂) (hg : g ∈ G) : S⁻¹ * g * S ∈ G' :=
    ⟨g, hg, by simp⟩
  have hzinf : ¬ IsOfFinOrder z := by
    intro hfinite
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfinite
    have hD : diagonalHom z ^ n = 1 := by rw [← map_pow, hpow, map_one]
    have ha' : a = MulAut.conj S (diagonalHom z) := by
      rw [MulAut.conj_apply, ← hz]
      group
    exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [ha', ← map_pow, hD, map_one]⟩)
  exact zariski_dense_of_torus_in_frame G S
    (fun t f hf => eval_diagonal_eq_zero_of_eval_powers hzinf f
      (fun n => hf _ (G'.pow_mem (hz ▸ hmem a ha) n)) t)
    hline hpair P hP A

/-- After clearing the Laurent denominator on any conjugate of the diagonal torus,
the univariate degree has a bound independent of the conjugating matrix. Using
generic coefficients before specialization gives a single degree bound. -/
private theorem exists_torus_test_polynomial (P : Poly) :
    ∃ N : ℕ, ∀ S : SL₂, ∃ (n : ℕ) (p : K[X]), p.natDegree ≤ N ∧
      ∀ t : Kˣ, p.eval (t : K) = evalAt (S * diagonalHom t * S⁻¹) P * (t : K) ^ n := by
  let R := MvPolynomial (Bool × (Fin 2 × Fin 2)) K
  let B (b : Bool) : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R) :=
    fun i j => LaurentPolynomial.C (MvPolynomial.X (b, i, j))
  let D : Matrix (Fin 2) (Fin 2) (LaurentPolynomial R) :=
    !![LaurentPolynomial.T 1, 0; 0, LaurentPolynomial.T (-1)]
  let q := MvPolynomial.eval₂ (LaurentPolynomial.C.comp MvPolynomial.C)
    (fun ij => (B false * D * B true) ij.1 ij.2) P
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow q
  refine ⟨p.natDegree, fun S => ?_⟩
  let ev : R →+* K := MvPolynomial.eval
    (fun ij => if ij.1 then (S⁻¹).val ij.2.1 ij.2.2 else S.val ij.2.1 ij.2.2)
  refine ⟨n, p.map ev, Polynomial.natDegree_map_le, fun t => ?_⟩
  rw [Polynomial.eval_map, ← LaurentPolynomial.eval₂_toLaurent (x := t), hp,
    map_mul, LaurentPolynomial.eval₂_T_n]
  congr 1
  rw [show q = MvPolynomial.eval₂ (LaurentPolynomial.C.comp MvPolynomial.C)
    (fun ij => (B false * D * B true) ij.1 ij.2) P from rfl, MvPolynomial.eval₂_comp_left]
  rw [show (LaurentPolynomial.eval₂ ev t).comp
    (LaurentPolynomial.C.comp MvPolynomial.C) = RingHom.id K from
      RingHom.ext fun c => (LaurentPolynomial.eval₂_C ev t _).trans (MvPolynomial.eval_C c),
    MvPolynomial.eval₂_id, evalAt]
  congr 2
  exact
    let e := LaurentPolynomial.eval₂ ev t
    have hB (b : Bool) : (B b).map e = if b then (S⁻¹).val else S.val :=
      Matrix.ext fun i j =>
        (LaurentPolynomial.eval₂_C ev t _).trans
          ((MvPolynomial.eval_X (b, i, j)).trans (by cases b <;> rfl))
    have hD : D.map e = (diagonalHom t).val := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D, e, diagonalHom_val, LaurentPolynomial.eval₂_T]
    have hM : (B false * D * B true).map e = (S * diagonalHom t * S⁻¹).val := by
      rw [Matrix.map_mul, Matrix.map_mul, hB, hB, hD]
      rfl
    funext fun ij => congr_fun₂ hM ij.1 ij.2

private theorem polynomial_zero_of_eval_unit_powers (p : K[X]) (z : Kˣ)
    (hz : orderOf z = 0 ∨ p.natDegree < orderOf z)
    (hp : ∀ i : ℕ, p.eval ((z ^ i : Kˣ) : K) = 0) : p = 0 := by
  classical
  by_contra hp0
  exact
    let e (i : ℕ) : K := ((z ^ i : Kˣ) : K)
    let s := Finset.range (p.natDegree + 1)
    have he : Set.InjOn e (↑s : Set ℕ) :=
      fun i hi j hj hij => hz.elim
        (fun hz0 => injective_pow_iff_not_isOfFinOrder.mpr
          (orderOf_eq_zero_iff.mp hz0) (Units.val_injective hij))
        (fun hzlarge => pow_injOn_Iio_orderOf
          (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hzlarge)
          (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hzlarge)
          (Units.val_injective hij))
    have hs : (s.image e).val ⊆ p.roots := fun x hx =>
      let ⟨i, _, hi⟩ := Finset.mem_image.mp (show x ∈ s.image e from hx)
      (Polynomial.mem_roots hp0).mpr (hi ▸ hp i)
    Nat.not_succ_le_self _ (by
      simpa only [Finset.card_image_of_injOn he, s, Finset.card_range] using
        Polynomial.card_le_degree_of_subset_roots hs)


private theorem exists_diagonalize_with_order_bound [IsAlgClosed K] (G : Subgroup SL₂)
    [Infinite G] (hline : ¬ ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : K, g.val *ᵥ v = c • v)
    (N : ℕ) :
    ∃ (g : G) (S : SL₂) (z : Kˣ), S⁻¹ * g.val * S = diagonalHom z ∧
      (orderOf z = 0 ∨ N < orderOf z) := by
  let m := (N + 1).factorial
  have : NeZero m := ⟨Nat.factorial_ne_zero _⟩
  let p : K[X] := X ^ 2 - C 4
  let f (z : Kˣ) : K := (z : K) + ((z⁻¹ : Kˣ) : K)
  let bad := p.rootSet K ∪ Set.range (fun z : rootsOfUnity m K => f z.val)
  have hfinite : bad.Finite := (Polynomial.rootSet_finite p K).union (Set.finite_range _)
  have hex : ∃ g : G, SL2.tr g.val ∉ bad := by
    by_contra! h
    exact (not_finite_iff_infinite.mpr (inferInstance : Infinite G))
      (finite_of_finite_trace G hline (hfinite.subset (Set.range_subset_iff.mpr h)))
  obtain ⟨g, hg⟩ := hex
  have hreg : SL2.tr g.val ^ 2 ≠ 4 := fun h =>
    hg (Or.inl (Polynomial.mem_rootSet.mpr
      ⟨X_pow_sub_C_ne_zero (by decide : 0 < 2) _, by simp [p, h]⟩))
  obtain ⟨S, z, hz⟩ := exists_diagonalize g.val hreg
  refine ⟨g, S, z, hz, ?_⟩
  by_contra! h
  exact
    have hzpow : z ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (Nat.dvd_factorial (Nat.pos_of_ne_zero h.1) (h.2.trans (Nat.le_succ N)))
    have htr : SL2.tr g.val = f z := by
      simpa [SL2.tr, Matrix.trace_fin_two, diagonalHom_val, f] using
        (show SL2.tr g.val = SL2.tr (diagonalHom z) from
          (SL2.tr_conj g.val S⁻¹).symm.trans
            (by simpa only [inv_inv] using congrArg SL2.tr hz))
    hg (Or.inr ⟨⟨z, (mem_rootsOfUnity m z).mpr hzpow⟩, htr.symm⟩)

/-- An infinite subgroup of SL₂ over an algebraically closed field is polynomially
dense if it preserves neither a line nor an unordered pair of lines. The vanishing
ideal is finitely generated. A regular element with sufficiently many distinct
powers forces the generators to vanish on its eigenbasis torus. This also works in
positive characteristic over fields where every element has finite order
(X l.1195–1207, 1529–1535). -/
theorem zariski_dense_of_infinite [IsAlgClosed K] (G : Subgroup SL₂) [Infinite G]
    (hline : ¬ ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : K, g.val *ᵥ v = c • v)
    (hpair : ¬ ∃ v w : Fin 2 → K, LinearIndependent K ![v, w] ∧ ∀ g ∈ G,
      ((∃ c : K, g.val *ᵥ v = c • v) ∧ ∃ c : K, g.val *ᵥ w = c • w) ∨
        ((∃ c : K, g.val *ᵥ v = c • w) ∧ ∃ c : K, g.val *ᵥ w = c • v))
    (P : Poly) (hP : ∀ g ∈ G, MvPolynomial.eval (fun ij => g.val ij.1 ij.2) P = 0)
    (A : SL₂) : MvPolynomial.eval (fun ij => A.val ij.1 ij.2) P = 0 := by
  classical
  let ev (g : SL₂) : Poly →+* K := MvPolynomial.eval (fun ij => g.val ij.1 ij.2)
  let I : Ideal Poly := ⨅ g : G, RingHom.ker (ev g.val)
  have hI (Q : Poly) : Q ∈ I ↔ ∀ g ∈ G, evalAt g Q = 0 := by
    simp only [I, Ideal.mem_iInf, RingHom.mem_ker, Subtype.forall, evalAt, ev]
  obtain ⟨s, hs⟩ := I.fg_of_isNoetherianRing
  choose N hN using fun Q : s => exists_torus_test_polynomial Q.val
  let bound := Finset.univ.sup N
  obtain ⟨g, S, z, hdiag, hz⟩ := exists_diagonalize_with_order_bound G hline bound
  have hg : g.val = MulAut.conj S (diagonalHom z) := by
    rw [MulAut.conj_apply, ← hdiag]
    group
  have hpow (i : ℕ) : S * diagonalHom (z ^ i) * S⁻¹ = g.val ^ i := calc
    _ = MulAut.conj S ((diagonalHom z) ^ i) := by rw [map_pow, MulAut.conj_apply]
    _ = _ := by rw [map_pow, ← hg]
  have hT (t : Kˣ) : S * diagonalHom t * S⁻¹ ∈ polynomialClosure G := by
    intro Q hQ
    exact
      have hker : I ≤ RingHom.ker (ev (S * diagonalHom t * S⁻¹)) :=
        hs ▸ Ideal.span_le.mpr (fun f hf =>
          let ⟨n, p, hdeg, heval⟩ := hN ⟨f, hf⟩ S
          have hG : ∀ x ∈ G, evalAt x f = 0 :=
            (hI f).mp (hs ▸ Ideal.subset_span hf)
          have hle : N ⟨f, hf⟩ ≤ bound := Finset.le_sup (Finset.mem_univ (⟨f, hf⟩ : s))
          have hzero : p = 0 := polynomial_zero_of_eval_unit_powers p z
            (hz.imp id (lt_of_le_of_lt (hdeg.trans hle)))
            (fun i => by rw [heval, hpow, hG _ (G.pow_mem g.property i), zero_mul])
          have ht : evalAt (S * diagonalHom t * S⁻¹) f * (t : K) ^ n = 0 := by
            rw [← heval, hzero, eval_zero]
          (mul_eq_zero.mp ht).resolve_right (pow_ne_zero _ t.ne_zero))
      hker ((hI Q).mpr hQ)
  refine zariski_dense_of_torus_in_frame G S (fun t Q hQ => ?_) hline hpair P hP A
  let R := Matrix.mvPolynomialSubst (S⁻¹).val S.val Q
  have hR (a : SL₂) (ha : a ∈ G) : evalAt a R = 0 := by
    rw [show R = _ from rfl, evalAt_subst]
    exact hQ _ ⟨a, ha, by simp⟩
  simpa only [R, evalAt_subst, show S⁻¹ * (S * diagonalHom t * S⁻¹) * S = diagonalHom t by group]
    using hT t R hR

end ExoticS4.Characters.TranscendentalDensity
