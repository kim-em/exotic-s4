module

public import ExoticS4.Paper.Characters.MatchingQuartic
import all TauCeti.FieldTheory.RatFunc.Transcendental
public import ExoticS4.Paper.Characters.QuarticJacobian
public import ExoticS4.Paper.Characters.MatchingSpreading

/-!
# The generic point of the matching surface

The polynomial independence test produces an embedding of the quartic function field
into the parameter field of a family, as used at X 1262–1265 and 1308–1309.
-/

@[expose] public section

open Polynomial TauCeti
open scoped IntermediateField Matrix

namespace ExoticS4.Characters.External

open ExoticS4.Certificate

variable {k F : Type*} [Field k] [Field F]

private theorem map_xy (φ : k →+* F) (q h t : k) (i : Fin 2) :
    φ (xy q h t i) = xy (φ q) (φ h) (φ t) i := by
  fin_cases i <;>
    simp [xy, x₀, y₀, b, tr, Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_inv_matrix_entry,
      map_inv₀, map_div₀, map_ofNat]

private theorem map_quarticAt (φ : k →+* F) (q Q h H' t : k) :
    φ ∘ quarticAt q Q h H' t =
      quarticAt (φ q) (φ Q) (φ h) (φ H') (φ t) := by
  funext i
  fin_cases i <;>
    simp [quarticAt, a₄, a₃, a₂, a₁, a₀, A, B, α, β, γ, ε, x, y,
      map_inv_matrix_entry, map_xy, tr, map_inv₀, map_div₀, map_ofNat]

/-- Evaluating the quartic gives the right-hand side of the matching equation (X 1236–1247). -/
theorem eval_quarticAt (q Q h H' t u : k) :
    (quarticAt q Q h H' t).dehomogenize.eval u =
      a₄ q Q h H' t * u ^ 4 + a₃ q Q h H' t * u ^ 3 + a₂ q Q h H' t * u ^ 2 +
        a₁ q Q h H' t * u + a₀ q Q h H' t := by
  simp only [quarticAt, BinaryQuartic.dehomogenize_def, eval_add, eval_mul, eval_pow,
    eval_C, eval_X]
  rfl

variable [Algebra k F] {T U : F}

private theorem transcendental_right (htu : AlgebraicIndependent k ![T, U]) :
    letI := ratFuncAlgebraOfTranscendental (htu.transcendental 0)
    Transcendental (RatFunc k) U := by
  let : Algebra (RatFunc k) F := ratFuncAlgebraOfTranscendental (htu.transcendental 0)
  let e : RatFunc k ≃ₐ[k] k⟮T⟯ :=
    RatFunc.algEquivOfTranscendental T (htu.transcendental 0)
  have hU := transcendental_other_coordinate (v := ![T, U]) htu (by decide : (0 : Fin 2) ≠ 1)
  change Transcendental k⟮T⟯ U at hU
  exact (transcendental_ringHom_iff_of_comp_eq (R := RatFunc k) (S := k⟮T⟯)
    (A := F) (B := F) e.toRingEquiv (RingHom.id F)
    Function.injective_id (RingHom.ext fun _ ↦ rfl)).mp hU

private theorem polynomial_to_parameter_field {K : Type*} [Field K] [Algebra K F]
    {u : F} (hu : Transcendental K u) (p : K[X]) :
    letI := ratFuncAlgebraOfTranscendental hu
    algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) p) = aeval u p := by
  let : Algebra (RatFunc K) F := ratFuncAlgebraOfTranscendental hu
  rw [algebraMap_ratFuncAlgebraOfTranscendental_apply,
    RatFunc.algEquivOfTranscendental_algebraMap]
  exact (aeval_algHom_apply K⟮u⟯.val _ _).symm

/-- Independent coordinates on the degree-36 locus give an embedding of the matching
function field into the original parameter field (X 1262–1265 and 1308–1309). -/
theorem matching_family_embedding {q Q h H' : k}
    (hdeg : max (jInvariant q Q h H').num.natDegree (jInvariant q Q h H').denom.natDegree = 36)
    (htu : AlgebraicIndependent k ![T, U])
    {W : F} (hsurf : W ^ 2 = (quarticAt (algebraMap k F q) (algebraMap k F Q)
      (algebraMap k F h) (algebraMap k F H') T).dehomogenize.eval U) :
    let f := matchingQuartic q Q h H'
    ∃ e : QuarticFiber.FunctionField f →ₐ[k] F,
      Function.Injective e ∧ e (algebraMap (RatFunc (RatFunc k)) (QuarticFiber.FunctionField f)
        (RatFunc.C RatFunc.X)) = T ∧
      e (algebraMap (RatFunc (RatFunc k)) (QuarticFiber.FunctionField f) RatFunc.X) = U ∧
      e (QuarticFiber.root f) = W := by
  let hT : Transcendental k T := htu.transcendental 0
  let : Algebra (RatFunc k) F := ratFuncAlgebraOfTranscendental hT
  let : IsScalarTower k (RatFunc k) F := isScalarTower_ratFuncAlgebraOfTranscendental hT
  let hU := transcendental_right htu
  let : Algebra (RatFunc (RatFunc k)) F := ratFuncAlgebraOfTranscendental hU
  let : IsScalarTower (RatFunc k) (RatFunc (RatFunc k)) F :=
    isScalarTower_ratFuncAlgebraOfTranscendental hU
  let : IsScalarTower k (RatFunc (RatFunc k)) F :=
    IsScalarTower.to₁₃₄ k (RatFunc k) (RatFunc (RatFunc k)) F
  let f := matchingQuartic q Q h H'
  let : Fact (Irreducible (QuarticFiber.equation f)) :=
    ⟨QuarticFiber.irreducible_equation (matchingQuartic_disc_ne_zero hdeg)⟩
  let e := IsScalarTower.toAlgHom k (RatFunc (RatFunc k)) F
  have hf : (QuarticFiber.equation f).eval₂ e W = 0 := by
    simp only [QuarticFiber.equation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    change W ^ 2 - algebraMap (RatFunc (RatFunc k)) F
      (algebraMap (RatFunc k)[X] (RatFunc (RatFunc k)) f.dehomogenize) = 0
    rw [polynomial_to_parameter_field hU, aeval_def, ← eval_map,
      ← BinaryQuartic.dehomogenize_comp]
    change W ^ 2 - (BinaryQuartic.dehomogenize
      ((algebraMap (RatFunc k) F) ∘ quarticAt (RatFunc.C q) (RatFunc.C Q)
        (RatFunc.C h) (RatFunc.C H') RatFunc.X)).eval U = 0
    rw [map_quarticAt, algebraMap_ratFuncAlgebraOfTranscendental_X hT]
    simp only [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply k (RatFunc k) F]
    rw [hsurf, sub_self]
  refine ⟨AdjoinRoot.liftAlgHom _ e W hf, (AdjoinRoot.liftAlgHom _ e W hf).injective,
    ?_, ?_, AdjoinRoot.liftAlgHom_root ..⟩
  · rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of]
    change algebraMap (RatFunc (RatFunc k)) F (RatFunc.C RatFunc.X) = T
    rw [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply,
      algebraMap_ratFuncAlgebraOfTranscendental_X hT]
  · rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of]
    exact algebraMap_ratFuncAlgebraOfTranscendental_X hU

section Covariants

open QuarticFiber

variable [CharZero k]

private noncomputable def derivationOverRatFunc {t : F} (ht : Transcendental k t)
    (D : Derivation k F F) (hD : D t = 0) :
    letI := ratFuncAlgebraOfTranscendental ht
    Derivation (RatFunc k) F F := by
  let : Algebra (RatFunc k) F := ratFuncAlgebraOfTranscendental ht
  let : IsScalarTower k (RatFunc k) F := isScalarTower_ratFuncAlgebraOfTranscendental ht
  exact {
    toFun := D
    map_add' := D.map_add
    map_smul' := fun r z ↦ by
      change D (algebraMap (RatFunc k) F r * z) = algebraMap (RatFunc k) F r * D z
      have hzero (p : k[X]) : D (aeval t p) = 0 := by rw [D.map_aeval, hD, smul_zero]
      have hφ := congrArg (algebraMap (RatFunc k) F) (RatFunc.num_div_denom r)
      simp only [map_div₀, polynomial_to_parameter_field ht] at hφ
      rw [← hφ]
      simp only [D.leibniz, D.leibniz_div, hzero, smul_eq_mul, mul_zero, sub_zero,
        add_zero]
    map_one_eq_zero' := D.map_one_eq_zero
    leibniz' := D.leibniz
  }

/-- The explicit covariant coordinates give a short Weierstrass point in the same family
field and identify the mixed differential coefficient (X 1248–1250, 1257–1260). -/
theorem matching_covariant_coordinates {q Q h H' : k} {t u w : F}
    (hdeg : max (jInvariant q Q h H').num.natDegree (jInvariant q Q h H').denom.natDegree = 36)
    (htu : AlgebraicIndependent k ![t, u])
    (hsurf : w ^ 2 = (quarticAt (algebraMap k F q) (algebraMap k F Q)
      (algebraMap k F h) (algebraMap k F H') t).dehomogenize.eval u) :
    let i := invI (algebraMap k F q) (algebraMap k F Q) (algebraMap k F h) (algebraMap k F H') t
    let j := invJ (algebraMap k F q) (algebraMap k F Q) (algebraMap k F h) (algebraMap k F H') t
    w ≠ 0 ∧ i ≠ 0 ∧ j ≠ 0 ∧ 4 * i ^ 3 - j ^ 2 ≠ 0 ∧
    ∃ x y : F, y ≠ 0 ∧ y ^ 2 = x ^ 3 + (-27 * i) * x + (-27 * j) ∧
      ∀ D : Derivation k F F, D t = 0 → D x / y = (2 / 3 / w) * D u := by
  let f := matchingQuartic q Q h H'
  have hf : f.disc ≠ 0 := matchingQuartic_disc_ne_zero hdeg
  let hT : Transcendental k t := htu.transcendental 0
  let : Algebra (RatFunc k) F := ratFuncAlgebraOfTranscendental hT
  let : IsScalarTower k (RatFunc k) F := isScalarTower_ratFuncAlgebraOfTranscendental hT
  let hU := transcendental_right htu
  let : Algebra (RatFunc (RatFunc k)) F := ratFuncAlgebraOfTranscendental hU
  let : IsScalarTower (RatFunc k) (RatFunc (RatFunc k)) F :=
    isScalarTower_ratFuncAlgebraOfTranscendental hU
  have hmap : (algebraMap (RatFunc k) F) ∘ f =
      quarticAt (algebraMap k F q) (algebraMap k F Q) (algebraMap k F h) (algebraMap k F H') t := by
    change (algebraMap (RatFunc k) F) ∘ quarticAt (RatFunc.C q) (RatFunc.C Q)
      (RatFunc.C h) (RatFunc.C H') RatFunc.X = _
    rw [map_quarticAt, algebraMap_ratFuncAlgebraOfTranscendental_X hT]
    simp only [← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply k (RatFunc k) F]
  have hW : w ^ 2 = aeval u f.dehomogenize := by
    rw [aeval_def, ← eval_map, ← BinaryQuartic.dehomogenize_comp, hmap]
    exact hsurf
  have hw : w ≠ 0 := by
    intro hz
    have : aeval u f.dehomogenize = aeval u (0 : (RatFunc k)[X]) := by simpa [hz] using hW.symm
    exact (BinaryQuartic.disc_ne_zero_iff.mp hf).2.ne_zero
      ((transcendental_iff_injective.mp hU) this)
  have hI := quarticAt_invI (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X
  have hJ := quarticAt_invJ (RatFunc.C q) (RatFunc.C Q) (RatFunc.C h) (RatFunc.C H') RatFunc.X
  change f.invI = _ at hI
  change f.invJ = _ at hJ
  have hI0 : f.invI ≠ 0 := by
    rw [hI]
    intro hz
    simp [jInvariant, hz, RatFunc.num_zero, RatFunc.denom_zero] at hdeg
  have hJ0 : f.invJ ≠ 0 := by
    intro hz
    rw [hJ] at hz
    have hI' := hI0
    rw [hI] at hI'
    have hj : jInvariant q Q h H' = RatFunc.C 1728 := by
      unfold jInvariant
      rw [hz, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_div_cancel_right₀]
      · exact (map_ofNat RatFunc.C 1728).symm
      · exact mul_ne_zero (by norm_num) (pow_ne_zero _ hI')
    simp [hj, RatFunc.num_C, RatFunc.denom_C] at hdeg
  let i := invI (algebraMap k F q) (algebraMap k F Q) (algebraMap k F h) (algebraMap k F H') t
  let j := invJ (algebraMap k F q) (algebraMap k F Q) (algebraMap k F h) (algebraMap k F H') t
  have hIf : algebraMap (RatFunc k) F f.invI = i := by
    rw [← BinaryQuartic.invI_comp, hmap]
    exact quarticAt_invI ..
  have hJf : algebraMap (RatFunc k) F f.invJ = j := by
    rw [← BinaryQuartic.invJ_comp, hmap]
    exact quarticAt_invJ ..
  have hδ : 4 * i ^ 3 - j ^ 2 ≠ 0 := by
    rw [← hIf, ← hJf, ← map_pow, ← map_pow, ← map_ofNat (algebraMap (RatFunc k) F) 4,
      ← map_mul, ← map_sub, ← BinaryQuartic.disc_relation]
    exact (_root_.map_ne_zero _).mpr (mul_ne_zero (by norm_num) hf)
  let x := (3 / 4 : F) * aeval u (hessian f) / w ^ 2
  let y := (9 / 8 : F) * aeval u (sextic f) / w ^ 3
  have hcov : y ^ 2 = x ^ 3 + (-27 * i) * x + (-27 * j) := by
    have hcov' := covariant_point (aeval u) f hw hW
    change y ^ 2 = _ at hcov'
    rw [hIf, hJf] at hcov'
    linear_combination hcov'
  have hx : algebraMap (RatFunc (RatFunc k)) F (jacobianX f) = x := by
    rw [jacobianX, map_div₀, polynomial_to_parameter_field hU, polynomial_to_parameter_field hU,
      map_mul, aeval_C, map_div₀, map_ofNat, map_ofNat]
    exact congrArg (fun s ↦ (3 / 4 : F) * aeval u (hessian f) / s) hW.symm
  have hxTrans : Transcendental (RatFunc k) x := by
    rw [← hx, transcendental_algebraMap_iff (algebraMap (RatFunc (RatFunc k)) F).injective]
    apply RatFunc.transcendental_of_ne_C
    rintro ⟨a, ha⟩
    simpa [ha] using jacobianX_degree hf
  have hy : y ≠ 0 := by
    intro hy
    apply hxTrans
    refine ⟨jacobianCubic f, ?_, ?_⟩
    · intro hz
      have := congrArg (fun p : (RatFunc k)[X] ↦ p.coeff 3) hz
      simp [jacobianCubic, coeff_mul_X] at this
    · simp only [jacobianCubic, map_sub, map_pow, map_mul, aeval_X, aeval_C, map_ofNat,
        hIf, hJf]
      rw [hy, zero_pow (by decide : 2 ≠ 0)] at hcov
      linear_combination -hcov
  have hi : i ≠ 0 := hIf ▸ (_root_.map_ne_zero _).mpr hI0
  have hj : j ≠ 0 := hJf ▸ (_root_.map_ne_zero _).mpr hJ0
  refine ⟨hw, hi, hj, hδ, x, y, hy, hcov, fun D hD ↦ ?_⟩
  let D' := derivationOverRatFunc hT D hD
  have heq : D x = (2 / 3 / w) * y * D u := covariant_differential f D' hw hW
  rw [heq]
  field_simp [hy]

end Covariants

section RationalFamily

variable {L : Type*} [Field L] [Algebra k L]

/-- The polynomial test for the matching surface is algebraic independence of the first two
coordinates (X 1262–1265 and 1308–1309). -/
theorem algebraicIndependent_of_polynomial_test {t u : RatFunc L}
    (htu : ∀ P : MvPolynomial (Fin 2) k, P ≠ 0 →
      MvPolynomial.eval₂ ((RatFunc.C (K := L)).comp (algebraMap k L)) ![t, u] P ≠ 0) :
    AlgebraicIndependent k ![t, u] := by
  change Function.Injective (MvPolynomial.aeval ![t, u])
  refine (injective_iff_map_eq_zero _).mpr (fun P hP ↦ ?_)
  by_contra hn
  exact htu P hn (by
    simpa only [MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom,
      IsScalarTower.algebraMap_eq k L (RatFunc L), RatFunc.algebraMap_eq_C] using hP)

private theorem constant_of_sq_constant {w : RatFunc L} {a : L}
    (hw : w ^ 2 = RatFunc.C a) : ∃ w₀ : L, w = RatFunc.C w₀ := by
  have h : IsIntegral L (w ^ 2) := hw.symm ▸
    (show IsIntegral L (algebraMap L (RatFunc L) a) from isIntegral_algebraMap)
  by_contra hn
  exact RatFunc.transcendental_of_ne_C w hn (IsIntegral.of_pow (by decide) h).isAlgebraic

/-- Once the two independent coordinates are constant, the matching equation forces the third
coordinate to be constant (X 1265 and 1308–1309). -/
theorem constant_Z_of_constant_TU {q Q h H' : k} {t u z : RatFunc L}
    (htu : AlgebraicIndependent k ![t, u])
    (hsurf : (u * z) ^ 2 =
      (quarticAt (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) Q)
        (algebraMap k (RatFunc L) h) (algebraMap k (RatFunc L) H') t).dehomogenize.eval u)
    {t₀ u₀ : L} (ht : t = RatFunc.C t₀) (hu : u = RatFunc.C u₀) :
    ∃ z₀ : L, z = RatFunc.C z₀ := by
  have hu₀ : u₀ ≠ 0 := by
    intro h₀
    exact (htu.transcendental 1).ne_zero (show u = 0 from by simp [hu, h₀])
  let f := quarticAt (algebraMap k L q) (algebraMap k L Q)
    (algebraMap k L h) (algebraMap k L H') t₀
  have hmap : RatFunc.C ((f.dehomogenize).eval u₀) =
      (quarticAt (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) Q)
        (algebraMap k (RatFunc L) h) (algebraMap k (RatFunc L) H') t).dehomogenize.eval u := by
    rw [← eval_map_apply, ← BinaryQuartic.dehomogenize_comp]
    dsimp [f]
    rw [map_quarticAt]
    simp only [ht, hu, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply k L (RatFunc L)]
  obtain ⟨w₀, hw₀⟩ := constant_of_sq_constant (hsurf.trans hmap.symm)
  refine ⟨w₀ / u₀, ?_⟩
  rw [map_div₀, eq_div_iff_mul_eq ((_root_.map_ne_zero RatFunc.C).mpr hu₀)]
  simpa [hu, mul_comm] using hw₀

/-- The matching-family conclusion follows once a nonzero rational coefficient has the required
mixed regularity on the parameter line. This is the algebraic conclusion of X 1260–1265 and
1308–1309. -/
theorem matching_family_constant_of_mixed_pole_test [CharZero k] [CharZero L]
    {q Q h H' : k} {t u z g : RatFunc L}
    (htu : ∀ P : MvPolynomial (Fin 2) k, P ≠ 0 →
      MvPolynomial.eval₂ ((RatFunc.C (K := L)).comp (algebraMap k L)) ![t, u] P ≠ 0)
    (hsurf : (u * z) ^ 2 =
      (quarticAt (algebraMap k (RatFunc L) q) (algebraMap k (RatFunc L) Q)
        (algebraMap k (RatFunc L) h) (algebraMap k (RatFunc L) H') t).dehomogenize.eval u)
    (hg : g ≠ 0)
    (hregular : ∀ δ : Derivation k L L,
      let b := g * (parameterDerivation L t * coefficientDerivation δ u -
        parameterDerivation L u * coefficientDerivation δ t)
      (∀ (p : L[X]) (hp : Irreducible p), 0 ≤ (Place.adicOfIrreducible hp).ord b) ∧
        0 ≤ (Place.infty L).ord (RatFunc.X ^ 2 * b)) :
    ∃ t₀ u₀ z₀ : L, t = RatFunc.C t₀ ∧ u = RatFunc.C u₀ ∧ z = RatFunc.C z₀ := by
  have hi := algebraicIndependent_of_polynomial_test htu
  obtain ⟨t₀, u₀, ht, hu⟩ := coordinates_constant_of_mixed_pole_test hi hg hregular
  obtain ⟨z₀, hz⟩ := constant_Z_of_constant_TU hi hsurf ht hu
  exact ⟨t₀, u₀, z₀, ht, hu, hz⟩

end RationalFamily

end ExoticS4.Characters.External
