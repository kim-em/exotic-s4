import ExoticS4.Paper.Characters.External
import ExoticS4.Paper.Characters.MatchingSpreading
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# The generic point of the matching surface

The polynomial independence test produces an embedding of the quartic function field
into the parameter field of a family, as used at X 1262–1265 and 1308–1309.
-/

open Polynomial TauCeti
open scoped IntermediateField Matrix

namespace ExoticS4.Characters.External

open ExoticS4.Certificate

variable {k F : Type*} [Field k] [Field F]

private theorem map_matrix (φ : k →+* F) (q : k) :
    (M q).map φ = M (φ q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M, map_inv₀]

private theorem map_inv_matrix_entry (φ : k →+* F) (q : k) (i j : Fin 2) :
    φ ((M q)⁻¹ i j) = (M (φ q))⁻¹ i j :=
  congrArg (fun A : Matrix (Fin 2) (Fin 2) F ↦ A i j)
    ((Matrix.map_nonsing_inv φ (M q)).trans (congrArg Inv.inv (map_matrix φ q)))

private theorem map_xy (φ : k →+* F) (q h t : k) (i : Fin 2) :
    φ (xy q h t i) = xy (φ q) (φ h) (φ t) i := by
  fin_cases i <;>
    simp [xy, x₀, y₀, b, tr, map_inv_matrix_entry,
      map_inv₀, map_div₀, map_ofNat]

/-- The quartic on the chosen base fibre (X 1236–1247). -/
noncomputable def quarticAt (q Q h H' t : k) : BinaryQuartic k :=
  ![a₄ q Q h H' t, a₃ q Q h H' t, a₂ q Q h H' t, a₁ q Q h H' t, a₀ q Q h H' t]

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
