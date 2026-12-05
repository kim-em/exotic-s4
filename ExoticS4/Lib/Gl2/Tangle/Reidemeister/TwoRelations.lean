/-
The concrete RII neck-cutting identity, including the Koszul sign (F l.1272-1283).
-/
module
public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.TwoFoams

/-! # The middle RII foam identity

The two cancellations and the correction through the surviving matching sum to
the identity on the circle resolution (F l.1272-1283).
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.FoamCat.RII
open Equiv CategoryTheory
open scoped Web
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

theorem edgeD_val :
    (edgeD (P := P) (k := k)).val = Matrix.diagonal (fun σ : Bool ⊕ Bool → Bool =>
      Web.chi ((Web.bigonResolution false true).Adm σ ∧ σ (.inl false) = σ (.inl true)) *
        (P.r (σ (.inl false)) : R)) := by
  unfold edgeD antiCx
  rw [bigon_d_apply, tensor_d_apply]
  have hL : (negCrossing₀ (P := P) (k := k)).d true true = 0 := rfl
  rw [hL, Pairing.map_zero_right, add_zero, Mat_.id_apply_self]
  change ((Web.bigonResolution false true).proj ⬝
    Web.tmul ((Web.smoothing false).saddleMat P false true) (Web.smoothing true).proj) = _
  simp only [Web.saddleMat, Web.proj, tmul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext σ
  have hW : ∀ (s : Bool) (ξ : Bool → Bool), (Web.smoothing s).Adm ξ := by
    intro s ξ
    simp [Web.Adm, Web.smoothing]
  have hcchi : (Web.chi ((Web.smoothing false).Adm (σ ∘ Sum.inl) ∧
      (σ ∘ Sum.inl) false = (σ ∘ Sum.inl) true) : R) =
      Web.chi (σ (.inl false) = σ (.inl true)) :=
    Web.chi_congr ⟨fun h => h.2, fun h => ⟨hW false (σ ∘ Sum.inl), h⟩⟩
  rw [Web.chi_pos (hW true (σ ∘ Sum.inr)), mul_one, hcchi]
  change Web.chi ((Web.bigonResolution false true).Adm σ) *
    (Web.chi (σ (.inl false) = σ (.inl true)) * (P.r (σ (.inl false)) : R)) = _
  rw [← mul_assoc, Web.chi_mul_chi]

theorem edgeB_val :
    (edgeB (P := P) (k := k)).val = -Matrix.diagonal (fun σ : Bool ⊕ Bool → Bool =>
      Web.chi ((Web.bigonResolution false false).Adm σ ∧ σ (.inr false) = σ (.inr true)) *
        (P.r (σ (.inr false)) : R)) := by
  unfold edgeB antiCx
  rw [bigon_d_apply, tensor_d_apply]
  have hK : (posCrossing₀ (P := P) (k := k)).d false false = 0 := rfl
  rw [hK, Pairing.map_zero_left, zero_add]
  have hs : (posCrossing₀ (P := P) (k := k)).sgn false false =
      -𝟙 ((posCrossing₀ (P := P) (k := k)).X.X false) := by
    change (-1 : ℤ).negOnePow • ((𝟙 (posCrossing₀ (P := P) (k := k)).X) false false) = _
    erw [Mat_.id_apply_self]
    simp [Int.negOnePow_neg, Units.smul_def]
  erw [hs, Pairing.map_neg_left, Functor.map_neg, Functor.map_neg, neg_val]
  change -((Web.bigonResolution false false).proj ⬝
    Web.tmul (Web.smoothing false).proj ((Web.smoothing false).saddleMat P false true)) = _
  congr 1
  simp only [Web.saddleMat, Web.proj, tmul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext σ
  have hW : ∀ ξ : Bool → Bool, (Web.smoothing false).Adm ξ := by
    intro ξ
    simp [Web.Adm, Web.smoothing]
  have hcchi : (Web.chi ((Web.smoothing false).Adm (σ ∘ Sum.inr) ∧
      (σ ∘ Sum.inr) false = (σ ∘ Sum.inr) true) : R) =
      Web.chi (σ (.inr false) = σ (.inr true)) :=
    Web.chi_congr ⟨fun h => h.2, fun h => ⟨hW (σ ∘ Sum.inr), h⟩⟩
  rw [Web.chi_pos (hW (σ ∘ Sum.inl)), hcchi, one_mul]
  change Web.chi ((Web.bigonResolution false false).Adm σ) *
    (Web.chi (σ (.inr false) = σ (.inr true)) * (P.r (σ (.inr false)) : R)) = _
  rw [← mul_assoc, Web.chi_mul_chi]

private theorem beta_mul_apply {ι : Type} (M : Matrix ((Bool ⊕ Bool) → Bool) ι R)
    (σ : Bool ⊕ Bool → Bool) (τ : ι) :
    ((beta (P := P) (k := k)).val ⬝ M) σ τ =
      Web.chi ((Web.bigonResolution true false).Adm σ) *
        (((P.r (σ (.inl false)))⁻¹ : Rˣ) : R) * M (expandA (boundary σ)) τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (expandA (boundary σ))]
  · simp [beta_apply, Web.chi]
  · intro b _ hb
    simp [beta_apply, Web.chi, hb]
  · simp

private theorem boundary_expandB (σ : Option Bool → Bool) :
    boundary (expandB σ) = σ ∘ some := by
  funext b
  cases b <;> rfl

/-- The middle RII endomorphism: the two cancellations and their matching correction. -/
def neck : resolution (P := P) (k := k) true false 0 ⟶ resolution true false 0 :=
  beta ≫ edgeA + edgeC ≫ gamma + beta ≫ edgeB ≫ edgeD ≫ gamma

private theorem neck_encoded (ξ : Bool → Bool) (u v : Bool) :
    (neck (P := P) (k := k)).val
        (expandB (Web.extend u ξ)) (expandB (Web.extend v ξ)) = Web.chi (u = v) := by
  let r₀ : R := P.r false
  let r₁ : R := P.r true
  let i₀ : R := (((P.r false)⁻¹ : Rˣ) : R)
  let i₁ : R := (((P.r true)⁻¹ : Rˣ) : R)
  have h0 : r₀ * i₀ = 1 := by rw [Units.mul_inv]
  have h1 : r₁ * i₁ = 1 := by rw [Units.mul_inv]
  have h00 : r₀ ^ 2 * i₀ ^ 2 = 1 := by rw [← mul_pow, h0, one_pow]
  have h11 : r₁ ^ 2 * i₁ ^ 2 = 1 := by rw [← mul_pow, h1, one_pow]
  simp only [neck, add_val, comp_val, Matrix.add_apply]
  rw [beta_mul_apply, edgeC_val, Matrix.diagonal_mul, beta_mul_apply]
  rw [edgeB_val, Matrix.neg_mul, Matrix.neg_apply, Matrix.diagonal_mul,
    edgeD_val, Matrix.diagonal_mul, edgeA_val]
  rw [gamma_apply, gamma_apply]
  simp only [boundary_expandB, Web.extend_comp_some, boundary_expandA]
  cases u <;> cases v <;> cases hx : ξ false <;> cases hy : ξ true
  all_goals simp [Web.bigonResolution_adm, expandB, expandA, Web.extend, Web.chi,
    Matrix.diagonal_apply, funext_iff, Sum.forall, hx, hy]
  · linear_combination -(i₀ ^ 2) * P.sq_add_sq + h00
  · linear_combination (i₀ * i₁) * P.sq_add_sq - (r₀ * i₁) * h0 - (r₁ * i₀) * h1
  · linear_combination (i₀ * i₁) * P.sq_add_sq - (r₀ * i₁) * h0 - (r₁ * i₀) * h1
  · linear_combination -(i₁ ^ 2) * P.sq_add_sq + h11

private theorem entry_zero_of_unsupported {C : Type} {X Y : FoamCat P k C}
    (f : X ⟶ Y) (σ : X.E → Bool) (τ : Y.E → Bool)
    (h : ¬(X.web.Adm σ ∧ Y.web.Adm τ ∧ X.web.bdOut σ = Y.web.bdOut τ)) :
    f.val σ τ = 0 :=
  Classical.byContradiction fun hn => h (let hs := f.property.supported σ τ hn
    ⟨hs.1, hs.2.1, hs.2.2.1⟩)

private theorem supported_ext {C : Type} {X Y : FoamCat P k C} (f g : X ⟶ Y)
    (h : ∀ (σ : X.E → Bool) (τ : Y.E → Bool), X.web.Adm σ → Y.web.Adm τ →
      X.web.bdOut σ = Y.web.bdOut τ → f.val σ τ = g.val σ τ) : f = g := by
  apply hom_ext
  ext σ τ
  by_cases hs : X.web.Adm σ ∧ Y.web.Adm τ ∧ X.web.bdOut σ = Y.web.bdOut τ
  · exact h σ τ hs.1 hs.2.1 hs.2.2
  · rw [entry_zero_of_unsupported f σ τ hs, entry_zero_of_unsupported g σ τ hs]

theorem neck_id : (neck (P := P) (k := k)) = 𝟙 _ := by
  apply supported_ext
  intro σ τ hσ hτ hout
  have ho : boundary τ = boundary σ := funext fun
    | false => (congrFun hout false).symm
    | true => (congrFun hout true).symm
  have hs : σ = expandB (Web.extend (σ (.inl false)) (boundary σ)) :=
    (eq_expandB_decodeB σ).mpr hσ
  have ht : τ = expandB (Web.extend (τ (.inl false)) (boundary τ)) :=
    (eq_expandB_decodeB τ).mpr hτ
  have ht' : τ = expandB (Web.extend (τ (.inl false)) (boundary σ)) :=
    ht.trans (congrArg (fun ξ => expandB (Web.extend (τ (.inl false)) ξ)) ho)
  calc
    neck.val σ τ = neck.val (expandB (Web.extend (σ (.inl false)) (boundary σ)))
        (expandB (Web.extend (τ (.inl false)) (boundary σ))) :=
      congrArg₂ (fun x y => (neck (P := P) (k := k)).val x y) hs ht'
    _ = Web.chi (σ (.inl false) = τ (.inl false)) :=
      neck_encoded (boundary σ) (σ (.inl false)) (τ (.inl false))
    _ = (𝟙 (resolution (P := P) (k := k) true false 0) :
        resolution true false 0 ⟶ resolution true false 0).val σ τ := by
      by_cases hστ : σ = τ
      · subst τ
        simp [id_val, Web.proj_apply_self, Web.chi, hσ]
      · have hc : σ (.inl false) ≠ τ (.inl false) := fun h => hστ
          (hs.trans ((congrArg (fun u => expandB (Web.extend u (boundary σ))) h).trans ht'.symm))
        rw [id_val, Web.proj_apply_ne _ hστ, Web.chi_neg hc]

end ExoticS4.Gl2.Tangle.FoamCat.RII
