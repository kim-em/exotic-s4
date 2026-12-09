/- The sign between the front and back RII maps of the sweep (MWW Lemmas 3.10 and 3.11). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Reidemeister.ParallelMaps

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.FoamCat.RII
open CategoryTheory
open scoped Web
variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)]

/-- The saddle and cup into the two turnbacks are minus the transposed cap and saddle out of them
(MWW Lemma 3.11, lines 586–601). -/
theorem edgeD_gamma_val : (edgeD (P := P) (k := k)).val ⬝ gamma.val =
    -((beta (P := P) (k := k)).val ⬝ edgeB.val).transpose := by
  ext σ τ
  rw [edgeD_val, edgeB_val, Matrix.diagonal_mul, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.mul_neg, Matrix.neg_apply, neg_neg, Matrix.mul_diagonal, gamma_apply, beta_apply]
  by_cases h : (∀ x, σ x = σ (.inl false)) ∧ boundary τ = fun _ => σ (.inl false)
  · obtain ⟨hs, ht⟩ := h
    have h₁ : (Web.bigonResolution false true).Adm σ ∧ σ (.inl false) = σ (.inl true) :=
      ⟨(Web.bigonResolution_adm _ _ _).mpr ⟨hs _, (hs _).trans (hs _).symm⟩, (hs _).symm⟩
    have h₂ : (Web.bigonResolution true true).Adm σ :=
      (Web.bigonResolution_adm _ _ _).mpr ⟨hs _, (hs _).symm⟩
    have h₃ : (Web.bigonResolution false false).Adm σ ∧ σ (.inr false) = σ (.inr true) :=
      ⟨(Web.bigonResolution_adm _ _ _).mpr ⟨hs _, (hs _).trans (hs _).symm⟩,
        (hs _).trans (hs _).symm⟩
    have h₄ : boundary τ = boundary σ := ht.trans (funext fun b => by cases b <;> exact (hs _).symm)
    have h₅ : σ = expandA (boundary τ) := by
      rw [ht]
      funext x
      rcases x with (_ | _) | (_ | _) <;> exact hs _
    rw [Web.chi_pos h₁, Web.chi_pos h₂, Web.chi_pos h₃, Web.chi_pos h₄, Web.chi_pos h₅,
      hs (.inr false)]
    ring
  · have hl : Web.chi ((Web.bigonResolution false true).Adm σ ∧ σ (.inl false) = σ (.inl true)) *
        Web.chi (boundary τ = boundary σ) = (0 : R) := by
      by_cases h₁ : (Web.bigonResolution false true).Adm σ ∧ σ (.inl false) = σ (.inl true)
      · refine mul_eq_zero_of_right _ (Web.chi_neg fun h₂ => h ?_)
        obtain ⟨h₁, h₃⟩ := h₁
        obtain ⟨h₄, h₅⟩ := (Web.bigonResolution_adm _ _ _).mp h₁
        refine ⟨?_, h₂.trans (funext fun b => ?_)⟩
        · rintro ((_ | _) | (_ | _))
          exacts [rfl, h₃.symm, h₅.symm.trans h₃.symm, h₄]
        · cases b
          exacts [h₃.symm, h₄]
      · rw [Web.chi_neg h₁, zero_mul]
    have hr : Web.chi (σ = expandA (boundary τ)) *
        Web.chi ((Web.bigonResolution false false).Adm σ ∧ σ (.inr false) = σ (.inr true)) =
          (0 : R) := by
      by_cases h₁ : σ = expandA (boundary τ)
      · refine mul_eq_zero_of_right _ (Web.chi_neg fun h₂ => h ?_)
        have e₀ : σ (.inl false) = boundary τ false := congrFun h₁ _
        have e₁ : σ (.inl true) = boundary τ false := congrFun h₁ _
        have e₂ : σ (.inr false) = boundary τ false := congrFun h₁ _
        have e₃ : σ (.inr true) = boundary τ true := congrFun h₁ _
        refine ⟨?_, funext fun b => ?_⟩
        · rintro ((_ | _) | (_ | _))
          exacts [rfl, e₁.trans e₀.symm, e₂.trans e₀.symm, h₂.2.symm.trans (e₂.trans e₀.symm)]
        · cases b
          exacts [e₀.symm, e₃.symm.trans (h₂.2.symm.trans (e₂.trans e₀.symm))]
      · rw [Web.chi_neg h₁, zero_mul]
    linear_combination (P.r (σ (.inl false)) * Web.chi ((Web.bigonResolution true true).Adm σ) *
      Web.chi ((Web.bigonResolution true false).Adm τ) * (((P.r (τ (.inl false)))⁻¹ : Rˣ) : R)) *
        hl - (Web.chi ((Web.bigonResolution true false).Adm τ) *
      (((P.r (τ (.inl false)))⁻¹ : Rˣ) : R) * P.r (σ (.inr false))) * hr

namespace Parallel
set_option backward.isDefEq.respectTransparency false

private theorem survivorIso_val : (survivorIso (P := P) (k := k)).hom.val =
    (survivorIso (P := P) (k := k)).inv.val.transpose := by
  change (isoC (P := P) (k := k)).hom.val ⬝ (normV (P := P) (k := k)).inv.val =
    ((normV (P := P) (k := k)).hom.val ⬝ (isoC (P := P) (k := k)).inv.val).transpose
  rw [Matrix.transpose_mul, isoC_inv_val, Matrix.transpose_transpose]
  refine congrArg ((isoC (P := P) (k := k)).hom.val ⬝ ·) ?_
  have h₁ := webIso_inv_val (P := P) (k := k) 0 (par_webV (P := P) (k := k))
  have h₂ := webIso_hom_val (P := P) (k := k) 0 (par_webV (P := P) (k := k))
  refine h₁.trans (Eq.trans ?_ (congrArg Matrix.transpose h₂).symm)
  rw [Web.proj, Web.proj, Matrix.diagonal_transpose, par_webV]

omit [Invertible (2 : R)] in
private theorem transpose_component {A B : Type*} [Fintype A] [Fintype B] (T : Matrix B A R)
    (d g b e : Matrix B B R) (h : d ⬝ g = -(b ⬝ e).transpose) :
    T.transpose ⬝ -(-e.transpose ⬝ b.transpose) =
      -((-(-g.transpose ⬝ d.transpose)) ⬝ T).transpose := by
  have h' : d ⬝ g = -(e.transpose ⬝ b.transpose) := by rw [h, Matrix.transpose_mul]
  simp only [Matrix.neg_mul, neg_neg, Matrix.transpose_mul, Matrix.transpose_transpose, h',
    Matrix.mul_neg]

/-- The sign of a resolution of the bigon: minus one at the two turnbacks. -/
def turnbackSign (p : Bool × Bool) : R := if p = (false, true) then -1 else 1

/-- The components of the RII insertion are the transposed components of the removal, with the sign
minus one at the two turnbacks (MWW Lemma 3.11, lines 586–601). -/
theorem inclusion_val (p : Bool × Bool) : ((inclusion (P := P) (k := k)).f () p).val =
    (turnbackSign p : R) • ((projection (P := P) (k := k)).f p ()).val.transpose := by
  rcases p with ⟨_ | _, _ | _⟩
  · rw [turnbackSign, ite_eq_right (by decide), one_smul]
    exact Matrix.transpose_zero.symm
  · rw [turnbackSign, ite_eq_left rfl, neg_one_smul]
    have e₁ : (inclusion (P := P) (k := k)).f () (false, true) =
        survivorIso.hom ≫ (-(edgePD ≫ gammaActual)) := rfl
    have e₂ : (projection (P := P) (k := k)).f (false, true) () =
        -(betaActual ≫ edgePB) ≫ survivorIso.inv := rfl
    refine (congrArg Subtype.val e₁).trans (Eq.trans ?_
      (congrArg (fun f => -(Subtype.val f).transpose) e₂).symm)
    have h := transpose_component (survivorIso (P := P) (k := k)).inv.val _ _ _ _
      (edgeD_gamma_val (P := P) (k := k))
    have h₁ := edgePD_val (P := P) (k := k)
    have h₂ := gammaActual_val (P := P) (k := k)
    have h₃ := betaActual_val (P := P) (k := k)
    have h₄ := edgePB_val (P := P) (k := k)
    have h₅ := survivorIso_val (P := P) (k := k)
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg₂ (· ⬝ ·) h₅ (congrArg Neg.neg (congrArg₂ (· ⬝ ·) h₁ h₂))
    · refine (congrArg (fun M => -(-M ⬝ (survivorIso (P := P) (k := k)).inv.val).transpose)
        (congrArg₂ (· ⬝ ·) h₃ h₄).symm).trans ?_
      rw [Matrix.neg_mul]
      rfl
  · rw [turnbackSign, ite_eq_right (by decide), one_smul]
    exact survivorIso_val
  · rw [turnbackSign, ite_eq_right (by decide), one_smul]
    exact Matrix.transpose_zero.symm

/-- Only the two palindromic resolutions occur in the RII insertion and removal (MWW Lemma 3.10,
lines 579–585). -/
theorem eq_zero_of_not_palindromic {p : Bool × Bool} (h : p.1 = p.2) :
    (inclusion (P := P) (k := k)).f () p = 0 ∧ (projection (P := P) (k := k)).f p () = 0 := by
  rcases p with ⟨_ | _, _ | _⟩ <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

end Parallel

end ExoticS4.Gl2.Tangle.FoamCat.RII
