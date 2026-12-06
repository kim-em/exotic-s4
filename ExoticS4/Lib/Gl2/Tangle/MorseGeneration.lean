/-
Ordinary Morse generation of the foam lattice (F l.1181-1200, 1213-1219).
-/
module

public import ExoticS4.Lib.Gl2.Tangle.Planar
public import ExoticS4.Lib.Gl2.Tangle.Subdivision

/-! # Eliminating planar constructors from foam presentations

The generated foam lattice is defined with planar gluing and tensor operations.
This module studies its presentation by ordinary Morse generators, as a reduction
step toward the matching spanning assertion of F Lemma 2.2 (l.1201-1232).
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace ExoticS4.Gl2.Tangle

open Equiv CategoryTheory Web

variable {C C' C₁ C₂ E E' E'' E₁ E₂ E₁' E₂' : Type} {R : Type} [CommRing R]
  (P : Pigments R) (k : Type) [CommRing k] [Algebra k R] [Invertible (2 : R)]

/-- Linear combinations of ordinary Morse composites, with no planar constructors. -/
inductive IsMorseFoam : ∀ {C E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'],
    Web C E → Web C E' → ℤ → Matrix (E → Bool) (E' → Bool) R → Prop
  | zero {C E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
      (W : Web C E) (W' : Web C E') (d : ℤ) : IsMorseFoam W W' d 0
  | add {C E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
      {W : Web C E} {W' : Web C E'} {d : ℤ} {M N : Matrix (E → Bool) (E' → Bool) R} :
      IsMorseFoam W W' d M → IsMorseFoam W W' d N → IsMorseFoam W W' d (M + N)
  | smul {C E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
      {W : Web C E} {W' : Web C E'} {d : ℤ} {M : Matrix (E → Bool) (E' → Bool) R} (a : k) :
      IsMorseFoam W W' d M → IsMorseFoam W W' d (a • M)
  | id {C E : Type} [Fintype E] [DecidableEq E] (W : Web C E) : IsMorseFoam W W 0 W.proj
  | comp {C E E' E'' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
      [Fintype E''] [DecidableEq E''] {W : Web C E} {W' : Web C E'} {W'' : Web C E''} {d d' : ℤ}
      {M : Matrix (E → Bool) (E' → Bool) R} {N : Matrix (E' → Bool) (E'' → Bool) R} :
      IsMorseFoam W W' d M → IsMorseFoam W' W'' d' N → IsMorseFoam W W'' (d + d') (M ⬝ N)
  | dot {C E : Type} [Fintype E] [DecidableEq E] (W : Web C E) (p : E) :
      IsMorseFoam W W 2 (W.dotMat P p)
  | saddle {C E : Type} [Fintype E] [DecidableEq E] (W : Web C E) (a a' : E) (h : a ≠ a') :
      IsMorseFoam W (W.surgery a a') 1 (W.saddleMat P a a')
  | birth {C E : Type} [Fintype E] [DecidableEq E] (W : Web C E) :
      IsMorseFoam W W.addCircle (-1) (W.birthMat P)
  | death {C E : Type} [Fintype E] [DecidableEq E] (W : Web C E) :
      IsMorseFoam W.addCircle W (-1) (W.deathMat P)
  | relabel {C E E' : Type} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
      (W : Web C E) (e : E ≃ E') : IsMorseFoam W (W.relabel e) 0 (W.relabelMat e)

variable {P k}

/-- Every ordinary Morse presentation is an actual generated foam. -/
theorem IsMorseFoam.isFoam {C E E' : Type} [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R} (h : IsMorseFoam P k W W' d M) :
    IsFoam P k W W' d M := by
  induction h with
  | zero W W' d => exact IsFoam.zero W W' d
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ h => exact h.smul a
  | id W => exact IsFoam.id W
  | comp _ _ h₁ h₂ => exact h₁.comp h₂
  | dot W p => exact IsFoam.dot W p
  | saddle W a a' h => exact IsFoam.saddle W a a' h
  | birth W => exact IsFoam.birth W
  | death W => exact IsFoam.death W
  | relabel W e => exact IsFoam.relabel W e

namespace Web

set_option linter.unusedSectionVars false

variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

omit [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] in
/-- Extending a permutation along an embedding commutes with further embeddings. -/
theorem viaEmbedding_naturality (θ : Perm C) (f : C ↪ E) (e : E ↪ E') (p : E) :
    θ.viaEmbedding (f.trans e) (e p) = e (θ.viaEmbedding f p) := by
  rcases Classical.em (p ∈ Set.range f) with ⟨c, rfl⟩ | hp
  · exact (θ.viaEmbedding_apply (f.trans e) c).trans
      (congrArg e (θ.viaEmbedding_apply f c)).symm
  · exact (θ.viaEmbedding_apply_of_notMem (f.trans e) (e p)
      (fun ⟨c, hc⟩ => hp ⟨c, e.injective hc⟩)).trans
      (congrArg e (θ.viaEmbedding_apply_of_notMem f p hp)).symm

omit [Fintype E] [DecidableEq E] in
/-- Admissibility after closing some boundary cuts implies the original admissibility. -/
theorem reindex_adm_imp (W : Web C E) (f : C' ↪ C) {σ : E → Bool}
    (h : (W.reindex f).Adm σ) : W.Adm σ := (reindex_adm f).mp h |>.1

omit [Fintype E] in
/-- Closing cuts commutes with a saddle. -/
theorem reindex_surgery (W : Web C E) (f : C' ↪ C) (a b : E) :
    (W.surgery a b).reindex f = (W.reindex f).surgery a b := rfl

omit [Fintype E] [DecidableEq E] in
/-- Closing cuts commutes with adjoining a bare circle. -/
theorem reindex_addCircle (W : Web C E) (f : C' ↪ C) :
    W.addCircle.reindex f = (W.reindex f).addCircle := rfl

omit [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] in
/-- Closing cuts commutes with an arc renaming. -/
theorem reindex_relabel (W : Web C E) (f : C' ↪ C) (e : E ≃ E') :
    (W.relabel e).reindex f = (W.reindex f).relabel e := rfl

/-- Closing cuts in a dot is the dot on the closed web. -/
theorem reindex_dotMat (W : Web C E) (f : C' ↪ C) (p : E) :
    (W.reindex f).proj ⬝ W.dotMat P p = (W.reindex f).dotMat P p := by
  simp only [proj, dotMat, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun σ => by
    by_cases h : (W.reindex f).Adm σ <;>
      simp [chi_pos, chi_neg, reindex_adm_imp W f, *])

omit [Invertible (2 : R)] in
/-- Closing cuts in a saddle is the same elementary saddle. -/
theorem reindex_saddleMat (W : Web C E) (f : C' ↪ C) (a b : E) :
    (W.reindex f).proj ⬝ W.saddleMat P a b = (W.reindex f).saddleMat P a b := by
  simp only [proj, saddleMat, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun σ => by
    by_cases h : (W.reindex f).Adm σ <;>
      simp [chi, reindex_adm_imp W f, *])

omit [Invertible (2 : R)] in
/-- Closing cuts in a birth is the same elementary birth. -/
theorem reindex_birthMat (W : Web C E) (f : C' ↪ C) :
    (W.reindex f).proj ⬝ W.birthMat P = (W.reindex f).birthMat P := by
  ext σ τ
  simp only [proj, Matrix.diagonal_mul, birthMat]
  by_cases h : (W.reindex f).Adm σ <;>
    simp [chi, reindex_adm_imp W f, *]

omit [Invertible (2 : R)] in
/-- Closing cuts in a death is the same elementary death. -/
theorem reindex_deathMat (W : Web C E) (f : C' ↪ C) :
    (W.addCircle.reindex f).proj ⬝ W.deathMat P = (W.reindex f).deathMat P := by
  ext σ τ
  simp only [proj, Matrix.diagonal_mul, deathMat]
  by_cases h : σ ∘ some = τ <;> by_cases hA : (W.reindex f).Adm τ <;>
    simp_all [chi, reindex_addCircle, addCircle_adm, reindex_adm_imp W f]

omit [Invertible (2 : R)] [Fintype E'] [DecidableEq E'] in
/-- Closing cuts in a renaming is the same renaming. -/
theorem reindex_relabelMat (W : Web C E) (f : C' ↪ C) (e : E ≃ E') :
    (W.reindex f).proj ⬝ (W.relabelMat e : Matrix _ _ R) = (W.reindex f).relabelMat e := by
  ext σ τ
  simp only [proj, Matrix.diagonal_mul, relabelMat]
  by_cases h : (W.reindex f).Adm σ <;>
    simp [chi, reindex_adm_imp W f, *]

omit [Fintype E] in
/-- Changing the boundary pairing commutes with surgery. -/
theorem reglue_surgery (W : Web C E) (θ : Perm C) (a b : E) :
    (W.surgery a b).reglue θ = (W.reglue θ).surgery a b := by
  ext p <;> simp [reglue, surgery, mul_assoc]

omit [Fintype E] [DecidableEq E] in
/-- Changing the boundary pairing commutes with adding a bare circle. -/
theorem reglue_addCircle (W : Web C E) (θ : Perm C) :
    W.addCircle.reglue θ = (W.reglue θ).addCircle := by
  refine Web.ext (Equiv.ext fun p => ?_) rfl
  cases p with
  | none => simp [reglue, addCircle, Perm.mul_apply,
      Perm.viaEmbedding_apply_of_notMem θ (W.out.trans Function.Embedding.some) none (by simp)]
  | some p =>
    simpa [reglue, addCircle, Perm.mul_apply] using
      (congrArg (optionCongr W.next)
        (viaEmbedding_naturality θ W.out Function.Embedding.some p))

omit [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] in
/-- Changing the boundary pairing commutes with arc renaming. -/
theorem reglue_relabel (W : Web C E) (θ : Perm C) (e : E ≃ E') :
    (W.relabel e).reglue θ = (W.reglue θ).relabel e := by
  refine Web.ext (Equiv.ext fun p => ?_) rfl
  simpa [reglue, relabel, Perm.mul_apply, Equiv.permCongr_apply] using
    congrArg (fun q => e (W.next (e.symm q)))
      (viaEmbedding_naturality θ W.out e.toEmbedding (e.symm p))

omit [DecidableEq E] in
/-- Boundary re-pairing does not change the dot matrix. -/
theorem reglue_dotMat (W : Web C E) (θ : Perm C) (p : E) :
    (W.reglue θ).dotMat P p = W.dotMat P p := by
  simp only [dotMat, reglue_adm]

omit [Invertible (2 : R)] [DecidableEq E] in
/-- Boundary re-pairing does not change the saddle matrix. -/
theorem reglue_saddleMat (W : Web C E) (θ : Perm C) (a b : E) :
    (W.reglue θ).saddleMat P a b = W.saddleMat P a b := by
  simp only [saddleMat, reglue_adm]

omit [Invertible (2 : R)] [Fintype E] [DecidableEq E] in
/-- Boundary re-pairing does not change the birth matrix. -/
theorem reglue_birthMat (W : Web C E) (θ : Perm C) :
    (W.reglue θ).birthMat P = W.birthMat P := by
  exact funext fun σ => funext fun τ => congrArg (· * _)
    (chi_congr (and_congr_left fun _ => reglue_adm θ))

omit [Invertible (2 : R)] [Fintype E] [DecidableEq E] in
/-- Boundary re-pairing does not change the death matrix. -/
theorem reglue_deathMat (W : Web C E) (θ : Perm C) :
    (W.reglue θ).deathMat P = W.deathMat P := by
  exact funext fun σ => funext fun τ => congrArg (· * _)
    (chi_congr (and_congr_left fun _ => reglue_adm θ))

omit [Invertible (2 : R)] [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] in
/-- Boundary re-pairing does not change a renaming matrix. -/
theorem reglue_relabelMat (W : Web C E) (θ : Perm C) (e : E ≃ E') :
    ((W.reglue θ).relabelMat e : Matrix _ _ R) = W.relabelMat e := by
  exact funext fun σ => funext fun τ => chi_congr (and_congr_left fun _ => reglue_adm θ)

omit [Fintype E] [DecidableEq E] in
/-- Equality of sum-indexed colourings can be checked on the two summands. -/
theorem colour_sum_ext_iff {σ τ : E ⊕ E₂ → Bool} :
    σ = τ ↔ σ ∘ Sum.inl = τ ∘ Sum.inl ∧ σ ∘ Sum.inr = τ ∘ Sum.inr :=
  ⟨fun h => ⟨congrArg (· ∘ Sum.inl) h, congrArg (· ∘ Sum.inr) h⟩,
    fun h => funext fun p => match p with
      | Sum.inl p => congrFun h.1 p
      | Sum.inr p => congrFun h.2 p⟩

omit [Invertible (2 : R)] in
omit [DecidableEq E] in
/-- Disjoint union of diagonal matrices is diagonal on the sum of arc sets. -/
theorem tmul_diagonal [Fintype E₂]
    (f : ColFun E R) (g : ColFun E₂ R) :
    tmul (Matrix.diagonal f) (Matrix.diagonal g) =
      Matrix.diagonal (fun σ => f (σ ∘ Sum.inl) * g (σ ∘ Sum.inr)) := by
  ext σ τ
  by_cases hl : σ ∘ Sum.inl = τ ∘ Sum.inl <;>
    by_cases hr : σ ∘ Sum.inr = τ ∘ Sum.inr <;>
      simp [tmul, Matrix.diagonal_apply, colour_sum_ext_iff, hl, hr]

/-- Move a fresh bare circle from the whole union to the left summand. -/
def optionSumLeft : Option (E ⊕ E₂) ≃ Option E ⊕ E₂ where
  toFun
    | none => Sum.inl none
    | some (Sum.inl p) => Sum.inl (some p)
    | some (Sum.inr p) => Sum.inr p
  invFun
    | Sum.inl none => none
    | Sum.inl (some p) => some (Sum.inl p)
    | Sum.inr p => some (Sum.inr p)
  left_inv := by rintro (_ | (_ | _)) <;> rfl
  right_inv := by rintro ((_ | _) | _) <;> rfl

variable [Fintype E₂] [DecidableEq E₂]

omit [Fintype E] [DecidableEq E] [Fintype E₂] [DecidableEq E₂] in
/-- Adding a bare circle in the left summand is a relabelled global birth. -/
theorem tensor_addCircle_left (W : Web C₁ E) (V : Web C₂ E₂) :
    (W.tensor V).addCircle.relabel optionSumLeft = W.addCircle.tensor V := by
  refine Web.ext (Equiv.ext fun p => ?_) (Function.Embedding.ext fun c => ?_)
  · rcases p with ((_ | _) | _) <;> rfl
  · cases c <;> rfl

omit [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] [Fintype E₂] [DecidableEq E₂] in
/-- Arc renaming in the left summand is a renaming of the union. -/
theorem tensor_relabel_left (W : Web C₁ E) (V : Web C₂ E₂) (e : E ≃ E') :
    (W.tensor V).relabel (sumCongr e (Equiv.refl E₂)) = (W.relabel e).tensor V := by
  refine Web.ext (Equiv.ext fun p => ?_) (Function.Embedding.ext fun c => ?_)
  · cases p <;> rfl
  · cases c <;> rfl

omit [Fintype E] [Fintype E₂] in
/-- A saddle in the left summand is an ordinary saddle on the union. -/
theorem tensor_surgery_left (W : Web C₁ E) (V : Web C₂ E₂) (a b : E) :
    (W.tensor V).surgery (Sum.inl a) (Sum.inl b) = (W.surgery a b).tensor V := by
  refine Web.ext ?_ rfl
  change swap (Sum.inl a) (Sum.inl b) * sumCongr W.next V.next =
    sumCongr (swap a b * W.next) V.next
  rw [← Perm.sumCongr_swap_refl, Perm.sumCongr_mul]
  rfl

omit [Invertible (2 : R)] in
/-- A projection entry records admissibility and equality of its two states. -/
theorem proj_apply_chi (W : Web C E) (σ τ : E → Bool) :
    (W.proj : Matrix _ _ R) σ τ = chi (W.Adm σ ∧ σ = τ) := by
  by_cases h : σ = τ
  · subst τ
    exact (proj_apply_self W σ).trans
      (chi_congr ⟨And.left, fun h => ⟨h, rfl⟩⟩).symm
  · exact (proj_apply_ne W h).trans (chi_neg fun hh => h hh.2).symm

omit [DecidableEq E₂] in
omit [DecidableEq E] in
/-- Disjoint union of a dot with a cylinder is an ordinary dot. -/
theorem dotMat_tmul_proj (W : Web C₁ E) (V : Web C₂ E₂) (p : E) :
    tmul (W.dotMat P p) V.proj = (W.tensor V).dotMat P (Sum.inl p) := by
  simp only [dotMat, proj, tmul_diagonal]
  exact congrArg Matrix.diagonal (funext fun σ => by
    simp [tensor_adm, ← chi_mul_chi, Pigments.dot, mul_assoc, mul_left_comm, mul_comm])

omit [Invertible (2 : R)] [DecidableEq E₂] in
omit [DecidableEq E] in
/-- Disjoint union of a saddle with a cylinder is an ordinary saddle. -/
theorem saddleMat_tmul_proj (W : Web C₁ E) (V : Web C₂ E₂) (a b : E) :
    tmul (W.saddleMat P a b) V.proj = (W.tensor V).saddleMat P (Sum.inl a) (Sum.inl b) := by
  simp only [saddleMat, proj, tmul_diagonal]
  exact congrArg Matrix.diagonal (funext fun σ => by
    simp [tensor_adm, ← chi_mul_chi, mul_assoc, mul_left_comm, mul_comm])

omit [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E'] in
omit [Invertible (2 : R)] in
/-- Disjoint union of an arc renaming with a cylinder is an arc renaming. -/
theorem relabelMat_tmul_proj (W : Web C₁ E) (V : Web C₂ E₂) (e : E ≃ E') :
    tmul (W.relabelMat e : Matrix _ _ R) V.proj =
      (W.tensor V).relabelMat (sumCongr e (Equiv.refl E₂)) := by
  ext σ τ
  simp only [tmul, relabelMat, proj_apply_chi, chi_mul_chi]
  exact chi_congr (by
    simp [tensor_adm, Function.comp_def, funext_iff, Sum.forall,
      and_assoc, and_left_comm, eq_comm])

omit [Invertible (2 : R)] in
/-- A birth in the left summand is an ordinary birth followed by arc renaming. -/
theorem birthMat_tmul_proj (W : Web C₁ E) (V : Web C₂ E₂) :
    (W.tensor V).birthMat P ⬝ (W.tensor V).addCircle.relabelMat optionSumLeft =
      tmul (W.birthMat P) V.proj := by
  ext σ τ
  rw [mul_relabelMat_apply]
  simp only [birthMat, tmul, proj_apply_chi, addCircle_adm, tensor_adm]
  have hsplit : (τ ∘ optionSumLeft) ∘ some = σ ↔
      (τ ∘ Sum.inl) ∘ some = σ ∘ Sum.inl ∧ τ ∘ Sum.inr = σ ∘ Sum.inr :=
    colour_sum_ext_iff
  by_cases hl : (τ ∘ Sum.inl) ∘ some = σ ∘ Sum.inl <;>
    by_cases hr : τ ∘ Sum.inr = σ ∘ Sum.inr <;>
      by_cases hW : W.Adm (σ ∘ Sum.inl) <;>
        by_cases hV : V.Adm (σ ∘ Sum.inr) <;>
          simp_all [chi, Function.comp_def, optionSumLeft, eq_comm]

end Web

/-- Ordinary Morse presentations are stable under gluing boundary cuts. -/
theorem IsMorseFoam.reindex [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {W : Web C E} {W' : Web C E'} {d : ℤ} {M : Matrix (E → Bool) (E' → Bool) R}
    (h : IsMorseFoam P k W W' d M) (f : C' ↪ C) :
    IsMorseFoam P k (W.reindex f) (W'.reindex f) d ((W.reindex f).proj ⬝ M) := by
  induction h with
  | zero W W' d =>
    simpa only [Matrix.mul_zero] using IsMorseFoam.zero (W.reindex f) (W'.reindex f) d
  | add _ _ h₁ h₂ => simpa only [Matrix.mul_add] using h₁.add h₂
  | smul a _ h => simpa only [Matrix.mul_smul] using h.smul a
  | id W => simpa only [reindex_proj_mul_proj] using IsMorseFoam.id (W.reindex f)
  | comp h₁ h₂ ih₁ ih₂ =>
    simpa only [← Matrix.mul_assoc, (h₁.isFoam.supported.reindex f).mul_proj]
      using ih₁.comp ih₂
  | dot W p => simpa only [reindex_dotMat] using IsMorseFoam.dot (W.reindex f) p
  | saddle W a b h =>
    simpa only [reindex_surgery, reindex_saddleMat] using
      IsMorseFoam.saddle (P := P) (k := k) (W.reindex f) a b h
  | birth W =>
    simpa only [reindex_addCircle, reindex_birthMat] using
      IsMorseFoam.birth (P := P) (k := k) (W.reindex f)
  | death W => simpa only [← reindex_addCircle, ← reindex_deathMat] using
      (IsMorseFoam.death (P := P) (k := k) (W.reindex f))
  | relabel W e =>
    simpa only [reindex_relabel, reindex_relabelMat] using
      IsMorseFoam.relabel (P := P) (k := k) (W.reindex f) e

/-- Ordinary Morse presentations are stable under boundary re-pairing. -/
theorem IsMorseFoam.reglue [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {W : Web C E} {W' : Web C E'} {d : ℤ} {M : Matrix (E → Bool) (E' → Bool) R}
    (h : IsMorseFoam P k W W' d M) (θ : Perm C) :
    IsMorseFoam P k (W.reglue θ) (W'.reglue θ) d M := by
  induction h with
  | zero W W' d => exact IsMorseFoam.zero (W.reglue θ) (W'.reglue θ) d
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ h => exact h.smul a
  | id W => simpa only [reglue_proj] using IsMorseFoam.id (W.reglue θ)
  | comp _ _ h₁ h₂ => exact h₁.comp h₂
  | dot W p => simpa only [reglue_dotMat] using IsMorseFoam.dot (W.reglue θ) p
  | saddle W a b h =>
    simpa only [reglue_saddleMat, ← reglue_surgery] using
      IsMorseFoam.saddle (P := P) (k := k) (W.reglue θ) a b h
  | birth W =>
    simpa only [reglue_birthMat, ← reglue_addCircle] using
      IsMorseFoam.birth (P := P) (k := k) (W.reglue θ)
  | death W =>
    simpa only [reglue_deathMat, ← reglue_addCircle] using
      IsMorseFoam.death (P := P) (k := k) (W.reglue θ)
  | relabel W e =>
    simpa only [reglue_relabelMat, ← reglue_relabel] using
      IsMorseFoam.relabel (P := P) (k := k) (W.reglue θ) e

/-- Reindexing the quantum degree along an equality changes no presentation. -/
theorem IsMorseFoam.of_eq [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {W : Web C E} {W' : Web C E'} {d d' : ℤ} {M : Matrix (E → Bool) (E' → Bool) R}
    (h : IsMorseFoam P k W W' d M) (hd : d = d') : IsMorseFoam P k W W' d' M := hd ▸ h

/-- Reversing an ordinary Morse presentation transposes its matrix. -/
theorem IsMorseFoam.transpose [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {W : Web C E} {W' : Web C E'} {d : ℤ} {M : Matrix (E → Bool) (E' → Bool) R}
    (h : IsMorseFoam P k W W' d M) : IsMorseFoam P k W' W d M.transpose := by
  induction h with
  | zero W W' d => simpa only [Matrix.transpose_zero] using IsMorseFoam.zero W' W d
  | add _ _ h₁ h₂ => simpa only [Matrix.transpose_add] using h₁.add h₂
  | smul a _ h => simpa only [Matrix.transpose_smul] using h.smul a
  | id W => simpa only [Web.proj, Matrix.diagonal_transpose] using IsMorseFoam.id W
  | comp _ _ h₁ h₂ => simpa only [Matrix.transpose_mul] using (h₂.comp h₁).of_eq (add_comm _ _)
  | dot W p => simpa only [Web.dotMat, Matrix.diagonal_transpose] using IsMorseFoam.dot W p
  | saddle W a b h =>
    simpa only [surgery_surgery, surgery_saddleMat,
      show (W.saddleMat P a b).transpose = W.saddleMat P a b from Matrix.diagonal_transpose _] using
      IsMorseFoam.saddle (P := P) (k := k) (W.surgery a b) a b h
  | birth W => exact IsMorseFoam.death W
  | death W => exact IsMorseFoam.birth W
  | relabel W e =>
    simpa only [transpose_relabelMat, relabel_relabel_symm] using
      IsMorseFoam.relabel (P := P) (k := k) (W.relabel e) e.symm

/-- Tensoring an ordinary Morse presentation with a stationary web on the right
uses no new generators. -/
theorem IsMorseFoam.tensor_right [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] [Fintype E₂] [DecidableEq E₂]
    {W : Web C₁ E} {W' : Web C₁ E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R}
    (h : IsMorseFoam P k W W' d M) (V : Web C₂ E₂) :
    IsMorseFoam P k (W.tensor V) (W'.tensor V) d (Web.tmul M V.proj) := by
  induction h with
  | zero W W' d =>
    convert IsMorseFoam.zero (P := P) (k := k) (W.tensor V) (W'.tensor V) d using 1
    exact funext fun σ => funext fun τ => zero_mul _
  | add _ _ h₁ h₂ => simpa only [Web.add_tmul] using h₁.add h₂
  | smul a _ h =>
    convert h.smul a using 1
    exact funext fun σ => funext fun τ => smul_mul_assoc _ _ _
  | id W => simpa only [Web.tmul_proj] using IsMorseFoam.id (P := P) (k := k) (W.tensor V)
  | comp h₁ h₂ ih₁ ih₂ =>
    simpa only [Web.tmul_mul_tmul, (supported_proj V).mul_proj] using ih₁.comp ih₂
  | dot W p =>
    simpa only [Web.dotMat_tmul_proj] using
      IsMorseFoam.dot (P := P) (k := k) (W.tensor V) (Sum.inl p)
  | saddle W a b hab =>
    simpa only [Web.saddleMat_tmul_proj, Web.tensor_surgery_left] using
      IsMorseFoam.saddle (P := P) (k := k) (W.tensor V) (Sum.inl a) (Sum.inl b)
        (fun h => hab (Sum.inl_injective h))
  | birth W =>
    simpa only [Web.birthMat_tmul_proj, Web.tensor_addCircle_left, add_zero] using
      (IsMorseFoam.birth (P := P) (k := k) (W.tensor V)).comp
        (IsMorseFoam.relabel (P := P) (k := k) (W.tensor V).addCircle Web.optionSumLeft)
  | death W =>
    have hb : IsMorseFoam P k (W.tensor V) (W.addCircle.tensor V) (-1)
        (Web.tmul (W.birthMat P) V.proj) := by
      simpa only [Web.birthMat_tmul_proj, Web.tensor_addCircle_left, add_zero] using
        (IsMorseFoam.birth (P := P) (k := k) (W.tensor V)).comp
          (IsMorseFoam.relabel (P := P) (k := k) (W.tensor V).addCircle Web.optionSumLeft)
    convert hb.transpose using 1
    exact funext fun σ => funext fun τ => congrArg (_ * ·)
      (congrFun (congrFun (Matrix.diagonal_transpose (fun υ => (chi (V.Adm υ) : R)))
        (σ ∘ Sum.inr)) (τ ∘ Sum.inr)).symm
  | relabel W e =>
    simpa only [Web.relabelMat_tmul_proj, Web.tensor_relabel_left] using
      IsMorseFoam.relabel (P := P) (k := k) (W.tensor V) (sumCongr e (Equiv.refl E₂))

namespace Web

variable [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']

omit [Invertible (2 : R)] [Fintype E'] [DecidableEq E'] in
/-- Renaming the source arcs selects the corresponding row. -/
theorem transpose_relabelMat_mul_apply {ι : Type} (W : Web C E) (e : E ≃ E')
    (M : Matrix (E → Bool) ι R) (σ : E' → Bool) (τ : ι) :
    ((W.relabelMat e).transpose ⬝ M) σ τ =
      chi (W.Adm (σ ∘ e)) * M (σ ∘ e) τ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ ∘ e)]
  all_goals simp_all [Matrix.transpose_apply, relabelMat, chi, eq_comm]
  by_cases hA : W.Adm (σ ∘ e) <;> simp_all

end Web

/-- Renaming both presentations transports an ordinary Morse foam. -/
theorem IsMorseFoam.relabel_both {F F' : Type}
    [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    [Fintype F] [DecidableEq F] [Fintype F'] [DecidableEq F']
    {W : Web C E} {W' : Web C E'} {d : ℤ} {M : Matrix (E → Bool) (E' → Bool) R}
    (h : IsMorseFoam P k W W' d M) (e : E ≃ F) (e' : E' ≃ F') :
    IsMorseFoam P k (W.relabel e) (W'.relabel e') d
      (fun σ τ => M (σ ∘ e) (τ ∘ e')) := by
  convert (((IsMorseFoam.relabel (P := P) (k := k) W e).transpose.comp h).comp
    (IsMorseFoam.relabel (P := P) (k := k) W' e')).of_eq (show 0 + d + 0 = d by omega) using 1
  ext σ τ
  rw [Web.mul_relabelMat_apply, Web.transpose_relabelMat_mul_apply]
  by_cases hz : M (σ ∘ e) (τ ∘ e') = 0
  · simp only [hz, mul_zero, zero_mul]
  · simp only [chi_pos (h.isFoam.supported _ _ hz).1,
      chi_pos (h.isFoam.supported _ _ hz).2.1, one_mul, mul_one]

/-- Renaming the boundary labels does not alter an ordinary Morse matrix. -/
theorem IsMorseFoam.reindex_equiv [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] {W : Web C E} {W' : Web C E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R} (h : IsMorseFoam P k W W' d M)
    (e : C' ≃ C) : IsMorseFoam P k (W.reindex e.toEmbedding)
      (W'.reindex e.toEmbedding) d M := by
  convert h.reindex e.toEmbedding using 1
  have hp : (W.reindex e.toEmbedding).proj = (W.proj : Matrix _ _ R) :=
    congrArg Matrix.diagonal (funext fun σ => chi_congr ((reindex_adm e.toEmbedding).trans
      ⟨And.left, fun hs => ⟨hs, fun c hc =>
        (hc ⟨e.symm c, e.apply_symm_apply c⟩).elim⟩⟩))
  exact (hp ▸ h.isFoam.supported.proj_mul).symm

namespace Web

/-- Interchanging the two components only renames boundary labels and arcs. -/
theorem tensor_comm_relabel (W : Web C₁ E₁) (V : Web C₂ E₂) :
    ((W.tensor V).reindex (sumComm C₂ C₁).toEmbedding).relabel (sumComm E₁ E₂) =
      V.tensor W := by
  refine Web.ext (Equiv.ext fun p => ?_) (Function.Embedding.ext fun c => ?_)
  · cases p <;> rfl
  · cases c <;> rfl

end Web

/-- Tensoring with a stationary web on the left also uses no new generators. -/
theorem IsMorseFoam.tensor_left [Fintype E] [DecidableEq E]
    [Fintype E'] [DecidableEq E'] [Fintype E₂] [DecidableEq E₂]
    {W : Web C₁ E} {W' : Web C₁ E'} {d : ℤ}
    {M : Matrix (E → Bool) (E' → Bool) R}
    (h : IsMorseFoam P k W W' d M) (V : Web C₂ E₂) :
    IsMorseFoam P k (V.tensor W) (V.tensor W') d (Web.tmul V.proj M) := by
  have hs := ((h.tensor_right V).reindex_equiv (sumComm C₂ C₁)).relabel_both
    (sumComm E E₂) (sumComm E' E₂)
  rw [Web.tensor_comm_relabel, Web.tensor_comm_relabel] at hs
  convert hs using 1
  exact funext fun σ => funext fun τ => mul_comm _ _

/-- Disjoint union can be expanded into ordinary Morse composites. -/
theorem IsMorseFoam.tmul [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    [Fintype E₁'] [DecidableEq E₁'] [Fintype E₂'] [DecidableEq E₂']
    {W : Web C₁ E₁} {W' : Web C₁ E₁'} {V : Web C₂ E₂} {V' : Web C₂ E₂'}
    {d d' : ℤ} {M : Matrix (E₁ → Bool) (E₁' → Bool) R}
    {N : Matrix (E₂ → Bool) (E₂' → Bool) R}
    (h : IsMorseFoam P k W W' d M) (g : IsMorseFoam P k V V' d' N) :
    IsMorseFoam P k (W.tensor V) (W'.tensor V') (d + d') (Web.tmul M N) := by
  simpa only [Web.tmul_mul_tmul, h.isFoam.supported.mul_proj, g.isFoam.supported.proj_mul]
    using (h.tensor_right V).comp (g.tensor_left W')

/-- Every generated foam admits a presentation using only ordinary Morse
composites. This eliminates all three planar constructors, without asserting
spanning by cup-cap normal forms (F l.1181–1200, 1213–1219). -/
theorem IsFoam.isMorseFoam [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {W : Web C E} {W' : Web C E'} {d : ℤ} {M : Matrix (E → Bool) (E' → Bool) R}
    (h : IsFoam P k W W' d M) : IsMorseFoam P k W W' d M := by
  induction h with
  | zero W W' d => exact IsMorseFoam.zero W W' d
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | smul a _ h => exact h.smul a
  | id W => exact IsMorseFoam.id W
  | comp _ _ h₁ h₂ => exact h₁.comp h₂
  | dot W p => exact IsMorseFoam.dot W p
  | saddle W a b hab => exact IsMorseFoam.saddle W a b hab
  | birth W => exact IsMorseFoam.birth W
  | death W => exact IsMorseFoam.death W
  | relabel W e => exact IsMorseFoam.relabel W e
  | reindex f _ h => exact h.reindex f
  | reglue θ _ h => exact h.reglue θ
  | tmul _ _ h₁ h₂ => exact h₁.tmul h₂

/-- The ordinary Morse and planar-generated presentations define the same lattice. -/
theorem isFoam_iff_isMorseFoam [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
    {W : Web C E} {W' : Web C E'} {d : ℤ} {M : Matrix (E → Bool) (E' → Bool) R} :
    IsFoam P k W W' d M ↔ IsMorseFoam P k W W' d M :=
  ⟨IsFoam.isMorseFoam, IsMorseFoam.isFoam⟩

end ExoticS4.Gl2.Tangle
