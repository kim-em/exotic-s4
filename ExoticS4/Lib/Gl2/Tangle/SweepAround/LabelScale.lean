/- Coefficients which depend on labels of the resolutions. -/
module

public import ExoticS4.Lib.Gl2.Tangle.SweepAround.StateConjugation

/-!
# Coefficients which depend on labels of the resolutions

The sign between the front and back maps and the condition of equal external degree depend only on
the resolutions of the crossings. Changes of cuts which keep these resolutions commute with both.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle.SweepAround
open CategoryTheory
variable {A : Type*} [Category A] [Preadditive A] {M M' N N' : Mat_ A} {T U : Type*}

/-- Multiply each entry by a coefficient which depends on the labels of its ends. -/
def labelScale (s : M.ι → T) (t : N.ι → U) (c : T → U → ℤ) (f : M ⟶ N) : M ⟶ N :=
  fun i j => c (s i) (t j) • f i j

theorem labelScale_precomp {s' : M'.ι → T} {s : M.ι → T} {t : N.ι → U} {u : M' ⟶ M}
    (hu : Preserves s' s u) (c : T → U → ℤ) (f : M ⟶ N) :
    u ≫ labelScale s t c f = labelScale s' t c (u ≫ f) := by
  funext i j
  rw [labelScale, Mat_.comp_apply, Mat_.comp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : u i a = 0
  · rw [h, Limits.zero_comp, Limits.zero_comp, smul_zero]
  · rw [labelScale, hu i a h, Preadditive.comp_zsmul]

theorem labelScale_postcomp {s : M.ι → T} {t : N.ι → U} {t' : N'.ι → U} {v : N ⟶ N'}
    (hv : Preserves t t' v) (c : T → U → ℤ) (f : M ⟶ N) :
    labelScale s t c f ≫ v = labelScale s t' c (f ≫ v) := by
  funext i j
  rw [labelScale, Mat_.comp_apply, Mat_.comp_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : v b j = 0
  · rw [h, Limits.comp_zero, Limits.comp_zero, smul_zero]
  · rw [labelScale, hv b j h, Preadditive.zsmul_comp]

/-- If two maps agree up to a sign in equal external degree, then so do their composites with
matrices which keep the labels. -/
theorem gradePart_conj {s' : M'.ι → T} {s : M.ι → T} {t : N.ι → U} {t' : N'.ι → U} {u : M' ⟶ M}
    {v : N ⟶ N'} (hu : Preserves s' s u) (hv : Preserves t t' v) {p q : T → ℤ} {p' q' : U → ℤ}
    {ε : T → U → ℤ} {f g : M ⟶ N} (h : gradePart (fun i => p (s i)) (fun j => p' (t j)) f =
      fun i j => ε (s i) (t j) • gradePart (fun i => q (s i)) (fun j => q' (t j)) g i j) :
    gradePart (fun i => p (s' i)) (fun j => p' (t' j)) (u ≫ f ≫ v) = fun i j => ε (s' i) (t' j) •
      gradePart (fun i => q (s' i)) (fun j => q' (t' j)) (u ≫ g ≫ v) i j := by
  have a {K L : Mat_ A} (x : K.ι → T) (y : L.ι → U) (f : K ⟶ L) :
      gradePart (fun i => p (x i)) (fun j => p' (y j)) f =
        labelScale x y (fun a b => if p a = p' b then 1 else 0) f := by
    funext i j
    simp only [gradePart, labelScale, ite_smul, one_smul, zero_smul]
  have b {K L : Mat_ A} (x : K.ι → T) (y : L.ι → U) (g : K ⟶ L) :
      (fun i j => ε (x i) (y j) • gradePart (fun i => q (x i)) (fun j => q' (y j)) g i j) =
        labelScale x y (fun a b => if q a = q' b then ε a b else 0) g := by
    funext i j
    simp only [gradePart, labelScale, ite_smul, zero_smul, smul_ite, smul_zero]
  rw [a, b] at h ⊢
  rw [← labelScale_precomp hu, ← labelScale_postcomp hv, h, labelScale_postcomp hv,
    labelScale_precomp hu]

/-- A filtered map stays filtered between matrices which keep the labels. -/
theorem filtered_conj {s' : M'.ι → T} {s : M.ι → T} {t : N.ι → U} {t' : N'.ι → U} {u : M' ⟶ M}
    {v : N ⟶ N'} (hu : Preserves s' s u) (hv : Preserves t t' v) {p : T → ℤ} {p' : U → ℤ}
    {f : M ⟶ N} (h : Filtered (fun i => p (s i)) (fun j => p' (t j)) f) :
    Filtered (fun i => p (s' i)) (fun j => p' (t' j)) (u ≫ f ≫ v) := by
  have e : labelScale s t (fun a b => if p a ≤ p' b then 1 else 0) f = f := by
    funext i j
    by_cases hz : f i j = 0
    · rw [labelScale, hz, smul_zero]
    · rw [labelScale, ite_eq_left (h i j hz), one_smul]
  intro i j hn
  by_contra hl
  refine hn ?_
  rw [← e, labelScale_postcomp hv, labelScale_precomp hu, labelScale, ite_eq_right hl, zero_smul]

end ExoticS4.Gl2.Tangle.SweepAround
