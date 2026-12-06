module

public import ExoticS4.Lib.ArcGroup.ElementaryJets
public import ExoticS4.Lib.ArcGroup.ConstantDeterminant
import Mathlib.Algebra.Ring.Commute
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# From flag reflection to finite-jet surjectivity

In X §7 (lines 4755–4808), reflection in the Iwahori sends the upper root in
degree `j` to the lower root in degree `j+1`. Its matrix identity is only
projective. In the constant-determinant arc group its scalar factor has
constant square and therefore is itself constant. This works over every field.
When the image contains the constant matrices, the reflection and the constant
Weyl element generate all root monomials. The elementary generation theorem
then gives the entrywise conclusion of blueprint III.9.

The paper constructs the reflection on the Iwahori in `P = Π/𝔾ₘ` and states
its identity in projective matrices over Laurent series. The theorem below
uses the lift `σ : I →* I` in the repository's `AnnularTheory` interface and
its matrix identity up to a power-series unit. Its target is `J^g(k)`.
For the paper's separate passage from determinant-one to arbitrary projective
jets (X lines 4800–4808), the field is algebraically closed and two is invertible.
-/

@[expose] public section

noncomputable section

open Matrix PowerSeries
open scoped MatrixGroups PowerSeries

namespace ExoticS4

/-- Node III.8/III.9, matrix part (blueprint 4.1 item 8; X l.4755-4808): the affine Weyl element
conjugates the upper root group `1 + a uʲ E₁₂` to the lower root group `1 + c a u^{j+1} E₂₁`. -/
theorem weyl_conj_upper {k : Type*} [Field k] (c a : k) (j : ℕ) :
    (!![0, 1; PowerSeries.C c * PowerSeries.X, 0] : Matrix (Fin 2) (Fin 2) (PowerSeries k)) *
        !![1, PowerSeries.C a * PowerSeries.X ^ j; 0, 1] =
      !![1, 0; PowerSeries.C (c * a) * PowerSeries.X ^ (j + 1), 1] *
        !![0, 1; PowerSeries.C c * PowerSeries.X, 0] := by
  have h : PowerSeries.C c * PowerSeries.X * (PowerSeries.C a * PowerSeries.X ^ j) =
      PowerSeries.C (c * a) * PowerSeries.X ^ (j + 1) := by
    rw [map_mul]
    ring
  simp [h]

end ExoticS4

namespace ExoticS4.ArcGroup

private abbrev elementary {A : Type*} [CommRing A] {i j : Fin 2} (h : i ≠ j) (t : A) :=
  SpecialLinearGroup.toGL (SpecialLinearGroup.transvection h t)

private abbrev upper {A : Type*} [CommRing A] (t : A) :=
  elementary (i := (0 : Fin 2)) zero_ne_one t

private abbrev lower {A : Type*} [CommRing A] (t : A) :=
  elementary (i := (1 : Fin 2)) one_ne_zero t

private lemma upper_val {A : Type*} [CommRing A] (t : A) :
    (upper t).val = !![1, t; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper, elementary, SpecialLinearGroup.transvection_coe]

private lemma lower_val {A : Type*} [CommRing A] (t : A) :
    (lower t).val = !![1, 0; t, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower, elementary, SpecialLinearGroup.transvection_coe]

private lemma map_elementary {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {i j : Fin 2} (h : i ≠ j) (t : A) :
    GeneralLinearGroup.map f (elementary h t) = elementary h (f t) := by
  refine GeneralLinearGroup.ext fun p q ↦ ?_
  change f ((1 : Matrix (Fin 2) (Fin 2) A) p q + Matrix.single i j t p q) =
    (1 : Matrix (Fin 2) (Fin 2) B) p q + Matrix.single i j (f t) p q
  simp [Matrix.one_apply, Matrix.single_apply, apply_ite f]

private def swapAxes (A : Type*) [CommRing A] : GL (Fin 2) A := by
  have h : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) A) * !![0, 1; 1, 0] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  exact ⟨_, _, h, h⟩

private lemma map_swapAxes {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) :
    GeneralLinearGroup.map f (swapAxes A) = swapAxes B := by
  refine GeneralLinearGroup.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map_apply, swapAxes]

private lemma swap_lower {A : Type*} [CommRing A] (t : A) :
    swapAxes A * lower t * swapAxes A = upper t := by
  apply Units.ext
  change !![0, 1; 1, 0] * (lower t).val * !![0, 1; 1, 0] = (upper t).val
  rw [lower_val, upper_val]
  simp

private lemma mul_reflection_injective {A : Type*} [CommRing A] [IsDomain A]
    {d : A} (hd : d ≠ 0) : Function.Injective
    (fun M : Matrix (Fin 2) (Fin 2) A ↦ M * !![0, 1; d, 0]) := by
  intro M M' h
  ext i j
  fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun B ↦ B i 1) h
  · apply mul_right_cancel₀ hd
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun B ↦ B i 0) h

variable {k : Type*} [Field k]

/-- Take the square root before truncating: the two square roots agree up to
sign in the domain of arcs, including in characteristic two. -/
private lemma constant_unit_of_constant_square (s : k⟦X⟧ˣ) {d : k}
    (hs : (s : k⟦X⟧) ^ 2 = C d) :
    ∃ b : kˣ, (s : k⟦X⟧) = C (b : k) := by
  let a := Units.map (constantCoeff : k⟦X⟧ →+* k).toMonoidHom s
  have ha : (a : k) ^ 2 = d := by
    simpa [a] using congrArg (constantCoeff : k⟦X⟧ →+* k) hs
  have heq : (s : k⟦X⟧) ^ 2 = (C (a : k)) ^ 2 := by rw [← map_pow, ha, hs]
  rcases (Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg.mp heq with he | he
  · exact ⟨a, he⟩
  · exact ⟨-a, by simpa using he⟩

private lemma mem_of_projective_equality (H : Subgroup (GL (Fin 2) k⟦X⟧))
    (hc : ∀ b : GL (Fin 2) k, GeneralLinearGroup.map C b ∈ H)
    {g z : GL (Fin 2) k⟦X⟧} (hz : z ∈ H) (hzd : z ∈ constDetSubgroup k)
    (hg : g.val.det = 1) (s : k⟦X⟧ˣ) (he : g.val = (s : k⟦X⟧) • z.val) : g ∈ H := by
  obtain ⟨d, hd⟩ := mem_constDetSubgroup.mp hzd
  have hdet := congrArg Matrix.det he
  rw [hg, Matrix.det_smul, Fintype.card_fin, ← hd] at hdet
  have hs : (s : k⟦X⟧) ^ 2 = C (↑d⁻¹ : k) := by
    calc
      _ = ((s : k⟦X⟧) ^ 2 * C (d : k)) * C (↑d⁻¹ : k) := by simp [mul_assoc, ← map_mul]
      _ = _ := by rw [← hdet, one_mul]
  obtain ⟨b, hb⟩ := constant_unit_of_constant_square s hs
  have hscalar : GeneralLinearGroup.scalar (Fin 2) s ∈ H := by
    have h := hc (GeneralLinearGroup.scalar (Fin 2) b)
    rw [GeneralLinearGroup.map_scalar] at h
    convert h using 2
    exact Units.ext hb
  have hprod : g = GeneralLinearGroup.scalar (Fin 2) s * z := by
    apply Units.ext
    rw [Units.val_mul, GeneralLinearGroup.coe_scalar, he]
    ext i j
    simp [Matrix.scalar_apply]
  exact hprod ▸ H.mul_mem hscalar hz

/-- The matrix input of X Lemma 7.8 and the constant subgroup imply finite-jet
surjectivity (X lines 4796–4808). The flag identity allows an arbitrary unit
multiple over the power series ring. The conclusion compares entries modulo
`uᴺ` for constant-determinant arcs on field-valued points. -/
theorem exists_trunc_eq_of_flag_reflection {G : Type*} [Group G]
    (ν : G →* constDetSubgroup k) (I : Subgroup G) (σ : I →* I) (c : kˣ)
    (hI : ∀ x : G, x ∈ I ↔ constantCoeff ((ν x).val.val 1 0) = 0)
    (hσ : ∀ x : I, ∃ s : k⟦X⟧ˣ,
      (!![0, 1; C (c : k) * X, 0] : Matrix (Fin 2) (Fin 2) k⟦X⟧) * (ν x).val.val =
        (s : k⟦X⟧) • ((ν (σ x)).val.val * !![0, 1; C (c : k) * X, 0]))
    (hc : ∀ b : GL (Fin 2) k, ∃ x : G, (ν x).val = GeneralLinearGroup.map C b)
    (N : ℕ) (g : constDetSubgroup k) :
    ∃ x : G, ∀ i j, trunc N ((ν x).val.val i j) = trunc N (g.val.val i j) := by
  let f := (constDetSubgroup k).subtype.comp ν
  let H := f.range
  have hconst (b : GL (Fin 2) k) : GeneralLinearGroup.map C b ∈ H := hc b
  have hswap : swapAxes k⟦X⟧ ∈ H := map_swapAxes (C : k →+* k⟦X⟧) ▸ hconst (swapAxes k)
  have hstep (n : ℕ) (a : k) (hu : upper (C a * X ^ n) ∈ H) :
      lower (C ((c : k) * a) * X ^ (n + 1)) ∈ H := by
    obtain ⟨x, hx⟩ := hu
    change (ν x).val = upper (C a * X ^ n) at hx
    have hxI : x ∈ I := (hI x).mpr (by rw [hx, upper_val]; simp)
    let y : I := ⟨x, hxI⟩
    obtain ⟨s, hs⟩ := hσ y
    change _ * (ν x).val.val = _ at hs
    rw [hx, upper_val, ExoticS4.weyl_conj_upper] at hs
    apply mem_of_projective_equality H hconst (z := (ν (σ y)).val) ⟨σ y, rfl⟩
      (ν (σ y)).property (by simp) s
    have hc₀ : C (c : k) ≠ 0 := by simp
    apply mul_reflection_injective (mul_ne_zero hc₀ X_ne_zero)
    simpa only [lower_val, Matrix.smul_mul] using hs
  have hroots (n : ℕ) (a : k) :
      upper (C a * X ^ n) ∈ H ∧ lower (C a * X ^ n) ∈ H := by
    induction n generalizing a with
    | zero =>
      constructor
      · simpa [upper, map_elementary] using hconst (upper a)
      · simpa [lower, map_elementary] using hconst (lower a)
    | succ n ih =>
      have hl := hstep n ((↑c⁻¹ : k) * a) (ih _).1
      have hl' : lower (C a * X ^ (n + 1)) ∈ H := by
        simpa [← mul_assoc] using hl
      exact ⟨swap_lower (C a * X ^ (n + 1)) ▸ H.mul_mem (H.mul_mem hswap hl') hswap, hl'⟩
  cases N with
  | zero => exact ⟨1, by simp⟩
  | succ N =>
    refine exists_trunc_eq_of_jet_monomial_images (N + 1) f ?_ g.val ?_
    · intro i j hij a n _
      have h : elementary hij (C a * X ^ n) ∈ H := by
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · exact (hroots n a).1
        · exact (hroots n a).2
        · exact False.elim (hij rfl)
      obtain ⟨x, hx⟩ := h
      refine ⟨x, ?_⟩
      change GeneralLinearGroup.map (jet k (N + 1)).toRingHom (f x) = _
      have hj : jet k (N + 1) (C a) = AdjoinRoot.of _ a := (jet k (N + 1)).commutes a
      rw [hx, map_elementary]
      change elementary hij (jet k (N + 1) (C a * X ^ n)) = _
      simp only [map_mul, map_pow, jet_X, hj]
    · obtain ⟨d, hd⟩ := mem_constDetSubgroup.mp g.property
      obtain ⟨b, hb⟩ := GeneralLinearGroup.det_surjective (n := Fin 2) d
      obtain ⟨x, hx⟩ := hc b
      refine ⟨x, ?_⟩
      change GeneralLinearGroup.det (ν x).val = _
      rw [hx, GeneralLinearGroup.map_det, hb]
      exact Units.ext hd

end ExoticS4.ArcGroup
