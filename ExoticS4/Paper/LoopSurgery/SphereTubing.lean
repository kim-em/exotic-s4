/-
Paper F, Lemma 6.2 and the generator relation in the proof of Lemma 6.4.
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Sphere insertions under tubing and vanishing of the undotted sweeps (F l.≈3681-3833)

Lemma 6.2 of paper F (F l.≈3681-3695) attaches to an oriented two-sphere `S`, transverse to a
tangle with zero signed intersection, an undotted insertion `U_S` and a dotted insertion `D_S`.
For disjoint spheres joined by an oriented tube along an arc off the tangle,
`D_{S#T} = D_S D_T` and `U_{S#T} = U_S D_T + D_S U_T`. A sphere bounding a ball off the tangle has
`(U, D) = (0, 1)`, and a short tube between `S` and its reverse `-S` is such a sphere, giving the
reversal formulas `D_{-S} = D_S⁻¹` and `U_{-S} D_{-S}⁻¹ = -U_S D_S⁻¹` (F l.≈3694, 3725-3727).

In the proof of Lemma 6.4 (F l.≈3783-3838), on the second page of the bar spectral sequence for
gluing the caps, the dotted sweeps `D_i` at the surgery circles are invertible (F l.≈3580-3581).
At a generator cap `M_j × I`, the hole spheres of the passages through `M_j`, oriented as
boundaries of the deleted balls, are tubed along a tree; their oriented connected sum bounds the
complementary ball, so it has `(U, D) = (0, 1)`. Reading the hole spheres back in meridian
orientations gives `Σ_i A_{ji} U_i D_i⁻¹ = 0`, and invertibility of `A` over `k` forces every
`U_i` to vanish (F l.≈3816-3833).

This file formalizes the algebra of these steps. Insertions are elements of a commutative ring
`R` (for the paper, `R` is the relevant page, a `k`-algebra); the dotted insertions are units.

* `sphereClass U D = D + U ε` in `DualNumber R`; `sphereClass_tube` turns the tubing rules into
  multiplicativity, and `logDeriv_tube` shows that `U D⁻¹` is additive under tubing.
* `reversal_of_tube_trivial` derives the reversal formulas from the triviality of `S # (-S)`.
* `SignedPassages` records the passages of the surgery circles through the generators, and
  `SignedPassages.matrix` the signed count `A`. `SignedPassages.generator_relation` derives
  `Σ_i A_{ji} • U_i D_i⁻¹ = 0` from the triviality of the tube at generator `j`.
* `SignedPassages.undotted_eq_zero` concludes `U_i = 0` when `A` is invertible over `k`.

**Scope.** Not formalized here: the geometric construction of the insertions as sweeps and their
isotopy invariance and tubing formulas (Lemma 6.2 itself; they enter as hypotheses through the
algebraic rules above), the bar spectral sequence and its second page, the invertibility of the
dotted sweeps on that page, the identification of the polygon insertions `U_i, D_i`, and the
inductive width argument of Lemma 6.4.
-/

@[expose] public section

namespace ExoticS4.LoopSurgery

open TrivSqZeroExt

variable {R : Type*} [CommRing R]

/-! ### The tubing rules as multiplicativity -/

/-- The pair `(U, D)` of an undotted and a dotted sphere insertion, packaged as the dual number
`D + U ε`. Under it, the tubing rules of Lemma 6.2 (F l.≈3685-3686) become multiplicativity. -/
def sphereClass (U D : R) : DualNumber R := inl D + inr U

@[simp] theorem sphereClass_fst (U D : R) : (sphereClass U D).fst = D := by
  simp [sphereClass]

@[simp] theorem sphereClass_snd (U D : R) : (sphereClass U D).snd = U := by
  simp [sphereClass]

/-- The trivial pair `(U, D) = (0, 1)` of a sphere bounding a ball off the tangle (F l.≈3726) is
the unit `1` of the dual numbers. -/
@[simp] theorem sphereClass_zero_one : sphereClass (0 : R) 1 = 1 := by
  ext <;> simp

/-- Tubing (Lemma 6.2, F l.≈3685-3686): the pair `(U_S D_T + D_S U_T, D_S D_T)` of `S # T` is the
product of the dual numbers of `S` and `T`. -/
theorem sphereClass_tube (U₁ D₁ U₂ D₂ : R) :
    sphereClass (U₁ * D₂ + D₁ * U₂) (D₁ * D₂) = sphereClass U₁ D₁ * sphereClass U₂ D₂ := by
  ext
  · simp
  · simp [snd_mul]; ring

/-- `U D⁻¹` is additive under tubing (F l.≈3820): if `D_S, D_T` are invertible, then
`U_{S#T} D_{S#T}⁻¹ = U_S D_S⁻¹ + U_T D_T⁻¹`. -/
theorem logDeriv_tube (U₁ U₂ : R) (D₁ D₂ : Rˣ) :
    (U₁ * D₂ + D₁ * U₂) * ↑(D₁ * D₂)⁻¹ = U₁ * ↑D₁⁻¹ + U₂ * ↑D₂⁻¹ := by
  rw [mul_inv_rev, Units.val_mul, add_mul]
  congr 1
  · calc U₁ * D₂ * (↑D₂⁻¹ * ↑D₁⁻¹) = U₁ * ↑D₁⁻¹ * (D₂ * ↑D₂⁻¹) := by ring
      _ = U₁ * ↑D₁⁻¹ := by simp
  · calc D₁ * U₂ * (↑D₂⁻¹ * ↑D₁⁻¹) = U₂ * ↑D₂⁻¹ * (D₁ * ↑D₁⁻¹) := by ring
      _ = U₂ * ↑D₂⁻¹ := by simp

/-- Iterated tubing: for a finite family of spheres whose dotted insertions `u a` are units, the
tube of all of them has dotted insertion `∏ u a`, and its `U D⁻¹` is the sum of the `U D⁻¹` of
the spheres. -/
theorem logDeriv_prod {ι : Type*} (s : Finset ι) (x : ι → DualNumber R) (u : ι → Rˣ)
    (hu : ∀ a ∈ s, (x a).fst = u a) :
    (∏ a ∈ s, x a).fst = ↑(∏ a ∈ s, u a) ∧
      (∏ a ∈ s, x a).snd * ↑(∏ a ∈ s, u a)⁻¹ = ∑ a ∈ s, (x a).snd * ↑(u a)⁻¹ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun a ha => hu a (Finset.mem_insert_of_mem ha)
    have hb' := hu b (Finset.mem_insert_self b s)
    rw [Finset.prod_insert hb, Finset.prod_insert hb, Finset.sum_insert hb, ← ih₂, fst_mul,
      snd_mul, ih₁, hb']
    refine ⟨by simp, ?_⟩
    simpa [mul_comm, add_comm] using
      logDeriv_tube (x b).snd (∏ a ∈ s, x a).snd (u b) (∏ a ∈ s, u a)

/-! ### Reversal -/

/-- The undotted insertion of the reversed sphere `-S`, as determined by the reversal formulas
`D_{-S} = D_S⁻¹` and `U_{-S} D_{-S}⁻¹ = -U_S D_S⁻¹` (F l.≈3694): `U_{-S} = -U_S D_S⁻²`. -/
def reversedU (U : R) (D : Rˣ) : R := -(U * ↑D⁻¹ * ↑D⁻¹)

/-- The reversal formulas (F l.≈3694, 3725-3727): if the tube `S # S'` has the trivial pair
`(0, 1)`, as the short tube between `S` and its reverse `S' = -S` does, then `D_{S'} = D_S⁻¹`
and `U_{S'} D_{S'}⁻¹ = -U_S D_S⁻¹`; equivalently `U_{S'} = reversedU U_S D_S`. -/
theorem reversal_of_tube_trivial (U U' D' : R) (D : Rˣ)
    (h : sphereClass U (D : R) * sphereClass U' D' = 1) :
    D' = ↑D⁻¹ ∧ U' * D = -(U * ↑D⁻¹) ∧ U' = reversedU U D := by
  rw [← sphereClass_tube, ← sphereClass_zero_one] at h
  have hD : (D : R) * D' = 1 := by simpa using congrArg TrivSqZeroExt.fst h
  have hU : U * D' + D * U' = 0 := by simpa using congrArg TrivSqZeroExt.snd h
  have hD' : D' = ↑D⁻¹ := by
    calc D' = ↑D⁻¹ * (D * D') := by simp [← mul_assoc]
      _ = ↑D⁻¹ := by rw [hD, mul_one]
  subst hD'
  have hU' : U' = reversedU U D := by
    calc U' = ↑D⁻¹ * (D * U') := by simp [← mul_assoc]
      _ = ↑D⁻¹ * -(U * ↑D⁻¹) := by rw [eq_neg_of_add_eq_zero_right hU]
      _ = reversedU U D := by unfold reversedU; ring
  refine ⟨rfl, ?_, hU'⟩
  rw [hU', reversedU]
  calc -(U * ↑D⁻¹ * ↑D⁻¹) * ↑D = -(U * ↑D⁻¹) * (↑D⁻¹ * ↑D) := by ring
    _ = -(U * ↑D⁻¹) := by simp

/-- Conversely, the reversed pair `(reversedU U D, D⁻¹)` tubes with `(U, D)` to the trivial
pair. -/
theorem sphereClass_mul_reversed (U : R) (D : Rˣ) :
    sphereClass U (D : R) * sphereClass (reversedU U D) ↑D⁻¹ = 1 := by
  rw [← sphereClass_tube, ← sphereClass_zero_one]
  congr 1
  · unfold reversedU
    calc U * ↑D⁻¹ + ↑D * -(U * ↑D⁻¹ * ↑D⁻¹) = U * ↑D⁻¹ * (1 - ↑D * ↑D⁻¹) := by ring
      _ = 0 := by simp
  · simp

/-! ### Passages and the generator relation -/

/-- The passages of the surgery circles through the generator caps (Section 6.1 of F): passage
`a` belongs to the circle `loop a`, passes through generator `gen a`, with sign `sign a`. This
matches the structure `ExoticS4.LoopSurgery.Passages` (fields `loop gen sign`, `matrix`) used for
the surgery matrix elsewhere. -/
structure SignedPassages (n r : ℕ) where
  /-- The surgery circle of the passage. -/
  loop : Fin n → Fin r
  /-- The generator the passage goes through. -/
  gen : Fin n → Fin r
  /-- The sign of the passage. -/
  sign : Fin n → ℤˣ

namespace SignedPassages

variable {n r : ℕ} (P : SignedPassages n r)

/-- The surgery matrix `A j i = Σ_{a | loop a = i ∧ gen a = j} sign a`, the signed count of
passages of circle `i` through generator `j`. -/
def matrix : Matrix (Fin r) (Fin r) ℤ := fun j i =>
  ∑ a with P.loop a = i ∧ P.gen a = j, (P.sign a : ℤ)

/-- The dotted insertion of the hole sphere at passage `a`: the meridian sphere of circle
`loop a` with orientation `sign a`, so `D_{loop a}^{sign a}`. -/
def passageD (D : Fin r → Rˣ) (a : Fin n) : Rˣ :=
  if P.sign a = 1 then D (P.loop a) else (D (P.loop a))⁻¹

/-- The undotted insertion of the hole sphere at passage `a`: `U_{loop a}` for a positive
passage and the reversed insertion otherwise. -/
def passageU (U : Fin r → R) (D : Fin r → Rˣ) (a : Fin n) : R :=
  if P.sign a = 1 then U (P.loop a) else reversedU (U (P.loop a)) (D (P.loop a))

/-- The dual number of the hole sphere at passage `a`. -/
def passageSphere (U : Fin r → R) (D : Fin r → Rˣ) (a : Fin n) : DualNumber R :=
  sphereClass (P.passageU U D a) (P.passageD D a)

/-- The hole sphere at passage `a` has `U D⁻¹ = sign a • U_{loop a} D_{loop a}⁻¹`: reversal makes
`U D⁻¹` odd (F l.≈3820-3821). -/
theorem passage_logDeriv (U : Fin r → R) (D : Fin r → Rˣ) (a : Fin n) :
    P.passageU U D a * ↑(P.passageD D a)⁻¹ =
      P.sign a • (U (P.loop a) * ↑(D (P.loop a))⁻¹) := by
  unfold passageU passageD
  rcases Int.units_eq_one_or (P.sign a) with h | h
  · simp [h]
  · simp only [h, (by decide : (-1 : ℤˣ) ≠ 1), ite_false, inv_inv, reversedU, Units.neg_smul,
      one_smul]
    calc -(U (P.loop a) * ↑(D (P.loop a))⁻¹ * ↑(D (P.loop a))⁻¹) * ↑(D (P.loop a))
        = -(U (P.loop a) * ↑(D (P.loop a))⁻¹) * (↑(D (P.loop a))⁻¹ * ↑(D (P.loop a))) := by ring
      _ = -(U (P.loop a) * ↑(D (P.loop a))⁻¹) := by simp

/-- Regrouping the passages through generator `j` by their circle. -/
theorem sum_gen_eq (w : Fin r → R) (j : Fin r) :
    ∑ a with P.gen a = j, P.sign a • w (P.loop a) = ∑ i, P.matrix j i • w i := by
  classical
  rw [← Finset.sum_fiberwise (Finset.univ.filter fun a => P.gen a = j) P.loop]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matrix, Finset.sum_smul, Finset.filter_filter]
  refine Finset.sum_congr (by ext a; simp [and_comm]) fun a ha => ?_
  rw [(Finset.mem_filter.1 ha).2.1, Units.smul_def]

/-- The generator relation in the proof of Lemma 6.4 (F l.≈3816-3833). If the tube of all hole
spheres at generator `j`, read in meridian orientations with the passage signs, has the trivial
pair `(0, 1)` (it bounds the complementary ball in `M_j`), then
`Σ_i A_{ji} • U_i D_i⁻¹ = 0`. -/
theorem generator_relation (U : Fin r → R) (D : Fin r → Rˣ) (j : Fin r)
    (h : ∏ a with P.gen a = j, P.passageSphere U D a = 1) :
    ∑ i, P.matrix j i • (U i * ↑(D i)⁻¹) = 0 := by
  obtain ⟨-, h₂⟩ := logDeriv_prod (Finset.univ.filter fun a => P.gen a = j)
    (P.passageSphere U D) (P.passageD D) fun a _ => by simp [passageSphere]
  rw [h, snd_one, zero_mul] at h₂
  rw [← sum_gen_eq, ← h₂.trans (Finset.sum_congr rfl fun a _ => ?_)]
  simp [passageSphere, passage_logDeriv]

end SignedPassages

/-! ### Invertibility of the surgery matrix -/

/-- If an integer matrix `A` is invertible over a field `k` and the elements `v i` of a
`k`-algebra satisfy `Σ_i A j i • v i = 0` for every `j`, then all `v i` vanish. -/
theorem eq_zero_of_matrix_relation {r : ℕ} (k : Type*) [Field k] [Algebra k R]
    (A : Matrix (Fin r) (Fin r) ℤ) (hA : IsUnit (A.map (Int.cast : ℤ → k)).det)
    (v : Fin r → R) (h : ∀ j, ∑ i, A j i • v i = 0) (i : Fin r) : v i = 0 := by
  set B := A.map (Int.cast : ℤ → k)
  have h' : ∀ j, ∑ l, B j l • v l = 0 := fun j => by
    simpa [B, Int.cast_smul_eq_zsmul] using h j
  calc v i = ∑ l, (B⁻¹ * B) i l • v l := by
        simp [Matrix.nonsing_inv_mul B hA, Matrix.one_apply]
    _ = ∑ j, B⁻¹ i j • ∑ l, B j l • v l := by
        simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
    _ = 0 := by simp [h']

/-- Vanishing of the undotted sweeps (F l.≈3832-3833): if the surgery matrix `A` is invertible
over `k` and the tube of the hole spheres at every generator is trivial, then every undotted
insertion `U_i` vanishes. -/
theorem SignedPassages.undotted_eq_zero {n r : ℕ} (P : SignedPassages n r) (k : Type*) [Field k]
    [Algebra k R] (hA : IsUnit (P.matrix.map (Int.cast : ℤ → k)).det)
    (U : Fin r → R) (D : Fin r → Rˣ)
    (h : ∀ j, ∏ a with P.gen a = j, P.passageSphere U D a = 1) (i : Fin r) : U i = 0 := by
  have := eq_zero_of_matrix_relation k P.matrix hA (fun i => U i * ↑(D i)⁻¹)
    (fun j => P.generator_relation U D j (h j)) i
  simpa using this

end ExoticS4.LoopSurgery
