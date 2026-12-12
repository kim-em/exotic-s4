import Mathlib

/-!
# The skein algebra of the four-holed sphere

The Grothendieck group of the page category of paper X is the Kauffman bracket skein algebra
of the four-holed sphere, and Proposition X:7.3 (X 4202–4290: stacking with a planar
generator is exact on the heart whose simples are the irreducibly labelled multicurves) has
a shadow there: the structure constants in the basis of irreducibly labelled multicurves lie
in `ℕ[A², A⁻²]` (`blueprint/spikes/X-page-trace-support.md`, Section 1(a) and target 2).

This file sets up the algebra by the presentation of Bullock and Przytycki and states that
positivity.

* `SkeinData R`: the unit `a = A²` and the four peripheral classes `z, y, p, q`, in a
  commutative ring `R`. For `R = ℤ[A^{±1}][z, y, p, q]` the algebra below is the skein
  algebra.
* `Skein D`: generators `x₁ = c_B = γ_{(1,0)}`, `x₂ = c_C = γ_{(0,1)}`, `x₃ = γ_{(1,1)}`,
  three commutation relations and the cubic relation. The normalization is that of the
  state sum `scripts/four_holed_skein.py`: `⟨crossing⟩ = A ⟨A-smoothing⟩ + A⁻¹ ⟨B-smoothing⟩`
  and the first factor of a product is on top.
* `Skein.triple`: the Farey recursion. A triple `(γ_u, γ_v, γ_{u+v})` with `det(u, v) = 1`
  satisfies `γ_u γ_v = a γ_{u+v} + a⁻¹ γ_{u-v} + P`, where `P` is the peripheral term of the
  class of `u + v` mod 2, and the two moves `(u, v) ↦ (u, u + v)`, `(u + v, v)` define the
  next curve by this formula. The two starting triples `(x₁, x₂, x₃)` and `(x₂, x₁, x₃')`,
  `x₃' = γ_{(-1,1)}`, reach every slope.
* `Skein.band`: the irreducibly labelled multicurves `S_n(γ) ∏ S_{m_i}(a_i)`, with `S_n` the
  Chebyshev polynomials of the second kind, and `Skein.cone`, the span of the bands with
  coefficients in `ℕ[a, a⁻¹]`.
* `Skein.BandsPositive D`: the product of two bands is in the cone. This is a `Prop`, not
  proved here in general.
* Proved cases: `x₁ x₂` and `x₂ x₁` (`x₁_mul_x₂_mem_cone`, `x₂_mul_x₁_mem_cone`), the squares
  of the generators (`sq_mem_cone`), and the first product of two curves meeting four times,
  `γ_{(1,1)} γ_{(-1,1)}` (`x₃_mul_x₃'`, `x₃_mul_x₃'_mem_cone`), which uses the cubic relation:
  `x₃ x₃' = a⁻² S₂(x₁) + a² S₂(x₂) + a⁻¹ P₁ x₁ + a P₂ x₂ + Σ S₂(aᵢ) + z y p q + 2`.
-/

namespace ExoticS4.PageTrace

/-- The parameters of the skein algebra of the four-holed sphere: `a = A²` and the classes
of the four boundary curves. -/
structure SkeinData (R : Type) [CommRing R] where
  /-- The square of the Kauffman variable. -/
  a : Rˣ
  /-- The peripheral class at the puncture `(0, 0)`. -/
  z : R
  /-- The peripheral class at the puncture `(1, 0)`. -/
  y : R
  /-- The peripheral class at the puncture `(0, 1)`. -/
  p : R
  /-- The peripheral class at the puncture `(1, 1)`. -/
  q : R

namespace SkeinData

variable {R : Type} [CommRing R] (D : SkeinData R)

/-- `A⁻²`. -/
def b : R := ((D.a⁻¹ : Rˣ) : R)

/-- The peripheral term of the slopes congruent to `(1, 0)` mod 2. -/
def P₁ : R := D.p * D.q + D.z * D.y

/-- The peripheral term of the slopes congruent to `(0, 1)` mod 2. -/
def P₂ : R := D.y * D.q + D.z * D.p

/-- The peripheral term of the slopes congruent to `(1, 1)` mod 2. -/
def P₃ : R := D.y * D.p + D.z * D.q

/-- The constant of the cubic relation. -/
def K : R :=
  D.z ^ 2 + D.y ^ 2 + D.p ^ 2 + D.q ^ 2 + D.z * D.y * D.p * D.q - ((D.a : R) + D.b) ^ 2

theorem a_mul_b : (D.a : R) * D.b = 1 := by simp [b]

/-- The relations of Bullock and Przytycki. -/
inductive Rel : FreeAlgebra R (Fin 3) → FreeAlgebra R (Fin 3) → Prop
  | r12 : Rel
      ((D.a : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1) -
        D.b • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0))
      (((D.a : R) ^ 2 - D.b ^ 2) • FreeAlgebra.ι R 2 + (((D.a : R) - D.b) * D.P₃) • 1)
  | r23 : Rel
      ((D.a : R) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2) -
        D.b • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1))
      (((D.a : R) ^ 2 - D.b ^ 2) • FreeAlgebra.ι R 0 + (((D.a : R) - D.b) * D.P₁) • 1)
  | r31 : Rel
      ((D.a : R) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 0) -
        D.b • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 2))
      (((D.a : R) ^ 2 - D.b ^ 2) • FreeAlgebra.ι R 1 + (((D.a : R) - D.b) * D.P₂) • 1)
  | cubic : Rel
      ((D.a : R) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2))
      (((D.a : R) ^ 2) • (FreeAlgebra.ι R 0 * FreeAlgebra.ι R 0) +
        (D.b ^ 2) • (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 1) +
        ((D.a : R) ^ 2) • (FreeAlgebra.ι R 2 * FreeAlgebra.ι R 2) +
        ((D.a : R) * D.P₁) • FreeAlgebra.ι R 0 + (D.b * D.P₂) • FreeAlgebra.ι R 1 +
        ((D.a : R) * D.P₃) • FreeAlgebra.ι R 2 + D.K • 1)

end SkeinData

/-- The skein algebra of the four-holed sphere, by generators and relations. -/
abbrev Skein {R : Type} [CommRing R] (D : SkeinData R) : Type := RingQuot D.Rel

namespace Skein

variable {R : Type} [CommRing R] (D : SkeinData R)

/-- The quotient map from the free algebra. -/
noncomputable def mk : FreeAlgebra R (Fin 3) →ₐ[R] Skein D := RingQuot.mkAlgHom R D.Rel

/-- The curve `c_B = γ_{(1,0)}`, the node of `B`. -/
noncomputable def x₁ : Skein D := mk D (FreeAlgebra.ι R 0)

/-- The curve `c_C = γ_{(0,1)}`, the node of `C`. -/
noncomputable def x₂ : Skein D := mk D (FreeAlgebra.ι R 1)

/-- The curve `γ_{(1,1)}`. -/
noncomputable def x₃ : Skein D := mk D (FreeAlgebra.ι R 2)

theorem rel12 : (D.a : R) • (x₁ D * x₂ D) - D.b • (x₂ D * x₁ D) =
    ((D.a : R) ^ 2 - D.b ^ 2) • x₃ D + (((D.a : R) - D.b) * D.P₃) • (1 : Skein D) := by
  simpa [x₁, x₂, x₃, mk] using RingQuot.mkAlgHom_rel R (SkeinData.Rel.r12 (D := D))

theorem rel23 : (D.a : R) • (x₂ D * x₃ D) - D.b • (x₃ D * x₂ D) =
    ((D.a : R) ^ 2 - D.b ^ 2) • x₁ D + (((D.a : R) - D.b) * D.P₁) • (1 : Skein D) := by
  simpa [x₁, x₂, x₃, mk] using RingQuot.mkAlgHom_rel R (SkeinData.Rel.r23 (D := D))

theorem rel31 : (D.a : R) • (x₃ D * x₁ D) - D.b • (x₁ D * x₃ D) =
    ((D.a : R) ^ 2 - D.b ^ 2) • x₂ D + (((D.a : R) - D.b) * D.P₂) • (1 : Skein D) := by
  simpa [x₁, x₂, x₃, mk] using RingQuot.mkAlgHom_rel R (SkeinData.Rel.r31 (D := D))

theorem cubic : (D.a : R) • (x₁ D * x₂ D * x₃ D) =
    ((D.a : R) ^ 2) • (x₁ D * x₁ D) + (D.b ^ 2) • (x₂ D * x₂ D) +
      ((D.a : R) ^ 2) • (x₃ D * x₃ D) + ((D.a : R) * D.P₁) • x₁ D + (D.b * D.P₂) • x₂ D +
      ((D.a : R) * D.P₃) • x₃ D + D.K • (1 : Skein D) := by
  simpa [x₁, x₂, x₃, mk] using RingQuot.mkAlgHom_rel R (SkeinData.Rel.cubic (D := D))

/-! ### The Farey recursion -/

/-- A Farey triple of curves: `γ_u`, `γ_v`, `γ_{u+v}` for a basis `u, v` of `ℤ²` with
`det(u, v) = 1`, with the peripheral terms of the three classes mod 2. -/
structure Triple where
  /-- The slope `u`. -/
  su : ℤ × ℤ
  /-- The slope `v`. -/
  sv : ℤ × ℤ
  /-- The curve of slope `u`. -/
  cu : Skein D
  /-- The curve of slope `v`. -/
  cv : Skein D
  /-- The curve of slope `u + v`. -/
  cw : Skein D
  /-- The peripheral term of the class of `u`. -/
  pu : R
  /-- The peripheral term of the class of `v`. -/
  pv : R
  /-- The peripheral term of the class of `u + v`. -/
  pw : R

/-- The next curve of a product `c c'` of curves of slopes `s, s'` with `det(s, s') = 1`:
the curve `γ_{s+s'}`, given `γ_{s-s'} = d` and the peripheral term `P`, from
`c c' = a γ_{s+s'} + a⁻¹ γ_{s-s'} + P`. -/
noncomputable def next (c c' d : Skein D) (P : R) : Skein D :=
  D.b • (c * c' - D.b • d - P • (1 : Skein D))

/-- The curve `γ_{(-1,1)}`. -/
noncomputable def x₃' : Skein D := next D (x₂ D) (x₁ D) (x₃ D) D.P₃

/-- The starting triples: `(x₁, x₂, x₃)` for the slopes `u = (1, 0)`, `v = (0, 1)`, and
`(x₂, x₁, x₃')` for `u = (0, 1)`, `v = (-1, 0)`. -/
noncomputable def start : Bool → Triple D
  | false => ⟨(1, 0), (0, 1), x₁ D, x₂ D, x₃ D, D.P₁, D.P₂, D.P₃⟩
  | true => ⟨(0, 1), (-1, 0), x₂ D, x₁ D, x₃' D, D.P₂, D.P₁, D.P₃⟩

/-- The two moves of the Farey recursion: `false` is `(u, v) ↦ (u, u + v)`, `true` is
`(u, v) ↦ (u + v, v)`. -/
noncomputable def Triple.step (t : Triple D) : Bool → Triple D
  | false => ⟨t.su, t.su + t.sv, t.cu, t.cw, next D t.cu t.cw t.cv t.pv, t.pu, t.pw, t.pv⟩
  | true => ⟨t.su + t.sv, t.sv, t.cw, t.cv, next D t.cw t.cv t.cu t.pu, t.pw, t.pv, t.pu⟩

/-- The Farey triple reached from a starting triple by a word of moves. -/
noncomputable def triple (neg : Bool) (w : List Bool) : Triple D :=
  w.foldl (Triple.step D) (start D neg)

theorem triple_det (neg : Bool) (w : List Bool) :
    (triple D neg w).su.1 * (triple D neg w).sv.2 -
      (triple D neg w).su.2 * (triple D neg w).sv.1 = 1 := by
  induction w using List.reverseRecOn with
  | nil => cases neg <;> simp [triple, start]
  | append_singleton w m ih =>
    simp only [triple, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    cases m <;> simp only [Triple.step, Prod.fst_add, Prod.snd_add] <;> linarith

/-- The essential nonperipheral simple closed curves: the entries of the Farey triples. -/
def IsCurve (c : Skein D) : Prop :=
  ∃ neg w, c = (triple D neg w).cu ∨ c = (triple D neg w).cv ∨ c = (triple D neg w).cw

theorem isCurve_x₁ : IsCurve D (x₁ D) := ⟨false, [], Or.inl rfl⟩

theorem isCurve_x₂ : IsCurve D (x₂ D) := ⟨false, [], Or.inr (Or.inl rfl)⟩

theorem isCurve_x₃ : IsCurve D (x₃ D) := ⟨false, [], Or.inr (Or.inr rfl)⟩

theorem isCurve_x₃' : IsCurve D (x₃' D) := ⟨true, [], Or.inr (Or.inr rfl)⟩

/-! ### Bands and positivity -/

/-- The Chebyshev polynomials of the second kind in `x / 2`, normalized by `S₀ = 1`,
`S₁ = x`, `S_{n+2} = x S_{n+1} - S_n`: the simple label of highest weight `n` on a curve. -/
def cheb {S : Type} [Ring S] (x : S) : ℕ → S
  | 0 => 1
  | 1 => x
  | n + 2 => x * cheb x (n + 1) - cheb x n

/-- The irreducibly labelled multicurve `S_n(c) S_{m_z}(z) S_{m_y}(y) S_{m_p}(p) S_{m_q}(q)`. -/
noncomputable def band (c : Skein D) (n mz my mp mq : ℕ) : Skein D :=
  (cheb D.z mz * cheb D.y my * cheb D.p mp * cheb D.q mq) • cheb c n

/-- The irreducibly labelled multicurves. -/
def IsBand (B : Skein D) : Prop :=
  ∃ c, IsCurve D c ∧ ∃ n mz my mp mq, B = band D c n mz my mp mq

/-- The combinations of irreducibly labelled multicurves with coefficients in
`ℕ[a, a⁻¹]`. -/
noncomputable def cone : AddSubmonoid (Skein D) :=
  AddSubmonoid.closure {e | ∃ k : ℤ, ∃ B, IsBand D B ∧ e = (((D.a ^ k : Rˣ) : R)) • B}

/-- **Positivity in the basis of irreducibly labelled multicurves**, the shadow of
Proposition X:7.3 in the Grothendieck group: a product of two bands is a combination of
bands with coefficients in `ℕ[A², A⁻²]`. -/
def BandsPositive : Prop :=
  ∀ B B', IsBand D B → IsBand D B' → B * B' ∈ cone D

variable {D}

theorem smul_band_mem_cone {c : Skein D} (hc : IsCurve D c) (k : ℤ) (n mz my mp mq : ℕ) :
    (((D.a ^ k : Rˣ) : R)) • band D c n mz my mp mq ∈ cone D :=
  AddSubmonoid.subset_closure ⟨k, _, ⟨c, hc, n, mz, my, mp, mq, rfl⟩, rfl⟩

/-- A term `(a^k m) • S_n(c)` with `m` a product of bands of the peripheral classes. -/
theorem term_mem_cone {c : Skein D} (hc : IsCurve D c) (k : ℤ) (n mz my mp mq : ℕ)
    {r : R}
    (hr : r = ((D.a ^ k : Rˣ) : R) * (cheb D.z mz * cheb D.y my * cheb D.p mp * cheb D.q mq)) :
    r • cheb c n ∈ cone D := by
  rw [hr, mul_smul]
  exact smul_band_mem_cone hc k n mz my mp mq

variable (D)

/-! ### The first products -/

/-- `c_C c_B = a γ_{(-1,1)} + a⁻¹ γ_{(1,1)} + P₃`. -/
theorem x₂_mul_x₁ : x₂ D * x₁ D =
    (D.a : R) • x₃' D + D.b • x₃ D + D.P₃ • (1 : Skein D) := by
  have hab := D.a_mul_b
  simp only [x₃', next]
  match_scalars <;> grind

/-- `c_B c_C = a γ_{(1,1)} + a⁻¹ γ_{(-1,1)} + P₃`. -/
theorem x₁_mul_x₂ : x₁ D * x₂ D =
    (D.a : R) • x₃ D + D.b • x₃' D + D.P₃ • (1 : Skein D) := by
  have hab := D.a_mul_b
  have h := congrArg (fun e => D.b • e) (rel12 D)
  simp only [x₃', next] at h ⊢
  rw [← sub_eq_zero] at h ⊢
  rw [← sub_eq_zero.mpr h]
  rw [← sub_eq_zero]
  match_scalars <;> grind

/-- **The product of the two curves of slopes `(1, 1)` and `(-1, 1)`**, which meet four
times: `x₃ x₃' = a⁻² x₁² + a² x₂² + a⁻¹ P₁ x₁ + a P₂ x₂ + K`. -/
theorem x₃_mul_x₃' : x₃ D * x₃' D =
    (D.b ^ 2) • (x₁ D * x₁ D) + ((D.a : R) ^ 2) • (x₂ D * x₂ D) + (D.b * D.P₁) • x₁ D +
      ((D.a : R) * D.P₂) • x₂ D + D.K • (1 : Skein D) := by
  have hab := D.a_mul_b
  have h23 := congrArg (fun e => e * x₁ D) (rel23 D)
  have h31 := congrArg (fun e => x₂ D * e) (rel31 D)
  have h12 := congrArg (fun e => e * x₃ D) (rel12 D)
  have hc := cubic D
  simp only [x₃', next, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    mul_assoc, mul_one, one_mul] at h23 h31 h12 hc ⊢
  rw [← sub_eq_zero] at h23 h31 h12 hc ⊢
  have key : ∀ e₁ e₂ e₃ e₄ e : Skein D, e₁ = 0 → e₂ = 0 → e₃ = 0 → e₄ = 0 →
      e - (-e₁ + e₂ - e₃ + e₄) = 0 → e = 0 := by
    rintro e₁ e₂ e₃ e₄ e rfl rfl rfl rfl h
    simpa using h
  apply key _ _ _ _ _ h23 h31 h12 hc
  match_scalars <;> grind

/-! ### Positivity of the first products -/

theorem b_eq_zpow : D.b = ((D.a ^ (-1 : ℤ) : Rˣ) : R) := by simp [SkeinData.b]

theorem b_sq_eq_zpow : D.b ^ 2 = ((D.a ^ (-2 : ℤ) : Rˣ) : R) := by
  rw [show (-2 : ℤ) = (-1) * 2 by norm_num, zpow_mul]
  simp [SkeinData.b]

theorem a_sq_eq_zpow : (D.a : R) ^ 2 = ((D.a ^ (2 : ℤ) : Rˣ) : R) := by
  simp [zpow_ofNat]

/-- `c_B c_C` is positive. -/
theorem x₁_mul_x₂_mem_cone : x₁ D * x₂ D ∈ cone D := by
  have e : x₁ D * x₂ D = (D.a : R) • x₃ D + D.b • x₃' D + (D.y * D.p) • (1 : Skein D) +
      (D.z * D.q) • (1 : Skein D) := by
    rw [x₁_mul_x₂, SkeinData.P₃]; module
  rw [e]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact term_mem_cone (isCurve_x₃ D) 1 1 0 0 0 0 (by simp [cheb])
  · exact term_mem_cone (isCurve_x₃' D) (-1) 1 0 0 0 0 (by simp [cheb, SkeinData.b])
  · exact term_mem_cone (isCurve_x₁ D) 0 0 0 1 1 0 (by simp [cheb])
  · exact term_mem_cone (isCurve_x₁ D) 0 0 1 0 0 1 (by simp [cheb])

/-- `c_C c_B` is positive. -/
theorem x₂_mul_x₁_mem_cone : x₂ D * x₁ D ∈ cone D := by
  have e : x₂ D * x₁ D = (D.a : R) • x₃' D + D.b • x₃ D + (D.y * D.p) • (1 : Skein D) +
      (D.z * D.q) • (1 : Skein D) := by
    rw [x₂_mul_x₁, SkeinData.P₃]; module
  rw [e]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
  · exact term_mem_cone (isCurve_x₃' D) 1 1 0 0 0 0 (by simp [cheb])
  · exact term_mem_cone (isCurve_x₃ D) (-1) 1 0 0 0 0 (by simp [cheb, SkeinData.b])
  · exact term_mem_cone (isCurve_x₁ D) 0 0 0 1 1 0 (by simp [cheb])
  · exact term_mem_cone (isCurve_x₁ D) 0 0 1 0 0 1 (by simp [cheb])

/-- The square of a curve is positive: `c² = S₂(c) + 1`. -/
theorem sq_mem_cone {c : Skein D} (hc : IsCurve D c) : c * c ∈ cone D := by
  have e : c * c = (1 : R) • cheb c 2 + (1 : R) • cheb c 0 := by
    simp [cheb]
  rw [e]
  refine add_mem ?_ ?_
  · exact term_mem_cone hc 0 2 0 0 0 0 (by simp [cheb])
  · exact term_mem_cone hc 0 0 0 0 0 0 (by simp [cheb])

/-- The product `γ_{(1,1)} γ_{(-1,1)}` in the basis of irreducibly labelled multicurves. -/
theorem x₃_mul_x₃'_bands : x₃ D * x₃' D =
    (D.b ^ 2) • cheb (x₁ D) 2 + ((D.a : R) ^ 2) • cheb (x₂ D) 2 +
      (D.b * (D.p * D.q)) • x₁ D + (D.b * (D.z * D.y)) • x₁ D +
      ((D.a : R) * (D.y * D.q)) • x₂ D + ((D.a : R) * (D.z * D.p)) • x₂ D +
      cheb D.z 2 • (1 : Skein D) + cheb D.y 2 • (1 : Skein D) + cheb D.p 2 • (1 : Skein D) +
      cheb D.q 2 • (1 : Skein D) + (D.z * D.y * D.p * D.q) • (1 : Skein D) +
      (1 : R) • (1 : Skein D) + (1 : R) • (1 : Skein D) := by
  have hab := D.a_mul_b
  rw [x₃_mul_x₃']
  simp only [cheb, SkeinData.K, SkeinData.P₁, SkeinData.P₂]
  match_scalars <;> grind

/-- **`γ_{(1,1)} γ_{(-1,1)}` is positive.** The constant term is `2`: the negative constant
`-(a + a⁻¹)²` of the cubic relation is absorbed by the bands `S₂`. -/
theorem x₃_mul_x₃'_mem_cone : x₃ D * x₃' D ∈ cone D := by
  rw [x₃_mul_x₃'_bands]
  have h1 := isCurve_x₁ D
  have h2 := isCurve_x₂ D
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem
    (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact term_mem_cone h1 (-2) 2 0 0 0 0 (by simp [cheb, b_sq_eq_zpow])
  · exact term_mem_cone h2 2 2 0 0 0 0 (by simp [cheb, zpow_ofNat])
  · exact term_mem_cone h1 (-1) 1 0 0 1 1 (by simp [cheb, SkeinData.b])
  · exact term_mem_cone h1 (-1) 1 1 1 0 0 (by simp [cheb, SkeinData.b])
  · exact term_mem_cone h2 1 1 0 1 0 1 (by simp [cheb])
  · exact term_mem_cone h2 1 1 1 0 1 0 (by simp [cheb])
  · exact term_mem_cone h1 0 0 2 0 0 0 (by simp [cheb])
  · exact term_mem_cone h1 0 0 0 2 0 0 (by simp [cheb])
  · exact term_mem_cone h1 0 0 0 0 2 0 (by simp [cheb])
  · exact term_mem_cone h1 0 0 0 0 0 2 (by simp [cheb])
  · exact term_mem_cone h1 0 0 1 1 1 1 (by simp [cheb])
  · exact term_mem_cone h1 0 0 0 0 0 0 (by simp [cheb])
  · exact term_mem_cone h1 0 0 0 0 0 0 (by simp [cheb])

end Skein

end ExoticS4.PageTrace
