/-
Matching webs and the normalization of their matrix lattices (F Lemma 2.2, l.1201-1247).
-/
module

public import ExoticS4.Lib.Gl2.Grading
public import ExoticS4.Lib.Gl2.Matching
public import ExoticS4.Lib.Gl2.Saddle
public import ExoticS4.Lib.Gl2.Tangle.Fibre

/-! # The matching lattice comparison

A permutation a is presented by the fully cut web with next permutation a⁻¹.
The inverse is essential: equality of incoming boundary colours then gives
invariance under b⁻¹a, as in the arc category. Arc functions are normalized
by Θ when regarded as diagonal matrices. This module establishes that
normalization and formulates the generated-lattice equality still required
for the FoamCat₀–Arc₀ comparison. It does not assume that equality.
-/

@[expose] public noncomputable section

namespace ExoticS4.Gl2.Tangle.MatchingModel

open Equiv CategoryTheory Web

variable {O : Type} [Fintype O] [DecidableEq O]
  {R : Type} [CommRing R] [Invertible (2 : R)]
  {k : Type} [CommRing k] [Algebra k R] (P : Pigments R)

/-- A fully cut permutation web, in the arc-category convention (F l.1201-1206). -/
def web (a : Perm O) : Web O O := ⟨a⁻¹, Function.Embedding.refl O⟩

/-- A matching arc object gives a foam object with a specified quantum shift. -/
def obj (a : Arc P k O) (n : ℤ) : FoamCat P k O where
  E := O
  web := web a.perm
  shift := n

omit [Fintype O] [DecidableEq O] in
/-- Every colouring is admissible on a fully cut web. -/
theorem adm (a : Perm O) (σ : O → Bool) : (web a).Adm σ :=
  fun p hp => (hp ⟨p, rfl⟩).elim

omit [Fintype O] [DecidableEq O] [Invertible (2 : R)] in
/-- Boundary support forces a matrix between matching webs to be diagonal. -/
theorem supported_offDiagonal {a b : Perm O} {M : Matrix (O → Bool) (O → Bool) R}
    (hM : Supported (web a) (web b) M) {σ τ : O → Bool} (hne : σ ≠ τ) : M σ τ = 0 := by
  by_contra h
  exact hne (hM σ τ h).2.2.1

omit [Fintype O] [DecidableEq O] [Invertible (2 : R)] in
/-- Incoming boundary colours give precisely the relative permutation used by Arc. -/
theorem supported_invariant {a b : Perm O} {M : Matrix (O → Bool) (O → Bool) R}
    (hM : Supported (web a) (web b) M) (σ : O → Bool) (hσ : M σ σ ≠ 0) :
    b⁻¹ * a ∈ colourStabilizer σ := by
  intro p
  simpa [web, bdIn, Perm.mul_apply] using (congrFun (hM σ σ hσ).2.2.2 (a p)).symm

omit [DecidableEq O] [Invertible (2 : R)] in
/-- Supported matching matrices are recovered from their diagonal. -/
theorem diagonal_diag {a b : Perm O} {M : Matrix (O → Bool) (O → Bool) R}
    (hM : Supported (web a) (web b) M) : Matrix.diagonal (Matrix.diag M) = M := by
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    exact Matrix.diagonal_apply_eq _ _
  · exact (Matrix.diagonal_apply_ne _ h).trans (supported_offDiagonal hM h).symm

/-- Normalize an arc function to a diagonal foam matrix by multiplying with Θ. -/
def encode : ColFun O R →ₗ[k] Matrix (O → Bool) (O → Bool) R :=
  (Matrix.diagonalLinearMap (O → Bool) k R).comp (LinearMap.mulLeft k P.theta)

/-- The inverse normalization on diagonal matrices. -/
def decode : Matrix (O → Bool) (O → Bool) R →ₗ[k] ColFun O R :=
  (LinearMap.mulLeft k (P.lam (1 : Perm O))).comp (Matrix.diagLinearMap (O → Bool) k R)

omit [DecidableEq O] [Invertible (2 : R)] in
/-- Formula for the normalization map. -/
theorem encode_apply (f : ColFun O R) :
    encode (k := k) P f = Matrix.diagonal (P.theta * f) := rfl

omit [DecidableEq O] [Invertible (2 : R)] in
/-- Formula for extracting the normalized diagonal. -/
theorem decode_apply (M : Matrix (O → Bool) (O → Bool) R) :
    decode (k := k) P M = P.lam (1 : Perm O) * Matrix.diag M := rfl

omit [DecidableEq O] in
/-- Arc normalization is reversible on every function. -/
theorem decode_encode (f : ColFun O R) : decode (k := k) P (encode (k := k) P f) = f := by
  rw [decode_apply, encode_apply, Matrix.diag_diagonal, ← mul_assoc, P.lam_one_mul_theta, one_mul]

omit [DecidableEq O] in
/-- Encoding is injective without any transcendence assumption. -/
theorem encode_injective : Function.Injective (encode (k := k) (O := O) P) :=
  Function.LeftInverse.injective (decode_encode P)

omit [DecidableEq O] in
/-- Normalization recovers every supported matching matrix. -/
theorem encode_decode {a b : Perm O} {M : Matrix (O → Bool) (O → Bool) R}
    (hM : Supported (web a) (web b) M) : encode (k := k) P (decode (k := k) P M) = M := by
  rw [encode_apply, decode_apply, ← mul_assoc, mul_comm P.theta (P.lam (1 : Perm O)),
    P.lam_one_mul_theta, one_mul]
  exact diagonal_diag hM

omit [Invertible (2 : R)] in
/-- Θ normalization converts the weighted arc product into matrix multiplication. -/
theorem encode_product (f g : ColFun O R) :
    encode (k := k) P (f * g * P.theta) = encode (k := k) P f ⬝ encode (k := k) P g := by
  rw [encode_apply, encode_apply, encode_apply, Matrix.diagonal_mul_diagonal]
  congr 1
  funext σ
  simp only [Pi.mul_apply]
  ring

/-- Arc composition has the same actual matrix product after normalization. -/
theorem encode_comp {a b c : Arc P k O} (f : a ⟶ b) (g : b ⟶ c) :
    encode (k := k) P (f ≫ g).val = encode (k := k) P f.val ⬝ encode (k := k) P g.val :=
  encode_product P f.val g.val

omit [DecidableEq O] in
/-- Arc functions vanish off invariant colourings, before any foam comparison. -/
theorem arc_hom_zero {a b : Arc P k O} (f : a ⟶ b) (σ : O → Bool)
    (hσ : b.perm⁻¹ * a.perm ∉ colourStabilizer σ) : f.val σ = 0 := by
  obtain ⟨g, _hg, heq⟩ := P.mem_homSub.1 f.property
  exact (congrFun heq σ).symm.trans
    (show P.lam (b.perm⁻¹ * a.perm) σ * g σ = 0 from by
      rw [P.lam_apply_of_not_mem hσ, zero_mul])

/-- Encoded arc arrows have the exact boundary support of matching foams. -/
theorem encode_supported {a b : Arc P k O} (f : a ⟶ b) :
    Supported (web a.perm) (web b.perm) (encode (k := k) P f.val) := by
  rw [encode_apply]
  apply supported_diagonal (W := web a.perm) (W' := web b.perm) rfl
  intro σ hσ
  have hinv : b.perm⁻¹ * a.perm ∈ colourStabilizer σ := by
    by_contra h
    exact hσ ((congrArg (P.theta σ * ·) (arc_hom_zero P f σ h)).trans (mul_zero _))
  refine ⟨adm _ _, adm _ _, funext fun c => ?_⟩
  simpa [web, bdIn, Perm.mul_apply] using (hinv (a.perm⁻¹ c)).symm

/-- Extracted functions from the actual generated homogeneous foam lattice. -/
def decodedFoamSub (a b : Arc P k O) (d : ℤ) : Submodule k (ColFun O R) :=
  (foamSub P k (web a.perm) (web b.perm) d).map (decode (k := k) P)

/-- Normalization of an actual homogeneous foam into its image lattice. -/
def foamDecode (a b : Arc P k O) (d : ℤ) :
    foamSub P k (web a.perm) (web b.perm) d →ₗ[k] decodedFoamSub P a b d :=
  LinearMap.codRestrict _ ((decode (k := k) P).comp
    (foamSub P k (web a.perm) (web b.perm) d).subtype)
    fun M => ⟨M.val, M.property, rfl⟩

/-- The normalization loses no information on a fixed homogeneous foam lattice. -/
theorem foamDecode_bijective (a b : Arc P k O) (d : ℤ) :
    Function.Bijective (foamDecode P a b d) := by
  constructor
  · intro M N h
    apply Subtype.ext
    exact (encode_decode P M.property.supported).symm.trans
      ((congrArg (encode (k := k) P)
        (congrArg (fun f : decodedFoamSub P a b d => f.val) h)).trans
        (encode_decode P N.property.supported))
  · intro f
    obtain ⟨M, hM, hMf⟩ := f.property
    exact ⟨⟨M, hM⟩, Subtype.ext hMf⟩

/-- An explicit linear equivalence from generated foams to their normalized image.
This is not the unproved identification of that image with the arc lattice. -/
def foamEquivDecoded (a b : Arc P k O) (d : ℤ) :
    foamSub P k (web a.perm) (web b.perm) d ≃ₗ[k] decodedFoamSub P a b d :=
  LinearEquiv.ofBijective (foamDecode P a b d) (foamDecode_bijective P a b d)

open Classical in
/-- The arc lattice in quantum degree d: q = |O| - c(b⁻¹a) + 2n
(F l.1206-1211). No equality with generated foams is built into this definition. -/
def arcDegree (a b : Arc P k O) (d : ℤ) : Submodule k (ColFun O R) :=
  ⨆ n : ℕ, if d = (Fintype.card O : ℤ) -
      Fintype.card (Quotient (Perm.SameCycle.setoid (b.perm⁻¹ * a.perm))) + 2 * n then
    P.gradedHom k (b.perm⁻¹ * a.perm) n else ⊥

/-- The lattice equality on a specified family of arc objects (F Lemma 2.2).
This proposition is not assumed by any construction in this module. -/
def NormalFormOn {I : Type} (A : I → Arc P k O) : Prop :=
  ∀ (a b : I) (d : ℤ), decodedFoamSub P (A a) (A b) d = arcDegree P (A a) (A b) d

/-- The stronger all-permutation form of the lattice equality. -/
def NormalForm : Prop := NormalFormOn P (fun a : Arc P k O => a)

/-- The requested normal-form equality on the actual noncrossing matching family.
The reference matching only chooses the permutation labels used by layer 1. -/
def MatchingNormalForm {m : ℕ} (r : Matching m) : Prop :=
  NormalFormOn P (fun a : Matching m => Matching.toArc P k r a)

omit [DecidableEq O] in
/-- The arc identity has the actual identity foam matrix after normalization. -/
theorem encode_identity (a : Perm O) :
    encode (k := k) P (P.lam (1 : Perm O)) = ((web a).proj : Matrix _ _ R) := by
  rw [encode_apply, mul_comm, P.lam_one_mul_theta]
  exact congrArg Matrix.diagonal (funext fun σ => (chi_pos (adm a σ)).symm)

omit [DecidableEq O] in
/-- The arc dot has exactly the dot-generator matrix on matching webs. -/
theorem encode_dot (a : Perm O) (p : O) :
    encode (k := k) P (P.lam (1 : Perm O) * P.dot p) = (web a).dotMat P p := by
  rw [encode_apply, ← mul_assoc, mul_comm P.theta (P.lam (1 : Perm O)),
    P.lam_one_mul_theta, one_mul]
  exact congrArg Matrix.diagonal (funext fun σ =>
    (show P.dot p σ = chi ((web a).Adm σ) * P.dot p σ from by
      rw [chi_pos (adm a σ), one_mul]))

omit [Invertible (2 : R)] in
/-- A transposition generator is exactly the saddle matrix, including its pigment
coefficient (F l.1213-1219). This does not prove the lattice normal form. -/
theorem encode_saddle (a : Perm O) {p q : O} (hpq : p ≠ q) :
    encode (k := k) P (P.lam (swap p q)) = (web a).saddleMat P p q := by
  rw [encode_apply]
  apply congrArg Matrix.diagonal
  funext σ
  change P.theta σ * P.lam (swap p q) σ =
    chi ((web a).Adm σ ∧ σ p = σ q) * (P.r (σ p) : R)
  rw [mul_comm, P.lam_swap_mul_theta_apply hpq σ]
  by_cases h : σ p = σ q
  · simp only [ite_eq_left h, chi_pos (p := (web a).Adm σ ∧ σ p = σ q) ⟨adm a σ, h⟩, one_mul]
  · simp only [ite_eq_right h, chi_neg (fun hx : (web a).Adm σ ∧ σ p = σ q => h hx.2), zero_mul]

omit [DecidableEq O] in
/-- Extracting a normalized diagonal commutes with the degree-four parameter. -/
theorem decode_tee (M : Matrix (O → Bool) (O → Bool) R) :
    decode (k := k) P (P.teeVal • M) = P.tee * decode (k := k) P M := by
  rw [decode_apply, decode_apply]
  funext σ
  change P.lam (1 : Perm O) σ * (P.teeVal * M σ σ) =
    P.teeVal * (P.lam (1 : Perm O) σ * M σ σ)
  ring

/-- The actual degree-aware T relation becomes multiplication by T on the
normalized degree-(d-4) image lattice. -/
theorem decoded_teeSub (a b : Arc P k O) (d : ℤ) :
    (teeFoamSub P k (web a.perm) (web b.perm) d).map (decode (k := k) P) =
      (decodedFoamSub P a b (d - 4)).map (LinearMap.mulLeft k P.tee) := by
  rw [teeFoamSub, decodedFoamSub, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext (decode_tee P)

end ExoticS4.Gl2.Tangle.MatchingModel
