/- Homotopy-invariant matrix coefficients (F l.1272–1283; ETW Section 4.3). -/
module

public import ExoticS4.Lib.Gl2.Tangle.Movie.Certificate
public import ExoticS4.Lib.Gl2.Tangle.Movie.Reidemeister


/-!
# Coefficient-one tests on actual foam matrices

ETW Section 4.3 tests the scalar on a nonzero simple-resolution component.
`movieCoefficient_compare_one` implements this step in the generic fibre: after a local
spanning theorem, a single homotopy-invariant coefficient fixes the scalar to +1. The
coefficient-ring embedding must be faithful and the displayed entry must kill homotopy
boundaries. Neither condition is inferred from an arbitrary matrix index.

The examples compute both pigment entries of the actual positive/negative R1 and
antiparallel R2 inverse cancellations. They are same-site cancellations, not MM7 or MM9.
These symbolic identities hold for all pigments and survive specialization; this file does
not compute the missing full Carter–Saito clips or assume their Hom spanning bounds.
-/

@[expose] public noncomputable section
namespace ExoticS4.Gl2.Tangle
open CategoryTheory
namespace Cx
variable {A : Type*} [Category A] [Preadditive A]

/-- A terminal source summand and an initial target summand detect homotopy classes.
Both differential conditions are essential; arbitrary matrix entries do not descend. -/
theorem homotopic_entry {K L : Cx A} {φ ψ : K ⟶ L} (h : Homotopic φ ψ)
    (i : K.X.ι) (j : L.X.ι) (hK : ∀ t, K.d i t = 0) (hL : ∀ t, L.d t j = 0) :
    φ.f i j = ψ.f i j := by
  simpa only [Mat_.add_apply, Mat_.comp_apply, hK, hL, Limits.zero_comp,
    Limits.comp_zero, Finset.sum_const_zero, zero_add] using
      congrFun (congrFun h.some.eq i) j
end Cx

variable {R : Type*} [CommRing R] {P : Pigments R} {k : Type*} [CommRing k]
  [Algebra k R] [Invertible (2 : R)] {C : Type}
namespace FoamCat

/-- Read a displayed generic-fibre coefficient of an actual foam chain map. -/
def movieCoefficient {K L : Cx (FoamCat P k C)} (i : K.X.ι) (j : L.X.ι)
    (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool) (φ : K ⟶ L) : R :=
  (φ.f i j).val σ τ

/-- Scalar multiplication is visible in the selected matrix entry. -/
theorem movieCoefficient_smul {K L : Cx (FoamCat P k C)} (i : K.X.ι) (j : L.X.ι)
    (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool) (c : k) (φ : K ⟶ L) :
    movieCoefficient i j σ τ (Cx.smulMap c φ) =
      algebraMap k R c * movieCoefficient i j σ τ φ := by
  simp only [movieCoefficient, Cx.smulMap, smul_val, Matrix.smul_apply, Algebra.smul_def]

/-- The displayed entry is unchanged by homotopy under the two differential conditions. -/
theorem movieCoefficient_homotopic {K L : Cx (FoamCat P k C)} {φ ψ : K ⟶ L}
    (h : Cx.Homotopic φ ψ) (i : K.X.ι) (j : L.X.ι)
    (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (hK : ∀ t, K.d i t = 0) (hL : ∀ t, L.d t j = 0) :
    movieCoefficient i j σ τ φ = movieCoefficient i j σ τ ψ :=
  congrArg (fun f : K.X.X i ⟶ L.X.X j => f.val σ τ) (Cx.homotopic_entry h i j hK hL)

/-- A coefficient-one check in a faithful generic fibre fixes the scalar to +1.
Faithfulness is needed: a noninjective coefficient-ring map cannot detect scalars. -/
theorem movieCoefficient_scalar_one [FaithfulSMul k R]
    {K L : Cx (FoamCat P k C)} {φ g : K ⟶ L} {c : k}
    (h : Cx.Homotopic φ (Cx.smulMap c g)) (i : K.X.ι) (j : L.X.ι)
    (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (hK : ∀ t, K.d i t = 0) (hL : ∀ t, L.d t j = 0)
    (hg : movieCoefficient i j σ τ g = 1) (hφ : movieCoefficient i j σ τ φ = 1) : c = 1 := by
  exact FaithfulSMul.algebraMap_injective k R (by
    simpa only [movieCoefficient_smul, hg, hφ, mul_one, map_one] using
      (movieCoefficient_homotopic h i j σ τ hK hL).symm)

/-- The scalar test closes a local spanning argument without a k-valued coefficient
extraction: the test is computed directly in the faithful generic fibre R. -/
theorem movieCoefficient_compare_one [FaithfulSMul k R]
    {K L : Cx (FoamCat P k C)} (g : K ⟶ L)
    (spans : ∀ χ : K ⟶ L, ∃ c : k, Cx.Homotopic χ (Cx.smulMap c g))
    (i : K.X.ι) (j : L.X.ι) (σ : (K.X.X i).E → Bool) (τ : (L.X.X j).E → Bool)
    (hK : ∀ t, K.d i t = 0) (hL : ∀ t, L.d t j = 0)
    (hg : movieCoefficient i j σ τ g = 1) {φ ψ : K ⟶ L}
    (hφ : movieCoefficient i j σ τ φ = 1) (hψ : movieCoefficient i j σ τ ψ = 1) :
    Cx.Homotopic φ ψ :=
  (spans φ).elim fun _ hc => (spans ψ).elim fun _ hd =>
    ((movieCoefficient_scalar_one hc i j σ τ hK hL hg hφ) ▸ hc).trans
      (((movieCoefficient_scalar_one hd i j σ τ hK hL hg hψ) ▸ hd).symm)

/-- Every admissible diagonal entry of the one-term identity is literally +1. -/
theorem movieCoefficient_identity (X : FoamCat P k C) (n : ℤ) (σ : X.E → Bool)
    (hσ : X.web.Adm σ) :
    movieCoefficient () () σ σ (𝟙 (Cx.single X n)) = 1 := by
  simpa only [movieCoefficient, Cx.id_f, Cx.single, Mat_.id_apply_self, id_val, Web.proj,
    Matrix.diagonal_apply_eq] using (Web.chi_pos hσ : (Web.chi (X.web.Adm σ) : R) = 1)

/-- Exact single-term cancellations have the same displayed coefficient as the identity. -/
theorem movieCoefficient_of_eq_identity (X : FoamCat P k C) (n : ℤ) (σ : X.E → Bool)
    (hσ : X.web.Adm σ) {φ : Cx.single X n ⟶ Cx.single X n} (h : φ = 𝟙 _) :
    movieCoefficient () () σ σ φ = 1 := h ▸ movieCoefficient_identity X n σ hσ

/-- Explicit R2 example: both pigments give coefficient +1 on the matching-side clip. -/
theorem antiparallelCancellation_coefficient (s : Bool) :
    movieCoefficient () () (fun _ => s) (fun _ => s)
      (RII.antiparallelInclusion (P := P) (k := k) ≫ RII.antiparallelProjection) = 1 :=
  movieCoefficient_of_eq_identity swapArcs 0 _ (fun _ _ => rfl)
    RII.antiparallelInclusion_projection

/-- Explicit R1 example: the positive strand-side clip has coefficient +1. -/
theorem positiveCancellation_coefficient (s : Bool) :
    movieCoefficient () () (fun _ => s) (fun _ => s)
      (positiveCurlInclusion (P := P) (k := k) ≫ positiveCurlProjection) = 1 :=
  movieCoefficient_of_eq_identity (curlStrand.shiftBy 1) 0 _ (fun _ _ => rfl)
    positiveCurlInclusion_projection

/-- The negative R1 clip has the same coefficient, with its actual quantum shift. -/
theorem negativeCancellation_coefficient (s : Bool) :
    movieCoefficient () () (fun _ => s) (fun _ => s)
      (negativeCurlInclusion (P := P) (k := k) ≫ negativeCurlProjection) = 1 :=
  movieCoefficient_of_eq_identity (curlStrand.shiftBy (-1)) 0 _ (fun _ _ => rfl)
    negativeCurlInclusion_projection

end FoamCat
end ExoticS4.Gl2.Tangle
