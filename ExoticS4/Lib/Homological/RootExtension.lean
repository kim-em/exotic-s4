module

public import ExoticS4.Lib.Algebra.MultiSquareRootExtension
public import ExoticS4.Lib.Homological.GComplex

/-!
# Adjoining square roots to a bigraded complex

The rooted model of the vacuum sewing adjoins one square root per page cut and
per polygon, with one sign change for each root (X l.3052–3070; F l.3398–3416;
`blueprint/spikes/U09.md`). For a `MultiRootExt k S D` and a bigraded complex
`C` over `k` we put the differential, parity and bigrading of `C` on
`S ⊗[k] C`, coefficientwise in the basis of square-free monomials. Each sign
change is then a bigraded chain map, and `x ↦ 1 ⊗ x` is a bigraded chain map
from `C` whose image is fixed by every sign change.

The complex is the direct sum of one copy of `C` for each square-free monomial,
transported along the basis equivalence. A chain lies in bidegree `(h, q)`
exactly when all of its coefficients do (`mem_complex_deg`).
-/

@[expose] public section

noncomputable section

namespace ExoticS4

open TensorProduct DirectSum

namespace GComplex

variable {k : Type} [CommRing k] {ι : Type} [DecidableEq ι] (A : ι → GComplex k)

/-- A chain of a direct sum lies in bidegree `(h, q)` exactly when all of its
components do. -/
theorem mem_sumDeg_iff {h q : ℤ} (x : ⨁ i, (A i).V) :
    x ∈ sumDeg A h q ↔ ∀ i, x i ∈ (A i).deg h q := by
  constructor
  · intro hx
    let P : Submodule k (⨁ i, (A i).V) :=
      ⨅ i, ((A i).deg h q).comap (DirectSum.component k ι (fun i => (A i).V) i)
    have hle : sumDeg A h q ≤ P := sumDeg_le A fun i y hy => by
      refine (Submodule.mem_iInf _).mpr fun j => ?_
      rw [Submodule.mem_comap]
      rcases eq_or_ne i j with rfl | hij
      · rw [DirectSum.component.lof_self]
        exact hy
      · rw [DirectSum.component.of]
        simp only [hij, ↓reduceDIte, zero_mem]
    exact fun i => (Submodule.mem_iInf _).mp (hle hx) i
  · intro hx
    classical
    rw [← DirectSum.sum_support_of x]
    exact Submodule.sum_mem _ fun i _ => lof_mem_sumDeg A i (hx i)

end GComplex

namespace MultiRootExt

variable {k S : Type} [CommRing k] [CommRing S] [Algebra k S] {ι : Type} [DecidableEq ι]
  {D : ι → k} (R : MultiRootExt k S D) (C : GComplex k)

/-- The basis of square-free monomials identifies the direct sum of copies of `C`
with `S ⊗[k] C`. -/
def sumEquiv : (⨁ _ : Finset ι, C.V) ≃ₗ[k] S ⊗[k] C.V :=
  (finsuppLEquivDirectSum k C.V (Finset ι)).symm ≪≫ₗ
    (TensorProduct.equivFinsuppOfBasisLeft R.basis).symm

@[simp] theorem sumEquiv_symm_apply (z : S ⊗[k] C.V) (I : Finset ι) :
    (R.sumEquiv C).symm z I = R.coeff I z := by
  simp [sumEquiv, coeff, Finsupp.lapply_apply]

/-- The chains whose coefficients all lie in bidegree `(h, q)`. -/
def deg (h q : ℤ) : Submodule k (S ⊗[k] C.V) :=
  ⨅ I : Finset ι, (C.deg h q).comap (R.coeff I)

theorem mem_deg {h q : ℤ} (z : S ⊗[k] C.V) :
    z ∈ R.deg C h q ↔ ∀ I, R.coeff I z ∈ C.deg h q := by
  simp [deg, Submodule.mem_iInf]

theorem map_sumDeg (h q : ℤ) :
    (GComplex.sumDeg (fun _ : Finset ι => C) h q).map (R.sumEquiv C).toLinearMap =
      R.deg C h q := by
  ext z
  rw [Submodule.mem_map_equiv, GComplex.mem_sumDeg_iff, mem_deg]
  simp only [sumEquiv_symm_apply]

/-- A linear map of `C` acts on each coefficient of `S ⊗[k] C`. -/
@[simp] theorem coeff_lTensor (f : C.V →ₗ[k] C.V) (z : S ⊗[k] C.V) (I : Finset ι) :
    R.coeff I (LinearMap.lTensor S f z) = f (R.coeff I z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s x => rw [LinearMap.lTensor_tmul, coeff_tmul, coeff_tmul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The complex `S ⊗[k] C`, with differential `1 ⊗ d`, parity `1 ⊗ sgn`, and the
bigrading of `C` on each coefficient of a square-free monomial. -/
abbrev complex : GComplex k where
  V := S ⊗[k] C.V
  deg := R.deg C
  d := LinearMap.lTensor S C.d
  sgn := LinearMap.lTensor S C.sgn
  isInternal := by
    have hI := GComplex.sum_isInternal (fun _ : Finset ι => C)
    simp only [← R.map_sumDeg C]
    exact DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _ |>.2
      ⟨(R.sumEquiv C).toLinearMap.iSupIndep_map (R.sumEquiv C).injective
          hI.submodule_iSupIndep,
        by rw [← Submodule.map_iSup, hI.submodule_iSup_eq_top, Submodule.map_top,
          LinearMap.range_eq_top.2 (R.sumEquiv C).surjective]⟩
  d_sq := by
    rw [← LinearMap.lTensor_comp, C.d_sq, LinearMap.lTensor_zero]
  d_deg h q z hz := by
    rw [mem_deg] at hz ⊢
    intro I
    rw [coeff_lTensor]
    exact C.d_deg h q _ (hz I)
  sgn_deg h q z hz := R.ext_coeff fun I => by
    rw [mem_deg] at hz
    rw [coeff_lTensor, C.sgn_deg h q _ (hz I), map_zsmul]

@[simp] theorem complex_d_tmul (s : S) (x : C.V) :
    (R.complex C).d (s ⊗ₜ[k] x) = s ⊗ₜ[k] C.d x := rfl

@[simp] theorem complex_sgn_tmul (s : S) (x : C.V) :
    (R.complex C).sgn (s ⊗ₜ[k] x) = s ⊗ₜ[k] C.sgn x := rfl

/-- The chains of `S ⊗[k] C` in bidegree `(h, q)` are those whose coefficients
are in bidegree `(h, q)`. -/
theorem mem_complex_deg {h q : ℤ} (z : S ⊗[k] C.V) :
    z ∈ (R.complex C).deg h q ↔ ∀ I, R.coeff I z ∈ C.deg h q :=
  R.mem_deg C z

/-- The differential acts on each coefficient. -/
theorem coeff_d (z : S ⊗[k] C.V) (I : Finset ι) :
    R.coeff I ((R.complex C).d z) = C.d (R.coeff I z) :=
  R.coeff_lTensor C C.d z I

/-- The sign change `d_j ↦ -d_j` is a bigraded chain map of `S ⊗[k] C`. -/
def signHom (j : ι) : GComplex.Hom (R.complex C) (R.complex C) where
  f := R.sign j
  comm := LinearMap.ext fun z => R.ext_coeff fun I => by
    change R.coeff I (R.sign j ((R.complex C).d z)) =
      R.coeff I ((R.complex C).d (R.sign j z))
    by_cases hj : j ∈ I <;> simp [hj]
  deg_le h q z hz := by
    change R.sign j z ∈ (R.complex C).deg h q
    rw [mem_complex_deg] at hz ⊢
    intro I
    rw [coeff_sign]
    split_ifs
    · exact neg_mem (hz I)
    · exact hz I

@[simp] theorem signHom_apply (j : ι) (z : S ⊗[k] C.V) :
    (R.signHom C j).f z = R.sign j z := rfl

/-- The inclusion `x ↦ 1 ⊗ x` of `C` is a bigraded chain map. -/
def unitHom : GComplex.Hom C (R.complex C) where
  f := TensorProduct.mk k S C.V 1
  comm := LinearMap.ext fun x => rfl
  deg_le h q x hx := by
    change (1 : S) ⊗ₜ[k] x ∈ (R.complex C).deg h q
    rw [mem_complex_deg]
    intro I
    rw [coeff_one_tmul]
    split_ifs
    · exact hx
    · exact zero_mem _

@[simp] theorem unitHom_apply (x : C.V) : (R.unitHom C).f x = (1 : S) ⊗ₜ[k] x := rfl

theorem unitHom_injective : Function.Injective (R.unitHom C).f :=
  R.one_tmul_injective

/-- Every sign change fixes the original chains. -/
theorem sign_unitHom (j : ι) (x : C.V) :
    (R.signHom C j).f ((R.unitHom C).f x) = (R.unitHom C).f x :=
  R.sign_one_tmul j x

/-- With `2` a unit, the chains fixed by every sign change are exactly the
original chains (F l.3398–3416). -/
theorem forall_signHom_iff (h2 : IsUnit (2 : k)) (z : S ⊗[k] C.V) :
    (∀ j, (R.signHom C j).f z = z) ↔ ∃ x, (R.unitHom C).f x = z := by
  change (∀ j, R.sign j z = z) ↔ ∃ x, (1 : S) ⊗ₜ[k] x = z
  rw [R.forall_sign_eq_self_iff h2 z]
  exact exists_congr fun _ => eq_comm

end MultiRootExt

end ExoticS4
