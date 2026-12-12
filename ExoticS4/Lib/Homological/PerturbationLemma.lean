/-
The Basic Homological Perturbation Lemma (Brown 1967, Crainic 2004) for bigraded complexes
over an arbitrary commutative ring `k` (Paper F §2.3 & §6.7).
-/
module

public import ExoticS4.Lib.Homological.DeformationRetract
public import ExoticS4.Lib.Homological.Acyclic

/-!
# Basic Homological Perturbation Lemma

Given a special deformation retract `(p, i, h)` from a bigraded complex `A` to `B`
(`p ∘ i = 1`, `d_A h + h d_A = 1 - i p`, and side conditions `h² = 0`, `h i = 0`, `p h = 0`)
and a small perturbation `δ` of `A.d` (meaning `(A.d + δ)² = 0` and `δ ∘ h` is pointwise
locally nilpotent), the perturbation Neumann series

  `S = (1 + δ h)⁻¹ δ = ∑_{n ≥ 0} (-1)^n (δ h)^n δ`

transfers the perturbation to `B` and deforms `(p, i, h)` into a special deformation retract
from `(A, d_A + δ)` to `(B, d_B + p S i)`:

* `d_B' = d_B + p S i`
* `i'   = i - h S i`
* `p'   = p - p S h`
* `h'   = h - h S h`.

## Main results

* `DeformationRetract.toSpecial`: Lambe–Stasheff / Crainic side-condition enforcement,
  upgrading any `DeformationRetract A B` to a `SpecialDeformationRetract A B`.
* `SpecialDeformationRetract.id`, `.comp`, `.qshift`, `.tensor`: closure under identity,
  composition, quantum shift, and graded tensor product.
* `perturbationSeries` and `perturbationSeries_d_comm`: the Neumann series `S` and Crainic's
  master identity `d S + S d = -S i p S`.
* `basicPerturbationLemma`: the perturbed `SpecialDeformationRetract`, together with
  `perturbedProject_quasiIso`, `perturbedIncl_quasiIso`, and `perturbedCohomologyEquiv`.
* `basicPerturbationLemmaOfFiltration`: automatic smallness from an exhaustive,
  bounded-below increasing filtration preserved by `h` and strictly lowered by `δ`.
* Zero-perturbation reduction, acyclic/contractible perturbation stability, and
  Bar-Natan–style Gaussian elimination (`gaussianElimination`) when `h ∘ δ ∘ h = 0`.
-/

@[expose] public noncomputable section

namespace ExoticS4.GComplex

open TensorProduct

variable {k : Type} [CommRing k]

/-- A perturbation of the differential of a bigraded complex `A`: a linear endomorphism `δ`
of bidegree `(1, 0)` such that `(A.d + δ)² = 0`. -/
structure Perturbation (A : GComplex k) where
  /-- The underlying linear endomorphism. -/
  toLinearMap : A.V →ₗ[k] A.V
  /-- Bidegree `(1, 0)`, matching `A.d`. -/
  deg : ∀ {h q : ℤ} {x : A.V}, x ∈ A.deg h q → toLinearMap x ∈ A.deg (h + 1) q
  /-- The perturbed differential squares to zero. -/
  d_add_sq : (A.d + toLinearMap) ∘ₗ (A.d + toLinearMap) = 0

namespace Perturbation

/-! ### Pointwise local nilpotence and Neumann series -/

section Neumann

variable {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

/-- A linear endomorphism is pointwise locally nilpotent if every vector is annihilated by
some finite iterate. -/
def IsLocallyNilpotent (f : M →ₗ[k] M) : Prop :=
  ∀ x : M, ∃ n : ℕ, (f ^ n) x = 0

theorem pow_apply_eq_zero_of_le {f : M →ₗ[k] M} {x : M} {m n : ℕ}
    (hm : (f ^ m) x = 0) (hmn : m ≤ n) : (f ^ n) x = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [add_comm, pow_add, mul_apply_eq_comp, hm, map_zero]

theorem IsLocallyNilpotent.zero : IsLocallyNilpotent (0 : M →ₗ[k] M) :=
  fun _ => ⟨1, by simp⟩

theorem IsLocallyNilpotent.of_pow_eq_zero {f : M →ₗ[k] M} {n : ℕ} (hn : f ^ n = 0) :
    IsLocallyNilpotent f :=
  fun x => ⟨n, by simp [hn]⟩

theorem IsLocallyNilpotent.neg {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f) :
    IsLocallyNilpotent (-f) := fun x => by
  obtain ⟨n, hn⟩ := hf x
  refine ⟨n, ?_⟩
  rw [neg_pow, mul_apply_eq_comp, hn, map_zero]

theorem comp_pow_comp (a : N →ₗ[k] M) (b : M →ₗ[k] N) (n : ℕ) :
    (b ∘ₗ a) ^ (n + 1) = b ∘ₗ ((a ∘ₗ b) ^ n) ∘ₗ a := by
  induction n with
  | zero =>
    rw [pow_one, pow_zero]
    change b ∘ₗ a = b ∘ₗ LinearMap.id ∘ₗ a
    rw [LinearMap.id_comp]
  | succ n ih =>
    calc (b ∘ₗ a) ^ (n + 2)
        = (b ∘ₗ a) ^ (n + 1) * (b ∘ₗ a) := by rw [pow_succ]
      _ = (b ∘ₗ ((a ∘ₗ b) ^ n) ∘ₗ a) ∘ₗ (b ∘ₗ a) := by rw [ih]; rfl
      _ = b ∘ₗ (((a ∘ₗ b) ^ n) ∘ₗ (a ∘ₗ b)) ∘ₗ a := by simp only [LinearMap.comp_assoc]
      _ = b ∘ₗ ((a ∘ₗ b) ^ (n + 1)) ∘ₗ a := by rw [pow_succ]; rfl

theorem IsLocallyNilpotent.comp_comm {a : N →ₗ[k] M} {b : M →ₗ[k] N}
    (h : IsLocallyNilpotent (a ∘ₗ b)) : IsLocallyNilpotent (b ∘ₗ a) := fun y => by
  obtain ⟨n, hn⟩ := h (a y)
  refine ⟨n + 1, ?_⟩
  rw [comp_pow_comp, LinearMap.comp_apply, LinearMap.comp_apply, hn, map_zero]

theorem IsLocallyNilpotent.comp_comm_iff (a : N →ₗ[k] M) (b : M →ₗ[k] N) :
    IsLocallyNilpotent (a ∘ₗ b) ↔ IsLocallyNilpotent (b ∘ₗ a) :=
  ⟨IsLocallyNilpotent.comp_comm, IsLocallyNilpotent.comp_comm⟩

private theorem sum_pow_eq_of_pow_eq_zero {f : M →ₗ[k] M} {x : M} {m n : ℕ}
    (hm : (f ^ m) x = 0) (hmn : m ≤ n) :
    ∑ i ∈ Finset.range n, (f ^ i) x = ∑ i ∈ Finset.range m, (f ^ i) x := by
  symm
  refine Finset.sum_subset (Finset.range_mono hmn) fun i _ hi => ?_
  have hmi : m ≤ i := by simpa [Finset.mem_range] using hi
  exact pow_apply_eq_zero_of_le hm hmi

private theorem sum_pow_eq_of_both_zero {f : M →ₗ[k] M} {x : M} {m n : ℕ}
    (hm : (f ^ m) x = 0) (hn : (f ^ n) x = 0) :
    ∑ i ∈ Finset.range m, (f ^ i) x = ∑ i ∈ Finset.range n, (f ^ i) x := by
  rcases le_total m n with h | h
  · exact (sum_pow_eq_of_pow_eq_zero hm h).symm
  · exact sum_pow_eq_of_pow_eq_zero hn h

/-- The Neumann inverse `(1 - f)⁻¹ = ∑_{n ≥ 0} f^n` of a pointwise locally nilpotent
endomorphism `f`. -/
def neumannInv (f : M →ₗ[k] M) (hf : IsLocallyNilpotent f) : M →ₗ[k] M where
  toFun x := ∑ i ∈ Finset.range (Classical.choose (hf x)), (f ^ i) x
  map_add' x y := by
    set mx := Classical.choose (hf x)
    set my := Classical.choose (hf y)
    set mxy := Classical.choose (hf (x + y))
    have hx : (f ^ mx) x = 0 := Classical.choose_spec (hf x)
    have hy : (f ^ my) y = 0 := Classical.choose_spec (hf y)
    have hxy : (f ^ mxy) (x + y) = 0 := Classical.choose_spec (hf (x + y))
    set N := max mx my
    have hxN : (f ^ N) x = 0 := pow_apply_eq_zero_of_le hx (le_max_left _ _)
    have hyN : (f ^ N) y = 0 := pow_apply_eq_zero_of_le hy (le_max_right _ _)
    have hxyN : (f ^ N) (x + y) = 0 := by rw [map_add, hxN, hyN, add_zero]
    rw [sum_pow_eq_of_both_zero hxy hxyN, sum_pow_eq_of_both_zero hx hxN,
      sum_pow_eq_of_both_zero hy hyN, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => map_add (f ^ i) x y
  map_smul' c x := by
    set mx := Classical.choose (hf x)
    set mcx := Classical.choose (hf (c • x))
    have hx : (f ^ mx) x = 0 := Classical.choose_spec (hf x)
    have hcx : (f ^ mcx) (c • x) = 0 := Classical.choose_spec (hf (c • x))
    have hcx' : (f ^ mx) (c • x) = 0 := by rw [map_smul, hx, smul_zero]
    simp only [RingHom.id_apply]
    rw [sum_pow_eq_of_both_zero hcx hcx', Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (f ^ i) c x

theorem neumannInv_apply_eq_sum {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f)
    {x : M} {n : ℕ} (hn : (f ^ n) x = 0) :
    neumannInv f hf x = ∑ i ∈ Finset.range n, (f ^ i) x :=
  sum_pow_eq_of_both_zero (Classical.choose_spec (hf x)) hn

theorem one_sub_comp_neumannInv {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f) :
    (LinearMap.id - f) ∘ₗ neumannInv f hf = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨n, hn⟩ := hf x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    neumannInv_apply_eq_sum hf hn, map_sum]
  have hterm : ∀ i, (f ^ i) x - f ((f ^ i) x) = (f ^ i) x - (f ^ (i + 1)) x := fun i => by
    rw [pow_succ', mul_apply_eq_comp]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun i => (f ^ i) x) n, pow_zero, one_apply_eq_self, hn, sub_zero]

theorem neumannInv_comp_one_sub {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f) :
    neumannInv f hf ∘ₗ (LinearMap.id - f) = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨n, hn⟩ := hf x
  have hfx : (f ^ n) (f x) = 0 := by
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ', mul_apply_eq_comp, hn, map_zero]
  have hsub : (f ^ n) (x - f x) = 0 := by rw [map_sub, hn, hfx, sub_zero]
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    neumannInv_apply_eq_sum hf hsub]
  have hterm : ∀ i, (f ^ i) (x - f x) = (f ^ i) x - (f ^ (i + 1)) x := fun i => by
    rw [map_sub, ← mul_apply_eq_comp, ← pow_succ]
  simp_rw [hterm]
  rw [Finset.sum_range_sub' (fun i => (f ^ i) x) n, pow_zero, one_apply_eq_self, hn, sub_zero]

theorem neumannInv_eq_id_add_comp {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f) :
    neumannInv f hf = LinearMap.id + f ∘ₗ neumannInv f hf := by
  have h := one_sub_comp_neumannInv hf
  rw [LinearMap.sub_comp, LinearMap.id_comp] at h
  exact eq_add_of_sub_eq h

theorem neumannInv_eq_id_add_comp_right {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f) :
    neumannInv f hf = LinearMap.id + neumannInv f hf ∘ₗ f := by
  have h := neumannInv_comp_one_sub hf
  rw [LinearMap.comp_sub, LinearMap.comp_id] at h
  exact eq_add_of_sub_eq h

theorem neumannInv_mem_of_map_mem {f : M →ₗ[k] M} (hf : IsLocallyNilpotent f)
    {S : Submodule k M} (hS : ∀ x ∈ S, f x ∈ S) {x : M} (hx : x ∈ S) :
    neumannInv f hf x ∈ S := by
  have hpow : ∀ i : ℕ, (f ^ i) x ∈ S := by
    intro i
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hS _ ih
  obtain ⟨n, hn⟩ := hf x
  rw [neumannInv_apply_eq_sum hf hn]
  exact Submodule.sum_mem S fun i _ => hpow i

theorem neumannInv_zero : neumannInv (0 : M →ₗ[k] M) IsLocallyNilpotent.zero = LinearMap.id := by
  have h := one_sub_comp_neumannInv (f := (0 : M →ₗ[k] M)) IsLocallyNilpotent.zero
  simpa using h

theorem comp_neumannInv_eq {f₁ : M →ₗ[k] M} (hf₁ : IsLocallyNilpotent f₁)
    {f₂ : N →ₗ[k] N} (hf₂ : IsLocallyNilpotent f₂) (g : M →ₗ[k] N)
    (hcomm : g ∘ₗ f₁ = f₂ ∘ₗ g) :
    g ∘ₗ neumannInv f₁ hf₁ = neumannInv f₂ hf₂ ∘ₗ g := by
  have h1 : (LinearMap.id - f₂) ∘ₗ g = g ∘ₗ (LinearMap.id - f₁) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp, LinearMap.comp_id, hcomm]
  calc g ∘ₗ neumannInv f₁ hf₁
      = (neumannInv f₂ hf₂ ∘ₗ (LinearMap.id - f₂)) ∘ₗ (g ∘ₗ neumannInv f₁ hf₁) := by
        rw [neumannInv_comp_one_sub, LinearMap.id_comp]
    _ = neumannInv f₂ hf₂ ∘ₗ (((LinearMap.id - f₂) ∘ₗ g) ∘ₗ neumannInv f₁ hf₁) := by
        simp only [LinearMap.comp_assoc]
    _ = neumannInv f₂ hf₂ ∘ₗ (g ∘ₗ ((LinearMap.id - f₁) ∘ₗ neumannInv f₁ hf₁)) := by
        rw [h1]; simp only [LinearMap.comp_assoc]
    _ = neumannInv f₂ hf₂ ∘ₗ g := by
        rw [one_sub_comp_neumannInv, LinearMap.comp_id]

end Neumann

/-! ### Special deformation retracts and side-condition enforcement -/

section SpecialRetract

variable {A B C A₁ B₁ A₂ B₂ : GComplex k}

/-- A special (strong) deformation retract: a `DeformationRetract` satisfying the three
side conditions `h ∘ h = 0`, `h ∘ i = 0`, and `p ∘ h = 0`. -/
structure SpecialDeformationRetract (A B : GComplex k) extends DeformationRetract A B where
  /-- The contracting homotopy squares to zero. -/
  side_hh : ∀ x, homotopy (homotopy x) = 0
  /-- The homotopy annihilates the image of the inclusion. -/
  side_hi : ∀ x, homotopy (embed.f x) = 0
  /-- The projection annihilates the image of the homotopy. -/
  side_ph : ∀ x, project.f (homotopy x) = 0

namespace SpecialDeformationRetract

variable (sdr : SpecialDeformationRetract A B)

theorem homotopy_comp_homotopy : sdr.homotopy ∘ₗ sdr.homotopy = 0 :=
  LinearMap.ext sdr.side_hh

theorem homotopy_comp_embed : sdr.homotopy ∘ₗ sdr.embed.f = 0 :=
  LinearMap.ext sdr.side_hi

theorem project_comp_homotopy : sdr.project.f ∘ₗ sdr.homotopy = 0 :=
  LinearMap.ext sdr.side_ph

theorem project_comp_embed : sdr.project.f ∘ₗ sdr.embed.f = LinearMap.id :=
  LinearMap.ext sdr.project_include

theorem contract_comp :
    A.d ∘ₗ sdr.homotopy + sdr.homotopy ∘ₗ A.d =
      LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f :=
  LinearMap.ext sdr.contract

/-- The homotopy of bidegree `(-1, 0)` anticommutes with the parity operator. -/
theorem homotopy_sgn : A.sgn ∘ₗ sdr.homotopy = -(sdr.homotopy ∘ₗ A.sgn) := by
  refine A.hom_ext fun h q x hx => ?_
  simp only [LinearMap.comp_apply, LinearMap.neg_apply]
  rw [A.sgn_deg _ _ _ (sdr.homotopy_deg hx), A.sgn_deg _ _ _ hx, map_zsmul,
    negOnePow_pred_val, neg_smul]

/-- The inclusion of a special deformation retract is a quasi-isomorphism. -/
theorem embed_quasiIso : sdr.embed.QuasiIso := by
  have hpi : ∀ ξ : B.H, sdr.project.mapH (sdr.embed.mapH ξ) = ξ := fun ξ => by
    rw [← Hom.mapH_comp]
    exact (Hom.mapH_congr (ψ := Hom.id B) sdr.project_include ξ).trans (Hom.mapH_id B ξ)
  have hip : ∀ ξ : A.H, sdr.embed.mapH (sdr.project.mapH ξ) = ξ := fun ξ => by
    obtain ⟨x, hx, rfl⟩ := A.exists_cls ξ
    rw [sdr.project.mapH_cls, sdr.embed.mapH_cls]
    symm
    refine A.cls_eq_of_sub_eq_d hx _ (sdr.homotopy x) ?_
    simpa only [hx, map_zero, add_zero] using sdr.contract x
  exact ⟨Function.LeftInverse.injective hpi, Function.RightInverse.surjective hip⟩

/-- The canonical cohomology isomorphism induced by a special deformation retract. -/
def cohomologyEquiv : A.H ≃ₗ[k] B.H :=
  LinearEquiv.ofBijective sdr.project.mapH sdr.toDeformationRetract.project_quasiIso

/-- Identity special deformation retract. -/
def id (A : GComplex k) : SpecialDeformationRetract A A where
  project := Hom.id A
  embed := Hom.id A
  homotopy := 0
  homotopy_deg _ := zero_mem _
  project_include _ := rfl
  contract x := by simp [Hom.id]
  side_hh _ := rfl
  side_hi _ := rfl
  side_ph _ := rfl

/-- Composition of special deformation retracts. -/
def comp (r₁ : SpecialDeformationRetract A B) (r₂ : SpecialDeformationRetract B C) :
    SpecialDeformationRetract A C where
  project := r₂.project.comp r₁.project
  embed := r₁.embed.comp r₂.embed
  homotopy := r₁.homotopy + r₁.embed.f ∘ₗ r₂.homotopy ∘ₗ r₁.project.f
  homotopy_deg hx := add_mem (r₁.homotopy_deg hx)
    (r₁.embed.map_mem_deg (r₂.homotopy_deg (r₁.project.map_mem_deg hx)))
  project_include x := by
    change r₂.project.f (r₁.project.f (r₁.embed.f (r₂.embed.f x))) = x
    rw [r₁.project_include, r₂.project_include]
  contract x := by
    change A.d (r₁.homotopy x + r₁.embed.f (r₂.homotopy (r₁.project.f x))) +
        (r₁.homotopy (A.d x) + r₁.embed.f (r₂.homotopy (r₁.project.f (A.d x)))) =
      x - r₁.embed.f (r₂.embed.f (r₂.project.f (r₁.project.f x)))
    rw [map_add, ← r₁.embed.comm_apply, r₁.project.comm_apply]
    have h1 := r₁.contract x
    have h2 := congrArg r₁.embed.f (r₂.contract (r₁.project.f x))
    rw [map_add, map_sub] at h2
    calc
      A.d (r₁.homotopy x) + r₁.embed.f (B.d (r₂.homotopy (r₁.project.f x))) +
          (r₁.homotopy (A.d x) + r₁.embed.f (r₂.homotopy (B.d (r₁.project.f x))))
        = (A.d (r₁.homotopy x) + r₁.homotopy (A.d x)) +
          (r₁.embed.f (B.d (r₂.homotopy (r₁.project.f x))) +
            r₁.embed.f (r₂.homotopy (B.d (r₁.project.f x)))) := by abel
      _ = (x - r₁.embed.f (r₁.project.f x)) +
          (r₁.embed.f (r₁.project.f x) -
            r₁.embed.f (r₂.embed.f (r₂.project.f (r₁.project.f x)))) := by
          rw [h1, h2]
      _ = x - r₁.embed.f (r₂.embed.f (r₂.project.f (r₁.project.f x))) := by abel
  side_hh x := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add,
      r₁.side_hh, r₁.side_hi, r₁.side_ph, r₁.project_include, r₂.side_hh, map_zero, add_zero]
  side_hi x := by
    change r₁.homotopy (r₁.embed.f (r₂.embed.f x)) +
      r₁.embed.f (r₂.homotopy (r₁.project.f (r₁.embed.f (r₂.embed.f x)))) = 0
    rw [r₁.side_hi, r₁.project_include, r₂.side_hi, map_zero, add_zero]
  side_ph x := by
    change r₂.project.f (r₁.project.f
      (r₁.homotopy x + r₁.embed.f (r₂.homotopy (r₁.project.f x)))) = 0
    rw [map_add, r₁.side_ph, r₁.project_include, zero_add, r₂.side_ph]

/-- Quantum shifts preserve special deformation retracts. -/
def qshift (j : ℤ) : SpecialDeformationRetract (A.qshift j) (B.qshift j) where
  toDeformationRetract := sdr.toDeformationRetract.qshift j
  side_hh := sdr.side_hh
  side_hi := sdr.side_hi
  side_ph := sdr.side_ph

/-- Tensor product of two chain maps of bigraded complexes. -/
def tensorHom (f : Hom A₁ B₁) (g : Hom A₂ B₂) : Hom (A₁.tensor A₂) (B₁.tensor B₂) where
  f := TensorProduct.map f.f g.f
  comm := by
    refine TensorProduct.ext' fun x y => ?_
    change TensorProduct.map f.f g.f (A₁.d x ⊗ₜ[k] y + A₁.sgn x ⊗ₜ[k] A₂.d y) =
      B₁.d (f.f x) ⊗ₜ[k] g.f y + B₁.sgn (f.f x) ⊗ₜ[k] B₂.d (g.f y)
    rw [map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
      f.comm_apply, g.comm_apply, f.sgn_apply]
  deg_le h q := by
    refine tensorDeg_le A₁ A₂ fun a b x y hx hy => ?_
    change f.f x ⊗ₜ[k] g.f y ∈ (B₁.tensor B₂).deg h q
    exact tmul_mem_tensorDeg B₁ B₂ (f.deg_le a b hx) (g.deg_le (h - a) (q - b) hy)
      (by ring) (by ring)

set_option backward.isDefEq.respectTransparency false in
/-- Tensor product of two special deformation retracts over any commutative ring `k`. -/
def tensor (r₁ : SpecialDeformationRetract A₁ B₁) (r₂ : SpecialDeformationRetract A₂ B₂) :
    SpecialDeformationRetract (A₁.tensor A₂) (B₁.tensor B₂) where
  project := tensorHom r₁.project r₂.project
  embed := tensorHom r₁.embed r₂.embed
  homotopy := TensorProduct.map r₁.homotopy LinearMap.id +
    TensorProduct.map (A₁.sgn ∘ₗ r₁.embed.f ∘ₗ r₁.project.f) r₂.homotopy
  homotopy_deg {h q z} hz := by
    refine (tensorDeg_le A₁ A₂
      (S := ((A₁.tensor A₂).deg (h - 1) q).comap
        (TensorProduct.map r₁.homotopy LinearMap.id +
          TensorProduct.map (A₁.sgn ∘ₗ r₁.embed.f ∘ₗ r₁.project.f) r₂.homotopy)) ?_) hz
    intro a b x y hx hy
    change r₁.homotopy x ⊗ₜ[k] y +
        A₁.sgn (r₁.embed.f (r₁.project.f x)) ⊗ₜ[k] r₂.homotopy y ∈
      (A₁.tensor A₂).deg (h - 1) q
    exact add_mem
      (tmul_mem_tensorDeg A₁ A₂ (r₁.homotopy_deg hx) hy (by ring) (by ring))
      (tmul_mem_tensorDeg A₁ A₂
        (A₁.sgn_mem (r₁.embed.map_mem_deg (r₁.project.map_mem_deg hx)))
        (r₂.homotopy_deg hy) (by ring) (by ring))
  project_include z := by
    suffices h : (tensorHom r₁.project r₂.project).f ∘ₗ
        (tensorHom r₁.embed r₂.embed).f = LinearMap.id from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    change r₁.project.f (r₁.embed.f x) ⊗ₜ[k] r₂.project.f (r₂.embed.f y) = x ⊗ₜ[k] y
    rw [r₁.project_include, r₂.project_include]
  contract z := by
    set H : (A₁.tensor A₂).V →ₗ[k] (A₁.tensor A₂).V :=
      TensorProduct.map r₁.homotopy LinearMap.id +
        TensorProduct.map (A₁.sgn ∘ₗ r₁.embed.f ∘ₗ r₁.project.f) r₂.homotopy
    suffices h : (A₁.tensor A₂).d ∘ₗ H + H ∘ₗ (A₁.tensor A₂).d =
        LinearMap.id - (tensorHom r₁.embed r₂.embed).f ∘ₗ
          (tensorHom r₁.project r₂.project).f from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    have hsgn_h : A₁.sgn (r₁.homotopy x) = -r₁.homotopy (A₁.sgn x) :=
      LinearMap.congr_fun r₁.homotopy_sgn x
    have hcomm_ip : A₁.d (r₁.embed.f (r₁.project.f x)) =
        r₁.embed.f (r₁.project.f (A₁.d x)) := by
      rw [← r₁.embed.comm_apply, r₁.project.comm_apply]
    have hsgn_ip : A₁.sgn (r₁.embed.f (r₁.project.f x)) =
        r₁.embed.f (r₁.project.f (A₁.sgn x)) := by
      rw [← r₁.embed.sgn_apply, ← r₁.project.sgn_apply]
    have h1 := r₁.contract x
    have h2 := r₂.contract y
    change (A₁.tensor A₂).d (r₁.homotopy x ⊗ₜ[k] y +
        A₁.sgn (r₁.embed.f (r₁.project.f x)) ⊗ₜ[k] r₂.homotopy y) +
      H (A₁.d x ⊗ₜ[k] y + A₁.sgn x ⊗ₜ[k] A₂.d y) =
      x ⊗ₜ[k] y - r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.embed.f (r₂.project.f y)
    rw [map_add, map_add, tensor_d_tmul, tensor_d_tmul]
    change (A₁.d (r₁.homotopy x) ⊗ₜ[k] y + A₁.sgn (r₁.homotopy x) ⊗ₜ[k] A₂.d y) +
      (A₁.d (A₁.sgn (r₁.embed.f (r₁.project.f x))) ⊗ₜ[k] r₂.homotopy y +
        A₁.sgn (A₁.sgn (r₁.embed.f (r₁.project.f x))) ⊗ₜ[k] A₂.d (r₂.homotopy y)) +
      ((r₁.homotopy (A₁.d x) ⊗ₜ[k] y +
          A₁.sgn (r₁.embed.f (r₁.project.f (A₁.d x))) ⊗ₜ[k] r₂.homotopy y) +
        (r₁.homotopy (A₁.sgn x) ⊗ₜ[k] A₂.d y +
          A₁.sgn (r₁.embed.f (r₁.project.f (A₁.sgn x))) ⊗ₜ[k] r₂.homotopy (A₂.d y))) =
      x ⊗ₜ[k] y - r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.embed.f (r₂.project.f y)
    rw [hsgn_h, A₁.d_sgn, hcomm_ip, A₁.sgn_sgn, ← hsgn_ip, A₁.sgn_sgn,
      TensorProduct.neg_tmul, TensorProduct.neg_tmul]
    have hsum1 : A₁.d (r₁.homotopy x) ⊗ₜ[k] y + r₁.homotopy (A₁.d x) ⊗ₜ[k] y =
        x ⊗ₜ[k] y - r₁.embed.f (r₁.project.f x) ⊗ₜ[k] y := by
      rw [← TensorProduct.add_tmul, h1, TensorProduct.sub_tmul]
    have hsum2 : r₁.embed.f (r₁.project.f x) ⊗ₜ[k] A₂.d (r₂.homotopy y) +
        r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.homotopy (A₂.d y) =
        r₁.embed.f (r₁.project.f x) ⊗ₜ[k] y -
          r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.embed.f (r₂.project.f y) := by
      rw [← TensorProduct.tmul_add, h2, TensorProduct.tmul_sub]
    calc
      (A₁.d (r₁.homotopy x) ⊗ₜ[k] y + -(r₁.homotopy (A₁.sgn x) ⊗ₜ[k] A₂.d y)) +
          (-(A₁.sgn (r₁.embed.f (r₁.project.f (A₁.d x))) ⊗ₜ[k] r₂.homotopy y) +
            r₁.embed.f (r₁.project.f x) ⊗ₜ[k] A₂.d (r₂.homotopy y)) +
          ((r₁.homotopy (A₁.d x) ⊗ₜ[k] y +
              A₁.sgn (r₁.embed.f (r₁.project.f (A₁.d x))) ⊗ₜ[k] r₂.homotopy y) +
            (r₁.homotopy (A₁.sgn x) ⊗ₜ[k] A₂.d y +
              r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.homotopy (A₂.d y)))
        = (A₁.d (r₁.homotopy x) ⊗ₜ[k] y + r₁.homotopy (A₁.d x) ⊗ₜ[k] y) +
          (r₁.embed.f (r₁.project.f x) ⊗ₜ[k] A₂.d (r₂.homotopy y) +
            r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.homotopy (A₂.d y)) := by abel
      _ = (x ⊗ₜ[k] y - r₁.embed.f (r₁.project.f x) ⊗ₜ[k] y) +
          (r₁.embed.f (r₁.project.f x) ⊗ₜ[k] y -
            r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.embed.f (r₂.project.f y)) := by
          rw [hsum1, hsum2]
      _ = x ⊗ₜ[k] y -
          r₁.embed.f (r₁.project.f x) ⊗ₜ[k] r₂.embed.f (r₂.project.f y) := by abel
  side_hh z := by
    set H : (A₁.tensor A₂).V →ₗ[k] (A₁.tensor A₂).V :=
      TensorProduct.map r₁.homotopy LinearMap.id +
        TensorProduct.map (A₁.sgn ∘ₗ r₁.embed.f ∘ₗ r₁.project.f) r₂.homotopy
    suffices h : H ∘ₗ H = 0 from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    have hsgn_hi : r₁.homotopy (A₁.sgn (r₁.embed.f (r₁.project.f x))) = 0 := by
      rw [← r₁.embed.sgn_apply, r₁.side_hi]
    change H (r₁.homotopy x ⊗ₜ[k] y +
      A₁.sgn (r₁.embed.f (r₁.project.f x)) ⊗ₜ[k] r₂.homotopy y) = 0
    rw [map_add]
    change (r₁.homotopy (r₁.homotopy x) ⊗ₜ[k] y +
        A₁.sgn (r₁.embed.f (r₁.project.f (r₁.homotopy x))) ⊗ₜ[k] r₂.homotopy y) +
      (r₁.homotopy (A₁.sgn (r₁.embed.f (r₁.project.f x))) ⊗ₜ[k] r₂.homotopy y +
        A₁.sgn (r₁.embed.f (r₁.project.f (A₁.sgn (r₁.embed.f (r₁.project.f x))))) ⊗ₜ[k]
          r₂.homotopy (r₂.homotopy y)) = 0
    rw [r₁.side_hh, r₁.side_ph, hsgn_hi, r₂.side_hh]
    simp
  side_hi z := by
    set H : (A₁.tensor A₂).V →ₗ[k] (A₁.tensor A₂).V :=
      TensorProduct.map r₁.homotopy LinearMap.id +
        TensorProduct.map (A₁.sgn ∘ₗ r₁.embed.f ∘ₗ r₁.project.f) r₂.homotopy
    suffices h : H ∘ₗ (tensorHom r₁.embed r₂.embed).f = 0 from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    change r₁.homotopy (r₁.embed.f x) ⊗ₜ[k] r₂.embed.f y +
      A₁.sgn (r₁.embed.f (r₁.project.f (r₁.embed.f x))) ⊗ₜ[k]
        r₂.homotopy (r₂.embed.f y) = 0
    rw [r₁.side_hi, r₂.side_hi]
    simp
  side_ph z := by
    set H : (A₁.tensor A₂).V →ₗ[k] (A₁.tensor A₂).V :=
      TensorProduct.map r₁.homotopy LinearMap.id +
        TensorProduct.map (A₁.sgn ∘ₗ r₁.embed.f ∘ₗ r₁.project.f) r₂.homotopy
    suffices h : (tensorHom r₁.project r₂.project).f ∘ₗ H = 0 from LinearMap.congr_fun h z
    refine TensorProduct.ext' fun x y => ?_
    change r₁.project.f (r₁.homotopy x) ⊗ₜ[k] r₂.project.f y +
      r₁.project.f (A₁.sgn (r₁.embed.f (r₁.project.f x))) ⊗ₜ[k]
        r₂.project.f (r₂.homotopy y) = 0
    rw [r₁.side_ph, r₂.side_ph]
    simp

end SpecialDeformationRetract

/-- **Lambe–Stasheff / Crainic side-condition enforcement**: any `DeformationRetract A B`
can be upgraded to a `SpecialDeformationRetract A B` keeping `project` and `embed` unchanged
by setting `h₁ := (1 - i ∘ p) ∘ h ∘ (1 - i ∘ p)` and `h₂ := h₁ ∘ d_A ∘ h₁`. -/
def _root_.ExoticS4.GComplex.DeformationRetract.toSpecial (r : DeformationRetract A B) :
    SpecialDeformationRetract A B :=
  let q : A.V →ₗ[k] A.V := LinearMap.id - r.embed.f ∘ₗ r.project.f
  let h₁ : A.V →ₗ[k] A.V := q ∘ₗ r.homotopy ∘ₗ q
  let h₂ : A.V →ₗ[k] A.V := h₁ ∘ₗ A.d ∘ₗ h₁
  have hpi : r.project.f ∘ₗ r.embed.f = LinearMap.id := LinearMap.ext r.project_include
  have hq_sq : q ∘ₗ q = q := by
    change (LinearMap.id - r.embed.f ∘ₗ r.project.f) ∘ₗ
      (LinearMap.id - r.embed.f ∘ₗ r.project.f) = LinearMap.id - r.embed.f ∘ₗ r.project.f
    calc (LinearMap.id - r.embed.f ∘ₗ r.project.f) ∘ₗ
          (LinearMap.id - r.embed.f ∘ₗ r.project.f)
        = LinearMap.id - r.embed.f ∘ₗ r.project.f - r.embed.f ∘ₗ r.project.f +
            r.embed.f ∘ₗ (r.project.f ∘ₗ r.embed.f) ∘ₗ r.project.f := by
          simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp,
            LinearMap.comp_id, LinearMap.comp_assoc]
          abel
      _ = LinearMap.id - r.embed.f ∘ₗ r.project.f := by
          rw [hpi, LinearMap.id_comp]; abel
  have hpq : r.project.f ∘ₗ q = 0 := by
    change r.project.f ∘ₗ (LinearMap.id - r.embed.f ∘ₗ r.project.f) = 0
    rw [LinearMap.comp_sub, LinearMap.comp_id, ← LinearMap.comp_assoc, hpi, LinearMap.id_comp,
      sub_self]
  have hqi : q ∘ₗ r.embed.f = 0 := by
    change (LinearMap.id - r.embed.f ∘ₗ r.project.f) ∘ₗ r.embed.f = 0
    rw [LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc, hpi, LinearMap.comp_id,
      sub_self]
  have hdq : A.d ∘ₗ q = q ∘ₗ A.d := by
    change A.d ∘ₗ (LinearMap.id - r.embed.f ∘ₗ r.project.f) =
      (LinearMap.id - r.embed.f ∘ₗ r.project.f) ∘ₗ A.d
    rw [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_id, LinearMap.id_comp,
      ← LinearMap.comp_assoc, ← r.embed.comm, LinearMap.comp_assoc,
      LinearMap.comp_assoc, r.project.comm]
  have hq_deg : ∀ {h q' : ℤ} {x : A.V}, x ∈ A.deg h q' → q x ∈ A.deg h q' := fun hx =>
    sub_mem hx (r.embed.map_mem_deg (r.project.map_mem_deg hx))
  have hh₁_deg : ∀ {h q' : ℤ} {x : A.V}, x ∈ A.deg h q' → h₁ x ∈ A.deg (h - 1) q' := fun hx =>
    hq_deg (r.homotopy_deg (hq_deg hx))
  have hqh₁ : q ∘ₗ h₁ = h₁ := by
    change q ∘ₗ (q ∘ₗ r.homotopy ∘ₗ q) = q ∘ₗ r.homotopy ∘ₗ q
    rw [← LinearMap.comp_assoc, hq_sq]
  have hh₁q : h₁ ∘ₗ q = h₁ := by
    change (q ∘ₗ r.homotopy ∘ₗ q) ∘ₗ q = q ∘ₗ r.homotopy ∘ₗ q
    simp only [LinearMap.comp_assoc, hq_sq]
  have hh₁_contract : A.d ∘ₗ h₁ + h₁ ∘ₗ A.d = q := by
    have hr : A.d ∘ₗ r.homotopy + r.homotopy ∘ₗ A.d = q := LinearMap.ext r.contract
    have h1 : A.d ∘ₗ h₁ = q ∘ₗ (A.d ∘ₗ r.homotopy) ∘ₗ q := by
      calc A.d ∘ₗ h₁ = (A.d ∘ₗ q) ∘ₗ r.homotopy ∘ₗ q := by simp only [h₁, LinearMap.comp_assoc]
        _ = q ∘ₗ (A.d ∘ₗ r.homotopy) ∘ₗ q := by rw [hdq]; simp only [LinearMap.comp_assoc]
    have h2 : h₁ ∘ₗ A.d = q ∘ₗ (r.homotopy ∘ₗ A.d) ∘ₗ q := by
      calc h₁ ∘ₗ A.d = q ∘ₗ r.homotopy ∘ₗ (q ∘ₗ A.d) := by simp only [h₁, LinearMap.comp_assoc]
        _ = q ∘ₗ (r.homotopy ∘ₗ A.d) ∘ₗ q := by rw [← hdq]; simp only [LinearMap.comp_assoc]
    rw [h1, h2]
    calc q ∘ₗ (A.d ∘ₗ r.homotopy) ∘ₗ q + q ∘ₗ (r.homotopy ∘ₗ A.d) ∘ₗ q
        = q ∘ₗ (A.d ∘ₗ r.homotopy + r.homotopy ∘ₗ A.d) ∘ₗ q := by
          simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]
      _ = q ∘ₗ q ∘ₗ q := by rw [hr]
      _ = q := by rw [hq_sq, hq_sq]
  have hdh₁_eq : A.d ∘ₗ h₁ = q - h₁ ∘ₗ A.d := eq_sub_of_add_eq hh₁_contract
  have hh₁d_eq : h₁ ∘ₗ A.d = q - A.d ∘ₗ h₁ := eq_sub_of_add_eq' hh₁_contract
  have hdh₂ : A.d ∘ₗ h₂ = A.d ∘ₗ h₁ := by
    calc A.d ∘ₗ h₂
        = (A.d ∘ₗ h₁) ∘ₗ (A.d ∘ₗ h₁) := by simp only [h₂, LinearMap.comp_assoc]
      _ = (q - h₁ ∘ₗ A.d) ∘ₗ (A.d ∘ₗ h₁) := by rw [hdh₁_eq]
      _ = q ∘ₗ A.d ∘ₗ h₁ - h₁ ∘ₗ (A.d ∘ₗ A.d) ∘ₗ h₁ := by
          simp only [LinearMap.sub_comp, LinearMap.comp_assoc]
      _ = A.d ∘ₗ (q ∘ₗ h₁) := by
          rw [A.d_sq, LinearMap.zero_comp, LinearMap.comp_zero, sub_zero,
            ← LinearMap.comp_assoc, ← hdq, LinearMap.comp_assoc]
      _ = A.d ∘ₗ h₁ := by rw [hqh₁]
  have hh₂d : h₂ ∘ₗ A.d = h₁ ∘ₗ A.d := by
    calc h₂ ∘ₗ A.d
        = (h₁ ∘ₗ A.d) ∘ₗ (h₁ ∘ₗ A.d) := by simp only [h₂, LinearMap.comp_assoc]
      _ = (h₁ ∘ₗ A.d) ∘ₗ (q - A.d ∘ₗ h₁) := by rw [hh₁d_eq]
      _ = h₁ ∘ₗ (A.d ∘ₗ q) - h₁ ∘ₗ (A.d ∘ₗ A.d) ∘ₗ h₁ := by
          simp only [LinearMap.comp_sub, LinearMap.comp_assoc]
      _ = (h₁ ∘ₗ q) ∘ₗ A.d := by
          rw [A.d_sq, LinearMap.zero_comp, LinearMap.comp_zero, sub_zero, hdq,
            ← LinearMap.comp_assoc]
      _ = h₁ ∘ₗ A.d := by rw [hh₁q]
  have hcon : A.d ∘ₗ h₂ + h₂ ∘ₗ A.d = q := by rw [hdh₂, hh₂d, hh₁_contract]
  have hdh₁_h₁d : (A.d ∘ₗ h₁) ∘ₗ (h₁ ∘ₗ A.d) = 0 := by
    have hL : (A.d ∘ₗ h₁) ∘ₗ (h₁ ∘ₗ A.d) = (q - h₁ ∘ₗ A.d) ∘ₗ (q - A.d ∘ₗ h₁) :=
      congrArg₂ LinearMap.comp hdh₁_eq hh₁d_eq
    have ht1 : (q ∘ₗ A.d) ∘ₗ h₁ = A.d ∘ₗ h₁ := by rw [← hdq, LinearMap.comp_assoc, hqh₁]
    have ht2 : h₁ ∘ₗ (A.d ∘ₗ q) = h₁ ∘ₗ A.d := by rw [hdq, ← LinearMap.comp_assoc, hh₁q]
    calc (A.d ∘ₗ h₁) ∘ₗ (h₁ ∘ₗ A.d)
        = (q - h₁ ∘ₗ A.d) ∘ₗ (q - A.d ∘ₗ h₁) := hL
      _ = q ∘ₗ q - (q ∘ₗ A.d) ∘ₗ h₁ - h₁ ∘ₗ (A.d ∘ₗ q) + h₁ ∘ₗ (A.d ∘ₗ A.d) ∘ₗ h₁ := by
          simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
          abel
      _ = q - (A.d ∘ₗ h₁ + h₁ ∘ₗ A.d) := by
          rw [hq_sq, ht1, ht2, A.d_sq, LinearMap.zero_comp, LinearMap.comp_zero, add_zero]
          abel
      _ = 0 := by rw [hh₁_contract, sub_self]
  { project := r.project
    embed := r.embed
    homotopy := h₂
    homotopy_deg := fun {h q'} {x} hx => by
      have h1 : h₁ x ∈ A.deg (h - 1) q' := hh₁_deg hx
      have h2 : A.d (h₁ x) ∈ A.deg h q' := by
        simpa only [sub_add_cancel] using A.d_deg (h - 1) q' (h₁ x) h1
      exact hh₁_deg h2
    project_include := r.project_include
    contract := fun x => LinearMap.congr_fun hcon x
    side_hh := fun x => LinearMap.congr_fun (show h₂ ∘ₗ h₂ = 0 by
      calc h₂ ∘ₗ h₂
          = h₁ ∘ₗ ((A.d ∘ₗ h₁) ∘ₗ (h₁ ∘ₗ A.d)) ∘ₗ h₁ := by
            simp only [h₂, LinearMap.comp_assoc]
        _ = 0 := by rw [hdh₁_h₁d, LinearMap.zero_comp, LinearMap.comp_zero]) x
    side_hi := fun x => LinearMap.congr_fun (show h₂ ∘ₗ r.embed.f = 0 by
      calc h₂ ∘ₗ r.embed.f
          = h₁ ∘ₗ A.d ∘ₗ q ∘ₗ r.homotopy ∘ₗ (q ∘ₗ r.embed.f) := by
            simp only [h₂, h₁, LinearMap.comp_assoc]
        _ = 0 := by rw [hqi, LinearMap.comp_zero, LinearMap.comp_zero,
            LinearMap.comp_zero, LinearMap.comp_zero]) x
    side_ph := fun x => LinearMap.congr_fun (show r.project.f ∘ₗ h₂ = 0 by
      calc r.project.f ∘ₗ h₂
          = (r.project.f ∘ₗ q) ∘ₗ r.homotopy ∘ₗ q ∘ₗ A.d ∘ₗ h₁ := by
            simp only [h₂, h₁, LinearMap.comp_assoc]
        _ = 0 := by rw [hpq, LinearMap.zero_comp]) x }

theorem toSpecial_project (r : DeformationRetract A B) : r.toSpecial.project = r.project := rfl

theorem toSpecial_embed (r : DeformationRetract A B) : r.toSpecial.embed = r.embed := rfl

end SpecialRetract

/-! ### Perturbations, smallness, and the perturbation series -/

section PerturbationSeries

variable {A B : GComplex k}

/-- The zero perturbation. -/
def zero (A : GComplex k) : Perturbation A where
  toLinearMap := 0
  deg _ := zero_mem _
  d_add_sq := by simpa using A.d_sq

/-- The Maurer–Cartan equation `d δ + δ d + δ² = 0` for a perturbation. -/
theorem anticomm_add_sq (δ : Perturbation A) :
    A.d ∘ₗ δ.toLinearMap + δ.toLinearMap ∘ₗ A.d + δ.toLinearMap ∘ₗ δ.toLinearMap = 0 := by
  have h := δ.d_add_sq
  rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, A.d_sq, zero_add] at h
  simpa only [add_assoc] using h

/-- Construct a perturbation from the Maurer–Cartan equation `d δ + δ d + δ² = 0`. -/
def ofAnticommAddSq (f : A.V →ₗ[k] A.V)
    (hdeg : ∀ {h q : ℤ} {x : A.V}, x ∈ A.deg h q → f x ∈ A.deg (h + 1) q)
    (hmc : A.d ∘ₗ f + f ∘ₗ A.d + f ∘ₗ f = 0) : Perturbation A where
  toLinearMap := f
  deg := hdeg
  d_add_sq := by
    rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, A.d_sq, zero_add]
    simpa only [add_assoc] using hmc

/-- The perturbed complex `(A, A.d + δ)` with the same underlying bigraded module. -/
def perturbedSource (A : GComplex k) (δ : Perturbation A) : GComplex k where
  V := A.V
  deg := A.deg
  d := A.d + δ.toLinearMap
  sgn := A.sgn
  isInternal := A.isInternal
  d_sq := δ.d_add_sq
  d_deg h q x hx := add_mem (A.d_deg h q x hx) (δ.deg hx)
  sgn_deg := A.sgn_deg

/-- A perturbation `δ` of `A` is *small* with respect to a special deformation retract `sdr`
if `δ ∘ h` is pointwise locally nilpotent. -/
def SmallPerturbation (sdr : SpecialDeformationRetract A B) (δ : Perturbation A) : Prop :=
  IsLocallyNilpotent (δ.toLinearMap ∘ₗ sdr.homotopy)

theorem smallPerturbation_iff_homotopy_comp (sdr : SpecialDeformationRetract A B)
    (δ : Perturbation A) :
    SmallPerturbation sdr δ ↔ IsLocallyNilpotent (sdr.homotopy ∘ₗ δ.toLinearMap) :=
  IsLocallyNilpotent.comp_comm_iff δ.toLinearMap sdr.homotopy

variable (sdr : SpecialDeformationRetract A B) (δ : Perturbation A) (hδ : SmallPerturbation sdr δ)

/-- The left Neumann inverse `(1 + δ h)⁻¹ = ∑_{n ≥ 0} (-δ h)^n`. -/
def leftInverseSeries : A.V →ₗ[k] A.V :=
  neumannInv (-(δ.toLinearMap ∘ₗ sdr.homotopy)) hδ.neg

/-- The right Neumann inverse `(1 + h δ)⁻¹ = ∑_{n ≥ 0} (-h δ)^n`. -/
def rightInverseSeries : A.V →ₗ[k] A.V :=
  neumannInv (-(sdr.homotopy ∘ₗ δ.toLinearMap)) (hδ.comp_comm.neg)

/-- The perturbation series `S = (1 + δ h)⁻¹ δ = ∑_{n ≥ 0} (-1)^n (δ h)^n δ`. -/
def perturbationSeries : A.V →ₗ[k] A.V :=
  leftInverseSeries sdr δ hδ ∘ₗ δ.toLinearMap

theorem one_add_comp_leftInverseSeries :
    (LinearMap.id + δ.toLinearMap ∘ₗ sdr.homotopy) ∘ₗ leftInverseSeries sdr δ hδ =
      LinearMap.id := by
  have h := one_sub_comp_neumannInv hδ.neg
  simpa only [leftInverseSeries, sub_neg_eq_add] using h

theorem leftInverseSeries_comp_one_add :
    leftInverseSeries sdr δ hδ ∘ₗ (LinearMap.id + δ.toLinearMap ∘ₗ sdr.homotopy) =
      LinearMap.id := by
  have h := neumannInv_comp_one_sub hδ.neg
  simpa only [leftInverseSeries, sub_neg_eq_add] using h

theorem one_add_comp_rightInverseSeries :
    (LinearMap.id + sdr.homotopy ∘ₗ δ.toLinearMap) ∘ₗ rightInverseSeries sdr δ hδ =
      LinearMap.id := by
  have h := one_sub_comp_neumannInv hδ.comp_comm.neg
  simpa only [rightInverseSeries, sub_neg_eq_add] using h

theorem rightInverseSeries_comp_one_add :
    rightInverseSeries sdr δ hδ ∘ₗ (LinearMap.id + sdr.homotopy ∘ₗ δ.toLinearMap) =
      LinearMap.id := by
  have h := neumannInv_comp_one_sub hδ.comp_comm.neg
  simpa only [rightInverseSeries, sub_neg_eq_add] using h

/-- `S = (1 + δ h)⁻¹ δ = δ (1 + h δ)⁻¹`. -/
theorem perturbationSeries_eq_right :
    perturbationSeries sdr δ hδ = δ.toLinearMap ∘ₗ rightInverseSeries sdr δ hδ := by
  symm
  refine comp_neumannInv_eq hδ.comp_comm.neg hδ.neg δ.toLinearMap ?_
  simp only [LinearMap.comp_neg, LinearMap.neg_comp, LinearMap.comp_assoc]

/-- Left recursive equation: `S = δ - δ h S`. -/
theorem perturbationSeries_eq_sub_left :
    perturbationSeries sdr δ hδ =
      δ.toLinearMap - δ.toLinearMap ∘ₗ sdr.homotopy ∘ₗ perturbationSeries sdr δ hδ := by
  have h : (LinearMap.id + δ.toLinearMap ∘ₗ sdr.homotopy) ∘ₗ perturbationSeries sdr δ hδ =
      δ.toLinearMap := by
    rw [perturbationSeries, ← LinearMap.comp_assoc, one_add_comp_leftInverseSeries,
      LinearMap.id_comp]
  rw [LinearMap.add_comp, LinearMap.id_comp, LinearMap.comp_assoc] at h
  exact eq_sub_of_add_eq h

/-- Right recursive equation: `S = δ - S h δ`. -/
theorem perturbationSeries_eq_sub_right :
    perturbationSeries sdr δ hδ =
      δ.toLinearMap - perturbationSeries sdr δ hδ ∘ₗ sdr.homotopy ∘ₗ δ.toLinearMap := by
  have h : perturbationSeries sdr δ hδ ∘ₗ (LinearMap.id + sdr.homotopy ∘ₗ δ.toLinearMap) =
      δ.toLinearMap := by
    rw [perturbationSeries_eq_right, LinearMap.comp_assoc, rightInverseSeries_comp_one_add,
      LinearMap.comp_id]
  rw [LinearMap.comp_add, LinearMap.comp_id] at h
  exact eq_sub_of_add_eq h

/-- Explicit finite-sum formula for `S x` once `(δ h)^n (δ x) = 0`. -/
theorem perturbationSeries_apply_eq_sum {x : A.V} {n : ℕ}
    (hn : ((δ.toLinearMap ∘ₗ sdr.homotopy) ^ n) (δ.toLinearMap x) = 0) :
    perturbationSeries sdr δ hδ x =
      ∑ i ∈ Finset.range n,
        ((-1 : ℤ) ^ i) • (((δ.toLinearMap ∘ₗ sdr.homotopy) ^ i) (δ.toLinearMap x)) := by
  have hn' : ((-(δ.toLinearMap ∘ₗ sdr.homotopy)) ^ n) (δ.toLinearMap x) = 0 := by
    rw [neg_pow, mul_apply_eq_comp, hn, map_zero]
  have hneg : ∀ (i : ℕ) (v : A.V), ((-1 : Module.End k A.V) ^ i) v = ((-1 : ℤ) ^ i) • v := by
    intro i
    induction i with
    | zero => intro v; simp
    | succ i ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.neg_apply, one_apply_eq_self,
        pow_succ', mul_smul, neg_one_smul]
  rw [perturbationSeries, LinearMap.comp_apply, leftInverseSeries,
    neumannInv_apply_eq_sum hδ.neg hn']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_pow, mul_apply_eq_comp, hneg]

/-- The perturbation series has bidegree `(1, 0)`, matching `A.d`. -/
theorem perturbationSeries_bidegree {h q : ℤ} {x : A.V} (hx : x ∈ A.deg h q) :
    perturbationSeries sdr δ hδ x ∈ A.deg (h + 1) q := by
  rw [perturbationSeries, LinearMap.comp_apply, leftInverseSeries]
  refine neumannInv_mem_of_map_mem hδ.neg (S := A.deg (h + 1) q) ?_ (δ.deg hx)
  intro y hy
  simp only [LinearMap.neg_apply, LinearMap.comp_apply]
  refine neg_mem ?_
  have h1 : sdr.homotopy y ∈ A.deg h q := by
    simpa only [add_sub_cancel_right] using sdr.homotopy_deg hy
  exact δ.deg h1

/-- **Crainic's master identity**: `d_A S + S d_A = -S i p S`. -/
theorem perturbationSeries_d_comm :
    A.d ∘ₗ perturbationSeries sdr δ hδ + perturbationSeries sdr δ hδ ∘ₗ A.d =
      -(perturbationSeries sdr δ hδ ∘ₗ sdr.embed.f ∘ₗ
          sdr.project.f ∘ₗ perturbationSeries sdr δ hδ) := by
  set U := leftInverseSeries sdr δ hδ
  set V := rightInverseSeries sdr δ hδ
  set S := perturbationSeries sdr δ hδ
  set D := A.d
  set Δ := δ.toLinearMap
  set H := sdr.homotopy
  have hUS : (LinearMap.id + Δ ∘ₗ H) ∘ₗ S = Δ := by
    dsimp only [S, U, Δ, H]
    rw [perturbationSeries, ← LinearMap.comp_assoc,
      one_add_comp_leftInverseSeries, LinearMap.id_comp]
  have hSV : S ∘ₗ (LinearMap.id + H ∘ₗ Δ) = Δ := by
    dsimp only [S, Δ, H]
    rw [perturbationSeries_eq_right, LinearMap.comp_assoc,
      rightInverseSeries_comp_one_add, LinearMap.comp_id]
  have hmc : D ∘ₗ Δ + Δ ∘ₗ D = -(Δ ∘ₗ Δ) := eq_neg_of_add_eq_zero_left δ.anticomm_add_sq
  have hmid : (LinearMap.id + Δ ∘ₗ H) ∘ₗ (D ∘ₗ S + S ∘ₗ D) ∘ₗ (LinearMap.id + H ∘ₗ Δ) =
      -(Δ ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ Δ) := by
    calc (LinearMap.id + Δ ∘ₗ H) ∘ₗ (D ∘ₗ S + S ∘ₗ D) ∘ₗ (LinearMap.id + H ∘ₗ Δ)
        = (LinearMap.id + Δ ∘ₗ H) ∘ₗ D ∘ₗ (S ∘ₗ (LinearMap.id + H ∘ₗ Δ)) +
          ((LinearMap.id + Δ ∘ₗ H) ∘ₗ S) ∘ₗ D ∘ₗ (LinearMap.id + H ∘ₗ Δ) := by
          simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]; abel
      _ = (LinearMap.id + Δ ∘ₗ H) ∘ₗ D ∘ₗ Δ + Δ ∘ₗ D ∘ₗ (LinearMap.id + H ∘ₗ Δ) := by
          rw [hSV, hUS]
      _ = (D ∘ₗ Δ + Δ ∘ₗ D) + Δ ∘ₗ (H ∘ₗ D + D ∘ₗ H) ∘ₗ Δ := by
          simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.id_comp,
            LinearMap.comp_id, LinearMap.comp_assoc]
          abel
      _ = -(Δ ∘ₗ Δ) + Δ ∘ₗ (LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f) ∘ₗ Δ := by
          rw [hmc, add_comm (H ∘ₗ D), sdr.contract_comp]
      _ = -(Δ ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ Δ) := by
          simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp,
            LinearMap.comp_assoc]
          abel
  calc D ∘ₗ S + S ∘ₗ D
      = (U ∘ₗ (LinearMap.id + Δ ∘ₗ H)) ∘ₗ (D ∘ₗ S + S ∘ₗ D) ∘ₗ
          ((LinearMap.id + H ∘ₗ Δ) ∘ₗ V) := by
        rw [leftInverseSeries_comp_one_add, one_add_comp_rightInverseSeries,
          LinearMap.id_comp, LinearMap.comp_id]
    _ = U ∘ₗ ((LinearMap.id + Δ ∘ₗ H) ∘ₗ (D ∘ₗ S + S ∘ₗ D) ∘ₗ
          (LinearMap.id + H ∘ₗ Δ)) ∘ₗ V := by
        simp only [LinearMap.comp_assoc]
    _ = U ∘ₗ (-(Δ ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ Δ)) ∘ₗ V := by rw [hmid]
    _ = -((U ∘ₗ Δ) ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ (Δ ∘ₗ V)) := by
        simp only [LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.comp_assoc]
    _ = -(S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S) := by
        dsimp only [U, V, S, Δ]
        rw [← perturbationSeries_eq_right]
        rfl

theorem perturbationSeries_d_add_sq :
    A.d ∘ₗ perturbationSeries sdr δ hδ + perturbationSeries sdr δ hδ ∘ₗ A.d +
      perturbationSeries sdr δ hδ ∘ₗ sdr.embed.f ∘ₗ
        sdr.project.f ∘ₗ perturbationSeries sdr δ hδ = 0 := by
  rw [perturbationSeries_d_comm, neg_add_cancel]

end PerturbationSeries

/-! ### The Basic Homological Perturbation Lemma -/

section BasicPerturbationLemma

variable {A B : GComplex k}
variable (sdr : SpecialDeformationRetract A B) (δ : Perturbation A) (hδ : SmallPerturbation sdr δ)

/-- The transferred perturbation `δ_B = p ∘ S ∘ i` on the target complex `B`. -/
def transferredPerturbation : Perturbation B :=
  ofAnticommAddSq
    (sdr.project.f ∘ₗ perturbationSeries sdr δ hδ ∘ₗ sdr.embed.f)
    (fun hx => sdr.project.map_mem_deg
      (perturbationSeries_bidegree sdr δ hδ (sdr.embed.map_mem_deg hx)))
    (by
      set S := perturbationSeries sdr δ hδ
      calc B.d ∘ₗ (sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f) +
            (sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ B.d +
            (sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ (sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f)
          = (B.d ∘ₗ sdr.project.f) ∘ₗ S ∘ₗ sdr.embed.f +
            sdr.project.f ∘ₗ S ∘ₗ (sdr.embed.f ∘ₗ B.d) +
            sdr.project.f ∘ₗ (S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S) ∘ₗ sdr.embed.f := by
            simp only [LinearMap.comp_assoc]
        _ = sdr.project.f ∘ₗ (A.d ∘ₗ S + S ∘ₗ A.d +
              S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S) ∘ₗ sdr.embed.f := by
            rw [← sdr.project.comm, sdr.embed.comm]
            simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]
        _ = 0 := by
            rw [perturbationSeries_d_add_sq, LinearMap.zero_comp, LinearMap.comp_zero])

/-- The perturbed target complex `(B, B.d + p ∘ S ∘ i)`. -/
def perturbedTarget : GComplex k :=
  perturbedSource B (transferredPerturbation sdr δ hδ)

/-- The perturbed inclusion `i' = i - h ∘ S ∘ i`. -/
def perturbedEmbed : Hom (perturbedTarget sdr δ hδ) (perturbedSource A δ) where
  f := sdr.embed.f - sdr.homotopy ∘ₗ perturbationSeries sdr δ hδ ∘ₗ sdr.embed.f
  comm := by
    set S := perturbationSeries sdr δ hδ
    set Δ := δ.toLinearMap
    set H := sdr.homotopy
    have hdh : A.d ∘ₗ H = LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f - H ∘ₗ A.d :=
      eq_sub_of_add_eq sdr.contract_comp
    have hS1 : Δ - S - Δ ∘ₗ H ∘ₗ S = 0 := by
      have h : S + Δ ∘ₗ H ∘ₗ S = Δ :=
        add_eq_of_eq_sub (perturbationSeries_eq_sub_left sdr δ hδ)
      rw [sub_sub, h, sub_self]
    have hdS : A.d ∘ₗ S = -(S ∘ₗ A.d) - S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S := by
      dsimp only [S]
      exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left
        (by rw [← perturbationSeries_d_add_sq sdr δ hδ]; abel))
    symm
    change (A.d + Δ) ∘ₗ (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) =
      (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ (B.d + sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f)
    calc (A.d + Δ) ∘ₗ (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f)
        = A.d ∘ₗ sdr.embed.f + Δ ∘ₗ sdr.embed.f - (A.d ∘ₗ H) ∘ₗ S ∘ₗ sdr.embed.f -
            Δ ∘ₗ H ∘ₗ S ∘ₗ sdr.embed.f := by
          simp only [LinearMap.add_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
      _ = A.d ∘ₗ sdr.embed.f + (Δ - S - Δ ∘ₗ H ∘ₗ S) ∘ₗ sdr.embed.f +
            sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f +
            H ∘ₗ (A.d ∘ₗ S) ∘ₗ sdr.embed.f := by
          rw [hdh]
          simp only [LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc]; abel
      _ = sdr.embed.f ∘ₗ B.d + sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f -
            H ∘ₗ S ∘ₗ (A.d ∘ₗ sdr.embed.f) -
            H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f := by
          rw [hS1, LinearMap.zero_comp, add_zero, hdS, ← sdr.embed.comm]
          simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_neg,
            LinearMap.neg_comp, LinearMap.comp_assoc]
          rw [sdr.embed.comm]
          abel
      _ = (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ
            (B.d + sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f) := by
          rw [← sdr.embed.comm]
          simp only [LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_assoc]; abel
  deg_le h q x hx := by
    change sdr.embed.f x - sdr.homotopy (perturbationSeries sdr δ hδ (sdr.embed.f x)) ∈ A.deg h q
    refine sub_mem (sdr.embed.deg_le h q hx) ?_
    have h1 := perturbationSeries_bidegree sdr δ hδ (sdr.embed.deg_le h q hx)
    simpa only [add_sub_cancel_right] using sdr.homotopy_deg h1

/-- The perturbed projection `p' = p - p ∘ S ∘ h`. -/
def perturbedProject : Hom (perturbedSource A δ) (perturbedTarget sdr δ hδ) where
  f := sdr.project.f - sdr.project.f ∘ₗ perturbationSeries sdr δ hδ ∘ₗ sdr.homotopy
  comm := by
    set S := perturbationSeries sdr δ hδ
    set Δ := δ.toLinearMap
    set H := sdr.homotopy
    have hhd : H ∘ₗ A.d = LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f - A.d ∘ₗ H :=
      eq_sub_of_add_eq' sdr.contract_comp
    have hS2 : Δ - S - S ∘ₗ H ∘ₗ Δ = 0 := by
      have h : S + S ∘ₗ H ∘ₗ Δ = Δ :=
        add_eq_of_eq_sub (perturbationSeries_eq_sub_right sdr δ hδ)
      rw [sub_sub, h, sub_self]
    have hSd : S ∘ₗ A.d = -(A.d ∘ₗ S) - S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S := by
      dsimp only [S]
      exact eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left
        (by rw [← perturbationSeries_d_add_sq sdr δ hδ]; abel))
    change (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) ∘ₗ (A.d + Δ) =
      (B.d + sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H)
    calc (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) ∘ₗ (A.d + Δ)
        = sdr.project.f ∘ₗ A.d + sdr.project.f ∘ₗ Δ -
            sdr.project.f ∘ₗ S ∘ₗ (H ∘ₗ A.d) - sdr.project.f ∘ₗ S ∘ₗ H ∘ₗ Δ := by
          simp only [LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_assoc]; abel
      _ = sdr.project.f ∘ₗ A.d + sdr.project.f ∘ₗ (Δ - S - S ∘ₗ H ∘ₗ Δ) +
            sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f +
            sdr.project.f ∘ₗ (S ∘ₗ A.d) ∘ₗ H := by
          rw [hhd]
          simp only [LinearMap.comp_sub, LinearMap.comp_id, LinearMap.comp_assoc]; abel
      _ = B.d ∘ₗ sdr.project.f + sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f -
            (sdr.project.f ∘ₗ A.d) ∘ₗ S ∘ₗ H -
            sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H := by
          rw [hS2, LinearMap.comp_zero, add_zero, hSd]
          simp only [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_neg,
            LinearMap.neg_comp, LinearMap.comp_assoc]
          rw [sdr.project.comm]
          abel
      _ = (B.d + sdr.project.f ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ
            (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) := by
          rw [sdr.project.comm]
          simp only [LinearMap.add_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
  deg_le h q x hx := by
    refine sub_mem (sdr.project.deg_le h q hx) ?_
    have h1 : sdr.homotopy x ∈ A.deg (h - 1) q := sdr.homotopy_deg hx
    have h2 : perturbationSeries sdr δ hδ (sdr.homotopy x) ∈ A.deg h q := by
      simpa only [sub_add_cancel] using perturbationSeries_bidegree sdr δ hδ h1
    exact sdr.project.deg_le h q h2

/-- The perturbed contracting homotopy `h' = h - h ∘ S ∘ h`. -/
def perturbedHomotopy : (perturbedSource A δ).V →ₗ[k] (perturbedSource A δ).V :=
  sdr.homotopy - sdr.homotopy ∘ₗ perturbationSeries sdr δ hδ ∘ₗ sdr.homotopy

/-- **The Basic Homological Perturbation Lemma** (Brown 1967, Crainic 2004):
given a special deformation retract `sdr : SpecialDeformationRetract A B` and a small
perturbation `δ` of `A`, `(perturbedProject, perturbedEmbed, perturbedHomotopy)` is a
special deformation retract from `perturbedSource A δ` to `perturbedTarget sdr δ hδ`. -/
def basicPerturbationLemma :
    SpecialDeformationRetract (perturbedSource A δ) (perturbedTarget sdr δ hδ) where
  project := perturbedProject sdr δ hδ
  embed := perturbedEmbed sdr δ hδ
  homotopy := perturbedHomotopy sdr δ hδ
  homotopy_deg {h q x} hx := by
    refine sub_mem (sdr.homotopy_deg hx) ?_
    have h1 : sdr.homotopy x ∈ A.deg (h - 1) q := sdr.homotopy_deg hx
    have h2 : perturbationSeries sdr δ hδ (sdr.homotopy x) ∈ A.deg h q := by
      simpa only [sub_add_cancel] using perturbationSeries_bidegree sdr δ hδ h1
    exact sdr.homotopy_deg h2
  project_include x := LinearMap.congr_fun
    (show (perturbedProject sdr δ hδ).f ∘ₗ (perturbedEmbed sdr δ hδ).f = LinearMap.id by
      set S := perturbationSeries sdr δ hδ
      set H := sdr.homotopy
      change (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) ∘ₗ
        (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) = LinearMap.id
      calc (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) ∘ₗ
            (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f)
          = sdr.project.f ∘ₗ sdr.embed.f -
              (sdr.project.f ∘ₗ H) ∘ₗ S ∘ₗ sdr.embed.f -
              sdr.project.f ∘ₗ S ∘ₗ (H ∘ₗ sdr.embed.f) +
              sdr.project.f ∘ₗ S ∘ₗ (H ∘ₗ H) ∘ₗ S ∘ₗ sdr.embed.f := by
            simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
        _ = LinearMap.id := by
            rw [sdr.project_comp_embed, sdr.project_comp_homotopy, sdr.homotopy_comp_embed,
              sdr.homotopy_comp_homotopy]
            simp) x
  contract x := LinearMap.congr_fun
    (show (perturbedSource A δ).d ∘ₗ perturbedHomotopy sdr δ hδ +
        perturbedHomotopy sdr δ hδ ∘ₗ (perturbedSource A δ).d =
        LinearMap.id - (perturbedEmbed sdr δ hδ).f ∘ₗ (perturbedProject sdr δ hδ).f by
      set S := perturbationSeries sdr δ hδ
      set Δ := δ.toLinearMap
      set H := sdr.homotopy
      have hdh : A.d ∘ₗ H = LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f - H ∘ₗ A.d :=
        eq_sub_of_add_eq sdr.contract_comp
      have hhd : H ∘ₗ A.d = LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f - A.d ∘ₗ H :=
        eq_sub_of_add_eq' sdr.contract_comp
      have hS1 : Δ - S - Δ ∘ₗ H ∘ₗ S = 0 := by
        have h : S + Δ ∘ₗ H ∘ₗ S = Δ :=
          add_eq_of_eq_sub (perturbationSeries_eq_sub_left sdr δ hδ)
        rw [sub_sub, h, sub_self]
      have hS2 : Δ - S - S ∘ₗ H ∘ₗ Δ = 0 := by
        have h : S + S ∘ₗ H ∘ₗ Δ = Δ :=
          add_eq_of_eq_sub (perturbationSeries_eq_sub_right sdr δ hδ)
        rw [sub_sub, h, sub_self]
      have hdS : A.d ∘ₗ S + S ∘ₗ A.d = -(S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S) :=
        perturbationSeries_d_comm sdr δ hδ
      have hL : (A.d + Δ) ∘ₗ (H - H ∘ₗ S ∘ₗ H) =
          A.d ∘ₗ H + sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H + H ∘ₗ A.d ∘ₗ S ∘ₗ H := by
        calc (A.d + Δ) ∘ₗ (H - H ∘ₗ S ∘ₗ H)
            = A.d ∘ₗ H + Δ ∘ₗ H - (A.d ∘ₗ H) ∘ₗ S ∘ₗ H - Δ ∘ₗ H ∘ₗ S ∘ₗ H := by
              simp only [LinearMap.add_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
          _ = A.d ∘ₗ H + (Δ - S - Δ ∘ₗ H ∘ₗ S) ∘ₗ H +
                sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H + H ∘ₗ A.d ∘ₗ S ∘ₗ H := by
              rw [hdh]
              simp only [LinearMap.sub_comp, LinearMap.id_comp, LinearMap.comp_assoc]; abel
          _ = A.d ∘ₗ H + sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H + H ∘ₗ A.d ∘ₗ S ∘ₗ H := by
              rw [hS1, LinearMap.zero_comp, add_zero]
      have hR : (H - H ∘ₗ S ∘ₗ H) ∘ₗ (A.d + Δ) =
          H ∘ₗ A.d + H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f + H ∘ₗ S ∘ₗ A.d ∘ₗ H := by
        calc (H - H ∘ₗ S ∘ₗ H) ∘ₗ (A.d + Δ)
            = H ∘ₗ A.d + H ∘ₗ Δ - H ∘ₗ S ∘ₗ (H ∘ₗ A.d) - H ∘ₗ S ∘ₗ H ∘ₗ Δ := by
              simp only [LinearMap.sub_comp, LinearMap.comp_add, LinearMap.comp_assoc]; abel
          _ = H ∘ₗ A.d + H ∘ₗ (Δ - S - S ∘ₗ H ∘ₗ Δ) +
                H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f + H ∘ₗ S ∘ₗ A.d ∘ₗ H := by
              rw [hhd]
              simp only [LinearMap.comp_sub, LinearMap.comp_id]; abel
          _ = H ∘ₗ A.d + H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f + H ∘ₗ S ∘ₗ A.d ∘ₗ H := by
              rw [hS2, LinearMap.comp_zero, add_zero]
      change (A.d + Δ) ∘ₗ (H - H ∘ₗ S ∘ₗ H) + (H - H ∘ₗ S ∘ₗ H) ∘ₗ (A.d + Δ) =
        (LinearMap.id : A.V →ₗ[k] A.V) - (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ
          (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H)
      calc (A.d + Δ) ∘ₗ (H - H ∘ₗ S ∘ₗ H) + (H - H ∘ₗ S ∘ₗ H) ∘ₗ (A.d + Δ)
          = (A.d ∘ₗ H + H ∘ₗ A.d) + sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H +
              H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f +
              H ∘ₗ (A.d ∘ₗ S + S ∘ₗ A.d) ∘ₗ H := by
            rw [hL, hR]
            simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]; abel
        _ = (LinearMap.id - sdr.embed.f ∘ₗ sdr.project.f) +
              sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H +
              H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f -
              H ∘ₗ S ∘ₗ sdr.embed.f ∘ₗ sdr.project.f ∘ₗ S ∘ₗ H := by
            rw [sdr.contract_comp, hdS]
            simp only [LinearMap.comp_neg, LinearMap.neg_comp, LinearMap.comp_assoc]; abel
        _ = LinearMap.id - (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) ∘ₗ
              (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) := by
            simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel) x
  side_hh x := LinearMap.congr_fun
    (show perturbedHomotopy sdr δ hδ ∘ₗ perturbedHomotopy sdr δ hδ = 0 by
      set S := perturbationSeries sdr δ hδ
      set H := sdr.homotopy
      change (H - H ∘ₗ S ∘ₗ H) ∘ₗ (H - H ∘ₗ S ∘ₗ H) = 0
      calc (H - H ∘ₗ S ∘ₗ H) ∘ₗ (H - H ∘ₗ S ∘ₗ H)
          = H ∘ₗ H - (H ∘ₗ H) ∘ₗ S ∘ₗ H - H ∘ₗ S ∘ₗ (H ∘ₗ H) +
              H ∘ₗ S ∘ₗ (H ∘ₗ H) ∘ₗ S ∘ₗ H := by
            simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
        _ = 0 := by rw [sdr.homotopy_comp_homotopy]; simp) x
  side_hi x := LinearMap.congr_fun
    (show perturbedHomotopy sdr δ hδ ∘ₗ (perturbedEmbed sdr δ hδ).f = 0 by
      set S := perturbationSeries sdr δ hδ
      set H := sdr.homotopy
      change (H - H ∘ₗ S ∘ₗ H) ∘ₗ (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f) = 0
      calc (H - H ∘ₗ S ∘ₗ H) ∘ₗ (sdr.embed.f - H ∘ₗ S ∘ₗ sdr.embed.f)
          = H ∘ₗ sdr.embed.f - (H ∘ₗ H) ∘ₗ S ∘ₗ sdr.embed.f -
              H ∘ₗ S ∘ₗ (H ∘ₗ sdr.embed.f) +
              H ∘ₗ S ∘ₗ (H ∘ₗ H) ∘ₗ S ∘ₗ sdr.embed.f := by
            simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
        _ = 0 := by rw [sdr.homotopy_comp_embed, sdr.homotopy_comp_homotopy]; simp) x
  side_ph x := LinearMap.congr_fun
    (show (perturbedProject sdr δ hδ).f ∘ₗ perturbedHomotopy sdr δ hδ = 0 by
      set S := perturbationSeries sdr δ hδ
      set H := sdr.homotopy
      change (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) ∘ₗ (H - H ∘ₗ S ∘ₗ H) = 0
      calc (sdr.project.f - sdr.project.f ∘ₗ S ∘ₗ H) ∘ₗ (H - H ∘ₗ S ∘ₗ H)
          = sdr.project.f ∘ₗ H - (sdr.project.f ∘ₗ H) ∘ₗ S ∘ₗ H -
              sdr.project.f ∘ₗ S ∘ₗ (H ∘ₗ H) +
              sdr.project.f ∘ₗ S ∘ₗ (H ∘ₗ H) ∘ₗ S ∘ₗ H := by
            simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]; abel
        _ = 0 := by rw [sdr.project_comp_homotopy, sdr.homotopy_comp_homotopy]; simp) x

/-- The perturbed projection is a quasi-isomorphism. -/
theorem perturbedProject_quasiIso : (perturbedProject sdr δ hδ).QuasiIso :=
  (basicPerturbationLemma sdr δ hδ).toDeformationRetract.project_quasiIso

/-- The perturbed inclusion is a quasi-isomorphism. -/
theorem perturbedIncl_quasiIso : (perturbedEmbed sdr δ hδ).QuasiIso :=
  (basicPerturbationLemma sdr δ hδ).embed_quasiIso

/-- The canonical cohomology isomorphism `H(A, d_A + δ) ≃ₗ[k] H(B, d_B + p S i)`. -/
def perturbedCohomologyEquiv :
    (perturbedSource A δ).H ≃ₗ[k] (perturbedTarget sdr δ hδ).H :=
  (basicPerturbationLemma sdr δ hδ).cohomologyEquiv

end BasicPerturbationLemma

/-! ### Filtered perturbation lemma and applications -/

section Applications

variable {A B : GComplex k}

/-- An exhaustive, bounded-below increasing `ℤ`-indexed filtration on the underlying module
of a bigraded complex. -/
structure BoundedFiltration (A : GComplex k) where
  /-- The filtration pieces `F_p`. -/
  F : ℤ → Submodule k A.V
  /-- Monotonicity: `F_p ≤ F_q` for `p ≤ q`. -/
  mono : Monotone F
  /-- Exhaustivity: every vector lies in some stage `F_p`. -/
  exhaustive : ∀ x : A.V, ∃ p : ℤ, x ∈ F p
  /-- Boundedness below: some stage `F_{p₀}` is trivial. -/
  bounded_below : ∃ p₀ : ℤ, F p₀ = ⊥

/-- If a homotopy `h` preserves a bounded-below filtration `F` and a perturbation `δ` strictly
lowers `F`, then `δ` is automatically a small perturbation. -/
theorem smallPerturbation_of_filtration (sdr : SpecialDeformationRetract A B)
    (δ : Perturbation A) (F : BoundedFiltration A)
    (hh : ∀ p : ℤ, ∀ x ∈ F.F p, sdr.homotopy x ∈ F.F p)
    (hδF : ∀ p : ℤ, ∀ x ∈ F.F p, δ.toLinearMap x ∈ F.F (p - 1)) :
    SmallPerturbation sdr δ := by
  have hpow : ∀ n : ℕ, ∀ p : ℤ, ∀ x ∈ F.F p,
      ((δ.toLinearMap ∘ₗ sdr.homotopy) ^ n) x ∈ F.F (p - n) := by
    intro n
    induction n with
    | zero => intro p x hx; simpa using hx
    | succ n ih =>
      intro p x hx
      rw [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply]
      have h1 : sdr.homotopy (((δ.toLinearMap ∘ₗ sdr.homotopy) ^ n) x) ∈ F.F (p - n) :=
        hh (p - n) _ (ih p x hx)
      have h2 := hδF (p - n) _ h1
      simpa only [Nat.cast_succ, sub_sub] using h2
  intro x
  obtain ⟨p, hp⟩ := F.exhaustive x
  obtain ⟨p₀, hp₀⟩ := F.bounded_below
  refine ⟨(p - p₀).toNat, ?_⟩
  have hmem := hpow (p - p₀).toNat p x hp
  have hle : p - ((p - p₀).toNat : ℤ) ≤ p₀ := by omega
  have hbot : F.F (p - ((p - p₀).toNat : ℤ)) ≤ ⊥ := hp₀ ▸ F.mono hle
  exact (Submodule.mem_bot k).mp (hbot hmem)

/-- Under the filtration hypotheses, the perturbation series `S` strictly lowers filtration. -/
theorem perturbationSeries_mem_filtration (sdr : SpecialDeformationRetract A B)
    (δ : Perturbation A) (F : BoundedFiltration A)
    (hh : ∀ p : ℤ, ∀ x ∈ F.F p, sdr.homotopy x ∈ F.F p)
    (hδF : ∀ p : ℤ, ∀ x ∈ F.F p, δ.toLinearMap x ∈ F.F (p - 1))
    {p : ℤ} {x : A.V} (hx : x ∈ F.F p) :
    perturbationSeries sdr δ (smallPerturbation_of_filtration sdr δ F hh hδF) x ∈
      F.F (p - 1) := by
  rw [perturbationSeries, LinearMap.comp_apply, leftInverseSeries]
  refine neumannInv_mem_of_map_mem _ (S := F.F (p - 1)) ?_ (hδF p x hx)
  intro y hy
  simp only [LinearMap.neg_apply, LinearMap.comp_apply]
  exact neg_mem (F.mono (by omega : p - 1 - 1 ≤ p - 1) (hδF (p - 1) _ (hh (p - 1) y hy)))

/-- **Filtered Basic Perturbation Lemma**: a bounded-below filtration preserved by `h` and
strictly lowered by `δ` automatically yields the perturbed special deformation retract. -/
def basicPerturbationLemmaOfFiltration (sdr : SpecialDeformationRetract A B)
    (δ : Perturbation A) (F : BoundedFiltration A)
    (hh : ∀ p : ℤ, ∀ x ∈ F.F p, sdr.homotopy x ∈ F.F p)
    (hδF : ∀ p : ℤ, ∀ x ∈ F.F p, δ.toLinearMap x ∈ F.F (p - 1)) :
    SpecialDeformationRetract (perturbedSource A δ)
      (perturbedTarget sdr δ (smallPerturbation_of_filtration sdr δ F hh hδF)) :=
  basicPerturbationLemma sdr δ (smallPerturbation_of_filtration sdr δ F hh hδF)

/-- The perturbed homotopy in the filtered perturbation lemma still preserves the filtration. -/
theorem perturbedHomotopy_mem_filtration (sdr : SpecialDeformationRetract A B)
    (δ : Perturbation A) (F : BoundedFiltration A)
    (hh : ∀ p : ℤ, ∀ x ∈ F.F p, sdr.homotopy x ∈ F.F p)
    (hδF : ∀ p : ℤ, ∀ x ∈ F.F p, δ.toLinearMap x ∈ F.F (p - 1))
    {p : ℤ} {x : A.V} (hx : x ∈ F.F p) :
    (basicPerturbationLemmaOfFiltration sdr δ F hh hδF).homotopy x ∈ F.F p := by
  change sdr.homotopy x - sdr.homotopy (perturbationSeries sdr δ
    (smallPerturbation_of_filtration sdr δ F hh hδF) (sdr.homotopy x)) ∈ F.F p
  refine sub_mem (hh p x hx) ?_
  have h1 := perturbationSeries_mem_filtration sdr δ F hh hδF (hh p x hx)
  exact F.mono (by omega : p - 1 ≤ p) (hh (p - 1) _ h1)

/-! #### Zero-perturbation reduction -/

theorem smallPerturbation_zero (sdr : SpecialDeformationRetract A B) :
    SmallPerturbation sdr (zero A) := by
  simpa only [SmallPerturbation, zero, LinearMap.zero_comp] using IsLocallyNilpotent.zero

theorem perturbationSeries_zero (sdr : SpecialDeformationRetract A B) :
    perturbationSeries sdr (zero A) (smallPerturbation_zero sdr) = 0 := by
  simp [perturbationSeries, zero]

theorem perturbedSource_zero (A : GComplex k) :
    perturbedSource A (zero A) = A := by
  cases A
  simp [perturbedSource, zero]

theorem perturbedTarget_zero (sdr : SpecialDeformationRetract A B) :
    perturbedTarget sdr (zero A) (smallPerturbation_zero sdr) = B := by
  cases B
  simp [perturbedTarget, perturbedSource, transferredPerturbation, ofAnticommAddSq,
    perturbationSeries_zero]

theorem basicPerturbationLemma_zero_project (sdr : SpecialDeformationRetract A B) :
    (basicPerturbationLemma sdr (zero A) (smallPerturbation_zero sdr)).project.f =
      sdr.project.f := by
  change sdr.project.f - sdr.project.f ∘ₗ
    perturbationSeries sdr (zero A) (smallPerturbation_zero sdr) ∘ₗ sdr.homotopy = sdr.project.f
  rw [perturbationSeries_zero]
  simp

theorem basicPerturbationLemma_zero_embed (sdr : SpecialDeformationRetract A B) :
    (basicPerturbationLemma sdr (zero A) (smallPerturbation_zero sdr)).embed.f =
      sdr.embed.f := by
  change sdr.embed.f - sdr.homotopy ∘ₗ
    perturbationSeries sdr (zero A) (smallPerturbation_zero sdr) ∘ₗ sdr.embed.f = sdr.embed.f
  rw [perturbationSeries_zero]
  simp

theorem basicPerturbationLemma_zero_homotopy (sdr : SpecialDeformationRetract A B) :
    (basicPerturbationLemma sdr (zero A) (smallPerturbation_zero sdr)).homotopy =
      sdr.homotopy := by
  change sdr.homotopy - sdr.homotopy ∘ₗ
    perturbationSeries sdr (zero A) (smallPerturbation_zero sdr) ∘ₗ sdr.homotopy = sdr.homotopy
  rw [perturbationSeries_zero]
  simp

/-! #### Acyclic and contractible perturbation stability -/

/-- Any complex with a subsingleton underlying module is acyclic. -/
theorem acyclic_of_subsingleton (C : GComplex k) [Subsingleton C.V] : C.Acyclic := by
  refine acyclic_of_cycles_bound fun x _ => ⟨0, Subsingleton.elim _ _⟩

/-- If a special deformation retract has trivial target (`Subsingleton B.V`), then any small
perturbation `perturbedSource A δ` remains contractible with `h'² = 0`. -/
theorem perturbedSource_contractible_of_subsingleton [Subsingleton B.V]
    (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hδ : SmallPerturbation sdr δ) :
    let h' := (basicPerturbationLemma sdr δ hδ).homotopy
    (∀ x, (perturbedSource A δ).d (h' x) + h' ((perturbedSource A δ).d x) = x) ∧
      (∀ x, h' (h' x) = 0) := by
  set p := basicPerturbationLemma sdr δ hδ
  refine ⟨fun x => ?_, p.side_hh⟩
  have h0 : p.project.f x = 0 := @Subsingleton.elim B.V _ _ _
  simpa only [h0, map_zero, sub_zero] using p.contract x

/-- If `sdr : SpecialDeformationRetract A B` has trivial target (`Subsingleton B.V`), then
any small perturbation `perturbedSource A δ` is acyclic. -/
theorem perturbedSource_acyclic_of_subsingleton [Subsingleton B.V]
    (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hδ : SmallPerturbation sdr δ) :
    (perturbedSource A δ).Acyclic := by
  obtain ⟨hcon, _⟩ := perturbedSource_contractible_of_subsingleton sdr δ hδ
  refine acyclic_of_cycles_bound fun x hx => ⟨(basicPerturbationLemma sdr δ hδ).homotopy x, ?_⟩
  simpa only [hx, map_zero, add_zero] using hcon x

/-- A special contracting homotopy (`d h + h d = 1`, `h² = 0`, bidegree `(-1, 0)`) induces a
special deformation retract onto the zero complex `ofModule PUnit`. -/
def specialRetractOfContraction (h : A.V →ₗ[k] A.V)
    (hdeg : ∀ {n q : ℤ} {x : A.V}, x ∈ A.deg n q → h x ∈ A.deg (n - 1) q)
    (hcon : ∀ x, A.d (h x) + h (A.d x) = x)
    (hh : ∀ x, h (h x) = 0) :
    SpecialDeformationRetract A (ofModule (k := k) PUnit) where
  project :=
    { f := 0
      comm := by ext; exact @Subsingleton.elim PUnit _ _ _
      deg_le := fun _ _ _ _ => zero_mem _ }
  embed :=
    { f := 0
      comm := by simp
      deg_le := fun _ _ _ _ => zero_mem _ }
  homotopy := h
  homotopy_deg := hdeg
  project_include _ := @Subsingleton.elim PUnit _ _ _
  contract x := by simpa using hcon x
  side_hh := hh
  side_hi _ := by simp
  side_ph _ := @Subsingleton.elim PUnit _ _ _

/-- **Acyclic perturbation stability**: if `A` admits a special contracting homotopy `h` and
`δ ∘ h` is pointwise locally nilpotent, then `perturbedSource A δ` remains acyclic. -/
theorem perturbedSource_acyclic_of_contraction (h : A.V →ₗ[k] A.V)
    (hdeg : ∀ {n q : ℤ} {x : A.V}, x ∈ A.deg n q → h x ∈ A.deg (n - 1) q)
    (hcon : ∀ x, A.d (h x) + h (A.d x) = x)
    (hh : ∀ x, h (h x) = 0)
    (δ : Perturbation A) (hδ : IsLocallyNilpotent (δ.toLinearMap ∘ₗ h)) :
    (perturbedSource A δ).Acyclic :=
  @perturbedSource_acyclic_of_subsingleton k _ A (ofModule (k := k) PUnit)
    (inferInstanceAs (Subsingleton PUnit))
    (specialRetractOfContraction h hdeg hcon hh) δ hδ

/-! #### Transfer from arbitrary deformation retracts and Gaussian elimination -/

/-- Homological perturbation lemma starting from an arbitrary `DeformationRetract A B`
(without side conditions), via `DeformationRetract.toSpecial`. -/
def perturbationLemmaOfDeformationRetract (r : DeformationRetract A B) (δ : Perturbation A)
    (hδ : SmallPerturbation r.toSpecial δ) :
    SpecialDeformationRetract (perturbedSource A δ)
      (perturbedTarget r.toSpecial δ hδ) :=
  basicPerturbationLemma r.toSpecial δ hδ

/-- When `(δ ∘ h)² = 0`, the perturbation series truncates to two terms: `S = δ - δ h δ`. -/
theorem perturbationSeries_of_sq_zero (sdr : SpecialDeformationRetract A B)
    (δ : Perturbation A) (hδ : SmallPerturbation sdr δ)
    (hsq : (δ.toLinearMap ∘ₗ sdr.homotopy) ^ 2 = 0) :
    perturbationSeries sdr δ hδ =
      δ.toLinearMap - δ.toLinearMap ∘ₗ sdr.homotopy ∘ₗ δ.toLinearMap := by
  refine LinearMap.ext fun x => ?_
  have hn : ((δ.toLinearMap ∘ₗ sdr.homotopy) ^ 2) (δ.toLinearMap x) = 0 := by simp [hsq]
  rw [perturbationSeries_apply_eq_sum sdr δ hδ hn, Finset.sum_range_succ, Finset.sum_range_one]
  simp [sub_eq_add_neg]

private theorem sq_zero_of_hδh (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    (δ.toLinearMap ∘ₗ sdr.homotopy) ^ 2 = 0 := by
  calc (δ.toLinearMap ∘ₗ sdr.homotopy) ^ 2
      = δ.toLinearMap ∘ₗ (sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy) := by
        rw [pow_two]; rfl
    _ = 0 := by rw [hhδh, LinearMap.comp_zero]

/-- **Gaussian elimination** (Bar-Natan–style 2-term reduction): if `h ∘ δ ∘ h = 0`, then
`δ` is automatically a small perturbation and the basic perturbation lemma yields a special
deformation retract with closed-form formulas
`d_B' = d_B + p δ i - p δ h δ i`, `i' = i - h δ i`, `p' = p - p δ h`, `h' = h`. -/
theorem gaussianElimination_small (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    SmallPerturbation sdr δ :=
  IsLocallyNilpotent.of_pow_eq_zero (sq_zero_of_hδh sdr δ hhδh)

/-- The closed-form Gaussian-eliminated special deformation retract when `h ∘ δ ∘ h = 0`. -/
def gaussianElimination (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    SpecialDeformationRetract (perturbedSource A δ)
      (perturbedTarget sdr δ (gaussianElimination_small sdr δ hhδh)) :=
  basicPerturbationLemma sdr δ (gaussianElimination_small sdr δ hhδh)

theorem gaussianElimination_d (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    (perturbedTarget sdr δ (gaussianElimination_small sdr δ hhδh)).d =
      B.d + sdr.project.f ∘ₗ δ.toLinearMap ∘ₗ sdr.embed.f -
        sdr.project.f ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.embed.f := by
  have hS := perturbationSeries_of_sq_zero sdr δ (gaussianElimination_small sdr δ hhδh)
    (sq_zero_of_hδh sdr δ hhδh)
  change B.d + sdr.project.f ∘ₗ perturbationSeries sdr δ _ ∘ₗ sdr.embed.f = _
  rw [hS]
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
  abel

theorem gaussianElimination_embed (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    (gaussianElimination sdr δ hhδh).embed.f =
      sdr.embed.f - sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.embed.f := by
  have hS := perturbationSeries_of_sq_zero sdr δ (gaussianElimination_small sdr δ hhδh)
    (sq_zero_of_hδh sdr δ hhδh)
  change sdr.embed.f - sdr.homotopy ∘ₗ perturbationSeries sdr δ _ ∘ₗ sdr.embed.f = _
  rw [hS]
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
  rw [show sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.embed.f =
      (sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy) ∘ₗ δ.toLinearMap ∘ₗ sdr.embed.f by
      simp only [LinearMap.comp_assoc], hhδh]
  simp

theorem gaussianElimination_project (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    (gaussianElimination sdr δ hhδh).project.f =
      sdr.project.f - sdr.project.f ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy := by
  have hS := perturbationSeries_of_sq_zero sdr δ (gaussianElimination_small sdr δ hhδh)
    (sq_zero_of_hδh sdr δ hhδh)
  change sdr.project.f - sdr.project.f ∘ₗ perturbationSeries sdr δ _ ∘ₗ sdr.homotopy = _
  rw [hS]
  simp only [LinearMap.sub_comp, LinearMap.comp_assoc, hhδh, LinearMap.comp_zero, sub_zero]

theorem gaussianElimination_homotopy (sdr : SpecialDeformationRetract A B) (δ : Perturbation A)
    (hhδh : sdr.homotopy ∘ₗ δ.toLinearMap ∘ₗ sdr.homotopy = 0) :
    (gaussianElimination sdr δ hhδh).homotopy = sdr.homotopy := by
  have hS := perturbationSeries_of_sq_zero sdr δ (gaussianElimination_small sdr δ hhδh)
    (sq_zero_of_hδh sdr δ hhδh)
  change sdr.homotopy - sdr.homotopy ∘ₗ perturbationSeries sdr δ _ ∘ₗ sdr.homotopy = _
  rw [hS]
  simp only [LinearMap.sub_comp, LinearMap.comp_assoc, hhδh, LinearMap.comp_zero, sub_zero]

end Applications

end Perturbation

end ExoticS4.GComplex
