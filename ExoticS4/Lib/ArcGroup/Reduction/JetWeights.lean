/-
Fixed-weight stabilization in the Hochschild tensor powers of the first kernel.
-/
module

public import ExoticS4.Lib.ArcGroup.Reduction.KernelRotation
public import ExoticS4.Lib.ArcGroup.Reduction.CochainPullback

/-!
# Jet cutoffs for kernel cochains

A weight w cochain is a finite sum of pure tensors of homogeneous
functions of total weight w. Each entry of such a tensor has weight at
most w. For X Lemma 7.9 (lines 4898–4909), it follows that the weight-w
Hochschild cochains stabilize from the jet retaining degree w onward.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped TensorProduct

namespace ExoticS4.ArcGroup.Reduction

section Tensor

variable {k M P M' P' : Type} [Field k] [CharZero k]
  [AddCommGroup M] [Module k M] [AddCommGroup P] [Module k P]
  [AddCommGroup M'] [Module k M'] [AddCommGroup P'] [Module k P']

omit [CharZero k] in
theorem tmul_mem_rotationWeight (T : Module.End k M) (U : Module.End k P) (i j : ℕ)
    {x : M} {y : P} (hx : x ∈ rotationWeight T i) (hy : y ∈ rotationWeight U j) :
    x ⊗ₜ[k] y ∈ rotationWeight (TensorProduct.map T U) (i + j) := by
  rw [Module.End.mem_eigenspace_iff] at hx hy ⊢
  rw [TensorProduct.map_tmul, hx, hy, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    smul_smul, mul_comm ((2 : k) ^ j), ← pow_add, TensorProduct.smul_tmul']

omit [CharZero k] in
private theorem top_le_of_tmul_weights (T : Module.End k M) (U : Module.End k P)
    (hT : ⨆ i, rotationWeight T i = ⊤) (hU : ⨆ j, rotationWeight U j = ⊤)
    (V : ℕ → Submodule k (M ⊗[k] P))
    (hV : ∀ i j x y, x ∈ rotationWeight T i → y ∈ rotationWeight U j →
      x ⊗ₜ[k] y ∈ V (i + j)) :
    ⊤ ≤ ⨆ w, V w := by
  intro t
  suffices h : t ∈ ⨆ w, V w from fun _ => h
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem hx hy
  | tmul x y =>
    have hx : x ∈ ⨆ i, rotationWeight T i := hT ▸ Submodule.mem_top
    have hy : y ∈ ⨆ j, rotationWeight U j := hU ▸ Submodule.mem_top
    refine Submodule.iSup_induction _ hx (motive := fun x => x ⊗ₜ[k] y ∈ ⨆ w, V w)
      (fun i a ha => ?_) (by simp) (fun a b ha hb => by
        rw [TensorProduct.add_tmul]
        exact add_mem ha hb)
    refine Submodule.iSup_induction _ hy (motive := fun y => a ⊗ₜ[k] y ∈ ⨆ w, V w)
      (fun j b hb => Submodule.mem_iSup_of_mem (i + j) (hV i j a b ha hb)) (by simp)
      (fun a' b' ha' hb' => by rw [TensorProduct.tmul_add]; exact add_mem ha' hb')

omit [CharZero k] in
theorem rotationWeights_tensor_span (T : Module.End k M) (U : Module.End k P)
    (hT : ⨆ i, rotationWeight T i = ⊤) (hU : ⨆ j, rotationWeight U j = ⊤) :
    ⨆ w, rotationWeight (TensorProduct.map T U) w = ⊤ :=
  top_unique (top_le_of_tmul_weights T U hT hU _ (fun i j _ _ =>
    tmul_mem_rotationWeight T U i j))

/-- If the small weights in each factor lie in the image of a map, so do the
small total weights of the tensor powers. -/
theorem rotationWeight_tensor_le_range (T : Module.End k M) (U : Module.End k P)
    (hT : ⨆ i, rotationWeight T i = ⊤) (hU : ⨆ j, rotationWeight U j = ⊤)
    (f : M' →ₗ[k] M) (g : P' →ₗ[k] P) (w : ℕ)
    (hf : ∀ i ≤ w, rotationWeight T i ≤ LinearMap.range f)
    (hg : ∀ j ≤ w, rotationWeight U j ≤ LinearMap.range g) :
    rotationWeight (TensorProduct.map T U) w ≤ LinearMap.range (TensorProduct.map f g) := by
  let Q := LinearMap.range (TensorProduct.map f g)
  let V (i : ℕ) := if i ≤ w then rotationWeight (TensorProduct.map T U) i ⊓ Q
    else rotationWeight (TensorProduct.map T U) i
  have hV (i) : V i ≤ rotationWeight (TensorProduct.map T U) i := by
    by_cases hi : i ≤ w <;> simp [V, hi, inf_le_left]
  have hspan : ⨆ i, V i = ⊤ := by
    apply top_unique (top_le_of_tmul_weights T U hT hU V ?_)
    intro i j x y hx hy
    have ht := tmul_mem_rotationWeight T U i j hx hy
    by_cases hij : i + j ≤ w
    · obtain ⟨a, rfl⟩ := hf i (by omega) hx
      obtain ⟨b, rfl⟩ := hg j (by omega) hy
      simpa only [V, ite_eq_left hij, Submodule.mem_inf, ht, true_and] using
        (show f a ⊗ₜ[k] g b ∈ Q from ⟨a ⊗ₜ[k] b, TensorProduct.map_tmul _ _ _ _⟩)
    · simpa only [V, ite_eq_right hij] using ht
  rw [rotationWeight_eq_of_spanning _ V hV hspan]
  simp [V, Q, inf_le_right]

end Tensor

section Kernel

variable (k H : Type) [Field k] [CommRing H] [HopfAlgebra k H]

open Comodule.Cohomology

local notation "K" => arcKernelHopfAlgebra k H

theorem kernelCoefficient_mem_rotationWeight (i : ℕ) (h : H) :
    kernelCoefficient k H i h ∈ rotationWeight (kernelRescale k H 2).toLinearMap i :=
  Module.End.mem_eigenspace_iff.mpr (kernelRescale_kernelCoefficient k H 2 i h)

/-- Every regular kernel function is a finite sum of rotation eigenvectors. -/
theorem kernelRotationWeights_span :
    ⨆ i, rotationWeight (kernelRescale k H 2).toLinearMap i = ⊤ := by
  rw [eq_top_iff, ← Algebra.top_toSubmodule, ← adjoin_kernelCoefficient k H,
    Algebra.adjoin_eq_span, Submodule.span_le]
  intro x hx
  suffices ∃ i, x ∈ rotationWeight (kernelRescale k H 2).toLinearMap i by
    obtain ⟨i, hi⟩ := this
    exact Submodule.mem_iSup_of_mem i hi
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨⟨i, h⟩, rfl⟩ := hx
    exact ⟨i, kernelCoefficient_mem_rotationWeight k H i h⟩
  | one => exact ⟨0, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    exact ⟨i + j, mul_mem_rotationWeight (kernelRescale k H 2).toAlgHom hi hj⟩

variable [CharZero k]

theorem kernelRotationWeight_le_jetRange [Algebra.FormallySmooth k H] (w N : ℕ) (h : w ≤ N) :
    rotationWeight (kernelRescale k H 2).toLinearMap w ≤
      LinearMap.range (kernelJetPullback k H N).toLinearMap :=
  rotationWeight_le_of_generators (kernelRescale k H 2).toAlgHom
    (fun p : ℕ × H => kernelCoefficient k H p.1 p.2) Prod.fst
    (fun p => kernelCoefficient_mem_rotationWeight k H p.1 p.2) (adjoin_kernelCoefficient k H)
    (kernelJetPullback k H N).toAlgHom.range w
    (fun p hp => kernelCoefficient_mem_jetRange k H N p.1 (hp.trans h) p.2)

omit [CharZero k] in
/-- Every trivial-coefficient kernel cochain has finite rotation support. -/
theorem kernelCochainRotationWeights_span (n : ℕ) :
    ⨆ i, rotationWeight (trivialCochainsMap (kernelRescale k H 2) n) i = ⊤ := by
  induction n with
  | zero =>
    exact top_unique (fun x _ => Submodule.mem_iSup_of_mem 0
      (Module.End.mem_eigenspace_iff.mpr (by simp)))
  | succ n ih => exact rotationWeights_tensor_span _ _ ih (kernelRotationWeights_span k H)

/-- Stabilization from the finite kernel retaining all coefficients through weight w. -/
theorem kernelCochainRotationWeight_le_jetRange [Algebra.FormallySmooth k H]
    (N n w : ℕ) (hw : w ≤ N) :
    rotationWeight (trivialCochainsMap (kernelRescale k H 2) n) w ≤
      LinearMap.range (trivialCochainsMap (kernelJetPullback k H N) n) := by
  induction n generalizing w with
  | zero => exact fun x _ => ⟨x, rfl⟩
  | succ n ih =>
    exact rotationWeight_tensor_le_range
      (trivialCochainsMap (kernelRescale k H 2) n) (kernelRescale k H 2).toLinearMap
      (kernelCochainRotationWeights_span k H n) (kernelRotationWeights_span k H)
      (trivialCochainsMap (kernelJetPullback k H N) n) (kernelJetPullback k H N).toLinearMap w
      (fun i hi => ih i (hi.trans hw))
      (fun j hj => kernelRotationWeight_le_jetRange k H j N (hj.trans hw))

omit [CharZero k] in
open Unipotent in
/-- The finite-stage subspaces form an increasing sequence inside the arc cochains. -/
theorem kernelJetCochainRange_monotone (n : ℕ) :
    Monotone (fun N => LinearMap.range (trivialCochainsMap (kernelJetPullback k H N) n)) := by
  apply monotone_nat_of_le_succ
  intro N
  rintro x ⟨a, rfl⟩
  refine ⟨trivialCochainsMap (jetKernelTruncation k H N) n a, ?_⟩
  rw [← LinearMap.comp_apply, ← trivialCochainsMap_comp, kernelJetPullback_comp_truncation]

/-- A regular cochain pulls back from a single finite jet level. Along with
injectivity and compatibility of the maps, this realizes the cochain complex
as the filtered union of its finite stages. -/
theorem kernelCochain_exists_jetLift [Algebra.FormallySmooth k H]
    (n : ℕ) (x : TauCeti.Comodule.hochschildCochains k K k n) :
    ∃ N, x ∈ LinearMap.range (trivialCochainsMap (kernelJetPullback k H N) n) := by
  apply (Submodule.mem_iSup_of_directed _
    (kernelJetCochainRange_monotone k H n).directed_le).mp
  have h : ⨆ N, LinearMap.range (trivialCochainsMap (kernelJetPullback k H N) n) = ⊤ := by
    rw [eq_top_iff, ← kernelCochainRotationWeights_span k H n]
    exact iSup_le fun w => (kernelCochainRotationWeight_le_jetRange k H w n w le_rfl).trans
      (le_iSup (fun N => LinearMap.range (trivialCochainsMap (kernelJetPullback k H N) n)) w)
  rw [h]
  exact Submodule.mem_top

end Kernel

end ExoticS4.ArcGroup.Reduction
