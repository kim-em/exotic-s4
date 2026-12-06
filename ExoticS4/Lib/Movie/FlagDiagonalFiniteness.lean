/-
Finiteness by excision at singular source diagonals (F l.599–601; S8 §5).
-/
module

public import ExoticS4.Lib.Movie.FlagGeneric
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Finiteness on compact configuration cores

The compactness argument allows local finiteness at the removed diagonal.
The boundary estimates control both branch exceptions and singular height
critical points on nearby distinct pairs.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter
open scoped ContDiff Topology

section Compactness

variable {X : Type*} [TopologicalSpace X] {K D C E : Set X}

/-- Local finite intersections throughout a compact core imply global finiteness. -/
theorem finite_of_locally_finite_on_compact (hK : IsCompact K) (hEK : E ⊆ K)
    (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x, (E ∩ U).Finite) : E.Finite :=
  let U (x : K) := Classical.choose (h x x.property)
  let hU (x : K) := Classical.choose_spec (h x x.property)
  match hK.elim_nhds_subcover' (fun x hx => U ⟨x, hx⟩) (fun x hx => (hU ⟨x, hx⟩).1) with
  | ⟨t, ht⟩ =>
      (t.finite_toSet.biUnion (t := fun x => E ∩ U x) fun x _ => (hU x).2).subset
        fun _z hz =>
          let ⟨x, hxt, hx⟩ := mem_iUnion₂.mp (ht (hEK hz))
          mem_iUnion₂.mpr ⟨x, hxt, hz, hx⟩

/-- S8 Theorem 5.1, in a general configuration space. Closedness is only
required off the diagonal. At the diagonal it suffices to prove local
finiteness, allowing both diagonal and off-diagonal events in those charts. -/
theorem finite_of_diagonal_excision (hK : IsCompact K) (hEK : E ⊆ K)
    (hD : IsClosed D) (hC : IsClosed C) (hclosed : E \ D = C ∩ (K \ D))
    (hdiagonal : ∀ x ∈ K ∩ D, ∃ U ∈ 𝓝 x, (E ∩ U).Finite)
    (hisolated : ∀ x ∈ E \ D, ∃ U ∈ 𝓝 x, (E ∩ U).Subsingleton) : E.Finite := by
  classical
  exact finite_of_locally_finite_on_compact hK hEK fun x hx =>
    if hxD : x ∈ D then hdiagonal x ⟨hx, hxD⟩
    else if hxE : x ∈ E then
      let ⟨U, hU, hfin⟩ := hisolated x ⟨hxE, hxD⟩
      ⟨U, hU, hfin.finite⟩
    else
      have hxC : x ∉ C := fun hc =>
        hxE (show x ∈ E \ D from hclosed.symm ▸
          (show x ∈ C ∩ (K \ D) from ⟨hc, hx, hxD⟩)).1
      ⟨Dᶜ ∩ Cᶜ, (hD.isOpen_compl.inter hC.isOpen_compl).mem_nhds ⟨hxD, hxC⟩,
        finite_empty.subset fun _ hy =>
          False.elim (hy.2.2 (show _ ∈ C ∩ (K \ D) from hclosed ▸ ⟨hy.1, hy.2.1⟩).1)⟩

end Compactness

namespace ReducedBranchFlag

/-- The first derivatives used in the reduced Jacobian are smooth germs. -/
theorem smooth_timeDerivative (b : ReducedBranchFlag) :
    ContDiffAt ℝ ∞ (fderiv ℝ b.time) 0 :=
  b.smooth_time.fderiv_right (by simp)

/-- The first derivatives used in the reduced Jacobian are smooth germs. -/
theorem smooth_heightDerivative (b : ReducedBranchFlag) :
    ContDiffAt ℝ ∞ (fderiv ℝ b.height) 0 :=
  b.smooth_height.fderiv_right (by simp)

/-- The reduced Jacobian is smooth across the boundary of the unordered chart. -/
theorem smooth_jacobian (b : ReducedBranchFlag) : ContDiffAt ℝ ∞ b.jacobian 0 :=
  let t := b.smooth_timeDerivative
  let h := b.smooth_heightDerivative
  let read (v : FlagSourcePlane) :=
    ContinuousLinearMap.apply ℝ ℝ v
  ((read (1, 0)).contDiff.contDiffAt.comp 0 t |>.mul
    ((read (0, 1)).contDiff.contDiffAt.comp 0 h)).sub
    (((read (0, 1)).contDiff.contDiffAt.comp 0 t).mul
      ((read (1, 0)).contDiff.contDiffAt.comp 0 h))

/-- A tangent direction to a fixed-time leaf. At MM7 this is a nonzero direction
because the boundary time slope is nonzero. -/
def timeLeafDirection (b : ReducedBranchFlag) (z : FlagSourcePlane) : FlagSourcePlane :=
  (-(fderiv ℝ b.time z (0, 1)), fderiv ℝ b.time z (1, 0))

/-- Candidate branch folds, horizontal branch rays and off-diagonal height
cusps in the resolved chart. The interior equations are intrinsic to the
fixed-time leaf wherever its time differential is nonzero. -/
def diagonalExceptions (b : ReducedBranchFlag) : Set FlagSourcePlane :=
  {z | (z.2 = 0 ∧ (fderiv ℝ b.time z (1, 0) = 0 ∨ b.jacobian z = 0)) ∨
    (0 < z.2 ∧ b.jacobian z = 0 ∧
      fderiv ℝ b.jacobian z (b.timeLeafDirection z) = 0)}

/-- The regular branch conditions B0 exclude branch folds and R2 cusps throughout
a neighborhood of the boundary point (S8 l.134). -/
theorem eventually_notMem_diagonalExceptions_of_regular (b : ReducedBranchFlag)
    (ht : fderiv ℝ b.time 0 (1, 0) ≠ 0) (hj : b.jacobian 0 ≠ 0) :
    ∀ᶠ z in 𝓝 0, z ∉ b.diagonalExceptions :=
  let read := ContinuousLinearMap.apply ℝ ℝ ((1, 0) : FlagSourcePlane)
  let htc := read.continuous.continuousAt.comp b.smooth_timeDerivative.continuousAt
  let ht' := htc.eventually_ne ht
  let hj' := b.smooth_jacobian.continuousAt.eventually_ne hj
  (ht'.and hj').mono fun _ ⟨hs, hJ⟩ h =>
    h.elim (fun hi => hi.2.elim hs hJ) (fun hi => hJ hi.2.1)

private theorem eventually_eq_zero_of_deriv_ne {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (h : deriv f 0 ≠ 0) :
    ∀ᶠ x in 𝓝 0, f x = f 0 → x = 0 :=
  let left := (hf.hasStrictDerivAt_deriv (by simp)).eventually_left_inverse h
  left.mono fun x hx heq => hx.symm.trans ((congrArg _ heq).trans left.self_of_nhds)

private theorem eventually_eq_zero_on_boundary {f : FlagSourcePlane → ℝ}
    (h : ∀ᶠ σ in 𝓝 0, f (σ, 0) = f 0 → σ = 0) :
    ∀ᶠ z in 𝓝 0, z.2 = 0 → f z = f 0 → z = 0 :=
  (continuous_fst.continuousAt.eventually h).mono fun z hz hz₂ heq =>
    have he : z = (z.1, 0) := Prod.ext rfl hz₂
    Prod.ext (hz ((congrArg f he).symm.trans heq)) hz₂

/-- Near a branch fold the Jacobian never vanishes and the boundary time
slope has a unique zero (S8 l.135). -/
theorem eventually_diagonalExceptions_eq_origin_of_fold (b : ReducedBranchFlag)
    (h : b.IsBranchFold) :
    ∀ᶠ z in 𝓝 0, z ∈ b.diagonalExceptions → z = 0 :=
  let slope := fun z : FlagSourcePlane => fderiv ℝ b.time z (1, 0)
  let smoothSlope : ContDiffAt ℝ ∞ slope 0 :=
    (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : FlagSourcePlane)).contDiff.contDiffAt.comp
      0 b.smooth_timeDerivative
  let smoothTrace : ContDiffAt ℝ ∞ (fun σ : ℝ => slope (σ, 0)) 0 :=
    smoothSlope.comp (f := fun σ : ℝ => (σ, 0)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  let isol := eventually_eq_zero_on_boundary (eventually_eq_zero_of_deriv_ne smoothTrace h.2.1)
  (isol.and (b.smooth_jacobian.continuousAt.eventually_ne h.2.2)).mono fun _ ⟨hi, hJ⟩ hz =>
    hz.elim
      (fun hd => (hd.2.elim (fun hs => hi hd.1 (hs.trans h.1.symm)) (fun hj => (hJ hj).elim)))
      (fun hc => (hJ hc.2.1).elim)

/-- The derivative of the boundary restriction is the derivative in the
tangential direction `(1,0)`. -/
theorem deriv_trace_jacobian (b : ReducedBranchFlag) :
    deriv (fun σ : ℝ => b.jacobian (σ, 0)) 0 = fderiv ℝ b.jacobian 0 (1, 0) :=
  ((b.smooth_jacobian.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (f := fun σ : ℝ => (σ, 0)) 0
    ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).deriv

/-- At MM7 the derivative of the reduced Jacobian along a fixed-time leaf
stays nonzero. The boundary has exactly one possible exception, even though
R2 events can approach it through the interior (S8 l.136). -/
theorem eventually_diagonalExceptions_eq_origin_of_horizontal (b : ReducedBranchFlag)
    (h : b.IsHorizontal) :
    ∀ᶠ z in 𝓝 0, z ∈ b.diagonalExceptions → z = 0 :=
  let read (v : FlagSourcePlane) := ContinuousLinearMap.apply ℝ ℝ v
  let contRead (v : FlagSourcePlane) :=
    (read v).continuous.continuousAt.comp b.smooth_timeDerivative.continuousAt
  let smoothTrace : ContDiffAt ℝ ∞ (fun σ : ℝ => b.jacobian (σ, 0)) 0 :=
    b.smooth_jacobian.comp (f := fun σ : ℝ => (σ, 0)) 0 (contDiffAt_id.prodMk contDiffAt_const)
  let isol := eventually_eq_zero_on_boundary
    (eventually_eq_zero_of_deriv_ne smoothTrace (b.deriv_trace_jacobian.symm ▸ h.2.2.1))
  let contLeaf :=
    ((b.smooth_jacobian.fderiv_right (by simp : ∞ + 1 ≤ ∞)).continuousAt.clm_apply
      (((contRead (0, 1)).neg).prodMk (contRead (1, 0)))).eventually_ne h.2.2.2
  ((isol.and ((contRead (1, 0)).eventually_ne h.1)).and contLeaf).mono
    fun _ ⟨⟨hi, hs⟩, hl⟩ hz => hz.elim
      (fun hd => hd.2.elim (fun ht => (hs ht).elim) (fun hJ => hi hd.1 (hJ.trans h.2.1.symm)))
      (fun hc => (hl hc.2.2).elim)

/-- A B0, B1 or B2 chart gives the local subsingleton hypothesis of diagonal
excision for branch folds, horizontal rays and R2 cusps (S8 §5.1). -/
theorem exists_nhds_subsingleton_diagonalExceptions (b : ReducedBranchFlag)
    (h : (fderiv ℝ b.time 0 (1, 0) ≠ 0 ∧ b.jacobian 0 ≠ 0) ∨
      b.IsBranchFold ∨ b.IsHorizontal) :
    ∃ U ∈ 𝓝 0, (b.diagonalExceptions ∩ U).Subsingleton :=
  let rare : ∀ᶠ z in 𝓝 0, z ∈ b.diagonalExceptions → z = 0 :=
    h.elim
      (fun hr => (b.eventually_notMem_diagonalExceptions_of_regular hr.1 hr.2).mono
        fun _ hn hm => (hn hm).elim)
      (fun he => he.elim b.eventually_diagonalExceptions_eq_origin_of_fold
        b.eventually_diagonalExceptions_eq_origin_of_horizontal)
  ⟨{z | z ∈ b.diagonalExceptions → z = 0}, rare,
    fun _ hx _ hy => (hx.2 hx.1).trans (hy.2 hy.1).symm⟩

end ReducedBranchFlag

end ExoticS4.Movie
