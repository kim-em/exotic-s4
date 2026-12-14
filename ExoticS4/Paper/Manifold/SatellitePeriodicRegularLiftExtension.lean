import ExoticS4.Paper.Manifold.SatelliteNontriangularLiftSmoothing
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Periodic regular lifts extending an angular subinterval

The bar marking by annuli and attaching pairs of pants and the outer-cuff
gluing in Paper X (§2.2, lines 652–656 and §2.4, lines 864–874) motivate
these lifted collar coordinates.
A smooth angular cutoff multiplies the displacement from the identity.
Periodizing the resulting displacement preserves the positive central
normal derivative and leaves an identity neighborhood of each integer
angle.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace ExoticS4.KnotBar.SignedDepth

private abbrev P := ℝ × ℝ
private abbrev normal : P := (0, 1)

private theorem fract_not_mem_of_near_int {a b x : ℝ} (ha : 0 < a) (hb : b < 1)
    (hab : a < b) (n : ℤ) (hx : |x - n| < min a (1 - b)) :
    Int.fract x ∉ Ioo a b := by
  let y := x - (n : ℝ)
  have he : x = y + n := by dsimp [y]; ring
  have hx' : |y| < min a (1 - b) := hx
  have hy₀ : b - 1 < y := by
    have := (abs_lt.mp hx').1
    have h := min_le_right a (1 - b)
    linarith
  have hy₁ : y < a := (abs_lt.mp hx').2.trans_le (min_le_left _ _)
  rw [he, Int.fract_add_intCast]
  by_cases hy : 0 ≤ y
  · rw [Int.fract_eq_self.mpr ⟨hy, hy₁.trans (hab.trans hb)⟩]
    exact fun h ↦ (not_lt_of_ge hy₁.le) h.1
  · have hf : ⌊y⌋ = -1 := by
      rw [Int.floor_eq_iff]
      constructor <;> push_cast <;> linarith
    have hf' : Int.fract y = y + 1 := by rw [Int.fract, hf]; push_cast; ring
    rw [hf']
    exact fun h ↦ (not_lt_of_ge (by linarith : b ≤ y + 1)) h.2

private def displacement (φ : ℝ → ℝ) (T : P → P) (p : P) : P :=
  φ p.1 • (T p - p)

private theorem displacement_smooth {a b : ℝ} {S : Set ℝ} {φ : ℝ → ℝ} {T : P → P}
    (hS : IsOpen S) (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ Ioo a b)
    (hT : ContDiffOn ℝ ∞ T (Ioo a b ×ˢ S)) :
    ContDiffOn ℝ ∞ (displacement φ T) (Prod.snd ⁻¹' S) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  by_cases h : p.1 ∈ Ioo a b
  · have hc : ContDiffAt ℝ ∞ T p :=
      hT.contDiffAt ((isOpen_Ioo.prod hS).mem_nhds ⟨h, hp⟩)
    exact (hφ.contDiffAt.comp p contDiff_fst.contDiffAt).smul (hc.sub contDiffAt_id)
  · have hnot : p.1 ∉ tsupport φ := fun hmem ↦ h (hsupp hmem)
    have hO : IsOpen ((Prod.fst : P → ℝ) ⁻¹' (tsupport φ)ᶜ) :=
      isClosed_closure.isOpen_compl.preimage continuous_fst
    apply (contDiffAt_const (c := (0 : P))).congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hnot] with q hq
    have hz : φ q.1 = 0 := image_eq_zero_of_notMem_tsupport hq
    simp [displacement, hz]

private def periodicDisplacement (D : P → P) (p : P) : P :=
  D (Int.fract p.1, p.2)

private theorem periodicDisplacement_smooth {a b : ℝ} {S : Set ℝ} {D : P → P}
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hS : IsOpen S)
    (hD : ContDiffOn ℝ ∞ D (Prod.snd ⁻¹' S))
    (hzero : ∀ p : P, p.1 ∉ Ioo a b → D p = 0) :
    ContDiffOn ℝ ∞ (periodicDisplacement D) (Prod.snd ⁻¹' S) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  let n : ℤ := ⌊p.1⌋
  by_cases he : p.1 = (n : ℝ)
  · have hO : IsOpen {q : P | |q.1 - n| < min a (1 - b)} :=
      isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const
    have hm : p ∈ {q : P | |q.1 - n| < min a (1 - b)} := by
      change |p.1 - n| < min a (1 - b)
      rw [he, sub_self, abs_zero]
      exact lt_min ha (sub_pos.mpr hb)
    apply (contDiffAt_const (c := (0 : P))).congr_of_eventuallyEq
    filter_upwards [hO.mem_nhds hm] with q hq
    exact hzero _ (fract_not_mem_of_near_int ha hb hab n hq)
  · have hn : p.1 ∈ Ioo (n : ℝ) (n + 1) :=
      ⟨lt_of_le_of_ne (Int.floor_le _) (Ne.symm he), Int.lt_floor_add_one _⟩
    let A (q : P) : P := (q.1 - n, q.2)
    have hA : ContDiff ℝ ∞ A := by dsimp [A]; fun_prop
    have hDA : ContDiffAt ℝ ∞ D (A p) :=
      hD.contDiffAt ((hS.preimage continuous_snd).mem_nhds (show (A p).2 ∈ S from hp))
    apply (hDA.comp p hA.contDiffAt).congr_of_eventuallyEq
    have hO : IsOpen ((Prod.fst : P → ℝ) ⁻¹' Ioo (n : ℝ) (n + 1)) :=
      isOpen_Ioo.preimage continuous_fst
    filter_upwards [hO.mem_nhds hn] with q hq
    have hf : ⌊q.1⌋ = n := Int.floor_eq_iff.mpr ⟨hq.1.le, hq.2⟩
    simp [periodicDisplacement, A, Int.fract, hf]

private def extendLift (φ : ℝ → ℝ) (T : P → P) (p : P) : P :=
  p + periodicDisplacement (displacement φ T) p

private theorem extendLift_normal_pos {a b : ℝ} {φ : ℝ → ℝ} {T : P → P}
    (hlower : ∀ x, 0 ≤ φ x) (hupper : ∀ x, φ x ≤ 1) (hzero : ∀ x ∉ Ioo a b, φ x = 0)
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ T (x, 0))
    (hn : ∀ x ∈ Ioo a b, 0 < ((fderiv ℝ T (x, 0)) normal).2)
    (x : ℝ) (he : DifferentiableAt ℝ (extendLift φ T) (x, 0)) :
    0 < ((fderiv ℝ (extendLift φ T) (x, 0)) normal).2 := by
  let y := Int.fract x
  have hline (z : ℝ) : HasDerivAt (fun t : ℝ ↦ (z, t)) normal 0 :=
    (hasDerivAt_const (0 : ℝ) z).prodMk (hasDerivAt_id 0)
  have hcomp := he.hasFDerivAt.comp_hasDerivAt 0 (hline x)
  by_cases hy : y ∈ Ioo a b
  · let A := fderiv ℝ T (y, 0)
    have hT := (hd y hy).hasFDerivAt.comp_hasDerivAt 0 (hline y)
    have hsum : HasDerivAt (fun t : ℝ ↦ extendLift φ T (x, t))
        (normal + φ y • (A normal - normal)) 0 :=
      (hline x).add ((hT.sub (hline y)).const_smul (φ y))
    have hEq := congrArg Prod.snd (hcomp.unique hsum)
    change ((fderiv ℝ (extendLift φ T) (x, 0)) normal).2 =
      1 + φ y * ((A normal).2 - 1) at hEq
    rw [hEq, show 1 + φ y * ((A normal).2 - 1) = (1 - φ y) + φ y * (A normal).2 by ring]
    by_cases hz : φ y = 0
    · simp [hz]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (hupper y))
        (mul_pos (lt_of_le_of_ne (hlower y) (Ne.symm hz)) (hn y hy))
  · have hsum : HasDerivAt (fun t : ℝ ↦ extendLift φ T (x, t)) normal 0 := by
      apply (hline x).congr_of_eventuallyEq
      exact Eventually.of_forall fun t ↦ by
        simp [extendLift, periodicDisplacement, displacement, hzero y hy, y]
    rw [hcomp.unique hsum]
    norm_num [normal]

/-- Given `0 < a < c ≤ d < b < 1`, an open depth set `S ⊆ ℝ` containing `0`, and a map `T`
smooth on `(a, b) × S` that fixes `(x, 0)` and has positive normal derivative at `(x, 0)` for
every `x ∈ (a, b)`, there exists a regular lift `F` on `S` agreeing with `T` on `[c, d] × S` and
equal to the identity whenever `Int.fract x ∉ (a, b)` (in particular when
`|x - n| < min a (1 - b)` for an integer `n`). This is a local coordinate construction for a
supplied collar lift motivated by Paper X (§2.2, lines 652–656, and §2.4, lines 864–874). -/
theorem exists_regularLift_extension {a b c d : ℝ} (ha : 0 < a) (hac : a < c)
    (hcd : c ≤ d) (hdb : d < b) (hb : b < 1)
    {S : Set ℝ} (hS : IsOpen S) (h₀ : (0 : ℝ) ∈ S) {T : P → P}
    (hT : ContDiffOn ℝ ∞ T (Ioo a b ×ˢ S))
    (hcenter : ∀ x ∈ Ioo a b, T (x, 0) = (x, 0))
    (hnormal : ∀ x ∈ Ioo a b, 0 < ((fderiv ℝ T (x, 0)) normal).2) :
    ∃ F : P → P, RegularLift S F ∧
      (∀ x ∈ Icc c d, ∀ t ∈ S, F (x, t) = T (x, t)) ∧
      (∀ x t, Int.fract x ∉ Ioo a b → F (x, t) = (x, t)) ∧
      ∀ (n : ℤ) (x t : ℝ), |x - n| < min a (1 - b) → F (x, t) = (x, t) := by
  have hrel : a < b := hac.trans_le (hcd.trans hdb.le)
  obtain ⟨φ, hφ, _, hsupp, hl, hu, _⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo hac hcd hdb
  have hlower (x : ℝ) : 0 ≤ φ x := by
    apply le_trans _ (hl x)
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hupper (x : ℝ) : φ x ≤ 1 := by
    apply (hu x).trans
    exact indicator_le_self' (fun _ _ ↦ zero_le_one) x
  have hzero (x : ℝ) (hx : x ∉ Ioo a b) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hsupp h))
  have hone (x : ℝ) (hx : x ∈ Icc c d) : φ x = 1 := by
    apply le_antisymm (hupper x)
    simpa [indicator_of_mem hx] using hl x
  let F := extendLift φ T
  have hF : ContDiffOn ℝ ∞ F (Prod.snd ⁻¹' S) := contDiffOn_id.add
    (periodicDisplacement_smooth ha hrel hb hS (displacement_smooth hS hφ hsupp hT)
      fun p hp ↦ by simp [displacement, hzero _ hp])
  have hid (x t : ℝ) (hx : Int.fract x ∉ Ioo a b) : F (x, t) = (x, t) := by
    simp [F, extendLift, periodicDisplacement, displacement, hzero _ hx]
  refine ⟨F, ⟨hF, ?_, ?_, ?_⟩, ?_, hid, fun n x t hx ↦
    hid x t (fract_not_mem_of_near_int ha hb hrel n hx)⟩
  · intro x t _
    change (x + 1, t) + displacement φ T (Int.fract (x + 1), t) =
      ((x, t) + displacement φ T (Int.fract x, t)) + (1, 0)
    rw [Int.fract_add_one]
    have h : (x + 1, t) = ((x, t) : P) + (1, 0) := by simp
    rw [h, add_right_comm]
  · intro x
    by_cases hx : Int.fract x ∈ Ioo a b
    · simp [F, extendLift, periodicDisplacement, displacement, hcenter _ hx]
    · exact hid x 0 hx
  · intro x
    refine extendLift_normal_pos hlower hupper hzero ?_ hnormal x ?_
    · intro y hy
      exact (hT.contDiffAt ((isOpen_Ioo.prod hS).mem_nhds ⟨hy, h₀⟩)).differentiableAt (by simp)
    · exact (hF.contDiffAt ((hS.preimage continuous_snd).mem_nhds
        (show (x, (0 : ℝ)) ∈ Prod.snd ⁻¹' S from h₀))).differentiableAt (by simp)
  · intro x hx t _
    have hf : Int.fract x = x :=
      Int.fract_eq_self.mpr ⟨(ha.trans hac).le.trans hx.1, hx.2.trans_lt (hdb.trans hb)⟩
    simp [F, extendLift, periodicDisplacement, displacement, hf, hone _ hx, add_sub_cancel]

end ExoticS4.KnotBar.SignedDepth
