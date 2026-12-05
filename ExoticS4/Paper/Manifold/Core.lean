/-
The open bundle piece `O°` of paper X, Section 2.1, as the complement of three curves in `ℂ²`.
-/
module

public import Mathlib
public import ExoticS4.Lib.Topology.Manifold4

/-!
# The bundle piece `O` (paper X, Section 2.1)

Paper X (l.467-523) starts from the bundle of four-holed spheres `F` over a pair of pants whose
monodromy is the positive half-twist `σ₁` of the holes `p, q` around the base loop `B` and the
positive full twist `σ₂²` of the holes `q, y` around the base loop `C`. It then attaches
`(S¹ × D²) × I` along the corner torus between seams `0` and `7`, with meridian `x₇ + 2 x₀`, to
obtain the four-manifold `O`.

We work with the interior `O°`, an open four-manifold, and model both steps by complex curves.

## The bundle

`bundleSet = {(z, w) ∈ ℂ² | w ≠ 0, w ≠ 1, z² ≠ w, z ≠ 1}`.

The projection to `w` has base `ℂ ∖ {0, 1}`, an open pair of pants, with ends `B` at `w = 0`,
`C` at `w = 1` and `A` at `w = ∞`. The fiber over `w` is `ℂ ∖ {√w, -√w, 1}`, an open four-holed
sphere with holes `p, q = ∓√w`, `y = 1` and the outer hole `z = ∞` (`bundleSet_fiber`). As `w`
runs counterclockwise around `0` the two roots `±√w` exchange by a counterclockwise half-turn
about `0`; this is the positive half-twist of `p, q`. As `w` runs counterclockwise around `1` the
root `√w` runs once counterclockwise around `y = 1`; this is the positive full twist of `q, y`.
At the base point `w = 1/2` the three holes lie on the real axis in the order `p < q < y`
(X l.468), the half-twist disk is a disk about `0` not containing `y`, and the full-twist disk is
a disk about `1` not containing `p`.

In a normal crossing compactification the eight seams of X l.493-523 are the boundaries of
tubular neighbourhoods of the curves at infinity, and the regular fiber `xᵢ` is the positive
meridian of curve `i`: seam `0` is the parabola `z² = w`, seam `1` the line `z = 1`, seam `2` the
line `z = ∞`, seam `3` the line `w = ∞`, seams `4` and `6` the line `w = 0` and the exceptional
curve of the tangency of the parabola with it, seams `5` and `7` the line `w = 1` and the
exceptional curve of the triple point `(1, 1)`. The eleven slots are the crossing points.

## The corner filling

At the crossing of the parabola with the exceptional curve `E` of the blow-up at `(1, 1)` take
local coordinates `u = (w - z²)/(z - 1)`, vanishing on the parabola, and `v = z - 1`, vanishing
on `E`. Attaching `(S¹ × D²) × I` with meridian `x₇ + 2 x₀` adds the open orbit of the toric
divisor on which `u` vanishes to order two and `v` to order one. In the chart
`u = α² β`, `v = α`, that is

`α = z - 1`, `β = (w - z²)/(z - 1)³`,

this divisor is `{α = 0, β ≠ 0}`. The coordinates `(α, β)` are global on `bundleSet`
(`cornerChart`), and

`coreSet = {(α, β) ∈ ℂ² | β ≠ 0, (1 + α)² + β α³ ≠ 0, 2 + α + β α² ≠ 0}`

is the union of the image of `bundleSet` (the part `α ≠ 0`) with the divisor `{α = 0, β ≠ 0}`
(`coreSet_eq`). So `O°` is the complement in `ℂ²` of the three curves `β = 0` (the parabola,
seam `0`), `(1 + α)² + β α³ = 0` (the line `w = 0`, seam `4`) and `2 + α + β α² = 0` (the line
`w = 1`, seam `5`). Their meridians `x₀ = x`, `x₄ = b`, `x₅` freely generate `H₁`, in agreement
with Table 1 (X l.580-595), where `H₁(O) = ℤ⟨x, y, b⟩` and `x₅ = -3x - y`.

## Main declarations

* `ExoticS4.KnotBar.bundleSet`, `ExoticS4.KnotBar.coreSet`: the two open subsets of `ℂ²`.
* `ExoticS4.KnotBar.cornerChart`: the diffeomorphism from `coreSet ∖ {α = 0}` to `bundleSet`.
* `ExoticS4.KnotBar.Core`: the open four-manifold `O°`, an open subset of `ℝ⁴`.

That this model has the monodromy of the paper is not a Lean statement here. It is certified
later by the relations (2.4)-(2.5) for explicit loops (see `STATUS.md` in this directory).
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

/-- The four-holed sphere bundle over a pair of pants, in coordinates `(z, w)`: the fiber
coordinate `z` avoids the holes `±√w` and `1`, the base coordinate `w` avoids `0` and `1`
(X l.467-475). -/
def bundleSet : Set (ℂ × ℂ) := {p | p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ p.1 ^ 2 ≠ p.2 ∧ p.1 ≠ 1}

/-- The interior of the four-manifold `O` (X l.513-523) in coordinates `(α, β)`: the complement
of three curves in `ℂ²`. -/
def coreSet : Set (ℂ × ℂ) :=
  {p | p.2 ≠ 0 ∧ (1 + p.1) ^ 2 + p.2 * p.1 ^ 3 ≠ 0 ∧ 2 + p.1 + p.2 * p.1 ^ 2 ≠ 0}

theorem isOpen_bundleSet : IsOpen bundleSet := by
  unfold bundleSet
  simp only [ofPred_and]
  exact ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
    ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
      ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
        (isOpen_ne_fun (by fun_prop) (by fun_prop)))))

theorem isOpen_coreSet : IsOpen coreSet := by
  unfold coreSet
  simp only [ofPred_and]
  exact ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
    ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
      (isOpen_ne_fun (by fun_prop) (by fun_prop))))

/-- The base of the bundle is the pair of pants `ℂ ∖ {0, 1}`. -/
theorem snd_image_bundleSet : Prod.snd '' bundleSet = {w : ℂ | w ≠ 0 ∧ w ≠ 1} := by
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp.1, hp.2.1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨(0, w), ⟨h0, h1, ?_, by simp⟩, rfl⟩
    simpa using h0.symm

/-- The fiber of the bundle over `w` is the complement of the holes `p, q` (the square roots of
`w`) and `y = 1` (X l.467-468). -/
theorem bundleSet_fiber {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) :
    {z : ℂ | (z, w) ∈ bundleSet} = {z | z ^ 2 ≠ w ∧ z ≠ 1} := by
  ext z
  simp [bundleSet, h0, h1]

/-- The coordinate change `(α, β) ↦ (z, w) = (1 + α, (1 + α)² + β α³)`. -/
def cornerMap (p : ℂ × ℂ) : ℂ × ℂ := (1 + p.1, (1 + p.1) ^ 2 + p.2 * p.1 ^ 3)

/-- The coordinate change `(z, w) ↦ (α, β) = (z - 1, (w - z²)/(z - 1)³)`. -/
noncomputable def cornerInv (q : ℂ × ℂ) : ℂ × ℂ := (q.1 - 1, (q.2 - q.1 ^ 2) / (q.1 - 1) ^ 3)

theorem cornerInv_cornerMap {p : ℂ × ℂ} (h : p.1 ≠ 0) : cornerInv (cornerMap p) = p := by
  ext
  · simp [cornerInv, cornerMap]
  · have e : 1 + p.1 - 1 = p.1 := by ring
    simp only [cornerInv, cornerMap, e]
    field_simp
    ring

theorem cornerMap_cornerInv {q : ℂ × ℂ} (h : q.1 ≠ 1) : cornerMap (cornerInv q) = q := by
  have h' : q.1 - 1 ≠ 0 := sub_ne_zero.2 h
  ext
  · simp [cornerInv, cornerMap]
  · simp only [cornerInv, cornerMap]
    field_simp
    ring

/-- In the coordinates `(α, β)` the bundle is the part `α ≠ 0` of `coreSet`. -/
theorem cornerMap_mem_bundleSet_iff {p : ℂ × ℂ} :
    cornerMap p ∈ bundleSet ↔ p ∈ coreSet ∧ p.1 ≠ 0 := by
  have e1 : (1 + p.1) ^ 2 + p.2 * p.1 ^ 3 - 1 = p.1 * (2 + p.1 + p.2 * p.1 ^ 2) := by ring
  simp only [bundleSet, coreSet, cornerMap, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    have hα : p.1 ≠ 0 := by simpa using h3
    refine ⟨⟨?_, h0, ?_⟩, hα⟩
    · rintro hβ
      exact h2 (by simp [hβ])
    · intro h
      exact h1 (by linear_combination p.1 * h)
  · rintro ⟨⟨hβ, h0, h1⟩, hα⟩
    refine ⟨h0, ?_, ?_, by simpa using hα⟩
    · intro h
      have : p.1 * (2 + p.1 + p.2 * p.1 ^ 2) = 0 := by linear_combination h
      rcases mul_eq_zero.1 this with h | h
      · exact hα h
      · exact h1 h
    · intro h
      have : p.2 * p.1 ^ 3 = 0 := by linear_combination -h
      rcases mul_eq_zero.1 this with h | h
      · exact hβ h
      · exact hα (pow_eq_zero_iff (by norm_num) |>.1 h)

theorem cornerInv_mem_coreSet {q : ℂ × ℂ} (hq : q ∈ bundleSet) :
    cornerInv q ∈ coreSet ∧ (cornerInv q).1 ≠ 0 := by
  rw [← cornerMap_mem_bundleSet_iff, cornerMap_cornerInv hq.2.2.2]
  exact hq

/-- The divisor added by the corner filling (X l.513-518): `{α = 0, β ≠ 0}`, a punctured plane. -/
def cornerDivisor : Set (ℂ × ℂ) := {p | p.1 = 0 ∧ p.2 ≠ 0}

theorem cornerDivisor_subset_coreSet : cornerDivisor ⊆ coreSet := by
  rintro ⟨a, b⟩ ⟨rfl, hb⟩
  exact ⟨hb, by simp, by simp⟩

/-- `O°` is the bundle together with the divisor of the corner filling. -/
theorem coreSet_eq : coreSet = cornerInv '' bundleSet ∪ cornerDivisor := by
  ext p
  constructor
  · intro hp
    by_cases hα : p.1 = 0
    · exact .inr ⟨hα, hp.1⟩
    · exact .inl ⟨cornerMap p, cornerMap_mem_bundleSet_iff.2 ⟨hp, hα⟩, cornerInv_cornerMap hα⟩
  · rintro (⟨q, hq, rfl⟩ | hp)
    · exact (cornerInv_mem_coreSet hq).1
    · exact cornerDivisor_subset_coreSet hp

theorem cornerInv_image_bundleSet_disjoint :
    Disjoint (cornerInv '' bundleSet) cornerDivisor := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, hq, rfl⟩ ⟨h, -⟩
  exact (cornerInv_mem_coreSet hq).2 h

theorem contDiffOn_cornerInv : ContDiffOn ℝ ∞ cornerInv bundleSet := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ q.1 - 1) bundleSet :=
    (contDiff_fst.sub contDiff_const).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ q.2 - q.1 ^ 2) bundleSet :=
    (contDiff_snd.sub (contDiff_fst.pow 2)).contDiffOn
  have h3 : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ ↦ ((q.1 - 1) ^ 3)⁻¹) bundleSet :=
    (h1.pow 3).inv fun q hq ↦ pow_ne_zero 3 (sub_ne_zero.2 hq.2.2.2)
  exact h1.prodMk (h2.mul h3)

theorem contDiff_cornerMap : ContDiff ℝ ∞ cornerMap :=
  (contDiff_const.add contDiff_fst).prodMk
    (((contDiff_const.add contDiff_fst).pow 2).add (contDiff_snd.mul (contDiff_fst.pow 3)))

/-! ### The three curves removed from `ℂ²`

`O°` is the complement of `curve0` (the parabola, seam `0`), `curve4` (the line `w = 0`, seam
`4`) and `curve5` (the line `w = 1`, seam `5`). Seam `0` meets seam `5` transversally in one
point (slot `0|5`), is tangent to seam `4` in one point (resolved by seam `6`, slots `0|6` and
`4|6`), and seams `4` and `5` do not meet in this chart (their slots with seams `1`, `2` are at
infinity). Compare the leg labels of Table 1 (X l.580-595). -/

/-- The parabola `z² = w` in the coordinates `(α, β)`. -/
def curve0 : Set (ℂ × ℂ) := {p | p.2 = 0}

/-- The line `w = 0` in the coordinates `(α, β)`. -/
def curve4 : Set (ℂ × ℂ) := {p | (1 + p.1) ^ 2 + p.2 * p.1 ^ 3 = 0}

/-- The line `w = 1` in the coordinates `(α, β)`. -/
def curve5 : Set (ℂ × ℂ) := {p | 2 + p.1 + p.2 * p.1 ^ 2 = 0}

theorem coreSet_eq_compl : coreSet = (curve0 ∪ curve4 ∪ curve5)ᶜ := by
  ext p
  simp [coreSet, curve0, curve4, curve5, and_assoc]

theorem curve0_inter_curve4 : curve0 ∩ curve4 = {(-1, 0)} := by
  ext ⟨a, b⟩
  simp only [curve0, curve4, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    have : (1 + a) ^ 2 = 0 := by simpa using h
    exact ⟨by linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 this, rfl⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem curve0_inter_curve5 : curve0 ∩ curve5 = {(-2, 0)} := by
  ext ⟨a, b⟩
  simp only [curve0, curve5, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨by linear_combination h, rfl⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

theorem curve4_inter_curve5 : curve4 ∩ curve5 = ∅ := by
  ext ⟨a, b⟩
  simp only [curve4, curve5, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro h4 h5
  have : (1 : ℂ) = 0 := by linear_combination h4 - a * h5
  exact one_ne_zero this

/-- The coordinates `(α, β)` on the bundle, as an open partial homeomorphism of `ℂ²` from
`coreSet ∖ {α = 0}` onto `bundleSet`. -/
noncomputable def cornerChart : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun := cornerMap
  invFun := cornerInv
  source := coreSet ∩ {p | p.1 ≠ 0}
  target := bundleSet
  map_source' _ hp := cornerMap_mem_bundleSet_iff.2 hp
  map_target' _ hq := cornerInv_mem_coreSet hq
  left_inv' _ hp := cornerInv_cornerMap hp.2
  right_inv' _ hq := cornerMap_cornerInv hq.2.2.2
  open_source := isOpen_coreSet.inter (isOpen_ne_fun continuous_fst continuous_const)
  open_target := isOpen_bundleSet
  continuousOn_toFun := contDiff_cornerMap.continuous.continuousOn
  continuousOn_invFun := contDiffOn_cornerInv.continuousOn

/-- The identification of `ℝ⁴` with `ℂ²`. -/
noncomputable def toC2 : E4 ≃L[ℝ] ℂ × ℂ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- **The open four-manifold `O°`** (X l.513-523): the complement of three complex curves, as an
open subset of `ℝ⁴`. As such it is a smooth four-manifold without boundary. -/
noncomputable def Core : TopologicalSpace.Opens E4 :=
  ⟨toC2 ⁻¹' coreSet, isOpen_coreSet.preimage toC2.continuous⟩

/-- The four-holed sphere bundle over the pair of pants, as an open subset of `ℝ⁴`. -/
noncomputable def Bundle : TopologicalSpace.Opens E4 :=
  ⟨toC2 ⁻¹' bundleSet, isOpen_bundleSet.preimage toC2.continuous⟩

example : IsManifold (𝓡 4) ∞ Core := inferInstance

end ExoticS4.KnotBar
