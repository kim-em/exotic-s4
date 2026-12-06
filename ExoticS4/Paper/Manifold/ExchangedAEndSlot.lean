/-
The exchanged-hole slot over A in the filled seam 0 coordinates.
-/
module

public import ExoticS4.Paper.Manifold.SeamZeroFilling
public import ExoticS4.Paper.Manifold.FixedHoleSlots
public import ExoticS4.Paper.Manifold.NodeSlotCoordinates

/-!
# The slot `0|3`

Use the filled seam 0 coordinate `(d,s)` and set `v=1/s` at its A leg.
The base projection satisfies `1/w=v²`. The common seam 3 orbit of T3
makes one turn of `v` and three turns in the framed normal coordinate `d`.
The three normal turns consist of the turn from the two exchanged germs
and the two from the filling frame `(s-1)²`. These are the coordinate
markings for X l.500–504, 535–536 and the row 0 Euler number of Table 1.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace ExoticS4.KnotBar

/-- A product slot at the outer end of the lifted seam 0 base. -/
@[expose] def slotZeroThreeBlock : TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{q | q.1 ∈ seamZeroAnnulus ∧ 0 < ‖q.2‖ ∧ ‖q.2‖ < 1 / 2},
    (seamZeroAnnulus.isOpen.preimage continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const))⟩

private noncomputable def seamZeroOuterChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  seamZeroFilledChart.trans outerBaseCoordinates

private theorem slotZeroThreeBlock_subset :
    (slotZeroThreeBlock : Set (ℂ × ℂ)) ⊆ seamZeroOuterChart.target := by
  intro q hq
  rw [seamZeroOuterChart, OpenPartialHomeomorph.trans_target, seamZeroFilledChart_target]
  have hv : q.2 ≠ 0 := norm_pos_iff.mp hq.2.1
  have hn : q.2⁻¹ ≠ -1 := by
    intro h
    have he := congrArg Inv.inv h
    have hq' := hq.2.2
    rw [show q.2 = -1 by simpa using he] at hq'
    norm_num at hq'
  exact ⟨hv, hq.1, inv_ne_zero hv, hn⟩

/-- The actual slot chart in `OSpace`, with positive lifted outer coordinate. -/
noncomputable def slotZeroThreeChart : OpenPartialHomeomorph OSpace (ℂ × ℂ) :=
  (seamZeroOuterChart.symm.restrOpen slotZeroThreeBlock slotZeroThreeBlock.isOpen).symm

/-- The A slot has the full product range on the annulus times a punctured disk. -/
theorem slotZeroThreeChart_target : slotZeroThreeChart.target = slotZeroThreeBlock := by
  rw [slotZeroThreeChart, OpenPartialHomeomorph.symm_target,
    OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source,
    inter_eq_right.mpr slotZeroThreeBlock_subset]

/-- The A slot inverse uses `s=1/v` and the filled seam 0 atlas. -/
theorem slotZeroThreeChart_symm_apply (q : ℂ × ℂ) :
    slotZeroThreeChart.symm q = seamZeroFilledChart.symm (q.1, q.2⁻¹) := by
  rw [slotZeroThreeChart]
  rfl

/-- Both directions of the exchanged-hole A slot are smooth. -/
theorem slotZeroThreeChart_smooth :
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotZeroThreeChart slotZeroThreeChart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ slotZeroThreeChart.symm slotZeroThreeChart.target := by
  let h := contDiffOn_outerBaseCoordinates.contMDiffOn
  have h₁ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroOuterChart
      seamZeroOuterChart.source := h.comp' seamZeroFilledChart_smooth.1
  have h₂ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ seamZeroOuterChart.symm
      seamZeroOuterChart.target := seamZeroFilledChart_smooth.2.comp' h
  rw [slotZeroThreeChart, OpenPartialHomeomorph.symm_symm]
  refine ⟨h₁.mono (fun _ hq ↦ hq.1), h₂.mono ?_⟩
  rw [OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.restrOpen_source,
    OpenPartialHomeomorph.symm_source]
  exact inter_subset_left

/-- The positive exchanged leg is read through the orbit coordinate `d/v³`. -/
noncomputable def slotZeroThreeOrbit (q : ℂ × ℂ) : ℂ := q.1 / q.2 ^ 3

/-- A torus rotation in the exchanged-hole slot reads the same exponents in
`OSpace`; its orbit-base projection has exponent `a-3b`. -/
theorem slotZeroThreeOrbit_slope (q : slotZeroThreeBlock) (u : Circle) (a b : ℤ) :
    let p : ℂ × ℂ := ((u : ℂ) ^ a * q.val.1, (u : ℂ) ^ b * q.val.2)
    slotZeroThreeOrbit (slotZeroThreeChart (slotZeroThreeChart.symm p)) =
      (u : ℂ) ^ (a - 3 * b) * slotZeroThreeOrbit q := by
  let p : ℂ × ℂ := ((u : ℂ) ^ a * q.val.1, (u : ℂ) ^ b * q.val.2)
  have hp : p ∈ slotZeroThreeChart.target := by
    rw [slotZeroThreeChart_target]
    have hd : ‖p.1‖ = ‖q.val.1‖ := by simp [p, norm_zpow]
    have hv : ‖p.2‖ = ‖q.val.2‖ := by simp [p, norm_zpow]
    refine ⟨?_, hv.symm ▸ q.property.2.1, hv.symm ▸ q.property.2.2⟩
    change 3 < ‖p.1‖ ∧ ‖p.1‖ < 5
    rw [hd]
    exact q.property.1
  change slotZeroThreeOrbit (slotZeroThreeChart (slotZeroThreeChart.symm p)) = _
  rw [slotZeroThreeChart.right_inv hp]
  simpa only [slotZeroThreeOrbit, nodeOuterCoordinate, zero_add, sub_zero, Nat.cast_ofNat] using
    nodeOuterCoordinate_slope 0 0 3 a b u (q.val.2, q.val.1)

end ExoticS4.KnotBar
