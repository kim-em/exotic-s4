/-
Exact compatibility of stationary coordinates across bundle blocks.
-/
module

public import ExoticS4.Paper.Manifold.BaseEndSeams

/-!
# Compatibility of stationary seam coordinates

The same raw coordinates `(f,w)` underlie all stationary-region charts. These statements
compare their actual inverses, so later slot-coordinate changes need no choice of isotopy
(X l.519–550). They do not identify homology classes or Euler numbers.
-/

@[expose] public section

open Set Topology
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar

/-- On its target, the inverse block chart is the inclusion into the block subtype. -/
theorem stationaryRegionBlockChart_symm_apply
    (B : TopologicalSpace.Opens (ℂ × ℂ)) [Nonempty B]
    (U : TopologicalSpace.Opens (ℂ × ℂ)) (p : ℂ × ℂ) (hp : p ∈ B) (hU : p ∈ U) :
    (stationaryRegionBlockChart B U).symm p = ⟨p, hp⟩ := by
  exact (stationaryRegionBlockChart B U).left_inv (x := (⟨p, hp⟩ : B))
    (by simpa only [stationaryRegionBlockChart_source, mem_ofPred_eq] using hU)

variable (U : TopologicalSpace.Opens (ℂ × ℂ))
  (hfix : ∀ w f, (f, w) ∈ U → pw (-1) w f = f)

/-- The assembled inverse has the expected value in the first bundle block. -/
theorem stationaryRegionChart_symm_of_mem_baseA (p : ℂ × ℂ)
    (hf : p.1 ∉ punctures) (hb : p.2 ∈ baseA) (hU : p ∈ U) :
    (stationaryRegionChart U hfix).symm p =
      OpenGlue.inl bundleGlue ⟨p, hf, hb⟩ := by
  exact (OpenGlue.partialHomeomorph_symm_left
    (stationaryRegionBlockChart blockA U) (stationaryRegionBlockChart blockB U)
    (stationaryRegion_agree U hfix) (stationaryRegion_inj U hfix)
    (show p ∈ (stationaryRegionBlockChart blockA U).target from
      by rw [stationaryRegionBlockChart_target]; exact ⟨⟨hf, hb⟩, hU⟩)).trans
    (congrArg (OpenGlue.inl bundleGlue)
      (stationaryRegionBlockChart_symm_apply blockA U p ⟨hf, hb⟩ hU))

/-- The assembled inverse has the expected value in the second bundle block. -/
theorem stationaryRegionChart_symm_of_mem_baseB (p : ℂ × ℂ)
    (hf : p.1 ∉ punctures) (hb : p.2 ∈ baseB) (hU : p ∈ U) :
    (stationaryRegionChart U hfix).symm p =
      OpenGlue.inr bundleGlue ⟨p, hf, hb⟩ := by
  exact (OpenGlue.partialHomeomorph_symm_right
    (stationaryRegionBlockChart blockA U) (stationaryRegionBlockChart blockB U)
    (stationaryRegion_agree U hfix) (stationaryRegion_inj U hfix)
    (show p ∈ (stationaryRegionBlockChart blockB U).target from
      by rw [stationaryRegionBlockChart_target]; exact ⟨⟨hf, hb⟩, hU⟩)).trans
    (congrArg (OpenGlue.inr bundleGlue)
      (stationaryRegionBlockChart_symm_apply blockB U p ⟨hf, hb⟩ hU))

/-- Stationary bundle charts have identical inverses on their common coordinate region. -/
theorem stationaryRegionChart_symm_eq
    (V : TopologicalSpace.Opens (ℂ × ℂ))
    (hfixV : ∀ w f, (f, w) ∈ V → pw (-1) w f = f) (p : ℂ × ℂ)
    (hf : p.1 ∉ punctures) (hw : p.2 ≠ 0 ∧ p.2 ≠ 1) (hU : p ∈ U) (hV : p ∈ V) :
    (stationaryRegionChart U hfix).symm p = (stationaryRegionChart V hfixV).symm p :=
  ((Set.ext_iff.mp baseA_union_baseB p.2).2 hw).elim
    (fun hb ↦ (stationaryRegionChart_symm_of_mem_baseA U hfix p hf hb hU).trans
      (stationaryRegionChart_symm_of_mem_baseA V hfixV p hf hb hV).symm)
    (fun hb ↦ (stationaryRegionChart_symm_of_mem_baseB U hfix p hf hb hU).trans
      (stationaryRegionChart_symm_of_mem_baseB V hfixV p hf hb hV).symm)

/-- Corner filling preserves the exact agreement of stationary inverse coordinates. -/
theorem stationaryRegionOSpaceChart_symm_eq
    (V : TopologicalSpace.Opens (ℂ × ℂ))
    (hfixV : ∀ w f, (f, w) ∈ V → pw (-1) w f = f) (p : ℂ × ℂ)
    (hf : p.1 ∉ punctures) (hw : p.2 ≠ 0 ∧ p.2 ≠ 1) (hU : p ∈ U) (hV : p ∈ V) :
    (stationaryRegionOSpaceChart U hfix).symm p =
      (stationaryRegionOSpaceChart V hfixV).symm p :=
  congrArg bundleOpenInclusion (stationaryRegionChart_symm_eq U hfix V hfixV p hf hw hU hV)

/-- A fiber-only stationary region, written as an open region of the product. -/
def stationaryFiberRegion (V : TopologicalSpace.Opens ℂ) :
    TopologicalSpace.Opens (ℂ × ℂ) :=
  ⟨{p | p.1 ∈ V}, V.isOpen.preimage continuous_fst⟩

/-- The general chart specializes exactly to the earlier fiber-only construction. -/
theorem stationaryRegionChart_fiber (V : TopologicalSpace.Opens ℂ)
    (hfixV : ∀ w f, f ∈ V → pw (-1) w f = f) :
    stationaryRegionChart (stationaryFiberRegion V) (fun w f h ↦ hfixV w f h) =
      stationaryChart V hfixV := by
  rfl

/-- Exact agreement with the fiber-hole coordinates, including seams 1 and 2. -/
theorem stationaryRegionOSpaceChart_symm_eq_fiber
    (V : TopologicalSpace.Opens ℂ) (hfixV : ∀ w f, f ∈ V → pw (-1) w f = f)
    (p : ℂ × ℂ) (hf : p.1 ∉ punctures) (hw : p.2 ≠ 0 ∧ p.2 ≠ 1)
    (hU : p ∈ U) (hV : p.1 ∈ V) :
    (stationaryRegionOSpaceChart U hfix).symm p =
      (stationaryOSpaceChart V hfixV).symm p :=
  stationaryRegionOSpaceChart_symm_eq U hfix (stationaryFiberRegion V)
    (fun w f h ↦ hfixV w f h) p hf hw hU hV

/-- The coordinate change between stationary charts is the identity wherever both apply. -/
theorem stationaryRegionOSpaceChart_transition
    (V : TopologicalSpace.Opens (ℂ × ℂ))
    (hfixV : ∀ w f, (f, w) ∈ V → pw (-1) w f = f) (p : ℂ × ℂ)
    (hf : p.1 ∉ punctures) (hw : p.2 ≠ 0 ∧ p.2 ≠ 1) (hU : p ∈ U) (hV : p ∈ V) :
    (stationaryRegionOSpaceChart U hfix) ((stationaryRegionOSpaceChart V hfixV).symm p) = p := by
  rw [← stationaryRegionOSpaceChart_symm_eq U hfix V hfixV p hf hw hU hV]
  exact (stationaryRegionOSpaceChart U hfix).right_inv
    (by rw [stationaryRegionOSpaceChart_target, stationaryRegionChart_target]; exact ⟨hf, hU, hw⟩)

end ExoticS4.KnotBar
