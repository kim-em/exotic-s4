/-
Protected normal-germ obstruction for a regular slab (F l.587–598, 698–713).
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas

/-! The fixed-cylinder obstruction on the height and transverse normal plane. -/

@[expose] public noncomputable section

namespace ExoticS4.Spikes.T8

open Set Filter
open scoped Topology

/-- Second defining coordinate on the transverse test plane of the cylinder. -/
def normalCoordinate (s z : ℝ) : ℝ := z + s ^ 2 * (s - 1) ^ 2 * z ^ 3

/-- Both slice maps agree with the lower one for every normal offset.
Away from those two heights, agreement holds only on the zero section. -/
theorem normalCoordinate_eq_iff (s z : ℝ) :
    normalCoordinate s z = normalCoordinate 0 z ↔ s = 0 ∨ s = 1 ∨ z = 0 := by
  simp [normalCoordinate, mul_eq_zero, sub_eq_zero, or_assoc]

/-- The transverse test plane lies inside the fixed cylinder. On this plane
there is no open normal-germ agreement at either cut end or at any intervening
height (F l.587–598, 698–713). -/
theorem no_normalCoordinate_germ (h : ℝ) :
    ¬ (fun p : ℝ × ℝ => normalCoordinate p.1 p.2) =ᶠ[𝓝 (h, 0)]
      (fun p => normalCoordinate 0 p.2) := by
  intro heq
  have hd : Dense (({0}ᶜ ∩ {1}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
    ((dense_compl_singleton (0 : ℝ)).inter_of_isOpen_right
      (dense_compl_singleton (1 : ℝ)) isOpen_compl_singleton).prod (dense_compl_singleton 0)
  obtain ⟨p, hp, hpEq⟩ := hd.inter_nhds_nonempty heq
  exact ((normalCoordinate_eq_iff p.1 p.2).mp hpEq).elim hp.1.1 (fun h => h.elim hp.1.2 hp.2)

end ExoticS4.Spikes.T8
