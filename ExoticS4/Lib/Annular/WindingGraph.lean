module

public import ExoticS4.Lib.Annular.MeridionalCut
public import TauCeti.Topology.Homotopy.Isotopy.StraightenGraph

/-!
# Straightening the underlying closed winding arc

In the interior product chart of X 4696–4698, a closing sector which completes
the angular coordinate to a homeomorphism makes the bare curve a graph.
This ambient isotopy retains its oriented longitude, including for the inverse
traversal. The red web and the product framings require separate verifications.
-/

@[expose] public noncomputable section

open TauCeti
open scoped unitInterval

namespace ExoticS4.Annular.MeridionalCut

/-- Straighten a parametrized single traversal of the open solid torus. The
first equation is pointwise on the oriented curve. The second bounds the
support on each meridional plane (X 4696–4698). -/
theorem straightenClosedWinding (angle : Circle ≃ₜ Circle) (bank : C(Circle, ℂ)) :
    ∃ motion : AmbientIsotopy (Circle × ℂ),
      (∀ (t : I) s, motion.toContinuousMap (t, (angle s, bank s)) =
        (angle s, (1 - (t : ℝ)) • bank s)) ∧
      ∀ (t : I) s z, 3 * ‖bank s‖ ≤ ‖z‖ → motion.toContinuousMap (t, (angle s, z)) = (angle s, z) :=
  let graph := bank.comp angle.symm.toContinuousMap
  ⟨AmbientIsotopy.straightenGraph graph (κ := 3) (by norm_num),
    fun t s => by simpa [graph] using
      AmbientIsotopy.straightenGraph_apply_graph graph (κ := 3) (by norm_num) t (angle s),
    fun t s z hz => AmbientIsotopy.straightenGraph_apply_of_mul_norm_le graph (κ := 3)
      (by norm_num) (y := (angle s, z)) (by simpa [graph] using hz) t⟩

/-- In the product coordinates, match the two meridional boundary sides before closure. A
translation of the whole transverse plane transports every point of the marked
ribbon by the same amount. Its offset, hence its product framing, is retained
pointwise for either longitudinal parametrization (X 4685–4698). -/
theorem straightenSewnRibbon {x : ℂ} (bank : Path x x) (angle : Circle ≃ₜ Circle) :
    ∃ motion : AmbientIsotopy (Circle × ℂ), ∀ (t s : I) (offset : ℂ),
      motion.toContinuousMap (t, (angle (unitToCircle s), bank s + offset)) =
        (angle (unitToCircle s), (1 - (t : ℝ)) • bank s + offset) := by
  let g := bank.toCircle.comp angle.symm.toContinuousMap
  let total : I × (Circle × ℂ) ≃ₜ I × (Circle × ℂ) :=
    { toFun := fun z => (z.1, z.2.1, z.2.2 - (z.1 : ℝ) • g z.2.1)
      invFun := fun z => (z.1, z.2.1, z.2.2 + (z.1 : ℝ) • g z.2.1)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨{ toFun := fun z => (total z).2
            continuous_toFun := continuous_snd.comp total.continuous
            isHomeomorph_total' := total.isHomeomorph
            map_zero_left' := fun y => by simp [total] }, ?_⟩
  intro t s offset
  change (_, bank s + offset - (t : ℝ) • g (angle (unitToCircle s))) = _
  simp only [g, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
    Homeomorph.symm_apply_apply, Path.toCircle_unitToCircle, sub_smul, one_smul]
  congr 1
  abel

end ExoticS4.Annular.MeridionalCut
