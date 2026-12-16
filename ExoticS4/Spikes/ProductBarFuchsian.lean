import ExoticS4.Spikes.FrickeFuchsian
import ExoticS4.Spikes.ProductBarPoint

/-!
# A matched point of the product bars where the two forms of rigidity differ

`ProductBar.fuchsianRep` is a polygon-matched triple of representations of the product bars
`S¹ × Σ₁,₁ × I` over `ℚ` at which

* Proposition 3.2(2) of X as stated (l.1161–1163), rigidity on open subsets of the line,
  fails (`ProductBar.not_externalRigid`), and
* rigidity on the whole affine line, the form consumed by the one-colour proof of
  Theorem 5.A (X l.2206–2207), holds (`ProductBar.externalAffineRigid`).

Both statements are unconditional (`rigidity_forms_differ`). The point has polygon traces
`(x, y, X, Y) = (-77/20, -5/2, 5/2, 28/5)`. The representations of bars `03` and `12` are
holonomies of hyperbolic one-holed tori, which makes their squared traces very general in
the sense of `AffineGeneric` (`affineGeneric_of_fuchsian`).
-/

namespace ExoticS4.Spikes.ProductBar

open FrickeDescent
open scoped commutatorElement

local notation "F₂" => FreeGroup (Fin 2)
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

section Ordered

variable {k : Type} [Field k] [LinearOrder k] [IsStrictOrderedRing k]

/-- Representations whose first two members are hyperbolic, with the polygon matching of
bars `03` and `12`, satisfy the hypotheses of `externalAffineRigid`. -/
theorem affineGeneric_of_fuchsian (ρ : Fin 3 → (F₂ →* SL₂ k))
    (hx : (ρ 0 ga).val.trace < -2) (hy : (ρ 0 gb).val.trace < -2)
    (hz : 4 < (ρ 0 (ga * gb)).val.trace ^ 2)
    (m0 : (ρ 0 ⁅ga, gb⁆).val.trace = (ρ 0 ga).val.trace)
    (hX : 2 < (ρ 1 ga).val.trace) (hY : 2 < (ρ 1 gb).val.trace)
    (hZ : 2 < (ρ 1 (ga * gb)).val.trace)
    (m1 : (ρ 1 ⁅ga, gb⁆).val.trace = (ρ 0 gb).val.trace) : AffineGeneric ρ := by
  rw [trace_commutator_gen] at m0 m1
  refine ⟨by linarith, ?_, ?_⟩ <;>
    generalize (ρ 0 ga).val.trace = x at * <;>
    generalize (ρ 0 gb).val.trace = y at * <;>
    generalize (ρ 0 (ga * gb)).val.trace = z at * <;>
    generalize (ρ 1 ga).val.trace = X at * <;>
    generalize (ρ 1 gb).val.trace = Y at * <;>
    generalize (ρ 1 (ga * gb)).val.trace = Z at * <;>
    have hy2 : 4 < y ^ 2 := by nlinarith
  · rintro ⟨ξ, Q, R, W⟩ ⟨e3, e1⟩ hξ rfl rfl
    simp only at e1 e3 hξ
    rcases mul_eq_zero.mp (show (ξ - x) * (ξ + x) = 0 by linear_combination hξ) with e | e
    · obtain rfl : ξ = x := sub_eq_zero.mp e
      have hW : W = y * z := by
        apply mul_left_cancel₀ (show ξ ≠ 0 by linarith)
        linear_combination -e1 + m0
      subst hW
      exact SelfPoint.Fuchsian.veryGeneral ⟨ξ, y, z, hx, hy2, hz, m0, rfl⟩
    · obtain rfl : ξ = -x := by linear_combination e
      exfalso
      have e0 : 4 * x * (x ^ 2 + y ^ 2 + z ^ 2 - 2) = 0 := by
        linear_combination (x ^ 2 + y ^ 2 + z ^ 2 - 2 + x - x * W) * e1 -
          (x ^ 2 + y ^ 2 + z ^ 2 - 2 - x + x * y * z) * m0 + x ^ 2 * e3
      rcases mul_eq_zero.mp e0 with e | e
      · linarith
      · nlinarith
  · intro c hc hS
    have F : FrickeDescent.Fuchsian y ![X ^ 2, Y ^ 2, Z ^ 2] := ⟨X, Y, Z, hX, hY, hZ, m1, rfl⟩
    rcases mul_eq_zero.mp (show (c - y) * (c + y) = 0 by linear_combination hc) with e | e
    · obtain rfl : c = y := sub_eq_zero.mp e
      exact F.veryGeneral hy
    · obtain rfl : c = -y := by linear_combination e
      exact (F.not_onSurface_neg hy hS).elim

end Ordered

/-- Hyperbolic representations of bars `03` and `12` and a matched representation of bar
`45`: bar `03` by `(!![-9/4, 13/5; 1, -8/5], diag(-2, -1/2))`, bar `12` by
`(diag(2, 1/2), !![5, 2; 1, 3/5])`, bar `45` by `(diag(2, 1/2), !![3/20, -8/5; 1, -4])`. -/
def fuchsianRep : Fin 3 → (F₂ →* SL₂ ℚ) :=
  ![FreeGroup.lift ![slOf (-9 / 4) (13 / 5) 1 (-8 / 5) (by norm_num),
      slOf (-2) 0 0 (-1 / 2) (by norm_num)],
    FreeGroup.lift ![slOf 2 0 0 (1 / 2) (by norm_num), slOf 5 2 1 (3 / 5) (by norm_num)],
    FreeGroup.lift ![slOf 2 0 0 (1 / 2) (by norm_num),
      slOf (3 / 20) (-8 / 5) 1 (-4) (by norm_num)]]

theorem fuchsianRep_matched :
    PolygonMatched barGroups (fun i g => (fuchsianRep i g).val.trace)
      ![-77 / 20, -5 / 2, 5 / 2, 28 / 5] := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [fuchsianRep, barGroups, val_commutator, Matrix.trace_fin_two,
      Matrix.adjugate_fin_two_of, Matrix.one_fin_two, Matrix.smul_of, Matrix.of_sub_of] <;> norm_num

theorem fuchsianRep_nondegenerate : Nondegenerate fuchsianRep := by
  simp [Nondegenerate, fuchsianRep, n₁, Matrix.trace_fin_two]
  norm_num

theorem fuchsianRep_affineGeneric : AffineGeneric fuchsianRep := by
  have m := fuchsianRep_matched
  apply affineGeneric_of_fuchsian
  · simp [fuchsianRep, Matrix.trace_fin_two]; norm_num
  · simp [fuchsianRep, Matrix.trace_fin_two]; norm_num
  · simp [fuchsianRep, Matrix.trace_fin_two]; norm_num
  · exact m.p0.2.2.trans m.p0.1.symm
  · simp [fuchsianRep, Matrix.trace_fin_two]
  · simp [fuchsianRep, Matrix.trace_fin_two]; norm_num
  · simp [fuchsianRep, Matrix.trace_fin_two]; norm_num
  · exact m.p1.2.trans m.p1.1.symm

/-- **The two forms of Proposition 3.2(2) differ on the product bars.** At the matched
rational representations `fuchsianRep`, rigidity on open subsets of the line fails and
rigidity on the whole affine line holds. -/
theorem rigidity_forms_differ :
    ¬ ExternalRigid barGroups fuchsianRep ∧ ExternalAffineRigid barGroups fuchsianRep :=
  ⟨not_externalRigid _ _ fuchsianRep_matched fuchsianRep_nondegenerate,
    externalAffineRigid fuchsianRep_affineGeneric⟩

end ExoticS4.Spikes.ProductBar
