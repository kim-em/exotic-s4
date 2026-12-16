import ExoticS4.Spikes.ProductBar

/-!
# A matched point of the product bars at which rigidity fails

`ProductBar.not_externalRigid` shows that Proposition 3.2(2) (X l.1161–1163) fails for
polygon-matched representations of the three product bars satisfying the open conditions
`ProductBar.Nondegenerate`. This file exhibits such representations over `ℚ`, so the
failure holds without hypotheses (`not_externalRigid_point`), over every field of
characteristic zero.

The point has polygon traces `(x, y, X, Y) = (257/16, 17/4, 5/2, 17/4)`. On each bar one
generator is diagonal. For `A = !![a, b; c, d]` of determinant one and
`B = diag(u, u⁻¹)` the commutator has trace `2 - b c (u - u⁻¹)²`, which is linear in `b c`
and makes the three matching equations solvable over `ℚ`. All three representations are
irreducible: no commutator has trace two.
-/

namespace ExoticS4.Spikes.ProductBar

open Matrix
open scoped commutatorElement

local notation "F₂" => FreeGroup (Fin 2)
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-- A matrix of determinant one from its entries. -/
def slOf (a b c d : ℚ) (h : a * d - b * c = 1) : SL₂ ℚ :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of, h]⟩

@[simp] theorem slOf_val (a b c d : ℚ) (h : a * d - b * c = 1) :
    (slOf a b c d h).val = !![a, b; c, d] := rfl

theorem val_commutator (A B : SL₂ ℚ) :
    (⁅A, B⁆).val = A.val * B.val * A.val.adjugate * B.val.adjugate := by
  rw [commutatorElement_def]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]

/-- The three representations: bar `03` by `(!![0, -1; 1, 257/16], diag(4, 1/4))`, bar `12`
by `(diag(2, 1/2), !![17/4, -1; 1, 0])`, bar `45` by `(diag(2, 1/2), !![0, -1; 1, 257/16])`. -/
def pointRep : Fin 3 → (F₂ →* SL₂ ℚ) :=
  ![FreeGroup.lift ![slOf 0 (-1) 1 (257 / 16) (by norm_num), slOf 4 0 0 (1 / 4) (by norm_num)],
    FreeGroup.lift ![slOf 2 0 0 (1 / 2) (by norm_num), slOf (17 / 4) (-1) 1 0 (by norm_num)],
    FreeGroup.lift ![slOf 2 0 0 (1 / 2) (by norm_num),
      slOf 0 (-1) 1 (257 / 16) (by norm_num)]]

theorem pointRep_matched : PolygonMatched barGroups (fun i g => (pointRep i g).val.trace)
    ![257 / 16, 17 / 4, 5 / 2, 17 / 4] := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [pointRep, barGroups, val_commutator, Matrix.trace_fin_two, Matrix.one_fin_two,
      Matrix.smul_of, Matrix.of_sub_of] <;> norm_num

theorem pointRep_nondegenerate : Nondegenerate pointRep := by
  simp [Nondegenerate, pointRep, n₁, Matrix.trace_fin_two]
  norm_num

/-- The open conditions are preserved by extension of the field. -/
theorem Nondegenerate.map {k K : Type} [Field k] [Field K]
    (f : k →+* K) {ρ : Fin 3 → (F₂ →* SL₂ k)} (h : Nondegenerate ρ) :
    Nondegenerate fun i => (Matrix.SpecialLinearGroup.map f).comp (ρ i) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have g1 := (map_ne_zero f).mpr h1
  have g2 := (map_ne_zero f).mpr h2
  have g3 := (map_ne_zero f).mpr h3
  have g4 := (map_ne_zero f).mpr h4
  simp only [map_n₁, map_div₀, RingHom.map_sub, RingHom.map_mul, map_ofNat, map_zero]
    at g1 g2 g3 g4
  simpa only [Nondegenerate, MonoidHom.comp_apply, trace_map_sl] using ⟨g1, g2, g3, g4⟩

/-- Polygon matching is preserved by extension of the field. -/
theorem polygonMatched_map {k K : Type} [Field k] [Field K] (f : k →+* K)
    {ρ : Fin 3 → (F₂ →* SL₂ k)} {t : Fin 4 → k}
    (h : PolygonMatched barGroups (fun i g => (ρ i g).val.trace) t) :
    PolygonMatched barGroups
      (fun i g => (((Matrix.SpecialLinearGroup.map f).comp (ρ i)) g).val.trace) (f ∘ t) := by
  obtain ⟨⟨a, b, c⟩, ⟨d, e⟩, ⟨m, n⟩, ⟨p, q⟩⟩ := h
  have tm {i : Fin 3} {g : F₂} {v : k} (h : (ρ i g).val.trace = v) :
      (((Matrix.SpecialLinearGroup.map f).comp (ρ i)) g).val.trace = f v :=
    (trace_map_sl f _).trans (congrArg f h)
  exact ⟨⟨tm a, tm b, tm c⟩, ⟨tm d, tm e⟩, ⟨tm m, tm n⟩, ⟨tm p, tm q⟩⟩

/-- **Proposition 3.2(2) fails on the product bars**, without hypotheses: over every field
of characteristic zero the three representations `pointRep` are polygon matched and admit
a nonconstant family of external squared traces through them, regular off the roots of a
quartic, which comes from matched representations at its generic point. -/
theorem not_externalRigid_point (k : Type) [Field k] [CharZero k] :
    ¬ ExternalRigid barGroups
      fun i => (Matrix.SpecialLinearGroup.map (algebraMap ℚ k)).comp (pointRep i) :=
  not_externalRigid _ _ (polygonMatched_map (algebraMap ℚ k) pointRep_matched)
    (pointRep_nondegenerate.map (algebraMap ℚ k))

end ExoticS4.Spikes.ProductBar
