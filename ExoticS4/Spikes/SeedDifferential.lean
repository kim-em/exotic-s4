import ExoticS4.Paper.Polygon

/-! # The seed sphere `X_* = X(K(1), K(1))` against the detection hypotheses

Differential test of X Theorem 1.2 (X 269–272, proof 8156–8180) on the sphere `X_*` with two
unknotted bars (X 888). Lemma M:6.1 (M 923–1053) gives `X_*` a handle decomposition without
one-handles, so Theorem F:6.9 (F 4234–4268) makes every class of bidegree `(0, 0)` on its
puncture a multiple of the vacuum. The detection argument therefore has to fail on `X_*`.

For an unknot the preferred longitude is trivial, so the longitude parameter of (3.5) vanishes:
`h = 0` on bar 03 and `H' = 0` on bar 12 (X 1083–1086, 1117–1122). The statements below record
what this does to each hypothesis of the proof.

* `seed_x`, `seed_y`: the traces of polygons `0` and `1` are pinned at `2` (X 1140–1142), the
  value at which the ordinary slot localization fails (X 5493, 5514–5519).
* `seed_line`: the remaining matches contain a line through every point, so the rigidity of
  Proposition 3.2(2) (X 1161–1163) fails.
* `jacobian_x_rank_of_h`, `jacobian_x_rank_of_H'`, `jacobian_y_rank_of_H'`: the differential of
  `x` vanishes on the matching surface as soon as *either* longitude parameter vanishes, and that
  of `y` when `H' = 0`. The first jet of polygon `0`, inverted at seam `0` in Section 13
  (X 8024–8026), needs both knots.
* `isEmpty_matchedPinData_of_long`: no pin exists on bar groups with a trivial longitude.
* `subsingleton_final_of_h03`, `subsingleton_final_of_h12`: the final matched scalar ring `A_f`
  of Lemma 10.1 (X 6090–6101) is the zero ring for seed data, so `PolygonData` cannot be
  inhabited with them (`PolygonData.h03_ne_zero`, `PolygonData.h12_ne_zero`).
* `pants_reducibility_diagonal`: the pants reducibility polynomial (X 1852, 5514) on the
  diagonal is `-(t - 1)(t - 4)²`; seam `0` carries polygon `0` on all three cuffs, so it is
  reducible at the seed value `t = 4`.
* `unipotent_commutator_trace`: on bar 45 with the polygon-`0` generator unipotent, the external
  trace is `2 + r²`. The traces of polygons `2` and `3` still vary on `X_*`.
-/

noncomputable section

namespace ExoticS4.Spikes.SeedDifferential

open Matrix

section Matching

variable {k : Type} [Field k]

/-- With `h = 0` the first matching equation (3.6) pins the trace of polygon `0`
(X 1140–1142). -/
theorem seed_x {c C H' x y X Y Z : k} (m : MatchingEquations c 0 C H' x y X Y Z) : x = 2 := by
  have := m.first
  linear_combination this

/-- With `H' = 0` the second matching equation (3.6) pins the trace of polygon `1`. -/
theorem seed_y {c h C x y X Y Z : k} (m : MatchingEquations c h C 0 x y X Y Z) : y = 2 := by
  have := m.second
  linear_combination this

/-- On the seed matching locus the trace of polygon `2` moves along a line with every other
coordinate fixed. Proposition 3.2(2) (X 1161–1163) excludes exactly such families at a pin. -/
theorem seed_line {c C X Y Z : k} (m : MatchingEquations c 0 C 0 2 2 X Y Z) (s : k) :
    MatchingEquations c 0 C 0 2 2 (X + s) Y Z where
  first := by ring
  second := by ring
  fricke := by linear_combination m.fricke

/-- The seed locus is the surface `Z² = 4 (Y - 2)` with `X` free. -/
theorem seed_iff {c C x y X Y Z : k} :
    MatchingEquations c 0 C 0 x y X Y Z ↔ x = 2 ∧ y = 2 ∧ Z ^ 2 = 4 * (Y - 2) := by
  constructor
  · intro m
    have hx := seed_x m
    refine ⟨hx, seed_y m, ?_⟩
    have := m.fricke
    rw [hx] at this
    linear_combination this
  · rintro ⟨rfl, rfl, hZ⟩
    exact ⟨by ring, by ring, by linear_combination hZ⟩

/-- A matrix with three rows and a nontrivial relation among them has rank below three. -/
theorem rank_lt_three_of_vecMul (M : Matrix (Fin 3) (Fin 4) k) (w : Fin 3 → k) (hw : w ≠ 0)
    (h : w ᵥ* M = 0) : M.rank < 3 := by
  rw [← Matrix.rank_transpose]
  have hker : Mᵀ.mulVecLin w = 0 := by
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using h
  have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  have hpos : 0 < Module.finrank k (LinearMap.ker Mᵀ.mulVecLin) := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    exact ⟨⟨w, hker⟩, fun h0 => hw (congrArg Subtype.val h0)⟩
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at hrn
  omega

/-- If the first knot is unknotted, the trace of polygon `0` has zero differential on the
matching locus: the Jacobian condition of Proposition 3.2(1) (X 1158–1160) fails for `x`. -/
theorem jacobian_x_rank_of_h (c C H' x y X Y Z : k) :
    ((matchingJacobian c 0 C H' x y X Y Z).submatrix id
      (Fin.succAbove ((0 : Fin 4).castSucc))).rank < 3 := by
  apply rank_lt_three_of_vecMul _ ![1, 0, 0] (fun h => by simpa using congrFun h 0)
  ext j
  fin_cases j <;>
    simp [matchingJacobian, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- If the second knot is unknotted, the trace of polygon `0` again has zero differential:
`y` is pinned, and the first conic then pins `x`. Polygon `0` needs both knots. -/
theorem jacobian_x_rank_of_H' (c h C x y X Y Z : k) :
    ((matchingJacobian c h C 0 x y X Y Z).submatrix id
      (Fin.succAbove ((0 : Fin 4).castSucc))).rank < 3 := by
  apply rank_lt_three_of_vecMul _ ![1, h * (2 * y - c * x), 0]
    (fun h => by simpa using congrFun h 0)
  ext j
  fin_cases j <;>
    simp [matchingJacobian, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- If the second knot is unknotted, the trace of polygon `1` has zero differential. -/
theorem jacobian_y_rank_of_H' (c h C x y X Y Z : k) :
    ((matchingJacobian c h C 0 x y X Y Z).submatrix id
      (Fin.succAbove ((1 : Fin 4).castSucc))).rank < 3 := by
  apply rank_lt_three_of_vecMul _ ![0, 1, 0] (fun h => by simpa using congrFun h 1)
  ext j
  fin_cases j <;>
    simp [matchingJacobian, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> rfl

/-- The pants reducibility polynomial of X 1852 and 5514 on the diagonal. Seam `0` has all
three cuffs on polygon `0` (slots 03, 06, 05 of (2.3), X 665–670). -/
theorem pants_reducibility_diagonal (t : k) :
    (t + t + t - 4) ^ 2 - t * t * t = -((t - 1) * (t - 4) ^ 2) := by
  ring

/-- At the seed value of a squared polygon trace the diagonal pants triple is reducible. -/
theorem pants_reducibility_seed : ((4 : k) + 4 + 4 - 4) ^ 2 - 4 * 4 * 4 = 0 := by
  ring

/-- Bar 45 on the seed: the generator matched to polygon `0` has trace `2`. If it is the
standard unipotent, the external commutator trace is `2 + r²` for the lower-left entry `r` of
the other generator. So the trace `Y` of polygon `3` is unconstrained, and the trace `p + s` of
polygon `2` is independent of it. -/
theorem unipotent_commutator_trace (p q r s : k) (hdet : p * s - q * r = 1) :
    (!![p, q; r, s] * !![1, 1; 0, 1] * !![s, -q; -r, p] * !![1, -1; 0, 1]).trace = 2 + r ^ 2 := by
  simp [Matrix.trace, Fin.sum_univ_two]
  linear_combination (2 : k) * hdet

end Matching

section Pin

variable {k : Type} [Field k] [CharZero k]

/-- No pin exists on bar groups one of whose knot longitudes is trivial, as for `K(1)`
(X 962, 1083–1086): the longitude parameter of (3.5) vanishes there, against the genericity
of Proposition 3.2 (X 1153–1155). -/
theorem isEmpty_matchedPinData_of_long (B : BarGroups) (h : B.long 0 = 1 ∨ B.long 1 = 1) :
    IsEmpty (MatchedPinData k B) := by
  refine ⟨fun pin => ?_⟩
  obtain ⟨hc, hh, hC, hH'⟩ := pin.generic
  rcases h with h | h
  · have := pin.h_def
    rw [h, map_one] at this
    have h0 : pin.h * (pin.c ^ 2 - 4) = 0 := by
      rw [this]; simp [Matrix.trace]; norm_num
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hh h1
    · exact hc (sub_eq_zero.mp h1)
  · have := pin.H'_def
    rw [h, map_one] at this
    have h0 : pin.H' * (pin.C ^ 2 - 4) = 0 := by
      rw [this]; simp [Matrix.trace]; norm_num
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact hH' h1
    · exact hC (sub_eq_zero.mp h1)

end Pin

section Scalars

open Handles.MatchedArcs MvPolynomial

variable {k : Type} [Field k]

/-- With `h = 0` on bar 03 the squared external reading is the constant `4`. -/
theorem squaredReading_external03 (a : ActiveData k) (h : a.h03 = 0) :
    squaredReading a 2 = C 4 := by
  simp only [squaredReading, signedReading, longitudeCommutator, h, map_zero, zero_mul, add_zero]
  simp only [Matrix.cons_val]
  rw [show (2 : MvPolynomial Coordinate k) = C 2 from rfl, ← map_pow]
  norm_num

/-- With `h = 0` on bar 12 the squared external reading is the constant `4`. -/
theorem squaredReading_external12 (a : ActiveData k) (h : a.h12 = 0) :
    squaredReading a 5 = C 4 := by
  simp only [squaredReading, signedReading, longitudeCommutator, h, map_zero, zero_mul, add_zero]
  simp only [Matrix.cons_val]
  rw [show (2 : MvPolynomial Coordinate k) = C 2 from rfl, ← map_pow]
  norm_num

/-- The order-zero reading of a constant is that constant. -/
theorem read_C_zero (P : ArcPresentation k Coordinate) (c : k) :
    P.read (C c) 0 = algebraMap k _ c := by
  simp [ArcPresentation.read, ArcPresentation.coeff]
  rfl

/-- **The final scalar ring of the seed is zero.** With `h = 0` on bar 03, polygon `0` reads
the constant `4`, so its first jet vanishes. The final localization inverts that jet
(X 6051–6052), hence `A_f = 0`: the target of the detection map carries no class at all, and
in particular not the vacuum (X 8134–8140). -/
theorem subsingleton_final_of_h03 (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (h : a.h03 = 0) : Subsingleton (Ring a tests true) := by
  by_contra hn
  have : Nontrivial (Ring a tests true) := not_subsingleton_iff_nontrivial.mp hn
  apply polygonCoeff_zero_ne_scalar a tests 0 4
  have := handleCoeff_eq_polygon a tests true 2 0
  rw [squaredReading_external03 a h, read_C_zero] at this
  exact this.symm

/-- The same on bar 12, through polygon `1`. -/
theorem subsingleton_final_of_h12 (a : ActiveData k) (tests : Set (MvPolynomial Coordinate k))
    (h : a.h12 = 0) : Subsingleton (Ring a tests true) := by
  by_contra hn
  have : Nontrivial (Ring a tests true) := not_subsingleton_iff_nontrivial.mp hn
  apply polygonCoeff_zero_ne_scalar a tests 1 4
  have := handleCoeff_eq_polygon a tests true 5 0
  rw [squaredReading_external12 a h, read_C_zero] at this
  exact this.symm

/-- Seam `0` has all three cuffs on polygon `0` (X 665–670). Its full-boundary change in
Section 13 (X 8024–8026) therefore needs the first jet of polygon `0`, whichever polygon
carries the tori to be detected. -/
theorem seam0_slots : ∀ j, slotPolygon (pantsSlot 0 j) = 0 := by decide

/-- Seam `3`, omitted from the page estimate and restored in Section 13 (X 7967–7974), has
its cuffs on polygons `0` and `1` only. These are the polygons through the external circles
of the two knot bars (X 1132–1137). -/
theorem seam3_slots : ∀ j, slotPolygon (pantsSlot 3 j) = 0 ∨ slotPolygon (pantsSlot 3 j) = 1 := by
  decide

/-- The first cuff of each pants, whose first jet `PolygonData.boundaryFirstJet` inverts, lies
on polygon `0` or `1`. -/
theorem first_cuff_polygon :
    ∀ i, slotPolygon (pantsSlot i 0) = 0 ∨ slotPolygon (pantsSlot i 0) = 1 := by
  decide

end Scalars

section Interface

variable {k : Type} [Field k] [CharZero k] {G : DerivedGluingTheory k} {p₁ p₂ : ℕ}
  {K : KnotBarSphere p₁ p₂} {pin : MatchedPin k K.bars} {S : VacuumSewing G K pin}

/-- The Lean interface of C10 excludes seed data on bar 03: its scalar ring is required to be
a domain. The field `matchedActive` is not otherwise tied to the pin. -/
theorem PolygonData.h03_ne_zero (M : PolygonData S) : M.matchedActive.h03 ≠ 0 := fun h =>
  have := subsingleton_final_of_h03 M.matchedActive
    (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests) h
  zero_ne_one (α := M.Af) (Subsingleton.elim _ _)

/-- The Lean interface of C10 excludes seed data on bar 12. -/
theorem PolygonData.h12_ne_zero (M : PolygonData S) : M.matchedActive.h12 ≠ 0 := fun h =>
  have := subsingleton_final_of_h12 M.matchedActive
    (Handles.MatchedArcs.cableTests M.cableOrdinaryTests M.matchedTests) h
  zero_ne_one (α := M.Af) (Subsingleton.elim _ _)

end Interface

end ExoticS4.Spikes.SeedDifferential
