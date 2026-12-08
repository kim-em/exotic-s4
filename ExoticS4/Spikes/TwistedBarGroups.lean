import ExoticS4.Spikes.TwistedUnknotBar
import ExoticS4.Spikes.ProductBar

/-!
# Matched characters of the twisted unknot family

The sphere `X(w₀₃, w₁₂, w₄₅)` of `blueprint/spikes/X-twisted-unknot-family.md` has the unknot
bar with `w_j` full twists in handle position `j`: the bar group is free on the two self
meridians `a`, `b`, the meridian of the pair of strands is `ab`, the longitude is `(ab) ^ w_j`
and the external circle is `[a, (ab) ^ w_j]` (X 857–884 with `λ = μ ^ w`). For `w = 1` this is
the product bar of `ExoticS4.Spikes.ProductBar`, up to conjugating the external circle.

* `polygonMatched_equations`: polygon-matched representations satisfy the matching equations
  X (3.6) in bars `03` and `12`, and the same equation in bar `45`, with longitude parameters
  `S_{w-1}(c)²` in the free meridian traces `c`.
* `MatchedPinData.h_eq`, `MatchedPinData.H'_eq`: the longitude parameters of a pin on these
  bars are `S_{w-1}(c)²`.
* `polygonMatched_zero`: a twist number zero forces the trace of the polygon through that
  external circle to be `2`.
* `isEmpty_matchedPinData`: there is no pin when `w₀₃ = 0` or `w₁₂ = 0`. These are the cases
  in which the sphere is `X(0, 0, 0)` and every polygon torus bounds a solid torus.
-/

noncomputable section

namespace ExoticS4.TwistedUnknotBar

open Matrix
open scoped commutatorElement
open ExoticS4.Spikes.ProductBar (ga gb)

local notation "F₂" => FreeGroup (Fin 2)
local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

/-- The bar groups of the sphere `X(w 0, w 1, w 2)`. -/
def barGroups (w : Fin 3 → ℤ) : BarGroups where
  H _ := F₂
  grp _ := inferInstance
  selfA _ := ga
  selfB _ := gb
  ext i := ⁅ga, (ga * gb) ^ w i⁆
  long i := (ga * gb) ^ w i
  long_comm i := (Commute.refl _).zpow_left _
  piece _ _ := F₂
  pieceGrp _ _ := inferInstance
  incl _ _ := MonoidHom.id _
  generated i := by
    exact eq_top_iff.mpr (le_trans
      (le_of_eq (MonoidHom.range_eq_top.mpr Function.surjective_id).symm)
      (le_iSup (fun _ : Fin 3 => (MonoidHom.id F₂).range) 0))
  self_mem _ := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  meridian_mem _ _ := ⟨_, rfl⟩
  long_mem _ _ := ⟨_, rfl⟩
  gluingMeridian _ := ga * gb
  gluingMeridian_mem _ := ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  handle_surjective := Function.surjective_id
  normallyGenerated _ := by
    rw [eq_top_iff, ← FreeGroup.closure_range_of (Fin 2)]
    refine le_trans (Subgroup.closure_mono ?_) Subgroup.closure_le_normalClosure
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp

variable {R : Type*} [CommRing R]

/-- The squared trace of a power: `tr (N ^ w)² - 4 = S_{w-1}(tr N)² (tr N² - 4)`. -/
theorem trace_zpow_sq (N : SL₂ R) (w : ℤ) :
    ((N ^ w : SL₂ R) : Matrix (Fin 2) (Fin 2) R).trace ^ 2 - 4 =
      σ (N : Matrix (Fin 2) (Fin 2) R).trace (w - 1) ^ 2 *
        ((N : Matrix (Fin 2) (Fin 2) R).trace ^ 2 - 4) := by
  have h := zpow_eq N w
  have hd := (N ^ w).det_coe
  have hN := N.det_coe
  rw [h, Matrix.det_fin_two] at hd
  rw [Matrix.det_fin_two] at hN
  rw [h]
  simp only [Matrix.trace_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne, smul_eq_mul, ne_eq, Fin.isValue, zero_ne_one, one_ne_zero,
    not_false_eq_true, mul_one, mul_zero, sub_zero] at hd ⊢
  linear_combination 4 * hd - 4 * σ (N.val 0 0 + N.val 1 1) (w - 1) ^ 2 * hN

variable {k : Type} [Field k]

/-- Polygon-matched representations of the twisted bars satisfy the matching equations
X (3.6), in all three bars, with longitude parameters `S_{w-1}(c)²` in the free meridian
traces `c = tr ρ(ab)`. -/
theorem polygonMatched_equations (w : Fin 3 → ℤ) (ρ : ∀ _ : Fin 3, F₂ →* SL₂ k) (t : Fin 4 → k)
    (hm : PolygonMatched (barGroups w) (fun i g => (ρ i g).val.trace) t) :
    t 0 - 2 = σ (ρ 0 (ga * gb)).val.trace (w 0 - 1) ^ 2 *
        (t 0 ^ 2 + t 1 ^ 2 + (ρ 0 (ga * gb)).val.trace ^ 2 -
          (ρ 0 (ga * gb)).val.trace * t 0 * t 1 - 4) ∧
      t 1 - 2 = σ (ρ 1 (ga * gb)).val.trace (w 1 - 1) ^ 2 *
        (t 2 ^ 2 + t 3 ^ 2 + (ρ 1 (ga * gb)).val.trace ^ 2 -
          (ρ 1 (ga * gb)).val.trace * t 2 * t 3 - 4) ∧
      t 3 - 2 = σ (ρ 2 (ga * gb)).val.trace (w 2 - 1) ^ 2 *
        (t 2 ^ 2 + t 0 ^ 2 + (ρ 2 (ga * gb)).val.trace ^ 2 -
          (ρ 2 (ga * gb)).val.trace * t 2 * t 0 - 4) := by
  obtain ⟨⟨a0, b2, e0⟩, ⟨b0, e1⟩, ⟨a1, a2⟩, ⟨b1, e2⟩⟩ := hm
  have key (i : Fin 3) : (ρ i ⁅ga, (ga * gb) ^ w i⁆).val.trace =
      2 + σ (ρ i (ga * gb)).val.trace (w i - 1) ^ 2 *
        ((ρ i ga).val.trace ^ 2 + (ρ i gb).val.trace ^ 2 + (ρ i (ga * gb)).val.trace ^ 2 -
          (ρ i (ga * gb)).val.trace * (ρ i ga).val.trace * (ρ i gb).val.trace - 4) := by
    have := trace_twisted (ρ i ga) (ρ i gb) (w i)
    simpa only [map_commutatorElement, map_zpow, map_mul] using this
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  change (ρ 0 ga).val.trace = t 0 at a0
  change (ρ 0 gb).val.trace = t 1 at b0
  change (ρ 0 ⁅ga, (ga * gb) ^ w 0⁆).val.trace = t 0 at e0
  change (ρ 1 ga).val.trace = t 2 at a1
  change (ρ 1 gb).val.trace = t 3 at b1
  change (ρ 1 ⁅ga, (ga * gb) ^ w 1⁆).val.trace = t 1 at e1
  change (ρ 2 ga).val.trace = t 2 at a2
  change (ρ 2 gb).val.trace = t 0 at b2
  change (ρ 2 ⁅ga, (ga * gb) ^ w 2⁆).val.trace = t 3 at e2
  rw [a0, b0, e0] at k0
  rw [a1, b1, e1] at k1
  rw [a2, b2, e2] at k2
  exact ⟨by linear_combination k0, by linear_combination k1, by linear_combination k2⟩

/-- A twist number zero forces the trace of the polygon through that external circle to be
`2`: polygon `0` for bar `03`, polygon `1` for bar `12` and polygon `3` for bar `45`. -/
theorem polygonMatched_zero (w : Fin 3 → ℤ) (ρ : ∀ _ : Fin 3, F₂ →* SL₂ k) (t : Fin 4 → k)
    (hm : PolygonMatched (barGroups w) (fun i g => (ρ i g).val.trace) t) :
    (w 0 = 0 → t 0 = 2) ∧ (w 1 = 0 → t 1 = 2) ∧ (w 2 = 0 → t 3 = 2) := by
  obtain ⟨h0, h1, h3⟩ := polygonMatched_equations w ρ t hm
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, zero_sub, σ, Polynomial.Chebyshev.S_neg_one] at h0
    simpa [sub_eq_zero] using h0
  · rw [h, zero_sub, σ, Polynomial.Chebyshev.S_neg_one] at h1
    simpa [sub_eq_zero] using h1
  · rw [h, zero_sub, σ, Polynomial.Chebyshev.S_neg_one] at h3
    simpa [sub_eq_zero] using h3

variable [CharZero k]

/-- The longitude parameter of bar `03` at a pin is `S_{w-1}(c)²`. -/
theorem MatchedPinData.h_eq (w : Fin 3 → ℤ) (pin : MatchedPinData k (barGroups w)) :
    pin.h = σ pin.c (w 0 - 1) ^ 2 := by
  let ρ₀ : F₂ →* SL₂ k := pin.ρ 0
  have h : pin.h * (pin.c ^ 2 - 4) = (ρ₀ ((ga * gb) ^ w 0)).val.trace ^ 2 - 4 := pin.h_def
  have hc : (ρ₀ (ga * gb)).val.trace = pin.c := pin.tr_c
  rw [map_zpow, trace_zpow_sq, hc] at h
  exact mul_right_cancel₀ (sub_ne_zero.mpr pin.generic.1) h

/-- The longitude parameter of bar `12` at a pin is `S_{w-1}(C)²`. -/
theorem MatchedPinData.H'_eq (w : Fin 3 → ℤ) (pin : MatchedPinData k (barGroups w)) :
    pin.H' = σ pin.C (w 1 - 1) ^ 2 := by
  let ρ₁ : F₂ →* SL₂ k := pin.ρ 1
  have h : pin.H' * (pin.C ^ 2 - 4) = (ρ₁ ((ga * gb) ^ w 1)).val.trace ^ 2 - 4 := pin.H'_def
  have hc : (ρ₁ (ga * gb)).val.trace = pin.C := pin.tr_C
  rw [map_zpow, trace_zpow_sq, hc] at h
  exact mul_right_cancel₀ (sub_ne_zero.mpr pin.generic.2.2.1) h

/-- A pin needs both knot-position twist numbers nonzero (X 1153–1155: `h ≠ 0`, `H′ ≠ 0`). -/
theorem MatchedPinData.twist_ne_zero (w : Fin 3 → ℤ) (pin : MatchedPinData k (barGroups w)) :
    w 0 ≠ 0 ∧ w 1 ≠ 0 := by
  constructor
  · intro h
    apply pin.generic.2.1
    rw [MatchedPinData.h_eq, h, zero_sub, σ, Polynomial.Chebyshev.S_neg_one]
    simp
  · intro h
    apply pin.generic.2.2.2
    rw [MatchedPinData.H'_eq, h, zero_sub, σ, Polynomial.Chebyshev.S_neg_one]
    simp

/-- There is no pin on the members with `w₀₃ = 0` or `w₁₂ = 0`. These spheres are
diffeomorphic to `X(0, 0, 0)` and all their polygon tori bound solid tori. -/
theorem isEmpty_matchedPinData (w : Fin 3 → ℤ) (h : w 0 = 0 ∨ w 1 = 0) :
    IsEmpty (MatchedPinData k (barGroups w)) :=
  ⟨fun pin => h.elim (MatchedPinData.twist_ne_zero w pin).1 (MatchedPinData.twist_ne_zero w pin).2⟩

end ExoticS4.TwistedUnknotBar
