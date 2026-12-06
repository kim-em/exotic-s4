module

public import ExoticS4.Paper.Characters.FiniteTrace
public import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! # Trace constancy for a pair of generators -/

public section

namespace ExoticS4.Characters

open SL2

local notation "SL₂" => Matrix.SpecialLinearGroup (Fin 2)

variable {R A G : Type*} [CommRing R] [CommRing A] [Algebra R A] [Group G]

/-- Every word in two generators and their inverses has trace in any subalgebra
containing the three Fricke coordinates. No irreducibility hypothesis is needed. -/
theorem trace_mem_of_mem_closure_pair (ρ : G →* SL₂ A) (S : Subalgebra R A) {a b w : G}
    (ha : tr (ρ a) ∈ S) (hb : tr (ρ b) ∈ S) (hab : tr (ρ (a * b)) ∈ S)
    (hw : w ∈ Subgroup.closure ({a, b} : Set G)) : tr (ρ w) ∈ S := by
  let g : Bool → G := fun i ↦ if i then b else a
  let word (l : List Bool) := (l.map g).prod
  have cons (i : Bool) (l : List Bool) : word (i :: l) = g i * word l := rfl
  have hn (l : List Bool) (h : l.Nodup) : tr ((l.map (ρ ∘ g)).prod) ∈ S := by
    have hlen := h.length_le_card
    simp only [Fintype.card_bool] at hlen
    cases l with
    | nil => simp
    | cons i l =>
      cases l with
      | nil =>
        cases i
        · simpa [g] using ha
        · simpa [g] using hb
      | cons j l =>
        cases l with
        | cons k l => simp at hlen
        | nil =>
          have hba : tr (ρ b * ρ a) ∈ S := by rwa [tr_mul_comm, ← map_mul]
          cases i <;> cases j <;> simp_all [g]
  have hpos (l : List Bool) : tr (ρ (word l)) ∈ S := by
    simpa [word, MonoidHom.map_list_prod, List.map_map] using trace_word_mem (ρ ∘ g) S hn l
  have H (w : G) (hw : w ∈ Subgroup.closure ({a, b} : Set G)) (l : List Bool) :
      tr (ρ (w * word l)) ∈ S := by
    induction hw using Subgroup.closure_induction_right generalizing l with
    | one => simpa using hpos l
    | mul_right u hu y hy ih =>
      rcases hy with rfl | hy
      · simpa [cons, g, mul_assoc] using ih (false :: l)
      · obtain rfl : y = b := hy
        simpa [cons, g, mul_assoc] using ih (true :: l)
    | mul_inv_cancel u hu y hy ih =>
      obtain ⟨i, rfl⟩ : ∃ i, y = g i := by
        rcases hy with rfl | hy
        · exact ⟨false, rfl⟩
        · exact ⟨true, hy⟩
      have hgi : tr (ρ (g i)) ∈ S := by cases i <;> first | exact ha | exact hb
      have hc (z : G) : tr (ρ (u * z * word l)) = tr (ρ (word l * u) * ρ z) := by
        simp only [map_mul]
        rw [tr_mul_comm (_ * _), mul_assoc]
      rw [hc, map_inv, tr_mul_inv]
      refine S.sub_mem (S.mul_mem ?_ hgi) ?_
      · rw [map_mul, tr_mul_comm, ← map_mul]
        exact ih l
      · rw [← hc, mul_assoc, ← cons]
        exact ih _
  simpa [word] using H w hw []

/-- When the three squared Fricke coordinates are constant, every rational squared trace
on the generated subgroup is constant. The signed traces may lie in an algebraic extension. -/
theorem square_trace_constant_of_mem_closure_pair {L E : Type*} [Field L] [Field E]
    [Algebra (RatFunc L) E] (ρ : G →* SL₂ E) {a b w : G}
    (htr : ∀ u ∈ ({a, b, a * b} : Set G),
      tr (ρ u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (hw : w ∈ Subgroup.closure ({a, b} : Set G)) {r : RatFunc L}
    (hr : algebraMap (RatFunc L) E r = tr (ρ w) ^ 2) : ∃ c : L, r = RatFunc.C c := by
  let φ := algebraMap (RatFunc L) E
  let : Algebra L E := (φ.comp RatFunc.C).toAlgebra
  let f : RatFunc L →ₐ[L] E := { φ with commutes' := fun _ ↦ rfl }
  let S := (algebraicClosure L E).toSubalgebra
  have H (u : G) (hu : u ∈ ({a, b, a * b} : Set G)) : tr (ρ u) ∈ S := by
    obtain ⟨c, hc⟩ := htr u hu
    apply mem_algebraicClosure_iff'.2 (IsIntegral.of_pow (n := 2) (by decide) ?_)
    rw [← hc]
    exact isIntegral_algebraMap
  have hw' := trace_mem_of_mem_closure_pair ρ S (H a (by simp)) (H b (by simp))
    (H (a * b) (by simp)) hw
  have hs : f r ∈ algebraicClosure L E := by
    change φ r ∈ S
    rw [hr]
    exact S.pow_mem hw' 2
  by_contra hn
  exact RatFunc.transcendental_of_ne_C r hn
    (mem_algebraicClosure_iff.mp ((map_mem_algebraicClosure_iff f).mp hs))

end ExoticS4.Characters
