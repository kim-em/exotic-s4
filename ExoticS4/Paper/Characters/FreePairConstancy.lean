module

public import ExoticS4.Paper.Characters.FiniteTrace
public import ExoticS4.Paper.Manifold.SatelliteBarGroups
public import ExoticS4.Paper.MatchedPin
public import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Constant external characters on the free pairs

At X 1308–1313, constancy of the squared traces of two generators and their
product controls the rational squared traces of every word in these generators.
-/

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

private theorem freePair_image_mem (j : FreeGroup (Fin 2) →* G) (w : FreeGroup (Fin 2)) :
    j w ∈ Subgroup.closure ({j (FreeGroup.of 0), j (FreeGroup.of 1)} : Set G) := by
  let H := Subgroup.closure ({j (FreeGroup.of 0), j (FreeGroup.of 1)} : Set G)
  have he : ⊤ ≤ H.comap j := by
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    change j (FreeGroup.of i) ∈ H
    apply Subgroup.subset_closure
    fin_cases i <;> simp
  exact he (Subgroup.mem_top w)

open KnotBar.Satellite

variable {L E : Type} [Field L] [Field E] [Algebra (RatFunc L) E]
variable (p₁ p₂ : ℕ) (hp₁ : Odd p₁) (hp₂ : Odd p₂)

local notation "B" => satelliteBarGroups p₁ p₂ hp₁ hp₂

/-- On each concrete knot bar, all squared traces of its free-pair constituent are
constant once the squared traces of the two marked self circles and their product are fixed. -/
theorem satellite_free_pair_square_trace_constant (i : Fin 2) (ρ : (B).H i.castSucc →* SL₂ E)
    (htr : ∀ u ∈ ({(B).selfA i.castSucc, (B).selfB i.castSucc,
      (B).selfA i.castSucc * (B).selfB i.castSucc} : Set ((B).H i.castSucc)),
      tr (ρ u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (w : (B).piece i.castSucc 0) {r : RatFunc L}
    (hr : algebraMap (RatFunc L) E r = tr (ρ ((B).incl i.castSucc 0 w)) ^ 2) :
    ∃ c : L, r = RatFunc.C c := by
  apply square_trace_constant_of_mem_closure_pair ρ htr _ hr
  fin_cases i
  · exact freePair_image_mem (satelliteFreeIncl p₁) w
  · exact freePair_image_mem (satelliteFreeIncl p₂) w

/-- On the concrete product bar the marked self circles freely generate the whole
handlebody group. Thus the same three constants control every external word on bar 45. -/
theorem satellite_bar45_external_square_trace_constant (ρ : (B).H 2 →* SL₂ E)
    (htr : ∀ u ∈ ({(B).selfA 2, (B).selfB 2, (B).selfA 2 * (B).selfB 2} : Set ((B).H 2)),
      tr (ρ u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (w : ExternalWord B 2) {r : RatFunc L}
    (hr : algebraMap (RatFunc L) E r = tr (ρ w.eval) ^ 2) : ∃ c : L, r = RatFunc.C c := by
  apply square_trace_constant_of_mem_closure_pair ρ htr _ hr
  exact freePair_image_mem (MonoidHom.id (FreeGroup (Fin 2))) w.eval

/-- For the concrete three bars, constancy of the squared trace triples and of the two
link and two companion characters implies constancy of the entire external character.
The polygon equalities identify the remaining two external circles with self circles. -/
theorem satellite_external_family_constant (ρ : ∀ i, (B).H i →* SL₂ E)
    (r : ∀ i, ExternalWord B i → RatFunc L) (t : Fin 4 → E)
    (hr : ∀ i w, algebraMap (RatFunc L) E (r i w) = tr (ρ i w.eval) ^ 2)
    (hm : PolygonMatched B (fun i u ↦ tr (ρ i u) ^ 2) t)
    (htr : ∀ i, ∀ u ∈ ({(B).selfA i, (B).selfB i, (B).selfA i * (B).selfB i} : Set ((B).H i)),
      tr (ρ i u) ^ 2 ∈ ((algebraMap (RatFunc L) E).comp RatFunc.C).range)
    (hpieces : ∀ (i j : Fin 2) (u : (B).piece i.castSucc j.succ),
      ∃ c : L, r i.castSucc (.piece j.succ u) = RatFunc.C c) :
    ∀ i w, ∃ c : L, r i w = RatFunc.C c := by
  intro i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · intro w
    exact satellite_bar45_external_square_trace_constant p₁ p₂ hp₁ hp₂ (ρ 2) (htr 2) w (hr 2 w)
  · intro w
    cases w with
    | piece n u =>
      revert u
      refine Fin.cases ?_ (fun n ↦ hpieces j n) n
      intro u
      exact satellite_free_pair_square_trace_constant p₁ p₂ hp₁ hp₂ j (ρ j.castSucc) (htr _) u
        (hr _ (.piece 0 u))
    | circle =>
      fin_cases j
      · apply square_trace_constant_of_mem_closure_pair (ρ 0) (htr 0)
          (Subgroup.subset_closure (by simp : (B).selfA 0 ∈
            ({(B).selfA 0, (B).selfB 0} : Set ((B).H 0))))
        exact (hr 0 .circle).trans (hm.p0.2.2.trans hm.p0.1.symm)
      · apply square_trace_constant_of_mem_closure_pair (ρ 0) (htr 0)
          (Subgroup.subset_closure (by simp : (B).selfB 0 ∈
            ({(B).selfA 0, (B).selfB 0} : Set ((B).H 0))))
        exact (hr 1 .circle).trans (hm.p1.2.trans hm.p1.1.symm)

end ExoticS4.Characters
