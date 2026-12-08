module

public import ExoticS4.Lib.Gluing.SweepAlgebra.VertexRealization
public import ExoticS4.Paper.Characters.SatelliteRealization

/-!
# Realization of a knot-bar point on the regular meridian locus

For the representation over the coordinate ring of X l.2130–2138, a point is
given on the smaller subring of ordinary traces. Its values on the three vertex
groups can be realized together on the presented satellite knot-bar group.
-/

@[expose] public section

namespace ExoticS4.Characters.SatelliteRealization

open KnotBar.Satellite PeripheralTrace SL2

namespace KnotBar

variable {π : Type*} [Group π] (μ : π)

/-- Map of the knot group into the free-pair amalgam of (2.6). -/
def knot : π →* Pi1.KnotBarGroup π μ :=
  (QuotientGroup.mk' _).comp Monoid.Coprod.inr

/-- Map of the free group on the self circles into the amalgam of (2.6). -/
def free : FreeGroup (Fin 2) →* Pi1.KnotBarGroup π μ :=
  (QuotientGroup.mk' _).comp Monoid.Coprod.inl

/-- The product of the self circles is the attached meridian. -/
theorem free_pair : free μ (FreeGroup.of 0 * FreeGroup.of 1) = knot μ μ := by
  have h : QuotientGroup.mk' (Subgroup.normalClosure {Pi1.knotBarRel π μ}) (Pi1.knotBarRel π μ) =
      1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  let q := QuotientGroup.mk' (Subgroup.normalClosure {Pi1.knotBarRel π μ})
  change q (Monoid.Coprod.inl (FreeGroup.of 0 * FreeGroup.of 1)) = q (Monoid.Coprod.inr μ)
  apply mul_inv_eq_one.mp
  rw [← map_inv, ← map_mul]
  exact h

end KnotBar

variable {L T A k : Type*} [Group L] [Group T] [CommRing A] [Field k]

local notation "SL" R => Matrix.SpecialLinearGroup (Fin 2) R

/-- The exceptional external word is determined at a point of the trace ring
by the four vertex traces of `a`, `b`, `ab` and the longitude. Its polynomial
identity over the original ring clears two powers of the meridian discriminant. -/
theorem external_trace_at_point (S : Subring A) (ψ : S →+* k) (a b l : SL A) (a' b' l' : SL k)
    (hc : Commute l (a * b)) (hc' : Commute l' (a' * b'))
    (hx : tr a ∈ S) (hy : tr b ∈ S) (hm : tr (a * b) ∈ S) (hl : tr l ∈ S)
    (hd : tr (a * l * a⁻¹ * l⁻¹) ∈ S)
    (ex : tr a' = ψ ⟨_, hx⟩) (ey : tr b' = ψ ⟨_, hy⟩)
    (em : tr (a' * b') = ψ ⟨_, hm⟩) (el : tr l' = ψ ⟨_, hl⟩)
    (hreg : tr (a' * b') ^ 2 ≠ 4) :
    tr (a' * l' * a'⁻¹ * l'⁻¹) = ψ ⟨_, hd⟩ := by
  let x : S := ⟨_, hx⟩
  let y : S := ⟨_, hy⟩
  let m : S := ⟨_, hm⟩
  let t : S := ⟨_, hl⟩
  let d : S := ⟨_, hd⟩
  have hS : (m ^ 2 - 4) ^ 2 * (d - 2) =
      (m ^ 2 - 4) * (t ^ 2 - 4) * (x ^ 2 + y ^ 2 + m ^ 2 - m * x * y - 4) :=
    Subtype.ext (external_trace_cleared a b l hc)
  have h := congrArg (fun z => ψ z) hS
  simp only [map_mul, map_sub, map_pow, map_ofNat, map_add, x, y, m, t, ← ex, ← ey, ← em, ← el] at h
  have he := (external_trace_cleared a' b' l' hc').trans h.symm
  have hcanc := mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hreg)) he
  exact sub_left_inj.mp hcanc

section Vertices

variable [IsAlgClosed k] [CharZero k]
variable (mD mJ lJ : L) (mT lT : T)

local notation "ιL" => link mJ lJ mT lT
local notation "ιT" => companion mJ lJ mT lT
local notation "ιK" => KnotBar.knot (ιL mD)
local notation "ιF" => KnotBar.free (ιL mD)

/-- Simultaneous realization of all ordinary vertex traces of the knot bar
at a single point of the trace subring (X l.2132–2136). -/
theorem exists_vertex_rep_at_point (u : BarGroupOf mD mJ lJ mT lT →* SL A)
    (S : Subring A) (ψ : S →+* k)
    (hL : ∀ g, tr (u (ιK (ιL g))) ∈ S) (hT : ∀ g, tr (u (ιK (ιT g))) ∈ S)
    (hF : ∀ g, tr (u (ιF g)) ∈ S) (hJ : Commute mJ lJ) (hC : Commute lT mT)
    (hregJ : ψ ⟨_, hL lJ⟩ ^ 2 ≠ 4) (hregD : ψ ⟨_, hL mD⟩ ^ 2 ≠ 4) :
    ∃ R : BarGroupOf mD mJ lJ mT lT →* SL k,
      (∀ g, tr (R (ιK (ιL g))) = ψ ⟨_, hL g⟩) ∧
      (∀ g, tr (R (ιK (ιT g))) = ψ ⟨_, hT g⟩) ∧
      ∀ g, tr (R (ιF g)) = ψ ⟨_, hF g⟩ := by
  obtain ⟨rL, _, htL⟩ := SweepAlgebra.RankTwoTrace.exists_specialLinearRep_of_matrix_point
    ((u.comp ιK).comp ιL) S hL ψ
  obtain ⟨rT, _, htT⟩ := SweepAlgebra.RankTwoTrace.exists_specialLinearRep_of_matrix_point
    ((u.comp ιK).comp ιT) S hT ψ
  obtain ⟨rF, _, htF⟩ := SweepAlgebra.RankTwoTrace.exists_specialLinearRep_of_matrix_point
    (u.comp ιF) S hF ψ
  change ∀ g, tr (rL g) = ψ ⟨_, hL g⟩ at htL
  change ∀ g, tr (rT g) = ψ ⟨_, hT g⟩ at htT
  change ∀ g, tr (rF g) = ψ ⟨_, hF g⟩ at htF
  have eq_point {x y : BarGroupOf mD mJ lJ mT lT} (h : x = y)
      (hx : tr (u x) ∈ S) (hy : tr (u y) ∈ S) :
      ψ ⟨_, hx⟩ = ψ ⟨_, hy⟩ := congrArg ψ (Subtype.ext (congrArg (fun z => tr (u z)) h))
  have mer := meridian_eq mJ lJ mT lT
  have lon := longitude_eq mJ lJ mT lT
  have torus : ιL (lJ * mJ) = ιT (mT * lT) := by rw [map_mul, map_mul, mer, lon]
  obtain ⟨rK, C, hkL, hkT⟩ := exists_satellite_rep mJ lJ mT lT hJ hC rL rT
    ((htL lJ).trans ((eq_point (congrArg ιK lon) _ _).trans (htT mT).symm))
    ((htL mJ).trans ((eq_point (congrArg ιK mer) _ _).trans (htT lT).symm))
    ((htL _).trans ((eq_point (congrArg ιK torus) _ _).trans (htT _).symm))
    (by rw [htL]; exact hregJ)
  have hmer : tr (rK (ιL mD)) = tr (rF (FreeGroup.of 0 * FreeGroup.of 1)) := by
    rw [hkL]
    exact (htL _).trans ((eq_point (KnotBar.free_pair (ιL mD)).symm _ _).trans (htF _).symm)
  obtain ⟨R, D, hk, hf⟩ := exists_knotBar_rep (ιL mD) rK rF hmer
    (by rw [hkL, htL]; exact hregD)
  refine ⟨R, fun g => ?_, fun g => ?_, fun g => ?_⟩
  · rw [show R (ιK (ιL g)) = rK (ιL g) from hk _, hkL]
    exact htL g
  · rw [show R (ιK (ιT g)) = rK (ιT g) from hk _, hkT, trace_changeBasis]
    exact htT g
  · rw [show R (ιF g) = changeBasis D (rF g) from hf _, trace_changeBasis]
    exact htF g

variable (lD : L)

local notation "a₀" => ιF (FreeGroup.of 0)
local notation "b₀" => ιF (FreeGroup.of 1)
local notation "λ₀" => ιK (ιL lD)
local notation "d₀" => a₀ * λ₀ * a₀⁻¹ * λ₀⁻¹

/-- At the regular meridians, the knot-bar representation realizes the point
on the three vertex groups and on the exceptional external word `[a, λ]`.
Taking `lD` to be the inverse longitude also covers the other orientation. -/
theorem exists_knotBar_rep_at_point (u : BarGroupOf mD mJ lJ mT lT →* SL A)
    (S : Subring A) (ψ : S →+* k)
    (hL : ∀ g, tr (u (ιK (ιL g))) ∈ S) (hT : ∀ g, tr (u (ιK (ιT g))) ∈ S)
    (hF : ∀ g, tr (u (ιF g)) ∈ S) (hd : tr (u d₀) ∈ S)
    (hJ : Commute mJ lJ) (hC : Commute lT mT) (hlong : Commute lD mD)
    (hregJ : ψ ⟨_, hL lJ⟩ ^ 2 ≠ 4) (hregD : ψ ⟨_, hL mD⟩ ^ 2 ≠ 4) :
    ∃ R : BarGroupOf mD mJ lJ mT lT →* SL k,
      (∀ g, tr (R (ιK (ιL g))) = ψ ⟨_, hL g⟩) ∧
      (∀ g, tr (R (ιK (ιT g))) = ψ ⟨_, hT g⟩) ∧
      (∀ g, tr (R (ιF g)) = ψ ⟨_, hF g⟩) ∧ tr (R d₀) = ψ ⟨_, hd⟩ := by
  obtain ⟨R, tL, tT, tF⟩ := exists_vertex_rep_at_point mD mJ lJ mT lT u S ψ hL hT hF
    hJ hC hregJ hregD
  refine ⟨R, tL, tT, tF, ?_⟩
  have he : a₀ * b₀ = ιK (ιL mD) := by rw [← map_mul, KnotBar.free_pair]
  have hc : Commute λ₀ (a₀ * b₀) := he ▸ (hlong.map ιL).map ιK
  have hu : u a₀ * u b₀ = u (ιK (ιL mD)) := (u.map_mul _ _).symm.trans (congrArg u he)
  have hr : R a₀ * R b₀ = R (ιK (ιL mD)) := (R.map_mul _ _).symm.trans (congrArg R he)
  have hm : tr (u a₀ * u b₀) ∈ S := by rw [hu]; exact hL mD
  have hd' : tr (u a₀ * u λ₀ * (u a₀)⁻¹ * (u λ₀)⁻¹) ∈ S := by
    simpa only [map_mul, map_inv] using hd
  have hm' : tr (R a₀ * R b₀) = ψ ⟨_, hm⟩ :=
    (congrArg tr hr).trans ((tL mD).trans (congrArg ψ (Subtype.ext (congrArg tr hu.symm))))
  have ext := external_trace_at_point S ψ (u a₀) (u b₀) (u λ₀) (R a₀) (R b₀) (R λ₀)
    (by simpa only [map_mul] using hc.map u) (by simpa only [map_mul] using hc.map R)
    (hF _) (hF _) hm (hL _) hd' (tF _) (tF _) hm' (tL _)
    (by rw [hr, tL]; exact hregD)
  simpa only [map_mul, map_inv] using ext

end Vertices

end ExoticS4.Characters.SatelliteRealization
