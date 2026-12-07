module

public import ExoticS4.Lib.Gluing.SweepGeometry
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Translating the auxiliary circle across the cut torus

F 2736–2745. For a Morse-position tangle only finiteness of the intersection
with each level is needed to find the starting gaps. A single gap must work
on a whole closed step of the subdivision, also at critical levels.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepGeometry

open Set
open scoped Topology

/-- The closed part of the torus collar between its two prescribed faces. -/
abbrev BandHeight := Icc (-(1 / 2) : ℝ) (1 / 2)

private theorem height_interior (s : BandHeight) : (s : ℝ) ∈ Ioo (-1 : ℝ) 1 :=
  ⟨lt_of_lt_of_le (by norm_num) s.property.1, lt_of_le_of_lt s.property.2 (by norm_num)⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] {T : ThomModel}
  {G : SweepGeometry M T} (p : G.LiftedPresentation) (t : Fin G.numCuts)

/-- Pairs of angular cut and height for which the entire starting circle
misses every colored wire (F 2736–2743). -/
def LiftedPresentation.freeCuts : Set (Circle × BandHeight) :=
  {z | ∀ y : Circle, ∀ i, G.collar t ((z.1, y), z.2.val) ∉ p.wire i}

theorem LiftedPresentation.isOpen_freeCuts : IsOpen (p.freeCuts t) := by
  let := G.charted
  let place (z : Circle × (Circle × BandHeight)) := G.collar t ((z.2.1, z.1), z.2.2.val)
  have hc : Continuous place := (G.collar t).toOpenPartialHomeomorph.continuousOn.comp_continuous
    (by fun_prop) (fun z => G.collar_source t ▸ ⟨mem_univ _, height_interior z.2.2⟩)
  have closed := isClosedMap_snd_of_compactSpace (place ⁻¹' ⋃ i, p.wire i)
    ((isClosed_iUnion_of_finite fun i => (p.compact i).isClosed).preimage hc)
  exact (show p.freeCuts t = (Prod.snd '' (place ⁻¹' ⋃ i, p.wire i))ᶜ by
    ext z
    simp [freeCuts, place, Set.mem_image, Prod.exists]).symm ▸ closed.isOpen_compl

/-- A closed subdivision of the whole band with a nonempty open angular
gap common to every level of each step. Only finite level sets are assumed
of the Morse presentation (F 2736–2745). -/
theorem LiftedPresentation.exists_band_gaps
    (hm : ∀ (s : BandHeight) i, (p.feet t s i).Finite) :
    ∃ u : ℕ → BandHeight, (u 0 : ℝ) = -(1 / 2) ∧ Monotone u ∧
      (∃ m, ∀ n ≥ m, (u n : ℝ) = 1 / 2) ∧
      ∀ n, ∃ U : Set Circle, IsOpen U ∧ U.Nonempty ∧
        U ×ˢ Icc (u n) (u (n + 1)) ⊆ p.freeCuts t := by
  have gaps (s : BandHeight) : ∃ (U : Set Circle) (V : Set BandHeight),
      IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ s ∈ V ∧ U ×ˢ V ⊆ p.freeCuts t := by
    let : Nontrivial Circle := ⟨⟨_, _, Circle.exp_pi_ne_one⟩⟩
    let : Infinite Circle := PreconnectedSpace.infinite
    obtain ⟨x, hx⟩ := ((finite_iUnion fun i => (hm s i).image Prod.fst)).exists_notMem
    have free : (x, s) ∈ p.freeCuts t := fun y i h =>
      hx (mem_iUnion.mpr ⟨i, ⟨(x, y), h, rfl⟩⟩)
    obtain ⟨U, V, hU, hV, hxu, hsv, h⟩ := isOpen_prod_iff.mp (p.isOpen_freeCuts t) x s free
    exact ⟨U, V, hU, hV, ⟨x, hxu⟩, hsv, h⟩
  choose U V hU hV ne hs hUV using gaps
  obtain ⟨u, h₀, mono, last, sub⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (by norm_num : -(1 / 2) ≤ (1 / 2 : ℝ)) hV (fun s _ => mem_iUnion.mpr ⟨s, hs s⟩)
  exact ⟨u, h₀, mono, last, fun n => (sub n).elim fun s h =>
    ⟨U s, hU s, ne s, (prod_mono_right h).trans (hUV s)⟩⟩

/-- A signed displacement small enough to stay in the prescribed open collar
for all centre heights between the band faces. -/
abbrev CableRadius := Ioo (-(1 / 4) : ℝ) (1 / 4)

private theorem coord_bound (r : CableRadius) {v : ℝ} (hv : |v| ≤ 1) : |(r : ℝ) * v| < 1 / 4 :=
  (abs_mul _ _).trans_lt ((mul_le_of_le_one_right (abs_nonneg _) hv).trans_lt
    (abs_lt.mpr r.property))

private theorem re_bound (z : Circle) : |(z : ℂ).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq z.norm_coe

private theorem im_bound (z : Circle) : |(z : ℂ).im| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq z.norm_coe

/-- Separate a power of the core in its normal disk by the real and
imaginary parts of the knot parameter. The angular centre traverses the
sweep circle while the transverse centre translates across the band
(F 2736–2743). -/
def cableCoordinates (d : ℤ) (r : CableRadius) (s : BandHeight) (x z : Circle) :
    (Circle × Circle) × ℝ :=
  ((x * Circle.exp (r.val * (z : ℂ).re), z ^ d), s.val + r.val * (z : ℂ).im)

omit [T2Space M] in
theorem cableCoordinates_mem (d : ℤ) (r : CableRadius) (s : BandHeight) (x z : Circle) :
    cableCoordinates d r s x z ∈ (G.collar t).source := by
  rw [G.collar_source]
  exact ⟨mem_univ _, by
    have h := abs_lt.mp (coord_bound r (im_bound z))
    have hs := s.property
    change -(1 : ℝ) < s.val + r.val * (z : ℂ).im ∧ s.val + r.val * (z : ℂ).im < 1
    constructor <;> linarith [hs.1, hs.2, h.1, h.2]⟩

/-- The whole translated movie is continuous in radius, transverse height,
sweep angle and knot parameter, including its zero-radius limit. -/
def cableMovie (d : ℤ) : C(CableRadius × BandHeight × Circle × Circle, M) :=
  letI := G.charted
  ⟨fun z => G.collar t (cableCoordinates d z.1 z.2.1 z.2.2.1 z.2.2.2),
    (G.collar t).toOpenPartialHomeomorph.continuousOn.comp_continuous
      (by unfold cableCoordinates; fun_prop) (fun z => cableCoordinates_mem t ..)⟩

omit [T2Space M] in
/-- At fixed height and sweep angle, the positive radial parallels form
an injective ribbon. Translation therefore carries a specified parallel
throughout the movie, also for a multiply covered longitude
(F 2704–2707, 2738–2743). -/
theorem cableMovie_ribbon {d : ℤ} {r u : CableRadius} (hr : 0 < r.val) (hu : 0 < u.val)
    (s : BandHeight) (x z w : Circle)
    (eq : cableMovie (G := G) t d (r, s, x, z) = cableMovie t d (u, s, x, w)) :
    r = u ∧ z = w := by
  have e := (G.collar t).injOn (cableCoordinates_mem t d r s x z)
    (cableCoordinates_mem t d u s x w) eq
  have re := mul_left_cancel (congrArg (fun v : (Circle × Circle) × ℝ => v.1.1) e :
    x * Circle.exp (r.val * (z : ℂ).re) = x * Circle.exp (u.val * (w : ℂ).re))
  have small (v : Circle) (a : CableRadius) : a.val * (v : ℂ).re ∈ Icc (-1 : ℝ) 1 :=
    abs_le.mp ((coord_bound a (re_bound v)).le.trans (by norm_num))
  have same := Circle.exp_injOn_Icc (by linarith [Real.pi_gt_three] : (1 : ℝ) - -1 < 2 * Real.pi)
    (small z r) (small w u) re
  have im := add_left_cancel (congrArg Prod.snd e :
    s.val + r.val * (z : ℂ).im = s.val + u.val * (w : ℂ).im)
  have h : (r.val : ℂ) * z.val = (u.val : ℂ) * w.val :=
    Complex.ext (by simpa using same) (by simpa using im)
  have radii : r.val = u.val := by
    simpa [norm_mul, abs_of_pos hr, abs_of_pos hu] using congrArg norm h
  obtain rfl : r = u := Subtype.ext radii
  exact ⟨rfl, Subtype.ext (Complex.ext (mul_left_cancel₀ hr.ne' same)
    (mul_left_cancel₀ hr.ne' im))⟩

/-- Every positive-radius frame is an embedded knot, including when the
longitudinal projection traverses the same circle several times
(F 2738–2742). -/
theorem cableMovie_embedded (d : ℤ) (r : CableRadius) (hr : 0 < r.val)
    (s : BandHeight) (x : Circle) :
    Topology.IsClosedEmbedding (fun z => cableMovie (G := G) t d (r, s, x, z)) :=
  Continuous.isClosedEmbedding (by fun_prop) (fun z w h => (cableMovie_ribbon t hr hr s x z w h).2)

/-- A common starting cut works at every sufficiently small radius throughout
the closed step. Thus the separated power can be moved in height while its
starting and finishing frames stay disjoint from the actual tangle, even at
a Morse critical level (F 2736–2744). -/
theorem LiftedPresentation.cable_clear_on_step (d : ℤ) (x : Circle) (a b : BandHeight)
    (gap : ∀ s ∈ Icc a b, (x, s) ∈ p.freeCuts t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (r : CableRadius), |r.val| < ε →
      ∀ s ∈ Icc a b, ∀ z i, cableMovie (G := G) t d (r, s, x, z) ∉ p.wire i := by
  let zero : CableRadius := ⟨0, by constructor <;> norm_num⟩
  let f (v : CableRadius × BandHeight × Circle) := cableMovie (G := G) t d (v.1, v.2.1, x, v.2.2)
  have hc : Continuous f := by unfold f; fun_prop
  let wires := ⋃ i, p.wire i
  have closed : IsClosed wires := isClosed_iUnion_of_finite fun i => (p.compact i).isClosed
  have clear : ({zero} : Set CableRadius) ×ˢ (Icc a b ×ˢ (univ : Set Circle)) ⊆ f ⁻¹' wiresᶜ := by
    rintro ⟨r, s, z⟩ ⟨hr, hs, _⟩ h
    obtain rfl : r = zero := hr
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact gap s hs (z ^ d) i (by simpa [f, cableMovie, cableCoordinates, zero] using hi)
  obtain ⟨U, V, hU, _, hu, hv, h⟩ := generalized_tube_lemma isCompact_singleton
    ((isClosed_Icc (a := a) (b := b)).isCompact.prod isCompact_univ)
    (closed.isOpen_compl.preimage hc) clear
  obtain ⟨ε, hp, sub⟩ := Metric.isOpen_iff.mp hU zero (hu rfl)
  exact ⟨ε, hp, fun r hr s hs z i hi => @h (r, s, z)
    ⟨sub (show r ∈ Metric.ball zero ε by
      simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, zero] using hr),
      hv (show (s, z) ∈ Icc a b ×ˢ univ from ⟨hs, mem_univ z⟩)⟩ (mem_iUnion.mpr ⟨i, hi⟩)⟩

/-- Choose the radius just once for the whole Morse band. On each closed
step the based sweep runs through the angle circle, starting and finishing at
the indicated cut. A second, smaller radial parallel uses the same gaps
(F 2704–2707, 2736–2745). -/
theorem LiftedPresentation.exists_cable_slide (d : ℤ)
    (hm : ∀ (s : BandHeight) i, (p.feet t s i).Finite) :
    ∃ (u : ℕ → BandHeight) (N : ℕ) (x : ℕ → Circle) (r : CableRadius),
      (u 0 : ℝ) = -(1 / 2) ∧ Monotone u ∧ (u N : ℝ) = 1 / 2 ∧ 0 < r.val ∧
      ∀ n < N, ∀ s ∈ Icc (u n) (u (n + 1)), ∀ (v : CableRadius), 0 < v.val → v.val ≤ r.val →
        ∀ z i, cableMovie (G := G) t d (v, s, x n, z) ∉ p.wire i := by
  obtain ⟨u, start, mono, ⟨N, stop⟩, gaps⟩ := p.exists_band_gaps t hm
  have localGap (n : ℕ) : ∃ (x : Circle) (ε : ℝ), 0 < ε ∧
      ∀ (r : CableRadius), |r.val| < ε → ∀ s ∈ Icc (u n) (u (n + 1)),
        ∀ z i, cableMovie (G := G) t d (r, s, x, z) ∉ p.wire i :=
    let ⟨_, _, ⟨x, hx⟩, sub⟩ := gaps n
    ⟨x, p.cable_clear_on_step t d x _ _ (fun s hs => sub ⟨hx, hs⟩)⟩
  choose x ε pos clear using localGap
  have small (m : ℕ) : ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∀ j < m, r < ε j := by
    induction m with
    | zero => exact ⟨1 / 8, by norm_num, by norm_num, fun j h => (Nat.not_lt_zero j h).elim⟩
    | succ m ih =>
      obtain ⟨r, hr, bound, before⟩ := ih
      exact ⟨min r (ε m / 2), lt_min hr (half_pos (pos m)), (min_le_left ..).trans_lt bound,
        fun j hj => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim
          (fun h => (min_le_left ..).trans_lt (before j h))
          (fun h => (min_le_right ..).trans_lt
            ((half_lt_self (pos m)).trans_eq (congrArg ε h.symm)))⟩
  obtain ⟨r, hr, bound, below⟩ := small N
  exact ⟨u, N, x, ⟨r, ⟨by linarith, bound⟩⟩, start, mono, stop N le_rfl, hr,
    fun n hn s hs v hv hvr => clear n v ((abs_of_pos hv).symm ▸ hvr.trans_lt (below n hn)) s hs⟩

end ExoticS4.SweepGeometry
