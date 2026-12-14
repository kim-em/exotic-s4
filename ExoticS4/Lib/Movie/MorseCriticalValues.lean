module

public import ExoticS4.Lib.Movie.MorseGraphReading

/-! # Morse templates with prescribed normal-fibre critical heights

The same quadratic sheet can have different critical heights on its nearby
normal fibres. A triangular change of coordinates on the ordered normal
space includes these heights in the local graph (F l.583–598).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.MorseModel

open Filter Set
open scoped ContDiff Topology

/-- The first graph coordinate is the critical height on the fibre with
ordered normal value `(n₀,n₁)` (F l.583–598). -/
def criticalValueCoordinates (δ : ℝ → ℝ) (hδ : Continuous δ) : E2 ≃ₜ ℝ × ℝ where
  toFun n := (n 0 + δ (n 1), n 1)
  invFun q := WithLp.toLp 2 ![q.1 - δ q.2, q.2]
  left_inv n := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  right_inv q := by simp
  continuous_toFun :=
    (((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).continuous).add
      (hδ.comp (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).continuous)).prodMk
      (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).continuous
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst.sub (hδ.comp continuous_snd)
    · exact continuous_snd

/-- Multiply the critical-value contribution by a cutoff while keeping
the second ordered normal coordinate (F l.583–598). -/
def normalWithCriticalValues (kind : Kind) (weight : ℝ) (δ : ℝ → ℝ) (p : Ambient) : E2 :=
  normal kind p - (weight * δ p.2.2) • EuclideanSpace.single 0 1

/-- Where the cutoff is zero the entire original defining equation is
recovered, including its values off the carrier (F l.596–598). -/
@[simp] theorem normalWithCriticalValues_zero_weight (kind : Kind) (δ : ℝ → ℝ) (p : Ambient) :
    normalWithCriticalValues kind 0 δ p = normal kind p := by
  simp [normalWithCriticalValues]

/-- The cutoff interpolation introduces no new zero sheets for any of
the three Morse models. It works on both round end collars and on the
four side collars of the saddle (F l.583–598). -/
theorem normalWithCriticalValues_eq_zero_iff (kind : Kind) (weight : ℝ) (δ : ℝ → ℝ)
    (hδ : δ 0 = 0) (p : Ambient) :
    normalWithCriticalValues kind weight δ p = 0 ↔ normal kind p = 0 := by
  have h₂ : normalWithCriticalValues kind weight δ p 1 = p.2.2 := by
    simp [normalWithCriticalValues, normal, EuclideanSpace.single]
  constructor
  · intro h
    have hz : p.2.2 = 0 := by simp [← h₂, h]
    simpa [normalWithCriticalValues, hz, hδ] using h
  · intro h
    have hz := ((normal_eq_zero_iff kind p).mp h).2
    simp [normalWithCriticalValues, hz, hδ, h]

/-- Read the ordered normal equation at the original movie height
(F l.583–598). -/
theorem graphDefiningMap_criticalValueCoordinates (kind : Kind) (δ : ℝ → ℝ)
    (hδ : Continuous δ) (p : Ambient) :
    graphDefiningMap kind (criticalValueCoordinates δ hδ).toOpenPartialHomeomorph p =
      normalWithCriticalValues kind 1 δ p := by
  change WithLp.toLp 2 ![p.1 - height kind p.2.1 - δ p.2.2, p.2.2] = _
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [normalWithCriticalValues, normal, EuclideanSpace.single]

/-- At fixed ordered normal coordinates the height is the standard Morse
quadratic plus its prescribed critical value. This formula applies to cups,
saddles and caps, with their respective indices (F l.583–598). -/
theorem graphDefiningMap_criticalValue_eq_iff (kind : Kind) (δ : ℝ → ℝ) (hδ : Continuous δ)
    (p : Ambient) (n : E2) :
    graphDefiningMap kind (criticalValueCoordinates δ hδ).toOpenPartialHomeomorph p = n ↔
      p.1 = (n 0 + δ (n 1)) + height kind p.2.1 ∧ p.2.2 = n 1 := by
  change (criticalValueCoordinates δ hδ).symm (p.1 - height kind p.2.1, p.2.2) = n ↔ _
  rw [Homeomorph.symm_apply_eq]
  change (p.1 - height kind p.2.1, p.2.2) = (n 0 + δ (n 1), n 1) ↔ _
  rw [Prod.mk.injEq, sub_eq_iff_eq_add]

namespace FramedGraphPlacement

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : SurfaceData (SlabSpace V)} {x : SlabSpace V}

/-- The zero-fibre graph centred at its actual critical height
(F l.583–598). -/
def graphAt (kind : Kind) (t : ℝ) (u : Domain) : Ambient :=
  (t + height kind u, u, 0)

/-- Every placed Morse graph contains the graph over a closed square of
positive side length (F l.583–598). -/
theorem exists_graphSquare {kind : Kind} (G : FramedGraphPlacement kind S x) :
    ∃ r : ℝ, 0 < r ∧
      MapsTo (graphAt kind x.1) {u | max |u.1| |u.2| ≤ r} G.chart.target := by
  have hzero : height kind 0 = 0 := by cases kind <;> simp [height]
  have hcenter : graphAt kind x.1 0 ∈ G.chart.target := by
    simpa [graphAt, hzero, G.center] using G.chart.map_source G.mem_source
  have hcontinuous : Continuous (graphAt kind x.1) :=
    (continuous_const.add (smooth_height kind).continuous).prodMk
      (continuous_id.prodMk continuous_const)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((G.chart.open_target.preimage hcontinuous).mem_nhds hcenter)
  refine ⟨r / 2, half_pos hr, fun u hu => hball ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, Real.dist_eq,
    sub_zero, sub_zero]
  exact (show max |u.1| |u.2| ≤ r / 2 from hu).trans_lt (half_lt_self hr)

/-- At any sufficiently close level the four side ports of the saddle
lie in the actual chart. The free coordinate in each standard side
chart is the other planar variable (F l.583–598, 698–713). -/
theorem exists_saddleSidePorts (G : FramedGraphPlacement .saddle S x) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : ℝ, |s| < r ^ 2 →
      ∀ a ∈ ({-r, r} : Set ℝ),
        ∀ u ∈ ({(a, s / a), (s / a, a)} : Set Domain),
          graphAt .saddle x.1 u ∈ G.chart.target ∧ height .saddle u = s ∧
            G.chart.symm (graphAt .saddle x.1 u) ∈ S.carrier := by
  obtain ⟨r, hr, hmap⟩ := G.exists_graphSquare
  refine ⟨r, hr, fun s hs a ha u hu => ?_⟩
  have ha' : |a| = r := by
    rcases mem_insert_iff.mp ha with ha | ha
    · simp [ha, abs_of_pos hr]
    · simp [mem_singleton_iff.mp ha, abs_of_pos hr]
  have hane : a ≠ 0 := by
    rintro rfl
    exact hr.ne' (by simpa using ha'.symm)
  have hs' : |s / a| ≤ r := by
    rw [abs_div, ha', div_le_iff₀ hr]
    simpa [pow_two] using hs.le
  have hq : max |u.1| |u.2| ≤ r ∧ height .saddle u = s := by
    rcases mem_insert_iff.mp hu with rfl | hu
    · refine ⟨max_le_iff.mpr ⟨ha'.le, hs'⟩, ?_⟩
      change a * (s / a) = s
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hane]
    · rw [mem_singleton_iff.mp hu]
      exact ⟨max_le_iff.mpr ⟨hs', ha'.le⟩, div_mul_cancel₀ s hane⟩
  have ht := hmap hq.1
  refine ⟨ht, hq.2, (G.reads _ (G.chart.map_target ht)).2.1.mpr ?_⟩
  rw [G.chart.right_inv ht]
  exact ⟨ht, rfl, rfl⟩

private theorem abs_roundHeight (birth : Bool) (u : Domain) :
    |height (if birth then .birth else .death) u| = u.1 ^ 2 + u.2 ^ 2 := by
  have h : 0 ≤ u.1 ^ 2 + u.2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  cases birth
  · change |-(u.1 ^ 2 + u.2 ^ 2)| = _
    rw [abs_neg, abs_of_nonneg h]
  · exact abs_of_nonneg h

/-- An arbitrary placed birth or death germ contains a compact disk with
its whole round boundary. Pulling back the disk recovers exactly the
carrier of the placed core over a small closed band (F l.583–598). -/
theorem exists_compactRoundDisk (birth : Bool)
    (G : FramedGraphPlacement (if birth then .birth else .death) S x) :
    let kind := if birth then Kind.birth else Kind.death
    ∃ ε : ℝ, 0 < ε ∧
      MapsTo (graphAt kind x.1) {u | u.1 ^ 2 + u.2 ^ 2 ≤ ε} G.chart.target ∧
      (traceOn G.placed (Icc (x.1 - ε) (x.1 + ε))).carrier =
        (G.chart.symm ∘ graphAt kind x.1) '' {u | u.1 ^ 2 + u.2 ^ 2 ≤ ε} := by
  intro kind
  have habs (u : Domain) : |height kind u| = u.1 ^ 2 + u.2 ^ 2 := abs_roundHeight birth u
  obtain ⟨r, hr, hwindow⟩ := G.exists_graphSquare
  let ε := (r / 2) ^ 2
  have hε : 0 < ε := sq_pos_of_pos (half_pos hr)
  have hmap : MapsTo (graphAt kind x.1) {u | u.1 ^ 2 + u.2 ^ 2 ≤ ε} G.chart.target := by
    intro u hu
    have hq : u.1 ^ 2 + u.2 ^ 2 ≤ (r / 2) ^ 2 := hu
    have h1 : |u.1| < r := by
      rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg u.2]
    have h2 : |u.2| < r := by
      rw [abs_lt]
      constructor <;> nlinarith [sq_nonneg u.1]
    exact hwindow (max_le_iff.mpr ⟨h1.le, h2.le⟩)
  refine ⟨ε, hε, hmap, Set.ext fun z => ?_⟩
  constructor
  · rintro ⟨⟨hz, _, hheight, hdepth⟩, hband⟩
    let u := (G.chart z).2.1
    have hu : u.1 ^ 2 + u.2 ^ 2 ≤ ε := by
      rw [← habs u, abs_le]
      have hh := (G.reads z hz).1
      have hband' : x.1 - ε ≤ z.1 ∧ z.1 ≤ x.1 + ε := hband
      change (G.chart z).1 = x.1 + height kind u at hheight
      constructor <;> linarith [hband'.1, hband'.2]
    have he : graphAt kind x.1 u = G.chart z :=
      Prod.ext hheight.symm (Prod.ext rfl hdepth.symm)
    exact ⟨u, hu, (congrArg G.chart.symm he).trans (G.chart.left_inv hz)⟩
  · rintro ⟨u, hu, rfl⟩
    have ht := hmap hu
    have hs := G.chart.map_target ht
    have hr := G.chart.right_inv ht
    refine ⟨⟨hs, ?_⟩, ?_⟩
    · change G.chart (G.chart.symm (graphAt kind x.1 u)) ∈
        (framedGraph kind G.normalChart x.1 G.chart.target).carrier
      rw [hr]
      exact ⟨ht, rfl, rfl⟩
    · have hh := (G.reads _ hs).1
      rw [hr] at hh
      change (G.chart.symm (graphAt kind x.1 u)).1 ∈ Icc (x.1 - ε) (x.1 + ε)
      rw [← hh]
      change x.1 - ε ≤ x.1 + height kind u ∧ x.1 + height kind u ≤ x.1 + ε
      have hh' := abs_le.mp ((habs u).symm ▸
        (show u.1 ^ 2 + u.2 ^ 2 ≤ ε from hu))
      constructor <;> linarith [hh'.1, hh'.2]

end FramedGraphPlacement

end ExoticS4.Movie.MorseModel
