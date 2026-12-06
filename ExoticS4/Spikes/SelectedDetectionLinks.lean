import ExoticS4.Paper.Characters.SelectedLinkBranch
import ExoticS4.Spikes.U04Periodic
import ExoticS4.Paper.Characters.Longitude

/-!
# The two generic mod-41 link characters of the ordered pin

For the signs and bar labels of X l.1353–1377, realize both links over a
common ambient field at independent word traces. One valuation selects the
two residue points. Only the seed computation uses the word periods.
-/

open ExoticS4.Characters ExoticS4.Characters.DoubleTwist IsLocalRing

namespace ExoticS4.Spikes.U04Periodic

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩
local instance : NeZero (2 : ZMod 41) := ⟨by decide⟩

/-- Signed scalar equations at the two actual detection primes (X l.1364–1377). -/
theorem detection_link_coordinates :
    LinkCoordinates (-558094) (32 : ZMod 41) 22 23 ∧
    LinkCoordinates (-40346) (22 : ZMod 41) 13 23 := by
  obtain ⟨h₁, h₂⟩ := residue_branches
  obtain ⟨hs, ht, hu, hv, _, _, _, ht₂, _, _, hr, _⟩ := h₁
  obtain ⟨hs', ht', hu', hv', _, _, _, ht₂', _, _, hr', _⟩ := h₂
  have transport {G : Type} [Group G] {x y u v : G} (e : x = y) (h : y * u * y⁻¹ = v) :
      x * u * x⁻¹ = v := e ▸ h
  exact ⟨LinkCoordinates.of_rep hs ht hu (hv.trans hu) (by decide)
      (transport detection_powers.1 hr),
    LinkCoordinates.of_rep hs' ht' hu' (hv'.trans hu') (by decide)
      (transport detection_powers.2 hr')⟩

/-- The selected link pair for the word trace x, with its signed relation,
specialized character and varying squared meridian trace (X l.1055–1090, 1507–1511). -/
structure SelectedLink {K : Type*} [Field K] [Algebra (ZMod 41) K] (V : ValuationSubring K)
    (x : K) (n : ℤ) (t₀ c₀ : ResidueField V) where
  /-- Integral product trace. -/
  t : V
  /-- Integral meridian trace. -/
  c : V
  /-- First link generator. -/
  u : Matrix.SpecialLinearGroup (Fin 2) K
  /-- Second link generator. -/
  v : Matrix.SpecialLinearGroup (Fin 2) K
  product_residue : residue V t = t₀
  meridian_residue : residue V c = c₀
  first_trace : SL2.tr u = c
  second_trace : SL2.tr v = c
  product_trace : SL2.tr (u * v⁻¹) = t
  word_trace : SL2.tr (w u v) = x
  relator : w u v ^ n * u * (w u v ^ n)⁻¹ = v
  meridian_varies : Transcendental (ZMod 41) (SL2.tr u ^ 2)
  commutator_regular : SL2.tr (u * v * u⁻¹ * v⁻¹) ≠ 2

private theorem selectedLink_of_residue {K : Type*} [Field K] [Algebra (ZMod 41) K]
    [IsAlgClosed K] {V : ValuationSubring K} {x : K} (s : V) (hx : (s : K) = x)
    (htrans : Transcendental (ZMod 41) x) {m : ℕ} {t₀ c₀ : ResidueField V}
    (h : LinkCoordinates (-((m : ℤ) + 1)) (residue V s) t₀ c₀)
    (hs : residue V s ≠ 2) (ht : t₀ ≠ 0) (ht₂ : t₀ ≠ 2) (hc : c₀ ^ 2 ≠ 4) :
    Nonempty (SelectedLink V x (-((m : ℤ) + 1)) t₀ c₀) := by
  obtain ⟨t, c, u, v, htr, hcr, hu, hv, htuv, hw, hr⟩ := lift_link_representation V s h hs ht ht₂ hc
  have ht2 : (t : K) ≠ 2 := by
    intro he
    have h2 : t = 2 := Subtype.val_injective he
    exact ht₂ (by simpa only [htr, map_ofNat] using congrArg (residue V) h2)
  have hcoords := LinkCoordinates.of_rep (hw.trans hx) htuv hu hv ht2 hr
  refine ⟨⟨t, c, u, v, htr, hcr, hu, hv, htuv, hw.trans hx, hr, ?_, ?_⟩⟩
  · rw [hu]
    exact hcoords.transcendental_meridian_sq htrans
  · intro he
    have he' := trace_commutator_eq hu hv
    rw [he, sub_self, htuv] at he'
    have h2 : x = 2 := by rw [hcoords.word, ← he', mul_zero, add_zero]
    exact htrans (h2 ▸ (by simpa only [map_ofNat] using
      (isAlgebraic_algebraMap (A := K) (2 : ZMod 41))))


/-- The ordered link zones have simultaneous generic matrix realizations for
any independent traces x₀,x₁. A common valuation selects the points
(32,22,23) and (22,13,23), in order (X l.1353–1377, 1507–1511). -/
private theorem exists_selected_link_seeds {K : Type*} [Field K] [Algebra (ZMod 41) K]
    [IsAlgClosed K]
    {x : Fin 2 → K} (hx : AlgebraicIndependent (ZMod 41) x) :
    ∃ (V : ValuationSubring K) (s : Fin 2 → V),
      Nonempty (ZMod 41 →+* ResidueField V) ∧ (∀ j, (s j : K) = x j) ∧
      residue V (s 0) = 32 ∧ residue V (s 1) = 22 ∧
      Nonempty (SelectedLink V (x 0) (-558094) 22 23) ∧
      Nonempty (SelectedLink V (x 1) (-40346) 13 23) := by
  obtain ⟨V, f, s, hval, hres⟩ := exists_valuation_of_parameters hx ![32, 22]
  let φ := (residue V).comp f
  have h₀ : residue V (s 0) = 32 := (hres 0).trans (map_ofNat φ 32)
  have h₁ : residue V (s 1) = 22 := (hres 1).trans (map_ofNat φ 22)
  have hn (a b : ℕ) (h : (a : ZMod 41) ≠ b) : (a : ResidueField V) ≠ b := by
    simpa only [map_natCast] using φ.injective.ne h
  refine ⟨V, s, ⟨φ⟩, hval, h₀, h₁, ?_, ?_⟩
  · apply selectedLink_of_residue (m := 558093) (s 0) (hval 0) (hx.transcendental 0)
    · simpa only [h₀, Nat.cast_ofNat, Int.reduceAdd, map_ofNat] using
        detection_link_coordinates.1.map φ
    · exact h₀ ▸ hn 32 2 (by decide)
    · simpa only [Nat.cast_zero, Nat.cast_ofNat] using hn 22 0 (by decide)
    · exact hn 22 2 (by decide)
    · simpa only [map_pow, map_ofNat] using φ.injective.ne (by decide : (23 : ZMod 41) ^ 2 ≠ 4)
  · apply selectedLink_of_residue (m := 40345) (s 1) (hval 1) (hx.transcendental 1)
    · simpa only [h₁, Nat.cast_ofNat, Int.reduceAdd, map_ofNat] using
        detection_link_coordinates.2.map φ
    · exact h₁ ▸ hn 22 2 (by decide)
    · simpa only [Nat.cast_zero, Nat.cast_ofNat] using hn 13 0 (by decide)
    · exact hn 13 2 (by decide)
    · simpa only [map_pow, map_ofNat] using φ.injective.ne (by decide : (23 : ZMod 41) ^ 2 ≠ 4)

/-- The polynomial for the signed longitude trace (X l.1082–1090, 1353–1377). -/
noncomputable def selectedLongitudeTrace {R : Type*} [CommRing R] (n : ℤ) (s t : R) : R :=
  2 + ((Polynomial.Chebyshev.S R (n - 1)).eval s) ^ 2 * (s - 2) *
    (s - 2 + 4 * t ^ 2 - t ^ 4)

private theorem map_selectedLongitudeTrace {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (n : ℤ) (s t : A) :
    f (selectedLongitudeTrace n s t) = selectedLongitudeTrace n (f s) (f t) := by
  simp only [selectedLongitudeTrace, map_add, map_ofNat, map_pow, map_mul, map_sub,
    ← Polynomial.eval_map_apply f, Polynomial.Chebyshev.map_S]

/-- The double-twist longitude as the crossing-circle commutator (X l.1033–1046). -/
theorem longitude_word_eq {G : Type*} [Group G] (u v : G) (n : ℤ) :
    w v u ^ n * w u v ^ n =
      ((u⁻¹ * v) ^ 2)⁻¹ * (w u v ^ n)⁻¹ * (u⁻¹ * v) ^ 2 * w u v ^ n := by
  let d := (u⁻¹ * v) ^ 2
  have he : w v u = d⁻¹ * (w u v)⁻¹ * (d⁻¹)⁻¹ := by
    simp only [w, d, pow_two, mul_inv_rev, inv_inv]
    group
  rw [he, conj_zpow, inv_zpow, inv_inv]

private theorem parameter_at_signed_seed {K : Type*} [Field K]
    {u v : Matrix.SpecialLinearGroup (Fin 2) K} {s t c H : K} {n m : ℤ}
    (hs : SL2.tr (w u v) = s) (ht : SL2.tr (u * v⁻¹) = t)
    (hu : SL2.tr u = c) (hv : SL2.tr v = SL2.tr u) (he : w u v ^ n = w u v ^ m)
    (hh : SL2.tr (((u⁻¹ * v) ^ 2)⁻¹ * (w u v ^ m)⁻¹ * (u⁻¹ * v) ^ 2 * w u v ^ m) ^ 2 - 4 =
      H * (SL2.tr u ^ 2 - 4)) : selectedLongitudeTrace n s t ^ 2 - 4 = H * (c ^ 2 - 4) := by
  have hl : SL2.tr (w v u ^ n * w u v ^ n) = selectedLongitudeTrace n s t := by
    simpa only [selectedLongitudeTrace, hs, ht] using longitude_trace u v hv.symm n
  rwa [← hl, longitude_word_eq, he, ← hu]

/-- The longitude parameters at the certified characters use the full signed
exponents. The period is used only after evaluation (X l.1364–1377). -/
theorem detection_longitude_parameters :
    selectedLongitudeTrace (-558094) (32 : ZMod 41) 22 ^ 2 - 4 = 16 * (23 ^ 2 - 4) ∧
    selectedLongitudeTrace (-40346) (22 : ZMod 41) 13 ^ 2 - 4 = 31 * (23 ^ 2 - 4) := by
  obtain ⟨h₁, h₂⟩ := residue_branches
  obtain ⟨hs, ht, hu, hv, _, _, _, _, _, _, _, _, _, _, hh, _⟩ := h₁
  obtain ⟨hs', ht', hu', hv', _, _, _, _, _, _, _, _, _, _, hh', _⟩ := h₂
  exact ⟨parameter_at_signed_seed hs ht hu hv detection_powers.1 hh,
    parameter_at_signed_seed hs' ht' hu' hv' detection_powers.2 hh'⟩

/-- The matching parameter h in (3.5), using the preferred longitude at the
actual signed twist (X l.1082–1090, 1353–1377). -/
noncomputable def SelectedLink.parameter {K : Type*} [Field K] [Algebra (ZMod 41) K]
    {V : ValuationSubring K} {x : K} {n : ℤ} {t₀ c₀ : ResidueField V}
    (M : SelectedLink V x n t₀ c₀) : K :=
  (SL2.tr (w M.v M.u ^ n * w M.u M.v ^ n) ^ 2 - 4) / (SL2.tr M.u ^ 2 - 4)

private theorem SelectedLink.has_parameter {K : Type*} [Field K] [Algebra (ZMod 41) K]
    {V : ValuationSubring K} {n : ℤ} {t₀ c₀ H : ResidueField V} (s : V) {x : K}
    (hx : (s : K) = x) (M : SelectedLink V x n t₀ c₀)
    (h : selectedLongitudeTrace n (residue V s) t₀ ^ 2 - 4 = H * (c₀ ^ 2 - 4))
    (hc : c₀ ^ 2 ≠ 4) (hH : H ≠ 0) :
    ∃ b : Vˣ, residue V b = H ∧ ((b : V) : K) = M.parameter := by
  let d := M.c ^ 2 - 4
  let l := selectedLongitudeTrace n s M.t
  have hd : IsUnit d := (residue_ne_zero_iff_isUnit _).mp (by
    simpa only [d, map_sub, map_pow, map_ofNat, M.meridian_residue] using sub_ne_zero.mpr hc)
  let b : V := (l ^ 2 - 4) * ↑hd.unit⁻¹
  have hb : residue V b = H := by
    simp only [b, l, d, map_mul, map_sub, map_pow, map_ofNat, map_selectedLongitudeTrace,
      M.product_residue, map_units_inv, hd.unit_spec, M.meridian_residue, h]
    exact mul_inv_cancel_right₀ (sub_ne_zero.mpr hc) H
  have hunit : IsUnit b := (residue_ne_zero_iff_isUnit _).mp (hb ▸ hH)
  refine ⟨hunit.unit, by simpa only [hunit.unit_spec] using hb, ?_⟩
  rw [hunit.unit_spec]
  have hl : SL2.tr (w M.v M.u ^ n * w M.u M.v ^ n) = V.subtype l := by
    rw [map_selectedLongitudeTrace]
    change _ = selectedLongitudeTrace n (s : K) (M.t : K)
    simpa only [selectedLongitudeTrace, M.word_trace, M.product_trace, hx] using
      longitude_trace M.u M.v (M.first_trace.trans M.second_trace.symm) n
  change V.subtype b = _
  simp only [b, SelectedLink.parameter, hl, M.first_trace, map_mul, map_sub, map_pow, map_ofNat,
    map_units_inv, hd.unit_spec, d, div_eq_mul_inv]
  rfl

/-- The two generic link zones of the detection pin, with the selected residues
of the conic parameters. The Hasse–Weil step of X l.1537–1545 can use these
matrix families at independent generic word traces (X l.1353–1377). -/
theorem exists_selected_detection_links {K : Type*} [Field K] [Algebra (ZMod 41) K] [IsAlgClosed K]
    {x : Fin 2 → K} (hx : AlgebraicIndependent (ZMod 41) x) :
    ∃ (V : ValuationSubring K) (s : Fin 2 → V)
      (M : SelectedLink V (x 0) (-558094) 22 23) (N : SelectedLink V (x 1) (-40346) 13 23)
      (b B : Vˣ), (∀ j, (s j : K) = x j) ∧ residue V (s 0) = 32 ∧ residue V (s 1) = 22 ∧
      residue V b = 16 ∧ ((b : V) : K) = M.parameter ∧
      residue V B = 31 ∧ ((B : V) : K) = N.parameter := by
  obtain ⟨V, s, ⟨φ⟩, hval, h₀, h₁, ⟨M⟩, ⟨N⟩⟩ := exists_selected_link_seeds hx
  have hc : (23 : ResidueField V) ^ 2 ≠ 4 := by
    simpa only [map_pow, map_ofNat] using φ.injective.ne (by decide : (23 : ZMod 41) ^ 2 ≠ 4)
  obtain ⟨b, hb, hb'⟩ := M.has_parameter (s 0) (hval 0) (H := 16) (by
    simpa only [h₀, map_sub, map_pow, map_mul, map_ofNat, map_selectedLongitudeTrace] using
      congrArg φ detection_longitude_parameters.1) hc (by
    simpa only [map_ofNat, map_zero] using φ.injective.ne (by decide : (16 : ZMod 41) ≠ 0))
  obtain ⟨B, hB, hB'⟩ := N.has_parameter (s 1) (hval 1) (H := 31) (by
    simpa only [h₁, map_sub, map_pow, map_mul, map_ofNat, map_selectedLongitudeTrace] using
      congrArg φ detection_longitude_parameters.2) hc (by
    simpa only [map_ofNat, map_zero] using φ.injective.ne (by decide : (31 : ZMod 41) ≠ 0))
  exact ⟨V, s, M, N, b, B, hval, h₀, h₁, hb, hb', hB, hB'⟩

/-- The generic field for the two link bars before the two free conic
parameters are adjoined (X l.1353–1377). -/
abbrev DetectionLinkField := AlgebraicClosure (FractionRing (MvPolynomial (Fin 2) (ZMod 41)))

/-- The coordinate traces of the two bars in the explicit generic field
meet the independence hypothesis of `exists_selected_detection_links` (X l.1377–1404). -/
theorem independent_detection_link_traces :
    ∃ x : Fin 2 → DetectionLinkField, AlgebraicIndependent (ZMod 41) x := by
  let A := MvPolynomial (Fin 2) (ZMod 41)
  let F := FractionRing A
  let f := IsScalarTower.toAlgHom (ZMod 41) A F
  let g := IsScalarTower.toAlgHom (ZMod 41) F DetectionLinkField
  exact ⟨_, ((MvPolynomial.algebraicIndependent_X (Fin 2) (ZMod 41)).map'
    (f := f) (IsFractionRing.injective A F)).map' (f := g) g.injective⟩

end ExoticS4.Spikes.U04Periodic
