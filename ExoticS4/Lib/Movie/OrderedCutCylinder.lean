/-
The intervening cylinder and its side band (F l.692–708).
-/
module

public import ExoticS4.Lib.Gluing.CutGeometry
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# The region between two cut graphs

In an ambient joining collar, normalize the actual region between ordered
cut graphs. The sheet can have critical points in this region. The two
end faces and the side over the boundary of the base are cut out of the
same surface, with the same defining map and, when supplied, the same lift.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie
namespace OrderedCutCylinder

open Set
open scoped Manifold ContDiff

variable {M : Type}

/-- The affine height change on the actual ambient product (F l.692–698). -/
def place (lower upper : M → ℝ) (p : M × ℝ) : M × ℝ :=
  (p.1, lower p.1 + p.2 * (upper p.1 - lower p.1))

@[simp] theorem place_zero (lower upper : M → ℝ) (x : M) :
    place lower upper (x, 0) = (x, lower x) := by
  simp [place]

@[simp] theorem place_one (lower upper : M → ℝ) (x : M) :
    place lower upper (x, 1) = (x, upper x) := by
  simp [place]

/-- Reversing time exchanges the two ends and keeps the same base point on
the external side (F l.693–706). -/
theorem place_reverse (lower upper : M → ℝ) (p : M × ℝ) :
    place upper lower (p.1, 1 - p.2) = place lower upper p :=
  Prod.ext rfl (by dsimp [place]; ring)

/-- The coordinate map is defined on an open continuation of the cylinder.
Nonzero width suffices for the diffeomorphism, including the reflected
coordinates used when reading from the opposite bank (F l.692–706). -/
def coordinates {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {lower upper : M → ℝ}
    (hl : ContMDiff I 𝓘(ℝ) ∞ lower) (hu : ContMDiff I 𝓘(ℝ) ∞ upper)
    (hne : ∀ x, upper x ≠ lower x) :
    (M × ℝ) ≃ₘ^∞⟮I.prod 𝓘(ℝ), I.prod 𝓘(ℝ)⟯ (M × ℝ) where
  toFun := place lower upper
  invFun := fun p => (p.1, (p.2 - lower p.1) / (upper p.1 - lower p.1))
  left_inv p := Prod.ext rfl (by
    dsimp [place]
    field_simp [sub_ne_zero.mpr (hne p.1)]
    ring)
  right_inv p := Prod.ext rfl (by
    dsimp [place]
    field_simp [sub_ne_zero.mpr (hne p.1)]
    ring)
  contMDiff_toFun := contMDiff_fst.prodMk <| (hl.comp contMDiff_fst).add
    (contMDiff_snd.mul ((hu.sub hl).comp contMDiff_fst))
  contMDiff_invFun := contMDiff_fst.prodMk <| (contMDiff_snd.sub (hl.comp contMDiff_fst)).div₀
    ((hu.sub hl).comp contMDiff_fst) (fun p => sub_ne_zero.mpr (hne p.1))

/-- The affine coordinate records both bank inequalities. The same test
serves over the whole base and over an external face (F l.692–706). -/
theorem place_mem_between {lower upper : M → ℝ} (hlt : ∀ x, lower x < upper x)
    (p : M × ℝ) :
    (lower p.1 ≤ (place lower upper p).2 ∧ (place lower upper p).2 ≤ upper p.1) ↔
      p.2 ∈ Icc (0 : ℝ) 1 := by
  have hpos := sub_pos.mpr (hlt p.1)
  change (lower p.1 ≤ lower p.1 + p.2 * (upper p.1 - lower p.1) ∧
    lower p.1 + p.2 * (upper p.1 - lower p.1) ≤ upper p.1) ↔ 0 ≤ p.2 ∧ p.2 ≤ 1
  constructor
  · intro h
    exact ⟨nonneg_of_mul_nonneg_left (by linarith [h.1]) hpos,
      le_of_not_gt fun hp => not_lt_of_ge h.2 (by nlinarith [mul_pos (sub_pos.mpr hp) hpos])⟩
  · intro h
    exact ⟨by linarith [mul_nonneg h.1 hpos.le],
      by nlinarith [mul_nonneg (sub_nonneg.mpr h.2) hpos.le]⟩

/-- The normalized cylinder covers exactly the physical strip, including
the lateral strip obtained by restricting the set of base points
(F l.692–706). -/
theorem image_place {lower upper : M → ℝ} (hlt : ∀ x, lower x < upper x) (base : Set M) :
    place lower upper '' (base ×ˢ Icc 0 1) =
      {p | p.1 ∈ base ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ upper p.1} := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hq.1, (place_mem_between hlt q).mpr hq.2⟩
  · intro hp
    let q := (p.1, (p.2 - lower p.1) / (upper p.1 - lower p.1))
    have hq : place lower upper q = p :=
      Prod.ext rfl (by
        dsimp [q, place]
        rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hlt p.1).ne')]
        ring)
    exact ⟨q, ⟨hp.1, (place_mem_between hlt q).mp (hq ▸ hp.2)⟩, hq⟩

/-- Use any ambient placement of the joining collar. Restricting to the
normalized cylinder is a single pullback of the carrier and full defining
map (F l.692–706). -/
def surface {W : Type} (S : SurfaceData W) (embed : M × ℝ → W)
    (lower upper : M → ℝ) : SurfaceData (M × unitInterval) :=
  S.pullback fun p => embed (place lower upper (p.1, p.2))

/-- The ends recover the two actual transverse restrictions, with their
ordered defining functions (F l.692–706). -/
theorem surface_ends {W : Type} (S : SurfaceData W) (embed : M × ℝ → W)
    (lower upper : M → ℝ) :
    (surface S embed lower upper).pullback (fun x => (x, 0)) =
      S.pullback (fun x => embed (x, lower x)) ∧
    (surface S embed lower upper).pullback (fun x => (x, 1)) =
      S.pullback (fun x => embed (x, upper x)) := by
  constructor
  · exact congrArg S.pullback (funext fun x => congrArg embed (place_zero lower upper x))
  · exact congrArg S.pullback (funext fun x => congrArg embed (place_one lower upper x))

/-- Over a boundary base map the actual side band is the restriction of the
same pulled back surface. The equality includes the full defining map,
with no product condition on the sheet between the two cuts (F l.702–706). -/
theorem surface_side {W B : Type} (S : SurfaceData W) (embed : M × ℝ → W)
    (lower upper : M → ℝ) (side : B → M) :
    (surface S embed lower upper).pullback (fun p : B × unitInterval => (side p.1, p.2)) =
      surface S (fun p => embed (side p.1, p.2)) (lower ∘ side) (upper ∘ side) := rfl

/-- The time-reversed surface uses the identical physical sheet and framing
over the reverse cylinder, including its side band (F l.693–706). -/
theorem surface_reverse {W : Type} (S : SurfaceData W) (embed : M × ℝ → W)
    (lower upper : M → ℝ) :
    (surface S embed upper lower).pullback (fun p : M × unitInterval =>
      (p.1, ⟨1 - (p.2 : ℝ), sub_nonneg.mpr p.2.property.2, sub_le_self _ p.2.property.1⟩)) =
      surface S embed lower upper := by
  have h : (fun p : M × unitInterval => embed (place upper lower (p.1, 1 - p.2))) =
      (fun p : M × unitInterval => embed (place lower upper (p.1, p.2))) :=
    funext fun p => congrArg embed (place_reverse lower upper (p.1, p.2))
  exact congrArg S.pullback h

section ActualFilling

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- The portion of the ambient manifold between the two cooriented cuts
(F l.692–706). -/
def between (lower upper : Cut X) : Set X :=
  lower.bank .pos ∩ upper.bank .neg

/-- In coordinates that read the actual cut heights, the normalized
placement hits their actual intervening strip in the chart. The same
statement identifies the external band by taking its base subset
(F l.692–706). -/
theorem placed_strip_eq_between {lower upper : Cut X} {a b : M → ℝ}
    (hlt : ∀ x, a x < b x) (embed : M × ℝ → X) (base : Set M) (chart : Set (M × ℝ))
    (hchart : {p | p.1 ∈ base ∧ a p.1 ≤ p.2 ∧ p.2 ≤ b p.1} ⊆ chart)
    (hl : ∀ p ∈ chart, lower.f (embed p) = p.2 - a p.1)
    (hu : ∀ p ∈ chart, upper.f (embed p) = p.2 - b p.1) :
    (embed ∘ place a b) '' (base ×ˢ Icc 0 1) =
      embed '' {p | p ∈ chart ∧ p.1 ∈ base ∧ embed p ∈ between lower upper} := by
  rw [Set.image_comp embed (place a b) (base ×ˢ Icc 0 1), image_place hlt]
  congr 1
  ext p
  constructor
  · intro hp
    have hc := hchart hp
    exact ⟨hc, hp.1, by
      change 0 ≤ lower.f (embed p) ∧ upper.f (embed p) ≤ 0
      rw [hl p hc, hu p hc]
      exact ⟨sub_nonneg.mpr hp.2.1, sub_nonpos.mpr hp.2.2⟩⟩
  · rintro ⟨hc, hp, h⟩
    change 0 ≤ lower.f (embed p) ∧ upper.f (embed p) ≤ 0 at h
    rw [hl p hc, hu p hc] at h
    exact ⟨hp, sub_nonneg.mp h.1, sub_nonpos.mp h.2⟩

/-- The strip enlarges the negative bank from the lower cut to the upper
one. It enlarges the positive bank in the reverse direction. Their seam
overlaps are exactly the two original cutting faces (F l.692–706). -/
theorem bank_decomposition {lower upper : Cut X}
    (hn : lower.bank .neg ⊆ upper.bank .neg)
    (hp : upper.bank .pos ⊆ lower.bank .pos) :
    lower.bank .neg ∪ between lower upper = upper.bank .neg ∧
    between lower upper ∪ upper.bank .pos = lower.bank .pos ∧
    lower.bank .neg ∩ between lower upper = lower.Face ∧
    between lower upper ∩ upper.bank .pos = upper.Face := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Set.ext fun x => ⟨fun hx => hx.elim (@hn x) And.right, fun hx =>
      (le_total (lower.f x) 0).elim Or.inl (fun hy => Or.inr ⟨hy, hx⟩)⟩
  · exact Set.ext fun x => ⟨fun hx => hx.elim And.left (@hp x), fun hx =>
      (le_total (upper.f x) 0).elim (fun hy => Or.inl ⟨hx, hy⟩) Or.inr⟩
  · exact Set.ext fun x => ⟨fun hx => le_antisymm hx.1 hx.2.1, fun hx =>
      ⟨(show lower.f x = 0 from hx).le, (show lower.f x = 0 from hx).ge,
        hn (show lower.f x = 0 from hx).le⟩⟩
  · exact Set.ext fun x => ⟨fun hx => le_antisymm hx.1.2 hx.2, fun hx =>
      ⟨⟨hp (show upper.f x = 0 from hx).ge, (show upper.f x = 0 from hx).le⟩,
        (show upper.f x = 0 from hx).ge⟩⟩

/-- A strip free of balls changes neither bank's ordered list of
parametrizations and dependent labels (F l.692–701). -/
theorem restrictBank_balls_eq (F : Filling H X o c) {lower upper : Cut X}
    (hl : F.TransverseAt lower) (hu : F.TransverseAt upper)
    (hn : lower.bank .neg ⊆ upper.bank .neg) (hp : upper.bank .pos ⊆ lower.bank .pos)
    (hclear : ∀ i, F.chart i 0 ∉ between lower upper) (side : Cut.Side) :
    (F.restrictBank hl side).balls = (F.restrictBank hu side).balls := by
  classical
  have hmem (i : Fin F.n) : F.chart i 0 ∈ lower.bank side ↔ F.chart i 0 ∈ upper.bank side := by
    cases side
    · exact ⟨@hn _, fun hi => (le_total (lower.f (F.chart i 0)) 0).elim id
        (fun h => (hclear i ⟨h, hi⟩).elim)⟩
    · exact ⟨fun hi => (le_total (upper.f (F.chart i 0)) 0).elim
        (fun h => (hclear i ⟨hi, h⟩).elim) id, @hp _⟩
  have hpred :
      (fun i : Fin F.n => decide (F.chart i 0 ∈ lower.bank side)) =
        fun i : Fin F.n => decide (F.chart i 0 ∈ upper.bank side) :=
    funext fun i => by simp only [hmem i]
  simp only [Filling.restrictBank, hpred]

variable [TopologicalSpace M]

/-- A placement clear of the input balls factors through the original
filling exterior (F l.692–706). -/
def includeExterior (F : Filling H X o c) (embed : C(M × ℝ, X))
    (lower upper : M → ℝ) (hl : Continuous lower) (hu : Continuous upper)
    (hclear : ∀ p : M × unitInterval, embed (place lower upper (p.1, p.2)) ∈ F.Exterior) :
    C(M × unitInterval, F.Exterior) :=
  ⟨fun p => ⟨embed (place lower upper (p.1, p.2)), hclear p⟩,
    (embed.continuous.comp (continuous_fst.prodMk
      ((hl.comp continuous_fst).add ((continuous_subtypeVal.comp continuous_snd).mul
        ((hu.sub hl).comp continuous_fst))))).subtype_mk _⟩

/-- A lifted strip uses the full path from the original filling. Its end
and side restrictions come from precomposing this same map (F l.223–228,
692–706). -/
def lift (F : Filling H X o c) {T : ThomModel}
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (embed : C(M × ℝ, X)) (lower upper : M → ℝ) (hl : Continuous lower)
    (hu : Continuous upper)
    (hclear : ∀ p : M × unitInterval, embed (place lower upper (p.1, p.2)) ∈ F.Exterior) :
    FramedLift T (surface F.surface embed lower upper) :=
  L.pullback (includeExterior F embed lower upper hl hu hclear)

end ActualFilling

end OrderedCutCylinder
end ExoticS4.Movie
