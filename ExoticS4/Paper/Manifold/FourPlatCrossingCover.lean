import ExoticS4.Paper.Manifold.FourPlatPeripheral
import TauCeti.AlgebraicTopology.FundamentalGroupoid.Pushout

/-!
# The van Kampen cover at the crossing circle

Thicken both sides of the height-zero slice into the plotted link complement.
The overlap is divided by the radius of the crossing disk, so its inside and
outside markings must both be retained (X l.947–955, l.1034–1039).
-/

open Set Topology CategoryTheory Limits

namespace ExoticS4.KnotBar.Satellite.FourPlat

noncomputable section

private def height (x : ChartLinkComplement) : ℝ := x.val.2
private def radius (x : ChartLinkComplement) : ℝ := ‖x.val.1 + 1‖

private theorem continuous_height : Continuous height := continuous_snd.comp continuous_subtypeVal

private theorem continuous_radius : Continuous radius :=
  ((continuous_fst.comp continuous_subtypeVal).add continuous_const).norm

/-- The collar on the two sides of the crossing disk (X l.947–955). -/
def crossingOverlap : Set ChartLinkComplement := {x | |height x| < 1 / 12 ∧ radius x ≠ 1}

private theorem isOpen_crossingOverlap : IsOpen crossingOverlap :=
  (isOpen_lt continuous_height.abs continuous_const).inter
    ((isOpen_ne : IsOpen {r : ℝ | r ≠ 1}).preimage continuous_radius)

/-- The region above the crossing disk with its open overlap (X l.947–955). -/
def crossingUpper : Set ChartLinkComplement := {x | 0 < height x} ∪ crossingOverlap

/-- The region below the crossing disk with its open overlap (X l.947–955). -/
def crossingLower : Set ChartLinkComplement := {x | height x < 0} ∪ crossingOverlap

theorem isOpen_crossingUpper : IsOpen crossingUpper :=
  (isOpen_lt continuous_const continuous_height).union isOpen_crossingOverlap

theorem isOpen_crossingLower : IsOpen crossingLower :=
  (isOpen_lt continuous_height continuous_const).union isOpen_crossingOverlap

private theorem radius_ne_one_at_zero {x : ChartLinkComplement} (h : height x = 0) :
    radius x ≠ 1 := by
  intro hr
  let u : Circle := ⟨x.val.1 + 1, mem_sphere_zero_iff_norm.mpr hr⟩
  exact x.property (Or.inr ⟨u, Prod.ext (add_sub_cancel_right x.val.1 1) h.symm⟩)

/-- The two crossing regions cover the actual chart complement (X l.947–955). -/
theorem crossing_cover : crossingUpper ∪ crossingLower = univ := by
  ext x
  simp only [mem_univ, iff_true]
  rcases lt_trichotomy (height x) 0 with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr ⟨by simp [h], radius_ne_one_at_zero h⟩)
  · exact Or.inl (Or.inl h)

/-- The overlap is exactly the deleted-circle collar (X l.947–955). -/
theorem crossing_inter : crossingUpper ∩ crossingLower = crossingOverlap := by
  ext x
  constructor
  · rintro ⟨hu | ho, hl | ho'⟩
    · exact (lt_asymm (show 0 < height x from hu) hl).elim
    · exact ho'
    · exact ho
    · exact ho
  · exact fun h ↦ ⟨Or.inr h, Or.inr h⟩

/-- An overlap path cannot take an inside marking to an outside marking
(X l.947–955). -/
theorem not_joinedIn_crossingOverlap {a b : ChartLinkComplement}
    (ha : ‖a.val.1 + 1‖ < 1) (hb : 1 < ‖b.val.1 + 1‖) :
    ¬ JoinedIn crossingOverlap a b := by
  intro h
  have hv := intermediate_value_univ (0 : unitInterval) 1
    (continuous_radius.comp h.somePath.continuous)
  obtain ⟨t, ht⟩ := hv (show 1 ∈ Icc (radius (h.somePath 0)) (radius (h.somePath 1)) from by
    rw [h.somePath.source, h.somePath.target]
    exact ⟨ha.le, hb.le⟩)
  exact (h.somePath_mem t).2 ht

/-- The actual crossing cover gives a fundamental-groupoid pushout, retaining
both sides of the crossing disk in the overlap (X l.947–955, l.1037–1039). -/
theorem crossing_isPushout :
    IsPushout (C := Grpd)
      (Z := Grpd.of (FundamentalGroupoid ↥(crossingUpper ∩ crossingLower)))
      (X := Grpd.of (FundamentalGroupoid crossingUpper))
      (Y := Grpd.of (FundamentalGroupoid crossingLower))
      (P := Grpd.of (FundamentalGroupoid ChartLinkComplement))
      (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_left))
      (FundamentalGroupoid.map (ContinuousMap.inclusion inter_subset_right))
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal crossingUpper))
      (FundamentalGroupoid.map (ContinuousMap.subtypeVal crossingLower)) :=
  TauCeti.isPushout_fundamentalGroupoid
    (by simpa only [isOpen_crossingUpper.interior_eq, isOpen_crossingLower.interior_eq]
      using crossing_cover)

end

end ExoticS4.KnotBar.Satellite.FourPlat
