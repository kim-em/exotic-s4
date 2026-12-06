/-
The relative ambient product on a transported label band (F l.590–598).
-/
module

public import ExoticS4.Lib.Movie.PoleReadingChain
public import ExoticS4.Lib.Movie.SlabRealization

/-!
# Ambient realization of a pole band

Suspend the actual transport in the movie height. A clock equal to height on
a neighbourhood of the entire band retains the complete normal germ at its
two cut levels. One compact motion realizes the whole band and fixes the
prescribed exterior cylinder.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.PolePlacement

open Set Filter TauCeti
open scoped Topology

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "AllTimes" => (⊤ : TopologicalSpace.Opens ℝ)

variable {L : FramedLink} (A : PolePlacement AllTimes) (p : LinkPole L)

/-- The projection of each parametrized point of the link at this height. -/
def bandLevel (s : ℝ) (x : p.support) : E3 :=
  A.project p.point (⟨s, mem_univ _⟩, spherePoint p x)

/-- The product of the lower still with the closed height band. -/
def bandLowerProduct (a b : unitInterval) : SurfaceData (SlabSpace E3) :=
  ⟨Icc (a : ℝ) (b : ℝ) ×ˢ range (A.bandLevel p a),
    fun z => A.equation L p.point (⟨a, mem_univ _⟩, z.2)⟩

/-- The actual projected pole trace, including its defining equation on both
sides of each of the chosen cuts (F l.590–598). -/
def bandTrace (a b : unitInterval) : SurfaceData (SlabSpace E3) :=
  ⟨{z | z.1 ∈ Icc (a : ℝ) (b : ℝ) ∧ z.2 ∈ range (A.bandLevel p z.1)},
    fun z => A.equation L p.point (⟨z.1, mem_univ _⟩, z.2)⟩

/-- A pole-free band is exactly the restriction of the punctured
fixed-link cylinder of MWW Definition 4.10, with its original equation. -/
theorem bandTrace_eq_puncturedCylinder {a b : unitInterval}
    (avoid : ∀ t : AllTimes, (t : ℝ) ∈ Icc (a : ℝ) (b : ℝ) →
      (A.pole p.point t : E4) ∉ linkSupport L) :
    A.bandTrace p a b =
      ⟨{z | z.1 ∈ Icc (a : ℝ) (b : ℝ) ∧
        (A.lift p.point (⟨z.1, mem_univ _⟩, z.2) : E4) ∈ linkSupport L},
        fun z => A.equation L p.point (⟨z.1, mem_univ _⟩, z.2)⟩ := by
  refine congrArg (fun C => (⟨C, (A.bandTrace p a b).f⟩ : SurfaceData (SlabSpace E3))) ?_
  ext z
  let t : AllTimes := ⟨z.1, mem_univ _⟩
  change (z.1 ∈ Icc (a : ℝ) (b : ℝ) ∧ z.2 ∈ range (A.bandLevel p z.1)) ↔
    (z.1 ∈ Icc (a : ℝ) (b : ℝ) ∧ (A.lift p.point (t, z.2) : E4) ∈ linkSupport L)
  apply and_congr_right
  intro ht
  constructor
  · rintro ⟨x, hx⟩
    have hPole : spherePoint p x ≠ A.pole p.point t :=
      fun h => avoid t ht ((congrArg Subtype.val h) ▸ x.property)
    rw [← hx, bandLevel, A.lift_project p.point (t, spherePoint p x) hPole]
    exact x.property
  · intro hz
    let u := A.lift p.point (t, z.2)
    have hSource : u ∈ (stereographic' 3 p.point).source := by
      simp only [stereographic'_source, mem_compl_iff, mem_singleton_iff]
      exact fun h => p.avoids ((congrArg Subtype.val h) ▸ hz)
    have hu := (stereographic' 3 p.point).left_inv hSource
    let x : p.support := ⟨stereographic' 3 p.point u, by
      change (((stereographic' 3 p.point).symm (stereographic' 3 p.point u)) : E4) ∈ linkSupport L
      exact (congrArg Subtype.val hu).symm ▸ hz⟩
    exact ⟨x, (congrArg (fun v => A.project p.point (t, v)) hu).trans
      (A.project_lift p.point (t, z.2))⟩

private theorem exists_padded_clock (a b : ℝ) (hab : a ≤ b) :
    ∃ κ : SlabClock a b, ∀ᶠ s in 𝓝ˢ (Icc a b), κ.clock s = s := by
  obtain ⟨ψ, hSmooth, hCompact, _, hLow, hHigh, _⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo
      (sub_lt_self (a - 1) zero_lt_one) (show a - 1 ≤ b + 1 by linarith) (lt_add_one (b + 1))
  have hψ (s : ℝ) (hs : s ∈ Icc (a - 1) (b + 1)) : ψ s = 1 :=
    le_antisymm (by
      simpa only [indicator_of_mem (show s ∈ Ioo (a - 1 - 1) (b + 1 + 1) from
        ⟨(sub_lt_self _ zero_lt_one).trans_le hs.1, hs.2.trans_lt (lt_add_one _)⟩),
        Pi.one_apply] using hHigh s)
      (by simpa only [indicator_of_mem hs, Pi.one_apply] using hLow s)
  let κ : SlabClock a b := .ofCutoff hSmooth hCompact
    (fun s hs => hψ s
      ⟨(sub_le_self _ zero_le_one).trans hs.1, hs.2.trans (le_add_of_nonneg_right zero_le_one)⟩)
  have hNear : ∀ᶠ s in 𝓝ˢ (Icc a b), s ∈ Ioo (a - 1) (b + 1) :=
    isOpen_Ioo.mem_nhdsSet.mpr fun _ hs =>
      ⟨(sub_lt_self _ zero_lt_one).trans_le hs.1, hs.2.trans_lt (lt_add_one _)⟩
  exact ⟨κ, hNear.mono fun s hs => by simp [κ, SlabClock.ofCutoff, hψ s ⟨hs.1.le, hs.2.le⟩]⟩

namespace BandTransport

variable {A p} {a b : unitInterval} {C : Set E3} (B : A.BandTransport p a b C)

include B

/-- Each short pole band has an actual compact relative ambient
realization from the product of its lower still. The construction fixes
the exterior cylinder, keeps height at all times, and preserves the full
germ at the two cuts (F l.590–598). -/
theorem exists_realization (hab : a ≤ b) :
    Nonempty (RelativeSlabRealization (A.bandLowerProduct p a b) (A.bandTrace p a b)
      (univ ×ˢ C)) := by
  obtain ⟨κ, hκ⟩ := exists_padded_clock (a : ℝ) (b : ℝ) hab
  let Φ := B.motion.ambientMotion κ
  have hFinal (s : ℝ) (y : E3) (hs : κ.clock s = s) :
      Φ.final (s, y) = (s, B.motion.motion s y) := by
    simp [Φ, Diffeotopy.final_apply, SpatialTransport.ambientMotion_apply, hs]
  have hTrack (z : SlabSpace E3) (hz : z ∈ (A.bandLowerProduct p a b).carrier) :
      Φ.final z ∈ (A.bandTrace p a b).carrier := by
    obtain ⟨s, y⟩ := z
    obtain ⟨hs, x, rfl⟩ := hz
    rw [hFinal s _ (κ.on_band s hs)]
    exact ⟨hs, x, (B.track (⟨s, mem_univ _⟩) hs x).symm⟩
  have hCover : (A.bandTrace p a b).carrier =
      Φ.final '' (A.bandLowerProduct p a b).carrier := by
    refine Subset.antisymm ?_ (image_subset_iff.mpr hTrack)
    rintro ⟨s, y⟩ ⟨hs, x, hx⟩
    exact ⟨(s, A.bandLevel p a x), ⟨hs, x, rfl⟩,
      (hFinal s _ (κ.on_band s hs)).trans
        (Prod.ext rfl ((B.track ⟨s, mem_univ _⟩ hs x).trans hx))⟩
  have hFrame : ∀ᶠ z in 𝓝ˢ (A.bandLowerProduct p a b).carrier,
      (A.bandTrace p a b).f (Φ.final z) = (A.bandLowerProduct p a b).f z := by
    rw [eventually_nhdsSet_iff_forall]
    intro z hz
    let j : SlabSpace E3 → AllTimes × E3 := fun w => (⟨w.1, mem_univ _⟩, w.2)
    have hj : Continuous j :=
      (continuous_fst.subtype_mk (fun s => mem_univ s)).prodMk continuous_snd
    have hBand : j z ∈ {t : AllTimes | (t : ℝ) ∈ Icc (a : ℝ) (b : ℝ)} ×ˢ
        range (A.bandLevel p a) := hz
    have hNear := hj.continuousAt.eventually (eventually_nhdsSet_iff_forall.mp B.frame (j z) hBand)
    have hClock := continuous_fst.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.mp hκ z.1 hz.1)
    filter_upwards [hNear, hClock] with w hw hcw
    rw [show Φ.final w = (w.1, B.motion.motion w.1 w.2) from hFinal w.1 w.2 hcw]
    exact hw
  exact ⟨{
    motion := Φ
    support := κ.window ×ˢ B.motion.support
    compact := κ.compact.prod B.motion.compact
    outside := B.motion.ambientMotion_outside κ
    fixed := fun t z hz => B.motion.ambientMotion_fixed κ t z.1 hz.2
    height := B.motion.ambientMotion_height κ
    germ := (SurfaceData.sameGerm_map_iff _ _ Φ.final.toHomeomorph).mpr ⟨hCover, hFrame⟩
  }⟩

end BandTransport
end ExoticS4.Movie.PolePlacement
