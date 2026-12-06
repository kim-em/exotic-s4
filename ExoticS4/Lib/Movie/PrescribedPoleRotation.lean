module

public import ExoticS4.Lib.Movie.ConnectingPoles
public import ExoticS4.Lib.Movie.FlagRotation
public import ExoticS4.Lib.Movie.PoleReadingChain

/-!
# A link-disjoint pole path with prescribed endpoint axes

F l.590–598. Correct an arbitrary path of oriented frames by the quaternionic
rotation sending its current pole to the chosen link-disjoint pole. At both
ends the correction is the identity on the whole frame. Compact support then
allows a common stationary outer collar to be chosen for this transport.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Filter Set Metric TauCeti
open scoped Manifold ContDiff Topology

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "AllTimes" => (⊤ : TopologicalSpace.Opens ℝ)

/-- F l.590–598. Both endpoint poles and the entire positive relative frame
are prescribed. The pole of the actual four-dimensional reading rotation
avoids the original link for all time, including the stationary end bands. -/
theorem LinkPole.exists_readingRotation {L : FramedLink} (p q : LinkPole L)
    (Q : E4 ≃ₗᵢ[ℝ] E4) (hQ : (LinearEquiv.det Q.toLinearEquiv : ℝ) = 1)
    (hpq : Q.unitSphereEquiv p.point = q.point) :
    ∃ R : ReadingRotation, (∀ s ≤ (1 / 4 : ℝ), R.frame s = .refl ℝ E4) ∧
      (∀ s ≥ (3 / 4 : ℝ), R.frame s = Q) ∧
      ∀ s : ℝ, R.frame s p.point ∉ linkSupport L :=
  let ⟨T, hT₀, hT₁⟩ := ReadingRotation.exists_with_end_bands Q hQ
  let ⟨γ, hγ, hγ₀, hγ₁, hsafe⟩ := p.exists_smooth_path q
  let old := fun s => (T.frame s).unitSphereEquiv p.point
  let pole := fun s => γ (collaredSmoothTransition s)
  let K := fun s => (T.frame s).trans (PolePlacement.quaternionRotation (old s) (pole s))
  have ho : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ old :=
    contMDiff_unitSphereEquiv_apply T.smooth contMDiff_id contMDiff_const
  have hnew := hγ.comp (contDiff_collaredSmoothTransition (n := ∞) le_rfl).contMDiff
  have hs : ContDiff ℝ ∞ (fun z : ℝ × E4 => K z.1 z.2) :=
    (PolePlacement.contMDiff_quaternionRotation_apply (ho.comp contDiff_fst.contMDiff)
      (hnew.comp contDiff_fst.contMDiff) T.smooth.contMDiff).contDiff
  have left (s : ℝ) (hl : s ≤ 1 / 4) : K s = .refl ℝ E4 := by
    simp [K, old, pole, hT₀ s hl, collaredSmoothTransition_eq_zero_of_le hl, hγ₀ 0 le_rfl]
  have right (s : ℝ) (hr : 3 / 4 ≤ s) : K s = Q := by
    simp [K, old, pole, hT₁ s hr, collaredSmoothTransition_eq_one_of_ge hr, hγ₁ 1 le_rfl, hpq]
  have follows (s : ℝ) : K s p.point = (pole s : E4) := by
    have h := congrArg Subtype.val (PolePlacement.quaternionRotation_pole (old s) (pole s))
    simpa only [K, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
      old] using h
  ⟨⟨K, hs, left 0 (by norm_num)⟩, left, right, fun s =>
    (follows s).symm ▸ hsafe (collaredSmoothTransition s)⟩

/-- F l.590–598. For prescribed compatible endpoint axes one can choose a
single outer collar *after* choosing the motion. The entire projected strand
track and the spatial support lie inside the same ball, and the ordered germ
is transported on a neighbourhood of the closed time band. -/
theorem LinkPole.exists_outerBandTransport {L : FramedLink} (p q : LinkPole L)
    (Q : E4 ≃ₗᵢ[ℝ] E4) (hQ : (LinearEquiv.det Q.toLinearEquiv : ℝ) = 1)
    (hpq : Q.unitSphereEquiv p.point = q.point) :
    ∃ R : ReadingRotation, (∀ s ≤ (1 / 4 : ℝ), R.frame s = .refl ℝ E4) ∧
      (∀ s ≥ (3 / 4 : ℝ), R.frame s = Q) ∧ (∀ s : ℝ, R.frame s p.point ∉ linkSupport L) ∧
      ∃ r : ℝ, 0 < r ∧
        ∃ B : (R.polePlacement AllTimes).BandTransport p 0 1 (ball 0 r)ᶜ,
          B.motion.support ⊆ ball 0 r ∧ ∀ (t : AllTimes), (t : ℝ) ∈ Icc (0 : ℝ) 1 →
            ∀ x : p.support,
              (R.polePlacement AllTimes).project p.point (t, PolePlacement.spherePoint p x) ∈
                ball 0 r := by
  obtain ⟨R, h₀, h₁, hsafe⟩ := p.exists_readingRotation q Q hQ hpq
  let A := R.polePlacement AllTimes
  have avoid (t : AllTimes) (x : p.support) : PolePlacement.spherePoint p x ≠ A.pole p.point t :=
    fun he => hsafe t ((congrArg Subtype.val he).trans
      (LinearIsometryEquiv.coe_unitSphereEquiv_apply _ _) ▸ x.property)
  obtain ⟨P, hTrack, hFrame⟩ := A.exists_framedTransport p p.point
    (l := -1) (a := 0) (b := 1) (r := 2) (by norm_num) (by norm_num) (by norm_num)
    (subset_univ _) avoid isClosed_empty (fun _ _ => notMem_empty _)
  obtain ⟨d, hd⟩ := (P.compact.union p.isCompact_support).isBounded.subset_ball 0
  let r := max d 1
  have hbound : P.support ∪ p.support ⊆ ball 0 r := hd.trans (ball_subset_ball (le_max_left _ _))
  let B : A.BandTransport p 0 1 (ball 0 r)ᶜ :=
    ⟨{ P with fixed := fun t y hy => P.outside t y (fun h => hy (hbound (Or.inl h))) },
      hTrack, hFrame⟩
  refine ⟨R, h₀, h₁, hsafe, r, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    B, fun _ h => hbound (Or.inl h), ?_⟩
  intro t ht x
  have start : A.project p.point (⟨0, mem_univ _⟩, PolePlacement.spherePoint p x) = x.val := by
    change stereographic' 3 p.point ((R.frame 0).symm.unitSphereEquiv _) = _
    rw [R.initial]
    change stereographic' 3 p.point
      ((LinearIsometryEquiv.refl ℝ E4).unitSphereEquiv (PolePlacement.spherePoint p x)) = _
    rw [LinearIsometryEquiv.unitSphereEquiv_refl]
    change (stereographic' 3 p.point) ((stereographic' 3 p.point).symm x.val) = x.val
    exact (stereographic' 3 p.point).right_inv (by simp)
  have eq := hTrack t ht x
  rw [start] at eq
  by_contra hout
  have hf := B.motion.fixed t _ hout
  have he := (P.motion t).injective (eq.trans hf.symm)
  exact hout (he ▸ hbound (Or.inr x.property))

end ExoticS4.Movie
