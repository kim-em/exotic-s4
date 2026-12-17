module

public import ExoticS4.Lib.Movie.LeeFiniteSurface
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Puncture
public import TauCeti.LowDimTopology.Handlebody.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Radial.PuncturedBall
public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Topology.Homotopy.DeformationRetract

/-!
# The compact split-saddle model

The standard pair of pants is the closed planar disk with two open disks
removed. Radial homotopies compare it with the plane minus the two hole
centres and compute its Euler number (F l.1294–1306).
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.LeeFilling

open Set Metric TauCeti
open scoped unitInterval ContinuousMap

private abbrev punctures : Set ℂ := {-1, 1}

private abbrev puncturedDisk : Set ℂ := closedBall 0 3 \ punctures

@[no_expose] private def retractPuncturedPlane : puncturedDisk ≃ₕ ↥(puncturesᶜ) := by
  let H := fun p : I × ↥(puncturesᶜ) =>
    (1 - p.1.val) • p.2.val + p.1.val • radialRetraction 3 p.2.val
  have hfix (p : I × ↥(puncturesᶜ)) (hp : ‖p.2.val‖ ≤ 3) : H p = p.2.val := by
    dsimp only [H]
    rw [radialRetraction_of_norm_le hp, ← add_smul, sub_add_cancel, one_smul]
  have hout (p : I × ↥(puncturesᶜ)) (hp : 3 < ‖p.2.val‖) : 3 ≤ ‖H p‖ := by
    have hn : 0 < ‖p.2.val‖ := by linarith
    dsimp only [H]
    rw [radialRetraction_of_le_norm hp.le, smul_smul, ← add_smul, norm_smul,
      Real.norm_of_nonneg (add_nonneg (sub_nonneg.mpr p.1.property.2)
        (mul_nonneg p.1.property.1 (div_nonneg (by norm_num) (norm_nonneg _)))),
      add_mul, mul_assoc, div_mul_cancel₀ _ hn.ne']
    nlinarith [mul_nonneg (sub_nonneg.mpr p.1.property.2) (sub_nonneg.mpr hp.le)]
  have hmem (p : I × ↥(puncturesᶜ)) : H p ∈ puncturesᶜ := by
    by_cases hp : ‖p.2.val‖ ≤ 3
    · exact (hfix p hp).symm ▸ p.2.property
    · intro h
      have hh := hout p (lt_of_not_ge hp)
      rcases (show H p = -1 ∨ H p = 1 by simpa using h) with h | h <;> simp [h] at hh
  refine .ofWeakDeformationRetraction (fun _ h => h.2) H ?_ hmem ?_ ?_ ?_
  · exact
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_subtypeVal.comp continuous_snd)).add
        ((continuous_subtypeVal.comp continuous_fst).smul
          ((lipschitzWith_radialRetraction (r := 3) (by norm_num)).continuous.comp
            (continuous_subtypeVal.comp continuous_snd)))
  · intro x
    simp [H]
  · intro x
    have he : H (1, x) = radialRetraction 3 x.val := by simp [H]
    exact ⟨he.symm ▸ radialRetraction_mem_closedBall (by norm_num) x.val, hmem (1, x)⟩
  · intro t x hx
    exact (hfix (t, x) (mem_closedBall_zero_iff.mp hx.1)).symm ▸ hx

@[no_expose] private def removeDisk {Y : Set ℂ} {c : ℂ} (hc : c ∉ Y)
    (hb : closedBall c 2⁻¹ \ {c} ⊆ Y) : ↥(Y \ ball c 2⁻¹) ≃ₕ Y := by
  let H := fun p : I × Y => puncturedBallPush 2⁻¹ p.1 (p.2.val - c) + c
  have hfix (t : I) (y : Y) (hy : y.val ∉ ball c 2⁻¹) : H (t, y) = y.val := by
    dsimp only [H]
    rw [puncturedBallPush_of_le_norm _ (by simpa [mem_ball, dist_eq_norm] using hy),
      sub_add_cancel]
  have hmem (p : I × Y) : H p ∈ Y := by
    by_cases hp : p.2.val ∈ ball c 2⁻¹
    · apply hb
      have hn : ‖p.2.val - c‖ ≤ 2⁻¹ := by
        simpa only [dist_eq_norm] using (show dist p.2.val c < 2⁻¹ from hp).le
      have hne : p.2.val - c ≠ 0 := sub_ne_zero.mpr (fun h => hc (h ▸ p.2.property))
      have he : H p - c = puncturedBallPush 2⁻¹ p.1 (p.2.val - c) := by
        exact add_sub_cancel_right _ _
      refine ⟨?_, fun h => puncturedBallPush_ne_zero 2⁻¹ p.1 hne ?_⟩
      · rw [mem_closedBall, dist_eq_norm, he]
        exact (norm_puncturedBallPush_le 2⁻¹ p.1 (p.2.val - c)).trans_eq (max_eq_right hn)
      · rw [← he, sub_eq_zero]
        exact h
    · exact (hfix p.1 p.2 hp).symm ▸ p.2.property
  refine .ofWeakDeformationRetraction sdiff_subset H ?_ hmem ?_ ?_ ?_
  · rw [continuous_iff_continuousAt]
    intro p
    have hp : p.2.val - c ≠ 0 := sub_ne_zero.mpr (fun h => hc (h ▸ p.2.property))
    let K : I × Y → I × ℂ := fun x => (x.1, x.2.val - c)
    have hK : Continuous K := continuous_fst.prodMk
      ((continuous_subtypeVal.comp continuous_snd).sub continuous_const)
    have hh : ContinuousAt (fun q : I × ℂ => puncturedBallPush 2⁻¹ q.1 q.2) (K p) :=
      continuousAt_puncturedBallPush 2⁻¹ hp
    exact (hh.comp hK.continuousAt).add continuousAt_const
  · intro x
    simp [H]
  · intro x
    refine ⟨hmem (1, x), ?_⟩
    have hx : x.val - c ≠ 0 := sub_ne_zero.mpr (fun h => hc (h ▸ x.property))
    have he : H (1, x) - c = puncturedBallPush 2⁻¹ 1 (x.val - c) := add_sub_cancel_right _ _
    simpa only [mem_ball, dist_eq_norm, he, not_lt] using le_norm_puncturedBallPush_one 2⁻¹ hx
  · exact fun t x hx => (hfix t x hx.2).symm ▸ hx

private theorem smallDisk_subset_puncturedDisk {c d : ℂ} (hc : ‖c‖ = 1)
    (hd : ‖d - c‖ = 2) (hp : punctures = {c, d}) :
    closedBall c 2⁻¹ \ {c} ⊆ puncturedDisk := by
  intro z hz
  have hn : ‖z - c‖ ≤ 2⁻¹ := by simpa [mem_closedBall, dist_eq_norm] using hz.1
  refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩
  · calc
      ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
      _ ≤ 3 := by linarith
  · rw [hp]
    intro ht
    rcases (show z = c ∨ z = d by simpa using ht) with rfl | rfl
    · exact hz.2 (mem_singleton _)
    · linarith

private theorem model_eq :
    planarSurface 2 = (puncturedDisk \ ball (-1) 2⁻¹) \ ball 1 2⁻¹ := by
  ext z
  rw [mem_planarSurface, Fin.forall_fin_two]
  norm_num [puncturedDisk, mem_closedBall, mem_ball, dist_eq_norm, sub_neg_eq_add,
    planarSurface.holeCenter_def]
  constructor
  · rintro ⟨hR, hL, hU⟩
    refine ⟨⟨⟨hR, ?_⟩, hL⟩, hU⟩
    constructor
    · rintro rfl
      norm_num at hL
    · rintro rfl
      norm_num at hU
  · tauto

/-- The compact split-saddle model is homotopy equivalent to the plane minus
the two disk centres (F l.1294–1306). -/
@[no_expose] def planarPantsHomotopyEquiv : planarSurface 2 ≃ₕ ↥(({(-1 : ℂ), 1} : Set ℂ)ᶜ) := by
  have hL := smallDisk_subset_puncturedDisk (c := (-1 : ℂ)) (d := 1)
    (by simp) (by norm_num) rfl
  have hR := smallDisk_subset_puncturedDisk (c := (1 : ℂ)) (d := -1)
    (by simp) (by norm_num) (by ext x; simp [punctures, or_comm])
  have hL₀ : (-1 : ℂ) ∉ puncturedDisk := fun h => h.2 (by simp)
  have hR₀ : (1 : ℂ) ∉ puncturedDisk \ ball (-1) 2⁻¹ := fun h => h.1.2 (by simp)
  have hR' : closedBall (1 : ℂ) 2⁻¹ \ {1} ⊆ puncturedDisk \ ball (-1) 2⁻¹ := by
    intro z hz
    refine ⟨hR hz, fun h => ?_⟩
    have hn₁ : ‖z - 1‖ ≤ 2⁻¹ := by simpa [mem_closedBall, dist_eq_norm] using hz.1
    have hn₂ : ‖z + 1‖ < 2⁻¹ := by simpa [mem_ball, dist_eq_norm] using h
    have hn := norm_sub_le (z + 1) (z - 1)
    have he : z + 1 - (z - 1) = (2 : ℂ) := by ring
    rw [he, Complex.norm_ofNat] at hn
    linarith
  exact ((Homeomorph.setCongr model_eq).toHomotopyEquiv.trans (removeDisk hR₀ hR')).trans
    ((removeDisk hL₀ hL).trans retractPuncturedPlane)

/-- A one-input split saddle presented by the compact pair of pants has
Euler number minus one (F l.1294–1306; Ren–Willis equation (12)). -/
theorem sheetEuler_of_planarPants {H : FramedLink → Type} {L : FramedLink}
    (B : BallFilling H L) (b : EndRadius B) [Subsingleton (Sheet B)] (c : Sheet B)
    (pants : Core B b.radius ≃ₜ planarSurface 2) : sheetEuler B c = -1 := by
  let e := pants.toHomotopyEquiv.trans planarPantsHomotopyEquiv
  have hb := finiteSurfaceType_core B b
  let := hb.finiteCW
  let := e.symm.finiteCWType
  rw [sheetEuler_eq_eulerChar_core B b c hb.betti_vanish, e.eulerChar_eq,
    eulerChar_compl_of_finite (E := ℂ) (S := punctures) (by simp [punctures]),
    eulerChar_of_contractibleSpace (X := ℂ)]
  norm_num [punctures, Set.ncard_insert_of_notMem]

end ExoticS4.Movie.LeeFilling
