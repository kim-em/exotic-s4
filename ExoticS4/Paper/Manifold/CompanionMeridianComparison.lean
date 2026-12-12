import ExoticS4.Paper.Manifold.CompanionContourLocalization
import ExoticS4.Paper.Manifold.CompanionTubeLocalGroup
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import Mathlib.Algebra.Group.Int.Units

/-!
# Comparing the selected meridian to the companion Bézout word

Put the marked transverse rectangle inside the selected tube near the
original companion point. The rectangle becomes a power of the selected
half-radius meridian after transport in the local punctured region. Its
known image in the geometric group has abelianization one, so this power
is either 1 or −1. The sign of the physical comparison is a separate
orientation calculation.
-/

open TauCeti Set Topology Multiplicative FundamentalGroup
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.Satellite.CompanionGeometricPresentation

private abbrev classOf {X : Type*} [TopologicalSpace X] {x : X} (q : Path x x) :
    FundamentalGroup X x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)

private theorem transport_back_loop {X : Type*} [TopologicalSpace X] {x y : X}
    (a : Path x y) (q : Path y y) :
    (fundamentalGroupMulEquivOfPath a).symm (classOf q) = classOf (KnotBar.basedLoop a q) := by
  rw [fundamentalGroupMulEquivOfPath_symm_apply]
  change FundamentalGroup.fromPath (_ : Path.Homotopic.Quotient x x) = _
  simp only [classOf, KnotBar.basedLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

private theorem abs_one_power {G : Type*} [Group G] (d : G →* Multiplicative ℤ) {a b : G}
    (h : a ^ (n : ℤ) = b) (hb : d b = ofAdd (1 : ℤ)) : a = b ∨ a = b⁻¹ := by
  have he : n * (d a).toAdd = 1 := by
    have he := congrArg (fun x ↦ (d x).toAdd) h
    simpa [map_zpow, toAdd_zpow, hb, zsmul_eq_mul, mul_comm] using he
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp he with ⟨hn, _⟩ | ⟨hn, _⟩
  · exact Or.inl (by simpa only [hn, zpow_one] using h)
  · exact Or.inr (by simpa only [zpow_neg, zpow_one, inv_inv] using congrArg Inv.inv (by
      simpa only [hn, zpow_neg, zpow_one] using h : a⁻¹ = b))

/-- The selected positive half-radius meridian admitted by the actual open tube. -/
def selectedMeridianClass (p : ℕ) (hp : Odd p) :
    FundamentalGroup (CompanionComplement p hp)
      (CompanionTubeLocal.includeLocal p hp (CompanionTubeLocal.localBase p hp)) :=
  FundamentalGroup.map (CompanionTubeLocal.includeLocal p hp) (CompanionTubeLocal.localBase p hp)
    (classOf (CompanionTubeLocal.localMeridian p hp))

/-- The point in the punctured selected local tube at the start of a loop lying in that tube. -/
abbrev localPointOfLoop (p : ℕ) (hp : Odd p) {x : CompanionComplement p hp} (q : Path x x)
    (hq : ∀ t : I, (q t : CompanionSphere) ∈ CompanionTubeLocal.region p hp) :
    CompanionTubeLocal.PuncturedRegion p hp :=
  ⟨x.val, ⟨by simpa only [Path.source] using hq 0, x.property⟩⟩

/-- Once a loop in the physical local tube reads the Bézout word, its chosen basing arc
can be continued within the punctured tube to read the selected meridian up to sign. -/
theorem exists_selectedMeridian_basing_of_loop (p : ℕ) (hp : Odd p)
    {x : CompanionComplement p hp} (q : Path x x) (A : Path (base p hp) x)
    (hU : ∀ t : I, (q t : CompanionSphere) ∈ CompanionTubeLocal.region p hp)
    (hword : groupEquiv p hp (classOf (KnotBar.basedLoop A q)) = companionMeridian p) :
    ∃ s : Path (CompanionTubeLocal.localBase p hp) (localPointOfLoop p hp q hU),
      let a := A.trans (s.symm.map (CompanionTubeLocal.includeLocal p hp).continuous)
      let g := groupEquiv p hp ((fundamentalGroupMulEquivOfPath a).symm (selectedMeridianClass p hp))
      g = companionMeridian p ∨ g = (companionMeridian p)⁻¹ := by
  let xx := localPointOfLoop p hp q hU
  let localLoop : Path xx xx :=
    { toContinuousMap :=
        ⟨fun t ↦ ⟨(q t).val, ⟨hU t, (q t).property⟩⟩,
          (continuous_subtypeVal.comp q.continuous).subtype_mk _⟩
      source' := Subtype.ext (congrArg (fun y : CompanionComplement p hp ↦ y.val) q.source)
      target' := Subtype.ext (congrArg (fun y : CompanionComplement p hp ↦ y.val) q.target) }
  let f := CompanionTubeLocal.includeLocal p hp
  let x₀ := CompanionTubeLocal.localBase p hp
  let A' : Path (base p hp) (f xx) := A.cast rfl (show f xx = x by rfl)
  let _ := CompanionTubeLocal.puncturedRegion_pathConnected p hp
  let s : Path x₀ xx := PathConnectedSpace.somePath x₀ xx
  let a := A'.trans (s.symm.map f.continuous)
  let m := classOf (CompanionTubeLocal.localMeridian p hp)
  obtain ⟨n, hn⟩ := CompanionTubeLocal.localMeridian_generates p hp
    ((fundamentalGroupMulEquivOfPath s).symm (classOf localLoop))
  have hs : classOf localLoop = (fundamentalGroupMulEquivOfPath s m) ^ n := by
    have hc := congrArg (fundamentalGroupMulEquivOfPath s) hn
    rwa [MulEquiv.apply_symm_apply, map_zpow] at hc
  have hbased :
      (fundamentalGroupMulEquivOfPath A').symm (FundamentalGroup.map f xx (classOf localLoop)) =
        classOf (KnotBar.basedLoop A q) := by
    rw [FundamentalGroup.map_fromPath, transport_back_loop]
    apply congrArg classOf
    rfl
  have hpower :
      ((fundamentalGroupMulEquivOfPath a).symm (selectedMeridianClass p hp)) ^ n =
        classOf (KnotBar.basedLoop A q) := by
    rw [← hbased, hs, map_zpow, map_zpow]
    congr 1
    change (fundamentalGroupMulEquivOfPath (A'.trans (s.symm.map f.continuous))).symm
      (FundamentalGroup.map f x₀ m) = _
    rw [fundamentalGroupMulEquivOfPath_trans]
    change (fundamentalGroupMulEquivOfPath A').symm
      ((fundamentalGroupMulEquivOfPath (s.symm.map f.continuous)).symm (FundamentalGroup.map f x₀ m)) = _
    rw [← Path.map_symm, fundamentalGroupMulEquivOfPath_symm, MulEquiv.symm_symm,
      ← map_fundamentalGroupMulEquivOfPath]
  refine ⟨s, abs_one_power (n := n) (companionAbelianization p) ?_ (companionAbelianization_meridian hp)⟩
  exact (map_zpow (groupEquiv p hp)
    ((fundamentalGroupMulEquivOfPath a).symm (selectedMeridianClass p hp)) n).symm.trans
      ((congrArg (groupEquiv p hp) hpower).trans hword)

/-- With one basing path from the marked central parallel to the selected meridian basepoint,
the selected meridian reads the Bézout word or its inverse. -/
theorem exists_selectedMeridian_word_up_to_sign (p : ℕ) (hp : Odd p) :
    ∃ a : Path (base p hp) (CompanionTubeLocal.includeLocal p hp (CompanionTubeLocal.localBase p hp)),
      let g := groupEquiv p hp ((fundamentalGroupMulEquivOfPath a).symm (selectedMeridianClass p hp))
      g = companionMeridian p ∨ g = (companionMeridian p)⁻¹ := by
  obtain ⟨lo, hi, hlo, hhi, δ, hδ, hπ, hU⟩ := exists_meridianRectangle_inside p hp
    (CompanionTubeLocal.region p hp) (CompanionTubeLocal.region_isOpen p hp)
    (CompanionTubeLocal.core_mem_region p hp)
  let q := meridianRectangle p hp lo hi hlo hhi δ hδ hπ
  let A := rectangleAccess p hp lo hlo δ hδ hπ
  have hword : groupEquiv p hp (classOf (KnotBar.basedLoop A q)) = companionMeridian p := by
    have h := transverseContour_homotopic_basedRectangle p hp lo hi hlo hhi δ hδ hπ
    have hclass := congrArg (fun z ↦ groupEquiv p hp (FundamentalGroup.fromPath z))
      (Path.Homotopic.Quotient.eq.2 h)
    exact hclass.symm.trans (groupEquiv_transverseContour p hp lo hi hlo hhi)
  obtain ⟨s, hs⟩ := exists_selectedMeridian_basing_of_loop p hp q A hU hword
  exact ⟨A.trans (s.symm.map (CompanionTubeLocal.includeLocal p hp).continuous), hs⟩

end ExoticS4.KnotBar.Satellite.CompanionGeometricPresentation
