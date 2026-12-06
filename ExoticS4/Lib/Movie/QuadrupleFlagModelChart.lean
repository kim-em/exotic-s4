module

public import ExoticS4.Lib.Movie.FlagBraidSourceCharts
public import ExoticS4.Lib.Movie.FiniteModelCover
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The physical MM10 chart for a finite flag cover

F l.596–601 and Bar-Natan Fig. 12. Start with the physical four-sheet
braid patch, using the original height and outer time. A catalogue
entry whose chamber admits its tangent deformation can then be used
directly in the finite cover.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.FlagFamily.QuadrupleGraphPatch

open Set Filter Function ExceptionalGraphDeformation
open scoped ContDiff Manifold Topology

private def projectedCoordinates (c u t : ℝ) : FlagProjectionSpace ≃ₜ FlagProjectionSpace where
  toFun p := (-p.2.1, p.1 + c * p.2.1 - u, p.2.2 - t)
  invFun p := (p.2.1 + u + c * p.1, -p.1, p.2.2 + t)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem smooth_projected (c u t : ℝ) :
    ContDiff ℝ ∞ (projectedCoordinates c u t) := by
  change ContDiff ℝ ∞ (fun p : FlagProjectionSpace => (-p.2.1, p.1 + c * p.2.1 - u, p.2.2 - t))
  fun_prop

private theorem smooth_projected_inv (c u t : ℝ) :
    ContDiff ℝ ∞ (projectedCoordinates c u t).symm := by
  change ContDiff ℝ ∞ (fun p : FlagProjectionSpace => (p.2.1 + u + c * p.1, -p.1, p.2.2 + t))
  fun_prop

private def clockCoordinates (s : ℝ) : ℝ ≃ₜ ℝ := Homeomorph.addLeft (-s)

private theorem smooth_clock (s : ℝ) : ContDiff ℝ ∞ (clockCoordinates s) :=
  contDiff_const.add contDiff_id

private theorem smooth_clock_inv (s : ℝ) : ContDiff ℝ ∞ (clockCoordinates s).symm :=
  contDiff_const.add contDiff_id

private theorem chart_sheet_cast {C D : ExceptionalModel.Charts} (h : C = D)
    (i : Fin C.count) (s : ℝ) (z : FlagSourcePlane) :
    C.sheet s i z = D.sheet s (Fin.cast (congrArg ExceptionalModel.Charts.count h) i) z := by
  cases h
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
  [IsManifold 𝓘(ℝ, FlagSourcePlane) ∞ M] {A : FlagFamily M} {q : A.multiple 4} {c : ℝ}
  (P : QuadrupleGraphPatch A q c)

/-- Use a chamber deformation of the physical braid patch in the finite
flag cover. All changes of the actual source and flag coordinates are
constructed from the patch (F l.596–601). -/
theorem exists_flagModelChart_of_deformation
    {catalogue : FlagModelCatalogue} {event : ExceptionalPoint A}
    (ht : q.val.1 = event.parameter) (hq : event.toFlagConfiguration.lists q.val.2)
    (variant : catalogue.Variant event.kind) (parameter : (catalogue.family variant).Parameter)
    (D : ExceptionalModel.ChamberPath (catalogue.chamber variant)
      ((catalogue.family variant).charts parameter))
    (hstart : D.charts 0 = ExceptionalGraphDeformation.charts P.graph) :
    Nonempty (FlagModelChart catalogue event) := by
  let model := (catalogue.family variant).charts parameter
  let j (i : Fin model.count) : Fin 4 :=
    Fin.cast (congrArg ExceptionalModel.Charts.count hstart) i
  have hj : Bijective j := (finCongr (congrArg ExceptionalModel.Charts.count hstart)).bijective
  let C (i : Fin 4) := Classical.choice (P.charts i).exists_centered
  obtain ⟨U, hU, hUo, hU0⟩ := mem_nhds_iff.mp P.lifts
  let source (i : Fin model.count) := (C (j i)).chart.restrOpen U hUo
  let s := q.val.1
  let t := (braidCenter q c).2.1
  let u := (braidCenter q c).2.2
  let κ := clockCoordinates s
  let height := κ.prodCongr (clockCoordinates t)
  let projected := κ.prodCongr (projectedCoordinates c u t)
  let ambient := κ.prodCongr ((projectedCoordinates c u t).prodCongr
    (Homeomorph.refl ℝ))
  have hsource0 (i : Fin model.count) : 0 ∈ (source i).source := ⟨(C (j i)).zero_mem, hU0⟩
  have hcenter (i : Fin model.count) : source i 0 = (s, q.val.2 (j i)) := (C (j i)).center
  have hwin : ∀ᶠ a in 𝓝 event.parameter, ∀ i, (κ a, 0) ∈ (source i).source := by
    refine eventually_all.mpr fun i => ?_
    have hK : Continuous (fun a : ℝ => (κ a, (0 : FlagSourcePlane))) :=
      κ.continuous.prodMk continuous_const
    have htime : (κ event.parameter, (0 : FlagSourcePlane)) = 0 := by
      simp [κ, clockCoordinates, ← ht, s]
    have hi : (κ event.parameter, (0 : FlagSourcePlane)) ∈ (source i).source := by
      rw [htime]
      exact hsource0 i
    exact hK.continuousAt.eventually ((source i).open_source.eventually_mem hi)
  obtain ⟨W, hW, hWo, hW0⟩ := mem_nhds_iff.mp hwin
  refine ⟨{
    variant := variant
    parameter := parameter
    deformation := D
    clock := κ.toOpenPartialHomeomorph
    time_mem := mem_univ _
    time_center := ?_
    clock_order := Or.inl (fun a _ b _ hab => by change -s + a < -s + b; linarith only [hab])
    source := source
    source_origin := hsource0
    source_center := ?_
    source_time := ?_
    source_smooth := fun i => (C (j i)).smooth.mono inter_subset_left
    source_symm_smooth := fun i => (C (j i)).smooth_inv.mono inter_subset_left
    window := W
    open_window := hWo
    mem_window := hW0
    in_clock := subset_univ _
    active_source := fun _ hw => hW hw
    ambient := ambient.toOpenPartialHomeomorph
    ambient_smooth := ((smooth_clock s).comp contDiff_fst).prodMk
      ((((smooth_projected c u t).comp contDiff_snd.fst)).prodMk contDiff_snd.snd)
        |>.contDiffOn
    ambient_symm_smooth := ((smooth_clock_inv s).comp contDiff_fst).prodMk
      ((((smooth_projected_inv c u t).comp contDiff_snd.fst)).prodMk contDiff_snd.snd)
        |>.contDiffOn
    projected := projected.toOpenPartialHomeomorph
    height := height.toOpenPartialHomeomorph
    height_order := fun _ => Or.inl (fun a _ b _ hab => by
      change -t + a < -t + b
      linarith only [hab])
    realizes := ?_ }⟩
  · change -s + event.parameter = 0
    simp [← ht, s]
  · change _ = range (fun i : Fin model.count => (source i 0).2) ∧
      Injective (fun i : Fin model.count => (source i 0).2)
    have hes : (fun i : Fin model.count => (source i 0).2) = q.val.2 ∘ j :=
      funext fun i => congrArg Prod.snd (hcenter i)
    rw [hes, hj.surjective.range_comp]
    exact ⟨hq.1, hq.2.comp hj.injective⟩
  · intro i z hz
    refine ⟨mem_univ _, ?_⟩
    have h := (C (j i)).reads z hz.1
    change κ ((source i z).1) = z.1
    rw [show source i z = (C (j i)).chart z from rfl, h]
    change -s + (s + z.1) = z.1
    ring
  · intro i z hz
    let w := braidCenter q c + z
    have hw : source i z =
        (w.1, (chartAt FlagSourcePlane (q.val.2 (j i))).symm ((P.charts (j i)).source w)) := by
      change (C (j i)).chart z = _
      simpa only [w, braidCenter, q.property.2 (j i) 0] using (C (j i)).reads z hz.1
    have hLift := hU hz.2 (j i)
    have he : A.embed (source i z).1 (source i z).2 = unpackBraid c w.2 (P.graph z (j i)) := by
      simpa only [hw, sourceLift, w] using hLift
    have hy : (D.charts 0).sheet z.1 i z.2 =
        (((P.graph z (j i)).1, z.2.2, z.2.1), (P.graph z (j i)).2) :=
      chart_sheet_cast hstart i z.1 z.2
    let g := P.graph z (j i)
    have hA : ambient (w.1, unpackBraid c w.2 g) = (z.1, ((g.1, z.2.2, z.2.1), g.2)) := by
      change (-s + w.1, ((-(-g.1), (w.2.2 + c * g.1) + c * (-g.1) - u, w.2.1 - t), g.2)) = _
      ext <;> dsimp [w, s, t, u, braidCenter] <;> ring
    refine ⟨mem_univ _, ?_, mem_univ _, ?_, mem_univ _, ?_⟩
    · rw [he, hw, hy]
      exact hA
    · rw [he, hw, hy]
      exact congrArg (fun v : ℝ × FlagAmbientSpace => (v.1, v.2.1)) hA
    · rw [he, hw, hy]
      change (-s + w.1, -t + w.2.1) = (z.1, z.2.1)
      ext <;> dsimp [w, s, t, braidCenter] <;> ring

/-- Match the physical quadruple to a catalogue entry admitting its affine
tangent deformation (F l.596–601). -/
theorem exists_flagModelChart
    {catalogue : FlagModelCatalogue} {event : ExceptionalPoint A}
    (ht : q.val.1 = event.parameter) (hq : event.toFlagConfiguration.lists q.val.2)
    (variant : catalogue.Variant event.kind) (parameter : (catalogue.family variant).Parameter)
    (hend : (catalogue.family variant).charts parameter =
      ExceptionalGraphDeformation.charts (fun z => P.graph 0 + fderiv ℝ P.graph 0 z))
    (hchamber : ∀ D, SameJet P.graph D → catalogue.chamber variant D) :
    Nonempty (FlagModelChart catalogue event) := by
  let D₀ := tangentChamberPath P.graph P.smooth
  let D' : ExceptionalModel.ChamberPath (catalogue.chamber variant)
      (ExceptionalGraphDeformation.charts (fun z => P.graph 0 + fderiv ℝ P.graph 0 z)) :=
    ⟨D₀.sheet, D₀.smooth, D₀.continuous, fun u => hchamber _ (D₀.stays u), D₀.at_model⟩
  let D : ExceptionalModel.ChamberPath (catalogue.chamber variant)
      ((catalogue.family variant).charts parameter) :=
    cast (congrArg (ExceptionalModel.ChamberPath (catalogue.chamber variant)) hend.symm) D'
  have hd : ∀ (m : ExceptionalModel.Charts)
      (h : m = ExceptionalGraphDeformation.charts (fun z => P.graph 0 + fderiv ℝ P.graph 0 z)),
      (cast (congrArg (ExceptionalModel.ChamberPath (catalogue.chamber variant)) h.symm)
        D').charts 0 = D'.charts 0 := fun m h => by cases h; rfl
  exact P.exists_flagModelChart_of_deformation ht hq variant parameter D
    ((hd _ hend).trans (tangentChamberPath_initial P.graph P.smooth))

end ExoticS4.Movie.FlagFamily.QuadrupleGraphPatch
