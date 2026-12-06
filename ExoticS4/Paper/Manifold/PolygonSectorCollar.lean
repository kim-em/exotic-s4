import ExoticS4.Paper.Manifold.PolygonFrame

/-!
# Sector charts of a polygon collar

Corrected strip charts assemble over their open sectors in the annulus.
The resulting collar reads the supplied strip coordinates in both directions
(X l.692–711).
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace ExoticS4.KnotBar.PolygonCap

variable {ι W : Type} [TopologicalSpace W]

/-- Express a sector chart in its cumulative polygon frame (X l.701–709). -/
def framedSectorChart (e : OpenPartialHomeomorph W Cap) (j : Fin 4)
    (L R : List (Matrix (Fin 2) (Fin 2) ℤ)) (h : polygonMatches j = L ++ R) :
    OpenPartialHomeomorph W Cap := e.trans (stripToCap j L R h).toOpenPartialHomeomorph

/-- Changing a sector's frame changes only its target coordinates. -/
theorem framedSectorChart_source (e : OpenPartialHomeomorph W Cap) (j : Fin 4)
    (L R : List (Matrix (Fin 2) (Fin 2) ℤ)) (h : polygonMatches j = L ++ R) :
    (framedSectorChart e j L R h).source = e.source := by
  simp [framedSectorChart]

/-- If adjacent sectors read the same physical point by the strip transition,
the corrected charts agree at that point (X l.692–709). -/
theorem framedSectorChart_step (e e' : OpenPartialHomeomorph W Cap) (j : Fin 4)
    (L R : List (Matrix (Fin 2) (Fin 2) ℤ))
    (A : Matrix (Fin 2) (Fin 2) ℤ) (h : polygonMatches j = (L ++ [A]) ++ R)
    (x : W) (hx : e' x = (torusMonomial A (e x).1, (e x).2)) :
    framedSectorChart e j (L ++ [A]) R h x =
      framedSectorChart e' j L (A :: R) (h.trans (List.append_assoc L [A] R)) x := by
  change stripToCap j (L ++ [A]) R h (e x) =
    stripToCap j L (A :: R) (h.trans (List.append_assoc L [A] R)) (e' x)
  rw [hx]
  exact stripToCap_step j L R A h (e x)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]

/-- Cumulative framing preserves smoothness in the common four-dimensional
atlas, in both directions. -/
theorem framedSectorChart_smooth (e : OpenPartialHomeomorph W Cap) (j : Fin 4)
    (L R : List (Matrix (Fin 2) (Fin 2) ℤ)) (h : polygonMatches j = L ++ R)
    (he : letI := capChartedSpace; ContMDiffOn (𝓡 4) (𝓡 4) ∞ e e.source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ e.symm e.target) :
    let := capChartedSpace
    ContMDiffOn (𝓡 4) (𝓡 4) ∞ (framedSectorChart e j L R h) (framedSectorChart e j L R h).source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (framedSectorChart e j L R h).symm
        (framedSectorChart e j L R h).target := by
  let := capChartedSpace
  let u := stripToCap j L R h
  have hu : ContMDiff (𝓡 4) (𝓡 4) ∞ u :=
    capBridge.symm.contMDiff.comp ((stripToCap_smooth j L R h).1.comp capBridge.contMDiff)
  have hv : ContMDiff (𝓡 4) (𝓡 4) ∞ u.symm :=
    capBridge.symm.contMDiff.comp ((stripToCap_smooth j L R h).2.comp capBridge.contMDiff)
  constructor
  · rw [framedSectorChart_source]
    exact hu.comp_contMDiffOn he.1
  · apply he.2.comp hv.contMDiffOn
    intro z hz
    exact hz.2

variable [Nonempty W]

/-- Smooth sector charts define a single marked annular collar when they
cover the cap annulus, agree at their common exterior points, and identify
a common cap point with the same exterior point (X l.692–711). -/
theorem collar_of_sectorCharts (e : ι → OpenPartialHomeomorph W Cap)
    (hcover : (⋃ i, (e i).target) = annulus)
    (hagree : ∀ i j x, x ∈ (e i).source → x ∈ (e j).source → e i x = e j x)
    (hinj : ∀ i j x y, x ∈ (e i).source → y ∈ (e j).source → e i x = e j y → x = y)
    (hsmooth : letI := capChartedSpace; ∀ i,
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (e i) (e i).source ∧
      ContMDiffOn (𝓡 4) (𝓡 4) ∞ (e i).symm (e i).target) :
    ∃ C : Collar W,
      C.chart.source = (⋃ i, (e i).source) ∧ C.IsSmooth ∧
      (∀ i x, x ∈ (e i).source → C.chart x = e i x) ∧
      ∀ i z, z ∈ (e i).target → C.chart.symm z = (e i).symm z := by
  classical
  let S : Set W := ⋃ i, (e i).source
  let T : Set Cap := ⋃ i, (e i).target
  let f (x : W) : Cap :=
    if h : x ∈ S then e (mem_iUnion.mp h).choose x else ((1,1), ⟨0, by norm_num [disk]⟩)
  let g (z : Cap) : W :=
    if h : z ∈ T then (e (mem_iUnion.mp h).choose).symm z else Classical.arbitrary W
  have hf (i : ι) (x : W) (hx : x ∈ (e i).source) : f x = e i x := by
    have h : x ∈ S := mem_iUnion.mpr ⟨i,hx⟩
    rw [show f x = e (mem_iUnion.mp h).choose x by simp only [f, dite_eq_left h]]
    exact hagree _ _ _ (mem_iUnion.mp h).choose_spec hx
  have hg (i : ι) (z : Cap) (hz : z ∈ (e i).target) : g z = (e i).symm z := by
    have h : z ∈ T := mem_iUnion.mpr ⟨i,hz⟩
    rw [show g z = (e (mem_iUnion.mp h).choose).symm z by simp only [g, dite_eq_left h]]
    have hk := (mem_iUnion.mp h).choose_spec
    exact hinj _ _ _ _ ((e _).map_target hk) ((e _).map_target hz)
      (((e _).right_inv hk).trans ((e _).right_inv hz).symm)
  let F : OpenPartialHomeomorph W Cap :=
    { toFun := f
      invFun := g
      source := S
      target := T
      map_source' := by
        intro x hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        rw [hf i x hi]
        exact mem_iUnion.mpr ⟨i,(e i).map_source hi⟩
      map_target' := by
        intro z hz
        obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        rw [hg i z hi]
        exact mem_iUnion.mpr ⟨i,(e i).map_target hi⟩
      left_inv' := by
        intro x hx
        obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        rw [hf i x hi, hg i _ ((e i).map_source hi), (e i).left_inv hi]
      right_inv' := by
        intro z hz
        obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        rw [hg i z hi, hf i _ ((e i).map_target hi), (e i).right_inv hi]
      open_source := isOpen_iUnion fun i ↦ (e i).open_source
      open_target := isOpen_iUnion fun i ↦ (e i).open_target
      continuousOn_toFun := ContinuousOn.iUnion_of_isOpen
        (fun i ↦ (e i).continuousOn.congr (fun x hx ↦ hf i x hx)) (fun i ↦ (e i).open_source)
      continuousOn_invFun := ContinuousOn.iUnion_of_isOpen
        (fun i ↦ (e i).symm.continuousOn.congr (fun z hz ↦ hg i z hz)) (fun i ↦ (e i).open_target) }
  let C : Collar W := ⟨F,hcover⟩
  let := capChartedSpace
  refine ⟨C, rfl, ⟨?_, ?_⟩, hf, hg⟩
  · exact ContMDiffOn.iUnion_of_isOpen
      (fun i ↦ (hsmooth i).1.congr (fun x hx ↦ hf i x hx)) (fun i ↦ (e i).open_source)
  · exact ContMDiffOn.iUnion_of_isOpen
      (fun i ↦ (hsmooth i).2.congr (fun z hz ↦ hg i z hz)) (fun i ↦ (e i).open_target)

end ExoticS4.KnotBar.PolygonCap
