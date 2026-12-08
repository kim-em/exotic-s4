import ExoticS4.Paper.Manifold.StripSevenTwoConnector

/-!
# Core escape of the polygon-zero 5|0 crossing

The entire crossing on the exchanged-hole sheet has the stationary
physical base of its seam-five entry, including the part between the
tapered collars. As the incoming cuff depth shrinks, this base tends
to the missing value one outside the filling summand (X l.500–519,
640–648, 692–711).
-/

set_option autoImplicit false

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace ExoticS4.KnotBar.StripSevenTwoConnector

open BarPantsCollar

/-- At every crossing time the base equals the stationary incoming base
and the point lies outside the filling summand. -/
theorem path_base_and_notMem_fill (d : Entry) (level : ℝ) (t : I) :
    filledBase (path d level t) = (seamFiveCoord d.val).2 ∧
      path d level t ∉ range (OpenGlue.inr fillGlue) := by
  obtain ⟨f,_,ht,he⟩ := path_stationary d level t
  rw [he]
  exact ⟨filledBase_stationary_symm _ _ ht,seamFiveChart_symm_notMem_fill _ ht⟩

/-- Any family of physical crossing points escapes the corner when the
incoming seam-five pants coordinate tends to one. Heights and times may vary. -/
theorem path_no_limit {ι : Type*} {l : Filter ι} [NeBot l] (d : ι → Entry)
    (level : ι → ℝ) (t : ι → I) (hd : Tendsto (fun j ↦ (((d j).val).2.1 : ℂ)) l (𝓝 1)) (x : OSpace) :
    ¬ Tendsto (fun j ↦ path (d j) (level j) (t j)) l (𝓝 x) := by
  have hm := fun j ↦ path_base_and_notMem_fill (d j) (level j) (t j)
  apply no_limit_at_missing_base_one _ (.of_forall fun j ↦ (hm j).2) _ x
  simpa only [fun j ↦ (hm j).1] using base_tendsto (fun j ↦ (d j).val) hd

end ExoticS4.KnotBar.StripSevenTwoConnector

namespace ExoticS4.KnotBar.FourBarAttachment

open CableBar StripSevenTwoConnector

/-- For polygon zero the physical strip-seven exit satisfies the escape
test at arbitrary phases, bands, receiving heights and crossing times. -/
theorem polygonZeroSevenToTwo_core_no_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (s : ι → cuffRegion fixedCuffBase) (h : ι → Band) (level : ι → ℝ) (t : ι → I) (a b : ℤ)
    (he : ∀ j, ‖normal (polygonZeroStripSevenExit a b (s j) (h j))‖ < 5)
    (hd : Tendsto (fun j ↦ cuffDepth (s j)) l (𝓝 0)) (x : OSpace) :
    ¬ Tendsto (fun j ↦ path ⟨polygonZeroStripSevenExit a b (s j) (h j),he j⟩ (level j) (t j)) l (𝓝 x) :=
  path_no_limit (fun j ↦ ⟨polygonZeroStripSevenExit a b (s j) (h j),he j⟩) level t
    (polygonZeroStripSevenExit_tendsto_one s h a b hd) x

/-- The physical crossing cannot accumulate over the inner cap circle on
any family in its open input domain with the stated radial coordinate. -/
theorem polygonZeroSevenToTwo_core_inner_notMem_closure {P : Type*}
    (s : P → cuffRegion fixedCuffBase) (h : P → Band) (level : P → ℝ) (t : P → I) (a b : ℤ)
    (he : ∀ j, ‖normal (polygonZeroStripSevenExit a b (s j) (h j))‖ < 5)
    (cap : P → PolygonCap.Cap) (hr : ∀ j, ‖((cap j).2 : ℂ)‖ = 1 / 2 + 2 * cuffDepth (s j))
    (x : OSpace) (z : PolygonCap.Cap) (hz : ‖(z.2 : ℂ)‖ = 1 / 2) :
    (x,z) ∉ closure (range fun j ↦ (path ⟨polygonZeroStripSevenExit a b (s j) (h j),he j⟩ (level j) (t j),cap j)) := by
  apply cuffDepth_inner_notMem_closure_of s _ _ cap hr x z hz
  intro l hl hd
  exact polygonZeroSevenToTwo_core_no_limit s h level t a b he hd

end ExoticS4.KnotBar.FourBarAttachment
