/-
The contracting disc of the corner filling in paper X, Section 2.1.
-/
module

public import ExoticS4.Paper.Manifold.BundleLoops
public import ExoticS4.Paper.Manifold.PathGroup

/-!
# The corner meridian bounds a disc

Paper X l.513–516 attaches the corner filling with meridian `x₇ + 2x₀`.
At fixed `β`, the `α` coordinate ranges over the whole disc, including zero.
The map `fillSlice` includes that disc in `OSpace`; every loop in it is nullhomotopic.
This is the contracting disc, before comparing its boundary with the based Artin loops.
-/

@[expose] public section

namespace ExoticS4.KnotBar

open Set Topology
open scoped unitInterval

/-- The `α` disc in the corner block, with `β` fixed. -/
noncomputable def fillSlice (β : ℂ) (hβ : 1 / 2 < ‖β‖ ∧ ‖β‖ < 2) :
    C(Metric.ball (0 : ℂ) (1 / 4), OSpace) where
  toFun α := OpenGlue.inr fillGlue
    ⟨((α : ℂ), β), by
      simpa [fillBlock, fillSet, Metric.mem_ball, dist_zero_right] using
        (And.intro α.property hβ)⟩
  continuous_toFun := OpenGlue.continuous_inr.comp (by fun_prop)

/-- Every loop at fixed `β` in the corner block contracts in `OSpace`. In particular the
meridian of the attached solid torus contracts (X l.513–516, l.742–743). -/
theorem fillSlice_nullhomotopic (β : ℂ) (hβ : 1 / 2 < ‖β‖ ∧ ‖β‖ < 2)
    {a : Metric.ball (0 : ℂ) (1 / 4)} (γ : Path a a) :
    (γ.map (fillSlice β hβ).continuous).Homotopic (Path.refl (fillSlice β hβ a)) := by
  let : ContractibleSpace (Metric.ball (0 : ℂ) (1 / 4)) :=
    (convex_ball (0 : ℂ) (1 / 4 : ℝ)).contractibleSpace ⟨0, by norm_num⟩
  convert (SimplyConnectedSpace.paths_homotopic γ (Path.refl a)).map (fillSlice β hβ) using 1
  rfl

/-- The annular coordinate retained by the corner filling. -/
abbrev FillAnnulus := {β : ℂ // 1 / 2 < ‖β‖ ∧ ‖β‖ < 2}

/-- Product coordinates on the filling, followed by inclusion in `OSpace`. -/
noncomputable def fillCoordinates :
    C(Metric.ball (0 : ℂ) (1 / 4) × FillAnnulus, OSpace) where
  toFun p := OpenGlue.inr fillGlue ⟨((p.1 : ℂ), (p.2 : ℂ)), by
    exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using p.1.property, p.2.property⟩⟩
  continuous_toFun := OpenGlue.continuous_inr.comp (by fun_prop)

/-- A product of path homotopies is still fixed at its endpoints. -/
theorem homotopic_prod {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {a a' : A} {b b' : B} {u u' : Path a a'} {v v' : Path b b'}
    (hu : u.Homotopic u') (hv : v.Homotopic v') : (u.prod v).Homotopic (u'.prod v') :=
  match hu, hv with
  | ⟨F⟩, ⟨G⟩ => ⟨{
      toHomotopy := F.toHomotopy.prodMk G.toHomotopy
      prop' := fun t _s hs ↦ Prod.ext (F.eq_fst t hs) (G.eq_fst t hs) }⟩

/-- A loop written in the product coordinates of the corner block. -/
noncomputable def fillProductLoop {a : Metric.ball (0 : ℂ) (1 / 4)} {b : FillAnnulus}
    (δ : Path a a) (γ : Path b b) : Path (fillCoordinates (a, b)) (fillCoordinates (a, b)) :=
  (δ.prod γ).map fillCoordinates.continuous

/-- Only the annular coordinate contributes to a loop class in the filling. -/
theorem fillProductLoop_homotopic {a : Metric.ball (0 : ℂ) (1 / 4)} {b : FillAnnulus}
    (δ : Path a a) (γ : Path b b) :
    (fillProductLoop δ γ).Homotopic (fillProductLoop (Path.refl a) γ) := by
  let : ContractibleSpace (Metric.ball (0 : ℂ) (1 / 4)) :=
    (convex_ball (0 : ℂ) (1 / 4 : ℝ)).contractibleSpace ⟨0, by norm_num⟩
  exact (homotopic_prod (SimplyConnectedSpace.paths_homotopic δ (Path.refl a))
    (Path.Homotopic.refl γ)).map fillCoordinates

@[simp] theorem fillProductLoop_refl_symm
    {a : Metric.ball (0 : ℂ) (1 / 4)} {b : FillAnnulus} (γ : Path b b) :
    fillProductLoop (Path.refl a) γ.symm = (fillProductLoop (Path.refl a) γ).symm := rfl

@[simp] theorem fillProductLoop_refl_trans
    {a : Metric.ball (0 : ℂ) (1 / 4)} {b : FillAnnulus} (γ γ' : Path b b) :
    fillProductLoop (Path.refl a) (γ.trans γ') =
      (fillProductLoop (Path.refl a) γ).trans (fillProductLoop (Path.refl a) γ') := by
  simp only [fillProductLoop, ← Path.map_trans, Path.trans_prod_eq_prod_trans,
    Path.refl_trans_refl]

/-- The local corner-slope relation in `π₁ OSpace`: the diagonal with coordinates
`(δ, γ⁻²)` equals the inverse square of the annular loop `(constant, γ)`.
When `δ` and `γ` wind once, these are the slopes `x₇` and `q`: the attaching chart has
`ζ = α² β`, `ω = α` (X l.513–516, l.740–743). Identification with the global Artin basing is
still a separate obligation. -/
theorem fillProductLoop_corner_relation
    {a : Metric.ball (0 : ℂ) (1 / 4)} {b : FillAnnulus} (δ : Path a a) (γ : Path b b) :
    pathClass (fillProductLoop δ (γ.trans γ).symm) =
      (pathClass (fillProductLoop (Path.refl a) γ) ^ 2)⁻¹ := by
  calc
    _ = pathClass (fillProductLoop (Path.refl a) (γ.trans γ).symm) :=
      pathClass_eq (fillProductLoop_homotopic δ _)
    _ = _ := by simp [pow_two]

end ExoticS4.KnotBar
