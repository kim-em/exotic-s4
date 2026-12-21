import ExoticS4.Paper.Manifold.PlanarHandlebodyWallCollars
import ExoticS4.Paper.Manifold.PlanarHandlebodyWallLoopWords

/-! # Whole-circle classes throughout the smooth vertical walls

The existing vertical wall coordinates are used without changing their
angular parameter. Moving to any transverse level preserves the whole
based circle class, using the actual trace of the motion for the basing
path (X 1493–1496). These are vertex-wall annuli; connecting them into the
edge-indexed pants decomposition is a separate construction.
-/

open TauCeti Set Topology Function
open scoped Manifold ContDiff unitInterval ContinuousMap OAI.AlgebraicTopology.VanKampen
open OAI.AlgebraicTopology.VanKampen
noncomputable section

namespace ExoticS4.KnotBar.PlanarHandlebody

/-- A whole angular circle at any transverse wall parameter
(X 1493–1496). -/
def wallLevelCircle {g : ℕ} (i : WallLabel g) (s : ℝ) : C(Circle, Boundary g) :=
  ⟨fun u => wallCollar i (u, s),
    (wallCollar_smooth i).continuous.comp (continuous_id.prodMk continuous_const)⟩

/-- Every transverse level is smooth in the intrinsic boundary atlas
(X 1493–1496). -/
theorem wallLevelCircle_smooth {g : ℕ} (i : WallLabel g) (s : ℝ) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ (wallLevelCircle i s) := by
  exact (wallCollar_smooth i).comp (contMDiff_id.prodMk contMDiff_const)

/-- Every complete level circle is embedded, using the already proved
wall collar embedding (X 1493–1496). -/
theorem wallLevelCircle_isClosedEmbedding {g : ℕ} (i : WallLabel g) (s : ℝ) :
    IsClosedEmbedding (wallLevelCircle i s) := by
  exact (wallLevelCircle i s).continuous.isClosedEmbedding
    (fun _ _ h => congrArg Prod.fst ((wallCollarMap_isOpenEmbedding i).injective h))

/-- Different wall labels or transverse levels give disjoint whole
circles, simultaneously for every wall (X 1493–1496). -/
theorem wallLevelCircles_disjoint {g : ℕ} {i j : WallLabel g} {s t : ℝ}
    (h : (i, s) ≠ (j, t)) :
    Disjoint (range (wallLevelCircle i s)) (range (wallLevelCircle j t)) := by
  apply disjoint_left.mpr
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  by_cases hij : i = j
  · subst j
    exact h (Prod.ext rfl
      (congrArg (fun p : Circle × ℝ => p.2)
        ((wallCollarMap_isOpenEmbedding i).injective hv.symm)))
  · exact wallPoint_ne hij u v
      (congrArg (fun x : Boundary g => x.val.val.1) hv.symm)

/-- Move the entire wall circle from its core to any transverse level,
retaining the angle at every time (X 1493–1496). -/
def wallLevelHomotopy {g : ℕ} (i : WallLabel g) (s : ℝ) :
    (wallCoreCircle i).Homotopy (wallLevelCircle i s) where
  toFun p := wallCollar i (p.2, (p.1 : ℝ) * s)
  continuous_toFun := (wallCollar_smooth i).continuous.comp (by fun_prop)
  map_zero_left u := by simpa only [Set.Icc.coe_zero, zero_mul] using wallCollar_zero i u
  map_one_left u := by simp [wallLevelCircle]

/-- The entire motion is through embedded circles in the original
boundary, without rebuilding the annulus (X 1493–1496). -/
theorem wallLevelHomotopy_isEmbedding {g : ℕ} (i : WallLabel g) (s : ℝ) (t : I) :
    IsEmbedding (fun u => wallLevelHomotopy i s (t, u)) := by
  exact (wallLevelCircle_isClosedEmbedding i ((t : ℝ) * s)).isEmbedding

/-- The actual trace of the wall motion compares the two whole loops in
the boundary fundamental groupoid (X 1493–1496). -/
theorem wallLevelLoop_trace {g : ℕ} (i : WallLabel g) (s : ℝ) :
    Path.Homotopic.Quotient.mk (Circle.expLoop.map (wallCoreCircle i).continuous) =
      Path.Homotopic.Quotient.mk ((wallLevelHomotopy i s).evalAt 1) ▷
        Path.Homotopic.Quotient.mk (Circle.expLoop.map (wallLevelCircle i s).continuous) ▷
          (Path.Homotopic.Quotient.mk ((wallLevelHomotopy i s).evalAt 1)).symm := by
  have h := Path.Homotopic.Quotient.map_trans_evalAt (wallLevelHomotopy i s)
    (Path.Homotopic.Quotient.mk Circle.expLoop)
  have h' := congrArg (fun p => p ▷
    (Path.Homotopic.Quotient.mk ((wallLevelHomotopy i s).evalAt 1)).symm) h
  simpa only [Path.Homotopic.Quotient.trans_assoc, right_cancelled,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
    ← Path.Homotopic.Quotient.mk_map] using h'

/-- The original disk-dual basing path followed by the actual vertical
trace, with its endpoint on the chosen level (X 1493–1496). -/
def wallLevelTail {g : ℕ} (i : Fin g) (s : ℝ) :
    Path (cutBasepoint g) (wallLevelCircle (some i) s 1).val :=
  (wallTail i).trans
    (((wallLevelHomotopy (some i) s).evalAt 1).map continuous_subtypeVal)

/-- The complete angular loop at a transverse level, retaining both
copies of the solid basing path (X 1493–1496). -/
def wallLevelBasedLoop {g : ℕ} (i : Fin g) (s : ℝ) :
    Path (cutBasepoint g) (cutBasepoint g) :=
  ((wallLevelTail i s).trans
    ((Circle.expLoop.map (wallLevelCircle (some i) s).continuous).map
      continuous_subtypeVal)).trans (wallLevelTail i s).symm

/-- Moving the whole wall circle to any transverse level leaves its
exact inverse disk-dual generator unchanged (X 1493–1496). -/
theorem wallLevelBasedLoop_class {g : ℕ} (i : Fin g) (s : ℝ) :
    toLoop (Path.Homotopic.Quotient.mk (wallLevelBasedLoop i s)) = (cutDualLoop i)⁻¹ := by
  rw [← wallBasedLoop_class]
  apply toPathClass_injective
  have h := congrArg
    (fun p => p.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(Boundary g, Solid g)))
    (wallLevelLoop_trace (some i) s)
  simp only [map_trans, map_rev, ← Path.Homotopic.Quotient.mk_map] at h
  simp only [toPathClass_toLoop, wallLevelBasedLoop, wallLevelTail, wallBasedLoop,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    rev_trans, Path.Homotopic.Quotient.trans_assoc, h]

/-- Reversing the complete level loop gives the positive disk-dual
generator, with the same basepoint and trace (X 1493–1496). -/
theorem wallLevelBasedLoop_symm_class {g : ℕ} (i : Fin g) (s : ℝ) :
    toLoop (Path.Homotopic.Quotient.mk (wallLevelBasedLoop i s).symm) = cutDualLoop i := by
  simp only [Path.Homotopic.Quotient.mk_symm, toLoop_symm, wallLevelBasedLoop_class, inv_inv]

end ExoticS4.KnotBar.PlanarHandlebody
