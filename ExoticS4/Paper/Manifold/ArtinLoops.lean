/-
The based meridians and the inner regular fiber of paper X, Section 2.3.
-/
module

public import ExoticS4.Paper.Manifold.FiberMeridians

/-!
# Explicit marked loops in the bundle

Paper X l.734–745. The puncture meridians have straight tails from `3i`; `loopX7` is the
regular fiber over `C` at the top of the `y` circle, based along that same tail. The full
twist is the identity at this inner point. These definitions are independent of the
unproved planar Artin comparisons and the globally based corner relation.
-/

@[expose] public section

namespace ExoticS4.KnotBar

open scoped unitInterval

/-- A based meridian of the bundle fiber, with its explicit Artin tail. -/
noncomputable def bundleMeridian (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    Path bundleBase bundleBase :=
  fiberLoop (artinMeridian c) (artinMeridian_notMem hc)

/-- The marked loop `p` of (2.4). -/
noncomputable def bundleP : Path bundleBase bundleBase := bundleMeridian (-1) (.inl rfl)

/-- The marked loop `q` of (2.4)–(2.5). -/
noncomputable def bundleQ : Path bundleBase bundleBase := bundleMeridian 1 (.inr (.inl rfl))

/-- The marked loop `y` of (2.4)–(2.5). -/
noncomputable def bundleY : Path bundleBase bundleBase := bundleMeridian 3 (.inr (.inr rfl))

/-- The inner basepoint for the node fiber misses the punctures. -/
theorem meridianTopY_notMem : meridianTop 3 ∉ punctures :=
  notMem_punctures_of_im_pos (by norm_num [meridianTop])

/-- The node fiber's basepoint lies in the region fixed by the full twist. -/
theorem fullTwist_meridianTopY : fullTwist 1 (meridianTop 3) = meridianTop 3 :=
  fullTwist_of_inner 1 (.inl rfl) (by norm_num [meridianTop, Complex.normSq_apply])

/-- The regular fiber `x₇`, based along the same tail as `y` (X l.740–744). -/
noncomputable def loopX7 : Path bundleBase bundleBase :=
  nodeLoop (meridianTail 3) (meridianTail_notMem 3) meridianTopY_notMem fullTwist_meridianTopY

/-- Fiber inclusion preserves the tail–circle–return description of a meridian. -/
theorem bundleMeridian_eq_basedLoop (c : ℝ) (hc : c = -1 ∨ c = 1 ∨ c = 3) :
    bundleMeridian c hc =
      basedLoop (fibA (meridianTail c) (meridianTail_notMem c) wUL_mem)
        (fibA (meridianCircle c) (meridianCircle_notMem hc) wUL_mem) := by
  ext t
  change ptA (artinMeridian c t, wUL) =
    (((fibA (meridianTail c) (meridianTail_notMem c) wUL_mem).trans
      (fibA (meridianCircle c) (meridianCircle_notMem hc) wUL_mem)).trans
      (fibA (meridianTail c) (meridianTail_notMem c) wUL_mem).symm) t
  simp only [artinMeridian, basedLoop, Path.trans_apply, Path.symm_apply]
  split_ifs <;> rfl

/-- The inner commutator in (2.5), for the explicit marked loops (X l.740–744). -/
theorem loopX7_comm_bundleY :
    (loopX7.trans bundleY).Homotopic (bundleY.trans loopX7) := by
  rw [bundleY, bundleMeridian_eq_basedLoop]
  exact nodeLoop_comm (meridianTail 3) (meridianTail_notMem 3) meridianTopY_notMem
      fullTwist_meridianTopY (meridianCircle 3) (meridianCircle_notMem (.inr (.inr rfl)))
      meridianCircleY_inner

/-- The stationary-fiber commutator `[b,y] = 1` in (2.4), for the explicit meridian. -/
theorem bundleY_comm_loopB :
    (bundleY.trans loopB).Homotopic (loopB.trans bundleY) :=
  loopBAt_comm artinY (artinMeridian_notMem (.inr (.inr rfl))) artinY_halfTwist

/-- The stationary-fiber commutator `[x₅,p] = 1` in (2.5), for the explicit meridian. -/
theorem bundleP_comm_loopC :
    (bundleP.trans loopC).Homotopic (loopC.trans bundleP) :=
  loopCAt_comm artinP (artinMeridian_notMem (.inl rfl)) artinP_fullTwist

/-- Inclusion of the bundle in the corner-filled manifold. -/
noncomputable def bundleContinuousInclusion : C(BundleSpace, OSpace) :=
  ⟨OpenGlue.inl fillGlue, OpenGlue.continuous_inl⟩

/-- The inner commutator also holds in the corner-filled manifold `O`. -/
theorem loopX7_comm_bundleY_inO :
    ((loopX7.map bundleContinuousInclusion.continuous).trans
      (bundleY.map bundleContinuousInclusion.continuous)).Homotopic
      ((bundleY.map bundleContinuousInclusion.continuous).trans (loopX7.map bundleContinuousInclusion.continuous)) := by
  simpa only [Path.map_trans] using loopX7_comm_bundleY.map bundleContinuousInclusion

end ExoticS4.KnotBar
