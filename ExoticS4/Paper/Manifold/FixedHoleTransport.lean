/-
Transport of the twice-around loop between fixed holes of the A end.
-/
module

public import ExoticS4.Paper.Manifold.OuterMeridian
public import ExoticS4.Paper.Manifold.NodeCircle

/-!
# Fixed-hole transport in the bundle fundamental group

The positive A leg is the inverse of the B and C legs in path order. At `y` its
based class is represented by `(b x₇)⁻¹`, using the same fiber tail as `y`. In the
stationary exterior it is represented by `(b x₅)⁻¹`. The Artin transport alone
identifies the two candidates for the twice-around fiber (X l.492–504, l.525–535,
and (2.4)–(2.5)). In particular this computation takes place before the corner
filling. The positive outer meridian has the inverse of the enclosing word.
-/

@[expose] public section

namespace ExoticS4.KnotBar

/-- The fixed-hole transport uses only the indicated Artin and stationary commutators.
Here `d` is the C leg with the tail to `y`, and `c` is the stationary C leg. -/
theorem fixedHole_transport {G : Type*} [Group G] (p q y b c d : G)
    (hbq : b⁻¹ * q * b = p) (hby : Commute b y) (hcp : Commute c p)
    (hd : d = c * (q * y)) (hdy : Commute d y) :
    y * ((b * d)⁻¹) ^ 2 = (p * q * y)⁻¹ * ((b * c)⁻¹) ^ 2 := by
  have hcy : c⁻¹ * y * c = (q * y) * y * (q * y)⁻¹ :=
    calc
      _ = (q * y) * (d⁻¹ * y * d) * (q * y)⁻¹ := by rw [hd]; group
      _ = _ := by rw [hdy.inv_mul_cancel]
  have hconj : (b * c)⁻¹ * (q * y) * (b * c) = p * ((q * y) * y * (q * y)⁻¹) :=
    calc
      _ = (c⁻¹ * (b⁻¹ * q * b) * c) * (c⁻¹ * (b⁻¹ * y * b) * c) := by group
      _ = _ := by rw [hbq, hby.inv_mul_cancel, hcp.inv_mul_cancel, hcy]
  calc
    _ = y * (q * y)⁻¹ * ((b * c)⁻¹ * (q * y) * (b * c))⁻¹ * ((b * c)⁻¹) ^ 2 := by
      rw [hd, pow_two, pow_two]; group
    _ = _ := by rw [hconj]; group

/-- Transport of the candidate seam-3 class in the actual (unfilled) bundle, with
both expressions based at `bundleBase` (X l.492–535 and 734–744). -/
theorem bundle_fixedHole_transport :
    pathClass bundleY * ((pathClass loopB * pathClass loopX7)⁻¹) ^ 2 =
      (pathClass bundleP * pathClass bundleQ * pathClass bundleY)⁻¹ *
        ((pathClass loopB * pathClass loopC)⁻¹) ^ 2 :=
  fixedHole_transport _ _ _ _ _ _ (pathClass_conj bundleQ_trans_loopB_homotopic)
    (pathClass_eq bundleY_comm_loopB.symm) (pathClass_eq bundleP_comm_loopC.symm)
    (pathClass_eq loopX7_homotopic_loopC_QY) (pathClass_eq loopX7_comm_bundleY)

private theorem class_basedLoop_of_square {X : Type*} [TopologicalSpace X] {x z : X}
    (τ : Path x z) (v : Path z z) (u : Path x x) (h : (τ.trans v).Homotopic (u.trans τ)) :
    pathClass (basedLoop τ v) = pathClass u := by
  apply pathClass_eq ((h.hcomp (Path.Homotopic.refl τ.symm)).trans ?_)
  rw [← Path.Homotopic.Quotient.eq]
  simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]

private theorem class_basedLoop_trans {X : Type*} [TopologicalSpace X] {x z : X}
    (τ : Path x z) (v w : Path z z) :
    pathClass (basedLoop τ (v.trans w)) = pathClass (basedLoop τ v) * pathClass (basedLoop τ w) :=
  (pathClass_eq (basedLoop_trans τ v w)).symm

private theorem class_basedLoop_symm {X : Type*} [TopologicalSpace X] {x z : X}
    (τ : Path x z) (v : Path z z) :
    pathClass (basedLoop τ v.symm) = (pathClass (basedLoop τ v))⁻¹ :=
  pathClass_eq (basedLoop_symm τ v)

/-- The fixed-hole meridian followed by two turns of the inverse product of
its stationary B and C legs (X l.473–475, 500–504). -/
noncomputable def fixedHoleTwiceAround {X : Type*} [TopologicalSpace X] {x : X}
    (meridian legB legC : Path x x) : Path x x :=
  let a := (legB.trans legC).symm
  meridian.trans (a.trans a)

private theorem class_basedLoop_twiceAround {X : Type*} [TopologicalSpace X] {x z : X}
    (τ : Path x z) (meridian legB legC : Path z z) :
    pathClass (basedLoop τ (fixedHoleTwiceAround meridian legB legC)) =
      pathClass (basedLoop τ meridian) *
        ((pathClass (basedLoop τ legB) * pathClass (basedLoop τ legC))⁻¹) ^ 2 := by
  simp only [fixedHoleTwiceAround, class_basedLoop_trans, class_basedLoop_symm, pow_two]

/-- Approach the stationary seam-1 collar from the common bundle mark. -/
noncomputable def fixedHoleYTail : Path bundleBase (ptA (meridianTop 3, wUL)) :=
  fibA (meridianTail 3) (meridianTail_notMem 3) wUL_mem

/-- Approach the stationary seam-2 collar from the common bundle mark. -/
noncomputable def fixedHoleZTail : Path bundleBase (ptA (outerMeridianTop, wUL)) :=
  fibA outerMeridianTail outerMeridianTail_notMem wUL_mem

private theorem outerMeridianTail_normSq (t : unitInterval) :
    (2 : ℝ) ^ 2 ≤ Complex.normSq (outerMeridianTail t) ∧
      (2 : ℝ) ^ 2 ≤ Complex.normSq (outerMeridianTail t - 2) := by
  have him : 3 ≤ (outerMeridianTail t).im := by
    rw [outerMeridianTail, segment_im]
    norm_num [fiberBase, outerMeridianTop, meridianTop, Complex.mul_im]
    linarith [t.property.1]
  constructor <;> simp only [Complex.normSq_apply, Complex.sub_im, Complex.im_ofNat, sub_zero]
  all_goals nlinarith [sq_nonneg (outerMeridianTail t).re, sq_nonneg (outerMeridianTail t - 2).re]

/-- The marked outer point avoids all three finite holes. -/
theorem outerMeridianTop_notMem : outerMeridianTop ∉ punctures := by
  simpa using outerMeridianTail_notMem 1

/-- The half-twist fixes the outer mark. -/
theorem outerMeridianTop_halfTwist : halfTwist 1 outerMeridianTop = outerMeridianTop := by
  simpa using halfTwist_of_outer 1 (f := outerMeridianTail 1)
    (by simpa only [sub_zero] using (outerMeridianTail_normSq 1).1)

/-- The full twist fixes the outer mark. -/
theorem outerMeridianTop_fullTwist : fullTwist 1 outerMeridianTop = outerMeridianTop := by
  simpa using fullTwist_of_outer 1 (f := outerMeridianTail 1) (outerMeridianTail_normSq 1).2

/-- The half-twist fixes the mark at the `y` collar. -/
theorem meridianTopY_halfTwist : halfTwist 1 (meridianTop 3) = meridianTop 3 := by
  simpa using halfTwist_of_outer 1 (meridianTailY_outerB 1)

/-- The twice-around candidate based at the `y` stationary collar, with its actual
meridian and with B and C at constant `f` in the endpoint frames. -/
noncomputable def fixedHoleYTrack :=
  fixedHoleTwiceAround
    (fibA (meridianCircle 3) (meridianCircle_notMem (.inr (.inr rfl))) wUL_mem)
    (loopBAt meridianTopY_notMem meridianTopY_halfTwist)
    (loopCAt meridianTopY_notMem fullTwist_meridianTopY)

/-- The twice-around candidate based at the `z` stationary collar. Its meridian
is the clockwise enclosing circle, positive in the coordinate `1 / f`. -/
noncomputable def fixedHoleZTrack :=
  fixedHoleTwiceAround
    (fibA enclosingCircle enclosingCircle_notMem wUL_mem).symm
    (loopBAt outerMeridianTop_notMem outerMeridianTop_halfTwist)
    (loopCAt outerMeridianTop_notMem outerMeridianTop_fullTwist)

/-- In the common basing, the outer A candidate is the clockwise outer meridian
followed by two clockwise turns about the two base holes (X l.525–535). -/
theorem fixedHoleZTrack_class :
    pathClass (basedLoop fixedHoleZTail fixedHoleZTrack) =
      pathClass bundleEnclosingCircle.symm * ((pathClass loopB * pathClass loopC)⁻¹) ^ 2 := by
  have hbZ := class_basedLoop_of_square fixedHoleZTail _ loopB
    (loopBAt_comm outerMeridianTail outerMeridianTail_notMem (fun s ↦
      halfTwist_of_outer 1 (by simpa only [sub_zero] using (outerMeridianTail_normSq s).1)))
  have hcZ := class_basedLoop_of_square fixedHoleZTail _ loopC
    (loopCAt_comm outerMeridianTail outerMeridianTail_notMem
      (fun s ↦ fullTwist_of_outer 1 (outerMeridianTail_normSq s).2))
  rw [fixedHoleZTrack, class_basedLoop_twiceAround, hbZ, hcZ, class_basedLoop_symm, pathClass_symm]
  rfl

/-- The based twice-around candidates agree in the fundamental group of the actual
bundle (X l.492–504 and 525–535). The two stationary collar tails are retained. -/
theorem fixedHoleTracks_agree :
    pathClass (basedLoop fixedHoleYTail fixedHoleYTrack) =
      pathClass (basedLoop fixedHoleZTail fixedHoleZTrack) := by
  have hbY := class_basedLoop_of_square fixedHoleYTail _ loopB
    (loopBAt_comm (meridianTail 3) (meridianTail_notMem 3)
      (fun s ↦ halfTwist_of_outer 1 (meridianTailY_outerB s)))
  rw [fixedHoleZTrack_class]
  simp only [fixedHoleYTrack, class_basedLoop_twiceAround, hbY]
  have hy : pathClass (basedLoop fixedHoleYTail
      (fibA (meridianCircle 3) (meridianCircle_notMem (.inr (.inr rfl))) wUL_mem)) =
      pathClass bundleY :=
    congrArg pathClass (bundleMeridian_eq_basedLoop 3 (.inr (.inr rfl))).symm
  rw [hy]
  change pathClass bundleY * ((pathClass loopB * pathClass loopX7)⁻¹) ^ 2 =
    (pathClass bundleEnclosingCircle)⁻¹ * ((pathClass loopB * pathClass loopC)⁻¹) ^ 2
  rw [← pathClass_symm bundleEnclosingCircle, pathClass_outerMeridian]
  exact bundle_fixedHole_transport

/-- The based transport survives inclusion into the actual corner-filled `OSpace`. -/
theorem fixedHoleTracks_homotopic_inO :
    ((basedLoop fixedHoleYTail fixedHoleYTrack).map bundleInclusion.continuous).Homotopic
      ((basedLoop fixedHoleZTail fixedHoleZTrack).map bundleInclusion.continuous) := by
  have h : (basedLoop fixedHoleYTail fixedHoleYTrack).Homotopic
      (basedLoop fixedHoleZTail fixedHoleZTrack) :=
    Path.Homotopic.Quotient.eq.mp <| congrArg
      (fun g : PathGroup BundleSpace bundleBase ↦ FundamentalGroup.toPath g.unop)
      fixedHoleTracks_agree
  exact h.map bundleInclusion

end ExoticS4.KnotBar
