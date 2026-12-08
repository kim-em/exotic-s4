import ExoticS4.Paper.Manifold.SatellitePhysicalPolarCollar
import ExoticS4.Paper.Manifold.SatelliteCanonicalSelfLegs
import ExoticS4.Paper.Manifold.SatelliteSelfCuffBankImages

/-!
# Based external collars and the finite-level satellite pants marking

A depth-dependent rotation puts the angular basepoint back at the original low upper
corner and becomes the identity on the standard outer-leg levels. The middle circle has
the same geometric image as the original four-edge cuff; its based reparametrization is
given explicitly (X l.652–656, 864–883).
-/

open Set Metric Topology
open scoped unitInterval ContDiff Manifold

noncomputable section
namespace ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
open DrilledTube SeparatingSlit CornerRounding PantsShear

private def rotation (a : Circle) (t : ℝ) : Circle := Circle.exp ((1-min |t| 1)*(a:ℂ).arg)

private theorem rotation_cont (a : Circle) : Continuous (rotation a) := by
  unfold rotation
  fun_prop

private theorem rotation_zero (a : Circle) : rotation a 0 = a := by simp [rotation,Circle.exp_arg]

private def twist (a : Circle) : (Circle × ℝ) ≃ₜ (Circle × ℝ) where
  toFun x := (rotation a x.2 * x.1⁻¹,x.2)
  invFun x := (rotation a x.2 * x.1⁻¹,x.2)
  left_inv x := Prod.ext (by simp) rfl
  right_inv x := Prod.ext (by simp) rfl
  continuous_toFun := (((rotation_cont a).comp continuous_snd).mul continuous_fst.inv).prodMk continuous_snd
  continuous_invFun := (((rotation_cont a).comp continuous_snd).mul continuous_fst.inv).prodMk continuous_snd

variable (p : ℕ) (hp : Odd p) (n : ℤ)

/-- Ordinary polar collar with the original upper corner as its angular basepoint and
the angular convention required by the normalized exterior pants leg. -/
def basedPolarCollar (s : I) : OpenPartialHomeomorph (Circle × ℝ) (boundaryFaces p hp) :=
  (twist (perimeterPhase p hp n 1)).toOpenPartialHomeomorph.trans (polarCollar p hp n s)

@[simp] theorem basedPolarCollar_source (s : I) : (basedPolarCollar p hp n s).source = univ := by
  simp [basedPolarCollar]

theorem basedPolarCollar_target (s : I) : (basedPolarCollar p hp n s).target = (polarCollar p hp n s).target := by
  simp [basedPolarCollar]

private theorem based_apply (s : I) (w : Circle) (t : ℝ) :
    basedPolarCollar p hp n s (w,t) =
      polarCollar p hp n s (rotation (perimeterPhase p hp n 1) t * w⁻¹,t) := by
  rw [basedPolarCollar,OpenPartialHomeomorph.trans_apply]
  rfl

/-- The based phase change through which the central polar circle reads the old perimeter. -/
def centralPolarPhase : Circle ≃ₜ Circle :=
  (Homeomorph.inv Circle).trans ((Homeomorph.mulLeft (perimeterPhase p hp n 1)).trans
    (perimeterPhase p hp n).symm)

@[simp] theorem centralPolarPhase_one : centralPolarPhase p hp n 1 = 1 := by simp [centralPolarPhase]

theorem basedPolarCollar_zero (s : I) (w : Circle) : basedPolarCollar p hp n s (w,0) =
    roundedSectorCollar p hp n s (centralPolarPhase p hp n w,0) := by
  rw [based_apply,rotation_zero,polarCollar_zero]
  rfl

/-- The central circle starts at the same upper corner of the original low pants. -/
theorem basedPolarCollar_base (s : I) : basedPolarCollar p hp n s (1,0) =
    endPantsOnBoundary p hp 0 (Or.inl rfl) (OneHoleContour.loop OneHoleContour.upperCut) := by
  rw [basedPolarCollar_zero,centralPolarPhase_one,roundedSectorCollar_base]

/-- On the signed unit levels the based collar uses the ordinary polar argument. -/
theorem basedPolarCollar_unit (s : I) (b : Bool) (w : Circle) :
    basedPolarCollar p hp n s (w,if b then 1 else -1) =
      (roundedChart p hp n s b).symm (2*((if b then w⁻¹ else w : Circle):ℂ)) := by
  let t : ℝ := if b then 1 else -1
  have hr : rotation (perimeterPhase p hp n 1) t = 1 := by cases b <;> norm_num [rotation,t]
  rw [based_apply,hr,one_mul,polarCollar_unit p hp n s b]
  cases b <;> simp

private theorem bankImage_norm {upper : Bool} {z : ℂ} (hz : z ∈ bankImage upper 1) : ‖z‖ < 3/2 := by
  by_contra! h
  have hr : ‖z⁻¹‖ ≤ 2/3 := by
    rw [norm_inv, ← one_div]
    exact (div_le_iff₀ (by linarith : 0 < ‖z‖)).mpr (by linarith)
  have hlo := norm_add_le (1-z⁻¹) z⁻¹
  have hhi := norm_sub_le (1:ℂ) z⁻¹
  simp only [sub_add_cancel,norm_one] at hlo hhi
  have hb := hz.2
  cases upper <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul] at hb <;> linarith

private theorem polar_ne_self (s : I) (b : Bool) (w u : Circle) (v : ℝ) (t : InnerHeight) :
    polarCollar p hp n s (w,v) ≠ selfCollar p hp n b (u,t) := by
  intro he
  by_cases hv : v=0
  · subst v
    rw [polarCollar_zero] at he
    have h₀ := (roundedSectorCollar p hp n s).map_source (x:=((perimeterPhase p hp n).symm w,0)) (by simp)
    rw [he] at h₀
    exact (disjoint_left.mp (roundedSectorCollar_disjoint_selfCollar p hp n s b)) h₀
      ((selfCollar p hp n b).map_source (by simp))
  obtain ⟨hext,hnorm⟩ := polarCollar_off p hp n s w hv
  rw [he] at hext hnorm
  have off (upper : Bool) (ht : onBank upper t) : False := by
    have hs := selfCollar_mem_roundedChart p hp n s b upper u t ht
    have hd (a c : Bool) (hac : a ≠ c) :
        Disjoint (roundedChart p hp n s a).source (roundedChart p hp n s c).source := by
      cases a <;> cases c
      · exact (hac rfl).elim
      · exact roundedCharts_disjoint p hp n s
      · exact (roundedCharts_disjoint p hp n s).symm
      · exact (hac rfl).elim
    have hb : decide (0<v) = b := by
      by_contra hdiff
      exact (disjoint_left.mp (hd _ _ hdiff)) hext hs
    rw [hb] at hnorm
    have hbank := (mem_bankImage_iff p hp n s b upper _).mpr ⟨u,t,ht,rfl⟩
    exact lt_asymm hnorm (bankImage_norm hbank)
  rcases lt_trichotomy t.val (1/2) with hlow|hmid|hhigh
  · exact off false hlow
  · have ht : t = ⟨1/2,by norm_num⟩ := Subtype.ext hmid
    rw [ht,selfCollar_mid] at hext
    have hcom := roundedCharts_cover p hp n s
    have hmem : strandMeridian p hp n b u ∈ (roundedChart p hp n s false).source ∪ (roundedChart p hp n s true).source :=
      by cases hb : decide (0<v) <;> rw [hb] at hext <;> first | exact Or.inl hext | exact Or.inr hext
    rw [hcom] at hmem
    cases b
    · exact hmem (Or.inl (Or.inr (mem_range_self u)))
    · exact hmem (Or.inr (mem_range_self u))
  · exact off true hhigh

theorem basedPolarCollar_disjoint_selfCollar (s : I) (b : Bool) :
    Disjoint (basedPolarCollar p hp n s).target (selfCollar p hp n b).target := by
  rw [basedPolarCollar_target]
  apply disjoint_left.mpr
  intro z he hi
  rcases h₀ : (polarCollar p hp n s).symm z with ⟨w,v⟩
  rcases h₁ : (selfCollar p hp n b).symm z with ⟨u,t⟩
  apply polar_ne_self p hp n s b w u v t
  exact (h₀ ▸ (polarCollar p hp n s).right_inv he).trans (h₁ ▸ (selfCollar p hp n b).right_inv hi).symm

end ExoticS4.KnotBar.Satellite.MarkedSatellite.CutPants
