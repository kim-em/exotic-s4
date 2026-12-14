import ExoticS4.Paper.Manifold.GenusTwoSmooth
import TauCeti.Topology.Homotopy.Isotopy.MappingClassGroup.Circle.Degree

/-!
# Relative angular changes in the marked exterior cuff collar

Paper X, §2.2, lines 648–655, specifies the three annuli of the marked
boundary. Given a circle homeomorphism of degree one and a
positive collar radius, interpolate the increasing real lift with the
identity and apply a cutoff in signed collar height. The resulting
homeomorphism fixes both self-cuff cylinders and is supported in the
prescribed exterior collar.
-/

open TauCeti Set Topology Function
open scoped unitInterval

noncomputable section

namespace ExoticS4.KnotBar.StandardMarking

private def timeAt (R : ℝ) (hR : 0 < R) (t : ℝ) : I :=
  ⟨max 0 (1 - |t| / R),le_max_left _ _,max_le zero_le_one
    (by have := div_nonneg (abs_nonneg t) hR.le; linarith)⟩

private theorem timeAt_cont (R : ℝ) (hR : 0 < R) : Continuous (timeAt R hR) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem timeAt_zero (R : ℝ) (hR : 0 < R) : timeAt R hR 0 = 1 :=
  Subtype.ext (by simp [timeAt])

private theorem timeAt_far (R : ℝ) (hR : 0 < R) {t : ℝ} (ht : R ≤ |t|) : timeAt R hR t = 0 :=
  Subtype.ext (max_eq_left (sub_nonpos.mpr ((one_le_div hR).mpr ht)))

private def patch (a : ℝ → Circle → Circle) (x : MarkedSurface) : MarkedSurface := by
  classical
  exact if x ∈ range (cuffInclusion 2) then
    let q := (markedCuffCollar 2).symm x
    cuffInclusion 2 (a q.2 q.1,q.2)
  else x

private theorem patch_cuff (a : ℝ → Circle → Circle) (q : Circle × ℝ) :
    patch a (cuffInclusion 2 q) = cuffInclusion 2 (a q.2 q.1,q.2) := by
  have hs : q ∈ (markedCuffCollar 2).source := by
    rw [markedCuffCollar,IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ _
  have he : (markedCuffCollar 2).symm (cuffInclusion 2 q) = q :=
    (markedCuffCollar 2).left_inv hs
  rw [patch,ite_eq_left (mem_range_self q),he]

private def band (R : ℝ) := cuffInclusion 2 '' (univ ×ˢ Icc (-R) R)

private theorem band_closed (R : ℝ) : IsClosed (band R) :=
  ((isCompact_univ.prod isCompact_Icc).image (isOpenEmbedding_cuffInclusion 2).continuous).isClosed

private theorem patch_far (a : ℝ → Circle → Circle) (R : ℝ)
    (ha : ∀ t, R ≤ |t| → ∀ w, a t w = w) {x : MarkedSurface} (hx : x ∉ band R) :
    patch a x = x := by
  by_cases h : x ∈ range (cuffInclusion 2)
  · obtain ⟨q,rfl⟩ := h
    have hh : R ≤ |q.2| := by
      by_contra! hlt
      exact hx ⟨q,⟨mem_univ _,(abs_lt.mp hlt).1.le,(abs_lt.mp hlt).2.le⟩,rfl⟩
    rw [patch_cuff,ha _ hh]
  · exact ite_eq_right h

private theorem patch_cont (a : ℝ → Circle → Circle) (R : ℝ)
    (hc : Continuous (fun q : Circle × ℝ ↦ a q.2 q.1))
    (ha : ∀ t, R ≤ |t| → ∀ w, a t w = w) : Continuous (patch a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ range (cuffInclusion 2)
  · obtain ⟨q,rfl⟩ := h
    apply (isOpenEmbedding_cuffInclusion 2).continuousAt_iff.mp
    exact ((isOpenEmbedding_cuffInclusion 2).continuous.comp
      (hc.prodMk continuous_snd)).continuousAt.congr
        (Filter.Eventually.of_forall fun z ↦ (patch_cuff a z).symm)
  · have hb : x ∉ band R := fun ⟨q,_,hq⟩ ↦ h ⟨q,hq⟩
    have he : ∀ᶠ y in 𝓝 x, y ∉ band R := (band_closed R).isOpen_compl.mem_nhds hb
    exact continuousAt_id.congr (he.mono fun _ hy ↦ (patch_far a R ha hy).symm)

private theorem patch_inverse (a : ℝ → Circle ≃ₜ Circle) :
    LeftInverse (patch (fun t ↦ (a t).symm)) (patch (fun t ↦ a t)) := by
  intro x
  by_cases h : x ∈ range (cuffInclusion 2)
  · obtain ⟨q,rfl⟩ := h
    rw [patch_cuff,patch_cuff]
    simp
  · simp [patch,h]

/-- Given a degree-one circle homeomorphism, choose its angular isotopy from the identity.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def exteriorPhaseIsotopy (f : Circle ≃ₜ Circle) (hf : f.toContinuousMap.circleDegree = 1) :
    AmbientIsotopy Circle :=
  (mem_ambientIsotopicToIdSubgroup.mp
    (Circle.mem_ambientIsotopicToIdSubgroup_of_circleDegree_eq_one f hf)).choose

private theorem phase_final (f : Circle ≃ₜ Circle) (hf : f.toContinuousMap.circleDegree = 1) :
    (exteriorPhaseIsotopy f hf).finalHomeomorph = f :=
  (mem_ambientIsotopicToIdSubgroup.mp
    (Circle.mem_ambientIsotopicToIdSubgroup_of_circleDegree_eq_one f hf)).choose_spec

/-- Given a degree-one circle homeomorphism and a positive collar radius, use its isotopy at
each signed height; the interpolation reaches the identity at half the prescribed radius. (Paper
X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def exteriorRephaseSlice (f : Circle ≃ₜ Circle) (hf : f.toContinuousMap.circleDegree = 1)
    (R : ℝ) (hR : 0 < R) (t : ℝ) : Circle ≃ₜ Circle :=
  (exteriorPhaseIsotopy f hf).homeomorph (timeAt (R / 2) (half_pos hR) t)

variable (f : Circle ≃ₜ Circle) (hf : f.toContinuousMap.circleDegree = 1)
  (R : ℝ) (hR : 0 < R)

private theorem slice_far {t : ℝ} (ht : R / 2 ≤ |t|) (w : Circle) :
    exteriorRephaseSlice f hf R hR t w = w := by
  simp [exteriorRephaseSlice,timeAt_far _ _ ht]

/-- Given a degree-one circle homeomorphism and a positive collar radius, extend its angular
reparametrization to the marked surface. Compactness supplies continuity of the global inverse.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
def exteriorCircleRephase : MarkedSurface ≃ₜ MarkedSurface := by
  let a := exteriorRephaseSlice f hf R hR
  let g := patch (fun t ↦ a t)
  have hc : Continuous g := patch_cont _ (R / 2)
    ((exteriorPhaseIsotopy f hf).toContinuousMap.continuous.comp
      (((timeAt_cont (R / 2) (half_pos hR)).comp continuous_snd).prodMk continuous_fst))
    (fun _ ht ↦ slice_far f hf R hR ht)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g
    ⟨(patch_inverse a).injective,(patch_inverse (fun t ↦ (a t).symm)).surjective⟩) hc

/-- Given a degree-one circle homeomorphism and a positive collar radius, the relative angular
reparametrization preserves signed height throughout the exterior cylinder. (Paper X, §2.2,
lines 652–656 and §2.4, lines 864–883). -/
theorem exteriorCircleRephase_cylinder (q : Circle × ℝ) :
    exteriorCircleRephase f hf R hR (cuffInclusion 2 q) =
      cuffInclusion 2 (exteriorRephaseSlice f hf R hR q.2 q.1,q.2) :=
  patch_cuff (fun t ↦ exteriorRephaseSlice f hf R hR t) q

/-- Given a degree-one circle homeomorphism and a positive collar radius, the relative angular
reparametrization realizes exactly the prescribed phase on the exterior marked circle. (Paper X,
§2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exteriorCircleRephase_center (w : Circle) :
    exteriorCircleRephase f hf R hR (markedCuff 2 w) = markedCuff 2 (f w) := by
  change exteriorCircleRephase f hf R hR (cuffInclusion 2 (w,0)) = _
  rw [exteriorCircleRephase_cylinder]
  change cuffInclusion 2 ((exteriorPhaseIsotopy f hf).homeomorph (timeAt (R / 2) _ 0) w,0) = _
  rw [timeAt_zero]
  change cuffInclusion 2 ((exteriorPhaseIsotopy f hf).finalHomeomorph w,0) = _
  rw [phase_final]
  rfl

/-- Given a degree-one circle homeomorphism, a positive collar radius and a point outside the
compact half-radius exterior band, the relative angular reparametrization fixes that point.
(Paper X, §2.2, lines 652–656 and §2.4, lines 864–883). -/
theorem exteriorCircleRephase_outside {x : MarkedSurface}
    (hx : x ∉ cuffInclusion 2 '' (univ ×ˢ Icc (-(R / 2)) (R / 2))) :
    exteriorCircleRephase f hf R hR x = x :=
  patch_far _ (R / 2) (fun _ ht ↦ slice_far f hf R hR ht) hx

/-- Given a degree-one circle homeomorphism and a positive collar radius, the closure of the
moved set lies in the requested open exterior band. (Paper X, §2.2, lines 652–656 and §2.4,
lines 864–883). -/
theorem exteriorCircleRephase_support :
    closure {x | exteriorCircleRephase f hf R hR x ≠ x} ⊆
      cuffInclusion 2 '' (univ ×ˢ Ioo (-R) R) := by
  have hs : {x | exteriorCircleRephase f hf R hR x ≠ x} ⊆ band (R / 2) := by
    intro x hx
    by_contra hb
    exact hx (exteriorCircleRephase_outside f hf R hR hb)
  intro x hx
  obtain ⟨q,hq,rfl⟩ := closure_minimal hs (band_closed _) hx
  exact ⟨q,⟨mem_univ _,by linarith [hq.2.1],by linarith [hq.2.2]⟩,rfl⟩

/-- Given a degree-one circle homeomorphism and a positive collar radius, the relative angular
reparametrization preserves both complete self-cuff cylinders pointwise. (Paper X, §2.2, lines
652–656 and §2.4, lines 864–883). -/
theorem exteriorCircleRephase_self (i : Fin 2) (q : Circle × ℝ) :
    exteriorCircleRephase f hf R hR (cuffInclusion i.castSucc q) = cuffInclusion i.castSucc q := by
  apply exteriorCircleRephase_outside
  rintro ⟨z,_,he⟩
  exact Fin.castSucc_ne_last i (congrArg Sigma.fst (OpenGlue.inl_injective he.symm))

end ExoticS4.KnotBar.StandardMarking
