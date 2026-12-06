/-
Full normal equations on the overlap of fixed and carried pole readings
(F l.596–598, 1756–1762).
-/
module

public import ExoticS4.Lib.Movie.PoleFramingComparison
public import ExoticS4.Lib.Movie.Germs
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# The common pole-chart domain

Read the same spherical point first in the moving chart and then in the
reference chart. This compares the fixed normal equation in the moving
coordinates to the carried normal equation, which is a product in those
coordinates. The original pole and the moving pole have to be excluded
on the sphere. Both exclusions are automatically satisfied on the link
when the moving pole misses it.
-/

public noncomputable section

namespace ExoticS4.Movie.PolePlacement

open Set Metric Filter Function TauCeti
open scoped Manifold ContDiff Topology

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

local notation "Sphere" => sphere (0 : E4) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Reading" => ModelWithCorners.prod 𝓘(ℝ, ℝ) (𝓡 3)

variable {S : TopologicalSpace.Opens ℝ} {L : FramedLink}
  (A : PolePlacement S) (p : LinkPole L)

private def fullDomain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} (e : M ≃ₘ⟮I, I⟯ M) :
    PartialDiffeomorph I I M M ∞ where
  toPartialEquiv :=
    { toFun := e
      invFun := e.symm
      source := univ
      target := univ
      map_source' := fun {_} _ => mem_univ _
      map_target' := fun {_} _ => mem_univ _
      left_inv' := fun {_} _ => e.symm_apply_apply _
      right_inv' := fun {_} _ => e.apply_symm_apply _ }
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := e.contMDiff.contMDiffOn
  contMDiffOn_invFun := e.symm.contMDiff.contMDiffOn

private def referenceChart :
    PartialDiffeomorph Reading Reading (S × Sphere) (S × E3) ∞ :=
  (fullDomain (Diffeomorph.refl 𝓘(ℝ, ℝ) S ∞)).prod
    ((stereographic' 3 p.point).toPartialDiffeomorph (stereographic'_mem_maximalAtlas p.point))

private theorem referenceChart_app (z : S × Sphere) :
    referenceChart p z = (z.1, stereographic' 3 p.point z.2) := by
  simp only [referenceChart, PartialDiffeomorph.prod_apply,
    OpenPartialHomeomorph.coe_toPartialDiffeomorph]
  rfl

private theorem referenceChart_inv (z : S × E3) :
    (referenceChart p).symm z = (z.1, (stereographic' 3 p.point).symm z.2) := by
  simp only [referenceChart, PartialDiffeomorph.prod_symm, PartialDiffeomorph.prod_apply,
    OpenPartialHomeomorph.coe_toPartialDiffeomorph_symm]
  rfl

private theorem referenceChart_source :
    (referenceChart (S := S) p).source = {z | z.2 ≠ p.point} := by
  simp only [referenceChart, PartialDiffeomorph.prod_source]
  change (univ : Set S) ×ˢ
    (((stereographic' 3 p.point).toPartialDiffeomorph
      (stereographic'_mem_maximalAtlas p.point)).toPartialEquiv.source) = _
  simp only [OpenPartialHomeomorph.toPartialDiffeomorph_toPartialEquiv, stereographic'_source]
  ext z
  simp only [mem_prod, mem_univ, true_and, mem_compl_iff, mem_singleton_iff, mem_ofPred_eq]

private theorem referenceChart_target :
    (referenceChart (S := S) p).target = univ := by
  simp only [referenceChart, PartialDiffeomorph.prod_target]
  change (univ : Set S) ×ˢ
    (((stereographic' 3 p.point).toPartialDiffeomorph
      (stereographic'_mem_maximalAtlas p.point)).toPartialEquiv.target) = _
  simp only [OpenPartialHomeomorph.toPartialDiffeomorph_toPartialEquiv, stereographic'_target,
    univ_prod_univ]

/-- From the fixed-link reading to the product reading, through the same
spherical point in the two charts (F l.596–598). -/
def fixedToCarried :
    PartialDiffeomorph Reading Reading (S × E3) (S × E3) ∞ :=
  (((referenceChart (S := S) p).symm.trans (fullDomain A.motion)).trans
    (referenceChart p))

theorem fixedToCarried_apply (z : S × E3) :
    A.fixedToCarried p z = (z.1, stereographic' 3 p.point (A.lift p.point z)) := by
  simp only [fixedToCarried, PartialDiffeomorph.coe_trans, comp_apply,
    referenceChart_app, referenceChart_inv]
  exact Prod.ext (A.fst_motion _) rfl

/-- The source excludes only the old pole in the moving coordinates. -/
theorem fixedToCarried_source (z : S × E3) :
    z ∈ (A.fixedToCarried p).source ↔ A.lift p.point z ≠ p.point := by
  simp only [fixedToCarried, PartialDiffeomorph.trans_source, PartialDiffeomorph.coe_trans,
    comp_apply, mem_inter_iff, mem_preimage]
  change (z ∈ (referenceChart p).target ∧ True) ∧
    A.motion ((referenceChart p).symm z) ∈ (referenceChart p).source ↔ _
  simp only [referenceChart_target, mem_univ, and_self, referenceChart_inv,
    referenceChart_source, mem_ofPred_eq, lift, true_and]

/-- The target excludes only the moving pole in the old coordinates. -/
theorem fixedToCarried_target (z : S × E3) :
    z ∈ (A.fixedToCarried p).target ↔
      (stereographic' 3 p.point).symm z.2 ≠ A.pole p.point z.1 := by
  simp only [fixedToCarried, PartialDiffeomorph.trans_target, mem_inter_iff, mem_preimage]
  change (z ∈ (referenceChart p).target) ∧ True ∧
    A.motion.symm ((referenceChart p).symm z) ∈ (referenceChart p).source ↔ _
  simp only [referenceChart_target, mem_univ, referenceChart_inv, true_and,
    referenceChart_source, mem_ofPred_eq]
  simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using
    A.mem_source_iff p.point (z.1, (stereographic' 3 p.point).symm z.2)

/-- On the overlap, both equations evaluate at the very same spherical point,
also off the carrier (F l.596–598, 1756–1762). -/
theorem fixedToCarried_equation {z : S × E3} (hz : z ∈ (A.fixedToCarried p).source) :
    (A.carriedLinkTrace p).f (A.fixedToCarried p z) = (A.fixedLinkTrace p).f z := by
  rw [fixedToCarried_apply, carriedLinkTrace_eq_product, fixedLinkTrace_equation]
  simp only [comp_apply, LinkPole.equation, LinkPole.lift]
  change L.f ((stereographic' 3 p.point).symm (stereographic' 3 p.point (A.lift p.point z))) =
    L.f (A.lift p.point z)
  rw [(stereographic' 3 p.point).left_inv
    (by simpa using (A.fixedToCarried_source p z).mp hz)]

/-- The chart overlap contains the complete fixed trace and maps it onto the
complete carried trace, provided the moving pole avoids the link (F l.590–598). -/
theorem fixedToCarried_carrier (avoids : ∀ t, (A.pole p.point t : E4) ∉ linkSupport L) :
    (A.fixedLinkTrace p).carrier ⊆ (A.fixedToCarried p).source ∧
      (A.fixedToCarried p) '' (A.fixedLinkTrace p).carrier = (A.carriedLinkTrace p).carrier := by
  have hSource : (A.fixedLinkTrace p).carrier ⊆ (A.fixedToCarried p).source :=
    fun z hz => (A.fixedToCarried_source p z).mpr fun h =>
      p.avoids (h ▸ (A.mem_fixedLinkTrace p z).mp hz)
  have hTarget : (A.carriedLinkTrace p).carrier ⊆ (A.fixedToCarried p).target := by
    rw [A.carriedLinkTrace_eq_product p]
    exact fun z hz => (A.fixedToCarried_target p z).mpr fun h => avoids z.1 (h ▸ hz.2)
  have hCarrier {z : S × E3} (hz : z ∈ (A.fixedToCarried p).source) :
      A.fixedToCarried p z ∈ (A.carriedLinkTrace p).carrier ↔
        z ∈ (A.fixedLinkTrace p).carrier := by
    rw [fixedToCarried_apply, carriedLinkTrace_eq_product, mem_fixedLinkTrace]
    simp only [mem_prod, mem_univ, true_and, LinkPole.support, LinkPole.lift,
      mem_preimage]
    rw [(stereographic' 3 p.point).left_inv
      (by simpa using (A.fixedToCarried_source p z).mp hz)]
  refine ⟨hSource, Subset.antisymm ?_ ?_⟩
  · exact fun _ ⟨z, hz, hw⟩ => hw ▸ (hCarrier (hSource hz)).mpr hz
  · intro w hw
    have hLift := (A.fixedToCarried p).map_target (hTarget hw)
    have hReturn := (A.fixedToCarried p).right_inv (hTarget hw)
    exact ⟨_, (hCarrier hLift).mp (hReturn.symm ▸ hw), hReturn⟩

/-- In the new coordinates the equality is an equality of full germs around
the entire sheet (F l.596–598). -/
theorem fixedToCarried_sameGerm (avoids : ∀ t, (A.pole p.point t : E4) ∉ linkSupport L) :
    (A.fixedLinkTrace p).SameGerm
      ⟨(A.fixedLinkTrace p).carrier, (A.carriedLinkTrace p).f ∘ A.fixedToCarried p⟩ := by
  have hNear : ∀ᶠ z in 𝓝ˢ (A.fixedLinkTrace p).carrier, z ∈ (A.fixedToCarried p).source :=
    mem_nhdsSet_iff_forall.mpr fun _ hx =>
      (A.fixedToCarried p).open_source.mem_nhds ((A.fixedToCarried_carrier p avoids).1 hx)
  exact ⟨rfl, hNear.mono fun _ hz => (A.fixedToCarried_equation p hz).symm⟩

/-- A stationary part of the sphere motion gives the identity on its
coordinates. In particular the full overlap comparison is the identity
through either cut wherever the motion is stationary on a padded band. -/
theorem fixedToCarried_at_fixed (z : S × E3)
    (h : A.motion (z.1, (stereographic' 3 p.point).symm z.2) =
      (z.1, (stereographic' 3 p.point).symm z.2)) :
    A.fixedToCarried p z = z := by
  rw [fixedToCarried_apply, show A.lift p.point z = (stereographic' 3 p.point).symm z.2
    from congrArg Prod.snd h, (stereographic' 3 p.point).right_inv (by simp)]

/-- A half-turn of the normal equation on one slice already prevents a
stationary full-germ identification at a point of that slice. The sign
change preserves the orientation of the two-dimensional normal plane
(F l.596–598, 1756–1762). -/
theorem not_sameGerm_of_halfTurn (t : S) {x : E3} (hx : x ∈ p.support)
    (h : (fun y => (A.fixedLinkTrace p).f (t, y)) =ᶠ[𝓝 x] -p.equation) :
    ¬ (A.fixedLinkTrace p).SameGerm (A.carriedLinkTrace p) := by
  intro hGerm
  have hMem : (t, x) ∈ (A.fixedLinkTrace p).carrier := by
    rw [hGerm.1, A.carriedLinkTrace_eq_product p]
    exact ⟨mem_univ _, hx⟩
  have hNear := hGerm.2.filter_mono (nhds_le_nhdsSet hMem)
  have hSlice : ContinuousAt (fun y : E3 => (t, y)) x :=
    continuous_const.prodMk continuous_id |>.continuousAt
  have hNeg : p.equation =ᶠ[𝓝 x] -p.equation := by
    have hProduct := (hNear.comp_tendsto hSlice).symm.trans h
    rw [A.carriedLinkTrace_eq_product p] at hProduct
    exact hProduct
  have hD : fderiv ℝ p.equation x = -fderiv ℝ p.equation x :=
    hNeg.fderiv_eq.trans fderiv_neg
  obtain ⟨v, hv⟩ := p.surjective_fderiv_equation hx
    (WithLp.toLp 2 fun _ : Fin 2 => (1 : ℝ))
  have he := congrArg (fun D : E3 →L[ℝ] E2 => D v 0) hD
  norm_num [hv] at he

end ExoticS4.Movie.PolePlacement
