import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Transport of the two boundary-handle feet in a supplied product collar

X 1448–1455. Transport the union of the two compact feet along the negative
collar of the original knot exterior. A closed set disjoint from their tracks
can contain the old handle attachments and a neighborhood of the surgery ribbons.
-/

open Set Topology Manifold
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar

noncomputable section

private abbrev SurfModel := 𝓘(ℝ, ℂ)
private abbrev ThreeModel := 𝓘(ℝ, ℂ × ℝ)
private abbrev CollarModel := SurfModel.prod 𝓘(ℝ, ℝ)

variable {S M : Type*}
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold SurfModel ∞ S]
  [TopologicalSpace M]
  [ChartedSpace (ℂ × ℝ) M] [IsManifold ThreeModel ∞ M]

private def collarSlice (e : OpenPartialHomeomorph (S × ℝ) M)
    (smooth : ContMDiff CollarModel ThreeModel ∞ e) (d : ℝ) :
    C^∞⟮SurfModel, S; ThreeModel, M⟯ :=
  ⟨fun x ↦ e (x, d), smooth.comp (contMDiff_id.prodMk contMDiff_const)⟩

private theorem collarSlice_embedding (e : OpenPartialHomeomorph (S × ℝ) M)
    (he : e.source = univ) (smooth : ContMDiff CollarModel ThreeModel ∞ e)
    (smoothInv : ContMDiffOn ThreeModel CollarModel ∞ e.symm e.target) (d : ℝ) :
    IsSmoothEmbedding SurfModel ThreeModel ∞ (collarSlice e smooth d) := by
  refine ⟨(collarSlice e smooth d).contMDiff.isImmersion_of_injective_mfderiv (by simp) ?_,
    (e.isOpenEmbedding he).isEmbedding.comp (isEmbedding_prodMkLeft d)⟩
  intro x
  let slice (y : S) : S × ℝ := (y, d)
  have hs : ContMDiff SurfModel CollarModel ∞ slice := contMDiff_id.prodMk contMDiff_const
  have hm : e.MDifferentiable CollarModel ThreeModel :=
    ⟨smooth.contMDiffOn.mdifferentiableOn (by simp), smoothInv.mdifferentiableOn (by simp)⟩
  have hi : Function.Injective (mfderiv SurfModel CollarModel slice x) := by
    rw [show slice = (fun y : S ↦ (id y, d)) from rfl,
      mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id, mfderiv_const]
    exact fun _ _ h ↦ congrArg Prod.fst h
  have hc := mfderiv_comp x (smooth.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  exact hc.symm ▸ (hm.mfderiv_injective (by simp [he])).comp hi

private def collarSlide (e : OpenPartialHomeomorph (S × ℝ) M) (he : e.source = univ)
    (sm : ContMDiff CollarModel ThreeModel ∞ e)
    (si : ContMDiffOn ThreeModel CollarModel ∞ e.symm e.target) (a b : ℝ) :
    TauCeti.SmoothIsotopy (collarSlice e sm a) (collarSlice e sm b) where
  toContMDiffMap :=
    ⟨fun p ↦ e (p.2, a + (b - a) * p.1.val), sm.comp (contMDiff_snd.prodMk
      (contMDiff_const.add (contMDiff_const.mul
        (contMDiff_subtypeVal_Icc.comp contMDiff_fst))))⟩
  map_zero_left x := by change e (x, a + (b - a) * 0) = e (x, a); rw [mul_zero, add_zero]
  map_one_left x := by
    change e (x, a + (b - a) * 1) = e (x, b)
    rw [mul_one, add_comm a, sub_add_cancel]
  isSmoothEmbedding t := collarSlice_embedding e he sm si (a + (b - a) * t.val)

variable [T2Space M] [SigmaCompactSpace M]

/-- Move the compact feet between two heights in a supplied negative product collar
while fixing the prescribed closed set pointwise (X 1448–1455). The avoidance
hypothesis can protect the prescribed surgery framings by including neighborhoods
of both ribbons in the fixed set. -/
theorem exists_move_boundaryHandle_feet
    (e : OpenPartialHomeomorph (S × ℝ) M) (he : e.source = univ)
    (sm : ContMDiffOn CollarModel ThreeModel ∞ e e.source)
    (si : ContMDiffOn ThreeModel CollarModel ∞ e.symm e.target)
    {feet : Set S} (hfeet : IsCompact feet) {fixed : Set M} (hf : IsClosed fixed)
    (a b : ℝ) (havoid : ∀ (t : I) (x : S), x ∈ feet → e (x, a + (b - a) * t.val) ∉ fixed) :
    ∃ Φ : TauCeti.Diffeotopy ThreeModel ∞ M, ∃ support : Set M, IsCompact support ∧
      (∀ (t : I) y, y ∉ support → Φ (t, y) = y) ∧
      (∀ (t : I) x, x ∈ feet →
        Φ (t, e (x, a)) = e (x, a + (b - a) * (unitInterval.smoothTransition t).val)) ∧
      (∀ (t : I) y, y ∈ fixed → Φ (t, y) = y) := by
  have hsm := contMDiffOn_univ.mp (he ▸ sm)
  let F := collarSlide e he hsm si a b
  exact F.exists_diffeotopy_apply_eq_of_forall_notMem
    (m := ⊤) hfeet hfeet hf havoid (fun _ _ hx hn ↦ (hn hx).elim) le_top le_top

end

end ExoticS4.KnotBar
