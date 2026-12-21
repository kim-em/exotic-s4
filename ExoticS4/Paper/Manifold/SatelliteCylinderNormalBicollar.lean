import ExoticS4.External.DiffTopSurfaceCircle
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.ModelTransport.EuclideanSpace
import TauCeti.Geometry.Manifold.Orientation.Euclidean.Basic
import TauCeti.Geometry.Manifold.Orientation.Prod
import TauCeti.Geometry.Manifold.Orientation.Pullback

/-!
# Smooth bicollars of embedded circles in the cylinder

The tubular neighborhood of a smoothly embedded circle in the cylinder gives
a smooth bicollar in any prescribed open neighborhood of its image. The
bicollar extends the given parametrization along the zero section. These
constructions are used for the marked annuli associated to Paper X §2.2,
lines 649–656, and the knot-bar marking in §2.4, lines 857–875.
-/

open Function Set TauCeti Topology
open scoped Manifold ContDiff

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderEmbedding := SmoothEmbedding (𝓡 1) CylinderModel ∞ Circle Cylinder
private abbrev Bicollar := PartialDiffeomorph CylinderModel CylinderModel Cylinder Cylinder ∞

private theorem exists_bicollar_of_diffeomorph
    {S : Type} [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    (c : Cylinder ≃ₘ⟮CylinderModel, 𝓡 2⟯ S)
    (f : CylinderEmbedding) {U : Set Cylinder} (hU : IsOpen U) (hf : range f ⊆ U) :
    ∃ b : Bicollar, b.source = univ ∧ b.target ⊆ U ∧ ∀ z, b (z, 0) = f z := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨by simp⟩
  let o : TauCeti.Manifold.Orientation CylinderModel Cylinder (Fin 2) :=
    Complex.orientation.sphereOrientation.prod TauCeti.Manifold.Orientation.real
  let oS := o.pullback (c.symm.contMDiff.of_le (by simp))
    (c.symm.isLocalDiffeomorph.isInvertible_mfderiv (by simp)) (by simp)
  let d : C(Circle, S) := ⟨c ∘ f, c.continuous.comp f.contMDiff.continuous⟩
  have hi (z : Circle) : Injective (mfderiv (𝓡 1) (𝓡 2) d z) :=
    injective_mfderiv_comp (f := f) (g := c)
      ((c.isLocalDiffeomorph (f z)).isInvertible_mfderiv (by simp)).injective
      (f.isImmersion.mfderiv_injective (by simp) z)
  have hd : range d ⊆ c.symm ⁻¹' U := by
    rintro _ ⟨z, rfl⟩
    change c.symm (c (f z)) ∈ U
    rw [c.symm_apply_apply]
    exact hf (mem_range_self _)
  obtain ⟨b, hs, ht, h0⟩ := External.DiffTop.exists_surfaceCircle_collar oS d
    (c.toHomeomorph.isEmbedding.comp f.isEmbedding) (c.contMDiff.comp f.contMDiff)
    hi _ (hU.preimage c.symm.continuous) hd
  refine ⟨b.trans c.symm.toPartialDiffeomorph, ?_, ?_, fun z ↦ ?_⟩
  · simp [Diffeomorph.toPartialDiffeomorph_toPartialEquiv, hs]
  · intro x hx
    have h : c x ∈ b.target := hx.2
    have h' : c.symm (c x) ∈ U := ht h
    rwa [c.symm_apply_apply] at h'
  · change c.symm (b (z, 0)) = f z
    rw [h0]
    exact c.symm_apply_apply _

private def cylinderEuclideanModel : ModelProd (EuclideanSpace ℝ (Fin 1)) ℝ
    ≃ₘ⟮CylinderModel, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) where
  toEquiv := (EuclideanSpace.swapConsDiffeomorph 1 ⊤).toEquiv
  contMDiff_toFun := (EuclideanSpace.swapConsDiffeomorph 1 ∞).contMDiff.congr fun _ ↦ by simp
  contMDiff_invFun := (EuclideanSpace.swapConsDiffeomorph 1 ∞).symm.contMDiff.congr fun _ ↦ by simp

/-- Given a smooth embedding `f` of `Circle` into `Circle × ℝ` whose image lies in an open set `U`,
there exists a smooth bicollar in `U` extending `f` at normal coordinate zero (for the marking in
Paper X, §2.2, lines 649–656, and §2.4, lines 857–875). -/
theorem exists_preferredTransition_normalBicollar
    (f : CylinderEmbedding) {U : Set Cylinder} (hU : IsOpen U) (hf : range f ⊆ U) :
    ∃ b : Bicollar, b.source = univ ∧ b.target ⊆ U ∧ ∀ z, b (z, 0) = f z := by
  let := cylinderEuclideanModel.toHomeomorph.chartedSpaceComp Cylinder
  let := cylinderEuclideanModel.isManifold_chartedSpaceComp Cylinder
  exact exists_bicollar_of_diffeomorph
    (cylinderEuclideanModel.chartedSpaceCompDiffeomorph Cylinder).symm f hU hf

/-- Given a smooth bicollar `b` with `b.source = univ`, reversing the normal coordinate preserves
the target and the parametrization at zero, while negating the second component of the inverse
throughout the target (for the marking in Paper X, §2.2, lines 649–656, and §2.4,
lines 857–875). -/
theorem exists_preferredTransition_reversedBicollar
    (b : Bicollar) (hs : b.source = univ) :
    ∃ c : Bicollar, c.source = univ ∧ c.target = b.target ∧
      (∀ w, c (w, 0) = b (w, 0)) ∧ (∀ w t, c (w, t) = b (w, -t)) ∧
      ∀ x ∈ b.target, (c.symm x).2 = -(b.symm x).2 := by
  let e := (Diffeomorph.refl (𝓡 1) Circle ∞).prodCongr
    (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph
  refine ⟨e.toPartialDiffeomorph.trans b, ?_, ?_, fun w ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  · simp [Diffeomorph.toPartialDiffeomorph_toPartialEquiv, hs]
  · simp [Diffeomorph.toPartialDiffeomorph_toPartialEquiv]
  · change b (w, -(0 : ℝ)) = _
    rw [neg_zero]

/-- Given a smooth bicollar `b` with `b.source = univ` whose preimage of `K` is one of the two
closed half-cylinders, reorienting the normal coordinate gives a smooth bicollar with the same
target and zero-section parametrization whose preimage of `K` is the nonnegative half-cylinder
(for the marking in Paper X, §2.2, lines 649–656, and §2.4, lines 857–875). -/
theorem exists_preferredTransition_inwardBicollar
    (b : Bicollar) (hs : b.source = univ) {K : Set Cylinder}
    (hside : (∀ w t, b (w, t) ∈ K ↔ 0 ≤ t) ∨ (∀ w t, b (w, t) ∈ K ↔ t ≤ 0)) :
    ∃ c : Bicollar, c.source = univ ∧ c.target = b.target ∧
      (∀ w, c (w, 0) = b (w, 0)) ∧ ∀ x ∈ c.target, x ∈ K ↔ 0 ≤ (c.symm x).2 := by
  have hr (x : Cylinder) (hx : x ∈ b.target) : b (b.symm x) = x :=
    b.toPartialEquiv.right_inv hx
  rcases hside with hp | hn
  · refine ⟨b, hs, rfl, fun _ ↦ rfl, fun x hx ↦ ?_⟩
    have h := hp (b.symm x).1 (b.symm x).2
    rwa [Prod.mk.eta, hr x hx] at h
  · obtain ⟨c, hc, ht, h0, -, hinv⟩ := exists_preferredTransition_reversedBicollar b hs
    refine ⟨c, hc, ht, h0, fun x hx ↦ ?_⟩
    rw [ht] at hx
    rw [hinv x hx, neg_nonneg]
    have h := hn (b.symm x).1 (b.symm x).2
    rwa [Prod.mk.eta, hr x hx] at h

end ExoticS4.KnotBar.Satellite
