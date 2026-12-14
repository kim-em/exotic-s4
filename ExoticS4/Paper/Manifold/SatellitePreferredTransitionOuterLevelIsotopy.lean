import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Compactness.LocallyCompact
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Basic
import TauCeti.Geometry.Manifold.SmoothIsotopy.Basic
import TauCeti.Geometry.Manifold.SmoothIsotopy.Extension

/-!
# Relative isotopy extension for the preferred outer level circles

Given two smooth isotopies of parametrized circles whose tracks lie in disjoint open
subsets of the cylinder avoiding the zero-depth circle, relative isotopy extension
preserves the parametrizations and fixes a neighborhood of the zero-depth circle
(X, §2.2, lines 652–656, and §2.4, lines 864–883).
-/

open TauCeti Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace ExoticS4.KnotBar.Satellite

private abbrev Cylinder := Circle × ℝ
private abbrev CylinderModel := (𝓡 1).prod 𝓘(ℝ)
private abbrev CylinderDiff := Cylinder ≃ₘ⟮CylinderModel, CylinderModel⟯ Cylinder
private abbrev CylinderCurve := C^∞⟮𝓡 1, Circle; CylinderModel, Cylinder⟯

/-- Given a smooth isotopy of a parametrized circle whose full track lies in an open set,
a cylinder diffeomorphism realizes the endpoint map and is the identity off a compact
subset of that open set
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
private theorem exists_circleIsotopyExtension {f g : CylinderCurve}
    (F : SmoothIsotopy f g) {U : Set Cylinder} (hU : IsOpen U)
    (hF : ∀ t w, F (t, w) ∈ U) :
    ∃ H : CylinderDiff, (∀ w, H (f w) = g w) ∧
      ∃ K : Set Cylinder, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, H x = x := by
  have htrack : range F ⊆ U := by
    rintro _ ⟨⟨t, w⟩, rfl⟩
    exact hF t w
  obtain ⟨K, hK, hin, hout⟩ :=
    exists_compact_between (isCompact_range F.contMDiff.continuous) hU htrack
  obtain ⟨Φ, -, -, -, hΦ, hfix⟩ :=
    F.exists_diffeotopy_apply_eq_of_forall_notMem (m := (⊤ : ℕ∞))
      isCompact_univ isCompact_univ isOpen_interior.isClosed_compl
      (fun t w _ ↦ notMem_compl_iff.mpr (hin (mem_range_self (t, w))))
      (fun _ _ hw hn ↦ (hn hw).elim) le_top le_top
  refine ⟨Φ.final, fun w ↦ ?_, K, hK, hout, fun x hx ↦ ?_⟩
  · rw [Diffeotopy.final_apply, hΦ 1 w (mem_univ w), Set.Icc.coe_one,
      unitInterval.smoothTransition_one, F.apply_one]
  · rw [Diffeotopy.final_apply]
    exact hfix 1 x (fun h ↦ hx (interior_subset h))

/-- Given smooth isotopies of the two outer level circles to horizontal circles with
standard parametrizations and full tracks in disjoint open sets avoiding the zero-depth
circle, a compactly supported cylinder diffeomorphism realizes both endpoint maps and
fixes a neighborhood of the zero-depth circle
(X, §2.2, lines 652–656, and §2.4, lines 864–883). -/
theorem exists_preferredTransition_outerLevelDiffeomorph {f₁ g₁ f₂ g₂ : CylinderCurve}
    (F : SmoothIsotopy f₁ g₁) (G : SmoothIsotopy f₂ g₂)
    {a b : ℝ} (ha : ∀ w, g₁ w = (w, a)) (hb : ∀ w, g₂ w = (w, b))
    {U V : Set Cylinder} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hzero : ∀ w : Circle, (w, (0 : ℝ)) ∉ U ∪ V)
    (hF : ∀ t w, F (t, w) ∈ U) (hG : ∀ t w, G (t, w) ∈ V) :
    ∃ H : CylinderDiff, (∀ w, H (f₁ w) = (w, a)) ∧ (∀ w, H (f₂ w) = (w, b)) ∧
      (∀ w : Circle, H =ᶠ[𝓝 (w, 0)] id) ∧
      ∃ K : Set Cylinder, IsCompact K ∧ K ⊆ U ∪ V ∧ ∀ x ∉ K, H x = x := by
  obtain ⟨A, hA, K, hK, hKU, hAK⟩ := exists_circleIsotopyExtension F hU hF
  obtain ⟨B, hB, L, hL, hLV, hBL⟩ := exists_circleIsotopyExtension G hV hG
  have hsub : K ∪ L ⊆ U ∪ V := union_subset_union hKU hLV
  have hfix (x : Cylinder) (hx : x ∉ K ∪ L) : (A.trans B) x = x := by
    change B (A x) = x
    rw [hAK x (fun h ↦ hx (.inl h)), hBL x (fun h ↦ hx (.inr h))]
  refine ⟨A.trans B, fun w ↦ ?_, fun w ↦ ?_, fun w ↦ ?_, K ∪ L, hK.union hL, hsub, hfix⟩
  · have hu : g₁ w ∈ U := F.apply_one w ▸ hF 1 w
    change B (A (f₁ w)) = (w, a)
    rw [hA, hBL _ (fun h ↦ disjoint_left.mp hd hu (hLV h)), ha]
  · have hv : f₂ w ∈ V := G.apply_zero w ▸ hG 0 w
    change B (A (f₂ w)) = (w, b)
    rw [hAK _ (fun h ↦ disjoint_left.mp hd (hKU h) hv), hB, hb]
  · exact Filter.eventually_of_mem ((hK.union hL).isClosed.isOpen_compl.mem_nhds
      (show (w, (0 : ℝ)) ∉ K ∪ L from fun h ↦ hzero w (hsub h))) hfix

end ExoticS4.KnotBar.Satellite
