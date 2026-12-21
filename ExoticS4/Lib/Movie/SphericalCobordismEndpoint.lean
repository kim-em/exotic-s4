module

public import ExoticS4.Lib.Movie.SphericalCobordismPole
public import ExoticS4.Lib.Movie.SmoothLinkFraming
import ExoticS4.Lib.Movie.ProjectionDiagonal

/-! # The prescribed diagram coordinates on a spherical cobordism collar -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Metric Filter Function TauCeti
open scoped ContDiff Manifold Topology

local instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩
local notation "Sphere" => sphere (0 : E4) 1
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "AllRadii" => (⊤ : TopologicalSpace.Opens ℝ)

namespace PolePlacement

private def stereographicAxes (p : Sphere) (Q : E4 ≃ₗᵢ[ℝ] E4) : E3 ≃ₗᵢ[ℝ] E3 :=
  let e := Q.toLinearIsometry.stereographicModelMap p (m := 3) (n := 3)
  LinearIsometryEquiv.ofSurjective e (LinearMap.injective_iff_surjective.mp e.injective)

/-- Coordinates of the selected regular diagram in a stationary slice of the
moving stereographic placement. Undo the actual ambient comparison of the
endpoint diagram and then express the result in the transported axes
(F l.582–598, 1272–1283). -/
@[no_expose] def diagramToMoving {L : FramedLink} (p : Sphere) (q : LinkPole L)
    (Q : E4 ≃ₗᵢ[ℝ] E4) : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3 :=
  (SmoothSphericalCrossings.ambientComparison L q).final.symm.trans
    (stereographicAxes p Q).symm.toContinuousLinearEquiv.toDiffeomorph

private theorem lift_diagramToMoving {S : TopologicalSpace.Opens ℝ} (A : PolePlacement S)
    {L : FramedLink} (p : Sphere) (q : LinkPole L) (Q : E4 ≃ₗᵢ[ℝ] E4)
    (hpq : Q.unitSphereEquiv p = q.point) {r : S}
    (hA : ∀ u : Sphere, A.motion (r, u) = (r, Q.unitSphereEquiv u)) (y : E3) :
    (A.lift p (r, diagramToMoving p q Q y) : E4) =
      q.lift ((SmoothSphericalCrossings.ambientComparison L q).final.symm y) := by
  let x := (SmoothSphericalCrossings.ambientComparison L q).final.symm y
  let z := (stereographic' 3 q.point).symm x
  let u := Q.unitSphereEquiv.symm z
  have hQ (v : Sphere) : Q.toLinearIsometry.unitSphereMap v = Q.unitSphereEquiv v :=
    Subtype.ext (by simp only [LinearIsometry.coe_unitSphereMap_apply,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply, LinearIsometryEquiv.coe_toLinearIsometry])
  have hz : z ≠ q.point := by
    simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using
      (stereographic' 3 q.point).map_target (x := x) (by simp)
  have hu : Q.unitSphereEquiv u = z := Q.unitSphereEquiv.apply_symm_apply z
  have hSource : u ∈ (stereographic' 3 p).source := by
    simpa only [stereographic'_source, mem_compl_iff, mem_singleton_iff] using
      (fun h : u = p => hz (hu.symm.trans ((congrArg Q.unitSphereEquiv h).trans hpq)))
  have hcoord : (stereographicAxes p Q) (stereographic' 3 p u) = x := by
    calc
      _ = stereographic' 3 (Q.toLinearIsometry.unitSphereMap p)
          (Q.toLinearIsometry.unitSphereMap u) :=
        (Q.toLinearIsometry.stereographic'_unitSphereMap (n := 3) (m := 3) p u).symm
      _ = stereographic' 3 q.point z := by rw [hQ, hQ, hpq, hu]
      _ = x := (stereographic' 3 q.point).right_inv (by simp)
  have hmove : diagramToMoving p q Q y = stereographic' 3 p u :=
    (stereographicAxes p Q).symm_apply_eq.mpr hcoord.symm
  have hInv : (stereographic' 3 p).symm (diagramToMoving p q Q y) = u :=
    (congrArg (stereographic' 3 p).symm hmove).trans ((stereographic' 3 p).left_inv hSource)
  exact congrArg Subtype.val (show A.lift p (r, diagramToMoving p q Q y) = z from
    (congrArg Prod.snd (hA _)).trans ((congrArg Q.unitSphereEquiv hInv).trans
      (Q.unitSphereEquiv.apply_symm_apply z)))

end PolePlacement

namespace SphericalCobordism

/-- The physical surface in radius and moving stereographic coordinates. The
ordered normal equation is pulled back from the original filling
(F l.582–605). -/
def projectedShell {source target : FramedLink} (S : SphericalCobordism source target)
    (A : PolePlacement AllRadii) (p : Sphere) : SurfaceData (AllRadii × E3) where
  carrier := {z | (z.1 : ℝ) ∈ Icc (1 / 2 : ℝ) 1 ∧
    (z.1 : ℝ) • (A.lift p z : E4) ∈ S.filling.surface.carrier}
  f z := S.filling.surface.f ((z.1 : ℝ) • (A.lift p z : E4))

open SmoothSphericalCrossings in
private theorem mem_diagram_range {L : FramedLink} (q : LinkPole L) (y : E3) :
    (SmoothSphericalCrossings.ambientComparison L q).final.symm y ∈ q.support ↔
      y ∈ range (SmoothSphericalCrossings.point L q) := by
  constructor
  · intro hy
    obtain ⟨i, z, hz⟩ := SphericalLinkCircles.projected_surjective L q ⟨_, hy⟩
    let w := (parameterChange L q i).symm z
    have hw : parameterChange L q i w = z := (parameterChange L q i).apply_symm_apply z
    refine ⟨⟨i, w⟩, ?_⟩
    rw [← ambientComparison_apply, hw, hz, ← Diffeotopy.final_apply,
      Diffeomorph.apply_symm_apply]
  · rintro ⟨⟨i, z⟩, rfl⟩
    rw [← ambientComparison_apply, ← Diffeotopy.final_apply, Diffeomorph.symm_apply_apply]
    exact SphericalLinkCircles.projected_mem L q i _

open SmoothSphericalCrossings in
/-- A conical collar in a stationary slice has the exact product carrier and
ordered normal equation of the selected diagram in its own spatial
coordinates (F l.582–598, 1272–1283). -/
theorem projectedShell_diagram {source target L : FramedLink} (S : SphericalCobordism source target)
    (A : PolePlacement AllRadii) (p : Sphere) (q : LinkPole L) (Q : E4 ≃ₗᵢ[ℝ] E4)
    (hpq : Q.unitSphereEquiv p = q.point) {r : AllRadii} (hr : (r : ℝ) ∈ Icc (1 / 2 : ℝ) 1)
    (hA : ∀ u : Sphere, A.motion (r, u) = (r, Q.unitSphereEquiv u))
    (hCone : ∀ u : Sphere,
      S.filling.surface.f ((r : ℝ) • (u : E4)) = L.f ((r : ℝ) • (u : E4)) ∧
        ((r : ℝ) • (u : E4) ∈ S.filling.surface.carrier ↔ (r : ℝ) • (u : E4) ∈ L.cone))
    (y : E3) :
    ((r, PolePlacement.diagramToMoving p q Q y) ∈ (S.projectedShell A p).carrier ↔
      y ∈ range (point L q)) ∧
      (S.projectedShell A p).f (r, PolePlacement.diagramToMoving p q Q y) =
        normalEquation L q y := by
  let u := A.lift p (r, PolePlacement.diagramToMoving p q Q y)
  have hrl : 0 < (r : ℝ) := lt_of_lt_of_le (by norm_num) hr.1
  have hu := A.lift_diagramToMoving p q Q hpq hA y
  refine ⟨?_, (hCone u).1.trans ((L.f_smul r hrl u).trans ?_)⟩
  · change ((r : ℝ) ∈ Icc (1 / 2 : ℝ) 1 ∧ (r : ℝ) • (u : E4) ∈ S.filling.surface.carrier) ↔ _
    rw [and_iff_right hr, (hCone u).2, L.smul_mem_cone r hrl]
    have hsupport : (u : E4) ∈ L.cone ↔ (ambientComparison L q).final.symm y ∈ q.support := by
      change (u : E4) ∈ L.cone ↔ q.lift ((ambientComparison L q).final.symm y) ∈ linkSupport L
      rw [← hu]
      exact (and_iff_left u.property).symm
    exact hsupport.trans (mem_diagram_range q y)
  · simpa only [normalEquation, SphericalLinkCircles.transportedEquation, LinkPole.equation,
      Diffeotopy.final_def, Diffeotopy.symm_timeSlice_apply] using congrArg L.f hu

end SphericalCobordism

namespace SmoothSphericalCrossings

/-- A smooth continuation of a component of the prescribed diagram has no
Reidemeister I branch on a neighbourhood of any compact angular interval at
the end. In the same neighbourhood there are no equal-height double points
near the diagonal of that component's angle coordinates (F l.582–605,
1272–1275). -/
theorem exists_near_endpoint_no_branch_or_diagonal {L : FramedLink} (p : LinkPole L)
    (i : Fin (SphericalLinkCircles.count L)) {r : ℝ} {g : ℝ × ℝ → ℝ × ℝ} (hg : ContDiff ℝ ∞ g)
    (hEnd : ∀ t, g (r, t) = projectedPoint L p ⟨i, Circle.exp t⟩)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ T : Set ℝ, ∃ N : Set (ℝ × ℝ), IsOpen T ∧ r ∈ T ∧ IsOpen N ∧
      (∀ t ∈ K, (t, t) ∈ N) ∧
      ∀ s ∈ T, ∀ t u, (t, u) ∈ N →
        deriv (fun v => g (s, v)) t ≠ 0 ∧ (g (s, t) = g (s, u) → t = u) := by
  have hNonzero (t : ℝ) : deriv (fun v => g (r, v)) t ≠ 0 := by
    rw [funext hEnd]
    exact (deriv_comp_circleExp_ne_zero_and_range_mfderiv
      (((regular L p).1 i).mfderiv_injective (by simp) (Circle.exp t))).1
  let velocity := fun z : ℝ × ℝ => deriv (fun t => g (z.1, t)) z.2
  have hVelocity : Continuous velocity := by
    simpa only [velocity, ← fderiv_apply_one_eq_deriv, fun z : ℝ × ℝ =>
      fderiv_slice_right (hg.differentiable (by simp) z), ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, Prod.mk.eta] using
      (hg.continuous_fderiv (by simp)).clm_apply (continuous_const (y := ((0, 1) : ℝ × ℝ)))
  let double := {z : ℝ × (ℝ × ℝ) | z.2.1 ≠ z.2.2 ∧ g (z.1, z.2.1) = g (z.1, z.2.2)}
  let W := {z : ℝ × (ℝ × ℝ) | velocity (z.1, z.2.1) ≠ 0} ∩ (closure double)ᶜ
  have hW : IsOpen W := (isOpen_ne_fun (hVelocity.comp
    (continuous_fst.prodMk continuous_snd.fst)) continuous_const).inter
      isClosed_closure.isOpen_compl
  let diag := (fun t : ℝ => (t, t)) '' K
  have hDiag : IsCompact diag := hK.image (continuous_id.prodMk continuous_id)
  have hProd : {r} ×ˢ diag ⊆ W := by
    rintro ⟨s, t, u⟩ ⟨hs, ⟨v, -, hv⟩⟩
    have hs_eq : s = r := mem_singleton_iff.mp hs
    subst s
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hv
    have hInj : Injective (fderiv ℝ (fun t => g (r, t)) v) := by
      intro t u htu
      simpa only [fderiv_eq_smul_deriv, smul_left_inj (hNonzero v)] using htu
    exact ⟨hNonzero v, notMem_closure_doublePoints_of_immersion hg (r, v) hInj⟩
  obtain ⟨T, N, hT, hN, hr, hKN, hTN⟩ := generalized_tube_lemma
    (isCompact_singleton (x := r)) hDiag hW hProd
  exact ⟨T, N, hT, hr rfl, hN, fun t ht => hKN ⟨t, ht, rfl⟩, fun s hs t u htu =>
    let h := hTN (show (s, t, u) ∈ T ×ˢ N from ⟨hs, htu⟩)
    ⟨h.1, fun he => by_contra fun hne => h.2 (subset_closure ⟨hne, he⟩)⟩⟩

end SmoothSphericalCrossings

end ExoticS4.Movie
