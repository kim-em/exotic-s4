module

public import ExoticS4.Paper.Manifold.RelativeHeegaard
public import Mathlib.Analysis.Convex.Contractible

/-! # Elementary relative stabilization and local ball nullhomotopy

A single elementary relative stabilization alters a relative Heegaard splitting
inside a smooth interior coordinate ball `B` (Scharlemann §3.1, Lemma 3.1;
X l.1445–1451, 1502–1504, 3421–3425): `S.positive ⊆ T.positive`, `T.positive`
is obtained from `S.positive` by attaching one closed one-handle inside `B`, and
the untouched negative smooth compression-body product is preserved away from
`B`.

Because the stabilizing ball is convex, any loop in `T.positive` supported
inside `B` — and in particular the new handle's core loop closed in the lower
half-ball — is proved locally nullhomotopic in `M`.
-/

public section

open Set Metric Topology TauCeti TauCeti.EuclideanHalfSpace
open scoped Manifold ContDiff unitInterval

namespace ExoticS4.KnotBar

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- One elementary local stabilization of a relative Heegaard splitting in an
interior coordinate ball `ball '' closedBall 0 1` (Scharlemann §3.1, Lemma 3.1;
X l.1445–1451, 1502–1504).

The old splitting meets the ball in the equatorial disk `{p 2 = 0}`; `T.positive`
is obtained from `S.positive` by attaching a single closed one-handle inside
`ball '' Metric.ball 0 1`; and the untouched negative product collar is preserved
away from the stabilizing ball (Decision 16 = A). -/
structure RelativeElementaryStabilization {b g : ℕ}
    (S : RelativeHeegaardSplitting M b g)
    (T : RelativeHeegaardSplitting M b (g + 1)) where
  /-- Smooth coordinates on a neighborhood of the closed stabilizing ball. -/
  ball : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M
  source_contains : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ ball.source
  smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡∂ 3) ∞ ball ball.source
  symm_smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ball.symm ball.target
  interior_ball : ball '' closedBall 0 1 ⊆ (𝓡∂ 3).interior M
  old_positive : S.positive ∩ (ball '' closedBall 0 1) =
    ball '' {p | p ∈ closedBall 0 1 ∧ p 2 ≤ 0}
  old_negative : S.negative ∩ (ball '' closedBall 0 1) =
    ball '' {p | p ∈ closedBall 0 1 ∧ 0 ≤ p 2}
  positive_subset : S.positive ⊆ T.positive
  positive_outside : S.positive \ (ball '' closedBall 0 1) =
    T.positive \ (ball '' closedBall 0 1)
  negative_outside : S.negative \ (ball '' closedBall 0 1) =
    T.negative \ (ball '' closedBall 0 1)
  /-- The single closed one-handle added to `S.positive` inside the ball. -/
  newHandle : C(closedBall (0 : ℂ) 1 × I, T.positive)
  newHandle_embedding : IsEmbedding newHandle
  newHandle_subset_ball : range (Subtype.val ∘ newHandle) ⊆ ball '' Metric.ball 0 1
  newHandle_covers : ∀ x : T.positive, x.val ∈ S.positive ∨ x ∈ range newHandle
  newHandle_attaches : ∀ p, (newHandle p).val ∈ S.positive ↔ p.2 = 0 ∨ p.2 = 1
  /-- The negative attachment locus grows only inside the projection of the
  stabilizing ball; the untouched negative product and lower collar agree
  pointwise with `S.product` and avoid the ball. -/
  footRegion_subset : S.handleFootRegion ⊆ T.handleFootRegion
  ball_disjoint_product : ∀ (x : ↥((𝓡∂ 3).boundary M)) (t : I),
    ((t : ℝ) ≤ 1 / 2 ∨ x ∈ T.handleFootRegionᶜ) →
      S.product (x, normalRay t) ∉ ball '' closedBall 0 1
  product_agrees : ∀ (x : ↥((𝓡∂ 3).boundary M)) (t : I),
    ((t : ℝ) ≤ 1 / 2 ∨ x ∈ T.handleFootRegionᶜ) →
      T.product (x, normalRay t) = S.product (x, normalRay t)

namespace RelativeElementaryStabilization

variable {b g : ℕ} {S : RelativeHeegaardSplitting M b g}
  {T : RelativeHeegaardSplitting M b (g + 1)}
  (E : RelativeElementaryStabilization S T)

/-- Inclusion of the old positive handlebody into the stabilized one. -/
@[expose]
noncomputable def positiveIncl : C(S.positive, T.positive) :=
  ⟨fun x ↦ ⟨x.val, E.positive_subset x.property⟩, continuous_subtypeVal.subtype_mk _⟩

/-- Old positive loops have unchanged ambient images in `π₁(M, v)`. -/
theorem positiveInclusion_comp_positiveIncl {v : M} (hv : v ∈ S.positive) :
    (T.positiveInclusion (E.positive_subset hv)).comp (PathGroup.map E.positiveIncl ⟨v, hv⟩) =
      S.positiveInclusion hv :=
  (PathGroup.map_comp ⟨Subtype.val, continuous_subtypeVal⟩ E.positiveIncl ⟨v, hv⟩).symm

/-- Continuous map from the unit three-ball into `M` given by the stabilizing
chart. -/
noncomputable def ballMap : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, M) :=
  ⟨fun p ↦ E.ball p.val, E.ball.continuousOn.comp_continuous continuous_subtypeVal
    fun p ↦ E.source_contains p.property⟩

/-- Any loop in `M` lying inside the closed stabilizing ball is nullhomotopic
in `M`, proved directly from convexity of the closed unit ball. -/
theorem loop_in_ball_eq_one {w : M} (γ : Path w w)
    (hγ : ∀ t : I, γ t ∈ E.ball '' closedBall 0 1) :
    pathClass γ = 1 := by
  have hmem_target : ∀ t : I, γ t ∈ E.ball.target := fun t ↦ by
    rcases hγ t with ⟨p, hp, hpe⟩
    exact hpe ▸ E.ball.map_source (E.source_contains hp)
  have hmem_ball : ∀ t : I, E.ball.symm (γ t) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro t
    rcases hγ t with ⟨p, hp, hpe⟩
    rw [← hpe, E.ball.left_inv (E.source_contains hp)]
    exact hp
  let p₀ : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨E.ball.symm w, γ.source ▸ hmem_ball 0⟩
  let lift : Path p₀ p₀ :=
    { toFun := fun t ↦ ⟨E.ball.symm (γ t), hmem_ball t⟩
      continuous_toFun :=
        (E.ball.continuousOn_symm.comp_continuous γ.continuous hmem_target).subtype_mk _
      source' := Subtype.ext (congrArg E.ball.symm γ.source)
      target' := Subtype.ext (congrArg E.ball.symm γ.target) }
  have hhom : γ.Homotopic (Path.refl w) := by
    have hconv : Convex ℝ (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := convex_closedBall 0 1
    refine ⟨{
      toFun := fun q ↦ E.ball ((1 - (q.1 : ℝ)) • (lift q.2).val + (q.1 : ℝ) • p₀.val)
      continuous_toFun := E.ball.continuousOn.comp_continuous
        (((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
          (continuous_subtypeVal.comp (lift.continuous.comp continuous_snd))).add
          ((continuous_subtypeVal.comp continuous_fst).smul continuous_const))
        (fun q ↦ E.source_contains (hconv (lift q.2).property p₀.property
          (sub_nonneg.mpr q.1.property.2) q.1.property.1 (sub_add_cancel _ _)))
      map_zero_left := fun s ↦ by
        simpa [lift] using E.ball.right_inv (hmem_target s)
      map_one_left := fun s ↦ by
        simpa [p₀] using E.ball.right_inv (γ.source ▸ hmem_target 0)
      prop' := fun t s hs ↦ by
        rcases hs with rfl | rfl
        · change E.ball ((1 - (t : ℝ)) • (lift 0).val + (t : ℝ) • p₀.val) = γ 0
          rw [lift.source, ← add_smul, sub_add_cancel, one_smul]
          exact (E.ball.right_inv (γ.source ▸ hmem_target 0)).trans γ.source.symm
        · change E.ball ((1 - (t : ℝ)) • (lift 1).val + (t : ℝ) • p₀.val) = γ 1
          rw [lift.target, ← add_smul, sub_add_cancel, one_smul]
          exact (E.ball.right_inv (γ.source ▸ hmem_target 0)).trans γ.target.symm }⟩
  exact pathClass_eq_iff.mpr hhom

/-- Any loop in `T.positive` supported inside the stabilizing ball, conjugated
by a path `α` in `T.positive` from `v`, maps to `1` in `PathGroup M v`. -/
theorem conj_ball_loop_ambient_eq_one {v : M} (hv : v ∈ T.positive) {w : T.positive}
    (α : Path ⟨v, hv⟩ w) (γ : Path w w)
    (hγ : ∀ t : I, (γ t).val ∈ E.ball '' closedBall 0 1) :
    T.positiveInclusion hv (pathClass ((α.trans γ).trans α.symm)) = 1 := by
  have h1 : T.positiveInclusion hv (pathClass ((α.trans γ).trans α.symm)) =
      PathGroup.conjPath (α.map continuous_subtypeVal)
        (pathClass (γ.map continuous_subtypeVal)) := by
    rw [RelativeHeegaardSplitting.positiveInclusion, PathGroup.map_pathClass,
      PathGroup.conjPath_pathClass, Path.map_trans, Path.map_trans, Path.map_symm]
  rw [h1, E.loop_in_ball_eq_one (γ.map continuous_subtypeVal) hγ, map_one]

/-- The lower half-ball `S.positive ∩ ball '' closedBall 0 1` is path-connected,
so the two attaching points of the new one-handle are joined by an explicit
straight-line path inside `S.positive ∩ ball '' closedBall 0 1`. -/
theorem exists_lowerHalfBall_path {x y : M}
    (hx : x ∈ S.positive ∩ (E.ball '' closedBall 0 1))
    (hy : y ∈ S.positive ∩ (E.ball '' closedBall 0 1)) :
    ∃ β : Path (⟨x, E.positive_subset hx.1⟩ : T.positive)
      (⟨y, E.positive_subset hy.1⟩ : T.positive),
      ∀ t : I, (β t).val ∈ S.positive ∩ (E.ball '' closedBall 0 1) := by
  have hx' := hx
  have hy' := hy
  rw [E.old_positive] at hx' hy'
  rcases hx' with ⟨px, hpx, hpxe⟩
  rcases hy' with ⟨py, hpy, hpye⟩
  let H : Set (EuclideanSpace ℝ (Fin 3)) := {p | p ∈ closedBall 0 1 ∧ p 2 ≤ 0}
  have hH_conv : Convex ℝ H :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).inter
      (convex_halfSpace_le (EuclideanSpace.proj (2 : Fin 3)).isLinear 0)
  have hline : ∀ t : I, (1 - (t : ℝ)) • px + (t : ℝ) • py ∈ H := fun t ↦
    hH_conv hpx hpy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have hmem (t : I) : E.ball ((1 - (t : ℝ)) • px + (t : ℝ) • py) ∈
      S.positive ∩ (E.ball '' closedBall 0 1) :=
    E.old_positive.symm ▸ ⟨_, hline t, rfl⟩
  refine ⟨{
    toFun := fun t ↦ ⟨E.ball ((1 - (t : ℝ)) • px + (t : ℝ) • py),
      E.positive_subset (hmem t).1⟩
    continuous_toFun :=
      (E.ball.continuousOn.comp_continuous
        (((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
          (continuous_subtypeVal.smul continuous_const))
        (fun t ↦ E.source_contains (hline t).1)).subtype_mk _
    source' := Subtype.ext (by simpa using hpxe)
    target' := Subtype.ext (by simpa using hpye) }, hmem⟩

/-- The core arc of the new one-handle, closed through the lower half-ball,
is a loop in `T.positive` supported inside the stabilizing ball; conjugated by
any path from `v` in `T.positive`, its ambient image in `π₁(M, v)` is trivial
(Decision 16 = A). -/
theorem exists_newHandle_localLoop {v : M} (hv : v ∈ T.positive)
    (α : Path ⟨v, hv⟩ (E.newHandle (⟨0, mem_closedBall_self zero_le_one⟩, 0))) :
    ∃ γ : Path (E.newHandle (⟨0, mem_closedBall_self zero_le_one⟩, 0))
      (E.newHandle (⟨0, mem_closedBall_self zero_le_one⟩, 0)),
      (∀ t : I, (γ t).val ∈ E.ball '' closedBall 0 1) ∧
      T.positiveInclusion hv (pathClass ((α.trans γ).trans α.symm)) = 1 := by
  let c : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  have h0S : (E.newHandle (c, 0)).val ∈ S.positive := (E.newHandle_attaches (c, 0)).mpr (Or.inl rfl)
  have h1S : (E.newHandle (c, 1)).val ∈ S.positive := (E.newHandle_attaches (c, 1)).mpr (Or.inr rfl)
  have h0B : (E.newHandle (c, 0)).val ∈ E.ball '' closedBall 0 1 :=
    (image_mono Metric.ball_subset_closedBall) (E.newHandle_subset_ball ⟨(c, 0), rfl⟩)
  have h1B : (E.newHandle (c, 1)).val ∈ E.ball '' closedBall 0 1 :=
    (image_mono Metric.ball_subset_closedBall) (E.newHandle_subset_ball ⟨(c, 1), rfl⟩)
  obtain ⟨β, hβ⟩ := E.exists_lowerHalfBall_path ⟨h1S, h1B⟩ ⟨h0S, h0B⟩
  let core : Path (E.newHandle (c, 0)) (E.newHandle (c, 1)) :=
    { toFun := fun t ↦ E.newHandle (c, t)
      continuous_toFun := E.newHandle.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := rfl }
  let γ : Path (E.newHandle (c, 0)) (E.newHandle (c, 0)) := core.trans β
  have hγ : ∀ t : I, (γ t).val ∈ E.ball '' closedBall 0 1 := by
    intro t
    change ((core.trans β) t).val ∈ E.ball '' closedBall 0 1
    rw [Path.trans_apply]
    split_ifs
    · exact (image_mono Metric.ball_subset_closedBall) (E.newHandle_subset_ball ⟨(c, _), rfl⟩)
    · exact (hβ _).2
  exact ⟨γ, hγ, E.conj_ball_loop_ambient_eq_one hv α γ hγ⟩

end RelativeElementaryStabilization

end ExoticS4.KnotBar
