/-
The fibres of the centre jet map.
-/
module

public import ExoticS4.Lib.Topology.PositiveInputJetBasic
public import ExoticS4.Lib.Topology.PositiveInputJetFibreLinearize
public import Mathlib.Topology.Homotopy.Contractible


/-!
# The fibres of the centre jet map

Every oriented frame configuration in an interior region is the jet of a ball configuration,
and every compact family of ball configurations with fixed jets is null-homotopic: shrink the
balls radially about their centres, then join them in coordinates by straight lines to
compressed linear balls.
-/

@[expose] public noncomputable section

open Set Filter Function Topology TauCeti Manifold TauCeti.Manifold.Orientation
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney

namespace ExoticS4.Annular

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "D₃" => Metric.closedBall (0 : E₃) 1

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E₃ K} [IsManifold I ∞ N] [T2Space N]
  {n : ℕ} {U : TopologicalSpace.Opens N}
  {disc : TauCeti.Manifold.Orientation (𝓡∂ 3) D₃ (Fin 3)}
  {ambient : TauCeti.Manifold.Orientation I N (Fin 3)}
  {coordinates : _root_.Orientation ℝ (Fin 3 → ℝ) (Fin 3)}
  {frame : (Fin 3 → ℝ) ≃L[ℝ] TangentSpace (𝓡∂ 3) inputDiscOrigin}
  {hframe : _root_.Orientation.map (Fin 3) frame.toLinearEquiv coordinates =
    disc.orientationAt inputDiscOrigin}

/-- Every frame configuration in an interior region is the jet of some ball configuration. -/
theorem nonempty_preimage_positiveInputJet (hU : (U : Set N) ⊆ I.interior N)
    (c : LinearInputConfiguration n U coordinates ambient) :
    Nonempty (positiveInputJet (n := n) (U := (U : Set N)) (ambient := ambient)
      frame hframe ⁻¹' {c}) := by
  obtain ⟨V, hVo, hpV, hVU, hVdisj⟩ :=
    exists_pairwise_disjoint_isOpen_nhds c.property.2 U.isOpen fun i ↦ (c.property.1 i).1
  have hball (i : Fin n) := exists_ball_jet (fun x hx ↦ hU (hVU i hx))
    ((hVo i).mem_nhds (hpV i)) frame (c.val i).frameEquiv
  choose e he hrange h0 hjet using hball
  obtain ⟨b, hb⟩ := PositiveInputConfiguration.ofJet (disc := disc) (hframe := hframe) e he
    (fun i ↦ (hrange i).trans (hVU i))
    (fun i j hij ↦ (hVdisj hij).mono (hrange i) (hrange j)) c fun i ↦ ⟨h0 i, hjet i⟩
  exact ⟨⟨b, hb⟩⟩

/-- A configuration of smooth embeddings with prescribed jets, as an element of the fibre. -/
def fibreMk (c : LinearInputConfiguration n U coordinates ambient)
    (e : Fin n → C^∞⟮𝓡∂ 3, D₃; I, N⟯) (he : ∀ i, IsSmoothEmbedding (𝓡∂ 3) I ∞ (e i))
    (heU : ∀ i, range (e i) ⊆ U)
    (hdisj : Pairwise fun i j ↦ Disjoint (range (e i)) (range (e j)))
    (hc : ∀ i, e i inputDiscOrigin = (c.val i).proj ∧
      ∀ u, mfderiv (𝓡∂ 3) I (e i) inputDiscOrigin (frame u) = ((c.val i).frameEquiv u : E₃)) :
    positiveInputJet (n := n) (U := (U : Set N)) (ambient := ambient) (disc := disc)
      frame hframe ⁻¹' {c} :=
  ⟨(PositiveInputConfiguration.ofJet (hframe := hframe) e he heU hdisj c hc).val,
    (PositiveInputConfiguration.ofJet (hframe := hframe) e he heU hdisj c hc).property⟩

/-- Every compact family of ball configurations with fixed jets is null-homotopic among them. -/
theorem nullhomotopic_of_preimage_positiveInputJet (hU : (U : Set N) ⊆ I.interior N)
    (c : LinearInputConfiguration n U coordinates ambient) {X : Type*} [TopologicalSpace X]
    [CompactSpace X]
    (f : C(X, positiveInputJet (n := n) (U := (U : Set N)) (ambient := ambient)
      frame hframe ⁻¹' {c})) :
    f.Nullhomotopic := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · obtain ⟨y⟩ := nonempty_preimage_positiveInputJet (disc := disc) (frame := frame)
      (hframe := hframe) hU c
    exact ⟨y, ⟨{ toFun := fun q ↦ isEmptyElim q.2
                 continuous_toFun := continuous_of_discreteTopology
                 map_zero_left := fun x ↦ isEmptyElim x
                 map_one_left := fun x ↦ isEmptyElim x }⟩⟩
  -- The balls of the family, their properties and their common jets.
  let g (i : Fin n) (x : X) : C^∞⟮𝓡∂ 3, D₃; I, N⟯ := (f x).val.val i
  have hg (i : Fin n) : Continuous (g i) :=
    (continuous_apply i).comp f.continuous.subtypeVal.subtypeVal
  have hgp (x : X) (i : Fin n) := ((f x).val.property.1 i)
  have hgdisj (x : X) := (f x).val.property.2
  have hjet (x : X) := (positiveInputJet_eq_iff (f x).val c).1 (f x).property
  have hint (x : X) (i : Fin n) (y : D₃) : I.IsInteriorPoint (g i x y) :=
    hU ((hgp x i).2.1 ⟨y, rfl⟩)
  -- Linearize each ball near its centre.
  obtain ⟨V, hVo, hpV, hVU, hVdisj⟩ :=
    exists_pairwise_disjoint_isOpen_nhds c.property.2 U.isOpen fun i ↦ (c.property.1 i).1
  have hlin (i : Fin n) := exists_linearization (hVo i) (fun y hy ↦ hU (hVU i hy)) (hpV i) frame
    (c.val i).frameEquiv (g i) (hg i) (fun x ↦ (hjet x i).1) (fun x u ↦ (hjet x i).2 u)
  choose a b h ha hb hcont h0 h1 hprop using hlin
  -- First homotopy: shrink all the balls radially.
  have hab (s : unitInterval) (i : Fin n) :
      (s : ℝ) * a i = 0 ∧ (s : ℝ) * b i = 0 ∨ (s : ℝ) * b i ≠ 0 := by
    rcases eq_or_ne (s : ℝ) 0 with hs | hs
    · exact Or.inl ⟨by simp [hs], by simp [hs]⟩
    · exact Or.inr (mul_ne_zero hs (hb i).ne')
  let F₁ (q : unitInterval × X) : positiveInputJet (n := n) (U := (U : Set N))
      (ambient := ambient) (disc := disc) frame hframe ⁻¹' {c} :=
    fibreMk c (fun i ↦ (g i q.2).comp (shrinkCM (q.1 * a i) (q.1 * b i)))
      (fun i ↦ isSmoothEmbedding_comp_shrinkMap (hgp q.2 i).1 (hint q.2 i) (hab q.1 i))
      (fun i ↦ (range_comp_subset_range (shrinkMap (q.1 * a i) (q.1 * b i)) (g i q.2)).trans
        (hgp q.2 i).2.1)
      (fun i j hij ↦ (hgdisj q.2 hij).mono
        (range_comp_subset_range (shrinkMap (q.1 * a i) (q.1 * b i)) (g i q.2))
        (range_comp_subset_range (shrinkMap (q.1 * a j) (q.1 * b j)) (g j q.2)))
      fun i ↦ ⟨by
          change g i q.2 (shrinkMap _ _ inputDiscOrigin) = _
          rw [shrinkMap_origin]
          exact (hjet q.2 i).1, fun u ↦ by
          change mfderiv (𝓡∂ 3) I (g i q.2 ∘ shrinkMap _ _) inputDiscOrigin (frame u) = _
          rw [mfderiv_comp_shrinkMap_origin (((g i q.2).contMDiff _).mdifferentiableAt
            (by simp))]
          exact (hjet q.2 i).2 u⟩
  have hF₁ : Continuous F₁ :=
    ((continuous_pi fun i ↦ ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
      (((hg i).comp continuous_snd).prodMk ((continuous_shrinkCM_smul (a i) (b i)).comp
        (continuous_subtypeVal.comp continuous_fst)))).subtype_mk _).subtype_mk _
  -- Second homotopy: straight lines to linear balls.
  let F₂ (q : unitInterval × X) : positiveInputJet (n := n) (U := (U : Set N))
      (ambient := ambient) (disc := disc) frame hframe ⁻¹' {c} :=
    fibreMk c (fun i ↦ h i q) (fun i ↦ (hprop i q.1 q.2).1)
      (fun i ↦ (hprop i q.1 q.2).2.1.trans (hVU i))
      (fun i j hij ↦ (hVdisj hij).mono (hprop i q.1 q.2).2.1 (hprop j q.1 q.2).2.1)
      fun i ↦ ⟨(hprop i q.1 q.2).2.2.1, (hprop i q.1 q.2).2.2.2⟩
  have hF₂ : Continuous F₂ :=
    ((continuous_pi fun i ↦ hcont i).subtype_mk _).subtype_mk _
  let f₁ : C(X, positiveInputJet (n := n) (U := (U : Set N)) (ambient := ambient)
      (disc := disc) frame hframe ⁻¹' {c}) :=
    ⟨fun x ↦ F₂ (0, x), hF₂.comp (continuous_const.prodMk continuous_id)⟩
  have H₁ : f.Homotopic f₁ := ⟨{
    toFun := F₁
    continuous_toFun := hF₁
    map_zero_left := fun x ↦ by
      refine Subtype.ext (Subtype.ext (funext fun i ↦ ContMDiffMap.ext fun y ↦ ?_))
      change g i x (shrinkMap _ _ y) = g i x y
      simp [shrinkMap_zero]
    map_one_left := fun x ↦ by
      refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
      change (g i x).comp (shrinkCM ((1 : unitInterval) * a i) ((1 : unitInterval) * b i)) =
        h i (0, x)
      rw [h0 i x]
      simp }⟩
  have H₂ : f₁.Homotopic (ContinuousMap.const X (F₂ (1, x₀))) := ⟨{
    toFun := F₂
    continuous_toFun := hF₂
    map_zero_left := fun x ↦ rfl
    map_one_left := fun x ↦
      Subtype.ext (Subtype.ext (funext fun i ↦ h1 i x x₀)) }⟩
  exact ⟨F₂ (1, x₀), H₁.trans H₂⟩

end ExoticS4.Annular
