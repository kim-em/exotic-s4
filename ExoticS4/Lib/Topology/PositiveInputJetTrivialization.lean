/-
Local triviality of the centre jet map.
-/
module

public import ExoticS4.Lib.Topology.PositiveInputJetBasic

import ExoticS4.Lib.Topology.LinearInputSections
import ExoticS4.Lib.Topology.PositiveInputJetFibre
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Local triviality of the centre jet map

The supported linear sections trivialize the jet map of positive input balls locally over the
frame configurations: near a reference configuration, move the fibre by the ambient motions.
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


omit [IsManifold I ∞ N] [T2Space N] in
/-- A bijection fixing the complement of `L ⊆ V` maps `V` into itself. -/
private theorem apply_mem_of_eqOn_compl {ψ : N ≃ₘ⟮I, I⟯ N} {L V : Set N}
    (hψ : ∀ y ∉ L, ψ y = y) (hLV : L ⊆ V) {x : N} (hx : x ∈ V) : ψ x ∈ V := by
  by_cases h : ψ x ∈ L
  · exact hLV h
  · have hx' : ψ x = x := ψ.injective (hψ _ h)
    rwa [hx']

omit [IsManifold I ∞ N] [T2Space N] in
/-- The inverse of a diffeomorphism fixing the complement of `L` also fixes it. -/
private theorem symm_apply_of_notMem {ψ : N ≃ₘ⟮I, I⟯ N} {L : Set N}
    (hψ : ∀ y ∉ L, ψ y = y) : ∀ y ∉ L, ψ.symm y = y := fun y hy ↦ by
  conv_lhs => rw [← hψ y hy]
  exact ψ.symm_apply_apply y

omit [IsManifold I ∞ N] [T2Space N] in
/-- The derivative of the inverse of a diffeomorphism undoes its derivative. -/
private theorem mfderiv_symm_apply_mfderiv (ψ : N ≃ₘ⟮I, I⟯ N) (x : N) (v : E₃) :
    mfderiv I I ψ.symm (ψ x) (mfderiv I I ψ x v) = v := by
  have h := mfderiv_comp (I := I) (I' := I) (I'' := I) x
    (ψ.symm.mdifferentiable (by simp) (ψ x)) (ψ.mdifferentiable (by simp) x)
  have hid : (ψ.symm ∘ ψ : N → N) = id := funext ψ.symm_apply_apply
  rw [hid, mfderiv_id] at h
  exact (congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace I x ↦ A v) h).symm

omit [IsManifold I ∞ N] [T2Space N] in
/-- The derivative at the origin of a ball moved by a diffeomorphism. -/
private theorem mfderiv_comp_origin (ψ : N ≃ₘ⟮I, I⟯ N) (f : C^∞⟮𝓡∂ 3, D₃; I, N⟯) (v : E₃) :
    mfderiv (𝓡∂ 3) I (ψ.toContMDiffMap.comp f) inputDiscOrigin v =
      mfderiv I I ψ (f inputDiscOrigin) (mfderiv (𝓡∂ 3) I f inputDiscOrigin v) := by
  have h := mfderiv_comp (I := 𝓡∂ 3) (I' := I) (I'' := I) inputDiscOrigin
    (ψ.mdifferentiable (by simp) (f inputDiscOrigin))
    (f.contMDiff.mdifferentiable (by simp) inputDiscOrigin)
  exact congrArg (fun A ↦ A v) h

omit [IsManifold I ∞ N] [T2Space N] in
/-- Transport of a tangent vector along an equality of base points does not change it. -/
private theorem eq_rec_tangentSpace {x y : N} (h : x = y) (u : TangentSpace I x) :
    ((h ▸ u : TangentSpace I y) : E₃) = (u : E₃) := by
  subst h
  rfl

omit [T2Space N] in
/-- Move a ball configuration by a diffeomorphism fixing the complement of a subset of `U`, given
the jet of the result. -/
private def transport (ψ : N ≃ₘ⟮I, I⟯ N) {L : Set N} (hψ : ∀ y ∉ L, ψ y = y)
    (hLU : L ⊆ (U : Set N)) (e : PositiveInputConfiguration n (U : Set N) disc ambient)
    (c' : LinearInputConfiguration n U coordinates ambient)
    (hc : ∀ i, ψ (e.val i inputDiscOrigin) = (c'.val i).proj ∧
      ∀ u, mfderiv I I ψ (e.val i inputDiscOrigin)
        (mfderiv (𝓡∂ 3) I (e.val i) inputDiscOrigin (frame u)) = ((c'.val i).frameEquiv u : E₃)) :
    {b : PositiveInputConfiguration n (U : Set N) disc ambient //
      positiveInputJet frame hframe b = c'} :=
  PositiveInputConfiguration.ofJet (fun i ↦ ψ.toContMDiffMap.comp (e.val i))
    (fun i ↦ isSmoothEmbedding_diffeomorph_comp (e.property.1 i).1 ψ)
    (fun i ↦ by
      rintro _ ⟨x, rfl⟩
      exact apply_mem_of_eqOn_compl hψ hLU ((e.property.1 i).2.1 ⟨x, rfl⟩))
    (fun i j hij ↦ by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact Set.disjoint_left.mp (e.property.2 hij) ⟨x, rfl⟩ ⟨y, ψ.injective hy⟩)
    c' (fun i ↦ ⟨(hc i).1, fun u ↦
      (mfderiv_comp_origin ψ (e.val i) (frame u)).trans ((hc i).2 u)⟩)

omit [T2Space N] in
/-- The balls of a moved configuration. -/
private theorem transport_val_apply (ψ : N ≃ₘ⟮I, I⟯ N) {L : Set N} (hψ : ∀ y ∉ L, ψ y = y)
    (hLU : L ⊆ (U : Set N)) (e : PositiveInputConfiguration n (U : Set N) disc ambient)
    (c' : LinearInputConfiguration n U coordinates ambient) (hc) (i : Fin n) (x : D₃) :
    (transport (frame := frame) (hframe := hframe) ψ hψ hLU e c' hc).val.val i x =
      ψ (e.val i x) :=
  rfl

local notation "𝒥" => positiveInputJet (n := n) (U := (U : Set N)) (ambient := ambient)
  frame hframe

omit [T2Space N] in
/-- Moving a configuration with jet `b` back along a motion carrying `c` to `b` gives the jet
`c`. -/
private theorem jet_symm (ψ : N ≃ₘ⟮I, I⟯ N)
    (e : PositiveInputConfiguration n (U : Set N) disc ambient)
    {b c : LinearInputConfiguration n U coordinates ambient} (hJ : 𝒥 e = b)
    (hcar : ∀ i, ψ (c.val i).proj = (b.val i).proj ∧
      ∀ v, (mfderiv I I ψ (c.val i).proj ((c.val i).frameEquiv v) : E₃) =
        (b.val i).frameEquiv v) (i : Fin n) :
    ψ.symm (e.val i inputDiscOrigin) = (c.val i).proj ∧
      ∀ u, mfderiv I I ψ.symm (e.val i inputDiscOrigin)
        (mfderiv (𝓡∂ 3) I (e.val i) inputDiscOrigin (frame u)) = ((c.val i).frameEquiv u : E₃) := by
  obtain ⟨h0, h1⟩ := (positiveInputJet_eq_iff e b).1 hJ i
  have hx : e.val i inputDiscOrigin = ψ (c.val i).proj := h0.trans (hcar i).1.symm
  refine ⟨by rw [hx, ψ.symm_apply_apply], fun u ↦ ?_⟩
  have key : ∀ x (_ : x = ψ (c.val i).proj) (w : E₃)
      (_ : w = mfderiv I I ψ (c.val i).proj ((c.val i).frameEquiv u)),
      mfderiv I I ψ.symm x w = ((c.val i).frameEquiv u : E₃) := by
    rintro _ rfl _ rfl
    exact mfderiv_symm_apply_mfderiv ψ _ _
  exact key _ hx _ ((h1 u).trans ((hcar i).2 u).symm)

omit [T2Space N] in
/-- Moving a configuration with jet `c` along a motion carrying `c` to `b` gives the jet `b`. -/
private theorem jet_forward (ψ : N ≃ₘ⟮I, I⟯ N)
    (g : PositiveInputConfiguration n (U : Set N) disc ambient)
    {b c : LinearInputConfiguration n U coordinates ambient} (hJ : 𝒥 g = c)
    (hcar : ∀ i, ψ (c.val i).proj = (b.val i).proj ∧
      ∀ v, (mfderiv I I ψ (c.val i).proj ((c.val i).frameEquiv v) : E₃) =
        (b.val i).frameEquiv v) (i : Fin n) :
    ψ (g.val i inputDiscOrigin) = (b.val i).proj ∧
      ∀ u, mfderiv I I ψ (g.val i inputDiscOrigin)
        (mfderiv (𝓡∂ 3) I (g.val i) inputDiscOrigin (frame u)) = ((b.val i).frameEquiv u : E₃) := by
  obtain ⟨h0, h1⟩ := (positiveInputJet_eq_iff g c).1 hJ i
  refine ⟨by rw [h0]; exact (hcar i).1, fun u ↦ ?_⟩
  have key : ∀ x (_ : x = (c.val i).proj) (w : E₃) (_ : w = (c.val i).frameEquiv u),
      mfderiv I I ψ x w = ((b.val i).frameEquiv u : E₃) := by
    rintro _ rfl _ rfl
    exact (hcar i).2 u
  exact key _ h0 _ (h1 u)

/-- A family of supported motions carrying `c` to the frame configurations near it. -/
private structure Motions (c : LinearInputConfiguration n U coordinates ambient) where
  /-- The domain of the motions. -/
  W : TopologicalSpace.Opens (LinearInputConfiguration n U coordinates ambient)
  /-- The common support. -/
  L : Set N
  /-- The motions. -/
  Φ : W → N ≃ₘ⟮I, I⟯ N
  /-- The support lies in the allowed region. -/
  subset : L ⊆ (U : Set N)
  /-- The motions vary continuously. -/
  continuous : Continuous (fun b : W ↦ (Φ b).toContMDiffMap)
  /-- Their inverses vary continuously. -/
  continuous_symm : Continuous (fun b : W ↦ (Φ b).symm.toContMDiffMap)
  /-- The motions fix the complement of the support. -/
  apply_of_notMem : ∀ b, ∀ y ∉ L, Φ b y = y
  /-- The motion indexed by `b` carries the frames of `c` to those of `b`. -/
  carries : ∀ b : W, ∀ i, Φ b (c.val i).proj = (b.val.val i).proj ∧
    ∀ v, (mfderiv I I (Φ b) (c.val i).proj ((c.val i).frameEquiv v) : E₃) =
      (b.val.val i).frameEquiv v

namespace Motions

variable {c : LinearInputConfiguration n U coordinates ambient}

omit [T2Space N] in
/-- Move a ball configuration over `W` back to the fibre over `c`. -/
private def back (M : Motions (I := I) c)
    (e : PositiveInputConfiguration n (U : Set N) disc ambient) (h : 𝒥 e ∈ M.W) : 𝒥 ⁻¹' {c} :=
  ⟨(transport (frame := frame) (hframe := hframe) (M.Φ ⟨𝒥 e, h⟩).symm
    (symm_apply_of_notMem (M.apply_of_notMem _)) M.subset e c
    (jet_symm (hframe := hframe) _ e rfl (M.carries ⟨𝒥 e, h⟩))).val,
    (transport (frame := frame) (hframe := hframe) (M.Φ ⟨𝒥 e, h⟩).symm
    (symm_apply_of_notMem (M.apply_of_notMem _)) M.subset e c
    (jet_symm (hframe := hframe) _ e rfl (M.carries ⟨𝒥 e, h⟩))).property⟩

omit [T2Space N] in
/-- Move a ball configuration in the fibre over `c` to the fibre over `b ∈ W`. -/
private def forth (M : Motions (I := I) c)
    (b : M.W) (g : 𝒥 ⁻¹' {c}) : {e : PositiveInputConfiguration n (U : Set N) disc ambient //
      𝒥 e = b.val} :=
  transport (frame := frame) (hframe := hframe) (M.Φ b) (M.apply_of_notMem _) M.subset g.val b.val
    (jet_forward (hframe := hframe) _ g.val g.property (M.carries b))

omit [T2Space N] in
/-- The balls of a configuration moved back to the fibre over `c`. -/
private theorem back_apply (M : Motions (I := I) c)
    (e : PositiveInputConfiguration n (U : Set N) disc ambient) (h : 𝒥 e ∈ M.W) (i : Fin n)
    (x : D₃) : (M.back e h).val.val i x = (M.Φ ⟨𝒥 e, h⟩).symm (e.val i x) :=
  rfl

omit [T2Space N] in
/-- The balls of a configuration moved to the fibre over `b`. -/
private theorem forth_apply (M : Motions (I := I) c)
    (b : M.W) (g : 𝒥 ⁻¹' {c}) (i : Fin n) (x : D₃) :
    (M.forth b g).val.val i x = M.Φ b (g.val.val i x) :=
  rfl

omit [T2Space N] in
/-- Moving back to the fibre over `c` is continuous. -/
private theorem continuous_back (M : Motions (I := I) c) (hcont : Continuous 𝒥) :
    Continuous (fun e : 𝒥 ⁻¹' (M.W : Set (LinearInputConfiguration n U coordinates ambient)) ↦
      M.back e.val e.property) := by
  have hval : Continuous (fun e : 𝒥 ⁻¹' (M.W : Set (LinearInputConfiguration n U coordinates
      ambient)) ↦ e.val) := continuous_subtypeVal
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _) _
  exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    ((M.continuous_symm.comp ((hcont.comp hval).subtype_mk _)).prodMk
      ((continuous_apply i).comp (continuous_subtypeVal.comp hval)))

omit [T2Space N] in
/-- Moving forth from the fibre over `c` is continuous. -/
private theorem continuous_forth (M : Motions (I := I) c) :
    Continuous (fun p : M.W × 𝒥 ⁻¹' {c} ↦ (M.forth p.1 p.2).val) := by
  have hval : Continuous (fun p : M.W × 𝒥 ⁻¹' {c} ↦ p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
  exact ContMDiffMap.continuous_comp_manifoldWeakWhitney.comp
    ((M.continuous.comp continuous_fst).prodMk
      ((continuous_apply i).comp (continuous_subtypeVal.comp hval)))

open Classical in
/-- The local trivialization of the jet map over the domain of the motions. -/
private def trivialization (M : Motions (I := I) c)
    (hcont : Continuous 𝒥) (g₀ : 𝒥 ⁻¹' {c}) : Bundle.Trivialization (𝒥 ⁻¹' {c}) 𝒥 where
  toFun (e : PositiveInputConfiguration n (U : Set N) disc ambient) :=
    (𝒥 e, if h : 𝒥 e ∈ M.W then M.back e h else g₀)
  invFun (p : LinearInputConfiguration n U coordinates ambient × 𝒥 ⁻¹' {c}) :=
    if h : p.1 ∈ M.W then (M.forth ⟨p.1, h⟩ p.2).val else p.2.val
  source := 𝒥 ⁻¹' M.W
  target := (M.W : Set _) ×ˢ univ
  map_source' _ he := ⟨he, trivial⟩
  map_target' := by
    rintro ⟨b, g⟩ ⟨hb, -⟩
    replace hb : b ∈ M.W := hb
    change 𝒥 (if h : b ∈ M.W then (M.forth ⟨b, h⟩ g).val else g.val) ∈ M.W
    rw [dite_eq_left hb, (M.forth ⟨b, hb⟩ g).property]
    exact hb
  left_inv' e he := by
    have he' : 𝒥 e ∈ M.W := he
    change (if h : 𝒥 e ∈ M.W then (M.forth ⟨𝒥 e, h⟩
      (if h : 𝒥 e ∈ M.W then M.back e h else g₀)).val else _) = e
    simp only [dite_eq_left he']
    refine Subtype.ext (funext fun i ↦ ContMDiffMap.ext fun x ↦ ?_)
    rw [forth_apply, back_apply]
    exact (M.Φ _).apply_symm_apply _
  right_inv' := by
    rintro ⟨b, g⟩ ⟨hb, -⟩
    replace hb : b ∈ M.W := hb
    change (𝒥 (if h : b ∈ M.W then (M.forth ⟨b, h⟩ g).val else g.val), _) = (b, g)
    simp only [dite_eq_left hb]
    have hJ : 𝒥 (M.forth ⟨b, hb⟩ g).val = b := (M.forth ⟨b, hb⟩ g).property
    have hJW : 𝒥 (M.forth ⟨b, hb⟩ g).val ∈ M.W := by rw [hJ]; exact hb
    rw [dite_eq_left hJW]
    refine Prod.ext hJ (Subtype.ext (Subtype.ext (funext fun i ↦ ContMDiffMap.ext fun x ↦ ?_)))
    have hW : (⟨𝒥 (M.forth ⟨b, hb⟩ g).val, hJW⟩ : M.W) = ⟨b, hb⟩ := Subtype.ext hJ
    change (M.back _ hJW).val.val i x = _
    rw [back_apply, hW, forth_apply]
    exact (M.Φ _).symm_apply_apply _
  open_source := hcont.isOpen_preimage _ M.W.isOpen
  open_target := M.W.isOpen.prod isOpen_univ
  continuousOn_toFun := by
    refine hcont.continuousOn.prodMk ?_
    rw [continuousOn_iff_continuous_domRestrict]
    exact (M.continuous_back hcont).congr fun e ↦ (dite_eq_left e.property).symm
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hval : Continuous (fun p : ((M.W : Set (LinearInputConfiguration n U coordinates
        ambient)) ×ˢ (univ : Set (𝒥 ⁻¹' {c}))) ↦ p.val) := continuous_subtypeVal
    refine (M.continuous_forth.comp (((continuous_fst.comp hval).subtype_mk
      fun p ↦ p.property.1).prodMk (continuous_snd.comp hval))).congr fun p ↦ ?_
    have hp : p.val.1 ∈ M.W := p.property.1
    simp only [Set.domRestrict, Function.comp_apply, dite_eq_left hp]
  baseSet := M.W
  open_baseSet := M.W.isOpen
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := by rfl

end Motions

/-- The jet map is locally trivial over the frame configurations. -/
theorem exists_trivialization_positiveInputJet (hU : (U : Set N) ⊆ I.interior N)
    (hcont : Continuous (positiveInputJet (n := n) (U := (U : Set N)) (ambient := ambient)
      frame hframe))
    (c : LinearInputConfiguration n U coordinates ambient) :
    ∃ T : Bundle.Trivialization (positiveInputJet (n := n) (U := (U : Set N))
        (ambient := ambient) frame hframe ⁻¹' {c})
        (positiveInputJet (n := n) (U := (U : Set N)) (ambient := ambient) frame hframe),
      c ∈ T.baseSet := by
  obtain ⟨W, hcW, L, Φ, -, hLU, hΦ, hΦs, -, -, hsupp, hcar⟩ :=
    ExoticS4.hasSupportedLinearSections_of_subset_interior (m := n) (coordinates := coordinates)
      (ambient := ambient) hU c
  have hcar' : ∀ b : W, ∀ i, Φ b 1 (c.val i).proj = (b.val.val i).proj ∧
      ∀ v, (mfderiv I I (Φ b 1) (c.val i).proj ((c.val i).frameEquiv v) : E₃) =
        (b.val.val i).frameEquiv v := fun b i ↦ by
    obtain ⟨h, hv⟩ := hcar b i
    exact ⟨h, fun v ↦ (eq_rec_tangentSpace h _).symm.trans (hv v)⟩
  obtain ⟨g₀⟩ := nonempty_preimage_positiveInputJet (frame := frame) (hframe := hframe) hU c
  let M : Motions (I := I) c :=
    ⟨W, L, fun b ↦ Φ b 1, hLU, hΦ.comp (continuous_id.prodMk continuous_const),
      hΦs.comp (continuous_id.prodMk continuous_const), fun b ↦ hsupp b 1, hcar'⟩
  exact ⟨M.trivialization hcont g₀, hcW⟩

end ExoticS4.Annular
