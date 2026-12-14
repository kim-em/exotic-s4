module

public import ExoticS4.Lib.Annular.WholeCollarAttachment
public import ExoticS4.Lib.Gluing.ExteriorSubstitutionLevels

/-!
# Cut levels on whole exteriors with moving input collars

The parameter and geometric core are retained in the moving exterior. Pull back
the transverse-level opens along simultaneous shell attachment and then along
the marked opening of the lifted link (F 378–426, 831–854).
-/

@[expose] public noncomputable section

open CategoryTheory Filter Function Manifold Set TopologicalSpace
open scoped ContDiff Manifold Simplicial TauCeti.ManifoldWeakWhitney Topology

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

namespace ExoticS4.Annular.WholeCollarAttachment

section Levels

variable {P H Z V L M : Type} [TopologicalSpace P] [TopologicalSpace H]
  [TopologicalSpace Z] [ChartedSpace H Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {J : ModelWithCorners ℝ V H} [IsManifold J ∞ Z]
  [TopologicalSpace L] [TopologicalSpace M] [ChartedSpace L M]
  {I : ModelWithCorners ℝ ℝ L} [IsManifold I ∞ M] [CompactSpace M]
  {n : ℕ} {ι : Type}
  {U : Fin n → Opens Z}
  {collar : ∀ i, (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    ≃ₘ⟮𝓘(ℝ).prod (𝓡 2), J⟯ U i}
  {ports : ι → Port U J} {source : SourceCollars I M ι} {R K : Set Z}
  {a : Fin n → ℝ} {wall : ∀ i, C(P, Icc 0 (a i))}

local notation "Moving" => MovingGeometric U collar ports source R K wall

local notation "Fiber" => fun p : P ↦
  FramedExterior source (markings U collar ports (fun i ↦ (wall i p : ℝ)))
    (retained U collar R (fun i ↦ (wall i p : ℝ))) (banks U collar K (fun i ↦ (wall i p : ℝ)))

omit [FiniteDimensional ℝ V] [IsManifold I ∞ M] [CompactSpace M] in
private theorem isTransverseLevel_eq_of_related (height : C^∞⟮J, Z; 𝓘(ℝ), ℝ⟯) (l : ℝ)
    {p q : P} (h : p = q) (f : Fiber p) (g : Fiber q)
    (hfg : SameGeometricExterior (h ▸ f) g) :
    IsTransverseLevel I (height ∘ f.val.1) l = IsTransverseLevel I (height ∘ g.val.1) l := by
  subst q
  exact congrArg (fun e ↦ GeometricFramedExterior.IsTransverse height e l) (Quot.sound hfg)

/-- Transversality at a level of the ambient height uses the core in its moving
geometric exterior class (F 382–401). -/
def MovingGeometric.IsTransverse (height : C^∞⟮J, Z; 𝓘(ℝ), ℝ⟯) (e : Moving) (l : ℝ) : Prop :=
  Quot.lift (fun x : MovingExterior U collar ports source R K wall ↦
    IsTransverseLevel I (height ∘ x.val.2.1) l)
    (fun x y ⟨h, hfg⟩ ↦ by
      have he := isTransverseLevel_eq_of_related height l h x.property.choose y.property.choose hfg
      rw [x.property.choose_spec, y.property.choose_spec] at he
      exact he) e

/-- Fixed levels define open subsets of the moving geometric exterior, with the
weak Whitney quotient topology on the whole ambient complement (F 399–426). -/
def MovingGeometric.transverseOpen (height : C^∞⟮J, Z; 𝓘(ℝ), ℝ⟯) (l : ℝ) : Opens Moving where
  carrier := {e | e.IsTransverse height l}
  is_open' := isOpen_coinduced.mpr (by
    have he : Continuous (fun x : MovingExterior U collar ports source R K wall ↦
        (height.comp x.val.2.1, l)) :=
      (((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney height).comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtypeVal))).prodMk continuous_const)
    exact (isOpen_transverseLevel_heightMap (I := I)).preimage he)

omit [FiniteDimensional ℝ V] in
/-- Each moving exterior has an open dense set of levels, including where a wall
is on its exceptional sphere (F 399–426). -/
theorem MovingGeometric.open_dense_transverseLevels [Finite ι]
    (height : C^∞⟮J, Z; 𝓘(ℝ), ℝ⟯) (e : Moving) :
    IsOpen {l | e.IsTransverse height l} ∧ Dense {l | e.IsTransverse height l} := by
  induction e using Quot.ind with
  | _ x =>
    change IsOpen {l | IsTransverseLevel I (height ∘ x.val.2.1) l} ∧
      Dense {l | IsTransverseLevel I (height ∘ x.val.2.1) l}
    rw [← x.property.choose_spec]
    exact GeometricFramedExterior.open_dense_transverseLevels height
      (Quot.mk _ x.property.choose)

end Levels

section HeldLevels

variable {H Z V L M : Type} [TopologicalSpace H] [TopologicalSpace Z] [T2Space Z] [ChartedSpace H Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {J : ModelWithCorners ℝ V H}
  [TopologicalSpace L] [TopologicalSpace M] [ChartedSpace L M] {I : ModelWithCorners ℝ ℝ L}
  {n : ℕ} {U : Fin n → Opens Z}
  (sep : Pairwise fun i j ↦ Disjoint (U i : Set Z) (U j))
  (collar : ∀ i, (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    ≃ₘ⟮𝓘(ℝ).prod (𝓡 2), J⟯ U i)
  {a c b d : Fin n → ℝ} (hd : ∀ i, d i ≤ a i) (hac : ∀ i, a i < c i)
  (hcb : ∀ i, c i < b i)

/-- A level disjoint from the input collars meets the same core points before
and after attachment, with the same transverse derivatives (F 388–401). -/
theorem isTransverseLevel_attachment_iff (height : Z → ℝ) (core : C^∞⟮I, M; J, Z⟯) {l : ℝ}
    (held : ∀ i, Disjoint (U i : Set Z) (height ⁻¹' {l})) :
    IsTransverseLevel I (height ∘ attachment U sep collar hd hac hcb ∘ core) l ↔
      IsTransverseLevel I (height ∘ core) l := by
  let f := attachment U sep collar hd hac hcb
  have hfix (y : Z) (hy : height y = l) : ⇑f =ᶠ[nhds y] id :=
    attachment_off U sep collar hd hac hcb (fun i hi ↦ (held i).notMem_of_mem_left hi hy)
  have hlevel (x : M) : height (f (core x)) = l ↔ height (core x) = l := by
    constructor
    · intro h
      have hf : f (f (core x)) = f (core x) := (hfix _ h).eq_of_nhds
      exact (f.injective hf) ▸ h
    · intro h
      rw [(hfix _ h).eq_of_nhds]
      exact h
  have hreg (x : M) (hx : height (core x) = l) :
      TauCeti.IsRegularPoint I 𝓘(ℝ) (height ∘ f ∘ core) x ↔
        TauCeti.IsRegularPoint I 𝓘(ℝ) (height ∘ core) x := by
    have he : height ∘ f ∘ core =ᶠ[nhds x] height ∘ core :=
      ((hfix _ hx).comp_tendsto (map_continuous core).continuousAt).fun_comp height
    have hder : mfderiv I 𝓘(ℝ) (height ∘ f ∘ core) x =
        mfderiv I 𝓘(ℝ) (height ∘ core) x := by
      apply ContinuousLinearMap.ext
      intro v
      rw [he.mfderiv_eq]
      rfl
    rw [TauCeti.isRegularPoint_iff_mfderivRank_eq, TauCeti.isRegularPoint_iff_mfderivRank_eq,
      TauCeti.mfderivRank_def, TauCeti.mfderivRank_def, hder]
    rfl
  simp only [IsTransverseLevel, TauCeti.isRegularValue_iff, Function.comp_apply, mem_image]
  exact and_congr
    ⟨fun h x hx ↦ (hreg x hx).mp (h x ((hlevel x).mpr hx)),
      fun h x hx ↦ (hreg x ((hlevel x).mp hx)).mpr (h x ((hlevel x).mp hx))⟩
    (not_congr (exists_congr fun x ↦ and_congr Iff.rfl (hlevel x)))

end HeldLevels

end ExoticS4.Annular.WholeCollarAttachment

namespace ExoticS4.FaceExteriorSubstitution

open Annular WholeCollarAttachment ExteriorCutLevels IntermediateStringCuts MeridionalCut

variable {k : Type} [Field k] {X : ClosedSmooth4} {o : X.Orientation} {cut : Cut X}
  {T : ThomModel} {C : DGCat k} {obj : CutTangle cut T → C.Obj}
  (S : FaceExteriorSubstitution o cut T C obj)
  {P : TopCat.{0}} [LocallyCompactSpace P]
  {H Z V L M : Type} [TopologicalSpace H] [TopologicalSpace Z] [T2Space Z] [ChartedSpace H Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ModelWithCorners ℝ V H} [IsManifold J ∞ Z]
  [TopologicalSpace L] [TopologicalSpace M] [ChartedSpace L M]
  {I : ModelWithCorners ℝ ℝ L} [IsManifold I ∞ M] [CompactSpace M]
  {n : ℕ} {ι : Type} [Finite ι]
  (U : Fin n → Opens Z)
  (sep : Pairwise fun i j ↦ Disjoint (U i : Set Z) (U j))
  (collar : ∀ i, (ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    ≃ₘ⟮𝓘(ℝ).prod (𝓡 2), J⟯ U i)
  {a c b : Fin n → ℝ} (hac : ∀ i, a i < c i) (hcb : ∀ i, c i < b i)
  (ports : ι → Port U J) (source : SourceCollars I M ι)
  (R K : Set Z) (inside : ∀ i, (U i : Set Z) ⊆ R) (clear : ∀ i, Disjoint (U i : Set Z) K)
  (wall : ∀ i, C(P, Icc 0 (a i)))

local notation "Positive" => GeometricFramedExterior source (markings U collar ports a)
  (retained U collar R a) (banks U collar K a)

/-- In the model with disjoint doubled collars, simultaneous shell attachment
constructs the geometric arrow maps from the positive exteriors. The existing
marked opening pulls back their transverse-level opens, with the physical
aperture centers tested at both ends of each arrow. The core height is pulled
back by blowdown, so a physical center needs no chosen direction on its
exceptional sphere (F 378–426, 831–854). -/
theorem quasiIso_relativeOpenedMovingCollarAugmentation (t : CutTangle cut T)
    (positive : S.diagram.exteriors _⦋1⦌ → C(P, Positive))
    {H' N E : Type} [TopologicalSpace H'] [TopologicalSpace N] [ChartedSpace H' N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {J' : ModelWithCorners ℝ E H'}
    (blowdown : C^∞⟮J, Z; J', N⟯)
    (coordinates : C(P × cut.Face, N)) (height : C^∞⟮J', N; 𝓘(ℝ), ℝ⟯)
    {levels : Set ℝ} (ho : IsOpen levels) (hne : levels.Nonempty) :
    let attach := movingGeometric U sep collar hac hcb ports source R K inside clear wall
    let exterior := fun e ↦ attach.toContinuousMap.comp (ContinuousMap.id P |>.prodMk (positive e))
    let centerHeight : C(P × cut.Face, ℝ) :=
      ⟨height ∘ coordinates, (map_continuous height).comp coordinates.continuous⟩
    let transverse := fun e l ↦ Opens.comap (exterior e)
      (MovingGeometric.transverseOpen (height.comp blowdown) l)
    let V := restrictLevels (exteriorLevelOpen S.charts centerHeight transverse) levels
    QuasiIso (relativeSharedAugmentation (U₀ := S.openedLevelOpen t V) (V₀ := V)
      (S.openedExteriorFlags t) (fun _ _ hx ↦ hx) k) := by
  dsimp only
  refine S.quasiIso_relativeOpenedAugmentation t _ _ (fun e p ↦ ?_) (fun e p ↦ ?_) ho hne
  · exact (MovingGeometric.open_dense_transverseLevels (height.comp blowdown)
      (movingGeometric U sep collar hac hcb ports source R K inside clear wall (p, positive e p))).1
  · exact (MovingGeometric.open_dense_transverseLevels (height.comp blowdown)
      (movingGeometric U sep collar hac hcb ports source R K inside clear wall (p, positive e p))).2

end ExoticS4.FaceExteriorSubstitution
