/-
Global source embeddings for collared filling balls (F l.588-598, 700-701).
-/
module

public import ExoticS4.Lib.Movie.Fragmentation
public import TauCeti.Geometry.Manifold.Orientation.CoordinateBall
public import TauCeti.Analysis.InnerProductSpace.Reflection
public import TauCeti.Geometry.Manifold.SmoothEmbedding.RadialContraction
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Collared ball charts as global embeddings

The project's input charts are only controlled near the closed unit ball. The
constructions here restrict them to a slightly larger ball and parametrize that
open ball by all of `E4`; their arbitrary values outside the collar are never used.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.Movie

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Topology

/-- A collar on the closed unit ball contains a strictly larger open ball. -/
theorem exists_larger_ball {U : Set E4} (hU : IsOpen U)
    (hsub : closedBall (0 : E4) 1 ⊆ U) :
    ∃ r : ℝ, 1 < r ∧ ball (0 : E4) r ⊆ U := by
  obtain ⟨ε, hε, hεU⟩ := (isCompact_closedBall (0 : E4) 1).exists_thickening_subset_open hU hsub
  exact ⟨1 + ε, lt_add_of_pos_right 1 hε,
    by simpa [thickening_closedBall hε zero_le_one, add_comm] using hεU⟩

section AmbientChart

variable {X : Type} [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold (𝓡 4) ∞ X]
  {o : TauCeti.Manifold.Orientation (𝓡 4) X (Fin 4)}

/-- F l.588-598: a collared ball chart has a global smooth source embedding
covering its closed ball, with image in any prescribed open neighbourhood of it. -/
theorem exists_source_embedding {β : E4 → X} (hβ : IsBallChart o β)
    {V : Set X} (hV : IsOpen V) (hβV : β '' closedBall (0 : E4) 1 ⊆ V) :
    ∃ (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (A : Set E4),
      IsCompact A ∧ range f ⊆ V ∧
      β '' closedBall (0 : E4) 1 ⊆ f '' A := by
  obtain ⟨U, hU, hBU, hinj, hloc⟩ := hβ
  obtain ⟨r, hr, hrU⟩ := exists_larger_ball
    ((show ContinuousOn β U from fun y hy =>
      ((hloc y hy).1.contMDiffAt.continuousAt).continuousWithinAt).isOpen_inter_preimage hU hV)
    (fun y hy => ⟨hBU hy, hβV ⟨y, hy, rfl⟩⟩)
  let ρ := OpenPartialHomeomorph.univBall (0 : E4) r
  have hρ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ ρ := fun y =>
    TauCeti.isLocalDiffeomorphAt_of_eqOn
      (Φ := TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph (n := ∞) ρ
        OpenPartialHomeomorph.contDiff_univBall.contDiffOn
        (by simpa [ρ, OpenPartialHomeomorph.univBall_target _ (zero_lt_one.trans hr)] using
          (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := (0 : E4)) (r := r))))
      (by simp [ρ]) (fun _ _ => by
        rw [TauCeti.PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv]
        rfl)
  have hρU (y : E4) : ρ y ∈ U ∩ β ⁻¹' V := hrU (by
    simpa [ρ, OpenPartialHomeomorph.univBall_target _ (zero_lt_one.trans hr)] using
      ρ.map_source (by simp [ρ] : y ∈ ρ.source))
  have hβρ : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (β ∘ ρ) := fun y =>
    (hρ y).comp (hg := (hloc _ (hρU y).1).1)
  have he : IsOpenEmbedding (β ∘ ρ) := hβρ.isLocalHomeomorph.isOpenEmbedding_of_injective
    (fun y z hyz => (ρ.isOpenEmbedding (by simp [ρ])).injective
      (hinj (hρU y).1 (hρU z).1 hyz))
  let f := TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (β ∘ ρ)
    ⟨TauCeti.isImmersion_isLocalDiffeomorphAt_comp (f := id) (k := β ∘ ρ)
      hβρ Manifold.IsImmersion.id,
      he.isEmbedding⟩
  refine ⟨f, ρ.symm '' closedBall (0 : E4) 1,
    (isCompact_closedBall (0 : E4) 1).image_of_continuousOn
      (OpenPartialHomeomorph.continuousOn_univBall_symm _ _ |>.mono
        (closedBall_subset_ball hr)),
    (by
      rintro _ ⟨y, rfl⟩
      simpa [f] using (hρU y).2), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨ρ.symm y, ⟨y, hy, rfl⟩, by
    simpa [f] using congrArg β (ρ.right_inv (by
      simpa [ρ, OpenPartialHomeomorph.univBall_target _ (zero_lt_one.trans hr)] using
        closedBall_subset_ball hr hy))⟩

/-- Orient a global source parametrization by an orthogonal change of coordinates. -/
theorem exists_oriented_reparam
    (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) :
    ∃ R : E4 ≃ₗᵢ[ℝ] E4,
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (f ∘ R) 0 := by
  have hdf := (f.isLocalDiffeomorph rfl (by simp)).isInvertible_mfderiv (by simp)
  rcases stdOrientation.eq_or_eq_neg
    (o.pullback (f.contMDiff.of_le (by simp)) hdf o.card_eq) with h | h
  · exact ⟨LinearIsometryEquiv.refl ℝ E4,
      (TauCeti.Manifold.Orientation.eq_pullback_iff o
        (f.contMDiff.of_le (by simp)) hdf o.card_eq).mp h 0⟩
  · obtain ⟨R, hR⟩ := TauCeti.exists_det_neg (F := E4)
    have hrev : TauCeti.Manifold.Orientation.IsOrientationReversingAt
        stdOrientation o f (R 0) := by
      rw [← TauCeti.Manifold.Orientation.isOrientationPreservingAt_neg_left, h, neg_neg]
      exact TauCeti.Manifold.Orientation.isOrientationPreservingAt_pullback
        o (f.contMDiff.of_le (by simp)) hdf o.card_eq (R 0)
    exact ⟨R, TauCeti.Manifold.Orientation.isOrientationPreservingAt_comp_of_det_neg hrev hR⟩

/-- The global source embedding can be chosen with the filling's orientation. -/
theorem exists_oriented_source_embedding {β : E4 → X} (hβ : IsBallChart o β)
    {V : Set X} (hV : IsOpen V) (hβV : β '' closedBall (0 : E4) 1 ⊆ V) :
    ∃ (f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (A : Set E4),
      IsCompact A ∧ range f ⊆ V ∧
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0 ∧
      β '' closedBall (0 : E4) 1 ⊆ f '' A := by
  obtain ⟨f, A, hA, hfV, hcover⟩ := exists_source_embedding hβ hV hβV
  obtain ⟨R, hR⟩ := exists_oriented_reparam (o := o) f
  let g := f.compLocalDiffeomorph R
    ((Diffeomorph.refl (𝓡 4) E4 ∞).isLocalDiffeomorph.comp_linearIsometryEquiv R)
    R.toHomeomorph.isEmbedding
  have hg : (g : E4 → X) = f ∘ R := f.coe_compLocalDiffeomorph _ _ _
  refine ⟨g, R.symm '' A, hA.image R.symm.continuous,
    ?_, (hg.symm ▸ hR), ?_⟩
  · exact hg.symm ▸ ((range_comp_subset_range R f).trans hfV)
  · simpa only [hg, image_image, comp_def, R.apply_symm_apply] using hcover

/-- An oriented global disc can be placed inside any open neighbourhood of a point. -/
theorem exists_oriented_embedding_mem {V : Set X} (hV : IsOpen V) {x : X} (hx : x ∈ V) :
    ∃ f : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X,
      range f ⊆ V ∧
      TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o f 0 := by
  obtain ⟨e, he0, he, hle, heo⟩ :=
    TauCeti.Manifold.Orientation.exists_isOpenEmbedding_isLocalDiffeomorph_isOrientationPreservingAt
      stdOrientation o x
  obtain ⟨r, hr, hrV⟩ := Euclidean.nhds_basis_ball.mem_iff.mp
    (hle.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hV.mem_nhds (he0 ▸ hx)))
  let f := TauCeti.SmoothEmbedding.ofIsSmoothEmbedding e
    ⟨TauCeti.isImmersion_isLocalDiffeomorphAt_comp (f := id) hle Manifold.IsImmersion.id,
      he.isEmbedding⟩
  refine ⟨f.compRadialContraction le_rfl (sq_nonneg r⁻¹), ?_,
    f.isOrientationPreservingAt_compRadialContraction le_rfl _ (by simpa [f] using heo 0)⟩
  rintro _ ⟨y, rfl⟩
  simpa [f] using hrV (TauCeti.radialContraction_mem_ball (0 : E4) y hr)

end AmbientChart

variable {X : ClosedSmooth4} {o : X.Orientation}

/-- Finite disjoint compact sets have pairwise disjoint open neighbourhoods. -/
theorem exists_disjoint_open_neighbourhoods {ι : Type*} [Finite ι]
    (K : ι → Set X) (hK : ∀ i, IsCompact (K i))
    (hd : Pairwise (Disjoint on K)) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, K i ⊆ V i) ∧
      Pairwise (Disjoint on V) := by
  have hsep (i j : ι) : ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      K i ⊆ U ∧ K j ⊆ V ∧ (i ≠ j → Disjoint U V) := by
    by_cases hij : i = j
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => (h hij).elim⟩
    · obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hK i) (hK j) (hd hij)
      exact ⟨U, V, hU, hV, hKU, hKV, fun _ => hUV⟩
  choose A B hA hB hKA hKB hAB using hsep
  refine ⟨fun i => ⋂ j, A i j ∩ B j i,
    fun i => isOpen_iInter_of_finite (fun j => (hA i j).inter (hB j i)),
    fun i x hx => mem_iInter.mpr (fun j => ⟨hKA i j hx, hKB j i hx⟩), ?_⟩
  exact fun i j hij => (hAB i j hij).mono
    ((iInter_subset _ j).trans inter_subset_left)
    ((iInter_subset _ i).trans inter_subset_right)

/-- F l.587-598, 700-701: construct disjoint global source discs covering all
input balls and smaller target discs avoiding a closed set with dense complement.
Each target remains inside its own source disc, and all source discs lie in the
specified open support region. -/
theorem exists_disc_placements_avoiding_in {H : FramedLink → Type} {c : SurfaceData X}
    (F : Filling H X o c) {Z O : Set X} (hZ : IsClosed Z) (hdense : Dense Zᶜ)
    (hO : IsOpen O) (hBO : ∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ O) :
    ∃ (f g : Fin F.n → TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (A : Set E4),
      Pairwise (Disjoint on fun i => range (f i)) ∧
      Pairwise (Disjoint on fun i => range (g i)) ∧
      (∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (f i) 0) ∧
      (∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (g i) 0) ∧
      IsCompact A ∧ (∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ f i '' A) ∧
      (∀ i, range (g i) ⊆ range (f i)) ∧
      (∀ i, Disjoint (range (g i)) Z) ∧ (∀ i, range (f i) ⊆ O) := by
  have hK (i : Fin F.n) : IsCompact (F.chart i '' closedBall (0 : E4) 1) := by
    obtain ⟨U, -, hBU, -, hloc⟩ := F.isBallChart i
    exact (isCompact_closedBall (0 : E4) 1).image_of_continuousOn
      (fun y hy => ((hloc y (hBU hy)).1.contMDiffAt.continuousAt).continuousWithinAt)
  obtain ⟨V, hV, hKV, hVd⟩ := exists_disjoint_open_neighbourhoods
    (fun i => F.chart i '' closedBall (0 : E4) 1) hK F.disjoint
  choose f A hA hfV hfo hcover using fun i =>
    exists_oriented_source_embedding (F.isBallChart i) ((hV i).inter hO)
      (fun _ hx => ⟨hKV i hx, hBO i hx⟩)
  have hg (i : Fin F.n) :
      ∃ g : TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X,
        range g ⊆ range (f i) ∩ Zᶜ ∧
        TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o g 0 := by
    obtain ⟨x, hxf, hxZ⟩ := dense_iff_inter_open.mp hdense (range (f i))
      ((f i).isLocalDiffeomorph rfl (by simp)).isOpen_range (range_nonempty (f i))
    exact exists_oriented_embedding_mem
      (((f i).isLocalDiffeomorph rfl (by simp)).isOpen_range.inter hZ.isOpen_compl)
      ⟨hxf, hxZ⟩
  choose g hg hgo using hg
  exact ⟨f, g, ⋃ i, A i,
    fun i j hij => (hVd hij).mono ((hfV i).trans inter_subset_left)
      ((hfV j).trans inter_subset_left),
    fun i j hij => (hVd hij).mono
      (((hg i).trans inter_subset_left).trans ((hfV i).trans inter_subset_left))
      (((hg j).trans inter_subset_left).trans ((hfV j).trans inter_subset_left)),
    hfo, hgo, isCompact_iUnion hA,
    fun i => (hcover i).trans (image_mono (subset_iUnion A i)),
    fun i => (hg i).trans inter_subset_left,
    (fun i => disjoint_left.mpr (fun _ hx hz => (hg i hx).2 hz)),
    fun i => (hfV i).trans inter_subset_right⟩

/-- F l.587-598, 700-701: construct disjoint global source discs covering all
input balls and smaller target discs avoiding a closed set with dense complement.
Each target remains inside its own source disc. -/
theorem exists_disc_placements_avoiding {H : FramedLink → Type} {c : SurfaceData X}
    (F : Filling H X o c) {Z : Set X} (hZ : IsClosed Z) (hdense : Dense Zᶜ) :
    ∃ (f g : Fin F.n → TauCeti.SmoothEmbedding (𝓡 4) (𝓡 4) ∞ E4 X) (A : Set E4),
      Pairwise (Disjoint on fun i => range (f i)) ∧
      Pairwise (Disjoint on fun i => range (g i)) ∧
      (∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (f i) 0) ∧
      (∀ i, TauCeti.Manifold.Orientation.IsOrientationPreservingAt stdOrientation o (g i) 0) ∧
      IsCompact A ∧ (∀ i, F.chart i '' closedBall (0 : E4) 1 ⊆ f i '' A) ∧
      (∀ i, range (g i) ⊆ range (f i)) ∧
      (∀ i, Disjoint (range (g i)) Z) := by
  obtain ⟨f, g, A, hfd, hgd, hfo, hgo, hA, hcover, hgf, havoid, -⟩ :=
    exists_disc_placements_avoiding_in F hZ hdense isOpen_univ (fun _ => subset_univ _)
  exact ⟨f, g, A, hfd, hgd, hfo, hgo, hA, hcover, hgf, havoid⟩

/-- A regular zero level cannot contain a nonempty open set. No surface
transversality is claimed here; this is the ambient cut condition of F l.700-701. -/
theorem exists_nonzero_height_in_open (height : X → ℝ)
    (hr : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, height x ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  by_contra! hzero
  have heq : height =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := mem_of_superset (hU.mem_nhds hx) hzero
  exact hr x (hzero x hx) (heq.mfderiv_eq.trans (mfderiv_const (I := 𝓡 4)
    (I' := 𝓘(ℝ, ℝ)) (c := (0 : ℝ))))

/-- The complement of a regular ambient zero level is dense. -/
theorem dense_compl_regular_cut (height : X → ℝ)
    (hr : ∀ x, height x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) height x ≠ 0) :
    Dense (height ⁻¹' {0})ᶜ := by
  exact dense_iff_inter_open.mpr (fun U hU hne =>
    (exists_nonzero_height_in_open height hr hU hne).imp (fun _ hx => ⟨hx.1, hx.2⟩))

end ExoticS4.Movie

