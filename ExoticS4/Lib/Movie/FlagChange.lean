module

public import ExoticS4.Lib.Movie.FlagRotation
public import ExoticS4.Lib.Movie.FiniteModelReading

/-!
# Changing reading flags at a Design B vertex

F l.585–601. Read the inverse-rotated sheet, including its transition shell,
in a fixed flag. The finite comparison uses the classified strips and their
decorated reference generators. The endpoint comparisons allow two different
relative normalizations of the shared raw filling.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Function Filter Metric TauCeti
open scoped Manifold ContDiff Topology

/-- The linear coordinate grouping of the Design B ball reader, with height
in the third slot and depth in the fourth (F l.585–598). -/
def ballFlagEquiv : E4 ≃L[ℝ] FlagAmbientSpace :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := ballFlagCoordinates
      invFun := fun p => WithLp.toLp 2 ![p.1.1, p.1.2.1, p.1.2.2, p.2]
      left_inv := fun x => PiLp.ext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

namespace ReadingRotation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Apply the inverse-rotation diffeomorphisms to the supplied physical sheet
family, in fixed GM.3 coordinates. A stationary sheet gives a pure change
of flag; an input family may incorporate endpoint normalizations and
relative perturbations (F l.587–601). -/
def family (R : ReadingRotation) (a b : ℝ) (A : FlagFamily M) : FlagFamily M :=
  let C := ballFlagEquiv.toDiffeomorph
  let D := fun s => (C.symm.trans (R.slice a b s)).trans C
  { embed := fun s => D s ∘ A.embed s
    smooth := C.contMDiff.comp ((R.smooth_slice a b).contMDiff.comp
      (contMDiff_fst.prodMk_space (C.symm.contMDiff.comp A.smooth)))
    embedding := fun s => (D s).toHomeomorph.isEmbedding.comp (A.embedding s)
    immersion := fun s p => ((D s).mfderiv_diffeomorph_comp_injective_iff
      (K := 𝓘(ℝ, FlagSourcePlane)) (by simp)).mpr (A.immersion s p)
    core := A.core
    compact_core := A.compact_core }

/-- All projected incidences in the inner ball use precisely the moving flag
on the given sheet, including movie height and crossing depth (F l.599–601). -/
theorem family_embed_inner (R : ReadingRotation) {a b : ℝ} (hab : a < b)
    (A : FlagFamily M) (s : ℝ) (p : M)
    (hp : ‖ballFlagEquiv.symm (A.embed s p)‖ ^ 2 ≤ a) :
    (R.family a b A).embed s p =
      ballFlagCoordinates ((R.frame s).symm (ballFlagEquiv.symm (A.embed s p))) :=
  congrArg ballFlagCoordinates (R.slice_inner hab s hp)

/-- The same family keeps the physical exterior in its original coordinates
(F l.599–601). A stationary exterior of A therefore stays stationary. -/
theorem family_embed_outer (R : ReadingRotation) {a b : ℝ} (hab : a < b)
    (A : FlagFamily M) (s : ℝ) (p : M)
    (hp : b ≤ ‖ballFlagEquiv.symm (A.embed s p)‖ ^ 2) :
    (R.family a b A).embed s p = A.embed s p :=
  (congrArg ballFlagEquiv (R.slice_outer hab s hp)).trans (ballFlagEquiv.apply_symm_apply _)

/-- Exact in-ball carrier after changing reading axes on the unit ball.
The shell begins outside the entire core. This covers protected contacts on
the gluing sphere as well as the interior (F l.585–598). -/
theorem family_carrier (R : ReadingRotation) {b : ℝ} (hb : 1 < b)
    (A : FlagFamily M) (s : ℝ) {Y : Type*} {β : E4 → Y} {Z : Set Y}
    (hA : A.embed s '' A.core = ballFlagCoordinates '' (closedBall 0 1 ∩ β ⁻¹' Z)) :
    (R.family 1 b A).embed s '' A.core =
      ballFlagCoordinates '' (closedBall 0 1 ∩ (β ∘ R.frame s) ⁻¹' Z) :=
  have readPoint (p : M) (z : E4) (hz : z ∈ closedBall 0 1)
      (he : ballFlagCoordinates z = A.embed s p) :
      (R.family 1 b A).embed s p = ballFlagCoordinates ((R.frame s).symm z) :=
    have inv : ballFlagEquiv.symm (A.embed s p) = z :=
      (congrArg ballFlagEquiv.symm he.symm).trans (ballFlagEquiv.symm_apply_apply z)
    have hnorm := (sq_le_one_iff₀ (norm_nonneg z)).mpr (mem_closedBall_zero_iff.mp hz)
    (R.family_embed_inner hb A s p (inv.symm ▸ hnorm)).trans
      (congrArg (fun x => ballFlagCoordinates ((R.frame s).symm x)) inv)
  Subset.antisymm (fun _ ⟨p, hp, he⟩ =>
    let ⟨z, hz, hzp⟩ := hA.subset ⟨p, hp, rfl⟩
    ⟨(R.frame s).symm z, ⟨mem_closedBall_zero_iff.mpr
      (((R.frame s).symm.norm_map z).trans_le (mem_closedBall_zero_iff.mp hz.1)),
      (congrArg (· ∈ Z) (R.chart_inverse β s z)).mpr hz.2⟩, (readPoint p z hz.1 hzp).symm.trans he⟩)
    (fun _ ⟨z, hz, he⟩ =>
      have hball : R.frame s z ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr
        (((R.frame s).norm_map z).trans_le (mem_closedBall_zero_iff.mp hz.1))
      let ⟨p, hp, hpz⟩ := hA.symm.subset ⟨R.frame s z, ⟨hball, hz.2⟩, rfl⟩
      ⟨p, hp, (readPoint p _ hball hpz.symm).trans
        ((congrArg ballFlagCoordinates ((R.frame s).symm_apply_apply z)).trans he)⟩)

end ReadingRotation

universe v

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]

/-- Change the comparison clock of the whole embedded family, including
the intervening shell. A constant clock freezes one actual representative
(F l.585–601). -/
def FlagFamily.retime (A : FlagFamily M) (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ) : FlagFamily M where
  embed s := A.embed (τ s)
  smooth := A.smooth.comp ((hτ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  embedding s := A.embedding (τ s)
  immersion s := A.immersion (τ s)
  core := A.core
  compact_core := A.compact_core

/-- Run the shell and physical sheet on one common collared clock. Flattening
only the frame before the radial cutoff could still move the shell at the
final time (F l.596–601). -/
def ReadingRotation.collaredFamily (R : ReadingRotation) (a b : ℝ) (A : FlagFamily M) :
    FlagFamily M :=
  (R.family a b A).retime collaredSmoothTransition (contDiff_collaredSmoothTransition le_rfl)

/-- Both end bands fix the entire embedding, including the radial shell (F l.596–601). -/
theorem ReadingRotation.collaredFamily_end_bands (R : ReadingRotation) (a b : ℝ)
    (A : FlagFamily M) :
    (∀ s ≤ (1 / 4 : ℝ), (R.collaredFamily a b A).embed s = (R.family a b A).embed 0) ∧
      ∀ s ≥ (3 / 4 : ℝ), (R.collaredFamily a b A).embed s = (R.family a b A).embed 1 :=
  ⟨fun _ hs => congrArg (R.family a b A).embed (collaredSmoothTransition_eq_zero_of_le hs),
   fun _ hs => congrArg (R.family a b A).embed (collaredSmoothTransition_eq_one_of_ge hs)⟩

/-- Read the very same normalized filling at a nonexceptional parameter of
the inverse-rotated stationary family. The ordinary-slice tests are required
in the new flag; exact coverage of the entire closed ball is proved from
the old reading, with its original source and compact core (F l.587–598). -/
def OrdinaryBallSlice.reframeAt {β : E4 → X} {F : Filling H X o c}
    (g : OrdinaryBallSlice β F) (R : ReadingRotation) {b : ℝ} (hb : 1 < b)
    (s : ℝ) (hs : s ∈ Icc 0 1) :
    letI := g.topology
    letI := g.charts
    let A := R.family 1 b (g.family.retime (fun _ => g.time) contDiff_const)
    RegularFlagSlice A s → A.IsNonexceptional s → OrdinaryBallSlice (β ∘ R.frame s) F :=
  letI := g.topology
  letI := g.charts
  fun regular ordinary =>
    { Source := g.Source
      topology := g.topology
      charts := g.charts
      manifold := g.manifold
      family := R.family 1 b (g.family.retime (fun _ => g.time) contDiff_const)
      time := s
      time_mem := hs
      carrier := R.family_carrier hb (g.family.retime (fun _ => g.time) contDiff_const) s g.carrier
      regular := regular
      nonexceptional := ordinary }

/-- Fixed-flag inputs for the *global*, exterior-decorated strips of a
particular path (F l.596–601). At ordinary times only nearby recuts are
required. At exceptional times one uses GM.3m's connected family of models
and its independently specified reference move. An application must furnish
these for the path including the sphere-link transport in the shell. -/
structure FlagChangeReading (S : Syntax.{0, v} (Filling H X o c))
    (A : FlagFamily M) (catalogue : FlagModelCatalogue) where
  generic : FlagGeneric A
  models : FlagModelLocalData catalogue A
  /-- Global presentation, including its exterior, at a nonexceptional time. -/
  read : (s : ℝ) → A.IsNonexceptional s → S.Presentation
  /-- Regular recuts permitted between nearby decorated presentations. -/
  recut : S.Presentation → S.Presentation → Prop
  recut_step : recut ≤ S.step
  nearby : ∀ {a b : ℝ} (strip : RegularFlagStrip A a b), ∀ t : Icc a b,
    ∀ᶠ u : Icc a b in 𝓝 t, Relation.EqvGen recut
      (read u (strip.nonexceptional u u.property)) (read t (strip.nonexceptional t t.property))
  /-- A model chart reads the specified presentations at its two ends. -/
  readsModel : ∀ {a b : ℝ}, ExceptionalFlagStrip catalogue A a b →
    ExceptionalModel.Charts → S.Presentation × S.Presentation → Prop
  exceptional : ∀ {a b : ℝ} (strip : ExceptionalFlagStrip catalogue A a b),
    Nonempty (ExceptionalStripReading strip recut S.step (readsModel strip)
      (read a strip.left_nonexceptional) (read b strip.right_nonexceptional))

private theorem endpoint_moves (b : BallReadingContext S)
    (T : BallMovieTargets S b.admissible b.adapted b.representsRel b.localStep b.chart b.collars)
    {F : Filling H X o c} {hF : b.admissible F} {p q : b.syntaxIn.Presentation}
    (hp : b.syntaxIn.represents p ⟨F, hF⟩) (hq : b.syntaxIn.represents q ⟨F, hF⟩) :
    Relation.EqvGen S.step p.val q.val :=
  b.forget_moves (T.complete p q ⟨F, hF⟩ ⟨F, hF⟩ hp hq
    (RelativeBallIsotopic.of_sameGerm (Equiv.refl _) (fun _ => rfl) (fun _ => .rfl)
      (SurfaceData.SameGerm.refl _)))

/-- Design B change of reading for two actual presentations of the same raw
filling (F l.585–601). Supply the generic inverse-rotated family with its
decorated local strip readings, and realize its two endpoint readings in the
original contexts. Fixed-chart completeness handles arbitrary other readings
there. The atlas's change-of-reading field is never invoked. -/
theorem flag_change_by_moves {b₀ b₁ : BallReadingContext S}
    (T₀ : BallMovieTargets S b₀.admissible b₀.adapted b₀.representsRel b₀.localStep
      b₀.chart b₀.collars)
    (T₁ : BallMovieTargets S b₁.admissible b₁.adapted b₁.representsRel b₁.localStep
      b₁.chart b₁.collars)
    {F : Filling H X o c} {h₀ : b₀.admissible F} {h₁ : b₁.admissible F}
    {p : b₀.syntaxIn.Presentation} {q : b₁.syntaxIn.Presentation}
    (hp : b₀.syntaxIn.represents p ⟨F, h₀⟩) (hq : b₁.syntaxIn.represents q ⟨F, h₁⟩)
    {R : ReadingRotation} {a b : ℝ} {A : FlagFamily M} {catalogue : FlagModelCatalogue}
    (D : FlagChangeReading S (R.collaredFamily a b A) catalogue)
    (left : ∀ h, ∃ hadapt, b₀.syntaxIn.represents ⟨D.read 0 h, hadapt⟩ ⟨F, h₀⟩)
    (right : ∀ h, ∃ hadapt, b₁.syntaxIn.represents ⟨D.read 1 h, hadapt⟩ ⟨F, h₁⟩) :
    Relation.EqvGen S.step p.val q.val :=
  let ⟨cover⟩ := exists_finite_model_cover D.generic D.models
  let ⟨_, hl⟩ := left cover.left_nonexceptional
  let ⟨_, hr⟩ := right cover.right_nonexceptional
  .trans _ _ _ (endpoint_moves b₀ T₀ hp hl)
    (.trans _ _ _ (cover.compare D.read D.recut_step D.nearby D.exceptional)
      (endpoint_moves b₁ T₁ hr hq))

end ExoticS4.Movie
