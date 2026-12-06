/-
Marked comparison of actual product-collar motions (F l.596–605, 692–713).
-/
module

public import ExoticS4.Lib.Movie.CollarTransition
public import ExoticS4.Lib.Movie.GlobalGraphPasting

/-! # Marked comparison in independently selected reading contexts -/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter Metric TauCeti Topology
open scoped Manifold ContDiff Topology

universe v w u

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}
  {S : Syntax.{0, v} (Filling H X o c)} {ι : Type w} {B : ι → BallReadingContext S}

/-- F l.596–605: any two supplied relative readings of isotopic actual
endpoints yield the same class of global movie templates, even if their
reading contexts are not drawn from the same atlas. A single T4b atlas in
the common global syntax suffices. -/
theorem BallMovieAtlas.compare_supplied_readings (atlas : BallMovieAtlas B)
    {F G : Filling H X o c} (hFG : F.Isotopic G)
    {left right : BallReadingContext S} {hF : left.admissible F} {hG : right.admissible G}
    {p : left.syntaxIn.Presentation} {q : right.syntaxIn.Presentation}
    (hp : left.syntaxIn.represents p ⟨F, hF⟩) (hq : right.syntaxIn.represents q ⟨G, hG⟩) :
    Relation.EqvGen S.step p.val q.val :=
  atlas.complete p.val q.val F G hp.1 hq.1 hFG

/-- F l.596–605: two atlases on the common global syntax give the same
marked evaluation. The proof uses only one atlas's completeness and the
fact that the other reading represents the actual filling. -/
theorem BallMovieAtlas.eval_eq_across_atlases (atlas : BallMovieAtlas B)
    {ι' : Type*} {B' : ι' → BallReadingContext S}
    (atlas' : BallMovieAtlas B') (F : Filling H X o c)
    {Y : Type u} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n) :
    eval (Classical.choose (atlas.presents F)) =
      eval (Classical.choose (atlas'.presents F)) :=
  S.eval_eq_of_moves eval hstep
    (atlas.complete _ _ F F (Classical.choose_spec (atlas.presents F))
      (Classical.choose_spec (atlas'.presents F))
      (by simpa only [move_refl] using isotopic_move F (Diffeotopy.refl (𝓡 4) ∞ X)))

section Collar

variable {E N M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] {I : ModelWithCorners ℝ E N}
  [TopologicalSpace M] [ChartedSpace N M] [CompactSpace M]

local notation "J[" I "]" => ModelWithCorners.prod I 𝓘(ℝ, ℝ)

/-- F l.596–605, 692–713: matching independently chosen collars of the
same cut transports the actual carrier and the entire normal equation in
the new coordinates. The same motion transports the labels and gives a
marked comparison of every pair of readings of its actual endpoints. -/
theorem exists_marked_ambient_collarTransition
    (atlas : BallMovieAtlas B) {Y : Type u} (eval : S.Presentation → Y)
    (hstep : ∀ m n, S.step m n → eval m = eval n)
    (F : Filling H X o c) (C₀ C₁ : PartialDiffeomorph J[I] (𝓡 4) (M × ℝ) X ∞)
    (h₀ : ∀ b, (b, 0) ∈ C₀.source) (h₁ : ∀ b, (b, 0) ∈ C₁.source)
    (hbase : ∀ b, C₀ (b, 0) = C₁ (b, 0))
    (height : X → ℝ) (hh₀ : ∀ p ∈ C₀.source, height (C₀ p) = p.2)
    (hh₁ : ∀ p ∈ C₁.source, height (C₁ p) = p.2)
    {R : Set X} (hR : IsOpen R) (hcut : ∀ b, C₀ (b, 0) ∈ R) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t x, x ∉ R → Φ (t, x) = x) ∧
      (∀ x, height (Φ.final x) = height x) ∧
      (∀ b, ∀ᶠ s in 𝓝 (0 : ℝ),
        Φ.final (C₀ (b, s)) = C₁ (b, s) ∧
        (C₁ (b, s) ∈ (move F Φ).surface.carrier ↔ C₀ (b, s) ∈ F.surface.carrier) ∧
        (move F Φ).surface.f (C₁ (b, s)) = F.surface.f (C₀ (b, s))) ∧
      (∀ i, (move F Φ).tag i = F.tag i) ∧
      ∀ m n, S.represents m F → S.represents n (move F Φ) →
        Relation.EqvGen S.step m n ∧ eval m = eval n := by
  obtain ⟨Φ, hfix, hheight, hend⟩ :=
    exists_ambient_collarTransition C₀ C₁ h₀ h₁ hbase height hh₀ hh₁ hR hcut
  refine ⟨Φ, hfix, hheight, fun b => (hend b).mono fun s hs => ?_, move_tag F Φ,
    fun m n hm hn => ?_⟩
  · have hback : Φ.final.symm (C₁ (b, s)) = C₀ (b, s) :=
      Φ.final.injective ((Φ.final.apply_symm_apply _).trans hs.symm)
    exact ⟨hs, by simpa only [move, Filling.map, SurfaceData.mem_map_carrier] using!
      (show Φ.final.symm (C₁ (b, s)) ∈ F.surface.carrier ↔ C₀ (b, s) ∈ F.surface.carrier
        by rw [hback]), congrArg F.surface.f hback⟩
  · have h := atlas.complete m n F (move F Φ) hm hn (isotopic_move F Φ)
    exact ⟨h, S.eval_eq_of_moves eval hstep h⟩

end Collar

section Graph

variable {E N ι₀ : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace N] {I : ModelWithCorners ℝ E N} [TopologicalSpace M] [ChartedSpace N M]
  [T2Space M] [IsManifold I ∞ M] [I.Boundaryless]

/-- F l.601–605, 709–713: a global graphical bend or rounding gives the
same marked comparison as the finite local motions moving its two banks.
Evaluation requires global template invariance, with all reading changes
supplied by the T4b interface. -/
theorem exists_marked_global_graphPasting (atlas : BallMovieAtlas B)
    {Y : Type u} (eval : S.Presentation → Y) (hstep : ∀ m n, S.step m n → eval m = eval n)
    (F : Filling H X o c) (U : TopologicalSpace.Opens (M × ℝ)) (χ : U → X)
    (hχ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ χ) (hopen : IsOpenEmbedding χ)
    (profile : SurfaceData M)
    (hchart : ∀ z : U, (χ z ∈ F.surface.carrier ↔ z.val.1 ∈ profile.carrier) ∧
      F.surface.f (χ z) = profile.f z.val.1)
    (hballs : ∀ i, Disjoint (F.chart i '' closedBall (0 : E4) 1) (range χ))
    (f g : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    {K : Set M} (hK : IsCompact K) (heq : EqOn f g Kᶜ)
    (V : ι₀ → Set M) (hV : ∀ i, IsOpen (V i)) (hcover : ∀ x ∈ K, ∃ i, x ∈ V i)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, (x, f x + t * (g x - f x)) ∈ U) :
    ∃ Φ : Diffeotopy (𝓡 4) ∞ X,
      (∀ t y, y ∉ range χ → Φ (t, y) = y) ∧
      GraphBankTransport χ f g Φ ∧ (move F Φ).surface = F.surface ∧
      (∀ i : Fin F.n, (move F Φ).chart i =ᶠ[𝓝ˢ (closedBall (0 : E4) 1)] F.chart i) ∧
      ∀ m n, S.represents m F → S.represents n (move F Φ) →
        Relation.EqvGen S.step m n ∧ eval m = eval n := by
  obtain ⟨Φ, hfix, hbanks, hsurf, -, hgerms⟩ :=
    exists_global_graphPasting F U χ hχ hopen profile hchart hballs f g hf hg
      hK heq V hV hcover htrack
  exact ⟨Φ, hfix, hbanks, hsurf, hgerms, fun m n hm hn =>
    let h := atlas.complete m n F (move F Φ) hm hn (isotopic_move F Φ)
    ⟨h, S.eval_eq_of_moves eval hstep h⟩⟩

end Graph

end ExoticS4.Movie
