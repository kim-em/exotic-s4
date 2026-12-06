module

public import ExoticS4.Lib.Movie.SignedBallAtlas
public import ExoticS4.Lib.Movie.BallProductRecut
public import ExoticS4.Lib.Movie.DecoratedShellReading

/-!
# Signed comparisons of collared ball fragments

F l.587–605 and 1272–1302. One admitted endpoint gives a common refined
reading context for a motion fixing an open neighbourhood of the retained
collars. Applying the relative targets in the signed language compares
actual labelled fillings with their enumeration transported by the motion.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open CategoryTheory Gl2.Tangle Metric Set TauCeti
open scoped Manifold ContDiff Topology

universe u v w

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, w} (Filling H X o c)}
  {A : Type u} [Category.{v} A] [Preadditive A] {K L : Cx A}

namespace BallReadingContext

/-- F l.587–605 and 1272–1302. Compare a ball-supported motion that fixes
a neighbourhood of the protected collars. The first endpoint is admitted;
the second is its actual image, with the same ordered labelled inputs.
The relative targets are applied after refining the shared product patches.
-/
theorem exists_signed_comparison_of_collared_motion (b : BallReadingContext S)
    (evaluate : S.Presentation → (K ⟶ L)) (F : Filling H X o c)
    (Φ : Diffeotopy (𝓡 4) ∞ X) {W : Set X} (hW : IsOpen W)
    (room : closure (b.collars : Set X) ⊆ W)
    (outside : ∀ t x, x ∉ b.chart.val '' ball (0 : E4) 1 → Φ (t, x) = x)
    (fixed : ∀ t x, x ∈ W → Φ (t, x) = x)
    (admitted : b.admissible F) (compatible : b.compatible (move F Φ))
    (targets : ∀ (patches : Set BallProductPatch)
      (href : ∀ Q ∈ patches, ∃ P ∈ b.productPatches,
        Q.profile = P.profile ∧ (Q.tube : Set E4) ⊆ P.tube),
      let B := (b.refinePatches patches href).signedMoves evaluate
      BallMovieTargets (S.signedMoves evaluate) B.admissible B.adapted B.representsRel
        B.localStep B.chart B.collars) :
    ∃ p q, S.represents p F ∧ S.represents q (move F Φ) ∧
      Relation.EqvGen (S.signedMoves evaluate).step p q ∧
      Quot.mk Cx.Homotopic (evaluate p) = Quot.mk Cx.Homotopic (evaluate q) :=
  let motion : RelativeBallIsotopic b.chart.val W F (move F Φ) :=
    ⟨Φ, Equiv.refl _, realizesMotion_move F Φ, outside, fixed⟩
  let ⟨patches, href, hF, hG, comparison⟩ :=
    b.exists_common_admission_refining_patches hW room motion admitted compatible
  let B := (b.refinePatches patches href).signedMoves evaluate
  let T := targets patches href
  let ⟨p, hp⟩ := T.presents ⟨F, hF⟩
  let ⟨q, hq⟩ := T.presents ⟨move F Φ, hG⟩
  let moves := B.forget_moves (T.complete p q ⟨F, hF⟩ ⟨move F Φ, hG⟩ hp hq comparison)
  ⟨p.val, q.val, hp.1, hq.1, moves, S.signedClass_eq_of_moves evaluate moves⟩

end BallReadingContext

namespace SignedBallAtlas

/-- F l.587–605. Given the signed local comparison of a fragment, compare
arbitrary supplied readings at its two endpoints using the atlas's signed
recuts and overlaps. The intermediate comparisons take place at the
actual labelled filling on each end, with its enumeration fixed. -/
theorem compare_motion_readings {ι : Type w} {B : ι → BallReadingContext S}
    {evaluate : S.Presentation → (K ⟶ L)} (atlas : SignedBallAtlas B evaluate)
    {F : Filling H X o c} {Φ : Diffeotopy (𝓡 4) ∞ X}
    {m n p q : S.Presentation}
    (hm : S.represents m F) (hn : S.represents n (move F Φ))
    (hp : S.represents p F) (hq : S.represents q (move F Φ))
    (fragment : Relation.EqvGen (S.signedMoves evaluate).step p q) :
    Relation.EqvGen (S.signedMoves evaluate).step m n :=
  .trans _ _ _ (atlas.compareReadings hm hp)
    (.trans _ _ _ fragment (atlas.compareReadings hq hn))

end SignedBallAtlas

namespace Syntax

/-- F l.596–605 and 1272–1302. A decorated shell read in the signed
language preserves the signed homotopy class in the given endpoint
complexes. The finite cover uses its actual ordinary and exceptional strips. -/
theorem signedClass_eq_of_decorated_shell
    (evaluate : S.Presentation → (K ⟶ L))
    {M : Type} [TopologicalSpace M] [ChartedSpace FlagSourcePlane M]
    {flag : FlagFamily M} {catalogue : FlagModelCatalogue} {shell : ℝ → Filling H X o c}
    (D : DecoratedShellReading (S.signedMoves evaluate) flag catalogue shell)
    {a b : ℝ} (cover : FiniteModelCoverOn catalogue flag a b) :
    Quot.mk Cx.Homotopic (evaluate (D.read a cover.left_nonexceptional).val) =
      Quot.mk Cx.Homotopic (evaluate (D.read b cover.right_nonexceptional).val) :=
  S.signedClass_eq_of_moves evaluate (D.compare cover)

end Syntax

end ExoticS4.Movie
