module

public import ExoticS4.Lib.Movie.ReadingBallOverlap

/-!
# Comparing endpoints from different reading contexts

F l.585–601. The two normalizations of a shared filling already give a
collared physical path with its dependent tags and full normal germ. To
compare the movies one can use a connected family of realized restrictions.
The intermediate restrictions must read the given filling with their actual
exteriors, even when the underlying small balls are easy to choose.
-/

@[expose] public section

namespace ExoticS4.Movie

open Filter Set Metric Relation TauCeti
open scoped ContDiff Manifold Topology

universe v w

variable {X : ClosedSmooth4} {o : X.Orientation} {H : FramedLink → Type}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

/-- F l.585–598. For readings in different balls, run the left normalization
backwards to the shared filling, then the right normalization forwards. Every
point fixed by both support conditions stays stationary. On any open common
padding this fixes the entire local ambient germ. -/
theorem BallReadingContext.exists_collared_overlap
    {b₀ b₁ : BallReadingContext S} {m n : S.Presentation} {F : Filling H X o c}
    (hm : b₀.representsRel m F) (hn : b₁.representsRel n F) :
    ∃ (G₀ G₁ : Filling H X o c) (g₀ : OrdinaryBallSlice b₀.chart.val G₀)
      (g₁ : OrdinaryBallSlice b₁.chart.val G₁), b₀.reads m G₀ g₀ ∧ b₁.reads n G₁ g₁ ∧
      ∃ (Φ : Diffeotopy (𝓡 4) ∞ X) (e : Fin G₀.n ≃ Fin G₁.n),
        RealizesMotion G₀ G₁ Φ e ∧ Φ.IsCollared ∧ ∀ t x,
        (x ∉ readingInterior b₀.chart.val ∨ x ∈ b₀.collars) →
        (x ∉ readingInterior b₁.chart.val ∨ x ∈ b₁.collars) → Φ (t, x) = x :=
  let ⟨G₀, h₀, g₀, hr₀⟩ := hm.2
  let ⟨G₁, h₁, g₁, hr₁⟩ := hn.2
  let ⟨α, a, ha, he₀, hc₀⟩ := h₀.symm
  let ⟨β, b, hb, he₁, hc₁⟩ := h₁
  ⟨G₀, G₁, g₀, g₁, hr₀, hr₁, α.concat β le_rfl, a.trans b, ha.concat hb,
    Diffeotopy.isCollared_concat _ _ le_rfl, fun t x hx hy =>
      have left (u : unitInterval) := hx.elim (he₀ u x) (hc₀ u x)
      have right (u : unitInterval) := hy.elim (he₁ u x) (hc₁ u x)
      by simp only [Diffeotopy.concat_apply, left, right]⟩

/-- F l.589–601. Compare a chosen global reading in each admitted context
over one filling. Each pair of meeting interiors must admit an actual common
restriction in this family; for a nested pair only its two chosen readings
need a comparison in the global language. -/
theorem compare_of_nested_readings {ι : Type w} (B : ι → BallReadingContext S)
    {F : Filling H X o c} (admit : ∀ i, (B i).admissible F)
    (read : ∀ i, (B i).syntaxIn.Presentation)
    (realizes : ∀ i, (B i).syntaxIn.represents (read i) ⟨F, admit i⟩)
    (targets : ∀ i, BallMovieTargets S (B i).admissible (B i).adapted (B i).representsRel
      (B i).localStep (B i).chart (B i).collars)
    (connected : IsPreconnected (⋃ i, readingInterior (B i).chart.val))
    (refine : ∀ i j, (readingInterior (B i).chart.val ∩ readingInterior (B j).chart.val).Nonempty →
      ∃ k, ReadingBallInside (B k).chart.val (B i).chart.val ∧
        ReadingBallInside (B k).chart.val (B j).chart.val)
    (nested : ∀ i j, ReadingBallInside (B i).chart.val (B j).chart.val →
      EqvGen S.step (read i).val (read j).val)
    {i j : ι} {p : (B i).syntaxIn.Presentation} {q : (B j).syntaxIn.Presentation}
    (hp : (B i).syntaxIn.represents p ⟨F, admit i⟩)
    (hq : (B j).syntaxIn.represents q ⟨F, admit j⟩) : EqvGen S.step p.val q.val :=
  let U := fun k => readingInterior (B k).chart.val
  let compareAt (k : ι) (m : (B k).syntaxIn.Presentation)
      (hm : (B k).syntaxIn.represents m ⟨F, admit k⟩) :=
    (B k).forget_moves ((targets k).complete m (read k) _ _ hm (realizes k)
      (RelativeBallIsotopic.of_sameGerm (Equiv.refl _) (fun _ => rfl) (fun _ => .rfl)
        (SurfaceData.SameGerm.refl _)))
  have joins (k l : ι) (h : (U k ∩ U l).Nonempty) :
      EqvGen S.step (read k).val (read l).val :=
    let ⟨r, hrk, hrl⟩ := refine k l h
    .trans _ _ _ (.symm _ _ (nested r k hrk)) (nested r l hrl)
  have chain := connected.transGen_of_iUnion (fun k => isOpen_readingInterior (B k).chart.property)
    i j ⟨_, 0, mem_ball_self zero_lt_one, rfl⟩ ⟨_, 0, mem_ball_self zero_lt_one, rfl⟩
  have paths := chain.lift (fun k => (read k).val) joins
  .trans _ _ _ (compareAt i p hp)
    (.trans _ _ _ (Relation.transGen_minimal (r' := EqvGen S.step) (fun _ _ h => h) _ _ paths)
      (.symm _ _ (compareAt j q hq)))

end ExoticS4.Movie
