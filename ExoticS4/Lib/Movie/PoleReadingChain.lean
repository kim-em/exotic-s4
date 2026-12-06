/-
Finite templates for a placed-label change of reading (F l.590–601).
-/
module

public import ExoticS4.Lib.Movie.PoleReading
public import ExoticS4.Lib.Movie.PolePlacement
public import ExoticS4.Lib.Movie.TimeSubdivision

/-!
# Finite subdivision of the prescribed pole path

The overlap input provides local decorated comparisons on sufficiently short
bands. A single monotone subdivision makes each whole band eligible. Each
comparison receives the actual supported transport of its spherical link
and full ordered equation, and both endpoints are already authentic
Design B readings of the common filling. F l.596–601.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie

open Set Filter TauCeti
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "AllTimes" => (⊤ : TopologicalSpace.Opens ℝ)

namespace PolePlacement

variable {L : FramedLink} (A : PolePlacement AllTimes) (p : LinkPole L)

/-- The fixed framed link read through the moving chart over one band
(F l.590–598). The same transport fixes the prescribed closed exterior. -/
structure BandTransport (a b : unitInterval) (C : Set E3) where
  /-- The supported motion in the punctured spatial chart, fixing `C`. -/
  motion : SpatialTransport E3 a C
  /-- The motion follows the actual projected sphere link at each time. -/
  track : ∀ (t : AllTimes), (t : ℝ) ∈ Icc (a : ℝ) (b : ℝ) → ∀ x : p.support,
    motion.motion t (A.project p.point (⟨a, mem_univ _⟩, PolePlacement.spherePoint p x)) =
      A.project p.point (t, PolePlacement.spherePoint p x)
  /-- The motion preserves the ordered equation on a neighbourhood of the closed band. -/
  frame : ∀ᶠ z in 𝓝ˢ
      ({t : AllTimes | (t : ℝ) ∈ Icc (a : ℝ) (b : ℝ)} ×ˢ
        range (fun x : p.support =>
          A.project p.point (⟨a, mem_univ _⟩, PolePlacement.spherePoint p x))),
    A.equation L p.point (z.1, motion.motion z.1 z.2) =
      A.equation L p.point (⟨a, mem_univ _⟩, z.2)

end PolePlacement

universe v

namespace BallReadingContext

variable {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation}
  {c : SurfaceData X} {S : Syntax.{0, v} (Filling H X o c)}

/-- F l.596–601. Compile short, independently certified decorated band
comparisons into the finite GM.4 change-of-reading chain. Each band retains
its chart parameter and fixed exterior and every comparison is in `S.step`'s
finite closure. The atlas's global `changeReading` field is unnecessary. -/
theorem exists_poleReading_chain {F : Filling H X o c} (i : Fin F.n)
    (A : PolePlacement AllTimes) (p : LinkPole (F.link i))
    (hAvoid : ∀ t, (A.pole p.point t : E4) ∉ linkSupport (F.link i))
    {C : Set E3} (hC : IsClosed C)
    (hExterior : ∀ (t : AllTimes) (x : p.support),
      A.project p.point (t, PolePlacement.spherePoint p x) ∉ C)
    (B : unitInterval → BallReadingContext S) (hF : ∀ t, (B t).admissible F)
    (read : ∀ t, (B t).syntaxIn.Presentation)
    (hRead : ∀ t, (B t).syntaxIn.represents (read t) ⟨F, hF t⟩)
    {overlap : Set (unitInterval × unitInterval)} (hOpen : IsOpen overlap)
    (hDiag : ∀ t, (t, t) ∈ overlap)
    (localMoves : ∀ a b, (∀ t ∈ Icc a b, (a, t) ∈ overlap) →
      A.BandTransport p a b C →
      (B a).syntaxIn.represents (read a) ⟨F, hF a⟩ →
      (B b).syntaxIn.represents (read b) ⟨F, hF b⟩ →
      Relation.EqvGen S.step (read a).val (read b).val) :
    ∃ (N : ℕ) (τ : ℕ → unitInterval), 0 < N ∧ Monotone τ ∧ τ 0 = 0 ∧ τ N = 1 ∧
      (∀ n < N, Nonempty (A.BandTransport p (τ n) (τ (n + 1)) C) ∧
        Relation.EqvGen S.step (read (τ n)).val (read (τ (n + 1))).val) ∧
      Relation.EqvGen S.step (read 0).val (read 1).val := by
  obtain ⟨N, τ, hN, hZero, hMono, hOne, hOverlap⟩ := exists_time_subdivision hOpen hDiag
  have hPole (t : AllTimes) (x : p.support) : PolePlacement.spherePoint p x ≠ A.pole p.point t :=
    fun he => hAvoid t ((congrArg Subtype.val he) ▸ x.property)
  have step (n : ℕ) :
      Nonempty (A.BandTransport p (τ n) (τ (n + 1)) C) ∧
        Relation.EqvGen S.step (read (τ n)).val (read (τ (n + 1))).val := by
    obtain ⟨P, hTrack, hFrame⟩ := A.exists_framedTransport p p.point
      (sub_lt_self (τ n : ℝ) zero_lt_one) (hMono (Nat.le_succ n))
      (lt_add_one (τ (n + 1) : ℝ)) (subset_univ _) hPole hC hExterior
    let band : A.BandTransport p (τ n) (τ (n + 1)) C := ⟨P, hTrack, hFrame⟩
    exact ⟨⟨band⟩, localMoves _ _ (hOverlap n) band (hRead _) (hRead _)⟩
  let present (t : unitInterval) : S.Presentation := (read t).val
  have chain (n : ℕ) : Relation.EqvGen S.step (present (τ 0)) (present (τ n)) := by
    induction n with
    | zero => exact .refl _
    | succ n ih => exact .trans _ _ _ ih (step n).2
  refine ⟨N, τ, hN, hMono, hZero, hOne, fun n _ => step n, ?_⟩
  change Relation.EqvGen S.step (present 0) (present 1)
  exact (congrArg present hZero) ▸ (congrArg present hOne) ▸ chain N

end BallReadingContext

end ExoticS4.Movie
